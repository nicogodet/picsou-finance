#!/usr/bin/env python3
"""Crédit Agricole shape-only probe for Picsou issue #794.

Read-only. Python 3.10+ standard library only. It logs in once to the
member's own customer space, reads the post-login interstitials and the
synthèse, then (unless --no-dav) opens the current account's detail-dav
journey and reads its account detail, pending and booked operations. With
--securities it also opens the journeys of the first PEA-PME (00934) and the
first securities account (00026) of the PLACEMENTS family, saves their public
JavaScript and GETs, read-only, at most 8 holdings-like API paths found there.
It writes a report that holds key names, types, enum codes, timings and cookie
names, never values.

Safety:
- One login attempt per run, never retried. A wrong code stops the run.
- The code is typed twice, locally checked (6 digits, both entries equal)
  before anything is sent to the bank.
- The code never leaves this machine in clear: only the keypad positions are
  sent, as the bank's own page does.
- A captcha request at the username step stops the run (fail closed).
- Never posts kyc/done or first_visit/done: a pending interstitial is reported.
- The securities step only POSTs context/sso/v1 (or v2) and the journey's own
  standalone logout and login; it never calls a path naming an order, a sale,
  a purchase, a subscription, a transfer, an update or a deletion.
- Before writing, a leak guard looks for any value seen in a response, and the
  identifier, in the report; each hit is replaced by <redacted> and its path
  listed. If anything is still found after that, nothing is written.
- Third-party URL paths (merchant logos) are dropped; a probe bug still
  writes the report, with the error type and code lines but no message.
- ISINs are masked as str<isin> (also as keys); fund names keep their length only.
- Reports (*.json) and saved JavaScript stay local: never commit or post them.

Usage:
    python3 -I ca_probe.py --caisse ca-xxx [--no-dav] [--keepalive-minutes 75]
    python3 -I ca_probe.py --caisse ca-xxx --no-dav --securities [--securities-js-dir securities-js]
    python3 -I ca_probe.py --list-caisses
"""
from __future__ import annotations

import argparse
import base64
import getpass
import http.cookiejar
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid

UA = "Mozilla/5.0 (X11; Linux x86_64; rv:133.0) Gecko/20100101 Firefox/133.0"
HOST_EC = "espace-client.credit-agricole.fr"
HOST_CAC = "client.ca-connect.credit-agricole.fr"
CLIENT_ID = "cb811bccb65f9f25d74430e1cca02fed3a3c1deaccfe2ebfb1b52b7eb68cd284"  # public, from app-config.json
FAMILIES = ["COMPTES", "EPARGNE", "CREDITS", "PLACEMENTS", "ASSURANCES", "CARTES", "SERVICES"]

# Values kept verbatim in the report when they look like enum codes.
ENUM_KEYS = {
    "step", "key", "af", "af_securipass_validation_status", "code_grande_famille",
    "grande_famille", "famille", "type", "statut", "status", "code_produit",
    "code_famille_produit", "code_sous_famille", "nature", "sens", "devise",
    "code_devise", "id_parcours", "type_operation", "libelle_type_operation_court",
    "categorie", "code_categorie", "type_compte", "code_type_compte", "ssoType",
    "role", "code_role", "marche", "marche_derive", "cdo_niveau3", "cdo_niveau4",
    "code_role_intervenant_contrat", "sso", "context_token_status",
    "interstitials", "landingPage", "mpeSsoVersion",
}
ENUM_RE = re.compile(r"^[A-Z0-9_\-]{1,80}$|^[a-z_]{1,40}$|^\d{5,8}$")
ISIN_RE = re.compile(r"[A-Z]{2}[A-Z0-9]{9}\d")
# Holdings-like API words, and words of paths the probe must never call.
SEC_WORDS = r"portefeuille|positions|valorisation|titres?|lignes|supports|instruments|encours|comptes-titres|(?<![a-z])pea(?![a-z])|assets|holdings"
SEC_STRONG_RE = re.compile(r"positions|portefeuille|valorisation|lignes|holdings", re.I)
# Journey ids are site structure (TITR, detail-epargne-pel-v2): kept, unless they
# carry a long digit run or look like an ISIN.
ID_PARCOURS_RE = re.compile(r"^(?!.*\d{5})[A-Za-z][A-Za-z0-9_\-]{0,79}$")
FORBIDDEN_RE = re.compile(r"order|ordre|achat|vente|souscri|arbitrage|virement|transfer|subscribe|buy|sell|delete|update", re.I)
SEC_GET_CAP = 8
FR_MONTHS = ("janvier", "février", "fevrier", "mars", "avril", "mai", "juin", "juillet",
             "août", "aout", "septembre", "octobre", "novembre", "décembre", "decembre")


class Stop(Exception):
    """Ends the run cleanly, with a reason recorded in the report."""


# --------------------------------------------------------------------------- shapes

class Shaper:
    def __init__(self) -> None:
        self.secrets: set[str] = set()   # every scalar seen in a response, for the leak guard
        self.enums_kept: set[str] = set()

    def _remember(self, v) -> None:
        s = str(v).strip()
        if s.startswith(("http://", "https://")):
            # The report keeps scheme, host and a digit-masked path of URLs; only
            # their query values and path ids can be personal.
            u = urllib.parse.urlsplit(s)
            for vals in urllib.parse.parse_qs(u.query).values():
                for x in vals:
                    if len(x) >= 4:
                        self.secrets.add(x)
            return
        if len(s) >= 4:
            self.secrets.add(s)

    def mask(self, s: str) -> str:
        if ISIN_RE.fullmatch(s):
            return "str<isin>"
        low = s.lower()
        if any(re.search(rf"\b{m}\b", low) for m in FR_MONTHS):
            # Keep the format, drop the value: digits -> 9, month name -> <mois>,
            # any other word -> its length in 'a' (weekday names keep their shape only).
            def tok(m_):
                w = m_.group(0)
                if w.isdigit():
                    return "9" * len(w)
                return "<mois>" if w.lower() in FR_MONTHS else "a" * len(w)
            return f"str<date-words:{re.sub(r'[0-9]+|[A-Za-zÀ-ÿ]+', tok, s)}>"
        if re.fullmatch(r"\d{4}-\d{2}-\d{2}([T ][\d:.]+(Z|[+-]\d{2}:?\d{2})?)?", s):
            return "str<iso-date>"
        if re.fullmatch(r"\d{13}", s):
            return "str<epoch-ms>"
        if re.fullmatch(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}", s, re.I):
            return "str<uuid>"
        if s.startswith(("http://", "https://")):
            u = urllib.parse.urlsplit(s)
            return f"str<url:{u.scheme}://{u.hostname}{self.mask_url_path(u.hostname, u.path)}{'?' + ','.join(sorted(urllib.parse.parse_qs(u.query))) if u.query else ''}>"
        if re.fullmatch(r"-?\d+([.,]\d+)?", s):
            return "str<number>"
        if re.fullmatch(r"\d+", s):
            return f"str<digits:{len(s)}>"
        return f"str<len:{len(s)}>"

    @staticmethod
    def mask_url_path(host: str | None, path: str) -> str:
        """The bank's own routes are the same for every member: keep them, digits
        masked. Any other host (merchant logos, partners) can name who the member
        pays, so its path is dropped entirely."""
        if host and (host == "credit-agricole.fr" or host.endswith(".credit-agricole.fr")):
            return re.sub(r"[0-9]+", "9", path)
        return "/<path>" if path not in ("", "/") else path

    def shape(self, v, key: str | None = None, depth: int = 0):
        if depth > 12:
            return "<deep>"
        if v is None:
            return "null"
        if isinstance(v, bool):
            return "bool"
        if isinstance(v, (int, float)):
            self._remember(v)
            return "int" if isinstance(v, int) else "float"
        if isinstance(v, str):
            keep = ID_PARCOURS_RE.match(v) if key == "id_parcours" else key in ENUM_KEYS and ENUM_RE.match(v)
            if keep and not ISIN_RE.fullmatch(v):
                self.enums_kept.add(v)
                return f"enum:{v}"
            self._remember(v)
            return self.mask(v)
        if isinstance(v, list):
            if not v:
                return {"__list__": 0}
            merged = None
            for item in v[:50]:
                merged = self.merge(merged, self.shape(item, key, depth + 1))
            for item in v[50:]:
                self.shape(item, key, depth + 1)  # still feed the leak guard
            return {"__list__": len(v), "item": merged}
        if isinstance(v, dict):
            out = {}
            for k, x in v.items():
                if isinstance(k, str) and ISIN_RE.fullmatch(k):  # holdings keyed by ISIN
                    self._remember(k)
                    out["<isin>"] = self.merge(out.get("<isin>"), self.shape(x, k, depth + 1))
                else:
                    out[k] = self.shape(x, k, depth + 1)
            return out
        return type(v).__name__

    @staticmethod
    def _marker(x, name: str) -> bool:
        return isinstance(x, dict) and name in x and len(x) == 1

    def merge(self, a, b):
        if a is None:
            return b
        if a == b:
            return a
        # Markers are not object fields: unwrap them before comparing structures,
        # or a later merge reads {"__optional__": ...} as a list of alternatives.
        if self._marker(a, "__optional__") or self._marker(b, "__optional__"):
            ua = a["__optional__"] if self._marker(a, "__optional__") else a
            ub = b["__optional__"] if self._marker(b, "__optional__") else b
            return {"__optional__": self.merge(ua, ub)}
        if self._marker(a, "__oneof__") or self._marker(b, "__oneof__"):
            return self._oneof(a, b)
        if isinstance(a, dict) and isinstance(b, dict) and "__list__" not in a and "__list__" not in b:
            out = {}
            for k in sorted(set(a) | set(b), key=lambda k: (k not in a, k)):
                if k in a and k in b:
                    out[k] = self.merge(a[k], b[k])
                else:
                    v = a[k] if k in a else b[k]
                    out[k] = v if self._marker(v, "__optional__") else {"__optional__": v}
            return out
        if isinstance(a, dict) and isinstance(b, dict) and "__list__" in a and "__list__" in b:
            return {"__list__": f"{a['__list__']}|{b['__list__']}", "item": self.merge(a.get("item"), b.get("item"))}
        return self._oneof(a, b)

    def _oneof(self, a, b):
        alts = set()
        for x in (a, b):
            if isinstance(x, dict) and "__oneof__" in x:
                alts.update(x["__oneof__"])
            else:
                alts.add(json.dumps(x, sort_keys=True, ensure_ascii=False))
        alts = sorted(alts)
        if len(alts) > 30 and all(not s.startswith("{") for s in alts):
            alts = alts[:30] + [f"<{len(alts) - 30} more>"]
        return {"__oneof__": alts}


# --------------------------------------------------------------------------- http

class Client:
    def __init__(self, shaper: Shaper, report: dict, host_map: dict[str, str] | None = None) -> None:
        self.jar = http.cookiejar.CookieJar()
        self.shaper = shaper
        self.report = report
        self.host_map = host_map or {}
        self.t0 = time.monotonic()

        class NoRedirect(urllib.request.HTTPRedirectHandler):
            def redirect_request(self, *a, **k):
                return None

        self.opener = urllib.request.build_opener(
            urllib.request.HTTPCookieProcessor(self.jar), NoRedirect())

    def _real(self, url: str) -> str:
        u = urllib.parse.urlsplit(url)
        if u.hostname in self.host_map:
            base = self.host_map[u.hostname].rstrip("/")
            return base + "/" + u.hostname + u.path + (("?" + u.query) if u.query else "")
        return url

    def cookie(self, name: str, host: str) -> str | None:
        """Value of the most specific cookie `name` the browser would send to `host`."""
        best = None
        for c in self.jar:
            d = c.domain.lstrip(".")
            if c.name == name and (host == d or host.endswith("." + d) or c.domain in ("127.0.0.1", "localhost")):
                if best is None or len(d) > len(best.domain.lstrip(".")):
                    best = c
        return best.value if best else None

    def cookie_names(self) -> list[dict]:
        out = []
        for c in self.jar:
            out.append({"name": c.name, "domain": c.domain if not self.host_map else "<mock>",
                        "path": c.path, "secure": c.secure,
                        "expires_in_s": (int(c.expires - time.time()) if c.expires else None)})
        return sorted(out, key=lambda d: (d["domain"], d["name"]))

    def request(self, label: str, method: str, url: str, *, body=None, headers=None,
                accept: str = "application/json", record_body: bool = True, record: bool = True,
                report_path: str | None = None):
        h = {"User-Agent": UA, "Accept": accept, "Accept-Language": "fr-FR,fr;q=0.9"}
        if headers:
            h.update(headers)
        data = None
        if body is not None:
            data = json.dumps(body).encode()
            h["Content-Type"] = "application/json"
        req = urllib.request.Request(self._real(url), data=data, method=method, headers=h)
        start = time.monotonic()
        try:
            resp = self.opener.open(req, timeout=45)
            status, rh, raw = resp.status, resp.headers, resp.read()
        except urllib.error.HTTPError as e:
            status, rh, raw = e.code, e.headers, e.read()
        except urllib.error.URLError as e:
            raise Stop(f"network error at {label}: {e.reason}") from None
        self.last_raw = raw
        if not record:
            return status, rh, None, None
        elapsed = round((time.monotonic() - start) * 1000)
        u = urllib.parse.urlsplit(url)
        ctype = (rh.get("Content-Type") or "").split(";")[0]
        entry = {
            "label": label, "t_s": round(time.monotonic() - self.t0, 1),
            "method": method, "host": u.hostname, "path": report_path or re.sub(r"/\d{6,}", "/<id>", u.path),
            "query_keys": sorted(urllib.parse.parse_qs(u.query, keep_blank_values=True)),
            "request_body_keys": sorted(body) if isinstance(body, dict) else None,
            "status": status, "ms": elapsed, "content_type": ctype,
            "set_cookie_names": sorted({c.split("=", 1)[0].strip() for c in rh.get_all("Set-Cookie") or []}),
        }
        loc = rh.get("Location")
        if loc:
            lu = urllib.parse.urlsplit(urllib.parse.urljoin(url, loc))
            entry["location"] = {"host": lu.hostname, "path": lu.path,
                                 "query_keys": sorted(urllib.parse.parse_qs(lu.query, keep_blank_values=True))}
        parsed = None
        if raw:
            if "json" in ctype or raw[:1] in (b"{", b"["):
                try:
                    parsed = json.loads(raw)
                except ValueError:
                    parsed = None
            if record_body:
                if parsed is not None:
                    entry["body_shape"] = self.shaper.shape(parsed)
                else:
                    entry["body"] = f"<{ctype or 'unknown'} {len(raw)} bytes>"
                    if status >= 400 and len(raw) <= 200:
                        # Short error texts ("Interstitial block: ...") say why a call
                        # was refused; digits are masked like everywhere else.
                        entry["body_text"] = re.sub(r"\d", "9", raw.decode("utf-8", "replace"))
        else:
            entry["body"] = "<empty>"
        self.report["requests"].append(entry)
        print(f"  {status} {method} {u.hostname}{report_path or u.path}  [{label}]", file=sys.stderr)
        return status, rh, parsed, (urllib.parse.urljoin(url, loc) if loc else None)


# --------------------------------------------------------------------------- flow

def code_location(e: BaseException) -> str:
    """Where an exception was raised, as function:line hops (never its message,
    which may quote bank data)."""
    tb, where = e.__traceback__, []
    while tb:
        where.append(f"{tb.tb_frame.f_code.co_name}:{tb.tb_lineno}")
        tb = tb.tb_next
    return " > ".join(where[-6:])


def b64_nav_context(ctx: dict) -> str:
    # Same as the site: encodeURI(btoa(JSON.stringify(ctx)))
    return base64.b64encode(json.dumps(ctx, separators=(",", ":")).encode()).decode()


class Probe:
    def __init__(self, args, host_map=None, inputs=None) -> None:
        self.args = args
        self.shaper = Shaper()
        self.report: dict = {"probe": "ca_probe.py", "version": 1,
                             "started_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                             "options": {"keepalive_minutes": args.keepalive_minutes,
                                         "authorize_endpoint": args.authorize_endpoint,
                                         "browser_metadata": args.browser_metadata},
                             "requests": [], "notes": []}
        self.http = Client(self.shaper, self.report, host_map)
        self.inputs = inputs  # for tests: dict of prepared answers
        self.on_partial = None  # called once after synthesis + detail-dav
        self.identifier: str | None = None
        self.cac_query: dict[str, list[str]] = {}
        self.ec = f"https://{HOST_EC}/bff/api"
        self.cac = f"https://{HOST_CAC}"
        self.redirect_uri = args.redirect_uri or f"https://{HOST_EC}/"

    # ----- input helpers (prompts go to the terminal, never into the report)
    def ask(self, prompt: str, secret: bool = False) -> str:
        if self.inputs is not None:
            return self.inputs[prompt]
        return getpass.getpass(prompt) if secret else input(prompt)

    def note(self, msg: str) -> None:
        self.report["notes"].append(msg)
        print(f"  · {msg}", file=sys.stderr)

    # ----- headers
    def ec_headers(self) -> dict:
        h = {"correlationId": str(uuid.uuid4()), "Origin": f"https://{HOST_EC}", "Referer": f"https://{HOST_EC}/"}
        x = self.http.cookie("XSRF-TOKEN", HOST_EC)
        if x:
            h["X-XSRF-TOKEN"] = x
        return h

    def cac_headers(self) -> dict:
        h = {"corr_id": str(uuid.uuid4()), "Origin": self.cac, "Referer": f"{self.cac}/fe/"}
        x = self.http.cookie("XSRF-TOKEN", HOST_CAC)
        if x:
            h["X-XSRF-TOKEN"] = x
        if self.identifier:
            h["X-Auth-Login"] = self.identifier
        return h

    def cac_bff(self, path: str) -> str:
        q = {k: v for k, v in self.cac_query.items()}
        q["fe"] = ["true"]
        return f"{self.cac}/bff/api/{path}?{urllib.parse.urlencode(q, doseq=True)}"

    # ----- steps
    def run(self) -> dict:
        try:
            self.step_ec_state()
            code, state = self.step_ca_connect_login()
            self.step_ec_login(code, state)
            self.step_synthesis()
            if not self.args.no_dav:
                try:
                    self.step_detail_dav()
                except Stop as e:  # the detail hop is optional: keep the rest of the run
                    self.report.setdefault("detail_dav", {})["result"] = f"stopped: {e}"
            if self.args.securities:
                try:
                    self.step_securities()
                except Stop as e:
                    self.report.setdefault("securities", {})["result"] = f"stopped: {e}"
                except Exception as e:  # exploratory step: a probe bug must not cost the rest of the run
                    self.report.setdefault("securities", {})["result"] = f"probe error {type(e).__name__} at {code_location(e)}"
            if self.on_partial:
                self.on_partial(self)
            if self.args.keepalive_minutes:
                self.step_keepalive_and_renewal()
            self.report["outcome"] = "ok"
        except Stop as e:
            self.report["outcome"] = f"stopped: {e}"
            print(f"\nArrêt : {e}", file=sys.stderr)
        except KeyboardInterrupt:
            self.report["outcome"] = "interrupted"
        except Exception as e:  # a probe bug must not lose the run: keep the report, say where
            # Type and code locations only: an exception message may quote bank data.
            self.report["outcome"] = f"probe error {type(e).__name__} at {code_location(e)}"
            print(f"\nErreur du probe : {self.report['outcome']}", file=sys.stderr)
        finally:
            try:
                if self.report.get("logged_in"):
                    self.http.request("logout", "POST", f"{self.ec}/security/standalonelogout", body={}, headers=self.ec_headers())
            except Stop:
                pass
            self.report["cookies_at_end"] = self.http.cookie_names()
            self.report["enum_values_kept"] = sorted(self.shaper.enums_kept)
        return self.report

    def step_ec_state(self) -> None:
        print("1. État de session de l'espace client", file=sys.stderr)
        st, _, body, _ = self.http.request("ec.security.user", "GET", f"{self.ec}/security/user", headers=self.ec_headers())
        if st != 200 or not isinstance(body, dict) or not body.get("state"):
            raise Stop("security/user did not return a state")
        self.state = body["state"]
        self.csid = body.get("csid")
        self.report["ec_user_has"] = sorted(body)

    def authorize_url(self, state: str) -> str:
        nav = {"marche_derive": "particulier", "code_charte": "V", "portail_origine": "PortailClient",
               "theme": "light", "exit_url": ""}
        if self.csid:
            nav["csid"] = self.csid
        q = {"client_id": CLIENT_ID, "redirect_uri": self.redirect_uri, "response_type": "code",
             "scope": "openid", "marche_derive": "particulier", "state": state,
             "structure_id": self.args.structure_id, "nav_context": b64_nav_context(nav)}
        if self.args.authorize_endpoint == "authorizeFallback":
            q["prompt"] = "login"
        return f"{self.cac}/{self.args.authorize_endpoint}?{urllib.parse.urlencode(q)}"

    def follow(self, label: str, url: str, max_hops: int = 8, target_host: str = HOST_EC):
        """Follow redirects by hand. Stops at a URL that carries code+state for
        `target_host` (not requested), or at a non-redirect answer."""
        for hop in range(max_hops):
            u = urllib.parse.urlsplit(url)
            q = urllib.parse.parse_qs(u.query)
            if u.hostname == target_host and "code" in q and "state" in q:
                return "callback", url, q
            st, _, body, loc = self.http.request(f"{label}#{hop}", "GET", url, accept="*/*", headers={"Referer": f"https://{target_host}/"})
            if st in (301, 302, 303, 307, 308) and loc:
                url = loc
                continue
            return "page", url, body
        raise Stop(f"too many redirects at {label}")

    def step_ca_connect_login(self):
        print("2. CA-Connect : authorize", file=sys.stderr)
        kind, url, _ = self.follow("cac.authorize", self.authorize_url(self.state))
        if kind == "callback":
            raise Stop("CA-Connect returned a code without login (unexpected for a fresh cookie jar)")
        u = urllib.parse.urlsplit(url)
        if u.hostname != HOST_CAC or not u.path.startswith("/fe"):
            raise Stop(f"authorize did not land on CA-Connect /fe/ (host {u.hostname}, path {u.path})")
        self.cac_query = urllib.parse.parse_qs(u.query, keep_blank_values=True)
        self.report["cac_fe_query_keys"] = sorted(self.cac_query)

        st, _, ctx, _ = self.http.request("cac.context", "GET", self.cac_bff("context"), headers=self.cac_headers())
        step = (ctx or {}).get("step")
        if step == "STRUCTURE_CHOICE":
            raise Stop("CA-Connect asks to choose a regional bank: the structure_id was not accepted")
        if step not in ("LOGIN_INITIATED", "LOGIN_KEYPAD_REQUESTED"):
            raise Stop(f"unexpected first step {step!r}")

        print("3. Identifiant", file=sys.stderr)
        ident = self.ask("Identifiant (11 chiffres) : ").strip()
        if not re.fullmatch(r"\d{6,16}", ident):
            raise Stop("identifier format not as expected (digits); nothing sent")
        self.identifier = ident
        self.shaper.secrets.add(ident)
        st, _, uresp, _ = self.http.request("cac.username", "POST", self.cac_bff("authentication/username"),
                                            body={"username": ident}, headers=self.cac_headers())
        if st != 200:
            raise Stop(f"username step answered {st}")
        if isinstance(uresp, dict) and uresp.get("captcha"):
            raise Stop("the bank asks for a captcha: log in once on the bank's website, then retry later")
        st, _, kp, _ = self.http.request("cac.keypad", "GET", self.cac_bff("authentication/keypad"), headers=self.cac_headers())
        layout = (kp or {}).get("keys_layout")
        if isinstance(layout, str):
            keys = [int(c) for c in layout if c.isdigit()]
        elif isinstance(layout, list):
            keys = [int(k) for k in layout]
        else:
            raise Stop("keypad answer has no keys_layout")
        self.report["keypad"] = {"keys_layout_type": type(layout).__name__, "count": len(keys),
                                 "is_permutation_of_0_9": sorted(keys) == list(range(10))}
        if sorted(keys) != list(range(10)):
            raise Stop("keys_layout is not a permutation of the 10 digits; refusing to guess positions")

        code = self.ask("Code personnel (6 chiffres, masqué) : ", secret=True)
        code2 = self.ask("Retape le code pour vérifier : ", secret=True)
        if code != code2 or not re.fullmatch(r"\d{6}", code):
            raise Stop("the two codes differ or are not 6 digits; nothing sent, no attempt used")
        positions = [keys.index(int(d)) for d in code]
        del code, code2
        body = {"identifiant": ident, "liste_touches": "[" + ",".join(map(str, positions)) + "]"}
        if self.args.browser_metadata:
            body["browserMetaData"] = {"navigatorUserAgent": UA, "navigatorLanguages": "fr-FR",
                                       "navigatorTimezone": "Europe/Paris", "navigatorCanvasFingerprint": "",
                                       "navigatorHardwareConcurrency": 8, "screenColordepth": 24}
        print("4. Login (une seule tentative)", file=sys.stderr)
        st, _, lresp, _ = self.http.request("cac.login", "POST", self.cac_bff("authentication/login"),
                                            body=body, headers=self.cac_headers())
        del positions, body
        return self.drive_steps(lresp)

    def errors_of(self, resp) -> list[str]:
        if isinstance(resp, dict) and isinstance(resp.get("errors"), list):
            return [e.get("key") for e in resp["errors"] if isinstance(e, dict)]
        return []

    def drive_steps(self, resp):
        """Walk the CA-Connect step machine until AUTHENTICATED + redirect_url."""
        seen = []
        deadline = time.monotonic() + 600
        while time.monotonic() < deadline:
            if not isinstance(resp, dict):
                raise Stop("CA-Connect answered without JSON")
            step, errs = resp.get("step"), self.errors_of(resp)
            seen.append({"step": step, "errors": errs})
            self.report["steps_seen"] = seen
            if errs:
                if "auth_keypad_ko" in errs:
                    raise Stop("wrong code (auth_keypad_ko). Not retried. Check the code before another run")
                if not step or step == "UNKNOWN" or any(e in ("auth_account_locked", "auth_suspended", "technical_error",
                                                               "auth_technical_error", "strong_auth_no_method_available",
                                                               "strong_auth_securipass_locked", "logged_out") for e in errs):
                    raise Stop(f"CA-Connect error {errs}")
            if resp.get("redirect_url"):
                kind, url, q = self.follow("cac.redirect", resp["redirect_url"])
                if kind != "callback":
                    raise Stop("redirect_url did not lead back to the customer space with a code")
                return q["code"][0], q["state"][0]
            if step == "AUTHENTICATED":
                raise Stop("AUTHENTICATED without redirect_url")
            if step and step.endswith("_INITIATED") and "STRONG_AUTHENTICATION" in step:
                af = resp.get("af") or []
                self.note(f"strong authentication requested ({step}), methods offered: {af}")
                kind = "choix" if len(af) > 1 else (af[0] if af else None)
                if kind == "choix":
                    pick = self.ask("Authentification forte : [s] SécuriPass ou [m] SMS ? ").strip().lower()
                    kind = "securipass" if pick.startswith("s") and "securipass" in af else "sms"
                if kind == "securipass":
                    _, _, resp, _ = self.http.request("cac.af.securipass.request", "GET", self.cac_bff("af/securipass/request"), headers=self.cac_headers())
                    continue
                if kind == "sms":
                    _, _, resp, _ = self.http.request("cac.af.confirmation", "POST", self.cac_bff("af/confirmation"), headers=self.cac_headers())
                    continue
                raise Stop(f"strong authentication method {kind!r} is not handled by the probe")
            if step and step.endswith("SECURIPASS_NOTIFICATION_REQUESTED"):
                print("   → Valide la notification SécuriPass sur ton téléphone…", file=sys.stderr)
                time.sleep(10 if len([s for s in seen if s["step"] == step]) == 1 else 5)
                _, _, resp, _ = self.http.request("cac.af.securipass.validate", "GET", self.cac_bff("af/securipass/validate"), headers=self.cac_headers())
                continue
            if step and ("SMS_OTP_REQUESTED" in step or "SMS_OTP_RETRY_REQUESTED" in step):
                otp = self.ask("Code reçu par SMS : ", secret=True).strip()
                if not re.fullmatch(r"\d{4,8}", otp):
                    raise Stop("SMS code format unexpected; nothing sent")
                _, _, resp, _ = self.http.request("cac.af.validate", "POST", self.cac_bff("af/validate"), body={"code_otp": otp}, headers=self.cac_headers())
                del otp
                continue
            if step == "NEW_DEVICE_STRONG_AUTHENTICATION_FINALIZED":
                _, _, resp, _ = self.http.request("cac.af.device.validate", "GET", self.cac_bff("af/device/validate"), headers=self.cac_headers())
                continue
            if step and step.endswith("_VALIDATED"):
                _, _, resp, _ = self.http.request("cac.context.after_af", "GET", self.cac_bff("context"), headers=self.cac_headers())
                continue
            raise Stop(f"unhandled step {step!r}")
        raise Stop("strong authentication not completed within 10 minutes")

    def step_ec_login(self, code: str, state: str) -> None:
        print("5. Espace client : security/login", file=sys.stderr)
        if state != self.state:
            self.note("state returned by CA-Connect differs from security/user state")
        q = urllib.parse.urlencode({"code": code, "state": state, "redirect_uri": self.redirect_uri})
        st, _, body, _ = self.http.request("ec.security.login", "GET", f"{self.ec}/security/login?{q}", headers=self.ec_headers())
        if st != 200:
            raise Stop(f"security/login answered {st}")
        self.report["logged_in"] = True
        self.login_mono = time.monotonic()
        st, _, user, _ = self.http.request("ec.security.user.after", "GET", f"{self.ec}/security/user", headers=self.ec_headers())
        # The site reads the post-login journey sequence before opening any journey;
        # without it the BFF answers 403 "Interstitial block". Read-only: the probe
        # never posts kyc/done or first_visit/done, which are the member's declarations.
        st, _, seq, _ = self.http.request("ec.interstitials.sequence", "GET",
                                          f"{self.ec}/interstitials/post_authentication_journey_sequence", headers=self.ec_headers())
        if isinstance(seq, dict):
            self.report["interstitials"] = {"status": st, "pending": [x if isinstance(x, str) and ENUM_RE.match(x) else "<other>" for x in (seq.get("interstitials") or [])],
                                            "isKYCRequired": seq.get("isKYCRequired"), "isMpeRequired": seq.get("isMpeRequired")}
        exp = self.http.cookie("SESSION_EXPIRES_AT", HOST_EC)
        if exp and exp.isdigit():
            self.expires_in = int(exp) / 1000 - time.time()
            self.report["session_expires_in_s_after_login"] = round(self.expires_in)
        else:
            self.expires_in = None

    def step_synthesis(self) -> None:
        print("6. Synthèse (lecture seule)", file=sys.stderr)
        empty = []
        self.synth_bodies = {}
        for fam in FAMILIES:
            st, _, body, _ = self.http.request(f"ec.synthesis.data.{fam}", "GET",
                                               f"{self.ec}/synthesis/contract/data?code_grande_famille={fam}", headers=self.ec_headers())
            self.synth_bodies[fam] = body
            if body in (None, [], {}):
                empty.append(fam)
        self.report["families_empty"] = empty
        fams = "&".join(f"code_grande_famille={f}" for f in FAMILIES[:5])
        self.http.request("ec.synthesis.contract", "GET", f"{self.ec}/synthesis/contract?{fams}", headers=self.ec_headers())
        self.http.request("ec.synthesis.data.multi", "GET", f"{self.ec}/synthesis/contract/data?{fams}", headers=self.ec_headers())
        self.http.request("ec.synthesis.cartes.differes", "GET", f"{self.ec}/synthesis/cartes/differes", headers=self.ec_headers())
        st, _, sm, _ = self.http.request("ec.navigation.sitemap", "GET", f"{self.ec}/navigation/sitemap", headers=self.ec_headers())
        # Keep only the journey ids and the hosts they open: needed for the detail hops.
        ids = []
        self.journey_urls: dict[str, str] = {}
        def walk(o):
            if isinstance(o, dict):
                pid = o.get("id_parcours") or o.get("idParcours") or o.get("id")
                url = (o.get("remote") or {}).get("url_parcours") if isinstance(o.get("remote"), dict) else o.get("url_parcours")
                if isinstance(pid, str) and isinstance(url, str):
                    ids.append({"id": pid, "host": urllib.parse.urlsplit(url).hostname})
                    self.journey_urls.setdefault(pid, url)  # memory only, for the detail hop
                for v in o.values():
                    walk(v)
            elif isinstance(o, list):
                for v in o:
                    walk(v)
        walk(sm)
        self.report["sitemap_journeys"] = sorted({(d["id"], d["host"]) for d in ids})
        for d in ids:  # ids and hosts are site structure, not account data
            self.shaper.secrets.discard(d["id"])

    # ------------------------------------------------------------------ detail-dav

    def pick_current_account(self):
        """First current-account item of the synthèse that the site would open in
        detail-dav: it carries id_parcours, numero_compte and id_element_contrat."""
        found = []
        def walk(o):
            if isinstance(o, dict):
                if o.get("numero_compte") and o.get("id_element_contrat") is not None:
                    found.append(o)
                for v in o.values():
                    walk(v)
            elif isinstance(o, list):
                for v in o:
                    walk(v)
        walk(self.synth_bodies.get("COMPTES"))
        for it in found:
            if str(it.get("id_parcours", "")).upper() == "DETAIL-COMPTE-DAV":
                return it
        for it in found:
            if "DAV" in str(it.get("id_parcours", "")).upper():
                return it
        return found[0] if found else None

    def step_detail_dav(self) -> None:
        print("7. Détail du compte courant (detail-dav, lecture seule)", file=sys.stderr)
        dav = {}
        self.report["detail_dav"] = dav
        item = self.pick_current_account()
        if not item:
            dav["result"] = "no current-account item with numero_compte/id_element_contrat in the synthèse"
            return
        dav["item_has"] = sorted(k for k in ("id_parcours", "numero_compte", "id_element_contrat") if k in item)
        pid = item.get("id_parcours") or "DETAIL-COMPTE-DAV"
        # Same body as the site: nav_context is the JSON string of
        # {"contexte_specifique": {numero_compte, id_element_contrat}} (kv.encapsulate).
        spec = {k: item[k] for k in ("numero_compte", "id_element_contrat") if item.get(k) is not None}
        body = {"id_parcours": pid, "nav_context": json.dumps({"contexte_specifique": spec}, separators=(",", ":"))}
        st, _, v1, _ = self.http.request("ec.context.sso.v1", "POST", f"{self.ec}/context/sso/v1",
                                         body=body, headers=self.ec_headers())
        if st != 200 or not isinstance(v1, dict) or not v1.get("context_id"):
            dav["result"] = f"sso/v1 answered {st} without context_id"
            return
        url = self.journey_urls.get(pid)
        if not url:
            dav["result"] = f"journey {pid} not in the sitemap"
            return
        page = self.journey_page_url(url, v1)
        host = urllib.parse.urlsplit(url).hostname
        kind, final, _ = self.follow("dav.page", page, target_host=host)
        html = (self.http.last_raw or b"").decode("utf-8", "replace")
        fu = urllib.parse.urlsplit(final)
        if fu.hostname != host:
            dav["result"] = f"the journey page moved to another host ({fu.hostname})"
            return
        m = re.search(r'<base href="([^"]*)"', html)
        base = urllib.parse.urljoin(final, m.group(1) if m else "./")
        dav["base_path"] = re.sub(r"[0-9]+", "9", urllib.parse.urlsplit(base).path)
        cfg = self.fetch_public_config(base)
        dav["config_keys"] = sorted(cfg) if cfg else None
        if self.args.js_dir:
            dav["js_bff_like_paths"], dav["js_files_saved"] = self.save_and_scan_js(html, base, self.args.js_dir)
        else:
            dav["js_bff_like_paths"] = []
        if not cfg or not cfg.get("bffRootUrl") or not cfg.get("clientId"):
            dav["result"] = "journey config without bffRootUrl/clientId"
            return
        # Same substitution as the journey's replaceCr(): $1 is the first path segment
        # of the page (the regional bank identifier).
        seg = urllib.parse.urlsplit(final).path.split("/")[1]
        env = json.loads(json.dumps(cfg).replace("$1", seg))
        dav["bff_root_pattern"] = cfg["bffRootUrl"]
        if not self.journey_login(dav, host, env):
            return
        self.dav_context_and_operations(dav, host, env["bffRootUrl"].rstrip("/"), v1)

    @staticmethod
    def journey_page_url(url: str, v1: dict | None) -> str:
        """The site's iframe URL: url_parcours + context_id, sso=AzCode, nav_context_id
        (the bare url_parcours without an sso/v1 answer)."""
        if not v1:
            return url
        params = {"context_id": v1["context_id"], "sso": "AzCode"}
        if v1.get("nav_context_id"):
            params["nav_context_id"] = v1["nav_context_id"]
        u = urllib.parse.urlsplit(url)
        q = urllib.parse.parse_qsl(u.query) + list(params.items())
        return urllib.parse.urlunsplit((u.scheme, u.netloc, u.path, urllib.parse.urlencode(q), ""))

    def fetch_public_config(self, base: str, prefix: str = "dav"):
        for rel in ("assets/configuration/app-config.json", "assets/config/app-config.json"):
            st, _, _, _ = self.http.request(f"{prefix}.app-config", "GET", urllib.parse.urljoin(base, rel), record_body=False)
            if st == 200:
                try:
                    return json.loads(self.http.last_raw)
                except ValueError:
                    pass
        return None

    DAV_WORDS = r"operations|context|security|compte|comptes|solde|ecritures|mouvements"

    def save_and_scan_js(self, html: str, base: str, js_dir: str, words: str = DAV_WORDS,
                         prefix: str = "dav", lead: bool = False) -> tuple[list[str], int]:
        """Save the journey's static JavaScript (public bundles, no account data) for
        offline reading ('' js_dir: read only), and list the API-like paths it names.
        Returns (paths, files read)."""
        if js_dir:
            os.makedirs(js_dir, exist_ok=True)
        # lead: also paths built on a base variable (`${this.bff}/x/positions`) or with
        # up to two segments before the word (/clients/${id}/positions).
        head = (r'(?:\$\{[^}`"\'\s]{1,40}\})?/?(?:bff/)?(?:api/)?(?:(?:[A-Za-z0-9_\-]+|\$\{[^}`"\'\s]{1,40}\})/){0,2}'
                if lead else r'(?:/?bff)?/?(?:api/)?(?:v\d+/)?')
        path_re = re.compile(r'[`"\'](' + head + r'(?:' + words + r')[A-Za-z0-9_\-/${}.]*)[`"\']')
        queue = re.findall(r'(?:src|href)="([^"]+\.js)"', html)
        seen, paths, saved = set(), set(), 0
        while queue and saved < 400:
            name = queue.pop()
            if name in seen or name.startswith(("http://", "https://")) and urllib.parse.urlsplit(name).hostname != urllib.parse.urlsplit(base).hostname:
                continue
            seen.add(name)
            st, _, _, _ = self.http.request(f"{prefix}.js", "GET", urllib.parse.urljoin(base, name), accept="*/*", record=False)
            if st != 200:
                continue
            js = (self.http.last_raw or b"").decode("utf-8", "replace")
            if js_dir:
                with open(os.path.join(js_dir, os.path.basename(name)), "w", encoding="utf-8") as f:
                    f.write(js)
            saved += 1
            queue += [x for x in re.findall(r'["\'`]\.?/?([A-Za-z0-9_.-]*-[A-Za-z0-9_]{6,}\.js)["\'`]', js) if x not in seen]
            for p_ in path_re.findall(js):
                if len(p_) <= 80:
                    paths.add(p_)
        return sorted(paths), saved

    def journey_headers(self, host: str) -> dict:
        h = {"correlationId": str(uuid.uuid4()), "Origin": f"https://{host}", "Referer": f"https://{host}/"}
        x = self.http.cookie("XSRF-TOKEN", host)
        if x:
            h["X-XSRF-TOKEN"] = x
        return h

    def journey_login(self, dav: dict, host: str, env: dict, prefix: str = "dav", name: str = "detail-dav") -> bool:
        """A product journey's own login, as detail-dav's JS does it (standalone auth library):
        standalone logout, security/user -> state, CA-Connect authorize with the
        journey's client_id (silent: the CA-Connect session is alive), then
        POST security/login {code, state, redirectUrl}."""
        bff = env["bffRootUrl"].rstrip("/")
        user_path = "/" + env.get("userPath", "/security/user").lstrip("/")
        login_path = "/" + env.get("loginPath", "/security/login").lstrip("/")
        logout_path = "/" + env.get("logoutPath", "/security/standalonelogout").lstrip("/")
        self.http.request(f"{prefix}.security.standalonelogout", "POST", f"{bff}{logout_path}", body={}, headers=self.journey_headers(host))
        st, _, user, _ = self.http.request(f"{prefix}.security.user", "GET", f"{bff}{user_path}", headers=self.journey_headers(host))
        if isinstance(user, dict) and user.get("sid"):
            dav["login"] = "already authenticated"
            return True
        if not (isinstance(user, dict) and user.get("state")):
            dav["result"] = f"{name} security/user answered {st} without state"
            return False
        self.shaper.secrets.add(env["clientId"])
        xu = urllib.parse.urlsplit(env.get("xConnectUrl") or f"{self.cac}/authorize")
        xbase = (f"{xu.scheme}://{xu.netloc}{xu.path}").replace("/authorize", "").rstrip("/")
        redirect = env.get("redirectUrl")
        q = {"client_id": env["clientId"], "redirect_uri": redirect, "response_type": "code", "scope": "openid",
             "marche_derive": env.get("marche", "particulier"), "state": user["state"]}
        kind, _, cq = self.follow(f"{prefix}.authorize", f"{xbase}/authorize?{urllib.parse.urlencode(q)}", target_host=host)
        if kind != "callback":
            dav["result"] = f"CA-Connect did not return a code for {name} (silent SSO failed)"
            return False
        body = {"code": cq["code"][0], "state": cq["state"][0], env.get("redirectUriParameterName", "redirectUrl"): redirect}
        if str(env.get("loginMethod", "POST")).upper() == "GET":
            st, _, _, _ = self.http.request(f"{prefix}.security.login", "GET", f"{bff}{login_path}?{urllib.parse.urlencode(body)}", headers=self.journey_headers(host))
        else:
            st, _, _, _ = self.http.request(f"{prefix}.security.login", "POST", f"{bff}{login_path}", body=body, headers=self.journey_headers(host))
        dav["login"] = f"security/login {st}"
        return st == 200

    def dav_context_and_operations(self, dav: dict, host: str, bff: str, v1: dict) -> None:
        # The journey reads its launch context first (contextId + navContextId from sso/v1).
        q = {"contextId": v1["context_id"]}
        if v1.get("nav_context_id"):
            q["navContextId"] = v1["nav_context_id"]
        st, _, _, _ = self.http.request("dav.context", "GET", f"{bff}/context?{urllib.parse.urlencode(q)}", headers=self.journey_headers(host))
        dav["context_status"] = st
        status = {}
        for name in ("compte/detail", "operations/a-venir/information", "operations/a-venir/detail"):
            st, _, _, _ = self.http.request(f"dav.{name}", "GET", f"{bff}/{name}", headers=self.journey_headers(host))
            status[name] = st
        # operations/imputees: the site calls the same URL again for "more"; each answer
        # is cumulative (operationBlocs, nombreOperations, hasNext). Two calls at most.
        pages = []
        for i in range(2):
            st, _, body, _ = self.http.request(f"dav.operations/imputees#{i}", "GET", f"{bff}/operations/imputees", headers=self.journey_headers(host))
            status[f"operations/imputees#{i}"] = st
            if st != 200 or not isinstance(body, dict):
                break
            blocs = body.get("operationBlocs") or []
            pages.append({"blocs": len(blocs), "operations": sum(len(b.get("operationDetails") or []) for b in blocs if isinstance(b, dict)),
                          "hasNext": body.get("hasNext"), "hasError": body.get("hasError"),
                          "nombreOperations_is_int": isinstance(body.get("nombreOperations"), int)})
            if not body.get("hasNext"):
                break
        dav["operations_status"] = status
        dav["imputees_pages"] = pages
        dav["result"] = "done"

    # ------------------------------------------------------------------ securities

    def journey_url(self, pid) -> str | None:
        if not isinstance(pid, str):
            return None
        if pid in self.journey_urls:
            return self.journey_urls[pid]
        for k, v in self.journey_urls.items():
            if k.lower() == pid.lower():
                return v
        return None

    def placement_items(self) -> list[dict]:
        found = []
        def walk(o):
            if isinstance(o, dict):
                if "code_produit" in o:
                    found.append(o)
                for v in o.values():
                    walk(v)
            elif isinstance(o, list):
                for v in o:
                    walk(v)
        walk(getattr(self, "synth_bodies", {}).get("PLACEMENTS"))
        return found

    @staticmethod
    def enum_or_other(v) -> str | None:
        if v is None:
            return None
        if isinstance(v, str) and ENUM_RE.match(v) and not ISIN_RE.fullmatch(v):
            return v
        return "<other>"

    def step_securities(self) -> None:
        print("7b. Titres : PEA-PME et compte-titres (lecture seule)", file=sys.stderr)
        sec: dict = {"placements": [], "journeys": {}}
        self.report["securities"] = sec
        items = self.placement_items()
        for it in items:
            pid = it.get("id_parcours")
            url = self.journey_url(pid)
            sec["placements"].append({
                "code_produit": self.enum_or_other(it.get("code_produit")),
                # journey ids are site structure: kept by the Shaper or listed in the sitemap
                "id_parcours": pid if pid in self.shaper.enums_kept or pid in self.journey_urls else self.enum_or_other(pid),
                "journey_host": urllib.parse.urlsplit(url).hostname if url else None,
                "item_has": sorted(k for k in ("id_parcours", "numero_compte", "id_element_contrat") if k in it)})
        for code in ("00934", "00026"):
            item = next((it for it in items if it.get("code_produit") == code), None)
            if item is None:
                continue
            j: dict = {}
            sec["journeys"][code] = j
            try:
                self.securities_journey(j, item, f"sec.{code}", os.path.join(self.args.securities_js_dir, code) if self.args.securities_js_dir else "")
            except Stop as e:
                j["result"] = f"stopped: {e}"
            except Exception as e:  # the shapes are unknown: keep the other journey and the run
                j["result"] = f"probe error {type(e).__name__} at {code_location(e)}"
        sec["result"] = "done" if items else "no PLACEMENTS item with code_produit in the synthèse"

    def securities_journey(self, j: dict, item: dict, prefix: str, js_dir: str) -> None:
        pid = item.get("id_parcours")
        if not pid:
            j["result"] = "item without id_parcours"
            return
        spec = {k: item[k] for k in ("numero_compte", "id_element_contrat") if item.get(k) is not None}
        body = {"id_parcours": pid, "nav_context": json.dumps({"contexte_specifique": spec}, separators=(",", ":"))}
        st, _, v1, _ = self.http.request(f"{prefix}.sso.v1", "POST", f"{self.ec}/context/sso/v1", body=body, headers=self.ec_headers())
        j["sso_v1_status"] = st
        if st == 200 and isinstance(v1, dict) and v1.get("context_id"):
            j["sso"] = "v1"
        else:
            v1 = None
            st2, _, v2, _ = self.http.request(f"{prefix}.sso.v2", "POST", f"{self.ec}/context/sso/v2", body=body, headers=self.ec_headers())
            j["sso_v2_status"] = st2
            j["sso_v2_keys"] = sorted(v2) if isinstance(v2, dict) else (None if v2 is None else type(v2).__name__)
            if st2 != 200 or not isinstance(v2, dict):
                j["result"] = f"sso/v1 answered {st} without context_id, sso/v2 answered {st2}"
                return
            if v2.get("context_id"):
                v1, j["sso"] = v2, "v2 with context_id"
            else:
                # How the customer space hands a v2 token to the frame is not known:
                # load the bare page only, for its public config and JavaScript.
                j["sso"] = "v2: token hand-off unknown, bare page loaded"
        url = self.journey_url(pid)
        if not url:
            j["result"] = "journey not in the sitemap"
            return
        host = urllib.parse.urlsplit(url).hostname
        _, final, _ = self.follow(f"{prefix}.page", self.journey_page_url(url, v1), target_host=host)
        j["page_status"] = self.report["requests"][-1]["status"]
        html = (self.http.last_raw or b"").decode("utf-8", "replace")
        fu = urllib.parse.urlsplit(final)
        if fu.hostname != host:
            j["result"] = f"the journey page moved to another host ({fu.hostname})"
            return
        m = re.search(r'<base href="([^"]*)"', html)
        j["base_href_found"] = bool(m)
        base = urllib.parse.urljoin(final, m.group(1) if m else "./")
        j["base_path"] = re.sub(r"[0-9]+", "9", urllib.parse.urlsplit(base).path)
        cfg = self.fetch_public_config(base, prefix)
        j["config_keys"] = sorted(cfg) if isinstance(cfg, dict) else None
        paths, j["js_files_read"] = self.save_and_scan_js(html, base, js_dir, words=f"{self.DAV_WORDS}|{SEC_WORDS}", prefix=prefix, lead=True)
        j["js_api_like_paths"] = paths
        if not isinstance(cfg, dict) or not cfg.get("bffRootUrl") or not cfg.get("clientId"):
            j["result"] = "journey config without bffRootUrl/clientId"
            return
        seg = fu.path.split("/")[1] if fu.path.count("/") >= 1 else ""
        env = json.loads(json.dumps(cfg).replace("$1", seg))
        j["bff_root_pattern"] = cfg["bffRootUrl"]
        if not self.journey_login(j, host, env, prefix, name=prefix):
            return
        bff = env["bffRootUrl"].rstrip("/")
        ctx = None
        if v1:
            q = {"contextId": v1["context_id"]}
            if v1.get("nav_context_id"):
                q["navContextId"] = v1["nav_context_id"]
            st, _, ctx, _ = self.http.request(f"{prefix}.context", "GET", f"{bff}/context?{urllib.parse.urlencode(q)}",
                                              headers=self.journey_headers(host))
            j["context_status"] = st
            j["context_shape"] = self.report["requests"][-1].get("body_shape")
        else:
            j["context_status"] = "skipped: no context_id"
        self.securities_gets(j, host, bff, paths, item, v1, ctx, prefix)
        j["result"] = "done"

    @staticmethod
    def bff_target(bff: str, path: str) -> str | None:
        """Absolute URL of a JS path under the journey's BFF root, or None."""
        root = urllib.parse.urlsplit(bff)
        if path.startswith(("http://", "https://")):
            u = urllib.parse.urlsplit(path)
            ok = (u.scheme, u.hostname) == (root.scheme, root.hostname) and (u.path + "/").startswith(root.path.rstrip("/") + "/")
            return path if ok else None
        rel = path.lstrip("/")
        segs = [x for x in root.path.split("/") if x]
        for i in range(len(segs)):  # JS paths may repeat the root's tail ("bff/api/...")
            tail = "/".join(segs[i:]) + "/"
            if rel.startswith(tail):
                rel = rel[len(tail):]
                break
        return f"{bff}/{rel}"

    def securities_gets(self, j: dict, host: str, bff: str, paths: list[str], item: dict, v1, ctx, prefix: str) -> None:
        """Read-only GETs of holdings-like paths named by the journey's JavaScript."""
        values: dict[str, str] = {}
        def add(k, v):
            if isinstance(v, (str, int)) and not isinstance(v, bool) and str(v):
                values.setdefault(re.sub(r"[^a-z0-9]", "", str(k).lower()), str(v))
        level = [ctx]  # breadth first: top-level names win over nested ones
        for _ in range(4):
            nxt = []
            for o in level:
                if isinstance(o, dict):
                    for k, v in o.items():
                        add(k, v)
                        nxt.append(v)
                elif isinstance(o, list):
                    nxt += o[:20]
            level = nxt
        for k in ("numero_compte", "id_element_contrat"):
            add(k, item.get(k))
        if v1:
            add("contextId", v1.get("context_id"))
            add("navContextId", v1.get("nav_context_id"))
        ph_re = re.compile(r"\$\{([^}]*)\}|\{([A-Za-z_][A-Za-z0-9_]*)\}")
        gets, skipped, n = [], [], 0
        sec_re = re.compile(SEC_WORDS, re.I)
        def rank(t):  # the cap is small: strongest words first, then fewest placeholders
            return (not SEC_STRONG_RE.search(t), len(ph_re.findall(t)), t)
        for tpl in sorted(set(paths), key=rank):
            if not sec_re.search(tpl):
                continue
            if FORBIDDEN_RE.search(tpl):
                skipped.append({"path": tpl, "why": "forbidden word"})
                continue
            if re.search(r"\.[A-Za-z0-9]{2,5}$", tpl) or re.match(r"(?:\$\{[^}]*\})?/?assets/", tpl):
                skipped.append({"path": tpl, "why": "static file"})
                continue
            missing = []
            def fill(m):
                name = (m.group(1) or m.group(2) or "").split(".")[-1].strip()
                v = values.get(re.sub(r"[^a-z0-9]", "", name.lower()))
                if v is None:
                    missing.append(name)
                    return m.group(0)
                return urllib.parse.quote(v, safe="")
            # A leading ${...} named like a base URL is the journey's BFF root.
            lead = re.match(r"\$\{([^}]*)\}", tpl)
            body_tpl = tpl[lead.end():] if lead and re.search(r"bff|root|base|url|api|host", lead.group(1), re.I) else tpl
            filled = ph_re.sub(fill, body_tpl)
            if missing or "$" in filled:
                skipped.append({"path": tpl, "why": "placeholder not known"})
                continue
            url = self.bff_target(bff, filled)
            if not url:
                skipped.append({"path": tpl, "why": "not under the BFF root"})
                continue
            if FORBIDDEN_RE.search(url):
                skipped.append({"path": tpl, "why": "forbidden word"})
                continue
            if n >= SEC_GET_CAP:
                skipped.append({"path": tpl, "why": f"cap of {SEC_GET_CAP} GETs reached"})
                continue
            n += 1
            st, _, _, _ = self.http.request(f"{prefix}.get#{n}", "GET", url, headers=self.journey_headers(host),
                                            report_path=f"<bff>/{tpl.lstrip('/')}")
            e = self.report["requests"][-1]
            gets.append({"path": tpl, "status": st, "body_shape": e.get("body_shape", e.get("body"))})
        j["gets"] = gets
        j["skipped"] = skipped

    def step_keepalive_and_renewal(self) -> None:
        minutes = self.args.keepalive_minutes
        print(f"8. Keep-alive pendant {minutes} min (CA-Connect toutes les 180 s, ping BFF toutes les 490 s)", file=sys.stderr)
        end = self.login_mono + minutes * 60
        next_mire, next_bff = time.monotonic(), time.monotonic() + 490
        while time.monotonic() < end:
            now = time.monotonic()
            if now >= next_mire:
                self.http.request("cac.keepalive", "GET", f"{self.cac}/keepalive", accept="*/*", record_body=False)
                next_mire = now + 180
            if now >= next_bff:
                self.http.request("ec.security.ping", "GET", f"{self.ec}/security/ping", headers=self.ec_headers())
                next_bff = now + 490
            time.sleep(min(15, max(1, end - time.monotonic())))
        print("9. Renouvellement silencieux après expiration", file=sys.stderr)
        st, _, synth, _ = self.http.request("ec.synthesis.after_keepalive", "GET",
                                            f"{self.ec}/synthesis/contract/data?code_grande_famille=COMPTES", headers=self.ec_headers())
        st, _, user, _ = self.http.request("ec.security.user.renewal", "GET", f"{self.ec}/security/user", headers=self.ec_headers())
        result = {"minutes_after_login": round((time.monotonic() - self.login_mono) / 60, 1),
                  "synthesis_status_before_renewal": None}
        result["synthesis_status_before_renewal"] = self.report["requests"][-2]["status"]
        if isinstance(user, dict) and user.get("sid"):
            result["renewal"] = "not needed: customer-space session still valid"
        elif isinstance(user, dict) and user.get("state"):
            self.csid = user.get("csid") or self.csid
            kind, url, q = self.follow("cac.authorize.renewal", self.authorize_url(user["state"]))
            if kind == "callback":
                st, _, _, _ = self.http.request("ec.security.login.renewal", "GET",
                                                f"{self.ec}/security/login?{urllib.parse.urlencode({'code': q['code'][0], 'state': q['state'][0], 'redirect_uri': self.redirect_uri})}",
                                                headers=self.ec_headers())
                st2, _, _, _ = self.http.request("ec.synthesis.after_renewal", "GET",
                                                 f"{self.ec}/synthesis/contract/data?code_grande_famille=COMPTES", headers=self.ec_headers())
                result["renewal"] = f"silent renewal worked (login {st}, synthesis {st2})" if st == 200 and st2 == 200 else f"code obtained, login {st}, synthesis {st2}"
            else:
                result["renewal"] = "failed: CA-Connect showed its login screen again"
        else:
            result["renewal"] = "security/user gave neither sid nor state"
        self.report["keepalive_test"] = result


# --------------------------------------------------------------------------- leak guard

# Report fields built only from the bank's public JavaScript, public config or site
# map: they are not account data, and common words there must not block the report.
# "*" is any key of an object or any item of a list. Filled URLs and response
# shapes are never listed here.
_SEC_J = ("securities", "journeys", "*")
PUBLIC_FIELDS = {("detail_dav", "js_bff_like_paths"), ("detail_dav", "bff_root_pattern"),
                 ("detail_dav", "base_path"), ("detail_dav", "config_keys"), ("sitemap_journeys",),
                 _SEC_J + ("js_api_like_paths",), _SEC_J + ("bff_root_pattern",), _SEC_J + ("base_path",),
                 _SEC_J + ("config_keys",), _SEC_J + ("gets", "*", "path"), _SEC_J + ("skipped", "*", "path")}


def _drop(o, path: tuple) -> None:
    if not path:
        return
    head, rest = path[0], path[1:]
    if head == "*":
        kids = list(o.values()) if isinstance(o, dict) else (o if isinstance(o, list) else [])
        for k in kids:
            _drop(k, rest)
    elif isinstance(o, dict):
        if rest:
            _drop(o.get(head), rest)
        else:
            o.pop(head, None)


def leak_check(report: dict, shaper: Shaper) -> list[str]:
    checked = json.loads(json.dumps(report, ensure_ascii=False))
    for path in PUBLIC_FIELDS:
        _drop(checked, path)
    text = json.dumps(checked, ensure_ascii=False)
    hits = []
    for s in shaper.secrets:
        if s in shaper.enums_kept:
            continue
        # A bare lowercase ASCII word ("operations", "security") is vocabulary, not
        # account data, and also appears in request paths. Names, numbers, amounts,
        # labels and ids carry digits, capitals or spaces and stay checked.
        if re.fullmatch(r"[a-z][a-z_\-]*", s):
            continue
        if len(s) >= 4 and s in text:
            # numbers of 4 digits or fewer would collide with counts/statuses; ignore short pure ints
            if re.fullmatch(r"\d{1,4}", s):
                continue
            hits.append(s)
    if re.search(IBAN_RE, text):
        hits.append("<IBAN-like>")
    if re.search(ISIN_SCAN, text):
        hits.append("<ISIN-like>")
    return hits


IBAN_RE = r"FR\d{2}[ ]?\d{4}[0-9A-Z ]*"
ISIN_SCAN = r"(?<![A-Za-z0-9])[A-Z]{2}[A-Z0-9]{9}\d(?![A-Za-z0-9])"


def redact(report, values: list[str]) -> list[str]:
    """Replace every listed value in strings and keys by <redacted>, in place.
    Returns the JSON paths that were changed (paths only, never the values)."""
    plain = sorted((v for v in values if v not in ("<IBAN-like>", "<ISIN-like>")), key=len, reverse=True)
    where: list[str] = []

    def clean(x: str, path: str) -> str:
        y = re.sub(IBAN_RE, "<redacted>", x)  # first: an IBAN contains the account number
        y = re.sub(ISIN_SCAN, "<redacted>", y)
        for v in plain:
            y = y.replace(v, "<redacted>")
        if y != x:
            where.append(path)
        return y

    def walk(o, path):
        if isinstance(o, dict):
            for k in list(o):
                v = o.pop(k)
                nk = clean(k, f"{path}.<key>")
                o[nk] = walk(v, f"{path}.{nk}")
            return o
        if isinstance(o, list):
            return [walk(v, f"{path}[{i}]") for i, v in enumerate(o)]
        if isinstance(o, str):
            return clean(o, path)
        return o

    walk(report, "$")
    return where


def main(argv=None, host_map=None, inputs=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--caisse", help="regional bank identifier, e.g. ca-paris (see --list-caisses)")
    ap.add_argument("--structure-id", help="regional bank structureId, instead of --caisse")
    ap.add_argument("--list-caisses", action="store_true")
    ap.add_argument("--keepalive-minutes", type=float, default=0,
                    help="after login, keep the session alive this long, then test silent renewal (e.g. 75)")
    ap.add_argument("--authorize-endpoint", default="authorize", choices=["authorize", "authorizeFallback"])
    ap.add_argument("--redirect-uri", default=None)
    ap.add_argument("--browser-metadata", action="store_true", help="send a browserMetaData object with the login, as the site does")
    ap.add_argument("--out", default="ca_probe_report.json")
    ap.add_argument("--no-dav", action="store_true", help="skip the detail-dav hop (current-account operations)")
    ap.add_argument("--js-dir", default="detail-dav-js", help="where to save the detail-dav public JavaScript ('' to skip)")
    ap.add_argument("--securities", action="store_true",
                    help="also open the PEA-PME (00934) and securities-account (00026) journeys, read-only")
    ap.add_argument("--securities-js-dir", default="securities-js",
                    help="where to save the securities journeys' public JavaScript ('' to read without saving)")
    args = ap.parse_args(argv)

    cfg_url = f"https://{HOST_CAC}/fe/assets/configuration/app-config.json"
    if args.list_caisses or (args.caisse and not args.structure_id):
        tmp = Client(Shaper(), {"requests": []}, host_map)
        _, _, cfg, _ = tmp.request("config", "GET", cfg_url)
        banks = (cfg or {}).get("regionalBanks", [])
        if args.list_caisses:
            for b in banks:
                print(f"{b['identifier']:28} {b['structureId']}  {b['name']}")
            return 0
        match = [b for b in banks if b["identifier"] == args.caisse]
        if not match:
            print("Caisse inconnue ; voir --list-caisses", file=sys.stderr)
            return 2
        args.structure_id = match[0]["structureId"]
    if not args.structure_id:
        ap.error("--caisse or --structure-id is required")

    probe = Probe(args, host_map=host_map, inputs=inputs)

    def write(report: dict, path: str) -> bool:
        report["options"]["structure_id"] = args.structure_id  # public regional bank id
        probe.shaper.secrets.discard(args.structure_id)
        report["cookies_at_end"] = probe.http.cookie_names()
        report["enum_values_kept"] = sorted(probe.shaper.enums_kept)
        hits = leak_check(report, probe.shaper)
        if hits:
            # Mask rather than lose the run: each value seen in a bank response that
            # would appear in the report is replaced, then the check runs again.
            where = redact(report, hits)
            report["redacted"] = {"count": len(hits), "paths": where[:50]}
            if leak_check(report, probe.shaper):
                print(f"\nLeak guard: values remain after masking; {path} not written.", file=sys.stderr)
                return False
            print(f"  · garde anti-fuite : {len(hits)} valeur(s) masquée(s) dans {path}", file=sys.stderr)
        with open(path, "w", encoding="utf-8") as f:
            json.dump(report, f, ensure_ascii=False, indent=2)
        return True

    partial = re.sub(r"(\.json)?$", ".partial.json", args.out, count=1)
    def on_partial(p):
        snap = json.loads(json.dumps(p.report, ensure_ascii=False))
        snap["outcome"] = "partial: before keep-alive"
        if write(snap, partial):
            print(f"  · rapport partiel écrit : {partial}", file=sys.stderr)
    probe.on_partial = on_partial

    report = probe.run()
    if not write(report, args.out):
        return 3
    print(f"\nRapport écrit : {args.out}  (résultat : {report.get('outcome')})", file=sys.stderr)
    return 0 if report.get("outcome") == "ok" else 1


if __name__ == "__main__":
    sys.exit(main())
