"""Tests for ca_probe.py against a local mock of the bank (no network).

    python3 -I -m unittest -v test_ca_probe.py
"""
import json
import os
import tempfile
import threading
import time
import unittest
import urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import ca_probe

EC = "espace-client.credit-agricole.fr"
CAC = "client.ca-connect.credit-agricole.fr"
LAYOUT = "3920184756"
CODE = "123456"
IDENT = "98765432101"
ACCOUNT_NUMBER = "40012345678"
DAV = "detail-dav.credit-agricole.fr"
DAV_PAGE = f"https://{DAV}/ca-test/fe/"


class Bank:
    """Mutable scenario + call log shared with the handler."""

    def __init__(self, scenario="happy"):
        self.scenario = scenario
        self.calls = []
        self.securipass_polls = 0
        self.sequence_read = False


def make_handler(bank: Bank):
    class H(BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def _cookies(self):
            out = {}
            for part in (self.headers.get("Cookie") or "").split(";"):
                if "=" in part:
                    k, v = part.strip().split("=", 1)
                    out[k] = v
            return out

        def _send(self, status=200, body=None, cookies=(), location=None, ctype="application/json"):
            raw = b"" if body is None else (body if isinstance(body, bytes) else json.dumps(body).encode())
            self.send_response(status)
            if raw:
                self.send_header("Content-Type", ctype)
            for c in cookies:
                self.send_header("Set-Cookie", c + "; Path=/")
            if location:
                self.send_header("Location", location)
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)

        def _route(self, method):
            u = urllib.parse.urlsplit(self.path)
            host, _, path = u.path.lstrip("/").partition("/")
            path = "/" + path
            q = urllib.parse.parse_qs(u.query)
            n = int(self.headers.get("Content-Length") or 0)
            body = json.loads(self.rfile.read(n)) if n else None
            bank.calls.append((method, host, path, q, body, dict(self.headers)))
            ck = self._cookies()
            sc = bank.scenario

            if host == CAC and path == "/fe/assets/configuration/app-config.json":
                return self._send(body={"regionalBanks": [{"name": "Test", "identifier": "ca-test", "structureId": "99900"}]})
            if host == EC and path == "/bff/api/security/user":
                if ck.get("SID") == "ok" and sc != "expired_after_keepalive":
                    return self._send(body={"sid": "secret-sid-1", "cael": "CAEL-SECRET-77", "partnerId": "partner-secret"})
                return self._send(body={"state": "STATE-abc-123", "csid": "CSID-xyz-789"}, cookies=["XSRF-TOKEN=ecxsrf"])
            if host == CAC and path == "/authorize":
                assert q["client_id"][0] in (ca_probe.CLIENT_ID, "dav-client")
                if q["client_id"][0] == ca_probe.CLIENT_ID:
                    assert q["structure_id"] == ["99900"]
                if ck.get("CACSESS") == "1":
                    code = "CODE-silent" if q["client_id"][0] == ca_probe.CLIENT_ID else "DAVCODE-secret"
                    return self._send(302, location=f"{q['redirect_uri'][0]}?code={code}&state={q['state'][0]}")
                return self._send(302, location=f"https://{CAC}/fe/?ctx_token=CTX-secret-1",
                                  cookies=["XSRF-TOKEN=cacxsrf", "browserId=b1"])
            if host == CAC and path == "/fe/":
                return self._send(body=b"<html></html>", ctype="text/html")
            if host == CAC and path.startswith("/bff/api/"):
                assert q.get("fe") == ["true"] and q.get("ctx_token") == ["CTX-secret-1"], q
                assert self.headers.get("corr_id")
                ep = path[len("/bff/api/"):]
                if ep != "context":
                    assert self.headers.get("X-XSRF-TOKEN") in ("cacxsrf", "ecxsrf")
                if ep == "context":
                    return self._send(body={"step": "LOGIN_INITIATED", "csid": "CSID-xyz-789"})
                if ep == "authentication/username":
                    assert body == {"username": IDENT}
                    return self._send(body={"captcha": sc == "captcha", "step": "LOGIN_KEYPAD_REQUESTED"})
                if ep == "authentication/keypad":
                    assert self.headers.get("X-Auth-Login") == IDENT
                    return self._send(body={"keys_layout": LAYOUT, "step": "LOGIN_KEYPAD_REQUESTED"})
                if ep == "authentication/login":
                    pos = json.loads(body["liste_touches"])
                    typed = "".join(LAYOUT[p] for p in pos)
                    if typed != CODE:
                        return self._send(body={"step": "LOGIN_KEYPAD_REQUESTED", "errors": [{"key": "auth_keypad_ko"}], "login_hint": IDENT})
                    if sc == "securipass":
                        return self._send(body={"step": "STRONG_AUTHENTICATION_INITIATED", "af": ["securipass"]})
                    return self._send(body={"step": "AUTHENTICATED", "redirect_url": f"https://{CAC}/authorize?client_id={ca_probe.CLIENT_ID}&structure_id=99900&state=STATE-abc-123&redirect_uri=https%3A%2F%2F{EC}%2F"},
                                      cookies=["CACSESS=1"])
                if ep == "af/securipass/request":
                    return self._send(body={"step": "STRONG_AUTHENTICATION_SECURIPASS_NOTIFICATION_REQUESTED", "af_securipass_validation_status": "wait"})
                if ep == "af/securipass/validate":
                    bank.securipass_polls += 1
                    if bank.securipass_polls < 2:
                        return self._send(body={"step": "STRONG_AUTHENTICATION_SECURIPASS_NOTIFICATION_REQUESTED", "af_securipass_validation_status": "wait"})
                    return self._send(body={"step": "AUTHENTICATED", "redirect_url": f"https://{CAC}/authorize?client_id={ca_probe.CLIENT_ID}&structure_id=99900&state=STATE-abc-123&redirect_uri=https%3A%2F%2F{EC}%2F"},
                                      cookies=["CACSESS=1"])
            if host == EC and path == "/bff/api/security/login":
                assert q["code"] in (["CODE-silent"],) and q["redirect_uri"] == [f"https://{EC}/"]
                exp = int((time.time() + 3600) * 1000)
                return self._send(body={"contextId": "ctx-secret-2"}, cookies=["SID=ok", f"SESSION_EXPIRES_AT={exp}"])
            if host == EC and path == "/bff/api/synthesis/contract/data":
                fams = q.get("code_grande_famille", [])
                if "COMPTES" in fams:
                    item = {"numero_compte": ACCOUNT_NUMBER, "id_element_contrat": "EC-secret-55",
                            "id_parcours": "DETAIL-COMPTE-DAV", "numero_contrat": ACCOUNT_NUMBER, "libelle_produit": "Compte de Dépôt Jean Exemple",
                            "code_produit": "00001", "solde": 1234.56, "devise": "EUR",
                            "date_situation": "12 décembre 2026", "iban": "FR7612345000014001234567890"}
                    if sc == "leak_key":
                        return self._send(body={ACCOUNT_NUMBER: item})
                    return self._send(body=[{"code_grande_famille": "COMPTES", "elements": [item, dict(item, numero_compte="40012345679", numero_contrat="40012345679", solde=-12.5)]}])
                return self._send(200)
            if host == EC and path in ("/bff/api/synthesis/contract", "/bff/api/synthesis/cartes/differes"):
                return self._send(200)
            if host == EC and path == "/bff/api/navigation/sitemap":
                return self._send(body=[{"id_parcours": "DETAIL-COMPTE-DAV", "remote": {"url_parcours": DAV_PAGE}},
                                        {"id_parcours": "TITR", "remote": {"url_parcours": "https://titr.credit-agricole.fr/"}}])
            if host == EC and path == "/bff/api/interstitials/post_authentication_journey_sequence":
                bank.sequence_read = True
                pending = ["NOTIFICATION-KYC"] if sc == "kyc_pending" else []
                return self._send(body={"interstitials": pending, "isMpeRequired": False, "isKYCRequired": sc == "kyc_pending",
                                        "landingPage": "", "mpeSsoVersion": 1})
            if host == EC and path == "/bff/api/context/sso/v1":
                if sc == "v1_403":
                    return self._send(403, body={"errors": [{"key": "forbidden"}]})
                if not bank.sequence_read or sc == "kyc_pending":
                    return self._send(403, body=b"Interstitial block: you must complete required interstitial.", ctype="")
                nav = json.loads(body["nav_context"])
                assert body["id_parcours"] == "DETAIL-COMPTE-DAV"
                assert nav == {"contexte_specifique": {"numero_compte": ACCOUNT_NUMBER, "id_element_contrat": "EC-secret-55"}}, nav
                return self._send(body={"context_id": "ctxid-secret-1", "nav_context_id": "nav-secret-2", "iidc": "iidc-secret-3"})
            if host == DAV:
                bff = "/ca-test/bff"
                if path == "/ca-test/fe/":
                    assert q["context_id"] == ["ctxid-secret-1"] and q["sso"] == ["AzCode"] and q["nav_context_id"] == ["nav-secret-2"]
                    return self._send(body=b'<html><head><base href="/ca-test/fe/"></head><script src="main-DAV12345.js"></script></html>', ctype="text/html")
                if path == "/ca-test/fe/assets/configuration/app-config.json":
                    return self._send(body={"bffRootUrl": "https://detail-dav.credit-agricole.fr/$1/bff", "userType": "customer",
                                            "userPath": "/security/user", "loginPath": "/security/login",
                                            "logoutPath": "/security/standalonelogout",
                                            "xConnectUrl": "https://client.ca-connect.credit-agricole.fr/authorize",
                                            "clientId": "dav-client", "redirectUrl": "https://detail-dav.credit-agricole.fr/$1/fe/"})
                if path == "/ca-test/fe/main-DAV12345.js":
                    return self._send(body=b'import("./chunk-ABCDEF12.js");const a=`/operations/imputees`;', ctype="text/javascript")
                if path == "/ca-test/fe/chunk-ABCDEF12.js":
                    return self._send(body=b'const b="operations/a-venir/detail";', ctype="text/javascript")
                if path == bff + "/security/standalonelogout":
                    return self._send(200)
                if path == bff + "/security/user":
                    if ck.get("DAVSID") == "1":
                        return self._send(body={"sid": "dav-sid-secret"})
                    return self._send(body={"state": "DAVSTATE-secret", "csid": "CSID-xyz-789"}, cookies=["XSRF-TOKEN=davxsrf"])
                if path == bff + "/security/login":
                    assert method == "POST" and body == {"code": "DAVCODE-secret", "state": "DAVSTATE-secret", "redirectUrl": DAV_PAGE}, body
                    return self._send(body={}, cookies=["DAVSID=1"])
                if ck.get("DAVSID") != "1":
                    return self._send(401)
                if path == bff + "/context":
                    assert q == {"contextId": ["ctxid-secret-1"], "navContextId": ["nav-secret-2"]}, q
                    bank.context_read = True
                    return self._send(body={"contextId": "ctx-new-secret", "navigation": {"source": "SYNTHESE"}})
                if path == bff + "/compte/detail":
                    return self._send(body={"solde": 1234.56, "libelleCompte": "COMPTE CHEQUE JEAN EXEMPLE"})
                if path == bff + "/operations/a-venir/information":
                    return self._send(body={"montant": -42.0})
                if path == bff + "/operations/a-venir/detail":
                    return self._send(body={"operations": []})
                if path == bff + "/operations/imputees":
                    assert getattr(bank, "context_read", False), "context must be read first"
                    bank.imputees_calls = getattr(bank, "imputees_calls", 0) + 1
                    op = {"id": "6f1c2a1e-0000-4000-8000-000000000001", "montant": -12.34,
                          "libelleOperation": "CB CARREFOUR JEAN EXEMPLE", "type_flux": "operations"}
                    # Real lists are uneven: optional keys, mixed types, many enum values.
                    other = {"id": "6f1c2a1e-0000-4000-8000-000000000002", "montant": 5, "cheque": {"numero": "1234567"}}
                    blocs = [{"dateOperation": "lundi 7 décembre 2026", "operationDetails": [op, other, op]}] * bank.imputees_calls
                    return self._send(body={"operationBlocs": blocs, "hasNext": bank.imputees_calls < 2,
                                            "hasError": False, "nombreOperations": 2})
            if host == CAC and path == "/keepalive":
                return self._send(200)
            if host == EC and path in ("/bff/api/security/ping", "/bff/api/security/standalonelogout"):
                return self._send(200)
            return self._send(404, body={"error": "unmocked", "path": path})

        def do_GET(self):
            self._route("GET")

        def do_POST(self):
            self._route("POST")

    return H


class ProbeTest(unittest.TestCase):
    def setUp(self):
        self.bank = Bank()
        self.srv = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(self.bank))
        threading.Thread(target=self.srv.serve_forever, daemon=True).start()
        base = f"http://127.0.0.1:{self.srv.server_address[1]}"
        self.hosts = {EC: base, CAC: base, DAV: base}
        self.tmp = tempfile.mkdtemp()
        self.out = os.path.join(self.tmp, "r.json")
        self._sleep = ca_probe.time.sleep
        ca_probe.time.sleep = lambda s: None

    def tearDown(self):
        ca_probe.time.sleep = self._sleep
        self.srv.shutdown()

    def run_probe(self, scenario="happy", code=CODE, code2=None, extra=()):
        self.bank.scenario = scenario
        inputs = {"Identifiant (11 chiffres) : ": IDENT,
                  "Code personnel (6 chiffres, masqué) : ": code,
                  "Retape le code pour vérifier : ": code2 if code2 is not None else code}
        self.js_dir = os.path.join(self.tmp, "js")
        return ca_probe.main(["--caisse", "ca-test", "--out", self.out, "--js-dir", self.js_dir, *extra], host_map=self.hosts, inputs=inputs)

    def calls(self, path):
        return [c for c in self.bank.calls if c[2] == path]

    def report(self):
        with open(self.out, encoding="utf-8") as f:
            return json.load(f)

    def test_probe_bug_keeps_the_report_without_the_message(self):
        orig = ca_probe.Probe.dav_context_and_operations
        def boom(self, *a):
            raise ValueError("FR7630001007941234567890185 leaked in a message")
        ca_probe.Probe.dav_context_and_operations = boom
        try:
            self.run_probe()
        finally:
            ca_probe.Probe.dav_context_and_operations = orig
        r = self.report()
        self.assertTrue(r["outcome"].startswith("probe error ValueError at "), r["outcome"])
        self.assertIn("boom:", r["outcome"])
        self.assertNotIn("FR76", json.dumps(r))
        self.assertTrue(any(e["label"] == "logout" for e in r["requests"]))

    def test_happy_path_writes_shape_only_report(self):
        self.assertEqual(self.run_probe(), 0)
        r = self.report()
        self.assertEqual(r["outcome"], "ok")
        text = json.dumps(r, ensure_ascii=False)
        for secret in (IDENT, ACCOUNT_NUMBER, "40012345679", "1234.56", "Jean", "FR76", "STATE-abc", "CSID-xyz",
                       "CTX-secret", "ctxid-secret", "iidc-secret", "secret-sid", "CAEL-SECRET", "ecxsrf", "cacxsrf",
                       LAYOUT, "CODE-silent", "EC-secret-55", "DAVSTATE", "DAVCODE", "dav-sid", "CARREFOUR", "nav-secret",
                       "davxsrf", "dav-client"):
            self.assertNotIn(secret, text, secret)
        self.assertIn("enum:00001", text)
        self.assertIn("AUTHENTICATED", r["enum_values_kept"])
        self.assertIn("str<date-words:99 <mois> 9999>", text)
        self.assertEqual(r["families_empty"], ["EPARGNE", "CREDITS", "PLACEMENTS", "ASSURANCES", "CARTES", "SERVICES"])
        self.assertIn(["DETAIL-COMPTE-DAV", "detail-dav.credit-agricole.fr"], [list(x) for x in r["sitemap_journeys"]])
        self.assertEqual(len(self.calls("/bff/api/context/sso/v1")), 1)
        dav = r["detail_dav"]
        self.assertEqual(dav["result"], "done", dav)
        self.assertEqual(dav["login"], "security/login 200")
        self.assertEqual(dav["context_status"], 200)
        self.assertEqual(dav["operations_status"], {"compte/detail": 200, "operations/a-venir/information": 200,
                                                    "operations/a-venir/detail": 200, "operations/imputees#0": 200,
                                                    "operations/imputees#1": 200})
        self.assertEqual(dav["imputees_pages"], [
            {"blocs": 1, "operations": 3, "hasNext": True, "hasError": False, "nombreOperations_is_int": True},
            {"blocs": 2, "operations": 6, "hasNext": False, "hasError": False, "nombreOperations_is_int": True}])
        self.assertEqual(dav["js_files_saved"], 2)
        self.assertIn("/operations/imputees", dav["js_bff_like_paths"])
        self.assertIn("operations/a-venir/detail", dav["js_bff_like_paths"])
        self.assertEqual(sorted(os.listdir(self.js_dir)), ["chunk-ABCDEF12.js", "main-DAV12345.js"])
        self.assertIn("str<date-words:aaaaa 9 <mois> 9999>", text)
        with open(self.out.replace(".json", ".partial.json"), encoding="utf-8") as f:
            self.assertEqual(json.load(f)["outcome"], "partial: before keep-alive")
        self.assertGreater(r["session_expires_in_s_after_login"], 3500)
        login = self.calls("/bff/api/authentication/login")
        self.assertEqual(len(login), 1)
        self.assertEqual(set(login[0][4]), {"identifiant", "liste_touches"})  # no browserMetaData by default
        self.assertEqual(len(self.calls("/bff/api/security/standalonelogout")), 1)

    def test_wrong_code_stops_after_one_attempt(self):
        self.assertEqual(self.run_probe(code="654321"), 1)
        self.assertEqual(len(self.calls("/bff/api/authentication/login")), 1)
        self.assertEqual(len(self.calls("/bff/api/authentication/keypad")), 1)  # no keypad refetch = no retry
        self.assertIn("auth_keypad_ko", self.report()["outcome"])

    def test_mismatched_codes_send_nothing(self):
        self.assertEqual(self.run_probe(code="123456", code2="123465"), 1)
        self.assertEqual(self.calls("/bff/api/authentication/login"), [])

    def test_non_digit_code_sends_nothing(self):
        self.assertEqual(self.run_probe(code="12a456"), 1)
        self.assertEqual(self.calls("/bff/api/authentication/login"), [])

    def test_captcha_fails_closed(self):
        self.assertEqual(self.run_probe("captcha"), 1)
        self.assertEqual(self.calls("/bff/api/authentication/keypad"), [])
        self.assertEqual(self.calls("/bff/api/authentication/login"), [])
        self.assertIn("captcha", self.report()["outcome"])

    def test_securipass_is_polled_until_validated(self):
        self.assertEqual(self.run_probe("securipass"), 0)
        self.assertEqual(len(self.calls("/bff/api/af/securipass/request")), 1)
        self.assertEqual(len(self.calls("/bff/api/af/securipass/validate")), 2)
        steps = [s["step"] for s in self.report()["steps_seen"]]
        self.assertEqual(steps[0], "STRONG_AUTHENTICATION_INITIATED")

    def test_leak_guard_masks_instead_of_losing_the_run(self):
        self.assertEqual(self.run_probe("leak_key"), 0)
        r = self.report()
        text = json.dumps(r, ensure_ascii=False)
        self.assertNotIn(ACCOUNT_NUMBER, text)
        self.assertGreaterEqual(r["redacted"]["count"], 1)
        self.assertTrue(any("<key>" in p for p in r["redacted"]["paths"]), r["redacted"])
        self.assertIn("<redacted>", text)

    def test_redact_handles_keys_strings_and_iban(self):
        rep = {"a": ["x 40012345678 y", {"40012345678": "FR7612345000014001234567890"}]}
        where = ca_probe.redact(rep, ["40012345678"])
        self.assertEqual(rep, {"a": ["x <redacted> y", {"<redacted>": "<redacted>"}]})
        self.assertEqual(len(where), 3)

    def test_sso_v1_refusal_keeps_the_rest_of_the_run(self):
        self.assertEqual(self.run_probe("v1_403"), 0)
        r = self.report()
        self.assertIn("403", r["detail_dav"]["result"])
        self.assertIn("forbidden", r["enum_values_kept"])
        self.assertEqual([c for c in self.bank.calls if c[1] == DAV], [])

    def test_pending_kyc_is_reported_not_declared(self):
        self.assertEqual(self.run_probe("kyc_pending"), 0)
        r = self.report()
        self.assertEqual(r["interstitials"]["pending"], ["NOTIFICATION-KYC"])
        v1 = [e for e in r["requests"] if e["label"] == "ec.context.sso.v1"][0]
        self.assertEqual(v1["body_text"], "Interstitial block: you must complete required interstitial.")
        self.assertEqual([c for c in self.bank.calls if "/done" in c[2]], [])  # never kyc/done, first_visit/done

    def test_no_dav_skips_the_hop(self):
        self.assertEqual(self.run_probe(extra=["--no-dav"]), 0)
        self.assertEqual(self.calls("/bff/api/context/sso/v1"), [])

    def test_browser_metadata_is_opt_in(self):
        self.assertEqual(self.run_probe(extra=["--browser-metadata"]), 0)
        self.assertIn("browserMetaData", self.calls("/bff/api/authentication/login")[0][4])

    def test_keepalive_then_silent_renewal(self):
        self.assertEqual(self.run_probe("expired_after_keepalive", extra=["--keepalive-minutes", "0.02"]), 0)
        r = self.report()
        self.assertIn("silent renewal worked", r["keepalive_test"]["renewal"])
        self.assertGreaterEqual(len(self.calls("/keepalive")), 1)


if __name__ == "__main__":
    unittest.main()


class ShaperMergeTest(unittest.TestCase):
    def test_uneven_list_items_merge_without_error(self):
        sh = ca_probe.Shaper()
        # A field that is a scalar in some items and an object in others, with many
        # scalar variants: the shape that crashed the live run (JSONDecodeError).
        items = [{"a": 1}, {"a": "x", "b": 2}, {"a": {"n": 1}}, {"a": None, "b": "y"}, {"a": True},
                 {"a": 1.5}, {"a": "abcdef"}, {"a": "2026-01-01"}, {"a": "1700000000000"}, {"b": [1]}, {"c": True}]
        items += [{"code_produit": f"0000{i}"} for i in range(9)]
        shape = sh.shape(items, "items")
        self.assertEqual(shape["__list__"], len(items))
        json.dumps(shape)  # serialisable, no exception
        self.assertIn("__optional__", shape["item"]["a"])
        self.assertIn("__oneof__", shape["item"]["a"]["__optional__"])


class UrlMaskTest(unittest.TestCase):
    def test_third_party_url_paths_are_dropped(self):
        sh = ca_probe.Shaper()
        self.assertEqual(sh.mask("https://static.example-logos.io/logos/insta/Boulangerie%20Martin.jpeg"),
                         "str<url:https://static.example-logos.io/<path>>")
        self.assertEqual(sh.mask("https://detail-dav.credit-agricole.fr/ca-test/fe/12"),
                         "str<url:https://detail-dav.credit-agricole.fr/ca-test/fe/9>")
