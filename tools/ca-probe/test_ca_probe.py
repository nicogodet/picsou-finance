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
SEC = "titr.credit-agricole.fr"
SEC_PAGE = f"https://{SEC}/ca-test/fe/"
PT = "producteur-titres.credit-agricole.fr"
PT_PAGE = f"https://{PT}/ca-test/fe/"
PEA_NUMBER = "50012345678"
CTO_NUMBER = "50012345699"
FUND = "FONDS EXEMPLE ACTIONS PME"
SEC_JS = (b'const a="/portefeuille/positions";const b=`/comptes-titres/${t.numeroCompte}/lignes`;'
          b'const c=`/portefeuille/${p.idPortefeuille}/valorisation`;const d="/ordres/achat";'
          b'const e=`/titres/${t.numeroCompte}/vente`;const f="/context";const g="assets/i18n/fr.json";'
          b'const h="/positions/update";const i=`${this.bffUrl}/clients/${t.numeroCompte}/positions`;'
          b'const j=`${e}/encours`;const k="assets/fonts/x.woff2";')
FORBIDDEN = ("ordre", "achat", "vente", "update", "souscri", "virement")


class Bank:
    """Mutable scenario + call log shared with the handler."""

    def __init__(self, scenario="happy"):
        self.scenario = scenario
        self.calls = []
        self.securipass_polls = 0
        self.sequence_read = False
        self.placements = False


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
                assert q["client_id"][0] in (ca_probe.CLIENT_ID, "dav-client", "sec-client")
                if q["client_id"][0] == ca_probe.CLIENT_ID:
                    assert q["structure_id"] == ["99900"]
                if ck.get("CACSESS") == "1":
                    code = {ca_probe.CLIENT_ID: "CODE-silent", "dav-client": "DAVCODE-secret"}.get(q["client_id"][0], "SECCODE-secret")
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
                if fams == ["PLACEMENTS"] and bank.placements:
                    def pl(code, pid, num, ec, label):
                        return {"code_produit": code, "id_parcours": pid, "numero_compte": num, "id_element_contrat": ec,
                                "libelle_produit": label, "solde": 9876.54, "devise": "EUR"}
                    return self._send(body=[{"code_grande_famille": "PLACEMENTS", "elements": [
                        pl("00934", "TITR", PEA_NUMBER, "EC-sec-31", "PEA PME JEAN EXEMPLE"),
                        pl("00052", "DETAIL-ESPECES-PEA", "50012345680", "EC-sec-33", "COMPTE ESPECE PEA"),
                        pl("00026", "PRODUCTEUR-TITRES", CTO_NUMBER, "EC-sec-32", "COMPTE TITRES JEAN"),
                        pl("00011", "detail-epargne-pel-v2", "50012345611", "EC-sec-34", "PEL JEAN")]}])
                return self._send(200)
            if host == EC and path in ("/bff/api/synthesis/contract", "/bff/api/synthesis/cartes/differes"):
                return self._send(200)
            if host == EC and path == "/bff/api/navigation/sitemap":
                return self._send(body=[{"id_parcours": "DETAIL-COMPTE-DAV", "remote": {"url_parcours": DAV_PAGE}},
                                        {"id_parcours": "TITR", "remote": {"url_parcours": SEC_PAGE}},
                                        {"id_parcours": "PRODUCTEUR-TITRES", "remote": {"url_parcours": PT_PAGE}}])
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
                if sc == "sec_all_fail" and body["id_parcours"] != "DETAIL-COMPTE-DAV":
                    return self._send(500, body={"errors": [{"key": "technical_error"}]})
                if body["id_parcours"] == "TITR":
                    assert nav == {"contexte_specifique": {"numero_compte": PEA_NUMBER, "id_element_contrat": "EC-sec-31"}}, nav
                    return self._send(body={"context_id": "ctx-sec-secret", "nav_context_id": "nav-sec-secret"})
                if body["id_parcours"] == "PRODUCTEUR-TITRES":
                    return self._send(404, body={"errors": [{"key": "unknown_parcours"}]})
                assert body["id_parcours"] == "DETAIL-COMPTE-DAV"
                assert nav == {"contexte_specifique": {"numero_compte": ACCOUNT_NUMBER, "id_element_contrat": "EC-secret-55"}}, nav
                return self._send(body={"context_id": "ctxid-secret-1", "nav_context_id": "nav-secret-2", "iidc": "iidc-secret-3"})
            if host == EC and path == "/bff/api/context/sso/v2":
                if sc == "sec_all_fail":
                    return self._send(500, body={"errors": [{"key": "technical_error"}]})
                assert body["id_parcours"] == "PRODUCTEUR-TITRES", body
                assert json.loads(body["nav_context"]) == {"contexte_specifique": {"numero_compte": CTO_NUMBER, "id_element_contrat": "EC-sec-32"}}
                return self._send(body={"token": "TOK-secret-9", "expires_in": 60})
            if host == PT:
                if path == "/ca-test/fe/":
                    bank.pt_page_query = q
                    return self._send(body=b'<html><head><base href="/ca-test/fe/"></head></html>', ctype="text/html")
                return self._send(404)
            if host == SEC:
                bff = "/ca-test/bff"
                if path == "/ca-test/fe/":
                    assert q["context_id"] == ["ctx-sec-secret"] and q["sso"] == ["AzCode"] and q["nav_context_id"] == ["nav-sec-secret"], q
                    return self._send(body=b'<html><head><base href="/ca-test/fe/"></head><script src="main-SEC12345.js"></script></html>', ctype="text/html")
                if path == "/ca-test/fe/assets/configuration/app-config.json":
                    return self._send(body={"bffRootUrl": f"https://{SEC}/$1/bff", "userType": "customer",
                                            "xConnectUrl": f"https://{CAC}/authorize",
                                            "clientId": "sec-client", "redirectUrl": f"https://{SEC}/$1/fe/"})
                if path == "/ca-test/fe/main-SEC12345.js":
                    js = SEC_JS
                    if sc == "many_paths":
                        js += b"".join(b'const x%d="/encours/n%02d";' % (i, i) for i in range(12))
                    return self._send(body=js, ctype="text/javascript")
                if path == bff + "/security/standalonelogout":
                    return self._send(200)
                if path == bff + "/security/user":
                    if ck.get("SECSID") == "1":
                        return self._send(body={"sid": "sec-sid-secret"})
                    return self._send(body={"state": "SECSTATE-secret"}, cookies=["XSRF-TOKEN=secxsrf"])
                if path == bff + "/security/login":
                    assert method == "POST" and body == {"code": "SECCODE-secret", "state": "SECSTATE-secret", "redirectUrl": SEC_PAGE}, body
                    return self._send(body={}, cookies=["SECSID=1"])
                if ck.get("SECSID") != "1":
                    return self._send(401)
                if path == bff + "/context":
                    assert q == {"contextId": ["ctx-sec-secret"], "navContextId": ["nav-sec-secret"]}, q
                    return self._send(body={"contextId": "ctx-sec-new", "navigation": {"source": "SYNTHESE"}})
                if path == bff + "/portefeuille/positions":
                    return self._send(body={"positions": [{"isin": "FR0000000000", "libelle": FUND, "quantite": 12.5,
                                                           "cours": 101.23, "valorisation": 1265.38, "devise": "EUR",
                                                           "nature": "LU0000000000"}],
                                            "total": 1265.38})
                if path == bff + f"/comptes-titres/{PEA_NUMBER}/lignes":
                    return self._send(body={"parIsin": {"LU0000000000": {"quantite": 3.0, "libelle": FUND}}})
                if path == bff + f"/clients/{PEA_NUMBER}/positions":
                    return self._send(body={"positions": []})
                if path.startswith(bff + "/encours/"):
                    return self._send(body={})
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
        self.hosts = {EC: base, CAC: base, DAV: base, SEC: base, PT: base}
        # No test may reach a real host: an unmapped host is recorded and refused locally.
        self.unmapped = []
        self._real = ca_probe.Client._real
        unmapped = self.unmapped
        def guarded(client, url):
            host = urllib.parse.urlsplit(url).hostname
            if host not in client.host_map:
                unmapped.append(host)
                return "http://127.0.0.1:1/blocked"
            return self._real(client, url)
        ca_probe.Client._real = guarded
        self.tmp = tempfile.mkdtemp()
        self.out = os.path.join(self.tmp, "r.json")
        self._sleep = ca_probe.time.sleep
        ca_probe.time.sleep = lambda s: None

    def tearDown(self):
        ca_probe.time.sleep = self._sleep
        ca_probe.Client._real = self._real
        self.srv.shutdown()
        self.assertEqual(self.unmapped, [], "a test tried to reach an unmapped host")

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

    # ----- securities journeys (--securities)

    def run_securities(self, scenario="happy", extra=("--no-dav",)):
        self.bank.placements = True
        self.sec_js = os.path.join(self.tmp, "sec-js")
        return self.run_probe(scenario, extra=[*extra, "--securities", "--securities-js-dir", self.sec_js])

    def sec_calls(self):
        return [c for c in self.bank.calls if c[1] in (SEC, PT)]

    def test_securities_is_off_by_default(self):
        self.bank.placements = True
        self.assertEqual(self.run_probe(), 0)
        r = self.report()
        self.assertNotIn("securities", r)
        self.assertEqual(self.sec_calls(), [])
        self.assertEqual(self.calls("/bff/api/context/sso/v2"), [])
        self.assertEqual([c[4]["id_parcours"] for c in self.calls("/bff/api/context/sso/v1")], ["DETAIL-COMPTE-DAV"])

    def test_securities_happy_path_shapes(self):
        self.assertEqual(self.run_securities(), 0)
        r = self.report()
        self.assertEqual(r["outcome"], "ok")
        self.assertNotIn("detail_dav", r)  # --no-dav still skips the current account
        sec = r["securities"]
        self.assertEqual(sec["result"], "done")
        self.assertEqual(sec["placements"], [
            {"code_produit": "00934", "id_parcours": "TITR", "journey_host": SEC,
             "item_has": ["id_element_contrat", "id_parcours", "numero_compte"]},
            {"code_produit": "00052", "id_parcours": "DETAIL-ESPECES-PEA", "journey_host": None,
             "item_has": ["id_element_contrat", "id_parcours", "numero_compte"]},
            {"code_produit": "00026", "id_parcours": "PRODUCTEUR-TITRES", "journey_host": PT,
             "item_has": ["id_element_contrat", "id_parcours", "numero_compte"]},
            {"code_produit": "00011", "id_parcours": "detail-epargne-pel-v2", "journey_host": None,
             "item_has": ["id_element_contrat", "id_parcours", "numero_compte"]}])
        pea = sec["journeys"]["00934"]
        self.assertEqual(pea["result"], "done", pea)
        self.assertEqual((pea["sso_v1_status"], pea["sso"]), (200, "v1"))
        self.assertNotIn("sso_v2_status", pea)
        self.assertEqual(pea["login"], "security/login 200")
        self.assertEqual(pea["context_status"], 200)
        self.assertIn("navigation", pea["context_shape"])
        self.assertIn("bffRootUrl", pea["config_keys"])
        self.assertEqual(pea["js_files_read"], 1)
        self.assertEqual(os.listdir(os.path.join(self.sec_js, "00934")), ["main-SEC12345.js"])
        self.assertIn("/portefeuille/positions", pea["js_api_like_paths"])
        gets = {g["path"]: g for g in pea["gets"]}
        self.assertEqual(sorted(gets), ["${this.bffUrl}/clients/${t.numeroCompte}/positions",
                                        "/comptes-titres/${t.numeroCompte}/lignes", "/portefeuille/positions"])
        self.assertEqual({g["status"] for g in gets.values()}, {200})
        pos = gets["/portefeuille/positions"]["body_shape"]["positions"]["item"]
        self.assertEqual(pos["isin"], "str<isin>")
        self.assertEqual(pos["nature"], "str<isin>")  # an ISIN is never kept as an enum
        self.assertEqual(pos["libelle"], f"str<len:{len(FUND)}>")
        self.assertEqual(pos["quantite"], "float")
        self.assertIn("<isin>", gets["/comptes-titres/${t.numeroCompte}/lignes"]["body_shape"]["parIsin"])
        why = {x["path"]: x["why"] for x in pea["skipped"]}
        self.assertEqual(why["/portefeuille/${p.idPortefeuille}/valorisation"], "placeholder not known")
        self.assertEqual(why["/positions/update"], "forbidden word")
        self.assertNotIn("/ordres/achat", gets)  # no holdings word: not even a candidate
        self.assertEqual(why["/titres/${t.numeroCompte}/vente"], "forbidden word")
        self.assertEqual(why["assets/i18n/fr.json"], "static file")
        self.assertEqual(why["assets/fonts/x.woff2"], "static file")
        self.assertEqual(why["${e}/encours"], "placeholder not known")
        # The report keeps the template, never the filled account number.
        self.assertIn("<bff>/comptes-titres/${t.numeroCompte}/lignes", [e["path"] for e in r["requests"]])
        cto = sec["journeys"]["00026"]
        self.assertEqual((cto["sso_v1_status"], cto["sso_v2_status"]), (404, 200))
        self.assertEqual(cto["sso_v2_keys"], ["expires_in", "token"])
        self.assertTrue(cto["sso"].startswith("v2: token hand-off unknown"))
        self.assertEqual(self.bank.pt_page_query, {})  # no invented token parameter
        self.assertEqual(cto["result"], "journey config without bffRootUrl/clientId")
        self.assertEqual([c[4]["id_parcours"] for c in self.calls("/bff/api/context/sso/v2")], ["PRODUCTEUR-TITRES"])
        self.assertNotIn("00052", sec["journeys"])
        self.assertNotIn("00011", sec["journeys"])

    def test_securities_leak_guard_on_isin_and_fund_names(self):
        self.assertEqual(self.run_securities(), 0)
        r = self.report()
        text = json.dumps(r, ensure_ascii=False)
        for secret in ("FR0000000000", "LU0000000000", FUND, "FONDS", "1265.38", "101.23", "9876.54", PEA_NUMBER,
                       CTO_NUMBER, "EC-sec", "ctx-sec", "nav-sec", "SECCODE", "SECSTATE", "sec-sid", "TOK-secret",
                       "secxsrf", "sec-client", "JEAN"):
            self.assertNotIn(secret, text, secret)
        self.assertIn("str<isin>", text)
        self.assertNotIn("redacted", r)  # shape-only by construction, not by the guard

    def test_securities_never_calls_forbidden_paths(self):
        self.assertEqual(self.run_securities(), 0)
        posts = [(c[1], c[2]) for c in self.bank.calls if c[0] == "POST"]
        for host, path in posts:
            self.assertTrue(path.endswith(("/context/sso/v1", "/context/sso/v2", "/security/standalonelogout",
                                           "/security/login", "/authentication/username", "/authentication/login")), path)
        for c in self.sec_calls():
            self.assertFalse(any(w in c[2].lower() for w in FORBIDDEN), c[2])
        self.assertTrue(any(c[2] == "/ca-test/bff/portefeuille/positions" for c in self.sec_calls()))

    def test_securities_get_cap(self):
        self.assertEqual(self.run_securities("many_paths"), 0)
        pea = self.report()["securities"]["journeys"]["00934"]
        self.assertEqual(pea["result"], "done", pea)
        self.assertEqual(len(pea["gets"]), ca_probe.SEC_GET_CAP)
        capped = [x for x in pea["skipped"] if x["why"].startswith("cap of")]
        self.assertEqual(len(capped), 15 - ca_probe.SEC_GET_CAP)
        # the strongest words go first, literal paths before templated ones
        self.assertEqual(pea["gets"][0]["path"], "/portefeuille/positions")
        self.assertTrue(all(x["path"].startswith("/encours/n") for x in capped), capped)
        data_gets = [c for c in self.bank.calls if c[1] == SEC and c[0] == "GET" and "/bff/" in c[2]
                     and not c[2].endswith(("/security/user", "/context"))]
        self.assertEqual(len(data_gets), ca_probe.SEC_GET_CAP)
        self.assertIn("/ca-test/bff/portefeuille/positions", [c[2] for c in data_gets])

    def test_securities_failure_keeps_the_run(self):
        self.assertEqual(self.run_securities("sec_all_fail", extra=()), 0)
        r = self.report()
        self.assertEqual(r["outcome"], "ok")
        self.assertEqual(r["detail_dav"]["result"], "done")
        for code in ("00934", "00026"):
            j = r["securities"]["journeys"][code]
            self.assertEqual((j["sso_v1_status"], j["sso_v2_status"]), (500, 500))
            self.assertIn("sso/v2 answered 500", j["result"])
        self.assertEqual(self.sec_calls(), [])
        self.assertTrue(any(e["label"] == "logout" for e in r["requests"]))

    def test_securities_probe_bug_stops_only_that_journey(self):
        orig = ca_probe.Probe.securities_gets
        def boom(self, *a):
            raise KeyError("FR0000000000 FONDS EXEMPLE")
        ca_probe.Probe.securities_gets = boom
        try:
            self.assertEqual(self.run_securities(), 0)
        finally:
            ca_probe.Probe.securities_gets = orig
        r = self.report()
        self.assertEqual(r["outcome"], "ok")
        pea = r["securities"]["journeys"]["00934"]
        self.assertTrue(pea["result"].startswith("probe error KeyError at "), pea["result"])
        self.assertEqual(r["securities"]["journeys"]["00026"]["result"], "journey config without bffRootUrl/clientId")
        self.assertNotIn("FONDS", json.dumps(r))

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


class IsinTest(unittest.TestCase):
    def test_isin_is_masked_never_kept(self):
        sh = ca_probe.Shaper()
        shape = sh.shape({"code_produit": "FR0000000000", "isin": "LU0000000000", "LU1234567890": {"q": 1.5},
                          "libelle": "FONDS EXEMPLE"})
        self.assertEqual(shape, {"code_produit": "str<isin>", "isin": "str<isin>", "<isin>": {"q": "float"},
                                 "libelle": "str<len:13>"})
        self.assertEqual(sh.enums_kept, set())
        self.assertIn("LU1234567890", sh.secrets)

    def test_journey_ids_are_kept_unless_they_look_like_data(self):
        sh = ca_probe.Shaper()
        self.assertEqual(sh.shape("detail-epargne-pel-v2", "id_parcours"), "enum:detail-epargne-pel-v2")
        self.assertEqual(sh.shape("PEA-40012345678", "id_parcours"), "str<len:15>")
        self.assertEqual(sh.shape("FR0000000000", "id_parcours"), "str<isin>")

    def test_leak_check_and_redact_catch_isins(self):
        sh = ca_probe.Shaper()
        rep = {"a": "LU0000000000", "b": {"DE000A0D6554": 1}, "ok": "AUTHENTICATED"}
        self.assertIn("<ISIN-like>", ca_probe.leak_check(rep, sh))
        ca_probe.redact(rep, ["<ISIN-like>"])
        self.assertEqual(rep, {"a": "<redacted>", "b": {"<redacted>": 1}, "ok": "AUTHENTICATED"})
        self.assertEqual(ca_probe.leak_check(rep, sh), [])


class UrlMaskTest(unittest.TestCase):
    def test_third_party_url_paths_are_dropped(self):
        sh = ca_probe.Shaper()
        self.assertEqual(sh.mask("https://static.example-logos.io/logos/insta/Boulangerie%20Martin.jpeg"),
                         "str<url:https://static.example-logos.io/<path>>")
        self.assertEqual(sh.mask("https://detail-dav.credit-agricole.fr/ca-test/fe/12"),
                         "str<url:https://detail-dav.credit-agricole.fr/ca-test/fe/9>")
