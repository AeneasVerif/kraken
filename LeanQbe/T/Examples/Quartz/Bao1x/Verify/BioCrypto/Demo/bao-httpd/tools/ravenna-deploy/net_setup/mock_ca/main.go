package main

import (
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/sha256"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/asn1"
	"encoding/base64"
	"encoding/json"
	"encoding/pem"
	"flag"
	"fmt"
	"io"
	"math/big"
	"net"
	"net/http"
	"os"
	"strconv"
	"strings"
	"sync"
	"time"
)

// RFC 8737 id-pe-acmeIdentifier (1.3.6.1.5.5.7.1.31)
var oidAcmeValidationV1 = asn1.ObjectIdentifier{1, 3, 6, 1, 5, 5, 7, 1, 31}

type account struct {
	ID         string
	Pub        *ecdsa.PublicKey
	Thumbprint string
}

type challenge struct {
	ID     string
	Type   string
	Token  string
	Status string
	Domain string
	AcctID string
}

type authz struct {
	ID         string
	Domain     string
	Status     string
	Challenges []*challenge
}

type order struct {
	ID          string
	AcctID      string
	Domains     []string
	Status      string
	Authzs      []*authz
	CertPEM     []byte
	FinalizedAt time.Time
}

type caServer struct {
	mu             sync.Mutex
	baseURL        string
	targetHost     string
	http01Port     int
	alpn01Port     int
	injectBadNonce bool
	badNonceDone   bool
	delay          time.Duration
	cbTimeout      time.Duration
	verbose        bool

	caKey  *ecdsa.PrivateKey
	caCert *x509.Certificate
	caPEM  []byte

	nonces   map[string]bool
	accounts map[string]*account
	authzs   map[string]*authz
	challs   map[string]*challenge
	orders   map[string]*order
	seq      int
}

func (s *caServer) logf(format string, args ...any) {
	if !s.verbose {
		return
	}
	ts := time.Now().UTC().Format("15:04:05.000Z")
	fmt.Fprintf(os.Stderr, "[bao-mock-ca %s] "+format+"\n", append([]any{ts}, args...)...)
}

func b64u(b []byte) string {
	return base64.RawURLEncoding.EncodeToString(b)
}

func (s *caServer) newNonce() string {
	var b [16]byte
	_, _ = rand.Read(b[:])
	n := b64u(b[:])
	s.mu.Lock()
	s.nonces[n] = true
	s.mu.Unlock()
	return n
}

func (s *caServer) consumeNonce(n string) bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	if !s.nonces[n] {
		return false
	}
	delete(s.nonces, n)
	return true
}

func (s *caServer) nextID(prefix string) string {
	s.seq++
	return fmt.Sprintf("%s-%d", prefix, s.seq)
}

func writeProblem(w http.ResponseWriter, status int, typ, detail string) {
	w.Header().Set("Content-Type", "application/problem+json")
	w.WriteHeader(status)
	_ = json.NewEncoder(w).Encode(map[string]string{
		"type":   typ,
		"detail": detail,
	})
}

type jwsEnvelope struct {
	Protected string `json:"protected"`
	Payload   string `json:"payload"`
	Signature string `json:"signature"`
}

type jwkEC struct {
	Kty string `json:"kty"`
	Crv string `json:"crv"`
	X   string `json:"x"`
	Y   string `json:"y"`
}

type jwsProtected struct {
	Alg   string `json:"alg"`
	Nonce string `json:"nonce"`
	URL   string `json:"url"`
	Kid   string `json:"kid"`
	Jwk   *jwkEC `json:"jwk"`
}

func parseJwkP256(j *jwkEC) (*ecdsa.PublicKey, string, error) {
	if j == nil || j.Kty != "EC" || j.Crv != "P-256" {
		return nil, "", fmt.Errorf("expected EC P-256 JWK")
	}
	xb, err := base64.RawURLEncoding.DecodeString(j.X)
	if err != nil || len(xb) != 32 {
		return nil, "", fmt.Errorf("invalid JWK x")
	}
	yb, err := base64.RawURLEncoding.DecodeString(j.Y)
	if err != nil || len(yb) != 32 {
		return nil, "", fmt.Errorf("invalid JWK y")
	}
	x := new(big.Int).SetBytes(xb)
	y := new(big.Int).SetBytes(yb)
	curve := elliptic.P256()
	if !curve.IsOnCurve(x, y) {
		return nil, "", fmt.Errorf("point not on P-256")
	}
	// RFC 7638 canonical JSON JWK thumbprint
	canon := fmt.Sprintf(`{"crv":"P-256","kty":"EC","x":"%s","y":"%s"}`, j.X, j.Y)
	sum := sha256.Sum256([]byte(canon))
	return &ecdsa.PublicKey{Curve: curve, X: x, Y: y}, b64u(sum[:]), nil
}

func (s *caServer) verifyJWS(
	w http.ResponseWriter,
	r *http.Request,
	expectJwk bool,
) (*account, *ecdsa.PublicKey, string, []byte, bool) {
	// Always attach a fresh Replay-Nonce on every response
	w.Header().Set("Replay-Nonce", s.newNonce())

	if !strings.HasPrefix(r.Header.Get("Content-Type"), "application/jose+json") {
		writeProblem(w, 415, "urn:ietf:params:acme:error:malformed", "expected application/jose+json")
		return nil, nil, "", nil, false
	}

	rawBody, err := io.ReadAll(io.LimitReader(r.Body, 1<<20))
	if err != nil {
		writeProblem(w, 400, "urn:ietf:params:acme:error:malformed", "body read failed")
		return nil, nil, "", nil, false
	}

	var env jwsEnvelope
	if err := json.Unmarshal(rawBody, &env); err != nil {
		writeProblem(w, 400, "urn:ietf:params:acme:error:malformed", "invalid JWS JSON")
		return nil, nil, "", nil, false
	}

	protBytes, err := base64.RawURLEncoding.DecodeString(env.Protected)
	if err != nil {
		writeProblem(w, 400, "urn:ietf:params:acme:error:malformed", "invalid protected base64url")
		return nil, nil, "", nil, false
	}
	var prot jwsProtected
	if err := json.Unmarshal(protBytes, &prot); err != nil {
		writeProblem(w, 400, "urn:ietf:params:acme:error:malformed", "invalid protected JSON")
		return nil, nil, "", nil, false
	}

	if prot.Alg != "ES256" {
		writeProblem(w, 400, "urn:ietf:params:acme:error:badSignatureAlgorithm", "only ES256 supported")
		return nil, nil, "", nil, false
	}
	expectedURL := s.baseURL + r.URL.Path
	if prot.URL != expectedURL {
		s.logf("JWS url mismatch from %s: got %q want %q", r.RemoteAddr, prot.URL, expectedURL)
		writeProblem(w, 400, "urn:ietf:params:acme:error:unauthorized",
			fmt.Sprintf("url mismatch: got %q want %q", prot.URL, expectedURL))
		return nil, nil, "", nil, false
	}

	// Optional injected badNonce test on first /new-order
	s.mu.Lock()
	inject := s.injectBadNonce && !s.badNonceDone && r.URL.Path == "/new-order"
	if inject {
		s.badNonceDone = true
	}
	s.mu.Unlock()
	if inject {
		s.logf("injecting badNonce on %s for %s", r.URL.Path, r.RemoteAddr)
		writeProblem(w, 400, "urn:ietf:params:acme:error:badNonce", "injected badNonce test")
		return nil, nil, "", nil, false
	}

	if !s.consumeNonce(prot.Nonce) {
		s.logf("badNonce on %s from %s", r.URL.Path, r.RemoteAddr)
		writeProblem(w, 400, "urn:ietf:params:acme:error:badNonce", "invalid or replayed nonce")
		return nil, nil, "", nil, false
	}

	var acct *account
	var pub *ecdsa.PublicKey
	var thumb string

	if expectJwk {
		if prot.Kid != "" || prot.Jwk == nil {
			writeProblem(w, 400, "urn:ietf:params:acme:error:malformed", "newAccount requires jwk")
			return nil, nil, "", nil, false
		}
		pub, thumb, err = parseJwkP256(prot.Jwk)
		if err != nil {
			writeProblem(w, 400, "urn:ietf:params:acme:error:malformed", err.Error())
			return nil, nil, "", nil, false
		}
	} else {
		if prot.Jwk != nil || prot.Kid == "" {
			writeProblem(w, 400, "urn:ietf:params:acme:error:malformed", "expected kid")
			return nil, nil, "", nil, false
		}
		s.mu.Lock()
		acct = s.accounts[prot.Kid]
		s.mu.Unlock()
		if acct == nil {
			writeProblem(w, 400, "urn:ietf:params:acme:error:accountDoesNotExist", "unknown kid")
			return nil, nil, "", nil, false
		}
		pub = acct.Pub
		thumb = acct.Thumbprint
	}

	sigBytes, err := base64.RawURLEncoding.DecodeString(env.Signature)
	if err != nil || len(sigBytes) != 64 {
		writeProblem(w, 403, "urn:ietf:params:acme:error:unauthorized", "invalid ES256 raw64 signature length")
		return nil, nil, "", nil, false
	}
	signingInput := env.Protected + "." + env.Payload
	digest := sha256.Sum256([]byte(signingInput))
	rInt := new(big.Int).SetBytes(sigBytes[:32])
	sInt := new(big.Int).SetBytes(sigBytes[32:])
	if !ecdsa.Verify(pub, digest[:], rInt, sInt) {
		writeProblem(w, 403, "urn:ietf:params:acme:error:unauthorized", "ES256 signature verification failed")
		return nil, nil, "", nil, false
	}

	payload, err := base64.RawURLEncoding.DecodeString(env.Payload)
	if err != nil {
		writeProblem(w, 400, "urn:ietf:params:acme:error:malformed", "invalid payload base64url")
		return nil, nil, "", nil, false
	}

	return acct, pub, thumb, payload, true
}

func (s *caServer) handleDirectory(w http.ResponseWriter, r *http.Request) {
	s.logf("%s /directory from %s", r.Method, r.RemoteAddr)
	w.Header().Set("Content-Type", "application/json")
	_ = json.NewEncoder(w).Encode(map[string]string{
		"newNonce":   s.baseURL + "/new-nonce",
		"newAccount": s.baseURL + "/new-acct",
		"newOrder":   s.baseURL + "/new-order",
	})
}

func (s *caServer) handleRootPEM(w http.ResponseWriter, r *http.Request) {
	w.Header().Set("Content-Type", "application/x-pem-file")
	_, _ = w.Write(s.caPEM)
}

func (s *caServer) handleNewNonce(w http.ResponseWriter, r *http.Request) {
	s.logf("%s /new-nonce from %s", r.Method, r.RemoteAddr)
	w.Header().Set("Replay-Nonce", s.newNonce())
	w.Header().Set("Cache-Control", "no-store")
	w.WriteHeader(http.StatusOK)
}

func (s *caServer) handleNewAccount(w http.ResponseWriter, r *http.Request) {
	_, pub, thumb, payload, ok := s.verifyJWS(w, r, true)
	if !ok {
		return
	}
	var body struct {
		TermsOfServiceAgreed bool     `json:"termsOfServiceAgreed"`
		Contact              []string `json:"contact"`
	}
	if err := json.Unmarshal(payload, &body); err != nil || !body.TermsOfServiceAgreed {
		writeProblem(w, 400, "urn:ietf:params:acme:error:malformed", "must agree to ToS")
		return
	}
	s.mu.Lock()
	id := s.nextID("acct")
	loc := s.baseURL + "/acct/" + id
	s.accounts[loc] = &account{ID: id, Pub: pub, Thumbprint: thumb}
	s.mu.Unlock()

	s.logf("created account %s (thumbprint=%s) from %s", id, thumb[:12]+"...", r.RemoteAddr)

	w.Header().Set("Location", loc)
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(http.StatusCreated)
	_ = json.NewEncoder(w).Encode(map[string]any{
		"status":  "valid",
		"contact": body.Contact,
	})
}

func (s *caServer) handleNewOrder(w http.ResponseWriter, r *http.Request) {
	acct, _, _, payload, ok := s.verifyJWS(w, r, false)
	if !ok {
		return
	}
	var body struct {
		Identifiers []struct {
			Type  string `json:"type"`
			Value string `json:"value"`
		} `json:"identifiers"`
	}
	if err := json.Unmarshal(payload, &body); err != nil || len(body.Identifiers) == 0 {
		writeProblem(w, 400, "urn:ietf:params:acme:error:malformed", "missing identifiers")
		return
	}

	s.mu.Lock()
	ordID := s.nextID("ord")
	ord := &order{
		ID:     ordID,
		AcctID: acct.ID,
		Status: "pending",
	}
	var authzURLs []string
	for _, ident := range body.Identifiers {
		if ident.Type != "dns" || ident.Value == "" {
			s.mu.Unlock()
			writeProblem(w, 400, "urn:ietf:params:acme:error:unsupportedIdentifier", "only dns supported")
			return
		}
		ord.Domains = append(ord.Domains, ident.Value)
		azID := s.nextID("authz")
		var tok1, tok2 [24]byte
		_, _ = rand.Read(tok1[:])
		_, _ = rand.Read(tok2[:])
		cHTTP := &challenge{
			ID:     s.nextID("chall"),
			Type:   "http-01",
			Token:  b64u(tok1[:]),
			Status: "pending",
			Domain: ident.Value,
			AcctID: acct.ID,
		}
		cALPN := &challenge{
			ID:     s.nextID("chall"),
			Type:   "tls-alpn-01",
			Token:  b64u(tok2[:]),
			Status: "pending",
			Domain: ident.Value,
			AcctID: acct.ID,
		}
		az := &authz{
			ID:         azID,
			Domain:     ident.Value,
			Status:     "pending",
			Challenges: []*challenge{cHTTP, cALPN},
		}
		s.challs[cHTTP.ID] = cHTTP
		s.challs[cALPN.ID] = cALPN
		s.authzs[azID] = az
		ord.Authzs = append(ord.Authzs, az)
		authzURLs = append(authzURLs, s.baseURL+"/authz/"+azID)
	}
	s.orders[ordID] = ord
	s.mu.Unlock()

	s.logf("created order %s for domains=%v", ordID, ord.Domains)

	loc := s.baseURL + "/order/" + ordID
	w.Header().Set("Location", loc)
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(http.StatusCreated)
	_ = json.NewEncoder(w).Encode(map[string]any{
		"status":         ord.Status,
		"authorizations": authzURLs,
		"finalize":       s.baseURL + "/finalize/" + ordID,
	})
}

func (s *caServer) handleAuthz(w http.ResponseWriter, r *http.Request) {
	_, _, _, payload, ok := s.verifyJWS(w, r, false)
	if !ok {
		return
	}
	if len(payload) != 0 {
		writeProblem(w, 400, "urn:ietf:params:acme:error:malformed", "expected POST-as-GET empty payload")
		return
	}
	id := strings.TrimPrefix(r.URL.Path, "/authz/")
	s.mu.Lock()
	az := s.authzs[id]
	if az == nil {
		s.mu.Unlock()
		writeProblem(w, 404, "urn:ietf:params:acme:error:malformed", "authz not found")
		return
	}
	chs := make([]map[string]string, 0, len(az.Challenges))
	for _, c := range az.Challenges {
		chs = append(chs, map[string]string{
			"type":   c.Type,
			"status": c.Status,
			"url":    s.baseURL + "/chall/" + c.ID,
			"token":  c.Token,
		})
	}
	resp := map[string]any{
		"status":     az.Status,
		"identifier": map[string]string{"type": "dns", "value": az.Domain},
		"challenges": chs,
	}
	s.mu.Unlock()

	w.Header().Set("Content-Type", "application/json")
	_ = json.NewEncoder(w).Encode(resp)
}

func (s *caServer) handleChallenge(w http.ResponseWriter, r *http.Request) {
	acct, _, _, payload, ok := s.verifyJWS(w, r, false)
	if !ok {
		return
	}
	id := strings.TrimPrefix(r.URL.Path, "/chall/")
	s.mu.Lock()
	ch := s.challs[id]
	if ch == nil {
		s.mu.Unlock()
		writeProblem(w, 404, "urn:ietf:params:acme:error:malformed", "challenge not found")
		return
	}
	if string(payload) == "{}" && ch.Status == "pending" {
		ch.Status = "processing"
		thumb := acct.Thumbprint
		s.logf("triggered %s validation for %s (domain=%s)", ch.Type, ch.ID, ch.Domain)
		go s.validateChallenge(ch, thumb)
	}
	resp := map[string]string{
		"type":   ch.Type,
		"status": ch.Status,
		"url":    s.baseURL + "/chall/" + ch.ID,
		"token":  ch.Token,
	}
	s.mu.Unlock()

	if resp["status"] == "processing" {
		w.Header().Set("Retry-After", "1")
	}
	w.Header().Set("Content-Type", "application/json")
	_ = json.NewEncoder(w).Encode(resp)
}

func (s *caServer) validateChallenge(ch *challenge, thumbprint string) {
	if s.delay > 0 {
		time.Sleep(s.delay)
	}
	expectedKeyAuth := ch.Token + "." + thumbprint
	valid := false

	switch ch.Type {
	case "http-01":
		addr := net.JoinHostPort(s.targetHost, strconv.Itoa(s.http01Port))
		url := fmt.Sprintf("http://%s/.well-known/acme-challenge/%s", addr, ch.Token)
		req, err := http.NewRequest(http.MethodGet, url, nil)
		if err != nil {
			s.logf("http-01 request build failed: %v", err)
			break
		}
		req.Host = ch.Domain
		client := &http.Client{Timeout: s.cbTimeout}
		resp, err := client.Do(req)
		if err != nil {
			s.logf("http-01 callback %s (Host: %s) failed: %v", url, ch.Domain, err)
		} else {
			body, _ := io.ReadAll(io.LimitReader(resp.Body, 4096))
			_ = resp.Body.Close()
			got := strings.TrimSpace(string(body))
			if resp.StatusCode == 200 && got == expectedKeyAuth {
				valid = true
				s.logf("http-01 PASS for %s via %s", ch.Domain, addr)
			} else {
				s.logf("http-01 FAIL for %s via %s: status=%d body_len=%d", ch.Domain, addr, resp.StatusCode, len(got))
			}
		}
	case "tls-alpn-01":
		addr := net.JoinHostPort(s.targetHost, strconv.Itoa(s.alpn01Port))
		conn, err := tls.DialWithDialer(&net.Dialer{Timeout: s.cbTimeout}, "tcp", addr, &tls.Config{
			ServerName:         ch.Domain,
			NextProtos:         []string{"acme-tls/1"},
			InsecureSkipVerify: true,
		})
		if err != nil {
			s.logf("tls-alpn-01 dial %s (SNI=%s) failed: %v", addr, ch.Domain, err)
		} else {
			state := conn.ConnectionState()
			_ = conn.Close()
			if state.NegotiatedProtocol != "acme-tls/1" || len(state.PeerCertificates) == 0 {
				s.logf("tls-alpn-01 FAIL bad ALPN=%q certs=%d", state.NegotiatedProtocol, len(state.PeerCertificates))
			} else {
				cert := state.PeerCertificates[0]
				if err := cert.CheckSignature(cert.SignatureAlgorithm, cert.RawTBSCertificate, cert.Signature); err != nil {
					s.logf("tls-alpn-01 FAIL CheckSignature: %v", err)
				} else if len(cert.DNSNames) != 1 || cert.DNSNames[0] != ch.Domain {
					s.logf("tls-alpn-01 FAIL DNSNames=%v want %q", cert.DNSNames, ch.Domain)
				} else {
					wantDigest := sha256.Sum256([]byte(expectedKeyAuth))
					for _, ext := range cert.Extensions {
						if ext.Id.Equal(oidAcmeValidationV1) && ext.Critical {
							var inner []byte
							if rest, err := asn1.Unmarshal(ext.Value, &inner); err == nil &&
								len(rest) == 0 && len(inner) == 32 &&
								string(inner) == string(wantDigest[:]) {
								valid = true
							}
						}
					}
					if valid {
						s.logf("tls-alpn-01 PASS for %s via %s (TLS 0x%04x)", ch.Domain, addr, state.Version)
					} else {
						s.logf("tls-alpn-01 FAIL acmeValidation-v1 digest mismatch")
					}
				}
			}
		}
	}

	s.mu.Lock()
	defer s.mu.Unlock()
	if valid {
		ch.Status = "valid"
		for _, az := range s.authzs {
			for _, c := range az.Challenges {
				if c == ch {
					az.Status = "valid"
				}
			}
		}
	} else {
		ch.Status = "invalid"
	}
}

func (s *caServer) handleFinalize(w http.ResponseWriter, r *http.Request) {
	_, _, _, payload, ok := s.verifyJWS(w, r, false)
	if !ok {
		return
	}
	id := strings.TrimPrefix(r.URL.Path, "/finalize/")
	var body struct {
		CSR string `json:"csr"`
	}
	if err := json.Unmarshal(payload, &body); err != nil || body.CSR == "" {
		writeProblem(w, 400, "urn:ietf:params:acme:error:malformed", "missing csr")
		return
	}
	csrDER, err := base64.RawURLEncoding.DecodeString(body.CSR)
	if err != nil {
		writeProblem(w, 400, "urn:ietf:params:acme:error:badCSR", "bad csr base64url")
		return
	}
	csr, err := x509.ParseCertificateRequest(csrDER)
	if err != nil {
		writeProblem(w, 400, "urn:ietf:params:acme:error:badCSR", "ParseCertificateRequest: "+err.Error())
		return
	}
	if err := csr.CheckSignature(); err != nil {
		writeProblem(w, 400, "urn:ietf:params:acme:error:badCSR", "CSR signature invalid: "+err.Error())
		return
	}

	s.mu.Lock()
	ord := s.orders[id]
	if ord == nil {
		s.mu.Unlock()
		writeProblem(w, 404, "urn:ietf:params:acme:error:malformed", "order not found")
		return
	}
	for _, az := range ord.Authzs {
		if az.Status != "valid" {
			s.mu.Unlock()
			writeProblem(w, 403, "urn:ietf:params:acme:error:orderNotReady", "authz not valid")
			return
		}
	}
	if len(csr.DNSNames) != len(ord.Domains) {
		s.mu.Unlock()
		writeProblem(w, 400, "urn:ietf:params:acme:error:badCSR", "CSR DNSNames count mismatch")
		return
	}
	for i, d := range ord.Domains {
		if csr.DNSNames[i] != d {
			s.mu.Unlock()
			writeProblem(w, 400, "urn:ietf:params:acme:error:badCSR", "CSR DNSName mismatch")
			return
		}
	}

	serialLimit := new(big.Int).Lsh(big.NewInt(1), 120)
	serial, _ := rand.Int(rand.Reader, serialLimit)
	now := time.Now().UTC().Truncate(time.Second)
	tmpl := &x509.Certificate{
		SerialNumber: serial,
		Subject:      pkix.Name{CommonName: ord.Domains[0]},
		DNSNames:     ord.Domains,
		NotBefore:    now.Add(-5 * time.Minute),
		NotAfter:     now.Add(90 * 24 * time.Hour),
		KeyUsage:     x509.KeyUsageDigitalSignature,
		ExtKeyUsage:  []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
	}
	leafDER, err := x509.CreateCertificate(rand.Reader, tmpl, s.caCert, csr.PublicKey, s.caKey)
	if err != nil {
		s.mu.Unlock()
		writeProblem(w, 500, "urn:ietf:params:acme:error:serverInternal", err.Error())
		return
	}
	leafPEM := pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: leafDER})
	ord.CertPEM = append(leafPEM, s.caPEM...)
	ord.Status = "processing"
	ord.FinalizedAt = time.Now()
	domains := append([]string(nil), ord.Domains...)
	s.mu.Unlock()

	s.logf("finalized order %s: issued P-256-signed leaf cert for %v (serial=%x)", id, domains, serial)

	w.Header().Set("Retry-After", "1")
	w.Header().Set("Content-Type", "application/json")
	_ = json.NewEncoder(w).Encode(map[string]any{
		"status":   "processing",
		"finalize": s.baseURL + "/finalize/" + ord.ID,
	})
}

func (s *caServer) handleOrder(w http.ResponseWriter, r *http.Request) {
	_, _, _, payload, ok := s.verifyJWS(w, r, false)
	if !ok {
		return
	}
	if len(payload) != 0 {
		writeProblem(w, 400, "urn:ietf:params:acme:error:malformed", "expected POST-as-GET")
		return
	}
	id := strings.TrimPrefix(r.URL.Path, "/order/")
	s.mu.Lock()
	ord := s.orders[id]
	if ord == nil {
		s.mu.Unlock()
		writeProblem(w, 404, "urn:ietf:params:acme:error:malformed", "order not found")
		return
	}
	if ord.Status == "processing" && len(ord.CertPEM) > 0 {
		ord.Status = "valid"
	}
	resp := map[string]any{
		"status":   ord.Status,
		"finalize": s.baseURL + "/finalize/" + ord.ID,
	}
	if ord.Status == "valid" {
		resp["certificate"] = s.baseURL + "/cert/" + ord.ID
	}
	s.mu.Unlock()

	w.Header().Set("Content-Type", "application/json")
	_ = json.NewEncoder(w).Encode(resp)
}

func (s *caServer) handleCert(w http.ResponseWriter, r *http.Request) {
	_, _, _, payload, ok := s.verifyJWS(w, r, false)
	if !ok {
		return
	}
	if len(payload) != 0 {
		writeProblem(w, 400, "urn:ietf:params:acme:error:malformed", "expected POST-as-GET")
		return
	}
	id := strings.TrimPrefix(r.URL.Path, "/cert/")
	s.mu.Lock()
	ord := s.orders[id]
	s.mu.Unlock()
	if ord == nil || len(ord.CertPEM) == 0 {
		writeProblem(w, 404, "urn:ietf:params:acme:error:malformed", "cert not found")
		return
	}
	s.logf("serving PEM certificate chain (%d bytes) for order %s", len(ord.CertPEM), id)
	w.Header().Set("Content-Type", "application/pem-certificate-chain")
	_, _ = w.Write(ord.CertPEM)
}

func buildServerTLSCert(caKey *ecdsa.PrivateKey, caCert *x509.Certificate, listenAddr string) (tls.Certificate, error) {
	srvKey, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		return tls.Certificate{}, err
	}
	ips := []net.IP{net.ParseIP("127.0.0.1"), net.ParseIP("10.77.0.1")}
	dnsNames := []string{"localhost", "acme.bao.local"}
	if host, _, err := net.SplitHostPort(listenAddr); err == nil && host != "" {
		if ip := net.ParseIP(host); ip != nil {
			found := false
			for _, existing := range ips {
				if existing.Equal(ip) {
					found = true
					break
				}
			}
			if !found {
				ips = append(ips, ip)
			}
		} else {
			dnsNames = append(dnsNames, host)
		}
	}
	now := time.Now().UTC().Truncate(time.Second)
	tmpl := &x509.Certificate{
		SerialNumber: big.NewInt(2),
		Subject:      pkix.Name{CommonName: "bao-mock-ca"},
		DNSNames:     dnsNames,
		IPAddresses:  ips,
		NotBefore:    now.Add(-time.Hour),
		NotAfter:     now.Add(30 * 24 * time.Hour),
		KeyUsage:     x509.KeyUsageDigitalSignature,
		ExtKeyUsage:  []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, caCert, &srvKey.PublicKey, caKey)
	if err != nil {
		return tls.Certificate{}, err
	}
	return tls.Certificate{
		Certificate: [][]byte{der, caCert.Raw},
		PrivateKey:  srvKey,
	}, nil
}

func newHandler(srv *caServer) *http.ServeMux {
	mux := http.NewServeMux()
	mux.HandleFunc("/directory", srv.handleDirectory)
	mux.HandleFunc("/root.pem", srv.handleRootPEM)
	mux.HandleFunc("/new-nonce", srv.handleNewNonce)
	mux.HandleFunc("/new-acct", srv.handleNewAccount)
	mux.HandleFunc("/new-order", srv.handleNewOrder)
	mux.HandleFunc("/authz/", srv.handleAuthz)
	mux.HandleFunc("/chall/", srv.handleChallenge)
	mux.HandleFunc("/finalize/", srv.handleFinalize)
	mux.HandleFunc("/order/", srv.handleOrder)
	mux.HandleFunc("/cert/", srv.handleCert)
	return mux
}

func generateRootCA() (*ecdsa.PrivateKey, *x509.Certificate, []byte, error) {
	caKey, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		return nil, nil, nil, err
	}
	caTmpl := &x509.Certificate{
		SerialNumber:          big.NewInt(1),
		Subject:               pkix.Name{CommonName: "Bao-Min Test Root CA"},
		NotBefore:             time.Now().UTC().Add(-time.Hour),
		NotAfter:              time.Now().UTC().Add(365 * 24 * time.Hour),
		KeyUsage:              x509.KeyUsageCertSign | x509.KeyUsageCRLSign,
		BasicConstraintsValid: true,
		IsCA:                  true,
	}
	caDER, err := x509.CreateCertificate(rand.Reader, caTmpl, caTmpl, &caKey.PublicKey, caKey)
	if err != nil {
		return nil, nil, nil, err
	}
	caCert, err := x509.ParseCertificate(caDER)
	if err != nil {
		return nil, nil, nil, err
	}
	caPEM := pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: caDER})
	return caKey, caCert, caPEM, nil
}

func main() {
	listenAddr := flag.String("listen", "10.77.0.1:14000", "TCP listen address for ACME v2 API (e.g. 10.77.0.1:14000 or 127.0.0.1:0)")
	baseURLFlag := flag.String("base-url", "", "Override advertised ACME base URL (default: http(s)://<bound-addr>)")
	targetHost := flag.String("target-host", "10.77.0.2", "Target IP/host for HTTP-01 and TLS-ALPN-01 callbacks (Baochip IP)")
	http01Port := flag.Int("http01-port", 80, "HTTP-01 callback port on -target-host")
	alpn01Port := flag.Int("alpn01-port", 443, "TLS-ALPN-01 callback port on -target-host")
	useTLS := flag.Bool("tls", false, "Serve ACME v2 API over HTTPS (signed by ephemeral Test Root CA)")
	caOut := flag.String("ca-out", "", "Optional file path to write generated Test Root CA PEM (for curl --cacert)")
	injectBadNonce := flag.Bool("inject-bad-nonce", false, "Reject first /new-order with badNonce")
	delayMs := flag.Int("delay-ms", 60, "Validation callback delay in ms")
	cbTimeout := flag.Duration("timeout", 5*time.Second, "Timeout for HTTP-01 and TLS-ALPN-01 callbacks")
	verbose := flag.Bool("verbose", true, "Log ACME requests and challenge validation results to stderr")
	flag.Parse()

	caKey, caCert, caPEM, err := generateRootCA()
	if err != nil {
		fmt.Fprintf(os.Stderr, "bao-mock-ca: generate root CA: %v\n", err)
		os.Exit(1)
	}
	if *caOut != "" {
		if err := os.WriteFile(*caOut, caPEM, 0o644); err != nil {
			fmt.Fprintf(os.Stderr, "bao-mock-ca: write %s: %v\n", *caOut, err)
			os.Exit(1)
		}
	}

	ln, err := net.Listen("tcp", *listenAddr)
	if err != nil {
		fmt.Fprintf(os.Stderr, "bao-mock-ca: listen %s: %v\n", *listenAddr, err)
		os.Exit(1)
	}

	scheme := "http"
	if *useTLS {
		scheme = "https"
		tlsCert, err := buildServerTLSCert(caKey, caCert, ln.Addr().String())
		if err != nil {
			fmt.Fprintf(os.Stderr, "bao-mock-ca: server TLS cert: %v\n", err)
			os.Exit(1)
		}
		ln = tls.NewListener(ln, &tls.Config{
			Certificates: []tls.Certificate{tlsCert},
			MinVersion:   tls.VersionTLS12,
		})
	}

	baseURL := strings.TrimRight(*baseURLFlag, "/")
	if baseURL == "" {
		baseURL = scheme + "://" + ln.Addr().String()
	}

	srv := &caServer{
		baseURL:        baseURL,
		targetHost:     *targetHost,
		http01Port:     *http01Port,
		alpn01Port:     *alpn01Port,
		injectBadNonce: *injectBadNonce,
		delay:          time.Duration(*delayMs) * time.Millisecond,
		cbTimeout:      *cbTimeout,
		verbose:        *verbose,
		caKey:          caKey,
		caCert:         caCert,
		caPEM:          caPEM,
		nonces:         make(map[string]bool),
		accounts:       make(map[string]*account),
		authzs:         make(map[string]*authz),
		challs:         make(map[string]*challenge),
		orders:         make(map[string]*order),
	}

	mux := newHandler(srv)

	fmt.Fprintf(os.Stdout, "READY %s\n", baseURL)
	_ = os.Stdout.Sync()
	srv.logf("ACME v2 directory=%s/directory target=%s (http-01:%d, tls-alpn-01:%d) root-pem=%s/root.pem",
		baseURL, *targetHost, *http01Port, *alpn01Port, baseURL)

	if err := http.Serve(ln, mux); err != nil {
		fmt.Fprintf(os.Stderr, "bao-mock-ca: serve: %v\n", err)
		os.Exit(1)
	}
}
