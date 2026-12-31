package main

import (
	"bytes"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/sha256"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/asn1"
	"encoding/json"
	"encoding/pem"
	"fmt"
	"io"
	"math/big"
	"net"
	"net/http"
	"strings"
	"sync"
	"testing"
	"time"
)

func signJWS(t *testing.T, key *ecdsa.PrivateKey, urlStr, nonce, kid string, payload []byte) []byte {
	t.Helper()
	prot := map[string]any{
		"alg":   "ES256",
		"nonce": nonce,
		"url":   urlStr,
	}
	if kid != "" {
		prot["kid"] = kid
	} else {
		xb := make([]byte, 32)
		yb := make([]byte, 32)
		key.X.FillBytes(xb)
		key.Y.FillBytes(yb)
		prot["jwk"] = map[string]string{
			"kty": "EC",
			"crv": "P-256",
			"x":   b64u(xb),
			"y":   b64u(yb),
		}
	}
	protJSON, err := json.Marshal(prot)
	if err != nil {
		t.Fatal(err)
	}
	protB64 := b64u(protJSON)
	payB64 := b64u(payload)
	digest := sha256.Sum256([]byte(protB64 + "." + payB64))
	r, s, err := ecdsa.Sign(rand.Reader, key, digest[:])
	if err != nil {
		t.Fatal(err)
	}
	sig := make([]byte, 64)
	r.FillBytes(sig[:32])
	s.FillBytes(sig[32:])
	env, err := json.Marshal(jwsEnvelope{
		Protected: protB64,
		Payload:   payB64,
		Signature: b64u(sig),
	})
	if err != nil {
		t.Fatal(err)
	}
	return env
}

func jwkThumbprint(pub *ecdsa.PublicKey) string {
	xb := make([]byte, 32)
	yb := make([]byte, 32)
	pub.X.FillBytes(xb)
	pub.Y.FillBytes(yb)
	canon := fmt.Sprintf(`{"crv":"P-256","kty":"EC","x":"%s","y":"%s"}`, b64u(xb), b64u(yb))
	sum := sha256.Sum256([]byte(canon))
	return b64u(sum[:])
}

func TestMockCAHTTP01AndALPN01(t *testing.T) {
	caKey, caCert, caPEM, err := generateRootCA()
	if err != nil {
		t.Fatal(err)
	}

	// Start HTTP-01 responder on ephemeral localhost port
	var (
		mu         sync.Mutex
		httpToken  string
		httpKeyAut string
		gotHostHdr string
		alpnCert   tls.Certificate
	)
	httpLn, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer httpLn.Close()
	httpPort := httpLn.Addr().(*net.TCPAddr).Port

	httpSrv := &http.Server{Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		mu.Lock()
		tok := httpToken
		ka := httpKeyAut
		gotHostHdr = r.Host
		mu.Unlock()
		if r.URL.Path == "/.well-known/acme-challenge/"+tok {
			_, _ = w.Write([]byte(ka))
			return
		}
		http.NotFound(w, r)
	})}
	go func() { _ = httpSrv.Serve(httpLn) }()
	defer httpSrv.Close()

	// Start TLS-ALPN-01 responder on ephemeral localhost port
	alpnLn, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer alpnLn.Close()
	alpnPort := alpnLn.Addr().(*net.TCPAddr).Port
	tlsLn := tls.NewListener(alpnLn, &tls.Config{
		NextProtos: []string{"acme-tls/1"},
		GetCertificate: func(*tls.ClientHelloInfo) (*tls.Certificate, error) {
			mu.Lock()
			c := alpnCert
			mu.Unlock()
			return &c, nil
		},
	})
	go func() {
		for {
			c, err := tlsLn.Accept()
			if err != nil {
				return
			}
			go func(conn net.Conn) {
				defer conn.Close()
				_ = conn.(*tls.Conn).Handshake()
			}(c)
		}
	}()

	// Start mock CA over TLS to also test -tls mode
	caLn, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer caLn.Close()
	srvCert, err := buildServerTLSCert(caKey, caCert, caLn.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	baseURL := "https://" + caLn.Addr().String()
	srv := &caServer{
		baseURL:    baseURL,
		targetHost: "127.0.0.1",
		http01Port: httpPort,
		alpn01Port: alpnPort,
		delay:      10 * time.Millisecond,
		cbTimeout:  2 * time.Second,
		verbose:    false,
		caKey:      caKey,
		caCert:     caCert,
		caPEM:      caPEM,
		nonces:     make(map[string]bool),
		accounts:   make(map[string]*account),
		authzs:     make(map[string]*authz),
		challs:     make(map[string]*challenge),
		orders:     make(map[string]*order),
	}
	caHTTP := &http.Server{Handler: newHandler(srv)}
	go func() {
		_ = caHTTP.Serve(tls.NewListener(caLn, &tls.Config{Certificates: []tls.Certificate{srvCert}}))
	}()
	defer caHTTP.Close()

	roots := x509.NewCertPool()
	if !roots.AppendCertsFromPEM(caPEM) {
		t.Fatal("failed to parse root CA PEM")
	}
	client := &http.Client{
		Timeout: 5 * time.Second,
		Transport: &http.Transport{
			TLSClientConfig: &tls.Config{RootCAs: roots},
		},
	}

	// Verify /root.pem over HTTPS
	rResp, err := client.Get(baseURL + "/root.pem")
	if err != nil {
		t.Fatalf("GET /root.pem: %v", err)
	}
	rBody, _ := io.ReadAll(rResp.Body)
	_ = rResp.Body.Close()
	if !bytes.Equal(rBody, caPEM) {
		t.Fatalf("/root.pem mismatch")
	}

	// Fetch directory
	dResp, err := client.Get(baseURL + "/directory")
	if err != nil {
		t.Fatal(err)
	}
	var dir map[string]string
	if err := json.NewDecoder(dResp.Body).Decode(&dir); err != nil {
		t.Fatal(err)
	}
	_ = dResp.Body.Close()

	// Helper to run full issuance for a given challenge type
	runFlow := func(challType, domain string) {
		t.Helper()
		acctKey, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
		if err != nil {
			t.Fatal(err)
		}
		thumb := jwkThumbprint(&acctKey.PublicKey)

		// HEAD /new-nonce
		nResp, err := client.Head(dir["newNonce"])
		if err != nil {
			t.Fatal(err)
		}
		_ = nResp.Body.Close()
		nonce := nResp.Header.Get("Replay-Nonce")
		if nonce == "" {
			t.Fatal("missing Replay-Nonce")
		}

		postJWS := func(u, kid string, payload []byte) (*http.Response, []byte) {
			t.Helper()
			jws := signJWS(t, acctKey, u, nonce, kid, payload)
			resp, err := client.Post(u, "application/jose+json", bytes.NewReader(jws))
			if err != nil {
				t.Fatalf("POST %s: %v", u, err)
			}
			body, _ := io.ReadAll(resp.Body)
			_ = resp.Body.Close()
			if next := resp.Header.Get("Replay-Nonce"); next != "" {
				nonce = next
			}
			return resp, body
		}

		// newAccount
		resp, body := postJWS(dir["newAccount"], "", []byte(`{"termsOfServiceAgreed":true}`))
		if resp.StatusCode != 201 {
			t.Fatalf("newAccount status=%d body=%s", resp.StatusCode, body)
		}
		kid := resp.Header.Get("Location")

		// newOrder
		ordReq := fmt.Sprintf(`{"identifiers":[{"type":"dns","value":%q}]}`, domain)
		resp, body = postJWS(dir["newOrder"], kid, []byte(ordReq))
		if resp.StatusCode != 201 {
			t.Fatalf("newOrder status=%d body=%s", resp.StatusCode, body)
		}
		orderURL := resp.Header.Get("Location")
		var ord struct {
			Authorizations []string `json:"authorizations"`
			Finalize       string   `json:"finalize"`
		}
		if err := json.Unmarshal(body, &ord); err != nil {
			t.Fatal(err)
		}

		// authz POST-as-GET
		resp, body = postJWS(ord.Authorizations[0], kid, nil)
		if resp.StatusCode != 200 {
			t.Fatalf("authz status=%d body=%s", resp.StatusCode, body)
		}
		var az struct {
			Challenges []struct {
				Type  string `json:"type"`
				URL   string `json:"url"`
				Token string `json:"token"`
			} `json:"challenges"`
		}
		if err := json.Unmarshal(body, &az); err != nil {
			t.Fatal(err)
		}
		var challURL, token string
		for _, c := range az.Challenges {
			if c.Type == challType {
				challURL = c.URL
				token = c.Token
			}
		}
		if challURL == "" {
			t.Fatalf("challenge %s not found", challType)
		}

		keyAuth := token + "." + thumb
		if challType == "http-01" {
			mu.Lock()
			httpToken = token
			httpKeyAut = keyAuth
			mu.Unlock()
		} else {
			// Build RFC 8737 self-signed cert
			alpnKey, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
			if err != nil {
				t.Fatal(err)
			}
			sum := sha256.Sum256([]byte(keyAuth))
			extVal, err := asn1.Marshal(sum[:])
			if err != nil {
				t.Fatal(err)
			}
			tmpl := &x509.Certificate{
				SerialNumber: big.NewInt(99),
				DNSNames:     []string{domain},
				NotBefore:    time.Now().Add(-time.Hour),
				NotAfter:     time.Now().Add(time.Hour),
				ExtraExtensions: []pkix.Extension{{
					Id:       oidAcmeValidationV1,
					Critical: true,
					Value:    extVal,
				}},
			}
			der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, &alpnKey.PublicKey, alpnKey)
			if err != nil {
				t.Fatal(err)
			}
			mu.Lock()
			alpnCert = tls.Certificate{Certificate: [][]byte{der}, PrivateKey: alpnKey}
			mu.Unlock()
		}

		// Trigger challenge
		resp, body = postJWS(challURL, kid, []byte(`{}`))
		if resp.StatusCode != 200 {
			t.Fatalf("trigger %s status=%d body=%s", challType, resp.StatusCode, body)
		}

		// Poll authz until valid
		valid := false
		for i := 0; i < 30; i++ {
			time.Sleep(25 * time.Millisecond)
			resp, body = postJWS(ord.Authorizations[0], kid, nil)
			var st struct {
				Status string `json:"status"`
			}
			_ = json.Unmarshal(body, &st)
			if st.Status == "valid" {
				valid = true
				break
			}
		}
		if !valid {
			t.Fatalf("%s authz did not become valid", challType)
		}
		if challType == "http-01" {
			mu.Lock()
			h := gotHostHdr
			mu.Unlock()
			if h != domain {
				t.Fatalf("http-01 Host header = %q, want %q", h, domain)
			}
		}

		// Finalize with P-256 CSR
		leafKey, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
		if err != nil {
			t.Fatal(err)
		}
		csrDER, err := x509.CreateCertificateRequest(rand.Reader, &x509.CertificateRequest{
			DNSNames: []string{domain},
		}, leafKey)
		if err != nil {
			t.Fatal(err)
		}
		finPayload, _ := json.Marshal(map[string]string{"csr": b64u(csrDER)})
		resp, body = postJWS(ord.Finalize, kid, finPayload)
		if resp.StatusCode != 200 {
			t.Fatalf("finalize status=%d body=%s", resp.StatusCode, body)
		}

		// Poll order for certificate URL
		resp, body = postJWS(orderURL, kid, nil)
		var ordDone struct {
			Status      string `json:"status"`
			Certificate string `json:"certificate"`
		}
		_ = json.Unmarshal(body, &ordDone)
		if ordDone.Status != "valid" || ordDone.Certificate == "" {
			t.Fatalf("order not valid: %s", body)
		}

		// Download certificate chain & verify against Test Root CA
		resp, pemBytes := postJWS(ordDone.Certificate, kid, nil)
		if resp.StatusCode != 200 {
			t.Fatalf("cert download status=%d", resp.StatusCode)
		}
		blk, _ := pem.Decode(pemBytes)
		if blk == nil {
			t.Fatalf("invalid PEM: %s", string(pemBytes))
		}
		leaf, err := x509.ParseCertificate(blk.Bytes)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := leaf.Verify(x509.VerifyOptions{
			DNSName: domain,
			Roots:   roots,
		}); err != nil {
			t.Fatalf("issued leaf cert failed verification for %s: %v", domain, err)
		}
		if !strings.Contains(leaf.Issuer.CommonName, "Bao-Min Test Root CA") {
			t.Fatalf("unexpected issuer: %q", leaf.Issuer.CommonName)
		}
	}

	runFlow("http-01", "bao-http.local")
	runFlow("tls-alpn-01", "bao-alpn.local")
}
