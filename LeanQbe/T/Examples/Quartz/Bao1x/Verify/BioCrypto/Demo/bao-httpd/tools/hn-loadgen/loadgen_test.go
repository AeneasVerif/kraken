package main

import (
	"bufio"
	"context"
	"crypto"
	"crypto/ecdsa"
	"crypto/ed25519"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/rsa"
	"crypto/sha256"
	"crypto/sha512"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"io"
	"log"
	"math/big"
	mathrand "math/rand/v2"
	"net"
	"net/http"
	"os"
	"strings"
	"sync/atomic"
	"syscall"
	"testing"
	"time"
)

type mockBaoServer struct {
	addr     string
	srv      *http.Server
	ln       net.Listener
	start    time.Time
	active   atomic.Int64
	reqs     atomic.Uint64
	hsFull   atomic.Uint64
	hsRes    atomic.Uint64
	evicted  atomic.Uint64
	shed     atomic.Uint64
	timedOut atomic.Uint64
}

func makeSelfSignedP256Cert(t *testing.T) tls.Certificate {
	t.Helper()
	priv, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatalf("ecdsa keygen: %v", err)
	}
	tmpl := &x509.Certificate{
		SerialNumber: big.NewInt(1),
		Subject:      pkix.Name{CommonName: "bao-test.local"},
		NotBefore:    time.Now().Add(-time.Hour),
		NotAfter:     time.Now().Add(24 * time.Hour),
		KeyUsage:     x509.KeyUsageDigitalSignature,
		ExtKeyUsage:  []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
		IPAddresses:  []net.IP{net.ParseIP("127.0.0.1")},
		DNSNames:     []string{"localhost", "bao-test.local"},
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, &priv.PublicKey, priv)
	if err != nil {
		t.Fatalf("create cert: %v", err)
	}
	return tls.Certificate{
		Certificate: [][]byte{der},
		PrivateKey:  priv,
	}
}

func startMockBaoServer(t *testing.T, curves []tls.CurveID, readHdrTimeout time.Duration) *mockBaoServer {
	t.Helper()
	cert := makeSelfSignedP256Cert(t)
	m := &mockBaoServer{
		start: time.Now(),
	}

	const etag = `"bao-v1-etag"`
	const htmlBody = "<!doctype html><html><body><h1>Hello from Baochip-1x</h1></body></html>"
	// Minimal static mock brotli-tagged payload (loadgen checks status + drains bytes).
	const brBody = "mock-brotli-prebaked-payload-bao-httpd"

	mux := http.NewServeMux()
	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		m.reqs.Add(1)
		if r.URL.Path != "/" {
			http.NotFound(w, r)
			return
		}
		w.Header().Set("ETag", etag)
		w.Header().Set("Cache-Control", "public, max-age=60")
		if r.Header.Get("If-None-Match") == etag {
			w.WriteHeader(http.StatusNotModified)
			return
		}
		if strings.Contains(r.Header.Get("Accept-Encoding"), "br") {
			w.Header().Set("Content-Encoding", "br")
			w.Header().Set("Content-Type", "text/html; charset=utf-8")
			w.Header().Set("Content-Length", fmt.Sprintf("%d", len(brBody)))
			w.WriteHeader(http.StatusOK)
			if r.Method != http.MethodHead {
				_, _ = w.Write([]byte(brBody))
			}
			return
		}
		w.Header().Set("Content-Type", "text/html; charset=utf-8")
		w.Header().Set("Content-Length", fmt.Sprintf("%d", len(htmlBody)))
		w.WriteHeader(http.StatusOK)
		if r.Method != http.MethodHead {
			_, _ = w.Write([]byte(htmlBody))
		}
	})

	mux.HandleFunc("/healthz", func(w http.ResponseWriter, r *http.Request) {
		m.reqs.Add(1)
		w.Header().Set("Content-Type", "text/plain")
		w.Header().Set("Content-Length", "2")
		w.WriteHeader(http.StatusOK)
		if r.Method != http.MethodHead {
			_, _ = w.Write([]byte("ok"))
		}
	})

	mux.HandleFunc("/stats", func(w http.ResponseWriter, r *http.Request) {
		m.reqs.Add(1)
		active := m.active.Load()
		if active < 0 {
			active = 0
		}
		payload := map[string]any{
			"uptime_ms":            uint64(time.Since(m.start).Milliseconds()),
			"active_conns":         uint64(active),
			"max_conns":            128,
			"inflight_handshakes":  2,
			"bio_queue_depth":      1,
			"handshakes_full":      m.hsFull.Load(),
			"handshakes_resumed":   m.hsRes.Load(),
			"handshakes_shed":      m.shed.Load(),
			"handshakes_timed_out": m.timedOut.Load(),
			"conns_evicted_lru":    m.evicted.Load(),
			"requests_total":       m.reqs.Load(),
			"bytes_tx_total":       m.reqs.Load() * 128,
			"heap_used_bytes":      48 * 1024,
			"heap_peak_bytes":      96 * 1024,
			"heap_limit_bytes":     256 * 1024,
			"cert_expires_unix":    time.Now().Add(90 * 24 * time.Hour).Unix(),
		}
		w.Header().Set("Content-Type", "application/json")
		_ = json.NewEncoder(w).Encode(payload)
	})

	tlsCfg := &tls.Config{
		MinVersion:       tls.VersionTLS13,
		MaxVersion:       tls.VersionTLS13,
		Certificates:     []tls.Certificate{cert},
		CurvePreferences: curves,
		NextProtos:       []string{"http/1.1"},
	}

	rawLn, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen: %v", err)
	}
	tlsLn := tls.NewListener(rawLn, tlsCfg)
	m.ln = tlsLn
	m.addr = rawLn.Addr().String()

	m.srv = &http.Server{
		Handler:           mux,
		ErrorLog:          log.New(io.Discard, "", 0),
		ReadHeaderTimeout: readHdrTimeout,
		IdleTimeout:       10 * time.Second,
		ConnState: func(c net.Conn, st http.ConnState) {
			switch st {
			case http.StateNew:
				m.active.Add(1)
			case http.StateActive:
				if tc, ok := c.(*tls.Conn); ok {
					cs := tc.ConnectionState()
					if cs.HandshakeComplete {
						if cs.DidResume {
							m.hsRes.Add(1)
						} else {
							m.hsFull.Add(1)
						}
					}
				}
			case http.StateClosed, http.StateHijacked:
				m.active.Add(-1)
			}
		},
	}

	go func() {
		_ = m.srv.Serve(tlsLn)
	}()

	t.Cleanup(func() {
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
		defer cancel()
		_ = m.srv.Shutdown(ctx)
	})
	return m
}

func TestBurstModeWithStatsPoll(t *testing.T) {
	srv := startMockBaoServer(t, []tls.CurveID{tls.X25519}, 2*time.Second)

	cfg := DefaultConfig()
	cfg.Mode = ModeBurst
	cfg.Target = "https://" + srv.addr
	cfg.Duration = 1500 * time.Millisecond
	cfg.Concurrency = 16
	cfg.Rate = 220
	cfg.StatsEnable = true
	cfg.StatsInterval = 250 * time.Millisecond
	cfg.Gates.MinRPS = 150
	cfg.Gates.MinHandshakesPS = 150
	cfg.Gates.MaxErrorRatePct = 0.0
	cfg.Gates.MaxP99HandshakeMs = 500
	cfg.Gates.MaxP99TTFBMs = 500
	cfg.Gates.MaxHeapBytes = 256 * 1024

	rep, err := Run(context.Background(), &cfg)
	if err != nil {
		t.Fatalf("Run burst failed: %v", err)
	}
	t.Log("\n" + rep.FormatText())

	if !rep.Passed {
		t.Fatalf("expected burst PASS, got FAIL: %+v", rep.Gates)
	}
	if rep.HandshakesFull < 200 {
		t.Fatalf("expected >= 200 full handshakes, got %d", rep.HandshakesFull)
	}
	if rep.HandshakesResumed != 0 {
		t.Fatalf("expected 0 resumed handshakes in burst mode, got %d", rep.HandshakesResumed)
	}
	if rep.StatsPoll == nil || rep.StatsPoll.SamplesOK < 2 {
		t.Fatalf("expected stats-poll samples >= 2, got %+v", rep.StatsPoll)
	}
	if rep.StatsPoll.PeakHeapBytes != 96*1024 {
		t.Fatalf("expected peak heap 98304, got %d", rep.StatsPoll.PeakHeapBytes)
	}
}

func TestMixedMode(t *testing.T) {
	srv := startMockBaoServer(t, []tls.CurveID{tls.X25519}, 2*time.Second)

	cfg := DefaultConfig()
	cfg.Mode = ModeMixed
	cfg.Target = "https://" + srv.addr
	cfg.Duration = 1500 * time.Millisecond
	cfg.Concurrency = 16
	cfg.Rate = 250
	cfg.Gates.MinRPS = 150
	cfg.Gates.MaxErrorRatePct = 0.0

	rep, err := Run(context.Background(), &cfg)
	if err != nil {
		t.Fatalf("Run mixed failed: %v", err)
	}
	t.Log("\n" + rep.FormatText())

	if !rep.Passed {
		t.Fatalf("expected mixed PASS, got FAIL: %+v", rep.Gates)
	}
	if rep.StatusCodes[200] == 0 || rep.StatusCodes[304] == 0 || rep.StatusCodes[404] == 0 {
		t.Fatalf("expected 200, 304, and 404 responses in mixed mode, got %+v", rep.StatusCodes)
	}
	if rep.HandshakesFull == 0 {
		t.Fatalf("expected full handshakes > 0 in mixed mode")
	}
	if rep.HandshakesResumed == 0 {
		t.Fatalf("expected resumed TLS 1.3 handshakes > 0 in mixed mode")
	}
	if rep.KeepAliveReused == 0 {
		t.Fatalf("expected keep-alive reused requests > 0 in mixed mode")
	}
	for _, cat := range []string{"new_visitor_br", "keepalive_reuse", "tls_resumed", "bot_head", "bot_304_etag", "stats_get", "invalid_404"} {
		if rep.Categories[cat] == 0 {
			t.Errorf("expected category %q count > 0, got 0 (categories=%+v)", cat, rep.Categories)
		}
	}
}

func TestPQCHMode_X25519Fallback(t *testing.T) {
	// Simulate bao-httpd: X25519-only TLS 1.3 server receiving a fragmented ~1.85 KB PQ ClientHello.
	srv := startMockBaoServer(t, []tls.CurveID{tls.X25519}, 2*time.Second)

	cfg := DefaultConfig()
	cfg.Mode = ModePQCH
	cfg.Target = "https://" + srv.addr
	cfg.SNI = "bao-test.local"
	cfg.PQSize = 1850
	cfg.PQSegments = 3
	cfg.PQSegDelay = 5 * time.Millisecond
	cfg.PQCount = 12
	cfg.Concurrency = 4
	cfg.Rate = 0
	cfg.Gates.MaxErrorRatePct = 0.0
	cfg.Gates.RequirePQNoHRR = true
	cfg.Gates.RequirePQGroup = "x25519"

	rep, err := Run(context.Background(), &cfg)
	if err != nil {
		t.Fatalf("Run pq-ch (x25519 fallback) failed: %v", err)
	}
	t.Log("\n" + rep.FormatText())

	if !rep.Passed {
		t.Fatalf("expected pq-ch x25519 fallback PASS, got FAIL: errors=%+v gates=%+v", rep.Errors, rep.Gates)
	}
	if rep.RequestsOK != 12 {
		t.Fatalf("expected 12 OK PQ handshakes, got %d", rep.RequestsOK)
	}
	if rep.PQ == nil || rep.PQ.ClientHelloBytes != 1850 {
		t.Fatalf("expected 1850-byte PQ ClientHello, got %+v", rep.PQ)
	}
	if rep.PQ.NegotiatedGroups["x25519"] != 12 {
		t.Fatalf("expected 12 x25519 negotiations, got %+v", rep.PQ.NegotiatedGroups)
	}
	if rep.PQ.HRRCount != 0 {
		t.Fatalf("expected 0 HRR, got %d", rep.PQ.HRRCount)
	}
}

func TestPQCHMode_X25519MLKEM768(t *testing.T) {
	// Test against a PQ-enabled TLS 1.3 server negotiating X25519MLKEM768 directly.
	srv := startMockBaoServer(t, []tls.CurveID{tls.X25519MLKEM768, tls.X25519}, 2*time.Second)

	cfg := DefaultConfig()
	cfg.Mode = ModePQCH
	cfg.Target = "https://" + srv.addr
	cfg.SNI = "bao-test.local"
	cfg.PQSize = 1850
	cfg.PQSegments = 4
	cfg.PQSegDelay = 3 * time.Millisecond
	cfg.PQCount = 8
	cfg.Concurrency = 4
	cfg.Rate = 0
	cfg.Gates.MaxErrorRatePct = 0.0
	cfg.Gates.RequirePQNoHRR = true
	cfg.Gates.RequirePQGroup = "x25519mlkem768"

	rep, err := Run(context.Background(), &cfg)
	if err != nil {
		t.Fatalf("Run pq-ch (mlkem768) failed: %v", err)
	}
	t.Log("\n" + rep.FormatText())

	if !rep.Passed {
		t.Fatalf("expected pq-ch mlkem768 PASS, got FAIL: errors=%+v gates=%+v", rep.Errors, rep.Gates)
	}
	if rep.PQ.NegotiatedGroups["x25519mlkem768"] != 8 {
		t.Fatalf("expected 8 x25519mlkem768 negotiations, got %+v", rep.PQ.NegotiatedGroups)
	}
}

func TestSlowlorisMode(t *testing.T) {
	// Server uses a short ReadHeaderTimeout (350ms) so slowloris sockets get evicted while normal visitors stay fast.
	srv := startMockBaoServer(t, []tls.CurveID{tls.X25519}, 350*time.Millisecond)

	cfg := DefaultConfig()
	cfg.Mode = ModeSlowloris
	cfg.Target = "https://" + srv.addr
	cfg.Duration = 1500 * time.Millisecond
	cfg.SlowConns = 80
	cfg.SlowVariant = SlowVariantMixed
	cfg.SlowDrip = 200 * time.Millisecond
	cfg.SlowWarmup = 250 * time.Millisecond
	cfg.SlowReopenDelay = 100 * time.Millisecond
	cfg.ProbeRate = 40
	cfg.ProbeWorkers = 8
	cfg.StatsEnable = true
	cfg.StatsInterval = 300 * time.Millisecond
	cfg.Gates.MaxErrorRatePct = 0.0
	cfg.Gates.MaxP99TTFBMs = 250

	rep, err := Run(context.Background(), &cfg)
	if err != nil {
		t.Fatalf("Run slowloris failed: %v", err)
	}
	t.Log("\n" + rep.FormatText())

	if !rep.Passed {
		t.Fatalf("expected slowloris PASS (normal visitors unblocked), got FAIL: %+v", rep.Gates)
	}
	if rep.Slowloris == nil || rep.Slowloris.TotalOpened < 60 {
		t.Fatalf("expected >= 60 slowloris sockets opened, got %+v", rep.Slowloris)
	}
	if rep.Slowloris.TotalEvicted == 0 {
		t.Fatalf("expected server to evict slowloris sockets, got evicted=0 (%+v)", rep.Slowloris)
	}
	if rep.RequestsOK < 30 {
		t.Fatalf("expected >= 30 normal visitor OK probes during slowloris, got %d", rep.RequestsOK)
	}
}

func TestStatsPollStandaloneAndJSON(t *testing.T) {
	srv := startMockBaoServer(t, []tls.CurveID{tls.X25519}, 2*time.Second)
	srv.evicted.Store(17)
	srv.shed.Store(4)

	cfg := DefaultConfig()
	cfg.Mode = ModeStatsPoll
	cfg.Target = "https://" + srv.addr
	cfg.Duration = 700 * time.Millisecond
	cfg.StatsInterval = 150 * time.Millisecond
	cfg.Gates.MaxHeapBytes = 128 * 1024

	rep, err := Run(context.Background(), &cfg)
	if err != nil {
		t.Fatalf("Run stats-poll failed: %v", err)
	}
	t.Log("\n" + rep.FormatText())

	if !rep.Passed {
		t.Fatalf("expected stats-poll PASS, got FAIL: %+v", rep.Gates)
	}
	if rep.StatsPoll == nil || rep.StatsPoll.SamplesOK < 3 {
		t.Fatalf("expected >= 3 stats samples, got %+v", rep.StatsPoll)
	}
	if rep.StatsPoll.TotalConnsEvictedLRU != 17 || rep.StatsPoll.TotalHandshakesShed != 4 {
		t.Fatalf("unexpected stats counters: %+v", rep.StatsPoll)
	}

	// Verify clean JSON round-trip.
	js, err := rep.JSONString()
	if err != nil {
		t.Fatalf("JSONString failed: %v", err)
	}
	var decoded Report
	if err := json.Unmarshal([]byte(js), &decoded); err != nil {
		t.Fatalf("JSON unmarshal failed: %v", err)
	}
	if decoded.Mode != ModeStatsPoll || !decoded.Passed {
		t.Fatalf("decoded JSON mismatch: %+v", decoded)
	}
}

func TestGateFailureVerdict(t *testing.T) {
	srv := startMockBaoServer(t, []tls.CurveID{tls.X25519}, 2*time.Second)

	cfg := DefaultConfig()
	cfg.Mode = ModeBurst
	cfg.Target = "https://" + srv.addr
	cfg.Duration = 400 * time.Millisecond
	cfg.Concurrency = 4
	cfg.Rate = 40
	cfg.StatsEnable = true
	cfg.StatsInterval = 150 * time.Millisecond
	cfg.Gates.MinRPS = 999999 // impossible gate
	cfg.Gates.MaxHeapBytes = 1024

	rep, err := Run(context.Background(), &cfg)
	if err != nil {
		t.Fatalf("Run failed: %v", err)
	}
	if rep.Passed {
		t.Fatalf("expected report.Passed == false for violated gates")
	}
	failedGates := map[string]bool{}
	for _, g := range rep.Gates {
		if !g.Passed {
			failedGates[g.Name] = true
		}
	}
	if !failedGates["min_rps"] || !failedGates["max_server_heap_bytes"] {
		t.Fatalf("expected min_rps and max_server_heap_bytes gates to fail, got %+v", rep.Gates)
	}
}

func TestKeepAliveModeAndFlags(t *testing.T) {
	parsed, err := parseFlags([]string{"-mode", "keepalive", "-path", "/healthz", "-c", "8", "-duration", "2s"})
	if err != nil {
		t.Fatalf("parseFlags keepalive failed: %v", err)
	}
	if parsed.Mode != ModeKeepAlive || parsed.Path != "/healthz" || parsed.Concurrency != 8 || parsed.Rate != 0 {
		t.Fatalf("unexpected parsed keepalive config: %+v", parsed)
	}

	srv := startMockBaoServer(t, []tls.CurveID{tls.X25519}, 2*time.Second)

	cfg := DefaultConfig()
	cfg.Mode = ModeKeepAlive
	cfg.Target = "https://" + srv.addr
	cfg.Path = "/healthz"
	cfg.Duration = 600 * time.Millisecond
	cfg.Concurrency = 8
	cfg.Rate = 0
	cfg.Gates.MinRPS = 500
	cfg.Gates.MaxErrorRatePct = 0.0

	rep, err := Run(context.Background(), &cfg)
	if err != nil {
		t.Fatalf("Run keepalive failed: %v", err)
	}
	txt := rep.FormatText()
	t.Log("\n" + txt)

	if !rep.Passed {
		t.Fatalf("expected keepalive PASS, got FAIL: %+v", rep.Gates)
	}
	if rep.HandshakesFull != uint64(cfg.Concurrency) {
		t.Fatalf("expected exactly %d initial TLS 1.3 handshakes, got %d", cfg.Concurrency, rep.HandshakesFull)
	}
	if rep.KeepAliveReused != rep.RequestsOK-rep.HandshakesFull || rep.RequestsOK < 300 {
		t.Fatalf("expected keep-alive reuse == ok - handshakes (%d), got ok=%d hs=%d reused=%d",
			rep.RequestsOK-rep.HandshakesFull, rep.RequestsOK, rep.HandshakesFull, rep.KeepAliveReused)
	}
	if rep.TotalLatency.Count == 0 || !strings.Contains(txt, "Request ms:") {
		t.Fatalf("expected per-request latency summary in report")
	}
}

func TestPQCHParseServerHelloMalformed(t *testing.T) {
	// Regression for MED panic bug: len(hsMsg) >= 39, but 3-byte bodyLen < 2+32+1 (35).
	badShortBodyLen := make([]byte, 64)
	badShortBodyLen[0] = tlsHSServerHello
	badShortBodyLen[1] = 0
	badShortBodyLen[2] = 0
	badShortBodyLen[3] = 10 // < 35; previously panicked on b[2:34]
	if _, err := parseServerHello(badShortBodyLen); err == nil {
		t.Fatalf("expected error for ServerHello with bodyLen=10, got nil")
	}

	// bodyLen == 0 with long buffer
	badZeroBodyLen := make([]byte, 64)
	badZeroBodyLen[0] = tlsHSServerHello
	if _, err := parseServerHello(badZeroBodyLen); err == nil {
		t.Fatalf("expected error for ServerHello with bodyLen=0, got nil")
	}

	// Truncated buffer (< 39 bytes)
	if _, err := parseServerHello([]byte{tlsHSServerHello, 0, 0, 40, 3, 3}); err == nil {
		t.Fatalf("expected error for short ServerHello")
	}

	// Wrong handshake type
	wrongType := make([]byte, 64)
	wrongType[0] = tlsHSClientHello
	if _, err := parseServerHello(wrongType); err == nil {
		t.Fatalf("expected error for non-ServerHello type")
	}

	// Valid HRR with 2-byte key_share (secp256r1) + cookie extension
	var body []byte
	body = append(body, 0x03, 0x03) // legacy_version
	body = append(body, hrrMagicRandom[:]...)
	body = append(body, 0x00)       // empty session_id
	body = append(body, 0x13, 0x01) // AES_128_GCM_SHA256
	body = append(body, 0x00)       // compression
	var exts []byte
	// supported_versions (0x002b): 0x0304
	exts = append(exts, 0x00, 0x2b, 0x00, 0x02, 0x03, 0x04)
	// key_share HRR (0x0033): 2-byte group secp256r1 (0x0017)
	exts = append(exts, 0x00, 0x33, 0x00, 0x02, 0x00, 0x17)
	// cookie (0x002c): "abc"
	exts = append(exts, 0x00, 0x2c, 0x00, 0x05, 0x00, 0x03, 'a', 'b', 'c')
	body = binary.BigEndian.AppendUint16(body, uint16(len(exts)))
	body = append(body, exts...)
	hrr := make([]byte, 4+len(body))
	hrr[0] = tlsHSServerHello
	hrr[1] = byte(len(body) >> 16)
	hrr[2] = byte(len(body) >> 8)
	hrr[3] = byte(len(body))
	copy(hrr[4:], body)

	sh, err := parseServerHello(hrr)
	if err != nil {
		t.Fatalf("parseServerHello(valid HRR) failed: %v", err)
	}
	if !sh.IsHRR || sh.Group != tlsGroupSecp256r1 || sh.Version != 0x0304 || string(sh.Cookie) != "abc" {
		t.Fatalf("unexpected parsed HRR: %+v", sh)
	}
}

func makeCertVerifyMsg(scheme uint16, sig []byte) []byte {
	bodyLen := 4 + len(sig)
	msg := make([]byte, 4+bodyLen)
	msg[0] = tlsHSCertificateVerify
	msg[1] = byte(bodyLen >> 16)
	msg[2] = byte(bodyLen >> 8)
	msg[3] = byte(bodyLen)
	binary.BigEndian.PutUint16(msg[4:6], scheme)
	binary.BigEndian.PutUint16(msg[6:8], uint16(len(sig)))
	copy(msg[8:], sig)
	return msg
}

func TestPQCHCertificateVerify(t *testing.T) {
	transcriptHash := sha256.Sum256([]byte("test-tls13-handshake-transcript"))
	signed := buildCertVerifySignedMessage(transcriptHash[:])

	// Verify exact RFC 8446 §4.4.3 framing: 64×0x20 || "TLS 1.3, server CertificateVerify\x00" || hash
	expectedPrefix := strings.Repeat(" ", 64) + "TLS 1.3, server CertificateVerify\x00"
	if string(signed[:len(expectedPrefix)]) != expectedPrefix {
		t.Fatalf("unexpected CertificateVerify context prefix")
	}

	makeLeaf := func(pub crypto.PublicKey, signer crypto.Signer) *x509.Certificate {
		tmpl := &x509.Certificate{
			SerialNumber: big.NewInt(42),
			Subject:      pkix.Name{CommonName: "cv-test.local"},
			NotBefore:    time.Now().Add(-time.Hour),
			NotAfter:     time.Now().Add(time.Hour),
		}
		der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, pub, signer)
		if err != nil {
			t.Fatalf("CreateCertificate: %v", err)
		}
		cert, err := x509.ParseCertificate(der)
		if err != nil {
			t.Fatalf("ParseCertificate: %v", err)
		}
		return cert
	}

	// 1. ECDSA P-256
	p256Key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatalf("p256 keygen: %v", err)
	}
	p256Cert := makeLeaf(&p256Key.PublicKey, p256Key)
	h256 := sha256.Sum256(signed)
	sig256, err := ecdsa.SignASN1(rand.Reader, p256Key, h256[:])
	if err != nil {
		t.Fatalf("p256 sign: %v", err)
	}
	if err := verifyCertificateVerify(makeCertVerifyMsg(sigECDSAP256SHA256, sig256), p256Cert, transcriptHash[:]); err != nil {
		t.Fatalf("expected valid P-256 CertificateVerify, got %v", err)
	}
	// Tampered signature must fail
	badSig256 := append([]byte(nil), sig256...)
	badSig256[len(badSig256)-1] ^= 0xff
	if err := verifyCertificateVerify(makeCertVerifyMsg(sigECDSAP256SHA256, badSig256), p256Cert, transcriptHash[:]); err == nil {
		t.Fatalf("expected tampered P-256 CertificateVerify to fail")
	}
	// Wrong transcript hash must fail
	wrongHash := sha256.Sum256([]byte("different-transcript"))
	if err := verifyCertificateVerify(makeCertVerifyMsg(sigECDSAP256SHA256, sig256), p256Cert, wrongHash[:]); err == nil {
		t.Fatalf("expected mismatched transcript hash to fail CertificateVerify")
	}

	// 2. ECDSA P-384
	p384Key, err := ecdsa.GenerateKey(elliptic.P384(), rand.Reader)
	if err != nil {
		t.Fatalf("p384 keygen: %v", err)
	}
	p384Cert := makeLeaf(&p384Key.PublicKey, p384Key)
	h384 := sha512.Sum384(signed)
	sig384, err := ecdsa.SignASN1(rand.Reader, p384Key, h384[:])
	if err != nil {
		t.Fatalf("p384 sign: %v", err)
	}
	if err := verifyCertificateVerify(makeCertVerifyMsg(sigECDSAP384SHA384, sig384), p384Cert, transcriptHash[:]); err != nil {
		t.Fatalf("expected valid P-384 CertificateVerify, got %v", err)
	}
	// Curve/scheme mismatch (P-256 scheme with P-384 cert) must fail
	if err := verifyCertificateVerify(makeCertVerifyMsg(sigECDSAP256SHA256, sig384), p384Cert, transcriptHash[:]); err == nil {
		t.Fatalf("expected scheme/curve mismatch to fail")
	}

	// 3. RSA-PSS SHA-256 & SHA-384
	rsaKey, err := rsa.GenerateKey(rand.Reader, 2048)
	if err != nil {
		t.Fatalf("rsa keygen: %v", err)
	}
	rsaCert := makeLeaf(&rsaKey.PublicKey, rsaKey)
	rsaSig256, err := rsa.SignPSS(rand.Reader, rsaKey, crypto.SHA256, h256[:], &rsa.PSSOptions{
		SaltLength: rsa.PSSSaltLengthEqualsHash,
		Hash:       crypto.SHA256,
	})
	if err != nil {
		t.Fatalf("rsa-pss sign256: %v", err)
	}
	if err := verifyCertificateVerify(makeCertVerifyMsg(sigRSAPSSRSASHA256, rsaSig256), rsaCert, transcriptHash[:]); err != nil {
		t.Fatalf("expected valid RSA-PSS-SHA256 CertificateVerify, got %v", err)
	}
	badRSASig := append([]byte(nil), rsaSig256...)
	badRSASig[0] ^= 0x01
	if err := verifyCertificateVerify(makeCertVerifyMsg(sigRSAPSSRSASHA256, badRSASig), rsaCert, transcriptHash[:]); err == nil {
		t.Fatalf("expected tampered RSA-PSS signature to fail")
	}
	// Disallowed PKCS#1 v1.5 scheme in TLS 1.3 CertificateVerify must fail
	if err := verifyCertificateVerify(makeCertVerifyMsg(0x0401, rsaSig256), rsaCert, transcriptHash[:]); err == nil {
		t.Fatalf("expected rsa_pkcs1_sha256 to be rejected in TLS 1.3 CertificateVerify")
	}

	// 4. Ed25519
	edPub, edPriv, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatalf("ed25519 keygen: %v", err)
	}
	edCert := makeLeaf(edPub, edPriv)
	edSig := ed25519.Sign(edPriv, signed)
	if err := verifyCertificateVerify(makeCertVerifyMsg(sigEd25519, edSig), edCert, transcriptHash[:]); err != nil {
		t.Fatalf("expected valid Ed25519 CertificateVerify, got %v", err)
	}
	badEdSig := append([]byte(nil), edSig...)
	badEdSig[10] ^= 0x80
	if err := verifyCertificateVerify(makeCertVerifyMsg(sigEd25519, badEdSig), edCert, transcriptHash[:]); err == nil {
		t.Fatalf("expected tampered Ed25519 signature to fail")
	}
}

func makeCASignedCert(t *testing.T, dnsNames []string) (tls.Certificate, *x509.CertPool) {
	t.Helper()
	caPriv, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatalf("ca keygen: %v", err)
	}
	caTmpl := &x509.Certificate{
		SerialNumber:          big.NewInt(1),
		Subject:               pkix.Name{CommonName: "Bao Test Root CA"},
		NotBefore:             time.Now().Add(-time.Hour),
		NotAfter:              time.Now().Add(24 * time.Hour),
		KeyUsage:              x509.KeyUsageCertSign | x509.KeyUsageCRLSign,
		BasicConstraintsValid: true,
		IsCA:                  true,
	}
	caDER, err := x509.CreateCertificate(rand.Reader, caTmpl, caTmpl, &caPriv.PublicKey, caPriv)
	if err != nil {
		t.Fatalf("ca create: %v", err)
	}
	caCert, err := x509.ParseCertificate(caDER)
	if err != nil {
		t.Fatalf("ca parse: %v", err)
	}
	pool := x509.NewCertPool()
	pool.AddCert(caCert)

	leafPriv, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatalf("leaf keygen: %v", err)
	}
	leafTmpl := &x509.Certificate{
		SerialNumber: big.NewInt(2),
		Subject:      pkix.Name{CommonName: dnsNames[0]},
		NotBefore:    time.Now().Add(-time.Hour),
		NotAfter:     time.Now().Add(24 * time.Hour),
		KeyUsage:     x509.KeyUsageDigitalSignature,
		ExtKeyUsage:  []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
		DNSNames:     dnsNames,
		IPAddresses:  []net.IP{net.ParseIP("127.0.0.1")},
	}
	leafDER, err := x509.CreateCertificate(rand.Reader, leafTmpl, caCert, &leafPriv.PublicKey, caPriv)
	if err != nil {
		t.Fatalf("leaf create: %v", err)
	}
	return tls.Certificate{
		Certificate: [][]byte{leafDER, caDER},
		PrivateKey:  leafPriv,
	}, pool
}

func TestPQCHCertificateChainVerification(t *testing.T) {
	leafCert, rootPool := makeCASignedCert(t, []string{"bao-verified.local"})
	rawLn, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen: %v", err)
	}
	tlsLn := tls.NewListener(rawLn, &tls.Config{
		MinVersion:       tls.VersionTLS13,
		MaxVersion:       tls.VersionTLS13,
		Certificates:     []tls.Certificate{leafCert},
		CurvePreferences: []tls.CurveID{tls.X25519},
		NextProtos:       []string{"http/1.1"},
	})
	srv := &http.Server{
		Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Content-Length", "2")
			w.WriteHeader(http.StatusOK)
			_, _ = w.Write([]byte("ok"))
		}),
		ErrorLog: log.New(io.Discard, "", 0),
	}
	go func() { _ = srv.Serve(tlsLn) }()
	t.Cleanup(func() { _ = srv.Close() })

	// 1. Trusted root + matching SNI + Insecure=false => PASS
	cfgOK := DefaultConfig()
	cfgOK.Mode = ModePQCH
	cfgOK.Target = "https://" + rawLn.Addr().String()
	cfgOK.SNI = "bao-verified.local"
	cfgOK.Insecure = false
	cfgOK.RootCAs = rootPool
	if err := cfgOK.Normalize(); err != nil {
		t.Fatalf("Normalize: %v", err)
	}
	res, err := doPQFragmentedHandshake(context.Background(), &cfgOK)
	if err != nil || res.StatusCode != 200 {
		t.Fatalf("expected verified PQ handshake to succeed, got res=%+v err=%v", res, err)
	}

	// 2. Untrusted root (empty pool) + Insecure=false => FAIL
	cfgUntrusted := cfgOK
	cfgUntrusted.RootCAs = x509.NewCertPool()
	if _, err := doPQFragmentedHandshake(context.Background(), &cfgUntrusted); err == nil {
		t.Fatalf("expected untrusted CA to fail when Insecure=false")
	}

	// 3. Trusted root + wrong SNI + Insecure=false => FAIL
	cfgWrongHost := cfgOK
	cfgWrongHost.SNI = "wrong-host.local"
	if _, err := doPQFragmentedHandshake(context.Background(), &cfgWrongHost); err == nil {
		t.Fatalf("expected hostname mismatch to fail when Insecure=false")
	}

	// 4. Untrusted root + Insecure=true => PASS (skips CA/hostname, still verifies CertificateVerify)
	cfgInsecure := cfgUntrusted
	cfgInsecure.Insecure = true
	if res, err := doPQFragmentedHandshake(context.Background(), &cfgInsecure); err != nil || res.StatusCode != 200 {
		t.Fatalf("expected Insecure=true with valid CertificateVerify to succeed, got res=%+v err=%v", res, err)
	}
}

func TestPQCHHRRRetryAndRejection(t *testing.T) {
	// Server only supports P-256; CH1 offers X25519MLKEM768 + X25519 -> forces real TLS 1.3 HRR!
	srv := startMockBaoServer(t, []tls.CurveID{tls.CurveP256}, 2*time.Second)

	// 1. -pq-no-hrr=true MUST reject HRR cleanly
	cfgReject := DefaultConfig()
	cfgReject.Mode = ModePQCH
	cfgReject.Target = "https://" + srv.addr
	cfgReject.SNI = "bao-test.local"
	cfgReject.PQCount = 3
	cfgReject.Concurrency = 1
	cfgReject.Rate = 0
	cfgReject.Gates.RequirePQNoHRR = true
	repReject, err := Run(context.Background(), &cfgReject)
	if err != nil {
		t.Fatalf("Run pq-ch HRR reject failed: %v", err)
	}
	if repReject.Passed || repReject.PQ.HRRCount != 3 || repReject.Errors["tls_hrr"] != 3 {
		t.Fatalf("expected HRR rejection with 3 tls_hrr errors, got passed=%v pq=%+v errs=%+v",
			repReject.Passed, repReject.PQ, repReject.Errors)
	}

	// 2. -pq-no-hrr=false MUST execute HRR retry (CH2 with secp256r1) and complete full TLS 1.3 + HTTP 200!
	cfgRetry := DefaultConfig()
	cfgRetry.Mode = ModePQCH
	cfgRetry.Target = "https://" + srv.addr
	cfgRetry.SNI = "bao-test.local"
	cfgRetry.PQCount = 4
	cfgRetry.Concurrency = 2
	cfgRetry.Rate = 0
	cfgRetry.Gates.RequirePQNoHRR = false
	cfgRetry.Gates.MaxErrorRatePct = 0.0
	repRetry, err := Run(context.Background(), &cfgRetry)
	if err != nil {
		t.Fatalf("Run pq-ch HRR retry failed: %v", err)
	}
	t.Log("\n" + repRetry.FormatText())
	if !repRetry.Passed {
		t.Fatalf("expected pq-ch HRR retry PASS, got FAIL: errors=%+v gates=%+v", repRetry.Errors, repRetry.Gates)
	}
	if repRetry.RequestsOK != 4 || repRetry.PQ.HRRCount != 4 || repRetry.PQ.NegotiatedGroups["secp256r1"] != 4 {
		t.Fatalf("expected 4 HRR-retried secp256r1 requests, got ok=%d pq=%+v", repRetry.RequestsOK, repRetry.PQ)
	}
}

func TestPQCHConfigValidationAndGates(t *testing.T) {
	// PQSize cap at 16384
	cfg := DefaultConfig()
	cfg.PQSize = 99999
	if err := cfg.Normalize(); err != nil {
		t.Fatalf("Normalize unexpected error: %v", err)
	}
	if cfg.PQSize != 16384 {
		t.Fatalf("expected PQSize capped at 16384, got %d", cfg.PQSize)
	}

	// Valid RequirePQGroup values
	for _, valid := range []string{"", "any", "x25519", "x25519mlkem768", "X25519"} {
		c := DefaultConfig()
		c.Gates.RequirePQGroup = valid
		if err := c.Normalize(); err != nil {
			t.Fatalf("expected RequirePQGroup=%q to be valid, got %v", valid, err)
		}
	}
	// Invalid RequirePQGroup values
	for _, invalid := range []string{"secp256r1", "kyber", "invalid"} {
		c := DefaultConfig()
		c.Gates.RequirePQGroup = invalid
		if err := c.Normalize(); err == nil {
			t.Fatalf("expected RequirePQGroup=%q to fail Normalize", invalid)
		}
	}

	// Dedicated pq_expect_group gate in EvaluateGates
	cfgGate := DefaultConfig()
	cfgGate.Mode = ModePQCH
	cfgGate.Gates.RequirePQGroup = "x25519mlkem768"
	wm := NewWorkerMetrics()
	wm.RequestsTotal = 5
	wm.RequestsOK = 5
	wm.PQGroups["x25519"] = 5
	rep := BuildReport(&cfgGate, time.Now(), time.Second, wm, nil, nil)
	foundFail := false
	for _, g := range rep.Gates {
		if g.Name == "pq_expect_group" && !g.Passed {
			foundFail = true
		}
	}
	if !foundFail || rep.Passed {
		t.Fatalf("expected pq_expect_group gate to fail on group mismatch, gates=%+v", rep.Gates)
	}
}

func TestReservoirSamplingAndWeightedMerge(t *testing.T) {
	rngA := mathrand.New(mathrand.NewPCG(101, 202))
	rngB := mathrand.New(mathrand.NewPCG(303, 404))
	rngM := mathrand.New(mathrand.NewPCG(505, 606))

	const capLimit = 2000
	var sA, sB []int64
	var seenA, seenB uint64
	// Worker A saw 80,000 samples (value 1000); Worker B saw 20,000 samples (value 2000).
	for i := 0; i < 80_000; i++ {
		appendSampleCap(&sA, &seenA, rngA, 1000, capLimit)
	}
	for i := 0; i < 20_000; i++ {
		appendSampleCap(&sB, &seenB, rngB, 2000, capLimit)
	}
	if len(sA) != capLimit || len(sB) != capLimit {
		t.Fatalf("expected reservoirs filled to %d, got %d and %d", capLimit, len(sA), len(sB))
	}

	mergeReservoirCap(&sA, &seenA, sB, seenB, rngM, capLimit)
	if len(sA) != capLimit || seenA != 100_000 {
		t.Fatalf("unexpected merged reservoir len=%d seen=%d", len(sA), seenA)
	}
	var countA, countB int
	for _, v := range sA {
		if v == 1000 {
			countA++
		} else if v == 2000 {
			countB++
		}
	}
	// Expected ~80% from A (~1600) and ~20% from B (~400).
	fracA := float64(countA) / float64(capLimit)
	if fracA < 0.74 || fracA > 0.86 {
		t.Fatalf("weighted reservoir merge biased: fracA=%.3f (countA=%d, countB=%d, expected ~0.80)", fracA, countA, countB)
	}
}

func TestIsContextDoneDoesNotSwallowServerErrors(t *testing.T) {
	expiredCtx, cancel := context.WithDeadline(context.Background(), time.Now().Add(-time.Millisecond))
	defer cancel()

	// Real server errors MUST NOT be treated as clean shutdown even when runCtx is expired!
	for _, err := range []error{
		syscall.ECONNRESET,
		io.EOF,
		io.ErrUnexpectedEOF,
		os.ErrDeadlineExceeded, // per-request timeout not mapped to context.DeadlineExceeded
		fmt.Errorf("remote error: tls: bad record MAC"),
	} {
		if isContextDone(expiredCtx, err) {
			t.Fatalf("isContextDone wrongly swallowed error %v", err)
		}
	}
	// Matching context.DeadlineExceeded on expired runCtx IS clean shutdown
	if !isContextDone(expiredCtx, context.DeadlineExceeded) {
		t.Fatalf("expected context.DeadlineExceeded on expired runCtx to be clean shutdown")
	}
	// Mismatched context.Canceled on deadline-expired ctx is NOT clean shutdown
	if isContextDone(expiredCtx, context.Canceled) {
		t.Fatalf("expected context.Canceled on deadline-expired ctx to return false")
	}
	canceledCtx, cancel2 := context.WithCancel(context.Background())
	cancel2()
	if !isContextDone(canceledCtx, context.Canceled) {
		t.Fatalf("expected context.Canceled on canceled ctx to be clean shutdown")
	}
}

func TestKeepAliveClientOnlyRedialsCleanEOFBeforeResponse(t *testing.T) {
	cert := makeSelfSignedP256Cert(t)
	rawLn, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen: %v", err)
	}
	defer rawLn.Close()

	// Mode selector: 0=clean close_notify before 2nd req, 1=mid-response truncation on 2nd req, 2=TCP RST on 2nd req
	var testMode atomic.Int32
	var connCount atomic.Int32

	go func() {
		for {
			rc, err := rawLn.Accept()
			if err != nil {
				return
			}
			cNum := connCount.Add(1)
			go func(raw net.Conn, id int32) {
				defer raw.Close()
				tc := tls.Server(raw, &tls.Config{
					MinVersion:   tls.VersionTLS13,
					MaxVersion:   tls.VersionTLS13,
					Certificates: []tls.Certificate{cert},
					NextProtos:   []string{"http/1.1"},
				})
				if err := tc.Handshake(); err != nil {
					return
				}
				br := bufio.NewReader(tc)
				// Serve request 1 cleanly with keep-alive.
				if _, err := http.ReadRequest(br); err != nil {
					return
				}
				_, _ = io.WriteString(tc, "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: keep-alive\r\n\r\nok")
				if id != 1 {
					return
				}
				// Behavior before/during request 2 on connection #1:
				mode := testMode.Load()
				switch mode {
				case 0:
					// Clean TLS close_notify (EOF before any response bytes for req 2)
					_ = tc.CloseWrite()
				case 1:
					// Read req 2, send partial response (bytes received!), then truncate
					if _, err := http.ReadRequest(br); err != nil {
						return
					}
					_, _ = io.WriteString(tc, "HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\npart")
					_ = tc.Close()
				case 2:
					// Read req 2, then send TCP RST (SetLinger(0))
					if _, err := http.ReadRequest(br); err != nil {
						return
					}
					if tcpC, ok := raw.(*net.TCPConn); ok {
						_ = tcpC.SetLinger(0)
					}
					_ = raw.Close()
				}
			}(rc, cNum)
		}
	}()

	makeClient := func() *KeepAliveClient {
		cfg := DefaultConfig()
		cfg.Target = "https://" + rawLn.Addr().String()
		cfg.Timeout = 2 * time.Second
		_ = cfg.Normalize()
		return NewKeepAliveClient(&cfg, NewFreshTLSConfig(&cfg))
	}

	// Case 0: clean EOF before response bytes -> redials transparently and returns 200 OK
	testMode.Store(0)
	connCount.Store(0)
	kc := makeClient()
	defer kc.Close()
	if res, err := kc.Do(context.Background(), RequestSpec{Method: "GET", Path: "/"}); err != nil || res.StatusCode != 200 {
		t.Fatalf("case 0 req 1 failed: %+v %v", res, err)
	}
	time.Sleep(30 * time.Millisecond) // let server send close_notify
	if res, err := kc.Do(context.Background(), RequestSpec{Method: "GET", Path: "/"}); err != nil || res.StatusCode != 200 || !res.DidHandshake {
		t.Fatalf("case 0 req 2 expected transparent redial on clean EOF, got res=%+v err=%v", res, err)
	}
	kc.Close()

	// Case 1: mid-response truncation -> MUST return error (never swallowed!)
	testMode.Store(1)
	connCount.Store(0)
	kc1 := makeClient()
	defer kc1.Close()
	if _, err := kc1.Do(context.Background(), RequestSpec{Method: "GET", Path: "/"}); err != nil {
		t.Fatalf("case 1 req 1 failed: %v", err)
	}
	if _, err := kc1.Do(context.Background(), RequestSpec{Method: "GET", Path: "/"}); err == nil {
		t.Fatalf("case 1 req 2: expected mid-response truncation error, but KeepAliveClient swallowed it!")
	}
	kc1.Close()

	// Case 2: TCP RST -> MUST return error (never swallowed!)
	testMode.Store(2)
	connCount.Store(0)
	kc2 := makeClient()
	defer kc2.Close()
	if _, err := kc2.Do(context.Background(), RequestSpec{Method: "GET", Path: "/"}); err != nil {
		t.Fatalf("case 2 req 1 failed: %v", err)
	}
	if _, err := kc2.Do(context.Background(), RequestSpec{Method: "GET", Path: "/"}); err == nil {
		t.Fatalf("case 2 req 2: expected TCP RST error, but KeepAliveClient swallowed it!")
	}
	kc2.Close()
}

func TestMixedModeWarmupWarning(t *testing.T) {
	// Server returns 200 on /healthz WITHOUT an ETag header -> warmup probe must record warning.
	srv := startMockBaoServer(t, []tls.CurveID{tls.X25519}, 2*time.Second)

	cfg := DefaultConfig()
	cfg.Mode = ModeMixed
	cfg.Target = "https://" + srv.addr
	cfg.Path = "/healthz"
	cfg.Duration = 300 * time.Millisecond
	cfg.Concurrency = 4
	cfg.Rate = 40
	cfg.Gates.MaxErrorRatePct = 0.0

	rep, err := Run(context.Background(), &cfg)
	if err != nil {
		t.Fatalf("Run mixed failed: %v", err)
	}
	if rep.WarmupWarning == "" || !strings.Contains(rep.FormatText(), "Warmup Warn:") {
		t.Fatalf("expected WarmupWarning in report when ETag missing, got %q", rep.WarmupWarning)
	}
}

func TestStatsPollerHostSNIAndCounterResetDetection(t *testing.T) {
	cfg := DefaultConfig()
	cfg.Target = "https://target.example:443"
	cfg.HostHeader = "target.example"
	cfg.SNI = "target.example"
	cfg.StatsURL = "https://metrics.internal:9443/stats"
	if err := cfg.Normalize(); err != nil {
		t.Fatalf("Normalize: %v", err)
	}
	p := NewStatsPoller(&cfg)
	if p.hostHdr != "metrics.internal:9443" {
		t.Fatalf("expected stats poller hostHdr derived from StatsURL, got %q", p.hostHdr)
	}
	tr := p.client.Transport.(*http.Transport)
	if tr.TLSClientConfig.ServerName != "metrics.internal" {
		t.Fatalf("expected stats poller SNI derived from StatsURL, got %q", tr.TLSClientConfig.ServerName)
	}

	// Simulate device reboot mid-run (monotonic counters drop)
	p.samples = []ServerStatsSnapshot{
		{UptimeMs: 50_000, HandshakesFull: 100, RequestsTotal: 500, HeapPeakBytes: 64 * 1024},
		{UptimeMs: 51_000, HandshakesFull: 120, RequestsTotal: 560, HeapPeakBytes: 64 * 1024},
		{UptimeMs: 1_200, HandshakesFull: 5, RequestsTotal: 15, HeapPeakBytes: 32 * 1024},
	}
	sum := p.Summary()
	if !sum.CounterResetDetected {
		t.Fatalf("expected CounterResetDetected=true on reboot counter drop, got false")
	}
	joined := strings.Join(sum.ResetCounters, ",")
	for _, want := range []string{"uptime_ms", "handshakes_full", "requests_total"} {
		if !strings.Contains(joined, want) {
			t.Fatalf("expected %q in ResetCounters, got %v", want, sum.ResetCounters)
		}
	}
	if sum.DeltaHandshakesFull != 25 || sum.DeltaRequestsTotal != 75 {
		t.Fatalf("unexpected step-wise deltas across reboot: hs=%d req=%d", sum.DeltaHandshakesFull, sum.DeltaRequestsTotal)
	}
}
