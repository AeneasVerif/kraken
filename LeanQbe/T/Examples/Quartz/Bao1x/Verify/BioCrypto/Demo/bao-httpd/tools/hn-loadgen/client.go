package main

import (
	"bufio"
	"context"
	"crypto/tls"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"strings"
	"sync"
	"time"
)

var discardBufPool = sync.Pool{
	New: func() any {
		b := make([]byte, 16*1024)
		return &b
	},
}

func NewFreshTLSConfig(cfg *Config) *tls.Config {
	return &tls.Config{
		MinVersion:             tls.VersionTLS13,
		MaxVersion:             tls.VersionTLS13,
		CurvePreferences:       []tls.CurveID{tls.X25519},
		ClientSessionCache:     nil,
		SessionTicketsDisabled: true,
		NextProtos:             []string{"http/1.1"},
		ServerName:             cfg.SNI,
		InsecureSkipVerify:     cfg.Insecure,
		RootCAs:                cfg.RootCAs,
	}
}

func NewResumableTLSConfig(cfg *Config, cache tls.ClientSessionCache) *tls.Config {
	return &tls.Config{
		MinVersion:             tls.VersionTLS13,
		MaxVersion:             tls.VersionTLS13,
		CurvePreferences:       []tls.CurveID{tls.X25519},
		ClientSessionCache:     cache,
		SessionTicketsDisabled: false,
		NextProtos:             []string{"http/1.1"},
		ServerName:             cfg.SNI,
		InsecureSkipVerify:     cfg.Insecure,
		RootCAs:                cfg.RootCAs,
	}
}

type RequestSpec struct {
	Method      string // "GET" or "HEAD"
	Path        string
	AcceptEnc   string // e.g. "br" or "br, gzip"
	IfNoneMatch string
	KeepAlive   bool
}

type RequestResult struct {
	StatusCode      int
	BytesRead       uint64
	ETag            string
	ContentEncoding string
	DidHandshake    bool
	DidResume       bool
	KeepAliveReused bool
	HandshakeDur    time.Duration
	TTFB            time.Duration
	TotalDur        time.Duration
}

func dialTLS13(ctx context.Context, addr string, timeout time.Duration, tlsCfg *tls.Config) (*tls.Conn, time.Duration, bool, error) {
	dialer := &net.Dialer{
		Timeout:   timeout,
		KeepAlive: 30 * time.Second,
	}
	rawConn, err := dialer.DialContext(ctx, "tcp", addr)
	if err != nil {
		return nil, 0, false, err
	}
	if tc, ok := rawConn.(*net.TCPConn); ok {
		_ = tc.SetNoDelay(true)
	}
	deadline := time.Now().Add(timeout)
	ctxBound := false
	ctxDeadline, hasCtxDeadline := ctx.Deadline()
	if hasCtxDeadline && ctxDeadline.Before(deadline) {
		deadline = ctxDeadline
		ctxBound = true
	}
	_ = rawConn.SetDeadline(deadline)

	hsStart := time.Now()
	tlsConn := tls.Client(rawConn, tlsCfg)
	if err := tlsConn.HandshakeContext(ctx); err != nil {
		_ = rawConn.Close()
		return nil, 0, false, mapCtxDeadlineErr(ctx, ctxBound, ctxDeadline, err)
	}
	hsDur := time.Since(hsStart)
	state := tlsConn.ConnectionState()
	if state.Version != tls.VersionTLS13 {
		_ = tlsConn.Close()
		return nil, hsDur, state.DidResume, fmt.Errorf("tls: negotiated version 0x%04x, expected TLS 1.3", state.Version)
	}
	return tlsConn, hsDur, state.DidResume, nil
}

func formatHTTPRequest(host string, spec RequestSpec) string {
	method := spec.Method
	if method == "" {
		method = "GET"
	}
	path := spec.Path
	if path == "" {
		path = "/"
	}
	var b strings.Builder
	b.Grow(160)
	b.WriteString(method)
	b.WriteByte(' ')
	b.WriteString(path)
	b.WriteString(" HTTP/1.1\r\nHost: ")
	b.WriteString(host)
	b.WriteString("\r\nUser-Agent: bao-hn-loadgen/1.0\r\n")
	if spec.AcceptEnc != "" {
		b.WriteString("Accept-Encoding: ")
		b.WriteString(spec.AcceptEnc)
		b.WriteString("\r\n")
	}
	if spec.IfNoneMatch != "" {
		b.WriteString("If-None-Match: ")
		b.WriteString(spec.IfNoneMatch)
		b.WriteString("\r\n")
	}
	if spec.KeepAlive {
		b.WriteString("Connection: keep-alive\r\n\r\n")
	} else {
		b.WriteString("Connection: close\r\n\r\n")
	}
	return b.String()
}

func exchangeHTTP(conn net.Conn, br *bufio.Reader, host string, spec RequestSpec, opStart time.Time, timeout time.Duration, ctx context.Context) (RequestResult, bool, bool, error) {
	var res RequestResult
	deadline := time.Now().Add(timeout)
	ctxBound := false
	ctxDeadline, hasCtxDeadline := ctx.Deadline()
	if hasCtxDeadline && ctxDeadline.Before(deadline) {
		deadline = ctxDeadline
		ctxBound = true
	}
	_ = conn.SetDeadline(deadline)
	stopCancel := context.AfterFunc(ctx, func() {
		_ = conn.SetDeadline(time.Now())
	})
	defer stopCancel()

	reqWire := formatHTTPRequest(host, spec)
	if _, err := io.WriteString(conn, reqWire); err != nil {
		return res, false, false, mapCtxDeadlineErr(ctx, ctxBound, ctxDeadline, err)
	}

	// Wait for first response byte to measure exact TTFB.
	if _, err := br.Peek(1); err != nil {
		return res, false, false, mapCtxDeadlineErr(ctx, ctxBound, ctxDeadline, err)
	}
	res.TTFB = time.Since(opStart)

	method := spec.Method
	if method == "" {
		method = "GET"
	}
	dummyReq := &http.Request{Method: method}
	resp, err := http.ReadResponse(br, dummyReq)
	if err != nil {
		return res, false, true, mapCtxDeadlineErr(ctx, ctxBound, ctxDeadline, err)
	}
	defer resp.Body.Close()

	res.StatusCode = resp.StatusCode
	res.ETag = resp.Header.Get("ETag")
	res.ContentEncoding = resp.Header.Get("Content-Encoding")

	var n int64
	if method != "HEAD" && resp.StatusCode != http.StatusNotModified && resp.StatusCode != http.StatusNoContent {
		bufPtr := discardBufPool.Get().(*[]byte)
		n, err = io.CopyBuffer(io.Discard, resp.Body, *bufPtr)
		discardBufPool.Put(bufPtr)
		if err != nil {
			return res, false, true, mapCtxDeadlineErr(ctx, ctxBound, ctxDeadline, err)
		}
	}
	res.BytesRead = uint64(n)
	res.TotalDur = time.Since(opStart)

	canReuse := spec.KeepAlive && !resp.Close
	return res, canReuse, true, nil
}

// DoOneShotTLS13 opens a fresh TCP + TLS 1.3 connection, performs one HTTP/1.1 request, and closes it.
func DoOneShotTLS13(ctx context.Context, cfg *Config, tlsCfg *tls.Config, spec RequestSpec) (RequestResult, error) {
	opStart := time.Now()
	spec.KeepAlive = false

	conn, hsDur, resumed, err := dialTLS13(ctx, cfg.Addr, cfg.Timeout, tlsCfg)
	if err != nil {
		return RequestResult{}, err
	}
	defer conn.Close()

	br := bufio.NewReaderSize(conn, 8192)
	res, _, _, err := exchangeHTTP(conn, br, cfg.HostHeader, spec, opStart, cfg.Timeout, ctx)
	res.DidHandshake = true
	res.DidResume = resumed
	res.HandshakeDur = hsDur
	return res, err
}

// KeepAliveClient maintains a single reusable TLS 1.3 HTTP/1.1 connection per worker.
type KeepAliveClient struct {
	cfg    *Config
	tlsCfg *tls.Config
	conn   *tls.Conn
	br     *bufio.Reader
}

func NewKeepAliveClient(cfg *Config, tlsCfg *tls.Config) *KeepAliveClient {
	return &KeepAliveClient{
		cfg:    cfg,
		tlsCfg: tlsCfg,
	}
}

func (k *KeepAliveClient) Close() {
	if k.conn != nil {
		_ = k.conn.Close()
		k.conn = nil
		k.br = nil
	}
}

func (k *KeepAliveClient) Do(ctx context.Context, spec RequestSpec) (RequestResult, error) {
	spec.KeepAlive = true
	// Try reusing an existing connection once; ONLY transparently redial on clean io.EOF
	// before any response bytes are read (server cleanly closed idle keep-alive socket).
	// Never swallow mid-response EOFs, TCP RSTs, TLS alerts/AEAD errors, or timeouts.
	if k.conn != nil {
		opStart := time.Now()
		res, canReuse, gotRespByte, err := exchangeHTTP(k.conn, k.br, k.cfg.HostHeader, spec, opStart, k.cfg.Timeout, ctx)
		if err == nil {
			res.KeepAliveReused = true
			if !canReuse {
				k.Close()
			}
			return res, nil
		}
		k.Close()
		if gotRespByte || !errors.Is(err, io.EOF) || ctx.Err() != nil {
			return RequestResult{}, err
		}
	}

	opStart := time.Now()
	conn, hsDur, resumed, err := dialTLS13(ctx, k.cfg.Addr, k.cfg.Timeout, k.tlsCfg)
	if err != nil {
		return RequestResult{}, err
	}
	br := bufio.NewReaderSize(conn, 8192)
	res, canReuse, _, err := exchangeHTTP(conn, br, k.cfg.HostHeader, spec, opStart, k.cfg.Timeout, ctx)
	res.DidHandshake = true
	res.DidResume = resumed
	res.HandshakeDur = hsDur
	if err != nil {
		_ = conn.Close()
		return res, err
	}
	if canReuse {
		k.conn = conn
		k.br = br
	} else {
		_ = conn.Close()
	}
	return res, nil
}
