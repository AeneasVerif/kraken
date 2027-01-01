package main

import (
	"crypto/x509"
	"fmt"
	"net"
	"net/url"
	"strings"
	"time"
)

type Mode string

const (
	ModeBurst     Mode = "burst"
	ModeKeepAlive Mode = "keepalive"
	ModeMixed     Mode = "mixed"
	ModePQCH      Mode = "pq-ch"
	ModeSlowloris Mode = "slowloris"
	ModeStatsPoll Mode = "stats-poll"
)

type SlowVariant string

const (
	SlowVariantMixed   SlowVariant = "mixed"
	SlowVariantHalfCH  SlowVariant = "half-ch"
	SlowVariantHTTPHdr SlowVariant = "http-hdr"
)

type GateConfig struct {
	MinRPS            float64 // Minimum achieved RPS (0 = disabled)
	MinHandshakesPS   float64 // Minimum achieved full handshakes/sec (0 = disabled)
	MaxErrorRatePct   float64 // Maximum allowed error rate percentage (default 1.0, <0 = disabled)
	MaxP99HandshakeMs float64 // Maximum p99 TLS handshake latency in ms (0 = disabled)
	MaxP99TTFBMs      float64 // Maximum p99 TTFB latency in ms (0 = disabled)
	MaxHeapBytes      uint64  // Maximum server heap_peak_bytes from /stats (0 = disabled)
	RequirePQNoHRR    bool    // In pq-ch mode, fail if any HelloRetryRequest occurred
	RequirePQGroup    string  // "", "any", "x25519", "x25519mlkem768"
}

type Config struct {
	Mode        Mode
	Target      string // host:port or https://host:port[/path]
	Addr        string // resolved host:port for TCP dial
	HostHeader  string // HTTP Host header
	SNI         string // TLS SNI (empty if IP unless overridden)
	Path        string         // primary request path (default "/")
	Insecure    bool           // skip TLS cert chain/hostname verification (true by default for self-signed / virtual baochip)
	RootCAs     *x509.CertPool // optional custom root CA pool (nil = system roots when Insecure is false)
	Duration    time.Duration
	Timeout     time.Duration
	Concurrency int
	Rate        float64 // target ops/sec (0 = unthrottled max effort)

	// pq-ch specific
	PQSize      int           // target ClientHello TLS record size in bytes (~1850)
	PQSegments  int           // number of TCP segments (>= 2)
	PQSegDelay  time.Duration // delay between TCP segments
	PQCount     int           // if >0, run exact number of PQ handshakes instead of duration

	// slowloris specific
	SlowConns       int
	SlowVariant     SlowVariant
	SlowDrip        time.Duration
	SlowWarmup      time.Duration
	SlowReopenDelay time.Duration
	ProbeRate       float64
	ProbeWorkers    int

	// stats-poll specific
	StatsEnable   bool
	StatsURL      string // full URL override (e.g., http://127.0.0.1:8080/stats or https://...)
	StatsPath     string // default "/stats"
	StatsInterval time.Duration

	// output & gates
	Format  string // "text", "json", "both"
	JSONOut string // optional path to write JSON report
	Gates   GateConfig
}

func DefaultConfig() Config {
	return Config{
		Mode:            ModeBurst,
		Target:          "https://127.0.0.1:443",
		Path:            "/",
		Insecure:        true,
		Duration:        10 * time.Second,
		Timeout:         5 * time.Second,
		Concurrency:     32,
		Rate:            250,
		PQSize:          1850,
		PQSegments:      3,
		PQSegDelay:      5 * time.Millisecond,
		PQCount:         0,
		SlowConns:       100,
		SlowVariant:     SlowVariantMixed,
		SlowDrip:        1 * time.Second,
		SlowWarmup:      300 * time.Millisecond,
		SlowReopenDelay: 100 * time.Millisecond,
		ProbeRate:       20,
		ProbeWorkers:    8,
		StatsEnable:     false,
		StatsPath:       "/stats",
		StatsInterval:   500 * time.Millisecond,
		Format:          "text",
		Gates: GateConfig{
			MaxErrorRatePct: 1.0,
			RequirePQNoHRR:  true,
		},
	}
}

func (c *Config) Normalize() error {
	raw := strings.TrimSpace(c.Target)
	if raw == "" {
		return fmt.Errorf("target cannot be empty")
	}
	if !strings.Contains(raw, "://") {
		raw = "https://" + raw
	}
	u, err := url.Parse(raw)
	if err != nil {
		return fmt.Errorf("invalid target %q: %w", c.Target, err)
	}
	host := u.Hostname()
	if host == "" {
		return fmt.Errorf("missing host in target %q", c.Target)
	}
	port := u.Port()
	if port == "" {
		if u.Scheme == "http" {
			port = "80"
		} else {
			port = "443"
		}
	}
	c.Addr = net.JoinHostPort(host, port)
	if c.HostHeader == "" {
		if (u.Scheme == "https" && port == "443") || (u.Scheme == "http" && port == "80") {
			c.HostHeader = host
		} else {
			c.HostHeader = net.JoinHostPort(host, port)
		}
	}
	if c.SNI == "" {
		// Only set SNI automatically when host is a DNS name (RFC 6066 forbids IP literals in SNI).
		if net.ParseIP(host) == nil {
			c.SNI = host
		}
	}
	if u.Path != "" && u.Path != "/" && c.Path == "/" {
		c.Path = u.Path
	}
	if !strings.HasPrefix(c.Path, "/") {
		c.Path = "/" + c.Path
	}
	if c.StatsPath == "" {
		c.StatsPath = "/stats"
	}
	if !strings.HasPrefix(c.StatsPath, "/") {
		c.StatsPath = "/" + c.StatsPath
	}
	if c.Concurrency <= 0 {
		c.Concurrency = 1
	}
	if c.Duration <= 0 && c.PQCount <= 0 {
		c.Duration = 5 * time.Second
	}
	if c.Timeout <= 0 {
		c.Timeout = 5 * time.Second
	}
	if c.PQSegments < 2 {
		c.PQSegments = 2
	}
	if c.PQSize < 1450 {
		c.PQSize = 1450
	}
	if c.PQSize > 16384 {
		c.PQSize = 16384
	}
	if c.SlowConns < 1 {
		c.SlowConns = 1
	}
	if c.ProbeWorkers < 1 {
		c.ProbeWorkers = 1
	}
	if c.StatsInterval <= 0 {
		c.StatsInterval = 500 * time.Millisecond
	}
	switch c.Mode {
	case ModeBurst, ModeKeepAlive, ModeMixed, ModePQCH, ModeSlowloris, ModeStatsPoll:
	default:
		return fmt.Errorf("unknown mode %q (expected burst, keepalive, mixed, pq-ch, slowloris, stats-poll)", c.Mode)
	}
	switch c.SlowVariant {
	case SlowVariantMixed, SlowVariantHalfCH, SlowVariantHTTPHdr:
	default:
		return fmt.Errorf("unknown slow-variant %q (expected mixed, half-ch, http-hdr)", c.SlowVariant)
	}
	switch c.Format {
	case "text", "json", "both":
	default:
		return fmt.Errorf("unknown format %q (expected text, json, both)", c.Format)
	}
	c.Gates.RequirePQGroup = strings.ToLower(strings.TrimSpace(c.Gates.RequirePQGroup))
	switch c.Gates.RequirePQGroup {
	case "", "any", "x25519", "x25519mlkem768":
	default:
		return fmt.Errorf("unknown pq-expect-group %q (expected \"\", any, x25519, x25519mlkem768)", c.Gates.RequirePQGroup)
	}
	return nil
}
