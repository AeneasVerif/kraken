package main

import (
	"bytes"
	"context"
	"crypto/tls"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/url"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
)

// ServerStatsSnapshot matches bao-traits::ServerMetrics and common /stats JSON aliases.
type ServerStatsSnapshot struct {
	TimestampMs        int64  `json:"timestamp_ms"`
	UptimeMs           uint64 `json:"uptime_ms"`
	ActiveConns        uint64 `json:"active_conns"`
	MaxConns           uint64 `json:"max_conns"`
	InflightHandshakes uint64 `json:"inflight_handshakes"`
	BioQueueDepth      uint64 `json:"bio_queue_depth"`
	HandshakesFull     uint64 `json:"handshakes_full"`
	HandshakesResumed  uint64 `json:"handshakes_resumed"`
	HandshakesShed     uint64 `json:"handshakes_shed"`
	HandshakesTimedOut uint64 `json:"handshakes_timed_out"`
	ConnsEvictedLRU    uint64 `json:"conns_evicted_lru"`
	RequestsTotal      uint64 `json:"requests_total"`
	BytesTxTotal       uint64 `json:"bytes_tx_total"`
	HeapUsedBytes      uint64 `json:"heap_used_bytes"`
	HeapPeakBytes      uint64 `json:"heap_peak_bytes"`
	HeapLimitBytes     uint64 `json:"heap_limit_bytes"`
	CertExpiresUnix    uint64 `json:"cert_expires_unix"`
}

func parseNonNegUint64(v any, key string) (uint64, error) {
	n, ok := v.(json.Number)
	if !ok {
		return 0, fmt.Errorf("/stats field %q must be a non-negative integer, got %T", key, v)
	}
	u, err := strconv.ParseUint(n.String(), 10, 64)
	if err != nil {
		return 0, fmt.Errorf("/stats field %q invalid non-negative integer %q: %w", key, n.String(), err)
	}
	return u, nil
}

func (s *ServerStatsSnapshot) UnmarshalJSON(data []byte) error {
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.UseNumber()
	var raw map[string]any
	if err := dec.Decode(&raw); err != nil {
		return err
	}
	if raw == nil {
		return fmt.Errorf("/stats payload must be a JSON object")
	}
	var trailing any
	if err := dec.Decode(&trailing); err != io.EOF {
		return fmt.Errorf("/stats payload has unexpected trailing JSON data")
	}

	getU64 := func(required bool, keys ...string) (uint64, error) {
		for _, k := range keys {
			if v, ok := raw[k]; ok {
				return parseNonNegUint64(v, k)
			}
		}
		if required {
			return 0, fmt.Errorf("missing required /stats field %q", keys[0])
		}
		return 0, nil
	}

	var err error
	if v, ok := raw["timestamp_ms"]; ok {
		ts, err := parseNonNegUint64(v, "timestamp_ms")
		if err != nil {
			return err
		}
		s.TimestampMs = int64(ts)
	}
	if s.UptimeMs, err = getU64(true, "uptime_ms", "uptime"); err != nil {
		return err
	}
	if s.ActiveConns, err = getU64(true, "active_conns", "active_sockets", "open_conns"); err != nil {
		return err
	}
	if s.MaxConns, err = getU64(false, "max_conns", "max_sockets"); err != nil {
		return err
	}
	if s.InflightHandshakes, err = getU64(false, "inflight_handshakes", "handshakes_inflight"); err != nil {
		return err
	}
	if s.BioQueueDepth, err = getU64(false, "bio_queue_depth", "crypto_queue_depth"); err != nil {
		return err
	}
	if s.HandshakesFull, err = getU64(false, "handshakes_full", "full_handshakes"); err != nil {
		return err
	}
	if s.HandshakesResumed, err = getU64(false, "handshakes_resumed", "resumed_handshakes"); err != nil {
		return err
	}
	if s.HandshakesShed, err = getU64(false, "handshakes_shed", "shed_handshakes"); err != nil {
		return err
	}
	if s.HandshakesTimedOut, err = getU64(false, "handshakes_timed_out", "timed_out_handshakes"); err != nil {
		return err
	}
	if s.ConnsEvictedLRU, err = getU64(false, "conns_evicted_lru", "lru_evictions", "evicted_lru"); err != nil {
		return err
	}
	if s.RequestsTotal, err = getU64(true, "requests_total", "requests"); err != nil {
		return err
	}
	if s.BytesTxTotal, err = getU64(false, "bytes_tx_total", "bytes_tx"); err != nil {
		return err
	}
	if s.HeapUsedBytes, err = getU64(true, "heap_used_bytes", "heap_used"); err != nil {
		return err
	}
	if s.HeapPeakBytes, err = getU64(true, "heap_peak_bytes", "peak_heap_bytes", "heap_peak"); err != nil {
		return err
	}
	if s.HeapLimitBytes, err = getU64(true, "heap_limit_bytes", "heap_limit"); err != nil {
		return err
	}
	if s.CertExpiresUnix, err = getU64(false, "cert_expires_unix"); err != nil {
		return err
	}
	if s.HeapPeakBytes < s.HeapUsedBytes {
		s.HeapPeakBytes = s.HeapUsedBytes
	}
	return nil
}

// StatsPollSummary aggregates time-series /stats snapshots captured during a run.
type StatsPollSummary struct {
	URL                    string                `json:"url"`
	SamplesOK              int                   `json:"samples_ok"`
	SamplesErr             int                   `json:"samples_err"`
	LastError              string                `json:"last_error,omitempty"`
	PeakHeapBytes          uint64                `json:"peak_heap_bytes"`
	PeakHeapUsedBytes      uint64                `json:"peak_heap_used_bytes"`
	HeapLimitBytes         uint64                `json:"heap_limit_bytes"`
	PeakActiveConns        uint64                `json:"peak_active_conns"`
	MaxConns               uint64                `json:"max_conns"`
	PeakInflightHandshakes uint64                `json:"peak_inflight_handshakes"`
	PeakBioQueueDepth      uint64                `json:"peak_bio_queue_depth"`
	DeltaHandshakesFull    uint64                `json:"delta_handshakes_full"`
	DeltaHandshakesResumed uint64                `json:"delta_handshakes_resumed"`
	DeltaHandshakesShed    uint64                `json:"delta_handshakes_shed"`
	DeltaHandshakesTimeout uint64                `json:"delta_handshakes_timed_out"`
	DeltaConnsEvictedLRU   uint64                `json:"delta_conns_evicted_lru"`
	DeltaRequestsTotal     uint64                `json:"delta_requests_total"`
	TotalHandshakesShed    uint64                `json:"total_handshakes_shed"`
	TotalConnsEvictedLRU   uint64                `json:"total_conns_evicted_lru"`
	CounterResetDetected   bool                  `json:"counter_reset_detected,omitempty"`
	ResetCounters          []string              `json:"reset_counters,omitempty"`
	Latest                 *ServerStatsSnapshot  `json:"latest,omitempty"`
	Samples                []ServerStatsSnapshot `json:"samples,omitempty"`
}

func resolveStatsURL(cfg *Config) string {
	if strings.TrimSpace(cfg.StatsURL) != "" {
		return strings.TrimSpace(cfg.StatsURL)
	}
	scheme := "https"
	if strings.HasPrefix(strings.ToLower(cfg.Target), "http://") {
		scheme = "http"
	}
	u := &url.URL{
		Scheme: scheme,
		Host:   cfg.Addr,
		Path:   cfg.StatsPath,
	}
	return u.String()
}

type StatsPoller struct {
	url      string
	hostHdr  string
	interval time.Duration
	client   *http.Client

	mu      sync.Mutex
	samples []ServerStatsSnapshot
	errCnt  int
	lastErr string

	cancel context.CancelFunc
	done   chan struct{}
}

func NewStatsPoller(cfg *Config) *StatsPoller {
	statsURL := resolveStatsURL(cfg)
	tlsCfg := NewResumableTLSConfig(cfg, tls.NewLRUClientSessionCache(16))
	hostHdr := cfg.HostHeader
	if strings.TrimSpace(cfg.StatsURL) != "" {
		if u, err := url.Parse(statsURL); err == nil && u.Hostname() != "" {
			host := u.Hostname()
			port := u.Port()
			if port == "" || (u.Scheme == "https" && port == "443") || (u.Scheme == "http" && port == "80") {
				hostHdr = host
			} else {
				hostHdr = net.JoinHostPort(host, port)
			}
			if net.ParseIP(host) == nil {
				tlsCfg.ServerName = host
			} else {
				tlsCfg.ServerName = ""
			}
		}
	}
	tr := &http.Transport{
		TLSClientConfig:     tlsCfg,
		MaxIdleConns:        2,
		MaxIdleConnsPerHost: 2,
		IdleConnTimeout:     30 * time.Second,
		DisableCompression:  true,
	}
	timeout := cfg.Timeout
	if timeout > 3*time.Second {
		timeout = 3 * time.Second
	}
	return &StatsPoller{
		url:      statsURL,
		hostHdr:  hostHdr,
		interval: cfg.StatsInterval,
		client: &http.Client{
			Transport: tr,
			Timeout:   timeout,
		},
		samples: make([]ServerStatsSnapshot, 0, 64),
	}
}

func (p *StatsPoller) Start(parent context.Context) {
	ctx, cancel := context.WithCancel(parent)
	p.cancel = cancel
	p.done = make(chan struct{})
	go func() {
		defer close(p.done)
		// Poll once immediately to establish baseline.
		p.pollOnce(ctx)
		ticker := time.NewTicker(p.interval)
		defer ticker.Stop()
		for {
			select {
			case <-ctx.Done():
				// Best-effort final sample with short timeout so end-of-test totals are captured.
				finalCtx, finalCancel := context.WithTimeout(context.Background(), 500*time.Millisecond)
				p.pollOnce(finalCtx)
				finalCancel()
				return
			case <-ticker.C:
				p.pollOnce(ctx)
			}
		}
	}()
}

func (p *StatsPoller) Stop() *StatsPollSummary {
	if p.cancel != nil {
		p.cancel()
		<-p.done
	}
	if tr, ok := p.client.Transport.(*http.Transport); ok {
		tr.CloseIdleConnections()
	}
	return p.Summary()
}

func (p *StatsPoller) pollOnce(ctx context.Context) {
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, p.url, nil)
	if err != nil {
		p.recordErr(err)
		return
	}
	if p.hostHdr != "" {
		req.Host = p.hostHdr
	}
	resp, err := p.client.Do(req)
	if err != nil {
		p.recordErr(err)
		return
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(io.LimitReader(resp.Body, 256*1024))
	if err != nil {
		p.recordErr(err)
		return
	}
	if resp.StatusCode != http.StatusOK {
		p.recordErr(fmt.Errorf("stats endpoint returned HTTP %d", resp.StatusCode))
		return
	}
	var snap ServerStatsSnapshot
	if err := json.Unmarshal(body, &snap); err != nil {
		p.recordErr(fmt.Errorf("stats json parse error: %w", err))
		return
	}
	snap.TimestampMs = time.Now().UnixMilli()

	p.mu.Lock()
	p.samples = append(p.samples, snap)
	p.mu.Unlock()
}

func (p *StatsPoller) recordErr(err error) {
	p.mu.Lock()
	p.errCnt++
	p.lastErr = err.Error()
	p.mu.Unlock()
}

func (p *StatsPoller) Summary() *StatsPollSummary {
	p.mu.Lock()
	defer p.mu.Unlock()

	sum := &StatsPollSummary{
		URL:        p.url,
		SamplesOK:  len(p.samples),
		SamplesErr: p.errCnt,
		LastError:  p.lastErr,
	}
	if len(p.samples) == 0 {
		return sum
	}
	sum.Samples = make([]ServerStatsSnapshot, len(p.samples))
	copy(sum.Samples, p.samples)

	last := p.samples[len(p.samples)-1]
	latestCopy := last
	sum.Latest = &latestCopy

	for _, s := range p.samples {
		if s.HeapPeakBytes > sum.PeakHeapBytes {
			sum.PeakHeapBytes = s.HeapPeakBytes
		}
		if s.HeapUsedBytes > sum.PeakHeapUsedBytes {
			sum.PeakHeapUsedBytes = s.HeapUsedBytes
		}
		if s.HeapLimitBytes > sum.HeapLimitBytes {
			sum.HeapLimitBytes = s.HeapLimitBytes
		}
		if s.ActiveConns > sum.PeakActiveConns {
			sum.PeakActiveConns = s.ActiveConns
		}
		if s.MaxConns > sum.MaxConns {
			sum.MaxConns = s.MaxConns
		}
		if s.InflightHandshakes > sum.PeakInflightHandshakes {
			sum.PeakInflightHandshakes = s.InflightHandshakes
		}
		if s.BioQueueDepth > sum.PeakBioQueueDepth {
			sum.PeakBioQueueDepth = s.BioQueueDepth
		}
	}

	resetSet := make(map[string]struct{})
	stepDelta := func(name string, prev, cur uint64) uint64 {
		if cur < prev {
			resetSet[name] = struct{}{}
			return cur
		}
		return cur - prev
	}
	for i := 1; i < len(p.samples); i++ {
		prev := p.samples[i-1]
		cur := p.samples[i]
		if cur.UptimeMs < prev.UptimeMs {
			resetSet["uptime_ms"] = struct{}{}
		}
		if cur.BytesTxTotal < prev.BytesTxTotal {
			resetSet["bytes_tx_total"] = struct{}{}
		}
		sum.DeltaHandshakesFull += stepDelta("handshakes_full", prev.HandshakesFull, cur.HandshakesFull)
		sum.DeltaHandshakesResumed += stepDelta("handshakes_resumed", prev.HandshakesResumed, cur.HandshakesResumed)
		sum.DeltaHandshakesShed += stepDelta("handshakes_shed", prev.HandshakesShed, cur.HandshakesShed)
		sum.DeltaHandshakesTimeout += stepDelta("handshakes_timed_out", prev.HandshakesTimedOut, cur.HandshakesTimedOut)
		sum.DeltaConnsEvictedLRU += stepDelta("conns_evicted_lru", prev.ConnsEvictedLRU, cur.ConnsEvictedLRU)
		sum.DeltaRequestsTotal += stepDelta("requests_total", prev.RequestsTotal, cur.RequestsTotal)
	}
	if len(resetSet) > 0 {
		sum.CounterResetDetected = true
		sum.ResetCounters = make([]string, 0, len(resetSet))
		for k := range resetSet {
			sum.ResetCounters = append(sum.ResetCounters, k)
		}
		sort.Strings(sum.ResetCounters)
	}
	sum.TotalHandshakesShed = last.HandshakesShed
	sum.TotalConnsEvictedLRU = last.ConnsEvictedLRU
	return sum
}

// RunStatsPoll runs standalone stats-poll mode for cfg.Duration.
func RunStatsPoll(ctx context.Context, cfg *Config) (*WorkerMetrics, *StatsPollSummary, error) {
	wm := NewWorkerMetrics()
	poller := NewStatsPoller(cfg)

	runCtx, cancel := context.WithTimeout(ctx, cfg.Duration)
	defer cancel()

	poller.Start(runCtx)
	<-runCtx.Done()
	sum := poller.Stop()

	wm.RequestsOK = uint64(sum.SamplesOK)
	wm.RequestsErr = uint64(sum.SamplesErr)
	wm.RequestsTotal = wm.RequestsOK + wm.RequestsErr
	if sum.SamplesOK > 0 {
		wm.StatusCodes[200] = uint64(sum.SamplesOK)
	}
	if sum.SamplesErr > 0 {
		wm.Errors["stats_poll_error"] = uint64(sum.SamplesErr)
	}
	return wm, sum, nil
}
