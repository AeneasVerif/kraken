package main

import (
	"encoding/json"
	"fmt"
	"math"
	"sort"
	"strings"
	"time"
)

type GateResult struct {
	Name   string `json:"name"`
	Passed bool   `json:"passed"`
	Detail string `json:"detail"`
}

type PQSummary struct {
	ClientHelloBytes int               `json:"client_hello_bytes"`
	Segments         int               `json:"segments"`
	SegmentDelayMs   float64           `json:"segment_delay_ms"`
	NegotiatedGroups map[string]uint64 `json:"negotiated_groups,omitempty"`
	HRRCount         uint64            `json:"hrr_count"`
}

type Report struct {
	Mode              Mode              `json:"mode"`
	Target            string            `json:"target"`
	StartedAt         string            `json:"started_at"`
	ElapsedSec        float64           `json:"elapsed_sec"`
	RequestsTotal     uint64            `json:"requests_total"`
	RequestsOK        uint64            `json:"requests_ok"`
	RequestsErr       uint64            `json:"requests_err"`
	ShutdownAborted   uint64            `json:"shutdown_aborted,omitempty"`
	ErrorRatePct      float64           `json:"error_rate_pct"`
	AchievedRPS       float64           `json:"achieved_rps"`
	HandshakesFull    uint64            `json:"handshakes_full"`
	HandshakesResumed uint64            `json:"handshakes_resumed"`
	FullHandshakesPS  float64           `json:"full_handshakes_per_sec"`
	KeepAliveReused   uint64            `json:"keepalive_reused"`
	BytesRead         uint64            `json:"bytes_read"`
	WarmupWarning     string            `json:"warmup_warning,omitempty"`
	HandshakeLatency  LatencySummary    `json:"handshake_latency"`
	TTFBLatency       LatencySummary    `json:"ttfb_latency"`
	TotalLatency      LatencySummary    `json:"total_latency"`
	StatusCodes       map[int]uint64    `json:"status_codes,omitempty"`
	Categories        map[string]uint64 `json:"categories,omitempty"`
	Errors            map[string]uint64 `json:"errors,omitempty"`
	PQ                *PQSummary        `json:"pq,omitempty"`
	Slowloris         *SlowlorisSummary `json:"slowloris,omitempty"`
	StatsPoll         *StatsPollSummary `json:"stats_poll,omitempty"`
	Gates             []GateResult      `json:"gates"`
	Passed            bool              `json:"passed"`
}

func round2(v float64) float64 {
	return math.Round(v*100) / 100
}

func BuildReport(
	cfg *Config,
	startedAt time.Time,
	elapsed time.Duration,
	wm *WorkerMetrics,
	slow *SlowlorisSummary,
	stats *StatsPollSummary,
) *Report {
	sec := elapsed.Seconds()
	if sec <= 0 {
		sec = 1e-6
	}
	errPct := 0.0
	if wm.RequestsTotal > 0 {
		errPct = (float64(wm.RequestsErr) / float64(wm.RequestsTotal)) * 100.0
	}

	r := &Report{
		Mode:              cfg.Mode,
		Target:            cfg.Target,
		StartedAt:         startedAt.UTC().Format(time.RFC3339),
		ElapsedSec:        round2(sec),
		RequestsTotal:     wm.RequestsTotal,
		RequestsOK:        wm.RequestsOK,
		RequestsErr:       wm.RequestsErr,
		ShutdownAborted:   wm.ShutdownAborted,
		ErrorRatePct:      round2(errPct),
		AchievedRPS:       round2(float64(wm.RequestsOK) / sec),
		HandshakesFull:    wm.HandshakesFull,
		HandshakesResumed: wm.HandshakesResumed,
		FullHandshakesPS:  round2(float64(wm.HandshakesFull) / sec),
		KeepAliveReused:   wm.KeepAliveReused,
		BytesRead:         wm.BytesRead,
		WarmupWarning:     wm.WarmupWarning,
		HandshakeLatency:  SummarizeLatencies(wm.HandshakeNs),
		TTFBLatency:       SummarizeLatencies(wm.TTFB_Ns),
		TotalLatency:      SummarizeLatencies(wm.TotalNs),
		StatusCodes:       wm.StatusCodes,
		Categories:        wm.Categories,
		Errors:            wm.Errors,
		Slowloris:         slow,
		StatsPoll:         stats,
	}

	if cfg.Mode == ModePQCH {
		recLen := wm.PQRecordLen
		if recLen == 0 {
			recLen = cfg.PQSize
		}
		r.PQ = &PQSummary{
			ClientHelloBytes: recLen,
			Segments:         cfg.PQSegments,
			SegmentDelayMs:   round2(float64(cfg.PQSegDelay.Microseconds()) / 1000.0),
			NegotiatedGroups: wm.PQGroups,
			HRRCount:         wm.PQHRRCount,
		}
	}

	r.EvaluateGates(cfg)
	return r
}

func (r *Report) EvaluateGates(cfg *Config) {
	g := cfg.Gates
	var gates []GateResult
	add := func(name string, ok bool, detail string) {
		gates = append(gates, GateResult{Name: name, Passed: ok, Detail: detail})
	}

	// Gate 1: Must observe at least 1 successful request/sample.
	add("non_zero_success", r.RequestsOK > 0,
		fmt.Sprintf("ok=%d total=%d", r.RequestsOK, r.RequestsTotal))

	// Gate 2: Max error rate (H-04: compare unrounded error rate and require 0 errors when gate is 0%).
	if g.MaxErrorRatePct >= 0 {
		unroundedErrPct := r.ErrorRatePct
		if r.RequestsTotal > 0 {
			unroundedErrPct = (float64(r.RequestsErr) / float64(r.RequestsTotal)) * 100.0
		}
		ok := unroundedErrPct <= g.MaxErrorRatePct
		if g.MaxErrorRatePct == 0 {
			ok = r.RequestsErr == 0
		}
		add("max_error_rate", ok,
			fmt.Sprintf("%.4f%% <= %.4f%% (err=%d/%d)", unroundedErrPct, g.MaxErrorRatePct, r.RequestsErr, r.RequestsTotal))
	}

	// Gate 3: Min RPS.
	if g.MinRPS > 0 {
		add("min_rps", r.AchievedRPS >= g.MinRPS,
			fmt.Sprintf("%.2f >= %.2f req/s", r.AchievedRPS, g.MinRPS))
	}

	// Gate 4: Min full handshakes/s.
	if g.MinHandshakesPS > 0 {
		add("min_full_handshakes_ps", r.FullHandshakesPS >= g.MinHandshakesPS,
			fmt.Sprintf("%.2f >= %.2f hs/s", r.FullHandshakesPS, g.MinHandshakesPS))
	}

	// Gate 5: Max p99 handshake latency (H-03: fail closed when 0 samples collected).
	if g.MaxP99HandshakeMs > 0 {
		if r.HandshakeLatency.Count == 0 {
			add("max_p99_handshake_ms", false,
				fmt.Sprintf("no handshake latency samples collected (limit <= %.3fms)", g.MaxP99HandshakeMs))
		} else {
			add("max_p99_handshake_ms", r.HandshakeLatency.P99Ms <= g.MaxP99HandshakeMs,
				fmt.Sprintf("%.3fms <= %.3fms", r.HandshakeLatency.P99Ms, g.MaxP99HandshakeMs))
		}
	}

	// Gate 6: Max p99 TTFB latency (H-03: fail closed when 0 samples collected).
	if g.MaxP99TTFBMs > 0 {
		if r.TTFBLatency.Count == 0 {
			add("max_p99_ttfb_ms", false,
				fmt.Sprintf("no TTFB latency samples collected (limit <= %.3fms)", g.MaxP99TTFBMs))
		} else {
			add("max_p99_ttfb_ms", r.TTFBLatency.P99Ms <= g.MaxP99TTFBMs,
				fmt.Sprintf("%.3fms <= %.3fms", r.TTFBLatency.P99Ms, g.MaxP99TTFBMs))
		}
	}

	// Gate 7: PQ no HRR gate.
	if cfg.Mode == ModePQCH && g.RequirePQNoHRR && r.PQ != nil {
		add("pq_no_hrr", r.PQ.HRRCount == 0,
			fmt.Sprintf("hrr_count=%d (expected 0)", r.PQ.HRRCount))
	}

	// Gate 7b: PQ expected negotiated group gate.
	if cfg.Mode == ModePQCH && g.RequirePQGroup != "" && g.RequirePQGroup != "any" && r.PQ != nil {
		var totalGroups, matchedGroups uint64
		for grp, cnt := range r.PQ.NegotiatedGroups {
			totalGroups += cnt
			if strings.EqualFold(grp, g.RequirePQGroup) {
				matchedGroups += cnt
			}
		}
		ok := totalGroups > 0 && matchedGroups == totalGroups
		add("pq_expect_group", ok,
			fmt.Sprintf("matched=%d/%d (expected %s)", matchedGroups, totalGroups, g.RequirePQGroup))
	}

	// Gate 8: Max server heap peak from /stats (H-03: fail closed when /stats has 0 samples).
	if g.MaxHeapBytes > 0 {
		if r.StatsPoll == nil || r.StatsPoll.SamplesOK == 0 {
			add("max_server_heap_bytes", false,
				fmt.Sprintf("no /stats samples collected (limit <= %d bytes)", g.MaxHeapBytes))
		} else {
			add("max_server_heap_bytes", r.StatsPoll.PeakHeapBytes <= g.MaxHeapBytes,
				fmt.Sprintf("%d <= %d bytes", r.StatsPoll.PeakHeapBytes, g.MaxHeapBytes))
		}
	}

	allOK := true
	for _, gr := range gates {
		if !gr.Passed {
			allOK = false
			break
		}
	}
	r.Gates = gates
	r.Passed = allOK
}

func (r *Report) JSONString() (string, error) {
	b, err := json.MarshalIndent(r, "", "  ")
	if err != nil {
		return "", err
	}
	return string(b), nil
}

func (r *Report) FormatText() string {
	var b strings.Builder
	verdict := "PASS"
	if !r.Passed {
		verdict = "FAIL"
	}

	fmt.Fprintf(&b, "=== bao-httpd hn-loadgen Report [%s] ===\n", verdict)
	fmt.Fprintf(&b, "Mode:          %s\n", r.Mode)
	fmt.Fprintf(&b, "Target:        %s\n", r.Target)
	fmt.Fprintf(&b, "Elapsed:       %.2fs\n", r.ElapsedSec)
	if r.ShutdownAborted > 0 {
		fmt.Fprintf(&b, "Requests:      %d total | %d ok | %d err (%.2f%% error rate) | %d shutdown-aborted\n",
			r.RequestsTotal, r.RequestsOK, r.RequestsErr, r.ErrorRatePct, r.ShutdownAborted)
	} else {
		fmt.Fprintf(&b, "Requests:      %d total | %d ok | %d err (%.2f%% error rate)\n",
			r.RequestsTotal, r.RequestsOK, r.RequestsErr, r.ErrorRatePct)
	}
	if r.WarmupWarning != "" {
		fmt.Fprintf(&b, "Warmup Warn:   %s\n", r.WarmupWarning)
	}
	fmt.Fprintf(&b, "Throughput:    %.2f RPS | %.2f full TLS1.3 hs/s (full=%d, resumed=%d, keepalive=%d)\n",
		r.AchievedRPS, r.FullHandshakesPS, r.HandshakesFull, r.HandshakesResumed, r.KeepAliveReused)

	if r.HandshakeLatency.Count > 0 {
		hs := r.HandshakeLatency
		fmt.Fprintf(&b, "Handshake ms:  p50=%.3f  p95=%.3f  p99=%.3f  (min=%.3f mean=%.3f max=%.3f, n=%d)\n",
			hs.P50Ms, hs.P95Ms, hs.P99Ms, hs.MinMs, hs.MeanMs, hs.MaxMs, hs.Count)
	}
	if r.TTFBLatency.Count > 0 {
		tf := r.TTFBLatency
		fmt.Fprintf(&b, "TTFB ms:       p50=%.3f  p95=%.3f  p99=%.3f  (min=%.3f mean=%.3f max=%.3f, n=%d)\n",
			tf.P50Ms, tf.P95Ms, tf.P99Ms, tf.MinMs, tf.MeanMs, tf.MaxMs, tf.Count)
	}
	if r.TotalLatency.Count > 0 {
		tot := r.TotalLatency
		fmt.Fprintf(&b, "Request ms:    p50=%.3f  p95=%.3f  p99=%.3f  (min=%.3f mean=%.3f max=%.3f, n=%d)\n",
			tot.P50Ms, tot.P95Ms, tot.P99Ms, tot.MinMs, tot.MeanMs, tot.MaxMs, tot.Count)
	}

	if len(r.StatusCodes) > 0 {
		codes := make([]int, 0, len(r.StatusCodes))
		for k := range r.StatusCodes {
			codes = append(codes, k)
		}
		sort.Ints(codes)
		parts := make([]string, 0, len(codes))
		for _, c := range codes {
			parts = append(parts, fmt.Sprintf("%d=%d", c, r.StatusCodes[c]))
		}
		fmt.Fprintf(&b, "HTTP Status:   %s\n", strings.Join(parts, ", "))
	}

	if len(r.Categories) > 1 {
		keys := make([]string, 0, len(r.Categories))
		for k := range r.Categories {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		parts := make([]string, 0, len(keys))
		for _, k := range keys {
			parts = append(parts, fmt.Sprintf("%s=%d", k, r.Categories[k]))
		}
		fmt.Fprintf(&b, "Mix Breakdown: %s\n", strings.Join(parts, ", "))
	}

	if len(r.Errors) > 0 {
		keys := make([]string, 0, len(r.Errors))
		for k := range r.Errors {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		parts := make([]string, 0, len(keys))
		for _, k := range keys {
			parts = append(parts, fmt.Sprintf("%s=%d", k, r.Errors[k]))
		}
		fmt.Fprintf(&b, "Errors:        %s\n", strings.Join(parts, ", "))
	}

	if r.PQ != nil {
		groups := make([]string, 0, len(r.PQ.NegotiatedGroups))
		for k, v := range r.PQ.NegotiatedGroups {
			groups = append(groups, fmt.Sprintf("%s=%d", k, v))
		}
		sort.Strings(groups)
		fmt.Fprintf(&b, "PQ ClientHello: %d bytes split across %d TCP segments (%.2fms delay) | groups=[%s] | HRR=%d\n",
			r.PQ.ClientHelloBytes, r.PQ.Segments, r.PQ.SegmentDelayMs, strings.Join(groups, ", "), r.PQ.HRRCount)
	}

	if r.Slowloris != nil {
		sl := r.Slowloris
		fmt.Fprintf(&b, "Slowloris:     target=%d variant=%s peak_active=%d opened=%d evicted=%d dial_err=%d dripped=%dB\n",
			sl.TargetConns, sl.Variant, sl.PeakActiveConns, sl.TotalOpened, sl.TotalEvicted, sl.DialErrors, sl.BytesDripped)
	}

	if r.StatsPoll != nil {
		sp := r.StatsPoll
		fmt.Fprintf(&b, "Server /stats: samples=%d ok / %d err | peak_heap=%dB (limit=%dB) | peak_conns=%d/%d | LRU_evict=+%d (tot %d) | hs_shed=+%d (tot %d) | hs_timeout=+%d\n",
			sp.SamplesOK, sp.SamplesErr, sp.PeakHeapBytes, sp.HeapLimitBytes,
			sp.PeakActiveConns, sp.MaxConns,
			sp.DeltaConnsEvictedLRU, sp.TotalConnsEvictedLRU,
			sp.DeltaHandshakesShed, sp.TotalHandshakesShed,
			sp.DeltaHandshakesTimeout)
		if sp.CounterResetDetected {
			fmt.Fprintf(&b, "Server /stats: WARNING counter reset / reboot detected (%s)\n",
				strings.Join(sp.ResetCounters, ", "))
		}
	}

	b.WriteString("Gates:\n")
	for _, g := range r.Gates {
		tag := "PASS"
		if !g.Passed {
			tag = "FAIL"
		}
		fmt.Fprintf(&b, "  [%s] %-24s %s\n", tag, g.Name, g.Detail)
	}
	return b.String()
}
