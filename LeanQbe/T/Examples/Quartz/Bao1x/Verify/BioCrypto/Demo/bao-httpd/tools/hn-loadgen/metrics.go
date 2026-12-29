package main

import (
	"context"
	"errors"
	"io"
	"math"
	"math/rand/v2"
	"net"
	"os"
	"sort"
	"strings"
	"sync/atomic"
	"syscall"
	"time"
)

const maxLatencySamples = 500_000

var reservoirSeedSeq atomic.Uint64

// LatencySummary summarizes a distribution in milliseconds.
type LatencySummary struct {
	Count  int     `json:"count"`
	MinMs  float64 `json:"min_ms"`
	MeanMs float64 `json:"mean_ms"`
	P50Ms  float64 `json:"p50_ms"`
	P95Ms  float64 `json:"p95_ms"`
	P99Ms  float64 `json:"p99_ms"`
	MaxMs  float64 `json:"max_ms"`
}

// WorkerMetrics accumulates per-worker observations without mutex contention on the hot path.
type WorkerMetrics struct {
	RequestsTotal     uint64
	RequestsOK        uint64
	RequestsErr       uint64
	ShutdownAborted   uint64
	HandshakesFull    uint64
	HandshakesResumed uint64
	KeepAliveReused   uint64
	BytesRead         uint64
	WarmupWarning     string

	StatusCodes map[int]uint64
	Errors      map[string]uint64
	Categories  map[string]uint64

	// PQ-specific counters
	PQGroups    map[string]uint64
	PQHRRCount  uint64
	PQRecordLen int

	// Latency samples in nanoseconds
	HandshakeNs []int64
	TTFB_Ns     []int64
	TotalNs     []int64

	// Vitter's Algorithm R reservoir state
	hsSeen    uint64
	ttfbSeen  uint64
	totalSeen uint64
	rng       *rand.Rand
}

func newReservoirRNG() *rand.Rand {
	seq := reservoirSeedSeq.Add(1)
	s1 := uint64(time.Now().UnixNano()) ^ (seq * 0x9e3779b97f4a7c15)
	s2 := (seq << 32) ^ 0xbf58476d1ce4e5b9
	return rand.New(rand.NewPCG(s1, s2))
}

func (w *WorkerMetrics) ensureRNG() *rand.Rand {
	if w.rng == nil {
		w.rng = newReservoirRNG()
	}
	return w.rng
}

func NewWorkerMetrics() *WorkerMetrics {
	return &WorkerMetrics{
		StatusCodes: make(map[int]uint64, 8),
		Errors:      make(map[string]uint64, 8),
		Categories:  make(map[string]uint64, 8),
		PQGroups:    make(map[string]uint64, 4),
		HandshakeNs: make([]int64, 0, 1024),
		TTFB_Ns:     make([]int64, 0, 1024),
		TotalNs:     make([]int64, 0, 1024),
		rng:         newReservoirRNG(),
	}
}

func appendSampleCap(dst *[]int64, seen *uint64, rng *rand.Rand, ns int64, capLimit int) {
	if ns < 0 {
		ns = 0
	}
	*seen++
	if len(*dst) < capLimit {
		*dst = append(*dst, ns)
		return
	}
	// Uniform Vitter's Algorithm R reservoir sampling.
	j := rng.Uint64N(*seen)
	if j < uint64(capLimit) {
		(*dst)[j] = ns
	}
}

func appendSample(dst *[]int64, seen *uint64, rng *rand.Rand, ns int64) {
	appendSampleCap(dst, seen, rng, ns, maxLatencySamples)
}

// mergeReservoirCap merges two uniform reservoirs weighted by their total seen counts
// using Hypergeometric sampling + partial Fisher-Yates without mutating src.
func mergeReservoirCap(dst *[]int64, dstSeen *uint64, src []int64, srcSeen uint64, rng *rand.Rand, capLimit int) {
	if len(src) == 0 && srcSeen == 0 {
		return
	}
	if srcSeen < uint64(len(src)) {
		srcSeen = uint64(len(src))
	}
	nA := *dstSeen
	if nA < uint64(len(*dst)) {
		nA = uint64(len(*dst))
	}
	nB := srcSeen

	if len(*dst) == 0 && nA == 0 {
		cp := make([]int64, len(src))
		copy(cp, src)
		if len(cp) > capLimit {
			for i := 0; i < capLimit; i++ {
				j := i + rng.IntN(len(cp)-i)
				cp[i], cp[j] = cp[j], cp[i]
			}
			cp = cp[:capLimit]
		}
		*dst = cp
		*dstSeen = nB
		return
	}

	if nA+nB <= uint64(capLimit) && len(*dst)+len(src) <= capLimit {
		*dst = append(*dst, src...)
		*dstSeen = nA + nB
		return
	}

	// Draw cA ~ Hypergeom(nA + nB, nA, capLimit) so every item across both streams
	// has uniform inclusion probability capLimit / (nA + nB).
	remA := nA
	remB := nB
	var cA, cB int
	for i := 0; i < capLimit && (remA > 0 || remB > 0); i++ {
		if remA == 0 {
			cB++
			remB--
		} else if remB == 0 {
			cA++
			remA--
		} else if rng.Uint64N(remA+remB) < remA {
			cA++
			remA--
		} else {
			cB++
			remB--
		}
	}

	a := *dst
	if cA > len(a) {
		cA = len(a)
	}
	for i := 0; i < cA; i++ {
		j := i + rng.IntN(len(a)-i)
		a[i], a[j] = a[j], a[i]
	}

	tmpB := make([]int64, len(src))
	copy(tmpB, src)
	if cB > len(tmpB) {
		cB = len(tmpB)
	}
	for i := 0; i < cB; i++ {
		j := i + rng.IntN(len(tmpB)-i)
		tmpB[i], tmpB[j] = tmpB[j], tmpB[i]
	}

	merged := make([]int64, 0, cA+cB)
	merged = append(merged, a[:cA]...)
	merged = append(merged, tmpB[:cB]...)
	*dst = merged
	*dstSeen = nA + nB
}

func (w *WorkerMetrics) RecordHandshake(d time.Duration, resumed bool) {
	if resumed {
		w.HandshakesResumed++
	} else {
		w.HandshakesFull++
	}
	appendSample(&w.HandshakeNs, &w.hsSeen, w.ensureRNG(), d.Nanoseconds())
}

func (w *WorkerMetrics) RecordOK(category string, statusCode int, ttfb, total time.Duration, bytesRead uint64) {
	w.RequestsTotal++
	w.RequestsOK++
	w.BytesRead += bytesRead
	if statusCode > 0 {
		w.StatusCodes[statusCode]++
	}
	if category != "" {
		w.Categories[category]++
	}
	rng := w.ensureRNG()
	appendSample(&w.TTFB_Ns, &w.ttfbSeen, rng, ttfb.Nanoseconds())
	appendSample(&w.TotalNs, &w.totalSeen, rng, total.Nanoseconds())
}

func (w *WorkerMetrics) RecordErr(category string, err error) {
	w.RequestsTotal++
	w.RequestsErr++
	if category != "" {
		w.Categories[category]++
	}
	w.Errors[ClassifyError(err)]++
}

func (w *WorkerMetrics) Merge(other *WorkerMetrics) {
	if other == nil {
		return
	}
	w.RequestsTotal += other.RequestsTotal
	w.RequestsOK += other.RequestsOK
	w.RequestsErr += other.RequestsErr
	w.ShutdownAborted += other.ShutdownAborted
	w.HandshakesFull += other.HandshakesFull
	w.HandshakesResumed += other.HandshakesResumed
	w.KeepAliveReused += other.KeepAliveReused
	w.BytesRead += other.BytesRead
	w.PQHRRCount += other.PQHRRCount
	if other.PQRecordLen > 0 {
		w.PQRecordLen = other.PQRecordLen
	}
	if other.WarmupWarning != "" && w.WarmupWarning == "" {
		w.WarmupWarning = other.WarmupWarning
	}
	for k, v := range other.StatusCodes {
		w.StatusCodes[k] += v
	}
	for k, v := range other.Errors {
		w.Errors[k] += v
	}
	for k, v := range other.Categories {
		w.Categories[k] += v
	}
	for k, v := range other.PQGroups {
		w.PQGroups[k] += v
	}
	rng := w.ensureRNG()
	mergeReservoirCap(&w.HandshakeNs, &w.hsSeen, other.HandshakeNs, other.hsSeen, rng, maxLatencySamples)
	mergeReservoirCap(&w.TTFB_Ns, &w.ttfbSeen, other.TTFB_Ns, other.ttfbSeen, rng, maxLatencySamples)
	mergeReservoirCap(&w.TotalNs, &w.totalSeen, other.TotalNs, other.totalSeen, rng, maxLatencySamples)
}

func SummarizeLatencies(samples []int64) LatencySummary {
	n := len(samples)
	if n == 0 {
		return LatencySummary{}
	}
	cp := make([]int64, n)
	copy(cp, samples)
	sort.Slice(cp, func(i, j int) bool { return cp[i] < cp[j] })

	var sum float64
	for _, v := range cp {
		sum += float64(v)
	}
	toMs := func(ns int64) float64 {
		return math.Round((float64(ns)/1e6)*1000) / 1000
	}
	pct := func(p float64) float64 {
		if n == 1 {
			return toMs(cp[0])
		}
		rank := int(math.Ceil(p*float64(n))) - 1
		if rank < 0 {
			rank = 0
		}
		if rank >= n {
			rank = n - 1
		}
		return toMs(cp[rank])
	}
	return LatencySummary{
		Count:  n,
		MinMs:  toMs(cp[0]),
		MeanMs: math.Round((sum/float64(n)/1e6)*1000) / 1000,
		P50Ms:  pct(0.50),
		P95Ms:  pct(0.95),
		P99Ms:  pct(0.99),
		MaxMs:  toMs(cp[n-1]),
	}
}

// ClassifyError maps raw Go net/tls/http errors into concise diagnostic buckets.
func ClassifyError(err error) string {
	if err == nil {
		return "none"
	}
	if errors.Is(err, context.DeadlineExceeded) {
		return "timeout"
	}
	if errors.Is(err, context.Canceled) {
		return "canceled"
	}
	if errors.Is(err, io.EOF) || errors.Is(err, io.ErrUnexpectedEOF) {
		return "eof"
	}
	if errors.Is(err, syscall.ECONNREFUSED) {
		return "conn_refused"
	}
	if errors.Is(err, syscall.ECONNRESET) {
		return "conn_reset"
	}
	if errors.Is(err, syscall.EPIPE) {
		return "broken_pipe"
	}
	var netErr net.Error
	if errors.As(err, &netErr) && netErr.Timeout() {
		return "net_timeout"
	}
	msg := strings.ToLower(err.Error())
	switch {
	case strings.Contains(msg, "hello_retry_request"):
		return "tls_hrr"
	case strings.Contains(msg, "tls alert"):
		return "tls_alert"
	case strings.Contains(msg, "remote error: tls:"):
		return "tls_remote_alert"
	case strings.Contains(msg, "tls:"):
		return "tls_error"
	case strings.Contains(msg, "certificate"):
		return "tls_cert"
	case strings.Contains(msg, "connection reset"):
		return "conn_reset"
	case strings.Contains(msg, "connection refused"):
		return "conn_refused"
	case strings.Contains(msg, "broken pipe"):
		return "broken_pipe"
	case strings.Contains(msg, "eof"):
		return "eof"
	case strings.Contains(msg, "timeout") || strings.Contains(msg, "deadline"):
		return "timeout"
	case strings.Contains(msg, "status "):
		return "http_unexpected_status"
	default:
		return "other:" + truncateStr(err.Error(), 48)
	}
}

func truncateStr(s string, max int) string {
	if len(s) <= max {
		return s
	}
	return s[:max]
}

// isContextDone returns true ONLY when runCtx itself has been canceled or reached its
// deadline AND err is a matching context.Canceled / context.DeadlineExceeded error.
// Server RSTs, TLS alerts, EOFs, and per-request timeouts are NEVER swallowed.
func isContextDone(runCtx context.Context, err error) bool {
	if runCtx == nil || err == nil {
		return false
	}
	ctxErr := runCtx.Err()
	if ctxErr == nil {
		if dl, ok := runCtx.Deadline(); ok && !time.Now().Before(dl) {
			ctxErr = context.DeadlineExceeded
		} else {
			return false
		}
	}
	if errors.Is(ctxErr, context.Canceled) && errors.Is(err, context.Canceled) {
		return true
	}
	if errors.Is(ctxErr, context.DeadlineExceeded) && errors.Is(err, context.DeadlineExceeded) {
		return true
	}
	return false
}

// mapCtxDeadlineErr converts an os.ErrDeadlineExceeded returned by a net.Conn whose
// deadline was governed by ctx (or interrupted by ctx cancellation) into ctx's error.
// Non-timeout errors (RST, EOF, TLS alert) and per-request timeouts (ctxBound == false)
// are returned untouched.
func mapCtxDeadlineErr(ctx context.Context, ctxBound bool, ctxDeadline time.Time, err error) error {
	if err == nil || ctx == nil {
		return err
	}
	if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
		return err
	}
	if !errors.Is(err, os.ErrDeadlineExceeded) {
		return err
	}
	if errors.Is(ctx.Err(), context.Canceled) {
		return context.Canceled
	}
	if ctxBound && (errors.Is(ctx.Err(), context.DeadlineExceeded) || !time.Now().Before(ctxDeadline)) {
		return context.DeadlineExceeded
	}
	return err
}

// StartPacer feeds tokens at target rate (ops/sec) into a channel until ctx is canceled.
// If rate <= 0, returns nil (caller runs unthrottled).
func StartPacer(ctx context.Context, rate float64, bufSize int) <-chan struct{} {
	if rate <= 0 {
		return nil
	}
	if bufSize < 1 {
		bufSize = 1
	}
	ch := make(chan struct{}, bufSize)
	intervalNs := float64(time.Second) / rate

	go func() {
		defer close(ch)
		start := time.Now()
		var seq uint64
		timer := time.NewTimer(0)
		defer timer.Stop()
		if !timer.Stop() {
			select {
			case <-timer.C:
			default:
			}
		}

		for {
			// Emit first token immediately, then pace subsequent tokens strictly on schedule.
			select {
			case ch <- struct{}{}:
			case <-ctx.Done():
				return
			}
			seq++
			nextTime := start.Add(time.Duration(float64(seq) * intervalNs))
			wait := time.Until(nextTime)
			if wait <= 0 {
				// If workers couldn't keep up and fell behind > 250ms, re-anchor to avoid burst dump.
				if wait < -250*time.Millisecond {
					start = time.Now()
					seq = 0
				}
				continue
			}
			timer.Reset(wait)
			select {
			case <-timer.C:
			case <-ctx.Done():
				return
			}
		}
	}()
	return ch
}
