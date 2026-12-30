package main

import (
	"context"
	"crypto/tls"
	"fmt"
	"math/rand/v2"
	"os"
	"sync"
	"sync/atomic"
	"time"
)

// RunMixed simulates a realistic Hacker News front-page traffic profile:
//   - 40% new TLS 1.3 visitors fetching `/` with `Accept-Encoding: br`
//   - 35% keep-alive / TLS 1.3 resumed requests
//   - 15% bot HEAD / If-None-Match (304) checks
//   - 10% `/stats` + invalid 404 URLs
func RunMixed(ctx context.Context, cfg *Config) (*WorkerMetrics, error) {
	sessionCache := tls.NewLRUClientSessionCache(2048)
	freshTLS := NewFreshTLSConfig(cfg)
	resumableTLS := NewResumableTLSConfig(cfg, sessionCache)

	// Warmup probe: discover live ETag on `/` and seed TLS 1.3 session ticket cache.
	discoveredETag := `"bao-default"`
	var warmupWarning string
	warmCtx, warmCancel := context.WithTimeout(ctx, cfg.Timeout)
	res, warmErr := DoOneShotTLS13(warmCtx, cfg, resumableTLS, RequestSpec{
		Method:    "GET",
		Path:      cfg.Path,
		AcceptEnc: "br",
	})
	warmCancel()
	if warmErr != nil {
		warmupWarning = fmt.Sprintf("ETag warmup probe failed (%v); falling back to %s", warmErr, discoveredETag)
		fmt.Fprintf(os.Stderr, "hn-loadgen: warning: mixed mode %s\n", warmupWarning)
	} else if res.ETag == "" {
		warmupWarning = fmt.Sprintf("ETag warmup probe returned HTTP %d without ETag header; falling back to %s", res.StatusCode, discoveredETag)
		fmt.Fprintf(os.Stderr, "hn-loadgen: warning: mixed mode %s\n", warmupWarning)
	} else {
		discoveredETag = res.ETag
	}

	runCtx, cancel := context.WithTimeout(ctx, cfg.Duration)
	defer cancel()

	pacer := StartPacer(runCtx, cfg.Rate, max(cfg.Concurrency*2, 64))

	var notFoundSeq atomic.Uint64
	perWorker := make([]*WorkerMetrics, cfg.Concurrency)
	var wg sync.WaitGroup
	wg.Add(cfg.Concurrency)

	for i := 0; i < cfg.Concurrency; i++ {
		wm := NewWorkerMetrics()
		perWorker[i] = wm
		go func(workerID int, m *WorkerMetrics) {
			defer wg.Done()
			rng := rand.New(rand.NewPCG(uint64(time.Now().UnixNano())^uint64(workerID*7919+1), uint64(workerID+17)))
			kaClient := NewKeepAliveClient(cfg, resumableTLS)
			defer kaClient.Close()

			for {
				if pacer != nil {
					if _, ok := <-pacer; !ok {
						return
					}
				} else if runCtx.Err() != nil {
					return
				}

				roll := rng.IntN(100)
				var (
					category   string
					res        RequestResult
					err        error
					expect404  bool
				)

				switch {
				case roll < 40:
					// 40%: New TLS 1.3 visitor fetching `/` with Accept-Encoding: br
					category = "new_visitor_br"
					res, err = DoOneShotTLS13(runCtx, cfg, freshTLS, RequestSpec{
						Method:    "GET",
						Path:      cfg.Path,
						AcceptEnc: "br",
					})

				case roll < 65:
					// 25% (part of 35% bucket): Persistent HTTP/1.1 keep-alive reuse
					category = "keepalive_reuse"
					res, err = kaClient.Do(runCtx, RequestSpec{
						Method:    "GET",
						Path:      cfg.Path,
						AcceptEnc: "br",
					})

				case roll < 75:
					// 10% (part of 35% bucket): Fresh TCP with TLS 1.3 session resumption
					category = "tls_resumed"
					res, err = DoOneShotTLS13(runCtx, cfg, resumableTLS, RequestSpec{
						Method:    "GET",
						Path:      cfg.Path,
						AcceptEnc: "br",
					})

				case roll < 90:
					// 15%: Bot HEAD / If-None-Match 304 checks
					if rng.IntN(2) == 0 {
						category = "bot_head"
						res, err = kaClient.Do(runCtx, RequestSpec{
							Method:    "HEAD",
							Path:      cfg.Path,
							AcceptEnc: "br",
						})
					} else {
						category = "bot_304_etag"
						res, err = kaClient.Do(runCtx, RequestSpec{
							Method:      "GET",
							Path:        cfg.Path,
							AcceptEnc:   "br",
							IfNoneMatch: discoveredETag,
						})
					}

				default:
					// 10%: /stats (5%) + invalid 404 URLs (5%)
					if rng.IntN(2) == 0 {
						category = "stats_get"
						res, err = kaClient.Do(runCtx, RequestSpec{
							Method: "GET",
							Path:   cfg.StatsPath,
						})
					} else {
						category = "invalid_404"
						expect404 = true
						n := notFoundSeq.Add(1)
						res, err = kaClient.Do(runCtx, RequestSpec{
							Method: "GET",
							Path:   fmt.Sprintf("/hn-404-%d", n),
						})
					}
				}

				if err != nil {
					if isContextDone(runCtx, err) {
						m.ShutdownAborted++
						return
					}
					m.RecordErr(category, err)
					continue
				}
				if res.DidHandshake {
					m.RecordHandshake(res.HandshakeDur, res.DidResume)
				}
				if res.KeepAliveReused {
					m.KeepAliveReused++
				}

				okStatus := false
				if expect404 {
					okStatus = (res.StatusCode == 404)
				} else {
					okStatus = (res.StatusCode >= 200 && res.StatusCode < 400)
				}
				if okStatus {
					m.RecordOK(category, res.StatusCode, res.TTFB, res.TotalDur, res.BytesRead)
				} else {
					m.StatusCodes[res.StatusCode]++
					m.RecordErr(category, fmt.Errorf("status %d", res.StatusCode))
				}
			}
		}(i, wm)
	}

	wg.Wait()
	total := NewWorkerMetrics()
	total.WarmupWarning = warmupWarning
	for _, wm := range perWorker {
		total.Merge(wm)
	}
	return total, nil
}
