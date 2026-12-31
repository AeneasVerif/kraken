package main

import (
	"context"
	"fmt"
	"sync"
)

// RunBurst drives sustained full new TLS 1.3 (X25519, no session resumption) handshakes/sec.
func RunBurst(ctx context.Context, cfg *Config) (*WorkerMetrics, error) {
	runCtx, cancel := context.WithTimeout(ctx, cfg.Duration)
	defer cancel()

	pacer := StartPacer(runCtx, cfg.Rate, max(cfg.Concurrency*2, 64))
	tlsCfg := NewFreshTLSConfig(cfg)
	spec := RequestSpec{
		Method:    "GET",
		Path:      cfg.Path,
		AcceptEnc: "br, gzip",
		KeepAlive: false,
	}

	perWorker := make([]*WorkerMetrics, cfg.Concurrency)
	var wg sync.WaitGroup
	wg.Add(cfg.Concurrency)

	for i := 0; i < cfg.Concurrency; i++ {
		wm := NewWorkerMetrics()
		perWorker[i] = wm
		go func(m *WorkerMetrics) {
			defer wg.Done()
			for {
				if pacer != nil {
					if _, ok := <-pacer; !ok {
						return
					}
				} else if runCtx.Err() != nil {
					return
				}

				res, err := DoOneShotTLS13(runCtx, cfg, tlsCfg, spec)
				if err != nil {
					// Only ignore clean end-of-test cancellation/deadline from runCtx itself; track separately.
					if isContextDone(runCtx, err) {
						m.ShutdownAborted++
						return
					}
					m.RecordErr("burst_new_tls13", err)
					continue
				}
				if res.DidHandshake {
					m.RecordHandshake(res.HandshakeDur, res.DidResume)
				}
				if res.StatusCode >= 200 && res.StatusCode < 400 {
					m.RecordOK("burst_new_tls13", res.StatusCode, res.TTFB, res.TotalDur, res.BytesRead)
				} else {
					m.StatusCodes[res.StatusCode]++
					m.RecordErr("burst_new_tls13", fmt.Errorf("status %d", res.StatusCode))
				}
			}
		}(wm)
	}

	wg.Wait()
	total := NewWorkerMetrics()
	for _, wm := range perWorker {
		total.Merge(wm)
	}
	return total, nil
}
