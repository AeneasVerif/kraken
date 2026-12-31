package main

import (
	"bufio"
	"context"
	"crypto/tls"
	"fmt"
	"sync"
	"sync/atomic"
	"time"
)

// RunKeepAlive opens `cfg.Concurrency` TLS 1.3 connections once, waits for all
// initial handshakes to complete, and then floods HTTP/1.1 `Connection: keep-alive`
// `GET <cfg.Path>` requests as fast as possible (uncapped when cfg.Rate <= 0) for
// `cfg.Duration`. It returns the merged metrics and the flood-phase elapsed duration.
func RunKeepAlive(ctx context.Context, cfg *Config) (*WorkerMetrics, time.Duration, error) {
	setupStart := time.Now()
	tlsCfg := NewFreshTLSConfig(cfg)
	spec := RequestSpec{
		Method:    "GET",
		Path:      cfg.Path,
		AcceptEnc: "br, gzip",
		KeepAlive: true,
	}

	perWorker := make([]*WorkerMetrics, cfg.Concurrency)
	startCh := make(chan struct{})

	var (
		setupWG   sync.WaitGroup
		floodWG   sync.WaitGroup
		connected atomic.Int64
		runCtx    context.Context
		pacer     <-chan struct{}
	)

	setupWG.Add(cfg.Concurrency)
	floodWG.Add(cfg.Concurrency)

	for i := 0; i < cfg.Concurrency; i++ {
		wm := NewWorkerMetrics()
		perWorker[i] = wm
		go func(m *WorkerMetrics) {
			defer floodWG.Done()

			// Phase 1: Establish one TLS 1.3 connection before the flood timer begins.
			conn, hsDur, resumed, err := dialTLS13(ctx, cfg.Addr, cfg.Timeout, tlsCfg)
			if err != nil {
				if isContextDone(ctx, err) {
					m.ShutdownAborted++
				} else {
					m.RecordErr("keepalive_dial", err)
				}
				setupWG.Done()
				return
			}
			m.RecordHandshake(hsDur, resumed)
			br := bufio.NewReaderSize(conn, 8192)
			connReused := false
			connected.Add(1)
			setupWG.Done()

			defer func() {
				if conn != nil {
					_ = conn.Close()
				}
			}()

			// Wait for all workers to finish initial TLS 1.3 handshakes.
			select {
			case <-startCh:
			case <-ctx.Done():
				return
			}
			if runCtx == nil {
				return
			}

			// Phase 2: Tight keep-alive HTTP/1.1 GET loop for cfg.Duration.
			for {
				if pacer != nil {
					if _, ok := <-pacer; !ok {
						return
					}
				} else if runCtx.Err() != nil {
					return
				}

				if conn == nil {
					var c *tls.Conn
					c, hsDur, resumed, err = dialTLS13(runCtx, cfg.Addr, cfg.Timeout, tlsCfg)
					if err != nil {
						if isContextDone(runCtx, err) {
							m.ShutdownAborted++
							return
						}
						m.RecordErr("keepalive_redial", err)
						continue
					}
					m.RecordHandshake(hsDur, resumed)
					conn = c
					br = bufio.NewReaderSize(conn, 8192)
					connReused = false
				}

				opStart := time.Now()
				res, canReuse, _, err := exchangeHTTP(conn, br, cfg.HostHeader, spec, opStart, cfg.Timeout, runCtx)
				if err != nil {
					_ = conn.Close()
					conn = nil
					br = nil
					connReused = false
					if isContextDone(runCtx, err) {
						m.ShutdownAborted++
						return
					}
					m.RecordErr("keepalive_flood", err)
					continue
				}

				if connReused {
					m.KeepAliveReused++
				}
				connReused = true
				if res.StatusCode >= 200 && res.StatusCode < 400 {
					m.RecordOK("keepalive_flood", res.StatusCode, res.TTFB, res.TotalDur, res.BytesRead)
				} else {
					m.StatusCodes[res.StatusCode]++
					m.RecordErr("keepalive_flood", fmt.Errorf("status %d", res.StatusCode))
				}

				if !canReuse {
					_ = conn.Close()
					conn = nil
					br = nil
					connReused = false
				}
			}
		}(wm)
	}

	setupWG.Wait()

	var floodElapsed time.Duration
	if connected.Load() == 0 || ctx.Err() != nil {
		close(startCh)
		floodWG.Wait()
		floodElapsed = time.Since(setupStart)
	} else {
		var cancel context.CancelFunc
		runCtx, cancel = context.WithTimeout(ctx, cfg.Duration)
		defer cancel()
		pacer = StartPacer(runCtx, cfg.Rate, max(cfg.Concurrency*2, 64))

		floodStart := time.Now()
		close(startCh)
		floodWG.Wait()
		floodElapsed = time.Since(floodStart)
	}

	total := NewWorkerMetrics()
	for _, wm := range perWorker {
		total.Merge(wm)
	}
	return total, floodElapsed, nil
}
