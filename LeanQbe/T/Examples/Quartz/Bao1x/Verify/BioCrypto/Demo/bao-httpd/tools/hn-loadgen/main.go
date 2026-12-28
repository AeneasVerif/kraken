package main

import (
	"context"
	"flag"
	"fmt"
	"os"
	"os/signal"
	"syscall"
	"time"
)

// Run executes the configured load/chaos mode and returns the structured Report.
func Run(ctx context.Context, cfg *Config) (*Report, error) {
	if err := cfg.Normalize(); err != nil {
		return nil, err
	}

	var (
		poller       *StatsPoller
		statsSum     *StatsPollSummary
		slowSum      *SlowlorisSummary
		wm           *WorkerMetrics
		floodElapsed time.Duration
		err          error
	)

	// Start sidecar /stats poller if enabled for non-stats-poll modes.
	if cfg.Mode != ModeStatsPoll && (cfg.StatsEnable || cfg.StatsURL != "") {
		poller = NewStatsPoller(cfg)
		poller.Start(ctx)
	}

	startedAt := time.Now()
	switch cfg.Mode {
	case ModeBurst:
		wm, err = RunBurst(ctx, cfg)
	case ModeKeepAlive:
		wm, floodElapsed, err = RunKeepAlive(ctx, cfg)
	case ModeMixed:
		wm, err = RunMixed(ctx, cfg)
	case ModePQCH:
		wm, err = RunPQCH(ctx, cfg)
	case ModeSlowloris:
		wm, slowSum, err = RunSlowloris(ctx, cfg)
	case ModeStatsPoll:
		wm, statsSum, err = RunStatsPoll(ctx, cfg)
	default:
		err = fmt.Errorf("unsupported mode %q", cfg.Mode)
	}
	elapsed := time.Since(startedAt)
	if cfg.Mode == ModeKeepAlive && floodElapsed > 0 {
		elapsed = floodElapsed
	}

	if poller != nil {
		statsSum = poller.Stop()
	}
	if err != nil {
		return nil, err
	}

	// For slowloris mode, elapsed time of normal probes excludes warmup.
	if cfg.Mode == ModeSlowloris && elapsed > cfg.SlowWarmup {
		elapsed -= cfg.SlowWarmup
	}

	return BuildReport(cfg, startedAt, elapsed, wm, slowSum, statsSum), nil
}

func parseFlags(args []string) (Config, error) {
	cfg := DefaultConfig()
	fs := flag.NewFlagSet("hn-loadgen", flag.ContinueOnError)

	var modeStr, slowVarStr string
	fs.StringVar(&modeStr, "mode", string(cfg.Mode), "Test mode: burst | keepalive | mixed | pq-ch | slowloris | stats-poll")
	fs.StringVar(&cfg.Target, "target", cfg.Target, "Target URL or host:port (e.g. https://127.0.0.1:8443)")
	fs.StringVar(&cfg.Path, "path", cfg.Path, "Primary HTTP request path")
	fs.StringVar(&cfg.HostHeader, "host", "", "Override HTTP Host header")
	fs.StringVar(&cfg.SNI, "sni", "", "Override TLS SNI server name")
	fs.BoolVar(&cfg.Insecure, "insecure", cfg.Insecure, "Skip TLS certificate verification")
	fs.DurationVar(&cfg.Duration, "duration", cfg.Duration, "Test duration (e.g. 10s, 30s)")
	fs.DurationVar(&cfg.Timeout, "timeout", cfg.Timeout, "Per-connection dial/handshake/request timeout")
	fs.IntVar(&cfg.Concurrency, "concurrency", cfg.Concurrency, "Worker concurrency")
	fs.IntVar(&cfg.Concurrency, "c", cfg.Concurrency, "Alias for -concurrency")
	fs.Float64Var(&cfg.Rate, "rate", cfg.Rate, "Target ops/sec (0 = unthrottled max effort; defaults to 0 in keepalive mode)")

	// pq-ch flags
	fs.IntVar(&cfg.PQSize, "pq-size", cfg.PQSize, "Target PQ ClientHello TLS record size in bytes (~1850)")
	fs.IntVar(&cfg.PQSegments, "pq-segments", cfg.PQSegments, "Number of TCP segments to split PQ ClientHello across (>=2)")
	fs.DurationVar(&cfg.PQSegDelay, "pq-seg-delay", cfg.PQSegDelay, "Delay between PQ ClientHello TCP segments")
	fs.IntVar(&cfg.PQCount, "pq-count", cfg.PQCount, "Exact number of PQ handshakes to execute (0 = use -duration)")
	fs.BoolVar(&cfg.Gates.RequirePQNoHRR, "pq-no-hrr", cfg.Gates.RequirePQNoHRR, "Fail pq-ch gate if server responds with HelloRetryRequest")
	fs.StringVar(&cfg.Gates.RequirePQGroup, "pq-expect-group", "", "Require negotiated key_share group in pq-ch mode: any | x25519 | x25519mlkem768")

	// slowloris flags
	fs.IntVar(&cfg.SlowConns, "slow-conns", cfg.SlowConns, "Number of concurrent slow-dripping sockets in slowloris mode")
	fs.StringVar(&slowVarStr, "slow-variant", string(cfg.SlowVariant), "Slowloris attack variant: mixed | half-ch | http-hdr")
	fs.DurationVar(&cfg.SlowDrip, "slow-drip", cfg.SlowDrip, "Interval between 1-byte drips on slowloris sockets")
	fs.DurationVar(&cfg.SlowWarmup, "slow-warmup", cfg.SlowWarmup, "Warmup before normal HTTPS probes start in slowloris mode")
	fs.DurationVar(&cfg.SlowReopenDelay, "slow-reopen-delay", cfg.SlowReopenDelay, "Delay before reopening an evicted slowloris socket")
	fs.Float64Var(&cfg.ProbeRate, "probe-rate", cfg.ProbeRate, "Normal HTTPS visitor RPS during slowloris mode")
	fs.IntVar(&cfg.ProbeWorkers, "probe-workers", cfg.ProbeWorkers, "Normal HTTPS visitor worker count during slowloris mode")

	// stats-poll flags
	fs.BoolVar(&cfg.StatsEnable, "stats-poll", cfg.StatsEnable, "Poll /stats concurrently during burst/mixed/pq-ch/slowloris runs")
	fs.StringVar(&cfg.StatsURL, "stats-url", cfg.StatsURL, "Full URL override for /stats polling (auto-enables stats polling)")
	fs.StringVar(&cfg.StatsPath, "stats-path", cfg.StatsPath, "Path for /stats endpoint")
	fs.DurationVar(&cfg.StatsInterval, "stats-interval", cfg.StatsInterval, "Polling interval for /stats")

	// output & PASS/FAIL gates
	fs.StringVar(&cfg.Format, "format", cfg.Format, "Output format: text | json | both")
	fs.StringVar(&cfg.JSONOut, "json-out", "", "Optional file path to write JSON report")
	fs.Float64Var(&cfg.Gates.MinRPS, "gate-min-rps", 0, "PASS/FAIL gate: minimum achieved RPS (0 = disabled)")
	fs.Float64Var(&cfg.Gates.MinHandshakesPS, "gate-min-hs-rate", 0, "PASS/FAIL gate: minimum full TLS 1.3 handshakes/sec (0 = disabled)")
	fs.Float64Var(&cfg.Gates.MaxErrorRatePct, "gate-max-err-pct", cfg.Gates.MaxErrorRatePct, "PASS/FAIL gate: maximum error rate percentage (<0 = disabled)")
	fs.Float64Var(&cfg.Gates.MaxP99HandshakeMs, "gate-max-p99-hs-ms", 0, "PASS/FAIL gate: maximum p99 handshake latency in ms (0 = disabled)")
	fs.Float64Var(&cfg.Gates.MaxP99TTFBMs, "gate-max-p99-ttfb-ms", 0, "PASS/FAIL gate: maximum p99 TTFB latency in ms (0 = disabled)")
	fs.Uint64Var(&cfg.Gates.MaxHeapBytes, "gate-max-heap-bytes", 0, "PASS/FAIL gate: maximum server heap_peak_bytes from /stats (0 = disabled)")

	if err := fs.Parse(args); err != nil {
		return cfg, err
	}
	rateExplicit := false
	fs.Visit(func(f *flag.Flag) {
		if f.Name == "rate" {
			rateExplicit = true
		}
	})
	cfg.Mode = Mode(modeStr)
	cfg.SlowVariant = SlowVariant(slowVarStr)
	if cfg.Mode == ModeKeepAlive && !rateExplicit {
		cfg.Rate = 0
	}
	return cfg, nil
}

func main() {
	cfg, err := parseFlags(os.Args[1:])
	if err != nil {
		if err == flag.ErrHelp {
			os.Exit(0)
		}
		fmt.Fprintf(os.Stderr, "hn-loadgen: %v\n", err)
		os.Exit(2)
	}

	if cfg.Insecure {
		fmt.Fprintf(os.Stderr, "hn-loadgen: warning: -insecure=true skips TLS CA/hostname verification (CertificateVerify signature is still verified in pq-ch)\n")
	}

	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()

	report, err := Run(ctx, &cfg)
	if err != nil {
		fmt.Fprintf(os.Stderr, "hn-loadgen error: %v\n", err)
		os.Exit(2)
	}

	if cfg.Format == "text" || cfg.Format == "both" {
		fmt.Print(report.FormatText())
	}
	if cfg.Format == "json" || cfg.Format == "both" || cfg.JSONOut != "" {
		js, jerr := report.JSONString()
		if jerr != nil {
			fmt.Fprintf(os.Stderr, "hn-loadgen json error: %v\n", jerr)
			os.Exit(2)
		}
		if cfg.Format == "json" || cfg.Format == "both" {
			fmt.Println(js)
		}
		if cfg.JSONOut != "" {
			if werr := os.WriteFile(cfg.JSONOut, []byte(js+"\n"), 0o644); werr != nil {
				fmt.Fprintf(os.Stderr, "hn-loadgen write %s: %v\n", cfg.JSONOut, werr)
				os.Exit(2)
			}
		}
	}

	if !report.Passed {
		os.Exit(1)
	}
}
