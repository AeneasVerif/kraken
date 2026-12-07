#ifndef FIAT_MEASURE_H
#define FIAT_MEASURE_H

/*
 * CryptOpt Appendix A Measurement Harness & Cycle Counter Abstraction
 *
 * Implements:
 *   - Core pinning (`sched_setaffinity`) and CPU frequency ramp-up warmup
 *   - Serialized `rdtsc` on x86-64 (+ TSC-to-core-clock 1-cycle add-chain calibration)
 *   - Linux `perf_event` cycle counter on AArch64 (`cntvct_el0` is fixed-frequency, NOT cycles)
 *     with explicit visible fallback warning to CLOCK_MONOTONIC nanoseconds if unavailable
 *   - Adaptive batch-size calibration targeting `cyclegoal = 10,000` cycles
 *   - Random interleaved batch execution (`nob = 31` batches/candidate) + median statistics
 *   - SysV x86-64 / AAPCS64 callee-saved register & SP ABI probes
 */

#include <errno.h>
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

#if defined(__aarch64__)
#include <linux/perf_event.h>
#include <sys/ioctl.h>
#endif

#define FIAT_MAX_LIMBS 16
#define FIAT_DEFAULT_CYCLEGOAL 10000ULL
#define FIAT_DEFAULT_NOB 31U
#define FIAT_MAX_NOB 256U
#define FIAT_MIN_BS 8U
#define FIAT_MAX_BS 10000U

enum {
    FIAT_MODE_TPUT = 0,
    FIAT_MODE_LAT = 1,
};

enum {
    FIAT_ARITY_UNARY = 1,
    FIAT_ARITY_BINARY = 2,
    FIAT_ARITY_CUSTOM = 3,
};

typedef void (*fiat_un_fn)(uint64_t *out, const uint64_t *a);
typedef void (*fiat_bin_fn)(uint64_t *out, const uint64_t *a, const uint64_t *b);
typedef void (*fiat_custom_batch_fn)(void *ctx, size_t iters, volatile uint64_t *sink);

typedef struct {
    const char *name;
    int arity;
    fiat_bin_fn fn_bin;
    fiat_un_fn fn_un;
    fiat_custom_batch_fn custom_tput;
    fiat_custom_batch_fn custom_lat;
    void *custom_ctx;
    size_t n_limbs;
    const uint64_t *init_a;
    const uint64_t *init_b;
} fiat_cand_t;

typedef struct {
    double median_cycles;
    double min_cycles;
    double max_cycles;
    double mean_cycles;
    double stddev_cycles;
    double p25_cycles;
    double p75_cycles;
    double mad_cycles;
    double median_ns;
    double min_ns;
    double median_batch_cycles;
    size_t batch_size;
    size_t nob;
} fiat_stats_t;

typedef struct {
    int perf_fd;
    int is_fallback_ns;
    uint64_t read_overhead;
    double tsc_ghz;
    double tsc_per_core_cycle;
    double est_core_ghz;
    const char *source;
} fiat_timer_t;

typedef struct {
    uint64_t cycles;
    double ns;
    size_t actual_calls;
} fiat_batch_sample_t;

static inline double fiat_timespec_diff_ns(struct timespec t0, struct timespec t1) {
    return (double)(t1.tv_sec - t0.tv_sec) * 1e9 + (double)(t1.tv_nsec - t0.tv_nsec);
}

static inline int fiat_pin_cpu(int cpu_id) {
    if (cpu_id < 0) return 0;
#if defined(__linux__) && defined(__NR_sched_setaffinity)
    unsigned long mask[16];
    memset(mask, 0, sizeof(mask));
    size_t word_bits = sizeof(unsigned long) * 8;
    size_t idx = (size_t)cpu_id / word_bits;
    if (idx >= sizeof(mask) / sizeof(mask[0])) {
        errno = EINVAL;
        return -1;
    }
    mask[idx] = 1UL << ((size_t)cpu_id % word_bits);
    long rc = syscall(__NR_sched_setaffinity, 0, sizeof(mask), mask);
    return (rc == 0) ? 0 : -1;
#else
    (void)cpu_id;
    return -1;
#endif
}

#if defined(__x86_64__)
static inline uint64_t fiat_rdtsc_begin(void) {
    uint32_t lo, hi;
    __asm__ __volatile__(
        "lfence\n\t"
        "rdtsc\n\t"
        "lfence"
        : "=a"(lo), "=d"(hi)
        :
        : "memory");
    return ((uint64_t)hi << 32) | lo;
}

static inline uint64_t fiat_rdtsc_end(void) {
    uint32_t lo, hi;
    __asm__ __volatile__(
        "lfence\n\t"
        "rdtsc\n\t"
        "lfence"
        : "=a"(lo), "=d"(hi)
        :
        : "memory");
    return ((uint64_t)hi << 32) | lo;
}
#endif

static inline uint64_t fiat_timer_read(const fiat_timer_t *t, int is_end) {
#if defined(__x86_64__)
    (void)t;
    return is_end ? fiat_rdtsc_end() : fiat_rdtsc_begin();
#elif defined(__aarch64__)
    (void)is_end;
    if (t && t->perf_fd >= 0) {
        uint64_t val = 0;
        __asm__ __volatile__("isb" ::: "memory");
        ssize_t n = read(t->perf_fd, &val, sizeof(val));
        __asm__ __volatile__("isb" ::: "memory");
        if (n == (ssize_t)sizeof(val)) return val;
    }
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
#else
    (void)t;
    (void)is_end;
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
#endif
}

static inline int fiat_cmp_u64(const void *pa, const void *pb) {
    uint64_t a = *(const uint64_t *)pa;
    uint64_t b = *(const uint64_t *)pb;
    return (a > b) - (a < b);
}

static inline int fiat_cmp_double(const void *pa, const void *pb) {
    double a = *(const double *)pa;
    double b = *(const double *)pb;
    return (a > b) - (a < b);
}

static inline void fiat_warmup_cpu(double target_ms) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    volatile uint64_t x = 0x123456789abcdef0ULL;
    do {
        uint64_t v = x;
        for (int i = 0; i < 50000; i++) {
            v = v * 6364136223846793005ULL + 1442695040888963407ULL;
        }
        x = v;
        clock_gettime(CLOCK_MONOTONIC, &t1);
    } while (fiat_timespec_diff_ns(t0, t1) < target_ms * 1e6);
}

static inline void fiat_calibrate_clock(fiat_timer_t *t) {
#if defined(__x86_64__)
    uint64_t x = 1;
    double best_tpa = 1e9;
    double best_ghz = 0.0;
    for (int k = 0; k < 7; k++) {
        struct timespec ts0, ts1;
        clock_gettime(CLOCK_MONOTONIC, &ts0);
        uint64_t c0 = fiat_rdtsc_begin();
        for (int i = 0; i < 200000; i++) {
            __asm__ __volatile__(
                "add $1, %0\n\tadd $1, %0\n\tadd $1, %0\n\tadd $1, %0\n\t"
                "add $1, %0\n\tadd $1, %0\n\tadd $1, %0\n\tadd $1, %0\n\t"
                "add $1, %0\n\tadd $1, %0"
                : "+r"(x));
        }
        uint64_t c1 = fiat_rdtsc_end();
        clock_gettime(CLOCK_MONOTONIC, &ts1);
        double ns = fiat_timespec_diff_ns(ts0, ts1);
        double tpa = (double)(c1 - c0) / 2000000.0;
        if (tpa < best_tpa && ns > 0.0) {
            best_tpa = tpa;
            best_ghz = (double)(c1 - c0) / ns;
        }
    }
    volatile uint64_t sink = x;
    (void)sink;
    t->tsc_ghz = best_ghz;
    t->tsc_per_core_cycle = best_tpa;
    t->est_core_ghz = (best_tpa > 0.0) ? (best_ghz / best_tpa) : best_ghz;
#else
    t->tsc_ghz = 0.0;
    t->tsc_per_core_cycle = 1.0;
    t->est_core_ghz = 0.0;
#endif
}

static inline int fiat_timer_init(fiat_timer_t *t) {
    memset(t, 0, sizeof(*t));
    t->perf_fd = -1;
    t->tsc_per_core_cycle = 1.0;

#if defined(__x86_64__)
    t->is_fallback_ns = 0;
    t->source = "rdtsc_serialized";
    uint64_t ov[31];
    for (int i = 0; i < 31; i++) {
        uint64_t c0 = fiat_rdtsc_begin();
        uint64_t c1 = fiat_rdtsc_end();
        ov[i] = (c1 >= c0) ? (c1 - c0) : 0;
    }
    qsort(ov, 31, sizeof(uint64_t), fiat_cmp_u64);
    t->read_overhead = ov[0];
    fiat_calibrate_clock(t);
    return 0;
#elif defined(__aarch64__)
    struct perf_event_attr pe;
    memset(&pe, 0, sizeof(pe));
    pe.type = PERF_TYPE_HARDWARE;
    pe.size = sizeof(pe);
    pe.config = PERF_COUNT_HW_CPU_CYCLES;
    pe.disabled = 1;
    pe.exclude_kernel = 1;
    pe.exclude_hv = 1;
    int fd = (int)syscall(__NR_perf_event_open, &pe, 0, -1, -1, 0);
    if (fd < 0 && (errno == EINVAL || errno == EOPNOTSUPP)) {
        pe.exclude_hv = 0;
        fd = (int)syscall(__NR_perf_event_open, &pe, 0, -1, -1, 0);
    }
    if (fd >= 0) {
        ioctl(fd, PERF_EVENT_IOC_RESET, 0);
        ioctl(fd, PERF_EVENT_IOC_ENABLE, 0);
        t->perf_fd = fd;
        t->is_fallback_ns = 0;
        t->source = "perf_event_cpu_cycles";
        uint64_t ov[31];
        for (int i = 0; i < 31; i++) {
            uint64_t c0 = fiat_timer_read(t, 0);
            uint64_t c1 = fiat_timer_read(t, 1);
            ov[i] = (c1 >= c0) ? (c1 - c0) : 0;
        }
        qsort(ov, 31, sizeof(uint64_t), fiat_cmp_u64);
        t->read_overhead = ov[0];
        return 0;
    }
    fprintf(stderr,
            "WARNING: AArch64 perf_event cycle counter unavailable (%s); "
            "cntvct_el0 is fixed-frequency (NOT CPU cycles) -- falling back to CLOCK_MONOTONIC ns/op\n",
            strerror(errno));
    t->is_fallback_ns = 1;
    t->source = "clock_monotonic_ns_fallback";
    return 0;
#else
    fprintf(stderr,
            "WARNING: No hardware cycle counter for this arch -- falling back to CLOCK_MONOTONIC ns/op\n");
    t->is_fallback_ns = 1;
    t->source = "clock_monotonic_ns_fallback";
    return 0;
#endif
}

static inline void fiat_timer_close(fiat_timer_t *t) {
    if (t && t->perf_fd >= 0) {
        close(t->perf_fd);
        t->perf_fd = -1;
    }
}

__attribute__((noinline))
static fiat_batch_sample_t fiat_run_batch(const fiat_timer_t *t,
                                          const fiat_cand_t *c,
                                          size_t bs,
                                          int mode,
                                          volatile uint64_t *sink) {
    fiat_batch_sample_t out = {0, 0.0, 0};

    if (c->arity == FIAT_ARITY_CUSTOM) {
        fiat_custom_batch_fn fn = (mode == FIAT_MODE_LAT && c->custom_lat)
                                      ? c->custom_lat
                                      : c->custom_tput;
        size_t actual = ((bs + 7U) / 8U) * 8U;
        struct timespec ts0, ts1;
        clock_gettime(CLOCK_MONOTONIC, &ts0);
        uint64_t c0 = fiat_timer_read(t, 0);
        fn(c->custom_ctx, actual, sink);
        uint64_t c1 = fiat_timer_read(t, 1);
        clock_gettime(CLOCK_MONOTONIC, &ts1);
        uint64_t raw = (c1 >= c0) ? (c1 - c0) : 0;
        out.cycles = (raw > t->read_overhead) ? (raw - t->read_overhead) : raw;
        out.ns = fiat_timespec_diff_ns(ts0, ts1);
        out.actual_calls = actual;
        return out;
    }

    size_t nlimbs = c->n_limbs;
    if (nlimbs == 0 || nlimbs > FIAT_MAX_LIMBS) nlimbs = 4;

    if (mode == FIAT_MODE_LAT) {
        _Alignas(64) uint64_t b0[FIAT_MAX_LIMBS];
        _Alignas(64) uint64_t b1[FIAT_MAX_LIMBS];
        _Alignas(64) uint64_t k[FIAT_MAX_LIMBS];
        memset(b0, 0, sizeof(b0));
        memset(b1, 0, sizeof(b1));
        memset(k, 0, sizeof(k));
        if (c->init_a) memcpy(b0, c->init_a, nlimbs * sizeof(uint64_t));
        if (c->init_a) memcpy(b1, c->init_a, nlimbs * sizeof(uint64_t));
        if (c->init_b) memcpy(k, c->init_b, nlimbs * sizeof(uint64_t));
        if (nlimbs > 0) b1[0] ^= 1ULL;

        size_t outer = (bs + 3U) / 4U;
        if (outer == 0) outer = 1;
        size_t actual = outer * 4U;

        struct timespec ts0, ts1;
        clock_gettime(CLOCK_MONOTONIC, &ts0);
        uint64_t c0 = fiat_timer_read(t, 0);
        if (c->arity == FIAT_ARITY_BINARY) {
            fiat_bin_fn fn = c->fn_bin;
            for (size_t i = 0; i < outer; i++) {
                fn(b1, b0, k);
                fn(b0, b1, k);
                fn(b1, b0, k);
                fn(b0, b1, k);
            }
        } else {
            fiat_un_fn fn = c->fn_un;
            for (size_t i = 0; i < outer; i++) {
                fn(b1, b0);
                fn(b0, b1);
                fn(b1, b0);
                fn(b0, b1);
            }
        }
        uint64_t c1 = fiat_timer_read(t, 1);
        clock_gettime(CLOCK_MONOTONIC, &ts1);
        *sink ^= b0[0] ^ b1[nlimbs - 1];
        uint64_t raw = (c1 >= c0) ? (c1 - c0) : 0;
        out.cycles = (raw > t->read_overhead) ? (raw - t->read_overhead) : raw;
        out.ns = fiat_timespec_diff_ns(ts0, ts1);
        out.actual_calls = actual;
        return out;
    }

    /* Default: FIAT_MODE_TPUT with 8 independent 64-byte aligned L1d buffers */
    _Alignas(64) uint64_t a[8][FIAT_MAX_LIMBS];
    _Alignas(64) uint64_t b[8][FIAT_MAX_LIMBS];
    _Alignas(64) uint64_t o[8][FIAT_MAX_LIMBS];
    memset(a, 0, sizeof(a));
    memset(b, 0, sizeof(b));
    memset(o, 0, sizeof(o));
    for (int s = 0; s < 8; s++) {
        if (c->init_a) memcpy(a[s], c->init_a, nlimbs * sizeof(uint64_t));
        if (c->init_b) memcpy(b[s], c->init_b, nlimbs * sizeof(uint64_t));
    }

    size_t outer = (bs + 7U) / 8U;
    if (outer == 0) outer = 1;
    size_t actual = outer * 8U;

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);
    uint64_t c0 = fiat_timer_read(t, 0);
    if (c->arity == FIAT_ARITY_BINARY) {
        fiat_bin_fn fn = c->fn_bin;
        for (size_t i = 0; i < outer; i++) {
            fn(o[0], a[0], b[0]);
            fn(o[1], a[1], b[1]);
            fn(o[2], a[2], b[2]);
            fn(o[3], a[3], b[3]);
            fn(o[4], a[4], b[4]);
            fn(o[5], a[5], b[5]);
            fn(o[6], a[6], b[6]);
            fn(o[7], a[7], b[7]);
        }
    } else {
        fiat_un_fn fn = c->fn_un;
        for (size_t i = 0; i < outer; i++) {
            fn(o[0], a[0]);
            fn(o[1], a[1]);
            fn(o[2], a[2]);
            fn(o[3], a[3]);
            fn(o[4], a[4]);
            fn(o[5], a[5]);
            fn(o[6], a[6]);
            fn(o[7], a[7]);
        }
    }
    uint64_t c1 = fiat_timer_read(t, 1);
    clock_gettime(CLOCK_MONOTONIC, &ts1);

    uint64_t acc = 0;
    for (int s = 0; s < 8; s++) acc ^= o[s][0];
    *sink ^= acc;

    uint64_t raw = (c1 >= c0) ? (c1 - c0) : 0;
    out.cycles = (raw > t->read_overhead) ? (raw - t->read_overhead) : raw;
    out.ns = fiat_timespec_diff_ns(ts0, ts1);
    out.actual_calls = actual;
    return out;
}

static inline size_t fiat_round_bs(size_t bs, int mode, size_t min_bs, size_t max_bs) {
    size_t step = (mode == FIAT_MODE_LAT) ? 4U : 8U;
    if (bs < min_bs) bs = min_bs;
    if (bs > max_bs) bs = max_bs;
    bs = ((bs + step - 1U) / step) * step;
    if (bs > max_bs) bs = (max_bs / step) * step;
    if (bs < step) bs = step;
    return bs;
}

static inline size_t fiat_calibrate_bs(const fiat_timer_t *t,
                                       const fiat_cand_t *c,
                                       int mode,
                                       uint64_t cyclegoal,
                                       size_t min_bs,
                                       size_t max_bs,
                                       volatile uint64_t *sink) {
    if (cyclegoal == 0) cyclegoal = FIAT_DEFAULT_CYCLEGOAL;
    size_t probe_bs = fiat_round_bs(64, mode, min_bs, max_bs);

    /* Warmup I-cache / branch predictor */
    (void)fiat_run_batch(t, c, probe_bs, mode, sink);

    fiat_batch_sample_t s = fiat_run_batch(t, c, probe_bs, mode, sink);
    for (int p = 0; p < 2; p++) {
        fiat_batch_sample_t sp = fiat_run_batch(t, c, probe_bs, mode, sink);
        if (sp.cycles > 0 && (s.cycles == 0 || sp.cycles < s.cycles)) s = sp;
    }
    while (s.cycles < 1500ULL && probe_bs < max_bs) {
        size_t next_bs = probe_bs * 4U;
        if (next_bs > max_bs) next_bs = max_bs;
        if (next_bs == probe_bs) break;
        probe_bs = fiat_round_bs(next_bs, mode, min_bs, max_bs);
        s = fiat_run_batch(t, c, probe_bs, mode, sink);
        for (int p = 0; p < 2; p++) {
            fiat_batch_sample_t sp = fiat_run_batch(t, c, probe_bs, mode, sink);
            if (sp.cycles > 0 && (s.cycles == 0 || sp.cycles < s.cycles)) s = sp;
        }
    }

    double per_op = (s.cycles > 0) ? ((double)s.cycles / (double)s.actual_calls) : 1.0;
    if (per_op < 0.5) per_op = 0.5;
    size_t bs = fiat_round_bs((size_t)ceil((double)cyclegoal / per_op), mode, min_bs, max_bs);

    /* One refinement check using best of 3 probes so spikes never shrink bs */
    fiat_batch_sample_t s2 = fiat_run_batch(t, c, bs, mode, sink);
    for (int p = 0; p < 2; p++) {
        fiat_batch_sample_t sp = fiat_run_batch(t, c, bs, mode, sink);
        if (sp.cycles > 0 && (s2.cycles == 0 || sp.cycles < s2.cycles)) s2 = sp;
    }
    if (s2.cycles > 0 && ((double)s2.cycles < 0.7 * (double)cyclegoal ||
                          (double)s2.cycles > 1.4 * (double)cyclegoal)) {
        double per_op2 = (double)s2.cycles / (double)s2.actual_calls;
        if (per_op2 >= 0.5) {
            bs = fiat_round_bs((size_t)ceil((double)cyclegoal / per_op2), mode, min_bs, max_bs);
        }
    }
    return bs;
}

static inline uint64_t fiat_rng_step(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

static inline double fiat_sorted_median(const double *a, size_t n) {
    if (n == 0) return 0.0;
    if (n & 1U) return a[n / 2U];
    return 0.5 * (a[n / 2U - 1U] + a[n / 2U]);
}

/*
 * CryptOpt Algorithm 3 (CryptOpt_PLDI23.txt:1839-1874):
 * Randomly interleave `nob` batches (default 31) across all candidates,
 * taking the median of per-op cycle counts.
 */
static inline int fiat_measure_cryptopt(const fiat_timer_t *t,
                                        const fiat_cand_t *cands,
                                        size_t n_cands,
                                        const size_t *bs_per_cand,
                                        size_t nob,
                                        int mode,
                                        uint64_t rng_seed,
                                        fiat_stats_t *out_stats,
                                        volatile uint64_t *sink) {
    if (n_cands == 0 || nob == 0 || nob > FIAT_MAX_NOB) return -1;

    size_t *done = (size_t *)calloc(n_cands, sizeof(size_t));
    size_t *avail = (size_t *)calloc(n_cands, sizeof(size_t));
    double *cy_samples = (double *)calloc(n_cands * nob, sizeof(double));
    double *ns_samples = (double *)calloc(n_cands * nob, sizeof(double));
    double *batch_samples = (double *)calloc(n_cands * nob, sizeof(double));
    if (!done || !avail || !cy_samples || !ns_samples || !batch_samples) {
        free(done);
        free(avail);
        free(cy_samples);
        free(ns_samples);
        free(batch_samples);
        return -1;
    }

    /* Warmup pass across candidates before timed interleaved batches */
    for (size_t c = 0; c < n_cands; c++) {
        (void)fiat_run_batch(t, &cands[c], bs_per_cand[c], mode, sink);
    }

    uint64_t rng = rng_seed ? rng_seed : 0x9e3779b97f4a7c15ULL;
    size_t total_batches = n_cands * nob;
    for (size_t step = 0; step < total_batches; step++) {
        size_t n_avail = 0;
        for (size_t c = 0; c < n_cands; c++) {
            if (done[c] < nob) avail[n_avail++] = c;
        }
        size_t pick = avail[fiat_rng_step(&rng) % n_avail];
        fiat_batch_sample_t s = fiat_run_batch(t, &cands[pick], bs_per_cand[pick], mode, sink);
        size_t idx = pick * nob + done[pick];
        cy_samples[idx] = (double)s.cycles / (double)s.actual_calls;
        ns_samples[idx] = s.ns / (double)s.actual_calls;
        batch_samples[idx] = (double)s.cycles;
        done[pick]++;
    }

    double *tmp_dev = (double *)calloc(nob, sizeof(double));
    for (size_t c = 0; c < n_cands; c++) {
        double *cy = &cy_samples[c * nob];
        double *ns = &ns_samples[c * nob];
        double *bc = &batch_samples[c * nob];
        qsort(cy, nob, sizeof(double), fiat_cmp_double);
        qsort(ns, nob, sizeof(double), fiat_cmp_double);
        qsort(bc, nob, sizeof(double), fiat_cmp_double);

        double med = fiat_sorted_median(cy, nob);
        double sum = 0.0;
        for (size_t i = 0; i < nob; i++) sum += cy[i];
        double mean = sum / (double)nob;
        double var = 0.0;
        for (size_t i = 0; i < nob; i++) {
            double d = cy[i] - mean;
            var += d * d;
            tmp_dev[i] = fabs(cy[i] - med);
        }
        qsort(tmp_dev, nob, sizeof(double), fiat_cmp_double);

        fiat_stats_t st;
        st.median_cycles = med;
        st.min_cycles = cy[0];
        st.max_cycles = cy[nob - 1U];
        st.mean_cycles = mean;
        st.stddev_cycles = (nob > 1U) ? sqrt(var / (double)(nob - 1U)) : 0.0;
        st.p25_cycles = cy[nob / 4U];
        st.p75_cycles = cy[(3U * nob) / 4U];
        st.mad_cycles = fiat_sorted_median(tmp_dev, nob);
        st.median_ns = fiat_sorted_median(ns, nob);
        st.min_ns = ns[0];
        st.median_batch_cycles = fiat_sorted_median(bc, nob);
        st.batch_size = bs_per_cand[c];
        st.nob = nob;
        out_stats[c] = st;
    }

    free(tmp_dev);
    free(done);
    free(avail);
    free(cy_samples);
    free(ns_samples);
    free(batch_samples);
    return 0;
}

/* =========================================================================
 * Callee-saved ABI Probes (SysV x86-64 / AAPCS64)
 * ========================================================================= */
#if defined(__x86_64__)
extern uint64_t fiat_abi_probe_bin(fiat_bin_fn fn, uint64_t *out,
                                   const uint64_t *a, const uint64_t *b);
extern uint64_t fiat_abi_probe_un(fiat_un_fn fn, uint64_t *out, const uint64_t *a);

__asm__(
".text\n"
".p2align 4\n"
".globl fiat_abi_probe_bin\n"
".type fiat_abi_probe_bin, @function\n"
"fiat_abi_probe_bin:\n"
"  pushq %rbx\n"
"  pushq %rbp\n"
"  pushq %r12\n"
"  pushq %r13\n"
"  pushq %r14\n"
"  pushq %r15\n"
"  subq  $24, %rsp\n"
"  movq  %rsp, (%rsp)\n"
"  movq  %rdi, %rax\n"
"  movq  %rsi, %rdi\n"
"  movq  %rdx, %rsi\n"
"  movq  %rcx, %rdx\n"
"  movabsq $0x1111111111111111, %rbx\n"
"  movabsq $0x2222222222222222, %rbp\n"
"  movabsq $0x3333333333333333, %r12\n"
"  movabsq $0x4444444444444444, %r13\n"
"  movabsq $0x5555555555555555, %r14\n"
"  movabsq $0x6666666666666666, %r15\n"
"  callq *%rax\n"
"  xorl  %eax, %eax\n"
"  movabsq $0x1111111111111111, %rcx\n"
"  cmpq  %rcx, %rbx\n"
"  je    1f\n"
"  orl   $1, %eax\n"
"1:\n"
"  movabsq $0x2222222222222222, %rcx\n"
"  cmpq  %rcx, %rbp\n"
"  je    2f\n"
"  orl   $2, %eax\n"
"2:\n"
"  movabsq $0x3333333333333333, %rcx\n"
"  cmpq  %rcx, %r12\n"
"  je    3f\n"
"  orl   $4, %eax\n"
"3:\n"
"  movabsq $0x4444444444444444, %rcx\n"
"  cmpq  %rcx, %r13\n"
"  je    4f\n"
"  orl   $8, %eax\n"
"4:\n"
"  movabsq $0x5555555555555555, %rcx\n"
"  cmpq  %rcx, %r14\n"
"  je    5f\n"
"  orl   $16, %eax\n"
"5:\n"
"  movabsq $0x6666666666666666, %rcx\n"
"  cmpq  %rcx, %r15\n"
"  je    6f\n"
"  orl   $32, %eax\n"
"6:\n"
"  cmpq  (%rsp), %rsp\n"
"  je    7f\n"
"  orl   $64, %eax\n"
"  movq  (%rsp), %rsp\n"
"7:\n"
"  addq  $24, %rsp\n"
"  popq  %r15\n"
"  popq  %r14\n"
"  popq  %r13\n"
"  popq  %r12\n"
"  popq  %rbp\n"
"  popq  %rbx\n"
"  retq\n"
".size fiat_abi_probe_bin, .-fiat_abi_probe_bin\n"
"\n"
".p2align 4\n"
".globl fiat_abi_probe_un\n"
".type fiat_abi_probe_un, @function\n"
"fiat_abi_probe_un:\n"
"  pushq %rbx\n"
"  pushq %rbp\n"
"  pushq %r12\n"
"  pushq %r13\n"
"  pushq %r14\n"
"  pushq %r15\n"
"  subq  $24, %rsp\n"
"  movq  %rsp, (%rsp)\n"
"  movq  %rdi, %rax\n"
"  movq  %rsi, %rdi\n"
"  movq  %rdx, %rsi\n"
"  movabsq $0x1111111111111111, %rbx\n"
"  movabsq $0x2222222222222222, %rbp\n"
"  movabsq $0x3333333333333333, %r12\n"
"  movabsq $0x4444444444444444, %r13\n"
"  movabsq $0x5555555555555555, %r14\n"
"  movabsq $0x6666666666666666, %r15\n"
"  callq *%rax\n"
"  xorl  %eax, %eax\n"
"  movabsq $0x1111111111111111, %rcx\n"
"  cmpq  %rcx, %rbx\n"
"  je    11f\n"
"  orl   $1, %eax\n"
"11:\n"
"  movabsq $0x2222222222222222, %rcx\n"
"  cmpq  %rcx, %rbp\n"
"  je    12f\n"
"  orl   $2, %eax\n"
"12:\n"
"  movabsq $0x3333333333333333, %rcx\n"
"  cmpq  %rcx, %r12\n"
"  je    13f\n"
"  orl   $4, %eax\n"
"13:\n"
"  movabsq $0x4444444444444444, %rcx\n"
"  cmpq  %rcx, %r13\n"
"  je    14f\n"
"  orl   $8, %eax\n"
"14:\n"
"  movabsq $0x5555555555555555, %rcx\n"
"  cmpq  %rcx, %r14\n"
"  je    15f\n"
"  orl   $16, %eax\n"
"15:\n"
"  movabsq $0x6666666666666666, %rcx\n"
"  cmpq  %rcx, %r15\n"
"  je    16f\n"
"  orl   $32, %eax\n"
"16:\n"
"  cmpq  (%rsp), %rsp\n"
"  je    17f\n"
"  orl   $64, %eax\n"
"  movq  (%rsp), %rsp\n"
"17:\n"
"  addq  $24, %rsp\n"
"  popq  %r15\n"
"  popq  %r14\n"
"  popq  %r13\n"
"  popq  %r12\n"
"  popq  %rbp\n"
"  popq  %rbx\n"
"  retq\n"
".size fiat_abi_probe_un, .-fiat_abi_probe_un\n"
".previous\n"
);
#elif defined(__aarch64__)
extern uint64_t fiat_abi_probe_bin(fiat_bin_fn fn, uint64_t *out,
                                   const uint64_t *a, const uint64_t *b);
extern uint64_t fiat_abi_probe_un(fiat_un_fn fn, uint64_t *out, const uint64_t *a);

__asm__(
".text\n"
".p2align 4\n"
".globl fiat_abi_probe_bin\n"
".type fiat_abi_probe_bin, %function\n"
"fiat_abi_probe_bin:\n"
"  stp x29, x30, [sp, #-112]!\n"
"  mov x29, sp\n"
"  stp x19, x20, [sp, #16]\n"
"  stp x21, x22, [sp, #32]\n"
"  stp x23, x24, [sp, #48]\n"
"  stp x25, x26, [sp, #64]\n"
"  stp x27, x28, [sp, #80]\n"
"  mov x9, sp\n"
"  str x9, [sp, #96]\n"
"  mov x9, x0\n"
"  mov x0, x1\n"
"  mov x1, x2\n"
"  mov x2, x3\n"
"  movz x19, #0x111\n"
"  movz x20, #0x222\n"
"  movz x21, #0x333\n"
"  movz x22, #0x444\n"
"  movz x23, #0x555\n"
"  movz x24, #0x666\n"
"  movz x25, #0x777\n"
"  movz x26, #0x888\n"
"  movz x27, #0x999\n"
"  movz x28, #0xaaa\n"
"  blr x9\n"
"  mov x10, #0\n"
"  cmp x19, #0x111\n"
"  b.eq 1f\n"
"  orr x10, x10, #1\n"
"1: cmp x20, #0x222\n"
"  b.eq 2f\n"
"  orr x10, x10, #2\n"
"2: cmp x21, #0x333\n"
"  b.eq 3f\n"
"  orr x10, x10, #4\n"
"3: cmp x22, #0x444\n"
"  b.eq 4f\n"
"  orr x10, x10, #8\n"
"4: cmp x23, #0x555\n"
"  b.eq 5f\n"
"  orr x10, x10, #16\n"
"5: cmp x24, #0x666\n"
"  b.eq 6f\n"
"  orr x10, x10, #32\n"
"6: cmp x25, #0x777\n"
"  b.eq 7f\n"
"  orr x10, x10, #64\n"
"7: cmp x26, #0x888\n"
"  b.eq 8f\n"
"  orr x10, x10, #128\n"
"8: cmp x27, #0x999\n"
"  b.eq 9f\n"
"  orr x10, x10, #256\n"
"9: cmp x28, #0xaaa\n"
"  b.eq 10f\n"
"  orr x10, x10, #512\n"
"10: mov x11, sp\n"
"  cmp x11, x29\n"
"  b.eq 11f\n"
"  orr x10, x10, #1024\n"
"  mov sp, x29\n"
"11: mov x0, x10\n"
"  ldp x19, x20, [sp, #16]\n"
"  ldp x21, x22, [sp, #32]\n"
"  ldp x23, x24, [sp, #48]\n"
"  ldp x25, x26, [sp, #64]\n"
"  ldp x27, x28, [sp, #80]\n"
"  ldp x29, x30, [sp], #112\n"
"  ret\n"
".size fiat_abi_probe_bin, .-fiat_abi_probe_bin\n"
"\n"
".p2align 4\n"
".globl fiat_abi_probe_un\n"
".type fiat_abi_probe_un, %function\n"
"fiat_abi_probe_un:\n"
"  stp x29, x30, [sp, #-112]!\n"
"  mov x29, sp\n"
"  stp x19, x20, [sp, #16]\n"
"  stp x21, x22, [sp, #32]\n"
"  stp x23, x24, [sp, #48]\n"
"  stp x25, x26, [sp, #64]\n"
"  stp x27, x28, [sp, #80]\n"
"  mov x9, x0\n"
"  mov x0, x1\n"
"  mov x1, x2\n"
"  movz x19, #0x111\n"
"  movz x20, #0x222\n"
"  movz x21, #0x333\n"
"  movz x22, #0x444\n"
"  movz x23, #0x555\n"
"  movz x24, #0x666\n"
"  movz x25, #0x777\n"
"  movz x26, #0x888\n"
"  movz x27, #0x999\n"
"  movz x28, #0xaaa\n"
"  blr x9\n"
"  mov x10, #0\n"
"  cmp x19, #0x111\n"
"  b.eq 21f\n"
"  orr x10, x10, #1\n"
"21: cmp x20, #0x222\n"
"  b.eq 22f\n"
"  orr x10, x10, #2\n"
"22: cmp x21, #0x333\n"
"  b.eq 23f\n"
"  orr x10, x10, #4\n"
"23: cmp x22, #0x444\n"
"  b.eq 24f\n"
"  orr x10, x10, #8\n"
"24: cmp x23, #0x555\n"
"  b.eq 25f\n"
"  orr x10, x10, #16\n"
"25: cmp x24, #0x666\n"
"  b.eq 26f\n"
"  orr x10, x10, #32\n"
"26: cmp x25, #0x777\n"
"  b.eq 27f\n"
"  orr x10, x10, #64\n"
"27: cmp x26, #0x888\n"
"  b.eq 28f\n"
"  orr x10, x10, #128\n"
"28: cmp x27, #0x999\n"
"  b.eq 29f\n"
"  orr x10, x10, #256\n"
"29: cmp x28, #0xaaa\n"
"  b.eq 30f\n"
"  orr x10, x10, #512\n"
"30: mov x11, sp\n"
"  cmp x11, x29\n"
"  b.eq 31f\n"
"  orr x10, x10, #1024\n"
"  mov sp, x29\n"
"31: mov x0, x10\n"
"  ldp x19, x20, [sp, #16]\n"
"  ldp x21, x22, [sp, #32]\n"
"  ldp x23, x24, [sp, #48]\n"
"  ldp x25, x26, [sp, #64]\n"
"  ldp x27, x28, [sp, #80]\n"
"  ldp x29, x30, [sp], #112\n"
"  ret\n"
".size fiat_abi_probe_un, .-fiat_abi_probe_un\n"
".previous\n"
);
#else
static inline uint64_t fiat_abi_probe_bin(fiat_bin_fn fn, uint64_t *out,
                                          const uint64_t *a, const uint64_t *b) {
    fn(out, a, b);
    return 0;
}
static inline uint64_t fiat_abi_probe_un(fiat_un_fn fn, uint64_t *out, const uint64_t *a) {
    fn(out, a);
    return 0;
}
#endif

#endif /* FIAT_MEASURE_H */
