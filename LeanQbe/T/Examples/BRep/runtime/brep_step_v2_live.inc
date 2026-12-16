/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Phase 6 Wave P6-3 — Live End-to-End Verified STEP v2 Producer & Validator Bridge
 * (`NativeBRepStepExport` v2 + `NativeBRepStepVerify --strict`, <= std3, 0 sorry).
 *
 * Included directly inside `brep_exact_core.c` right after `step_fit_circle_3d`:
 *   1. Strict ISO 10303-21:2002 REAL formatter (`brep_fmt_step_real`): ALWAYS emits
 *      a decimal point `.`, uppercase `E`, normalizes `-0.0` -> `0.`, rejects NaN/Inf.
 *   2. Live verified x86-64 `NativeBRepStepExport` v2 producer fast-path for eligible
 *      watertight planar/polyhedral shells (AP214 Ed.3 `flags=0` & AP242 `flags=1`),
 *      using exact GCD-reduced integer-micron edge/plane frames for zero angular drift.
 *   3. Hardened C11 ISO 10303-21:2002 AP214 Ed.3 / AP242 in-memory emitter for curved
 *      quadric, hyperboloid (`SURFACE_OF_REVOLUTION`), irrational, and sub-micron shells
 *      (emitting one `MANIFOLD_SOLID_BREP` per closed sheet; `BREP_WITH_VOIDS` hollow
 *      cavities with AIC 514 `WR5` `ORIENTED_CLOSED_SHELL .F.` are emitted by
 *      `brep_minkowski_export_step_{ap214,ap242}`) — 100% strict Part 21:2002 REAL &
 *      ASCII-sorted complex entity conformance.
 *   4. Mandatory in-memory & on-disk self-verification via live verified x86-64
 *      `NativeBRepStepVerify --strict` (`flags=1`), failing closed on any conformance error,
 *      with graceful weak-link fallback when external callers omit `step_verify.o`.
 */
#ifndef BREP_STEP_V2_LIVE_INC
#define BREP_STEP_V2_LIVE_INC

/* ============================================================================
 * 1. Global Thread-Safe Telemetry & Weak/Strong x86-64 Availability Probes
 * ============================================================================ */

static u64 g_step_export_v2_x64_calls = 0ULL;
static u64 g_step_verify_x64_calls = 0ULL;
static u64 g_step_atomic_seq = 0ULL;

static inline bool step_v2_export_x64_linked(void) {
#if defined(BREP_LINK_VERIFIED_X64_STEP_V2) || defined(BREP_LINK_VERIFIED_STEP_X64)
    return true;
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    return (leanqbe_brep_step_validate_verts_edges != NULL &&
            leanqbe_brep_step_validate_topo != NULL &&
            leanqbe_brep_step_validate_loops != NULL &&
            leanqbe_brep_step_export_canonical != NULL);
#else
    return false;
#endif
}

static inline bool step_v2_verify_x64_linked(void) {
#if defined(BREP_LINK_VERIFIED_X64_STEP_V2) || defined(BREP_LINK_VERIFIED_STEP_VERIFY_X64)
    return true;
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    return (leanqbe_brep_step_verify_bytes != NULL);
#else
    return false;
#endif
}

bool brep_step_v2_export_x64_available(void) {
    return step_v2_export_x64_linked();
}

bool brep_step_v2_verify_x64_available(void) {
    return step_v2_verify_x64_linked();
}

void brep_step_v2_global_stats(u64 *export_v2_calls, u64 *verify_x64_calls) {
    if (export_v2_calls) {
        *export_v2_calls = __atomic_load_n(&g_step_export_v2_x64_calls, __ATOMIC_RELAXED);
    }
    if (verify_x64_calls) {
        *verify_x64_calls = __atomic_load_n(&g_step_verify_x64_calls, __ATOMIC_RELAXED);
    }
}

void brep_step_v2_global_stats_reset(void) {
    __atomic_store_n(&g_step_export_v2_x64_calls, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_step_verify_x64_calls, 0ULL, __ATOMIC_RELAXED);
}

static inline void step_v2_stat_export(BrepCtx *ctx, u32 fn_id) {
    __atomic_fetch_add(&g_step_export_v2_x64_calls, 1ULL, __ATOMIC_RELAXED);
    if (ctx) brep_x64_stats_record(ctx, fn_id, BREP_X64_MOD_STEP_EXPORT_V2);
}

static inline void step_v2_stat_verify(BrepCtx *ctx) {
    __atomic_fetch_add(&g_step_verify_x64_calls, 1ULL, __ATOMIC_RELAXED);
    if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_STEP_VERIFY_BYTES, BREP_X64_MOD_STEP_VERIFY);
}

/* ============================================================================
 * 2. Strict ISO 10303-21:2002 REAL Formatter & Growable In-Memory Byte Buffer
 * ============================================================================ */

bool brep_fmt_step_real(char *buf, size_t n, double v) {
    if (!buf || n < 3u) return false;
    if (!isfinite(v)) {
        buf[0] = '0';
        buf[1] = '.';
        buf[2] = '\0';
        return false;
    }
    if (v == 0.0) {
        buf[0] = '0';
        buf[1] = '.';
        buf[2] = '\0';
        return true;
    }
    char tmp[64];
    int r = snprintf(tmp, sizeof(tmp), "%.17g", v);
    if (r <= 0 || (size_t)r >= sizeof(tmp)) {
        buf[0] = '0';
        buf[1] = '.';
        buf[2] = '\0';
        return false;
    }
    size_t len = (size_t)r;
    size_t e_idx = len;
    bool has_dot = false;
    for (size_t i = 0u; i < len; i++) {
        if (tmp[i] == ',') tmp[i] = '.';
        if (tmp[i] == 'e') tmp[i] = 'E';
        if (tmp[i] == 'E' && e_idx == len) e_idx = i;
        if (tmp[i] == '.') has_dot = true;
    }
    size_t needed = len + (has_dot ? 0u : 1u);
    if (needed + 1u > n) {
        buf[0] = '0';
        buf[1] = '.';
        buf[2] = '\0';
        return false;
    }
    size_t out = 0u;
    for (size_t i = 0u; i < len; i++) {
        if (!has_dot && i == e_idx) buf[out++] = '.';
        buf[out++] = tmp[i];
    }
    if (!has_dot && e_idx == len) buf[out++] = '.';
    buf[out] = '\0';
    return true;
}

typedef struct {
    u8    *data;
    size_t len;
    size_t cap;
    bool   oom;
} StepByteBuf;

static void step_bb_init(StepByteBuf *b, size_t init_cap) {
    memset(b, 0, sizeof(*b));
    if (init_cap < 4096u) init_cap = 4096u;
    b->data = (u8 *)malloc(init_cap);
    if (!b->data) {
        b->oom = true;
        return;
    }
    b->cap = init_cap;
    b->data[0] = '\0';
}

static void step_bb_free(StepByteBuf *b) {
    free(b->data);
    memset(b, 0, sizeof(*b));
}

static bool step_bb_reserve(StepByteBuf *b, size_t extra) {
    if (b->oom) return false;
    if (extra > SIZE_MAX - b->len - 1u) {
        b->oom = true;
        return false;
    }
    size_t need = b->len + extra + 1u;
    if (need <= b->cap) return true;
    size_t ncap = b->cap ? b->cap : 4096u;
    while (ncap < need) {
        if (ncap > SIZE_MAX / 2u) {
            ncap = need;
            break;
        }
        ncap *= 2u;
    }
    u8 *nd = (u8 *)realloc(b->data, ncap);
    if (!nd) {
        b->oom = true;
        return false;
    }
    b->data = nd;
    b->cap = ncap;
    return true;
}

static bool step_bb_append_mem(StepByteBuf *b, const char *s, size_t n) {
    if (!step_bb_reserve(b, n)) return false;
    if (n > 0u) memcpy(b->data + b->len, s, n);
    b->len += n;
    b->data[b->len] = '\0';
    return true;
}

static bool step_bb_append_str(StepByteBuf *b, const char *s) {
    return step_bb_append_mem(b, s, strlen(s));
}

static bool step_bb_append_u32(StepByteBuf *b, u32 v) {
    char tmp[16];
    int n = snprintf(tmp, sizeof(tmp), "%u", v);
    if (n <= 0) {
        b->oom = true;
        return false;
    }
    return step_bb_append_mem(b, tmp, (size_t)n);
}

static bool step_bb_append_real(StepByteBuf *b, double v) {
    char tmp[64];
    if (!brep_fmt_step_real(tmp, sizeof(tmp), v)) return false;
    return step_bb_append_str(b, tmp);
}

static bool step_bb_append_pt3(StepByteBuf *b, u32 id, const char *lbl,
                               double x, double y, double z) {
    char hdr[96];
    int n = snprintf(hdr, sizeof(hdr), "#%u=CARTESIAN_POINT('%s',(", id, lbl ? lbl : "");
    if (n <= 0 || (size_t)n >= sizeof(hdr)) return false;
    return step_bb_append_mem(b, hdr, (size_t)n) &&
           step_bb_append_real(b, x) && step_bb_append_mem(b, ",", 1u) &&
           step_bb_append_real(b, y) && step_bb_append_mem(b, ",", 1u) &&
           step_bb_append_real(b, z) && step_bb_append_mem(b, "));\n", 4u);
}

static bool step_bb_append_dir3(StepByteBuf *b, u32 id, double x, double y, double z) {
    if (!isfinite(x) || !isfinite(y) || !isfinite(z)) return false;
    if (x == 0.0 && y == 0.0 && z == 0.0) return false;
    char hdr[64];
    int n = snprintf(hdr, sizeof(hdr), "#%u=DIRECTION('',(", id);
    if (n <= 0 || (size_t)n >= sizeof(hdr)) return false;
    return step_bb_append_mem(b, hdr, (size_t)n) &&
           step_bb_append_real(b, x) && step_bb_append_mem(b, ",", 1u) &&
           step_bb_append_real(b, y) && step_bb_append_mem(b, ",", 1u) &&
           step_bb_append_real(b, z) && step_bb_append_mem(b, "));\n", 4u);
}

static void step_sanitize_str(const char *src, const char *fallback, char *dst, size_t sz) {
    if (!dst || sz == 0u) return;
    const char *s = (src && src[0] != '\0') ? src : fallback;
    size_t ni = 0u;
    for (size_t k = 0u; s[k] != '\0' && ni + 1u < sz; k++) {
        unsigned char ch = (unsigned char)s[k];
        if (ch < 32u || ch > 126u || ch == '\'' || ch == '\\') dst[ni++] = '_';
        else dst[ni++] = (char)ch;
    }
    dst[ni] = '\0';
    if (ni == 0u && fallback) {
        snprintf(dst, sz, "%s", fallback);
    }
}

static inline unsigned long step_get_pid_ul(void) {
#if defined(_WIN32)
    return (unsigned long)_getpid();
#else
    return (unsigned long)getpid();
#endif
}

bool brep_step_make_temp_path(const char *path, char *out, size_t out_sz) {
    if (!path || path[0] == '\0' || !out || out_sz < 16u) return false;
    if (strncmp(path, "/dev/", 5u) == 0) return false;
    u64 seq = __atomic_fetch_add(&g_step_atomic_seq, 1ULL, __ATOMIC_RELAXED) + 1ULL;
    unsigned long pid = step_get_pid_ul();
    int wn = snprintf(out, out_sz, "%s.tmp.%lu.%llu", path, pid, (unsigned long long)seq);
    return (wn > 0 && (size_t)wn < out_sz);
}

static u64 step_write_file_atomic(const char *path, const u8 *buf, size_t len) {
    if (!path || !buf || len == 0u) return BREP_ERR_DEGENERATE;
    /* Use atomic same-directory temp + rename unless writing to a /dev/ pseudo-device. */
    if (strncmp(path, "/dev/", 5u) != 0) {
        size_t tlen = strlen(path) + 64u;
        char *tmp_path = (char *)malloc(tlen);
        if (tmp_path) {
            if (brep_step_make_temp_path(path, tmp_path, tlen)) {
                FILE *tf = fopen(tmp_path, "wb");
                if (tf) {
                    bool wok = (fwrite(buf, 1u, len, tf) == len) && (ferror(tf) == 0);
                    if (fclose(tf) != 0) wok = false;
                    if (wok && rename(tmp_path, path) == 0) {
                        free(tmp_path);
                        return BREP_OK;
                    }
                    remove(tmp_path);
                    free(tmp_path);
                    return BREP_ERR_OOM;
                }
            }
            free(tmp_path);
        }
    }
    FILE *fp = fopen(path, "wb");
    if (!fp) return BREP_ERR_OOM;
    bool wok = (fwrite(buf, 1u, len, fp) == len) && (ferror(fp) == 0);
    if (fclose(fp) != 0) wok = false;
    return wok ? BREP_OK : BREP_ERR_OOM;
}

/* ============================================================================
 * 3. Live Verified x86-64 `NativeBRepStepVerify` Entrypoints (In-Memory & Disk)
 * ============================================================================ */

u64 brep_verify_step_bytes_x64(BrepCtx *ctx, const u8 *buf, size_t len,
                               u64 strict_flags, BrepStepVerifyReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (!buf || len < 40u || len > (size_t)BREP_STEPV_MAX_LEN) {
        if (rep) {
            rep->ok = false;
            rep->x64_verified = 0u;
            rep->x64_err_code = 1ULL;
            snprintf(rep->fail_reason, sizeof(rep->fail_reason),
                     "STEP buffer invalid length (%zu bytes)", len);
        }
        return BREP_ERR_CERT_FAIL;
    }

#if defined(BREP_STEP_VERIFY_LINK_ATTR)
    if (step_v2_verify_x64_linked()) {
        u64 max_slots = (u64)(len / 12u) + 1024ULL;
        if (max_slots < 8192ULL) max_slots = 8192ULL;
        if (max_slots > BREP_STEPV_MAX_SLOTS) max_slots = BREP_STEPV_MAX_SLOTS;

        u64 rc = BREP_ERR_CAPACITY;
        u64 err = 0ULL;
        while (rc == BREP_ERR_CAPACITY && max_slots <= BREP_STEPV_MAX_SLOTS) {
            BrepStepVSlot *slots = (BrepStepVSlot *)calloc((size_t)max_slots,
                                                           sizeof(BrepStepVSlot));
            if (!slots) {
                if (rep) {
                    rep->ok = false;
                    rep->x64_verified = 0u;
                    snprintf(rep->fail_reason, sizeof(rep->fail_reason),
                             "OOM allocating %llu NativeBRepStepVerify slots",
                             (unsigned long long)max_slots);
                }
                return BREP_ERR_OOM;
            }
            BrepStepVerifyDesc d;
            d.buf = buf;
            d.len = (u64)len;
            d.slots = slots;
            d.max_slots = max_slots;
            d.flags = strict_flags;
            d.err_code = 0ULL;
            step_v2_stat_verify(ctx);
            rc = leanqbe_brep_step_verify_bytes(&d);
            err = d.err_code;
            free(slots);
            if (rc == BREP_ERR_CAPACITY) {
                u64 next = (err >= max_slots) ? (err + 1024ULL) : (max_slots * 2ULL);
                if (next > BREP_STEPV_MAX_SLOTS) next = BREP_STEPV_MAX_SLOTS;
                if (next <= max_slots) break;
                max_slots = next;
            }
        }
        bool ok = (rc == BREP_OK && err == 0ULL);
        if (rep) {
            rep->ok = ok;
            rep->x64_verified = ok ? 1u : 0u;
            rep->x64_err_code = err;
            if (!ok) {
                snprintf(rep->fail_reason, sizeof(rep->fail_reason),
                         "NativeBRepStepVerify (flags=%llu) rejected STEP: rc=%llu err=%llu",
                         (unsigned long long)strict_flags,
                         (unsigned long long)rc,
                         (unsigned long long)err);
            }
        }
        return ok ? BREP_OK : ((rc == BREP_ERR_CAPACITY) ? BREP_ERR_CAPACITY : BREP_ERR_CERT_FAIL);
    }
#endif

    (void)ctx;
    (void)strict_flags;
    /* Graceful fallback when `verified_brep_step_verify_x64.o` is not linked:
     * trim trailing ASCII whitespace (CRLF / LF / spaces) before checking END-ISO-10303-21;. */
    size_t trim_end = len;
    while (trim_end > 0u &&
           (buf[trim_end - 1u] == '\n' || buf[trim_end - 1u] == '\r' ||
            buf[trim_end - 1u] == ' '  || buf[trim_end - 1u] == '\t')) {
        trim_end--;
    }
    bool env_ok = (trim_end >= 40u &&
                   memcmp(buf, "ISO-10303-21;", 13u) == 0 &&
                   memcmp(buf + trim_end - 17u, "END-ISO-10303-21;", 17u) == 0);
    if (rep) {
        rep->ok = env_ok;
        rep->x64_verified = 0u;
        rep->x64_err_code = env_ok ? 0ULL : 2ULL;
        if (!env_ok) {
            snprintf(rep->fail_reason, sizeof(rep->fail_reason),
                     "STEP envelope check failed (step_verify x64 not linked)");
        }
    }
    return env_ok ? BREP_OK : BREP_ERR_CERT_FAIL;
}

static u64 step_read_entire_file(const char *path, u8 **out_buf, size_t *out_len) {
    *out_buf = NULL;
    *out_len = 0u;
    FILE *fp = fopen(path, "rb");
    if (!fp) return BREP_ERR_CERT_FAIL;
    if (fseek(fp, 0, SEEK_END) != 0) {
        fclose(fp);
        return BREP_ERR_OOM;
    }
    long sz = ftell(fp);
    if (sz < 0 || (u64)sz > BREP_STEPV_MAX_LEN) {
        fclose(fp);
        return BREP_ERR_CERT_FAIL;
    }
    if (fseek(fp, 0, SEEK_SET) != 0) {
        fclose(fp);
        return BREP_ERR_OOM;
    }
    u8 *buf = (u8 *)malloc((size_t)sz + 1u);
    if (!buf) {
        fclose(fp);
        return BREP_ERR_OOM;
    }
    size_t nread = (sz > 0) ? fread(buf, 1u, (size_t)sz, fp) : 0u;
    int ferr = ferror(fp);
    fclose(fp);
    if (ferr != 0 || nread != (size_t)sz) {
        free(buf);
        return BREP_ERR_OOM;
    }
    buf[nread] = 0u;
    *out_buf = buf;
    *out_len = nread;
    return BREP_OK;
}

u64 brep_verify_step_file_x64(BrepCtx *ctx, const char *path,
                              u64 strict_flags, BrepStepVerifyReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (!path || path[0] == '\0') {
        if (rep) snprintf(rep->fail_reason, sizeof(rep->fail_reason), "Null or empty STEP path");
        return BREP_ERR_CERT_FAIL;
    }
    if (!step_v2_verify_x64_linked()) {
        BrepStepVerifyReport tmp;
        BrepStepVerifyReport *dst = rep ? rep : &tmp;
        return brep_verify_step_watertight(path, NULL, dst);
    }
    u8 *buf = NULL;
    size_t len = 0u;
    u64 rrc = step_read_entire_file(path, &buf, &len);
    if (rrc != BREP_OK) {
        if (rep) {
            rep->ok = false;
            rep->x64_err_code = 1ULL;
            snprintf(rep->fail_reason, sizeof(rep->fail_reason),
                     "Could not read STEP file %s", path);
        }
        return rrc;
    }
    u64 vrc = brep_verify_step_bytes_x64(ctx, buf, len, strict_flags, rep);
    free(buf);
    return vrc;
}

/* ============================================================================
 * 4. Live Verified x86-64 `NativeBRepStepExport` v2 Producer Path
 * ============================================================================ */

#if defined(BREP_STEP_EXPORT_LINK_ATTR)
static bool step_f64_exact_um(double v, i64 *out_um) {
    if (!isfinite(v) || fabs(v) > 1e9) return false;
    double scaled = v * 1e6;
    double r = round(scaled);
    if (fabs(scaled - r) > 1e-3) return false; /* > 1e-9 mm deviation -> use %.17g path */
    *out_um = (i64)llround(r);
    return true;
}

static bool step_vec3_scale_exact_um(const double v[3], i64 out_um[3]) {
    if (!isfinite(v[0]) || !isfinite(v[1]) || !isfinite(v[2])) return false;
    double nrm = sqrt(v[0]*v[0] + v[1]*v[1] + v[2]*v[2]);
    if (!(nrm > 1e-30)) return false;
    /* Try unit vector first (handles axis-aligned & rational-norm vectors cleanly). */
    double ux[3] = { v[0] / nrm, v[1] / nrm, v[2] / nrm };
    if (step_f64_exact_um(ux[0], &out_um[0]) &&
        step_f64_exact_um(ux[1], &out_um[1]) &&
        step_f64_exact_um(ux[2], &out_um[2]) &&
        (out_um[0] != 0 || out_um[1] != 0 || out_um[2] != 0)) {
        return true;
    }
    /* Otherwise try raw vector directly (exact for integer/decimal normals like (1,2,0)). */
    double maxc = fmax(fabs(v[0]), fmax(fabs(v[1]), fabs(v[2])));
    double sc = (maxc > 1e6) ? (1.0 / maxc) : ((maxc < 1e-3) ? (1.0 / maxc) : 1.0);
    if (step_f64_exact_um(v[0] * sc, &out_um[0]) &&
        step_f64_exact_um(v[1] * sc, &out_um[1]) &&
        step_f64_exact_um(v[2] * sc, &out_um[2]) &&
        (out_um[0] != 0 || out_um[1] != 0 || out_um[2] != 0)) {
        return true;
    }
    return false;
}

static void step_reduce_dir_um(i64 dx, i64 dy, i64 dz, i64 out[3]) {
    u64 ax = (dx < 0) ? (0ULL - (u64)dx) : (u64)dx;
    u64 ay = (dy < 0) ? (0ULL - (u64)dy) : (u64)dy;
    u64 az = (dz < 0) ? (0ULL - (u64)dz) : (u64)dz;
    u64 g = gcd_u64(ax, gcd_u64(ay, az));
    if (g > 1ULL) {
        dx /= (i64)g;
        dy /= (i64)g;
        dz /= (i64)g;
    }
    u64 mx = (dx < 0 ? (0ULL - (u64)dx) : (u64)dx);
    u64 my = (dy < 0 ? (0ULL - (u64)dy) : (u64)dy);
    u64 mz = (dz < 0 ? (0ULL - (u64)dz) : (u64)dz);
    u64 mmax = mx > my ? mx : my;
    if (mz > mmax) mmax = mz;
    if (mmax > 0ULL && mmax <= 1000000ULL) {
        u64 mult = 1000000ULL / mmax;
        if (mult == 0ULL) mult = 1ULL;
        dx *= (i64)mult;
        dy *= (i64)mult;
        dz *= (i64)mult;
    }
    out[0] = dx;
    out[1] = dy;
    out[2] = dz;
}
#endif

/* Attempt live verified x86-64 `NativeBRepStepExport` v2 emission into `*out_buf`.
 * Returns:
 *   BREP_OK             -> `*out_buf[0..*out_len)` holds verified STEP v2 bytes.
 *   BREP_ERR_UNSUPPORTED -> shell outside v2 planar/micron subset (caller uses hardened C11).
 *   BREP_ERR_CERT_FAIL / BREP_ERR_OOM -> hard error (fail closed). */
static u64 step_v2_try_export_x64(BrepCtx *ctx, const BrepShell *sh, u64 flags,
                                  u8 **out_buf, size_t *out_len) {
    *out_buf = NULL;
    *out_len = 0u;
#if !defined(BREP_STEP_EXPORT_LINK_ATTR)
    (void)ctx; (void)sh; (void)flags;
    return BREP_ERR_UNSUPPORTED;
#else
    if (!step_v2_export_x64_linked()) return BREP_ERR_UNSUPPORTED;
    if (!sh || sh->n_gverts == 0u || sh->n_gcurves == 0u ||
        sh->n_hes == 0u || sh->n_faces == 0u || sh->n_sheets == 0u) {
        return BREP_ERR_UNSUPPORTED;
    }
    if (sh->n_gverts > 200000u || sh->n_gcurves > 200000u ||
        sh->n_hes > 400000u || sh->n_faces > 200000u || sh->n_sheets > 10000u) {
        return BREP_ERR_UNSUPPORTED;
    }

    /* Check sheet preconditions: skip cavity sheets (handled as BREP_WITH_VOIDS by
     * brep_minkowski_export_step_{ap214,ap242}) and require >= 1 face per sheet. */
    u32 *sheet_fcnt = (u32 *)calloc(sh->n_sheets, sizeof(u32));
    if (!sheet_fcnt) return BREP_ERR_OOM;
    for (u32 s = 0u; s < sh->n_sheets; s++) {
        if (sh->sheets[s].is_cavity) {
            free(sheet_fcnt);
            return BREP_ERR_UNSUPPORTED;
        }
    }
    for (u32 fi = 0u; fi < sh->n_faces; fi++) {
        const BrepFace *f = &sh->faces[fi];
        if (f->surf_id >= sh->n_surfs || f->sheet_id >= sh->n_sheets ||
            sh->surfs[f->surf_id].kind != BREP_SURF_PLANE) {
            free(sheet_fcnt);
            return BREP_ERR_UNSUPPORTED;
        }
        sheet_fcnt[f->sheet_id]++;
    }
    for (u32 s = 0u; s < sh->n_sheets; s++) {
        if (sheet_fcnt[s] == 0u) {
            free(sheet_fcnt);
            return BREP_ERR_UNSUPPORTED;
        }
    }
    free(sheet_fcnt);

    /* All curves must be non-pole straight LINE segments */
    for (u32 i = 0u; i < sh->n_gcurves; i++) {
        const BrepGeomCurve *gc = &sh->gcurves[i];
        if (gc->is_pole || gc->n_pts > 2u ||
            gc->v_start >= sh->n_gverts || gc->v_end >= sh->n_gverts ||
            gc->v_start == gc->v_end) {
            return BREP_ERR_UNSUPPORTED;
        }
    }

    BrepStepVert *verts = (BrepStepVert *)calloc(sh->n_gverts, sizeof(BrepStepVert));
    BrepStepEdge *edges = (BrepStepEdge *)calloc(sh->n_gcurves, sizeof(BrepStepEdge));
    BrepStepFace *faces = (BrepStepFace *)calloc(sh->n_faces, sizeof(BrepStepFace));
    u32 he_cap = sh->n_hes + 16u;
    u32 lp_cap = sh->n_faces * 2u + 16u;
    BrepStepHe   *hes   = (BrepStepHe *)calloc(he_cap, sizeof(BrepStepHe));
    BrepStepLoop *loops = (BrepStepLoop *)calloc(lp_cap, sizeof(BrepStepLoop));
    u8 *he_vis = (u8 *)calloc(sh->n_hes, 1u);
    if (!verts || !edges || !faces || !hes || !loops || !he_vis) {
        free(verts); free(edges); free(faces); free(hes); free(loops); free(he_vis);
        return BREP_ERR_OOM;
    }

    u64 ret = BREP_ERR_UNSUPPORTED;
    /* 1. Exact micron vertex quantization */
    for (u32 i = 0u; i < sh->n_gverts; i++) {
        i64 x_um = 0, y_um = 0, z_um = 0;
        if (!step_f64_exact_um(sh->gverts[i].dx, &x_um) ||
            !step_f64_exact_um(sh->gverts[i].dy, &y_um) ||
            !step_f64_exact_um(sh->gverts[i].dz, &z_um)) {
            goto cleanup_v2;
        }
        verts[i].geom_vert_id = (u64)i;
        verts[i].x_um = x_um;
        verts[i].y_um = y_um;
        verts[i].z_um = z_um;
    }

    /* 2. Exact integer-micron edge direction & length (0.0 angular error!) */
    for (u32 i = 0u; i < sh->n_gcurves; i++) {
        const BrepGeomCurve *gc = &sh->gcurves[i];
        i64 dx_um = verts[gc->v_end].x_um - verts[gc->v_start].x_um;
        i64 dy_um = verts[gc->v_end].y_um - verts[gc->v_start].y_um;
        i64 dz_um = verts[gc->v_end].z_um - verts[gc->v_start].z_um;
        if (dx_um == 0 && dy_um == 0 && dz_um == 0) goto cleanup_v2;
        i64 dir_um[3];
        step_reduce_dir_um(dx_um, dy_um, dz_um, dir_um);
        double dlen = sqrt((double)dx_um * (double)dx_um +
                           (double)dy_um * (double)dy_um +
                           (double)dz_um * (double)dz_um);
        if (!isfinite(dlen) || dlen < 1.0) goto cleanup_v2;
        u64 len_um = (u64)llround(dlen);
        if (len_um == 0ULL) len_um = 1ULL;
        edges[i].geom_edge_id = (u64)i;
        edges[i].v_start = gc->v_start;
        edges[i].v_end = gc->v_end;
        edges[i].dir_x_um = dir_um[0];
        edges[i].dir_y_um = dir_um[1];
        edges[i].dir_z_um = dir_um[2];
        edges[i].len_um = len_um;
        edges[i].curve_kind = 1u;
    }

    /* 3. Loops, Half-Edges, & Exact Plane Frames verified against every face vertex */
    u32 n_hes = 0u;
    u32 n_loops = 0u;
    for (u32 fi = 0u; fi < sh->n_faces; fi++) {
        const BrepFace *f = &sh->faces[fi];
        const BrepSurf *s = &sh->surfs[f->surf_id];
        u32 lp_start = n_loops;
        u32 outer_cnt = 0u;
        u32 first_v = UINT32_MAX;

        for (u32 h = 0u; h < sh->n_hes; h++) {
            if (he_vis[h] || sh->hes[h].face_id != fi) continue;
            u32 cur = h, guard = 0u;
            u32 hs_start = n_hes;
            u32 is_outer = (sh->hes[h].loop_idx == 0u) ? 1u : 0u;
            if (is_outer) outer_cnt++;
            while (cur < sh->n_hes && !he_vis[cur] && guard++ <= sh->n_hes) {
                he_vis[cur] = 1u;
                u32 gcid = sh->hes[cur].geom_curve_id;
                if (gcid >= sh->n_gcurves) goto cleanup_v2;
                const BrepGeomCurve *gc = &sh->gcurves[gcid];
                u32 sn = (sh->hes[cur].src_geom_vert == gc->v_start &&
                          sh->hes[cur].dst_geom_vert == gc->v_end) ? 1u : 0u;
                if (first_v == UINT32_MAX) first_v = sh->hes[cur].src_geom_vert;
                if (n_hes == he_cap) {
                    he_cap *= 2u;
                    BrepStepHe *nh = (BrepStepHe *)realloc(hes, (size_t)he_cap * sizeof(BrepStepHe));
                    if (!nh) { ret = BREP_ERR_OOM; goto cleanup_v2; }
                    hes = nh;
                }
                hes[n_hes].geom_edge_id = gcid;
                hes[n_hes].sense = sn;
                hes[n_hes].loop_id = n_loops;
                hes[n_hes].pad = 0u;
                n_hes++;
                u32 nxt = sh->hes[cur].next_he;
                if (nxt >= sh->n_hes) goto cleanup_v2;
                cur = nxt;
                if (cur == h) break;
            }
            u32 hc = n_hes - hs_start;
            if (hc < 2u) goto cleanup_v2;
            if (n_loops == lp_cap) {
                lp_cap *= 2u;
                BrepStepLoop *nl = (BrepStepLoop *)realloc(loops, (size_t)lp_cap * sizeof(BrepStepLoop));
                if (!nl) { ret = BREP_ERR_OOM; goto cleanup_v2; }
                loops = nl;
            }
            loops[n_loops].he_start = hs_start;
            loops[n_loops].he_cnt = hc;
            loops[n_loops].is_outer = is_outer;
            loops[n_loops].face_id = fi;
            n_loops++;
        }

        u32 lc = n_loops - lp_start;
        if (lc == 0u || outer_cnt > 1u || first_v >= sh->n_gverts) goto cleanup_v2;

        double o[3], ax[3], e1[3];
        v3_to_double(&sh->nf, &s->origin, o);
        v3_to_double(&sh->nf, &s->axis, ax);
        v3_to_double(&sh->nf, &s->e1, e1);

        i64 orig_um[3], ax_um[3], ref_um[3];
        if (!step_f64_exact_um(o[0], &orig_um[0]) ||
            !step_f64_exact_um(o[1], &orig_um[1]) ||
            !step_f64_exact_um(o[2], &orig_um[2])) {
            orig_um[0] = verts[first_v].x_um;
            orig_um[1] = verts[first_v].y_um;
            orig_um[2] = verts[first_v].z_um;
        }
        if (!step_vec3_scale_exact_um(ax, ax_um)) goto cleanup_v2;

        /* Verify every vertex on face `fi` lies on quantized plane within 1e-9 mm */
        double axd[3] = { (double)ax_um[0], (double)ax_um[1], (double)ax_um[2] };
        double ax_len = sqrt(axd[0]*axd[0] + axd[1]*axd[1] + axd[2]*axd[2]);
        if (!(ax_len > 0.0)) goto cleanup_v2;
        for (u32 li = lp_start; li < n_loops; li++) {
            u32 hs = loops[li].he_start, hc = loops[li].he_cnt;
            for (u32 k = 0u; k < hc; k++) {
                const BrepStepEdge *ce = &edges[hes[hs + k].geom_edge_id];
                u32 vids[2] = { ce->v_start, ce->v_end };
                for (int w = 0; w < 2; w++) {
                    double vx = (double)(verts[vids[w]].x_um - orig_um[0]) * 1e-6;
                    double vy = (double)(verts[vids[w]].y_um - orig_um[1]) * 1e-6;
                    double vz = (double)(verts[vids[w]].z_um - orig_um[2]) * 1e-6;
                    double dist = fabs(vx * axd[0] + vy * axd[1] + vz * axd[2]) / ax_len;
                    if (dist > 1e-9) goto cleanup_v2;
                }
            }
        }

        /* Build a clean non-collinear X reference direction for AXIS2_PLACEMENT_3D */
        double e1n = sqrt(e1[0]*e1[0] + e1[1]*e1[1] + e1[2]*e1[2]);
        double rx[3] = { 1.0, 0.0, 0.0 };
        if (e1n > 1e-30 && isfinite(e1n)) {
            rx[0] = e1[0] / e1n; rx[1] = e1[1] / e1n; rx[2] = e1[2] / e1n;
        }
        double azu[3] = { axd[0] / ax_len, axd[1] / ax_len, axd[2] / ax_len };
        double cr[3] = {
            azu[1]*rx[2] - azu[2]*rx[1],
            azu[2]*rx[0] - azu[0]*rx[2],
            azu[0]*rx[1] - azu[1]*rx[0]
        };
        if (sqrt(cr[0]*cr[0] + cr[1]*cr[1] + cr[2]*cr[2]) < 0.25) {
            rx[0] = (fabs(azu[0]) < 0.8) ? 1.0 : 0.0;
            rx[1] = (fabs(azu[0]) < 0.8) ? 0.0 : 1.0;
            rx[2] = 0.0;
        }
        ref_um[0] = (i64)llround(rx[0] * 1e6);
        ref_um[1] = (i64)llround(rx[1] * 1e6);
        ref_um[2] = (i64)llround(rx[2] * 1e6);
        if (ref_um[0] == 0 && ref_um[1] == 0 && ref_um[2] == 0) goto cleanup_v2;

        faces[fi].face_id = fi;
        faces[fi].sheet_id = f->sheet_id;
        faces[fi].surf_kind = BREP_STEP_SURF_PLANE;
        faces[fi].orient = (f->orient >= 0) ? 1u : 0u;
        faces[fi].loop_start = lp_start;
        faces[fi].loop_cnt = lc;
        faces[fi].orig_x_um = orig_um[0];
        faces[fi].orig_y_um = orig_um[1];
        faces[fi].orig_z_um = orig_um[2];
        faces[fi].ax_x_um = ax_um[0];
        faces[fi].ax_y_um = ax_um[1];
        faces[fi].ax_z_um = ax_um[2];
        faces[fi].ref_x_um = ref_um[0];
        faces[fi].ref_y_um = ref_um[1];
        faces[fi].ref_z_um = ref_um[2];
        faces[fi].r_major_um = 0ULL;
        faces[fi].r_minor_um = 0ULL;
        faces[fi].pad0 = 0ULL;
        faces[fi].pad1 = 0ULL;
    }

    if (n_hes == 0u || n_loops == 0u) goto cleanup_v2;

    BrepStepDesc desc;
    desc.verts = verts;
    desc.n_verts = (u64)sh->n_gverts;
    desc.edges = edges;
    desc.n_edges = (u64)sh->n_gcurves;
    desc.hes = hes;
    desc.n_hes = (u64)n_hes;
    desc.loops = loops;
    desc.n_loops = (u64)n_loops;
    desc.faces = faces;
    desc.n_faces = (u64)sh->n_faces;
    desc.n_sheets = (u64)sh->n_sheets;
    desc.flags = (flags & 1ULL);

    /* Run verified x86-64 pre-validators & canonical serializer live on silicon */
    step_v2_stat_export(ctx, BREP_X64_FN_STEP_VALIDATE_VE);
    if (leanqbe_brep_step_validate_verts_edges(&desc) != BREP_OK) {
        ret = BREP_ERR_CERT_FAIL;
        goto cleanup_v2;
    }
    step_v2_stat_export(ctx, BREP_X64_FN_STEP_VALIDATE_TOPO);
    if (leanqbe_brep_step_validate_topo(&desc) != BREP_OK) {
        ret = BREP_ERR_CERT_FAIL;
        goto cleanup_v2;
    }
    step_v2_stat_export(ctx, BREP_X64_FN_STEP_VALIDATE_LOOPS);
    if (leanqbe_brep_step_validate_loops(&desc) != BREP_OK) {
        ret = BREP_ERR_CERT_FAIL;
        goto cleanup_v2;
    }

    size_t cap = 4096u +
                 (size_t)desc.n_verts * 192u +
                 (size_t)desc.n_edges * 320u +
                 (size_t)desc.n_hes * 96u +
                 (size_t)desc.n_loops * 128u +
                 (size_t)desc.n_faces * 512u +
                 (size_t)desc.n_sheets * 256u;
    if (cap > (size_t)BREP_STEPV_MAX_LEN) cap = (size_t)BREP_STEPV_MAX_LEN;

    u8 *buf = NULL;
    u64 emitted = 0ULL;
    u64 erc = BREP_ERR_OOM;
    while (cap <= (size_t)BREP_STEPV_MAX_LEN) {
        free(buf);
        buf = (u8 *)malloc(cap + 1u);
        if (!buf) {
            ret = BREP_ERR_OOM;
            goto cleanup_v2;
        }
        emitted = 0ULL;
        step_v2_stat_export(ctx, BREP_X64_FN_STEP_EXPORT_CANONICAL);
        erc = leanqbe_brep_step_export_canonical(&desc, buf, (u64)cap, &emitted);
        if (erc == BREP_OK) break;
        if (erc != BREP_ERR_OOM || cap >= (size_t)BREP_STEPV_MAX_LEN) break;
        size_t next_cap = (cap <= (size_t)BREP_STEPV_MAX_LEN / 2u)
                          ? (cap * 2u) : (size_t)BREP_STEPV_MAX_LEN;
        if (next_cap <= cap) break;
        cap = next_cap;
    }

    if (erc == BREP_OK && emitted > 0ULL) {
        buf[emitted] = '\0';
        *out_buf = buf;
        *out_len = (size_t)emitted;
        ret = BREP_OK;
    } else {
        free(buf);
        ret = (erc == BREP_ERR_CERT_FAIL) ? BREP_ERR_CERT_FAIL : BREP_ERR_OOM;
    }

cleanup_v2:
    free(verts);
    free(edges);
    free(faces);
    free(hes);
    free(loops);
    free(he_vis);
    return ret;
#endif
}

/* ============================================================================
 * 5. Hardened C11 ISO 10303-21:2002 AP214 Ed.3 / AP242 In-Memory Emitter
 *    (100% strict Part 21:2002 REALs, ASCII-sorted units/context, #1..#18 roots)
 * ============================================================================ */

static u64 step_emit_c11_mem(const BrepShell *sh, const char *path,
                             const char *product_name, u64 flags,
                             StepByteBuf *sb) {
    memset(sb, 0, sizeof(*sb));
    if (!sh || !path) return BREP_ERR_DEGENERATE;
    if (sh->n_gverts == 0u || sh->n_faces == 0u || sh->n_sheets == 0u) {
        return BREP_ERR_DEGENERATE;
    }
    bool is_ap242 = ((flags & BREP_STEP_FLAG_AP242) != 0ULL);

    char clean_name[128];
    char clean_file[256];
    step_sanitize_str(product_name, "LeanQbe_BRep", clean_name, sizeof(clean_name));
    step_sanitize_str(path, "brep.step", clean_file, sizeof(clean_file));

    step_bb_init(sb, 8192u + (size_t)sh->n_gverts * 128u +
                     (size_t)sh->n_gcurves * 256u + (size_t)sh->n_faces * 384u);
    if (sb->oom) return BREP_ERR_OOM;

    char hdr[1024];
    int hn = snprintf(
        hdr, sizeof(hdr),
        "ISO-10303-21;\n"
        "HEADER;\n"
        "FILE_DESCRIPTION(('Exact Algebraic B-Rep STEP %s (0-eps GeomVert-ID)'),'2;1');\n"
        "FILE_NAME('%s','2026-12-16T00:00:00',('brep_exact_core'),(''),'','','');\n"
        "FILE_SCHEMA(('%s'));\n"
        "ENDSEC;\n"
        "DATA;\n",
        is_ap242 ? "AP242" : "AP214",
        clean_file,
        is_ap242
            ? "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }"
            : "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }");
    if (hn <= 0 || (size_t)hn >= sizeof(hdr) || !step_bb_append_mem(sb, hdr, (size_t)hn)) {
        return BREP_ERR_OOM;
    }

    /* Emit canonical #1..#18 AP214 Ed.3 / AP242 root context (ASCII-sorted complex entities) */
    char roots[2048];
    int rn = snprintf(
        roots, sizeof(roots),
        "#1=APPLICATION_CONTEXT('%s');\n"
        "#2=APPLICATION_PROTOCOL_DEFINITION('international standard','%s',%d,#1);\n"
        "#3=PRODUCT_CONTEXT('',#1,'mechanical');\n"
        "#4=PRODUCT('%s','%s','',(#3));\n"
        "#5=PRODUCT_DEFINITION_FORMATION('','',#4);\n"
        "#6=PRODUCT_DEFINITION_CONTEXT('part definition',#1,'design');\n"
        "#7=PRODUCT_DEFINITION('design','',#5,#6);\n"
        "#8=PRODUCT_DEFINITION_SHAPE('','',#7);\n"
        "#9=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT(.MILLI.,.METRE.));\n"
        "#10=(NAMED_UNIT(*)PLANE_ANGLE_UNIT()SI_UNIT($,.RADIAN.));\n"
        "#11=(NAMED_UNIT(*)SI_UNIT($,.STERADIAN.)SOLID_ANGLE_UNIT());\n"
        "#12=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-07),#9,'distance_accuracy_value','confusion accuracy');\n"
        "#13=(GEOMETRIC_REPRESENTATION_CONTEXT(3)GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#12))"
        "GLOBAL_UNIT_ASSIGNED_CONTEXT((#9,#10,#11))REPRESENTATION_CONTEXT('Context #1','3D Context with UNIT and UNCERTAINTY'));\n"
        "#14=CARTESIAN_POINT('',(0.,0.,0.));\n"
        "#15=DIRECTION('',(0.,0.,1.));\n"
        "#16=DIRECTION('',(1.,0.,0.));\n"
        "#17=AXIS2_PLACEMENT_3D('',#14,#15,#16);\n"
        "#18=PRODUCT_RELATED_PRODUCT_CATEGORY('part',$,(#4));\n",
        is_ap242 ? "managed model based 3d engineering" : "automotive design",
        is_ap242 ? "ap242_managed_model_based_3d_engineering_mim_lf" : "automotive_design",
        is_ap242 ? 2013 : 2010,
        clean_name, clean_name);
    if (rn <= 0 || (size_t)rn >= sizeof(roots) || !step_bb_append_mem(sb, roots, (size_t)rn)) {
        return BREP_ERR_OOM;
    }

    u32 next_id = 20u;
    u32 *gv_cp = (u32 *)xcalloc(sh->n_gverts, sizeof(u32));
    u32 *gv_vp = (u32 *)xcalloc(sh->n_gverts, sizeof(u32));
    u32 *gc_ec = (u32 *)xcalloc(sh->n_gcurves ? sh->n_gcurves : 1u, sizeof(u32));
    u32 *face_af = (u32 *)xcalloc(sh->n_faces, sizeof(u32));
    u8 *he_vis = (u8 *)xcalloc(sh->n_hes ? sh->n_hes : 1u, 1u);
    u32 *msb_ids = (u32 *)xcalloc(sh->n_sheets, sizeof(u32));
    u32 n_msb = 0u;
    bool ok = true;

    /* 1. Emit ONE unique CARTESIAN_POINT + VERTEX_POINT per canonical GeomVert */
    for (u32 i = 0u; i < sh->n_gverts && ok; i++) {
        char lbl[32], line[96];
        gv_cp[i] = next_id++;
        gv_vp[i] = next_id++;
        snprintf(lbl, sizeof(lbl), "gv_%u", i);
        ok = step_bb_append_pt3(sb, gv_cp[i], lbl,
                                sh->gverts[i].dx, sh->gverts[i].dy, sh->gverts[i].dz);
        if (ok) {
            int ln = snprintf(line, sizeof(line), "#%u=VERTEX_POINT('vp_%u',#%u);\n",
                              gv_vp[i], i, gv_cp[i]);
            ok = (ln > 0 && (size_t)ln < sizeof(line) && step_bb_append_mem(sb, line, (size_t)ln));
        }
    }

    /* 2. Emit ONE unique EDGE_CURVE per non-pole canonical GeomCurve */
    for (u32 i = 0u; i < sh->n_gcurves && ok; i++) {
        const BrepGeomCurve *gc = &sh->gcurves[i];
        if (gc->is_pole || gc->v_start >= sh->n_gverts || gc->v_end >= sh->n_gverts) continue;
        u32 crv_id = 0u;
        if (gc->n_pts <= 2u) {
            double dx = sh->gverts[gc->v_end].dx - sh->gverts[gc->v_start].dx;
            double dy = sh->gverts[gc->v_end].dy - sh->gverts[gc->v_start].dy;
            double dz = sh->gverts[gc->v_end].dz - sh->gverts[gc->v_start].dz;
            double len = sqrt(dx*dx + dy*dy + dz*dz);
            if (!isfinite(len) || !(len > 1e-30)) { ok = false; break; }
            double inv = 1.0 / len;
            u32 dir_id = next_id++;
            u32 vec_id = next_id++;
            crv_id = next_id++;
            char tmp[128];
            ok = step_bb_append_dir3(sb, dir_id, dx * inv, dy * inv, dz * inv);
            if (ok) {
                int vn = snprintf(tmp, sizeof(tmp), "#%u=VECTOR('',#%u,", vec_id, dir_id);
                ok = (vn > 0 && step_bb_append_mem(sb, tmp, (size_t)vn) &&
                      step_bb_append_real(sb, len) && step_bb_append_mem(sb, ");\n", 3u));
            }
            if (ok) {
                int ln = snprintf(tmp, sizeof(tmp), "#%u=LINE('gc_%u',#%u,#%u);\n",
                                  crv_id, i, gv_cp[gc->v_start], vec_id);
                ok = (ln > 0 && step_bb_append_mem(sb, tmp, (size_t)ln));
            }
        } else {
            double cc[3], cn[3], cx[3], cr = 0.0;
            if (step_fit_circle_3d(gc->pts_xyz, gc->n_pts, cc, cn, cx, &cr)) {
                u32 cp_id = next_id++, ax_id = next_id++, ref_id = next_id++, ax2_id = next_id++;
                crv_id = next_id++;
                char tmp[128];
                ok = step_bb_append_pt3(sb, cp_id, "", cc[0], cc[1], cc[2]) &&
                     step_bb_append_dir3(sb, ax_id, cn[0], cn[1], cn[2]) &&
                     step_bb_append_dir3(sb, ref_id, cx[0], cx[1], cx[2]);
                if (ok) {
                    int an = snprintf(tmp, sizeof(tmp), "#%u=AXIS2_PLACEMENT_3D('',#%u,#%u,#%u);\n",
                                      ax2_id, cp_id, ax_id, ref_id);
                    ok = (an > 0 && step_bb_append_mem(sb, tmp, (size_t)an));
                }
                if (ok) {
                    int cn2 = snprintf(tmp, sizeof(tmp), "#%u=CIRCLE('gc_%u',#%u,",
                                       crv_id, i, ax2_id);
                    ok = (cn2 > 0 && step_bb_append_mem(sb, tmp, (size_t)cn2) &&
                          step_bb_append_real(sb, cr) && step_bb_append_mem(sb, ");\n", 3u));
                }
            } else {
                u32 *pts = (u32 *)xcalloc(gc->n_pts, sizeof(u32));
                pts[0] = gv_cp[gc->v_start];
                pts[gc->n_pts - 1u] = gv_cp[gc->v_end];
                for (u32 k = 1u; k + 1u < gc->n_pts && ok; k++) {
                    pts[k] = next_id++;
                    ok = step_bb_append_pt3(sb, pts[k], "",
                                            gc->pts_xyz[3u*k],
                                            gc->pts_xyz[3u*k + 1u],
                                            gc->pts_xyz[3u*k + 2u]);
                }
                if (ok) {
                    crv_id = next_id++;
                    char tmp[64];
                    int pn = snprintf(tmp, sizeof(tmp), "#%u=POLYLINE('gc_%u',(", crv_id, i);
                    ok = (pn > 0 && step_bb_append_mem(sb, tmp, (size_t)pn));
                    for (u32 k = 0u; k < gc->n_pts && ok; k++) {
                        if (k > 0u) ok = step_bb_append_mem(sb, ",", 1u);
                        if (ok) ok = step_bb_append_mem(sb, "#", 1u) && step_bb_append_u32(sb, pts[k]);
                    }
                    if (ok) ok = step_bb_append_mem(sb, "));\n", 4u);
                }
                free(pts);
            }
        }
        if (ok) {
            gc_ec[i] = next_id++;
            char tmp[128];
            int en = snprintf(tmp, sizeof(tmp), "#%u=EDGE_CURVE('ec_%u',#%u,#%u,#%u,.T.);\n",
                              gc_ec[i], i, gv_vp[gc->v_start], gv_vp[gc->v_end], crv_id);
            ok = (en > 0 && step_bb_append_mem(sb, tmp, (size_t)en));
        }
    }

    /* 3. Emit ADVANCED_FACEs using exact 3D HalfEdge cycles from sh->hes */
    for (u32 fi = 0u; fi < sh->n_faces && ok; fi++) {
        const BrepFace *f = &sh->faces[fi];
        if (f->surf_id >= sh->n_surfs) { ok = false; break; }
        const BrepSurf *s = &sh->surfs[f->surf_id];
        double o[3], e1[3], e2[3], ax[3];
        v3_to_double(&sh->nf, &s->origin, o);
        v3_to_double(&sh->nf, &s->e1, e1);
        v3_to_double(&sh->nf, &s->e2, e2);
        v3_to_double(&sh->nf, &s->axis, ax);
        double al = sqrt(ax[0]*ax[0] + ax[1]*ax[1] + ax[2]*ax[2]);
        if (!isfinite(al) || !(al > 1e-30)) { ok = false; break; }
        ax[0] /= al; ax[1] /= al; ax[2] /= al;
        double el = sqrt(e1[0]*e1[0] + e1[1]*e1[1] + e1[2]*e1[2]);
        if (!isfinite(el) || !(el > 1e-30)) { ok = false; break; }
        e1[0] /= el; e1[1] /= el; e1[2] /= el;

        u32 sp_cp = next_id++, sp_ax = next_id++, sp_ref = next_id++, sp_ax2 = next_id++;
        u32 surf_id = 0u;
        char tmp[256];
        ok = step_bb_append_pt3(sb, sp_cp, "", o[0], o[1], o[2]) &&
             step_bb_append_dir3(sb, sp_ax, ax[0], ax[1], ax[2]) &&
             step_bb_append_dir3(sb, sp_ref, e1[0], e1[1], e1[2]);
        if (ok) {
            int an = snprintf(tmp, sizeof(tmp), "#%u=AXIS2_PLACEMENT_3D('',#%u,#%u,#%u);\n",
                              sp_ax2, sp_cp, sp_ax, sp_ref);
            ok = (an > 0 && step_bb_append_mem(sb, tmp, (size_t)an));
        }
        if (ok) {
            if (s->kind == BREP_SURF_PLANE) {
                surf_id = next_id++;
                int sn = snprintf(tmp, sizeof(tmp), "#%u=PLANE('f_%u',#%u);\n",
                                  surf_id, fi, sp_ax2);
                ok = (sn > 0 && step_bb_append_mem(sb, tmp, (size_t)sn));
            } else if (s->kind == BREP_SURF_CYLINDER) {
                double rmaj = nfe_to_double(&sh->nf, &s->r_major);
                if (!isfinite(rmaj) || !(rmaj > 0.0)) { ok = false; break; }
                surf_id = next_id++;
                int sn = snprintf(tmp, sizeof(tmp), "#%u=CYLINDRICAL_SURFACE('f_%u',#%u,",
                                  surf_id, fi, sp_ax2);
                ok = (sn > 0 && step_bb_append_mem(sb, tmp, (size_t)sn) &&
                      step_bb_append_real(sb, rmaj) && step_bb_append_mem(sb, ");\n", 3u));
            } else if (s->kind == BREP_SURF_SPHERE) {
                double rmaj = nfe_to_double(&sh->nf, &s->r_major);
                if (!isfinite(rmaj) || !(rmaj > 0.0)) { ok = false; break; }
                surf_id = next_id++;
                int sn = snprintf(tmp, sizeof(tmp), "#%u=SPHERICAL_SURFACE('f_%u',#%u,",
                                  surf_id, fi, sp_ax2);
                ok = (sn > 0 && step_bb_append_mem(sb, tmp, (size_t)sn) &&
                      step_bb_append_real(sb, rmaj) && step_bb_append_mem(sb, ");\n", 3u));
            } else if (s->kind == BREP_SURF_CONE) {
                double slope = fabs(nfe_to_double(&sh->nf, &s->r_major));
                double ang = atan(slope);
                if (!isfinite(ang) || !(ang > 0.0) || !(ang < 1.570796326)) { ok = false; break; }
                surf_id = next_id++;
                int sn = snprintf(tmp, sizeof(tmp), "#%u=CONICAL_SURFACE('f_%u',#%u,0.,",
                                  surf_id, fi, sp_ax2);
                ok = (sn > 0 && step_bb_append_mem(sb, tmp, (size_t)sn) &&
                      step_bb_append_real(sb, ang) && step_bb_append_mem(sb, ");\n", 3u));
            } else if (s->kind == BREP_SURF_TORUS) {
                double rmaj = nfe_to_double(&sh->nf, &s->r_major);
                double rmin = nfe_to_double(&sh->nf, &s->r_minor);
                if (!isfinite(rmaj) || !(rmaj > 0.0) || !isfinite(rmin) || !(rmin > 0.0)) {
                    ok = false;
                    break;
                }
                surf_id = next_id++;
                int sn = snprintf(tmp, sizeof(tmp), "#%u=TOROIDAL_SURFACE('f_%u',#%u,",
                                  surf_id, fi, sp_ax2);
                ok = (sn > 0 && step_bb_append_mem(sb, tmp, (size_t)sn) &&
                      step_bb_append_real(sb, rmaj) && step_bb_append_mem(sb, ",", 1u) &&
                      step_bb_append_real(sb, rmin) && step_bb_append_mem(sb, ");\n", 3u));
            } else if (s->kind == BREP_SURF_HYPERBOLOID) {
                /* Exact ISO 10303-42 SURFACE_OF_REVOLUTION of skew ruling line:
                 * P0 = O + r0*e1, dir = slope*e2 + axis around AXIS1_PLACEMENT(O, axis). */
                double r0 = nfe_to_double(&sh->nf, &s->r_major);
                double slope = nfe_to_double(&sh->nf, &s->r_minor);
                double e2l = sqrt(e2[0]*e2[0] + e2[1]*e2[1] + e2[2]*e2[2]);
                if (isfinite(e2l) && e2l > 1e-30) { e2[0] /= e2l; e2[1] /= e2l; e2[2] /= e2l; }
                double gp[3] = { o[0] + r0 * e1[0], o[1] + r0 * e1[1], o[2] + r0 * e1[2] };
                double gd[3] = { slope * e2[0] + ax[0], slope * e2[1] + ax[1], slope * e2[2] + ax[2] };
                double gdl = sqrt(gd[0]*gd[0] + gd[1]*gd[1] + gd[2]*gd[2]);
                if (!isfinite(gdl) || !(gdl > 1e-30)) { ok = false; break; }
                gd[0] /= gdl; gd[1] /= gdl; gd[2] /= gdl;
                u32 gp_id = next_id++, gd_id = next_id++, gv_id = next_id++;
                u32 gl_id = next_id++, ax1_id = next_id++;
                surf_id = next_id++;
                ok = step_bb_append_pt3(sb, gp_id, "", gp[0], gp[1], gp[2]) &&
                     step_bb_append_dir3(sb, gd_id, gd[0], gd[1], gd[2]);
                if (ok) {
                    int vn = snprintf(tmp, sizeof(tmp),
                                      "#%u=VECTOR('',#%u,1.);\n"
                                      "#%u=LINE('',#%u,#%u);\n"
                                      "#%u=AXIS1_PLACEMENT('',#%u,#%u);\n"
                                      "#%u=SURFACE_OF_REVOLUTION('f_%u',#%u,#%u);\n",
                                      gv_id, gd_id,
                                      gl_id, gp_id, gv_id,
                                      ax1_id, sp_cp, sp_ax,
                                      surf_id, fi, gl_id, ax1_id);
                    ok = (vn > 0 && (size_t)vn < sizeof(tmp) &&
                          step_bb_append_mem(sb, tmp, (size_t)vn));
                }
            } else {
                ok = false;
                break;
            }
        }

        u32 fb_cap = 8u, n_fb = 0u;
        u32 *fb_ids = (u32 *)xcalloc(fb_cap, sizeof(u32));
        for (u32 h = 0u; h < sh->n_hes && ok; h++) {
            if (he_vis[h] || sh->hes[h].face_id != fi) continue;
            u32 oe_cap = 16u, n_oe = 0u;
            u32 *oe_ids = (u32 *)xcalloc(oe_cap, sizeof(u32));
            u32 cur = h, guard = 0u;
            bool is_hole = (sh->hes[h].loop_idx > 0u);
            bool loop_closed = false;
            while (cur < sh->n_hes && !he_vis[cur] && guard++ <= sh->n_hes && ok) {
                he_vis[cur] = 1u;
                u32 gcid = sh->hes[cur].geom_curve_id;
                if (gcid < sh->n_gcurves && gc_ec[gcid] != 0u) {
                    const BrepGeomCurve *gc = &sh->gcurves[gcid];
                    bool sense_t = (sh->hes[cur].src_geom_vert == gc->v_start &&
                                    sh->hes[cur].dst_geom_vert == gc->v_end);
                    u32 oe_id = next_id++;
                    int on = snprintf(tmp, sizeof(tmp), "#%u=ORIENTED_EDGE('',*,*,#%u,%s);\n",
                                      oe_id, gc_ec[gcid], sense_t ? ".T." : ".F.");
                    ok = (on > 0 && step_bb_append_mem(sb, tmp, (size_t)on));
                    if (n_oe == oe_cap) {
                        oe_cap *= 2u;
                        oe_ids = (u32 *)xrealloc(oe_ids, (size_t)oe_cap * sizeof(u32));
                    }
                    oe_ids[n_oe++] = oe_id;
                }
                cur = sh->hes[cur].next_he;
                if (cur >= sh->n_hes) {
                    ok = false;
                    break;
                }
                if (cur == h) {
                    loop_closed = true;
                    break;
                }
            }
            if (!loop_closed) ok = false;
            if (ok && n_oe > 0u) {
                u32 el_id = next_id++;
                int ln = snprintf(tmp, sizeof(tmp), "#%u=EDGE_LOOP('',(", el_id);
                ok = (ln > 0 && step_bb_append_mem(sb, tmp, (size_t)ln));
                for (u32 k = 0u; k < n_oe && ok; k++) {
                    if (k > 0u) ok = step_bb_append_mem(sb, ",", 1u);
                    if (ok) ok = step_bb_append_mem(sb, "#", 1u) && step_bb_append_u32(sb, oe_ids[k]);
                }
                if (ok) ok = step_bb_append_mem(sb, "));\n", 4u);
                if (ok) {
                    u32 fb_id = next_id++;
                    int fn = snprintf(tmp, sizeof(tmp), "#%u=%s('',#%u,.T.);\n",
                                      fb_id, is_hole ? "FACE_BOUND" : "FACE_OUTER_BOUND", el_id);
                    ok = (fn > 0 && step_bb_append_mem(sb, tmp, (size_t)fn));
                    if (n_fb == fb_cap) {
                        fb_cap *= 2u;
                        fb_ids = (u32 *)xrealloc(fb_ids, (size_t)fb_cap * sizeof(u32));
                    }
                    fb_ids[n_fb++] = fb_id;
                }
            }
            free(oe_ids);
        }
        if (n_fb == 0u) ok = false;
        if (ok) {
            face_af[fi] = next_id++;
            int an = snprintf(tmp, sizeof(tmp), "#%u=ADVANCED_FACE('af_%u',(", face_af[fi], fi);
            ok = (an > 0 && step_bb_append_mem(sb, tmp, (size_t)an));
            for (u32 k = 0u; k < n_fb && ok; k++) {
                if (k > 0u) ok = step_bb_append_mem(sb, ",", 1u);
                if (ok) ok = step_bb_append_mem(sb, "#", 1u) && step_bb_append_u32(sb, fb_ids[k]);
            }
            if (ok) {
                int tn = snprintf(tmp, sizeof(tmp), "),#%u,%s);\n",
                                  surf_id, (f->orient >= 0) ? ".T." : ".F.");
                ok = (tn > 0 && step_bb_append_mem(sb, tmp, (size_t)tn));
            }
        }
        free(fb_ids);
    }

    /* 4. Emit CLOSED_SHELL per sheet + MANIFOLD_SOLID_BREP */
    for (u32 s = 0u; s < sh->n_sheets && ok; s++) {
        u32 cs_id = next_id++;
        char tmp[128];
        int cn = snprintf(tmp, sizeof(tmp), "#%u=CLOSED_SHELL('sheet_%u',(", cs_id, s);
        ok = (cn > 0 && step_bb_append_mem(sb, tmp, (size_t)cn));
        bool first = true;
        for (u32 fi = 0u; fi < sh->n_faces && ok; fi++) {
            if (sh->faces[fi].sheet_id != s) continue;
            if (!first) ok = step_bb_append_mem(sb, ",", 1u);
            if (ok) ok = step_bb_append_mem(sb, "#", 1u) && step_bb_append_u32(sb, face_af[fi]);
            first = false;
        }
        if (first) ok = false; /* Empty CLOSED_SHELL violates ISO 10303-42 */
        if (ok) ok = step_bb_append_mem(sb, "));\n", 4u);
        if (ok) {
            u32 msb_id = next_id++;
            int mn = snprintf(tmp, sizeof(tmp), "#%u=MANIFOLD_SOLID_BREP('solid_%u',#%u);\n",
                              msb_id, s, cs_id);
            ok = (mn > 0 && step_bb_append_mem(sb, tmp, (size_t)mn));
            msb_ids[n_msb++] = msb_id;
        }
    }

    /* 5. Emit ABSR + SDR + ISO-10303-21 footer */
    if (ok && n_msb > 0u) {
        u32 absr_id = next_id++;
        u32 sdr_id = next_id++;
        char tmp[256];
        int an = snprintf(tmp, sizeof(tmp),
                          "#%u=ADVANCED_BREP_SHAPE_REPRESENTATION('%s',(#17",
                          absr_id, clean_name);
        ok = (an > 0 && (size_t)an < sizeof(tmp) && step_bb_append_mem(sb, tmp, (size_t)an));
        for (u32 k = 0u; k < n_msb && ok; k++) {
            ok = step_bb_append_mem(sb, ",#", 2u) && step_bb_append_u32(sb, msb_ids[k]);
        }
        if (ok) {
            int tn = snprintf(tmp, sizeof(tmp),
                              "),#13);\n"
                              "#%u=SHAPE_DEFINITION_REPRESENTATION(#8,#%u);\n"
                              "ENDSEC;\n"
                              "END-ISO-10303-21;\n",
                              sdr_id, absr_id);
            ok = (tn > 0 && (size_t)tn < sizeof(tmp) && step_bb_append_mem(sb, tmp, (size_t)tn));
        }
    } else {
        ok = false;
    }

    free(msb_ids);
    free(he_vis);
    free(face_af);
    free(gc_ec);
    free(gv_cp);
    free(gv_vp);

    if (sb->oom) return BREP_ERR_OOM;
    return ok ? BREP_OK : BREP_ERR_DEGENERATE;
}

/* ============================================================================
 * 6. Public Live Verified STEP v2 Exporters (AP214 Ed.3 & AP242)
 * ============================================================================ */

u64 brep_export_step_verified_v2(BrepCtx *ctx, const BrepShell *sh,
                                 const char *path, const char *product_name,
                                 u64 flags) {
    if (!sh || !path || path[0] == '\0') return BREP_ERR_DEGENERATE;

    /* Fast path: eligible planar/polyhedral shells routed directly through live
     * kernel-verified x86-64 `NativeBRepStepExport` v2 (AP214 Ed.3 & AP242). */
    u8 *v2_buf = NULL;
    size_t v2_len = 0u;
    u64 v2_rc = step_v2_try_export_x64(ctx, sh, flags, &v2_buf, &v2_len);
    if (v2_rc == BREP_OK && v2_buf && v2_len > 0u) {
        if (step_v2_verify_x64_linked()) {
            BrepStepVerifyReport vrep;
            u64 vrc = brep_verify_step_bytes_x64(ctx, v2_buf, v2_len,
                                                 BREP_STEPV_FLAG_STRICT, &vrep);
            if (vrc != BREP_OK || !vrep.ok) {
                free(v2_buf);
                return BREP_ERR_CERT_FAIL;
            }
        }
        u64 wrc = step_write_file_atomic(path, v2_buf, v2_len);
        free(v2_buf);
        return wrc;
    }
    if (v2_rc == BREP_ERR_OOM || v2_rc == BREP_ERR_CERT_FAIL) return v2_rc;

    /* General path: hardened C11 ISO 10303-21:2002 AP214 Ed.3 / AP242 emitter
     * + mandatory live verified x86-64 `NativeBRepStepVerify --strict` gate! */
    StepByteBuf sb = {0};
    u64 erc = step_emit_c11_mem(sh, path, product_name, flags, &sb);
    if (erc != BREP_OK) {
        step_bb_free(&sb);
        return erc;
    }
    if (step_v2_verify_x64_linked()) {
        BrepStepVerifyReport vrep;
        u64 vrc = brep_verify_step_bytes_x64(ctx, sb.data, sb.len,
                                             BREP_STEPV_FLAG_STRICT, &vrep);
        if (vrc != BREP_OK || !vrep.ok) {
            step_bb_free(&sb);
            return BREP_ERR_CERT_FAIL;
        }
    }
    u64 wrc = step_write_file_atomic(path, sb.data, sb.len);
    step_bb_free(&sb);
    return wrc;
}

u64 brep_export_step(const BrepShell *sh, const char *path) {
    return brep_export_step_verified_v2(NULL, sh, path, "LeanQbe_BRep", BREP_STEP_FLAG_AP214);
}

u64 brep_export_step_ap214(const BrepShell *sh, const char *path, const char *product_name) {
    return brep_export_step_verified_v2(NULL, sh, path, product_name, BREP_STEP_FLAG_AP214);
}

u64 brep_export_step_ap242(const BrepShell *sh, const char *path, const char *product_name) {
    return brep_export_step_verified_v2(NULL, sh, path, product_name, BREP_STEP_FLAG_AP242);
}

/* ============================================================================
 * 7. Disk Round-Trip Watertightness & Live `NativeBRepStepVerify --strict` Gate
 * ============================================================================ */

u64 brep_verify_step_watertight(const char *path, const BrepShell *ref_sh,
                                BrepStepVerifyReport *rep) {
    if (!rep) return BREP_ERR_DEGENERATE;
    memset(rep, 0, sizeof(*rep));
    if (!path || path[0] == '\0') {
        snprintf(rep->fail_reason, sizeof(rep->fail_reason), "Null or empty STEP path");
        return BREP_ERR_CERT_FAIL;
    }
    FILE *fp = fopen(path, "r");
    if (!fp) {
        snprintf(rep->fail_reason, sizeof(rep->fail_reason), "Could not open STEP file %s", path);
        return BREP_ERR_CERT_FAIL;
    }

    typedef struct { u32 id, cp_id; } StepVP;
    typedef struct { u32 id, v0, v1, fwd_cnt, rev_cnt; } StepEC;
    typedef struct { u32 id, ec_id; bool sense_t; } StepOE;

    u32 vp_cap = 64u, ec_cap = 64u, oe_cap = 128u;
    StepVP *vps = (StepVP *)xcalloc(vp_cap, sizeof(StepVP));
    StepEC *ecs = (StepEC *)xcalloc(ec_cap, sizeof(StepEC));
    StepOE *oes = (StepOE *)xcalloc(oe_cap, sizeof(StepOE));
    u32 n_vp = 0u, n_ec = 0u, n_oe = 0u;

    /* Pass 1: parse entity counts and topological adjacency */
    char line[4096];
    while (fgets(line, sizeof(line), fp)) {
        if (line[0] != '#') continue;
        char *eq = strchr(line, '=');
        if (!eq) continue;
        u32 id = (u32)strtoul(line + 1, NULL, 10);
        const char *rhs = eq + 1;
        if (strncmp(rhs, "CARTESIAN_POINT(", 16) == 0) {
            rep->n_cartesian_points++;
        } else if (strncmp(rhs, "VERTEX_POINT(", 13) == 0) {
            const char *h = strchr(rhs, '#');
            u32 cp = h ? (u32)strtoul(h + 1, NULL, 10) : 0u;
            if (n_vp == vp_cap) {
                vp_cap *= 2u;
                vps = (StepVP *)xrealloc(vps, (size_t)vp_cap * sizeof(StepVP));
            }
            vps[n_vp++] = (StepVP){ id, cp };
        } else if (strncmp(rhs, "EDGE_CURVE(", 11) == 0) {
            const char *p = strchr(rhs, '#');
            u32 v0 = p ? (u32)strtoul(p + 1, NULL, 10) : 0u;
            p = p ? strchr(p + 1, '#') : NULL;
            u32 v1 = p ? (u32)strtoul(p + 1, NULL, 10) : 0u;
            if (v0 == 0u || v1 == 0u || v0 == v1) rep->n_degenerate_edges++;
            if (n_ec == ec_cap) {
                ec_cap *= 2u;
                ecs = (StepEC *)xrealloc(ecs, (size_t)ec_cap * sizeof(StepEC));
            }
            ecs[n_ec++] = (StepEC){ id, v0, v1, 0u, 0u };
        } else if (strncmp(rhs, "ORIENTED_EDGE(", 14) == 0) {
            const char *p = strchr(rhs, '#');
            u32 ec = p ? (u32)strtoul(p + 1, NULL, 10) : 0u;
            bool st = (strstr(rhs, ".T.") != NULL);
            if (n_oe == oe_cap) {
                oe_cap *= 2u;
                oes = (StepOE *)xrealloc(oes, (size_t)oe_cap * sizeof(StepOE));
            }
            oes[n_oe++] = (StepOE){ id, ec, st };
        } else if (strncmp(rhs, "ADVANCED_FACE(", 14) == 0) {
            rep->n_advanced_faces++;
        } else if (strncmp(rhs, "CLOSED_SHELL(", 13) == 0) {
            rep->n_closed_shells++;
        }
    }
    rep->n_vertex_points = n_vp;
    rep->n_edge_curves = n_ec;
    rep->n_oriented_edges = n_oe;

    /* Count forward/reverse sense references on every EDGE_CURVE */
    for (u32 i = 0u; i < n_oe; i++) {
        for (u32 j = 0u; j < n_ec; j++) {
            if (ecs[j].id == oes[i].ec_id) {
                if (oes[i].sense_t) ecs[j].fwd_cnt++; else ecs[j].rev_cnt++;
                break;
            }
        }
    }
    for (u32 j = 0u; j < n_ec; j++) {
        if (ecs[j].fwd_cnt == 0u || ecs[j].fwd_cnt != ecs[j].rev_cnt) rep->n_naked_edges++;
    }

    /* Pass 2: verify EVERY EDGE_LOOP is a strictly closed vertex chain */
    rewind(fp);
    while (fgets(line, sizeof(line), fp)) {
        if (line[0] != '#') continue;
        char *eq = strchr(line, '=');
        if (!eq || strncmp(eq + 1, "EDGE_LOOP(", 10) != 0) continue;
        rep->n_edge_loops++;
        u32 loop_oe[256], nl = 0u;
        const char *p = eq + 11;
        while ((p = strchr(p, '#')) != NULL && nl < 256u) {
            loop_oe[nl++] = (u32)strtoul(p + 1, NULL, 10);
            p++;
        }
        if (nl < 2u) { rep->n_broken_loops++; continue; }
        bool loop_ok = true;
        for (u32 k = 0u; k < nl && loop_ok; k++) {
            u32 oe0 = loop_oe[k], oe1 = loop_oe[(k + 1u) % nl];
            u32 end0 = 0u, start1 = 0u;
            for (u32 a = 0u; a < n_oe; a++) {
                if (oes[a].id == oe0) {
                    for (u32 b = 0u; b < n_ec; b++) {
                        if (ecs[b].id == oes[a].ec_id) {
                            end0 = oes[a].sense_t ? ecs[b].v1 : ecs[b].v0;
                            break;
                        }
                    }
                    break;
                }
            }
            for (u32 a = 0u; a < n_oe; a++) {
                if (oes[a].id == oe1) {
                    for (u32 b = 0u; b < n_ec; b++) {
                        if (ecs[b].id == oes[a].ec_id) {
                            start1 = oes[a].sense_t ? ecs[b].v0 : ecs[b].v1;
                            break;
                        }
                    }
                    break;
                }
            }
            if (end0 == 0u || end0 != start1) loop_ok = false;
        }
        if (!loop_ok) rep->n_broken_loops++;
    }
    fclose(fp);
    free(vps); free(ecs); free(oes);

    if (ref_sh && ref_sh->n_gverts > rep->n_vertex_points) {
        rep->n_collapsed_verts = ref_sh->n_gverts - rep->n_vertex_points;
    }
    bool ok = (rep->n_degenerate_edges == 0u && rep->n_naked_edges == 0u &&
               rep->n_broken_loops == 0u && rep->n_collapsed_verts == 0u &&
               rep->n_edge_curves > 0u && rep->n_closed_shells > 0u);
    if (ref_sh) {
        if (rep->n_vertex_points != ref_sh->n_gverts ||
            rep->n_advanced_faces != ref_sh->n_faces ||
            rep->n_closed_shells != ref_sh->n_sheets) {
            ok = false;
        }
    }

    /* Live verified x86-64 NativeBRepStepVerify --strict gate on exact bytes on disk! */
    if (ok && step_v2_verify_x64_linked()) {
        BrepStepVerifyReport xrep;
        u64 xrc = brep_verify_step_file_x64(NULL, path, BREP_STEPV_FLAG_STRICT, &xrep);
        rep->x64_verified = xrep.x64_verified;
        rep->x64_err_code = xrep.x64_err_code;
        if (xrc != BREP_OK || !xrep.ok) {
            ok = false;
            snprintf(rep->fail_reason, sizeof(rep->fail_reason), "%s", xrep.fail_reason);
        }
    }

    rep->ok = ok;
    if (!ok && rep->fail_reason[0] == '\0') {
        snprintf(rep->fail_reason, sizeof(rep->fail_reason),
                 "STEP verify failed: deg=%u naked=%u broken_loops=%u collapsed_v=%u",
                 rep->n_degenerate_edges, rep->n_naked_edges,
                 rep->n_broken_loops, rep->n_collapsed_verts);
    }
    return ok ? BREP_OK : BREP_ERR_CERT_FAIL;
}

#endif /* BREP_STEP_V2_LIVE_INC */
