/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * Wave-2 C11 ctypes bridge exposing:
 *  - `pyb_shell_minpoly_str` for exact primitive minimal polynomial display
 *  - Direct `flint_solve_system` (with mandatory independent `flint_solve_check_rur_cert`
 *    on every returned root), `flint_nf_join_primitive`, `flint_nf_eval_sign`,
 *    and standalone `flint_solve_check_rur_cert`
 *  - Opaque `BqAlgPool` algebraic scalar arena & `BREP_NF_PRIMITIVE` (`deg <= 16`)
 *    exact primitive builders (`box3`, `cyl_z`, `cone_z`, `sphere`, `extrude_poly_z`).
 */

#include "brep_exact_core.h"
#include "constraints_solve.h"
#include "query_runtime_helpers.h"

#ifdef PYBREP_HAVE_FLINT_SOLVE
#include "flint_solve.h"
#endif

#ifdef PYBREP_HAVE_DM_OWEN
#include "brep_dm_owen.h"
#endif

#include <inttypes.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__GNUC__) || defined(__clang__)
#define PYB_API __attribute__((visibility("default")))
#else
#define PYB_API
#endif

/* ============================================================================
 * 1. Minimal Polynomial Formatting Helpers (Always Available)
 * ============================================================================ */

static void pyb_sb_put_(char *buf, size_t sz, size_t *pos, const char *s) {
    if (!buf || sz == 0u || !s) return;
    while (*s && *pos + 1u < sz) {
        buf[(*pos)++] = *s++;
    }
    buf[*pos] = '\0';
}

static void pyb_fmt_poly_term_(char *buf, size_t sz, size_t *pos,
                               int *first, const char *coeff_dec, uint32_t deg) {
    if (!coeff_dec || strcmp(coeff_dec, "0") == 0) return;
    int neg = (coeff_dec[0] == '-');
    const char *mag = neg ? (coeff_dec + 1) : coeff_dec;
    if (strcmp(mag, "0") == 0) return;

    if (*first) {
        if (neg) pyb_sb_put_(buf, sz, pos, "-");
        *first = 0;
    } else {
        pyb_sb_put_(buf, sz, pos, neg ? " - " : " + ");
    }

    int is_one = (strcmp(mag, "1") == 0);
    if (deg == 0u || !is_one) {
        pyb_sb_put_(buf, sz, pos, mag);
    }
    if (deg == 1u) {
        pyb_sb_put_(buf, sz, pos, "z");
    } else if (deg > 1u) {
        char pbuf[24];
        snprintf(pbuf, sizeof(pbuf), "z^%u", deg);
        pyb_sb_put_(buf, sz, pos, pbuf);
    }
}

static void pyb_format_nf_minpoly_(const BrepNumField *nf, char *buf, size_t sz) {
    if (!buf || sz == 0u) return;
    buf[0] = '\0';
    if (!nf || nf->deg == 0u) {
        pyb_sb_put_(buf, sz, &(size_t){0u}, "z");
        return;
    }
    if (nf->kind == BREP_NF_Q || nf->deg == 1u) {
        size_t pos = 0u;
        pyb_sb_put_(buf, sz, &pos, "z");
        return;
    }

    size_t pos = 0u;
    int first = 1;
    for (uint32_t idx = nf->deg + 1u; idx > 0u; idx--) {
        uint32_t j = idx - 1u;
#if BQ_HAS_NF_PRIMITIVE
        if (nf->has_minpoly_bi) {
            char *dec = bq_bigint_to_dec_(&nf->minpoly_bi[j]);
            if (dec) {
                pyb_fmt_poly_term_(buf, sz, &pos, &first, dec, j);
                free(dec);
            }
            continue;
        }
#endif
        if (j <= 4u) {
            char tmp[32];
            snprintf(tmp, sizeof(tmp), "%" PRId64, (int64_t)nf->minpoly[j]);
            pyb_fmt_poly_term_(buf, sz, &pos, &first, tmp, j);
        }
    }
    if (first) pyb_sb_put_(buf, sz, &pos, "0");
}

PYB_API int32_t pyb_shell_minpoly_str(const void *sh_in, char *buf, size_t sz) {
    if (!buf || sz == 0u) return 0;
    buf[0] = '\0';
    if (!sh_in) return 0;
    const BrepShell *sh = (const BrepShell *)sh_in;
    pyb_format_nf_minpoly_(&sh->nf, buf, sz);
    return 1;
}

#ifdef PYBREP_HAVE_FLINT_SOLVE

/* ============================================================================
 * 2. Flat POD Structs & Strict FFI Input Validation
 * ============================================================================ */

typedef struct {
    int64_t     num;
    int64_t     den;
    const char *num_str;
    const char *den_str;
    uint32_t    exp[FLINT_SOLVE_MAX_VARS];
} PybSolveTerm;

#ifdef PYBREP_HAVE_DM_OWEN
typedef struct {
    uint32_t var;
    uint32_t exp;
} PybSparseVarPow;

typedef struct {
    int64_t     num;
    int64_t     den;
    const char *num_str;
    const char *den_str;
    uint32_t    vp_offset;
    uint32_t    vp_len;
} PybSparseTerm;

typedef struct {
    uint32_t n_linear_elim;
    uint32_t n_scc_blocks;
    uint32_t max_block_vars;
    uint32_t max_block_eqs;
    uint32_t n_nf_joins;
} PybDmStats;
#endif

typedef struct {
    uint64_t field_id;
    uint64_t elem_id;
    int32_t  valid;
    int32_t  pad;
} PybAlgHandle;

typedef struct {
    FlintSolveResult res;
    int32_t          rc;
    int32_t         *rur_cert_ok;
    int32_t          all_certified;
} PybSolveHandle;

typedef struct {
    FlintNfJoinOut out;
    int32_t        rc;
} PybJoinHandle;

static int pyb_is_valid_dec_str_(const char *s, int require_pos) {
    if (!s || s[0] == '\0') return 0;
    size_t i = 0u;
    int neg = 0;
    if (s[i] == '-') {
        neg = 1;
        i++;
    } else if (s[i] == '+') {
        i++;
    }
    if (s[i] < '0' || s[i] > '9') return 0;
    int any_nonzero = 0;
    while (s[i] != '\0') {
        if (s[i] < '0' || s[i] > '9') return 0;
        if (s[i] != '0') any_nonzero = 1;
        i++;
    }
    if (require_pos && (neg || !any_nonzero)) return 0;
    return 1;
}

static int pyb_copy_str_(char *dst, size_t dst_sz, const char *src) {
    if (!dst || dst_sz == 0u || !src) return 0;
    size_t len = strlen(src);
    if (len >= dst_sz) return 0;
    memcpy(dst, src, len + 1u);
    return 1;
}

static int pyb_bigrat_to_bufs_(const FlintBigRat *r,
                               char *num_buf, size_t num_sz,
                               char *den_buf, size_t den_sz) {
    if (!r || !num_buf || num_sz == 0u || !den_buf || den_sz == 0u) return 0;
    if (r->exact_i64) {
        int wn = snprintf(num_buf, num_sz, "%" PRId64, r->num);
        int wd = snprintf(den_buf, den_sz, "%" PRId64, (r->den == 0) ? (int64_t)1 : r->den);
        return (wn > 0 && (size_t)wn < num_sz && wd > 0 && (size_t)wd < den_sz) ? 1 : 0;
    }
    const char *ns = r->num_str ? r->num_str : "0";
    const char *ds = (r->den_str && r->den_str[0] != '\0') ? r->den_str : "1";
    return (pyb_copy_str_(num_buf, num_sz, ns) && pyb_copy_str_(den_buf, den_sz, ds)) ? 1 : 0;
}

static void pyb_format_flint_minpoly_(const FlintNfField *f, char *buf, size_t sz) {
    if (!buf || sz == 0u) return;
    buf[0] = '\0';
    if (!f || f->deg == 0u || f->deg > FLINT_SOLVE_MAX_DEG) {
        size_t pos = 0u;
        pyb_sb_put_(buf, sz, &pos, "z");
        return;
    }
    size_t pos = 0u;
    int first = 1;
    for (size_t idx = f->deg + 1u; idx > 0u; idx--) {
        size_t j = idx - 1u;
        char nbuf[256];
        char dbuf[64];
        if (pyb_bigrat_to_bufs_(&f->minpoly[j], nbuf, sizeof(nbuf), dbuf, sizeof(dbuf))) {
            pyb_fmt_poly_term_(buf, sz, &pos, &first, nbuf, (uint32_t)j);
        }
    }
    if (first) pyb_sb_put_(buf, sz, &pos, "0");
}

static int pyb_fill_flint_bigrat_(FlintBigRat *dst, const char *num_s, const char *den_s) {
    memset(dst, 0, sizeof(*dst));
    if (!pyb_is_valid_dec_str_(num_s, 0)) return 0;
    const char *ds = (den_s && den_s[0] != '\0') ? den_s : "1";
    if (!pyb_is_valid_dec_str_(ds, 1)) return 0;
    dst->exact_i64 = 0;
    dst->num = 0;
    dst->den = 1;
    dst->num_str = bq_strdup_(num_s);
    dst->den_str = bq_strdup_(ds);
    if (!dst->num_str || !dst->den_str) {
        bq_flint_bigrat_clear_(dst);
        return 0;
    }
    return 1;
}

static int pyb_parse_field_args_(uint32_t deg,
                                 const char *const *mp_num,
                                 const char *const *mp_den,
                                 const char *lo_num, const char *lo_den,
                                 const char *hi_num, const char *hi_den,
                                 FlintNfField *out) {
    memset(out, 0, sizeof(*out));
    if (deg < 1u || deg > FLINT_SOLVE_MAX_DEG || !mp_num) return 0;
    out->deg = (size_t)deg;
    for (uint32_t i = 0u; i <= deg; i++) {
        const char *ds = (mp_den && mp_den[i]) ? mp_den[i] : "1";
        if (!pyb_fill_flint_bigrat_(&out->minpoly[i], mp_num[i], ds)) {
            bq_flint_field_clear_(out);
            return 0;
        }
    }
    if (!pyb_fill_flint_bigrat_(&out->theta_lo, lo_num, lo_den) ||
        !pyb_fill_flint_bigrat_(&out->theta_hi, hi_num, hi_den)) {
        bq_flint_field_clear_(out);
        return 0;
    }
    return 1;
}

typedef struct {
    FlintPolySystem sys;
    FlintSolvePoly *eqs;
    FlintSolveTerm *eq_terms;
    FlintSolveIneq *ineqs;
    FlintSolveTerm *ineq_terms;
} PybBuiltSys_;

static void pyb_built_sys_free_(PybBuiltSys_ *b) {
    if (!b) return;
    free(b->eqs);
    free(b->eq_terms);
    free(b->ineqs);
    free(b->ineq_terms);
    memset(b, 0, sizeof(*b));
}

static int pyb_copy_term_(FlintSolveTerm *dst, const PybSolveTerm *src, uint32_t nvars) {
    memset(dst, 0, sizeof(*dst));
    if (src->num_str && src->num_str[0] != '\0') {
        if (!pyb_is_valid_dec_str_(src->num_str, 0)) return 0;
        const char *ds = (src->den_str && src->den_str[0] != '\0') ? src->den_str : "1";
        if (!pyb_is_valid_dec_str_(ds, 1)) return 0;
        dst->num = 0;
        dst->den = 1;
        dst->num_str = src->num_str;
        dst->den_str = ds;
    } else {
        int64_t d = (src->den == 0) ? 1 : src->den;
        if (d < 0) return 0;
        dst->num = src->num;
        dst->den = d;
        dst->num_str = NULL;
        dst->den_str = NULL;
    }
    for (uint32_t v = 0u; v < nvars; v++) {
        dst->exp[v] = src->exp[v];
    }
    return 1;
}

static int pyb_build_sys_(PybBuiltSys_ *out,
                          uint32_t nvars, uint32_t max_deg,
                          const PybSolveTerm *eq_terms, uint32_t n_eq_terms_total,
                          const uint32_t *eq_offsets, const uint32_t *eq_lens, uint32_t n_eqs,
                          const PybSolveTerm *ineq_terms, uint32_t n_ineq_terms_total,
                          const uint32_t *ineq_offsets, const uint32_t *ineq_lens,
                          const int32_t *ineq_kinds, uint32_t n_ineqs) {
    memset(out, 0, sizeof(*out));
    if (nvars < 1u || nvars > FLINT_SOLVE_MAX_VARS || max_deg > FLINT_SOLVE_MAX_DEG) {
        return FLINT_SOLVE_ERR_INPUT;
    }
    if (n_eqs > 0u && (!eq_offsets || !eq_lens)) return FLINT_SOLVE_ERR_INPUT;
    if (n_ineqs > 0u && (!ineq_offsets || !ineq_lens || !ineq_kinds)) return FLINT_SOLVE_ERR_INPUT;
    if (n_eq_terms_total > 0u && !eq_terms) return FLINT_SOLVE_ERR_INPUT;
    if (n_ineq_terms_total > 0u && !ineq_terms) return FLINT_SOLVE_ERR_INPUT;

    size_t max_sz = (size_t)-1;
    if ((size_t)n_eq_terms_total > max_sz / sizeof(FlintSolveTerm) ||
        (size_t)n_ineq_terms_total > max_sz / sizeof(FlintSolveTerm)) {
        return FLINT_SOLVE_ERR_OOM;
    }

    for (uint32_t i = 0u; i < n_eqs; i++) {
        size_t off = (size_t)eq_offsets[i];
        size_t len = (size_t)eq_lens[i];
        if (off > max_sz - len || off + len > (size_t)n_eq_terms_total) {
            return FLINT_SOLVE_ERR_INPUT;
        }
    }
    for (uint32_t i = 0u; i < n_ineqs; i++) {
        size_t off = (size_t)ineq_offsets[i];
        size_t len = (size_t)ineq_lens[i];
        if (off > max_sz - len || off + len > (size_t)n_ineq_terms_total) {
            return FLINT_SOLVE_ERR_INPUT;
        }
        if (ineq_kinds[i] != (int32_t)FLINT_INEQ_GT &&
            ineq_kinds[i] != (int32_t)FLINT_INEQ_GE &&
            ineq_kinds[i] != (int32_t)FLINT_INEQ_NE) {
            return FLINT_SOLVE_ERR_INPUT;
        }
    }

    if (n_eq_terms_total > 0u) {
        out->eq_terms = (FlintSolveTerm *)calloc(n_eq_terms_total, sizeof(FlintSolveTerm));
        if (!out->eq_terms) return FLINT_SOLVE_ERR_OOM;
        for (uint32_t t = 0u; t < n_eq_terms_total; t++) {
            if (!pyb_copy_term_(&out->eq_terms[t], &eq_terms[t], nvars)) {
                pyb_built_sys_free_(out);
                return FLINT_SOLVE_ERR_INPUT;
            }
        }
    }
    if (n_eqs > 0u) {
        out->eqs = (FlintSolvePoly *)calloc(n_eqs, sizeof(FlintSolvePoly));
        if (!out->eqs) {
            pyb_built_sys_free_(out);
            return FLINT_SOLVE_ERR_OOM;
        }
        for (uint32_t i = 0u; i < n_eqs; i++) {
            out->eqs[i].terms = (eq_lens[i] > 0u) ? (out->eq_terms + eq_offsets[i]) : NULL;
            out->eqs[i].n_terms = (size_t)eq_lens[i];
        }
    }
    if (n_ineq_terms_total > 0u) {
        out->ineq_terms = (FlintSolveTerm *)calloc(n_ineq_terms_total, sizeof(FlintSolveTerm));
        if (!out->ineq_terms) {
            pyb_built_sys_free_(out);
            return FLINT_SOLVE_ERR_OOM;
        }
        for (uint32_t t = 0u; t < n_ineq_terms_total; t++) {
            if (!pyb_copy_term_(&out->ineq_terms[t], &ineq_terms[t], nvars)) {
                pyb_built_sys_free_(out);
                return FLINT_SOLVE_ERR_INPUT;
            }
        }
    }
    if (n_ineqs > 0u) {
        out->ineqs = (FlintSolveIneq *)calloc(n_ineqs, sizeof(FlintSolveIneq));
        if (!out->ineqs) {
            pyb_built_sys_free_(out);
            return FLINT_SOLVE_ERR_OOM;
        }
        for (uint32_t i = 0u; i < n_ineqs; i++) {
            out->ineqs[i].poly.terms = (ineq_lens[i] > 0u) ? (out->ineq_terms + ineq_offsets[i]) : NULL;
            out->ineqs[i].poly.n_terms = (size_t)ineq_lens[i];
            out->ineqs[i].kind = (FlintIneqKind)ineq_kinds[i];
        }
    }

    out->sys.nvars = nvars;
    out->sys.eqs = out->eqs;
    out->sys.n_eqs = (size_t)n_eqs;
    out->sys.ineqs = out->ineqs;
    out->sys.n_ineqs = (size_t)n_ineqs;
    out->sys.max_deg = (size_t)max_deg;
    return FLINT_SOLVE_OK;
}

/* ============================================================================
 * 3. Direct `flint_solve` FFI Entrypoints
 * ============================================================================ */

PYB_API void *pyb_flint_solve_system(uint32_t nvars, uint32_t max_deg,
                                     const PybSolveTerm *eq_terms, uint32_t n_eq_terms_total,
                                     const uint32_t *eq_offsets, const uint32_t *eq_lens,
                                     uint32_t n_eqs,
                                     const PybSolveTerm *ineq_terms, uint32_t n_ineq_terms_total,
                                     const uint32_t *ineq_offsets, const uint32_t *ineq_lens,
                                     const int32_t *ineq_kinds, uint32_t n_ineqs,
                                     int32_t *rc_out) {
    if (rc_out) *rc_out = FLINT_SOLVE_ERR_INPUT;
    PybBuiltSys_ bsys;
    int brc = pyb_build_sys_(
        &bsys, nvars, max_deg,
        eq_terms, n_eq_terms_total, eq_offsets, eq_lens, n_eqs,
        ineq_terms, n_ineq_terms_total, ineq_offsets, ineq_lens, ineq_kinds, n_ineqs
    );
    if (brc != FLINT_SOLVE_OK) {
        if (rc_out) *rc_out = (int32_t)brc;
        return NULL;
    }

    PybSolveHandle *h = (PybSolveHandle *)calloc(1u, sizeof(PybSolveHandle));
    if (!h) {
        pyb_built_sys_free_(&bsys);
        if (rc_out) *rc_out = FLINT_SOLVE_ERR_OOM;
        return NULL;
    }

    int rc = flint_solve_system(&bsys.sys, &h->res);
    h->rc = (int32_t)rc;
    if (rc != FLINT_SOLVE_OK) {
        flint_solve_result_free(&h->res);
        free(h);
        pyb_built_sys_free_(&bsys);
        if (rc_out) *rc_out = (int32_t)rc;
        return NULL;
    }

    h->all_certified = 1;
    if (h->res.n_roots > 0u) {
        h->rur_cert_ok = (int32_t *)calloc(h->res.n_roots, sizeof(int32_t));
        if (!h->rur_cert_ok) {
            flint_solve_result_free(&h->res);
            free(h);
            pyb_built_sys_free_(&bsys);
            if (rc_out) *rc_out = FLINT_SOLVE_ERR_OOM;
            return NULL;
        }
        for (size_t r = 0u; r < h->res.n_roots; r++) {
            int crc = flint_solve_check_rur_cert(&bsys.sys, &h->res.roots[r]);
            h->rur_cert_ok[r] = (crc == FLINT_SOLVE_OK) ? 1 : 0;
            if (!h->rur_cert_ok[r]) h->all_certified = 0;
        }
    }

    pyb_built_sys_free_(&bsys);
    if (rc_out) *rc_out = FLINT_SOLVE_OK;
    return (void *)h;
}

PYB_API void pyb_solve_res_free(void *h_in) {
    if (!h_in) return;
    PybSolveHandle *h = (PybSolveHandle *)h_in;
    flint_solve_result_free(&h->res);
    free(h->rur_cert_ok);
    free(h);
}

PYB_API int32_t pyb_solve_res_summary(const void *h_in,
                                      uint32_t *n_roots_out,
                                      int32_t *is_zero_dim_out,
                                      uint32_t *qdim_out,
                                      int32_t *all_cert_out) {
    if (!h_in) return 0;
    const PybSolveHandle *h = (const PybSolveHandle *)h_in;
    if (n_roots_out) *n_roots_out = (uint32_t)h->res.n_roots;
    if (is_zero_dim_out) *is_zero_dim_out = (int32_t)h->res.is_zero_dim;
    if (qdim_out) *qdim_out = (uint32_t)h->res.quotient_dim;
    if (all_cert_out) *all_cert_out = h->all_certified;
    return 1;
}

PYB_API int32_t pyb_solve_res_root_info(const void *h_in, uint32_t root_idx,
                                        uint32_t *deg_out, uint32_t *nvars_out,
                                        int32_t *rur_cert_ok_out, double *theta_approx_out) {
    if (!h_in) return 0;
    const PybSolveHandle *h = (const PybSolveHandle *)h_in;
    if ((size_t)root_idx >= h->res.n_roots) return 0;
    const FlintSolveRoot *rt = &h->res.roots[root_idx];
    if (deg_out) *deg_out = (uint32_t)rt->field.deg;
    if (nvars_out) *nvars_out = (uint32_t)rt->nvars;
    if (rur_cert_ok_out) *rur_cert_ok_out = h->rur_cert_ok ? h->rur_cert_ok[root_idx] : 0;
    if (theta_approx_out) *theta_approx_out = rt->field.theta_approx;
    return 1;
}

PYB_API int32_t pyb_solve_res_root_minpoly(const void *h_in, uint32_t root_idx, uint32_t coeff_idx,
                                           char *num_buf, size_t num_sz,
                                           char *den_buf, size_t den_sz) {
    if (!h_in) return 0;
    const PybSolveHandle *h = (const PybSolveHandle *)h_in;
    if ((size_t)root_idx >= h->res.n_roots) return 0;
    const FlintSolveRoot *rt = &h->res.roots[root_idx];
    if ((size_t)coeff_idx > rt->field.deg || (size_t)coeff_idx > FLINT_SOLVE_MAX_DEG) return 0;
    return pyb_bigrat_to_bufs_(&rt->field.minpoly[coeff_idx], num_buf, num_sz, den_buf, den_sz);
}

PYB_API int32_t pyb_solve_res_root_minpoly_str(const void *h_in, uint32_t root_idx,
                                               char *buf, size_t sz) {
    if (!h_in || !buf || sz == 0u) return 0;
    const PybSolveHandle *h = (const PybSolveHandle *)h_in;
    if ((size_t)root_idx >= h->res.n_roots) return 0;
    pyb_format_flint_minpoly_(&h->res.roots[root_idx].field, buf, sz);
    return 1;
}

PYB_API int32_t pyb_solve_res_root_bracket(const void *h_in, uint32_t root_idx, int32_t is_hi,
                                           char *num_buf, size_t num_sz,
                                           char *den_buf, size_t den_sz) {
    if (!h_in) return 0;
    const PybSolveHandle *h = (const PybSolveHandle *)h_in;
    if ((size_t)root_idx >= h->res.n_roots) return 0;
    const FlintNfField *f = &h->res.roots[root_idx].field;
    return pyb_bigrat_to_bufs_(is_hi ? &f->theta_hi : &f->theta_lo, num_buf, num_sz, den_buf, den_sz);
}

PYB_API int32_t pyb_solve_res_root_coord(const void *h_in, uint32_t root_idx,
                                         uint32_t var_idx, uint32_t pow_idx,
                                         char *num_buf, size_t num_sz,
                                         char *den_buf, size_t den_sz) {
    if (!h_in) return 0;
    const PybSolveHandle *h = (const PybSolveHandle *)h_in;
    if ((size_t)root_idx >= h->res.n_roots) return 0;
    const FlintSolveRoot *rt = &h->res.roots[root_idx];
    if (!rt->coords || (size_t)var_idx >= rt->nvars || (size_t)pow_idx >= rt->field.deg) return 0;
    size_t idx = (size_t)var_idx * rt->field.deg + (size_t)pow_idx;
    return pyb_bigrat_to_bufs_(&rt->coords[idx], num_buf, num_sz, den_buf, den_sz);
}

PYB_API int32_t pyb_solve_res_root_approx(const void *h_in, uint32_t root_idx,
                                          uint32_t var_idx, double *val_out) {
    if (!h_in || !val_out) return 0;
    const PybSolveHandle *h = (const PybSolveHandle *)h_in;
    if ((size_t)root_idx >= h->res.n_roots) return 0;
    const FlintSolveRoot *rt = &h->res.roots[root_idx];
    if (!rt->approx_vals || (size_t)var_idx >= rt->nvars) return 0;
    *val_out = rt->approx_vals[var_idx];
    return 1;
}

PYB_API void *pyb_flint_nf_join_primitive(uint32_t deg_a,
                                          const char *const *mp_a_num, const char *const *mp_a_den,
                                          const char *lo_a_num, const char *lo_a_den,
                                          const char *hi_a_num, const char *hi_a_den,
                                          uint32_t deg_b,
                                          const char *const *mp_b_num, const char *const *mp_b_den,
                                          const char *lo_b_num, const char *lo_b_den,
                                          const char *hi_b_num, const char *hi_b_den,
                                          int32_t *rc_out) {
    if (rc_out) *rc_out = FLINT_SOLVE_ERR_INPUT;
    FlintNfField fa, fb;
    if (!pyb_parse_field_args_(deg_a, mp_a_num, mp_a_den, lo_a_num, lo_a_den, hi_a_num, hi_a_den, &fa)) {
        return NULL;
    }
    if (!pyb_parse_field_args_(deg_b, mp_b_num, mp_b_den, lo_b_num, lo_b_den, hi_b_num, hi_b_den, &fb)) {
        bq_flint_field_clear_(&fa);
        return NULL;
    }

    PybJoinHandle *jh = (PybJoinHandle *)calloc(1u, sizeof(PybJoinHandle));
    if (!jh) {
        bq_flint_field_clear_(&fb);
        bq_flint_field_clear_(&fa);
        if (rc_out) *rc_out = FLINT_SOLVE_ERR_OOM;
        return NULL;
    }

    int rc = flint_nf_join_primitive(&fa, &fb, &jh->out);
    bq_flint_field_clear_(&fb);
    bq_flint_field_clear_(&fa);
    jh->rc = (int32_t)rc;
    if (rc_out) *rc_out = (int32_t)rc;
    if (rc != FLINT_SOLVE_OK) {
        flint_nf_join_free(&jh->out);
        free(jh);
        return NULL;
    }
    return (void *)jh;
}

PYB_API void pyb_nf_join_free(void *jh_in) {
    if (!jh_in) return;
    PybJoinHandle *jh = (PybJoinHandle *)jh_in;
    flint_nf_join_free(&jh->out);
    free(jh);
}

PYB_API int32_t pyb_nf_join_info(const void *jh_in, uint32_t *deg_out, double *theta_approx_out,
                                 char *mp_str_buf, size_t mp_str_sz) {
    if (!jh_in) return 0;
    const PybJoinHandle *jh = (const PybJoinHandle *)jh_in;
    if (deg_out) *deg_out = (uint32_t)jh->out.joined.deg;
    if (theta_approx_out) *theta_approx_out = jh->out.joined.theta_approx;
    if (mp_str_buf && mp_str_sz > 0u) {
        pyb_format_flint_minpoly_(&jh->out.joined, mp_str_buf, mp_str_sz);
    }
    return 1;
}

PYB_API int32_t pyb_nf_join_minpoly(const void *jh_in, uint32_t coeff_idx,
                                    char *num_buf, size_t num_sz,
                                    char *den_buf, size_t den_sz) {
    if (!jh_in) return 0;
    const PybJoinHandle *jh = (const PybJoinHandle *)jh_in;
    if ((size_t)coeff_idx > jh->out.joined.deg || (size_t)coeff_idx > FLINT_SOLVE_MAX_DEG) return 0;
    return pyb_bigrat_to_bufs_(&jh->out.joined.minpoly[coeff_idx], num_buf, num_sz, den_buf, den_sz);
}

PYB_API int32_t pyb_nf_join_bracket(const void *jh_in, int32_t is_hi,
                                    char *num_buf, size_t num_sz,
                                    char *den_buf, size_t den_sz) {
    if (!jh_in) return 0;
    const PybJoinHandle *jh = (const PybJoinHandle *)jh_in;
    return pyb_bigrat_to_bufs_(
        is_hi ? &jh->out.joined.theta_hi : &jh->out.joined.theta_lo,
        num_buf, num_sz, den_buf, den_sz
    );
}

PYB_API int32_t pyb_nf_join_embed(const void *jh_in, int32_t which, uint32_t pow_idx,
                                  char *num_buf, size_t num_sz,
                                  char *den_buf, size_t den_sz) {
    if (!jh_in) return 0;
    const PybJoinHandle *jh = (const PybJoinHandle *)jh_in;
    if ((size_t)pow_idx >= jh->out.joined.deg) return 0;
    const FlintBigRat *arr = (which == 0) ? jh->out.a_in_joined : jh->out.b_in_joined;
    if (!arr) return 0;
    return pyb_bigrat_to_bufs_(&arr[pow_idx], num_buf, num_sz, den_buf, den_sz);
}

PYB_API int32_t pyb_flint_nf_eval_sign(uint32_t deg,
                                       const char *const *mp_num, const char *const *mp_den,
                                       const char *lo_num, const char *lo_den,
                                       const char *hi_num, const char *hi_den,
                                       const char *const *poly_num, const char *const *poly_den,
                                       uint32_t poly_len,
                                       int32_t *sgn_out) {
    if (!sgn_out || poly_len > 256u) return FLINT_SOLVE_ERR_INPUT;
    if (poly_len > 0u && !poly_num) return FLINT_SOLVE_ERR_INPUT;
    *sgn_out = 0;

    FlintNfField nf;
    if (!pyb_parse_field_args_(deg, mp_num, mp_den, lo_num, lo_den, hi_num, hi_den, &nf)) {
        return FLINT_SOLVE_ERR_INPUT;
    }
    FlintBigRat *poly = (poly_len > 0u) ? (FlintBigRat *)calloc(poly_len, sizeof(FlintBigRat)) : NULL;
    if (poly_len > 0u && !poly) {
        bq_flint_field_clear_(&nf);
        return FLINT_SOLVE_ERR_OOM;
    }
    for (uint32_t i = 0u; i < poly_len; i++) {
        const char *ds = (poly_den && poly_den[i]) ? poly_den[i] : "1";
        if (!pyb_fill_flint_bigrat_(&poly[i], poly_num[i], ds)) {
            for (uint32_t k = 0u; k < i; k++) bq_flint_bigrat_clear_(&poly[k]);
            free(poly);
            bq_flint_field_clear_(&nf);
            return FLINT_SOLVE_ERR_INPUT;
        }
    }

    int sgn = 0;
    int rc = flint_nf_eval_sign(&nf, poly, (size_t)poly_len, &sgn);
    if (rc == FLINT_SOLVE_OK) *sgn_out = (int32_t)sgn;

    for (uint32_t i = 0u; i < poly_len; i++) bq_flint_bigrat_clear_(&poly[i]);
    free(poly);
    bq_flint_field_clear_(&nf);
    return (int32_t)rc;
}

PYB_API int32_t pyb_flint_solve_check_rur_cert(uint32_t nvars, uint32_t max_deg,
                                               const PybSolveTerm *eq_terms, uint32_t n_eq_terms_total,
                                               const uint32_t *eq_offsets, const uint32_t *eq_lens,
                                               uint32_t n_eqs,
                                               const PybSolveTerm *ineq_terms, uint32_t n_ineq_terms_total,
                                               const uint32_t *ineq_offsets, const uint32_t *ineq_lens,
                                               const int32_t *ineq_kinds, uint32_t n_ineqs,
                                               uint32_t root_deg,
                                               const char *const *mp_num, const char *const *mp_den,
                                               const char *lo_num, const char *lo_den,
                                               const char *hi_num, const char *hi_den,
                                               const char *const *coords_num,
                                               const char *const *coords_den,
                                               uint32_t n_coords) {
    PybBuiltSys_ bsys;
    int brc = pyb_build_sys_(
        &bsys, nvars, max_deg,
        eq_terms, n_eq_terms_total, eq_offsets, eq_lens, n_eqs,
        ineq_terms, n_ineq_terms_total, ineq_offsets, ineq_lens, ineq_kinds, n_ineqs
    );
    if (brc != FLINT_SOLVE_OK) return (int32_t)brc;

    if (root_deg < 1u || root_deg > FLINT_SOLVE_MAX_DEG ||
        (size_t)n_coords != (size_t)nvars * (size_t)root_deg || !coords_num) {
        pyb_built_sys_free_(&bsys);
        return FLINT_SOLVE_ERR_INPUT;
    }

    FlintSolveRoot root;
    memset(&root, 0, sizeof(root));
    if (!pyb_parse_field_args_(root_deg, mp_num, mp_den, lo_num, lo_den, hi_num, hi_den, &root.field)) {
        pyb_built_sys_free_(&bsys);
        return FLINT_SOLVE_ERR_INPUT;
    }
    root.nvars = (size_t)nvars;
    root.coords = (FlintBigRat *)calloc(n_coords, sizeof(FlintBigRat));
    if (!root.coords) {
        bq_flint_field_clear_(&root.field);
        pyb_built_sys_free_(&bsys);
        return FLINT_SOLVE_ERR_OOM;
    }
    for (uint32_t i = 0u; i < n_coords; i++) {
        const char *ds = (coords_den && coords_den[i]) ? coords_den[i] : "1";
        if (!pyb_fill_flint_bigrat_(&root.coords[i], coords_num[i], ds)) {
            for (uint32_t k = 0u; k < i; k++) bq_flint_bigrat_clear_(&root.coords[k]);
            free(root.coords);
            bq_flint_field_clear_(&root.field);
            pyb_built_sys_free_(&bsys);
            return FLINT_SOLVE_ERR_INPUT;
        }
    }

    int rc = flint_solve_check_rur_cert(&bsys.sys, &root);

    for (uint32_t i = 0u; i < n_coords; i++) bq_flint_bigrat_clear_(&root.coords[i]);
    free(root.coords);
    bq_flint_field_clear_(&root.field);
    pyb_built_sys_free_(&bsys);
    return (int32_t)rc;
}

#ifdef PYBREP_HAVE_DM_OWEN
typedef struct {
    BrepSparsePolySystem sys;
    BrepSparsePoly      *eqs;
    BrepSparseTerm      *eq_terms;
    BrepSparseVarPow    *eq_vps;
    BrepSparseIneq      *ineqs;
    BrepSparseTerm      *ineq_terms;
    BrepSparseVarPow    *ineq_vps;
} PybBuiltSparseSys_;

static void pyb_built_sparse_sys_free_(PybBuiltSparseSys_ *b) {
    if (!b) return;
    free(b->eqs); free(b->eq_terms); free(b->eq_vps);
    free(b->ineqs); free(b->ineq_terms); free(b->ineq_vps);
    memset(b, 0, sizeof(*b));
}

static int pyb_copy_sparse_term_(BrepSparseTerm *dst, const PybSparseTerm *src,
                                 const BrepSparseVarPow *vp_base, uint32_t n_vps_total) {
    memset(dst, 0, sizeof(*dst));
    if (src->num_str && src->num_str[0] != '\0') {
        if (!pyb_is_valid_dec_str_(src->num_str, 0)) return 0;
        const char *ds = (src->den_str && src->den_str[0] != '\0') ? src->den_str : "1";
        if (!pyb_is_valid_dec_str_(ds, 1)) return 0;
        dst->num = 0; dst->den = 1; dst->num_str = src->num_str; dst->den_str = ds;
    } else {
        int64_t d = (src->den == 0) ? 1 : src->den;
        if (d < 0) return 0;
        dst->num = src->num; dst->den = d;
    }
    if ((size_t)src->vp_offset > (size_t)n_vps_total ||
        (size_t)src->vp_len > (size_t)n_vps_total - (size_t)src->vp_offset) return 0;
    dst->exps = (src->vp_len > 0u) ? (vp_base + src->vp_offset) : NULL;
    dst->n_exps = (size_t)src->vp_len;
    return 1;
}

static int pyb_build_sparse_sys_(PybBuiltSparseSys_ *out,
                                 uint32_t nvars, uint32_t max_deg,
                                 const PybSparseVarPow *eq_vps, uint32_t n_eq_vps,
                                 const PybSparseTerm *eq_terms, uint32_t n_eq_terms,
                                 const uint32_t *eq_offsets, const uint32_t *eq_lens, uint32_t n_eqs,
                                 const PybSparseVarPow *ineq_vps, uint32_t n_ineq_vps,
                                 const PybSparseTerm *ineq_terms, uint32_t n_ineq_terms,
                                 const uint32_t *ineq_offsets, const uint32_t *ineq_lens,
                                 const int32_t *ineq_kinds, uint32_t n_ineqs) {
    memset(out, 0, sizeof(*out));
    if (nvars < 1u || nvars > BREP_DM_MAX_VARS || max_deg > FLINT_SOLVE_MAX_DEG) {
        return FLINT_SOLVE_ERR_INPUT;
    }
    if ((n_eqs > 0u && (!eq_offsets || !eq_lens)) ||
        (n_ineqs > 0u && (!ineq_offsets || !ineq_lens || !ineq_kinds)) ||
        (n_eq_terms > 0u && !eq_terms) || (n_eq_vps > 0u && !eq_vps) ||
        (n_ineq_terms > 0u && !ineq_terms) || (n_ineq_vps > 0u && !ineq_vps)) {
        return FLINT_SOLVE_ERR_INPUT;
    }
    for (uint32_t i = 0u; i < n_eqs; i++) {
        if ((size_t)eq_offsets[i] > (size_t)n_eq_terms ||
            (size_t)eq_lens[i] > (size_t)n_eq_terms - (size_t)eq_offsets[i]) {
            return FLINT_SOLVE_ERR_INPUT;
        }
    }
    for (uint32_t i = 0u; i < n_ineqs; i++) {
        if ((size_t)ineq_offsets[i] > (size_t)n_ineq_terms ||
            (size_t)ineq_lens[i] > (size_t)n_ineq_terms - (size_t)ineq_offsets[i] ||
            (ineq_kinds[i] != (int32_t)FLINT_INEQ_GT &&
             ineq_kinds[i] != (int32_t)FLINT_INEQ_GE &&
             ineq_kinds[i] != (int32_t)FLINT_INEQ_NE)) {
            return FLINT_SOLVE_ERR_INPUT;
        }
    }
    if (n_eq_vps > 0u) {
        out->eq_vps = (BrepSparseVarPow *)calloc(n_eq_vps, sizeof(BrepSparseVarPow));
        if (!out->eq_vps) goto fail_oom;
        for (uint32_t i = 0u; i < n_eq_vps; i++) {
            if (eq_vps[i].var >= nvars || eq_vps[i].exp > 64u) goto fail_inp;
            out->eq_vps[i].var = eq_vps[i].var;
            out->eq_vps[i].exp = eq_vps[i].exp;
        }
    }
    if (n_eq_terms > 0u) {
        out->eq_terms = (BrepSparseTerm *)calloc(n_eq_terms, sizeof(BrepSparseTerm));
        if (!out->eq_terms) goto fail_oom;
        for (uint32_t i = 0u; i < n_eq_terms; i++) {
            if (!pyb_copy_sparse_term_(&out->eq_terms[i], &eq_terms[i], out->eq_vps, n_eq_vps)) {
                goto fail_inp;
            }
        }
    }
    if (n_eqs > 0u) {
        out->eqs = (BrepSparsePoly *)calloc(n_eqs, sizeof(BrepSparsePoly));
        if (!out->eqs) goto fail_oom;
        for (uint32_t i = 0u; i < n_eqs; i++) {
            out->eqs[i].terms = (eq_lens[i] > 0u) ? (out->eq_terms + eq_offsets[i]) : NULL;
            out->eqs[i].n_terms = (size_t)eq_lens[i];
        }
    }
    if (n_ineq_vps > 0u) {
        out->ineq_vps = (BrepSparseVarPow *)calloc(n_ineq_vps, sizeof(BrepSparseVarPow));
        if (!out->ineq_vps) goto fail_oom;
        for (uint32_t i = 0u; i < n_ineq_vps; i++) {
            if (ineq_vps[i].var >= nvars || ineq_vps[i].exp > 64u) goto fail_inp;
            out->ineq_vps[i].var = ineq_vps[i].var;
            out->ineq_vps[i].exp = ineq_vps[i].exp;
        }
    }
    if (n_ineq_terms > 0u) {
        out->ineq_terms = (BrepSparseTerm *)calloc(n_ineq_terms, sizeof(BrepSparseTerm));
        if (!out->ineq_terms) goto fail_oom;
        for (uint32_t i = 0u; i < n_ineq_terms; i++) {
            if (!pyb_copy_sparse_term_(&out->ineq_terms[i], &ineq_terms[i], out->ineq_vps, n_ineq_vps)) {
                goto fail_inp;
            }
        }
    }
    if (n_ineqs > 0u) {
        out->ineqs = (BrepSparseIneq *)calloc(n_ineqs, sizeof(BrepSparseIneq));
        if (!out->ineqs) goto fail_oom;
        for (uint32_t i = 0u; i < n_ineqs; i++) {
            out->ineqs[i].poly.terms = (ineq_lens[i] > 0u) ? (out->ineq_terms + ineq_offsets[i]) : NULL;
            out->ineqs[i].poly.n_terms = (size_t)ineq_lens[i];
            out->ineqs[i].kind = (FlintIneqKind)ineq_kinds[i];
        }
    }
    out->sys.nvars = nvars;
    out->sys.eqs = out->eqs;
    out->sys.n_eqs = (size_t)n_eqs;
    out->sys.ineqs = out->ineqs;
    out->sys.n_ineqs = (size_t)n_ineqs;
    out->sys.max_deg = (size_t)max_deg;
    return FLINT_SOLVE_OK;
fail_inp:
    pyb_built_sparse_sys_free_(out);
    return FLINT_SOLVE_ERR_INPUT;
fail_oom:
    pyb_built_sparse_sys_free_(out);
    return FLINT_SOLVE_ERR_OOM;
}

PYB_API void *pyb_flint_solve_system_dm(uint32_t nvars, uint32_t max_deg,
                                        const PybSparseVarPow *eq_vps, uint32_t n_eq_vps,
                                        const PybSparseTerm *eq_terms, uint32_t n_eq_terms,
                                        const uint32_t *eq_offsets, const uint32_t *eq_lens,
                                        uint32_t n_eqs,
                                        const PybSparseVarPow *ineq_vps, uint32_t n_ineq_vps,
                                        const PybSparseTerm *ineq_terms, uint32_t n_ineq_terms,
                                        const uint32_t *ineq_offsets, const uint32_t *ineq_lens,
                                        const int32_t *ineq_kinds, uint32_t n_ineqs,
                                        PybDmStats *stats_out,
                                        int32_t *rc_out) {
    if (rc_out) *rc_out = FLINT_SOLVE_ERR_INPUT;
    if (stats_out) memset(stats_out, 0, sizeof(*stats_out));
    PybBuiltSparseSys_ bsys;
    int brc = pyb_build_sparse_sys_(
        &bsys, nvars, max_deg,
        eq_vps, n_eq_vps, eq_terms, n_eq_terms, eq_offsets, eq_lens, n_eqs,
        ineq_vps, n_ineq_vps, ineq_terms, n_ineq_terms, ineq_offsets, ineq_lens, ineq_kinds, n_ineqs
    );
    if (brc != FLINT_SOLVE_OK) { if (rc_out) *rc_out = (int32_t)brc; return NULL; }
    PybSolveHandle *h = (PybSolveHandle *)calloc(1u, sizeof(PybSolveHandle));
    if (!h) { pyb_built_sparse_sys_free_(&bsys); if (rc_out) *rc_out = FLINT_SOLVE_ERR_OOM; return NULL; }

    BrepDmStats dms;
    memset(&dms, 0, sizeof(dms));
    int rc = brep_dm_solve_system(&bsys.sys, &h->res, &dms);
    h->rc = (int32_t)rc;
    if (rc != FLINT_SOLVE_OK) {
        flint_solve_result_free(&h->res); free(h); pyb_built_sparse_sys_free_(&bsys);
        if (rc_out) *rc_out = (int32_t)rc;
        return NULL;
    }
    if (stats_out) {
        stats_out->n_linear_elim = (uint32_t)dms.n_linear_elim;
        stats_out->n_scc_blocks = (uint32_t)dms.n_scc_blocks;
        stats_out->max_block_vars = (uint32_t)dms.max_block_vars;
        stats_out->max_block_eqs = (uint32_t)dms.max_block_eqs;
        stats_out->n_nf_joins = (uint32_t)dms.n_nf_joins;
    }
    h->all_certified = 1;
    if (h->res.n_roots > 0u) {
        h->rur_cert_ok = (int32_t *)calloc(h->res.n_roots, sizeof(int32_t));
        if (!h->rur_cert_ok) {
            flint_solve_result_free(&h->res); free(h); pyb_built_sparse_sys_free_(&bsys);
            if (rc_out) *rc_out = FLINT_SOLVE_ERR_OOM;
            return NULL;
        }
        for (size_t r = 0u; r < h->res.n_roots; r++) {
            int crc = brep_dm_check_rur_cert_sparse(&bsys.sys, &h->res.roots[r]);
            h->rur_cert_ok[r] = (crc == FLINT_SOLVE_OK) ? 1 : 0;
            if (!h->rur_cert_ok[r]) h->all_certified = 0;
        }
    }
    pyb_built_sparse_sys_free_(&bsys);
    if (rc_out) *rc_out = FLINT_SOLVE_OK;
    return (void *)h;
}

PYB_API int32_t pyb_flint_solve_check_rur_cert_sparse(
        uint32_t nvars, uint32_t max_deg,
        const PybSparseVarPow *eq_vps, uint32_t n_eq_vps,
        const PybSparseTerm *eq_terms, uint32_t n_eq_terms,
        const uint32_t *eq_offsets, const uint32_t *eq_lens, uint32_t n_eqs,
        const PybSparseVarPow *ineq_vps, uint32_t n_ineq_vps,
        const PybSparseTerm *ineq_terms, uint32_t n_ineq_terms,
        const uint32_t *ineq_offsets, const uint32_t *ineq_lens,
        const int32_t *ineq_kinds, uint32_t n_ineqs,
        uint32_t root_deg,
        const char *const *mp_num, const char *const *mp_den,
        const char *lo_num, const char *lo_den,
        const char *hi_num, const char *hi_den,
        const char *const *coords_num, const char *const *coords_den,
        uint32_t n_coords) {
    PybBuiltSparseSys_ bsys;
    int brc = pyb_build_sparse_sys_(
        &bsys, nvars, max_deg,
        eq_vps, n_eq_vps, eq_terms, n_eq_terms, eq_offsets, eq_lens, n_eqs,
        ineq_vps, n_ineq_vps, ineq_terms, n_ineq_terms, ineq_offsets, ineq_lens, ineq_kinds, n_ineqs
    );
    if (brc != FLINT_SOLVE_OK) return (int32_t)brc;
    if (root_deg < 1u || root_deg > FLINT_SOLVE_MAX_DEG ||
        (size_t)n_coords != (size_t)nvars * (size_t)root_deg || !coords_num) {
        pyb_built_sparse_sys_free_(&bsys);
        return FLINT_SOLVE_ERR_INPUT;
    }
    FlintSolveRoot root;
    memset(&root, 0, sizeof(root));
    if (!pyb_parse_field_args_(root_deg, mp_num, mp_den, lo_num, lo_den, hi_num, hi_den, &root.field)) {
        pyb_built_sparse_sys_free_(&bsys);
        return FLINT_SOLVE_ERR_INPUT;
    }
    root.nvars = (size_t)nvars;
    root.coords = (FlintBigRat *)calloc(n_coords, sizeof(FlintBigRat));
    if (!root.coords) {
        bq_flint_field_clear_(&root.field); pyb_built_sparse_sys_free_(&bsys);
        return FLINT_SOLVE_ERR_OOM;
    }
    for (uint32_t i = 0u; i < n_coords; i++) {
        const char *ds = (coords_den && coords_den[i]) ? coords_den[i] : "1";
        if (!pyb_fill_flint_bigrat_(&root.coords[i], coords_num[i], ds)) {
            for (uint32_t k = 0u; k < i; k++) bq_flint_bigrat_clear_(&root.coords[k]);
            free(root.coords); bq_flint_field_clear_(&root.field); pyb_built_sparse_sys_free_(&bsys);
            return FLINT_SOLVE_ERR_INPUT;
        }
    }
    int rc = brep_dm_check_rur_cert_sparse(&bsys.sys, &root);
    for (uint32_t i = 0u; i < n_coords; i++) bq_flint_bigrat_clear_(&root.coords[i]);
    free(root.coords); bq_flint_field_clear_(&root.field); pyb_built_sparse_sys_free_(&bsys);
    return (int32_t)rc;
}
#endif /* PYBREP_HAVE_DM_OWEN */

/* ============================================================================
 * 4. Opaque BqAlgPool & BREP_NF_PRIMITIVE (deg <= 16) Geometry Bridge
 * ============================================================================ */

static BqAlg pyb_to_bq_alg_(PybAlgHandle h) {
    if (!h.valid) return bq_alg_invalid();
    BqAlg a;
    a.field_id = (size_t)h.field_id;
    a.elem_id = (size_t)h.elem_id;
    return a;
}

static void pyb_from_bq_alg_(PybAlgHandle *out, BqAlg a) {
    if (!out) return;
    if (bq_alg_is_valid(a)) {
        out->field_id = (uint64_t)a.field_id;
        out->elem_id = (uint64_t)a.elem_id;
        out->valid = 1;
        out->pad = 0;
    } else {
        memset(out, 0, sizeof(*out));
    }
}

PYB_API void *pyb_alg_pool_new(void) {
    BqAlgPool *pool = (BqAlgPool *)calloc(1u, sizeof(BqAlgPool));
    if (!pool) return NULL;
    if (!bq_alg_pool_init(pool)) {
        free(pool);
        return NULL;
    }
    return (void *)pool;
}

PYB_API void pyb_alg_pool_free(void *pool_in) {
    if (!pool_in) return;
    BqAlgPool *pool = (BqAlgPool *)pool_in;
    bq_alg_pool_free(pool);
    free(pool);
}

PYB_API int32_t pyb_alg_from_rat_str(void *pool_in, const char *num_str, const char *den_str,
                                     PybAlgHandle *out) {
    if (out) memset(out, 0, sizeof(*out));
    if (!pool_in || !out || !pyb_is_valid_dec_str_(num_str, 0)) return 0;
    const char *ds = (den_str && den_str[0] != '\0') ? den_str : "1";
    if (!pyb_is_valid_dec_str_(ds, 1)) return 0;
    BqAlg a = bq_alg_from_dec_rat((BqAlgPool *)pool_in, num_str, ds);
    pyb_from_bq_alg_(out, a);
    return bq_alg_is_valid(a) ? 1 : 0;
}

PYB_API int32_t pyb_alg_from_solve_root_var(void *pool_in, const void *solve_h_in,
                                            uint32_t root_idx, uint32_t var_idx,
                                            PybAlgHandle *out) {
    if (out) memset(out, 0, sizeof(*out));
    if (!pool_in || !solve_h_in || !out) return 0;
    BqAlgPool *pool = (BqAlgPool *)pool_in;
    const PybSolveHandle *sh = (const PybSolveHandle *)solve_h_in;
    if ((size_t)root_idx >= sh->res.n_roots) return 0;
    if (!sh->rur_cert_ok || !sh->rur_cert_ok[root_idx]) return 0;
    const FlintSolveRoot *rt = &sh->res.roots[root_idx];
    if (!rt->coords || (size_t)var_idx >= rt->nvars || rt->field.deg == 0u) return 0;

    BrepNumField nf;
    if (!bq_flint_field_to_nf_(&nf, &rt->field)) return 0;
    size_t fid = bq_alg_pool_add_field(pool, &nf);
    u32 deg = nf.deg;
    nf_clear_field(&nf);
    if (fid == BQ_ALG_INVALID_ID) return 0;

    BrepNfElem el;
    nfe_init(&el, deg);
    int ok = 1;
    for (u32 j = 0u; j < deg; j++) {
        BrepBigRat br;
        size_t cidx = (size_t)var_idx * rt->field.deg + (size_t)j;
        if (!bq_flint_bigrat_to_br_(&br, &rt->coords[cidx])) {
            br_clear(&br);
            ok = 0;
            break;
        }
        br_copy(bq_nfe_at(&el, j), &br);
        br_clear(&br);
    }
    BqAlg a = ok ? bq_alg_store(pool, fid, &el) : bq_alg_invalid();
    nfe_clear(&el);
    pyb_from_bq_alg_(out, a);
    return bq_alg_is_valid(a) ? 1 : 0;
}

PYB_API int32_t pyb_alg_from_field_poly(void *pool_in,
                                        uint32_t deg,
                                        const char *const *mp_num, const char *const *mp_den,
                                        const char *lo_num, const char *lo_den,
                                        const char *hi_num, const char *hi_den,
                                        const char *const *poly_num, const char *const *poly_den,
                                        uint32_t poly_len,
                                        PybAlgHandle *out) {
    if (out) memset(out, 0, sizeof(*out));
    if (!pool_in || !out || deg < 1u || deg > FLINT_SOLVE_MAX_DEG || poly_len != deg || !poly_num) {
        return 0;
    }
    FlintNfField ff;
    if (!pyb_parse_field_args_(deg, mp_num, mp_den, lo_num, lo_den, hi_num, hi_den, &ff)) return 0;
    BrepNumField nf;
    int nf_ok = bq_flint_field_to_nf_(&nf, &ff);
    bq_flint_field_clear_(&ff);
    if (!nf_ok) return 0;

    BqAlgPool *pool = (BqAlgPool *)pool_in;
    size_t fid = bq_alg_pool_add_field(pool, &nf);
    u32 nf_deg = nf.deg;
    nf_clear_field(&nf);
    if (fid == BQ_ALG_INVALID_ID || nf_deg != deg) return 0;

    BrepNfElem el;
    nfe_init(&el, nf_deg);
    int ok = 1;
    for (u32 j = 0u; j < nf_deg; j++) {
        const char *ds = (poly_den && poly_den[j]) ? poly_den[j] : "1";
        BrepBigRat br;
        if (!bq_br_from_dec_rat_(&br, poly_num[j], ds)) { br_clear(&br); ok = 0; break; }
        br_copy(bq_nfe_at(&el, j), &br);
        br_clear(&br);
    }
    BqAlg a = ok ? bq_alg_store(pool, fid, &el) : bq_alg_invalid();
    nfe_clear(&el);
    pyb_from_bq_alg_(out, a);
    return bq_alg_is_valid(a) ? 1 : 0;
}

PYB_API int32_t pyb_alg_add(void *pool_in, PybAlgHandle a, PybAlgHandle b, PybAlgHandle *out) {
    if (out) memset(out, 0, sizeof(*out));
    if (!pool_in || !out) return 0;
    BqAlg r = bq_alg_add((BqAlgPool *)pool_in, pyb_to_bq_alg_(a), pyb_to_bq_alg_(b));
    pyb_from_bq_alg_(out, r);
    return bq_alg_is_valid(r) ? 1 : 0;
}

PYB_API int32_t pyb_alg_sub(void *pool_in, PybAlgHandle a, PybAlgHandle b, PybAlgHandle *out) {
    if (out) memset(out, 0, sizeof(*out));
    if (!pool_in || !out) return 0;
    BqAlg r = bq_alg_sub((BqAlgPool *)pool_in, pyb_to_bq_alg_(a), pyb_to_bq_alg_(b));
    pyb_from_bq_alg_(out, r);
    return bq_alg_is_valid(r) ? 1 : 0;
}

PYB_API int32_t pyb_alg_mul(void *pool_in, PybAlgHandle a, PybAlgHandle b, PybAlgHandle *out) {
    if (out) memset(out, 0, sizeof(*out));
    if (!pool_in || !out) return 0;
    BqAlg r = bq_alg_mul((BqAlgPool *)pool_in, pyb_to_bq_alg_(a), pyb_to_bq_alg_(b));
    pyb_from_bq_alg_(out, r);
    return bq_alg_is_valid(r) ? 1 : 0;
}

PYB_API int32_t pyb_alg_neg(void *pool_in, PybAlgHandle a, PybAlgHandle *out) {
    if (out) memset(out, 0, sizeof(*out));
    if (!pool_in || !out) return 0;
    BqAlg r = bq_alg_neg((BqAlgPool *)pool_in, pyb_to_bq_alg_(a));
    pyb_from_bq_alg_(out, r);
    return bq_alg_is_valid(r) ? 1 : 0;
}

PYB_API int32_t pyb_alg_div(void *pool_in, PybAlgHandle a, PybAlgHandle b, PybAlgHandle *out) {
    if (out) memset(out, 0, sizeof(*out));
    if (!pool_in || !out) return 0;
    BqAlgPool *pool = (BqAlgPool *)pool_in;
    BqAlg in[2] = { pyb_to_bq_alg_(a), pyb_to_bq_alg_(b) };
    BqAlg emb[2];
    size_t fid = 0u;
    if (!bq_alg_unify_many(pool, in, 2u, &fid, emb)) return 0;
    const BrepNumField *nf = pool->fields[fid];
    const BrepNfElem *ea = pool->elems[emb[0].elem_id];
    const BrepNfElem *eb = pool->elems[emb[1].elem_id];
    if (nfe_sgn(nf, eb) == 0) return 0;
    BrepNfElem res;
    nfe_init(&res, nf->deg);
    bool div_ok = nfe_div(&res, nf, ea, eb);
    BqAlg r = div_ok ? bq_alg_store(pool, fid, &res) : bq_alg_invalid();
    nfe_clear(&res);
    pyb_from_bq_alg_(out, r);
    return bq_alg_is_valid(r) ? 1 : 0;
}

PYB_API int32_t pyb_alg_sqrt(void *pool_in, PybAlgHandle a, PybAlgHandle *out) {
    if (out) memset(out, 0, sizeof(*out));
    if (!pool_in || !out) return 0;
    BqAlg r = bq_alg_sqrt((BqAlgPool *)pool_in, pyb_to_bq_alg_(a));
    pyb_from_bq_alg_(out, r);
    return bq_alg_is_valid(r) ? 1 : 0;
}

PYB_API int32_t pyb_alg_sgn(const void *pool_in, PybAlgHandle a, int32_t *sgn_out) {
    if (!pool_in || !sgn_out) return 0;
    int s = 0;
    if (!bq_alg_sgn((const BqAlgPool *)pool_in, pyb_to_bq_alg_(a), &s)) return 0;
    *sgn_out = (int32_t)s;
    return 1;
}

PYB_API int32_t pyb_alg_to_double(const void *pool_in, PybAlgHandle a, double *val_out) {
    if (!pool_in || !val_out) return 0;
    const BqAlgPool *pool = (const BqAlgPool *)pool_in;
    BqAlg al = pyb_to_bq_alg_(a);
    if (!bq_alg_is_valid(al) || al.field_id >= pool->n_fields || al.elem_id >= pool->n_elems) {
        return 0;
    }
    *val_out = nfe_to_double(pool->fields[al.field_id], pool->elems[al.elem_id]);
    return 1;
}

PYB_API int32_t pyb_alg_field_info(const void *pool_in, PybAlgHandle a,
                                   uint32_t *kind_out, uint32_t *deg_out,
                                   char *mp_buf, size_t mp_sz) {
    if (!pool_in) return 0;
    const BqAlgPool *pool = (const BqAlgPool *)pool_in;
    BqAlg al = pyb_to_bq_alg_(a);
    if (!bq_alg_is_valid(al) || al.field_id >= pool->n_fields) return 0;
    const BrepNumField *nf = pool->fields[al.field_id];
    if (kind_out) *kind_out = (uint32_t)nf->kind;
    if (deg_out) *deg_out = (uint32_t)nf->deg;
    if (mp_buf && mp_sz > 0u) pyb_format_nf_minpoly_(nf, mp_buf, mp_sz);
    return 1;
}

PYB_API void *pyb_make_box3_alg(void *pool_in,
                                PybAlgHandle x0, PybAlgHandle y0, PybAlgHandle z0,
                                PybAlgHandle x1, PybAlgHandle y1, PybAlgHandle z1) {
    if (!pool_in) return NULL;
    BrepShell *sh = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!sh) return NULL;
    u64 rc = bq_make_box3_alg(
        (BqAlgPool *)pool_in, sh,
        pyb_to_bq_alg_(x0), pyb_to_bq_alg_(y0), pyb_to_bq_alg_(z0),
        pyb_to_bq_alg_(x1), pyb_to_bq_alg_(y1), pyb_to_bq_alg_(z1)
    );
    if (rc != BREP_OK) {
        brep_shell_free(sh);
        free(sh);
        return NULL;
    }
    return (void *)sh;
}

PYB_API void *pyb_make_cyl_z_alg(void *pool_in,
                                 PybAlgHandle cx, PybAlgHandle cy, PybAlgHandle r,
                                 PybAlgHandle z0, PybAlgHandle z1) {
    if (!pool_in) return NULL;
    BrepShell *sh = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!sh) return NULL;
    u64 rc = bq_make_cyl_z_alg(
        (BqAlgPool *)pool_in, sh,
        pyb_to_bq_alg_(cx), pyb_to_bq_alg_(cy), pyb_to_bq_alg_(r),
        pyb_to_bq_alg_(z0), pyb_to_bq_alg_(z1)
    );
    if (rc != BREP_OK) {
        brep_shell_free(sh);
        free(sh);
        return NULL;
    }
    return (void *)sh;
}

PYB_API void *pyb_make_cone_z_alg(void *pool_in,
                                  PybAlgHandle cx, PybAlgHandle cy,
                                  PybAlgHandle r0, PybAlgHandle r1,
                                  PybAlgHandle z0, PybAlgHandle z1) {
    if (!pool_in) return NULL;
    BrepShell *sh = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!sh) return NULL;
    u64 rc = bq_make_cone_z_alg(
        (BqAlgPool *)pool_in, sh,
        pyb_to_bq_alg_(cx), pyb_to_bq_alg_(cy),
        pyb_to_bq_alg_(r0), pyb_to_bq_alg_(r1),
        pyb_to_bq_alg_(z0), pyb_to_bq_alg_(z1)
    );
    if (rc != BREP_OK) {
        brep_shell_free(sh);
        free(sh);
        return NULL;
    }
    return (void *)sh;
}

PYB_API void *pyb_make_sphere_alg(void *pool_in,
                                  PybAlgHandle cx, PybAlgHandle cy,
                                  PybAlgHandle cz, PybAlgHandle r) {
    if (!pool_in) return NULL;
    BrepShell *sh = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!sh) return NULL;
    u64 rc = bq_make_sphere_alg(
        (BqAlgPool *)pool_in, sh,
        pyb_to_bq_alg_(cx), pyb_to_bq_alg_(cy),
        pyb_to_bq_alg_(cz), pyb_to_bq_alg_(r)
    );
    if (rc != BREP_OK) {
        brep_shell_free(sh);
        free(sh);
        return NULL;
    }
    return (void *)sh;
}

PYB_API void *pyb_make_extrude_poly_z_alg(void *pool_in,
                                          const PybAlgHandle *xs, const PybAlgHandle *ys,
                                          uint32_t n_verts,
                                          PybAlgHandle z0, PybAlgHandle z1) {
    if (!pool_in || !xs || !ys || n_verts < 3u || n_verts > 65536u) return NULL;
    BqAlg *bxs = (BqAlg *)malloc((size_t)n_verts * sizeof(BqAlg));
    BqAlg *bys = (BqAlg *)malloc((size_t)n_verts * sizeof(BqAlg));
    if (!bxs || !bys) {
        free(bxs);
        free(bys);
        return NULL;
    }
    for (uint32_t i = 0u; i < n_verts; i++) {
        bxs[i] = pyb_to_bq_alg_(xs[i]);
        bys[i] = pyb_to_bq_alg_(ys[i]);
    }
    BrepShell *sh = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!sh) {
        free(bxs);
        free(bys);
        return NULL;
    }
    u64 rc = bq_make_extrude_poly_z_alg(
        (BqAlgPool *)pool_in, sh,
        bxs, bys, (u32)n_verts,
        pyb_to_bq_alg_(z0), pyb_to_bq_alg_(z1)
    );
    free(bxs);
    free(bys);
    if (rc != BREP_OK) {
        brep_shell_free(sh);
        free(sh);
        return NULL;
    }
    return (void *)sh;
}

#endif /* PYBREP_HAVE_FLINT_SOLVE */
