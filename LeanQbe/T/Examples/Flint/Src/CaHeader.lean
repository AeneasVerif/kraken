/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.PolyHeader
public import LeanQbe.T.Examples.Flint.Src.ArbHeader
public import LeanQbe.T.Examples.Flint.Src.QqbarHeader
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.PolyHeader
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Examples.Flint.Src.QqbarHeader
meta import LeanQbe.T.Std.BigNum.Src.BigInt

/-!
# FLINT / Calcium Exact Real & Complex Numbers Header (`Flint/Src/CaHeader.lean`)

Registers `c0_header! "flint_ca_types.h"` (including `"flint_qqbar_types.h"`), mirroring upstream
FLINT 3 / Calcium `src/ca.h`, `src/ca_ext.h`, `src/ca_field.h`, `src/ca_poly.h`, and `src/ca_mat.h`:
* Three-valued `truth_t` (`T_TRUE = 0`, `T_FALSE = 1`, `T_UNKNOWN = 2`) & Calcium options
* `ca_ext_t` (`224` B): algebraic (`qqbar_t`) or transcendental/radical extension generator
  with cached certified `acb_t` enclosure
* `ca_field_t` (`96` B): `CA_FIELD_QQ`, univariate `CA_FIELD_NF` (`fmpq_poly_t nf_mod`), or
  multivariate `CA_FIELD_MPOLY` (monic lex Gröbner ideal `fmpz_mpoly_t *ideal`)
* `ca_t` (`144` B): tagged exact Calcium number (`BigRat`, `fmpq_poly_t`, `fmpz_mpoly_q_t`)
* `CaCtxBufs` (`48` B) & `ca_ctx_t` (`120` B): caller-backed extension/field/arg caches
* `ca_poly_t` (`24` B) & `ca_mat_t` (`24` B): dense polynomials and matrices over `ca_t`.

Strictly data-pure public interface (`0` proof/spec/lemma/ISA imports, `0` `public meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

c0_header! "flint_ca_types.h" "
#ifndef LEANQBE_FLINT_CA_TYPES_H
#define LEANQBE_FLINT_CA_TYPES_H

#include \"flint_qqbar_types.h\"

/* Upstream FLINT 3 truth_t constants (src/flint.h). */
typedef ulong truth_t;
#define T_TRUE    0ULL
#define T_FALSE   1ULL
#define T_UNKNOWN 2ULL

/* Upstream Calcium context options (src/ca.h). */
#define CA_OPT_VIETA_LIMIT     0ULL
#define CA_OPT_PREC_LIMIT      1ULL
#define CA_OPT_TRIG_FORM       2ULL
#define CA_TRIG_EXPONENTIAL    0ULL
#define CA_TRIG_DIRECT         1ULL

#define CA_DEFAULT_PREC        64ULL
#define CA_DEFAULT_PREC_LIMIT  4096ULL
#define CA_DEFAULT_VIETA_LIMIT 8ULL

/* Extension generator kinds (upstream src/ca_ext.h). */
#define CA_EXT_QQBAR  0ULL
#define CA_EXT_PI     1ULL
#define CA_EXT_LOG2   2ULL
#define CA_EXT_EXP    3ULL
#define CA_EXT_LOG    4ULL
#define CA_EXT_SQRT   5ULL

/* Extension field kinds (upstream src/ca_field.h). */
#define CA_FIELD_QQ    0ULL
#define CA_FIELD_NF    1ULL
#define CA_FIELD_MPOLY 2ULL

/* Special value tags (upstream src/ca.h). */
#define CA_SPECIAL_NONE      0ULL
#define CA_SPECIAL_UNKNOWN   1ULL
#define CA_SPECIAL_UNDEFINED 2ULL
#define CA_SPECIAL_UINF      3ULL

#define CA_NO_ARG 0xFFFFFFFFFFFFFFFFULL

/* Upstream src/ca_ext.h ca_ext_struct: extension generator with cached acb enclosure (224 B). */
// -- intentional deviation: stores sub-expression index arg_idx into ctx->ext_args (topologically
// -- ordered) rather than recursive heap-allocated ca_ptr so enclosure evaluation is iterative.
typedef struct {
  ulong kind;
  ulong prec;
  ulong arg_idx;
  ulong hash;
  qqbar_t qqbar;
  acb_t enclosure;
  ulong aux_flag;
} ca_ext_t;

_Static_assert(sizeof(ca_ext_t) == 224, \"ca_ext_t must be 224 bytes\");
_Static_assert(offsetof(ca_ext_t, kind) == 0, \"ca_ext_t.kind offset\");
_Static_assert(offsetof(ca_ext_t, prec) == 8, \"ca_ext_t.prec offset\");
_Static_assert(offsetof(ca_ext_t, arg_idx) == 16, \"ca_ext_t.arg_idx offset\");
_Static_assert(offsetof(ca_ext_t, hash) == 24, \"ca_ext_t.hash offset\");
_Static_assert(offsetof(ca_ext_t, qqbar) == 32, \"ca_ext_t.qqbar offset\");
_Static_assert(offsetof(ca_ext_t, enclosure) == 136, \"ca_ext_t.enclosure offset\");
_Static_assert(offsetof(ca_ext_t, aux_flag) == 216, \"ca_ext_t.aux_flag offset\");

/* Upstream src/ca_field.h ca_field_struct: extension field Q(ext_0, ..., ext_{len-1}) (96 B). */
typedef struct {
  ulong kind;
  ulong len;
  ulong *ext_idxs;
  fmpq_poly_t nf_mod;
  fmpz_mpoly_t *ideal;
  ulong ideal_len;
  ulong ideal_cap;
  ulong is_vieta;
  ulong vieta_scale;
} ca_field_t;

_Static_assert(sizeof(ca_field_t) == 96, \"ca_field_t must be 96 bytes\");
_Static_assert(offsetof(ca_field_t, kind) == 0, \"ca_field_t.kind offset\");
_Static_assert(offsetof(ca_field_t, len) == 8, \"ca_field_t.len offset\");
_Static_assert(offsetof(ca_field_t, ext_idxs) == 16, \"ca_field_t.ext_idxs offset\");
_Static_assert(offsetof(ca_field_t, nf_mod) == 24, \"ca_field_t.nf_mod offset\");
_Static_assert(offsetof(ca_field_t, ideal) == 56, \"ca_field_t.ideal offset\");
_Static_assert(offsetof(ca_field_t, ideal_len) == 64, \"ca_field_t.ideal_len offset\");
_Static_assert(offsetof(ca_field_t, ideal_cap) == 72, \"ca_field_t.ideal_cap offset\");
_Static_assert(offsetof(ca_field_t, is_vieta) == 80, \"ca_field_t.is_vieta offset\");
_Static_assert(offsetof(ca_field_t, vieta_scale) == 88, \"ca_field_t.vieta_scale offset\");

/* Upstream src/ca.h ca_struct: tagged exact real/complex number (144 B). */
// -- intentional deviation: flat tagged fields (q, nf, mq) instead of C union so FrameCalc
// -- separation-logic proofs avoid pointer-cast aliasing.
typedef struct {
  ulong field_idx;
  ulong special;
  BigRat q;
  fmpq_poly_t nf;
  fmpz_mpoly_q_t mq;
} ca_t;

_Static_assert(sizeof(ca_t) == 144, \"ca_t must be 144 bytes\");
_Static_assert(offsetof(ca_t, field_idx) == 0, \"ca_t.field_idx offset\");
_Static_assert(offsetof(ca_t, special) == 8, \"ca_t.special offset\");
_Static_assert(offsetof(ca_t, q) == 16, \"ca_t.q offset\");
_Static_assert(offsetof(ca_t, nf) == 32, \"ca_t.nf offset\");
_Static_assert(offsetof(ca_t, mq) == 64, \"ca_t.mq offset\");

/* Caller-supplied table descriptor keeping ca_ctx_init <= 5 GPR args (48 B). */
// -- intentional deviation: replaces flint_malloc in ca_ctx_init for zero-malloc verified C0.
typedef struct {
  ca_ext_t *exts;
  ulong ext_cap;
  ca_field_t *fields;
  ulong field_cap;
  ca_t *ext_args;
  ulong arg_cap;
} CaCtxBufs;

_Static_assert(sizeof(CaCtxBufs) == 48, \"CaCtxBufs must be 48 bytes\");
_Static_assert(offsetof(CaCtxBufs, exts) == 0, \"CaCtxBufs.exts offset\");
_Static_assert(offsetof(CaCtxBufs, ext_cap) == 8, \"CaCtxBufs.ext_cap offset\");
_Static_assert(offsetof(CaCtxBufs, fields) == 16, \"CaCtxBufs.fields offset\");
_Static_assert(offsetof(CaCtxBufs, field_cap) == 24, \"CaCtxBufs.field_cap offset\");
_Static_assert(offsetof(CaCtxBufs, ext_args) == 32, \"CaCtxBufs.ext_args offset\");
_Static_assert(offsetof(CaCtxBufs, arg_cap) == 40, \"CaCtxBufs.arg_cap offset\");

/* Upstream src/ca.h ca_ctx_struct: Calcium context & caches (120 B). */
typedef struct {
  FlintPolyCtx *poly;
  ArbCtx *arb;
  QqbarCtx *qctx;
  ca_ext_t *exts;
  ulong ext_len;
  ulong ext_cap;
  ca_field_t *fields;
  ulong field_len;
  ulong field_cap;
  ca_t *ext_args;
  ulong arg_len;
  ulong arg_cap;
  ulong prec_limit;
  ulong vieta_limit;
  ulong trig_form;
} ca_ctx_t;

_Static_assert(sizeof(ca_ctx_t) == 120, \"ca_ctx_t must be 120 bytes\");
_Static_assert(offsetof(ca_ctx_t, poly) == 0, \"ca_ctx_t.poly offset\");
_Static_assert(offsetof(ca_ctx_t, arb) == 8, \"ca_ctx_t.arb offset\");
_Static_assert(offsetof(ca_ctx_t, qctx) == 16, \"ca_ctx_t.qctx offset\");
_Static_assert(offsetof(ca_ctx_t, exts) == 24, \"ca_ctx_t.exts offset\");
_Static_assert(offsetof(ca_ctx_t, ext_len) == 32, \"ca_ctx_t.ext_len offset\");
_Static_assert(offsetof(ca_ctx_t, ext_cap) == 40, \"ca_ctx_t.ext_cap offset\");
_Static_assert(offsetof(ca_ctx_t, fields) == 48, \"ca_ctx_t.fields offset\");
_Static_assert(offsetof(ca_ctx_t, field_len) == 56, \"ca_ctx_t.field_len offset\");
_Static_assert(offsetof(ca_ctx_t, field_cap) == 64, \"ca_ctx_t.field_cap offset\");
_Static_assert(offsetof(ca_ctx_t, ext_args) == 72, \"ca_ctx_t.ext_args offset\");
_Static_assert(offsetof(ca_ctx_t, arg_len) == 80, \"ca_ctx_t.arg_len offset\");
_Static_assert(offsetof(ca_ctx_t, arg_cap) == 88, \"ca_ctx_t.arg_cap offset\");
_Static_assert(offsetof(ca_ctx_t, prec_limit) == 96, \"ca_ctx_t.prec_limit offset\");
_Static_assert(offsetof(ca_ctx_t, vieta_limit) == 104, \"ca_ctx_t.vieta_limit offset\");
_Static_assert(offsetof(ca_ctx_t, trig_form) == 112, \"ca_ctx_t.trig_form offset\");

/* Upstream src/ca_poly.h ca_poly_struct: dense polynomial over ca_t (24 B). */
typedef struct {
  ca_t *coeffs;
  ulong length;
  ulong alloc;
} ca_poly_t;

_Static_assert(sizeof(ca_poly_t) == 24, \"ca_poly_t must be 24 bytes\");
_Static_assert(offsetof(ca_poly_t, coeffs) == 0, \"ca_poly_t.coeffs offset\");
_Static_assert(offsetof(ca_poly_t, length) == 8, \"ca_poly_t.length offset\");
_Static_assert(offsetof(ca_poly_t, alloc) == 16, \"ca_poly_t.alloc offset\");

/* Upstream src/ca_mat.h ca_mat_struct: dense row-major r * c matrix over ca_t (24 B). */
typedef struct {
  ca_t *entries;
  ulong r;
  ulong c;
} ca_mat_t;

_Static_assert(sizeof(ca_mat_t) == 24, \"ca_mat_t must be 24 bytes\");
_Static_assert(offsetof(ca_mat_t, entries) == 0, \"ca_mat_t.entries offset\");
_Static_assert(offsetof(ca_mat_t, r) == 8, \"ca_mat_t.r offset\");
_Static_assert(offsetof(ca_mat_t, c) == 16, \"ca_mat_t.c offset\");

#endif
"

end

end LeanQbe.T.Examples.Flint.Src
