/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# `GrindCheckers.CommRing.RpnProgCommon`: Parameterized C0 RPN Polynomial Checker Builder

Shared C0 source generator `mkCommRingRpnProg` parameterized over `CommRingRpnProgCfg` for
`GrindCheckers.CommRing` Profile A (`BitVec 64` native wrapping `u64`, `Bv64Prog`) and Profile B
(polymorphic `[Lean.Grind.CommRing α]` with inline 63-bit + `LcnfC0BigNum` coefficients, `IntProg`).

Eliminates the ~500-line duplicated C0 RPN normalizer and ideal-certificate checker translation
unit while producing 100% byte-for-byte identical C0 programs (`crpBv64Core_src` /
`crpIntCore_src`) and QBE definitions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

@[expose] public section

/-- Scalar-arithmetic and workspace-layout parameters for `mkCommRingRpnProg`. -/
structure CommRingRpnProgCfg where
  /-- Function-name profile tag (`"bv64"` or `"int"`). -/
  tag : String
  /-- Extra `extern` / helper definitions emitted after the shared `crp_mon_*` `extern`s. -/
  prefixSrc : String := ""
  /-- Size of `pool` in `unit` multiples (`"2ULL"` for Profile A, `"3ULL"` for Profile B). -/
  poolUnits : String
  /-- Canonical zero coefficient literal (`"0ULL"` for Profile A, `"1ULL"` for Profile B). -/
  coefZero : String
  /-- Canonical unit (`1`) coefficient literal (`"1ULL"` for Profile A, `"3ULL"` for Profile B). -/
  coefOne : String
  /-- Statement(s) updating `sum` with `tcoef[base + idxj]` inside `scan_group`. -/
  addSumBody : String
  /-- Whether `scan_group` / `combine` can fail on BigNum pool exhaustion (`return 0` = OOM,
  `return k + 1` on success). -/
  fallibleCombine : Bool
  /-- Loop body of `op_neg` negating and storing term `i` into `ttop + i`. -/
  opNegBody : String
  /-- Branch body of `op_addsub` negating `c` into `tcoef[ttop + alen + j]`. -/
  addsubNegBody : String
  /-- Statement(s) computing product coefficient `u64 c` of `ca` and `tcoef[bbase + j]`. -/
  mulProdBody : String
  /-- Statement decoding `PUSH_INT64` immediate `w` in `eval_step` (`op == 1`). -/
  op1DecodeStmt : String
  /-- Zero test on decoded `PUSH_INT64` immediate in `eval_step` (`op == 1`). -/
  op1ZeroCond : String
  /-- Stored coefficient expression for non-zero `PUSH_INT64` immediate in `eval_step`. -/
  op1CoefExpr : String
  /-- Minimum workspace word count in `check_words` (`"2560ULL"` or `"3072ULL"`). -/
  minWwords : String
  /-- Right-shift computing `unit = (wwords - 2048) >> unitShift` (`"3ULL"` or `"4ULL"`). -/
  unitShift : String
  /-- Optional extra header-slot initialization in `check_words` (e.g. `work[7ULL] = 1ULL;`). -/
  extraInitHdr : String := ""
  /-- Optional extra pool-slot initialization in `check_words`. -/
  extraInitPool : String := ""
  deriving Repr, DecidableEq

/-- Shared C0 RPN polynomial arithmetic template (`copy_terms` .. `op_pow`). -/
def commRingRpnArithTemplate : String := "
extern i64 crp_mon_cmp(u64 *pool, u64 a, u64 b);
extern u64 crp_mon_mul(u64 *pool, u64 a, u64 b, u64 dst, u64 cap);
extern void crp_sort_ix(u64 *pool, u64 *tmon, u64 *ix, u64 *ix2, u64 n);@PREFIX_SRC@

void crp_@TAG@_copy_terms(u64 *tmon, u64 *tcoef, u64 *tmp_mon, u64 *tmp_coef, u64 base, u64 k) {
  u64 t = 0ULL;
  while (t < k) {
    tmon[base + t] = tmp_mon[t];
    tcoef[base + t] = tmp_coef[t];
    t = t + 1ULL;
  }
}

u64 crp_@TAG@_scan_group(u64 *work, u64 unit, u64 base, u64 n, u64 i) {
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + @POOL_UNITS@ * unit;
  u64 *tcoef = tmon + unit;
  u64 *ix = tcoef + 3ULL * unit;
  u64 idx0 = ix[i];
  u64 m0 = tmon[base + idx0];
  u64 sum = tcoef[base + idx0];
  u64 j = i + 1ULL;
  while (j < n) {
    u64 idxj = ix[j];
    u64 mj = tmon[base + idxj];
    if (crp_mon_cmp(pool, mj, m0) != 0) { break; }
@ADD_SUM_BODY@
    j = j + 1ULL;
  }
  work[14ULL] = m0;
  work[15ULL] = sum;
  return j;
}

u64 crp_@TAG@_combine(u64 *work, u64 unit, u64 base, u64 n) {
  if (n == 0ULL) { return @COMB_EMPTY@; }
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + @POOL_UNITS@ * unit;
  u64 *tcoef = tmon + unit;
  u64 *tmp_mon = tcoef + unit;
  u64 *tmp_coef = tmp_mon + unit;
  u64 *ix = tmp_coef + unit;
  u64 *ix2 = ix + unit;
  crp_sort_ix(pool, tmon + base, ix, ix2, n);
  u64 k = 0ULL;
  u64 i = 0ULL;
  while (i < n) {
    u64 j = crp_@TAG@_scan_group(work, unit, base, n, i);@COMB_SCAN_CHK@
    u64 sum = work[15ULL];
    if (sum == @COEF_ZERO@) {
      i = j;
      continue;
    }
    tmp_mon[k] = work[14ULL];
    tmp_coef[k] = sum;
    k = k + 1ULL;
    i = j;
  }
  crp_@TAG@_copy_terms(tmon, tcoef, tmp_mon, tmp_coef, base, k);
  return @COMB_RET@;
}

u64 crp_@TAG@_op_neg(u64 *work, u64 unit) {
  u64 sp = work[2ULL];
  if (sp < 1ULL) { return 0ULL; }
  u64 abase = work[64ULL + sp - 1ULL];
  u64 alen = work[128ULL + sp - 1ULL];
  u64 ttop = work[1ULL];
  if (alen > unit - ttop) { return 0ULL; }
  u64 *tmon = work + 2048ULL + @POOL_UNITS@ * unit;
  u64 *tcoef = tmon + unit;
  u64 i = 0ULL;
  while (i < alen) {
@OP_NEG_BODY@
    i = i + 1ULL;
  }
  work[1ULL] = ttop + alen;
  work[64ULL + sp - 1ULL] = ttop;
  work[128ULL + sp - 1ULL] = alen;
  return 1ULL;
}

u64 crp_@TAG@_op_addsub(u64 *work, u64 unit, u64 neg_b) {
  u64 sp = work[2ULL];
  if (sp < 2ULL) { return 0ULL; }
  u64 abase = work[64ULL + sp - 2ULL];
  u64 alen = work[128ULL + sp - 2ULL];
  u64 aid = work[192ULL + sp - 2ULL];
  u64 bbase = work[64ULL + sp - 1ULL];
  u64 blen = work[128ULL + sp - 1ULL];
  u64 bid = work[192ULL + sp - 1ULL];
  u64 ttop = work[1ULL];
  if (alen > unit - ttop) { return 0ULL; }
  if (blen > unit - ttop - alen) { return 0ULL; }
  u64 *tmon = work + 2048ULL + @POOL_UNITS@ * unit;
  u64 *tcoef = tmon + unit;
  u64 i = 0ULL;
  while (i < alen) {
    tmon[ttop + i] = tmon[abase + i];
    tcoef[ttop + i] = tcoef[abase + i];
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < blen) {
    tmon[ttop + alen + j] = tmon[bbase + j];
    u64 c = tcoef[bbase + j];
    if (neg_b != 0ULL) {
@ADDSUB_NEG_BODY@
      j = j + 1ULL;
      continue;
    }
    tcoef[ttop + alen + j] = c;
    j = j + 1ULL;
  }
@COMB_CALL_AB@
  work[1ULL] = ttop + k;
  work[2ULL] = sp - 1ULL;
  work[64ULL + sp - 2ULL] = ttop;
  work[128ULL + sp - 2ULL] = k;
  work[192ULL + sp - 2ULL] = aid & bid;
  return 1ULL;
}

u64 crp_@TAG@_mul_row(u64 *work, u64 unit, u64 ma, u64 ca, u64 bbase, u64 blen) {
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + @POOL_UNITS@ * unit;
  u64 *tcoef = tmon + unit;
  u64 mcap = @POOL_UNITS@ * unit;
  u64 mtop = work[0ULL];
  u64 ttop = work[1ULL];
  u64 cnt = work[14ULL];
  u64 rem = unit - ttop;
  u64 j = 0ULL;
  while (j < blen) {
@MUL_PROD_BODY@
    if (c == @COEF_ZERO@) {
      j = j + 1ULL;
      continue;
    }
    if (cnt >= rem) { return 0ULL; }
    u64 nm = crp_mon_mul(pool, ma, tmon[bbase + j], mtop, mcap);
    if (nm == 0ULL) { return 0ULL; }
    tmon[ttop + cnt] = mtop;
    tcoef[ttop + cnt] = c;
    mtop = nm;
    cnt = cnt + 1ULL;
    j = j + 1ULL;
  }
  work[0ULL] = mtop;
  work[14ULL] = cnt;
  return 1ULL;
}

u64 crp_@TAG@_mul_slices(u64 *work, u64 unit, u64 abase, u64 alen, u64 bbase, u64 blen) {
  u64 ttop = work[1ULL];
  if (alen == 0ULL || blen == 0ULL) {
    work[5ULL] = ttop;
    work[6ULL] = 0ULL;
    return 1ULL;
  }
  u64 *tmon = work + 2048ULL + @POOL_UNITS@ * unit;
  u64 *tcoef = tmon + unit;
  work[14ULL] = 0ULL;
  u64 i = 0ULL;
  while (i < alen) {
    u64 ma = tmon[abase + i];
    u64 ca = tcoef[abase + i];
    if (crp_@TAG@_mul_row(work, unit, ma, ca, bbase, blen) == 0ULL) { return 0ULL; }
    i = i + 1ULL;
  }
  u64 cnt = work[14ULL];
@COMB_CALL_CNT@
  work[1ULL] = ttop + k;
  work[5ULL] = ttop;
  work[6ULL] = k;
  return 1ULL;
}

u64 crp_@TAG@_pow_step(u64 *work, u64 unit, u64 e) {
  if ((e & 1ULL) != 0ULL) {
    u64 rb = work[10ULL];
    u64 rl = work[11ULL];
    u64 cb = work[12ULL];
    u64 cl = work[13ULL];
    if (crp_@TAG@_mul_slices(work, unit, rb, rl, cb, cl) == 0ULL) { return 0ULL; }
    work[10ULL] = work[5ULL];
    work[11ULL] = work[6ULL];
  }
  if (e > 1ULL) {
    u64 cb = work[12ULL];
    u64 cl = work[13ULL];
    if (crp_@TAG@_mul_slices(work, unit, cb, cl, cb, cl) == 0ULL) { return 0ULL; }
    work[12ULL] = work[5ULL];
    work[13ULL] = work[6ULL];
  }
  return 1ULL;
}

u64 crp_@TAG@_op_pow(u64 *work, u64 unit, u64 exp) {
  u64 sp = work[2ULL];
  if (sp < 1ULL) { return 0ULL; }
  u64 cur_base = work[64ULL + sp - 1ULL];
  u64 cur_len = work[128ULL + sp - 1ULL];
  u64 aid = work[192ULL + sp - 1ULL];
  u64 ttop = work[1ULL];
  if (ttop >= unit) { return 0ULL; }
  u64 *tmon = work + 2048ULL + @POOL_UNITS@ * unit;
  u64 *tcoef = tmon + unit;
  tmon[ttop] = 0ULL;
  tcoef[ttop] = @COEF_ONE@;
  work[1ULL] = ttop + 1ULL;
  if (exp == 0ULL) {
    work[64ULL + sp - 1ULL] = ttop;
    work[128ULL + sp - 1ULL] = 1ULL;
    work[192ULL + sp - 1ULL] = 0ULL;
    return 1ULL;
  }
  work[10ULL] = ttop;
  work[11ULL] = 1ULL;
  work[12ULL] = cur_base;
  work[13ULL] = cur_len;
  u64 e = exp;
  while (e > 0ULL) {
    if (crp_@TAG@_pow_step(work, unit, e) == 0ULL) { return 0ULL; }
    e = e >> 1ULL;
  }
  work[64ULL + sp - 1ULL] = work[10ULL];
  work[128ULL + sp - 1ULL] = work[11ULL];
  work[192ULL + sp - 1ULL] = aid;
  return 1ULL;
}
"

/-- Shared C0 RPN evaluator and certificate-checker template (`eval_step` .. `check`). -/
def commRingRpnEvalTemplate : String := "
u64 crp_@TAG@_eval_step(u64 *work, u64 unit, u64 w, u64 allow_cert) {
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + @POOL_UNITS@ * unit;
  u64 *tcoef = tmon + unit;
  u64 mcap = @POOL_UNITS@ * unit;
  u64 op = w & 255ULL;
  u64 arg = w >> 8ULL;
  if (op == 0ULL) {
    if (arg >= 0x100000000ULL) { return 0ULL; }
    u64 sp = work[2ULL];
    u64 mtop = work[0ULL];
    u64 ttop = work[1ULL];
    if (sp >= 64ULL) { return 0ULL; }
    if (mtop + 2ULL > mcap) { return 0ULL; }
    if (ttop >= unit) { return 0ULL; }
    pool[mtop] = 1ULL;
    pool[mtop + 1ULL] = (arg << 32ULL) | 1ULL;
    tmon[ttop] = mtop;
    tcoef[ttop] = @COEF_ONE@;
    work[0ULL] = mtop + 2ULL;
    work[1ULL] = ttop + 1ULL;
    work[64ULL + sp] = ttop;
    work[128ULL + sp] = 1ULL;
    work[192ULL + sp] = 0ULL;
    work[2ULL] = sp + 1ULL;
    return 1ULL;
  }
  if (op == 1ULL) {
    u64 sp = work[2ULL];
    u64 ttop = work[1ULL];
    if (sp >= 64ULL) { return 0ULL; }
    if (ttop >= unit) { return 0ULL; }
@OP1_DECODE_STMT@
    if (@OP1_ZERO_COND@) {
      work[64ULL + sp] = ttop;
      work[128ULL + sp] = 0ULL;
      work[192ULL + sp] = 0ULL;
      work[2ULL] = sp + 1ULL;
      return 1ULL;
    }
    tmon[ttop] = 0ULL;
    tcoef[ttop] = @OP1_COEF_EXPR@;
    work[1ULL] = ttop + 1ULL;
    work[64ULL + sp] = ttop;
    work[128ULL + sp] = 1ULL;
    work[192ULL + sp] = 0ULL;
    work[2ULL] = sp + 1ULL;
    return 1ULL;
  }
  if (op == 2ULL) { return crp_@TAG@_op_addsub(work, unit, 0ULL); }
  if (op == 3ULL) { return crp_@TAG@_op_addsub(work, unit, 1ULL); }
  if (op == 4ULL) { return crp_@TAG@_op_neg(work, unit); }
  if (op == 5ULL) {
    u64 sp = work[2ULL];
    if (sp < 2ULL) { return 0ULL; }
    u64 abase = work[64ULL + sp - 2ULL];
    u64 alen = work[128ULL + sp - 2ULL];
    u64 aid = work[192ULL + sp - 2ULL];
    u64 bbase = work[64ULL + sp - 1ULL];
    u64 blen = work[128ULL + sp - 1ULL];
    u64 bid = work[192ULL + sp - 1ULL];
    if (crp_@TAG@_mul_slices(work, unit, abase, alen, bbase, blen) == 0ULL) { return 0ULL; }
    work[2ULL] = sp - 1ULL;
    work[64ULL + sp - 2ULL] = work[5ULL];
    work[128ULL + sp - 2ULL] = work[6ULL];
    work[192ULL + sp - 2ULL] = aid | bid;
    return 1ULL;
  }
  if (op == 6ULL) { return crp_@TAG@_op_pow(work, unit, arg); }
  if (allow_cert == 0ULL) { return 0ULL; }
  if (op == 7ULL) {
    u64 sp = work[2ULL];
    u64 nh = work[3ULL];
    if (sp >= 64ULL) { return 0ULL; }
    if (arg >= nh) { return 0ULL; }
    work[64ULL + sp] = work[256ULL + arg];
    work[128ULL + sp] = work[512ULL + arg];
    work[192ULL + sp] = 1ULL;
    work[2ULL] = sp + 1ULL;
    return 1ULL;
  }
  if (op == 8ULL) {
    u64 sp = work[2ULL];
    u64 ns = work[4ULL];
    if (sp >= 64ULL) { return 0ULL; }
    if (arg >= ns) { return 0ULL; }
    work[64ULL + sp] = work[768ULL + arg];
    work[128ULL + sp] = work[1280ULL + arg];
    work[192ULL + sp] = 1ULL;
    work[2ULL] = sp + 1ULL;
    return 1ULL;
  }
  if (op == 9ULL) {
    u64 sp = work[2ULL];
    u64 ns = work[4ULL];
    if (sp < 1ULL) { return 0ULL; }
    if (ns >= 512ULL) { return 0ULL; }
    if (work[192ULL + sp - 1ULL] != 1ULL) { return 0ULL; }
    work[768ULL + ns] = work[64ULL + sp - 1ULL];
    work[1280ULL + ns] = work[128ULL + sp - 1ULL];
    work[4ULL] = ns + 1ULL;
    work[2ULL] = sp - 1ULL;
    return 1ULL;
  }
  return 0ULL;
}

u64 crp_@TAG@_eval_rpn(u64 *work, u64 unit, u64 *code, u64 len, u64 allow_cert) {
  u64 pc = 0ULL;
  while (pc < len) {
    if (crp_@TAG@_eval_step(work, unit, code[pc], allow_cert) == 0ULL) { return 0ULL; }
    pc = pc + 1ULL;
  }
  return 1ULL;
}

u64 crp_@TAG@_load_hyps(u64 *prob, u64 pwords, u64 *work, u64 unit, u64 m) {
  u64 pos = 2ULL;
  u64 hi = 0ULL;
  while (hi < m) {
    if (pos >= pwords) { return 0ULL; }
    u64 li = prob[pos];
    if (li > pwords - pos - 1ULL) { return 0ULL; }
    if (crp_@TAG@_eval_rpn(work, unit, prob + pos + 1ULL, li, 0ULL) == 0ULL) { return 0ULL; }
    if (work[2ULL] != 1ULL) { return 0ULL; }
    work[256ULL + hi] = work[64ULL];
    work[512ULL + hi] = work[128ULL];
    work[2ULL] = 0ULL;
    work[3ULL] = hi + 1ULL;
    pos = pos + 1ULL + li;
    hi = hi + 1ULL;
  }
  return pos;
}

u64 crp_@TAG@_eval_diff(u64 *prob, u64 pwords, u64 *work, u64 unit, u64 pos) {
  if (pos >= pwords) { return 0ULL; }
  u64 l0 = prob[pos];
  if (l0 > pwords - pos - 1ULL) { return 0ULL; }
  if (crp_@TAG@_eval_rpn(work, unit, prob + pos + 1ULL, l0, 0ULL) == 0ULL) { return 0ULL; }
  if (work[2ULL] != 1ULL) { return 0ULL; }
  u64 b0 = work[64ULL];
  u64 len0 = work[128ULL];
  work[2ULL] = 0ULL;
  pos = pos + 1ULL + l0;
  if (pos >= pwords) { return 0ULL; }
  u64 l1 = prob[pos];
  if (l1 > pwords - pos - 1ULL) { return 0ULL; }
  if (crp_@TAG@_eval_rpn(work, unit, prob + pos + 1ULL, l1, 0ULL) == 0ULL) { return 0ULL; }
  if (work[2ULL] != 1ULL) { return 0ULL; }
  work[65ULL] = work[64ULL];
  work[129ULL] = work[128ULL];
  work[193ULL] = 0ULL;
  work[64ULL] = b0;
  work[128ULL] = len0;
  work[192ULL] = 0ULL;
  work[2ULL] = 2ULL;
  return crp_@TAG@_op_addsub(work, unit, 1ULL);
}

u64 crp_@TAG@_check_cert_eq(u64 *cert, u64 cwords, u64 *work, u64 unit) {
  u64 gbase = work[64ULL];
  u64 glen = work[128ULL];
  work[2ULL] = 0ULL;
  if (crp_@TAG@_eval_rpn(work, unit, cert, cwords, 1ULL) == 0ULL) { return 0ULL; }
  if (work[2ULL] != 1ULL) { return 0ULL; }
  if (work[192ULL] != 1ULL) { return 0ULL; }
  work[65ULL] = gbase;
  work[129ULL] = glen;
  work[193ULL] = 0ULL;
  work[2ULL] = 2ULL;
  if (crp_@TAG@_op_addsub(work, unit, 1ULL) == 0ULL) { return 0ULL; }
  if (work[128ULL] == 0ULL) { return 1ULL; }
  return 0ULL;
}

u64 crp_@TAG@_check_cert_unsat(u64 *cert, u64 cwords, u64 *work, u64 unit) {
  if (crp_@TAG@_eval_rpn(work, unit, cert, cwords, 1ULL) == 0ULL) { return 0ULL; }
  if (work[2ULL] != 1ULL) { return 0ULL; }
  if (work[192ULL] != 1ULL) { return 0ULL; }
  if (work[128ULL] != 1ULL) { return 0ULL; }
  u64 b0 = work[64ULL];
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + @POOL_UNITS@ * unit;
  u64 *tcoef = tmon + unit;
  u64 m0 = tmon[b0];
  u64 c0 = tcoef[b0];
  if (pool[m0] != 0ULL) { return 0ULL; }
  if (c0 != @COEF_ZERO@) { return 1ULL; }
  return 0ULL;
}

u64 crp_@TAG@_check_words(u64 *prob, u64 pwords, u64 *cert, u64 cwords, u64 *work, u64 wwords) {
  if (pwords < 2ULL) { return 0ULL; }
  if (wwords < @MIN_WWORDS@) { return 0ULL; }
  u64 unit = (wwords - 2048ULL) >> @UNIT_SHIFT@;
  u64 w0 = prob[0ULL];
  if ((w0 & 0xFFFFFFFFULL) != 0x31505243ULL) { return 0ULL; }
  u64 mode = w0 >> 32ULL;
  u64 n_exprs = prob[1ULL] & 0xFFFFFFFFULL;
  work[0ULL] = 1ULL;
  work[1ULL] = 0ULL;
  work[2ULL] = 0ULL;
  work[3ULL] = 0ULL;
  work[4ULL] = 0ULL;@EXTRA_INIT_HDR@
  work[2048ULL] = 0ULL;@EXTRA_INIT_POOL@
  if (mode == 0ULL) {
    if (n_exprs != 2ULL) { return 0ULL; }
    if (crp_@TAG@_eval_diff(prob, pwords, work, unit, 2ULL) == 0ULL) { return 0ULL; }
    if (work[128ULL] == 0ULL) { return 1ULL; }
    return 0ULL;
  }
  if (mode == 1ULL) {
    if (n_exprs < 2ULL) { return 0ULL; }
    u64 m = n_exprs - 2ULL;
    if (m > 256ULL) { return 0ULL; }
    u64 pos = crp_@TAG@_load_hyps(prob, pwords, work, unit, m);
    if (pos == 0ULL) { return 0ULL; }
    if (crp_@TAG@_eval_diff(prob, pwords, work, unit, pos) == 0ULL) { return 0ULL; }
    return crp_@TAG@_check_cert_eq(cert, cwords, work, unit);
  }
  if (mode == 2ULL) {
    if (n_exprs > 256ULL) { return 0ULL; }
    u64 pos = crp_@TAG@_load_hyps(prob, pwords, work, unit, n_exprs);
    if (pos == 0ULL) { return 0ULL; }
    return crp_@TAG@_check_cert_unsat(cert, cwords, work, unit);
  }
  return 0ULL;
}

u64 crp_@TAG@_check(u64 *prob, u64 prob_len, u64 *cert, u64 cert_len, u64 *work, u64 work_len) {
  if ((prob_len & 7ULL) != 0ULL) { return 0ULL; }
  if ((cert_len & 7ULL) != 0ULL) { return 0ULL; }
  if ((work_len & 7ULL) != 0ULL) { return 0ULL; }
  return crp_@TAG@_check_words(prob, prob_len >> 3ULL, cert, cert_len >> 3ULL,
    work, work_len >> 3ULL);
}
"

/-- Shared 17-function C0 RPN polynomial normalizer and certificate checker template. -/
def commRingRpnTemplate : String :=
  commRingRpnArithTemplate ++ commRingRpnEvalTemplate

/-- Render a complete `CommRing` RPN C0 translation unit from `cfg`. -/
def mkCommRingRpnProg (cfg : CommRingRpnProgCfg) : String :=
  let combEmpty := if cfg.fallibleCombine then "1ULL" else "0ULL"
  let combScanChk := if cfg.fallibleCombine then "\n    if (j == 0ULL) { return 0ULL; }" else ""
  let combRet := if cfg.fallibleCombine then "k + 1ULL" else "k"
  let mkCombCall (lenExpr : String) : String :=
    if cfg.fallibleCombine then
      "  u64 kp1 = crp_" ++ cfg.tag ++ "_combine(work, unit, ttop, " ++ lenExpr ++ ");\n" ++
      "  if (kp1 == 0ULL) { return 0ULL; }\n" ++
      "  u64 k = kp1 - 1ULL;"
    else
      "  u64 k = crp_" ++ cfg.tag ++ "_combine(work, unit, ttop, " ++ lenExpr ++ ");"
  ((((((((((((((((((commRingRpnTemplate.replace "@PREFIX_SRC@" cfg.prefixSrc)
    |>.replace "@TAG@" cfg.tag)
    |>.replace "@POOL_UNITS@" cfg.poolUnits)
    |>.replace "@COEF_ZERO@" cfg.coefZero)
    |>.replace "@COEF_ONE@" cfg.coefOne)
    |>.replace "@ADD_SUM_BODY@" cfg.addSumBody)
    |>.replace "@COMB_EMPTY@" combEmpty)
    |>.replace "@COMB_SCAN_CHK@" combScanChk)
    |>.replace "@COMB_RET@" combRet)
    |>.replace "@OP_NEG_BODY@" cfg.opNegBody)
    |>.replace "@ADDSUB_NEG_BODY@" cfg.addsubNegBody)
    |>.replace "@COMB_CALL_AB@" (mkCombCall "alen + blen"))
    |>.replace "@MUL_PROD_BODY@" cfg.mulProdBody)
    |>.replace "@COMB_CALL_CNT@" (mkCombCall "cnt"))
    |>.replace "@OP1_DECODE_STMT@" cfg.op1DecodeStmt)
    |>.replace "@OP1_ZERO_COND@" cfg.op1ZeroCond)
    |>.replace "@OP1_COEF_EXPR@" cfg.op1CoefExpr)
    |>.replace "@MIN_WWORDS@" cfg.minWwords)
  |>.replace "@UNIT_SHIFT@" cfg.unitShift
  |>.replace "@EXTRA_INIT_HDR@" cfg.extraInitHdr
  |>.replace "@EXTRA_INIT_POOL@" cfg.extraInitPool

/-- Profile A (`BitVec 64` native wrapping `u64`, zero BigNum) scalar configuration. -/
def bv64RpnProgCfg : CommRingRpnProgCfg where
  tag := "bv64"
  poolUnits := "2ULL"
  coefZero := "0ULL"
  coefOne := "1ULL"
  addSumBody := "    sum = sum + tcoef[base + idxj];"
  fallibleCombine := false
  opNegBody :=
    "    tmon[ttop + i] = tmon[abase + i];\n" ++
    "    tcoef[ttop + i] = 0ULL - tcoef[abase + i];"
  addsubNegBody := "      tcoef[ttop + alen + j] = 0ULL - c;"
  mulProdBody := "    u64 c = ca * tcoef[bbase + j];"
  op1DecodeStmt := "    u64 c = (u64)(((i64)w) >> 8);"
  op1ZeroCond := "c == 0ULL"
  op1CoefExpr := "c"
  minWwords := "2560ULL"
  unitShift := "3ULL"

/-- Profile B tagged-`Int` + `LcnfC0BigNum` scalar arithmetic helpers (`crp_bn_pack`,
`crp_bn_unpack`, `crp_int_neg`, `crp_int_add`, `crp_int_mul`). -/
def crpIntBnSrc : String := "
extern u64 bn_trim(u64 buf, u64 n);
extern void bn_copy(u64 dst, u64 src, u64 n);
extern i64 bn_cmp(u64 a, u64 na, u64 b, u64 nb);
extern u64 bn_add(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bn_sub(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bn_mul(u64 a, u64 na, u64 b, u64 nb, u64 out);

u64 crp_bn_pack(u64 *work, u64 unit, u64 sign, u64 nlimbs) {
  u64 *bn_pool = work + 2048ULL + 9ULL * unit;
  u64 *bn_out = work + 2048ULL + 15ULL * unit;
  u64 n = bn_trim((u64)bn_out, nlimbs);
  if (n == 0ULL) { return 1ULL; }
  if (n == 1ULL) {
    u64 v = bn_out[0ULL];
    if (sign == 0ULL) {
      if (v < 4611686018427387904ULL) {
        return (v << 1ULL) | 1ULL;
      }
    } else {
      if (v <= 4611686018427387904ULL) {
        u64 negv = 0ULL - v;
        return (negv << 1ULL) | 1ULL;
      }
    }
  }
  u64 btop = work[7ULL];
  u64 bcap = 4ULL * unit;
  if (n >= bcap || btop > bcap - 1ULL - n) { return 0ULL; }
  bn_pool[btop] = (n << 1ULL) | (sign & 1ULL);
  bn_copy((u64)(bn_pool + btop + 1ULL), (u64)bn_out, n);
  work[7ULL] = btop + 1ULL + n;
  return btop << 1ULL;
}

u64 crp_bn_unpack(u64 *bn_pool, u64 c, u64 *dst, u64 cap, u64 *sign_out) {
  if ((c & 1ULL) != 0ULL) {
    i64 sv = ((i64)c) >> 1;
    if (sv == 0) {
      *sign_out = 0ULL;
      return 0ULL;
    }
    if (cap < 1ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
    if (sv > 0) {
      *sign_out = 0ULL;
      dst[0ULL] = (u64)sv;
      return 1ULL;
    }
    *sign_out = 1ULL;
    dst[0ULL] = 0ULL - (u64)sv;
    return 1ULL;
  }
  u64 off = c >> 1ULL;
  u64 hdr = bn_pool[off];
  u64 n = hdr >> 1ULL;
  if (n > cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  *sign_out = hdr & 1ULL;
  bn_copy((u64)dst, (u64)(bn_pool + off + 1ULL), n);
  return n;
}

u64 crp_int_neg(u64 *work, u64 unit, u64 a) {
  if ((a & 1ULL) != 0ULL) {
    i64 sa = ((i64)a) >> 1;
    if (sa > -4611686018427387904) {
      return (((u64)(0 - sa)) << 1ULL) | 1ULL;
    }
    u64 *bn_out = work + 2048ULL + 15ULL * unit;
    bn_out[0ULL] = 4611686018427387904ULL;
    return crp_bn_pack(work, unit, 0ULL, 1ULL);
  }
  u64 *bn_pool = work + 2048ULL + 9ULL * unit;
  u64 *bn_out = work + 2048ULL + 15ULL * unit;
  u64 off = a >> 1ULL;
  u64 hdr = bn_pool[off];
  u64 n = hdr >> 1ULL;
  if (n > unit) { return 0ULL; }
  u64 sign = (hdr & 1ULL) ^ 1ULL;
  bn_copy((u64)bn_out, (u64)(bn_pool + off + 1ULL), n);
  return crp_bn_pack(work, unit, sign, n);
}

u64 crp_int_add(u64 *work, u64 unit, u64 a, u64 b) {
  if ((a & 1ULL) != 0ULL && (b & 1ULL) != 0ULL) {
    i64 sa = ((i64)a) >> 1;
    i64 sb = ((i64)b) >> 1;
    i64 s = sa + sb;
    if (s >= -4611686018427387904 && s < 4611686018427387904) {
      return (((u64)s) << 1ULL) | 1ULL;
    }
  }
  u64 *bn_pool = work + 2048ULL + 9ULL * unit;
  u64 *bn_a = work + 2048ULL + 13ULL * unit;
  u64 *bn_b = work + 2048ULL + 14ULL * unit;
  u64 *bn_out = work + 2048ULL + 15ULL * unit;
  u64 na = crp_bn_unpack(bn_pool, a, bn_a, unit, work + 8ULL);
  if (na == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 nb = crp_bn_unpack(bn_pool, b, bn_b, unit, work + 9ULL);
  if (nb == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 sa = work[8ULL];
  u64 sb = work[9ULL];
  if (sa == sb) {
    u64 mx = (na > nb) ? na : nb;
    if (mx + 1ULL > unit) { return 0ULL; }
    u64 no = bn_add((u64)bn_a, na, (u64)bn_b, nb, (u64)bn_out);
    return crp_bn_pack(work, unit, sa, no);
  }
  i64 cmp = bn_cmp((u64)bn_a, na, (u64)bn_b, nb);
  if (cmp == 0) { return 1ULL; }
  if (cmp > 0) {
    u64 no = bn_sub((u64)bn_a, na, (u64)bn_b, nb, (u64)bn_out);
    return crp_bn_pack(work, unit, sa, no);
  }
  u64 no = bn_sub((u64)bn_b, nb, (u64)bn_a, na, (u64)bn_out);
  return crp_bn_pack(work, unit, sb, no);
}

u64 crp_int_mul(u64 *work, u64 unit, u64 a, u64 b) {
  if (a == 1ULL || b == 1ULL) { return 1ULL; }
  if ((a & 1ULL) != 0ULL && (b & 1ULL) != 0ULL) {
    i64 sa = ((i64)a) >> 1;
    i64 sb = ((i64)b) >> 1;
    if (sa > -2147483648 && sa < 2147483648 && sb > -2147483648 && sb < 2147483648) {
      i64 p = sa * sb;
      return (((u64)p) << 1ULL) | 1ULL;
    }
  }
  u64 *bn_pool = work + 2048ULL + 9ULL * unit;
  u64 *bn_a = work + 2048ULL + 13ULL * unit;
  u64 *bn_b = work + 2048ULL + 14ULL * unit;
  u64 *bn_out = work + 2048ULL + 15ULL * unit;
  u64 na = crp_bn_unpack(bn_pool, a, bn_a, unit, work + 8ULL);
  if (na == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 nb = crp_bn_unpack(bn_pool, b, bn_b, unit, work + 9ULL);
  if (nb == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  if (na > unit || nb > unit - na) { return 0ULL; }
  u64 no = bn_mul((u64)bn_a, na, (u64)bn_b, nb, (u64)bn_out);
  return crp_bn_pack(work, unit, work[8ULL] ^ work[9ULL], no);
}"

/-- Profile B (`[Lean.Grind.CommRing α]` / `Int` + `LcnfC0BigNum`) scalar configuration. -/
def intRpnProgCfg : CommRingRpnProgCfg where
  tag := "int"
  prefixSrc := crpIntBnSrc
  poolUnits := "3ULL"
  coefZero := "1ULL"
  coefOne := "3ULL"
  addSumBody :=
    "    sum = crp_int_add(work, unit, sum, tcoef[base + idxj]);\n" ++
    "    if (sum == 0ULL) { return 0ULL; }"
  fallibleCombine := true
  opNegBody :=
    "    u64 nc = crp_int_neg(work, unit, tcoef[abase + i]);\n" ++
    "    if (nc == 0ULL) { return 0ULL; }\n" ++
    "    tmon[ttop + i] = tmon[abase + i];\n" ++
    "    tcoef[ttop + i] = nc;"
  addsubNegBody :=
    "      u64 nc = crp_int_neg(work, unit, c);\n" ++
    "      if (nc == 0ULL) { return 0ULL; }\n" ++
    "      tcoef[ttop + alen + j] = nc;"
  mulProdBody :=
    "    u64 c = crp_int_mul(work, unit, ca, tcoef[bbase + j]);\n" ++
    "    if (c == 0ULL) { return 0ULL; }"
  op1DecodeStmt := "    i64 sv = ((i64)w) >> 8;"
  op1ZeroCond := "sv == 0"
  op1CoefExpr := "(((u64)sv) << 1ULL) | 1ULL"
  minWwords := "3072ULL"
  unitShift := "4ULL"
  extraInitHdr := "\n  work[7ULL] = 1ULL;"
  extraInitPool := "\n  work[2048ULL + 9ULL * unit] = 0ULL;"

/-- Complete C0 translation-unit source for Profile A (`crpBv64Core`). -/
def crpBv64CoreSrc : String := mkCommRingRpnProg bv64RpnProgCfg

/-- Complete C0 translation-unit source for Profile B (`crpIntCore`). -/
def crpIntCoreSrc : String := mkCommRingRpnProg intRpnProgCfg

end

end LeanQbe.T.Examples.GrindCheckers.CommRing
