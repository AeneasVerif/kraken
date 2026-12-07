/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.Bytes
public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_copy
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_zero
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp_fixed
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_mul
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
meta import LeanQbe.T.Frontend.C0

/-!
# `GrindCheckers.Linarith.LfkProgram`: Verified C0 `Linarith` Monolithic Farkas Checker (`LFK1`)

Pure C0, acyclic, `<= 6` args, `0` externs (directly links verified `LcnfC0BigNum` routines
`bn_trim`, `bn_copy`, `bn_zero`, `bn_cmp_fixed`, `bn_cmp`, `bn_add`, `bn_mul`), `0` `malloc`:
- **Fast path (`flags == 0`):** `lfk_accum_i128` uses `c0_umul128` + `c0_addc64` with unsigned
  128-bit `(pos_lo, pos_hi)` vs `(neg_lo, neg_hi)` accumulators per variable. If any 128-bit
  accumulator overflows, it returns `2` to trigger automatic `LcnfC0BigNum` fallback!
- **Arbitrary-precision path (`flags == 1` or `i128` overflow fallback):** `lfk_accum_bn` calls
  `bn_mul`, `bn_add` (accelerated by `FastInterp.LimbKernel`!), `bn_copy`, `bn_cmp`, `bn_trim`,
  `bn_zero` over separate unsigned `pos[v]` and `neg[v]` multi-limb accumulators.
- **Entry point:** `lfk_check_bytes(prob, prob_len, cert, cert_len, work, work_len)` compatible
  with BOTH `FastInterp` (`Verified6`) and `LeanQbeNative` JIT (`NativeProc`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

@[expose] public section

local elab "lfk_c0! " pfx:ident src:str : command => do
  let srcId := Lean.mkIdent (pfx.getId.appendAfter "_src")
  Lean.Elab.Command.elabCommand (← `(def $srcId : String := $src))
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitWf := true)

lfk_c0! lfkCore "
extern u64 bn_trim(u64 buf, u64 n);
extern void bn_copy(u64 dst, u64 src, u64 n);
extern void bn_zero(u64 dst, u64 n);
extern i64 bn_cmp(u64 a, u64 na, u64 b, u64 nb);
extern u64 bn_add(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bn_mul(u64 a, u64 na, u64 b, u64 nb, u64 out);

u64 lfk_add128_pair(u64 *pair, u64 plo, u64 phi) {
  u64 alo = pair[0ULL];
  u64 ahi = pair[1ULL];
  u64 nlo = 0ULL;
  u64 nhi = 0ULL;
  bool c1 = false;
  bool c2 = false;
  C0_TIE2(nlo, c1, c0_addc64(alo, plo, false));
  C0_TIE2(nhi, c2, c0_addc64(ahi, phi, c1));
  if (c2) { return 2ULL; }
  pair[0ULL] = nlo;
  pair[1ULL] = nhi;
  return 1ULL;
}

u64 lfk_accum_hyp_i128(u64 *terms, u64 nt, u64 wmag, u64 wneg, u64 *work, u64 n_vars) {
  u64 t = 0ULL;
  while (t < nt) {
    u64 v = terms[2ULL * t];
    u64 craw = terms[2ULL * t + 1ULL];
    if (v >= n_vars) { return 0ULL; }
    if (wmag != 0ULL && craw != 0ULL) {
      u64 cneg = craw >> 63ULL;
      u64 cmag = (cneg != 0ULL) ? (0ULL - craw) : craw;
      u64 plo = 0ULL;
      u64 phi = 0ULL;
      C0_TIE2(plo, phi, c0_umul128(wmag, cmag));
      u64 st = 0ULL;
      if (wneg == cneg) {
        st = lfk_add128_pair(work + 4ULL * v, plo, phi);
      } else {
        st = lfk_add128_pair(work + 4ULL * v + 2ULL, plo, phi);
      }
      if (st != 1ULL) { return st; }
    }
    t = t + 1ULL;
  }
  return 1ULL;
}

u64 lfk_check_eq_i128(u64 *work, u64 n_vars) {
  u64 v = 0ULL;
  u64 b = 0ULL;
  while (v < n_vars) {
    if (work[b] != work[b + 2ULL]) { return 0ULL; }
    if (work[b + 1ULL] != work[b + 3ULL]) { return 0ULL; }
    b = b + 4ULL;
    v = v + 1ULL;
  }
  return 1ULL;
}

u64 lfk_accum_i128(u64 *prob, u64 plen_w, u64 *cert, u64 clen_w, u64 *work, u64 wlen_w) {
  u64 n_vars = prob[0ULL] >> 32ULL;
  u64 n_hyps = prob[1ULL] & 0xFFFFFFFFULL;
  if (wlen_w < 4ULL * n_vars) { return 0ULL; }
  bn_zero((u64)work, 4ULL * n_vars);
  u64 h = 0ULL;
  u64 p_idx = 2ULL;
  u64 has_strict = 0ULL;
  while (h < n_hyps) {
    if (p_idx >= plen_w) { return 0ULL; }
    u64 hw = prob[p_idx];
    u64 kind = hw & 255ULL;
    u64 nt = (hw >> 8ULL) & 0xFFFFFFULL;
    if (kind > 2ULL) { return 0ULL; }
    u64 p_terms = p_idx + 1ULL;
    if (2ULL * nt > plen_w - p_terms) { return 0ULL; }
    u64 wraw = cert[2ULL + h];
    u64 wneg = wraw >> 63ULL;
    u64 wmag = (wneg != 0ULL) ? (0ULL - wraw) : wraw;
    if (kind != 2ULL && wneg != 0ULL) { return 0ULL; }
    if (kind == 1ULL && wmag != 0ULL) { has_strict = 1ULL; }
    u64 st = lfk_accum_hyp_i128(prob + p_terms, nt, wmag, wneg, work, n_vars);
    if (st != 1ULL) { return st; }
    p_idx = p_terms + 2ULL * nt;
    h = h + 1ULL;
  }
  if (p_idx != plen_w) { return 0ULL; }
  if (has_strict == 0ULL) { return 0ULL; }
  return lfk_check_eq_i128(work, n_vars);
}

u64 lfk_bn_add_acc(u64 acc, u64 acc_len, u64 acc_cap, u64 prod, u64 prod_len, u64 sum_buf) {
  u64 m = (acc_len > prod_len) ? acc_len : prod_len;
  if (m + 1ULL > acc_cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 nl = bn_add(acc, acc_len, prod, prod_len, sum_buf);
  bn_copy(acc, sum_buf, nl);
  return nl;
}

u64 lfk_accum_hyp_bn(u64 *terms, u64 nt, u64 wptr, u64 wdesc, u64 *work, u64 meta) {
  u64 n_vars = meta & 0xFFFFFFFFULL;
  u64 acc_cap = meta >> 32ULL;
  u64 wneg = wdesc & 1ULL;
  u64 wlimbs = wdesc >> 1ULL;
  u64 nv_cap = n_vars * acc_cap;
  u64 *pos_base = work;
  u64 *neg_base = work + nv_cap;
  u64 *plen_arr = work + 2ULL * nv_cap;
  u64 *nlen_arr = plen_arr + n_vars;
  u64 *coeff_buf = nlen_arr + n_vars;
  u64 *prod_buf = coeff_buf + 2ULL;
  u64 *sum_buf = prod_buf + acc_cap;
  u64 t = 0ULL;
  while (t < nt) {
    u64 v = terms[2ULL * t];
    u64 craw = terms[2ULL * t + 1ULL];
    if (v >= n_vars) { return 0ULL; }
    if (wlimbs != 0ULL && craw != 0ULL) {
      u64 cneg = craw >> 63ULL;
      u64 cmag = (cneg != 0ULL) ? (0ULL - craw) : craw;
      coeff_buf[0ULL] = cmag;
      u64 plen = bn_mul(wptr, wlimbs, (u64)coeff_buf, 1ULL, (u64)prod_buf);
      u64 psign = wneg ^ cneg;
      if (psign == 0ULL) {
        u64 acc = (u64)(pos_base + v * acc_cap);
        u64 nl = lfk_bn_add_acc(acc, plen_arr[v], acc_cap, (u64)prod_buf, plen, (u64)sum_buf);
        if (nl == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
        plen_arr[v] = nl;
      } else {
        u64 acc = (u64)(neg_base + v * acc_cap);
        u64 nl = lfk_bn_add_acc(acc, nlen_arr[v], acc_cap, (u64)prod_buf, plen, (u64)sum_buf);
        if (nl == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
        nlen_arr[v] = nl;
      }
    }
    t = t + 1ULL;
  }
  return 1ULL;
}

u64 lfk_check_eq_bn(u64 *work, u64 n_vars, u64 acc_cap) {
  u64 nv_cap = n_vars * acc_cap;
  u64 *pos_base = work;
  u64 *neg_base = work + nv_cap;
  u64 *plen_arr = work + 2ULL * nv_cap;
  u64 *nlen_arr = plen_arr + n_vars;
  u64 v = 0ULL;
  while (v < n_vars) {
    i64 c = bn_cmp((u64)(pos_base + v * acc_cap), plen_arr[v],
                   (u64)(neg_base + v * acc_cap), nlen_arr[v]);
    if (c != 0) { return 0ULL; }
    v = v + 1ULL;
  }
  return 1ULL;
}

u64 lfk_accum_bn(u64 *prob, u64 plen_w, u64 *cert, u64 clen_w, u64 *work, u64 wlen_w) {
  u64 n_vars = prob[0ULL] >> 32ULL;
  u64 n_hyps = prob[1ULL] & 0xFFFFFFFFULL;
  u64 max_limbs = cert[0ULL] >> 32ULL;
  u64 flags = cert[1ULL];
  u64 acc_cap = (flags == 0ULL) ? 4ULL : (max_limbs + 2ULL);
  if (flags != 0ULL && (max_limbs == 0ULL || max_limbs > 1024ULL)) { return 0ULL; }
  u64 nv_cap = n_vars * acc_cap;
  u64 need = 2ULL * nv_cap + 2ULL * n_vars + 2ULL + 2ULL * acc_cap;
  if (wlen_w < need) { return 0ULL; }
  bn_zero((u64)(work + 2ULL * nv_cap), 2ULL * n_vars);
  u64 *w1_buf = work + 2ULL * nv_cap + 2ULL * n_vars + 1ULL;
  u64 meta = n_vars | (acc_cap << 32ULL);
  u64 h = 0ULL;
  u64 p_idx = 2ULL;
  u64 c_idx = 2ULL;
  u64 has_strict = 0ULL;
  while (h < n_hyps) {
    if (p_idx >= plen_w) { return 0ULL; }
    u64 hw = prob[p_idx];
    u64 kind = hw & 255ULL;
    u64 nt = (hw >> 8ULL) & 0xFFFFFFULL;
    if (kind > 2ULL) { return 0ULL; }
    u64 p_terms = p_idx + 1ULL;
    if (2ULL * nt > plen_w - p_terms) { return 0ULL; }
    u64 wptr = 0ULL;
    u64 wneg = 0ULL;
    u64 wlimbs = 0ULL;
    if (flags == 0ULL) {
      u64 wraw = cert[2ULL + h];
      wneg = wraw >> 63ULL;
      u64 wmag = (wneg != 0ULL) ? (0ULL - wraw) : wraw;
      w1_buf[0ULL] = wmag;
      wptr = (u64)w1_buf;
      wlimbs = (wmag == 0ULL) ? 0ULL : 1ULL;
    } else {
      if (c_idx >= clen_w) { return 0ULL; }
      u64 dw = cert[c_idx];
      c_idx = c_idx + 1ULL;
      wneg = dw & 1ULL;
      wlimbs = dw >> 1ULL;
      if (wlimbs + 1ULL > acc_cap) { return 0ULL; }
      if (wlimbs > clen_w - c_idx) { return 0ULL; }
      wptr = (u64)(cert + c_idx);
      c_idx = c_idx + wlimbs;
    }
    if (kind != 2ULL && wneg != 0ULL) { return 0ULL; }
    if (kind == 1ULL && wlimbs != 0ULL) {
      if (bn_trim(wptr, wlimbs) != 0ULL) { has_strict = 1ULL; }
    }
    u64 wdesc = wneg | (wlimbs << 1ULL);
    u64 st = lfk_accum_hyp_bn(prob + p_terms, nt, wptr, wdesc, work, meta);
    if (st == 0ULL) { return 0ULL; }
    p_idx = p_terms + 2ULL * nt;
    h = h + 1ULL;
  }
  if (p_idx != plen_w) { return 0ULL; }
  if (has_strict == 0ULL) { return 0ULL; }
  return lfk_check_eq_bn(work, n_vars, acc_cap);
}

u64 lfk_check_words(u64 *prob, u64 plen_w, u64 *cert, u64 clen_w, u64 *work, u64 wlen_w) {
  if (plen_w < 2ULL) { return 0ULL; }
  if (clen_w < 2ULL) { return 0ULL; }
  u64 h0 = prob[0ULL];
  if ((h0 & 0xFFFFFFFFULL) != 0x314B464CULL) { return 0ULL; }
  u64 n_vars = h0 >> 32ULL;
  u64 h1 = prob[1ULL];
  u64 n_hyps = h1 & 0xFFFFFFFFULL;
  u64 tot_terms = h1 >> 32ULL;
  if (n_vars == 0ULL || n_hyps == 0ULL) { return 0ULL; }
  if (n_vars > 0x100000ULL || n_hyps > 0x100000ULL || tot_terms > 0x1000000ULL) { return 0ULL; }
  if (plen_w != 2ULL + n_hyps + 2ULL * tot_terms) { return 0ULL; }
  u64 ch0 = cert[0ULL];
  if ((ch0 & 0xFFFFFFFFULL) != n_hyps) { return 0ULL; }
  u64 flags = cert[1ULL];
  if (flags == 0ULL) {
    if (clen_w != 2ULL + n_hyps) { return 0ULL; }
    u64 st = lfk_accum_i128(prob, plen_w, cert, clen_w, work, wlen_w);
    if (st == 2ULL) {
      return lfk_accum_bn(prob, plen_w, cert, clen_w, work, wlen_w);
    }
    return st;
  }
  if (flags == 1ULL) {
    return lfk_accum_bn(prob, plen_w, cert, clen_w, work, wlen_w);
  }
  return 0ULL;
}

u64 lfk_check_bytes(u64 *prob, u64 prob_len, u64 *cert, u64 cert_len,
                    u64 *work, u64 work_len) {
  if ((prob_len & 7ULL) != 0ULL) { return 0ULL; }
  if ((cert_len & 7ULL) != 0ULL) { return 0ULL; }
  return lfk_check_words(prob, prob_len >> 3ULL, cert, cert_len >> 3ULL,
                         work, work_len >> 3ULL);
}
"

/-! ## Linked Self-Contained Module (`lfkModule`, `0` externs, `0` exits) -/

/-- Complete self-contained function list: 7 verified `LcnfC0BigNum` primitives + 9 `lfk_*` fns. -/
def lfkFns : List Fn :=
  [bn_trim, bn_copy, bn_zero, bn_cmp_fixed, bn_cmp, bn_add, bn_mul] ++ lfkCore_fns

/-- Complete self-contained `LFK1` QBE module (`0` externs, `0` exits, acyclic). -/
def lfkModule : Module := ⟨lfkFns, [], []⟩

/-! ## Specifications & Contracts -/

/-- Signed integer value of a `(wmag, wneg)` magnitude-sign pair (`wneg ∈ {0, 1}`). -/
def signedMag (wmag : Nat) (wneg : BitVec 64) : Int :=
  if wneg = 0#64 then (wmag : Int) else -(wmag : Int)

/-- Value of variable `v`'s signed 128-bit `(pos_lo, pos_hi) - (neg_lo, neg_hi)` accumulator. -/
def accVal128 (ws : List (BitVec 64)) (v : Nat) : Int :=
  ((ws.getD (4 * v) 0#64).toNat + 2 ^ 64 * (ws.getD (4 * v + 1) 0#64).toNat : Int) -
  ((ws.getD (4 * v + 2) 0#64).toNat + 2 ^ 64 * (ws.getD (4 * v + 3) 0#64).toNat : Int)

/-- Slice of variable `v`'s `accCap`-limb block inside a flat `nVars * accCap` word array. -/
def limbSlot (arr : List (BitVec 64)) (v accCap : Nat) : List (BitVec 64) :=
  (arr.drop (v * accCap)).take accCap

/-- Unsigned multi-limb value of variable `v` in `(arr, lenArr)`. -/
def bnSlotVal (arr lenArr : List (BitVec 64)) (v accCap : Nat) : Nat :=
  limbsVal ((limbSlot arr v accCap).take (lenArr.getD v 0#64).toNat)

/-- Signed multi-limb accumulator value `pos[v] - neg[v]` for variable `v`. -/
def accValBn (posWs negWs plenWs nlenWs : List (BitVec 64)) (v accCap : Nat) : Int :=
  (bnSlotVal posWs plenWs v accCap : Int) - (bnSlotVal negWs nlenWs v accCap : Int)

/-- Pure Farkas refutation witness established when `lfk_check_words` / `lfk_check_bytes`
returns `1#64`. -/
def LfkUnsatWitness (pws : List (BitVec 64)) : Prop :=
  ∃ (nVars : Nat) (hs : List LinHyp) (ws : List Int) (endOff : Nat),
    2 ≤ pws.length ∧
    decodeHyps pws ((pws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hs, endOff) ∧
    hs.length = ws.length ∧
    (∀ h ∈ hs, ∀ t ∈ h.terms, t.var < nVars) ∧
    (∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0) ∧
    (∃ i, ∃ (hi : i < hs.length), (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0) ∧
    (∀ v < nVars, weightedCoeff hs ws v = 0)

/-- Contract for `lfk_add128_pair(pair, plo, phi)`. -/
def lfkAdd128PairSpec : Spec [i64, i64, i64] [i64] :=
  fun (pairPtr, plo, phi, ()) m Q _ =>
    ∃ (lo hi : BitVec 64) (R : Mem 64 → Prop),
      (array64 pairPtr [lo, hi] ⋆ R) m ∧
      ∀ (rc lo' hi' : BitVec 64) (m' : Mem 64),
        (array64 pairPtr [lo', hi'] ⋆ R) m' →
        (rc = 1#64 →
          lo'.toNat + 2 ^ 64 * hi'.toNat =
            (lo.toNat + 2 ^ 64 * hi.toNat) + (plo.toNat + 2 ^ 64 * phi.toNat)) →
        Q (rc, ()) m'

/-- Contract for `lfk_accum_hyp_i128(terms, nt, wmag, wneg, work, n_vars)`. -/
def lfkAccumHypI128Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (termsPtr, nt, wmag, wneg, workPtr, nVars, ()) m Q _ =>
    ∃ (ts ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 termsPtr ts ⋆ array64 workPtr ws ⋆ R) m ∧
      ts.length = 2 * nt.toNat ∧
      4 * nVars.toNat ≤ ws.length ∧
      ts.length < 2 ^ 58 ∧ ws.length < 2 ^ 58 ∧ nVars.toNat < 2 ^ 32 ∧
      (wneg = 0#64 ∨ wneg = 1#64) ∧
      ∀ (rc : BitVec 64) (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length →
        (array64 termsPtr ts ⋆ array64 workPtr ws' ⋆ R) m' →
        (rc = 1#64 →
          (∀ t ∈ decodeTerms ts 0 nt.toNat, t.var < nVars.toNat) ∧
          (∀ v < nVars.toNat,
            accVal128 ws' v =
              accVal128 ws v +
                signedMag wmag.toNat wneg * termsCoeff (decodeTerms ts 0 nt.toNat) v)) →
        Q (rc, ()) m'

/-- Contract for `lfk_check_eq_i128(work, n_vars)`. -/
def lfkCheckEqI128Spec : Spec [i64, i64] [i64] :=
  fun (workPtr, nVars, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 workPtr ws ⋆ R) m ∧
      4 * nVars.toNat ≤ ws.length ∧ ws.length < 2 ^ 58 ∧ nVars.toNat < 2 ^ 32 ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ v < nVars.toNat, accVal128 ws v = 0) →
        Q (rc, ()) m

/-- Contract for `lfk_accum_i128(prob, plen_w, cert, clen_w, work, wlen_w)`. -/
def lfkAccumI128Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plenW, certPtr, clenW, workPtr, wlenW, ()) m Q _ =>
    ∃ (pws cws wws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) m ∧
      plenW.toNat = pws.length ∧ clenW.toNat = cws.length ∧ wlenW.toNat = wws.length ∧
      2 ≤ pws.length ∧ 2 ≤ cws.length ∧
      pws.length < 2 ^ 58 ∧ cws.length < 2 ^ 58 ∧ wws.length < 2 ^ 58 ∧
      0 < (pws.getD 0 0#64).toNat / 2 ^ 32 ∧
      (pws.getD 0 0#64).toNat / 2 ^ 32 ≤ 0x100000 ∧
      (pws.getD 1 0#64).toNat % 2 ^ 32 ≤ 0x100000 ∧
      cws.length = 2 + (pws.getD 1 0#64).toNat % 2 ^ 32 ∧
      ∀ (rc : BitVec 64) (wws' : List (BitVec 64)) (m' : Mem 64),
        wws'.length = wws.length →
        (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' →
        (rc = 1#64 → LfkUnsatWitness pws) →
        Q (rc, ()) m'

/-- Contract for `lfk_bn_add_acc(acc, acc_len, acc_cap, prod, prod_len, sum_buf)`. -/
def lfkBnAddAccSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (accPtr, accLen, accCap, prodPtr, prodLen, sumPtr, ()) m Q _ =>
    ∃ (accWs prodWs sumWs : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 accPtr accWs ⋆ array64 prodPtr prodWs ⋆ array64 sumPtr sumWs ⋆ R) m ∧
      accWs.length = accCap.toNat ∧
      sumWs.length = accCap.toNat ∧
      accLen.toNat ≤ accCap.toNat ∧
      prodLen.toNat ≤ prodWs.length ∧
      prodLen.toNat < 2 ^ 58 ∧
      accCap.toNat < 2 ^ 58 ∧
      ∀ (rc : BitVec 64) (accWs' sumWs' : List (BitVec 64)) (m' : Mem 64),
        accWs'.length = accWs.length → sumWs'.length = sumWs.length →
        (array64 accPtr accWs' ⋆ array64 prodPtr prodWs ⋆ array64 sumPtr sumWs' ⋆ R) m' →
        (rc ≠ 18446744073709551615#64 →
          rc.toNat ≤ accCap.toNat ∧
          limbsVal (accWs'.take rc.toNat) =
            limbsVal (accWs.take accLen.toNat) + limbsVal (prodWs.take prodLen.toNat)) →
        Q (rc, ()) m'

/-- Contract for `lfk_accum_hyp_bn(terms, nt, wptr, wdesc, work, meta)`. -/
def lfkAccumHypBnSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (termsPtr, nt, wptr, wdesc, workPtr, metaWord, ()) m Q _ =>
    let nVars := metaWord.toNat % 2 ^ 32
    let accCap := metaWord.toNat / 2 ^ 32
    let wneg := wdesc &&& 1#64
    let wlimbs := wdesc.toNat / 2
    let nvCap := nVars * accCap
    ∃ (ts wWs posWs negWs plenWs nlenWs coeffWs prodWs sumWs : List (BitVec 64))
      (R : Mem 64 → Prop),
      (array64 termsPtr ts ⋆
       array64 wptr wWs ⋆
       array64 workPtr posWs ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) negWs ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) plenWs ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) nlenWs ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) coeffWs ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) prodWs ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))) sumWs ⋆
       R) m ∧
      ts.length = 2 * nt.toNat ∧ ts.length < 2 ^ 58 ∧
      wlimbs ≤ wWs.length ∧ wlimbs + 1 ≤ accCap ∧
      posWs.length = nvCap ∧ negWs.length = nvCap ∧
      plenWs.length = nVars ∧ nlenWs.length = nVars ∧
      coeffWs.length = 1 ∧ prodWs.length = accCap ∧ sumWs.length = accCap ∧
      0 < nVars ∧ nVars ≤ 0x100000 ∧ 2 ≤ accCap ∧ accCap ≤ 1026 ∧
      (∀ v < nVars, (plenWs.getD v 0#64).toNat ≤ accCap ∧ (nlenWs.getD v 0#64).toNat ≤ accCap) ∧
      ∀ (rc : BitVec 64) (posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' : List (BitVec 64))
        (m' : Mem 64),
        posWs'.length = nvCap → negWs'.length = nvCap →
        plenWs'.length = nVars → nlenWs'.length = nVars →
        coeffWs'.length = 1 → prodWs'.length = accCap → sumWs'.length = accCap →
        (array64 termsPtr ts ⋆
         array64 wptr wWs ⋆
         array64 workPtr posWs' ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) negWs' ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) plenWs' ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) nlenWs' ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) coeffWs' ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) prodWs' ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))) sumWs' ⋆
         R) m' →
        (rc ≠ 0#64 →
          (∀ t ∈ decodeTerms ts 0 nt.toNat, t.var < nVars) ∧
          (∀ v < nVars,
            (plenWs'.getD v 0#64).toNat ≤ accCap ∧ (nlenWs'.getD v 0#64).toNat ≤ accCap ∧
            accValBn posWs' negWs' plenWs' nlenWs' v accCap =
              accValBn posWs negWs plenWs nlenWs v accCap +
                signedMag (limbsVal (wWs.take wlimbs)) wneg *
                  termsCoeff (decodeTerms ts 0 nt.toNat) v)) →
        Q (rc, ()) m'

/-- Contract for `lfk_check_eq_bn(work, n_vars, acc_cap)`. -/
def lfkCheckEqBnSpec : Spec [i64, i64, i64] [i64] :=
  fun (workPtr, nVars, accCap, ()) m Q _ =>
    let nvCap := nVars.toNat * accCap.toNat
    ∃ (posWs negWs plenWs nlenWs : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 workPtr posWs ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) negWs ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) plenWs ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars.toNat))) nlenWs ⋆ R) m ∧
      posWs.length = nvCap ∧ negWs.length = nvCap ∧
      plenWs.length = nVars.toNat ∧ nlenWs.length = nVars.toNat ∧
      nVars.toNat ≤ 0x100000 ∧ accCap.toNat ≤ 1026 ∧
      (∀ v < nVars.toNat,
        (plenWs.getD v 0#64).toNat ≤ accCap.toNat ∧ (nlenWs.getD v 0#64).toNat ≤ accCap.toNat) ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ v < nVars.toNat, accValBn posWs negWs plenWs nlenWs v accCap.toNat = 0) →
        Q (rc, ()) m

/-- Contract for `lfk_accum_bn(prob, plen_w, cert, clen_w, work, wlen_w)`. -/
def lfkAccumBnSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plenW, certPtr, clenW, workPtr, wlenW, ()) m Q _ =>
    ∃ (pws cws wws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) m ∧
      plenW.toNat = pws.length ∧ clenW.toNat = cws.length ∧ wlenW.toNat = wws.length ∧
      2 ≤ pws.length ∧ 2 ≤ cws.length ∧
      pws.length < 2 ^ 58 ∧ cws.length < 2 ^ 58 ∧ wws.length < 2 ^ 58 ∧
      0 < (pws.getD 0 0#64).toNat / 2 ^ 32 ∧
      (pws.getD 0 0#64).toNat / 2 ^ 32 ≤ 0x100000 ∧
      (pws.getD 1 0#64).toNat % 2 ^ 32 ≤ 0x100000 ∧
      (cws.getD 1 0#64 = 0#64 → cws.length = 2 + (pws.getD 1 0#64).toNat % 2 ^ 32) ∧
      ∀ (rc : BitVec 64) (wws' : List (BitVec 64)) (m' : Mem 64),
        wws'.length = wws.length →
        (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' →
        (rc = 1#64 → LfkUnsatWitness pws) →
        Q (rc, ()) m'

/-- Contract for `lfk_check_words(prob, plen_w, cert, clen_w, work, wlen_w)`. -/
def lfkCheckWordsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plenW, certPtr, clenW, workPtr, wlenW, ()) m Q _ =>
    ∃ (pws cws wws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) m ∧
      plenW.toNat = pws.length ∧ clenW.toNat = cws.length ∧ wlenW.toNat = wws.length ∧
      pws.length < 2 ^ 58 ∧ cws.length < 2 ^ 58 ∧ wws.length < 2 ^ 58 ∧
      ∀ (rc : BitVec 64) (wws' : List (BitVec 64)) (m' : Mem 64),
        wws'.length = wws.length →
        (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' →
        (rc = 1#64 → LfkUnsatWitness pws) →
        Q (rc, ()) m'

/-- Contract for `lfk_check_bytes(prob, prob_len, cert, cert_len, work, work_len)`. -/
def lfkCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, probLen, certPtr, certLen, workPtr, workLen, ()) m Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) m ∧
      probLen.toNat = pb.length ∧ certLen.toNat = cb.length ∧ workLen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → ∃ pws : List (BitVec 64), bytes64 pws = pb ∧ LfkUnsatWitness pws) →
        Q (rc, ()) m'

/-- Canonical environment for `lfkModule` (`7` `LcnfC0BigNum` specs + `9` `lfk_*` specs). -/
def lfkEnv : Env
  | "bn_trim", [.bits 64, .bits 64], [.bits 64] => bnTrimSpec
  | "bn_copy", [.bits 64, .bits 64, .bits 64], [] => bnCopySpec
  | "bn_zero", [.bits 64, .bits 64], [] => bnZeroSpec
  | "bn_cmp_fixed", [.bits 64, .bits 64, .bits 64], [.bits 64] => bnCmpFixedSpec
  | "bn_cmp", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bnCmpSpec
  | "bn_add", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bnAddSpec
  | "bn_mul", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bnMulSpec
  | "lfk_add128_pair", [.bits 64, .bits 64, .bits 64], [.bits 64] => lfkAdd128PairSpec
  | "lfk_accum_hyp_i128", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => lfkAccumHypI128Spec
  | "lfk_check_eq_i128", [.bits 64, .bits 64], [.bits 64] => lfkCheckEqI128Spec
  | "lfk_accum_i128", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => lfkAccumI128Spec
  | "lfk_bn_add_acc", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => lfkBnAddAccSpec
  | "lfk_accum_hyp_bn", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => lfkAccumHypBnSpec
  | "lfk_check_eq_bn", [.bits 64, .bits 64, .bits 64], [.bits 64] => lfkCheckEqBnSpec
  | "lfk_accum_bn", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => lfkAccumBnSpec
  | "lfk_check_words", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => lfkCheckWordsSpec
  | "lfk_check_bytes", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => lfkCheckBytesSpec
  | _, _, _ => fun _ _ _ _ => False

end

end LeanQbe.T.Examples.GrindCheckers.Linarith
