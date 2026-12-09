/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Spec
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.GrindCheckers.Common.Elab

/-!
# `GrindCheckers.CommRing.MonProg`: Shared Monomial & Merge-Sort C0 Kernels

Acyclic, `<= 6` args, `0` externs, `0` malloc C0 kernels shared by BOTH Profile A (`BitVec 64`)
and Profile B (General `[Lean.Grind.CommRing α]`):

* `crp_min(a, b)`: branchless-join-free unsigned minimum.
* `crp_mon_cmp(pool, a, b)`: lexicographic compare of length-prefixed monomials; `0 → equal slice`.
* `crp_mon_mul(pool, a, b, dst, cap)`: single-loop sorted merge-multiplication of two monomials
  into append-only `pool[dst..]`, preserving `monWordsDen` in every `CommSemiring`.
* `crp_merge_pass(pool, tmon, ix, ix2, n, w)` and `crp_sort_ix(pool, tmon, ix, ix2, n)`:
  `O(n log n)` bottom-up merge sort over term indices `ix[0..n)`, proved to produce a
  `List.Perm` of `List.range n`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.Frontend.C0
open Std.ExtHashMap

@[expose] public section

grind_c0! crpMon "
u64 crp_min(u64 a, u64 b) {
  if (a < b) { return a; }
  return b;
}

i64 crp_mon_cmp(u64 *pool, u64 a, u64 b) {
  u64 la = pool[a];
  u64 lb = pool[b];
  if (la < lb) { return -1; }
  if (la > lb) { return 1; }
  u64 i = 0ULL;
  while (i < la) {
    u64 xa = pool[a + 1ULL + i];
    u64 xb = pool[b + 1ULL + i];
    if (xa < xb) { return -1; }
    if (xa > xb) { return 1; }
    i = i + 1ULL;
  }
  return 0;
}

u64 crp_mon_mul(u64 *pool, u64 a, u64 b, u64 dst, u64 cap) {
  u64 la = pool[a];
  u64 lb = pool[b];
  if (la > cap) { return 0ULL; }
  if (lb > cap) { return 0ULL; }
  u64 maxk = la + lb;
  if (maxk >= cap) { return 0ULL; }
  if (dst > cap - 1ULL - maxk) { return 0ULL; }
  u64 i = 0ULL;
  u64 j = 0ULL;
  u64 k = 0ULL;
  while (i + j < maxk) {
    if (j >= lb) {
      pool[dst + 1ULL + k] = pool[a + 1ULL + i];
      i = i + 1ULL;
      k = k + 1ULL;
      continue;
    }
    if (i >= la) {
      pool[dst + 1ULL + k] = pool[b + 1ULL + j];
      j = j + 1ULL;
      k = k + 1ULL;
      continue;
    }
    u64 wa = pool[a + 1ULL + i];
    u64 wb = pool[b + 1ULL + j];
    u64 va = wa >> 32ULL;
    u64 vb = wb >> 32ULL;
    if (va < vb) {
      pool[dst + 1ULL + k] = wa;
      i = i + 1ULL;
      k = k + 1ULL;
      continue;
    }
    if (va > vb) {
      pool[dst + 1ULL + k] = wb;
      j = j + 1ULL;
      k = k + 1ULL;
      continue;
    }
    u64 pa = wa & 0xFFFFFFFFULL;
    u64 pb = wb & 0xFFFFFFFFULL;
    u64 ps = pa + pb;
    if (ps >= 0x100000000ULL) { return 0ULL; }
    pool[dst + 1ULL + k] = (va << 32ULL) | ps;
    i = i + 1ULL;
    j = j + 1ULL;
    k = k + 1ULL;
  }
  pool[dst] = k;
  return dst + 1ULL + k;
}

void crp_merge_pass(u64 *pool, u64 *tmon, u64 *ix, u64 *ix2, u64 n, u64 w) {
  u64 lo = 0ULL;
  while (lo < n) {
    u64 mid = crp_min(lo + w, n);
    u64 hi = crp_min(lo + w + w, n);
    u64 p = lo;
    u64 q = mid;
    u64 o = lo;
    while (o < hi) {
      if (q >= hi) {
        ix2[o] = ix[p];
        p = p + 1ULL;
        o = o + 1ULL;
        continue;
      }
      if (p >= mid) {
        ix2[o] = ix[q];
        q = q + 1ULL;
        o = o + 1ULL;
        continue;
      }
      u64 ip = ix[p];
      u64 iq = ix[q];
      if (crp_mon_cmp(pool, tmon[ip], tmon[iq]) <= 0) {
        ix2[o] = ip;
        p = p + 1ULL;
        o = o + 1ULL;
        continue;
      }
      ix2[o] = iq;
      q = q + 1ULL;
      o = o + 1ULL;
    }
    lo = hi;
  }
}

void crp_sort_ix(u64 *pool, u64 *tmon, u64 *ix, u64 *ix2, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    ix[i] = i;
    i = i + 1ULL;
  }
  u64 w = 1ULL;
  while (w < n) {
    crp_merge_pass(pool, tmon, ix, ix2, n, w);
    u64 j = 0ULL;
    while (j < n) {
      ix[j] = ix2[j];
      j = j + 1ULL;
    }
    w = w + w;
  }
}
"

/-! ## Contracts for `crpMon` Functions -/

/-- `crp_min(a, b)` returns the unsigned minimum of `a` and `b` without touching memory. -/
def minSpec : Spec [i64, i64] [i64] :=
  fun ⟨a, b, ⟨⟩⟩ mem Q _ =>
    Q (if a.toNat < b.toNat then a else b, ()) mem

/-- `crp_mon_cmp(pool, a, b)` leaves memory unchanged and returns `0` only if the two monomial
factor slices are identical. -/
def monCmpSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨pool, a, b, ⟨⟩⟩ mem Q _ =>
    ∃ (ps : List (BitVec 64)) (top : Nat) (R : Mem 64 → Prop),
      (array64 pool ps ⋆ R) mem ∧
      ps.length < 2 ^ 59 ∧
      MonValid ps top a.toNat ∧
      MonValid ps top b.toNat ∧
      ∀ r : BitVec 64,
        (r = 0#64 → monSlice ps a.toNat = monSlice ps b.toNat) →
        Q (r, ()) mem

/-- `crp_mon_mul(pool, a, b, dst, cap)` appends the product of monomials `a` and `b` at `pool[dst]`
without modifying `pool[0..dst)`. If `r ≠ 0`, `dst` is valid in `pool'[0..r)` and denotes the
product of `a` and `b` in every `CommSemiring`. -/
def monMulSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨pool, a, b, dst, cap, ⟨⟩⟩ mem Q _ =>
    ∃ (ps : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 pool ps ⋆ R) mem ∧
      ps.length < 2 ^ 59 ∧
      dst.toNat ≤ cap.toNat ∧
      cap.toNat ≤ ps.length ∧
      MonValid ps dst.toNat a.toNat ∧
      MonValid ps dst.toNat b.toNat ∧
      ∀ (r : BitVec 64) (ps' : List (BitVec 64)) (mem' : Mem 64),
        ps'.length = ps.length →
        (array64 pool ps' ⋆ R) mem' →
        ps'.take dst.toNat = ps.take dst.toNat →
        (r ≠ 0#64 →
          dst.toNat < r.toNat ∧
          r.toNat ≤ cap.toNat ∧
          MonValid ps' r.toNat dst.toNat ∧
          ∀ {α : Type} [CommSemiring α] (ctx : Context α),
            monWordsDen ctx (monSlice ps' dst.toNat) =
              monWordsDen ctx (monSlice ps a.toNat) * monWordsDen ctx (monSlice ps b.toNat)) →
        Q (r, ()) mem'

/-- `crp_merge_pass(pool, tmon, ix, ix2, n, w)` merges width-`w` runs of `ix[0..n)` into
`ix2[0..n)`, preserving `List.Perm`. -/
def mergePassSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun ⟨pool, tmon, ix, ix2, n, w, ⟨⟩⟩ mem Q _ =>
    ∃ (ps tms ixs ix2s : List (BitVec 64)) (top : Nat) (R : Mem 64 → Prop),
      (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆ array64 ix2 ix2s ⋆ R) mem ∧
      ps.length < 2 ^ 59 ∧ tms.length < 2 ^ 59 ∧ ixs.length < 2 ^ 59 ∧ ix2s.length < 2 ^ 59 ∧
      n.toNat ≤ tms.length ∧ n.toNat ≤ ixs.length ∧ n.toNat ≤ ix2s.length ∧
      0 < w.toNat ∧ w.toNat < 2 ^ 60 ∧
      (∀ k < n.toNat, (ixs.getD k 0#64).toNat < n.toNat) ∧
      (∀ k < n.toNat, MonValid ps top (tms.getD k 0#64).toNat) ∧
      ∀ (ix2s' : List (BitVec 64)) (mem' : Mem 64),
        ix2s'.length = ix2s.length →
        (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆ array64 ix2 ix2s' ⋆ R) mem' →
        (ix2s'.take n.toNat).Perm (ixs.take n.toNat) →
        Q () mem'

/-- `crp_sort_ix(pool, tmon, ix, ix2, n)` writes a permutation of `[0, 1, ..., n-1]` into
`ix[0..n)`. -/
def sortIxSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun ⟨pool, tmon, ix, ix2, n, ⟨⟩⟩ mem Q _ =>
    ∃ (ps tms ixs ix2s : List (BitVec 64)) (top : Nat) (R : Mem 64 → Prop),
      (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆ array64 ix2 ix2s ⋆ R) mem ∧
      ps.length < 2 ^ 59 ∧ tms.length < 2 ^ 59 ∧ ixs.length < 2 ^ 59 ∧ ix2s.length < 2 ^ 59 ∧
      n.toNat ≤ tms.length ∧ n.toNat ≤ ixs.length ∧ n.toNat ≤ ix2s.length ∧
      (∀ k < n.toNat, MonValid ps top (tms.getD k 0#64).toNat) ∧
      ∀ (ixs' ix2s' : List (BitVec 64)) (mem' : Mem 64),
        ixs'.length = ixs.length → ix2s'.length = ix2s.length →
        (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs' ⋆ array64 ix2 ix2s' ⋆ R) mem' →
        (ixs'.take n.toNat).Perm ((List.range n.toNat).map (BitVec.ofNat 64)) →
        Q () mem'

/-- Shared stack-prefix preservation predicate for Profile A and Profile B header slots. -/
abbrev CrpStkPres (hdr hdr' : List (BitVec 64)) (n : Nat) : Prop :=
  ∀ s < n,
    hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
    hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
    hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64

/-- Shared contract for `crp_{bv64,int}_copy_terms(tmon, tcoef, tmp_mon, tmp_coef, base, k)`. -/
abbrev crpCopyTermsSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun ⟨tmon, tcoef, tmpMon, tmpCoef, base, k, ⟨⟩⟩ mem Q _ =>
    ∃ (tms tcs tmps tmpcs : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 tmon tms ⋆ array64 tcoef tcs ⋆ array64 tmpMon tmps ⋆ array64 tmpCoef tmpcs ⋆ R)
        mem ∧
      tms.length < 2 ^ 59 ∧ tcs.length < 2 ^ 59 ∧ tmps.length < 2 ^ 59 ∧ tmpcs.length < 2 ^ 59 ∧
      base.toNat + k.toNat ≤ tms.length ∧ base.toNat + k.toNat ≤ tcs.length ∧
      k.toNat ≤ tmps.length ∧ k.toNat ≤ tmpcs.length ∧
      ∀ (tms' tcs' : List (BitVec 64)) (mem' : Mem 64),
        tms'.length = tms.length → tcs'.length = tcs.length →
        (array64 tmon tms' ⋆ array64 tcoef tcs' ⋆ array64 tmpMon tmps ⋆ array64 tmpCoef tmpcs ⋆ R)
          mem' →
        tms'.take base.toNat = tms.take base.toNat →
        tcs'.take base.toNat = tcs.take base.toNat →
        (tms'.drop base.toNat).take k.toNat = tmps.take k.toNat →
        (tcs'.drop base.toNat).take k.toNat = tmpcs.take k.toNat →
        Q () mem'

/-- Shared word-buffer contract for `crp_{bv64,int}_check_words`. -/
abbrev crpCheckWordsSpec (Valid : List (BitVec 64) → Prop) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, pwords, cert, cwords, work, wwords, ⟨⟩⟩ mem Q _ =>
    ∃ (ps cs ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws ⋆ R) mem ∧
      ps.length = pwords.toNat ∧ cs.length = cwords.toNat ∧ ws.length = wwords.toNat ∧
      ps.length < 2 ^ 58 ∧ cs.length < 2 ^ 58 ∧ ws.length < 2 ^ 58 ∧
      ∀ (r : BitVec 64) (ws' : List (BitVec 64)) (mem' : Mem 64),
        ws'.length = ws.length →
        (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) mem' →
        (r = 1#64 → Valid ps) →
        Q (r, ()) mem'

/-- Shared byte-buffer `canon3BufAbi` contract for `crp_{bv64,int}_check`. -/
abbrev crpCheckSpec (Valid : List (BitVec 64) → Prop) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb ⋆ R) mem ∧
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (wb' : List UInt8) (mem' : Mem 64),
        wb'.length = wb.length →
        (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb' ⋆ R) mem' →
        (r = 1#64 → ∃ ps : List (BitVec 64), bytes64 ps = pb ∧ Valid ps) →
        Q (r, ()) mem'

end

end LeanQbe.T.Examples.GrindCheckers.CommRing
