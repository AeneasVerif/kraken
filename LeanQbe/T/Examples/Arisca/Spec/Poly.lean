/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Specification Module for `Poly` (`Arisca.Spec.Poly`)

Shared monomial word-count, permutation, exclusion-sum, symbol-bound, and `addQSyms` definitions,
all `16` `Poly` function contracts, and the canonical `specs` table
(`specs_nodup`, `specs_noExit`, `specs_xfree`, `has_*`).
Zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-! ## 1. Shared Polynomial Pure Definitions -/

/-- Sum of stored monomial slice word lengths `(pool[tm[i]] + 1)` for `i < n`. -/
@[expose] def monoTotalWords (pool tm : List (BitVec 32)) (n : Nat) : Nat :=
  (List.range n).foldl
    (fun acc i => acc + ((pool.getD (tm.getD i 0#32).toNat 0#32).toNat + 1)) 0

/-- `xs[0..n)` is a permutation of `0..n`. -/
@[expose] def PermN (xs : List (BitVec 32)) (n : Nat) : Prop :=
  ((List.range n).map (fun i => (xs.getD i 0#32).toNat)).Perm (List.range n)

/-- `bx[0..nb)` is strictly increasing with all entries `< n`. -/
@[expose] def strictIncBelow (bx : List (BitVec 32)) (nb n : Nat) : Prop :=
  (∀ p < nb, (bx.getD p 0#32).toNat < n) ∧
  (∀ p, p + 1 < nb → (bx.getD p 0#32).toNat < (bx.getD (p + 1) 0#32).toNat)

/-- Sum of `termEval` over `i ∈ [lo, lo + len)` excluding indices appearing in `bx[0..nb)`. -/
@[expose] def nonBxRangeSum (nOut : Nat) (σ : Nat → Bool) (pool tm : List (BitVec 32))
    (tl th : List (BitVec 64)) (bx : List (BitVec 32)) (nb lo len : Nat) : BitVec nOut :=
  (List.range len).foldl (fun acc d =>
    let i := lo + d
    if (bx.take nb).any (fun x => x.toNat == i) then acc
    else acc + termEval nOut σ pool tm tl th i) 0#nOut

/-- Sum of non-`bx` terms in `[0, n)`. -/
@[expose] def nonBxTermSum (nOut : Nat) (σ : Nat → Bool) (pool tm : List (BitVec 32))
    (tl th : List (BitVec 64)) (bx : List (BitVec 32)) (nb n : Nat) : BitVec nOut :=
  nonBxRangeSum nOut σ pool tm tl th bx nb 0 n

/-- Every symbol appearing in monomial slices `0 .. n - 1` has wire index `x / 2 < bd`. -/
@[expose] def SymsBound (pool mOff : List (BitVec 32)) (n bd : Nat) : Prop :=
  ∀ i < n, ∀ x ∈ symListAt pool (mOff.getD i 0#32).toNat, x / 2 < bd

/-- Expected symbol list for `ar_add_q(cx, len, s0, s1, l, h)`. -/
@[expose] def addQSyms (len s0 s1 : Nat) : List Nat :=
  if len = 0 then [] else if len = 1 then [s0] else [s0, s1]

/-! ## 2. Function Specifications -/

/-- Shared-array precondition mode for `ar_mcmp(a, b)` (used by `Poly` callers). -/
@[expose] def arMcmpSharedPre (aPtr bPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  ∃ (base : BitVec 64) (xs : List (BitVec 32)) (offA offB : Nat) (R : Mem 64 → Prop),
    aPtr = base + BitVec.ofNat 64 (4 * offA) ∧
    bPtr = base + BitVec.ofNat 64 (4 * offB) ∧
    MonoSliceOk xs offA xs.length ∧
    MonoSliceOk xs offB xs.length ∧
    (xs.getD offA 0#32).toNat + 1 < 2 ^ 32 ∧
    (array (t := i32) base xs ⋆ R) m ∧
    (∀ ret : BitVec 32,
      (ret = 0#32 → symListAt xs offA = symListAt xs offB) →
      Q (ret, ⟨⟩) m)

/-- Disjoint-slice precondition mode for `ar_mcmp(a, b)` (used by `ar_dcanon`). -/
@[expose] def arMcmpSlicePre (aPtr bPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  ∃ (ma mb : List (BitVec 32)) (R : Mem 64 → Prop),
    MonoSliceOk ma 0 ma.length ∧
    MonoSliceOk mb 0 mb.length ∧
    (ma.getD 0 0#32).toNat + 1 < 2 ^ 32 ∧
    (array (t := i32) aPtr ma ⋆ array (t := i32) bPtr mb ⋆ R) m ∧
    (∀ r : BitVec 32, (r = 0#32 → symListAt ma 0 = symListAt mb 0) → Q (r, ⟨⟩) m)

/-- Combined WP spec for `ar_mcmp(a, b)` covering shared-array (`Poly`) and disjoint-slice
(`ar_dcanon`) callers. -/
@[expose] def arMcmpCombSpec : Spec [i64, i64] [i32] :=
  fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ =>
    arMcmpSharedPre aPtr bPtr m Q ∨ arMcmpSlicePre aPtr bPtr m Q

/-- WP specification for `ar_mhas_from(m, lo, s)`. -/
@[expose] def arMhasFromSpec : Spec [i64, i32, i32] [.bool] :=
  fun ⟨mPtr, lo, s, ⟨⟩⟩ m Q _ =>
    ∃ (base : BitVec 64) (xs : List (BitVec 32)) (off : Nat) (R : Mem 64 → Prop),
      mPtr = base + BitVec.ofNat 64 (4 * off) ∧
      MonoSliceOk xs off xs.length ∧
      (xs.getD off 0#32).toNat + 1 < 2 ^ 32 ∧
      1 ≤ lo.toNat ∧ lo.toNat ≤ (xs.getD off 0#32).toNat + 1 ∧
      (array (t := i32) base xs ⋆ R) m ∧
      (∀ ok : Bool,
        (ok = true → ∃ idx, lo.toNat ≤ idx ∧ idx ≤ (xs.getD off 0#32).toNat ∧
          xs.getD (off + idx) 0#32 = s) →
        (MonoSorted xs off → ok = false → ∀ idx, lo.toNat ≤ idx →
          idx ≤ (xs.getD off 0#32).toNat → xs.getD (off + idx) 0#32 ≠ s) →
        Q (ok, ⟨⟩) m)

/-- WP specification for `ar_sigbit(sym)` (total `u64` Bloom hash bit). -/
@[expose] def arSigbitSpec : Spec [i32] [i64] :=
  fun ⟨sym, ⟨⟩⟩ m Q _ => ∀ ret : BitVec 64, ret = sigBit sym → Q (ret, ⟨⟩) m

/-- WP specification for `ar_msig(m)` (64-bit Bloom signature of monomial slice). -/
@[expose] def arMsigSpec : Spec [i64] [i64] :=
  fun ⟨mPtr, ⟨⟩⟩ m Q _ =>
    ∃ (base : BitVec 64) (xs : List (BitVec 32)) (off : Nat) (R : Mem 64 → Prop),
      mPtr = base + BitVec.ofNat 64 (4 * off) ∧
      MonoSliceOk xs off xs.length ∧
      (xs.getD off 0#32).toNat + 1 < 2 ^ 32 ∧
      (array (t := i32) base xs ⋆ R) m ∧
      (∀ sig : BitVec 64,
        (∀ x ∈ symListAt xs off, (sig &&& sigBit (BitVec.ofNat 32 x)) ≠ 0#64) →
        Q (sig, ⟨⟩) m)

/-- WP specification for `ar_mvanish(cx, m)` checking HA vanishing pairs. -/
@[expose] def arMvanishSpec : Spec [i64, i64] [.bool] :=
  fun ⟨cx, mPtr, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (partnerArr : List (BitVec 32))
      (mBase : BitVec 64) (mArr : List (BitVec 32)) (mOff : Nat)
      (σ : Nat → Bool) (R : Mem 64 → Prop),
      mPtr = mBase + BitVec.ofNat 64 (4 * mOff) ∧
      MonoSliceOk mArr mOff mArr.length ∧
      (mArr.getD mOff 0#32).toNat + 1 < 2 ^ 32 ∧
      2 * s.n_nets.toNat ≤ 2 ^ 32 ∧
      PartnerRep σ s.n_nets.toNat partnerArr ∧
      (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
        array (t := i32) mBase mArr ⋆ R) m ∧
      (∀ ok : Bool,
        (ok = true → monoValL σ (symListAt mArr mOff) = false) →
        Q (ok, ⟨⟩) m)

/-- WP specification for `ar_munion(out, a, s, b)`. -/
@[expose] def arMunionSpec : Spec [i64, i64, i32, i64] [i64] :=
  fun ⟨outPtr, aPtr, sym, bPtr, ⟨⟩⟩ m Q _ =>
    ∃ (out0 : List (BitVec 32)) (aBase : BitVec 64) (aArr : List (BitVec 32)) (aOff : Nat)
      (bBase : BitVec 64) (bArr : List (BitVec 32)) (bOff : Nat) (R : Mem 64 → Prop),
      let la := (aArr.getD aOff 0#32).toNat
      let lb := (bArr.getD bOff 0#32).toNat
      aPtr = aBase + BitVec.ofNat 64 (4 * aOff) ∧
      bPtr = bBase + BitVec.ofNat 64 (4 * bOff) ∧
      MonoSliceOk aArr aOff aArr.length ∧
      MonoSliceOk bArr bOff bArr.length ∧
      la + 1 < 2 ^ 32 ∧ lb + 1 < 2 ^ 32 ∧
      (∃ idx, 1 ≤ idx ∧ idx ≤ la ∧ aArr.getD (aOff + idx) 0#32 = sym) ∧
      la + lb ≤ out0.length ∧ la + lb < 2 ^ 32 ∧
      (array (t := i32) outPtr out0 ⋆ array (t := i32) aBase aArr ⋆
        array (t := i32) bBase bArr ⋆ R) m ∧
      (∀ (sig : BitVec 64) (out' : List (BitVec 32)) (m' : Mem 64),
        out'.length = out0.length →
        (out'.getD 0 0#32).toNat + 1 ≤ la + lb →
        (∀ z, z ∈ symListAt out' 0 ↔
          (z ∈ symListAt aArr aOff ∧ z ≠ sym.toNat) ∨ z ∈ symListAt bArr bOff) →
        (MonoSorted aArr aOff → MonoSorted bArr bOff → MonoSorted out' 0) →
        (∀ x ∈ symListAt out' 0, (sig &&& sigBit (BitVec.ofNat 32 x)) ≠ 0#64) →
        (∀ idx, la + lb ≤ idx → out'.getD idx 0#32 = out0.getD idx 0#32) →
        (array (t := i32) outPtr out' ⋆ array (t := i32) aBase aArr ⋆
          array (t := i32) bBase bArr ⋆ R) m' →
        Q (sig, ⟨⟩) m')

/-- WP specification for `ar_compact(cx)` ping-ponging live `T` monomials. -/
@[expose] def arCompactSpec : Spec [i64] [] :=
  fun ⟨cx, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (tm0 tm1 : List (BitVec 32))
      (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (pool0 pool1 : List (BitVec 32))
      (σ : Nat → Bool) (R : Mem 64 → Prop),
      let srcPool := if s.pc.toNat = 0 then pool0 else pool1
      let srcTm := if s.tc.toNat = 0 then tm0 else tm1
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      s.tn.toNat ≤ s.tcap.toNat ∧
      s.tcap.toNat ≤ tm0.length ∧ s.tcap.toNat ≤ tm1.length ∧
      s.ptop.toNat ≤ s.pcap.toNat ∧
      s.pcap.toNat < 2 ^ 32 ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      (∀ i < s.tn.toNat, MonoSliceOk srcPool (srcTm.getD i 0#32).toNat srcPool.length) ∧
      monoTotalWords srcPool srcTm s.tn.toNat ≤ s.pcap.toNat ∧
      (arCtxMem cx s ⋆ tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆ R) m ∧
      (∀ (s' : ArCtxState) (tm0' tm1' pool0' pool1' : List (BitVec 32)) (m' : Mem 64),
        let dstPool := if s.pc.toNat = 0 then pool1' else pool0'
        let dstTm := if s.tc.toNat = 0 then tm0' else tm1'
        let dstTl := if s.tc.toNat = 0 then tl0 else tl1
        let dstTh := if s.tc.toNat = 0 then th0 else th1
        s'.pc.toNat = 1 - s.pc.toNat →
        s' = { s with pc := s'.pc, ptop := s'.ptop } →
        s'.ptop.toNat = monoTotalWords srcPool srcTm s.tn.toNat →
        s'.ptop.toNat ≤ s.pcap.toNat →
        tm0'.length = tm0.length → tm1'.length = tm1.length →
        pool0'.length = pool0.length → pool1'.length = pool1.length →
        (if s.pc.toNat = 0 then pool0' = pool0 else pool1' = pool1) →
        (if s.tc.toNat = 0 then tm1' = tm1 else tm0' = tm0) →
        (∀ i < s.tn.toNat,
          symListAt dstPool (dstTm.getD i 0#32).toNat =
            symListAt srcPool (srcTm.getD i 0#32).toNat ∧
          MonoSliceOk dstPool (dstTm.getD i 0#32).toNat s'.ptop.toNat) →
        monoTotalWords dstPool dstTm s.tn.toNat = s'.ptop.toNat →
        polyEval s.modW σ dstPool dstTm dstTl dstTh s.tn.toNat =
          polyEval s.modW σ srcPool srcTm dstTl dstTh s.tn.toNat →
        (arCtxMem cx s' ⋆ tMem s' tm0' tm1' ts0 tl0 th0 ts1 tl1 th1 pool0' pool1' ⋆ R) m' →
        Q () m')

/-- WP specification for `ar_sort_combine(cx)`. -/
@[expose] def arSortCombineSpec : Spec [i64] [i32] :=
  fun ⟨cx, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (tm0 tm1 : List (BitVec 32))
      (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (pool0 pool1 : List (BitVec 32))
      (qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
      (R : Mem 64 → Prop),
      let srcPool := if s.pc.toNat = 0 then pool0 else pool1
      s.pc.toNat < 2 ∧
      s.qn.toNat ≤ s.qcap.toNat ∧ s.qcap.toNat + 16 < 2 ^ 32 ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      s.qcap.toNat ≤ qm.length ∧ s.qcap.toNat ≤ qs.length ∧
      s.qcap.toNat ≤ ql.length ∧ s.qcap.toNat ≤ qh.length ∧
      s.qcap.toNat ≤ ix.length ∧ s.qcap.toNat ≤ ix2.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      (∀ i < s.qn.toNat,
        MonoSliceOk srcPool (qm.getD i 0#32).toNat srcPool.length ∧
        (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (arCtxMem cx s ⋆ tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m ∧
      (∀ (k : BitVec 32) (s' : ArCtxState) (ql' qh' : List (BitVec 64))
          (ix' ix2' : List (BitVec 32)) (m' : Mem 64),
        k.toNat ≤ s.qn.toNat →
        ql'.length = ql.length → qh'.length = qh.length →
        s.qcap.toNat ≤ ix'.length → s.qcap.toNat ≤ ix2'.length →
        ((s'.ix = s.ix ∧ s'.ix2 = s.ix2 ∧
          ix'.length = ix.length ∧ ix2'.length = ix2.length) ∨
         (s'.ix = s.ix2 ∧ s'.ix2 = s.ix ∧
          ix'.length = ix2.length ∧ ix2'.length = ix.length)) →
        s' = { s with ix := s'.ix, ix2 := s'.ix2 } →
        (∀ p < k.toNat, (ix'.getD p 0#32).toNat < s.qn.toNat) →
        ((List.range k.toNat).map (fun p => (ix'.getD p 0#32).toNat)).Nodup →
        (∀ σ : Nat → Bool,
          polyEvalIdxOf s.modW σ srcPool qm ql' qh' ix' 0 k.toNat =
            polyEval s.modW σ srcPool qm ql qh s.qn.toNat) →
        (arCtxMem cx s' ⋆ tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
          qMem s' qm qs ql' qh' ix' ix2' bx vqOff vq vqSkip ⋆ R) m' →
        Q (k, ⟨⟩) m')

/-- WP specification for `ar_gallop(tm, pool, lo, n, q)`. -/
@[expose] def arGallopSpec : Spec [i64, i64, i32, i32, i64] [i32] :=
  fun ⟨tmPtr, poolPtr, lo, n, qPtr, ⟨⟩⟩ m Q _ =>
    ∃ (tmArr poolArr : List (BitVec 32)) (qOff : Nat) (R : Mem 64 → Prop),
      lo.toNat ≤ n.toNat ∧ n.toNat ≤ tmArr.length ∧
      qPtr = poolPtr + BitVec.ofNat 64 (4 * qOff) ∧
      MonoSliceOk poolArr qOff poolArr.length ∧
      (poolArr.getD qOff 0#32).toNat + 1 < 2 ^ 32 ∧
      (∀ i < n.toNat,
        MonoSliceOk poolArr (tmArr.getD i 0#32).toNat poolArr.length ∧
        (poolArr.getD (tmArr.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (array (t := i32) tmPtr tmArr ⋆ array (t := i32) poolPtr poolArr ⋆ R) m ∧
      (∀ ret : BitVec 32, lo.toNat ≤ ret.toNat → ret.toNat ≤ n.toNat → Q (ret, ⟨⟩) m)

/-- WP specification for `ar_merge_products(cx, nb)`. -/
@[expose] def arMergeProductsSpec : Spec [i64, i32] [] :=
  fun ⟨cx, nb, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (tm0 tm1 : List (BitVec 32))
      (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (pool0 pool1 : List (BitVec 32))
      (qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
      (R : Mem 64 → Prop),
      let srcPool := if s.pc.toNat = 0 then pool0 else pool1
      let srcTm := if s.tc.toNat = 0 then tm0 else tm1
      let srcTs := if s.tc.toNat = 0 then ts0 else ts1
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      s.tn.toNat ≤ s.tcap.toNat ∧ s.qn.toNat ≤ s.qcap.toNat ∧
      s.ptop.toNat ≤ s.pcap.toNat ∧
      s.tcap.toNat < 2 ^ 30 ∧ s.qcap.toNat + 16 < 2 ^ 32 ∧
      (s.tn.toNat - nb.toNat) + s.qn.toNat ≤ s.tcap.toNat ∧
      nb.toNat ≤ s.tn.toNat ∧ nb.toNat ≤ bx.length ∧
      strictIncBelow bx nb.toNat s.tn.toNat ∧
      s.tcap.toNat ≤ tm0.length ∧ s.tcap.toNat ≤ tm1.length ∧
      s.tcap.toNat ≤ ts0.length ∧ s.tcap.toNat ≤ tl0.length ∧ s.tcap.toNat ≤ th0.length ∧
      s.tcap.toNat ≤ ts1.length ∧ s.tcap.toNat ≤ tl1.length ∧ s.tcap.toNat ≤ th1.length ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      s.qcap.toNat ≤ qm.length ∧ s.qcap.toNat ≤ qs.length ∧
      s.qcap.toNat ≤ ql.length ∧ s.qcap.toNat ≤ qh.length ∧
      s.qcap.toNat ≤ ix.length ∧ s.qcap.toNat ≤ ix2.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      (∀ i < s.tn.toNat,
        MonoSliceOk srcPool (srcTm.getD i 0#32).toNat s.ptop.toNat ∧
        (srcPool.getD (srcTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (∀ i < s.qn.toNat,
        MonoSliceOk srcPool (qm.getD i 0#32).toNat s.ptop.toNat ∧
        (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (∀ i < s.tn.toNat, MonoSorted srcPool (srcTm.getD i 0#32).toNat) ∧
      (∀ i < s.qn.toNat, MonoSorted srcPool (qm.getD i 0#32).toNat) ∧
      SigOk srcPool srcTm srcTs s.tn.toNat ∧
      SigOk srcPool qm qs s.qn.toNat ∧
      (arCtxMem cx s ⋆ tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m ∧
      (∀ (s' : ArCtxState) (tm0' tm1' : List (BitVec 32))
          (ts0' tl0' th0' ts1' tl1' th1' ql' qh' : List (BitVec 64))
          (ix' ix2' : List (BitVec 32)) (m' : Mem 64),
        let srcTl := if s.tc.toNat = 0 then tl0 else tl1
        let srcTh := if s.tc.toNat = 0 then th0 else th1
        let dstTm := if s.tc.toNat = 0 then tm1' else tm0'
        let dstTs := if s.tc.toNat = 0 then ts1' else ts0'
        let dstTl := if s.tc.toNat = 0 then tl1' else tl0'
        let dstTh := if s.tc.toNat = 0 then th1' else th0'
        s'.tc.toNat = 1 - s.tc.toNat →
        s'.tn.toNat ≤ (s.tn.toNat - nb.toNat) + s.qn.toNat →
        s'.tn.toNat ≤ s.tcap.toNat →
        s' = { s with tc := s'.tc, tn := s'.tn, ix := s'.ix, ix2 := s'.ix2 } →
        tm0'.length = tm0.length → tm1'.length = tm1.length →
        ts0'.length = ts0.length → tl0'.length = tl0.length → th0'.length = th0.length →
        ts1'.length = ts1.length → tl1'.length = tl1.length → th1'.length = th1.length →
        ql'.length = ql.length → qh'.length = qh.length →
        ((s'.ix = s.ix ∧ s'.ix2 = s.ix2 ∧
          ix'.length = ix.length ∧ ix2'.length = ix2.length) ∨
         (s'.ix = s.ix2 ∧ s'.ix2 = s.ix ∧
          ix'.length = ix2.length ∧ ix2'.length = ix.length)) →
        s.qcap.toNat ≤ ix'.length → s.qcap.toNat ≤ ix2'.length →
        (if s.tc.toNat = 0 then tm0' = tm0 ∧ ts0' = ts0 ∧ tl0' = tl0 ∧ th0' = th0
          else tm1' = tm1 ∧ ts1' = ts1 ∧ tl1' = tl1 ∧ th1' = th1) →
        (∀ i < s'.tn.toNat,
          MonoSliceOk srcPool (dstTm.getD i 0#32).toNat s.ptop.toNat ∧
          (srcPool.getD (dstTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) →
        (∀ i < s'.tn.toNat, MonoSorted srcPool (dstTm.getD i 0#32).toNat) →
        SigOk srcPool dstTm dstTs s'.tn.toNat →
        monoTotalWords srcPool dstTm s'.tn.toNat ≤
          monoTotalWords srcPool srcTm s.tn.toNat + monoTotalWords srcPool qm s.qn.toNat →
        (∀ bd : Nat, SymsBound srcPool srcTm s.tn.toNat bd →
          SymsBound srcPool qm s.qn.toNat bd → SymsBound srcPool dstTm s'.tn.toNat bd) →
        (∀ σ : Nat → Bool,
          polyEval s.modW σ srcPool dstTm dstTl dstTh s'.tn.toNat =
            nonBxTermSum s.modW σ srcPool srcTm srcTl srcTh bx nb.toNat s.tn.toNat +
              polyEval s.modW σ srcPool qm ql qh s.qn.toNat) →
        (arCtxMem cx s' ⋆ tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0 pool1 ⋆
          qMem s' qm qs ql' qh' ix' ix2' bx vqOff vq vqSkip ⋆ R) m' →
        Q () m')

/-- WP specification for `ar_apply(cx, sym)`. -/
@[expose] def arApplySpec : Spec [i64, i32] [.bool] :=
  fun ⟨cx, sym, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (tm0 tm1 : List (BitVec 32))
      (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (pool0 pool1 : List (BitVec 32))
      (qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
      (partnerArr curRm : List (BitVec 32)) (curRl curRh : List (BitVec 64))
      (curRp : List (BitVec 32)) (Valid : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      let srcPool := if s.pc.toNat = 0 then pool0 else pool1
      let srcTm := if s.tc.toNat = 0 then tm0 else tm1
      let srcTs := if s.tc.toNat = 0 then ts0 else ts1
      let srcTl := if s.tc.toNat = 0 then tl0 else tl1
      let srcTh := if s.tc.toNat = 0 then th0 else th1
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      s.tn.toNat ≤ s.tcap.toNat ∧ s.tcap.toNat < 2 ^ 30 ∧
      16 ≤ s.qcap.toNat ∧ s.qcap.toNat + 16 < 2 ^ 32 ∧
      s.ptop.toNat ≤ s.pcap.toNat ∧ s.pcap.toNat < 2 ^ 32 ∧
      s.n_nets.toNat ≤ 0x3FFFFFFF ∧ 2 * s.n_nets.toNat < 2 ^ 32 ∧
      s.tcap.toNat ≤ tm0.length ∧ s.tcap.toNat ≤ tm1.length ∧
      s.tcap.toNat ≤ ts0.length ∧ s.tcap.toNat ≤ tl0.length ∧ s.tcap.toNat ≤ th0.length ∧
      s.tcap.toNat ≤ ts1.length ∧ s.tcap.toNat ≤ tl1.length ∧ s.tcap.toNat ≤ th1.length ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      s.qcap.toNat ≤ qm.length ∧ s.qcap.toNat ≤ qs.length ∧
      s.qcap.toNat ≤ ql.length ∧ s.qcap.toNat ≤ qh.length ∧
      s.qcap.toNat ≤ ix.length ∧ s.qcap.toNat ≤ ix2.length ∧
      s.tcap.toNat ≤ bx.length ∧ s.qcap.toNat ≤ bx.length ∧ s.qcap.toNat + 1 ≤ vqOff.length ∧
      s.pcap.toNat ≤ vq.length ∧ s.qcap.toNat ≤ vqSkip.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      (∃ σ₀, Valid σ₀) ∧
      (∀ σ, Valid σ → PartnerRep σ s.n_nets.toNat partnerArr) ∧
      (∀ σ, Valid σ → CurRRep s.modW σ s.cur_nr.toNat sym.toNat curRm curRl curRh curRp) ∧
      (∀ r < s.cur_nr.toNat, MonoSorted curRp (curRm.getD r 0#32).toNat) ∧
      (∀ r < s.cur_nr.toNat, (curRp.getD (curRm.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      monoTotalWords curRp curRm s.cur_nr.toNat ≤ 4000000000 ∧
      (∀ i < s.tn.toNat,
        MonoSliceOk srcPool (srcTm.getD i 0#32).toNat s.ptop.toNat ∧
        (srcPool.getD (srcTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (∀ i < s.tn.toNat, MonoSorted srcPool (srcTm.getD i 0#32).toNat) ∧
      SigOk srcPool srcTm srcTs s.tn.toNat ∧
      monoTotalWords srcPool srcTm s.tn.toNat ≤ s.ptop.toNat ∧
      (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
        array (t := i32) s.cur_rm curRm ⋆ array64 s.cur_rl curRl ⋆ array64 s.cur_rh curRh ⋆
        array (t := i32) s.cur_rp curRp ⋆
        tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState) (tm0' tm1' : List (BitVec 32))
          (ts0' tl0' th0' ts1' tl1' th1' : List (BitVec 64))
          (pool0' pool1' qm' : List (BitVec 32)) (qs' ql' qh' : List (BitVec 64))
          (ix' ix2' bx' vqOff' vq' : List (BitVec 32)) (vqSkip' : List (BitVec 8))
          (m' : Mem 64),
        let dstPool := if s'.pc.toNat = 0 then pool0' else pool1'
        let dstTm := if s'.tc.toNat = 0 then tm0' else tm1'
        let dstTs := if s'.tc.toNat = 0 then ts0' else ts1'
        let dstTl := if s'.tc.toNat = 0 then tl0' else tl1'
        let dstTh := if s'.tc.toNat = 0 then th0' else th1'
        s'.pc.toNat < 2 → s'.tc.toNat < 2 →
        s'.ptop.toNat ≤ s.pcap.toNat → s'.tn.toNat ≤ s.tcap.toNat →
        s' = { s with
          tc := s'.tc, tn := s'.tn, pc := s'.pc, ptop := s'.ptop,
          qn := s'.qn, ix := s'.ix, ix2 := s'.ix2 } →
        tm0'.length = tm0.length → tm1'.length = tm1.length →
        ts0'.length = ts0.length → tl0'.length = tl0.length → th0'.length = th0.length →
        ts1'.length = ts1.length → tl1'.length = tl1.length → th1'.length = th1.length →
        pool0'.length = pool0.length → pool1'.length = pool1.length →
        qm'.length = qm.length → qs'.length = qs.length →
        ql'.length = ql.length → qh'.length = qh.length →
        ((s'.ix = s.ix ∧ s'.ix2 = s.ix2 ∧
          ix'.length = ix.length ∧ ix2'.length = ix2.length) ∨
         (s'.ix = s.ix2 ∧ s'.ix2 = s.ix ∧
          ix'.length = ix2.length ∧ ix2'.length = ix.length)) →
        bx'.length = bx.length → vqOff'.length = vqOff.length →
        vq'.length = vq.length → vqSkip'.length = vqSkip.length →
        (ok = true →
          (∀ i < s'.tn.toNat,
            MonoSliceOk dstPool (dstTm.getD i 0#32).toNat s'.ptop.toNat ∧
            (dstPool.getD (dstTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
          (∀ i < s'.tn.toNat, MonoSorted dstPool (dstTm.getD i 0#32).toNat) ∧
          SigOk dstPool dstTm dstTs s'.tn.toNat ∧
          monoTotalWords dstPool dstTm s'.tn.toNat ≤ s'.ptop.toNat ∧
          (∀ bd : Nat, SymsBound srcPool srcTm s.tn.toNat bd →
            SymsBound curRp curRm s.cur_nr.toNat bd →
            SymsBound dstPool dstTm s'.tn.toNat bd) ∧
          (∀ σ, Valid σ →
            polyEval s.modW σ dstPool dstTm dstTl dstTh s'.tn.toNat =
              polyEval s.modW σ srcPool srcTm srcTl srcTh s.tn.toNat)) →
        (arCtxMem cx s' ⋆ array (t := i32) s'.partner partnerArr ⋆
          array (t := i32) s'.cur_rm curRm ⋆ array64 s'.cur_rl curRl ⋆
          array64 s'.cur_rh curRh ⋆ array (t := i32) s'.cur_rp curRp ⋆
          tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' ⋆
          qMem s' qm' qs' ql' qh' ix' ix2' bx' vqOff' vq' vqSkip' ⋆ R) m' →
        Q (ok, ⟨⟩) m')

/-- WP specification for `ar_add_q(cx, len, s0, s1, l, h)`. -/
@[expose] def arAddQSpec : Spec [i64, i32, i32, i32, i64, i64] [.bool] :=
  fun ⟨cx, len, s0, s1, l, h, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (tm0 tm1 : List (BitVec 32))
      (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (pool0 pool1 : List (BitVec 32))
      (qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (partnerArr : List (BitVec 32)) (Valid : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      let srcPool := if s.pc.toNat = 0 then pool0 else pool1
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      s.qn.toNat ≤ s.qcap.toNat ∧ s.qcap.toNat + 16 < 2 ^ 32 ∧
      s.ptop.toNat ≤ s.pcap.toNat ∧ s.pcap.toNat < 2 ^ 32 ∧
      s.n_nets.toNat ≤ 0x3FFFFFFF ∧ 2 * s.n_nets.toNat < 2 ^ 32 ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      s.qcap.toNat ≤ qm.length ∧ s.qcap.toNat ≤ qs.length ∧
      s.qcap.toNat ≤ ql.length ∧ s.qcap.toNat ≤ qh.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      (∃ σ₀, Valid σ₀) ∧
      (∀ σ, Valid σ → PartnerRep σ s.n_nets.toNat partnerArr) ∧
      (∀ i < s.qn.toNat,
        MonoSliceOk srcPool (qm.getD i 0#32).toNat s.ptop.toNat ∧
        (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (∀ i < s.qn.toNat, MonoSorted srcPool (qm.getD i 0#32).toNat) ∧
      SigOk srcPool qm qs s.qn.toNat ∧
      (len.toNat = 2 → s0.toNat < s1.toNat) ∧
      monoTotalWords srcPool qm s.qn.toNat ≤ s.ptop.toNat ∧
      (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
        tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆
        array64 s.qh qh ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState) (pool0' pool1' qm' : List (BitVec 32))
          (qs' ql' qh' : List (BitVec 64)) (m' : Mem 64),
        let dstPool := if s.pc.toNat = 0 then pool0' else pool1'
        s'.qn.toNat ≤ s.qcap.toNat → s'.ptop.toNat ≤ s.pcap.toNat →
        s' = { s with qn := s'.qn, ptop := s'.ptop } →
        pool0'.length = pool0.length → pool1'.length = pool1.length →
        qm'.length = qm.length → qs'.length = qs.length →
        ql'.length = ql.length → qh'.length = qh.length →
        (if s.pc.toNat = 0 then pool1' = pool1 else pool0' = pool0) →
        (∀ idx < s.ptop.toNat, dstPool.getD idx 0#32 = srcPool.getD idx 0#32) →
        (∀ i < s.qn.toNat, qm'.getD i 0#32 = qm.getD i 0#32 ∧
          ql'.getD i 0#64 = ql.getD i 0#64 ∧ qh'.getD i 0#64 = qh.getD i 0#64) →
        (ok = true →
          (∀ i < s'.qn.toNat,
            MonoSliceOk dstPool (qm'.getD i 0#32).toNat s'.ptop.toNat ∧
            (dstPool.getD (qm'.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
          (∀ i < s'.qn.toNat, MonoSorted dstPool (qm'.getD i 0#32).toNat) ∧
          SigOk dstPool qm' qs' s'.qn.toNat ∧
          monoTotalWords dstPool qm' s'.qn.toNat ≤ s'.ptop.toNat ∧
          (∀ σ, Valid σ →
            polyEval s.modW σ dstPool qm' ql' qh' s'.qn.toNat =
              polyEval s.modW σ srcPool qm ql qh s.qn.toNat +
                (if monoValL σ (addQSyms len.toNat s0.toNat s1.toNat)
                 then coeff128 s.modW l h else 0#(s.modW)))) →
        (arCtxMem cx s' ⋆ array (t := i32) s'.partner partnerArr ⋆
          tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0' pool1' ⋆
          array (t := i32) s'.qm qm' ⋆ array64 s'.qs qs' ⋆ array64 s'.ql ql' ⋆
          array64 s'.qh qh' ⋆ R) m' →
        Q (ok, ⟨⟩) m')

/-- WP specification for `ar_build_sp0(cx)` (universal over AIG assignments `ρ`). -/
@[expose] def arBuildSp0Spec : Spec [i64] [.bool] :=
  fun ⟨cx, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (g : Aig)
      (bindArr inNetArr outRefArr partnerArr olit ruleN : List (BitVec 32))
      (tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
      (pool0 pool1 qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
      (R : Mem 64 → Prop),
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      s.tcap.toNat < 2 ^ 30 ∧ 16 ≤ s.qcap.toNat ∧ s.qcap.toNat + 16 < 2 ^ 32 ∧
      s.pcap.toNat < 2 ^ 32 ∧ s.n_nets.toNat ≤ 0x3FFFFFFF ∧ 2 * s.n_nets.toNat < 2 ^ 32 ∧
      (s.spec = 0#32 ∨ s.spec = 1#32 ∨ s.spec = 2#32) ∧
      olit.length = g.outs.length ∧
      (∀ j < g.outs.length, (olit.getD j 0#32).toNat = g.outs.getD j 0) ∧
      s.n_nets.toNat ≤ ruleN.length ∧
      s.tcap.toNat ≤ tm0.length ∧ s.tcap.toNat ≤ tm1.length ∧
      s.tcap.toNat ≤ ts0.length ∧ s.tcap.toNat ≤ tl0.length ∧ s.tcap.toNat ≤ th0.length ∧
      s.tcap.toNat ≤ ts1.length ∧ s.tcap.toNat ≤ tl1.length ∧ s.tcap.toNat ≤ th1.length ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      s.qcap.toNat ≤ qm.length ∧ s.qcap.toNat ≤ qs.length ∧
      s.qcap.toNat ≤ ql.length ∧ s.qcap.toNat ≤ qh.length ∧
      s.qcap.toNat ≤ ix.length ∧ s.qcap.toNat ≤ ix2.length ∧ ix.length = ix2.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      BindRep s g bindArr inNetArr outRefArr ∧
      (∀ ρ : Nat → Bool, PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr) ∧
      (arCtxMem cx s ⋆ array (t := i32) s.bind bindArr ⋆ array (t := i32) s.in_net inNetArr ⋆
        array (t := i32) s.out_ref outRefArr ⋆ array (t := i32) s.partner partnerArr ⋆
        array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆
        tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState) (tm0' tm1' : List (BitVec 32))
          (ts0' tl0' th0' ts1' tl1' th1' : List (BitVec 64))
          (pool0' pool1' qm' : List (BitVec 32)) (qs' ql' qh' : List (BitVec 64))
          (ix' ix2' : List (BitVec 32)) (m' : Mem 64),
        let dstPool := if s'.pc.toNat = 0 then pool0' else pool1'
        let dstTm := if s'.tc.toNat = 0 then tm0' else tm1'
        let dstTs := if s'.tc.toNat = 0 then ts0' else ts1'
        let dstTl := if s'.tc.toNat = 0 then tl0' else tl1'
        let dstTh := if s'.tc.toNat = 0 then th0' else th1'
        s'.pc.toNat < 2 → s'.tc.toNat < 2 →
        s'.tn.toNat ≤ s.tcap.toNat → s'.ptop.toNat ≤ s.pcap.toNat → s'.qn.toNat ≤ s.qcap.toNat →
        s' = { s with
          tc := s'.tc, tn := s'.tn, ptop := s'.ptop, qn := s'.qn, ix := s'.ix, ix2 := s'.ix2 } →
        tm0'.length = tm0.length → tm1'.length = tm1.length →
        ts0'.length = ts0.length → tl0'.length = tl0.length → th0'.length = th0.length →
        ts1'.length = ts1.length → tl1'.length = tl1.length → th1'.length = th1.length →
        pool0'.length = pool0.length → pool1'.length = pool1.length →
        qm'.length = qm.length → qs'.length = qs.length →
        ql'.length = ql.length → qh'.length = qh.length →
        ((s'.ix = s.ix ∧ s'.ix2 = s.ix2 ∧
          ix'.length = ix.length ∧ ix2'.length = ix2.length) ∨
         (s'.ix = s.ix2 ∧ s'.ix2 = s.ix ∧
          ix'.length = ix2.length ∧ ix2'.length = ix.length)) →
        (ok = true →
          (∀ i < s'.tn.toNat,
            MonoSliceOk dstPool (dstTm.getD i 0#32).toNat s'.ptop.toNat ∧
            (dstPool.getD (dstTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
          (∀ i < s'.tn.toNat, MonoSorted dstPool (dstTm.getD i 0#32).toNat) ∧
          SigOk dstPool dstTm dstTs s'.tn.toNat ∧
          monoTotalWords dstPool dstTm s'.tn.toNat ≤ s'.ptop.toNat ∧
          (∀ ρ : Nat → Bool,
            polyEval s.modW (cSig g ρ bindArr) dstPool dstTm dstTl dstTh s'.tn.toNat =
              sp0TargetEval s.spec s.modW g ρ)) →
        (arCtxMem cx s' ⋆ array (t := i32) s'.bind bindArr ⋆ array (t := i32) s'.in_net inNetArr ⋆
          array (t := i32) s'.out_ref outRefArr ⋆ array (t := i32) s'.partner partnerArr ⋆
          array (t := i32) s'.olit olit ⋆ array (t := i32) s'.rule_n ruleN ⋆
          tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' ⋆
          qMem s' qm' qs' ql' qh' ix' ix2' bx vqOff vq vqSkip ⋆ R) m' →
        Q (ok, ⟨⟩) m')

/-- WP specification for `ar_load_rule(cx, v)`. -/
@[expose] def arLoadRuleSpec : Spec [i64, i32] [.bool] :=
  fun ⟨cx, v, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (ruleOff ruleN rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64))
      (rsPool tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
      (pool0 pool1 : List (BitVec 32)) (Valid : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      v.toNat < s.n_nets.toNat ∧ ruleN.getD v.toNat 0#32 ≠ cNone32 ∧
      s.tcap.toNat < 2 ^ 30 ∧ s.pcap.toNat < 2 ^ 32 ∧ s.rs_pcap.toNat < 2 ^ 32 ∧
      s.tcap.toNat ≤ tm0.length ∧ s.tcap.toNat ≤ tm1.length ∧
      s.tcap.toNat ≤ ts0.length ∧ s.tcap.toNat ≤ tl0.length ∧ s.tcap.toNat ≤ th0.length ∧
      s.tcap.toNat ≤ ts1.length ∧ s.tcap.toNat ≤ tl1.length ∧ s.tcap.toNat ≤ th1.length ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      (∃ σ₀, Valid σ₀) ∧
      (∀ σ, Valid σ → RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool) ∧
      RulesSorted rsPool rsM s.rs_n.toNat ∧
      (∀ i < s.rs_n.toNat, (rsPool.getD (rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
        rsMem s rsM rsL rsH rsPool ⋆ tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState) (tm0' tm1' : List (BitVec 32))
          (ts0' tl0' th0' ts1' tl1' th1' : List (BitVec 64)) (pool0' pool1' : List (BitVec 32))
          (m' : Mem 64),
        let dstPool := if s'.pc.toNat = 0 then pool0' else pool1'
        let dstTm := if s'.tc.toNat = 0 then tm0' else tm1'
        let dstTs := if s'.tc.toNat = 0 then ts0' else ts1'
        let dstTl := if s'.tc.toNat = 0 then tl0' else tl1'
        let dstTh := if s'.tc.toNat = 0 then th0' else th1'
        s'.tn.toNat ≤ s.tcap.toNat → s'.ptop.toNat ≤ s.pcap.toNat →
        s' = { s with tn := s'.tn, ptop := s'.ptop, qn := 0#32 } →
        tm0'.length = tm0.length → tm1'.length = tm1.length →
        ts0'.length = ts0.length → tl0'.length = tl0.length → th0'.length = th0.length →
        ts1'.length = ts1.length → tl1'.length = tl1.length → th1'.length = th1.length →
        pool0'.length = pool0.length → pool1'.length = pool1.length →
        (ok = true →
          (∀ i < s'.tn.toNat,
            MonoSliceOk dstPool (dstTm.getD i 0#32).toNat s'.ptop.toNat ∧
            (dstPool.getD (dstTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
          (∀ i < s'.tn.toNat, MonoSorted dstPool (dstTm.getD i 0#32).toNat) ∧
          SigOk dstPool dstTm dstTs s'.tn.toNat ∧
          monoTotalWords dstPool dstTm s'.tn.toNat ≤ s'.ptop.toNat ∧
          (∀ bd : Nat, SymsBound rsPool rsM s.rs_n.toNat bd →
            SymsBound dstPool dstTm s'.tn.toNat bd) ∧
          (∀ σ, Valid σ →
            polyEval s.modW σ dstPool dstTm dstTl dstTh s'.tn.toNat =
              bv s.modW (σ (2 * v.toNat)))) →
        (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff ⋆ array (t := i32) s'.rule_n ruleN ⋆
          rsMem s' rsM rsL rsH rsPool ⋆
          tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' ⋆ R) m' →
        Q (ok, ⟨⟩) m')

/-- WP specification for `ar_store_rule(cx, v)`. -/
@[expose] def arStoreRuleSpec : Spec [i64, i32] [.bool] :=
  fun ⟨cx, v, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (ruleOff ruleN rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64))
      (rsPool tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
      (pool0 pool1 : List (BitVec 32)) (Valid : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      let srcPool := if s.pc.toNat = 0 then pool0 else pool1
      let srcTm := if s.tc.toNat = 0 then tm0 else tm1
      let srcTl := if s.tc.toNat = 0 then tl0 else tl1
      let srcTh := if s.tc.toNat = 0 then th0 else th1
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      v.toNat < s.n_nets.toNat ∧ s.tn.toNat ≤ s.tcap.toNat ∧ s.tcap.toNat < 2 ^ 30 ∧
      s.pcap.toNat < 2 ^ 32 ∧ s.rs_cap.toNat < 2 ^ 30 ∧ s.rs_pcap.toNat < 2 ^ 32 ∧
      s.tcap.toNat ≤ tm0.length ∧ s.tcap.toNat ≤ tm1.length ∧
      s.tcap.toNat ≤ tl0.length ∧ s.tcap.toNat ≤ th0.length ∧
      s.tcap.toNat ≤ tl1.length ∧ s.tcap.toNat ≤ th1.length ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      (∃ σ₀, Valid σ₀) ∧
      (∀ σ, Valid σ → RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool) ∧
      RulesSorted rsPool rsM s.rs_n.toNat ∧
      monoTotalWords rsPool rsM s.rs_n.toNat ≤ s.rs_ptop.toNat ∧
      (∀ i < s.rs_n.toNat, (rsPool.getD (rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (∀ i < s.tn.toNat,
        MonoSliceOk srcPool (srcTm.getD i 0#32).toNat srcPool.length ∧
        (srcPool.getD (srcTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (∀ i < s.tn.toNat, MonoSorted srcPool (srcTm.getD i 0#32).toNat) ∧
      monoTotalWords srcPool srcTm s.tn.toNat ≤ s.pcap.toNat ∧
      (∀ σ, Valid σ →
        polyEval s.modW σ srcPool srcTm srcTl srcTh s.tn.toNat =
          bv s.modW (σ (2 * v.toNat))) ∧
      (arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
        rsMem s rsM rsL rsH rsPool ⋆ tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState) (ruleOff' ruleN' rsM' : List (BitVec 32))
          (rsL' rsH' : List (BitVec 64)) (rsPool' : List (BitVec 32)) (m' : Mem 64),
        s'.rs_n.toNat ≤ s.rs_cap.toNat → s'.rs_ptop.toNat ≤ s.rs_pcap.toNat →
        s' = { s with rs_n := s'.rs_n, rs_ptop := s'.rs_ptop } →
        ruleOff'.length = ruleOff.length → ruleN'.length = ruleN.length →
        rsM'.length = rsM.length → rsL'.length = rsL.length →
        rsH'.length = rsH.length → rsPool'.length = rsPool.length →
        (ok = true →
          (∀ σ, Valid σ → RulesRep s'.modW σ s' ruleOff' ruleN' rsM' rsL' rsH' rsPool') ∧
          RulesSorted rsPool' rsM' s'.rs_n.toNat ∧
          monoTotalWords rsPool' rsM' s'.rs_n.toNat ≤ s'.rs_ptop.toNat ∧
          (∀ bd : Nat, SymsBound rsPool rsM s.rs_n.toNat bd →
            SymsBound srcPool srcTm s.tn.toNat bd →
            SymsBound rsPool' rsM' s'.rs_n.toNat bd) ∧
          (∀ i < s'.rs_n.toNat,
            (rsPool'.getD (rsM'.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)) →
        (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff' ⋆
          array (t := i32) s'.rule_n ruleN' ⋆ rsMem s' rsM' rsL' rsH' rsPool' ⋆
          tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆ R) m' →
        Q (ok, ⟨⟩) m')

/-- WP specification for `ar_build_R(cx, v)`. -/
@[expose] def arBuildRSpec : Spec [i64, i32] [.bool] :=
  fun ⟨cx, v, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (ruleOff ruleN rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64))
      (rsPool : List (BitVec 32)) (flippedArr : List (BitVec 8))
      (rm : List (BitVec 32)) (rl rh : List (BitVec 64))
      (rm2 : List (BitVec 32)) (rl2 rh2 : List (BitVec 64))
      (rpool ix ix2 : List (BitVec 32)) (Valid : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      v.toNat < s.n_nets.toNat ∧ ruleN.getD v.toNat 0#32 ≠ cNone32 ∧
      s.n_nets.toNat ≤ 0x3FFFFFFF ∧ s.n_nets.toNat ≤ flippedArr.length ∧
      16 ≤ s.qcap.toNat ∧ s.qcap.toNat + 16 < 2 ^ 32 ∧
      s.rcap.toNat ≤ s.qcap.toNat ∧ s.rpcap.toNat < 2 ^ 32 ∧
      s.rs_cap.toNat < 2 ^ 30 ∧ s.rs_pcap.toNat < 2 ^ 32 ∧
      s.rcap.toNat ≤ rm.length ∧ s.rcap.toNat ≤ rl.length ∧ s.rcap.toNat ≤ rh.length ∧
      s.rcap.toNat ≤ rm2.length ∧ s.rcap.toNat ≤ rl2.length ∧ s.rcap.toNat ≤ rh2.length ∧
      s.rpcap.toNat ≤ rpool.length ∧ s.qcap.toNat ≤ ix.length ∧ s.qcap.toNat ≤ ix2.length ∧
      ix.length = ix2.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      (∃ σ₀, Valid σ₀) ∧
      (∀ σ, Valid σ →
        (∀ w < s.n_nets.toNat, σ (2 * w + 1) = !(σ (2 * w))) ∧
        RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool) ∧
      RulesSorted rsPool rsM s.rs_n.toNat ∧
      (∀ i < s.rs_n.toNat, (rsPool.getD (rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      monoTotalWords rsPool rsM s.rs_n.toNat ≤ s.rs_ptop.toNat ∧
      SymsBound rsPool rsM s.rs_n.toNat s.n_nets.toNat ∧
      (arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
        array (t := i8) s.flipped flippedArr ⋆ rsMem s rsM rsL rsH rsPool ⋆
        rMem s rm rl rh rm2 rl2 rh2 rpool ⋆ array (t := i32) s.ix ix ⋆
        array (t := i32) s.ix2 ix2 ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState)
          (rm' : List (BitVec 32)) (rl' rh' : List (BitVec 64))
          (rm2' : List (BitVec 32)) (rl2' rh2' : List (BitVec 64))
          (rpool' ix' ix2' : List (BitVec 32)) (m' : Mem 64),
        s' = { s with
          cur_rm := s'.cur_rm, cur_rl := s'.cur_rl, cur_rh := s'.cur_rh,
          cur_rp := s'.cur_rp, cur_nr := s'.cur_nr } →
        rm'.length = rm.length → rl'.length = rl.length → rh'.length = rh.length →
        rm2'.length = rm2.length → rl2'.length = rl2.length → rh2'.length = rh2.length →
        rpool'.length = rpool.length → ix'.length = ix.length → ix2'.length = ix2.length →
        (ok = true →
          let sym := if flippedArr.getD v.toNat 0#8 ≠ 0#8 then 2 * v.toNat + 1 else 2 * v.toNat
          let off := (ruleOff.getD v.toNat 0#32).toNat
          (flippedArr.getD v.toNat 0#8 = 0#8 ∧
            s'.cur_rm = s.rs_m + BitVec.ofNat 64 (4 * off) ∧
            s'.cur_rl = s.rs_l + BitVec.ofNat 64 (8 * off) ∧
            s'.cur_rh = s.rs_h + BitVec.ofNat 64 (8 * off) ∧
            s'.cur_rp = s.rs_pool ∧ s'.cur_nr = ruleN.getD v.toNat 0#32) ∨
          (s'.cur_rm = s.rm2 ∧ s'.cur_rl = s.rl2 ∧ s'.cur_rh = s.rh2 ∧
            s'.cur_rp = s.rpool ∧ s'.cur_nr.toNat ≤ s.rcap.toNat ∧
            (∀ σ, Valid σ →
              CurRRep s.modW σ s'.cur_nr.toNat sym rm2' rl2' rh2' rpool') ∧
            (∀ r < s'.cur_nr.toNat, MonoSorted rpool' (rm2'.getD r 0#32).toNat) ∧
            (∀ r < s'.cur_nr.toNat,
              (rpool'.getD (rm2'.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
            monoTotalWords rpool' rm2' s'.cur_nr.toNat ≤ s.rpcap.toNat)) →
        (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff ⋆ array (t := i32) s'.rule_n ruleN ⋆
          array (t := i8) s'.flipped flippedArr ⋆ rsMem s' rsM rsL rsH rsPool ⋆
          rMem s' rm' rl' rh' rm2' rl2' rh2' rpool' ⋆ array (t := i32) s'.ix ix' ⋆
          array (t := i32) s'.ix2 ix2' ⋆ R) m' →
        Q (ok, ⟨⟩) m')

/-! ## 3. Canonical `SpecEntry` Table & `Env.Has` Projections -/

/-- Canonical `16`-row `SpecEntry` table matching `Poly` functions 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"ar_mcmp", [i64, i64], [i32], arMcmpCombSpec, true⟩
  , ⟨"ar_mhas_from", [i64, i32, i32], [.bool], arMhasFromSpec, true⟩
  , ⟨"ar_sigbit", [i32], [i64], arSigbitSpec, true⟩
  , ⟨"ar_msig", [i64], [i64], arMsigSpec, true⟩
  , ⟨"ar_mvanish", [i64, i64], [.bool], arMvanishSpec, true⟩
  , ⟨"ar_munion", [i64, i64, i32, i64], [i64], arMunionSpec, true⟩
  , ⟨"ar_compact", [i64], [], arCompactSpec, true⟩
  , ⟨"ar_sort_combine", [i64], [i32], arSortCombineSpec, true⟩
  , ⟨"ar_gallop", [i64, i64, i32, i32, i64], [i32], arGallopSpec, true⟩
  , ⟨"ar_merge_products", [i64, i32], [], arMergeProductsSpec, true⟩
  , ⟨"ar_apply", [i64, i32], [.bool], arApplySpec, true⟩
  , ⟨"ar_add_q", [i64, i32, i32, i32, i64, i64], [.bool], arAddQSpec, true⟩
  , ⟨"ar_build_sp0", [i64], [.bool], arBuildSp0Spec, true⟩
  , ⟨"ar_load_rule", [i64, i32], [.bool], arLoadRuleSpec, true⟩
  , ⟨"ar_store_rule", [i64, i32], [.bool], arStoreRuleSpec, true⟩
  , ⟨"ar_build_R", [i64, i32], [.bool], arBuildRSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  repeat (cases he <;> first | xfree | rename_i he)

theorem has_ar_mcmp {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_mcmp" arMcmpCombSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 0) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_mhas_from {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_mhas_from" arMhasFromSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 1) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_sigbit {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_sigbit" arSigbitSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 2) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_msig {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_msig" arMsigSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 3) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_mvanish {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_mvanish" arMvanishSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 4) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_munion {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_munion" arMunionSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 5) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_compact {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_compact" arCompactSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 6) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_sort_combine {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_sort_combine" arSortCombineSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 7) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_gallop {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_gallop" arGallopSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 8) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_merge_products {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_merge_products" arMergeProductsSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 9) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_apply {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_apply" arApplySpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 10) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_add_q {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_add_q" arAddQSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 11) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_build_sp0 {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_build_sp0" arBuildSp0Spec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 12) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_load_rule {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_load_rule" arLoadRuleSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 13) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_store_rule {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_store_rule" arStoreRuleSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 14) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_build_R {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_build_R" arBuildRSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 15) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
