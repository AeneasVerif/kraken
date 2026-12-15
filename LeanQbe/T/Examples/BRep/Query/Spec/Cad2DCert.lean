/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Query.Ref.Cad2DCert

/-!
# Arch-Free `Spec.XFree` Contracts for Phase 3d 2D Algebraic CAD Certifier
  (`BRep/Query/Spec/Cad2DCert.lean`)

Exit-insensitive (`Spec.XFree`) read-only separation-logic contracts for all `22` pure-GPR
dual-arch functions in `BRep/Query/Src/Cad2DCert.lean`:
* 1–8: Outward-rounded pure-GPR fixed-point dyadic interval helpers (`div_floor_2s`, `div_ceil_2s`,
  `pow_nonneg_lo`, `pow_nonneg_hi`, `pow_lo`, `pow_hi`, `iv_mul_lo`, `iv_mul_hi`).
* 9–10: `bq_cad2d_eval_biv_iv_core` & `bq_cad2d_eval_biv_iv` returning `+1`, `-1`, or `0`.
* 11: `bq_cad2d_check_barriers` certifying `Cad2DBarriersOk`.
* 12: `bq_cad2d_check_box_sign_inv` certifying `Cad2DBoxSignInvOk`.
* 13–14: `bq_cad2d_check_one_fiber_span` & `bq_cad2d_check_fiber_lift` (`Cad2DFiberLiftOk`).
* 15–16: `bq_cad2d_check_leaves_disjoint` & `bq_cad2d_check_quadtree_cover` certifying
  `Cad2DQuadCoverOk`.
* 17: `bq_cad2d_check_all` certifying `Cad2DAllOk`.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` cross-subsystem `Spec` imports, `0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Query.Ref

/-! ## 1. Range & Read-Only Heap Layout Predicates -/

/-- Exact signed 64-bit two's-complement representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def cad2dInI64Range (v : Int) : Prop :=
  -2 ^ 63 ≤ v ∧ v < 2 ^ 63

/-- Exact read-only layout of one 32-byte `Cad2DTerm` at `p`. -/
@[expose] public def Cad2DTermAt (p : BitVec 64) (t : Cad2DTermModel) (m : Mem 64) : Prop :=
  cad2dInI64Range t.coeff ∧ t.ex < 2 ^ 64 ∧ t.ey < 2 ^ 64 ∧ t.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 t.coeff) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 t.ex) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 t.ey) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 t.pad)

/-- Contiguous read-only array of `Cad2DTerm` records (stride `32`). -/
@[expose] public def Cad2DTermArrayAt (base : BitVec 64) (terms : List Cad2DTermModel)
    (m : Mem 64) : Prop :=
  terms.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < terms.length),
    Cad2DTermAt (base + BitVec.ofNat 64 (32 * i)) (terms[i]'hi) m

/-- Exact read-only layout of one 32-byte `Cad2DBox` at `p`. -/
@[expose] public def Cad2DBoxAt (p : BitVec 64) (b : Cad2DBoxModel) (m : Mem 64) : Prop :=
  cad2dInI64Range b.xLo ∧ cad2dInI64Range b.xHi ∧
  cad2dInI64Range b.yLo ∧ cad2dInI64Range b.yHi ∧
  loadVal m i64 p = some (BitVec.ofInt 64 b.xLo) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 b.xHi) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 b.yLo) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 b.yHi)

/-- Exact read-only layout of one 32-byte `Cad2DBarrier` at `p`. -/
@[expose] public def Cad2DBarrierAt (p : BitVec 64) (b : Cad2DBarrierModel)
    (m : Mem 64) : Prop :=
  b.termOff < 2 ^ 64 ∧ b.termLen < 2 ^ 64 ∧ cad2dInI64Range b.reqSign ∧ b.flags < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 b.termOff) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 b.termLen) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 b.reqSign) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 b.flags)

/-- Contiguous read-only array of `Cad2DBarrier` records (stride `32`). -/
@[expose] public def Cad2DBarrierArrayAt (base : BitVec 64) (barriers : List Cad2DBarrierModel)
    (m : Mem 64) : Prop :=
  barriers.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < barriers.length),
    Cad2DBarrierAt (base + BitVec.ofNat 64 (32 * i)) (barriers[i]'hi) m

/-- Exact read-only layout of one 64-byte `Cad2DFiberHdr` at `p`. -/
@[expose] public def Cad2DFiberHdrAt (p : BitVec 64) (h : Cad2DFiberHdrModel)
    (m : Mem 64) : Prop :=
  cad2dInI64Range h.xSample ∧ cad2dInI64Range h.yDomLo ∧ cad2dInI64Range h.yDomHi ∧
  h.scaleShift < 2 ^ 64 ∧ h.nSpans < 2 ^ 64 ∧ h.expectedRoots < 2 ^ 64 ∧
  h.pad0 < 2 ^ 64 ∧ h.pad1 < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 h.xSample) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 h.yDomLo) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 h.yDomHi) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 h.scaleShift) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 h.nSpans) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 h.expectedRoots) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 h.pad0) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 h.pad1)

/-- Exact read-only layout of one 64-byte `Cad2DFiberSpan` at `p`. -/
@[expose] public def Cad2DFiberSpanAt (p : BitVec 64) (s : Cad2DFiberSpanModel)
    (m : Mem 64) : Prop :=
  cad2dInI64Range s.yLo ∧ cad2dInI64Range s.yHi ∧
  s.kind < 2 ^ 64 ∧ s.barrierIdx < 2 ^ 64 ∧
  cad2dInI64Range s.loSign ∧ cad2dInI64Range s.hiSign ∧
  s.pad0 < 2 ^ 64 ∧ s.pad1 < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 s.yLo) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 s.yHi) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 s.kind) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 s.barrierIdx) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.loSign) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.hiSign) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 s.pad0) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 s.pad1)

/-- Contiguous read-only array of `Cad2DFiberSpan` records (stride `64`). -/
@[expose] public def Cad2DFiberSpanArrayAt (base : BitVec 64) (spans : List Cad2DFiberSpanModel)
    (m : Mem 64) : Prop :=
  spans.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < spans.length),
    Cad2DFiberSpanAt (base + BitVec.ofNat 64 (64 * i)) (spans[i]'hi) m

/-- Exact read-only layout of one 64-byte `Cad2DQuadHdr` at `p`. -/
@[expose] public def Cad2DQuadHdrAt (p : BitVec 64) (h : Cad2DQuadHdrModel)
    (m : Mem 64) : Prop :=
  Cad2DBoxAt p h.target m ∧
  h.scaleShift < 2 ^ 64 ∧ h.nLeaves < 2 ^ 64 ∧ h.pad0 < 2 ^ 64 ∧ h.pad1 < 2 ^ 64 ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 h.scaleShift) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 h.nLeaves) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 h.pad0) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 h.pad1)

/-- Exact read-only layout of one 64-byte `Cad2DQuadLeaf` at `p`. -/
@[expose] public def Cad2DQuadLeafAt (p : BitVec 64) (lf : Cad2DQuadLeafModel)
    (m : Mem 64) : Prop :=
  Cad2DBoxAt p lf.box m ∧
  cad2dInI64Range lf.witX ∧ cad2dInI64Range lf.witY ∧
  lf.status < 2 ^ 64 ∧ lf.witBarrier < 2 ^ 64 ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 lf.witX) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 lf.witY) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 lf.status) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 lf.witBarrier)

/-- Contiguous read-only array of `Cad2DQuadLeaf` records (stride `64`). -/
@[expose] public def Cad2DQuadLeafArrayAt (base : BitVec 64) (leaves : List Cad2DQuadLeafModel)
    (m : Mem 64) : Prop :=
  leaves.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < leaves.length),
    Cad2DQuadLeafAt (base + BitVec.ofNat 64 (64 * i)) (leaves[i]'hi) m

/-- Exact read-only layout of one 160-byte `Cad2DCertHdr` at `p`. -/
@[expose] public def Cad2DCertHdrAt (p : BitVec 64) (c : Cad2DCertHdrModel)
    (m : Mem 64) : Prop :=
  c.nPoolTerms < 2 ^ 64 ∧ c.nBarriers < 2 ^ 64 ∧
  c.scaleShift < 2 ^ 64 ∧ c.modeFlags < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 c.nPoolTerms) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 c.nBarriers) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 c.scaleShift) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 c.modeFlags) ∧
  Cad2DFiberHdrAt (p + 32#64) c.fiberHdr m ∧
  Cad2DQuadHdrAt (p + 96#64) c.quadHdr m

/-! ## 2. Phase 3d `Cad2DCert` `Spec.XFree` Contracts (`22` Functions) -/

/-- 1. `bq_cad2d_div_floor_2s(p, shift)` returns exact `cad2dDivFloor2s p.toInt shift.toNat`. -/
@[expose] public def bqCad2dDivFloor2sSpec : Spec [i64, i64] [i64] :=
  fun (pBv, shiftBv, ()) m Q _ =>
    Q (BitVec.ofInt 64 (cad2dDivFloor2s pBv.toInt shiftBv.toNat), ()) m

/-- 2. `bq_cad2d_div_ceil_2s(p, shift)` returns exact `cad2dDivCeil2s p.toInt shift.toNat`. -/
@[expose] public def bqCad2dDivCeil2sSpec : Spec [i64, i64] [i64] :=
  fun (pBv, shiftBv, ()) m Q _ =>
    Q (BitVec.ofInt 64 (cad2dDivCeil2s pBv.toInt shiftBv.toNat), ()) m

/-- 3. `bq_cad2d_pow_nonneg_lo(a, exp, shift)` returns exact `cad2dPowNonnegLo`. -/
@[expose] public def bqCad2dPowNonnegLoSpec : Spec [i64, i64, i64] [i64] :=
  fun (aBv, expBv, shiftBv, ()) m Q _ =>
    Q (BitVec.ofInt 64 (cad2dPowNonnegLo aBv.toInt expBv.toNat shiftBv.toNat), ()) m

/-- 4. `bq_cad2d_pow_nonneg_hi(a, exp, shift)` returns exact `cad2dPowNonnegHi`. -/
@[expose] public def bqCad2dPowNonnegHiSpec : Spec [i64, i64, i64] [i64] :=
  fun (aBv, expBv, shiftBv, ()) m Q _ =>
    Q (BitVec.ofInt 64 (cad2dPowNonnegHi aBv.toInt expBv.toNat shiftBv.toNat), ()) m

/-- 5. `bq_cad2d_pow_lo(lo, hi, exp, shift)` returns exact `cad2dPowLo`. -/
@[expose] public def bqCad2dPowLoSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (loBv, hiBv, expBv, shiftBv, ()) m Q _ =>
    Q (BitVec.ofInt 64 (cad2dPowLo loBv.toInt hiBv.toInt expBv.toNat shiftBv.toNat), ()) m

/-- 6. `bq_cad2d_pow_hi(lo, hi, exp, shift)` returns exact `cad2dPowHi`. -/
@[expose] public def bqCad2dPowHiSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (loBv, hiBv, expBv, shiftBv, ()) m Q _ =>
    Q (BitVec.ofInt 64 (cad2dPowHi loBv.toInt hiBv.toInt expBv.toNat shiftBv.toNat), ()) m

/-- 7. `bq_cad2d_iv_mul_lo(alo, ahi, blo, bhi, shift)` returns exact `cad2dIvMulLo`. -/
@[expose] public def bqCad2dIvMulLoSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (aloBv, ahiBv, bloBv, bhiBv, shiftBv, ()) m Q _ =>
    Q (BitVec.ofInt 64
        (cad2dIvMulLo aloBv.toInt ahiBv.toInt bloBv.toInt bhiBv.toInt shiftBv.toNat), ()) m

/-- 8. `bq_cad2d_iv_mul_hi(alo, ahi, blo, bhi, shift)` returns exact `cad2dIvMulHi`. -/
@[expose] public def bqCad2dIvMulHiSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (aloBv, ahiBv, bloBv, bhiBv, shiftBv, ()) m Q _ =>
    Q (BitVec.ofInt 64
        (cad2dIvMulHi aloBv.toInt ahiBv.toInt bloBv.toInt bhiBv.toInt shiftBv.toNat), ()) m

/-- 8b. `bq_cad2d_acc_lo_step(acc, c, mlo, mhi)`: lower interval accumulator step. -/
@[expose] public def bqCad2dAccLoStepSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (accBv, cBv, mloBv, mhiBv, ()) m Q _ =>
    Q (BitVec.ofInt 64 (accBv.toInt +
        if 0 ≤ cBv.toInt then cBv.toInt * mloBv.toInt else cBv.toInt * mhiBv.toInt), ()) m

/-- 8c. `bq_cad2d_acc_hi_step(acc, c, mlo, mhi)`: upper interval accumulator step. -/
@[expose] public def bqCad2dAccHiStepSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (accBv, cBv, mloBv, mhiBv, ()) m Q _ =>
    Q (BitVec.ofInt 64 (accBv.toInt +
        if 0 ≤ cBv.toInt then cBv.toInt * mhiBv.toInt else cBv.toInt * mloBv.toInt), ()) m

/-- 9. `bq_cad2d_eval_biv_iv_core(terms, packed, x_lo, x_hi, y_lo, y_hi)` returns exact
`cad2dEvalBivIvRaw` (`+1`, `-1`, or `0`). -/
@[expose] public def bqCad2dEvalBivIvCoreSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (termsPtr, packedBv, xLoBv, xHiBv, yLoBv, yHiBv, ()) m Q _ =>
    ∃ (terms : List Cad2DTermModel),
      (packedBv &&& 0xFFFFFFFF#64).toNat = terms.length ∧
      Cad2DTermArrayAt termsPtr terms m ∧
      Q (BitVec.ofInt 64
          (cad2dEvalBivIvRaw terms (packedBv >>> 32#64).toNat
            xLoBv.toInt xHiBv.toInt yLoBv.toInt yHiBv.toInt), ()) m

/-- 10. `bq_cad2d_eval_biv_iv(terms, n_terms, box, shift)` returns exact `cad2dEvalBivIv`. -/
@[expose] public def bqCad2dEvalBivIvSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (termsPtr, nTermsBv, boxPtr, shiftBv, ()) m Q _ =>
    ∃ (terms : List Cad2DTermModel) (box : Cad2DBoxModel),
      nTermsBv = BitVec.ofNat 64 terms.length ∧
      Cad2DTermArrayAt termsPtr terms m ∧
      Cad2DBoxAt boxPtr box m ∧
      Q (BitVec.ofInt 64 (cad2dEvalBivIv terms box shiftBv.toNat), ()) m

/-- 11. `bq_cad2d_check_barriers(pool, n_pool, barriers, n_barriers) -> {1, 6}`. -/
@[expose] public def bqCad2dCheckBarriersSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, nPoolBv, barPtr, nBarBv, ()) m Q _ =>
    ∃ (pool : List Cad2DTermModel) (barriers : List Cad2DBarrierModel),
      nPoolBv = BitVec.ofNat 64 pool.length ∧
      nBarBv = BitVec.ofNat 64 barriers.length ∧
      Cad2DTermArrayAt poolPtr pool m ∧
      Cad2DBarrierArrayAt barPtr barriers m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Cad2DBarriersOk pool barriers) →
        Q (rc, ()) m

/-- 12. `bq_cad2d_check_box_sign_inv(pool, n_pool, barriers, n_barriers, box, shift) -> {1, 6}`. -/
@[expose] public def bqCad2dCheckBoxSignInvSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, nPoolBv, barPtr, nBarBv, boxPtr, shiftBv, ()) m Q _ =>
    ∃ (pool : List Cad2DTermModel) (barriers : List Cad2DBarrierModel) (box : Cad2DBoxModel),
      nPoolBv = BitVec.ofNat 64 pool.length ∧
      nBarBv = BitVec.ofNat 64 barriers.length ∧
      Cad2DTermArrayAt poolPtr pool m ∧
      Cad2DBarrierArrayAt barPtr barriers m ∧
      Cad2DBoxAt boxPtr box m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Cad2DBoxSignInvOk pool barriers box shiftBv.toNat) →
        Q (rc, ()) m

/-- 12b. Helper: `bq_cad2d_check_one_barrier_nz(pool, n_pool, bar, hdr, sp) -> {1, 6}`. -/
@[expose] public def Cad2DOneBarrierNzOk (pool : List Cad2DTermModel) (bar : Cad2DBarrierModel)
    (hdr : Cad2DFiberHdrModel) (sp : Cad2DFiberSpanModel) : Prop :=
  1 ≤ bar.termLen ∧ bar.termLen ≤ cad2dMaxTerms ∧ hdr.scaleShift ≤ cad2dMaxShift ∧
  bar.termOff ≤ pool.length ∧ bar.termLen ≤ pool.length - bar.termOff ∧
  cad2dEvalBivIvRaw (cad2dSliceTerms pool bar.termOff bar.termLen)
    hdr.scaleShift hdr.xSample hdr.xSample sp.yLo sp.yHi ≠ 0

@[expose] public def bqCad2dCheckOneBarrierNzSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, nPoolBv, barPtr, hdrPtr, spPtr, ()) m Q _ =>
    ∃ (pool : List Cad2DTermModel) (bar : Cad2DBarrierModel)
      (hdr : Cad2DFiberHdrModel) (sp : Cad2DFiberSpanModel),
      nPoolBv = BitVec.ofNat 64 pool.length ∧
      Cad2DTermArrayAt poolPtr pool m ∧
      Cad2DBarrierAt barPtr bar m ∧
      Cad2DFiberHdrAt hdrPtr hdr m ∧
      Cad2DFiberSpanAt spPtr sp m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Cad2DOneBarrierNzOk pool bar hdr sp) →
        Q (rc, ()) m

/-- 13a. Helper: `bq_cad2d_check_root_span(pool, n_pool, bar, n_bar, hdr, sp) -> {1, 6}`. -/
@[expose] public def Cad2DRootSpanOk (pool : List Cad2DTermModel)
    (barriers : List Cad2DBarrierModel) (hdr : Cad2DFiberHdrModel)
    (sp : Cad2DFiberSpanModel) : Prop :=
  pool.length ≤ cad2dMaxPool ∧
  hdr.scaleShift ≤ cad2dMaxShift ∧
  barriers.length ≤ cad2dMaxBarriers ∧
  sp.yLo < sp.yHi ∧
  ∃ (hb : sp.barrierIdx < barriers.length),
    let rb := barriers[sp.barrierIdx]'hb
    1 ≤ rb.termLen ∧ rb.termLen ≤ cad2dMaxTerms ∧
    rb.termOff ≤ pool.length ∧ rb.termLen ≤ pool.length - rb.termOff ∧
    (sp.loSign = 1 ∨ sp.loSign = -1) ∧ sp.hiSign = -sp.loSign ∧
    cad2dEvalBivIvRaw (cad2dSliceTerms pool rb.termOff rb.termLen) hdr.scaleShift
      hdr.xSample hdr.xSample sp.yLo sp.yLo = sp.loSign ∧
    cad2dEvalBivIvRaw (cad2dSliceTerms pool rb.termOff rb.termLen) hdr.scaleShift
      hdr.xSample hdr.xSample sp.yHi sp.yHi = sp.hiSign ∧
    ∀ (j : Nat) (hj : j < barriers.length), j ≠ sp.barrierIdx →
      let b := barriers[j]'hj
      1 ≤ b.termLen ∧ b.termLen ≤ cad2dMaxTerms ∧
      b.termOff ≤ pool.length ∧ b.termLen ≤ pool.length - b.termOff ∧
      cad2dEvalBivIvRaw (cad2dSliceTerms pool b.termOff b.termLen) hdr.scaleShift
        hdr.xSample hdr.xSample sp.yLo sp.yHi ≠ 0

@[expose] public def bqCad2dCheckRootSpanSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, nPoolBv, barPtr, nBarBv, hdrPtr, spPtr, ()) m Q _ =>
    ∃ (pool : List Cad2DTermModel) (barriers : List Cad2DBarrierModel)
      (hdr : Cad2DFiberHdrModel) (sp : Cad2DFiberSpanModel),
      nPoolBv = BitVec.ofNat 64 pool.length ∧
      nBarBv = BitVec.ofNat 64 barriers.length ∧
      Cad2DTermArrayAt poolPtr pool m ∧
      Cad2DBarrierArrayAt barPtr barriers m ∧
      Cad2DFiberHdrAt hdrPtr hdr m ∧
      Cad2DFiberSpanAt spPtr sp m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Cad2DRootSpanOk pool barriers hdr sp) →
        Q (rc, ()) m

/-- 13. `bq_cad2d_check_one_fiber_span(pool, n_pool, barriers, n_barriers, hdr, sp) -> {1, 6}`. -/
@[expose] public def bqCad2dCheckOneFiberSpanSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, nPoolBv, barPtr, nBarBv, hdrPtr, spPtr, ()) m Q _ =>
    ∃ (pool : List Cad2DTermModel) (barriers : List Cad2DBarrierModel)
      (hdr : Cad2DFiberHdrModel) (sp : Cad2DFiberSpanModel),
      nPoolBv = BitVec.ofNat 64 pool.length ∧
      nBarBv = BitVec.ofNat 64 barriers.length ∧
      Cad2DTermArrayAt poolPtr pool m ∧
      Cad2DBarrierArrayAt barPtr barriers m ∧
      Cad2DFiberHdrAt hdrPtr hdr m ∧
      Cad2DFiberSpanAt spPtr sp m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Cad2DOneFiberSpanOk pool barriers hdr sp) →
        Q (rc, ()) m

/-- 14. `bq_cad2d_check_fiber_lift(pool, n_pool, barriers, n_barriers, hdr, spans) -> {1, 6}`. -/
@[expose] public def bqCad2dCheckFiberLiftSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, nPoolBv, barPtr, nBarBv, hdrPtr, spansPtr, ()) m Q _ =>
    ∃ (pool : List Cad2DTermModel) (barriers : List Cad2DBarrierModel)
      (hdr : Cad2DFiberHdrModel) (spans : List Cad2DFiberSpanModel),
      nPoolBv = BitVec.ofNat 64 pool.length ∧
      nBarBv = BitVec.ofNat 64 barriers.length ∧
      hdr.nSpans = spans.length ∧
      Cad2DTermArrayAt poolPtr pool m ∧
      Cad2DBarrierArrayAt barPtr barriers m ∧
      Cad2DFiberHdrAt hdrPtr hdr m ∧
      Cad2DFiberSpanArrayAt spansPtr spans m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Cad2DFiberLiftOk pool barriers hdr spans) →
        Q (rc, ()) m

/-- 15. `bq_cad2d_check_leaves_disjoint(leaves, n_leaves) -> {1, 6}`. -/
@[expose] public def bqCad2dCheckLeavesDisjointSpec : Spec [i64, i64] [i64] :=
  fun (leavesPtr, nLeavesBv, ()) m Q _ =>
    ∃ (leaves : List Cad2DQuadLeafModel),
      nLeavesBv = BitVec.ofNat 64 leaves.length ∧
      Cad2DQuadLeafArrayAt leavesPtr leaves m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Cad2DLeavesDisjointOk leaves) →
        Q (rc, ()) m

/-- 15b. Helper: `bq_cad2d_check_invalid_leaf(pool, n_pool, bar, n_bar, hdr, lf) -> {1, 6}`. -/
@[expose] public def Cad2DInvalidLeafOk (pool : List Cad2DTermModel)
    (barriers : List Cad2DBarrierModel) (hdr : Cad2DQuadHdrModel)
    (lf : Cad2DQuadLeafModel) : Prop :=
  pool.length ≤ cad2dMaxPool ∧
  barriers.length ≤ cad2dMaxBarriers ∧
  hdr.scaleShift ≤ cad2dMaxShift ∧
  (lf.status = cad2dLeafInvalid ∨ lf.status = cad2dLeafAllInvalid) ∧
  lf.box.xLo ≤ lf.witX ∧ lf.witX ≤ lf.box.xHi ∧
  lf.box.yLo ≤ lf.witY ∧ lf.witY ≤ lf.box.yHi ∧
  ∃ (hb : lf.witBarrier < barriers.length),
    let b := barriers[lf.witBarrier]'hb
    1 ≤ b.termLen ∧ b.termLen ≤ cad2dMaxTerms ∧
    b.termOff ≤ pool.length ∧ b.termLen ≤ pool.length - b.termOff ∧
    (b.reqSign = 1 ∨ b.reqSign = -1) ∧
    cad2dEvalBivIvRaw (cad2dSliceTerms pool b.termOff b.termLen) hdr.scaleShift
      lf.witX lf.witX lf.witY lf.witY = -b.reqSign ∧
    (lf.status = cad2dLeafAllInvalid →
      cad2dEvalBivIv (cad2dSliceTerms pool b.termOff b.termLen) lf.box hdr.scaleShift =
        -b.reqSign)

@[expose] public def bqCad2dCheckInvalidLeafSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, nPoolBv, barPtr, nBarBv, hdrPtr, lfPtr, ()) m Q _ =>
    ∃ (pool : List Cad2DTermModel) (barriers : List Cad2DBarrierModel)
      (hdr : Cad2DQuadHdrModel) (lf : Cad2DQuadLeafModel),
      nPoolBv = BitVec.ofNat 64 pool.length ∧
      nBarBv = BitVec.ofNat 64 barriers.length ∧
      Cad2DTermArrayAt poolPtr pool m ∧
      Cad2DBarrierArrayAt barPtr barriers m ∧
      Cad2DQuadHdrAt hdrPtr hdr m ∧
      Cad2DQuadLeafAt lfPtr lf m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Cad2DInvalidLeafOk pool barriers hdr lf) →
        Q (rc, ()) m

/-- 16. `bq_cad2d_check_quadtree_cover(pool, n_pool, bar, n_bar, hdr, leaves) -> {1, 6}`. -/
@[expose] public def bqCad2dCheckQuadtreeCoverSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, nPoolBv, barPtr, nBarBv, hdrPtr, leavesPtr, ()) m Q _ =>
    ∃ (pool : List Cad2DTermModel) (barriers : List Cad2DBarrierModel)
      (hdr : Cad2DQuadHdrModel) (leaves : List Cad2DQuadLeafModel),
      nPoolBv = BitVec.ofNat 64 pool.length ∧
      nBarBv = BitVec.ofNat 64 barriers.length ∧
      hdr.nLeaves = leaves.length ∧
      Cad2DTermArrayAt poolPtr pool m ∧
      Cad2DBarrierArrayAt barPtr barriers m ∧
      Cad2DQuadHdrAt hdrPtr hdr m ∧
      Cad2DQuadLeafArrayAt leavesPtr leaves m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Cad2DQuadCoverOk pool barriers hdr leaves) →
        Q (rc, ()) m

/-- 17. `bq_cad2d_check_all(cert, pool, barriers, spans, leaves) -> {1, 6}`. -/
@[expose] public def bqCad2dCheckAllSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (certPtr, poolPtr, barPtr, spansPtr, leavesPtr, ()) m Q _ =>
    ∃ (cert : Cad2DCertHdrModel) (pool : List Cad2DTermModel)
      (barriers : List Cad2DBarrierModel)
      (spans : List Cad2DFiberSpanModel) (leaves : List Cad2DQuadLeafModel),
      cert.nPoolTerms = pool.length ∧
      cert.nBarriers = barriers.length ∧
      Cad2DCertHdrAt certPtr cert m ∧
      Cad2DTermArrayAt poolPtr pool m ∧
      Cad2DBarrierArrayAt barPtr barriers m ∧
      (cert.modeFlags % 2 = 1 →
        cert.fiberHdr.nSpans = spans.length ∧ Cad2DFiberSpanArrayAt spansPtr spans m) ∧
      (cert.modeFlags / 2 = 1 →
        cert.quadHdr.nLeaves = leaves.length ∧ Cad2DQuadLeafArrayAt leavesPtr leaves m) ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Cad2DAllOk cert pool barriers spans leaves) →
        Q (rc, ()) m

/-- Specification table matching `bqCad2DCertMod.fns` in exact declaration order. -/
@[expose] public def bqCad2DCertSpecs : List SpecEntry :=
  [ { name := "bq_cad2d_div_floor_2s", as := [i64, i64], rs := [i64],
      spec := bqCad2dDivFloor2sSpec }
  , { name := "bq_cad2d_div_ceil_2s", as := [i64, i64], rs := [i64],
      spec := bqCad2dDivCeil2sSpec }
  , { name := "bq_cad2d_pow_nonneg_lo", as := [i64, i64, i64], rs := [i64],
      spec := bqCad2dPowNonnegLoSpec }
  , { name := "bq_cad2d_pow_nonneg_hi", as := [i64, i64, i64], rs := [i64],
      spec := bqCad2dPowNonnegHiSpec }
  , { name := "bq_cad2d_pow_lo", as := [i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dPowLoSpec }
  , { name := "bq_cad2d_pow_hi", as := [i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dPowHiSpec }
  , { name := "bq_cad2d_iv_mul_lo", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dIvMulLoSpec }
  , { name := "bq_cad2d_iv_mul_hi", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dIvMulHiSpec }
  , { name := "bq_cad2d_acc_lo_step", as := [i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dAccLoStepSpec }
  , { name := "bq_cad2d_acc_hi_step", as := [i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dAccHiStepSpec }
  , { name := "bq_cad2d_eval_biv_iv_core", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dEvalBivIvCoreSpec }
  , { name := "bq_cad2d_eval_biv_iv", as := [i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dEvalBivIvSpec }
  , { name := "bq_cad2d_check_barriers", as := [i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dCheckBarriersSpec }
  , { name := "bq_cad2d_check_box_sign_inv", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dCheckBoxSignInvSpec }
  , { name := "bq_cad2d_check_one_barrier_nz", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dCheckOneBarrierNzSpec }
  , { name := "bq_cad2d_check_root_span", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dCheckRootSpanSpec }
  , { name := "bq_cad2d_check_one_fiber_span", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dCheckOneFiberSpanSpec }
  , { name := "bq_cad2d_check_fiber_lift", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dCheckFiberLiftSpec }
  , { name := "bq_cad2d_check_leaves_disjoint", as := [i64, i64], rs := [i64],
      spec := bqCad2dCheckLeavesDisjointSpec }
  , { name := "bq_cad2d_check_invalid_leaf", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dCheckInvalidLeafSpec }
  , { name := "bq_cad2d_check_quadtree_cover", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dCheckQuadtreeCoverSpec }
  , { name := "bq_cad2d_check_all", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := bqCad2dCheckAllSpec }
  ]

end LeanQbe.T.Examples.BRep.Query.Spec
