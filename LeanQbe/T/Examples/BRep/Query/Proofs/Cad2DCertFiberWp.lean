/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Query.Src.Cad2DCert
public import LeanQbe.T.Examples.BRep.Query.Spec.Cad2DCert
public import LeanQbe.T.Examples.BRep.Query.Proofs.Cad2DCertMath
public import LeanQbe.T.Examples.BRep.Query.Proofs.Cad2DCertCoreWp
public import LeanQbe.T.Examples.BRep.Query.Proofs.Cad2DCertEvalWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Vertical Fiber-Lift WP Proofs (`BRep/Query/Proofs/Cad2DCertFiberWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats`, `100%` `#assert_std3`) WP proofs for the `4` vertical
McCallum/Collins CAD fiber-lift functions (out of `22` total) of `BRep/Query/Src/Cad2DCert.lean`:
* `bq_cad2d_check_one_barrier_nz_wp` (`12b`)
* `bq_cad2d_check_root_span_wp` (`13a`)
* `bq_cad2d_check_one_fiber_span_wp` (`13`)
* `bq_cad2d_check_fiber_lift_wp` (`14`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Query.Ref
open LeanQbe.T.Examples.BRep.Query.Src.Cad2DCert
open LeanQbe.T.Examples.BRep.Query.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Load, BitVec, Slice, & Count Helpers -/

private theorem wp_load64_cf {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem cad2dInI64Range_of_bounds_cf {v : Int}
    (hlo : -9223372036854775808 ≤ v) (hhi : v < 9223372036854775808) :
    cad2dInI64Range v := by
  unfold cad2dInI64Range
  have h63 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
  rw [h63]; exact ⟨hlo, hhi⟩

private theorem bv64_ofNat_toNat_cf {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_add1_toNat_cf {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem bv64_mul32_cf (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_mul64_cf (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_ofInt_toInt_cf {v : Int} (hv : cad2dInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  unfold cad2dInI64Range at hv; omega

private theorem bv64_slt_false_cf {a b : BitVec 64} (h : a.slt b = false) :
    b.toInt ≤ a.toInt := by
  have hlt := BitVec.slt_iff_toInt_lt (x := a) (y := b)
  rw [h] at hlt
  have hnot : ¬ (a.toInt < b.toInt) := fun hc => by cases hlt.mpr hc
  omega

private theorem bv64_sle_true_cf {a b : BitVec 64} (h : a.sle b = true) :
    a.toInt ≤ b.toInt :=
  BitVec.sle_iff_toInt_le.mp h

private theorem bv64_sle_false_cf {a b : BitVec 64} (h : a.sle b = false) :
    b.toInt < a.toInt := by
  have hle := BitVec.sle_iff_toInt_le (x := a) (y := b)
  rw [h] at hle
  have hnot : ¬ (a.toInt ≤ b.toInt) := fun hc => by cases hle.mpr hc
  omega

private theorem bv64_ofInt_eq_iff_cf {a b : Int}
    (ha : cad2dInI64Range a) (hb : cad2dInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h
    have hi := congrArg BitVec.toInt h
    rwa [bv64_ofInt_toInt_cf ha, bv64_ofInt_toInt_cf hb] at hi
  · intro h; subst h; rfl

private theorem bv64_ofNat_eq_iff_cf {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rwa [bv64_ofNat_toNat_cf ha, bv64_ofNat_toNat_cf hb] at hn
  · intro h; subst h; rfl

private theorem bv64_neg_ofInt_cf (v : Int) :
    -(BitVec.ofInt 64 v) = BitVec.ofInt 64 (-v) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_neg, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]; omega

private theorem bv64_pack_lo_cf (n s : Nat) (hn : n < 2 ^ 32) (_hs : s < 2 ^ 32) :
    (((BitVec.ofNat 64 s <<< (32 % 64)) ||| BitVec.ofNat 64 n) &&&
      0xFFFFFFFF#64).toNat = n := by
  have h1 : (((BitVec.ofNat 64 s <<< (32 % 64)) ||| BitVec.ofNat 64 n) &&&
      0xFFFFFFFF#64) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_getLsbD_eq; intro k
    have hMask : (0xFFFFFFFF#64 : BitVec 64).getLsbD k = decide (k < 32) := by
      have hEq : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
      rw [hEq, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 32
      · simp [hk, show k < 64 by omega]
      · simp [hk]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, hMask]
    by_cases hk : k < 32
    · simp [hk, show k < 64 by omega]
    · have hnt : n.testBit k = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hk, hnt]
  rw [h1, bv64_ofNat_toNat_cf (by omega)]

private theorem bv64_pack_hi_cf (n s : Nat) (hn : n < 2 ^ 32) (hs : s < 2 ^ 32) :
    (((BitVec.ofNat 64 s <<< (32 % 64)) ||| BitVec.ofNat 64 n) >>> 32#64).toNat = s := by
  have hShift : (((BitVec.ofNat 64 s <<< (32 % 64)) ||| BitVec.ofNat 64 n) >>> 32#64) =
      (((BitVec.ofNat 64 s <<< 32) ||| BitVec.ofNat 64 n) >>> 32) := rfl
  rw [hShift]
  have h1 : (((BitVec.ofNat 64 s <<< 32) ||| BitVec.ofNat 64 n) >>> 32) =
      BitVec.ofNat 64 s := by
    apply BitVec.eq_of_getLsbD_eq; intro k
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat]
    by_cases hk : k < 32
    · have hnt : n.testBit (32 + k) = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      have hsub : 32 + k - 32 = k := by omega
      simp [show 32 + k < 64 by omega, show 32 ≤ 32 + k by omega, hsub, hnt,
        show k < 64 by omega]
    · have hst : s.testBit k = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega)))
      by_cases hk64 : 32 + k < 64
      · have hsub : 32 + k - 32 = k := by omega
        have hnt : n.testBit (32 + k) = false :=
          Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hk64, hsub, hst, hnt]
      · simp [hk64, hst]
  rw [h1, bv64_ofNat_toNat_cf (by omega)]

private theorem fail6_iff_cf {P : Prop} (hNot : ¬ P) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

private theorem barArr_at_bv_cf {p : BitVec 64} {bs : List Cad2DBarrierModel} {m : Mem 64}
    (hArr : Cad2DBarrierArrayAt p bs m) (k : BitVec 64) (hk : k.toNat < bs.length) :
    Cad2DBarrierAt (p + k * (32 : BitVec 64)) (bs[k.toNat]'hk) m := by
  rw [bv64_mul32_cf]; exact hArr.2 k.toNat hk

private theorem spanArr_at_bv_cf {p : BitVec 64} {sps : List Cad2DFiberSpanModel} {m : Mem 64}
    (hArr : Cad2DFiberSpanArrayAt p sps m) (k : BitVec 64) (hk : k.toNat < sps.length) :
    Cad2DFiberSpanAt (p + k * (64 : BitVec 64)) (sps[k.toNat]'hk) m := by
  rw [bv64_mul64_cf]; exact hArr.2 k.toNat hk

private theorem termArr_slice_cf {p : BitVec 64} {pool : List Cad2DTermModel} {m : Mem 64}
    (hArr : Cad2DTermArrayAt p pool m) {off len : Nat}
    (hOff : off ≤ pool.length) (hLen : len ≤ pool.length - off) :
    Cad2DTermArrayAt (p + BitVec.ofNat 64 off * (32 : BitVec 64))
      (cad2dSliceTerms pool off len) m ∧
    (cad2dSliceTerms pool off len).length = len := by
  have hSlen : (cad2dSliceTerms pool off len).length = len := by
    unfold cad2dSliceTerms; rw [List.length_take, List.length_drop]; omega
  refine ⟨⟨by have := hArr.1; omega, fun i hi => ?_⟩, hSlen⟩
  have hIdx : off + i < pool.length := by omega
  have hGet : (cad2dSliceTerms pool off len)[i]'hi = pool[off + i]'hIdx := by
    simp only [cad2dSliceTerms, List.getElem_take, List.getElem_drop]
  rw [hGet]
  have hAddr : p + BitVec.ofNat 64 off * (32 : BitVec 64) + BitVec.ofNat 64 (32 * i) =
      p + BitVec.ofNat 64 (32 * (off + i)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    have hP := hArr.1
    rw [BitVec.toNat_add, BitVec.toNat_mul,
      bv64_ofNat_toNat_cf (by omega), show (32 : BitVec 64).toNat = 32 from rfl,
      bv64_ofNat_toNat_cf (by omega), bv64_ofNat_toNat_cf (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hAddr]; exact hArr.2 (off + i) hIdx

private theorem countFiberRoots_take_succ_cf (spans : List Cad2DFiberSpanModel)
    (i : Nat) (hi : i < spans.length) :
    cad2dCountFiberRoots (spans.take (i + 1)) =
      cad2dCountFiberRoots (spans.take i) +
      (if (spans[i]'hi).kind = cad2dSpanRoot then 1 else 0) := by
  unfold cad2dCountFiberRoots
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  by_cases h : (spans[i]'hi).kind = cad2dSpanRoot
  · simp [h]
  · simp [h]

private theorem evalRaw_in_i64_cf (terms : List Cad2DTermModel) (s : Nat)
    (xLo xHi yLo yHi : Int) :
    cad2dInI64Range (cad2dEvalBivIvRaw terms s xLo xHi yLo yHi) := by
  rcases evalBivIvRaw_cases terms s xLo xHi yLo yHi with h | h | h <;> rw [h] <;>
    exact cad2dInI64Range_of_bounds_cf (by decide) (by decide)

/-! ## 2. `bq_cad2d_check_one_barrier_nz_wp` (`12b`) -/

public theorem bq_cad2d_check_one_barrier_nz_wp (Γ : Env)
    (hCore : Γ.Has "bq_cad2d_eval_biv_iv_core" bqCad2dEvalBivIvCoreSpec) :
    ∀ xs m Q X, bqCad2dCheckOneBarrierNzSpec xs m Q X →
      Func.wp Γ bq_cad2d_check_one_barrier_nz.body xs m Q X := by
  dsimp [bq_cad2d_check_one_barrier_nz]
  rintro ⟨poolPtr, nPoolBv, barPtr, hdrPtr, spPtr, ⟨⟩⟩ m Q X
    ⟨pool, bar, hdr, sp, rfl, hArrP, hB, hHdr, hSp, hQ⟩
  have hLenP := bv64_ofNat_toNat_cf (n := pool.length) (by have := hArrP.1; omega)
  have hOffN := bv64_ofNat_toNat_cf hB.1
  have hLenN := bv64_ofNat_toNat_cf hB.2.1
  have hShN := bv64_ofNat_toNat_cf hHdr.2.2.2.1
  have hXsI := bv64_ofInt_toInt_cf hHdr.1
  have hY0I := bv64_ofInt_toInt_cf hSp.1
  have hY1I := bv64_ofInt_toInt_cf hSp.2.1
  have hMaxT : (64 : BitVec 64).toNat = cad2dMaxTerms := rfl
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have h0R : cad2dInI64Range 0 := cad2dInI64Range_of_bounds_cf (by omega) (by omega)
  unfold Func.wp bq_cad2d_check_one_barrier_nz_body
  sym =>
    ftactic => apply wp_load64_cf hB.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cf hB.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cf hHdr.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : bar.termLen = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 bar.termLen = 0)
          rwa [hLenN] at hn
        exact fail6_iff_cf fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cf fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cf fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hOffLe : bar.termOff ≤ pool.length := by omega
        have hSubN : (BitVec.ofNat 64 pool.length - BitVec.ofNat 64 bar.termOff).toNat =
            pool.length - bar.termOff := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
              (by rw [hLenP, hOffN]; exact hOffLe)), hLenP, hOffN]
        exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.1; omega
    ftactic =>
      have hTLpos : 1 ≤ bar.termLen := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 bar.termLen ≠ 0)
          (BitVec.eq_of_toNat_eq (by rw [hLenN]; change bar.termLen = 0; omega))
      have hTLle : bar.termLen ≤ cad2dMaxTerms := by omega
      have hShLe : hdr.scaleShift ≤ cad2dMaxShift := by omega
      have hOffLe : bar.termOff ≤ pool.length := by omega
      have hSubN : (BitVec.ofNat 64 pool.length - BitVec.ofNat 64 bar.termOff).toNat =
          pool.length - bar.termOff := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
            (by rw [hLenP, hOffN]; exact hOffLe)), hLenP, hOffN]
      have hLenRem : bar.termLen ≤ pool.length - bar.termOff := by omega
      have hSl := termArr_slice_cf hArrP hOffLe hLenRem
      have hPLo := bv64_pack_lo_cf bar.termLen hdr.scaleShift
        (by unfold cad2dMaxTerms at hTLle; omega)
        (by unfold cad2dMaxShift at hShLe; omega)
      have hPHi := bv64_pack_hi_cf bar.termLen hdr.scaleShift
        (by unfold cad2dMaxTerms at hTLle; omega)
        (by unfold cad2dMaxShift at hShLe; omega)
      sym =>
        ftactic => apply wp_load64_cf hHdr.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cf hSp.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cf hSp.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hCore
          dsimp only [vals, Arg.val, bqCad2dEvalBivIvCoreSpec]
          refine ⟨cad2dSliceTerms pool bar.termOff bar.termLen,
            by rw [hSl.2]; exact hPLo, hSl.1, ?_⟩
          rw [hPHi, hXsI, hY0I, hY1I]
          have hEvR := evalRaw_in_i64_cf (cad2dSliceTerms pool bar.termOff bar.termLen)
            hdr.scaleShift hdr.xSample hdr.xSample sp.yLo sp.yHi
          sym =>
            fsteps_nogrp
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have hZ := (bv64_ofInt_eq_iff_cf hEvR h0R).mp (by assumption)
                exact fail6_iff_cf fun hOk => hOk.2.2.2.2.2 hZ
            · ftactic => exact Or.inl rfl
            · ftactic =>
                have hNz : cad2dEvalBivIvRaw (cad2dSliceTerms pool bar.termOff bar.termLen)
                    hdr.scaleShift hdr.xSample hdr.xSample sp.yLo sp.yHi ≠ 0 :=
                  fun h0 => (by assumption : BitVec.ofInt 64 _ ≠ 0)
                    ((bv64_ofInt_eq_iff_cf hEvR h0R).mpr h0)
                exact ⟨fun _ => ⟨hTLpos, hTLle, hShLe, hOffLe, hLenRem, hNz⟩, fun _ => rfl⟩

#assert_std3 bq_cad2d_check_one_barrier_nz_wp

/-! ## 3a. `bq_cad2d_check_root_span_wp` (`13a`) -/

public theorem bq_cad2d_check_root_span_wp (Γ : Env)
    (hCore : Γ.Has "bq_cad2d_eval_biv_iv_core" bqCad2dEvalBivIvCoreSpec)
    (hBarNz : Γ.Has "bq_cad2d_check_one_barrier_nz" bqCad2dCheckOneBarrierNzSpec) :
    ∀ xs m Q X, bqCad2dCheckRootSpanSpec xs m Q X →
      Func.wp Γ bq_cad2d_check_root_span.body xs m Q X := by
  dsimp [bq_cad2d_check_root_span]
  rintro ⟨poolPtr, nPoolBv, barPtr, nBarBv, hdrPtr, spPtr, ⟨⟩⟩ m Q X
    ⟨pool, barriers, hdr, sp, rfl, rfl, hArrP, hArrB, hHdr, hSp, hQ⟩
  have hLenP := bv64_ofNat_toNat_cf (n := pool.length) (by have := hArrP.1; omega)
  have hLenB := bv64_ofNat_toNat_cf (n := barriers.length) (by have := hArrB.1; omega)
  have hMaxP : (4096 : BitVec 64).toNat = cad2dMaxPool := rfl
  have hMaxB : (256 : BitVec 64).toNat = cad2dMaxBarriers := rfl
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hMaxT : (64 : BitVec 64).toNat = cad2dMaxTerms := rfl
  have h1R : cad2dInI64Range 1 := cad2dInI64Range_of_bounds_cf (by omega) (by omega)
  have hm1R : cad2dInI64Range (-1) := cad2dInI64Range_of_bounds_cf (by omega) (by omega)
  have hXsI := bv64_ofInt_toInt_cf hHdr.1
  have hShN := bv64_ofNat_toNat_cf hHdr.2.2.2.1
  have hY0I := bv64_ofInt_toInt_cf hSp.1
  have hY1I := bv64_ofInt_toInt_cf hSp.2.1
  have hBidxN := bv64_ofNat_toNat_cf hSp.2.2.2.1
  unfold Func.wp bq_cad2d_check_root_span_body
  sym =>
    ftactic => apply wp_load64_cf hHdr.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cf hHdr.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cf hSp.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cf hSp.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cf hSp.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cf hSp.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cf hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cf fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cf fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cf fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cf fun hOk => by rcases hOk.2.2.2.2 with ⟨hb, _⟩; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h := bv64_sle_true_cf (a := BitVec.ofInt 64 sp.yHi)
          (b := BitVec.ofInt 64 sp.yLo) (by assumption)
        rw [hY0I, hY1I] at h
        exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.1; omega
    ftactic =>
      have hPle : pool.length ≤ cad2dMaxPool := by omega
      have hShLe : hdr.scaleShift ≤ cad2dMaxShift := by omega
      have hBle : barriers.length ≤ cad2dMaxBarriers := by omega
      have hBidxLt : sp.barrierIdx < barriers.length := by omega
      have hYlt : sp.yLo < sp.yHi := by
        have h := bv64_sle_false_cf (a := BitVec.ofInt 64 sp.yHi)
          (b := BitVec.ofInt 64 sp.yLo) (by assumption)
        rw [hY0I, hY1I] at h; omega
      apply wp_join_group (ts := [])
        (P := fun _ ml => ml = m ∧ (sp.loSign = 1 ∨ sp.loSign = -1))
      rotate_left
      · intro Jlo hJlo
        sym =>
          fsteps_nogrp
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hNe1 : sp.loSign ≠ 1 := fun h1 =>
                (by assumption : BitVec.ofInt 64 sp.loSign ≠ 1)
                  ((bv64_ofInt_eq_iff_cf hSp.2.2.2.2.1 h1R).mpr h1)
              have hNem1 : sp.loSign ≠ -1 := fun hm1 =>
                (by assumption : BitVec.ofInt 64 sp.loSign ≠ -(1 : BitVec 64))
                  ((bv64_ofInt_eq_iff_cf hSp.2.2.2.2.1 hm1R).mpr hm1)
              exact fail6_iff_cf fun hOk => by
                rcases hOk.2.2.2.2 with ⟨_, _, _, _, _, hOr, _⟩
                rcases hOr with h | h <;> contradiction
          · ftactic =>
              have hm1 : sp.loSign = -1 :=
                (bv64_ofInt_eq_iff_cf hSp.2.2.2.2.1 hm1R).mp (by assumption)
              exact ⟨rfl, Or.inr hm1⟩
          · ftactic =>
              have h1 : sp.loSign = 1 :=
                (bv64_ofInt_eq_iff_cf hSp.2.2.2.2.1 h1R).mp (by assumption)
              exact ⟨rfl, Or.inl h1⟩
      rintro _Jlo ⟨⟩ ml ⟨hml, hLoOr⟩; subst ml
      have hNloR : cad2dInI64Range (-sp.loSign) :=
        cad2dInI64Range_of_bounds_cf (by rcases hLoOr with h | h <;> omega)
          (by rcases hLoOr with h | h <;> omega)
      let rb := barriers[sp.barrierIdx]'hBidxLt
      have hRB : Cad2DBarrierAt (barPtr + BitVec.ofNat 64 sp.barrierIdx * (32 : BitVec 64))
          rb m := by
        rw [bv64_mul32_cf, hBidxN]; exact hArrB.2 sp.barrierIdx hBidxLt
      have hROffN := bv64_ofNat_toNat_cf hRB.1
      have hRLenN := bv64_ofNat_toNat_cf hRB.2.1
      sym =>
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have hNe : sp.hiSign ≠ -sp.loSign := fun hEq => by
              apply (by assumption : BitVec.ofInt 64 sp.hiSign ≠ -(BitVec.ofInt 64 sp.loSign))
              rw [bv64_neg_ofInt_cf]
              exact (bv64_ofInt_eq_iff_cf hSp.2.2.2.2.2.1 hNloR).mpr hEq
            exact fail6_iff_cf fun hOk => by
              rcases hOk.2.2.2.2 with ⟨_, _, _, _, _, _, hHi, _⟩; exact hNe hHi
        ftactic => apply wp_load64_cf hRB.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cf hRB.2.2.2.2.2.1
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h0 : rb.termLen = 0 := by
              have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 rb.termLen = 0)
              rwa [hRLenN] at hn
            exact fail6_iff_cf fun hOk => by
              rcases hOk.2.2.2.2 with ⟨_, h1, _⟩; have : 1 ≤ rb.termLen := h1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            exact fail6_iff_cf fun hOk => by
              rcases hOk.2.2.2.2 with ⟨_, _, h1, _⟩; have : rb.termLen ≤ cad2dMaxTerms := h1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            exact fail6_iff_cf fun hOk => by
              rcases hOk.2.2.2.2 with ⟨_, _, _, h1, _⟩; have : rb.termOff ≤ pool.length := h1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have hROffLe : rb.termOff ≤ pool.length := by omega
            have hRSubN : (BitVec.ofNat 64 pool.length - BitVec.ofNat 64 rb.termOff).toNat =
                pool.length - rb.termOff := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                  (by rw [hLenP, hROffN]; exact hROffLe)), hLenP, hROffN]
            exact fail6_iff_cf fun hOk => by
              rcases hOk.2.2.2.2 with ⟨_, _, _, _, h1, _⟩
              have : rb.termLen ≤ pool.length - rb.termOff := h1; omega
        ftactic =>
          have hHiEq : sp.hiSign = -sp.loSign := by
            have hBv : BitVec.ofInt 64 sp.hiSign = -(BitVec.ofInt 64 sp.loSign) := by assumption
            rw [bv64_neg_ofInt_cf] at hBv
            exact (bv64_ofInt_eq_iff_cf hSp.2.2.2.2.2.1 hNloR).mp hBv
          have hRTLpos : 1 ≤ rb.termLen := Classical.byContradiction fun h0 =>
            (by assumption : BitVec.ofNat 64 rb.termLen ≠ 0)
              (BitVec.eq_of_toNat_eq (by rw [hRLenN]; change rb.termLen = 0; omega))
          have hRTLle : rb.termLen ≤ cad2dMaxTerms := by omega
          have hROffLe : rb.termOff ≤ pool.length := by omega
          have hRSubN : (BitVec.ofNat 64 pool.length - BitVec.ofNat 64 rb.termOff).toNat =
              pool.length - rb.termOff := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                (by rw [hLenP, hROffN]; exact hROffLe)), hLenP, hROffN]
          have hRLenRem : rb.termLen ≤ pool.length - rb.termOff := by omega
          have hRSl := termArr_slice_cf hArrP hROffLe hRLenRem
          have hRPLo := bv64_pack_lo_cf rb.termLen hdr.scaleShift
            (by unfold cad2dMaxTerms at hRTLle; omega) (by unfold cad2dMaxShift at hShLe; omega)
          have hRPHi := bv64_pack_hi_cf rb.termLen hdr.scaleShift
            (by unfold cad2dMaxTerms at hRTLle; omega) (by unfold cad2dMaxShift at hShLe; omega)
          apply wp_call_of_spec; apply hCore
          dsimp only [vals, Arg.val, bqCad2dEvalBivIvCoreSpec]
          refine ⟨cad2dSliceTerms pool rb.termOff rb.termLen,
            by rw [hRSl.2]; exact hRPLo, hRSl.1, ?_⟩
          rw [hRPHi, hXsI, hY0I]
          have hEvLoR := evalRaw_in_i64_cf (cad2dSliceTerms pool rb.termOff rb.termLen)
            hdr.scaleShift hdr.xSample hdr.xSample sp.yLo sp.yLo
          sym =>
            fsteps_nogrp
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have hNe : cad2dEvalBivIvRaw (cad2dSliceTerms pool rb.termOff rb.termLen)
                    hdr.scaleShift hdr.xSample hdr.xSample sp.yLo sp.yLo ≠ sp.loSign :=
                  fun hEq => (by assumption : BitVec.ofInt 64 _ ≠ BitVec.ofInt 64 _)
                    ((bv64_ofInt_eq_iff_cf hEvLoR hSp.2.2.2.2.1).mpr hEq)
                exact fail6_iff_cf fun hOk => by
                  rcases hOk.2.2.2.2 with ⟨_, _, _, _, _, _, _, hLo, _⟩; exact hNe hLo
            ftactic =>
              have hEvLoOk : cad2dEvalBivIvRaw (cad2dSliceTerms pool rb.termOff rb.termLen)
                  hdr.scaleShift hdr.xSample hdr.xSample sp.yLo sp.yLo = sp.loSign :=
                (bv64_ofInt_eq_iff_cf hEvLoR hSp.2.2.2.2.1).mp (by assumption)
              apply wp_call_of_spec; apply hCore
              dsimp only [vals, Arg.val, bqCad2dEvalBivIvCoreSpec]
              refine ⟨cad2dSliceTerms pool rb.termOff rb.termLen,
                by rw [hRSl.2]; exact hRPLo, hRSl.1, ?_⟩
              rw [hRPHi, hXsI, hY1I]
              have hEvHiR := evalRaw_in_i64_cf (cad2dSliceTerms pool rb.termOff rb.termLen)
                hdr.scaleShift hdr.xSample hdr.xSample sp.yHi sp.yHi
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hNe : cad2dEvalBivIvRaw (cad2dSliceTerms pool rb.termOff rb.termLen)
                        hdr.scaleShift hdr.xSample hdr.xSample sp.yHi sp.yHi ≠ sp.hiSign :=
                      fun hEq => (by assumption : BitVec.ofInt 64 _ ≠ BitVec.ofInt 64 _)
                        ((bv64_ofInt_eq_iff_cf hEvHiR hSp.2.2.2.2.2.1).mpr hEq)
                    exact fail6_iff_cf fun hOk => by
                      rcases hOk.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, hHi, _⟩; exact hNe hHi
                ftactic =>
                  have hEvHiOk : cad2dEvalBivIvRaw (cad2dSliceTerms pool rb.termOff rb.termLen)
                      hdr.scaleShift hdr.xSample hdr.xSample sp.yHi sp.yHi = sp.hiSign :=
                    (bv64_ofInt_eq_iff_cf hEvHiR hSp.2.2.2.2.2.1).mp (by assumption)
                  floop_inv
                    (inv := fun (j, ()) ml =>
                      ml = m ∧ j.toNat ≤ barriers.length ∧
                      ∀ (k : Nat) (hk : k < barriers.length),
                        k < j.toNat → k ≠ sp.barrierIdx →
                        Cad2DOneBarrierNzOk pool (barriers[k]'hk) hdr sp)
                    (μ := fun (j, ()) => barriers.length - j.toNat)
                  · fjump
                    have h0N : (0 : BitVec 64).toNat = 0 := rfl
                    exact ⟨rfl, by rw [h0N]; omega, fun _ _ hk _ => by rw [h0N] at hk; omega⟩
                  · rename_i ihJ hjLe hPrevO
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hjLt : j.toNat < barriers.length := by omega
                          apply wp_join_group (ts := [])
                            (P := fun _ ml =>
                              ml = m ∧ (j.toNat ≠ sp.barrierIdx →
                                Cad2DOneBarrierNzOk pool (barriers[j.toNat]'hjLt) hdr sp))
                          · rintro _Js ⟨⟩ ml ⟨rfl, hJOk⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hj1 := bv64_add1_toNat_cf (x := j)
                                    (by unfold cad2dMaxBarriers at hBle; omega)
                                  rw [hj1]; omega
                              · ftactic =>
                                  have hj1 := bv64_add1_toNat_cf (x := j)
                                    (by unfold cad2dMaxBarriers at hBle; omega)
                                  refine ⟨rfl, by rw [hj1]; omega, fun k hk hkj hkne => ?_⟩
                                  rw [hj1] at hkj
                                  by_cases hke : k = j.toNat
                                  · subst hke; exact hJOk hkne
                                  · exact hPrevO k hk (by omega) hkne
                          · intro Js hJs
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hjNe : j.toNat ≠ sp.barrierIdx := fun hEq =>
                                    (by assumption : j ≠ BitVec.ofNat 64 sp.barrierIdx)
                                      (BitVec.eq_of_toNat_eq (by rw [hBidxN]; exact hEq))
                                  have hB := barArr_at_bv_cf hArrB j hjLt
                                  apply wp_call_of_spec; apply hBarNz
                                  dsimp only [vals, Arg.val, bqCad2dCheckOneBarrierNzSpec]
                                  refine ⟨pool, barriers[j.toNat]'hjLt, hdr, sp, rfl,
                                    hArrP, hB, hHdr, hSp, ?_⟩
                                  intro rb' hrb' hiffb
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact Or.inr rfl
                                    · ftactic =>
                                        exact fail6_iff_cf fun hOk => by
                                          rcases hOk.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, hO⟩
                                          have hJ := hO j.toNat hjLt hjNe
                                          exact (by assumption : rb' ≠ 1#64)
                                            (hiffb.mpr ⟨hJ.1, hJ.2.1, hShLe, hJ.2.2.1,
                                              hJ.2.2.2.1, hJ.2.2.2.2⟩)
                                    · ftactic =>
                                        exact ⟨rfl, fun _ => hiffb.mp (by assumption)⟩
                              · ftactic =>
                                  have hjEq : j.toNat = sp.barrierIdx := by
                                    have hn := congrArg BitVec.toNat
                                      (by assumption : j = BitVec.ofNat 64 sp.barrierIdx)
                                    rwa [hBidxN] at hn
                                  exact ⟨rfl, fun hne => absurd hjEq hne⟩
                      · ftactic => exact Or.inl rfl
                      · ftactic =>
                          have hjEq : j.toNat = barriers.length := by omega
                          exact ⟨fun _ => ⟨hPle, hShLe, hBle, hYlt, hBidxLt, hRTLpos, hRTLle,
                            hROffLe, hRLenRem, hLoOr, hHiEq, hEvLoOk, hEvHiOk,
                            fun k hk hkne => by
                              have hK := hPrevO k hk (by omega) hkne
                              exact ⟨hK.1, hK.2.1, hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2⟩⟩,
                            fun _ => rfl⟩

#assert_std3 bq_cad2d_check_root_span_wp

/-! ## 3b. `bq_cad2d_check_one_fiber_span_wp` (`13`) -/

public theorem bq_cad2d_check_one_fiber_span_wp (Γ : Env)
    (hBarNz : Γ.Has "bq_cad2d_check_one_barrier_nz" bqCad2dCheckOneBarrierNzSpec)
    (hRootSp : Γ.Has "bq_cad2d_check_root_span" bqCad2dCheckRootSpanSpec) :
    ∀ xs m Q X, bqCad2dCheckOneFiberSpanSpec xs m Q X →
      Func.wp Γ bq_cad2d_check_one_fiber_span.body xs m Q X := by
  dsimp [bq_cad2d_check_one_fiber_span]
  rintro ⟨poolPtr, nPoolBv, barPtr, nBarBv, hdrPtr, spPtr, ⟨⟩⟩ m Q X
    ⟨pool, barriers, hdr, sp, rfl, rfl, hArrP, hArrB, hHdr, hSp, hQ⟩
  have hLenP := bv64_ofNat_toNat_cf (n := pool.length) (by have := hArrP.1; omega)
  have hLenB := bv64_ofNat_toNat_cf (n := barriers.length) (by have := hArrB.1; omega)
  have hMaxP : (4096 : BitVec 64).toNat = cad2dMaxPool := rfl
  have hMaxB : (256 : BitVec 64).toNat = cad2dMaxBarriers := rfl
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hMaxT : (64 : BitVec 64).toNat = cad2dMaxTerms := rfl
  have hNegIv : (-(1073741824 : BitVec 64)).toInt = -cad2dMaxIv := by decide
  have hPosIv : (1073741824 : BitVec 64).toInt = cad2dMaxIv := by decide
  have h1R : cad2dInI64Range 1 := cad2dInI64Range_of_bounds_cf (by omega) (by omega)
  have hm1R : cad2dInI64Range (-1) := cad2dInI64Range_of_bounds_cf (by omega) (by omega)
  have hXsI := bv64_ofInt_toInt_cf hHdr.1
  have hYd0I := bv64_ofInt_toInt_cf hHdr.2.1
  have hYd1I := bv64_ofInt_toInt_cf hHdr.2.2.1
  have hShN := bv64_ofNat_toNat_cf hHdr.2.2.2.1
  have hY0I := bv64_ofInt_toInt_cf hSp.1
  have hY1I := bv64_ofInt_toInt_cf hSp.2.1
  have hKindN := bv64_ofNat_toNat_cf hSp.2.2.1
  unfold Func.wp bq_cad2d_check_one_fiber_span_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : pool.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 pool.length = 0)
          rwa [hLenP] at hn
        exact fail6_iff_cf fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cf fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : barriers.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 barriers.length = 0)
          rwa [hLenB] at hn
        exact fail6_iff_cf fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.1; omega
    ftactic =>
      have hPpos : 1 ≤ pool.length := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 pool.length ≠ 0)
          (BitVec.eq_of_toNat_eq (by rw [hLenP]; change pool.length = 0; omega))
      have hPle : pool.length ≤ cad2dMaxPool := by omega
      have hBpos : 1 ≤ barriers.length := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 barriers.length ≠ 0)
          (BitVec.eq_of_toNat_eq (by rw [hLenB]; change barriers.length = 0; omega))
      have hBle : barriers.length ≤ cad2dMaxBarriers := by omega
      sym =>
        ftactic => apply wp_load64_cf hHdr.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cf hHdr.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cf hHdr.2.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cf hHdr.2.2.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (BitVec.ofInt 64 hdr.xSample).slt (-(1073741824 : BitVec 64)) = true)
            rw [hXsI, hNegIv] at h
            exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (1073741824 : BitVec 64).slt (BitVec.ofInt 64 hdr.xSample) = true)
            rw [hXsI, hPosIv] at h
            exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (BitVec.ofInt 64 hdr.yDomLo).slt (-(1073741824 : BitVec 64)) = true)
            rw [hYd0I, hNegIv] at h
            exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := bv64_sle_true_cf (a := BitVec.ofInt 64 hdr.yDomHi)
              (b := BitVec.ofInt 64 hdr.yDomLo) (by assumption)
            rw [hYd0I, hYd1I] at h
            exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (1073741824 : BitVec 64).slt (BitVec.ofInt 64 hdr.yDomHi) = true)
            rw [hYd1I, hPosIv] at h
            exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.1; omega
        ftactic =>
          have hShLe : hdr.scaleShift ≤ cad2dMaxShift := by omega
          have hHdrB : -cad2dMaxIv ≤ hdr.xSample ∧ hdr.xSample ≤ cad2dMaxIv ∧
              -cad2dMaxIv ≤ hdr.yDomLo ∧ hdr.yDomLo < hdr.yDomHi ∧ hdr.yDomHi ≤ cad2dMaxIv := by
            have h1 := bv64_slt_false_cf (a := BitVec.ofInt 64 hdr.xSample)
              (b := -(1073741824 : BitVec 64)) (by assumption)
            have h2 := bv64_slt_false_cf (a := (1073741824 : BitVec 64))
              (b := BitVec.ofInt 64 hdr.xSample) (by assumption)
            have h3 := bv64_slt_false_cf (a := BitVec.ofInt 64 hdr.yDomLo)
              (b := -(1073741824 : BitVec 64)) (by assumption)
            have h4 := bv64_sle_false_cf (a := BitVec.ofInt 64 hdr.yDomHi)
              (b := BitVec.ofInt 64 hdr.yDomLo) (by assumption)
            have h5 := bv64_slt_false_cf (a := (1073741824 : BitVec 64))
              (b := BitVec.ofInt 64 hdr.yDomHi) (by assumption)
            rw [hXsI, hNegIv] at h1; rw [hXsI, hPosIv] at h2
            rw [hYd0I, hNegIv] at h3; rw [hYd0I, hYd1I] at h4; rw [hYd1I, hPosIv] at h5; omega
          sym =>
            ftactic => apply wp_load64_cf hSp.2.2.2.2.2.2.2.2.1
            fsteps_nogrp
            ftactic => apply wp_load64_cf hSp.2.2.2.2.2.2.2.2.2.1
            fsteps_nogrp
            ftactic => apply wp_load64_cf hSp.2.2.2.2.2.2.2.2.2.2.1
            fsteps_nogrp
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                  (BitVec.ofInt 64 sp.yLo).slt (BitVec.ofInt 64 hdr.yDomLo) = true)
                rw [hY0I, hYd0I] at h
                exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.2.1; omega
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have h := bv64_sle_true_cf (a := BitVec.ofInt 64 sp.yHi)
                  (b := BitVec.ofInt 64 sp.yLo) (by assumption)
                rw [hY0I, hY1I] at h
                exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.2.2.1; omega
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                  (BitVec.ofInt 64 hdr.yDomHi).slt (BitVec.ofInt 64 sp.yHi) = true)
                rw [hY1I, hYd1I] at h
                exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
            · ftactic =>
                have hSpB : hdr.yDomLo ≤ sp.yLo ∧ sp.yLo < sp.yHi ∧ sp.yHi ≤ hdr.yDomHi := by
                  have h1 := bv64_slt_false_cf (a := BitVec.ofInt 64 sp.yLo)
                    (b := BitVec.ofInt 64 hdr.yDomLo) (by assumption)
                  have h2 := bv64_sle_false_cf (a := BitVec.ofInt 64 sp.yHi)
                    (b := BitVec.ofInt 64 sp.yLo) (by assumption)
                  have h3 := bv64_slt_false_cf (a := BitVec.ofInt 64 hdr.yDomHi)
                    (b := BitVec.ofInt 64 sp.yHi) (by assumption)
                  rw [hY0I, hYd0I] at h1; rw [hY0I, hY1I] at h2; rw [hY1I, hYd1I] at h3; omega
                have hKind0 : sp.kind = cad2dSpanSector := by
                  have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 sp.kind = 0)
                  rwa [hKindN] at hn
                floop_inv
                  (inv := fun (j, ()) ml =>
                    ml = m ∧ j.toNat ≤ barriers.length ∧
                    ∀ (k : Nat) (hk : k < barriers.length), k < j.toNat →
                      Cad2DOneBarrierNzOk pool (barriers[k]'hk) hdr sp)
                  (μ := fun (j, ()) => barriers.length - j.toNat)
                · fjump
                  have h0N : (0 : BitVec 64).toNat = 0 := rfl
                  exact ⟨rfl, by rw [h0N]; omega, fun _ _ hk => by rw [h0N] at hk; omega⟩
                · rename_i ihJ hjLe hPrev
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjLt : j.toNat < barriers.length := by omega
                        have hB := barArr_at_bv_cf hArrB j hjLt
                        apply wp_call_of_spec; apply hBarNz
                        dsimp only [vals, Arg.val, bqCad2dCheckOneBarrierNzSpec]
                        refine ⟨pool, barriers[j.toNat]'hjLt, hdr, sp, rfl,
                          hArrP, hB, hHdr, hSp, ?_⟩
                        intro rb hrb hiffb
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              exact fail6_iff_cf fun hOk => by
                                rcases hOk.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, hA⟩ | ⟨hR, _⟩
                                · have hJ := hA j.toNat hjLt
                                  exact (by assumption : rb ≠ 1#64)
                                    (hiffb.mpr ⟨hJ.1, hJ.2.1, hShLe, hJ.2.2.1, hJ.2.2.2.1,
                                      hJ.2.2.2.2⟩)
                                · rw [hKind0] at hR; cases hR
                          · ftactic =>
                              have hj1 := bv64_add1_toNat_cf (x := j)
                                (by unfold cad2dMaxBarriers at hBle; omega)
                              rw [hj1]; omega
                          · ftactic =>
                              have hOkJ := hiffb.mp (by assumption)
                              have hj1 := bv64_add1_toNat_cf (x := j)
                                (by unfold cad2dMaxBarriers at hBle; omega)
                              refine ⟨rfl, by rw [hj1]; omega, fun k hk hkj => ?_⟩
                              rw [hj1] at hkj
                              by_cases hke : k = j.toNat
                              · subst hke; exact hOkJ
                              · exact hPrev k hk (by omega)
                    · ftactic => exact Or.inl rfl
                    · ftactic =>
                        have hjEq : j.toNat = barriers.length := by omega
                        exact ⟨fun _ => ⟨hPpos, hPle, hBpos, hBle, hShLe,
                          hHdrB.1, hHdrB.2.1, hHdrB.2.2.1, hHdrB.2.2.2.1, hHdrB.2.2.2.2,
                          hSpB.1, hSpB.2.1, hSpB.2.2,
                          Or.inl ⟨hKind0, fun k hk => by
                            have hK := hPrev k hk (by omega)
                            exact ⟨hK.1, hK.2.1, hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2⟩⟩⟩,
                          fun _ => rfl⟩
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have hNe0 : sp.kind ≠ cad2dSpanSector := fun h0 =>
                  (by assumption : BitVec.ofNat 64 sp.kind ≠ 0)
                    ((bv64_ofNat_eq_iff_cf hSp.2.2.1 (by decide)).mpr h0)
                have hNe1 : sp.kind ≠ cad2dSpanRoot := fun h1 =>
                  (by assumption : BitVec.ofNat 64 sp.kind ≠ 1)
                    ((bv64_ofNat_eq_iff_cf hSp.2.2.1 (by decide)).mpr h1)
                exact fail6_iff_cf fun hOk => by
                  rcases hOk.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨h0, _⟩ | ⟨h1, _⟩
                  · exact hNe0 h0
                  · exact hNe1 h1
            ftactic =>
              have hSpB : hdr.yDomLo ≤ sp.yLo ∧ sp.yLo < sp.yHi ∧ sp.yHi ≤ hdr.yDomHi := by
                have h1 := bv64_slt_false_cf (a := BitVec.ofInt 64 sp.yLo)
                  (b := BitVec.ofInt 64 hdr.yDomLo) (by assumption)
                have h2 := bv64_sle_false_cf (a := BitVec.ofInt 64 sp.yHi)
                  (b := BitVec.ofInt 64 sp.yLo) (by assumption)
                have h3 := bv64_slt_false_cf (a := BitVec.ofInt 64 hdr.yDomHi)
                  (b := BitVec.ofInt 64 sp.yHi) (by assumption)
                rw [hY0I, hYd0I] at h1; rw [hY0I, hY1I] at h2; rw [hY1I, hYd1I] at h3; omega
              have hKind1 : sp.kind = cad2dSpanRoot :=
                (bv64_ofNat_eq_iff_cf hSp.2.2.1 (by decide)).mp (by assumption)
              apply wp_call_of_spec; apply hRootSp
              dsimp only [vals, Arg.val, bqCad2dCheckRootSpanSpec]
              refine ⟨pool, barriers, hdr, sp, rfl, rfl, hArrP, hArrB, hHdr, hSp, ?_⟩
              intro rr hrr hiffr
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_cf fun hOk => by
                      rcases hOk.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨h0, _⟩ | ⟨_, hPay⟩
                      · rw [hKind1] at h0; cases h0
                      · exact (by assumption : rr ≠ 1#64)
                          (hiffr.mpr ⟨hPle, hShLe, hBle, hSpB.2.1, hPay⟩)
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hROk := hiffr.mp (by assumption)
                    exact ⟨fun _ => ⟨hPpos, hPle, hBpos, hBle, hShLe,
                      hHdrB.1, hHdrB.2.1, hHdrB.2.2.1, hHdrB.2.2.2.1, hHdrB.2.2.2.2,
                      hSpB.1, hSpB.2.1, hSpB.2.2, Or.inr ⟨hKind1, hROk.2.2.2.2⟩⟩, fun _ => rfl⟩

#assert_std3 bq_cad2d_check_one_fiber_span_wp

/-! ## 4. `bq_cad2d_check_fiber_lift_wp` (`14`) -/

public theorem bq_cad2d_check_fiber_lift_wp (Γ : Env)
    (hOne : Γ.Has "bq_cad2d_check_one_fiber_span" bqCad2dCheckOneFiberSpanSpec) :
    ∀ xs m Q X, bqCad2dCheckFiberLiftSpec xs m Q X →
      Func.wp Γ bq_cad2d_check_fiber_lift.body xs m Q X := by
  dsimp [bq_cad2d_check_fiber_lift]
  rintro ⟨poolPtr, nPoolBv, barPtr, nBarBv, hdrPtr, spansPtr, ⟨⟩⟩ m Q X
    ⟨pool, barriers, hdr, spans, rfl, rfl, hNspEq, hArrP, hArrB, hHdr, hArrS, hQ⟩
  have hLenP := bv64_ofNat_toNat_cf (n := pool.length) (by have := hArrP.1; omega)
  have hLenB := bv64_ofNat_toNat_cf (n := barriers.length) (by have := hArrB.1; omega)
  have hMaxP : (4096 : BitVec 64).toNat = cad2dMaxPool := rfl
  have hMaxB : (256 : BitVec 64).toNat = cad2dMaxBarriers := rfl
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hMaxSp : (256 : BitVec 64).toNat = cad2dMaxSpans := rfl
  have hNegIv : (-(1073741824 : BitVec 64)).toInt = -cad2dMaxIv := by decide
  have hPosIv : (1073741824 : BitVec 64).toInt = cad2dMaxIv := by decide
  have hXsI := bv64_ofInt_toInt_cf hHdr.1
  have hYd0I := bv64_ofInt_toInt_cf hHdr.2.1
  have hYd1I := bv64_ofInt_toInt_cf hHdr.2.2.1
  have hShN := bv64_ofNat_toNat_cf hHdr.2.2.2.1
  have hNspN := bv64_ofNat_toNat_cf hHdr.2.2.2.2.1
  have hExpN := bv64_ofNat_toNat_cf hHdr.2.2.2.2.2.1
  unfold Func.wp bq_cad2d_check_fiber_lift_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : pool.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 pool.length = 0)
          rwa [hLenP] at hn
        exact fail6_iff_cf fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cf fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : barriers.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 barriers.length = 0)
          rwa [hLenB] at hn
        exact fail6_iff_cf fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.1; omega
    ftactic =>
      have hPpos : 1 ≤ pool.length := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 pool.length ≠ 0)
          (BitVec.eq_of_toNat_eq (by rw [hLenP]; change pool.length = 0; omega))
      have hPle : pool.length ≤ cad2dMaxPool := by omega
      have hBpos : 1 ≤ barriers.length := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 barriers.length ≠ 0)
          (BitVec.eq_of_toNat_eq (by rw [hLenB]; change barriers.length = 0; omega))
      have hBle : barriers.length ≤ cad2dMaxBarriers := by omega
      sym =>
        ftactic => apply wp_load64_cf hHdr.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cf hHdr.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cf hHdr.2.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cf hHdr.2.2.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cf hHdr.2.2.2.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cf hHdr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h0 : hdr.nSpans = 0 := by
              have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 hdr.nSpans = 0)
              rwa [hNspN] at hn
            exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (BitVec.ofInt 64 hdr.xSample).slt (-(1073741824 : BitVec 64)) = true)
            rw [hXsI, hNegIv] at h
            exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (1073741824 : BitVec 64).slt (BitVec.ofInt 64 hdr.xSample) = true)
            rw [hXsI, hPosIv] at h
            exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (BitVec.ofInt 64 hdr.yDomLo).slt (-(1073741824 : BitVec 64)) = true)
            rw [hYd0I, hNegIv] at h
            exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := bv64_sle_true_cf (a := BitVec.ofInt 64 hdr.yDomHi)
              (b := BitVec.ofInt 64 hdr.yDomLo) (by assumption)
            rw [hYd0I, hYd1I] at h
            exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (1073741824 : BitVec 64).slt (BitVec.ofInt 64 hdr.yDomHi) = true)
            rw [hYd1I, hPosIv] at h
            exact fail6_iff_cf fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
        ftactic =>
          have hShLe : hdr.scaleShift ≤ cad2dMaxShift := by omega
          have hSpPos : 1 ≤ spans.length := Classical.byContradiction fun h0 =>
            (by assumption : BitVec.ofNat 64 hdr.nSpans ≠ 0)
              (BitVec.eq_of_toNat_eq (by rw [hNspN]; change hdr.nSpans = 0; omega))
          have hSpLe : spans.length ≤ cad2dMaxSpans := by omega
          have hHdrB : -cad2dMaxIv ≤ hdr.xSample ∧ hdr.xSample ≤ cad2dMaxIv ∧
              -cad2dMaxIv ≤ hdr.yDomLo ∧ hdr.yDomLo < hdr.yDomHi ∧ hdr.yDomHi ≤ cad2dMaxIv := by
            have h1 := bv64_slt_false_cf (a := BitVec.ofInt 64 hdr.xSample)
              (b := -(1073741824 : BitVec 64)) (by assumption)
            have h2 := bv64_slt_false_cf (a := (1073741824 : BitVec 64))
              (b := BitVec.ofInt 64 hdr.xSample) (by assumption)
            have h3 := bv64_slt_false_cf (a := BitVec.ofInt 64 hdr.yDomLo)
              (b := -(1073741824 : BitVec 64)) (by assumption)
            have h4 := bv64_sle_false_cf (a := BitVec.ofInt 64 hdr.yDomHi)
              (b := BitVec.ofInt 64 hdr.yDomLo) (by assumption)
            have h5 := bv64_slt_false_cf (a := (1073741824 : BitVec 64))
              (b := BitVec.ofInt 64 hdr.yDomHi) (by assumption)
            rw [hXsI, hNegIv] at h1; rw [hXsI, hPosIv] at h2
            rw [hYd0I, hNegIv] at h3; rw [hYd0I, hYd1I] at h4; rw [hYd1I, hPosIv] at h5; omega
          floop_inv
            (inv := fun (curY, prevRoot, rootCnt, i, ()) ml =>
              ml = m ∧ i.toNat ≤ spans.length ∧
              (i.toNat = 0 → curY = BitVec.ofInt 64 hdr.yDomLo ∧ prevRoot = 1#64) ∧
              (∀ hi0 : 0 < i.toNat, ∀ him : i.toNat - 1 < spans.length,
                curY = BitVec.ofInt 64 (spans[i.toNat - 1]'him).yHi ∧
                (prevRoot = 1#64 ↔ (spans[i.toNat - 1]'him).kind = cad2dSpanRoot) ∧
                (prevRoot = 0#64 ∨ prevRoot = 1#64)) ∧
              (∀ hi0 : 0 < i.toNat, ∀ h0 : 0 < spans.length,
                (spans[0]'h0).yLo = hdr.yDomLo ∧ (spans[0]'h0).kind = cad2dSpanSector) ∧
              rootCnt.toNat = cad2dCountFiberRoots (spans.take i.toNat) ∧
              (∀ (k : Nat) (hk : k < spans.length), k < i.toNat →
                Cad2DOneFiberSpanOk pool barriers hdr (spans[k]'hk)) ∧
              (∀ (k : Nat) (hk0 : k < spans.length) (hk1 : k + 1 < spans.length),
                k + 1 < i.toNat →
                (spans[k]'hk0).yHi = (spans[k + 1]'hk1).yLo ∧
                ¬ ((spans[k]'hk0).kind = cad2dSpanRoot ∧
                   (spans[k + 1]'hk1).kind = cad2dSpanRoot)))
            (μ := fun (_, _, _, i, ()) => spans.length - i.toNat)
          · fjump
            have h0N : (0 : BitVec 64).toNat = 0 := rfl
            exact ⟨rfl, by rw [h0N]; omega, fun _ => ⟨rfl, rfl⟩,
              fun h0 => by rw [h0N] at h0; omega, fun h0 => by rw [h0N] at h0; omega,
              by rw [h0N]; rfl, fun _ _ hk => by rw [h0N] at hk; omega,
              fun _ _ _ hk => by rw [h0N] at hk; omega⟩
          · rename_i ih hiLe hInit0 hPrevSt hFirstOk hRootCnt hPrevEach hPrevAdj
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hiLt : i.toNat < spans.length := by omega
                  let sp := spans[i.toNat]'hiLt
                  have hS : Cad2DFiberSpanAt (spansPtr + i * (64 : BitVec 64)) sp m :=
                    spanArr_at_bv_cf hArrS i hiLt
                  have hY0I := bv64_ofInt_toInt_cf hS.1
                  have hY1I := bv64_ofInt_toInt_cf hS.2.1
                  sym =>
                    ftactic => apply wp_load64_cf hS.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load64_cf hS.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load64_cf hS.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_cf fun hOk => by
                          by_cases h0 : 0 < i.toNat
                          · have hEq := (hPrevSt h0 (by omega)).1
                            have hAdj := (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (i.toNat - 1)
                              (by omega) (by omega)).1
                            have hIdx : i.toNat - 1 + 1 = i.toNat := by omega
                            simp only [hIdx] at hAdj
                            apply (by assumption : BitVec.ofInt 64 sp.yLo ≠ curY)
                            rw [hEq]; congr 1; exact hAdj.symm
                          · have hi0 : i.toNat = 0 := by omega
                            have hEq := (hInit0 hi0).1
                            have hF := (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSpPos).1
                            apply (by assumption : BitVec.ofInt 64 sp.yLo ≠ curY)
                            rw [hEq]; congr 1; dsimp [sp]; simp only [hi0]; exact hF
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have h := bv64_sle_true_cf (a := BitVec.ofInt 64 sp.yHi)
                          (b := BitVec.ofInt 64 sp.yLo) (by assumption)
                        rw [hY0I, hY1I] at h
                        exact fail6_iff_cf fun hOk => by
                          have hSpOk := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i.toNat hiLt
                          have h1 : sp.yLo < sp.yHi := hSpOk.2.2.2.2.2.2.2.2.2.2.2.1
                          omega
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                          (BitVec.ofInt 64 hdr.yDomHi).slt (BitVec.ofInt 64 sp.yHi) = true)
                        rw [hY1I, hYd1I] at h
                        exact fail6_iff_cf fun hOk => by
                          have hSpOk := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i.toNat hiLt
                          have h1 : sp.yHi ≤ hdr.yDomHi := hSpOk.2.2.2.2.2.2.2.2.2.2.2.2.1
                          omega
                    ftactic =>
                      have hYLoMatch :
                          (i.toNat = 0 → sp.yLo = hdr.yDomLo) ∧
                          (∀ h0 : 0 < i.toNat,
                            (spans[i.toNat - 1]'(by omega)).yHi = sp.yLo) := by
                        have hEqBv : BitVec.ofInt 64 sp.yLo = curY := by assumption
                        constructor
                        · intro hi0
                          rw [(hInit0 hi0).1] at hEqBv
                          exact (bv64_ofInt_eq_iff_cf hS.1 hHdr.2.1).mp hEqBv
                        · intro h0
                          have hSprev := hArrS.2 (i.toNat - 1) (by omega)
                          rw [(hPrevSt h0 (by omega)).1] at hEqBv
                          exact ((bv64_ofInt_eq_iff_cf hS.1 hSprev.2.1).mp hEqBv).symm
                      apply wp_join_group (ts := [i64, i64])
                        (P := fun (pr', rc', ()) ml =>
                          ml = m ∧ (pr' = 1#64 ↔ sp.kind = cad2dSpanRoot) ∧
                          (pr' = 0#64 ∨ pr' = 1#64) ∧
                          (i.toNat = 0 → sp.kind = cad2dSpanSector) ∧
                          (∀ h0 : 0 < i.toNat,
                            ¬ ((spans[i.toNat - 1]'(by omega)).kind = cad2dSpanRoot ∧
                               sp.kind = cad2dSpanRoot)) ∧
                          rc'.toNat = cad2dCountFiberRoots (spans.take (i.toNat + 1)))
                      · rintro _Jr ⟨pr', rc', ⟨⟩⟩ ml
                          ⟨rfl, hPrIff, hPr01, hFirstSec, hNoAdjR, hRcNext⟩
                        dsimp only [Blocks.get]
                        apply wp_call_of_spec; apply hOne
                        dsimp only [vals, Arg.val, bqCad2dCheckOneFiberSpanSpec]
                        refine ⟨pool, barriers, hdr, sp, rfl, rfl, hArrP, hArrB, hHdr, hS, ?_⟩
                        intro r1 hr1 hiff1
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              exact fail6_iff_cf fun hOk =>
                                (by assumption : r1 ≠ 1#64)
                                  (hiff1.mpr (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i.toNat hiLt))
                          · ftactic =>
                              have hi1 := bv64_add1_toNat_cf (x := i)
                                (by unfold cad2dMaxSpans at hSpLe; omega)
                              rw [hi1]; omega
                          · ftactic =>
                              have hOneOk := hiff1.mp (by assumption)
                              have hi1 := bv64_add1_toNat_cf (x := i)
                                (by unfold cad2dMaxSpans at hSpLe; omega)
                              refine ⟨rfl, by rw [hi1]; omega, fun h0 => by rw [hi1] at h0; omega,
                                fun _ him => ?_, fun _ h0 => ?_, by rw [hi1]; exact hRcNext,
                                fun k hk hki => ?_, fun k hk0 hk1 hki => ?_⟩
                              · have hSub : (i + (1 : BitVec 64)).toNat - 1 = i.toNat := by
                                  rw [hi1]; omega
                                simp only [hSub]; exact ⟨rfl, hPrIff, hPr01⟩
                              · by_cases hi0 : i.toNat = 0
                                · exact ⟨by
                                    have h1 := hYLoMatch.1 hi0
                                    dsimp [sp] at h1; simp only [hi0] at h1; exact h1,
                                    by
                                    have h2 := hFirstSec hi0
                                    dsimp [sp] at h2; simp only [hi0] at h2; exact h2⟩
                                · exact hFirstOk (by omega) h0
                              · rw [hi1] at hki
                                by_cases hke : k = i.toNat
                                · subst hke; exact hOneOk
                                · exact hPrevEach k hk (by omega)
                              · rw [hi1] at hki
                                by_cases hke : k + 1 = i.toNat
                                · have h1 := hYLoMatch.2 (by omega)
                                  have h2 := hNoAdjR (by omega)
                                  dsimp [sp] at h1 h2
                                  simp only [← hke] at h1 h2; exact ⟨h1, h2⟩
                                · exact hPrevAdj k hk0 hk1 (by omega)
                      · intro Jr hJr
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hK1 : sp.kind = cad2dSpanRoot :=
                                (bv64_ofNat_eq_iff_cf hS.2.2.1 (by decide)).mp (by assumption)
                              exact fail6_iff_cf fun hOk => by
                                by_cases h0 : 0 < i.toNat
                                · have hP1 : prevRoot = 1#64 := by
                                    rcases (hPrevSt h0 (by omega)).2.2 with h | h
                                    · exact absurd h (by assumption)
                                    · exact h
                                  have hPR := (hPrevSt h0 (by omega)).2.1.mp hP1
                                  have hAdj := (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (i.toNat - 1)
                                    (by omega) (by omega)).2
                                  have hIdx : i.toNat - 1 + 1 = i.toNat := by omega
                                  simp only [hIdx] at hAdj; exact hAdj ⟨hPR, hK1⟩
                                · have hi0 : i.toNat = 0 := by omega
                                  have hF := (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSpPos).2
                                  dsimp [sp] at hK1; simp only [hi0] at hK1
                                  rw [hF] at hK1; cases hK1
                          · ftactic =>
                              have hK1 : sp.kind = cad2dSpanRoot :=
                                (bv64_ofNat_eq_iff_cf hS.2.2.1 (by decide)).mp (by assumption)
                              have hP0 : prevRoot = 0#64 := by assumption
                              have hiPos : 0 < i.toNat := Classical.byContradiction fun h0 => by
                                have h1 := (hInit0 (by omega)).2; rw [hP0] at h1; cases h1
                              have hPrevNR : (spans[i.toNat - 1]'(by omega)).kind ≠ cad2dSpanRoot :=
                                fun hR => by
                                  have h1 := (hPrevSt hiPos (by omega)).2.1.mpr hR
                                  rw [hP0] at h1; cases h1
                              have hRcBound : rootCnt.toNat ≤ i.toNat := by
                                rw [hRootCnt]; unfold cad2dCountFiberRoots
                                have h1 := List.length_filter_le
                                  (fun s : Cad2DFiberSpanModel => s.kind == cad2dSpanRoot)
                                  (spans.take i.toNat)
                                have h2 := List.length_take_le i.toNat spans
                                omega
                              have hRc1 := bv64_add1_toNat_cf (x := rootCnt)
                                (by unfold cad2dMaxSpans at hSpLe; omega)
                              refine ⟨rfl, ⟨fun _ => hK1, fun _ => rfl⟩, Or.inr rfl,
                                fun hi0 => by omega, fun _ ⟨hR, _⟩ => hPrevNR hR, ?_⟩
                              rw [hRc1, hRootCnt, countFiberRoots_take_succ_cf spans i.toNat hiLt]
                              have hK1' : (spans[i.toNat]'hiLt).kind = cad2dSpanRoot := hK1
                              simp [hK1']
                          · ftactic =>
                              have hK0 : sp.kind = cad2dSpanSector :=
                                (bv64_ofNat_eq_iff_cf hS.2.2.1 (by decide)).mp (by assumption)
                              refine ⟨rfl,
                                ⟨fun h => (by cases h), fun h => (by rw [hK0] at h; cases h)⟩,
                                Or.inl rfl, fun _ => hK0,
                                fun _ ⟨_, hR⟩ => (by rw [hK0] at hR; cases hR), ?_⟩
                              rw [hRootCnt, countFiberRoots_take_succ_cf spans i.toNat hiLt]
                              have hK0' : (spans[i.toNat]'hiLt).kind ≠ cad2dSpanRoot := by
                                change sp.kind ≠ cad2dSpanRoot; rw [hK0]; decide
                              simp [hK0']
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hNe1 : sp.kind ≠ cad2dSpanRoot := fun h1 =>
                                (by assumption : BitVec.ofNat 64 sp.kind ≠ 1)
                                  ((bv64_ofNat_eq_iff_cf hS.2.2.1 (by decide)).mpr h1)
                              have hNe0 : sp.kind ≠ cad2dSpanSector := fun h0 =>
                                (by assumption : BitVec.ofNat 64 sp.kind ≠ 0)
                                  ((bv64_ofNat_eq_iff_cf hS.2.2.1 (by decide)).mpr h0)
                              exact fail6_iff_cf fun hOk => by
                                rcases (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                    i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2 with
                                    ⟨h0, _⟩ | ⟨h1, _⟩
                                · exact hNe0 h0
                                · exact hNe1 h1
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hiEq : i.toNat = spans.length := by omega
                  have hLastLt : spans.length - 1 < spans.length :=
                    Nat.sub_lt hSpPos Nat.zero_lt_one
                  have hLastCur : curY = BitVec.ofInt 64 (spans[spans.length - 1]'hLastLt).yHi := by
                    have h := (hPrevSt (by omega) (by omega)).1; simp only [hiEq] at h; exact h
                  exact fail6_iff_cf fun hOk => by
                    apply (by assumption : curY ≠ BitVec.ofInt 64 hdr.yDomHi)
                    rw [hLastCur]; congr 1
                    exact (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSpPos).1
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hiEq : i.toNat = spans.length := by omega
                  have hLastLt : spans.length - 1 < spans.length :=
                    Nat.sub_lt hSpPos Nat.zero_lt_one
                  have hP1 : prevRoot = 1#64 := by
                    rcases (hPrevSt (by omega) (by omega)).2.2 with h | h
                    · exact absurd h (by assumption)
                    · exact h
                  have hLR : (spans[spans.length - 1]'hLastLt).kind = cad2dSpanRoot := by
                    have h := (hPrevSt (by omega) (by omega)).2.1.mp hP1
                    simp only [hiEq] at h; exact h
                  exact fail6_iff_cf fun hOk => by
                    have hLS := (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSpPos).2
                    rw [hLS] at hLR; cases hLR
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hiEq : i.toNat = spans.length := by omega
                  rw [hiEq, List.take_length] at hRootCnt
                  exact fail6_iff_cf fun hOk => by
                    apply (by assumption : rootCnt ≠ BitVec.ofNat 64 hdr.expectedRoots)
                    apply BitVec.eq_of_toNat_eq
                    rw [hRootCnt, hExpN]; exact hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              · ftactic => exact Or.inl rfl
              · ftactic =>
                  have hiEq : i.toNat = spans.length := by omega
                  have hLastLt : spans.length - 1 < spans.length :=
                    Nat.sub_lt hSpPos Nat.zero_lt_one
                  have hLastCur : curY = BitVec.ofInt 64 (spans[spans.length - 1]'hLastLt).yHi := by
                    have h := (hPrevSt (by omega) (by omega)).1; simp only [hiEq] at h; exact h
                  have hSlast := hArrS.2 (spans.length - 1) hLastLt
                  have hLastYHi : (spans[spans.length - 1]'hLastLt).yHi = hdr.yDomHi := by
                    have hBv : curY = BitVec.ofInt 64 hdr.yDomHi := by assumption
                    rw [hLastCur] at hBv
                    exact (bv64_ofInt_eq_iff_cf hSlast.2.1 hHdr.2.2.1).mp hBv
                  have hLastSec : (spans[spans.length - 1]'hLastLt).kind = cad2dSpanSector := by
                    have hP0 : prevRoot = 0#64 := by assumption
                    have hNR : (spans[spans.length - 1]'hLastLt).kind ≠ cad2dSpanRoot :=
                      fun hR => by
                        have h1 := (hPrevSt (by omega) (by omega)).2.1.mpr
                          (by simpa [hiEq] using hR)
                        rw [hP0] at h1; cases h1
                    rcases (hPrevEach (spans.length - 1) hLastLt
                        (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨h0, _⟩ | ⟨h1, _⟩
                    · exact h0
                    · exact absurd h1 hNR
                  have hRcEq : cad2dCountFiberRoots spans = hdr.expectedRoots := by
                    have hBv : rootCnt = BitVec.ofNat 64 hdr.expectedRoots := by assumption
                    have hn := congrArg BitVec.toNat hBv
                    rw [hRootCnt, hiEq, List.take_length, hExpN] at hn; exact hn
                  exact ⟨fun _ => ⟨hPpos, hPle, hBpos, hBle, hShLe, hSpPos, hSpLe, hNspEq,
                    hHdrB.1, hHdrB.2.1, hHdrB.2.2.1, hHdrB.2.2.2.1, hHdrB.2.2.2.2,
                    fun h0 => hFirstOk (by omega) h0,
                    fun _ => ⟨hLastYHi, hLastSec⟩,
                    fun k hk => hPrevEach k hk (by omega),
                    fun k hk0 hk1 => hPrevAdj k hk0 hk1 (by omega),
                    hRcEq⟩, fun _ => rfl⟩

#assert_std3 bq_cad2d_check_fiber_lift_wp

end LeanQbe.T.Examples.BRep.Query.Proofs
