/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arf
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Proofs.ArfMath
public import LeanQbe.T.Examples.Flint.Proofs.ArfCore
public import LeanQbe.T.Examples.Flint.Proofs.ArfConv
public import LeanQbe.T.Examples.Flint.Proofs.Mag
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
public import LeanQbe.T.Std.BigNum.Proofs.BigRatProofs
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# FrameCalc WP Proofs for FLINT / Arb `arf` Ops (`28`–`32`) & `flintArfMod_ok` (`ArfOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `28`–`32` of `Flint/Src/Arf.lean` and closed whole-module soundness:
* Rigorous error-bounded arithmetic: `arf_sub_err`, `arf_mul_err`, `arf_div_err`,
  `arf_set_fmpq_err`, `arf_sqrt_err` (reusing `ArfCore` `1`–`20` and `ArfConv` `21`–`27`)
* Closed `106`-function module certificate: `flintArfMod_ok : ModuleOk flintArfEnv flintArfMod`
  (`44` `Std.BigNum` + `30` `Mag` + `32` `Arf`, `0` externs, `0` exits, acyclic, `#assert_std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

theorem arf_get_mag_lower_wp (Γ : Env)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hTop64 : Γ.Has "arf_bi_top64" arfBiTop64Spec) :
    ∀ xs m Q X, arfGetMagLowerSpec xs m Q X → Func.wp Γ arf_get_mag_lower.body xs m Q X := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_get_mag_lower, arf_get_mag_lower_body]
  obtain ⟨xm, xe, xsp, hwfX, hld0, hld1, hld2, hdrop⟩ := arfAt_load_triple
    (by framecalc using hm : (ArfAt st x vx ⋆ (BiPool.At pool st ⋆ MagSlot res ⋆ R)) m)
  clear hdrop
  wp_unfold
  refine ⟨xsp, hld2, ?_⟩
  fbranch hnan hnnan
  · have hvn := (arfWord_wf_nan_iff hwfX).mp hnan; subst hvn
    fcall! hMagZero; wp_unfold; exact hQ (some 0) _ (magLe_none _) (by framecalc)
  refine ⟨xsp, hld2, ?_⟩
  fbranch hnf hf
  · have hopt : vx.absMagOpt = none := by
      cases vx with
      | finite _ => exact absurd hwfX.1 hnf
      | posInf => rfl
      | negInf => rfl
      | nan => rfl
    fcall! hMagInf; wp_unfold; exact hQ none _ (by rw [hopt]; trivial) (by framecalc)
  obtain ⟨q, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hf
  obtain ⟨_, z, hden, _, helo, hehi, rfl⟩ := hwfX
  refine ⟨xm, hld0, ?_⟩
  fbranch hm1 hmNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hm1
    fcall! hMagZero; wp_unfold
    refine hQ (some 0) _ ?_ (by framecalc)
    rw [hz0, dyadicVal_zero_mant]; exact Rat.le_refl
  have hzNe : z ≠ 0 := fun h0 => hmNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hnaMax := BigInt.Denotes.biLimbs_lt_max hden
  have hblLt : natBitLen z.natAbs < 2 ^ 34 := by
    have := natBitLen_le_64_mul_biLimbs z; unfold biMaxLimbs at hnaMax; omega
  have hblPos : 1 ≤ natBitLen z.natAbs := natBitLen_pos (Int.natAbs_pos.mpr hzNe)
  refine ⟨xm, hld0, ?_⟩; fcall! hBitlen
  refine ⟨xm, hld0, ?_⟩; fcall! hTop64
  rename_i top sticky _ htopNz
  obtain ⟨h63, _, hsm, hbg⟩ := htopNz hzNe
  obtain ⟨hmLo, hmHi, hleAbs, _, _⟩ := arf_top30_mag_bounds hzNe xe.toInt h63 hsm hbg
  refine ⟨xe, hld1, ?_⟩
  have hmBvN : (top >>> (34 : Nat)).toNat = top.toNat / 2 ^ 34 := bv64_shr_toNat_eq top 34
  have hblI : (BitVec.ofNat 64 (natBitLen z.natAbs)).toInt = (natBitLen z.natAbs : Int) :=
    bv64_toInt_ofNat_small (by omega)
  have heI : (xe + BitVec.ofNat 64 (natBitLen z.natAbs)).toInt =
      xe.toInt + (natBitLen z.natAbs : Int) := by
    rw [bv64_toInt_add_small (a := xe) (c := BitVec.ofNat 64 (natBitLen z.natAbs))
      (by rw [hblI]; unfold arfExpBound at *; omega)
      (by rw [hblI]; unfold arfExpBound at *; omega), hblI]
  fbranch heLt heGeMin
  · fcall! hMagZero; wp_unfold
    exact hQ (some 0) _ Rat.abs_nonneg (by framecalc)
  have heLo : -magExpBound ≤ (xe + BitVec.ofNat 64 (natBitLen z.natAbs)).toInt := by
    rw [bv64_val_neg_bound_toInt] at heGeMin; exact heGeMin
  fbranch heGt heLeMax
  · rw [heI] at heGt
    obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair_kit (1073741823 : BitVec 64)
      (288230376151711744 : BitVec 64) magLimbMax_wf_overflow
      (by framecalc using hm : (MagSlot res ⋆ (BiPool.At pool st ⋆ ArfAt st x _ ⋆ R)) m)
    wp_unfold
    refine ⟨hok0, hok1, hQ _ _ ?_ (by framecalc using hm')⟩
    rw [magLimbMax_val_overflow]; simp only [ArfVal.absMagOpt, magLe]
    have h1 := magVal_lt_of_exp_lt (xm := magLimbTop - 1) (ym := top.toNat / 2 ^ 34)
      (xe := magExpBound) (ye := xe.toInt + (natBitLen z.natAbs : Int))
      (by unfold magLimbTop; omega) hmLo heGt
    exact Rat.le_trans (Rat.le_of_lt h1) hleAbs
  · have heHi' : (xe + BitVec.ofNat 64 (natBitLen z.natAbs)).toInt ≤ magExpBound := heLeMax
    obtain ⟨hwfM, hvalM⟩ := magWord_wf_val_of_norm (man := top >>> (34 : Nat))
      (exp := xe + BitVec.ofNat 64 (natBitLen z.natAbs))
      (by rw [hmBvN]; exact hmLo) (by rw [hmBvN]; exact hmHi) heLo heHi'
    obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair_kit (top >>> (34 : Nat))
      (xe + BitVec.ofNat 64 (natBitLen z.natAbs)) hwfM
      (by framecalc using hm : (MagSlot res ⋆ (BiPool.At pool st ⋆ ArfAt st x _ ⋆ R)) m)
    wp_unfold
    refine ⟨hok0, hok1, hQ _ _ ?_ (by framecalc using hm')⟩
    rw [hvalM, hmBvN, heI]; exact hleAbs

theorem arf_get_si_floor_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShr : Γ.Has "arf_bi_shr_rnd" arfBiShrRndSpec) :
    ∀ xs m Q X, arfGetSiFloorSpec xs m Q X → Func.wp Γ arf_get_si_floor.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, vx, bx, R, hwf, hbx, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, arf_get_si_floor, arf_get_si_floor_body]
  obtain ⟨xm, xe, xsp, hwfX, hld0, hld1, hld2, hdrop⟩ := arfAt_load_triple
    (by framecalc using hm : (ArfAt st x vx ⋆ (BiPool.At pool st ⋆ R)) m)
  clear hdrop
  wp_unfold
  refine ⟨xsp, hld2, ?_⟩
  fbranch hnan _h
  · have hvn := (arfWord_wf_nan_iff hwfX).mp hnan; subst hvn
    exact hQ _ st m hwf (PoolState.Extends.refl st) (by omega) (fun _ h => nomatch h) hm
  refine ⟨xsp, hld2, ?_⟩
  fbranch hpi _h
  · cases vx with
    | posInf =>
      exact hQ _ st m hwf (PoolState.Extends.refl st) (by omega) (fun _ h => nomatch h) hm
    | finite _ => exact absurd (hpi.symm.trans hwfX.1) (by decide)
    | negInf => exact absurd (hpi.symm.trans hwfX.1) (by decide)
    | nan => exact absurd (hpi.symm.trans hwfX.1) (by decide)
  refine ⟨xsp, hld2, ?_⟩
  fbranch hni _h
  · cases vx with
    | negInf =>
      exact hQ _ st m hwf (PoolState.Extends.refl st) (by omega) (fun _ h => nomatch h) hm
    | finite _ => exact absurd (hni.symm.trans hwfX.1) (by decide)
    | posInf => exact absurd (hni.symm.trans hwfX.1) (by decide)
    | nan => exact absurd (hni.symm.trans hwfX.1) (by decide)
  obtain ⟨q, rfl⟩ : ∃ q, vx = .finite q := by
    cases vx with
    | finite q => exact ⟨q, rfl⟩
    | posInf => exact absurd hwfX.1 ‹_›
    | negInf => exact absurd hwfX.1 ‹_›
    | nan => exact absurd hwfX.1 ‹_›
  obtain ⟨_, z, hden, _, helo, hehi, rfl⟩ := hwfX
  refine ⟨xm, hld0, ?_⟩
  fbranch hx0 hxNz
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hx0
    refine hQ _ st m hwf (PoolState.Extends.refl st) (by omega) (fun q' hq _ _ => ?_) hm
    cases hq; rw [hz0, dyadicVal_zero_mant]; decide
  have hzNe : z ≠ 0 := fun h0 => hxNz ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hblz : biLimbs z ≤ bx := arfLimbsLe_extract hbx hld0 hden
  have hnaMax := BigInt.Denotes.biLimbs_lt_max hden
  have hblLt : natBitLen z.natAbs < 2 ^ 34 := by
    have := natBitLen_le_64_mul_biLimbs z; unfold biMaxLimbs at hnaMax; omega
  have hblI : (BitVec.ofNat 64 (natBitLen z.natAbs)).toInt = (natBitLen z.natAbs : Int) :=
    bv64_toInt_ofNat_small (by omega)
  have hmeI : (xe + BitVec.ofNat 64 (natBitLen z.natAbs)).toInt =
      xe.toInt + (natBitLen z.natAbs : Int) := by
    rw [bv64_toInt_add_small (a := xe) (c := BitVec.ofNat 64 (natBitLen z.natAbs))
      (by rw [hblI]; unfold arfExpBound at *; omega)
      (by rw [hblI]; unfold arfExpBound at *; omega), hblI]
  refine ⟨xm, hld0, ?_⟩; fcall! hIsNeg
  refine ⟨xm, hld0, ?_⟩; fcall! hBitlen
  refine ⟨xe, hld1, ?_⟩
  have h60I : (BitVec.ofNat 64 60).toInt = 60 := by decide
  fbranch hmeGt60 hmeLe60
  · rw [hmeI, h60I] at hmeGt60
    fjoin_vars (inv := fun rc ml => m = ml ∧
      (∀ q' : Rat, ArfVal.finite (dyadicVal z xe.toInt) = .finite q' →
        -(2 ^ 60 : Int) ≤ q'.floor → q'.floor ≤ (2 ^ 60 : Int) → rc.toInt = q'.floor))
    · rintro ⟨rfl, hrc⟩; wp_unfold
      exact hQ rc st m hwf (PoolState.Extends.refl st) (by omega) hrc hm
    · fbranch hneg hnn
      · have hzLt : z < 0 := Classical.byContradiction fun h => by
          simp only [h, ↓reduceIte] at hneg; exact absurd rfl hneg
        wp_unfold; refine hJ _ m ⟨rfl, fun q' hq hlo hhi => ?_⟩
        cases hq; rw [arf_get_si_floor_large_clamp hzNe hmeGt60 hlo hhi]; simp [hzLt]
      · have hzNlt : ¬ z < 0 := by
          intro h; simp only [h, ↓reduceIte] at hnn; exact absurd hnn (by decide)
        wp_unfold; refine hJ _ m ⟨rfl, fun q' hq hlo hhi => ?_⟩
        cases hq; rw [arf_get_si_floor_large_clamp hzNe hmeGt60 hlo hhi]; simp [hzNlt]
  rw [hmeI, h60I] at hmeLe60
  fbranch hmeLe0 hmeGt0
  · rw [hmeI] at hmeLe0
    fjoin_vars (inv := fun rc32 ml => m = ml ∧
      (∀ q' : Rat, ArfVal.finite (dyadicVal z xe.toInt) = .finite q' →
        -(2 ^ 60 : Int) ≤ q'.floor → q'.floor ≤ (2 ^ 60 : Int) →
          (BitVec.signExtend 64 rc32).toInt = q'.floor))
    · rintro ⟨rfl, hrc⟩; wp_unfold
      exact hQ (BitVec.signExtend 64 rc32) st m hwf (PoolState.Extends.refl st) (by omega) hrc hm
    · fbranch hneg hnn
      · have hzLt : z < 0 := Classical.byContradiction fun h => by
          simp only [h, ↓reduceIte] at hneg; exact absurd rfl hneg
        wp_unfold; refine hJ _ m ⟨rfl, fun q' hq _ _ => ?_⟩
        cases hq; rw [arf_get_si_floor_small_eq hzNe hmeLe0]; simp [hzLt]
      · have hzNlt : ¬ z < 0 := by
          intro h; simp only [h, ↓reduceIte] at hnn; exact absurd hnn (by decide)
        wp_unfold; refine hJ _ m ⟨rfl, fun q' hq _ _ => ?_⟩
        cases hq; rw [arf_get_si_floor_small_eq hzNe hmeLe0]; simp [hzNlt]
  rw [hmeI] at hmeGt0
  refine ⟨xe, hld1, ?_⟩
  fbranch heGe0 heLt0
  · have hbl60 : natBitLen z.natAbs ≤ 60 := by omega
    have hzLt60 : z.natAbs < 2 ^ 60 := natBitLen_le_iff.mp hbl60
    have hi : isInlineInt z := by unfold isInlineInt; omega
    have hxmEq : xm = encodeInline z := by
      rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
      · rfl
      · exact absurd hi hni
    have hmag := encodeInline_mag hi; dsimp only at hmag; unfold biSignBit at hmag
    have hshN : xe.toNat = xe.toInt.toNat := by
      have := xe.toInt_eq_toNat_cond; unfold arfExpBound at *; omega
    have hfit60 : z.natAbs * 2 ^ xe.toNat < 2 ^ 60 := by
      have h1 : z.natAbs < 2 ^ natBitLen z.natAbs := natBitLen_lt_pow z.natAbs
      have hm := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos xe.toNat)
      rw [← Nat.pow_add] at hm
      exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    have hdyEq : dyadicVal z xe.toInt = ((z * ((2 ^ xe.toNat : Nat) : Int) : Int) : Rat) := by
      rw [dyadicVal_eq_mul_zpow, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow,
        show xe.toInt = (xe.toNat : Int) by omega, Rat.zpow_natCast]; rfl
    have hflEq : (dyadicVal z xe.toInt).floor = z * ((2 ^ xe.toNat : Nat) : Int) := by
      rw [hdyEq]; exact (rat_floor_eq_iff _ _).mpr ⟨Rat.le_refl, by
        rw [Rat.intCast_add, Rat.intCast_one]; grind⟩
    refine ⟨xe, hld1, xm, hld0, xm, hld0, ?_⟩
    rw [wp_let_and_eq, wp_let_or_eq]; dsimp only [lift2, Arg.val]
    fjoin_vars (inv := fun mag ml => m = ml ∧ mag = BitVec.ofNat 64 z.natAbs)
    · rintro ⟨rfl, rfl⟩
      have hvN : (BitVec.ofNat 64 z.natAbs <<< (xe.toNat % 64)).toNat =
          z.natAbs * 2 ^ xe.toNat := by
        rw [Nat.mod_eq_of_lt (by omega),
          bv64_shl_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [wp_let_shl_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
      dsimp only [lift2, Arg.val]
      fjoin_vars (inv := fun rc ml => m = ml ∧ rc.toInt = z * ((2 ^ xe.toNat : Nat) : Int))
      · rintro ⟨rfl, hrcI⟩; wp_unfold
        exact hQ rc st m hwf (PoolState.Extends.refl st) (by omega)
          (fun q' hq _ _ => by cases hq; rw [hflEq, hrcI]) hm
      · fbranch hneg hnn
        · have hzLt : z < 0 := Classical.byContradiction fun h => by
            simp only [h, ↓reduceIte] at hneg; exact absurd rfl hneg
          wp_unfold; refine hJ _ m ⟨rfl, ?_⟩
          have h0I : (0 : BitVec 64).toInt = 0 := rfl
          rw [bv64_toInt_sub_small
            (by rw [h0I, bv64_toInt_eq_toNat_of_lt (by omega), hvN]; omega)
            (by rw [h0I, bv64_toInt_eq_toNat_of_lt (by omega), hvN]; omega),
            h0I, bv64_toInt_eq_toNat_of_lt (by omega), hvN]
          have : -(z.natAbs : Int) = z := by omega
          rw [Int.zero_sub, Int.natCast_mul, ← Int.neg_mul, this]
        · have hzGt : 0 < z := by
            by_cases h : z < 0
            · simp only [h, ↓reduceIte] at hnn; exact absurd hnn (by decide)
            · omega
          wp_unfold; refine hJ _ m ⟨rfl, ?_⟩
          rw [bv64_toInt_eq_toNat_of_lt (by omega), hvN, Int.natCast_mul,
            show (z.natAbs : Int) = z by omega]
    · fbranch hneg hnn
      · have hzLt : z < 0 := Classical.byContradiction fun h => by
          simp only [h, ↓reduceIte] at hneg; exact absurd rfl hneg
        wp_unfold; exact hJ _ m ⟨rfl, by rw [hxmEq]; simpa [hzLt] using hmag⟩
      · have hzNn : ¬ z < 0 := by
          intro h; simp only [h, ↓reduceIte] at hnn; exact absurd hnn (by decide)
        wp_unfold; exact hJ _ m ⟨rfl, by rw [hxmEq]; simpa [hzNn] using hmag⟩
  · -- `xe < 0`: right-shift by `sh = -xe` with `ARF_RND_FLOOR`
    have hshN : (0#64 - xe).toNat = (-xe.toInt).toNat := by
      have hi := bv64_toInt_sub_small (a := 0#64) (c := xe)
        (by rw [bv64_zero_toInt]; unfold arfExpBound at *; omega)
        (by rw [bv64_zero_toInt]; unfold arfExpBound at *; omega)
      have hcond := (0#64 - xe).toInt_eq_toNat_cond
      rw [bv64_zero_toInt] at hi; unfold arfExpBound at *; omega
    have hshNz : 0#64 - xe ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [hshN] at this; simp at this; omega
    refine ⟨xe, hld1, by decide, xm, hld0, ?_⟩
    refine wp_call_spec hShr ?_; dsimp only [vals, Arg.val]
    refine ⟨st, z, ArfAt st x _ ⋆ R, hwf, hden, fun _ _ _ => by omega, by framecalc using hm,
      fun q _ st1 m1 hwf1 hExt1 hlen1 hnonOom hqSpec hm1 => ?_⟩
    dsimp only
    have hqNz : q ≠ 0#64 := hnonOom hzNe hshNz (by omega)
    obtain ⟨zq, hdenQ, _, _, _, _, hqFloor, _⟩ := hqSpec.resolve_left hqNz
    have hflEq : (dyadicVal z xe.toInt).floor = zq := by
      have hfl := dyadicVal_floor_neg_exp z (0#64 - xe).toNat
      have heEq : -((0#64 - xe).toNat : Int) = xe.toInt := by omega
      rw [heEq] at hfl
      exact hfl.trans (hqFloor rfl).symm
    have hqBound : -(2 ^ 60 : Int) ≤ zq ∧ zq ≤ (2 ^ 60 : Int) := by
      rw [← hflEq]; exact arf_get_si_floor_bound60 hmeLe60
    have hqInl : isInlineInt zq := by unfold isInlineInt; omega
    have hqAnd1 : (q &&& 1#64) = 1#64 := BigInt.Denotes.and1_eq_one_of_inline hdenQ hqInl
    refine wp_join0_same (q = 0#64 ∨ (q &&& 1#64) = 0#64) ?_ ?_
    · intro _ hbad; rcases hbad with h | h
      · exact absurd h hqNz
      · rw [hqAnd1] at h; exact absurd h (by decide)
    · intro Jb hJb
      fbranch h0 _h
      · wp_unfold; exact hJb (Or.inl h0)
      fbranch hev _h
      · wp_unfold; exact hJb (Or.inr hev)
      have hqEnc : q = encodeInline zq := by
        rcases hdenQ with ⟨_, rfl⟩ | ⟨hni, _⟩
        · rfl
        · exact absurd hqInl hni
      have hsx := encodeInline_sx hqInl; unfold biSignBit at hsx
      have hqNeOom : q ≠ biOom := hqNz
      simp only [hqNeOom, ↓reduceIte] at hlen1
      have hm1' := sep_mono (P' := ArfAt st1 x (.finite (dyadicVal z xe.toInt)))
        (fun _ h => ArfAt.mono hExt1 h) (by framecalc using hm1 : (ArfAt st x _ ⋆ _) m1)
      wp_unfold
      refine hQ _ st1 m1 hwf1 hExt1 (by omega)
        (fun q' hq _ _ => ?_) (by framecalc using hm1')
      cases hq; rw [hflEq, hqEnc, show (encodeInline zq >>> (1 : Nat)) = encodeInline zq >>> 1#64
        from rfl, show (9223372036854775808 : BitVec 64) = 9223372036854775808#64 from rfl,
        hsx, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

/-! ## 5. `arf_sub_err_wp`, `arf_mul_err_wp`, `arf_div_err_wp`,
`arf_set_fmpq_err_wp`, `arf_sqrt_err_wp` -/

theorem arf_sub_err_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNeg : Γ.Has "arf_neg" arfNegSpec)
    (hAdd : Γ.Has "arf_add_err" arfAddErrSpec) :
    ∀ xs m Q X, arfSubErrSpec xs m Q X → Func.wp Γ arf_sub_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, y, prec, ⟨⟩⟩ m Q X
    ⟨st, scrPtr, scrCap, bx, by_, vx, vy, R, hwf, hscrPos, hscrFit, hbx, hby,
      ⟨hprecMax, hfree, hscr⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_sub_err, arf_sub_err_body]
  obtain ⟨poolPtr, hcap58, hmU⟩ :=
    arbCtx_unpack (by framecalc using hm : (ArbCtxAt ctx st scrPtr scrCap ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hmXu⟩ := arfAt_unpack (by framecalc using hmU : (ArfAt st x vx ⋆ _) m)
  obtain ⟨ym, ye, ysp, hwfY, hmXYu⟩ :=
    arfAt_unpack (by framecalc using hmXu : (ArfAt st y vy ⋆ _) m)
  have hldx0 : loadVal m i64 x = some xm := loadVal_cell64 (by framecalc using hmXYu)
  have hldy0 : loadVal m i64 y = some ym := loadVal_cell64 (by framecalc using hmXYu)
  let xCells := cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp
  let yCells := cell64 y ym ⋆ cell64 (y + 8#64) ye ⋆ cell64 (y + 16#64) ysp
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmXYu),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmXYu), ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap,
    BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆ xCells ⋆ yCells ⋆ R,
    hcap58, hscrPos, hscrFit, by dsimp only [xCells, yCells]; framecalc using hmXYu,
    fun ny m1 hny => ?_⟩
  dsimp only
  rcases hny with ⟨rfl, hm1⟩ | ⟨hnyEq, hnyNz, h24Le, hm1⟩
  · fbranch _h hne; rotate_left; · exact absurd rfl hne
    have h1 := arfAt_pack (m := m1) hwfX (by dsimp only [xCells] at hm1; framecalc using hm1)
    have h2 := arfAt_pack (m := m1) hwfY (by framecalc using h1)
    wp_unfold
    exact (hQ 0#64 st .nan none m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) (by omega)).2
      rfl (by have h := arbCtx_pack (m := m1) hcap58 (by framecalc using h2); framecalc using h)
  rcases hnyEq.symm with rfl
  have hal24 : (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8 =
      24 := by decide
  rw [hal24] at h24Le hm1
  fbranch h0 _h; · exact absurd h0 hnyNz
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm1), ?_⟩
  have hldy1 : loadVal m1 i64 y = some ym :=
    loadVal_cell64 (by dsimp only [yCells] at hm1; framecalc using hm1)
  have hby1 : ArfLimbsLe st m1 y by_ :=
    arfLimbsLe_mono_ext (PoolState.Extends.refl st) hldy0 hldy1 ⟨ye, ysp, hwfY⟩ hby
  have hm1Slot : (BiPool.At poolPtr st ⋆ ArfSlot scrPtr ⋆ ArfAt st y vy ⋆
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 24#64) ⋆
       cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 24)) ⋆
       region (scrPtr + 24#64) (scrCap - 24) ⋆ ArfSlot res ⋆ MagSlot err ⋆ xCells ⋆ R)) m1 := by
    have hslot := sep_mono (P' := ArfSlot scrPtr) (fun _ h => region24_to_arfSlot h)
      (by framecalc using hm1 : (region scrPtr 24 ⋆ _) m1)
    have hyP := arfAt_pack (m := m1) hwfY (by framecalc using hslot)
    dsimp only [xCells]; framecalc using hyP
  refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, by_, _, hwf, hby1, by unfold arfSubCost arfAddCost at hfree; omega, hm1Slot,
    fun rc1 st1 m2 _ hwf1 hExt1 hlen1 => ?_⟩
  constructor
  · intro h1 hnyLimbs hm2; subst h1; dsimp only
    fbranch h0' _h; · exact absurd h0' (by decide)
    have hldx2 : loadVal m2 i64 x = some xm :=
      loadVal_cell64 (by dsimp only [xCells] at hm2; framecalc using hm2)
    have hbx2 : ArfLimbsLe st1 m2 x bx :=
      arfLimbsLe_mono_ext hExt1 hldx0 hldx2 ⟨xe, xsp, hwfX⟩ hbx
    have hscrPos2 : 0 < (scrPtr + 24#64).toNat := by
      rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hscrFit2 : (scrPtr + 24#64).toNat + (scrCap - 24) < 2 ^ 64 := by
      rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hxP := arfAt_pack (m := m2) (ArfWord.Wf.mono hExt1 hwfX)
      (by dsimp only [xCells] at hm2; framecalc using hm2)
    have hctx2 := arbCtx_pack (m := m2) (cap := scrCap - 24) (by omega) (by framecalc using hxP :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 24#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 24)) ⋆
        BiPool.At poolPtr st1 ⋆ region (scrPtr + 24#64) (scrCap - 24) ⋆ _) m2)
    refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, scrPtr + 24#64, scrCap - 24, bx, by_, vx, vy.neg, ArfAt st1 y vy ⋆ R,
      hwf1, hscrPos2, hscrFit2, hbx2, hnyLimbs,
      ⟨hprecMax, by have := hExt1.2.2.1; unfold PoolState.freeLimbs at hfree ⊢
                    unfold arfSubCost at hfree; omega,
        by rw [hExt1.2.2.2.1]; exact hscr⟩, by framecalc using hctx2,
      fun rc2 st2 vr er m3 _ hwf2 hExt2 hlen2 => ?_⟩
    have hrest : ∀ {P : Mem 64 → Prop} {mX : Mem 64},
        (ArbCtxAt ctx st2 (scrPtr + 24#64) (scrCap - 24) ⋆ ArfAt st2 scrPtr vy.neg ⋆ P) mX →
        storeOk mX i64 (ctx + 8#64) ∧
        storeOk (storeMem mX i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
        (ArbCtxAt ctx st2 scrPtr scrCap ⋆ P)
          (storeMem (storeMem mX i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
            (BitVec.ofNat 64 scrCap)) := fun {P} {mX} hmX => by
      obtain ⟨pp, _, hmXu⟩ := arbCtx_unpack (by framecalc using hmX :
        (ArbCtxAt ctx st2 (scrPtr + 24#64) (scrCap - 24) ⋆ _) mX)
      have h1 := arfAt_to_region24_sep (by framecalc using hmXu : (ArfAt st2 scrPtr _ ⋆ _) mX)
      have h2 := region_merge_step (a := 24) (b := scrCap - 24) (by omega)
        (by framecalc using h1 : (region scrPtr 24 ⋆ region (scrPtr + 24#64) (scrCap - 24) ⋆ _) mX)
      rw [show 24 + (scrCap - 24) = scrCap by omega] at h2
      obtain ⟨hok1, hok2, hctx⟩ := arbCtx_restore_hdr (m := mX) hcap58 (by framecalc using h2)
      exact ⟨hok1, hok2, by framecalc using hctx⟩
    constructor
    · intro h1 hcov hm3; subst h1; dsimp only
      have hm3y := sep_mono (P' := ArfAt st2 y vy) (fun _ h => ArfAt.mono hExt2 h)
        (by framecalc using hm3 : (ArfAt st1 y vy ⋆ _) m3)
      obtain ⟨hok1, hok2, hctxF⟩ := hrest (mX := m3)
        (P := ArfAt st2 res vr ⋆ MagAt err er ⋆ ArfAt st2 x vx ⋆ ArfAt st2 y vy ⋆ R)
        (by framecalc using hm3y)
      wp_unfold
      refine ⟨hok1, hok2, (hQ 1#64 st2 vr er _ (Or.inr rfl) hwf2
        (PoolState.Extends.trans hExt1 hExt2)
        (by dsimp only at hlen2 ⊢; unfold arfSubCost; omega)).1 rfl (fun qx qy hqx hqy _ => ?_)
        (by framecalc using hctxF)⟩
      have h1 := hcov qx (-qy) hqx (by rw [hqy]; rfl) trivial
      dsimp only at h1 ⊢; rwa [← Rat.sub_eq_add_neg] at h1
    · intro h0 hm3; subst h0; dsimp only
      have hm3y := sep_mono (P' := ArfAt st2 y vy) (fun _ h => ArfAt.mono hExt2 h)
        (by framecalc using hm3 : (ArfAt st1 y vy ⋆ _) m3)
      obtain ⟨hok1, hok2, hctxF⟩ := hrest (mX := m3)
        (P := ArfSlot res ⋆ MagSlot err ⋆ ArfAt st2 x vx ⋆ ArfAt st2 y vy ⋆ R)
        (by framecalc using hm3y)
      wp_unfold
      exact ⟨hok1, hok2, (hQ 0#64 st2 vr er _ (Or.inl rfl) hwf2
        (PoolState.Extends.trans hExt1 hExt2)
        (by dsimp only at hlen2 ⊢; unfold arfSubCost; omega)).2 rfl (by framecalc using hctxF)⟩
  · intro h0 hm2; subst h0; dsimp only
    fbranch _h hne; rotate_left; · exact absurd rfl hne
    have h1 := arfAt_pack (m := m2) (ArfWord.Wf.mono hExt1 hwfX)
      (by dsimp only [xCells] at hm2; framecalc using hm2)
    have h2 := arfSlot_to_region24_sep (by framecalc using h1 : (ArfSlot scrPtr ⋆ _) m2)
    have h3 := region_merge_step (a := 24) (b := scrCap - 24) (by omega)
      (by framecalc using h2 : (region scrPtr 24 ⋆ region (scrPtr + 24#64) (scrCap - 24) ⋆ _) m2)
    rw [show 24 + (scrCap - 24) = scrCap by omega] at h3
    obtain ⟨hok1, hok2, hctx⟩ := arbCtx_restore_hdr (m := m2) hcap58 (by framecalc using h3)
    wp_unfold; exact ⟨hok1, hok2, (hQ 0#64 st1 .nan none _ (Or.inl rfl) hwf1 hExt1
      (by dsimp only; unfold arfSubCost arfAddCost; omega)).2 rfl (by framecalc using hctx)⟩

theorem arf_mul_err_wp (Γ : Env)
    (hNan : Γ.Has "arf_nan" arfNanSpec)
    (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hSgn : Γ.Has "arf_sgn" arfSgnSpec)
    (hBiMul : Γ.Has "bi_mul" biMulSpec)
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec) :
    ∀ xs m Q X, arfMulErrSpec xs m Q X → Func.wp Γ arf_mul_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, y, prec, ⟨⟩⟩ m Q X
    ⟨st, scrPtr, scrCap, bx, by_, vx, vy, R, hwf, _, _, hbx, hby,
      ⟨hbxLim, hbyLim, hfree, hscr⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_mul_err, arf_mul_err_body]
  obtain ⟨poolPtr, hcap58, hmU⟩ :=
    arbCtx_unpack (by framecalc using hm : (ArbCtxAt ctx st scrPtr scrCap ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2, hdrop1⟩ := arfAt_load_triple
    (by framecalc using hmU : (ArfAt st x vx ⋆ _) m)
  obtain ⟨ym, ye, ysp, hwfY, hldy0, hldy1, hldy2, hdrop2⟩ := arfAt_load_triple
    (by framecalc using hmU : (ArfAt st y vy ⋆ _) m)
  clear hdrop1 hdrop2
  have hldPool : loadVal m i64 ctx = some poolPtr := loadVal_cell64 (by framecalc using hmU)
  wp_unfold; refine ⟨poolPtr, hldPool, ?_⟩
  refine wp_join0_same (vx = .nan ∨ vy = .nan) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    clear hmU; fcall! hNan; fcall! hMagInf; wp_unfold
    exact (hQ 1#64 st .nan none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) (by omega)).1
      rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (by framecalc)
  · intro Jnan hJnan
    refine ⟨xsp, hldx2, ?_⟩
    fbranch hxN _h
    · wp_unfold; exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxN))
    refine ⟨ysp, hldy2, ?_⟩
    fbranch hyN _h
    · wp_unfold; exact hJnan (Or.inr ((arfWord_wf_nan_iff hwfY).mp hyN))
    refine wp_join0_same (xsp ≠ 0#64 ∨ ysp ≠ 0#64) ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]
      clear hm
      fcall! hSgn; fcall! hSgn
      refine wp_join0 (fun m1 => ∃ vr : ArfVal,
          (ArbCtxAt ctx st scrPtr scrCap ⋆ ArfAt st res vr ⋆ MagSlot err ⋆
            ArfAt st x vx ⋆ ArfAt st y vy ⋆ R) m1) ?_ ?_
      · intro _ m1 ⟨vr, hm1⟩; dsimp only [Blocks.get_here]
        fcall! hMagInf; wp_unfold
        exact (hQ 1#64 st vr none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) (by omega)).1
          rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (by framecalc)
      · intro Jinf hJinf
        refine wp_join0_same True ?_ ?_
        · intro _ _; dsimp only [Blocks.get_here]
          refine wp_call_spec hNan ?_; dsimp only [vals, Arg.val]
          refine ⟨st, cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
              cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
              region scrPtr scrCap ⋆ MagSlot err ⋆ ArfAt st x vx ⋆ ArfAt st y vy ⋆ R,
            hwf, by framecalc using hmU, fun m1 hm1 => by
              dsimp only; wp_unfold
              have h := arbCtx_pack (m := m1) hcap58 (by framecalc using hm1)
              exact hJinf m1 ⟨.nan, by framecalc using h⟩⟩
        · intro Jz hJz
          fbranch _h1 _h2
          · wp_unfold; exact hJz trivial
          fbranch _h1 _h2
          · wp_unfold; exact hJz trivial
          refine wp_join0 (fun m1 => ∃ vr : ArfVal,
              (ArbCtxAt ctx st scrPtr scrCap ⋆ ArfAt st res vr ⋆ MagSlot err ⋆
                ArfAt st x vx ⋆ ArfAt st y vy ⋆ R) m1) ?_ ?_
          · intro _ m1 h1; dsimp only [Blocks.get_here]; wp_unfold; exact hJinf m1 h1
          · intro Jpn hJpn
            fbranch _h1 _h2
            · refine wp_call_spec hPosInf ?_; dsimp only [vals, Arg.val]
              refine ⟨st, cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
                  cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
                  region scrPtr scrCap ⋆ MagSlot err ⋆ ArfAt st x vx ⋆ ArfAt st y vy ⋆ R,
                hwf, by framecalc using hmU, fun m1 hm1 => by
                  dsimp only; wp_unfold
                  have h := arbCtx_pack (m := m1) hcap58 (by framecalc using hm1)
                  exact hJpn m1 ⟨.posInf, by framecalc using h⟩⟩
            · refine wp_call_spec hNegInf ?_; dsimp only [vals, Arg.val]
              refine ⟨st, cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
                  cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
                  region scrPtr scrCap ⋆ MagSlot err ⋆ ArfAt st x vx ⋆ ArfAt st y vy ⋆ R,
                hwf, by framecalc using hmU, fun m1 hm1 => by
                  dsimp only; wp_unfold
                  have h := arbCtx_pack (m := m1) hcap58 (by framecalc using hm1)
                  exact hJpn m1 ⟨.negInf, by framecalc using h⟩⟩
    · intro Ji hJi
      refine ⟨xsp, hldx2, ?_⟩
      fbranch hxNF hxF
      · wp_unfold; exact hJi (Or.inl hxNF)
      refine ⟨ysp, hldy2, ?_⟩
      fbranch hyNF hyF
      · wp_unfold; exact hJi (Or.inr hyNF)
      obtain ⟨qx, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hxF
      obtain ⟨qy, rfl⟩ := (arfWord_wf_finite_iff hwfY).mp hyF
      obtain ⟨_, zx, hdx, _, hxlo, hxhi, rfl⟩ := hwfX
      obtain ⟨_, zy, hdy, _, hylo, hyhi, rfl⟩ := hwfY
      refine wp_join0_same (zx = 0 ∨ zy = 0) ?_ ?_
      · intro _ hz; dsimp only [Blocks.get_here]
        clear hmU; fcall! hZero; fcall! hMagZero; wp_unfold
        refine (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
          (by omega)).1 rfl (fun qx' qy' hqx hqy _ => ?_) (by framecalc)
        cases hqx; cases hqy; dsimp only
        rcases hz with rfl | rfl
        · rw [dyadicVal_zero_mant, Rat.zero_mul]; exact arfRatErrCovers_refl 0
        · rw [dyadicVal_zero_mant, Rat.mul_zero]; exact arfRatErrCovers_refl 0
      · intro Jz hJz
        refine ⟨xm, hldx0, ?_⟩
        fbranch hx0 _h
        · wp_unfold; exact hJz (Or.inl ((BigInt.Denotes.eq_one_iff hdx).mp hx0))
        refine ⟨ym, hldy0, ?_⟩
        fbranch hy0 _h
        · wp_unfold; exact hJz (Or.inr ((BigInt.Denotes.eq_one_iff hdy).mp hy0))
        have hbxLe : biLimbs zx ≤ bx := arfLimbsLe_extract hbx hldx0 hdx
        have hbyLe : biLimbs zy ≤ by_ := arfLimbsLe_extract hby hldy0 hdy
        refine ⟨xm, hldx0, xe, hldx1, ym, hldy0, ye, hldy1, ?_⟩
        refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
        refine ⟨st, zx, zy, cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
            ArfSlot res ⋆ MagSlot err ⋆ ArfAt st x _ ⋆ ArfAt st y _ ⋆ R,
          hwf, hdx, hdy, by omega, by omega, by unfold arfMulCost at hfree; omega, by omega,
          by framecalc using hmU,
          fun prod st1 m1 hwf1 hExt1 hlen1 hprodNz hdenP hm1 => ?_⟩
        dsimp only
        fbranch h0 _h
        · exact absurd h0 hprodNz
        have hprodLim : biLimbs (zx * zy) ≤ bx + by_ :=
          Nat.le_trans (biLimbs_mul_le zx zy) (by omega)
        have haddE : (xe + ye).toInt = xe.toInt + ye.toInt :=
          bv64_toInt_add_small
            (by unfold arfExpBound at *; omega) (by unfold arfExpBound at *; omega)
        have hm1x := sep_mono (P' := ArfAt st1 x (.finite (dyadicVal zx xe.toInt)))
          (fun _ h => ArfAt.mono hExt1 h) (by framecalc using hm1 : (ArfAt st x _ ⋆ _) m1)
        have hm1xy := sep_mono (P' := ArfAt st1 y (.finite (dyadicVal zy ye.toInt)))
          (fun _ h => ArfAt.mono hExt1 h) (by framecalc using hm1x : (ArfAt st y _ ⋆ _) m1)
        refine wp_call_spec hRound ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, zx * zy, cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
            ArfAt st1 x _ ⋆ ArfAt st1 y _ ⋆ R,
          hwf1, hdenP, by
            have := hExt1.2.2.1; unfold PoolState.freeLimbs at hfree ⊢
            unfold arfMulCost at hfree; omega,
          by framecalc using hm1xy, fun rc st2 vr er m2 _ hwf2 hExt2 hlen2 => ?_⟩
        constructor
        · intro h1 hcov _ hm2; subst h1; dsimp only; wp_unfold
          have h := arbCtx_pack (m := m2) hcap58 (by framecalc using hm2)
          have hx := sep_mono (P' := ArfAt st2 x (.finite (dyadicVal zx xe.toInt)))
            (fun _ h => ArfAt.mono hExt2 h) (by framecalc using h : (ArfAt st1 x _ ⋆ _) m2)
          have hy := sep_mono (P' := ArfAt st2 y (.finite (dyadicVal zy ye.toInt)))
            (fun _ h => ArfAt.mono hExt2 h) (by framecalc using hx : (ArfAt st1 y _ ⋆ _) m2)
          refine (hQ 1#64 st2 vr er m2 (Or.inr rfl) hwf2 (PoolState.Extends.trans hExt1 hExt2)
            (by dsimp only; unfold arfMulCost; omega)).1 rfl (fun qx' qy' hqx hqy _ => ?_)
            (by framecalc using hy)
          cases hqx; cases hqy; dsimp only [lift2] at hcov ⊢
          rw [haddE, ← dyadicVal_mul] at hcov; exact hcov
        · intro h0 hm2; subst h0; dsimp only; wp_unfold
          have h := arbCtx_pack (m := m2) hcap58 (by framecalc using hm2)
          have hx := sep_mono (P' := ArfAt st2 x (.finite (dyadicVal zx xe.toInt)))
            (fun _ h => ArfAt.mono hExt2 h) (by framecalc using h : (ArfAt st1 x _ ⋆ _) m2)
          have hy := sep_mono (P' := ArfAt st2 y (.finite (dyadicVal zy ye.toInt)))
            (fun _ h => ArfAt.mono hExt2 h) (by framecalc using hx : (ArfAt st1 y _ ⋆ _) m2)
          exact (hQ 0#64 st2 vr er m2 (Or.inl rfl) hwf2 (PoolState.Extends.trans hExt1 hExt2)
            (by dsimp only; unfold arfMulCost; omega)).2 rfl (by framecalc using hy)



private theorem arf_div_collapse3 {scrPtr : BitVec 64} {scrCap : Nat} {wR : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64} (h40 : 40 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (cell64 scrPtr wR ⋆ MagSlot (scrPtr + 8#64) ⋆ MagSlot (scrPtr + 24#64) ⋆
      region (scrPtr + 40#64) (scrCap - 40) ⋆ P) m) :
    (region scrPtr scrCap ⋆ P) m := by
  have hsp40 : region scrPtr 40 =
      (region scrPtr 8 ⋆ region (scrPtr + 8#64) 16 ⋆ region (scrPtr + 24#64) 16) := by
    have h1 := region_split (a := scrPtr) (n1 := 8) (n2 := 32) (by decide)
    have h2 := region_split (a := scrPtr + 8#64) (n1 := 16) (n2 := 16) (by decide)
    change region scrPtr (8 + 32) = _; rw [h1]
    change region scrPtr 8 ⋆ region (scrPtr + 8#64) (16 + 16) = _; rw [h2]
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 16#64 = 24#64 by decide]; ac_rfl
  have h1 := sep_mono (P' := region scrPtr 8) (fun _ h => cell64_to_region8 h)
    (by framecalc using hm : (cell64 scrPtr wR ⋆ _) m)
  have h2 := magSlot_to_region16_sep
    (by framecalc using h1 : (MagSlot (scrPtr + 8#64) ⋆ _) m)
  have h3 := magSlot_to_region16_sep
    (by framecalc using h2 : (MagSlot (scrPtr + 24#64) ⋆ _) m)
  have h4 : ((region scrPtr 8 ⋆ region (scrPtr + 8#64) 16 ⋆ region (scrPtr + 24#64) 16) ⋆
      (region (scrPtr + 40#64) (scrCap - 40) ⋆ P)) m := by framecalc using h3
  rw [← hsp40] at h4
  have h5 := region_merge_step (a := 40) (b := scrCap - 40) (by omega)
    (by framecalc using h4 : (region scrPtr 40 ⋆ region (scrPtr + 40#64) (scrCap - 40) ⋆ P) m)
  rwa [show 40 + (scrCap - 40) = scrCap by omega] at h5

private theorem arf_div_carve3 {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 40 ⋆ P) m) :
    ∃ wRem : BitVec 64, (cell64 scrPtr wRem ⋆ MagSlot (scrPtr + 8#64) ⋆
      MagSlot (scrPtr + 24#64) ⋆ P) m := by
  have hsp40 : region scrPtr 40 =
      (region scrPtr 8 ⋆ region (scrPtr + 8#64) 16 ⋆ region (scrPtr + 24#64) 16) := by
    have h1 := region_split (a := scrPtr) (n1 := 8) (n2 := 32) (by decide)
    have h2 := region_split (a := scrPtr + 8#64) (n1 := 16) (n2 := 16) (by decide)
    change region scrPtr (8 + 32) = _; rw [h1]
    change region scrPtr 8 ⋆ region (scrPtr + 8#64) (16 + 16) = _; rw [h2]
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 16#64 = 24#64 by decide]; ac_rfl
  rw [hsp40] at hm
  have h1 := sep_mono (fun _ h => region8_to_cell64 h)
    (by framecalc using hm : (region scrPtr 8 ⋆ _) m)
  rw [sep_ex_l] at h1; obtain ⟨wRem, h1⟩ := h1
  have h2 := sep_mono (P' := MagSlot (scrPtr + 8#64)) (fun _ h => region16_to_magSlot h)
    (by framecalc using h1 : (region (scrPtr + 8#64) 16 ⋆ _) m)
  have h3 := sep_mono (P' := MagSlot (scrPtr + 24#64)) (fun _ h => region16_to_magSlot h)
    (by framecalc using h2 : (region (scrPtr + 24#64) 16 ⋆ _) m)
  exact ⟨wRem, by framecalc using h3⟩

private theorem arf_div_exact_rem0 {znum zden re : Int} (hdenPos : 0 < zden)
    (hrem0 : znum.emod zden = 0) :
    (znum : Rat) / (zden : Rat) * (2 : Rat) ^ re = dyadicVal (znum.ediv zden) re := by
  have hdm : zden * znum.ediv zden + znum.emod zden = znum := Int.mul_ediv_add_emod znum zden
  rw [hrem0, Int.add_zero] at hdm
  have h1 : (znum : Rat) = (zden : Rat) * (znum.ediv zden : Rat) := by
    have := congrArg (fun u : Int => (u : Rat)) hdm.symm; simpa [Rat.intCast_mul] using this
  have hne : (zden : Rat) ≠ 0 := Rat.ne_of_gt (Rat.intCast_pos.mpr hdenPos)
  have hc : (zden : Rat) * (zden : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hne
  rw [h1, Rat.div_def, dyadicVal_eq_mul_zpow]; grind

private theorem arf_div_shift_pos_eq (a b : Nat) (e : Int) (k : Nat) :
    (((a : Int) * ((2 ^ k : Nat) : Int) : Int) : Rat) / ((b : Int) : Rat) *
        (2 : Rat) ^ (e - (k : Int)) =
      ((a : Int) : Rat) / ((b : Int) : Rat) * (2 : Rat) ^ e := by
  simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow, Rat.div_def]
  have h2e : ((2 : Nat) : Rat) = (2 : Rat) := rfl; rw [h2e, ← Rat.zpow_natCast]
  have hpow : (2 : Rat) ^ (k : Int) * (2 : Rat) ^ (e - (k : Int)) = (2 : Rat) ^ e := by
    rw [← Rat.zpow_add (by decide)]; congr 1; omega
  grind

private theorem arf_div_shift_neg_eq (a b : Nat) (e : Int) (k : Nat) :
    ((a : Int) : Rat) / (((b : Int) * ((2 ^ k : Nat) : Int) : Int) : Rat) *
        (2 : Rat) ^ (e + (k : Int)) =
      ((a : Int) : Rat) / ((b : Int) : Rat) * (2 : Rat) ^ e := by
  simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow, Rat.div_def, Rat.inv_mul_rev]
  have h2e : ((2 : Nat) : Rat) = (2 : Rat) := rfl; rw [h2e, ← Rat.zpow_natCast]
  have hinv2 : ((2 : Rat) ^ (k : Int))⁻¹ * (2 : Rat) ^ (e + (k : Int)) = (2 : Rat) ^ e := by
    rw [← Rat.zpow_neg, ← Rat.zpow_add (by decide)]; congr 1; omega
  grind

private theorem arf_div_ok3_true {p1 p2 p3 : BitVec 64} {ok1 ok2 ok3 : Bool}
    (hp1Nz : p1 ≠ 0#64) (hp2Nz : p2 ≠ 0#64) (hp3Nz : p3 ≠ 0#64)
    (h1F : ok1 = false → true = false ∨ p1 = 0#64)
    (h2F : ok2 = false → ok1 = false ∨ p2 = 0#64)
    (h3F : ok3 = false → ok2 = false ∨ p3 = 0#64) : ok3 = true := by
  cases h3 : ok3
  · exfalso
    rcases h3F h3 with h2 | h0; rotate_left; exact hp3Nz h0
    rcases h2F h2 with h1 | h0; rotate_left; exact hp2Nz h0
    rcases h1F h1 with h0 | h0; cases h0; exact hp1Nz h0
  · rfl

private theorem arf_div_shs_toInt {prec' : BitVec 64} {bx by_ : Nat} {zx zy : Int}
    (hblx : natBitLen zx.natAbs ≤ 64 * bx) (hbly : natBitLen zy.natAbs ≤ 64 * by_)
    (hmLim : bx + by_ + prec'.toNat / 64 + 4 ≤ biOpLimbLimit / 2) :
    ((prec' + 2#64) + BitVec.ofNat 64 (natBitLen zy.natAbs) -
      BitVec.ofNat 64 (natBitLen zx.natAbs)).toInt =
      (prec'.toNat + 2 : Int) + (natBitLen zy.natAbs : Int) - (natBitLen zx.natAbs : Int) := by
  have hprecLt : prec'.toNat < 2 ^ 30 := by unfold biOpLimbLimit at hmLim; omega
  have hp2N : (prec' + 2#64).toNat = prec'.toNat + 2 := by
    rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hp2I := bv64_toInt_eq_toNat_of_lt (by rw [hp2N]; omega)
  have hyI := bv64_toInt_ofNat_small (n := natBitLen zy.natAbs)
    (by unfold biOpLimbLimit at hmLim; omega)
  have hxI := bv64_toInt_ofNat_small (n := natBitLen zx.natAbs)
    (by unfold biOpLimbLimit at hmLim; omega)
  have ha := bv64_toInt_add_small (a := prec' + 2#64) (c := BitVec.ofNat 64 (natBitLen zy.natAbs))
    (by rw [hp2I, hp2N, hyI]; unfold biOpLimbLimit at hmLim; omega)
    (by rw [hp2I, hp2N, hyI]; unfold biOpLimbLimit at hmLim; omega)
  rw [bv64_toInt_sub_small
    (by rw [ha, hp2I, hp2N, hyI, hxI]; unfold biOpLimbLimit at hmLim; omega)
    (by rw [ha, hp2I, hp2N, hyI, hxI]; unfold biOpLimbLimit at hmLim; omega),
    ha, hp2I, hp2N, hyI, hxI]; omega

private theorem arf_div_ok3_nz {p1 p2 p3 s0 : BitVec 64} {ok1 ok2 ok3 : Bool}
    (h1T : ok1 = true → true = true ∧ p1 = s0 + BitVec.ofNat 64 0 ∧ p1 ≠ 0#64)
    (h2T : ok2 = true → ok1 = true ∧ p2 = s0 + BitVec.ofNat 64 8 ∧ p2 ≠ 0#64)
    (h3T : ok3 = true → ok2 = true ∧ p3 = s0 + BitVec.ofNat 64 24 ∧ p3 ≠ 0#64) :
    (p1 = 0#64 → ok3 = false) ∧ (p2 = 0#64 → ok3 = false) ∧ (p3 = 0#64 → ok3 = false) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> cases h : ok3 <;> try rfl
  · exact absurd h0 (h1T (h2T (h3T h).1).1).2.2
  · exact absurd h0 (h2T (h3T h).1).2.2
  · exact absurd h0 (h3T h).2.2

private theorem arf_div_restore_repack {ctx poolPtr scrPtr sCur cCur x y xm xe xsp ym ye ysp :
      BitVec 64}
    {scrCap : Nat} {st stF : PoolState} {vx vy : ArfVal} {P : Mem 64 → Prop} {m : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hExt : st.Extends stF)
    (hwfX : ArfWord.Wf st xm xe xsp vx) (hwfY : ArfWord.Wf st ym ye ysp vy)
    (hm : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At poolPtr stF ⋆ region scrPtr scrCap ⋆
      cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆
      cell64 y ym ⋆ cell64 (y + 8#64) ye ⋆ cell64 (y + 16#64) ysp ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (ArbCtxAt ctx stF scrPtr scrCap ⋆ ArfAt stF x vx ⋆ ArfAt stF y vy ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  obtain ⟨h1, h2, hctx⟩ := arbCtx_restore_hdr (m := m) hcap58 (by framecalc using hm)
  have hx := arfAt_pack (m := storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) (ArfWord.Wf.mono hExt hwfX) (by framecalc using hctx)
  have hy := arfAt_pack (m := storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) (ArfWord.Wf.mono hExt hwfY) (by framecalc using hx)
  exact ⟨h1, h2, by framecalc using hy⟩

private theorem arf_div_shift_pos_bounds {xe ye prec' shBv : BitVec 64} {bx by_ M : Nat}
    {zx zy : Int} (hM : M = arfDivWorkLimbs bx by_ prec'.toNat)
    (hmLim : M ≤ biOpLimbLimit / 2) (hbxLe : biLimbs zx ≤ bx) (hbyLe : biLimbs zy ≤ by_)
    (hzxNe : zx ≠ 0) (hxlo : -arfExpBound ≤ xe.toInt) (hxhi : xe.toInt ≤ arfExpBound)
    (hylo : -arfExpBound ≤ ye.toInt) (hyhi : ye.toInt ≤ arfExpBound)
    (hre0I : (xe - ye).toInt = xe.toInt - ye.toInt)
    (hshsI : shBv.toInt =
      (prec'.toNat + 2 : Int) + (natBitLen zy.natAbs : Int) - (natBitLen zx.natAbs : Int))
    (hshPos : 0 < shBv.toInt) :
    shBv.toNat = prec'.toNat + 2 + natBitLen zy.natAbs - natBitLen zx.natAbs ∧
    arfShlLimbs (biLimbs (zx.natAbs : Int)) shBv.toNat ≤ M ∧
    ((xe - ye) - shBv).toInt = (xe.toInt - ye.toInt) - (shBv.toNat : Int) ∧
    -(2 ^ 60 : Int) ≤ ((xe - ye) - shBv).toInt ∧ ((xe - ye) - shBv).toInt ≤ 2 ^ 60 := by
  have hblxLt : natBitLen zx.natAbs ≤ 64 * bx := by have := natBitLen_le_64_mul_biLimbs zx; omega
  have hblyLt : natBitLen zy.natAbs ≤ 64 * by_ := by have := natBitLen_le_64_mul_biLimbs zy; omega
  have hblxPos := natBitLen_pos (Int.natAbs_pos.mpr hzxNe)
  have hshN : shBv.toNat = prec'.toNat + 2 + natBitLen zy.natAbs - natBitLen zx.natAbs := by
    have := shBv.toInt_eq_toNat_cond
    rw [hM] at hmLim; unfold arfDivWorkLimbs biOpLimbLimit at hmLim; omega
  have hnoutLe : arfShlLimbs (biLimbs (zx.natAbs : Int)) shBv.toNat ≤ M := by
    rw [hshN, hM, show biLimbs (zx.natAbs : Int) = biLimbs zx by simp [biLimbs]]
    unfold arfShlLimbs arfDivWorkLimbs; split <;> omega
  have hreI : ((xe - ye) - shBv).toInt = (xe.toInt - ye.toInt) - (shBv.toNat : Int) := by
    rw [hM] at hmLim
    rw [bv64_toInt_sub_small
      (by rw [hre0I, hshsI]; unfold arfExpBound arfDivWorkLimbs biOpLimbLimit at *; omega)
      (by rw [hre0I, hshsI]; unfold arfExpBound arfDivWorkLimbs biOpLimbLimit at *; omega),
      hre0I, hshsI, hshN]; omega
  rw [hM] at hmLim
  refine ⟨hshN, hnoutLe, hreI,
    by rw [hreI, hshN]; unfold arfExpBound arfDivWorkLimbs biOpLimbLimit at *; omega,
    by rw [hreI, hshN]; unfold arfExpBound arfDivWorkLimbs biOpLimbLimit at *; omega⟩

private theorem arf_div_shift_neg_bounds {xe ye prec' shBv : BitVec 64} {bx by_ M : Nat}
    {zx zy : Int} (hM : M = arfDivWorkLimbs bx by_ prec'.toNat)
    (hmLim : M ≤ biOpLimbLimit / 2) (hbxLe : biLimbs zx ≤ bx) (hbyLe : biLimbs zy ≤ by_)
    (hxlo : -arfExpBound ≤ xe.toInt) (hxhi : xe.toInt ≤ arfExpBound)
    (hylo : -arfExpBound ≤ ye.toInt) (hyhi : ye.toInt ≤ arfExpBound)
    (hre0I : (xe - ye).toInt = xe.toInt - ye.toInt)
    (hshsI : shBv.toInt =
      (prec'.toNat + 2 : Int) + (natBitLen zy.natAbs : Int) - (natBitLen zx.natAbs : Int))
    (hshNeg : shBv.toInt < 0) :
    (0#64 - shBv).toNat = natBitLen zx.natAbs - natBitLen zy.natAbs - (prec'.toNat + 2) ∧
    arfShlLimbs (biLimbs (zy.natAbs : Int)) (0#64 - shBv).toNat ≤ M ∧
    ((xe - ye) + (0#64 - shBv)).toInt = (xe.toInt - ye.toInt) + ((0#64 - shBv).toNat : Int) ∧
    -(2 ^ 60 : Int) ≤ ((xe - ye) + (0#64 - shBv)).toInt ∧
    ((xe - ye) + (0#64 - shBv)).toInt ≤ 2 ^ 60 := by
  have hblxLt : natBitLen zx.natAbs ≤ 64 * bx := by have := natBitLen_le_64_mul_biLimbs zx; omega
  have hblyLt : natBitLen zy.natAbs ≤ 64 * by_ := by have := natBitLen_le_64_mul_biLimbs zy; omega
  rw [hM] at hmLim
  have hlshN : (0#64 - shBv).toNat =
      natBitLen zx.natAbs - natBitLen zy.natAbs - (prec'.toNat + 2) := by
    have hi := bv64_toInt_sub_small (a := 0#64) (c := shBv)
      (by rw [bv64_zero_toInt, hshsI]; unfold arfDivWorkLimbs biOpLimbLimit at hmLim; omega)
      (by rw [bv64_zero_toInt, hshsI]; unfold arfDivWorkLimbs biOpLimbLimit at hmLim; omega)
    have := (0#64 - shBv).toInt_eq_toNat_cond; rw [bv64_zero_toInt, hshsI] at hi
    unfold arfDivWorkLimbs biOpLimbLimit at hmLim; omega
  have hnoutLe : arfShlLimbs (biLimbs (zy.natAbs : Int)) (0#64 - shBv).toNat ≤ M := by
    rw [hlshN, hM, show biLimbs (zy.natAbs : Int) = biLimbs zy by simp [biLimbs]]
    unfold arfShlLimbs arfDivWorkLimbs; split <;> omega
  have hreI : ((xe - ye) + (0#64 - shBv)).toInt =
      (xe.toInt - ye.toInt) + ((0#64 - shBv).toNat : Int) := by
    have hlI := bv64_toInt_eq_toNat_of_lt (x := 0#64 - shBv)
      (by rw [hlshN]; unfold arfDivWorkLimbs biOpLimbLimit at hmLim; omega)
    rw [bv64_toInt_add_small
      (by rw [hre0I, hlI, hlshN]; unfold arfExpBound arfDivWorkLimbs biOpLimbLimit at *; omega)
      (by rw [hre0I, hlI, hlshN]; unfold arfExpBound arfDivWorkLimbs biOpLimbLimit at *; omega),
      hre0I, hlI]
  refine ⟨hlshN, hnoutLe, hreI,
    by rw [hreI, hlshN]; unfold arfExpBound arfDivWorkLimbs biOpLimbLimit at *; omega,
    by rw [hreI, hlshN]; unfold arfExpBound arfDivWorkLimbs biOpLimbLimit at *; omega⟩

private theorem arf_div_alloc3_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctx poolPtr scrPtr : BitVec 64} {scrCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hm : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ R) m)
    {kFail : Expr Val Cont rs}
    (hFail : ∀ sCur cCur m3,
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
        region scrPtr scrCap ⋆ R) m3 → wp Γ Q X kFail m3)
    {kOk : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hOk : ∀ wRem m3, 40 ≤ scrCap → scrPtr ≠ 0#64 →
      (cell64 scrPtr wRem ⋆ MagSlot (scrPtr + 8#64) ⋆ MagSlot (scrPtr + 24#64) ⋆
        cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆
        region (scrPtr + 40#64) (scrCap - 40) ⋆ R) m3 →
      wp Γ Q X (kOk (scrPtr, ()) (scrPtr + 8#64, ()) (scrPtr + 24#64, ())) m3) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
      (Arg.var ctx, Arg.imm 8, ()) fun p1 =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
        (Arg.var ctx, Arg.imm 16, ()) fun p2 =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
          (Arg.var ctx, Arg.imm 16, ()) fun p3 =>
          .group (sig := [[]]) (fun _ => .cons (fun _ => kFail) .nil) fun Js =>
            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var p1.1, Arg.imm 0, ()) } fun c1 =>
              .jnz (Arg.var c1.1) (.jump Js.1 ())
                (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var p2.1, Arg.imm 0, ()) } fun c2 =>
                  .jnz (Arg.var c2.1) (.jump Js.1 ())
                    (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                             args := (Arg.var p3.1, Arg.imm 0, ()) } fun c3 =>
                      .jnz (Arg.var c3.1) (.jump Js.1 ()) (kOk p1 p2 p3)))) m := by
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := poolPtr) (s0 := scrPtr)
    (c0 := scrCap) (R := R) hm
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 8) (by decide) (by decide)
    (by decide) ht0 fun p1 ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (by decide) (by decide)
    (by decide) ht1 fun p2 ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (by decide) (by decide)
    (by decide) ht2 fun p3 ok3 m3 h3T h3F ht3 => ?_
  refine wp_join0_same (ok3 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap58 ht3
    exact hFail sCur cCur m3 hmF
  intro _ hJaf
  obtain ⟨hn1, hn2, hn3⟩ := arf_div_ok3_nz h1T h2T h3T
  fbranch hp10 hp1Nz; · wp_unfold; exact hJaf (hn1 hp10)
  fbranch hp20 hp2Nz; · wp_unfold; exact hJaf (hn2 hp20)
  fbranch hp30 hp3Nz; · wp_unfold; exact hJaf (hn3 hp30)
  have hok3T : ok3 = true := arf_div_ok3_true hp1Nz hp2Nz hp3Nz h1F h2F h3F
  obtain ⟨hok2T, hp3Eq, _⟩ := h3T hok3T; obtain ⟨hok1T, hp2Eq, _⟩ := h2T hok2T
  obtain ⟨_, hp1Eq, hp1Ne0⟩ := h1T hok1T; obtain ⟨u3, h40Le, hu3Eq, hm3⟩ := ht3
  have hu3 : u3 = 40 := hu3Eq hok3T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hp1Eq
  simp only [Nat.zero_add, Nat.reduceAdd] at hp2Eq hp3Eq
  subst hu3; rcases hp1Eq.symm with rfl; subst hp2Eq; subst hp3Eq
  obtain ⟨wRem, hslots⟩ := arf_div_carve3 (by framecalc using hm3 : (region scrPtr 40 ⋆ _) m3)
  exact hOk wRem m3 h40Le hp1Ne0 (by framecalc using hslots)

private theorem arf_div_finish_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx poolPtr scrPtr res err x y xm xe xsp ym ye ysp rh qS re prec' : BitVec 64}
    {scrCap bx by_ precN M : Nat} {st st6 : PoolState} {zx zy zqS : Int}
    {vediv : Option Rat} {R : Mem 64 → Prop} {m9 : Mem 64}
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (h40Le : 40 ≤ scrCap) (hcap58 : scrCap < 2 ^ 58)
    (hwf6 : st6.Wf) (hExt6 : st.Extends st6) (hdenQS : BigInt.Denotes st6 qS zqS)
    (hMdef : M = arfDivWorkLimbs bx by_ precN)
    (hlimQS : biLimbs zqS ≤ M + 1) (hlen6 : st6.len ≤ st.len + 7 * M + 12)
    (hfreeM : 10 * M + 16 ≤ st.freeLimbs)
    (hwfX : ArfWord.Wf st xm xe xsp (.finite (dyadicVal zx xe.toInt)))
    (hwfY : ArfWord.Wf st ym ye ysp (.finite (dyadicVal zy ye.toInt)))
    (hcovSign : ArfRatErrCovers (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt)
      (.finite (dyadicVal zqS re.toInt)) vediv)
    (hm9 : (BiPool.At poolPtr st6 ⋆ cell64 scrPtr rh ⋆ MagAt (scrPtr + 8#64) vediv ⋆
      MagSlot (scrPtr + 24#64) ⋆ ArfSlot res ⋆ MagSlot err ⋆
      cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆
      region (scrPtr + 40#64) (scrCap - 40) ⋆
      cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆
      cell64 y ym ⋆ cell64 (y + 8#64) ye ⋆ cell64 (y + 16#64) ysp ⋆ R) m9)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (er : Option Rat) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
      st'.len ≤ st.len + arfDivCost bx by_ precN →
      (rc = 1#64 →
        (∀ qx qy, ArfVal.finite (dyadicVal zx xe.toInt) = ArfVal.finite qx →
          ArfVal.finite (dyadicVal zy ye.toInt) = ArfVal.finite qy →
          qy ≠ 0 → ArfRatErrCovers (qx / qy) vr er) →
        (ArbCtxAt ctx st' scrPtr scrCap ⋆ ArfAt st' res vr ⋆ MagAt err er ⋆
          ArfAt st' x (.finite (dyadicVal zx xe.toInt)) ⋆
          ArfAt st' y (.finite (dyadicVal zy ye.toInt)) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (ArbCtxAt ctx st' scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆
          ArfAt st' x (.finite (dyadicVal zx xe.toInt)) ⋆
          ArfAt st' y (.finite (dyadicVal zy ye.toInt)) ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "arf_set_round_fmpz_err"
      (Arg.var poolPtr, Arg.var res, Arg.var (scrPtr + 24#64),
        Arg.var qS, Arg.var re, Arg.var prec', ()) fun r =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var ctx, Arg.imm 8, ()) } fun p =>
          .store (Arg.var (t := i64) scrPtr) (Arg.var p.1)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var ctx, Arg.imm 16, ()) } fun p =>
              .store (Arg.var (t := i64) (BitVec.ofNat 64 scrCap)) (Arg.var p.1)
                (.ret (Arg.var r.1, ())))) .nil) fun Js =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                args := (Arg.var r.1, Arg.imm 0, ()) } fun p =>
          .jnz (Arg.var p.1)
            (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
              (Arg.var err, Arg.var (scrPtr + 24#64), Arg.var (scrPtr + 8#64), ()) fun _ =>
              .jump Js.1 ())
            (.jump Js.1 ())) m9 := by
  refine wp_call_spec hRound ?_; dsimp only [vals, Arg.val]
  refine ⟨st6, zqS, _, hwf6, hdenQS, by
      have := hExt6.2.2.1; unfold PoolState.freeLimbs at hfreeM ⊢; omega,
    by framecalc using hm9, fun ok st7 vr vernd m10 _ hwf7 hExt7 hlen7 => ?_⟩
  have hExtAll := PoolState.Extends.trans hExt6 hExt7
  have hlenAll : st7.len ≤ st.len + arfDivCost bx by_ precN := by
    unfold arfDivCost; rw [← hMdef]; omega
  constructor
  · intro h1 hcovRnd _ hm10; subst h1; dsimp only
    refine wp_join0 (fun m11 => ∃ veSum : Option Rat, magLe (magAddOpt vernd vediv) veSum ∧
      (BiPool.At poolPtr st7 ⋆ cell64 scrPtr rh ⋆ MagAt (scrPtr + 8#64) vediv ⋆
        MagAt (scrPtr + 24#64) vernd ⋆ ArfAt st7 res vr ⋆ MagAt err veSum ⋆
        cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆
        region (scrPtr + 40#64) (scrCap - 40) ⋆
        cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆
        cell64 y ym ⋆ cell64 (y + 8#64) ye ⋆ cell64 (y + 16#64) ysp ⋆ R) m11) ?_ ?_; rotate_left
    · intro _ hJ; fbranch _h hne; rotate_left; · exact absurd hne (by decide)
      refine wp_mag_add_at hMagAdd (by framecalc using hm10) fun veSum m11 hleSum hm11 => ?_
      wp_unfold; exact hJ m11 ⟨veSum, hleSum, by framecalc using hm11⟩
    intro _ m11 ⟨veSum, hleSum, hm11⟩; dsimp only [Blocks.get_here]
    have h1 := sep_mono (P' := MagSlot (scrPtr + 8#64)) (fun _ h => magAt_to_slot h)
      (by framecalc using hm11 : (MagAt (scrPtr + 8#64) vediv ⋆ _) m11)
    have h2 := sep_mono (P' := MagSlot (scrPtr + 24#64)) (fun _ h => magAt_to_slot h)
      (by framecalc using h1 : (MagAt (scrPtr + 24#64) vernd ⋆ _) m11)
    have h3 := arf_div_collapse3 (m := m11) h40Le hcap58 (by framecalc using h2)
    obtain ⟨hok1, hok2, hctxF⟩ := arf_div_restore_repack (m := m11) hcap58 hExtAll hwfX hwfY
      (by framecalc using h3)
    wp_unfold
    refine ⟨hok1, hok2, (hQ 1#64 st7 vr veSum _ (Or.inr rfl) hwf7 hExtAll hlenAll).1
      rfl (fun qx' qy' hqx hqy _ => ?_) (by framecalc using hctxF)⟩
    cases hqx; cases hqy; exact arfRatErrCovers_chain2 hcovSign hcovRnd hleSum
  · intro h0 hm10; subst h0; dsimp only
    refine wp_join0 (fun m11 => m11 = m10) ?_ ?_; rotate_left
    · intro _ hJ; fbranch h0' _h; · exact absurd rfl h0'
      wp_unfold; exact hJ m10 rfl
    intro _ m11 rfl; dsimp only [Blocks.get_here]
    have h1 := sep_mono (P' := MagSlot (scrPtr + 8#64)) (fun _ h => magAt_to_slot h)
      (by framecalc using hm10 : (MagAt (scrPtr + 8#64) vediv ⋆ _) m11)
    have h2 := arf_div_collapse3 (m := m11) h40Le hcap58 (by framecalc using h1)
    obtain ⟨hok1, hok2, hctxF⟩ := arf_div_restore_repack (m := m11) hcap58 hExtAll hwfX hwfY
      (by framecalc using h2)
    wp_unfold; exact ⟨hok1, hok2, (hQ 0#64 st7 vr vernd _ (Or.inl rfl) hwf7 hExtAll hlenAll).2
      rfl (by framecalc using hctxF)⟩

private theorem arf_div_shift_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {poolPtr ax ay xe ye prec' shBv re0 : BitVec 64} {bx by_ M : Nat}
    {st st1 st2 : PoolState} {zx zy : Int} {RF : Mem 64 → Prop} {m5 : Mem 64}
    (hShl : Γ.Has "arf_bi_shl" arfBiShlSpec)
    (hwf2 : st2.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2)
    (hlen1 : st1.len ≤ st.len + bx + 1) (hlen2 : st2.len ≤ st1.len + by_ + 1)
    (hdenAx : BigInt.Denotes st1 ax (zx.natAbs : Int))
    (hdenAy : BigInt.Denotes st2 ay (zy.natAbs : Int))
    (hM' : M = arfDivWorkLimbs bx by_ prec'.toNat)
    (hMlim : M ≤ biOpLimbLimit / 2) (hMge : bx + by_ + 4 ≤ M)
    (hfreeM : 10 * M + 16 ≤ st.freeLimbs) (hscrM : 6 * M + 4 ≤ st.scratch.length)
    (hbxLe : biLimbs zx ≤ bx) (hbyLe : biLimbs zy ≤ by_)
    (hzxNe : zx ≠ 0) (hzyNe : zy ≠ 0)
    (hxlo : -arfExpBound ≤ xe.toInt) (hxhi : xe.toInt ≤ arfExpBound)
    (hylo : -arfExpBound ≤ ye.toInt) (hyhi : ye.toInt ≤ arfExpBound)
    (hre0Eq : re0 = xe - ye) (hre0I : (xe - ye).toInt = xe.toInt - ye.toInt)
    (hshsI : shBv.toInt =
      (prec'.toNat + 2 : Int) + (natBitLen zy.natAbs : Int) - (natBitLen zx.natAbs : Int))
    (habsDiv : ((zx.natAbs : Int) : Rat) / ((zy.natAbs : Int) : Rat) *
      (2 : Rat) ^ (xe.toInt - ye.toInt) =
      (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt).abs)
    (hm5 : (BiPool.At poolPtr st2 ⋆ RF) m5)
    {kOk : Tup Val [i64, i64, i64] → Expr Val Cont rs}
    (hOk : ∀ num den re m6, (∃ (st3 : PoolState) (znum zden : Int),
      st3.Wf ∧ st2.Extends st3 ∧ st3.len ≤ st2.len + M + 1 ∧
      BigInt.Denotes st3 num znum ∧ BigInt.Denotes st3 den zden ∧
      0 < znum ∧ 0 < zden ∧ biLimbs znum ≤ M ∧ biLimbs zden ≤ M ∧
      -(2 ^ 60 : Int) ≤ re.toInt ∧ re.toInt ≤ 2 ^ 60 ∧
      (znum : Rat) / (zden : Rat) * (2 : Rat) ^ re.toInt =
        (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt).abs ∧
      (BiPool.At poolPtr st3 ⋆ RF) m6) → wp Γ Q X (kOk (num, den, re, ())) m6) :
    wp Γ Q X (.group (sig := [[i64, i64, i64]]) (fun _ => .cons (fun p => kOk p) .nil) fun Js =>
      .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p =>
      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
              args := (Arg.var shBv, Arg.var p.1, ()) } fun p =>
      .jnz (Arg.var p.1)
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arf_bi_shl"
          (Arg.var poolPtr, Arg.var ax, Arg.var shBv, ()) fun p =>
          .let_ { sig := [i64, i64], code := OpCode.sub i64,
                  args := (Arg.var re0, Arg.var shBv, ()) } fun p1 =>
          .jump Js.1 (Arg.var p.1, Arg.var ay, Arg.var p1.1, ()))
        (.group (sig := [[i64, i64]])
          (fun _ => .cons (fun p => .jump Js.1 (Arg.var ax, Arg.var p.1, Arg.var p.2.1, ())) .nil)
          fun Js2 =>
            .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p =>
            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                    args := (Arg.var shBv, Arg.var p.1, ()) } fun p =>
            .jnz (Arg.var p.1)
              (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p =>
               .let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.var p.1, Arg.var shBv, ()) } fun p =>
               Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arf_bi_shl"
                 (Arg.var poolPtr, Arg.var ay, Arg.var p.1, ()) fun p1 =>
                 .let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var re0, Arg.var p.1, ()) } fun p2 =>
                 .jump Js2.1 (Arg.var p1.1, Arg.var p2.1, ()))
              (.jump Js2.1 (Arg.var ay, Arg.var re0, ())))) m5 := by
  subst hre0Eq
  have hzxLimEq : biLimbs (zx.natAbs : Int) = biLimbs zx := by simp [biLimbs]
  have hzyLimEq : biLimbs (zy.natAbs : Int) = biLimbs zy := by simp [biLimbs]
  fjoin_vars (inv := fun num den re m6 => ∃ (st3 : PoolState) (znum zden : Int),
    st3.Wf ∧ st2.Extends st3 ∧ st3.len ≤ st2.len + M + 1 ∧
    BigInt.Denotes st3 num znum ∧ BigInt.Denotes st3 den zden ∧
    0 < znum ∧ 0 < zden ∧ biLimbs znum ≤ M ∧ biLimbs zden ≤ M ∧
    -(2 ^ 60 : Int) ≤ re.toInt ∧ re.toInt ≤ 2 ^ 60 ∧
    (znum : Rat) / (zden : Rat) * (2 : Rat) ^ re.toInt =
      (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt).abs ∧
    (BiPool.At poolPtr st3 ⋆ RF) m6)
  · intro h; exact hOk _ _ _ _ h
  fbranch hshPos hshLe0
  · obtain ⟨hshN, hnoutLe, hreI, hreLo, hreHi⟩ :=
      arf_div_shift_pos_bounds hM' hMlim hbxLe hbyLe hzxNe hxlo hxhi hylo hyhi hre0I hshsI hshPos
    refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, (zx.natAbs : Int), RF, hwf2, BigInt.Denotes.mono hExt2 hdenAx,
      fun _ _ _ _ => ⟨by unfold biOpLimbLimit at hMlim; unfold biMaxLimbs; omega, by
        have := hExt1.2.2.1; have := hExt2.2.2.1
        unfold PoolState.freeLimbs at hfreeM ⊢; omega⟩,
      hm5, fun num st3 m6 hwf3 hExt3 hlen3 hnonOom _ hnumSpec hm6 => ?_⟩
    dsimp only
    have hnumNz : num ≠ 0#64 := hnonOom (by omega)
      (fun h => by have := congrArg BitVec.toNat h; rw [hshN] at this; simp at this; omega)
      (by unfold biOpLimbLimit at hMlim; unfold biMaxLimbs; omega)
      (by rw [hExt2.2.2.2.1, hExt1.2.2.2.1]; omega)
    have hnumNeOom : num ≠ biOom := hnumNz
    simp only [hnumNeOom, ↓reduceIte] at hlen3
    wp_unfold
    refine hJ num ay _ m6 ⟨st3, (zx.natAbs : Int) * ((2 ^ shBv.toNat : Nat) : Int),
      (zy.natAbs : Int), hwf3, hExt3, by omega,
      hnumSpec.resolve_left hnumNz, BigInt.Denotes.mono hExt3 hdenAy,
      Int.mul_pos (by omega) (Int.natCast_pos.mpr (Nat.two_pow_pos _)), by omega,
      Nat.le_trans (biLimbs_mul_two_pow_le _ _) hnoutLe,
      by rw [hzyLimEq]; omega, hreLo, hreHi, by rw [hreI, arf_div_shift_pos_eq, habsDiv], hm6⟩
  refine wp_join_vars2 (fun den re m' => J (ax, den, re, ()) m')
    (fun _ _ _ _ hp => by dsimp only [Blocks.get_here]; wp_unfold; exact hp) ?_
  intro J2 hJ2
  fbranch hshNeg hshZero
  · obtain ⟨hlshN, hnoutLe, hreI, hreLo, hreHi⟩ :=
      arf_div_shift_neg_bounds hM' hMlim hbxLe hbyLe hxlo hxhi hylo hyhi hre0I hshsI hshNeg
    rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
    rw [wp_let_sub_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
    dsimp only [lift2, Arg.val]
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide]
    refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, (zy.natAbs : Int), RF, hwf2, hdenAy,
      fun _ _ _ _ => ⟨by unfold biOpLimbLimit at hMlim; unfold biMaxLimbs; omega, by
        have := hExt1.2.2.1; have := hExt2.2.2.1
        unfold PoolState.freeLimbs at hfreeM ⊢; omega⟩,
      hm5, fun den st3 m6 hwf3 hExt3 hlen3 hnonOom _ hdenSpec hm6 => ?_⟩
    dsimp only
    have hdenNz : den ≠ 0#64 := hnonOom (by omega)
      (fun h => by have := congrArg BitVec.toNat h; rw [hlshN] at this; simp at this; omega)
      (by unfold biOpLimbLimit at hMlim; unfold biMaxLimbs; omega)
      (by rw [hExt2.2.2.2.1, hExt1.2.2.2.1]; omega)
    have hdenNeOom : den ≠ biOom := hdenNz
    simp only [hdenNeOom, ↓reduceIte] at hlen3
    wp_unfold
    refine hJ2 den _ m6 (hJ ax den _ m6 ⟨st3, (zx.natAbs : Int),
      (zy.natAbs : Int) * ((2 ^ (0#64 - shBv).toNat : Nat) : Int), hwf3, hExt3,
      by omega, BigInt.Denotes.mono (PoolState.Extends.trans hExt2 hExt3) hdenAx,
      hdenSpec.resolve_left hdenNz, by omega,
      Int.mul_pos (by omega) (Int.natCast_pos.mpr (Nat.two_pow_pos _)),
      by rw [hzxLimEq]; omega, Nat.le_trans (biLimbs_mul_two_pow_le _ _) hnoutLe,
      hreLo, hreHi, by rw [hreI, arf_div_shift_neg_eq, habsDiv], hm6⟩)
  · wp_unfold; exact hJ2 ay (xe - ye) m5 (hJ ax ay (xe - ye) m5 ⟨st2, (zx.natAbs : Int),
      (zy.natAbs : Int), hwf2, PoolState.Extends.refl st2, by omega,
      BigInt.Denotes.mono hExt2 hdenAx, hdenAy,
      by omega, by omega, by rw [hzxLimEq]; omega, by rw [hzyLimEq]; omega,
      by rw [hre0I]; unfold arfExpBound at *; omega,
      by rw [hre0I]; unfold arfExpBound at *; omega, by rw [hre0I]; exact habsDiv, hm5⟩)

theorem arf_div_err_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec)
    (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hIsZero : Γ.Has "arf_is_zero" arfIsZeroSpec)
    (hSgn : Γ.Has "arf_sgn" arfSgnSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShl : Γ.Has "arf_bi_shl" arfBiShlSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModSpec)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hBiAdd : Γ.Has "bi_add" biAddSpec)
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec) :
    ∀ xs m Q X, arfDivErrSpec xs m Q X → Func.wp Γ arf_div_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, y, prec, ⟨⟩⟩ m Q X
    ⟨st, scrPtr, scrCap, bx, by_, vx, vy, R, hwf, hscrPos, hscrFit, hbx, hby,
      ⟨hmLim, hfree, hscr⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_div_err, arf_div_err_body]
  let M := arfDivWorkLimbs bx by_ prec.toNat
  have hMlim : M ≤ biOpLimbLimit / 2 := hmLim
  have hfreeM : 10 * M + 16 ≤ st.freeLimbs := hfree
  have hscrM : 6 * M + 4 ≤ st.scratch.length := hscr
  have hMge : bx + by_ + 4 ≤ M := by unfold M arfDivWorkLimbs; omega
  obtain ⟨poolPtr, hcap58, hmU⟩ :=
    arbCtx_unpack (by framecalc using hm : (ArbCtxAt ctx st scrPtr scrCap ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hmXu⟩ := arfAt_unpack (by framecalc using hmU : (ArfAt st x vx ⋆ _) m)
  obtain ⟨ym, ye, ysp, hwfY, hmXYu⟩ :=
    arfAt_unpack (by framecalc using hmXu : (ArfAt st y vy ⋆ _) m)
  have hldx0 : loadVal m i64 x = some xm := loadVal_cell64 (by framecalc using hmXYu)
  have hldx1 : loadVal m i64 (x + 8#64) = some xe := loadVal_cell64 (by framecalc using hmXYu)
  have hldx2 : loadVal m i64 (x + 16#64) = some xsp := loadVal_cell64 (by framecalc using hmXYu)
  have hldy0 : loadVal m i64 y = some ym := loadVal_cell64 (by framecalc using hmXYu)
  have hldy1 : loadVal m i64 (y + 8#64) = some ye := loadVal_cell64 (by framecalc using hmXYu)
  have hldy2 : loadVal m i64 (y + 16#64) = some ysp := loadVal_cell64 (by framecalc using hmXYu)
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmXYu), ?_⟩
  -- 1. Special cases: NaN, y = 0, inf/inf, x/inf, inf/y, 0/y
  refine wp_join0_same (vx = .nan ∨ vy = .nan) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; clear hmU hmXu hmXYu; fcall! hNan; fcall! hMagInf
    wp_unfold
    exact (hQ 1#64 st .nan none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) (by omega)).1
      rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (by framecalc)
  intro Jnan hJnan
  refine ⟨xsp, hldx2, ?_⟩; fbranch hxN _h
  · wp_unfold; exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxN))
  refine ⟨ysp, hldy2, ?_⟩; fbranch hyN _h
  · wp_unfold; exact hJnan (Or.inr ((arfWord_wf_nan_iff hwfY).mp hyN))
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, ArbCtxAt ctx st scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆ ArfAt st x vx ⋆ R,
    hwf, by framecalc using hm, ?_⟩
  dsimp only; fbranch hyZ hyNZ
  · clear hmU hmXu hmXYu; fcall! hNan; fcall! hMagInf; wp_unfold
    exact (hQ 1#64 st .nan none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) (by omega)).1
      rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (by framecalc)
  have hvyNe0 : vy ≠ .finite 0 := fun h0 => by
    rw [h0] at hyNZ; simp only [↓reduceIte] at hyNZ; exact absurd hyNZ (by decide)
  refine wp_join0_same (xsp = 0#64 ∨ ysp = 0#64) ?_ ?_; rotate_left
  · intro Jfin hJfin
    refine ⟨xsp, hldx2, ?_⟩; fbranch hxNF hxF
    · refine ⟨ysp, hldy2, ?_⟩; fbranch _h hyF
      · clear hmU hmXu hmXYu; fcall! hNan; fcall! hMagInf; wp_unfold
        exact (hQ 1#64 st .nan none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) (by omega)).1
          rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (by framecalc)
      · wp_unfold; exact hJfin (Or.inr hyF)
    · wp_unfold; exact hJfin (Or.inl hxF)
  intro _ _; dsimp only [Blocks.get_here]
  refine ⟨ysp, hldy2, ?_⟩; fbranch hyNF hyF
  · clear hmU hmXu hmXYu; fcall! hZero; fcall! hMagZero; wp_unfold
    refine (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
      (by omega)).1 rfl (fun _ _ _ hqy _ => by subst hqy; exact absurd hwfY.1 hyNF) (by framecalc)
  refine ⟨xsp, hldx2, ?_⟩; fbranch hxNF hxF
  · clear hm hmXu hmXYu; fcall! hSgn; fcall! hSgn
    refine wp_join0 (fun m1 => ∃ vr : ArfVal,
        (ArbCtxAt ctx st scrPtr scrCap ⋆ ArfAt st res vr ⋆ MagSlot err ⋆
          ArfAt st x vx ⋆ ArfAt st y vy ⋆ R) m1) ?_ ?_
    · intro _ m1 ⟨vr, hm1⟩; dsimp only [Blocks.get_here]; fcall! hMagInf; wp_unfold
      exact (hQ 1#64 st vr none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) (by omega)).1
        rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (by framecalc)
    intro Ji hJi; fbranch _h1 _h2
    · refine wp_call_spec hPosInf ?_; dsimp only [vals, Arg.val]
      refine ⟨st, cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
          region scrPtr scrCap ⋆ MagSlot err ⋆ ArfAt st x vx ⋆ ArfAt st y vy ⋆ R,
        hwf, by framecalc using hmU, fun m1 hm1 => by
          dsimp only; wp_unfold
          have h := arbCtx_pack (m := m1) hcap58 (by framecalc using hm1)
          exact hJi m1 ⟨.posInf, by framecalc using h⟩⟩
    · refine wp_call_spec hNegInf ?_; dsimp only [vals, Arg.val]
      refine ⟨st, cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
          region scrPtr scrCap ⋆ MagSlot err ⋆ ArfAt st x vx ⋆ ArfAt st y vy ⋆ R,
        hwf, by framecalc using hmU, fun m1 hm1 => by
          dsimp only; wp_unfold
          have h := arbCtx_pack (m := m1) hcap58 (by framecalc using hm1)
          exact hJi m1 ⟨.negInf, by framecalc using h⟩⟩
  obtain ⟨qx, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hxF
  obtain ⟨qy, rfl⟩ := (arfWord_wf_finite_iff hwfY).mp hyF
  obtain ⟨hxsp, zx, hdx, hzx0', hxlo, hxhi, rfl⟩ := hwfX
  obtain ⟨hysp, zy, hdy, hzy0', hylo, hyhi, rfl⟩ := hwfY
  have hwfX : ArfWord.Wf st xm xe xsp (.finite (dyadicVal zx xe.toInt)) :=
    ⟨hxsp, zx, hdx, hzx0', hxlo, hxhi, rfl⟩
  have hwfY : ArfWord.Wf st ym ye ysp (.finite (dyadicVal zy ye.toInt)) :=
    ⟨hysp, zy, hdy, hzy0', hylo, hyhi, rfl⟩
  have hzyNe : zy ≠ 0 := by intro h0; apply hvyNe0; rw [h0, dyadicVal_zero_mant]
  refine ⟨xm, hldx0, ?_⟩; fbranch hx0 hxNz
  · clear hmU hmXu hmXYu
    have hzx0 : zx = 0 := (BigInt.Denotes.eq_one_iff hdx).mp hx0
    fcall! hZero; fcall! hMagZero; wp_unfold
    refine (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
      (by omega)).1 rfl (fun qx' qy' hqx hqy _ => ?_) (by framecalc)
    cases hqx; cases hqy; dsimp only
    rw [hzx0, dyadicVal_zero_mant, Rat.div_def, Rat.zero_mul]
    exact arfRatErrCovers_refl 0
  have hzxNe : zx ≠ 0 := fun h0 => hxNz ((BigInt.Denotes.eq_one_iff hdx).mpr h0)
  have hbxLe : biLimbs zx ≤ bx := arfLimbsLe_extract hbx hldx0 hdx
  have hbyLe : biLimbs zy ≤ by_ := arfLimbsLe_extract hby hldy0 hdy
  let xCells := cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp
  let yCells := cell64 y ym ⋆ cell64 (y + 8#64) ye ⋆ cell64 (y + 16#64) ysp
  -- 2. Clamp `prec'`, allocate 3 scratch slots (`rem`, `ediv`, `ernd`)
  fjoin_vars (inv := fun prec' m1 => m = m1 ∧ prec'.toNat = max 1 prec.toNat); rotate_left
  · fbranch hp0 hpNz
    · wp_unfold; exact hJ 1#64 m ⟨rfl, by rw [bv64_eq_zero_toNat hp0]; decide⟩
    · wp_unfold; exact hJ prec m ⟨rfl, by have := bv64_ne_zero_toNat_pos hpNz; omega⟩
  rintro ⟨rfl, hprecEq⟩
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmXYu),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmXYu), ?_⟩
  refine arf_div_alloc3_wp hAlloc hcap58 hscrPos hscrFit
    (R := BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆ xCells ⋆ yCells ⋆ R)
    (by dsimp only [xCells, yCells]; framecalc using hmXYu)
    (fun sCur cCur m3 hmF => by
      wp_unfold
      obtain ⟨h1, h2, hctx⟩ := arf_div_restore_repack (m := m3)
        (P := ArfSlot res ⋆ MagSlot err ⋆ R) hcap58 (PoolState.Extends.refl st) hwfX hwfY
        (by dsimp only [xCells, yCells] at hmF; framecalc using hmF)
      exact ⟨h1, h2, (hQ 0#64 st .nan none _ (Or.inl rfl) hwf (PoolState.Extends.refl st)
        (by omega)).2 rfl (by framecalc using hctx)⟩)
    fun wRem m3 h40Le hp1Ne0 hmSlots0 => ?_
  let remP := scrPtr; let edivP := scrPtr + 8#64; let erndP := scrPtr + 24#64
  let DTail := cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
    cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆
    region (scrPtr + 40#64) (scrCap - 40) ⋆ xCells ⋆ yCells ⋆ R
  have hmSlots : (BiPool.At poolPtr st ⋆ cell64 remP wRem ⋆ MagSlot edivP ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DTail) m3 := by
    dsimp only [DTail, remP, edivP, erndP]; framecalc using hmSlots0
  clear hm hmU hmXu hmXYu hmSlots0
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨xm, loadVal_cell64 (by dsimp only [DTail, xCells] at hmSlots; framecalc using hmSlots),
    ?_⟩
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_load]; dsimp only [lift2, Arg.val]
  refine ⟨xe, loadVal_cell64 (by dsimp only [DTail, xCells] at hmSlots; framecalc using hmSlots),
    ?_⟩
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨ym, loadVal_cell64 (by dsimp only [DTail, yCells] at hmSlots; framecalc using hmSlots),
    ?_⟩
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_load]; dsimp only [lift2, Arg.val]
  refine ⟨ye, loadVal_cell64 (by dsimp only [DTail, yCells] at hmSlots; framecalc using hmSlots),
    ?_⟩
  fcall! hIsNeg; fcall! hIsNeg
  rw [wp_let_xor_eq]; dsimp only [lift2, Arg.val]
  -- 3. `ax = |zx|`, `ay = |zy|`
  fjoin_vars (inv := fun ax m4 => ∃ st1 : PoolState, st1.Wf ∧ st.Extends st1 ∧
    st1.len ≤ st.len + bx + 1 ∧ BigInt.Denotes st1 ax (zx.natAbs : Int) ∧
    (BiPool.At poolPtr st1 ⋆ cell64 remP wRem ⋆ MagSlot edivP ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DTail) m4); rotate_left
  · fbranch hxneg hxnn
    · have hzxN : zx < 0 := Classical.byContradiction fun h => by simp [h] at hxneg
      refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, zx, _, hwf, hdx, by omega,
        by framecalc using hmSlots, fun ax st1 m4 hwf1 hExt1 hlen1 _ hdenAx hm4 => ?_⟩
      dsimp only; wp_unfold
      exact hJ ax m4 ⟨st1, hwf1, hExt1, by omega,
        by rw [show (zx.natAbs : Int) = -zx by omega]; exact hdenAx,
        by dsimp only [DTail, remP, edivP, erndP, xCells, yCells]; framecalc using hm4⟩
    · have hzxNn : 0 ≤ zx := Classical.byContradiction fun h => by
        have hlt : zx < 0 := by omega
        simp [hlt] at hxnn
      wp_unfold; exact hJ xm m3 ⟨st, hwf, PoolState.Extends.refl st, by omega,
        by rw [show (zx.natAbs : Int) = zx by omega]; exact hdx, hmSlots⟩
  rintro ⟨st1, hwf1, hExt1, hlen1, hdenAx, hm4⟩
  fjoin_vars (inv := fun ay m5 => ∃ st2 : PoolState, st2.Wf ∧ st1.Extends st2 ∧
    st2.len ≤ st1.len + by_ + 1 ∧ BigInt.Denotes st2 ay (zy.natAbs : Int) ∧
    (BiPool.At poolPtr st2 ⋆ cell64 remP wRem ⋆ MagSlot edivP ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DTail) m5); rotate_left
  · fbranch hyneg hynn
    · have hzyN : zy < 0 := Classical.byContradiction fun h => by simp [h] at hyneg
      refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, zy, _, hwf1, BigInt.Denotes.mono hExt1 hdy, by
          have := hExt1.2.2.1; unfold PoolState.freeLimbs at hfreeM ⊢; omega,
        by framecalc using hm4, fun ay st2 m5 hwf2 hExt2 hlen2 _ hdenAy hm5 => ?_⟩
      dsimp only; wp_unfold
      exact hJ ay m5 ⟨st2, hwf2, hExt2, by omega,
        by rw [show (zy.natAbs : Int) = -zy by omega]; exact hdenAy,
        by dsimp only [DTail, remP, edivP, erndP, xCells, yCells]; framecalc using hm5⟩
    · have hzyNn : 0 ≤ zy := Classical.byContradiction fun h => by
        have hlt : zy < 0 := by omega
        simp [hlt] at hynn
      wp_unfold; exact hJ ym m4 ⟨st1, hwf1, PoolState.Extends.refl st1, by omega,
        by rw [show (zy.natAbs : Int) = zy by omega]; exact BigInt.Denotes.mono hExt1 hdy, hm4⟩
  rintro ⟨st2, hwf2, hExt2, hlen2, hdenAy, hm5⟩
  refine wp_join0_same False ?_ ?_; · intro _ hf; exact hf.elim
  intro _ _
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenAx)
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenAy)
  fcall! hBitlen; fcall! hBitlen
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_let_sub_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_let_sub_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  dsimp only [lift2, Arg.val]
  have hblxLt : natBitLen zx.natAbs ≤ 64 * bx := by have := natBitLen_le_64_mul_biLimbs zx; omega
  have hblyLt : natBitLen zy.natAbs ≤ 64 * by_ := by have := natBitLen_le_64_mul_biLimbs zy; omega
  have hprecLt : prec'.toNat < 2 ^ 30 := by unfold arfDivWorkLimbs biOpLimbLimit at hmLim; omega
  let shBv : BitVec 64 := (prec' + 2) + BitVec.ofNat 64 (natBitLen (zy.natAbs : Int).natAbs) -
    BitVec.ofNat 64 (natBitLen (zx.natAbs : Int).natAbs)
  have hshsI : shBv.toInt =
      (prec'.toNat + 2 : Int) + (natBitLen zy.natAbs : Int) - (natBitLen zx.natAbs : Int) :=
    arf_div_shs_toInt (prec' := prec') (bx := bx) (by_ := by_)
      hblxLt hblyLt (by unfold arfDivWorkLimbs biOpLimbLimit at hmLim; unfold biOpLimbLimit; omega)
  have hre0I : (xe - ye).toInt = xe.toInt - ye.toInt :=
    bv64_toInt_sub_small (by unfold arfExpBound at *; omega) (by unfold arfExpBound at *; omega)
  have habsDiv := dyadicVal_div_abs (zx := zx) (xe := xe.toInt) (ye := ye.toInt) hzyNe
  -- 4. Shift `ax` or `ay` by `sh_s = prec' + 2 + bl(y) - bl(x)`
  have hM' : M = arfDivWorkLimbs bx by_ prec'.toNat := by
    rw [hprecEq]; unfold M arfDivWorkLimbs; congr 2; omega
  refine arf_div_shift_wp hShl hwf2 hExt1 hExt2 hlen1 hlen2 hdenAx hdenAy hM' hMlim hMge
    hfreeM hscrM hbxLe hbyLe hzxNe hzyNe hxlo hxhi hylo hyhi rfl hre0I hshsI habsDiv
    (by framecalc using hm5 : (BiPool.At poolPtr st2 ⋆ (cell64 remP wRem ⋆ MagSlot edivP ⋆
      MagSlot erndP ⋆ ArfSlot res ⋆ MagSlot err ⋆ DTail)) m5)
    fun num den re m6 ⟨st3, znum, zden, hwf3, hExt3, hlen3, hdenNum, hdenDen, hnumPos, hdenPos,
      hlimNum, hlimDen, hreLo, hreHi, hdivAbsEq, hm6⟩ => ?_
  clear hM' hblxLt hblyLt hprecLt hshsI hre0I habsDiv hbxLe hbyLe hxlo hxhi hylo hyhi
    hxF hyF hxsp hysp hdx hdy hzx0' hzy0' hldx0 hldx1 hldx2 hldy0 hldy1 hldy2 hJnan hvyNe0
    hdenAx hdenAy hm5 hprecEq hscrPos hscrFit hbx hby hmLim hfree hscr
  refine wp_join0_same False ?_ ?_; · intro _ hf; exact hf.elim
  intro _ _
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenNum)
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenDen)
  obtain ⟨hokRem, hm6r⟩ :=
    store_cell64 1#64 (by framecalc using hm6 : (cell64 remP wRem ⋆ _) m6)
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨hokRem, ?_⟩
  -- 5. `bi_divmod`, round quotient to nearest, apply sign, final `arf_set_round_fmpz_err`
  refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, znum, zden, 1#64, _, hwf3, hdenNum, hdenDen,
    by unfold biOpLimbLimit at hMlim ⊢; omega, by unfold biOpLimbLimit at hMlim ⊢; omega,
    by have := hExt1.2.2.1; have := hExt2.2.2.1; have := hExt3.2.2.1
       unfold PoolState.freeLimbs at hfreeM ⊢; omega,
    by rw [hExt3.2.2.2.1, hExt2.2.2.2.1, hExt1.2.2.2.1]; omega,
    by unfold optCell64; simp only [hp1Ne0, ↓reduceIte]; framecalc using hm6r,
    fun h0 => by omega, fun _ qh rh st4 m7 hwf4 hExt4 hlen4 hqNz hdenQ hremD hm7 => ?_⟩
  dsimp only; simp only [optCell64, hp1Ne0, ↓reduceIte] at hlen4 hm7
  obtain ⟨hrNz, hdenR⟩ := hremD hp1Ne0
  fbranch h0 _h; · exact absurd h0 hqNz
  rw [wp_load]; dsimp only [Arg.val]; refine ⟨rh, loadVal_cell64 (by framecalc using hm7), ?_⟩
  have hqLim : biLimbs (znum.ediv zden) ≤ M :=
    Nat.le_trans (biLimbs_ediv_le _ _ (by omega)) hlimNum
  have hrLim : biLimbs (znum.emod zden) ≤ M :=
    Nat.le_trans (biLimbs_emod_le _ _ (by omega)) hlimDen
  fjoin_vars (inv := fun qF m8 => ∃ (st5 : PoolState) (zqF : Int) (vediv : Option Rat),
    st5.Wf ∧ st4.Extends st5 ∧ st5.len ≤ st4.len + 2 * M + 5 ∧
    BigInt.Denotes st5 qF zqF ∧ biLimbs zqF ≤ M + 1 ∧
    ArfRatErrCovers (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt).abs
      (.finite (dyadicVal zqF re.toInt)) vediv ∧
    (BiPool.At poolPtr st5 ⋆ cell64 remP rh ⋆ MagAt edivP vediv ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DTail) m8); rotate_left
  · fbranch hr0 hrNz'
    · have hremEq0 : znum.emod zden = 0 := (BigInt.Denotes.eq_one_iff hdenR).mp hr0
      fcall! hMagZero; wp_unfold
      refine hJ qh _ ⟨st4, znum.ediv zden, some 0, hwf4, PoolState.Extends.refl st4,
        by omega, hdenQ, by omega, ?_,
        by dsimp only [DTail, remP, edivP, erndP, xCells, yCells]; framecalc⟩
      rw [← hdivAbsEq, arf_div_exact_rem0 hdenPos hremEq0]; exact arfRatErrCovers_refl _
    have hremNe0 : znum.emod zden ≠ 0 :=
      fun h0 => hrNz' ((BigInt.Denotes.eq_one_iff hdenR).mpr h0)
    have hrShl : arfShlLimbs (biLimbs (znum.emod zden)) (1 : BitVec 64).toNat =
        biLimbs (znum.emod zden) + 1 := by
      unfold arfShlLimbs
      simp only [show (1 : BitVec 64).toNat = 1 from rfl, Nat.reduceDiv, Nat.reduceMod,
        ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte, Nat.add_zero]
    refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, znum.emod zden, _, hwf4, hdenR, fun _ _ _ _ =>
        ⟨by rw [hrShl]; unfold biOpLimbLimit at hMlim; unfold biMaxLimbs; omega, by
          rw [hrShl]
          have := hExt1.2.2.1; have := hExt2.2.2.1; have := hExt3.2.2.1; have := hExt4.2.2.1
          unfold PoolState.freeLimbs at hfreeM ⊢; omega⟩,
      by framecalc using hm7, fun r2 st4a m7a hwf4a hExt4a hlen4a hnonOom _ hr2Spec hm7a => ?_⟩
    dsimp only
    have hr2Nz : r2 ≠ 0#64 := hnonOom hremNe0 (by decide)
      (by rw [hrShl]; unfold biOpLimbLimit at hMlim; unfold biMaxLimbs; omega)
      (by rw [hExt4.2.2.2.1, hExt3.2.2.2.1, hExt2.2.2.2.1, hExt1.2.2.2.1, hrShl]; omega)
    have hr2NeOom : r2 ≠ biOom := hr2Nz
    simp only [hr2NeOom, ↓reduceIte, hrShl] at hlen4a
    fbranch h0 _h; · exact absurd h0 hr2Nz
    have hdenR2 := hr2Spec.resolve_left hr2Nz
    fjoin_vars (inv := fun q' m7b => ∃ st5 : PoolState, st5.Wf ∧ st4a.Extends st5 ∧
      st5.len ≤ st4a.len + M + 2 ∧
      BigInt.Denotes st5 q'
        (if zden ≤ 2 * znum.emod zden then znum.ediv zden + 1 else znum.ediv zden) ∧
      (BiPool.At poolPtr st5 ⋆ cell64 remP rh ⋆ MagSlot edivP ⋆ MagSlot erndP ⋆
        ArfSlot res ⋆ MagSlot err ⋆ DTail) m7b); rotate_left
    · fcall! hBiCmp
      fbranch hge hlt
      · rw [show (1 : BitVec 64).toNat = 1 from rfl] at hge
        have h2rGe : zden ≤ 2 * znum.emod zden := by
          have hc : ¬ znum.emod zden * 2 < zden := fun h => by
            have := (cmpInt64_lt_zero_iff_kit (znum.emod zden * ((2 ^ 1 : Nat) : Int)) zden).mpr
              (by simpa using h)
            have := (bv_slt_true_iff _ _).mp this; rw [bv64_zero_toInt] at this; omega
          omega
        refine wp_call_spec hBiAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨st4a, znum.ediv zden, 1, _, hwf4a, BigInt.Denotes.mono hExt4a hdenQ,
          BigInt.Denotes.one st4a, by unfold biOpLimbLimit at hMlim ⊢; omega,
          by rw [biLimbs_one]; unfold biOpLimbLimit; omega,
          by have := hExt1.2.2.1; have := hExt2.2.2.1; have := hExt3.2.2.1
             have := hExt4.2.2.1; have := hExt4a.2.2.1
             unfold PoolState.freeLimbs at hfreeM ⊢; rw [biLimbs_one]; omega,
          by rw [hExt4a.2.2.2.1, hExt4.2.2.2.1, hExt3.2.2.2.1, hExt2.2.2.2.1, hExt1.2.2.2.1,
               biLimbs_one]; omega,
          by framecalc using hm7a, fun q' st5 m7b hwf5 hExt5 hlen5 hq'Nz hdenQ' hm7b => ?_⟩
        dsimp only; fbranch h0 _h; · exact absurd h0 hq'Nz
        wp_unfold; exact hJ q' m7b ⟨st5, hwf5, hExt5, by rw [biLimbs_one] at hlen5; omega,
          by simp [h2rGe]; exact hdenQ',
          by dsimp only [DTail, remP, edivP, erndP, xCells, yCells]; framecalc using hm7b⟩
      · have h2rLt : ¬ zden ≤ 2 * znum.emod zden := by
          have := cmpInt64_toInt_lt_zero hlt; simp at this; omega
        wp_unfold; exact hJ qh m7a ⟨st4a, hwf4a, PoolState.Extends.refl st4a, by omega,
          by simp [h2rLt]; exact BigInt.Denotes.mono hExt4a hdenQ,
          by dsimp only [DTail, remP, edivP, erndP, xCells, yCells]; framecalc using hm7a⟩
    rintro ⟨st5, hwf5, hExt5, hlen5, hdenQ', hm7b⟩
    have hre1I : (re - BitVec.signExtend 64 (1 : BitVec 32)).toInt = re.toInt - 1 := by
      rw [bv64_toInt_sub_small (by rw [bv64_sext32_1_toInt]; omega)
        (by rw [bv64_sext32_1_toInt]; omega), bv64_sext32_1_toInt]
    rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
    rw [wp_let_sub_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
    dsimp only [lift2, Arg.val]
    fcall! hMagUi2Exp; wp_unfold
    rename_i veD m7c hleD _
    have hq'Lim : biLimbs
        (if zden ≤ 2 * znum.emod zden then znum.ediv zden + 1 else znum.ediv zden) ≤ M + 1 := by
      split
      · exact Nat.le_trans (biLimbs_add_le _ _) (by rw [biLimbs_one]; omega)
      · omega
    refine hJ q' m7c ⟨st5, _, veD, hwf5, PoolState.Extends.trans hExt4a hExt5,
      by omega, hdenQ', hq'Lim, ?_, by framecalc using hm⟩
    rw [← hdivAbsEq]
    refine arf_div_round_half hdenPos (Int.mul_ediv_add_emod znum zden).symm
      (Int.emod_nonneg _ (by omega))
      (by have := Int.emod_lt znum (by omega : zden ≠ 0)
          simpa [Int.natAbs_of_nonneg (by omega : 0 ≤ zden)] using this)
      _ rfl re.toInt
      (by rw [hre1I, show (1 : BitVec 64).toNat = 1 from rfl] at hleD; exact hleD)
  rintro ⟨st5, zqF, vediv, hwf5, hExt5, hlen5, hdenQF, hlimQF, hcovAbs, hm8⟩
  have hrnegIff : (((if zx < 0 then 1#64 else 0#64) ^^^ (if zy < 0 then 1#64 else 0#64)) ≠
      0#64) ↔ ((zx < 0) ≠ (zy < 0)) := by
    by_cases hx : zx < 0 <;> by_cases hy : zy < 0 <;> simp [hx, hy]
  fjoin_vars (inv := fun qS m9 => ∃ (st6 : PoolState) (zqS : Int),
    st6.Wf ∧ st5.Extends st6 ∧ st6.len ≤ st5.len + M + 2 ∧
    BigInt.Denotes st6 qS zqS ∧ biLimbs zqS ≤ M + 1 ∧
    ArfRatErrCovers (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt)
      (.finite (dyadicVal zqS re.toInt)) vediv ∧
    (BiPool.At poolPtr st6 ⋆ cell64 remP rh ⋆ MagAt edivP vediv ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DTail) m9); rotate_left
  · obtain ⟨hdivNeg, hdivPos⟩ :=
      dyadicVal_div_sign_eq (xe := xe.toInt) (ye := ye.toInt) hzxNe hzyNe
    fbranch hrnegNz hrneg0
    · refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st5, zqF, _, hwf5, hdenQF, by
          have := hExt1.2.2.1; have := hExt2.2.2.1; have := hExt3.2.2.1
          have := hExt4.2.2.1; have := hExt5.2.2.1
          unfold PoolState.freeLimbs at hfreeM ⊢; omega,
        by framecalc using hm8, fun qs st6 m9 hwf6 hExt6 hlen6 _ hdenNeg hm9 => ?_⟩
      dsimp only; wp_unfold
      exact hJ qs m9 ⟨st6, -zqF, hwf6, hExt6, by omega, hdenNeg,
        by rw [biLimbs_neg]; exact hlimQF,
        by rw [hdivNeg (hrnegIff.mp hrnegNz), dyadicVal_neg]
           exact arfRatErrCovers_neg hcovAbs,
        by dsimp only [DTail, remP, edivP, erndP, xCells, yCells]; framecalc using hm9⟩
    · have hsame : (zx < 0) ↔ (zy < 0) := by
        by_cases hx : zx < 0 <;> by_cases hy : zy < 0 <;> simp [hx, hy] at hrneg0 ⊢
      wp_unfold; exact hJ qF m8 ⟨st5, zqF, hwf5, PoolState.Extends.refl st5, by omega,
        hdenQF, hlimQF, by rwa [← hdivPos hsame] at hcovAbs, hm8⟩
  rintro ⟨st6, zqS, hwf6, hExt6, hlen6, hdenQS, hlimQS, hcovSign, hm9⟩
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenQS)
  exact arf_div_finish_wp hRound hMagAdd h40Le hcap58 hwf6
    (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2
      (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4
        (PoolState.Extends.trans hExt5 hExt6)))))
    hdenQS rfl hlimQS (by omega) hfreeM hwfX hwfY hcovSign
    (by dsimp only [DTail, remP, edivP, erndP, xCells, yCells] at hm9; framecalc using hm9) hQ

theorem arf_set_fmpq_err_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hSetFmpz : Γ.Has "arf_set_fmpz" arfSetFmpzSpec)
    (hDiv : Γ.Has "arf_div_err" arfDivErrSpec) :
    ∀ xs m Q X, arfSetFmpqErrSpec xs m Q X → Func.wp Γ arf_set_fmpq_err.body xs m Q X := by
  rintro ⟨ctx, res, err, qPtr, prec, ⟨⟩⟩ m Q X
    ⟨st, scrPtr, scrCap, q, R, hwf, hscrPos, hscrFit, hbud, hm, hQ⟩
  let _ := And.intro hNan hMagInf
  dsimp only [Func.wp, arf_set_fmpq_err, arf_set_fmpq_err_body]
  obtain ⟨poolPtr, hcap58, hmU⟩ :=
    arbCtx_unpack (by framecalc using hm : (ArbCtxAt ctx st scrPtr scrCap ⋆ _) m)
  obtain ⟨m1, m2, hu, hd, ⟨hn, hdv, hqCells, hdn, hdd⟩, hrest⟩ :=
    sep_iff.mp (by framecalc using hmU : (BigRat.AtRat st qPtr q ⋆ _) m)
  let qPair := cell64 qPtr hn ⋆ cell64 (qPtr + 8#64) hdv
  have hflat : (qPair ⋆ cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
      region scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆ R) m := by
    have h0 : (qPair ⋆ _) m := sep_iff.mpr ⟨m1, m2, hu, hd, hqCells, hrest⟩
    framecalc using h0
  have hrepackQ : ∀ {stF : PoolState} {P : Mem 64 → Prop} {mF : Mem 64}, st.Extends stF →
      (qPair ⋆ P) mF → (BigRat.AtRat stF qPtr q ⋆ P) mF := fun hExtF hmF => by
    obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hmF
    exact sep_iff.mpr ⟨ma, mb, hua, hda,
      ⟨hn, hdv, hma, BigInt.Denotes.mono hExtF hdn, BigInt.Denotes.mono hExtF hdd⟩, hmb⟩
  have hdenNe : hdv ≠ 1#64 := fun h1 => by
    have h0 : (q.den : Int) = 0 := (BigInt.Denotes.eq_one_iff hdd).mp h1
    have := q.den_pos; omega
  wp_unfold
  refine ⟨hdv, loadVal_cell64 (by dsimp only [qPair] at hflat; framecalc using hflat), ?_⟩
  fbranch hd0 _h; · exact absurd hd0 hdenNe
  refine ⟨scrPtr, loadVal_cell64 (by framecalc using hflat),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hflat), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := poolPtr) (s0 := scrPtr)
    (c0 := scrCap) (R := BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆ qPair ⋆ R)
    (by framecalc using hflat)
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 24) (by decide) (by decide)
    (by decide) ht0 fun aP ok1 mA h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 24) (by decide) (by decide)
    (by decide) ht1 fun bP ok2 mB h2T h2F ht2 => ?_
  refine wp_join0_same (ok2 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap58 ht2
    obtain ⟨hok1, hok2, hctx⟩ := arbCtx_restore_hdr (m := mB) hcap58 (by framecalc using hmF)
    exact ⟨hok1, hok2, (hQ 0#64 st .nan none _ (Or.inl rfl) hwf (PoolState.Extends.refl st)
      (by omega)).2 rfl (by
        have := hrepackQ (mF := storeMem (storeMem mB i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
          (BitVec.ofNat 64 scrCap)) (PoolState.Extends.refl st)
          (by dsimp only [qPair]; framecalc using hctx)
        framecalc using this)⟩
  intro Jf hJf
  fbranch ha0 haNz
  · wp_unfold; exact hJf (by cases ok2; rfl; exact absurd ha0 (h1T (h2T rfl).1).2.2)
  fbranch hb0 hbNz
  · wp_unfold; exact hJf (by cases ok2; rfl; exact absurd hb0 (h2T rfl).2.2)
  have hok2T : ok2 = true := by
    cases h2 : ok2
    · exfalso
      rcases h2F h2 with h1 | h0; rotate_left; exact hbNz h0
      rcases h1F h1 with h0 | h0; cases h0; exact haNz h0
    · rfl
  obtain ⟨hok1T, hbEq, _⟩ := h2T hok2T; obtain ⟨_, haEq, _⟩ := h1T hok1T
  obtain ⟨u2, h48Le, hu2Eq, hmB⟩ := ht2; have hu2 : u2 = 48 := hu2Eq hok2T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at haEq
  simp only [Nat.zero_add] at hbEq
  subst hu2; rcases haEq.symm with rfl; subst hbEq
  have hsp48 : region scrPtr 48 = (region scrPtr 24 ⋆ region (scrPtr + 24#64) 24) := by
    have h := region_split (a := scrPtr) (n1 := 24) (n2 := 24) (by decide)
    exact h
  have hmSlotAB : (ArfSlot scrPtr ⋆ ArfSlot (scrPtr + 24#64) ⋆ cell64 ctx poolPtr ⋆
      cell64 (ctx + 8#64) (scrPtr + 48#64) ⋆ cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 48)) ⋆
      region (scrPtr + 48#64) (scrCap - 48) ⋆ BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆
      qPair ⋆ R) mB := by
    rw [hsp48] at hmB
    have h1 := sep_mono (P' := ArfSlot scrPtr) (fun _ h => region24_to_arfSlot h)
      (by framecalc using hmB : (region scrPtr 24 ⋆ _) mB)
    have h2 := sep_mono (P' := ArfSlot (scrPtr + 24#64)) (fun _ h => region24_to_arfSlot h)
      (by framecalc using h1 : (region (scrPtr + 24#64) 24 ⋆ _) mB)
    dsimp only [qPair]; framecalc using h2
  refine wp_join0_same False ?_ ?_; · intro _ hf; exact hf.elim
  intro _ _
  wp_unfold
  refine ⟨hn, loadVal_cell64 (by dsimp only [qPair] at hmSlotAB; framecalc using hmSlotAB), ?_⟩
  refine wp_call_spec hSetFmpz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, q.num, _, hwf, hdn, by framecalc using hmSlotAB, fun mC hlimA hmC => ?_⟩
  dsimp only
  obtain ⟨am0, ae0, asp0, hwa0, hmCu⟩ :=
    arfAt_unpack (by framecalc using hmC : (ArfAt st scrPtr _ ⋆ _) mC)
  have hlda0 : loadVal mC i64 scrPtr = some am0 := loadVal_cell64 (by framecalc using hmCu)
  fbranch h0 _h; · exact absurd h0 (by decide)
  wp_unfold
  refine ⟨hdv, loadVal_cell64 (by framecalc using hmCu), ?_⟩
  refine wp_call_spec hSetFmpz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, (q.den : Int), _, hwf, hdd, by framecalc using hmCu, fun mD hlimB hmD => ?_⟩
  dsimp only; fbranch h0 _h; · exact absurd h0 (by decide)
  have hlda1 : loadVal mD i64 scrPtr = some am0 := loadVal_cell64 (by framecalc using hmD)
  have hlimA' := arfLimbsLe_mono_ext (PoolState.Extends.refl st) hlda0 hlda1 ⟨ae0, asp0, hwa0⟩ hlimA
  have hmDp := arfAt_pack (m := mD) hwa0 (by framecalc using hmD)
  have hscrPos2 : 0 < (scrPtr + 48#64).toNat := by
    rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hscrFit2 : (scrPtr + 48#64).toNat + (scrCap - 48) < 2 ^ 64 := by
    rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hctxD := arbCtx_pack (m := mD) (cap := scrCap - 48) (by omega) (by framecalc using hmDp :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 48#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 48)) ⋆
      BiPool.At poolPtr st ⋆ region (scrPtr + 48#64) (scrCap - 48) ⋆ _) mD)
  refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
  refine ⟨st, scrPtr + 48#64, scrCap - 48, biLimbs q.num, biLimbs (q.den : Int),
    .finite (q.num : Rat), .finite ((q.den : Int) : Rat), qPair ⋆ R,
    hwf, hscrPos2, hscrFit2, hlimA', hlimB, hbud, by dsimp only [qPair]; framecalc using hctxD,
    fun rc stF vr er mE _ hwfF hExtF hlenF => ?_⟩
  have hrestore : ∀ {P : Mem 64 → Prop} {mX : Mem 64},
      (ArbCtxAt ctx stF (scrPtr + 48#64) (scrCap - 48) ⋆
        ArfAt stF scrPtr (.finite (q.num : Rat)) ⋆
        ArfAt stF (scrPtr + 24#64) (.finite ((q.den : Int) : Rat)) ⋆ qPair ⋆ P) mX →
      storeOk mX i64 (ctx + 8#64) ∧
      storeOk (storeMem mX i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      (ArbCtxAt ctx stF scrPtr scrCap ⋆ BigRat.AtRat stF qPtr q ⋆ P)
        (storeMem (storeMem mX i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
          (BitVec.ofNat 64 scrCap)) := fun {P} {mX} hmX => by
    obtain ⟨pp, _, hmXu⟩ := arbCtx_unpack (by framecalc using hmX :
      (ArbCtxAt ctx stF (scrPtr + 48#64) (scrCap - 48) ⋆ _) mX)
    have h1 := arfAt_to_region24_sep (by framecalc using hmXu : (ArfAt stF scrPtr _ ⋆ _) mX)
    have h2 := arfAt_to_region24_sep
      (by framecalc using h1 : (ArfAt stF (scrPtr + 24#64) _ ⋆ _) mX)
    have h3 := region_merge_step (a := 24) (b := 24) (by decide)
      (by framecalc using h2 : (region scrPtr 24 ⋆ region (scrPtr + 24#64) 24 ⋆ _) mX)
    have h4 := region_merge_step (a := 48) (b := scrCap - 48) (by omega)
      (by framecalc using h3 : (region scrPtr 48 ⋆ region (scrPtr + 48#64) (scrCap - 48) ⋆ _) mX)
    rw [show 48 + (scrCap - 48) = scrCap by omega] at h4
    obtain ⟨hok1, hok2, hctxF⟩ := arbCtx_restore_hdr (m := mX) hcap58 (by framecalc using h4)
    exact ⟨hok1, hok2, by
      have := hrepackQ (mF := storeMem (storeMem mX i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) hExtF (by dsimp only [qPair]; framecalc using hctxF)
      framecalc using this⟩
  constructor
  · intro h1 hcov hmE; subst h1; dsimp only
    obtain ⟨hok1, hok2, hmFin⟩ := hrestore (mX := mE) (P := ArfAt stF res vr ⋆ MagAt err er ⋆ R)
      (by framecalc using hmE)
    wp_unfold
    refine ⟨hok1, hok2,
      (hQ 1#64 stF vr er _ (Or.inr rfl) hwfF hExtF hlenF).1 rfl ?_ (by framecalc using hmFin)⟩
    have hdNe : ((q.den : Int) : Rat) ≠ 0 := by
      rw [Rat.intCast_natCast]; exact Rat.ne_of_gt (Rat.natCast_pos.mpr q.den_pos)
    have h1 := hcov (q.num : Rat) ((q.den : Int) : Rat) rfl rfl hdNe
    dsimp only at h1; rwa [Rat.intCast_natCast, rat_num_div_den] at h1
  · intro h0 hmE; subst h0; dsimp only
    obtain ⟨hok1, hok2, hmFin⟩ := hrestore (mX := mE) (P := ArfSlot res ⋆ MagSlot err ⋆ R)
      (by framecalc using hmE)
    wp_unfold
    exact ⟨hok1, hok2,
      (hQ 0#64 stF vr er _ (Or.inl rfl) hwfF hExtF hlenF).2 rfl (by framecalc using hmFin)⟩

private theorem arf_sqrt_collapse2 {scrPtr : BitVec 64} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h32 : 32 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆
      region (scrPtr + 32#64) (scrCap - 32) ⋆ P) m) :
    (region scrPtr scrCap ⋆ P) m := by
  have hsp32 : region scrPtr 32 = (region scrPtr 16 ⋆ region (scrPtr + 16#64) 16) := by
    rw [show (32 : Nat) = 16 + 16 by decide, region_split (by decide)]
  have h1 := magSlot_to_region16_sep (by framecalc using hm : (MagSlot scrPtr ⋆ _) m)
  have h2 := magSlot_to_region16_sep (by framecalc using h1 : (MagSlot (scrPtr + 16#64) ⋆ _) m)
  have h3 : ((region scrPtr 16 ⋆ region (scrPtr + 16#64) 16) ⋆
      (region (scrPtr + 32#64) (scrCap - 32) ⋆ P)) m := by framecalc using h2
  rw [← hsp32] at h3
  have h4 := region_merge_step (a := 32) (b := scrCap - 32) (by omega)
    (by framecalc using h3 : (region scrPtr 32 ⋆ region (scrPtr + 32#64) (scrCap - 32) ⋆ P) m)
  rwa [show 32 + (scrCap - 32) = scrCap by omega] at h4

private theorem arf_sqrt_finish_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx poolPtr scrPtr res err x xm xe xsp sH u reBv prec' : BitVec 64}
    {scrCap bx precN M zu k : Nat} {st st1 st2 stB : PoolState} {z : Int}
    {R : Mem 64 → Prop} {mB : Mem 64}
    (hBiMul : Γ.Has "bi_mul" biMulSpec) (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (h32Le : 32 ≤ scrCap) (hcap58 : scrCap < 2 ^ 58)
    (hwfB : stB.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (hExtB : st2.Extends stB)
    (hdenU : BigInt.Denotes st1 u (zu : Int))
    (hdenR : BigInt.Denotes stB sH (Nat.sqrt zu : Int))
    (hMdef : M = arfSqrtWorkLimbs bx precN)
    (hMlim : M ≤ biOpLimbLimit / 2)
    (hfreeM : (32 * M + 2) * (3 * M + 5) + 6 * M + 8 ≤ st.freeLimbs)
    (hscrM : 6 * M + 4 ≤ st.scratch.length)
    (hrLim : biLimbs (Nat.sqrt zu : Int) ≤ M) (hkLe : k ≤ 32 * M)
    (hlen2B : st2.len ≤ st.len + 2 * M + 2)
    (hlenB : stB.len ≤ st2.len + (k + 1) * (3 * M + 5))
    (hwfX : ArfWord.Wf st xm xe xsp (.finite (dyadicVal z xe.toInt)))
    (hqEqZu : dyadicVal z xe.toInt = dyadicVal (zu : Int) (2 * reBv.toInt))
    (hmB : (BiPool.At poolPtr stB ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆
      ArfSlot res ⋆ MagSlot err ⋆
      cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆
      region (scrPtr + 32#64) (scrCap - 32) ⋆
      cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆ R) mB)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (er : Option Rat) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
      st'.len ≤ st.len + arfSqrtCost bx precN →
      (rc = 1#64 →
        (∀ q, ArfVal.finite (dyadicVal z xe.toInt) = ArfVal.finite q → 0 ≤ q →
          ArfRealErrCovers (cSqrt (CReal.ofRat q)) vr er) →
        (ArbCtxAt ctx st' scrPtr scrCap ⋆ ArfAt st' res vr ⋆ MagAt err er ⋆
          ArfAt st' x (.finite (dyadicVal z xe.toInt)) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (ArbCtxAt ctx st' scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆
          ArfAt st' x (.finite (dyadicVal z xe.toInt)) ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
      (Arg.var poolPtr, Arg.var sH, Arg.var sH, ()) fun p_2 =>
      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
              args := (Arg.var p_2.1, Arg.imm 0, ()) } fun p_3 =>
        .jnz (Arg.var p_3.1)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ctx, Arg.imm 8, ()) } fun p =>
            .store (Arg.var (t := i64) scrPtr) (Arg.var p.1)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var ctx, Arg.imm 16, ()) } fun p =>
                .store (Arg.var (t := i64) (BitVec.ofNat 64 scrCap)) (Arg.var p.1)
                  (.ret (Arg.imm 0, ()))))
          (.group (sig := [[]]) (fun _ => .cons (fun _ =>
            Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
              "arf_set_round_fmpz_err"
              (Arg.var poolPtr, Arg.var res, Arg.var (scrPtr + 16#64),
                Arg.var sH, Arg.var reBv, Arg.var prec', ()) fun p =>
              .group (sig := [[]]) (fun _ => .cons (fun _ =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var ctx, Arg.imm 8, ()) } fun p_6 =>
                  .store (Arg.var (t := i64) scrPtr) (Arg.var p_6.1)
                    (.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var ctx, Arg.imm 16, ()) } fun p_7 =>
                      .store (Arg.var (t := i64) (BitVec.ofNat 64 scrCap)) (Arg.var p_7.1)
                        (.ret (Arg.var p.1, ())))) .nil) fun Js =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                        args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
                  .jnz (Arg.var p.1)
                    (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
                      (Arg.var err, Arg.var (scrPtr + 16#64), Arg.var scrPtr, ()) fun _ =>
                      .jump Js.1 ())
                    (.jump Js.1 ())) .nil) fun Js =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_cmp"
              (Arg.var poolPtr, Arg.var p_2.1, Arg.var u, ()) fun p =>
              .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_4 =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                        args := (Arg.var p.1, Arg.var p_4.1, ()) } fun p =>
                  .jnz (Arg.var p.1)
                    (Expr.call (as := [i64]) (bs := []) "mag_zero"
                      (Arg.var scrPtr, ()) fun _ => .jump Js.1 ())
                    (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_set_ui_2exp_si"
                      (Arg.var scrPtr, Arg.imm 1, Arg.var reBv, ()) fun _ =>
                      .jump Js.1 ()))) mB := by
  let r := Nat.sqrt zu
  have hrLim' : biLimbs (r : Int) ≤ M := hrLim
  have hfreeB : 4 * M + 4 ≤ stB.freeLimbs := by
    have := hExt1.2.2.1; have := hExt2.2.2.1; have := hExtB.2.2.1
    unfold PoolState.freeLimbs at hfreeM ⊢
    have := Nat.mul_le_mul_right (3 * M + 5) (show k + 1 ≤ 32 * M + 2 by omega); omega
  refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
  refine ⟨stB, (r : Int), (r : Int), _, hwfB, hdenR, hdenR,
    by unfold biOpLimbLimit at hMlim ⊢; omega, by unfold biOpLimbLimit at hMlim ⊢; omega,
    by omega, by rw [hExtB.2.2.2.1, hExt2.2.2.2.1, hExt1.2.2.2.1]; omega,
    by framecalc using hmB, fun sq stC mC hwfC hExtC hlenC hsqNz hdenSq hmC => ?_⟩
  dsimp only; fbranch h0 _h; · exact absurd h0 hsqNz
  have hdenU' : BigInt.Denotes stC u (zu : Int) :=
    BigInt.Denotes.mono (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExtB hExtC)) hdenU
  refine wp_join0 (fun mD => ∃ vesq : Option Rat,
      (if r * r = zu then vesq = some 0 else magLe (some (dyadicVal 1 reBv.toInt)) vesq) ∧
      (BiPool.At poolPtr stC ⋆ MagAt scrPtr vesq ⋆ MagSlot (scrPtr + 16#64) ⋆
        ArfSlot res ⋆ MagSlot err ⋆
        cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆
        region (scrPtr + 32#64) (scrCap - 32) ⋆
        cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆ R) mD) ?_ ?_; rotate_left
  · intro J hJ
    refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨stC, (r : Int) * (r : Int), (zu : Int), _, hwfC, hdenSq, hdenU',
      by framecalc using hmC, ?_⟩
    dsimp only
    fbranch hsqEq hsqNe
    · have heqN : r * r = zu := by have := (cmpInt64_eq_zero_iff_kit _ _).mp hsqEq; omega
      fcall! hMagZero; wp_unfold
      exact hJ _ ⟨some 0, by simp [heqN], by framecalc⟩
    · have hneN : r * r ≠ zu := fun h => hsqNe ((cmpInt64_eq_zero_iff_kit _ _).mpr (by omega))
      fcall! hMagUi2Exp; wp_unfold
      refine hJ _ ⟨_, by simp [hneN]; simpa [show (1#64 : BitVec 64).toNat = 1 from rfl] using
        ‹magLe _ _›, by framecalc⟩
  intro _ mD ⟨vesq, hesqSpec, hmD⟩; dsimp only [Blocks.get_here]
  refine wp_call_spec hRound ?_; dsimp only [vals, Arg.val]
  refine ⟨stC, (r : Int), _, hwfC, BigInt.Denotes.mono hExtC hdenR,
    by have := hExtC.2.2.1; unfold PoolState.freeLimbs at hfreeB ⊢; omega,
    by framecalc using hmD, fun ok stD vr vernd mE _ hwfD hExtD hlenD => ?_⟩
  have hExtAll := PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2
    (PoolState.Extends.trans hExtB (PoolState.Extends.trans hExtC hExtD)))
  have hlenAll : stD.len ≤ st.len + arfSqrtCost bx precN := by
    unfold arfSqrtCost; dsimp only; rw [← hMdef]
    have := Nat.mul_le_mul_right (3 * M + 5) (show k + 1 ≤ 32 * M + 2 by omega); omega
  constructor
  · intro h1 hcovRnd _ hmE; subst h1; dsimp only
    refine wp_join0 (fun mF => ∃ veSum : Option Rat, magLe (magAddOpt vernd vesq) veSum ∧
      (BiPool.At poolPtr stD ⋆ MagAt scrPtr vesq ⋆ MagAt (scrPtr + 16#64) vernd ⋆
        ArfAt stD res vr ⋆ MagAt err veSum ⋆
        cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆
        region (scrPtr + 32#64) (scrCap - 32) ⋆
        cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆ R) mF) ?_ ?_; rotate_left
    · intro _ hJ; fbranch _h hne; rotate_left; · exact absurd hne (by decide)
      refine wp_mag_add_at hMagAdd (by framecalc using hmE) fun veSum mF hleSum hmF => ?_
      wp_unfold; exact hJ mF ⟨veSum, hleSum, by framecalc using hmF⟩
    intro _ mF ⟨veSum, hleSum, hmF⟩; dsimp only [Blocks.get_here]
    have h1 := sep_mono (P' := MagSlot scrPtr) (fun _ h => magAt_to_slot h)
      (by framecalc using hmF : (MagAt scrPtr vesq ⋆ _) mF)
    have h2 := sep_mono (P' := MagSlot (scrPtr + 16#64)) (fun _ h => magAt_to_slot h)
      (by framecalc using h1 : (MagAt (scrPtr + 16#64) vernd ⋆ _) mF)
    have h3 := arf_sqrt_collapse2 (m := mF) h32Le hcap58 (by framecalc using h2)
    obtain ⟨hok1, hok2, hctxF⟩ := arbCtx_restore_hdr (m := mF) hcap58 (by framecalc using h3)
    have hxP := arfAt_pack (m := storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) (ArfWord.Wf.mono hExtAll hwfX) (by framecalc using hctxF)
    wp_unfold
    refine ⟨hok1, hok2, (hQ 1#64 stD vr veSum _ (Or.inr rfl) hwfD hExtAll hlenAll).1
      rfl (fun q' hq _ => ?_) (by framecalc using hxP)⟩
    cases hq; rw [hqEqZu]
    exact arf_sqrt_real_covers (Nat.sqrt_le zu) (Nat.lt_succ_sqrt zu) hcovRnd hesqSpec hleSum
  · intro h0 hmE; subst h0; dsimp only
    refine wp_join0 (fun mF => mF = mE) ?_ ?_; rotate_left
    · intro _ hJ; fbranch h0' _h; · exact absurd rfl h0'
      wp_unfold; exact hJ mE rfl
    intro _ mF rfl; dsimp only [Blocks.get_here]
    have h1 := sep_mono (P' := MagSlot scrPtr) (fun _ h => magAt_to_slot h)
      (by framecalc using hmE : (MagAt scrPtr vesq ⋆ _) mF)
    have h2 := arf_sqrt_collapse2 (m := mF) h32Le hcap58 (by framecalc using h1)
    obtain ⟨hok1, hok2, hctxF⟩ := arbCtx_restore_hdr (m := mF) hcap58 (by framecalc using h2)
    have hxP := arfAt_pack (m := storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) (ArfWord.Wf.mono hExtAll hwfX) (by framecalc using hctxF)
    wp_unfold; exact ⟨hok1, hok2, (hQ 0#64 stD vr vernd _ (Or.inl rfl) hwfD hExtAll hlenAll).2
      rfl (by framecalc using hxP)⟩

theorem arf_sqrt_err_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec)
    (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hSgn : Γ.Has "arf_sgn" arfSgnSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShl : Γ.Has "arf_bi_shl" arfBiShlSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModSpec)
    (hBiAdd : Γ.Has "bi_add" biAddSpec)
    (hShr : Γ.Has "arf_bi_shr_rnd" arfBiShrRndSpec)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hBiMul : Γ.Has "bi_mul" biMulSpec)
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec) :
    ∀ xs m Q X, arfSqrtErrSpec xs m Q X → Func.wp Γ arf_sqrt_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, prec, ⟨⟩⟩ m Q X
    ⟨st, scrPtr, scrCap, bx, vx, R, hwf, hscrPos, hscrFit, hbx, ⟨hmLim, hfree, hscr⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_sqrt_err, arf_sqrt_err_body]
  let M := arfSqrtWorkLimbs bx prec.toNat
  have hMlim : M ≤ biOpLimbLimit / 2 := hmLim
  have hfreeM : (32 * M + 2) * (3 * M + 5) + 6 * M + 8 ≤ st.freeLimbs := hfree
  have hscrM : 6 * M + 4 ≤ st.scratch.length := hscr
  have hMge : bx + 5 ≤ M := by unfold M arfSqrtWorkLimbs; omega
  obtain ⟨poolPtr, hcap58, hmU⟩ :=
    arbCtx_unpack (by framecalc using hm : (ArbCtxAt ctx st scrPtr scrCap ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hmXu⟩ := arfAt_unpack (by framecalc using hmU : (ArfAt st x vx ⋆ _) m)
  have hldx0 : loadVal m i64 x = some xm := loadVal_cell64 (by framecalc using hmXu)
  have hldx1 : loadVal m i64 (x + 8#64) = some xe := loadVal_cell64 (by framecalc using hmXu)
  have hldx2 : loadVal m i64 (x + 16#64) = some xsp := loadVal_cell64 (by framecalc using hmXu)
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmXu), ?_⟩
  -- 1. Special cases: NaN, x < 0, +inf, 0
  refine wp_join0_same (vx = .nan ∨ arfSgnVal vx < 0) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; clear hmU hmXu; fcall! hNan; fcall! hMagInf; wp_unfold
    exact (hQ 1#64 st .nan none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) (by omega)).1
      rfl (fun _ _ _ => trivial) (by framecalc)
  intro Jnan hJnan
  refine ⟨xsp, hldx2, ?_⟩; fbranch hxN hxNN
  · wp_unfold; exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxN))
  refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
      ArfSlot res ⋆ MagSlot err ⋆ R, hwf, by framecalc using hmU, ?_⟩
  dsimp only
  have hsxI : (BitVec.ofInt 64 (arfSgnVal vx)).toInt = arfSgnVal vx := by
    cases vx with
    | finite q =>
      dsimp only [arfSgnVal]
      by_cases h1 : q < 0
      · simp only [h1, ↓reduceIte]; decide
      · simp only [h1, ↓reduceIte]; by_cases h2 : 0 < q <;> simp only [h2, ↓reduceIte] <;> decide
    | posInf => decide | negInf => decide | nan => decide
  fbranch hsLt hsGe; · rw [hsxI] at hsLt; wp_unfold; exact hJnan (Or.inr hsLt)
  rw [hsxI] at hsGe
  refine ⟨xsp, hldx2, ?_⟩; fbranch hxPI hxNPI
  · cases vx with
    | posInf =>
      clear hmU hmXu; fcall! hPosInf; fcall! hMagInf; wp_unfold
      exact (hQ 1#64 st .posInf none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) (by omega)).1
        rfl (fun _ h => nomatch h) (by framecalc)
    | finite _ => exact absurd (hxPI.symm.trans hwfX.1) (by decide)
    | negInf => exact absurd (hxPI.symm.trans hwfX.1) (by decide)
    | nan => exact absurd (hxPI.symm.trans hwfX.1) (by decide)
  obtain ⟨q, rfl⟩ : ∃ q, vx = .finite q := by
    cases vx with
    | finite q => exact ⟨q, rfl⟩ | posInf => exact absurd hwfX.1 hxNPI
    | negInf => simp [arfSgnVal] at hsGe | nan => exact absurd hwfX.1 hxNN
  obtain ⟨hxsp, z, hden, hz0', helo, hehi, rfl⟩ := hwfX
  have hwfX : ArfWord.Wf st xm xe xsp (.finite (dyadicVal z xe.toInt)) :=
    ⟨hxsp, z, hden, hz0', helo, hehi, rfl⟩
  refine ⟨xm, hldx0, ?_⟩; fbranch hx0 hxNz
  · clear hmU hmXu; have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hx0
    fcall! hZero; fcall! hMagZero; wp_unfold
    refine (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
      (by omega)).1 rfl (fun q' hq _ => ?_) (by framecalc)
    cases hq; rw [hz0, dyadicVal_zero_mant, cSqrt_zero_eq]
    exact ⟨Rat.le_refl,
      by rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]; exact CReal.le_refl _,
      by rw [Rat.add_zero]; exact CReal.le_refl _⟩
  have hzNe : z ≠ 0 := fun h0 => hxNz ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hzPos : 0 < z := by
    by_cases h : z < 0
    · have := (dyadicVal_lt_zero_iff z xe.toInt).mpr h; simp [arfSgnVal, this] at hsGe
    · omega
  have hbxLe : biLimbs z ≤ bx := arfLimbsLe_extract hbx hldx0 hden
  let xCells := cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp
  have hrepackX : ∀ {stF : PoolState} {P : Mem 64 → Prop} {mF : Mem 64}, st.Extends stF →
      (xCells ⋆ P) mF → (ArfAt stF x _ ⋆ P) mF := fun hExtF hmF =>
    arfAt_pack (ArfWord.Wf.mono hExtF hwfX) (by dsimp only [xCells] at hmF; framecalc using hmF)
  -- 2. Clamp `prec'`, allocate 2 scratch `mag` slots (`esq`, `ernd`)
  fjoin_vars (inv := fun prec' m1 => m = m1 ∧ prec'.toNat = max 1 prec.toNat); rotate_left
  · fbranch hp0 hpNz
    · wp_unfold; exact hJ 1#64 m ⟨rfl, by rw [bv64_eq_zero_toNat hp0]; decide⟩
    · wp_unfold; exact hJ prec m ⟨rfl, by have := bv64_ne_zero_toNat_pos hpNz; omega⟩
  rintro ⟨rfl, hprecEq⟩
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_load]; dsimp only [lift2, Arg.val]
  refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmXu), ?_⟩
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_load]; dsimp only [lift2, Arg.val]
  refine ⟨BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmXu), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := poolPtr) (s0 := scrPtr)
    (c0 := scrCap) (R := BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆ xCells ⋆ R)
    (by dsimp only [xCells]; framecalc using hmXu)
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (by decide) (by decide)
    (by decide) ht0 fun p1 ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (by decide) (by decide)
    (by decide) ht1 fun p2 ok2 m2 h2T h2F ht2 => ?_
  refine wp_join0_same (ok2 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap58 ht2
    obtain ⟨h1, h2, hctx⟩ := arbCtx_restore_hdr (m := m2) hcap58 (by framecalc using hmF)
    exact ⟨h1, h2, (hQ 0#64 st .nan none _ (Or.inl rfl) hwf (PoolState.Extends.refl st)
      (by omega)).2 rfl (by
        have := hrepackX (mF := storeMem (storeMem m2 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
          (BitVec.ofNat 64 scrCap)) (PoolState.Extends.refl st)
          (by dsimp only [xCells]; framecalc using hctx)
        framecalc using this)⟩
  intro Jaf hJaf
  fbranch hp10 hp1Nz
  · wp_unfold; exact hJaf (by cases ok2; rfl; exact absurd hp10 (h1T (h2T rfl).1).2.2)
  fbranch hp20 hp2Nz
  · wp_unfold; exact hJaf (by cases ok2; rfl; exact absurd hp20 (h2T rfl).2.2)
  have hok2T : ok2 = true := by
    cases h2 : ok2
    · exfalso
      rcases h2F h2 with h1 | h0; rotate_left; exact hp2Nz h0
      rcases h1F h1 with h0 | h0; cases h0; exact hp1Nz h0
    · rfl
  obtain ⟨hok1T, hp2Eq, _⟩ := h2T hok2T; obtain ⟨_, hp1Eq, _⟩ := h1T hok1T
  obtain ⟨u2, h32Le, hu2Eq, hm2⟩ := ht2; have hu2 : u2 = 32 := hu2Eq hok2T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hp1Eq
  simp only [Nat.zero_add] at hp2Eq
  subst hu2; rcases hp1Eq.symm with rfl; subst hp2Eq
  let esqP := scrPtr; let erndP := scrPtr + 16#64
  let STail := cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
    cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆
    region (scrPtr + 32#64) (scrCap - 32) ⋆ xCells ⋆ R
  have hmSlots : (BiPool.At poolPtr st ⋆ MagSlot esqP ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ STail) m2 := by
    have hsp32 : region scrPtr 32 = (region scrPtr 16 ⋆ region (scrPtr + 16#64) 16) :=
      region_split (a := scrPtr) (n1 := 16) (n2 := 16) (by decide)
    rw [hsp32] at hm2
    have h1 := sep_mono (P' := MagSlot esqP) (fun _ h => region16_to_magSlot h)
      (by framecalc using hm2 : (region esqP 16 ⋆ _) m2)
    have h2 := sep_mono (P' := MagSlot erndP) (fun _ h => region16_to_magSlot h)
      (by framecalc using h1 : (region erndP 16 ⋆ _) m2)
    dsimp only [STail, esqP, erndP, xCells]; framecalc using h2
  clear hm hmU hmXu hm2
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨xm, loadVal_cell64 (by dsimp only [STail, xCells] at hmSlots; framecalc using hmSlots),
    ?_⟩
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_load]; dsimp only [lift2, Arg.val]
  refine ⟨xe, loadVal_cell64 (by dsimp only [STail, xCells] at hmSlots; framecalc using hmSlots),
    ?_⟩
  -- 3. Scale `u = z * 2^sh` with `xe - sh` even, `re = (xe - sh) / 2`, `s0 = 2^((bl(u)+1)/2)`
  fcall! hBitlen
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_let_mul_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  dsimp only [lift2, Arg.val]
  have hprecLt : prec'.toNat < 2 ^ 30 := by unfold arfSqrtWorkLimbs biOpLimbLimit at hmLim; omega
  have hblzLe : natBitLen z.natAbs ≤ 64 * bx := by have := natBitLen_le_64_mul_biLimbs z; omega
  have hneedI : ((2 : BitVec 64) * (prec' + 2)).toInt = (2 * (prec'.toNat + 2) : Int) := by
    have hN : ((2 : BitVec 64) * (prec' + 2)).toNat = 2 * (prec'.toNat + 2) := by
      rw [BitVec.toNat_mul, BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [bv64_toInt_eq_toNat_of_lt (by rw [hN]; omega), hN]; omega
  have hbxI : (BitVec.ofNat 64 (natBitLen z.natAbs)).toInt = (natBitLen z.natAbs : Int) :=
    bv64_toInt_ofNat_small (by unfold arfSqrtWorkLimbs biOpLimbLimit at hmLim; omega)
  fjoin_vars (inv := fun sh0 ml =>
    m2 = ml ∧ 0 ≤ sh0.toInt ∧ sh0.toInt ≤ 2 * (prec'.toNat + 2 : Int)); rotate_left
  · fbranch hgt hle
    · rw [hneedI, hbxI] at hgt
      have hsubI : ((2 : BitVec 64) * (prec' + 2) - BitVec.ofNat 64 (natBitLen z.natAbs)).toInt =
          2 * (prec'.toNat + 2 : Int) - (natBitLen z.natAbs : Int) := by
        rw [bv64_toInt_sub_small
          (by rw [hneedI, hbxI]; unfold arfSqrtWorkLimbs biOpLimbLimit at hmLim; omega)
          (by rw [hneedI, hbxI]; unfold arfSqrtWorkLimbs biOpLimbLimit at hmLim; omega),
          hneedI, hbxI]
      wp_unfold; exact hJ _ m2 ⟨rfl, by rw [hsubI]; omega, by rw [hsubI]; omega⟩
    · wp_unfold; exact hJ 0#64 m2 ⟨rfl, by rw [bv64_zero_toInt]; omega,
        by rw [bv64_zero_toInt]; omega⟩
  rintro ⟨rfl, hsh0Ge, hsh0Le⟩
  fjoin_vars (inv := fun sh ml => m2 = ml ∧ 0 ≤ sh.toInt ∧
    sh.toInt ≤ 2 * (prec'.toNat + 2 : Int) + 1 ∧ (xe - sh) &&& 1#64 = 0#64); rotate_left
  · fbranch hodd hev
    · have hsh1I : (sh0 + BitVec.signExtend 64 (1 : BitVec 32)).toInt = sh0.toInt + 1 := by
        rw [bv64_toInt_add_small (by rw [bv64_sext32_1_toInt]; omega)
          (by rw [bv64_sext32_1_toInt]; omega), bv64_sext32_1_toInt]
      wp_unfold; exact hJ _ m2 ⟨rfl, by omega, by omega, bv64_sub_add1_even hodd⟩
    · wp_unfold; exact hJ sh0 m2 ⟨rfl, hsh0Ge, by omega, hev⟩
  rintro ⟨rfl, hshGe, hshLe, heven⟩
  have hshN : sh.toNat = sh.toInt.toNat := by have := sh.toInt_eq_toNat_cond; omega
  have hxeSubI : (xe - sh).toInt = xe.toInt - sh.toInt :=
    bv64_toInt_sub_small (by unfold arfExpBound at *; omega) (by unfold arfExpBound at *; omega)
  have hre2 : 2 * ((xe - sh).sdiv (BitVec.signExtend 64 (2 : BitVec 32))).toInt =
      xe.toInt - (sh.toNat : Int) := by
    rw [bv64_sext32_2]
    have := bv64_sdiv2_even (a := xe - sh) (by rw [hxeSubI]; unfold arfExpBound at *; omega) heven
    omega
  let reBv := (xe - sh).sdiv (BitVec.signExtend 64 (2 : BitVec 32))
  rw [wp_let_sub_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
  dsimp only [lift2, Arg.val]
  rw [wp_let_sdiv_eq]; refine ⟨bv64_sdivDefined_two (xe - sh), ?_⟩
  dsimp only [Arg.val]
  have hnoutU : arfShlLimbs (biLimbs z) sh.toNat ≤ M - 2 := by
    unfold arfShlLimbs M arfSqrtWorkLimbs; split <;> omega
  refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
  refine ⟨st, z, _, hwf, hden, fun _ _ _ _ =>
      ⟨by unfold biOpLimbLimit at hMlim; unfold biMaxLimbs; omega, by
        unfold PoolState.freeLimbs at hfreeM ⊢; omega⟩,
    by framecalc using hmSlots, fun u st1 m3 hwf1 hExt1 hlen1 _ _ huSpec hm3 => ?_⟩
  dsimp only; fbranch hu0 huNz'
  · have hm3c := arf_sqrt_collapse2 (m := m3) h32Le hcap58 (by framecalc using hm3)
    obtain ⟨hok1, hok2, hctxF⟩ :=
      arbCtx_restore_hdr (m := m3) hcap58 (by framecalc using hm3c)
    have huEqOom : u = biOom := hu0
    simp only [huEqOom, ↓reduceIte] at hlen1
    wp_unfold; exact ⟨hok1, hok2, (hQ 0#64 st1 .nan none _ (Or.inl rfl) hwf1 hExt1
      (by omega)).2 rfl
      (by have := hrepackX (mF := storeMem (storeMem m3 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
            (BitVec.ofNat 64 scrCap)) hExt1 (by dsimp only [xCells]; framecalc using hctxF)
          framecalc using this)⟩
  have huNeOom : u ≠ biOom := huNz'
  simp only [huNeOom, ↓reduceIte] at hlen1
  have hdenU := huSpec.resolve_left huNz'
  let zu : Nat := z.natAbs * 2 ^ sh.toNat
  have hzuEq : (zu : Int) = z * ((2 ^ sh.toNat : Nat) : Int) := by
    dsimp only [zu]; rw [Int.natCast_mul, show (z.natAbs : Int) = z by omega]
  have hzuPos : 1 ≤ zu := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hlimU : biLimbs (zu : Int) ≤ M := by
    rw [hzuEq]; exact Nat.le_trans (biLimbs_mul_two_pow_le z sh.toNat) (by omega)
  have hbuLe : natBitLen zu ≤ 64 * (M - 2) := by
    have h1 : natBitLen zu ≤ 64 * biLimbs (zu : Int) := by
      simpa using natBitLen_le_64_mul_biLimbs (zu : Int)
    have h2 : biLimbs (zu : Int) ≤ M - 2 := by
      rw [hzuEq]; exact Nat.le_trans (biLimbs_mul_two_pow_le z sh.toNat) hnoutU
    omega
  have hqEqZu : dyadicVal z xe.toInt = dyadicVal (zu : Int) (2 * reBv.toInt) := by
    rw [hzuEq, hre2]; exact (dyadicVal_shift_int z sh.toNat xe.toInt).symm
  fcall! hBitlen
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_let_lshr_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  dsimp only [lift2, Arg.val]
  have hkN : ((BitVec.ofNat 64 (natBitLen (z * ((2 ^ sh.toNat : Nat) : Int)).natAbs) +
      (1 : BitVec 64)) >>> ((1 : BitVec 64).toNat % 64)).toNat = (natBitLen zu + 1) / 2 := by
    have habs : (z * ((2 ^ sh.toNat : Nat) : Int)).natAbs = zu := by rw [← hzuEq]; rfl
    rw [habs, show ((1 : BitVec 64).toNat % 64) = 1 from rfl, bv64_shr_toNat_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hMlim; omega),
      Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hMlim; omega)]
  let k := (natBitLen zu + 1) / 2
  have hkLe : k ≤ 32 * M := by omega
  have hnoutS : arfShlLimbs (biLimbs 1) ((natBitLen zu + 1) / 2) ≤ M := by
    rw [biLimbs_one]; unfold arfShlLimbs; split <;> omega
  refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, 1, _, hwf1, BigInt.Denotes.one st1, fun _ _ _ _ =>
      ⟨by rw [hkN]; unfold biOpLimbLimit at hMlim; unfold biMaxLimbs; omega, by
        rw [hkN]; have := hExt1.2.2.1; unfold PoolState.freeLimbs at hfreeM ⊢; omega⟩,
    by framecalc using hm3, fun s0H st2 m4 hwf2 hExt2 hlen2 _ _ hs0Spec hm4 => ?_⟩
  dsimp only; fbranch hs00 hs0Nz
  · have hm4c := arf_sqrt_collapse2 (m := m4) h32Le hcap58 (by framecalc using hm4)
    obtain ⟨hok1, hok2, hctxF⟩ :=
      arbCtx_restore_hdr (m := m4) hcap58 (by framecalc using hm4c)
    have hs0EqOom : s0H = biOom := hs00
    simp only [hs0EqOom, ↓reduceIte] at hlen2
    wp_unfold; exact ⟨hok1, hok2, (hQ 0#64 st2 .nan none _ (Or.inl rfl) hwf2
      (PoolState.Extends.trans hExt1 hExt2)
      (by change st2.len ≤ st.len + ((32 * M + 2) * (3 * M + 5) + 6 * M + 8); omega)).2
      rfl (by have := hrepackX (mF := storeMem (storeMem m4 i64 (ctx + 8#64) scrPtr) i64
                (ctx + 16#64) (BitVec.ofNat 64 scrCap))
                (PoolState.Extends.trans hExt1 hExt2)
                (by dsimp only [xCells]; framecalc using hctxF)
              framecalc using this)⟩
  have hs0NeOom : s0H ≠ biOom := hs0Nz
  simp only [hs0NeOom, ↓reduceIte] at hlen2
  have hdenS0 := hs0Spec.resolve_left hs0Nz; rw [hkN, Int.one_mul] at hdenS0
  have hlen2B : st2.len ≤ st.len + 2 * M + 2 := by rw [hkN] at hlen2; omega
  obtain ⟨hs0Pos, hrLeS0, hblDiff0⟩ := newton_sqrt_init_bounds hzuPos
  let r := Nat.sqrt zu
  -- 4. Newton iteration loop -> `s = Nat.sqrt zu`, then residual check + final round
  let LpSt := PoolState × BitVec 64 × Nat
  let BrkSt := PoolState × BitVec 64
  let lpInv : LpSt → Mem 64 → Prop := fun ⟨stL, sH, zs⟩ ml =>
    stL.Wf ∧ st2.Extends stL ∧ BigInt.Denotes stL sH (zs : Int) ∧ 1 ≤ zs ∧ r ≤ zs ∧ zs ≤ 2 ^ k ∧
    stL.len + (natBitLen (zs - r) + 1) * (3 * M + 5) ≤ st2.len + (k + 1) * (3 * M + 5) ∧
    (BiPool.At poolPtr stL ⋆ MagSlot esqP ⋆ MagSlot erndP ⋆ ArfSlot res ⋆ MagSlot err ⋆ STail) ml
  let brkInv : BrkSt → Mem 64 → Prop := fun ⟨stB, sH⟩ ml =>
    stB.Wf ∧ st2.Extends stB ∧ BigInt.Denotes stB sH (r : Int) ∧
    stB.len ≤ st2.len + (k + 1) * (3 * M + 5) ∧
    (BiPool.At poolPtr stB ⋆ MagSlot esqP ⋆ MagSlot erndP ⋆ ArfSlot res ⋆ MagSlot err ⋆ STail) ml
  refine wp_while_break_state
    (projBrk := fun b : BrkSt => (b.2, ())) (BrkPost := brkInv)
    (projLp := fun a : LpSt => (a.2.1, ())) (μ := fun a : LpSt => natBitLen (a.2.2 - r))
    (Inv := lpInv) ?_ ?_ ?_
  · rintro _ ⟨stB, sH⟩ mB ⟨hwfB, hExtB, hdenR, hlenB, hmB⟩
    dsimp only [Blocks.get_here]
    have hrLim : biLimbs (r : Int) ≤ M :=
      Nat.le_trans (biLimbs_le_of_natAbs_le (b := ((2 ^ k : Nat) : Int)) (by simpa using hrLeS0))
        (by simpa [k] using Nat.le_trans (biLimbs_mul_two_pow_le 1 k) hnoutS)
    exact arf_sqrt_finish_wp hBiMul hBiCmp hMagZero hMagUi2Exp hRound hMagAdd
      h32Le hcap58 hwfB hExt1 hExt2 hExtB (by rwa [hzuEq]) hdenR rfl hMlim hfreeM hscrM
      hrLim hkLe hlen2B hlenB hwfX hqEqZu
      (by dsimp only [STail, esqP, erndP, xCells] at hmB; framecalc using hmB) hQ
  · rintro _ _ ⟨stL, sH, zs⟩ ml hBrk hBack
      ⟨hwfL, hExtL, hdenS, hzsPos, hrLeZs, hzsLe, hlenL, hml⟩
    dsimp only [Blocks.get_here]
    rw [wp_jnz]; simp only [Arg.val]; refine ⟨fun _ => ?_, fun hf => by cases hf⟩
    have hsLim : biLimbs (zs : Int) ≤ M :=
      Nat.le_trans (biLimbs_le_of_natAbs_le (b := ((2 ^ k : Nat) : Int)) (by simpa using hzsLe))
        (by simpa [k] using Nat.le_trans (biLimbs_mul_two_pow_le 1 k) hnoutS)
    have hfreeL : 3 * M + 5 + (4 * M + 4) ≤ stL.freeLimbs := by
      have := hExt1.2.2.1; have := hExt2.2.2.1; have := hExtL.2.2.1
      unfold PoolState.freeLimbs at hfreeM ⊢
      have := Nat.mul_le_mul_right (3 * M + 5) (show k + 1 ≤ 32 * M + 2 by omega)
      have := Nat.le_mul_of_pos_left (3 * M + 5) (show 0 < natBitLen (zs - r) + 1 by omega)
      omega
    have hdenUL : BigInt.Denotes stL u (zu : Int) := by
      rw [hzuEq]; exact BigInt.Denotes.mono (PoolState.Extends.trans hExt2 hExtL) hdenU
    have h0eq : (0 : BitVec 64) = 0#64 := rfl
    refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
    refine ⟨stL, (zu : Int), (zs : Int), 0#64, _, hwfL, hdenUL, hdenS,
      by unfold biOpLimbLimit at hMlim ⊢; omega, by unfold biOpLimbLimit at hMlim ⊢; omega,
      by omega, by rw [hExtL.2.2.2.1, hExt2.2.2.2.1, hExt1.2.2.2.1]; omega,
      by unfold optCell64; simp only [h0eq, ↓reduceIte]; framecalc using hml, fun h0 => by omega,
      fun _ qH _ stL1 mL1 hwfL1 hExtL1 hlenL1 hqNz hdenQ _ hmL1 => ?_⟩
    dsimp only; simp only [optCell64, h0eq, ↓reduceIte] at hlenL1 hmL1
    fbranch h0 _h; · exact absurd h0 hqNz
    have hqLim : biLimbs ((zu / zs : Nat) : Int) ≤ M :=
      Nat.le_trans (biLimbs_ediv_le (zu : Int) (zs : Int) (by omega)) hlimU
    refine wp_call_spec hBiAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨stL1, (zs : Int), ((zu / zs : Nat) : Int), _, hwfL1,
      BigInt.Denotes.mono hExtL1 hdenS, hdenQ,
      by unfold biOpLimbLimit at hMlim ⊢; omega, by unfold biOpLimbLimit at hMlim ⊢; omega,
      by have := hExtL1.2.2.1; unfold PoolState.freeLimbs at hfreeL ⊢; omega,
      by rw [hExtL1.2.2.2.1, hExtL.2.2.2.1, hExt2.2.2.2.1, hExt1.2.2.2.1]; omega,
      by framecalc using hmL1, fun sumH stL2 mL2 hwfL2 hExtL2 hlenL2 hsumNz hdenSum hmL2 => ?_⟩
    dsimp only; fbranch h0 _h; · exact absurd h0 hsumNz
    have hsumLim : biLimbs ((zs : Int) + ((zu / zs : Nat) : Int)) ≤ M + 1 :=
      Nat.le_trans (biLimbs_add_le _ _) (by omega)
    refine wp_call_spec hShr ?_; dsimp only [vals, Arg.val]
    refine ⟨stL2, (zs : Int) + ((zu / zs : Nat) : Int), _, hwfL2, hdenSum,
      fun _ _ _ => by
        have := hExtL1.2.2.1; have := hExtL2.2.2.1; unfold PoolState.freeLimbs at hfreeL ⊢; omega,
      by framecalc using hmL2, fun nxtH _ stL3 mL3 hwfL3 hExtL3 hlenL3 hnonOomN hnxtSpec hmL3 => ?_⟩
    dsimp only
    have hqNn : (0 : Int) ≤ (zu : Int) / (zs : Int) := Int.ediv_nonneg (by omega) (by omega)
    have hnxtNz : nxtH ≠ 0#64 := hnonOomN (by omega) (by decide)
      (by rw [hExtL2.2.2.2.1, hExtL1.2.2.2.1, hExtL.2.2.2.1, hExt2.2.2.2.1, hExt1.2.2.2.1]; omega)
    fbranch h0 _h; · exact absurd h0 hnxtNz
    obtain ⟨znxt, hdenNxt, _, _, _, htdEq, _, _⟩ := hnxtSpec.resolve_left hnxtNz
    have hznxtEq : znxt = (((zs + zu / zs) / 2 : Nat) : Int) := by
      have h1 := htdEq rfl
      rw [show ((2 ^ (1 : BitVec 64).toNat : Nat) : Int) = 2 by decide,
        Int.tdiv_eq_ediv_of_nonneg (by omega)] at h1
      rw [h1]; omega
    rw [hznxtEq] at hdenNxt
    have hstepLen : stL3.len ≤ stL.len + (3 * M + 5) := by
      have hnxtNeOom : nxtH ≠ biOom := hnxtNz
      simp only [hnxtNeOom, ↓reduceIte] at hlenL3; omega
    have hExtStep := PoolState.Extends.trans hExtL (PoolState.Extends.trans hExtL1
      (PoolState.Extends.trans hExtL2 hExtL3))
    have hExtS := PoolState.Extends.trans hExtL1 (PoolState.Extends.trans hExtL2 hExtL3)
    refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨stL3, (((zs + zu / zs) / 2 : Nat) : Int), (zs : Int), _, hwfL3, hdenNxt,
      BigInt.Denotes.mono hExtS hdenS, by framecalc using hmL3, ?_⟩
    dsimp only
    obtain ⟨hrLeNxt, hltStep, hgeStep⟩ := newton_sqrt_step hzuPos hzsPos
    fbranch hge hlt
    · have hgeN : zs ≤ (zs + zu / zs) / 2 := Classical.byContradiction fun h => by
        have := (bv_slt_true_iff _ _).mp
          ((cmpInt64_lt_zero_iff_kit (((zs + zu / zs) / 2 : Nat) : Int) (zs : Int)).mpr (by omega))
        rw [bv64_zero_toInt] at this; omega
      wp_unfold; refine hBrk ⟨stL3, sH⟩ mL3 ⟨hwfL3, hExtStep, by
        dsimp only [r]; rw [← hgeStep hgeN hrLeZs]; exact BigInt.Denotes.mono hExtS hdenS, by
        have := Nat.le_mul_of_pos_left (3 * M + 5) (show 0 < natBitLen (zs - r) + 1 by omega)
        omega, by dsimp only [STail, esqP, erndP, xCells]; framecalc using hmL3⟩
    · have hltN : (zs + zu / zs) / 2 < zs := by have := cmpInt64_toInt_lt_zero hlt; omega
      obtain ⟨_, _, hblDec⟩ := hltStep hltN
      have hrPos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by
        dsimp only [r] at h0; have := Nat.lt_succ_sqrt zu; rw [h0] at this; omega
      wp_unfold; refine hBack ⟨stL3, nxtH, (zs + zu / zs) / 2⟩ mL3 hblDec
        ⟨hwfL3, hExtStep, hdenNxt, by omega, hrLeNxt, by omega, ?_,
         by dsimp only [STail, esqP, erndP, xCells]; framecalc using hmL3⟩
      dsimp only [r] at hlenL ⊢
      have := Nat.mul_le_mul_right (3 * M + 5)
        (show (natBitLen ((zs + zu / zs) / 2 - zu.sqrt) + 1) + 1 ≤
          natBitLen (zs - zu.sqrt) + 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  · intro _ _ _ hL; wp_unfold
    exact hL ⟨st2, s0H, 2 ^ k⟩ m4 ⟨hwf2, PoolState.Extends.refl st2, hdenS0, hs0Pos,
      hrLeS0, Nat.le_refl _, by
        dsimp only [r, k]
        have := Nat.mul_le_mul_right (3 * M + 5)
          (show natBitLen (2 ^ ((natBitLen zu + 1) / 2) - zu.sqrt) + 1 ≤
            (natBitLen zu + 1) / 2 + 1 by omega)
        omega,
      by dsimp only [STail, esqP, erndP, xCells]; framecalc using hm4⟩

/-! ## 6. Closed Whole-Module Soundness (`flintArfMod_ok`, `106` Fns, `#assert_std3`) -/

private theorem flintMag_allFns_wf_arf : AllFns Fn.Wf flintMag_fns := by
  simp only [flintMag_fns, AllFns]
  exact ⟨mag_zero_wf, mag_one_wf, mag_inf_wf, mag_is_zero_wf, mag_is_inf_wf, mag_is_finite_wf,
    mag_set_wf, mag_norm_u64_up_wf, mag_norm_u64_down_wf, mag_set_ui_wf, mag_set_ui_2exp_si_wf,
    mag_set_ui_lower_wf, mag_cmp_wf, mag_max_wf, mag_min_wf, mag_mul_2exp_si_wf, mag_add_raw_wf,
    mag_add_wf, mag_add_ui_2exp_si_wf, mag_sub_lower_raw_wf, mag_sub_lower_wf, mag_mul_raw_wf,
    mag_mul_wf, mag_div_raw_wf, mag_div_wf, mag_isqrt_ceil_wf, mag_sqrt_wf, mag_pow_ui_raw_wf,
    mag_pow_ui_wf, mag_geom_series_wf, trivial⟩

private theorem flintArf_local_wf : AllFns Fn.Wf flintArf_fns := by
  simp only [flintArf_fns, AllFns]
  exact ⟨arb_ctx_alloc_wf, arf_bi_bitlen_wf, arf_bi_top64_wf, arf_bi_shl_wf, arf_bi_shr_rnd_wf,
    arf_zero_wf, arf_one_wf, arf_pos_inf_wf, arf_neg_inf_wf, arf_nan_wf, arf_is_zero_wf,
    arf_is_finite_wf, arf_is_nan_wf, arf_sgn_wf, arf_set_wf, arf_neg_wf, arf_abs_wf,
    arf_set_si_wf, arf_set_fmpz_wf, arf_set_fmpz_2exp_wf, arf_set_round_fmpz_err_wf, arf_cmp_wf,
    arf_get_mag_wf, arf_get_mag_lower_wf, arf_cmp_abs_mag_wf, arf_get_si_floor_wf,
    arf_add_err_wf, arf_sub_err_wf, arf_mul_err_wf, arf_div_err_wf, arf_set_fmpq_err_wf,
    arf_sqrt_err_wf, trivial⟩

private theorem flintArfMod_allFns_wf : AllFns Fn.Wf flintArfMod.fns :=
  AllFns.append (AllFns.append bigNumMod_allFns_wf flintMag_allFns_wf_arf) flintArf_local_wf

private theorem flintArfMod_checkAcyclicTrie : flintArfMod.checkAcyclicTrie = true := by decide

private theorem flintArfSpecs_names :
    (bigNumSpecs ++ flintMagSpecs ++ flintArfSpecs).map SpecEntry.name =
      flintArfMod.fns.map Fn.name := rfl

private theorem flintMagSegCert : SegCert [] flintMag_fns flintMagSpecs := by
  intro Γ _ hSat
  have hZero : Γ.Has "mag_zero" magZeroSpec :=
    hSat.has (e := ⟨"mag_zero", [i64], [], magZeroSpec, true⟩) (by simp [flintMagSpecs]) (by xfree)
  have hOne : Γ.Has "mag_one" magOneSpec :=
    hSat.has (e := ⟨"mag_one", [i64], [], magOneSpec, true⟩) (by simp [flintMagSpecs]) (by xfree)
  have hInf : Γ.Has "mag_inf" magInfSpec :=
    hSat.has (e := ⟨"mag_inf", [i64], [], magInfSpec, true⟩) (by simp [flintMagSpecs]) (by xfree)
  have hSet : Γ.Has "mag_set" magSetSpec :=
    hSat.has (e := ⟨"mag_set", [i64, i64], [], magSetSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hNormUp : Γ.Has "mag_norm_u64_up" magNormU64UpSpec :=
    hSat.has (e := ⟨"mag_norm_u64_up", [i64, i64, i64], [], magNormU64UpSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hNormDown : Γ.Has "mag_norm_u64_down" magNormU64DownSpec :=
    hSat.has (e := ⟨"mag_norm_u64_down", [i64, i64, i64], [], magNormU64DownSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hSetUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec :=
    hSat.has (e := ⟨"mag_set_ui_2exp_si", [i64, i64, i64], [], magSetUi2ExpSiSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hCmp : Γ.Has "mag_cmp" magCmpSpec :=
    hSat.has (e := ⟨"mag_cmp", [i64, i64], [i64], magCmpSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hAddRaw : Γ.Has "mag_add_raw" magAddRawSpec :=
    hSat.has (e := ⟨"mag_add_raw", [i64, i64, i64, i64, i64], [], magAddRawSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hSubRaw : Γ.Has "mag_sub_lower_raw" magSubLowerRawSpec :=
    hSat.has (e := ⟨"mag_sub_lower_raw", [i64, i64, i64, i64, i64], [],
      magSubLowerRawSpec, true⟩) (by simp [flintMagSpecs]) (by xfree)
  have hMulRaw : Γ.Has "mag_mul_raw" magMulRawSpec :=
    hSat.has (e := ⟨"mag_mul_raw", [i64, i64, i64, i64, i64], [], magMulRawSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hDivRaw : Γ.Has "mag_div_raw" magDivRawSpec :=
    hSat.has (e := ⟨"mag_div_raw", [i64, i64, i64, i64, i64], [], magDivRawSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hIsqrt : Γ.Has "mag_isqrt_ceil" magIsqrtCeilSpec :=
    hSat.has (e := ⟨"mag_isqrt_ceil", [i64], [i64], magIsqrtCeilSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hPowRaw : Γ.Has "mag_pow_ui_raw" magPowUiRawSpec :=
    hSat.has (e := ⟨"mag_pow_ui_raw", [i64, i64, i64, i64], [], magPowUiRawSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  simp only [TableImpl, flintMag_fns, flintMagSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, mag_zero_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, mag_one_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_inf_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, mag_is_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_is_inf_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, mag_is_finite_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_set_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, mag_norm_u64_up_wp Γ hZero hInf⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_norm_u64_down_wp Γ hZero⟩, ⟨⟨rfl, rfl, rfl⟩, mag_set_ui_wp Γ hNormUp⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_set_ui_2exp_si_wp Γ hZero hInf hNormUp⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_set_ui_lower_wp Γ hNormDown⟩, ⟨⟨rfl, rfl, rfl⟩, mag_cmp_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_max_wp Γ hCmp hSet⟩, ⟨⟨rfl, rfl, rfl⟩, mag_min_wp Γ hCmp hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_mul_2exp_si_wp Γ hZero hInf⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_add_raw_wp Γ hInf hNormUp⟩, ⟨⟨rfl, rfl, rfl⟩, mag_add_wp Γ hAddRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_add_ui_2exp_si_wp Γ hSetUi2Exp hAddRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_sub_lower_raw_wp Γ hZero hInf hNormDown⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_sub_lower_wp Γ hSubRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_mul_raw_wp Γ hZero hInf hNormUp⟩, ⟨⟨rfl, rfl, rfl⟩, mag_mul_wp Γ hMulRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_div_raw_wp Γ hZero hInf hNormUp⟩, ⟨⟨rfl, rfl, rfl⟩, mag_div_wp Γ hDivRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_isqrt_ceil_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_sqrt_wp Γ hZero hInf hIsqrt hNormUp⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_pow_ui_raw_wp Γ hZero hOne hInf hMulRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_pow_ui_wp Γ hPowRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_geom_series_wp Γ hZero hOne hInf hSubRaw hPowRaw hDivRaw⟩, trivial⟩

/-- Closed whole-module FrameCalc soundness for all `106` functions in `flintArfMod`
(`44` `Std.BigNum` + `30` `Mag` + `32` `Arf`, `<= std3`, `0` externs, `0` exits, acyclic). -/
theorem flintArfMod_ok : ModuleOk flintArfEnv flintArfMod := by
  refine ModuleOk.ofCanonicalTrie flintArfMod_checkAcyclicTrie flintArfMod_allFns_wf
    flintArfSpecs_names (fun Γ hSat => ?_)
  have hBnSat : Γ.Sat bigNumSpecs := (hSat.left).left
  have hMagSat : Γ.Sat flintMagSpecs := (hSat.left).right
  have hArfSat : Γ.Sat flintArfSpecs := hSat.right
  have hBiSat : Γ.Sat biSpecs := sat_biSpecs_of_bigNumSpecs hBnSat
  have hBnImpl : TableImpl Γ bigNumMod.fns bigNumSpecs :=
    bigNumSegCert Γ (Env.Sat.nil Γ) hBnSat
  have hMagImpl : TableImpl Γ flintMag_fns flintMagSpecs :=
    flintMagSegCert Γ (Env.Sat.nil Γ) hMagSat
  -- `Std.BigNum` capabilities
  have hIsNeg := has_bi_is_neg hBiSat
  have hLimbLen := has_bi_limb_len hBiSat
  have hUnpack := has_bi_unpack_mag hBiSat
  have hPack := has_bi_pack_limbs hBiSat
  have hFromI64 := has_bi_from_i64 hBiSat
  have hBiCmp := has_bi_cmp hBiSat
  have hBiNeg := has_bi_neg hBiSat
  have hBiAdd := has_bi_add hBiSat
  have hBiMul := has_bi_mul hBiSat
  have hDivMod := has_bi_divmod hBiSat
  -- `Mag` capabilities
  have hMagZero : Γ.Has "mag_zero" magZeroSpec :=
    hMagSat.has (e := ⟨"mag_zero", [i64], [], magZeroSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagInf : Γ.Has "mag_inf" magInfSpec :=
    hMagSat.has (e := ⟨"mag_inf", [i64], [], magInfSpec, true⟩) (by simp [flintMagSpecs]) (by xfree)
  have hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec :=
    hMagSat.has (e := ⟨"mag_set_ui_2exp_si", [i64, i64, i64], [], magSetUi2ExpSiSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagAdd : Γ.Has "mag_add" magAddSpec :=
    hMagSat.has (e := ⟨"mag_add", [i64, i64, i64], [], magAddSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  -- `Arf` internal capabilities
  have hArf : ∀ {n as bs S}, ⟨n, as, bs, S, false⟩ ∈ flintArfSpecs → Γ.Has n S :=
    fun {n as bs S} hm => hArfSat.has_of_noExit_false (e := ⟨n, as, bs, S, false⟩) hm rfl
  have hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec := hArf (by simp [flintArfSpecs])
  have hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec := hArf (by simp [flintArfSpecs])
  have hTop64 : Γ.Has "arf_bi_top64" arfBiTop64Spec := hArf (by simp [flintArfSpecs])
  have hShl : Γ.Has "arf_bi_shl" arfBiShlSpec := hArf (by simp [flintArfSpecs])
  have hShr : Γ.Has "arf_bi_shr_rnd" arfBiShrRndSpec := hArf (by simp [flintArfSpecs])
  have hZero : Γ.Has "arf_zero" arfZeroSpec := hArf (by simp [flintArfSpecs])
  have hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec := hArf (by simp [flintArfSpecs])
  have hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec := hArf (by simp [flintArfSpecs])
  have hNan : Γ.Has "arf_nan" arfNanSpec := hArf (by simp [flintArfSpecs])
  have hIsZero : Γ.Has "arf_is_zero" arfIsZeroSpec := hArf (by simp [flintArfSpecs])
  have hSgn : Γ.Has "arf_sgn" arfSgnSpec := hArf (by simp [flintArfSpecs])
  have hSet : Γ.Has "arf_set" arfSetSpec := hArf (by simp [flintArfSpecs])
  have hNeg : Γ.Has "arf_neg" arfNegSpec := hArf (by simp [flintArfSpecs])
  have hSetFmpz : Γ.Has "arf_set_fmpz" arfSetFmpzSpec := hArf (by simp [flintArfSpecs])
  have hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec :=
    hArf (by simp [flintArfSpecs])
  have hGetMag : Γ.Has "arf_get_mag" arfGetMagSpec := hArf (by simp [flintArfSpecs])
  have hAddErr : Γ.Has "arf_add_err" arfAddErrSpec := hArf (by simp [flintArfSpecs])
  have hDivErr : Γ.Has "arf_div_err" arfDivErrSpec := hArf (by simp [flintArfSpecs])
  have hArfImpl : TableImpl Γ flintArf_fns flintArfSpecs := by
    simp only [TableImpl, flintArf_fns, flintArfSpecs]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, arb_ctx_alloc_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_bi_bitlen_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_bi_top64_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_bi_shl_wp Γ hLimbLen hUnpack hPack⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_bi_shr_rnd_wp Γ hLimbLen hUnpack hPack⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_zero_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_one_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_pos_inf_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_neg_inf_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_nan_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_is_zero_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_is_finite_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_is_nan_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_sgn_wp Γ hIsNeg⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_set_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_neg_wp Γ hNegInf hPosInf hNan hZero hBiNeg⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_abs_wp Γ hPosInf hNan hZero hIsNeg hBiNeg⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_set_si_wp Γ hZero hFromI64⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_set_fmpz_wp Γ hZero⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_set_fmpz_2exp_wp Γ hZero hIsNeg hNegInf hPosInf⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_set_round_fmpz_err_wp Γ hZero hNegInf hPosInf hMagZero hMagInf
        hMagUi2Exp hIsNeg hBitlen hShr⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_cmp_wp Γ hSgn hBitlen hShl hBiCmp⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_get_mag_wp Γ hMagInf hMagZero hBitlen hTop64⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_get_mag_lower_wp Γ hMagZero hMagInf hBitlen hTop64⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_cmp_abs_mag_wp Γ hBitlen hTop64⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_get_si_floor_wp Γ hIsNeg hBitlen hShr⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_add_err_wp Γ hAlloc hNan hSet hMagInf hMagAdd hRound hBitlen
        hGetMag hShl hBiAdd⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_sub_err_wp Γ hAlloc hNeg hAddErr⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_mul_err_wp Γ hNan hPosInf hNegInf hZero hMagInf hMagZero hSgn
        hBiMul hRound⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_div_err_wp Γ hAlloc hNan hPosInf hNegInf hZero hIsZero hSgn hMagInf
        hMagZero hMagUi2Exp hMagAdd hIsNeg hBiNeg hBitlen hShl hDivMod hBiCmp hBiAdd hRound⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_set_fmpq_err_wp Γ hAlloc hNan hMagInf hSetFmpz hDivErr⟩,
      ⟨⟨rfl, rfl, rfl⟩, arf_sqrt_err_wp Γ hAlloc hNan hPosInf hZero hSgn hMagInf hMagZero
        hMagUi2Exp hMagAdd hBitlen hShl hDivMod hBiAdd hShr hBiCmp hBiMul hRound⟩,
      trivial⟩
  change TableImpl Γ ((bigNumMod.fns ++ flintMag_fns) ++ flintArf_fns)
    ((bigNumSpecs ++ flintMagSpecs) ++ flintArfSpecs)
  refine TableImpl.append (TableImpl.append hBnImpl rfl hMagImpl) ?_ hArfImpl
  decide

#assert_std3 flintArfMod_ok

end

end LeanQbe.T.Examples.Flint.Proofs
