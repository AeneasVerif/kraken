/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FiatCrypto.P256.P256ADXSpec
public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubSpec
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `ecdsa_aff_to_jac_mont`

Proves `ecdsa_aff_to_jac_mont_wp` against `ecdsaAffToJacMontSpec ro`, lifting affine `(x, y)` +
`nz` to Montgomery-domain Jacobian `jacToMont ⟨x, y, 1⟩` (when `nz ≠ 0`) or `JacPt.inf` (`nz = 0`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
open LeanQbe.T.Examples.FiatCrypto.P256
open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private theorem limbsVal_p256MontOne : limbsVal (limbs64ToBv p256MontOneLimbs) = p256RMod := by
  decide

private theorem limbsVal_p256R2 : limbsVal (limbs64ToBv p256R2Limbs) = p256R2 := by
  decide

private theorem bytes64_zeros4 : bytes64 [0#64, 0#64, 0#64, 0#64] = List.replicate 32 0 := by
  decide

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_aff_to_jac_mont`. -/
public theorem ecdsa_aff_to_jac_mont_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hToU8 : Γ.Has "ecdsa_u64x4_to_u8" (ecdsaU64x4ToU8Spec ro))
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hMul : Γ.Has "p256_mul" p256MulSpec)
    (hSel : Γ.Has "p256_selectznz" p256SelectznzSpec) :
    ∀ a m Q X, ecdsaAffToJacMontSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_aff_to_jac_mont_body a m Q X := by
  rintro ⟨jacPtr, affPtr, nz, ⟨⟩⟩ m Q X ⟨hRo, hdisj, x, y, R, hm0, hQ⟩
  obtain ⟨pRR, R_rr, hRRAddr, _, hRRMem⟩ := hRo.field_rr
  obtain ⟨pR1, R_r1, hR1Addr, _, hR1Mem⟩ := hRo.field_r
  have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  let r2s := limbs64ToBv p256R2Limbs
  let r1s := limbs64ToBv p256MontOneLimbs
  let zs4 : List (BitVec 64) := [0#64, 0#64, 0#64, 0#64]
  unfold Func.wpRoInd ecdsa_aff_to_jac_mont_body
  refine wpRoInd_sa_z1 32 3 hm0 hdisj fun pR2 m1 hm1 hd1 d1 hd1k => ?_
  refine wpRoInd_sa_z1 32 3 hm1 hd1 fun pR1b m2 hm2 hd2 d2 hd2k => ?_
  refine wpRoInd_sa_z1 32 3 hm2 hd2 fun pZ m3 hm3 hd3 d3 hd3k => ?_
  let X3 : XPost := fun g cs xs mo =>
    (((X g cs xs ⋆ region pR2 32) ⋆ region pR1b 32) ⋆ region pZ 32) mo
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
  simp only [hse0, show (0#64 : BitVec 64) * (8 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  refine ⟨pRR, hRRAddr, ?_⟩
  -- 1. `ecdsa_u64x4_to_u8(pR2, k_p256_field_rr)`
  obtain ⟨mR3, hm3Eq, hmR3⟩ := sep_exists_split (by fperm hm3 :
    ((region pZ 32 ⋆ region pR1b 32 ⋆ region jacPtr 96 ⋆ EcdsaAffMem affPtr x y ⋆ R) ⋆
      region pR2 32) m3)
  obtain ⟨bsR2, hbsR2L, hm3At⟩ := sep_region_to_bytes (by fperm hm3Eq :
    (region pR2 32 ⋆ Eq mR3) m3)
  refine ⟨fun _ m4 => (array64 pR2 r2s ⋆ region pZ 32 ⋆ region pR1b 32 ⋆
      region jacPtr 96 ⋆ EcdsaAffMem affPtr x y ⋆ R) m4 ∧ m4.inter ro.mem = ∅, X3,
    hToU8 _ _ _ _ ⟨r2s, Eq mR3, rfl, by fperm hm3Eq, Or.inr ⟨hd3, R_rr, hRRMem⟩,
      fun m4 hm4 => ⟨by
        have ha := bytes_to_array64_sep (by decide) hm4
        have hb := sep_subst_eq_l (by fperm ha : (Eq mR3 ⋆ array64 pR2 r2s) m4) hmR3
        fperm hb,
        sep_inter_empty_replace (by rw [hbsR2L, bytes64_length]; rfl) hd3 hm3At hm4⟩⟩,
    fun ⟨⟩ m4 ⟨hm4, hd4⟩ => ?_, fun _ _ _ _ hx => hx⟩
  -- 2. `ecdsa_u64x4_to_u8(pR1b, k_p256_field_r)`
  refine ⟨pR1, hR1Addr, ?_⟩
  refine ⟨fun _ m5 => (array64 pR1b r1s ⋆ array64 pR2 r2s ⋆ region pZ 32 ⋆
      region jacPtr 96 ⋆ EcdsaAffMem affPtr x y ⋆ R) m5, X3,
    hToU8 _ _ _ _ ⟨r1s, array64 pR2 r2s ⋆ region pZ 32 ⋆ region jacPtr 96 ⋆
      EcdsaAffMem affPtr x y ⋆ R, rfl, by fperm hm4, Or.inr ⟨hd4, R_r1, hR1Mem⟩,
      fun m5 hm5 => by
        dsimp only; have ha := bytes_to_array64_sep (by decide) hm5; fperm ha⟩,
    fun ⟨⟩ m5 hm5 => ?_, fun _ _ _ _ hx => hx⟩
  dsimp only at hm5
  -- 3. `bssl_memzero_u8(pZ, 32)`
  refine ⟨fun _ m6 => (array64 pZ zs4 ⋆ array64 pR1b r1s ⋆ array64 pR2 r2s ⋆
      region jacPtr 96 ⋆ EcdsaAffMem affPtr x y ⋆ R) m6, X3,
    hMz _ _ _ _ ⟨array64 pR1b r1s ⋆ array64 pR2 r2s ⋆ region jacPtr 96 ⋆
      EcdsaAffMem affPtr x y ⋆ R, by fperm hm5, fun m6 hm6 => by
        dsimp only
        rw [show (32 : BitVec 64).toNat = 32 from rfl, ← bytes64_zeros4] at hm6
        have ha := bytes_to_array64_sep (by decide) hm6; fperm ha⟩,
    fun ⟨⟩ m6 hm6 => ?_, fun _ _ _ _ hx => hx⟩
  dsimp only at hm6
  -- Unpack `region jacPtr 96` into 3 × `array64`, and `EcdsaAffMem affPtr x y` into `xs`, `ys`
  have hjac96 : (region jacPtr 32 ⋆ region (jacPtr + 32#64) 32 ⋆ region (jacPtr + 64#64) 32 ⋆
      (array64 pZ zs4 ⋆ array64 pR1b r1s ⋆ array64 pR2 r2s ⋆ EcdsaAffMem affPtr x y ⋆ R)) m6 := by
    have h1 := region_split_sep (p := jacPtr) (a := 32) (b := 64) (by decide)
      (by fperm hm6 : (region jacPtr 96 ⋆ _) m6)
    have h2 := region_split_sep (p := jacPtr + 32#64) (a := 32) (b := 32) (by decide)
      (by fperm h1 : (region (jacPtr + 32#64) 64 ⋆ _) m6)
    rw [show jacPtr + 32#64 + 32#64 = jacPtr + 64#64 by bv_omega] at h2
    fperm h2
  obtain ⟨j0, j1, j2, j3, hjx⟩ := region32_to_array64 (by fperm hjac96 :
    (region jacPtr 32 ⋆ _) m6)
  obtain ⟨k0, k1, k2, k3, hjy⟩ := region32_to_array64 (by fperm hjx :
    (region (jacPtr + 32#64) 32 ⋆ _) m6)
  obtain ⟨l0, l1, l2, l3, hjz⟩ := region32_to_array64 (by fperm hjy :
    (region (jacPtr + 64#64) 32 ⋆ _) m6)
  obtain ⟨mAff, hmAffEq, hmAff⟩ := sep_exists_split (by fperm hjz :
    (EcdsaAffMem affPtr x y ⋆ _) m6)
  obtain ⟨mx, my, huAff, hdAff, ⟨xs, hxsL, hxsVal, hxLt, hmx⟩,
    ⟨ys, hysL, hysVal, hyLt, hmy⟩⟩ := sep_iff.mp hmAff
  have hm6U : (array64 jacPtr [j0, j1, j2, j3] ⋆ array64 (jacPtr + 32#64) [k0, k1, k2, k3] ⋆
      array64 (jacPtr + 64#64) [l0, l1, l2, l3] ⋆ array64 affPtr xs ⋆
      array64 (affPtr + 32#64) ys ⋆ array64 pR2 r2s ⋆ array64 pR1b r1s ⋆
      array64 pZ zs4 ⋆ R) m6 := by
    have hAffA : (array64 affPtr xs ⋆ array64 (affPtr + 32#64) ys) mAff :=
      sep_iff.mpr ⟨mx, my, huAff, hdAff, hmx, hmy⟩
    have hre := sep_subst_eq_l hmAffEq hAffA
    fperm hre
  -- 4. `p256_mul(jacPtr, affPtr, pR2)` -> `xM = toMont x`
  refine ⟨fun _ m7 => ∃ xms : List (BitVec 64), xms.length = 4 ∧
      limbsVal xms = toMont x ∧ limbsVal xms < p256 ∧
      (array64 jacPtr xms ⋆ array64 (jacPtr + 32#64) [k0, k1, k2, k3] ⋆
        array64 (jacPtr + 64#64) [l0, l1, l2, l3] ⋆ array64 affPtr xs ⋆
        array64 (affPtr + 32#64) ys ⋆ array64 pR2 r2s ⋆ array64 pR1b r1s ⋆
        array64 pZ zs4 ⋆ R) m7, X3,
    hMul _ _ _ _ (Or.inl ⟨xs, r2s, [j0, j1, j2, j3], _, hxsL, rfl, rfl,
      by dsimp only [r2s]; rw [limbsVal_p256R2]; exact p256R2_lt, by fperm hm6U,
      fun xms m7 hxmsL hrel hm7 => by
        have ⟨hlt, hval, _⟩ := hrel.2 (by rw [hxsVal]; exact hxLt)
        rw [hxsVal, limbsVal_p256R2] at hval
        have htm : P256ADX.p256MontMul x p256R2 = toMont x := montMul_R2 x
        exact ⟨xms, hxmsL, hval.trans htm, hlt, by fperm hm7⟩⟩),
    fun ⟨⟩ m7 ⟨xms, hxmsL, hxmsV, hxmsLt, hm7⟩ => ?_, fun _ _ _ _ hx => hx⟩
  -- 5. `p256_mul(jacPtr + 32, affPtr + 32, pR2)` -> `yM = toMont y`
  refine ⟨fun _ m8 => ∃ yms : List (BitVec 64), yms.length = 4 ∧
      limbsVal yms = toMont y ∧ limbsVal yms < p256 ∧
      (array64 jacPtr xms ⋆ array64 (jacPtr + 32#64) yms ⋆
        array64 (jacPtr + 64#64) [l0, l1, l2, l3] ⋆ array64 affPtr xs ⋆
        array64 (affPtr + 32#64) ys ⋆ array64 pR2 r2s ⋆ array64 pR1b r1s ⋆
        array64 pZ zs4 ⋆ R) m8, X3,
    hMul _ _ _ _ (Or.inl ⟨ys, r2s, [k0, k1, k2, k3], _, hysL, rfl, rfl,
      by dsimp only [r2s]; rw [limbsVal_p256R2]; exact p256R2_lt, by fperm hm7,
      fun yms m8 hymsL hrel hm8 => by
        have ⟨hlt, hval, _⟩ := hrel.2 (by rw [hysVal]; exact hyLt)
        rw [hysVal, limbsVal_p256R2] at hval
        have htm : P256ADX.p256MontMul y p256R2 = toMont y := montMul_R2 y
        exact ⟨yms, hymsL, hval.trans htm, hlt, by fperm hm8⟩⟩),
    fun ⟨⟩ m8 ⟨yms, hymsL, hymsV, hymsLt, hm8⟩ => ?_, fun _ _ _ _ hx => hx⟩
  -- 6. `p256_selectznz(jacPtr, nz, pZ, jacPtr)` (alias B: out = pb)
  refine ⟨fun _ m9 => ∃ rx : List (BitVec 64), rx.length = 4 ∧
      rx = (if nz = 0#64 then zs4 else xms) ∧
      (array64 jacPtr rx ⋆ array64 (jacPtr + 32#64) yms ⋆
        array64 (jacPtr + 64#64) [l0, l1, l2, l3] ⋆ array64 affPtr xs ⋆
        array64 (affPtr + 32#64) ys ⋆ array64 pR2 r2s ⋆ array64 pR1b r1s ⋆
        array64 pZ zs4 ⋆ R) m9, X3,
    hSel _ _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, zs4, xms, _, rfl, hxmsL, by fperm hm8,
      fun rx m9 hrxL hrel hm9 => ⟨rx, hrxL, hrel.1, by fperm hm9⟩⟩))),
    fun ⟨⟩ m9 ⟨rx, hrxL, hrxEq, hm9⟩ => ?_, fun _ _ _ _ hx => hx⟩
  -- 7. `p256_selectznz(jacPtr + 32, nz, pZ, jacPtr + 32)` (alias B)
  refine ⟨fun _ m10 => ∃ ry : List (BitVec 64), ry.length = 4 ∧
      ry = (if nz = 0#64 then zs4 else yms) ∧
      (array64 jacPtr rx ⋆ array64 (jacPtr + 32#64) ry ⋆
        array64 (jacPtr + 64#64) [l0, l1, l2, l3] ⋆ array64 affPtr xs ⋆
        array64 (affPtr + 32#64) ys ⋆ array64 pR2 r2s ⋆ array64 pR1b r1s ⋆
        array64 pZ zs4 ⋆ R) m10, X3,
    hSel _ _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, zs4, yms, _, rfl, hymsL, by fperm hm9,
      fun ry m10 hryL hrel hm10 => ⟨ry, hryL, hrel.1, by fperm hm10⟩⟩))),
    fun ⟨⟩ m10 ⟨ry, hryL, hryEq, hm10⟩ => ?_, fun _ _ _ _ hx => hx⟩
  -- 8. `p256_selectznz(jacPtr + 64, nz, pZ, pR1b)` (disjoint)
  refine ⟨fun _ m11 => ∃ rz : List (BitVec 64), rz.length = 4 ∧
      rz = (if nz = 0#64 then zs4 else r1s) ∧
      (array64 jacPtr rx ⋆ array64 (jacPtr + 32#64) ry ⋆
        array64 (jacPtr + 64#64) rz ⋆ array64 affPtr xs ⋆
        array64 (affPtr + 32#64) ys ⋆ array64 pR2 r2s ⋆ array64 pR1b r1s ⋆
        array64 pZ zs4 ⋆ R) m11, X3,
    hSel _ _ _ _ (Or.inl ⟨zs4, r1s, [l0, l1, l2, l3], _, rfl, rfl, rfl, by fperm hm10,
      fun rz m11 hrzL hrel hm11 => ⟨rz, hrzL, hrel.1, by fperm hm11⟩⟩),
    fun ⟨⟩ m11 ⟨rz, hrzL, hrzEq, hm11⟩ => ?_, fun _ _ _ _ hx => hx⟩
  -- Release stack frames `pZ`, `pR1b`, `pR2` and package `EcdsaJacMem jacPtr P`!
  let P : JacPt := if nz = 0#64 then JacPt.inf else jacToMont ⟨x, y, 1⟩
  have hjacPost : (EcdsaJacMem jacPtr P ⋆ EcdsaAffMem affPtr x y ⋆ R ⋆
      region pR2 32 ⋆ region pR1b 32 ⋆ region pZ 32) m11 := by
    have hz4Val : limbsVal zs4 = 0 := by decide
    have hP_x : EcdsaFeMem jacPtr P.X = EcdsaFeMem jacPtr (limbsVal rx) := by
      congr 1; subst hrxEq; by_cases h0 : nz = 0#64
      · simp [P, JacPt.inf, h0, hz4Val]
      · simp [P, jacToMont, h0, hxmsV]
    have hP_y : EcdsaFeMem (jacPtr + 32#64) P.Y = EcdsaFeMem (jacPtr + 32#64) (limbsVal ry) := by
      congr 1; subst hryEq; by_cases h0 : nz = 0#64
      · simp [P, JacPt.inf, h0, hz4Val]
      · simp [P, jacToMont, h0, hymsV]
    have hP_z : EcdsaFeMem (jacPtr + 64#64) P.Z = EcdsaFeMem (jacPtr + 64#64) (limbsVal rz) := by
      congr 1; subst hrzEq; by_cases h0 : nz = 0#64
      · simp [P, JacPt.inf, h0, hz4Val]
      · simp [P, jacToMont, h0, r1s, limbsVal_p256MontOne, toMont_one]
    have hrxLt : limbsVal rx < p256 := by
      subst hrxEq; by_cases h0 : nz = 0#64
      · simp [h0, hz4Val]; decide
      · simp [h0, hxmsLt]
    have hryLt : limbsVal ry < p256 := by
      subst hryEq; by_cases h0 : nz = 0#64
      · simp [h0, hz4Val]; decide
      · simp [h0, hymsLt]
    have hrzLt : limbsVal rz < p256 := by
      subst hrzEq; by_cases h0 : nz = 0#64
      · simp [h0, hz4Val]; decide
      · simp [h0, r1s, limbsVal_p256MontOne, p256RMod_lt]
    have h1 := array64_to_region_sep (by decide : 8 * zs4.length = 32) (by decide)
      (by fperm hm11 : (array64 pZ zs4 ⋆ _) m11)
    have h2 := array64_to_region_sep (by decide : 8 * r1s.length = 32) (by decide)
      (by fperm h1 : (array64 pR1b r1s ⋆ _) m11)
    have h3 := array64_to_region_sep (by decide : 8 * r2s.length = 32) (by decide)
      (by fperm h2 : (array64 pR2 r2s ⋆ _) m11)
    have hfeX : (EcdsaFeMem jacPtr P.X ⋆ _) m11 :=
      sep_mono (fun _ h => by rw [hP_x]; exact ⟨rx, hrxL, rfl, hrxLt, h⟩) (by fperm h3)
    have hfeY : (EcdsaFeMem (jacPtr + 32#64) P.Y ⋆ _) m11 :=
      sep_mono (fun _ h => by rw [hP_y]; exact ⟨ry, hryL, rfl, hryLt, h⟩) (by fperm hfeX)
    have hfeZ : (EcdsaFeMem (jacPtr + 64#64) P.Z ⋆ _) m11 :=
      sep_mono (fun _ h => by rw [hP_z]; exact ⟨rz, hrzL, rfl, hrzLt, h⟩) (by fperm hfeY)
    have haffX : (EcdsaFeMem affPtr x ⋆ _) m11 :=
      sep_mono (fun _ h => ⟨xs, hxsL, hxsVal, hxLt, h⟩) (by fperm hfeZ)
    have haffY : (EcdsaFeMem (affPtr + 32#64) y ⋆ _) m11 :=
      sep_mono (fun _ h => ⟨ys, hysL, hysVal, hyLt, h⟩) (by fperm haffX)
    unfold EcdsaJacMem EcdsaAffMem
    fperm haffY
  exact hd3k () m11 (EcdsaJacMem jacPtr P ⋆ EcdsaAffMem affPtr x y ⋆ R ⋆
      region pR2 32 ⋆ region pR1b 32) (by fperm hjacPost) fun m12 hm12 =>
    hd2k () m12 (EcdsaJacMem jacPtr P ⋆ EcdsaAffMem affPtr x y ⋆ R ⋆ region pR2 32)
      (by fperm hm12) fun m13 hm13 =>
      hd1k () m13 (EcdsaJacMem jacPtr P ⋆ EcdsaAffMem affPtr x y ⋆ R)
        (by fperm hm13) fun m14 hm14 => hQ m14 hm14

#assert_std3 ecdsa_aff_to_jac_mont_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
