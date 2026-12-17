/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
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
# FrameCalc WP Proof for `ecdsa_fe_lt_p256`

Proves `ecdsa_fe_lt_p256_wp` against `ecdsaFeLtP256Spec ro` (`limbsVal as < p256`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private def borrowPrefix (as bs : List (BitVec 64)) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    (subBorrow64 (borrowPrefix as bs i) (as.getD i 0#64).toNat (bs.getD i 0#64).toNat).2

private theorem borrowPrefix_le_one (as bs : List (BitVec 64)) :
    ∀ i, borrowPrefix as bs i ≤ 1
  | 0 => Nat.zero_le 1
  | i + 1 => by
    dsimp only [borrowPrefix, subBorrow64]
    split <;> omega

private theorem borrowPrefix_4_eq_sub4 (a0 a1 a2 a3 : BitVec 64) :
    borrowPrefix [a0, a1, a2, a3] (limbs64ToBv p256Limbs) 4 =
      (sub4 (bvToLimbs64 [a0, a1, a2, a3]) p256Limbs).2 := by
  simp only [borrowPrefix, sub4, bvToLimbs64, limbs64ToBv, p256Limbs, limb,
    List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  rfl

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_fe_lt_p256`. -/
public theorem ecdsa_fe_lt_p256_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, ecdsaFeLtP256Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_fe_lt_p256_body a m Q X := by
  rintro ⟨a4, ⟨⟩⟩ m Q X ⟨hRo, hdisj, as, hlen, hbA, hQ⟩
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen; done)
  let as : List (BitVec 64) := [a0, a1, a2, a3]
  let ps : List (BitVec 64) := limbs64ToBv p256Limbs
  obtain ⟨pFld, R_ro, hFldAddr, _, hFldMem⟩ := hRo.field
  have hbP : BytesReadable ro m pFld (bytes64 ps) := Or.inr ⟨hdisj, R_ro, hFldMem⟩
  unfold Func.wpRoInd ecdsa_fe_lt_p256_body
  refine wpRoInd_loop_pure (α := Nat)
    (proj := fun i => (BitVec.ofNat 64 (borrowPrefix as ps i), BitVec.ofNat 64 i, ()))
    (μ := fun i => 4 - i) (Inv := fun i => i ≤ 4)
    (hentry := fun J hJ => by dsimp only [wpRoInd, vals, Arg.val]; exact hJ 0 (Nat.zero_le 4))
    (hbody := fun J i hi ih => by
      dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i32, i64]
      by_cases hilt : i < 4
      · have hUlt : (BitVec.ofNat 64 i).ult 4#64 = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq]; exact hilt
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i64]
        have hmul8 : BitVec.ofNat 64 i * (8 : BitVec 64) = BitVec.ofNat 64 (8 * i) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mul_comm]
        rw [hmul8]
        refine ⟨as[i]'(by show i < 4; omega),
          load_u64_of_bytesReadable hbA (i :=
            i) (by show i < 4; omega) (by show 8 * 4 < 2 ^ 64; decide), ?_⟩
        refine ⟨pFld, hFldAddr, ?_⟩
        rw [show BitVec.ofNat 64 i <<< ((3 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (8 * i)
          from by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mul_comm]]
        refine ⟨ps[i]'(by simp [ps, limbs64ToBv, p256Limbs]; omega),
          load_u64_of_bytesReadable hbP (i := i) (by simp [ps, limbs64ToBv, p256Limbs]; omega)
            (by decide), ?_⟩
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
          liftCmp, CmpOp.evalBits, i32, i64]
        have hbwLe : (BitVec.ofNat 64 (borrowPrefix as ps i)).toNat ≤ 1 := by
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (borrowPrefix_le_one as ps i) (by decide))]
          exact borrowPrefix_le_one as ps i
        have hstep := bv64_sub_borrow_step (as[i]'(by simp [as]; omega))
          (ps[i]'(by simp [ps, limbs64ToBv, p256Limbs]; omega))
          (BitVec.ofNat 64 (borrowPrefix as ps i)) hbwLe
        have hbwEq : (BitVec.ofNat 64 (borrowPrefix as ps i)).toNat = borrowPrefix as ps i := by
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (borrowPrefix_le_one as ps i) (by decide))]
        have hstep2 :
            ((if (as[i]'(by simp [as]; omega)).ult
                (ps[i]'(by simp [ps, limbs64ToBv, p256Limbs]; omega)) then 1#64 else 0#64) |||
             (if ((as[i]'(by simp [as]; omega)) -
                (ps[i]'(by simp [ps, limbs64ToBv, p256Limbs]; omega))).ult
                (BitVec.ofNat 64 (borrowPrefix as ps i)) then 1#64 else 0#64)) =
            BitVec.ofNat 64 (borrowPrefix as ps (i + 1)) := by
          apply BitVec.eq_of_toNat_eq
          have h2 := congrArg Prod.snd hstep
          dsimp only at h2
          rw [h2, hbwEq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (borrowPrefix_le_one as ps (i + 1)) (by decide))]
          dsimp only [borrowPrefix]
          have hga : as.getD i 0#64 = as[i]'(by simp [as]; omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
          have hgp : ps.getD i 0#64 = ps[i]'(by simp [ps, limbs64ToBv, p256Limbs]; omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
          rw [hga, hgp]
        have hzext : ∀ c : Bool, BitVec.ofNat 64 c.toNat = if c then 1#64 else 0#64 := fun c => by
          cases c <;> rfl
        have hadd1 : BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
        have hgoal := ih (i + 1) (by omega) (by omega)
        rw [hzext, hzext, hstep2, hadd1]; exact hgoal
      · have hieq : i = 4 := by omega
        subst hieq
        have hUltF : (BitVec.ofNat 64 4).ult 4#64 = false := by decide
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        have hbw4 : BitVec.ofNat 64 (borrowPrefix as ps 4) =
            if limbsVal as < p256 then 1#64 else 0#64 := by
          have hs := sub4_spec (limbs64_bvToLimbs64 (xs := as)) limbs64_p256Limbs
          rw [evalSat_p256Limbs, ← evalBv64_eq_evalSat] at hs
          have hval : evalBv64 as = limbsVal as := by simp [evalBv64, limbsVal, as]
          rw [hval] at hs
          have h4 := borrowPrefix_4_eq_sub4 a0 a1 a2 a3
          change borrowPrefix as ps 4 = (sub4 (bvToLimbs64 as) p256Limbs).2 at h4
          rw [h4]
          have hle1 : (sub4 (bvToLimbs64 as) p256Limbs).2 ≤ 1 := hs.2.1
          have hiff := hs.2.2.2
          by_cases hlt : limbsVal as < p256
          · simp only [hlt, ↓reduceIte]
            have hne0 : (sub4 (bvToLimbs64 as) p256Limbs).2 ≠ 0 := fun h0 => by
              have := hiff.mp h0; omega
            have he1 : (sub4 (bvToLimbs64 as) p256Limbs).2 = 1 := by omega
            rw [he1]
          · simp only [hlt, ↓reduceIte]
            have he0 : (sub4 (bvToLimbs64 as) p256Limbs).2 = 0 := hiff.mpr (by omega)
            rw [he0]
        rw [hbw4]; exact hQ)

#assert_std3 ecdsa_fe_lt_p256_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
