/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.EcdsaP256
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
# FrameCalc WP Proof for `ecdsa_ord_reduce_once`

Proves `ecdsa_ord_reduce_once_wp` against `ecdsaOrdReduceOnceSpec ro` (supports `out4 = in4`
aliasing and `.rodata` `in4`, scrubs `tmp5[5]`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_ord_reduce_once`. -/
public theorem ecdsa_ord_reduce_once_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSub : Γ.Has "ecdsa_ord_cond_sub5" (ecdsaOrdCondSub5Spec ro))
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, ecdsaOrdReduceOnceSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_ord_reduce_once_body a m Q X := by
  rintro ⟨out4, in4, ⟨⟩⟩ m Q X ⟨hRo, hdisj, as, R, hlen, hm0, hbA, hQ⟩
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen; done)
  let as : List (BitVec 64) := [a0, a1, a2, a3]
  have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  have hse1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
  have hse2 : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := by decide
  have hse3 : BitVec.signExtend 64 (3 : BitVec 32) = 3#64 := by decide
  have hse4 : BitVec.signExtend 64 (4 : BitVec 32) = 4#64 := by decide
  unfold Func.wpRoInd ecdsa_ord_reduce_once_body
  refine wpRoInd_sa_z8 40 4 (H := Eq m) rfl hdisj
    fun pT mA hmA hdisjA done hdone => ?_
  have hbA_lift : ∀ ml, (region pT 40 ⋆ Eq m) ml → ml.inter ro.mem = ∅ →
      BytesReadable ro ml in4 (bytes64 as) := by
    intro ml hml hmd
    rcases hbA with ⟨Ra, hRa⟩ | ⟨_, R_ro, hro⟩
    · exact Or.inl ⟨Ra ⋆ region pT 40, by
        have h := sep_subst_eq_l (by fperm hml : (Eq m ⋆ region pT 40) ml) hRa; fperm h⟩
    · exact Or.inr ⟨hmd, R_ro, hro⟩
  obtain ⟨v0, v1, v2, v3, v4, hmT0⟩ := region40_to_array64_5 hmA
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
  simp only [hse0, show (0#64 : BitVec 64) * (8 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  have hld0 := load_u64_of_bytesReadable (hbA_lift mA hmA hdisjA) (i := 0) (by simp [as])
    (by simp [as])
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at hld0
  refine ⟨a0, hld0, ?_⟩
  obtain ⟨hst0, hmT1⟩ := array64_store_idx (i := 0) (by simp) a0 hmT0
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst0 hmT1
  have hdisj1 := storeMem_inter_eq_empty_of_disjoint (v := a0) hdisjA hst0
  refine ⟨hst0, ?_⟩
  simp only [hse1, show (1#64 : BitVec 64) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl]
  refine ⟨a1, load_u64_of_bytesReadable
    (hbA_lift _ (array64_to_region_sep (by simp) (by decide) hmT1) hdisj1)
    (i := 1) (by simp [as]) (by simp [as]), ?_⟩
  obtain ⟨hst1, hmT2⟩ := array64_store_idx (i := 1) (by simp) a1 hmT1
  have hdisj2 := storeMem_inter_eq_empty_of_disjoint (v := a1) hdisj1 hst1
  refine ⟨hst1, ?_⟩
  simp only [hse2, show (2#64 : BitVec 64) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * 2) from rfl]
  refine ⟨a2, load_u64_of_bytesReadable
    (hbA_lift _ (array64_to_region_sep (by simp) (by decide) hmT2) hdisj2)
    (i := 2) (by simp [as]) (by simp [as]), ?_⟩
  obtain ⟨hst2, hmT3⟩ := array64_store_idx (i := 2) (by simp) a2 hmT2
  have hdisj3 := storeMem_inter_eq_empty_of_disjoint (v := a2) hdisj2 hst2
  refine ⟨hst2, ?_⟩
  simp only [hse3, show (3#64 : BitVec 64) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * 3) from rfl]
  refine ⟨a3, load_u64_of_bytesReadable
    (hbA_lift _ (array64_to_region_sep (by simp) (by decide) hmT3) hdisj3)
    (i := 3) (by simp [as]) (by simp [as]), ?_⟩
  obtain ⟨hst3, hmT4⟩ := array64_store_idx (i := 3) (by simp) a3 hmT3
  have hdisj4 := storeMem_inter_eq_empty_of_disjoint (v := a3) hdisj3 hst3
  refine ⟨hst3, ?_⟩
  simp only [hse4, show (4#64 : BitVec 64) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * 4) from rfl]
  obtain ⟨hst4, hmT5⟩ := array64_store_idx (i := 4) (by simp) 0#64 hmT4
  have hdisj5 := storeMem_inter_eq_empty_of_disjoint (v := 0#64) hdisj4 hst4
  refine ⟨hst4, ?_⟩
  let us5 : List (BitVec 64) := [a0, a1, a2, a3, 0#64]
  have hus5_eq : (((([v0, v1, v2, v3, v4].set 0 a0).set 1 a1).set 2 a2).set 3 a3).set 4 0#64 =
      us5 := rfl
  rw [hus5_eq] at hmT5
  let mT5 := storeMem (storeMem (storeMem (storeMem (storeMem mA i64 pT a0) i64
    (pT + BitVec.ofNat 64 (8 * 1)) a1) i64 (pT + BitVec.ofNat 64 (8 * 2)) a2) i64
    (pT + BitVec.ofNat 64 (8 * 3)) a3) i64 (pT + BitVec.ofNat 64 (8 * 4)) 0#64
  have hmArr5 : (region out4 32 ⋆ (array64 pT us5 ⋆ R)) mT5 := by
    have h2 := sep_subst_eq_l (by fperm hmT5 : (Eq m ⋆ array64 pT us5) mT5) hm0
    fperm h2
  have hfr5 : EcdsaFrameReadable ro mT5 (array64 pT us5 ⋆ R) pT (bytes64 us5) := by
    left; intro mr hmr; exact ⟨R, array64_to_bytes_sep (by simp [us5]) hmr⟩
  refine ⟨fun _ m1 => ∃ rs : List (BitVec 64), rs.length = 4 ∧
      bvToLimbs64 rs = ordReduceOnceLimbs (bvToLimbs64 as) ∧
      limbsVal rs = limbsVal as % n256 ∧ limbsVal rs < n256 ∧
      (array64 out4 rs ⋆ array64 pT us5 ⋆ R) m1,
    fun g cs xs m_out => (X g cs xs ⋆ region pT 40) m_out,
    hSub _ _ _ _ ⟨hRo, hdisj5, us5, array64 pT us5 ⋆ R, rfl, hmArr5, hfr5,
      fun rs m1 hrsL hbv hred hm1 => by
      have hbv' : bvToLimbs64 rs = ordReduceOnceLimbs (bvToLimbs64 as) := by
        simpa [ordReduceOnceLimbs, us5, as, bvToLimbs64, limb] using hbv
      have husVal : limbsVal us5 = limbsVal as := by simp [us5, as, limbsVal]
      have husLt : limbsVal us5 < 2 * n256 := by
        rw [husVal]
        have hlt256 : limbsVal as < 2 ^ 256 := by
          have := evalSat_lt_pow (limbs64_bvToLimbs64 (xs := as))
          rw [← evalBv64_eq_evalSat] at this
          simpa [evalBv64, limbsVal, as] using this
        exact Nat.lt_trans hlt256 pow256_lt_two_n256
      have ⟨hmod, hlt⟩ := hred husLt
      rw [husVal] at hmod
      exact ⟨rs, hrsL, hbv', hmod, hlt, by fperm hm1⟩⟩,
    fun ⟨⟩ m1 ⟨rs, hrsL, hbv, hmod, hlt, hm1⟩ => ?_, fun _ _ _ _ hx => hx⟩
  have hregT : (region pT 40 ⋆ (array64 out4 rs ⋆ R)) m1 :=
    array64_to_region_sep (xs := us5) (by show 8 * 5 = 40; decide) (by decide) (by fperm hm1)
  refine ⟨fun _ m2 => (Eq ((List.replicate 40 (0 : UInt8)).At pT) ⋆ (array64 out4 rs ⋆ R)) m2,
    fun g cs xs m_out => (X g cs xs ⋆ region pT 40) m_out,
    hMz _ _ _ _ ⟨array64 out4 rs ⋆ R, hregT, fun _ h => h⟩,
    fun ⟨⟩ m2 hm2 => ?_, fun _ _ _ _ hx => hx⟩
  dsimp only at hm2
  have hregT2 : ((array64 out4 rs ⋆ R) ⋆ region pT 40) m2 := by
    have h1 := eq_At_to_region_sep (bs := List.replicate 40 0) (n := 40) (by decide) hm2; fperm h1
  exact hdone () m2 (array64 out4 rs ⋆ R) hregT2 fun m3 hm3 => hQ rs m3 hrsL hbv hmod hlt hm3

#assert_std3 ecdsa_ord_reduce_once_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
