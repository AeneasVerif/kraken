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
# FrameCalc WP Proof for `ecdsa_ord_add`

Proves `ecdsa_ord_add_wp` against `ecdsaOrdAddSpec ro` (supports arbitrary aliasing + `.rodata`
inputs, refines `Ref.ordAddLimbs`, scrubs `sum5[5]`).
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

private def ordAddChain (as bs : List (BitVec 64)) : Nat → List (BitVec 64) × Nat
  | 0 => ([], 0)
  | i + 1 =>
    let (ss, c) := ordAddChain as bs i
    let (si, c') := addCarry64 c (as.getD i 0#64).toNat (bs.getD i 0#64).toNat
    (ss ++ [BitVec.ofNat 64 si], c')

private theorem ordAddChain_len (as bs : List (BitVec 64)) :
    ∀ i, (ordAddChain as bs i).1.length = i ∧ (ordAddChain as bs i).2 ≤ 1
  | 0 => ⟨rfl, Nat.zero_le 1⟩
  | i + 1 => by
    have ih := ordAddChain_len as bs i
    dsimp only [ordAddChain, addCarry64]
    have ha := (as.getD i 0#64).isLt; have hb := (bs.getD i 0#64).isLt
    exact ⟨by simp [ih.1], by omega⟩

private theorem ordAddChain_4_eq_add4 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    let (ss, c) := ordAddChain [a0, a1, a2, a3] [b0, b1, b2, b3] 4
    bvToLimbs64 ss = (add4 [a0.toNat, a1.toNat, a2.toNat, a3.toNat]
      [b0.toNat, b1.toNat, b2.toNat, b3.toNat]).1 ∧
    c = (add4 [a0.toNat, a1.toNat, a2.toNat, a3.toNat]
      [b0.toNat, b1.toNat, b2.toNat, b3.toNat]).2 := by
  simp only [ordAddChain, add4, addCarry64, bvToLimbs64, limb, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, List.nil_append,
    List.cons_append, BitVec.toNat_ofNat, Nat.mod_mod, and_self]

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_ord_add`. -/
public theorem ecdsa_ord_add_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSub : Γ.Has "ecdsa_ord_cond_sub5" (ecdsaOrdCondSub5Spec ro))
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, ecdsaOrdAddSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_ord_add_body a m Q X := by
  rintro ⟨out4, a4, b4, ⟨⟩⟩ m Q X ⟨hRo, hdisj, as, bs, R, haL, hbL, hm0, hbA, hbB, hQ⟩
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (simp at haL; done)
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try (simp at hbL; done)
  let as : List (BitVec 64) := [a0, a1, a2, a3]
  let bs : List (BitVec 64) := [b0, b1, b2, b3]
  have hzext : ∀ c : Bool, BitVec.ofNat 64 c.toNat = if c then 1#64 else 0#64 := fun c => by
    cases c <;> rfl
  have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  have hse4 : BitVec.signExtend 64 (4 : BitVec 32) = 4#64 := by decide
  unfold Func.wpRoInd ecdsa_ord_add_body
  refine wpRoInd_sa_z8 40 4 (H := Eq m) rfl hdisj
    fun pS mA hmA hdisjA done hdone => ?_
  have liftBR : ∀ {p : BitVec 64} {xs : List UInt8}, BytesReadable ro m p xs →
      ∀ (P : Mem 64 → Prop) ml, (P ⋆ Eq m) ml → ml.inter ro.mem = ∅ →
        BytesReadable ro ml p xs := by
    intro p xs hbr P ml hml hmd
    rcases hbr with ⟨Rx, hRx⟩ | ⟨_, R_ro, hro⟩
    · exact Or.inl ⟨Rx ⋆ P, by
        have h := sep_subst_eq_l (by fperm hml : (Eq m ⋆ P) ml) hRx; fperm h⟩
    · exact Or.inr ⟨hmd, R_ro, hro⟩
  obtain ⟨v0, v1, v2, v3, v4, hmS0⟩ := region40_to_array64_5 hmA
  refine wpRoInd_loop_mem (α := Nat)
    (proj := fun i => (BitVec.ofNat 64 (ordAddChain as bs i).2, BitVec.ofNat 64 i, ()))
    (μ := fun i => 4 - i)
    (Inv := fun i ml => i ≤ 4 ∧ ml.inter ro.mem = ∅ ∧
      ∃ cur : List (BitVec 64), cur.length = 5 ∧ cur.take i = (ordAddChain as bs i).1 ∧
        (array64 pS cur ⋆ Eq m) ml)
    (hentry := fun J hJ => by
      dsimp only [wpRoInd, vals, Arg.val]
      exact hJ 0 mA ⟨Nat.zero_le 4, hdisjA, [v0, v1, v2, v3, v4], rfl, rfl, hmS0⟩)
    (hbody := fun J i ml ⟨hi, hmd, cur, hcurL, hpref, hml⟩ ih => by
      dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i32, i64]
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
        have hbAl := liftBR hbA (array64 pS cur) ml hml hmd
        have hbBl := liftBR hbB (array64 pS cur) ml hml hmd
        refine ⟨as[i]'(by show i < 4; omega),
          load_u64_of_bytesReadable hbAl (i := i) (by show i < 4; omega)
            (by show 8 * 4 < 2 ^ 64; decide), ?_⟩
        refine ⟨bs[i]'(by show i < 4; omega),
          load_u64_of_bytesReadable hbBl (i := i) (by show i < 4; omega)
            (by show 8 * 4 < 2 ^ 64; decide), ?_⟩
        refine ⟨as[i]'(by show i < 4; omega),
          load_u64_of_bytesReadable hbAl (i := i) (by show i < 4; omega)
            (by show 8 * 4 < 2 ^ 64; decide), ?_⟩
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
          liftCmp, CmpOp.evalBits, i32, i64]
        rw [hzext, hzext]
        have hcLe : (BitVec.ofNat 64 (ordAddChain as bs i).2).toNat ≤ 1 := by
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ordAddChain_len as bs i).2 (by decide))]
          exact (ordAddChain_len as bs i).2
        have hcEq : (BitVec.ofNat 64 (ordAddChain as bs i).2).toNat = (ordAddChain as bs i).2 := by
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ordAddChain_len as bs i).2 (by decide))]
        have hstep := bv64_add_carry_step (as[i]'(by simp [as]; omega))
          (bs[i]'(by simp [bs]; omega)) (BitVec.ofNat 64 (ordAddChain as bs i).2) hcLe
        have hga : as.getD i 0#64 = as[i]'(by simp [as]; omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
        have hgb : bs.getD i 0#64 = bs[i]'(by simp [bs]; omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
        let siBv := (as[i]'(by simp [as]; omega) + bs[i]'(by simp [bs]; omega)) +
          BitVec.ofNat 64 (ordAddChain as bs i).2
        have hsiEq : siBv = BitVec.ofNat 64
            (addCarry64 (ordAddChain as bs i).2 (as.getD i 0#64).toNat (bs.getD i 0#64).toNat).1 :=
              by
          have h1 := congrArg Prod.fst hstep; dsimp only at h1
          apply BitVec.eq_of_toNat_eq
          rw [h1, hcEq, ← hga, ← hgb, BitVec.toNat_ofNat]
          dsimp only [addCarry64]; rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
        have hcNext : ((if (as[i]'(by simp [as]; omega) + bs[i]'(by simp [bs]; omega)).ult
              (as[i]'(by simp [as]; omega)) then 1#64 else 0#64) |||
            (if siBv.ult (as[i]'(by simp [as]; omega) + bs[i]'(by simp [bs]; omega))
              then 1#64 else 0#64)) =
            BitVec.ofNat 64 (ordAddChain as bs (i + 1)).2 := by
          have h2 := congrArg Prod.snd hstep; dsimp only at h2
          apply BitVec.eq_of_toNat_eq
          rw [h2, hcEq, ← hga, ← hgb, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ordAddChain_len as bs (i + 1)).2 (by decide))]
          rfl
        obtain ⟨hst, hm'⟩ := array64_store_idx (i := i) (by omega : i < cur.length) siBv hml
        refine ⟨hst, ?_⟩
        have hadd1 : BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
        rw [hcNext, hadd1]
        have hdisj' : (storeMem ml i64 (pS + BitVec.ofNat 64 (8 * i)) siBv).inter ro.mem = ∅ :=
          storeMem_inter_eq_empty_of_disjoint hmd hst
        have hpref' : (cur.set i siBv).take (i + 1) = (ordAddChain as bs (i + 1)).1 := by
          rw [List.take_succ_eq_append_getElem (by simp [hcurL]; omega),
            List.take_set_of_le (Nat.le_refl i), hpref, List.getElem_set_self, hsiEq]; rfl
        exact ih (i + 1) (storeMem ml i64 (pS + BitVec.ofNat 64 (8 * i)) siBv) (by omega)
          ⟨by omega, hdisj', cur.set i siBv, by simp [hcurL], hpref', hm'⟩
      · have hieq : i = 4 := by omega
        subst hieq
        have hUltF : (BitVec.ofNat 64 4).ult 4#64 = false := by decide
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        rcases cur with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | _⟩⟩⟩⟩⟩ <;>
          try (simp at hcurL; done)
        have htake4 : [s0, s1, s2, s3] = (ordAddChain as bs 4).1 := hpref
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        rw [hse4, show (4#64 : BitVec 64) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * 4) by decide]
        let cBv := BitVec.ofNat 64 (ordAddChain as bs 4).2
        obtain ⟨hst4, hm4⟩ := array64_store_idx (i := 4) (by simp) cBv hml
        have hdisj4 := storeMem_inter_eq_empty_of_disjoint (v := cBv) hmd hst4
        refine ⟨hst4, ?_⟩
        rw [hse0, show (0#64 : BitVec 64) * (8 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
        let sum5 : List (BitVec 64) := [s0, s1, s2, s3, cBv]
        have hsum5Eq : [s0, s1, s2, s3, s4].set 4 cBv = sum5 := rfl
        rw [hsum5Eq] at hm4
        let m4 := storeMem ml i64 (pS + BitVec.ofNat 64 (8 * 4)) cBv
        have hmArr5 : (region out4 32 ⋆ (array64 pS sum5 ⋆ R)) m4 := by
          have h1 := sep_subst_eq_l (by fperm hm4 : (Eq m ⋆ array64 pS sum5) m4) hm0
          fperm h1
        have hfr5 : EcdsaFrameReadable ro m4 (array64 pS sum5 ⋆ R) pS (bytes64 sum5) := by
          left; intro mr hmr; exact ⟨R, array64_to_bytes_sep (by simp [sum5]) hmr⟩
        have hadd4_eq := ordAddChain_4_eq_add4 a0 a1 a2 a3 b0 b1 b2 b3
        change bvToLimbs64 (ordAddChain as bs 4).1 = (add4 (bvToLimbs64 as) (bvToLimbs64 bs)).1 ∧
          (ordAddChain as bs 4).2 = (add4 (bvToLimbs64 as) (bvToLimbs64 bs)).2 at hadd4_eq
        refine ⟨fun _ m1 => ∃ rs : List (BitVec 64), rs.length = 4 ∧
            bvToLimbs64 rs = ordAddLimbs (bvToLimbs64 as) (bvToLimbs64 bs) ∧
            (limbsVal as < n256 → limbsVal bs < n256 →
              limbsVal rs = ordAdd (limbsVal as) (limbsVal bs) ∧ limbsVal rs < n256) ∧
            (array64 out4 rs ⋆ array64 pS sum5 ⋆ R) m1,
          fun g cs xs m_out => (X g cs xs ⋆ region pS 40) m_out,
          hSub _ _ _ _ ⟨hRo, hdisj4, sum5, array64 pS sum5 ⋆ R, rfl, hmArr5, hfr5,
            fun rs m1 hrsL hbv _ hm1 => by
              have hcNat : cBv.toNat = (ordAddChain as bs 4).2 := by
                dsimp only [cBv]; rw [BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ordAddChain_len as bs 4).2 (by decide))]
              have hbvSum : bvToLimbs64 sum5 =
                  [limb (add4 (bvToLimbs64 as) (bvToLimbs64 bs)).1 0,
                   limb (add4 (bvToLimbs64 as) (bvToLimbs64 bs)).1 1,
                   limb (add4 (bvToLimbs64 as) (bvToLimbs64 bs)).1 2,
                   limb (add4 (bvToLimbs64 as) (bvToLimbs64 bs)).1 3,
                   (add4 (bvToLimbs64 as) (bvToLimbs64 bs)).2] := by
                have h4s : [s0.toNat, s1.toNat, s2.toNat, s3.toNat] =
                    (add4 (bvToLimbs64 as) (bvToLimbs64 bs)).1 := by
                  have h := hadd4_eq.1; rw [← htake4] at h; exact h
                rw [← h4s, ← hadd4_eq.2]
                simp only [sum5, bvToLimbs64, List.map, hcNat, limb, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
              have hbvAdd : bvToLimbs64 rs = ordAddLimbs (bvToLimbs64 as) (bvToLimbs64 bs) := by
                rw [hbv, hbvSum]; rfl
              have hcan : limbsVal as < n256 → limbsVal bs < n256 →
                  limbsVal rs = ordAdd (limbsVal as) (limbsVal bs) ∧ limbsVal rs < n256 := by
                intro haLt hbLt
                have hvalA : evalSat (bvToLimbs64 as) = limbsVal as := by
                  rw [← evalBv64_eq_evalSat]; simp [evalBv64, limbsVal, as]
                have hvalB : evalSat (bvToLimbs64 bs) = limbsVal bs := by
                  rw [← evalBv64_eq_evalSat]; simp [evalBv64, limbsVal, bs]
                have hvalR : evalSat (bvToLimbs64 rs) = limbsVal rs := by
                  rw [← evalBv64_eq_evalSat]
                  rcases hrs : rs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩⟩ <;>
                    try (simp [hrs] at hrsL; done)
                  simp [evalBv64, limbsVal]
                have ⟨_, hm, hl⟩ := ordAddLimbs_spec (limbs64_bvToLimbs64 (xs := as))
                  (limbs64_bvToLimbs64 (xs := bs)) (hvalA ▸ haLt) (hvalB ▸ hbLt)
                rw [← hbvAdd, hvalR] at hl
                rw [← hbvAdd, hvalR, hvalA, hvalB] at hm
                exact ⟨hm, hl⟩
              exact ⟨rs, hrsL, hbvAdd, hcan, by fperm hm1⟩⟩,
          fun ⟨⟩ m1 ⟨rs, hrsL, hbvAdd, hcan, hm1⟩ => ?_, fun _ _ _ _ hx => hx⟩
        have hregS : (region pS 40 ⋆ (array64 out4 rs ⋆ R)) m1 :=
          array64_to_region_sep (xs := sum5) (by show 8 * 5 = 40; decide) (by decide) (by fperm hm1)
        refine ⟨fun _ m2 => (Eq ((List.replicate 40 (0 : UInt8)).At pS) ⋆
            (array64 out4 rs ⋆ R)) m2,
          fun g cs xs m_out => (X g cs xs ⋆ region pS 40) m_out,
          hMz _ _ _ _ ⟨array64 out4 rs ⋆ R, hregS, fun _ h => h⟩,
          fun ⟨⟩ m2 hm2 => ?_, fun _ _ _ _ hx => hx⟩
        dsimp only at hm2
        have hregS2 : ((array64 out4 rs ⋆ R) ⋆ region pS 40) m2 := by
          have h1 := eq_At_to_region_sep (bs := List.replicate 40 0) (n := 40) (by decide) hm2
          fperm h1
        exact hdone () m2 (array64 out4 rs ⋆ R) hregS2 fun m3 hm3 =>
          hQ rs m3 hrsL hbvAdd hcan hm3)

#assert_std3 ecdsa_ord_add_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
