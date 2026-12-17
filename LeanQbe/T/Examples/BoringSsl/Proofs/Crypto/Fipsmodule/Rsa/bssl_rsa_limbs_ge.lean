/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_rsa_limbs_ge`

Proves `bssl_rsa_limbs_ge_wp` against `bsslRsaLimbsGeSpec`: descending `k`-limb unsigned
comparison matching `Ref.RsaPss.limbsGe`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open scoped LeanQbe.T.FC

private theorem bvLimbsToU64_getD (xs : List (BitVec 64)) (i : Nat) (hi : i < xs.length) :
    (bvLimbsToU64 xs).getD i 0 = UInt64.ofBitVec (xs[i]'hi) := by
  simp only [bvLimbsToU64, List.getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]

/-- FrameCalc V2.9 WP proof for `bssl_rsa_limbs_ge`. -/
public theorem bssl_rsa_limbs_ge_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslRsaLimbsGeSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_limbs_ge_body a m Q X := by
  rintro ⟨aPtr, bPtr, k, ⟨⟩⟩ m Q X ⟨aLimbs, bLimbs, haL, hbL, hkLe, hrA, hrB, hQ⟩
  unfold Func.wpRoInd bssl_rsa_limbs_ge_body
  let aU := bvLimbsToU64 aLimbs
  let bU := bvLimbsToU64 bLimbs
  have hmax : max aU.length bU.length = k.toNat := by
    simp only [aU, bU, bvLimbsToU64_length, haL, hbL, Nat.max_self]
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (idx, ()) m' =>
    m' = m ∧ idx.toNat ≤ k.toNat ∧ limbsGe aU bU = limbsGeAux idx.toNat aU bU
  refine rsa_wpRoInd_loop_inv Inv (fun (idx, ()) _ => idx.toNat)
    (fun J hJ => hJ (k, ()) m ⟨rfl, Nat.le_refl _, by dsimp only [limbsGe]; rw [hmax]⟩)
    (fun J (idx, ()) m' ⟨hm', hile, hgeEq⟩ ih => ?_)
  subst hm'
  by_cases hpos : idx.toNat > 0
  · have hmax64 : rsaMaxLimbs = 64 := rfl
    have hidx1 : (idx - (1 : BitVec 64)).toNat = idx.toNat - 1 := by
      have hle : (1 : BitVec 64) ≤ idx := by rw [BitVec.le_def]; exact hpos
      rw [BitVec.toNat_sub_of_le hle]; rfl
    have hidxLt : idx.toNat - 1 < k.toNat := by omega
    have hiA : idx.toNat - 1 < aLimbs.length := by omega
    have hiB : idx.toNat - 1 < bLimbs.length := by omega
    have hmul : (idx - (1 : BitVec 64)) * 8#64 = BitVec.ofNat 64 (8 * (idx.toNat - 1)) := by
      rw [bv64_mul8_eq_ofNat _ (by rw [hidx1]; omega), hidx1]
    have hldA : loadVal (roLoadMem ro.mem m') i64 (aPtr + (idx - (1 : BitVec 64)) * 8#64) =
        some (aLimbs[idx.toNat - 1]'hiA) := by
      rw [hmul]; exact load_u64_readable_ro (idx.toNat - 1) hiA hrA
    have hldB : loadVal (roLoadMem ro.mem m') i64 (bPtr + (idx - (1 : BitVec 64)) * 8#64) =
        some (bLimbs[idx.toNat - 1]'hiB) := by
      rw [hmul]; exact load_u64_readable_ro (idx.toNat - 1) hiB hrB
    have hidxSucc : idx.toNat = (idx.toNat - 1) + 1 := by omega
    rw [hidxSucc] at hgeEq
    dsimp only [limbsGeAux] at hgeEq
    rw [bvLimbsToU64_getD aLimbs _ hiA, bvLimbsToU64_getD bLimbs _ hiB] at hgeEq
    let ai := aLimbs[idx.toNat - 1]'hiA
    let bi := bLimbs[idx.toNat - 1]'hiB
    have hgeEq' : limbsGe aU bU =
        (if UInt64.ofBitVec ai > UInt64.ofBitVec bi then true
         else if UInt64.ofBitVec ai < UInt64.ofBitVec bi then false
         else limbsGeAux (idx.toNat - 1) aU bU) := hgeEq
    have hugt : (0#64 : BitVec 64).ult idx = true := by
      simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
      exact hpos
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic =>
      -- Branch 1: idx > 0 true; load ai, bi; compare ai > bi
      by_cases hgt : ai.toNat > bi.toNat
      · have hgtU : (UInt64.ofBitVec ai > UInt64.ofBitVec bi) := hgt
        simp only [hgtU, ↓reduceIte] at hgeEq'
        have hcmp : bi.ult ai = true := by simp only [BitVec.ult, decide_eq_true_eq]; exact hgt
        refine ⟨ai, hldA, bi, hldB, ?_⟩
        sym => fsteps_nogrp; tactic =>
          rw [hgeEq'] at hQ; exact hQ
      · have hcmpF : bi.ult ai = false := by
          simp only [BitVec.ult, decide_eq_false_iff_not]; omega
        have hgtU : ¬ (UInt64.ofBitVec ai > UInt64.ofBitVec bi) := hgt
        simp only [hgtU, ↓reduceIte] at hgeEq'
        refine ⟨ai, hldA, bi, hldB, ?_⟩
        sym => fsteps_nogrp; tactic =>
          refine ⟨ai, hldA, bi, hldB, ?_⟩
          by_cases hlt : ai.toNat < bi.toNat
          · have hltU : (UInt64.ofBitVec ai < UInt64.ofBitVec bi) := hlt
            simp only [hltU, ↓reduceIte] at hgeEq'
            have hcmp2 : ai.ult bi = true := by
              simp only [BitVec.ult, decide_eq_true_eq]; exact hlt
            sym => fsteps_nogrp; tactic =>
              rw [hgeEq'] at hQ; exact hQ
          · have hltU : ¬ (UInt64.ofBitVec ai < UInt64.ofBitVec bi) := hlt
            simp only [hltU, ↓reduceIte] at hgeEq'
            have hcmp2 : ai.ult bi = false := by
              simp only [BitVec.ult, decide_eq_false_iff_not]; omega
            have hdec : (idx - (1 : BitVec 64)).toNat < idx.toNat := by rw [hidx1]; omega
            sym =>
              fsteps_nogrp
              tactic => exact hdec
              tactic => exact ⟨rfl, by rw [hidx1]; omega, by rw [hidx1]; exact hgeEq'⟩
  · have hidx0 : idx.toNat = 0 := by omega
    rw [hidx0] at hgeEq
    dsimp only [limbsGeAux] at hgeEq
    have hidxEq0 : idx = 0#64 := BitVec.eq_of_toNat_eq hidx0
    subst hidxEq0
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic =>
      rw [hgeEq] at hQ; exact hQ

#assert_std3 bssl_rsa_limbs_ge_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
