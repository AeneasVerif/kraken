/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProofsBn
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_copy
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_zero
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp_fixed
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.Linarith.LfkProofs`: Top-Level WP Proofs & `lfkModule_ok` for `LFK1`

Proves:
- `lfk_accum_bn_wp` (directly calling `bn_zero`, `bn_trim`, `lfk_accum_hyp_bn`, `lfk_check_eq_bn`)
- `lfk_check_words_wp` (`i128` fast path + automatic `LcnfC0BigNum` fallback + direct multi-limb)
- `lfk_check_bytes_wp` (canonical 3-buffer byte-level contract)
- `lfkModule_ok : ModuleOk lfkEnv lfkModule` (`<= std3`, zero `sorry`, zero externs).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.GrindCheckers

/-! ## 1. Bit-Packing, Arithmetic & Workspace Helpers -/

private theorem bv_add_toNat_lt {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem bv_add2_toNat {x : BitVec 64} (h : 2 + x.toNat < 2 ^ 64) :
    (2 + x).toNat = 2 + x.toNat := by
  rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h]

private theorem bv_add_imm2_toNat {x : BitVec 64} (h : x.toNat + 2 < 2 ^ 64) :
    (x + 2#64).toNat = x.toNat + 2 := by
  rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h]

private theorem bv_sub_toNat_le {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)]

private theorem bv_mul2_toNat_lt {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    ((2 : BitVec 64) * x).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h]

private theorem mul8_le_pow64 {n : Nat} (h : n < 2 ^ 58) : 8 * n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 8))
    (by decide : 8 * 2 ^ 58 ≤ 2 ^ 64))

private theorem take_drop_length (xs : List (BitVec 64)) (k len : Nat)
    (hle : k + len ≤ xs.length) : ((xs.drop k).take len).length = len := by
  rw [List.length_take_of_le (by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm k len ▸ hle))]

private theorem ult_true_lt {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  unfold BitVec.ult at h; exact decide_eq_true_eq.mp h

private theorem ult_false_le {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  unfold BitVec.ult at h; exact Nat.not_lt.mp (decide_eq_false_iff_not.mp h)

private theorem ule_false_lt {a b : BitVec 64} (h : a.ule b = false) : b.toNat < a.toNat := by
  unfold BitVec.ule at h; exact Nat.not_le.mp (decide_eq_false_iff_not.mp h)

private theorem testBit_bv_or_shl32 (x y : BitVec 64) (i : Nat) :
    (x ||| (y <<< (32 : BitVec 64))).toNat.testBit i =
      (x.toNat.testBit i ||
        (decide (i < 64) && decide (32 ≤ i) && y.toNat.testBit (i - 32))) := by
  change (x ||| (y <<< (32 : Nat))).toNat.testBit i = _
  rw [BitVec.toNat_or, Nat.testBit_or, BitVec.toNat_shiftLeft,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Bool.and_assoc]

private theorem testBit_bv_or_shl1 (x y : BitVec 64) (i : Nat) :
    (x ||| (y <<< (1 : BitVec 64))).toNat.testBit i =
      (x.toNat.testBit i ||
        (decide (i < 64) && decide (1 ≤ i) && y.toNat.testBit (i - 1))) := by
  change (x ||| (y <<< (1 : Nat))).toNat.testBit i = _
  rw [BitVec.toNat_or, Nat.testBit_or, BitVec.toNat_shiftLeft,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Bool.and_assoc]

private theorem meta_pack_lo (nVarsBv accCapBv : BitVec 64)
    (hnv : nVarsBv.toNat < 2 ^ 32) :
    (nVarsBv ||| (accCapBv <<< (32 : BitVec 64))).toNat % 2 ^ 32 = nVarsBv.toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, testBit_bv_or_shl32, ← Nat.mod_eq_of_lt hnv,
    Nat.testBit_mod_two_pow]
  by_cases hi : i < 32
  · have hge : ¬ 32 ≤ i := Nat.not_le.mpr hi
    simp only [hi, hge, decide_true, decide_false, Bool.and_false, Bool.false_and,
      Bool.or_false, Bool.true_and]
  · simp only [hi, decide_false, Bool.false_and]

private theorem meta_pack_hi (nVarsBv accCapBv : BitVec 64)
    (hnv : nVarsBv.toNat < 2 ^ 32) (hcap : accCapBv.toNat < 2 ^ 32) :
    (nVarsBv ||| (accCapBv <<< (32 : BitVec 64))).toNat / 2 ^ 32 = accCapBv.toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, testBit_bv_or_shl32,
    ← Nat.mod_eq_of_lt hnv, Nat.testBit_mod_two_pow]
  have hnv0 : decide (32 + i < 32) = false :=
    decide_eq_false (Nat.not_lt.mpr (Nat.le_add_right 32 i))
  have hle : decide (32 ≤ 32 + i) = true := decide_eq_true (Nat.le_add_right 32 i)
  rw [hnv0, Bool.false_and, Bool.false_or, hle, Bool.and_true, Nat.add_sub_cancel_left]
  by_cases hi : i < 32
  · have h64 : decide (32 + i < 64) = true := decide_eq_true (Nat.add_lt_add_left hi 32)
    rw [h64, Bool.true_and]
  · have h64 : decide (32 + i < 64) = false :=
      decide_eq_false (fun h => hi (Nat.lt_of_add_lt_add_left h))
    rw [h64, Bool.false_and, ← Nat.mod_eq_of_lt hcap, Nat.testBit_mod_two_pow,
      decide_eq_false hi, Bool.false_and]

private theorem wdesc_pack_neg (wneg wlimbs : BitVec 64)
    (hwn : wneg = 0#64 ∨ wneg = 1#64) :
    (wneg ||| (wlimbs <<< (1 : BitVec 64))) &&& 1#64 = wneg := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
  have hlt2 : wneg.toNat < 2 ^ 1 := by rcases hwn with rfl | rfl <;> decide
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, testBit_bv_or_shl1,
    ← Nat.mod_eq_of_lt hlt2, Nat.testBit_mod_two_pow]
  by_cases hi : i < 1
  · have hge : ¬ 1 ≤ i := Nat.not_le.mpr hi
    simp only [hi, hge, decide_true, decide_false, Bool.and_false, Bool.false_and,
      Bool.or_false, Bool.true_and]
  · simp only [hi, decide_false, Bool.false_and]

private theorem wdesc_pack_limbs (wneg wlimbs : BitVec 64)
    (hwn : wneg = 0#64 ∨ wneg = 1#64) (hwl : wlimbs.toNat < 2 ^ 63) :
    (wneg ||| (wlimbs <<< (1 : BitVec 64))).toNat / 2 = wlimbs.toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  have hlt2 : wneg.toNat < 2 ^ 1 := by rcases hwn with rfl | rfl <;> decide
  rw [show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
    testBit_bv_or_shl1, ← Nat.mod_eq_of_lt hlt2, Nat.testBit_mod_two_pow]
  have hwn0 : decide (1 + i < 1) = false :=
    decide_eq_false (Nat.not_lt.mpr (Nat.le_add_right 1 i))
  have hle : decide (1 ≤ 1 + i) = true := decide_eq_true (Nat.le_add_right 1 i)
  rw [hwn0, Bool.false_and, Bool.false_or, hle, Bool.and_true, Nat.add_sub_cancel_left]
  by_cases hi : i < 63
  · have h64 : decide (1 + i < 64) = true := decide_eq_true (Nat.add_lt_add_left hi 1)
    rw [h64, Bool.true_and]
  · have h64 : decide (1 + i < 64) = false :=
      decide_eq_false (fun h => hi (Nat.lt_of_add_lt_add_left h))
    rw [h64, Bool.false_and, ← Nat.mod_eq_of_lt hwl, Nat.testBit_mod_two_pow,
      decide_eq_false hi, Bool.false_and]

/-- Algebraic step updating the loop invariants for `lfk_accum_bn`. -/
private theorem lfk_bn_inv_step
    {pws posWs' negWs' plenWs' nlenWs' pos1 neg1 pl1 nl1 wSlice : List (BitVec 64)}
    {hs : List LinHyp} {ws : List Int} {nVars accCap pIdx nt wlimbs : Nat}
    {kindBv wneg hasStrict hasStrict' : BitVec 64} {k : HypKind}
    (hhsl : hs.length = ws.length)
    (hkind_nat : kindBv.toNat = (pws.getD pIdx 0#64).toNat % 256)
    (hklt : k = .lt ↔ (pws.getD pIdx 0#64).toNat % 256 = 1)
    (hkeq : k = .eq ↔ (pws.getD pIdx 0#64).toNat % 256 = 2)
    (hvars : ∀ hyp ∈ hs, ∀ t ∈ hyp.terms, t.var < nVars)
    (hnn : ∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0)
    (hst1 : hasStrict = 1#64 → ∃ i, ∃ (hi : i < hs.length),
      (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0)
    (hacc : ∀ v < nVars,
      (plenWs'.getD v 0#64).toNat ≤ accCap ∧ (nlenWs'.getD v 0#64).toNat ≤ accCap ∧
      accValBn posWs' negWs' plenWs' nlenWs' v accCap = weightedCoeff hs ws v)
    (hnn_cur : kindBv ≠ 2#64 → wneg = 0#64)
    (hst'1 : hasStrict' = 1#64 → hasStrict = 1#64 ∨
      (kindBv = 1#64 ∧ 0 < limbsVal (wSlice.take wlimbs)))
    (hv_cur : ∀ t ∈ decodeTerms pws (pIdx + 1) nt, t.var < nVars)
    (ha_cur : ∀ v < nVars,
      (pl1.getD v 0#64).toNat ≤ accCap ∧ (nl1.getD v 0#64).toNat ≤ accCap ∧
      accValBn pos1 neg1 pl1 nl1 v accCap =
        accValBn posWs' negWs' plenWs' nlenWs' v accCap +
          signedMag (limbsVal (wSlice.take wlimbs)) wneg *
            termsCoeff (decodeTerms pws (pIdx + 1) nt) v) :
    let newHyp : LinHyp := ⟨k, decodeTerms pws (pIdx + 1) nt⟩
    let wInt := signedMag (limbsVal (wSlice.take wlimbs)) wneg
    (∀ hyp ∈ hs ++ [newHyp], ∀ t ∈ hyp.terms, t.var < nVars) ∧
    (∀ i (hi : i < (hs ++ [newHyp]).length),
      ((hs ++ [newHyp])[i]'hi).kind ≠ .eq → 0 ≤ (ws ++ [wInt]).getD i 0) ∧
    (hasStrict' = 1#64 → ∃ i, ∃ (hi : i < (hs ++ [newHyp]).length),
      ((hs ++ [newHyp])[i]'hi).kind = .lt ∧ 0 < (ws ++ [wInt]).getD i 0) ∧
    (∀ v < nVars,
      (pl1.getD v 0#64).toNat ≤ accCap ∧ (nl1.getD v 0#64).toNat ≤ accCap ∧
      accValBn pos1 neg1 pl1 nl1 v accCap = weightedCoeff (hs ++ [newHyp]) (ws ++ [wInt]) v) := by
  intro newHyp wInt
  have hlen_hs : (hs ++ [newHyp]).length = hs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hyp hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hvars hyp h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hv_cur
  · intro i hi hne_eq
    by_cases hi_lt : i < hs.length
    · rw [List.getElem_append_left hi_lt] at hne_eq
      rw [show (ws ++ [wInt]).getD i 0 = ws.getD i 0 by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (hhsl ▸ hi_lt)]]
      exact hnn i hi_lt hne_eq
    · have hi_le : hs.length ≤ i := Nat.le_of_not_lt hi_lt
      have hi_lt' : i < hs.length + 1 := hlen_hs ▸ hi
      have hi_eq : i = hs.length := Nat.le_antisymm (Nat.lt_succ_iff.mp hi_lt') hi_le
      subst hi_eq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hne_eq
      rw [show (ws ++ [wInt]).getD hs.length 0 = wInt by
        simp only [List.getD_eq_getElem?_getD, hhsl,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]]
      have hkb_ne2 : kindBv ≠ 2#64 := by
        intro h2; apply hne_eq; apply hkeq.mpr; rw [← hkind_nat, h2]; rfl
      dsimp only [wInt]; rw [hnn_cur hkb_ne2]
      simp only [signedMag, ↓reduceIte, Int.natCast_nonneg]
  · intro hs1
    rcases hst'1 hs1 with hprev | ⟨hk1, hmag_pos⟩
    · obtain ⟨i, hi, hk_lt, hw_pos⟩ := hst1 hprev
      refine ⟨i, hlen_hs ▸ Nat.lt_succ_of_lt hi, ?_, ?_⟩
      · rw [List.getElem_append_left hi]; exact hk_lt
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hhsl ▸ hi)]
        exact hw_pos
    · refine ⟨hs.length, hlen_hs ▸ Nat.lt_succ_self hs.length, ?_, ?_⟩
      · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
        exact hklt.mpr (by rw [← hkind_nat, hk1]; rfl)
      · simp only [List.getD_eq_getElem?_getD, hhsl,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        dsimp only [wInt]; rw [hnn_cur (by rw [hk1]; decide)]
        simp only [signedMag, ↓reduceIte, Int.natCast_pos]; exact hmag_pos
  · intro v hv
    obtain ⟨hpv, hnv, hav⟩ := ha_cur v hv
    refine ⟨hpv, hnv, ?_⟩
    rw [hav, (hacc v hv).2.2, weightedCoeff_append hs [newHyp] ws [wInt] hhsl v]
    dsimp only [newHyp, wInt]
    simp only [weightedCoeff, Int.add_zero]

private theorem sep12_rework
    {P C A0 A1 A2 A3 A4 A5 A6 A7 T R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R) m) :
    ((A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T) ⋆ (P ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep3_rework_out {W P C R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ (P ⋆ C ⋆ R)) m) : (P ⋆ C ⋆ W ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep14_cert_unslice_out
    {Cpre Cmid Cpost P A0 A1 A2 A3 A4 A5 A6 A7 T R : Mem 64 → Prop} {m : Mem 64}
    (h : (Cmid ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ P ⋆ (Cpre ⋆ Cpost ⋆ A5 ⋆ T ⋆ R)) m) :
    ((Cpre ⋆ Cmid ⋆ Cpost) ⋆ (P ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep12_cert_unslice_fin
    {C P A0 A1 A2 A3 A4 A5 A6 A7 T R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (P ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R)) m) :
    (P ⋆ C ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep12_prob_unslice_out
    {Ppre Pmid Ppost W A0 A1 A2 A3 A4 A6 A7 R : Mem 64 → Prop} {m : Mem 64}
    (h : (Pmid ⋆ W ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ (Ppre ⋆ Ppost ⋆ R)) m) :
    ((Ppre ⋆ Pmid ⋆ Ppost) ⋆ (W ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep10_prob_unslice_fin
    {P W A0 A1 A2 A3 A4 A6 A7 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ (W ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ R)) m) :
    (W ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ P ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep12_head0 {P C A0 A1 A2 A3 A4 A5 A6 A7 T R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R) m) :
    (P ⋆ (C ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep12_head1 {P C A0 A1 A2 A3 A4 A5 A6 A7 T R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R) m) :
    (C ⋆ (P ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep12_w1_in {P C A0 A1 A2 A3 A4 A5 A6 A7 T R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R) m) :
    (A5 ⋆ (P ⋆ C ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ T ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep12_w1_out1 {P C A0 A1 A2 A3 A4 A5 A6 A7 T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A5 ⋆ (P ⋆ C ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ T ⋆ R)) m) :
    (P ⋆ C ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep12_w1_out2 {P C A0 A1 A2 A3 A4 A5 A6 A7 T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A5 ⋆ (P ⋆ C ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ T ⋆ R)) m) :
    (A5 ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ P ⋆ (C ⋆ T ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep12_re_w1 {P C A0 A1 A2 A3 A4 A5 A6 A7 T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A5 ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ P ⋆ (C ⋆ T ⋆ R)) m) :
    (P ⋆ C ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep14_cert_slice
    {Cpre Cmid Cpost P A0 A1 A2 A3 A4 A5 A6 A7 T R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ (Cpre ⋆ Cmid ⋆ Cpost) ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R) m) :
    (Cmid ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ P ⋆ (Cpre ⋆ Cpost ⋆ A5 ⋆ T ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep12_prob_slice
    {Ppre Pmid Ppost W A0 A1 A2 A3 A4 A6 A7 R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ (Ppre ⋆ Pmid ⋆ Ppost) ⋆ R) m) :
    (Pmid ⋆ W ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ (Ppre ⋆ Ppost ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep12_eq_mem {P C A0 A1 A2 A3 A4 A5 A6 A7 T R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R) m) :
    (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ (P ⋆ C ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep10_trim_mem {W A0 A1 A2 A3 A4 A6 A7 P R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ P ⋆ R) m) :
    (W ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ P ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep12_zero_in {P C A0 A1 A2 A3 A4 A5 A6 A7 T R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T) ⋆ R) m) :
    ((A2 ⋆ A3) ⋆ (P ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep12_zero_out {P C A0 A1 A2 A3 A4 A5 A6 A7 T R : Mem 64 → Prop} {m : Mem 64}
    (h : ((A2 ⋆ A3) ⋆ (P ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R)) m) :
    (P ⋆ C ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ T ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_hdr0 {P C W R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ W ⋆ R) m) : (P ⋆ (C ⋆ W ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_hdr1 {P C W R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ W ⋆ R) m) : (C ⋆ (P ⋆ W ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_bytes_in {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (C ⋆ D) ⋆ R) m) : (A ⋆ B ⋆ C ⋆ (D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_bytes_out {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ (D ⋆ R)) m) : (A ⋆ B ⋆ (C ⋆ D) ⋆ R) m := sep_cast h (by ac_rfl)

/-- Compact memory predicate for the 9-slice `lfk_accum_bn` workspace. -/
private def LfkBnMem (probPtr certPtr workPtr : BitVec 64)
    (pws cws tail0 : List (BitVec 64)) (R : Mem 64 → Prop) (nVars accCap : Nat)
    (posWs negWs plenWs nlenWs coeffWs w1Ws prodWs sumWs : List (BitVec 64)) : Mem 64 → Prop :=
  let nvCap := nVars * accCap
  array64 probPtr pws ⋆ array64 certPtr cws ⋆
  array64 workPtr posWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) negWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) plenWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) nlenWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) coeffWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))) w1Ws ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) prodWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))) sumWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCap))) tail0 ⋆ R

/-- Length constraints for the 8 mutable slices of `LfkBnMem`. -/
private def LfkBnLens (nVars accCap : Nat)
    (posWs negWs plenWs nlenWs coeffWs w1Ws prodWs sumWs : List (BitVec 64)) : Prop :=
  posWs.length = nVars * accCap ∧ negWs.length = nVars * accCap ∧
  plenWs.length = nVars ∧ nlenWs.length = nVars ∧
  coeffWs.length = 1 ∧ w1Ws.length = 1 ∧
  prodWs.length = accCap ∧ sumWs.length = accCap

/-- Re-assemble the 9-piece `lfk_accum_bn` workspace into `array64 workPtr wws'`. -/
private theorem lfk_bn_rework {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64} {nVars accCap wlen : Nat}
    (hfit : wlen < 2 ^ 58)
    (hneed : 2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap ≤ wlen)
    (hl : LfkBnLens nVars accCap s0 s1 s2 s3 s4 s5 s6 s7)
    (htl : tail0.length = wlen - (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap))
    (hm' : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 m') :
    ∃ wws' : List (BitVec 64), wws'.length = wlen ∧
      (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' := by
  rcases hl with ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩
  let nvCap := nVars * accCap
  have hsum : s0.length + s1.length + s2.length + s3.length + s4.length + s5.length +
      s6.length + s7.length + tail0.length = wlen := by
    rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, htl]
    rw [← Nat.two_mul nvCap, Nat.add_assoc (2 * nvCap) nVars nVars, ← Nat.two_mul nVars,
      Nat.add_assoc (2 * nvCap + 2 * nVars) 1 1,
      Nat.add_assoc (2 * nvCap + 2 * nVars + 2) accCap accCap, ← Nat.two_mul accCap]
    exact Nat.add_sub_cancel' hneed
  have hwlen : (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ tail0).length = wlen := by
    simp only [List.length_append]; exact hsum
  have hfit8 : 8 * (s0.length + s1.length + s2.length + s3.length + s4.length + s5.length +
      s6.length + s7.length + tail0.length) ≤ 2 ^ 64 := hsum.symm ▸ mul8_le_pow64 hfit
  refine ⟨s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ tail0, hwlen, ?_⟩
  have hu := unsplit_bn_work workPtr s0 s1 s2 s3 s4 s5 s6 s7 tail0 nVars accCap
    hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hfit8
  dsimp only [LfkBnMem] at hm'
  dsimp only at hu
  have hgrp := sep12_rework hm'
  rw [hu] at hgrp
  exact sep3_rework_out hgrp

private theorem plen_nlen_join (workPtr : BitVec 64) (nvCap nVars : Nat)
    (a b : List (BitVec 64)) (ha : a.length = nVars) (hb : b.length = nVars)
    (hfit : 2 * nVars < 2 ^ 58) :
    (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) a ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) b) =
    array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (a ++ b) := by
  have hab_len : (a ++ b).length = 2 * nVars := by
    rw [List.length_append, ha, hb, Nat.two_mul]
  have hle : nVars ≤ (a ++ b).length := by rw [hab_len, Nat.two_mul]; exact Nat.le_add_right _ _
  have hfit8 : 8 * (a ++ b).length ≤ 2 ^ 64 := hab_len.symm ▸ mul8_le_pow64 hfit
  have hsp := array64_split (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (a ++ b) nVars hle hfit8
  have htk : (a ++ b).take nVars = a := by rw [← ha, List.take_left]
  have hdr : (a ++ b).drop nVars = b := by rw [← ha, List.drop_left]
  have haddr : workPtr + BitVec.ofNat 64 (8 * (2 * nvCap)) + BitVec.ofNat 64 (8 * nVars) =
      workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ← Nat.add_mod, Nat.mul_add]
  rw [htk, hdr, haddr] at hsp; exact hsp.symm

private theorem list_replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp only [Nat.zero_add, List.replicate_zero, List.nil_append]
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem plen_nlen_zero_split (workPtr : BitVec 64) (nvCap nVars : Nat)
    (hfit : 2 * nVars < 2 ^ 58) :
    array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (List.replicate (2 * nVars) 0#64) =
    (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (List.replicate nVars 0#64) ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars)))
       (List.replicate nVars 0#64)) := by
  rw [Nat.two_mul nVars, list_replicate_add]
  exact (plen_nlen_join workPtr nvCap nVars _ _ List.length_replicate List.length_replicate
    hfit).symm

/-- Re-insert a sliced chunk of `cert` back into `LfkBnMem`. -/
private theorem lfk_bn_cert_unslice {probPtr certPtr workPtr : BitVec 64}
    {pws cws w1Ws tail0 pos1 neg1 pl1 nl1 cf1 pr1 sm1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64} {nVars accCap ci wl : Nat}
    (hfit : ci + wl ≤ cws.length) (hcfit : cws.length < 2 ^ 58)
    (hm' :
      (array64 (certPtr + BitVec.ofNat 64 (8 * ci)) ((cws.drop ci).take wl) ⋆
       array64 workPtr pos1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) pl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) nl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) cf1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) pr1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         sm1 ⋆
       array64 probPtr pws ⋆
       (array64 certPtr (cws.take ci) ⋆
        array64 (certPtr + BitVec.ofNat 64 (8 * (ci + wl))) (cws.drop (ci + wl)) ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) w1Ws ⋆
        array64
          (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
          tail0 ⋆ R)) m') :
    LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      pos1 neg1 pl1 nl1 cf1 w1Ws pr1 sm1 m' := by
  have hcsl := array64_slice certPtr cws ci wl hfit (mul8_le_pow64 hcfit)
  dsimp only [LfkBnMem]
  have hgrp := sep14_cert_unslice_out hm'
  rw [← hcsl] at hgrp
  exact sep12_cert_unslice_fin hgrp

/-- Re-insert a sliced chunk of `prob` back after `lfk_accum_hyp_bn`. -/
private theorem lfk_bn_prob_unslice {probPtr wptr workPtr : BitVec 64}
    {pws wSlice pos1 neg1 pl1 nl1 cf1 pr1 sm1 : List (BitVec 64)}
    {RF : Mem 64 → Prop} {m1 : Mem 64} {nVars accCap pi len : Nat}
    (hfit : pi + len ≤ pws.length) (hpfit : pws.length < 2 ^ 58)
    (hm1_sl :
      (array64 (probPtr + BitVec.ofNat 64 (8 * pi)) ((pws.drop pi).take len) ⋆
       array64 wptr wSlice ⋆ array64 workPtr pos1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) pl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) nl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) cf1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) pr1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         sm1 ⋆
       (array64 probPtr (pws.take pi) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (pi + len))) (pws.drop (pi + len)) ⋆ RF)) m1) :
    (array64 wptr wSlice ⋆ array64 workPtr pos1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) pl1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) nl1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) cf1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) pr1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) sm1 ⋆
     array64 probPtr pws ⋆ RF) m1 := by
  have hpsl := array64_slice probPtr pws pi len hfit (mul8_le_pow64 hpfit)
  have hgrp := sep12_prob_unslice_out hm1_sl
  rw [← hpsl] at hgrp
  exact sep10_prob_unslice_fin hgrp

private theorem lfk_bn_load_prob {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap : Nat} {idx : BitVec 64}
    (hlt : idx.toNat < pws.length)
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    loadVal ml i64 (probPtr + idx * 8) = some (pws[idx.toNat]'hlt) := by
  rw [addr_mul8 probPtr idx idx.toNat rfl]
  dsimp only [LfkBnMem] at hm
  exact loadVal_array64 hlt (sep12_head0 hm)

private theorem lfk_bn_load_cert {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap : Nat} {idx : BitVec 64}
    (hlt : idx.toNat < cws.length)
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    loadVal ml i64 (certPtr + idx * 8) = some (cws[idx.toNat]'hlt) := by
  rw [addr_mul8 certPtr idx idx.toNat rfl]
  dsimp only [LfkBnMem] at hm
  exact loadVal_array64 hlt (sep12_head1 hm)

private theorem lfk_bn_store_w1 {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap : Nat} (wmag : BitVec 64)
    (hs5 : s5.length = 1)
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    let w1Ptr := workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))
    let m1 := storeMem ml i64 (w1Ptr + BitVec.ofNat 64 (8 * 0)) wmag
    let w1Ws1 := s5.set 0 wmag
    storeOk ml i64 (w1Ptr + BitVec.ofNat 64 (8 * 0)) ∧
    LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 w1Ws1 s6 s7 m1 ∧
    (array64 w1Ptr w1Ws1 ⋆
     array64 workPtr s0 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) s7 ⋆
     array64 probPtr pws ⋆
     (array64 certPtr cws ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
        tail0 ⋆ R)) m1 := by
  dsimp only [LfkBnMem] at hm ⊢
  have hlt1 : 0 < s5.length := by rw [hs5]; exact Nat.zero_lt_one
  obtain ⟨hok, hst⟩ := store_array64 wmag (i := 0) hlt1 (sep12_w1_in hm)
  exact ⟨hok, sep12_w1_out1 hst, sep12_w1_out2 hst⟩

private theorem lfk_bn_re_w1 {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 w1Ws1 pos1 neg1 pl1 nl1 cf1 pr1 sm1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64} {nVars accCap : Nat}
    (hm' :
      (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) w1Ws1 ⋆
       array64 workPtr pos1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) pl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) nl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) cf1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) pr1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         sm1 ⋆
       array64 probPtr pws ⋆
       (array64 certPtr cws ⋆
        array64
          (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
          tail0 ⋆ R)) m') :
    LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      pos1 neg1 pl1 nl1 cf1 w1Ws1 pr1 sm1 m' := by
  dsimp only [LfkBnMem]; exact sep12_re_w1 hm'

private theorem lfk_bn_cert_slice {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap ci wl : Nat}
    (hfit : ci + wl ≤ cws.length) (hcfit : cws.length < 2 ^ 58)
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    (array64 (certPtr + BitVec.ofNat 64 (8 * ci)) ((cws.drop ci).take wl) ⋆
     array64 workPtr s0 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) s7 ⋆
     array64 probPtr pws ⋆
     (array64 certPtr (cws.take ci) ⋆
      array64 (certPtr + BitVec.ofNat 64 (8 * (ci + wl))) (cws.drop (ci + wl)) ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) s5 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
        tail0 ⋆ R)) ml := by
  dsimp only [LfkBnMem] at hm
  rw [array64_slice certPtr cws ci wl hfit (mul8_le_pow64 hcfit)] at hm
  exact sep14_cert_slice hm

private theorem lfk_bn_prob_slice {probPtr wptr workPtr : BitVec 64}
    {pws wSlice s0 s1 s2 s3 s4 s6 s7 : List (BitVec 64)}
    {RF : Mem 64 → Prop} {mw : Mem 64} {nVars accCap pi len : Nat}
    (hfit : pi + len ≤ pws.length) (hpfit : pws.length < 2 ^ 58)
    (hm :
      (array64 wptr wSlice ⋆ array64 workPtr s0 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         s7 ⋆
       array64 probPtr pws ⋆ RF) mw) :
    (array64 (probPtr + BitVec.ofNat 64 (8 * pi)) ((pws.drop pi).take len) ⋆
     array64 wptr wSlice ⋆ array64 workPtr s0 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) s7 ⋆
     (array64 probPtr (pws.take pi) ⋆
      array64 (probPtr + BitVec.ofNat 64 (8 * (pi + len))) (pws.drop (pi + len)) ⋆ RF)) mw := by
  rw [array64_slice probPtr pws pi len hfit (mul8_le_pow64 hpfit)] at hm
  exact sep12_prob_slice hm

private theorem lfk_bn_eq_mem {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap : Nat}
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    (array64 workPtr s0 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
     (array64 probPtr pws ⋆ array64 certPtr cws ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) s5 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) s7 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
        tail0 ⋆ R)) ml := by
  dsimp only [LfkBnMem] at hm; exact sep12_eq_mem hm

private theorem lfk_bn_trim_mem {probPtr wptr workPtr : BitVec 64}
    {pws wSlice s0 s1 s2 s3 s4 s6 s7 : List (BitVec 64)}
    {RF : Mem 64 → Prop} {mw : Mem 64} {nVars accCap : Nat}
    (hm :
      (array64 wptr wSlice ⋆ array64 workPtr s0 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         s7 ⋆
       array64 probPtr pws ⋆ RF) mw) :
    (array64 wptr wSlice ⋆
     (array64 workPtr s0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) s7 ⋆
      array64 probPtr pws ⋆ RF)) mw := sep10_trim_mem hm

private theorem lfk_bn_zero_mem {probPtr certPtr workPtr : BitVec 64}
    {pws cws wws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64} {nVars accCap : Nat}
    (hneed : 2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap ≤ wws.length)
    (hwfit : wws.length < 2 ^ 58)
    (hnvFit : 2 * nVars < 2 ^ 58)
    (hm : (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) mem) :
    let nvCap := nVars * accCap
    let pos0 := wws.take nvCap
    let neg0 := (wws.drop nvCap).take nvCap
    let plen0 := (wws.drop (2 * nvCap)).take nVars
    let nlen0 := (wws.drop (2 * nvCap + nVars)).take nVars
    let coeff0 := (wws.drop (2 * nvCap + 2 * nVars)).take 1
    let w10 := (wws.drop (2 * nvCap + 2 * nVars + 1)).take 1
    let prod0 := (wws.drop (2 * nvCap + 2 * nVars + 2)).take accCap
    let sum0 := (wws.drop (2 * nvCap + 2 * nVars + 2 + accCap)).take accCap
    let tail0 := wws.drop (2 * nvCap + 2 * nVars + 2 + 2 * accCap)
    (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (plen0 ++ nlen0) ⋆
     (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr pos0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) neg0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) coeff0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))) w10 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) prod0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))) sum0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCap)))
        tail0 ⋆ R)) mem := by
  intro nvCap pos0 neg0 plen0 nlen0 coeff0 w10 prod0 sum0 tail0
  have hwsp := split_bn_work workPtr wws nVars accCap hneed (mul8_le_pow64 hwfit)
  rw [hwsp] at hm
  have hgrp := sep12_zero_in hm
  have hle_nl : 2 * nvCap + nVars + nVars ≤ wws.length := by
    rw [Nat.add_assoc (2 * nvCap) nVars nVars, ← Nat.two_mul nVars]
    exact Nat.le_trans (Nat.le_add_right _ 2)
      (Nat.le_trans (Nat.le_add_right _ (2 * accCap)) hneed)
  have hle_pl : 2 * nvCap + nVars ≤ wws.length :=
    Nat.le_trans (Nat.le_add_right _ nVars) hle_nl
  have hpl_len : plen0.length = nVars := take_drop_length wws (2 * nvCap) nVars hle_pl
  have hnl_len : nlen0.length = nVars := take_drop_length wws (2 * nvCap + nVars) nVars hle_nl
  rw [plen_nlen_join workPtr nvCap nVars plen0 nlen0 hpl_len hnl_len hnvFit] at hgrp
  exact hgrp

private theorem lfk_bn_zero_post {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 pos0 neg0 coeff0 w10 prod0 sum0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m0 : Mem 64} {nVars accCap : Nat}
    (hfit : 2 * nVars < 2 ^ 58)
    (hm0 :
      (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap))))
        (List.replicate (2 * nVars) 0#64) ⋆
       (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr pos0 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg0 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) coeff0 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) w10 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) prod0 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
          sum0 ⋆
        array64
          (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
          tail0 ⋆ R)) m0) :
    LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      pos0 neg0 (List.replicate nVars 0#64) (List.replicate nVars 0#64)
      coeff0 w10 prod0 sum0 m0 := by
  rw [plen_nlen_zero_split workPtr (nVars * accCap) nVars hfit] at hm0
  dsimp only [LfkBnMem]; exact sep12_zero_out hm0

private theorem lfk_bn_need_le {wlenW nVarsBv accCapBv : BitVec 64} {wwsLen : Nat}
    (hwl : wlenW.toNat = wwsLen) (hnv : nVarsBv.toNat ≤ 0x100000) (hcap : accCapBv.toNat ≤ 1026)
    (hneed_ok : BitVec.ult wlenW ((2 : BitVec 64) * (nVarsBv * accCapBv) +
      (2 : BitVec 64) * nVarsBv + 2 + (2 : BitVec 64) * accCapBv) = false) :
    let nvCap := nVarsBv.toNat * accCapBv.toNat
    (nVarsBv * accCapBv).toNat = nvCap ∧
    ((2 : BitVec 64) * (nVarsBv * accCapBv)).toNat = 2 * nvCap ∧
    ((2 : BitVec 64) * nVarsBv).toNat = 2 * nVarsBv.toNat ∧
    2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat ≤ wwsLen := by
  intro nvCap
  have hnvCap_le : nvCap ≤ 0x100000 * 1026 := Nat.mul_le_mul hnv hcap
  have hnvCap_lt : nvCap < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hnvCap_le (by decide : 0x100000 * 1026 < 2 ^ 64)
  have h2nvCap_lt : 2 * nvCap < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnvCap_le)
      (by decide : 2 * (0x100000 * 1026) < 2 ^ 64)
  have h2nv_lt : 2 * nVarsBv.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnv) (by decide : 2 * 0x100000 < 2 ^ 64)
  have h2cap_lt : 2 * accCapBv.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcap) (by decide : 2 * 1026 < 2 ^ 64)
  have hsum_le : 2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat ≤
      2 * (0x100000 * 1026) + 2 * 0x100000 + 2 + 2 * 1026 :=
    Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left 2 hnvCap_le) (Nat.mul_le_mul_left 2 hnv))
        (Nat.le_refl 2))
      (Nat.mul_le_mul_left 2 hcap)
  have hsum_lt64 : 2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hsum_le
      (by decide : 2 * (0x100000 * 1026) + 2 * 0x100000 + 2 + 2 * 1026 < 2 ^ 64)
  have h12_lt64 : 2 * nvCap + 2 * nVarsBv.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _)) hsum_lt64
  have h123_lt64 : 2 * nvCap + 2 * nVarsBv.toNat + 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsum_lt64
  have hnvCap_bv : (nVarsBv * accCapBv).toNat = nvCap := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hnvCap_lt]
  have h2nvCap_bv : ((2 : BitVec 64) * (nVarsBv * accCapBv)).toNat = 2 * nvCap := by
    rw [BitVec.toNat_mul, hnvCap_bv, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt h2nvCap_lt]
  have h2nv_eq : ((2 : BitVec 64) * nVarsBv).toNat = 2 * nVarsBv.toNat := bv_mul2_toNat_lt h2nv_lt
  have h2cap_eq : ((2 : BitVec 64) * accCapBv).toNat = 2 * accCapBv.toNat :=
    bv_mul2_toNat_lt h2cap_lt
  have hsum_nat : ((2 : BitVec 64) * (nVarsBv * accCapBv) + (2 : BitVec 64) * nVarsBv + 2 +
      (2 : BitVec 64) * accCapBv).toNat =
      2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat := by
    have ha1_lt : ((2 : BitVec 64) * (nVarsBv * accCapBv)).toNat +
        ((2 : BitVec 64) * nVarsBv).toNat < 2 ^ 64 := by
      rw [h2nvCap_bv, h2nv_eq]; exact h12_lt64
    have ha1 : ((2 : BitVec 64) * (nVarsBv * accCapBv) + (2 : BitVec 64) * nVarsBv).toNat =
        2 * nvCap + 2 * nVarsBv.toNat := by
      rw [bv_add_toNat_lt ha1_lt, h2nvCap_bv, h2nv_eq]
    have ha2_lt : ((2 : BitVec 64) * (nVarsBv * accCapBv) + (2 : BitVec 64) * nVarsBv).toNat +
        (2 : BitVec 64).toNat < 2 ^ 64 := by
      rw [ha1, show (2 : BitVec 64).toNat = 2 from rfl]; exact h123_lt64
    have ha2 : ((2 : BitVec 64) * (nVarsBv * accCapBv) + (2 : BitVec 64) * nVarsBv + 2).toNat =
        2 * nvCap + 2 * nVarsBv.toNat + 2 := by
      rw [bv_add_toNat_lt ha2_lt, ha1, show (2 : BitVec 64).toNat = 2 from rfl]
    have ha3_lt : ((2 : BitVec 64) * (nVarsBv * accCapBv) + (2 : BitVec 64) * nVarsBv + 2).toNat +
        ((2 : BitVec 64) * accCapBv).toNat < 2 ^ 64 := by
      rw [ha2, h2cap_eq]; exact hsum_lt64
    rw [bv_add_toNat_lt ha3_lt, ha2, h2cap_eq]
  have hle : ((2 : BitVec 64) * (nVarsBv * accCapBv) + (2 : BitVec 64) * nVarsBv + 2 +
      (2 : BitVec 64) * accCapBv).toNat ≤ wlenW.toNat := ult_false_le hneed_ok
  rw [hsum_nat, hwl] at hle
  exact ⟨hnvCap_bv, h2nvCap_bv, h2nv_eq, hle⟩

private theorem lfk_bn_hdr_loads {probPtr certPtr workPtr : BitVec 64}
    {pws cws wws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hp2 : 2 ≤ pws.length) (hc2 : 2 ≤ cws.length)
    (hm : (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) mem) :
    loadVal mem i64 (probPtr + 0 * 8) = some (pws[0]'(Nat.lt_of_lt_of_le Nat.zero_lt_two hp2)) ∧
    loadVal mem i64 (probPtr + 1 * 8) = some (pws[1]'(Nat.lt_of_lt_of_le Nat.one_lt_two hp2)) ∧
    loadVal mem i64 (certPtr + 0 * 8) = some (cws[0]'(Nat.lt_of_lt_of_le Nat.zero_lt_two hc2)) ∧
    loadVal mem i64 (certPtr + 1 * 8) = some (cws[1]'(Nat.lt_of_lt_of_le Nat.one_lt_two hc2)) :=
  ⟨by rw [addr_mul8 probPtr 0 0 rfl]
      exact loadVal_array64 (Nat.lt_of_lt_of_le Nat.zero_lt_two hp2) (sep4_hdr0 hm),
   by rw [addr_mul8 probPtr 1 1 rfl]
      exact loadVal_array64 (Nat.lt_of_lt_of_le Nat.one_lt_two hp2) (sep4_hdr0 hm),
   by rw [addr_mul8 certPtr 0 0 rfl]
      exact loadVal_array64 (Nat.lt_of_lt_of_le Nat.zero_lt_two hc2) (sep4_hdr1 hm),
   by rw [addr_mul8 certPtr 1 1 rfl]
      exact loadVal_array64 (Nat.lt_of_lt_of_le Nat.one_lt_two hc2) (sep4_hdr1 hm)⟩

private theorem lfk_bn_dw_bits (dw : BitVec 64) :
    ((dw &&& 1#64) = 0#64 ∨ (dw &&& 1#64) = 1#64) ∧
    (dw >>> (1 : BitVec 64)).toNat < 2 ^ 63 := by
  have hsh : (dw >>> (1 : BitVec 64)).toNat < 2 ^ 63 := by
    change (dw >>> (1 : Nat)).toNat < 2 ^ 63
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le dw.isLt (by decide : 2 ^ 64 ≤ 2 ^ 63 * 2 ^ 1))
  refine ⟨?_, hsh⟩
  have h1 : (dw &&& 1#64).toNat = dw.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have hle1 : (dw &&& 1#64).toNat ≤ 1 := by
    rw [h1]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1'
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1')

private theorem lfk_bn_guard_bounds {maxLimbsBv accCapBv : BitVec 64}
    (hac1 : accCapBv = maxLimbsBv + 2#64)
    (hml_nz : maxLimbsBv ≠ 0#64)
    (hml_le : BitVec.ult (1024 : BitVec 64) maxLimbsBv = false) :
    2 ≤ accCapBv.toNat ∧ accCapBv.toNat ≤ 1026 := by
  have hml_pos : 0 < maxLimbsBv.toNat :=
    Nat.pos_of_ne_zero (fun h0 => hml_nz (BitVec.eq_of_toNat_eq h0))
  have hml_le' : maxLimbsBv.toNat ≤ 1024 := ult_false_le hml_le
  have hfit : maxLimbsBv.toNat + 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hml_le' 2) (by decide : 1024 + 2 < 2 ^ 64)
  rw [hac1, bv_add_imm2_toNat hfit]
  exact ⟨Nat.le_add_left 2 maxLimbsBv.toNat, Nat.add_le_add_right hml_le' 2⟩

private theorem lfk_bn_hyp_hdr {pws : List (BitVec 64)} {pIdx : BitVec 64}
    (hp_lt : pIdx.toNat < pws.length)
    (hkind_ok : BitVec.ult 2 ((pws[pIdx.toNat]'hp_lt) &&& (255 : BitVec 64)) = false) :
    let hw := pws[pIdx.toNat]'hp_lt
    let kindBv := hw &&& (255 : BitVec 64)
    let ntBv := (hw >>> (8 : BitVec 64)) &&& (16777215 : BitVec 64)
    kindBv.toNat = (pws.getD pIdx.toNat 0#64).toNat % 256 ∧
    ntBv.toNat = ((pws.getD pIdx.toNat 0#64).toNat / 256) % 2 ^ 24 ∧
    kindBv.toNat ≤ 2 ∧ ntBv.toNat < 2 ^ 24 := by
  intro hw kindBv ntBv
  have hkind_nat : kindBv.toNat = (pws.getD pIdx.toNat 0#64).toNat % 256 := by
    simp only [kindBv, hw, lfk_getElem_getD0, BitVec.toNat_and,
      show (255 : BitVec 64).toNat = 2 ^ 8 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have hnt_nat : ntBv.toNat = ((pws.getD pIdx.toNat 0#64).toNat / 256) % 2 ^ 24 := by
    have hsh : (hw >>> (8 : BitVec 64)).toNat = (pws.getD pIdx.toNat 0#64).toNat / 256 := by
      change (hw >>> (8 : Nat)).toNat = _
      dsimp only [hw]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, lfk_getElem_getD0]
    simp only [ntBv, BitVec.toNat_and, hsh,
      show (16777215 : BitVec 64).toNat = 2 ^ 24 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 24
  have hkind_le2 : kindBv.toNat ≤ 2 := ult_false_le hkind_ok
  exact ⟨hkind_nat, hnt_nat, hkind_le2, by rw [hnt_nat]; exact Nat.mod_lt _ (by decide)⟩

private def LfkBnLoopInv (probPtr certPtr workPtr : BitVec 64)
    (pws cws tail0 : List (BitVec 64)) (R : Mem 64 → Prop)
    (nVars nHyps accCap : Nat) :
    Tup Val [i64, i64, i64, i64] → Mem 64 → Prop :=
  fun (h, pIdx, cIdx, hasStrict, ()) ml =>
    ∃ (posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' : List (BitVec 64))
      (hs : List LinHyp) (ws : List Int),
      h.toNat ≤ nHyps ∧ pIdx.toNat ≤ pws.length ∧ cIdx.toNat ≤ cws.length ∧
      LfkBnLens nVars accCap
        posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' ∧
      LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
        posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' ml ∧
      decodeHyps pws h.toNat 2 = some (hs, pIdx.toNat) ∧
      hs.length = h.toNat ∧ ws.length = h.toNat ∧
      (∀ hyp ∈ hs, ∀ t ∈ hyp.terms, t.var < nVars) ∧
      (∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0) ∧
      (hasStrict = 0#64 ∨ hasStrict = 1#64) ∧
      (hasStrict = 1#64 → ∃ i, ∃ (hi : i < hs.length),
        (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0) ∧
      (∀ v < nVars,
        (plenWs'.getD v 0#64).toNat ≤ accCap ∧
        (nlenWs'.getD v 0#64).toNat ≤ accCap ∧
        accValBn posWs' negWs' plenWs' nlenWs' v accCap = weightedCoeff hs ws v)

private def LfkBnWeightPost (probPtr certPtr workPtr : BitVec 64)
    (pws cws tail0 : List (BitVec 64)) (R : Mem 64 → Prop)
    (nVars accCap : Nat)
    (posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' : List (BitVec 64)) :
    Tup Val [i64, i64, i64, i64] → Mem 64 → Prop :=
  let nvCap := nVars * accCap
  let negPtr := workPtr + BitVec.ofNat 64 (8 * nvCap)
  let plenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))
  let nlenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))
  let coeffPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))
  let prodPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))
  let sumPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))
  fun (cIdx', wptr, wneg, wlimbs, ()) m_w =>
    ∃ (w1Ws1 wSlice : List (BitVec 64)) (RF : Mem 64 → Prop),
      w1Ws1.length = 1 ∧ cIdx'.toNat ≤ cws.length ∧
      (wneg = 0#64 ∨ wneg = 1#64) ∧
      wlimbs.toNat ≤ wSlice.length ∧ wlimbs.toNat + 1 ≤ accCap ∧
      LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
        posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws1 prodWs' sumWs' m_w ∧
      (array64 wptr wSlice ⋆
       array64 workPtr posWs' ⋆ array64 negPtr negWs' ⋆
       array64 plenPtr plenWs' ⋆ array64 nlenPtr nlenWs' ⋆
       array64 coeffPtr coeffWs' ⋆ array64 prodPtr prodWs' ⋆ array64 sumPtr sumWs' ⋆
       array64 probPtr pws ⋆ RF) m_w ∧
      (∀ pos1 neg1 pl1 nl1 cf1 pr1 sm1 m',
        (array64 wptr wSlice ⋆
         array64 workPtr pos1 ⋆ array64 negPtr neg1 ⋆
         array64 plenPtr pl1 ⋆ array64 nlenPtr nl1 ⋆
         array64 coeffPtr cf1 ⋆ array64 prodPtr pr1 ⋆ array64 sumPtr sm1 ⋆
         array64 probPtr pws ⋆ RF) m' →
        LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
          pos1 neg1 pl1 nl1 cf1 w1Ws1 pr1 sm1 m')

private theorem lfk_accum_bn_read_weight {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr clenW workPtr w1Addr flagsBv accCapBv h cIdx : BitVec 64}
    {pws cws tail0 posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' : List (BitVec 64)}
    {R : Mem 64 → Prop} {nVars nHyps : Nat} {ml : Mem 64}
    {Jw : Cont [i64, i64, i64, i64]}
    (hcl : clenW.toNat = cws.length) (hcfit : cws.length < 2 ^ 58)
    (hfl0Len : flagsBv = 0#64 → cws.length = 2 + nHyps)
    (hcapGe : 2 ≤ accCapBv.toNat)
    (hcl' : cIdx.toNat ≤ cws.length)
    (hw1l : w1Ws'.length = 1)
    (hml : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCapBv.toNat
      posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' ml)
    (hh_lt' : h.toNat < nHyps)
    (ha_w1 : w1Addr =
      workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCapBv.toNat) + 2 * nVars + 1)))
    (hFml : Q (0#64, ()) ml)
    (hJw : ∀ x m, LfkBnWeightPost probPtr certPtr workPtr pws cws tail0 R nVars accCapBv.toNat
      posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' x m → Jw x m) :
    (flagsBv = 0#64 →
      ∃ v, loadVal ml i64 (certPtr + (2 + h) * 8) = some v ∧
        wp Γ Q X
          (Expr.group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) =>
            Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p_1 =>
            Expr.let_ (op2 (.add i64) (Arg.var w1Addr) (Arg.var p_1.fst)) fun p_2 =>
            Expr.store (Arg.var p.fst) (Arg.var p_2.fst)
              (Expr.group (fun _ => Blocks.cons (fun (p' : Tup Val [i64]) =>
                Expr.jump Jw (Arg.var cIdx, Arg.var w1Addr,
                  Arg.var (v >>> (63 : BitVec 64)), Arg.var p'.fst, ())) Blocks.nil)
                fun Js =>
                Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var p.fst) (Arg.imm 0#64)) fun pc =>
                Expr.jnz (Arg.var pc.fst) (Expr.jump Js.fst (Arg.imm 0#64, ()))
                  (Expr.jump Js.fst (Arg.imm 1#64, ())))) Blocks.nil)
            fun Js =>
            Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var (v >>> (63 : BitVec 64)))
              (Arg.imm 0#64)) fun pc =>
            Expr.jnz (Arg.var pc.fst)
              (Expr.let_ (op2 (.sub i64) (Arg.imm 0#64) (Arg.var v)) fun ps =>
                Expr.jump Js.fst (Arg.var ps.fst, ()))
              (Expr.jump Js.fst (Arg.var v, ()))) ml) ∧
    (¬ flagsBv = 0#64 →
      (BitVec.ule clenW cIdx = true → Q (0#64, ()) ml) ∧
      (BitVec.ule clenW cIdx = false →
        ∃ v, loadVal ml i64 (certPtr + cIdx * 8) = some v ∧
          (BitVec.ult accCapBv (v >>> (1 : BitVec 64) + 1) = true → Q (0#64, ()) ml) ∧
          (BitVec.ult accCapBv (v >>> (1 : BitVec 64) + 1) = false →
            ((clenW - (cIdx + 1)).ult (v >>> (1 : BitVec 64)) = true → Q (0#64, ()) ml) ∧
            ((clenW - (cIdx + 1)).ult (v >>> (1 : BitVec 64)) = false →
              Jw (cIdx + 1 + v >>> (1 : BitVec 64), certPtr + (cIdx + 1) * 8,
                v &&& 1#64, v >>> (1 : BitVec 64), ()) ml)))) := by
  let nvCap := nVars * accCapBv.toNat
  let w1Ptr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))
  let tailPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCapBv.toNat))
  have hcfit64 : cws.length < 2 ^ 64 := Nat.lt_trans hcfit (by decide : 2 ^ 58 < 2 ^ 64)
  refine ⟨fun hfl0 => ?_, fun _ => ?_⟩
  · have hc_len : cws.length = 2 + nHyps := hfl0Len hfl0
    have h2h_lt_len : 2 + h.toNat < cws.length := by
      rw [hc_len]; exact Nat.add_lt_add_left hh_lt' 2
    have h2h : (2 + h).toNat = 2 + h.toNat :=
      bv_add2_toNat (Nat.lt_trans h2h_lt_len hcfit64)
    have h2h_lt : (2 + h).toNat < cws.length := by rw [h2h]; exact h2h_lt_len
    let wraw := cws[(2 + h).toNat]'h2h_lt
    refine ⟨wraw, lfk_bn_load_cert h2h_lt hml, ?_⟩
    let wneg := wraw >>> (63 : BitVec 64)
    have hwneg01 : wneg = 0#64 ∨ wneg = 1#64 := bv_shr63_eq wraw
    refine wp_join_group (ts := [i64]) (fun wm m' => m' = ml ∧
        wm.1 = (if wneg ≠ 0#64 then 0#64 - wraw else wraw)) ?_ ?_
    · rintro _ ⟨wmag, ⟨⟩⟩ m_wm ⟨hm_wm, hwmag⟩
      subst m_wm; dsimp only [Blocks.get_here] at hwmag ⊢; wp_unfold
      have hw1_addr : w1Addr + 0 * 8 = w1Ptr + BitVec.ofNat 64 (8 * 0) := by
        rw [ha_w1]; exact addr_mul8 w1Ptr 0 0 rfl
      obtain ⟨hst_ok, hst_mem, hst_sl⟩ := lfk_bn_store_w1 wmag hw1l hml
      have hst_ok' : storeOk ml i64 (w1Addr + 0 * 8) := by rw [hw1_addr]; exact hst_ok
      refine ⟨hst_ok', ?_⟩
      let m_w1 := storeMem ml i64 (w1Ptr + BitVec.ofNat 64 (8 * 0)) wmag
      let w1Ws1 := w1Ws'.set 0 wmag
      have hw1l1 : w1Ws1.length = 1 := by simp only [w1Ws1, List.length_set, hw1l]
      refine wp_join_group (ts := [i64]) (fun wl m' => m' = m_w1 ∧ wl.1.toNat ≤ 1) ?_ ?_
      · rintro _ ⟨wl, ⟨⟩⟩ m_wl ⟨hm_wl, hwl1⟩
        subst m_wl; dsimp only [Blocks.get_here] at hwl1 ⊢; wp_unfold
        change Jw (cIdx, w1Addr, wneg, wl, ()) m_w1
        rw [ha_w1]
        exact hJw (cIdx, w1Ptr, wneg, wl, ()) m_w1
          ⟨w1Ws1, w1Ws1, array64 certPtr cws ⋆ array64 tailPtr tail0 ⋆ R,
            hw1l1, hcl', hwneg01, hw1l1.symm ▸ hwl1,
            Nat.le_trans (Nat.add_le_add_right hwl1 1) hcapGe,
            hst_mem, hst_sl, fun _ _ _ _ _ _ _ _ hm' => lfk_bn_re_w1 hm'⟩
      · intro Jwl hJwl; wp_unfold
        have hm_eq : storeMem ml i64 (w1Addr + 0 * 8) wmag = m_w1 := by rw [hw1_addr]
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · change Jwl (0#64, ()) (storeMem ml i64 (w1Addr + 0 * 8) wmag)
          rw [hm_eq]; exact hJwl (0#64, ()) m_w1 ⟨rfl, Nat.zero_le 1⟩
        · change Jwl (1#64, ()) (storeMem ml i64 (w1Addr + 0 * 8) wmag)
          rw [hm_eq]; exact hJwl (1#64, ()) m_w1 ⟨rfl, Nat.le_refl 1⟩
    · intro Jwm hJwm; wp_unfold
      exact ⟨fun hne => hJwm (0 - wraw, ()) ml ⟨rfl, by
          change 0#64 - wraw = _
          simp only [eq_true (show wneg ≠ 0#64 from hne), ↓reduceIte]⟩,
        fun heq => hJwm (wraw, ()) ml ⟨rfl, by
          dsimp only
          simp only [eq_false (show ¬ wneg ≠ 0#64 from fun h => h heq), ↓reduceIte]⟩⟩
  · refine ⟨fun _ => hFml, fun hc_ok => ?_⟩
    have hc_lt : cIdx.toNat < cws.length := by rw [← hcl]; exact ule_false_lt hc_ok
    let dw := cws[cIdx.toNat]'hc_lt
    refine ⟨dw, lfk_bn_load_cert hc_lt hml, fun _ => hFml, fun hcap_ok => ?_⟩
    let wneg := dw &&& 1#64
    let wlimbs := dw >>> (1 : BitVec 64)
    obtain ⟨hwneg01, hwl_lt63⟩ := lfk_bn_dw_bits dw
    have hwl_cap : wlimbs.toNat + 1 ≤ accCapBv.toNat := by
      have h1 : (wlimbs + 1).toNat ≤ accCapBv.toNat := ult_false_le hcap_ok
      rwa [bv_add1_toNat
        (Nat.lt_trans (Nat.add_lt_add_right hwl_lt63 1) (by decide : 2 ^ 63 + 1 < 2 ^ 64))] at h1
    refine ⟨fun _ => hFml, fun hrem_ok => ?_⟩
    have hc1 : (cIdx + 1).toNat = cIdx.toNat + 1 :=
      bv_add1_toNat (Nat.lt_of_le_of_lt hc_lt hcfit64)
    have hwl_fit : cIdx.toNat + 1 + wlimbs.toNat ≤ cws.length := by
      have hc1_le : cIdx.toNat + 1 ≤ cws.length := hc_lt
      have h1 : wlimbs.toNat ≤ (clenW - (cIdx + 1)).toNat := ult_false_le hrem_ok
      rw [bv_sub_toNat_le (by rw [hcl, hc1]; exact hc1_le), hcl, hc1] at h1
      have hadd := Nat.add_le_add_left h1 (cIdx.toNat + 1)
      rwa [Nat.add_sub_cancel' hc1_le] at hadd
    have hptr_w : certPtr + (cIdx + 1) * 8 =
        certPtr + BitVec.ofNat 64 (8 * (cIdx.toNat + 1)) :=
      addr_mul8 certPtr (cIdx + 1) (cIdx.toNat + 1) hc1
    let wSlice := (cws.drop (cIdx.toNat + 1)).take wlimbs.toNat
    have hwsl_len : wSlice.length = wlimbs.toNat :=
      take_drop_length cws (cIdx.toNat + 1) wlimbs.toNat hwl_fit
    have hc_next : (cIdx + 1 + wlimbs).toNat = cIdx.toNat + 1 + wlimbs.toNat := by
      rw [bv_add_toNat_lt (by rw [hc1]; exact Nat.lt_of_le_of_lt hwl_fit hcfit64), hc1]
    exact hJw (cIdx + 1 + wlimbs, certPtr + (cIdx + 1) * 8, wneg, wlimbs, ()) ml
      ⟨w1Ws', wSlice,
        array64 certPtr (cws.take (cIdx.toNat + 1)) ⋆
        array64 (certPtr + BitVec.ofNat 64 (8 * (cIdx.toNat + 1 + wlimbs.toNat)))
          (cws.drop (cIdx.toNat + 1 + wlimbs.toNat)) ⋆
        array64 w1Ptr w1Ws' ⋆ array64 tailPtr tail0 ⋆ R,
        hw1l, by rw [hc_next]; exact hwl_fit, hwneg01, hwsl_len ▸ Nat.le_refl _, hwl_cap,
        hml,
        by rw [hptr_w]; exact lfk_bn_cert_slice hwl_fit hcfit hml,
        fun pos1 neg1 pl1 nl1 cf1 pr1 sm1 m' hm' => by
          rw [hptr_w] at hm'
          exact lfk_bn_cert_unslice hwl_fit hcfit hm'⟩

private theorem lfk_accum_bn_hyp_call_step {Γ : Env}
    (hHyp : Γ.Has "lfk_accum_hyp_bn" lfkAccumHypBnSpec)
    {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr nVarsBv accCapBv h pIdx cIdx' hasStrict hasStrict' : BitVec 64}
    {kindBv ntBv wptr wneg wlimbs : BitVec 64}
    {pws cws tail0 posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' : List (BitVec 64)}
    {w1Ws1 wSlice : List (BitVec 64)} {hs : List LinHyp} {ws : List Int}
    {R RF : Mem 64 → Prop} {nHyps : Nat} {m_w : Mem 64}
    {J : Cont [i64, i64, i64, i64]}
    (hpfit : pws.length < 2 ^ 58)
    (hnvPos : 0 < nVarsBv.toNat) (hnvLe : nVarsBv.toNat ≤ 0x100000)
    (hcapGe : 2 ≤ accCapBv.toNat) (hcapLe : accCapBv.toNat ≤ 1026)
    (hh_lt' : h.toNat < nHyps) (hnhLe : nHyps ≤ 0x100000)
    (hp_lt : pIdx.toNat < pws.length)
    (hkind_nat : kindBv.toNat = (pws.getD pIdx.toNat 0#64).toNat % 256)
    (hkind_le2 : kindBv.toNat ≤ 2)
    (hnt_nat : ntBv.toNat = (pws.getD pIdx.toNat 0#64).toNat / 256 % 2 ^ 24)
    (hp1_nat : (pIdx + 1).toNat = pIdx.toNat + 1)
    (h2nt_nat : (2 * ntBv).toNat = 2 * ntBv.toNat)
    (hnt_fit : pIdx.toNat + 1 + 2 * ntBv.toNat ≤ pws.length)
    (hls' : LfkBnLens nVarsBv.toNat accCapBv.toNat
      posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs')
    (hdec : decodeHyps pws h.toNat 2 = some (hs, pIdx.toNat))
    (hhsl : hs.length = h.toNat) (hwsl : ws.length = h.toNat)
    (hvars : ∀ hyp ∈ hs, ∀ t ∈ hyp.terms, t.var < nVarsBv.toNat)
    (hnn : ∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0)
    (hst1 : hasStrict = 1#64 → ∃ i, ∃ (hi : i < hs.length),
      (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0)
    (hacc : ∀ v < nVarsBv.toNat,
      (plenWs'.getD v 0#64).toNat ≤ accCapBv.toNat ∧
      (nlenWs'.getD v 0#64).toNat ≤ accCapBv.toNat ∧
      accValBn posWs' negWs' plenWs' nlenWs' v accCapBv.toNat = weightedCoeff hs ws v)
    (hw1l1 : w1Ws1.length = 1) (hcl1 : cIdx'.toNat ≤ cws.length)
    (hwneg01 : wneg = 0#64 ∨ wneg = 1#64)
    (hwl_le : wlimbs.toNat ≤ wSlice.length) (hwl_cap : wlimbs.toNat + 1 ≤ accCapBv.toNat)
    (hm_w_sl :
      let nvCap := nVarsBv.toNat * accCapBv.toNat
      (array64 wptr wSlice ⋆
       array64 workPtr posWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) negWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) plenWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVarsBv.toNat))) nlenWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat))) coeffWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2))) prodWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2 +
         accCapBv.toNat))) sumWs' ⋆
       array64 probPtr pws ⋆ RF) m_w)
    (hre_w :
      let nvCap := nVarsBv.toNat * accCapBv.toNat
      ∀ pos1 neg1 pl1 nl1 cf1 pr1 sm1 m',
        (array64 wptr wSlice ⋆
         array64 workPtr pos1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) neg1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) pl1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVarsBv.toNat))) nl1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat))) cf1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2))) pr1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2 +
           accCapBv.toNat))) sm1 ⋆
         array64 probPtr pws ⋆ RF) m' →
        LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat accCapBv.toNat
          pos1 neg1 pl1 nl1 cf1 w1Ws1 pr1 sm1 m')
    (hnn_cur : kindBv ≠ 2#64 → wneg = 0#64)
    (hst'01 : hasStrict' = 0#64 ∨ hasStrict' = 1#64)
    (hst'1 : hasStrict' = 1#64 → hasStrict = 1#64 ∨
      (kindBv = 1#64 ∧ 0 < limbsVal (wSlice.take wlimbs.toNat)))
    (hFail : ∀ (m' : Mem 64) (p' n' pl' nl' cf' w1' pr' sm' : List (BitVec 64)),
      LfkBnLens nVarsBv.toNat accCapBv.toNat p' n' pl' nl' cf' w1' pr' sm' →
      LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat accCapBv.toNat
        p' n' pl' nl' cf' w1' pr' sm' m' → Q (0#64, ()) m')
    (ih : ∀ x m', nHyps - x.1.toNat < nHyps - h.toNat →
      LfkBnLoopInv probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat nHyps accCapBv.toNat
        x m' → J x m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lfk_accum_hyp_bn"
        (Arg.var (probPtr + (pIdx + 1) * 8), Arg.var ntBv, Arg.var wptr,
          Arg.var (wneg ||| wlimbs <<< (1 : BitVec 64)), Arg.var workPtr,
          Arg.var (nVarsBv ||| accCapBv <<< (32 : BitVec 64)), ()) fun p =>
        Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var p.fst) (Arg.imm 0#64)) fun pc =>
        Expr.jnz (Arg.var pc.fst) (Expr.ret (Arg.imm 0#64, ()))
          (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.var ntBv)) fun p1 =>
           Expr.let_ (op2 (.add i64) (Arg.var (pIdx + 1)) (Arg.var p1.fst)) fun p2 =>
           Expr.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 1#64)) fun p3 =>
           Expr.jump J (Arg.var p3.fst, Arg.var p2.fst, Arg.var cIdx',
             Arg.var hasStrict', ()))) m_w := by
  let metaBv := nVarsBv ||| (accCapBv <<< (32 : BitVec 64))
  have hnv32 : nVarsBv.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hnvLe (by decide : 0x100000 < 2 ^ 32)
  have hcap32 : accCapBv.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hcapLe (by decide : 1026 < 2 ^ 32)
  have hmeta_lo : metaBv.toNat % 2 ^ 32 = nVarsBv.toNat := meta_pack_lo nVarsBv accCapBv hnv32
  have hmeta_hi : metaBv.toNat / 2 ^ 32 = accCapBv.toNat :=
    meta_pack_hi nVarsBv accCapBv hnv32 hcap32
  have hptr_t : probPtr + (pIdx + 1) * 8 =
      probPtr + BitVec.ofNat 64 (8 * (pIdx.toNat + 1)) :=
    addr_mul8 probPtr (pIdx + 1) (pIdx.toNat + 1) hp1_nat
  let termsSlice := (pws.drop (pIdx.toNat + 1)).take (2 * ntBv.toNat)
  have hts_len : termsSlice.length = 2 * ntBv.toNat :=
    take_drop_length pws (pIdx.toNat + 1) (2 * ntBv.toNat) hnt_fit
  have hts_lt58 : termsSlice.length < 2 ^ 58 := by
    rw [hts_len]; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hnt_fit) hpfit
  have hts_dec : decodeTerms termsSlice 0 ntBv.toNat =
      decodeTerms pws (pIdx.toNat + 1) ntBv.toNat := by
    dsimp only [termsSlice]
    rw [decodeTerms_take (pws.drop (pIdx.toNat + 1)) (2 * ntBv.toNat) 0 ntBv.toNat
      (Nat.zero_add _ ▸ Nat.le_refl _), decodeTerms_drop]
  let wdescBv := wneg ||| (wlimbs <<< (1 : BitVec 64))
  have hwdesc_neg : wdescBv &&& 1#64 = wneg := wdesc_pack_neg wneg wlimbs hwneg01
  have hwl_lt63 : wlimbs.toNat < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_trans hwl_cap hcapLe))
      (by decide : 1026 < 2 ^ 63)
  have hwdesc_limbs : wdescBv.toNat / 2 = wlimbs.toNat :=
    wdesc_pack_limbs wneg wlimbs hwneg01 hwl_lt63
  let wInt := signedMag (limbsVal (wSlice.take wlimbs.toNat)) wneg
  have hm_call := lfk_bn_prob_slice hnt_fit hpfit hm_w_sl
  rw [← hptr_t] at hm_call
  refine ⟨fun r m1 => ∃ pos1 neg1 pl1 nl1 cf1 pr1 sm1 : List (BitVec 64),
      LfkBnLens nVarsBv.toNat accCapBv.toNat pos1 neg1 pl1 nl1 cf1 w1Ws1 pr1 sm1 ∧
      LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat accCapBv.toNat
        pos1 neg1 pl1 nl1 cf1 w1Ws1 pr1 sm1 m1 ∧
      (r.1 ≠ 0#64 →
        (∀ t ∈ decodeTerms pws (pIdx.toNat + 1) ntBv.toNat, t.var < nVarsBv.toNat) ∧
        (∀ v < nVarsBv.toNat,
          (pl1.getD v 0#64).toNat ≤ accCapBv.toNat ∧
          (nl1.getD v 0#64).toNat ≤ accCapBv.toNat ∧
          accValBn pos1 neg1 pl1 nl1 v accCapBv.toNat =
            accValBn posWs' negWs' plenWs' nlenWs' v accCapBv.toNat +
              wInt * termsCoeff (decodeTerms pws (pIdx.toNat + 1) ntBv.toNat) v)),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · change Γ "lfk_accum_hyp_bn" [i64, i64, i64, i64, i64, i64] [i64]
      (probPtr + (pIdx + 1) * 8, ntBv, wptr, wdescBv, workPtr, metaBv, ()) m_w _ X
    exact hHyp _ m_w _ X ⟨termsSlice, wSlice, posWs', negWs', plenWs', nlenWs',
      coeffWs', prodWs', sumWs', _,
      by simp only [hmeta_lo, hmeta_hi]; exact hm_call,
      hts_len, hts_lt58,
      by rw [hwdesc_limbs]; exact hwl_le,
      by rw [hwdesc_limbs, hmeta_hi]; exact hwl_cap,
      by rw [hmeta_lo, hmeta_hi]; exact hls'.1,
      by rw [hmeta_lo, hmeta_hi]; exact hls'.2.1,
      by rw [hmeta_lo]; exact hls'.2.2.1,
      by rw [hmeta_lo]; exact hls'.2.2.2.1,
      hls'.2.2.2.2.1,
      by rw [hmeta_hi]; exact hls'.2.2.2.2.2.2.1,
      by rw [hmeta_hi]; exact hls'.2.2.2.2.2.2.2,
      by rw [hmeta_lo]; exact hnvPos, by rw [hmeta_lo]; exact hnvLe,
      by rw [hmeta_hi]; exact hcapGe, by rw [hmeta_hi]; exact hcapLe,
      by rw [hmeta_lo, hmeta_hi]
         exact fun v hv => ⟨(hacc v hv).1, (hacc v hv).2.1⟩,
      fun st pos1 neg1 pl1 nl1 cf1 pr1 sm1 m1 hp1 hn1 hpl1 hnl1 hcf1 hpr1 hsm1
          hm1_sl hst => by
        simp only [hmeta_lo, hmeta_hi] at hp1 hn1 hpl1 hnl1 hpr1 hsm1 hm1_sl
        rw [hptr_t] at hm1_sl
        have hm1 := hre_w pos1 neg1 pl1 nl1 cf1 pr1 sm1 m1
          (lfk_bn_prob_unslice hnt_fit hpfit hm1_sl)
        refine ⟨pos1, neg1, pl1, nl1, cf1, pr1, sm1,
          ⟨hp1, hn1, hpl1, hnl1, hcf1, hw1l1, hpr1, hsm1⟩, hm1, fun hnz => ?_⟩
        obtain ⟨hv1, ha1⟩ := hst hnz
        rw [hmeta_lo, hts_dec] at hv1
        rw [hmeta_lo, hmeta_hi, hwdesc_limbs, hwdesc_neg, hts_dec] at ha1
        exact ⟨hv1, ha1⟩⟩
  · rintro ⟨st, ⟨⟩⟩ m1 ⟨pos1, neg1, pl1, nl1, cf1, pr1, sm1, hls1, hm1, hst⟩
    wp_unfold
    refine ⟨fun _ => hFail m1 _ _ _ _ _ _ _ _ hls1 hm1, fun hst_nz => ?_⟩
    obtain ⟨hv_cur, ha_cur⟩ := hst hst_nz
    obtain ⟨k, hk_dec, _, hklt, hkeq⟩ :=
      decodeKind_of_le2 ((pws.getD pIdx.toNat 0#64).toNat % 256) (hkind_nat ▸ hkind_le2)
    have hdec' :=
      decodeHyps_append_one pws h.toNat 2 hs pIdx.toNat hdec hp_lt hk_dec
      (by rw [← hnt_nat]; exact hnt_fit)
    dsimp only at hdec'; rw [← hnt_nat] at hdec'
    have hh1 : (h + 1).toNat = h.toNat + 1 := bv_add1_toNat
      (Nat.lt_of_le_of_lt hh_lt' (Nat.lt_of_le_of_lt hnhLe (by decide : 0x100000 < 2 ^ 64)))
    have hp_next : (pIdx + 1 + 2 * ntBv).toNat =
        pIdx.toNat + 1 + 2 * ntBv.toNat := by
      rw [bv_add_toNat_lt (by
        rw [hp1_nat, h2nt_nat]
        exact Nat.lt_of_le_of_lt hnt_fit (Nat.lt_trans hpfit (by decide : 2 ^ 58 < 2 ^ 64))),
        hp1_nat, h2nt_nat]
    obtain ⟨hvars', hnn', hst1', hacc'⟩ :=
      lfk_bn_inv_step (hhsl.trans hwsl.symm) hkind_nat hklt hkeq hvars hnn hst1 hacc
        hnn_cur hst'1 hv_cur ha_cur
    exact ih (h + 1, pIdx + 1 + 2 * ntBv, cIdx', hasStrict', ()) m1
      (by dsimp only; rw [hh1]; exact Nat.sub_lt_sub_left hh_lt' (Nat.lt_succ_self _))
      ⟨pos1, neg1, pl1, nl1, cf1, w1Ws1, pr1, sm1,
        hs ++ [⟨k, decodeTerms pws (pIdx.toNat + 1) ntBv.toNat⟩], ws ++ [wInt],
        by rw [hh1]; exact hh_lt', by rw [hp_next]; exact hnt_fit, hcl1, hls1, hm1,
        by rw [hh1, hp_next]; exact hdec',
        by rw [hh1, List.length_append, List.length_singleton, hhsl],
        by rw [hh1, List.length_append, List.length_singleton, hwsl],
        hvars', hnn', hst'01, hst1', hacc'⟩

private theorem lfk_accum_bn_init_inv {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 pos0 neg0 coeff0 w10 prod0 sum0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m0 : Mem 64} {nVars nHyps accCap : Nat}
    (hp2 : 2 ≤ pws.length) (hc2 : 2 ≤ cws.length)
    (hp0 : pos0.length = nVars * accCap) (hn0 : neg0.length = nVars * accCap)
    (hcf0 : coeff0.length = 1) (hw10 : w10.length = 1)
    (hpr0 : prod0.length = accCap) (hsm0 : sum0.length = accCap)
    (hm0 : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      pos0 neg0 (List.replicate nVars 0#64) (List.replicate nVars 0#64)
      coeff0 w10 prod0 sum0 m0) :
    LfkBnLoopInv probPtr certPtr workPtr pws cws tail0 R nVars nHyps accCap
      (0#64, 2#64, 2#64, 0#64, ()) m0 :=
  ⟨pos0, neg0, List.replicate nVars 0#64, List.replicate nVars 0#64,
    coeff0, w10, prod0, sum0, [], [],
    Nat.zero_le _, hp2, hc2,
    ⟨hp0, hn0, List.length_replicate, List.length_replicate, hcf0, hw10, hpr0, hsm0⟩,
    hm0, rfl, rfl, rfl,
    fun _ hmem => False.elim (List.not_mem_nil hmem),
    fun _ hlt0 _ => absurd hlt0 (Nat.not_lt_zero _),
    Or.inl rfl, fun h1 => absurd h1 (by decide),
    fun v hv => by
      have hz : (List.replicate nVars 0#64).getD v 0#64 = 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        simp only [hv, ↓reduceIte, Option.getD_some]
      refine ⟨by rw [hz]; exact Nat.zero_le _, by rw [hz]; exact Nat.zero_le _, ?_⟩
      unfold accValBn bnSlotVal; rw [hz]; rfl⟩

private theorem lfk_bn_unsat_fin {pws posWs negWs plenWs nlenWs : List (BitVec 64)}
    {hs : List LinHyp} {ws : List Int} {nVars pIdx accCap : Nat}
    {h hasStrict : BitVec 64}
    (hp2 : 2 ≤ pws.length) (hdec : decodeHyps pws h.toNat 2 = some (hs, pIdx))
    (hnh : h.toNat = (pws.getD 1 0#64).toNat % 2 ^ 32)
    (hhsl : hs.length = h.toNat) (hwsl : ws.length = h.toNat)
    (hvars : ∀ hyp ∈ hs, ∀ t ∈ hyp.terms, t.var < nVars)
    (hnn : ∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0)
    (hst_eq1 : hasStrict = 1#64)
    (hst1 : hasStrict = 1#64 → ∃ i, ∃ (hi : i < hs.length),
      (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0)
    (hacc : ∀ v < nVars,
      (plenWs.getD v 0#64).toNat ≤ accCap ∧ (nlenWs.getD v 0#64).toNat ≤ accCap ∧
      accValBn posWs negWs plenWs nlenWs v accCap = weightedCoeff hs ws v)
    (hz : ∀ v < nVars, accValBn posWs negWs plenWs nlenWs v accCap = 0) :
    LfkUnsatWitness pws :=
  ⟨nVars, hs, ws, pIdx, hp2, by rw [← hnh]; exact hdec, hhsl.trans hwsl.symm, hvars, hnn,
    hst1 hst_eq1, fun v hv => by rw [← (hacc v hv).2.2]; exact hz v hv⟩

/-! ## 2. `lfk_accum_bn_wp` -/

/-- `lfk_accum_bn` satisfies `lfkAccumBnSpec`. -/
public theorem lfk_accum_bn_wp (Γ : Env)
    (hZero : Γ.Has "bn_zero" bnZeroSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hHyp : Γ.Has "lfk_accum_hyp_bn" lfkAccumHypBnSpec)
    (hEq : Γ.Has "lfk_check_eq_bn" lfkCheckEqBnSpec) :
    ∀ xs m Q X, lfkAccumBnSpec xs m Q X → Func.wp Γ lfk_accum_bn_body xs m Q X := by
  rintro ⟨probPtr, plenW, certPtr, clenW, workPtr, wlenW, ⟨⟩⟩ mem Q X
    ⟨pws, cws, wws, R, hm, hpl, hcl, hwl, hp2, hc2, hpfit, hcfit, hwfit, hnvPos, hnvLe, hnhLe,
     hfl0Len, hQ⟩
  unfold Func.wp lfk_accum_bn_body
  wp_unfold
  obtain ⟨hld_p0, hld_p1, hld_c0, hld_c1⟩ := lfk_bn_hdr_loads hp2 hc2 hm
  have hp0_lt : 0 < pws.length := Nat.lt_of_lt_of_le Nat.zero_lt_two hp2
  have hp1_lt : 1 < pws.length := Nat.lt_of_lt_of_le Nat.one_lt_two hp2
  have hc0_lt : 0 < cws.length := Nat.lt_of_lt_of_le Nat.zero_lt_two hc2
  have hc1_lt : 1 < cws.length := Nat.lt_of_lt_of_le Nat.one_lt_two hc2
  let nVarsBv := (pws[0]'hp0_lt) >>> (32 : BitVec 64)
  let nHypsBv := (pws[1]'hp1_lt) &&& (4294967295 : BitVec 64)
  let maxLimbsBv := (cws[0]'hc0_lt) >>> (32 : BitVec 64)
  let flagsBv := cws[1]'hc1_lt
  have hnv_nat : nVarsBv.toNat = (pws.getD 0 0#64).toNat / 2 ^ 32 := by
    change ((pws[0]'hp0_lt) >>> (32 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, lfk_getElem_getD0]
  have hnh_nat : nHypsBv.toNat = (pws.getD 1 0#64).toNat % 2 ^ 32 := by
    simp only [nHypsBv, lfk_getElem_getD0, BitVec.toNat_and,
      show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have hpfit64 : pws.length < 2 ^ 64 := Nat.lt_trans hpfit (by decide : 2 ^ 58 < 2 ^ 64)
  refine ⟨_, hld_p0, _, hld_p1, _, hld_c0, _, hld_c1, ?_⟩
  refine wp_join_group (ts := [i64]) (fun ac m' => m' = mem ∧
      (flagsBv = 0#64 → ac.1 = 4#64) ∧ (flagsBv ≠ 0#64 → ac.1 = maxLimbsBv + 2#64)) ?_ ?_
  · rintro _ ⟨accCapBv, ⟨⟩⟩ m_ac ⟨hm_ac, hac0, hac1⟩
    subst m_ac; dsimp only [Blocks.get_here] at hac0 hac1 ⊢
    refine wp_join_group (ts := []) (fun _ m' => m' = mem ∧
        2 ≤ accCapBv.toNat ∧ accCapBv.toNat ≤ 1026) ?_ ?_
    · rintro _ ⟨⟩ m_ok ⟨hm_ok, hcapGe, hcapLe⟩
      subst m_ok; dsimp only [Blocks.get_here]; wp_unfold
      refine ⟨fun _ => hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide)), fun hneed_ok => ?_⟩
      let nvCap := nVarsBv.toNat * accCapBv.toNat
      have hnv_pos' : 0 < nVarsBv.toNat := by rw [hnv_nat]; exact hnvPos
      have hnv_le_nv : nVarsBv.toNat ≤ 0x100000 := by rw [hnv_nat]; exact hnvLe
      have hnh_le' : nHypsBv.toNat ≤ 0x100000 := by rw [hnh_nat]; exact hnhLe
      obtain ⟨hnvCap_bv, h2nvCap_bv, h2nv_eq, hneed_le⟩ :=
        lfk_bn_need_le (nVarsBv := nVarsBv) (accCapBv := accCapBv) hwl hnv_le_nv hcapLe hneed_ok
      have hnv_fit : 2 * nVarsBv.toNat < 2 ^ 58 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnv_le_nv)
          (by decide : 2 * 0x100000 < 2 ^ 58)
      have hl7 : 2 * nvCap + 2 * nVarsBv.toNat + 2 + accCapBv.toNat + accCapBv.toNat ≤
          wws.length := by
        rw [Nat.add_assoc (2 * nvCap + 2 * nVarsBv.toNat + 2) accCapBv.toNat accCapBv.toNat,
          ← Nat.two_mul accCapBv.toNat]
        exact hneed_le
      have hl6 : 2 * nvCap + 2 * nVarsBv.toNat + 2 + accCapBv.toNat ≤ wws.length :=
        Nat.le_trans (Nat.le_add_right _ _) hl7
      have hl5 : 2 * nvCap + 2 * nVarsBv.toNat + 1 + 1 ≤ wws.length :=
        Nat.le_trans (Nat.le_add_right _ _) hl6
      have hl4 : 2 * nvCap + 2 * nVarsBv.toNat + 1 ≤ wws.length :=
        Nat.le_trans (Nat.le_add_right _ _) hl5
      have hl3 : 2 * nvCap + nVarsBv.toNat + nVarsBv.toNat ≤ wws.length := by
        rw [Nat.add_assoc (2 * nvCap) nVarsBv.toNat nVarsBv.toNat, ← Nat.two_mul nVarsBv.toNat]
        exact Nat.le_trans (Nat.le_add_right _ 1) hl4
      have hl2 : 2 * nvCap + nVarsBv.toNat ≤ wws.length := Nat.le_trans (Nat.le_add_right _ _) hl3
      have hl1 : nvCap + nvCap ≤ wws.length := by
        rw [← Nat.two_mul nvCap]; exact Nat.le_trans (Nat.le_add_right _ nVarsBv.toNat) hl2
      have hl0 : nvCap ≤ wws.length := Nat.le_trans (Nat.le_add_right _ nvCap) hl1
      let pos0 := wws.take nvCap; let neg0 := (wws.drop nvCap).take nvCap
      let plen0 := (wws.drop (2 * nvCap)).take nVarsBv.toNat
      let nlen0 := (wws.drop (2 * nvCap + nVarsBv.toNat)).take nVarsBv.toNat
      let coeff0 := (wws.drop (2 * nvCap + 2 * nVarsBv.toNat)).take 1
      let w10 := (wws.drop (2 * nvCap + 2 * nVarsBv.toNat + 1)).take 1
      let prod0 := (wws.drop (2 * nvCap + 2 * nVarsBv.toNat + 2)).take accCapBv.toNat
      let sum0 := (wws.drop (2 * nvCap + 2 * nVarsBv.toNat + 2 + accCapBv.toNat)).take
        accCapBv.toNat
      let tail0 := wws.drop (2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat)
      have hlen0 : LfkBnLens nVarsBv.toNat accCapBv.toNat
          pos0 neg0 plen0 nlen0 coeff0 w10 prod0 sum0 :=
        ⟨List.length_take_of_le hl0,
         take_drop_length wws nvCap nvCap hl1,
         take_drop_length wws (2 * nvCap) nVarsBv.toNat hl2,
         take_drop_length wws (2 * nvCap + nVarsBv.toNat) nVarsBv.toNat hl3,
         take_drop_length wws (2 * nvCap + 2 * nVarsBv.toNat) 1 hl4,
         take_drop_length wws (2 * nvCap + 2 * nVarsBv.toNat + 1) 1 hl5,
         take_drop_length wws (2 * nvCap + 2 * nVarsBv.toNat + 2) accCapBv.toNat hl6,
         take_drop_length wws (2 * nvCap + 2 * nVarsBv.toNat + 2 + accCapBv.toNat)
           accCapBv.toNat hl7⟩
      have htail0l : tail0.length =
          wws.length - (2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat) := List.length_drop
      let negPtr := workPtr + BitVec.ofNat 64 (8 * nvCap)
      let plenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))
      let nlenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVarsBv.toNat))
      let coeffPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat))
      let w1Ptr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 1))
      let prodPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2))
      let sumPtr :=
        workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2 + accCapBv.toNat))
      let tailPtr :=
        workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat))
      have h2nvCap_lt58 : 2 * nvCap < 2 ^ 58 :=
        Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_add_right _ (2 * nVarsBv.toNat))
            (Nat.le_trans (Nat.le_add_right _ 1) hl4))
          hwfit
      have hsum_nv_lt58 : 2 * nvCap + 2 * nVarsBv.toNat < 2 ^ 58 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 1) hl4) hwfit
      have ha_plen : workPtr + (2 : BitVec 64) * (nVarsBv * accCapBv) * 8 = plenPtr :=
        addr_mul8 workPtr _ (2 * nvCap) h2nvCap_bv
      have ha_w1 : workPtr + (2 : BitVec 64) * (nVarsBv * accCapBv) * 8 +
          (2 : BitVec 64) * nVarsBv * 8 + (1 : BitVec 64) * 8 = w1Ptr := by
        rw [ha_plen,
          addr_mul8_add workPtr (2 * nvCap) ((2 : BitVec 64) * nVarsBv) (2 * nVarsBv.toNat)
            h2nvCap_lt58 h2nv_eq hnv_fit,
          addr_mul8_add workPtr (2 * nvCap + 2 * nVarsBv.toNat) 1 1
            hsum_nv_lt58 rfl (by decide : 1 < 2 ^ 58)]
      let zArr := List.replicate nVarsBv.toNat 0#64
      have hpn0_len : (plen0 ++ nlen0).length = 2 * nVarsBv.toNat := by
        rw [List.length_append, hlen0.2.2.1, hlen0.2.2.2.1, Nat.two_mul]
      refine ⟨fun _ m0 => LfkBnMem probPtr certPtr workPtr pws cws tail0 R
          nVarsBv.toNat accCapBv.toNat pos0 neg0 zArr zArr coeff0 w10 prod0 sum0 m0,
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · change Γ "bn_zero" [i64, i64] [] (workPtr + (2 : BitVec 64) * (nVarsBv * accCapBv) * 8,
          (2 : BitVec 64) * nVarsBv, ()) mem _ X
        rw [ha_plen]
        exact hZero _ mem _ X ⟨plen0 ++ nlen0, _, h2nv_eq.symm ▸ Nat.le_of_eq hpn0_len.symm,
          lfk_bn_zero_mem hneed_le hwfit hnv_fit hm, fun m0 hm0 => by
            rw [h2nv_eq, List.drop_eq_nil_of_le (Nat.le_of_eq hpn0_len), List.append_nil] at hm0
            exact lfk_bn_zero_post hnv_fit hm0⟩
      · rintro ⟨⟩ m0 hm0
        wp_unfold
        refine wp_loop_inv (ts := [i64, i64, i64, i64])
          (LfkBnLoopInv probPtr certPtr workPtr pws cws tail0 R
            nVarsBv.toNat nHypsBv.toNat accCapBv.toNat)
          (fun (h, _, _, _, ()) _ => nHypsBv.toNat - h.toNat) (fun J hJ => ?_)
          (fun J (h, pIdx, cIdx, hasStrict, ()) ml hi ih => ?_)
        · wp_unfold
          exact hJ (0#64, 2#64, 2#64, 0#64, ()) m0
            (lfk_accum_bn_init_inv hp2 hc2 hlen0.1 hlen0.2.1
              hlen0.2.2.2.2.1 hlen0.2.2.2.2.2.1 hlen0.2.2.2.2.2.2.1 hlen0.2.2.2.2.2.2.2 hm0)
        · rcases hi with ⟨posWs', negWs', plenWs', nlenWs', coeffWs', w1Ws', prodWs', sumWs',
            hs, ws, hhl, hpl', hcl', hls', hml, hdec, hhsl, hwsl, hvars, hnn, hst01, hst1, hacc⟩
          have hFail : ∀ (m' : Mem 64) (p' n' pl' nl' cf' w1' pr' sm' : List (BitVec 64)),
              LfkBnLens nVarsBv.toNat accCapBv.toNat p' n' pl' nl' cf' w1' pr' sm' →
              LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat accCapBv.toNat
                p' n' pl' nl' cf' w1' pr' sm' m' → Q (0#64, ()) m' := by
            intro m' p' n' pl' nl' cf' w1' pr' sm' hl' hm'
            obtain ⟨wws', hwl', hm_re⟩ := lfk_bn_rework hwfit hneed_le hl' htail0l hm'
            exact hQ 0#64 wws' m' hwl' hm_re (fun h => absurd h (by decide))
          have hFml : Q (0#64, ()) ml := hFail ml _ _ _ _ _ _ _ _ hls' hml
          dsimp only [Blocks.get_here]; wp_unfold
          refine ⟨fun hh_lt => ?_, fun hh_ge => ?_⟩
          · have hh_lt' : h.toNat < nHypsBv.toNat := ult_true_lt hh_lt
            refine ⟨fun _ => hFml, fun hp_ok => ?_⟩
            have hp_lt : pIdx.toNat < pws.length := by rw [← hpl]; exact ule_false_lt hp_ok
            let hw := pws[pIdx.toNat]'hp_lt
            refine ⟨hw, lfk_bn_load_prob hp_lt hml, fun _ => hFml, fun hkind_ok => ?_⟩
            let kindBv := hw &&& (255 : BitVec 64)
            let ntBv := (hw >>> (8 : BitVec 64)) &&& (16777215 : BitVec 64)
            obtain ⟨hkind_nat, hnt_nat, hkind_le2, hnt_lt24⟩ := lfk_bn_hyp_hdr hp_lt hkind_ok
            refine ⟨fun _ => hFml, fun hnt_ok => ?_⟩
            have hp1_nat : (pIdx + 1).toNat = pIdx.toNat + 1 :=
              bv_add1_toNat (Nat.lt_of_le_of_lt hp_lt hpfit64)
            have h2nt_nat : (2 * ntBv).toNat = 2 * ntBv.toNat :=
              bv_mul2_toNat_lt
                (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnt_lt24 (by decide : 0 < 2))
                  (by decide : 2 * 2 ^ 24 < 2 ^ 64))
            have hnt_fit : pIdx.toNat + 1 + 2 * ntBv.toNat ≤ pws.length := by
              have hp1_le : pIdx.toNat + 1 ≤ pws.length := hp_lt
              have h1 : (2 * ntBv).toNat ≤ (plenW - (pIdx + 1)).toNat := ult_false_le hnt_ok
              rw [bv_sub_toNat_le (by rw [hpl, hp1_nat]; exact hp1_le),
                hpl, hp1_nat, h2nt_nat] at h1
              have hadd := Nat.add_le_add_left h1 (pIdx.toNat + 1)
              rwa [Nat.add_sub_cancel' hp1_le] at hadd
            refine wp_join_group (ts := [i64, i64, i64, i64])
              (LfkBnWeightPost probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat
                accCapBv.toNat posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs')
              ?_ ?_
            · rintro _ ⟨cIdx', wptr, wneg, wlimbs, ⟨⟩⟩ m_w
                ⟨w1Ws1, wSlice, RF, hw1l1, hcl1, hwneg01, hwl_le, hwl_cap, hm_w, hm_w_sl, hre_w⟩
              dsimp only [Blocks.get_here]
              refine wp_join_group (ts := []) (fun _ m' => m' = m_w ∧
                  (kindBv ≠ 2#64 → wneg = 0#64)) ?_ ?_
              · rintro _ ⟨⟩ m_nn ⟨hm_nn, hnn_cur⟩
                subst m_nn; dsimp only [Blocks.get_here]
                refine wp_join_group (ts := [i64]) (fun hs' m' => m' = m_w ∧
                    (hs'.1 = 0#64 ∨ hs'.1 = 1#64) ∧
                    (hs'.1 = 1#64 → hasStrict = 1#64 ∨
                      (kindBv = 1#64 ∧ 0 < limbsVal (wSlice.take wlimbs.toNat)))) ?_ ?_
                · rintro _ ⟨hasStrict', ⟨⟩⟩ m_hs ⟨hm_hs, hst'01, hst'1⟩
                  subst m_hs; dsimp only [Blocks.get_here] at hst'01 hst'1 ⊢; wp_unfold
                  exact lfk_accum_bn_hyp_call_step hHyp hpfit hnv_pos' hnv_le_nv hcapGe hcapLe
                    hh_lt' hnh_le' hp_lt hkind_nat hkind_le2 hnt_nat hp1_nat h2nt_nat hnt_fit
                    hls' hdec hhsl hwsl hvars hnn hst1 hacc hw1l1 hcl1 hwneg01 hwl_le hwl_cap
                    hm_w_sl hre_w hnn_cur hst'01 hst'1 hFail ih
                · intro Jst' hJst'
                  wp_unfold
                  refine ⟨fun hk1 => ⟨fun _ => ?_,
                      fun _ => hJst' (hasStrict, ()) m_w ⟨rfl, hst01, fun h1 => Or.inl h1⟩⟩,
                    fun _ => hJst' (hasStrict, ()) m_w ⟨rfl, hst01, fun h1 => Or.inl h1⟩⟩
                  refine wp_join_group (ts := [i64]) (fun hs' m' => m' = m_w ∧
                      (hs'.1 = 0#64 ∨ hs'.1 = 1#64) ∧
                      (hs'.1 = 1#64 → hasStrict = 1#64 ∨
                        (kindBv = 1#64 ∧ 0 < limbsVal (wSlice.take wlimbs.toNat))))
                    (fun _ hs' m' h => by
                      dsimp only [Blocks.get_here]; wp_unfold; exact hJst' hs' m' h)
                    (fun Jtr hJtr => ?_)
                  rw [wp]
                  refine ⟨fun r m' => m' = m_w ∧
                      r.1 = BitVec.ofNat 64 (trimLenLoop wSlice wlimbs.toNat),
                    X, ?_, ?_, fun _ _ _ _ h => h⟩
                  · exact hTrim _ m_w _ X ⟨wSlice, _, hwl_le, lfk_bn_trim_mem hm_w_sl, ⟨rfl, rfl⟩⟩
                  · rintro ⟨tr, ⟨⟩⟩ m' ⟨hm'_eq, rfl⟩
                    subst m'; wp_unfold
                    refine ⟨fun htr_nz => hJtr (1#64, ()) m_w ⟨rfl, Or.inr rfl, fun _ =>
                        Or.inr ⟨hk1, ?_⟩⟩,
                      fun _ => hJtr (hasStrict, ()) m_w ⟨rfl, hst01, fun h1 => Or.inl h1⟩⟩
                    exact limbsVal_pos_of_trimLenLoop_ne_zero wSlice wlimbs.toNat hwl_le
                      (fun h0 => htr_nz (by rw [h0]; rfl))
              · intro Jbad hJbad
                wp_unfold
                exact ⟨fun _ => ⟨fun _ => hFail m_w _ _ _ _ _ _ _ _
                      ⟨hls'.1, hls'.2.1, hls'.2.2.1, hls'.2.2.2.1, hls'.2.2.2.2.1, hw1l1,
                       hls'.2.2.2.2.2.2⟩ hm_w,
                    fun hw0 => hJbad () m_w ⟨rfl, fun _ => hw0⟩⟩,
                  fun heq2 => hJbad () m_w ⟨rfl, fun hne => absurd heq2 hne⟩⟩
            · intro Jw hJw
              wp_unfold
              exact lfk_accum_bn_read_weight hcl hcfit
                (fun hfl0 => by
                  rw [hnh_nat]; exact hfl0Len (by rw [← lfk_getElem_getD0]; exact hfl0))
                hcapGe hcl' hls'.2.2.2.2.2.1 hml hh_lt' ha_w1 hFml hJw
          · have hh_eq : h.toNat = nHypsBv.toNat :=
              Nat.le_antisymm hhl (ult_false_le hh_ge)
            refine ⟨fun _ => hFml, fun _ => ⟨fun _ => hFml, fun hst_nz => ?_⟩⟩
            have hst_eq1 : hasStrict = 1#64 := by
              rcases hst01 with rfl | rfl
              · exact absurd rfl hst_nz
              · rfl
            refine ⟨fun r m' => m' = ml ∧
                (r.1 = 1#64 → ∀ v < nVarsBv.toNat,
                  accValBn posWs' negWs' plenWs' nlenWs' v accCapBv.toNat = 0),
              X, ?_, ?_, fun _ _ _ _ h => h⟩
            · exact hEq _ ml _ X ⟨posWs', negWs', plenWs', nlenWs', _, lfk_bn_eq_mem hml,
                hls'.1, hls'.2.1, hls'.2.2.1, hls'.2.2.2.1,
                by dsimp only [Arg.val]; exact hnv_le_nv, hcapLe,
                fun v hv => ⟨(hacc v hv).1, (hacc v hv).2.1⟩, fun rc hrc => ⟨rfl, hrc⟩⟩
            · rintro ⟨rc, ⟨⟩⟩ m' ⟨hm_eq, hrc⟩
              subst m'; wp_unfold
              obtain ⟨wws', hwl', hm_re⟩ := lfk_bn_rework hwfit hneed_le hls' htail0l hml
              exact hQ rc wws' ml hwl' hm_re fun h1 =>
                lfk_bn_unsat_fin hp2 hdec (hh_eq.trans hnh_nat) hhsl hwsl hvars hnn hst_eq1 hst1
                  hacc (hrc h1)
    · intro Jguard hJguard
      wp_unfold
      refine ⟨fun hfl_nz => ⟨fun _ => hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide)),
          fun hml_nz => ⟨fun _ => hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide)),
            fun hml_le => hJguard () mem ⟨rfl, lfk_bn_guard_bounds (hac1 hfl_nz) hml_nz hml_le⟩⟩⟩,
        fun hfl0 => hJguard () mem ⟨rfl, by rw [hac0 hfl0]; decide, by rw [hac0 hfl0]; decide⟩⟩
  · intro Jac hJac
    wp_unfold
    exact ⟨fun hfl0 => hJac (4#64, ()) mem ⟨rfl, fun _ => rfl, fun h => absurd hfl0 h⟩,
      fun hfl_nz => hJac (maxLimbsBv + 2#64, ()) mem
        ⟨rfl, fun h => absurd h hfl_nz, fun _ => rfl⟩⟩

/-! ## 3. `lfk_check_words_wp` & `lfk_check_bytes_wp` -/

private theorem lfk_check_words_bn_step {Γ : Env}
    (hBn : Γ.Has "lfk_accum_bn" lfkAccumBnSpec)
    {Q : Post [i64]} {X : XPost} {probPtr plenW certPtr clenW workPtr wlenW : BitVec 64}
    {pws cws wws0 wws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) m)
    (hpl : plenW.toNat = pws.length) (hcl : clenW.toNat = cws.length)
    (hwl : wlenW.toNat = wws.length) (hwl0 : wws.length = wws0.length)
    (hp2 : 2 ≤ pws.length) (hc2 : 2 ≤ cws.length)
    (hpfit : pws.length < 2 ^ 58) (hcfit : cws.length < 2 ^ 58) (hwfit : wws.length < 2 ^ 58)
    (hnvPos : 0 < (pws.getD 0 0#64).toNat / 2 ^ 32)
    (hnvLe : (pws.getD 0 0#64).toNat / 2 ^ 32 ≤ 0x100000)
    (hnhLe : (pws.getD 1 0#64).toNat % 2 ^ 32 ≤ 0x100000)
    (hfl0Len : cws.getD 1 0#64 = 0#64 → cws.length = 2 + (pws.getD 1 0#64).toNat % 2 ^ 32)
    (hQ : ∀ rc wws' m', wws'.length = wws0.length →
      (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' →
      (rc = 1#64 → LfkUnsatWitness pws) → Q (rc, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lfk_accum_bn"
        (Arg.var probPtr, Arg.var plenW, Arg.var certPtr, Arg.var clenW,
         Arg.var workPtr, Arg.var wlenW, ()) fun p => Expr.ret (Arg.var p.fst, ())) m := by
  refine ⟨fun r m' => ∃ wws' : List (BitVec 64), wws'.length = wws0.length ∧
      (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' ∧
      (r.1 = 1#64 → LfkUnsatWitness pws),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · exact hBn _ m _ X ⟨pws, cws, wws, R, hm, hpl, hcl, hwl, hp2, hc2, hpfit, hcfit, hwfit,
      hnvPos, hnvLe, hnhLe, hfl0Len,
      fun rc wws' m' hwl' hm' hrc => ⟨wws', hwl'.trans hwl0, hm', hrc⟩⟩
  · rintro ⟨rc, ⟨⟩⟩ m' ⟨wws', hwl', hm', hrc⟩
    wp_unfold; exact hQ rc wws' m' hwl' hm' hrc

/-- `lfk_check_words` satisfies `lfkCheckWordsSpec`. -/
public theorem lfk_check_words_wp (Γ : Env)
    (hI128 : Γ.Has "lfk_accum_i128" lfkAccumI128Spec)
    (hBn : Γ.Has "lfk_accum_bn" lfkAccumBnSpec) :
    ∀ xs m Q X, lfkCheckWordsSpec xs m Q X → Func.wp Γ lfk_check_words_body xs m Q X := by
  rintro ⟨probPtr, plenW, certPtr, clenW, workPtr, wlenW, ⟨⟩⟩ mem Q X
    ⟨pws, cws, wws, R, hm, hpl, hcl, hwl, hpfit, hcfit, hwfit, hQ⟩
  unfold Func.wp lfk_check_words_body
  wp_unfold
  have hret0 : Q (0#64, ()) mem := hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide))
  refine ⟨fun _ => hret0, fun hp2_ok => ⟨fun _ => hret0, fun hc2_ok => ?_⟩⟩
  have hp2 : 2 ≤ pws.length := by rw [← hpl]; exact ult_false_le hp2_ok
  have hc2 : 2 ≤ cws.length := by rw [← hcl]; exact ult_false_le hc2_ok
  obtain ⟨hld_p0, hld_p1, hld_c0, hld_c1⟩ := lfk_bn_hdr_loads hp2 hc2 hm
  have hp0_lt : 0 < pws.length := Nat.lt_of_lt_of_le Nat.zero_lt_two hp2
  have hp1_lt : 1 < pws.length := Nat.lt_of_lt_of_le Nat.one_lt_two hp2
  have hc0_lt : 0 < cws.length := Nat.lt_of_lt_of_le Nat.zero_lt_two hc2
  have hc1_lt : 1 < cws.length := Nat.lt_of_lt_of_le Nat.one_lt_two hc2
  let nVarsBv := (pws[0]'hp0_lt) >>> (32 : BitVec 64)
  let nHypsBv := (pws[1]'hp1_lt) &&& (4294967295 : BitVec 64)
  have hnv_nat : nVarsBv.toNat = (pws.getD 0 0#64).toNat / 2 ^ 32 := by
    change ((pws[0]'hp0_lt) >>> (32 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, lfk_getElem_getD0]
  have hnh_nat : nHypsBv.toNat = (pws.getD 1 0#64).toNat % 2 ^ 32 := by
    simp only [nHypsBv, lfk_getElem_getD0, BitVec.toNat_and,
      show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  refine ⟨pws[0]'hp0_lt, hld_p0, fun _ => hret0, fun _ => ?_⟩
  refine ⟨pws[1]'hp1_lt, hld_p1, fun _ => hret0, fun hnv_nz =>
    ⟨fun _ => hret0, fun _ => ⟨fun _ => hret0, fun h1 =>
      ⟨fun _ => hret0, fun h2 => ⟨fun _ => hret0, fun _ =>
        ⟨fun _ => hret0, fun _ => ⟨cws[0]'hc0_lt, hld_c0,
          fun _ => hret0, fun _ => ⟨cws[1]'hc1_lt, hld_c1, ?_⟩⟩⟩⟩⟩⟩⟩⟩
  have hnv_pos : 0 < nVarsBv.toNat :=
    Nat.pos_of_ne_zero (fun h0 => hnv_nz (BitVec.eq_of_toNat_eq h0))
  have hnv_le : nVarsBv.toNat ≤ 0x100000 := by
    have : nVarsBv.toNat ≤ (1048576 : BitVec 64).toNat := ult_false_le h1
    rwa [show (1048576 : BitVec 64).toNat = 0x100000 from rfl] at this
  have hnh_le : nHypsBv.toNat ≤ 0x100000 := by
    have : nHypsBv.toNat ≤ (1048576 : BitVec 64).toNat := ult_false_le h2
    rwa [show (1048576 : BitVec 64).toNat = 0x100000 from rfl] at this
  refine ⟨fun hfl0 => ⟨fun _ => hret0, fun hcl_eq => ?_⟩,
    fun hfl_nz => ⟨fun _ => ?_, fun _ => hret0⟩⟩
  · have hnh_lt64 : 2 + nHypsBv.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hnh_le 2) (by decide : 2 + 0x100000 < 2 ^ 64)
    have hcl_nat : cws.length = 2 + (pws.getD 1 0#64).toNat % 2 ^ 32 := by
      rw [← hcl, congrArg BitVec.toNat hcl_eq, bv_add2_toNat hnh_lt64, hnh_nat]
    refine ⟨fun r m3 => ∃ wws3 : List (BitVec 64), wws3.length = wws.length ∧
        (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws3 ⋆ R) m3 ∧
        (r.1 = 1#64 → LfkUnsatWitness pws),
      X, ?_, ?_, fun _ _ _ _ h => h⟩
    · exact hI128 _ mem _ X ⟨pws, cws, wws, R, hm, hpl, hcl, hwl, hp2, hc2, hpfit, hcfit,
        hwfit, hnv_nat ▸ hnv_pos, hnv_nat ▸ hnv_le, hnh_nat ▸ hnh_le, hcl_nat,
        fun rc wws3 m3 hwl3 hm3 hrc => ⟨wws3, hwl3, hm3, hrc⟩⟩
    · rintro ⟨st, ⟨⟩⟩ m3 ⟨wws3, hwl3, hm3, hst⟩
      wp_unfold
      refine ⟨fun _ => ?_, fun _ => hQ st wws3 m3 hwl3 hm3 hst⟩
      exact lfk_check_words_bn_step hBn hm3 hpl hcl (hwl.trans hwl3.symm) hwl3 hp2 hc2
        hpfit hcfit (hwl3 ▸ hwfit) (hnv_nat ▸ hnv_pos) (hnv_nat ▸ hnv_le) (hnh_nat ▸ hnh_le)
        (fun _ => hcl_nat) hQ
  · exact lfk_check_words_bn_step hBn hm hpl hcl hwl rfl hp2 hc2 hpfit hcfit hwfit
      (hnv_nat ▸ hnv_pos) (hnv_nat ▸ hnv_le) (hnh_nat ▸ hnh_le)
      (fun hc0 => absurd (by rw [lfk_getElem_getD0]; exact hc0) hfl_nz) hQ

/-- `lfk_check_bytes` satisfies `lfkCheckBytesSpec`. -/
public theorem lfk_check_bytes_wp (Γ : Env)
    (hWords : Γ.Has "lfk_check_words" lfkCheckWordsSpec) :
    ∀ xs m Q X, lfkCheckBytesSpec xs m Q X → Func.wp Γ lfk_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, probLen, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb, hcb, hwb, hQ⟩
  let wn := wb.length / 8
  have hret0 : Q (0#64, ()) mem := hQ 0#64 wb mem rfl hm (fun h => absurd h (by decide))
  unfold Func.wp lfk_check_bytes_body
  wp_unfold
  refine ⟨fun _ => hret0, fun hp8_ok => ⟨fun _ => hret0, fun hc8_ok => ?_⟩⟩
  have hp8 := Common.toNat_mod8_of_and7 probLen hp8_ok
  have hc8 := Common.toNat_mod8_of_and7 certLen hc8_ok
  have h8pn : 8 * (pb.length / 8) = pb.length :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hpl ▸ hp8))
  have h8cn : 8 * (cb.length / 8) = cb.length :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hcl ▸ hc8))
  have h8wn_le : 8 * wn ≤ wb.length := Nat.mul_div_le wb.length 8
  have hwn_tk : (wb.take (8 * wn)).length = 8 * wn := List.length_take_of_le h8wn_le
  obtain ⟨pws, hpws, hpbEq⟩ := exists_words (pb.length / 8) pb h8pn.symm
  obtain ⟨cws, hcws, hcbEq⟩ := exists_words (cb.length / 8) cb h8cn.symm
  obtain ⟨wws, hwws, hwbEq⟩ := exists_words wn (wb.take (8 * wn)) hwn_tk
  have hpws_lt58 : pws.length < 2 ^ 58 := by
    rw [hpws]; exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hpb (by decide : 2 ^ 60 ≤ 2 ^ 58 * 8))
  have hcws_lt58 : cws.length < 2 ^ 58 := by
    rw [hcws]; exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hcb (by decide : 2 ^ 60 ≤ 2 ^ 58 * 8))
  have hwws_lt58 : wws.length < 2 ^ 58 := by
    rw [hwws]; exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hwb (by decide : 2 ^ 60 ≤ 2 ^ 58 * 8))
  have hwb_lt64 : wb.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_trans hwb (by decide : 2 ^ 60 < 2 ^ 64))
  have hm_sp := hm
  rw [Common.bytes_split_at workPtr wb (8 * wn) h8wn_le hwb_lt64] at hm_sp
  have hm' : (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆
      (bytes (workPtr + BitVec.ofNat 64 (8 * wn)) (wb.drop (8 * wn)) ⋆ R)) mem := by
    rw [array64_eq_bytes probPtr pws (mul8_le_pow64 hpws_lt58),
      array64_eq_bytes certPtr cws (mul8_le_pow64 hcws_lt58),
      array64_eq_bytes workPtr wws (mul8_le_pow64 hwws_lt58), hpbEq, hcbEq, hwbEq]
    exact sep4_bytes_in hm_sp
  have hdiv8 : ∀ (bv : BitVec 64) (n : Nat),
      bv.toNat = n → (bv >>> (3 : BitVec 64)).toNat = n / 8 :=
    fun bv n h => by
      change (bv >>> (3 : Nat)).toNat = n / 2 ^ 3
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h]
  refine ⟨fun r m' => ∃ wws' : List (BitVec 64), wws'.length = wn ∧
      (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆
        (bytes (workPtr + BitVec.ofNat 64 (8 * wn)) (wb.drop (8 * wn)) ⋆ R)) m' ∧
      (r.1 = 1#64 → LfkUnsatWitness pws),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · exact hWords _ mem _ X ⟨pws, cws, wws, _, hm',
      (hdiv8 probLen pb.length hpl).trans hpws.symm,
      (hdiv8 certLen cb.length hcl).trans hcws.symm,
      (hdiv8 workLen wb.length hwl).trans hwws.symm,
      hpws_lt58, hcws_lt58, hwws_lt58,
      fun rc wws' m' hwl' hm_out hrc => ⟨wws', hwl'.trans hwws, hm_out, hrc⟩⟩
  · rintro ⟨rc, ⟨⟩⟩ m' ⟨wws', hwl', hm_out, hrc⟩
    wp_unfold
    let wb' := bytes64 wws' ++ wb.drop (8 * wn)
    have hwws'_lt58 : wws'.length < 2 ^ 58 := hwl'.symm ▸ hwws ▸ hwws_lt58
    have hlen_w : (bytes64 wws').length = 8 * wn := by rw [bytes64_length_eq, hwl']
    have hwb'len : wb'.length = wb.length := by
      dsimp only [wb']
      rw [List.length_append, hlen_w, List.length_drop, Nat.add_sub_cancel' h8wn_le]
    have hm_fin : (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' := by
      have hsp := Common.bytes_split_at workPtr wb' (8 * wn)
        (hwb'len.symm ▸ h8wn_le) (hwb'len.symm ▸ hwb_lt64)
      have htk : wb'.take (8 * wn) = bytes64 wws' := by
        dsimp only [wb']; rw [← hlen_w, List.take_left]
      have hdr : wb'.drop (8 * wn) = wb.drop (8 * wn) := by
        dsimp only [wb']; rw [← hlen_w, List.drop_left]
      rw [hsp, htk, hdr]
      rw [array64_eq_bytes probPtr pws (mul8_le_pow64 hpws_lt58),
        array64_eq_bytes certPtr cws (mul8_le_pow64 hcws_lt58),
        array64_eq_bytes workPtr wws' (mul8_le_pow64 hwws'_lt58), hpbEq, hcbEq] at hm_out
      exact sep4_bytes_out hm_out
    exact hQ rc wb' m' hwb'len hm_fin fun h1 => ⟨pws, hpbEq, hrc h1⟩

/-! ## 4. Verified Self-Contained Module (`lfkModule_ok`) -/

private theorem lfkModule_acyclic : lfkModule.checkAcyclic = true := by t_kernel_rfl

/-- Every function in `lfkModule` (7 `LcnfC0BigNum` primitives + 10 `lfk_*` functions) is
well-formed and satisfies its contract in `lfkEnv` (`<= std3`, zero externs). -/
public theorem lfkModule_ok : ModuleOk lfkEnv lfkModule := by
  refine Module.moduleOk_of_checkAcyclic lfkModule_acyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_)
  · simp only [lfkModule, lfkFns, lfkCore_fns, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact bn_trim_wf
    · exact bn_copy_wf
    · exact bn_zero_wf
    · exact bn_cmp_fixed_wf
    · exact bn_cmp_wf
    · exact bn_add_wf
    · exact bn_mul_wf
    · exact lfk_add128_pair_wf
    · exact lfk_accum_hyp_i128_wf
    · exact lfk_check_eq_i128_wf
    · exact lfk_accum_i128_wf
    · exact lfk_bn_add_acc_wf
    · exact lfk_accum_hyp_bn_wf
    · exact lfk_check_eq_bn_wf
    · exact lfk_accum_bn_wf
    · exact lfk_check_words_wf
    · exact lfk_check_bytes_wf
  · simp only [lfkModule, lfkFns, lfkCore_fns, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact bn_trim_wp lfkEnv
    · exact bn_copy_wp lfkEnv
    · exact bn_zero_wp lfkEnv
    · exact bn_cmp_fixed_wp lfkEnv
    · exact bn_cmp_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact bn_add_wp lfkEnv (fun _ _ _ _ h => h)
    · exact bn_mul_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_add128_pair_wp lfkEnv
    · exact lfk_accum_hyp_i128_wp lfkEnv (fun _ _ _ _ h => h)
    · exact lfk_check_eq_i128_wp lfkEnv
    · exact lfk_accum_i128_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
    · exact lfk_bn_add_acc_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_accum_hyp_bn_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_check_eq_bn_wp lfkEnv (fun _ _ _ _ h => h)
    · exact lfk_accum_bn_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_check_words_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_check_bytes_wp lfkEnv (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.GrindCheckers.Linarith
