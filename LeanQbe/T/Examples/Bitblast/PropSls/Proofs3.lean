/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.PropSls.Proofs2
public import LeanQbe.T.Examples.Bitblast.Proofs.Validate
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `Bitblast.PropSls.Proofs3`: Verified C0 `ev_node_val` Across All `32` `BVP1` Opcodes

Proves `ev_node_val_wp` (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) showing that
`ev_node_val` computes exact masked 64-bit values matching `Std.Tactic.BVDecide` semantics for
every `BVP1` opcode (`0..31`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.PropSls

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Rewrite
open LeanQbe.T.Examples.Bitblast.PropSls.Host

/-! ## 1. Node Evaluation Invariant & Pure Bridge Lemmas -/

public section

/-- Value representation invariant matching `vals[j]` against `ParsedBVP1` node `j`. -/
@[expose] def NodeValOk (nodes : BinTree ProgNode) (env : BVExpr.Assignment)
    (vals : List (BitVec 64)) (j : Nat) : Prop :=
  match nodes.get? j with
  | some (.bv _ e) => vals.getD j 0#64 = BitVec.ofNat 64 (e.eval env).toNat
  | some (.bool e) => vals.getD j 0#64 = if e.eval env then 1#64 else 0#64
  | none => True

/-- Internal spec for `ev_node_bv` (`op < opEq`). -/
@[expose] def evNodeBvSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun ⟨progPtr, cwOff, ndOff, varValsPtr, valsPtr, i, ⟨⟩⟩ mem Q _ =>
    ∃ (progBs : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr)
      (varVals vals : List (BitVec 64)) (R : Mem 64 → Prop),
      (bytes progPtr progBs ⋆ array (t := i64) varValsPtr varVals ⋆
        array (t := i64) valsPtr vals ⋆ R) mem ∧
      ValidBvp1W64 progBs ∧
      ParsedBVP1 progBs vars cwords nodes prog ∧
      VarValsConsistent progBs varVals ∧
      progBs.length < 2 ^ 40 ∧
      cwOff.toNat = cwordsOff (u32At progBs 2) ∧
      ndOff.toNat = nodesOff (u32At progBs 2) (u32At progBs 4) ∧
      vals.length = u32At progBs 3 ∧
      i.toNat < u32At progBs 3 ∧
      u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat) < opEq ∧
      (∀ j < i.toNat, NodeValOk nodes (mkAssignment progBs varVals) vals j) ∧
      ∀ res : BitVec 64,
        (match nodes.get? i.toNat with
         | some (.bv _ e) => res = BitVec.ofNat 64 (e.eval (mkAssignment progBs varVals)).toNat
         | some (.bool e) => res = if e.eval (mkAssignment progBs varVals) then 1#64 else 0#64
         | none => True) →
        Q (res, ()) mem

/-- Internal spec for `ev_node_bool` (`op ≥ opEq`). -/
@[expose] def evNodeBoolSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun ⟨progPtr, ndOff, valsPtr, i, ⟨⟩⟩ mem Q _ =>
    ∃ (progBs : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr)
      (varVals vals : List (BitVec 64)) (R : Mem 64 → Prop),
      (bytes progPtr progBs ⋆ array (t := i64) valsPtr vals ⋆ R) mem ∧
      ValidBvp1W64 progBs ∧
      ParsedBVP1 progBs vars cwords nodes prog ∧
      VarValsConsistent progBs varVals ∧
      progBs.length < 2 ^ 40 ∧
      ndOff.toNat = nodesOff (u32At progBs 2) (u32At progBs 4) ∧
      vals.length = u32At progBs 3 ∧
      i.toNat < u32At progBs 3 ∧
      opEq ≤ u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat) ∧
      (∀ j < i.toNat, NodeValOk nodes (mkAssignment progBs varVals) vals j) ∧
      ∀ res : BitVec 64,
        (match nodes.get? i.toNat with
         | some (.bv _ e) => res = BitVec.ofNat 64 (e.eval (mkAssignment progBs varVals)).toNat
         | some (.bool e) => res = if e.eval (mkAssignment progBs varVals) then 1#64 else 0#64
         | none => True) →
        Q (res, ()) mem

/-- Internal spec for `ev_node_val`. -/
@[expose] def evNodeValSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun ⟨progPtr, cwOff, ndOff, varValsPtr, valsPtr, i, ⟨⟩⟩ mem Q _ =>
    ∃ (progBs : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr)
      (varVals vals : List (BitVec 64)) (R : Mem 64 → Prop),
      (bytes progPtr progBs ⋆ array (t := i64) varValsPtr varVals ⋆
        array (t := i64) valsPtr vals ⋆ R) mem ∧
      ValidBvp1W64 progBs ∧
      ParsedBVP1 progBs vars cwords nodes prog ∧
      VarValsConsistent progBs varVals ∧
      progBs.length < 2 ^ 40 ∧
      cwOff.toNat = cwordsOff (u32At progBs 2) ∧
      ndOff.toNat = nodesOff (u32At progBs 2) (u32At progBs 4) ∧
      vals.length = u32At progBs 3 ∧
      i.toNat < u32At progBs 3 ∧
      (∀ j < i.toNat, NodeValOk nodes (mkAssignment progBs varVals) vals j) ∧
      ∀ res : BitVec 64,
        (match nodes.get? i.toNat with
         | some (.bv _ e) => res = BitVec.ofNat 64 (e.eval (mkAssignment progBs varVals)).toNat
         | some (.bool e) => res = if e.eval (mkAssignment progBs varVals) then 1#64 else 0#64
         | none => True) →
        Q (res, ()) mem

end

private theorem bv32_u32At_n (bs : List UInt8) (idx : Nat) :
    (BitVec.ofNat 32 (u32At bs idx)).toNat = u32At bs idx := by
  have hlt : u32At bs idx < 2 ^ 32 := by simpa [u32Bound] using u32At_lt bs idx
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem bv64_eq_of_bv_eq {w : Nat} (hw : w ≤ 64) (a b : BitVec w) :
    (BitVec.ofNat 64 a.toNat == BitVec.ofNat 64 b.toNat) = (a == b) := by
  have ha := bv_toNat_lt_64 hw a
  have hb := bv_toNat_lt_64 hw b
  cases h : (a == b)
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  · simp only [beq_iff_eq] at h ⊢; rw [h]

private theorem bv64_ult_of_bv_ult {w : Nat} (hw : w ≤ 64) (a b : BitVec w) :
    decide ((BitVec.ofNat 64 a.toNat).toNat < (BitVec.ofNat 64 b.toNat).toNat) =
      BitVec.ult a b := by
  have ha := bv_toNat_lt_64 hw a
  have hb := bv_toNat_lt_64 hw b
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_getLsbD_eq {w : Nat} (hw : w ≤ 64) (x : BitVec w) {b : Nat} (hb : b < w) :
    BitVec.ofNat 64 x.toNat >>> b &&& (1 : BitVec 64) = if x.getLsbD b then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj64
  cases j with
  | zero =>
    have hb64 : b < 64 := by omega
    have h1 : BitVec.getLsbD (1 : BitVec 64) 0 = true := rfl
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
      Nat.add_zero, hb64, decide_true, Bool.true_and, BitVec.testBit_toNat, h1, Bool.and_true]
    cases hx : x.getLsbD b <;> rfl
  | succ k =>
    have h1 : BitVec.getLsbD (1 : BitVec 64) (k + 1) = false := by
      change (1#64).getLsbD (k + 1) = false
      rw [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have h2 : 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := k); omega
      rw [Nat.div_eq_of_lt h2]; simp
    rw [BitVec.getLsbD_and, h1, Bool.and_false]
    cases hx : x.getLsbD b
    · simp
    · simp only [↓reduceIte]; exact h1.symm

private theorem bv64_extract_eq {w start len : Nat} (hw : w ≤ 64) (_hlen : len ≤ 64)
    (v : BitVec w) :
    (if 64 ≤ start then 0#64 else (BitVec.ofNat 64 v.toNat >>> start) &&& mask64 len) =
      BitVec.ofNat 64 (BitVec.extractLsb' start len v).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj64
  rw [BitVec.getLsbD_ofNat]
  simp only [hj64, decide_true, Bool.true_and, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  by_cases hs : 64 ≤ start
  · simp only [hs, ↓reduceIte, BitVec.getLsbD_zero]
    by_cases hjl : j < len
    · simp only [hjl, decide_true, Bool.true_and]
      exact (BitVec.getLsbD_of_ge v (start + j) (by omega)).symm
    · simp [hjl]
  · simp only [hs, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask64_getLsbD,
      hj64, and_true]
    by_cases hjl : j < len
    · simp only [hjl, decide_true, Bool.and_true, Bool.true_and]
      by_cases hlt64 : start + j < 64
      · rw [BitVec.getLsbD_ofNat]; simp [hlt64, BitVec.testBit_toNat]
      · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge v _ (by omega)]
    · simp [hjl]

private theorem bv64_append_eq {lw rw_ w : Nat} (heq : w = lw + rw_) (hw : w ≤ 64)
    (a : BitVec lw) (b : BitVec rw_) :
    ((if 64 ≤ rw_ then 0#64 else BitVec.ofNat 64 a.toNat <<< rw_) |||
        BitVec.ofNat 64 b.toNat) &&& mask64 w =
      BitVec.ofNat 64 (heq ▸ (a ++ b)).toNat := by
  subst heq
  apply BitVec.eq_of_getLsbD_eq; intro j hj64
  rw [BitVec.getLsbD_ofNat]
  simp only [hj64, decide_true, Bool.true_and, BitVec.testBit_toNat, BitVec.getLsbD_and,
    BitVec.getLsbD_or, mask64_getLsbD, BitVec.getLsbD_append]
  by_cases hjw : j < lw + rw_
  · simp only [hjw, decide_true, and_self, Bool.and_true]
    by_cases hjr : j < rw_
    · by_cases hr64 : 64 ≤ rw_
      · simp only [hjr, ↓reduceIte, hr64, BitVec.getLsbD_ofNat, hj64, decide_true, Bool.true_and,
          BitVec.testBit_toNat, Nat.zero_testBit, Bool.false_or]
      · simp only [hjr, ↓reduceIte, hr64, BitVec.getLsbD_shiftLeft,
          Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_or,
          BitVec.getLsbD_ofNat, hj64, decide_true, Bool.true_and, BitVec.testBit_toNat]
    · have hr64 : ¬ (64 ≤ rw_) := by omega
      have hsub64 : j - rw_ < 64 := by omega
      have hb0 : (BitVec.ofNat 64 b.toNat).getLsbD j = false := by
        rw [BitVec.getLsbD_ofNat]; simp [hj64, BitVec.testBit_toNat,
          BitVec.getLsbD_of_ge b j (by omega)]
      simp only [hjr, ↓reduceIte, hr64, BitVec.getLsbD_shiftLeft,
        decide_false, Bool.not_false, Bool.true_and, hb0, Bool.or_false,
        BitVec.getLsbD_ofNat, hsub64, decide_true, BitVec.testBit_toNat, hj64]
  · simp only [hjw, false_and, decide_false, Bool.and_false]
    have hge : ¬ (j < rw_) := by omega
    simp [hge, BitVec.getLsbD_of_ge a (j - rw_) (by omega)]

private theorem bv64_shl_eq {w nw : Nat} (hw : w ≤ 64) (hnw : nw ≤ 64)
    (a : BitVec w) (b : BitVec nw) :
    (if w ≤ (BitVec.ofNat 64 b.toNat).toNat then 0#64
     else (BitVec.ofNat 64 a.toNat <<< (BitVec.ofNat 64 b.toNat).toNat) &&& mask64 w) =
      BitVec.ofNat 64 (a <<< b).toNat := by
  have hb64 := bv_toNat_lt_64 hnw b
  have hb_eq : (BitVec.ofNat 64 b.toNat).toNat = b.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64]
  have hsh_def : a <<< b = a <<< b.toNat := rfl
  rw [hb_eq, hsh_def]
  apply BitVec.eq_of_toNat_eq
  by_cases hge : w ≤ b.toNat
  · simp only [hge, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod]
    have hsh : (a <<< b.toNat).toNat = (a.toNat * 2 ^ b.toNat) % 2 ^ w := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hdvd : 2 ^ w ∣ 2 ^ b.toNat := Nat.pow_dvd_pow 2 hge
    have hmod : a.toNat * 2 ^ b.toNat % 2 ^ w = 0 := by
      rcases hdvd with ⟨q, hq⟩; rw [hq, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ w), Nat.mul_assoc,
        Nat.mul_mod_right]
    rw [hsh, hmod, Nat.zero_mod]
  · simp only [hge, ↓reduceIte, toNat_and_mask64 hw, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bv_toNat_lt_64 hw a)]
    have hdvd : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
    have hlt : a.toNat <<< b.toNat % 2 ^ w < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w))
        (Nat.pow_le_pow_right (by decide) hw)
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_eq_of_lt hlt]

private theorem bv64_ushr_eq {w nw : Nat} (hw : w ≤ 64) (hnw : nw ≤ 64)
    (a : BitVec w) (b : BitVec nw) :
    (if w ≤ (BitVec.ofNat 64 b.toNat).toNat then 0#64
     else (BitVec.ofNat 64 a.toNat >>> (BitVec.ofNat 64 b.toNat).toNat) &&& mask64 w) =
      BitVec.ofNat 64 (a >>> b).toNat := by
  have hb64 := bv_toNat_lt_64 hnw b
  have hb_eq : (BitVec.ofNat 64 b.toNat).toNat = b.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64]
  have hsh_def : a >>> b = a >>> b.toNat := rfl
  rw [hb_eq, hsh_def]
  apply BitVec.eq_of_toNat_eq
  by_cases hge : w ≤ b.toNat
  · simp only [hge, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod]
    have hsh : (a >>> b.toNat).toNat = a.toNat / 2 ^ b.toNat := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlt : a.toNat < 2 ^ b.toNat :=
      Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hge)
    rw [hsh, Nat.div_eq_of_lt hlt, Nat.zero_mod]
  · simp only [hge, ↓reduceIte, toNat_and_mask64 hw, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bv_toNat_lt_64 hw a), Nat.shiftRight_eq_div_pow]
    have hltw : a.toNat / 2 ^ b.toNat < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
    have hlt64 : a.toNat / 2 ^ b.toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_le hltw (Nat.pow_le_pow_right (by decide) hw)
    rw [Nat.mod_eq_of_lt hltw, Nat.mod_eq_of_lt hlt64]

private theorem bv64_bin_eq {w : Nat} (hw : w ≤ 64) (a b : BitVec w) :
    ((BitVec.ofNat 64 a.toNat &&& BitVec.ofNat 64 b.toNat) &&& mask64 w =
      BitVec.ofNat 64 (a &&& b).toNat) ∧
    ((BitVec.ofNat 64 a.toNat ||| BitVec.ofNat 64 b.toNat) &&& mask64 w =
      BitVec.ofNat 64 (a ||| b).toNat) ∧
    ((BitVec.ofNat 64 a.toNat ^^^ BitVec.ofNat 64 b.toNat) &&& mask64 w =
      BitVec.ofNat 64 (a ^^^ b).toNat) ∧
    ((BitVec.ofNat 64 a.toNat + BitVec.ofNat 64 b.toNat) &&& mask64 w =
      BitVec.ofNat 64 (a + b).toNat) ∧
    ((BitVec.ofNat 64 a.toNat * BitVec.ofNat 64 b.toNat) &&& mask64 w =
      BitVec.ofNat 64 (a * b).toNat) ∧
    ((if (BitVec.ofNat 64 b.toNat &&& mask64 w) == 0#64 then 0#64
      else (BitVec.ofNat 64 a.toNat &&& mask64 w) / (BitVec.ofNat 64 b.toNat &&& mask64 w)) =
      BitVec.ofNat 64 (a / b).toNat) ∧
    ((if (BitVec.ofNat 64 b.toNat &&& mask64 w) == 0#64 then (BitVec.ofNat 64 a.toNat &&& mask64 w)
      else (BitVec.ofNat 64 a.toNat &&& mask64 w) % (BitVec.ofNat 64 b.toNat &&& mask64 w)) =
      BitVec.ofNat 64 (a % b).toNat) := by
  have ha := bv_toNat_lt_64 hw a
  have hb := bv_toNat_lt_64 hw b
  have hdvd : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro j hj64
    simp only [BitVec.getLsbD_and, mask64_getLsbD, hj64, and_true, BitVec.getLsbD_ofNat,
      decide_true, Bool.true_and, BitVec.testBit_toNat]
    by_cases hjw : j < w
    · simp [hjw]
    · simp [hjw, BitVec.getLsbD_of_ge a j (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj64
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, mask64_getLsbD, hj64, and_true,
      BitVec.getLsbD_ofNat, decide_true, Bool.true_and, BitVec.testBit_toNat]
    by_cases hjw : j < w
    · simp [hjw]
    · simp [hjw, BitVec.getLsbD_of_ge a j (by omega), BitVec.getLsbD_of_ge b j (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj64
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, mask64_getLsbD, hj64, and_true,
      BitVec.getLsbD_ofNat, decide_true, Bool.true_and, BitVec.testBit_toNat]
    by_cases hjw : j < w
    · simp [hjw]
    · simp [hjw, BitVec.getLsbD_of_ge a j (by omega), BitVec.getLsbD_of_ge b j (by omega)]
  · apply BitVec.eq_of_toNat_eq
    have hab := bv_toNat_lt_64 hw (a + b)
    rw [toNat_and_mask64 hw, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.mod_mod_of_dvd _ hdvd, Nat.mod_eq_of_lt hab, BitVec.toNat_add]
  · apply BitVec.eq_of_toNat_eq
    have hab := bv_toNat_lt_64 hw (a * b)
    rw [toNat_and_mask64 hw, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.mod_mod_of_dvd _ hdvd, Nat.mod_eq_of_lt hab, BitVec.toNat_mul]
  · rw [ofNat64_and_mask64 hw, ofNat64_and_mask64 hw]
    apply BitVec.eq_of_toNat_eq
    by_cases hbz : b.toNat = 0
    · have hb0 : BitVec.ofNat 64 b.toNat = 0#64 := by apply BitVec.eq_of_toNat_eq; simp [hbz]
      simp [BitVec.toNat_udiv, hbz]
    · have hbne : BitVec.ofNat 64 b.toNat ≠ 0#64 := by
        intro h; apply hbz
        have := congrArg BitVec.toNat h
        simpa [Nat.mod_eq_of_lt hb] using this
      have hab := bv_toNat_lt_64 hw (a / b)
      simp only [beq_iff_eq, hbne, ↓reduceIte, BitVec.toNat_udiv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      rw [BitVec.toNat_udiv] at hab
      exact (Nat.mod_eq_of_lt hab).symm
  · rw [ofNat64_and_mask64 hw, ofNat64_and_mask64 hw]
    apply BitVec.eq_of_toNat_eq
    by_cases hbz : b.toNat = 0
    · have hb0 : BitVec.ofNat 64 b.toNat = 0#64 := by apply BitVec.eq_of_toNat_eq; simp [hbz]
      simp [BitVec.toNat_umod, hbz, Nat.mod_eq_of_lt ha]
    · have hbne : BitVec.ofNat 64 b.toNat ≠ 0#64 := by
        intro h; apply hbz
        have := congrArg BitVec.toNat h
        simpa [Nat.mod_eq_of_lt hb] using this
      have hab := bv_toNat_lt_64 hw (a % b)
      simp only [beq_iff_eq, hbne, ↓reduceIte, BitVec.toNat_umod, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      rw [BitVec.toNat_umod] at hab
      exact (Nat.mod_eq_of_lt hab).symm

private theorem bv64_not_eq {w : Nat} (_hw : w ≤ 64) (a : BitVec w) :
    ~~~(BitVec.ofNat 64 a.toNat) &&& mask64 w = BitVec.ofNat 64 (~~~a).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj64
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, mask64_getLsbD, hj64, and_true,
    BitVec.getLsbD_ofNat, decide_true, Bool.true_and, BitVec.testBit_toNat]
  by_cases hjw : j < w
  · simp [hjw]
  · simp [hjw]

private theorem readConstNatAux_val {bs : List UInt8} {cwords : BinTree Nat}
    (hcw : ∀ j < u32At bs 4, cwords.get? j = some (u32At bs (cwordsOff (u32At bs 2) + j)))
    {w a val : Nat} (hw : w ≤ 64)
    (ha_bnd : (w + 31) / 32 > 0 → a + (w + 31) / 32 ≤ u32At bs 4)
    (hread : readConstNatAux cwords a ((w + 31) / 32) 0 = some val) :
    let cwOff := cwordsOff (u32At bs 2)
    let nw := (w + 31) / 32
    (let v0 : BitVec 64 :=
       if nw ≥ 1 then (BitVec.ofNat 32 (u32At bs (cwOff + a))).setWidth 64 else 0#64
     let v1 : BitVec 64 :=
       if nw ≥ 2 then
         v0 ||| ((BitVec.ofNat 32 (u32At bs (cwOff + a + 1))).setWidth 64 <<< (32 : Nat))
       else v0
     v1 &&& mask64 w) = BitVec.ofNat 64 (BitVec.ofNat w val).toNat := by
  have hnw_cases : (w + 31) / 32 = 0 ∨ (w + 31) / 32 = 1 ∨ (w + 31) / 32 = 2 := by omega
  rcases hnw_cases with h0 | h1 | h2
  · have hw0 : w = 0 := by omega
    subst hw0
    dsimp only
    have hm0 : mask64 0 = 0#64 := rfl
    simp only [h0, show ¬ (0 ≥ 1) by omega, show ¬ (0 ≥ 2) by omega, ↓reduceIte, hm0]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  · rw [h1] at hread
    have halt : a < u32At bs 4 := by have := ha_bnd (by omega); omega
    have hg := hcw a halt
    unfold readConstNatAux at hread
    rw [Nat.add_zero, hg] at hread
    simp only [readConstNatAux, Nat.zero_mul, Nat.zero_add, Option.some.injEq] at hread
    subst hread
    simp only [h1, show 1 ≥ 1 by omega, show ¬ (1 ≥ 2) by omega, ↓reduceIte]
    have hlt32 : u32At bs (cwordsOff (u32At bs 2) + a) < 2 ^ 32 := by
      simpa [u32Bound] using u32At_lt bs (cwordsOff (u32At bs 2) + a)
    have hltw : u32At bs (cwordsOff (u32At bs 2) + a) % 2 ^ w < 2 ^ w :=
      Nat.mod_lt _ (Nat.two_pow_pos w)
    have hlt64 : u32At bs (cwordsOff (u32At bs 2) + a) % 2 ^ w < 2 ^ 64 :=
      Nat.lt_of_lt_of_le hltw (Nat.pow_le_pow_right (by decide) hw)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_and_mask64 hw, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
      Nat.mod_eq_of_lt (by omega : u32At bs (cwordsOff (u32At bs 2) + a) < 2 ^ 64),
      Nat.mod_eq_of_lt hlt64]
  · rw [h2] at hread
    have ha1 : a + 1 < u32At bs 4 := by have := ha_bnd (by omega); omega
    have ha0 : a < u32At bs 4 := by omega
    have hg0 := hcw a ha0
    have hg1 := hcw (a + 1) ha1
    unfold readConstNatAux at hread
    rw [hg1] at hread
    dsimp only at hread
    unfold readConstNatAux at hread
    rw [Nat.add_zero, hg0] at hread
    simp only [readConstNatAux, Nat.zero_mul, Nat.zero_add, Option.some.injEq] at hread
    subst hread
    simp only [h2, show 2 ≥ 1 by omega, show 2 ≥ 2 by omega, ↓reduceIte]
    let w0 := u32At bs (cwordsOff (u32At bs 2) + a)
    let w1 := u32At bs (cwordsOff (u32At bs 2) + a + 1)
    have hw0 : w0 < 2 ^ 32 := by simpa [u32Bound] using u32At_lt bs (cwordsOff (u32At bs 2) + a)
    have hw1 : w1 < 2 ^ 32 := by simpa [u32Bound] using u32At_lt bs (cwordsOff (u32At bs 2) + a + 1)
    have hv : ((BitVec.ofNat 32 w0).setWidth 64 |||
        ((BitVec.ofNat 32 w1).setWidth 64 <<< (32 : Nat))).toNat = w1 * u32Bound + w0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [BitVec.testBit_toNat, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
        BitVec.getLsbD_ofNat]
      have hub : u32Bound = 2 ^ 32 := rfl
      rw [hub, Nat.add_comm, Nat.mul_comm]
      by_cases hi64 : i < 64
      · by_cases hi32 : i < 32
        · simp only [hi64, hi32, decide_true, Bool.true_and, Bool.not_true,
            Bool.false_and, Bool.or_false]
          have hadd : (w0 + 2 ^ 32 * w1).testBit i = w0.testBit i := by
            rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            have hpow : 2 ^ 32 = 2 ^ i * 2 ^ (32 - i) := by
              rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
            have hmul : 2 ^ 32 * w1 = (2 ^ (32 - i) * w1) * 2 ^ i := by rw [hpow]; ac_rfl
            have hdiv : (w0 + 2 ^ 32 * w1) / 2 ^ i = w0 / 2 ^ i + 2 ^ (32 - i) * w1 := by
              rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
            have hsub : 32 - i = (32 - i - 1) + 1 := by omega
            rw [hdiv, hsub, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 w1, ← Nat.mul_assoc]
            simp only [Nat.and_comm 1, Nat.and_one_is_mod, Nat.add_mul_mod_self_right]
          rw [hadd]
        · have hge : 32 ≤ i := by omega
          have hsub32 : i - 32 < 32 := by omega
          have hsub64 : i - 32 < 64 := by omega
          simp only [hi64, hi32, decide_false, Bool.false_and, Bool.false_or, hsub32, hsub64,
            decide_true, Bool.not_false, Bool.true_and]
          have hadd : (w0 + 2 ^ 32 * w1).testBit i = w1.testBit (i - 32) := by
            rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            have hpow : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by
              rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
            rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ 32) w1,
              Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt hw0, Nat.zero_add]
          rw [hadd]
      · simp only [hi64, decide_false, Bool.false_and, Bool.false_or]
        have hlt64 : w0 + 2 ^ 32 * w1 < 2 ^ 64 := by omega
        have hge64 : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
    apply BitVec.eq_of_toNat_eq
    rw [toNat_and_mask64 hw, hv, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hltw : (w1 * u32Bound + w0) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    have hassoc : cwordsOff (u32At bs 2) + (a + 1) = cwordsOff (u32At bs 2) + a + 1 := by omega
    rw [hassoc]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hltw (Nat.pow_le_pow_right (by decide) hw))).symm

private theorem replicate_loop_getLsbD {aw b w : Nat} (_hw : w ≤ 64) (_heq : w = aw * b)
    (haw : 0 < aw) (x : BitVec aw) :
    ∀ k (acc : BitVec 64), k ≤ b →
      (∀ j < 64, acc.getLsbD j = if j < k * aw then x.getLsbD (j % aw) else false) →
      k < b →
      ∀ j < 64, (acc ||| (BitVec.ofNat 64 x.toNat <<< (k * aw))).getLsbD j =
        if j < (k + 1) * aw then x.getLsbD (j % aw) else false := by
  intro k acc hk hacc hlt j hj64
  rw [BitVec.getLsbD_or, hacc j hj64, BitVec.getLsbD_shiftLeft]
  by_cases h1 : j < k * aw
  · have h2 : j < (k + 1) * aw := by rw [Nat.succ_mul]; omega
    simp [h1, h2]
  · by_cases h2 : j < (k + 1) * aw
    · have hsub_lt : j - k * aw < aw := by rw [Nat.succ_mul] at h2; omega
      have hsub64 : j - k * aw < 64 := by omega
      have hmod : j % aw = j - k * aw := by
        have hdecomp : j = (j - k * aw) + k * aw := by omega
        conv => lhs; rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]
      simp [h1, h2, hj64, hsub64, hmod]
    · have hsub_ge : aw ≤ j - k * aw := by rw [Nat.succ_mul] at h2; omega
      simp only [h1, h2, ↓reduceIte, Bool.false_or, hj64, decide_true, Bool.true_and]
      by_cases hlt64 : j - k * aw < 64
      · rw [BitVec.getLsbD_ofNat]
        simp [hlt64, BitVec.testBit_toNat, BitVec.getLsbD_of_ge x _ hsub_ge]
      · exact BitVec.getLsbD_of_ge _ _ (by omega)

private theorem bv64_replicate_done {aw b w : Nat} (_hw : w ≤ 64) (heq : w = aw * b)
    (x : BitVec aw) (acc : BitVec 64)
    (hacc : ∀ j < 64, acc.getLsbD j = if j < w then x.getLsbD (j % aw) else false) :
    acc &&& mask64 w = BitVec.ofNat 64 (heq ▸ BitVec.replicate b x).toNat := by
  subst heq
  apply BitVec.eq_of_getLsbD_eq; intro j hj64
  rw [BitVec.getLsbD_and, hacc j hj64, mask64_getLsbD, BitVec.getLsbD_ofNat]
  simp only [hj64, decide_true, Bool.true_and, and_true, BitVec.testBit_toNat]
  by_cases hjw : j < aw * b
  · have haw0 : aw ≠ 0 := by intro h; rw [h, Nat.zero_mul] at hjw; omega
    have hlt_aw : j % aw < aw := Nat.mod_lt j (Nat.pos_of_ne_zero haw0)
    simp only [hjw, ↓reduceIte, decide_true, Bool.and_true, Bool.true_and, BitVec.getLsbD_replicate,
      BitVec.getLsbD_eq_getElem hlt_aw]
  · simp [hjw, BitVec.getLsbD_of_ge (BitVec.replicate b x) j (by omega)]

/-! ## 2. Clean `decodeNode` Inversion Lemmas for All `32` Opcodes -/

private theorem decodeNode_inv_var {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 0 w a b c = some nd) :
    ∃ ve, vars.get? a = some ve ∧ ve.width = w ∧ nd = .bv w (.var ve.bvIdx) := by
  unfold decodeNode at h
  simp only [show Nat.blt 0 16 = true by rfl, show Nat.blt 0 8 = true by rfl,
    show Nat.blt 0 4 = true by rfl, show Nat.blt 0 2 = true by rfl] at h
  cases hg : vars.get? a with
  | none => rw [hg] at h; cases h
  | some ve =>
    rw [hg] at h; dsimp only at h
    cases hweq : Nat.beq ve.width w with
    | false => rw [hweq] at h; cases h
    | true => rw [hweq] at h; cases h; exact ⟨ve, rfl, Nat.beq_eq.mp hweq, rfl⟩

private theorem decodeNode_inv_const {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 1 w a b c = some nd) :
    ∃ val, readConstNatAux cwords a ((w + 31) / 32) 0 = some val ∧
      nd = .bv w (.const (BitVec.ofNat w val)) := by
  unfold decodeNode at h
  simp only [show Nat.blt 1 16 = true by rfl, show Nat.blt 1 8 = true by rfl,
    show Nat.blt 1 4 = true by rfl, show Nat.blt 1 2 = true by rfl] at h
  cases hr : readConstNatAux cwords a ((w + 31) / 32) 0 with
  | none => rw [hr] at h; cases h
  | some val => rw [hr] at h; cases h; exact ⟨val, rfl, rfl⟩

private theorem decodeNode_inv_extract {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 2 w a b c = some nd) :
    ∃ bw e, nodes.get? b = some (.bv bw e) ∧ nd = .bv w (.extract a w e) := by
  unfold decodeNode at h
  simp only [show Nat.blt 2 16 = true by rfl, show Nat.blt 2 8 = true by rfl,
    show Nat.blt 2 4 = true by rfl, show Nat.blt 2 2 = false by rfl] at h
  cases hg : nodes.get? b with
  | none => rw [hg] at h; cases h
  | some p =>
    cases p with
    | bool _ => rw [hg] at h; cases h
    | bv bw e => rw [hg] at h; cases h; exact ⟨bw, e, rfl, rfl⟩

private theorem mkBvBin_inv {nodes : BinTree ProgNode} {w a b : Nat} {bop : BVBinOp} {nd : ProgNode}
    (h : mkBvBin nodes w a b bop = some nd) :
    ∃ (lhs rhs : BVExpr w), nodes.get? a = some (.bv w lhs) ∧ nodes.get? b = some (.bv w rhs) ∧
      nd = .bv w (.bin lhs bop rhs) := by
  unfold mkBvBin at h
  cases ha : nodes.get? a with
  | none => rw [ha] at h; cases h
  | some pa =>
    cases pb : nodes.get? b with
    | none => rw [ha, pb] at h; cases pa <;> cases h
    | some pb' =>
      rw [ha, pb] at h
      cases pa with
      | bool _ => cases h
      | bv lw lhs =>
        cases pb' with
        | bool _ => cases h
        | bv rw_ rhs =>
          dsimp only at h
          split at h
          · rename_i hl; subst hl
            split at h
            · rename_i hr; subst hr; cases h; exact ⟨lhs, rhs, rfl, rfl, rfl⟩
            · cases h
          · cases h

private theorem mkBvUn_inv {nodes : BinTree ProgNode} {w a : Nat} {uop : BVUnOp} {nd : ProgNode}
    (h : mkBvUn nodes w a uop = some nd) :
    ∃ (e : BVExpr w), nodes.get? a = some (.bv w e) ∧ nd = .bv w (.un uop e) := by
  unfold mkBvUn at h
  cases ha : nodes.get? a with
  | none => rw [ha] at h; cases h
  | some pa =>
    rw [ha] at h
    cases pa with
    | bool _ => cases h
    | bv ew e =>
      dsimp only at h
      split at h
      · rename_i he; subst he; cases h; exact ⟨e, rfl, rfl⟩
      · cases h

private theorem mkPredBin_inv {nodes : BinTree ProgNode} {w a b : Nat}
    {pred : BVBinPred} {nd : ProgNode}
    (h : mkPredBin nodes w a b pred = some nd) :
    ∃ (lw : Nat) (lhs rhs : BVExpr lw),
      nodes.get? a = some (.bv lw lhs) ∧ nodes.get? b = some (.bv lw rhs) ∧
      nd = .bool (.literal (.bin lhs pred rhs)) := by
  unfold mkPredBin at h
  cases hw : Nat.beq w 1 with
  | false => rw [hw] at h; cases h
  | true =>
    rw [hw] at h; dsimp only at h
    cases ha : nodes.get? a with
    | none => rw [ha] at h; cases h
    | some pa =>
      cases pb : nodes.get? b with
      | none => rw [ha, pb] at h; cases pa <;> cases h
      | some pb' =>
        rw [ha, pb] at h
        cases pa with
        | bool _ => cases h
        | bv lw lhs =>
          cases pb' with
          | bool _ => cases h
          | bv rw_ rhs =>
            dsimp only at h
            split at h
            · rename_i he; subst he; cases h; exact ⟨_, lhs, rhs, rfl, rfl, rfl⟩
            · cases h

private theorem mkGateNode_inv {nodes : BinTree ProgNode} {w a b : Nat} {g : Gate} {nd : ProgNode}
    (h : mkGateNode nodes w a b g = some nd) :
    ∃ (lhs rhs : BVLogicalExpr),
      nodes.get? a = some (.bool lhs) ∧ nodes.get? b = some (.bool rhs) ∧
      nd = .bool (.gate g lhs rhs) := by
  unfold mkGateNode at h
  cases hw : Nat.beq w 1 with
  | false => rw [hw] at h; cases h
  | true =>
    rw [hw] at h; dsimp only at h
    cases ha : nodes.get? a with
    | none => rw [ha] at h; cases h
    | some pa =>
      cases pb : nodes.get? b with
      | none => rw [ha, pb] at h; cases pa <;> cases h
      | some pb' =>
        rw [ha, pb] at h
        cases pa with
        | bv _ _ => cases h
        | bool lhs =>
          cases pb' with
          | bv _ _ => cases h
          | bool rhs => cases h; exact ⟨lhs, rhs, rfl, rfl, rfl⟩

private theorem nodeValOk_bv {nodes : BinTree ProgNode} {env : BVExpr.Assignment}
    {vals : List (BitVec 64)} {j w : Nat} {e : BVExpr w}
    (hok : NodeValOk nodes env vals j) (hg : nodes.get? j = some (.bv w e)) :
    vals.getD j 0#64 = BitVec.ofNat 64 (e.eval env).toNat := by
  unfold NodeValOk at hok; rw [hg] at hok; exact hok

private theorem nodeValOk_bool {nodes : BinTree ProgNode} {env : BVExpr.Assignment}
    {vals : List (BitVec 64)} {j : Nat} {e : BVLogicalExpr}
    (hok : NodeValOk nodes env vals j) (hg : nodes.get? j = some (.bool e)) :
    vals.getD j 0#64 = if e.eval env then 1#64 else 0#64 := by
  unfold NodeValOk at hok; rw [hg] at hok; exact hok

private theorem vals_getElem_eq_getD {vals : List (BitVec 64)} {j : Nat} (hj : j < vals.length) :
    vals[j] = vals.getD j 0#64 := by
  simp [List.getD_eq_getElem?_getD, hj]

private structure PropBox (P : Prop) : Prop where
  unbox : P

private theorem vals_getElem_bv32_eq_getD {vals : List (BitVec 64)} {j : Nat}
    (hj : j < vals.length) (hj32 : j < 2 ^ 32) {h : (BitVec.ofNat 32 j).toNat < vals.length} :
    vals[(BitVec.ofNat 32 j).toNat]'h = vals.getD j 0#64 := by
  simp [List.getD_eq_getElem?_getD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj32, hj]

private theorem vals_getElem_mod_eq_getD {vals : List (BitVec 64)} {j : Nat}
    (hj : j < vals.length) (hj32 : j < 2 ^ 32) {h : j % 2 ^ 32 < vals.length} :
    vals[j % 2 ^ 32]'h = vals.getD j 0#64 := by
  simp [List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt hj32, hj]

private theorem child_bv_width_le64 {bs : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hv : ValidBvp1W64 bs) (hp : ParsedBVP1 bs vars cwords nodes prog)
    {j w : Nat} {e : BVExpr w} (hj : j < u32At bs 3) (hg : nodes.get? j = some (.bv w e)) :
    w ≤ 64 ∧ u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * j + 1) = w := by
  obtain ⟨nd, hget, _, hbv, hbo⟩ := hp.nodes_step j hj
  rw [hg, Option.some.injEq] at hget; subst hget
  have hop : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * j) < opEq := by
    apply Classical.byContradiction; intro hge
    obtain ⟨_, hcontra⟩ := hbo (by omega); cases hcontra
  obtain ⟨_, hweq⟩ := hbv hop
  cases hweq
  exact ⟨hv.nodes_le64 j hj hop, rfl⟩

/-! ## 2b. Compact `validNodeAt` & `decodeNode` Inversion Helpers -/

private theorem validNodeAt_lt32 {bs : List UInt8} {nv nc i : Nat}
    (h : validNodeAt bs nv nc i = true) : u32At bs (nodesOff nv nc + 5 * i) < 32 := by
  unfold validNodeAt at h; dsimp only at h
  by_cases hge : u32At bs (nodesOff nv nc + 5 * i) ≥ 32
  · simp [hge] at h
  · omega

private theorem validNodeAt_var {bs : List UInt8} {nv nc i : Nat}
    (h : validNodeAt bs nv nc i = true)
    (hop : u32At bs (nodesOff nv nc + 5 * i) = 0) :
    u32At bs (nodesOff nv nc + 5 * i + 2) < nv := by
  unfold validNodeAt at h; dsimp only at h; rw [hop] at h
  simp only [show ¬ (0 ≥ 32) by omega, opVar, show (0 == 0) = true by rfl, ↓reduceIte] at h
  split at h
  · cases h
  · omega

private theorem validNodeAt_const {bs : List UInt8} {nv nc i : Nat}
    (h : validNodeAt bs nv nc i = true)
    (hop : u32At bs (nodesOff nv nc + 5 * i) = 1) :
    let nw := (u32At bs (nodesOff nv nc + 5 * i + 1) + 31) / 32
    nw > 0 → u32At bs (nodesOff nv nc + 5 * i + 2) + nw ≤ nc := by
  intro nw hpos
  dsimp only [nw] at hpos ⊢
  unfold validNodeAt at h; dsimp only at h; rw [hop] at h
  simp only [show ¬ (1 ≥ 32) by omega, opVar, opConst, show (1 == 0) = false by rfl,
    show (1 == 1) = true by rfl, Bool.false_eq_true, ↓reduceIte, hpos, decide_eq_true_eq] at h
  omega

private theorem validNodeAt_extract {bs : List UInt8} {nv nc i : Nat}
    (h : validNodeAt bs nv nc i = true)
    (hop : u32At bs (nodesOff nv nc + 5 * i) = 2) :
    u32At bs (nodesOff nv nc + 5 * i + 3) < i := by
  unfold validNodeAt at h; dsimp only at h; rw [hop] at h
  simp only [show ¬ (2 ≥ 32) by omega, opVar, opConst, opExtract,
    show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
    show (2 == 2) = true by rfl, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · omega

private theorem validNodeAt_bv_bin {bs : List UInt8} {nv nc i : Nat}
    (h : validNodeAt bs nv nc i = true)
    (hlo : 3 ≤ u32At bs (nodesOff nv nc + 5 * i))
    (hhi : u32At bs (nodesOff nv nc + 5 * i) ≤ 9) :
    u32At bs (nodesOff nv nc + 5 * i + 2) < i ∧ u32At bs (nodesOff nv nc + 5 * i + 3) < i := by
  unfold validNodeAt at h; dsimp only at h
  have h1 : ¬ (u32At bs (nodesOff nv nc + 5 * i) ≥ 32) := by omega
  have h2 : (u32At bs (nodesOff nv nc + 5 * i) == opVar) = false := by unfold opVar; simp; omega
  have h3 : (u32At bs (nodesOff nv nc + 5 * i) == opConst) = false := by
    unfold opConst; simp; omega
  have h4 : (u32At bs (nodesOff nv nc + 5 * i) == opExtract) = false := by
    unfold opExtract; simp; omega
  have h5 : u32At bs (nodesOff nv nc + 5 * i) ≤ opUmod := by unfold opUmod; omega
  simp only [h1, h2, h3, h4, h5, ↓reduceIte, Bool.false_eq_true] at h
  split at h
  · cases h
  · rename_i hne; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hne; omega

private theorem validNodeAt_bv_un {bs : List UInt8} {nv nc i : Nat}
    (h : validNodeAt bs nv nc i = true)
    (hlo : 10 ≤ u32At bs (nodesOff nv nc + 5 * i))
    (hhi : u32At bs (nodesOff nv nc + 5 * i) ≤ 16) :
    u32At bs (nodesOff nv nc + 5 * i + 2) < i := by
  unfold validNodeAt at h; dsimp only at h
  have h1 : ¬ (u32At bs (nodesOff nv nc + 5 * i) ≥ 32) := by omega
  have h2 : (u32At bs (nodesOff nv nc + 5 * i) == opVar) = false := by unfold opVar; simp; omega
  have h3 : (u32At bs (nodesOff nv nc + 5 * i) == opConst) = false := by
    unfold opConst; simp; omega
  have h4 : (u32At bs (nodesOff nv nc + 5 * i) == opExtract) = false := by
    unfold opExtract; simp; omega
  have h5 : ¬ (u32At bs (nodesOff nv nc + 5 * i) ≤ opUmod) := by unfold opUmod; omega
  have h6 : u32At bs (nodesOff nv nc + 5 * i) ≤ opCpop := by unfold opCpop; omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, Bool.false_eq_true] at h
  split at h
  · cases h
  · omega

private theorem validNodeAt_append {bs : List UInt8} {nv nc i : Nat}
    (h : validNodeAt bs nv nc i = true)
    (hop : u32At bs (nodesOff nv nc + 5 * i) = 17) :
    u32At bs (nodesOff nv nc + 5 * i + 2) < i ∧ u32At bs (nodesOff nv nc + 5 * i + 3) < i := by
  unfold validNodeAt at h; dsimp only at h; rw [hop] at h
  simp only [show ¬ (17 ≥ 32) by omega, opVar, opConst, opExtract, opUmod, opCpop, opAppend,
    show (17 == 0) = false by rfl, show (17 == 1) = false by rfl, show (17 == 2) = false by rfl,
    show ¬ (17 ≤ 9) by omega, show ¬ (17 ≤ 16) by omega, show (17 == 17) = true by rfl, ↓reduceIte,
    Bool.false_eq_true] at h
  split at h
  · cases h
  · rename_i hne; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hne; omega

private theorem validNodeAt_replicate {bs : List UInt8} {nv nc i : Nat}
    (h : validNodeAt bs nv nc i = true)
    (hop : u32At bs (nodesOff nv nc + 5 * i) = 18) :
    u32At bs (nodesOff nv nc + 5 * i + 2) < i := by
  unfold validNodeAt at h; dsimp only at h; rw [hop] at h
  simp only [show ¬ (18 ≥ 32) by omega, opVar, opConst, opExtract, opUmod, opCpop, opAppend,
    opReplicate, show (18 == 0) = false by rfl, show (18 == 1) = false by rfl,
    show (18 == 2) = false by rfl, show ¬ (18 ≤ 9) by omega, show ¬ (18 ≤ 16) by omega,
    show (18 == 17) = false by rfl, show (18 == 18) = true by rfl, ↓reduceIte,
    Bool.false_eq_true] at h
  split at h
  · cases h
  · omega

private theorem validNodeAt_shift {bs : List UInt8} {nv nc i : Nat}
    (h : validNodeAt bs nv nc i = true)
    (hlo : 19 ≤ u32At bs (nodesOff nv nc + 5 * i))
    (hhi : u32At bs (nodesOff nv nc + 5 * i) ≤ 21) :
    u32At bs (nodesOff nv nc + 5 * i + 2) < i ∧ u32At bs (nodesOff nv nc + 5 * i + 3) < i := by
  unfold validNodeAt at h; dsimp only at h
  have h1 : ¬ (u32At bs (nodesOff nv nc + 5 * i) ≥ 32) := by omega
  have h2 : (u32At bs (nodesOff nv nc + 5 * i) == opVar) = false := by unfold opVar; simp; omega
  have h3 : (u32At bs (nodesOff nv nc + 5 * i) == opConst) = false := by
    unfold opConst; simp; omega
  have h4 : (u32At bs (nodesOff nv nc + 5 * i) == opExtract) = false := by
    unfold opExtract; simp; omega
  have h5 : ¬ (u32At bs (nodesOff nv nc + 5 * i) ≤ opUmod) := by unfold opUmod; omega
  have h6 : ¬ (u32At bs (nodesOff nv nc + 5 * i) ≤ opCpop) := by unfold opCpop; omega
  have h7 : (u32At bs (nodesOff nv nc + 5 * i) == opAppend) = false := by
    unfold opAppend; simp; omega
  have h8 : (u32At bs (nodesOff nv nc + 5 * i) == opReplicate) = false := by
    unfold opReplicate; simp; omega
  have h9 : u32At bs (nodesOff nv nc + 5 * i) ≤ opAshr := by unfold opAshr; omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte, Bool.false_eq_true] at h
  split at h
  · cases h
  · rename_i hne; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hne; omega

private theorem validNodeAt_bool_ab {bs : List UInt8} {nv nc i : Nat}
    (h : validNodeAt bs nv nc i = true)
    (hop : u32At bs (nodesOff nv nc + 5 * i) = 22 ∨ u32At bs (nodesOff nv nc + 5 * i) = 23 ∨
      (27 ≤ u32At bs (nodesOff nv nc + 5 * i) ∧ u32At bs (nodesOff nv nc + 5 * i) ≤ 30)) :
    u32At bs (nodesOff nv nc + 5 * i + 2) < i ∧ u32At bs (nodesOff nv nc + 5 * i + 3) < i := by
  unfold validNodeAt at h; dsimp only at h
  rcases hop with h22 | h23 | ⟨hlo, hhi⟩
  · rw [h22] at h
    simp only [show ¬ (22 ≥ 32) by omega, opVar, opConst, opExtract, opUmod, opCpop, opAppend,
      opReplicate, opAshr, opUlt, show (22 == 0) = false by rfl, show (22 == 1) = false by rfl,
      show (22 == 2) = false by rfl, show ¬ (22 ≤ 9) by omega, show ¬ (22 ≤ 16) by omega,
      show (22 == 17) = false by rfl, show (22 == 18) = false by rfl, show ¬ (22 ≤ 21) by omega,
      show 22 ≤ 23 by omega, ↓reduceIte, Bool.false_eq_true] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hne; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hne; omega
  · rw [h23] at h
    simp only [show ¬ (23 ≥ 32) by omega, opVar, opConst, opExtract, opUmod, opCpop, opAppend,
      opReplicate, opAshr, opUlt, show (23 == 0) = false by rfl, show (23 == 1) = false by rfl,
      show (23 == 2) = false by rfl, show ¬ (23 ≤ 9) by omega, show ¬ (23 ≤ 16) by omega,
      show (23 == 17) = false by rfl, show (23 == 18) = false by rfl, show ¬ (23 ≤ 21) by omega,
      show 23 ≤ 23 by omega, ↓reduceIte, Bool.false_eq_true] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hne; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hne; omega
  · have h1 : ¬ (u32At bs (nodesOff nv nc + 5 * i) ≥ 32) := by omega
    have h2 : (u32At bs (nodesOff nv nc + 5 * i) == opVar) = false := by unfold opVar; simp; omega
    have h3 : (u32At bs (nodesOff nv nc + 5 * i) == opConst) = false := by
      unfold opConst; simp; omega
    have h4 : (u32At bs (nodesOff nv nc + 5 * i) == opExtract) = false := by
      unfold opExtract; simp; omega
    have h5 : ¬ (u32At bs (nodesOff nv nc + 5 * i) ≤ opUmod) := by unfold opUmod; omega
    have h6 : ¬ (u32At bs (nodesOff nv nc + 5 * i) ≤ opCpop) := by unfold opCpop; omega
    have h7 : (u32At bs (nodesOff nv nc + 5 * i) == opAppend) = false := by
      unfold opAppend; simp; omega
    have h8 : (u32At bs (nodesOff nv nc + 5 * i) == opReplicate) = false := by
      unfold opReplicate; simp; omega
    have h9 : ¬ (u32At bs (nodesOff nv nc + 5 * i) ≤ opAshr) := by unfold opAshr; omega
    have h10 : ¬ (u32At bs (nodesOff nv nc + 5 * i) ≤ opUlt) := by unfold opUlt; omega
    have h11 : (u32At bs (nodesOff nv nc + 5 * i) == opGetLsbD) = false := by
      unfold opGetLsbD; simp; omega
    have h12 : (u32At bs (nodesOff nv nc + 5 * i) == opBConst) = false := by
      unfold opBConst; simp; omega
    have h13 : (u32At bs (nodesOff nv nc + 5 * i) == opBNot) = false := by
      unfold opBNot; simp; omega
    have h14 : u32At bs (nodesOff nv nc + 5 * i) ≤ opGateOr := by unfold opGateOr; omega
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ↓reduceIte,
      Bool.false_eq_true] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hne; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hne; omega

private theorem validNodeAt_bool_a {bs : List UInt8} {nv nc i : Nat}
    (h : validNodeAt bs nv nc i = true)
    (hop : u32At bs (nodesOff nv nc + 5 * i) = 24 ∨ u32At bs (nodesOff nv nc + 5 * i) = 26) :
    u32At bs (nodesOff nv nc + 5 * i + 2) < i := by
  unfold validNodeAt at h; dsimp only at h
  rcases hop with h24 | h26
  · rw [h24] at h
    simp only [show ¬ (24 ≥ 32) by omega, opVar, opConst, opExtract, opUmod, opCpop, opAppend,
      opReplicate, opAshr, opUlt, opGetLsbD, show (24 == 0) = false by rfl,
      show (24 == 1) = false by rfl, show (24 == 2) = false by rfl, show ¬ (24 ≤ 9) by omega,
      show ¬ (24 ≤ 16) by omega, show (24 == 17) = false by rfl, show (24 == 18) = false by rfl,
      show ¬ (24 ≤ 21) by omega, show ¬ (24 ≤ 23) by omega, show (24 == 24) = true by rfl,
      ↓reduceIte, Bool.false_eq_true] at h
    split at h
    · cases h
    · split at h
      · cases h
      · omega
  · rw [h26] at h
    simp only [show ¬ (26 ≥ 32) by omega, opVar, opConst, opExtract, opUmod, opCpop, opAppend,
      opReplicate, opAshr, opUlt, opGetLsbD, opBConst, opBNot, show (26 == 0) = false by rfl,
      show (26 == 1) = false by rfl, show (26 == 2) = false by rfl, show ¬ (26 ≤ 9) by omega,
      show ¬ (26 ≤ 16) by omega, show (26 == 17) = false by rfl, show (26 == 18) = false by rfl,
      show ¬ (26 ≤ 21) by omega, show ¬ (26 ≤ 23) by omega, show (26 == 24) = false by rfl,
      show (26 == 25) = false by rfl, show (26 == 26) = true by rfl, ↓reduceIte,
      Bool.false_eq_true] at h
    split at h
    · cases h
    · split at h
      · cases h
      · omega

private theorem validNodeAt_ite {bs : List UInt8} {nv nc i : Nat}
    (h : validNodeAt bs nv nc i = true)
    (hop : u32At bs (nodesOff nv nc + 5 * i) = 31) :
    u32At bs (nodesOff nv nc + 5 * i + 2) < i ∧
      u32At bs (nodesOff nv nc + 5 * i + 3) < i ∧
      u32At bs (nodesOff nv nc + 5 * i + 4) < i := by
  unfold validNodeAt at h; dsimp only at h; rw [hop] at h
  simp only [show ¬ (31 ≥ 32) by omega, opVar, opConst, opExtract, opUmod, opCpop, opAppend,
    opReplicate, opAshr, opUlt, opGetLsbD, opBConst, opBNot, opGateOr,
    show (31 == 0) = false by rfl, show (31 == 1) = false by rfl, show (31 == 2) = false by rfl,
    show ¬ (31 ≤ 9) by omega, show ¬ (31 ≤ 16) by omega, show (31 == 17) = false by rfl,
    show (31 == 18) = false by rfl, show ¬ (31 ≤ 21) by omega, show ¬ (31 ≤ 23) by omega,
    show (31 == 24) = false by rfl, show (31 == 25) = false by rfl, show (31 == 26) = false by rfl,
    show ¬ (31 ≤ 30) by omega, ↓reduceIte, Bool.false_eq_true] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hne; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hne; omega

private theorem decodeNode_inv_append {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 17 w a b c = some nd) :
    ∃ (lw rw_ : Nat) (ea : BVExpr lw) (eb : BVExpr rw_) (heq : w = lw + rw_),
      nodes.get? a = some (.bv lw ea) ∧ nodes.get? b = some (.bv rw_ eb) ∧
      nd = .bv w (BVExpr.append ea eb heq) := by
  unfold decodeNode at h
  simp only [show Nat.blt 17 16 = false by rfl, show Nat.blt 17 24 = true by rfl,
    show Nat.blt 17 20 = true by rfl, show Nat.blt 17 18 = true by rfl] at h
  cases ha : nodes.get? a with
  | none => rw [ha] at h; cases h
  | some pa =>
    cases hb : nodes.get? b with
    | none => rw [ha, hb] at h; cases pa <;> cases h
    | some pb =>
      rw [ha, hb] at h
      cases pa with
      | bool _ => cases h
      | bv lw ea =>
        cases pb with
        | bool _ => cases h
        | bv rw_ eb =>
          dsimp only at h; split at h
          · rename_i heq; cases h; exact ⟨lw, rw_, ea, eb, heq, rfl, rfl, rfl⟩
          · cases h

private theorem decodeNode_inv_replicate {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 18 w a b c = some nd) :
    ∃ (aw : Nat) (ea : BVExpr aw) (heq : w = aw * b),
      nodes.get? a = some (.bv aw ea) ∧ nd = .bv w (BVExpr.replicate b ea heq) := by
  unfold decodeNode at h
  simp only [show Nat.blt 18 16 = false by rfl, show Nat.blt 18 24 = true by rfl,
    show Nat.blt 18 20 = true by rfl, show Nat.blt 18 18 = false by rfl] at h
  cases ha : nodes.get? a with
  | none => rw [ha] at h; cases h
  | some pa =>
    rw [ha] at h
    cases pa with
    | bool _ => cases h
    | bv aw ea =>
      dsimp only at h; split at h
      · rename_i heq; cases h; exact ⟨aw, ea, heq, rfl, rfl⟩
      · cases h

private theorem decodeNode_inv_shift {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {op w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes op w a b c = some nd)
    (hop : op = 19 ∨ op = 20 ∨ op = 21) :
    ∃ (nw : Nat) (ea : BVExpr w) (eb : BVExpr nw),
      nodes.get? a = some (.bv w ea) ∧ nodes.get? b = some (.bv nw eb) ∧
      ((op = 19 → nd = .bv w (BVExpr.shiftLeft ea eb)) ∧
       (op = 20 → nd = .bv w (BVExpr.shiftRight ea eb)) ∧
       (op = 21 → nd = .bv w (BVExpr.arithShiftRight ea eb))) := by
  rcases hop with rfl | rfl | rfl
  · unfold decodeNode at h
    simp only [show Nat.blt 19 16 = false by rfl, show Nat.blt 19 24 = true by rfl,
      show Nat.blt 19 20 = true by rfl, show Nat.blt 19 18 = false by rfl] at h
    cases ha : nodes.get? a with
    | none => rw [ha] at h; cases h
    | some pa =>
      cases hb : nodes.get? b with
      | none => rw [ha, hb] at h; cases pa <;> cases h
      | some pb =>
        rw [ha, hb] at h
        cases pa with
        | bool _ => cases h
        | bv lw ea =>
          cases pb with
          | bool _ => cases h
          | bv nw eb =>
            dsimp only at h; split at h
            · rename_i hl; subst hl; cases h
              exact ⟨nw, ea, eb, rfl, rfl, fun _ => rfl, fun h => by omega, fun h => by omega⟩
            · cases h
  · unfold decodeNode at h
    simp only [show Nat.blt 20 16 = false by rfl, show Nat.blt 20 24 = true by rfl,
      show Nat.blt 20 20 = false by rfl, show Nat.blt 20 22 = true by rfl] at h
    cases ha : nodes.get? a with
    | none => rw [ha] at h; cases h
    | some pa =>
      cases hb : nodes.get? b with
      | none => rw [ha, hb] at h; cases pa <;> cases h
      | some pb =>
        rw [ha, hb] at h
        cases pa with
        | bool _ => cases h
        | bv lw ea =>
          cases pb with
          | bool _ => cases h
          | bv nw eb =>
            dsimp only at h; split at h
            · rename_i hl; subst hl; cases h
              exact ⟨nw, ea, eb, rfl, rfl, fun h => by omega, fun _ => rfl, fun h => by omega⟩
            · cases h
  · unfold decodeNode at h
    simp only [show Nat.blt 21 16 = false by rfl, show Nat.blt 21 24 = true by rfl,
      show Nat.blt 21 20 = false by rfl, show Nat.blt 21 22 = true by rfl] at h
    cases ha : nodes.get? a with
    | none => rw [ha] at h; cases h
    | some pa =>
      cases hb : nodes.get? b with
      | none => rw [ha, hb] at h; cases pa <;> cases h
      | some pb =>
        rw [ha, hb] at h
        cases pa with
        | bool _ => cases h
        | bv lw ea =>
          cases pb with
          | bool _ => cases h
          | bv nw eb =>
            dsimp only at h; split at h
            · rename_i hl; subst hl; cases h
              exact ⟨nw, ea, eb, rfl, rfl, fun h => by omega, fun h => by omega, fun _ => rfl⟩
            · cases h

private theorem decodeNode_inv_eq {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 22 w a b c = some nd) :
    ∃ (lw : Nat) (lhs rhs : BVExpr lw),
      nodes.get? a = some (.bv lw lhs) ∧ nodes.get? b = some (.bv lw rhs) ∧
      nd = .bool (.literal (.bin lhs .eq rhs)) := by
  unfold decodeNode at h
  simp only [show Nat.blt 22 16 = false by rfl, show Nat.blt 22 24 = true by rfl,
    show Nat.blt 22 20 = false by rfl, show Nat.blt 22 22 = false by rfl] at h
  exact mkPredBin_inv h

private theorem decodeNode_inv_ult {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 23 w a b c = some nd) :
    ∃ (lw : Nat) (lhs rhs : BVExpr lw),
      nodes.get? a = some (.bv lw lhs) ∧ nodes.get? b = some (.bv lw rhs) ∧
      nd = .bool (.literal (.bin lhs .ult rhs)) := by
  unfold decodeNode at h
  simp only [show Nat.blt 23 16 = false by rfl, show Nat.blt 23 24 = true by rfl,
    show Nat.blt 23 20 = false by rfl, show Nat.blt 23 22 = false by rfl] at h
  exact mkPredBin_inv h

private theorem decodeNode_inv_gate {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {op w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes op w a b c = some nd)
    (hop : op = 27 ∨ op = 28 ∨ op = 29 ∨ op = 30) :
    ∃ (lhs rhs : BVLogicalExpr),
      nodes.get? a = some (.bool lhs) ∧ nodes.get? b = some (.bool rhs) ∧
      ((op = 27 → nd = .bool (.gate .and lhs rhs)) ∧
       (op = 28 → nd = .bool (.gate .xor lhs rhs)) ∧
       (op = 29 → nd = .bool (.gate .beq lhs rhs)) ∧
       (op = 30 → nd = .bool (.gate .or lhs rhs))) := by
  rcases hop with rfl | rfl | rfl | rfl
  · unfold decodeNode at h
    simp only [show Nat.blt 27 16 = false by rfl, show Nat.blt 27 24 = false by rfl,
      show Nat.blt 27 28 = true by rfl, show Nat.blt 27 26 = false by rfl] at h
    obtain ⟨ea, eb, ha, hb, rfl⟩ := mkGateNode_inv h
    exact ⟨ea, eb, ha, hb, fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · unfold decodeNode at h
    simp only [show Nat.blt 28 16 = false by rfl, show Nat.blt 28 24 = false by rfl,
      show Nat.blt 28 28 = false by rfl, show Nat.blt 28 30 = true by rfl] at h
    obtain ⟨ea, eb, ha, hb, rfl⟩ := mkGateNode_inv h
    exact ⟨ea, eb, ha, hb, fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega⟩
  · unfold decodeNode at h
    simp only [show Nat.blt 29 16 = false by rfl, show Nat.blt 29 24 = false by rfl,
      show Nat.blt 29 28 = false by rfl, show Nat.blt 29 30 = true by rfl] at h
    obtain ⟨ea, eb, ha, hb, rfl⟩ := mkGateNode_inv h
    exact ⟨ea, eb, ha, hb, fun h => by omega, fun h => by omega, fun _ => rfl, fun h => by omega⟩
  · unfold decodeNode at h
    simp only [show Nat.blt 30 16 = false by rfl, show Nat.blt 30 24 = false by rfl,
      show Nat.blt 30 28 = false by rfl, show Nat.blt 30 30 = false by rfl] at h
    obtain ⟨ea, eb, ha, hb, rfl⟩ := mkGateNode_inv h
    exact ⟨ea, eb, ha, hb, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩

private theorem decodeNode_inv_getLsbD {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 24 w a b c = some nd) :
    ∃ (aw : Nat) (ea : BVExpr aw),
      nodes.get? a = some (.bv aw ea) ∧ nd = .bool (.literal (.getLsbD ea b)) := by
  unfold decodeNode at h
  simp only [show Nat.blt 24 16 = false by rfl, show Nat.blt 24 24 = false by rfl,
    show Nat.blt 24 28 = true by rfl, show Nat.blt 24 26 = true by rfl] at h
  cases hw1 : Nat.beq w 1 with
  | false => rw [hw1] at h; cases h
  | true =>
    rw [hw1] at h; dsimp only at h
    cases ha : nodes.get? a with
    | none => rw [ha] at h; cases h
    | some pa =>
      rw [ha] at h
      cases pa with
      | bool _ => cases h
      | bv aw ea => cases h; exact ⟨aw, ea, rfl, rfl⟩

private theorem decodeNode_inv_bconst {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 25 w a b c = some nd) :
    a < 2 ∧ nd = .bool (.const (Nat.beq a 1)) := by
  unfold decodeNode at h
  simp only [show Nat.blt 25 16 = false by rfl, show Nat.blt 25 24 = false by rfl,
    show Nat.blt 25 28 = true by rfl, show Nat.blt 25 26 = true by rfl] at h
  cases hc2 : (Nat.beq w 1 && Nat.blt a 2) with
  | false => rw [hc2] at h; cases h
  | true =>
    rw [hc2] at h; cases h
    exact ⟨Nat.blt_eq.mp (Bool.and_eq_true _ _ |>.mp hc2).2, rfl⟩

private theorem decodeNode_inv_bnot {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 26 w a b c = some nd) :
    ∃ ea : BVLogicalExpr, nodes.get? a = some (.bool ea) ∧ nd = .bool (.not ea) := by
  unfold decodeNode at h
  simp only [show Nat.blt 26 16 = false by rfl, show Nat.blt 26 24 = false by rfl,
    show Nat.blt 26 28 = true by rfl, show Nat.blt 26 26 = false by rfl] at h
  cases hw1 : Nat.beq w 1 with
  | false => rw [hw1] at h; cases h
  | true =>
    rw [hw1] at h; dsimp only at h
    cases ha : nodes.get? a with
    | none => rw [ha] at h; cases h
    | some pa =>
      rw [ha] at h
      cases pa with
      | bv _ _ => cases h
      | bool ea => cases h; exact ⟨ea, rfl, rfl⟩

private theorem decodeNode_inv_ite {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 31 w a b c = some nd) :
    ∃ ea eb ec : BVLogicalExpr,
      nodes.get? a = some (.bool ea) ∧ nodes.get? b = some (.bool eb) ∧
      nodes.get? c = some (.bool ec) ∧ nd = .bool (.ite ea eb ec) := by
  unfold decodeNode at h
  simp only [show Nat.blt 31 16 = false by rfl, show Nat.blt 31 24 = false by rfl,
    show Nat.blt 31 28 = false by rfl, show Nat.blt 31 30 = false by rfl] at h
  cases hw1 : Nat.beq w 1 with
  | false => rw [hw1] at h; cases h
  | true =>
    rw [hw1] at h; dsimp only at h
    cases ha : nodes.get? a with
    | none => rw [ha] at h; cases h
    | some pa =>
      cases hb : nodes.get? b with
      | none => rw [ha, hb] at h; cases pa <;> cases h
      | some pb =>
        cases hc : nodes.get? c with
        | none => rw [ha, hb, hc] at h; cases pa <;> cases pb <;> cases h
        | some pc =>
          rw [ha, hb, hc] at h
          cases pa with
          | bv _ _ => cases h
          | bool ea =>
            cases pb with
            | bv _ _ => cases h
            | bool eb =>
              cases pc with
              | bv _ _ => cases h
              | bool ec => cases h; exact ⟨ea, eb, ec, rfl, rfl, rfl, rfl⟩

/-! ## 3. Split WP Proofs: `ev_node_bv_wp`, `ev_node_bool_wp`, & `ev_node_val_wp` -/

private theorem bv_op_eq {bs : List UInt8} {idx k : Nat}
    (h : BitVec.ofNat 32 (u32At bs idx) = BitVec.ofNat 32 k) (hk : k < 2 ^ 32 := by omega) :
    u32At bs idx = k := by
  have h1 := congrArg BitVec.toNat h
  rw [bv32_u32At_n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at h1; exact h1

private theorem nd_idx_base {ndOff : BitVec 64} {i : BitVec 32} {nw0 : Nat}
    (hndOff : ndOff.toNat = nw0) (hfit : nw0 + 5 * i.toNat + 5 < 2 ^ 40) :
    (ndOff + BitVec.setWidth 64 i * 5).toNat = nw0 + 5 * i.toNat ∧
    (ndOff + BitVec.setWidth 64 i * 5 + 1).toNat = nw0 + 5 * i.toNat + 1 ∧
    (ndOff + BitVec.setWidth 64 i * 5 + 2).toNat = nw0 + 5 * i.toNat + 2 ∧
    (ndOff + BitVec.setWidth 64 i * 5 + 3).toNat = nw0 + 5 * i.toNat + 3 ∧
    (ndOff + BitVec.setWidth 64 i * 5 + 4).toNat = nw0 + 5 * i.toNat + 4 := by
  have hmul5 : (BitVec.setWidth 64 i * (5 : BitVec 64)).toNat = 5 * i.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : i.toNat < 2 ^ 64)]
    change (i.toNat * 5) % 2 ^ 64 = _; omega
  have h0 : (ndOff + BitVec.setWidth 64 i * 5).toNat = nw0 + 5 * i.toNat := by
    rw [BitVec.toNat_add, hndOff, hmul5]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · rw [BitVec.toNat_add, h0]; change (nw0 + 5 * i.toNat + 1) % 2 ^ 64 = _; omega
  · rw [BitVec.toNat_add, h0]; change (nw0 + 5 * i.toNat + 2) % 2 ^ 64 = _; omega
  · rw [BitVec.toNat_add, h0]; change (nw0 + 5 * i.toNat + 3) % 2 ^ 64 = _; omega
  · rw [BitVec.toNat_add, h0]; change (nw0 + 5 * i.toNat + 4) % 2 ^ 64 = _; omega

private theorem nd_idx_u32_add1 {ndOff : BitVec 64} {bs : List UInt8} {nw0 k : Nat}
    (hndOff : ndOff.toNat = nw0) (hfit : nw0 + 5 * u32At bs k + 1 < 2 ^ 40) :
    (ndOff + BitVec.setWidth 64 (BitVec.ofNat 32 (u32At bs k)) * 5 + 1).toNat =
      nw0 + 5 * u32At bs k + 1 := by
  have hk := bv32_u32At_n bs k
  rw [BitVec.toNat_add, BitVec.toNat_add, hndOff, BitVec.toNat_mul, BitVec.toNat_setWidth, hk]
  change ((nw0 + (u32At bs k % 2 ^ 64 * 5) % 2 ^ 64) % 2 ^ 64 + 1) % 2 ^ 64 = _; omega

private theorem bv_const_nw {w : Nat} (hw : w ≤ 64) :
    ((BitVec.setWidth 64 (BitVec.ofNat 32 w) + 31) >>> OfNat.ofNat 5 : BitVec 64).toNat =
      (w + 31) / 32 := by
  change ((BitVec.setWidth 64 (BitVec.ofNat 32 w) + 31) >>> (5 : Nat) : BitVec 64).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : w < 2 ^ 32), Nat.shiftRight_eq_div_pow]
  change ((w % 2 ^ 64 + 31) % 2 ^ 64) / 32 = _; omega

private theorem bv_shift_bound {w : Nat} {v : BitVec 64} (hw32 : w < 2 ^ 32)
    (h : w % 2 ^ 32 % 2 ^ 64 ≤ v.toNat) : w ≤ v.toNat := by
  rw [Nat.mod_eq_of_lt hw32, Nat.mod_eq_of_lt (by omega : w < 2 ^ 64)] at h; exact h

private theorem bv_shift_nbound {w : Nat} {v : BitVec 64} (hw32 : w < 2 ^ 32)
    (h : ¬ (w % 2 ^ 32 % 2 ^ 64 ≤ v.toNat)) : ¬ (w ≤ v.toNat) := by
  rw [Nat.mod_eq_of_lt hw32, Nat.mod_eq_of_lt (by omega : w < 2 ^ 64)] at h; exact h

private theorem bv_rep_sh_contra {k : BitVec 32} {aw w : Nat} (hw : w ≤ 64) (haw : aw ≤ 64)
    (hka : k.toNat * aw < w)
    (hc : ¬ ((k.toNat % 2 ^ 64 * (aw % 2 ^ 32 % 2 ^ 64)) % 2 ^ 64 < w % 2 ^ 32 % 2 ^ 64)) :
    False := by
  rw [Nat.mod_eq_of_lt (by omega : k.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : aw < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : aw < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k.toNat * aw < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : w < 2 ^ 32), Nat.mod_eq_of_lt (by omega : w < 2 ^ 64)] at hc
  omega

private theorem bv_u32_mod_le {x : Nat} (c : Nat) (hx : x < 2 ^ 32) (hc : c < 2 ^ 32 := by omega)
    (h : (BitVec.ofNat 32 c).toNat ≤ x % 2 ^ 32) : c ≤ x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hx] at h; exact h

private theorem bv_u32_mod_nle {x : Nat} (c : Nat) (hx : x < 2 ^ 32) (hc : c < 2 ^ 32 := by omega)
    (h : ¬ ((BitVec.ofNat 32 c).toNat ≤ x % 2 ^ 32)) : ¬ (c ≤ x) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hx] at h; exact h

private theorem bv_u32_mod_hi {x : Nat} (c : Nat) (hx : x < 2 ^ 32) (hc : c < 2 ^ 32 := by omega)
    (h : x % 2 ^ 32 ≤ (BitVec.ofNat 32 c).toNat) : x ≤ c := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hx] at h; exact h

private theorem bv_u32_mod_gt0 {x : Nat} (hx : x < 2 ^ 32)
    (h : (BitVec.ofNat 32 0).toNat < x % 2 ^ 32) : 0 < x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at h; omega

private theorem bv_u32_mod_eq0 {x : Nat} (hx : x < 2 ^ 32)
    (h : ¬ ((BitVec.ofNat 32 0).toNat < x % 2 ^ 32)) : x = 0 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at h; omega

private theorem bv_const_le_of_hc {w c : Nat} (hw : w ≤ 64) (hc64 : c < 2 ^ 64)
    (h : (BitVec.ofNat 64 c).toNat ≤
      ((BitVec.setWidth 64 (BitVec.ofNat 32 w) + 31) >>> OfNat.ofNat 5 : BitVec 64).toNat) :
    c ≤ (w + 31) / 32 := by
  rw [bv_const_nw hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64] at h; exact h

private theorem bv_const_nle_of_hc {w c : Nat} (hw : w ≤ 64) (hc64 : c < 2 ^ 64)
    (h : ¬ ((BitVec.ofNat 64 c).toNat ≤
      ((BitVec.setWidth 64 (BitVec.ofNat 32 w) + 31) >>> OfNat.ofNat 5 : BitVec 64).toNat)) :
    ¬ (c ≤ (w + 31) / 32) := by
  rw [bv_const_nw hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64] at h; exact h

private theorem bv_cw_idx0 {cwOff : BitVec 64} {nv a : Nat}
    (hcw : cwOff.toNat = cwordsOff nv) (ha32 : a < 2 ^ 32) (hfit : cwordsOff nv + a < 2 ^ 40) :
    (cwOff + BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat = cwordsOff nv + a := by
  rw [BitVec.toNat_add, hcw, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha32]
  change (cwordsOff nv + a % 2 ^ 64) % 2 ^ 64 = _; omega

private theorem bv_cw_idx1 {cwOff : BitVec 64} {nv a : Nat}
    (hcw : cwOff.toNat = cwordsOff nv) (ha32 : a < 2 ^ 32)
    (hfit : cwordsOff nv + a + 1 < 2 ^ 40) :
    (cwOff + BitVec.setWidth 64 (BitVec.ofNat 32 a) + 1).toNat = cwordsOff nv + a + 1 := by
  rw [BitVec.toNat_add, bv_cw_idx0 hcw ha32 (by omega)]
  change (cwordsOff nv + a + 1) % 2 ^ 64 = _; omega

private theorem bv_rep_sh_eq {k : BitVec 32} {aw w : Nat} (hw : w ≤ 64) (haw : aw ≤ 64)
    (hka : k.toNat * aw < w) :
    (BitVec.setWidth 64 k * BitVec.setWidth 64 (BitVec.ofNat 32 aw)).toNat = k.toNat * aw ∧
    (BitVec.setWidth 64 k * BitVec.setWidth 64 (BitVec.ofNat 32 aw)).toNat % 64 = k.toNat * aw := by
  have heq : (BitVec.setWidth 64 k * BitVec.setWidth 64 (BitVec.ofNat 32 aw)).toNat =
      k.toNat * aw := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : aw < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : aw < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨heq, by rw [heq, Nat.mod_eq_of_lt (by omega)]⟩

private theorem bv_var_eval_eq {bs : List UInt8} {varVals : List (BitVec 64)} {a w : Nat}
    (hcons : VarValsConsistent bs varVals) (ha : a < u32At bs 2) (hw64 : w ≤ 64)
    (hvw : u32At bs (8 + 2 * a + 1) = w) :
    varVals.getD a 0#64 &&& mask64 w =
      BitVec.ofNat 64
        ((BVExpr.var (w := w) (u32At bs (8 + 2 * a))).eval (mkAssignment bs varVals)).toNat := by
  have hm_v : varVals.getD a 0#64 &&& mask64 w = varVals.getD a 0#64 := by
    rw [← hvw]; exact hcons.2.1 a ha
  have hv_eq : (BVExpr.var (w := w) (u32At bs (8 + 2 * a))).eval (mkAssignment bs varVals) =
      BitVec.ofNat w (varVals.getD a 0#64).toNat := by
    rw [← hvw]; exact mkAssignment_eval_var hcons ha
  rw [hm_v, hv_eq]; apply BitVec.eq_of_toNat_eq
  have hltw : (varVals.getD a 0#64).toNat < 2 ^ w := by
    rw [← hm_v, toNat_and_mask64 hw64]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlt64 := Nat.lt_of_lt_of_le hltw (Nat.pow_le_pow_right (by decide) hw64)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltw, Nat.mod_eq_of_lt hlt64]

private structure EvBvCtx (progPtr cwOff ndOff varValsPtr valsPtr : BitVec 64) (i : BitVec 32)
    (mem : Mem 64) (progBs : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
    (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (varVals vals : List (BitVec 64))
    (R : Mem 64 → Prop) (nd : ProgNode) : Prop where
  hm : (bytes progPtr progBs ⋆ array (t := i64) varValsPtr varVals ⋆
    array (t := i64) valsPtr vals ⋆ R) mem
  hv64 : ValidBvp1W64 progBs
  hp : ParsedBVP1 progBs vars cwords nodes prog
  hc : VarValsConsistent progBs varVals
  hpf : progBs.length < 2 ^ 40
  hcw : cwOff.toNat = cwordsOff (u32At progBs 2)
  hnd : ndOff.toNat = nodesOff (u32At progBs 2) (u32At progBs 4)
  hvl : vals.length = u32At progBs 3
  hilt : i.toNat < u32At progBs 3
  hltEq : u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat) < opEq
  hpr : ∀ j < i.toNat, NodeValOk nodes (mkAssignment progBs varVals) vals j
  htot : 4 * (8 + 2 * u32At progBs 2 + u32At progBs 4 + 5 * u32At progBs 3) = progBs.length
  hvn : validNodeAt progBs (u32At progBs 2) (u32At progBs 4) i.toNat = true
  hw64 : u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat + 1) ≤ 64
  hget : nodes.get? i.toNat = some nd
  hdec : decodeNode vars cwords nodes
    (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat))
    (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat + 1))
    (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat + 2))
    (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat + 3))
    (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat + 4)) = some nd

private structure EvBoolCtx (progPtr ndOff valsPtr : BitVec 64) (i : BitVec 32)
    (mem : Mem 64) (progBs : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
    (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (varVals vals : List (BitVec 64))
    (R : Mem 64 → Prop) (nd : ProgNode) : Prop where
  hm : (bytes progPtr progBs ⋆ array (t := i64) valsPtr vals ⋆ R) mem
  hv64 : ValidBvp1W64 progBs
  hp : ParsedBVP1 progBs vars cwords nodes prog
  hc : VarValsConsistent progBs varVals
  hpf : progBs.length < 2 ^ 40
  hnd : ndOff.toNat = nodesOff (u32At progBs 2) (u32At progBs 4)
  hvl : vals.length = u32At progBs 3
  hilt : i.toNat < u32At progBs 3
  hgeEq : opEq ≤ u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat)
  hpr : ∀ j < i.toNat, NodeValOk nodes (mkAssignment progBs varVals) vals j
  htot : 4 * (8 + 2 * u32At progBs 2 + u32At progBs 4 + 5 * u32At progBs 3) = progBs.length
  hvn : validNodeAt progBs (u32At progBs 2) (u32At progBs 4) i.toNat = true
  hget : nodes.get? i.toNat = some nd
  hdec : decodeNode vars cwords nodes
    (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat))
    (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat + 1))
    (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat + 2))
    (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat + 3))
    (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat + 4)) = some nd

set_option maxHeartbeats 600000 in
public theorem ev_node_bv_wp (Γ : Env)
    (hRd : Γ.Has "ev_rd32" evRd32Spec) (hMask : Γ.Has "ev_mask64" evMask64Spec)
    (hBin : Γ.Has "ev_bv_bin" evBvBinSpec) (hUn : Γ.Has "ev_bv_un" evBvUnSpec)
    (hAshr : Γ.Has "ev_ashr64" evAshr64Spec) :
    ∀ xs m Q X, evNodeBvSpec xs m Q X → Func.wp Γ ev_node_bv_body xs m Q X := by
  rintro ⟨progPtr, cwOff, ndOff, varValsPtr, valsPtr, i, ⟨⟩⟩ mem Q X
    ⟨progBs, vars, cwords, nodes, prog, varVals, vals, R,
      hm, hv64, hp, hc0, hpf, hcw, hnd, hvl, hilt, hltEq, hpr, hQ⟩
  unfold Func.wp ev_node_bv_body
  let nv := u32At progBs 2; let nn := u32At progBs 3; let nc := u32At progBs 4
  let nw0 := nodesOff nv nc; let baseN := nw0 + 5 * i.toNat; let env := mkAssignment progBs varVals
  have htot := hv64.valid.total_len; have hvn := hv64.valid.nodes_ok i.toNat hilt
  have hw64 : u32At progBs (baseN + 1) ≤ 64 := hv64.nodes_le64 i.toNat hilt hltEq
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step i.toNat hilt
  have ⟨hb0, hb1, hb2, hb3, _⟩ := nd_idx_base (i := i) hnd (by unfold nodesOff; omega)
  let F := array (t := i64) varValsPtr varVals ⋆ array (t := i64) valsPtr vals ⋆ R
  have hmF : (bytes progPtr progBs ⋆ F) mem := by dsimp only [F]; framecalc
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X ⟨progBs, F, hmF,
      (by simp only [Arg.val]; rw [hb0]; unfold nodesOff; omega), by omega, ?_⟩)
    simp only [Arg.val, hb0]; sym => fsteps_nogrp; ftactic =>
    refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X ⟨progBs, F, hmF,
      (by simp only [Arg.val]; rw [hb1]; unfold nodesOff; omega), by omega, ?_⟩)
    simp only [Arg.val, hb1]; sym => fsteps_nogrp; ftactic =>
    refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X ⟨progBs, F, hmF,
      (by simp only [Arg.val]; rw [hb2]; unfold nodesOff; omega), by omega, ?_⟩)
    simp only [Arg.val, hb2]; sym => fsteps_nogrp; ftactic =>
    refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X ⟨progBs, F, hmF,
      (by simp only [Arg.val]; rw [hb3]; unfold nodesOff; omega), by omega, ?_⟩)
    simp only [Arg.val, hb3]
    let op := u32At progBs baseN; let w := u32At progBs (baseN + 1)
    let a := u32At progBs (baseN + 2); let b := u32At progBs (baseN + 3)
    have hop_lt32 : op < 2 ^ 32 := by simpa [u32Bound] using u32At_lt progBs baseN
    have hw_lt32 : w < 2 ^ 32 := by simpa [u32Bound] using u32At_lt progBs (baseN + 1)
    have ha_lt32 : a < 2 ^ 32 := by simpa [u32Bound] using u32At_lt progBs (baseN + 2)
    have hb_lt32 : b < 2 ^ 32 := by simpa [u32Bound] using u32At_lt progBs (baseN + 3)
    have hop_n := bv32_u32At_n progBs baseN; have hw_n := bv32_u32At_n progBs (baseN + 1)
    have ha_n := bv32_u32At_n progBs (baseN + 2); have hb_n := bv32_u32At_n progBs (baseN + 3)
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_of_spec _ _ (hMask (BitVec.ofNat 32 w, ()) mem _ X ?_)
      dsimp only [evMask64Spec]; rw [hw_n]
      have hBox : EvBvCtx progPtr cwOff ndOff varValsPtr valsPtr i mem progBs vars cwords
          nodes prog varVals vals R nd :=
        ⟨hm, hv64, hp, hc0, hpf, hcw, hnd, hvl, hilt, hltEq, hpr, htot, hvn, hw64, hget, hdec⟩
      clear hm hmF hv64 hp hc0 hpf hcw hnd hvl hilt hltEq hpr htot hvn hw64 hget hdec hb0 hb1 hb2
      clear hb3
      sym =>
        fsteps_nogrp
        · ftactic => -- 0: BV_OP_VAR
            rcases hBox with ⟨hm, _, hp, hc0, _, _, _, _, _, _, _, _, hvn, hw64, hget, hdec⟩
            have hop0 : op = 0 := bv_op_eq (by assumption)
            have ha_lt : a < nv := validNodeAt_var hvn hop0
            have hlt_v : a < varVals.length := by rw [hc0.1]; exact ha_lt
            have hlt_v32 : (BitVec.ofNat 32 a).toNat < varVals.length := by rwa [ha_n]
            rw [show u32At progBs baseN = 0 from hop0] at hdec
            obtain ⟨ve, hvg, hvw, rfl⟩ := decodeNode_inv_var hdec
            have hveq := hp.vars_get a ha_lt; rw [hvg, Option.some.injEq] at hveq; subst hveq
            sym => fsteps; tactic =>
              (try apply hQ); rw [hget]; dsimp only
              (first | rw [vals_getElem_bv32_eq_getD hlt_v ha_lt32]
                     | rw [vals_getElem_mod_eq_getD hlt_v ha_lt32])
              exact bv_var_eval_eq hc0 ha_lt hw64 hvw
        · ftactic => -- 1: BV_OP_CONST
            rcases hBox with ⟨hm, _, hp, _, hpf, hcw, _, _, _, _, _, htot, hvn, hw64,
              hget, hdec⟩
            have hop1 : op = 1 := bv_op_eq (by assumption)
            rw [show u32At progBs baseN = 1 from hop1] at hdec
            obtain ⟨val, hread, rfl⟩ := decodeNode_inv_const hdec
            have ha_bnd : (w + 31) / 32 > 0 → a + (w + 31) / 32 ≤ nc :=
              validNodeAt_const hvn hop1
            have hval_eq := readConstNatAux_val hp.cwords_get hw64 ha_bnd hread
            refine wp_join_state (ts := [i64]) (fun v0 : BitVec 64 => (v0, ()))
              (fun v0 m0 => mem = m0 ∧ v0 = if (w + 31) / 32 ≥ 1 then
                (BitVec.ofNat 32 (u32At progBs (cwordsOff nv + a))).setWidth 64 else 0#64) ?_ ?_
            · intro _J0 v0 m0 ⟨rfl, hv0⟩
              refine wp_join_state (ts := [i64]) (fun v1 : BitVec 64 => (v1, ()))
                (fun v1 m1 => mem = m1 ∧ v1 = if (w + 31) / 32 ≥ 2 then
                  v0 ||| ((BitVec.ofNat 32 (u32At progBs (cwordsOff nv + a + 1))).setWidth 64
                    <<< (32 : Nat)) else v0) ?_ ?_
              · intro _J1 v1 m1 ⟨rfl, hv1⟩; sym => fsteps; tactic =>
                  (try apply hQ); rw [hget]; dsimp only [BVExpr.eval]; rw [hv1, hv0]
                  exact hval_eq
              · intro J1 hJ1; sym =>
                fsteps_nogrp
                · ftactic =>
                    have hnw2 : 2 ≤ (w + 31) / 32 := bv_const_le_of_hc (c := 2) hw64 (by omega) hc
                    have ha1 : a + 1 < nc := by have := ha_bnd (by omega); omega
                    have hidx1 := bv_cw_idx1 hcw ha_lt32 (by unfold cwordsOff at *; omega)
                    refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X ⟨progBs, F,
                      by dsimp only [F]; framecalc,
                      (by simp only [Arg.val]; rw [hidx1]; unfold cwordsOff at *; omega),
                      by omega, ?_⟩)
                    simp only [Arg.val]; sym => fsteps; tactic =>
                      simp only [hnw2, ↓reduceIte, true_and]; rw [hidx1]
                · ftactic =>
                    have hnw2 : ¬ (2 ≤ (w + 31) / 32) :=
                      bv_const_nle_of_hc (c := 2) hw64 (by omega) hc
                    sym => fsteps; tactic => simp [hnw2]
            · intro J0 hJ0; sym =>
              fsteps_nogrp
              · ftactic =>
                  have hnw1 : 1 ≤ (w + 31) / 32 := bv_const_le_of_hc (c := 1) hw64 (by omega) hc
                  have ha0 : a < nc := by have := ha_bnd (by omega); omega
                  have hidx0 := bv_cw_idx0 hcw ha_lt32 (by unfold cwordsOff at *; omega)
                  refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X ⟨progBs, F,
                    by dsimp only [F]; framecalc,
                    (by simp only [Arg.val]; rw [hidx0]; unfold cwordsOff at *; omega),
                    by omega, ?_⟩)
                  simp only [Arg.val]; sym => fsteps; tactic =>
                    simp only [hnw1, ↓reduceIte, true_and]; rw [hidx0]
              · ftactic =>
                  have hnw1 : ¬ (1 ≤ (w + 31) / 32) :=
                    bv_const_nle_of_hc (c := 1) hw64 (by omega) hc
                  sym => fsteps; tactic => simp [hnw1]
        · ftactic => -- 2a: BV_OP_EXTRACT (a >= 64)
            rcases hBox with ⟨_, hv64, hp, _, _, _, _, _, hilt, _, _, _, hvn, hw64, hget, hdec⟩
            have hop2 : op = 2 := bv_op_eq (by assumption)
            rw [show u32At progBs baseN = 2 from hop2] at hdec
            obtain ⟨bw, eb, hbg, rfl⟩ := decodeNode_inv_extract hdec
            have hb_lt : b < i.toNat := validNodeAt_extract hvn hop2
            have ⟨hbw64, _⟩ := child_bv_width_le64 hv64 hp
              (by change b < u32At progBs 3; omega) hbg
            have ha64 := bv_u32_mod_le 64 ha_lt32 (by omega) hc
            (try apply hQ); rw [hget]; dsimp only [BVExpr.eval]
            simpa [ha64] using bv64_extract_eq (start := a) hbw64 hw64 (eb.eval env)
        · ftactic => -- 2b: BV_OP_EXTRACT (a < 64)
            rcases hBox with ⟨hm, hv64, hp, _, _, _, _, hvl, hilt, _, hpr, _, hvn, hw64,
              hget, hdec⟩
            have hop2 : op = 2 := bv_op_eq (by assumption)
            rw [show u32At progBs baseN = 2 from hop2] at hdec
            obtain ⟨bw, eb, hbg, rfl⟩ := decodeNode_inv_extract hdec
            have hb_lt : b < i.toNat := validNodeAt_extract hvn hop2
            have hb_len : b < vals.length := (by omega)
            have hb_bv : (BitVec.ofNat 32 b).toNat < vals.length := by rwa [hb_n]
            have ⟨hbw64, _⟩ := child_bv_width_le64 hv64 hp
              (by change b < u32At progBs 3; omega) hbg
            have hvb := nodeValOk_bv (hpr b hb_lt) hbg
            have ha64 := bv_u32_mod_nle 64 ha_lt32 (by omega) hc
            sym => fsteps; tactic =>
              have ha_mod : (BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat % 64 = a := by
                rw [BitVec.toNat_setWidth, ha_n, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              (try apply hQ); rw [hget]; dsimp only [BVExpr.eval]
              (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32, hvb]
                     | rw [vals_getElem_mod_eq_getD hb_len hb_lt32, hvb])
              rw [ha_mod]
              simpa [ha64] using bv64_extract_eq (start := a) hbw64 hw64 (eb.eval env)
        · ftactic => -- 3..9: BV_OP_AND .. BV_OP_UMOD
            rcases hBox with ⟨hm, _, _, _, _, _, _, hvl, hilt, _, hpr, _, hvn, hw64, hget, hdec⟩
            have hop_lo : 3 ≤ op := by dsimp only [op, baseN, nw0, nv, nc] at hop_lt32 ⊢; bv_omega
            have hop_hi := bv_u32_mod_hi 9 hop_lt32 (by omega) hc
            have hab_lt : a < i.toNat ∧ b < i.toNat := validNodeAt_bv_bin hvn hop_lo hop_hi
            have ha_len : a < vals.length := (by omega); have hb_len : b < vals.length := by omega
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := (by rwa [ha_n])
            have hb_bv : (BitVec.ofNat 32 b).toNat < vals.length := by rwa [hb_n]
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_of_spec _ _ (hBin (BitVec.ofNat 32 op, BitVec.ofNat 32 w,
                _, _, ()) mem _ X ?_)
              refine ⟨by rwa [hw_n], by unfold opAnd; rw [hop_n]; omega,
                by unfold opUmod; rw [hop_n]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              all_goals
                intro he; rw [hop_n] at he; rw [show u32At progBs baseN = _ from he] at hdec
                unfold decodeNode at hdec; dsimp only at hdec
                obtain ⟨lhs, rhs, hag, hbg, rfl⟩ := mkBvBin_inv hdec
                have hva := nodeValOk_bv (hpr a hab_lt.1) hag
                have hvb := nodeValOk_bv (hpr b hab_lt.2) hbg
                apply hQ; rw [hget]; dsimp only [BVExpr.eval, BVBinOp.eval]; rw [hw_n]
                (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32]
                       | rw [vals_getElem_mod_eq_getD ha_len ha_lt32])
                (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32]
                       | rw [vals_getElem_mod_eq_getD hb_len hb_lt32])
                rw [hva, hvb]; have hbin := bv64_bin_eq hw64 (lhs.eval env) (rhs.eval env)
                first
                  | exact hbin.1 | exact hbin.2.1 | exact hbin.2.2.1 | exact hbin.2.2.2.1
                  | exact hbin.2.2.2.2.1 | exact hbin.2.2.2.2.2.1 | exact hbin.2.2.2.2.2.2
        · ftactic => -- 10..16: BV_OP_NOT .. BV_OP_CPOP
            rcases hBox with ⟨hm, _, _, _, _, _, _, hvl, hilt, _, hpr, _, hvn, hw64, hget, hdec⟩
            have hop_lo : 10 ≤ op := by dsimp only [op, baseN, nw0, nv, nc] at hop_lt32 ⊢; bv_omega
            have hop_hi := bv_u32_mod_hi 16 hop_lt32 (by omega) hc
            have ha_lt : a < i.toNat := validNodeAt_bv_un hvn hop_lo hop_hi
            have ha_len : a < vals.length := (by omega)
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := by rwa [ha_n]
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_of_spec _ _ (hUn (BitVec.ofNat 32 op, BitVec.ofNat 32 w,
                _, BitVec.ofNat 32 b, ()) mem _ X ?_)
              refine ⟨by rwa [hw_n], by unfold opNot; rw [hop_n]; omega,
                by unfold opCpop; rw [hop_n]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              all_goals
                intro he; rw [hop_n] at he; rw [show u32At progBs baseN = _ from he] at hdec
                unfold decodeNode at hdec; dsimp only at hdec
                obtain ⟨ea, hag, rfl⟩ := mkBvUn_inv hdec; have hva := nodeValOk_bv (hpr a ha_lt) hag
                apply hQ; rw [hget]; dsimp only [BVExpr.eval, BVUnOp.eval]; rw [hw_n]
                (try rw [hb_n]); (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32]
                                        | rw [vals_getElem_mod_eq_getD ha_len ha_lt32])
                rw [hva]; first
                  | exact bv64_not_eq hw64 (ea.eval env) | exact evRotl64_eq hw64 (ea.eval env) b
                  | exact evRotr64_eq hw64 (ea.eval env) b | exact evAshr64_eq hw64 (ea.eval env) b
                  | exact evRev64_eq hw64 (ea.eval env) | exact evClz64_eq hw64 (ea.eval env)
                  | exact evCpop64_eq hw64 (ea.eval env)
        · ftactic => -- 17: BV_OP_APPEND
            rcases hBox with ⟨hm, hv64, hp, _, hpf, _, hnd, hvl, hilt, _, hpr, htot, hvn, hw64,
              hget, hdec⟩
            have hop17 : op = 17 := bv_op_eq (by assumption)
            have hab_lt : a < i.toNat ∧ b < i.toNat := validNodeAt_append hvn hop17
            have ha_len : a < vals.length := (by omega); have hb_len : b < vals.length := by omega
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := (by rwa [ha_n])
            have hb_bv : (BitVec.ofNat 32 b).toNat < vals.length := by rwa [hb_n]
            rw [show u32At progBs baseN = 17 from hop17] at hdec
            obtain ⟨lw, rw_, ea, eb, hweq, hag, hbg, rfl⟩ := decodeNode_inv_append hdec
            have ⟨_, hrw_eq⟩ := child_bv_width_le64 hv64 hp
              (by change b < u32At progBs 3; omega) hbg
            have hva := nodeValOk_bv (hpr a hab_lt.1) hag
            have hvb := nodeValOk_bv (hpr b hab_lt.2) hbg
            have hrb_idx := nd_idx_u32_add1 hnd (k := baseN + 3)
              (by change nw0 + 5 * b + 1 < 2 ^ 40; unfold nw0 nodesOff; omega)
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X ⟨progBs, F,
                by dsimp only [F]; framecalc,
                (by simp only [Arg.val]; rw [hrb_idx]; change 4 * (nw0 + 5 * b + 1) + 4 ≤ _
                    unfold nw0 nodesOff; omega), by omega, ?_⟩)
              simp only [Arg.val]; rw [hrb_idx, hrw_eq]
              have hrw_lt32 : rw_ < 2 ^ 32 := (by omega)
              have hrw_n : (BitVec.ofNat 32 rw_).toNat = rw_ := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrw_lt32]
              sym =>
              fsteps
              · tactic =>
                  have hr64 := bv_u32_mod_le 64 hrw_lt32 (by omega) hc
                  (try apply hQ); rw [hget]; dsimp only [BVExpr.eval]
                  (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32]
                         | rw [vals_getElem_mod_eq_getD hb_len hb_lt32])
                  rw [hvb]
                  simpa [hr64] using bv64_append_eq hweq hw64 (ea.eval env) (eb.eval env)
              · tactic =>
                  have hr64 := bv_u32_mod_nle 64 hrw_lt32 (by omega) hc
                  have hr_mod : (BitVec.setWidth 64 (BitVec.ofNat 32 rw_)).toNat % 64 =
                      rw_ := by
                    rw [BitVec.toNat_setWidth, hrw_n, Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_of_lt (by omega)]
                  (try apply hQ); rw [hget]; dsimp only [BVExpr.eval]
                  (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32]
                         | rw [vals_getElem_mod_eq_getD ha_len ha_lt32])
                  (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32]
                         | rw [vals_getElem_mod_eq_getD hb_len hb_lt32])
                  rw [hva, hvb]; simp only [hr_mod]
                  simpa [hr64] using bv64_append_eq hweq hw64 (ea.eval env) (eb.eval env)
        · ftactic => -- 18: BV_OP_REPLICATE
            rcases hBox with ⟨hm, hv64, hp, _, hpf, _, hnd, hvl, hilt, _, hpr, htot, hvn, hw64,
              hget, hdec⟩
            have hop18 : op = 18 := bv_op_eq (by assumption)
            have ha_lt : a < i.toNat := validNodeAt_replicate hvn hop18
            have ha_len : a < vals.length := (by omega)
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := by rwa [ha_n]
            rw [show u32At progBs baseN = 18 from hop18] at hdec
            obtain ⟨aw, ea, hweq, hag, rfl⟩ := decodeNode_inv_replicate hdec
            have ⟨haw64, haw_eq⟩ := child_bv_width_le64 hv64 hp
              (by change a < u32At progBs 3; omega) hag
            have hva := nodeValOk_bv (hpr a ha_lt) hag
            have hra_idx := nd_idx_u32_add1 hnd (k := baseN + 2)
              (by change nw0 + 5 * a + 1 < 2 ^ 40; unfold nw0 nodesOff; omega)
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X ⟨progBs, F,
                by dsimp only [F]; framecalc,
                (by simp only [Arg.val]; rw [hra_idx]; change 4 * (nw0 + 5 * a + 1) + 4 ≤ _
                    unfold nw0 nodesOff; omega), by omega, ?_⟩)
              simp only [Arg.val]; rw [hra_idx, haw_eq]
              have haw_lt32 : aw < 2 ^ 32 := (by omega)
              have haw_n : (BitVec.ofNat 32 aw).toNat = aw := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haw_lt32]
              refine wp_join_state (ts := [i64]) (fun acc : BitVec 64 => (acc, ()))
                (fun acc mJ => mem = mJ ∧ ∀ j < 64, acc.getLsbD j =
                  if j < w then (ea.eval env).getLsbD (j % aw) else false) ?_ ?_
              · intro _J acc mJ ⟨rfl, hacc⟩
                sym => fsteps; tactic =>
                  (try apply hQ); rw [hget]; dsimp only [BVExpr.eval]
                  exact bv64_replicate_done hw64 hweq (ea.eval env) acc hacc
              · intro Jacc hJacc; sym =>
                fsteps_nogrp
                · ftactic =>
                    have haw_pos := bv_u32_mod_gt0 haw_lt32 hc
                    refine wp_call_of_spec _ _ (hMask (BitVec.ofNat 32 aw, ()) mem _ X ?_)
                    dsimp only [evMask64Spec]; rw [haw_n]
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_loop_inv (ts := [i64, i32])
                        (fun (acc, k, ()) ml => mem = ml ∧ k.toNat ≤ b ∧
                          ∀ j < 64, acc.getLsbD j =
                            if j < k.toNat * aw then (ea.eval env).getLsbD (j % aw)
                            else false)
                        (fun (_, k, ()) _ => b - k.toNat)
                        (fun Jk hJk => ?_) (fun Jk (acc, k, ()) ml hik ihk => ?_)
                      · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ _ => by simp⟩
                      · rcases hik with ⟨rfl, hkle, hacc⟩; sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hklt : k.toNat < b := by
                              rw [Nat.mod_eq_of_lt hb_lt32] at hc; omega
                            have hka_lt : k.toNat * aw < w := by
                              change k.toNat * aw < u32At progBs (baseN + 1)
                              rw [hweq, Nat.mul_comm]
                              exact Nat.mul_lt_mul_of_pos_left hklt haw_pos
                            have ⟨_, hsh_mod⟩ := bv_rep_sh_eq hw64 haw64 hka_lt
                            have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                            refine wp_join_state (ts := [i64])
                              (fun acc' : BitVec 64 => (acc', ()))
                              (fun acc' mJ => mem = mJ ∧ ∀ j < 64, acc'.getLsbD j =
                                if j < (k.toNat + 1) * aw then
                                  (ea.eval env).getLsbD (j % aw) else false) ?_ ?_
                            · intro _J acc' mJ ⟨rfl, hacc'⟩; sym =>
                              fsteps
                              · tactic => rw [hk1]; omega
                              · tactic =>
                                  refine ⟨rfl, by rw [hk1]; omega, ?_⟩; rw [hk1]; exact hacc'
                            · intro Jstep hJstep; sym =>
                              fsteps
                              · tactic =>
                                  refine ⟨rfl, ?_⟩
                                  (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32]
                                         | rw [vals_getElem_mod_eq_getD ha_len ha_lt32])
                                  rw [hva, ofNat64_and_mask64 haw64, hsh_mod]
                                  exact replicate_loop_getLsbD hw64 hweq haw_pos
                                    (ea.eval env) k.toNat acc hkle hacc hklt
                              · tactic => exact (bv_rep_sh_contra hw64 haw64 hka_lt hc).elim
                        · ftactic =>
                            have hkeq : k.toNat = b := by
                              rw [Nat.mod_eq_of_lt hb_lt32] at hc; omega
                            sym => fsteps; tactic =>
                              refine ⟨rfl, fun j hj64 => ?_⟩
                              have := hacc j hj64; rw [hkeq, Nat.mul_comm, ← hweq] at this
                              exact this
                · ftactic =>
                    have haw0 := bv_u32_mod_eq0 haw_lt32 hc
                    have hw0 : w = 0 := by
                      change u32At progBs (baseN + 1) = 0; rw [hweq, haw0, Nat.zero_mul]
                    sym => fsteps; tactic => exact ⟨rfl, fun _ _ => by simp [hw0]⟩
        · ftactic => -- 19: BV_OP_SHL
            rcases hBox with ⟨hm, hv64, hp, _, _, _, _, hvl, hilt, _, hpr, _, hvn, hw64,
              hget, hdec⟩
            have hop19 : op = 19 := bv_op_eq (by assumption)
            have hab_lt : a < i.toNat ∧ b < i.toNat :=
              validNodeAt_shift hvn (by change 19 ≤ op; omega) (by change op ≤ 21; omega)
            have ha_len : a < vals.length := (by omega); have hb_len : b < vals.length := by omega
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := (by rwa [ha_n])
            have hb_bv : (BitVec.ofNat 32 b).toNat < vals.length := by rwa [hb_n]
            rw [show u32At progBs baseN = 19 from hop19] at hdec
            obtain ⟨nw, ea, eb, hag, hbg, h19, _, _⟩ := decodeNode_inv_shift hdec (Or.inl rfl)
            have hnd_eq := h19 rfl; subst hnd_eq
            have ⟨hnw64, _⟩ := child_bv_width_le64 hv64 hp (by change b < u32At progBs 3; omega) hbg
            have hva := nodeValOk_bv (hpr a hab_lt.1) hag
            have hvb := nodeValOk_bv (hpr b hab_lt.2) hbg
            sym =>
            fsteps
            · tactic =>
                (try apply hQ); rw [hget]; dsimp only [BVExpr.eval]
                (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32] at hc
                       | rw [vals_getElem_mod_eq_getD hb_len hb_lt32] at hc)
                rw [hvb] at hc; have hge := bv_shift_bound hw_lt32 hc
                have hsh := bv64_shl_eq hw64 hnw64 (ea.eval env) (eb.eval env)
                rw [ite_eq_left hge] at hsh; exact hsh
            · tactic =>
                (try apply hQ); rw [hget]; dsimp only [BVExpr.eval]
                (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32] at hc
                       | rw [vals_getElem_mod_eq_getD hb_len hb_lt32] at hc)
                rw [hvb] at hc
                have hlt_s : ¬ (w ≤ (BitVec.ofNat 64 (eb.eval env).toNat).toNat) :=
                  bv_shift_nbound hw_lt32 hc
                have hs_mod : (BitVec.ofNat 64 (eb.eval env).toNat).toNat % 64 =
                    (BitVec.ofNat 64 (eb.eval env).toNat).toNat :=
                  Nat.mod_eq_of_lt (by have hw64' : w ≤ 64 := hw64; omega)
                (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32]
                       | rw [vals_getElem_mod_eq_getD ha_len ha_lt32])
                (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32]
                       | rw [vals_getElem_mod_eq_getD hb_len hb_lt32])
                rw [hva, hvb, hs_mod]
                have hsh := bv64_shl_eq hw64 hnw64 (ea.eval env) (eb.eval env)
                rw [ite_eq_right hlt_s] at hsh; exact hsh
        · ftactic => -- 20: BV_OP_USHR
            rcases hBox with ⟨hm, hv64, hp, _, _, _, _, hvl, hilt, _, hpr, _, hvn, hw64,
              hget, hdec⟩
            have hop20 : op = 20 := bv_op_eq (by assumption)
            have hab_lt : a < i.toNat ∧ b < i.toNat :=
              validNodeAt_shift hvn (by change 19 ≤ op; omega) (by change op ≤ 21; omega)
            have ha_len : a < vals.length := (by omega); have hb_len : b < vals.length := by omega
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := (by rwa [ha_n])
            have hb_bv : (BitVec.ofNat 32 b).toNat < vals.length := by rwa [hb_n]
            rw [show u32At progBs baseN = 20 from hop20] at hdec
            obtain ⟨nw, ea, eb, hag, hbg, _, h20, _⟩ :=
              decodeNode_inv_shift hdec (Or.inr (Or.inl rfl))
            have hnd_eq := h20 rfl; subst hnd_eq
            have ⟨hnw64, _⟩ := child_bv_width_le64 hv64 hp (by change b < u32At progBs 3; omega) hbg
            have hva := nodeValOk_bv (hpr a hab_lt.1) hag
            have hvb := nodeValOk_bv (hpr b hab_lt.2) hbg
            sym =>
            fsteps
            · tactic =>
                (try apply hQ); rw [hget]; dsimp only [BVExpr.eval]
                (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32] at hc
                       | rw [vals_getElem_mod_eq_getD hb_len hb_lt32] at hc)
                rw [hvb] at hc; have hge := bv_shift_bound hw_lt32 hc
                have hsh := bv64_ushr_eq hw64 hnw64 (ea.eval env) (eb.eval env)
                rw [ite_eq_left hge] at hsh; exact hsh
            · tactic =>
                (try apply hQ); rw [hget]; dsimp only [BVExpr.eval]
                (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32] at hc
                       | rw [vals_getElem_mod_eq_getD hb_len hb_lt32] at hc)
                rw [hvb] at hc
                have hlt_s : ¬ (w ≤ (BitVec.ofNat 64 (eb.eval env).toNat).toNat) :=
                  bv_shift_nbound hw_lt32 hc
                have hs_mod : (BitVec.ofNat 64 (eb.eval env).toNat).toNat % 64 =
                    (BitVec.ofNat 64 (eb.eval env).toNat).toNat :=
                  Nat.mod_eq_of_lt (by have hw64' : w ≤ 64 := hw64; omega)
                (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32]
                       | rw [vals_getElem_mod_eq_getD ha_len ha_lt32])
                (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32]
                       | rw [vals_getElem_mod_eq_getD hb_len hb_lt32])
                rw [hva, hvb, hs_mod]
                have hsh := bv64_ushr_eq hw64 hnw64 (ea.eval env) (eb.eval env)
                rw [ite_eq_right hlt_s] at hsh; exact hsh
        · ftactic => -- 21: BV_OP_ASHR
            rcases hBox with ⟨hm, hv64, hp, _, _, _, _, hvl, hilt, hltEq, hpr, _, hvn, hw64,
              hget, hdec⟩
            have hop_lt22 : op < 22 := hltEq
            have hop21 : op = 21 := by
              dsimp only [op, baseN, nw0, nv, nc] at hop_lt32 hop_lt22 ⊢; bv_omega
            have hab_lt : a < i.toNat ∧ b < i.toNat :=
              validNodeAt_shift hvn (by change 19 ≤ op; omega) (by change op ≤ 21; omega)
            have ha_len : a < vals.length := (by omega); have hb_len : b < vals.length := by omega
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := (by rwa [ha_n])
            have hb_bv : (BitVec.ofNat 32 b).toNat < vals.length := by rwa [hb_n]
            rw [show u32At progBs baseN = 21 from hop21] at hdec
            obtain ⟨nw, ea, eb, hag, hbg, _, _, h21⟩ :=
              decodeNode_inv_shift hdec (Or.inr (Or.inr rfl))
            have hnd_eq := h21 rfl; subst hnd_eq
            have ⟨hnw64, _⟩ := child_bv_width_le64 hv64 hp (by change b < u32At progBs 3; omega) hbg
            have hva := nodeValOk_bv (hpr a hab_lt.1) hag
            have hvb := nodeValOk_bv (hpr b hab_lt.2) hbg
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_of_spec _ _ (hAshr (_, BitVec.ofNat 32 w, _, ()) mem _ X
                ⟨by rwa [hw_n], ?_⟩)
              apply hQ; rw [hget]; dsimp only [BVExpr.eval]; simp only [Arg.val]; rw [hw_n]
              (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32]
                     | rw [vals_getElem_mod_eq_getD ha_len ha_lt32])
              (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32]
                     | rw [vals_getElem_mod_eq_getD hb_len hb_lt32])
              rw [hva, hvb, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (bv_toNat_lt_64 hnw64 (eb.eval env))]
              exact evAshr64_eq hw64 (ea.eval env) (eb.eval env).toNat

set_option maxHeartbeats 1200000 in
public theorem ev_node_bool_wp (Γ : Env)
    (hRd : Γ.Has "ev_rd32" evRd32Spec) :
    ∀ xs m Q X, evNodeBoolSpec xs m Q X → Func.wp Γ ev_node_bool_body xs m Q X := by
  rintro ⟨progPtr, ndOff, valsPtr, i, ⟨⟩⟩ mem Q X
    ⟨progBs, vars, cwords, nodes, prog, varVals, vals, R,
      hm, hv64, hp, hc0, hpf, hnd, hvl, hilt, hgeEq, hpr, hQ⟩
  unfold Func.wp ev_node_bool_body
  let nv := u32At progBs 2; let nn := u32At progBs 3; let nc := u32At progBs 4
  let nw0 := nodesOff nv nc; let baseN := nw0 + 5 * i.toNat; let env := mkAssignment progBs varVals
  have htot := hv64.valid.total_len; have hvn := hv64.valid.nodes_ok i.toNat hilt
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step i.toNat hilt
  have ⟨hb0, _, hb2, hb3, hb4⟩ := nd_idx_base (i := i) hnd (by unfold nodesOff; omega)
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X ⟨progBs,
        array (t := i64) valsPtr vals ⋆ R, by framecalc,
        (by simp only [Arg.val]; rw [hb0]; unfold nodesOff; omega), by omega, ?_⟩)
      simp only [Arg.val, hb0]; sym => fsteps_nogrp; ftactic =>
      refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X ⟨progBs,
        array (t := i64) valsPtr vals ⋆ R, by framecalc,
        (by simp only [Arg.val]; rw [hb2]; unfold nodesOff; omega), by omega, ?_⟩)
      simp only [Arg.val, hb2]; sym => fsteps_nogrp; ftactic =>
      refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X ⟨progBs,
        array (t := i64) valsPtr vals ⋆ R, by framecalc,
        (by simp only [Arg.val]; rw [hb3]; unfold nodesOff; omega), by omega, ?_⟩)
      simp only [Arg.val, hb3]; sym => fsteps_nogrp; ftactic =>
      refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X ⟨progBs,
        array (t := i64) valsPtr vals ⋆ R, by framecalc,
        (by simp only [Arg.val]; rw [hb4]; unfold nodesOff; omega), by omega, ?_⟩)
      simp only [Arg.val, hb4]
      let op := u32At progBs baseN; let a := u32At progBs (baseN + 2)
      let b := u32At progBs (baseN + 3); let c := u32At progBs (baseN + 4)
      have ha_lt32 : a < 2 ^ 32 := by simpa [u32Bound] using u32At_lt progBs (baseN + 2)
      have hb_lt32 : b < 2 ^ 32 := by simpa [u32Bound] using u32At_lt progBs (baseN + 3)
      have hc_lt32 : c < 2 ^ 32 := by simpa [u32Bound] using u32At_lt progBs (baseN + 4)
      have hop_n := bv32_u32At_n progBs baseN; have ha_n := bv32_u32At_n progBs (baseN + 2)
      have hb_n := bv32_u32At_n progBs (baseN + 3); have hc_n := bv32_u32At_n progBs (baseN + 4)
      have hBox : EvBoolCtx progPtr ndOff valsPtr i mem progBs vars cwords nodes prog
          varVals vals R nd :=
        ⟨hm, hv64, hp, hc0, hpf, hnd, hvl, hilt, hgeEq, hpr, htot, hvn, hget, hdec⟩
      clear hm hv64 hp hc0 hpf hnd hvl hilt hgeEq hpr htot hvn hget hdec hb0 hb2 hb3 hb4
      sym =>
        fsteps_nogrp
        · ftactic => -- 22: BV_OP_EQ
            rcases hBox with ⟨hm, hv64, hp, hc0, hpf, hnd, hvl, hilt, hgeEq, hpr, htot, hvn,
              hget, hdec⟩
            have hop22 : op = 22 := bv_op_eq (by assumption)
            have hab_lt : a < i.toNat ∧ b < i.toNat := validNodeAt_bool_ab hvn (Or.inl hop22)
            have ha_len : a < vals.length := (by omega); have hb_len : b < vals.length := by omega
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := (by rwa [ha_n])
            have hb_bv : (BitVec.ofNat 32 b).toNat < vals.length := by rwa [hb_n]
            rw [show u32At progBs baseN = 22 from hop22] at hdec
            obtain ⟨ew, ea, eb, hag, hbg, rfl⟩ := decodeNode_inv_eq hdec
            have ⟨hew64, _⟩ := child_bv_width_le64 hv64 hp
              (by change a < u32At progBs 3; omega) hag
            have hva := nodeValOk_bv (hpr a hab_lt.1) hag
            have hvb := nodeValOk_bv (hpr b hab_lt.2) hbg
            sym =>
              fsteps
              · tactic =>
                  (try apply hQ); rw [hget]
                  dsimp only [BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval]
                  (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32] at hc
                         | rw [vals_getElem_mod_eq_getD ha_len ha_lt32] at hc)
                  (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32] at hc
                         | rw [vals_getElem_mod_eq_getD hb_len hb_lt32] at hc)
                  rw [hva, hvb] at hc
                  have heq := bv64_eq_of_bv_eq hew64 (ea.eval env) (eb.eval env)
                  dsimp only [env] at heq; rw [hc, beq_self_eq_true] at heq; simp [← heq]
              · tactic =>
                  (try apply hQ); rw [hget]
                  dsimp only [BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval]
                  (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32] at hc
                         | rw [vals_getElem_mod_eq_getD ha_len ha_lt32] at hc)
                  (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32] at hc
                         | rw [vals_getElem_mod_eq_getD hb_len hb_lt32] at hc)
                  rw [hva, hvb] at hc
                  have heq := bv64_eq_of_bv_eq hew64 (ea.eval env) (eb.eval env)
                  dsimp only [env] at heq; rw [beq_eq_false_iff_ne.mpr hc] at heq; simp [← heq]
        · ftactic => -- 23: BV_OP_ULT
            rcases hBox with ⟨hm, hv64, hp, hc0, hpf, hnd, hvl, hilt, hgeEq, hpr, htot, hvn,
              hget, hdec⟩
            have hop23 : op = 23 := bv_op_eq (by assumption)
            have hab_lt : a < i.toNat ∧ b < i.toNat :=
              validNodeAt_bool_ab hvn (Or.inr (Or.inl hop23))
            have ha_len : a < vals.length := (by omega); have hb_len : b < vals.length := by omega
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := (by rwa [ha_n])
            have hb_bv : (BitVec.ofNat 32 b).toNat < vals.length := by rwa [hb_n]
            rw [show u32At progBs baseN = 23 from hop23] at hdec
            obtain ⟨ew, ea, eb, hag, hbg, rfl⟩ := decodeNode_inv_ult hdec
            have ⟨hew64, _⟩ := child_bv_width_le64 hv64 hp
              (by change a < u32At progBs 3; omega) hag
            have hva := nodeValOk_bv (hpr a hab_lt.1) hag
            have hvb := nodeValOk_bv (hpr b hab_lt.2) hbg
            sym =>
              fsteps
              · tactic =>
                  (try apply hQ); rw [hget]
                  dsimp only [BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval]
                  (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32] at hc
                         | rw [vals_getElem_mod_eq_getD ha_len ha_lt32] at hc)
                  (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32] at hc
                         | rw [vals_getElem_mod_eq_getD hb_len hb_lt32] at hc)
                  rw [hva, hvb] at hc
                  have hu := bv64_ult_of_bv_ult hew64 (ea.eval env) (eb.eval env)
                  dsimp only [env] at hu; rw [decide_eq_true hc] at hu; simp [← hu]
              · tactic =>
                  (try apply hQ); rw [hget]
                  dsimp only [BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval]
                  (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32] at hc
                         | rw [vals_getElem_mod_eq_getD ha_len ha_lt32] at hc)
                  (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32] at hc
                         | rw [vals_getElem_mod_eq_getD hb_len hb_lt32] at hc)
                  rw [hva, hvb] at hc
                  have hu := bv64_ult_of_bv_ult hew64 (ea.eval env) (eb.eval env)
                  dsimp only [env] at hu; rw [decide_eq_false hc] at hu; simp [← hu]
        · ftactic => -- 24: BV_OP_GETLSBD
            rcases hBox with ⟨hm, hv64, hp, hc0, hpf, hnd, hvl, hilt, hgeEq, hpr, htot, hvn,
              hget, hdec⟩
            have hop24 : op = 24 := bv_op_eq (by assumption)
            have ha_lt : a < i.toNat := validNodeAt_bool_a hvn (Or.inl hop24)
            have ha_len : a < vals.length := (by omega)
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := by rwa [ha_n]
            rw [show u32At progBs baseN = 24 from hop24] at hdec
            obtain ⟨aw, ea, hag, rfl⟩ := decodeNode_inv_getLsbD hdec
            have ⟨haw64, haw_eq⟩ := child_bv_width_le64 hv64 hp
              (by change a < u32At progBs 3; omega) hag
            have hva := nodeValOk_bv (hpr a ha_lt) hag
            have hra_idx := nd_idx_u32_add1 hnd (k := baseN + 2)
              (by change nw0 + 5 * a + 1 < 2 ^ 40; unfold nw0 nodesOff; omega)
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X ⟨progBs,
                array (t := i64) valsPtr vals ⋆ R, by framecalc,
                (by simp only [Arg.val]; rw [hra_idx]; change 4 * (nw0 + 5 * a + 1) + 4 ≤ _
                    unfold nw0 nodesOff; omega), by omega, ?_⟩)
              simp only [Arg.val]; rw [hra_idx, haw_eq]
              have haw_lt32 : aw < 2 ^ 32 := by omega
              sym =>
                fsteps
                · tactic =>
                    have hblt : b < aw := by
                      rw [Nat.mod_eq_of_lt hb_lt32, Nat.mod_eq_of_lt haw_lt32] at hc; omega
                    have hb64 : (BitVec.setWidth 64 (BitVec.ofNat 32 b)).toNat % 64 = b := by
                      rw [BitVec.toNat_setWidth, hb_n, Nat.mod_eq_of_lt (by omega),
                        Nat.mod_eq_of_lt (by omega)]
                    (try apply hQ); rw [hget]; simp only [BVLogicalExpr.eval, BVPred.eval]
                    (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32]
                           | rw [vals_getElem_mod_eq_getD ha_len ha_lt32])
                    rw [hva, hb64]
                    exact bv64_getLsbD_eq haw64 (ea.eval (mkAssignment progBs varVals)) hblt
                · tactic =>
                    have hbge : aw ≤ u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) +
                        5 * i.toNat + 3) := by
                      rw [Nat.mod_eq_of_lt hb_lt32, Nat.mod_eq_of_lt haw_lt32] at hc
                      change aw ≤ b; omega
                    (try apply hQ); rw [hget]; simp only [BVLogicalExpr.eval, BVPred.eval]
                    simp only [BitVec.getLsbD_of_ge (ea.eval (mkAssignment progBs varVals))
                      _ hbge, Bool.false_eq_true, ↓reduceIte]; rfl
        · ftactic => -- 25: BV_OP_BCONST
            rcases hBox with ⟨hm, hv64, hp, hc0, hpf, hnd, hvl, hilt, hgeEq, hpr, htot, hvn,
              hget, hdec⟩
            have hop25 : op = 25 := bv_op_eq (by assumption)
            rw [show u32At progBs baseN = 25 from hop25] at hdec
            obtain ⟨ha2, rfl⟩ := decodeNode_inv_bconst hdec
            (try apply hQ); rw [hget]; simp only [BVLogicalExpr.eval]
            have ha2' : u32At progBs (baseN + 2) < 2 := ha2
            have hca : u32At progBs (baseN + 2) = 0 ∨ u32At progBs (baseN + 2) = 1 := by omega
            rcases hca with ha0 | ha1
            · rw [ha0]; simp [Nat.beq]
            · rw [ha1]; simp [Nat.beq]
        · ftactic => -- 26: BV_OP_BNOT
            rcases hBox with ⟨hm, hv64, hp, hc0, hpf, hnd, hvl, hilt, hgeEq, hpr, htot, hvn,
              hget, hdec⟩
            have hop26 : op = 26 := bv_op_eq (by assumption)
            have ha_lt : a < i.toNat := validNodeAt_bool_a hvn (Or.inr hop26)
            have ha_len : a < vals.length := (by omega)
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := by rwa [ha_n]
            rw [show u32At progBs baseN = 26 from hop26] at hdec
            obtain ⟨ea, hag, rfl⟩ := decodeNode_inv_bnot hdec
            have hva := nodeValOk_bool (hpr a ha_lt) hag
            sym => fsteps; tactic =>
              (try apply hQ); rw [hget]; simp only [BVLogicalExpr.eval]
              (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32]
                     | rw [vals_getElem_mod_eq_getD ha_len ha_lt32])
              rw [hva]; rcases Bool.eq_false_or_eq_true (ea.eval env) with h | h <;>
                (dsimp only [env] at h; simp [h])
        · ftactic => -- 27: BV_OP_GATE_AND
            rcases hBox with ⟨hm, hv64, hp, hc0, hpf, hnd, hvl, hilt, hgeEq, hpr, htot, hvn,
              hget, hdec⟩
            have hop27 : op = 27 := bv_op_eq (by assumption)
            have hab_lt : a < i.toNat ∧ b < i.toNat := validNodeAt_bool_ab hvn
              (Or.inr (Or.inr ⟨by change 27 ≤ op; omega, by change op ≤ 30; omega⟩))
            have ha_len : a < vals.length := (by omega); have hb_len : b < vals.length := by omega
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := (by rwa [ha_n])
            have hb_bv : (BitVec.ofNat 32 b).toNat < vals.length := by rwa [hb_n]
            rw [show u32At progBs baseN = 27 from hop27] at hdec
            obtain ⟨ea, eb, hag, hbg, h27, _, _, _⟩ := decodeNode_inv_gate hdec (Or.inl rfl)
            have hnd_eq := h27 rfl; subst hnd_eq
            have hva := nodeValOk_bool (hpr a hab_lt.1) hag
            have hvb := nodeValOk_bool (hpr b hab_lt.2) hbg
            sym => fsteps; tactic =>
              (try apply hQ); rw [hget]; simp only [BVLogicalExpr.eval, Gate.eval]
              (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32]
                     | rw [vals_getElem_mod_eq_getD ha_len ha_lt32])
              (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32]
                     | rw [vals_getElem_mod_eq_getD hb_len hb_lt32])
              rw [hva, hvb]
              rcases Bool.eq_false_or_eq_true (ea.eval env) with h1 | h1 <;>
                rcases Bool.eq_false_or_eq_true (eb.eval env) with h2 | h2 <;>
                (dsimp only [env] at h1 h2; simp [h1, h2])
        · ftactic => -- 28: BV_OP_GATE_XOR
            rcases hBox with ⟨hm, hv64, hp, hc0, hpf, hnd, hvl, hilt, hgeEq, hpr, htot, hvn,
              hget, hdec⟩
            have hop28 : op = 28 := bv_op_eq (by assumption)
            have hab_lt : a < i.toNat ∧ b < i.toNat := validNodeAt_bool_ab hvn
              (Or.inr (Or.inr ⟨by change 27 ≤ op; omega, by change op ≤ 30; omega⟩))
            have ha_len : a < vals.length := (by omega); have hb_len : b < vals.length := by omega
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := (by rwa [ha_n])
            have hb_bv : (BitVec.ofNat 32 b).toNat < vals.length := by rwa [hb_n]
            rw [show u32At progBs baseN = 28 from hop28] at hdec
            obtain ⟨ea, eb, hag, hbg, _, h28, _, _⟩ :=
              decodeNode_inv_gate hdec (Or.inr (Or.inl rfl))
            have hnd_eq := h28 rfl; subst hnd_eq
            have hva := nodeValOk_bool (hpr a hab_lt.1) hag
            have hvb := nodeValOk_bool (hpr b hab_lt.2) hbg
            sym => fsteps; tactic =>
              (try apply hQ); rw [hget]; simp only [BVLogicalExpr.eval, Gate.eval]
              (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32]
                     | rw [vals_getElem_mod_eq_getD ha_len ha_lt32])
              (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32]
                     | rw [vals_getElem_mod_eq_getD hb_len hb_lt32])
              rw [hva, hvb]
              rcases Bool.eq_false_or_eq_true (ea.eval env) with h1 | h1 <;>
                rcases Bool.eq_false_or_eq_true (eb.eval env) with h2 | h2 <;>
                (dsimp only [env] at h1 h2; simp [h1, h2])
        · ftactic => -- 29: BV_OP_GATE_BEQ
            rcases hBox with ⟨hm, hv64, hp, hc0, hpf, hnd, hvl, hilt, hgeEq, hpr, htot, hvn,
              hget, hdec⟩
            have hop29 : op = 29 := bv_op_eq (by assumption)
            have hab_lt : a < i.toNat ∧ b < i.toNat := validNodeAt_bool_ab hvn
              (Or.inr (Or.inr ⟨by change 27 ≤ op; omega, by change op ≤ 30; omega⟩))
            have ha_len : a < vals.length := (by omega); have hb_len : b < vals.length := by omega
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := (by rwa [ha_n])
            have hb_bv : (BitVec.ofNat 32 b).toNat < vals.length := by rwa [hb_n]
            rw [show u32At progBs baseN = 29 from hop29] at hdec
            obtain ⟨ea, eb, hag, hbg, _, _, h29, _⟩ :=
              decodeNode_inv_gate hdec (Or.inr (Or.inr (Or.inl rfl)))
            have hnd_eq := h29 rfl; subst hnd_eq
            have hva := nodeValOk_bool (hpr a hab_lt.1) hag
            have hvb := nodeValOk_bool (hpr b hab_lt.2) hbg
            sym =>
              fsteps
              · tactic =>
                  (try apply hQ); rw [hget]; simp only [BVLogicalExpr.eval, Gate.eval]
                  (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32] at hc
                         | rw [vals_getElem_mod_eq_getD ha_len ha_lt32] at hc)
                  (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32] at hc
                         | rw [vals_getElem_mod_eq_getD hb_len hb_lt32] at hc)
                  rw [hva, hvb] at hc
                  rcases Bool.eq_false_or_eq_true (ea.eval env) with h1 | h1 <;>
                    rcases Bool.eq_false_or_eq_true (eb.eval env) with h2 | h2 <;>
                    (dsimp only [env] at h1 h2; simp [h1, h2] at hc ⊢)
              · tactic =>
                  (try apply hQ); rw [hget]; simp only [BVLogicalExpr.eval, Gate.eval]
                  (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32] at hc
                         | rw [vals_getElem_mod_eq_getD ha_len ha_lt32] at hc)
                  (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32] at hc
                         | rw [vals_getElem_mod_eq_getD hb_len hb_lt32] at hc)
                  rw [hva, hvb] at hc
                  rcases Bool.eq_false_or_eq_true (ea.eval env) with h1 | h1 <;>
                    rcases Bool.eq_false_or_eq_true (eb.eval env) with h2 | h2 <;>
                    (dsimp only [env] at h1 h2; simp [h1, h2] at hc ⊢)
        · ftactic => -- 30: BV_OP_GATE_OR
            rcases hBox with ⟨hm, hv64, hp, hc0, hpf, hnd, hvl, hilt, hgeEq, hpr, htot, hvn,
              hget, hdec⟩
            have hop30 : op = 30 := bv_op_eq (by assumption)
            have hab_lt : a < i.toNat ∧ b < i.toNat := validNodeAt_bool_ab hvn
              (Or.inr (Or.inr ⟨by change 27 ≤ op; omega, by change op ≤ 30; omega⟩))
            have ha_len : a < vals.length := (by omega); have hb_len : b < vals.length := by omega
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := (by rwa [ha_n])
            have hb_bv : (BitVec.ofNat 32 b).toNat < vals.length := by rwa [hb_n]
            rw [show u32At progBs baseN = 30 from hop30] at hdec
            obtain ⟨ea, eb, hag, hbg, _, _, _, h30⟩ :=
              decodeNode_inv_gate hdec (Or.inr (Or.inr (Or.inr rfl)))
            have hnd_eq := h30 rfl; subst hnd_eq
            have hva := nodeValOk_bool (hpr a hab_lt.1) hag
            have hvb := nodeValOk_bool (hpr b hab_lt.2) hbg
            sym => fsteps; tactic =>
              (try apply hQ); rw [hget]; simp only [BVLogicalExpr.eval, Gate.eval]
              (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32]
                     | rw [vals_getElem_mod_eq_getD ha_len ha_lt32])
              (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32]
                     | rw [vals_getElem_mod_eq_getD hb_len hb_lt32])
              rw [hva, hvb]
              rcases Bool.eq_false_or_eq_true (ea.eval env) with h1 | h1 <;>
                rcases Bool.eq_false_or_eq_true (eb.eval env) with h2 | h2 <;>
                (dsimp only [env] at h1 h2; simp [h1, h2])
        · ftactic => -- 31: BV_OP_ITE
            rcases hBox with ⟨hm, hv64, hp, hc0, hpf, hnd, hvl, hilt, hgeEq, hpr, htot, hvn,
              hget, hdec⟩
            have hop_lt32 : op < 32 := validNodeAt_lt32 hvn; have hop_ge22 : 22 ≤ op := hgeEq
            have hop31 : op = 31 := by
              dsimp only [op, baseN, nw0, nv, nc] at hop_lt32 hop_ge22 ⊢; bv_omega
            have habc_lt : a < i.toNat ∧ b < i.toNat ∧ c < i.toNat := validNodeAt_ite hvn hop31
            have ha_len : a < vals.length := (by omega); have hb_len : b < vals.length := (by omega)
            have hc_len : c < vals.length := (by omega)
            have ha_bv : (BitVec.ofNat 32 a).toNat < vals.length := (by rwa [ha_n])
            have hb_bv : (BitVec.ofNat 32 b).toNat < vals.length := (by rwa [hb_n])
            have hc_bv : (BitVec.ofNat 32 c).toNat < vals.length := by rwa [hc_n]
            rw [show u32At progBs baseN = 31 from hop31] at hdec
            obtain ⟨ea, eb, ec, hag, hbg, hcg, rfl⟩ := decodeNode_inv_ite hdec
            have hva := nodeValOk_bool (hpr a habc_lt.1) hag
            have hvb := nodeValOk_bool (hpr b habc_lt.2.1) hbg
            have hvc := nodeValOk_bool (hpr c habc_lt.2.2) hcg
            sym =>
              fsteps
              · tactic =>
                  (try apply hQ); rw [hget]; simp only [BVLogicalExpr.eval]
                  (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32] at hc
                         | rw [vals_getElem_mod_eq_getD ha_len ha_lt32] at hc)
                  (first | rw [vals_getElem_bv32_eq_getD hb_len hb_lt32]
                         | rw [vals_getElem_mod_eq_getD hb_len hb_lt32])
                  rw [hva] at hc; rw [hvb]
                  rcases Bool.eq_false_or_eq_true (ea.eval env) with h1 | h1 <;>
                    (dsimp only [env] at h1; simp [h1] at hc ⊢)
              · tactic =>
                  (try apply hQ); rw [hget]; simp only [BVLogicalExpr.eval]
                  (first | rw [vals_getElem_bv32_eq_getD ha_len ha_lt32] at hc
                         | rw [vals_getElem_mod_eq_getD ha_len ha_lt32] at hc)
                  (first | rw [vals_getElem_bv32_eq_getD hc_len hc_lt32]
                         | rw [vals_getElem_mod_eq_getD hc_len hc_lt32])
                  rw [hva] at hc; rw [hvc]
                  rcases Bool.eq_false_or_eq_true (ea.eval env) with h1 | h1 <;>
                    (dsimp only [env] at h1; simp [h1] at hc ⊢)

public theorem ev_node_val_wp (Γ : Env)
    (hRd : Γ.Has "ev_rd32" evRd32Spec)
    (hBv : Γ.Has "ev_node_bv" evNodeBvSpec)
    (hBool : Γ.Has "ev_node_bool" evNodeBoolSpec) :
    ∀ xs m Q X, evNodeValSpec xs m Q X → Func.wp Γ ev_node_val_body xs m Q X := by
  rintro ⟨progPtr, cwOff, ndOff, varValsPtr, valsPtr, i, ⟨⟩⟩ mem Q X
    ⟨progBs, vars, cwords, nodes, prog, varVals, vals, R,
      hm, hvalid64, hparsed, hcons, hpfit, hcwOff, hndOff, hvalsLen, hilt, hprev, hQ⟩
  unfold Func.wp ev_node_val_body
  have htot := hvalid64.valid.total_len
  have ⟨hbase, _, _, _, _⟩ := nd_idx_base (i := i) hndOff (by unfold nodesOff; omega)
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X ⟨progBs,
        array (t := i64) varValsPtr varVals ⋆ array (t := i64) valsPtr vals ⋆ R,
        by framecalc, (by simp only [Arg.val]; rw [hbase]; unfold nodesOff; omega), by omega, ?_⟩)
      simp only [Arg.val, hbase]
      have hop_lt32 : u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat) <
          2 ^ 32 := by simpa [u32Bound] using u32At_lt progBs _
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt : u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat) <
                opEq := by
              have h22 : (22 : BitVec 32).toNat = 22 := rfl
              rw [h22, Nat.mod_eq_of_lt hop_lt32] at hc; unfold opEq; omega
            refine wp_call_of_spec _ _ (hBv (progPtr, cwOff, ndOff, varValsPtr, valsPtr, i, ())
              mem _ X ⟨progBs, vars, cwords, nodes, prog, varVals, vals, R, hm, hvalid64, hparsed,
                hcons, hpfit, hcwOff, hndOff, hvalsLen, hilt, hlt, hprev, hQ⟩)
        · ftactic =>
            have hge : opEq ≤
                u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat) := by
              have h22 : (22 : BitVec 32).toNat = 22 := rfl
              rw [h22, Nat.mod_eq_of_lt hop_lt32] at hc; unfold opEq; omega
            refine wp_call_of_spec _ _ (hBool (progPtr, ndOff, valsPtr, i, ()) mem _ X
              ⟨progBs, vars, cwords, nodes, prog, varVals, vals,
                array (t := i64) varValsPtr varVals ⋆ R, by framecalc, hvalid64, hparsed, hcons,
                hpfit, hndOff, hvalsLen, hilt, hge, hprev, hQ⟩)

end LeanQbe.T.Examples.Bitblast.PropSls
