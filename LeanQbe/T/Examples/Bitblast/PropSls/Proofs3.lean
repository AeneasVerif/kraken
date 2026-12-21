/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.PropSls.Proofs2
public import LeanQbe.T.Examples.Bitblast.Proofs.Validate
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# `Bitblast.PropSls.Proofs3`: Verified C0 `ev_node_val` Across All `32` `BVP1` Opcodes

Proves `ev_node_val_wp` (`<= std3`, `0` `sorry`) showing that `ev_node_val` computes exact masked
64-bit values matching `Std.Tactic.BVDecide` semantics for every `BVP1` opcode (`0..31`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.PropSls

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T FC.Head
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Rewrite
open LeanQbe.T.Examples.Bitblast.PropSls.Host

/-! ## 1. Node Evaluation Invariant & Pure Bridge Lemmas -/

@[expose] public def NodeValOk (nodes : BinTree ProgNode) (env : BVExpr.Assignment)
    (vals : List (BitVec 64)) (j : Nat) : Prop :=
  match nodes.get? j with
  | some (.bv _ e) => vals.getD j 0#64 = BitVec.ofNat 64 (e.eval env).toNat
  | some (.bool e) => vals.getD j 0#64 = if e.eval env then 1#64 else 0#64
  | none => True

/-- Internal spec for `ev_node_bv` (`op < opEq`). -/
@[expose] public def evNodeBvSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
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
@[expose] public def evNodeBoolSpec : Spec [i64, i64, i64, i32] [i64] :=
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
@[expose] public def evNodeValSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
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

/-! ## 1b. Pure `Nat`, `BitVec`, & `Sep` Micro-Kit -/

private theorem p3_lt32_of_le64 {n : Nat} (h : n ≤ 64) : n < 2 ^ 32 :=
  Nat.lt_of_le_of_lt h (by decide)
private theorem p3_lt64_of_lt32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem p3_lt64_of_lt40 {n : Nat} (h : n < 2 ^ 40) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem p3_zext64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (p3_lt64_of_lt32 x.isLt)]
private theorem p3_bv32_ult {a b : BitVec 32} : a.ult b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]
private theorem p3_bv32_ule {a b : BitVec 32} : a.ule b = decide (a.toNat ≤ b.toNat) := by
  simp [BitVec.ule]
private theorem p3_bv64_ult {a b : BitVec 64} : a.ult b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]
private theorem p3_bv64_ule {a b : BitVec 64} : a.ule b = decide (a.toNat ≤ b.toNat) := by
  simp [BitVec.ule]
private theorem p3_sext_32_64 (k : Nat) (hk : k < 64) :
    ((BitVec.ofNat 32 k).signExtend 64).toNat % 64 = k := by
  have hk31 : k < 2 ^ 31 := Nat.lt_trans hk (by decide)
  have hk32 : k < 2 ^ 32 := Nat.lt_trans hk31 (by decide)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32,
        decide_eq_false (Nat.not_le_of_gt hk31)]),
    p3_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt hk]
private theorem p3_ge_of_ne {n k : Nat} (hle : k ≤ n) (hne : n ≠ k) : k + 1 ≤ n :=
  Nat.lt_of_le_of_ne hle (Ne.symm hne)
private theorem p3_sep_pull4_1 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ (B ⋆ C ⋆ D)) m := by
  rw [sep_assoc A B C, sep_assoc A (B ⋆ C) D] at h; exact h
private theorem p3_sep_pull4_2 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (B ⋆ (A ⋆ C ⋆ D)) m := by
  rw [sep_comm A B, sep_assoc B A C, sep_assoc B (A ⋆ C) D] at h; exact h
private theorem p3_sep_pull4_3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (C ⋆ (A ⋆ B ⋆ D)) m := by
  rw [sep_comm (A ⋆ B) C, sep_assoc C (A ⋆ B) D] at h; exact h
private theorem p3_sep_pull3_1 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [sep_assoc] at h; exact h
private theorem p3_sep_pull3_2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by rw [sep_comm A B, sep_assoc] at h; exact h
private theorem p3_sep_drop_var {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ C ⋆ (B ⋆ D)) m := by
  rw [sep_assoc A B C, sep_comm B C, ← sep_assoc A C B, sep_assoc (A ⋆ C) B D] at h; exact h
private theorem p3_nodes_total_bound {bs : List UInt8} {i : Nat}
    (htot : 4 * (8 + 2 * u32At bs 2 + u32At bs 4 + 5 * u32At bs 3) = bs.length)
    (hpf : bs.length < 2 ^ 40) (hi : i < u32At bs 3) :
    let nw0 := nodesOff (u32At bs 2) (u32At bs 4)
    nw0 + 5 * i + 5 ≤ 8 + 2 * u32At bs 2 + u32At bs 4 + 5 * u32At bs 3 ∧
    4 * (nw0 + 5 * i + 5) ≤ bs.length ∧
    nw0 + 5 * i + 5 < 2 ^ 40 := by
  dsimp only [nodesOff]
  have h1 : 5 * i + 5 ≤ 5 * u32At bs 3 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 5 hi
  have hle : 8 + 2 * u32At bs 2 + u32At bs 4 + 5 * i + 5 ≤
      8 + 2 * u32At bs 2 + u32At bs 4 + 5 * u32At bs 3 := by
    rw [Nat.add_assoc]; exact Nat.add_le_add_left h1 _
  have h4 : 4 * (8 + 2 * u32At bs 2 + u32At bs 4 + 5 * i + 5) ≤ bs.length :=
    htot ▸ Nat.mul_le_mul_left 4 hle
  exact ⟨hle, h4, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) h4) hpf⟩
private theorem p3_rd_fit {nw0 i k len : Nat}
    (h4 : 4 * (nw0 + 5 * i + 5) ≤ len) (hk : k < 5) : 4 * (nw0 + 5 * i + k) + 4 ≤ len := by
  have h1 : nw0 + 5 * i + k + 1 ≤ nw0 + 5 * i + 5 := Nat.add_le_add_left hk _
  exact (Nat.mul_succ 4 _).symm ▸ Nat.le_trans (Nat.mul_le_mul_left 4 h1) h4
private theorem p3_rd_fit0 {nw0 i len : Nat} (h4 : 4 * (nw0 + 5 * i + 5) ≤ len) :
    4 * (nw0 + 5 * i) + 4 ≤ len := by
  simpa only [Nat.add_zero] using p3_rd_fit (k := 0) h4 (by decide)
private theorem p3_cw_bound {bs : List UInt8} {a d : Nat}
    (htot : 4 * (8 + 2 * u32At bs 2 + u32At bs 4 + 5 * u32At bs 3) = bs.length)
    (hpf : bs.length < 2 ^ 40) (hd : a + d < u32At bs 4) :
    cwordsOff (u32At bs 2) + a + d < 2 ^ 40 ∧
    4 * (cwordsOff (u32At bs 2) + a + d) + 4 ≤ bs.length := by
  unfold cwordsOff
  have h1 : 8 + 2 * u32At bs 2 + a + d + 1 ≤
      8 + 2 * u32At bs 2 + u32At bs 4 + 5 * u32At bs 3 := by
    have h2 := Nat.add_le_add_left (show a + d + 1 ≤ u32At bs 4 from hd) (8 + 2 * u32At bs 2)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at h2; exact Nat.le_trans h2 (Nat.le_add_right _ _)
  have h4 : 4 * (8 + 2 * u32At bs 2 + a + d) + 4 ≤ bs.length := by
    rw [← Nat.mul_succ]; exact htot ▸ Nat.mul_le_mul_left 4 h1
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide))
    (Nat.le_add_right _ 4)) h4) hpf, h4⟩
private theorem p3_bv_getLsbD_ofNat64 {w : Nat} (hw : w ≤ 64) (x : BitVec w) (j : Nat) :
    (BitVec.ofNat 64 x.toNat).getLsbD j = x.getLsbD j := by
  by_cases hj : j < 64
  · rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, BitVec.testBit_toNat]
  · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hj),
      BitVec.getLsbD_of_ge _ _ (Nat.le_trans hw (Nat.le_of_not_lt hj))]
private theorem bv64_eq_of_bv_eq {w : Nat} (hw : w ≤ 64) (a b : BitVec w) :
    (BitVec.ofNat 64 a.toNat == BitVec.ofNat 64 b.toNat) = (a == b) := by
  have ha := bv_toNat_lt_64 hw a; have hb := bv_toNat_lt_64 hw b
  cases h : (a == b)
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact this
  · simp only [beq_iff_eq] at h ⊢; rw [h]
private theorem bv64_ult_of_bv_ult {w : Nat} (hw : w ≤ 64) (a b : BitVec w) :
    decide ((BitVec.ofNat 64 a.toNat).toNat < (BitVec.ofNat 64 b.toNat).toNat) =
      BitVec.ult a b := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bv_toNat_lt_64 hw a),
    Nat.mod_eq_of_lt (bv_toNat_lt_64 hw b)]
private theorem p3_mask64_bit {w j : Nat} (hj : j < 64) :
    (mask64 w).getLsbD j = decide (j < w) := by rw [mask64_getLsbD]; simp [hj]
private theorem bv64_getLsbD_eq {w : Nat} (hw : w ≤ 64) (x : BitVec w) {b : Nat} (_hb : b < w) :
    BitVec.ofNat 64 x.toNat >>> b &&& (1 : BitVec 64) = if x.getLsbD b then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  cases j with
  | zero =>
    rw [show (1 : BitVec 64).getLsbD 0 = true from rfl, Bool.and_true, Nat.add_zero,
      p3_bv_getLsbD_ofNat64 hw]
    cases x.getLsbD b <;> rfl
  | succ k =>
    have h1 : (1 : BitVec 64).getLsbD (k + 1) = false := by
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.getLsbD_ofNat]
      simp [Nat.testBit_succ]
    rw [h1, Bool.and_false]; cases x.getLsbD b <;> simp
private theorem bv64_extract_eq {w start len : Nat} (hw : w ≤ 64) (hlen : len ≤ 64)
    (v : BitVec w) :
    (if 64 ≤ start then 0#64 else (BitVec.ofNat 64 v.toNat >>> start) &&& mask64 len) =
      BitVec.ofNat 64 (BitVec.extractLsb' start len v).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [p3_bv_getLsbD_ofNat64 hlen, BitVec.getLsbD_extractLsb']
  by_cases hs : 64 ≤ start
  · rw [ite_eq_left hs, BitVec.getLsbD_zero,
      BitVec.getLsbD_of_ge _ _ (Nat.le_trans hw (Nat.le_trans hs (Nat.le_add_right start j))),
      Bool.and_false]
  · rw [ite_eq_right hs, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, p3_mask64_bit hj,
      p3_bv_getLsbD_ofNat64 hw, Bool.and_comm]

private theorem bv64_append_eq {lw rw_ w : Nat} (heq : w = lw + rw_) (hw : w ≤ 64)
    (a : BitVec lw) (b : BitVec rw_) :
    ((if 64 ≤ rw_ then 0#64 else BitVec.ofNat 64 a.toNat <<< rw_) |||
        BitVec.ofNat 64 b.toNat) &&& mask64 w =
      BitVec.ofNat 64 (heq ▸ (a ++ b)).toNat := by
  subst heq
  have hlw : lw ≤ 64 := Nat.le_trans (Nat.le_add_right lw rw_) hw
  have hrw : rw_ ≤ 64 := Nat.le_trans (Nat.le_add_left rw_ lw) hw
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or, p3_mask64_bit hj, p3_bv_getLsbD_ofNat64 hw,
    BitVec.getLsbD_append, p3_bv_getLsbD_ofNat64 hrw]
  by_cases hr : 64 ≤ rw_
  · rw [ite_eq_left hr, BitVec.getLsbD_zero, Bool.false_or]
    have hjr : j < rw_ := Nat.lt_of_lt_of_le hj hr
    simp [hjr, Nat.lt_of_lt_of_le hjr (Nat.le_add_left rw_ lw)]
  · rw [ite_eq_right hr, BitVec.getLsbD_shiftLeft, decide_eq_true hj, Bool.true_and,
      p3_bv_getLsbD_ofNat64 hlw]
    by_cases hjr : j < rw_
    · simp [hjr, Nat.lt_of_lt_of_le hjr (Nat.le_add_left rw_ lw)]
    · have hge : rw_ ≤ j := Nat.le_of_not_lt hjr
      rw [BitVec.getLsbD_of_ge b j hge, Bool.or_false, decide_eq_false hjr, Bool.not_false,
        Bool.true_and, ite_eq_right hjr]
      by_cases hjlw : j < lw + rw_
      · rw [decide_eq_true hjlw, Bool.and_true]
      · rw [decide_eq_false hjlw, Bool.and_false,
          BitVec.getLsbD_of_ge a _ (Nat.le_sub_of_add_le (Nat.le_of_not_lt hjlw))]

private theorem bv64_shl_eq {w nw : Nat} (hw : w ≤ 64) (hnw : nw ≤ 64)
    (a : BitVec w) (b : BitVec nw) :
    (if w ≤ (BitVec.ofNat 64 b.toNat).toNat then 0#64
     else (BitVec.ofNat 64 a.toNat <<< (BitVec.ofNat 64 b.toNat).toNat) &&& mask64 w) =
      BitVec.ofNat 64 (a <<< b).toNat := by
  have hb_eq : (BitVec.ofNat 64 b.toNat).toNat = b.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bv_toNat_lt_64 hnw b)]
  rw [hb_eq, show a <<< b = a <<< b.toNat from rfl]
  apply BitVec.eq_of_toNat_eq
  by_cases hge : w ≤ b.toNat
  · simp only [hge, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod]
    rcases Nat.pow_dvd_pow 2 hge with ⟨q, hq⟩
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hq, ← Nat.mul_assoc,
      Nat.mul_comm _ (2 ^ w), Nat.mul_assoc, Nat.mul_mod_right, Nat.zero_mod]
  · simp only [hge, ↓reduceIte, toNat_and_mask64 hw, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bv_toNat_lt_64 hw a)]
    have hlt : a.toNat <<< b.toNat % 2 ^ w < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right (by decide) hw)
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw), Nat.mod_eq_of_lt hlt]

private theorem bv64_ushr_eq {w nw : Nat} (hw : w ≤ 64) (hnw : nw ≤ 64)
    (a : BitVec w) (b : BitVec nw) :
    (if w ≤ (BitVec.ofNat 64 b.toNat).toNat then 0#64
     else (BitVec.ofNat 64 a.toNat >>> (BitVec.ofNat 64 b.toNat).toNat) &&& mask64 w) =
      BitVec.ofNat 64 (a >>> b).toNat := by
  have hb_eq : (BitVec.ofNat 64 b.toNat).toNat = b.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bv_toNat_lt_64 hnw b)]
  rw [hb_eq, show a >>> b = a >>> b.toNat from rfl]
  apply BitVec.eq_of_toNat_eq
  by_cases hge : w ≤ b.toNat
  · simp only [hge, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hge)),
      Nat.zero_mod]
  · simp only [hge, ↓reduceIte, toNat_and_mask64 hw, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bv_toNat_lt_64 hw a), Nat.shiftRight_eq_div_pow]
    have hltw : a.toNat / 2 ^ b.toNat < 2 ^ w := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
    rw [Nat.mod_eq_of_lt hltw,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hltw (Nat.pow_le_pow_right (by decide) hw))]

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
  have ha := bv_toNat_lt_64 hw a; have hb := bv_toNat_lt_64 hw b
  have hdvd : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, p3_mask64_bit hj, p3_bv_getLsbD_ofNat64 hw,
      p3_bv_getLsbD_ofNat64 hw, p3_bv_getLsbD_ofNat64 hw, BitVec.getLsbD_and]
    by_cases hjw : j < w
    · simp [hjw]
    · simp [hjw, BitVec.getLsbD_of_ge a j (Nat.le_of_not_lt hjw)]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, p3_mask64_bit hj, p3_bv_getLsbD_ofNat64 hw,
      p3_bv_getLsbD_ofNat64 hw, p3_bv_getLsbD_ofNat64 hw, BitVec.getLsbD_or]
    by_cases hjw : j < w
    · simp [hjw]
    · simp [hjw, BitVec.getLsbD_of_ge a j (Nat.le_of_not_lt hjw),
        BitVec.getLsbD_of_ge b j (Nat.le_of_not_lt hjw)]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, p3_mask64_bit hj, p3_bv_getLsbD_ofNat64 hw,
      p3_bv_getLsbD_ofNat64 hw, p3_bv_getLsbD_ofNat64 hw, BitVec.getLsbD_xor]
    by_cases hjw : j < w
    · simp [hjw]
    · simp [hjw, BitVec.getLsbD_of_ge a j (Nat.le_of_not_lt hjw),
        BitVec.getLsbD_of_ge b j (Nat.le_of_not_lt hjw)]
  · apply BitVec.eq_of_toNat_eq
    rw [toNat_and_mask64 hw, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.mod_mod_of_dvd _ hdvd, Nat.mod_eq_of_lt (bv_toNat_lt_64 hw (a + b)), BitVec.toNat_add]
  · apply BitVec.eq_of_toNat_eq
    rw [toNat_and_mask64 hw, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.mod_mod_of_dvd _ hdvd, Nat.mod_eq_of_lt (bv_toNat_lt_64 hw (a * b)), BitVec.toNat_mul]
  · rw [ofNat64_and_mask64 hw, ofNat64_and_mask64 hw]; apply BitVec.eq_of_toNat_eq
    by_cases hbz : b.toNat = 0
    · simp [BitVec.toNat_udiv, hbz]
    · have hbne : BitVec.ofNat 64 b.toNat ≠ 0#64 := fun h => hbz (by
        have := congrArg BitVec.toNat h; simpa [Nat.mod_eq_of_lt hb] using this)
      have hab := bv_toNat_lt_64 hw (a / b)
      simp only [beq_iff_eq, hbne, ↓reduceIte, BitVec.toNat_udiv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      rw [BitVec.toNat_udiv] at hab; exact (Nat.mod_eq_of_lt hab).symm
  · rw [ofNat64_and_mask64 hw, ofNat64_and_mask64 hw]; apply BitVec.eq_of_toNat_eq
    by_cases hbz : b.toNat = 0
    · simp [BitVec.toNat_umod, hbz, Nat.mod_eq_of_lt ha]
    · have hbne : BitVec.ofNat 64 b.toNat ≠ 0#64 := fun h => hbz (by
        have := congrArg BitVec.toNat h; simpa [Nat.mod_eq_of_lt hb] using this)
      have hab := bv_toNat_lt_64 hw (a % b)
      simp only [beq_iff_eq, hbne, ↓reduceIte, BitVec.toNat_umod, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      rw [BitVec.toNat_umod] at hab; exact (Nat.mod_eq_of_lt hab).symm

private theorem bv64_not_eq {w : Nat} (hw : w ≤ 64) (a : BitVec w) :
    ~~~(BitVec.ofNat 64 a.toNat) &&& mask64 w = BitVec.ofNat 64 (~~~a).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, p3_mask64_bit hj, decide_eq_true hj, Bool.true_and,
    p3_bv_getLsbD_ofNat64 hw, p3_bv_getLsbD_ofNat64 hw, BitVec.getLsbD_not]
  by_cases hjw : j < w <;> simp [hjw]

private theorem p3_ceil32_cases {w : Nat} (hw : w ≤ 64) :
    (w = 0 ∧ (w + 31) / 32 = 0) ∨ (w + 31) / 32 = 1 ∨ (w + 31) / 32 = 2 := by
  by_cases h0 : w = 0
  · exact Or.inl ⟨h0, by rw [h0]⟩
  · by_cases h32 : w ≤ 32
    · right; left
      have hlo : 1 ≤ (w + 31) / 32 := Nat.le_div_iff_mul_le (by decide) |>.mpr
        (by rw [Nat.one_mul]; exact Nat.add_le_add_right (Nat.pos_of_ne_zero h0) 31)
      have hhi : (w + 31) / 32 < 2 := Nat.div_lt_of_lt_mul
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right h32 31) (by decide))
      exact Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo
    · right; right
      have hlo : 2 ≤ (w + 31) / 32 := Nat.le_div_iff_mul_le (by decide) |>.mpr
        (Nat.le_trans (by decide) (Nat.add_le_add_right (Nat.lt_of_not_ge h32) 31))
      have hhi : (w + 31) / 32 < 3 := Nat.div_lt_of_lt_mul
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right hw 31) (by decide))
      exact Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo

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
  rcases p3_ceil32_cases hw with ⟨rfl, h0⟩ | h1 | h2
  · dsimp only; simp only [h0, show ¬ (0 ≥ 1) by decide, show ¬ (0 ≥ 2) by decide, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq; simp [mask64, BitVec.toNat_ofNat, Nat.mod_one]
  · rw [h1] at hread
    have halt : a < u32At bs 4 := by
      have h := ha_bnd (by rw [h1]; decide); rwa [h1] at h
    unfold readConstNatAux at hread; rw [Nat.add_zero, hcw a halt] at hread
    simp only [readConstNatAux, Nat.zero_mul, Nat.zero_add, Option.some.injEq] at hread
    subst hread
    simp only [h1, show 1 ≥ 1 by decide, show ¬ (1 ≥ 2) by decide, ↓reduceIte]
    have hlt32 : u32At bs (cwordsOff (u32At bs 2) + a) < 2 ^ 32 := u32At_lt bs _
    have hltw := Nat.mod_lt (u32At bs (cwordsOff (u32At bs 2) + a)) (Nat.two_pow_pos w)
    have hlt64 := Nat.lt_of_lt_of_le hltw (Nat.pow_le_pow_right (by decide) hw)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_and_mask64 hw, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt (p3_lt64_of_lt32 hlt32),
      Nat.mod_eq_of_lt hlt64]
  · rw [h2] at hread
    have ha2 : a + 2 ≤ u32At bs 4 := h2 ▸ ha_bnd (by rw [h2]; decide)
    have ha1 : a + 1 < u32At bs 4 := ha2
    have ha0 : a < u32At bs 4 := Nat.lt_trans (Nat.lt_succ_self a) ha1
    unfold readConstNatAux at hread; rw [hcw (a + 1) ha1] at hread; dsimp only at hread
    unfold readConstNatAux at hread; rw [Nat.add_zero, hcw a ha0] at hread
    simp only [readConstNatAux, Nat.zero_mul, Nat.zero_add, Option.some.injEq] at hread
    subst hread
    simp only [h2, show 2 ≥ 1 by decide, show 2 ≥ 2 by decide, ↓reduceIte]
    let w0 := u32At bs (cwordsOff (u32At bs 2) + a)
    let w1 := u32At bs (cwordsOff (u32At bs 2) + a + 1)
    have hw0 : w0 < 2 ^ 32 := u32At_lt bs _; have hw1 : w1 < 2 ^ 32 := u32At_lt bs _
    have hw1_sh : w1 * 2 ^ 32 < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hw1 (by decide)) (by decide)
    have hv : ((BitVec.ofNat 32 w0).setWidth 64 |||
        ((BitVec.ofNat 32 w1).setWidth 64 <<< (32 : Nat))).toNat = w1 * u32Bound + w0 := by
      rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw0, Nat.mod_eq_of_lt hw1,
        Nat.mod_eq_of_lt (p3_lt64_of_lt32 hw0), Nat.mod_eq_of_lt (p3_lt64_of_lt32 hw1),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt hw1_sh, ← Nat.shiftLeft_eq,
        nat_or_shl w0 w1 32 hw0, Nat.add_comm]; rfl
    apply BitVec.eq_of_toNat_eq
    rw [toNat_and_mask64 hw, hv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.add_assoc]
    have hltw := Nat.mod_lt (w1 * u32Bound + w0) (Nat.two_pow_pos w)
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hltw (Nat.pow_le_pow_right (by decide) hw))).symm

private theorem replicate_loop_getLsbD {aw b w : Nat} (_hw : w ≤ 64) (_heq : w = aw * b)
    (_haw : 0 < aw) (x : BitVec aw) :
    ∀ k (acc : BitVec 64), k ≤ b →
      (∀ j < 64, acc.getLsbD j = if j < k * aw then x.getLsbD (j % aw) else false) →
      k < b →
      ∀ j < 64, (acc ||| (BitVec.ofNat 64 x.toNat <<< (k * aw))).getLsbD j =
        if j < (k + 1) * aw then x.getLsbD (j % aw) else false := by
  intro k acc _ hacc _ j hj64
  rw [BitVec.getLsbD_or, hacc j hj64, BitVec.getLsbD_shiftLeft]
  by_cases h1 : j < k * aw
  · have h2 : j < (k + 1) * aw := by
      rw [Nat.succ_mul]; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
    simp [h1, h2]
  · have hge_ka : k * aw ≤ j := Nat.le_of_not_lt h1
    by_cases h2 : j < (k + 1) * aw
    · have hsub_lt : j - k * aw < aw := by
        rw [Nat.succ_mul] at h2; exact Nat.sub_lt_left_of_lt_add hge_ka h2
      have hsub64 : j - k * aw < 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj64
      have hmod : j % aw = j - k * aw := by
        have hdecomp : j = (j - k * aw) + k * aw := (Nat.sub_add_cancel hge_ka).symm
        conv => lhs; rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]
      simp [h1, h2, hj64, hsub64, hmod]
    · have hsub_ge : aw ≤ j - k * aw := by
        rw [Nat.succ_mul] at h2; exact Nat.le_sub_of_add_le' (Nat.le_of_not_lt h2)
      simp only [h1, h2, ↓reduceIte, Bool.false_or, hj64, decide_true, Bool.true_and]
      have hlt64 : j - k * aw < 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj64
      rw [BitVec.getLsbD_ofNat]
      simp [hlt64, BitVec.testBit_toNat, BitVec.getLsbD_of_ge x _ hsub_ge]

private theorem bv64_replicate_done {aw b w : Nat} (hw : w ≤ 64) (heq : w = aw * b)
    (x : BitVec aw) (acc : BitVec 64)
    (hacc : ∀ j < 64, acc.getLsbD j = if j < w then x.getLsbD (j % aw) else false) :
    acc &&& mask64 w = BitVec.ofNat 64 (heq ▸ BitVec.replicate b x).toNat := by
  subst heq
  apply BitVec.eq_of_getLsbD_eq; intro j hj64
  rw [BitVec.getLsbD_and, hacc j hj64, p3_mask64_bit hj64, p3_bv_getLsbD_ofNat64 hw,
    BitVec.getLsbD_replicate]
  by_cases hjw : j < aw * b <;> simp [hjw]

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
  | none => rw [hr] at h; cases h | some val => rw [hr] at h; cases h; exact ⟨val, rfl, rfl⟩
private theorem decodeNode_inv_extract {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 2 w a b c = some nd) :
    ∃ bw e, nodes.get? b = some (.bv bw e) ∧ nd = .bv w (.extract a w e) := by
  unfold decodeNode at h
  simp only [show Nat.blt 2 16 = true by rfl, show Nat.blt 2 8 = true by rfl,
    show Nat.blt 2 4 = true by rfl, show Nat.blt 2 2 = false by rfl] at h
  cases hg : nodes.get? b with
  | none => rw [hg] at h; cases h
  | some p => cases p with
    | bool _ => rw [hg] at h; cases h
    | bv bw e => rw [hg] at h; cases h; exact ⟨bw, e, rfl, rfl⟩
private theorem mkBvBin_inv {nodes : BinTree ProgNode} {w a b : Nat} {bop : BVBinOp} {nd : ProgNode}
    (h : mkBvBin nodes w a b bop = some nd) :
    ∃ (lhs rhs : BVExpr w), nodes.get? a = some (.bv w lhs) ∧ nodes.get? b = some (.bv w rhs) ∧
      nd = .bv w (.bin lhs bop rhs) := by
  unfold mkBvBin at h
  cases ha : nodes.get? a with
  | none => rw [ha] at h; cases h
  | some pa => cases pb : nodes.get? b with
    | none => rw [ha, pb] at h; cases pa <;> cases h
    | some pb' =>
      rw [ha, pb] at h
      cases pa with
      | bool _ => cases h
      | bv lw lhs => cases pb' with
        | bool _ => cases h
        | bv rw_ rhs =>
          dsimp only at h
          by_cases hl : lw = w
          · rw [dite_eq_left hl] at h; subst hl
            by_cases hr : rw_ = lw
            · rw [dite_eq_left hr] at h; subst hr; cases h; exact ⟨lhs, rhs, rfl, rfl, rfl⟩
            · rw [dite_eq_right hr] at h; cases h
          · rw [dite_eq_right hl] at h; cases h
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
      by_cases he : ew = w
      · rw [dite_eq_left he] at h; subst he; cases h; exact ⟨e, rfl, rfl⟩
      · rw [dite_eq_right he] at h; cases h
private theorem mkPredBin_inv {nodes : BinTree ProgNode} {w a b : Nat}
    {pred : BVBinPred} {nd : ProgNode} (h : mkPredBin nodes w a b pred = some nd) :
    ∃ (lw : Nat) (lhs rhs : BVExpr lw), nodes.get? a = some (.bv lw lhs) ∧
      nodes.get? b = some (.bv lw rhs) ∧ nd = .bool (.literal (.bin lhs pred rhs)) := by
  unfold mkPredBin at h
  cases hw : Nat.beq w 1 with
  | false => rw [hw] at h; cases h
  | true =>
    rw [hw] at h; dsimp only at h
    cases ha : nodes.get? a with
    | none => rw [ha] at h; cases h
    | some pa => cases pb : nodes.get? b with
      | none => rw [ha, pb] at h; cases pa <;> cases h
      | some pb' =>
        rw [ha, pb] at h
        cases pa with
        | bool _ => cases h
        | bv lw lhs => cases pb' with
          | bool _ => cases h
          | bv rw_ rhs =>
            dsimp only at h
            by_cases he : rw_ = lw
            · rw [dite_eq_left he] at h; subst he; cases h; exact ⟨_, lhs, rhs, rfl, rfl, rfl⟩
            · rw [dite_eq_right he] at h; cases h
private theorem mkGateNode_inv {nodes : BinTree ProgNode} {w a b : Nat} {g : Gate} {nd : ProgNode}
    (h : mkGateNode nodes w a b g = some nd) :
    ∃ (lhs rhs : BVLogicalExpr), nodes.get? a = some (.bool lhs) ∧
      nodes.get? b = some (.bool rhs) ∧ nd = .bool (.gate g lhs rhs) := by
  unfold mkGateNode at h
  cases hw : Nat.beq w 1 with
  | false => rw [hw] at h; cases h
  | true =>
    rw [hw] at h; dsimp only at h
    cases ha : nodes.get? a with
    | none => rw [ha] at h; cases h
    | some pa => cases pb : nodes.get? b with
      | none => rw [ha, pb] at h; cases pa <;> cases h
      | some pb' =>
        rw [ha, pb] at h
        cases pa with
        | bv _ _ => cases h
        | bool lhs => cases pb' with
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
    vals[j] = vals.getD j 0#64 := by simp [List.getD_eq_getElem?_getD, hj]
private theorem child_bv_width_le64 {bs : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hv : ValidBvp1W64 bs) (hp : ParsedBVP1 bs vars cwords nodes prog)
    {j w : Nat} {e : BVExpr w} (hj : j < u32At bs 3) (hg : nodes.get? j = some (.bv w e)) :
    w ≤ 64 ∧ u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * j + 1) = w := by
  obtain ⟨nd, hget, _, hbv, hbo⟩ := hp.nodes_step j hj
  rw [hg, Option.some.injEq] at hget; subst hget
  have hop : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * j) < opEq :=
    Classical.byContradiction fun hge => by
      obtain ⟨_, hcontra⟩ := hbo (Nat.le_of_not_lt hge); cases hcontra
  obtain ⟨_, hweq⟩ := hbv hop; cases hweq; exact ⟨hv.nodes_le64 j hj hop, rfl⟩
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
  | some pa => cases hb : nodes.get? b with
    | none => rw [ha, hb] at h; cases pa <;> cases h
    | some pb =>
      rw [ha, hb] at h
      cases pa with
      | bool _ => cases h
      | bv lw ea => cases pb with
        | bool _ => cases h
        | bv rw_ eb =>
          dsimp only at h
          by_cases heq : w = lw + rw_
          · rw [dite_eq_left heq] at h; cases h; exact ⟨lw, rw_, ea, eb, heq, rfl, rfl, rfl⟩
          · rw [dite_eq_right heq] at h; cases h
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
      dsimp only at h
      by_cases heq : w = aw * b
      · rw [dite_eq_left heq] at h; cases h; exact ⟨aw, ea, heq, rfl, rfl⟩
      · rw [dite_eq_right heq] at h; cases h
private theorem decodeNode_inv_shift {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {op w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes op w a b c = some nd) (hop : op = 19 ∨ op = 20 ∨ op = 21) :
    ∃ (nw : Nat) (ea : BVExpr w) (eb : BVExpr nw),
      nodes.get? a = some (.bv w ea) ∧ nodes.get? b = some (.bv nw eb) ∧
      ((op = 19 → nd = .bv w (BVExpr.shiftLeft ea eb)) ∧
       (op = 20 → nd = .bv w (BVExpr.shiftRight ea eb)) ∧
       (op = 21 → nd = .bv w (BVExpr.arithShiftRight ea eb))) := by
  have hsh : ∀ {f : ∀ {m n : Nat}, BVExpr m → BVExpr n → BVExpr m},
      (match nodes.get? a, nodes.get? b with
       | some (.bv lw ea), some (.bv _ eb) =>
           if h' : lw = w then some (.bv w (f (h' ▸ ea) eb)) else none
       | _, _ => none) = some nd →
      ∃ (nw : Nat) (ea : BVExpr w) (eb : BVExpr nw),
        nodes.get? a = some (.bv w ea) ∧ nodes.get? b = some (.bv nw eb) ∧
        nd = .bv w (f ea eb) := by
    intro f hm
    cases ha : nodes.get? a with
    | none => rw [ha] at hm; cases hm
    | some pa => cases pb : nodes.get? b with
      | none => rw [ha, pb] at hm; cases pa <;> cases hm
      | some pb' =>
        rw [ha, pb] at hm
        cases pa with
        | bool _ => cases hm
        | bv lw ea => cases pb' with
          | bool _ => cases hm
          | bv _ eb =>
            dsimp only at hm
            by_cases hl : lw = w
            · rw [dite_eq_left hl] at hm; subst hl; cases hm; exact ⟨_, ea, eb, rfl, rfl, rfl⟩
            · rw [dite_eq_right hl] at hm; cases hm
  rcases hop with rfl | rfl | rfl <;> unfold decodeNode at h
  · simp only [show Nat.blt 19 16 = false by rfl, show Nat.blt 19 24 = true by rfl,
      show Nat.blt 19 20 = true by rfl, show Nat.blt 19 18 = false by rfl] at h
    obtain ⟨nw, ea, eb, ha, hb, rfl⟩ := hsh h
    exact ⟨nw, ea, eb, ha, hb, fun _ => rfl, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  · simp only [show Nat.blt 20 16 = false by rfl, show Nat.blt 20 24 = true by rfl,
      show Nat.blt 20 20 = false by rfl, show Nat.blt 20 22 = true by rfl] at h
    obtain ⟨nw, ea, eb, ha, hb, rfl⟩ := hsh h
    exact ⟨nw, ea, eb, ha, hb, fun h => absurd h (by decide), fun _ => rfl,
      fun h => absurd h (by decide)⟩
  · simp only [show Nat.blt 21 16 = false by rfl, show Nat.blt 21 24 = true by rfl,
      show Nat.blt 21 20 = false by rfl, show Nat.blt 21 22 = true by rfl] at h
    obtain ⟨nw, ea, eb, ha, hb, rfl⟩ := hsh h
    exact ⟨nw, ea, eb, ha, hb, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => rfl⟩
private theorem decodeNode_inv_eq {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 22 w a b c = some nd) :
    ∃ (lw : Nat) (lhs rhs : BVExpr lw), nodes.get? a = some (.bv lw lhs) ∧
      nodes.get? b = some (.bv lw rhs) ∧ nd = .bool (.literal (.bin lhs .eq rhs)) := by
  unfold decodeNode at h
  simp only [show Nat.blt 22 16 = false by rfl, show Nat.blt 22 24 = true by rfl,
    show Nat.blt 22 20 = false by rfl, show Nat.blt 22 22 = false by rfl] at h
  exact mkPredBin_inv h
private theorem decodeNode_inv_ult {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 23 w a b c = some nd) :
    ∃ (lw : Nat) (lhs rhs : BVExpr lw), nodes.get? a = some (.bv lw lhs) ∧
      nodes.get? b = some (.bv lw rhs) ∧ nd = .bool (.literal (.bin lhs .ult rhs)) := by
  unfold decodeNode at h
  simp only [show Nat.blt 23 16 = false by rfl, show Nat.blt 23 24 = true by rfl,
    show Nat.blt 23 20 = false by rfl, show Nat.blt 23 22 = false by rfl] at h
  exact mkPredBin_inv h
private theorem decodeNode_inv_gate {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {op w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes op w a b c = some nd)
    (hop : op = 27 ∨ op = 28 ∨ op = 29 ∨ op = 30) :
    ∃ (lhs rhs : BVLogicalExpr), nodes.get? a = some (.bool lhs) ∧
      nodes.get? b = some (.bool rhs) ∧
      ((op = 27 → nd = .bool (.gate .and lhs rhs)) ∧ (op = 28 → nd = .bool (.gate .xor lhs rhs)) ∧
       (op = 29 → nd = .bool (.gate .beq lhs rhs)) ∧
       (op = 30 → nd = .bool (.gate .or lhs rhs))) := by
  rcases hop with rfl | rfl | rfl | rfl <;> unfold decodeNode at h
  · simp only [show Nat.blt 27 16 = false by rfl, show Nat.blt 27 24 = false by rfl,
      show Nat.blt 27 28 = true by rfl, show Nat.blt 27 26 = false by rfl] at h
    obtain ⟨ea, eb, ha, hb, rfl⟩ := mkGateNode_inv h
    exact ⟨ea, eb, ha, hb, fun _ => rfl, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · simp only [show Nat.blt 28 16 = false by rfl, show Nat.blt 28 24 = false by rfl,
      show Nat.blt 28 28 = false by rfl, show Nat.blt 28 30 = true by rfl] at h
    obtain ⟨ea, eb, ha, hb, rfl⟩ := mkGateNode_inv h
    exact ⟨ea, eb, ha, hb, fun h => absurd h (by decide), fun _ => rfl,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · simp only [show Nat.blt 29 16 = false by rfl, show Nat.blt 29 24 = false by rfl,
      show Nat.blt 29 28 = false by rfl, show Nat.blt 29 30 = true by rfl] at h
    obtain ⟨ea, eb, ha, hb, rfl⟩ := mkGateNode_inv h
    exact ⟨ea, eb, ha, hb, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => rfl, fun h => absurd h (by decide)⟩
  · simp only [show Nat.blt 30 16 = false by rfl, show Nat.blt 30 24 = false by rfl,
      show Nat.blt 30 28 = false by rfl, show Nat.blt 30 30 = false by rfl] at h
    obtain ⟨ea, eb, ha, hb, rfl⟩ := mkGateNode_inv h
    exact ⟨ea, eb, ha, hb, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun _ => rfl⟩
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
      rw [ha] at h; cases pa with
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
  | true => rw [hc2] at h; cases h; exact ⟨Nat.blt_eq.mp (Bool.and_eq_true _ _ |>.mp hc2).2, rfl⟩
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
      rw [ha] at h; cases pa with | bv _ _ => cases h | bool ea => cases h; exact ⟨ea, rfl, rfl⟩
private theorem decodeNode_inv_ite {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {w a b c : Nat} {nd : ProgNode}
    (h : decodeNode vars cwords nodes 31 w a b c = some nd) :
    ∃ ea eb ec : BVLogicalExpr, nodes.get? a = some (.bool ea) ∧
      nodes.get? b = some (.bool eb) ∧ nodes.get? c = some (.bool ec) ∧
      nd = .bool (.ite ea eb ec) := by
  unfold decodeNode at h
  simp only [show Nat.blt 31 16 = false by rfl, show Nat.blt 31 24 = false by rfl,
    show Nat.blt 31 28 = false by rfl, show Nat.blt 31 30 = false by rfl] at h
  cases hw1 : Nat.beq w 1 with
  | false => rw [hw1] at h; cases h
  | true =>
    rw [hw1] at h; dsimp only at h
    cases ha : nodes.get? a with
    | none => rw [ha] at h; cases h
    | some pa => cases hb : nodes.get? b with
      | none => rw [ha, hb] at h; cases pa <;> cases h
      | some pb => cases hc : nodes.get? c with
        | none => rw [ha, hb, hc] at h; cases pa <;> cases pb <;> cases h
        | some pc =>
          rw [ha, hb, hc] at h
          cases pa with
          | bv _ _ => cases h
          | bool ea => cases pb with
            | bv _ _ => cases h
            | bool eb => cases pc with
              | bv _ _ => cases h | bool ec => cases h; exact ⟨ea, eb, ec, rfl, rfl, rfl, rfl⟩

/-! ## 3. Split WP Proofs: `ev_node_bv_wp`, `ev_node_bool_wp`, & `ev_node_val_wp` -/

private theorem bv_op_eq {bs : List UInt8} {idx k : Nat}
    (h : BitVec.ofNat 32 (u32At bs idx) = BitVec.ofNat 32 k) (hk : k < 2 ^ 32 := by decide) :
    u32At bs idx = k := by
  have h1 := congrArg BitVec.toNat h
  rw [bv32_u32At_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at h1; exact h1
private theorem nd_idx_base {ndOff : BitVec 64} {i : BitVec 32} {nw0 : Nat}
    (hndOff : ndOff.toNat = nw0) (hfit : nw0 + 5 * i.toNat + 5 < 2 ^ 40) :
    (ndOff + BitVec.setWidth 64 i * 5#64).toNat = nw0 + 5 * i.toNat ∧
    (ndOff + BitVec.setWidth 64 i * 5#64 + 1#64).toNat = nw0 + 5 * i.toNat + 1 ∧
    (ndOff + BitVec.setWidth 64 i * 5#64 + 2#64).toNat = nw0 + 5 * i.toNat + 2 ∧
    (ndOff + BitVec.setWidth 64 i * 5#64 + 3#64).toNat = nw0 + 5 * i.toNat + 3 ∧
    (ndOff + BitVec.setWidth 64 i * 5#64 + 4#64).toNat = nw0 + 5 * i.toNat + 4 := by
  have h5i : 5 * i.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ nw0) (Nat.le_add_right _ 5))
      (p3_lt64_of_lt40 hfit)
  have hmul5 : (BitVec.setWidth 64 i * 5#64).toNat = 5 * i.toNat := by
    rw [BitVec.toNat_mul, p3_zext64_toNat, show (5#64 : BitVec 64).toNat = 5 from rfl,
      Nat.mul_comm, Nat.mod_eq_of_lt h5i]
  have h0 : (ndOff + BitVec.setWidth 64 i * 5#64).toNat = nw0 + 5 * i.toNat := by
    rw [BitVec.toNat_add, hndOff, hmul5]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ 5) (p3_lt64_of_lt40 hfit))
  have hk : ∀ d ≤ 5, (ndOff + BitVec.setWidth 64 i * 5#64 + BitVec.ofNat 64 d).toNat =
      nw0 + 5 * i.toNat + d := fun d hd => by
    rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hd (by decide))]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hd _) (p3_lt64_of_lt40 hfit))
  exact ⟨h0, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide), hk 4 (by decide)⟩
private theorem nd_idx_u32_add1 {ndOff : BitVec 64} {bs : List UInt8} {nw0 k : Nat}
    (hndOff : ndOff.toNat = nw0) (hfit : nw0 + 5 * u32At bs k + 1 < 2 ^ 40) :
    (ndOff + BitVec.setWidth 64 (BitVec.ofNat 32 (u32At bs k)) * 5#64 + 1#64).toNat =
      nw0 + 5 * u32At bs k + 1 := by
  have h5k : 5 * u32At bs k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ nw0) (Nat.le_add_right _ 1))
      (p3_lt64_of_lt40 hfit)
  have h0 : nw0 + 5 * u32At bs k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ 1) (p3_lt64_of_lt40 hfit)
  rw [BitVec.toNat_add, BitVec.toNat_add, hndOff, BitVec.toNat_mul, p3_zext64_toNat,
    bv32_u32At_toNat, show (5#64 : BitVec 64).toNat = 5 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt h5k, Nat.mod_eq_of_lt h0, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (p3_lt64_of_lt40 hfit)]
private theorem bv_const_nw {w : Nat} (hw : w ≤ 64) :
    ((BitVec.setWidth 64 (BitVec.ofNat 32 w) + 31#64) >>> (5 : Nat)).toNat = (w + 31) / 32 := by
  have hw31 : w + 31 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_right hw 31) (by decide)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, p3_zext64_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (p3_lt32_of_le64 hw), show (31#64 : BitVec 64).toNat = 31 from rfl,
    Nat.mod_eq_of_lt hw31, Nat.shiftRight_eq_div_pow]
private theorem bv_cw_idx0 {cwOff : BitVec 64} {nv a : Nat}
    (hcw : cwOff.toNat = cwordsOff nv) (ha32 : a < 2 ^ 32) (hfit : cwordsOff nv + a < 2 ^ 40) :
    (cwOff + BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat = cwordsOff nv + a := by
  rw [BitVec.toNat_add, hcw, p3_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha32,
    Nat.mod_eq_of_lt (p3_lt64_of_lt40 hfit)]
private theorem bv_cw_idx1 {cwOff : BitVec 64} {nv a : Nat}
    (hcw : cwOff.toNat = cwordsOff nv) (ha32 : a < 2 ^ 32)
    (hfit : cwordsOff nv + a + 1 < 2 ^ 40) :
    (cwOff + BitVec.setWidth 64 (BitVec.ofNat 32 a) + 1#64).toNat = cwordsOff nv + a + 1 := by
  rw [BitVec.toNat_add, bv_cw_idx0 hcw ha32 (Nat.lt_of_le_of_lt (Nat.le_add_right _ 1) hfit),
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (p3_lt64_of_lt40 hfit)]
private theorem bv_rep_sh_eq {k : BitVec 32} {aw w : Nat} (hw : w ≤ 64) (haw : aw ≤ 64)
    (hka : k.toNat * aw < w) :
    (BitVec.setWidth 64 k * BitVec.setWidth 64 (BitVec.ofNat 32 aw)).toNat = k.toNat * aw ∧
    (BitVec.setWidth 64 k * BitVec.setWidth 64 (BitVec.ofNat 32 aw)).toNat % 64 = k.toNat * aw := by
  have hlt64 : k.toNat * aw < 64 := Nat.lt_of_lt_of_le hka hw
  have heq : (BitVec.setWidth 64 k * BitVec.setWidth 64 (BitVec.ofNat 32 aw)).toNat =
      k.toNat * aw := by
    rw [BitVec.toNat_mul, p3_zext64_toNat, p3_zext64_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (p3_lt32_of_le64 haw),
      Nat.mod_eq_of_lt (Nat.lt_trans hlt64 (by decide))]
  exact ⟨heq, by rw [heq, Nat.mod_eq_of_lt hlt64]⟩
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
private theorem ev_bv_bin_spec_of_ctx {progBs : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {varVals vals : List (BitVec 64)} {i : Nat} {nd : ProgNode}
    {va vb : BitVec 64} {mem : Mem 64} {Q : Post [i64]} {X : XPost}
    (hvn : validNodeAt progBs (u32At progBs 2) (u32At progBs 4) i = true)
    (hw64 : u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 1) ≤ 64)
    (hpr : ∀ j < i, NodeValOk nodes (mkAssignment progBs varVals) vals j)
    (hget : nodes.get? i = some nd)
    (hdec : decodeNode vars cwords nodes
      (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i))
      (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 1))
      (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 2))
      (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 3))
      (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 4)) = some nd)
    (hop_lo : 3 ≤ u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i))
    (hop_hi : u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i) ≤ 9)
    (hva_eq : va = vals.getD
      (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 2)) 0#64)
    (hvb_eq : vb = vals.getD
      (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 3)) 0#64)
    (hQ : ∀ res : BitVec 64,
      (match nodes.get? i with
       | some (.bv _ e) => res = BitVec.ofNat 64 (e.eval (mkAssignment progBs varVals)).toNat
       | some (.bool e) => res = if e.eval (mkAssignment progBs varVals) then 1#64 else 0#64
       | none => True) → Q (res, ()) mem) :
    evBvBinSpec
      (BitVec.ofNat 32 (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i)),
       BitVec.ofNat 32 (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 1)),
       va, vb, ()) mem Q X := by
  let baseN := nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i
  let env := mkAssignment progBs varVals
  have hop_n := bv32_u32At_toNat progBs baseN; have hw_n := bv32_u32At_toNat progBs (baseN + 1)
  have hab_lt := (validNodeAt_children hvn).2.2.2.2.1 ⟨hop_lo, hop_hi⟩
  refine ⟨by rwa [hw_n], by rw [hop_n]; exact hop_lo, by rw [hop_n]; exact hop_hi,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro he; rw [hop_n] at he; rw [show u32At progBs baseN = _ from he] at hdec
    unfold decodeNode at hdec; dsimp only at hdec
    obtain ⟨lhs, rhs, hag, hbg, rfl⟩ := mkBvBin_inv hdec
    have hva := nodeValOk_bv (hpr _ hab_lt.1) hag; have hvb := nodeValOk_bv (hpr _ hab_lt.2) hbg
    apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVExpr.eval, BVBinOp.eval]
    rw [hw_n, hva_eq, hvb_eq, hva, hvb]
    have hbin := bv64_bin_eq hw64 (lhs.eval env) (rhs.eval env)
    first
      | exact hbin.1 | exact hbin.2.1 | exact hbin.2.2.1 | exact hbin.2.2.2.1
      | exact hbin.2.2.2.2.1 | exact hbin.2.2.2.2.2.1 | exact hbin.2.2.2.2.2.2

private theorem ev_bv_un_spec_of_ctx {progBs : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {varVals vals : List (BitVec 64)} {i : Nat} {nd : ProgNode}
    {va : BitVec 64} {mem : Mem 64} {Q : Post [i64]} {X : XPost}
    (hvn : validNodeAt progBs (u32At progBs 2) (u32At progBs 4) i = true)
    (hw64 : u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 1) ≤ 64)
    (hpr : ∀ j < i, NodeValOk nodes (mkAssignment progBs varVals) vals j)
    (hget : nodes.get? i = some nd)
    (hdec : decodeNode vars cwords nodes
      (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i))
      (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 1))
      (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 2))
      (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 3))
      (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 4)) = some nd)
    (hop_lo : 10 ≤ u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i))
    (hop_hi : u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i) ≤ 16)
    (hva_eq : va = vals.getD
      (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 2)) 0#64)
    (hQ : ∀ res : BitVec 64,
      (match nodes.get? i with
       | some (.bv _ e) => res = BitVec.ofNat 64 (e.eval (mkAssignment progBs varVals)).toNat
       | some (.bool e) => res = if e.eval (mkAssignment progBs varVals) then 1#64 else 0#64
       | none => True) → Q (res, ()) mem) :
    evBvUnSpec
      (BitVec.ofNat 32 (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i)),
       BitVec.ofNat 32 (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 1)),
       va,
       BitVec.ofNat 32 (u32At progBs (nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i + 3)),
       ()) mem Q X := by
  let baseN := nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i
  let env := mkAssignment progBs varVals
  have hop_n := bv32_u32At_toNat progBs baseN; have hw_n := bv32_u32At_toNat progBs (baseN + 1)
  have hb_n := bv32_u32At_toNat progBs (baseN + 3)
  have ha_lt := (validNodeAt_children hvn).2.2.2.2.2.1 ⟨hop_lo, hop_hi⟩
  refine ⟨by rwa [hw_n], by rw [hop_n]; exact hop_lo, by rw [hop_n]; exact hop_hi,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro he; rw [hop_n] at he; rw [show u32At progBs baseN = _ from he] at hdec
    unfold decodeNode at hdec; dsimp only at hdec
    obtain ⟨ea, hag, rfl⟩ := mkBvUn_inv hdec
    have hva := nodeValOk_bv (hpr _ ha_lt) hag
    apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVExpr.eval, BVUnOp.eval]
    rw [hw_n, hva_eq, hva]; (try rw [hb_n])
    first
      | exact bv64_not_eq hw64 (ea.eval env)
      | exact evRotl64_eq hw64 (ea.eval env) _
      | exact evRotr64_eq hw64 (ea.eval env) _
      | exact evAshr64_eq hw64 (ea.eval env) _
      | exact evRev64_eq hw64 (ea.eval env)
      | exact evClz64_eq hw64 (ea.eval env)
      | exact evCpop64_eq hw64 (ea.eval env)

private theorem p3_idx64_addr {ptr : BitVec 64} {idx : Nat} (h32 : idx < 2 ^ 32) :
    ptr + (BitVec.ofNat 32 idx).setWidth 64 * 8#64 = ptr + BitVec.ofNat 64 (i64.bytes * idx) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, p3_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32,
    show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm, BitVec.toNat_ofNat]; rfl

private theorem wp_idx_load64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr : BitVec 64} {xs : List (BitVec 64)} {F : Mem 64 → Prop} {mem : Mem 64}
    (hm : (array (t := i64) ptr xs ⋆ F) mem)
    {idx : Nat} (hidx : idx < xs.length) (h32 : idx < 2 ^ 32)
    {k : BitVec 64 → Expr Val Cont rs}
    (hk : wp Γ Q X (k (xs.getD idx 0#64)) mem) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var (BitVec.ofNat 32 idx), ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 8#64, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var ptr, .var p2.1, ())⟩ fun p3 =>
      .load i64 (.var p3.1) k) mem := by
  have hld : loadVal mem i64 (ptr + (BitVec.ofNat 32 idx).setWidth 64 * 8#64) =
      some (xs.getD idx 0#64) := by
    rw [p3_idx64_addr h32, ← vals_getElem_eq_getD hidx]
    exact loadVal_array (by decide) hidx hm
  exact head_wp_zext (w := 64) (va := BitVec.ofNat 32 idx) rfl (by decide) <|
    head_wp_mul (va := (BitVec.ofNat 32 idx).setWidth 64) (vb := 8#64) rfl rfl <|
    head_wp_add (va := ptr) (vb := (BitVec.ofNat 32 idx).setWidth 64 * 8#64) rfl rfl <|
    head_wp_load (addr := ptr + (BitVec.ofNat 32 idx).setWidth 64 * 8#64) rfl hld hk

private theorem wp_ev_rd32_at {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {hint : InlineHint}
    (hRd : Γ.Has "ev_rd32" evRd32Spec) {pArg idx : Arg Val i64} {vp vidx : BitVec 64} {off : Nat}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hp : pArg.val = vp) (hi : idx.val = vidx)
    (hm : (bytes vp bs ⋆ R) m) (hoff : vidx.toNat = off)
    (hfit : 4 * off + 4 ≤ bs.length) (hlen : bs.length < 2 ^ 40)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32At bs off), ())) m) :
    wp Γ Q X (.call "ev_rd32" (as := [i64, i64]) (bs := [i32]) (hint := hint) (pArg, idx, ()) k)
      m := by
  subst hp hi
  exact wp_call_of_spec _ _ (hRd (pArg.val, idx.val, ()) m _ X
    ⟨bs, R, hm, by rwa [hoff], Nat.lt_trans hlen (by decide), by rwa [hoff]⟩)

private theorem wp_join_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {body : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (h : ∀ J : Cont [i64], (∀ r m', Q (r, ()) m' → J (r, ()) m') → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons (fun p : Tup Val [i64] => .ret (.var p.1, ())) .nil) body)
      m :=
  wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ())) (fun r m' => Q (r, ()) m')
    (fun _ _ _ hq => by rw [Blocks.get_here]; exact head_wp_ret rfl hq) h

public theorem ev_node_bv_wp (Γ : Env)
    (hRd : Γ.Has "ev_rd32" evRd32Spec) (hMask : Γ.Has "ev_mask64" evMask64Spec)
    (hBin : Γ.Has "ev_bv_bin" evBvBinSpec) (hUn : Γ.Has "ev_bv_un" evBvUnSpec)
    (hAshr : Γ.Has "ev_ashr64" evAshr64Spec) :
    ∀ xs m Q X, evNodeBvSpec xs m Q X → Func.wp Γ ev_node_bv_body xs m Q X := by
  rintro ⟨progPtr, cwOff, ndOff, varValsPtr, valsPtr, i, ⟨⟩⟩ mem Q X
    ⟨progBs, vars, cwords, nodes, prog, varVals, vals, R,
      hm, hv64, hp, hc0, hpf, hcw, hnd, hvl, hilt, hltEq, hpr, hQ⟩
  dsimp only [Func.wp, ev_node_bv_body]
  let nv := u32At progBs 2; let nn := u32At progBs 3; let nc := u32At progBs 4
  let nw0 := nodesOff nv nc; let baseN := nw0 + 5 * i.toNat; let env := mkAssignment progBs varVals
  have htot := hv64.valid.total_len; have hvn := hv64.valid.nodes_ok i.toNat hilt
  have hw64 : u32At progBs (baseN + 1) ≤ 64 := hv64.nodes_le64 i.toNat hilt hltEq
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step i.toNat hilt
  have ⟨_, h4fit, hfit40⟩ := p3_nodes_total_bound htot hpf hilt
  have ⟨hb0, hb1, hb2, hb3, _⟩ := nd_idx_base (i := i) hnd hfit40
  have hMF := p3_sep_pull4_1 hm; have hMVar := p3_sep_pull4_2 hm; have hMV := p3_sep_pull4_3 hm
  let op := u32At progBs baseN; let w := u32At progBs (baseN + 1)
  let a := u32At progBs (baseN + 2); let b := u32At progBs (baseN + 3)
  have hop_lt32 : op < 2 ^ 32 := u32At_lt progBs baseN
  have hw_lt32 : w < 2 ^ 32 := u32At_lt progBs (baseN + 1)
  have ha_lt32 : a < 2 ^ 32 := u32At_lt progBs (baseN + 2)
  have hb_lt32 : b < 2 ^ 32 := u32At_lt progBs (baseN + 3)
  have hop_n := bv32_u32At_toNat progBs baseN; have hw_n := bv32_u32At_toNat progBs (baseN + 1)
  have ha_n := bv32_u32At_toNat progBs (baseN + 2); have hb_n := bv32_u32At_toNat progBs (baseN + 3)
  refine head_wp_zext (w := 64) (va := i) rfl (by decide) <|
    head_wp_mul (va := i.setWidth 64) (vb := 5#64) rfl rfl <|
    head_wp_add (va := ndOff) (vb := i.setWidth 64 * 5#64) rfl rfl <|
    wp_ev_rd32_at (off := baseN) hRd rfl rfl hMF hb0 (p3_rd_fit0 h4fit) hpf <|
    head_wp_add (va := ndOff + i.setWidth 64 * 5#64) (vb := 1#64) rfl rfl <|
    wp_ev_rd32_at (off := baseN + 1) hRd rfl rfl hMF hb1
      (p3_rd_fit (k := 1) h4fit (by decide)) hpf <|
    head_wp_add (va := ndOff + i.setWidth 64 * 5#64) (vb := 2#64) rfl rfl <|
    wp_ev_rd32_at (off := baseN + 2) hRd rfl rfl hMF hb2
      (p3_rd_fit (k := 2) h4fit (by decide)) hpf <|
    head_wp_add (va := ndOff + i.setWidth 64 * 5#64) (vb := 3#64) rfl rfl <|
    wp_ev_rd32_at (off := baseN + 3) hRd rfl rfl hMF hb3
      (p3_rd_fit (k := 3) h4fit (by decide)) hpf ?_
  refine head_wp_call (vs := (BitVec.ofNat 32 w, ())) rfl <| hMask _ _ _ _ ?_
  dsimp only [evMask64Spec]; rw [hw_n]
  -- op == 0 (VAR)
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 0#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 0#32)) rfl (fun h0 => ?_) fun hn0 => ?_
  · have hop0 : op = 0 := bv_op_eq (beq_iff_eq.mp h0)
    have ha_lt : a < nv := ((validNodeAt_children hvn).2.1 hop0).1
    rw [show u32At progBs baseN = 0 from hop0] at hdec
    obtain ⟨ve, hvg, hvw, rfl⟩ := decodeNode_inv_var hdec
    have hveq := hp.vars_get a ha_lt; rw [hvg, Option.some.injEq] at hveq; subst hveq
    refine wp_idx_load64 hMVar (hc0.1.symm ▸ ha_lt) ha_lt32 <|
      head_wp_and (va := varVals.getD a 0#64) (vb := mask64 w) rfl rfl <| head_wp_ret rfl ?_
    apply hQ; rw [hget]; exact bv_var_eval_eq hc0 ha_lt hw64 hvw
  have hne0 : op ≠ 0 := fun h => by
    rw [h] at hn0; exact Bool.noConfusion hn0
  -- op == 1 (CONST)
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 1#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 1#32)) rfl (fun h1 => ?_) fun hn1 => ?_
  · have hop1 : op = 1 := bv_op_eq (beq_iff_eq.mp h1)
    rw [show u32At progBs baseN = 1 from hop1] at hdec
    obtain ⟨val, hread, rfl⟩ := decodeNode_inv_const hdec
    have ha_bnd : (w + 31) / 32 > 0 → a + (w + 31) / 32 ≤ nc := fun hp' => by
      have ⟨h1, h2⟩ := (validNodeAt_children hvn).2.2.1 hop1 hp'
      have h3 := Nat.add_le_add_left h2 a; rwa [Nat.add_sub_of_le h1] at h3
    have hval_eq := readConstNatAux_val hp.cwords_get hw64 ha_bnd hread
    refine head_wp_zext (w := 64) (va := BitVec.ofNat 32 w) rfl (by decide) <|
      head_wp_add (va := (BitVec.ofNat 32 w).setWidth 64) (vb := 31#64) rfl rfl <|
      head_wp_sext (w := 64) (va := 5#32) rfl (by decide) <|
      head_wp_lshr_imm (va := (BitVec.ofNat 32 w).setWidth 64 + 31#64) rfl
        (p3_sext_32_64 5 (by decide)) ?_
    let nw64 := ((BitVec.ofNat 32 w).setWidth 64 + 31#64) >>> (5 : Nat)
    have hnw_nat : nw64.toNat = (w + 31) / 32 := bv_const_nw hw64
    refine wp_join_state (ts := [i64]) (fun v0 : BitVec 64 => (v0, ()))
      (fun v0 m0 => mem = m0 ∧ v0 = if (w + 31) / 32 ≥ 1 then
        (BitVec.ofNat 32 (u32At progBs (cwordsOff nv + a))).setWidth 64 else 0#64)
      (fun _ v0 m0 ⟨rfl, hv0⟩ => by
        rw [Blocks.get_here]
        refine wp_join_state (ts := [i64]) (fun v1 : BitVec 64 => (v1, ()))
          (fun v1 m1 => mem = m1 ∧ v1 = if (w + 31) / 32 ≥ 2 then
            v0 ||| ((BitVec.ofNat 32 (u32At progBs (cwordsOff nv + a + 1))).setWidth 64
              <<< (32 : Nat)) else v0)
          (fun _ v1 m1 ⟨rfl, hv1⟩ => by
            rw [Blocks.get_here]
            refine head_wp_and (va := v1) (vb := mask64 w) rfl rfl <| head_wp_ret rfl ?_
            apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVExpr.eval]
            rw [hv1, hv0]; exact hval_eq)
          fun J1 hJ1 =>
            head_wp_cmp_uge (va := nw64) (vb := 2#64) rfl rfl <|
            head_wp_jnz (vc := (2#64).ule nw64) rfl (fun hc => by
              have hnw2 : 2 ≤ (w + 31) / 32 := by
                have h := of_decide_eq_true (p3_bv64_ule ▸ hc); rwa [hnw_nat] at h
              have ha1 : a + 1 < nc := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) a)
                (Nat.le_trans (Nat.add_le_add_left hnw2 a)
                  (ha_bnd (Nat.lt_of_lt_of_le (by decide) hnw2)))
              have ⟨hfit1, h4c1⟩ := p3_cw_bound htot hpf ha1
              refine head_wp_zext (w := 64) (va := BitVec.ofNat 32 a) rfl (by decide) <|
                head_wp_add (va := cwOff) (vb := (BitVec.ofNat 32 a).setWidth 64) rfl rfl <|
                head_wp_add (va := cwOff + (BitVec.ofNat 32 a).setWidth 64) (vb := 1#64) rfl rfl <|
                wp_ev_rd32_at (off := cwordsOff nv + a + 1) hRd rfl rfl hMF
                  (bv_cw_idx1 hcw ha_lt32 hfit1) h4c1 hpf <|
                head_wp_zext (w := 64) (va := BitVec.ofNat 32 (u32At progBs (cwordsOff nv + a + 1)))
                  rfl (by decide) <|
                head_wp_sext (w := 64) (va := 32#32) rfl (by decide) <|
                head_wp_shl_imm
                  (va := (BitVec.ofNat 32 (u32At progBs (cwordsOff nv + a + 1))).setWidth 64)
                  rfl (p3_sext_32_64 32 (by decide)) <|
                head_wp_or (va := v0) (vb := (BitVec.ofNat 32
                    (u32At progBs (cwordsOff nv + a + 1))).setWidth 64 <<< (32 : Nat))
                  rfl rfl <| head_wp_jump rfl rfl (hJ1 _ mem ⟨rfl, by simp [hnw2]⟩))
            fun hc => head_wp_jump rfl rfl (hJ1 _ mem ⟨rfl, by
              have hnw2 : ¬ 2 ≤ (w + 31) / 32 := by
                have h := of_decide_eq_false (p3_bv64_ule ▸ hc); rwa [hnw_nat] at h
              simp [hnw2]⟩))
      fun J0 hJ0 =>
        head_wp_cmp_uge (va := nw64) (vb := 1#64) rfl rfl <|
        head_wp_jnz (vc := (1#64).ule nw64) rfl (fun hc => by
          have hnw1 : 1 ≤ (w + 31) / 32 := by
            have h := of_decide_eq_true (p3_bv64_ule ▸ hc); rwa [hnw_nat] at h
          have ha0 : a + 0 < nc := by
            rw [Nat.add_zero]
            exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a)
              (Nat.le_trans (Nat.add_le_add_left hnw1 a) (ha_bnd hnw1))
          have ⟨hfit0, h4c0⟩ := p3_cw_bound htot hpf ha0
          rw [Nat.add_zero] at hfit0 h4c0
          refine head_wp_zext (w := 64) (va := BitVec.ofNat 32 a) rfl (by decide) <|
            head_wp_add (va := cwOff) (vb := (BitVec.ofNat 32 a).setWidth 64) rfl rfl <|
            wp_ev_rd32_at (off := cwordsOff nv + a) hRd rfl rfl hMF (bv_cw_idx0 hcw ha_lt32 hfit0)
              h4c0 hpf <|
            head_wp_zext (w := 64) (va := BitVec.ofNat 32 (u32At progBs (cwordsOff nv + a)))
              rfl (by decide) <| head_wp_jump rfl rfl (hJ0 _ mem ⟨rfl, by simp [hnw1]⟩))
        fun hc => head_wp_jump rfl rfl (hJ0 _ mem ⟨rfl, by
          have hnw1 : ¬ 1 ≤ (w + 31) / 32 := by
            have h := of_decide_eq_false (p3_bv64_ule ▸ hc); rwa [hnw_nat] at h
          simp [hnw1]⟩)
  have hne1 : op ≠ 1 := fun h => by rw [h] at hn1; exact Bool.noConfusion hn1
  -- op == 2 (EXTRACT)
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 2#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 2#32)) rfl (fun h2 => ?_) fun hn2 => ?_
  · have hop2 : op = 2 := bv_op_eq (beq_iff_eq.mp h2)
    rw [show u32At progBs baseN = 2 from hop2] at hdec
    obtain ⟨bw, eb, hbg, rfl⟩ := decodeNode_inv_extract hdec
    have hb_lt : b < i.toNat := (validNodeAt_children hvn).2.2.2.1 hop2
    have hb_nn : b < nn := Nat.lt_trans hb_lt hilt
    have ⟨hbw64, _⟩ := child_bv_width_le64 hv64 hp hb_nn hbg
    refine head_wp_cmp_uge (va := BitVec.ofNat 32 a) (vb := 64#32) rfl rfl <|
      head_wp_jnz (vc := (64#32).ule (BitVec.ofNat 32 a)) rfl (fun ha64_b => head_wp_ret rfl ?_)
        fun ha64_b => ?_
    · have ha64 : 64 ≤ a := by
        have h := of_decide_eq_true (p3_bv32_ule ▸ ha64_b); rwa [ha_n] at h
      apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVExpr.eval]
      simpa [ha64] using bv64_extract_eq (start := a) hbw64 hw64 (eb.eval env)
    · have ha64 : ¬ 64 ≤ a := by
        have h := of_decide_eq_false (p3_bv32_ule ▸ ha64_b); rwa [ha_n] at h
      have ha_mod : ((BitVec.ofNat 32 a).setWidth 64).toNat % 64 = a := by
        rw [p3_zext64_toNat, ha_n, Nat.mod_eq_of_lt (Nat.lt_of_not_ge ha64)]
      refine wp_idx_load64 hMV (hvl.symm ▸ hb_nn) hb_lt32 <|
        head_wp_zext (w := 64) (va := BitVec.ofNat 32 a) rfl (by decide) <|
        head_wp_lshr_imm (va := vals.getD b 0#64) rfl ha_mod <|
        head_wp_and (va := vals.getD b 0#64 >>> a) (vb := mask64 w) rfl rfl <| head_wp_ret rfl ?_
      apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVExpr.eval]
      rw [nodeValOk_bv (hpr b hb_lt) hbg]
      simpa [ha64] using bv64_extract_eq (start := a) hbw64 hw64 (eb.eval env)
  have hne2 : op ≠ 2 := fun h => by rw [h] at hn2; exact Bool.noConfusion hn2
  -- op <= 9 (BINOP 3..9)
  refine head_wp_cmp_ule (va := BitVec.ofNat 32 op) (vb := 9#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op).ule 9#32) rfl (fun hle9_b => ?_) fun hgt9_b => ?_
  · have hop_lo : 3 ≤ op := p3_ge_of_ne (p3_ge_of_ne (p3_ge_of_ne (Nat.zero_le op) hne0) hne1) hne2
    have hop_hi : op ≤ 9 := by
      have h := of_decide_eq_true (p3_bv32_ule ▸ hle9_b); rwa [hop_n] at h
    have hab := (validNodeAt_children hvn).2.2.2.2.1 ⟨hop_lo, hop_hi⟩
    refine wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans hab.1 hilt) ha_lt32 <|
      wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans hab.2 hilt) hb_lt32 <|
      head_wp_call_ret rfl rfl (hBin _ _ _ _
        (ev_bv_bin_spec_of_ctx hvn hw64 hpr hget hdec hop_lo hop_hi rfl rfl hQ))
  have hgt9 : 9 < op := Nat.lt_of_not_ge (by
    have h := of_decide_eq_false (p3_bv32_ule ▸ hgt9_b); rwa [hop_n] at h)
  -- op <= 16 (UNOP 10..16)
  refine head_wp_cmp_ule (va := BitVec.ofNat 32 op) (vb := 16#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op).ule 16#32) rfl (fun hle16_b => ?_) fun hgt16_b => ?_
  · have hop_hi : op ≤ 16 := by
      have h := of_decide_eq_true (p3_bv32_ule ▸ hle16_b); rwa [hop_n] at h
    have ha_lt := (validNodeAt_children hvn).2.2.2.2.2.1 ⟨hgt9, hop_hi⟩
    refine wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans ha_lt hilt) ha_lt32 <|
      head_wp_call_ret rfl rfl (hUn _ _ _ _
        (ev_bv_un_spec_of_ctx hvn hw64 hpr hget hdec hgt9 hop_hi rfl hQ))
  have hgt16 : 16 < op := Nat.lt_of_not_ge (by
    have h := of_decide_eq_false (p3_bv32_ule ▸ hgt16_b); rwa [hop_n] at h)
  -- op == 17 (APPEND)
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 17#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 17#32)) rfl (fun h17 => ?_) fun hn17 => ?_
  · have hop17 : op = 17 := bv_op_eq (beq_iff_eq.mp h17)
    have hab := (validNodeAt_children hvn).2.2.2.2.2.2.1 hop17
    have ha_nn := Nat.lt_trans hab.1 hilt; have hb_nn := Nat.lt_trans hab.2 hilt
    rw [show u32At progBs baseN = 17 from hop17] at hdec
    obtain ⟨lw, rw_, ea, eb, hweq, hag, hbg, rfl⟩ := decodeNode_inv_append hdec
    have ⟨hrw64, hrw_eq⟩ := child_bv_width_le64 hv64 hp hb_nn hbg
    have ⟨_, h4b, hfitb⟩ := p3_nodes_total_bound htot hpf hb_nn
    have hrb_idx := nd_idx_u32_add1 hnd (k := baseN + 3)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 5) _) hfitb)
    refine head_wp_zext (w := 64) (va := BitVec.ofNat 32 b) rfl (by decide) <|
      head_wp_mul (va := (BitVec.ofNat 32 b).setWidth 64) (vb := 5#64) rfl rfl <|
      head_wp_add (va := ndOff) (vb := (BitVec.ofNat 32 b).setWidth 64 * 5#64) rfl rfl <|
      head_wp_add (va := ndOff + (BitVec.ofNat 32 b).setWidth 64 * 5#64) (vb := 1#64) rfl rfl <|
      wp_ev_rd32_at (off := nw0 + 5 * b + 1) hRd rfl rfl hMF hrb_idx
        (p3_rd_fit (k := 1) h4b (by decide)) hpf ?_
    rw [hrw_eq]
    have hrw_n : (BitVec.ofNat 32 rw_).toNat = rw_ := Nat.mod_eq_of_lt (p3_lt32_of_le64 hrw64)
    refine wp_join_state (ts := [i64]) (fun hi : BitVec 64 => (hi, ()))
      (fun hi m' => mem = m' ∧
        hi = if 64 ≤ rw_ then 0#64 else BitVec.ofNat 64 (ea.eval env).toNat <<< rw_)
      (fun _ hi m' ⟨rfl, hhi⟩ => by
        rw [Blocks.get_here]
        refine wp_idx_load64 hMV (hvl.symm ▸ hb_nn) hb_lt32 <|
          head_wp_or (va := hi) (vb := vals.getD b 0#64) rfl rfl <|
          head_wp_and (va := hi ||| vals.getD b 0#64) (vb := mask64 w) rfl rfl <| head_wp_ret rfl ?_
        apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVExpr.eval]
        rw [hhi, nodeValOk_bv (hpr b hab.2) hbg]
        exact bv64_append_eq hweq hw64 (ea.eval env) (eb.eval env))
      fun Jhi hJhi =>
        head_wp_cmp_uge (va := BitVec.ofNat 32 rw_) (vb := 64#32) rfl rfl <|
        head_wp_jnz (vc := (64#32).ule (BitVec.ofNat 32 rw_)) rfl
          (fun hr64_b => head_wp_jump rfl rfl (hJhi 0#64 mem ⟨rfl, by
            have h : 64 ≤ rw_ := by
              have h1 := of_decide_eq_true (p3_bv32_ule ▸ hr64_b); rwa [hrw_n] at h1
            simp [h]⟩))
          fun hr64_b => by
            have hr64 : ¬ 64 ≤ rw_ := by
              have h1 := of_decide_eq_false (p3_bv32_ule ▸ hr64_b); rwa [hrw_n] at h1
            have hr_mod : ((BitVec.ofNat 32 rw_).setWidth 64).toNat % 64 = rw_ := by
              rw [p3_zext64_toNat, hrw_n, Nat.mod_eq_of_lt (Nat.lt_of_not_ge hr64)]
            refine wp_idx_load64 hMV (hvl.symm ▸ ha_nn) ha_lt32 <|
              head_wp_zext (w := 64) (va := BitVec.ofNat 32 rw_) rfl (by decide) <|
              head_wp_shl_imm (va := vals.getD a 0#64) rfl hr_mod <|
              head_wp_jump rfl rfl (hJhi _ mem ⟨rfl, by
                dsimp only [Arg.val, Prod.fst]
                rw [ite_eq_right hr64, nodeValOk_bv (hpr a hab.1) hag]⟩)
  have hne17 : op ≠ 17 := fun h => by rw [h] at hn17; exact Bool.noConfusion hn17
  -- op == 18 (REPLICATE)
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 18#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 18#32)) rfl (fun h18 => ?_) fun hn18 => ?_
  · have hop18 : op = 18 := bv_op_eq (beq_iff_eq.mp h18)
    have ha_lt := (validNodeAt_children hvn).2.2.2.2.2.2.2.1 hop18
    have ha_nn := Nat.lt_trans ha_lt hilt
    rw [show u32At progBs baseN = 18 from hop18] at hdec
    obtain ⟨aw, ea, hweq, hag, rfl⟩ := decodeNode_inv_replicate hdec
    have ⟨haw64, haw_eq⟩ := child_bv_width_le64 hv64 hp ha_nn hag
    have ⟨_, h4a, hfita⟩ := p3_nodes_total_bound htot hpf ha_nn
    have hra_idx := nd_idx_u32_add1 hnd (k := baseN + 2)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 5) _) hfita)
    refine head_wp_zext (w := 64) (va := BitVec.ofNat 32 a) rfl (by decide) <|
      head_wp_mul (va := (BitVec.ofNat 32 a).setWidth 64) (vb := 5#64) rfl rfl <|
      head_wp_add (va := ndOff) (vb := (BitVec.ofNat 32 a).setWidth 64 * 5#64) rfl rfl <|
      head_wp_add (va := ndOff + (BitVec.ofNat 32 a).setWidth 64 * 5#64) (vb := 1#64) rfl rfl <|
      wp_ev_rd32_at (off := nw0 + 5 * a + 1) hRd rfl rfl hMF hra_idx
        (p3_rd_fit (k := 1) h4a (by decide)) hpf ?_
    rw [haw_eq]
    have haw_n : (BitVec.ofNat 32 aw).toNat = aw := Nat.mod_eq_of_lt (p3_lt32_of_le64 haw64)
    refine wp_join_state (ts := [i64]) (fun acc : BitVec 64 => (acc, ()))
      (fun acc mJ => mem = mJ ∧ ∀ j < 64, acc.getLsbD j =
        if j < w then (ea.eval env).getLsbD (j % aw) else false)
      (fun _ acc mJ ⟨rfl, hacc⟩ => by
        rw [Blocks.get_here]
        refine head_wp_and (va := acc) (vb := mask64 w) rfl rfl <| head_wp_ret rfl ?_
        apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVExpr.eval]
        exact bv64_replicate_done hw64 hweq (ea.eval env) acc hacc)
      fun Jacc hJacc =>
        head_wp_cmp_ugt (va := BitVec.ofNat 32 aw) (vb := 0#32) rfl rfl <|
        head_wp_jnz (vc := (0#32).ult (BitVec.ofNat 32 aw)) rfl (fun haw_pos_b => by
          have haw_pos : 0 < aw := by
            have h := of_decide_eq_true (p3_bv32_ult ▸ haw_pos_b); rwa [haw_n] at h
          refine wp_idx_load64 hMV (hvl.symm ▸ ha_nn) ha_lt32 <|
            head_wp_call (vs := (BitVec.ofNat 32 aw, ())) rfl <| hMask _ _ _ _ ?_
          dsimp only [evMask64Spec]; rw [haw_n]
          refine head_wp_and (va := vals.getD a 0#64) (vb := mask64 aw) rfl rfl ?_
          rw [nodeValOk_bv (hpr a ha_lt) hag, ofNat64_and_mask64 haw64]
          refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × Nat)
            (fun s => (s.1, BitVec.ofNat 32 s.2, ())) (fun s => b - s.2)
            (fun s ml => mem = ml ∧ s.2 ≤ b ∧ ∀ j < 64, s.1.getLsbD j =
              if j < s.2 * aw then (ea.eval env).getLsbD (j % aw) else false)
            (fun Jk hJk => hJk (0#64, 0) mem ⟨rfl, Nat.zero_le _, fun _ _ => by simp⟩)
            fun Jk s ml ⟨rfl, hkle, hacc⟩ ihk => ?_
          have hks_lt32 : s.2 < 2 ^ 32 := Nat.lt_of_le_of_lt hkle hb_lt32
          have hks_n : (BitVec.ofNat 32 s.2).toNat = s.2 := Nat.mod_eq_of_lt hks_lt32
          refine head_wp_cmp_ult (va := BitVec.ofNat 32 s.2) (vb := BitVec.ofNat 32 b) rfl rfl <|
            head_wp_jnz (vc := (BitVec.ofNat 32 s.2).ult (BitVec.ofNat 32 b)) rfl
              (fun hk_b => by
                have hklt : s.2 < b := by
                  have h := of_decide_eq_true (p3_bv32_ult ▸ hk_b); rwa [hks_n, hb_n] at h
                have hka_lt : s.2 * aw < w := by
                  change s.2 * aw < u32At progBs (baseN + 1)
                  rw [hweq, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hklt haw_pos
                have ⟨hsh_eq, hsh_mod⟩ := bv_rep_sh_eq (k := BitVec.ofNat 32 s.2) hw64 haw64
                  (hks_n.symm ▸ hka_lt)
                rw [hks_n] at hsh_eq hsh_mod
                have hsh_lt_w : ((BitVec.ofNat 32 s.2).setWidth 64 *
                    (BitVec.ofNat 32 aw).setWidth 64).toNat <
                    ((BitVec.ofNat 32 w).setWidth 64).toNat := by
                  rw [hsh_eq, p3_zext64_toNat, hw_n]; exact hka_lt
                refine head_wp_zext (w := 64) (va := BitVec.ofNat 32 s.2) rfl (by decide) <|
                  head_wp_zext (w := 64) (va := BitVec.ofNat 32 aw) rfl (by decide) <|
                  head_wp_mul (va := (BitVec.ofNat 32 s.2).setWidth 64)
                    (vb := (BitVec.ofNat 32 aw).setWidth 64) rfl rfl ?_
                refine wp_join_state (ts := [i64]) (fun acc' : BitVec 64 => (acc', ()))
                  (fun acc' mJ => mem = mJ ∧ ∀ j < 64, acc'.getLsbD j =
                    if j < (s.2 + 1) * aw then (ea.eval env).getLsbD (j % aw) else false)
                  (fun _ acc' mJ ⟨rfl, hacc'⟩ => by
                    rw [Blocks.get_here]
                    refine head_wp_add (va := BitVec.ofNat 32 s.2) (vb := 1#32) rfl rfl <|
                      head_wp_jump rfl rfl ?_
                    dsimp only [LeanQbe.T.vals, Arg.val, Prod.fst, Prod.snd]
                    rw [show BitVec.ofNat 32 s.2 + 1#32 = BitVec.ofNat 32 (s.2 + 1) from by
                      rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]]
                    exact ihk (acc', s.2 + 1) mem (Nat.sub_lt_sub_left hklt (Nat.lt_succ_self s.2))
                      ⟨rfl, hklt, hacc'⟩)
                  fun Jstep hJstep =>
                    head_wp_zext (w := 64) (va := BitVec.ofNat 32 w) rfl (by decide) <|
                    head_wp_cmp_ult (va := (BitVec.ofNat 32 s.2).setWidth 64 *
                        (BitVec.ofNat 32 aw).setWidth 64)
                      (vb := (BitVec.ofNat 32 w).setWidth 64) rfl rfl <|
                    head_wp_jnz (vc := ((BitVec.ofNat 32 s.2).setWidth 64 *
                        (BitVec.ofNat 32 aw).setWidth 64).ult ((BitVec.ofNat 32 w).setWidth 64)) rfl
                      (fun _ => head_wp_shl_imm (va := BitVec.ofNat 64 (ea.eval env).toNat) rfl
                          hsh_mod <|
                        head_wp_or (va := s.1)
                          (vb := BitVec.ofNat 64 (ea.eval env).toNat <<< (s.2 * aw)) rfl rfl <|
                        head_wp_jump rfl rfl (hJstep _ mem ⟨rfl, replicate_loop_getLsbD hw64 hweq
                          haw_pos (ea.eval env) s.2 s.1 hkle hacc hklt⟩))
                      fun hf => absurd (of_decide_eq_false (p3_bv64_ult ▸ hf))
                        (fun h => h hsh_lt_w))
              fun hk_b => head_wp_jump rfl rfl (hJacc s.1 mem ⟨rfl, fun j hj64 => by
                have hkeq : s.2 = b := Nat.le_antisymm hkle (Nat.le_of_not_lt (by
                  have h := of_decide_eq_false (p3_bv32_ult ▸ hk_b); rwa [hks_n, hb_n] at h))
                have := hacc j hj64; rwa [hkeq, Nat.mul_comm, ← hweq] at this⟩))
        fun haw0_b => head_wp_jump rfl rfl (hJacc 0#64 mem ⟨rfl, fun _ _ => by
          have haw0 : aw = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (by
            have h := of_decide_eq_false (p3_bv32_ult ▸ haw0_b); rwa [haw_n] at h))
          have hw0 : w = 0 := by change u32At progBs (baseN + 1) = 0; rw [hweq, haw0, Nat.zero_mul]
          simp [hw0]⟩)
  have hne18 : op ≠ 18 := fun h => by rw [h] at hn18; exact Bool.noConfusion hn18
  -- op == 19 (SHL)
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 19#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 19#32)) rfl (fun h19 => ?_) fun hn19 => ?_
  · have hop19 : op = 19 := bv_op_eq (beq_iff_eq.mp h19)
    have hab := (validNodeAt_children hvn).2.2.2.2.2.2.2.2.1
      ⟨by change opShl ≤ op; rw [hop19]; decide, by change op ≤ opAshr; rw [hop19]; decide⟩
    have ha_nn := Nat.lt_trans hab.1 hilt; have hb_nn := Nat.lt_trans hab.2 hilt
    rw [show u32At progBs baseN = 19 from hop19] at hdec
    obtain ⟨nw, ea, eb, hag, hbg, h19', _, _⟩ := decodeNode_inv_shift hdec (Or.inl rfl)
    have hnd_eq := h19' rfl; subst hnd_eq
    have ⟨hnw64, _⟩ := child_bv_width_le64 hv64 hp hb_nn hbg
    refine wp_idx_load64 hMV (hvl.symm ▸ hb_nn) hb_lt32 <| wp_join_ret fun Jr hJr =>
      head_wp_zext (w := 64) (va := BitVec.ofNat 32 w) rfl (by decide) <|
      head_wp_cmp_uge (va := vals.getD b 0#64) (vb := (BitVec.ofNat 32 w).setWidth 64) rfl rfl <|
      head_wp_jnz (vc := ((BitVec.ofNat 32 w).setWidth 64).ule (vals.getD b 0#64)) rfl
        (fun hge_b => head_wp_jump rfl rfl (hJr 0#64 mem ?_)) fun hlt_b => ?_
    · have hge : w ≤ (BitVec.ofNat 64 (eb.eval env).toNat).toNat := by
        have h := of_decide_eq_true (p3_bv64_ule ▸ hge_b)
        rwa [p3_zext64_toNat, hw_n, nodeValOk_bv (hpr b hab.2) hbg] at h
      apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVExpr.eval]
      have hsh := bv64_shl_eq hw64 hnw64 (ea.eval env) (eb.eval env)
      rwa [ite_eq_left hge] at hsh
    · have hlt : ¬ w ≤ (BitVec.ofNat 64 (eb.eval env).toNat).toNat := by
        have h := of_decide_eq_false (p3_bv64_ule ▸ hlt_b)
        rwa [p3_zext64_toNat, hw_n, nodeValOk_bv (hpr b hab.2) hbg] at h
      have hs_mod : (vals.getD b 0#64).toNat % 64 =
          (BitVec.ofNat 64 (eb.eval env).toNat).toNat := by
        rw [nodeValOk_bv (hpr b hab.2) hbg,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_not_ge hlt) hw64)]
      refine wp_idx_load64 hMV (hvl.symm ▸ ha_nn) ha_lt32 <|
        head_wp_shl_imm (va := vals.getD a 0#64) rfl hs_mod <|
        head_wp_and (va := vals.getD a 0#64 <<< (BitVec.ofNat 64 (eb.eval env).toNat).toNat)
          (vb := mask64 w) rfl rfl <|
        head_wp_jump rfl rfl (hJr ((vals.getD a 0#64 <<<
          (BitVec.ofNat 64 (eb.eval env).toNat).toNat) &&& mask64 w) mem ?_)
      apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVExpr.eval]
      rw [nodeValOk_bv (hpr a hab.1) hag]
      have hsh := bv64_shl_eq hw64 hnw64 (ea.eval env) (eb.eval env)
      rwa [ite_eq_right hlt] at hsh
  have hne19 : op ≠ 19 := fun h => by rw [h] at hn19; exact Bool.noConfusion hn19
  -- op == 20 (USHR)
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 20#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 20#32)) rfl (fun h20 => ?_) fun hn20 => ?_
  · have hop20 : op = 20 := bv_op_eq (beq_iff_eq.mp h20)
    have hab := (validNodeAt_children hvn).2.2.2.2.2.2.2.2.1
      ⟨by change opShl ≤ op; rw [hop20]; decide, by change op ≤ opAshr; rw [hop20]; decide⟩
    have ha_nn := Nat.lt_trans hab.1 hilt; have hb_nn := Nat.lt_trans hab.2 hilt
    rw [show u32At progBs baseN = 20 from hop20] at hdec
    obtain ⟨nw, ea, eb, hag, hbg, _, h20', _⟩ := decodeNode_inv_shift hdec (Or.inr (Or.inl rfl))
    have hnd_eq := h20' rfl; subst hnd_eq
    have ⟨hnw64, _⟩ := child_bv_width_le64 hv64 hp hb_nn hbg
    refine wp_idx_load64 hMV (hvl.symm ▸ hb_nn) hb_lt32 <| wp_join_ret fun Jr hJr =>
      head_wp_zext (w := 64) (va := BitVec.ofNat 32 w) rfl (by decide) <|
      head_wp_cmp_uge (va := vals.getD b 0#64) (vb := (BitVec.ofNat 32 w).setWidth 64) rfl rfl <|
      head_wp_jnz (vc := ((BitVec.ofNat 32 w).setWidth 64).ule (vals.getD b 0#64)) rfl
        (fun hge_b => head_wp_jump rfl rfl (hJr 0#64 mem ?_)) fun hlt_b => ?_
    · have hge : w ≤ (BitVec.ofNat 64 (eb.eval env).toNat).toNat := by
        have h := of_decide_eq_true (p3_bv64_ule ▸ hge_b)
        rwa [p3_zext64_toNat, hw_n, nodeValOk_bv (hpr b hab.2) hbg] at h
      apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVExpr.eval]
      have hsh := bv64_ushr_eq hw64 hnw64 (ea.eval env) (eb.eval env)
      rwa [ite_eq_left hge] at hsh
    · have hlt : ¬ w ≤ (BitVec.ofNat 64 (eb.eval env).toNat).toNat := by
        have h := of_decide_eq_false (p3_bv64_ule ▸ hlt_b)
        rwa [p3_zext64_toNat, hw_n, nodeValOk_bv (hpr b hab.2) hbg] at h
      have hs_mod : (vals.getD b 0#64).toNat % 64 =
          (BitVec.ofNat 64 (eb.eval env).toNat).toNat := by
        rw [nodeValOk_bv (hpr b hab.2) hbg,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_not_ge hlt) hw64)]
      refine wp_idx_load64 hMV (hvl.symm ▸ ha_nn) ha_lt32 <|
        head_wp_lshr_imm (va := vals.getD a 0#64) rfl hs_mod <|
        head_wp_and (va := vals.getD a 0#64 >>> (BitVec.ofNat 64 (eb.eval env).toNat).toNat)
          (vb := mask64 w) rfl rfl <|
        head_wp_jump rfl rfl (hJr ((vals.getD a 0#64 >>>
          (BitVec.ofNat 64 (eb.eval env).toNat).toNat) &&& mask64 w) mem ?_)
      apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVExpr.eval]
      rw [nodeValOk_bv (hpr a hab.1) hag]
      have hsh := bv64_ushr_eq hw64 hnw64 (ea.eval env) (eb.eval env)
      rwa [ite_eq_right hlt] at hsh
  -- op == 21 (ASHR)
  have hne20 : op ≠ 20 := fun h => by rw [h] at hn20; exact Bool.noConfusion hn20
  have hop21 : op = 21 := Nat.le_antisymm (Nat.le_of_lt_succ hltEq)
    (p3_ge_of_ne (p3_ge_of_ne (p3_ge_of_ne (p3_ge_of_ne hgt16 hne17) hne18) hne19) hne20)
  have hab := (validNodeAt_children hvn).2.2.2.2.2.2.2.2.1
    ⟨by change opShl ≤ op; rw [hop21]; decide, by change op ≤ opAshr; rw [hop21]; decide⟩
  have ha_nn := Nat.lt_trans hab.1 hilt; have hb_nn := Nat.lt_trans hab.2 hilt
  rw [show u32At progBs baseN = 21 from hop21] at hdec
  obtain ⟨nw, ea, eb, hag, hbg, _, _, h21'⟩ := decodeNode_inv_shift hdec (Or.inr (Or.inr rfl))
  have hnd_eq := h21' rfl; subst hnd_eq
  have ⟨hnw64, _⟩ := child_bv_width_le64 hv64 hp hb_nn hbg
  refine wp_idx_load64 hMV (hvl.symm ▸ ha_nn) ha_lt32 <|
    wp_idx_load64 hMV (hvl.symm ▸ hb_nn) hb_lt32 <|
    head_wp_call_ret (vs := (vals.getD a 0#64, BitVec.ofNat 32 w, vals.getD b 0#64, ()))
      rfl rfl (hAshr _ _ _ _ ⟨by rwa [hw_n], ?_⟩)
  apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVExpr.eval]
  rw [hw_n, nodeValOk_bv (hpr a hab.1) hag, nodeValOk_bv (hpr b hab.2) hbg, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (bv_toNat_lt_64 hnw64 (eb.eval env))]
  exact evAshr64_eq hw64 (ea.eval env) (eb.eval env).toNat

private theorem bv64_eq_branch_true {w : Nat} (hw : w ≤ 64) (x y : BitVec w)
    (h : BitVec.ofNat 64 x.toNat = BitVec.ofNat 64 y.toNat) :
    (1#64 : BitVec 64) = if (x == y) then 1#64 else 0#64 := by
  have heq := bv64_eq_of_bv_eq hw x y; rw [h, beq_self_eq_true] at heq; rw [← heq]; rfl
private theorem bv64_eq_branch_false {w : Nat} (hw : w ≤ 64) (x y : BitVec w)
    (h : BitVec.ofNat 64 x.toNat ≠ BitVec.ofNat 64 y.toNat) :
    (0#64 : BitVec 64) = if (x == y) then 1#64 else 0#64 := by
  have heq := bv64_eq_of_bv_eq hw x y; rw [beq_eq_false_iff_ne.mpr h] at heq; rw [← heq]; rfl
private theorem bv64_ult_branch_true {w : Nat} (hw : w ≤ 64) (x y : BitVec w)
    (h : (BitVec.ofNat 64 x.toNat).toNat < (BitVec.ofNat 64 y.toNat).toNat) :
    (1#64 : BitVec 64) = if BitVec.ult x y then 1#64 else 0#64 := by
  have hu := bv64_ult_of_bv_ult hw x y; rw [decide_eq_true h] at hu; rw [← hu]; rfl
private theorem bv64_ult_branch_false {w : Nat} (hw : w ≤ 64) (x y : BitVec w)
    (h : ¬ ((BitVec.ofNat 64 x.toNat).toNat < (BitVec.ofNat 64 y.toNat).toNat)) :
    (0#64 : BitVec 64) = if BitVec.ult x y then 1#64 else 0#64 := by
  have hu := bv64_ult_of_bv_ult hw x y; rw [decide_eq_false h] at hu; rw [← hu]; rfl
private theorem bool01_bconst {a : Nat} (ha : a < 2) :
    BitVec.setWidth 64 (BitVec.ofNat 32 a &&& 1#32) =
      if Nat.beq a 1 then 1#64 else 0#64 := by
  cases a with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ m =>
      exact absurd ha (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))))
private theorem bool01_not (b : Bool) :
    (if b then 1#64 else 0#64) ^^^ 1#64 = if !b then 1#64 else 0#64 := by cases b <;> rfl
private theorem bool01_and (b1 b2 : Bool) :
    (if b1 then 1#64 else 0#64) &&& (if b2 then 1#64 else 0#64) =
      if (b1 && b2) then 1#64 else 0#64 := by cases b1 <;> cases b2 <;> rfl
private theorem bool01_xor (b1 b2 : Bool) :
    (if b1 then 1#64 else 0#64) ^^^ (if b2 then 1#64 else 0#64) =
      if (xor b1 b2) then 1#64 else 0#64 := by cases b1 <;> cases b2 <;> rfl
private theorem bool01_or (b1 b2 : Bool) :
    (if b1 then 1#64 else 0#64) ||| (if b2 then 1#64 else 0#64) =
      if (b1 || b2) then 1#64 else 0#64 := by cases b1 <;> cases b2 <;> rfl
private theorem bool01_beq_true {b1 b2 : Bool}
    (h : (if b1 then 1#64 else 0#64) = (if b2 then 1#64 else 0#64)) :
    (1#64 : BitVec 64) = if (b1 == b2) then 1#64 else 0#64 := by
  cases b1 <;> cases b2 <;> cases h <;> rfl
private theorem bool01_beq_false {b1 b2 : Bool}
    (h : (if b1 then 1#64 else 0#64) ≠ (if b2 then 1#64 else 0#64)) :
    (0#64 : BitVec 64) = if (b1 == b2) then 1#64 else 0#64 := by
  cases b1 <;> cases b2
  · exact absurd rfl h
  · rfl
  · rfl
  · exact absurd rfl h
private theorem bool01_ite_ne0 (env : BVExpr.Assignment) (ea eb ec : BVLogicalExpr)
    (h : (if ea.eval env then 1#64 else 0#64) ≠ 0#64) :
    (if eb.eval env then 1#64 else 0#64) =
      if (BVLogicalExpr.ite ea eb ec).eval env then 1#64 else 0#64 := by
  cases h1 : ea.eval env
  · rw [h1] at h; exact absurd rfl h
  · simp [BVLogicalExpr.eval, h1]
private theorem bool01_ite_eq0 (env : BVExpr.Assignment) (ea eb ec : BVLogicalExpr)
    (h : (if ea.eval env then 1#64 else 0#64) = 0#64) :
    (if ec.eval env then 1#64 else 0#64) =
      if (BVLogicalExpr.ite ea eb ec).eval env then 1#64 else 0#64 := by
  cases h1 : ea.eval env
  · simp [BVLogicalExpr.eval, h1]
  · rw [h1] at h; cases h

public theorem ev_node_bool_wp (Γ : Env)
    (hRd : Γ.Has "ev_rd32" evRd32Spec) :
    ∀ xs m Q X, evNodeBoolSpec xs m Q X → Func.wp Γ ev_node_bool_body xs m Q X := by
  rintro ⟨progPtr, ndOff, valsPtr, i, ⟨⟩⟩ mem Q X
    ⟨progBs, vars, cwords, nodes, prog, varVals, vals, R,
      hm, hv64, hp, hc0, hpf, hnd, hvl, hilt, hgeEq, hpr, hQ⟩
  dsimp only [Func.wp, ev_node_bool_body]
  let nv := u32At progBs 2; let nn := u32At progBs 3; let nc := u32At progBs 4
  let nw0 := nodesOff nv nc; let baseN := nw0 + 5 * i.toNat; let env := mkAssignment progBs varVals
  have htot := hv64.valid.total_len; have hvn := hv64.valid.nodes_ok i.toNat hilt
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step i.toNat hilt
  have ⟨_, h4fit, hfit40⟩ := p3_nodes_total_bound htot hpf hilt
  have ⟨hb0, _, hb2, hb3, hb4⟩ := nd_idx_base (i := i) hnd hfit40
  have hMF := p3_sep_pull3_1 hm; have hMV := p3_sep_pull3_2 hm
  let op := u32At progBs baseN; let a := u32At progBs (baseN + 2)
  let b := u32At progBs (baseN + 3); let c := u32At progBs (baseN + 4)
  have ha_lt32 : a < 2 ^ 32 := u32At_lt progBs (baseN + 2)
  have hb_lt32 : b < 2 ^ 32 := u32At_lt progBs (baseN + 3)
  have hc_lt32 : c < 2 ^ 32 := u32At_lt progBs (baseN + 4)
  have hb_n := bv32_u32At_toNat progBs (baseN + 3)
  refine head_wp_zext (w := 64) (va := i) rfl (by decide) <|
    head_wp_mul (va := i.setWidth 64) (vb := 5#64) rfl rfl <|
    head_wp_add (va := ndOff) (vb := i.setWidth 64 * 5#64) rfl rfl <|
    wp_ev_rd32_at (off := baseN) hRd rfl rfl hMF hb0 (p3_rd_fit0 h4fit) hpf <|
    head_wp_add (va := ndOff + i.setWidth 64 * 5#64) (vb := 2#64) rfl rfl <|
    wp_ev_rd32_at (off := baseN + 2) hRd rfl rfl hMF hb2
      (p3_rd_fit (k := 2) h4fit (by decide)) hpf <|
    head_wp_add (va := ndOff + i.setWidth 64 * 5#64) (vb := 3#64) rfl rfl <|
    wp_ev_rd32_at (off := baseN + 3) hRd rfl rfl hMF hb3
      (p3_rd_fit (k := 3) h4fit (by decide)) hpf <|
    head_wp_add (va := ndOff + i.setWidth 64 * 5#64) (vb := 4#64) rfl rfl <|
    wp_ev_rd32_at (off := baseN + 4) hRd rfl rfl hMF hb4
      (p3_rd_fit (k := 4) h4fit (by decide)) hpf ?_
  -- 22: EQ
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 22#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 22#32)) rfl (fun h22 => ?_) fun hn22 => ?_
  · have hop22 : op = 22 := bv_op_eq (beq_iff_eq.mp h22)
    have hab := (validNodeAt_children hvn).2.2.2.2.2.2.2.2.2.2.1
      ⟨by change opEq ≤ op; rw [hop22]; decide, by change op ≤ opUlt; rw [hop22]; decide⟩
    have ha_nn := Nat.lt_trans hab.1 hilt; have hb_nn := Nat.lt_trans hab.2 hilt
    rw [show u32At progBs baseN = 22 from hop22] at hdec
    obtain ⟨ew, ea, eb, hag, hbg, rfl⟩ := decodeNode_inv_eq hdec
    have ⟨hew64, _⟩ := child_bv_width_le64 hv64 hp ha_nn hag
    have hva := nodeValOk_bv (hpr a hab.1) hag; have hvb := nodeValOk_bv (hpr b hab.2) hbg
    refine wp_join_ret fun Jr hJr => wp_idx_load64 hMV (hvl.symm ▸ ha_nn) ha_lt32 <|
      wp_idx_load64 hMV (hvl.symm ▸ hb_nn) hb_lt32 <|
      head_wp_cmp_eq (va := vals.getD a 0#64) (vb := vals.getD b 0#64) rfl rfl <|
      head_wp_jnz (vc := (vals.getD a 0#64 == vals.getD b 0#64)) rfl
        (fun ht => head_wp_jump rfl rfl (hJr 1#64 mem (hQ _ (by
          rw [hget]; exact bv64_eq_branch_true hew64 (ea.eval env) (eb.eval env)
            (hva ▸ hvb ▸ beq_iff_eq.mp ht)))))
        fun hf => head_wp_jump rfl rfl (hJr 0#64 mem (hQ _ (by
          rw [hget]; exact bv64_eq_branch_false hew64 (ea.eval env) (eb.eval env)
            (hva ▸ hvb ▸ beq_eq_false_iff_ne.mp hf))))
  have hne22 : op ≠ 22 := fun h => by rw [h] at hn22; exact Bool.noConfusion hn22
  -- 23: ULT
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 23#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 23#32)) rfl (fun h23 => ?_) fun hn23 => ?_
  · have hop23 : op = 23 := bv_op_eq (beq_iff_eq.mp h23)
    have hab := (validNodeAt_children hvn).2.2.2.2.2.2.2.2.2.2.1
      ⟨by change opEq ≤ op; rw [hop23]; decide, by change op ≤ opUlt; rw [hop23]; decide⟩
    have ha_nn := Nat.lt_trans hab.1 hilt; have hb_nn := Nat.lt_trans hab.2 hilt
    rw [show u32At progBs baseN = 23 from hop23] at hdec
    obtain ⟨ew, ea, eb, hag, hbg, rfl⟩ := decodeNode_inv_ult hdec
    have ⟨hew64, _⟩ := child_bv_width_le64 hv64 hp ha_nn hag
    have hva := nodeValOk_bv (hpr a hab.1) hag; have hvb := nodeValOk_bv (hpr b hab.2) hbg
    refine wp_join_ret fun Jr hJr => wp_idx_load64 hMV (hvl.symm ▸ ha_nn) ha_lt32 <|
      wp_idx_load64 hMV (hvl.symm ▸ hb_nn) hb_lt32 <|
      head_wp_cmp_ult (va := vals.getD a 0#64) (vb := vals.getD b 0#64) rfl rfl <|
      head_wp_jnz (vc := (vals.getD a 0#64).ult (vals.getD b 0#64)) rfl
        (fun ht => head_wp_jump rfl rfl (hJr 1#64 mem (hQ _ (by
          rw [hget]; exact bv64_ult_branch_true hew64 (ea.eval env) (eb.eval env)
            (hva ▸ hvb ▸ of_decide_eq_true (p3_bv64_ult ▸ ht))))))
        fun hf => head_wp_jump rfl rfl (hJr 0#64 mem (hQ _ (by
          rw [hget]; exact bv64_ult_branch_false hew64 (ea.eval env) (eb.eval env)
            (hva ▸ hvb ▸ of_decide_eq_false (p3_bv64_ult ▸ hf)))))
  have hne23 : op ≠ 23 := fun h => by rw [h] at hn23; exact Bool.noConfusion hn23
  -- 24: GETLSBD
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 24#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 24#32)) rfl (fun h24 => ?_) fun hn24 => ?_
  · have hop24 : op = 24 := bv_op_eq (beq_iff_eq.mp h24)
    have ha_lt := (validNodeAt_children hvn).2.2.2.2.2.2.2.2.2.2.2.1 hop24
    have ha_nn := Nat.lt_trans ha_lt hilt
    rw [show u32At progBs baseN = 24 from hop24] at hdec
    obtain ⟨aw, ea, hag, rfl⟩ := decodeNode_inv_getLsbD hdec
    have ⟨haw64, haw_eq⟩ := child_bv_width_le64 hv64 hp ha_nn hag
    have ⟨_, h4a, hfita⟩ := p3_nodes_total_bound htot hpf ha_nn
    have hra_idx := nd_idx_u32_add1 hnd (k := baseN + 2)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 5) _) hfita)
    refine head_wp_zext (w := 64) (va := BitVec.ofNat 32 a) rfl (by decide) <|
      head_wp_mul (va := (BitVec.ofNat 32 a).setWidth 64) (vb := 5#64) rfl rfl <|
      head_wp_add (va := ndOff) (vb := (BitVec.ofNat 32 a).setWidth 64 * 5#64) rfl rfl <|
      head_wp_add (va := ndOff + (BitVec.ofNat 32 a).setWidth 64 * 5#64) (vb := 1#64) rfl rfl <|
      wp_ev_rd32_at (off := nw0 + 5 * a + 1) hRd rfl rfl hMF hra_idx
        (p3_rd_fit (k := 1) h4a (by decide)) hpf ?_
    rw [haw_eq]
    have haw_n : (BitVec.ofNat 32 aw).toNat = aw := Nat.mod_eq_of_lt (p3_lt32_of_le64 haw64)
    refine wp_join_ret fun Jr hJr =>
      head_wp_cmp_ult (va := BitVec.ofNat 32 b) (vb := BitVec.ofNat 32 aw) rfl rfl <|
      head_wp_jnz (vc := (BitVec.ofNat 32 b).ult (BitVec.ofNat 32 aw)) rfl
        (fun hblt_b => by
          have hblt : b < aw := by
            have h := of_decide_eq_true (p3_bv32_ult ▸ hblt_b); rwa [hb_n, haw_n] at h
          have hb64 : ((BitVec.ofNat 32 b).setWidth 64).toNat % 64 = b := by
            rw [p3_zext64_toNat, hb_n, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hblt haw64)]
          refine wp_idx_load64 hMV (hvl.symm ▸ ha_nn) ha_lt32 <|
            head_wp_zext (w := 64) (va := BitVec.ofNat 32 b) rfl (by decide) <|
            head_wp_lshr_imm (va := vals.getD a 0#64) rfl hb64 <|
            head_wp_and (va := vals.getD a 0#64 >>> b) (vb := 1#64) rfl rfl <|
            head_wp_jump rfl rfl (hJr (vals.getD a 0#64 >>> b &&& 1#64) mem (hQ _ (by
              rw [hget]; dsimp only [BVLogicalExpr.eval, BVPred.eval]
              rw [nodeValOk_bv (hpr a ha_lt) hag]
              exact bv64_getLsbD_eq haw64 (ea.eval env) hblt))))
        fun hbge_b => head_wp_jump rfl rfl (hJr 0#64 mem (hQ _ (by
          have hbge : aw ≤ b := Nat.le_of_not_lt (by
            have h := of_decide_eq_false (p3_bv32_ult ▸ hbge_b); rwa [hb_n, haw_n] at h)
          rw [hget]; show (0#64 : BitVec 64) = if (ea.eval env).getLsbD b then 1#64 else 0#64
          rw [BitVec.getLsbD_of_ge (ea.eval env) b hbge]; rfl)))
  have hne24 : op ≠ 24 := fun h => by rw [h] at hn24; exact Bool.noConfusion hn24
  -- 25: BCONST
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 25#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 25#32)) rfl (fun h25 => ?_) fun hn25 => ?_
  · have hop25 : op = 25 := bv_op_eq (beq_iff_eq.mp h25)
    rw [show u32At progBs baseN = 25 from hop25] at hdec
    obtain ⟨ha2, rfl⟩ := decodeNode_inv_bconst hdec
    refine head_wp_and (va := BitVec.ofNat 32 a) (vb := 1#32) rfl rfl <|
      head_wp_zext (w := 64) (va := BitVec.ofNat 32 a &&& 1#32) rfl (by decide) <|
      head_wp_ret rfl ?_
    apply hQ; rw [hget]; exact bool01_bconst ha2
  have hne25 : op ≠ 25 := fun h => by rw [h] at hn25; exact Bool.noConfusion hn25
  -- 26: BNOT
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 26#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 26#32)) rfl (fun h26 => ?_) fun hn26 => ?_
  · have hop26 : op = 26 := bv_op_eq (beq_iff_eq.mp h26)
    have ha_lt := (validNodeAt_children hvn).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hop26
    rw [show u32At progBs baseN = 26 from hop26] at hdec
    obtain ⟨ea, hag, rfl⟩ := decodeNode_inv_bnot hdec
    refine wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans ha_lt hilt) ha_lt32 <|
      head_wp_xor (va := vals.getD a 0#64) (vb := 1#64) rfl rfl <| head_wp_ret rfl ?_
    apply hQ; rw [hget]; rw [nodeValOk_bool (hpr a ha_lt) hag]; exact bool01_not (ea.eval env)
  have hne26 : op ≠ 26 := fun h => by rw [h] at hn26; exact Bool.noConfusion hn26
  -- 27: GATE_AND
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 27#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 27#32)) rfl (fun h27 => ?_) fun hn27 => ?_
  · have hop27 : op = 27 := bv_op_eq (beq_iff_eq.mp h27)
    have hab := (validNodeAt_children hvn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨by change opGateAnd ≤ op; rw [hop27]; decide, by change op ≤ opGateOr; rw [hop27]; decide⟩
    rw [show u32At progBs baseN = 27 from hop27] at hdec
    obtain ⟨ea, eb, hag, hbg, h27', _, _, _⟩ := decodeNode_inv_gate hdec (Or.inl rfl)
    have hnd_eq := h27' rfl; subst hnd_eq
    refine wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans hab.1 hilt) ha_lt32 <|
      wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans hab.2 hilt) hb_lt32 <|
      head_wp_and (va := vals.getD a 0#64) (vb := vals.getD b 0#64) rfl rfl <| head_wp_ret rfl ?_
    apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVLogicalExpr.eval, Gate.eval]
    rw [nodeValOk_bool (hpr a hab.1) hag, nodeValOk_bool (hpr b hab.2) hbg]
    exact bool01_and (ea.eval env) (eb.eval env)
  have hne27 : op ≠ 27 := fun h => by rw [h] at hn27; exact Bool.noConfusion hn27
  -- 28: GATE_XOR
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 28#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 28#32)) rfl (fun h28 => ?_) fun hn28 => ?_
  · have hop28 : op = 28 := bv_op_eq (beq_iff_eq.mp h28)
    have hab := (validNodeAt_children hvn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨by change opGateAnd ≤ op; rw [hop28]; decide, by change op ≤ opGateOr; rw [hop28]; decide⟩
    rw [show u32At progBs baseN = 28 from hop28] at hdec
    obtain ⟨ea, eb, hag, hbg, _, h28', _, _⟩ := decodeNode_inv_gate hdec (Or.inr (Or.inl rfl))
    have hnd_eq := h28' rfl; subst hnd_eq
    refine wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans hab.1 hilt) ha_lt32 <|
      wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans hab.2 hilt) hb_lt32 <|
      head_wp_xor (va := vals.getD a 0#64) (vb := vals.getD b 0#64) rfl rfl <| head_wp_ret rfl ?_
    apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVLogicalExpr.eval, Gate.eval]
    rw [nodeValOk_bool (hpr a hab.1) hag, nodeValOk_bool (hpr b hab.2) hbg]
    exact bool01_xor (ea.eval env) (eb.eval env)
  have hne28 : op ≠ 28 := fun h => by rw [h] at hn28; exact Bool.noConfusion hn28
  -- 29: GATE_BEQ
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 29#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 29#32)) rfl (fun h29 => ?_) fun hn29 => ?_
  · have hop29 : op = 29 := bv_op_eq (beq_iff_eq.mp h29)
    have hab := (validNodeAt_children hvn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨by change opGateAnd ≤ op; rw [hop29]; decide, by change op ≤ opGateOr; rw [hop29]; decide⟩
    rw [show u32At progBs baseN = 29 from hop29] at hdec
    obtain ⟨ea, eb, hag, hbg, _, _, h29', _⟩ :=
      decodeNode_inv_gate hdec (Or.inr (Or.inr (Or.inl rfl)))
    have hnd_eq := h29' rfl; subst hnd_eq
    have hva := nodeValOk_bool (hpr a hab.1) hag; have hvb := nodeValOk_bool (hpr b hab.2) hbg
    refine wp_join_ret fun Jr hJr =>
      wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans hab.1 hilt) ha_lt32 <|
      wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans hab.2 hilt) hb_lt32 <|
      head_wp_cmp_eq (va := vals.getD a 0#64) (vb := vals.getD b 0#64) rfl rfl <|
      head_wp_jnz (vc := (vals.getD a 0#64 == vals.getD b 0#64)) rfl
        (fun ht => head_wp_jump rfl rfl (hJr 1#64 mem (hQ _ (by
          rw [hget]; exact bool01_beq_true (hva ▸ hvb ▸ beq_iff_eq.mp ht)))))
        fun hf => head_wp_jump rfl rfl (hJr 0#64 mem (hQ _ (by
          rw [hget]; exact bool01_beq_false (hva ▸ hvb ▸ beq_eq_false_iff_ne.mp hf))))
  have hne29 : op ≠ 29 := fun h => by rw [h] at hn29; exact Bool.noConfusion hn29
  -- 30: GATE_OR
  refine head_wp_cmp_eq (va := BitVec.ofNat 32 op) (vb := 30#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 op == 30#32)) rfl (fun h30 => ?_) fun hn30 => ?_
  · have hop30 : op = 30 := bv_op_eq (beq_iff_eq.mp h30)
    have hab := (validNodeAt_children hvn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨by change opGateAnd ≤ op; rw [hop30]; decide, by change op ≤ opGateOr; rw [hop30]; decide⟩
    rw [show u32At progBs baseN = 30 from hop30] at hdec
    obtain ⟨ea, eb, hag, hbg, _, _, _, h30'⟩ :=
      decodeNode_inv_gate hdec (Or.inr (Or.inr (Or.inr rfl)))
    have hnd_eq := h30' rfl; subst hnd_eq
    refine wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans hab.1 hilt) ha_lt32 <|
      wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans hab.2 hilt) hb_lt32 <|
      head_wp_or (va := vals.getD a 0#64) (vb := vals.getD b 0#64) rfl rfl <| head_wp_ret rfl ?_
    apply hQ; rw [hget]; dsimp (config := { zeta := false }) only [BVLogicalExpr.eval, Gate.eval]
    rw [nodeValOk_bool (hpr a hab.1) hag, nodeValOk_bool (hpr b hab.2) hbg]
    exact bool01_or (ea.eval env) (eb.eval env)
  -- 31: ITE
  have hne30 : op ≠ 30 := fun h => by rw [h] at hn30; exact Bool.noConfusion hn30
  have hop31 : op = 31 := Nat.le_antisymm (Nat.le_of_lt_succ (validNodeAt_children hvn).1)
    (p3_ge_of_ne (p3_ge_of_ne (p3_ge_of_ne (p3_ge_of_ne (p3_ge_of_ne (p3_ge_of_ne
      (p3_ge_of_ne (p3_ge_of_ne (p3_ge_of_ne hgeEq hne22) hne23) hne24) hne25) hne26)
      hne27) hne28) hne29) hne30)
  have habc := (validNodeAt_children hvn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hop31
  rw [show u32At progBs baseN = 31 from hop31] at hdec
  obtain ⟨ea, eb, ec, hag, hbg, hcg, rfl⟩ := decodeNode_inv_ite hdec
  have hva := nodeValOk_bool (hpr a habc.1) hag
  have hvb := nodeValOk_bool (hpr b habc.2.1) hbg
  have hvc := nodeValOk_bool (hpr c habc.2.2) hcg
  refine wp_join_ret fun Jr hJr =>
    wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans habc.1 hilt) ha_lt32 <|
    head_wp_cmp_ne (va := vals.getD a 0#64) (vb := 0#64) rfl rfl <|
    head_wp_jnz (vc := (vals.getD a 0#64 != 0#64)) rfl
      (fun ht => wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans habc.2.1 hilt) hb_lt32 <|
        head_wp_jump rfl rfl (hJr (vals.getD b 0#64) mem (hQ _ (by
          rw [hget]; exact hvb.symm ▸ bool01_ite_ne0 env ea eb ec (hva ▸ bne_iff_ne.mp ht)))))
      fun hf => wp_idx_load64 hMV (hvl.symm ▸ Nat.lt_trans habc.2.2 hilt) hc_lt32 <|
        head_wp_jump rfl rfl (hJr (vals.getD c 0#64) mem (hQ _ (by
          rw [hget]; exact hvc.symm ▸ bool01_ite_eq0 env ea eb ec (hva ▸ by simpa using hf))))

public theorem ev_node_val_wp (Γ : Env)
    (hRd : Γ.Has "ev_rd32" evRd32Spec)
    (hBv : Γ.Has "ev_node_bv" evNodeBvSpec)
    (hBool : Γ.Has "ev_node_bool" evNodeBoolSpec) :
    ∀ xs m Q X, evNodeValSpec xs m Q X → Func.wp Γ ev_node_val_body xs m Q X := by
  rintro ⟨progPtr, cwOff, ndOff, varValsPtr, valsPtr, i, ⟨⟩⟩ mem Q X
    ⟨progBs, vars, cwords, nodes, prog, varVals, vals, R,
      hm, hvalid64, hparsed, hcons, hpfit, hcwOff, hndOff, hvalsLen, hilt, hprev, hQ⟩
  dsimp only [Func.wp, ev_node_val_body]
  have ⟨_, h4fit, hfit40⟩ := p3_nodes_total_bound hvalid64.valid.total_len hpfit hilt
  have ⟨hbase, _, _, _, _⟩ := nd_idx_base (i := i) hndOff hfit40
  let off := nodesOff (u32At progBs 2) (u32At progBs 4) + 5 * i.toNat
  have hop_n := bv32_u32At_toNat progBs off
  refine head_wp_zext (w := 64) (va := i) rfl (by decide) <|
    head_wp_mul (va := i.setWidth 64) (vb := 5#64) rfl rfl <|
    head_wp_add (va := ndOff) (vb := i.setWidth 64 * 5#64) rfl rfl <|
    wp_ev_rd32_at (off := off) hRd rfl rfl (p3_sep_pull4_1 hm) hbase
      (p3_rd_fit0 h4fit) hpfit <|
    head_wp_cmp_ult (va := BitVec.ofNat 32 (u32At progBs off)) (vb := 22#32) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 (u32At progBs off)).ult 22#32) rfl
      (fun hlt_b => head_wp_call_ret rfl rfl (hBv _ _ _ _
        ⟨progBs, vars, cwords, nodes, prog, varVals, vals, R, hm, hvalid64, hparsed, hcons, hpfit,
          hcwOff, hndOff, hvalsLen, hilt,
          by have h := of_decide_eq_true (p3_bv32_ult ▸ hlt_b); rwa [hop_n] at h, hprev, hQ⟩))
      fun hge_b => head_wp_call_ret rfl rfl (hBool _ _ _ _
        ⟨progBs, vars, cwords, nodes, prog, varVals, vals,
          array (t := i64) varValsPtr varVals ⋆ R, p3_sep_drop_var hm, hvalid64, hparsed, hcons,
          hpfit, hndOff, hvalsLen, hilt, Nat.le_of_not_lt
            (by have h := of_decide_eq_false (p3_bv32_ult ▸ hge_b); rwa [hop_n] at h), hprev, hQ⟩)

end LeanQbe.T.Examples.Bitblast.PropSls
