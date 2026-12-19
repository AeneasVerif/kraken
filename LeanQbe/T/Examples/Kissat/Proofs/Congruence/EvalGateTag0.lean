/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.MatchHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Congruence Gate Re-Evaluation AND-Gate WP (`EvalGateTag0`)

Proves `ev_write_pad_scr_wp` and `ev_tag0_wp` for `evTag0Expr` (AND / wide-AND gate
simplification, substitution, deduplication, unit/equiv folding, and in-place scratch rewrite).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `FC.Head` Micro-Kit -/

private theorem t0_get_eq {α : Type} {xs : List α} {i j : Nat} (h : i = j)
    (hi : i < xs.length) (hj : j < xs.length) : xs[i]'hi = xs[j]'hj := by subst h; rfl
private theorem t0_sub_step {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem t0_lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem t0_add2_lt {g k a l : Nat} (hk : k < a) (h : g + 2 + a ≤ l) : g + 2 + k < l :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
private theorem t0_fr_set_ne {g k idx : Nat} (h : idx < g + 2 ∨ g + 2 + (k + 1) ≤ idx) :
    g + 2 + k ≠ idx ∧ (idx < g + 2 ∨ g + 2 + k ≤ idx) := by
  rcases h with h1 | h2
  · exact ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)), Or.inl h1⟩
  · rw [← Nat.add_assoc] at h2
    exact ⟨Nat.ne_of_lt h2, Or.inr (Nat.le_of_lt h2)⟩
private theorem t0_add1_32 {x : BitVec 32} {n : Nat} (hx : x.toNat < n)
    (hn : n < 2 * dimacsBound) : (x + 1#32).toNat = x.toNat + 1 :=
  bv32_add1_bv_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) (Nat.lt_trans hn (by decide)))
private theorem t0_sub1_32 {x : BitVec 32} (hx : 0 < x.toNat) : (x - 1#32).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr hx)
private theorem t0_addr_u32 (base : BitVec 64) {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; congr 1; rw [← Common.bv64_mul4_eq, Common.bv32_setWidth64_toNat]; rfl
private theorem t0_addr_u8 (base : BitVec 64) {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * n) := by
  subst hn; congr 1
  exact BitVec.eq_of_toNat_eq <| by
    rw [Common.bv32_setWidth64_toNat, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl,
      Nat.one_mul, Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
private theorem t0_addr_g2 (base g : BitVec 64) {k : BitVec 32}
    (hlt : g.toNat + 2 + k.toNat < 2 ^ 64) :
    base + (g + 2#64 + k.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (g.toNat + 2 + k.toNat)) := by
  have hg2 : (g + 2#64).toNat = g.toNat + 2 :=
    bv64_add2_toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
  have hsum : (g + 2#64 + k.setWidth 64).toNat = g.toNat + 2 + k.toNat := by
    rw [bv64_add_toNat (by rw [hg2, Common.bv32_setWidth64_toNat]; exact hlt),
      hg2, Common.bv32_setWidth64_toNat]
  rw [← hsum]; exact congrArg (base + ·) (Common.bv64_mul4_eq _).symm
private theorem t0_addr_k0 (base : BitVec 64) :
    base + BitVec.signExtend 64 0#32 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * 0) := rfl
private theorem t0_set_self_arrVals (vs : ArrVals) : vs.set .tmp_lits vs.tmp_lits = vs :=
  ArrVals.ext fun a => by
    by_cases h : a = .tmp_lits
    · subst h; exact ArrVals.get_set_self vs .tmp_lits _
    · exact ArrVals.get_set_ne (a := .tmp_lits) (b := a) vs h _
private theorem t0_take_eq_range_map (xs : List (BitVec 32)) {n : Nat} (hn : n ≤ xs.length) :
    xs.take n = (List.range n).map (fun i => xs[i]?.getD 0#32) := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_map, List.length_range, Nat.min_eq_left hn]
  · intro i hi1 _
    have hi_x : i < xs.length := Nat.lt_of_lt_of_le (Nat.lt_min.mp (List.length_take ▸ hi1)).1 hn
    rw [List.getElem_take, List.getElem_map, List.getElem_range,
      List.getElem?_eq_getElem hi_x, Option.getD_some]

section Sep
variable {A B C D : Mem 64 → Prop} {m : Mem 64}
private theorem t0_f1 (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h
private theorem t0_u1 (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := (sep_assoc A B C).symm ▸ h
private theorem t0_f2 (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m :=
  sep_assoc B A C ▸ sep_comm A B ▸ h
private theorem t0_u2 (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m :=
  sep_comm B A ▸ (sep_assoc B A C).symm ▸ h
private theorem t0_swap12 (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := t0_f2 (t0_u1 h)
private theorem t0_rot_ab (h : (A ⋆ B ⋆ C ⋆ D) m) : (B ⋆ (A ⋆ C ⋆ D)) m :=
  sep_mono_r (fun _ x => t0_u1 x) (t0_f2 (t0_f1 h))
private theorem t0_unrot_ab (h : (B ⋆ (A ⋆ C ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m :=
  t0_u1 (t0_u2 (sep_mono_r (fun _ x => t0_f1 x) h))
private theorem t0_rot_c (h : (A ⋆ B ⋆ C ⋆ D) m) : (C ⋆ (A ⋆ B ⋆ D)) m :=
  sep_mono_r (fun _ x => t0_u1 x)
    (t0_swap12 (sep_mono_r (fun _ x => t0_swap12 x) (t0_f1 (t0_f1 h))))
private theorem t0_unrot_c (h : (C ⋆ (A ⋆ B ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m :=
  t0_u1 (t0_u1 (sep_mono_r (fun _ x => t0_swap12 x)
    (t0_swap12 (sep_mono_r (fun _ x => t0_f1 x) h))))
end Sep

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem t0_jnz_ult {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (evCmp32 .ult a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem t0_jnz_ugt {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (evCmp32 .ugt a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem t0_jnz_eq {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (evCmp32 .eq a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
private theorem t0_ld32 {P : Mem 64 → Prop} {arr : BitVec 64} {xs : List (BitVec 32)}
    {idx : BitVec 32} {k : Val i32 → Expr Val Cont [i64]}
    (hlt : idx.toNat < xs.length) (hm : (array (t := i32) arr xs ⋆ P) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) : wp Γ Q X (evLd32 arr idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (t0_addr_u32 arr rfl) hlt hm hk
private theorem t0_ldk32_0 {P : Mem 64 → Prop} {arr : BitVec 64} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : 0 < xs.length)
    (hm : (array (t := i32) arr xs ⋆ P) m) (hk : wp Γ Q X (k (xs[0]'hlt)) m) :
    wp Γ Q X (evLdK32 arr 0 k) m :=
  head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (t0_addr_k0 arr) hlt hm hk
private theorem t0_ld8 {P : Mem 64 → Prop} {arr : BitVec 64} {xs : List (BitVec 8)}
    {idx : BitVec 32} {k : Val i8 → Expr Val Cont [i64]}
    (hlt : idx.toNat < xs.length) (hm : (array (t := i8) arr xs ⋆ P) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) : wp Γ Q X (evLd8 arr idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (t0_addr_u8 arr rfl) hlt hm hk
private theorem t0_sgn0_slt {x : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : (x.signExtend 32).slt 0#32 = true → wp Γ Q X e₁ m)
    (hF : (x.signExtend 32).slt 0#32 = false → wp Γ Q X e₂ m) :
    wp Γ Q X (evSgn0 .slt x fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_slt rfl rfl <| head_wp_jnz rfl hT hF
private theorem t0_sgn0_eq {x : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : x.signExtend 32 = 0#32 → wp Γ Q X e₁ m)
    (hF : x.signExtend 32 ≠ 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (evSgn0 .eq x fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_eq rfl rfl <|
    head_wp_jnz rfl (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
private theorem t0_st32_zext {P : Mem 64 → Prop} {arr : BitVec 64} {xs : List (BitVec 32)}
    {idx : BitVec 32} {v : Arg Val i32} {k : Expr Val Cont [i64]}
    (hlt : idx.toNat < xs.length) (hm : (array (t := i32) arr xs ⋆ P) m)
    (hk : ∀ m', (array (t := i32) arr (xs.set idx.toNat v.val) ⋆ P) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun a =>
      evL2 (.mul i64) (.var a.1) (.imm 4) fun b =>
      evL2 (.add i64) (.var arr) (.var b) fun c => .store (t := i32) v (.var c) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (t0_addr_u32 arr rfl) hlt hm hk
end HeadKit

/-! ## 1. Pure AND-Fold Semantic & List Lemmas -/

private theorem t0_andFold_has_false {F_cur : List (List Nat)} {cv : Nat}
    {vals : List (BitVec 8)} (hvs : CongValsSound F_cur cv vals) {lhs : Nat} {rhs : List Nat}
    (hand : AndGateDef (cnfOfClauses F_cur) lhs rhs)
    (hex : ∃ x ∈ rhs, ∃ r < 2 * cv,
      LitEquiv (cnfOfClauses F_cur) x r ∧ vals[r]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [litNeg lhs]) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  obtain ⟨x, hx, r, hr_lt, heqv, hval⟩ := hex
  have hxf : evalLitVal α x = false :=
    (litEquiv_eval hα heqv).trans (cg_entails_neg_eval_false (hvs.false_sound r hr_lt hval) hα)
  have hall_f : rhs.all (evalLitVal α) = false :=
    List.all_eq_false.mpr ⟨x, hx, by rw [hxf]; decide⟩
  have hl0 := andGateDef_eval hα hand; rw [hall_f] at hl0
  exact ⟨litNeg lhs, List.mem_cons_self .., by rw [evalLitVal_litNeg, hl0]; rfl⟩
private theorem t0_andFold_all_true {F_cur : List (List Nat)} {cv : Nat}
    {vals : List (BitVec 8)} (hvs : CongValsSound F_cur cv vals) {lhs : Nat} {rhs : List Nat}
    (hand : AndGateDef (cnfOfClauses F_cur) lhs rhs)
    (hall : ∀ x ∈ rhs, ∃ r < 2 * cv,
      LitEquiv (cnfOfClauses F_cur) x r ∧ vals[r]?.getD 0#8 = 1#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lhs]) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  have hall_t : rhs.all (evalLitVal α) = true := List.all_eq_true.mpr fun x hx => by
    obtain ⟨r, hr_lt, heqv, hval⟩ := hall x hx
    rw [litEquiv_eval hα heqv]; exact cg_entails_eval_true (hvs.true_sound r hr_lt hval) hα
  have hl0 := andGateDef_eval hα hand; rw [hall_t] at hl0
  exact ⟨lhs, List.mem_cons_self .., hl0⟩
private theorem t0_andFold_clash_lhs {F_cur : List (List Nat)} {lhs : Nat} {rhs : List Nat}
    (hand : AndGateDef (cnfOfClauses F_cur) lhs rhs)
    (hx : ∃ x ∈ rhs, LitEquiv (cnfOfClauses F_cur) x (litNeg lhs)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [litNeg lhs]) := by
  refine cg_entails_of_eval_mem fun α hα => ⟨litNeg lhs, List.mem_cons_self .., ?_⟩
  obtain ⟨x, hxm, heqv⟩ := hx; rw [evalLitVal_litNeg]
  have hl0 := andGateDef_eval hα hand
  cases hl : evalLitVal α lhs
  · rfl
  · have hxf : evalLitVal α x = false := by rw [litEquiv_eval hα heqv, evalLitVal_litNeg, hl]; rfl
    have hf : rhs.all (evalLitVal α) = false :=
      List.all_eq_false.mpr ⟨x, hxm, by rw [hxf]; decide⟩
    rw [hl, hf] at hl0; cases hl0
private theorem t0_andFold_clash_pair {F_cur : List (List Nat)} {lhs : Nat}
    {rhs unass : List Nat} (hand : AndGateDef (cnfOfClauses F_cur) lhs rhs)
    (hsub : ∀ l ∈ unass, ∃ x ∈ rhs, LitEquiv (cnfOfClauses F_cur) x l)
    (hcl : ∃ z ∈ unass, litNeg z ∈ unass) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [litNeg lhs]) := by
  refine cg_entails_of_eval_mem fun α hα => ⟨litNeg lhs, List.mem_cons_self .., ?_⟩
  obtain ⟨z, hz1, hz2⟩ := hcl; obtain ⟨x1, hx1, he1⟩ := hsub z hz1
  obtain ⟨x2, hx2, he2⟩ := hsub (litNeg z) hz2
  have hboth : (evalLitVal α x1 && evalLitVal α x2) = false := by
    rw [litEquiv_eval hα he1, litEquiv_eval hα he2, evalLitVal_litNeg]
    cases evalLitVal α z <;> rfl
  have hall_f : rhs.all (evalLitVal α) = false := by
    cases h1 : evalLitVal α x1 with
    | false => exact List.all_eq_false.mpr ⟨x1, hx1, by rw [h1]; decide⟩
    | true =>
      have h2 : evalLitVal α x2 = false := by rw [h1, Bool.true_and] at hboth; exact hboth
      exact List.all_eq_false.mpr ⟨x2, hx2, by rw [h2]; decide⟩
  have hl0 := andGateDef_eval hα hand; rw [hall_f] at hl0; rw [evalLitVal_litNeg, hl0]; rfl

private theorem t0_andFold_eval_iff {F_cur : List (List Nat)} {cv : Nat}
    {vals : List (BitVec 8)} (hvs : CongValsSound F_cur cv vals)
    {lhs : Nat} {rhs unass : List Nat}
    (hand : AndGateDef (cnfOfClauses F_cur) lhs rhs)
    (hfwd : ∀ x ∈ rhs, ∃ r < 2 * cv,
      LitEquiv (cnfOfClauses F_cur) x r ∧ (vals[r]?.getD 0#8 = 1#8 ∨ r ∈ unass))
    (hbwd : ∀ l ∈ unass, ∃ x ∈ rhs, LitEquiv (cnfOfClauses F_cur) x l) :
    ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs = unass.all (evalLitVal α) := by
  intro α hα
  rw [andGateDef_eval hα hand]
  by_cases hu : unass.all (evalLitVal α) = true
  · rw [hu, List.all_eq_true]; intro x hx
    obtain ⟨r, hr_lt, heqv, hval | hmem⟩ := hfwd x hx
    · rw [litEquiv_eval hα heqv]; exact cg_entails_eval_true (hvs.true_sound r hr_lt hval) hα
    · rw [litEquiv_eval hα heqv]; exact List.all_eq_true.mp hu r hmem
  · have huf : unass.all (evalLitVal α) = false := Bool.eq_false_iff.mpr hu
    rw [huf, List.all_eq_false]; rw [List.all_eq_false] at huf
    obtain ⟨l, hl, hlf⟩ := huf; obtain ⟨x, hx, heqv⟩ := hbwd l hl
    exact ⟨x, hx, by rw [litEquiv_eval hα heqv]; exact hlf⟩

private theorem t0_raw_of_rhs {F_cur : List (List Nat)} {scr0 rawS : List (BitVec 32)}
    {g ar_n : Nat} (hscr_ge : g + 2 + ar_n ≤ scr0.length)
    (hraw_eqv : ∀ k < ar_n, LitEquiv (cnfOfClauses F_cur) (scr0[g + 2 + k]?.getD 0#32).toNat
      (rawS[k]?.getD 0#32).toNat) :
    (∀ x ∈ (((scr0.drop (g + 2)).take ar_n).map BitVec.toNat),
      ∃ k < ar_n, LitEquiv (cnfOfClauses F_cur) x (rawS[k]?.getD 0#32).toNat) ∧
    (∀ k < ar_n, ∃ x ∈ (((scr0.drop (g + 2)).take ar_n).map BitVec.toNat),
      LitEquiv (cnfOfClauses F_cur) x (rawS[k]?.getD 0#32).toNat) := by
  refine ⟨fun x hx => ?_, fun k hk => ?_⟩
  · rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hb
    rw [List.length_take, List.length_drop] at hk
    have hk' : k < ar_n := (Nat.lt_min.mp hk).1
    refine ⟨k, hk', ?_⟩
    rw [List.getElem_take, List.getElem_drop] at hget
    have he := hraw_eqv k hk'
    rwa [List.getElem?_eq_getElem (t0_add2_lt hk' hscr_ge), Option.getD_some, hget] at he
  · have hle_dr : ar_n ≤ (scr0.drop (g + 2)).length := by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le' hscr_ge
    have hlt : k < ((scr0.drop (g + 2)).take ar_n).length := by
      rw [List.length_take, Nat.min_eq_left hle_dr]; exact hk
    have hgk := t0_add2_lt hk hscr_ge
    have hmem : scr0[g + 2 + k]'hgk ∈ (scr0.drop (g + 2)).take ar_n := by
      have hm := List.getElem_mem hlt
      rwa [List.getElem_take, List.getElem_drop] at hm
    refine ⟨(scr0[g + 2 + k]'hgk).toNat, List.mem_map_of_mem hmem, ?_⟩
    have he := hraw_eqv k hk
    rwa [List.getElem?_eq_getElem hgk, Option.getD_some] at he

private theorem t0_post_sort {F_cur : List (List Nat)} {vals : List (BitVec 8)}
    {cv0 ar_n na_n maxv : Nat} {rhs : List Nat} {tmpl tmps rawS : List (BitVec 32)}
    (htl_s : tmps.length = maxv) (htl_l : tmpl.length = maxv)
    (hna_le : na_n ≤ ar_n) (har_le : ar_n ≤ maxv)
    (hperm : List.Perm (tmps.take na_n) (tmpl.take na_n))
    (hsub_l : ∀ j < na_n, ∃ k < ar_n, tmpl[j]? = rawS[k]?)
    (hfwd_l : ∀ x ∈ rhs, ∃ r < 2 * cv0, LitEquiv (cnfOfClauses F_cur) x r ∧
      (vals[r]?.getD 0#8 = 1#8 ∨ ∃ j < na_n, (tmpl[j]?.getD 0#32).toNat = r)) :
    (∀ j < na_n, ∃ k < ar_n, tmps[j]? = rawS[k]?) ∧
    (∀ x ∈ rhs, ∃ r < 2 * cv0, LitEquiv (cnfOfClauses F_cur) x r ∧
      (vals[r]?.getD 0#8 = 1#8 ∨ ∃ j < na_n, (tmps[j]?.getD 0#32).toNat = r)) := by
  have hna_mv : na_n ≤ maxv := Nat.le_trans hna_le har_le
  refine ⟨fun j hj => ?_, fun x hx => ?_⟩
  · have hjs : j < tmps.length := Nat.lt_of_lt_of_le hj (htl_s.symm ▸ hna_mv)
    have hmem : tmps[j]'hjs ∈ tmpl.take na_n :=
      hperm.mem_iff.mp (ev_mem_take_of_lt hj (htl_s.symm ▸ hna_mv))
    obtain ⟨q, hq, hgetq⟩ := ev_lt_take_of_mem hmem
    have hq' := Nat.lt_min.mp hq
    obtain ⟨k, hk, hgetk⟩ := hsub_l q hq'.1
    refine ⟨k, hk, ?_⟩
    rw [List.getElem?_eq_getElem hjs, ← hgetq]; exact hgetk
  · obtain ⟨r, hr_lt, heqv, h1 | ⟨j, hj, rfl⟩⟩ := hfwd_l x hx
    · exact ⟨r, hr_lt, heqv, Or.inl h1⟩
    · have hjl : j < tmpl.length := Nat.lt_of_lt_of_le hj (htl_l.symm ▸ hna_mv)
      have hmem : tmpl[j]'hjl ∈ tmps.take na_n :=
        hperm.mem_iff.mpr (ev_mem_take_of_lt hj (htl_l.symm ▸ hna_mv))
      obtain ⟨q, hq, hgetq⟩ := ev_lt_take_of_mem hmem
      have hq' := Nat.lt_min.mp hq
      refine ⟨_, hr_lt, heqv, Or.inr ⟨q, hq'.1, ?_⟩⟩
      rw [hgetq, List.getElem?_eq_getElem hjl]

private theorem t0_dedup_eval {F_cur : List (List Nat)} {vals : List (BitVec 8)} {cv0 : Nat}
    (hvs : CongValsSound F_cur cv0 vals)
    {lhs : BitVec 32} {rhs : List Nat} {tmps tmpd : List (BitVec 32)}
    {ua_n na_n : Nat} (htld : ua_n ≤ tmpd.length)
    (hand0 : AndGateDef (cnfOfClauses F_cur) lhs.toNat rhs)
    (hfwd_s : ∀ x ∈ rhs, ∃ r < 2 * cv0, LitEquiv (cnfOfClauses F_cur) x r ∧
      (vals[r]?.getD 0#8 = 1#8 ∨ ∃ j < na_n, (tmps[j]?.getD 0#32).toNat = r))
    (hcov_d : ∀ j < na_n, ∃ q < ua_n, (tmpd[q]?.getD 0#32) = tmps[j]?.getD 0#32)
    (hsub_raw_d : ∀ j < ua_n, ∃ x ∈ rhs,
      LitEquiv (cnfOfClauses F_cur) x (tmpd[j]?.getD 0#32).toNat) :
    ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs.toNat =
        (List.range ua_n).all (fun i => evalLitVal α (tmpd[i]?.getD 0#32).toNat) := by
  let unass_n := (tmpd.take ua_n).map BitVec.toNat
  have hfwd_n : ∀ x ∈ rhs, ∃ r < 2 * cv0, LitEquiv (cnfOfClauses F_cur) x r ∧
      (vals[r]?.getD 0#8 = 1#8 ∨ r ∈ unass_n) := by
    intro x hx; obtain ⟨r, hr_lt, heqv, h1 | ⟨j, hj, rfl⟩⟩ := hfwd_s x hx
    · exact ⟨r, hr_lt, heqv, Or.inl h1⟩
    · obtain ⟨q, hq, hq_eq⟩ := hcov_d j hj
      refine ⟨_, hr_lt, heqv, Or.inr (List.mem_map.mpr ⟨tmpd[q]?.getD 0#32, ?_, ?_⟩)⟩
      · rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hq htld), Option.getD_some]
        exact ev_mem_take_of_lt hq htld
      · exact congrArg BitVec.toNat hq_eq
  have hbwd_n : ∀ l ∈ unass_n, ∃ x ∈ rhs, LitEquiv (cnfOfClauses F_cur) x l := by
    intro l hl; rw [List.mem_map] at hl; obtain ⟨b, hb, rfl⟩ := hl
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hb
    have hj' := Nat.lt_min.mp (List.length_take ▸ hj)
    rw [List.getElem_take] at hget
    obtain ⟨x, hx, heqv⟩ := hsub_raw_d j hj'.1
    rw [List.getElem?_eq_getElem hj'.2, Option.getD_some, hget] at heqv
    exact ⟨x, hx, heqv⟩
  intro α hα
  rw [t0_andFold_eval_iff hvs hand0 hfwd_n hbwd_n α hα, List.all_map,
    t0_take_eq_range_map tmpd htld, List.all_map]; rfl

private theorem t0_andGateDef_of_range {F_cur : List (List Nat)} {lhs : BitVec 32}
    {tmpd : List (BitVec 32)} {ua_n : Nat} (htld : ua_n ≤ tmpd.length)
    (hev : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs.toNat =
        (List.range ua_n).all (fun i => evalLitVal α (tmpd[i]?.getD 0#32).toNat)) :
    AndGateDef (cnfOfClauses F_cur) lhs.toNat ((tmpd.take ua_n).map BitVec.toNat) := by
  have hev' : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs.toNat = ((tmpd.take ua_n).map BitVec.toNat).all (evalLitVal α) :=
    fun α hα => by rw [t0_take_eq_range_map tmpd htld, List.map_map, List.all_map]; exact hev α hα
  refine ⟨cg_entails_of_eval_mem fun α hα => ?_, fun x hx => cg_entails_of_eval_mem fun α hα => ?_⟩
  · have h := hev' α hα
    cases hl : evalLitVal α lhs.toNat
    · rw [hl] at h
      obtain ⟨x, hx, hxf⟩ := List.all_eq_false.mp h.symm
      exact ⟨litNeg x, List.mem_cons_of_mem _ (List.mem_map_of_mem hx),
        by rw [evalLitVal_litNeg, Bool.eq_false_iff.mpr hxf]; rfl⟩
    · exact ⟨lhs.toNat, List.mem_cons_self .., hl⟩
  · have h := hev' α hα
    cases hl : evalLitVal α lhs.toNat
    · exact ⟨litNeg lhs.toNat, List.mem_cons_self .., by rw [evalLitVal_litNeg, hl]; rfl⟩
    · rw [hl] at h
      exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_self ..), List.all_eq_true.mp h.symm x hx⟩

private theorem t0_dedup_clash {tmpd tmps : List (BitVec 32)} {ua_n si_n na_n : Nat}
    {prev : BitVec 32} (htl : ua_n ≤ tmpd.length) (htmps_len : na_n ≤ tmps.length)
    (hua_pos : 0 < ua_n) (hsi_lt : si_n < na_n)
    (hprev_eq : prev = tmpd[ua_n - 1]'(Nat.lt_of_lt_of_le (Nat.sub_lt hua_pos (by decide)) htl))
    (hsub_tmps : ∀ j < ua_n, ∃ k < na_n, tmpd[j]? = tmps[k]?)
    (hcur_xor : tmps[si_n]'(Nat.lt_of_lt_of_le hsi_lt htmps_len) = prev ^^^ 1#32) :
    ∃ z ∈ (tmps.take na_n).map BitVec.toNat,
      litNeg z ∈ (tmps.take na_n).map BitVec.toNat := by
  have hum1_lt : ua_n - 1 < ua_n := Nat.sub_lt hua_pos (by decide)
  obtain ⟨kp, hkp, hgetp⟩ := hsub_tmps (ua_n - 1) hum1_lt
  have hkp_t : kp < tmps.length := Nat.lt_of_lt_of_le hkp htmps_len
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hum1_lt htl),
    List.getElem?_eq_getElem hkp_t] at hgetp
  have hp_tmps : prev = tmps[kp]'hkp_t := hprev_eq.trans (Option.some.inj hgetp)
  have hcur_mem : (tmps[si_n]'(Nat.lt_of_lt_of_le hsi_lt htmps_len)).toNat ∈
      (tmps.take na_n).map BitVec.toNat :=
    List.mem_map_of_mem (ev_mem_take_of_lt hsi_lt htmps_len)
  have hprev_mem : prev.toNat ∈ (tmps.take na_n).map BitVec.toNat := by
    rw [hp_tmps]; exact List.mem_map_of_mem (ev_mem_take_of_lt hkp htmps_len)
  refine ⟨prev.toNat, hprev_mem, ?_⟩
  rw [← cg_bv32_xor1_eq_litNeg, ← hcur_xor]; exact hcur_mem

private theorem t0_vals_ff_of_slt0 {vals : List (BitVec 8)} {rawS : List (BitVec 32)} {il : Nat}
    (hil : il < rawS.length) (hv : (rawS[il]'hil).toNat < vals.length)
    (hdom : vals[(rawS[il]'hil).toNat]?.getD 0#8 = 0#8 ∨
      vals[(rawS[il]'hil).toNat]?.getD 0#8 = 1#8 ∨ vals[(rawS[il]'hil).toNat]?.getD 0#8 = 0xFF#8)
    (hlt : ((vals[(rawS[il]'hil).toNat]'hv).signExtend 32).slt 0#32 = true) :
    vals[(rawS[il]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 := by
  rw [List.getElem?_eq_getElem hil, Option.getD_some, List.getElem?_eq_getElem hv, Option.getD_some]
  rw [List.getElem?_eq_getElem hv, Option.getD_some] at hdom
  rcases hdom with h | h | h <;> rw [h] at hlt ⊢ <;> first | rfl | exact absurd hlt (by decide)

private theorem t0_vals_1_of_nslt0_ne0 {vals : List (BitVec 8)} {rawS : List (BitVec 32)}
    {il : Nat} (hil : il < rawS.length) (hv : (rawS[il]'hil).toNat < vals.length)
    (hdom : vals[(rawS[il]'hil).toNat]?.getD 0#8 = 0#8 ∨
      vals[(rawS[il]'hil).toNat]?.getD 0#8 = 1#8 ∨ vals[(rawS[il]'hil).toNat]?.getD 0#8 = 0xFF#8)
    (hnslt : ((vals[(rawS[il]'hil).toNat]'hv).signExtend 32).slt 0#32 = false)
    (hne : (vals[(rawS[il]'hil).toNat]'hv).signExtend 32 ≠ 0#32) :
    vals[(rawS[il]?.getD 0#32).toNat]?.getD 0#8 = 1#8 := by
  rw [List.getElem?_eq_getElem hil, Option.getD_some, List.getElem?_eq_getElem hv, Option.getD_some]
  rw [List.getElem?_eq_getElem hv, Option.getD_some] at hdom
  rcases hdom with h | h | h <;> rw [h] at hnslt hne ⊢ <;>
    first | rfl | exact absurd rfl hne | exact absurd hnslt (by decide)

private theorem t0_dedup_set_inv {tmpd tmps : List (BitVec 32)} {ua_n si_n na_n : Nat}
    (hua_le : ua_n ≤ si_n) (hsi_lt : si_n < na_n) (hua_d : ua_n < tmpd.length)
    (hsi_ts : si_n < tmps.length)
    (htail : ∀ j, si_n ≤ j → j < na_n → tmpd[j]? = tmps[j]?)
    (hsub : ∀ j < ua_n, ∃ k < na_n, tmpd[j]? = tmps[k]?)
    (hcov : ∀ j < si_n, ∃ q < ua_n, tmpd[q]?.getD 0#32 = tmps[j]?.getD 0#32) :
    let t' := tmpd.set ua_n (tmps[si_n]'hsi_ts)
    (∀ j, si_n + 1 ≤ j → j < na_n → t'[j]? = tmps[j]?) ∧
    (∀ j < ua_n + 1, ∃ k < na_n, t'[j]? = tmps[k]?) ∧
    (∀ j < si_n + 1, ∃ q < ua_n + 1, t'[q]?.getD 0#32 = tmps[j]?.getD 0#32) := by
  refine ⟨fun j hj1 hj2 => by
      rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hua_le hj1))]
      exact htail j (Nat.le_of_lt hj1) hj2,
    fun j hj => by
      by_cases hju : j = ua_n
      · subst hju; exact ⟨si_n, hsi_lt, by
          rw [List.getElem?_set_self hua_d, List.getElem?_eq_getElem hsi_ts]⟩
      · rw [List.getElem?_set_ne (Ne.symm hju)]; exact hsub j (t0_lt_of_lt_succ_ne hj hju),
    fun j hj => by
      by_cases hjs : j = si_n
      · subst hjs; exact ⟨ua_n, Nat.lt_succ_self _, by
          rw [List.getElem?_set_self hua_d, Option.getD_some,
            List.getElem?_eq_getElem hsi_ts, Option.getD_some]⟩
      · obtain ⟨q, hq, hcq⟩ := hcov j (t0_lt_of_lt_succ_ne hj hjs)
        exact ⟨q, Nat.lt_succ_of_lt hq, by rw [List.getElem?_set_ne (Nat.ne_of_gt hq)]; exact hcq⟩⟩

private theorem t0_pass1_set_inv {tmpl raw rawS : List (BitVec 32)} {vals : List (BitVec 8)}
    {na_n il_n ar_n : Nat} (hna_le : na_n ≤ il_n) (hil_lt : il_n < ar_n)
    (hna_d : na_n < tmpl.length) (hil_r : il_n < rawS.length)
    (htail : ∀ j, il_n ≤ j → j < ar_n → tmpl[j]? = raw[j]?)
    (hsub : ∀ j < na_n, ∃ k < ar_n, tmpl[j]? = rawS[k]?)
    (hnohf : ∀ k < il_n, vals[(rawS[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
      ∃ j < na_n, tmpl[j]? = rawS[k]?) :
    let t' := tmpl.set na_n (rawS[il_n]'hil_r)
    (∀ j, il_n + 1 ≤ j → j < ar_n → t'[j]? = raw[j]?) ∧
    (∀ j < na_n + 1, ∃ k < ar_n, t'[j]? = rawS[k]?) ∧
    (∀ k < il_n + 1, vals[(rawS[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
      ∃ j < na_n + 1, t'[j]? = rawS[k]?) := by
  refine ⟨fun j hj1 hj2 => by
      rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hna_le hj1))]
      exact htail j (Nat.le_of_lt hj1) hj2,
    fun j hj => by
      by_cases hjn : j = na_n
      · subst hjn; exact ⟨il_n, hil_lt, by
          rw [List.getElem?_set_self hna_d, List.getElem?_eq_getElem hil_r]⟩
      · rw [List.getElem?_set_ne (Ne.symm hjn)]; exact hsub j (t0_lt_of_lt_succ_ne hj hjn),
    fun k hk => by
      by_cases hki : k = il_n
      · subst hki; exact Or.inr ⟨na_n, Nat.lt_succ_self _, by
          rw [List.getElem?_set_self hna_d, List.getElem?_eq_getElem hil_r]⟩
      · rcases hnohf k (t0_lt_of_lt_succ_ne hk hki) with h1 | ⟨j, hj, hgj⟩
        · exact Or.inl h1
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, by
            rw [List.getElem?_set_ne (Nat.ne_of_gt hj)]; exact hgj⟩⟩

/-! ## 2. Shared In-Place Scratch Rewrite & Pad Helper (`ev_write_pad_scr_wp`) -/

private theorem ev_carve_scr_tmp {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m := by
  have hm1 := ev_carve_heap (sub := [.scratch_buf, .tmp_lits]) (by decide) (by decide) hm
  rw [ArrSet.cons, ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp] at hm1
  exact t0_u1 (t0_u1 (sep_mono_r (fun _ x => t0_f1 x) (t0_f1 hm1)))

private theorem ev_pack_2 {a b : ArrayFieldTag} {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {v : List (Val a.elemTy)} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : [a, b] ⊆ congEvalGateArrs) (hnd : ([a, b] : List ArrayFieldTag).Nodup)
    (hb : arrAtom h b (vs.set a v) = arrAtom h b vs)
    (hm : (Eq (h.At hp) ⋆ arrAtom h a (vs.set a v) ⋆ arrAtom h b vs ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [a, b])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set a v) R m := by
  have hm1 : (Eq (h.At hp) ⋆ ArrSet h [a, b] (vs.set a v) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [a, b])) vs ⋆ R)) m := by
    rw [ArrSet.cons, ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp, hb]
    exact t0_u1 (sep_mono_r (fun _ x => t0_u1 x) (t0_f1 (t0_f1 hm)))
  have hm2 := ev_overlay_heap hsub hnd rfl hm1
  dsimp only [EvHeap] at hm2 ⊢
  have heq : ArrSet h congEvalGateArrs (cgOverlay [a, b] (vs.set a v) vs) =
      ArrSet h congEvalGateArrs (vs.set a v) :=
    ArrSet.congr_vals fun c _ => by
      by_cases hc : c ∈ [a, b]
      · exact cgOverlay_mem hc
      · rw [cgOverlay_not_mem hc,
          ArrVals.get_set_ne vs (fun h' => hc (by subst h'; exact List.mem_cons_self ..)) v]
  rwa [heq] at hm2

private theorem ev_pack_scr_tmp {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {s : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf s ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .scratch_buf s) R m :=
  ev_pack_2 (a := .scratch_buf) (b := .tmp_lits) (by decide) (by decide)
    (congrArg (array (t := i32) h.tmp_lits)
      (ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) vs (by decide) s))
    (by
      change (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf
          ((vs.set .scratch_buf s).get .scratch_buf) ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆ _) m
      rwa [ArrVals.get_set_self vs .scratch_buf s])

private noncomputable def evWritePadScrAst {V : Ty → Type} {L : List Ty → Type}
    (g ld1 ld3 : V i64) (p16_0 ua : V i32) (J_out : L [i32, .bool, .bool]) : Expr V L [i64] :=
  .group (sig := [[i32]]) (fun J850 => .cons (fun p850 =>
  evCmp32 .ult (.var p850.1) (.var ua) fun v950 => .jnz (.var v950) (
  evL2 (.add i64) (.var g) (.imm 2) fun v951 => .let_ ⟨.zext 32 64, (.var p850.1, ())⟩ fun v952 =>
  evL2 (.add i64) (.var v951) (.var v952.1) fun v953 =>
  evL2 (.mul i64) (.var v953) (.imm 4) fun v954 =>
  evL2 (.add i64) (.var ld1) (.var v954) fun v955 => evLd32 ld3 p850.1 fun ld959 =>
  .store (t := i32) (.var ld959) (.var v955)
    (evL2 (.add i32) (.var p850.1) (.imm 1) fun v960 => .jump J850.1 (.var v960, ()))) (
  .group (sig := [[i32]]) (fun J951 => .cons (fun p951 =>
  evCmp32 .ult (.var p951.1) (.var p16_0) fun v1051 => .jnz (.var v1051) (
  evL2 (.add i64) (.var g) (.imm 2) fun v1052 => .let_ ⟨.zext 32 64, (.var p951.1, ())⟩ fun v1053 =>
  evL2 (.add i64) (.var v1052) (.var v1053.1) fun v1054 =>
  evL2 (.mul i64) (.var v1054) (.imm 4) fun v1055 =>
  evL2 (.add i64) (.var ld1) (.var v1055) fun v1056 =>
  .store (t := i32) (.imm 4294967295) (.var v1056)
    (evL2 (.add i32) (.var p951.1) (.imm 1) fun v1057 => .jump J951.1 (.var v1057, ())))
  (.jump J_out (.var ua, (.imm true, (.imm false, ()))))) .nil) fun J951 =>
  .jump J951.1 (.var p850.1, ()))) .nil) fun J850 => .jump J850.1 (.imm 0, ())

private theorem ev_write_pad_scr_wp (Γ : Env)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi : ArrVals} {hp g : BitVec 64} {m0 : Mem 64}
    {lhs mword p16_0 ua : BitVec 32} {J_out : Cont [i32, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hs0 : vsi.scratch_buf[g_n]? = some lhs)
    (hs1 : vsi.scratch_buf[g_n + 1]? = some mword) (hp16 : p16_0.toNat = congGateArity mword)
    (hua_ge2 : 2 ≤ ua.toNat) (hua_le : ua.toNat ≤ p16_0.toNat)
    (htmp_lt : ∀ k < ua.toNat, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hsem : (mword &&& congGarbFlag) = 0#32 →
      (((mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 64 ∨
        (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword) ∧
        AndGateDef (cnfOfClauses F_cur) lhs.toNat
          ((vsi.tmp_lits.take ua.toNat).map BitVec.toNat)) ∨
      ((mword >>> 28).toNat = 1 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 4 ∧
        XorListGateDef (cnfOfClauses F_cur) lhs.toNat
          ((vsi.tmp_lits.take ua.toNat).map BitVec.toNat)))
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi)
    (hm0 : EvHeap hi0 hp vsi R m0)
    (hJ : ∀ scr' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 hi0 vs0 (vsi.set .scratch_buf scr') →
      EvHeap hi0 hp (vsi.set .scratch_buf scr') R m' →
      J_out (ua, true, false, ()) m') :
    wp Γ Q X (evWritePadScrAst g hi0.scratch_buf hi0.tmp_lits p16_0 ua J_out) m0 := by
  subst hg_n; unfold evWritePadScrAst
  have hsc := hok.1.core.caps.scratch_cap_lt; have hmx := hok.1.core.bounds.max_vars_lt
  have hcv := hok.1.hdr.cur_vars; have hcv_le := hok.1.core.bounds.cur_vars_le
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have hsc_len := hok.1.arr_lens .scratch_buf (by decide)
  have htl_len := hok.1.arr_lens .tmp_lits (by decide)
  rcases congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1 with
    ⟨lhs', mw', eff0, hl0, hm1, hl_lt, hbd, har_str, har_cv, har_max, _, hite_f, _, _, _⟩
  have hmw_eq : mw' = mword := Option.some.inj (hm1.symm.trans hs1)
  have hl_eq : lhs' = lhs := Option.some.inj (hl0.symm.trans hs0); subst mw' lhs'
  have hstr_eq : congGateStride (scr0[g.toNat + 1]?.getD 0#32) = congGateStride mword := by
    have h := hok.2.2.2.2.2.1; rw [hs1, Option.getD_some] at h; exact h.symm
  have hgl_sc := Nat.lt_of_le_of_lt hok.2.2.2.2.2.2.2.1.2.2.2.1 hok.2.2.2.2.2.2.2.1.2.1
  have hbd_ar : g.toNat + 2 + p16_0.toNat ≤ hi0.scratch_cap.toNat :=
    Nat.le_trans (Nat.add_le_add_left (hp16.symm ▸ har_str) _)
      (Nat.le_trans hbd (Nat.le_of_lt hgl_sc))
  have hp16_mv : p16_0.toNat ≤ hi0.max_vars.toNat := Nat.le_trans (hp16.symm ▸ har_cv) hcv_le
  have hua_mv : ua.toNat ≤ hi0.max_vars.toNat := Nat.le_trans hua_le hp16_mv
  have hbd_ua : g.toNat + 2 + ua.toNat ≤ hi0.scratch_cap.toNat :=
    Nat.le_trans (Nat.add_le_add_left hua_le _) hbd_ar
  refine wp_loop_inv (ts := [i32])
    (fun pk mk => pk.1.toNat ≤ ua.toNat ∧ ∃ s : List (BitVec 32),
      s.length = hi0.scratch_cap.toNat ∧
      (∀ idx, (idx < g.toNat + 2 ∨ g.toNat + 2 + pk.1.toNat ≤ idx) →
        s[idx]? = vsi.scratch_buf[idx]?) ∧
      (∀ j < pk.1.toNat, s[g.toNat + 2 + j]? = vsi.tmp_lits[j]?) ∧
      (Eq (hi0.At hp) ⋆ array (t := i32) hi0.scratch_buf s ⋆
        array (t := i32) hi0.tmp_lits vsi.tmp_lits ⋆
        (ArrSet hi0 (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vsi ⋆ R)) mk)
    (fun pk _ => ua.toNat - pk.1.toNat)
    (fun _ hL => head_wp_jump rfl rfl <| hL (0#32, ()) m0 ⟨Nat.zero_le _, vsi.scratch_buf, hsc_len,
      fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), ev_carve_scr_tmp hm0⟩)
    (fun _ ⟨k, ⟨⟩⟩ mk ⟨hk_le, s, hslen, hfr_k, hcp_k, hmk⟩ ihk => by
      dsimp only [Blocks.get, Prod.fst] at hk_le hfr_k hcp_k ⊢
      refine t0_jnz_ult (fun hk_lt => ?_) fun hk_ge => ?_
      · have hk1 : (k + 1#32).toNat = k.toNat + 1 :=
          t0_add1_32 (Nat.lt_of_lt_of_le hk_lt hua_mv) hmx
        have hk_sc : g.toNat + 2 + k.toNat < s.length :=
          hslen.symm ▸ t0_add2_lt hk_lt hbd_ua
        have hk_tl : k.toNat < vsi.tmp_lits.length :=
          htl_len.symm ▸ Nat.lt_of_lt_of_le hk_lt hua_mv
        have haddr := t0_addr_g2 hi0.scratch_buf g (k := k)
          (Nat.lt_trans (hslen ▸ hk_sc) (Nat.lt_trans hsc (by decide)))
        refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          t0_ld32 hk_tl (t0_rot_c hmk) <|
          wp_store_array (t := i32) (by decide) haddr hk_sc (t0_rot_ab hmk) fun m' hm' =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          ihk (k + 1#32, ()) m' (by dsimp only; rw [hk1]; exact t0_sub_step hk_lt)
            ⟨by dsimp only; rw [hk1]; exact Nat.succ_le_of_lt hk_lt,
             s.set (g.toNat + 2 + k.toNat) (vsi.tmp_lits[k.toNat]'hk_tl),
             List.length_set.trans hslen,
             (fun idx hidx => by
               dsimp only at hidx; rw [hk1] at hidx
               have ⟨hne, hprev⟩ := t0_fr_set_ne hidx
               rw [List.getElem?_set_ne hne]; exact hfr_k idx hprev),
             (fun j hj => by
               dsimp only at hj; rw [hk1] at hj
               by_cases hjk : j = k.toNat
               · subst hjk
                 rw [List.getElem?_set_self hk_sc, List.getElem?_eq_getElem hk_tl]
               · rw [List.getElem?_set_ne (fun heq => hjk (Nat.add_left_cancel heq).symm)]
                 exact hcp_k j (t0_lt_of_lt_succ_ne hj hjk)),
             t0_unrot_ab hm'⟩
      · have hk_eq : k.toNat = ua.toNat := Nat.le_antisymm hk_le hk_ge
        refine wp_loop_inv (ts := [i32])
          (fun pj mj => ua.toNat ≤ pj.1.toNat ∧ pj.1.toNat ≤ p16_0.toNat ∧
            ∃ s' : List (BitVec 32), s'.length = hi0.scratch_cap.toNat ∧
              (∀ idx, (idx < g.toNat + 2 ∨ g.toNat + 2 + pj.1.toNat ≤ idx) →
                s'[idx]? = vsi.scratch_buf[idx]?) ∧
              (∀ r < ua.toNat, s'[g.toNat + 2 + r]? = vsi.tmp_lits[r]?) ∧
              (∀ r, ua.toNat ≤ r → r < pj.1.toNat →
                s'[g.toNat + 2 + r]? = some 0xFFFFFFFF#32) ∧
              (Eq (hi0.At hp) ⋆ array (t := i32) hi0.scratch_buf s' ⋆
                array (t := i32) hi0.tmp_lits vsi.tmp_lits ⋆
                (ArrSet hi0 (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vsi ⋆
                  R)) mj)
          (fun pj _ => p16_0.toNat - pj.1.toNat)
          (fun _ hLj => head_wp_jump rfl rfl <| hLj (k, ()) mk
            ⟨hk_eq ▸ Nat.le_refl _, hk_eq ▸ hua_le, s, hslen, hfr_k,
             fun r hr => hcp_k r (hk_eq.symm ▸ hr),
             fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 (hk_eq ▸ h2)) (Nat.lt_irrefl _), hmk⟩)
          (fun _ ⟨j, ⟨⟩⟩ mj ⟨hj_ge, hj_le, s', hs'len, hfr_j, hcp_j, hpad_j, hmj⟩ ihj => by
            dsimp only [Blocks.get, Prod.fst] at hj_ge hj_le hfr_j hpad_j ⊢
            refine t0_jnz_ult (fun hj_lt => ?_) fun hj_ge_p => ?_
            · have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
                t0_add1_32 (Nat.lt_of_lt_of_le hj_lt hp16_mv) hmx
              have hj_sc : g.toNat + 2 + j.toNat < s'.length :=
                hs'len.symm ▸ t0_add2_lt hj_lt hbd_ar
              have haddr := t0_addr_g2 hi0.scratch_buf g (k := j)
                (Nat.lt_trans (hs'len ▸ hj_sc) (Nat.lt_trans hsc (by decide)))
              refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
                head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
                wp_store_array (t := i32) (by decide) haddr hj_sc (t0_rot_ab hmj) fun m' hm' =>
                head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
                ihj (j + 1#32, ()) m' (by dsimp only; rw [hj1]; exact t0_sub_step hj_lt)
                  ⟨by dsimp only; rw [hj1]; exact Nat.le_succ_of_le hj_ge,
                   by dsimp only; rw [hj1]; exact Nat.succ_le_of_lt hj_lt,
                   s'.set (g.toNat + 2 + j.toNat) 0xFFFFFFFF#32, List.length_set.trans hs'len,
                   (fun idx hidx => by
                     dsimp only at hidx; rw [hj1] at hidx
                     have ⟨hne, hprev⟩ := t0_fr_set_ne hidx
                     rw [List.getElem?_set_ne hne]; exact hfr_j idx hprev),
                   (fun r hr => by
                     rw [List.getElem?_set_ne
                       (fun heq => Nat.ne_of_lt (Nat.lt_of_lt_of_le hr hj_ge)
                         (Nat.add_left_cancel heq).symm)]
                     exact hcp_j r hr),
                   (fun r hr1 hr2 => by
                     dsimp only at hr2; rw [hj1] at hr2
                     by_cases hrj : r = j.toNat
                     · subst hrj; exact List.getElem?_set_self hj_sc
                     · rw [List.getElem?_set_ne (fun heq => hrj (Nat.add_left_cancel heq).symm)]
                       exact hpad_j r hr1 (t0_lt_of_lt_succ_ne hr2 hrj)),
                   t0_unrot_ab hm'⟩
            · have hj_eq : j.toNat = p16_0.toNat := Nat.le_antisymm hj_le hj_ge_p
              have htake_eq : (s'.drop (g.toNat + 2)).take ua.toNat =
                  vsi.tmp_lits.take ua.toNat := by
                have hle_dr : ua.toNat ≤ (s'.drop (g.toNat + 2)).length := by
                  rw [List.length_drop, hs'len]; exact Nat.le_sub_of_add_le' hbd_ua
                apply List.ext_getElem
                · rw [List.length_take, List.length_take, Nat.min_eq_left hle_dr,
                    Nat.min_eq_left (htl_len.symm ▸ hua_mv)]
                · intro r hr1 _
                  have hr_ua : r < ua.toNat := (Nat.lt_min.mp (List.length_take ▸ hr1)).1
                  have hr_s : g.toNat + 2 + r < s'.length := hs'len.symm ▸ t0_add2_lt hr_ua hbd_ua
                  have hr_t : r < vsi.tmp_lits.length :=
                    htl_len.symm ▸ Nat.lt_of_lt_of_le hr_ua hua_mv
                  have hget := hcp_j r hr_ua
                  rw [List.getElem?_eq_getElem hr_s, List.getElem?_eq_getElem hr_t] at hget
                  rw [List.getElem_take, List.getElem_take, List.getElem_drop]
                  exact Option.some.inj hget
              have hg0_lt : g.toNat < g.toNat + 2 :=
                Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)
              have hg1_lt : g.toNat + 1 < g.toNat + 2 := Nat.lt_succ_self _
              have hfr_j1 := hfr_j (g.toNat + 1) (Or.inl hg1_lt)
              have hgat' : CongGateAt maxA F_cur hi0.cur_vars.toNat s' g_len g.toNat := by
                refine ⟨lhs, mword, ua.toNat,
                  (hfr_j g.toNat (Or.inl hg0_lt)).trans hs0, hfr_j1.trans hs1,
                  hl_lt, hbd, har_str, har_cv, har_max, hp16 ▸ hua_le, hite_f,
                  (fun hlt => hpad_j ua.toNat (Nat.le_refl _) (hj_eq.symm ▸ hp16.symm ▸ hlt)),
                  (fun r hr => ?_), (fun hng => ⟨hua_ge2, ?_⟩)⟩
                · have hr_tl : r < vsi.tmp_lits.length :=
                    htl_len.symm ▸ Nat.lt_of_lt_of_le hr hua_mv
                  have hr_lt := htmp_lt r hr
                  rw [List.getElem?_eq_getElem hr_tl, Option.getD_some] at hr_lt
                  refine ⟨vsi.tmp_lits[r]'hr_tl,
                    (hcp_j r hr).trans (List.getElem?_eq_getElem hr_tl), ?_, hcv_nat ▸ hr_lt⟩
                  intro heq
                  have h1 := congrArg BitVec.toNat heq
                  rw [show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 from rfl] at h1
                  have h2 : (vsi.tmp_lits[r]'hr_tl).toNat < 4294967295 :=
                    Nat.lt_trans (Nat.lt_of_lt_of_le (hcv_nat ▸ hr_lt)
                      (Nat.mul_le_mul_left 2 hcv_le))
                      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide))
                  exact Nat.ne_of_lt h2 h1
                · rw [htake_eq]
                  rcases hsem hng with h0' | h1'
                  · exact Or.inl h0'
                  · exact Or.inr (Or.inl h1')
              have hok' := evCoreOk_rewrite_g hok hs'len
                (fun idx hdis => hfr_j idx (hdis.imp
                  (fun h1 => Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))
                  (fun h2 => Nat.le_trans (Nat.add_le_add_left (hj_eq.symm ▸ hp16.symm ▸ har_str) _)
                    (hstr_eq ▸ h2))))
                (congrArg (fun x => congGateStride (x.getD 0#32)) hfr_j1)
                (by rw [hfr_j1]; exact hok.2.2.2.2.2.2.2.2.2.2.2.2.2) hgat'
              exact head_wp_jump rfl rfl (hJ s' mj hok' (ev_pack_scr_tmp hmj))))

/-! ## 3. Canonical AND-Gate WP Theorem (`ev_tag0_wp`) -/

private def T0Out (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat) (scr0 scr_in : List (BitVec 32))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64)
    (gtype lhs : BitVec 32) (R : Mem 64 → Prop)
    (p : Tup Val [i32, .bool, .bool]) (mj : Mem 64) : Prop :=
  ∃ hj vsj,
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 hj vs0 vsj ∧
    (p.2.1 = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype p.1 lhs vsj.tmp_lits) ∧
    EvHeap hj hp vsj R mj

private theorem ev_carve_tmp {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {t : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp (vs.set .tmp_lits t) R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits t ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .tmp_lits)) vs ⋆ R)) m := by
  have hm1 := ev_carve_single_heap (a := .tmp_lits) (by decide) hm
  change (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits ((vs.set .tmp_lits t).get .tmp_lits) ⋆
    (ArrSet h (congEvalGateArrs.filter (· ≠ .tmp_lits)) (vs.set .tmp_lits t) ⋆ R)) m at hm1
  rw [ArrVals.get_set_self vs .tmp_lits t, ArrSet.congr_vals fun a ha =>
    ArrVals.get_set_ne (a := .tmp_lits) (b := a) vs
      (of_decide_eq_true (List.mem_filter.mp ha).2) t] at hm1
  exact hm1

private theorem ev_pack_tmp {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {t : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits t ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .tmp_lits)) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .tmp_lits t) R m :=
  ev_set_single_heap (a := .tmp_lits) (by decide) rfl (v := t) (by
    change (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits ((vs.set .tmp_lits t).get .tmp_lits) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .tmp_lits)) vs ⋆ R)) m
    rw [ArrVals.get_set_self vs .tmp_lits t]; exact hm)

private theorem ev_carve_tmp_vals {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {t : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : EvHeap h hp (vs.set .tmp_lits t) R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits t ⋆ array (t := i8) h.values vs.values ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m := by
  have hm1 := ev_carve_heap (sub := [.tmp_lits, .values]) (by decide) (by decide) hm
  rw [ArrSet.cons, ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp] at hm1
  have hm2 : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits ((vs.set .tmp_lits t).tmp_lits) ⋆
      array (t := i8) h.values ((vs.set .tmp_lits t).values) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values]))
        (vs.set .tmp_lits t) ⋆ R)) m :=
    t0_u1 (t0_u1 (sep_mono_r (fun _ x => t0_f1 x) (t0_f1 hm1)))
  rw [show (vs.set .tmp_lits t).tmp_lits = t from ArrVals.get_set_self vs .tmp_lits t,
    show (vs.set .tmp_lits t).values = vs.values from
      ArrVals.get_set_ne (a := .tmp_lits) (b := .values) vs (by decide) t,
    ArrSet.congr_vals (as := congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) fun a ha =>
      ArrVals.get_set_ne (a := .tmp_lits) (b := a) vs
        (fun h' => of_decide_eq_true (List.mem_filter.mp ha).2 (by subst h'; exact by decide)) t]
    at hm2
  exact hm2

private theorem ev_pack_tmp_vals {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {t : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits t ⋆
      array (t := i8) h.values vs.values ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .tmp_lits t) R m :=
  ev_pack_2 (a := .tmp_lits) (b := .values) (by decide) (by decide)
    (congrArg (array (t := i8) h.values)
      (ArrVals.get_set_ne (a := .tmp_lits) (b := .values) vs (by decide) t))
    (by
      change (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits ((vs.set .tmp_lits t).get .tmp_lits)
        ⋆ array (t := i8) h.values vs.values ⋆ _) m
      rwa [ArrVals.get_set_self vs .tmp_lits t])

private noncomputable def evTag0DedupAst {V : Ty → Type} {L : List Ty → Type}
    (h g ctrl_off ld1 ld3 : V i64) (next_ep p16_0 p233_0 ld8 p543_2 : V i32)
    (p543_1 : V .bool) (J645 : L [i32, .bool, .bool, .bool]) : Expr V L [i64] :=
  .group (sig := [[.bool, i32, i32]]) (fun _ => .cons (fun p747 =>
  .group (sig := [[i32, .bool, .bool]]) (fun _ => .cons (fun p847 =>
  .jump J645 (.var p847.1, (.var p847.2.1, (.var p847.2.2.1, (.var p747.1, ()))))) .nil)
    fun J847 =>
  .jnz (.var p747.1) (evL2 (.xor i32) (.var ld8) (.imm 1) fun v848 =>
    evUnitExpr h v848 next_ep (.imm false) fun p851 =>
    .jump J847.1 (.var p233_0, (.imm false, (.var p851, ())))) (
  .group (sig := [[i32, .bool, .bool]]) (fun _ => .cons (fun p848 =>
    .jump J847.1 (.var p848.1, (.var p848.2.1, (.var p848.2.2.1, ())))) .nil) fun J848 =>
  evCmp32 .eq (.var p747.2.1) (.imm 1) fun v849 => .jnz (.var v849) (
    evLdK32 ld3 0 fun ld853 => evEquivExpr h ctrl_off ld8 ld853 next_ep (.imm false) fun p856 =>
    .jump J848.1 (.var p233_0, (.imm false, (.var p856, ()))))
  (evWritePadScrAst g ld1 ld3 p16_0 p747.2.1 J848.1))) .nil) fun J747 =>
  .group (sig := [[i32, i32]]) (fun J748 => .cons (fun p748 =>
  evCmp32 .ult (.var p748.2.1) (.var p543_2) fun v848 => .jnz (.var v848) (
  evLd32 ld3 p748.2.1 fun ld852 => evL2 (.add i32) (.var p748.2.1) (.imm 1) fun v853 =>
  .group (sig := [[.bool]]) (fun _ => .cons (fun _ =>
    .let_ ⟨.zext 32 64, (.var p748.1, ())⟩ fun v954 =>
    evL2 (.mul i64) (.var v954.1) (.imm 4) fun v955 =>
    evL2 (.add i64) (.var ld3) (.var v955) fun v956 =>
    .store (t := i32) (.var ld852) (.var v956)
      (evL2 (.add i32) (.var p748.1) (.imm 1) fun v957 =>
        .jump J748.1 (.var v957, (.var v853, ())))) .nil) fun J854 =>
  evCmp32 .ugt (.var p748.1) (.imm 0) fun v855 => .jnz (.var v855) (
    evL2 (.sub i32) (.var p748.1) (.imm 1) fun v856 => evLd32 ld3 v856 fun ld860 =>
    evCmp32 .eq (.var ld852) (.var ld860) fun v861 =>
    .jnz (.var v861) (.jump J748.1 (.var p748.1, (.var v853, ()))) (
    evL2 (.xor i32) (.var ld860) (.imm 1) fun v862 =>
    evCmp32 .eq (.var ld852) (.var v862) fun v863 =>
    .jnz (.var v863) (.jump J747.1 (.imm true, (.var p748.1, (.var v853, ()))))
      (.jump J854.1 (.var p543_1, ())))) (.jump J854.1 (.var p543_1, ())))
  (.jump J747.1 (.var p543_1, (.var p748.1, (.var p748.2.1, ()))))) .nil)
    fun J748 => .jump J748.1 (.imm 0, (.imm 0, ()))

private theorem ev_tag0_dedup_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ctrl64 : BitVec 64} {ms : Mem 64}
    {next_ep p16_0 gtype eff_a lhs mword na : BitVec 32}
    {rawS tmps : List (BitVec 32)} {rhs : List Nat}
    {J645 : Cont [i32, .bool, .bool, .bool]} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hctrl : ctrl64.toNat = ctrl_off) (hgtype : gtype = 0#32)
    (hs0 : vsi0.scratch_buf[g_n]? = some lhs)
    (hs1 : vsi0.scratch_buf[g_n + 1]? = some mword)
    (hp16 : p16_0.toNat = congGateArity mword)
    (hmw_tag : (mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 64 ∨
      (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword)
    (heff_le : eff_a.toNat ≤ p16_0.toNat)
    (heff_cv : eff_a.toNat ≤ h0.cur_vars.toNat) (heff_max : eff_a.toNat ≤ maxA)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hand0 : AndGateDef (cnfOfClauses F_cur) lhs.toNat rhs)
    (hrhs_of_raw : ∀ k < eff_a.toNat, ∃ x ∈ rhs,
      LitEquiv (cnfOfClauses F_cur) x (rawS[k]?.getD 0#32).toNat)
    (hraw_lt : ∀ k < eff_a.toNat, (rawS[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hna_pos : 0 < na.toNat) (hna_le : na.toNat ≤ eff_a.toNat)
    (htl_s : tmps.length = hi0.max_vars.toNat)
    (hsub_s : ∀ j < na.toNat, ∃ k < eff_a.toNat, tmps[j]? = rawS[k]?)
    (hfwd_s : ∀ x ∈ rhs, ∃ r < 2 * h0.cur_vars.toNat, LitEquiv (cnfOfClauses F_cur) x r ∧
      (vsi0.values[r]?.getD 0#8 = 1#8 ∨ ∃ j < na.toNat, (tmps[j]?.getD 0#32).toNat = r))
    (hms : EvHeap hi0 hp (vsi0.set .tmp_lits tmps) R ms)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ645 : ∀ har' nh' ch' cl' mj,
      T0Out maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 vs0 hp
        gtype lhs R (har', nh', ch', ()) mj → J645 (har', nh', ch', cl', ()) mj) :
    wp Γ Q X (evTag0DedupAst hp g ctrl64 hi0.scratch_buf hi0.tmp_lits next_ep p16_0 eff_a lhs na
      false J645) ms := by
  subst hctrl hg_n
  have hmx := hok0.1.core.bounds.max_vars_lt
  have hvs0 := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  have hcv := hok0.1.hdr.cur_vars; have hcv_le := hok0.1.core.bounds.cur_vars_le
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have hna_cv := Nat.le_trans hna_le heff_cv
  have hna_mv : na.toNat ≤ hi0.max_vars.toNat := Nat.le_trans (hcv_nat ▸ hna_cv) hcv_le
  let P_t0 := T0Out maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
    h0 vs0 hp gtype lhs R
  unfold evTag0DedupAst
  refine wp_loop_break_group (brkTs := [.bool, i32, i32]) (lpTs := [i32, i32])
    (fun pb md => ∃ tmpd : List (BitVec 32), tmpd.length = hi0.max_vars.toNat ∧
      pb.2.1.toNat ≤ na.toNat ∧ (∀ j < pb.2.1.toNat, ∃ k < na.toNat, tmpd[j]? = tmps[k]?) ∧
      (pb.1 = true → ∃ z ∈ (tmps.take na.toNat).map BitVec.toNat,
        litNeg z ∈ (tmps.take na.toNat).map BitVec.toNat) ∧
      (pb.1 = false → 0 < pb.2.1.toNat ∧
        ∀ j < na.toNat, ∃ q < pb.2.1.toNat, tmpd[q]?.getD 0#32 = tmps[j]?.getD 0#32) ∧
      EvHeap hi0 hp (vsi0.set .tmp_lits tmpd) R md)
    (fun remd pl md => remd = na.toNat - pl.2.1.toNat ∧ ∃ tmpd : List (BitVec 32),
      tmpd.length = hi0.max_vars.toNat ∧ pl.1.toNat ≤ pl.2.1.toNat ∧ pl.2.1.toNat ≤ na.toNat ∧
      (0 < pl.2.1.toNat → 0 < pl.1.toNat) ∧
      (∀ j, pl.2.1.toNat ≤ j → j < na.toNat → tmpd[j]? = tmps[j]?) ∧
      (∀ j < pl.1.toNat, ∃ k < na.toNat, tmpd[j]? = tmps[k]?) ∧
      (∀ j < pl.2.1.toNat, ∃ q < pl.1.toNat, tmpd[q]?.getD 0#32 = tmps[j]?.getD 0#32) ∧
      EvHeap hi0 hp (vsi0.set .tmp_lits tmpd) R md) ?_ ?_ ?_
  · rintro _ ⟨clash, ua, _, ⟨⟩⟩ md ⟨tmpd, htl_d, hua_le, hsub_tmps, hcl_d, huf_d, hmd⟩
    dsimp only [Blocks.get, Prod.fst, Prod.snd] at hua_le hsub_tmps hcl_d huf_d ⊢
    have hokd := evCoreOk_tmp hok0 htl_d
    have hsub_d : ∀ j < ua.toNat, ∃ k < eff_a.toNat, tmpd[j]? = rawS[k]? := fun j hj => by
      obtain ⟨k, hk, h1⟩ := hsub_tmps j hj; obtain ⟨kr, hkr, h2⟩ := hsub_s k hk
      exact ⟨kr, hkr, h1.trans h2⟩
    have hsub_raw_d : ∀ j < ua.toNat, ∃ x ∈ rhs,
        LitEquiv (cnfOfClauses F_cur) x (tmpd[j]?.getD 0#32).toNat := fun j hj => by
      obtain ⟨k, hk, hget⟩ := hsub_d j hj; obtain ⟨x, hx, he⟩ := hrhs_of_raw k hk
      exact ⟨x, hx, by rwa [hget]⟩
    have htmpd_lt : ∀ j < ua.toNat, (tmpd[j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat :=
      fun j hj => by obtain ⟨k, hk, hget⟩ := hsub_d j hj; rw [hget]; exact hraw_lt k hk
    refine wp_join_group P_t0 (fun _ ⟨har', nh', ch', ⟨⟩⟩ mj h => by
      rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ645 har' nh' ch' clash mj h)) ?_
    intro J847 hJ847
    refine head_wp_jnz rfl (fun hcl_t => ?_) fun hcl_f => ?_
    · have hsub_unass : ∀ l ∈ (tmps.take na.toNat).map BitVec.toNat,
          ∃ x ∈ rhs, LitEquiv (cnfOfClauses F_cur) x l := fun l hl => by
        rw [List.mem_map] at hl; obtain ⟨b, hb, rfl⟩ := hl
        obtain ⟨j, hj, hget⟩ := ev_lt_take_of_mem hb
        obtain ⟨k, hk, hgk⟩ := hsub_s j (Nat.lt_min.mp hj).1; obtain ⟨x, hx, he⟩ := hrhs_of_raw k hk
        refine ⟨x, hx, ?_⟩; rw [← hgk, hget, Option.getD_some] at he; exact he
      have hun := t0_andFold_clash_pair hand0 hsub_unass (hcl_d hcl_t)
      refine head_wp_xor rfl rfl <|
        ev_unit_wp Γ hUnit hokd (ev_bv32_xor1_lt_cv hlhs_lt)
          (by change (cnfOfClauses F_cur).EntailsClause (cnfClause [(lhs ^^^ 1#32).toNat])
              rw [cg_bv32_xor1_eq_litNeg]; exact hun) hmd hQ2
          fun ch' h' vs' m' _ _ hok' hm' =>
            head_wp_jump rfl rfl <| hJ847 (eff_a, false, ch', ()) m'
              ⟨h', vs', hok', (fun h => Bool.noConfusion h), hm'⟩
    · obtain ⟨hua_pos, hcov_d⟩ := huf_d hcl_f
      have hua_td : ua.toNat ≤ tmpd.length := htl_d.symm ▸ Nat.le_trans hua_le hna_mv
      have hev_d := t0_dedup_eval (hcv ▸ hvs0) hua_td hand0 hfwd_s hcov_d hsub_raw_d
      have h0_d : 0 < tmpd.length := Nat.lt_of_lt_of_le hua_pos hua_td
      refine wp_join_group P_t0 (fun _ ⟨har', nh', ch', ⟨⟩⟩ mj h => by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ847 (har', nh', ch', ()) mj h)) ?_
      intro J848 hJ848
      refine t0_jnz_eq (fun hua_eq1 => ?_) fun hua_ne1 => ?_
      · have hua1 : ua.toNat = 1 := congrArg BitVec.toNat hua_eq1
        have ht0_lt : (tmpd[0]'h0_d).toNat < 2 * h0.cur_vars.toNat := by
          have h := htmpd_lt 0 hua_pos; rwa [List.getElem?_eq_getElem h0_d, Option.getD_some] at h
        have ht0_eqv : LitEquiv (cnfOfClauses F_cur) lhs.toNat (tmpd[0]'h0_d).toNat :=
          ev_litEquiv_of_eval fun α hα => by
            have h := hev_d α hα
            rw [hua1, List.range_one, List.all_cons, List.all_nil, Bool.and_true,
              List.getElem?_eq_getElem h0_d, Option.getD_some] at h
            exact h
        refine t0_ldk32_0 h0_d (t0_f2 (ev_carve_tmp hmd)) <|
          ev_equiv_wp Γ hEquiv rfl hokd hlhs_lt ht0_lt ht0_eqv hmd hQ2
            fun ch' h' vs' m' _ _ hok' hm' =>
              head_wp_jump rfl rfl <| hJ848 (eff_a, false, ch', ()) m'
                ⟨h', vs', hok', (fun h => Bool.noConfusion h), hm'⟩
      · have hua_ge2 : 2 ≤ ua.toNat := Nat.succ_le_of_lt
          (Nat.lt_of_le_of_ne hua_pos fun h => hua_ne1 (BitVec.eq_of_toNat_eq h.symm))
        have hsb_d : (vsi0.set .tmp_lits tmpd).scratch_buf = vsi0.scratch_buf :=
          ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vsi0 (by decide) tmpd
        have htmp_self : (vsi0.set .tmp_lits tmpd).tmp_lits = tmpd :=
          ArrVals.get_set_self vsi0 .tmp_lits tmpd
        have hua_p16 : ua.toNat ≤ p16_0.toNat := Nat.le_trans hua_le (Nat.le_trans hna_le heff_le)
        refine ev_write_pad_scr_wp Γ rfl (hsb_d.symm ▸ hs0) (hsb_d.symm ▸ hs1) hp16
          hua_ge2 hua_p16 (by rw [htmp_self]; exact htmpd_lt)
          (fun _ => Or.inl ⟨hmw_tag,
            by rw [htmp_self]; exact t0_andGateDef_of_range hua_td hev_d⟩)
          hokd hmd fun scr' m' hok' hm' => ?_
        have htmp_s : ((vsi0.set .tmp_lits tmpd).set .scratch_buf scr').tmp_lits = tmpd :=
          (ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) _ (by decide) scr').trans
            htmp_self
        exact hJ848 (ua, true, false, ()) m' ⟨hi0, _, hok',
          fun _ => ⟨hlhs_lt, Nat.le_trans hua_le hna_cv,
            Nat.le_trans hua_le (Nat.le_trans hna_le heff_max), hua_ge2,
            by rw [htmp_s]; exact htmpd_lt, Or.inl rfl, fun _ => by rw [htmp_s]; exact hev_d,
            fun h => absurd (hgtype.symm.trans h) (by decide),
            fun h => absurd (hgtype.symm.trans h) (by decide), Or.inl hgtype⟩, hm'⟩
  · rintro Bd Ld remd ⟨ua, si, ⟨⟩⟩ md hBd hLd
      ⟨rfl, tmpd, htl_d, hua_le, hsi_le, hua_pos_if, htail_d, hsub_tmps, hcov_d, hmd⟩
    dsimp only [Blocks.get, Prod.fst, Prod.snd] at *
    have hm_tl := ev_carve_tmp hmd
    refine t0_jnz_ult (fun hsi_lt => ?_) fun hsi_ge => ?_
    · have hsi_tl : si.toNat < tmpd.length := htl_d.symm ▸ Nat.lt_of_lt_of_le hsi_lt hna_mv
      have hsi_ts : si.toNat < tmps.length := htl_s.symm ▸ Nat.lt_of_lt_of_le hsi_lt hna_mv
      have hua_d : ua.toNat < tmpd.length := Nat.lt_of_le_of_lt hua_le hsi_tl
      let cur := tmps[si.toNat]'hsi_ts
      have hcur_tl : tmpd[si.toNat]'hsi_tl = cur := by
        have h1 := (htail_d si.toNat (Nat.le_refl _) hsi_lt).trans (List.getElem?_eq_getElem hsi_ts)
        rw [List.getElem?_eq_getElem hsi_tl] at h1; exact Option.some.inj h1
      have hsi1 : (si + 1#32).toNat = si.toNat + 1 :=
        t0_add1_32 (Nat.lt_of_lt_of_le hsi_lt hna_mv) hmx
      have hua1 : (ua + 1#32).toNat = ua.toNat + 1 :=
        t0_add1_32 (Nat.lt_of_le_of_lt hua_le (Nat.lt_of_lt_of_le hsi_lt hna_mv)) hmx
      refine t0_ld32 hsi_tl (t0_f2 hm_tl) <| head_wp_add rfl rfl ?_
      refine wp_join_group (ts := [.bool]) (fun _ md' => md' = md)
        (fun _ ⟨_, ⟨⟩⟩ md' hmd' => by
          subst hmd'; rw [Blocks.get_here]
          refine t0_st32_zext hua_d (t0_f2 hm_tl) fun m' hm' =>
            head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
          obtain ⟨ht', hs', hc'⟩ := t0_dedup_set_inv hua_le hsi_lt hua_d hsi_ts
            htail_d hsub_tmps hcov_d
          rw [hcur_tl] at hm'
          exact hLd (na.toNat - (si + 1#32).toNat) (ua + 1#32, si + 1#32, ()) m'
            (by rw [hsi1]; exact t0_sub_step hsi_lt)
            ⟨rfl, tmpd.set ua.toNat cur, List.length_set.trans htl_d,
             by dsimp only; rw [hsi1, hua1]; exact Nat.succ_le_succ hua_le,
             by dsimp only; rw [hsi1]; exact Nat.succ_le_of_lt hsi_lt,
             fun _ => by dsimp only; rw [hua1]; exact Nat.succ_pos _,
             fun j hj1 hj2 => ht' j (by dsimp only at hj1; rwa [hsi1] at hj1) hj2,
             fun j hj => hs' j (by dsimp only at hj; rwa [hua1] at hj),
             fun j hj => by dsimp only at hj ⊢; rw [hua1]; exact hc' j (hsi1 ▸ hj),
             ev_pack_tmp (t0_u2 hm')⟩) ?_
      intro J854 hJ854
      refine t0_jnz_ugt (fun hua_pos => ?_) (fun _ => head_wp_jump rfl rfl (hJ854 _ md rfl))
      have hum1_lt : ua.toNat - 1 < ua.toNat := Nat.sub_lt hua_pos (by decide)
      have hum1_d : ua.toNat - 1 < tmpd.length := Nat.lt_trans hum1_lt hua_d
      have hum1_eq : (ua - 1#32).toNat = ua.toNat - 1 := t0_sub1_32 hua_pos
      refine head_wp_sub rfl rfl <|
        t0_ld32 (hum1_eq.symm ▸ hum1_d) (t0_f2 hm_tl) <|
        t0_jnz_eq (fun heq_dup => ?_) fun _ =>
        head_wp_xor rfl rfl <| t0_jnz_eq (fun heq_xor => ?_)
          (fun _ => head_wp_jump rfl rfl (hJ854 _ md rfl))
      · have hcp : cur = tmpd[ua.toNat - 1]'hum1_d := by
          change tmpd[si.toNat]'hsi_tl = tmpd[(ua - 1#32).toNat]'_ at heq_dup
          rw [← hcur_tl, heq_dup]; exact t0_get_eq hum1_eq _ _
        refine head_wp_jump rfl rfl <| hLd (na.toNat - (si + 1#32).toNat) (ua, si + 1#32, ()) md
          (by rw [hsi1]; exact t0_sub_step hsi_lt)
          ⟨rfl, tmpd, htl_d, by dsimp only; rw [hsi1]; exact Nat.le_succ_of_le hua_le,
           by dsimp only; rw [hsi1]; exact Nat.succ_le_of_lt hsi_lt, fun _ => hua_pos,
           fun j hj1 hj2 => htail_d j (Nat.le_of_lt (by dsimp only at hj1; rwa [hsi1] at hj1)) hj2,
           hsub_tmps, fun j hj => by
             dsimp only at hj; rw [hsi1] at hj
             by_cases hjs : j = si.toNat
             · subst hjs; refine ⟨ua.toNat - 1, hum1_lt, ?_⟩
               rw [List.getElem?_eq_getElem hum1_d, Option.getD_some, ← hcp,
                 List.getElem?_eq_getElem hsi_ts, Option.getD_some]
             · exact hcov_d j (t0_lt_of_lt_succ_ne hj hjs), hmd⟩
      · have hcx : cur = tmpd[ua.toNat - 1]'hum1_d ^^^ 1#32 := by
          change tmpd[si.toNat]'hsi_tl = tmpd[(ua - 1#32).toNat]'_ ^^^ 1#32 at heq_xor
          rw [← hcur_tl, heq_xor]; exact congrArg (· ^^^ 1#32) (t0_get_eq hum1_eq _ _)
        have hcl := t0_dedup_clash (htl_d.symm ▸ Nat.le_trans (Nat.le_trans hua_le hsi_le) hna_mv)
          (htl_s.symm ▸ hna_mv) hua_pos hsi_lt rfl hsub_tmps hcx
        exact head_wp_jump rfl rfl <| hBd (true, ua, si + 1#32, ()) md
          ⟨tmpd, htl_d, Nat.le_trans hua_le hsi_le, hsub_tmps, fun _ => hcl,
           (fun h => Bool.noConfusion h), hmd⟩
    · have hsi_eq : si.toNat = na.toNat := Nat.le_antisymm hsi_le hsi_ge
      rw [hsi_eq] at hua_pos_if hcov_d
      exact head_wp_jump rfl rfl <| hBd (false, ua, si, ()) md
        ⟨tmpd, htl_d, hsi_eq ▸ hua_le, hsub_tmps, (fun h => Bool.noConfusion h),
         fun _ => ⟨hua_pos_if hna_pos, hcov_d⟩, hmd⟩
  · intro _ Ld _ hLd
    exact head_wp_jump rfl rfl <| hLd na.toNat (0#32, 0#32, ()) ms
      ⟨rfl, tmps, htl_s, Nat.zero_le _, Nat.zero_le _, fun h => absurd h (Nat.not_lt_zero _),
       fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
       fun _ h => absurd h (Nat.not_lt_zero _), hms⟩

public theorem ev_tag0_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ctrl64 : BitVec 64} {m0 : Mem 64}
    {next_ep p16_0 gtype eff_a lhs mword mode dst_lit : BitVec 32} {is_simp : Bool}
    {J541 : Cont [i32, i32, i32, .bool, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hctrl : ctrl64.toNat = ctrl_off) (hgtype : gtype = 0#32)
    (hs0 : vsi0.scratch_buf[g_n]? = some lhs)
    (hs1 : vsi0.scratch_buf[g_n + 1]? = some mword)
    (hp16 : p16_0.toNat = congGateArity mword)
    (hmw_tag : (mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 64 ∨
      (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword)
    (heff_le : eff_a.toNat ≤ p16_0.toNat)
    (heff_cv : eff_a.toNat ≤ h0.cur_vars.toNat) (heff_max : eff_a.toNat ≤ maxA)
    (hscr_ge : g_n + 2 + eff_a.toNat ≤ vsi0.scratch_buf.length)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hand0 : AndGateDef (cnfOfClauses F_cur) lhs.toNat
      (((vsi0.scratch_buf.drop (g_n + 2)).take eff_a.toNat).map BitVec.toNat))
    (hmode_eqv : is_simp = false → dst_lit.toNat < 2 * h0.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    (htmp_i : ∀ k < eff_a.toNat, (vsi0.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      vsi0.tmp_lits[k]? = vsi0.scratch_buf[g_n + 2 + k]?)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ541 : ∀ har' nh' ch' h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      (nh' = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype har' lhs vs'.tmp_lits) →
      EvHeap h' hp vs' R m' → J541 (lhs, gtype, har', nh', ch', false, ()) m') :
    wp Γ Q X (evTag0Expr hp g ctrl64 hi0.scratch_buf hi0.tmp_lits hi0.values next_ep p16_0 gtype
      eff_a lhs mode dst_lit is_simp J541) m0 := by
  subst hctrl hg_n
  have hmx := hok0.1.core.bounds.max_vars_lt
  have hvs0 := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  have hcv := hok0.1.hdr.cur_vars; have hcv_le := hok0.1.core.bounds.cur_vars_le
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have heff_vsi : eff_a.toNat ≤ hi0.max_vars.toNat := Nat.le_trans (hcv_nat ▸ heff_cv) hcv_le
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have hvlen0 : vsi0.values.length = 2 * hi0.max_vars.toNat := hok0.1.arr_lens .values (by decide)
  let rhs := ((vsi0.scratch_buf.drop (g.toNat + 2)).take eff_a.toNat).map BitVec.toNat
  let raw := vsi0.tmp_lits.take eff_a.toNat
  let substLit : BitVec 32 → BitVec 32 := fun x =>
    if is_simp = false ∧ x = mode then dst_lit
    else if is_simp = false ∧ x = (mode ^^^ 1#32) then (dst_lit ^^^ 1#32) else x
  let rawS := raw.map substLit
  have hraw_len : raw.length = eff_a.toNat := by
    rw [List.length_take, htmpl0, Nat.min_eq_left heff_vsi]
  have hrawS_len : rawS.length = eff_a.toNat := by rw [List.length_map, hraw_len]
  have hrawS_get : ∀ k < eff_a.toNat, rawS[k]?.getD 0#32 = substLit (raw[k]?.getD 0#32) :=
    fun k hk => by
      rw [List.getElem?_eq_getElem (hrawS_len.symm ▸ hk),
        List.getElem?_eq_getElem (hraw_len.symm ▸ hk), Option.getD_some, Option.getD_some]
      exact List.getElem_map ..
  have hrawS_lt : ∀ k < eff_a.toNat, (rawS[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat :=
    fun k hk => by
    rw [hrawS_get k hk]; dsimp only [substLit]
    by_cases h1 : is_simp = false ∧ raw[k]?.getD 0#32 = mode
    · rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn]; exact (hmode_eqv h1.1).1
    · rw [ite_eq_right_iff.mpr fun hp => absurd hp h1]
      by_cases h2 : is_simp = false ∧ raw[k]?.getD 0#32 = mode ^^^ 1#32
      · rw [ite_eq_left_iff.mpr fun hn => absurd h2 hn]
        exact ev_bv32_xor1_lt_cv (hmode_eqv h2.1).1
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp h2]
        have h := (htmp_i k hk).1; simpa only [raw, List.getElem?_take_of_lt hk] using h
  have hrawS_eqv : ∀ k < eff_a.toNat,
      LitEquiv (cnfOfClauses F_cur) (vsi0.scratch_buf[g.toNat + 2 + k]?.getD 0#32).toNat
        (rawS[k]?.getD 0#32).toNat := fun k hk => by
    rw [hrawS_get k hk]; dsimp only [substLit]
    have hget : raw[k]?.getD 0#32 = vsi0.scratch_buf[g.toNat + 2 + k]?.getD 0#32 := by
      simp only [raw, List.getElem?_take_of_lt hk, (htmp_i k hk).2]
    rw [hget]
    by_cases h1 : is_simp = false ∧ vsi0.scratch_buf[g.toNat + 2 + k]?.getD 0#32 = mode
    · rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn, h1.2]; exact (hmode_eqv h1.1).2
    · rw [ite_eq_right_iff.mpr fun hp => absurd hp h1]
      by_cases h2 : is_simp = false ∧ vsi0.scratch_buf[g.toNat + 2 + k]?.getD 0#32 = mode ^^^ 1#32
      · rw [ite_eq_left_iff.mpr fun hn => absurd h2 hn, h2.2]
        exact ev_litEquiv_xor1 (hmode_eqv h2.1).2
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp h2]
        exact ev_litEquiv_of_eval fun _ _ => rfl
  obtain ⟨hraw_of_rhs, hrhs_of_raw⟩ := t0_raw_of_rhs hscr_ge hrawS_eqv
  let P_t0 := T0Out maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
    h0 vs0 hp gtype lhs R
  unfold evTag0Expr
  refine wp_loop_break_group (brkTs := [.bool, .bool, i32, i32]) (lpTs := [i32, i32])
    (fun pb ml => ∃ tmpl : List (BitVec 32), tmpl.length = hi0.max_vars.toNat ∧
      pb.2.2.1.toNat ≤ eff_a.toNat ∧
      (pb.1 = true → ∃ k < eff_a.toNat,
        vsi0.values[(rawS[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) ∧
      (pb.2.1 = true → ∃ k < eff_a.toNat, rawS[k]?.getD 0#32 = lhs ^^^ 1#32) ∧
      (pb.1 = false → pb.2.1 = false →
        (∀ j < pb.2.2.1.toNat, ∃ k < eff_a.toNat, tmpl[j]? = rawS[k]?) ∧
        (∀ k < eff_a.toNat, vsi0.values[(rawS[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
          ∃ j < pb.2.2.1.toNat, tmpl[j]? = rawS[k]?)) ∧
      EvHeap hi0 hp (vsi0.set .tmp_lits tmpl) R ml)
    (fun rem pl ml => rem = eff_a.toNat - pl.2.1.toNat ∧ ∃ tmpl : List (BitVec 32),
      tmpl.length = hi0.max_vars.toNat ∧ pl.1.toNat ≤ pl.2.1.toNat ∧ pl.2.1.toNat ≤ eff_a.toNat ∧
      (∀ j, pl.2.1.toNat ≤ j → j < eff_a.toNat → tmpl[j]? = raw[j]?) ∧
      (∀ j < pl.1.toNat, ∃ k < eff_a.toNat, tmpl[j]? = rawS[k]?) ∧
      (∀ k < pl.2.1.toNat, vsi0.values[(rawS[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
        ∃ j < pl.1.toNat, tmpl[j]? = rawS[k]?) ∧
      EvHeap hi0 hp (vsi0.set .tmp_lits tmpl) R ml) ?_ ?_ ?_
  · rintro _ ⟨hf, cl, na, _, ⟨⟩⟩ ml ⟨tmpl, htl_l, hna_le, hhf_l, hcl_l, hnohf_l, hml⟩
    dsimp only [Blocks.get, Prod.fst, Prod.snd] at hna_le hhf_l hcl_l hnohf_l ⊢
    have hokl := evCoreOk_tmp hok0 htl_l
    refine wp_join_group (ts := [i32, .bool, .bool, .bool])
      (fun p mj => P_t0 (p.1, p.2.1, p.2.2.1, ()) mj)
      (fun _ ⟨har', nh', ch', _, ⟨⟩⟩ mj ⟨hj, vsj, hk, hg, hm⟩ => by
        rw [Blocks.get_here]
        exact head_wp_jump rfl rfl (hJ541 har' nh' ch' hj vsj mj hk hg hm)) ?_
    intro J643 hJ643
    refine wp_join_group (ts := []) (fun () m644 => m644 = ml ∧ (hf = true ∨ cl = true))
      (fun _ () m644 ⟨hm_eq, hor⟩ => by
        subst hm_eq
        have hun : (cnfOfClauses F_cur).EntailsClause (cnfClause [litNeg lhs.toNat]) := by
          rcases hor with hhf | hcl
          · obtain ⟨k, hk, hff⟩ := hhf_l hhf
            obtain ⟨x, hx_mem, hx_eqv⟩ := hrhs_of_raw k hk
            exact t0_andFold_has_false (hcv ▸ hvs0) hand0
              ⟨x, hx_mem, (rawS[k]?.getD 0#32).toNat, hrawS_lt k hk, hx_eqv, hff⟩
          · obtain ⟨k, hk, hxor⟩ := hcl_l hcl
            obtain ⟨x, hx_mem, hx_eqv⟩ := hrhs_of_raw k hk
            refine t0_andFold_clash_lhs hand0 ⟨x, hx_mem, ?_⟩
            rw [hxor, cg_bv32_xor1_eq_litNeg] at hx_eqv; exact hx_eqv
        rw [Blocks.get_here]
        exact head_wp_xor rfl rfl <|
          ev_unit_wp Γ hUnit hokl (ev_bv32_xor1_lt_cv hlhs_lt)
            (by change (cnfOfClauses F_cur).EntailsClause (cnfClause [(lhs ^^^ 1#32).toNat])
                rw [cg_bv32_xor1_eq_litNeg]; exact hun) hml hQ2
            fun ch' h' vs' m' _ _ hok' hm' =>
              head_wp_jump rfl rfl <| hJ643 (eff_a, false, ch', cl, ()) m'
                ⟨h', vs', hok', (fun h => Bool.noConfusion h), hm'⟩) ?_
    intro J644 hJ644
    refine head_wp_jnz rfl (fun hhf_t => head_wp_jump rfl rfl (hJ644 () ml ⟨rfl, Or.inl hhf_t⟩))
      fun hhf_f => head_wp_jnz rfl
        (fun hcl_t => head_wp_jump rfl rfl (hJ644 () ml ⟨rfl, Or.inr hcl_t⟩)) fun hcl_f => ?_
    obtain ⟨hsub_l, hnohf'⟩ := hnohf_l hhf_f hcl_f
    refine wp_join_group (ts := [i32, .bool, .bool, .bool])
      (fun p mj => P_t0 (p.1, p.2.1, p.2.2.1, ()) mj)
      (fun _ ⟨har', nh', ch', cl', ⟨⟩⟩ mj h => by
        rw [Blocks.get_here]
        exact head_wp_jump rfl rfl (hJ643 (har', nh', ch', cl', ()) mj h)) ?_
    intro J645 hJ645
    refine t0_jnz_eq (fun hna_eq0 => ?_) fun hna_ne0 => ?_
    · have hna0 : na.toNat = 0 := congrArg BitVec.toNat hna_eq0
      have hun := t0_andFold_all_true (hcv ▸ hvs0) hand0 fun x hx => by
        obtain ⟨k, hk, heqv⟩ := hraw_of_rhs x hx
        refine ⟨(rawS[k]?.getD 0#32).toNat, hrawS_lt k hk, heqv, ?_⟩
        rcases hnohf' k hk with h1 | ⟨j, hj, _⟩
        · exact h1
        · exact absurd (hna0 ▸ hj) (Nat.not_lt_zero _)
      exact ev_unit_wp Γ hUnit hokl hlhs_lt hun hml hQ2 fun ch' h' vs' m' _ _ hok' hm' =>
        head_wp_jump rfl rfl <| hJ645 (eff_a, false, ch', cl, ()) m'
          ⟨h', vs', hok', (fun h => Bool.noConfusion h), hm'⟩
    · have hna_pos : 0 < na.toNat :=
        Nat.pos_of_ne_zero fun hz => hna_ne0 (BitVec.eq_of_toNat_eq hz)
      have hfwd_l : ∀ x ∈ rhs, ∃ r < 2 * h0.cur_vars.toNat, LitEquiv (cnfOfClauses F_cur) x r ∧
          (vsi0.values[r]?.getD 0#8 = 1#8 ∨ ∃ j < na.toNat, (tmpl[j]?.getD 0#32).toNat = r) := by
        intro x hx; obtain ⟨k, hk, heqv⟩ := hraw_of_rhs x hx
        refine ⟨(rawS[k]?.getD 0#32).toNat, hrawS_lt k hk, heqv, ?_⟩
        rcases hnohf' k hk with h1 | ⟨j, hj, hget⟩
        · exact Or.inl h1
        · exact Or.inr ⟨j, hj, by rw [hget]⟩
      refine wp_join_group (ts := [])
        (fun () ms => ∃ tmps : List (BitVec 32), tmps.length = hi0.max_vars.toNat ∧
          (∀ j < na.toNat, ∃ k < eff_a.toNat, tmps[j]? = rawS[k]?) ∧
          (∀ x ∈ rhs, ∃ r < 2 * h0.cur_vars.toNat, LitEquiv (cnfOfClauses F_cur) x r ∧
            (vsi0.values[r]?.getD 0#8 = 1#8 ∨ ∃ j < na.toNat, (tmps[j]?.getD 0#32).toNat = r)) ∧
          EvHeap hi0 hp (vsi0.set .tmp_lits tmps) R ms) ?_ ?_
      · rintro _ ⟨⟩ ms ⟨tmps, htl_s, hsub_s, hfwd_s, hms⟩
        change cl = false at hcl_f
        rw [Blocks.get_here, hcl_f]
        change wp Γ Q X (evTag0DedupAst hp g ctrl64 hi0.scratch_buf hi0.tmp_lits
          next_ep p16_0 eff_a lhs na false J645) ms
        exact ev_tag0_dedup_wp Γ hUnit hEquiv rfl rfl hgtype hs0 hs1 hp16 hmw_tag
          heff_le heff_cv heff_max hlhs_lt hand0 hrhs_of_raw hrawS_lt hok0 hna_pos
          hna_le htl_s hsub_s hfwd_s hms hQ2 (fun har' nh' ch' cl' mj h =>
            hJ645 (har', nh', ch', cl', ()) mj h)
      · intro _ hJ647
        refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ647 () ml ⟨tmpl, htl_l, hsub_l,
            hfwd_l, hml⟩)) fun _ =>
          t0_jnz_ugt (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJ647 () ml ⟨tmpl, htl_l, hsub_l,
            hfwd_l, hml⟩))
        let R_sort := Eq (hi0.At hp) ⋆
          (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 ⋆ R)
        refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hSort
        refine ⟨tmpl, R_sort, htl_l.symm ▸ Nat.le_trans hna_le heff_vsi, t0_f2 (ev_carve_tmp hml),
          fun tmps ms htl_s hperm_s _ hms => ?_⟩
        obtain ⟨hsub_s, hfwd_s⟩ := t0_post_sort (htl_s.trans htl_l) htl_l
          hna_le heff_vsi hperm_s hsub_l hfwd_l
        exact head_wp_jump rfl rfl (hJ647 () ms
          ⟨tmps, htl_s.trans htl_l, hsub_s, hfwd_s, ev_pack_tmp (t0_u2 hms)⟩)
  · rintro Bl Ll rem ⟨na, il, ⟨⟩⟩ ml hBl hLl
      ⟨rfl, tmpl, htl_l, hna_le, hil_le, htail_l, hsub_l, hnohf_l, hml⟩
    dsimp only [Blocks.get, Prod.fst, Prod.snd] at hna_le hil_le htail_l hsub_l hnohf_l ⊢
    have hm_tv := ev_carve_tmp_vals hml
    refine t0_jnz_ult (fun hil_lt => ?_) fun hil_ge => ?_
    · have hil_tl : il.toNat < tmpl.length := htl_l.symm ▸ Nat.lt_of_lt_of_le hil_lt heff_vsi
      have hna_tl : na.toNat < tmpl.length := Nat.lt_of_le_of_lt hna_le hil_tl
      have hil_raw : il.toNat < raw.length := hraw_len.symm ▸ hil_lt
      have hil_rawS : il.toNat < rawS.length := hrawS_len.symm ▸ hil_lt
      have hr_tl : tmpl[il.toNat]'hil_tl = raw[il.toNat]'hil_raw := by
        have h1 := (htail_l il.toNat (Nat.le_refl _) hil_lt).trans
          (List.getElem?_eq_getElem hil_raw)
        rw [List.getElem?_eq_getElem hil_tl] at h1; exact Option.some.inj h1
      have hrS_eq : rawS[il.toNat]'hil_rawS = substLit (raw[il.toNat]'hil_raw) :=
        List.getElem_map ..
      have hr_lt : (rawS[il.toNat]'hil_rawS).toNat < 2 * h0.cur_vars.toNat := by
        have h := hrawS_lt il.toNat hil_lt
        rwa [List.getElem?_eq_getElem hil_rawS, Option.getD_some] at h
      have hr_vals' : (rawS[il.toNat]'hil_rawS).toNat < vsi0.values.length :=
        hvlen0.symm ▸ Nat.lt_of_lt_of_le (hcv_nat ▸ hr_lt) (Nat.mul_le_mul_left 2 hcv_le)
      have hrv_dom := (hcv ▸ hvs0).domain (rawS[il.toNat]'hil_rawS).toNat hr_lt
      have hil1 : (il + 1#32).toNat = il.toNat + 1 :=
        t0_add1_32 (Nat.lt_of_lt_of_le hil_lt heff_vsi) hmx
      have hna1 : (na + 1#32).toNat = na.toNat + 1 :=
        t0_add1_32 (Nat.lt_of_le_of_lt hna_le (Nat.lt_of_lt_of_le hil_lt heff_vsi)) hmx
      refine t0_ld32 hil_tl (t0_rot_ab hm_tv) ?_
      refine wp_join_group (ts := [i32]) (fun pr mr => mr = ml ∧ pr.1 = rawS[il.toNat]'hil_rawS)
        (fun _ ⟨r, ⟨⟩⟩ mr ⟨hmr, hr_eq⟩ => by
          dsimp only at hr_eq; subst mr; subst hr_eq; rw [Blocks.get_here]
          refine wp_join_group (ts := []) (fun () m749 => m749 = ml)
            (fun _ () m749 hm749 => by
              subst m749; rw [Blocks.get_here]
              refine t0_ld8 hr_vals' (t0_rot_c hm_tv) <|
                t0_sgn0_slt (fun hslt => ?_) fun hnslt => ?_
              · have hff := t0_vals_ff_of_slt0 hil_rawS hr_vals' hrv_dom hslt
                exact head_wp_jump rfl rfl <| hBl (true, false, na, il, ()) ml
                  ⟨tmpl, htl_l, Nat.le_trans hna_le hil_le, fun _ => ⟨il.toNat, hil_lt, hff⟩,
                   (fun h => Bool.noConfusion h), (fun h => Bool.noConfusion h), hml⟩
              · refine wp_join_group (ts := [i32])
                  (fun pna ml' => ∃ t' : List (BitVec 32), t'.length = hi0.max_vars.toNat ∧
                    pna.1.toNat ≤ (il + 1#32).toNat ∧ (il + 1#32).toNat ≤ eff_a.toNat ∧
                    (∀ j, (il + 1#32).toNat ≤ j → j < eff_a.toNat → t'[j]? = raw[j]?) ∧
                    (∀ j < pna.1.toNat, ∃ k < eff_a.toNat, t'[j]? = rawS[k]?) ∧
                    (∀ k < (il + 1#32).toNat,
                      vsi0.values[(rawS[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
                      ∃ j < pna.1.toNat, t'[j]? = rawS[k]?) ∧
                    EvHeap hi0 hp (vsi0.set .tmp_lits t') R ml')
                  (fun _ ⟨na', ⟨⟩⟩ ml' ⟨t', htl', hna', hil', hrest⟩ => by
                    rw [Blocks.get_here]
                    exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
                      hLl (eff_a.toNat - (il + 1#32).toNat) (na', il + 1#32, ()) ml'
                        (by rw [hil1]; exact t0_sub_step hil_lt)
                        ⟨rfl, t', htl', hna', hil', hrest⟩) ?_
                intro Jna hJna
                refine t0_sgn0_eq (fun _ => ?_) fun hne0 => ?_
                · refine t0_st32_zext hna_tl (t0_rot_ab hm_tv) fun m' hm' =>
                    head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
                  obtain ⟨ht', hs', hn'⟩ := t0_pass1_set_inv hna_le hil_lt hna_tl hil_rawS
                    htail_l hsub_l hnohf_l
                  exact hJna (na + 1#32, ()) m' ⟨tmpl.set na.toNat (rawS[il.toNat]'hil_rawS),
                    List.length_set.trans htl_l,
                    by dsimp only; rw [hil1, hna1]; exact Nat.succ_le_succ hna_le,
                    by rw [hil1]; exact Nat.succ_le_of_lt hil_lt,
                    fun j hj1 hj2 => ht' j (hil1 ▸ hj1) hj2,
                    fun j hj => hs' j (by dsimp only at hj; rwa [hna1] at hj),
                    fun k hk => by dsimp only; rw [hna1]; exact hn' k (hil1 ▸ hk),
                    ev_pack_tmp_vals (t0_unrot_ab hm')⟩
                · have h1_val := t0_vals_1_of_nslt0_ne0 hil_rawS hr_vals' hrv_dom hnslt hne0
                  exact head_wp_jump rfl rfl <| hJna (na, ()) ml ⟨tmpl, htl_l,
                    by dsimp only; rw [hil1]; exact Nat.le_succ_of_le hna_le,
                    by rw [hil1]; exact Nat.succ_le_of_lt hil_lt,
                    fun j hj1 hj2 => htail_l j (Nat.le_of_lt (by rw [hil1] at hj1; exact hj1)) hj2,
                    hsub_l, fun k hk => by
                      rw [hil1] at hk
                      by_cases hki : k = il.toNat
                      · subst hki; exact Or.inl h1_val
                      · exact hnohf_l k (t0_lt_of_lt_succ_ne hk hki), hml⟩) ?_
          intro J749 hJ749
          refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ749 () ml rfl)) fun _ =>
            head_wp_xor rfl rfl <| t0_jnz_eq (fun hcl_eq => ?_)
              (fun _ => head_wp_jump rfl rfl (hJ749 () ml rfl))
          have hcl_x : rawS[il.toNat]?.getD 0#32 = lhs ^^^ 1#32 := by
            rw [List.getElem?_eq_getElem hil_rawS, Option.getD_some]; exact hcl_eq
          exact head_wp_jump rfl rfl <| hBl (false, true, na, il, ()) ml
            ⟨tmpl, htl_l, Nat.le_trans hna_le hil_le, (fun h => Bool.noConfusion h),
             fun _ => ⟨il.toNat, hil_lt, hcl_x⟩, (fun _ h => Bool.noConfusion h), hml⟩) ?_
      intro J649 hJ649
      exact ev_subst_is_simp_wp Γ (hJ649 _ ml ⟨rfl, by rw [hrS_eq, hr_tl]⟩)
    · have hil_eq : il.toNat = eff_a.toNat := Nat.le_antisymm hil_le hil_ge
      exact head_wp_jump rfl rfl <| hBl (false, false, na, il, ()) ml
        ⟨tmpl, htl_l, hil_eq ▸ hna_le, (fun h => Bool.noConfusion h), (fun h => Bool.noConfusion h),
         fun _ _ => ⟨hsub_l, hil_eq ▸ hnohf_l⟩, hml⟩
  · intro _ _ _ hLp
    exact head_wp_jump rfl rfl <| hLp eff_a.toNat (0#32, 0#32, ()) m0
      ⟨rfl, vsi0.tmp_lits, htmpl0, Nat.zero_le _, Nat.zero_le _,
       fun j _ hj => by simp only [raw, List.getElem?_take_of_lt hj],
       fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
       (t0_set_self_arrVals vsi0).symm ▸ hm0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
