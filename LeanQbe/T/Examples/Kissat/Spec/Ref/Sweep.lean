/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base

/-!
# Soundness Proofs for `Sweep` (`Spec.Ref.Sweep`)

Extracted pure-Lean proofs for `Sweep` (zero `Src.*`, zero `Proof.*`, zero `Kraken.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Ref

open Std.Internal.Sat

/-! ## 1. Variable bounds and `ExtUnsatSound` -/

theorem varsBoundedBool_iff (mv : Nat) (F : List (List Nat)) :
    varsBoundedBool mv F = true ↔ VarsBounded mv F := by
  simp [varsBoundedBool, VarsBounded, List.all_eq_true]

theorem VarsBounded.mono {mv1 mv2 : Nat} {F : List (List Nat)} (hle : mv1 ≤ mv2)
    (hb : VarsBounded mv1 F) : VarsBounded mv2 F :=
  fun c hc l hl => Nat.lt_of_lt_of_le (hb c hc l hl) hle

theorem VarsBounded.to_varFreshIn {mv z : Nat} {F : List (List Nat)} (hle : mv ≤ z)
    (hb : VarsBounded mv F) : VarFreshIn F z := by
  intro c hc x hx hv
  have hlt := hb c hc x hx
  omega

theorem varsBounded_subset {mv : Nat} {F1 F2 : List (List Nat)}
    (hsub : ∀ c ∈ F1, c ∈ F2) (hb : VarsBounded mv F2) : VarsBounded mv F1 :=
  fun c hc l hl => hb c (hsub c hc) l hl

/-- **Arbitrary clause deletion soundness**: keeping any subset `F_next ⊆ F_cur` preserves
`ExtUnsatSound` with zero SAT model-reconstruction side conditions. -/
theorem extUnsatSound_of_subset {F0 : CNF Nat} {mv : Nat} {F_cur F_next : List (List Nat)}
    (hs : ExtUnsatSound F0 mv F_cur) (hsub : ∀ c ∈ F_next, c ∈ F_cur) :
    ExtUnsatSound F0 mv F_next := by
  refine ⟨varsBounded_subset hsub hs.1, fun hu => hs.2 ?_⟩
  rw [CNF.unsat_iff_not_sat] at hu ⊢
  intro α hα
  rw [cnf_sat_cnfOfClauses_iff] at hα
  exact hu α ((cnf_sat_cnfOfClauses_iff α F_next).mpr fun c hc => hα c (hsub c hc))

/-! ## 2. Gate Congruence Closure (`Equiv` / `AND` / `ITE` / `XOR`) -/

theorem LitEquiv.refl (f : CNF Nat) (a : Nat) : LitEquiv f a a := by
  refine ⟨CNF.entails_clause_def.mpr fun α _ => ?_, CNF.entails_clause_def.mpr fun α _ => ?_⟩
  · exact clauseIsTaut_sat (by simp [clauseIsTaut, litNeg_litNeg]) α
  · exact clauseIsTaut_sat (by simp [clauseIsTaut, litNeg_litNeg]) α

theorem LitEquiv.symm {f : CNF Nat} {a b : Nat} (h : LitEquiv f a b) : LitEquiv f b a :=
  ⟨entails_swap2 h.2, entails_swap2 h.1⟩

theorem litEquiv_eval {f : CNF Nat} {a b : Nat} {α : Nat → Bool}
    (hα : f.Sat α) (h : LitEquiv f a b) : evalLitVal α a = evalLitVal α b := by
  have h1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp h.1 α hα)
  have h2 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp h.2 α hα)
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false,
    evalLitVal_litNeg] at h1 h2
  cases ha : evalLitVal α a <;> cases hb : evalLitVal α b <;> simp [ha, hb] at h1 h2 ⊢

theorem litEquiv_of_eval_eq {f : CNF Nat} {a b : Nat}
    (h : ∀ α : Nat → Bool, f.Sat α → evalLitVal α a = evalLitVal α b) :
    LitEquiv f a b := by
  refine ⟨CNF.entails_clause_def.mpr fun α hα => ?_, CNF.entails_clause_def.mpr fun α hα => ?_⟩
  · rw [← clauseEvalVal_iff, clauseEvalVal, List.any_cons, List.any_cons, List.any_nil,
      Bool.or_false, evalLitVal_litNeg, h α hα]
    cases evalLitVal α b <;> decide
  · rw [← clauseEvalVal_iff, clauseEvalVal, List.any_cons, List.any_cons, List.any_nil,
      Bool.or_false, evalLitVal_litNeg, h α hα]
    cases evalLitVal α b <;> decide

theorem LitEquiv.trans {f : CNF Nat} {a b c : Nat}
    (h1 : LitEquiv f a b) (h2 : LitEquiv f b c) : LitEquiv f a c :=
  litEquiv_of_eval_eq fun _ hα => (litEquiv_eval hα h1).trans (litEquiv_eval hα h2)

theorem LitEquiv.neg {f : CNF Nat} {a b : Nat} (h : LitEquiv f a b) :
    LitEquiv f (litNeg a) (litNeg b) :=
  litEquiv_of_eval_eq fun α hα => by simp [litEquiv_eval hα h]

theorem equivGateDef_of_mem {cs : List (List Nat)} {g x : Nat}
    (h1 : [litNeg g, x] ∈ cs) (h2 : [g, litNeg x] ∈ cs) :
    EquivGateDef (cnfOfClauses cs) g x :=
  ⟨entails_mem_cnfOfClauses h1, entails_mem_cnfOfClauses h2⟩

theorem andGateDef_of_mem {cs : List (List Nat)} {g : Nat} {xs : List Nat}
    (h1 : (g :: xs.map litNeg) ∈ cs) (h2 : ∀ x ∈ xs, [litNeg g, x] ∈ cs) :
    AndGateDef (cnfOfClauses cs) g xs :=
  ⟨entails_mem_cnfOfClauses h1, fun x hx => entails_mem_cnfOfClauses (h2 x hx)⟩

theorem iteGateDef_of_mem {cs : List (List Nat)} {g c t e : Nat}
    (h1 : [g, litNeg c, litNeg t] ∈ cs) (h2 : [g, c, litNeg e] ∈ cs)
    (h3 : [litNeg g, litNeg c, t] ∈ cs) (h4 : [litNeg g, c, e] ∈ cs) :
    IteGateDef (cnfOfClauses cs) g c t e :=
  ⟨entails_mem_cnfOfClauses h1, entails_mem_cnfOfClauses h2,
   entails_mem_cnfOfClauses h3, entails_mem_cnfOfClauses h4⟩

theorem xorGateDef_of_mem {cs : List (List Nat)} {g a b : Nat}
    (h1 : [g, litNeg a, b] ∈ cs) (h2 : [g, a, litNeg b] ∈ cs)
    (h3 : [litNeg g, a, b] ∈ cs) (h4 : [litNeg g, litNeg a, litNeg b] ∈ cs) :
    XorGateDef (cnfOfClauses cs) g a b :=
  ⟨entails_mem_cnfOfClauses h1, entails_mem_cnfOfClauses h2,
   entails_mem_cnfOfClauses h3, entails_mem_cnfOfClauses h4⟩

theorem andGateDef_eval {f : CNF Nat} {g : Nat} {xs : List Nat} {α : Nat → Bool}
    (hα : f.Sat α) (hg : AndGateDef f g xs) :
    evalLitVal α g = xs.all (evalLitVal α) := by
  have h1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hg.1 α hα)
  simp only [clauseEvalVal, List.any_cons, List.any_map] at h1
  cases hgv : evalLitVal α g
  · simp only [hgv, Bool.false_or, List.any_eq_true, Function.comp_def, evalLitVal_litNeg,
      Bool.not_eq_true'] at h1
    obtain ⟨x, hx, hxf⟩ := h1
    exact (List.all_eq_false.mpr ⟨x, hx, by simp [hxf]⟩).symm
  · symm
    rw [List.all_eq_true]
    intro x hx
    have h2 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp (hg.2 x hx) α hα)
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false,
      evalLitVal_litNeg, hgv] at h2
    simpa using h2

theorem iteGateDef_eval {f : CNF Nat} {g c t e : Nat} {α : Nat → Bool}
    (hα : f.Sat α) (hg : IteGateDef f g c t e) :
    evalLitVal α g = if evalLitVal α c then evalLitVal α t else evalLitVal α e := by
  have h1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hg.1 α hα)
  have h2 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hg.2.1 α hα)
  have h3 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hg.2.2.1 α hα)
  have h4 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hg.2.2.2 α hα)
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false, evalLitVal_litNeg]
    at h1 h2 h3 h4
  cases hg' : evalLitVal α g <;> cases hc' : evalLitVal α c <;>
    cases ht' : evalLitVal α t <;> cases he' : evalLitVal α e <;>
    simp [hg', hc', ht', he'] at h1 h2 h3 h4 ⊢

theorem xorGateDef_eval {f : CNF Nat} {g a b : Nat} {α : Nat → Bool}
    (hα : f.Sat α) (hg : XorGateDef f g a b) :
    evalLitVal α g = (evalLitVal α a != evalLitVal α b) := by
  have h1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hg.1 α hα)
  have h2 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hg.2.1 α hα)
  have h3 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hg.2.2.1 α hα)
  have h4 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hg.2.2.2 α hα)
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false, evalLitVal_litNeg]
    at h1 h2 h3 h4
  cases hg' : evalLitVal α g <;> cases ha' : evalLitVal α a <;>
    cases hb' : evalLitVal α b <;> simp [hg', ha', hb'] at h1 h2 h3 h4 ⊢

/-! ## 3. Binary Implication Graph (`BinEdge` / `BinReach`) -/

theorem binEdge_of_bin {f : CNF Nat} {x y : Nat}
    (h : [x, y] ∈ clausesOfCnf f) : BinEdge f (litNeg x) y ∧ BinEdge f (litNeg y) x := by
  have hx := entails_mem_clausesOfCnf h
  refine ⟨?_, ?_⟩
  · simpa [BinEdge, litNeg_litNeg] using hx
  · simpa [BinEdge, litNeg_litNeg] using entails_swap2 hx

theorem binReach_trans {f : CNF Nat} {a b c : Nat}
    (h1 : BinReach f a b) (h2 : BinReach f b c) : BinReach f a c := by
  induction h1 with
  | refl _ => exact h2
  | step hab _ ih => exact .step hab (ih h2)

/-- Every binary implication path `a →* b` entails the binary clause `[¬a, b]`. -/
theorem binReach_sound {f : CNF Nat} {a b : Nat} (hr : BinReach f a b) :
    f.EntailsClause (cnfClause [litNeg a, b]) := by
  induction hr with
  | refl x =>
    rw [CNF.entails_clause_def]
    intro α _
    exact clauseIsTaut_sat (by simp [clauseIsTaut, litNeg_litNeg]) α
  | @step x y z hxy _ ih =>
    rw [CNF.entails_clause_def]
    intro α hα
    have h1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hxy α hα)
    have h2 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp ih α hα)
    rw [← clauseEvalVal_iff]
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false,
      evalLitVal_litNeg] at h1 h2 ⊢
    cases hx : evalLitVal α x <;> cases hy : evalLitVal α y <;>
      simp [hx, hy] at h1 h2 ⊢ <;> exact h2

end LeanQbe.T.Examples.Kissat.Ref
