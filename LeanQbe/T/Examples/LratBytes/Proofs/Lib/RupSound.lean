/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Internal.Sat.CNF.Entails
public import Std.Internal.Sat.CNF.Negation
public import LeanQbe.T.Examples.LratBytes.Spec.Prog
import Std.Internal.Sat.CNF.Redundancy
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import Std.Data.HashMap.Lemmas

/-!
# Pure RUP Soundness (`LratBytes.Proofs.Lib.RupSound`)

Proves literal/assignment bridge lemmas, `assignBytes_getD`, and `rupCheckPure_sound`
directly over `Std.Internal.Sat.CNF`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes

open Std Std.Internal.Sat
open LeanQbe.T
open scoped LeanQbe.T.FC.Wnf

local fc_simp_set! rupCond := [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]

/-! ## 0. Partial `Assignment`, signed literal & trail lemmas -/

namespace Assignment

@[simp] public theorem get?_empty {atom : Nat} : Assignment.empty.get? atom = none := by
  simp [get?, empty]

@[simp] public theorem get?_insert_of_eq {a : Assignment} {atom atom' : Nat} {b : Bool}
    (h : atom = atom') : (a.insert atom b).get? atom' = some b := by
  simp [insert, get?, h]

@[simp] public theorem get?_insert_of_ne {a : Assignment} {atom atom' : Nat} {b : Bool}
    (h : atom ≠ atom') : (a.insert atom b).get? atom' = a.get? atom' := by
  simp [insert, get?, Std.HashMap.getElem?_insert, h]

private theorem sat_foldl_add_unit_iff {a : Nat → Bool} {l : List (Nat × Bool)}
    {init : CNF Nat} :
    (l.foldl (fun acc p => acc.add (.unit p.1 p.2)) init).Sat a ↔
      (init.Sat a ∧ ∀ p ∈ l, a p.1 = p.2) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨atom, pol⟩
    rw [List.foldl_cons, ih]
    simp [and_assoc, and_left_comm]

public theorem sat_toCNF_iff {assign : Assignment} (a : Nat → Bool) :
    assign.toCNF.Sat a ↔ (∀ atom pol, assign.get? atom = some pol → a atom = pol) := by
  rw [toCNF, sat_foldl_add_unit_iff]
  simp only [CNF.sat_empty, true_and, Prod.forall]
  constructor
  · intro h atom pol hget
    exact h atom pol (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget)
  · intro h atom pol hmem
    exact h atom pol (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem)

public theorem not_sat_of_forall_falsified {assign : Assignment} {c : CNF.Clause Nat}
    {a : Nat → Bool} (h1 : assign.toCNF.Sat a)
    (h2 : ∀ lit ∈ c, assign.get? lit.1 = some !lit.2) : ¬c.Sat a := by
  rw [CNF.Clause.not_sat_iff_forall_mem_ne]
  intro lit hlit
  have := (sat_toCNF_iff a).mp h1 lit.1 (!lit.2) (h2 lit hlit)
  simp [this]

public theorem unit_propagation {assign : Assignment} {c : CNF.Clause Nat}
    {unit : Literal Nat} {a : Nat → Bool} (h1 : assign.toCNF.Sat a) (h2 : c.Sat a)
    (h3 : ∀ lit ∈ c, lit = unit ∨ assign.get? lit.1 = some !lit.2) :
    a unit.1 = unit.2 := by
  obtain ⟨lit, hmem, heval⟩ := CNF.Clause.sat_iff_exists_mem_eq.mp h2
  rcases h3 lit hmem with rfl | hfals
  · exact heval
  · have := (sat_toCNF_iff a).mp h1 lit.1 (!lit.2) hfals
    rw [heval] at this; simp at this

public theorem toCNF_add_entails_toCNF_insert {assign : Assignment} {atom : Nat} {pol : Bool} :
    CNF.Entails (assign.toCNF.add (.unit atom pol)) (assign.insert atom pol).toCNF := by
  rw [CNF.entails_def]
  intro a ha
  rw [CNF.sat_add, CNF.Clause.sat_unit_iff, sat_toCNF_iff] at ha
  rw [sat_toCNF_iff]
  intro k v hget
  by_cases hk : atom = k
  · rw [get?_insert_of_eq hk] at hget
    obtain rfl := Option.some.inj hget
    exact hk ▸ ha.1
  · rw [get?_insert_of_ne hk] at hget
    exact ha.2 k v hget

end Assignment

@[simp] public theorem literals_toClause (lits : List (BitVec 64)) :
    (toClause lits).literals = lits.map toLiteral :=
  CNF.Clause.literals_ofLiterals

public theorem bvAbs_pos {max_var : Nat} {lit : BitVec 64} (h : IsValidLit max_var lit) :
    0 < (bvAbs lit).toNat := by
  unfold IsValidLit bvAbs IsInt32 at *; grind

public theorem bvAbs_neg {max_var : Nat} {lit : BitVec 64} (h : IsValidLit max_var lit) :
    bvAbs (-lit) = bvAbs lit := by
  unfold IsValidLit bvAbs IsInt32 at *; grind

public theorem neg_slt_zero {max_var : Nat} {lit : BitVec 64} (h : IsValidLit max_var lit) :
    (-lit).slt 0 = !lit.slt 0 := by
  unfold IsValidLit bvAbs IsInt32 at *; grind

@[simp] public theorem toLiteral_neg {max_var : Nat} {lit : BitVec 64}
    (h : IsValidLit max_var lit) :
    toLiteral (-lit) = ((toLiteral lit).1, !(toLiteral lit).2) := by
  simp only [toLiteral, bvAbs_neg h, neg_slt_zero h]

public theorem toLiteral_inj {l1 l2 : BitVec 64} :
    toLiteral l1 = toLiteral l2 ↔ l1 = l2 := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  unfold toLiteral bvAbs at h; grind

public theorem isValidLit_neg {max_var : Nat} {lit : BitVec 64} (h : IsValidLit max_var lit) :
    IsValidLit max_var (-lit) := by
  obtain ⟨h32, hne, hle, hmax⟩ := h
  have hnotmin : lit ≠ 0xffffffff80000000#64 := by
    rintro rfl; simp [bvAbs] at hle; omega
  refine ⟨?_, ?_, (bvAbs_neg ⟨h32, hne, hle, hmax⟩) ▸ hle, hmax⟩ <;>
    · unfold IsInt32 at *; grind

public theorem ofNat_bvAbs_toNat (lit : BitVec 64) :
    BitVec.ofNat 64 (bvAbs lit).toNat = bvAbs lit :=
  BitVec.eq_of_toNat_eq (by simp)

public theorem bvSignByte_eq {lit : BitVec 64} :
    bvSignByte lit = if lit.slt 0 then -1 else 1 := by
  have h : lit.sshiftRight 63 = if lit.slt 0 then -1 else 0 := by
    apply BitVec.eq_of_toInt_eq
    simp only [BitVec.toInt_sshiftRight, BitVec.slt]
    split <;> simp <;> grind
  unfold bvSignByte
  rw [h]; split <;> decide

public theorem isInt8_assignByte (assign : Assignment) (i : Nat) :
    IsInt8 (assignByte assign i) := by
  simp only [assignByte]
  split
  · decide
  · rcases assign.get? i with _ | ⟨_ | _⟩ <;> decide

@[simp] public theorem length_assignBytes (max_var : Nat) (assign : Assignment) :
    (assignBytes max_var assign).length = max_var + 1 := by
  simp [assignBytes]

@[simp] public theorem getElem_assignBytes (max_var : Nat) (assign : Assignment) {i : Nat}
    (hi : i < max_var + 1) :
    (assignBytes max_var assign)[i]'(by simp [hi]) = assignByte assign i := by
  simp [assignBytes]

@[simp] public theorem assignBytes_empty (max_var : Nat) :
    assignBytes max_var Assignment.empty = List.replicate (max_var + 1) 0 := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [assignBytes, assignByte]

public theorem assignBytes_set_insert (max_var : Nat) (assign : Assignment) {lit : BitVec 64}
    (hlit : IsValidLit max_var lit) :
    (assignBytes max_var assign).set (toLiteral lit).1 (bvSignByte lit) =
      assignBytes max_var (assign.insert (toLiteral lit).1 (toLiteral lit).2) := by
  have hpos := bvAbs_pos hlit
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [getElem_assignBytes _ _ (by simpa using hi)]
  by_cases heq : i = (toLiteral lit).1
  · subst heq
    simp [toLiteral, assignByte, Nat.ne_of_gt hpos, Assignment.get?_insert_of_eq rfl,
      bvSignByte_eq]
    cases lit.slt 0 <;> rfl
  · rw [List.getElem_set_ne (Ne.symm heq), getElem_assignBytes _ _ (by simpa using hi)]
    by_cases h0 : i = 0 <;> simp [assignByte, h0, Assignment.get?_insert_of_ne (Ne.symm heq)]

@[simp] public theorem clearTrailBytes_nil (bs : List (BitVec 64)) :
    clearTrailBytes bs [] = bs := rfl

@[simp] public theorem clearTrailBytes_cons (bs : List (BitVec 64)) (t : BitVec 64)
    (ts : List (BitVec 64)) :
    clearTrailBytes bs (t :: ts) = clearTrailBytes (bs.set (bvAbs t).toNat 0) ts := rfl

@[simp] public theorem length_clearTrailBytes (bs : List (BitVec 64))
    (trail : List (BitVec 64)) :
    (clearTrailBytes bs trail).length = bs.length := by
  induction trail generalizing bs with
  | nil => rfl
  | cons t ts ih => rw [clearTrailBytes_cons, ih, List.length_set]

private theorem getElem?_clearTrailBytes (bs : List (BitVec 64)) (trail : List (BitVec 64))
    {i : Nat} (hi : i < bs.length) :
    (clearTrailBytes bs trail)[i]? =
      some (if ∃ tlit ∈ trail, (bvAbs tlit).toNat = i then 0 else bs[i]) := by
  induction trail generalizing bs with
  | nil => simp [List.getElem?_eq_getElem hi]
  | cons t ts ih =>
    rw [clearTrailBytes_cons, ih _ (by simp [hi])]
    apply congrArg some
    by_cases hex : ∃ tlit ∈ ts, (bvAbs tlit).toNat = i
    · simp [hex]
    · by_cases ht : (bvAbs t).toNat = i
      · subst ht; simp [hex, List.getElem_set_self]
      · simp [hex, ht, List.getElem_set_ne ht]

public theorem getElem_clearTrailBytes (bs : List (BitVec 64)) (trail : List (BitVec 64))
    {i : Nat} (hi : i < bs.length) :
    (clearTrailBytes bs trail)[i]'(by simpa using hi) =
      if ∃ tlit ∈ trail, (bvAbs tlit).toNat = i then 0 else bs[i] := by
  have h := getElem?_clearTrailBytes bs trail hi
  rw [List.getElem?_eq_getElem (by simpa using hi)] at h
  exact Option.some.inj h

private theorem clearTrailBytes_append (bs t1 t2 : List (BitVec 64)) :
    clearTrailBytes bs (t1 ++ t2) = clearTrailBytes (clearTrailBytes bs t1) t2 :=
  List.foldl_append

public theorem clearTrailBytes_take_succ (bs trail : List (BitVec 64))
    {i : Nat} (hi : i < trail.length) :
    (clearTrailBytes bs (trail.take i)).set (bvAbs trail[i]).toNat 0 =
      clearTrailBytes bs (trail.take (i + 1)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    clearTrailBytes_append, clearTrailBytes_cons, clearTrailBytes_nil]

private theorem clearTrailBytes_eq_replicate_zero {bs trail : List (BitVec 64)}
    (hcov : ∀ (i : Nat) (hi : i < bs.length),
      bs[i] ≠ 0 → ∃ tlit ∈ trail, (bvAbs tlit).toNat = i) :
    clearTrailBytes bs trail = List.replicate bs.length 0 := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [getElem_clearTrailBytes bs trail (by simpa using hi), List.getElem_replicate]
  split <;> grind

@[simp] public theorem assignByte_empty (i : Nat) : assignByte Assignment.empty i = 0 := by
  unfold assignByte; split <;> simp

public theorem trailCoversAssign_empty (max_var : Nat) :
    TrailCoversAssign max_var Assignment.empty [] := by
  grind [TrailCoversAssign, assignByte_empty]

public theorem trailCoversAssign_insert {max_var : Nat} {assign : Assignment}
    {trail : List (BitVec 64)} (lit : BitVec 64)
    (hcov : TrailCoversAssign max_var assign trail) :
    TrailCoversAssign max_var (assign.insert (toLiteral lit).1 (toLiteral lit).2)
      (trail ++ [lit]) := by
  intro i hi hne
  by_cases heq : i = (toLiteral lit).1
  · exact ⟨lit, by simp, heq.symm⟩
  · obtain ⟨tlit, hmem, habs⟩ := hcov i hi (by
      by_cases hi0 : i = 0 <;>
        simp_all [assignByte, Assignment.get?_insert_of_ne (Ne.symm heq)])
    exact ⟨tlit, by simp [hmem], habs⟩

public theorem clearTrailBytes_assignBytes {max_var : Nat} {assign : Assignment}
    {trail : List (BitVec 64)} (hcov : TrailCoversAssign max_var assign trail) :
    clearTrailBytes (assignBytes max_var assign) trail =
      assignBytes max_var Assignment.empty := by
  rw [assignBytes_empty, clearTrailBytes_eq_replicate_zero]
  · simp
  · grind [length_assignBytes, getElem_assignBytes, TrailCoversAssign]

public theorem entailsClause_of_tautology {f : CNF Nat} {clause : CNF.Clause Nat}
    (h : ∃ atom pol, (atom, pol) ∈ clause ∧ (atom, !pol) ∈ clause) :
    CNF.EntailsClause f clause :=
  let ⟨_, _, h1, h2⟩ := h
  CNF.entails_clause_of_forall_sat (CNF.Clause.sat_of_mem_of_mem_neg h1 h2)

public theorem isNegationOf_of_iff_falsified {clause : CNF.Clause Nat} {assign : Assignment}
    (h : ∀ lit : Literal Nat, lit ∈ clause ↔ assign.get? lit.1 = some !lit.2) :
    CNF.IsNegationOf assign.toCNF clause := by
  rw [CNF.isNegationOf_def]
  intro a
  simp only [Assignment.sat_toCNF_iff, CNF.Clause.not_sat_iff_forall_mem_ne]
  constructor
  · intro ha lit hmem
    have := ha lit.1 (!lit.2) ((h lit).mp hmem)
    grind
  · intro hne atom pol hget
    simpa using hne (atom, !pol) ((h (atom, !pol)).mpr (by simpa using hget))

public theorem entailsClause_of_unsat_of_iff_falsified {f : CNF Nat} {clause : CNF.Clause Nat}
    {assign : Assignment}
    (h1 : ∀ lit : Literal Nat, lit ∈ clause ↔ assign.get? lit.1 = some !lit.2)
    (h2 : CNF.Unsat (f ++ assign.toCNF)) :
    CNF.EntailsClause f clause :=
  CNF.entails_clause_of_unsat_of_isNegationOf (isNegationOf_of_iff_falsified h1) h2

private theorem unsat_of_all_falsified {f : CNF Nat} {initAssign curAssign : Assignment}
    {c : CNF.Clause Nat} (hc : c ∈ f)
    (hent : CNF.Entails (f ++ initAssign.toCNF) (f ++ curAssign.toCNF))
    (hall : ∀ lit ∈ c, curAssign.get? lit.1 = some !lit.2) :
    CNF.Unsat (f ++ initAssign.toCNF) :=
  CNF.unsat_of_entails_unsat
    (CNF.unsat_iff_not_sat.mpr fun _ hsat => by
      rw [CNF.sat_append] at hsat
      exact Assignment.not_sat_of_forall_falsified hsat.2 hall (CNF.sat_of_mem hsat.1 hc))
    hent

private theorem entails_insert_of_unit_prop {f : CNF Nat} {initAssign curAssign : Assignment}
    {c : CNF.Clause Nat} {unit : Literal Nat} (hc : c ∈ f)
    (hent : CNF.Entails (f ++ initAssign.toCNF) (f ++ curAssign.toCNF))
    (hall : ∀ lit ∈ c, lit = unit ∨ curAssign.get? lit.1 = some !lit.2) :
    CNF.Entails (f ++ initAssign.toCNF) (f ++ (curAssign.insert unit.1 unit.2).toCNF) := by
  refine CNF.entails_trans hent (CNF.entails_append_of_entails CNF.append_entails_left ?_)
  refine CNF.entails_trans (h2 := Assignment.toCNF_add_entails_toCNF_insert) ?_
  rw [CNF.entails_add_iff]
  refine ⟨CNF.append_entails_right, CNF.entails_clause_def.mpr fun _ ha => ?_⟩
  rw [CNF.sat_append] at ha
  rw [CNF.Clause.sat_unit_iff]
  exact Assignment.unit_propagation ha.2 (CNF.sat_of_mem ha.1 hc) hall

public theorem evalAssignedLit_cases {max_var : Nat} (assign : Assignment) {lit : BitVec 64}
    (hlit : IsValidLit max_var lit) :
    let v := evalAssignedLit (assignByte assign (toLiteral lit).1) lit
    (v.slt 0 = true → assign.get? (toLiteral lit).1 = some !(toLiteral lit).2) ∧
    (v.slt 0 = false ∧ (0#64).slt v = true →
      assign.get? (toLiteral lit).1 = some (toLiteral lit).2) ∧
    (v.slt 0 = false ∧ (0#64).slt v = false →
      assign.get? (toLiteral lit).1 = none ∧ v = 0) := by
  have hpos := bvAbs_pos hlit
  dsimp only
  simp only [assignByte, toLiteral, Nat.ne_of_gt hpos, ↓reduceIte, evalAssignedLit]
  rcases assign.get? (bvAbs lit).toNat with _ | (_ | _) <;>
    cases lit.slt 0 <;> simp <;> decide

private theorem phase1_step_already_falsified {lits : List (BitVec 64)} {i : Nat}
    {assign : Assignment} (hlt : i < lits.length)
    (hinv : ∀ x : Literal Nat, x ∈ (lits.take i).map toLiteral ↔ assign.get? x.1 = some !x.2)
    (hfals : assign.get? (toLiteral lits[i]).1 = some !(toLiteral lits[i]).2) :
    ∀ x : Literal Nat, x ∈ (lits.take (i + 1)).map toLiteral ↔ assign.get? x.1 = some !x.2 := by
  intro x
  simp only [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
    List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, hinv x]
  grind

private theorem phase1_step_tautology {lits : List (BitVec 64)} {i : Nat} {assign : Assignment}
    (hlt : i < lits.length)
    (hinv : ∀ x : Literal Nat, x ∈ (lits.take i).map toLiteral ↔ assign.get? x.1 = some !x.2)
    (hsat : assign.get? (toLiteral lits[i]).1 = some (toLiteral lits[i]).2) :
    ∃ atom pol, (atom, pol) ∈ toClause lits ∧ (atom, !pol) ∈ toClause lits := by
  have h1 : toLiteral lits[i] ∈ toClause lits := by
    rw [← CNF.Clause.mem_literals_iff, literals_toClause]
    exact List.mem_map_of_mem (List.getElem_mem hlt)
  have h2_pre :
      ((toLiteral lits[i]).1, !(toLiteral lits[i]).2) ∈ (lits.take i).map toLiteral := by
    rw [hinv]; simpa using hsat
  rcases List.mem_map.mp h2_pre with ⟨y, hy_take, hy_eq⟩
  refine ⟨_, _, h1, ?_⟩
  rw [← CNF.Clause.mem_literals_iff, literals_toClause]
  exact List.mem_map.mpr ⟨y, List.mem_of_mem_take hy_take, by rw [hy_eq]; simp [toLiteral]⟩

private theorem phase1_step_insert {max_var : Nat} {lits : List (BitVec 64)} {i : Nat}
    {assign : Assignment} (hlt : i < lits.length) (hlit : IsValidLit max_var lits[i])
    (hinv : ∀ x : Literal Nat, x ∈ (lits.take i).map toLiteral ↔ assign.get? x.1 = some !x.2)
    (hun : assign.get? (toLiteral lits[i]).1 = none) :
    ∀ x : Literal Nat,
      x ∈ (lits.take (i + 1)).map toLiteral ↔
        (assign.insert (toLiteral (-lits[i])).1 (toLiteral (-lits[i])).2).get? x.1 =
          some !x.2 := by
  intro x
  rw [toLiteral_neg hlit, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
    List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
  by_cases h_atom : (toLiteral lits[i]).1 = x.1
  · rw [Assignment.get?_insert_of_eq h_atom]
    have hnot_in : x ∉ (lits.take i).map toLiteral := by
      intro hmem; have := (hinv x).mp hmem; rw [← h_atom, hun] at this; contradiction
    rcases x with ⟨xa, xp⟩
    simp only [hnot_in, false_or, Option.some.injEq]
    constructor <;> grind
  · rw [Assignment.get?_insert_of_ne h_atom, ← hinv x]
    have : x ≠ toLiteral lits[i] := fun heq => h_atom (congrArg Prod.fst heq).symm
    simp [this]

private theorem phase2_inner_falsified_unit0 {clits : List (BitVec 64)}
    {curAssign : Assignment} {i : Nat} (hlt : i < clits.length)
    (hinv : ∀ x : Literal Nat, x ∈ (clits.take i).map toLiteral →
      curAssign.get? x.1 = some !x.2)
    (hfals : curAssign.get? (toLiteral clits[i]).1 = some !(toLiteral clits[i]).2) :
    ∀ x : Literal Nat, x ∈ (clits.take (i + 1)).map toLiteral →
      curAssign.get? x.1 = some !x.2 := by
  simp only [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
    List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
  grind

private theorem phase2_inner_falsified_unit_ne0 {max_var : Nat} {clits : List (BitVec 64)}
    {curAssign assign : Assignment} {unit : BitVec 64} {i : Nat}
    (hlt : i < clits.length) (hlit : IsValidLit max_var clits[i])
    (hunit_sat : assign.get? (toLiteral unit).1 = some (toLiteral unit).2)
    (hrel : (curAssign.get? (toLiteral unit).1 = none ∧
              assign = curAssign.insert (toLiteral unit).1 (toLiteral unit).2) ∨
            assign = curAssign)
    (hinv : ∀ x : Literal Nat, x ∈ (clits.take i).map toLiteral →
      x = toLiteral unit ∨ curAssign.get? x.1 = some !x.2)
    (hfals : assign.get? (toLiteral clits[i]).1 = some !(toLiteral clits[i]).2)
    (hne_neg : unit ≠ -clits[i]) :
    ∀ x : Literal Nat, x ∈ (clits.take (i + 1)).map toLiteral →
      x = toLiteral unit ∨ curAssign.get? x.1 = some !x.2 := by
  have hatom_ne : (toLiteral clits[i]).1 ≠ (toLiteral unit).1 := by
    intro heq
    rw [heq, hunit_sat] at hfals
    exact hne_neg (toLiteral_inj.mp (by
      rw [toLiteral_neg hlit]; exact Prod.ext heq.symm (Option.some.inj hfals)))
  have hfals_cur : curAssign.get? (toLiteral clits[i]).1 = some !(toLiteral clits[i]).2 := by
    rcases hrel with ⟨_, rfl⟩ | rfl
    · rwa [Assignment.get?_insert_of_ne (Ne.symm hatom_ne)] at hfals
    · exact hfals
  simp only [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
    List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
  grind

private theorem phase2_inner_new_unit {clits : List (BitVec 64)} {curAssign : Assignment}
    {i : Nat} (hlt : i < clits.length)
    (hinv : ∀ x : Literal Nat, x ∈ (clits.take i).map toLiteral →
      curAssign.get? x.1 = some !x.2) :
    ∀ x : Literal Nat, x ∈ (clits.take (i + 1)).map toLiteral →
      x = toLiteral clits[i] ∨ curAssign.get? x.1 = some !x.2 := by
  simp only [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
    List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
  grind

private theorem phase2_inner_dup_unit {clits : List (BitVec 64)} {curAssign : Assignment}
    {unit : BitVec 64} {i : Nat} (hlt : i < clits.length) (heq : unit = clits[i])
    (hinv : ∀ x : Literal Nat, x ∈ (clits.take i).map toLiteral →
      x = toLiteral unit ∨ curAssign.get? x.1 = some !x.2) :
    ∀ x : Literal Nat, x ∈ (clits.take (i + 1)).map toLiteral →
      x = toLiteral unit ∨ curAssign.get? x.1 = some !x.2 := by
  simp only [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
    List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
  grind

public theorem assignBytes_getD {mv : Nat} (assign : Assignment) {lit : BitVec 64}
    (hlit : IsValidLit mv lit) :
    (assignBytes mv assign).getD (bvAbs lit).toNat 0 = assignByte assign (toLiteral lit).1 := by
  have hi : (bvAbs lit).toNat < mv + 1 := by have := hlit.2.2.1; wnf_omega
  have hi' : (bvAbs lit).toNat < (assignBytes mv assign).length := by simpa using hi
  simp [List.getD, List.getElem?_eq_getElem hi', getElem_assignBytes mv assign hi, toLiteral]

public noncomputable def InnerSt (mv : Nat) (clits : List (BitVec 64)) (curAssign : Assignment)
    (i : Nat) (unit : BitVec 64) (assign : Assignment) : Prop :=
  (unit = 0 ∧ assign = curAssign ∧
      ∀ x : Literal Nat, x ∈ (clits.take i).map toLiteral → curAssign.get? x.1 = some !x.2) ∨
  (unit ≠ 0 ∧ IsValidLit mv unit ∧ assign.get? (toLiteral unit).1 = some (toLiteral unit).2 ∧
      ((curAssign.get? (toLiteral unit).1 = none ∧
        assign = curAssign.insert (toLiteral unit).1 (toLiteral unit).2) ∨ assign = curAssign) ∧
      ∀ x : Literal Nat, x ∈ (clits.take i).map toLiteral →
        x = toLiteral unit ∨ curAssign.get? x.1 = some !x.2)

public theorem innerSt_init (mv : Nat) (clits : List (BitVec 64)) (curAssign : Assignment) :
    InnerSt mv clits curAssign 0 0 curAssign :=
  Or.inl ⟨rfl, rfl, by simp⟩

private theorem innerSt_step_falsified {mv : Nat} {clits : List (BitVec 64)}
    {curAssign : Assignment} {i : Nat} {unit : BitVec 64} {assign : Assignment}
    (hlt : i < clits.length) (hlit : IsValidLit mv clits[i])
    (hst : InnerSt mv clits curAssign i unit assign)
    (hfals : assign.get? (toLiteral clits[i]).1 = some !(toLiteral clits[i]).2)
    (hne : unit ≠ -clits[i]) : InnerSt mv clits curAssign (i + 1) unit assign := by
  rcases hst with ⟨rfl, rfl, hinv⟩ | ⟨hu, huv, hus, hrel, hinv⟩
  · exact Or.inl ⟨rfl, rfl, phase2_inner_falsified_unit0 hlt hinv hfals⟩
  · exact Or.inr ⟨hu, huv, hus, hrel,
      phase2_inner_falsified_unit_ne0 hlt hlit hus hrel hinv hfals hne⟩

private theorem innerSt_step_unassigned {mv : Nat} {clits : List (BitVec 64)}
    {curAssign : Assignment} {i : Nat} {unit : BitVec 64} {assign : Assignment}
    (hlt : i < clits.length) (hlit : IsValidLit mv clits[i])
    (hst : InnerSt mv clits curAssign i unit assign)
    (hu : unit = 0 ∨ unit = clits[i]) (hun : assign.get? (toLiteral clits[i]).1 = none) :
    unit = 0 ∧ assign = curAssign ∧
      InnerSt mv clits curAssign (i + 1) clits[i]
        (curAssign.insert (toLiteral clits[i]).1 (toLiteral clits[i]).2) := by
  rcases hst with ⟨rfl, rfl, hinv⟩ | ⟨hu', _, hus, _, _⟩
  · exact ⟨rfl, rfl, Or.inr ⟨hlit.2.1, hlit, Assignment.get?_insert_of_eq rfl,
      Or.inl ⟨hun, rfl⟩, phase2_inner_new_unit hlt hinv⟩⟩
  · rcases hu with rfl | rfl
    · exact absurd rfl hu'
    · rw [hun] at hus; nomatch hus

private theorem innerSt_step_satisfied {mv : Nat} {clits : List (BitVec 64)}
    {curAssign : Assignment} {i : Nat} {unit : BitVec 64} {assign : Assignment}
    (hlt : i < clits.length) (hlit : IsValidLit mv clits[i])
    (hst : InnerSt mv clits curAssign i unit assign) (hu : unit = 0 ∨ unit = clits[i])
    (hsat : assign.get? (toLiteral clits[i]).1 = some (toLiteral clits[i]).2) :
    InnerSt mv clits curAssign (i + 1) clits[i] assign := by
  rcases hst with ⟨rfl, rfl, hinv⟩ | ⟨hu', huv, hus, hrel, hinv⟩
  · exact Or.inr ⟨hlit.2.1, hlit, hsat, Or.inr rfl, phase2_inner_new_unit hlt hinv⟩
  · rcases hu with rfl | rfl
    · exact absurd rfl hu'
    · exact Or.inr ⟨hu', huv, hus, hrel, phase2_inner_dup_unit hlt rfl hinv⟩

private theorem cnf_append_left {f1 f2 g : CNF Nat} (h : CNF.Entails f1 f2) :
    CNF.Entails (f1 ++ g) (f2 ++ g) :=
  CNF.entails_append_of_entails (CNF.entails_trans CNF.append_entails_left h)
    CNF.append_entails_right

private theorem entails_add_of_entailsClause {F : CNF Nat} {initAssign curAssign : Assignment}
    {c : CNF.Clause Nat} (hc : CNF.EntailsClause F c)
    (hent : CNF.Entails (F ++ initAssign.toCNF) (F ++ curAssign.toCNF)) :
    CNF.Entails F (F.add c) ∧ CNF.Entails (F.add c) F ∧
      CNF.Entails (F.add c ++ initAssign.toCNF) (F.add c ++ curAssign.toCNF) := by
  have hF_add := CNF.entails_add_iff.mpr ⟨CNF.entails_refl F, hc⟩
  have hadd_F := (CNF.entails_add_iff.mp (CNF.entails_refl (F.add c))).1
  exact ⟨hF_add, hadd_F,
    CNF.entails_trans (cnf_append_left hadd_F) (CNF.entails_trans hent (cnf_append_left hF_add))⟩

private theorem unsat_of_entailsClause_all_falsified {F : CNF Nat}
    {initAssign curAssign : Assignment} {c : CNF.Clause Nat} (hc : CNF.EntailsClause F c)
    (hent : CNF.Entails (F ++ initAssign.toCNF) (F ++ curAssign.toCNF))
    (hall : ∀ lit ∈ c, curAssign.get? lit.1 = some !lit.2) :
    CNF.Unsat (F ++ initAssign.toCNF) := by
  obtain ⟨hF_add, _, hent'⟩ := entails_add_of_entailsClause hc hent
  exact CNF.unsat_of_entails_unsat
    (unsat_of_all_falsified (CNF.mem_add.mpr (Or.inl rfl)) hent' hall) (cnf_append_left hF_add)

private theorem entails_insert_of_entailsClause_unit_prop {F : CNF Nat}
    {initAssign curAssign : Assignment} {c : CNF.Clause Nat} {unit : Literal Nat}
    (hc : CNF.EntailsClause F c) (hent : CNF.Entails (F ++ initAssign.toCNF) (F ++ curAssign.toCNF))
    (hall : ∀ lit ∈ c, lit = unit ∨ curAssign.get? lit.1 = some !lit.2) :
    CNF.Entails (F ++ initAssign.toCNF) (F ++ (curAssign.insert unit.1 unit.2).toCNF) := by
  obtain ⟨hF_add, hadd_F, hent'⟩ := entails_add_of_entailsClause hc hent
  exact CNF.entails_trans (cnf_append_left hF_add)
    (CNF.entails_trans (entails_insert_of_unit_prop (CNF.mem_add.mpr (Or.inl rfl)) hent' hall)
      (cnf_append_left hadd_F))

public theorem rupPhase1Pure_loop_sound {mv : Nat} {clits : List (BitVec 64)}
    (hvalid : ∀ x ∈ clits, IsValidLit mv x) :
    ∀ (rem i : Nat) (assign : Assignment) (trailLen : Nat),
      i ≤ clits.length → rem = clits.length - i →
      (∀ x : Literal Nat, x ∈ (clits.take i).map toLiteral ↔ assign.get? x.1 = some !x.2) →
      (rupPhase1Pure mv (clits.drop i) (assignBytes mv assign) trailLen = .taut →
        ∃ atom pol, (atom, pol) ∈ toClause clits ∧ (atom, !pol) ∈ toClause clits) ∧
      (∀ vals' trailLen',
        rupPhase1Pure mv (clits.drop i) (assignBytes mv assign) trailLen = .ok vals' trailLen' →
        ∃ assign', vals' = assignBytes mv assign' ∧
          ∀ x : Literal Nat, x ∈ toClause clits ↔ assign'.get? x.1 = some !x.2)
  | 0, i, assign, trailLen, hi, hrem, hinv => by
    obtain rfl : i = clits.length := by wnf_omega
    rw [List.drop_length, rupPhase1Pure.eq_1]
    refine ⟨fun h => (nomatch h), fun vals' trailLen' h => ?_⟩
    injection h with hvals _; subst hvals; rw [List.take_length] at hinv
    exact ⟨assign, rfl, fun x => by rw [← CNF.Clause.mem_literals_iff, literals_toClause, hinv x]⟩
  | rem + 1, i, assign, trailLen, _, hrem, hinv => by
    have hlt : i < clits.length := by wnf_omega
    have hlit : IsValidLit mv clits[i] := hvalid clits[i] (List.getElem_mem hlt)
    have hcases := evalAssignedLit_cases assign hlit
    rw [List.drop_eq_getElem_cons hlt, rupPhase1Pure.eq_2]; dsimp only
    rw [assignBytes_getD assign hlit]
    cases hneg : (evalAssignedLit (assignByte assign (toLiteral clits[i]).1) clits[i]).slt 0
    · fsimp [rupCond]
      let eval := evalAssignedLit (assignByte assign (toLiteral clits[i]).1) clits[i]
      cases hpos : (0 : BitVec 64).slt eval <;> fsimp [rupCond]
      · cases hfull : (trailLen == mv + 1) <;> fsimp [rupCond]
        · rw [show (bvAbs clits[i]).toNat = (toLiteral (-clits[i])).1 by
              simp [toLiteral, bvAbs_neg hlit],
            assignBytes_set_insert mv assign (isValidLit_neg hlit)]
          exact rupPhase1Pure_loop_sound hvalid rem (i + 1)
            (assign.insert (toLiteral (-clits[i])).1 (toLiteral (-clits[i])).2)
            (trailLen + 1) hlt (by wnf_omega)
            (phase1_step_insert hlt hlit hinv (hcases.2.2 ⟨hneg, hpos⟩).1)
        · exact ⟨(fun h => nomatch h), fun _ _ h => nomatch h⟩
      · exact ⟨fun _ => phase1_step_tautology hlt hinv (hcases.2.1 ⟨hneg, hpos⟩),
          fun _ _ h => (nomatch h)⟩
    · simp only [↓reduceIte]
      exact rupPhase1Pure_loop_sound hvalid rem (i + 1) assign trailLen hlt (by wnf_omega)
        (phase1_step_already_falsified hlt hinv (hcases.1 hneg))

public theorem rupInnerPure_loop_sound {mv : Nat} {alits : List (BitVec 64)} {F : CNF Nat}
    {initAssign curAssign : Assignment} (hvalid : ∀ x ∈ alits, IsValidLit mv x)
    (hcl : CNF.EntailsClause F (toClause alits))
    (hent : CNF.Entails (F ++ initAssign.toCNF) (F ++ curAssign.toCNF)) :
    ∀ (rem i : Nat) (unit : BitVec 64) (assign : Assignment) (trailLen : Nat)
      (unit' : BitVec 64) (vals' : List (BitVec 64)) (trailLen' : Nat),
      i ≤ alits.length → rem = alits.length - i → InnerSt mv alits curAssign i unit assign →
      rupInnerPure mv (alits.drop i) unit (assignBytes mv assign) trailLen =
        some (unit', vals', trailLen') →
      ((unit' != 0) = false ∧ CNF.Unsat (F ++ initAssign.toCNF)) ∨
      ((unit' != 0) = true ∧ ∃ assign', vals' = assignBytes mv assign' ∧
        CNF.Entails (F ++ initAssign.toCNF) (F ++ assign'.toCNF))
  | 0, i, unit, assign, trailLen, unit', vals', trailLen', hi, hrem, hst, hres => by
    obtain rfl : i = alits.length := by wnf_omega
    rw [List.drop_length, rupInnerPure.eq_1] at hres
    cases hres; rw [InnerSt, List.take_length] at hst
    rcases hst with ⟨rfl, rfl, hall⟩ | ⟨hu, _, _, hrel, hinv⟩
    · refine Or.inl ⟨by decide, unsat_of_entailsClause_all_falsified hcl hent fun x hx => ?_⟩
      rw [← CNF.Clause.mem_literals_iff, literals_toClause] at hx; exact hall x hx
    · refine Or.inr ⟨bne_iff_ne.mpr hu, assign, rfl, ?_⟩
      rcases hrel with ⟨_, rfl⟩ | rfl
      · exact entails_insert_of_entailsClause_unit_prop hcl hent fun x hx => by
          rw [← CNF.Clause.mem_literals_iff, literals_toClause] at hx; exact hinv x hx
      · exact hent
  | rem + 1, i, unit, assign, trailLen, unit', vals', trailLen', _, hrem, hst, hres => by
    have hlt : i < alits.length := by wnf_omega
    have hlit : IsValidLit mv alits[i] := hvalid alits[i] (List.getElem_mem hlt)
    have hcases := evalAssignedLit_cases assign hlit
    rw [List.drop_eq_getElem_cons hlt, rupInnerPure.eq_2] at hres; dsimp only at hres
    rw [assignBytes_getD assign hlit] at hres
    cases hneg : (evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i]).slt 0 <;>
      simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hres
    · let stepUnit : Option (BitVec 64 × List (BitVec 64) × Nat) :=
        if evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i] == 0 then
          if trailLen == mv + 1 then none
          else rupInnerPure mv (alits.drop (i + 1)) alits[i]
            ((assignBytes mv assign).set (bvAbs alits[i]).toNat (bvSignByte alits[i]))
            (trailLen + 1)
        else rupInnerPure mv (alits.drop (i + 1)) alits[i] (assignBytes mv assign) trailLen
      obtain ⟨hu_cases, hres_su⟩ :
          (unit = 0 ∨ unit = alits[i]) ∧ stepUnit = some (unit', vals', trailLen') := by
        rcases hst with ⟨rfl, _⟩ | ⟨hu, _, _⟩
        · exact ⟨Or.inl rfl, hres⟩
        · rw [bne_iff_ne.mpr hu] at hres
          cases heq : (unit == alits[i]) <;>
            simp only [heq, Bool.false_eq_true, ↓reduceIte] at hres
          · nomatch hres
          · exact ⟨Or.inr (eq_of_beq heq), hres⟩
      dsimp only [stepUnit] at hres_su
      cases hvz : (evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i] == 0) <;>
        simp only [hvz, Bool.false_eq_true, ↓reduceIte] at hres_su
      · have hpos : (0 : BitVec 64).slt
            (evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i]) = true := by
          cases hp : (0 : BitVec 64).slt
            (evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i])
          · exact absurd (hcases.2.2 ⟨hneg, hp⟩).2 (beq_eq_false_iff_ne.mp hvz)
          · rfl
        exact rupInnerPure_loop_sound hvalid hcl hent rem (i + 1) alits[i] assign trailLen
          unit' vals' trailLen' hlt (by wnf_omega)
          (innerSt_step_satisfied hlt hlit hst hu_cases (hcases.2.1 ⟨hneg, hpos⟩)) hres_su
      · have hv0 : evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i] = 0 :=
          eq_of_beq hvz
        have hun : assign.get? (toLiteral alits[i]).1 = none :=
          (hcases.2.2 ⟨hneg, by rw [hv0]; decide⟩).1
        cases hfull : (trailLen == mv + 1)
        · simp only [hfull, Bool.false_eq_true, ↓reduceIte] at hres_su
          obtain ⟨rfl, rfl, hst'⟩ := innerSt_step_unassigned hlt hlit hst hu_cases hun
          have hidx_pos : (bvAbs alits[i]).toNat = (toLiteral alits[i]).1 := rfl
          rw [hidx_pos, assignBytes_set_insert mv assign hlit] at hres_su
          exact rupInnerPure_loop_sound hvalid hcl hent rem (i + 1) alits[i]
            (assign.insert (toLiteral alits[i]).1 (toLiteral alits[i]).2)
            (trailLen + 1) unit' vals' trailLen' hlt (by wnf_omega) hst' hres_su
        · simp [hfull] at hres_su
    · cases heq : (unit == -alits[i])
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hres
        exact rupInnerPure_loop_sound hvalid hcl hent rem (i + 1) unit assign trailLen
          unit' vals' trailLen' hlt (by wnf_omega)
          (innerSt_step_falsified hlt hlit hst (hcases.1 hneg) (beq_eq_false_iff_ne.mp heq)) hres
      · simp [heq] at hres

private theorem rupPhase2Aux_sound {mv id : Nat} {table : List (Option (List (BitVec 64)))}
    {F : CNF Nat} {initAssign : Assignment}
    (htable : ∀ aid < id, ∀ alits, table[aid]? = some (some alits) →
      (∀ x ∈ alits, IsValidLit mv x) ∧ CNF.EntailsClause F (toClause alits)) :
    ∀ (fuel : Nat) (curAssign : Assignment) (trailLen : Nat) (bs bs_out : List UInt8),
      CNF.Entails (F ++ initAssign.toCNF) (F ++ curAssign.toCNF) →
      rupPhase2Aux fuel mv id table (assignBytes mv curAssign) trailLen bs = some bs_out →
      CNF.Unsat (F ++ initAssign.toCNF)
  | 0, _, _, _, _, _, hp2 => nomatch hp2
  | fuel + 1, curAssign, trailLen, bs, bs_out, hent, hp2 => by
    rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs'⟩
    · rw [rupPhase2Aux.eq_2, hleb] at hp2; nomatch hp2
    · rw [rupPhase2Aux.eq_2, hleb] at hp2; nomatch hp2
    rw [rupPhase2Aux.eq_2, hleb] at hp2
    split at hp2 <;> try contradiction
    all_goals cases ‹some (u_pred + 1, bs') = _›
    cases hodd : ((u_pred + 1) % 2 != 0)
    · rw [hodd] at hp2; simp only [Bool.false_eq_true, ↓reduceIte] at hp2
      by_cases haid : (u_pred + 1) / 2 < id
      · simp only [haid, ↓reduceIte] at hp2
        rcases htbl : table[(u_pred + 1) / 2]? with _ | opt <;> rw [htbl] at hp2
        · nomatch hp2
        rcases opt with _ | alits
        · nomatch hp2
        dsimp only at hp2
        obtain ⟨halits_valid, halits_ent⟩ := htable ((u_pred + 1) / 2) haid alits htbl
        rcases hinner : rupInnerPure mv alits 0 (assignBytes mv curAssign) trailLen with
          _ | ⟨unit, vals', trailLen'⟩
        · rw [hinner] at hp2; nomatch hp2
        rw [hinner] at hp2; dsimp only at hp2
        rcases rupInnerPure_loop_sound halits_valid halits_ent hent alits.length 0 0 curAssign
            trailLen unit vals' trailLen' (Nat.zero_le _) (by simp) (Or.inl ⟨rfl, rfl, by simp⟩)
            (by simpa using hinner) with ⟨_, hunsat⟩ | ⟨hu_t, assign', rfl, hent'⟩
        · exact hunsat
        · simp only [hu_t, ↓reduceIte] at hp2
          exact rupPhase2Aux_sound htable fuel assign' trailLen' bs' bs_out hent' hp2
      · simp [haid] at hp2
    · rw [hodd] at hp2; nomatch hp2

public theorem rupCheckPure_sound {mv id : Nat} {clits : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {bs bs' : List UInt8} {F : CNF Nat}
    (_hmv : mv < dimacsBound) (hclits : ∀ x ∈ clits, IsValidLit mv x)
    (htable : ∀ aid < id, ∀ alits, table[aid]? = some (some alits) →
      (∀ x ∈ alits, IsValidLit mv x) ∧ CNF.EntailsClause F (toClause alits))
    (hrup : rupCheckPure mv id clits table bs = some bs') :
    CNF.EntailsClause F (toClause clits) := by
  rw [rupCheckPure, ← assignBytes_empty mv] at hrup
  have hp1_sound := rupPhase1Pure_loop_sound hclits clits.length 0 Assignment.empty 0
    (Nat.zero_le _) (by simp) (by simp)
  rw [List.drop_zero] at hp1_sound
  cases hp1 : rupPhase1Pure mv clits (assignBytes mv Assignment.empty) 0 with
  | fail => rw [hp1] at hrup; nomatch hrup
  | taut => exact entailsClause_of_tautology (hp1_sound.1 hp1)
  | ok vals trailLen =>
    rw [hp1] at hrup; dsimp only at hrup
    obtain ⟨initAssign, rfl, hiff⟩ := hp1_sound.2 vals trailLen hp1
    exact entailsClause_of_unsat_of_iff_falsified hiff
      (rupPhase2Aux_sound htable (bs.length + 1) initAssign trailLen bs bs'
        (CNF.entails_refl _) hrup)

end LeanQbe.T.Examples.LratBytes
