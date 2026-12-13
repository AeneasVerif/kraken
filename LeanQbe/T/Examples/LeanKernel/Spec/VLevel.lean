/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure Universe Levels (`LeanKernel/Spec/VLevel`)

Layer 1A declarative specification of Lean 4 universe levels (`0` imports):
- 5-constructor `VLevel` (`zero`, `succ`, `max`, `imax`, `param` indexed by `Nat`),
- Semantic evaluation `VLevel.eval : (Nat → Nat) → VLevel → Nat`,
- Substitution `VLevel.inst`, shifting `VLevel.shift`, parameter list `VLevel.params`,
- Scope well-formedness `VLevel.WF`,
- Semantic relations `VLevel.Equiv`, `VLevel.LE`, `VLevel.IsZero`, `VLevel.IsNotZero`,
  and `VLevel.ListEquiv`,
- Algebraic lemmas (`equiv_refl/symm/trans`, `inst_id`, `inst_comp`, `imax_zero`, `imax_succ`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec

public section

/-- Pure de Bruijn-indexed universe levels (no metavariables). -/
inductive VLevel where
  | zero
  | succ (u : VLevel)
  | max (u v : VLevel)
  | imax (u v : VLevel)
  | param (i : Nat)
  deriving DecidableEq, Repr

/-- Semantic valuation of a universe level under assignment `v : Nat → Nat`. -/
@[expose] def VLevel.eval (v : Nat → Nat) : VLevel → Nat
  | .zero => 0
  | .succ u => u.eval v + 1
  | .max u w => Nat.max (u.eval v) (w.eval v)
  | .imax u w => if w.eval v = 0 then 0 else Nat.max (u.eval v) (w.eval v)
  | .param i => v i

/-- Instantiate universe parameter indices `0 .. ls.length - 1` using `ls`. -/
@[expose] def VLevel.inst (ls : List VLevel) : VLevel → VLevel
  | .zero => .zero
  | .succ u => .succ (u.inst ls)
  | .max u w => .max (u.inst ls) (w.inst ls)
  | .imax u w => .imax (u.inst ls) (w.inst ls)
  | .param i => ls.getD i .zero

/-- Shift all universe parameter indices upward by `k`. -/
@[expose] def VLevel.shift (k : Nat) : VLevel → VLevel
  | .zero => .zero
  | .succ u => .succ (u.shift k)
  | .max u w => .max (u.shift k) (w.shift k)
  | .imax u w => .imax (u.shift k) (w.shift k)
  | .param i => .param (i + k)

/-- Canonical list of universe parameters `[param 0, ..., param (U - 1)]`. -/
@[expose] def VLevel.params (U : Nat) : List VLevel :=
  (List.range U).map VLevel.param

/-- Scope well-formedness: every parameter index is `< U`. -/
@[expose] def VLevel.WF (U : Nat) : VLevel → Prop
  | .zero => True
  | .succ u => u.WF U
  | .max u w => u.WF U ∧ w.WF U
  | .imax u w => u.WF U ∧ w.WF U
  | .param i => i < U

/-- Decidable Boolean mirror of `VLevel.WF`. -/
@[expose] def VLevel.wfBool (U : Nat) : VLevel → Bool
  | .zero => true
  | .succ u => u.wfBool U
  | .max u w => u.wfBool U && w.wfBool U
  | .imax u w => u.wfBool U && w.wfBool U
  | .param i => decide (i < U)

/-- Semantic equivalence of universe levels across all valuations. -/
@[expose] def VLevel.Equiv (l1 l2 : VLevel) : Prop :=
  ∀ v : Nat → Nat, l1.eval v = l2.eval v

/-- Semantic ordering `l1 ≤ l2` across all valuations. -/
@[expose] def VLevel.LE (l1 l2 : VLevel) : Prop :=
  ∀ v : Nat → Nat, l1.eval v ≤ l2.eval v

/-- Semantic zero level (`Prop` under every valuation). -/
@[expose] def VLevel.IsZero (l : VLevel) : Prop :=
  ∀ v : Nat → Nat, l.eval v = 0

/-- Semantic non-zero level (strictly positive under every valuation). -/
@[expose] def VLevel.IsNotZero (l : VLevel) : Prop :=
  ∀ v : Nat → Nat, 0 < l.eval v

/-- Pointwise semantic equivalence of universe level lists. -/
inductive VLevel.ListEquiv : List VLevel → List VLevel → Prop where
  | nil : VLevel.ListEquiv [] []
  | cons {u1 u2 : VLevel} {ls1 ls2 : List VLevel} :
      u1.Equiv u2 → VLevel.ListEquiv ls1 ls2 → VLevel.ListEquiv (u1 :: ls1) (u2 :: ls2)

/-! ## Well-Formedness & Parameter Helpers -/

theorem VLevel.wfBool_eq_true_iff (U : Nat) (l : VLevel) :
    l.wfBool U = true ↔ l.WF U := by
  induction l with
  | zero => simp [wfBool, WF]
  | succ u ih => simp [wfBool, WF, ih]
  | max u w ihu ihw => simp [wfBool, WF, ihu, ihw]
  | imax u w ihu ihw => simp [wfBool, WF, ihu, ihw]
  | param i => simp [wfBool, WF]

theorem VLevel.wf_of_wfBool {U : Nat} {l : VLevel} (h : l.wfBool U = true) : l.WF U :=
  (VLevel.wfBool_eq_true_iff U l).mp h

theorem VLevel.wf_mono {U U' : Nat} {l : VLevel} (hU : U ≤ U') (hw : l.WF U) : l.WF U' := by
  induction l with
  | zero => trivial
  | succ u ih => exact ih hw
  | max u w ihu ihw => exact ⟨ihu hw.1, ihw hw.2⟩
  | imax u w ihu ihw => exact ⟨ihu hw.1, ihw hw.2⟩
  | param i => exact Nat.lt_of_lt_of_le hw hU

theorem VLevel.params_length (U : Nat) : (VLevel.params U).length = U := by
  simp [VLevel.params]

theorem VLevel.params_getD (U i : Nat) (hi : i < U) :
    (VLevel.params U).getD i .zero = .param i := by
  simp [VLevel.params, List.getD, List.getElem?_map, List.getElem?_range hi]

theorem VLevel.params_wf (U : Nat) : ∀ l ∈ VLevel.params U, l.WF U := by
  intro l hl
  simp only [VLevel.params, List.mem_map, List.mem_range] at hl
  obtain ⟨i, hi, rfl⟩ := hl
  exact hi

theorem VLevel.shift_zero (l : VLevel) : l.shift 0 = l := by
  induction l with
  | zero => rfl
  | succ u ih => simp [shift, ih]
  | max u w ihu ihw => simp [shift, ihu, ihw]
  | imax u w ihu ihw => simp [shift, ihu, ihw]
  | param i => simp [shift]

theorem VLevel.wf_shift {U k : Nat} {l : VLevel} (hw : l.WF U) : (l.shift k).WF (U + k) := by
  induction l with
  | zero => trivial
  | succ u ih => exact ih hw
  | max u w ihu ihw => exact ⟨ihu hw.1, ihw hw.2⟩
  | imax u w ihu ihw => exact ⟨ihu hw.1, ihw hw.2⟩
  | param i => exact Nat.add_lt_add_right hw k

theorem VLevel.eval_shift (v : Nat → Nat) (k : Nat) (l : VLevel) :
    (l.shift k).eval v = l.eval (fun i => v (i + k)) := by
  induction l with
  | zero => rfl
  | succ u ih => simp [shift, eval, ih]
  | max u w ihu ihw => simp [shift, eval, ihu, ihw]
  | imax u w ihu ihw => simp [shift, eval, ihu, ihw]
  | param i => rfl

theorem VLevel.inst_wf {U : Nat} {ls : List VLevel} (l : VLevel)
    (hls : ∀ u ∈ ls, u.WF U) : (l.inst ls).WF U := by
  induction l with
  | zero => trivial
  | succ u ih => exact ih
  | max u w ihu ihw => exact ⟨ihu, ihw⟩
  | imax u w ihu ihw => exact ⟨ihu, ihw⟩
  | param i =>
    simp only [inst, List.getD]
    cases h : ls[i]? with
    | none => trivial
    | some u => exact hls u (List.mem_of_getElem? h)

/-! ## Substitution & Algebraic Lemmas -/

theorem VLevel.eval_inst (v : Nat → Nat) (ls : List VLevel) (l : VLevel) :
    (l.inst ls).eval v = l.eval (fun i => (ls.getD i .zero).eval v) := by
  induction l with
  | zero => rfl
  | succ u ih => simp [inst, eval, ih]
  | max u w ihu ihw => simp [inst, eval, ihu, ihw]
  | imax u w ihu ihw => simp [inst, eval, ihu, ihw]
  | param i => rfl

theorem VLevel.inst_id {U : Nat} {l : VLevel} (hw : l.WF U) :
    l.inst (VLevel.params U) = l := by
  induction l with
  | zero => rfl
  | succ u ih => simp [inst, ih hw]
  | max u w ihu ihw => simp [inst, ihu hw.1, ihw hw.2]
  | imax u w ihu ihw => simp [inst, ihu hw.1, ihw hw.2]
  | param i => exact VLevel.params_getD U i hw

theorem VLevel.inst_comp (l : VLevel) (ls1 ls2 : List VLevel) :
    (l.inst ls1).inst ls2 = l.inst (ls1.map (VLevel.inst ls2)) := by
  induction l with
  | zero => rfl
  | succ u ih => simp [inst, ih]
  | max u w ihu ihw => simp [inst, ihu, ihw]
  | imax u w ihu ihw => simp [inst, ihu, ihw]
  | param i =>
    simp only [inst, List.getD, List.getElem?_map]
    cases ls1[i]? with
    | none => rfl
    | some u => rfl

theorem VLevel.inst_cons_shift (u : VLevel) (ls : List VLevel) (l : VLevel) :
    (l.shift 1).inst (u :: ls) = l.inst ls := by
  induction l with
  | zero => rfl
  | succ x ih => simp [shift, inst, ih]
  | max x y ihx ihy => simp [shift, inst, ihx, ihy]
  | imax x y ihx ihy => simp [shift, inst, ihx, ihy]
  | param i => simp [shift, inst, List.getD]

theorem VLevel.inst_shift_params (k U : Nat) (l : VLevel) (hw : l.WF U) :
    l.inst ((VLevel.params U).map (VLevel.shift k)) = l.shift k := by
  induction l with
  | zero => rfl
  | succ u ih => simp [inst, shift, ih hw]
  | max u w ihu ihw => simp [inst, shift, ihu hw.1, ihw hw.2]
  | imax u w ihu ihw => simp [inst, shift, ihu hw.1, ihw hw.2]
  | param i =>
    simp only [inst, shift, VLevel.params, List.map_map, List.getD, List.getElem?_map,
      List.getElem?_range hw]
    rfl

/-! ## Equivalence, Ordering, `IsZero`, `IsNotZero`, & `imax` Identities -/

theorem VLevel.equiv_refl (l : VLevel) : l.Equiv l :=
  fun _ => rfl

theorem VLevel.equiv_symm {l1 l2 : VLevel} (h : l1.Equiv l2) : l2.Equiv l1 :=
  fun v => (h v).symm

theorem VLevel.equiv_trans {l1 l2 l3 : VLevel}
    (h12 : l1.Equiv l2) (h23 : l2.Equiv l3) : l1.Equiv l3 :=
  fun v => (h12 v).trans (h23 v)

theorem VLevel.equiv_succ {l1 l2 : VLevel} (h : l1.Equiv l2) :
    (VLevel.succ l1).Equiv (VLevel.succ l2) :=
  fun v => by simp [eval, h v]

theorem VLevel.equiv_max {u1 u2 w1 w2 : VLevel}
    (hu : u1.Equiv u2) (hw : w1.Equiv w2) :
    (VLevel.max u1 w1).Equiv (VLevel.max u2 w2) :=
  fun v => by simp [eval, hu v, hw v]

theorem VLevel.equiv_imax {u1 u2 w1 w2 : VLevel}
    (hu : u1.Equiv u2) (hw : w1.Equiv w2) :
    (VLevel.imax u1 w1).Equiv (VLevel.imax u2 w2) :=
  fun v => by simp [eval, hu v, hw v]

theorem VLevel.equiv_inst {l1 l2 : VLevel} (h : l1.Equiv l2) (ls : List VLevel) :
    (l1.inst ls).Equiv (l2.inst ls) := by
  intro v
  rw [eval_inst, eval_inst]
  exact h _

theorem VLevel.equiv_inst_list (l : VLevel) {ls1 ls2 : List VLevel}
    (h : VLevel.ListEquiv ls1 ls2) : (l.inst ls1).Equiv (l.inst ls2) := by
  intro v
  rw [eval_inst, eval_inst]
  suffices hfn : (fun i => (ls1.getD i .zero).eval v) = (fun i => (ls2.getD i .zero).eval v) by
    rw [hfn]
  funext i
  induction h generalizing i with
  | nil => rfl
  | cons heq _ ih =>
    cases i with
    | zero => exact heq v
    | succ j => exact ih j

theorem VLevel.listEquiv_refl (ls : List VLevel) : VLevel.ListEquiv ls ls := by
  induction ls with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (equiv_refl _) ih

theorem VLevel.listEquiv_symm {ls1 ls2 : List VLevel}
    (h : VLevel.ListEquiv ls1 ls2) : VLevel.ListEquiv ls2 ls1 := by
  induction h with
  | nil => exact .nil
  | cons heq _ ih => exact .cons (equiv_symm heq) ih

theorem VLevel.listEquiv_trans {ls1 ls2 ls3 : List VLevel}
    (h12 : VLevel.ListEquiv ls1 ls2) (h23 : VLevel.ListEquiv ls2 ls3) :
    VLevel.ListEquiv ls1 ls3 := by
  induction h12 generalizing ls3 with
  | nil => cases h23; exact .nil
  | cons heq12 _ ih =>
    cases h23 with
    | cons heq23 h23' => exact .cons (equiv_trans heq12 heq23) (ih h23')

theorem VLevel.listEquiv_length {ls1 ls2 : List VLevel}
    (h : VLevel.ListEquiv ls1 ls2) : ls1.length = ls2.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem VLevel.listEquiv_map_inst {ls1 ls2 : List VLevel} (us : List VLevel)
    (h : VLevel.ListEquiv ls1 ls2) :
    VLevel.ListEquiv (ls1.map (VLevel.inst us)) (ls2.map (VLevel.inst us)) := by
  induction h with
  | nil => exact .nil
  | cons heq _ ih => exact .cons (equiv_inst heq us) ih

theorem VLevel.le_refl (l : VLevel) : l.LE l :=
  fun _ => Nat.le_refl _

theorem VLevel.le_trans {l1 l2 l3 : VLevel} (h12 : l1.LE l2) (h23 : l2.LE l3) : l1.LE l3 :=
  fun v => Nat.le_trans (h12 v) (h23 v)

theorem VLevel.le_antisymm {l1 l2 : VLevel} (h12 : l1.LE l2) (h21 : l2.LE l1) : l1.Equiv l2 :=
  fun v => Nat.le_antisymm (h12 v) (h21 v)

theorem VLevel.zero_le (l : VLevel) : VLevel.LE .zero l :=
  fun _ => Nat.zero_le _

theorem VLevel.le_succ (l : VLevel) : l.LE (.succ l) :=
  fun v => Nat.le_succ (l.eval v)

theorem VLevel.succ_le_succ {l1 l2 : VLevel} (h : l1.LE l2) :
    (VLevel.succ l1).LE (VLevel.succ l2) :=
  fun v => Nat.succ_le_succ (h v)

theorem VLevel.le_max_left (u w : VLevel) : u.LE (.max u w) :=
  fun v => Nat.le_max_left (u.eval v) (w.eval v)

theorem VLevel.le_max_right (u w : VLevel) : w.LE (.max u w) :=
  fun v => Nat.le_max_right (u.eval v) (w.eval v)

theorem VLevel.max_le {u w z : VLevel} (hu : u.LE z) (hw : w.LE z) :
    (VLevel.max u w).LE z :=
  fun v => Nat.max_le.mpr ⟨hu v, hw v⟩

theorem VLevel.le_inst {l1 l2 : VLevel} (h : l1.LE l2) (ls : List VLevel) :
    (l1.inst ls).LE (l2.inst ls) := by
  intro v
  rw [eval_inst, eval_inst]
  exact h _

theorem VLevel.isZero_zero : VLevel.IsZero .zero :=
  fun _ => rfl

theorem VLevel.isNotZero_succ (u : VLevel) : (VLevel.succ u).IsNotZero :=
  fun v => Nat.succ_pos (u.eval v)

theorem VLevel.isNotZero_max_left {u w : VLevel} (hu : u.IsNotZero) :
    (VLevel.max u w).IsNotZero :=
  fun v => Nat.lt_of_lt_of_le (hu v) (Nat.le_max_left _ _)

theorem VLevel.isNotZero_max_right {u w : VLevel} (hw : w.IsNotZero) :
    (VLevel.max u w).IsNotZero :=
  fun v => Nat.lt_of_lt_of_le (hw v) (Nat.le_max_right _ _)

theorem VLevel.isZero_iff_equiv_zero (l : VLevel) : l.IsZero ↔ l.Equiv .zero :=
  Iff.rfl

theorem VLevel.isZero_inst {l : VLevel} (h : l.IsZero) (ls : List VLevel) :
    (l.inst ls).IsZero := by
  intro v; rw [eval_inst]; exact h _

theorem VLevel.isNotZero_inst {l : VLevel} (h : l.IsNotZero) (ls : List VLevel) :
    (l.inst ls).IsNotZero := by
  intro v; rw [eval_inst]; exact h _

theorem VLevel.imax_zero (u : VLevel) : (VLevel.imax u .zero).Equiv .zero := by
  intro v; simp [eval]

theorem VLevel.imax_succ (u w : VLevel) :
    (VLevel.imax u (.succ w)).Equiv (.max u (.succ w)) := by
  intro v; simp [eval]

theorem VLevel.imax_of_isZero {u w : VLevel} (hw : w.IsZero) :
    (VLevel.imax u w).Equiv .zero := by
  intro v; simp [eval, hw v]

theorem VLevel.imax_of_isNotZero {u w : VLevel} (hw : w.IsNotZero) :
    (VLevel.imax u w).Equiv (.max u w) := by
  intro v
  have hpos : w.eval v ≠ 0 := Nat.ne_of_gt (hw v)
  simp [eval, hpos]

theorem VLevel.max_zero_left (u : VLevel) : (VLevel.max .zero u).Equiv u := by
  intro v; simp [eval]

theorem VLevel.max_zero_right (u : VLevel) : (VLevel.max u .zero).Equiv u := by
  intro v; simp [eval]

theorem VLevel.max_idem (u : VLevel) : (VLevel.max u u).Equiv u := by
  intro v; simp [eval]

theorem VLevel.imax_zero_left (w : VLevel) : (VLevel.imax .zero w).Equiv w := by
  intro v
  simp only [eval]
  split
  · next h => exact h.symm
  · simp

theorem VLevel.imax_one_left (w : VLevel) : (VLevel.imax (.succ .zero) w).Equiv w := by
  intro v
  simp only [eval]
  split
  · next h => exact h.symm
  · next h =>
    have h1 : 1 ≤ w.eval v := Nat.pos_of_ne_zero h
    exact Nat.max_eq_right h1

end

end LeanQbe.T.Examples.LeanKernel.Spec
