module

import LeanQbe.T.Logic.FrameCalc.Std
meta import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbeTest.T.FrameCalc.LetStepper
meta import LeanQbeTest.T.FrameCalc.Budget

/-!
# framecalc v2: gate tests for guards, obligations and termination (step 2)

1. Bidirectional rules terminate (`@[framecalc]` equation, and `→` / `←` pair).
2. Recursive linked-list segment under guards (`a ≠ 0`, `→`, `←`).
3. Guards versus `Later` obligations on `←` rules.
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

namespace FCGuardTest

opaque pt : BitVec 64 → Nat → Mem 64 → Prop

/-! ## 1. Rules in both directions terminate -/

def bundle (a : BitVec 64) (x y : Nat) : Mem 64 → Prop := pt a x ⋆ pt (a + 8) y

fc_budget 50 in
@[framecalc]
theorem bundle_eq (a : BitVec 64) (x y : Nat) : bundle a x y = (pt a x ⋆ pt (a + 8) y) := rfl

fc_budget 220 in
theorem bundle_unfold (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : (bundle a 1 2 ⋆ R) m) : ∃ F, (pt a 1 ⋆ F) m := by
  framecalc

fc_budget 160 in
theorem bundle_fold (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : (pt a 1 ⋆ pt (a + 8) 2 ⋆ R) m) : ∃ F, (bundle a 1 2 ⋆ F) m := by
  framecalc

/-- framecalc: cannot frame the goal
  unmatched target atoms:
    pt b 1 -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a b : BitVec 64) (h : bundle a 1 2 m) : bundle b 1 2 m := by
  framecalc

def duo (a : BitVec 64) (x y : Nat) : Mem 64 → Prop := pt a x ⋆ pt (a + 8) y

fc_budget 50 in
@[framecalc ←]
theorem duo_close (a : BitVec 64) (x y : Nat) (m : Mem 64) (h : (pt a x ⋆ pt (a + 8) y) m) :
    duo a x y m := h

fc_budget 50 in
@[framecalc → repack := duo_close]
theorem duo_open (a : BitVec 64) (x y : Nat) (m : Mem 64) (h : duo a x y m) :
    (pt a x ⋆ pt (a + 8) y) m := h

fc_budget 120 in
theorem duo_unfold (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : (duo a 1 2 ⋆ R) m) : ∃ F, (pt a 1 ⋆ F) m := by
  framecalc

fc_budget 160 in
theorem duo_fold (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : (pt a 1 ⋆ pt (a + 8) 2 ⋆ R) m) : ∃ F, (duo a 1 2 ⋆ F) m := by
  framecalc

/-- framecalc: cannot frame the goal
  unmatched target atoms:
    pt b 1 -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a b : BitVec 64) (h : duo a 1 2 m) : duo b 1 2 m := by
  framecalc

/-! ## 2. Recursive linked-list segment under guards -/

opaque lcell : BitVec 64 → BitVec 64 → Mem 64 → Prop

def lsegL : List (BitVec 64) → BitVec 64 → Mem 64 → Prop
  | [], a => fun m => a = 0 ∧ emp m
  | b :: bs, a => fun m => a = b ∧ a ≠ 0 ∧ ∃ q, (lcell a q ⋆ lsegL bs q) m

def lseg (a : BitVec 64) : Mem 64 → Prop := fun m => ∃ bs, lsegL bs a m

fc_budget 200 in
theorem sep_ex_r {α : Sort _} {P : Mem 64 → Prop} {Q : α → Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ fun m => ∃ x, Q x m) m) : ∃ x, (P ⋆ Q x) m := by
  rw [sep_comm] at h
  obtain ⟨x, -, h⟩ := sep_ex_l (P := fun _ => True) (Q := Q)
    (fun _ (h : ∃ x, Q x _) => let ⟨x, hx⟩ := h; ⟨x, trivial, hx⟩) h
  exact ⟨x, by rw [sep_comm]; exact h⟩

fc_budget 100 in
@[framecalc ←]
theorem lseg_close (a q : BitVec 64) (ha : a ≠ 0) (m : Mem 64)
    (h : (lcell a q ⋆ lseg q) m) : lseg a m := by
  obtain ⟨bs, h⟩ := sep_ex_r (Q := fun bs => lsegL bs q) h
  exact ⟨a :: bs, rfl, ha, q, h⟩

fc_budget 280 in
@[framecalc →]
theorem lseg_open (a : BitVec 64) (ha : a ≠ 0) (m : Mem 64) (h : lseg a m) :
    ∃ q : BitVec 64, True ∧ (lcell a q ⋆ lseg q) m := by
  obtain ⟨bs, h⟩ := h
  match bs, h with
  | [], h => exact absurd h.1 ha
  | _ :: bs, ⟨_, _, q, h⟩ =>
    exact ⟨q, trivial, by rw [sep_comm] at h ⊢; exact sep_imp_l (fun _ h => ⟨bs, h⟩) h⟩

-- 2a. Guard provable from a hypothesis: one unfolding exposes the head cell.
fc_budget 200 in
theorem lseg_unfold_once (m : Mem 64) (a : BitVec 64) (ha : a ≠ 0) (R : Mem 64 → Prop)
    (h : (lseg a ⋆ R) m) : ∃ q F, (lcell a q ⋆ F) m := by
  framecalc

-- 2b. Guard not provable: the rule does not fire, error names the guard.
/-- blocked by a ≠ 0 (guard) -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : (lseg a ⋆ R) m) : ∃ q F, (lcell a q ⋆ F) m := by
  framecalc

-- 2c. Two unfoldings:
-- When the successor `q` is an unconstrained opened existential (`lseg`), `framecalc` cannot
-- prove `q ≠ 0` unless `q` was opened beforehand (or a pure witness fact constrains `q`).
/-- blocked by q✝ ≠ 0 (guard) -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (ha : a ≠ 0) (R : Mem 64 → Prop)
    (h : (lseg a ⋆ R) m) : ∃ q r F, (lcell a q ⋆ lcell q r ⋆ F) m := by
  framecalc

-- With a pure witness equation `q = next a` exposed by the forward rule, `addFact` puts
-- `q = next a` into the E-graph and a hypothesis `next a ≠ 0` lets `framecalc` unfold twice.
def lsegmL (next : BitVec 64 → BitVec 64) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, a => fun m => a = 0 ∧ emp m
  | n + 1, a => fun m => a ≠ 0 ∧ ∃ q, q = next a ∧ (lcell a q ⋆ lsegmL next n q) m

def lsegm (next : BitVec 64 → BitVec 64) (a : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ n, lsegmL next n a m

fc_budget 140 in
@[framecalc ←]
theorem lsegm_close (next : BitVec 64 → BitVec 64) (a q : BitVec 64)
    (ha : a ≠ 0) (hq : q = next a) (m : Mem 64)
    (h : (lcell a q ⋆ lsegm next q) m) : lsegm next a m := by
  obtain ⟨n, h⟩ := sep_ex_r (Q := fun n => lsegmL next n q) h
  exact ⟨n + 1, ha, q, hq, h⟩

fc_budget 300 in
@[framecalc →]
theorem lsegm_open (next : BitVec 64 → BitVec 64) (a : BitVec 64)
    (ha : a ≠ 0) (m : Mem 64) (h : lsegm next a m) :
    ∃ q : BitVec 64, q = next a ∧ (lcell a q ⋆ lsegm next q) m := by
  obtain ⟨n, h⟩ := h
  match n, h with
  | 0, h => exact absurd h.1 ha
  | n + 1, ⟨_, q, hq, h⟩ =>
    exact ⟨q, hq, by rw [sep_comm] at h ⊢; exact sep_imp_l (fun _ h => ⟨n, h⟩) h⟩

fc_budget 320 in
theorem lsegm_unfold_twice (m : Mem 64) (next : BitVec 64 → BitVec 64) (a : BitVec 64)
    (ha : a ≠ 0) (hnext : next a ≠ 0) (R : Mem 64 → Prop)
    (h : (lsegm next a ⋆ R) m) : ∃ q r F, (lcell a q ⋆ lcell q r ⋆ F) m := by
  framecalc

-- 2d. Fold: a segment target from a head cell and a tail segment, guard on the head.
fc_budget 1400 in
theorem lseg_fold (m : Mem 64) (a q : BitVec 64) (ha : a ≠ 0) (R : Mem 64 → Prop)
    (h : (lcell a q ⋆ lseg q ⋆ R) m) : ∃ F, (lseg a ⋆ F) m := by
  framecalc

-- 2e. No depth bound needed: goal for a cell not in the heap fails quickly, naming the guard.
/-- blocked by q✝ ≠ 0 (guard) -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a b : BitVec 64) (ha : a ≠ 0) (R : Mem 64 → Prop)
    (h : (lseg a ⋆ R) m) : ∃ q F, (lcell b q ⋆ F) m := by
  framecalc

-- 2f. Concrete list segment opened by a load: a second load of the same node reuses the opened
-- hypothesis without opening `lsegc` again.
def lsegcL : List (BitVec 64) → BitVec 64 → Mem 64 → Prop
  | [], a => fun m => a = 0 ∧ emp m
  | b :: bs, a => fun m => a = b ∧ a ≠ 0 ∧ ∃ q, (cell64 a q ⋆ lsegcL bs q) m

def lsegc (a : BitVec 64) : Mem 64 → Prop := fun m => ∃ bs, lsegcL bs a m

fc_budget 100 in
@[framecalc ←]
theorem lsegc_close (a q : BitVec 64) (ha : a ≠ 0) (m : Mem 64)
    (h : (cell64 a q ⋆ lsegc q) m) : lsegc a m := by
  obtain ⟨bs, h⟩ := sep_ex_r (Q := fun bs => lsegcL bs q) h
  exact ⟨a :: bs, rfl, ha, q, h⟩

fc_budget 280 in
@[framecalc →]
theorem lsegc_open (a : BitVec 64) (ha : a ≠ 0) (m : Mem 64) (h : lsegc a m) :
    ∃ q : BitVec 64, True ∧ (cell64 a q ⋆ lsegc q) m := by
  obtain ⟨bs, h⟩ := h
  match bs, h with
  | [], h => exact absurd h.1 ha
  | _ :: bs, ⟨_, _, q, h⟩ =>
    exact ⟨q, trivial, by rw [sep_comm] at h ⊢; exact sep_imp_l (fun _ h => ⟨bs, h⟩) h⟩

fc_budget 1100 in
theorem lsegc_two_loads_reuse (m : Mem 64) (a : BitVec 64) (ha : a ≠ 0) (R : Mem 64 → Prop)
    (hm : (lsegc a ⋆ R) m) :
    let x1 := m.loadInt a 8
    let x2 := m.loadInt a 8
    x1 = x2 := by
  lstep
  lstep
  simp_all

/-! ## 3. Guard versus `Later`, on `←` rules only -/

opaque boxItem : BitVec 64 → Nat → Mem 64 → Prop

def boxG (a : BitVec 64) (n : Nat) : Mem 64 → Prop := fun m => n ≤ 8 ∧ boxItem a n m
def boxL (a : BitVec 64) (n : Nat) : Mem 64 → Prop := fun m => n ≤ 8 ∧ boxItem a n m

fc_budget 40 in
@[framecalc ←]
theorem boxG_close (a : BitVec 64) (n : Nat) (h : n ≤ 8) (m : Mem 64) (hm : boxItem a n m) :
    boxG a n m := ⟨h, hm⟩

fc_budget 40 in
@[framecalc ←]
theorem boxL_close (a : BitVec 64) (n : Nat) (h : Later (n ≤ 8)) (m : Mem 64) (hm : boxItem a n m) :
    boxL a n m := ⟨h, hm⟩

-- 3a. `n ≤ 8` provable: both fire, no goal is left.
fc_budget 80 in
theorem boxG_provable (m : Mem 64) (a : BitVec 64) (n : Nat) (hn : n ≤ 8)
    (h : boxItem a n m) : boxG a n m := by
  framecalc

fc_budget 80 in
theorem boxL_provable (m : Mem 64) (a : BitVec 64) (n : Nat) (hn : n ≤ 8)
    (h : boxItem a n m) : boxL a n m := by
  framecalc

-- 3b (`Later` half). `n ≤ 8` neither provable nor refutable in the solver: fires and hands
-- `n ≤ 8` back as a residual goal, closed by the test.
fc_budget 110 in
theorem boxL_undecided (m : Mem 64) (a : BitVec 64) (n : Nat) (hn : id n ≤ 8)
    (h : boxItem a n m) : boxL a n m := by
  framecalc
  exact hn

-- 3b (guard half). `n ≤ 8` neither provable nor refutable: `boxG_close` does not fire and
-- `pass3` records the blocking guard condition.
/-- boxG_close on boxG a n: blocked by n ≤ 8 (guard) -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (n : Nat) (hn : id n ≤ 8)
    (h : boxItem a n m) : boxG a n m := by
  framecalc

-- 3c. `n ≤ 8` refutable from the context: neither fires.
/-- framecalc: cannot frame the goal -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (n : Nat) (hn : n = 10)
    (h : boxItem a n m) : boxG a n m := by
  framecalc

/-- framecalc: cannot frame the goal -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (n : Nat) (hn : n = 10)
    (h : boxItem a n m) : boxL a n m := by
  framecalc

-- 3d (`Later` half). Obligation on an unknown (`Later (bs.length = n)`),
-- checked once `bs` is found.
fc_budget 80 in
theorem region_unknown_provable (m : Mem 64) (a : BitVec 64) (n : Nat) (bs : List UInt8)
    (hl : bs.length = n) (h : bytes a bs m) : region a n m := by
  framecalc

opaque buf : BitVec 64 → List UInt8 → Mem 64 → Prop

def tWrapG (a : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  fun m => ∃ bs : List UInt8, bs.length = n ∧ buf a bs m

def tWrapL (a : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  fun m => ∃ bs : List UInt8, bs.length = n ∧ buf a bs m

fc_budget 40 in
@[framecalc ←]
theorem tWrapG_close (a : BitVec 64) (n : Nat) (bs : List UInt8) (hl : bs.length = n)
    (m : Mem 64) (h : buf a bs m) : tWrapG a n m := ⟨bs, hl, h⟩

fc_budget 40 in
@[framecalc ←]
theorem tWrapL_close (a : BitVec 64) (n : Nat) (bs : List UInt8) (hl : Later (bs.length = n))
    (m : Mem 64) (h : buf a bs m) : tWrapL a n m := ⟨bs, hl, h⟩

fc_budget 80 in
theorem wrapL_unknown_provable (m : Mem 64) (a : BitVec 64) (n : Nat) (bs : List UInt8)
    (hl : bs.length = n) (h : buf a bs m) : tWrapL a n m := by
  framecalc

fc_budget 130 in
theorem wrapL_unknown_undecided (m : Mem 64) (a : BitVec 64) (n : Nat) (bs : List UInt8)
    (hl : id bs.length = n) (h : buf a bs m) : tWrapL a n m := by
  framecalc
  exact hl

/-- a coupled side goal is refuted after unification -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (n : Nat) (bs : List UInt8)
    (hl : bs.length = n + 1) (h : buf a bs m) : ∃ F, (tWrapL a n ⋆ F) m := by
  framecalc

-- 3d (guard counterpart). `tWrapG_close` has a guard mentioning `?bs`; `pass3` records it.
/-- guard mentions unknowns -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (n : Nat) (bs : List UInt8)
    (hl : bs.length = n) (h : buf a bs m) : tWrapG a n m := by
  framecalc

-- Livelock regression: `bytes a bs` with an undecided length bound does not carve repeatedly;
-- `bytesSlice` blocks immediately and names the guard.
/-- proc FC.Bytes.bytesSlice on bytes a bs: blocked by 4 + n ≤ bs.length (guard) -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (n : Nat) (bs : List UInt8) (R : Mem 64 → Prop)
    (hl : id bs.length = n + 4) (hfit : bs.length ≤ 2 ^ 64) (h : (bytes a bs ⋆ R) m) :
    ∃ (ys : List UInt8) (F : Mem 64 → Prop), (bytes (a + 4) ys ⋆ F) m ∧ ys.length = n := by
  framecalc

#eval Lean.collectAxioms ``bundle_eq
#eval Lean.collectAxioms ``bundle_unfold
#eval Lean.collectAxioms ``bundle_fold
#eval Lean.collectAxioms ``duo_close
#eval Lean.collectAxioms ``duo_open
#eval Lean.collectAxioms ``duo_unfold
#eval Lean.collectAxioms ``duo_fold
#eval Lean.collectAxioms ``sep_ex_r
#eval Lean.collectAxioms ``lseg_close
#eval Lean.collectAxioms ``lseg_open
#eval Lean.collectAxioms ``lseg_unfold_once
#eval Lean.collectAxioms ``lsegm_close
#eval Lean.collectAxioms ``lsegm_open
#eval Lean.collectAxioms ``lsegm_unfold_twice
#eval Lean.collectAxioms ``lseg_fold
#eval Lean.collectAxioms ``lsegc_close
#eval Lean.collectAxioms ``lsegc_open
#eval Lean.collectAxioms ``lsegc_two_loads_reuse
#eval Lean.collectAxioms ``boxG_close
#eval Lean.collectAxioms ``boxL_close
#eval Lean.collectAxioms ``boxG_provable
#eval Lean.collectAxioms ``boxL_provable
#eval Lean.collectAxioms ``boxL_undecided
#eval Lean.collectAxioms ``region_unknown_provable
#eval Lean.collectAxioms ``tWrapG_close
#eval Lean.collectAxioms ``tWrapL_close
#eval Lean.collectAxioms ``wrapL_unknown_provable
#eval Lean.collectAxioms ``wrapL_unknown_undecided

end FCGuardTest
