module

import LeanQbeTest.T.FrameCalc.LetStepper
import LeanQbeTest.T.FrameCalc.Budget

/-!
# framecalc v2: sessions, context extension and hypothesis choice (§12)

* Hypothesis ambiguity is an error; `framecalc using h` / `lstep using h` select one.
* A load returns the carved slice.
* A store updates every hypothesis about the pre-store heap that frames the footprint.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option linter.unusedVariables false

-- Regression (Risk 1): failing `framecalc` without `open scoped LeanQbe.T.FC` emits a hint.
section NoOpenFC

open Std Std.ExtHashMap LeanQbe.T

/-- hint: `open scoped LeanQbe.T.FC` is not active; -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop)
    (h : (bytes a (bs.take 4) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (bytes a (bs.take 8) ⋆ F) m := by
  framecalc

end NoOpenFC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

namespace FCSessionTest

opaque pt : BitVec 64 → Nat → Mem 64 → Prop

-- Two hypotheses frame the goal: an error that names both …
/-- framecalc: several hypotheses frame -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (P Q : Mem 64 → Prop) (h1 : (pt a 1 ⋆ P) m)
    (h2 : (Q ⋆ pt a 1) m) : ∃ F : Mem 64 → Prop, (pt a 1 ⋆ F) m := by
  framecalc

-- … unless the caller selects one.
theorem using_selects (m : Mem 64) (a : BitVec 64) (P Q : Mem 64 → Prop) (h1 : (pt a 1 ⋆ P) m)
    (h2 : (Q ⋆ pt a 1) m) : ∃ F : Mem 64 → Prop, (pt a 1 ⋆ F) m := by
  framecalc using h2

-- Same in `sym =>` mode.
theorem using_selects_grind (m : Mem 64) (a : BitVec 64) (P Q : Mem 64 → Prop) (h1 : (pt a 1 ⋆ P) m)
    (h2 : (Q ⋆ pt a 1) m) : ∃ F : Mem 64 → Prop, (pt a 1 ⋆ F) m := by
  sym => framecalc using h2

-- `using ‹type›` elaborates its synthetic tactic block before matching hypotheses.
theorem using_type_selects (m : Mem 64) (a : BitVec 64) (P Q : Mem 64 → Prop) (h1 : (pt a 1 ⋆ P) m)
    (h2 : (Q ⋆ pt a 1) m) : ∃ F : Mem 64 → Prop, (pt a 1 ⋆ F) m := by
  framecalc using ‹(Q ⋆ pt a 1) m›

theorem using_type_selects_grind (m : Mem 64) (a : BitVec 64) (P Q : Mem 64 → Prop)
    (h1 : (pt a 1 ⋆ P) m) (h2 : (Q ⋆ pt a 1) m) : ∃ F : Mem 64 → Prop, (pt a 1 ⋆ F) m := by
  sym => framecalc using ‹(Q ⋆ pt a 1) m›

-- The load returns the carved slice.
theorem load_reads_slice (m : Mem 64) (a : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop)
    (hlen : bs.length = 16) (hm : (Eq (bs.At a) ⋆ R) m) :
    let x := m.loadInt (a + 4) 4
    ∃ cur : List UInt8, cur.length = 4 ∧ x = some (Int.ofBytes cur) := by
  lstep
  refine ⟨_, ?_, by assumption⟩
  simp only [List.length_take, List.length_drop]; omega

-- A store updates every hypothesis about the pre-store heap that frames its footprint.
theorem store_updates_all (m : Mem 64) (a : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop)
    (v : Int) (hlen : bs.length = 16) (hm1 : (Eq (bs.At a) ⋆ R) m)
    (hm2 : (Eq ((bs.take 8).At a) ⋆ (Eq ((bs.drop 8).At (a + 8)) ⋆ R)) m) :
    let m1 := m.storeInt a 8 v
    (Eq ((Int.toBytes 8 v ++ bs.drop 8).At a) ⋆ R) m1 ∧
      (Eq ((Int.toBytes 8 v).At a) ⋆ (Eq ((bs.drop 8).At (a + 8)) ⋆ R)) m1 := by
  lstep
  subst_vars
  exact ⟨by assumption, by assumption⟩

-- A load with two framing hypotheses needs `using`.
/-- framecalc: several hypotheses frame -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop)
    (hlen : bs.length = 16) (hm1 : (Eq (bs.At a) ⋆ R) m)
    (hm2 : (Eq ((bs.take 8).At a) ⋆ (Eq ((bs.drop 8).At (a + 8)) ⋆ R)) m) :
    let x := m.loadInt a 8
    ∃ cur : List UInt8, x = some (Int.ofBytes cur) := by
  lstep
  exact ⟨_, by assumption⟩

theorem load_using (m : Mem 64) (a : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop)
    (hlen : bs.length = 16) (hm1 : (Eq (bs.At a) ⋆ R) m)
    (hm2 : (Eq ((bs.take 8).At a) ⋆ (Eq ((bs.drop 8).At (a + 8)) ⋆ R)) m) :
    let x := m.loadInt a 8
    ∃ cur : List UInt8, x = some (Int.ofBytes cur) := by
  lstep using hm2
  exact ⟨_, by assumption⟩

-- A store through a containment hypothesis opens and retires it,
-- leaving the transported opened fact.
theorem store_through_contains (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (v : Int) (hlen : bs.length = 16) (hm : m =*> Eq (bs.At a)) :
    let m1 := m.storeInt a 8 v
    ∃ F : Mem 64 → Prop, (Eq ((Int.toBytes 8 v ++ bs.drop 8).At a) ⋆ F) m1 := by
  lstep
  subst_vars
  exact ⟨_, by assumption⟩

-- Regression (Fix 7): solver `memo` and `failed` results survive backtracking across hypotheses
-- and failed atom matches when neither `egoal` nor `lctx` changed.
fc_budget 2500 in
theorem memo_across_backtrack (m : Mem 64) (a x y : BitVec 64)
    (v1 v2 v3 v4 v5 w : Nat) (P1 P2 P3 P4 P5 P6 : Mem 64 → Prop)
    (h1 : (pt (a + x) v1 ⋆ P1) m)
    (h2 : (pt (a + x) v2 ⋆ P2) m)
    (h3 : (pt (a + x) v3 ⋆ P3) m)
    (h4 : (pt (a + x) v4 ⋆ P4) m)
    (h5 : (pt (a + x) v5 ⋆ P5) m)
    (h6 : (pt (y + a) (1 + w) ⋆ P6) m) :
    ∃ F : Mem 64 → Prop, (pt (a + y) (w + 1) ⋆ F) m := by
  framecalc

-- Regression (Fix 8): ground `Nat` relations and `List.length` equalities/inequalities on
-- buffers with E-graph-known lengths are evaluated directly without calling `Meta.Grind.solve`,
-- including instant refutation of mismatched coupled lengths (e.g. `64 = 8`).
fc_budget 2600 in
theorem fast_nat_egraph_carving (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (hlen : bs.length = 64) (hm : (Eq (bs.At a) ⋆ R) m) :
    let m1 := m.storeInt a 8 1
    let x1 := m1.loadInt a 8
    let m2 := m1.storeInt (a + 8) 8 2
    let x2 := m2.loadInt (a + 8) 8
    let m3 := m2.storeInt (a + 16) 8 3
    let x3 := m3.loadInt (a + 16) 8
    let m4 := m3.storeInt (a + 24) 8 4
    let x4 := m4.loadInt (a + 24) 8
    ∃ cur : List UInt8, cur.length = 8 ∧ x4 = some (Int.ofBytes cur) := by
  lstep; lstep; lstep; lstep; lstep; lstep; lstep; lstep
  refine ⟨_, ?_, by assumption⟩
  simp only [List.length_take, List.length_drop]; omega

-- Regression (Fix 9): direct proof builder for exact affine `BitVec` equalities
-- (nested additions, subtractions, E-graph-known `BitVec.ofNat` offsets, aliased bases,
-- and zero-offset simplifications) without calling `Meta.Grind.solve`.
fc_budget 3000 in
theorem fast_bitvec_affine_eq (m : Mem 64) (p q r : BitVec 64) (xs : List UInt8)
    (hlen : xs.length = 8) (hq : q = p + 14) (hr : r = q + 10)
    (h : (pt (p + 8 + 8) 1 ⋆ pt (p + 14 + 2) 2 ⋆ pt (p + 4 + 4 + 4) 3 ⋆
          pt (p + 32 - 8) 4 ⋆ pt (p - 8 + 16) 5 ⋆
          pt (p + BitVec.ofNat 64 xs.length + 4) 6 ⋆
          pt (q + 8) 7 ⋆ pt (q + 14) 8 ⋆ pt (r + 6) 9 ⋆
          pt (p + 0) 10 ⋆ pt (p + 8 - 8) 11 ⋆
          pt (16 + p) 12 ⋆ pt (p + 100 - 40 - 20) 13 ⋆
          pt (q - 6) 14 ⋆ pt (p + BitVec.ofNat 64 (xs.length + 4)) 15 ⋆
          pt (p + 1 + 2 + 3 + 4) 16) m) :
    (pt (p + 16) 1 ⋆ pt (p + 16) 2 ⋆ pt (p + 12) 3 ⋆
     pt (p + 24) 4 ⋆ pt (p + 8) 5 ⋆
     pt (p + 12) 6 ⋆
     pt (p + 22) 7 ⋆ pt (p + 28) 8 ⋆ pt (p + 30) 9 ⋆
     pt p 10 ⋆ pt p 11 ⋆
     pt (p + 16) 12 ⋆ pt (p + 40) 13 ⋆
     pt (p + 8) 14 ⋆ pt (p + 12) 15 ⋆
     pt (p + 10) 16) m := by
  framecalc

-- Regression (Ref 1.2a): heterogeneous `HAppend (List UInt8) (List Nat) (List UInt8)` must not be
-- mistaken for homogeneous `List.append` in `evalListLength?`.
section HeteroAppend

local instance : HAppend (List UInt8) (List Nat) (List UInt8) where
  hAppend xs ys := xs ++ ys.map (fun _ => 0)

fc_budget 400 in
theorem hetero_happend_length (m : Mem 64) (a : BitVec 64) (xs : List UInt8)
    (R : Mem 64 → Prop) (hlen : xs.length = 7)
    (hh : (xs ++ ([1] : List Nat)).length = xs.length + 1)
    (h : (bytes a (xs ++ ([1] : List Nat)) ⋆ R) m) : (region a 8 ⋆ R) m := by
  framecalc

end HeteroAppend

-- Regression (Ref 1.2b): `framecalc.fastProp false` disables fast E-graph Nat/BitVec paths and
-- falls back cleanly to Grind solvers.
set_option framecalc.fastProp false in
fc_budget 2000 in
theorem fastprop_disabled_fallback (m : Mem 64) (a p q : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (hlen : bs.length = 16) (hq : q = p + 4)
    (h : (bytes a bs ⋆ pt (q + 4) 1 ⋆ R) m) :
    let m1 := m.storeInt a 8 1
    ∃ F : Mem 64 → Prop, (pt (p + 8) 1 ⋆ F) m1 := by
  lstep
  framecalc

-- Regression (Ref 1.2c): computed-width `BitVec (4 + 4)` vs `BitVec 8` in `proveArgEq?` does not
-- crash.
opaque pt8 : BitVec 8 → Mem 64 → Prop

fc_budget 400 in
theorem bitvec_computed_width_eq (m : Mem 64) (x : BitVec 8) (y : BitVec (4 + 4))
    (R : Mem 64 → Prop) (hxy : x = y) (h : (pt8 (x + 1) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (pt8 (y + 1) ⋆ F) m := by
  framecalc

-- Regression (Ref 1.4): when both a full-heap hypothesis and a read-only containment hypothesis
-- exist on `m`, a store prefers the full-heap hypothesis instead of duplicating post-store facts.
fc_budget 700 in
theorem store_prefers_full_over_contains (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (v : Int) (hlen : bs.length = 16)
    (hm : (bytes a bs ⋆ R) m) (hc : m =*> bytes a bs) :
    let m1 := m.storeInt a 8 v
    let x := m1.loadInt a 8
    ∃ cur : List UInt8, cur.length = 8 ∧ x = some (Int.ofBytes cur) := by
  lstep
  lstep
  refine ⟨_, ?_, by assumption⟩
  simp only [List.length_take]; omega

-- Regression (Risk 4): tactic-generated binder names (`hx`) are hygienic and inaccessible by name,
-- while user-written `let` names (`x`) remain accessible and `assumption` / `‹...›` work cleanly.
/-- Unknown identifier `hx` -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop)
    (hlen : bs.length = 16) (hm : (Eq (bs.At a) ⋆ R) m) :
    let x := m.loadInt a 8
    x = some (Int.ofBytes (bs.take 8)) := by
  lstep
  exact hx

fc_budget 400 in
theorem hygienic_load_assumption (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (hlen : bs.length = 16) (hm : (Eq (bs.At a) ⋆ R) m) :
    let x := m.loadInt a 8
    x = some (Int.ofBytes (bs.take 8)) := by
  lstep
  exact ‹x = some (Int.ofBytes (bs.take 8))›

#eval Lean.collectAxioms ``using_selects
#eval Lean.collectAxioms ``using_selects_grind
#eval Lean.collectAxioms ``using_type_selects
#eval Lean.collectAxioms ``using_type_selects_grind
#eval Lean.collectAxioms ``load_reads_slice
#eval Lean.collectAxioms ``store_updates_all
#eval Lean.collectAxioms ``load_using
#eval Lean.collectAxioms ``store_through_contains
#eval Lean.collectAxioms ``memo_across_backtrack
#eval Lean.collectAxioms ``fast_nat_egraph_carving
#eval Lean.collectAxioms ``fast_bitvec_affine_eq
#eval Lean.collectAxioms ``hetero_happend_length
#eval Lean.collectAxioms ``fastprop_disabled_fallback
#eval Lean.collectAxioms ``bitvec_computed_width_eq
#eval Lean.collectAxioms ``store_prefers_full_over_contains
#eval Lean.collectAxioms ``hygienic_load_assumption

-- Record-view projection congruence (`R2` / `CfgEq`) and `ExtraFrame` congruence tests.
section ViewAndExtraFrameTests

structure TestRec where
  ptr1 : BitVec 64
  ptr2 : BitVec 64
  imm  : BitVec 64
  mut1 : BitVec 64
  mut2 : BitVec 64

def TestRec.set_mut1 (r : TestRec) (v : BitVec 64) : TestRec := { r with mut1 := v }
def TestRec.set_mut2 (r : TestRec) (v : BitVec 64) : TestRec := { r with mut2 := v }

structure TestRecView where
  ptr1 : BitVec 64
  ptr2 : BitVec 64
  imm  : BitVec 64

@[reducible] def TestRec.view (r : TestRec) : TestRecView := ⟨r.ptr1, r.ptr2, r.imm⟩
abbrev TestRec.ViewEq (r r' : TestRec) : Prop := r'.view = r.view

structure TestFrameRel (r r' : TestRec) : Prop where
  view : r.ViewEq r'
  mut2Eq : r'.mut2 = r.mut2

fc_budget 1200 in
theorem test_view_proj_congr (m : Mem 64) (r1 r2 r3 : TestRec) (v1 v2 : BitVec 64)
    (R : Mem 64 → Prop)
    (h12 : TestFrameRel r1 r2)
    (h23 : r2.ViewEq (r3.set_mut1 v1))
    (hm : (pt ((r1.set_mut1 v1).set_mut2 v2).ptr1 1 ⋆ pt r1.mut2 2 ⋆ R) m) :
    (pt r3.ptr1 1 ⋆ pt r2.mut2 2 ⋆ R) m := by
  framecalc

fc_budget 1200 in
theorem test_extra_frame_congr (m : Mem 64) (hp : BitVec 64) (r1 r2 : TestRec) (v1 : BitVec 64)
    (F : BitVec 64 → TestRec → Mem 64 → Prop) (R : Mem 64 → Prop)
    (h12 : TestFrameRel r1 r2)
    (hF : ∀ hp a b, TestFrameRel a b → F hp a = F hp b)
    (hm : (pt r1.ptr1 1 ⋆ F hp (r1.set_mut1 v1) ⋆ R) m) :
    (pt r2.ptr1 1 ⋆ F hp r2 ⋆ R) m := by
  framecalc

fc_budget 1200 in
theorem test_solvePredEq_extra_frame (hp : BitVec 64) (r1 r2 : TestRec) (v1 : BitVec 64)
    (F : BitVec 64 → TestRec → Mem 64 → Prop) (R : Mem 64 → Prop)
    (h12 : r1.ViewEq r2)
    (hF : ∀ hp a b, a.ViewEq b → F hp a = F hp b) :
    (pt r1.ptr1 1 ⋆ F hp r1 ⋆ R) = (pt r2.ptr1 1 ⋆ F hp (r2.set_mut1 v1) ⋆ R) := by
  framecalc

#guard_msgs (substring := true) in
example (m : Mem 64) (hp : BitVec 64) (r1 r2 : TestRec)
    (F : BitVec 64 → TestRec → Mem 64 → Prop) (R : Mem 64 → Prop)
    (hF : ∀ hp a b, a.ViewEq b → F hp a = F hp b)
    (hm : (F hp r1 ⋆ R) m) : (F hp r2 ⋆ R) m := by
  fail_if_success framecalc
  exact hm

#eval Lean.collectAxioms ``test_view_proj_congr
#eval Lean.collectAxioms ``test_extra_frame_congr
#eval Lean.collectAxioms ``test_solvePredEq_extra_frame

def updTestRec (r : TestRec) (v1 v2 : BitVec 64) : TestRec :=
  (r.set_mut1 v1).set_mut2 v2

-- Regression: non-reducible `let`-bound updater preserves immutable pointer equality and
-- aligns under `framecalc.canonAddr true` (`AddrCanon` base alignment + `ringEq?`).
fc_budget 800 in
theorem test_let_nonreducible_rec_frame (m : Mem 64) (r0 : TestRec) (v1 v2 : BitVec 64)
    (R : Mem 64 → Prop)
    (hm : (pt r0.ptr1 1 ⋆ R) m) :
    let r1 := updTestRec r0 v1 v2
    (pt r1.ptr1 1 ⋆ R) m := by
  intro r1
  framecalc

set_option framecalc.canonAddr true in
fc_budget 1000 in
theorem test_let_nonreducible_rec_canonAddr (m : Mem 64) (r0 : TestRec) (v1 v2 : BitVec 64)
    (xs : List (BitVec 64)) (R : Mem 64 → Prop) (hlen : 2 < xs.length)
    (hm : (array64 r0.ptr1 xs ⋆ R) m) :
    let r1 := updTestRec r0 v1 v2
    ∃ (v : BitVec 64) (F : Mem 64 → Prop),
      (cell64 (r1.ptr1 + 8#64) v ⋆ F) m := by
  intro r1
  framecalc

#eval Lean.collectAxioms ``test_let_nonreducible_rec_frame
#eval Lean.collectAxioms ``test_let_nonreducible_rec_canonAddr

end ViewAndExtraFrameTests

section RankHypsTests

-- Contrast with unannotated `framecalc`: with `framecalc.rankHyps true`, the
-- already-carved `hm2` strictly beats `hm1` (fewer steps & higher exact affinity)
-- without needing `using hm2`.
/-- framecalc: several hypotheses frame -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop)
    (hlen : bs.length = 16) (hm1 : (Eq (bs.At a) ⋆ R) m)
    (hm2 : (Eq ((bs.take 8).At a) ⋆ (Eq ((bs.drop 8).At (a + 8)) ⋆ R)) m) :
    ∃ F : Mem 64 → Prop, (Eq ((bs.take 8).At a) ⋆ F) m := by
  framecalc

set_option framecalc.rankHyps true in
theorem rankHyps_prefers_already_carved_slice (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (hlen : bs.length = 16) (hm1 : (Eq (bs.At a) ⋆ R) m)
    (hm2 : (Eq ((bs.take 8).At a) ⋆ (Eq ((bs.drop 8).At (a + 8)) ⋆ R)) m) :
    ∃ F : Mem 64 → Prop, (Eq ((bs.take 8).At a) ⋆ F) m := by
  framecalc

-- Avoids over-absorbing concrete target-like atoms into the existential frame.
set_option framecalc.rankHyps true in
theorem rankHyps_prefers_no_overabsorb (m : Mem 64) (a : BitVec 64) (P Q : Mem 64 → Prop)
    (h1 : (pt a 1 ⋆ pt a 2 ⋆ P) m) (h2 : (pt a 1 ⋆ Q) m) :
    ∃ F : Mem 64 → Prop, (pt a 1 ⋆ F) m := by
  framecalc

-- Among multiple framing hypotheses, the direct exact-atom hit (`h2`) strictly beats
-- a hypothesis needing rewriting (`h1`) under `framecalc.rankHyps true`, while default
-- `false` preserves the legacy multi-hypothesis ambiguity error.
/-- framecalc: several hypotheses frame -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (x : Nat) (P Q : Mem 64 → Prop)
    (hx : x = 1) (h1 : (pt a x ⋆ Q) m) (h2 : (pt a 1 ⋆ P) m) :
    ∃ F : Mem 64 → Prop, (pt a 1 ⋆ F) m := by
  framecalc

set_option framecalc.rankHyps true in
theorem rankHyps_prefers_direct_hit (m : Mem 64) (a : BitVec 64) (x : Nat) (P Q : Mem 64 → Prop)
    (hx : x = 1) (h1 : (pt a x ⋆ Q) m) (h2 : (pt a 1 ⋆ P) m) :
    ∃ F : Mem 64 → Prop, (pt a 1 ⋆ F) m := by
  framecalc

-- Disjunctive / tie check: symmetric equal-scoring hypotheses STILL report
-- "several hypotheses frame" even when `framecalc.rankHyps` is `true`.
/-- framecalc: several hypotheses frame -/
#guard_msgs (substring := true) in
set_option framecalc.rankHyps true in
example (m : Mem 64) (a : BitVec 64) (P Q : Mem 64 → Prop) (h1 : (pt a 1 ⋆ P) m)
    (h2 : (Q ⋆ pt a 1) m) : ∃ F : Mem 64 → Prop, (pt a 1 ⋆ F) m := by
  framecalc

#eval Lean.collectAxioms ``rankHyps_prefers_already_carved_slice
#eval Lean.collectAxioms ``rankHyps_prefers_no_overabsorb
#eval Lean.collectAxioms ``rankHyps_prefers_direct_hit

end RankHypsTests

end FCSessionTest
