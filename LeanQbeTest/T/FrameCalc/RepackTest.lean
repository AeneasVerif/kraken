module

import LeanQbeTest.T.FrameCalc.LetStepper
import LeanQbeTest.T.FrameCalc.Budget

/-! # framecalc v2: repack programs on the let-stepper (§8) -/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

/-- A store, then a load that straddles the stored slice and the frame. Without repack the second
frame fails (prototype probe `shallow_16`). -/
theorem store_then_straddling_load (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (v : Int) (hlen : bs.length = 64) (hm : (Eq (bs.At a) ⋆ R) m) :
    let m1 := m.storeInt (a + 14) 4 v
    let x := m1.loadInt (a + 16) 4
    ∃ cur : List UInt8, x = some (Int.ofBytes cur) := by
  lstep
  lstep
  exact ⟨_, by assumption⟩

/-- Two adjacent 8-byte stores, a 4-byte store across their boundary, then 8-byte loads. -/
theorem stores_across_boundary (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (v w u : Int) (hlen : bs.length = 16) (hm : (Eq (bs.At a) ⋆ R) m) :
    let m1 := m.storeInt a 8 v
    let m2 := m1.storeInt (a + 8) 8 w
    let m3 := m2.storeInt (a + 6) 4 u
    let x := m3.loadInt a 8
    let y := m3.loadInt (a + 8) 8
    (∃ c, x = some (Int.ofBytes c)) ∧ ∃ d, y = some (Int.ofBytes d) := by
  lstep
  lstep
  lstep
  lstep
  lstep
  exact ⟨⟨_, by assumption⟩, ⟨_, by assumption⟩⟩

/-- A store of a word's bytes into a `cell64`: repack folds it back into `cell64` (the
`@[framecalc]` equation is its own repack). -/
theorem store_refolds_cell (m : Mem 64) (a w0 w : BitVec 64) (R : Mem 64 → Prop)
    (hm : (cell64 a w0 ⋆ R) m) :
    let m1 := m.storeInt a 8 w.toInt
    (cell64 a w ⋆ R) m1 := by
  lstep
  assumption

/-- Two stores into a hypothesis spelled `Eq (bs.At a) ⋆ R` name the updated buffer and keep its
length fact in context (`omega` closes `pk✝.length = bs.length` from the `hpk` chain alone). -/
theorem two_stores_named_eq_at (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (v w : Int) (hlen : bs.length = 32) (hm : (Eq (bs.At a) ⋆ R) m) :
    let m1 := m.storeInt a 8 v
    let m2 := m1.storeInt (a + 16) 8 w
    ∃ bs' : List UInt8, bs'.length = bs.length ∧ (Eq (bs'.At a) ⋆ R) m2 := by
  lstep
  lstep
  refine ⟨_, ?_, by assumption⟩
  omega

fc_budget 5000 in
/-- A store whose footprint straddles two buffers, followed by a load of the same bytes. -/
theorem straddling_store_then_load (m : Mem 64) (a : BitVec 64) (xs ys : List UInt8)
    (R : Mem 64 → Prop) (v : Int) (hxlen : xs.length = 8) (hylen : ys.length = 8)
    (hm : (bytes a xs ⋆ bytes (a + 8) ys ⋆ R) m) :
    let m1 := m.storeInt (a + 6) 4 v
    let x := m1.loadInt (a + 6) 4
    x = some (Int.ofBytes (Int.toBytes 4 v)) := by
  lstep
  lstep
  assumption

fc_budget 400 in
/-- Storing into a `region` does not refold it, so a subsequent load sees the stored bytes. -/
theorem region_store_then_load (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop) (v : Int)
    (hm : (region a 8 ⋆ R) m) :
    let m1 := m.storeInt a 8 v
    let x := m1.loadInt a 8
    x = some (Int.ofBytes (Int.toBytes 8 v)) := by
  lstep
  lstep
  assumption

fc_budget 400 in
/-- Two loads from a `region` reuse the persisted opening and return the same value. -/
theorem region_two_loads_eq (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (hm : (region a 8 ⋆ R) m) :
    let x1 := m.loadInt a 8
    let x2 := m.loadInt a 8
    x1 = x2 := by
  lstep
  lstep
  simp_all

fc_budget 320 in
/-- Storing into a `region` leaves it opened; `framecalc` folds it back on demand. -/
theorem region_store_then_refold (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop) (v : Int)
    (hm : (region a 8 ⋆ R) m) :
    let m1 := m.storeInt a 8 v
    (region a 8 ⋆ R) m1 := by
  lstep
  framecalc

fc_budget 1000 in
/-- Two loads from a `region` on heap terms matched via `heapEq?` transport reuse the persisted
opening and retire the original hypothesis. -/
theorem region_two_loads_after_heap_eq (m0 : Mem 64) (a b : BitVec 64) (v : Int)
    (R : Mem 64 → Prop)
    (hm : (region b 8 ⋆ R) (m0.storeInt (a + 4 + 4) 8 v)) :
    let x1 := (m0.storeInt (a + 8) 8 v).loadInt b 8
    let x2 := (m0.storeInt (a + 2 + 6) 8 v).loadInt b 8
    x1 = x2 := by
  lstep
  lstep
  simp_all

#eval Lean.collectAxioms ``store_then_straddling_load
#eval Lean.collectAxioms ``stores_across_boundary
#eval Lean.collectAxioms ``store_refolds_cell
#eval Lean.collectAxioms ``two_stores_named_eq_at
#eval Lean.collectAxioms ``straddling_store_then_load
#eval Lean.collectAxioms ``region_store_then_load
#eval Lean.collectAxioms ``region_two_loads_eq
#eval Lean.collectAxioms ``region_store_then_refold
#eval Lean.collectAxioms ``region_two_loads_after_heap_eq
