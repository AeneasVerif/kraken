module

import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbeTest.T.FrameCalc.Budget

set_option autoImplicit false
set_option framecalc.check true

/-!
# framecalc v2: merging (`Bytes.bytesMerge`, `region_close` as a `←` rule)

Adjacent pieces (buffers, cells unfolded to buffers) frame one existential target buffer; a
`region` target is a buffer of the right length; a zero-length target is `emp`. Lengths and
offsets are decided by the session solver through the `[grind hom]` length rules.
-/

namespace FCMergeTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

-- 1. two adjacent buffers into one existential buffer
theorem merge_1 (a : BitVec 64) (xs ys : List UInt8) (hx : xs.length = 4) (hy : ys.length = 4)
    (R : Mem 64 → Prop) (m : Mem 64) (h : (bytes a xs ⋆ bytes (a + 4) ys ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 8 ∧ (bytes a bs ⋆ R) m := by
  framecalc

-- 2. two cells into one buffer (Critbit G1)
theorem merge_2 (a v w : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (h : (cell64 a v ⋆ cell64 (a + 8) w ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 16 ∧ (bytes a bs ⋆ R) m := by
  framecalc

-- 3. a region target from a buffer (StackAlloc B / Critbit G3)
theorem merge_3 (t : BitVec 64) (bs : List UInt8) (hl : bs.length = 4)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes t bs ⋆ R) m) : (region t 4 ⋆ R) m := by
  framecalc

-- 4. a region target from three cells (onesize Free precondition)
theorem merge_4 (a u v w : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (h : (cell64 a u ⋆ cell64 (a + 8) v ⋆ cell64 (a + 16) w ⋆ R) m) :
    (region a 24 ⋆ R) m := by
  framecalc

-- 5. an empty buffer from nothing
theorem merge_5 (a : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (h : R m) :
    ∃ bs : List UInt8, bs.length = 0 ∧ (bytes a bs ⋆ R) m := by
  framecalc

-- 6. cell decoding from a buffer (Critbit G2 / StackAlloc 5)
fc_budget 250 in
theorem cell_decode_from_buffer (a : BitVec 64) (bs : List UInt8) (hl : bs.length = 8)
    (R : Mem 64 → Prop) (m : Mem 64) (h : (bytes a bs ⋆ R) m) :
    ∃ w : BitVec 64, (cell64 a w ⋆ R) m := by
  framecalc

-- 7. cell with a known value goes through the equation
fc_budget 120 in
theorem cell_known_value (a v : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a (Int.toBytes 8 v.toInt) ⋆ R) m) : (cell64 a v ⋆ R) m := by
  framecalc

-- 8. three cells from a fresh region (node after malloc)
fc_budget 1300 in
theorem three_cells_from_region (p : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (h : (region p 24 ⋆ R) m) :
    ∃ u v w : BitVec 64, (cell64 p u ⋆ cell64 (p + 8) v ⋆ cell64 (p + 16) w ⋆ R) m := by
  framecalc

def pairCell (a x y : BitVec 64) : Mem 64 → Prop :=
  cell64 a x ⋆ cell64 (a + 8) y

@[local framecalc] theorem pairCell_eq (a x y : BitVec 64) :
    pairCell a x y = (cell64 a x ⋆ cell64 (a + 8) y) := rfl

-- 9. bundled cells from a fresh region (pass 3 unfolds bundle whose parts come from ← rules)
fc_budget 500 in
theorem bundle_from_region (a : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (h : (region a 16 ⋆ R) m) :
    ∃ x y F, (pairCell a x y ⋆ F) m := by
  framecalc

-- 10. guard against adding `.bwd` edges to `pass2`: `exact ⟨_, by framecalc⟩` creates a caller
-- metavariable `?F` before `framecalc`. If `pass2` opened `region p 8` eagerly via
-- `region → bytes → region`, `?F` would contain the opened witness and fail rule 4. With `.bwd`
-- edges in `pass3` only, `region q 8` folds from `bytes q bs` directly and `region p 8` stays
-- unopened in `?F`.
fc_budget 360 in
theorem region_not_opened_before_bwd (p q : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hl : bs.length = 8)
    (h : (region p 8 ⋆ bytes q bs ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (region q 8 ⋆ F) m := by
  exact ⟨_, by framecalc⟩

-- 11. straddling target across two buffers (constant offsets)
fc_budget 4500 in
theorem merge_straddle_2 (a : BitVec 64) (xs ys : List UInt8)
    (hx : xs.length = 8) (hy : ys.length = 8)
    (R : Mem 64 → Prop) (m : Mem 64) (h : (bytes a xs ⋆ bytes (a + 8) ys ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 4 ∧ (bytes (a + 6) bs ⋆ F) m := by
  framecalc

-- 12. straddling target spanning three buffers
fc_budget 15000 in
theorem merge_straddle_3 (a : BitVec 64) (xs ys zs : List UInt8)
    (hx : xs.length = 8) (hy : ys.length = 4) (hz : zs.length = 8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + 8) ys ⋆ bytes (a + 12) zs ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 10 ∧ (bytes (a + 6) bs ⋆ F) m := by
  framecalc

-- 13. straddling target with symbolic split point
fc_budget 10500 in
theorem merge_straddle_symbolic (a : BitVec 64) (xs ys : List UInt8) (k len : Nat)
    (hk : k < xs.length) (hstraddle : xs.length < k + len)
    (hbound : k + len ≤ xs.length + ys.length)
    (hx : xs.length ≤ 2 ^ 64) (hy : ys.length ≤ 2 ^ 64) (hlen : len ≤ 2 ^ 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop),
      bs.length = len ∧ (bytes (a + BitVec.ofNat 64 k) bs ⋆ F) m := by
  framecalc

-- 14. negative: non-adjacent buffers (1-byte gap) fail to merge
/-- error: framecalc: no hypothesis frames -/
#guard_msgs (substring := true) in
example (a : BitVec 64) (xs ys : List UInt8) (hx : xs.length = 8) (hy : ys.length = 8)
    (R : Mem 64 → Prop) (m : Mem 64) (h : (bytes a xs ⋆ bytes (a + 9) ys ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 4 ∧ (bytes (a + 6) bs ⋆ F) m := by
  framecalc

-- 15. frameless goal leaving a zero-length buffer passes (`bytes_len0`)
fc_budget 120 in
theorem frameless_len0_leftover (a q : BitVec 64) (xs w : List UInt8)
    (hw : w.length = 0) (m : Mem 64) (h : (bytes a xs ⋆ bytes q w) m) :
    bytes a xs m := by
  framecalc

-- 16. negative: frameless goal leaving a buffer not provably empty fails with leftover report
/-- the goal has no frame, but these source atoms are left over: -/
#guard_msgs (substring := true) in
example (a q : BitVec 64) (xs w : List UInt8) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes q w) m) :
    bytes a xs m := by
  framecalc

-- 17. pass3 `.bwd` selects the rule whose premise heads are producible from `src`
opaque srcA : BitVec 64 → Mem 64 → Prop
opaque srcB : BitVec 64 → Mem 64 → Prop

def targetAB (a : BitVec 64) (m : Mem 64) : Prop :=
  srcA a m ∨ srcB a m

@[local framecalc ←] theorem targetAB_from_A (a : BitVec 64) :
    ∀ m, srcA a m → targetAB a m :=
  fun _ h => Or.inl h

@[local framecalc ←] theorem targetAB_from_B (a : BitVec 64) :
    ∀ m, srcB a m → targetAB a m :=
  fun _ h => Or.inr h

fc_budget 120 in
theorem bwd_selects_producible_from_B (a : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (h : (srcB a ⋆ R) m) : ∃ F, (targetAB a ⋆ F) m := by
  framecalc

fc_budget 120 in
theorem bwd_selects_producible_from_A (a : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (h : (srcA a ⋆ R) m) : ∃ F, (targetAB a ⋆ F) m := by
  framecalc

-- 18. Regression (Risk 2): `pass3` tries `←` rules before `=` rules regardless of registration
-- order, so a decoder registered after an equation still fires.
def decCell (a v : BitVec 64) : Mem 64 → Prop :=
  bytes a (Int.toBytes 8 v.toInt)

@[local framecalc] theorem decCell_eq (a v : BitVec 64) :
    decCell a v = bytes a (Int.toBytes 8 v.toInt) := rfl

@[local framecalc ←] theorem decCell_of_bytes (a : BitVec 64) (bs : List UInt8)
    (hl : Later (bs.length = 8)) (m : Mem 64) (h : bytes a bs m) :
    decCell a (BitVec.ofInt 64 (Int.ofBytes bs)) m := by
  show bytes a (Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt) m
  rw [toBytes_ofInt_ofBytes 64 8 rfl hl]; exact h

fc_budget 350 in
theorem bwd_before_eqn_order_independent (a : BitVec 64) (bs : List UInt8) (hl : bs.length = 8)
    (R : Mem 64 → Prop) (m : Mem 64) (h : (bytes a bs ⋆ R) m) :
    ∃ v F, (decCell a v ⋆ F) m := by
  framecalc

-- 19. Regression (Risk 3): `xs.length ≤ 2 ^ 64` in `bytesSlice` becomes a residual obligation
-- when undecided by Grind, rather than blocking the slice.
fc_budget 1500 in
theorem bytes_slice_fit_residual (a : BitVec 64) (xs : List UInt8) (n : Nat)
    (hx : 16 ≤ xs.length) (hn : n ≤ 1000) (hbound : xs.length ≤ n * n)
    (R : Mem 64 → Prop) (m : Mem 64) (h : (bytes a xs ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 8 ∧ (bytes (a + 4) bs ⋆ F) m := by
  framecalc
  have h1 : n * n ≤ 1000 * 1000 := Nat.mul_le_mul hn hn
  omega

#eval Lean.collectAxioms ``merge_1
#eval Lean.collectAxioms ``merge_2
#eval Lean.collectAxioms ``merge_3
#eval Lean.collectAxioms ``merge_4
#eval Lean.collectAxioms ``merge_5
#eval Lean.collectAxioms ``cell_decode_from_buffer
#eval Lean.collectAxioms ``cell_known_value
#eval Lean.collectAxioms ``three_cells_from_region
#eval Lean.collectAxioms ``bundle_from_region
#eval Lean.collectAxioms ``region_not_opened_before_bwd
#eval Lean.collectAxioms ``merge_straddle_2
#eval Lean.collectAxioms ``merge_straddle_3
#eval Lean.collectAxioms ``merge_straddle_symbolic
#eval Lean.collectAxioms ``frameless_len0_leftover
#eval Lean.collectAxioms ``bwd_selects_producible_from_B
#eval Lean.collectAxioms ``bwd_selects_producible_from_A
#eval Lean.collectAxioms ``bwd_before_eqn_order_independent
#eval Lean.collectAxioms ``bytes_slice_fit_residual

end FCMergeTest
