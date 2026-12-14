/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax
public import LeanQbe.T.Examples.BRep.Query.Ref.Semantics
public import LeanQbe.T.Examples.BRep.Query.Ref.ValidMap2D
public import LeanQbe.T.Examples.BRep.Query.Spec.ValidMap2DCert
import LeanQbe.T.Examples.BRep.Query.Proofs.ValidMap2DProofs
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Formal Bridge from Discrete `Nat` Order-Key C0 `#validMap2D` Verifier to Continuous `CReal²`
  (`BRep/Query/Proofs/ValidMap2DCertBridge.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `[M4]`-clean, `#assert_std3` on every public theorem)
end-to-end semantic bridge connecting the verified pure-GPR C0 postconditions
(`Vm2dFiberPartitionOk`, `Vm2dCoverAllOk` from `Query/Spec/ValidMap2DCert.lean` and
`Query/Proofs/ValidMap2DCertWp.lean`) directly to continuous `CReal²` `ValidAt2D` invariance
(`Query/Proofs/ValidMap2DProofs.lean`):
1. `vm2dCellToValidMap2DCell`: maps a discrete order-key cell `Vm2dCellModel` through
   strictly monotone rational order-key embeddings `keyU, keyV : Nat → Rat` into
   `ValidMap2DCell`.
2. `vm2d_cover_all_covers_creal2`: lifts `Vm2dFiberPartitionOk` + `Vm2dCoverAllOk` to
   complete continuous `CReal²` coverage of
   `[ofRat (keyU domULo), ofRat (keyU domUHi)) × [ofRat (keyV domVLo), ofRat (keyV domVHi))`.
3. `vm2d_cell_certified` & `vm2d_cell_interior_validAt2D_iff`: lifts single-cell `Vm2dCellOk`
   + `BarrierOk2D` + producer barrier/sample witnesses to exact open-interior truth
   equivalence `ValidAt2D prog u v ↔ c.status = 1`.
4. `vm2d_cover_all_sound_creal2` & `vm2d_cover_all_offgrid_validAt2D`: complete end-to-end
   theorem combining continuous `CReal²` coverage and exact open-interior `ValidAt2D` decision.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Query.Ref
open LeanQbe.T.Examples.BRep.Query.Spec

/-! ## 1. Order-Key Embedding Into `ValidMap2DCell` -/

/-- Lift a discrete `Nat` order-key `Vm2dCellModel` into a rational `ValidMap2DCell` via
monotone coordinate maps `keyU, keyV : Nat → Rat`. -/
@[expose] public def vm2dCellToValidMap2DCell
    (keyU keyV : Nat → Rat) (c : Vm2dCellModel) : ValidMap2DCell :=
  { uLo     := keyU c.uLo
    uHi     := keyU c.uHi
    vLo     := keyV c.vLo
    vHi     := keyV c.vHi
    uSample := keyU c.uSample
    vSample := keyV c.vSample
    valid   := decide (c.status = 1) }

/-! ## 2. Continuous `CReal²` Domain Coverage -/

/-- Continuous 1D `CReal` coverage of `[ofRat (keyU domULo), ofRat (keyU domUHi))` by a
verified `Vm2dFiberPartitionOk` slab partition. -/
public theorem vm2d_fiber_partition_covers_creal
    {fibers : List Vm2dFiberModel} {domULo domUHi : Nat} {keyU : Nat → Rat}
    (hPart : Vm2dFiberPartitionOk fibers domULo domUHi)
    {u : CReal}
    (huLo : CReal.ofRat (keyU domULo) ≤ u) (huHi : u < CReal.ofRat (keyU domUHi)) :
    ∃ (f : Nat) (hf : f < fibers.length),
      CReal.ofRat (keyU (fibers[f]'hf).uLo) ≤ u ∧
      u < CReal.ofRat (keyU (fibers[f]'hf).uHi) := by
  obtain ⟨hPos, _, hFirst, hLast, _, hAdj⟩ := hPart
  suffices h : ∀ (k : Nat) (hk : k < fibers.length),
      u < CReal.ofRat (keyU (fibers[k]'hk).uHi) →
      ∃ (f : Nat) (hf : f < fibers.length),
        CReal.ofRat (keyU (fibers[f]'hf).uLo) ≤ u ∧
        u < CReal.ofRat (keyU (fibers[f]'hf).uHi) by
    have hLastLt : fibers.length - 1 < fibers.length := Nat.sub_lt hPos Nat.zero_lt_one
    exact h (fibers.length - 1) hLastLt (by rw [hLast hPos]; exact huHi)
  intro k
  induction k with
  | zero =>
    intro hk hlt
    exact ⟨0, hk, by rw [hFirst hk]; exact huLo, hlt⟩
  | succ m ih =>
    intro hk hlt
    rcases CReal.le_total (CReal.ofRat (keyU (fibers[m + 1]'hk).uLo)) u with hle | hge
    · exact ⟨m + 1, hk, hle, hlt⟩
    · by_cases heq : u = CReal.ofRat (keyU (fibers[m + 1]'hk).uLo)
      · exact ⟨m + 1, hk, heq ▸ CReal.le_refl _, hlt⟩
      · have hm : m < fibers.length := by omega
        have hltPrev : u < CReal.ofRat (keyU (fibers[m]'hm).uHi) := by
          rw [hAdj m hm hk]; exact ⟨hge, heq⟩
        exact ih hm hltPrev

/-- Continuous 1D `CReal` coverage of `[ofRat (keyV domVLo), ofRat (keyV domVHi))` inside a
given fiber `f < fibers.length` from `Vm2dCoverAllOk`. -/
public theorem vm2d_cover_all_covers_creal_v
    {fibers : List Vm2dFiberModel} {cells : List Vm2dCellModel}
    {domVLo domVHi : Nat} {keyV : Nat → Rat}
    (hCov : Vm2dCoverAllOk fibers cells domVLo domVHi)
    {f : Nat} (hf : f < fibers.length) {v : CReal}
    (hvLo : CReal.ofRat (keyV domVLo) ≤ v) (hvHi : v < CReal.ofRat (keyV domVHi)) :
    ∃ (idx : Nat) (hidx : idx < cells.length),
      (cells[idx]'hidx).fiberIdx = f ∧
      CReal.ofRat (keyV (cells[idx]'hidx).vLo) ≤ v ∧
      v < CReal.ofRat (keyV (cells[idx]'hidx).vHi) := by
  obtain ⟨_, hCPos, _, _, _, hFirst, hLast, hStep⟩ := hCov
  suffices h : ∀ (k : Nat) (hk : k < cells.length),
      (f < (cells[k]'hk).fiberIdx ∨
        ((cells[k]'hk).fiberIdx = f ∧ v < CReal.ofRat (keyV (cells[k]'hk).vHi))) →
      ∃ (idx : Nat) (hidx : idx < cells.length),
        (cells[idx]'hidx).fiberIdx = f ∧
        CReal.ofRat (keyV (cells[idx]'hidx).vLo) ≤ v ∧
        v < CReal.ofRat (keyV (cells[idx]'hidx).vHi) by
    have hLastLt : cells.length - 1 < cells.length := Nat.sub_lt hCPos Nat.zero_lt_one
    obtain ⟨hLF, hLV⟩ := hLast hCPos
    apply h (cells.length - 1) hLastLt
    by_cases hfeq : f = (cells[cells.length - 1]'hLastLt).fiberIdx
    · exact Or.inr ⟨hfeq.symm, by rw [hLV]; exact hvHi⟩
    · exact Or.inl (by omega)
  intro k
  induction k with
  | zero =>
    intro hk hcond
    obtain ⟨hf0, hv0⟩ := hFirst hk
    rcases hcond with hlt | ⟨heq, hvlt⟩
    · omega
    · exact ⟨0, hk, heq, by rw [hv0]; exact hvLo, hvlt⟩
  | succ m ih =>
    intro hk hcond
    have hm : m < cells.length := by omega
    rcases hStep m hm hk with ⟨hSameF, hContV⟩ | ⟨hNextF, hPrevEnd, hCurStart⟩
    · rcases hcond with hlt | ⟨heq, hvlt⟩
      · exact ih hm (Or.inl (by omega))
      · rcases CReal.le_total (CReal.ofRat (keyV (cells[m + 1]'hk).vLo)) v with hle | hge
        · exact ⟨m + 1, hk, heq, hle, hvlt⟩
        · by_cases heqv : v = CReal.ofRat (keyV (cells[m + 1]'hk).vLo)
          · exact ⟨m + 1, hk, heq, heqv ▸ CReal.le_refl _, hvlt⟩
          · exact ih hm (Or.inr ⟨by omega, by rw [← hContV]; exact ⟨hge, heqv⟩⟩)
    · rcases hcond with hlt | ⟨heq, hvlt⟩
      · by_cases hfeq : (cells[m]'hm).fiberIdx = f
        · exact ih hm (Or.inr ⟨hfeq, by rw [hPrevEnd]; exact hvHi⟩)
        · exact ih hm (Or.inl (by omega))
      · exact ⟨m + 1, hk, heq, by rw [hCurStart]; exact hvLo, hvlt⟩

/-- **Continuous `CReal²` Coverage Theorem**: lifting `Vm2dFiberPartitionOk` + `Vm2dCoverAllOk`
through `keyU, keyV : Nat → Rat` covers EVERY continuous point
`(u, v) ∈ [ofRat (keyU domULo), ofRat (keyU domUHi)) × [ofRat (keyV domVLo), ofRat (keyV domVHi))`
by a verified cell `c ∈ cells`. -/
public theorem vm2d_cover_all_covers_creal2
    {fibers : List Vm2dFiberModel} {cells : List Vm2dCellModel}
    {domULo domUHi domVLo domVHi : Nat} {keyU keyV : Nat → Rat}
    (hPart : Vm2dFiberPartitionOk fibers domULo domUHi)
    (hCov : Vm2dCoverAllOk fibers cells domVLo domVHi)
    {u v : CReal}
    (huLo : CReal.ofRat (keyU domULo) ≤ u) (huHi : u < CReal.ofRat (keyU domUHi))
    (hvLo : CReal.ofRat (keyV domVLo) ≤ v) (hvHi : v < CReal.ofRat (keyV domVHi)) :
    ∃ c ∈ cells, Vm2dCellOk c ∧
      CReal.ofRat (keyU c.uLo) ≤ u ∧ u < CReal.ofRat (keyU c.uHi) ∧
      CReal.ofRat (keyV c.vLo) ≤ v ∧ v < CReal.ofRat (keyV c.vHi) := by
  obtain ⟨f, hf, hfuLo, hfuHi⟩ := vm2d_fiber_partition_covers_creal hPart huLo huHi
  obtain ⟨idx, hidx, hcf, hcvLo, hcvHi⟩ := vm2d_cover_all_covers_creal_v hCov hf hvLo hvHi
  let c := cells[idx]'hidx
  have hcMem : c ∈ cells := List.getElem_mem hidx
  have hcOk : Vm2dCellOk c := hCov.2.2.2.1 c hcMem
  obtain ⟨_, hcuLo, hcuHi⟩ := hCov.2.2.2.2.1 c hcMem
  refine ⟨c, hcMem, hcOk, ?_, ?_, hcvLo, hcvHi⟩
  · rw [hcuLo]; simpa [c, hcf] using hfuLo
  · rw [hcuHi]; simpa [c, hcf] using hfuHi

/-! ## 3. Cell Interior Exact `ValidAt2D` Decision & Full End-to-End `CReal²` Bridge -/

/-- Lift single-cell `Vm2dCellOk` + strictly monotone `keyU, keyV` + producer barrier/sample
witnesses to `ValidMap2DCell.Certified`. -/
public theorem vm2d_cell_certified
    {barriers : List BivZPoly} {prog : CReal → CReal → GExpr GTy.denote .set}
    {keyU keyV : Nat → Rat} {c : Vm2dCellModel}
    (hMonoU : ∀ a b : Nat, a < b → keyU a < keyU b)
    (hMonoV : ∀ a b : Nat, a < b → keyV a < keyV b)
    (hCell : Vm2dCellOk c)
    (hFree : c.barriersNonzero = 1 →
      (vm2dCellToValidMap2DCell keyU keyV c).BarrierFreeOpen barriers)
    (hSamp : c.sampleValid = 1 ↔
      ValidAt2D prog (CReal.ofRat (keyU c.uSample)) (CReal.ofRat (keyV c.vSample))) :
    (vm2dCellToValidMap2DCell keyU keyV c).Certified barriers prog := by
  obtain ⟨_, _, huLoS, huSHi, hvLoS, hvSHi, _, hSvEq, hBnz1⟩ := hCell
  refine ⟨⟨hMonoU _ _ huLoS, hMonoU _ _ huSHi, hMonoV _ _ hvLoS, hMonoV _ _ hvSHi⟩,
    hFree hBnz1, ?_⟩
  unfold ValidMap2DCell.SampleCertified vm2dCellToValidMap2DCell
  dsimp only
  rw [decide_eq_true_iff, ← hSvEq]
  exact hSamp

/-- **Cell Interior Exact `ValidAt2D` Decision**: inside any verified cell `c` (`Vm2dCellOk c`),
under `BarrierOk2D`, strictly monotone `keyU, keyV`, and producer barrier/sample witnesses,
every open-interior point `(u, v)` satisfies `ValidAt2D prog u v ↔ c.status = 1`. -/
public theorem vm2d_cell_interior_validAt2D_iff
    {barriers : List BivZPoly} {prog : CReal → CReal → GExpr GTy.denote .set}
    {keyU keyV : Nat → Rat} {c : Vm2dCellModel}
    (hB : BarrierOk2D barriers prog)
    (hMonoU : ∀ a b : Nat, a < b → keyU a < keyU b)
    (hMonoV : ∀ a b : Nat, a < b → keyV a < keyV b)
    (hCell : Vm2dCellOk c)
    (hFree : c.barriersNonzero = 1 →
      (vm2dCellToValidMap2DCell keyU keyV c).BarrierFreeOpen barriers)
    (hSamp : c.sampleValid = 1 ↔
      ValidAt2D prog (CReal.ofRat (keyU c.uSample)) (CReal.ofRat (keyV c.vSample))) :
    ∀ u v : CReal, (vm2dCellToValidMap2DCell keyU keyV c).ContainsOpen u v →
      (ValidAt2D prog u v ↔ c.status = 1) := by
  have hCert := vm2d_cell_certified hMonoU hMonoV hCell hFree hSamp
  intro u v huv
  have hiff := validMap2D_cell_iff_sample barriers prog hB
    (vm2dCellToValidMap2DCell keyU keyV c) hCert u v huv
  dsimp only [vm2dCellToValidMap2DCell] at hiff
  rw [decide_eq_true_iff] at hiff
  exact hiff

/-- **Full End-to-End Discrete-C0-to-Continuous-`CReal²` Bridge (`vm2d_cover_all_sound_creal2`)**:
combines the verified pure-GPR C0 postconditions `Vm2dFiberPartitionOk` + `Vm2dCoverAllOk`
with strictly monotone order-key maps `keyU, keyV`, `BarrierOk2D`, and cell-level producer
witnesses to conclude BOTH:
1. Complete continuous `CReal²` coverage of
   `[ofRat (keyU domULo), ofRat (keyU domUHi)) × [ofRat (keyV domVLo), ofRat (keyV domVHi))`, AND
2. Exact open-interior `ValidAt2D prog u v ↔ c.status = 1` decision for EVERY cell `c ∈ cells`. -/
public theorem vm2d_cover_all_sound_creal2
    {barriers : List BivZPoly} {prog : CReal → CReal → GExpr GTy.denote .set}
    {fibers : List Vm2dFiberModel} {cells : List Vm2dCellModel}
    {domULo domUHi domVLo domVHi : Nat} {keyU keyV : Nat → Rat}
    (hPart : Vm2dFiberPartitionOk fibers domULo domUHi)
    (hCov : Vm2dCoverAllOk fibers cells domVLo domVHi)
    (hMonoU : ∀ a b : Nat, a < b → keyU a < keyU b)
    (hMonoV : ∀ a b : Nat, a < b → keyV a < keyV b)
    (hB : BarrierOk2D barriers prog)
    (hFreeAll : ∀ c ∈ cells, c.barriersNonzero = 1 →
      (vm2dCellToValidMap2DCell keyU keyV c).BarrierFreeOpen barriers)
    (hSampAll : ∀ c ∈ cells, c.sampleValid = 1 ↔
      ValidAt2D prog (CReal.ofRat (keyU c.uSample)) (CReal.ofRat (keyV c.vSample))) :
    (∀ u v : CReal,
      CReal.ofRat (keyU domULo) ≤ u → u < CReal.ofRat (keyU domUHi) →
      CReal.ofRat (keyV domVLo) ≤ v → v < CReal.ofRat (keyV domVHi) →
      ∃ c ∈ cells,
        CReal.ofRat (keyU c.uLo) ≤ u ∧ u < CReal.ofRat (keyU c.uHi) ∧
        CReal.ofRat (keyV c.vLo) ≤ v ∧ v < CReal.ofRat (keyV c.vHi)) ∧
    (∀ c ∈ cells, ∀ u v : CReal,
      (vm2dCellToValidMap2DCell keyU keyV c).ContainsOpen u v →
      (ValidAt2D prog u v ↔ c.status = 1)) := by
  refine ⟨fun u v huLo huHi hvLo hvHi => ?_, fun c hc u v huv => ?_⟩
  · obtain ⟨c, hcMem, _, h1, h2, h3, h4⟩ :=
      vm2d_cover_all_covers_creal2 hPart hCov huLo huHi hvLo hvHi
    exact ⟨c, hcMem, h1, h2, h3, h4⟩
  · exact vm2d_cell_interior_validAt2D_iff hB hMonoU hMonoV
      (hCov.2.2.2.1 c hc) (hFreeAll c hc) (hSampAll c hc) u v huv

/-- **Off-Grid Pointwise Decision Corollary**: every point `(u, v)` in the continuous domain
not lying on any cell lower boundary line falls strictly inside some verified cell `c ∈ cells`
whose `c.status = 1` bit decides `ValidAt2D prog u v` exactly. -/
public theorem vm2d_cover_all_offgrid_validAt2D
    {barriers : List BivZPoly} {prog : CReal → CReal → GExpr GTy.denote .set}
    {fibers : List Vm2dFiberModel} {cells : List Vm2dCellModel}
    {domULo domUHi domVLo domVHi : Nat} {keyU keyV : Nat → Rat}
    (hPart : Vm2dFiberPartitionOk fibers domULo domUHi)
    (hCov : Vm2dCoverAllOk fibers cells domVLo domVHi)
    (hMonoU : ∀ a b : Nat, a < b → keyU a < keyU b)
    (hMonoV : ∀ a b : Nat, a < b → keyV a < keyV b)
    (hB : BarrierOk2D barriers prog)
    (hFreeAll : ∀ c ∈ cells, c.barriersNonzero = 1 →
      (vm2dCellToValidMap2DCell keyU keyV c).BarrierFreeOpen barriers)
    (hSampAll : ∀ c ∈ cells, c.sampleValid = 1 ↔
      ValidAt2D prog (CReal.ofRat (keyU c.uSample)) (CReal.ofRat (keyV c.vSample)))
    {u v : CReal}
    (huLo : CReal.ofRat (keyU domULo) ≤ u) (huHi : u < CReal.ofRat (keyU domUHi))
    (hvLo : CReal.ofRat (keyV domVLo) ≤ v) (hvHi : v < CReal.ofRat (keyV domVHi))
    (hOffGrid : ∀ c ∈ cells, u ≠ CReal.ofRat (keyU c.uLo) ∧ v ≠ CReal.ofRat (keyV c.vLo)) :
    ∃ c ∈ cells,
      (vm2dCellToValidMap2DCell keyU keyV c).ContainsOpen u v ∧
      (ValidAt2D prog u v ↔ c.status = 1) := by
  obtain ⟨hCover, hDecide⟩ :=
    vm2d_cover_all_sound_creal2 hPart hCov hMonoU hMonoV hB hFreeAll hSampAll
  obtain ⟨c, hcMem, hcuLo, hcuHi, hcvLo, hcvHi⟩ := hCover u v huLo huHi hvLo hvHi
  obtain ⟨hNeU, hNeV⟩ := hOffGrid c hcMem
  have hOpen : (vm2dCellToValidMap2DCell keyU keyV c).ContainsOpen u v :=
    ⟨⟨hcuLo, hNeU.symm⟩, hcuHi, ⟨hcvLo, hNeV.symm⟩, hcvHi⟩
  exact ⟨c, hcMem, hOpen, hDecide c hcMem u v hOpen⟩

/-! ## 4. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 vm2d_fiber_partition_covers_creal
#assert_std3 vm2d_cover_all_covers_creal_v
#assert_std3 vm2d_cover_all_covers_creal2
#assert_std3 vm2d_cell_certified
#assert_std3 vm2d_cell_interior_validAt2D_iff
#assert_std3 vm2d_cover_all_sound_creal2
#assert_std3 vm2d_cover_all_offgrid_validAt2D

end LeanQbe.T.Examples.BRep.Query.Proofs
