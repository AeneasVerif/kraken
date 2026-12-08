/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Cec.Ref.Miter
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.StepMiter
import LeanQbe.T.Examples.Cec.Seq.Compose
import LeanQbe.T.Examples.Cec.Seq.TernaryLogic
import LeanQbe.T.Examples.Cec.Seq.TernaryX
import LeanQbe.T.Native.Std3Guard

/-!
# Unit Tests & Axiom Audits for Dual-Rail Ternary-X Sequential CEC (`Cec.Seq.TernaryX`)

Exercises:
1. Exact dual-rail AIG compilation (`aigCompileDualRail_ok`) masking `X` via `false && X = false`.
2. Don't-care case-arm specification (`caseSpec : TernaryCircuit` with reset and clock enable)
   refined by TWO different concrete 2-valued implementations (`implZero` and `implOne`) via
   dual-rail AIG step-miters and `dualRail_stepMiter_implies_ternaryRefines`.
3. Genuine definite-value mismatch (`implBuggy`) caught by a 2-valued miter counterexample via
   `dualRail_cex_implies_notRefines` and `dualRail_outCex_implies_notTraceRefines`.
4. Hierarchical composition (`ternaryRefines_compose`) of a 2-module `TriHierSystem` with
   acyclic port dependencies and don't-care propagation.
5. Kernel-checked multi-cycle trace witnesses and `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecSeqTernaryXTest

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq

section

private theorem fin1_eq (j : Fin 1) : j = 0 := by
  rcases j with ⟨_ | _, hj⟩
  · rfl
  · omega

/-! ## 1. Dual-Rail AIG Compilation (`aigCompileDualRail_ok`) -/

/-- Small AIG with `A = 2` atoms (`1 ↦ a`, `2 ↦ b`): node 3 (`lit 6`) computes `a && b`. -/
abbrev smallAndAig : Aig where
  A := 2
  nodes := #[(2, 4)]

theorem smallAndAig_wf : smallAndAig.Wf := by
  intro i hi
  change i < 1 at hi
  match i with
  | 0 => decide +revert
  | _ + 1 => omega

/-- Dual-rail base AIG with `A = 4` atoms: `(1, 2)` for `a`, `(3, 4)` for `b`. -/
abbrev smallDrBase : Aig where
  A := 4
  nodes := #[]

theorem smallDrBase_wf : smallDrBase.Wf := by
  intro i hi; simp at hi

def smallAtomMap : Nat → UInt32 × UInt32
  | 1 => (2, 4)
  | 2 => (6, 8)
  | _ => (0, 1)

theorem smallAndAig_dualRail_correct (ρ : Nat → Bool) :
    let res := aigCompileDualRail smallAndAig smallDrBase smallAtomMap
    (evalDrPair res.1 ρ (res.2.getD 3 (0, 1))).decode =
      aigEvalNodeTri smallAndAig
        (fun k => (evalDrPair smallDrBase ρ (smallAtomMap k)).decode) 3 := by
  have h := aigCompileDualRail_ok smallAndAig smallDrBase smallAndAig_wf smallDrBase_wf
    smallAtomMap (fun k hk1 hk2 => by
      match k with
      | 0 => omega
      | 1 => simp [smallAtomMap]
      | 2 => simp [smallAtomMap]
      | _ + 3 => simp at hk2)
    (by decide)
  exact h.2.2.2.2 ρ 3 (by decide)

theorem smallAndAig_masks_x :
    let ρ : Nat → Bool := fun k => match k with
      | 1 => false
      | 2 => true   -- a = (false, true) = .false
      | 3 => true
      | 4 => false  -- b = (true, false) = .x
      | _ => false
    let res := aigCompileDualRail smallAndAig smallDrBase smallAtomMap
    (evalDrPair res.1 ρ (res.2.getD 3 (0, 1))).decode = .false := by
  intro ρ res
  rw [smallAndAig_dualRail_correct ρ]
  change aigEvalNodeTri smallAndAig
      (fun k => (evalDrPair smallDrBase ρ (smallAtomMap k)).decode) (smallAndAig.A + 1 + 0) =
    .false
  rw [aigEvalNodeTri_gate smallAndAig_wf _ (by decide)]
  simp [smallAndAig, aigEvalLitTri, aigEvalNodeTri_atom, evalDrPair, smallAtomMap, smallDrBase,
    Aig.evalLit, Aig.evalNode_atom, DualRail.decode, triAnd, ρ]

/-! ## 2. Don't-Care Case-Arm Circuit Refined by Two Concrete Implementations -/

/-- Specification circuit with `nIn = 3` (`0 ↦ op0`, `1 ↦ op1`, `2 ↦ rst`), `nOut = 1`,
`nReg = 1`, `nX = 1` (`xSrc 0 = .x`).
When `op0 && op1 = true` (case `11`), both `nextLogic` and `outLogic` produce `X`.
Otherwise `nextLogic = triNot (st 0)` (toggle when `op0 = false`) or `triAnd op0 (!st)`
and `outLogic = st 0`. Reset clears `st` to `.false`. -/
abbrev caseSpec : TernaryCircuit where
  nIn := 3
  nOut := 1
  nReg := 1
  nX := 1
  assume := fun inp _ => inp 0 ≠ .x ∧ inp 1 ≠ .x ∧ inp 2 ≠ .x
  rstFn := fun inp _ => inp 2
  rstVal := fun _ => .false
  nextLogic := fun inp st xSrc _ =>
    let op0 := inp 0
    let op1 := inp 1
    let isDC := triAnd op0 op1
    triMux isDC (xSrc 0) (triXor (st 0) op0)
  outLogic := fun inp st xSrc _ =>
    let isDC := triAnd (inp 0) (inp 1)
    triMux isDC (xSrc 0) (st 0)

/-- Concrete implementation A: resolves the `op = 11` don't-care arm to `false`. -/
abbrev implZero : SeqCircuit where
  nIn := 3
  nOut := 1
  nReg := 1
  nextState := fun inp st _ =>
    if inp 2 then false
    else if inp 0 && inp 1 then false
    else st 0 ^^ inp 0
  outFn := fun inp st _ =>
    if inp 0 && inp 1 then false else st 0

/-- Concrete implementation B: resolves the `op = 11` don't-care arm to `true` on `nextState`
and `!st 0` on `outFn`. -/
abbrev implOne : SeqCircuit where
  nIn := 3
  nOut := 1
  nReg := 1
  nextState := fun inp st _ =>
    if inp 2 then false
    else if inp 0 && inp 1 then true
    else st 0 ^^ inp 0
  outFn := fun inp st _ =>
    if inp 0 && inp 1 then !(st 0) else st 0

/-- Shared dual-rail 1-step AIG for `caseSpec` vs `implZero`/`implOne`.
Atoms (`A = 7`):
- `1`: `op0` (`inp 0`, definite)
- `2`: `op1` (`inp 1`, definite)
- `3`: `rst` (`inp 2`, definite)
- `4`: `stS_val` (spec register val)
- `5`: `stS_def` (spec register def)
- `6`: `stI` (impl register)
- `7`: free `x` val bit (`xDef = 0`)
Notice the `def_spec` for both `out` and `next` when `rst = false` is
`!(op0 && op1) && stS_def`. And when `rst = true`, `next` is definite `false`
(`nextDef = !( !rst && !outDef )`).
We construct the exact guarded compare-point AIG directly (`29` gate nodes, `8 .. 36`). -/
abbrev caseMiterAig : Aig where
  A := 7
  nodes := #[
    (2, 4),    -- node 8 (lit 16): isDC = op0 && op1; !isDC = lit 17
    (17, 10),  -- node 9 (lit 18): outDef = !isDC && stS_def
    (8, 12),   -- node 10 (lit 20): stS_val && stI
    (9, 13),   -- node 11 (lit 22): !stS_val && !stI
    (21, 23),  -- node 12 (lit 24): !(stS_val && stI) && !(!stS_val && !stI) = stS_val ^^ stI
    (10, 24),  -- node 13 (lit 26): stS_def && (stS_val ^^ stI); guard = !(lit 26) = lit 27
    (27, 18),  -- node 14 (lit 28): effOutDef = guard && outDef
    -- stS_val ^^ op0 = !(!(stS_val && !op0) && !(!stS_val && op0)):
    (8, 3),    -- node 15 (lit 30): stS_val && !op0
    (9, 2),    -- node 16 (lit 32): !stS_val && op0
    (31, 33),  -- node 17 (lit 34): !(lit 30) && !(lit 32); specXor = lit 35
    -- rst-gated next: !rst && specXor = AND(7, 35):
    (7, 35),   -- node 18 (lit 36): specNextVal (when !isDC)
    -- nextDef = !(!rst && !(outDef)) = !(AND(7, lit 19)) -> lit 39:
    (7, 19),   -- node 19 (lit 38): !rst && !outDef; nextDef = lit 39
    -- implZero next = !rst && (!isDC && (stI ^^ op0)):
    (12, 3),   -- node 20 (lit 40): stI && !op0
    (13, 2),   -- node 21 (lit 42): !stI && op0
    (41, 43),  -- node 22 (lit 44): !(lit 40) && !(lit 42); implXor = lit 45
    (17, 45),  -- node 23 (lit 46): !isDC && implXor
    (7, 46),   -- node 24 (lit 48): implZeroNext
    -- implOne next = !rst && (isDC || implXor) = AND(7, !(AND(17, 44))):
    (17, 44),  -- node 25 (lit 50): !isDC && !implXor; or = lit 51
    (7, 51),   -- node 26 (lit 52): implOneNext
    -- implZero out = !isDC && stI:
    (17, 12),  -- node 27 (lit 54): implZeroOut
    -- implOne out = (isDC && !stI) || (!isDC && stI):
    (16, 13),  -- node 28 (lit 56): isDC && !stI
    (55, 57),  -- node 29 (lit 58): !(lit 54) && !(lit 56); implOneOut = lit 59
    -- Guarded compare points:
    -- out pair for implZero: (AND(28, 8), AND(28, 54))
    (28, 8),   -- node 30 (lit 60)
    (28, 54),  -- node 31 (lit 62)
    -- next pair for implZero: (AND(27, 39), AND(27, 39)) -> effNextGuard = AND(27, 39)
    (27, 39),  -- node 32 (lit 64): effNextGuard
    (64, 36),  -- node 33 (lit 66): effNextGuard && specNextVal
    (64, 48),  -- node 34 (lit 68): effNextGuard && implZeroNext
    -- out pair for implOne: (AND(28, 8), AND(28, 59))
    (28, 59),  -- node 35 (lit 70)
    -- next pair for implOne: (AND(64, 36), AND(64, 52))
    (64, 52)   -- node 36 (lit 72)
  ]

theorem caseMiterAig_wf : caseMiterAig.Wf := by
  intro i hi
  change i < 29 at hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 => decide +revert
  | _ + 29 => omega

private theorem caseMiterAig_eval_atom (ρ : Nat → Bool) {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 7) :
    caseMiterAig.evalNode ρ k = ρ k :=
  Aig.evalNode_atom caseMiterAig ρ hk1 hk2

private theorem caseMiterAig_eval_gate (ρ : Nat → Bool) {i : Nat} (hi : i < 29) :
    caseMiterAig.evalNode ρ (8 + i) =
      (caseMiterAig.evalLit ρ caseMiterAig.nodes[i].1 &&
       caseMiterAig.evalLit ρ caseMiterAig.nodes[i].2) :=
  Aig.evalNode_gate caseMiterAig_wf ρ hi

private theorem caseMiterAig_eval_all (ρ : Nat → Bool) :
    (caseMiterAig.evalLit ρ 60 = caseMiterAig.evalLit ρ 62) ∧
    (caseMiterAig.evalLit ρ 66 = caseMiterAig.evalLit ρ 68) ∧
    (caseMiterAig.evalLit ρ 60 = caseMiterAig.evalLit ρ 70) ∧
    (caseMiterAig.evalLit ρ 66 = caseMiterAig.evalLit ρ 72) ∧
    (caseMiterAig.evalLit ρ 27 = (!(ρ 5 && (ρ 4 != ρ 6)))) ∧
    (caseMiterAig.evalLit ρ 18 = (!(ρ 1 && ρ 2) && ρ 5)) ∧
    (caseMiterAig.evalLit ρ 39 = (!(!ρ 3 && !(!(ρ 1 && ρ 2) && ρ 5)))) ∧
    (caseMiterAig.evalLit ρ 36 = (!ρ 3 && (ρ 4 != ρ 1))) ∧
    (caseMiterAig.evalLit ρ 48 = (!ρ 3 && (!(ρ 1 && ρ 2) && (ρ 6 != ρ 1)))) ∧
    (caseMiterAig.evalLit ρ 52 = (!ρ 3 && ((ρ 1 && ρ 2) || (ρ 6 != ρ 1)))) ∧
    (caseMiterAig.evalLit ρ 54 = (!(ρ 1 && ρ 2) && ρ 6)) ∧
    (caseMiterAig.evalLit ρ 59 =
      ((ρ 1 && ρ 2 && !ρ 6) || (!(ρ 1 && ρ 2) && ρ 6))) := by
  have ha1 : caseMiterAig.evalNode ρ 1 = ρ 1 := caseMiterAig_eval_atom ρ (by omega) (by omega)
  have ha2 : caseMiterAig.evalNode ρ 2 = ρ 2 := caseMiterAig_eval_atom ρ (by omega) (by omega)
  have ha3 : caseMiterAig.evalNode ρ 3 = ρ 3 := caseMiterAig_eval_atom ρ (by omega) (by omega)
  have ha4 : caseMiterAig.evalNode ρ 4 = ρ 4 := caseMiterAig_eval_atom ρ (by omega) (by omega)
  have ha5 : caseMiterAig.evalNode ρ 5 = ρ 5 := caseMiterAig_eval_atom ρ (by omega) (by omega)
  have ha6 : caseMiterAig.evalNode ρ 6 = ρ 6 := caseMiterAig_eval_atom ρ (by omega) (by omega)
  have hg : ∀ i : Fin 29, caseMiterAig.evalNode ρ (8 + i.val) =
      (caseMiterAig.evalLit ρ caseMiterAig.nodes[i.val].1 &&
       caseMiterAig.evalLit ρ caseMiterAig.nodes[i.val].2) :=
    fun i => caseMiterAig_eval_gate ρ i.isLt
  have n8 : caseMiterAig.evalNode ρ 8 = (ρ 1 && ρ 2) := by
    simpa [Aig.evalLit, ha1, ha2] using hg ⟨0, by decide⟩
  have n9 : caseMiterAig.evalNode ρ 9 = (!(ρ 1 && ρ 2) && ρ 5) := by
    simpa [Aig.evalLit, n8, ha5] using hg ⟨1, by decide⟩
  have n10 : caseMiterAig.evalNode ρ 10 = (ρ 4 && ρ 6) := by
    simpa [Aig.evalLit, ha4, ha6] using hg ⟨2, by decide⟩
  have n11 : caseMiterAig.evalNode ρ 11 = (!ρ 4 && !ρ 6) := by
    simpa [Aig.evalLit, ha4, ha6] using hg ⟨3, by decide⟩
  have n12 : caseMiterAig.evalNode ρ 12 = (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6)) := by
    simpa [Aig.evalLit, n10, n11] using hg ⟨4, by decide⟩
  have n13 : caseMiterAig.evalNode ρ 13 =
      (ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) := by
    simpa [Aig.evalLit, ha5, n12] using hg ⟨5, by decide⟩
  have n14 : caseMiterAig.evalNode ρ 14 =
      (!(ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) && (!(ρ 1 && ρ 2) && ρ 5)) := by
    simpa [Aig.evalLit, n13, n9] using hg ⟨6, by decide⟩
  have n15 : caseMiterAig.evalNode ρ 15 = (ρ 4 && !ρ 1) := by
    simpa [Aig.evalLit, ha4, ha1] using hg ⟨7, by decide⟩
  have n16 : caseMiterAig.evalNode ρ 16 = (!ρ 4 && ρ 1) := by
    simpa [Aig.evalLit, ha4, ha1] using hg ⟨8, by decide⟩
  have n17 : caseMiterAig.evalNode ρ 17 = (!(ρ 4 && !ρ 1) && !(!ρ 4 && ρ 1)) := by
    simpa [Aig.evalLit, n15, n16] using hg ⟨9, by decide⟩
  have n18 : caseMiterAig.evalNode ρ 18 =
      (!ρ 3 && !(!(ρ 4 && !ρ 1) && !(!ρ 4 && ρ 1))) := by
    simpa [Aig.evalLit, ha3, n17] using hg ⟨10, by decide⟩
  have n19 : caseMiterAig.evalNode ρ 19 = (!ρ 3 && !(!(ρ 1 && ρ 2) && ρ 5)) := by
    simpa [Aig.evalLit, ha3, n9] using hg ⟨11, by decide⟩
  have n20 : caseMiterAig.evalNode ρ 20 = (ρ 6 && !ρ 1) := by
    simpa [Aig.evalLit, ha6, ha1] using hg ⟨12, by decide⟩
  have n21 : caseMiterAig.evalNode ρ 21 = (!ρ 6 && ρ 1) := by
    simpa [Aig.evalLit, ha6, ha1] using hg ⟨13, by decide⟩
  have n22 : caseMiterAig.evalNode ρ 22 = (!(ρ 6 && !ρ 1) && !(!ρ 6 && ρ 1)) := by
    simpa [Aig.evalLit, n20, n21] using hg ⟨14, by decide⟩
  have n23 : caseMiterAig.evalNode ρ 23 =
      (!(ρ 1 && ρ 2) && !(!(ρ 6 && !ρ 1) && !(!ρ 6 && ρ 1))) := by
    simpa [Aig.evalLit, n8, n22] using hg ⟨15, by decide⟩
  have n24 : caseMiterAig.evalNode ρ 24 =
      (!ρ 3 && (!(ρ 1 && ρ 2) && !(!(ρ 6 && !ρ 1) && !(!ρ 6 && ρ 1)))) := by
    simpa [Aig.evalLit, ha3, n23] using hg ⟨16, by decide⟩
  have n25 : caseMiterAig.evalNode ρ 25 =
      (!(ρ 1 && ρ 2) && (!(ρ 6 && !ρ 1) && !(!ρ 6 && ρ 1))) := by
    simpa [Aig.evalLit, n8, n22] using hg ⟨17, by decide⟩
  have n26 : caseMiterAig.evalNode ρ 26 =
      (!ρ 3 && !(!(ρ 1 && ρ 2) && (!(ρ 6 && !ρ 1) && !(!ρ 6 && ρ 1)))) := by
    simpa [Aig.evalLit, ha3, n25] using hg ⟨18, by decide⟩
  have n27 : caseMiterAig.evalNode ρ 27 = (!(ρ 1 && ρ 2) && ρ 6) := by
    simpa [Aig.evalLit, n8, ha6] using hg ⟨19, by decide⟩
  have n28 : caseMiterAig.evalNode ρ 28 = ((ρ 1 && ρ 2) && !ρ 6) := by
    simpa [Aig.evalLit, n8, ha6] using hg ⟨20, by decide⟩
  have n29 : caseMiterAig.evalNode ρ 29 =
      (!(!(ρ 1 && ρ 2) && ρ 6) && !((ρ 1 && ρ 2) && !ρ 6)) := by
    simpa [Aig.evalLit, n27, n28] using hg ⟨21, by decide⟩
  have n30 : caseMiterAig.evalNode ρ 30 =
      ((!(ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) &&
        (!(ρ 1 && ρ 2) && ρ 5)) && ρ 4) := by
    simpa [Aig.evalLit, n14, ha4] using hg ⟨22, by decide⟩
  have n31 : caseMiterAig.evalNode ρ 31 =
      ((!(ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) &&
        (!(ρ 1 && ρ 2) && ρ 5)) && (!(ρ 1 && ρ 2) && ρ 6)) := by
    simpa [Aig.evalLit, n14, n27] using hg ⟨23, by decide⟩
  have n32 : caseMiterAig.evalNode ρ 32 =
      (!(ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) &&
        !(!ρ 3 && !(!(ρ 1 && ρ 2) && ρ 5))) := by
    simpa [Aig.evalLit, n13, n19] using hg ⟨24, by decide⟩
  have n33 : caseMiterAig.evalNode ρ 33 =
      ((!(ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) &&
        !(!ρ 3 && !(!(ρ 1 && ρ 2) && ρ 5))) &&
        (!ρ 3 && !(!(ρ 4 && !ρ 1) && !(!ρ 4 && ρ 1)))) := by
    simpa [Aig.evalLit, n32, n18] using hg ⟨25, by decide⟩
  have n34 : caseMiterAig.evalNode ρ 34 =
      ((!(ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) &&
        !(!ρ 3 && !(!(ρ 1 && ρ 2) && ρ 5))) &&
        (!ρ 3 && (!(ρ 1 && ρ 2) && !(!(ρ 6 && !ρ 1) && !(!ρ 6 && ρ 1))))) := by
    simpa [Aig.evalLit, n32, n24] using hg ⟨26, by decide⟩
  have n35 : caseMiterAig.evalNode ρ 35 =
      ((!(ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) &&
        (!(ρ 1 && ρ 2) && ρ 5)) &&
        !(!(!(ρ 1 && ρ 2) && ρ 6) && !((ρ 1 && ρ 2) && !ρ 6))) := by
    simpa [Aig.evalLit, n14, n29] using hg ⟨27, by decide⟩
  have n36 : caseMiterAig.evalNode ρ 36 =
      ((!(ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) &&
        !(!ρ 3 && !(!(ρ 1 && ρ 2) && ρ 5))) &&
        (!ρ 3 && !(!(ρ 1 && ρ 2) && (!(ρ 6 && !ρ 1) && !(!ρ 6 && ρ 1))))) := by
    simpa [Aig.evalLit, n32, n26] using hg ⟨28, by decide⟩
  simp [Aig.evalLit, n9, n13, n18, n19, n24, n26, n27, n29, n30, n31, n33, n34, n35, n36]
  cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> cases ρ 4 <;> cases ρ 5 <;> cases ρ 6 <;> decide

abbrev miterZero : CecMiter := ⟨caseMiterAig, [(60, 62), (66, 68)]⟩
abbrev miterOne : CecMiter := ⟨caseMiterAig, [(60, 70), (66, 72)]⟩

theorem miterZero_equiv : MiterEquiv miterZero := by
  intro ρ p hp
  have h := caseMiterAig_eval_all ρ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h.1
  · exact h.2.1

theorem miterOne_equiv : MiterEquiv miterOne := by
  intro ρ p hp
  have h := caseMiterAig_eval_all ρ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h.2.2.1
  · exact h.2.2.2.1

private def caseEncodeEnv (_inpS : TriBits 3) (inpI : Bits 3)
    (sS : TriBits 1) (sI : Bits 1) (k : Nat) : Bool :=
  match k with
  | 1 => inpI 0
  | 2 => inpI 1
  | 3 => inpI 2
  | 4 => (DualRail.encode (sS 0)).val
  | 5 => (DualRail.encode (sS 0)).defBit
  | 6 => sI 0
  | _ => false

private theorem caseSpec_eval_props (inpS : TriBits 3) (inpI : Bits 3)
    (sS : TriBits 1) (sI : Bits 1)
    (hInR : VecRefines inpS (Bits.cast rfl inpI))
    (hAS : caseSpec.assume inpS sS)
    (hR : (RegCorr.id 1).TriRel sS sI) :
    let ρ := caseEncodeEnv inpS inpI sS sI
    caseMiterAig.evalLit ρ 27 = true ∧
    (evalDrPair caseMiterAig ρ (8, 18)).decode = caseSpec.outFn inpS sS 0 ∧
    (evalDrPair caseMiterAig ρ (36, 39)).decode = caseSpec.nextState inpS sS 0 := by
  have h := caseMiterAig_eval_all (caseEncodeEnv inpS inpI sS sI)
  have ha4 : caseMiterAig.evalLit (caseEncodeEnv inpS inpI sS sI) 8 =
      (DualRail.encode (sS 0)).val := by
    simp [Aig.evalLit]
    rw [caseMiterAig_eval_atom (caseEncodeEnv inpS inpI sS sI) (by omega) (by omega)]
    rfl
  have hi0 : inpS 0 = Tri.ofBool (inpI 0) := by
    have hr := hInR 0
    cases hx : inpS 0 <;> simp_all [Refines]
  have hi1 : inpS 1 = Tri.ofBool (inpI 1) := by
    have hr := hInR 1
    cases hx : inpS 1 <;> simp_all [Refines]
  have hi2 : inpS 2 = Tri.ofBool (inpI 2) := by
    have hr := hInR 2
    cases hx : inpS 2 <;> simp_all [Refines]
  have hS0 := hR 0
  simp only [RegCorr.id] at hS0
  dsimp only [evalDrPair]
  rw [ha4, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1]
  simp only [caseEncodeEnv]
  cases hs0 : sS 0 with
  | false =>
    have hsi : sI 0 = false := by simp_all [Refines]
    cases hb0 : inpI 0 <;> cases hb1 : inpI 1 <;> cases hb2 : inpI 2 <;>
      simp [hi0, hi1, hi2, hb0, hb1, hb2, hs0, hsi, TernaryCircuit.outFn,
        TernaryCircuit.nextState, TriBits.allX, triAnd, triXor, triMux]
  | true =>
    have hsi : sI 0 = true := by simp_all [Refines]
    cases hb0 : inpI 0 <;> cases hb1 : inpI 1 <;> cases hb2 : inpI 2 <;>
      simp [hi0, hi1, hi2, hb0, hb1, hb2, hs0, hsi, TernaryCircuit.outFn,
        TernaryCircuit.nextState, TriBits.allX, triAnd, triXor, triMux]
  | x =>
    cases hb0 : inpI 0 <;> cases hb1 : inpI 1 <;> cases hb2 : inpI 2 <;> cases hsi : sI 0 <;>
      simp [hi0, hi1, hi2, hb0, hb1, hb2, hs0, TernaryCircuit.outFn,
        TernaryCircuit.nextState, TriBits.allX, triAnd, triXor, triMux]

/-- Build `DualRailAigStepMiter` for `caseSpec` vs `implZero` on `miterZero`. -/
def caseStepMiterZero : DualRailAigStepMiter caseSpec implZero rfl rfl (RegCorr.id 1)
    (fun _ _ => True) miterZero where
  origWf := caseMiterAig_wf
  guardLit := 27
  specOutValLits := fun _ => 8
  specOutDefLits := fun _ => 18
  implOutLits := fun _ => 54
  specNextValLits := fun _ => 36
  specNextDefLits := fun _ => 39
  implNextLits := fun _ => 48
  invNextLit := 1
  encodeEnv := caseEncodeEnv
  guard_ok := fun inpS inpI sS sI hInR hAS _ hR _ =>
    (caseSpec_eval_props inpS inpI sS sI hInR hAS hR).1
  specOut_ok := fun inpS inpI sS sI j hInR hAS _ hR _ => by
    have hj := fin1_eq j; subst hj
    exact (caseSpec_eval_props inpS inpI sS sI hInR hAS hR).2.1
  implOut_ok := fun inpS inpI sS sI j _ _ _ _ _ => by
    have hj := fin1_eq j; subst hj
    have h := caseMiterAig_eval_all (caseEncodeEnv inpS inpI sS sI)
    dsimp only [miterZero]
    rw [h.2.2.2.2.2.2.2.2.2.2.1]
    cases hb0 : inpI 0 <;> cases hb1 : inpI 1 <;> cases hsi : sI 0 <;>
      simp [caseEncodeEnv, hb0, hb1, hsi]
  specNext_ok := fun inpS inpI sS sI i hInR hAS _ hR _ => by
    have hi := fin1_eq i; subst hi
    exact (caseSpec_eval_props inpS inpI sS sI hInR hAS hR).2.2
  implNext_ok := fun inpS inpI sS sI i _ _ _ _ _ => by
    have hi := fin1_eq i; subst hi
    have h := caseMiterAig_eval_all (caseEncodeEnv inpS inpI sS sI)
    dsimp only [miterZero]
    rw [h.2.2.2.2.2.2.2.2.1]
    cases hb0 : inpI 0 <;> cases hb1 : inpI 1 <;> cases hb2 : inpI 2 <;> cases hsi : sI 0 <;>
      simp [caseEncodeEnv, hb0, hb1, hb2, hsi]
  invNext_ok := fun _ _ _ _ _ _ _ _ _ _ => trivial
  out_pairs := fun j => by
    have hj := fin1_eq j; subst hj
    exact MiterChecksDefPair.andGuard 28 6 (by decide) rfl (by decide)
      (MiterChecksPair.guarded 22 23 60 62 (by decide) (by decide) rfl rfl
        (by decide) (by decide) (by simp))
  reg_pairs := fun i => by
    have hi := fin1_eq i; subst hi
    exact MiterChecksDefPair.andGuard 64 24 (by decide) rfl (by decide)
      (MiterChecksPair.guarded 25 26 66 68 (by decide) (by decide) rfl rfl
        (by decide) (by decide) (by simp))
  inv_pair := MiterChecksPair.refl rfl

/-- Build `DualRailAigStepMiter` for `caseSpec` vs `implOne` on `miterOne`. -/
def caseStepMiterOne : DualRailAigStepMiter caseSpec implOne rfl rfl (RegCorr.id 1)
    (fun _ _ => True) miterOne where
  origWf := caseMiterAig_wf
  guardLit := 27
  specOutValLits := fun _ => 8
  specOutDefLits := fun _ => 18
  implOutLits := fun _ => 59
  specNextValLits := fun _ => 36
  specNextDefLits := fun _ => 39
  implNextLits := fun _ => 52
  invNextLit := 1
  encodeEnv := caseEncodeEnv
  guard_ok := fun inpS inpI sS sI hInR hAS _ hR _ =>
    (caseSpec_eval_props inpS inpI sS sI hInR hAS hR).1
  specOut_ok := fun inpS inpI sS sI j hInR hAS _ hR _ => by
    have hj := fin1_eq j; subst hj
    exact (caseSpec_eval_props inpS inpI sS sI hInR hAS hR).2.1
  implOut_ok := fun inpS inpI sS sI j _ _ _ _ _ => by
    have hj := fin1_eq j; subst hj
    have h := caseMiterAig_eval_all (caseEncodeEnv inpS inpI sS sI)
    dsimp only [miterOne]
    rw [h.2.2.2.2.2.2.2.2.2.2.2]
    cases hb0 : inpI 0 <;> cases hb1 : inpI 1 <;> cases hsi : sI 0 <;>
      simp [caseEncodeEnv, hb0, hb1, hsi]
  specNext_ok := fun inpS inpI sS sI i hInR hAS _ hR _ => by
    have hi := fin1_eq i; subst hi
    exact (caseSpec_eval_props inpS inpI sS sI hInR hAS hR).2.2
  implNext_ok := fun inpS inpI sS sI i _ _ _ _ _ => by
    have hi := fin1_eq i; subst hi
    have h := caseMiterAig_eval_all (caseEncodeEnv inpS inpI sS sI)
    dsimp only [miterOne]
    rw [h.2.2.2.2.2.2.2.2.2.1]
    cases hb0 : inpI 0 <;> cases hb1 : inpI 1 <;> cases hb2 : inpI 2 <;> cases hsi : sI 0 <;>
      simp [caseEncodeEnv, hb0, hb1, hb2, hsi]
  invNext_ok := fun _ _ _ _ _ _ _ _ _ _ => trivial
  out_pairs := fun j => by
    have hj := fin1_eq j; subst hj
    exact MiterChecksDefPair.andGuard 28 6 (by decide) rfl (by decide)
      (MiterChecksPair.guarded 22 27 60 70 (by decide) (by decide) rfl rfl
        (by decide) (by decide) (by simp))
  reg_pairs := fun i => by
    have hi := fin1_eq i; subst hi
    exact MiterChecksDefPair.andGuard 64 24 (by decide) rfl (by decide)
      (MiterChecksPair.guarded 25 28 66 72 (by decide) (by decide) rfl rfl
        (by decide) (by decide) (by simp))
  inv_pair := MiterChecksPair.refl rfl

/-- End-to-end proof that `implZero` refines `caseSpec` on all traces. -/
theorem caseSpec_refined_by_implZero :
    TernaryTraceRefines caseSpec implZero rfl rfl
      (fun sS sI => (RegCorr.id 1).TriRel sS sI ∧ True) :=
  dualRail_stepMiter_implies_ternaryRefines (spec := caseSpec) (impl := implZero)
    (RegCorr.id 1) (fun _ _ => True) caseStepMiterZero miterZero_equiv

/-- End-to-end proof that `implOne` (with different don't-care resolution) also refines
`caseSpec` on all traces. -/
theorem caseSpec_refined_by_implOne :
    TernaryTraceRefines caseSpec implOne rfl rfl
      (fun sS sI => (RegCorr.id 1).TriRel sS sI ∧ True) :=
  dualRail_stepMiter_implies_ternaryRefines (spec := caseSpec) (impl := implOne)
    (RegCorr.id 1) (fun _ _ => True) caseStepMiterOne miterOne_equiv

/-- Non-vacuous multi-cycle witness: on a trace exercising reset (`t=0`), toggle (`t=1`),
don't-care (`t=2`, propagating `X` into `st` at `t=3` where `implZero` outputs `false` and
`implOne` outputs `true`), and re-synchronization via reset (`t=3` -> `t=4`), both
implementations refine `caseSpec` at every cycle. -/
abbrev caseTestTr : Nat → Bits 3
  | 0 => fun i => i.val == 2               -- rst=1, op=00 -> st becomes false
  | 1 => fun i => i.val == 0               -- op=10 (toggle), rst=0 -> st becomes true
  | 2 => fun i => i.val == 0 || i.val == 1 -- op=11 (don't-care!) -> nextState is X
  | _ => fun i => i.val == 2               -- t=3: out shows st (0 vs 1); rst=1 -> t=4 is 0

theorem case_trace_zero_values :
    (List.range 5).map (fun t => (runTrace implZero (Bits.zero 1) caseTestTr t).2 0) =
      [false, false, false, false, false] := by
  decide

theorem case_trace_one_values :
    (List.range 5).map (fun t => (runTrace implOne (Bits.zero 1) caseTestTr t).2 0) =
      [false, false, false, true, false] := by
  decide

theorem case_trace_refines_both (t : Nat) :
    VecRefines (caseSpec.runTrace (TriBits.zero 1) (fun k => TriBits.ofBits (caseTestTr k)) t).2
      (runTrace implZero (Bits.zero 1) caseTestTr t).2 ∧
    VecRefines (caseSpec.runTrace (TriBits.zero 1) (fun k => TriBits.ofBits (caseTestTr k)) t).2
      (runTrace implOne (Bits.zero 1) caseTestTr t).2 := by
  have h0 : (RegCorr.id 1).TriRel (TriBits.zero 1) (Bits.zero 1) := by
    intro i; simp [RegCorr.id, TriBits.zero, Bits.zero]
  have hAss : ∀ k, caseSpec.assume (TriBits.ofBits (caseTestTr k))
      (caseSpec.stateAt (TriBits.zero 1) (fun j => TriBits.ofBits (caseTestTr j)) k) := by
    intro k; exact ⟨by simp [TriBits.ofBits], by simp [TriBits.ofBits], by simp [TriBits.ofBits]⟩
  refine ⟨?_, ?_⟩
  · exact ternaryTraceRefines_twoValuedInputs caseSpec_refined_by_implZero trivial trivial
      ⟨h0, trivial⟩ caseTestTr hAss (fun _ => trivial) t
  · exact ternaryTraceRefines_twoValuedInputs caseSpec_refined_by_implOne trivial trivial
      ⟨h0, trivial⟩ caseTestTr hAss (fun _ => trivial) t

/-! ## 3. Genuine Definite-Value Mismatch Rejected by Counterexample -/

/-- Buggy implementation: flips the output on definite `op = 00` (`out = !st` instead of `st`). -/
abbrev implBuggy : SeqCircuit where
  nIn := 3
  nOut := 1
  nReg := 1
  nextState := implZero.nextState
  outFn := fun inp st _ => if inp 0 && inp 1 then false else !(st 0)

/-- Counterexample miter AIG comparing `caseSpec` against `implBuggy` on `out` and `next`
(using the first 25 nodes from `caseMiterAig` plus `implBuggy`'s inverted output). -/
abbrev buggyMiterAig : Aig where
  A := 7
  nodes := #[
    (2, 4),    -- node 8 (lit 16): isDC = op0 && op1; !isDC = lit 17
    (17, 10),  -- node 9 (lit 18): outDef = !isDC && stS_def
    (8, 12),   -- node 10 (lit 20): stS_val && stI
    (9, 13),   -- node 11 (lit 22): !stS_val && !stI
    (21, 23),  -- node 12 (lit 24): stS_val ^^ stI
    (10, 24),  -- node 13 (lit 26): stS_def && (stS_val ^^ stI); guard = lit 27
    (27, 18),  -- node 14 (lit 28): effOutDef = guard && outDef
    (8, 3),    -- node 15 (lit 30)
    (9, 2),    -- node 16 (lit 32)
    (31, 33),  -- node 17 (lit 34): specXor = lit 35
    (7, 35),   -- node 18 (lit 36): specNextVal
    (7, 19),   -- node 19 (lit 38): nextDef = lit 39
    (12, 3),   -- node 20 (lit 40)
    (13, 2),   -- node 21 (lit 42)
    (41, 43),  -- node 22 (lit 44): implXor = lit 45
    (17, 45),  -- node 23 (lit 46)
    (7, 46),   -- node 24 (lit 48): implBuggyNext
    (17, 13),  -- node 25 (lit 50): implBuggyOut = !isDC && !stI
    -- compare points:
    (28, 8),   -- node 26 (lit 52): effOutDef && stS_val
    (28, 50),  -- node 27 (lit 54): effOutDef && implBuggyOut
    (27, 39),  -- node 28 (lit 56): effNextGuard
    (56, 36),  -- node 29 (lit 58): effNextGuard && specNextVal
    (56, 48)   -- node 30 (lit 60): effNextGuard && implBuggyNext
  ]

abbrev miterBuggy : CecMiter := ⟨buggyMiterAig, [(52, 54), (58, 60)]⟩

theorem buggyMiterAig_wf : buggyMiterAig.Wf := by
  intro i hi
  change i < 23 at hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 => decide +revert
  | _ + 23 => omega

private theorem buggyMiterAig_eval_all (ρ : Nat → Bool) :
    (buggyMiterAig.evalLit ρ 27 = (!(ρ 5 && (ρ 4 != ρ 6)))) ∧
    (buggyMiterAig.evalLit ρ 18 = (!(ρ 1 && ρ 2) && ρ 5)) ∧
    (buggyMiterAig.evalLit ρ 39 = (!(!ρ 3 && !(!(ρ 1 && ρ 2) && ρ 5)))) ∧
    (buggyMiterAig.evalLit ρ 36 = (!ρ 3 && (ρ 4 != ρ 1))) ∧
    (buggyMiterAig.evalLit ρ 48 = (!ρ 3 && (!(ρ 1 && ρ 2) && (ρ 6 != ρ 1)))) ∧
    (buggyMiterAig.evalLit ρ 50 = (!(ρ 1 && ρ 2) && !ρ 6)) ∧
    (buggyMiterAig.evalLit ρ 28 = ((!(ρ 5 && (ρ 4 != ρ 6))) && (!(ρ 1 && ρ 2) && ρ 5))) ∧
    (buggyMiterAig.evalLit ρ 56 =
      ((!(ρ 5 && (ρ 4 != ρ 6))) && (!(!ρ 3 && !(!(ρ 1 && ρ 2) && ρ 5))))) ∧
    (buggyMiterAig.evalLit ρ 52 = (buggyMiterAig.evalLit ρ 28 && ρ 4)) ∧
    (buggyMiterAig.evalLit ρ 54 = (buggyMiterAig.evalLit ρ 28 && buggyMiterAig.evalLit ρ 50)) ∧
    (buggyMiterAig.evalLit ρ 58 = (buggyMiterAig.evalLit ρ 56 && buggyMiterAig.evalLit ρ 36)) ∧
    (buggyMiterAig.evalLit ρ 60 = (buggyMiterAig.evalLit ρ 56 && buggyMiterAig.evalLit ρ 48)) := by
  have ha1 : buggyMiterAig.evalNode ρ 1 = ρ 1 :=
    Aig.evalNode_atom buggyMiterAig ρ (by omega) (by decide)
  have ha2 : buggyMiterAig.evalNode ρ 2 = ρ 2 :=
    Aig.evalNode_atom buggyMiterAig ρ (by omega) (by decide)
  have ha3 : buggyMiterAig.evalNode ρ 3 = ρ 3 :=
    Aig.evalNode_atom buggyMiterAig ρ (by omega) (by decide)
  have ha4 : buggyMiterAig.evalNode ρ 4 = ρ 4 :=
    Aig.evalNode_atom buggyMiterAig ρ (by omega) (by decide)
  have ha5 : buggyMiterAig.evalNode ρ 5 = ρ 5 :=
    Aig.evalNode_atom buggyMiterAig ρ (by omega) (by decide)
  have ha6 : buggyMiterAig.evalNode ρ 6 = ρ 6 :=
    Aig.evalNode_atom buggyMiterAig ρ (by omega) (by decide)
  have hg : ∀ i : Fin 23, buggyMiterAig.evalNode ρ (8 + i.val) =
      (buggyMiterAig.evalLit ρ buggyMiterAig.nodes[i.val].1 &&
       buggyMiterAig.evalLit ρ buggyMiterAig.nodes[i.val].2) :=
    fun i => Aig.evalNode_gate buggyMiterAig_wf ρ i.isLt
  have n8 : buggyMiterAig.evalNode ρ 8 = (ρ 1 && ρ 2) := by
    simpa [Aig.evalLit, ha1, ha2] using hg ⟨0, by decide⟩
  have n9 : buggyMiterAig.evalNode ρ 9 = (!(ρ 1 && ρ 2) && ρ 5) := by
    simpa [Aig.evalLit, n8, ha5] using hg ⟨1, by decide⟩
  have n10 : buggyMiterAig.evalNode ρ 10 = (ρ 4 && ρ 6) := by
    simpa [Aig.evalLit, ha4, ha6] using hg ⟨2, by decide⟩
  have n11 : buggyMiterAig.evalNode ρ 11 = (!ρ 4 && !ρ 6) := by
    simpa [Aig.evalLit, ha4, ha6] using hg ⟨3, by decide⟩
  have n12 : buggyMiterAig.evalNode ρ 12 = (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6)) := by
    simpa [Aig.evalLit, n10, n11] using hg ⟨4, by decide⟩
  have n13 : buggyMiterAig.evalNode ρ 13 =
      (ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) := by
    simpa [Aig.evalLit, ha5, n12] using hg ⟨5, by decide⟩
  have n14 : buggyMiterAig.evalNode ρ 14 =
      (!(ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) && (!(ρ 1 && ρ 2) && ρ 5)) := by
    simpa [Aig.evalLit, n13, n9] using hg ⟨6, by decide⟩
  have n15 : buggyMiterAig.evalNode ρ 15 = (ρ 4 && !ρ 1) := by
    simpa [Aig.evalLit, ha4, ha1] using hg ⟨7, by decide⟩
  have n16 : buggyMiterAig.evalNode ρ 16 = (!ρ 4 && ρ 1) := by
    simpa [Aig.evalLit, ha4, ha1] using hg ⟨8, by decide⟩
  have n17 : buggyMiterAig.evalNode ρ 17 = (!(ρ 4 && !ρ 1) && !(!ρ 4 && ρ 1)) := by
    simpa [Aig.evalLit, n15, n16] using hg ⟨9, by decide⟩
  have n18 : buggyMiterAig.evalNode ρ 18 =
      (!ρ 3 && !(!(ρ 4 && !ρ 1) && !(!ρ 4 && ρ 1))) := by
    simpa [Aig.evalLit, ha3, n17] using hg ⟨10, by decide⟩
  have n19 : buggyMiterAig.evalNode ρ 19 = (!ρ 3 && !(!(ρ 1 && ρ 2) && ρ 5)) := by
    simpa [Aig.evalLit, ha3, n9] using hg ⟨11, by decide⟩
  have n20 : buggyMiterAig.evalNode ρ 20 = (ρ 6 && !ρ 1) := by
    simpa [Aig.evalLit, ha6, ha1] using hg ⟨12, by decide⟩
  have n21 : buggyMiterAig.evalNode ρ 21 = (!ρ 6 && ρ 1) := by
    simpa [Aig.evalLit, ha6, ha1] using hg ⟨13, by decide⟩
  have n22 : buggyMiterAig.evalNode ρ 22 = (!(ρ 6 && !ρ 1) && !(!ρ 6 && ρ 1)) := by
    simpa [Aig.evalLit, n20, n21] using hg ⟨14, by decide⟩
  have n23 : buggyMiterAig.evalNode ρ 23 =
      (!(ρ 1 && ρ 2) && !(!(ρ 6 && !ρ 1) && !(!ρ 6 && ρ 1))) := by
    simpa [Aig.evalLit, n8, n22] using hg ⟨15, by decide⟩
  have n24 : buggyMiterAig.evalNode ρ 24 =
      (!ρ 3 && (!(ρ 1 && ρ 2) && !(!(ρ 6 && !ρ 1) && !(!ρ 6 && ρ 1)))) := by
    simpa [Aig.evalLit, ha3, n23] using hg ⟨16, by decide⟩
  have n25 : buggyMiterAig.evalNode ρ 25 = (!(ρ 1 && ρ 2) && !ρ 6) := by
    simpa [Aig.evalLit, n8, ha6] using hg ⟨17, by decide⟩
  have n26 : buggyMiterAig.evalNode ρ 26 =
      ((!(ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) &&
        (!(ρ 1 && ρ 2) && ρ 5)) && ρ 4) := by
    simpa [Aig.evalLit, n14, ha4] using hg ⟨18, by decide⟩
  have n27 : buggyMiterAig.evalNode ρ 27 =
      ((!(ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) &&
        (!(ρ 1 && ρ 2) && ρ 5)) && (!(ρ 1 && ρ 2) && !ρ 6)) := by
    simpa [Aig.evalLit, n14, n25] using hg ⟨19, by decide⟩
  have n28 : buggyMiterAig.evalNode ρ 28 =
      (!(ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) &&
        !(!ρ 3 && !(!(ρ 1 && ρ 2) && ρ 5))) := by
    simpa [Aig.evalLit, n13, n19] using hg ⟨20, by decide⟩
  have n29 : buggyMiterAig.evalNode ρ 29 =
      ((!(ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) &&
        !(!ρ 3 && !(!(ρ 1 && ρ 2) && ρ 5))) &&
        (!ρ 3 && !(!(ρ 4 && !ρ 1) && !(!ρ 4 && ρ 1)))) := by
    simpa [Aig.evalLit, n28, n18] using hg ⟨21, by decide⟩
  have n30 : buggyMiterAig.evalNode ρ 30 =
      ((!(ρ 5 && (!(ρ 4 && ρ 6) && !(!ρ 4 && !ρ 6))) &&
        !(!ρ 3 && !(!(ρ 1 && ρ 2) && ρ 5))) &&
        (!ρ 3 && (!(ρ 1 && ρ 2) && !(!(ρ 6 && !ρ 1) && !(!ρ 6 && ρ 1))))) := by
    simpa [Aig.evalLit, n28, n24] using hg ⟨22, by decide⟩
  simp [Aig.evalLit, n9, n13, n14, n18, n19, n24, n25, n26, n27, n28, n29, n30]
  cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> cases ρ 4 <;> cases ρ 5 <;> cases ρ 6 <;> decide

private def buggyDecodeEnv (ρ : Nat → Bool) :
    TriBits 3 × Bits 3 × TriBits 1 × Bits 1 :=
  (fun i => match i.val with
    | 0 => Tri.ofBool (ρ 1) | 1 => Tri.ofBool (ρ 2) | _ => Tri.ofBool (ρ 3),
   fun i => match i.val with | 0 => ρ 1 | 1 => ρ 2 | _ => ρ 3,
   fun _ => (⟨ρ 4, ρ 5⟩ : DualRail).decode,
   fun _ => ρ 6)

/-- `DualRailCexBridge` for `miterBuggy`: any 2-valued counterexample witnesses a genuine
definite-value (`def_spec = true`, `val_spec ≠ val_impl`) violation. -/
def buggyCexBridge : DualRailCexBridge caseSpec implBuggy rfl rfl (RegCorr.id 1)
    (fun _ _ => True) miterBuggy where
  guardLit := 27
  specOutValLits := fun _ => 8
  specOutDefLits := fun _ => 18
  implOutLits := fun _ => 50
  specNextValLits := fun _ => 36
  specNextDefLits := fun _ => 39
  implNextLits := fun _ => 48
  invNextLit := 1
  decodeEnv := buggyDecodeEnv
  guard_implies_valid := fun ρ hg => by
    have h := buggyMiterAig_eval_all ρ
    rw [h.1] at hg
    refine ⟨fun i => ?_, ?_, trivial, fun i => ?_, trivial⟩
    · rcases i with ⟨iv, hi⟩
      match iv with
      | 0 | 1 | 2 => simp [buggyDecodeEnv, Bits.cast]
      | _ + 3 => simp at hi; omega
    · simp [caseSpec, buggyDecodeEnv]
    · have hi := fin1_eq i; subst hi
      cases h4 : ρ 4 <;> cases h5 : ρ 5 <;> cases h6 : ρ 6 <;>
        simp_all [RegCorr.id, buggyDecodeEnv, Refines]
  decode_out_ok := fun ρ j _ => by
    have hj := fin1_eq j; subst hj
    have h := buggyMiterAig_eval_all ρ
    have ha4 : buggyMiterAig.evalLit ρ 8 = ρ 4 := by
      simp [Aig.evalLit]
      rw [Aig.evalNode_atom buggyMiterAig ρ (by omega) (by decide)]
    dsimp only [miterBuggy, evalDrPair]
    rw [ha4, h.2.1, h.2.2.2.2.2.1]
    refine ⟨?_, ?_⟩
    · cases h1 : ρ 1 <;> cases h2 : ρ 2 <;> cases h4 : ρ 4 <;> cases h5 : ρ 5 <;>
        simp [h1, h2, h4, h5, buggyDecodeEnv, TernaryCircuit.outFn,
          TriBits.allX, triAnd, triMux]
    · cases h1 : ρ 1 <;> cases h2 : ρ 2 <;> cases h6 : ρ 6 <;>
        simp [h1, h2, h6, buggyDecodeEnv]
  decode_specNext_ok := fun ρ idx _ => by
    have hi := fin1_eq idx; subst hi
    have h := buggyMiterAig_eval_all ρ
    dsimp only [miterBuggy, evalDrPair]
    rw [h.2.2.1, h.2.2.2.1]
    cases h1 : ρ 1 <;> cases h2 : ρ 2 <;> cases h3 : ρ 3 <;>
      cases h4 : ρ 4 <;> cases h5 : ρ 5 <;>
      simp [h1, h2, h3, h4, h5, buggyDecodeEnv,
        TernaryCircuit.nextState, TriBits.allX, triAnd, triXor, triMux, triNot]
  decode_implNext_ok := fun ρ i _ => by
    have hi := fin1_eq i; subst hi
    have h := buggyMiterAig_eval_all ρ
    dsimp only [miterBuggy]
    rw [h.2.2.2.2.1]
    cases h1 : ρ 1 <;> cases h2 : ρ 2 <;> cases h3 : ρ 3 <;> cases h6 : ρ 6 <;>
      simp [h1, h2, h3, h6, buggyDecodeEnv]
  decode_inv_ok := fun _ _ hfalse => by simp at hfalse
  outs_sound := fun ρ p hp hdiff => by
    have h := buggyMiterAig_eval_all ρ
    have ha4 : buggyMiterAig.evalLit ρ 8 = ρ 4 := by
      simp [Aig.evalLit]
      rw [Aig.evalNode_atom buggyMiterAig ρ (by omega) (by decide)]
    dsimp only [miterBuggy] at hp hdiff ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1] at hdiff
      have h28 : buggyMiterAig.evalLit ρ 28 = true := by
        cases h28b : buggyMiterAig.evalLit ρ 28 <;> simp_all
      have hvalNe : buggyMiterAig.evalLit ρ 8 ≠ buggyMiterAig.evalLit ρ 50 := by
        rw [ha4]; intro heq; rw [heq] at hdiff; exact hdiff rfl
      rw [h.2.2.2.2.2.2.1] at h28
      have hg : buggyMiterAig.evalLit ρ 27 = true := by
        rw [h.1]; cases hb1 : (!(ρ 5 && (ρ 4 != ρ 6))) <;> simp_all
      have hdef : buggyMiterAig.evalLit ρ 18 = true := by
        rw [h.2.1]; cases hb2 : (!(ρ 1 && ρ 2) && ρ 5) <;> simp_all
      exact ⟨hg, Or.inl ⟨0, hdef, hvalNe⟩⟩
    · rw [h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2] at hdiff
      have h56 : buggyMiterAig.evalLit ρ 56 = true := by
        cases h56b : buggyMiterAig.evalLit ρ 56 <;> simp_all
      have hvalNe : buggyMiterAig.evalLit ρ 36 ≠ buggyMiterAig.evalLit ρ 48 := by
        intro heq; rw [heq] at hdiff; exact hdiff rfl
      rw [h.2.2.2.2.2.2.2.1] at h56
      have hg : buggyMiterAig.evalLit ρ 27 = true := by
        rw [h.1]; cases hb1 : (!(ρ 5 && (ρ 4 != ρ 6))) <;> simp_all
      have hdef : buggyMiterAig.evalLit ρ 39 = true := by
        rw [h.2.2.1]; cases hb2 : (!(!ρ 3 && !(!(ρ 1 && ρ 2) && ρ 5))) <;> simp_all
      exact ⟨hg, Or.inr (Or.inl ⟨0, by simp [RegCorr.id, hdef, hvalNe]⟩)⟩

/-- Concrete 2-valued assignment witnessing the output bug on `miterBuggy`:
`op = 00`, `rst = 0`, `stS = (true, true)`, `stI = true` -> `specOut = .true`, `implOut = false`. -/
def ρBuggy : Nat → Bool
  | 4 => true   -- stS_val = true
  | 5 => true   -- stS_def = true
  | 6 => true   -- stI = true
  | _ => false  -- op0=0, op1=0, rst=0

theorem miterBuggy_cex : MiterCounterexample miterBuggy ρBuggy := by
  refine ⟨(52, 54), by simp, ?_⟩
  have h := buggyMiterAig_eval_all ρBuggy
  dsimp only [miterBuggy]
  rw [h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.1]
  simp [ρBuggy]

theorem miterBuggy_nonEquiv : MiterNonEquiv miterBuggy :=
  ⟨ρBuggy, miterBuggy_cex⟩

theorem caseSpec_not_refined_by_implBuggy_step :
    ¬ DualRailStepMiterHolds caseSpec implBuggy rfl rfl (RegCorr.id 1).TriRel (fun _ _ => True) :=
  dualRail_cex_implies_notRefines buggyCexBridge miterBuggy_nonEquiv

theorem caseSpec_not_refined_by_implBuggy_trace :
    ¬ TernaryTraceRefines caseSpec implBuggy rfl rfl
      (fun sS sI => (RegCorr.id 1).TriRel sS sI ∧ True) := by
  have hcex := miterBuggy_cex
  rcases hcex with ⟨p, hp, hdiff⟩
  have hguard : buggyMiterAig.evalLit ρBuggy 27 = true :=
    (buggyCexBridge.outs_sound ρBuggy p hp hdiff).1
  have hval := buggyCexBridge.guard_implies_valid ρBuggy hguard
  have hd := buggyCexBridge.decode_out_ok ρBuggy 0 hguard
  let d := buggyCexBridge.decodeEnv ρBuggy
  have hSpecOut : caseSpec.outFn d.1 d.2.2.1 0 = Tri.ofBool true := by
    have hall := buggyMiterAig_eval_all ρBuggy
    have ha4 : buggyMiterAig.evalLit ρBuggy 8 = true := by
      simp [Aig.evalLit]
      rw [Aig.evalNode_atom buggyMiterAig ρBuggy (by omega) (by decide)]
      rfl
    have hdef : buggyMiterAig.evalLit ρBuggy 18 = true := by
      rw [hall.2.1]; decide
    have h0 := hd.1
    dsimp only [d, miterBuggy, buggyCexBridge, evalDrPair] at h0 ⊢
    rw [← h0, ha4, hdef]
    simp [DualRail.decode]
  have hImplOut : implBuggy.outFn d.2.1 d.2.2.2 0 ≠ true := by
    have h1 := hd.2
    dsimp only [d, miterBuggy, buggyCexBridge] at h1 ⊢
    rw [(buggyMiterAig_eval_all ρBuggy).2.2.2.2.2.1] at h1
    rw [← h1]
    decide
  exact dualRail_outCex_implies_notTraceRefines (sS0 := d.2.2.1) (sI0 := d.2.2.2)
    trivial trivial ⟨hval.2.2.2.1, hval.2.2.2.2⟩ (fun _ => d.1) (fun _ => d.2.1)
    (fun _ => hval.1)
    (fun _ => by simp [d, buggyCexBridge, buggyDecodeEnv, caseSpec])
    (fun _ => trivial) 0 0 true hSpecOut hImplOut

/-! ## 4. Hierarchical Composition (`ternaryRefines_compose`) -/

private abbrev ifaces2 : Fin 2 → BlackboxIface
  | _ => ⟨1, 1⟩

private abbrev sub0Spec : TernaryCircuit where
  nIn := 1; nOut := 1; nReg := 1; nX := 1
  nextLogic := fun inp st xSrc _ => triMux (inp 0) (xSrc 0) (st 0)
  outLogic := fun inp st xSrc _ => triMux (inp 0) (xSrc 0) (st 0)

private abbrev sub1Spec : TernaryCircuit where
  nIn := 1; nOut := 1; nReg := 1; nX := 0
  nextLogic := fun inp st _ _ => triAnd (inp 0) (st 0)
  outLogic := fun inp st _ _ => triAnd (inp 0) (st 0)

private abbrev sub0Impl : SeqCircuit where
  nIn := 1; nOut := 1; nReg := 1
  nextState := fun inp st _ => if inp 0 then false else st 0
  outFn := fun inp st _ => if inp 0 then false else st 0

private abbrev sub1Impl : SeqCircuit where
  nIn := 1; nOut := 1; nReg := 1
  nextState := fun inp st _ => inp 0 && st 0
  outFn := fun inp st _ => inp 0 && st 0

private abbrev glueSpec : TriGlueCircuit 2 ifaces2 where
  nIn := 1; nOut := 1; nReg := 0; nX := 0
  nextLogic := fun _ st _ _ => st
  outLogic := fun _ _ subOut _ _ => subOut 1 0
  subInLogic := fun inp _ subOut _ s =>
    match s.val with
    | 0 => inp
    | _ => fun _ => triAnd (inp 0) (subOut 0 0)

private abbrev glueImpl : GlueCircuit 2 ifaces2 where
  nIn := 1; nOut := 1; nReg := 0
  nextState := fun _ st _ => st
  outFn := fun _ _ subOut _ => subOut 1 0
  subInFn := fun inp _ subOut s =>
    match s.val with
    | 0 => inp
    | _ => fun _ => inp 0 && subOut 0 0

private def subDep2 : SubDepFn 2 ifaces2 := fun _ _ _ => true
private def glueDep2 : GlueDepFn 2 ifaces2 := fun s' _ s _ => s'.val == 1 && s.val == 0
private def rank2 : Port 2 ifaces2 → Nat
  | .subIn ⟨0, _⟩ _ => 0
  | .subOut ⟨0, _⟩ _ => 1
  | .subIn ⟨1, _⟩ _ => 2
  | .subOut ⟨1, _⟩ _ => 3

private theorem rank2_acyclic : PortAcyclic subDep2 glueDep2 rank2 := by
  intro p1 p2 he
  cases he with
  | @sub s i j _ =>
    rcases s with ⟨sv, hs⟩
    match sv with
    | 0 | 1 => simp [rank2]
    | _ + 2 => omega
  | @glue s j s' i hg =>
    rcases s with ⟨sv, hs⟩; rcases s' with ⟨sv', hs'⟩
    match sv, sv' with
    | 0, 1 => simp [rank2]
    | 0, 0 | 1, 0 | 1, 1 => simp [glueDep2] at hg
    | _ + 2, _ | _, _ + 2 => omega

private abbrev sysSpec2 : TriHierSystem 2 ifaces2 where
  glue := glueSpec
  subs := fun s => match s.val with | 0 => sub0Spec | _ => sub1Spec
  subInOk := fun s => by rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => rfl | _ + 2 => omega
  subOutOk := fun s => by rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => rfl | _ + 2 => omega
  subDep := subDep2
  glueDep := glueDep2
  rank := rank2
  acyclic := rank2_acyclic
  subRespects := fun s j inp1 inp2 st h => by
    have hi := h 0 rfl
    have hinp : inp1 = inp2 := funext fun x => by rw [fin1_eq x]; exact hi
    subst hinp; rfl
  glueRespects := fun s' i inp gSt out1 out2 h => by
    rcases s' with ⟨sv, hs⟩
    match sv with
    | 0 => rfl
    | 1 =>
      have h0 := h 0 0 rfl
      simp [TriGlueCircuit.subInFn, h0]
    | _ + 2 => omega

private abbrev sysImpl2 : HierSystem 2 ifaces2 where
  glue := glueImpl
  subs := fun s => match s.val with | 0 => sub0Impl | _ => sub1Impl
  subInOk := fun s => by rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => rfl | _ + 2 => omega
  subOutOk := fun s => by rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => rfl | _ + 2 => omega
  subDep := subDep2
  glueDep := glueDep2
  rank := rank2
  acyclic := rank2_acyclic
  subRespects := fun s j inp1 inp2 st h => by
    have hi := h 0 rfl
    have hinp : inp1 = inp2 := funext fun x => by rw [fin1_eq x]; exact hi
    subst hinp; rfl
  glueRespects := fun s' i inp gSt out1 out2 h => by
    rcases s' with ⟨sv, hs⟩
    match sv with
    | 0 => rfl
    | 1 =>
      have h0 := h 0 0 rfl
      simp [h0]
    | _ + 2 => omega

private abbrev regEq1 : (s : Fin 2) →
    TriBits (sysSpec2.subs s).nReg → Bits (sysImpl2.subs s).nReg → Prop
  | ⟨0, _⟩ => (RegCorr.id 1).TriRel
  | ⟨_ + 1, _⟩ => (RegCorr.id 1).TriRel

private theorem sub0_stepMiter :
    DualRailStepMiterHolds sub0Spec sub0Impl rfl rfl (RegCorr.id 1).TriRel (fun _ _ => True) := by
  intro inpS inpI sS sI hInR _ _ hR _
  refine ⟨fun j => ?_, fun i => ?_, trivial⟩
  · have hj := fin1_eq j; subst hj
    have hiR := hInR 0; have hsR := hR 0
    simp only [Bits.cast, RegCorr.id] at hiR hsR
    cases hi : inpS 0 <;> cases hsi : sS 0 <;>
      cases hb : inpI 0 <;> cases hsib : sI 0 <;>
      simp_all [TernaryCircuit.outFn, TriBits.allX, Refines, triMux]
  · have hi0 := fin1_eq i; subst hi0
    have hiR := hInR 0; have hsR := hR 0
    simp only [Bits.cast, RegCorr.id] at hiR hsR
    cases hi : inpS 0 <;> cases hsi : sS 0 <;>
      cases hb : inpI 0 <;> cases hsib : sI 0 <;>
      simp_all [TernaryCircuit.nextState, TriBits.allX, Refines, triMux, RegCorr.id]

theorem hier2_ternaryRefines :
    TernaryTraceRefines (composeTernaryCircuit sysSpec2) (composeCircuit sysImpl2) rfl rfl
      (fun stS stI =>
        TriProdStateRel sysSpec2 sysImpl2 (fun _ _ => True) regEq1 stS stI ∧
        TriProdStateRel sysSpec2 sysImpl2 (fun _ _ => True) (fun _ _ _ => True) stS stI) := by
  refine ternaryRefines_compose sysSpec2 sysImpl2 rfl rfl
    (fun _ _ => True) (fun _ _ => True)
    regEq1 (fun _ _ _ => True)
    (fun _ _ => True) (fun _ _ => True) ?_ ?_
    (fun s _ _ _ => by rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => trivial | _ + 2 => omega)
    (fun s _ _ _ _ _ _ => by
      rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => trivial | _ + 2 => omega)
    (fun s _ _ _ => by rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => trivial | _ + 2 => omega)
  · intro inpS inpI gStS gStI subOutS subOutI hInR hOutR _ _ _ _
    refine ⟨fun j => ?_, trivial, trivial, fun s => ?_⟩
    · have hj := fin1_eq j; subst hj; exact hOutR 1 0
    · rcases s with ⟨sv, hs⟩
      match sv with
      | 0 => exact ⟨hInR, trivial, trivial⟩
      | 1 =>
        refine ⟨fun i => ?_, trivial, trivial⟩
        have hi := fin1_eq i; subst hi
        exact refines_triAnd (hInR 0) (hOutR 0 0)
      | _ + 2 => omega
  · intro s inpS inpI sS sI hInR _ _ hR _
    rcases s with ⟨sv, hs⟩
    match sv with
    | 0 => exact sub0_stepMiter inpS inpI sS sI hInR trivial trivial hR trivial
    | 1 =>
      refine ⟨fun j => ?_, fun i => ?_, trivial⟩
      · have hj := fin1_eq j; subst hj
        exact refines_triAnd (hInR ⟨0, by simp⟩) (hR ⟨0, by simp⟩)
      · have hi0 := fin1_eq i; subst hi0
        exact refines_triAnd (hInR ⟨0, by simp⟩) (hR ⟨0, by simp⟩)
    | _ + 2 => omega

/-! ## 5. `#print axioms` Audit (`<= std3`, `0` sorry / unsafe) -/

#assert_std3 LeanQbe.T.Examples.Cec.Seq.aigCompileDualRail_ok
#assert_std3 LeanQbe.T.Examples.Cec.Seq.TernaryCircuit.mono_trace
#assert_std3 LeanQbe.T.Examples.Cec.Seq.dualRail_stepMiter_implies_ternaryRefines
#assert_std3 LeanQbe.T.Examples.Cec.Seq.dualRail_cex_implies_notRefines
#assert_std3 LeanQbe.T.Examples.Cec.Seq.dualRail_outCex_implies_notTraceRefines
#assert_std3 LeanQbe.T.Examples.Cec.Seq.ternaryRefines_compose
#assert_std3 LeanQbe.T.Examples.Cec.Seq.compose_equiv_lifts_to_ternaryRefines
#assert_std3 caseSpec_refined_by_implZero
#assert_std3 caseSpec_refined_by_implOne
#assert_std3 caseSpec_not_refined_by_implBuggy_step
#assert_std3 caseSpec_not_refined_by_implBuggy_trace
#assert_std3 hier2_ternaryRefines

end

end LeanQbeTest.T.CecSeqTernaryXTest
