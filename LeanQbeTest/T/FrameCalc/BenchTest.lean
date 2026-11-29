module

import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbeTest.T.FrameCalc.Budget

/-!
# framecalc v2: benchmarks on carried-E-graph sessions (`FCLetStepper`)

`bench_rounds` is a `sym =>` tactic that runs `FCLetStepper.stepStore` and `FCLetStepper.stepLoad`
directly in sessions on the current Grind goal via `FC.runSessionOn`, continuing with the goal
each session returns. Each step therefore adds only its own declarations to the carried E-graph
(the same path `C0Stepper` uses), rather than re-internalising the whole context as `by`-mode
`lstep` does.

* `long_run`: N rounds of one 8-byte store and one 8-byte load at rotating offsets in a 64-byte
  buffer `bytes a bs` with frame `R`, checking per-round median heartbeats and last-10% median
  heartbeats against absolute budgets (logging `last 10% / first 10%` as info).
  Targets: N = 500 (1,000 steps) and last/first ≤ 1.2.
* `cells40_15`: 15 rounds (30 steps) of one store and one load on different cells of a 40-atom
  `cell64` heap with frame `R` (gate G4 of the design), gated by `fc_budget`.
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

namespace FCBenchTest

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTactic)

private meta def medianNat (xs : Array Nat) : Nat :=
  if xs.isEmpty then 0
  else
    let s := xs.qsort (· < ·)
    let k := s.size
    if k % 2 == 1 then s[k / 2]!
    else (s[k / 2 - 1]! + s[k / 2]!) / 2

private meta def benchStepLoad (nm : Name) (ty val body m a n : Expr) :
    FC.GrindContextM Expr := do
  let f ← FC.Store.frameAccess m a n none
  FC.Store.keepOpening f
  let hload ← FC.withCtx do
    let hlw ← mkDecideProof (← mkAppM ``LE.le #[n, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
    mkAppM ``Mem.loadInt_sep #[f.bs, a, n, f.R, m, f.hmem, f.hlen, hlw]
  let x ← FC.addLet nm ty val
  let hxTy ← FC.withCtx do
    let some (_, _, rhs) := (← inferType hload).eq? | throwError "bench: unexpected load lemma"
    mkEq x rhs
  let hx ← FC.withCtx (mkExpectedTypeHint hload hxTy)
  discard <| FC.addHave `hx hxTy hx
  FC.newCont (body.instantiate1 x)

private meta def benchStepStore (nm : Name) (ty val body m a n v : Expr) :
    FC.GrindContextM Expr := do
  let framed ← FC.Store.frameAccessAll m a n none
  if framed.isEmpty then
    throwError "bench: no hypothesis about {m} frames the store at {a}"
  let m' ← FC.addLet nm ty val
  FC.Store.addPostFacts m a n v m' framed
  FC.newCont (body.instantiate1 m')

/-- Run `n` store+load rounds on heap starting at `m` (base `base`, `slots` 8-byte slots) on a
carried Grind E-graph via `FC.runSessionOn`, checking that per-round median heartbeats ≤ `budget`
and last-10% median heartbeats ≤ `lastBudget`. Logs N, median, first-10% median (skipping
round 1), last-10% median, and their ratio for information. -/
local syntax (name := benchRoundsTac) "bench_rounds " num ident num num num : grind

@[local grind_tactic benchRoundsTac] meta def evalBenchRounds : GrindTactic := fun stx => do
  let `(grind| bench_rounds $nStx:num $baseStx:ident $slotsStx:num
      $budgetStx:num $lastBudgetStx:num) := stx
    | throwUnsupportedSyntax
  let n := nStx.getNat
  let slots := slotsStx.getNat
  let budget := budgetStx.getNat
  let lastBudget := lastBudgetStx.getNat
  let mut g ← Elab.Tactic.Grind.getMainGoal
  let base ← g.mvarId.withContext do
    Term.elabTerm baseStx (some (mkApp (mkConst ``BitVec) (mkRawNatLit 64)))
  let mut curMemName : Name := `m
  let mut hbs : Array Nat := #[]
  let eight := mkNatLit 8
  let optIntTy := mkApp (mkConst ``Option [0]) (mkConst ``Int)
  for i in [0:n] do
    let hb0 ← IO.getNumHeartbeats
    let (mExpr, memTy, gTy, aStore, aLoad, valExpr, storeVal) ← g.mvarId.withContext do
      let gTy ← instantiateMVars (← g.mvarId.getType)
      let lctx ← getLCtx
      let some mDecl := lctx.findFromUserName? curMemName
        | throwError "bench_rounds: heap variable {curMemName} not found"
      let mExpr := mDecl.toExpr
      let memTy ← inferType mExpr
      let offStore := 8 * (i % slots)
      let offLoad := 8 * ((i + 1) % slots)
      let offS ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit offStore]
      let offL ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit offLoad]
      let aStore ← mkAppM ``HAdd.hAdd #[base, offS]
      let aLoad ← mkAppM ``HAdd.hAdd #[base, offL]
      let valExpr := mkApp (mkConst ``Int.ofNat) (mkNatLit (i + 1))
      let storeVal ← mkAppM ``Mem.storeInt #[mExpr, aStore, eight, valExpr]
      return (mExpr, memTy, gTy, aStore, aLoad, valExpr, storeVal)
    let nextMemName := Name.mkSimple s!"m_{i}"
    let nextValName := Name.mkSimple s!"x_{i}"
    let [g1] ← FC.runSessionOn g {}
        (benchStepStore nextMemName memTy storeVal gTy mExpr aStore eight valExpr)
      | throwError "bench_rounds: store step {i} did not leave a single goal"
    let (mNextExpr, g1Ty, loadVal) ← g1.mvarId.withContext do
      let g1Ty ← instantiateMVars (← g1.mvarId.getType)
      let lctx ← getLCtx
      let some mNextDecl := lctx.findFromUserName? nextMemName
        | throwError "bench_rounds: post-store heap variable {nextMemName} not found"
      let mNextExpr := mNextDecl.toExpr
      let loadVal ← mkAppM ``Mem.loadInt #[mNextExpr, aLoad, eight]
      return (mNextExpr, g1Ty, loadVal)
    let [g2] ← FC.runSessionOn g1 {}
        (benchStepLoad nextValName optIntTy loadVal g1Ty mNextExpr aLoad eight)
      | throwError "bench_rounds: load step {i} did not leave a single goal"
    g := g2
    curMemName := nextMemName
    let hb1 ← IO.getNumHeartbeats
    hbs := hbs.push (hb1 - hb0)
  Elab.Tactic.Grind.replaceMainGoal [g]
  let med := medianNat hbs
  let tenth := max 1 (n / 10)
  let firstSlice := if n > 1 then hbs.extract 1 (min n (1 + tenth)) else hbs
  let lastSlice := hbs.extract (n - tenth) n
  let firstMed := medianNat firstSlice
  let lastMed := medianNat lastSlice
  let ratio : Float := if firstMed == 0 then 0.0 else lastMed.toFloat / firstMed.toFloat
  logInfo m!"bench_rounds: N={n}, median={med} hb, \
    first10%={firstMed} hb, last10%={lastMed} hb, ratio={ratio}"
  if budget > 0 && med > budget then
    throwError "bench_rounds: median {med} heartbeats exceeds budget {budget}"
  if lastBudget > 0 && lastMed > lastBudget then
    throwError "bench_rounds: last10% median {lastMed} heartbeats exceeds budget {lastBudget}"

/-- Elaborate a `⋆`-chain `cell64 a (v 0) ⋆ cell64 (a + 8) (v 1) ⋆ ...`. -/
local syntax (name := cell64ChainTerm) "cell64_chain " term:max term:max num : term

@[local term_elab cell64ChainTerm] meta def elabCell64Chain : Term.TermElab := fun stx _ => do
  let `(cell64_chain $a $v $n) := stx | throwUnsupportedSyntax
  let n := n.getNat
  if n == 0 then
    return mkConst ``Std.ExtHashMap.emp
  let bv64 := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  let aE ← Term.elabTerm a (some bv64)
  let vTy ← mkArrow (mkConst ``Nat) bv64
  let vE ← Term.elabTerm v (some vTy)
  let mut atoms : Array Expr := #[]
  for i in [0:n] do
    let addr ← if i == 0 then pure aE else
      mkAppM ``HAdd.hAdd #[aE, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit (8 * i)]]
    let val := mkApp vE (mkNatLit i)
    atoms := atoms.push (← mkAppM ``LeanQbe.T.cell64 #[addr, val])
  let mut acc := atoms[n - 1]!
  for idx in [1:n] do
    let j := n - 1 - idx
    acc ← mkAppM ``Std.ExtHashMap.sep #[atoms[j]!, acc]
  return acc

-- Targets: N = 500 (1,000 steps), last/first ≤ 1.2.
-- Baseline (step 3g, carried E-graph): check on: median 790,545 hb, last10% 1,149,156 hb
-- (ratio 2.91); check off: median 699,443 hb, last10% 1,052,902 hb (ratio 3.40).
theorem long_run (a : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : bs.length = 64) (hm : (bytes a bs ⋆ R) m) : True := by
  sym =>
    bench_rounds 40 a 8 1600000 1500000
    tactic => trivial

-- Gate G4: 30 steps (15 store+load rounds) on a 40-atom `cell64` heap.
-- Baseline (step 3g, carried E-graph): check on: median 1,523,441 hb, last10% 1,595,047 hb
-- (ratio 1.10), total 24,776k hb; check off: median 1,469,788 hb, last10% 1,529,302 hb
-- (ratio 1.09), total 24,305k hb.
fc_budget 50000 in
theorem cells40_15 (a : BitVec 64) (v : Nat → BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : ((cell64_chain a v 40) ⋆ R) m) : True := by
  sym =>
    bench_rounds 15 a 40 3000000 2100000
    tactic => trivial

-- Pass-2 order-insensitivity: 15 unrelated `cell64`s BEFORE `array (t := i32)` must frame
-- `bytes (buf + 4*i) ?bs` at the same low heartbeat count as when `array` comes first
-- (without unfolding any of the 15 `cell64`s).
fc_budget 1500 in
theorem cells15_then_array_i32 (st buf : BitVec 64) (v : Nat → BitVec 64) (i : Nat)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : i < xs.length)
    (hm : ((cell64_chain st v 15) ⋆ array (t := i32) buf xs ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop),
      bs.length = 4 ∧ (bytes (buf + BitVec.ofNat 64 (4 * i)) bs ⋆ F) m := by
  framecalc

fc_budget 1500 in
theorem array_i32_then_cells15 (st buf : BitVec 64) (v : Nat → BitVec 64) (i : Nat)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : i < xs.length)
    (hm : (array (t := i32) buf xs ⋆ (cell64_chain st v 15) ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop),
      bs.length = 4 ∧ (bytes (buf + BitVec.ofNat 64 (4 * i)) bs ⋆ F) m := by
  framecalc

-- Pass-2 O(k^2) diff-base regression: 12 distinct-base `array64` atoms, framing the last one.
-- Base-aware `affinity` + tiered `pass2` hits `a11` on attempt #1 without diff-base `Grind.solve`
-- queries on `a0..a10`.
fc_budget 1500 in
theorem arrays12_last_elem
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : BitVec 64)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : List (BitVec 64))
    (i : Nat) (R : Mem 64 → Prop) (m : Mem 64) (hi : i < x11.length)
    (hm : (array64 a0 x0 ⋆ array64 a1 x1 ⋆ array64 a2 x2 ⋆ array64 a3 x3 ⋆
           array64 a4 x4 ⋆ array64 a5 x5 ⋆ array64 a6 x6 ⋆ array64 a7 x7 ⋆
           array64 a8 x8 ⋆ array64 a9 x9 ⋆ array64 a10 x10 ⋆ array64 a11 x11 ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop),
      bs.length = 8 ∧ (bytes (a11 + BitVec.ofNat 64 (8 * i)) bs ⋆ F) m := by
  framecalc

-- Same-base symbolic subtraction in `FC.Addr.offset?`: `a + n` inside `bytes (a + 4*mv) bs`.
fc_budget 3000 in
theorem same_base_sym_sub (a : BitVec 64) (mv n : Nat) (bs : List UInt8) (R : Mem 64 → Prop)
    (m : Mem 64) (hle : 4 * mv ≤ n) (hfit : n - 4 * mv + 4 ≤ bs.length) (h2 : bs.length ≤ 2 ^ 64)
    (hm : (bytes (a + BitVec.ofNat 64 (4 * mv)) bs ⋆ R) m) :
    ∃ (sub : List UInt8) (F : Mem 64 → Prop),
      sub.length = 4 ∧ (bytes (a + BitVec.ofNat 64 n) sub ⋆ F) m := by
  framecalc

-- Diff-base alias completeness: explicit `hp : p = q + 8` still frames `array64 q xs`
-- (proving diff-base fallback remains intact alongside fast same-base selection).
fc_budget 25000 in
theorem diff_base_alias_array (st p q : BitVec 64) (v : Nat → BitVec 64)
    (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hp : p = q + 8) (hlen : 2 ≤ xs.length)
    (hm : ((cell64_chain st v 15) ⋆ array64 q xs ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop),
      bs.length = 8 ∧ (bytes p bs ⋆ F) m := by
  framecalc

#eval Lean.collectAxioms ``long_run
#eval Lean.collectAxioms ``cells40_15
#eval Lean.collectAxioms ``cells15_then_array_i32
#eval Lean.collectAxioms ``array_i32_then_cells15
#eval Lean.collectAxioms ``arrays12_last_elem
#eval Lean.collectAxioms ``same_base_sym_sub
#eval Lean.collectAxioms ``diff_base_alias_array

end FCBenchTest
