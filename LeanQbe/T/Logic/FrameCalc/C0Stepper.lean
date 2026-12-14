module

public import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
public import LeanQbe.T.Logic.FrameCalc.Std
public meta import LeanQbe.T.Logic.FrameCalc.Std
public meta import Lean.Meta.Sym.Simp
public import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import LeanQbe.T.Logic.FrameCalc.HeadCore
public import LeanQbe.T.Logic.FrameCalc.Std.Loop
public meta import LeanQbe.T.Logic.FrameCalc.C0StepperTactics
public meta import LeanQbe.T.Logic.FrameCalc.C0StepperFcallTactics
public meta import LeanQbe.T.Logic.FrameCalc.C0StepperCore

/-!
# `framecalc` hybrid C0 stepper

`fstep` looks at the head of the program in a `wp Γ Q X e m` goal:

* `.load t a k` and `.store v a k` are stepped in one framecalc session: frame the footprint first,
  then apply `wp_load_of` / `wp_store_of` (or `wp_store_bits_of`). When a load frames bytes spelled
  `Int.toBytes k x.toInt` (`x : BitVec n`), it returns `x` directly without adding `ld`; otherwise
  it adds `ld := BitVec.ofInt n (Int.ofBytes bs)`. For byte-aligned `.bits n` stores (`n = 8 * k`),
  `m' := Mem.storeInt m a k v.toInt` and the stored integer is `v.toInt` (justified by
  `storeMem_bits_eq`); other types keep `storeMem`. For **every** hypothesis about `m` that frames
  the footprint, `stepStore` adds the repacked hypothesis about `m'`, with carved payloads named as
  `let`s / `pk` atoms. Vector `Ty.vec k f64` (`k > 0`) loads/stores use O(1) `array64` rules in
  `LeanQbe.T.Logic.FrameCalc.C0StepperCore`.
* Anything else is one `c0_hstep` (pure operations, groups, branches, returns).

`fsteps` repeats `fstep` on all goals until none is a `wp` goal it can step. Both are `sym =>`
tactics: every goal carries its E-graph, so a step adds only its own declarations. Stores name the
updated buffer (`FC.atomizeHyp`: opaque `pk` with `hpk : pk.length = …`), so heap terms and
side goals stay over atoms and every memory step costs about the same.

`set_option trace.fstep true`: one trace node per step (program head, number of goals), with the
resulting goals and the session's traces (e.g. `trace.framecalc.solver`) nested under it.

Runtime/WP and index-normalization lemmas live in `LeanQbe.T.Logic.FrameCalc.C0StepperLemmas`;
internal `meta` stepping and call-framing routines live in
`LeanQbe.T.Logic.FrameCalc.C0StepperTactics`; `Ty.vec k f64` `array64` stepping lives in
`LeanQbe.T.Logic.FrameCalc.C0StepperCore`.
-/

set_option autoImplicit false

public section

namespace FC.C0Stepper

/-- `ftactic => tac`: run an ordinary tactic on the main goal and keep the goals it leaves, each
with the parent's E-graph plus its new declarations (unlike `tactic =>`, which must close the
goal). The interface for steps the stepper does not take itself, e.g. a loop rule with a user
invariant: `ftactic => refine wp_loop_inv Inv μ ?_ ?_`. -/
syntax (name := ftacticTac) "ftactic" " => " tacticSeq : grind

syntax (name := fstepTac) "fstep" (" using " term)? : grind
syntax (name := fstepsTac) "fsteps" : grind
syntax (name := fstepsNogrpTac) "fsteps_nogrp" : grind
syntax (name := grindFstepsStraightTac) "fsteps_straight" : grind
syntax (name := grindFstepsStraightBangTac) "fsteps_straight!" : grind

declare_syntax_cat fcGuardBinder
syntax ident : fcGuardBinder
syntax "_" : fcGuardBinder

syntax (name := tacFguard) "fguard" (" => " fcGuardBinder (ppSpace fcGuardBinder)?)? : tactic
syntax (name := grindFguard) "fguard" (" => " fcGuardBinder (ppSpace fcGuardBinder)?)? : grind
syntax (name := tacFguardOk) "fguard_ok" ppSpace colGt term (" => " fcGuardBinder)? : tactic
syntax (name := grindFguardOk) "fguard_ok" ppSpace colGt term (" => " fcGuardBinder)? : grind
syntax (name := tacFguardSplit)
  "fguard_split" ppSpace fcGuardBinder ("," ppSpace fcGuardBinder)? " => " tacticSeq : tactic
syntax (name := tacFguardSplitPair)
  "fguard_split" ppSpace fcGuardBinder ppSpace fcGuardBinder : tactic
syntax (name := grindFguardSplit)
  "fguard_split" ppSpace fcGuardBinder ("," ppSpace fcGuardBinder)? " => " tacticSeq : grind
syntax (name := grindFguardSplitPair)
  "fguard_split" ppSpace fcGuardBinder ppSpace fcGuardBinder : grind

syntax (name := grindFcallTac) "fcall" (ppSpace colGt term:max)? (" using " term:max)? : grind
syntax (name := tacFcall) "fcall" (ppSpace colGt term:max)? (" using " term:max)? : tactic
syntax (name := grindFcallV2Tac) "fcall!" (ppSpace colGt term:max)? (" using " term:max)? : grind
syntax (name := tacFcallV2) "fcall!" (ppSpace colGt term:max)? (" using " term:max)? : tactic
syntax (name := grindFcallV2OomTac)
  "fcall!" ppSpace colGt term:max (" using " term:max)? " (" &"on_fail" " := " tacticSeq ")" : grind
syntax (name := tacFcallV2Oom)
  "fcall!" ppSpace colGt term:max (" using " term:max)?
    " (" &"on_fail" " := " tacticSeq ")" : tactic
syntax (name := grindFcallV2OomAutoTac)
  "fcall!" (" using " term:max)? " (" &"on_fail" " := " tacticSeq ")" : grind
syntax (name := tacFcallV2OomAuto)
  "fcall!" (" using " term:max)? " (" &"on_fail" " := " tacticSeq ")" : tactic
syntax (name := grindFcallTblTac) "fcall_tbl" (ppSpace colGt term)? (" using " term)? : grind
syntax (name := tacFcallTbl) "fcall_tbl" (ppSpace colGt term)? (" using " term)? : tactic
syntax (name := grindFcallTblV2Tac) "fcall_tbl!" (ppSpace colGt term)? (" using " term)? : grind
syntax (name := tacFcallTblV2) "fcall_tbl!" (ppSpace colGt term)? (" using " term)? : tactic
syntax (name := grindFcallIndTac) "fcall_ind" (ppSpace colGt term)? (" using " term)? : grind
syntax (name := tacFcallInd) "fcall_ind" (ppSpace colGt term)? (" using " term)? : tactic
syntax (name := grindFcallIndV2Tac) "fcall_ind!" (ppSpace colGt term)? (" using " term)? : grind
syntax (name := tacFcallIndV2) "fcall_ind!" (ppSpace colGt term)? (" using " term)? : tactic

end FC.C0Stepper

end

public meta section

namespace FC.C0Stepper

open Lean

initialize registerTraceClass `fstep

/-- Regression gate: the heartbeat budget (thousands) of a single `fstep`; `0` is off. A step over
budget means per-step cost is growing with the program (terms or contexts blowing up). -/
register_option fstep.stepBudget : Nat := {
  defValue := 0
  descr := "fsteps: fail when a single step uses more than this many thousand heartbeats (0 = off)"
}

register_option framecalc.fcall.v2 : Bool := {
  defValue := true
  descr :=
    "framecalc: enable fcall v2 (*Mem unfold, ExtraFrame inference, ArrSet merge repack)"
}

end FC.C0Stepper

end

meta section

namespace FC.C0Stepper

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

/-- Auto-frame a `wp … (.call …)` call site against `spec?` (or a unique context callee spec). -/
public def runFcallGoal (g : Meta.Grind.Goal) (spec? : Option Expr) (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none)
    (v2 : Bool := false) : GrindTacticM (List Meta.Grind.Goal) := do
  let v2 := v2 || framecalc.fcall.v2.get (← getOptions)
  runFcallGoalImpl g spec? using? (pendingDecls? := pendingDecls?) (v2 := v2)

/-- Auto-frame a `wp … (.callTable …)` indirect call site against `tblSpec?`. -/
public def runFcallTblGoal (g : Meta.Grind.Goal) (tblSpec? : Option Expr) (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none)
    (v2 : Bool := false) : GrindTacticM (List Meta.Grind.Goal) := do
  let v2 := v2 || framecalc.fcall.v2.get (← getOptions)
  runFcallTblGoalImpl g tblSpec? using? (pendingDecls? := pendingDecls?) (v2 := v2)

/-- Auto-frame a `wpRoInd … (.callInd …)` indirect code-pointer call site against `spec?`. -/
public def runFcallIndGoal (g : Meta.Grind.Goal) (spec? : Option Expr) (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none)
    (v2 : Bool := false) : GrindTacticM (List Meta.Grind.Goal) := do
  let v2 := v2 || framecalc.fcall.v2.get (← getOptions)
  runFcallIndGoalImpl g spec? using? (pendingDecls? := pendingDecls?) (v2 := v2)

@[grind_tactic ftacticTac] public def evalFtactic : GrindTactic := fun stx => do
  let `(grind| ftactic => $seq:tacticSeq) := stx | throwUnsupportedSyntax
  runFtacticImpl seq

@[grind_tactic fstepTac] public def evalFstep : GrindTactic := fun stx => do
  let `(grind| fstep $[using $u]?) := stx | throwUnsupportedSyntax
  runFstepVecImpl u

/-- `fstep` on all goals to a fixpoint: what is left is the goals it cannot step (postconditions
or stuck memory steps). -/
@[grind_tactic fstepsTac] public def evalFsteps : GrindTactic := fun _ => do
  runFstepsVecImpl (unrollGroup := true) (budget := fstep.stepBudget.get (← getOptions))

/-- `fsteps` stopping before `Expr.group` (matching `c0_hsteps_nogrp`). -/
@[grind_tactic fstepsNogrpTac] public def evalFstepsNogrp : GrindTactic := fun _ => do
  runFstepsVecImpl (unrollGroup := false) (budget := fstep.stepBudget.get (← getOptions))

@[grind_tactic grindFstepsStraightTac] public def evalGrindFstepsStraight : GrindTactic :=
  fun _ => runGrindFstepsStraightImpl false

@[grind_tactic grindFstepsStraightBangTac] public def evalGrindFstepsStraightBang : GrindTactic :=
  fun _ => runGrindFstepsStraightImpl true

private def guardBinderToIdent? (b : TSyntax `fcGuardBinder) : Option Ident :=
  if b.raw.getNumArgs == 1 && b.raw[0].isIdent then some ⟨b.raw[0]⟩ else none

@[tactic tacFguard] public def evalTacFguard : Tactic := fun stx => do
  let `(tactic| fguard $[=> $b1 $[$b2]?]?) := stx | throwUnsupportedSyntax
  let h1? := b1.bind guardBinderToIdent?
  let h2? := (b2.bind id).bind guardBinderToIdent?
  runFguardImpl h1? h2?

@[grind_tactic grindFguard] public def evalGrindFguard : GrindTactic := fun stx => do
  let `(grind| fguard $[=> $b1 $[$b2]?]?) := stx | throwUnsupportedSyntax
  let h1? := b1.bind guardBinderToIdent?
  let h2? := (b2.bind id).bind guardBinderToIdent?
  runGrindGuardTac (runFguardImpl h1? h2?)

@[tactic tacFguardOk] public def evalTacFguardOk : Tactic := fun stx => do
  let `(tactic| fguard_ok $herr $[=> $bOk]?) := stx | throwUnsupportedSyntax
  runFguardOkImpl herr (bOk.bind guardBinderToIdent?)

@[grind_tactic grindFguardOk] public def evalGrindFguardOk : GrindTactic := fun stx => do
  let `(grind| fguard_ok $herr $[=> $bOk]?) := stx | throwUnsupportedSyntax
  runGrindGuardTac (runFguardOkImpl herr (bOk.bind guardBinderToIdent?))

@[tactic tacFguardSplit] public def evalTacFguardSplit : Tactic := fun stx => do
  let `(tactic| fguard_split $bT $[, $bF]? => $tac:tacticSeq) := stx | throwUnsupportedSyntax
  let hT := (guardBinderToIdent? bT).getD (mkIdent `hc)
  runFguardSplitTacImpl hT (bF.bind guardBinderToIdent?) tac

@[tactic tacFguardSplitPair] public def evalTacFguardSplitPair : Tactic := fun stx => do
  let `(tactic| fguard_split $bT $bF) := stx | throwUnsupportedSyntax
  runFguardImpl (guardBinderToIdent? bT) (guardBinderToIdent? bF)

@[grind_tactic grindFguardSplit] public def evalGrindFguardSplit : GrindTactic := fun stx => do
  let `(grind| fguard_split $bT $[, $bF]? => $tac:tacticSeq) := stx | throwUnsupportedSyntax
  let hT := (guardBinderToIdent? bT).getD (mkIdent `hc)
  runGrindGuardTac (runFguardSplitTacImpl hT (bF.bind guardBinderToIdent?) tac)

@[grind_tactic grindFguardSplitPair] public def evalGrindFguardSplitPair : GrindTactic :=
  fun stx => do
    let `(grind| fguard_split $bT $bF) := stx | throwUnsupportedSyntax
    runGrindGuardTac (runFguardImpl (guardBinderToIdent? bT) (guardBinderToIdent? bF))

@[grind_tactic grindFcallTac] public def evalGrindFcall : GrindTactic := fun stx => do
  let `(grind| fcall $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  runGrindFcallImpl h u (v2 := framecalc.fcall.v2.get (← getOptions))

@[tactic tacFcall] public def evalTacFcall : Tactic := fun stx => do
  let `(tactic| fcall $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  runTacFcallImpl h u (v2 := framecalc.fcall.v2.get (← getOptions))

@[grind_tactic grindFcallV2Tac] public def evalGrindFcallV2 : GrindTactic := fun stx => do
  let `(grind| fcall! $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  runGrindFcallImpl h u (v2 := true) (explicitV2 := true)

@[tactic tacFcallV2] public def evalTacFcallV2 : Tactic := fun stx => do
  let `(tactic| fcall! $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  runTacFcallImpl h u (v2 := true) (explicitV2 := true)

@[grind_tactic grindFcallV2OomTac] public def evalGrindFcallV2Oom : GrindTactic := fun stx => do
  let `(grind| fcall! $h $[using $u]? (on_fail := $ftac:tacticSeq)) := stx | throwUnsupportedSyntax
  runGrindFcallImpl (some h) u (v2 := true) (onFail? := some ftac) (explicitV2 := true)

@[tactic tacFcallV2Oom] public def evalTacFcallV2Oom : Tactic := fun stx => do
  let `(tactic| fcall! $h $[using $u]? (on_fail := $ftac:tacticSeq)) := stx | throwUnsupportedSyntax
  runTacFcallImpl (some h) u (v2 := true) (onFail? := some ftac) (explicitV2 := true)

@[grind_tactic grindFcallV2OomAutoTac] public def evalGrindFcallV2OomAuto : GrindTactic :=
  fun stx => do
    let `(grind| fcall! $[using $u]? (on_fail := $ftac:tacticSeq)) := stx | throwUnsupportedSyntax
    runGrindFcallImpl none u (v2 := true) (onFail? := some ftac) (explicitV2 := true)

@[tactic tacFcallV2OomAuto] public def evalTacFcallV2OomAuto : Tactic := fun stx => do
  let `(tactic| fcall! $[using $u]? (on_fail := $ftac:tacticSeq)) := stx | throwUnsupportedSyntax
  runTacFcallImpl none u (v2 := true) (onFail? := some ftac) (explicitV2 := true)

@[grind_tactic grindFcallTblTac] public def evalGrindFcallTbl : GrindTactic := fun stx => do
  let `(grind| fcall_tbl $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  runGrindFcallImpl h u (v2 := framecalc.fcall.v2.get (← getOptions)) (tbl := true)

@[tactic tacFcallTbl] public def evalTacFcallTbl : Tactic := fun stx => do
  let `(tactic| fcall_tbl $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  runTacFcallImpl h u (v2 := framecalc.fcall.v2.get (← getOptions)) (tbl := true)

@[grind_tactic grindFcallTblV2Tac] public def evalGrindFcallTblV2 : GrindTactic := fun stx => do
  let `(grind| fcall_tbl! $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  runGrindFcallImpl h u (v2 := true) (tbl := true)

@[tactic tacFcallTblV2] public def evalTacFcallTblV2 : Tactic := fun stx => do
  let `(tactic| fcall_tbl! $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  runTacFcallImpl h u (v2 := true) (tbl := true)

@[grind_tactic grindFcallIndTac] public def evalGrindFcallInd : GrindTactic := fun stx => do
  let `(grind| fcall_ind $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  runGrindFcallImpl h u (v2 := framecalc.fcall.v2.get (← getOptions)) (ind := true)

@[tactic tacFcallInd] public def evalTacFcallInd : Tactic := fun stx => do
  let `(tactic| fcall_ind $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  runTacFcallImpl h u (v2 := framecalc.fcall.v2.get (← getOptions)) (ind := true)

@[grind_tactic grindFcallIndV2Tac] public def evalGrindFcallIndV2 : GrindTactic := fun stx => do
  let `(grind| fcall_ind! $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  runGrindFcallImpl h u (v2 := true) (ind := true)

@[tactic tacFcallIndV2] public def evalTacFcallIndV2 : Tactic := fun stx => do
  let `(tactic| fcall_ind! $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  runTacFcallImpl h u (v2 := true) (ind := true)

end FC.C0Stepper

end
