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
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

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
initialize fstep.stepBudget : Lean.Option Nat ←
  Lean.Option.register `fstep.stepBudget {
    defValue := 0
    descr :=
      "fsteps: fail when a single step uses more than this many thousand heartbeats (0 = off)"
  }

initialize framecalc.fcall.v2 : Lean.Option Bool ←
  Lean.Option.register `framecalc.fcall.v2 {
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

private def optTermAt (stx : Syntax) (argIdx subIdx : Nat) : Option Term :=
  let s := stx[argIdx]
  if s.getNumArgs > subIdx then some ⟨s[subIdx]⟩ else none

private def binderIdent? (s : Syntax) : Option Ident :=
  if s.getNumArgs == 1 && s[0].isIdent then some ⟨s[0]⟩ else none

private def parseFguardArgs (stx : Syntax) : Option Ident × Option Ident :=
  let opt := stx[1]
  if opt.getNumArgs == 3 then
    let opt2 := opt[2]
    let h2? := if opt2.getNumArgs == 1 then binderIdent? opt2[0] else none
    (binderIdent? opt[1], h2?)
  else (none, none)

private def parseFguardOkIdent? (stx : Syntax) : Option Ident :=
  let opt := stx[2]
  if opt.getNumArgs == 2 then binderIdent? opt[1] else none

private def parseFguardSplitArgs (stx : Syntax) :
    Ident × Option Ident × TSyntax `Lean.Parser.Tactic.tacticSeq :=
  let hT := (binderIdent? stx[1]).getD (mkIdent `hc)
  let optF := stx[2]
  let hF? := if optF.getNumArgs == 2 then binderIdent? optF[1] else none
  (hT, hF?, ⟨stx[4]⟩)

@[noinline] private def runGrindFcallStx (stx : Syntax) (forceV2 explicitV2 tbl ind : Bool) :
    GrindTacticM Unit := do
  let v2 := forceV2 || framecalc.fcall.v2.get (← getOptions)
  runGrindFcallImpl (optTermAt stx 1 0) (optTermAt stx 2 1)
    (v2 := v2) (tbl := tbl) (ind := ind) (explicitV2 := explicitV2)

@[noinline] private def runTacFcallStx (stx : Syntax) (forceV2 explicitV2 tbl ind : Bool) :
    TacticM Unit := do
  let v2 := forceV2 || framecalc.fcall.v2.get (← getOptions)
  runTacFcallImpl (optTermAt stx 1 0) (optTermAt stx 2 1)
    (v2 := v2) (tbl := tbl) (ind := ind) (explicitV2 := explicitV2)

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

@[grind_tactic ftacticTac] public def evalFtactic : GrindTactic := fun stx =>
  runFtacticImpl ⟨stx[2]⟩

@[grind_tactic fstepTac] public def evalFstep : GrindTactic := fun stx =>
  runFstepVecImpl (optTermAt stx 1 1)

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

@[tactic tacFguard] public def evalTacFguard : Tactic := fun stx =>
  let (h1?, h2?) := parseFguardArgs stx
  runFguardImpl h1? h2?

@[grind_tactic grindFguard] public def evalGrindFguard : GrindTactic := fun stx =>
  let (h1?, h2?) := parseFguardArgs stx
  runGrindGuardTac (runFguardImpl h1? h2?)

@[tactic tacFguardOk] public def evalTacFguardOk : Tactic := fun stx =>
  runFguardOkImpl ⟨stx[1]⟩ (parseFguardOkIdent? stx)

@[grind_tactic grindFguardOk] public def evalGrindFguardOk : GrindTactic := fun stx =>
  runGrindGuardTac (runFguardOkImpl ⟨stx[1]⟩ (parseFguardOkIdent? stx))

@[tactic tacFguardSplit] public def evalTacFguardSplit : Tactic := fun stx =>
  let (hT, hF?, tac) := parseFguardSplitArgs stx
  runFguardSplitTacImpl hT hF? tac

@[tactic tacFguardSplitPair] public def evalTacFguardSplitPair : Tactic := fun stx =>
  runFguardImpl (binderIdent? stx[1]) (binderIdent? stx[2])

@[grind_tactic grindFguardSplit] public def evalGrindFguardSplit : GrindTactic := fun stx =>
  let (hT, hF?, tac) := parseFguardSplitArgs stx
  runGrindGuardTac (runFguardSplitTacImpl hT hF? tac)

@[grind_tactic grindFguardSplitPair] public def evalGrindFguardSplitPair : GrindTactic :=
  fun stx => runGrindGuardTac (runFguardImpl (binderIdent? stx[1]) (binderIdent? stx[2]))

@[grind_tactic grindFcallTac] public def evalGrindFcall : GrindTactic := fun stx =>
  runGrindFcallStx stx false false false false

@[tactic tacFcall] public def evalTacFcall : Tactic := fun stx =>
  runTacFcallStx stx false false false false

@[grind_tactic grindFcallV2Tac] public def evalGrindFcallV2 : GrindTactic := fun stx =>
  runGrindFcallStx stx true true false false

@[tactic tacFcallV2] public def evalTacFcallV2 : Tactic := fun stx =>
  runTacFcallStx stx true true false false

@[grind_tactic grindFcallV2OomTac] public def evalGrindFcallV2Oom : GrindTactic := fun stx =>
  runGrindFcallImpl (some ⟨stx[1]⟩) (optTermAt stx 2 1)
    (v2 := true) (onFail? := some ⟨stx[6]⟩) (explicitV2 := true)

@[tactic tacFcallV2Oom] public def evalTacFcallV2Oom : Tactic := fun stx =>
  runTacFcallImpl (some ⟨stx[1]⟩) (optTermAt stx 2 1)
    (v2 := true) (onFail? := some ⟨stx[6]⟩) (explicitV2 := true)

@[grind_tactic grindFcallV2OomAutoTac] public def evalGrindFcallV2OomAuto : GrindTactic :=
  fun stx =>
    runGrindFcallImpl none (optTermAt stx 1 1)
      (v2 := true) (onFail? := some ⟨stx[5]⟩) (explicitV2 := true)

@[tactic tacFcallV2OomAuto] public def evalTacFcallV2OomAuto : Tactic := fun stx =>
  runTacFcallImpl none (optTermAt stx 1 1)
    (v2 := true) (onFail? := some ⟨stx[5]⟩) (explicitV2 := true)

@[grind_tactic grindFcallTblTac] public def evalGrindFcallTbl : GrindTactic := fun stx =>
  runGrindFcallStx stx false false true false

@[tactic tacFcallTbl] public def evalTacFcallTbl : Tactic := fun stx =>
  runTacFcallStx stx false false true false

@[grind_tactic grindFcallTblV2Tac] public def evalGrindFcallTblV2 : GrindTactic := fun stx =>
  runGrindFcallStx stx true false true false

@[tactic tacFcallTblV2] public def evalTacFcallTblV2 : Tactic := fun stx =>
  runTacFcallStx stx true false true false

@[grind_tactic grindFcallIndTac] public def evalGrindFcallInd : GrindTactic := fun stx =>
  runGrindFcallStx stx false false false true

@[tactic tacFcallInd] public def evalTacFcallInd : Tactic := fun stx =>
  runTacFcallStx stx false false false true

@[grind_tactic grindFcallIndV2Tac] public def evalGrindFcallIndV2 : GrindTactic := fun stx =>
  runGrindFcallStx stx true false false true

@[tactic tacFcallIndV2] public def evalTacFcallIndV2 : Tactic := fun stx =>
  runTacFcallStx stx true false false true

end FC.C0Stepper

end
