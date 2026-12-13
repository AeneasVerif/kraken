/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Logic.FrameCalcExt.LoopTacticTactics

/-!
# Loop & Join Tactic Syntax & Entrypoints (`FrameCalcExt.LoopTacticSyntax`)

Syntax declarations and thin `@[grind_tactic]`/`@[tactic]` entrypoints delegating to
`LeanQbe.T.Logic.FrameCalcExt.LoopTacticTactics` (imported via `public meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

public section

syntax (name := grindFloopInv) "floop_inv"
  ppSpace "(" &"inv" " := " term ")" ppSpace "(" &"μ" " := " term ")"
  (ppSpace "(" &"frame" " := " term ")")? : grind
syntax (name := grindFloopInvMuFirst) "floop_inv"
  ppSpace "(" &"μ" " := " term ")" ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"frame" " := " term ")")? : grind
syntax (name := grindFloopInvPos) "floop_inv" ppSpace colGt term:max ppSpace colGt term : grind

syntax (name := tacFloopInv) "floop_inv"
  ppSpace "(" &"inv" " := " term ")" ppSpace "(" &"μ" " := " term ")"
  (ppSpace "(" &"frame" " := " term ")")? : tactic
syntax (name := tacFloopInvMuFirst) "floop_inv"
  ppSpace "(" &"μ" " := " term ")" ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"frame" " := " term ")")? : tactic
syntax (name := tacFloopInvPos) "floop_inv" ppSpace colGt term:max ppSpace colGt term : tactic

syntax (name := grindFwhile) "fwhile"
  (ppSpace "(" &"proj" " := " term ")")? ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : grind

syntax (name := tacFwhile) "fwhile"
  (ppSpace "(" &"proj" " := " term ")")? ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : tactic

syntax (name := grindFwhileBreak) "fwhile_break"
  ppSpace "(" &"projBrk" " := " term ")" ppSpace "(" &"brkInv" " := " term ")"
  ppSpace "(" &"brkMem" " := " term ")" ppSpace "(" &"projLp" " := " term ")"
  ppSpace "(" &"μ" " := " term ")" ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : grind

syntax (name := tacFwhileBreak) "fwhile_break"
  ppSpace "(" &"projBrk" " := " term ")" ppSpace "(" &"brkInv" " := " term ")"
  ppSpace "(" &"brkMem" " := " term ")" ppSpace "(" &"projLp" " := " term ")"
  ppSpace "(" &"μ" " := " term ")" ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : tactic

syntax (name := grindFwhileBrkState) "fwhile_brk_state"
  (ppSpace "(" &"projB" " := " term ")")? ppSpace "(" &"invB" " := " term ")"
  (ppSpace "(" &"projL" " := " term ")")? ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"invL" " := " term ")" : grind

syntax (name := tacFwhileBrkState) "fwhile_brk_state"
  (ppSpace "(" &"projB" " := " term ")")? ppSpace "(" &"invB" " := " term ")"
  (ppSpace "(" &"projL" " := " term ")")? ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"invL" " := " term ")" : tactic

syntax (name := grindFjoin) "fjoin" ppSpace colGt term : grind
syntax (name := grindFjoinNamed) "fjoin" ppSpace "(" &"P" " := " term ")" : grind
syntax (name := tacFjoin) "fjoin" ppSpace colGt term : tactic
syntax (name := tacFjoinNamed) "fjoin" ppSpace "(" &"P" " := " term ")" : tactic

syntax (name := grindFjoinBang) "fjoin!" ppSpace colGt term : grind
syntax (name := grindFjoinBangNamed) "fjoin!" ppSpace "(" &"P" " := " term ")" : grind
syntax (name := tacFjoinBang) "fjoin!" ppSpace colGt term : tactic
syntax (name := tacFjoinBangNamed) "fjoin!" ppSpace "(" &"P" " := " term ")" : tactic

syntax (name := grindFjoinSame) "fjoin_same" (ppSpace colGt term)? : grind
syntax (name := grindFjoinSameNamed) "fjoin_same" ppSpace "(" &"P" " := " term ")" : grind
syntax (name := tacFjoinSame) "fjoin_same" (ppSpace colGt term)? : tactic
syntax (name := tacFjoinSameNamed) "fjoin_same" ppSpace "(" &"P" " := " term ")" : tactic

syntax (name := grindFjoinIte) "fjoin_ite" ppSpace colGt term : grind
syntax (name := grindFjoinIteNamed) "fjoin_ite" ppSpace "(" &"P" " := " term ")" : grind
syntax (name := tacFjoinIte) "fjoin_ite" ppSpace colGt term : tactic
syntax (name := tacFjoinIteNamed) "fjoin_ite" ppSpace "(" &"P" " := " term ")" : tactic

syntax (name := grindFjoin0) "fjoin0" ppSpace colGt term : grind
syntax (name := tacFjoin0) "fjoin0" ppSpace colGt term : tactic

syntax (name := grindFjoin0Bang) "fjoin0!" ppSpace colGt term : grind
syntax (name := tacFjoin0Bang) "fjoin0!" ppSpace colGt term : tactic

syntax (name := grindFjoin0Same) "fjoin0_same" (ppSpace colGt term)? : grind
syntax (name := grindFjoin0SameNamed) "fjoin0_same" ppSpace "(" &"P" " := " term ")" : grind
syntax (name := tacFjoin0Same) "fjoin0_same" (ppSpace colGt term)? : tactic
syntax (name := tacFjoin0SameNamed) "fjoin0_same" ppSpace "(" &"P" " := " term ")" : tactic

syntax (name := grindFjoin2) "fjoin2" ppSpace colGt term:max ppSpace colGt term : grind
syntax (name := tacFjoin2) "fjoin2" ppSpace colGt term:max ppSpace colGt term : tactic

syntax (name := grindFjoinSeq) "fjoin_seq" ppSpace colGt term:max ppSpace colGt term : grind
syntax (name := tacFjoinSeq) "fjoin_seq" ppSpace colGt term:max ppSpace colGt term : tactic

syntax (name := grindFjoinState) "fjoin_state"
  ppSpace "(" &"proj" " := " term ")" ppSpace "(" &"inv" " := " term ")" : grind
syntax (name := tacFjoinState) "fjoin_state"
  ppSpace "(" &"proj" " := " term ")" ppSpace "(" &"inv" " := " term ")" : tactic

syntax (name := grindFjoinStateBang) "fjoin_state!"
  ppSpace "(" &"proj" " := " term ")" ppSpace "(" &"inv" " := " term ")" : grind
syntax (name := tacFjoinStateBang) "fjoin_state!"
  ppSpace "(" &"proj" " := " term ")" ppSpace "(" &"inv" " := " term ")" : tactic

syntax (name := grindFjump) "fjump" (ppSpace "(" &"st" " := " term ")")? : grind
syntax (name := tacFjump) "fjump" (ppSpace "(" &"st" " := " term ")")? : tactic

syntax (name := grindFjumps) "fjumps" : grind
syntax (name := tacFjumps) "fjumps" : tactic

syntax (name := grindPeelBlocks) "peel_blocks" : grind
syntax (name := tacPeelBlocks) "peel_blocks" : tactic

syntax (name := grindFjoinBool) "fjoin_bool" ppSpace colGt term : grind
syntax (name := tacFjoinBool) "fjoin_bool" ppSpace colGt term : tactic

syntax (name := grindFjoinFwd) "fjoin_fwd" : grind
syntax (name := tacFjoinFwd) "fjoin_fwd" : tactic

syntax (name := tacFjoinElif) "fjoin_elif" : tactic

syntax (name := tacFwhileVars) "fwhile_vars"
  ppSpace "(" &"μ" " := " term ")" ppSpace "(" &"inv" " := " term ")" : tactic
syntax (name := tacFjoinVars) "fjoin_vars" ppSpace "(" &"inv" " := " term ")" : tactic

end

meta section

open Lean Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTactic)

@[grind_tactic grindFloopInv] public def evalFloopInv : GrindTactic :=
  runFloopGrind 4 9 (some 11) 12
@[grind_tactic grindFloopInvMuFirst] public def evalFloopInvMuFirst : GrindTactic :=
  runFloopGrind 9 4 (some 11) 12
@[grind_tactic grindFloopInvPos] public def evalFloopInvPos : GrindTactic :=
  runFloopGrind 1 2 none 3
@[tactic tacFloopInv] public def evalTacFloopInv : Tactic :=
  runFloopTac 4 9 (some 11) 12
@[tactic tacFloopInvMuFirst] public def evalTacFloopInvMuFirst : Tactic :=
  runFloopTac 9 4 (some 11) 12
@[tactic tacFloopInvPos] public def evalTacFloopInvPos : Tactic :=
  runFloopTac 1 2 none 3

@[grind_tactic grindFwhile] public def evalFwhile : GrindTactic := runLoopKindGrind 0
@[tactic tacFwhile] public def evalTacFwhile : Tactic := runLoopKindTac 0
@[grind_tactic grindFwhileBreak] public def evalFwhileBreak : GrindTactic := runLoopKindGrind 1
@[tactic tacFwhileBreak] public def evalTacFwhileBreak : Tactic := runLoopKindTac 1
@[grind_tactic grindFwhileBrkState] public def evalFwhileBrkState : GrindTactic :=
  runLoopKindGrind 2
@[tactic tacFwhileBrkState] public def evalTacFwhileBrkState : Tactic := runLoopKindTac 2

@[grind_tactic grindFjoin] public def evalFjoin : GrindTactic := runFjoinGrind 0 false false
@[grind_tactic grindFjoinNamed] public def evalFjoinNamed : GrindTactic :=
  runFjoinGrind 0 false true
@[tactic tacFjoin] public def evalTacFjoin : Tactic := runFjoinTac 0 false false
@[tactic tacFjoinNamed] public def evalTacFjoinNamed : Tactic := runFjoinTac 0 false true

@[grind_tactic grindFjoinBang] public def evalFjoinBang : GrindTactic :=
  runFjoinGrind 0 true false
@[grind_tactic grindFjoinBangNamed] public def evalFjoinBangNamed : GrindTactic :=
  runFjoinGrind 0 true true
@[tactic tacFjoinBang] public def evalTacFjoinBang : Tactic := runFjoinTac 0 true false
@[tactic tacFjoinBangNamed] public def evalTacFjoinBangNamed : Tactic :=
  runFjoinTac 0 true true

@[grind_tactic grindFjoinSame] public def evalFjoinSame : GrindTactic :=
  runFjoinGrind 2 false false
@[grind_tactic grindFjoinSameNamed] public def evalFjoinSameNamed : GrindTactic :=
  runFjoinGrind 2 false true
@[tactic tacFjoinSame] public def evalTacFjoinSame : Tactic := runFjoinTac 2 false false
@[tactic tacFjoinSameNamed] public def evalTacFjoinSameNamed : Tactic :=
  runFjoinTac 2 false true

@[grind_tactic grindFjoinIte] public def evalFjoinIte : GrindTactic :=
  runFjoinGrind 1 false false
@[grind_tactic grindFjoinIteNamed] public def evalFjoinIteNamed : GrindTactic :=
  runFjoinGrind 1 false true
@[tactic tacFjoinIte] public def evalTacFjoinIte : Tactic := runFjoinTac 1 false false
@[tactic tacFjoinIteNamed] public def evalTacFjoinIteNamed : Tactic :=
  runFjoinTac 1 false true

@[grind_tactic grindFjoin0] public def evalFjoin0 : GrindTactic := runFjoinGrind 3 false false
@[tactic tacFjoin0] public def evalTacFjoin0 : Tactic := runFjoinTac 3 false false
@[grind_tactic grindFjoin0Bang] public def evalFjoin0Bang : GrindTactic :=
  runFjoinGrind 3 true false
@[tactic tacFjoin0Bang] public def evalTacFjoin0Bang : Tactic := runFjoinTac 3 true false

@[grind_tactic grindFjoin0Same] public def evalFjoin0Same : GrindTactic :=
  runFjoinGrind 4 false false
@[grind_tactic grindFjoin0SameNamed] public def evalFjoin0SameNamed : GrindTactic :=
  runFjoinGrind 4 false true
@[tactic tacFjoin0Same] public def evalTacFjoin0Same : Tactic := runFjoinTac 4 false false
@[tactic tacFjoin0SameNamed] public def evalTacFjoin0SameNamed : Tactic :=
  runFjoinTac 4 false true

@[grind_tactic grindFjoin2] public def evalFjoin2 : GrindTactic := runFjoinGrind 5 false false
@[tactic tacFjoin2] public def evalTacFjoin2 : Tactic := runFjoinTac 5 false false
@[grind_tactic grindFjoinSeq] public def evalFjoinSeq : GrindTactic :=
  runFjoinGrind 6 false false
@[tactic tacFjoinSeq] public def evalTacFjoinSeq : Tactic := runFjoinTac 6 false false

@[grind_tactic grindFjoinState] public def evalFjoinState : GrindTactic :=
  runFjoinGrind 7 false false
@[tactic tacFjoinState] public def evalTacFjoinState : Tactic := runFjoinTac 7 false false
@[grind_tactic grindFjoinStateBang] public def evalFjoinStateBang : GrindTactic :=
  runFjoinGrind 7 true false
@[tactic tacFjoinStateBang] public def evalTacFjoinStateBang : Tactic :=
  runFjoinTac 7 true false

@[grind_tactic grindFjump] public def evalFjump : GrindTactic := runLoopKindGrind 3
@[tactic tacFjump] public def evalTacFjump : Tactic := runLoopKindTac 3

@[grind_tactic grindFjumps] public def evalFjumps : GrindTactic := evalFjumpsImpl
@[tactic tacFjumps] public def evalTacFjumps : Tactic := evalTacFjumpsImpl

@[grind_tactic grindPeelBlocks] public def evalPeelBlocks : GrindTactic := evalPeelBlocksImpl
@[tactic tacPeelBlocks] public def evalTacPeelBlocks : Tactic := evalTacPeelBlocksImpl

@[tactic tacFjoinBool] public def evalTacFjoinBool : Tactic := fun stx => do
  let `(tactic| fjoin_bool $pStx) := stx | throwUnsupportedSyntax
  evalTacFjoinBoolImpl pStx

@[grind_tactic grindFjoinBool] public def evalGrindFjoinBool : GrindTactic := fun stx => do
  let `(grind| fjoin_bool $pStx) := stx | throwUnsupportedSyntax
  evalGrindFjoinBoolImpl pStx

@[tactic tacFjoinFwd] public def evalTacFjoinFwd : Tactic := evalTacFjoinFwdImpl
@[grind_tactic grindFjoinFwd] public def evalGrindFjoinFwd : GrindTactic := evalGrindFjoinFwdImpl
@[tactic tacFjoinElif] public def evalTacFjoinElif : Tactic := evalTacFjoinElifImpl

@[tactic tacFwhileVars] public def evalTacFwhileVars : Tactic := fun stx => do
  let `(tactic| fwhile_vars (μ := $muStx) (inv := $invStx)) := stx | throwUnsupportedSyntax
  evalTacFwhileVarsImpl muStx invStx

@[tactic tacFjoinVars] public def evalTacFjoinVars : Tactic := fun stx => do
  let `(tactic| fjoin_vars (inv := $invStx)) := stx | throwUnsupportedSyntax
  evalTacFjoinVarsImpl invStx

end

end LeanQbe.T.FC.Ext
