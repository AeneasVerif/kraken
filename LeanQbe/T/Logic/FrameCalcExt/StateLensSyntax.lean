/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalcExt.StateLensLemmas
public import LeanQbe.T.Logic.FrameCalcExt.ListSimp
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public meta import LeanQbe.T.Logic.FrameCalcExt.StateLensTactics

/-!
# `StateLens` Tactic/Command Syntax & Entrypoints (`FrameCalcExt.StateLensSyntax`)

Syntax/macro declarations, `registerProtectedSpatialHead` hook, `@[frameproc]`/`@[frametproc]`
registrations, and tactic/command entrypoints delegating to
`LeanQbe.T.Logic.FrameCalcExt.StateLensTactics`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

public section

syntax (name := tacFocusSlice) "focus_slice " term:max (" at " ident)? : tactic
syntax (name := grindFocusSlice) "focus_slice " term:max (" at " ident)? : grind
syntax "focus_field " term:max (" at " ident)? : tactic
syntax "focus_field " term:max (" at " ident)? : grind
macro_rules
  | `(tactic| focus_field $t:term $[at $h]?) => `(tactic| focus_slice $t $[at $h]?)
  | `(grind| focus_field $t:term $[at $h]?) => `(grind| focus_slice $t $[at $h]?)
syntax (name := tacUnfocusSlice)
  "unfocus_slice" (ppSpace "(" &"s'" " := " term ")")? (" at " ident)? : tactic
syntax (name := grindUnfocusSlice)
  "unfocus_slice" (ppSpace "(" &"s'" " := " term ")")? (" at " ident)? : grind
syntax "unfocus_field" (ppSpace "(" &"s'" " := " term ")")? (" at " ident)? : tactic
syntax "unfocus_field" (ppSpace "(" &"s'" " := " term ")")? (" at " ident)? : grind
macro_rules
  | `(tactic| unfocus_field $[(s' := $s)]? $[at $h]?) =>
    `(tactic| unfocus_slice $[(s' := $s)]? $[at $h]?)
  | `(grind| unfocus_field $[(s' := $s)]? $[at $h]?) =>
    `(grind| unfocus_slice $[(s' := $s)]? $[at $h]?)
syntax (name := tacFboxCtxExplicit) "fbox_ctx " ident " := " "[" ident,+ "]" : tactic
syntax (name := tacFboxCtxAuto)
  "fbox_ctx" (ppSpace ident)? (ppSpace "(" &"keep" " := " "[" ident,* "]" ")")? : tactic
syntax (name := grindFboxCtxExplicit) "fbox_ctx " ident " := " "[" ident,+ "]" : grind
syntax (name := grindFboxCtxAuto)
  "fbox_ctx" (ppSpace ident)? (ppSpace "(" &"keep" " := " "[" ident,* "]" ")")? : grind
syntax (name := tacFunboxCtx) "funbox_ctx" (ppSpace ident)? (" => " "[" ident,+ "]")? : tactic
syntax (name := grindFunboxCtx) "funbox_ctx" (ppSpace ident)? (" => " "[" ident,+ "]")? : grind
syntax (name := tacSliceCongr) "slice_congr" : tactic
syntax (name := grindSliceCongr) "slice_congr" : grind
syntax "ws_congr" : tactic
syntax "ws_congr" : grind
macro_rules
  | `(tactic| ws_congr) => `(tactic| slice_congr)
  | `(grind| ws_congr) => `(grind| slice_congr)
syntax (name := c0StateLensCmd)
  "c0_state_lens! " ident (ppSpace &"on" ppSpace term:max)? (ppSpace c0LensBinder)* (&" where")?
  " [" c0LensField,+ "]" : command
syntax (name := c0StateLensPrivCmd) "private "
  "c0_state_lens! " ident (ppSpace &"on" ppSpace term:max)? (ppSpace c0LensBinder)* (&" where")?
  " [" c0LensField,+ "]" : command
syntax (name := c0StateLensPubCmd) "public "
  "c0_state_lens! " ident (ppSpace &"on" ppSpace term:max)? (ppSpace c0LensBinder)* (&" where")?
  " [" c0LensField,+ "]" : command

end

meta section
open Lean Elab Tactic Command
open Lean.Elab.Tactic.Grind (GrindTactic)

initialize FC.registerProtectedSpatialHead isWsProtectedName
initialize FC.registerFcallPureCloser closeStateLensPureGoalImpl

@[tactic tacFocusSlice] public def evalFocusSlice : Tactic := fun stx => do
  let `(tactic| focus_slice $t:term $[at $h?]?) := stx | throwUnsupportedSyntax
  evalFocusSliceImpl t h?
@[grind_tactic grindFocusSlice] public def evalGrindFocusSlice : GrindTactic := fun stx => do
  let `(grind| focus_slice $t:term $[at $h?]?) := stx | throwUnsupportedSyntax
  evalGrindFocusSliceImpl t h?

@[tactic tacUnfocusSlice] public def evalUnfocusSlice : Tactic := fun stx => do
  let `(tactic| unfocus_slice $[(s' := $st?)]? $[at $h?]?) := stx | throwUnsupportedSyntax
  evalUnfocusSliceImpl st? h?
@[grind_tactic grindUnfocusSlice] public def evalGrindUnfocusSlice : GrindTactic := fun stx => do
  let `(grind| unfocus_slice $[(s' := $st?)]? $[at $h?]?) := stx | throwUnsupportedSyntax
  evalGrindUnfocusSliceImpl st? h?

@[tactic tacFboxCtxExplicit] public def evalFboxCtxExplicit : Tactic := fun stx => do
  let `(tactic| fbox_ctx $h:ident := [$hs,*]) := stx | throwUnsupportedSyntax
  evalFboxCtxImpl h.getId true hs.getElems
@[tactic tacFboxCtxAuto] public def evalFboxCtxAuto : Tactic := fun stx => do
  let `(tactic| fbox_ctx $[$h?]? $[(keep := [$ks,*])]?) := stx | throwUnsupportedSyntax
  evalFboxCtxImpl (h?.map (·.getId) |>.getD `hctx) false (ks.map (·.getElems) |>.getD #[])
@[grind_tactic grindFboxCtxExplicit] public def evalGrindFboxCtxExplicit :
    GrindTactic := fun stx => do
  let `(grind| fbox_ctx $h:ident := [$hs,*]) := stx | throwUnsupportedSyntax
  evalGrindFboxCtxImpl h.getId true hs.getElems
@[grind_tactic grindFboxCtxAuto] public def evalGrindFboxCtxAuto : GrindTactic := fun stx => do
  let `(grind| fbox_ctx $[$h?]? $[(keep := [$ks,*])]?) := stx | throwUnsupportedSyntax
  evalGrindFboxCtxImpl (h?.map (·.getId) |>.getD `hctx) false (ks.map (·.getElems) |>.getD #[])
@[tactic tacFunboxCtx] public def evalFunboxCtx : Tactic := fun stx => do
  let `(tactic| funbox_ctx $[$h?]? $[=> [$outs,*]]?) := stx | throwUnsupportedSyntax
  evalFunboxCtxImpl h? (outs.map (·.getElems) |>.getD #[])
@[grind_tactic grindFunboxCtx] public def evalGrindFunboxCtx : GrindTactic := fun stx => do
  let `(grind| funbox_ctx $[$h?]? $[=> [$outs,*]]?) := stx | throwUnsupportedSyntax
  evalGrindFunboxCtxImpl h? (outs.map (·.getElems) |>.getD #[])

@[tactic tacSliceCongr] public def evalSliceCongr : Tactic := fun _ =>
  evalSliceCongrImpl
@[grind_tactic grindSliceCongr] public def evalGrindSliceCongr : GrindTactic := fun _ =>
  evalGrindSliceCongrImpl

@[frameproc LeanQbe.T.FC.Ext.Ws.Sub] public def wsSubProc : FC.FrameProc := wsSubProcImpl
@[frameproc LeanQbe.T.FC.Ext.Ws.Rest] public def wsRestProc : FC.FrameProc := wsRestProcImpl
@[frameproc LeanQbe.T.FC.Ext.Ws.At] public def wsAtFrameProc : FC.FrameProc :=
  wsAtFrameProcImpl
@[frametproc LeanQbe.T.FC.Ext.Ws.At] public def wsAtTProc : FC.TargetProc := wsAtTProcImpl

@[command_elab c0StateLensCmd, command_elab c0StateLensPrivCmd, command_elab c0StateLensPubCmd]
public def elabC0StateLens : CommandElab := fun stx => match stx with
  | `(c0StateLensCmd| c0_state_lens! $id:ident $[on $stTy?]? $bs* $[where]? [$fs,*]) =>
    elabC0StateLensImpl id stTy? bs fs.getElems none
  | `(c0StateLensPrivCmd| private c0_state_lens! $id:ident $[on $stTy?]? $bs* $[where]? [$fs,*]) =>
    elabC0StateLensImpl id stTy? bs fs.getElems (some false)
  | `(c0StateLensPubCmd| public c0_state_lens! $id:ident $[on $stTy?]? $bs* $[where]? [$fs,*]) =>
    elabC0StateLensImpl id stTy? bs fs.getElems (some true)
  | _ => throwUnsupportedSyntax

end
end LeanQbe.T.FC.Ext
