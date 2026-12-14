/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Term
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Logic.FrameCalc.HypFrameTactics

/-!
# FrameCalc V2.10b In-Place Spatial Algebra Syntax (`HypFrameSyntax`)

Thin syntax facade exporting:
* `sep_perm!`, `fperm!`, and term-mode `fperm% hm` / `fperm!% hm`
* `fsep_apply [lem₁, ...] at hm` and `fsep_apply! [lem₁, ...] at hm`
* `ffocus [p₁, ..., pₖ] at hm (as F | as (F, hF))?` and `funfocus F (at hm | at *)?`
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.HypFrame

public section

declare_syntax_cat fsepItem
syntax (unicode("← ", "<- "))? ("* ")? term : fsepItem

declare_syntax_cat ffocusAs
syntax (name := fcFocusAsOne) ident : ffocusAs
syntax (name := fcFocusAsPair) "(" ident "," ident ")" : ffocusAs

declare_syntax_cat funfocusLoc
syntax (name := fcUnfocusLocIdent) ident : funfocusLoc
syntax (name := fcUnfocusLocStar) "*" : funfocusLoc

/-- Close a `P = Q` / `P m = Q m` / `P m ↔ Q m` `⋆`-permutation goal with `FastPropBv` affine
pointer congruence and `bytes`/`Eq` bridging (zero `Meta.Grind`). -/
syntax (name := tacSepPermBang) "sep_perm!" (ppSpace colGt "[" ident,* "]")? : tactic
syntax (name := grindSepPermBang) "sep_perm!" (ppSpace colGt "[" ident,* "]")? : grind

/-- Close `Q m` (or `m =*> Q` / `∃ F, (Q ⋆ F) m` / `P = Q`) by `O(N)` `SepTree` permutation plus
`FastPropBv` affine pointer congruence and `bytes`/`Eq` bridging (zero `Meta.Grind`). -/
syntax (name := tacFpermBang) "fperm!" (ppSpace colGt "[" ident,* "]")?
  (ppSpace colGt term)? : tactic
syntax (name := grindFpermBang) "fperm!" (ppSpace colGt "[" ident,* "]")?
  (ppSpace colGt term)? : grind

/-- Term-mode `O(N)` kernel-safe `⋆`-permutation proof from `h` (zero `Meta.Grind` spinup). -/
syntax (name := termFperm) "fperm%" (ppSpace colGt "[" ident,* "]")? ppSpace colGt term:max : term

/-- Term-mode `O(N)` kernel-safe `⋆`-permutation proof with `FastPropBv` affine pointer congruence
and `bytes`/`Eq` bridging (zero `Meta.Grind`). -/
syntax (name := termFpermBang) "fperm!%" (ppSpace colGt "[" ident,* "]")?
  ppSpace colGt term:max : term

/-- Apply spatial lemmas (framed implications, unframed implications via `sep_imp_l`, or spatial
equalities `P = Q` / `←`) in place to matching atoms buried inside `hm` (zero `Meta.Grind`). -/
syntax (name := tacFsepApply) "fsep_apply" ppSpace "[" fsepItem,* "]" " at " ident : tactic
syntax (name := grindFsepApply) "fsep_apply" ppSpace "[" fsepItem,* "]" " at " ident : grind

/-- Exhaustive variant of `fsep_apply`: applies each lemma repeatedly to all matching atoms in `hm`
until fixed point (zero `Meta.Grind`). -/
syntax (name := tacFsepApplyBang) "fsep_apply!" ppSpace "[" fsepItem,* "]" " at " ident : tactic
syntax (name := grindFsepApplyBang) "fsep_apply!" ppSpace "[" fsepItem,* "]" " at " ident : grind

/-- Zero-declaration in-place focusing: matches `[p₁, ..., pₖ]` (supporting `_` holes and
`FastPropBv` affine address folding) inside `hm` and hides the remaining atoms behind a fresh
opaque `F : Mem → Prop` with equality `hF : F = <rest>`. -/
syntax (name := tacFfocus) "ffocus" ppSpace "[" term,* "]" " at " ident
  (ppSpace &"as" ppSpace ffocusAs)? : tactic
syntax (name := grindFfocus) "ffocus" ppSpace "[" term,* "]" " at " ident
  (ppSpace &"as" ppSpace ffocusAs)? : grind

/-- Restore a focused opaque frame `F` via its defining equality `hF` in `O(1)`. -/
syntax (name := tacFunfocus) "funfocus" ppSpace ident (" at " funfocusLoc)? : tactic
syntax (name := grindFunfocus) "funfocus" ppSpace ident (" at " funfocusLoc)? : grind

end

meta section

open Lean Elab Tactic Term
open Lean.Elab.Tactic.Grind (GrindTactic)
open _root_.FC.HypFrame

@[tactic tacSepPermBang] public def evalTacSepPermBang : Tactic := evalTacSepPermBangImpl
@[grind_tactic grindSepPermBang] public def evalGrindSepPermBang : GrindTactic :=
  evalGrindSepPermBangImpl
@[tactic tacFpermBang] public def evalTacFpermBang : Tactic := evalTacFpermBangImpl
@[grind_tactic grindFpermBang] public def evalGrindFpermBang : GrindTactic := evalGrindFpermBangImpl
@[term_elab termFperm] public def elabTermFperm : TermElab := elabTermFpermImpl false
@[term_elab termFpermBang] public def elabTermFpermBang : TermElab := elabTermFpermImpl true
@[tactic tacFsepApply] public def evalTacFsepApply : Tactic := evalTacFsepApplyImpl false
@[tactic tacFsepApplyBang] public def evalTacFsepApplyBang : Tactic := evalTacFsepApplyImpl true
@[grind_tactic grindFsepApply] public def evalGrindFsepApply : GrindTactic :=
  evalGrindFsepApplyImpl false
@[grind_tactic grindFsepApplyBang] public def evalGrindFsepApplyBang : GrindTactic :=
  evalGrindFsepApplyImpl true
@[tactic tacFfocus] public def evalTacFfocus : Tactic := evalTacFfocusImpl
@[grind_tactic grindFfocus] public def evalGrindFfocus : GrindTactic := evalGrindFfocusImpl
@[tactic tacFunfocus] public def evalTacFunfocus : Tactic := evalTacFunfocusImpl
@[grind_tactic grindFunfocus] public def evalGrindFunfocus : GrindTactic := evalGrindFunfocusImpl

end

end LeanQbe.T.FC.HypFrame
