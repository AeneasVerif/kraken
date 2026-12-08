module

import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Std
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# framecalc v2: a toy container through the public API only (gate G3)

A word stack `stk a [x₀, x₁, …]` with a `frameproc` that pops the head when a target asks for a
word inside the stack, and a pair with a `@[framecalc →]` rule and its `repack`.
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

section

namespace FCToyTest

opaque word : BitVec 64 → Nat → Mem 64 → Prop

def stk (a : BitVec 64) : List Nat → Mem 64 → Prop
  | [] => emp
  | x :: xs => word a x ⋆ stk (a + 8) xs

theorem stk_cons (a : BitVec 64) (x : Nat) (xs : List Nat) :
    stk a (x :: xs) = (word a x ⋆ stk (a + 8) xs) := rfl

/-- A pair, opened by a forward rule; `pair_close` is its repack. -/
def pair (a : BitVec 64) (x y : Nat) : Mem 64 → Prop := word a x ⋆ word (a + 8) y

theorem pair_close (a : BitVec 64) (x y : Nat) (m : Mem 64) (h : (word a x ⋆ word (a + 8) y) m) :
    pair a x y m := h

@[framecalc → repack := pair_close]
theorem pair_open (a : BitVec 64) (x y : Nat) (m : Mem 64) (h : pair a x y m) :
    (word a x ⋆ word (a + 8) y) m := h

end FCToyTest

end

namespace FCToyTest

open Lean Meta in
/-- Pop the head of a stack whose list is a literal cons, when the target is a `word`. -/
@[local frameproc FCToyTest.stk] meta def stkPop : FC.FrameProc := fun inp => do
  unless (← instantiateMVars inp.tgt).isAppOf ``word do return .noProgress
  let #[a, l] := inp.src.getAppArgs | return .noProgress
  let some (x, xs) := l.listLit?.bind (fun (_, es) => match es with
      | e :: es => some (e, es)
      | [] => none) |>.map (fun (e, es) => (e, es)) | return .noProgress
  let xsE ← mkListLit (mkConst ``Nat) xs
  let eq ← mkAppM ``stk_cons #[a, x, xsE]
  let some (_, _, rhs) := (← inferType eq).eq? | return .noProgress
  let sc ← FC.getSC
  let fold : FC.Fold := fun outs => do
    let #[w, rest] := outs | return none
    unless w.isAppOf ``word && rest.isAppOf ``stk do return none
    let #[a', x'] := w.getAppArgs.extract 0 2 | return none
    let #[_, xs'] := rest.getAppArgs | return none
    let eq ← mkAppM ``stk_cons #[a', x', xs']
    let some (_, lhs, rhs) := (← inferType eq).eq? | return none
    let imp ← withLocalDeclD `m sc.memTy fun m => do
      withLocalDeclD `h (mkApp rhs m) fun hh => do
        mkLambdaFVars #[m, hh] (← mkEqMPR (← mkCongrFun eq m) hh)
    return some (lhs, imp, #[])
  return .rewrite rhs eq m!"pop {inp.src}" fold

-- The proc fires three times; addresses `a + 8 + 8` meet `a + 16` in the E-graph.
theorem toy_pop3 (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop) (h : (stk a [1, 2, 3] ⋆ R) m) :
    ∃ (v : Nat) (F : Mem 64 → Prop), (word (a + 16) v ⋆ F) m := by
  framecalc

-- The forward rule opens the pair.
theorem toy_pair_open (m : Mem 64) (a : BitVec 64) (h : pair a 1 2 m) :
    ∃ F : Mem 64 → Prop, (word (a + 8) 2 ⋆ F) m := by
  framecalc

-- Repack through the session API: frame the second word, change it, repack into the pair.
local syntax (name := toyRepackTerm) "toy_repack" : term

open Lean Meta Elab Term in
@[local term_elab toyRepackTerm] meta def elabToyRepack : TermElab := fun _ _ => do
  let lctx ← getLCtx
  let some m := lctx.findFromUserName? `m | throwError "no m"
  let some a := lctx.findFromUserName? `a | throwError "no a"
  let some h := lctx.findFromUserName? `h | throwError "no h"
  let goalTy ← mkAppM ``pair #[a.toExpr, mkNatLit 1, mkNatLit 2, m.toExpr]
  let root ← mkFreshExprSyntheticOpaqueMVar goalTy
  let residual ← FC.runSession root.mvarId! {} do
    let RTy ← FC.withCtx do mkArrow (← inferType m.toExpr) (mkSort .zero)
    let F ← FC.newUnknown RTy `F
    let tgt ← FC.withCtx do
      let a8 ← mkAppM ``HAdd.hAdd #[a.toExpr, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit 8]]
      mkAppM ``Std.ExtHashMap.sep #[← mkAppM ``word #[a8, mkNatLit 2], F]
    let sub ← FC.newUnknown (mkApp tgt m.toExpr) `h_sub (kind := .syntheticOpaque)
    let steps ← FC.frameTaskGoal sub.mvarId! (some h.toExpr)
    -- the "changed" heap is the framed heap itself: repack must give back `pair a 1 2 m`
    FC.repackIn steps sub
  unless residual.isEmpty do throwError "unexpected residual goals"
  instantiateMVars root

theorem toy_pair_repack (m : Mem 64) (a : BitVec 64) (h : pair a 1 2 m) : pair a 1 2 m := toy_repack


#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``toy_pop3, ``toy_pair_open, ``toy_pair_repack]
end FCToyTest
