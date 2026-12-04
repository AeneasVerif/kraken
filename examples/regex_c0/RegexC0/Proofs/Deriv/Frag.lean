module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import RegexC0.Proofs.Deriv.Inv

/-!
# `RegexC0.Proofs.Deriv.Frag`: named fragments of `rx_deriv_body`

The `rx_frag%` command, the loop fragments and the loop invariant `LoopP`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace RegexC0

open Std LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 RegexSpec
open scoped LeanQbe.T.FC

namespace Deriv

/-! ## Fragments of `rx_deriv_body`

`rx_frag% n := f "path"` defines `n` as a sub-program of the C0 body `f`, abstracted over the
variables it uses. The path walks through the straight-line code (`let_`, `load` and `store` are
followed automatically): `t`/`e` take the then/else arm of a `jnz`, `b` enters the first block of
a `group` and `k` its entry, `B`/`K` stop at the block function/entry function of a `group`;
the empty rest of the path stops at the current node. -/

meta section
open Lean Elab Command Meta

private partial def rxFrag {α : Type} (e : Lean.Expr) (path : List Char) (k : Lean.Expr → MetaM α) :
    MetaM α := do
  let e := e.headBeta
  let hd := e.getAppFn.constName?
  let lam1 (f : Lean.Expr) (k' : Lean.Expr → MetaM α) : MetaM α := do
    match f.headBeta with
    | .lam n ty b _ => withLocalDeclD n ty fun x => k' (b.instantiate1 x)
    | f => throwError "rxFrag: expected a binder, got {f}"
  match path, hd with
  | 'p' :: ps, _ => lam1 e fun b => rxFrag b ps k
  | [], _ => k e
  | _, some ``LeanQbe.T.Expr.let_ | _, some ``LeanQbe.T.Expr.load =>
    lam1 e.appArg! fun b => rxFrag b path k
  | _, some ``LeanQbe.T.Expr.store => rxFrag e.appArg! path k
  | 't' :: ps, some ``LeanQbe.T.Expr.jnz => rxFrag (e.getArg! (e.getAppNumArgs - 2)) ps k
  | 'e' :: ps, some ``LeanQbe.T.Expr.jnz => rxFrag e.appArg! ps k
  | 'g' :: _, some ``LeanQbe.T.Expr.group => k e
  | 'B' :: _, some ``LeanQbe.T.Expr.group => k (e.getArg! (e.getAppNumArgs - 2))
  | 'K' :: _, some ``LeanQbe.T.Expr.group => k e.appArg!
  | 'k' :: ps, some ``LeanQbe.T.Expr.group => lam1 e.appArg! fun b => rxFrag b ps k
  | 'b' :: ps, some ``LeanQbe.T.Expr.group =>
    lam1 (e.getArg! (e.getAppNumArgs - 2)) fun bl => do
      -- `Blocks.cons blk Blocks.nil`
      lam1 (bl.getArg! (bl.getAppNumArgs - 2)) fun b => rxFrag b ps k
  | _, _ => throwError "rxFrag: cannot follow {path} at {e.getAppFn}"

elab "rx_frag% " n:ident " := " c:ident path:str : command => liftTermElabM do
  let info ← getConstInfoDefn (← realizeGlobalConstNoOverload c)
  let f := (mkAppN info.value #[mkConst ``LeanQbe.T.Val, mkConst ``LeanQbe.T.Cont]).headBeta
  let val ← rxFrag f ('p' :: path.getString.toList) fun e => do
    let fvs := (← getLCtx).getFVars.filter fun x => e.containsFVar x.fvarId!
    mkLambdaFVars fvs e
  addDecl (.defnDecl (mkDefinitionValEx n.getId [] (← inferType val) val .abbrev .safe [n.getId]))
    (forceExpose := true)

end

rx_frag% RegexC0.derivLoopBlocks := rx_deriv_body "eB"

/-- The loop invariant, indexed by the measure. The buffer words are read through the pointers of
the initial context `cx` (the loop uses the pointers loaded at entry; `Grows` keeps them). -/
public abbrev LoopP (c : BitVec 64) (cx : RxCtx) (p s : Nat)
    (ws tbs dcs fss vss : List (BitVec 64)) (R : Mem 64 → Prop) :
    Nat → Tup Val [i64, i64] → Mem 64 → Prop :=
  fun n xs ml => match xs with
  | (fsp, vsp, ()) => ∃ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (k : DCf),
    LoopSt cx ws tbs dcs fss vss p s cx' ws' hts' tbs' dcs' fss' vss' k fsp.toNat vsp.toNat ∧
      k.w = n ∧
      (Eq (cx'.At c) ⋆ array64 cx.ar ws' ⋆ array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ array64 cx.dc dcs' ⋆ array64 cx.fs fss' ⋆ array64 cx.vs vss' ⋆ R)) ml

rx_frag% RegexC0.fragP0B := rx_deriv_body "ebteeetB"
rx_frag% RegexC0.fragP0K := rx_deriv_body "ebteeetK"
rx_frag% RegexC0.fragP1 := rx_deriv_body "ebteeeeg"

end Deriv

end RegexC0
