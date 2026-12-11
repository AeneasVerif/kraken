module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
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

@[expose] public section

/-- Shared static + post-prefix loop state passed from `iter_*` into `p0_*` and `p1_*`. -/
structure SplitCtx (c s p : BitVec 64) (cx : RxCtx)
    (ws hts tbs dcs fss vss : List (BitVec 64)) (R : Mem 64 → Prop)
    (cx' hs1 : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (Ks : List DCtx)
    (fsp vsp xw tw aw bw sl : BitVec 64) (x ph : Nat) (m1 : Mem 64) : Prop where
  hinv : Inv cx ws hts
  htbl : tbs.length = tcapOf cx
  hdcl : dcs.length = 3 * (cmaskOf cx + 1)
  hfsl : fss.length = 2 * kcapOf cx
  hvsl : vss.length = kcapOf cx
  hsn : s.toNat < nOf cx
  hinv' : Inv cx' ws' hts'
  hg : Grows cx ws cx' ws'
  htl' : tbs'.length = tbs.length
  hdl' : dcs'.length = dcs.length
  hfl' : fss'.length = fss.length
  hvl' : vss'.length = vss.length
  hco' : CacheOk ws' (nOf cx') dcs'
  hwl' : ws'.length = 4 * capOf cx'
  hcap' : capOf cx' < 2 ^ 40
  hncap' : nOf cx' ≤ capOf cx'
  hkc' : kcapOf cx' = kcapOf cx
  hcc' : cmaskOf cx' = cmaskOf cx
  hkl : kcapOf cx < 2 ^ 40
  hcl : cmaskOf cx < 2 ^ 40
  hfsl' : fss'.length = 2 * cx.h.kcap.toNat
  hvsl' : vss'.length = cx.h.kcap.toNat
  hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1)
  hwl'' : ws'.length = 4 * cx'.h.cap.toNat
  hkk : cx'.h.kcap = cx.h.kcap
  hfrl : (ctxsFr Ks).length + (0 + 1) = fsp.toNat
  hfk : fsp.toNat ≤ kcapOf cx
  hvk : vsp.toNat ≤ kcapOf cx
  hfm : FsMem fss' (ctxsFr Ks ++ [(x, ph)])
  htop : wd fss' (2 * (ctxsFr Ks).length) = (x, ph).fst ∧
    wd fss' (2 * (ctxsFr Ks).length + 1) = (x, ph).snd
  hm1 : (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
      (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
      (array64 cx.vs vss' ⋆ R))))))) m1
  hi1' : Inv hs1 ws' hts'
  hg1' : Grows cx' ws' hs1 ws'
  hn1 : nOf hs1 = nOf cx'
  ho1 : oomOf hs1 = oomOf cx'
  hgA1 : Grows cx ws hs1 ws'
  har1 : hs1.ar = cx.ar
  hht1 : hs1.ht = cx.ht
  htb1 : hs1.tb = cx.tb
  hkc2 : fsp.toNat + 2 ≤ kcapOf cx
  hvc2 : vsp.toNat + 1 ≤ kcapOf cx
  hX : xw.toNat = x
  hxn : xw.toNat < 2 ^ 40
  hxl : 4 * xw.toNat + 3 < ws'.length
  ht0 : tw.toNat = wd ws' (4 * x)
  ha0 : aw.toNat = wd ws' (4 * x + 1)
  hb0 : bw.toNat = wd ws' (4 * x + 2)
  hslot : sl.toNat ≤ cmaskOf cx
  hg0 : (3#64 * sl * 8#64).toNat / 8 < dcs'.length
  hg1 : ((3#64 * sl + 1#64) * 8#64).toNat / 8 < dcs'.length
  hg2 : ((3#64 * sl + 2#64) * 8#64).toNat / 8 < dcs'.length
  hnode : NodeOk ws' x
  hx : x < nOf cx'

/-- Phase-0 obligations/continuations at the `fragP0*` split point. -/
structure P0Cont (c s p : BitVec 64) (cx : RxCtx)
    (ws tbs dcs fss vss : List (BitVec 64)) (R : Mem 64 → Prop)
    (J : Cont [i64, i64]) (hs1 : RxCtx)
    (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (Ks : List DCtx)
    (f v : BitVec 64) (y : Nat) : Prop where
  hvl0 : (ctxsVl Ks).length = v.toNat
  hvm : VsMem vss' (DCf.run Ks (.pend y)).vl
  hok1 : (DCf.run Ks (.pend y)).Ok hs1 ws' p.toNat s.toNat
  hret : ∀ (V : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
      (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
      dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 → Cor hs2 ws2 p.toNat y V.toNat →
      vs2 = vss'.set v.toNat V → (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆
      (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆ (array64 cx.dc dcs2 ⋆
      (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 → J (f - 1#64, v + 1#64, ()) m2
  hexp : ∀ (c0 : Nat) (rest : List Nat) (fssN : List (BitVec 64)) (F : BitVec 64) (m2 : Mem 64),
      kids ws' y = c0 :: rest →
      FsMem fssN (ctxsFr Ks ++ (y, 1) :: rest.reverse.map (fun r => (r, 0)) ++ [(c0, 0)]) →
      fssN.length = fss.length → F.toNat = (ctxsFr Ks).length + 2 + rest.length →
      (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆
      (array64 cx.dc dcs' ⋆ (array64 cx.fs fssN ⋆ (array64 cx.vs vss' ⋆ R))))))) m2 →
      J (F, v, ()) m2

/-- Phase-1 obligations/continuations at the `fragP1` split point. -/
structure P1Cont (c p : BitVec 64) (cx : RxCtx)
    (tbs dcs fss vss : List (BitVec 64)) (R : Mem 64 → Prop)
    (J : Cont [i64, i64]) (hs1 : RxCtx)
    (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (Ks : List DCtx)
    (fsp vsp : BitVec 64) (x : Nat) (vals : List Nat) : Prop where
  hkne : ¬ kids ws' x = []
  hvll : (ctxsVl Ks).length + vals.length = vsp.toNat
  hvm : VsMem vss' (ctxsVl Ks ++ vals)
  hx1 : x < nOf hs1
  hall1 : AllCor hs1 ws' p.toNat (kids ws' x) vals
  htg : 3 ≤ wd ws' (4 * x) ∧ wd ws' (4 * x) ≤ 7
  hret : ∀ (V F' VS : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
      (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
      dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 → Cor hs2 ws2 p.toNat x V.toNat →
      vs2 = vss'.set (ctxsVl Ks).length V → F'.toNat = (ctxsFr Ks).length →
      VS.toNat = (ctxsVl Ks).length + 1 → (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆
      (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆ (array64 cx.dc dcs2 ⋆
      (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 → J (F', VS, ()) m2

end

end Deriv

end RegexC0
