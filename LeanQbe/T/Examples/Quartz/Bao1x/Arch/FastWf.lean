/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
meta import Lean
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Baochip-1x Unified Shared Combinators, `bindQFns`, & O(N) `fast_quartz_wf`
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf`)

Zero-invalidation foundation module (Step A0 staging per Spec v2 §2) providing:
1. **Shared Hardware Combinators + `*_rel` Parametricity Lemmas:**
   `qRegEn`, `qRegRst`, `qRegEnRst`, `qStepUpDownSat`, `qStepDownReload`, `selectByte32`,
   `qRotlConst`, `qPriorityFlow`, and `qMapArrayAuto` (deriving index width & bound from `len`).
2. **Canonical Modular `QFns` Composition:**
   `bindQFns`, `bindQFns_interp`, `QFnsRel.bindWeak`, `QFnsRel.bindClosed` (single source of truth).
3. **Unified `fast_quartz_wf` Tactic:**
   Merges `FastCsrWf` and `FastCoreWf` into one O(N) kernel-checked PHOAS `.Wf` proof builder
   supporting both `letFn` telescopes and pre-populated `Γf` (after `QFnsRel.bindClosed`).

Strictly RTL combinators, `bindQFns`, and `<= std3` `.Wf` infrastructure; zero warnings.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

@[expose] public section

/-! ## 1. Shared Hardware Combinators (`QExpr` / `QEExpr`) -/

section Combinators
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Clock-enabled register update (`en ? nxt : cur`). -/
@[reducible] def qRegEn {t : QType} (en : QExpr var fn .bool)
    (cur nxt : QExpr var fn t) : QExpr var fn t :=
  (quartz| if $en then $nxt else $cur)

/-- Synchronous-reset register update (`rst ? rstVal : nxt`). -/
@[reducible] def qRegRst {t : QType} (rst : QExpr var fn .bool)
    (rstVal nxt : QExpr var fn t) : QExpr var fn t :=
  (quartz| if $rst then $rstVal else $nxt)

/-- Synchronous-reset + clock-enable register update (`rst ? rstVal : en ? nxt : cur`). -/
@[reducible] def qRegEnRst {t : QType} (rst en : QExpr var fn .bool)
    (rstVal cur nxt : QExpr var fn t) : QExpr var fn t :=
  (quartz| if $rst then $rstVal else if $en then $nxt else $cur)

/-- Saturating `w`-bit up/down counter with synchronous reset (`0..maxVal`). -/
@[reducible] def qStepUpDownSat {w : Nat} (maxVal : BitVec w)
    (rst inc dec : QExpr var fn .bool) (cnt : QExpr var fn (.bits w)) :
    QExpr var fn (.bits w) :=
  (quartz|
    if $rst then 0#w
    else if $inc && $dec then $cnt
    else if $inc && ($cnt != const(maxVal)) then $cnt + 1#w
    else if $dec && ($cnt != 0#w) then $cnt - 1#w
    else $cnt)

/-- Down-counter reloading `reloadVal` on `0` with synchronous reset to `rstVal`. -/
@[reducible] def qStepDownReload {w : Nat} (rst : QExpr var fn .bool)
    (rstVal reloadVal cnt : QExpr var fn (.bits w)) : QExpr var fn (.bits w) :=
  (quartz| if $rst then $rstVal else if $cnt == 0#w then $reloadVal else $cnt - 1#w)

/-- 4-way byte selector `w[8 * bs +: 8]`. -/
@[reducible] def selectByte32 (bs : QExpr var fn (.bits 2)) (w : QExpr var fn (.bits 32)) :
    QExpr var fn (.bits 8) :=
  qMux4 bs (quartz| ($w)[7:0]) (quartz| ($w)[15:8]) (quartz| ($w)[23:16]) (quartz| ($w)[31:24])

/-- Constant-distance left rotation by `k` bits on a `w`-bit vector (`0 < k < w`). -/
@[reducible] def qRotlConst {w : Nat} (k : Nat) (x : QExpr var fn (.bits w)) :
    QExpr var fn (.bits w) :=
  let k' := k % w
  if 0 < k' ∧ k' < w then
    let lo : QExpr var fn (.bits (w - k')) := .unop (.slice 0 (w - k')) x
    let hi : QExpr var fn (.bits k') := .unop (.slice (w - k') k') x
    let rot : QExpr var fn (.bits (k' + (w - k'))) := .binop .app hi lo
    .unop (.resize false) rot
  else x

/-- Generic priority-ordered flow arbiter (head = highest priority).
Returns `(anyValid, highestPriorityPayload)`. -/
@[reducible] def qPriorityFlow {t : QType} (defaultVal : QExpr var fn t) :
    List (QExpr var fn .bool × QExpr var fn t) → QExpr var fn (.pair .bool t)
  | [] => (quartz| (false, $defaultVal))
  | [(v, p)] => (quartz| ($v, $p))
  | (v, p) :: rest =>
    let tail := qPriorityFlow defaultVal rest
    (quartz| ($v || ($tail).1, if $v then $p else ($tail).2))

/-- Index bit-width needed to address an array of length `len` (`≥ 1`). -/
@[reducible] def arrayIdxWidth (len : Nat) : Nat :=
  if len ≤ 1 then 1 else Nat.log2 (len - 1) + 1

/-- Apply `updElem` to every element `0..len-1` of `QType.array t len`, deriving both index width
and iteration count automatically from `len`. -/
def qMapArrayAuto {t : QType} {len : Nat}
    (updElem : Nat → QExpr var fn t → QEExpr var fn t)
    (arr : QExpr var fn (.array t len)) : QEExpr var fn (.array t len) :=
  qMapArray (arrayIdxWidth len) updElem len arr

end Combinators

/-! ## 2. Parametricity (`*_rel`) Lemmas for Shared Combinators (`<= std3`) -/

section CombinatorRel
variable {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
variable {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}

theorem qRegEn_rel {t : QType} {e1 e2 c1 c2 n1 n2 : _}
    (he : QExprRel Γv Γf e1 e2) (hc : QExprRel Γv Γf c1 c2) (hn : QExprRel Γv Γf n1 n2) :
    QExprRel Γv Γf (qRegEn (t := t) e1 c1 n1) (qRegEn (t := t) e2 c2 n2) :=
  .ite he hn hc

theorem qRegRst_rel {t : QType} {r1 r2 rv1 rv2 n1 n2 : _}
    (hr : QExprRel Γv Γf r1 r2) (hrv : QExprRel Γv Γf rv1 rv2) (hn : QExprRel Γv Γf n1 n2) :
    QExprRel Γv Γf (qRegRst (t := t) r1 rv1 n1) (qRegRst (t := t) r2 rv2 n2) :=
  .ite hr hrv hn

theorem qRegEnRst_rel {t : QType} {r1 r2 e1 e2 rv1 rv2 c1 c2 n1 n2 : _}
    (hr : QExprRel Γv Γf r1 r2) (he : QExprRel Γv Γf e1 e2)
    (hrv : QExprRel Γv Γf rv1 rv2) (hc : QExprRel Γv Γf c1 c2) (hn : QExprRel Γv Γf n1 n2) :
    QExprRel Γv Γf (qRegEnRst (t := t) r1 e1 rv1 c1 n1) (qRegEnRst (t := t) r2 e2 rv2 c2 n2) :=
  .ite hr hrv (.ite he hn hc)

theorem qStepUpDownSat_rel {w : Nat} (maxVal : BitVec w) {r1 r2 i1 i2 d1 d2 c1 c2 : _}
    (hr : QExprRel Γv Γf r1 r2) (hi : QExprRel Γv Γf i1 i2)
    (hd : QExprRel Γv Γf d1 d2) (hc : QExprRel Γv Γf c1 c2) :
    QExprRel Γv Γf (qStepUpDownSat maxVal r1 i1 d1 c1) (qStepUpDownSat maxVal r2 i2 d2 c2) := by
  unfold qStepUpDownSat
  repeat (first | exact hr | exact hi | exact hd | exact hc | constructor)

theorem qStepDownReload_rel {w : Nat} {r1 r2 rv1 rv2 rl1 rl2 c1 c2 : _}
    (hr : QExprRel Γv Γf r1 r2) (hrv : QExprRel Γv Γf rv1 rv2)
    (hrl : QExprRel Γv Γf rl1 rl2) (hc : QExprRel Γv Γf c1 c2) :
    QExprRel Γv Γf (qStepDownReload (w := w) r1 rv1 rl1 c1) (qStepDownReload (w :=
      w) r2 rv2 rl2 c2) := by
  unfold qStepDownReload
  repeat (first | exact hr | exact hrv | exact hrl | exact hc | constructor)

theorem selectByte32_rel {b1 b2 w1 w2 : _}
    (hb : QExprRel Γv Γf b1 b2) (hw : QExprRel Γv Γf w1 w2) :
    QExprRel Γv Γf (selectByte32 b1 w1) (selectByte32 b2 w2) := by
  unfold selectByte32 qMux4
  repeat (first | exact hb | exact hw | constructor)

theorem qRotlConst_rel {w : Nat} (k : Nat) {x1 x2 : QExpr _ _ (.bits w)}
    (hx : QExprRel Γv Γf x1 x2) :
    QExprRel Γv Γf (qRotlConst (w := w) k x1) (qRotlConst (w := w) k x2) := by
  unfold qRotlConst
  by_cases hc : 0 < k % w ∧ k % w < w
  · simp only [hc]
    repeat (first | exact hx | constructor)
  · simp only [hc, ↓reduceIte]
    exact hx

theorem qMapArrayAuto_rel {t : QType} {len : Nat}
    {u1 : Nat → QExpr var1 fn1 t → QEExpr var1 fn1 t}
    {u2 : Nat → QExpr var2 fn2 t → QEExpr var2 fn2 t}
    (hu : ∀ {Γv' : QVarCtx var1 var2} (i : Nat) {x1 x2},
      QExprRel Γv' Γf x1 x2 → QEExprRel Γv' Γf (u1 i x1) (u2 i x2))
    {a1 : QExpr var1 fn1 (.array t len)} {a2 : QExpr var2 fn2 (.array t len)}
    (ha : QExprRel Γv Γf a1 a2) :
    QEExprRel Γv Γf (qMapArrayAuto u1 a1) (qMapArrayAuto u2 a2) :=
  qMapArray_rel (arrayIdxWidth len) (fun k => hu k) len ha

end CombinatorRel

/-! ## 3. Canonical Modular `QFns` Composition (`bindQFns`, `bindWeak`, `bindClosed`) -/

/-- Splice any child `QFns` telescope as a local `letFn` into a parent `QFns` telescope
without duplicating or unfolding the child body. -/
def bindQFns {var : QType → Type} {fn : QType → QType → Type} {fa fb a b : QType}
    (sub : QFns var fn fa fb) (cont : fn fa fb → QFns var fn a b) : QFns var fn a b :=
  match sub with
  | .letFn fnH argH body rest => .letFn fnH argH body (fun f => bindQFns (rest f) cont)
  | .retFn fnH argH body      => .letFn fnH argH body cont

/-- Denotational semantics of `bindQFns`. -/
theorem bindQFns_interp {fa fb a b : QType}
    (sub : QFns QType.interp QType.interpFn fa fb)
    (cont : QType.interpFn fa fb → QFns QType.interp QType.interpFn a b)
    (x : a.interp) :
    (bindQFns sub cont).interp x = (cont sub.interp).interp x := by
  induction sub with
  | letFn fnH argH body rest ih =>
    simp only [bindQFns, QFns.interp]
    exact ih (fun v => (body v).interp)
  | retFn _ _ _ => rfl

/-- Modular `QFnsRel` preservation for `bindQFns` under context weakening. -/
theorem QFnsRel.bindWeak {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γs Γf : QFnCtx fn1 fn2} {fa fb a b : QType}
    {s1 : QFns var1 fn1 fa fb} {s2 : QFns var2 fn2 fa fb}
    (hs : QFnsRel Γs s1 s2)
    (hsub : ∀ p, p ∈ Γs → p ∈ Γf)
    {c1 : fn1 fa fb → QFns var1 fn1 a b} {c2 : fn2 fa fb → QFns var2 fn2 a b}
    (hc : ∀ f1 f2, QFnsRel (⟨(fa, fb), (f1, f2)⟩ :: Γf) (c1 f1) (c2 f2)) :
    QFnsRel Γf (bindQFns s1 c1) (bindQFns s2 c2) := by
  induction hs generalizing Γf with
  | letFn fnH argH hbody _ ih =>
    refine .letFn fnH argH (fun x1 x2 => (hbody x1 x2).mono (fun _ h => h) hsub) ?_
    intro f1 f2
    refine ih f1 f2 (fun p hp => ?_) (fun g1 g2 => ?_)
    · cases hp with
      | head => exact .head _
      | tail _ hp' => exact .tail _ (hsub _ hp')
    · exact (hc g1 g2).mono (fun q hq => by
        cases hq with
        | head => exact .head _
        | tail _ hq' => exact .tail _ (.tail _ hq'))
  | retFn fnH argH hbody =>
    exact .letFn fnH argH (fun x1 x2 => (hbody x1 x2).mono (fun _ h => h) hsub) hc

/-- Convenience corollary for closed child modules (`QFns.Wf`). -/
theorem QFnsRel.bindClosed {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf : QFnCtx fn1 fn2} {fa fb a b : QType}
    {sub : ∀ var fn, QFns var fn fa fb} (hsub : QFns.Wf sub)
    {c1 : fn1 fa fb → QFns var1 fn1 a b} {c2 : fn2 fa fb → QFns var2 fn2 a b}
    (hc : ∀ f1 f2, QFnsRel (⟨(fa, fb), (f1, f2)⟩ :: Γf) (c1 f1) (c2 f2)) :
    QFnsRel Γf (bindQFns (sub var1 fn1) c1) (bindQFns (sub var2 fn2) c2) :=
  QFnsRel.bindWeak (hsub var1 var2 fn1 fn2) (fun _ h => nomatch h) hc

end

/-! ## 4. Unified O(N) Kernel-Checked `fast_quartz_wf` Tactic (`FastCsrWf` ∪ `FastCoreWf`) -/

meta section UnifiedFastWf
open Lean Meta Elab Tactic

private structure FastVarEntry where
  fvar1    : FVarId
  elem     : Lean.Expr
  tailList : Lean.Expr

private structure FastFnEntry where
  fvar1    : FVarId
  elem     : Lean.Expr
  tailList : Lean.Expr

private def mkFastVarMem (vElemTy : Lean.Expr) (ctx : List FastVarEntry) (target : FVarId)
  : MetaM Lean.Expr := do
  let some tEntry := ctx.find? (·.fvar1 == target) | throwError "fast_quartz_wf: unbound PHOAS var"
  let rec go : List FastVarEntry → MetaM Lean.Expr
    | [] => throwError "fast_quartz_wf: unreachable"
    | e :: rest =>
      if e.fvar1 ==
        target then return mkApp3 (mkConst ``List.Mem.head [Level.zero]) vElemTy e.elem e.tailList
      else do
        let hSub ← go rest
        return mkAppN (mkConst ``List.Mem.tail [Level.zero]) #[vElemTy, tEntry.elem, e.elem,
          e.tailList, hSub]
  go ctx

private def mkFastFnMem (fElemTy : Lean.Expr) (ctx : List FastFnEntry) (target : FVarId)
  : MetaM Lean.Expr := do
  let some tEntry := ctx.find? (·.fvar1 == target) | throwError "fast_quartz_wf: unbound PHOAS fn"
  let rec go : List FastFnEntry → MetaM Lean.Expr
    | [] => throwError "fast_quartz_wf: unreachable"
    | e :: rest =>
      if e.fvar1 ==
        target then return mkApp3 (mkConst ``List.Mem.head [Level.zero]) fElemTy e.elem e.tailList
      else do
        let hSub ← go rest
        return mkAppN (mkConst ``List.Mem.tail [Level.zero]) #[fElemTy, tEntry.elem, e.elem,
          e.tailList, hSub]
  go ctx

private partial def parseFnCtx (γf : Lean.Expr) : MetaM (List FastFnEntry) := do
  let γ0 := γf.consumeMData
  match γ0.getAppFnArgs with
  | (``List.cons, #[_, elem, tail]) =>
    let rest ← parseFnCtx tail
    let e0 := elem.consumeMData
    match e0.getAppFnArgs with
    | (``Sigma.mk, #[_, _, _, pr]) | (``PSigma.mk, #[_, _, _, pr]) =>
      match pr.consumeMData.getAppFnArgs with
      | (``Prod.mk, #[_, _, f1, _]) =>
        return { fvar1 := f1.consumeMData.fvarId!, elem := e0, tailList := tail } :: rest
      | _ => return rest
    | _ => return rest
  | _ => return []

private partial def whnfToCtor (ctors : List Name) (e : Lean.Expr) : MetaM Lean.Expr := do
  let e0 := e.consumeMData
  if let .const nm _ := e0.getAppFn then
    if ctors.contains nm then return e0
  return (← whnf e0).consumeMData

private def qExprCtors : List Name :=
  [``QExpr.const, ``QExpr.var, ``QExpr.get, ``QExpr.unop, ``QExpr.binop, ``QExpr.ite, ``QExpr.call]
private def qeExprCtors : List Name :=
  [``QEExpr.ret, ``QEExpr.letE, ``QEExpr.bind, ``QEExpr.ite, ``QEExpr.case, ``QEExpr.upd]
private def qFnsCtors : List Name :=
  [``QFns.letFn, ``QFns.retFn]

private partial def buildUnifiedQFnsRelProof (var1 var2 fn1 fn2 γfInit fs1 fs2 : Lean.Expr)
  : MetaM Lean.Expr := do
  let qtypeTy := mkConst ``QType
  let vFam ← withLocalDeclD `t qtypeTy fun t =>
    mkLambdaFVars #[t] (mkApp2 (mkConst ``Prod [Level.zero,
      Level.zero]) (mkApp var1 t) (mkApp var2 t))
  let vElemTy := mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) qtypeTy vFam
  let qpairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) qtypeTy qtypeTy
  let fFam ← withLocalDeclD `sig qpairTy fun sig => do
    let s1 := mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) qtypeTy qtypeTy sig
    let s2 := mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) qtypeTy qtypeTy sig
    mkLambdaFVars #[sig] (mkApp2 (mkConst ``Prod [Level.zero,
      Level.zero]) (mkApp2 fn1 s1 s2) (mkApp2 fn2 s1 s2))
  let fElemTy := mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) qpairTy fFam
  let emptyV := mkApp (mkConst ``List.nil [Level.zero]) vElemTy

  let pushVar (tx x1 x2 γv : Lean.Expr) (ctxV : List FastVarEntry)
    : Lean.Expr × List FastVarEntry :=
    let pr := mkApp4 (mkConst ``Prod.mk [Level.zero,
      Level.zero]) (mkApp var1 tx) (mkApp var2 tx) x1 x2
    let elem := mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) qtypeTy vFam tx pr
    (mkApp3 (mkConst ``List.cons [Level.zero]) vElemTy elem γv,
     { fvar1 := x1.fvarId!, elem, tailList := γv } :: ctxV)

  let pushFn (fa fb f1 f2 γf : Lean.Expr) (ctxF : List FastFnEntry)
    : Lean.Expr × List FastFnEntry :=
    let sig := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) qtypeTy qtypeTy fa fb
    let pr := mkApp4 (mkConst ``Prod.mk [Level.zero,
      Level.zero]) (mkApp2 fn1 fa fb) (mkApp2 fn2 fa fb) f1 f2
    let elem := mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) qpairTy fFam sig pr
    (mkApp3 (mkConst ``List.cons [Level.zero]) fElemTy elem γf,
     { fvar1 := f1.fvarId!, elem, tailList := γf } :: ctxF)

  let rec proveExpr (γv γf : Lean.Expr) (ctxV : List FastVarEntry) (ctxF : List FastFnEntry)
      (e1 e2 : Lean.Expr) : MetaM Lean.Expr := do
    let e1' ← whnfToCtor qExprCtors e1
    let e2' ← whnfToCtor qExprCtors e2
    let a1 := e1'.getAppArgs; let a2 := e2'.getAppArgs
    let base (c : Name) := mkAppN (mkConst c) #[var1, var2, fn1, fn2, γv, γf]
    match e1'.getAppFn with
    | .const ``QExpr.const _ => return mkApp2 (base ``QExprRel.const) a1[2]! a1[3]!
    | .const ``QExpr.var _ =>
      let hmem ← mkFastVarMem vElemTy ctxV a1[3]!.fvarId!
      return mkAppN (base ``QExprRel.var) #[a1[2]!, a1[3]!, a2[3]!, hmem]
    | .const ``QExpr.get _ =>
      let hr ← proveExpr γv γf ctxV ctxF a1[4]! a2[4]!
      let hi ← proveExpr γv γf ctxV ctxF a1[5]! a2[5]!
      return mkAppN (base ``QExprRel.get) #[a1[2]!, a1[3]!, a1[4]!, a2[4]!, a1[5]!, a2[5]!, hr, hi]
    | .const ``QExpr.unop _ =>
      let h1 ← proveExpr γv γf ctxV ctxF a1[5]! a2[5]!
      return mkAppN (base ``QExprRel.unop) #[a1[2]!, a1[3]!, a1[4]!, a1[5]!, a2[5]!, h1]
    | .const ``QExpr.binop _ =>
      let ha ← proveExpr γv γf ctxV ctxF a1[6]! a2[6]!
      let hb ← proveExpr γv γf ctxV ctxF a1[7]! a2[7]!
      return mkAppN (base ``QExprRel.binop) #[a1[2]!, a1[3]!, a1[4]!, a1[5]!, a1[6]!, a2[6]!,
        a1[7]!, a2[7]!, ha, hb]
    | .const ``QExpr.ite _ =>
      let hc ← proveExpr γv γf ctxV ctxF a1[3]! a2[3]!
      let ha ← proveExpr γv γf ctxV ctxF a1[4]! a2[4]!
      let hb ← proveExpr γv γf ctxV ctxF a1[5]! a2[5]!
      return mkAppN (base ``QExprRel.ite) #[a1[2]!, a1[3]!, a2[3]!, a1[4]!, a2[4]!, a1[5]!, a2[5]!,
        hc, ha, hb]
    | .const ``QExpr.call _ =>
      let hmem ← mkFastFnMem fElemTy ctxF a1[4]!.fvarId!
      let harg ← proveExpr γv γf ctxV ctxF a1[5]! a2[5]!
      return mkAppN (base ``QExprRel.call) #[a1[2]!, a1[3]!, a1[4]!, a2[4]!, a1[5]!, a2[5]!, hmem,
        harg]
    | fn => throwError "fast_quartz_wf: unexpected QExpr head {fn}"

  let rec proveEExpr (γv γf : Lean.Expr) (ctxV : List FastVarEntry) (ctxF : List FastFnEntry)
      (e1 e2 : Lean.Expr) : MetaM Lean.Expr := do
    let e1' ← whnfToCtor qeExprCtors e1
    let e2' ← whnfToCtor qeExprCtors e2
    let a1 := e1'.getAppArgs; let a2 := e2'.getAppArgs
    let base (c : Name) := mkAppN (mkConst c) #[var1, var2, fn1, fn2, γv, γf]
    match e1'.getAppFn with
    | .const ``QEExpr.ret _ =>
      let hr ← proveExpr γv γf ctxV ctxF a1[3]! a2[3]!
      return mkAppN (base ``QEExprRel.ret) #[a1[2]!, a1[3]!, a2[3]!, hr]
    | .const ``QEExpr.letE _ =>
      let tx := a1[3]!
      let ha ← proveExpr γv γf ctxV ctxF a1[5]! a2[5]!
      let hb ← withLocalDeclD `x1 (mkApp var1 tx) fun x1 =>
        withLocalDeclD `x2 (mkApp var2 tx) fun x2 => do
          let (γv', ctxV') := pushVar tx x1 x2 γv ctxV
          mkLambdaFVars #[x1,
            x2] (← proveEExpr γv' γf ctxV' ctxF (a1[6]!.beta #[x1]) (a2[6]!.beta #[x2]))
      return mkAppN (base ``QEExprRel.letE) #[a1[2]!, tx, a1[4]!, a1[5]!, a2[5]!, a1[6]!, a2[6]!,
        ha, hb]
    | .const ``QEExpr.bind _ =>
      let tx := a1[3]!
      let ha ← proveEExpr γv γf ctxV ctxF a1[5]! a2[5]!
      let hb ← withLocalDeclD `x1 (mkApp var1 tx) fun x1 =>
        withLocalDeclD `x2 (mkApp var2 tx) fun x2 => do
          let (γv', ctxV') := pushVar tx x1 x2 γv ctxV
          mkLambdaFVars #[x1,
            x2] (← proveEExpr γv' γf ctxV' ctxF (a1[6]!.beta #[x1]) (a2[6]!.beta #[x2]))
      return mkAppN (base ``QEExprRel.bind) #[a1[2]!, tx, a1[4]!, a1[5]!, a2[5]!, a1[6]!, a2[6]!,
        ha, hb]
    | .const ``QEExpr.ite _ =>
      let hc ← proveExpr γv γf ctxV ctxF a1[3]! a2[3]!
      let ha ← proveEExpr γv γf ctxV ctxF a1[4]! a2[4]!
      let hb ← proveEExpr γv γf ctxV ctxF a1[5]! a2[5]!
      return mkAppN (base ``QEExprRel.ite) #[a1[2]!, a1[3]!, a2[3]!, a1[4]!, a2[4]!, a1[5]!,
        a2[5]!, hc, ha, hb]
    | .const ``QEExpr.upd _ =>
      let hi ← proveExpr γv γf ctxV ctxF a1[4]! a2[4]!
      let hs ← proveExpr γv γf ctxV ctxF a1[5]! a2[5]!
      let hv ← proveExpr γv γf ctxV ctxF a1[6]! a2[6]!
      return mkAppN (base ``QEExprRel.upd) #[a1[2]!, a1[3]!, a1[4]!, a2[4]!, a1[5]!, a2[5]!,
        a1[6]!, a2[6]!, hi, hs, hv]
    | fn => throwError "fast_quartz_wf: unexpected QEExpr head {fn}"

  let rec proveFns (γf : Lean.Expr) (ctxF : List FastFnEntry) (f1 f2 : Lean.Expr)
    : MetaM Lean.Expr := do
    let f1' ← whnfToCtor qFnsCtors f1
    let f2' ← whnfToCtor qFnsCtors f2
    let a1 := f1'.getAppArgs; let a2 := f2'.getAppArgs
    match f1'.getAppFn with
    | .const ``QFns.letFn _ =>
      let aa := a1[2]!; let bb := a1[3]!; let fa := a1[4]!; let fb := a1[5]!
      let hbody ← withLocalDeclD `x1 (mkApp var1 fa) fun x1 =>
        withLocalDeclD `x2 (mkApp var2 fa) fun x2 => do
          let (γv', ctxV') := pushVar fa x1 x2 emptyV []
          mkLambdaFVars #[x1,
            x2] (← proveEExpr γv' γf ctxV' ctxF (a1[8]!.beta #[x1]) (a2[8]!.beta #[x2]))
      let hcont ← withLocalDeclD `f1 (mkApp2 fn1 fa fb) fun fn1v =>
        withLocalDeclD `f2 (mkApp2 fn2 fa fb) fun fn2v => do
          let (γf', ctxF') := pushFn fa fb fn1v fn2v γf ctxF
          mkLambdaFVars #[fn1v,
            fn2v] (← proveFns γf' ctxF' (a1[9]!.beta #[fn1v]) (a2[9]!.beta #[fn2v]))
      return mkAppN (mkConst ``QFnsRel.letFn)
        #[var1, var2, fn1, fn2, γf, fa, fb, aa, bb, a1[6]!, a1[7]!, a1[8]!, a2[8]!, a1[9]!, a2[9]!,
          hbody, hcont]
    | .const ``QFns.retFn _ =>
      let aa := a1[2]!; let bb := a1[3]!
      let hbody ← withLocalDeclD `x1 (mkApp var1 aa) fun x1 =>
        withLocalDeclD `x2 (mkApp var2 aa) fun x2 => do
          let (γv', ctxV') := pushVar aa x1 x2 emptyV []
          mkLambdaFVars #[x1,
            x2] (← proveEExpr γv' γf ctxV' ctxF (a1[6]!.beta #[x1]) (a2[6]!.beta #[x2]))
      return mkAppN (mkConst ``QFnsRel.retFn)
        #[var1, var2, fn1, fn2, γf, aa, bb, a1[4]!, a1[5]!, a1[6]!, a2[6]!, hbody]
    | fn => throwError "fast_quartz_wf: unexpected QFns head {fn}"

  let initCtxF ← parseFnCtx γfInit
  proveFns γfInit initCtxF fs1 fs2

/-- Core elaborator for `fast_quartz_wf`: handles both `QFns.Wf` (intros 4) and open `QFnsRel`
  goals.
-/
elab "fast_quartz_wf_fns" : tactic => do
  let mvar ← getMainGoal
  let ty0 ← mvar.withContext (whnf (← mvar.getType))
  let mvar' ←
    if ty0.isForall then
      let (_, m) ← mvar.introN 4
      pure m
    else
      pure mvar
  mvar'.withContext do
    let gBody ← whnf (← mvar'.getType)
    unless gBody.isAppOfArity ``QFnsRel 9 do
      throwError "fast_quartz_wf_fns: expected QFnsRel goal, got {gBody}"
    let args := gBody.getAppArgs
    mvar'.assign (← buildUnifiedQFnsRelProof args[0]! args[1]! args[2]! args[3]! args[4]! args[7]!
      args[8]!)

/-- Unified O(N) PHOAS `.Wf` tactic for `QSeqModule.Wf`, `QCombModule.Wf`, `QFns.Wf`, and `QFnsRel`.
-/
macro "fast_quartz_wf" : tactic =>
  `(tactic| first | refine ⟨by fast_quartz_wf_fns, QSeqModule.wf_bads_nil⟩ | fast_quartz_wf_fns)

end UnifiedFastWf

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
