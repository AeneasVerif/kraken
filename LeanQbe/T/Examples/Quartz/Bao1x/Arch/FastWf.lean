/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.DbWf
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

/-! ## 4. O(1)-Term `fast_quartz_wf` Tactic via `Quartz.DbWf` Flat De Bruijn Roundtrip -/

meta section UnifiedFastWf
open Lean Meta Elab Tactic

private structure DbFnEntry where
  fa : Lean.Expr
  fb : Lean.Expr
  f1 : Lean.Expr
  f2 : Lean.Expr
  deriving Inhabited

private partial def parseDbFnCtx (γf : Lean.Expr) : MetaM (List DbFnEntry) := do
  let γ0 := (← whnf γf).consumeMData
  match γ0.getAppFnArgs with
  | (``List.cons, #[_, elem, tail]) =>
    let rest ← parseDbFnCtx tail
    let e0 := (← whnf elem).consumeMData
    match e0.getAppFnArgs with
    | (``Sigma.mk, #[_, _, sig, pr]) | (``PSigma.mk, #[_, _, sig, pr]) =>
      let sig0 := (← whnf sig).consumeMData
      let (fa, fb) :=
        match sig0.getAppFnArgs with
        | (``Prod.mk, #[_, _, fa, fb]) => (fa, fb)
        | _ => (mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero])
                  (mkConst ``QType) (mkConst ``QType) sig0,
                mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero])
                  (mkConst ``QType) (mkConst ``QType) sig0)
      let pr0 := (← whnf pr).consumeMData
      match pr0.getAppFnArgs with
      | (``Prod.mk, #[_, _, f1, f2]) =>
        return { fa, fb, f1 := f1.consumeMData, f2 := f2.consumeMData } :: rest
      | _ => throwError "fast_quartz_wf: expected Prod.mk in QFnCtx entry, got {pr0}"
    | _ => throwError "fast_quartz_wf: expected Sigma.mk in QFnCtx entry, got {e0}"
  | (``List.nil, _) => return []
  | _ => throwError "fast_quartz_wf: unexpected QFnCtx head {γ0}"

private def buildDbFnEnvRel (fn1 fn2 : Lean.Expr) (entries : List DbFnEntry) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let qtypeTy := mkConst ``QType
  let qpairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) qtypeTy qtypeTy
  let mkFam (fnE : Lean.Expr) : MetaM Lean.Expr :=
    withLocalDeclD `sig qpairTy fun sig => do
      let s1 := mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) qtypeTy qtypeTy sig
      let s2 := mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) qtypeTy qtypeTy sig
      mkLambdaFVars #[sig] (mkApp2 fnE s1 s2)
  let fam1 ← mkFam fn1
  let fam2 ← mkFam fn2
  let elem1Ty := mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) qpairTy fam1
  let elem2Ty := mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) qpairTy fam2
  let pairFam ← withLocalDeclD `sig qpairTy fun sig => do
    let s1 := mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) qtypeTy qtypeTy sig
    let s2 := mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) qtypeTy qtypeTy sig
    mkLambdaFVars #[sig] (mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
      (mkApp2 fn1 s1 s2) (mkApp2 fn2 s1 s2))
  let pairElemTy := mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) qpairTy pairFam
  let nil1 := mkApp (mkConst ``List.nil [Level.zero]) elem1Ty
  let nil2 := mkApp (mkConst ``List.nil [Level.zero]) elem2Ty
  let nilG := mkApp (mkConst ``List.nil [Level.zero]) pairElemTy
  let nilRel := mkApp2 (mkConst ``FlatFnEnvRel.nil) fn1 fn2
  let rec go : List DbFnEntry → Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr
    | [] => (nil1, nil2, nilG, nilRel)
    | e :: rest =>
      let (l1, l2, g, hRel) := go rest
      let sig := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) qtypeTy qtypeTy e.fa e.fb
      let s1 := mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) qpairTy fam1 sig e.f1
      let s2 := mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) qpairTy fam2 sig e.f2
      let pr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
        (mkApp2 fn1 e.fa e.fb) (mkApp2 fn2 e.fa e.fb) e.f1 e.f2
      let sg := mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) qpairTy pairFam sig pr
      let l1' := mkApp3 (mkConst ``List.cons [Level.zero]) elem1Ty s1 l1
      let l2' := mkApp3 (mkConst ``List.cons [Level.zero]) elem2Ty s2 l2
      let g' := mkApp3 (mkConst ``List.cons [Level.zero]) pairElemTy sg g
      let hRel' := mkAppN (mkConst ``FlatFnEnvRel.cons)
        #[fn1, fn2, e.fa, e.fb, e.f1, e.f2, l1, l2, g, hRel]
      (l1', l2', g', hRel')
  let (e1, e2, _, hRel) := go entries
  return (e1, e2, hRel)

/-- Core elaborator for `fast_quartz_wf`: closes `QFns.Wf` and open `QFnsRel` goals in O(1)
proof-term size using `Quartz.DbWf` flat de Bruijn roundtrip (`QFnsRel.of_roundtrip`). -/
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
    let gBody ← whnf (← instantiateMVars (← mvar'.getType))
    unless gBody.isAppOfArity ``QFnsRel 9 do
      throwError "fast_quartz_wf_fns: expected QFnsRel goal, got {gBody}"
    let args := gBody.getAppArgs
    let var1 ← instantiateMVars args[0]!
    let var2 ← instantiateMVars args[1]!
    let fn1 ← instantiateMVars args[2]!
    let fn2 ← instantiateMVars args[3]!
    let γf ← instantiateMVars args[4]!
    let a ← instantiateMVars args[5]!
    let b ← instantiateMVars args[6]!
    let fs1 ← instantiateMVars args[7]!
    let fs2 ← instantiateMVars args[8]!
    let entries ← parseDbFnCtx γf
    let (f1Env, f2Env, hF) ← buildDbFnEnvRel fn1 fn2 entries
    let k := entries.length
    let fvar1Id := var1.consumeMData.fvarId!
    let ffn1Id := fn1.consumeMData.fvarId!
    let mut fnMap : Std.HashMap FVarId Nat := {}
    for idx in [:k] do
      let e := entries[idx]!
      let ef1 ← instantiateMVars e.f1
      if let .fvar fid := ef1.consumeMData then
        fnMap := fnMap.insert fid (k - 1 - idx)
    let fsNat := fs1.replace fun e =>
      match e with
      | .fvar fid =>
        if fid == fvar1Id then some (mkConst ``QLevelVar)
        else if fid == ffn1Id then some (mkConst ``QLevelFn)
        else (fnMap.get? fid).map mkNatLit
      | _ => none
    let qfnsTy1 := mkAppN (mkConst ``QFns) #[var1, fn1, a, b]
    let qfnsTy2 := mkAppN (mkConst ``QFns) #[var2, fn2, a, b]
    let rfl1 := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) qfnsTy1 fs1
    let rfl2 := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) qfnsTy2 fs2
    let prf := mkAppN (mkConst ``QFnsRel.of_roundtrip)
      #[var1, var2, fn1, fn2, f1Env, f2Env, γf, hF, a, b, fsNat, fs1, fs2, rfl1, rfl2]
    mvar'.assign prf

/-- O(1)-term PHOAS `.Wf` tactic via `Quartz.DbWf` flat de Bruijn roundtrip for `QSeqModule.Wf`,
`QCombModule.Wf`, `QFns.Wf`, and open `QFnsRel` goals. -/
macro "fast_quartz_wf" : tactic =>
  `(tactic| first
    | exact QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
    | exact QFns.wf_of_roundtrip _ (fun _ _ => rfl)
    | refine ⟨by fast_quartz_wf_fns, QSeqModule.wf_bads_nil⟩
    | fast_quartz_wf_fns)

end UnifiedFastWf

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
