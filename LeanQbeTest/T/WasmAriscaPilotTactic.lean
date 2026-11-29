/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.WasmAriscaBVCore
public import LeanQbeTest.T.WasmAriscaBVFfi
meta import LeanQbeTest.T.WasmAriscaBVCore
meta import LeanQbeTest.T.WasmAriscaBVFfi
meta import Lean.Elab.Tactic

/-!
# Option-A Verified Wasm+ARiSCA Decision Tactic (`arisca_wasm_decide`)

End-to-end tactic closing `BitVec w` (`1 ≤ w ≤ 128`) and `UInt8..64`/`Int8..64` equality goals:
1. Targeted structure-preserving `ariscaPreSimp` (lowers `UInt8..64`/`Int8..64` without
   destructive `bv_normalize`, preserving `BVBinOp.or` and `let`-DAG sharing).
2. Reflects `lhs = rhs` into a `let`-DAG `BVDagProg` over `Std.Tactic.BVDecide.BVExpr`,
   bitblasts via `blastBVDag`, and packs AIGER in `O(A)` via `aigerOfBitblast`.
3. Dispatches in-process via `WasmAriscaBVFfi.solveAndMintWitness` (`_prog_def` `.abbrev` +
   per-goal `_leanqbe.arisca_wasm.ax_N`) and closes via `arisca_wasm_sound_bv_dag_fast`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaPilotTactic

open Lean
open Lean.Meta
open Lean.Elab.Tactic
open Std.Tactic.BVDecide
open LeanQbeTest.T.WasmAriscaBVCore
open LeanQbeTest.T.WasmAriscaBVFfi

meta section

private def nsToMs (t0 t1 : Nat) : Float :=
  Float.ofNat (t1 - t0) / 1000000.0

private def evalConstNat? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  match e with
  | .lit (.natVal n) => return some n
  | _ => return none

private def evalBvTyWidth? (ty : Expr) : MetaM (Option Nat) := do
  let ty ← whnf ty
  if ty.isAppOfArity ``BitVec 1 then
    evalConstNat? (ty.getArg! 0)
  else
    return none

private def evalBvProdTy? (ty : Expr) : MetaM (Option (Nat × Nat)) := do
  let ty ← whnf ty
  if ty.isAppOfArity ``Prod 2 then
    if let (some w1, some w2) :=
        (← evalBvTyWidth? (ty.getArg! 0), ← evalBvTyWidth? (ty.getArg! 1)) then
      return some (w1, w2)
  return none

private def mkEqReflNat (n : Nat) : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit n)

private def mkEqReflBv (w : Nat) (v : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``BitVec) (mkRawNatLit w)) v

private def mkDecideCore (p : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  let hTrue := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp3 (mkConst ``of_decide_eq_true) p inst hTrue

private def sigmaBvPred : Expr :=
  mkLambda `w .default (mkConst ``Nat) (mkApp (mkConst ``BitVec) (.bvar 0))

private def sigmaBvTy : Expr :=
  mkApp2 (mkConst ``Sigma [0, 0]) (mkConst ``Nat) sigmaBvPred

private def mkSigmaBv (w : Nat) (v : Expr) : Expr :=
  mkApp4 (mkConst ``Sigma.mk [0, 0]) (mkConst ``Nat) sigmaBvPred (mkRawNatLit w) v

private def defaultSigmaBv : Expr :=
  mkSigmaBv 0 (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 0) (mkRawNatLit 0))

private def bvExprPred : Expr :=
  mkLambda `w .default (mkConst ``Nat) (mkApp (mkConst ``BVExpr) (.bvar 0))

private def sigmaBvExprTy : Expr :=
  mkApp2 (mkConst ``Sigma [0, 0]) (mkConst ``Nat) bvExprPred

private def mkSigmaBvExpr (w : Nat) (e : Expr) : Expr :=
  mkApp4 (mkConst ``Sigma.mk [0, 0]) (mkConst ``Nat) bvExprPred (mkRawNatLit w) e

private def bvBinOpToExpr : BVBinOp → Expr
  | .and => mkConst ``BVBinOp.and
  | .or => mkConst ``BVBinOp.or
  | .xor => mkConst ``BVBinOp.xor
  | .add => mkConst ``BVBinOp.add
  | .mul => mkConst ``BVBinOp.mul
  | .udiv => mkConst ``BVBinOp.udiv
  | .umod => mkConst ``BVBinOp.umod

private def bvUnOpToExpr : BVUnOp → Expr
  | .not => mkConst ``BVUnOp.not
  | .rotateLeft k => mkApp (mkConst ``BVUnOp.rotateLeft) (mkRawNatLit k)
  | .rotateRight k => mkApp (mkConst ``BVUnOp.rotateRight) (mkRawNatLit k)
  | .arithShiftRightConst s => mkApp (mkConst ``BVUnOp.arithShiftRightConst) (mkRawNatLit s)
  | .reverse => mkConst ``BVUnOp.reverse
  | .clz => mkConst ``BVUnOp.clz
  | .cpop => mkConst ``BVUnOp.cpop

private def bvExprToExpr : {w : Nat} → BVExpr w → Expr
  | w, .var idx =>
    mkApp2 (mkConst ``BVExpr.var) (mkRawNatLit w) (mkRawNatLit idx)
  | w, .const val =>
    mkApp2 (mkConst ``BVExpr.const) (mkRawNatLit w)
      (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit val.toNat))
  | _, @BVExpr.extract w0 start len e =>
    mkApp4 (mkConst ``BVExpr.extract) (mkRawNatLit w0) (mkRawNatLit start)
      (mkRawNatLit len) (bvExprToExpr e)
  | w, .bin lhs op rhs =>
    mkApp4 (mkConst ``BVExpr.bin) (mkRawNatLit w)
      (bvExprToExpr lhs) (bvBinOpToExpr op) (bvExprToExpr rhs)
  | w, .un op e =>
    mkApp3 (mkConst ``BVExpr.un) (mkRawNatLit w) (bvUnOpToExpr op) (bvExprToExpr e)
  | w, @BVExpr.append l r _ lhs rhs _ =>
    mkAppN (mkConst ``BVExpr.append)
      #[mkRawNatLit l, mkRawNatLit r, mkRawNatLit w, bvExprToExpr lhs, bvExprToExpr rhs,
        mkEqReflNat w]
  | w', @BVExpr.replicate w0 _ n e _ =>
    mkAppN (mkConst ``BVExpr.replicate)
      #[mkRawNatLit w0, mkRawNatLit w', mkRawNatLit n, bvExprToExpr e, mkEqReflNat w']
  | _, @BVExpr.shiftLeft m n lhs rhs =>
    mkApp4 (mkConst ``BVExpr.shiftLeft) (mkRawNatLit m) (mkRawNatLit n)
      (bvExprToExpr lhs) (bvExprToExpr rhs)
  | _, @BVExpr.shiftRight m n lhs rhs =>
    mkApp4 (mkConst ``BVExpr.shiftRight) (mkRawNatLit m) (mkRawNatLit n)
      (bvExprToExpr lhs) (bvExprToExpr rhs)
  | _, @BVExpr.arithShiftRight m n lhs rhs =>
    mkApp4 (mkConst ``BVExpr.arithShiftRight) (mkRawNatLit m) (mkRawNatLit n)
      (bvExprToExpr lhs) (bvExprToExpr rhs)

private inductive BVTerm : Nat → Type where
  | prim (idx w : Nat) : BVTerm w
  | step (id w : Nat) : BVTerm w
  | const {w : Nat} (val : BitVec w) : BVTerm w
  | extract {w0 : Nat} (start len : Nat) (e : BVTerm w0) : BVTerm len
  | bin {w : Nat} (lhs : BVTerm w) (op : BVBinOp) (rhs : BVTerm w) : BVTerm w
  | un {w : Nat} (op : BVUnOp) (e : BVTerm w) : BVTerm w
  | append {w1 w2 w : Nat} (lhs : BVTerm w1) (rhs : BVTerm w2) (h : w = w1 + w2) : BVTerm w
  | replicate {w0 : Nat} (n w : Nat) (e : BVTerm w0) (h : w = w0 * n) : BVTerm w
  | shiftLeft {m n : Nat} (lhs : BVTerm m) (rhs : BVTerm n) : BVTerm m
  | shiftRight {m n : Nat} (lhs : BVTerm m) (rhs : BVTerm n) : BVTerm m
  | arithShiftRight {m n : Nat} (lhs : BVTerm m) (rhs : BVTerm n) : BVTerm m

private def BVTerm.toBVExpr (nVars : Nat) : {w : Nat} → BVTerm w → BVExpr w
  | w, .prim idx _ => (.var idx : BVExpr w)
  | w, .step id _ => (.var (nVars + id) : BVExpr w)
  | _, .const val => .const val
  | _, .extract start len e => .extract start len (e.toBVExpr nVars)
  | _, .bin l op r => .bin (l.toBVExpr nVars) op (r.toBVExpr nVars)
  | _, .un op e => .un op (e.toBVExpr nVars)
  | _, .append l r h => .append (l.toBVExpr nVars) (r.toBVExpr nVars) h
  | _, .replicate n _ e h => .replicate n (e.toBVExpr nVars) h
  | _, .shiftLeft l r => .shiftLeft (l.toBVExpr nVars) (r.toBVExpr nVars)
  | _, .shiftRight l r => .shiftRight (l.toBVExpr nVars) (r.toBVExpr nVars)
  | _, .arithShiftRight l r => .arithShiftRight (l.toBVExpr nVars) (r.toBVExpr nVars)

private structure VarEntry where
  val : Expr
  w   : Nat
  deriving Inhabited

private structure StepEntry where
  w     : Nat
  bt    : BVTerm w
  orig  : Expr
  mkPrf : Nat → Expr → Expr → MetaM Expr

private instance : Inhabited StepEntry where
  default :=
    ⟨0, .const (w := 0) 0#0, mkConst ``Unit.unit, fun _ _ _ => pure (mkConst ``Unit.unit)⟩

private structure ReflState where
  vars    : Array VarEntry := #[]
  steps   : Array StepEntry := #[]
  fvarMap : PersistentHashMap FVarId (Nat × Nat) := {}
  cse     : PersistentHashMap Expr (Nat × Nat) := {}
  prodCse : PersistentHashMap Expr (Expr × Expr) := {}

private inductive ReflNode (w : Nat) where
  | leaf (bt : BVTerm w) (orig : Expr) (mkPrf : Nat → Expr → Expr → MetaM Expr)
  | step (id : Nat) (orig : Expr)

private def ReflNode.toOrig {w : Nat} : ReflNode w → Expr
  | .leaf _ orig _ => orig
  | .step _ orig => orig

private def ReflNode.toTerm {w : Nat} : ReflNode w → BVTerm w
  | .leaf bt _ _ => bt
  | .step id _ => .step id w

private def mkEvalExpr (nVars : Nat) (xsExpr envExpr : Expr) {w : Nat} (bt : BVTerm w) : Expr :=
  mkAppN (mkConst ``evalBVExpr)
    #[xsExpr, envExpr, mkRawNatLit w, bvExprToExpr (bt.toBVExpr nVars)]

private def ReflNode.mkPrf {w : Nat} (nVars : Nat) (xsExpr envExpr : Expr) :
    ReflNode w → MetaM Expr
  | .leaf _ _ mkPrf => mkPrf nVars xsExpr envExpr
  | .step id orig => do
    let xsLen ← mkAppM ``List.length #[xsExpr]
    let hn ← mkExpectedTypeHint (← mkEqRefl (mkRawNatLit nVars))
      (← mkEq (mkRawNatLit nVars) xsLen)
    let envLen ← mkAppM ``List.length #[envExpr]
    let idxExpr ← mkAppM ``HSub.hSub
      #[← mkAppM ``HSub.hSub #[envLen, mkRawNatLit 1], mkRawNatLit id]
    let lhsGet ← mkAppM ``List.getD #[envExpr, idxExpr, defaultSigmaBv]
    let rhsPair := mkSigmaBv w orig
    let hGet ← mkExpectedTypeHint (← mkEqRefl rhsPair) (← mkEq lhsGet rhsPair)
    return mkAppN (mkConst ``bvDagVar_evalEnv_eq)
      #[xsExpr, envExpr, mkRawNatLit id, mkRawNatLit nVars, mkRawNatLit w, orig, hn, hGet]

private def mkVarProof (k w : Nat) (orig xsExpr envExpr : Expr) : MetaM Expr := do
  let xsLen ← mkAppM ``List.length #[xsExpr]
  let hk ← mkDecideCore (← mkAppM ``LT.lt #[mkRawNatLit k, xsLen])
  let lhsGet ← mkAppM ``List.getD #[xsExpr, mkRawNatLit k, defaultSigmaBv]
  let rhsPair := mkSigmaBv w orig
  let hGet ← mkExpectedTypeHint (← mkEqRefl rhsPair) (← mkEq lhsGet rhsPair)
  return mkAppN (mkConst ``bvPrimaryVar_evalEnv_eq)
    #[xsExpr, envExpr, mkRawNatLit k, mkRawNatLit w, orig, hk, hGet]

private def isPrimBvConst (fn : Name) : Bool :=
  fn == ``HAdd.hAdd || fn == ``HMul.hMul || fn == ``HSub.hSub || fn == ``Neg.neg ||
  fn == ``HAnd.hAnd || fn == ``HOr.hOr || fn == ``HXor.hXor ||
  fn == ``HDiv.hDiv || fn == ``HMod.hMod ||
  fn == ``Complement.complement || fn == ``HShiftLeft.hShiftLeft ||
  fn == ``HShiftRight.hShiftRight || fn == ``BitVec.shiftLeft ||
  fn == ``BitVec.ushiftRight || fn == ``BitVec.sshiftRight || fn == ``BitVec.sshiftRight' ||
  fn == ``BitVec.zeroExtend || fn == ``BitVec.truncate ||
  fn == ``BitVec.setWidth || fn == ``BitVec.signExtend || fn == ``BitVec.extractLsb' ||
  fn == ``HAppend.hAppend || fn == ``BitVec.append || fn == ``BitVec.replicate ||
  fn == ``BitVec.rotateLeft || fn == ``BitVec.rotateRight ||
  fn == ``BitVec.reverse || fn == ``BitVec.clz || fn == ``BitVec.cpop ||
  fn == ``BitVec.cast || fn == ``BitVec.ofNat || fn == ``OfNat.ofNat ||
  fn == ``BitVec.add || fn == ``BitVec.mul || fn == ``BitVec.sub || fn == ``BitVec.neg ||
  fn == ``BitVec.and || fn == ``BitVec.or || fn == ``BitVec.xor || fn == ``BitVec.not ||
  fn == ``BitVec.udiv || fn == ``BitVec.umod

private partial def tryUnfoldStep? (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then
    let inst ← whnf (e.getArg! 2)
    if inst.isAppOfArity ``Decidable.isTrue 2 then
      let thn := e.getArg! 3
      return some (if e.isAppOfArity ``dite 5 then thn.beta #[inst.getArg! 1] else thn)
    if inst.isAppOfArity ``Decidable.isFalse 2 then
      let els := e.getArg! 4
      return some (if e.isAppOfArity ``dite 5 then els.beta #[inst.getArg! 1] else els)
  if e.isAppOfArity ``cond 4 then
    let c ← whnf (e.getArg! 1)
    if c.isConstOf ``Bool.true then return some (e.getArg! 2)
    if c.isConstOf ``Bool.false then return some (e.getArg! 3)
  if let .proj pn idx s := e then
    if let .letE n ty val body nd := s then
      return some (.letE n ty val (.proj pn idx body) nd)
    if let some s' ← tryUnfoldStep? s then
      return some (.proj pn idx s')
  if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
    let s := e.getArg! 2
    if let .letE n ty val body nd := s then
      return some (.letE n ty val (mkApp3 e.getAppFn (e.getArg! 0) (e.getArg! 1) body) nd)
    if let some s' ← tryUnfoldStep? s then
      return some (mkApp3 e.getAppFn (e.getArg! 0) (e.getArg! 1) s')
  let cfg : Meta.Config :=
    { zeta := false, zetaDelta := false, iota := true, beta := true, proj := .yesWithDelta }
  let e' ← withConfig (fun _ => cfg) (whnfCore e)
  if e' != e then return some e'
  let fn := e.getAppFn
  if let .const fnName _ := fn then
    if isPrimBvConst fnName then return none
    if let some u ← unfoldDefinition? e then return some u
    if let some u ← withTransparency .all (unfoldDefinition? e) then return some u
  return none

private def mkStepNode (w : Nat) (orig : Expr) (bt : BVTerm w)
    (mkPrf : Nat → Expr → Expr → MetaM Expr) (st : ReflState) : ReflNode w × ReflState :=
  let stepId := st.steps.size
  let st' := {
    st with
    steps := st.steps.push ⟨w, bt, orig, mkPrf⟩
    cse := st.cse.insert orig (stepId, w)
  }
  (.step stepId orig, st')

private def mkSshiftRightLam (w s : Nat) : MetaM Expr :=
  let bvTy := mkApp (mkConst ``BitVec) (mkRawNatLit w)
  withLocalDeclD `x bvTy fun x => do
    mkLambdaFVars #[x] (mkApp3 (mkConst ``BitVec.sshiftRight) (mkRawNatLit w) x (mkRawNatLit s))

mutual

private partial def reflectProdCps (w1 w2 : Nat) (e : Expr) (st : ReflState)
    (k : ReflNode w1 → ReflNode w2 → ReflState → MetaM Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).consumeMData
  if let some (v1, v2) := st.prodCse.find? e then
    return ← reflectCps w1 v1 st fun n1 st1 =>
      reflectCps w2 v2 st1 fun n2 st2 => k n1 n2 st2
  if let .fvar fid := e then
    let lctx ← getLCtx
    if let some ldecl := lctx.find? fid then
      if let some val := ldecl.value? then
        return ← reflectProdCps w1 w2 val st fun n1 n2 st1 =>
          k n1 n2 { st1 with prodCse := st1.prodCse.insert e (n1.toOrig, n2.toOrig) }
  if let .letE n ty val body _ := e then
    if let some vw ← evalBvTyWidth? ty then
      return ← reflectCps vw val st fun nodeVal st1 => do
        withLetDecl n ty val (nondep := false) fun fvar => do
          let btVal := nodeVal.toTerm
          let mkVal nVars xsExpr envExpr := nodeVal.mkPrf nVars xsExpr envExpr
          let stepId := st1.steps.size
          let st2 := {
            st1 with
            steps := st1.steps.push ⟨vw, btVal, fvar, mkVal⟩
            fvarMap := st1.fvarMap.insert fvar.fvarId! (stepId, vw)
          }
          let res ← reflectProdCps w1 w2 (body.instantiate1 fvar) st2 k
          mkLetFVars #[fvar] res (usedLetOnly := false) (generalizeNondepLet := false)
    else if let some (pw1, pw2) ← evalBvProdTy? ty then
      return ← reflectProdCps pw1 pw2 val st fun n1 n2 st1 => do
        let pVal := mkApp4 (mkConst ``Prod.mk [0, 0])
          (mkApp (mkConst ``BitVec) (mkRawNatLit pw1))
          (mkApp (mkConst ``BitVec) (mkRawNatLit pw2))
          n1.toOrig n2.toOrig
        reflectProdCps w1 w2 (body.instantiate1 pVal) st1 k
    else
      return ← reflectProdCps w1 w2 (body.instantiate1 val) st k
  if e.isAppOfArity ``Prod.mk 4 then
    return ← reflectCps w1 (e.getArg! 2) st fun n1 st1 =>
      reflectCps w2 (e.getArg! 3) st1 fun n2 st2 =>
        k n1 n2 { st2 with prodCse := st2.prodCse.insert e (n1.toOrig, n2.toOrig) }
  if let some e' ← tryUnfoldStep? e then
    return ← reflectProdCps w1 w2 e' st fun n1 n2 st1 =>
      k n1 n2 { st1 with prodCse := st1.prodCse.insert e (n1.toOrig, n2.toOrig) }
  let e1 := mkProj ``Prod 0 e
  let e2 := mkProj ``Prod 1 e
  reflectCps w1 e1 st fun n1 st1 =>
    reflectCps w2 e2 st1 fun n2 st2 =>
      k n1 n2 { st2 with prodCse := st2.prodCse.insert e (n1.toOrig, n2.toOrig) }

private partial def reflectCps (w : Nat) (e : Expr) (st : ReflState)
    (k : ReflNode w → ReflState → MetaM Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).consumeMData
  if let .fvar fid := e then
    if let some (stepId, sw) := st.fvarMap.find? fid then
      if sw == w then
        return ← k (.step stepId e) st
    let lctx ← getLCtx
    if let some ldecl := lctx.find? fid then
      if let some val := ldecl.value? then
        return ← reflectCps w val st fun nodeVal st1 => do
          let btVal := nodeVal.toTerm
          let mkVal nVars xsExpr envExpr := nodeVal.mkPrf nVars xsExpr envExpr
          let stepId := st1.steps.size
          let st2 := {
            st1 with
            steps := st1.steps.push ⟨w, btVal, e, mkVal⟩
            fvarMap := st1.fvarMap.insert fid (stepId, w)
          }
          k (.step stepId e) st2
  if let some (stepId, sw) := st.cse.find? e then
    if sw == w then
      return ← k (.step stepId st.steps[stepId]!.orig) st
  if let .letE n ty val body _ := e then
    if let some vw ← evalBvTyWidth? ty then
      return ← reflectCps vw val st fun nodeVal st1 => do
        withLetDecl n ty val (nondep := false) fun fvar => do
          let btVal := nodeVal.toTerm
          let mkVal nVars xsExpr envExpr := nodeVal.mkPrf nVars xsExpr envExpr
          let stepId := st1.steps.size
          let st2 := {
            st1 with
            steps := st1.steps.push ⟨vw, btVal, fvar, mkVal⟩
            fvarMap := st1.fvarMap.insert fvar.fvarId! (stepId, vw)
          }
          let res ← reflectCps w (body.instantiate1 fvar) st2 k
          mkLetFVars #[fvar] res (usedLetOnly := false) (generalizeNondepLet := false)
    else if let some (w1, w2) ← evalBvProdTy? ty then
      return ← reflectProdCps w1 w2 val st fun n1 n2 st1 => do
        let pVal := mkApp4 (mkConst ``Prod.mk [0, 0])
          (mkApp (mkConst ``BitVec) (mkRawNatLit w1))
          (mkApp (mkConst ``BitVec) (mkRawNatLit w2))
          n1.toOrig n2.toOrig
        reflectCps w (body.instantiate1 pVal) st1 k
    else
      return ← reflectCps w (body.instantiate1 val) st k
  if let .proj pn idx s := e then
    if pn == ``Prod && (idx == 0 || idx == 1) then
      if s.isAppOfArity ``Prod.mk 4 then
        return ← reflectCps w (s.getArg! (if idx == 0 then 2 else 3)) st k
      if let some (w1, w2) ← evalBvProdTy? (← inferType s) then
        if h : (if idx == 0 then w1 else w2) = w then
          return ← reflectProdCps w1 w2 s st fun n1 n2 st1 =>
            if h0 : idx == 0 then
              let hw : w1 = w := by simpa [h0] using h
              k (hw ▸ n1) st1
            else
              let hw : w2 = w := by simpa [h0] using h
              k (hw ▸ n2) st1
  if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
    let isFst := e.isAppOfArity ``Prod.fst 3
    let s := e.getArg! 2
    if s.isAppOfArity ``Prod.mk 4 then
      return ← reflectCps w (s.getArg! (if isFst then 2 else 3)) st k
    if let some (w1, w2) ← evalBvProdTy? (← inferType s) then
      if h : (if isFst then w1 else w2) = w then
        return ← reflectProdCps w1 w2 s st fun n1 n2 st1 =>
          if h0 : isFst then
            let hw : w1 = w := by simpa [h0] using h
            k (hw ▸ n1) st1
          else
            let hw : w2 = w := by simpa [h0] using h
            k (hw ▸ n2) st1
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``BitVec.add 3 then
    let (a, b) := if e.isAppOfArity ``BitVec.add 3 then (e.getArg! 1, e.getArg! 2)
      else (e.getArg! 4, e.getArg! 5)
    return ← reflectBin w ``Std.Tactic.BVDecide.Reflect.BitVec.add_congr .add e a b st k
  if e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``BitVec.mul 3 then
    let (a, b) := if e.isAppOfArity ``BitVec.mul 3 then (e.getArg! 1, e.getArg! 2)
      else (e.getArg! 4, e.getArg! 5)
    return ← reflectBin w ``Std.Tactic.BVDecide.Reflect.BitVec.mul_congr .mul e a b st k
  if e.isAppOfArity ``HAnd.hAnd 6 || e.isAppOfArity ``BitVec.and 3 then
    let (a, b) := if e.isAppOfArity ``BitVec.and 3 then (e.getArg! 1, e.getArg! 2)
      else (e.getArg! 4, e.getArg! 5)
    return ← reflectBin w ``Std.Tactic.BVDecide.Reflect.BitVec.and_congr .and e a b st k
  if e.isAppOfArity ``HOr.hOr 6 || e.isAppOfArity ``BitVec.or 3 then
    let (a, b) := if e.isAppOfArity ``BitVec.or 3 then (e.getArg! 1, e.getArg! 2)
      else (e.getArg! 4, e.getArg! 5)
    return ← reflectBin w ``Std.Tactic.BVDecide.Reflect.BitVec.or_congr .or e a b st k
  if e.isAppOfArity ``HXor.hXor 6 || e.isAppOfArity ``BitVec.xor 3 then
    let (a, b) := if e.isAppOfArity ``BitVec.xor 3 then (e.getArg! 1, e.getArg! 2)
      else (e.getArg! 4, e.getArg! 5)
    return ← reflectBin w ``Std.Tactic.BVDecide.Reflect.BitVec.xor_congr .xor e a b st k
  if e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``BitVec.udiv 3 then
    let (a, b) := if e.isAppOfArity ``BitVec.udiv 3 then (e.getArg! 1, e.getArg! 2)
      else (e.getArg! 4, e.getArg! 5)
    return ← reflectBin w ``Std.Tactic.BVDecide.Reflect.BitVec.udiv_congr .udiv e a b st k
  if e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``BitVec.umod 3 then
    let (a, b) := if e.isAppOfArity ``BitVec.umod 3 then (e.getArg! 1, e.getArg! 2)
      else (e.getArg! 4, e.getArg! 5)
    return ← reflectBin w ``Std.Tactic.BVDecide.Reflect.BitVec.umod_congr .umod e a b st k
  if e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``BitVec.sub 3 then
    let (a, b) := if e.isAppOfArity ``BitVec.sub 3 then (e.getArg! 1, e.getArg! 2)
      else (e.getArg! 4, e.getArg! 5)
    return ← reflectSub w e a b st k
  if e.isAppOfArity ``Neg.neg 3 || e.isAppOfArity ``BitVec.neg 2 then
    let a := if e.isAppOfArity ``BitVec.neg 2 then e.getArg! 1 else e.getArg! 2
    return ← reflectNeg w e a st k
  if e.isAppOfArity ``Complement.complement 3 || e.isAppOfArity ``BitVec.not 2 then
    let a := if e.isAppOfArity ``BitVec.not 2 then e.getArg! 1 else e.getArg! 2
    return ← reflectCps w a st fun nA st1 => do
      let bt := .un .not nA.toTerm
      let mkPrf nVars xsExpr envExpr := do
        let pA ← nA.mkPrf nVars xsExpr envExpr
        let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
        return mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.not_congr)
          #[mkRawNatLit w, nA.toOrig, evalA, ← mkEqSymm pA]
      let (node, st2) := mkStepNode w e bt mkPrf st1
      k node st2
  if e.isAppOfArity ``BitVec.rotateLeft 3 || e.isAppOfArity ``BitVec.rotateRight 3 then
    if let some rot ← evalConstNat? (e.getArg! 2) then
      let isLeft := e.isAppOfArity ``BitVec.rotateLeft 3
      let op := if isLeft then BVUnOp.rotateLeft rot else BVUnOp.rotateRight rot
      let congrName := if isLeft then ``Std.Tactic.BVDecide.Reflect.BitVec.rotateLeft_congr
        else ``Std.Tactic.BVDecide.Reflect.BitVec.rotateRight_congr
      return ← reflectCps w (e.getArg! 1) st fun nA st1 => do
        let bt := .un op nA.toTerm
        let mkPrf nVars xsExpr envExpr := do
          let pA ← nA.mkPrf nVars xsExpr envExpr
          let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
          return mkAppN (mkConst congrName)
            #[mkRawNatLit rot, mkRawNatLit w, nA.toOrig, evalA, ← mkEqSymm pA]
        let (node, st2) := mkStepNode w e bt mkPrf st1
        k node st2
  if e.isAppOfArity ``BitVec.reverse 2 || e.isAppOfArity ``BitVec.clz 2 ||
      e.isAppOfArity ``BitVec.cpop 2 then
    let (op, congrName) :=
      if e.isAppOfArity ``BitVec.reverse 2 then
        (BVUnOp.reverse, ``Std.Tactic.BVDecide.Reflect.BitVec.reverse_congr)
      else if e.isAppOfArity ``BitVec.clz 2 then
        (BVUnOp.clz, ``Std.Tactic.BVDecide.Reflect.BitVec.clz_congr)
      else
        (BVUnOp.cpop, ``Std.Tactic.BVDecide.Reflect.BitVec.cpop_congr)
    return ← reflectCps w (e.getArg! 1) st fun nA st1 => do
      let bt := .un op nA.toTerm
      let mkPrf nVars xsExpr envExpr := do
        let pA ← nA.mkPrf nVars xsExpr envExpr
        let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
        return mkAppN (mkConst congrName) #[mkRawNatLit w, nA.toOrig, evalA, ← mkEqSymm pA]
      let (node, st2) := mkStepNode w e bt mkPrf st1
      k node st2
  if e.isAppOfArity ``BitVec.sshiftRight 3 then
    if let some s ← evalConstNat? (e.getArg! 2) then
      return ← reflectCps w (e.getArg! 1) st fun nA st1 => do
        let bt := .un (.arithShiftRightConst s) nA.toTerm
        let mkPrf nVars xsExpr envExpr := do
          let pA ← nA.mkPrf nVars xsExpr envExpr
          mkCongrArg (← mkSshiftRightLam w s) pA
        let (node, st2) := mkStepNode w e bt mkPrf st1
        k node st2
  if e.isAppOfArity ``BitVec.sshiftRight' 4 then
    if let some nw ← evalConstNat? (e.getArg! 1) then
      return ← reflectVarShift w nw false true e (e.getArg! 2) (e.getArg! 3) st k
  if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
    if let some nw ← evalBvTyWidth? (e.getArg! 1) then
      return ← reflectVarShift w nw true false e (e.getArg! 4) (e.getArg! 5) st k
    if let some sh ← evalConstNat? (e.getArg! 5) then
      return ← reflectNatShift w true sh e (e.getArg! 4) st k
  if e.isAppOfArity ``BitVec.shiftLeft 3 then
    if let some sh ← evalConstNat? (e.getArg! 2) then
      return ← reflectNatShift w true sh e (e.getArg! 1) st k
  if e.isAppOfArity ``HShiftRight.hShiftRight 6 then
    if let some nw ← evalBvTyWidth? (e.getArg! 1) then
      return ← reflectVarShift w nw false false e (e.getArg! 4) (e.getArg! 5) st k
    if let some sh ← evalConstNat? (e.getArg! 5) then
      return ← reflectNatShift w false sh e (e.getArg! 4) st k
  if e.isAppOfArity ``BitVec.ushiftRight 3 then
    if let some sh ← evalConstNat? (e.getArg! 2) then
      return ← reflectNatShift w false sh e (e.getArg! 1) st k
  if e.isAppOfArity ``BitVec.setWidth 3 || e.isAppOfArity ``BitVec.zeroExtend 3 ||
      e.isAppOfArity ``BitVec.truncate 3 then
    if let some vw ← evalConstNat? (e.getArg! 0) then
      return ← reflectSetWidth w vw e (e.getArg! 2) st k
  if e.isAppOfArity ``BitVec.signExtend 3 then
    if let some vw ← evalConstNat? (e.getArg! 0) then
      if vw > 0 then
        return ← reflectSignExtend w vw e (e.getArg! 2) st k
  if e.isAppOfArity ``BitVec.extractLsb' 4 then
    if let (some vw, some lo, some len) :=
        (← evalConstNat? (e.getArg! 0), ← evalConstNat? (e.getArg! 1),
          ← evalConstNat? (e.getArg! 2)) then
      if len == w then
        return ← reflectCps vw (e.getArg! 3) st fun nA st1 => do
          let bt := .extract lo w nA.toTerm
          let mkPrf nVars xsExpr envExpr := do
            let pA ← nA.mkPrf nVars xsExpr envExpr
            let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
            return mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.extract_congr)
              #[mkRawNatLit lo, mkRawNatLit w, mkRawNatLit vw, nA.toOrig, evalA, ← mkEqSymm pA]
          let (node, st2) := mkStepNode w e bt mkPrf st1
          k node st2
  if e.isAppOfArity ``HAppend.hAppend 6 || e.isAppOfArity ``BitVec.append 4 then
    let (aExpr, bExpr) :=
      if e.isAppOfArity ``BitVec.append 4 then (e.getArg! 2, e.getArg! 3)
      else (e.getArg! 4, e.getArg! 5)
    if let (some w1, some w2) :=
        (← evalBvTyWidth? (← inferType aExpr), ← evalBvTyWidth? (← inferType bExpr)) then
      if h : w = w1 + w2 then
        return ← reflectAppend w w1 w2 h e aExpr bExpr st k
  if e.isAppOfArity ``BitVec.replicate 3 then
    if let (some w0, some n) :=
        (← evalConstNat? (e.getArg! 0), ← evalConstNat? (e.getArg! 1)) then
      if h : w = w0 * n then
        return ← reflectCps w0 (e.getArg! 2) st fun nA st1 => do
          let bt := .replicate n w nA.toTerm h
          let mkPrf nVars xsExpr envExpr := do
            let pA ← nA.mkPrf nVars xsExpr envExpr
            let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
            return mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.replicate_congr)
              #[mkRawNatLit n, mkRawNatLit w0, nA.toOrig, evalA, pA]
          let (node, st2) := mkStepNode w e bt mkPrf st1
          k node st2
  if e.isAppOfArity ``BitVec.cast 4 then
    if let (some w0, some w1) :=
        (← evalConstNat? (e.getArg! 0), ← evalConstNat? (e.getArg! 1)) then
      if w0 == w && w1 == w then
        return ← reflectCps w (e.getArg! 3) st k
  if e.isAppOfArity ``OfNat.ofNat 3 || e.isAppOfArity ``BitVec.ofNat 2 then
    if let some n ← evalConstNat? (e.getArg! 1) then
      let bt := .const (BitVec.ofNat w n)
      let mkPrf _ _ _ := mkEqRefl e
      return ← k (.leaf bt e mkPrf) st
  if let some e' ← tryUnfoldStep? e then
    return ← reflectCps w e' st fun node st1 =>
      match node with
      | .step stepId _ =>
        k node { st1 with cse := st1.cse.insert e (stepId, w) }
      | .leaf _ _ _ =>
        k node st1
  if e.hasLooseBVars then
    throwError m!"arisca_wasm_decide: unexpected loose bound variable in `{e}`"
  if let some idx := st.vars.findIdx? (fun v => v.val == e && v.w == w) then
    let bt := .prim idx w
    let mkPrf _ xsExpr envExpr := mkVarProof idx w e xsExpr envExpr
    return ← k (.leaf bt e mkPrf) st
  let idx := st.vars.size
  let st' := { st with vars := st.vars.push ⟨e, w⟩ }
  let bt := .prim idx w
  let mkPrf _ xsExpr envExpr := mkVarProof idx w e xsExpr envExpr
  k (.leaf bt e mkPrf) st'

private partial def reflectBin (w : Nat) (congrName : Name) (op : BVBinOp)
    (orig aExpr bExpr : Expr) (st : ReflState)
    (k : ReflNode w → ReflState → MetaM Expr) : MetaM Expr :=
  reflectCps w aExpr st fun nA st1 =>
    reflectCps w bExpr st1 fun nB st2 => do
      let bt := .bin nA.toTerm op nB.toTerm
      let mkPrf nVars xsExpr envExpr := do
        let pA ← nA.mkPrf nVars xsExpr envExpr
        let pB ← nB.mkPrf nVars xsExpr envExpr
        let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
        let evalB := mkEvalExpr nVars xsExpr envExpr nB.toTerm
        return mkAppN (mkConst congrName)
          #[mkRawNatLit w, nA.toOrig, nB.toOrig, evalA, evalB, pA, pB]
      let (node, st3) := mkStepNode w orig bt mkPrf st2
      k node st3

private partial def reflectSub (w : Nat) (orig aExpr bExpr : Expr) (st : ReflState)
    (k : ReflNode w → ReflState → MetaM Expr) : MetaM Expr :=
  reflectCps w aExpr st fun nA st1 =>
    reflectCps w bExpr st1 fun nB st2 => do
      let bt := .bin nA.toTerm .add (.bin (.un .not nB.toTerm) .add (.const 1#w))
      let mkPrf nVars xsExpr envExpr := do
        let pA ← nA.mkPrf nVars xsExpr envExpr
        let pB ← nB.mkPrf nVars xsExpr envExpr
        let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
        let evalB := mkEvalExpr nVars xsExpr envExpr nB.toTerm
        let pNotB := mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.not_congr)
          #[mkRawNatLit w, nB.toOrig, evalB, ← mkEqSymm pB]
        let notEvalB ← mkAppM ``Complement.complement #[evalB]
        let notOrigB ← mkAppM ``Complement.complement #[nB.toOrig]
        let bvOne := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit 1)
        let pNotOne := mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.add_congr)
          #[mkRawNatLit w, notOrigB, bvOne, notEvalB, bvOne, pNotB, mkEqReflBv w bvOne]
        let evalRhs ← mkAppM ``HAdd.hAdd #[notEvalB, bvOne]
        let origRhs ← mkAppM ``HAdd.hAdd #[notOrigB, bvOne]
        let pSum := mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.add_congr)
          #[mkRawNatLit w, nA.toOrig, origRhs, evalA, evalRhs, pA, pNotOne]
        let hSub := mkAppN (mkConst ``sub_eq_add_not_add_one)
          #[mkRawNatLit w, nA.toOrig, nB.toOrig]
        mkEqTrans pSum (← mkEqSymm hSub)
      let (node, st3) := mkStepNode w orig bt mkPrf st2
      k node st3

private partial def reflectNeg (w : Nat) (orig aExpr : Expr) (st : ReflState)
    (k : ReflNode w → ReflState → MetaM Expr) : MetaM Expr :=
  reflectCps w aExpr st fun nA st1 => do
    let bt := .bin (.un .not nA.toTerm) .add (.const 1#w)
    let mkPrf nVars xsExpr envExpr := do
      let pA ← nA.mkPrf nVars xsExpr envExpr
      let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
      let pNotA := mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.not_congr)
        #[mkRawNatLit w, nA.toOrig, evalA, ← mkEqSymm pA]
      let notEvalA ← mkAppM ``Complement.complement #[evalA]
      let notOrigA ← mkAppM ``Complement.complement #[nA.toOrig]
      let bvOne := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit 1)
      let pSum := mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.add_congr)
        #[mkRawNatLit w, notOrigA, bvOne, notEvalA, bvOne, pNotA, mkEqReflBv w bvOne]
      let hNeg := mkAppN (mkConst ``neg_eq_not_add_one) #[mkRawNatLit w, nA.toOrig]
      mkEqTrans pSum (← mkEqSymm hNeg)
    let (node, st2) := mkStepNode w orig bt mkPrf st1
    k node st2

private partial def reflectAppend (w w1 w2 : Nat) (h : w = w1 + w2) (orig aExpr bExpr : Expr)
    (st : ReflState) (k : ReflNode w → ReflState → MetaM Expr) : MetaM Expr :=
  reflectCps w1 aExpr st fun nA st1 =>
    reflectCps w2 bExpr st1 fun nB st2 => do
      let bt := .append nA.toTerm nB.toTerm h
      let mkPrf nVars xsExpr envExpr := do
        let pA ← nA.mkPrf nVars xsExpr envExpr
        let pB ← nB.mkPrf nVars xsExpr envExpr
        let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
        let evalB := mkEvalExpr nVars xsExpr envExpr nB.toTerm
        return mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.append_congr)
          #[mkRawNatLit w1, mkRawNatLit w2, nA.toOrig, evalA, nB.toOrig, evalB, pA, pB]
      let (node, st3) := mkStepNode w orig bt mkPrf st2
      k node st3

private partial def reflectVarShift (w nw : Nat) (isLeft isArith : Bool) (orig aExpr bExpr : Expr)
    (st : ReflState) (k : ReflNode w → ReflState → MetaM Expr) : MetaM Expr :=
  reflectCps w aExpr st fun nA st1 =>
    reflectCps nw bExpr st1 fun nB st2 => do
      let bt :=
        if isArith then .arithShiftRight nA.toTerm nB.toTerm
        else if isLeft then .shiftLeft nA.toTerm nB.toTerm
        else .shiftRight nA.toTerm nB.toTerm
      let congrName :=
        if isArith then ``Std.Tactic.BVDecide.Reflect.BitVec.arithShiftRight_congr
        else if isLeft then ``Std.Tactic.BVDecide.Reflect.BitVec.shiftLeft_congr
        else ``Std.Tactic.BVDecide.Reflect.BitVec.shiftRight_congr
      let mkPrf nVars xsExpr envExpr := do
        let pA ← nA.mkPrf nVars xsExpr envExpr
        let pB ← nB.mkPrf nVars xsExpr envExpr
        let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
        let evalB := mkEvalExpr nVars xsExpr envExpr nB.toTerm
        let pSym := mkAppN (mkConst congrName)
          #[mkRawNatLit w, mkRawNatLit nw, nA.toOrig, nB.toOrig, evalA, evalB, pA, pB]
        mkEqSymm pSym
      let (node, st3) := mkStepNode w orig bt mkPrf st2
      k node st3

private partial def reflectNatShift (w : Nat) (isLeft : Bool) (sh : Nat) (orig aExpr : Expr)
    (st : ReflState) (k : ReflNode w → ReflState → MetaM Expr) : MetaM Expr := do
  if sh == 0 then
    return ← reflectCps w aExpr st fun nA st1 => do
      let bt := nA.toTerm
      let lemmaName := if isLeft then ``BitVec.shiftLeft_zero else ``BitVec.ushiftRight_zero
      let mkPrf nVars xsExpr envExpr := do
        let pA ← nA.mkPrf nVars xsExpr envExpr
        let hZero := mkApp2 (mkConst lemmaName) (mkRawNatLit w) nA.toOrig
        mkEqTrans pA (← mkEqSymm hZero)
      let (node, st2) := mkStepNode w orig bt mkPrf st1
      k node st2
  if w ≤ sh then
    let bt := .const (0#w)
    let lemmaName := if isLeft then ``shiftLeft_nat_ge_zero else ``ushiftRight_nat_ge_zero
    let mkPrf _ _ _ := do
      let hGePrf ← mkDecideCore (← mkAppM ``LE.le #[mkRawNatLit w, mkRawNatLit sh])
      let hZero := mkAppN (mkConst lemmaName)
        #[mkRawNatLit w, mkRawNatLit sh, hGePrf, aExpr]
      mkEqSymm hZero
    return ← k (.leaf bt orig mkPrf) st
  reflectCps w aExpr st fun nA st1 => do
    let bvSh : BitVec w := BitVec.ofNat w sh
    let bt :=
      if isLeft then .shiftLeft nA.toTerm (.const bvSh)
      else .shiftRight nA.toTerm (.const bvSh)
    let congrName := if isLeft then ``Std.Tactic.BVDecide.Reflect.BitVec.shiftLeft_congr
      else ``Std.Tactic.BVDecide.Reflect.BitVec.shiftRight_congr
    let natEqName := if isLeft then ``shiftLeft_nat_eq_bv else ``ushiftRight_nat_eq_bv
    let mkPrf nVars xsExpr envExpr := do
      let pA ← nA.mkPrf nVars xsExpr envExpr
      let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
      let bvShExpr := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit sh)
      let pShSym := mkAppN (mkConst congrName)
        #[mkRawNatLit w, mkRawNatLit w, nA.toOrig, bvShExpr, evalA, bvShExpr,
          pA, mkEqReflBv w bvShExpr]
      let pSh ← mkEqSymm pShSym
      let hLt ← mkDecideCore (← mkAppM ``LT.lt #[mkRawNatLit sh, mkRawNatLit w])
      let hNatEq := mkAppN (mkConst natEqName)
        #[mkRawNatLit w, mkRawNatLit sh, hLt, nA.toOrig]
      mkEqTrans pSh (← mkEqSymm hNatEq)
    let (node, st2) := mkStepNode w orig bt mkPrf st1
    k node st2

private partial def reflectSetWidth (w vw : Nat) (orig aExpr : Expr) (st : ReflState)
    (k : ReflNode w → ReflState → MetaM Expr) : MetaM Expr :=
  reflectCps vw aExpr st fun nA st1 => do
    if w ≤ vw then
      let bt := .extract 0 w nA.toTerm
      let mkPrf nVars xsExpr envExpr := do
        let pA ← nA.mkPrf nVars xsExpr envExpr
        let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
        let pEx := mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.extract_congr)
          #[mkRawNatLit 0, mkRawNatLit w, mkRawNatLit vw, nA.toOrig, evalA, ← mkEqSymm pA]
        let hLe ← mkDecideCore (← mkAppM ``LE.le #[mkRawNatLit w, mkRawNatLit vw])
        let hSw := mkAppN (mkConst ``BitVec.setWidth_eq_extractLsb')
          #[mkRawNatLit vw, nA.toOrig, mkRawNatLit w, hLe]
        mkEqTrans pEx (← mkEqSymm hSw)
      let (node, st2) := mkStepNode w orig bt mkPrf st1
      k node st2
    else if h : w = (w - vw) + vw then
      let pad : BitVec (w - vw) := 0#(w - vw)
      let bt := .append (.const pad) nA.toTerm h
      let mkPrf nVars xsExpr envExpr := do
        let pA ← nA.mkPrf nVars xsExpr envExpr
        let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
        let padExpr := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit (w - vw)) (mkRawNatLit 0)
        let pApp := mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.append_congr)
          #[mkRawNatLit (w - vw), mkRawNatLit vw, padExpr, padExpr,
            nA.toOrig, evalA, mkEqReflBv (w - vw) padExpr, pA]
        let hLt ← mkDecideCore (← mkAppM ``LT.lt #[mkRawNatLit vw, mkRawNatLit w])
        let hSw := mkAppN (mkConst ``setWidth_gt_eq_append)
          #[mkRawNatLit vw, mkRawNatLit w, hLt, nA.toOrig, mkEqReflNat w]
        mkEqTrans pApp (← mkEqSymm hSw)
      let (node, st2) := mkStepNode w orig bt mkPrf st1
      k node st2
    else
      throwError "arisca_wasm_decide: invalid setWidth arithmetic"

private partial def reflectSignExtend (w vw : Nat) (orig aExpr : Expr) (st : ReflState)
    (k : ReflNode w → ReflState → MetaM Expr) : MetaM Expr :=
  reflectCps vw aExpr st fun nA st1 => do
    if w ≤ vw then
      let bt := .extract 0 w nA.toTerm
      let mkPrf nVars xsExpr envExpr := do
        let pA ← nA.mkPrf nVars xsExpr envExpr
        let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
        let pEx := mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.extract_congr)
          #[mkRawNatLit 0, mkRawNatLit w, mkRawNatLit vw, nA.toOrig, evalA, ← mkEqSymm pA]
        let hLe ← mkDecideCore (← mkAppM ``LE.le #[mkRawNatLit w, mkRawNatLit vw])
        let hSw := mkAppN (mkConst ``BitVec.setWidth_eq_extractLsb')
          #[mkRawNatLit vw, nA.toOrig, mkRawNatLit w, hLe]
        let hSext := mkAppN (mkConst ``BitVec.signExtend_eq_setWidth_of_le)
          #[mkRawNatLit vw, nA.toOrig, mkRawNatLit w, hLe]
        mkEqTrans (← mkEqTrans pEx (← mkEqSymm hSw)) (← mkEqSymm hSext)
      let (node, st2) := mkStepNode w orig bt mkPrf st1
      k node st2
    else
      let padLen := w - vw
      if hRep : padLen = 1 * padLen then
        if hApp : w = padLen + vw then
          let msbBt : BVTerm 1 := .extract (vw - 1) 1 nA.toTerm
          let bt := .append (.replicate padLen padLen msbBt hRep) nA.toTerm hApp
          let mkPrf nVars xsExpr envExpr := do
            let pA ← nA.mkPrf nVars xsExpr envExpr
            let evalA := mkEvalExpr nVars xsExpr envExpr nA.toTerm
            let pMsb := mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.extract_congr)
              #[mkRawNatLit (vw - 1), mkRawNatLit 1, mkRawNatLit vw,
                nA.toOrig, evalA, ← mkEqSymm pA]
            let msbOrig ← mkAppM ``BitVec.extractLsb'
              #[mkRawNatLit (vw - 1), mkRawNatLit 1, nA.toOrig]
            let msbEval ← mkAppM ``BitVec.extractLsb'
              #[mkRawNatLit (vw - 1), mkRawNatLit 1, evalA]
            let pRep := mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.replicate_congr)
              #[mkRawNatLit padLen, mkRawNatLit 1, msbOrig, msbEval, pMsb]
            let repOrig ← mkAppM ``BitVec.replicate #[mkRawNatLit padLen, msbOrig]
            let repEval ← mkAppM ``BitVec.replicate #[mkRawNatLit padLen, msbEval]
            let pApp := mkAppN (mkConst ``Std.Tactic.BVDecide.Reflect.BitVec.append_congr)
              #[mkRawNatLit padLen, mkRawNatLit vw,
                repOrig, repEval, nA.toOrig, evalA, pRep, pA]
            let h0 ← mkDecideCore (← mkAppM ``LT.lt #[mkRawNatLit 0, mkRawNatLit vw])
            let hLt ← mkDecideCore (← mkAppM ``LT.lt #[mkRawNatLit vw, mkRawNatLit w])
            let hSext := mkAppN (mkConst ``signExtend_gt_eq_append)
              #[mkRawNatLit vw, mkRawNatLit w, h0, hLt, nA.toOrig, mkEqReflNat w]
            mkEqTrans pApp (← mkEqSymm hSext)
          let (node, st2) := mkStepNode w orig bt mkPrf st1
          k node st2
        else throwError "arisca_wasm_decide: invalid signExtend append arithmetic"
      else throwError "arisca_wasm_decide: invalid signExtend replicate arithmetic"

end

private def mkVarsListExpr (vars : Array VarEntry) : Expr :=
  let nil := mkApp (mkConst ``List.nil [0]) sigmaBvTy
  vars.reverse.foldl (fun acc v =>
    mkApp3 (mkConst ``List.cons [0]) sigmaBvTy (mkSigmaBv v.w v.val) acc) nil

private def mkVarWidthsExpr (vars : Array VarEntry) : Expr :=
  let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Nat)
  vars.reverse.foldl (fun acc v =>
    mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit v.w) acc) nil

private def mkProgExpr (w nVars : Nat) (nL : ReflNode w) (nR : ReflNode w) (st : ReflState) :
    Expr :=
  let varWsExpr := mkVarWidthsExpr st.vars
  let nilSteps := mkApp (mkConst ``List.nil [0]) sigmaBvExprTy
  let stepsRevExpr := st.steps.foldl (fun acc s =>
    let bve := bvExprToExpr (s.bt.toBVExpr nVars)
    mkApp3 (mkConst ``List.cons [0]) sigmaBvExprTy (mkSigmaBvExpr s.w bve) acc) nilSteps
  let lhsExpr := bvExprToExpr (nL.toTerm.toBVExpr nVars)
  let rhsExpr := bvExprToExpr (nR.toTerm.toBVExpr nVars)
  mkAppN (mkConst ``BVDagProg.mk)
    #[varWsExpr, stepsRevExpr, mkRawNatLit w, lhsExpr, rhsExpr]

private partial def buildDagProof (w : Nat) (lhsOrig rhsOrig : Expr)
    (nL : ReflNode w) (nR : ReflNode w) (st : ReflState)
    (witness : AriscaUnsatWitness) : MetaM Expr := do
  let nVars := st.vars.size
  let xsExpr := mkVarsListExpr st.vars
  let p0 := mkApp (mkConst ``List.nil [0]) sigmaBvExprTy
  let v0 := mkApp (mkConst ``List.nil [0]) sigmaBvTy
  let h0 ← mkEqRefl (← mkAppM ``evalBVSteps #[xsExpr, p0])
  go 0 p0 v0 h0 #[] nVars xsExpr
where
  go (idx : Nat) (pCur vCur hEnvCur : Expr) (fvars : Array Expr)
      (nVars : Nat) (xsExpr : Expr) : MetaM Expr := do
    if idx < st.steps.size then
      let s := st.steps[idx]!
      let swExpr := mkRawNatLit s.w
      let bveExpr := bvExprToExpr (s.bt.toBVExpr nVars)
      let pNextVal := mkApp3 (mkConst ``List.cons [0]) sigmaBvExprTy
        (mkSigmaBvExpr s.w bveExpr) pCur
      let vNextVal := mkApp3 (mkConst ``List.cons [0]) sigmaBvTy
        (mkSigmaBv s.w s.orig) vCur
      let pListTy := mkApp (mkConst ``List [0]) sigmaBvExprTy
      let vListTy := mkApp (mkConst ``List [0]) sigmaBvTy
      withLetDecl `p pListTy pNextVal (nondep := false) fun pNext =>
        withLetDecl `v vListTy vNextVal (nondep := false) fun vNext => do
          let hv ← s.mkPrf nVars xsExpr vCur
          let hEnvNext := mkAppN (mkConst ``evalBVSteps_cons_step)
            #[xsExpr, swExpr, bveExpr, pCur, vCur, s.orig, hEnvCur, hv]
          go (idx + 1) pNext vNext hEnvNext (fvars.push pNext |>.push vNext) nVars xsExpr
    else
      let progConst := mkConst witness.progName
      let lhsExpr := bvExprToExpr (nL.toTerm.toBVExpr nVars)
      let rhsExpr := bvExprToExpr (nR.toTerm.toBVExpr nVars)
      let hw1Prf ← mkDecideCore (← mkAppM ``LE.le #[mkRawNatLit 1, mkRawNatLit w])
      let hw128Prf ← mkDecideCore (← mkAppM ``LE.le #[mkRawNatLit w, mkRawNatLit 128])
      let varWsExpr := mkVarWidthsExpr st.vars
      let hxsPrf ← mkExpectedTypeHint (← mkEqRefl varWsExpr)
        (← mkEq (← mkAppM ``List.map #[mkApp2 (mkConst ``Sigma.fst [0, 0])
          (mkConst ``Nat) sigmaBvPred, xsExpr])
          (← mkAppM ``BVDagProg.varWidths #[progConst]))
      let varsInExpr ← mkAppM ``BVDagProg.varsIn #[progConst]
      let hvarsPrf ← mkExpectedTypeHint
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
        (← mkEq varsInExpr (mkConst ``true))
      let capBound ← mkAppM ``BVDagProg.dagSizeBound #[progConst]
      let hcapPrf ← mkDecideCore
        (← mkAppM ``LT.lt #[← mkAppM ``HMul.hMul #[mkRawNatLit 2, capBound],
          mkRawNatLit 4294967296])
      let hCore := mkAppN (mkConst ``arisca_wasm_sound_bv_dag_fast)
        #[progConst, hw1Prf, hw128Prf, xsExpr, hxsPrf, hvarsPrf, hcapPrf, mkConst witness.axName]
      let hEvalL0 ← nL.mkPrf nVars xsExpr vCur
      let hEvalR0 ← nR.mkPrf nVars xsExpr vCur
      let lhsLam ← withLocalDeclD `env (mkApp (mkConst ``List [0]) sigmaBvTy) fun env => do
        mkLambdaFVars #[env] (← mkAppM ``evalBVExpr #[xsExpr, env, lhsExpr])
      let rhsLam ← withLocalDeclD `env (mkApp (mkConst ``List [0]) sigmaBvTy) fun env => do
        mkLambdaFVars #[env] (← mkAppM ``evalBVExpr #[xsExpr, env, rhsExpr])
      let hEvalL ← mkEqTrans (← mkCongrArg lhsLam hEnvCur) hEvalL0
      let hEvalR ← mkEqTrans (← mkCongrArg rhsLam hEnvCur) hEvalR0
      let prf ← mkEqTrans (← mkEqSymm hEvalL) (← mkEqTrans hCore hEvalR)
      let sealed ← mkExpectedTypeHint prf (← mkEq lhsOrig rhsOrig)
      mkLetFVars fvars sealed (usedLetOnly := false) (generalizeNondepLet := false)

private def wordToBitVecThms : Array Name := #[
  ``UInt8.toBitVec_add, ``UInt8.toBitVec_sub, ``UInt8.toBitVec_mul, ``UInt8.toBitVec_neg,
  ``UInt8.toBitVec_and, ``UInt8.toBitVec_or, ``UInt8.toBitVec_xor, ``UInt8.toBitVec_not,
  ``UInt8.toBitVec_div, ``UInt8.toBitVec_mod, ``UInt8.toBitVec_shiftLeft,
  ``UInt8.toBitVec_shiftRight, ``UInt8.toBitVec_ofNat,
  ``UInt16.toBitVec_add, ``UInt16.toBitVec_sub, ``UInt16.toBitVec_mul, ``UInt16.toBitVec_neg,
  ``UInt16.toBitVec_and, ``UInt16.toBitVec_or, ``UInt16.toBitVec_xor, ``UInt16.toBitVec_not,
  ``UInt16.toBitVec_div, ``UInt16.toBitVec_mod, ``UInt16.toBitVec_shiftLeft,
  ``UInt16.toBitVec_shiftRight, ``UInt16.toBitVec_ofNat,
  ``UInt32.toBitVec_add, ``UInt32.toBitVec_sub, ``UInt32.toBitVec_mul, ``UInt32.toBitVec_neg,
  ``UInt32.toBitVec_and, ``UInt32.toBitVec_or, ``UInt32.toBitVec_xor, ``UInt32.toBitVec_not,
  ``UInt32.toBitVec_div, ``UInt32.toBitVec_mod, ``UInt32.toBitVec_shiftLeft,
  ``UInt32.toBitVec_shiftRight, ``UInt32.toBitVec_ofNat,
  ``UInt64.toBitVec_add, ``UInt64.toBitVec_sub, ``UInt64.toBitVec_mul, ``UInt64.toBitVec_neg,
  ``UInt64.toBitVec_and, ``UInt64.toBitVec_or, ``UInt64.toBitVec_xor, ``UInt64.toBitVec_not,
  ``UInt64.toBitVec_div, ``UInt64.toBitVec_mod, ``UInt64.toBitVec_shiftLeft,
  ``UInt64.toBitVec_shiftRight, ``UInt64.toBitVec_ofNat,
  ``Int8.toBitVec_add, ``Int8.toBitVec_sub, ``Int8.toBitVec_mul, ``Int8.toBitVec_neg,
  ``Int8.toBitVec_and, ``Int8.toBitVec_or, ``Int8.toBitVec_xor, ``Int8.toBitVec_not,
  ``Int8.toBitVec_ofNat,
  ``Int16.toBitVec_add, ``Int16.toBitVec_sub, ``Int16.toBitVec_mul, ``Int16.toBitVec_neg,
  ``Int16.toBitVec_and, ``Int16.toBitVec_or, ``Int16.toBitVec_xor, ``Int16.toBitVec_not,
  ``Int16.toBitVec_ofNat,
  ``Int32.toBitVec_add, ``Int32.toBitVec_sub, ``Int32.toBitVec_mul, ``Int32.toBitVec_neg,
  ``Int32.toBitVec_and, ``Int32.toBitVec_or, ``Int32.toBitVec_xor, ``Int32.toBitVec_not,
  ``Int32.toBitVec_ofNat,
  ``Int64.toBitVec_add, ``Int64.toBitVec_sub, ``Int64.toBitVec_mul, ``Int64.toBitVec_neg,
  ``Int64.toBitVec_and, ``Int64.toBitVec_or, ``Int64.toBitVec_xor, ``Int64.toBitVec_not,
  ``Int64.toBitVec_ofNat
]

private def needsWordPreSimp (tgt : Expr) : Bool :=
  (tgt.find? fun sub =>
    match sub with
    | .const n _ =>
      let s := n.toString
      s.startsWith "UInt" || s.startsWith "Int" || s.endsWith "toBitVec"
    | _ => false).isSome

private def ariscaPreSimp (goal : MVarId) : MetaM MVarId := do
  let tgt ← instantiateMVars (← goal.getType)
  let some (ty, lhs, rhs) := tgt.eq? | return goal
  let tyWhnf ← whnf ty
  let mut g := goal
  let eqLemma? : Option Name :=
    if tyWhnf.isConstOf ``UInt8 then some ``UInt8.eq_of_toBitVec_eq
    else if tyWhnf.isConstOf ``UInt16 then some ``UInt16.eq_of_toBitVec_eq
    else if tyWhnf.isConstOf ``UInt32 then some ``UInt32.eq_of_toBitVec_eq
    else if tyWhnf.isConstOf ``UInt64 then some ``UInt64.eq_of_toBitVec_eq
    else none
  let injLemma? : Option Name :=
    if tyWhnf.isConstOf ``Int8 then some ``Int8.toBitVec_inj
    else if tyWhnf.isConstOf ``Int16 then some ``Int16.toBitVec_inj
    else if tyWhnf.isConstOf ``Int32 then some ``Int32.toBitVec_inj
    else if tyWhnf.isConstOf ``Int64 then some ``Int64.toBitVec_inj
    else none
  if let some lem := eqLemma? then
    let gs ← g.apply (mkConst lem)
    g := gs.head!
  else if let some lem := injLemma? then
    let gs ← g.apply (← mkAppM ``Iff.mp #[mkAppN (mkConst lem) #[lhs, rhs]])
    g := gs.head!
  let tgt2 ← g.withContext do instantiateMVars (← g.getType)
  if !needsWordPreSimp tgt2 then
    return g
  let mut simpThms : SimpTheorems := {}
  for nm in wordToBitVecThms do
    simpThms ← simpThms.addConst nm
  let cfg : Simp.Config := { zeta := false, zetaDelta := false, failIfUnchanged := false }
  let ctx ← Simp.mkContext cfg #[simpThms] {}
  let (res?, _) ← simpTarget g ctx
  match res? with
  | some g' => return g'
  | none => throwError "arisca_wasm_decide: goal closed unexpectedly by ariscaPreSimp"

private def runAriscaWasmDecide : TacticM Unit := do
  evalTactic (← `(tactic| intros))
  let goal0 ← getMainGoal
  let goal ← goal0.withContext do ariscaPreSimp goal0
  replaceMainGoal [goal]
  goal.withContext do
    let tTotal0 ← IO.monoNanosNow
    let tgt ← instantiateMVars (← goal.getType)
    let some (ty, lhs, rhs) := tgt.eq?
      | throwError m!"arisca_wasm_decide: expected equality goal, got `{tgt}`"
    let tyWhnf ← whnf ty
    if !tyWhnf.isAppOfArity ``BitVec 1 then
      throwError m!"arisca_wasm_decide: expected `BitVec w` equality, got `{tyWhnf}`"
    let some w ← evalConstNat? (tyWhnf.getArg! 0)
      | throwError m!"arisca_wasm_decide: bitwidth must be a constant Nat literal"
    if w < 1 || w > 128 then
      throwError m!"arisca_wasm_decide: bitwidth {w} must satisfy 1 ≤ w ≤ 128"
    let prf ← reflectCps w lhs {} fun nL st1 =>
      reflectCps w rhs st1 fun nR st2 => do
        let nVars := st2.vars.size
        let bvSteps := st2.steps.toList.reverse.map fun s =>
          (⟨s.w, s.bt.toBVExpr nVars⟩ : Σ k, BVExpr k)
        let prog : BVDagProg := {
          varWidths := st2.vars.toList.map (·.w)
          steps := bvSteps
          width := w
          lhs := nL.toTerm.toBVExpr nVars
          rhs := nR.toTerm.toBVExpr nVars
        }
        if !(2 * prog.dagSizeBound < 4294967296) then
          throwError "arisca_wasm_decide: AIG bound exceeds 32-bit capacity"
        let (g, outsL, outsR) := blastBVDag prog
        let tBlast1 ← IO.monoNanosNow
        let aigBytes := aigerOfBitblast g (outsL ++ outsR)
        let progExpr := mkProgExpr w nVars nL nR st2
        let (witness, stats) ← solveAndMintWitness progExpr aigBytes
        let tElab0 ← IO.monoNanosNow
        let p ← buildDagProof w nL.toOrig nR.toOrig nL nR st2 witness
        let tTotal1 ← IO.monoNanosNow
        if (← IO.getEnv "ARISCA_WASM_PROFILE") == some "1" then
          IO.eprintln s!"[arisca_wasm_profile] w={w} A={g.nodes.size} vars={st2.vars.size} \
            steps={st2.steps.size} reflect_blast_ms={nsToMs tTotal0 tBlast1} \
            so_ms={stats.soMs} runner_ms={stats.runnerMs} solve_ms={stats.solveMs} \
            proof_ms={nsToMs tElab0 tTotal1} total_ms={nsToMs tTotal0 tTotal1}"
        return p
    goal.assign prf

end

public section

/-- Solve `BitVec w` (`1 ≤ w ≤ 128`) and `UInt8..64`/`Int8..64` equality goals by reflecting
into a `let`-DAG `BVDagProg` over `Std.Tactic.BVDecide.BVExpr`, bitblasting to AIGER via
`blastBVDag`, running the cached-`dlopen` live Wasm-sandboxed ARiSCA `.so`, minting an `.abbrev`
`_prog_def` + closed `_leanqbe.arisca_wasm.ax_N`, and closing via `arisca_wasm_sound_bv_dag_fast`.
-/
elab "arisca_wasm_decide" : tactic => runAriscaWasmDecide

end

end LeanQbeTest.T.WasmAriscaPilotTactic
