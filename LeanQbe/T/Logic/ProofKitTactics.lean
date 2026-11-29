module

public import LeanQbe.T.Logic.ProofKitRules
public import LeanQbe.T.Logic.C0StepRules
public import LeanQbe.T.Logic.C0StepAttr
public import LeanQbe.T.Logic.C0Agrees
public import LeanQbe.T.Logic.ProofKitMasks
public meta import Lean
public meta import LeanQbe.T.Logic.C0StepAttr
public meta import LeanQbe.T.Logic.ProofKitRules
public meta import LeanQbe.T.Logic.C0StepRules
public meta import LeanQbe.T.Logic.ProofKitMasks

/-!
# `ProofKitTactics`: `bv_c0` Simprocs, `c0_bv*_omega`, `clearexcept`, `state_frame`
-/

set_option autoImplicit false

namespace LeanQbe.T.ProofKit

/-! ## 3. Meta Infrastructure: `bv_c0` Simprocs, `c0_bv_omega`, `state_frame` -/

public section

open Lean Meta Elab Tactic

meta def evalNatExpr? (e : Lean.Expr) : MetaM (Option Nat) :=
  Meta.getNatValue? e

private meta def evalBvLitVal? (e : Lean.Expr) : MetaM (Option (Nat × Nat)) := do
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.ofNat 2 then
    let args := e.getAppArgs
    let some w ← evalNatExpr? args[0]! | return none
    let some n ← evalNatExpr? args[1]! | return none
    return some (w, n % 2 ^ w)
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let args := e.getAppArgs
    let ty := args[0]!
    if ty.isAppOfArity ``BitVec 1 then
      let some w ← evalNatExpr? ty.appArg! | return none
      let some n ← evalNatExpr? args[1]! | return none
      return some (w, n % 2 ^ w)
  return none

private meta def evalCastToNatSimproc (castNm thmNm : Name) (e : Lean.Expr) :
    SimpM Simp.Step := do
  if e.hasLooseBVars then return .continue
  unless e.isAppOfArity ``BitVec.toNat 2 do return .continue
  let inner := e.appArg!.consumeMData
  unless inner.isAppOfArity castNm 3 do return .continue
  let args := inner.getAppArgs
  let nE := args[0]!
  let wE := args[1]!
  let xE := args[2]!
  let some n ← evalNatExpr? nE | return .continue
  let some w ← evalNatExpr? wE | return .continue
  if n ≤ w then
    let lhs := mkApp2 (mkConst ``BitVec.toNat) nE xE
    let reflTrue ← mkEqRefl (mkConst ``Bool.true)
    let prf := mkApp4 (mkConst thmNm) nE wE xE reflTrue
    return .done { expr := lhs, proof? := some prf }
  return .continue

/-- Kernel-sound pre-`simproc` reducing `(x.setWidth w).toNat` to `x.toNat` for any concrete
widths `n ≤ w`, using `bv_c0_toNat_setWidth_of_ble` with `Eq.refl true`. -/
simproc ↑ [bv_c0] bv_c0_setWidth_toNat (BitVec.toNat (BitVec.setWidth _ _)) :=
  evalCastToNatSimproc ``BitVec.setWidth ``bv_c0_toNat_setWidth_of_ble

/-- Kernel-sound pre-`simproc` reducing `(x.truncate w).toNat` to `x.toNat` for concrete
widths `n ≤ w`. -/
simproc ↑ [bv_c0] bv_c0_truncate_toNat (BitVec.toNat (BitVec.truncate _ _)) :=
  evalCastToNatSimproc ``BitVec.truncate ``bv_c0_toNat_truncate_of_ble

/-- Kernel-sound pre-`simproc` evaluating concrete `(BitVec.signExtend w lit).toNat` for
`n, w ≤ 64` via `Eq.refl`. -/
simproc ↑ [bv_c0] bv_c0_signExtend_toNat (BitVec.toNat (BitVec.signExtend _ _)) := fun e => do
  if e.hasLooseBVars then return .continue
  unless e.isAppOfArity ``BitVec.toNat 2 do return .continue
  let inner := e.appArg!.consumeMData
  unless inner.isAppOfArity ``BitVec.signExtend 3 do return .continue
  let args := inner.getAppArgs
  let some n ← evalNatExpr? args[0]! | return .continue
  let some w ← evalNatExpr? args[1]! | return .continue
  let some (wn, k) ← evalBvLitVal? args[2]! | return .continue
  if wn == n && n ≤ 64 && w ≤ 64 then
    let val := ((BitVec.ofNat n k).signExtend w).toNat
    let numE := mkNatLit val
    let prf ← mkEqRefl e
    return .done { expr := numE, proof? := some prf }
  return .continue

/-- Kernel-sound pre-`simproc` reducing concrete `(@OfNat.ofNat (BitVec w) n _).toNat`
directly to the numeral `n` when `n < 2 ^ w`. -/
simproc ↑ [bv_c0] bv_c0_ofNat_toNat (BitVec.toNat (@OfNat.ofNat (BitVec _) _ _)) := fun e => do
  if e.hasLooseBVars then return .continue
  unless e.isAppOfArity ``BitVec.toNat 2 do return .continue
  let inner := e.appArg!
  unless inner.isAppOfArity ``OfNat.ofNat 3 do return .continue
  let args := inner.getAppArgs
  let tyE := args[0]!
  let nE := args[1]!
  let some w ← evalNatExpr? e.appFn!.appArg! | return .continue
  let some n ← evalNatExpr? nE | return .continue
  if n < 2 ^ w && tyE.isAppOfArity ``BitVec 1 then
    let numE := mkNatLit n
    let prf ← mkEqRefl e
    return .done { expr := numE, proof? := some prf }
  return .continue

private meta def heavyConstNames : Array Name := #[
  ``LeanQbe.T.wp, ``LeanQbe.T.Closed, ``LeanQbe.T.Expr, ``LeanQbe.T.Blocks,
  ``LeanQbe.T.Env, ``LeanQbe.T.TableImpl, ``Mem, ``Std.ExtHashMap, ``Std.ExtHashMap.sep
]

private meta def exprHasHeavyConst (e : Lean.Expr) : Bool :=
  (e.find? fun sub => match sub with
    | .const nm _ => heavyConstNames.contains nm
    | _ => false).isSome

private meta def collectHeavyFVars : MetaM (Std.HashSet FVarId) := do
  let mut out : Std.HashSet FVarId := {}
  for decl in ← getLCtx do
    if !decl.isImplementationDetail then
      if exprHasHeavyConst decl.type then
        out := out.insert decl.fvarId
  return out

private meta def isHeavyContextProp (heavyFVars : Std.HashSet FVarId) (ty : Lean.Expr) : Bool :=
  exprHasHeavyConst ty ||
  (ty.find? fun sub => match sub with
    | .fvar fid => heavyFVars.contains fid
    | _ => false).isSome

private meta def propFactsFromLCtx : MetaM (List Lean.Expr) := do
  let heavyFVars ← collectHeavyFVars
  let mut facts : List Lean.Expr := []
  for decl in ← getLCtx do
    if !decl.isImplementationDetail then
      if !isHeavyContextProp heavyFVars decl.type then
        if ← isProp decl.type then
          facts := decl.toExpr :: facts
  return facts

private meta def tryProveWithOmega? (goalTy : Lean.Expr) : MetaM (Option Lean.Expr) := do
  withoutModifyingState do
    try
      let mvar ← mkFreshExprSyntheticOpaqueMVar goalTy
      if let some gFalse ← mvar.mvarId!.falseOrByContra then
        gFalse.withContext do
          let facts ← propFactsFromLCtx
          Lean.Elab.Tactic.Omega.omega facts gFalse
      let prf ← instantiateMVars mvar
      if prf.hasExprMVar then return none
      return some prf
    catch _ =>
      return none

/-- Reduce `2 ^ k` for concrete Nat literals `k ≤ 64` so `omega` handles `x * 2 ^ k`
and `x / 2 ^ k` linearly. Uses plain kernel `Eq.refl`. -/
simproc c0PowSimproc ((2 : Nat) ^ _) := fun e => do
  if e.hasLooseBVars then return .continue
  unless e.isAppOfArity ``HPow.hPow 6 do return .continue
  let args := e.getAppArgs
  unless args[0]!.isConstOf ``Nat && args[1]!.isConstOf ``Nat && args[2]!.isConstOf ``Nat do
    return .continue
  let some b ← evalNatExpr? args[4]! | return .continue
  let some k ← evalNatExpr? args[5]! | return .continue
  if b == 2 && k ≤ 64 then
    let valE := mkNatLit (2 ^ k)
    let prf ← mkEqRefl e
    return .done { expr := valE, proof? := some prf }
  return .continue

/-- Bottom-up `simproc` normalizing `(x.signExtend w).toNat` for symbolic nonneg `x`
when `n ≤ w` and `omega` proves `x.toNat < 2 ^ (n - 1)`. -/
simproc ↓ c0SignExtendSimproc (BitVec.toNat (BitVec.signExtend _ _)) := fun e => do
  if e.hasLooseBVars then return .continue
  unless e.isAppOfArity ``BitVec.toNat 2 do return .continue
  let inner := e.appArg!.consumeMData
  unless inner.isAppOfArity ``BitVec.signExtend 3 do return .continue
  let args := inner.getAppArgs
  let nE := args[0]!
  let wE := args[1]!
  let xE := args[2]!
  let some n ← evalNatExpr? nE | return .continue
  let some w ← evalNatExpr? wE | return .continue
  unless 0 < n && n ≤ w && n ≤ 64 do return .continue
  let xToNat := mkApp2 (mkConst ``BitVec.toNat) nE xE
  let resX ← Simp.simp xToNat
  let nx := resX.expr
  let hx ← resX.getProof
  let boundTy ← mkAppM ``LT.lt #[nx, mkNatLit (2 ^ (n - 1))]
  let some hlt ← tryProveWithOmega? boundTy | return .continue
  let reflTrue ← mkEqRefl (mkConst ``Bool.true)
  let prf := mkAppN (mkConst ``bv_c0_toNat_signExtend_of_eq_ble)
    #[nE, wE, xE, nx, hx, reflTrue, hlt]
  return .visit { expr := nx, proof? := some prf }

/-- Bottom-up recursive post-`simproc` rewriting `(x - y).toNat` (including arbitrary-depth
chained subtractions `((a - b) - c).toNat`) to `nx - ny` whenever `omega` proves `ny ≤ nx`
after recursively simplifying `x.toNat` and `y.toNat`. -/
simproc ↓ c0SubModSimproc (BitVec.toNat (_ - _)) := fun e => do
  if e.hasLooseBVars then return .continue
  unless e.isAppOfArity ``BitVec.toNat 2 do return .continue
  let inner := e.appArg!.consumeMData
  unless inner.isAppOfArity ``HSub.hSub 6 do return .continue
  let args := inner.getAppArgs
  let wE := e.appFn!.appArg!
  let xE := args[4]!
  let yE := args[5]!
  let xToNat := mkApp2 (mkConst ``BitVec.toNat) wE xE
  let yToNat := mkApp2 (mkConst ``BitVec.toNat) wE yE
  let resX ← Simp.simp xToNat
  let resY ← Simp.simp yToNat
  let nx := resX.expr
  let ny := resY.expr
  let condTy ← mkAppM ``LE.le #[ny, nx]
  let some hle ← tryProveWithOmega? condTy | return .continue
  let hx ← resX.getProof
  let hy ← resY.getProof
  let prf := mkAppN (mkConst ``bv_c0_toNat_sub_of_eq) #[wE, xE, yE, nx, ny, hx, hy, hle]
  let rhs ← mkAppM ``HSub.hSub #[nx, ny]
  return .visit { expr := rhs, proof? := some prf }

private meta def evalUintOfNatSimproc (toNatNm tyNm : Name) (w : Nat) (e : Lean.Expr) :
    SimpM Simp.Step := do
  if e.hasLooseBVars then return .continue
  unless e.isAppOfArity toNatNm 1 do return .continue
  let inner := e.appArg!.consumeMData
  let nE? : Option Lean.Expr :=
    if inner.isAppOfArity ``OfNat.ofNat 3 && inner.getAppArgs[0]!.isConstOf tyNm then
      some inner.getAppArgs[1]!
    else if inner.isAppOfArity (tyNm ++ `ofNat) 1 then
      some inner.appArg!
    else
      none
  let some nE := nE? | return .continue
  let some n ← evalNatExpr? nE | return .continue
  if n < 2 ^ w then
    let numE := mkNatLit n
    let prf ← mkEqRefl e
    return .done { expr := numE, proof? := some prf }
  return .continue

private meta def subUintSimproc (toNatNm subEqNm : Name) (e : Lean.Expr) :
    SimpM Simp.Step := do
  if e.hasLooseBVars then return .continue
  unless e.isAppOfArity toNatNm 1 do return .continue
  let inner := e.appArg!.consumeMData
  unless inner.isAppOfArity ``HSub.hSub 6 do return .continue
  let args := inner.getAppArgs
  let xE := args[4]!
  let yE := args[5]!
  let xToNat := mkApp (mkConst toNatNm) xE
  let yToNat := mkApp (mkConst toNatNm) yE
  let resX ← Simp.simp xToNat
  let resY ← Simp.simp yToNat
  let nx := resX.expr
  let ny := resY.expr
  let condTy ← mkAppM ``LE.le #[ny, nx]
  let some hle ← tryProveWithOmega? condTy | return .continue
  let hx ← resX.getProof
  let hy ← resY.getProof
  let prf := mkAppN (mkConst subEqNm) #[xE, yE, nx, ny, hx, hy, hle]
  let rhs ← mkAppM ``HSub.hSub #[nx, ny]
  return .visit { expr := rhs, proof? := some prf }

simproc ↑ c0U8OfNatSimproc (UInt8.toNat _) :=
  evalUintOfNatSimproc ``UInt8.toNat ``UInt8 8

simproc ↑ c0U32OfNatSimproc (UInt32.toNat _) :=
  evalUintOfNatSimproc ``UInt32.toNat ``UInt32 32

simproc ↑ c0U64OfNatSimproc (UInt64.toNat _) :=
  evalUintOfNatSimproc ``UInt64.toNat ``UInt64 64

simproc ↓ c0SubU8Simproc (UInt8.toNat (_ - _)) :=
  subUintSimproc ``UInt8.toNat ``U32Kit.u8_toNat_sub_of_eq

simproc ↓ c0SubU32Simproc (UInt32.toNat (_ - _)) :=
  subUintSimproc ``UInt32.toNat ``U32Kit.u32_toNat_sub_of_eq

simproc ↓ c0SubU64Simproc (UInt64.toNat (_ - _)) :=
  subUintSimproc ``UInt64.toNat ``U32Kit.u64_toNat_sub_of_eq

simproc ↑ c0NatOfNatSimproc (@OfNat.ofNat Nat _ _) := fun e => do
  if e.hasLooseBVars then return .continue
  unless e.isAppOfArity ``OfNat.ofNat 3 do return .continue
  let args := e.getAppArgs
  unless args[0]!.isConstOf ``Nat do return .continue
  let some n ← evalNatExpr? args[1]! | return .continue
  let lit := mkNatLit n
  if lit == e then return .continue
  unless ← isDefEq e lit do return .continue
  let prf ← mkEqRefl e
  return .done { expr := lit, proof? := some prf }

simproc ↑ c0NatModSimproc ((_ : Nat) % _) := fun e => do
  if e.hasLooseBVars then return .continue
  unless e.isAppOfArity ``HMod.hMod 6 do return .continue
  let args := e.getAppArgs
  unless args[0]!.isConstOf ``Nat && args[1]!.isConstOf ``Nat &&
      args[2]!.isConstOf ``Nat do
    return .continue
  let some a ← evalNatExpr? args[4]! | return .continue
  let some b ← evalNatExpr? args[5]! | return .continue
  if b > 0 && a ≤ 2 ^ 128 && b ≤ 2 ^ 128 then
    let lit := mkNatLit (a % b)
    unless ← isDefEq e lit do return .continue
    let prf ← mkEqRefl e
    return .done { expr := lit, proof? := some prf }
  return .continue

/-- Post-`simproc` rewriting `a % b` to `a` whenever `omega` proves `a < b` from local
hypotheses. -/
simproc ↓ c0ModLtSimproc ((_ : Nat) % _) := fun e => do
  if e.hasLooseBVars then return .continue
  unless e.isAppOfArity ``HMod.hMod 6 do return .continue
  let args := e.getAppArgs
  unless args[0]!.isConstOf ``Nat && args[1]!.isConstOf ``Nat && args[2]!.isConstOf ``Nat do
    return .continue
  let aE := args[4]!
  let bE := args[5]!
  let condTy ← mkAppM ``LT.lt #[aE, bE]
  let some hlt ← tryProveWithOmega? condTy | return .continue
  let prf := mkApp3 (mkConst ``Nat.mod_eq_of_lt) aE bE hlt
  return .visit { expr := aE, proof? := some prf }

private meta def collectToNatArgs (e : Lean.Expr) (seen : Std.HashSet Lean.Expr) :
    MetaM (Std.HashSet Lean.Expr) := do
  let ref ← IO.mkRef seen
  e.forEach fun sub => do
    if sub.hasLooseBVars then
      return
    if sub.isAppOfArity ``BitVec.toNat 2 then
      ref.modify (·.insert sub)
  ref.get

private meta def collectBitVecExprs (e : Lean.Expr) (seen : Std.HashSet Lean.Expr) :
    MetaM (Std.HashSet Lean.Expr) := do
  let ref ← IO.mkRef seen
  e.forEach fun sub => do
    if sub.hasLooseBVars then
      return
    try
      let ty ← whnf (← inferType sub)
      if ty.isAppOfArity ``BitVec 1 then
        let fn := sub.getAppFn
        let isArith := fn.isConstOf ``HAdd.hAdd || fn.isConstOf ``HSub.hSub ||
          fn.isConstOf ``HMul.hMul || fn.isConstOf ``HShiftLeft.hShiftLeft ||
          fn.isConstOf ``HShiftRight.hShiftRight || fn.isConstOf ``OfNat.ofNat ||
          fn.isConstOf ``BitVec.ofNat || fn.isConstOf ``BitVec.setWidth ||
          fn.isConstOf ``BitVec.truncate || fn.isConstOf ``BitVec.signExtend ||
          fn.isConstOf ``HAnd.hAnd || fn.isConstOf ``HOr.hOr ||
          fn.isConstOf ``HXor.hXor || fn.isConstOf ``HDiv.hDiv || fn.isConstOf ``HMod.hMod
        if !isArith then
          let wE := ty.appArg!
          ref.modify (·.insert (mkApp2 (mkConst ``BitVec.toNat) wE sub))
    catch _ => pure ()
  ref.get

private meta def collectUIntExprs (e : Lean.Expr) (seen : Std.HashSet (Name × Lean.Expr)) :
    MetaM (Std.HashSet (Name × Lean.Expr)) := do
  let ref ← IO.mkRef seen
  e.forEach fun sub => do
    if sub.hasLooseBVars then
      return
    try
      let ty ← whnf (← inferType sub)
      let some nm := ty.constName? | return
      if nm == ``UInt8 || nm == ``UInt32 || nm == ``UInt64 then
        let fn := sub.getAppFn
        let isArith := fn.isConstOf ``HAdd.hAdd || fn.isConstOf ``HSub.hSub ||
          fn.isConstOf ``HMul.hMul || fn.isConstOf ``HShiftLeft.hShiftLeft ||
          fn.isConstOf ``HShiftRight.hShiftRight || fn.isConstOf ``OfNat.ofNat ||
          fn.isConstOf ``UInt8.ofNat || fn.isConstOf ``UInt32.ofNat ||
          fn.isConstOf ``UInt64.ofNat || fn.isConstOf ``HAnd.hAnd ||
          fn.isConstOf ``HOr.hOr || fn.isConstOf ``HXor.hXor ||
          fn.isConstOf ``HDiv.hDiv || fn.isConstOf ``HMod.hMod
        if !isArith then
          ref.modify (·.insert (nm, sub))
    catch _ => pure ()
  ref.get

private meta partial def collectExprFVarsAux (e : Lean.Expr)
    (acc : Std.HashSet FVarId) : Std.HashSet FVarId :=
  if !e.hasFVar then acc else
  match e with
  | .fvar fid => acc.insert fid
  | .app f a => collectExprFVarsAux a (collectExprFVarsAux f acc)
  | .lam _ t b _ => collectExprFVarsAux b (collectExprFVarsAux t acc)
  | .forallE _ t b _ => collectExprFVarsAux b (collectExprFVarsAux t acc)
  | .letE _ t v b _ =>
      collectExprFVarsAux b (collectExprFVarsAux v (collectExprFVarsAux t acc))
  | .mdata _ b => collectExprFVarsAux b acc
  | .proj _ _ b => collectExprFVarsAux b acc
  | _ => acc

private meta def collectExprFVars (e : Lean.Expr) (acc : Std.HashSet FVarId) :
    Std.HashSet FVarId :=
  collectExprFVarsAux e acc

private meta partial def exprMentionsAnyFVar (e : Lean.Expr)
    (fvars : Std.HashSet FVarId) : Bool :=
  if !e.hasFVar then false else
  match e with
  | .fvar fid => fvars.contains fid
  | .app f a => exprMentionsAnyFVar f fvars || exprMentionsAnyFVar a fvars
  | .lam _ t b _ => exprMentionsAnyFVar t fvars || exprMentionsAnyFVar b fvars
  | .forallE _ t b _ => exprMentionsAnyFVar t fvars || exprMentionsAnyFVar b fvars
  | .letE _ t v b _ =>
      exprMentionsAnyFVar t fvars || exprMentionsAnyFVar v fvars ||
      exprMentionsAnyFVar b fvars
  | .mdata _ b => exprMentionsAnyFVar b fvars
  | .proj _ _ b => exprMentionsAnyFVar b fvars
  | _ => false

private meta def collectRelevantHyps (mvar : MVarId) (seedFVars : Std.HashSet FVarId)
    (extraSeeds : Array FVarId) (useAll : Bool) : MetaM (Array FVarId) :=
  mvar.withContext do
    let heavyFVars ← collectHeavyFVars
    let mut allCand : Array LocalDecl := #[]
    for decl in ← getLCtx do
      if !decl.isImplementationDetail then
        if ← isProp decl.type then
          if !isHeavyContextProp heavyFVars decl.type then
            allCand := allCand.push decl
    if useAll then
      return allCand.map (·.fvarId)
    let mut selected : Std.HashSet FVarId := {}
    let mut relFVars : Std.HashSet FVarId := collectExprFVars (← mvar.getType) seedFVars
    for fid in extraSeeds do
      selected := selected.insert fid
      if let some decl := (← getLCtx).find? fid then
        relFVars := collectExprFVars decl.type relFVars
    -- Connected component over arithmetic/type hypotheses reachable from goal + explicit seeds
    for _ in [:8] do
      let prevCount := selected.size
      for decl in allCand do
        if !selected.contains decl.fvarId then
          if exprMentionsAnyFVar decl.type relFVars then
            selected := selected.insert decl.fvarId
            relFVars := collectExprFVars decl.type relFVars
      if selected.size == prevCount then break
    let mut out : Array FVarId := #[]
    for decl in allCand do
      if selected.contains decl.fvarId then
        out := out.push decl.fvarId
    return out

/-- Types of the visible local hypotheses that are (reducibly) strict `<` facts: the only ones
an injected `t < 2 ^ w` bound can coincide with. `injectBoundsFor` compares each bound only
against these, and only up to reducible defeq, instead of running a default-transparency
`isDefEq` against every hypothesis (which unfolds `BitVec.sub`/`Nat.mod` and dominated
`c0_bv_omega` time). A missed match merely re-asserts a true `x.toNat < 2 ^ w` fact. -/
private meta def collectLtCandidates : MetaM (Array Lean.Expr) := do
  let mut out : Array Lean.Expr := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``GT.gt 4 ||
          (← whnfR ty).isAppOfArity ``LT.lt 4 then
        out := out.push d.type
  return out

private meta def injectBoundsFor (mvar : MVarId) (hypFVars : Array FVarId)
    (includeUInt : Bool) : MetaM MVarId :=
  mvar.withContext do
    let tgt ← mvar.getType
    let mut toNatTerms : Std.HashSet Lean.Expr := {}
    toNatTerms ← collectToNatArgs tgt toNatTerms
    toNatTerms ← collectBitVecExprs tgt toNatTerms
    let mut uItems : Std.HashSet (Name × Lean.Expr) := {}
    if includeUInt then
      uItems ← collectUIntExprs tgt uItems
    let hypSet : Std.HashSet FVarId := hypFVars.foldl (·.insert ·) {}
    let goalFVars := collectExprFVars tgt {}
    for fid in hypFVars do
      if let some decl ← fid.findDecl? then
        toNatTerms ← collectToNatArgs decl.type toNatTerms
        toNatTerms ← collectBitVecExprs decl.type toNatTerms
        if includeUInt then
          uItems ← collectUIntExprs decl.type uItems
    for decl in ← getLCtx do
      if !decl.isImplementationDetail then
        if hypSet.contains decl.fvarId || goalFVars.contains decl.fvarId then
          let ty ← whnf decl.type
          if ty.isAppOfArity ``BitVec 1 && !decl.toExpr.hasLooseBVars then
            toNatTerms := toNatTerms.insert (mkApp2 (mkConst ``BitVec.toNat) ty.appArg! decl.toExpr)
          else if includeUInt then
            if let some nm := ty.constName? then
              if (nm == ``UInt8 || nm == ``UInt32 || nm == ``UInt64) &&
                  !decl.toExpr.hasLooseBVars then
                uItems := uItems.insert (nm, decl.toExpr)
    let mut cur := mvar
    let mut idx : Nat := 0
    let mut ltCands ← collectLtCandidates
    for term in toNatTerms do
      if term.isAppOfArity ``BitVec.toNat 2 then
        let wE := term.appFn!.appArg!
        let xE := term.appArg!
        let boundTy ← mkAppM ``LT.lt #[term, ← mkAppM ``HPow.hPow #[mkNatLit 2, wE]]
        let already ← cur.withContext do
          ltCands.anyM fun ty => withoutModifyingState (withReducible (isDefEq ty boundTy))
        if !already then
          let prf := mkApp2 (mkConst ``BitVec.isLt) wE xE
          cur ← cur.assert (Lean.Name.mkSimple s!"_bv_lt_{idx}") boundTy prf
          let (_, cur') ← cur.intro1P
          cur := cur'
          ltCands := ltCands.push boundTy
          idx := idx + 1
    if includeUInt then
      for (tyNm, xE) in uItems do
        let (toNatNm, ltThmNm, w) :=
          if tyNm == ``UInt8 then (``UInt8.toNat, ``U32Kit.u8_toNat_lt, 8)
          else if tyNm == ``UInt32 then (``UInt32.toNat, ``U32Kit.u32_toNat_lt, 32)
          else (``UInt64.toNat, ``U32Kit.u64_toNat_lt, 64)
        let term := mkApp (mkConst toNatNm) xE
        let boundTy ← mkAppM ``LT.lt #[term, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit w]]
        let already ← cur.withContext do
          ltCands.anyM fun ty => withoutModifyingState (withReducible (isDefEq ty boundTy))
        if !already then
          let prf := mkApp (mkConst ltThmNm) xE
          cur ← cur.assert (Lean.Name.mkSimple s!"_u_lt_{idx}") boundTy prf
          let (_, cur') ← cur.intro1P
          cur := cur'
          ltCands := ltCands.push boundTy
          idx := idx + 1
    return cur

/-- Simplify with `@[bv_c0]` at target and all non-dependent hypotheses. -/
elab "c0_bv_simp" : tactic => do
  evalTactic (← `(tactic| try simp only [bv_c0] at *))

private meta def addLocalNumEqs (thms : SimpTheorems) : MetaM SimpTheorems := do
  let heavyFVars ← collectHeavyFVars
  let mut res := thms
  for decl in ← getLCtx do
    if !decl.isImplementationDetail then
      if let some (_, lhs, rhs) := decl.type.eq? then
        if (← Meta.getNatValue? rhs).isSome && !lhs.hasLooseBVars then
          if !isHeavyContextProp heavyFVars decl.type then
            res ← res.add (.fvar decl.fvarId) #[] decl.toExpr
  return res

/-- The local-context-independent simp sets of `c0_bv*_omega`: the `@[bv_c0]` theorems plus
the fixed comparison / `UInt*` rules (with and without `BitVec.toNat_sub`), and the simprocs
(with the subtraction simprocs registered as pre- or post-procedures). Built once per
`runBvOmegaPasses` call instead of once per simp pass. -/
private meta structure BvOmegaSets where
  thmsNoSub : SimpTheorems
  thmsSub : SimpTheorems
  procsPre : Simp.Simprocs
  procsPost : Simp.Simprocs

private meta def mkBvOmegaThms (includeUInt : Bool) : MetaM SimpTheorems := do
  let mut thms ← match (← getSimpExtension? `bv_c0) with
    | some ext => ext.getTheorems
    | none => pure {}
  for c in [``bv_c0_eq_iff, ``bv_c0_ne_iff, ``bv_c0_lt_iff, ``bv_c0_le_iff,
      ``bv_c0_ult_iff_toNat, ``bv_c0_ule_iff_toNat, ``bv_c0_toNat_truncate,
      ``bv_c0_toNat_xor_one_64, ``bv_c0_toNat_xor_one_32, ``bv_c0_toNat_xor_one_8,
      ``Bool.not_eq_true, ``Bool.decide_eq_true, ``Bool.decide_eq_false,
      ``Nat.mul_one, ``Nat.one_mul, ``Nat.add_zero, ``Nat.zero_add, ``Nat.mod_mod] do
    thms ← thms.addConst c
  if includeUInt then
    for c in [
        ``U32Kit.u8_eq_iff, ``U32Kit.u32_eq_iff, ``U32Kit.u64_eq_iff,
        ``U32Kit.u8_ne_iff, ``U32Kit.u32_ne_iff, ``U32Kit.u64_ne_iff,
        ``UInt8.le_iff_toNat_le, ``UInt32.le_iff_toNat_le, ``UInt64.le_iff_toNat_le,
        ``UInt8.lt_iff_toNat_lt, ``UInt32.lt_iff_toNat_lt, ``UInt64.lt_iff_toNat_lt,
        ``U32Kit.u8_ofNat_toNat, ``U32Kit.u32_ofNat_toNat, ``U32Kit.u64_ofNat_toNat,
        ``U32Kit.u8_ofNat_lit_toNat, ``U32Kit.u32_ofNat_lit_toNat,
        ``U32Kit.u64_ofNat_lit_toNat,
        ``U32Kit.u32_toNat_toBitVec, ``U32Kit.u32_ofNat_toBitVec,
        ``UInt8.toNat_zero, ``UInt32.toNat_zero, ``UInt64.toNat_zero,
        ``UInt8.toNat_add, ``UInt32.toNat_add, ``UInt64.toNat_add,
        ``UInt8.toNat_mul, ``UInt32.toNat_mul, ``UInt64.toNat_mul,
        ``UInt8.toNat_div, ``UInt32.toNat_div, ``UInt64.toNat_div,
        ``UInt8.toNat_mod, ``UInt32.toNat_mod, ``UInt64.toNat_mod,
        ``UInt8.toNat_shiftLeft, ``UInt32.toNat_shiftLeft, ``UInt64.toNat_shiftLeft,
        ``UInt8.toNat_shiftRight, ``UInt32.toNat_shiftRight, ``UInt64.toNat_shiftRight,
        ``UInt8.toNat_toUInt32, ``UInt8.toNat_toUInt64,
        ``UInt32.toNat_toUInt64, ``UInt64.toNat_toUInt32,
        ``Nat.shiftLeft_eq, ``Nat.shiftRight_eq_div_pow] do
      thms ← thms.addConst c
  return thms

private meta def mkBvOmegaSimprocs (includeSubMod includeUInt : Bool) :
    MetaM Simp.Simprocs := do
  let mut simprocs : Simp.Simprocs := {}
  if let some bvSimpExt ← Simp.getSimprocExtension? `bv_c0 then
    simprocs ← bvSimpExt.getSimprocs
  simprocs ← simprocs.add ``bv_c0_setWidth_toNat false
  simprocs ← simprocs.add ``bv_c0_truncate_toNat false
  simprocs ← simprocs.add ``bv_c0_signExtend_toNat false
  simprocs ← simprocs.add ``bv_c0_ofNat_toNat false
  simprocs ← simprocs.add ``c0NatOfNatSimproc false
  simprocs ← simprocs.add ``c0NatOfNatSimproc true
  simprocs ← simprocs.add ``c0NatModSimproc false
  simprocs ← simprocs.add ``c0NatModSimproc true
  simprocs ← simprocs.add ``c0PowSimproc false
  simprocs ← simprocs.add ``c0SignExtendSimproc true
  simprocs ← simprocs.add ``c0SubModSimproc includeSubMod
  if includeUInt then
    for post in [false, true] do
      simprocs ← simprocs.add ``c0PowSimproc post
      simprocs ← simprocs.add ``c0U8OfNatSimproc post
      simprocs ← simprocs.add ``c0U32OfNatSimproc post
      simprocs ← simprocs.add ``c0U64OfNatSimproc post
    simprocs ← simprocs.add ``c0SubU8Simproc includeSubMod
    simprocs ← simprocs.add ``c0SubU32Simproc includeSubMod
    simprocs ← simprocs.add ``c0SubU64Simproc includeSubMod
  simprocs ← simprocs.add ``c0ModLtSimproc true
  return simprocs

private meta def mkBvOmegaSets (includeUInt : Bool) : MetaM BvOmegaSets := do
  let thmsSub ← mkBvOmegaThms includeUInt
  return {
    thmsNoSub := thmsSub.eraseCore (.decl ``BitVec.toNat_sub)
    thmsSub
    procsPre := ← mkBvOmegaSimprocs false includeUInt
    procsPost := ← mkBvOmegaSimprocs true includeUInt }

private meta def runBvOmegaSimpPass (sets : BvOmegaSets) (includeSub includeSubMod : Bool)
    (hypFVars : Array FVarId) : TacticM (Array FVarId) := do
  if (← getGoals).isEmpty then return hypFVars
  let (g, tail) := match ← getGoals with
    | g :: gs => (g, gs)
    | [] => unreachable!
  let resGoal? ← g.withContext do
    let thms ← addLocalNumEqs (if includeSub then sets.thmsSub else sets.thmsNoSub)
    let simprocs := if includeSubMod then sets.procsPost else sets.procsPre
    let ctx ← Simp.mkContext
      (config := { failIfUnchanged := false, maxSteps := 100000 })
      (simpTheorems := #[thms])
    let liveHyps ← hypFVars.filterM fun fid => return (← fid.findDecl?).isSome
    let (res?, _) ← simpGoal g ctx #[simprocs] (simplifyTarget := true)
      (fvarIdsToSimp := liveHyps)
    return res?
  match resGoal? with
  | none => setGoals tail; return #[]
  | some (fvs', g') => setGoals (g' :: tail); return fvs'

/-- Run `closer` on the main goal, keeping its effect only when it closes every goal. -/
private meta def tryCloseAll (closer : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  try
    closer
    if (← getGoals).isEmpty then return true
    s.restore
    return false
  catch _ =>
    s.restore
    return false

private meta def runBvOmegaPasses (includeUInt : Bool) (hypFVars : Array FVarId) :
    TacticM Unit := do
  if (← getGoals).isEmpty then return
  let (g, tail) := match ← getGoals with | g :: gs => (g, gs) | [] => unreachable!
  let g ← injectBoundsFor g hypFVars includeUInt
  setGoals (g :: tail)
  let sets ← g.withContext (mkBvOmegaSets includeUInt)
  let mut hyps ← runBvOmegaSimpPass sets false false hypFVars
  if (← getGoals).isEmpty then return
  -- Cheap early exit: most goals are linear after one normalization pass.
  if ← tryCloseAll (evalTactic (← `(tactic| first | rfl | assumption | omega))) then return
  hyps ← runBvOmegaSimpPass sets false false hyps
  if (← getGoals).isEmpty then return
  hyps ← runBvOmegaSimpPass sets false true hyps
  if (← getGoals).isEmpty then return
  hyps ← runBvOmegaSimpPass sets false true hyps
  if (← getGoals).isEmpty then return
  if ← tryCloseAll (evalTactic (← `(tactic| first | rfl | assumption | omega | bv_omega))) then
    return
  let _ ← runBvOmegaSimpPass sets true true hyps
  if (← getGoals).isEmpty then return
  evalTactic (← `(tactic| try (first | rfl | assumption | omega | bv_omega)))

private meta def assertExplicitHyps (mvar : MVarId) (hyps : Array (TSyntax `term)) :
    TacticM (MVarId × Array FVarId × Std.HashSet FVarId) := do
  let mut cur := mvar
  let mut explicitFVars : Array FVarId := #[]
  let mut seedFVars : Std.HashSet FVarId := {}
  let mut idx : Nat := 0
  for stx in hyps do
    let e ← cur.withContext do Term.elabTerm stx none
    if e.isFVar then
      explicitFVars := explicitFVars.push e.fvarId!
    else
      let ty ← cur.withContext do instantiateMVars (← inferType e)
      seedFVars := collectExprFVars ty seedFVars
      cur ← cur.assert (Lean.Name.mkSimple s!"_bv_arg_{idx}") ty e
      let (fid, cur') ← cur.intro1P
      cur := cur'
      explicitFVars := explicitFVars.push fid
      idx := idx + 1
  return (cur, explicitFVars, seedFVars)

private meta def runBvOmegaCore (includeUInt useAllFlag : Bool)
    (explicitHyps : Option (Array (TSyntax `term))) : TacticM Unit := do
  evalTactic (← `(tactic| try (first | rfl | assumption)))
  if (← getGoals).isEmpty then return
  let (g, tail) := match ← getGoals with | g :: gs => (g, gs) | [] => unreachable!
  match explicitHyps with
  | some hs =>
      let (g', extraFVars, seedFVars) ← assertExplicitHyps g hs
      setGoals (g' :: tail)
      let hypFVars ← collectRelevantHyps g' seedFVars extraFVars false
      runBvOmegaPasses includeUInt hypFVars
      if !(← getGoals).isEmpty then
        evalTactic (← `(tactic| first | rfl | assumption | omega | bv_omega))
  | none =>
      let saved ← saveState
      let goalHyps ← collectRelevantHyps g {} #[] useAllFlag
      runBvOmegaPasses includeUInt goalHyps
      if (← getGoals).isEmpty then return
      if !useAllFlag then
        let allHyps ← g.withContext do collectRelevantHyps g {} #[] true
        if allHyps.size > goalHyps.size then
          saved.restore
          runBvOmegaPasses includeUInt allHyps
          if (← getGoals).isEmpty then return
      evalTactic (← `(tactic| first | rfl | assumption | omega | bv_omega))

/-- Normalize `BitVec` comparisons, `setWidth`, `truncate`, nonneg `signExtend`, shifts
`<<<`/`>>>`, `OfNat`/`BitVec.ofNat`, `&&& 1`, and chained/modular subtractions (`(a - b) - c`),
assert goal-relevant `BitVec.isLt` bounds, and close via `omega`. Supports `c0_bv_omega`,
`c0_bv_omega [h1, ...]`, and `c0_bv_omega [*]`. -/
syntax "c0_bv_omega" : tactic
syntax "c0_bv_omega" " [" "*" "]" : tactic
syntax "c0_bv_omega" " [" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| c0_bv_omega) => runBvOmegaCore false false none
  | `(tactic| c0_bv_omega [*]) => runBvOmegaCore false true none
  | `(tactic| c0_bv_omega [ $hs,* ]) => runBvOmegaCore false false (some hs.getElems)

/-- 32-bit/UInt arithmetic variant of `c0_bv_omega`, handling `BitVec 32` (`setWidth 64` /
`truncate 32` roundtrips, shifts, masked bounds) as well as `UInt8` / `UInt32` / `UInt64`
arithmetic and casts (`std3` axioms only). -/
syntax "c0_bv32_omega" : tactic
syntax "c0_bv32_omega" " [" "*" "]" : tactic
syntax "c0_bv32_omega" " [" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| c0_bv32_omega) => runBvOmegaCore true false none
  | `(tactic| c0_bv32_omega [*]) => runBvOmegaCore true true none
  | `(tactic| c0_bv32_omega [ $hs,* ]) => runBvOmegaCore true false (some hs.getElems)

/-! ### `clearexcept` -/

private meta partial def computeDependencyClosure (lctx : LocalContext)
    (seedFVars : Std.HashSet FVarId) : Std.HashSet FVarId := Id.run do
  let mut closure := seedFVars
  let mut stack : Array FVarId := seedFVars.toArray
  while !stack.isEmpty do
    let some fid := stack.back? | break
    stack := stack.pop
    if let some decl := lctx.find? fid then
      let fvarsInType := collectExprFVars decl.type {}
      for f in fvarsInType do
        if !closure.contains f then
          closure := closure.insert f
          stack := stack.push f
      if decl.isLet then
        let fvarsInVal := collectExprFVars decl.value {}
        for f in fvarsInVal do
          if !closure.contains f then
            closure := closure.insert f
            stack := stack.push f
  return closure

private meta def runClearExceptCore (explicitHyps : Option (Array (TSyntax `term))) :
    TacticM Unit := do
  if (← getGoals).isEmpty then return
  let (g, tail) := match ← getGoals with | g :: gs => (g, gs) | [] => unreachable!
  let gPruned ← g.withContext do
    let mut cur := g
    let mut keep : Std.HashSet FVarId := {}
    let mut idx : Nat := 0
    match explicitHyps with
    | some hs =>
        for stx in hs do
          let (e, isFVar) ← cur.withContext do
            let t ← Term.elabTerm stx none
            Term.synthesizeSyntheticMVarsNoPostponing
            let t ← instantiateMVars t
            pure (t.consumeMData, t.consumeMData.isFVar)
          if isFVar then
            keep := keep.insert e.fvarId!
          else
            let ty ← cur.withContext do instantiateMVars (← inferType e)
            cur ← cur.assert (Lean.Name.mkSimple s!"_clear_keep_{idx}") ty e
            let (fid, cur') ← cur.intro1P
            cur := cur'
            keep := keep.insert fid
            idx := idx + 1
    | none =>
        let relevant ← collectRelevantHyps g {} #[] false
        for fid in relevant do
          keep := keep.insert fid
    cur.withContext do
      let tgt ← instantiateMVars (← cur.getType)
      let initialSeeds := collectExprFVars tgt keep
      let closure := computeDependencyClosure (← getLCtx) initialSeeds
      let mut toClear : Array FVarId := #[]
      for decl in ← getLCtx do
        if !decl.isImplementationDetail && !closure.contains decl.fvarId then
          if (← isProp decl.type) || decl.isLet then
            toClear := toClear.push decl.fvarId
      cur.tryClearMany toClear
  setGoals (gPruned :: tail)

/-- Prune distracting `Prop` hypotheses and unreferenced `let` declarations from the local context,
preserving only specified hypotheses (or goal-relevant hypotheses in auto-filter mode) along with
the transitive dependency closure of the goal target and kept terms.

Supports:
- `clearexcept [t1, t2, ...]`: explicit keep-list of local hypothesis identifiers (`h1`) and
  compound proof terms (`h.1`, `foo x`), asserting compound terms before clearing.
- `clearexcept`: automatic filter preserving hypotheses connected to the goal target. -/
syntax "clearexcept" : tactic
syntax "clearexcept" " [" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| clearexcept) => runClearExceptCore none
  | `(tactic| clearexcept [ $hs,* ]) => runClearExceptCore (some hs.getElems)

/-! ### `state_frame` and `state_frame!` -/

private meta partial def unfoldOnceForFrame? (ty : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let fn := ty.getAppFn
  let some nm := fn.constName? | return none
  if nm == ``wp || nm == ``PrefixAgrees || nm == ``SliceAgrees ||
      nm == ``OutsideSliceAgrees || nm == ``And || nm == ``Eq || nm == ``Exists ||
      nm == ``LE.le || nm == ``LT.lt then
    return none
  let some (.defnInfo _) := (← getEnv).find? nm | return none
  let some unfolded ← unfoldDefinition? ty | return none
  let uFn := unfolded.getAppFn
  let some uNm := uFn.constName? | return none
  let env ← getEnv
  if uNm == ``And || isStructure env uNm || uNm == ``AgreesExcept ||
      uNm == ``PreservesCoreSlice || uNm == ``Eq then
    return some unfolded
  return none

private meta partial def collectPropProj (e ty : Lean.Expr) (depth : Nat)
    (acc : Array (Lean.Expr × Lean.Expr)) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let acc0 := acc.push (e, ty)
  if depth == 0 then return acc0
  if ty.isAppOfArity ``And 2 then
    let a := ty.appFn!.appArg!
    let b := ty.appArg!
    let acc1 ← collectPropProj (mkApp3 (.const ``And.left []) a b e) a (depth - 1) acc0
    collectPropProj (mkApp3 (.const ``And.right []) a b e) b (depth - 1) acc1
  else
    let env ← getEnv
    let some structNm := ty.getAppFn.constName? | return acc0
    if isStructure env structNm then
      let mut out := acc0
      for fieldNm in getStructureFields env structNm do
        try
          let pe ← mkProjection e fieldNm
          let pty ← inferType pe
          if ← isProp pty then
            out ← collectPropProj pe pty (depth - 1) out
        catch _ => pure ()
      return out
    else if let some unfolded ← unfoldOnceForFrame? ty then
      collectPropProj e unfolded (depth - 1) acc0
    else
      return acc0

private meta def buildPropProjCache : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let mut acc : Array (Lean.Expr × Lean.Expr) := #[]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail then
      if ← isProp decl.type then
        acc ← collectPropProj decl.toExpr decl.type 4 acc
  return acc

private meta def tryCloseWithCache (cache : Array (Lean.Expr × Lean.Expr)) (mvar : MVarId) :
    MetaM Bool :=
  mvar.withContext do
    let target ← instantiateMVars (← mvar.getType)
    for (pExpr, pTy) in cache do
      if ← withoutModifyingState (isDefEq pTy target) then
        if ← isDefEq pTy target then
          mvar.assign pExpr
          return true
      if target.eq?.isSome then
        if let some (_, pLhs, pRhs) := pTy.eq? then
          let symmTy ← mkEq pRhs pLhs
          if ← withoutModifyingState (isDefEq symmTy target) then
            if ← isDefEq symmTy target then
              mvar.assign (← mkEqSymm pExpr)
              return true
    return false

private meta def tryCloseFrameLeaf (cache : Array (Lean.Expr × Lean.Expr)) (aggressive : Bool)
    (mvar : MVarId) : TacticM Bool := do
  let saved ← saveState
  setGoals [mvar]
  try
    try
      evalTactic (← `(tactic| rfl))
      if (← getGoals).isEmpty then return true
    catch _ => pure ()
    try
      evalTactic (← `(tactic| trivial))
      if (← getGoals).isEmpty then return true
    catch _ => pure ()
    for g in (← getGoals) do
      if !(← tryCloseWithCache cache g) then
        pure ()
    let rem ← (← getGoals).filterM fun g => return !(← g.isAssigned)
    setGoals rem
    if (← getGoals).isEmpty then return true
    try
      evalTactic (← `(tactic|
        simp (config := { zeta := true, zetaDelta := true }) only
          [List.length_set, List.length_append, List.length_cons, List.length_nil,
           List.length_map, List.length_take, List.length_drop, List.length_replicate,
           LeanQbe.T.AgreesExcept, LeanQbe.T.PreservesCoreSlice]))
    catch _ => pure ()
    try
      evalTactic (← `(tactic|
        first
        | rfl
        | trivial
        | apply LeanQbe.T.AgreesExcept.refl
        | apply LeanQbe.T.PreservesCoreSlice.refl
        | apply LeanQbe.T.PrefixAgrees.refl
        | apply LeanQbe.T.SliceAgrees.refl
        | apply LeanQbe.T.OutsideSliceAgrees.refl))
      if (← getGoals).isEmpty then return true
    catch _ => pure ()
    let mut stillOpen : List MVarId := []
    for g in (← getGoals) do
      if !(← g.isAssigned) then
        if !(← tryCloseWithCache cache g) then
          stillOpen := stillOpen ++ [g]
    setGoals stillOpen
    if stillOpen.isEmpty then return true
    if aggressive then
      try
        evalTactic (← `(tactic| omega))
        if (← getGoals).isEmpty then return true
      catch _ => pure ()
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

private meta partial def splitFrameGoal (cache : Array (Lean.Expr × Lean.Expr)) (depth : Nat)
    (aggressive : Bool) (mvar : MVarId) : TacticM (List MVarId) := do
  if ← tryCloseFrameLeaf cache aggressive mvar then
    return []
  if depth == 0 then
    return [mvar]
  let target ← mvar.withContext do instantiateMVars (← mvar.getType)
  if target.isAppOfArity ``And 2 then
    setGoals [mvar]
    evalTactic (← `(tactic| apply And.intro))
    let sub ← getGoals
    let mut rem : List MVarId := []
    for g in sub do
      rem := rem ++ (← splitFrameGoal cache (depth - 1) aggressive g)
    return rem
  let env ← getEnv
  if let some structNm := target.getAppFn.constName? then
    if isStructure env structNm && (← mvar.withContext (isProp target)) then
      setGoals [mvar]
      evalTactic (← `(tactic| constructor))
      let sub ← getGoals
      let mut rem : List MVarId := []
      for g in sub do
        rem := rem ++ (← splitFrameGoal cache (depth - 1) aggressive g)
      return rem
  if let some unfolded ← mvar.withContext (unfoldOnceForFrame? target) then
    let mvar' ← mvar.change unfolded
    return ← splitFrameGoal cache (depth - 1) aggressive mvar'
  return [mvar]

private meta def runStateFrame (aggressive : Bool) : TacticM Unit := do
  let (g, tail) := match ← getGoals with
    | g :: gs => (g, gs)
    | [] => unreachable!
  let cache ← g.withContext buildPropProjCache
  let rem ← splitFrameGoal cache 8 aggressive g
  setGoals (rem ++ tail)

/-- Recursively splits `∧` and `Prop`-valued `structure`s (such as `LengthsOk` and
`Preserves*`) and closes preserved field obligations (`{ s with f := v }.g = s.g`,
`List.length_set`, `AgreesExcept`, and projected hypotheses from the local context),
leaving any non-trivial obligations as focused subgoals. -/
elab "state_frame" : tactic => runStateFrame false

/-- Variant of `state_frame` that also invokes `omega` on any remaining numeric leaf
obligations (e.g. index upper bounds). -/
elab "state_frame!" : tactic => runStateFrame true


section AxiomAudit
open Lean Elab Command

/-- Compile-time check that every listed declaration uses only
`[propext, Classical.choice, Quot.sound]`. -/
syntax "check_std_axioms! " ident+ : command

elab_rules : command
  | `(check_std_axioms! $ids:ident*) => do
    let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
    for id in ids do
      let nm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      let axs ← liftCoreM <| Lean.collectAxioms nm
      let bad := axs.filter (!allowed.contains ·)
      if !bad.isEmpty then
        throwError "check_std_axioms!: `{nm}` depends on disallowed axioms: {bad.toList}"

end AxiomAudit

end

end LeanQbe.T.ProofKit
