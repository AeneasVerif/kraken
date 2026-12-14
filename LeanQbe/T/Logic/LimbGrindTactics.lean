/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.LimbGrind
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.Grind
public meta import Lean.Elab.Tactic.Omega
public meta import Lean.Meta.Tactic.Simp
public meta import Lean.Meta.Tactic.Generalize
public meta import Lean.Meta.Tactic.Refl
public meta import Lean.Meta.Tactic.Assumption

/-!
# `LimbGrind V2` Auto-Wired Multi-Radix & Symbolic-Carry Tactic Engine (`Logic.LimbGrindTactics`)

Internal `meta` implementation of:
1. `@[fc_limb]` (`SimpleScopedEnvExtension` `fcLimbExt`): lets downstream suites (`FiatCrypto`,
   `BigNum`, `Flint`) register custom evaluators (`evalSat`, `eval56`, `natBitLen`, `limbLenNat`),
   unfold definitions, opaque radix/modulus bases, and `grind` rules with zero dependency inversion.
2. `c0_limb` tactic:
   - Fast structural `RadixBound` / `Limbs64` / `LimbsBound` list-bound closer (with product-bound
     projection for schoolbook/Solinas column bounds).
   - Spatial/AST context pruning (`Mem`, `⋆`, `SepTree`, `SlabChain`, `wp`, `Env`, `Expr`, C0 AST).
   - Targeted multi-radix normalization (`2^(w*(a+b)) → 2^(w*a)*2^(w*b)`, concrete radix-power
     splitting `2^(w*k) → radixPow (2^w) k` without kernel bignum reduction, `limbsVal`/`evalRadix`
     `take`/`drop`/`set` windows, and registered `@[fc_limb]` bridges).
   - Automatic generalization of large powers/moduli/opaque evaluators + irrelevant-hyp filtering,
     closing symbolic carry/borrow/MAC/Montgomery identities via bounded `grind (hom := true)`
     with `Nat`-subtraction / `Int` ring-lift fallback.
-/

set_option autoImplicit false

namespace LeanQbe.T.LimbGrind

public meta section

open Lean Meta Elab Tactic

/-! ## 1. `@[fc_limb]` `SimpleScopedEnvExtension` -/

inductive FcLimbKind where
  | rw
  | unfold
  | base
  | grind
  deriving Inhabited, BEq, Hashable, Repr

structure FcLimbEntry where
  declName : Name
  kind     : FcLimbKind
  deriving Inhabited, BEq, Hashable, Repr

structure FcLimbState where
  rwThms     : Array Name := #[]
  unfoldDefs : Array Name := #[]
  baseConsts : NameSet    := {}
  grindThms  : Array Name := #[]
  count      : Nat        := 0
  deriving Inhabited

def FcLimbState.add (s : FcLimbState) (e : FcLimbEntry) : FcLimbState :=
  let s' := { s with count := s.count + 1 }
  match e.kind with
  | .rw =>
    if s'.rwThms.contains e.declName then s'
    else { s' with rwThms := s'.rwThms.push e.declName }
  | .unfold =>
    if s'.unfoldDefs.contains e.declName then s'
    else { s' with unfoldDefs := s'.unfoldDefs.push e.declName }
  | .base => { s' with baseConsts := s'.baseConsts.insert e.declName }
  | .grind =>
    if s'.grindThms.contains e.declName then s'
    else { s' with grindThms := s'.grindThms.push e.declName }

initialize fcLimbExt : SimpleScopedEnvExtension FcLimbEntry FcLimbState ←
  registerSimpleScopedEnvExtension {
    initial  := {}
    addEntry := FcLimbState.add
  }

private def classifyAutoKind (declName : Name) : MetaM (Array FcLimbKind) := do
  let env ← getEnv
  let some info := env.find? declName
    | throwError "@[fc_limb]: unknown declaration `{declName}`"
  match info with
  | .thmInfo _ =>
    let isEq ← forallTelescopeReducing info.type fun _ body =>
      return body.consumeMData.isEq
    if isEq then return #[.rw, .grind] else return #[.grind]
  | .defnInfo _ | .opaqueInfo _ =>
    let ty := info.type.consumeMData
    if ty.isConstOf ``Nat || ty.isConstOf ``Int then
      return #[.base]
    else
      return #[.unfold]
  | _ => return #[.grind]

private partial def firstAtom? (s : Syntax) : Option String :=
  match s with
  | .atom _ val => some val
  | .ident _ _ val _ => some val.toString
  | .node _ _ args => args.findSome? firstAtom?
  | .missing => none

/-- Attribute handler for `@[fc_limb]`, `@[fc_limb rw]`, `@[fc_limb unfold]`, `@[fc_limb base]`,
and `@[fc_limb grind]` (supporting `local` and `scoped` modifiers). -/
def addFcLimbAttrImpl (declName : Name) (stx : Syntax) (attrKind : AttributeKind) :
    AttrM Unit := do
  let kinds : Array FcLimbKind ←
    if stx.getNumArgs ≥ 2 && !stx[1].isNone then
      let tag := (firstAtom? stx[1]).getD ""
      if tag == "rw" then pure #[.rw]
      else if tag == "unfold" then pure #[.unfold]
      else if tag == "base" then pure #[.base]
      else if tag == "grind" then pure #[.grind]
      else throwError "@[fc_limb]: expected `rw`, `unfold`, `base`, or `grind`, got `{tag}`"
    else
      MetaM.run' (classifyAutoKind declName)
  for k in kinds do
    fcLimbExt.add { declName, kind := k } attrKind

/-! ## 2. Spatial & AST Context Pruning -/

private def isSpatialOrAstConst (nm : Name) : Bool :=
  match nm with
  | `Mem | `Std.ExtHashMap | `Std.ExtHashMap.sep | `Std.ExtHashMap.emp
  | `Std.ExtHashMap.union | `Std.ExtHashMap.inter | `List.At
  | `LeanQbe.T.cell | `LeanQbe.T.cell64 | `LeanQbe.T.array | `LeanQbe.T.array64
  | `LeanQbe.T.bytes | `LeanQbe.T.region
  | `LeanQbe.T.loadVal | `LeanQbe.T.storeMem | `LeanQbe.T.storeOk
  | `LeanQbe.T.wp | `LeanQbe.T.Func.wp | `LeanQbe.T.Func.spec | `LeanQbe.T.Closed
  | `LeanQbe.T.Op.wp | `LeanQbe.T.Op | `LeanQbe.T.Expr | `LeanQbe.T.Blocks
  | `LeanQbe.T.Func | `LeanQbe.T.Fn | `LeanQbe.T.Module | `LeanQbe.T.Env
  | `LeanQbe.T.Env.ofTable | `LeanQbe.T.Env.Has | `LeanQbe.T.Env.Sat
  | `LeanQbe.T.SegCert | `LeanQbe.T.Spec | `LeanQbe.T.Post | `LeanQbe.T.XPost
  | `LeanQbe.T.Cont | `LeanQbe.T.TableImpl | `LeanQbe.T.SpecEntry
  | `LeanQbe.T.SpecEntry.Impl => true
  | _ =>
    (`LeanQbe.T.SepTree).isPrefixOf nm || (`LeanQbe.T.SlabChain).isPrefixOf nm ||
    (`LeanQbe.T.SlabSeg).isPrefixOf nm || (`LeanQbe.T.Frontend.C0).isPrefixOf nm

private def exprHasHeavy (heavy : FVarIdSet) (e : Lean.Expr) : Bool :=
  (e.find? fun
    | .const nm _ => isSpatialOrAstConst nm
    | .fvar fid => heavy.contains fid
    | _ => false).isSome

private def isPrimitiveHead (e : Lean.Expr) : Bool :=
  match e.consumeMData.getAppFn with
  | .const nm _ =>
    nm == ``Nat || nm == ``Int || nm == ``Bool || nm == ``BitVec ||
    nm == ``Eq || nm == ``LE.le || nm == ``LT.lt || nm == ``Ne ||
    nm == ``And || nm == ``Or || nm == ``Not || nm == ``Iff
  | _ => false

private def isHeavyDecl (heavy : FVarIdSet) (decl : LocalDecl) : MetaM Bool := do
  let ty ← instantiateMVars decl.type
  if exprHasHeavy heavy ty then return true
  if !isPrimitiveHead ty then
    if exprHasHeavy heavy (← whnfR ty) then return true
  if decl.isLet then
    return exprHasHeavy heavy (← instantiateMVars decl.value)
  return false

private partial def collectFVars (e : Lean.Expr) (acc : FVarIdSet) : FVarIdSet :=
  if !e.hasFVar then acc else
  match e with
  | .fvar fid => acc.insert fid
  | .app f a => collectFVars a (collectFVars f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectFVars b (collectFVars t acc)
  | .letE _ t v b _ => collectFVars b (collectFVars v (collectFVars t acc))
  | .mdata _ b | .proj _ _ b => collectFVars b acc
  | _ => acc

private partial def collectSyntaxIdents (stx : Syntax) (acc : NameSet) : NameSet :=
  match stx with
  | .ident _ _ val _ => acc.insert val
  | .node _ _ args => args.foldl (fun s a => collectSyntaxIdents a s) acc
  | _ => acc

private def depClosure (lctx : LocalContext) (seeds : FVarIdSet) : FVarIdSet := Id.run do
  let mut closed := seeds
  let mut stack := seeds.toArray
  while !stack.isEmpty do
    let some fid := stack.back? | break
    stack := stack.pop
    if let some d := lctx.find? fid then
      for f in collectFVars d.type (if d.isLet then collectFVars d.value {} else {}) do
        if !closed.contains f then
          closed := closed.insert f; stack := stack.push f
  return closed

private def pruneLimbGoal (mvar : MVarId) (paramStxs : Array Syntax) : MetaM MVarId :=
  mvar.withContext do
    let lctx ← getLCtx
    let mut heavy : FVarIdSet := {}
    for d in lctx do
      if !d.isImplementationDetail then
        if ← isHeavyDecl heavy d then
          heavy := heavy.insert d.fvarId
    let pNames := paramStxs.foldl (fun s stx => collectSyntaxIdents stx s) {}
    let mut seeds := collectFVars (← instantiateMVars (← mvar.getType)) {}
    for d in lctx do
      if !d.isImplementationDetail && !heavy.contains d.fvarId then
        if (← isProp d.type) || d.binderInfo == .instImplicit || pNames.contains d.userName then
          seeds := seeds.insert d.fvarId
    let keep := depClosure lctx seeds
    let mut toClear : Array FVarId := #[]
    for d in lctx do
      if !d.isImplementationDetail && !keep.contains d.fvarId then
        toClear := toClear.push d.fvarId
    if toClear.isEmpty then return mvar else mvar.tryClearMany toClear

/-! ## 3. Fast Product-Bound Projection & Structural `RadixBound` Closer -/

private partial def collectMulPairs (e : Lean.Expr)
    (acc : Array (Lean.Expr × Lean.Expr)) : Array (Lean.Expr × Lean.Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 0).isConstOf ``Nat then
    let a := (e.getArg! 4).consumeMData
    let b := (e.getArg! 5).consumeMData
    let acc := if a.isFVar && b.isFVar then
      if acc.any (fun p => p.1 == a && p.2 == b) then acc else acc.push (a, b)
    else acc
    collectMulPairs b (collectMulPairs a acc)
  else
    match e with
    | .app f a => collectMulPairs a (collectMulPairs f acc)
    | _ => acc

private partial def evalSmallNat? (e : Lean.Expr) (fuel : Nat := 8) : MetaM (Option Nat) := do
  if fuel == 0 then return none
  let e := e.consumeMData
  if let some n ← Meta.getNatValue? e then return some n
  if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Nat then
    let some b ← evalSmallNat? (e.getArg! 4) (fuel - 1) | return none
    let some k ← evalSmallNat? (e.getArg! 5) (fuel - 1) | return none
    if b ≤ 4 && k ≤ 128 then return some (b ^ k)
  return none

/-- For every `x * y` (`x, y : Nat` FVars) appearing in the target where `x < B1` and `y < B2`
are local hypotheses, assert `x * y ≤ M` (with `M = (B1 - 1) * (B2 - 1)` evaluated to a Nat literal
when `B1, B2` are closed) so `omega` closes linear combinations of bounded products. -/
private def projectMulBounds (g : MVarId) : MetaM MVarId := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let pairs := collectMulPairs tgt #[]
  if pairs.isEmpty then return g
  let mut ltMap : Std.HashMap FVarId (Lean.Expr × Lean.Expr) := {}
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isAuxDecl then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 0).isConstOf ``Nat then
      let lhs := (ty.getArg! 2).consumeMData
      let rhs := ty.getArg! 3
      if lhs.isFVar then
        ltMap := ltMap.insert lhs.fvarId! (rhs, d.toExpr)
  let mut cur := g
  let mut idx : Nat := 0
  for (aE, bE) in pairs do
    if let (some (b1, h1), some (b2, h2)) := (ltMap.get? aE.fvarId!, ltMap.get? bE.fvarId!) then
      let prf ← cur.withContext do
        match ← evalSmallNat? b1, ← evalSmallNat? b2 with
        | some v1, some v2 =>
          let mLit := mkNatLit ((v1 - 1) * (v2 - 1))
          let hEq ← mkEqRefl mLit
          pure (mkAppN (mkConst ``nat_mul_le_lit) #[aE, bE, b1, b2, mLit, h1, h2, hEq])
        | _, _ =>
          if ← isDefEq b1 b2 then
            pure (mkAppN (mkConst ``nat_mul_le_pred_sq) #[aE, bE, b1, h1, h2])
          else
            pure (mkAppN (mkConst ``nat_mul_le_pred) #[aE, bE, b1, b2, h1, h2])
      let prfTy ← cur.withContext (inferType prf)
      cur ← cur.assert (Name.mkSimple s!"_limb_pm_{idx}") prfTy prf
      let (_, cur') ← cur.intro1P
      cur := cur'; idx := idx + 1
  return cur

private def tryCloseOmegaMeta (g : MVarId) : MetaM Bool := do
  let saved ← Meta.saveState
  try
    let some g' ← g.falseOrByContra | return true
    g'.withContext do
      Elab.Tactic.Omega.omega (← getLocalHyps).toList g'
    if ← g.isAssigned then return true
  catch _ => pure ()
  saved.restore
  return false

private def tryCloseReflOrAssump (g : MVarId) : MetaM Bool := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  if let some (_, lhs, rhs) := tgt.consumeMData.eq? then
    if lhs == rhs then
      try g.refl; return true catch _ => pure ()
  let ok ← withTransparency .reducible do
    try g.assumption; return true catch _ => return false
  return ok

private def tryCloseBoundLeaf (g : MVarId) : TacticM Bool := do
  -- 1. assumption (reducible only so we never unfold giant defs)
  if ← tryCloseReflOrAssump g then return true
  -- 2. omega (fast MetaM linear closer)
  if ← tryCloseOmegaMeta g then return true
  -- 3. decide (for concrete numeric bounds like `0xffffffffffffffff < 2 ^ 64`)
  let oldGoals ← getGoals
  let saved1 ← saveState
  try
    setGoals [g]
    evalTactic (← `(tactic| decide))
    if (← getUnsolvedGoals).isEmpty then
      setGoals oldGoals
      return true
  catch _ => pure ()
  restoreState saved1
  -- 4. product-bound projection + omega (for column sums of bounded products)
  let saved3 ← saveState
  try
    let mut g1 ← projectMulBounds g
    -- Materialize closed `2^k` RHS (e.g. `2^119`) into a Nat literal for `omega`
    let tgt1 ← g1.withContext do instantiateMVars (← g1.getType)
    let t1 := tgt1.consumeMData
    if t1.isAppOfArity ``LT.lt 4 && (t1.getArg! 0).isConstOf ``Nat then
      if let some rhsV ← g1.withContext (evalSmallNat? (t1.getArg! 3)) then
        let newTgt ← g1.withContext (mkAppM ``LT.lt #[t1.getArg! 2, mkNatLit rhsV])
        if ← g1.withContext (withDefault (isDefEq tgt1 newTgt)) then
          g1 ← g1.replaceTargetDefEq newTgt
    if ← tryCloseOmegaMeta g1 then return true
  catch _ => pure ()
  restoreState saved3
  return false

private partial def matchRadixBoundGoal? (ty : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let e := ty.consumeMData
  if e.isAppOfArity ``RadixBound 3 then
    return some (e.getArg! 0, e.getArg! 1, e.getArg! 2)
  if isPrimitiveHead e && !e.isAppOfArity ``And 2 then
    return none
  let e' ← whnf e
  if e'.isAppOfArity ``And 2 then
    let lhs := (e'.getArg! 0).consumeMData
    let rhs := (e'.getArg! 1).consumeMData
    if let some (_, lenE, nE) := lhs.eq? then
      if lenE.consumeMData.isAppOfArity ``List.length 2 then
        let xsE := lenE.consumeMData.getArg! 1
        let bOpt ← forallTelescope rhs fun fvars body => do
          if fvars.size == 2 then
            let b := body.consumeMData
            if b.isAppOfArity ``LT.lt 4 && (b.getArg! 0).isConstOf ``Nat &&
                (b.getArg! 2).consumeMData == fvars[0]! then
              let bound := b.getArg! 3
              if !bound.hasFVar || (!bound.containsFVar fvars[0]!.fvarId! &&
                  !bound.containsFVar fvars[1]!.fvarId!) then
                return some bound
          return none
        if let some bE := bOpt then
          return some (nE, bE, xsE)
  return none

private partial def isConcreteNatList (e : Lean.Expr) : Bool :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then true
  else if e.isAppOfArity ``List.cons 3 then isConcreteNatList (e.getArg! 2)
  else false

private partial def solveRadixBoundList (g : MVarId) : TacticM Bool := do
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let some (nE, bE, xsE) ← g.withContext (matchRadixBoundGoal? ty) | return false
  let xsW ← g.withContext (whnf xsE)
  if !isConcreteNatList xsW then return false
  let rbTy := mkApp3 (mkConst ``RadixBound) nE bE xsW
  unless ← g.withContext (withDefault (isDefEq ty rbTy)) do return false
  let saved ← saveState
  let gRb ← g.replaceTargetDefEq rbTy
  let rec go (cur : MVarId) (xs : Lean.Expr) : TacticM Bool := do
    let xs := xs.consumeMData
    if xs.isAppOfArity ``List.nil 1 then
      try
        let [] ← cur.apply (mkConst ``radixBound_nil) | return false
        return true
      catch _ => return false
    else if xs.isAppOfArity ``List.cons 3 then
      let rest := xs.getArg! 2
      let [gHead, gTail] ← cur.apply (mkConst ``radixBound_cons) | return false
      if !(← tryCloseBoundLeaf gHead) then return false
      go gTail rest
    else return false
  if ← go gRb xsW then return true
  restoreState saved
  return false

/-! ## 4. Multi-Radix Normalization & Concrete Radix-Power Decomposition -/

/-- Core rewrites that keep concrete list literals `[x0, ..., xk]` opaque so high-level carry
identities close without expanding 4-limb polynomials. -/
private def limbWindowThms : Array Name := #[
  ``two_pow_mul_add, ``two_pow_mul_succ,
  ``limbsVal_take_zero_eq, ``limbsVal_take_one_eq, ``limbsVal_take_succ, ``limbsVal_take_succ_set,
  ``evalRadix_take_zero, ``evalRadix_take_one, ``evalRadix_take_succ, ``evalRadix_take_succ_set,
  ``list_take_set_of_le, ``list_drop_set_of_lt,
  ``List.length_set, ``List.length_take_of_le,
  ``arg_val_var, ``arg_val_imm,
  ``Bool.toNat_false, ``Bool.toNat_true,
  ``Nat.mul_zero, ``Nat.zero_mul, ``Nat.add_zero, ``Nat.zero_add,
  ``Nat.mul_one, ``Nat.one_mul
]

private def limbNormCoreThms : Array Name := #[
  ``two_pow_mul_add, ``two_pow_mul_succ,
  ``radixPow_zero, ``radixPow_succ, ``radixPow_add, ``radixPow_two_pow,
  ``evalRadix_nil, ``evalRadix_cons, ``evalRadix_singleton, ``evalRadix_append,
  ``evalRadix_snoc, ``evalRadix_replicate_zero, ``evalRadix_take_zero, ``evalRadix_take_one,
  ``evalRadix_take_succ, ``evalRadix_take_succ_set, ``evalRadix_drop_cons,
  ``limbsVal_nil, ``limbsVal_cons, ``limbsVal_append, ``limbsVal_snoc,
  ``limbsVal_replicate_zero, ``limbsVal_take_zero_eq, ``limbsVal_take_one_eq,
  ``limbsVal_take_succ, ``limbsVal_take_succ_set, ``limbsVal_drop_cons,
  ``limbsArg_nil, ``limbsArg_cons, ``limbsArg_eq_limbsVal,
  ``list_take_set_of_le, ``list_drop_set_of_lt,
  ``List.length_set, ``List.length_take_of_le, ``List.length_cons, ``List.length_nil,
  ``List.length_append, ``List.getElem_set_self, ``List.getElem_set_ne,
  ``List.getD_cons_zero, ``List.getD_cons_succ,
  ``arg_val_var, ``arg_val_imm,
  ``uint8_ofBitVec_toNat, ``uint64_ofBitVec_toNat,
  ``Bool.toNat_false, ``Bool.toNat_true,
  ``Nat.mul_zero, ``Nat.zero_mul, ``Nat.add_zero, ``Nat.zero_add,
  ``Nat.mul_one, ``Nat.one_mul
]

private structure LimbKitKey where
  mainModule : Name
  numModules : Nat
  extCount   : Nat
  deriving BEq, Nonempty

private structure LimbKitCache where
  key  : LimbKitKey
  thms : SimpTheorems
  deriving Nonempty

private initialize limbKitRef : IO.Ref (Option LimbKitCache) ← IO.mkRef none

private structure BvCmpCache where
  mainModule : Name
  numModules : Nat
  thms       : SimpTheorems
  deriving Nonempty

private initialize bvCmpCacheRef : IO.Ref (Option BvCmpCache) ← IO.mkRef none

private def getOrBuildBvCmpSimpTheorems : MetaM SimpTheorems := do
  let env ← getEnv
  let mainModule := env.header.mainModule
  let numModules := env.header.moduleNames.size
  if let some c ← bvCmpCacheRef.get then
    if c.mainModule == mainModule && c.numModules == numModules then
      return c.thms
  let mut thms : SimpTheorems := {}
  for nm in #[``arg_val_var, ``arg_val_imm,
              ``BitVec.ult_eq_decide, ``BitVec.ule_eq_decide,
              ``decide_eq_true_eq, ``decide_eq_false_iff_not,
              ``BitVec.toNat_ofNat, ``BitVec.toNat_add, ``BitVec.toNat_mul,
              ``BitVec.toNat_sub, ``Nat.mod_eq_of_lt] do
    try thms ← thms.addConst nm catch _ => pure ()
  try thms ← thms.addDeclToUnfold ``LeanQbe.T.Val catch _ => pure ()
  bvCmpCacheRef.set (some { mainModule, numModules, thms })
  return thms

private def getOrBuildLimbSimpTheorems : MetaM SimpTheorems := do
  let env ← getEnv
  let st := fcLimbExt.getState env
  let key : LimbKitKey := {
    mainModule := env.header.mainModule
    numModules := env.header.moduleNames.size
    extCount   := st.count
  }
  if let some c ← limbKitRef.get then
    if c.key == key then return c.thms
  let mut thms : SimpTheorems := {}
  for nm in limbNormCoreThms do
    try thms ← thms.addConst nm catch _ => pure ()
  for nm in st.rwThms do
    try thms ← thms.addConst nm catch _ => pure ()
  for nm in st.unfoldDefs do
    try thms ← thms.addDeclToUnfold nm catch _ => pure ()
  let cache : LimbKitCache := { key, thms }
  limbKitRef.set (some cache)
  return thms

private partial def collectBaseWidths (e : Lean.Expr) (acc : Array Nat) : MetaM (Array Nat) := do
  let e := e.consumeMData
  let mut out := acc
  if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Nat then
    if (← Meta.getNatValue? (e.getArg! 4)) == some 2 then
      if let some w ← Meta.getNatValue? (e.getArg! 5) then
        if (w == 64 || w == 56 || w == 32) && !out.contains w then
          out := out.push w
  if e.isAppOfArity ``LeanQbe.T.limbsVal 2 then
    if let some w ← Meta.getNatValue? (e.getArg! 0) then
      if (w == 64 || w == 56 || w == 32) && !out.contains w then
        out := out.push w
  match e with
  | .app f a =>
    let out1 ← collectBaseWidths f out
    collectBaseWidths a out1
  | _ => return out

/-- Pre-simproc folding concrete product exponents `2 ^ (w * k)` → `2 ^ (w * k : lit)` (e.g.
`2 ^ (64 * 4) → 2 ^ 256`) using O(1) exponent equality (zero `2^256` kernel reduction). -/
private def foldPowMulExpSimproc : Simp.Simproc := fun e => do
  if e.hasLooseBVars then return .continue
  let e0 := e.consumeMData
  unless e0.isAppOfArity ``HPow.hPow 6 && (e0.getArg! 0).isConstOf ``Nat do return .continue
  unless (← Meta.getNatValue? (e0.getArg! 4)) == some 2 do return .continue
  let expE := (e0.getArg! 5).consumeMData
  unless expE.isAppOfArity ``HMul.hMul 6 && (expE.getArg! 0).isConstOf ``Nat do return .continue
  let aE := expE.getArg! 4
  let bE := expE.getArg! 5
  let some a ← Meta.getNatValue? aE | return .continue
  let some b ← Meta.getNatValue? bE | return .continue
  let prodE := mkNatLit (a * b)
  let rhs ← mkAppM ``HPow.hPow #[e0.getArg! 4, prodE]
  let prf := mkApp4 (mkConst ``two_pow_mul_eval) aE bE prodE (← mkEqRefl prodE)
  return .done { expr := rhs, proof? := some prf }

/-- Pre-simproc decomposing concrete powers `2 ^ (w * k)` (`2 ≤ k ≤ 8`) into `radixPow (2 ^ w) k`
when base width `w` (`64`, `56`, or `32`) is active in the goal/hypotheses, using O(1) kernel
arithmetic on exponents (zero `2^256` reduction). -/
private def mkLimbPowSimproc (activeWidths : Array Nat) : Simp.Simproc := fun e => do
  if activeWidths.isEmpty || e.hasLooseBVars then return .continue
  let e0 := e.consumeMData
  unless e0.isAppOfArity ``HPow.hPow 6 && (e0.getArg! 0).isConstOf ``Nat do return .continue
  unless (← Meta.getNatValue? (e0.getArg! 4)) == some 2 do return .continue
  let expE := e0.getArg! 5
  let some expVal ← Meta.getNatValue? expE | return .continue
  for w in activeWidths do
    if expVal > w && expVal % w == 0 then
      let k := expVal / w
      if 2 ≤ k && k ≤ 8 then
        let wE := mkNatLit w
        let kE := mkNatLit k
        let powW ← mkAppM ``HPow.hPow #[mkNatLit 2, wE]
        let rhs := mkApp2 (mkConst ``radixPow) powW kE
        let hEq ← mkExpectedTypeHint (← mkEqRefl expE)
          (← mkEq expE (← mkAppM ``HMul.hMul #[wE, kE]))
        let prf := mkApp4 (mkConst ``two_pow_mul_const) wE kE expE hEq
        return .visit { expr := rhs, proof? := some prf }
  return .continue

private partial def stripLetBody (e : Lean.Expr) : Lean.Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => stripLetBody (b.instantiate1 v)
  | e' => e'

private def isPureArithHyp (ty : Lean.Expr) : Bool :=
  let ty := stripLetBody ty
  if let some (α, _, _) := ty.eq? then
    let α := α.consumeMData
    α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``BitVec 1
  else if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 then
    let α := (ty.getArg! 0).consumeMData
    α.isConstOf ``Nat || α.isConstOf ``Int
  else false

private partial def isSmallLinearHyp (e : Lean.Expr) : Bool :=
  let e := e.consumeMData
  let bad := (e.find? fun
    | .const nm _ =>
      nm == ``LeanQbe.T.limbsVal || nm == ``evalRadix ||
      nm == ``HMul.hMul || nm == ``List.set
    | _ => false).isSome
  !bad

private def omegaDischarger : Simp.Discharge := fun e => do
  let mvar ← mkFreshExprSyntheticOpaqueMVar e
  let g := mvar.mvarId!
  if ← tryCloseReflOrAssump g then
    return some (← instantiateMVars mvar)
  let saved ← Meta.saveState
  try
    let some g' ← g.falseOrByContra | return some (← instantiateMVars mvar)
    g'.withContext do
      let mut hyps : List Lean.Expr := []
      for d in (← getLCtx) do
        if d.isImplementationDetail || d.isAuxDecl then continue
        if ← isProp d.type then
          let ty ← instantiateMVars d.type
          if isSmallLinearHyp ty then
            hyps := d.toExpr :: hyps
      Elab.Tactic.Omega.omega hyps g'
    if ← g.isAssigned then
      return some (← instantiateMVars mvar)
  catch _ => pure ()
  saved.restore
  return none

private def unwrapLetArithHyps (g : MVarId) : MetaM MVarId := do
  let fvs ← g.withContext do
    let mut out : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail || d.isAuxDecl then continue
      let ty ← instantiateMVars d.type
      if ty.consumeMData.isLet && isPureArithHyp ty then
        out := out.push d.fvarId
    return out
  let mut cur := g
  for fv in fvs do
    let ty ← cur.withContext do instantiateMVars (← fv.getType)
    let ty' := stripLetBody ty
    cur ← cur.replaceLocalDeclDefEq fv ty'
  return cur

private def runPowSimprocOnGoal (g : MVarId) (widths : Array Nat)
    (arithHyps : Array FVarId) : MetaM MVarId := do
  if widths.isEmpty then return g
  let litCtx ← g.withContext do
    Simp.mkContext (config := { decide := false, maxSteps := 20000 })
      (congrTheorems := ← getSimpCongrTheorems)
  let methods : Simp.Methods := { pre := mkLimbPowSimproc widths }
  let mut cur := g
  let mut hyps := arithHyps
  for i in [:hyps.size] do
    let fv := hyps[i]!
    let ty ← cur.withContext do instantiateMVars (← fv.getType)
    let (r, _) ← cur.withContext (Simp.main ty litCtx (methods := methods))
    if let some pf := r.proof? then
      let res ← cur.replaceLocalDecl fv r.expr pf
      cur := res.mvarId
      for j in [i + 1 : hyps.size] do
        if let .fvar newId := res.subst.get hyps[j]! then
          hyps := hyps.set! j newId
  let tgt ← cur.withContext do instantiateMVars (← cur.getType)
  let (rt, _) ← cur.withContext (Simp.main tgt litCtx (methods := methods))
  if let some pf := rt.proof? then
    cur ← cur.replaceTargetEq rt.expr pf
  return cur

private def runWindowNormSimp (g : MVarId) : MetaM (Option MVarId) := do
  let g1 ← g.withContext do
    let mut thms : SimpTheorems := {}
    for nm in limbWindowThms do
      try thms ← thms.addConst nm catch _ => pure ()
    let mut arithHyps : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail || d.isAuxDecl then continue
      if isPureArithHyp (← instantiateMVars d.type) then
        arithHyps := arithHyps.push d.fvarId
    let ctx ← Simp.mkContext
      (config := { failIfUnchanged := false, zeta := false, zetaDelta := false,
                   decide := false, maxSteps := 30000 })
      (simpTheorems := #[thms])
      (congrTheorems := ← getSimpCongrTheorems)
    let (res?, _) ← simpGoal g ctx (discharge? := some omegaDischarger)
      (simplifyTarget := true) (fvarIdsToSimp := arithHyps)
    return res?.map (·.2)
  let some g1 := g1 | return none
  -- Fold `2 ^ (64 * 4)` → `2 ^ 256` without expanding concrete `limbsVal [...]`
  let litCtx ← g1.withContext do
    Simp.mkContext (config := { decide := false, maxSteps := 10000 })
      (congrTheorems := ← getSimpCongrTheorems)
  let methods : Simp.Methods := { pre := foldPowMulExpSimproc }
  let mut cur := g1
  let mut hyps ← cur.withContext do
    let mut out : Array FVarId := #[]
    for d in (← getLCtx) do
      if !d.isImplementationDetail && !d.isAuxDecl &&
          isPureArithHyp (← instantiateMVars d.type) then
        out := out.push d.fvarId
    return out
  for i in [:hyps.size] do
    let fv := hyps[i]!
    let ty ← cur.withContext do instantiateMVars (← fv.getType)
    let (r, _) ← cur.withContext (Simp.main ty litCtx (methods := methods))
    if let some pf := r.proof? then
      let res ← cur.replaceLocalDecl fv r.expr pf
      cur := res.mvarId
      for j in [i + 1 : hyps.size] do
        if let .fvar newId := res.subst.get hyps[j]! then
          hyps := hyps.set! j newId
  let tgt ← cur.withContext do instantiateMVars (← cur.getType)
  let (rt, _) ← cur.withContext (Simp.main tgt litCtx (methods := methods))
  if let some pf := rt.proof? then
    cur ← cur.replaceTargetEq rt.expr pf
  return some cur

private def runLimbNormSimp (g : MVarId) : MetaM (Option MVarId) := do
  let (arithHyps0, widths) ← g.withContext do
    let mut hyps : Array FVarId := #[]
    let mut ws ← collectBaseWidths (← instantiateMVars (← g.getType)) #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail || d.isAuxDecl then continue
      let ty ← instantiateMVars d.type
      if isPureArithHyp ty then
        hyps := hyps.push d.fvarId
        ws ← collectBaseWidths ty ws
    return (hyps, ws)
  let gPow ← runPowSimprocOnGoal g widths arithHyps0
  gPow.withContext do
    let thms ← getOrBuildLimbSimpTheorems
    let mut arithHyps : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail || d.isAuxDecl then continue
      if isPureArithHyp (← instantiateMVars d.type) then
        arithHyps := arithHyps.push d.fvarId
    let ctx ← Simp.mkContext
      (config := { failIfUnchanged := false, zeta := false, zetaDelta := false,
                   decide := false, maxSteps := 60000 })
      (simpTheorems := #[thms])
      (congrTheorems := ← getSimpCongrTheorems)
    let (res?, _) ← simpGoal gPow ctx (discharge? := some omegaDischarger)
      (simplifyTarget := true) (fvarIdsToSimp := arithHyps)
    return res?.map (·.2)

/-! ## 5. Auto-Generalization of Big Radices / Opaque Bases & Connected-Component Hyp Pruning -/

private def isOpaqueAtom (baseConsts : NameSet) (opaqueConsLists : Bool) (e : Lean.Expr) :
    MetaM Bool := do
  let e := e.consumeMData
  if e.hasLooseBVars then return false
  let fn := e.getAppFn
  if let .const nm _ := fn then
    if baseConsts.contains nm then return true
    if nm == ``HPow.hPow && e.getAppNumArgs == 6 && (e.getArg! 0).isConstOf ``Nat then
      if (← Meta.getNatValue? (e.getArg! 4)) == some 2 then
        match ← Meta.getNatValue? (e.getArg! 5) with
        | some k => return k > 512
        | none => return true
    if nm == ``radixPow && e.getAppNumArgs == 2 then
      return (← Meta.getNatValue? (e.getArg! 1)).isNone
    if nm == ``evalRadix && e.getAppNumArgs == 2 then
      if opaqueConsLists then return true
      let xs := (e.getArg! 1).consumeMData
      return !xs.isAppOfArity ``List.cons 3 && !xs.isAppOfArity ``List.nil 1
    if nm == ``LeanQbe.T.limbsVal && e.getAppNumArgs == 2 then
      if opaqueConsLists then return true
      let xs := (e.getArg! 1).consumeMData
      return !xs.isAppOfArity ``List.cons 3 && !xs.isAppOfArity ``List.nil 1
  return false

private partial def exprSize (e : Lean.Expr) : Nat :=
  match e with
  | .app f a => 1 + exprSize f + exprSize a
  | .mdata _ b => exprSize b
  | _ => 1

private partial def collectOpaqueNatAtoms (baseConsts : NameSet) (opaqueConsLists : Bool)
    (e : Lean.Expr) (acc : Array Lean.Expr) : MetaM (Array Lean.Expr) := do
  let e := e.consumeMData
  if ← isOpaqueAtom baseConsts opaqueConsLists e then
    let ty ← inferType e
    if ty.isConstOf ``Nat then
      if !acc.any (· == e) then
        return acc.push e
      return acc
  match e with
  | .app f a =>
    let acc ← collectOpaqueNatAtoms baseConsts opaqueConsLists f acc
    collectOpaqueNatAtoms baseConsts opaqueConsLists a acc
  | _ => return acc

private def isPureNatIntProp (ty : Lean.Expr) : Bool :=
  let ty := stripLetBody ty
  if let some (α, _, _) := ty.eq? then
    α.consumeMData.isConstOf ``Nat || α.consumeMData.isConstOf ``Int
  else if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 then
    let α := (ty.getArg! 0).consumeMData
    α.isConstOf ``Nat || α.isConstOf ``Int
  else false

/-- Iteratively drop equality hypotheses that contain a non-target FVar appearing in only that
one hypothesis (dead-variable cascade elimination for polynomial ring ideals). -/
private def pruneDeadVarEqHyps (g : MVarId) : MetaM MVarId := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.consumeMData.isEq do return g
  let tgtFVars := collectFVars tgt {}
  let lctx ← getLCtx
  let mut eqHyps : Array (FVarId × FVarIdSet) := #[]
  let mut otherPropFVars : FVarIdSet := tgtFVars
  for d in lctx do
    if d.isImplementationDetail || d.isAuxDecl then continue
    if ← isProp d.type then
      let ty ← instantiateMVars d.type
      let fvs := collectFVars ty {}
      if ty.consumeMData.isEq then
        eqHyps := eqHyps.push (d.fvarId, fvs)
      else
        for f in fvs do otherPropFVars := otherPropFVars.insert f
  let mut alive := Array.replicate eqHyps.size true
  let mut changed := true
  while changed do
    changed := false
    let mut counts : Std.HashMap FVarId Nat := {}
    for i in [:eqHyps.size] do
      if alive[i]! then
        for f in eqHyps[i]!.2 do
          counts := counts.insert f ((counts.getD f 0) + 1)
    for i in [:eqHyps.size] do
      if alive[i]! then
        let mut hasDead := false
        for f in eqHyps[i]!.2 do
          if !otherPropFVars.contains f && counts.getD f 0 == 1 then
            if let some fd := lctx.find? f then
              if !(← isProp fd.type) then
                hasDead := true; break
        if hasDead then
          alive := alive.set! i false
          changed := true
  let mut toClear : Array FVarId := #[]
  for i in [:eqHyps.size] do
    if !alive[i]! then toClear := toClear.push eqHyps[i]!.1
  if toClear.isEmpty then return g else g.tryClearMany toClear

private def pruneToRelevantArithHyps (g : MVarId) (paramNames : NameSet) : MetaM MVarId :=
  g.withContext do
    let lctx ← getLCtx
    let tgt ← instantiateMVars (← g.getType)
    let mut keepProps : FVarIdSet := {}
    for d in lctx do
      if d.isImplementationDetail || d.isAuxDecl then continue
      if paramNames.contains d.userName then
        keepProps := keepProps.insert d.fvarId
      else if ← isProp d.type then
        let ty ← instantiateMVars d.type
        if isPureNatIntProp ty then
          keepProps := keepProps.insert d.fvarId
    let mut seeds := collectFVars tgt {}
    for fid in keepProps do
      seeds := seeds.insert fid
    let keep := depClosure lctx seeds
    let mut toClear : Array FVarId := #[]
    for d in lctx do
      if !d.isImplementationDetail && !keep.contains d.fvarId then
        toClear := toClear.push d.fvarId
    if toClear.isEmpty then pruneDeadVarEqHyps g else do
      let g' ← g.tryClearMany toClear
      pruneDeadVarEqHyps g'

private def zetaDeltaLocalLets (g : MVarId) : MetaM MVarId := g.withContext do
  let hasLet := (← getLCtx).any fun d => !d.isImplementationDetail && !d.isAuxDecl && d.isLet
  if !hasLet then return g
  let ctx ← Simp.mkContext
    (config := { failIfUnchanged := false, zeta := true, zetaDelta := true,
                 beta := false, eta := false, decide := false, maxSteps := 10000 })
    (simpTheorems := #[])
    (congrTheorems := ← getSimpCongrTheorems)
  let mut fvs : Array FVarId := #[]
  for d in (← getLCtx) do
    if !d.isImplementationDetail && !d.isAuxDecl && !d.isLet && (← isProp d.type) then
      fvs := fvs.push d.fvarId
  match ← dsimpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := fvs) with
  | (none, _) => return g
  | (some g', _) => return g'

private def generalizeOpaqueAtoms (g : MVarId) (opaqueConsLists : Bool := false) :
    MetaM MVarId := do
  let g ← zetaDeltaLocalLets g
  g.withContext do
  let st := fcLimbExt.getState (← getEnv)
  let tgt ← instantiateMVars (← g.getType)
  let mut atoms ← collectOpaqueNatAtoms st.baseConsts opaqueConsLists tgt #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isAuxDecl then continue
    let ty ← instantiateMVars d.type
    if isPureNatIntProp ty then
      atoms ← collectOpaqueNatAtoms st.baseConsts opaqueConsLists ty atoms
  if atoms.isEmpty then return g
  -- Generalize larger compound atoms before their sub-atoms (e.g. `evalRadix` before `2^64`).
  let sorted := atoms.qsort fun a b => exprSize a > exprSize b
  -- Revert pure Nat/Int hyps so `generalize` abstracts atoms across BOTH hyps and target.
  let mut hypsToRevert : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isAuxDecl then continue
    let ty ← instantiateMVars d.type
    if isPureNatIntProp ty then
      hypsToRevert := hypsToRevert.push d.fvarId
  let (reverted, gRev) ← g.revert hypsToRevert (preserveOrder := true)
  let mut cur := gRev
  let mut genCount : Nat := 0
  for atom in sorted do
    let tyCur ← cur.withContext do instantiateMVars (← cur.getType)
    if (tyCur.find? (· == atom)).isSome then
      let nm := Name.mkSimple s!"_lb_{genCount}"
      let args : Array GeneralizeArg := #[{ expr := atom, xName? := some nm }]
      let (_, cur') ← try
        withTransparency .reducible do
          withConfig (fun cfg => { cfg with zeta := false, zetaDelta := false }) do
            cur.generalize args
      catch _ =>
        pure (#[], cur)
      cur := cur'; genCount := genCount + 1
  let (_, gOut) ← cur.introN reverted.size
  pruneDeadVarEqHyps gOut

/-! ## 6. Bounded `grind (hom := true)` & `Int` Ring Lift Closers -/

private def runLimbGrindOnMain (ref : Syntax) (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ","))
    (ringFast : Bool := false) : TacticM Unit := do
  let config ← elabGrindConfig configStx
  let cfg :=
    if ringFast && params?.isNone then
      { config with
        hom := false, ematch := 0, splits := 0,
        linarith := false, lia := false, ac := false, order := false,
        mbtc := false, ext := false, funext := false, etaStruct := false,
        lookahead := false, matchEqs := false, splitMatch := false, splitIte := false,
        inj := false, ring := true, ringSteps := 2048, ringMaxDegree := 12 }
    else
      { config with hom := true, ringSteps := min config.ringSteps 8192, ringMaxDegree := 16 }
  evalGrindCore ref cfg none params? none (identity := `c0_limb)

private def tryCloseFast (g : MVarId) : TacticM Bool := do
  -- 1. syntactic rfl / reducible assumption (never unfolds heavy defs like p256MontStep5)
  if ← tryCloseReflOrAssump g then return true
  -- 2. omega (pure MetaM, preserves outer tactic goal list)
  tryCloseOmegaMeta g

private def tryCloseGrind (g : MVarId) (ref : Syntax)
    (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ","))
    (ringFast : Bool := false) : TacticM Bool := do
  let oldGoals ← getGoals
  let saved ← saveState
  try
    setGoals [g]
    runLimbGrindOnMain ref configStx params? (ringFast := ringFast)
    if (← getUnsolvedGoals).isEmpty then
      setGoals oldGoals
      return true
  catch _ => pure ()
  restoreState saved
  return false

private def exprHasNatSub (e : Lean.Expr) : Bool :=
  (e.find? fun t => t.isAppOfArity ``HSub.hSub 6 && (t.getArg! 0).isConstOf ``Nat).isSome

/-- Close `Nat` subtraction identities (`a - b = c` via `Nat.sub_eq_of_eq_add`, or general
expressions via `Int.ofNat.inj` + `Int.natCast_sub` + `Int` CommRing `grind`). -/
private def tryCloseNatSubLift (g : MVarId) (ref : Syntax)
    (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Bool := do
  let tgt ← g.withContext do instantiateMVars (← g.getType)
  let some (α, lhs, rhs) := tgt.consumeMData.eq? | return false
  unless α.consumeMData.isConstOf ``Nat do return false
  unless exprHasNatSub lhs || exprHasNatSub rhs do return false
  -- Fast path A: `a - b = c` -> `a = c + b` via `Nat.sub_eq_of_eq_add`
  if lhs.consumeMData.isAppOfArity ``HSub.hSub 6 then
    let saved ← saveState
    try
      let [gSub] ← g.apply (mkConst ``Nat.sub_eq_of_eq_add) | restoreState saved; return false
      if (← tryCloseFast gSub) ||
         (← tryCloseGrind gSub ref configStx params? (ringFast := true)) ||
         (← tryCloseGrind gSub ref configStx params?) then
        return true
    catch _ => pure ()
    restoreState saved
  -- Fast path A': `c = a - b` -> `a = c + b` via `Eq.symm` + `Nat.sub_eq_of_eq_add`
  if rhs.consumeMData.isAppOfArity ``HSub.hSub 6 then
    let saved ← saveState
    try
      let [gSym] ← g.apply (mkConst ``Eq.symm) | restoreState saved; return false
      let [gSub] ← gSym.apply (mkConst ``Nat.sub_eq_of_eq_add) | restoreState saved; return false
      if (← tryCloseFast gSub) ||
         (← tryCloseGrind gSub ref configStx params? (ringFast := true)) ||
         (← tryCloseGrind gSub ref configStx params?) then
        return true
    catch _ => pure ()
    restoreState saved
  -- Fast path B: lift to `Int` ring via `Int.ofNat.inj` + `Int.natCast_{add,mul,sub}`
  let saved ← saveState
  try
    let [gInt] ← g.apply (mkConst ``Int.ofNat.inj) | restoreState saved; return false
    let mut thms : SimpTheorems := {}
    for nm in #[``Int.ofNat_eq_natCast, ``Int.natCast_add, ``Int.natCast_mul, ``Int.natCast_sub] do
      thms ← thms.addConst nm
    let ctx ← Simp.mkContext
      (config := { failIfUnchanged := false, maxSteps := 40000 })
      (simpTheorems := #[thms])
      (congrTheorems := ← getSimpCongrTheorems)
    let (res?, _) ← simpGoal gInt ctx (discharge? := some omegaDischarger)
      (simplifyTarget := true)
    match res? with
    | none => return true
    | some (_, gInt') =>
      if (← tryCloseFast gInt') ||
         (← tryCloseGrind gInt' ref configStx params? (ringFast := true)) ||
         (← tryCloseGrind gInt' ref configStx params?) then
        return true
  catch _ => pure ()
  restoreState saved
  return false

private def tryCloseBitVecCmp (g : MVarId) : TacticM Bool := do
  let tgt ← g.withContext do instantiateMVars (← g.getType)
  let hasLimbEval := (tgt.find? fun t =>
    t.isConstOf ``limbsVal || t.isConstOf ``evalRadix).isSome
  if hasLimbEval then return false
  let hasBv := (tgt.find? fun t =>
    t.isConstOf ``BitVec.ult || t.isConstOf ``BitVec.ule ||
    t.isConstOf ``BitVec.ofNat).isSome
  unless hasBv do return false
  let saved ← saveState
  try
    let mut thms ← getOrBuildBvCmpSimpTheorems
    -- Also include local `(BitVec.ofNat _ _).toNat = _` equalities (e.g. `hjToNat`)!
    let bvEqHyps ← g.withContext do
      let mut out : Array FVarId := #[]
      for d in (← getLCtx) do
        if d.isImplementationDetail || d.isAuxDecl then continue
        let ty := (← instantiateMVars d.type).consumeMData
        if let some (α, lhs, _) := ty.eq? then
          if α.consumeMData.isConstOf ``Nat && lhs.consumeMData.isAppOfArity ``BitVec.toNat 2 then
            out := out.push d.fvarId
      return out
    for fid in bvEqHyps do
      thms ← g.withContext (thms.add (.fvar fid) #[] (mkFVar fid))
    -- Collect `x.isLt` facts ONLY for `BitVec` FVars appearing in the target!
    let tgtFVars := collectFVars tgt {}
    let gWithLt ← g.withContext do
      let mut cur := g
      let mut idx : Nat := 0
      for d in (← getLCtx) do
        if d.isImplementationDetail || d.isAuxDecl || d.isLet then continue
        if !tgtFVars.contains d.fvarId then continue
        let ty := (← instantiateMVars d.type).consumeMData
        if ty.isAppOfArity ``BitVec 1 then
          let wE := ty.appArg!
          let prf := mkApp2 (mkConst ``BitVec.isLt) wE d.toExpr
          let prfTy ← cur.withContext (inferType prf)
          cur ← cur.assert (Name.mkSimple s!"_bv_lt_{idx}") prfTy prf
          let (_, cur') ← cur.intro1P
          cur := cur'; idx := idx + 1
      return cur
    let ctx ← gWithLt.withContext do
      Simp.mkContext
        (config := { failIfUnchanged := false, decide := false, zeta := true,
                     zetaDelta := true, maxSteps := 20000 })
        (simpTheorems := #[thms])
        (congrTheorems := ← getSimpCongrTheorems)
    let (res?, _) ← simpGoal gWithLt ctx (discharge? := some omegaDischarger)
      (simplifyTarget := true)
    match res? with
    | none => return true
    | some (_, g') =>
      let g'' ← g'.withContext do
        let tgt' ← instantiateMVars (← g'.getType)
        let mut usedFVars := collectFVars tgt' {}
        for d in (← getLCtx) do
          if d.isImplementationDetail || d.isAuxDecl then continue
          if ← isProp d.type then
            let ty ← instantiateMVars d.type
            if isSmallLinearHyp ty then
              usedFVars := collectFVars ty usedFVars
        let mut cur := g'
        let mut lidx : Nat := 0
        for d in (← getLCtx) do
          if !d.isImplementationDetail && !d.isAuxDecl && d.isLet &&
              usedFVars.contains d.fvarId then
            if (← instantiateMVars d.type).consumeMData.isConstOf ``Nat then
              let val ← instantiateMVars d.value
              let eqTy ← cur.withContext (mkEq d.toExpr val)
              let eqPf ← cur.withContext (mkEqRefl val)
              cur ← cur.assert (Name.mkSimple s!"_let_eq_{lidx}") eqTy eqPf
              let (_, cur') ← cur.intro1P
              cur := cur'; lidx := lidx + 1
        let some gContra ← cur.falseOrByContra | return g'
        gContra.withContext do
          let mut hyps : List Lean.Expr := []
          for d in (← getLCtx) do
            if d.isImplementationDetail || d.isAuxDecl then continue
            if ← isProp d.type then
              let ty ← instantiateMVars d.type
              if isSmallLinearHyp ty then
                hyps := d.toExpr :: hyps
          Elab.Tactic.Omega.omega hyps gContra
        return g'
      if ← g''.isAssigned then return true
  catch _ => pure ()
  restoreState saved
  return false

/-! ## 7. Main `c0_limb` Entrypoint -/

def evalC0LimbImpl (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Unit := do
  let ref ← getRef
  let paramRaw := params?.map (·.getElems.map (·.raw)) |>.getD #[]
  let paramNames := paramRaw.foldl (fun s stx => collectSyntaxIdents stx s) {}
  let g0 ← getMainGoal
  -- Stage 0: Fast structural `RadixBound` / `Limbs64` / `LimbsBound` closer
  if ← solveRadixBoundList g0 then
    replaceMainGoal []
    return
  -- Stage 1: Spatial & AST context pruning + unwrap `let`-wrapped arith hyps
  let g1 ← unwrapLetArithHyps (← pruneLimbGoal g0 paramRaw)
  if ← tryCloseReflOrAssump g1 then
    replaceMainGoal []
    return
  -- Stage 1b: Fast BitVec comparison / `BitVec.ofNat` index closer (skips `limbsVal` simp!)
  if ← tryCloseBitVecCmp g1 then
    replaceMainGoal []
    return
  -- Stage 2a: Opaque-list symbolic-power fast path (ONLY for window/slice goals on `limbsVal`/
  -- `evalRadix`; avoids doomed `grind` invocations on unexpanded `@[fc_limb]` evaluators).
  let tgt1 ← g1.withContext do instantiateMVars (← g1.getType)
  let hasWindowAtom := (tgt1.find? fun t =>
    t.isConstOf ``limbsVal || t.isConstOf ``evalRadix ||
    t.isConstOf ``List.take || t.isConstOf ``List.drop || t.isConstOf ``List.set).isSome
  if hasWindowAtom && tgt1.consumeMData.isEq && isPureNatIntProp tgt1 then
    let savedWin ← saveState
    try
      let gRel0 ← pruneToRelevantArithHyps g1 paramNames
      match ← runWindowNormSimp gRel0 with
      | none => replaceMainGoal []; return
      | some gWin =>
        if ← tryCloseFast gWin then
          replaceMainGoal []; return
        let gGen ← generalizeOpaqueAtoms gWin (opaqueConsLists := true)
        if (← tryCloseFast gGen) ||
           (← tryCloseGrind gGen ref configStx params? (ringFast := true)) then
          replaceMainGoal []
          return
    catch _ => pure ()
    restoreState savedWin
  -- Stage 2b: Full multi-radix & `@[fc_limb]` normalization
  let g1' ← if tgt1.consumeMData.isEq && isPureNatIntProp tgt1 then
    pruneDeadVarEqHyps g1 else pure g1
  let some g2 ← runLimbNormSimp g1' | replaceMainGoal []; return
  if ← solveRadixBoundList g2 then
    replaceMainGoal []
    return
  -- Stage 3: Generalized polynomial/carry-chain fast path (prevents bignum/whnf explosion)
  let tgt2 ← g2.withContext do instantiateMVars (← g2.getType)
  if isPureNatIntProp tgt2 then
    let savedGen ← saveState
    try
      let gRel ← pruneToRelevantArithHyps g2 paramNames
      let gGen ← generalizeOpaqueAtoms gRel
      let isEq2 := tgt2.consumeMData.isEq
      if (← tryCloseFast gGen) ||
         (isEq2 && (← tryCloseGrind gGen ref configStx params? (ringFast := true))) ||
         (isEq2 && (← tryCloseNatSubLift gGen ref configStx params?)) ||
         (← tryCloseGrind gGen ref configStx params?) then
        replaceMainGoal []
        return
    catch _ => pure ()
    restoreState savedGen
  if ← tryCloseFast g2 then
    replaceMainGoal []
    return
  -- Stage 4: BitVec comparison / Nat-sub / product-bound / ungeneralized `grind (hom := true)`
  if ← tryCloseBitVecCmp g2 then
    replaceMainGoal []
    return
  if ← tryCloseNatSubLift g2 ref configStx params? then
    replaceMainGoal []
    return
  let savedMul ← saveState
  try
    let gMul ← projectMulBounds g2
    if gMul != g2 && (← tryCloseFast gMul) then
      replaceMainGoal []
      return
  catch _ => pure ()
  restoreState savedMul
  replaceMainGoal [g2]
  runLimbGrindOnMain ref configStx params?

end

end LeanQbe.T.LimbGrind
