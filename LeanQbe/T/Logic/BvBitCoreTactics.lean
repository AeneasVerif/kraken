/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Meta.Tactic.Simp
public meta import Lean.Meta.Tactic.Cases
public meta import Lean.Meta.Tactic.Subst
public meta import Lean.Meta.Tactic.Clear
public meta import Lean.Meta.Tactic.Apply
public meta import Lean.Meta.Tactic.Assert
public meta import Lean.Meta.Tactic.Intro
public meta import Lean.Meta.LitValues

/-!
# Shared Bit-Extensional & Spatial-Pruning Core (`LeanQbe.T.Logic.BvBitCoreTactics`)

Shared `meta`-only (`0` umbrella `Lean` import, `0/18` firewall) core used by `BvBitsTactics`,
`C0GrindTactics`, and `FrameCalc.WnfTacticsCore` (Tier-3 bitwise closure).
-/

set_option autoImplicit false

namespace LeanQbe.T.BvBitCore

public meta section

open Lean Meta

structure BitCoreLemmas where
  litZero       : Name
  litAllOnes    : Name
  litBit        : Name
  litLow        : Name
  litRange      : Name
  litOr         : Name
  bndLtPow      : Name
  bndLtBle      : Name
  bndLeBle      : Name
  bndLePowSub1? : Option Name := none
  toNatLt?      : Option Name := none
  toNatLe?      : Option Name := none
  toNatUlt?     : Option Name := none
  toNatUle?     : Option Name := none

def c0GrindCoreLemmas : BitCoreLemmas :=
  let p (s : String) := Name.mkStr4 "LeanQbe" "T" "C0Grind" s
  { litZero := p "bv_getLsbD_lit_zero", litAllOnes := p "bv_getLsbD_lit_allOnes"
    litBit := p "bv_getLsbD_lit_bit", litLow := p "bv_getLsbD_lit_low"
    litRange := p "bv_getLsbD_lit_range", litOr := p "bv_getLsbD_lit_or"
    bndLtPow := p "bv_getLsbD_false_of_toNat_lt_two_pow"
    bndLtBle := p "bv_getLsbD_false_of_toNat_lt_ble"
    bndLeBle := p "bv_getLsbD_false_of_toNat_le_ble"
    bndLePowSub1? := some (p "bv_getLsbD_false_of_toNat_le_two_pow_sub_one")
    toNatLt? := some (p "bv_toNat_lt_of_lt"), toNatLe? := some (p "bv_toNat_le_of_le")
    toNatUlt? := some (p "bv_toNat_lt_of_ult"), toNatUle? := some (p "bv_toNat_le_of_ule") }

def isHeavySpatialOrAstConst (nm : Name) : Bool :=
  match nm with
  | `Mem | `Std.ExtHashMap | `Std.ExtHashMap.sep | `Std.ExtHashMap.emp
  | `Std.ExtHashMap.union | `Std.ExtHashMap.inter | `List.At
  | `LeanQbe.T.cell | `LeanQbe.T.cell64 | `LeanQbe.T.array | `LeanQbe.T.array64
  | `LeanQbe.T.bytes | `LeanQbe.T.region | `LeanQbe.T.loadVal | `LeanQbe.T.storeMem
  | `LeanQbe.T.storeOk | `LeanQbe.T.wp | `LeanQbe.T.Func.wp | `LeanQbe.T.Func.spec
  | `LeanQbe.T.Closed | `LeanQbe.T.Op.wp | `LeanQbe.T.Op | `LeanQbe.T.Expr
  | `LeanQbe.T.Blocks | `LeanQbe.T.Func | `LeanQbe.T.Fn | `LeanQbe.T.Module | `LeanQbe.T.Env
  | `LeanQbe.T.Env.ofTable | `LeanQbe.T.Env.Has | `LeanQbe.T.Env.Sat | `LeanQbe.T.SegCert
  | `LeanQbe.T.Spec | `LeanQbe.T.Post | `LeanQbe.T.XPost | `LeanQbe.T.Cont
  | `LeanQbe.T.TableImpl | `LeanQbe.T.SpecEntry | `LeanQbe.T.SpecEntry.Impl => true
  | _ =>
    (`LeanQbe.T.SepTree).isPrefixOf nm || (`LeanQbe.T.SlabChain).isPrefixOf nm ||
    (`LeanQbe.T.SlabSeg).isPrefixOf nm || (`LeanQbe.T.Frontend.C0).isPrefixOf nm

def exprHasHeavy (extra : Name → Bool) (heavy : FVarIdSet) (e : Lean.Expr) : Bool :=
  (e.find? fun
    | .const nm _ => isHeavySpatialOrAstConst nm || extra nm
    | .fvar fid => heavy.contains fid
    | _ => false).isSome

partial def collectExprFVars (e : Lean.Expr) (acc : FVarIdSet) : FVarIdSet :=
  if !e.hasFVar then acc else match e with
  | .fvar fid => acc.insert fid
  | .app f a | .lam _ f a _ | .forallE _ f a _ => collectExprFVars a (collectExprFVars f acc)
  | .letE _ t v b _ => collectExprFVars b (collectExprFVars v (collectExprFVars t acc))
  | .mdata _ b | .proj _ _ b => collectExprFVars b acc
  | _ => acc

partial def exprMentionsAnyFVar (e : Lean.Expr) (fvars : FVarIdSet) : Bool :=
  if !e.hasFVar then false else match e with
  | .fvar fid => fvars.contains fid
  | .app f a | .lam _ f a _ | .forallE _ f a _ =>
    exprMentionsAnyFVar f fvars || exprMentionsAnyFVar a fvars
  | .letE _ t v b _ =>
    exprMentionsAnyFVar t fvars || exprMentionsAnyFVar v fvars || exprMentionsAnyFVar b fvars
  | .mdata _ b | .proj _ _ b => exprMentionsAnyFVar b fvars
  | _ => false

def depClosure (lctx : LocalContext) (seeds : FVarIdSet) : FVarIdSet := Id.run do
  let mut closed := seeds; let mut stack := seeds.toArray
  while !stack.isEmpty do
    let some fid := stack.back? | break
    stack := stack.pop
    if let some d := lctx.find? fid then
      let s0 := match d.value? with | some v => collectExprFVars v {} | none => {}
      for f in collectExprFVars d.type s0 do
        if !closed.contains f then closed := closed.insert f; stack := stack.push f
  return closed

def isPrimitiveHead (e : Lean.Expr) : Bool :=
  match e.consumeMData.getAppFn with
  | .const nm _ =>
    nm == ``Nat || nm == ``Int || nm == ``Bool || nm == ``BitVec || nm == ``Eq || nm == ``LE.le ||
    nm == ``LT.lt || nm == ``Ne || nm == ``And || nm == ``Or || nm == ``Not || nm == ``Iff
  | _ => false

def pruneHeavyGoalCore (mvar : MVarId) (extra : Name → Bool := fun _ => false)
    (keepNames : NameSet := {}) (checkWhnfR : Bool := true) : MetaM MVarId :=
  mvar.withContext do
    let lctx ← getLCtx; let mut heavy : FVarIdSet := {}
    for d in lctx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      let mut isH := exprHasHeavy extra heavy ty
      if !isH && checkWhnfR && !isPrimitiveHead ty then
        isH := exprHasHeavy extra heavy (← whnfR ty)
      if !isH then
        if let some v := d.value? then isH := exprHasHeavy extra heavy (← instantiateMVars v)
      if isH then heavy := heavy.insert d.fvarId
    let mut seeds := collectExprFVars (← instantiateMVars (← mvar.getType)) {}
    for d in lctx do
      if !d.isImplementationDetail && !heavy.contains d.fvarId then
        if (← isProp d.type) || d.binderInfo == .instImplicit || keepNames.contains d.userName then
          seeds := seeds.insert d.fvarId
    let keep := depClosure lctx seeds; let mut toClear : Array FVarId := #[]
    for d in lctx do
      if !d.isImplementationDetail && !keep.contains d.fvarId then toClear := toClear.push d.fvarId
    if toClear.isEmpty then return mvar else mvar.tryClearMany toClear

private def uintInfoTable : Array (Name × Nat × Name × Name × Name) :=
  #[(``UInt8, 8, ``UInt8.toNat, ``UInt8.toBitVec, ``UInt8.eq_of_toBitVec_eq),
    (``UInt16, 16, ``UInt16.toNat, ``UInt16.toBitVec, ``UInt16.eq_of_toBitVec_eq),
    (``UInt32, 32, ``UInt32.toNat, ``UInt32.toBitVec, ``UInt32.eq_of_toBitVec_eq),
    (``UInt64, 64, ``UInt64.toNat, ``UInt64.toBitVec, ``UInt64.eq_of_toBitVec_eq)]

partial def evalClosedBvLit? (e : Lean.Expr) (fuel : Nat := 16) (unfoldDefs : Bool := true) :
    MetaM (Option (Nat × Nat)) := do
  if fuel == 0 then return none
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.ofNat 2 then
    let some w ← Meta.getNatValue? (e.getArg! 0) | return none
    if w > 64 then return none
    return (← Meta.getNatValue? (e.getArg! 1)).map fun n => (w, n % 2 ^ w)
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let ty ← whnfR (e.getArg! 0)
    if ty.isAppOfArity ``BitVec 1 then
      let some w ← Meta.getNatValue? ty.appArg! | return none
      if w > 64 then return none
      return (← Meta.getNatValue? (e.getArg! 1)).map fun n => (w, n % 2 ^ w)
  for (tyNm, w, _, fnNm, _) in uintInfoTable do
    if e.isAppOfArity fnNm 1 then
      let u := e.appArg!.consumeMData
      if u.isAppOfArity ``OfNat.ofNat 3 then
        if (← whnfR (u.getArg! 0)).isConstOf tyNm then
          if let some n ← Meta.getNatValue? (u.getArg! 1) then return some (w, n % 2 ^ w)
      if u.isAppOfArity (tyNm ++ `ofNat) 1 then
        if let some n ← Meta.getNatValue? u.appArg! then return some (w, n % 2 ^ w)
  if e.isAppOfArity ``BitVec.allOnes 1 then
    let some w ← Meta.getNatValue? e.appArg! | return none
    return if w ≤ 64 then some (w, 2 ^ w - 1) else none
  if e.isAppOfArity ``Complement.complement 3 || e.isAppOfArity ``Neg.neg 3 then
    let some (w, v) ← evalClosedBvLit? (e.getArg! 2) (fuel - 1) unfoldDefs | return none
    return some (w, if e.isAppOfArity ``Neg.neg 3 then (2 ^ w - v) % 2 ^ w else (2 ^ w - 1) - v)
  let evalBin (op : Nat → Nat → Nat) : MetaM (Option (Nat × Nat)) := do
    let some (w1, v1) ← evalClosedBvLit? (e.getArg! 4) (fuel - 1) unfoldDefs | return none
    let some (w2, v2) ← evalClosedBvLit? (e.getArg! 5) (fuel - 1) unfoldDefs | return none
    return if w1 == w2 then some (w1, op v1 v2) else none
  if e.isAppOfArity ``HAnd.hAnd 6 then return ← evalBin (· &&& ·)
  if e.isAppOfArity ``HOr.hOr 6 then return ← evalBin (· ||| ·)
  if e.isAppOfArity ``HXor.hXor 6 then return ← evalBin (· ^^^ ·)
  if e.isAppOfArity ``HMod.hMod 6 then return ← evalBin fun a b => if b == 0 then a else a % b
  if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 || e.isAppOfArity ``HShiftRight.hShiftRight 6 then
    let some (w, v) ← evalClosedBvLit? (e.getArg! 4) (fuel - 1) unfoldDefs | return none
    let k? ← match ← Meta.getNatValue? (e.getArg! 5) with
      | some k => pure (some k)
      | none => pure ((← evalClosedBvLit? (e.getArg! 5) (fuel - 1) unfoldDefs).map (·.2))
    let some k := k? | return none
    -- Guard against Lean 4.38 `shiftLeft.threshold` (65536) in kernel `isDefEq`.
    if k > 256 then return none
    let res := if k ≥ w then 0 else if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
      (v <<< k) % 2 ^ w else v >>> k
    return some (w, res)
  if unfoldDefs then
    if let .const nm us := e then
      if !(← isIrreducible nm) then
        if let some (.defnInfo info) := (← getEnv).find? nm then
          if info.safety == .safe && info.levelParams.length == us.length then
            return ← evalClosedBvLit?
              (info.value.instantiateLevelParams info.levelParams us) (fuel - 1) true
    let e' ← whnfR e
    if e' != e then return ← evalClosedBvLit? e' (fuel - 1) true
  return none

def bitRuns (w v : Nat) : List (Nat × Nat) := Id.run do
  let mut runs : List (Nat × Nat) := []; let mut i : Nat := 0
  while i < w do
    if v.testBit i then
      let lo := i
      while i < w && v.testBit i do i := i + 1
      runs := runs ++ [(lo, i - lo)]
    else i := i + 1
  return runs

def bvLitGetLsbDSimprocCore (thms : BitCoreLemmas) (unfoldDefs : Bool := true) :
    Simp.Simproc := fun e => do
  if e.hasLooseBVars || !e.isAppOfArity ``BitVec.getLsbD 3 then return .continue
  let (wE, xE, jE) := (e.getArg! 0, e.getArg! 1, e.getArg! 2)
  let some w ← Meta.getNatValue? wE | return .continue
  unless w ≤ 64 do return .continue
  let some (wx, v) ← evalClosedBvLit? xE 16 unfoldDefs | return .continue
  unless wx == w do return .continue
  let runs := bitRuns w v; let tRefl := mkEqRefl (mkConst ``Bool.true)
  let mkBv (n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) wE (mkNatLit n)
  let mkDone (rhs prf : Lean.Expr) : Simp.Step := .done { expr := rhs, proof? := some prf }
  match runs with
  | [] =>
    unless ← withDefault (isDefEq xE (mkBv 0)) do return .continue
    return mkDone (mkConst ``Bool.false) (mkApp4 (mkConst thms.litZero) wE xE (← mkEqRefl xE) jE)
  | [(0, len)] =>
    if len == w then
      unless ← withDefault (isDefEq xE (mkApp (mkConst ``BitVec.allOnes) wE)) do return .continue
      return mkDone (← mkDecide (← mkAppM ``LT.lt #[jE, wE]))
        (mkApp4 (mkConst thms.litAllOnes) wE xE (← mkEqRefl xE) jE)
    let lenE := mkNatLit len
    unless ← withDefault (isDefEq xE (mkBv (2 ^ len - 1))) do return .continue
    return mkDone (← mkDecide (← mkAppM ``LT.lt #[jE, lenE]))
      (mkAppN (mkConst thms.litLow) #[wE, lenE, xE, ← mkEqRefl xE, ← tRefl, jE])
  | [(k, 1)] =>
    let kE := mkNatLit k
    unless ← withDefault (isDefEq xE (mkBv (2 ^ k))) do return .continue
    return mkDone (← mkDecide (← mkEq jE kE))
      (mkAppN (mkConst thms.litBit) #[wE, kE, xE, ← mkEqRefl xE, ← tRefl, jE])
  | [(lo, len)] =>
    let (loE, lenE) := (mkNatLit lo, mkNatLit len)
    unless ← withDefault (isDefEq xE (mkBv ((2 ^ len - 1) <<< lo))) do return .continue
    let hiE ← mkAppM ``HAdd.hAdd #[loE, lenE]
    let prop ← mkAppM ``And #[← mkAppM ``LE.le #[loE, jE], ← mkAppM ``LT.lt #[jE, hiE]]
    return mkDone (← mkDecide prop)
      (mkAppN (mkConst thms.litRange) #[wE, loE, lenE, xE, ← mkEqRefl xE, ← tRefl, jE])
  | (lo, len) :: _ =>
    if runs.length > 16 then return .continue
    let headVal := (2 ^ len - 1) <<< lo; let tailVal := v ^^^ headVal
    let (aNat, bNat) := (mkNatLit headVal, mkNatLit tailVal)
    let targetBv := mkApp2 (mkConst ``BitVec.ofNat) wE (← mkAppM ``HOr.hOr #[aNat, bNat])
    unless ← withDefault (isDefEq xE targetBv) do return .continue
    let rhs := mkApp2 (mkConst ``Bool.or)
      (mkApp3 (mkConst ``BitVec.getLsbD) wE (mkBv headVal) jE)
      (mkApp3 (mkConst ``BitVec.getLsbD) wE (mkBv tailVal) jE)
    let prf := mkAppN (mkConst thms.litOr) #[wE, aNat, bNat, xE, ← mkEqRefl xE, jE]
    return .visit { expr := rhs, proof? := some prf }

def unwrapEq? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let e := (← instantiateMVars e).consumeMData
  if let some r := e.eq? then return some r
  return (← whnfR e).consumeMData.eq?

def asBvToNat? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.toNat 2 then some (e.getArg! 0, e.getArg! 1)
  else uintInfoTable.findSome? fun (_, w, toNatFn, toBvFn, _) =>
    if e.isAppOfArity toNatFn 1 then some (mkNatLit w, mkApp (mkConst toBvFn) e.appArg!) else none

def uintEqOfToBitVec? (αR : Lean.Expr) : Option Name :=
  uintInfoTable.findSome? fun (tyNm, _, _, _, eqFn) =>
    if αR.isConstOf tyNm then some eqFn else none

def extractTwoPowExp? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity ``HPow.hPow 6 then
    if (← Meta.getNatValue? (e.getArg! 4)) == some 2 then return some (e.getArg! 5)
  return none

def evalNatOrBvToNat? (e : Lean.Expr) : MetaM (Option Nat) := do
  if let some n ← Meta.getNatValue? e then return some n
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.toNat 2 then return (← evalClosedBvLit? (e.getArg! 1)).map (·.2)
  return none
def tryExtractToNatBoundCore (thms : BitCoreLemmas) (hExpr ty : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let ty := ty.consumeMData
  let mkBnd (isLt : Bool) (lhs rhs hPrf : Lean.Expr) :
      MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
    let some (wE, xE) := asBvToNat? lhs | return none
    if isLt then
      if let some kE ← extractTwoPowExp? rhs then
        return some (xE, kE, mkApp4 (mkConst thms.bndLtPow) wE kE xE hPrf)
      if let some b ← evalNatOrBvToNat? rhs then
        if 0 < b && b ≤ 2 ^ 64 then
          let kE := mkNatLit (if b ≤ 1 then 0 else Nat.log2 (b - 1) + 1)
          return some (xE, kE, mkAppN (mkConst thms.bndLtBle)
            #[wE, rhs, kE, xE, hPrf, ← mkEqRefl (mkConst ``Bool.true)])
    else
      if let some lePowSub1 := thms.bndLePowSub1? then
        let rhsC := rhs.consumeMData
        if rhsC.isAppOfArity ``HSub.hSub 6 then
          if (← Meta.getNatValue? (rhsC.getArg! 5)) == some 1 then
            if let some kE ← extractTwoPowExp? (rhsC.getArg! 4) then
              return some (xE, kE, mkApp4 (mkConst lePowSub1) wE kE xE hPrf)
      if let some b ← evalNatOrBvToNat? rhs then
        if b < 2 ^ 64 then
          let kE := mkNatLit (if b == 0 then 0 else Nat.log2 b + 1)
          return some (xE, kE, mkAppN (mkConst thms.bndLeBle)
            #[wE, rhs, kE, xE, hPrf, ← mkEqRefl (mkConst ``Bool.true)])
    return none
  let bvCmp (isLt : Bool) (fn? : Option Name) (a b : Lean.Expr) := do
    let some fn := fn? | return none
    mkBnd isLt (← mkAppM ``BitVec.toNat #[a]) (← mkAppM ``BitVec.toNat #[b]) (← mkAppM fn #[hExpr])
  for (op, isLt, swap, bvFn?) in #[(``LT.lt, true, false, thms.toNatLt?),
      (``GT.gt, true, true, none), (``LE.le, false, false, thms.toNatLe?),
      (``GE.ge, false, true, none)] do
    if ty.isAppOfArity op 4 then
      let (α, a, b) := (ty.getArg! 0, ty.getArg! (if swap then 3 else 2),
        ty.getArg! (if swap then 2 else 3))
      if α.isConstOf ``Nat then return ← mkBnd isLt a b hExpr
      if !swap && (← whnfR α).isAppOfArity ``BitVec 1 then return ← bvCmp isLt bvFn? a b
  if let some (_, lhs, rhs) ← unwrapEq? ty then
    if rhs.consumeMData.isConstOf ``Bool.true then
      let lhs := lhs.consumeMData
      if lhs.isAppOfArity ``BitVec.ult 3 then
        return ← bvCmp true thms.toNatUlt? (lhs.getArg! 1) (lhs.getArg! 2)
      if lhs.isAppOfArity ``BitVec.ule 3 then
        return ← bvCmp false thms.toNatUle? (lhs.getArg! 1) (lhs.getArg! 2)
  return none

def injectBitHypsCore (thms : BitCoreLemmas) (pfx : String) (mvar : MVarId) :
    MetaM (MVarId × Array FVarId) :=
  mvar.withContext do
    let decls := (← getLCtx).decls.toArray.filterMap id
    let mut cur := mvar; let mut eqHyps : Array FVarId := #[]
    let mut seenBnd : Std.HashSet (Lean.Expr × Lean.Expr) := {}; let mut idx : Nat := 0
    for d in decls do
      if d.isImplementationDetail then continue
      let ty ← cur.withContext do instantiateMVars d.type
      let mut handled := false
      if let some (α, lhs, rhs) ← cur.withContext (unwrapEq? ty) then
        let αR ← cur.withContext do whnfR α
        if αR.isAppOfArity ``BitVec 1 && !(lhs.isFVar && rhs.isFVar) && lhs != rhs then
          let wE := αR.appArg!
          let bitEqTy ← cur.withContext do
            withLocalDeclD `_j (mkConst ``Nat) fun j => do
              mkForallFVars #[j] (← mkEq (mkApp3 (mkConst ``BitVec.getLsbD) wE lhs j)
                (mkApp3 (mkConst ``BitVec.getLsbD) wE rhs j))
          let bitEqPrf ← cur.withContext do
            withLocalDeclD `_j (mkConst ``Nat) fun j => do
              let f ← withLocalDeclD `_z α fun z =>
                mkLambdaFVars #[z] (mkApp3 (mkConst ``BitVec.getLsbD) wE z j)
              mkLambdaFVars #[j] (← mkCongrArg f d.toExpr)
          cur ← cur.assert (Name.mkSimple s!"{pfx}_eq_{idx}") bitEqTy bitEqPrf
          let (fid, cur') ← cur.intro1P
          cur := cur'; eqHyps := eqHyps.push fid; idx := idx + 1; handled := true
      if !handled then
        if let some (xE, kE, prf) ← cur.withContext (tryExtractToNatBoundCore thms d.toExpr ty) then
          if !seenBnd.contains (xE, kE) then
            seenBnd := seenBnd.insert (xE, kE)
            cur ← cur.assert (Name.mkSimple s!"{pfx}_bnd_{idx}")
              (← cur.withContext (inferType prf)) prf
            let (_, cur') ← cur.intro1P; cur := cur'; idx := idx + 1
    return (cur, eqHyps)

partial def collectMaskWitnessBits (w : Nat) (e : Lean.Expr)
    (acc : Array Nat) : MetaM (Array Nat) := do
  let e := e.consumeMData
  if let some (wx, v) ← evalClosedBvLit? e then
    if wx == w then
      let mut out := acc
      for (lo, len) in bitRuns w v do
        if lo < w && !out.contains lo then out := out.push lo
        if lo + len < w && !out.contains (lo + len) then out := out.push (lo + len)
      return out
  match e with
  | .app f a => collectMaskWitnessBits w a (← collectMaskWitnessBits w f acc)
  | _ => return acc

def assertNeWitnessBits (pfx : String) (g : MVarId) (hFid : FVarId) (αR : Lean.Expr) :
    MetaM (MVarId × Array FVarId) := do
  let mut cur := g; let mut extraHyps : Array FVarId := #[]
  let bvEq? ← cur.withContext do
    let hDecl ← hFid.getDecl
    let some (_, lhs, rhs) ← unwrapEq? hDecl.type | return none
    if αR.isAppOfArity ``BitVec 1 then return some (αR.appArg!, lhs, rhs, hDecl.toExpr)
    let some (w, fn) := uintInfoTable.findSome? fun (tyNm, w, _, fn, _) =>
      if αR.isConstOf tyNm then some (w, fn) else none | return none
    let f ← withLocalDeclD `_u αR fun u => mkLambdaFVars #[u] (mkApp (mkConst fn) u)
    return some (mkNatLit w, mkApp (mkConst fn) lhs, mkApp (mkConst fn) rhs,
      ← mkCongrArg f hDecl.toExpr)
  if let some (wE, lhsBv, rhsBv, prfEq) := bvEq? then
    if let some w ← Meta.getNatValue? wE then
      if w > 0 && w ≤ 64 then
        let mut bits ← cur.withContext (collectMaskWitnessBits w lhsBv #[0, w - 1])
        bits ← cur.withContext (collectMaskWitnessBits w rhsBv bits)
        for idx in [:bits.size] do
          let b := bits[idx]!
          if b < w then
            let prfBit ← cur.withContext do
              let f ← withLocalDeclD `_z (mkApp (mkConst ``BitVec) wE) fun z =>
                mkLambdaFVars #[z] (mkApp3 (mkConst ``BitVec.getLsbD) wE z (mkNatLit b))
              mkCongrArg f prfEq
            cur ← cur.assert (Name.mkSimple s!"{pfx}_ne_{idx}")
              (← cur.withContext (inferType prfBit)) prfBit
            let (bfid, cur') ← cur.intro1P; cur := cur'; extraHyps := extraHyps.push bfid
  return (cur, extraHyps)

/-- Shared bit-extensional goal preparation: reduces `UInt*` eq to `BitVec` eq, applies
`BitVec.eq_of_getLsbD_eq`, intros bit index + bound, and injects bit hyps. -/
def prepBitExtGoal (thms : BitCoreLemmas) (pfx : String) (g0 : MVarId) :
    MetaM (Option (MVarId × Array FVarId)) := do
  let mut g := g0
  if let some (α, _, _) ← g.withContext (unwrapEq? (← g.getType)) then
    if let some uEq := uintEqOfToBitVec? (← g.withContext (whnfR α)) then
      if let [g1] ← g.apply (mkConst uEq) then g := g1
  if let some (α, _, _) ← g.withContext (unwrapEq? (← g.getType)) then
    if (← g.withContext (whnfR α)).isAppOfArity ``BitVec 1 then
      let [gExt] ← g.apply (mkConst ``BitVec.eq_of_getLsbD_eq) | return none
      let (_, g1) ← gExt.intro1P; let (_, g2) ← g1.intro1P
      return some (← injectBitHypsCore thms pfx g2)
  return none

/-- Shared `BitVec`/`UInt*` disequality preparation: intros equality hyp, projects mask witness
bits, and injects bit hyps. -/
def prepBvNeGoal (thms : BitCoreLemmas) (pfx : String) (g : MVarId) :
    MetaM (Option (MVarId × Array FVarId)) := do
  let tgt := (← g.withContext (instantiateMVars (← g.getType))).consumeMData
  let nePair? ← g.withContext do
    if tgt.isAppOfArity ``Ne 3 then return some (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2)
    if let some inner := tgt.not? then return ← unwrapEq? inner
    return none
  let some (α, _, _) := nePair? | return none
  let αR ← g.withContext (whnfR α)
  unless αR.isAppOfArity ``BitVec 1 || (uintEqOfToBitVec? αR).isSome do return none
  let (hFid, g1) ← g.intro1P
  let (cur, extraHyps) ← assertNeWitnessBits pfx g1 hFid αR
  let (g2, eqHyps) ← injectBitHypsCore thms pfx cur
  return some (g2, eqHyps ++ extraHyps)

def bitGetLsbDCommonConsts : Array Name :=
  let uOps (u : Name) (casts : Array Name) : Array Name :=
    #[`toBitVec_and, `toBitVec_or, `toBitVec_xor, `toBitVec_not, `toBitVec_shiftLeft,
      `toBitVec_shiftRight, `toBitVec_zero, `toBitVec_one, `toBitVec_ofNat, `toBitVec_ofNat'
    ].map (u ++ ·) ++ casts.map (u ++ ·)
  #[``BitVec.zeroExtend_eq_setWidth, ``BitVec.truncate_eq_setWidth, ``BitVec.getLsbD_and,
    ``BitVec.getLsbD_or, ``BitVec.getLsbD_xor, ``BitVec.getLsbD_not, ``BitVec.getLsbD_shiftLeft,
    ``BitVec.getLsbD_ushiftRight, ``BitVec.getLsbD_sshiftRight, ``BitVec.shiftLeft_eq',
    ``BitVec.ushiftRight_eq', ``BitVec.sshiftRight_eq', ``BitVec.getLsbD_setWidth,
    ``BitVec.getLsbD_setWidth', ``BitVec.getLsbD_signExtend, ``BitVec.msb_eq_getLsbD_last,
    ``BitVec.getLsbD_extractLsb, ``BitVec.getLsbD_extractLsb', ``BitVec.getLsbD_append,
    ``BitVec.getLsbD_cast, ``BitVec.getLsbD_zero, ``BitVec.getLsbD_one, ``BitVec.getLsbD_allOnes,
    ``BitVec.getLsbD_ofNat, ``BitVec.getLsbD_ofBool, ``Nat.testBit_and, ``Nat.testBit_or,
    ``Nat.testBit_xor, ``Nat.testBit_shiftLeft, ``Nat.testBit_shiftRight,
    ``Nat.testBit_two_pow_sub_one, ``Nat.testBit_mod_two_pow, ``Nat.testBit_two_pow,
    ``Nat.zero_testBit, ``Int64.toBitVec_ofBitVec, ``Bool.and_true, ``Bool.true_and,
    ``Bool.and_false, ``Bool.false_and, ``Bool.or_true, ``Bool.true_or, ``Bool.or_false,
    ``Bool.false_or, ``Bool.not_true, ``Bool.not_false, ``Nat.add_zero, ``Nat.zero_add,
    ``Nat.sub_zero, ``Nat.mul_zero, ``Nat.zero_mul, ``Nat.sub_self, ``Nat.not_lt_zero,
    ``Nat.zero_le, ``decide_true, ``decide_false] ++
  uOps ``UInt8 #[`toBitVec_toUInt16, `toBitVec_toUInt32, `toBitVec_toUInt64] ++
  uOps ``UInt16 #[`toBitVec_toUInt8, `toBitVec_toUInt32, `toBitVec_toUInt64] ++
  uOps ``UInt32 #[`toBitVec_toUInt8, `toBitVec_toUInt16, `toBitVec_toUInt64] ++
  uOps ``UInt64 #[`toBitVec_toUInt8, `toBitVec_toUInt16, `toBitVec_toUInt32]

structure SimpKitEntry where
  key      : Name × Nat
  thms     : SimpTheorems
  simprocs : Simp.Simprocs
  deriving Nonempty

def getOrBuildSimpKit (ref : IO.Ref (Option SimpKitEntry))
    (constNames : Array Name) (simprocName : Name) (post : Bool) :
    MetaM (SimpTheorems × Simp.Simprocs) := do
  let env ← getEnv; let key := (env.header.mainModule, env.header.moduleNames.size)
  if let some e ← ref.get then if e.key == key then return (e.thms, e.simprocs)
  let mut thms : SimpTheorems := {}
  for c in constNames do thms ← thms.addConst c
  let simprocs ← ({} : Simp.Simprocs).add simprocName post
  let entry : SimpKitEntry := { key, thms, simprocs }
  ref.modifyGet fun
    | some e =>
      if e.key == key then ((e.thms, e.simprocs), some e) else ((thms, simprocs), some entry)
    | none => ((thms, simprocs), some entry)

def runSimpKitGoal (mvar : MVarId) (ref : IO.Ref (Option SimpKitEntry))
    (constNames : Array Name) (simprocName : Name) (post : Bool) (maxSteps : Nat)
    (hyps : Array FVarId) : MetaM (Option MVarId) :=
  mvar.withContext do
    let (thms, simprocs) ← getOrBuildSimpKit ref constNames simprocName post
    let ctx ← Simp.mkContext
      (config := { failIfUnchanged := false, zeta := true, zetaDelta := true, maxSteps })
      (simpTheorems := #[thms])
    let live ← hyps.filterM fun fid => return (← fid.findDecl?).isSome
    let (r?, _) ← simpGoal mvar ctx #[simprocs] (simplifyTarget := true) (fvarIdsToSimp := live)
    return r?.map (·.2)

def exprHasBitwiseOp (e : Lean.Expr) : Bool :=
  (e.find? fun
    | .const nm _ =>
      nm == ``HAnd.hAnd || nm == ``HOr.hOr || nm == ``HXor.hXor ||
      nm == ``Complement.complement || nm == ``HShiftLeft.hShiftLeft ||
      nm == ``HShiftRight.hShiftRight || nm == ``BitVec.extractLsb' ||
      nm == ``BitVec.extractLsb || nm == ``BitVec.append || nm == ``BitVec.getLsbD
    | _ => false).isSome

partial def introNonNeBinders (g : MVarId) : MetaM MVarId := do
  let ty := (← g.withContext (instantiateMVars (← g.getType))).consumeMData
  if ty.isAppOfArity ``Ne 3 || ty.not?.isSome then return g
  if ty.isForall || ty.isLet then return ← introNonNeBinders (← g.intro1P).2
  return g

partial def splitAndGoals (g : MVarId) : MetaM (List MVarId) := do
  let ty := (← g.withContext (instantiateMVars (← g.getType))).consumeMData
  if ty.isAppOfArity ``And 2 then
    if let [g1, g2] ← g.apply (mkConst ``And.intro) then
      return (← splitAndGoals g1) ++ (← splitAndGoals g2)
  return [g]

partial def matchLitOrHyp? (ty : Lean.Expr) (fuel : Nat := 4) : MetaM (Option (FVarId × Nat)) := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Or 2 then
    if fuel == 0 then return none
    let some (fid1, n1) ← matchLitOrHyp? (ty.getArg! 0) (fuel - 1) | return none
    let some (fid2, n2) ← matchLitOrHyp? (ty.getArg! 1) (fuel - 1) | return none
    return if fid1 == fid2 && n1 + n2 ≤ 4 then some (fid1, n1 + n2) else none
  let some (α, lhs, rhs) ← unwrapEq? ty | return none
  let αR ← whnfR α
  if !(αR.isAppOfArity ``BitVec 1 || αR.isConstOf ``Nat || (uintEqOfToBitVec? αR).isSome) then
    return none
  let l0 := lhs.consumeMData
  if !l0.isFVar then return none
  if αR.isAppOfArity ``BitVec 1 then
    if (← evalClosedBvLit? rhs).isSome then return some (l0.fvarId!, 1)
  else if (← Meta.getNatValue? rhs).isSome || rhs.isAppOfArity ``OfNat.ofNat 3 then
    return some (l0.fvarId!, 1)
  return none

partial def splitFiniteLitOrs (g : MVarId) (depth : Nat := 3) : MetaM (List MVarId) := do
  if depth == 0 then return [g]
  let cand? ← g.withContext do
    let tgtFVars := collectExprFVars (← instantiateMVars (← g.getType)) {}
    for d in (← getLCtx) do
      if d.isImplementationDetail || d.isAuxDecl then continue
      let ty ← instantiateMVars d.type
      if ty.consumeMData.isAppOfArity ``Or 2 then
        if let some (xfid, _) ← matchLitOrHyp? ty then
          if tgtFVars.contains xfid then return some d.fvarId
    return none
  let some orFid := cand? | return [g]
  let mut out : List MVarId := []
  for sg in ← g.cases orFid do
    let mut cur := sg.mvarId
    if sg.fields.size == 1 && sg.fields[0]!.isFVar then
      cur ← try subst cur sg.fields[0]!.fvarId! catch _ => pure cur
    out := out ++ (← splitFiniteLitOrs cur (depth - 1))
  return out

end

end LeanQbe.T.BvBitCore
