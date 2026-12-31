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
public import LeanQbe.T.Logic.FrameCalc.MetaUtil

/-!
# Shared Bit-Extensional & Spatial-Pruning Core (`LeanQbe.T.Logic.BvBitCoreTactics`)

Shared `meta`-only (`0` umbrella `Lean` import, `0/18` firewall) core used by `BvBitsTactics`,
`C0GrindTactics`, and `FrameCalc.WnfTacticsCore` (Tier-3 bitwise closure).
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T.BvBitCore

meta section

open Lean Meta
open FC.MetaUtil (MFast runMFast catchMFast withMVarCtx withMVarCtxMFast instMFast instExpr
  mvarTypeMFast errMeta arrFold arrAny arrFoldMeta arrFoldMFast foldLCtxMFast)

/-! ## Compact Monad Collapse (`MFast`) & Structural Combinators -/

private abbrev BvM := MFast
private abbrev withMEnv := @runMFast
private abbrev catchMeta := @catchMFast
private abbrev withMVarCtxB := @withMVarCtxMFast
private abbrev instExprB := @instMFast
private abbrev instExprMeta := @instExpr
private abbrev mvarTypeB := @mvarTypeMFast
private abbrev arrFoldB := @arrFoldMFast
private abbrev foldLCtxB := @foldLCtxMFast

@[noinline] private def getNatValB (e : Lean.Expr) : BvM (Option Nat) :=
  catchMeta none (Meta.getNatValue? e)

@[noinline] private def whnfRB (e : Lean.Expr) : BvM Lean.Expr :=
  catchMeta e (whnfR e)

@[noinline] private def isDefEqDefaultB (a b : Lean.Expr) : BvM Bool :=
  catchMeta false (withDefault (isDefEq a b))

@[noinline] private def mkEqReflB (e : Lean.Expr) : BvM Lean.Expr :=
  catchMeta default (mkEqRefl e)

@[noinline] private def mkDecideB (p : Lean.Expr) : BvM Lean.Expr :=
  catchMeta default (mkDecide p)

public meta structure BitCoreLemmas where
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

public meta def c0GrindCoreLemmas : BitCoreLemmas :=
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

@[noinline] private def isHeavyLqbeTStr (s : String) : Bool :=
  s == "cell" || s == "cell64" || s == "array" || s == "array64" || s == "bytes" ||
  s == "region" || s == "loadVal" || s == "storeMem" || s == "storeOk" || s == "wp" ||
  s == "Closed" || s == "Op" || s == "Expr" || s == "Blocks" || s == "Func" || s == "Fn" ||
  s == "Module" || s == "Env" || s == "SegCert" || s == "Spec" || s == "Post" ||
  s == "XPost" || s == "Cont" || s == "TableImpl" || s == "SpecEntry"

public meta def isHeavySpatialOrAstConst (nm : Name) : Bool :=
  match nm with
  | .str .anonymous "Mem" => true
  | .str (.str .anonymous "Std") "ExtHashMap" => true
  | .str (.str (.str .anonymous "Std") "ExtHashMap") s =>
    s == "sep" || s == "emp" || s == "union" || s == "inter"
  | .str (.str .anonymous "List") "At" => true
  | .str (.str (.str .anonymous "LeanQbe") "T") s => isHeavyLqbeTStr s
  | .str (.str (.str (.str .anonymous "LeanQbe") "T") p) s =>
    (p == "Func" && (s == "wp" || s == "spec")) ||
    (p == "Op" && s == "wp") ||
    (p == "Env" && (s == "ofTable" || s == "Has" || s == "Sat")) ||
    (p == "SpecEntry" && s == "Impl") ||
    p == "SepTree" || p == "SlabChain" || p == "SlabSeg"
  | _ =>
    (`LeanQbe.T.SepTree).isPrefixOf nm || (`LeanQbe.T.SlabChain).isPrefixOf nm ||
    (`LeanQbe.T.SlabSeg).isPrefixOf nm || (`LeanQbe.T.Frontend.C0).isPrefixOf nm

public meta def exprHasHeavy (extra : Name → Bool) (heavy : FVarIdSet) (e : Lean.Expr) : Bool :=
  (e.find? fun
    | .const nm _ => isHeavySpatialOrAstConst nm || extra nm
    | .fvar fid => heavy.contains fid
    | _ => false).isSome

private def collectExprFVarsGo : Lean.Expr → FVarIdSet → FVarIdSet
  | .fvar fid, acc => acc.insert fid
  | .app f a, acc =>
    let acc1 := if f.hasFVar then collectExprFVarsGo f acc else acc
    if a.hasFVar then collectExprFVarsGo a acc1 else acc1
  | .lam _ f a _, acc | .forallE _ f a _, acc =>
    let acc1 := if f.hasFVar then collectExprFVarsGo f acc else acc
    if a.hasFVar then collectExprFVarsGo a acc1 else acc1
  | .letE _ t v b _, acc =>
    let acc1 := if t.hasFVar then collectExprFVarsGo t acc else acc
    let acc2 := if v.hasFVar then collectExprFVarsGo v acc1 else acc1
    if b.hasFVar then collectExprFVarsGo b acc2 else acc2
  | .mdata _ b, acc | .proj _ _ b, acc =>
    if b.hasFVar then collectExprFVarsGo b acc else acc
  | _, acc => acc

public meta def collectExprFVars (e : Lean.Expr) (acc : FVarIdSet) : FVarIdSet :=
  if e.hasFVar then collectExprFVarsGo e acc else acc

private def exprMentionsAnyFVarGo (fvars : FVarIdSet) : Lean.Expr → Bool
  | .fvar fid => fvars.contains fid
  | .app f a | .lam _ f a _ | .forallE _ f a _ =>
    (f.hasFVar && exprMentionsAnyFVarGo fvars f) || (a.hasFVar && exprMentionsAnyFVarGo fvars a)
  | .letE _ t v b _ =>
    (t.hasFVar && exprMentionsAnyFVarGo fvars t) ||
    (v.hasFVar && exprMentionsAnyFVarGo fvars v) ||
    (b.hasFVar && exprMentionsAnyFVarGo fvars b)
  | .mdata _ b | .proj _ _ b => b.hasFVar && exprMentionsAnyFVarGo fvars b
  | _ => false

public meta def exprMentionsAnyFVar (e : Lean.Expr) (fvars : FVarIdSet) : Bool :=
  e.hasFVar && exprMentionsAnyFVarGo fvars e

private def depClosureGo (lctx : LocalContext) (closed : FVarIdSet) (stack : Array FVarId) :
    Nat → FVarIdSet
  | 0 => closed
  | rem + 1 =>
    match stack.back? with
    | none => closed
    | some fid =>
      let stack1 := stack.pop
      match lctx.find? fid with
      | none => depClosureGo lctx closed stack1 rem
      | some d =>
        let s0 := match d.value? with | some v => collectExprFVars v {} | none => {}
        let s1 := collectExprFVars d.type s0
        let (closed', stack') := s1.foldl (init := (closed, stack1)) fun (cl, st) f =>
          if cl.contains f then (cl, st) else (cl.insert f, st.push f)
        depClosureGo lctx closed' stack' rem

public meta def depClosure (lctx : LocalContext) (seeds : FVarIdSet) : FVarIdSet :=
  depClosureGo lctx seeds seeds.toArray (lctx.decls.size + seeds.size + 1)

public meta def isPrimitiveHead (e : Lean.Expr) : Bool :=
  match e.consumeMData.getAppFn with
  | .const nm _ =>
    nm == ``Nat || nm == ``Int || nm == ``Bool || nm == ``BitVec || nm == ``Eq || nm == ``LE.le ||
    nm == ``LT.lt || nm == ``Ne || nm == ``And || nm == ``Or || nm == ``Not || nm == ``Iff
  | _ => false

public meta def pruneHeavyGoalCore (mvar : MVarId) (extra : Name → Bool := fun _ => false)
    (keepNames : NameSet := {}) (checkWhnfR : Bool := true) : MetaM MVarId :=
  withMVarCtx mvar <| withMEnv fun ev => do
    let lctx := ev.mCtx.lctx
    let heavy ← foldLCtxB false lctx ({} : FVarIdSet) (fun heavy d => do
      let ty ← instExprB d.type
      let isH0 := exprHasHeavy extra heavy ty
      let isH1 ← if !isH0 && checkWhnfR && !isPrimitiveHead ty then
          pure (exprHasHeavy extra heavy (← whnfRB ty))
        else pure isH0
      let isH2 ← if !isH1 then
          match d.value? with
          | some v => pure (exprHasHeavy extra heavy (← instExprB v))
          | none => pure false
        else pure true
      return if isH2 then heavy.insert d.fvarId else heavy) ev
    let tgt ← mvarTypeB mvar ev
    let seeds0 := collectExprFVars tgt {}
    let seeds ← foldLCtxB false lctx seeds0 (fun seeds d => do
      if heavy.contains d.fvarId then return seeds
      let keepIt ← if d.binderInfo == .instImplicit || keepNames.contains d.userName then
          pure true
        else catchMeta false (isProp d.type)
      return if keepIt then seeds.insert d.fvarId else seeds) ev
    let keep := depClosure lctx seeds
    let toClear ← foldLCtxB false lctx (#[] : Array FVarId) (fun acc d =>
      return if keep.contains d.fvarId then acc else acc.push d.fvarId) ev
    if toClear.isEmpty then return mvar
    catchMeta mvar (mvar.tryClearMany toClear) ev

private def matchUintInfo? (nm : Name) : Option (Nat × Name) :=
  if nm == ``UInt8.toBitVec then some (8, ``UInt8)
  else if nm == ``UInt16.toBitVec then some (16, ``UInt16)
  else if nm == ``UInt32.toBitVec then some (32, ``UInt32)
  else if nm == ``UInt64.toBitVec then some (64, ``UInt64)
  else none

private def evalClosedBvLitB (e : Lean.Expr) (unfoldDefs : Bool) :
    Nat → BvM (Option (Nat × Nat))
  | 0 => return none
  | fuel + 1 => fun ev => do
    if (← ev.errRef.get).isSome then return none
    let e := e.consumeMData
    if e.isAppOfArity ``BitVec.ofNat 2 then
      let some w ← getNatValB (e.getArg! 0) ev | return none
      if w > 64 then return none
      return (← getNatValB (e.getArg! 1) ev).map fun n => (w, n % 2 ^ w)
    if e.isAppOfArity ``OfNat.ofNat 3 then
      let ty ← whnfRB (e.getArg! 0) ev
      if ty.isAppOfArity ``BitVec 1 then
        let some w ← getNatValB ty.appArg! ev | return none
        if w > 64 then return none
        return (← getNatValB (e.getArg! 1) ev).map fun n => (w, n % 2 ^ w)
    if e.isApp then
      if let .const fnNm _ := e.appFn! then
        if let some (w, tyNm) := matchUintInfo? fnNm then
          let u := e.appArg!.consumeMData
          if u.isAppOfArity ``OfNat.ofNat 3 then
            if (← whnfRB (u.getArg! 0) ev).isConstOf tyNm then
              if let some n ← getNatValB (u.getArg! 1) ev then return some (w, n % 2 ^ w)
          if u.isAppOfArity (tyNm ++ `ofNat) 1 then
            if let some n ← getNatValB u.appArg! ev then return some (w, n % 2 ^ w)
    if e.isAppOfArity ``BitVec.allOnes 1 then
      let some w ← getNatValB e.appArg! ev | return none
      return if w ≤ 64 then some (w, 2 ^ w - 1) else none
    let isNeg := e.isAppOfArity ``Neg.neg 3
    if isNeg || e.isAppOfArity ``Complement.complement 3 then
      let some (w, v) ← evalClosedBvLitB (e.getArg! 2) unfoldDefs fuel ev | return none
      return some (w, if isNeg then (2 ^ w - v) % 2 ^ w else (2 ^ w - 1) - v)
    let binKind : UInt8 :=
      if e.isAppOfArity ``HAnd.hAnd 6 then 1
      else if e.isAppOfArity ``HOr.hOr 6 then 2
      else if e.isAppOfArity ``HXor.hXor 6 then 3
      else if e.isAppOfArity ``HMod.hMod 6 then 4
      else 0
    if binKind != 0 then
      let some (w1, v1) ← evalClosedBvLitB (e.getArg! 4) unfoldDefs fuel ev | return none
      let some (w2, v2) ← evalClosedBvLitB (e.getArg! 5) unfoldDefs fuel ev | return none
      if w1 != w2 then return none
      let res :=
        if binKind == 1 then v1 &&& v2
        else if binKind == 2 then v1 ||| v2
        else if binKind == 3 then v1 ^^^ v2
        else if v2 == 0 then v1 else v1 % v2
      return some (w1, res)
    let isShl := e.isAppOfArity ``HShiftLeft.hShiftLeft 6
    if isShl || e.isAppOfArity ``HShiftRight.hShiftRight 6 then
      let some (w, v) ← evalClosedBvLitB (e.getArg! 4) unfoldDefs fuel ev | return none
      let k? ← match ← getNatValB (e.getArg! 5) ev with
        | some k => pure (some k)
        | none => pure ((← evalClosedBvLitB (e.getArg! 5) unfoldDefs fuel ev).map (·.2))
      let some k := k? | return none
      if k > 256 then return none
      let res := if k ≥ w then 0 else if isShl then (v <<< k) % 2 ^ w else v >>> k
      return some (w, res)
    if unfoldDefs then
      if let .const nm us := e then
        let env := (← ev.cSt.get).env
        if !(← catchMeta true (isIrreducible nm) ev) then
          if let some (.defnInfo info) := env.find? nm then
            if info.safety == .safe && info.levelParams.length == us.length then
              return ← evalClosedBvLitB
                (info.value.instantiateLevelParams info.levelParams us) true fuel ev
      let e' ← whnfRB e ev
      if e' != e then return ← evalClosedBvLitB e' true fuel ev
    return none

public meta def evalClosedBvLit? (e : Lean.Expr) (fuel : Nat := 16) (unfoldDefs : Bool := true) :
    MetaM (Option (Nat × Nat)) :=
  withMEnv (evalClosedBvLitB e unfoldDefs fuel)

private def bitRunsScan (w v i : Nat) : Nat → Nat
  | 0 => i
  | r + 1 => if i < w && v.testBit i then bitRunsScan w v (i + 1) r else i

private def bitRunsGo (w v i : Nat) (acc : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => acc.reverse
  | r + 1 =>
    if i ≥ w then acc.reverse
    else if v.testBit i then
      let j := bitRunsScan w v i (w - i)
      bitRunsGo w v j ((i, j - i) :: acc) r
    else bitRunsGo w v (i + 1) acc r

public meta def bitRuns (w v : Nat) : List (Nat × Nat) :=
  bitRunsGo w v 0 [] w

@[noinline] private def mkAppM2B (n : Name) (a b : Lean.Expr) : BvM Lean.Expr :=
  catchMeta default (mkAppM n #[a, b])

@[noinline] private def bvLitGetLsbDB (thms : BitCoreLemmas) (unfoldDefs : Bool)
    (e : Lean.Expr) : BvM Simp.Step := do
  if e.hasLooseBVars || !e.isAppOfArity ``BitVec.getLsbD 3 then return .continue
  let (wE, xE, jE) := (e.getArg! 0, e.getArg! 1, e.getArg! 2)
  let some w ← getNatValB wE | return .continue
  if !(w ≤ 64) then return .continue
  let some (wx, v) ← evalClosedBvLitB xE unfoldDefs 16 | return .continue
  if wx != w then return .continue
  let runs := bitRuns w v
  let mkBv (n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) wE (mkNatLit n)
  let mkDone (rhs prf : Lean.Expr) : Simp.Step := .done { expr := rhs, proof? := some prf }
  match runs with
  | [] =>
    if !(← isDefEqDefaultB xE (mkBv 0)) then return .continue
    return mkDone (mkConst ``Bool.false)
      (mkApp4 (mkConst thms.litZero) wE xE (← mkEqReflB xE) jE)
  | [(0, len)] =>
    if len == w then
      if !(← isDefEqDefaultB xE (mkApp (mkConst ``BitVec.allOnes) wE)) then return .continue
      let rhs ← mkDecideB (← mkAppM2B ``LT.lt jE wE)
      return mkDone rhs (mkApp4 (mkConst thms.litAllOnes) wE xE (← mkEqReflB xE) jE)
    let lenE := mkNatLit len
    if !(← isDefEqDefaultB xE (mkBv (2 ^ len - 1))) then return .continue
    let rhs ← mkDecideB (← mkAppM2B ``LT.lt jE lenE)
    let tRefl ← mkEqReflB (mkConst ``Bool.true)
    return mkDone rhs (mkAppN (mkConst thms.litLow) #[wE, lenE, xE, ← mkEqReflB xE, tRefl, jE])
  | [(k, 1)] =>
    let kE := mkNatLit k
    if !(← isDefEqDefaultB xE (mkBv (2 ^ k))) then return .continue
    let rhs ← mkDecideB (← catchMeta default (mkEq jE kE))
    let tRefl ← mkEqReflB (mkConst ``Bool.true)
    return mkDone rhs (mkAppN (mkConst thms.litBit) #[wE, kE, xE, ← mkEqReflB xE, tRefl, jE])
  | [(lo, len)] =>
    let (loE, lenE) := (mkNatLit lo, mkNatLit len)
    if !(← isDefEqDefaultB xE (mkBv ((2 ^ len - 1) <<< lo))) then return .continue
    let hiE ← mkAppM2B ``HAdd.hAdd loE lenE
    let prop ← mkAppM2B ``And (← mkAppM2B ``LE.le loE jE) (← mkAppM2B ``LT.lt jE hiE)
    let rhs ← mkDecideB prop
    let tRefl ← mkEqReflB (mkConst ``Bool.true)
    return mkDone rhs
      (mkAppN (mkConst thms.litRange) #[wE, loE, lenE, xE, ← mkEqReflB xE, tRefl, jE])
  | (lo, len) :: _ =>
    if runs.length > 16 then return .continue
    let headVal := (2 ^ len - 1) <<< lo
    let tailVal := v ^^^ headVal
    let (aNat, bNat) := (mkNatLit headVal, mkNatLit tailVal)
    let targetBv := mkApp2 (mkConst ``BitVec.ofNat) wE (← mkAppM2B ``HOr.hOr aNat bNat)
    if !(← isDefEqDefaultB xE targetBv) then return .continue
    let rhs := mkApp2 (mkConst ``Bool.or)
      (mkApp3 (mkConst ``BitVec.getLsbD) wE (mkBv headVal) jE)
      (mkApp3 (mkConst ``BitVec.getLsbD) wE (mkBv tailVal) jE)
    let prf := mkAppN (mkConst thms.litOr) #[wE, aNat, bNat, xE, ← mkEqReflB xE, jE]
    return .visit { expr := rhs, proof? := some prf }

public meta def bvLitGetLsbDSimprocCore (thms : BitCoreLemmas) (unfoldDefs : Bool := true) :
    Simp.Simproc := fun e =>
  withMEnv (bvLitGetLsbDB thms unfoldDefs e)

private def unwrapEqB (e : Lean.Expr) : BvM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let e := (← instExprB e).consumeMData
  if let some r := e.eq? then return some r
  return (← whnfRB e).consumeMData.eq?

public meta def unwrapEq? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) :=
  withMEnv (unwrapEqB e)

public meta def asBvToNat? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.toNat 2 then some (e.getArg! 0, e.getArg! 1)
  else if e.isApp then
    match e.appFn! with
    | .const fn _ =>
      let hit? :=
        if fn == ``UInt8.toNat then some (8, ``UInt8.toBitVec)
        else if fn == ``UInt16.toNat then some (16, ``UInt16.toBitVec)
        else if fn == ``UInt32.toNat then some (32, ``UInt32.toBitVec)
        else if fn == ``UInt64.toNat then some (64, ``UInt64.toBitVec)
        else none
      hit?.map fun (w, toBv) => (mkNatLit w, mkApp (mkConst toBv) e.appArg!)
    | _ => none
  else none

public meta def uintEqOfToBitVec? (αR : Lean.Expr) : Option Name :=
  match αR with
  | .const nm _ =>
    if nm == ``UInt8 then some ``UInt8.eq_of_toBitVec_eq
    else if nm == ``UInt16 then some ``UInt16.eq_of_toBitVec_eq
    else if nm == ``UInt32 then some ``UInt32.eq_of_toBitVec_eq
    else if nm == ``UInt64 then some ``UInt64.eq_of_toBitVec_eq
    else none
  | _ => none

public meta def extractTwoPowExp? (e : Lean.Expr) : MetaM (Option Lean.Expr) :=
  withMEnv do
    let e := e.consumeMData
    if e.isAppOfArity ``HPow.hPow 6 then
      if (← getNatValB (e.getArg! 4)) == some 2 then return some (e.getArg! 5)
    return none

public meta def evalNatOrBvToNat? (e : Lean.Expr) : MetaM (Option Nat) :=
  withMEnv do
    if let some n ← getNatValB e then return some n
    let e := e.consumeMData
    if e.isAppOfArity ``BitVec.toNat 2 then
      return (← evalClosedBvLitB (e.getArg! 1) true 16).map (·.2)
    return none

private def mkBoundFromNatB (thms : BitCoreLemmas) (isLt : Bool) (lhs rhs hPrf : Lean.Expr) :
    BvM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let some (wE, xE) := asBvToNat? lhs | return none
  if isLt then
    if let some kE ← catchMeta none (extractTwoPowExp? rhs) then
      return some (xE, kE, mkApp4 (mkConst thms.bndLtPow) wE kE xE hPrf)
    if let some b ← catchMeta none (evalNatOrBvToNat? rhs) then
      if 0 < b && b ≤ 2 ^ 64 then
        let kE := mkNatLit (if b ≤ 1 then 0 else Nat.log2 (b - 1) + 1)
        let tRefl ← mkEqReflB (mkConst ``Bool.true)
        return some (xE, kE, mkAppN (mkConst thms.bndLtBle) #[wE, rhs, kE, xE, hPrf, tRefl])
  else
    if let some lePowSub1 := thms.bndLePowSub1? then
      let rhsC := rhs.consumeMData
      if rhsC.isAppOfArity ``HSub.hSub 6 then
        if (← getNatValB (rhsC.getArg! 5)) == some 1 then
          if let some kE ← catchMeta none (extractTwoPowExp? (rhsC.getArg! 4)) then
            return some (xE, kE, mkApp4 (mkConst lePowSub1) wE kE xE hPrf)
    if let some b ← catchMeta none (evalNatOrBvToNat? rhs) then
      if b < 2 ^ 64 then
        let kE := mkNatLit (if b == 0 then 0 else Nat.log2 b + 1)
        let tRefl ← mkEqReflB (mkConst ``Bool.true)
        return some (xE, kE, mkAppN (mkConst thms.bndLeBle) #[wE, rhs, kE, xE, hPrf, tRefl])
  return none

private def bvCmpBoundB (thms : BitCoreLemmas) (hExpr : Lean.Expr) (isLt : Bool)
    (fn? : Option Name) (a b : Lean.Expr) : BvM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let some fn := fn? | return none
  let aNat ← catchMeta default (mkAppM ``BitVec.toNat #[a])
  let bNat ← catchMeta default (mkAppM ``BitVec.toNat #[b])
  let hNat ← catchMeta default (mkAppM fn #[hExpr])
  mkBoundFromNatB thms isLt aNat bNat hNat

private def tryExtractToNatBoundB (thms : BitCoreLemmas) (hExpr ty : Lean.Expr) :
    BvM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let ty := ty.consumeMData
  if ty.getAppNumArgs == 4 then
    if let .const op _ := ty.getAppFn then
      let hit? : Option (Bool × Bool × Option Name) :=
        if op == ``LT.lt then some (true, false, thms.toNatLt?)
        else if op == ``GT.gt then some (true, true, none)
        else if op == ``LE.le then some (false, false, thms.toNatLe?)
        else if op == ``GE.ge then some (false, true, none)
        else none
      if let some (isLt, swap, bvFn?) := hit? then
        let α := ty.getArg! 0
        let a := ty.getArg! (if swap then 3 else 2)
        let b := ty.getArg! (if swap then 2 else 3)
        if α.isConstOf ``Nat then return ← mkBoundFromNatB thms isLt a b hExpr
        if !swap && (← whnfRB α).isAppOfArity ``BitVec 1 then
          return ← bvCmpBoundB thms hExpr isLt bvFn? a b
  if let some (_, lhs, rhs) ← unwrapEqB ty then
    if rhs.consumeMData.isConstOf ``Bool.true then
      let lhs := lhs.consumeMData
      if lhs.isAppOfArity ``BitVec.ult 3 then
        return ← bvCmpBoundB thms hExpr true thms.toNatUlt? (lhs.getArg! 1) (lhs.getArg! 2)
      if lhs.isAppOfArity ``BitVec.ule 3 then
        return ← bvCmpBoundB thms hExpr false thms.toNatUle? (lhs.getArg! 1) (lhs.getArg! 2)
  return none

public meta def tryExtractToNatBoundCore (thms : BitCoreLemmas) (hExpr ty : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) :=
  withMEnv (tryExtractToNatBoundB thms hExpr ty)

@[noinline] private def mkBitEqAssertMeta (pfx : String) (idx : Nat) (cur : MVarId)
    (α wE lhs rhs dExpr : Lean.Expr) : MetaM (FVarId × MVarId) := do
  let (bitEqTy, bitEqPrf) ← withMVarCtx cur do
    let ty ← withLocalDeclD `_j (mkConst ``Nat) fun j => do
      mkForallFVars #[j] (← mkEq (mkApp3 (mkConst ``BitVec.getLsbD) wE lhs j)
        (mkApp3 (mkConst ``BitVec.getLsbD) wE rhs j))
    let prf ← withLocalDeclD `_j (mkConst ``Nat) fun j => do
      let f ← withLocalDeclD `_z α fun z =>
        mkLambdaFVars #[z] (mkApp3 (mkConst ``BitVec.getLsbD) wE z j)
      mkLambdaFVars #[j] (← mkCongrArg f dExpr)
    pure (ty, prf)
  let cur1 ← cur.assert (Name.mkSimple s!"{pfx}_eq_{idx}") bitEqTy bitEqPrf
  cur1.intro1P

@[noinline] private def assertInferIntroMeta (nm : Name) (cur : MVarId) (prf : Lean.Expr) :
    MetaM (FVarId × MVarId) := do
  let ty ← withMVarCtx cur (inferType prf)
  let cur1 ← cur.assert nm ty prf
  cur1.intro1P

public meta def injectBitHypsCore (thms : BitCoreLemmas) (pfx : String) (mvar : MVarId) :
    MetaM (MVarId × Array FVarId) :=
  withMVarCtx mvar <| withMEnv fun ev => do
    let lctx := ev.mCtx.lctx
    let init : MVarId × Array FVarId × Array (Lean.Expr × Lean.Expr) × Nat := (mvar, #[], #[], 0)
    let (cur, eqHyps, _, _) ← foldLCtxB false lctx init (fun (cur, eqHyps, seenBnd, idx) d => do
      let ty ← withMVarCtxB cur d.type (instExprMeta d.type)
      let eqInfo? ← withMVarCtxB cur none do
        if let some (α, lhs, rhs) ← unwrapEq? ty then
          let αR ← whnfR α
          if αR.isAppOfArity ``BitVec 1 && !(lhs.isFVar && rhs.isFVar) && lhs != rhs then
            return some (α, αR.appArg!, lhs, rhs)
        return none
      if let some (α, wE, lhs, rhs) := eqInfo? then
        let (fid, cur') ← catchMeta (default, cur)
          (mkBitEqAssertMeta pfx idx cur α wE lhs rhs d.toExpr)
        return (cur', eqHyps.push fid, seenBnd, idx + 1)
      let bnd? ← withMVarCtxB cur none (tryExtractToNatBoundCore thms d.toExpr ty)
      if let some (xE, kE, prf) := bnd? then
        if !arrAny seenBnd fun p => p.1 == xE && p.2 == kE then
          let (_, cur') ← catchMeta (default, cur)
            (assertInferIntroMeta (Name.mkSimple s!"{pfx}_bnd_{idx}") cur prf)
          return (cur', eqHyps, seenBnd.push (xE, kE), idx + 1)
      return (cur, eqHyps, seenBnd, idx)) ev
    return (cur, eqHyps)

private def pushUniqueNat (acc : Array Nat) (x : Nat) : Array Nat :=
  if arrAny acc (· == x) then acc else acc.push x

private def addBitRunWitnesses (w : Nat) : List (Nat × Nat) → Array Nat → Array Nat
  | [], out => out
  | (lo, len) :: rest, out =>
    let out1 := if lo < w then pushUniqueNat out lo else out
    let out2 := if lo + len < w then pushUniqueNat out1 (lo + len) else out1
    addBitRunWitnesses w rest out2

private def collectMaskWitnessBitsGo (w : Nat) :
    Lean.Expr → Array Nat → BvM (Array Nat)
  | .mdata _ e, acc => collectMaskWitnessBitsGo w e acc
  | e, acc => do
    if let some (wx, v) ← evalClosedBvLitB e true 16 then
      if wx == w then return addBitRunWitnesses w (bitRuns w v) acc
    match e with
    | .app f a =>
      let acc1 ← collectMaskWitnessBitsGo w f acc
      collectMaskWitnessBitsGo w a acc1
    | _ => return acc

public meta def collectMaskWitnessBits (w : Nat) (e : Lean.Expr)
    (acc : Array Nat) : MetaM (Array Nat) :=
  withMEnv (collectMaskWitnessBitsGo w e acc)

@[noinline] private def extractBvEqForNeMeta (g : MVarId) (hFid : FVarId) (αR : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr)) :=
  withMVarCtx g do
    let hDecl ← hFid.getDecl
    let some (_, lhs, rhs) ← unwrapEq? hDecl.type | return none
    if αR.isAppOfArity ``BitVec 1 then return some (αR.appArg!, lhs, rhs, hDecl.toExpr)
    let hit? : Option (Nat × Name) :=
      match αR with
      | .const nm _ =>
        if nm == ``UInt8 then some (8, ``UInt8.toBitVec)
        else if nm == ``UInt16 then some (16, ``UInt16.toBitVec)
        else if nm == ``UInt32 then some (32, ``UInt32.toBitVec)
        else if nm == ``UInt64 then some (64, ``UInt64.toBitVec)
        else none
      | _ => none
    let some (w, fn) := hit? | return none
    let f ← withLocalDeclD `_u αR fun u => mkLambdaFVars #[u] (mkApp (mkConst fn) u)
    return some (mkNatLit w, mkApp (mkConst fn) lhs, mkApp (mkConst fn) rhs,
      ← mkCongrArg f hDecl.toExpr)

@[noinline] private def assertOneWitnessBitMeta (pfx : String) (idx : Nat) (cur : MVarId)
    (wE prfEq : Lean.Expr) (b : Nat) : MetaM (FVarId × MVarId) := do
  let prfBit ← withMVarCtx cur do
    let f ← withLocalDeclD `_z (mkApp (mkConst ``BitVec) wE) fun z =>
      mkLambdaFVars #[z] (mkApp3 (mkConst ``BitVec.getLsbD) wE z (mkNatLit b))
    mkCongrArg f prfEq
  assertInferIntroMeta (Name.mkSimple s!"{pfx}_ne_{idx}") cur prfBit

public meta def assertNeWitnessBits (pfx : String) (g : MVarId) (hFid : FVarId) (αR : Lean.Expr) :
    MetaM (MVarId × Array FVarId) :=
  withMEnv do
    let some (wE, lhsBv, rhsBv, prfEq) ← catchMeta none (extractBvEqForNeMeta g hFid αR)
      | return (g, #[])
    let some w ← getNatValB wE | return (g, #[])
    if !(w > 0 && w ≤ 64) then return (g, #[])
    let bits1 ← withMVarCtxB g #[0, w - 1] (collectMaskWitnessBits w lhsBv #[0, w - 1])
    let bits ← withMVarCtxB g bits1 (collectMaskWitnessBits w rhsBv bits1)
    let (cur, extraHyps, _) ← arrFoldB bits (g, (#[] : Array FVarId), 0)
      fun (cur, hyps, idx) b => do
        if b < w then
          let (bfid, cur') ← catchMeta (default, cur)
            (assertOneWitnessBitMeta pfx idx cur wE prfEq b)
          return (cur', hyps.push bfid, idx + 1)
        return (cur, hyps, idx + 1)
    return (cur, extraHyps)

/-- Shared bit-extensional goal preparation: reduces `UInt*` eq to `BitVec` eq, applies
`BitVec.eq_of_getLsbD_eq`, intros bit index + bound, and injects bit hyps. -/
public meta def prepBitExtGoal (thms : BitCoreLemmas) (pfx : String) (g0 : MVarId) :
    MetaM (Option (MVarId × Array FVarId)) :=
  withMEnv do
    let mut g := g0
    let uEq? ← withMVarCtxB g none do
      if let some (α, _, _) ← unwrapEq? (← g.getType) then
        return uintEqOfToBitVec? (← whnfR α)
      return none
    if let some uEq := uEq? then
      if let [g1] ← catchMeta [] (g.apply (mkConst uEq)) then g := g1
    let isBv ← withMVarCtxB g false do
      if let some (α, _, _) ← unwrapEq? (← g.getType) then
        return (← whnfR α).isAppOfArity ``BitVec 1
      return false
    if isBv then
      let [gExt] ← catchMeta [] (g.apply (mkConst ``BitVec.eq_of_getLsbD_eq)) | return none
      let (_, g1) ← catchMeta (default, gExt) gExt.intro1P
      let (_, g2) ← catchMeta (default, g1) g1.intro1P
      return some (← catchMeta (g2, #[]) (injectBitHypsCore thms pfx g2))
    return none

/-- Shared `BitVec`/`UInt*` disequality preparation: intros equality hyp, projects mask witness
bits, and injects bit hyps. -/
public meta def prepBvNeGoal (thms : BitCoreLemmas) (pfx : String) (g : MVarId) :
    MetaM (Option (MVarId × Array FVarId)) :=
  withMEnv do
    let tgt := (← mvarTypeB g).consumeMData
    let αR? ← withMVarCtxB g none do
      let nePair? ←
        if tgt.isAppOfArity ``Ne 3 then pure (some (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2))
        else if let some inner := tgt.not? then unwrapEq? inner
        else pure none
      let some (α, _, _) := nePair? | return none
      let αR ← whnfR α
      if αR.isAppOfArity ``BitVec 1 || (uintEqOfToBitVec? αR).isSome then return some αR
      return none
    let some αR := αR? | return none
    let (hFid, g1) ← catchMeta (default, g) g.intro1P
    let (cur, extraHyps) ← catchMeta (g1, #[]) (assertNeWitnessBits pfx g1 hFid αR)
    let (g2, eqHyps) ← catchMeta (cur, #[]) (injectBitHypsCore thms pfx cur)
    return some (g2, eqHyps ++ extraHyps)

public meta def bitGetLsbDCommonConsts : Array Name :=
  let mk (pre : Name) (ss : Array String) : Array Name :=
    arrFold ss (Array.mkEmpty ss.size) fun acc s => acc.push (Name.str pre s)
  let uOps (u : Name) (casts : Array String) : Array Name :=
    mk u (#["toBitVec_and", "toBitVec_or", "toBitVec_xor", "toBitVec_not", "toBitVec_shiftLeft",
            "toBitVec_shiftRight", "toBitVec_zero", "toBitVec_one", "toBitVec_ofNat",
            "toBitVec_ofNat'"] ++ casts)
  mk `BitVec #[
    "zeroExtend_eq_setWidth", "truncate_eq_setWidth", "getLsbD_and", "getLsbD_or", "getLsbD_xor",
    "getLsbD_not", "getLsbD_shiftLeft", "getLsbD_ushiftRight", "getLsbD_sshiftRight",
    "shiftLeft_eq'", "ushiftRight_eq'", "sshiftRight_eq'", "getLsbD_setWidth",
    "getLsbD_setWidth'", "getLsbD_signExtend", "msb_eq_getLsbD_last", "getLsbD_extractLsb",
    "getLsbD_extractLsb'", "getLsbD_append", "getLsbD_cast", "getLsbD_zero", "getLsbD_one",
    "getLsbD_allOnes", "getLsbD_ofNat", "getLsbD_ofBool"] ++
  mk `Nat #[
    "testBit_and", "testBit_or", "testBit_xor", "testBit_shiftLeft", "testBit_shiftRight",
    "testBit_two_pow_sub_one", "testBit_mod_two_pow", "testBit_two_pow", "zero_testBit",
    "add_zero", "zero_add", "sub_zero", "mul_zero", "zero_mul", "sub_self", "not_lt_zero",
    "zero_le"] ++
  #[``Int64.toBitVec_ofBitVec, ``decide_true, ``decide_false] ++
  mk `Bool #["and_true", "true_and", "and_false", "false_and", "or_true", "true_or",
             "or_false", "false_or", "not_true", "not_false"] ++
  uOps `UInt8 #["toBitVec_toUInt16", "toBitVec_toUInt32", "toBitVec_toUInt64"] ++
  uOps `UInt16 #["toBitVec_toUInt8", "toBitVec_toUInt32", "toBitVec_toUInt64"] ++
  uOps `UInt32 #["toBitVec_toUInt8", "toBitVec_toUInt16", "toBitVec_toUInt64"] ++
  uOps `UInt64 #["toBitVec_toUInt8", "toBitVec_toUInt16", "toBitVec_toUInt32"]

private partial def isPermExpr : Lean.Expr → Lean.Expr → MetaM Bool
  | .app f₁ a₁, .app f₂ a₂ => isPermExpr f₁ f₂ <&&> isPermExpr a₁ a₂
  | .mdata _ s, t => isPermExpr s t
  | s, .mdata _ t => isPermExpr s t
  | s@(.mvar ..), t@(.mvar ..) => isDefEq s t
  | .forallE n₁ d₁ b₁ _, .forallE _ d₂ b₂ _ =>
    isPermExpr d₁ d₂ <&&> withLocalDeclD n₁ d₁ fun x =>
      isPermExpr (b₁.instantiate1 x) (b₂.instantiate1 x)
  | .lam n₁ d₁ b₁ _, .lam _ d₂ b₂ _ =>
    isPermExpr d₁ d₂ <&&> withLocalDeclD n₁ d₁ fun x =>
      isPermExpr (b₁.instantiate1 x) (b₂.instantiate1 x)
  | .letE n₁ t₁ v₁ b₁ _, .letE _ t₂ v₂ b₂ _ =>
    isPermExpr t₁ t₂ <&&> isPermExpr v₁ v₂ <&&> withLetDecl n₁ t₁ v₁ fun x =>
      isPermExpr (b₁.instantiate1 x) (b₂.instantiate1 x)
  | .proj _ i₁ b₁, .proj _ i₂ b₂ => pure (i₁ == i₂) <&&> isPermExpr b₁ b₂
  | s, t => return s == t

@[noinline] private def checkBadRewriteNoAux (lhs rhs : Lean.Expr) : MetaM Unit := do
  let lhs ← withSimpGlobalConfig <| DiscrTree.reduceDT lhs (root := true)
  if lhs == rhs && lhs.isFVar then
    errMeta m!"Invalid simp theorem: Equation is equivalent to{indentExpr (← mkEq lhs rhs)}"

@[noinline] private def mkSimpTheoremKeysNoAux (type : Lean.Expr) :
    MetaM (Array SimpTheoremKey × Bool) :=
  withNewMCtxDepth do
    let (_, _, type) ← forallMetaTelescopeReducing type
    let type ← whnfR type
    match type.eq? with
    | some (_, lhs, rhs) =>
      let keys ← DiscrTree.mkPath lhs (noIndexAtArgs := false)
      return (keys, ← isPermExpr lhs rhs)
    | none => errMeta m!"Unexpected kind of simp theorem{indentExpr type}"

private def abstractPairListMeta (xs : Array Lean.Expr) :
    List (Lean.Expr × Lean.Expr) → MetaM (List (Lean.Expr × Lean.Expr))
  | [] => return []
  | (e, ty) :: rest => do
    let e' ← mkLambdaFVars xs e
    let ty' ← mkForallFVars xs ty
    return (e', ty') :: (← abstractPairListMeta xs rest)

private partial def preprocessNoAuxGo (e type : Lean.Expr) :
    MetaM (List (Lean.Expr × Lean.Expr)) := do
  let type ← whnf type
  if type.isForall then
    forallTelescopeReducing type fun xs body => do
      let ps ← preprocessNoAuxGo (mkAppN e xs) body
      abstractPairListMeta xs ps
  else if let some (_, lhs, rhs) := type.eq? then
    checkBadRewriteNoAux lhs rhs
    return [(e, type)]
  else if let some (lhs, rhs) := type.iff? then
    checkBadRewriteNoAux lhs rhs
    return [(← mkPropExt e, ← mkEq lhs rhs)]
  else if let some (_, lhs, rhs) := type.ne? then
    if rhs.isConstOf ``Bool.true then
      return [(← mkAppM ``Bool.of_not_eq_true #[e], ← mkEq lhs (mkConst ``Bool.false))]
    else if rhs.isConstOf ``Bool.false then
      return [(← mkAppM ``Bool.of_not_eq_false #[e], ← mkEq lhs (mkConst ``Bool.true))]
    return [(← mkEqFalse e, ← mkEq (← mkEq lhs rhs) (mkConst ``False))]
  else if let some p := type.not? then
    if let some (_, lhs, rhs) := p.eq? then
      if rhs.isConstOf ``Bool.true then
        return [(← mkAppM ``Bool.of_not_eq_true #[e], ← mkEq lhs (mkConst ``Bool.false))]
      else if rhs.isConstOf ``Bool.false then
        return [(← mkAppM ``Bool.of_not_eq_false #[e], ← mkEq lhs (mkConst ``Bool.true))]
    return [(← mkEqFalse e, ← mkEq p (mkConst ``False))]
  else if let some (type₁, type₂) := type.and? then
    let ps₁ ← preprocessNoAuxGo (mkProj ``And 0 e) type₁
    let ps₂ ← preprocessNoAuxGo (mkProj ``And 1 e) type₂
    return ps₁ ++ ps₂
  else
    return [(← mkEqTrue e, ← mkEq type (mkConst ``True))]

private def buildPreprocessedThmsGo (origin : Origin) (levelParams : Array Name)
    (post : Bool) (prio : Nat) (acc : Array SimpTheorem) :
    List (Lean.Expr × Lean.Expr) → MetaM (Array SimpTheorem)
  | [] => return acc
  | (pVal, pType) :: rest => do
    let thm ← withoutExporting do
      let pVal ← instantiateMVars pVal
      let pType ← instantiateMVars pType
      let (keys, perm) ← mkSimpTheoremKeysNoAux pType
      let rfl ← isRflProof pVal
      let backwardRfl ← if rfl then pure true else isBackwardRflProof pVal
      return {
        origin, keys, perm, post, levelParams, proof := pVal, priority := prio, rfl, backwardRfl
      }
    buildPreprocessedThmsGo origin levelParams post prio (acc.push thm) rest

/-- Build `SimpTheorem` entries for global `declName` without calling `mkAuxLemma` (which would
mint branch-local `<currDecl>._simp_1_N` constants that leak across concurrent `Elab.async`
theorem branches or `try` rollbacks via process-global `SimpKitEntry` caches). -/
@[noinline] private def mkSimpTheoremNoAux (declName : Name) (post := true)
    (prio : Nat := eval_prio default) : MetaM (Array SimpTheorem) := do
  let cinfo ← getConstVal declName
  let us := cinfo.levelParams.map mkLevelParam
  let origin := .decl declName post false
  let val := mkConst declName us
  withSimpGlobalConfig do
    let type ← inferType val
    unless ← isProp type do
      errMeta m!"Invalid simp theorem: Expected a proposition, but found{indentExpr type}"
    let directEq? ← forallTelescopeReducing type fun _ result =>
      match result.eq? with
      | some (_, lhs, rhs) => do checkBadRewriteNoAux lhs rhs; return some ()
      | none => return none
    if directEq?.isSome then
      withoutExporting do
        let (keys, perm) ← mkSimpTheoremKeysNoAux type
        let proof := mkConst declName
        let rfl ← isRflProof proof
        let backwardRfl ← if rfl then pure true else isBackwardRflProof proof
        return #[{
          origin, keys, perm, post, levelParams := #[], proof, priority := prio, rfl, backwardRfl
        }]
    else
      let pairs ← withoutExporting do preprocessNoAuxGo val type
      buildPreprocessedThmsGo origin cinfo.levelParams.toArray post prio #[] pairs

@[noinline] private def addSimpConstNoAux (thms : SimpTheorems) (declName : Name) :
    MetaM SimpTheorems := do
  let entries ← mkSimpTheoremNoAux declName
  return arrFold entries thms (fun t e => t.addSimpEntry (.thm e))

public meta structure SimpKitEntry where
  key      : Name × Nat
  thms     : SimpTheorems
  simprocs : Simp.Simprocs

public meta instance instNonemptySimpKitEntry : Nonempty SimpKitEntry :=
  ⟨{ key := (.anonymous, 0), thms := {}, simprocs := {} }⟩

public meta def getOrBuildSimpKit (ref : IO.Ref (Option SimpKitEntry))
    (constNames : Array Name) (simprocName : Name) (post : Bool) :
    MetaM (SimpTheorems × Simp.Simprocs) := do
  let env ← getEnv
  let key := (env.header.mainModule, env.header.moduleNames.size)
  if let some e ← ref.get then
    if e.key == key then return (e.thms, e.simprocs)
  let thms ← arrFoldMeta constNames ({} : SimpTheorems) addSimpConstNoAux
  let simprocs ← ({} : Simp.Simprocs).add simprocName post
  let entry : SimpKitEntry := { key, thms, simprocs }
  ref.modifyGet fun
    | some e =>
      if e.key == key then ((e.thms, e.simprocs), some e) else ((thms, simprocs), some entry)
    | none => ((thms, simprocs), some entry)

public meta def runSimpKitGoal (mvar : MVarId) (ref : IO.Ref (Option SimpKitEntry))
    (constNames : Array Name) (simprocName : Name) (post : Bool) (maxSteps : Nat)
    (hyps : Array FVarId) : MetaM (Option MVarId) :=
  withMVarCtx mvar <| withMEnv fun ev => do
    let (thms, simprocs) ← catchMeta ({}, {})
      (getOrBuildSimpKit ref constNames simprocName post) ev
    let ctx ← catchMeta default (Simp.mkContext
      (config := { failIfUnchanged := false, zeta := true, zetaDelta := true, maxSteps })
      (simpTheorems := #[thms])) ev
    let lctx := ev.mCtx.lctx
    let live := arrFold hyps #[] fun acc fid =>
      if (lctx.find? fid).isSome then acc.push fid else acc
    let (r?, _) ← catchMeta (none, {})
      (simpGoal mvar ctx #[simprocs] (simplifyTarget := true) (fvarIdsToSimp := live)) ev
    return r?.map (·.2)

public meta def exprHasBitwiseOp (e : Lean.Expr) : Bool :=
  (e.find? fun
    | .const nm _ =>
      nm == ``HAnd.hAnd || nm == ``HOr.hOr || nm == ``HXor.hXor ||
      nm == ``Complement.complement || nm == ``HShiftLeft.hShiftLeft ||
      nm == ``HShiftRight.hShiftRight || nm == ``BitVec.extractLsb' ||
      nm == ``BitVec.extractLsb || nm == ``BitVec.append || nm == ``BitVec.getLsbD
    | _ => false).isSome

private def introNonNeBindersGo (g : MVarId) : Nat → BvM MVarId
  | 0 => return g
  | fuel + 1 => do
    let ty := (← mvarTypeB g).consumeMData
    if ty.isAppOfArity ``Ne 3 || ty.not?.isSome then return g
    if ty.isForall || ty.isLet then
      let (_, g') ← catchMeta (default, g) g.intro1P
      return ← introNonNeBindersGo g' fuel
    return g

public meta def introNonNeBinders (g : MVarId) : MetaM MVarId :=
  withMEnv (introNonNeBindersGo g 256)

private def splitAndGoalsGo (g : MVarId) : Nat → BvM (List MVarId)
  | 0 => return [g]
  | fuel + 1 => do
    let ty := (← mvarTypeB g).consumeMData
    if ty.isAppOfArity ``And 2 then
      if let [g1, g2] ← catchMeta [] (g.apply (mkConst ``And.intro)) then
        let r1 ← splitAndGoalsGo g1 fuel
        let r2 ← splitAndGoalsGo g2 fuel
        return r1 ++ r2
    return [g]

public meta def splitAndGoals (g : MVarId) : MetaM (List MVarId) :=
  withMEnv (splitAndGoalsGo g 256)

private def matchLitLeafB (ty : Lean.Expr) : BvM (Option (FVarId × Nat)) := do
  let some (α, lhs, rhs) ← unwrapEqB ty | return none
  let αR ← whnfRB α
  if !(αR.isAppOfArity ``BitVec 1 || αR.isConstOf ``Nat || (uintEqOfToBitVec? αR).isSome) then
    return none
  let l0 := lhs.consumeMData
  if !l0.isFVar then return none
  if αR.isAppOfArity ``BitVec 1 then
    if (← evalClosedBvLitB rhs true 16).isSome then return some (l0.fvarId!, 1)
  else if (← getNatValB rhs).isSome || rhs.isAppOfArity ``OfNat.ofNat 3 then
    return some (l0.fvarId!, 1)
  return none

private def matchLitOrHypB (ty : Lean.Expr) : Nat → BvM (Option (FVarId × Nat))
  | 0 =>
    let ty := ty.consumeMData
    if ty.isAppOfArity ``Or 2 then return none else matchLitLeafB ty
  | fuel + 1 => do
    let ty := ty.consumeMData
    if ty.isAppOfArity ``Or 2 then
      let some (fid1, n1) ← matchLitOrHypB (ty.getArg! 0) fuel | return none
      let some (fid2, n2) ← matchLitOrHypB (ty.getArg! 1) fuel | return none
      return if fid1 == fid2 && n1 + n2 ≤ 4 then some (fid1, n1 + n2) else none
    matchLitLeafB ty

public meta def matchLitOrHyp? (ty : Lean.Expr) (fuel : Nat := 4) : MetaM (Option (FVarId × Nat)) :=
  withMEnv (matchLitOrHypB ty fuel)

@[noinline] private def findSplitLitOrCandMeta (g : MVarId) : MetaM (Option FVarId) :=
  withMVarCtx g <| withMEnv fun ev => do
    let tgtFVars := collectExprFVars (← mvarTypeB g ev) {}
    foldLCtxB true ev.mCtx.lctx (none : Option FVarId) (fun found d => do
      if found.isSome then return found
      let ty ← instExprB d.type
      if ty.consumeMData.isAppOfArity ``Or 2 then
        if let some (xfid, _) ← matchLitOrHypB ty 4 then
          if tgtFVars.contains xfid then return some d.fvarId
      return none) ev

@[noinline] private def trySubstMeta (g : MVarId) (fid : FVarId) : MetaM MVarId :=
  try subst g fid catch _ => pure g

private def splitFiniteLitOrsGo (g : MVarId) : Nat → BvM (List MVarId)
  | 0 => return [g]
  | depth + 1 => do
    let some orFid ← catchMeta none (findSplitLitOrCandMeta g) | return [g]
    let subgoals ← catchMeta #[] (g.cases orFid)
    arrFoldB subgoals ([] : List MVarId) fun out sg => do
      let cur ←
        if h : sg.fields.size = 1 then
          if sg.fields[0].isFVar then
            catchMeta sg.mvarId (trySubstMeta sg.mvarId sg.fields[0].fvarId!)
          else pure sg.mvarId
        else pure sg.mvarId
      return out ++ (← splitFiniteLitOrsGo cur depth)

public meta def splitFiniteLitOrs (g : MVarId) (depth : Nat := 3) : MetaM (List MVarId) :=
  withMEnv (splitFiniteLitOrsGo g depth)

end

end LeanQbe.T.BvBitCore
