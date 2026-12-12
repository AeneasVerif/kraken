/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.BvBits
meta import LeanQbe.T.Logic.BvBits

/-!
# `BvBits` Meta Tactic Engine (`LeanQbe.T.Logic.BvBitsTactics`)

`meta`-phase implementation of `c0_bv_bits` and `clearexcept` (`0` `public meta import`), split out
of `LeanQbe.T.Logic.BvBits` so pure lemma importers never deserialize compiled tactic IR.
-/

set_option autoImplicit false

namespace LeanQbe.T.BvBits

public meta section
open Lean Meta Elab Tactic

private partial def evalClosedBvLit? (e : Lean.Expr) (fuel : Nat := 16) :
    MetaM (Option (Nat × Nat)) := do
  if fuel == 0 then return none
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.ofNat 2 then
    let some w ← Meta.getNatValue? (e.getArg! 0) | return none
    unless w ≤ 64 do return none
    let some n ← Meta.getNatValue? (e.getArg! 1) | return none
    return some (w, n % 2 ^ w)
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let ty ← whnfR (e.getArg! 0)
    if ty.isAppOfArity ``BitVec 1 then
      let some w ← Meta.getNatValue? ty.appArg! | return none
      unless w ≤ 64 do return none
      let some n ← Meta.getNatValue? (e.getArg! 1) | return none
      return some (w, n % 2 ^ w)
  for (fnNm, tyNm, w) in #[(``UInt8.toBitVec, ``UInt8, 8), (``UInt16.toBitVec, ``UInt16, 16),
      (``UInt32.toBitVec, ``UInt32, 32), (``UInt64.toBitVec, ``UInt64, 64)] do
    if e.isAppOfArity fnNm 1 then
      let u := e.appArg!.consumeMData
      if u.isAppOfArity ``OfNat.ofNat 3 then
        if (← whnfR (u.getArg! 0)).isConstOf tyNm then
          if let some n ← Meta.getNatValue? (u.getArg! 1) then return some (w, n % 2 ^ w)
      if u.isAppOfArity (tyNm ++ `ofNat) 1 then
        if let some n ← Meta.getNatValue? u.appArg! then return some (w, n % 2 ^ w)
  if e.isAppOfArity ``BitVec.allOnes 1 then
    let some w ← Meta.getNatValue? e.appArg! | return none
    unless w ≤ 64 do return none
    return some (w, 2 ^ w - 1)
  if e.isAppOfArity ``Complement.complement 3 then
    let some (w, v) ← evalClosedBvLit? (e.getArg! 2) (fuel - 1) | return none
    return some (w, (2 ^ w - 1) - v)
  let evalBin (op : Nat → Nat → Nat) : MetaM (Option (Nat × Nat)) := do
    let some (w1, v1) ← evalClosedBvLit? (e.getArg! 4) (fuel - 1) | return none
    let some (w2, v2) ← evalClosedBvLit? (e.getArg! 5) (fuel - 1) | return none
    return if w1 == w2 then some (w1, op v1 v2) else none
  if e.isAppOfArity ``HAnd.hAnd 6 then return ← evalBin (· &&& ·)
  if e.isAppOfArity ``HOr.hOr 6 then return ← evalBin (· ||| ·)
  if e.isAppOfArity ``HXor.hXor 6 then return ← evalBin (· ^^^ ·)
  if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 || e.isAppOfArity ``HShiftRight.hShiftRight 6 then
    let some (w, v) ← evalClosedBvLit? (e.getArg! 4) (fuel - 1) | return none
    let k? ← match ← Meta.getNatValue? (e.getArg! 5) with
      | some k => pure (some k)
      | none => pure ((← evalClosedBvLit? (e.getArg! 5) (fuel - 1)).map (·.2))
    let some k := k? | return none
    let res :=
      if k ≥ w then 0
      else if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 then (v <<< k) % 2 ^ w else v >>> k
    return some (w, res)
  return none

private def bitRuns (w v : Nat) : List (Nat × Nat) := Id.run do
  let mut runs : List (Nat × Nat) := []
  let mut i : Nat := 0
  while i < w do
    if v.testBit i then
      let lo := i
      while i < w && v.testBit i do i := i + 1
      runs := runs ++ [(lo, i - lo)]
    else i := i + 1
  return runs

simproc_decl bvBitsLitGetLsbDSimproc (BitVec.getLsbD _ _) := fun e => do
  if e.hasLooseBVars || !e.isAppOfArity ``BitVec.getLsbD 3 then return .continue
  let (wE, xE, jE) := (e.getArg! 0, e.getArg! 1, e.getArg! 2)
  let some w ← Meta.getNatValue? wE | return .continue
  unless w ≤ 64 do return .continue
  let some (wx, v) ← evalClosedBvLit? xE | return .continue
  unless wx == w do return .continue
  let tRefl := mkEqRefl (mkConst ``Bool.true)
  match bitRuns w v with
  | [] =>
    unless ← withDefault (isDefEq xE (mkApp2 (mkConst ``BitVec.ofNat) wE (mkNatLit 0))) do
      return .continue
    let prf := mkApp4 (mkConst ``bv_getLsbD_lit_zero) wE xE (← mkEqRefl xE) jE
    return .done { expr := mkConst ``Bool.false, proof? := some prf }
  | [(0, len)] =>
    if len == w then
      unless ← withDefault (isDefEq xE (mkApp (mkConst ``BitVec.allOnes) wE)) do return .continue
      let rhs ← mkDecide (← mkAppM ``LT.lt #[jE, wE])
      let prf := mkApp4 (mkConst ``bv_getLsbD_lit_allOnes) wE xE (← mkEqRefl xE) jE
      return .done { expr := rhs, proof? := some prf }
    let lenE := mkNatLit len
    unless ← withDefault (isDefEq xE (mkApp2 (mkConst ``BitVec.ofNat) wE (mkNatLit (2 ^ len - 1))))
      do return .continue
    let rhs ← mkDecide (← mkAppM ``LT.lt #[jE, lenE])
    let prf := mkAppN (mkConst ``bv_getLsbD_lit_low) #[wE, lenE, xE, ← mkEqRefl xE, ← tRefl, jE]
    return .done { expr := rhs, proof? := some prf }
  | [(k, 1)] =>
    let kE := mkNatLit k
    unless ← withDefault (isDefEq xE (mkApp2 (mkConst ``BitVec.ofNat) wE (mkNatLit (2 ^ k)))) do
      return .continue
    let rhs ← mkDecide (← mkEq jE kE)
    let prf := mkAppN (mkConst ``bv_getLsbD_lit_bit) #[wE, kE, xE, ← mkEqRefl xE, ← tRefl, jE]
    return .done { expr := rhs, proof? := some prf }
  | [(lo, len)] =>
    let (loE, lenE) := (mkNatLit lo, mkNatLit len)
    unless ← withDefault (isDefEq xE
        (mkApp2 (mkConst ``BitVec.ofNat) wE (mkNatLit ((2 ^ len - 1) <<< lo)))) do
      return .continue
    let hiE ← mkAppM ``HAdd.hAdd #[loE, lenE]
    let prop ← mkAppM ``And #[← mkAppM ``LE.le #[loE, jE], ← mkAppM ``LT.lt #[jE, hiE]]
    let rhs ← mkDecide prop
    let prf := mkAppN (mkConst ``bv_getLsbD_lit_range)
      #[wE, loE, lenE, xE, ← mkEqRefl xE, ← tRefl, jE]
    return .done { expr := rhs, proof? := some prf }
  | (lo, len) :: _ =>
    if (bitRuns w v).length > 16 then return .continue
    let headVal := (2 ^ len - 1) <<< lo
    let tailVal := v ^^^ headVal
    let (aNat, bNat) := (mkNatLit headVal, mkNatLit tailVal)
    let aE := mkApp2 (mkConst ``BitVec.ofNat) wE aNat
    let bE := mkApp2 (mkConst ``BitVec.ofNat) wE bNat
    let targetBv := mkApp2 (mkConst ``BitVec.ofNat) wE (← mkAppM ``HOr.hOr #[aNat, bNat])
    unless ← withDefault (isDefEq xE targetBv) do return .continue
    let rhs := mkApp2 (mkConst ``Bool.or)
      (mkApp3 (mkConst ``BitVec.getLsbD) wE aE jE) (mkApp3 (mkConst ``BitVec.getLsbD) wE bE jE)
    let prf := mkAppN (mkConst ``bv_getLsbD_lit_or) #[wE, aNat, bNat, xE, ← mkEqRefl xE, jE]
    return .visit { expr := rhs, proof? := some prf }

private def findLaneBoundHyp? (rE : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if !rE.isFVar then return none
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      let ty := d.type.consumeMData
      if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 0).isConstOf ``Nat && ty.getArg! 2 == rE then
        if (← Meta.getNatValue? (ty.getArg! 3)) == some 8 then
          return some d.toExpr
  return none

private def asConstAddFVar? (e : Lean.Expr) : MetaM (Option (Nat × Lean.Expr × Lean.Expr)) := do
  let e := e.consumeMData
  if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 0).isConstOf ``Nat then
    let aE := e.getArg! 4
    let bE := (e.getArg! 5).consumeMData
    if let some c ← Meta.getNatValue? aE then
      if bE.isFVar then
        return some (c, aE, bE)
  return none

simproc_decl bvBitsLaneArithSimproc (_) := fun e => do
  if e.hasLooseBVars then return .continue
  let e0 := e.consumeMData
  if (e0.isAppOfArity ``HAdd.hAdd 6 || e0.isAppOfArity ``HMul.hMul 6 ||
      e0.isAppOfArity ``HSub.hSub 6) &&
      (e0.getArg! 0).isConstOf ``Nat && (e0.getArg! 1).isConstOf ``Nat &&
      (e0.getArg! 2).isConstOf ``Nat then
    if let some a ← Meta.getNatValue? (e0.getArg! 4) then
      if let some b ← Meta.getNatValue? (e0.getArg! 5) then
        if a ≤ 65536 && b ≤ 65536 then
          let res :=
            if e0.isAppOfArity ``HAdd.hAdd 6 then a + b
            else if e0.isAppOfArity ``HMul.hMul 6 then a * b
            else a - b
          let lit := mkNatLit res
          if lit != e0 then
            if ← withDefault (isDefEq e lit) then
              return .done { expr := lit, proof? := some (← mkEqRefl e) }
  if e0.isAppOfArity ``HAdd.hAdd 6 && (e0.getArg! 0).isConstOf ``Nat then
    let aE := e0.getArg! 4
    if let some a ← Meta.getNatValue? aE then
      if let some (b, bE, rE) ← asConstAddFVar? (e0.getArg! 5) then
        let kE := mkNatLit (a + b)
        let rhs ← mkAppM ``HAdd.hAdd #[kE, rE]
        let prf := mkAppN (mkConst ``lane_add_assoc_lit) #[aE, bE, rE, kE, ← mkEqRefl kE]
        return .done { expr := rhs, proof? := some prf }
  if e0.isAppOfArity ``HSub.hSub 6 && (e0.getArg! 0).isConstOf ``Nat then
    let lhs := (e0.getArg! 4).consumeMData
    let dE := e0.getArg! 5
    if let some d ← Meta.getNatValue? dE then
      if lhs.isFVar && 8 ≤ d then
        if let some hrPrf ← findLaneBoundHyp? lhs then
          let prf := mkApp4 (mkConst ``lane_sub_zero) lhs dE hrPrf
            (← mkEqRefl (mkConst ``Bool.true))
          return .done { expr := mkNatLit 0, proof? := some prf }
      if let some (c, cE, rE) ← asConstAddFVar? lhs then
        if d == c then
          if ← withDefault (isDefEq cE dE) then
            let prf := mkApp2 (mkConst ``Nat.add_sub_cancel_left) dE rE
            return .done { expr := rE, proof? := some prf }
        else if d < c then
          let kE := mkNatLit (c - d)
          if ← withDefault (isDefEq (← mkAppM ``HAdd.hAdd #[dE, kE]) cE) then
            let rhs ← mkAppM ``HAdd.hAdd #[kE, rE]
            let prf := mkAppN (mkConst ``lane_add_sub) #[cE, rE, dE, kE, ← mkEqRefl cE]
            return .done { expr := rhs, proof? := some prf }
        else if c + 8 ≤ d then
          if let some hrPrf ← findLaneBoundHyp? rE then
            let prf := mkAppN (mkConst ``lane_add_sub_zero)
              #[cE, rE, dE, hrPrf, ← mkEqRefl (mkConst ``Bool.true)]
            return .done { expr := mkNatLit 0, proof? := some prf }
  if (e0.isAppOfArity ``HDiv.hDiv 6 || e0.isAppOfArity ``HMod.hMod 6) &&
      (e0.getArg! 0).isConstOf ``Nat then
    if (← Meta.getNatValue? (e0.getArg! 5)) == some 8 then
      let lhs := (e0.getArg! 4).consumeMData
      if lhs.isFVar then
        if let some hrPrf ← findLaneBoundHyp? lhs then
          if e0.isAppOfArity ``HDiv.hDiv 6 then
            let prf := mkApp3 (mkConst ``Nat.div_eq_of_lt) lhs (mkNatLit 8) hrPrf
            return .done { expr := mkNatLit 0, proof? := some prf }
          else
            let prf := mkApp3 (mkConst ``Nat.mod_eq_of_lt) lhs (mkNatLit 8) hrPrf
            return .done { expr := lhs, proof? := some prf }
      if let some (c, cE, rE) ← asConstAddFVar? lhs then
        if c % 8 == 0 then
          if let some hrPrf ← findLaneBoundHyp? rE then
            let qE := mkNatLit (c / 8)
            let hq ← mkEqRefl cE
            if e0.isAppOfArity ``HDiv.hDiv 6 then
              let prf := mkAppN (mkConst ``lane_add_div8) #[cE, rE, qE, hrPrf, hq]
              return .done { expr := qE, proof? := some prf }
            else
              let prf := mkAppN (mkConst ``lane_add_mod8) #[cE, rE, qE, hrPrf, hq]
              return .done { expr := rE, proof? := some prf }
  if e0.isAppOfArity ``decide 2 then
    let p := (e0.getArg! 0).consumeMData
    let tRefl ← mkEqRefl (mkConst ``Bool.true)
    if p.isAppOfArity ``LT.lt 4 && (p.getArg! 0).isConstOf ``Nat then
      let lhs := (p.getArg! 2).consumeMData
      let mE := p.getArg! 3
      if let some m ← Meta.getNatValue? mE then
        if lhs.isFVar && 8 ≤ m then
          if let some hrPrf ← findLaneBoundHyp? lhs then
            let prf := mkApp4 (mkConst ``lane_decide_lt_true) lhs mE hrPrf tRefl
            return .done { expr := mkConst ``Bool.true, proof? := some prf }
        if let some (c, cE, rE) ← asConstAddFVar? lhs then
          if m ≤ c then
            let prf := mkApp4 (mkConst ``lane_decide_add_lt_false) cE rE mE tRefl
            return .done { expr := mkConst ``Bool.false, proof? := some prf }
          if c + 8 ≤ m then
            if let some hrPrf ← findLaneBoundHyp? rE then
              let prf := mkAppN (mkConst ``lane_decide_add_lt_true) #[cE, rE, mE, hrPrf, tRefl]
              return .done { expr := mkConst ``Bool.true, proof? := some prf }
    if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).isConstOf ``Nat then
      let lE := p.getArg! 2
      let rhs := (p.getArg! 3).consumeMData
      if let some l ← Meta.getNatValue? lE then
        if rhs.isFVar && 8 ≤ l then
          if let some hrPrf ← findLaneBoundHyp? rhs then
            let prf := mkApp4 (mkConst ``lane_decide_le_false) lE rhs hrPrf tRefl
            return .done { expr := mkConst ``Bool.false, proof? := some prf }
        if let some (c, cE, rE) ← asConstAddFVar? rhs then
          if l ≤ c then
            let prf := mkApp4 (mkConst ``lane_decide_le_add_true) lE cE rE tRefl
            return .done { expr := mkConst ``Bool.true, proof? := some prf }
          if c + 8 ≤ l then
            if let some hrPrf ← findLaneBoundHyp? rE then
              let prf := mkAppN (mkConst ``lane_decide_le_add_false) #[lE, cE, rE, hrPrf, tRefl]
              return .done { expr := mkConst ``Bool.false, proof? := some prf }
  return .continue

end

meta section

open Lean Meta Elab Tactic

private def isHeavySpatialOrAstConst (nm : Name) : Bool :=
  match nm with
  | `Mem | `Std.ExtHashMap | `Std.ExtHashMap.sep | `Std.ExtHashMap.emp
  | `Std.ExtHashMap.union | `Std.ExtHashMap.inter | `List.At
  | `LeanQbe.T.cell | `LeanQbe.T.cell64 | `LeanQbe.T.array | `LeanQbe.T.array64
  | `LeanQbe.T.bytes | `LeanQbe.T.region | `LeanQbe.T.loadVal | `LeanQbe.T.storeMem
  | `LeanQbe.T.storeOk | `LeanQbe.T.wp | `LeanQbe.T.Func.wp | `LeanQbe.T.Func.spec
  | `LeanQbe.T.Closed | `LeanQbe.T.Op.wp | `LeanQbe.T.Op | `LeanQbe.T.Expr
  | `LeanQbe.T.Blocks | `LeanQbe.T.Func | `LeanQbe.T.Fn | `LeanQbe.T.Module
  | `LeanQbe.T.Env | `LeanQbe.T.TableImpl | `LeanQbe.T.Spec | `LeanQbe.T.Post
  | `LeanQbe.T.XPost | `LeanQbe.T.Cont => true
  | _ =>
    (`LeanQbe.T.SepTree).isPrefixOf nm || (`LeanQbe.T.SlabChain).isPrefixOf nm ||
    (`LeanQbe.T.SlabSeg).isPrefixOf nm || (`LeanQbe.T.Frontend.C0).isPrefixOf nm

private partial def collectExprFVars (e : Lean.Expr) (acc : FVarIdSet) : FVarIdSet :=
  if !e.hasFVar then acc else
  match e with
  | .fvar fid => acc.insert fid
  | .app f a => collectExprFVars a (collectExprFVars f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectExprFVars b (collectExprFVars t acc)
  | .letE _ t v b _ => collectExprFVars b (collectExprFVars v (collectExprFVars t acc))
  | .mdata _ b | .proj _ _ b => collectExprFVars b acc
  | _ => acc

private partial def exprMentionsAnyFVar (e : Lean.Expr) (fvars : FVarIdSet) : Bool :=
  if !e.hasFVar then false else
  match e with
  | .fvar fid => fvars.contains fid
  | .app f a => exprMentionsAnyFVar f fvars || exprMentionsAnyFVar a fvars
  | .lam _ t b _ | .forallE _ t b _ => exprMentionsAnyFVar t fvars || exprMentionsAnyFVar b fvars
  | .letE _ t v b _ =>
    exprMentionsAnyFVar t fvars || exprMentionsAnyFVar v fvars || exprMentionsAnyFVar b fvars
  | .mdata _ b | .proj _ _ b => exprMentionsAnyFVar b fvars
  | _ => false

private def exprHasHeavy (heavy : FVarIdSet) (e : Lean.Expr) : Bool :=
  (e.find? fun
    | .const nm _ => isHeavySpatialOrAstConst nm
    | .fvar fid => heavy.contains fid
    | _ => false).isSome

private def depClosure (lctx : LocalContext) (seeds : FVarIdSet) : FVarIdSet := Id.run do
  let mut closed := seeds
  let mut stack := seeds.toArray
  while !stack.isEmpty do
    let some fid := stack.back? | break
    stack := stack.pop
    if let some d := lctx.find? fid then
      let s0 := match d.value? with | some v => collectExprFVars v {} | none => {}
      for f in collectExprFVars d.type s0 do
        if !closed.contains f then
          closed := closed.insert f; stack := stack.push f
  return closed

private def pruneHeavyGoal (mvar : MVarId) : MetaM MVarId :=
  mvar.withContext do
    let lctx ← getLCtx
    let mut heavy : FVarIdSet := {}
    for d in lctx do
      if !d.isImplementationDetail then
        let ty ← instantiateMVars d.type
        let valHeavy ← match d.value? with
          | some v => pure (exprHasHeavy heavy (← instantiateMVars v))
          | none => pure false
        if exprHasHeavy heavy ty || valHeavy then
          heavy := heavy.insert d.fvarId
    let mut seeds := collectExprFVars (← instantiateMVars (← mvar.getType)) {}
    for d in lctx do
      if !d.isImplementationDetail && !heavy.contains d.fvarId then
        if (← isProp d.type) || d.binderInfo == .instImplicit then
          seeds := seeds.insert d.fvarId
    let keep := depClosure lctx seeds
    let mut toClear : Array FVarId := #[]
    for d in lctx do
      if !d.isImplementationDetail && !keep.contains d.fvarId then
        toClear := toClear.push d.fvarId
    if toClear.isEmpty then return mvar else mvar.tryClearMany toClear

private def collectConnectedPropHyps (mvar : MVarId) : MetaM (Array FVarId) :=
  mvar.withContext do
    let lctx ← getLCtx
    let mut heavy : FVarIdSet := {}
    let mut cands : Array LocalDecl := #[]
    for d in lctx do
      if !d.isImplementationDetail then
        let ty ← instantiateMVars d.type
        if exprHasHeavy heavy ty then heavy := heavy.insert d.fvarId
        else if ← isProp ty then cands := cands.push d
    let mut selected : FVarIdSet := {}
    let mut relFVars := collectExprFVars (← instantiateMVars (← mvar.getType)) {}
    for _ in [:8] do
      let prev := relFVars
      let mut changed := false
      for d in cands do
        if !selected.contains d.fvarId && exprMentionsAnyFVar d.type prev then
          selected := selected.insert d.fvarId
          relFVars := collectExprFVars d.type relFVars
          changed := true
      if !changed then break
    return cands.filterMap fun d => if selected.contains d.fvarId then some d.fvarId else none

private def runClearExceptImpl (explicitHyps : Option (Array (TSyntax `term))) :
    TacticM Unit := do
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  let gPruned ← g.withContext do
    let mut cur := g
    let mut keep : FVarIdSet := {}
    let mut idx : Nat := 0
    match explicitHyps with
    | some hs =>
      for stx in hs do
        let e ← cur.withContext do
          let t ← Term.elabTerm stx none
          Term.synthesizeSyntheticMVarsNoPostponing
          return (← instantiateMVars t).consumeMData
        if e.isFVar then
          keep := keep.insert e.fvarId!
        else
          let ty ← cur.withContext do instantiateMVars (← inferType e)
          cur ← cur.assert (Name.mkSimple s!"_clear_keep_{idx}") ty e
          let (fid, cur') ← cur.intro1P
          cur := cur'; keep := keep.insert fid; idx := idx + 1
    | none =>
      for fid in ← collectConnectedPropHyps g do
        keep := keep.insert fid
    cur.withContext do
      let tgt ← instantiateMVars (← cur.getType)
      let closure := depClosure (← getLCtx) (collectExprFVars tgt keep)
      let mut toClear : Array FVarId := #[]
      for d in ← getLCtx do
        if !d.isImplementationDetail && !closure.contains d.fvarId then
          if (← isProp d.type) || d.isLet then
            toClear := toClear.push d.fvarId
      cur.tryClearMany toClear
  replaceMainGoal [gPruned]

@[tactic clearExceptAutoTac] public def evalClearExceptAuto : Tactic := fun _ =>
  runClearExceptImpl none

@[tactic clearExceptListTac] public def evalClearExceptList : Tactic := fun stx => do
  let `(tactic| clearexcept [ $hs,* ]) := stx | throwUnsupportedSyntax
  runClearExceptImpl (some hs.getElems)

private def unwrapEq? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let e := (← instantiateMVars e).consumeMData
  if let some r := e.eq? then return some r
  return (← whnfR e).consumeMData.eq?

private def asBvToNat? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.toNat 2 then some (e.getArg! 0, e.getArg! 1)
  else if e.isAppOfArity ``UInt8.toNat 1 then
    some (mkNatLit 8, mkApp (mkConst ``UInt8.toBitVec) e.appArg!)
  else if e.isAppOfArity ``UInt16.toNat 1 then
    some (mkNatLit 16, mkApp (mkConst ``UInt16.toBitVec) e.appArg!)
  else if e.isAppOfArity ``UInt32.toNat 1 then
    some (mkNatLit 32, mkApp (mkConst ``UInt32.toBitVec) e.appArg!)
  else if e.isAppOfArity ``UInt64.toNat 1 then
    some (mkNatLit 64, mkApp (mkConst ``UInt64.toBitVec) e.appArg!)
  else none

private def tryExtractUpperBitBound (hExpr ty : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let ty := ty.consumeMData
  let mkLt (lhs rhs hPrf : Lean.Expr) : MetaM (Option Lean.Expr) := do
    let some (wE, xE) := asBvToNat? lhs | return none
    let rhsC := rhs.consumeMData
    if rhsC.isAppOfArity ``HPow.hPow 6 then
      if (← Meta.getNatValue? (rhsC.getArg! 4)) == some 2 then
        return some (mkApp4 (mkConst ``bv_getLsbD_false_of_toNat_lt_two_pow)
          wE (rhsC.getArg! 5) xE hPrf)
    if let some b ← Meta.getNatValue? rhsC then
      if 0 < b && b ≤ 2 ^ 64 then
        let kE := mkNatLit (if b ≤ 1 then 0 else Nat.log2 (b - 1) + 1)
        return some (mkAppN (mkConst ``bv_getLsbD_false_of_toNat_lt_ble)
          #[wE, rhs, kE, xE, hPrf, ← mkEqRefl (mkConst ``Bool.true)])
    return none
  let mkLe (lhs rhs hPrf : Lean.Expr) : MetaM (Option Lean.Expr) := do
    let some (wE, xE) := asBvToNat? lhs | return none
    if let some b ← Meta.getNatValue? rhs.consumeMData then
      if b < 2 ^ 64 then
        let kE := mkNatLit (if b == 0 then 0 else Nat.log2 b + 1)
        return some (mkAppN (mkConst ``bv_getLsbD_false_of_toNat_le_ble)
          #[wE, rhs, kE, xE, hPrf, ← mkEqRefl (mkConst ``Bool.true)])
    return none
  if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 0).isConstOf ``Nat then
    return ← mkLt (ty.getArg! 2) (ty.getArg! 3) hExpr
  if ty.isAppOfArity ``LE.le 4 && (ty.getArg! 0).isConstOf ``Nat then
    return ← mkLe (ty.getArg! 2) (ty.getArg! 3) hExpr
  return none

private def injectBitHyps (mvar : MVarId) : MetaM (MVarId × Array FVarId) :=
  mvar.withContext do
    let decls := (← getLCtx).decls.toArray.filterMap id
    let mut cur := mvar
    let mut eqFVars : Array FVarId := #[]
    let mut idx : Nat := 0
    for d in decls do
      if d.isImplementationDetail then continue
      let ty ← cur.withContext do instantiateMVars d.type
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
          let nm := Name.mkSimple s!"_bvbits_eq_{idx}"
          cur ← cur.assert nm bitEqTy bitEqPrf
          let (fid, cur') ← cur.intro1P
          cur := cur'; eqFVars := eqFVars.push fid; idx := idx + 1
          continue
      if let some prf ← cur.withContext (tryExtractUpperBitBound d.toExpr ty) then
        let nm := Name.mkSimple s!"_bvbits_bnd_{idx}"
        cur ← cur.assert nm (← cur.withContext (inferType prf)) prf
        let (_, cur') ← cur.intro1P
        cur := cur'; idx := idx + 1
    return (cur, eqFVars)

private def bitNormBaseConsts : Array Name := #[
  ``BitVec.zeroExtend_eq_setWidth, ``BitVec.truncate_eq_setWidth,
  ``LeanQbe.T.BvHom.extractLsb'_zero_eq_setWidth,
  ``BitVec.getLsbD_zero, ``BitVec.getLsbD_allOnes, ``BitVec.getLsbD_ofBool,
  ``BitVec.getLsbD_and, ``BitVec.getLsbD_or, ``BitVec.getLsbD_xor, ``BitVec.getLsbD_not,
  ``BitVec.getLsbD_setWidth, ``BitVec.getLsbD_signExtend,
  ``BitVec.getLsbD_extractLsb', ``BitVec.getLsbD_extractLsb,
  ``BitVec.getLsbD_append, ``BitVec.getLsbD_cast,
  ``BitVec.getLsbD_rotateLeft, ``BitVec.getLsbD_rotateRight,
  ``BitVec.getLsbD_reverse, ``BitVec.getLsbD_replicate, ``BitVec.getLsbD_cons,
  ``BitVec.getLsbD_shiftLeft, ``BitVec.getLsbD_ushiftRight, ``BitVec.getLsbD_sshiftRight,
  ``BitVec.msb_eq_getLsbD_last, ``BitVec.getLsbD_ofNat,
  ``Nat.testBit_and, ``Nat.testBit_or, ``Nat.testBit_xor,
  ``Nat.testBit_shiftLeft, ``Nat.testBit_shiftRight,
  ``Nat.testBit_two_pow_sub_one, ``Nat.testBit_mod_two_pow, ``Nat.testBit_two_pow,
  ``LeanQbe.T.bv_cast_getLsbD, ``LeanQbe.T.bv_getLsbD_ofNat_toNat,
  ``LeanQbe.T.bv_getLsbD_ofNat_two_pow, ``LeanQbe.T.bv_getLsbD_ofNat_two_pow_sub_one,
  ``Bool.and_true, ``Bool.true_and, ``Bool.and_false, ``Bool.false_and,
  ``Bool.or_true, ``Bool.true_or, ``Bool.or_false, ``Bool.false_or,
  ``Bool.not_true, ``Bool.not_false,
  ``Nat.add_zero, ``Nat.zero_add, ``Nat.sub_zero, ``Nat.mul_zero, ``Nat.zero_mul,
  ``Nat.sub_self, ``Nat.not_lt_zero, ``Nat.zero_le, ``decide_true, ``decide_false
]

private def runBitNormOnCurrent (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma))
    (hypFVars : Array FVarId) (useLaneSimproc : Bool := false) : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  let g ← getMainGoal
  let res? ← g.withContext do
    let mut thms ← match (← getSimpExtension? `bv_bit_simp) with
      | some ext => ext.getTheorems
      | none => pure {}
    for c in bitNormBaseConsts do
      thms ← thms.addConst c
    let mut simprocs : Simp.Simprocs := {}
    if let some pExt ← Simp.getSimprocExtension? `bv_bit_simp then
      simprocs ← pExt.getSimprocs
    simprocs ← simprocs.add ``bvBitsLitGetLsbDSimproc false
    if useLaneSimproc then
      simprocs ← simprocs.add ``bvBitsLaneArithSimproc true
    let ctx ← Simp.mkContext
      (config := { failIfUnchanged := false, zeta := true, zetaDelta := true, maxSteps := 100000 })
      (simpTheorems := #[thms])
    let liveHyps ← hypFVars.filterM fun fid => return (← fid.findDecl?).isSome
    let (res?, _) ← simpGoal g ctx #[simprocs] (simplifyTarget := true) (fvarIdsToSimp := liveHyps)
    return res?
  match res? with
  | none => replaceMainGoal []
  | some (_, g') =>
    replaceMainGoal [g']
    if !extra.isEmpty then
      evalTactic (← `(tactic| try simp (config := { failIfUnchanged := false }) only [$extra,*]))

private def tryCloseTac (tac : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  try
    tac
    if (← getUnsolvedGoals).isEmpty then return true
    s.restore; return false
  catch _ =>
    s.restore; return false

private partial def collectMaskWitnessBits (w : Nat) (e : Lean.Expr)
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

private def tryCloseBvNe (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :
    TacticM Bool :=
  tryCloseTac do
    let g ← getMainGoal
    let tgt := (← g.withContext (instantiateMVars (← g.getType))).consumeMData
    let nePair? ← g.withContext do
      if tgt.isAppOfArity ``Ne 3 then
        return some (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2)
      if let some inner := tgt.not? then return ← unwrapEq? inner
      return none
    let some (α, _, _) := nePair? | failure
    let αR ← g.withContext (whnfR α)
    let (hFid, g1) ← g.intro1P
    let mut cur := g1
    let mut extraFVars : Array FVarId := #[]
    if αR.isAppOfArity ``BitVec 1 then
      if let some w ← Meta.getNatValue? αR.appArg! then
        if 0 < w && w ≤ 64 then
          let hDecl ← cur.withContext hFid.getDecl
          if let some (_, lhs, rhs) ← cur.withContext (unwrapEq? hDecl.type) then
            let mut bits : Array Nat := #[0, w - 1]
            bits ← cur.withContext (collectMaskWitnessBits w lhs bits)
            bits ← cur.withContext (collectMaskWitnessBits w rhs bits)
            for i in [:bits.size] do
              let b := bits[i]!
              if b < w then
                let jE := mkNatLit b
                let prfBit ← cur.withContext do
                  let f ← withLocalDeclD `_z αR fun z =>
                    mkLambdaFVars #[z] (mkApp3 (mkConst ``BitVec.getLsbD) αR.appArg! z jE)
                  mkCongrArg f hDecl.toExpr
                let nm := Name.mkSimple s!"_bvbits_ne_{i}"
                cur ← cur.assert nm (← cur.withContext (inferType prfBit)) prfBit
                let (fid, cur') ← cur.intro1P
                cur := cur'; extraFVars := extraFVars.push fid
    let (g2, eqFVars) ← injectBitHyps cur
    replaceMainGoal [g2]
    runBitNormOnCurrent extra (eqFVars ++ extraFVars)
    evalTactic (← `(tactic| grind (hom := true)))

private def exprHasBitwiseOp (e : Lean.Expr) : Bool :=
  (e.find? fun
    | .const nm _ =>
      nm == ``HAnd.hAnd || nm == ``HOr.hOr || nm == ``HXor.hXor ||
      nm == ``Complement.complement || nm == ``HShiftLeft.hShiftLeft ||
      nm == ``HShiftRight.hShiftRight || nm == ``BitVec.extractLsb' ||
      nm == ``BitVec.extractLsb || nm == ``BitVec.append
    | _ => false).isSome

private def tryReducibleRefl : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  let g ← getMainGoal
  let some (_, lhs, rhs) ← g.withContext (unwrapEq? (← g.getType)) | return false
  if ← g.withContext (withoutModifyingState (withReducible (isDefEq lhs rhs))) then
    if ← g.withContext (withReducible (isDefEq lhs rhs)) then
      g.assign (← g.withContext (mkEqRefl lhs))
      replaceMainGoal []
      return true
  return false

private def exprPrefersByteLanes (e : Lean.Expr) : Bool :=
  (e.find? fun sub =>
    if sub.isAppOfArity ``HShiftLeft.hShiftLeft 6 || sub.isAppOfArity ``HShiftRight.hShiftRight 6 ||
        sub.isAppOfArity ``HDiv.hDiv 6 || sub.isAppOfArity ``HMod.hMod 6 then
      (sub.getArg! 5 |>.find? fun
        | .lit (.natVal n) => n ≥ 8 && n % 8 == 0
        | _ => false).isSome
    else false).isSome

private def tryByteLanes (laneThm : Name)
    (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Bool :=
  tryCloseTac do
    let (gH, eqFVars) ← injectBitHyps (← getMainGoal)
    let [gExt] ← gH.apply (mkConst ``BitVec.eq_of_getLsbD_eq) | failure
    let laneSubgoals ← gExt.apply (mkConst laneThm)
    setGoals laneSubgoals
    for lg in laneSubgoals do
      setGoals [lg]
      let (_, lg1) ← lg.intro1P
      let (_, lg2) ← lg1.intro1P
      setGoals [lg2]
      runBitNormOnCurrent extra eqFVars true
      if !(← getUnsolvedGoals).isEmpty then
        if !(← tryReducibleRefl) then
          evalTactic (← `(tactic| first | omega | grind (hom := true)))
    setGoals []

private def tryDirectBitExt (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :
    TacticM Bool :=
  tryCloseTac do
    let (gH, eqFVars) ← injectBitHyps (← getMainGoal)
    let [gExt] ← gH.apply (mkConst ``BitVec.eq_of_getLsbD_eq) | failure
    let (_, g1) ← gExt.intro1P
    let (_, g2) ← g1.intro1P
    replaceMainGoal [g2]
    runBitNormOnCurrent extra eqFVars true
    if !(← getUnsolvedGoals).isEmpty then
      if !(← tryReducibleRefl) then
        evalTactic (← `(tactic| first | omega | grind (hom := true)))

private def uintOmegaConsts : Array Name := #[
  ``u8_eq_iff, ``u16_eq_iff, ``u32_eq_iff, ``u64_eq_iff,
  ``u8_ofNat_lit_toNat, ``u16_ofNat_lit_toNat, ``u32_ofNat_lit_toNat, ``u64_ofNat_lit_toNat,
  ``UInt8.toNat_ofNat', ``UInt16.toNat_ofNat', ``UInt32.toNat_ofNat', ``UInt64.toNat_ofNat',
  ``UInt8.le_iff_toNat_le, ``UInt16.le_iff_toNat_le,
  ``UInt32.le_iff_toNat_le, ``UInt64.le_iff_toNat_le,
  ``UInt8.lt_iff_toNat_lt, ``UInt16.lt_iff_toNat_lt,
  ``UInt32.lt_iff_toNat_lt, ``UInt64.lt_iff_toNat_lt,
  ``UInt8.toNat_zero, ``UInt16.toNat_zero, ``UInt32.toNat_zero, ``UInt64.toNat_zero,
  ``UInt8.toNat_add, ``UInt16.toNat_add, ``UInt32.toNat_add, ``UInt64.toNat_add,
  ``UInt8.toNat_sub, ``UInt16.toNat_sub, ``UInt32.toNat_sub, ``UInt64.toNat_sub,
  ``UInt8.toNat_mul, ``UInt16.toNat_mul, ``UInt32.toNat_mul, ``UInt64.toNat_mul,
  ``UInt8.toNat_div, ``UInt16.toNat_div, ``UInt32.toNat_div, ``UInt64.toNat_div,
  ``UInt8.toNat_mod, ``UInt16.toNat_mod, ``UInt32.toNat_mod, ``UInt64.toNat_mod,
  ``UInt8.toNat_toUInt16, ``UInt8.toNat_toUInt32, ``UInt8.toNat_toUInt64,
  ``UInt16.toNat_toUInt32, ``UInt16.toNat_toUInt64,
  ``UInt32.toNat_toUInt64, ``UInt64.toNat_toUInt32
]

private def exprMentionsUInt (e : Lean.Expr) : Bool :=
  (e.find? fun
    | .const nm _ =>
      nm == ``UInt8 || nm == ``UInt16 || nm == ``UInt32 || nm == ``UInt64 ||
      nm == ``UInt8.toNat || nm == ``UInt16.toNat || nm == ``UInt32.toNat || nm == ``UInt64.toNat
    | _ => false).isSome

private def collectLeafUIntTerms (e : Lean.Expr)
    (seen : Std.HashSet (Name × Lean.Expr)) : MetaM (Std.HashSet (Name × Lean.Expr)) := do
  let ref ← IO.mkRef seen
  e.forEach fun sub => do
    if sub.hasLooseBVars then return
    try
      let ty ← whnf (← inferType sub)
      let some nm := ty.constName? | return
      if nm == ``UInt8 || nm == ``UInt16 || nm == ``UInt32 || nm == ``UInt64 then
        let fn := sub.getAppFn
        let isArith := fn.isConstOf ``HAdd.hAdd || fn.isConstOf ``HSub.hSub ||
          fn.isConstOf ``HMul.hMul || fn.isConstOf ``HDiv.hDiv || fn.isConstOf ``HMod.hMod ||
          fn.isConstOf ``OfNat.ofNat || fn.isConstOf ``UInt8.ofNat ||
          fn.isConstOf ``UInt16.ofNat || fn.isConstOf ``UInt32.ofNat ||
          fn.isConstOf ``UInt64.ofNat
        if !isArith then
          ref.modify (·.insert (nm, sub))
    catch _ => pure ()
  ref.get

private def tryUIntArithOmega : TacticM Bool :=
  tryCloseTac do
    let mut g ← getMainGoal
    let (uItems, propHyps) ← g.withContext do
      let mut items ← collectLeafUIntTerms (← g.getType) {}
      let mut hyps : Array FVarId := #[]
      for d in ← getLCtx do
        if !d.isImplementationDetail then
          if ← isProp d.type then
            hyps := hyps.push d.fvarId
            items ← collectLeafUIntTerms d.type items
      pure (items, hyps)
    let mut idx : Nat := 0
    for (tyNm, xE) in uItems do
      let ltThm :=
        if tyNm == ``UInt8 then ``UInt8.toNat_lt
        else if tyNm == ``UInt16 then ``UInt16.toNat_lt
        else if tyNm == ``UInt32 then ``UInt32.toNat_lt
        else ``UInt64.toNat_lt
      let prf := mkApp (mkConst ltThm) xE
      let bTy ← g.withContext (inferType prf)
      g ← g.assert (Name.mkSimple s!"_u_bnd_{idx}") bTy prf
      let (_, g') ← g.intro1P
      g := g'; idx := idx + 1
    let res? ← g.withContext do
      let mut thms : SimpTheorems := {}
      for c in uintOmegaConsts do
        thms ← thms.addConst c
      let ctx ← Simp.mkContext
        (config := { failIfUnchanged := false, maxSteps := 100000 })
        (simpTheorems := #[thms])
      let live ← propHyps.filterM fun fid => return (← fid.findDecl?).isSome
      let (r?, _) ← simpGoal g ctx #[] (simplifyTarget := true) (fvarIdsToSimp := live)
      return r?
    match res? with
    | none => replaceMainGoal []
    | some (_, g') =>
      replaceMainGoal [g']
      evalTactic (← `(tactic| omega))

private def exprMentionsBvCmpBool (e : Lean.Expr) : Bool :=
  (e.find? fun
    | .const nm _ =>
      nm == ``BitVec.ult || nm == ``BitVec.ule || nm == ``BitVec.slt || nm == ``BitVec.sle
    | _ => false).isSome

private partial def solveSingleBvGoal (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :
    TacticM Unit := do
  let g0 :: tail ← getGoals | return
  setGoals [g0]
  let mut g := g0
  let tgt0 := (← g.withContext (instantiateMVars (← g.getType))).consumeMData
  if tgt0.isAppOfArity ``And 2 then
    let [g1, g2] ← g.apply (mkConst ``And.intro) | failure
    setGoals [g1]; solveSingleBvGoal extra
    let rem1 ← getUnsolvedGoals
    setGoals [g2]; solveSingleBvGoal extra
    let rem2 ← getUnsolvedGoals
    setGoals (rem1 ++ rem2 ++ tail)
    return
  if tgt0.isForall || tgt0.isLet then
    g := (← g.intros).2
  g ← pruneHeavyGoal g
  setGoals [g]
  if ← tryReducibleRefl then setGoals tail; return
  if ← tryCloseTac (evalTactic (← `(tactic| assumption))) then setGoals tail; return
  let tgtPruned ← g.withContext (instantiateMVars (← g.getType))
  if exprMentionsBvCmpBool tgtPruned then
    if ← tryCloseTac (evalTactic (← `(tactic| (
        try simp only [BitVec.ult_eq_decide, BitVec.ule_eq_decide,
          BitVec.slt_eq_decide, BitVec.sle_eq_decide,
          decide_eq_true_eq, Bool.decide_eq_false, decide_eq_false_iff_not] at *
        first | omega | bv_omega)))) then
      setGoals tail; return
  if !exprHasBitwiseOp tgtPruned then
    if ← tryCloseTac (evalTactic (← `(tactic| first | omega | bv_omega))) then
      setGoals tail; return
    if exprMentionsUInt tgtPruned then
      if ← tryUIntArithOmega then setGoals tail; return
  let gCur ← getMainGoal
  if let some (α, _, _) ← gCur.withContext (unwrapEq? (← gCur.getType)) then
    let αR ← gCur.withContext (whnfR α)
    let uEq? :=
      if αR.isConstOf ``UInt8 then some ``UInt8.eq_of_toBitVec_eq
      else if αR.isConstOf ``UInt16 then some ``UInt16.eq_of_toBitVec_eq
      else if αR.isConstOf ``UInt32 then some ``UInt32.eq_of_toBitVec_eq
      else if αR.isConstOf ``UInt64 then some ``UInt64.eq_of_toBitVec_eq
      else none
    if let some uEq := uEq? then
      if let [g1] ← gCur.apply (mkConst uEq) then
        replaceMainGoal [g1]
  let gBv ← getMainGoal
  if let some (α, _, _) ← gBv.withContext (unwrapEq? (← gBv.getType)) then
    let αR ← gBv.withContext (whnfR α)
    if αR.isAppOfArity ``BitVec 1 then
      let wOpt ← gBv.withContext (Meta.getNatValue? αR.appArg!)
      let laneThm? := match wOpt with
        | some 16 => some ``nat_byte_lanes_16
        | some 24 => some ``nat_byte_lanes_24
        | some 32 => some ``nat_byte_lanes_32
        | some 64 => some ``nat_byte_lanes_64
        | _ => none
      let preferLanes := exprPrefersByteLanes (← gBv.withContext (instantiateMVars (← gBv.getType)))
      if preferLanes then
        if let some laneThm := laneThm? then
          if ← tryByteLanes laneThm extra then setGoals tail; return
        if ← tryDirectBitExt extra then setGoals tail; return
      else
        if ← tryDirectBitExt extra then setGoals tail; return
        if let some laneThm := laneThm? then
          if ← tryByteLanes laneThm extra then setGoals tail; return
  if ← tryCloseBvNe extra then setGoals tail; return
  evalTactic (← `(tactic| first | bv_omega | omega | grind (hom := true)))
  let rem ← getUnsolvedGoals
  setGoals (rem ++ tail)

@[tactic c0BvBitsTac] public def evalC0BvBits : Tactic := fun stx => do
  let `(tactic| c0_bv_bits $[ [ $extra,* ] ]?) := stx | throwUnsupportedSyntax
  let extraArr := extra.map (·.getElems) |>.getD #[]
  solveSingleBvGoal extraArr

end

end LeanQbe.T.BvBits
