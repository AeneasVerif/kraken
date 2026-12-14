/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.BvBits
meta import LeanQbe.T.Logic.BvBits
public meta import LeanQbe.T.Logic.BvBitCoreTactics

/-!
# `BvBits` Meta Tactic Engine (`LeanQbe.T.Logic.BvBitsTactics`)

`meta`-phase implementation of `c0_bv_bits` and `clearexcept` (`0` `public meta import`), split out
of `LeanQbe.T.Logic.BvBits` so pure lemma importers never deserialize compiled tactic IR.
-/

set_option autoImplicit false

namespace LeanQbe.T.BvBits

public meta section
open Lean Meta Elab Tactic LeanQbe.T.BvBitCore

private def bvBitsCoreLemmas : BitCoreLemmas :=
  { litZero := ``bv_getLsbD_lit_zero, litAllOnes := ``bv_getLsbD_lit_allOnes
    litBit := ``bv_getLsbD_lit_bit, litLow := ``bv_getLsbD_lit_low
    litRange := ``bv_getLsbD_lit_range, litOr := ``bv_getLsbD_lit_or
    bndLtPow := ``bv_getLsbD_false_of_toNat_lt_two_pow
    bndLtBle := ``bv_getLsbD_false_of_toNat_lt_ble
    bndLeBle := ``bv_getLsbD_false_of_toNat_le_ble }

simproc_decl bvBitsLitGetLsbDSimproc (BitVec.getLsbD _ _) :=
  bvLitGetLsbDSimprocCore bvBitsCoreLemmas (unfoldDefs := false)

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
  let mkDone (rhs prf : Lean.Expr) : Simp.Step := .done { expr := rhs, proof? := some prf }
  if (e0.isAppOfArity ``HAdd.hAdd 6 || e0.isAppOfArity ``HMul.hMul 6 ||
      e0.isAppOfArity ``HSub.hSub 6) && (e0.getArg! 0).isConstOf ``Nat &&
      (e0.getArg! 1).isConstOf ``Nat && (e0.getArg! 2).isConstOf ``Nat then
    if let some a ← Meta.getNatValue? (e0.getArg! 4) then
      if let some b ← Meta.getNatValue? (e0.getArg! 5) then
        if a ≤ 65536 && b ≤ 65536 then
          let lit := mkNatLit (if e0.isAppOfArity ``HAdd.hAdd 6 then a + b
            else if e0.isAppOfArity ``HMul.hMul 6 then a * b else a - b)
          if lit != e0 then
            if ← withDefault (isDefEq e lit) then return mkDone lit (← mkEqRefl e)
  if e0.isAppOfArity ``HAdd.hAdd 6 && (e0.getArg! 0).isConstOf ``Nat then
    let aE := e0.getArg! 4
    if let some a ← Meta.getNatValue? aE then
      if let some (b, bE, rE) ← asConstAddFVar? (e0.getArg! 5) then
        let kE := mkNatLit (a + b)
        return mkDone (← mkAppM ``HAdd.hAdd #[kE, rE])
          (mkAppN (mkConst ``lane_add_assoc_lit) #[aE, bE, rE, kE, ← mkEqRefl kE])
  if e0.isAppOfArity ``HSub.hSub 6 && (e0.getArg! 0).isConstOf ``Nat then
    let (lhs, dE) := ((e0.getArg! 4).consumeMData, e0.getArg! 5)
    if let some d ← Meta.getNatValue? dE then
      if lhs.isFVar && 8 ≤ d then
        if let some hr ← findLaneBoundHyp? lhs then
          return mkDone (mkNatLit 0)
            (mkApp4 (mkConst ``lane_sub_zero) lhs dE hr (← mkEqRefl (mkConst ``Bool.true)))
      if let some (c, cE, rE) ← asConstAddFVar? lhs then
        if d == c then
          if ← withDefault (isDefEq cE dE) then
            return mkDone rE (mkApp2 (mkConst ``Nat.add_sub_cancel_left) dE rE)
        else if d < c then
          let kE := mkNatLit (c - d)
          if ← withDefault (isDefEq (← mkAppM ``HAdd.hAdd #[dE, kE]) cE) then
            return mkDone (← mkAppM ``HAdd.hAdd #[kE, rE])
              (mkAppN (mkConst ``lane_add_sub) #[cE, rE, dE, kE, ← mkEqRefl cE])
        else if c + 8 ≤ d then
          if let some hr ← findLaneBoundHyp? rE then
            return mkDone (mkNatLit 0) (mkAppN (mkConst ``lane_add_sub_zero)
              #[cE, rE, dE, hr, ← mkEqRefl (mkConst ``Bool.true)])
  if (e0.isAppOfArity ``HDiv.hDiv 6 || e0.isAppOfArity ``HMod.hMod 6) &&
      (e0.getArg! 0).isConstOf ``Nat then
    if (← Meta.getNatValue? (e0.getArg! 5)) == some 8 then
      let isDiv := e0.isAppOfArity ``HDiv.hDiv 6; let lhs := (e0.getArg! 4).consumeMData
      if lhs.isFVar then
        if let some hr ← findLaneBoundHyp? lhs then
          return if isDiv then
            mkDone (mkNatLit 0) (mkApp3 (mkConst ``Nat.div_eq_of_lt) lhs (mkNatLit 8) hr)
          else mkDone lhs (mkApp3 (mkConst ``Nat.mod_eq_of_lt) lhs (mkNatLit 8) hr)
      if let some (c, cE, rE) ← asConstAddFVar? lhs then
        if c % 8 == 0 then
          if let some hr ← findLaneBoundHyp? rE then
            let qE := mkNatLit (c / 8); let hq ← mkEqRefl cE
            return if isDiv then mkDone qE (mkAppN (mkConst ``lane_add_div8) #[cE, rE, qE, hr, hq])
              else mkDone rE (mkAppN (mkConst ``lane_add_mod8) #[cE, rE, qE, hr, hq])
  if e0.isAppOfArity ``decide 2 then
    let p := (e0.getArg! 0).consumeMData; let tRefl ← mkEqRefl (mkConst ``Bool.true)
    let bT := mkConst ``Bool.true; let bF := mkConst ``Bool.false
    if p.isAppOfArity ``LT.lt 4 && (p.getArg! 0).isConstOf ``Nat then
      let (lhs, mE) := ((p.getArg! 2).consumeMData, p.getArg! 3)
      if let some m ← Meta.getNatValue? mE then
        if lhs.isFVar && 8 ≤ m then
          if let some hr ← findLaneBoundHyp? lhs then
            return mkDone bT (mkApp4 (mkConst ``lane_decide_lt_true) lhs mE hr tRefl)
        if let some (c, cE, rE) ← asConstAddFVar? lhs then
          if m ≤ c then
            return mkDone bF (mkApp4 (mkConst ``lane_decide_add_lt_false) cE rE mE tRefl)
          if c + 8 ≤ m then
            if let some hr ← findLaneBoundHyp? rE then
              return mkDone bT (mkAppN (mkConst ``lane_decide_add_lt_true) #[cE, rE, mE, hr, tRefl])
    if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).isConstOf ``Nat then
      let (lE, rhs) := (p.getArg! 2, (p.getArg! 3).consumeMData)
      if let some l ← Meta.getNatValue? lE then
        if rhs.isFVar && 8 ≤ l then
          if let some hr ← findLaneBoundHyp? rhs then
            return mkDone bF (mkApp4 (mkConst ``lane_decide_le_false) lE rhs hr tRefl)
        if let some (c, cE, rE) ← asConstAddFVar? rhs then
          if l ≤ c then
            return mkDone bT (mkApp4 (mkConst ``lane_decide_le_add_true) lE cE rE tRefl)
          if c + 8 ≤ l then
            if let some hr ← findLaneBoundHyp? rE then
              return mkDone bF
                (mkAppN (mkConst ``lane_decide_le_add_false) #[lE, cE, rE, hr, tRefl])
  return .continue

end

meta section

open Lean Meta Elab Tactic LeanQbe.T.BvBitCore

private def pruneHeavyGoal (mvar : MVarId) : MetaM MVarId :=
  pruneHeavyGoalCore mvar (checkWhnfR := false)

private def collectConnectedPropHyps (mvar : MVarId) : MetaM (Array FVarId) :=
  mvar.withContext do
    let lctx ← getLCtx
    let mut heavy : FVarIdSet := {}
    let mut cands : Array LocalDecl := #[]
    for d in lctx do
      if !d.isImplementationDetail then
        let ty ← instantiateMVars d.type
        if exprHasHeavy (fun _ => false) heavy ty then heavy := heavy.insert d.fvarId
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

private def injectBitHyps (mvar : MVarId) : MetaM (MVarId × Array FVarId) :=
  injectBitHypsCore bvBitsCoreLemmas "_bvbits" mvar

private def bitNormBaseConsts : Array Name :=
  bitGetLsbDCommonConsts ++ #[
    ``LeanQbe.T.BvHom.extractLsb'_zero_eq_setWidth,
    ``BitVec.getLsbD_rotateLeft, ``BitVec.getLsbD_rotateRight,
    ``BitVec.getLsbD_reverse, ``BitVec.getLsbD_replicate, ``BitVec.getLsbD_cons,
    ``LeanQbe.T.bv_cast_getLsbD, ``LeanQbe.T.bv_getLsbD_ofNat_toNat,
    ``LeanQbe.T.bv_getLsbD_ofNat_two_pow, ``LeanQbe.T.bv_getLsbD_ofNat_two_pow_sub_one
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
  catch _ => s.restore; return false

private def tryCloseBvNe (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :
    TacticM Bool :=
  tryCloseTac do
    let some (g2, hyps) ← prepBvNeGoal bvBitsCoreLemmas "_bvbits" (← getMainGoal) | failure
    replaceMainGoal [g2]; runBitNormOnCurrent extra hyps
    evalTactic (← `(tactic| grind (hom := true)))

private def tryReducibleRefl : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  let g ← getMainGoal
  let some (_, lhs, rhs) ← g.withContext (unwrapEq? (← g.getType)) | return false
  if ← g.withContext (withoutModifyingState (withReducible (isDefEq lhs rhs))) then
    if ← g.withContext (withReducible (isDefEq lhs rhs)) then
      g.assign (← g.withContext (mkEqRefl lhs)); replaceMainGoal []; return true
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
  let closeLeaf (g : MVarId) (eqFVars : Array FVarId) : TacticM Unit := do
    setGoals [g]; runBitNormOnCurrent extra eqFVars true
    if !(← getUnsolvedGoals).isEmpty then
      if !(← tryReducibleRefl) then evalTactic (← `(tactic| first | omega | grind (hom := true)))
  tryCloseTac do
    let (gH, eqFVars) ← injectBitHyps (← getMainGoal)
    let [gExt] ← gH.apply (mkConst ``BitVec.eq_of_getLsbD_eq) | failure
    for lg in ← gExt.apply (mkConst laneThm) do
      let (_, lg1) ← lg.intro1P; let (_, lg2) ← lg1.intro1P; closeLeaf lg2 eqFVars
    setGoals []

private def tryDirectBitExt (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :
    TacticM Bool :=
  tryCloseTac do
    let some (g2, eqFVars) ← prepBitExtGoal bvBitsCoreLemmas "_bvbits" (← getMainGoal) | failure
    replaceMainGoal [g2]; runBitNormOnCurrent extra eqFVars true
    if !(← getUnsolvedGoals).isEmpty then
      if !(← tryReducibleRefl) then evalTactic (← `(tactic| first | omega | grind (hom := true)))

private def uintOmegaConsts : List Name :=
  let uArith (u : Name) : List Name :=
    [`toNat_ofNat', `le_iff_toNat_le, `lt_iff_toNat_lt, `toNat_zero, `toNat_add, `toNat_sub,
      `toNat_mul, `toNat_div, `toNat_mod].map (u ++ ·)
  [``u8_eq_iff, ``u16_eq_iff, ``u32_eq_iff, ``u64_eq_iff, ``u8_ofNat_lit_toNat,
    ``u16_ofNat_lit_toNat, ``u32_ofNat_lit_toNat, ``u64_ofNat_lit_toNat, ``UInt8.toNat_toUInt16,
    ``UInt8.toNat_toUInt32, ``UInt8.toNat_toUInt64, ``UInt16.toNat_toUInt32,
    ``UInt16.toNat_toUInt64, ``UInt32.toNat_toUInt64, ``UInt64.toNat_toUInt32] ++
  uArith ``UInt8 ++ uArith ``UInt16 ++ uArith ``UInt32 ++ uArith ``UInt64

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
      let mut items ← collectLeafUIntTerms (← g.getType) {}; let mut hyps : Array FVarId := #[]
      for d in ← getLCtx do
        if !d.isImplementationDetail && (← isProp d.type) then
          hyps := hyps.push d.fvarId; items ← collectLeafUIntTerms d.type items
      pure (items, hyps)
    let mut idx : Nat := 0
    for (tyNm, xE) in uItems do
      let ltThm := tyNm ++ `toNat_lt
      let prf := mkApp (mkConst ltThm) xE
      g ← g.assert (Name.mkSimple s!"_u_bnd_{idx}") (← g.withContext (inferType prf)) prf
      g := (← g.intro1P).2; idx := idx + 1
    let res? ← g.withContext do
      let mut thms : SimpTheorems := {}
      for c in uintOmegaConsts do thms ← thms.addConst c
      let ctx ← Simp.mkContext (config := { failIfUnchanged := false, maxSteps := 100000 })
        (simpTheorems := #[thms])
      let live ← propHyps.filterM fun fid => return (← fid.findDecl?).isSome
      return (← simpGoal g ctx #[] (simplifyTarget := true) (fvarIdsToSimp := live)).1
    match res? with
    | none => replaceMainGoal []
    | some (_, g') => replaceMainGoal [g']; evalTactic (← `(tactic| omega))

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
  let mut gBv ← getMainGoal
  if let some (α, _, _) ← gBv.withContext (unwrapEq? (← gBv.getType)) then
    let αR ← gBv.withContext (whnfR α)
    if let some uEq := uintEqOfToBitVec? αR then
      if let [g1] ← gBv.apply (mkConst uEq) then replaceMainGoal [g1]; gBv := g1
  if let some (α, _, _) ← gBv.withContext (unwrapEq? (← gBv.getType)) then
    let αR ← gBv.withContext (whnfR α)
    if αR.isAppOfArity ``BitVec 1 then
      let laneThm? := match ← gBv.withContext (Meta.getNatValue? αR.appArg!) with
        | some 16 => some ``nat_byte_lanes_16 | some 24 => some ``nat_byte_lanes_24
        | some 32 => some ``nat_byte_lanes_32 | some 64 => some ``nat_byte_lanes_64 | _ => none
      let prefer := exprPrefersByteLanes (← gBv.withContext (instantiateMVars (← gBv.getType)))
      let runLanes := match laneThm? with | some t => tryByteLanes t extra | none => pure false
      if prefer then
        if ← runLanes then setGoals tail; return
        if ← tryDirectBitExt extra then setGoals tail; return
      else
        if ← tryDirectBitExt extra then setGoals tail; return
        if ← runLanes then setGoals tail; return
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
