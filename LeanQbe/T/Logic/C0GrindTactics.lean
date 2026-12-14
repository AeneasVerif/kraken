module

import LeanQbe.T.Logic.C0GrindLemmas
public meta import Lean
public meta import LeanQbe.T.Logic.BvBitCoreTactics

/-!
# `C0Grind` Spatial-Pruning & Bitfield Tactic Engine (`Logic.C0GrindTactics`)

Internal `meta` implementation of `c0_grind`, `c0_omega`, `c0_bv_bit_grind`, `c0_bv_pack`, and
their bitmask / `.toNat` simprocs, imported via `public meta import` by `C0GrindSyntax` so
compiled IR stays out of non-`meta` proof closures.
-/

set_option autoImplicit false

namespace LeanQbe.T.C0Grind

public meta section

open Lean Meta Elab Tactic LeanQbe.T.BvBitCore

initialize heavyHeadHookRef : IO.Ref (Name → Bool) ← IO.mkRef fun _ => false

/-- Register an additional predicate recognizing heavy spatial/domain head constants to prune
in `c0_grind` / `c0_omega` / `c0_bv_bit_grind` / `c0_bv_pack`. -/
def registerHeavyHead (p : Name → Bool) : IO Unit :=
  heavyHeadHookRef.modify fun prev n => prev n || p n

private partial def collectSyntaxIdents (stx : Syntax) (acc : NameSet) : NameSet :=
  match stx with
  | .ident _ _ val _ => acc.insert val
  | .node _ _ args => args.foldl (fun s a => collectSyntaxIdents a s) acc
  | _ => acc

/-- Prune spatial `Mem 64` / `⋆` / `SepTree` / `SlabChain`, `wp` / `Env` / `Expr` / C0 AST, and
unreferenced local declarations while keeping all pure `Prop` hypotheses and dependencies. -/
private def pruneC0Goal (mvar : MVarId) (paramStxs : Array Syntax) : MetaM MVarId := do
  let extra ← heavyHeadHookRef.get
  let pNames := paramStxs.foldl (fun s stx => collectSyntaxIdents stx s) {}
  pruneHeavyGoalCore mvar extra pNames true

/-! ## 4. Bitmask Literal `getLsbD` Decomposition & Bound Projection -/

/-- Kernel-sound pre-simproc implementation decomposing closed `BitVec w` (`w ≤ 64`) mask
`getLsbD` terms into linear `Nat` bit-range predicates via `Eq.refl`. -/
def bvLitGetLsbDSimprocImpl : Simp.Simproc :=
  bvLitGetLsbDSimprocCore c0GrindCoreLemmas (unfoldDefs := true)

private initialize bitSimpKitRef : IO.Ref (Option SimpKitEntry) ← IO.mkRef none

private def runBitGetLsbDSimp (bitSimprocName : Name) (mvar : MVarId) (hyps : Array FVarId) :
    MetaM (Option MVarId) :=
  runSimpKitGoal mvar bitSimpKitRef bitGetLsbDCommonConsts bitSimprocName false 100000 hyps

private def runGrindOnMain (ref : Syntax) (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Unit := do
  let config ← elabGrindConfig configStx
  evalGrindCore ref { config with hom := true } none params? none (identity := `c0_grind)


def evalC0GrindImpl (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Unit := do
  let paramRaw := params?.map (·.getElems.map (·.raw)) |>.getD #[]
  let g' ← pruneC0Goal (← getMainGoal) paramRaw
  replaceMainGoal [g']
  runGrindOnMain (← getRef) configStx params?

def evalC0OmegaImpl (tk : Syntax) (configStx : TSyntax ``Parser.Tactic.optConfig) :
    TacticM Unit := do
  let g' ← pruneC0Goal (← getMainGoal) #[]
  replaceMainGoal [g']
  evalTactic (← `(tactic| omega%$tk $configStx))

private def isBitEqConclusion (ty : Lean.Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun _ body => do
    let some (α, _, _) ← unwrapEq? body | return false
    let αR ← whnfR α
    return αR.isAppOfArity ``BitVec 1 || αR.isConstOf ``UInt8 ||
      αR.isConstOf ``UInt16 || αR.isConstOf ``UInt32 || αR.isConstOf ``UInt64

private def runBitExtCore (bitSimprocName : Name) (g0 : MVarId) (ref : Syntax)
    (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Unit := do
  if let some (g3, eqHyps) ← prepBitExtGoal c0GrindCoreLemmas "_c0_bit" g0 then
    match ← runBitGetLsbDSimp bitSimprocName g3 eqHyps with
    | none => replaceMainGoal []; return
    | some g4 =>
      replaceMainGoal [g4]
      runGrindOnMain ref configStx params?
      return
  replaceMainGoal [g0]
  runGrindOnMain ref configStx params?


def evalC0BvBitGrindImpl (bitSimprocName : Name) (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Unit := do
  let paramRaw := params?.map (·.getElems.map (·.raw)) |>.getD #[]
  let mut g ← getMainGoal
  let tgt0 ← g.withContext do instantiateMVars (← g.getType)
  let tgt0C := tgt0.consumeMData
  let tgt0R := (← g.withContext (whnfR tgt0C)).consumeMData
  if tgt0C.isForall || tgt0C.isLet || tgt0R.isForall then
    if ← g.withContext (isBitEqConclusion tgt0C) then
      g := (← g.intros).2
  g ← pruneC0Goal g paramRaw
  runBitExtCore bitSimprocName g (← getRef) configStx params?

/-- Post-simproc implementation turning `x.toNat % D` and `x.toNat / D` for concrete power-of-two
`D = 2 ^ k` into `(x &&& BitVec.ofNat w (D - 1)).toNat` and `(x >>> k).toNat`, and lifting
`(x : BitVec w).toNat = c` (`c < 2 ^ w`) to `x = BitVec.ofNat w c`. -/
def packNatProjSimprocImpl : Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  if e0.hasLooseBVars then return .continue
  let pow2Exp? (dE : Lean.Expr) : MetaM (Option (Nat × Nat)) := do
    let some d ← Meta.getNatValue? dE | return none
    if d > 0 && d ≤ 2 ^ 64 && (d &&& (d - 1)) == 0 then
      let k := d.log2
      if 2 ^ k == d then return some (d, k)
    return none
  if e0.isAppOfArity ``HMod.hMod 6 && (e0.getArg! 0).isConstOf ``Nat then
    let lhs := (e0.getArg! 4).consumeMData
    let rhs := e0.getArg! 5
    if lhs.isAppOfArity ``BitVec.toNat 2 then
      let wE := lhs.getArg! 0; let xE := lhs.getArg! 1
      if let some (d, k) ← pow2Exp? rhs then
        let maskE := mkApp2 (mkConst ``BitVec.ofNat) wE (mkNatLit (d - 1))
        let andE ← mkAppM ``HAnd.hAnd #[xE, maskE]
        let outE := mkApp2 (mkConst ``BitVec.toNat) wE andE
        let prf := mkAppN (mkConst ``bv_toNat_mod_const_eq_and)
          #[wE, rhs, mkNatLit k, xE, ← mkEqRefl rhs]
        return .done { expr := outE, proof? := some prf }
  if e0.isAppOfArity ``HDiv.hDiv 6 && (e0.getArg! 0).isConstOf ``Nat then
    let lhs := (e0.getArg! 4).consumeMData
    let rhs := e0.getArg! 5
    if lhs.isAppOfArity ``BitVec.toNat 2 then
      let wE := lhs.getArg! 0; let xE := lhs.getArg! 1
      if let some (_, k) ← pow2Exp? rhs then
        let shE ← mkAppM ``HShiftRight.hShiftRight #[xE, mkNatLit k]
        let outE := mkApp2 (mkConst ``BitVec.toNat) wE shE
        let prf := mkAppN (mkConst ``bv_toNat_div_const_eq_ushr)
          #[wE, rhs, mkNatLit k, xE, ← mkEqRefl rhs]
        return .done { expr := outE, proof? := some prf }
  if let some (α, lhs, rhs) := e0.eq? then
    if α.isConstOf ``Nat then
      let liftLit? (toNatE litE : Lean.Expr) (flip : Bool) : MetaM (Option Simp.Step) := do
        let l0 := toNatE.consumeMData; let r0 := litE.consumeMData
        if !l0.isAppOfArity ``BitVec.toNat 2 || r0.isAppOfArity ``BitVec.toNat 2 then return none
        let (wE, xE) := (l0.getArg! 0, l0.getArg! 1)
        let some w ← Meta.getNatValue? wE | return none
        if w > 64 then return none
        let some c ← Meta.getNatValue? r0 | return none
        if !(c < 2 ^ w && r0 == mkNatLit c) then return none
        let bvLit := mkApp2 (mkConst ``BitVec.ofNat) wE r0
        let outE ← if flip then mkEq bvLit xE else mkEq xE bvLit
        let thm := if flip then ``bv_ofNat_eq_toNat_eq else ``bv_toNat_eq_ofNat_eq
        let prf := mkAppN (mkConst thm) #[wE, r0, xE, ← mkEqRefl (mkConst ``Bool.true)]
        return some (.done { expr := outE, proof? := some prf })
      if let some st ← liftLit? lhs rhs false then return st
      if let some st ← liftLit? rhs lhs true then return st
  return .continue

private initialize packSimpKitRef : IO.Ref (Option SimpKitEntry) ← IO.mkRef none

private def packToNatConstNames : Array Name := #[
  ``bv_toNat_mod_two_pow_eq_and,
  ``bv_toNat_div_two_pow_eq_ushr,
  ``bv_toNat_and_const_eq,
  ``uint8_toNat_eq_toBitVec_toNat,
  ``uint16_toNat_eq_toBitVec_toNat,
  ``uint32_toNat_eq_toBitVec_toNat,
  ``uint64_toNat_eq_toBitVec_toNat
]

private def runPackToNatSimp (packSimprocName : Name) (mvar : MVarId) :
    MetaM (Option MVarId) :=
  mvar.withContext do
    let mut hyps : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail || d.isAuxDecl then continue
      let ty ← instantiateMVars d.type
      if let some (α, _, _) := ty.consumeMData.eq? then
        if α.isConstOf ``Nat then
          hyps := hyps.push d.fvarId
    runSimpKitGoal mvar packSimpKitRef packToNatConstNames packSimprocName true 50000 hyps

private def reduceNatToNatEqGoal (g : MVarId) : MetaM MVarId :=
  g.withContext do
    let some (α, lhs, rhs) ← unwrapEq? (← g.getType) | return g
    if !α.isConstOf ``Nat then return g
    let l0 := lhs.consumeMData; let r0 := rhs.consumeMData
    if !l0.isAppOfArity ``BitVec.toNat 2 || !r0.isAppOfArity ``BitVec.toNat 2 then return g
    let (w1E, aE) := (l0.getArg! 0, l0.getArg! 1)
    let (w2E, bE) := (r0.getArg! 0, r0.getArg! 1)
    let mkCongr (wE xE yE : Lean.Expr) : MetaM (MVarId × Lean.Expr) := do
      let mNew ← mkFreshExprSyntheticOpaqueMVar (← mkEq xE yE)
      let f ← withLocalDeclD `_z (mkApp (mkConst ``BitVec) wE) fun z =>
        mkLambdaFVars #[z] (mkApp2 (mkConst ``BitVec.toNat) wE z)
      return (mNew.mvarId!, ← mkCongrArg f mNew)
    if ← withDefault (isDefEq w1E w2E) then
      let (mId, pf) ← mkCongr w1E aE bE; g.assign pf; return mId
    let some w1 ← Meta.getNatValue? w1E | return g
    let some w2 ← Meta.getNatValue? w2E | return g
    let tRefl ← mkEqRefl (mkConst ``Bool.true)
    if w1 ≤ w2 then
      let (mId, pfWide) ← mkCongr w2E (mkApp3 (mkConst ``BitVec.setWidth) w1E w2E aE) bE
      let pfLift := mkAppN (mkConst ``bv_toNat_eq_setWidth_toNat) #[w1E, w2E, aE, tRefl]
      g.assign (← mkEqTrans pfLift pfWide); return mId
    let (mId, pfWide) ← mkCongr w1E aE (mkApp3 (mkConst ``BitVec.setWidth) w2E w1E bE)
    let pfLift := mkAppN (mkConst ``bv_toNat_eq_setWidth_toNat) #[w2E, w1E, bE, tRefl]
    g.assign (← mkEqTrans pfWide (← mkEqSymm pfLift)); return mId

private def tryCloseBvNe? (bitSimprocName : Name) (g : MVarId) (ref : Syntax)
    (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Bool := do
  let saved ← saveState
  try
    let some (g2, hyps) ← prepBvNeGoal c0GrindCoreLemmas "_c0_bit" g | return false
    match ← runBitGetLsbDSimp bitSimprocName g2 hyps with
    | none => replaceMainGoal []; return true
    | some g3 =>
      replaceMainGoal [g3]
      runGrindOnMain ref configStx params?
      return (← getUnsolvedGoals).isEmpty
  catch _ =>
    restoreState saved
    return false

private partial def isPackIntroTarget (ty : Lean.Expr) (sawBinder : Bool := false) :
    MetaM Bool := do
  let e := ty.consumeMData
  if e.isAppOfArity ``Ne 3 || e.not?.isSome then return sawBinder
  match e with
  | .forallE _ _ body _ =>
    withLocalDeclD `_x (e.bindingDomain!) fun x => isPackIntroTarget (body.instantiate1 x) true
  | .letE _ t v body _ =>
    withLetDecl `_x t v fun x => isPackIntroTarget (body.instantiate1 x) true
  | _ =>
    if !sawBinder then return false
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Ne 3 || e.not?.isSome then return true
    if (← unwrapEq? e).isSome then return true
    if e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``LE.le 4 ||
        e.isAppOfArity ``GT.gt 4 || e.isAppOfArity ``GE.ge 4 then return true
    return false

private def solveSinglePackGoal (bitSimprocName packSimprocName : Name)
    (g0 : MVarId) (ref : Syntax)
    (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Unit := do
  let some g1 ← runPackToNatSimp packSimprocName g0 | do replaceMainGoal []; return
  let g2 ← reduceNatToNatEqGoal g1
  if ← tryCloseBvNe? bitSimprocName g2 ref configStx params? then return
  runBitExtCore bitSimprocName g2 ref configStx params?

def evalC0BvPackImpl (bitSimprocName packSimprocName : Name)
    (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Unit := do
  let ref ← getRef
  let paramRaw := params?.map (·.getElems.map (·.raw)) |>.getD #[]
  let mut g ← getMainGoal
  let tgt0 ← g.withContext do instantiateMVars (← g.getType)
  if ← g.withContext (isPackIntroTarget tgt0) then g ← introNonNeBinders g
  g ← pruneC0Goal g paramRaw
  for ag in ← splitAndGoals g do
    for lg in ← splitFiniteLitOrs ag do
      setGoals [lg]
      solveSinglePackGoal bitSimprocName packSimprocName lg ref configStx params?
  setGoals []

end

end LeanQbe.T.C0Grind
