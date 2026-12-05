/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.FlatInterp
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Tier3.Core
public import LeanQbe.T.FastInterp.Tier3.CoreLemmas
public import LeanQbe.T.FastInterp.Tier3.CoreElab
public meta import Lean
public meta import LeanQbe.T.Ops
public meta import LeanQbe.T.Flat
public meta import LeanQbe.T.FastInterp.Word
public meta import LeanQbe.T.FastInterp.Tier3.Core
public meta import LeanQbe.T.FastInterp.Tier3.CoreLemmas
public meta import LeanQbe.T.FastInterp.Tier3.CoreElab

/-!
# Tier-3 Pure-Lean Function Emitter & Translation Validator (`LeanQbe.T.FastInterp.Tier3.Elab`)

Provides the `tier3_fn! <name> := <fnTerm>` command elaborator:
- Normalizes `reifyFunc fn.body` using kernel WHNF (`Lean.Kernel.whnf`, zero `unsafe`).
- Flattens `.group` frames into an indexed CFG block table and computes the register slot width `N`.
- Emits the unboxed `UInt64` + `T3Mem` inner loop `<name>Go` (`termination_by fuel.toNat`), cold
  `T3YieldState` wrapper `<name>Step`, and fuel-free `Acc`-guarded entry `<name>` (using
  `runCallEntry` + `T3LoopOut.call` resume blocks when the function contains `.call` nodes).
- Constructs a kernel-checked per-function refinement theorem `<name>_refines` (`<= std3`,
  zero `sorry`) stated syntactically over the entry constant `<name>`.
-/

set_option autoImplicit false
namespace LeanQbe.T.FastInterp.Tier3
open Lean Meta Elab Command
open LeanQbe.T LeanQbe.T.FastInterp
meta section

/-! ## 1. Pure-Lean `UInt64` + `T3Mem` Code Emitter (`Syntax`) -/

private def regIdent (lvl : Nat) : Ident := mkIdent (Name.mkSimple s!"_x{lvl}")

private def argStx (vars : Array Term) : ArgSpec → Term
  | .var idx => vars[vars.size - 1 - idx]!
  | .imm k _ => mkU64LitStx k

private def limNameOfBytes : Nat → Name
  | 1 => ``lim1 | 2 => ``lim2 | 4 => ``lim4 | _ => ``lim8

private def ldNameOfBytes : Nat → Name
  | 1 => ``t3Ld1 | 2 => ``t3Ld2 | 4 => ``t3Ld4 | _ => ``t3Ld8

private def stNameOfBytes : Nat → Name
  | 1 => ``t3St1 | 2 => ``t3St2 | 4 => ``t3St4 | _ => ``t3St8

private def bytesOfTyKind : TyKind → Nat
  | .bool => 1 | .bits _ b => b

private def mkListTerm (elems : Array Term) : Term :=
  elems.foldr (fun x acc => Unhygienic.run `($x :: $acc)) (Unhygienic.run `([]))

private def freshIdent (pfx : String) : StateM Nat Ident := do
  let n ← get
  set (n + 1)
  return mkIdent (Name.mkSimple s!"{pfx}{n}")

private def argExpr (vars : Array Lean.Expr) : ArgSpec → Lean.Expr
  | .var idx => vars[vars.size - 1 - idx]!
  | .imm k _ => mkU64LitExpr k

private def freshSym (pfx : String) (ctr : IO.Ref Nat) : BaseIO Name := do
  let n ← ctr.modifyGet fun c => (c, c + 1)
  return Name.mkSimple s!"{pfx}{n}"

private def elabLeaf (stx : Term) (ty : Lean.Expr) : TermElabM Lean.Expr := do
  let e ← Term.elabTermEnsuringType stx ty
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

private def elabNodeExpr (blocks : Array BlkEntry) (numSlots : Nat)
    (szFVar fuelFVar hfuelFVar ihFVar : Lean.Expr) (ctr : IO.Ref Nat)
    (varExprs : Array Lean.Expr) (varTerms : Array Term)
    (memExpr : Lean.Expr) (memTerm : Term) : FlatNode → TermElabM Lean.Expr
  | .ret _ args => do
    let yieldStTy := mkApp (mkConst ``T3YieldState) szFVar
    let retList := mkU64ListExpr (args.map (argExpr varExprs))
    return mkApp4 (mkConst ``T3LoopOut.done) szFVar yieldStTy retList memExpr
  | .hlt | .exit _ _ _ => do
    let yieldStTy := mkApp (mkConst ``T3YieldState) szFVar
    return mkApp2 (mkConst ``T3LoopOut.trap) szFVar yieldStTy
  | .jnz c _ _ t e => do
    let loopOutTy := mkApp2 (mkConst ``T3LoopOut) szFVar (mkApp (mkConst ``T3YieldState) szFVar)
    let tE ← elabNodeExpr blocks numSlots szFVar fuelFVar hfuelFVar ihFVar ctr
      varExprs varTerms memExpr memTerm t
    let eE ← elabNodeExpr blocks numSlots szFVar fuelFVar hfuelFVar ihFVar ctr
      varExprs varTerms memExpr memTerm e
    let beqE ← mkAppM ``bne #[argExpr varExprs c, mkU64LitExpr 0]
    let condE ← mkAppM ``Eq #[beqE, mkConst ``Bool.true]
    let instDec ← mkAppM ``instDecidableEqBool #[beqE, mkConst ``Bool.true]
    return mkApp5 (mkConst ``ite [.succ .zero]) loopOutTy condE instDec tE eE
  | .group _ _ _ _ k =>
    elabNodeExpr blocks numSlots szFVar fuelFVar hfuelFVar ihFVar ctr
      varExprs varTerms memExpr memTerm k
  | .jump _ tgtId _ _ args => do
    let spec := blocks[tgtId]!
    let argExprs := (args.map (argExpr varExprs)).toArray
    let slotExprs := (Array.range numSlots).map fun i =>
      if i < spec.savedDepth then varExprs[i]!
      else if i < spec.savedDepth + argExprs.size then argExprs[i - spec.savedDepth]!
      else mkU64LitExpr 0
    let fuSub ← mkAppM ``HSub.hSub #[fuelFVar, mkU64LitExpr 1]
    let decPf := mkApp2 (mkConst ``fuel_dec_lt) fuelFVar hfuelFVar
    return mkAppN ihFVar (#[fuSub, decPf, mkU32LitExpr tgtId] ++ slotExprs ++ #[memExpr])
  | .load _ .bool addr _ k => do
    let yieldStTy := mkApp (mkConst ``T3YieldState) szFVar
    let loopOutTy := mkApp2 (mkConst ``T3LoopOut) szFVar yieldStTy
    let trapE := mkApp2 (mkConst ``T3LoopOut.trap) szFVar yieldStTy
    let aE := argExpr varExprs addr
    let hbdTy ← mkAppM ``LT.lt #[aE, mkApp (mkConst ``lim1) szFVar]
    let hbdNm ← freshSym "_hbd" ctr; let xNm ← freshSym "_v" ctr
    let xId := mkIdent xNm
    let tBr ← withLocalDeclD hbdNm hbdTy fun hbdFVar => do
      let ldE := mkApp4 (mkConst ``t3Ld1) szFVar memExpr aE hbdFVar
      let body ← withLetDecl xNm (mkConst ``UInt64) ldE fun xFVar => do
        let kE ← elabNodeExpr blocks numSlots szFVar fuelFVar hfuelFVar ihFVar ctr
          (varExprs.push xFVar) (varTerms.push xId) memExpr memTerm k
        let leCond ← mkAppM ``LE.le #[xFVar, mkU64LitExpr 1]
        let iteE ← mkAppOptM ``ite #[some loopOutTy, some leCond, none, some kE, some trapE]
        mkLetFVars #[xFVar] iteE (usedLetOnly := false)
      mkLambdaFVars #[hbdFVar] body
    let fBr ← withLocalDeclD `_ (mkNot hbdTy) fun nh => mkLambdaFVars #[nh] trapE
    mkAppOptM ``dite #[some loopOutTy, some hbdTy, none, some tBr, some fBr]
  | .load _ (.bits n b) addr _ k => do
    let yieldStTy := mkApp (mkConst ``T3YieldState) szFVar
    let loopOutTy := mkApp2 (mkConst ``T3LoopOut) szFVar yieldStTy
    let trapE := mkApp2 (mkConst ``T3LoopOut.trap) szFVar yieldStTy
    let aE := argExpr varExprs addr
    let hbdTy ← mkAppM ``LT.lt #[aE, mkApp (mkConst (limNameOfBytes b)) szFVar]
    let hbdNm ← freshSym "_hbd" ctr; let xNm ← freshSym "_v" ctr
    let xId := mkIdent xNm
    let tBr ← withLocalDeclD hbdNm hbdTy fun hbdFVar => do
      let ldRaw := mkApp4 (mkConst (ldNameOfBytes b)) szFVar memExpr aE hbdFVar
      let ldE ← mkAppM ``HAnd.hAnd #[ldRaw, mkApp (mkConst ``mask64) (mkRawNatLit n)]
      let body ← withLetDecl xNm (mkConst ``UInt64) ldE fun xFVar => do
        let kE ← elabNodeExpr blocks numSlots szFVar fuelFVar hfuelFVar ihFVar ctr
          (varExprs.push xFVar) (varTerms.push xId) memExpr memTerm k
        mkLetFVars #[xFVar] kE (usedLetOnly := false)
      mkLambdaFVars #[hbdFVar] body
    let fBr ← withLocalDeclD `_ (mkNot hbdTy) fun nh => mkLambdaFVars #[nh] trapE
    mkAppOptM ``dite #[some loopOutTy, some hbdTy, none, some tBr, some fBr]
  | .store _ ty val addr _ k => do
    let b := bytesOfTyKind ty
    let yieldStTy := mkApp (mkConst ``T3YieldState) szFVar
    let loopOutTy := mkApp2 (mkConst ``T3LoopOut) szFVar yieldStTy
    let trapE := mkApp2 (mkConst ``T3LoopOut.trap) szFVar yieldStTy
    let aE := argExpr varExprs addr; let vE := argExpr varExprs val
    let hbdTy ← mkAppM ``LT.lt #[aE, mkApp (mkConst (limNameOfBytes b)) szFVar]
    let hbdNm ← freshSym "_hbd" ctr; let mNm ← freshSym "_m" ctr
    let mId := mkIdent mNm; let memSzTy := mkApp (mkConst ``T3Mem) szFVar
    let tBr ← withLocalDeclD hbdNm hbdTy fun hbdFVar => do
      let stE := mkApp5 (mkConst (stNameOfBytes b)) szFVar memExpr aE vE hbdFVar
      let body ← withLetDecl mNm memSzTy stE fun mFVar => do
        let kE ← elabNodeExpr blocks numSlots szFVar fuelFVar hfuelFVar ihFVar ctr
          varExprs varTerms mFVar mId k
        mkLetFVars #[mFVar] kE (usedLetOnly := false)
      mkLambdaFVars #[hbdFVar] body
    let fBr ← withLocalDeclD `_ (mkNot hbdTy) fun nh => mkLambdaFVars #[nh] trapE
    mkAppOptM ``dite #[some loopOutTy, some hbdTy, none, some tBr, some fBr]
  | .call fnm _ _ _ _ _ resumeId bsTys argSpecs => do
    let loopOutTy := mkApp2 (mkConst ``T3LoopOut) szFVar (mkApp (mkConst ``T3YieldState) szFVar)
    let argTerms := (argSpecs.map (argStx varTerms)).toArray
    let argsListStx := mkListTerm argTerms
    let fnmStx := Syntax.mkStrLit fnm
    let resId := mkIdent (← freshSym "_cr" ctr); let m1Id := mkIdent (← freshSym "_cm" ctr)
    let mut retTerms : Array Term := Array.mkEmpty bsTys.length
    let mut curDrop : Term := resId
    for idx in [:bsTys.length] do
      retTerms := retTerms.push (Unhygienic.run `($(curDrop).headD $(mkU64LitStx 0)))
      if idx + 1 < bsTys.length then
        curDrop := Unhygienic.run `(($(curDrop).drop 1))
    let slotTerms := (Array.range numSlots).map fun i =>
      if i < varTerms.size then varTerms[i]!
      else if i < varTerms.size + retTerms.size then retTerms[i - varTerms.size]!
      else mkU64LitStx 0
    let blkStx := Unhygienic.run `($(gId ``UInt32.ofNat) $(mkNatStx resumeId))
    let stateStx := Unhygienic.run `(⟨$blkStx, $(mkListTerm slotTerms), $m1Id⟩)
    let callStx := Unhygienic.run `($(gId ``T3LoopOut.call) $fnmStx $argsListStx $memTerm
      (fun $resId $m1Id => $stateStx))
    elabLeaf callStx loopOutTy
  | .let_ _ _ _ _ argSpecs opInfo k => do
    let u64 := mkConst ``UInt64
    let yieldStTy := mkApp (mkConst ``T3YieldState) szFVar
    let loopOutTy := mkApp2 (mkConst ``T3LoopOut) szFVar yieldStTy
    let trapE := mkApp2 (mkConst ``T3LoopOut.trap) szFVar yieldStTy
    let aTerms := (argSpecs.map (argStx varTerms)).toArray
    if opInfo.isGuarded then
      let condE ← elabLeaf (opInfo.mkCondStx aTerms) (mkConst ``Bool)
      let valE ← elabLeaf (opInfo.mkStx aTerms) u64
      let xNm ← freshSym "_v" ctr; let xId := mkIdent xNm
      let body ← withLetDecl xNm u64 valE fun xFVar => do
        let kE ← elabNodeExpr blocks numSlots szFVar fuelFVar hfuelFVar ihFVar ctr
          (varExprs.push xFVar) (varTerms.push xId) memExpr memTerm k
        mkLetFVars #[xFVar] kE (usedLetOnly := false)
      let condEq ← mkAppM ``Eq #[condE, mkConst ``Bool.true]
      let instDec ← mkAppM ``instDecidableEqBool #[condE, mkConst ``Bool.true]
      return mkApp5 (mkConst ``ite [.succ .zero]) loopOutTy condEq instDec body trapE
    else if opInfo.numRes == 1 then
      let valE ← elabLeaf (opInfo.mkStx aTerms) u64
      let xNm ← freshSym "_v" ctr; let xId := mkIdent xNm
      withLetDecl xNm u64 valE fun xFVar => do
        let kE ← elabNodeExpr blocks numSlots szFVar fuelFVar hfuelFVar ihFVar ctr
          (varExprs.push xFVar) (varTerms.push xId) memExpr memTerm k
        mkLetFVars #[xFVar] kE (usedLetOnly := false)
    else
      match (opInfo.mkResValStx aTerms).2 with
      | some (loStx, hiStx) =>
        let loE ← elabLeaf loStx u64; let hiE ← elabLeaf hiStx u64
        let x0Nm ← freshSym "_v" ctr; let x1Nm ← freshSym "_w" ctr
        let x0Id := mkIdent x0Nm; let x1Id := mkIdent x1Nm
        withLetDecl x0Nm u64 loE fun x0FVar =>
        withLetDecl x1Nm u64 hiE fun x1FVar => do
          let kE ← elabNodeExpr blocks numSlots szFVar fuelFVar hfuelFVar ihFVar ctr
            (varExprs.push x0FVar |>.push x1FVar) (varTerms.push x0Id |>.push x1Id)
            memExpr memTerm k
          mkLetFVars #[x0FVar, x1FVar] kE (usedLetOnly := false)
      | none =>
        let pairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) u64 u64
        let pE ← elabLeaf (opInfo.mkStx aTerms) pairTy
        let pNm ← freshSym "_p" ctr; let pId := mkIdent pNm
        let p0T : Term := Unhygienic.run `($pId.1); let p1T : Term := Unhygienic.run `($pId.2)
        withLetDecl pNm pairTy pE fun pFVar => do
          let p0E := mkProj ``Prod 0 pFVar; let p1E := mkProj ``Prod 1 pFVar
          let kE ← elabNodeExpr blocks numSlots szFVar fuelFVar hfuelFVar ihFVar ctr
            (varExprs.push p0E |>.push p1E) (varTerms.push p0T |>.push p1T) memExpr memTerm k
          mkLetFVars #[pFVar] kE (usedLetOnly := false)

private def elabGoDecl (isPub : Bool) (goVisNm : Name) (numSlots : Nat) (hasJumps : Bool)
    (blocks : Array BlkEntry) (trees : Array FlatNode) : TermElabM Unit := do
  let u64 := mkConst ``UInt64; let u32 := mkConst ``UInt32
  let slotIds : Array Ident := (Array.range numSlots).map regIdent
  let memId := mkIdent `_mem
  let (goTy, goVal) ← withLocalDeclD `_sz u64 fun szFVar => do
    let yieldStTy := mkApp (mkConst ``T3YieldState) szFVar
    let loopOutTy := mkApp2 (mkConst ``T3LoopOut) szFVar yieldStTy
    let memSzTy := mkApp (mkConst ``T3Mem) szFVar
    withLocalDeclD `_fuel u64 fun fuelFVar => do
    let beqFuel ← mkAppM ``BEq.beq #[fuelFVar, mkU64LitExpr 0]
    let condFuel ← mkAppM ``Eq #[beqFuel, mkConst ``Bool.true]
    let instDecFuel ← mkAppM ``instDecidableEqBool #[beqFuel, mkConst ``Bool.true]
    withLocalDeclD `_blk u32 fun blkFVar => do
    let slotDecls := (Array.range numSlots).map fun i =>
      (Name.mkSimple s!"_x{i}", fun _ => pure u64)
    withLocalDeclsD slotDecls fun slotFVars =>
    withLocalDeclD `_mem memSzTy fun memFVar => do
      let stepFunTy ← mkForallFVars (#[blkFVar] ++ slotFVars ++ #[memFVar]) loopOutTy
      let ihTy ← withLocalDeclD `y u64 fun y =>
        withLocalDeclD `hy (mkApp2 (mkConst ``t3FuelRel) y fuelFVar) fun hy =>
          mkForallFVars #[y, hy] stepFunTy
      let hUnusedTy ← withLocalDeclD `y u64 fun y =>
        withLocalDeclD `hy (mkApp2 (mkConst ``t3FuelRel) y fuelFVar) fun hy =>
          mkForallFVars #[y, hy] (mkApp3 (mkConst ``Acc [.succ .zero]) u64 (mkConst ``t3FuelRel) y)
      let elabDispExpr (ihFVar : Lean.Expr) : TermElabM Lean.Expr :=
        withLocalDeclD `_hfuel (mkNot condFuel) fun hfuelFVar => do
        let ctr ← IO.mkRef 1
        let mut bodyExprs : Array Lean.Expr := Array.mkEmpty blocks.size
        for k in [:blocks.size] do
          let spec := blocks[k]!
          let d := spec.savedDepth + spec.argTys.length
          let initExprs := slotFVars[:d].toArray
          let initTerms : Array Term := (slotIds[:d].toArray).map (·)
          let e ← elabNodeExpr blocks numSlots szFVar fuelFVar hfuelFVar ihFVar ctr
            initExprs initTerms memFVar memId trees[k]!
          bodyExprs := bodyExprs.push e
        let mut dispExpr := mkApp2 (mkConst ``T3LoopOut.trap) szFVar yieldStTy
        for idxRev in [:blocks.size] do
          let k := blocks.size - 1 - idxRev
          let beqBlk ← mkAppM ``BEq.beq #[blkFVar, mkU32LitExpr k]
          let condBlk ← mkAppM ``Eq #[beqBlk, mkConst ``Bool.true]
          let instDecBlk ← mkAppM ``instDecidableEqBool #[beqBlk, mkConst ``Bool.true]
          dispExpr := mkApp5 (mkConst ``ite [.succ .zero]) loopOutTy condBlk instDecBlk
            bodyExprs[k]! dispExpr
        let yieldSt ← mkAppM ``T3YieldState.mk #[blkFVar, mkU64ListExpr slotFVars.toList, memFVar]
        let yieldOut := mkApp3 (mkConst ``T3LoopOut.yield) szFVar yieldStTy yieldSt
        let posBranch ← withLocalDeclD `_hfuel condFuel fun hpos => mkLambdaFVars #[hpos] yieldOut
        let negBranch ← mkLambdaFVars #[hfuelFVar] dispExpr
        return mkApp5 (mkConst ``dite [.succ .zero])
          loopOutTy condFuel instDecFuel posBranch negBranch
      let goBody ← if hasJumps then
          withLocalDeclD `_hUnused hUnusedTy fun hUnusedFVar =>
          withLocalDeclD `_ih ihTy fun ihFVar => do
            let diteExpr ← elabDispExpr ihFVar
            let stepLam ← mkLambdaFVars
              (#[fuelFVar, hUnusedFVar, ihFVar, blkFVar] ++ slotFVars ++ #[memFVar]) diteExpr
            let motive ← withLocalDeclD `f u64 fun f =>
              withLocalDeclD `h (mkApp3 (mkConst ``Acc [.succ .zero]) u64 (mkConst ``t3FuelRel) f)
                fun h => mkLambdaFVars #[f, h] stepFunTy
            let accFn := mkConst ``Acc.rec [.succ .zero, .succ .zero]
            pure (mkAppN accFn (#[u64, mkConst ``t3FuelRel, motive, stepLam, fuelFVar,
              mkApp (mkConst ``t3FuelAcc) fuelFVar, blkFVar] ++ slotFVars ++ #[memFVar]))
        else elabDispExpr (mkConst ``True.intro)
      let val ← mkLambdaFVars
        (#[szFVar, fuelFVar, blkFVar] ++ slotFVars ++ #[memFVar]) goBody
      let ty ← inferType val
      pure (ty, val)
  Lean.withExporting (isExporting := isPub) do
    Lean.addAndCompile (.defnDecl {
      name := goVisNm, levelParams := [], type := goTy,
      value := goVal, hints := .regular 0, safety := .safe })

private def emitRuntimeDecls (shortNm : Name) (arity numSlots : Nat) (hasCalls : Bool)
    (blocks : Array BlkEntry) (trees : Array FlatNode) : CommandElabM (Name × Name × Name) := do
  let curNs ← getCurrNamespace
  let goShort := shortNm.appendAfter "Go"; let stepShort := shortNm.appendAfter "Step"
  let goId := mkIdent goShort; let stepId := mkIdent stepShort; let entryId := mkIdent shortNm
  let szId := mkIdent `_sz; let fuelId := mkIdent `_fuel; let memId := mkIdent `_mem
  let argIds : Array Ident := (Array.range arity).map fun i => mkIdent (Name.mkSimple s!"_a{i}")
  let isPub := (← getScope).isPublic
  let mkVis (short : Name) : CommandElabM Name := do
    let env ← getEnv
    return if isPub then curNs ++ short else mkPrivateName env (curNs ++ short)
  let goVisNm ← mkVis goShort
  let hasJumps := trees.any hasJumpNode
  liftTermElabM (elabGoDecl isPub goVisNm numSlots hasJumps blocks trees)
  let sId := mkIdent `_s
  let stepArgs := (Array.range numSlots).map fun i =>
    Unhygienic.run `($(sId).regs.getD $(mkNatStx i) $(mkU64LitStx 0))
  let stepBody := Syntax.mkApp goId
    (#[(szId : Term), (fuelId : Term), Unhygienic.run `($(sId).blk)] ++
      stepArgs ++ #[Unhygienic.run `($(sId).mem)])
  elabCommand (← `(
    def $stepId ($szId $fuelId : UInt64) ($sId : $(gId ``T3YieldState) $szId) :
        $(gId ``T3LoopOut) $szId ($(gId ``T3YieldState) $szId) := $stepBody))
  let initPad := (Array.range numSlots).map fun i =>
    if i < arity then (argIds[i]! : Term) else mkU64LitStx 0
  let fastCall := Syntax.mkApp goId
    (#[(szId : Term), mkU64LitStx 0xFFFFFFFFFFFFFFFF,
       Unhygienic.run `($(gId ``UInt32.ofNat) $(mkNatStx 0))] ++ initPad ++ #[(memId : Term)])
  if hasCalls then
    let cpId := mkIdent `_CallPre; let cpoId := mkIdent `_CallPost
    let ocId := mkIdent `_onCall; let hcallId := mkIdent `_hCall
    let fnId := mkIdent `fn; let argsId := mkIdent `args
    let memId2 := mkIdent `mem; let hpId := mkIdent `hp
    let ocCall : Term := Unhygienic.run `($ocId $fnId $argsId $memId2 $hpId)
    elabCommand (← `(
      @[inline] def $entryId {$szId : UInt64}
          ($cpId : String → List UInt64 → $(gId ``T3Mem) $szId → Prop)
          ($cpoId : String → List UInt64 → $(gId ``T3Mem) $szId →
            List UInt64 → $(gId ``T3Mem) $szId → Prop)
          ($ocId : (fn : String) → (args : List UInt64) → (mem : $(gId ``T3Mem) $szId) →
            $cpId fn args mem → $(gId ``T3Out) $szId)
          ($hcallId : ∀ ($fnId : String) ($argsId : List UInt64) ($memId2 : $(gId ``T3Mem) $szId)
              ($hpId : $cpId $fnId $argsId $memId2),
            (match ($ocCall) with
            | .ok resU mem1 => $cpoId $fnId $argsId $memId2 resU mem1
            | .trap => False))
          $[($argIds : UInt64)]* ($memId : $(gId ``T3Mem) $szId)
          (hSafe : $(gId ``T3CallSafe) ($stepId $szId) $cpId $cpoId
            ⟨$(gId ``UInt32.ofNat) $(mkNatStx 0), $(mkListTerm initPad), $memId⟩) :
          $(gId ``T3Out) $szId :=
        $(gId ``runCallEntry) ($stepId $szId) $cpId $cpoId $ocId $hcallId
          ⟨$(gId ``UInt32.ofNat) $(mkNatStx 0), $(mkListTerm initPad), $memId⟩ $fastCall rfl hSafe))
  else
    elabCommand (← `(
      @[inline] def $entryId {$szId : UInt64} $[($argIds : UInt64)]*
          ($memId : $(gId ``T3Mem) $szId)
          (hSafe : $(gId ``T3Safe) ($stepId $szId)
            ⟨$(gId ``UInt32.ofNat) $(mkNatStx 0), $(mkListTerm initPad), $memId⟩) :
          $(gId ``T3Out) $szId :=
        match hgo : $fastCall with
        | .done resU memOut => $(gId ``T3Out.ok) resU memOut
        | .trap => $(gId ``T3Out.trap)
        | .yield s' => $(gId ``runSafeLoop) ($stepId $szId) s' (hSafe.inv hgo)
        | .call _ _ _ _ => $(gId ``T3Out.trap)))
  return (← mkVis goShort, ← mkVis stepShort, ← mkVis shortNm)

/-! ## 2. Direct Kernel-Checked Proof Builder (`MetaM`) -/

private structure ProofEnv where
  M : Lean.Expr
  rsExpr : Lean.Expr
  tableExpr : Lean.Expr
  sz : Lean.Expr
  res : Lean.Expr
  m' : Lean.Expr
  sz0 : Lean.Expr
  callPreExpr : Lean.Expr
  callPostExpr : Lean.Expr
  invExpr : Lean.Expr
  goConst : Name
  ih : Lean.Expr
  fu : Lean.Expr
  fu1 : Lean.Expr
  hdec : Lean.Expr
  blocks : Array BlkEntry
  numSlots : Nat

private structure PathState where
  vars : Array Lean.Expr
  visIds : List Nat
  fuel : Lean.Expr
  ls : Lean.Expr
  vs : Lean.Expr
  m : Lean.Expr
  mem : Lean.Expr
  hEnv : Lean.Expr
  hChain : Lean.Expr
  hMem : Lean.Expr
  hsz : Lean.Expr
  hInterp : Lean.Expr
  target : Lean.Expr

private def resolveArgExpr (vars : Array Lean.Expr) : ArgSpec → Lean.Expr
  | .var idx => vars[vars.size - 1 - idx]!
  | .imm k _ => mkU64LitExpr k

private def mkBlkSpecExpr (rsExpr : Lean.Expr) (b : BlkEntry) : Lean.Expr :=
  mkApp5 (mkConst ``BlkSpec.mk) rsExpr (mkRawNatLit b.savedDepth)
    b.argTysExpr b.bodyExpr (mkNatListExpr b.visIds)

private def mkLam1 (nm : Name) (ty : Lean.Expr) (f : Lean.Expr → MetaM Lean.Expr) :
    MetaM Lean.Expr :=
  withLocalDeclD nm ty fun x => do mkLambdaFVars #[x] (← f x)

private def mkNdrec (motive proof eqProof : Lean.Expr) : MetaM Lean.Expr :=
  mkAppOptM ``Eq.ndrec #[none, none, some motive, some proof, none, some eqProof]

private def mkAndChain : List Lean.Expr → MetaM Lean.Expr
  | [] => pure (mkConst ``True.intro)
  | [x] => pure x
  | x :: xs => do mkAppM ``And.intro #[x, ← mkAndChain xs]

private def unpackAnds : Nat → Lean.Expr → MetaM (Array Lean.Expr)
  | 0, _ => pure #[]
  | 1, e => pure #[e]
  | n + 1, e => do
    let l ← mkAppM ``And.left #[e]
    let r ← mkAppM ``And.right #[e]
    return #[l] ++ (← unpackAnds n r)

private def mkExistsChain : List Lean.Expr → Lean.Expr → Lean.Expr → MetaM Lean.Expr
  | [], _, leaf => pure leaf
  | x :: xs, targetTy, leaf => do
    let tyW ← whnf targetTy
    unless tyW.isAppOfArity ``Exists 2 do
      throwError "tier3_fn!: expected Exists in mkExistsChain, got{indentExpr tyW}"
    let alpha := tyW.getArg! 0
    let pred := tyW.getArg! 1
    let body ← mkExistsChain xs (pred.beta #[x]) leaf
    mkAppOptM ``Exists.intro #[some alpha, some pred, some x, some body]

private def buildHentries (pe : ProofEnv) (hEnvExpr : Lean.Expr)
    (grpIds visIds : List Nat) (hentriesTy : Lean.Expr) : MetaM Lean.Expr := do
  let tyTy := mkConst ``Ty
  let listTyTy := mkApp (mkConst ``List [.zero]) tyTy
  let blkSpecTy := mkApp (mkConst ``BlkSpec) pe.rsExpr
  let optBlkSpecTy := mkApp (mkConst ``Option [.zero]) blkSpecTy
  let sigElemTy := mkApp2 (mkConst ``Sigma [.zero, .zero]) listTyTy
    (mkLambda `ts .default listTyTy (mkApp (mkConst ``TFlat) pe.rsExpr))
  let newVis := grpIds ++ visIds
  let hdep ← mkEqSymm (← mkAppM ``envRefines_length #[hEnvExpr])
  let .forallE _ _ predBody _ ← whnf hentriesTy
    | throwError "tier3_fn!: unexpected hentries type{indentExpr hentriesTy}"
  let pred := mkLambda `idx .default (mkConst ``Nat) predBody
  let rec buildShifted (j : Nat) (curPred : Lean.Expr) : MetaM Lean.Expr := do
    if j < grpIds.length then
      let bid := grpIds[j]!
      let b := pe.blocks[bid]!
      let specE := mkBlkSpecExpr pe.rsExpr b
      let htblEq := mkEqRefl optBlkSpecTy (mkApp2 (mkConst ``Option.some [.zero]) blkSpecTy specE)
      let hvisEq := mkEqRefl (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
        (mkNatListExpr newVis)
      let pairVal := mkApp4 (mkConst ``Sigma.mk [.zero, .zero]) listTyTy
        (mkLambda `ts .default listTyTy (mkApp (mkConst ``TFlat) pe.rsExpr))
        b.argTysExpr b.bodyExpr
      let hEntryEq := mkEqRefl sigElemTy pairVal
      let p1 ← mkAndChain [htblEq, hdep, hvisEq, hEntryEq]
      let hkTy := mkNatLtExpr (mkRawNatLit j) (mkRawNatLit grpIds.length)
      let h0 ← withLocalDeclD `hk hkTy fun hkFVar => do
        let exTy := (curPred.beta #[mkRawNatLit j]).bindingBody!.instantiate1 hkFVar
        mkLambdaFVars #[hkFVar] (← mkExistsChain [specE] exTy p1)
      let nextPred := mkLambda `k .default (mkConst ``Nat)
        (curPred.beta #[mkApp (mkConst ``Nat.succ) (mkBVar 0)])
      let rest ← buildShifted (j + 1) nextPred
      let hs ← withLocalDeclD `k (mkConst ``Nat) fun kFVar =>
        withLocalDeclD `hk (mkNatLtExpr kFVar (mkRawNatLit (grpIds.length - 1 - j))) fun hkFVar =>
          mkLambdaFVars #[kFVar, hkFVar] (mkApp2 rest kFVar hkFVar)
      pure (mkApp4 (mkConst ``nat_forall_lt_succ) (mkRawNatLit (grpIds.length - 1 - j))
        curPred h0 hs)
    else pure (mkApp (mkConst ``nat_forall_lt_zero) curPred)
  let raw ← buildShifted 0 pred
  withLocalDeclD `idx (mkConst ``Nat) fun idxFVar =>
    withLocalDeclD `hk (mkNatLtExpr idxFVar (mkRawNatLit grpIds.length)) fun hkFVar =>
      mkLambdaFVars #[idxFVar, hkFVar] (mkApp3 raw idxFVar hkFVar hkFVar)

private def limConstOfBytes : Nat → Name × Name × Name
  | 1 => (``lim1, ``lt_lim1_of_lt, ``t3Ld1_mask_eq)
  | 2 => (``lim2, ``lt_lim2_of_lt, ``t3Ld2_mask_eq)
  | 4 => (``lim4, ``lt_lim4_of_lt, ``t3Ld4_mask_eq)
  | _ => (``lim8, ``lt_lim8_of_lt, ``t3Ld8_mask_eq)

private def stConstOfBytes : Nat → Name × Name × Name
  | 1 => (``lim1, ``t3St1, ``t3St1_refines) | 2 => (``lim2, ``t3St2, ``t3St2_refines)
  | 4 => (``lim4, ``t3St4, ``t3St4_refines) | _ => (``lim8, ``t3St8, ``t3St8_refines)

private def mkInterpEq (pe : ProofEnv) (f ls vs k m : Lean.Expr) : MetaM Lean.Expr := do
  mkAppM ``Eq #[← mkAppM ``interpFlat #[pe.M, f, ls, vs, k, m],
    ← mkAppM ``InterpResult.ok #[pe.res, pe.m']]

private def withInterpDecl (pe : ProofEnv) (f ls vs k m : Lean.Expr)
    (body : Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := do
  withLocalDeclD `hInterp1 (← mkInterpEq pe f ls vs k m) body

mutual
private def proveLoadBool (cmd : String) (pe : ProofEnv) (ps : PathState)
    (kE : Lean.Expr) (kNode : FlatNode) (fuel : Nat) : MetaM Lean.Expr := do
  let tgt := ps.target.consumeMData
  unless tgt.isAppOfArity ``dite 5 do
    throwError "{cmd}: expected dite for .load bool, got{indentExpr tgt}"
  let .lam _hbdNm _ (.letE vNm vTy _ iteExpr _) _ := tgt.getArg! 3
    | throwError "{cmd}: unexpected bool load shape"
  let iteW := iteExpr.consumeMData
  unless iteW.isAppOfArity ``ite 5 do
    throwError "{cmd}: expected ite in bool load, got{indentExpr iteW}"
  let bodyTrue := iteW.getArg! 3
  if bodyTrue.hasLooseBVar 1 then
    throwError "{cmd}: unexpected proof dependency in bool load body"
  let kOut ← withLocalDeclD vNm vTy fun x => mkLambdaFVars #[x] (bodyTrue.instantiate1 x)
  let hk ← withLocalDeclD vNm vTy fun xFVar =>
    withLocalDeclD `b (mkConst ``Bool) fun bFVar =>
    withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
    withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 => do
      let hbLdTy ← mkAppM ``Eq #[xFVar, ← mkAppM ``enc #[mkConst ``Ty.bool, bFVar]]
      let hleTy ← mkAppM ``LE.le #[xFVar, mkU64LitExpr 1]
      withLocalDeclD `hb_ld hbLdTy fun hbLd =>
      withLocalDeclD `hle hleTy fun hle => do
        let pairB := mkApp4 (mkConst ``Sigma.mk [.zero, .zero])
          (mkConst ``Ty) (mkConst ``Val) (mkConst ``Ty.bool) bFVar
        let newVs ← mkAppM ``List.cons #[pairB, ps.vs]
        let hChain1 ← mkAppM ``frameChainOk_cons_vs #[pairB, ps.hChain]
        let hEnv1 ← mkAppM ``envRefines_push #[hbLd, ps.hEnv]
        withInterpDecl pe f1 ps.ls newVs kE ps.m fun hI1 => do
          let nextPs : PathState := {
            ps with vars := ps.vars.push xFVar, fuel := f1, vs := newVs, hEnv := hEnv1,
                    hChain := hChain1, hInterp := hI1, target := bodyTrue.instantiate1 xFVar }
          mkLambdaFVars #[xFVar, bFVar, f1, hlt1, hbLd, hle, hI1]
            (← proveNode cmd pe nextPs kNode fuel)
  mkAppOptM ``t3_step_load_bool #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls,
    some ps.vs, some (mkU64ListExpr ps.vars.toList.reverse), none, some kE, some ps.m,
    some pe.sz, some ps.mem, some pe.res, some pe.m', some pe.sz0,
    some pe.callPreExpr, some pe.callPostExpr, some pe.invExpr,
    some kOut, some ps.hEnv, some ps.hMem, some ps.hInterp, some hk]
termination_by (fuel, 1)

private def proveLoadBits (cmd : String) (pe : ProofEnv) (ps : PathState)
    (n b : Nat) (kE : Lean.Expr) (kNode : FlatNode) (fuel : Nat) : MetaM Lean.Expr := do
  let tgt := ps.target.consumeMData
  unless tgt.isAppOfArity ``dite 5 do
    throwError "{cmd}: expected dite for .load bits, got{indentExpr tgt}"
  let .lam _hbdNm _ (.letE vNm vTy _ body _) _ := tgt.getArg! 3
    | throwError "{cmd}: unexpected bits load shape"
  if body.hasLooseBVar 1 then
    throwError "{cmd}: unexpected proof dependency in bits load body"
  let kOut ← withLocalDeclD vNm vTy fun x => mkLambdaFVars #[x] (body.instantiate1 x)
  let (limNm, hlimNm, hldNm) := limConstOfBytes b; let ldNm := ldNameOfBytes b
  let nLit := mkRawNatLit n; let bLit := mkRawNatLit b
  let hlim ← mkAppOptM hlimNm #[some pe.sz]
  let hld ← mkAppOptM hldNm #[some pe.sz, some ps.mem, some ps.m, some ps.hMem,
    some nLit, some (mkDecideLe n 64), some (mkEqRefl (mkConst ``Nat) bLit)]
  let bitsTyE := mkApp (mkConst ``Ty.bits) nLit
  let hk ← withLocalDeclD vNm vTy fun xFVar =>
    withLocalDeclD `v (mkApp (mkConst ``BitVec) nLit) fun vFVar =>
    withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
    withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 => do
      let hweqTy ← mkAppM ``Eq #[xFVar, ← mkAppM ``enc #[bitsTyE, vFVar]]
      withLocalDeclD `hweq hweqTy fun hweq => do
        let pairV := mkApp4 (mkConst ``Sigma.mk [.zero, .zero])
          (mkConst ``Ty) (mkConst ``Val) bitsTyE vFVar
        let newVs ← mkAppM ``List.cons #[pairV, ps.vs]
        let hChain1 ← mkAppM ``frameChainOk_cons_vs #[pairV, ps.hChain]
        let hEnv1 ← mkAppM ``envRefines_push #[hweq, ps.hEnv]
        withInterpDecl pe f1 ps.ls newVs kE ps.m fun hI1 => do
          let nextPs : PathState := {
            ps with vars := ps.vars.push xFVar, fuel := f1, vs := newVs, hEnv := hEnv1,
                    hChain := hChain1, hInterp := hI1, target := body.instantiate1 xFVar }
          mkLambdaFVars #[xFVar, vFVar, f1, hlt1, hweq, hI1]
            (← proveNode cmd pe nextPs kNode fuel)
  mkAppOptM ``t3_step_load_bits #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls,
    some ps.vs, some (mkU64ListExpr ps.vars.toList.reverse), some nLit, none, some kE,
    some ps.m, some pe.sz, some ps.mem, some pe.res, some pe.m', some pe.sz0,
    some pe.callPreExpr, some pe.callPostExpr, some pe.invExpr,
    some bLit, some (mkConst limNm), some (mkApp (mkConst ldNm) pe.sz), some hlim, some hld,
    some (mkDecideLe 1 b), some (mkEqRefl (mkConst ``Nat) bLit),
    some kOut, some ps.hEnv, some ps.hMem, some ps.hInterp, some hk]
termination_by (fuel, 1)

private def proveStore (cmd : String) (pe : ProofEnv) (ps : PathState)
    (tyE : Lean.Expr) (ty : TyKind) (_val _addr : ArgSpec) (kE : Lean.Expr)
    (kNode : FlatNode) (fuel : Nat) : MetaM Lean.Expr := do
  let b := bytesOfTyKind ty; let tgt := ps.target.consumeMData
  unless tgt.isAppOfArity ``dite 5 do
    throwError "{cmd}: expected dite for .store, got{indentExpr tgt}"
  let .lam _hbdNm _ (.letE mNm mTy _ body _) _ := tgt.getArg! 3
    | throwError "{cmd}: unexpected store shape"
  if body.hasLooseBVar 1 then
    throwError "{cmd}: unexpected proof dependency in store body"
  let kOut ← withLocalDeclD mNm mTy fun memV => mkLambdaFVars #[memV] (body.instantiate1 memV)
  let (limNm, stNm, hstNm) := stConstOfBytes b; let bLit := mkRawNatLit b
  let hlimNm := match b with
    | 1 => ``lt_lim1_of_lt | 2 => ``lt_lim2_of_lt | 4 => ``lt_lim4_of_lt | _ => ``lt_lim8_of_lt
  let hlim ← mkAppOptM hlimNm #[some pe.sz]
  let hst ← mkAppOptM hstNm #[some pe.sz, some tyE, some mkEqBoolTrueRefl,
    some (mkEqRefl (mkConst ``Nat) bLit), some (mkDecideLe (tyWordWidth ty) 64)]
  let valTy ← mkAppM ``Val #[tyE]
  let hk ← withLocalDeclD mNm mTy fun memFVar =>
    withLocalDeclD `v_val valTy fun vvFVar =>
    withLocalDeclD `a_val (mkApp (mkConst ``BitVec) (mkRawNatLit 64)) fun avFVar =>
    withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
    withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 => do
      let mNext ← mkAppM ``storeMem #[ps.m, tyE, avFVar, vvFVar]
      let memFVarMem ← mkAppM ``T3Mem.mem #[memFVar]
      let hMem1Ty ← mkAppM ``MemRefines #[memFVarMem, mNext]
      let hsz1Ty ← mkAppM ``Eq #[← mkAppM ``ByteArray.size #[memFVarMem], pe.sz0]
      withLocalDeclD `hMem1 hMem1Ty fun hMem1 =>
      withLocalDeclD `hsz1 hsz1Ty fun hsz1 =>
      withInterpDecl pe f1 ps.ls ps.vs kE mNext fun hI1 => do
        let nextPs : PathState := {
          ps with fuel := f1, m := mNext, mem := memFVar, hMem := hMem1, hsz := hsz1,
                  hInterp := hI1, target := body.instantiate1 memFVar }
        mkLambdaFVars #[memFVar, vvFVar, avFVar, f1, hlt1, hMem1, hsz1, hI1]
          (← proveNode cmd pe nextPs kNode fuel)
  mkAppOptM ``t3_step_store #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls,
    some ps.vs, some (mkU64ListExpr ps.vars.toList.reverse), some tyE, none, none, some kE,
    some ps.m, some pe.sz, some ps.mem, some pe.res, some pe.m', some pe.sz0,
    some pe.callPreExpr, some pe.callPostExpr, some pe.invExpr,
    some bLit, some (mkConst limNm), some (mkApp (mkConst stNm) pe.sz), some hlim, some hst,
    some (mkDecideLe 1 b), some (mkEqRefl (mkConst ``Nat) bLit),
    some kOut, some ps.hEnv, some ps.hMem, some ps.hsz, some ps.hInterp, some hk]
termination_by (fuel, 1)

private def proveCall (cmd : String) (pe : ProofEnv) (ps : PathState)
    (fnmE asE bsE argsE kE : Lean.Expr) (resumeId : Nat) (bsTys : List TyKind) :
    MetaM Lean.Expr := do
  let tgt := ps.target.consumeMData
  unless tgt.isAppOfArity ``T3LoopOut.call 6 do
    throwError "{cmd}: expected T3LoopOut.call for .call, got{indentExpr tgt}"
  let resume := tgt.getArg! 5
  let spec := pe.blocks[resumeId]!
  let specE := mkBlkSpecExpr pe.rsExpr spec
  let blkSpecTy := mkApp (mkConst ``BlkSpec) pe.rsExpr
  let optBlkSpecTy := mkApp (mkConst ``Option [.zero]) blkSpecTy
  let someSpec := mkOptSome blkSpecTy specE
  let htblTy ← mkAppM ``Eq #[← mkAppM ``getElem? #[pe.tableExpr, mkRawNatLit resumeId], someSpec]
  let htbl := mkApp2 (mkConst ``id [.zero]) htblTy (mkEqRefl optBlkSpecTy someSpec)
  let hDepthLe ← mkAppOptM ``blkTable_depth_le #[some pe.rsExpr, some pe.tableExpr,
    some (mkRawNatLit pe.numSlots), some mkEqBoolTrueRefl, some (mkRawNatLit resumeId),
    some specE, some htbl]
  let xsList := ps.vars.toList
  let xsE := mkU64ListExpr xsList
  let padE := mkU64ListExpr
    (List.replicate (pe.numSlots - (xsList.length + bsTys.length)) (mkU64LitExpr 0))
  let usE := mkU64ListExpr xsList.reverse
  let retsTy ← mkAppM ``Tup #[mkConst ``Val, bsE]
  let mem64Ty := mkApp (mkConst ``Mem) (mkRawNatLit 64)
  let resUListTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt64)
  let t3MemSzTy := mkApp (mkConst ``T3Mem) pe.sz
  let hk ← withLocalDeclD `rets retsTy fun retsFVar =>
    withLocalDeclD `m1 mem64Ty fun m1FVar =>
    withLocalDeclD `f1 (mkConst ``Nat) fun f1 =>
    withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 =>
    withLocalDeclD `resU resUListTy fun resUFVar =>
    withLocalDeclD `mem1 t3MemSzTy fun mem1FVar => do
      let hresUTy ← mkAppM ``Eq #[resUFVar, ← mkAppOptM ``encTup #[some bsE, some retsFVar]]
      let hMem1Ty ← mkAppM ``MemRefines #[← mkAppM ``T3Mem.mem #[mem1FVar], m1FVar]
      let hsz1Ty ← mkAppM ``Eq #[← mkAppM ``ByteArray.size #[← mkAppM ``T3Mem.mem #[mem1FVar]],
        pe.sz0]
      let newVs ← mkAppM ``pushTup #[retsFVar, ps.vs]
      let hChain1 ← mkAppM ``frameChainOk_pushTup_vs #[retsFVar, ps.hChain]
      withLocalDeclD `hresU hresUTy fun hresU =>
      withLocalDeclD `hMem1 hMem1Ty fun hMem1 =>
      withLocalDeclD `hsz1 hsz1Ty fun hsz1 =>
      withInterpDecl pe f1 ps.ls newVs kE m1FVar fun hI1 => do
        let hEnv1 ← mkAppOptM ``envRefines_callResumeRegs #[some bsE, some retsFVar, some ps.vs,
          some xsE, some resUFVar, some padE, some hresU, some ps.hEnv]
        let p1 ← mkAndChain [htbl, hDepthLe, hEnv1, hChain1, hMem1, hsz1, hI1]
        let resSt := resume.beta #[resUFVar, mem1FVar]
        let wSpec ← mkExistsChain [specE, newVs, ps.ls, m1FVar]
          (pe.invExpr.beta #[f1, resSt]) p1
        mkLambdaFVars #[retsFVar, m1FVar, f1, hlt1, resUFVar, mem1FVar, hresU, hMem1, hsz1, hI1]
          wSpec
  mkAppOptM ``t3_step_call_escape #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls, some ps.vs,
    some usE, some fnmE, some asE, some bsE, some argsE, some kE, some ps.m, some pe.sz,
    some ps.mem, some pe.res, some pe.m', some pe.sz0, some pe.invExpr, some resume,
    some ps.hEnv, some ps.hMem, some ps.hsz, some ps.hInterp, some hk]

private def proveLet (cmd : String) (pe : ProofEnv) (ps : PathState)
    (opE resTysE kE : Lean.Expr) (argSpecs : List ArgSpec) (opInfo : OpInfo)
    (kNode : FlatNode) (fuel : Nat) : MetaM Lean.Expr := do
  let argExprs := (argSpecs.map (resolveArgExpr ps.vars)).toArray
  let heval := opInfo.mkEvalWordProof argExprs
  let usE := mkU64ListExpr ps.vars.toList.reverse
  let mkStepTail (resU : Lean.Expr) (newVars : Array Lean.Expr) (kBody kOutExpr : Lean.Expr)
      (isGuarded : Bool) : MetaM Lean.Expr := do
    let rTy ← mkAppM ``Tup #[mkConst ``Val, resTysE]
    let hk ← withLocalDeclD `r rTy fun rFVar =>
      withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
      withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 => do
        let vs1 ← mkAppM ``pushTup #[rFVar, ps.vs]
        let hChain1 ← mkAppM ``frameChainOk_pushTup_vs #[rFVar, ps.hChain]
        let us1 ← mkAppOptM ``pushEncTup #[some resTysE, some resU, some usE]
        let hEnv1Ty ← mkAppM ``EnvRefines #[vs1, us1]
        withLocalDeclD `hEnv1 hEnv1Ty fun hEnv1 =>
        withInterpDecl pe f1 ps.ls vs1 kE ps.m fun hI1 => do
          let nextPs : PathState := {
            ps with vars := newVars, fuel := f1, vs := vs1, hEnv := hEnv1,
                    hChain := hChain1, hInterp := hI1, target := kBody }
          mkLambdaFVars #[rFVar, f1, hlt1, hEnv1, hI1] (← proveNode cmd pe nextPs kNode fuel)
    if isGuarded then
      mkAppOptM ``t3_step_let_guarded #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls,
        some ps.vs, some usE, some resTysE, some opE, some kE, some ps.m, some pe.sz,
        some pe.res, some pe.m', some pe.sz0, some pe.callPreExpr, some pe.callPostExpr,
        some pe.invExpr, some (← opInfo.mkCondExpr argExprs), some resU, some kOutExpr,
        some mkEqBoolTrueRefl, some heval, some ps.hEnv, some ps.hInterp, some hk]
    else
      mkAppOptM ``t3_step_let_total #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls,
        some ps.vs, some usE, some resTysE, some opE, some kE, some ps.m, some pe.sz,
        some pe.res, some pe.m', some pe.sz0, some pe.callPreExpr, some pe.callPostExpr,
        some pe.invExpr, some resU, some kOutExpr,
        some mkEqBoolTrueRefl, some heval, some ps.hEnv, some ps.hInterp, some hk]
  let mkStep1 (xNm : Name) (xTy xVal body : Lean.Expr) (isGuarded : Bool) : MetaM Lean.Expr := do
    let kOut ← withLocalDeclD xNm xTy fun x => mkLambdaFVars #[x] (body.instantiate1 x)
    let rTy ← mkAppM ``Tup #[mkConst ``Val, resTysE]
    let t0E := resTysE.getArg! 1
    let hk ← withLocalDeclD xNm xTy fun xFVar =>
      withLocalDeclD `r rTy fun rFVar =>
      withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
      withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 => do
        let vs1 ← mkAppM ``pushTup #[rFVar, ps.vs]
        let hChain1 ← mkAppM ``frameChainOk_pushTup_vs #[rFVar, ps.hChain]
        let us1 ← mkAppM ``List.cons #[xFVar, usE]
        let hEnv1Ty ← mkAppM ``EnvRefines #[vs1, us1]
        withLocalDeclD `hEnv1 hEnv1Ty fun hEnv1 =>
        withInterpDecl pe f1 ps.ls vs1 kE ps.m fun hI1 => do
          let nextPs : PathState := {
            ps with vars := ps.vars.push xFVar, fuel := f1, vs := vs1, hEnv := hEnv1,
                    hChain := hChain1, hInterp := hI1, target := body.instantiate1 xFVar }
          mkLambdaFVars #[xFVar, rFVar, f1, hlt1, hEnv1, hI1]
            (← proveNode cmd pe nextPs kNode fuel)
    if isGuarded then
      mkAppOptM ``t3_step_let1_guarded #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls,
        some ps.vs, some usE, some t0E, some opE, some kE, some ps.m, some pe.sz,
        some pe.res, some pe.m', some pe.sz0, some pe.callPreExpr, some pe.callPostExpr,
        some pe.invExpr, some (← opInfo.mkCondExpr argExprs), some xVal, some kOut,
        some mkEqBoolTrueRefl, some heval, some ps.hEnv, some ps.hInterp, some hk]
    else
      mkAppOptM ``t3_step_let1_total #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls,
        some ps.vs, some usE, some t0E, some opE, some kE, some ps.m, some pe.sz,
        some pe.res, some pe.m', some pe.sz0, some pe.callPreExpr, some pe.callPostExpr,
        some pe.invExpr, some xVal, some kOut,
        some mkEqBoolTrueRefl, some heval, some ps.hEnv, some ps.hInterp, some hk]
  let tgt := ps.target.consumeMData
  if opInfo.isGuarded then
    unless tgt.isAppOfArity ``ite 5 do
      throwError "{cmd}: expected ite for guarded .let_, got{indentExpr tgt}"
    let tBr := tgt.getArg! 3
    let .letE xNm xTy xVal body _ := tBr | throwError "{cmd}: expected let in guarded branch"
    mkStep1 xNm xTy xVal body true
  else if opInfo.numRes == 1 then
    let .letE xNm xTy xVal body _ := tgt
      | throwError "{cmd}: expected let for 1-res .let_, got{indentExpr tgt}"
    mkStep1 xNm xTy xVal body false
  else if opInfo.hasDirectPair then
    let .letE x0Nm x0Ty x0Val b0 _ := tgt
      | throwError "{cmd}: expected 1st let for 2-res .let_, got{indentExpr tgt}"
    withLetDecl x0Nm x0Ty x0Val fun x0 => do
      let .letE x1Nm x1Ty x1Val b1 _ := b0.instantiate1 x0
        | throwError "{cmd}: expected 2nd let for 2-res .let_"
      withLetDecl x1Nm x1Ty x1Val fun x1 => do
        let pf ← mkStepTail (mkU64Tup2 x0 x1) (ps.vars.push x0 |>.push x1)
          (b1.instantiate1 x1) tgt false
        mkLetFVars #[x0, x1] pf
  else
    let .letE pNm pTy pVal bp _ := tgt
      | throwError "{cmd}: expected pair let for addc/subb, got{indentExpr tgt}"
    withLetDecl pNm pTy pVal fun p => do
      let x0 := mkProj ``Prod 0 p; let x1 := mkProj ``Prod 1 p
      let pf ← mkStepTail (mkU64Tup2 x0 x1) (ps.vars.push x0 |>.push x1)
        (bp.instantiate1 p) tgt false
      mkLetFVars #[p] pf
termination_by (fuel, 1)

private def proveNode (cmd : String) (pe : ProofEnv) (ps : PathState) (node : FlatNode)
    (fuel : Nat := 100000) : MetaM Lean.Expr := do
  match fuel with
  | 0 => throwError "{cmd}: proof AST depth limit exceeded"
  | fuel + 1 => match node with
  | .ret vsE _ =>
    mkAppOptM ``t3_step_ret #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls, some ps.vs,
      some (mkU64ListExpr ps.vars.toList.reverse), some vsE, some ps.m, some pe.sz, some ps.mem,
      some pe.res, some pe.m', some pe.sz0, some pe.callPreExpr, some pe.callPostExpr,
      some pe.invExpr, some ps.hEnv, some ps.hMem, some ps.hsz, some ps.hInterp]
  | .hlt => do
    let postTy ← mkAppM ``T3PostCall #[pe.res, pe.m', pe.sz0,
      pe.callPreExpr, pe.callPostExpr, pe.invExpr, ps.fuel, ps.target]
    mkAppOptM ``t3_step_hlt #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls, some ps.vs,
      some ps.m, some pe.res, some pe.m', some postTy, some ps.hInterp]
  | .exit fnmE asE argsE => do
    let postTy ← mkAppM ``T3PostCall #[pe.res, pe.m', pe.sz0,
      pe.callPreExpr, pe.callPostExpr, pe.invExpr, ps.fuel, ps.target]
    mkAppOptM ``t3_step_exit #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls, some ps.vs,
      some fnmE, some asE, some argsE, some ps.m, some pe.res, some pe.m', some postTy,
      some ps.hInterp]
  | .jnz _ tE eE tNode eNode => do
    let tgt := ps.target.consumeMData
    unless tgt.isAppOfArity ``ite 5 do
      throwError "{cmd}: expected ite for .jnz, got{indentExpr tgt}"
    let tOut := tgt.getArg! 3; let eOut := tgt.getArg! 4
    let mkBr (bE bOut : Lean.Expr) (bNode : FlatNode) : MetaM Lean.Expr :=
      withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
      withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 =>
      withInterpDecl pe f1 ps.ls ps.vs bE ps.m fun hI1 => do
        let nextPs := { ps with fuel := f1, hInterp := hI1, target := bOut }
        mkLambdaFVars #[f1, hlt1, hI1] (← proveNode cmd pe nextPs bNode fuel)
    mkAppOptM ``t3_step_jnz #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls, some ps.vs,
      some (mkU64ListExpr ps.vars.toList.reverse), none, some tE, some eE, some ps.m,
      some pe.sz, some pe.res, some pe.m', some pe.sz0, some pe.callPreExpr, some pe.callPostExpr,
      some pe.invExpr, some tOut, some eOut,
      some ps.hEnv, some ps.hInterp, some (← mkBr tE tOut tNode), some (← mkBr eE eOut eNode)]
  | .group sigE bodiesE kE grpIds kNode => do
    let newVis := grpIds ++ ps.visIds
    let newFrame ← mkAppM ``GroupFrame.ofTBlocks #[bodiesE, ps.vs]
    let newLs ← mkAppM ``List.cons #[newFrame, ps.ls]
    let hk ← withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
      withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 => do
      let hcTy ← mkAppM ``FrameChainOk #[pe.tableExpr, mkNatListExpr newVis, ps.vs, newLs]
      withLocalDeclD `hChain1 hcTy fun hC1 =>
      withInterpDecl pe f1 newLs ps.vs kE ps.m fun hI1 => do
        let nextPs := {
          ps with visIds := newVis, fuel := f1, ls := newLs, hChain := hC1, hInterp := hI1 }
        mkLambdaFVars #[f1, hlt1, hC1, hI1] (← proveNode cmd pe nextPs kNode fuel)
    let partialApp ← mkAppOptM ``t3_step_group #[some pe.M, some ps.fuel, some pe.rsExpr,
      some pe.tableExpr, some (mkNatListExpr ps.visIds), some (mkNatListExpr grpIds), some ps.ls,
      some ps.vs, some sigE, some bodiesE, some kE, some ps.m, some pe.sz, some pe.res,
      some pe.m', some pe.sz0, some pe.callPreExpr, some pe.callPostExpr,
      some pe.invExpr, some ps.target, some ps.hChain,
      some (mkEqRefl (mkConst ``Nat) (mkRawNatLit grpIds.length))]
    let .forallE _ hentriesTy _ _ ← whnf (← inferType partialApp)
      | throwError "{cmd}: expected forall for t3_step_group hentries"
    let he ← buildHentries pe ps.hEnv grpIds ps.visIds hentriesTy
    pure (mkApp3 partialApp he ps.hInterp hk)
  | .jump j tgtId tsE argsE _ => do
    let spec := pe.blocks[tgtId]!; let specE := mkBlkSpecExpr pe.rsExpr spec
    let blkSpecTy := mkApp (mkConst ``BlkSpec) pe.rsExpr
    let hvis := mkEqRefl (mkApp (mkConst ``Option [.zero]) (mkConst ``Nat))
      (mkOptSome (mkConst ``Nat) (mkRawNatLit tgtId))
    let hspec := mkEqRefl (mkApp (mkConst ``Option [.zero]) blkSpecTy) (mkOptSome blkSpecTy specE)
    let hts := mkEqRefl (mkApp (mkConst ``List [.zero]) (mkConst ``Ty)) tsE
    let yExprs := ps.target.consumeMData.getAppArgs.extract 3 (3 + pe.numSlots)
    let usE := mkU64ListExpr ps.vars.toList.reverse
    let vsTgtTy := mkApp (mkConst ``List [.zero])
      (mkApp2 (mkConst ``Sigma [.zero, .zero]) (mkConst ``Ty) (mkConst ``Val))
    let lsTgtTy := mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``GroupFrame) pe.rsExpr)
    let vargsTy ← mkAppM ``Tup #[mkConst ``Val, tsE]
    let hk ← withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
      withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 =>
      withLocalDeclD `vargs vargsTy fun vargs =>
      withLocalDeclD `vs_tgt vsTgtTy fun vsTgt =>
      withLocalDeclD `ls_tgt lsTgtTy fun lsTgt => do
        let vsNext ← mkAppM ``pushTup #[vargs, vsTgt]
        let evalUs ← mkAppOptM ``evalArgsU #[some usE, some tsE, some argsE]
        let dropN ← mkAppM ``HSub.hSub #[← mkAppM ``List.length #[usE],
          mkRawNatLit spec.savedDepth]
        let usNext ← mkAppOptM ``pushEncTup
          #[some tsE, some evalUs, some (← mkAppM ``List.drop #[dropN, usE])]
        let hEnvNextTy ← mkAppM ``EnvRefines #[vsNext, usNext]
        let hChainTy ← mkAppM ``FrameChainOk
          #[pe.tableExpr, mkNatListExpr spec.visIds, vsNext, lsTgt]
        withLocalDeclD `hEnvNext hEnvNextTy fun hEnvNext =>
        withLocalDeclD `hChainNext hChainTy fun hChainNext =>
        withInterpDecl pe f1 lsTgt vsNext spec.bodyExpr ps.m fun hINext => do
          let fu1Nat ← mkAppM ``UInt64.toNat #[pe.fu1]
          let ihArgs := #[fu1Nat, pe.hdec, pe.fu1, mkEqRefl (mkConst ``Nat) fu1Nat,
            mkU32LitExpr tgtId] ++ yExprs ++ #[ps.mem, f1, specE, vsNext, lsTgt, ps.m, hspec,
            hEnvNext, hChainNext, ps.hMem, ps.hsz, hINext]
          let postProof ← mkAppOptM ``t3PostCall_of_loopMatch #[some pe.rsExpr, some pe.sz,
            some pe.res, some pe.m', some pe.sz0, some pe.callPreExpr, some pe.callPostExpr,
            some pe.invExpr, some f1, some ps.fuel, some hlt1, some pe.fu1, some ps.target,
            some (mkAppN pe.ih ihArgs)]
          mkLambdaFVars #[f1, hlt1, vargs, vsTgt, lsTgt, hEnvNext, hChainNext, hINext] postProof
    mkAppOptM ``t3_step_jump #[some pe.M, some ps.fuel, some pe.rsExpr, some pe.tableExpr,
      some (mkNatListExpr ps.visIds), some ps.ls, some ps.vs, some usE, some tsE,
      some (mkRawNatLit j), some (mkRawNatLit tgtId), some argsE, some ps.m, some pe.sz,
      some pe.res, some pe.m', some pe.sz0, some pe.callPreExpr, some pe.callPostExpr,
      some pe.invExpr, some ps.target, some specE,
      some ps.hEnv, some ps.hChain, some hvis, some hspec, some hts, some ps.hInterp, some hk]
  | .load _ .bool _ kE kNode => proveLoadBool cmd pe ps kE kNode fuel
  | .load _ (.bits n b) _ kE kNode => proveLoadBits cmd pe ps n b kE kNode fuel
  | .store tyE ty val addr kE kNode => proveStore cmd pe ps tyE ty val addr kE kNode fuel
  | .call _ fnmE asE bsE argsE kE resumeId bsTys _ =>
    proveCall cmd pe ps fnmE asE bsE argsE kE resumeId bsTys
  | .let_ opE resTysE kE _ argSpecs opInfo kNode =>
    proveLet cmd pe ps opE resTysE kE argSpecs opInfo kNode fuel
termination_by (fuel, 0)
end

private def extractGoUnfolding (cmd : String) (goNm : Name) (hasJumps : Bool)
    (sz : Lean.Expr) (fu : Lean.Expr) (goArgs : Array Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let goVal := (← getConstInfo goNm).value!
  let loopOutTy := mkApp2 (mkConst ``T3LoopOut) sz (mkApp (mkConst ``T3YieldState) sz)
  let goCall := mkAppN (mkConst goNm) goArgs
  if !hasJumps then
    let rhs := (goVal.beta goArgs).consumeMData
    let heq := mkApp2 (mkConst ``id [.zero])
      (mkApp3 (mkConst ``Eq [.succ .zero]) loopOutTy goCall rhs) (mkEqRefl loopOutTy goCall)
    return (rhs, heq)
  let accApp := (goVal.beta goArgs).consumeMData
  let numTail := goArgs.size - 2
  unless accApp.isAppOfArity ``Acc.rec (6 + numTail) do
    throwError "{cmd}: expected Acc.rec in {goNm}, got{indentExpr accApp}"
  let accArgs := accApp.getAppArgs
  let motive := accArgs[2]!; let step := accArgs[3]!
  let alpha := motive.beta #[fu, mkApp (mkConst ``t3FuelAcc) fu]
  let mut hEq := mkApp3 (mkConst ``accRec_t3Fuel_eq [.succ .zero]) alpha step fu
  let tailArgs := accArgs.extract 6 (6 + numTail)
  for arg in tailArgs do
    hEq ← mkAppM ``congrFun #[hEq, arg]
  let u64 := mkConst ``UInt64
  let relApp := mkApp2 (mkConst ``t3FuelRel) (mkBVar 0) fu
  let t3AccApp := mkApp (mkConst ``t3FuelAcc) (mkBVar 1)
  let funY := mkLambda `y .default u64 (mkLambda `hy .default relApp t3AccApp)
  let ihRec := mkLambda `y .default u64
    (mkLambda `hy .default relApp
      (mkAppN accApp.getAppFn #[u64, mkConst ``t3FuelRel, motive, step, mkBVar 1, t3AccApp]))
  let goRecLam := mkLambda `y .default u64
    (mkLambda `hy .default relApp (mkApp2 (mkConst goNm) sz (mkBVar 1)))
  let recTy ← inferType goRecLam
  let hRecEq := mkApp2 (mkConst ``id [.zero])
    (mkApp3 (mkConst ``Eq [.succ .zero]) recTy ihRec goRecLam) (mkEqRefl recTy goRecLam)
  let stepLamFn ← withLocalDeclD `g recTy fun g =>
    mkLambdaFVars #[g] (step.beta (#[fu, funY, g] ++ tailArgs))
  let hEq2 ← mkAppM ``Eq.trans #[hEq, ← mkAppM ``congrArg #[stepLamFn, hRecEq]]
  let rhs := (step.beta (#[fu, funY, goRecLam] ++ tailArgs)).consumeMData
  let heq := mkApp2 (mkConst ``id [.zero])
    (mkApp3 (mkConst ``Eq [.succ .zero]) loopOutTy goCall rhs) hEq2
  return (rhs, heq)

private def extractBlkDisp (cmd : String) (rhs hfuel : Lean.Expr) : MetaM Lean.Expr := do
  unless rhs.isAppOfArity ``dite 5 do
    throwError "{cmd}: expected top-level dite in Go unfolding{indentExpr rhs}"
  let .lam _ _ disp _ := rhs.getArg! 4
    | throwError "{cmd}: expected lambda in else branch of Go unfolding"
  return disp.instantiate1 hfuel

private def mkTupProjEncs (argsE : Lean.Expr) : List TyKind → MetaM (List Lean.Expr)
  | [] => return []
  | t :: rest => do
    return (← mkAppM ``enc #[tyKindExpr t, mkProj ``Prod 0 argsE]) ::
      (← mkTupProjEncs (mkProj ``Prod 1 argsE) rest)

private def addProofThm (isPub : Bool) (declNm : Name) (val : Lean.Expr)
    (tyOverride? : Option Lean.Expr := none) : MetaM Unit := do
  let ty ← match tyOverride? with
    | some t => instantiateMVars t
    | none => instantiateMVars (← inferType val)
  let env ← getEnv
  let nm := if isPub then declNm else mkPrivateName env declNm
  Lean.withExporting (isExporting := isPub) do
    addDecl (.thmDecl { name := nm, levelParams := [], type := ty, value := val })

private def addTblDef (isPub : Bool) (declNm : Name) (ty val : Lean.Expr) : CoreM Name := do
  let env ← getEnv; let nm := if isPub then declNm else mkPrivateName env declNm
  Lean.withExporting (isExporting := isPub) do
    addDecl (.defnDecl {
      name := nm, levelParams := [], type := ty,
      value := val, hints := .abbrev, safety := .safe })
  return nm

private def withGoBinders (tblExpr M sz res m' sz0 fuN : Lean.Expr) (rsExpr : Lean.Expr)
    (numSlots : Nat) (k : Array Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := do
  let blkSpecTy := mkApp (mkConst ``BlkSpec) rsExpr
  let vsListTy := mkApp (mkConst ``List [.zero])
    (mkApp2 (mkConst ``Sigma [.zero, .zero]) (mkConst ``Ty) (mkConst ``Val))
  let lsListTy := mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``GroupFrame) rsExpr)
  withLocalDeclD `fu (mkConst ``UInt64) fun fu => do
  let hfuTy ← mkAppM ``Eq #[← mkAppM ``UInt64.toNat #[fu], fuN]
  withLocalDeclD `hfu hfuTy fun hfu =>
  withLocalDeclD `blk (mkConst ``UInt32) fun blk => do
    let slotDecls := (Array.range numSlots).map fun i =>
      (Name.mkSimple s!"x{i}", fun _ => pure (mkConst ``UInt64))
    withLocalDeclsD slotDecls fun xs =>
    withLocalDeclD `mem (mkApp (mkConst ``T3Mem) sz) fun mem =>
    withLocalDecl `fuel .implicit (mkConst ``Nat) fun fuel =>
    withLocalDecl `spec .implicit blkSpecTy fun spec =>
    withLocalDecl `vs .implicit vsListTy fun vs =>
    withLocalDecl `ls .implicit lsListTy fun ls =>
    withLocalDecl `m .implicit (mkApp (mkConst ``Mem) (mkRawNatLit 64)) fun m => do
      let htblTy ← mkAppM ``Eq #[← mkAppM ``getElem? #[tblExpr, ← mkAppM ``UInt32.toNat #[blk]],
        mkOptSome blkSpecTy spec]
      let depthE ← mkAppM ``HAdd.hAdd #[← mkAppM ``BlkSpec.savedDepth #[spec],
        ← mkAppM ``List.length #[← mkAppM ``BlkSpec.argTys #[spec]]]
      let hEnvTy ← mkAppM ``EnvRefines #[vs, ← mkAppM ``usOfRegs #[mkU64ListExpr xs.toList, depthE]]
      let hChainTy ← mkAppM ``FrameChainOk #[tblExpr, ← mkAppM ``BlkSpec.visIds #[spec], vs, ls]
      let hMemTy ← mkAppM ``MemRefines #[← mkAppM ``T3Mem.mem #[mem], m]
      let hszTy ← mkAppM ``Eq #[← mkAppM ``ByteArray.size #[← mkAppM ``T3Mem.mem #[mem]], sz0]
      let hInterpTy ← mkAppM ``Eq #[
        ← mkAppM ``interpFlat #[M, fuel, ls, vs, ← mkAppM ``BlkSpec.body #[spec], m],
        ← mkAppM ``InterpResult.ok #[res, m']]
      withLocalDeclD `htbl htblTy fun htbl => withLocalDeclD `hEnv hEnvTy fun hEnv =>
      withLocalDeclD `hChain hChainTy fun hChain => withLocalDeclD `hMem hMemTy fun hMem =>
      withLocalDeclD `hsz hszTy fun hsz => withLocalDeclD `hInterp hInterpTy fun hInterp =>
        k (#[fu, hfu, blk] ++ xs ++
          #[mem, fuel, spec, vs, ls, m, htbl, hEnv, hChain, hMem, hsz, hInterp])

private def blockedWordOps : Std.HashSet Name := Std.HashSet.ofList [
  ``mulHi64, ``umulHiWord, ``smulHiWord, ``addcWord, ``subbWord, ``cmpWord, ``sextWord,
  ``shlWord, ``lshrWord, ``ashrWord, ``rotlWord, ``rotrWord, ``bswapWord, ``clzAux,
  ``ctzAux, ``popcntAux, ``sdivWord, ``sremWord, ``sdivWordOk, ``mask64, ``t3Ld1, ``t3Ld2,
  ``t3Ld4, ``t3Ld8, ``t3St1, ``t3St2, ``t3St4, ``t3St8, ``lim1, ``lim2, ``lim4, ``lim8,
  ``UInt64.lt, ``UInt64.decLt, ``UInt64.add,
  ``UInt64.sub, ``UInt64.mul, ``UInt64.div, ``UInt64.mod, ``UInt64.land, ``UInt64.lor,
  ``UInt64.xor, ``UInt64.shiftLeft, ``UInt64.shiftRight, ``UInt64.complement ]

private def withNoWordUnfold {α : Type} (extra? : Option Name := none) (x : MetaM α) : MetaM α := do
  let old? := (← read).customCanUnfoldPredicate?
  Lean.Meta.withCanUnfoldPred (fun cfg cinfo => do
    if blockedWordOps.contains cinfo.name || extra? == some cinfo.name then return false
    match old? with
    | some p => p cfg cinfo | none => Lean.Meta.canUnfoldDefault cfg cinfo) x

private def buildBlkBranch (cmd : String) (pe : ProofEnv)
    (fu blk mem fuel spec vs ls m htbl hEnv hChain hMem hsz hInterp hfuel : Lean.Expr)
    (xs : Array Lean.Expr) (goalOfOut : Lean.Expr → MetaM Lean.Expr) (treeK : FlatNode)
    (goCall blkToNat c blkBodyK bRest heqCur : Lean.Expr) (k : Nat) : MetaM Lean.Expr := do
  let blkSpecTy := mkApp (mkConst ``BlkSpec) pe.rsExpr
  let natTy := mkConst ``Nat; let regsE := mkU64ListExpr xs.toList
  let loopOutTy := mkApp2 (mkConst ``T3LoopOut) pe.sz (mkApp (mkConst ``T3YieldState) pe.sz)
  let hblkEqTy ← mkAppM ``Eq #[blkToNat, mkRawNatLit k]
  let b := pe.blocks[k]!
  let d := b.savedDepth + b.argTys.length
  let tblLam ← mkLam1 `i natTy fun i => do
    mkAppM ``Eq #[← mkAppM ``getElem? #[pe.tableExpr, i], mkOptSome blkSpecTy spec]
  let envLam ← mkLam1 `sp blkSpecTy fun sp => do
    let dep ← mkAppM ``HAdd.hAdd #[← mkAppM ``BlkSpec.savedDepth #[sp],
      ← mkAppM ``List.length #[← mkAppM ``BlkSpec.argTys #[sp]]]
    mkAppM ``EnvRefines #[vs, ← mkAppM ``usOfRegs #[regsE, dep]]
  let chainLam ← mkLam1 `sp blkSpecTy fun sp => do
    mkAppM ``FrameChainOk #[pe.tableExpr, ← mkAppM ``BlkSpec.visIds #[sp], vs, ls]
  let interpLam ← mkLam1 `sp blkSpecTy fun sp => do
    mkAppM ``Eq #[
      ← mkAppM ``interpFlat #[pe.M, fuel, ls, vs, ← mkAppM ``BlkSpec.body #[sp], m],
      ← mkAppM ``InterpResult.ok #[pe.res, pe.m']]
  let outLam ← mkLam1 `o loopOutTy goalOfOut
  let haFn ← withLocalDeclD `hk hblkEqTy fun hk => do
    let heqSpec ← mkAppM ``Option.some.inj #[← mkNdrec tblLam htbl hk]
    let heqSpecSymm ← mkEqSymm heqSpec
    let ps : PathState := {
      vars := xs[:d].toArray, visIds := b.visIds, fuel, ls, vs, m, mem,
      hEnv := ← mkNdrec envLam hEnv heqSpecSymm,
      hChain := ← mkNdrec chainLam hChain heqSpecSymm,
      hMem, hsz, hInterp := ← mkNdrec interpLam hInterp heqSpecSymm, target := blkBodyK }
    let postK ← proveNode cmd pe ps treeK
    let lmK ← mkAppOptM ``t3LoopMatchCall_of_post #[some pe.rsExpr, some pe.sz, some pe.res,
      some pe.m', some pe.sz0, some pe.callPreExpr, some pe.callPostExpr,
      some pe.invExpr, some fuel, some fu, some hfuel, some blkBodyK, some postK]
    mkLambdaFVars #[hk] lmK
  let hcFn := mkApp3 (mkConst ``u32_beq_true_of_toNat_eq) blk (mkRawNatLit k)
    (mkDecideLt k (2 ^ 32))
  return mkAppN (mkConst ``t3_ite_branch_sound) #[loopOutTy, outLam, goCall, blkBodyK, bRest, c,
    blkToNat, mkRawNatLit k, heqCur, hcFn, haFn]

private def mkFalseCallPrePost (sz : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let u64ListTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt64)
  let memSzTy := mkApp (mkConst ``T3Mem) sz
  let pre ← mkLam1 `_fn (mkConst ``String) fun _ =>
    mkLam1 `_args u64ListTy fun _ => mkLam1 `_mem memSzTy fun _ => pure (mkConst ``False)
  let post ← mkLam1 `_fn (mkConst ``String) fun _ =>
    mkLam1 `_args u64ListTy fun _ => mkLam1 `_mem memSzTy fun _ =>
    mkLam1 `_res u64ListTy fun _ => mkLam1 `_mem1 memSzTy fun _ => pure (mkConst ``False)
  return (pre, post)

private def buildGoSound (cmd : String) (isPub : Bool) (baseNm goNm : Name)
    (rsExpr tblExpr : Lean.Expr) (hasCalls hasJumps : Bool) (blocks : Array BlkEntry)
    (trees : Array FlatNode) (numSlots : Nat) : MetaM Name := do
  let natTy := mkConst ``Nat
  let goSoundProof ←
    withLocalDecl `M .implicit (mkConst ``Module) fun M =>
    withLocalDecl `sz .implicit (mkConst ``UInt64) fun sz => do
    let resTy ← mkAppM ``Tup #[mkConst ``Val, rsExpr]
    withLocalDecl `res .implicit resTy fun res =>
    withLocalDecl `m' .implicit (mkApp (mkConst ``Mem) (mkRawNatLit 64)) fun m' =>
    withLocalDecl `sz0 .implicit natTy fun sz0 => do
      let (callPreExpr, callPostExpr) ← if hasCalls then
          pure (← mkAppOptM ``T3ModuleCallPre #[some M, some sz],
            ← mkAppOptM ``T3ModuleCallPost #[some M, some sz])
        else mkFalseCallPrePost sz
      let invExpr ← mkAppM ``T3Inv #[tblExpr, M, sz, res, m', sz0]
      let loopOutTy := mkApp2 (mkConst ``T3LoopOut) sz (mkApp (mkConst ``T3YieldState) sz)
      let motive ← withLocalDeclD `fu_n natTy fun fuN => do
        let mb ← withGoBinders tblExpr M sz res m' sz0 fuN rsExpr numSlots fun bvs => do
          let fu := bvs[0]!; let blk := bvs[2]!; let xs := bvs.extract 3 (3 + numSlots)
          let mem := bvs[3 + numSlots]!; let fuel := bvs[4 + numSlots]!
          let goCall := mkAppN (mkConst goNm) (#[sz, fu, blk] ++ xs ++ #[mem])
          mkForallFVars bvs (← mkAppM ``T3LoopMatchCall
            #[res, m', sz0, callPreExpr, callPostExpr, invExpr, fuel, fu, goCall])
        mkLambdaFVars #[fuN] mb
      let indStep ← withLocalDeclD `fu_n natTy fun fuN => do
        let ihTy ← withLocalDeclD `m natTy fun mFVar =>
          withLocalDeclD `hlt (mkNatLtExpr mFVar fuN) fun hlt =>
            mkForallFVars #[mFVar, hlt] (motive.beta #[mFVar])
        withLocalDeclD `ih ihTy fun ih => do
          let inner ← withGoBinders tblExpr M sz res m' sz0 fuN rsExpr numSlots fun bvs => do
            let fu := bvs[0]!; let hfu := bvs[1]!; let blk := bvs[2]!
            let xs := bvs.extract 3 (3 + numSlots)
            let mem := bvs[3 + numSlots]!; let fuel := bvs[4 + numSlots]!
            let spec := bvs[5 + numSlots]!; let vs := bvs[6 + numSlots]!
            let ls := bvs[7 + numSlots]!; let m := bvs[8 + numSlots]!
            let htbl := bvs[9 + numSlots]!; let hEnv := bvs[10 + numSlots]!
            let hChain := bvs[11 + numSlots]!; let hMem := bvs[12 + numSlots]!
            let hsz := bvs[13 + numSlots]!; let hInterp := bvs[14 + numSlots]!
            let goArgs := #[sz, fu, blk] ++ xs ++ #[mem]
            let goCall := mkAppN (mkConst goNm) goArgs
            let (rhsDite, heqBase) ← extractGoUnfolding cmd goNm hasJumps sz fu goArgs
            let beqLhs ← mkAppM ``BEq.beq #[fu, mkU64LitExpr 0]
            let beqCond ← mkAppM ``Eq #[beqLhs, mkConst ``Bool.true]
            let instDecBeq ← mkAppM ``instDecidableEqBool #[beqLhs, mkConst ``Bool.true]
            let goalOfOut outE := mkAppM ``T3LoopMatchCall
              #[res, m', sz0, callPreExpr, callPostExpr, invExpr, fuel, fu, outE]
            let posBranch ← withLocalDeclD `hfuel beqCond fun hfuel => do
              let yieldSt ← mkAppM ``T3YieldState.mk #[blk, mkU64ListExpr xs.toList, mem]
              let heqGo ← mkAppM ``Eq.trans #[heqBase,
                ← mkAppOptM ``dite_eq_left #[some (rhsDite.getArg! 1), some (rhsDite.getArg! 2),
                  some hfuel, some (rhsDite.getArg! 0), some (rhsDite.getArg! 3),
                  some (rhsDite.getArg! 4)]]
              let hDepthLe ← mkAppOptM ``blkTable_depth_le #[some rsExpr, some tblExpr,
                some (mkRawNatLit numSlots), some mkEqBoolTrueRefl, none, some spec, some htbl]
              let p1 ← mkAndChain [htbl, hDepthLe, hEnv, hChain, hMem, hsz, hInterp]
              let wSpec ← mkExistsChain [spec, vs, ls, m] (invExpr.beta #[fuel, yieldSt]) p1
              let yieldProof ← mkAppOptM ``t3LoopMatchCall_yield_beq #[some rsExpr, some sz,
                some res, some m', some sz0, some callPreExpr, some callPostExpr, some invExpr,
                some fuel, some fu, some yieldSt, some hfuel, some wSpec]
              let outLam ← mkLam1 `o loopOutTy goalOfOut
              mkLambdaFVars #[hfuel]
                (← mkAppM ``Eq.mpr #[← mkAppM ``congrArg #[outLam, heqGo], yieldProof])
            let negBranch ← withLocalDeclD `hfuel (mkNot beqCond) fun hfuel => do
              let fu1 ← mkAppM ``HSub.hSub #[fu, mkU64LitExpr 1]
              let fu1Nat ← mkAppM ``UInt64.toNat #[fu1]
              let hdec ← mkNdrec (← mkLam1 `n natTy fun n => mkAppM ``LT.lt #[fu1Nat, n])
                (← mkAppM ``fuel_dec_lt #[hfuel]) hfu
              let pe : ProofEnv := {
                M, rsExpr, tableExpr := tblExpr, sz, res, m', sz0,
                callPreExpr, callPostExpr, invExpr,
                goConst := goNm, ih, fu, fu1, hdec, blocks, numSlots }
              let blkToNat ← mkAppM ``UInt32.toNat #[blk]
              let pred ← withLocalDeclD `n natTy fun nFVar => do
                let g ← goalOfOut goCall; let hEqTy ← mkAppM ``Eq #[blkToNat, nFVar]
                withLocalDeclD `hn hEqTy fun hnFVar => do
                  mkLambdaFVars #[nFVar] (← mkForallFVars #[hnFVar] g)
              let disp ← extractBlkDisp cmd rhsDite hfuel
              let heqDisp ← mkAppM ``Eq.trans #[heqBase,
                ← mkAppOptM ``dite_eq_right #[some (rhsDite.getArg! 1), some (rhsDite.getArg! 2),
                  some hfuel, some (rhsDite.getArg! 0),
                  some (rhsDite.getArg! 3), some (rhsDite.getArg! 4)]]
              withNoWordUnfold (some goNm) do
                let zeroLeTy ← mkAppM ``LE.le #[mkRawNatLit 0, blkToNat]
                let heqCur0 := mkLambda `_ .default zeroLeTy heqDisp
                let rec buildNatDispatch (k : Nat) (curPred curDisp heqCur : Lean.Expr) :
                    MetaM Lean.Expr := do
                  if k < blocks.size then
                    let w := curDisp.consumeMData
                    unless w.isAppOfArity ``ite 5 do
                      throwError "{cmd}: expected dispatch ite for block {k}{indentExpr w}"
                    let c := (w.getArg! 1).consumeMData.getArg! 1
                    let a := w.getArg! 3; let b := w.getArg! 4
                    let h0 ← buildBlkBranch cmd pe fu blk mem fuel spec vs ls m
                      htbl hEnv hChain hMem hsz hInterp hfuel xs goalOfOut trees[k]!
                      goCall blkToNat c a b heqCur k
                    let nextPred := mkLambda `j .default natTy
                      (curPred.beta #[mkApp (mkConst ``Nat.succ) (mkBVar 0)])
                    let heqNext := if k + 1 < blocks.size then
                        let hcSkip := mkApp3 (mkConst ``u32_beq_false_of_succ_le) blk
                          (mkRawNatLit k) (mkDecideLt k (2 ^ 32))
                        mkAppN (mkConst ``t3_ite_skip) #[loopOutTy, goCall, a, b, c, blkToNat,
                          mkRawNatLit k, heqCur, hcSkip]
                      else heqCur
                    let rest ← buildNatDispatch (k + 1) nextPred b heqNext
                    let rem := mkRawNatLit (blocks.size - 1 - k)
                    pure (mkApp4 (mkConst ``nat_forall_lt_succ) rem curPred h0 rest)
                  else pure (mkApp (mkConst ``nat_forall_lt_zero) curPred)
                let dispatchAll ← buildNatDispatch 0 pred disp heqCur0
                let hltBlks ← mkAppM ``getElem?_some_lt #[htbl]
                mkLambdaFVars #[hfuel]
                  (mkApp3 dispatchAll blkToNat hltBlks (mkEqRefl natTy blkToNat))
            let body ← mkAppOptM ``Decidable.byCases #[some beqCond, some (← goalOfOut goCall),
              some instDecBeq, some posBranch, some negBranch]
            mkLambdaFVars bvs body
          mkLambdaFVars #[fuN, ih] inner
      withLocalDeclD `fu_n natTy fun fuN =>
        mkLambdaFVars #[M, sz, res, m', sz0, fuN]
          (mkApp3 (mkConst ``Nat.strongRecOn [.zero]) motive fuN indStep)
  let goSoundNm := baseNm.appendAfter "_go_sound"
  addProofThm isPub goSoundNm goSoundProof
  let env ← getEnv
  return if isPub then goSoundNm else mkPrivateName env goSoundNm

private def unpackExistsN : Nat → Lean.Expr →
    (Array Lean.Expr → Lean.Expr → MetaM Lean.Expr) → MetaM Lean.Expr
  | 0, h, k => k #[] h
  | n + 1, h, k => do
    let hTy ← whnf (← inferType h)
    unless hTy.isAppOfArity ``Exists 2 do
      throwError "tier3_fn!: expected Exists, got{indentExpr hTy}"
    let inner ← withLocalDeclD `x (hTy.getArg! 0) fun x =>
      withLocalDeclD `hx ((hTy.getArg! 1).beta #[x]) fun hx => do
        mkLambdaFVars #[x, hx] (← unpackExistsN n hx fun xs hlast => k (#[x] ++ xs) hlast)
    mkAppM ``Exists.elim #[h, inner]

private def buildRefinesThm (isPub : Bool) (baseNm goNm stepNm entryNm goSoundNm : Name)
    (fnExpr rsExpr tblExpr : Lean.Expr) (hasCalls : Bool) (fnAs : List TyKind)
    (blocks : Array BlkEntry) (numSlots : Nat) : MetaM Unit := do
  let tyTy := mkConst ``Ty; let natTy := mkConst ``Nat; let u64 := mkConst ``UInt64
  let mem64Ty := mkApp (mkConst ``Mem) (mkRawNatLit 64)
  let valSigmaTy := mkApp2 (mkConst ``Sigma [.zero, .zero]) tyTy (mkConst ``Val)
  let asProj ← mkAppM ``Fn.as #[fnExpr]
  let argsTy ← mkAppM ``Tup #[mkConst ``Val, asProj]
  let resTy ← mkAppM ``Tup #[mkConst ``Val, rsExpr]
  let blkSpecTy := mkApp (mkConst ``BlkSpec) rsExpr
  let optBlkSpecTy := mkApp (mkConst ``Option [.zero]) blkSpecTy
  let withCallBinders (M sz : Lean.Expr)
      (k : Option (Lean.Expr × Lean.Expr) → MetaM (Lean.Expr × Lean.Expr)) :
      MetaM (Lean.Expr × Lean.Expr) := do
    if hasCalls then
      let preE ← mkAppOptM ``T3ModuleCallPre #[some M, some sz]
      let u64ListTy := mkApp (mkConst ``List [.zero]) u64
      let memSzTy := mkApp (mkConst ``T3Mem) sz
      let onCallTy ←
        withLocalDeclD `fn (mkConst ``String) fun fnV =>
        withLocalDeclD `args u64ListTy fun argsV =>
        withLocalDeclD `mem memSzTy fun memV =>
        withLocalDeclD `hp (mkApp3 preE fnV argsV memV) fun hpV =>
          mkForallFVars #[fnV, argsV, memV, hpV] (mkApp (mkConst ``T3Out) sz)
      withLocalDeclD `onCall onCallTy fun onCall => do
      let hCallTy ← mkAppOptM ``T3CallHandlerOk #[some M, some sz, some onCall]
      withLocalDeclD `hCall hCallTy fun hCall => k (some (onCall, hCall))
    else k none
  let (refinesProof, refinesTy) ←
    withLocalDecl `M .implicit (mkConst ``Module) fun M =>
    withLocalDecl `fuel .implicit natTy fun fuel =>
    withLocalDeclD `args argsTy fun args =>
    withLocalDecl `m .implicit mem64Ty fun m =>
    withLocalDecl `sz .implicit u64 fun sz =>
    withLocalDeclD `mem (mkApp (mkConst ``T3Mem) sz) fun mem =>
    withCallBinders M sz fun callFn? => do
    let hMemTy ← mkAppM ``MemRefines #[← mkAppM ``T3Mem.mem #[mem], m]
    withLocalDeclD `hMem hMemTy fun hMem =>
    withLocalDecl `res .implicit resTy fun res =>
    withLocalDecl `m' .implicit mem64Ty fun m' => do
    let hITy ← mkAppM ``Eq #[← mkAppM ``interpFn #[M, fuel, fnExpr, args, m],
      ← mkAppM ``InterpResult.ok #[res, m']]
    withLocalDeclD `hInterp hITy fun hInterp => do
      let sz0 ← mkAppM ``ByteArray.size #[← mkAppM ``T3Mem.mem #[mem]]
      let invExpr ← mkAppM ``T3Inv #[tblExpr, M, sz, res, m', sz0]
      let (callPreE, callPostE) ← if hasCalls then
          pure (← mkAppOptM ``T3ModuleCallPre #[some M, some sz],
            ← mkAppOptM ``T3ModuleCallPost #[some M, some sz])
        else mkFalseCallPrePost sz
      let stepSz := mkApp (mkConst stepNm) sz
      let argEncs ← mkTupProjEncs args fnAs
      let zeroPad := (List.range (numSlots - fnAs.length)).map fun _ => mkU64LitExpr 0
      let regs0 := mkU64ListExpr (argEncs ++ zeroPad)
      let s0 ← mkAppM ``T3YieldState.mk #[mkU32LitExpr 0, regs0, mem]
      let maxFuel := mkU64LitExpr 0xFFFFFFFFFFFFFFFF
      let maxFuelNat ← mkAppM ``UInt64.toNat #[maxFuel]
      let hstep ← withLocalDeclD `f1 natTy fun f1 =>
        withLocalDeclD `s (mkApp (mkConst ``T3YieldState) sz) fun s =>
        withLocalDeclD `hInv (invExpr.beta #[f1, s]) fun hInv => do
          let hStepCall := mkApp2 stepSz maxFuel s
          let body ← unpackExistsN 4 hInv fun wits hc => do
            let spec := wits[0]!; let vs := wits[1]!; let ls := wits[2]!; let mS := wits[3]!
            let cs ← unpackAnds 7 hc
            let hd ← mkAppOptM ``blkTable_depth_le #[some rsExpr, some tblExpr,
              some (mkRawNatLit numSlots), some mkEqBoolTrueRefl, none, some spec, some cs[0]!]
            let hUsEq ← mkAppM ``usOfRegs_map_range_getD #[hd, cs[1]!]
            let envLam ← mkLam1 `us (mkApp (mkConst ``List [.zero]) u64) fun us =>
              mkAppM ``EnvRefines #[vs, us]
            let hEnvS ← mkAppM ``Eq.mpr #[← mkAppM ``congrArg #[envLam, hUsEq], cs[2]!]
            let regsS ← mkAppM ``T3YieldState.regs #[s]
            let regGetDs := (Array.range numSlots).map fun i =>
              mkAppN (mkConst ``List.getD [.zero]) #[u64, regsS, mkRawNatLit i, mkU64LitExpr 0]
            let gsArgs := #[M, sz, res, m', sz0, maxFuelNat, maxFuel,
              mkEqRefl natTy maxFuelNat, ← mkAppM ``T3YieldState.blk #[s]] ++ regGetDs ++
              #[← mkAppM ``T3YieldState.mem #[s], f1, spec, vs, ls, mS, cs[0]!, hEnvS,
                cs[3]!, cs[4]!, cs[5]!, cs[6]!]
            let eTy ← mkAppM ``Eq #[← mkAppM ``BEq.beq #[maxFuel, mkU64LitExpr 0],
              mkConst ``Bool.true]
            let hnz ← withLocalDeclD `e eTy fun e => mkLambdaFVars #[e]
              (mkApp4 (mkConst ``Bool.noConfusion [.zero])
                (mkConst ``False) (mkConst ``Bool.false) (mkConst ``Bool.true) e)
            mkAppOptM ``t3PostCall_of_loopMatch_nz #[some rsExpr, some sz, some res, some m',
              some sz0, some callPreE, some callPostE, some invExpr, some f1, some maxFuel,
              some hnz, some hStepCall, some (mkAppN (mkConst goSoundNm) gsArgs)]
          mkLambdaFVars #[f1, s, hInv] body
      let spec0 := mkBlkSpecExpr rsExpr blocks[0]!
      let vs0 ← mkAppM ``pushTup #[args, mkApp (mkConst ``List.nil [.zero]) valSigmaTy]
      let ls0 := mkApp (mkConst ``List.nil [.zero]) (mkApp (mkConst ``GroupFrame) rsExpr)
      let htbl0 := mkEqRefl optBlkSpecTy (mkOptSome blkSpecTy spec0)
      let hChain0 ← mkAppOptM ``FrameChainOk.nil #[some rsExpr, some tblExpr, some vs0]
      let tflatRs := mkApp (mkConst ``TFlat) rsExpr
      let reifE := mkApp3 (mkConst ``reifyFunc) asProj rsExpr (← mkAppM ``Fn.body #[fnExpr])
      let hNorm := mkApp2 (mkConst ``id [.zero])
        (mkApp3 (mkConst ``Eq [.succ .zero]) tflatRs reifE blocks[0]!.bodyExpr)
        (mkEqRefl tflatRs blocks[0]!.bodyExpr)
      let interpMotive ← mkLam1 `b tflatRs fun b => do
        mkAppM ``Eq #[← mkAppM ``interpFlat #[M, fuel, ls0, vs0, b, m],
          ← mkAppM ``InterpResult.ok #[res, m']]
      let p1 ← mkAndChain [htbl0, mkDecideLe fnAs.length numSlots,
        ← mkAppM ``envRefines_of_encTup #[args], hChain0, hMem, mkEqRefl natTy sz0,
        ← mkNdrec interpMotive hInterp hNorm]
      let hs0 ← mkExistsChain [spec0, vs0, ls0, m] (invExpr.beta #[fuel, s0]) p1
      let t3OutTy := mkApp (mkConst ``T3Out) sz
      let resUListTy := mkApp (mkConst ``List [.zero]) u64
      let t3MemSzTy := mkApp (mkConst ``T3Mem) sz
      let okArm ← withLocalDeclD `resU resUListTy fun resU =>
        withLocalDeclD `memOut t3MemSzTy fun memOut => do
          let e1 ← mkAppM ``Eq #[resU, ← mkAppOptM ``encTup #[some rsExpr, some res]]
          let e2 ← mkAppM ``MemRefines #[← mkAppM ``T3Mem.mem #[memOut], m']
          let e3 ← mkAppM ``Eq #[← mkAppM ``ByteArray.size #[← mkAppM ``T3Mem.mem #[memOut]], sz0]
          let body ← mkAppM ``And #[e1, ← mkAppM ``And #[e2, e3]]
          mkLambdaFVars #[resU, memOut] body
      let (fe, safeTy, entryPred, callAll) ← match callFn? with
        | some (onCall, hCall) => do
          let loopOutTy := mkApp2 (mkConst ``T3LoopOut) sz (mkApp (mkConst ``T3YieldState) sz)
          let fastCallE := mkAppN (mkConst goNm)
            (#[sz, maxFuel, mkU32LitExpr 0] ++ argEncs.toArray ++ zeroPad.toArray ++ #[mem])
          let fe ← mkAppOptM ``fastCallEntry_of_rel #[some rsExpr, some sz, some res, some m',
            some sz0, some stepSz, some callPreE, some callPostE, some onCall, some hCall,
            some invExpr, some hstep, some fuel, some s0, some hs0, some fastCallE,
            some (mkEqRefl loopOutTy fastCallE)]
          let safeTy ← mkAppOptM ``T3CallSafe #[some sz, some (mkApp (mkConst ``T3YieldState) sz),
            some stepSz, some callPreE, some callPostE, some s0]
          let pred ← withLocalDeclD `hSafe safeTy fun hSafe => do
            let entryCall := mkAppN (mkConst entryNm)
              (#[sz, callPreE, callPostE, onCall, hCall] ++ argEncs.toArray ++ #[mem, hSafe])
            let matchExpr := mkApp5 (mkConst ``T3Out.casesOn [.succ .zero]) sz
              (mkLambda `x .default t3OutTy (mkSort .zero)) entryCall okArm (mkConst ``False)
            mkLambdaFVars #[hSafe] matchExpr
          pure (fe, safeTy, pred, #[onCall, hCall])
        | none => do
          let fe ← mkAppOptM ``fastEntry_of_rel #[some rsExpr, some sz, some res, some m',
            some sz0, some stepSz, some invExpr, some hstep, some fuel, some s0, some hs0]
          let safeTy ← mkAppOptM ``T3Safe #[some sz, some (mkApp (mkConst ``T3YieldState) sz),
            some stepSz, some s0]
          let pred ← withLocalDeclD `hSafe safeTy fun hSafe => do
            let entryCall := mkAppN (mkConst entryNm) (#[sz] ++ argEncs.toArray ++ #[mem, hSafe])
            let matchExpr := mkApp5 (mkConst ``T3Out.casesOn [.succ .zero]) sz
              (mkLambda `x .default t3OutTy (mkSort .zero)) entryCall okArm (mkConst ``False)
            mkLambdaFVars #[hSafe] matchExpr
          pure (fe, safeTy, pred, #[])
      let expectedExTy ← mkAppOptM ``Exists #[some safeTy, some entryPred]
      let allBinders := #[M, fuel, args, m, sz, mem] ++ callAll ++ #[hMem, res, m', hInterp]
      let prf ← mkLambdaFVars allBinders fe
      let ty ← mkForallFVars allBinders expectedExTy
      return (prf, ty)
  addProofThm isPub (baseNm.appendAfter "_refines") refinesProof (some refinesTy)

/-! ## 3. `tier3_fn!` Command Elaborator -/

/-- Elaborate a closed `LeanQbe.T.Fn` term into an unboxed Tier-3 block-dispatch
implementation (`<name>`, `<name>Step`, `<name>Go`) plus a kernel-checked equivalence theorem
`<name>_refines` (`<= std3`, stated syntactically over `<name>`). If the function contains `.call`
nodes, `<name>` accepts `(CallPre, CallPost, onCall, hCall)` via `runCallEntry`. -/
scoped syntax "tier3_fn! " ident " := " term : command

scoped elab_rules : command
  | `(tier3_fn! $id:ident := $fnTerm:term) => do
  let cmd := "tier3_fn!"
  let curNs ← getCurrNamespace
  let baseNm := curNs ++ id.getId
  let (fnExpr, rsExpr, fnAs, blocks, trees, numSlots) ← liftTermElabM do
    let fnE ← instantiateMVars (← Term.elabTermEnsuringType fnTerm (mkConst ``Fn) <*
      Term.synthesizeSyntheticMVarsNoPostponing)
    if fnE.hasExprMVar || fnE.hasFVar then throwError "{cmd}: expected closed Fn term"
    let fnW ← kwhnf cmd fnE
    unless fnW.isAppOfArity ``Fn.mk 4 do
      throwError "{cmd}: Fn term did not reduce to Fn.mk:{indentExpr fnW}"
    let asE := fnW.getArg! 1; let rsE := fnW.getArg! 2; let bodyFnE := fnW.getArg! 3
    let fnAs ← decodeTyList cmd asE; let fnRs ← decodeTyList cmd rsE
    let reified ← kwhnf cmd (mkApp3 (mkConst ``reifyFunc) asE rsE bodyFnE)
    let entry0 : BlkEntry := {
      id := 0, savedDepth := 0, argTys := fnAs, argTysExpr := asE,
      bodyExpr := reified, visIds := [] }
    let (tree0, norm0, st1) ←
      parseCfgNode cmd rsE fnRs fnAs.length [] reified { blocks := #[entry0], trees := #[.hlt] }
    let stFinal : CfgState :=
      { blocks := st1.blocks.set! 0 { st1.blocks[0]! with bodyExpr := norm0 }
        trees := st1.trees.set! 0 tree0 }
    let numSlots := stFinal.blocks.foldl (fun a b => Nat.max a (b.savedDepth + b.argTys.length)) 0
    return (fnE, rsE, fnAs, stFinal.blocks, stFinal.trees, numSlots)
  let isPub := (← getScope).isPublic
  let hasCalls := trees.any hasCallNode
  let hasJumps := trees.any hasJumpNode
  let (goNm, stepNm, entryNm) ←
    emitRuntimeDecls id.getId fnAs.length numSlots hasCalls blocks trees
  liftTermElabM do
    let blkSpecTy := mkApp (mkConst ``BlkSpec) rsExpr
    let tblListE := (blocks.toList.map (mkBlkSpecExpr rsExpr)).foldr
      (fun x acc => mkApp3 (mkConst ``List.cons [.zero]) blkSpecTy x acc)
      (mkApp (mkConst ``List.nil [.zero]) blkSpecTy)
    let tblNm ← addTblDef isPub (baseNm.appendAfter "_table")
      (mkApp (mkConst ``List [.zero]) blkSpecTy) tblListE
    let goSoundNm ← buildGoSound cmd isPub baseNm goNm rsExpr (mkConst tblNm)
      hasCalls hasJumps blocks trees numSlots
    buildRefinesThm isPub baseNm goNm stepNm entryNm goSoundNm fnExpr rsExpr (mkConst tblNm)
      hasCalls fnAs blocks numSlots
end
end LeanQbe.T.FastInterp.Tier3
