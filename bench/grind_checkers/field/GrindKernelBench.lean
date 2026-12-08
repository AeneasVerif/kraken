/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Common.MetaBench
import Common.BenchCases
import LeanQbe.T.Examples.GrindCheckers.Field.Proc
meta import Lean
meta import Common.MetaBench
meta import Common.BenchCases
meta import LeanQbe.T.Examples.GrindCheckers.Field.Proc

/-!
# `grind` Tactic & Pure C++ Kernel Benchmark Driver (`GrindKernelBench`)

Uses `Common.MetaBench` (`measureExpr`, `collectNewConsts`, `checkDeclsBestOf`, `sizedLit`, `fmtF6`)
to measure best-of-`R` `grind` vs C0 `denoteRpnLhsK` / `denotePolyQOfNatLhsK` kernel verification.
-/

set_option autoImplicit false

namespace LeanQbe.Bench.GrindFieldKernel

meta section

open Lean Meta Elab Tactic
open LeanQbe.T.Native
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open Common.MetaBench Common.BenchCases

private structure BenchCase where
  label : String
  mode : String
  probBytes : Nat
  goalTy : Expr
  c0Decl : Declaration

private structure FieldOps where
  α : Expr
  sr : Expr
  addH : Expr
  subH : Expr
  mulH : Expr
  divH : Expr
  invH : Expr
  negH : Expr
  npowH : Expr
  zpowH : Expr

private def mkFieldOps (α : Expr) : MetaM FieldOps := do
  let sr ← synthInstance (mkApp (mkConst ``Lean.Grind.Semiring [Level.zero]) α)
  let mkBin (cls fn : Name) : MetaM Expr := do
    let inst ← synthInstance (mkApp3 (mkConst cls [Level.zero, Level.zero, Level.zero]) α α α)
    return mkApp4 (mkConst fn [Level.zero, Level.zero, Level.zero]) α α α inst
  let mkUn (cls fn : Name) : MetaM Expr := do
    let inst ← synthInstance (mkApp (mkConst cls [Level.zero]) α)
    return mkApp2 (mkConst fn [Level.zero]) α inst
  let addH ← mkBin ``HAdd ``HAdd.hAdd
  let subH ← mkBin ``HSub ``HSub.hSub
  let mulH ← mkBin ``HMul ``HMul.hMul
  let divH ← mkBin ``HDiv ``HDiv.hDiv
  let invH ← mkUn ``Inv ``Inv.inv
  let negH ← mkUn ``Neg ``Neg.neg
  let natTy := mkConst ``Nat
  let intTy := mkConst ``Int
  let npowInst ← synthInstance
    (mkApp3 (mkConst ``HPow [Level.zero, Level.zero, Level.zero]) α natTy α)
  let npowH := mkApp4 (mkConst ``HPow.hPow [Level.zero, Level.zero, Level.zero]) α natTy α npowInst
  let zpowInst ← synthInstance
    (mkApp3 (mkConst ``HPow [Level.zero, Level.zero, Level.zero]) α intTy α)
  let zpowH := mkApp4 (mkConst ``HPow.hPow [Level.zero, Level.zero, Level.zero]) α intTy α zpowInst
  return { α, sr, addH, subH, mulH, divH, invH, negH, npowH, zpowH }

private def mkFieldNum (ops : FieldOps) (v : Nat) : Expr :=
  let lit := mkRawNatLit v
  let inst := mkApp3 (mkConst ``Lean.Grind.Semiring.ofNat [Level.zero]) ops.α ops.sr lit
  mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) ops.α lit inst

private def rpnToExpr (ops : FieldOps) : FratRpnExpr → Expr
  | .natLit v => mkFieldNum ops v
  | .intLit z =>
    let m := mkFieldNum ops z.natAbs
    if z < 0 then mkApp ops.negH m else m
  | .ratLit num den =>
    let m := mkFieldNum ops num.natAbs
    let nE := if num < 0 then mkApp ops.negH m else m
    mkApp2 ops.divH nE (mkFieldNum ops den)
  | .add a b => mkApp2 ops.addH (rpnToExpr ops a) (rpnToExpr ops b)
  | .sub a b => mkApp2 ops.subH (rpnToExpr ops a) (rpnToExpr ops b)
  | .mul a b => mkApp2 ops.mulH (rpnToExpr ops a) (rpnToExpr ops b)
  | .div a b => mkApp2 ops.divH (rpnToExpr ops a) (rpnToExpr ops b)
  | .inv a => mkApp ops.invH (rpnToExpr ops a)
  | .neg a => mkApp ops.negH (rpnToExpr ops a)
  | .npow a e => mkApp2 ops.npowH (rpnToExpr ops a) (mkNatLit e)
  | .zpow a e => mkApp2 ops.zpowH (rpnToExpr ops a) (mkIntLit e)

private def mkPostHypTy (probE certE : Expr) : MetaM Expr := do
  let procE := mkApp (mkConst ``fieldProc) (mkRawNatLit fieldDefaultWorkBytes)
  let arrE ← mkArrayLit (mkConst ``SizedBytes) [probE, certE]
  let insE := mkApp (mkConst ``sizedInputs) arrE
  let emptyOuts ← mkArrayLit (mkApp (mkConst ``List [Level.zero]) (mkConst ``UInt8)) []
  let rcE := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit 1)
  let obsE := mkApp2 (mkConst ``NativeObs.mk) rcE emptyOuts
  mkAppM ``NativeProc.post #[procE, insE, obsE]

private def buildRpnCase (label : String) (lhs rhs : FratRpnExpr) : MetaM BenchCase := do
  let probBA := encodeFratRpnEq lhs rhs
  let probE := sizedLit probBA
  let certE := sizedLit ByteArray.empty
  let hrunTy ← mkPostHypTy probE certE
  let (goalTy, c0Decl) ←
    withLocalDecl `hrun .default hrunTy fun hrun =>
    withLocalDecl `α .implicit (mkSort Level.one) fun α => do
      let fieldTy := mkApp (mkConst ``Lean.Grind.Field [Level.zero]) α
      withLocalDecl `instF .instImplicit fieldTy fun instF => do
        let charTy ← mkAppM ``Lean.Grind.IsCharP #[α, mkNatLit 0]
        withLocalDecl `instC .instImplicit charTy fun instC => do
          let ops ← mkFieldOps α
          let eqE ← mkEq (rpnToExpr ops lhs) (rpnToExpr ops rhs)
          let gTy ← mkForallFVars #[α, instF, instC] eqE
          let c0Ty ← mkForallFVars #[hrun] gTy
          let hValE ← mkEqRefl (mkRawNatLit 1)
          let hMagE ← mkEqRefl (mkRawNatLit fratMagicRpn)
          let prfBody ← mkAppOptM ``field_rat_eq_sound
            #[some (mkRawNatLit fieldDefaultWorkBytes), some probE, some certE,
              some hValE, some hMagE, some hrun, some α, some instF, some instC]
          let c0Val ← mkLambdaFVars #[hrun, α, instF, instC] prfBody
          let decl := Declaration.thmDecl {
            name := Name.mkSimple s!"_c0_rpn_{label}"
            levelParams := [], type := c0Ty, value := c0Val
          }
          return (gTy, decl)
  return { label, mode := "RPN", probBytes := probBA.size, goalTy, c0Decl }

private def buildPqTermExpr (ops : FieldOps) (vars : Array Expr) (ts : Array PqRawTerm)
    (den : Nat) : MetaM Expr := do
  let oneE := mkFieldNum ops 1
  let rg ← synthInstance (mkApp (mkConst ``Lean.Grind.Ring [Level.zero]) ops.α)
  let intCastInst := mkApp2 (mkConst ``Lean.Grind.Ring.intCast [Level.zero]) ops.α rg
  let zeroCast := mkApp3 (mkConst ``IntCast.intCast [Level.zero]) ops.α intCastInst (mkIntLit 0)
  let intTy := mkConst ``Int
  let smulInst ← synthInstance
    (mkApp3 (mkConst ``HSMul [Level.zero, Level.zero, Level.zero]) intTy ops.α ops.α)
  let smulH := mkApp4 (mkConst ``HSMul.hSMul [Level.zero, Level.zero, Level.zero])
    intTy ops.α ops.α smulInst
  let mut sumE := zeroCast
  for idx in [0 : ts.size] do
    let t := ts[ts.size - 1 - idx]!
    let mut monE := oneE
    for sIdx in [0 : t.slots.size] do
      let (v, p) := t.slots[t.slots.size - 1 - sIdx]!
      let fE := if p == 1 then vars[v]! else mkApp2 ops.npowH vars[v]! (mkNatLit p)
      monE := mkApp2 ops.mulH fE monE
    sumE := mkApp2 ops.addH (mkApp2 smulH (mkIntLit t.coef) monE) sumE
  return mkApp2 ops.mulH sumE (mkApp ops.invH (mkFieldNum ops den))

private def buildPolyQCase (label : String) (n : Nat) : MetaM BenchCase := do
  let (lhsRaw, rhsRaw) := genPolyQTerms n
  let dL : Nat := 12
  let dR : Nat := 36
  let probBA := encodeFratPolyQEq dL
    (lhsRaw.map fun t => (encodePqMon t.slots, t.coef)) dR
    (rhsRaw.map fun t => (encodePqMon t.slots, t.coef))
  let probE := sizedLit probBA
  let certE := sizedLit ByteArray.empty
  let hrunTy ← mkPostHypTy probE certE
  let (goalTy, c0Decl) ←
    withLocalDecl `hrun .default hrunTy fun hrun =>
    withLocalDecl `α .implicit (mkSort Level.one) fun α => do
      let fieldTy := mkApp (mkConst ``Lean.Grind.Field [Level.zero]) α
      withLocalDecl `instF .instImplicit fieldTy fun instF => do
        let charTy ← mkAppM ``Lean.Grind.IsCharP #[α, mkNatLit 0]
        withLocalDecl `instC .instImplicit charTy fun instC =>
        withLocalDecl `x0 .default α fun x0 =>
        withLocalDecl `x1 .default α fun x1 =>
        withLocalDecl `x2 .default α fun x2 =>
        withLocalDecl `x3 .default α fun x3 => do
          let vars := #[x0, x1, x2, x3]
          let ops ← mkFieldOps α
          let eqE ← mkEq (← buildPqTermExpr ops vars lhsRaw dL)
            (← buildPqTermExpr ops vars rhsRaw dR)
          let gTy ← mkForallFVars #[α, instF, instC, x0, x1, x2, x3] eqE
          let c0Ty ← mkForallFVars #[hrun] gTy
          let ctxE ← mkRArrayExpr α vars 0 4 |> pure
          let hValE ← mkEqRefl (mkRawNatLit 1)
          let hMagE ← mkEqRefl (mkRawNatLit fratMagicPolyQ)
          let prfBody ← mkAppOptM ``field_polyq_ofNat_sound
            #[some (mkRawNatLit fieldDefaultWorkBytes), some probE, some certE,
              some hValE, some hMagE, some hrun, some α, some instF, some instC, some ctxE]
          let c0Val ← mkLambdaFVars #[hrun, α, instF, instC, x0, x1, x2, x3] prfBody
          let decl := Declaration.thmDecl {
            name := Name.mkSimple s!"_c0_pq_{label}"
            levelParams := [], type := c0Ty, value := c0Val
          }
          return (gTy, decl)
  return { label, mode := "PolyQ", probBytes := probBA.size, goalTy, c0Decl }

private def runKernelSuite : MetaM Unit := do
  let repEnv ← IO.getEnv "FIELD_BENCH_REPS"
  let reps := (repEnv.bind String.toNat?).getD 5
  let sizes := #[10, 25, 50, 100]
  let mut cases : Array BenchCase := #[]
  for n in sizes do
    let (l, r) := harmonicRpn n
    cases := cases.push (← buildRpnCase s!"Harmonic_{n}" l r)
  for n in sizes do
    let (l, r) := fibCfRpn n
    cases := cases.push (← buildRpnCase s!"FibCF_{n}" l r)
  for n in sizes do
    let (l, r) := highPowRpn n
    cases := cases.push (← buildRpnCase s!"HighPow_{n}" l r)
  for n in sizes do
    cases := cases.push (← buildPolyQCase s!"PolyQ_{n}" n)

  let envBase ← getEnv
  let opts ← getOptions
  for c in cases do
    let c0KerMs ← checkDeclsBestOf envBase #[c.c0Decl] reps opts
    let gm ← benchGrindGoal c.label c.goalTy reps (earlyStopMs := 1e12)
      (ringSteps? := some 1000000)
    unless gm.ok do throwError "grind failed on {c.label}: {gm.errMsg}"
    IO.println ("KER_ROW\t" ++ c.label ++ "\t" ++ c.mode ++ "\t" ++
      toString c.probBytes ++ "\t" ++ fmtF6 gm.tacMs ++ "\t" ++ fmtF6 gm.kerMs ++ "\t" ++
      toString gm.auxCount ++ "\t" ++ toString gm.dag ++ "\t" ++ toString gm.eager ++ "\t" ++
      fmtF6 c0KerMs)
    (← IO.getStdout).flush

end

set_option maxRecDepth 200000 in
run_meta runKernelSuite

end LeanQbe.Bench.GrindFieldKernel
