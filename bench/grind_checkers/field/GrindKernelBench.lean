/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.GrindCheckers.Field.Proc
meta import Lean
meta import LeanQbe.T.Examples.GrindCheckers.Field.Proc

/-!
# `grind` Tactic & Pure C++ Kernel Benchmark Driver (`GrindKernelBench`)

Executed via `lean GrindKernelBench.lean` on the pinned benchmark core. Measures best-of-R
wall-clock times on all 16 `GrindCheckers.Field` instances:
1. `grind` tactic proof search + proof-term construction (`t_grind_tac`),
2. Pure C++ kernel verification (`Environment.addDeclCore`) of `grind`'s generated proof + aux
   lemmas (`t_grind_kernel`), alongside aux count, DAG AST nodes, and `eagerReduce` count,
3. Pure C++ kernel verification (`Environment.addDeclCore`) of the C0 `denoteRpnLhsK` /
   `denotePolyQLhsK` soundness theorem (`field_rat_eq_sound` / `field_polyq_eq_sound`) proving
   the exact same `goalTy` (`t_c0_kernel`).
-/

set_option autoImplicit false

namespace LeanQbe.Bench.GrindFieldKernel

meta section

open Lean Meta Elab Tactic
open LeanQbe.T.Native
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire

private partial def measureExpr (e : Expr) : Nat × Nat × Nat := Id.run do
  let rec go (x : Expr)
      (st : Std.HashSet Expr × Nat × Nat × Nat) :
      Std.HashSet Expr × Nat × Nat × Nat :=
    if st.1.contains x then st
    else
      let (vis, dag, eag, rfls) := st
      let vis := vis.insert x
      let dag := dag + 1
      match x with
      | .const n _ =>
        if n == ``eagerReduce then (vis, dag, eag + 1, rfls)
        else if n == ``Eq.refl then (vis, dag, eag, rfls + 1)
        else (vis, dag, eag, rfls)
      | .app f a => go a (go f (vis, dag, eag, rfls))
      | .lam _ t b _ => go b (go t (vis, dag, eag, rfls))
      | .forallE _ t b _ => go b (go t (vis, dag, eag, rfls))
      | .letE _ t v b _ => go b (go v (go t (vis, dag, eag, rfls)))
      | .mdata _ b => go b (vis, dag, eag, rfls)
      | .proj _ _ b => go b (vis, dag, eag, rfls)
      | _ => (vis, dag, eag, rfls)
  let (_, dag, eag, rfls) := go e ({}, 0, 0, 0)
  (dag, eag, rfls)

private partial def collectNewConsts (envBefore envAfter : Environment) (e : Expr) :
    Array Name := Id.run do
  let rec visit (x : Expr)
      (st : Std.HashSet Expr × Std.HashSet Name × Array Name) :
      Std.HashSet Expr × Std.HashSet Name × Array Name :=
    if st.1.contains x then st
    else
      let st := (st.1.insert x, st.2.1, st.2.2)
      match x with
      | .const n _ =>
        if !envBefore.contains n && !st.2.1.contains n then
          let st := (st.1, st.2.1.insert n, st.2.2)
          match envAfter.find? n with
          | some ci =>
            let st := visit ci.type st
            let st := match ci.value? (allowOpaque := true) with
              | some v => visit v st
              | none => st
            (st.1, st.2.1, st.2.2.push n)
          | none => st
        else st
      | .app f a => visit a (visit f st)
      | .lam _ t b _ => visit b (visit t st)
      | .forallE _ t b _ => visit b (visit t st)
      | .letE _ t v b _ => visit b (visit v (visit t st))
      | .mdata _ b => visit b st
      | .proj _ _ b => visit b st
      | _ => st
  let (_, _, ord) := visit e ({}, {}, #[])
  ord

private def timeKernelDeclsBestOf (envBase : Environment) (opts : Options)
    (decls : Array Declaration) (reps : Nat) : IO (Except String Float) := do
  let mut bestNs : Nat := 10 ^ 18
  for _ in [0 : max 1 reps] do
    let t0 ← IO.monoNanosNow
    let mut cur := envBase
    let mut errOpt : Option String := none
    for d in decls do
      match cur.addDeclCore 0 0 d none with
      | .ok e' => cur := e'
      | .error err =>
        errOpt := some (← (err.toMessageData opts).toString)
        break
    let t1 ← IO.monoNanosNow
    if let some msg := errOpt then
      return .error msg
    let dt := t1 - t0
    if dt < bestNs then bestNs := dt
  return .ok (Float.ofNat bestNs / 1e6)

private structure BenchCase where
  label : String
  mode : String
  probBytes : Nat
  goalTy : Expr
  c0Decl : Declaration

private def fibPair : Nat → Nat × Nat
  | 0 => (1, 1)
  | k + 1 =>
    let (a, b) := fibPair k
    (b, a + b)

private def harmonicRpn (n : Nat) : FratRpnExpr × FratRpnExpr := Id.run do
  let one := FratRpnExpr.natLit 1
  let mut sum1 : FratRpnExpr := .div one (.natLit 1)
  for k in [2 : n + 1] do
    sum1 := .add sum1 (.div one (.natLit k))
  let mut sum2 : FratRpnExpr := .div one (.natLit 2)
  for k in [2 : n + 1] do
    sum2 := .add sum2 (.div one (.natLit (k + 1)))
  return (.sub sum1 sum2, .sub one (.div one (.natLit (n + 1))))

private def fibCfRpn (n : Nat) : FratRpnExpr × FratRpnExpr := Id.run do
  let one := FratRpnExpr.natLit 1
  let mut cf : FratRpnExpr := one
  for _ in [0 : n] do
    cf := .add (.inv cf) one
  let (fn1, fn2) := fibPair n
  return (cf, .div (.natLit fn2) (.natLit fn1))

private def highPowRpn (n : Nat) : FratRpnExpr × FratRpnExpr := Id.run do
  let a := FratRpnExpr.div (.natLit 3) (.natLit 2)
  let b := FratRpnExpr.div (.natLit 2) (.natLit 3)
  let term (k : Nat) : FratRpnExpr := .mul (.npow a k) (.npow b k)
  let mut sum := term 1
  for k in [2 : n + 1] do
    sum := .add sum (term k)
  return (sum, .natLit n)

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

private def mkSizedLit (ba : ByteArray) : Expr :=
  let sb := SizedBytes.ofByteArray ba
  mkApp2 (mkConst ``SizedBytes.mk) (mkRawNatLit sb.len) (mkRawNatLit sb.n)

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
  let probE := mkSizedLit probBA
  let certE := mkSizedLit ByteArray.empty
  let hrunTy ← mkPostHypTy probE certE
  let (goalTy, c0Decl) ←
    withLocalDecl `hrun .default hrunTy fun hrun =>
    withLocalDecl `α .implicit (mkSort Level.one) fun α => do
      let fieldTy := mkApp (mkConst ``Lean.Grind.Field [Level.zero]) α
      withLocalDecl `instF .instImplicit fieldTy fun instF => do
        let charTy ← mkAppM ``Lean.Grind.IsCharP #[α, mkNatLit 0]
        withLocalDecl `instC .instImplicit charTy fun instC => do
          let ops ← mkFieldOps α
          let lhsE := rpnToExpr ops lhs
          let rhsE := rpnToExpr ops rhs
          let eqE ← mkEq lhsE rhsE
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
            levelParams := []
            type := c0Ty
            value := c0Val
          }
          return (gTy, decl)
  return { label, mode := "RPN", probBytes := probBA.size, goalTy, c0Decl }

private structure PqRawTerm where
  slots : Array (Nat × Nat)
  coef : Int
  deriving Inhabited

private def genPolyQTerms (n : Nat) : Array PqRawTerm × Array PqRawTerm := Id.run do
  let mut lhs : Array PqRawTerm := #[]
  let mut base : Array (Array (Nat × Nat) × Int) := #[]
  for i in [0 : n] do
    let v0 := i % 4
    let p0 := 1 + (i % 5)
    let v1 := (i + 1) % 4
    let p1 := 1 + ((i / 4) % 5)
    let v2 := (i + 2) % 4
    let p2 := 1 + ((i / 20) % 5)
    let slots := #[(v0, p0), (v1, p1), (v2, p2)]
    let c1 : Int := Int.ofNat (2 + (i % 7))
    let c2 : Int := if i % 2 == 0 then Int.ofNat (1 + (i % 5)) else -Int.ofNat (1 + (i % 3))
    lhs := (lhs.push { slots, coef := c1 }).push { slots, coef := c2 }
    base := base.push (slots, 3 * (c1 + c2))
  let mut rhs : Array PqRawTerm := #[]
  for j in [0 : n] do
    let (slots, c) := base[n - 1 - j]!
    rhs := rhs.push { slots, coef := c }
  return (lhs, rhs)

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
    let termE := mkApp2 smulH (mkIntLit t.coef) monE
    sumE := mkApp2 ops.addH termE sumE
  let denE := mkFieldNum ops den
  let invDen := mkApp ops.invH denE
  return mkApp2 ops.mulH sumE invDen

private def buildPolyQCase (label : String) (n : Nat) : MetaM BenchCase := do
  let (lhsRaw, rhsRaw) := genPolyQTerms n
  let dL : Nat := 12
  let dR : Nat := 36
  let lhsEnc := lhsRaw.map fun t => (encodePqMon t.slots, t.coef)
  let rhsEnc := rhsRaw.map fun t => (encodePqMon t.slots, t.coef)
  let probBA := encodeFratPolyQEq dL lhsEnc dR rhsEnc
  let probE := mkSizedLit probBA
  let certE := mkSizedLit ByteArray.empty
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
          let lhsE ← buildPqTermExpr ops vars lhsRaw dL
          let rhsE ← buildPqTermExpr ops vars rhsRaw dR
          let eqE ← mkEq lhsE rhsE
          let gTy ← mkForallFVars #[α, instF, instC, x0, x1, x2, x3] eqE
          let c0Ty ← mkForallFVars #[hrun] gTy
          let ctxR : Lean.RArray Expr :=
            .branch 2 (.branch 1 (.leaf x0) (.leaf x1)) (.branch 3 (.leaf x2) (.leaf x3))
          let ctxE ← ctxR.toExpr α id
          let hValE ← mkEqRefl (mkRawNatLit 1)
          let hMagE ← mkEqRefl (mkRawNatLit fratMagicPolyQ)
          let prfBody ← mkAppOptM ``field_polyq_ofNat_sound
            #[some (mkRawNatLit fieldDefaultWorkBytes), some probE, some certE,
              some hValE, some hMagE, some hrun, some α, some instF, some instC, some ctxE]
          let c0Val ← mkLambdaFVars #[hrun, α, instF, instC, x0, x1, x2, x3] prfBody
          let decl := Declaration.thmDecl {
            name := Name.mkSimple s!"_c0_pq_{label}"
            levelParams := []
            type := c0Ty
            value := c0Val
          }
          return (gTy, decl)
  return { label, mode := "PolyQ", probBytes := probBA.size, goalTy, c0Decl }

private def benchGrindOn (case : BenchCase) (reps : Nat) :
    MetaM (Float × Float × Nat × Nat × Nat) := do
  let envBefore ← getEnv
  let opts ← getOptions
  let mut bestTacNs : Nat := 10 ^ 18
  let mut finalEnv := envBefore
  let mut finalPf : Expr := default
  for r in [0 : max 1 reps] do
    setEnv envBefore
    let t0 ← IO.monoNanosNow
    let mvar ← mkFreshExprMVar case.goalTy
    let stx ← `(tactic| grind (ringSteps := 1000000))
    let (goals, _) ← withCurrHeartbeats <| Elab.runTactic mvar.mvarId! stx
    unless goals.isEmpty do
      throwError "grind failed on {case.label}: {goals.length} unsolved goals"
    let pf ← instantiateMVars mvar
    let t1 ← IO.monoNanosNow
    let dt := t1 - t0
    if dt < bestTacNs then bestTacNs := dt
    if r == 0 then
      finalEnv ← getEnv
      finalPf := pf
  setEnv envBefore
  let newConsts := collectNewConsts envBefore finalEnv finalPf
  let (d0, e0, _) := measureExpr finalPf
  let mut totDag := d0
  let mut totEager := e0
  let mut decls : Array Declaration := #[]
  for nm in newConsts do
    if let some ci := finalEnv.find? nm then
      if let some v := ci.value? (allowOpaque := true) then
        let (dn, en, _) := measureExpr v
        totDag := totDag + dn
        totEager := totEager + en
        decls := decls.push (.thmDecl {
          name := nm, levelParams := ci.levelParams, type := ci.type, value := v
        })
  decls := decls.push (.thmDecl {
    name := Name.mkSimple s!"_grind_{case.label}"
    levelParams := [], type := case.goalTy, value := finalPf
  })
  match ← timeKernelDeclsBestOf envBefore opts decls reps with
  | .error msg => throwError "grind kernel check failed on {case.label}: {msg}"
  | .ok kerMs =>
    return (Float.ofNat bestTacNs / 1e6, kerMs, newConsts.size, totDag, totEager)

private def fmtF6 (x : Float) : String :=
  let scaled := (x * 1000000.0 + 0.5).toUInt64.toNat
  let whole := scaled / 1000000
  let frac := scaled % 1000000
  let pad :=
    if frac < 10 then s!"00000{frac}"
    else if frac < 100 then s!"0000{frac}"
    else if frac < 1000 then s!"000{frac}"
    else if frac < 10000 then s!"00{frac}"
    else if frac < 100000 then s!"0{frac}"
    else s!"{frac}"
  s!"{whole}.{pad}"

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
    let c0KerMs ← match ← timeKernelDeclsBestOf envBase opts #[c.c0Decl] reps with
      | .ok ms => pure ms
      | .error msg => throwError "C0 kernel denotation failed on {c.label}: {msg}"
    let (gTacMs, gKerMs, auxCnt, dagCnt, eagCnt) ← benchGrindOn c reps
    IO.println ("KER_ROW\t" ++ c.label ++ "\t" ++ c.mode ++ "\t" ++
      toString c.probBytes ++ "\t" ++ fmtF6 gTacMs ++ "\t" ++ fmtF6 gKerMs ++ "\t" ++
      toString auxCnt ++ "\t" ++ toString dagCnt ++ "\t" ++ toString eagCnt ++ "\t" ++
      fmtF6 c0KerMs)
    (← IO.getStdout).flush

end

set_option maxRecDepth 200000 in
run_meta runKernelSuite

end LeanQbe.Bench.GrindFieldKernel
