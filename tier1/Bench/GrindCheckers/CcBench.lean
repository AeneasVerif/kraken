/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Proc
public import LeanQbeAttest
public import LeanQbe.T.Native.Qbe3WpElab
import LeanQbe.T.FlatLemmas
import Common.MetaBench
import Common.ExecJit
import Common.BenchCases
meta import Lean
meta import LeanQbeNative
meta import LeanQbeAttest
meta import LeanQbe.T.Native.Qbe3WpElab
meta import LeanQbe.T.Examples.GrindCheckers.CC.Proc
meta import Common.MetaBench
meta import Common.ExecJit
meta import Common.BenchCases

/-!
# 4-Way Pinned Benchmark: `grind` Kernel vs `FastInterp` (`Pack64`) vs Native JIT vs C `-O3`

Benchmarks `GrindCheckers.CC` (`cc_solve_bytes`, empty `certBA`) across `EufChain_n`,
`BinLadder_n`, and `Diamond_k` using `Common.MetaBench`, `Common.ExecJit` (zero redundant
`linked_seg_cert!` or `Amd64.Targ`), and `LeanQbe.Attest.runExec`.
-/

set_option autoImplicit false

namespace CcBench

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec
open LeanQbe.T.Examples.GrindCheckers.CC

/-- Pre-proved `ccUnit.mod.opsDet = true` (`O(1)` lookup in `Qbe3WpElab` instead of re-reducing
`exprOpsDet` on every benchmark repetition). -/
@[qbe_ops_det] public theorem ccUnit_opsDet : ccUnit.mod.opsDet = true :=
  qbeUnit_opsDet_of_exprOpsDet ccUnit (by t_kernel_rfl)

meta section

open Lean Lean.Meta Common.MetaBench Common.ExecJit Common.BenchCases

private inductive BenchKind where
  | eufChain (n : Nat)
  | binLadder (n : Nat)
  | diamond (k : Nat)

private def buildGoalTy (kind : BenchKind) : MetaM Expr := do
  let type0 := mkSort (.succ .zero)
  match kind with
  | .eufChain n =>
    let mut specs : Array (Name × (Array Expr → MetaM Expr)) := #[(`α, fun _ => pure type0)]
    for i in [0:n] do
      specs := specs.push (Name.mkSimple s!"x{i}", fun fvs => pure fvs[0]!)
    for i in [0:n - 1] do
      specs := specs.push (Name.mkSimple s!"h{i}", fun fvs => mkEq fvs[1 + i]! fvs[2 + i]!)
    withFlatDecls specs fun fvs => mkEq fvs[1]! fvs[n]!
  | .binLadder n =>
    withFlatDecls #[
      (`α, fun _ => pure type0),
      (`f, fun fvs => pure (mkForall `_ .default fvs[0]! (mkForall `_ .default fvs[0]! fvs[0]!))),
      (`x0, fun fvs => pure fvs[0]!),
      (`y0, fun fvs => pure fvs[0]!),
      (`b, fun fvs => pure fvs[0]!),
      (`h0, fun fvs => mkEq fvs[2]! fvs[3]!)
    ] fun fvs => do
      let fE := fvs[1]!
      let mut l := fvs[2]!
      let mut r := fvs[3]!
      let bE := fvs[4]!
      for _ in [0:n] do
        l := mkApp2 fE l bE
        r := mkApp2 fE r bE
      mkEq l r
  | .diamond k =>
    let mut specs : Array (Name × (Array Expr → MetaM Expr)) := #[
      (`α, fun _ => pure type0),
      (`β, fun _ => pure type0),
      (`h, fun fvs => pure (mkForall `_ .default fvs[0]! fvs[1]!)),
      (`f, fun fvs => pure (mkForall `_ .default fvs[1]! (mkForall `_ .default fvs[0]! fvs[0]!))),
      (`g, fun fvs => pure (mkForall `_ .default fvs[0]! (mkForall `_ .default fvs[0]! fvs[0]!))),
      (`a0, fun fvs => pure fvs[0]!),
      (`b0, fun fvs => pure fvs[0]!),
      (`c0, fun fvs => pure fvs[0]!),
      (`d0, fun fvs => pure fvs[0]!)
    ]
    for i in [0:k + 1] do
      specs := specs.push (Name.mkSimple s!"l{i}", fun fvs => pure fvs[0]!)
      specs := specs.push (Name.mkSimple s!"r{i}", fun fvs => pure fvs[0]!)
    for i in [0:k] do
      specs := specs.push (Name.mkSimple s!"u{i}", fun fvs => pure fvs[1]!)
      specs := specs.push (Name.mkSimple s!"v{i}", fun fvs => pure fvs[1]!)
      specs := specs.push (Name.mkSimple s!"m{i}", fun fvs => pure fvs[0]!)
      specs := specs.push (Name.mkSimple s!"n{i}", fun fvs => pure fvs[0]!)
    let lIdx (i : Nat) := 9 + 2 * i
    let rIdx (i : Nat) := 9 + 2 * i + 1
    let uvmnBase := 9 + 2 * (k + 1)
    let uIdx (i : Nat) := uvmnBase + 4 * i
    let vIdx (i : Nat) := uvmnBase + 4 * i + 1
    let mIdx (i : Nat) := uvmnBase + 4 * i + 2
    let nIdx (i : Nat) := uvmnBase + 4 * i + 3
    specs := specs.push (`ha, fun fvs => mkEq fvs[5]! fvs[6]!)
    specs := specs.push (`hc, fun fvs => mkEq fvs[7]! fvs[8]!)
    specs := specs.push (`eL0, fun fvs => mkEq fvs[lIdx 0]! fvs[5]!)
    specs := specs.push (`eR0, fun fvs => mkEq fvs[rIdx 0]! fvs[6]!)
    for i in [0:k] do
      specs := specs.push (Name.mkSimple s!"eu{i}",
        fun fvs => mkEq fvs[uIdx i]! (mkApp fvs[2]! fvs[lIdx i]!))
      specs := specs.push (Name.mkSimple s!"ev{i}",
        fun fvs => mkEq fvs[vIdx i]! (mkApp fvs[2]! fvs[rIdx i]!))
      specs := specs.push (Name.mkSimple s!"em{i}",
        fun fvs => mkEq fvs[mIdx i]! (mkApp2 fvs[3]! fvs[uIdx i]! fvs[7]!))
      specs := specs.push (Name.mkSimple s!"en{i}",
        fun fvs => mkEq fvs[nIdx i]! (mkApp2 fvs[3]! fvs[vIdx i]! fvs[8]!))
      specs := specs.push (Name.mkSimple s!"el{i}",
        fun fvs => mkEq fvs[lIdx (i + 1)]! (mkApp2 fvs[4]! fvs[mIdx i]! fvs[nIdx i]!))
      specs := specs.push (Name.mkSimple s!"er{i}",
        fun fvs => mkEq fvs[rIdx (i + 1)]! (mkApp2 fvs[4]! fvs[nIdx i]! fvs[mIdx i]!))
    withFlatDecls specs fun fvs => mkEq fvs[lIdx k]! fvs[rIdx k]!

private def buildEufChainBA (n : Nat) : ByteArray := Id.run do
  let mut nodes : Array CcNode := #[]
  for i in [0:n] do nodes := nodes.push (CcNode.atom (UInt32.ofNat i))
  let mut eqs : Array (UInt32 × UInt32) := #[]
  for i in [0:n - 1] do eqs := eqs.push (UInt32.ofNat i, UInt32.ofNat (i + 1))
  encodeCcEqProbBA nodes eqs 0 (UInt32.ofNat (n - 1))

private def buildBinLadderBA (n : Nat) : ByteArray := Id.run do
  let mut nodes : Array CcNode := #[CcNode.atom 0, CcNode.atom 1, CcNode.atom 2]
  let mut l : UInt32 := 0
  let mut r : UInt32 := 1
  for _ in [0:n] do
    let l' := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app2 0 l 2)
    let r' := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app2 0 r 2)
    l := l'; r := r'
  encodeCcEqProbBA nodes #[(0, 1)] l r

private def buildDiamondBA (k : Nat) : ByteArray := Id.run do
  let nAtoms := 6 * k + 6
  let mut nodes : Array CcNode := #[]
  for a in [0:nAtoms] do nodes := nodes.push (CcNode.atom (UInt32.ofNat a))
  let aIdx := 0; let bIdx := 1; let cIdx := 2; let dIdx := 3
  let lIdx (i : Nat) := 4 + 2 * i
  let rIdx (i : Nat) := 5 + 2 * i
  let baseB := 2 * k + 6
  let uIdx (i : Nat) := baseB + 4 * i
  let vIdx (i : Nat) := baseB + 4 * i + 1
  let mIdx (i : Nat) := baseB + 4 * i + 2
  let nIdx (i : Nat) := baseB + 4 * i + 3
  let mut eqs : Array (UInt32 × UInt32) := #[
    (UInt32.ofNat aIdx, UInt32.ofNat bIdx),
    (UInt32.ofNat cIdx, UInt32.ofNat dIdx),
    (UInt32.ofNat (lIdx 0), UInt32.ofNat aIdx),
    (UInt32.ofNat (rIdx 0), UInt32.ofNat bIdx)
  ]
  for i in [0:k] do
    let ndU := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app1 0 (UInt32.ofNat (lIdx i)))
    let ndV := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app1 0 (UInt32.ofNat (rIdx i)))
    let ndM := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app2 1 (UInt32.ofNat (uIdx i)) (UInt32.ofNat cIdx))
    let ndN := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app2 1 (UInt32.ofNat (vIdx i)) (UInt32.ofNat dIdx))
    let ndL := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app2 2 (UInt32.ofNat (mIdx i)) (UInt32.ofNat (nIdx i)))
    let ndR := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app2 2 (UInt32.ofNat (nIdx i)) (UInt32.ofNat (mIdx i)))
    eqs := eqs.push (UInt32.ofNat (uIdx i), ndU)
    eqs := eqs.push (UInt32.ofNat (vIdx i), ndV)
    eqs := eqs.push (UInt32.ofNat (mIdx i), ndM)
    eqs := eqs.push (UInt32.ofNat (nIdx i), ndN)
    eqs := eqs.push (UInt32.ofNat (lIdx (i + 1)), ndL)
    eqs := eqs.push (UInt32.ofNat (rIdx (i + 1)), ndR)
  encodeCcEqProbBA nodes eqs (UInt32.ofNat (lIdx k)) (UInt32.ofNat (rIdx k))

private def mkOptSigmaRightChain (SortsE : Expr)
    (hyps : Array (Expr × Nat)) : MetaM (Expr × Expr) := do
  if hyps.isEmpty then throwError "empty hyps"
  let lastIdx := hyps.size - 1
  let (hLast, sLast) := hyps[lastIdx]!
  let eqTyL ← inferType hLast
  let some (_, lhsL, rhsL) := eqTyL.eq?
    | throwError "expected equality hyp at {lastIdx}"
  let mut curPrf := mkApp5 (mkConst ``eq_to_optSigma [.zero])
    SortsE (mkRawNatLit sLast) lhsL rhsL hLast
  let mut curTy ← inferType curPrf
  for rev in [1:hyps.size] do
    let idx := lastIdx - rev
    let (hi, si) := hyps[idx]!
    let eqTy ← inferType hi
    let some (_, lhs, rhs) := eqTy.eq?
      | throwError "expected equality hyp at {idx}"
    let prf := mkApp5 (mkConst ``eq_to_optSigma [.zero]) SortsE (mkRawNatLit si) lhs rhs hi
    let ty ← inferType prf
    curPrf := mkApp4 (mkConst ``And.intro) ty curTy prf curPrf
    curTy := mkApp2 (mkConst ``And) ty curTy
  return (curTy, curPrf)

private def benchC0AndAttest (label : String) (kind : BenchKind) (goalTy : Expr)
    (jitProg : CompiledProgram) (probPath certPath : String) (workLen : Nat) :
    MetaM C0ProofMeas := do
  let mut bestEnc := 1e18
  let mut probBA := ByteArray.empty
  let certBA := ByteArray.empty
  let mut probE := mkConst ``True
  let mut certE := mkConst ``True
  for _ in [0:5] do
    let e0 ← IO.monoNanosNow
    probBA := match kind with
      | .eufChain n => buildEufChainBA n
      | .binLadder n => buildBinLadderBA n
      | .diamond k => buildDiamondBA k
    probE := sizedLit probBA
    certE := sizedLit certBA
    let e1 ← IO.monoNanosNow
    let ems := (e1 - e0).toFloat / 1e6
    if ems < bestEnc then bestEnc := ems

  IO.FS.writeBinFile probPath probBA
  IO.FS.writeBinFile certPath certBA

  let bestJit ← measureProgBestMs jitProg "cc_solve_bytes" (ccAbi workLen) #[probBA, certBA] 5 100 1

  let envBefore ← getEnv
  let workLenE := mkRawNatLit workLen
  let procE := mkApp (mkConst ``ccProc) workLenE
  let (attRes, hPost) ← LeanQbe.Attest.runExec procE #[probBA, certBA]
    { policy := some .interpOnly }
  unless attRes.rc == 1 do
    throwError "{label}: runExec returned rc={attRes.rc}"
  let envWithObs ← getEnv

  let natTy := mkConst ``Nat
  let type0 := mkSort (.succ .zero)
  let prfVal ← forallTelescopeFlat goalTy fun xs targetTy => do
    let some (_, lhsGoalE, rhsGoalE) := targetTy.eq?
      | throwError "{label}: expected Eq goal, got {targetTy}"
    let (sortsE, atomPairs, funEntries, hypPairs) ← match kind with
      | .eufChain n => do
        let αE := xs[0]!
        let sortsE := mkLambda `_ .default natTy αE
        let atoms := (xs.extract 1 (1 + n)).map fun x => (x, 0)
        let hyps := (xs.extract (1 + n) xs.size).map fun h => (h, 0)
        pure (sortsE, atoms, #[], hyps)
      | .binLadder _n => do
        let αE := xs[0]!; let fE := xs[1]!; let x0E := xs[2]!
        let sortsE := mkLambda `_ .default natTy αE
        let atoms := #[(xs[2]!, 0), (xs[3]!, 0), (xs[4]!, 0)]
        let dummyFn1 := mkLambda `_ .default αE x0E
        let feF := mkApp6 (mkConst ``FunEntry.mk [.zero])
          sortsE (mkRawNatLit 0) (mkRawNatLit 0) (mkRawNatLit 0) dummyFn1 fE
        pure (sortsE, atoms, #[feF], #[(xs[5]!, 0)])
      | .diamond k => do
        let αE := xs[0]!; let βE := xs[1]!
        let hE := xs[2]!; let fE := xs[3]!; let gE := xs[4]!; let a0E := xs[5]!
        let motive := mkLambda `_ .default natTy type0
        let tailβ := mkLambda `_ .default natTy βE
        let sortsE := mkLambda `s .default natTy
          (mkApp4 (mkConst ``Nat.casesOn [.succ (.succ .zero)]) motive (mkBVar 0) αE tailβ)
        let nAtoms := 6 * k + 6
        let mut atomSorts : Array (Expr × Nat) := #[]
        for idx in [0:nAtoms] do
          let sId := if idx < 2 * k + 6 then 0
            else if (idx - (2 * k + 6)) % 4 < 2 then 1 else 0
          atomSorts := atomSorts.push (xs[5 + idx]!, sId)
        let dummyFn2h := mkLambda `x .default αE (mkLambda `_ .default αE (mkApp hE (mkBVar 1)))
        let feH := mkApp6 (mkConst ``FunEntry.mk [.zero])
          sortsE (mkRawNatLit 0) (mkRawNatLit 0) (mkRawNatLit 1) hE dummyFn2h
        let dummyFn1α := mkLambda `_ .default αE a0E
        let dummyFn1β := mkLambda `_ .default βE a0E
        let feF := mkApp6 (mkConst ``FunEntry.mk [.zero])
          sortsE (mkRawNatLit 1) (mkRawNatLit 0) (mkRawNatLit 0) dummyFn1β fE
        let feG := mkApp6 (mkConst ``FunEntry.mk [.zero])
          sortsE (mkRawNatLit 0) (mkRawNatLit 0) (mkRawNatLit 0) dummyFn1α gE
        let rawHyps := xs.extract (5 + nAtoms) xs.size
        let mut hypSorts : Array (Expr × Nat) := #[]
        for j in [0:rawHyps.size] do
          let sId := if j < 4 then 0 else if (j - 4) % 6 < 2 then 1 else 0
          hypSorts := hypSorts.push (rawHyps[j]!, sId)
        pure (sortsE, atomSorts, #[feH, feF, feG], hypSorts)

    let sigTy := mkApp2 (mkConst ``Sigma [.zero, .zero]) natTy sortsE
    let atomsArr ← if h : 0 < atomPairs.size then
      (RArray.ofArray atomPairs h).toExpr sigTy fun (xE, sId) =>
        mkApp4 (mkConst ``Sigma.mk [.zero, .zero]) natTy sortsE (mkRawNatLit sId) xE
    else throwError "{label}: empty atom array"
    let feTy := mkApp (mkConst ``FunEntry [.zero]) sortsE
    let dummyEntry : Expr :=
      let αDummy := mkApp sortsE (mkRawNatLit 0)
      let fn1D := mkLambda `x .default αDummy (mkBVar 0)
      let fn2D := mkLambda `x .default αDummy (mkLambda `y .default αDummy (mkBVar 1))
      mkApp6 (mkConst ``FunEntry.mk [.zero])
        sortsE (mkRawNatLit 0) (mkRawNatLit 0) (mkRawNatLit 0) fn1D fn2D
    let funsNonEmpty := if funEntries.isEmpty then #[dummyEntry] else funEntries
    let funsArr ← if h : 0 < funsNonEmpty.size then
      (RArray.ofArray funsNonEmpty h).toExpr feTy id
    else throwError "{label}: unreachable"
    let ctxE := mkApp3 (mkConst ``LeanQbe.T.Examples.GrindCheckers.CC.Context.mk [.zero])
      sortsE atomsArr funsArr
    let hndE ← mkEqRefl (mkRawNatLit 0)
    let (hhypsTy, hhypsE) ← mkOptSigmaRightChain sortsE hypPairs
    let zeroLit := mkRawNatLit 0
    let sigLhs := mkApp4 (mkConst ``Sigma.mk [.zero, .zero]) natTy sortsE zeroLit lhsGoalE
    let sigRhs := mkApp4 (mkConst ``Sigma.mk [.zero, .zero]) natTy sortsE zeroLit rhsGoalE
    let hlE ← mkEqRefl (mkApp2 (mkConst ``Option.some [.zero]) sigTy sigLhs)
    let hrE ← mkEqRefl (mkApp2 (mkConst ``Option.some [.zero]) sigTy sigRhs)
    let hlTy ← inferType hlE
    let hrTy ← inferType hrE
    let hconjPrf := mkApp4 (mkConst ``And.intro) hlTy (mkApp2 (mkConst ``And) hrTy hhypsTy)
      hlE (mkApp4 (mkConst ``And.intro) hrTy hhypsTy hrE hhypsE)
    let body := mkAppN (mkConst ``cc_eq_typed_shared_sound [.zero])
      #[sortsE, workLenE, probE, certE, hPost, ctxE, hndE,
        zeroLit, lhsGoalE, rhsGoalE, hconjPrf]
    mkLambdaFVars xs body

  let thmName := Name.mkSimple s!"_c0_cc_{label}"
  let decl := Declaration.thmDecl {
    name := thmName, levelParams := [], type := goalTy, value := prfVal
  }
  addDecl decl
  auditAttestedObsAxioms label thmName

  let bestKer ← checkDeclsBestOf envWithObs #[decl] 5 (← getOptions)
  setEnv envBefore
  return { encMs := bestEnc, jitMs := bestJit, kerMs := bestKer, dag := dagSize prfVal }

private def runBenchBatch (cases : Array (String × BenchKind × Nat))
    (printHeader : Bool := false) : MetaM Unit := do
  let fiBin? ← IO.getEnv "CC_FI_BENCH_BIN"
  let cBin? ← IO.getEnv "CC_BENCH_C_BIN"
  let tmpDir := (← IO.getEnv "CC_BENCH_TMP").getD "/tmp"

  let (ccImg, _, _, jitProg) ← loadX64ModuleProgram ccUnit.mod "cc_solve_bytes"
  if printHeader then
    print4WaySetupHeader "cc" fiBin? "compile + W^X Code.load"
      ccImg.text.size (jitProg.initNs.toFloat / 1e6)

  for (label, kind, workLen) in cases do
    let goalTy ← Lean.withCurrHeartbeats (buildGoalTy kind)
    let gm ← Lean.withCurrHeartbeats (benchGrindGoal label goalTy)
    let probPath := s!"{tmpDir}/{label}.prob.bin"
    let certPath := s!"{tmpDir}/{label}.cert.bin"
    let cm ← Lean.withCurrHeartbeats
      (benchC0AndAttest label kind goalTy jitProg probPath certPath workLen)
    runAndPrint4WayRow "cc" label gm cm fiBin? cBin? probPath certPath workLen

#eval runBenchBatch #[
  ("EufChain_50",   .eufChain 50,   ccMinWorkBytes 50),
  ("EufChain_100",  .eufChain 100,  ccMinWorkBytes 100),
  ("EufChain_250",  .eufChain 250,  ccMinWorkBytes 250),
  ("EufChain_500",  .eufChain 500,  ccMinWorkBytes 500)
] true

#eval runBenchBatch #[
  ("BinLadder_50",  .binLadder 50,  ccMinWorkBytes 103),
  ("BinLadder_100", .binLadder 100, ccMinWorkBytes 203),
  ("BinLadder_250", .binLadder 250, ccMinWorkBytes 503),
  ("BinLadder_500", .binLadder 500, ccMinWorkBytes 1003)
]

#eval runBenchBatch #[("Diamond_5",  .diamond 5,  ccMinWorkBytes (12 * 5 + 6))]
#eval runBenchBatch #[("Diamond_10", .diamond 10, ccMinWorkBytes (12 * 10 + 6))]
#eval runBenchBatch #[("Diamond_25", .diamond 25, ccMinWorkBytes (12 * 25 + 6))]
#eval runBenchBatch #[("Diamond_50", .diamond 50, ccMinWorkBytes (12 * 50 + 6))]

end

end CcBench
