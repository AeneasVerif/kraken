/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.GrindCheckersACX64
public import LeanQbeAttest
public import LeanQbe.T.Native.Qbe3WpElab
import LeanQbe.T.FlatLemmas
import Common.MetaBench
import Common.ExecJit
import Common.BenchCases
import LeanQbe.T.Examples.GrindCheckers.BenchHarness
meta import Lean
meta import LeanQbeNative
meta import LeanQbeAttest
meta import LeanQbe.T.Native.Qbe3WpElab
meta import LeanQbeTest.T.GrindCheckersACX64
meta import Common.MetaBench
meta import Common.ExecJit
meta import Common.BenchCases
meta import LeanQbe.T.Examples.GrindCheckers.BenchHarness

/-!
# 4-Way Pinned Benchmark: `grind` Kernel vs `FastInterp` (`Pack64`) vs Native JIT vs C `-O3`

Benchmarks `GrindCheckers.AC` (`ac_check_bytes`) across scaling `ACNorm_n` (`n = 10..250`) and
`ACChain` workloads using shared `Common.MetaBench` and `Common.ExecJit`.
-/

set_option autoImplicit false

namespace AcBench

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec
open LeanQbe.T.Examples.GrindCheckers.AC
open LeanQbeTest.T.GrindCheckersACX64

/-- Pre-proved `acUnit.mod.opsDet = true` (`O(1)` lookup in `Qbe3WpElab` instead of re-reducing
`exprOpsDet` on every benchmark repetition). -/
@[qbe_ops_det] public theorem acUnit_opsDet : acUnit.mod.opsDet = true :=
  qbeUnit_opsDet_of_exprOpsDet acUnit (by t_kernel_rfl)

/-- Mode 1 specialization of `ac_chain_sound` for `Std.Associative` + `Std.Commutative`
(`flags = 1`), keeping the attested proof term compact (`O(1)` overhead). -/
public theorem ac_chain_ac_sound {α : Type} {workLen : Nat} {prob cert : SizedBytes}
    (h : (acProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Lean.Grind.AC.Context α) [instA : Std.Associative ctx.op]
    [instC : Std.Commutative ctx.op]
    (hflags : probFlagsK prob.n = 1)
    (hhyps : hypsHoldK ctx prob.n) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n :=
  ac_chain_sound h ctx
    (by rw [hflags]; exact ⟨instA, fun _ => instC,
      fun hf => absurd hf (by decide), fun hf => absurd hf (by decide)⟩)
    hhyps

meta section

open Lean Lean.Meta Common.MetaBench Common.ExecJit Common.BenchCases
open LeanQbe.T.Examples.GrindCheckers (genACGoal)

private def genACChainGoalStr (n : Nat) : String := Id.run do
  let mut binders :=
    "(α : Type) (op : α → α → α) [Std.Associative op] [Std.Commutative op] (z : α) "
  for i in [0:n + 1] do binders := binders ++ s!"(x{i} : α) "
  let mut hStr := ""
  for i in [0:n] do hStr := hStr ++ s!"(h{i} : op x{i} z = op z x{i + 1}) "
  s!"∀ {binders} {hStr}, op (op x0 z) z = op z (op x{n} z)"

private def buildNormExprs (n : Nat) : Lean.Grind.AC.Expr × Lean.Grind.AC.Expr := Id.run do
  let mut fwd : Lean.Grind.AC.Expr := .var 0
  let mut rev : Lean.Grind.AC.Expr := .var (n - 1)
  for i in [1:n] do
    fwd := .op fwd (.var i)
    rev := .op (.var (n - 1 - i)) rev
  return (fwd, rev)

private def genACChainWideGoalStr (nSteps nPad : Nat) : String := Id.run do
  let mut binders := "(α : Type) (op : α → α → α) [Std.Associative op] [Std.Commutative op] "
  for i in [0:nSteps + 1] do binders := binders ++ s!"(y{i} : α) "
  for i in [0:nSteps] do binders := binders ++ s!"(z{i} : α) "
  for i in [0:nPad] do binders := binders ++ s!"(p{i} : α) "
  let mut hStr := ""
  for i in [0:nSteps] do hStr := hStr ++ s!"(h{i} : op y{i} z{i} = y{i + 1}) "
  let mut lhsAtoms : Array String := #["y0"]
  for i in [0:nSteps] do lhsAtoms := lhsAtoms.push s!"z{i}"
  for i in [0:nPad] do lhsAtoms := lhsAtoms.push s!"p{i}"
  let mut rhsAtoms : Array String := #[s!"y{nSteps}"]
  for i in [0:nPad] do rhsAtoms := rhsAtoms.push s!"p{i}"
  let mut lhs := lhsAtoms[0]!
  for i in [1:lhsAtoms.size] do lhs := s!"op ({lhs}) {lhsAtoms[i]!}"
  let mut rhs := rhsAtoms[rhsAtoms.size - 1]!
  for i in [1:rhsAtoms.size] do rhs := s!"op {rhsAtoms[rhsAtoms.size - 1 - i]!} ({rhs})"
  s!"∀ {binders} {hStr}, {lhs} = {rhs}"

private def buildChainWideData (nSteps nPad : Nat) :
    Lean.Grind.AC.Expr × Lean.Grind.AC.Expr ×
      Array (Lean.Grind.AC.Expr × Lean.Grind.AC.Expr) × Array AcStepCert := Id.run do
  let yIdx (i : Nat) := i
  let zIdx (i : Nat) := nSteps + 1 + i
  let pIdx (i : Nat) := 2 * nSteps + 1 + i
  let mut lhsVars : Array Nat := #[yIdx 0]
  for i in [0:nSteps] do lhsVars := lhsVars.push (zIdx i)
  for i in [0:nPad] do lhsVars := lhsVars.push (pIdx i)
  let mut rhsVars : Array Nat := #[yIdx nSteps]
  for i in [0:nPad] do rhsVars := rhsVars.push (pIdx i)
  let mut lhs : Lean.Grind.AC.Expr := .var lhsVars[0]!
  for i in [1:lhsVars.size] do lhs := .op lhs (.var lhsVars[i]!)
  let mut rhs : Lean.Grind.AC.Expr := .var rhsVars[rhsVars.size - 1]!
  for i in [1:rhsVars.size] do rhs := .op (.var rhsVars[rhsVars.size - 1 - i]!) rhs
  let mut padU32 : Array UInt32 := #[]
  for i in [0:nPad] do padU32 := padU32.push (UInt32.ofNat (pIdx i))
  let mut hyps : Array (Lean.Grind.AC.Expr × Lean.Grind.AC.Expr) := #[]
  let mut steps : Array AcStepCert := #[]
  for i in [0:nSteps] do
    hyps := hyps.push (.op (.var (yIdx i)) (.var (zIdx i)), .var (yIdx (i + 1)))
    let mut suf : Array UInt32 := #[]
    for j in [i + 1 : nSteps] do suf := suf.push (UInt32.ofNat (zIdx j))
    steps := steps.push { hypIdx := UInt32.ofNat i, dir := 0, pre := padU32, suf }
  return (lhs, rhs, hyps, steps)

private def buildChainSimpleData (n : Nat) :
    Lean.Grind.AC.Expr × Lean.Grind.AC.Expr ×
      Array (Lean.Grind.AC.Expr × Lean.Grind.AC.Expr) × Array AcStepCert := Id.run do
  let lhs : Lean.Grind.AC.Expr := .op (.op (.var 1) (.var 0)) (.var 0)
  let rhs : Lean.Grind.AC.Expr := .op (.var 0) (.op (.var (n + 1)) (.var 0))
  let mut hyps : Array (Lean.Grind.AC.Expr × Lean.Grind.AC.Expr) := #[]
  let mut steps : Array AcStepCert := #[]
  for i in [0:n] do
    hyps := hyps.push (.op (.var (i + 1)) (.var 0), .op (.var 0) (.var (i + 2)))
    steps := steps.push { hypIdx := UInt32.ofNat i, dir := 0, pre := #[], suf := #[0] }
  return (lhs, rhs, hyps, steps)

private inductive BenchKind where
  | norm (n : Nat)
  | chainSimple (n : Nat)
  | chainWide (nSteps : Nat) (nPad : Nat)

private def benchC0AndAttest (label : String) (kind : BenchKind) (goalTy : Expr)
    (jitProg : CompiledProgram) (probPath certPath : String) (workLen : Nat) :
    MetaM C0ProofMeas := do
  let mut bestEnc := 1e18
  let mut probBA := ByteArray.empty
  let mut certBA := ByteArray.empty
  let mut probE := mkConst ``True
  let mut certE := mkConst ``True
  for _ in [0:5] do
    let e0 ← IO.monoNanosNow
    match kind with
    | .norm n =>
      let (lhs, rhs) := buildNormExprs n
      probBA := encodeAcNormProbBA 1 lhs rhs
      certBA := ByteArray.empty
    | .chainSimple n =>
      let (lhs, rhs, hyps, steps) := buildChainSimpleData n
      probBA := encodeAcChainProbBA 1 lhs rhs hyps
      certBA := encodeAcChainCertBA steps
    | .chainWide nSteps nPad =>
      let (lhs, rhs, hyps, steps) := buildChainWideData nSteps nPad
      probBA := encodeAcChainProbBA 1 lhs rhs hyps
      certBA := encodeAcChainCertBA steps
    probE := sizedLit probBA
    certE := sizedLit certBA
    let e1 ← IO.monoNanosNow
    let ems := (e1 - e0).toFloat / 1e6
    if ems < bestEnc then bestEnc := ems

  IO.FS.writeBinFile probPath probBA
  IO.FS.writeBinFile certPath certBA

  let bestJit ← measureProgBestMs jitProg "ac_check_bytes" (acAbi workLen) #[probBA, certBA] 5 100 1

  let envBefore ← getEnv
  let workLenE := mkRawNatLit workLen
  let procE := mkApp (mkConst ``acProc) workLenE
  let realE := mkConst ``acReal
  let (attRes, hPost) ← LeanQbe.Attest.runAttested procE realE #[probBA, certBA]
  unless attRes.rc == 1 do
    throwError "{label}: runAttested returned rc={attRes.rc}"
  let envWithObs ← getEnv

  let prfVal ← forallTelescope goalTy fun xs _ => do
    let αE := xs[0]!
    let opE := xs[1]!
    let instAE := xs[2]!
    let instCE := xs[3]!
    let (isChain, nVars) := match kind with
      | .norm n => (false, n)
      | .chainSimple n => (true, n + 2)
      | .chainWide nSteps nPad => (true, 2 * nSteps + 1 + nPad)
    let varExprs := xs.extract 4 (4 + nVars)
    let hypExprs := xs.extract (4 + nVars) xs.size
    let pliftTy := mkApp (mkConst ``PLift [.succ .zero]) αE
    let ctxVars ← if h : 0 < varExprs.size then
      (RArray.ofArray varExprs h).toExpr pliftTy fun x =>
        mkApp2 (mkConst ``PLift.up [.succ .zero]) αE x
    else
      throwError "{label}: empty var array"
    let ctxE := mkApp3 (mkConst ``Lean.Grind.AC.Context.mk [.succ .zero]) αE ctxVars opE
    let rfl1 ← mkEqRefl (mkRawNatLit 1)
    let body ← if !isChain then
      let rfl0 ← mkEqRefl (mkRawNatLit 0)
      pure <| mkAppN (mkConst ``ac_norm_ac_sound [.zero])
        #[αE, workLenE, probE, certE, hPost, ctxE, instAE, instCE, rfl1, rfl0]
    else
      let (_, hypsPrf) ← mkAndRightChain hypExprs 0
      pure <| mkAppN (mkConst ``ac_chain_ac_sound)
        #[αE, workLenE, probE, certE, hPost, ctxE, instAE, instCE, rfl1, hypsPrf]
    mkLambdaFVars xs body

  let thmName := Name.mkSimple s!"_c0_ac_{label}"
  let decl := Declaration.thmDecl {
    name := thmName, levelParams := [], type := goalTy, value := prfVal
  }
  addDecl decl
  auditAttestedObsAxioms label thmName "_native_obs"

  let bestKer ← checkDeclsBestOf envWithObs #[decl] 5 (← getOptions)
  setEnv envBefore
  return { encMs := bestEnc, jitMs := bestJit, kerMs := bestKer, dag := dagSize prfVal }

#eval show MetaM Unit from do
  let fiBin? ← IO.getEnv "AC_FI_BENCH_BIN"
  let cBin? ← IO.getEnv "AC_BENCH_C_BIN"
  let tmpDir := (← IO.getEnv "AC_BENCH_TMP").getD "/tmp"

  let mut bestJitLoad := 1e18
  let mut jitProg? : Option CompiledProgram := none
  for _ in [0:5] do
    let (_, _, p) ← loadX64CodeImage acImg "ac_check_bytes"
    let lms := p.initNs.toFloat / 1e6
    if lms < bestJitLoad then bestJitLoad := lms
    if jitProg?.isNone then jitProg? := some p
  let some jitProg := jitProg? | throwError "JIT load failed"
  print4WaySetupHeader "ac" fiBin? "W^X Code.load" acImg.text.size bestJitLoad

  let cases : Array (String × BenchKind × Nat) := #[
    ("ACNorm_10",      .norm 10,         4096),
    ("ACNorm_25",      .norm 25,         4096),
    ("ACNorm_50",      .norm 50,         4096),
    ("ACNorm_80",      .norm 80,         8192),
    ("ACNorm_120",     .norm 120,        8192),
    ("ACNorm_250",     .norm 250,        16384),
    ("ACChain_10",     .chainWide 10 40, 8192),
    ("ACChain_20_w50", .chainWide 20 50, 8192),
    ("ACChain_Sup20",  .chainSimple 20,  4096)
  ]

  for (label, kind, workLen) in cases do
    let goalStr := match kind with
      | .norm n => genACGoal n
      | .chainSimple n => genACChainGoalStr n
      | .chainWide nSteps nPad => genACChainWideGoalStr nSteps nPad
    let goalTy ← elabGoal goalStr
    let gm ← benchGrindGoal label goalTy
    let probPath := s!"{tmpDir}/{label}.prob.bin"
    let certPath := s!"{tmpDir}/{label}.cert.bin"
    let cm ← benchC0AndAttest label kind goalTy jitProg probPath certPath workLen
    runAndPrint4WayRow "ac" label gm cm fiBin? cBin? probPath certPath workLen

end

end AcBench
