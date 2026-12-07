/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbe.T.FastInterp.ExecAdapter
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsModule
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.CertGen
public import Common.MetaBench
public import Common.ExecJit
public meta import Lean
public meta import LeanQbe.T.FastInterp.ExecAdapter
public meta import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsModule
public meta import LeanQbe.T.Examples.GrindCheckers.Cutsat.CertGen
public meta import Common.MetaBench
public meta import Common.ExecJit

/-!
# 4-Way Empirical Benchmark Driver for `GrindCheckers.Cutsat` (`BenchCutsat.lean`)

Uses `Common.MetaBench` and `Common.ExecJit` (zero `Amd64.Targ` dependency!) to measure `grind`,
`FastInterp`, kernel `probHypsImpK`, and emit `lia_x64.bin` + workloads for `run_native_jit`,
`fi_bench --suite cutsat`, and `cutsat_clang_driver.c`.
-/

set_option autoImplicit false

namespace CutsatBench

meta section

open Lean Meta Elab
open LeanQbe.T LeanQbe.T.FastInterp LeanQbe.T.Native
open LeanQbe.T.Examples.GrindCheckers.Cutsat
open Common.MetaBench Common.ExecJit

private def mkIntAdd (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero])
    (mkConst ``Int) (mkConst ``Int) (mkConst ``Int)
    (mkApp2 (mkConst ``instHAdd [Level.zero]) (mkConst ``Int) (mkConst ``Int.instAdd))
    a b

private def mkIntMul (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HMul.hMul [Level.zero, Level.zero, Level.zero])
    (mkConst ``Int) (mkConst ``Int) (mkConst ``Int)
    (mkApp2 (mkConst ``instHMul [Level.zero]) (mkConst ``Int) (mkConst ``Int.instMul))
    a b

private def mkIntLe (a b : Expr) : Expr :=
  mkApp4 (mkConst ``LE.le [Level.zero]) (mkConst ``Int) (mkConst ``Int.instLEInt) a b

private def mkIntDvd (a b : Expr) : Expr :=
  mkApp4 (mkConst ``Dvd.dvd [Level.zero]) (mkConst ``Int) (mkConst ``Int.instDvd) a b

private def mkEvalTermsExpr (vars : Array Expr) (c : Int) : List (Nat × Int) → Expr
  | [] => mkIntLit c
  | (v, k) :: rest =>
    mkIntAdd (mkIntMul (mkIntLit k) (vars[v]!)) (mkEvalTermsExpr vars c rest)

private def mkHypExpr (vars : Array Expr) (h : LiaHyp) : Expr :=
  let val := mkEvalTermsExpr vars h.const h.terms
  let z := mkIntLit 0
  if h.kind == 0 then mkIntLe val z
  else if h.kind == 1 then mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Int) val z
  else mkIntDvd (mkIntLit (Int.ofNat h.div)) val

private def mkTargetBody (fvars : Array Expr) (hyps : List LiaHyp) : Expr :=
  hyps.foldr (fun h acc => Expr.forallE .anonymous (mkHypExpr fvars h) acc .default)
    (mkConst ``False)

private def mkBenchExprs (nVars : Nat) (hyps : List LiaHyp) (probN : Nat) :
    MetaM (Expr × Expr) := do
  let rec go (i : Nat) (fvars : Array Expr) : MetaM (Expr × Expr) := do
    if i < nVars then
      withLocalDeclD (Name.mkSimple s!"x{i}") (mkConst ``Int) fun fv =>
        go (i + 1) (fvars.push fv)
    else
      let targetBody := mkTargetBody fvars hyps
      let ctx := mkRArrayExpr (mkConst ``Int) fvars 0 nVars
      let denBody := mkApp3 (mkConst ``probHypsImpK) ctx (mkNatLit probN) (mkConst ``False)
      let eqBody := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkSort Level.zero)
        denBody targetBody
      return (← mkForallFVars fvars targetBody, ← mkForallFVars fvars eqBody)
  go 0 #[]

private def mkReflProof (nVars : Nat) (hyps : List LiaHyp) : MetaM Expr := do
  let rec go (i : Nat) (fvars : Array Expr) : MetaM Expr := do
    if i < nVars then
      withLocalDeclD (Name.mkSimple s!"x{i}") (mkConst ``Int) fun fv =>
        go (i + 1) (fvars.push fv)
    else
      let targetBody := mkTargetBody fvars hyps
      let pf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkSort Level.zero) targetBody
      mkLambdaFVars fvars pf
  go 0 #[]

private structure BenchCase where
  name : String
  mode : Nat
  workBytes : Nat
  nVars : Nat
  hyps : List LiaHyp
  steps : List LiaStep
  maxFacts : Nat
  maxLimbs : Nat
  maxDepth : Nat
  runGrind : Bool

private def benchCases : List BenchCase := [
  let (nv, hs, st) := genWeightedCycle 6
  { name := "wcycle_6", mode := 0, workBytes := 65536, nVars := nv, hyps := hs, steps := st,
    maxFacts := 32, maxLimbs := 4, maxDepth := 4, runGrind := true },
  let (nv, hs, st) := genWeightedCycle 12
  { name := "wcycle_12", mode := 0, workBytes := 131072, nVars := nv, hyps := hs, steps := st,
    maxFacts := 48, maxLimbs := 4, maxDepth := 4, runGrind := true },
  let (nv, hs, st) := genWeightedCycle 20
  { name := "wcycle_20", mode := 0, workBytes := 131072, nVars := nv, hyps := hs, steps := st,
    maxFacts := 64, maxLimbs := 4, maxDepth := 4, runGrind := true },
  let (nv, hs, st) := genWeightedCycle 35
  { name := "wcycle_35", mode := 0, workBytes := 262144, nVars := nv, hyps := hs, steps := st,
    maxFacts := 96, maxLimbs := 4, maxDepth := 4, runGrind := true },
  let (nv, hs, st) := genWeightedCycle 50
  { name := "wcycle_50", mode := 0, workBytes := 524288, nVars := nv, hyps := hs, steps := st,
    maxFacts := 128, maxLimbs := 4, maxDepth := 4, runGrind := true },
  let (nv, hs, st) := genDvdChain 10 7
  { name := "dvd_10", mode := 0, workBytes := 65536, nVars := nv, hyps := hs, steps := st,
    maxFacts := 32, maxLimbs := 4, maxDepth := 4, runGrind := true },
  let (nv, hs, st) := genDvdChain 25 7
  { name := "dvd_25", mode := 0, workBytes := 131072, nVars := nv, hyps := hs, steps := st,
    maxFacts := 64, maxLimbs := 4, maxDepth := 4, runGrind := true },
  let (nv, hs, st) := genDvdChain 50 7
  { name := "dvd_50", mode := 0, workBytes := 524288, nVars := nv, hyps := hs, steps := st,
    maxFacts := 128, maxLimbs := 4, maxDepth := 4, runGrind := true },
  let (nv, hs, st) := genCooperTight 97
  { name := "cooper_tight_97", mode := 0, workBytes := 32768, nVars := nv, hyps := hs, steps := st,
    maxFacts := 16, maxLimbs := 4, maxDepth := 4, runGrind := true },
  let (nv, hs, st) := genCooperThinBand 6
  { name := "cooper_band_6", mode := 0, workBytes := 65536, nVars := nv, hyps := hs, steps := st,
    maxFacts := 32, maxLimbs := 4, maxDepth := 16, runGrind := true },
  let (nv, hs, st) := genCooperThinBand 12
  { name := "cooper_band_12", mode := 0, workBytes := 131072, nVars := nv, hyps := hs, steps := st,
    maxFacts := 64, maxLimbs := 4, maxDepth := 32, runGrind := true },
  let (nv, hs, st) := genCooperThinBand 20
  { name := "cooper_band_20", mode := 0, workBytes := 262144, nVars := nv, hyps := hs, steps := st,
    maxFacts := 96, maxLimbs := 4, maxDepth := 64, runGrind := true },
  let (nv, hs, st) := genExpWeightCycle 45
  { name := "exp_bn_90", mode := 1, workBytes := 4194304, nVars := nv, hyps := hs, steps := st,
    maxFacts := 128, maxLimbs := 4, maxDepth := 4, runGrind := false }
]

private def compileX64Image (outDir : System.FilePath) : IO Unit := do
  if (← (outDir / "lia_x64.bin").pathExists) && (← (outDir / "lia_x64.off").pathExists) then
    IO.eprintln s!"[x64] reusing cached {outDir / "lia_x64.bin"}"
    return
  let t0 ← IO.monoNanosNow
  let img ← match compileX64ModuleImage liaModule ["lia_check_bytes"] with
    | .ok i => pure i
    | .error e => throw (IO.userError s!"compileX64ModuleImage(liaModule) failed: {e}")
  let some entryOff := img.entry? "lia_check_bytes"
    | throw (IO.userError "missing lia_check_bytes entry")
  let t1 ← IO.monoNanosNow
  IO.FS.writeBinFile (outDir / "lia_x64.bin") img.text
  IO.FS.writeFile (outDir / "lia_x64.off") s!"{entryOff}\n"
  IO.eprintln s!"[x64] compiled liaModule (36 fns): {img.text.size} bytes, entry={entryOff}, \
compile={(t1 - t0).toFloat / 1e6}ms"

public def runBench (outDir : System.FilePath) : MetaM Unit := do
  IO.FS.createDirAll outDir
  let env ← getEnv
  let opts ← getOptions
  let fiProg ← match ← loadFastInterpPolyProc (fun n => liaCheckProc n) with
    | .ok p => pure p
    | .error e => throwError s!"loadFastInterpPolyProc(liaCheckProc) failed: {reprStr e}"
  IO.eprintln s!"[fi] compiled liaModule Pack64 in {fiProg.initNs.toFloat / 1e6}ms"
  compileX64Image outDir
  let mut manifestLines : Array String := #[]
  let mut tsvLines : Array String := #[
    "CASE\tMODE\tPROB_B\tCERT_B\tGRIND_ELAB_MS\tGRIND_KERN_MS\t" ++
      "GRIND_NODES\tFI_MS\tDENOTE_K_MS\tFI_TOTAL_MS"
  ]
  for bc in benchCases do
    let prob := encodeProb bc.nVars bc.hyps
    let cert := if bc.mode == 0 then encodeCertFast bc.maxFacts bc.maxDepth bc.steps
                else encodeCertBn bc.maxFacts bc.maxLimbs bc.maxDepth bc.steps
    IO.FS.writeBinFile (outDir / s!"{bc.name}.prob") prob
    IO.FS.writeBinFile (outDir / s!"{bc.name}.cert") cert
    manifestLines := manifestLines.push s!"{bc.name} {bc.workBytes}"
    let fiMs ← measureProgBestMs fiProg "lia_check_bytes" (liaAbi bc.workBytes)
      #[prob, cert] 5 1 1
    let probSB := SizedBytes.ofList prob.data.toList
    let (stmt, eqStmt) ← mkBenchExprs bc.nVars bc.hyps probSB.n
    let eqPf ← mkReflProof bc.nVars bc.hyps
    let denDecl := Declaration.thmDecl {
      name := Name.mkSimple s!"denK_{bc.name}", levelParams := [], type := eqStmt, value := eqPf
    }
    let denKMs ← checkDeclsBestOf env #[denDecl] 5 opts
    let (geStr, gkStr, gnStr) ← if bc.runGrind then
      let gm ← benchGrindGoal bc.name stmt 3 (useIntros := true)
      if gm.ok then pure (s!"{gm.tacMs}", s!"{gm.kerMs}", s!"{gm.dag}")
      else pure ("NA", "NA", "NA")
    else pure ("NA", "NA", "NA")
    tsvLines := tsvLines.push (
      s!"{bc.name}\t{bc.mode}\t{prob.size}\t{cert.size}\t{geStr}\t{gkStr}\t" ++
      s!"{gnStr}\t{fiMs}\t{denKMs}\t{fiMs + denKMs}")
  IO.FS.writeFile (outDir / "lean_fi.tsv") (String.intercalate "\n" tsvLines.toList ++ "\n")
  IO.FS.writeFile (outDir / "manifest.txt") (String.intercalate "\n" manifestLines.toList ++ "\n")

elab "#run_cutsat_bench" dir:str : command => do
  Elab.Command.liftTermElabM (runBench dir.getString)

end

end CutsatBench
