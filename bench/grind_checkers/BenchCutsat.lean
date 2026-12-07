/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsModule
public meta import Lean
public meta import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsModule
public meta import LeanQbe.T.Examples.GrindCheckers.Cutsat.CertGen
public meta import LeanQbe.T.Amd64.Isa
public meta import LeanQbe.T.Amd64.AsmV2.CodeImageBridge
public meta import LeanQbe.T.MainHints

/-!
# 4-Way Empirical Benchmark Driver for `GrindCheckers.Cutsat` (`BenchCutsat.lean`)

Runs pinned empirical measurements comparing:
1. Upstream `grind` tactic (elaboration ms + real Lean 4 kernel `Environment.addDeclCore` checking
ms)
2. Verified `FastInterp` (`runFastInterpRc (liaCheck_verified6 hc)`) + kernel `probHypsImpK` check
3. Compiles `liaModule` via LeanQbe's x86-64 backend (`compileModule` + `assembleX64CodeImage`) and
   emits the validated machine-code image + binary `LIA1`/`LIAC` workloads for `LeanQbeNative` JIT
   (`RunNativeJit.lean`) and `clang -O3` (`cutsat_clang_driver.c`).
-/

set_option autoImplicit false

public meta section

open Lean Meta Elab Tactic
open LeanQbe.T LeanQbe.T.FastInterp LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Examples.GrindCheckers.Cutsat

namespace CutsatBench

private def mkIntLit (k : Int) : Expr :=
  if k ≥ 0 then mkApp (mkConst ``Int.ofNat) (mkNatLit k.toNat)
  else mkApp (mkConst ``Int.negSucc) (mkNatLit (k.natAbs - 1))

private def mkRArrayExpr (vars : Array Expr) (lo hi : Nat) : Expr :=
  if h : lo + 1 >= hi then
    mkApp2 (mkConst ``Lean.RArray.leaf [Level.zero]) (mkConst ``Int) (vars[lo]!)
  else
    let mid := (lo + hi) / 2
    let l := mkRArrayExpr vars lo mid
    let r := mkRArrayExpr vars mid hi
    mkApp4 (mkConst ``Lean.RArray.branch [Level.zero]) (mkConst ``Int) (mkNatLit mid) l r
termination_by hi - lo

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

/-- Build the exact `∀ x₀ ... x_{n-1} : Int, H₀ → ... → H_{m-1} → False` target and the
matching `probHypsImpK ctx probN False = (H₀ → ... → H_{m-1} → False)` reflection statement. -/
private def mkBenchExprs (nVars : Nat) (hyps : List LiaHyp) (probN : Nat) :
    MetaM (Expr × Expr) := do
  let rec go (i : Nat) (fvars : Array Expr) : MetaM (Expr × Expr) := do
    if i < nVars then
      withLocalDeclD (Name.mkSimple s!"x{i}") (mkConst ``Int) fun fv =>
        go (i + 1) (fvars.push fv)
    else
      let targetBody := mkTargetBody fvars hyps
      let ctx := mkRArrayExpr fvars 0 nVars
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

private def countDagNodes (e : Expr) : Nat := Id.run do
  let mut visited : Std.HashSet Expr := {}
  let mut stack : Array Expr := #[e]
  while !stack.isEmpty do
    let cur := stack.back!
    stack := stack.pop
    if !visited.contains cur then
      visited := visited.insert cur
      match cur with
      | .app f a => stack := stack.push f |>.push a
      | .lam _ d b _ => stack := stack.push d |>.push b
      | .forallE _ d b _ => stack := stack.push d |>.push b
      | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
      | .mdata _ b => stack := stack.push b
      | .proj _ _ b => stack := stack.push b
      | _ => pure ()
  return visited.size

private def timeKernelCheck (env : Environment) (name : Name) (type val : Expr) (reps : Nat) :
    IO Float := do
  let mut bestNs : Nat := 1000000000000
  for r in [0:reps] do
    let decl := Declaration.thmDecl {
      name := name.appendIndexAfter r
      levelParams := []
      type := type
      value := val
    }
    let t0 ← IO.monoNanosNow
    match env.addDeclCore 4000000000 0 decl none with
    | .ok _ => pure ()
    | .error e =>
      throw (IO.userError s!"kernel check failed on {name}: {← (e.toMessageData {}).toString}")
    let t1 ← IO.monoNanosNow
    let dt := t1 - t0
    if dt < bestNs then bestNs := dt
  return bestNs.toFloat / 1e6

private def replayDeclsKernel (baseEnv : Environment) (decls : Array Declaration) (reps : Nat) :
    IO Float := do
  let mut bestNs : Nat := 1000000000000
  for _ in [0:reps] do
    let mut cur := baseEnv
    let t0 ← IO.monoNanosNow
    for d in decls do
      match cur.addDeclCore 4000000000 0 d none with
      | .ok env' => cur := env'
      | .error e =>
        throw (IO.userError s!"kernel replay failed: {← (e.toMessageData {}).toString}")
    let t1 ← IO.monoNanosNow
    let dt := t1 - t0
    if dt < bestNs then bestNs := dt
  return bestNs.toFloat / 1e6

private def collectNewDecls (envBefore envAfter : Environment) : Array Declaration := Id.run do
  let mut pairs : Array (Nat × Declaration) := #[]
  for (n, ci) in envAfter.constants.map₂.toList do
    if !envBefore.constants.map₂.contains n then
      let ord := match n with
        | .str _ s =>
          match (s.splitOn "_").getLast? with
          | some numStr => numStr.toNat?.getD 0
          | none => 0
        | _ => 0
      match ci with
      | .thmInfo v => pairs := pairs.push (ord, .thmDecl v)
      | .defnInfo v => pairs := pairs.push (ord, .defnDecl v)
      | _ => pure ()
  let sorted := pairs.qsort (fun a b => a.1 < b.1)
  return sorted.map Prod.snd

private def runGrindOn (name : String) (stmt : Expr) (timeoutOk : Bool) :
    MetaM (Option (Float × Float × Nat)) := do
  if !timeoutOk then return none
  let envBefore ← getEnv
  let t0 ← IO.monoNanosNow
  let mvar ← mkFreshExprMVar stmt
  let stx ← `(tactic| (intros; grind))
  try
    let goals ← Term.TermElabM.run' (Tactic.run mvar.mvarId! (evalTactic stx))
    unless goals.isEmpty do
      IO.eprintln s!"grind left {goals.length} goals on {name}"
      setEnv envBefore
      return none
    let pf ← instantiateMVars mvar
    let t1 ← IO.monoNanosNow
    let envAfter ← getEnv
    setEnv envBefore
    let elabMs := (t1 - t0).toFloat / 1e6
    let auxDecls := collectNewDecls envBefore envAfter
    let mainDecl := Declaration.thmDecl {
      name := Name.mkSimple s!"grind_{name}"
      levelParams := []
      type := stmt
      value := pf
    }
    let allDecls := auxDecls.push mainDecl
    let kernMs ← replayDeclsKernel envBefore allDecls 3
    let mut nodes := countDagNodes pf
    for d in auxDecls do
      match d with
      | .thmDecl v => nodes := nodes + countDagNodes v.value
      | .defnDecl v => nodes := nodes + countDagNodes v.value
      | _ => pure ()
    return some (elabMs, kernMs, nodes)
  catch e =>
    setEnv envBefore
    IO.eprintln s!"grind skipped/failed on {name}: {← e.toMessageData.toString}"
    return none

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
  let hints := liaModule.fns.map (Fn.computeHints x64Isa x64LegalTarget)
  let (dirs, _) ← match compileModule x64Isa x64LegalTarget 8 [] [] 0 liaModule.fns hints with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"x64 compileModule failed: {e}")
  let img ← match assembleX64CodeImage .allRel32 ["lia_check_bytes"] dirs with
    | .ok i => pure i
    | .error e => throw (IO.userError s!"assembleX64CodeImage failed: {e}")
  let entryOff ← match img.entries.find? (fun p => p.1 == "lia_check_bytes") with
    | some (_, off) => pure off
    | none => throw (IO.userError "missing lia_check_bytes entry")
  let t1 ← IO.monoNanosNow
  IO.FS.writeBinFile (outDir / "lia_x64.bin") img.text
  IO.FS.writeFile (outDir / "lia_x64.off") s!"{entryOff}\n"
  IO.eprintln s!"[x64] compiled liaModule (36 fns): {img.text.size} bytes, entry={entryOff}, \
    compile={(t1 - t0).toFloat / 1e6}ms"

def runBench (outDir : System.FilePath) : MetaM Unit := do
  IO.FS.createDirAll outDir
  let env ← getEnv
  -- 1. Compile FastInterp bytecode once
  let tFi0 ← IO.monoNanosNow
  let hc : { P : Prog // FastInterp.compile liaModule = .ok P } ←
    match h : FastInterp.compile liaModule with
    | .ok P => pure ⟨P, h⟩
    | .error e => throwError s!"FastInterp.compile failed: {reprStr e}"
  let V := liaCheck_verified6 hc.2
  let tFi1 ← IO.monoNanosNow
  IO.eprintln s!"[fi] compiled liaModule bytecode in {(tFi1 - tFi0).toFloat / 1e6}ms"
  -- 2. Compile x86-64 native machine code image
  compileX64Image outDir
  -- 3. Benchmark all cases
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
    -- FastInterp best of 5
    let mut bestFiNs : Nat := 1000000000000
    for _ in [0:5] do
      let t0 ← IO.monoNanosNow
      let rc : UInt64 :=
        if h1 : prob.data.toList.length < 2 ^ 60 then
          if h2 : cert.data.toList.length < 2 ^ 60 then
            if h3 : bc.workBytes < 2 ^ 60 then
              if hFit : prob.size + cert.size + bc.workBytes < USize.size then
                runFastInterpRc V prob cert bc.workBytes ⟨h1, h2, h3⟩ hFit
              else 98
            else 97
          else 96
        else 95
      let t1 ← IO.monoNanosNow
      unless rc == 1 do
        throwError s!"FastInterp rejected {bc.name}: rc={rc}"
      let dt := t1 - t0
      if dt < bestFiNs then bestFiNs := dt
    let fiMs := bestFiNs.toFloat / 1e6
    -- Kernel probHypsImpK linear denotation check (best of 5)
    let probSB := SizedBytes.ofList prob.data.toList
    let (stmt, eqStmt) ← mkBenchExprs bc.nVars bc.hyps probSB.n
    let eqPf ← mkReflProof bc.nVars bc.hyps
    let denKMs ← timeKernelCheck env (Name.mkSimple s!"denK_{bc.name}") eqStmt eqPf 5
    -- Upstream grind elaboration + kernel check
    let grindRes ← runGrindOn bc.name stmt bc.runGrind
    let (geStr, gkStr, gnStr) := match grindRes with
      | some (ge, gk, gn) => (s!"{ge}", s!"{gk}", s!"{gn}")
      | none => ("NA", "NA", "NA")
    tsvLines := tsvLines.push (
      s!"{bc.name}\t{bc.mode}\t{prob.size}\t{cert.size}\t{geStr}\t{gkStr}\t" ++
      s!"{gnStr}\t{fiMs}\t{denKMs}\t{fiMs + denKMs}")
  IO.FS.writeFile (outDir / "lean_fi.tsv") (String.intercalate "\n" tsvLines.toList ++ "\n")
  IO.FS.writeFile (outDir / "manifest.txt") (String.intercalate "\n" manifestLines.toList ++ "\n")

end CutsatBench

elab "#run_cutsat_bench" dir:str : command => do
  Elab.Command.liftTermElabM (CutsatBench.runBench dir.getString)

end
