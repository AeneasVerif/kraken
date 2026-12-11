/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeNative
public import Tier1.Gpu.NumOptGpu
public import Tier1.Host.NumOptX64
public import Examples.NativeNumOpt
public import Examples.NativeNumOptX64
public import Bench.NumOpt.Cases
public meta import Lean
public meta import Tier1.Gpu.NumOptGpu
public meta import Tier1.Host.NumOptX64
public meta import Examples.NativeNumOpt
public meta import Examples.NativeNumOptX64
public meta import Tier1.PostKit
public meta import Bench.NumOpt.Cases

/-!
# Zero-TCB GPU Stage-1 + `RoBuf` Zero-Copy Native Runner (`Examples.NativeNumOptGpu`)

Demonstrates end-to-end zero-TCB Vulkan GPU Stage-1 proposal generation (with graceful CPU
fallback on headless hosts) feeding the closed kernel-verified x86-64 W^X JIT solver
`bwenVerifiedSolverImg` (`warm_start = 2u`), plus zero-copy `LeanQbe.Native.RoBuf.withLoaded`
execution:
1. Elaboration-time certified theorem `bwen_gpu_stage2_certified` (`<= std3` + 1 `_native_obs`,
   zero GPU axioms) using `Tier1.Gpu.NumOptGpu.gpuProbeAvailable` and `gpuSolveStage1`.
2. Runtime executable (`native_numopt_gpu`) testing:
   - `Tier1.Gpu.NumOptGpu.gpuProbeAvailable` & `gpuSolveStage1` (`dlopen("libvulkan.so.1")`),
   - `LeanQbe.Native.RoBuf.withLoaded` zero-copy `PROT_READ` `Code.runWithRo` on
     `bwenVerifiedSolverImg` (Pass 1: GPU/fallback `aux`; Pass 2: `warm_start = 2u` 0-cycle
     fast-check certification reusing the same `RoBuf`).
-/

set_option autoImplicit false

namespace Examples.NativeNumOptGpu

open LeanQbe.T.Native NumOptDemo Examples.NativeNumOptX64
open LeanQbe.T.Amd64.Examples.NativeNumOpt
open LeanQbe.Native Bench.NumOpt Tier1.Gpu Tier1.Gpu.NumOptGpu

public meta section

/-- Build Stage-2 `aux` via zero-TCB GPU Stage-1 (`gpuProbeAvailable` + `gpuSolveStage1`),
falling back cleanly to cold-start `aux` on CPU-only / headless hosts. -/
def buildGpuOrFallbackAuxIO (probBA : ByteArray) (tol : Float := 1e-10)
    (maxIters : UInt64 := 5000) : IO (ByteArray × Bool × Bool) := do
  let hasGpu ← gpuProbeAvailable
  let cfg : GpuSolveCfg := { tolBits := tol.toBits }
  let hdr := mkStage2AuxHeader cfg.tolBits maxIters 0
  match ← gpuSolveStage1 probBA cfg with
  | some (betaBytes, thetaBytes) =>
    return (hdr ++ betaBytes ++ thetaBytes, hasGpu, true)
  | none =>
    return (hdr, hasGpu, false)

end

elab "demo_gpu_lasso_100x500_aux_sb%" : term => do
  let (auxBA, _, _) ← buildGpuOrFallbackAuxIO demoLasso100x500ProbBA
  return Tier1.PostKit.mkSbLit auxBA

@[expose] public section

def demoGpuLasso100x500AuxSb : SizedBytes := demo_gpu_lasso_100x500_aux_sb%

end

public section

/-- Zero-TCB GPU-assisted (or graceful CPU-fallback) **`100×500`** LASSO certified theorem:
Stage-1 runs untrusted `gpuSolveStage1` (zero axioms), and Stage-2 certifies `gap_hi ≤ 1e-10`
via closed kernel-verified x86-64 W^X JIT `bwenVerifiedSolverProc` (`<= std3` + 1 `_native_obs`). -/
public theorem bwen_gpu_stage2_certified :
    BwenVsolvCertified demoLasso100x500ProbSb demoGpuLasso100x500AuxSb := by
  native_bwen_vsolv

/-- Runtime `100×500` iid LASSO (`420,864` B) `BWN1` wire buffer. -/
def runtimeLasso100x500ProbBA : ByteArray :=
  let base := Cases.BwenProbData.build 100 500 11 0.0 20
  let lam := 0.15 * base.maxXty
  Cases.encodeBwenProbBytes {
    base with
    lamPos := Array.replicate 500 lam
    lamNeg := Array.replicate 500 lam
  }

/-- Runtime GPU Stage-1 + `RoBuf.withLoaded` zero-copy `bwenVerifiedSolverImg` (`warm_start=2u`)
end-to-end verification runner. -/
def runGpuAndRoBufCheck : IO Unit := do
  let n : Nat := 100
  let p : Nat := 500
  let tol : Float := 1e-10
  let maxIters : UInt64 := 5000
  let probBA := runtimeLasso100x500ProbBA
  let hasGpu ← gpuProbeAvailable
  let cfg : GpuSolveCfg := { tolBits := tol.toBits }
  let gpuProp? ← gpuSolveStage1 probBA cfg
  let (auxPass1, usedGpu) := match gpuProp? with
    | some (betaBytes, thetaBytes) =>
      (mkStage2AuxHeader cfg.tolBits maxIters 0 ++ betaBytes ++ thetaBytes, true)
    | none =>
      (mkStage2AuxHeader cfg.tolBits maxIters 0, false)
  IO.println s!"[NativeNumOptGpu] gpuProbeAvailable={hasGpu} gpuStage1Proposal={usedGpu}"
  let some entryOff := bwenVerifiedSolverImg.entry? "bwen_vsolv_solve_and_check_bytes"
    | throw (IO.userError "missing bwen_vsolv_solve_and_check_bytes export")
  let code ← Code.load .x86_64 bwenVerifiedSolverImg.text
  let workLen := Cases.bwenVsolvWorkBytes n p 0
  let outLen := Cases.bwenOutHdrBytes + (p + n) * 8
  RoBuf.withLoaded probBA fun roProb => do
    unless roProb.size == probBA.size do
      throw (IO.userError s!"RoBuf size mismatch: {roProb.size} != {probBA.size}")
    -- Pass 1: Zero-copy RoBuf + GPU/fallback aux -> certified Stage-2 solution
    let res1 ← code.runWithRo entryOff #[roProb]
      #[{ init := auxPass1 }, { zeros := workLen }]
      #[.roPtr 0, .roLen 0, .ptr 0, .len 0, .ptr 1, .len 1]
      #[(1, 0, outLen)]
    unless res1.rc == 1 do
      throw (IO.userError s!"Pass 1 failed: rc={res1.rc}")
    let out1 := res1.outputs[0]!
    let some h1 := Cases.decodeBwenOutHeader out1
      | throw (IO.userError "Pass 1: short output header")
    unless h1.status == 1 && h1.gapHi <= tol do
      throw (IO.userError s!"Pass 1: uncertified status={h1.status} gap={h1.gapHi}")
    IO.println (s!"[NativeNumOptGpu] Pass 1 (RoBuf zero-copy): rc={res1.rc} " ++
      s!"iters={h1.itersOrErr} gap_hi={h1.gapHi} screened={h1.screened}/{p}")
    -- Pass 2: Pack certified (beta, theta) as warm_start=2u and reuse same RoBuf (0-cycle check)
    let auxWarm2 := Cases.encodeBwenVsolvAuxFromWork tol maxIters n p out1
    unless auxWarm2.size == 24 + (p + n) * 8 do
      throw (IO.userError s!"warm_start=2u aux size mismatch: {auxWarm2.size}")
    let res2 ← code.runWithRo entryOff #[roProb]
      #[{ init := auxWarm2 }, { zeros := workLen }]
      #[.roPtr 0, .roLen 0, .ptr 0, .len 0, .ptr 1, .len 1]
      #[(1, 0, Cases.bwenOutHdrBytes)]
    unless res2.rc == 1 do
      throw (IO.userError s!"Pass 2 (warm_start=2u) failed: rc={res2.rc}")
    let some h2 := Cases.decodeBwenOutHeader res2.outputs[0]!
      | throw (IO.userError "Pass 2: short output header")
    unless h2.status == 1 && h2.itersOrErr == 0 && h2.gapHi <= tol do
      throw (IO.userError
        s!"Pass 2: expected 0-cycle fast-check, got iters={h2.itersOrErr} gap={h2.gapHi}")
    IO.println (s!"[NativeNumOptGpu] Pass 2 (RoBuf reuse + warm_start=2u): rc={res2.rc} " ++
      s!"iters={h2.itersOrErr} gap_hi={h2.gapHi} (0-cycle fast-check OK)")
  IO.println "[NativeNumOptGpu] ALL PASSED"

end

run_meta do
  let axs ← Lean.collectAxioms ``bwen_gpu_stage2_certified
  let std3 : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let isPinnedNatObs (n : Lean.Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let nonStd := axs.toList.filter fun a => !std3.contains a
  unless nonStd.length == 1 && nonStd.all isPinnedNatObs do
    throwError "expected <= std3 + 1 pinned _native_obs, got {axs.toList}"
  let imgs ← LeanQbe.Attest.loadedImages
  unless imgs == 1 do
    throwError "expected 1 shared W^X image (bwenVerifiedSolverImg), got {imgs}"

#print axioms bwen_gpu_stage2_certified

end Examples.NativeNumOptGpu

public def main : IO Unit :=
  Examples.NativeNumOptGpu.runGpuAndRoBufCheck
