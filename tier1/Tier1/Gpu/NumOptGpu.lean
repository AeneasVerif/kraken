/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Zero-TCB Portable Vulkan GPU Stage-1 Wrapper (`Tier1.Gpu.NumOptGpu`)

Untrusted Stage-1 GPU proposal wrapper for Verified NumOpt (`BWN1` wire format):
- **Zero axioms, zero TCB**: GPU driver, shader compiler, and hardware are 100% untrusted.
- **Runtime `dlopen("libvulkan.so.1")`**: returns `none` cleanly on CPU-only / headless hosts.
- **Mandatory Stage-2 Handoff**: `buildStage2Aux` packs any Stage-1 `(beta_prop, theta_prop)`
  into the `warm_start = 2u` `aux` payload for verified CPU Stage-2 (`bwenVerifiedSolverProc`),
  which independently certifies `gap_hi <= tol` or fails closed with monotone rollback.
-/

set_option autoImplicit false

namespace Tier1.Gpu

public section

/-- Configuration for optional Stage-1 GPU proposal generation. -/
structure GpuSolveCfg where
  /-- IEEE-754 binary64 bit pattern for target tolerance (default `1e-10`). -/
  tolBits : UInt64 := 0x3ddb7cdfd9d7bdbb
  /-- Maximum Stage-1 outer epochs (`0` uses backend default `200`). -/
  maxOuterEpochs : UInt64 := 200
  /-- Working-set Top-K budget per outer scan (`0` uses backend default `256`). -/
  wsTopK : UInt32 := 256
  /-- Backend flags (`NUMOPT_GPU_FLAG_*`). -/
  flags : UInt32 := 0
  deriving Repr, BEq, Inhabited

/-- Probe whether a Vulkan compute GPU is available via runtime `dlopen("libvulkan.so.1")`. -/
@[extern "lean_numopt_gpu_probe_available"]
opaque probeAvailable : IO Bool

/-- Run untrusted Stage-1 Vulkan GPU proposal solver on a `BWN1` wire problem buffer.
Returns `some (betaPropBytes, thetaPropBytes)` on GPU proposal, or `none` on graceful
CPU fallback (headless host, small problem below crossover, or disabled). -/
@[extern "lean_numopt_gpu_solve_stage1"]
opaque solveStage1Raw
    (probBuf : @& ByteArray)
    (tolBits maxOuterEpochs : UInt64)
    (wsTopK flags : UInt32) : IO (Option (ByteArray × ByteArray))

/-- Append a little-endian `UInt64` to a `ByteArray`. -/
private def pushU64LE (ba : ByteArray) (v : UInt64) : ByteArray :=
  let ba := ba.push (v &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 8) &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 16) &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 24) &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 32) &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 40) &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 48) &&& 0xFF).toUInt8
  ba.push ((v >>> 56) &&& 0xFF).toUInt8

/-- Build the 24-byte cold-start `aux` header `[tolBits, maxIters, flags]` for Stage-2. -/
def mkStage2AuxHeader (tolBits maxIters flags : UInt64) : ByteArray :=
  let ba := ByteArray.emptyWithCapacity 24
  let ba := pushU64LE ba tolBits
  let ba := pushU64LE ba maxIters
  pushU64LE ba flags

/-- Drop-in Stage-1 GPU helper that ALWAYS produces a valid `aux` buffer for verified
CPU Stage-2 (`bwen_vsolv_solve_and_check_bytes` / `bwenVerifiedSolverProc`):
- If GPU Stage-1 returns `some (betaProp, thetaProp)`, returns `(auxWarm2, true)` with
  `warm_start = 2u` layout (`24 + 8*p + 8*n` bytes).
- Otherwise falls back cleanly to `(auxCold, false)` (or calls optional CPU Stage-1). -/
def prepareStage2AuxWithGpu
    (probBuf : ByteArray)
    (cfg : GpuSolveCfg := {})
    (stage2MaxIters : UInt64 := 5000)
    (stage2Flags : UInt64 := 0) : IO (ByteArray × Bool) := do
  let hdr := mkStage2AuxHeader cfg.tolBits stage2MaxIters stage2Flags
  match ← solveStage1Raw probBuf cfg.tolBits cfg.maxOuterEpochs cfg.wsTopK cfg.flags with
  | some (betaBytes, thetaBytes) =>
    return (hdr ++ betaBytes ++ thetaBytes, true)
  | none =>
    return (hdr, false)

/-- Run Stage-1 GPU proposal generation and immediately hand the resulting `aux` buffer
to a caller-supplied verified CPU Stage-2 callback `runVerifiedStage2`. -/
def solveWithGpuFallback {α : Type}
    (probBuf : ByteArray)
    (runVerifiedStage2 : ByteArray → IO α)
    (cfg : GpuSolveCfg := {})
    (stage2MaxIters : UInt64 := 5000)
    (stage2Flags : UInt64 := 0) : IO α := do
  let (auxBuf, _) ← prepareStage2AuxWithGpu probBuf cfg stage2MaxIters stage2Flags
  runVerifiedStage2 auxBuf

namespace NumOptGpu

/-- Probe whether a Vulkan compute GPU is available via runtime `dlopen("libvulkan.so.1")`. -/
def gpuProbeAvailable : IO Bool := probeAvailable

/-- Run untrusted Stage-1 Vulkan GPU proposal solver on a `BWN1` wire problem buffer. -/
def gpuSolveStage1 (probBuf : ByteArray) (cfg : GpuSolveCfg := {}) :
    IO (Option (ByteArray × ByteArray)) :=
  solveStage1Raw probBuf cfg.tolBits cfg.maxOuterEpochs cfg.wsTopK cfg.flags

end NumOptGpu

end

end Tier1.Gpu
