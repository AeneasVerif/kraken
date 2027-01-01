/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.QbePhoasJitBridge
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.AsmV2.Codec
public import LeanQbe.T.Amd64.Native.AbiClean
meta import Lean
meta import LeanQbe.T.Native.QbePhoasJitBridgeElab

/-!
# x86-64 Compiled PHOAS-to-Native JIT Compiler + Assembler Bridge

x86-64 specialization of `LeanQbe.T.Native.QbePhoasJitBridge` (`0` Arm64, `0` `LeanQbeNative`,
`0` `@[extern]`, `0` `unsafe`, `0` custom axioms, `0` `FrameCalc` / proof-tactic bloat so
`libleanqbe_phoas_jit.so` initializes cleanly inside an already-running `bin/lean` process via
`runtime_initialize_*` + bridge `meta_initialize_*`):

1. Exports `Std3Guard` + IR-preparation gates (`lk_phoas_jit_gate_elab_env_x64`,
   `lk_phoas_jit_gate_kernel_env_x64`) consumed by `test/lean_kernel/lk_phoas_jit_bridge.cpp`.
2. Compiles a `<= std3`-verified PHOAS `LeanQbe.T.Module` via compiled `FlatModule.ofModule` →
   `Spill.hints` → `compileModuleFlatTables` / `compileModuleGen` at `(x64Isa, x64LegalTarget, 8)`.
3. Verifies `abiClean` and `noEvexProg` (baseline AVX2 safety).
4. Assembles directly into x86-64 machine bytes using our verified `Amd64/AsmV2` assembler
   (`assembleX64With` + `pass1Layout` + `CodeImage.checkValid`, matching `assembleX64CodeImage`)
   and exports `lk_phoas_jit_compile_direct_x64`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Native.QbePhoasJitBridge

open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.Native
open LeanQbe.T.Native.QbePhoasJitBridge
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.Native

/-- Assemble a validated, relocation-free x86-64 `CodeImage` directly from `prog` via
`Amd64/AsmV2` (definitionally identical to `NativeBridge.assembleX64CodeImage`, without pulling
proof-only `Sound`/`FrameCalc` imports into the runtime JIT shared library). -/
@[expose] def assembleX64CodeImageFast (rc : RelaxChoices) (globals : List String)
    (prog : Kraken.X64.Program) : Except String CodeImage := do
  if rc.alignLoopHeaders then
    throw "assembleX64CodeImage: loop-header alignment disabled in minimal v2"
  let blob ← assembleX64With rc prog none
  let (lbls, _) ← pass1Layout rc prog
  if !(blob.bytes.size < 2 ^ 63) then
    throw "assembleX64CodeImage: code image exceeds 2^63 bytes"
  let entries ← globals.mapM fun g =>
    match lbls[g]? with
    | some off => Except.ok (g, off)
    | none => Except.error s!"assembleX64CodeImage: missing entry symbol '{g}'"
  ({ arch := .x86_64, text := blob.bytes, entries : CodeImage }).checkValid globals

/-- Compile and assemble a `ModuleSummary` (from compiled `FlatModule.ofModule`) targeting
x86-64 SysV ABI (`x64Isa`, `x64LegalTarget`), failing closed on any error. -/
def compileAndAssembleSummaryX64 (ms : ModuleSummary) (fnName : String)
    (cfg : OptConfig := OptConfig.o0) :
    Except String (CodeImage × Nat × FnSigInfo) := do
  let (dirs, _bounds, sigInfo) ←
    compileSummaryToDirs x64Isa x64LegalTarget x64Frame.raBytes ms fnName cfg
  if !abiClean dirs then
    throw s!"phoas-jit: x64 abiClean rejected compiled program for '{fnName}'"
  if !noEvexProg dirs then
    throw s!"phoas-jit: x64 noEvexProg rejected EVEX instruction for '{fnName}'"
  let img ← assembleX64CodeImageFast RelaxChoices.allRel32 [fnName] dirs
  let some entryOff := img.entry? fnName
    | throw s!"phoas-jit: missing entry offset for '{fnName}'"
  pure (img, entryOff, sigInfo)

/-- Compile and assemble a PHOAS `Module` directly via compiled `FlatModule.ofModule`. -/
def compileAndAssembleX64 (M : Module) (fnName : String)
    (cfg : OptConfig := OptConfig.o0) :
    Except String (CodeImage × Nat × FnSigInfo) :=
  compileAndAssembleSummaryX64 (ModuleSummary.ofModule M) fnName cfg

/-- Flattened C-ABI payload: `(textBytes, entryOff, arity, flags)`.
`flags` bit 0 (`1`): `is3ByteArray` (`(i64)^6 → i64`). -/
abbrev X64BridgePayload := ByteArray × Nat × Nat × Nat

/-- Direct `ModuleSummary` → x86-64 machine-code C-ABI entrypoint. -/
@[export lk_phoas_jit_compile_summary_x64]
def compileSummaryX64Export (ms : ModuleSummary) (fnName : String) (optLevel : UInt8) :
    Except String X64BridgePayload := do
  let (img, entryOff, sigInfo) ←
    compileAndAssembleSummaryX64 ms fnName (optConfigOfU8 optLevel)
  pure (img.text, entryOff, sigInfo.arity, if sigInfo.is3ByteArray then 1 else 0)

/-- Direct `Module` → compiled `FlatModule.ofModule` → x86-64 machine-code C-ABI entrypoint. -/
@[export lk_phoas_jit_compile_direct_x64]
def compileDirectX64Export (M : Module) (fnName : String) (optLevel : UInt8) :
    Except String X64BridgePayload :=
  compileSummaryX64Export (ModuleSummary.ofModule M) fnName optLevel

end LeanQbe.T.Amd64.Native.QbePhoasJitBridge

end

meta section

namespace LeanQbe.T.Amd64.Native.QbePhoasJitBridge

open Lean
open LeanQbe.T.Native.QbePhoasJitBridge

/-- `Std3Guard` + `EnvPinned` gate + IR environment preparer from `Lean.Environment`. -/
@[export lk_phoas_jit_gate_elab_env_x64]
def gateElabEnvX64Export (env : Environment) (modConst : Name) (reqQbe3 : UInt8)
    (envUid : UInt64) : IO (Except String (Environment × Name × Nat)) :=
  gateAndPrepareIrEnv env modConst (reqQbe3 != 0) none envUid

/-- `Std3Guard` + `EnvPinned` gate + IR environment preparer from `Lean.Kernel.Environment`. -/
@[export lk_phoas_jit_gate_kernel_env_x64]
def gateKernelEnvX64Export (kenv : Kernel.Environment) (modConst : Name) (reqQbe3 : UInt8)
    (envUid : UInt64) : IO (Except String (Environment × Name × Nat)) :=
  gateAndPrepareIrEnv (Environment.ofKernelEnv kenv) modConst (reqQbe3 != 0) none envUid

/-- Full Mode-V `evalQbe3Wp` gate (P0-1 `hwp` std3 proof gate + P0-2 `EnvPinned`/`Quot.init` +
P0-5 full-closure IR audit) from `Lean.Kernel.Environment` or `Lean.Environment`. -/
@[export lk_phoas_jit_gate_qbe3wp_env_x64]
def gateQbe3WpEnvX64Export (env : Environment) (modConst : Name)
    (hwpExpr expTyExpr : Lean.Expr) (envUid : UInt64) :
    IO (Except String (Environment × Name × Nat)) :=
  gateAndPrepareIrEnv env modConst true (some (hwpExpr, expTyExpr)) envUid

@[export lk_phoas_jit_gate_qbe3wp_kenv_x64]
def gateQbe3WpKenvX64Export (kenv : Kernel.Environment) (modConst : Name)
    (hwpExpr expTyExpr : Lean.Expr) (envUid : UInt64) :
    IO (Except String (Environment × Name × Nat)) :=
  gateAndPrepareIrEnv (Environment.ofKernelEnv kenv) modConst true
    (some (hwpExpr, expTyExpr)) envUid

end LeanQbe.T.Amd64.Native.QbePhoasJitBridge

end
