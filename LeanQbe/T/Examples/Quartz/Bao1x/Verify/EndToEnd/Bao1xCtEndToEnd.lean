/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CtMemEqual32BytesLiteral
public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Baochip1xCorrectnessSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.BusModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.FabricM2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeInv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.ICacheCoh
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.ChipTraceSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObsBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtChipLockstep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEnd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtConcreteWitness
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtEndToEndBridge
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import Lean

/-!
# Baochip-1x CT-3 End-to-End Constant-Time Silicon Proof — Public Auditor Entrypoint
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtEndToEnd`)

**100% TCB-Free Public Interface:** Every theorem statement in this module depends **exclusively**
on:
- concrete RV32IM machine-code byte arrays (`ctMemEqual32Bytes`, `addMul32Bytes`, `rv32NopPad16`),
- the Baochip-1x RTL / 11,548-FF silicon netlist definitions (`qBaochip1xSiliconWrap`,
  `Baochip1xSiliconCorrectness`, `SiliconStepEquiv`),
- hardware bus / SRAM / timing-observation definitions (`VexCoreBusStep`, `QuartzChipClosedRun`,
  `SiliconChipClosedRun`, `ChipM2FabricCoupled`, `CoreTimingObs`, `ChipTimingObs`,
  `coreTimingTrace`, `quartzChipTimingTrace`, `siliconChipTimingTrace`), and
- pure Lean arithmetic (`if xs == ys then 1#32 else 0#32`, `a * b + c`).

**Zero** `Kraken.*` ISA semantics, **zero** LeanQBE compiler / IL / flat-IR / CT-isel / assembler
definitions, **zero** `CoreStepGuard` / `PipeGhost` / `SpecExLeakAgree` / `hNoEbreak`, and **zero**
private bridge modules appear anywhere in the transitive type closure of the 6 exported theorems —
enforced at compile time by the `run_meta` transitive dependency-closure audit at the end of this
file.

## Exported Theorems (all strictly `<= std3`)
1. `bao1xVexCore_ct_memequal32_correct_and_ct` — 4,625-FF `VexCoreBusStep` correctness + CT
2. `bao1xQuartz_ct_memequal32_correct_and_ct` — 11,548-FF whole-chip `QuartzChipClosedRun` CT
3. `bao1xSilicon_ct_memequal32_correct_and_ct` — generic `(hBij, hStep)` gate-level silicon CT
4. `bao1xSilicon_ct_memequal32_of_cert` — 1-line `Baochip1xSiliconCorrectness` flagship CT theorem
5. `bao1xSilicon_ct_addMul32_of_cert` — 1-line `Baochip1xSiliconCorrectness` CT for `addMul32`
6. `bao1x_ct_endToEnd_nonvacuity_witness` — live 41-cycle `addMul32` + 242-cycle `ctMemEqual32`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Rv32.Examples
open LeanQbe.T.Examples.Quartz Elab Backend Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify SramModel CorrectnessSpec Specs.DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete Baochip1xRefinesRv32 Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

@[expose] public section

/-! ## 1. Audit-Ready Public Constant-Time Layout & Input Bundles -/

/-- ILP32 stack-frame placement in M2 SRAM for `ctMemEqual32` (96-byte frame + 32-byte caller
headroom `[sp0 - 96, sp0 + 32)`). -/
def Bao1xCtMemEqualStackLayout (sp0 : BitVec 32) : Prop :=
  sp0.toNat % 16 = 0 ∧
  ctMemEqual32StackBound ≤ sp0.toNat ∧
  InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128

/-- Two-buffer placement in M2 SRAM for `ctMemEqual32(xPtr, yPtr, n)`: both `[xPtr, xPtr + 4n)`
and `[yPtr, yPtr + 4n)` lie inside M2 SRAM disjoint from `[sp0 - 96, sp0)` (allowing arbitrary
aliasing between `xPtr` and `yPtr`). -/
def Bao1xCtMemEqualBufLayout (xPtr yPtr sp0 : BitVec 32) (n : Nat) : Prop :=
  InM2Aperture xPtr (4 * n) ∧
  InM2Aperture yPtr (4 * n) ∧
  (xPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ xPtr.toNat) ∧
  (yPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ yPtr.toNat)

/-- Initial register & memory agreement for a `ctMemEqual32` run on 32-bit word buffers
`(xs, ys)` of public length `n` at public `(xPtr, yPtr)`. -/
def Bao1xCtMemEqualInit (ra sp0 xPtr yPtr : BitVec 32) (n : Nat) (xs ys : List (BitVec 32))
    (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem) : Prop :=
  xs.length = n ∧
  ys.length = n ∧
  PhysMemHasWords32 mem0 xPtr xs ∧
  PhysMemHasWords32 mem0 yPtr ys ∧
  regs0 ⟨0, by decide⟩ = 0#32 ∧
  regs0 ⟨1, by decide⟩ = ra ∧
  regs0 ⟨2, by decide⟩ = sp0 ∧
  regs0 ⟨10, by decide⟩ = xPtr ∧
  regs0 ⟨11, by decide⟩ = yPtr ∧
  regs0 ⟨12, by decide⟩ = BitVec.ofNat 32 n

/-- Initial register setup for an `addMul32` run on secret triple `(a, b, c)`. -/
def Bao1xCtAddMulInit (ra sp0 a b c : BitVec 32) (regs0 : Fin 32 → BitVec 32) : Prop :=
  regs0 ⟨0, by decide⟩ = 0#32 ∧
  regs0 ⟨1, by decide⟩ = ra ∧
  regs0 ⟨2, by decide⟩ = sp0 ∧
  regs0 ⟨10, by decide⟩ = a ∧
  regs0 ⟨11, by decide⟩ = b ∧
  regs0 ⟨12, by decide⟩ = c

end

public section

/-! ## 2. Exported Whole-System Constant-Time Theorems (All 6, 100% TCB-Free, `<= std3`) -/

/-- **1. VexRiscv Core (`VexCoreBusStep`, 4,625 FF) — `ctMemEqual32` Correctness & Constant-Time:**
Running `ctMemEqual32Bytes` on two arbitrary secret buffer pairs `(xs₁, ys₁)` and `(xs₂, ys₂)` of
public length `n` at public `(xPtr, yPtr)` on the live 3-clock-domain VexRiscv core + 16 cache
SRAMs + M2 bus proves BOTH:
- **Exact hardware constant-time noninterference:** `t₁ = t₂` and bit-for-bit identical
  `coreTimingTrace` across all cycles (plus single-copy public hardware predictor existence), AND
- **Functional correctness on both runs:** `a0 = if xs == ys then 1#32 else 0#32`, `sp = sp0`,
  `x0 = 0`, all 12 callee-saved registers `s0..s11`, `DebugAclkIdle`, `codeMem`, and both input
  arrays preserved. -/
theorem bao1xVexCore_ct_memequal32_correct_and_ct
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (n : Nat)
    (xs₁ ys₁ xs₂ ys₂ : List (BitVec 32))
    (vs₁ vs₂ : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env₁ env₂ : Nat → Bao1xBusEnvState)
    (inps₁ inps₂ : Nat → Core.VexCoreIn.interp) (t₁ t₂ : Nat)
    (hCode : Bao1xCodeLayout ctMemEqual32Bytes baseAddr ra)
    (hStack : Bao1xCtMemEqualStackLayout sp0)
    (hBuf : Bao1xCtMemEqualBufLayout xPtr yPtr sp0 n)
    (hRun₁ : Bao1xVexCoreRun ctMemEqual32Bytes baseAddr ra vs₁ env₁ inps₁ t₁)
    (hRun₂ : Bao1xVexCoreRun ctMemEqual32Bytes baseAddr ra vs₂ env₂ inps₂ t₂)
    (hPub0 : Bao1xCtVexPubInit (vs₁ 0) (vs₂ 0) (env₁ 0) (env₂ 0))
    (hPubIn : Bao1xCtVexPubInputsEq vs₁ vs₂ env₁ env₂ inps₁ inps₂ (min t₁ t₂))
    (hDbgRstEq : ∀ k < min t₁ t₂, qget((inps₁ k) .debugReset) = qget((inps₂ k) .debugReset))
    (hInit₁ : Bao1xCtMemEqualInit ra sp0 xPtr yPtr n xs₁ ys₁
      (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1)
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₁ 0).1 .cpuAclk)) (env₁ 0).extMem))
    (hInit₂ : Bao1xCtMemEqualInit ra sp0 xPtr yPtr n xs₂ ys₂
      (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1)
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₂ 0).1 .cpuAclk)) (env₂ 0).extMem)) :
    let out₁ : Nat → VexCoreOut.interp := fun k =>
      (Core.qVexRiscvCore.stepFn (vs₁ k).1
        (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))).2
    let out₂ : Nat → VexCoreOut.interp := fun k =>
      (Core.qVexRiscvCore.stepFn (vs₂ k).1
        (feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (inps₂ k)))).2
    let regs₁0 := qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1
    let regs₁T := qvecGet (cpuRegFile qget((vs₁ t₁).1 .cpuAclk)).2.2.1
    let mem₁T  := applyPendingDbusWrites (cpuDbusAxi qget((vs₁ t₁).1 .cpuAclk)) (env₁ t₁).extMem
    let regs₂0 := qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1
    let regs₂T := qvecGet (cpuRegFile qget((vs₂ t₂).1 .cpuAclk)).2.2.1
    let mem₂T  := applyPendingDbusWrites (cpuDbusAxi qget((vs₂ t₂).1 .cpuAclk)) (env₂ t₂).extMem
    t₁ = t₂ ∧
    coreTimingTrace (fun k => qget((vs₁ k).1 .cpuAclk)) out₁ t₁ =
      coreTimingTrace (fun k => qget((vs₂ k).1 .cpuAclk)) out₂ t₂ ∧
    (∃ (hwCycles : Nat) (hwObs : List CoreTimingObs),
      t₁ = hwCycles ∧ t₂ = hwCycles ∧
      coreTimingTrace (fun k => qget((vs₁ k).1 .cpuAclk)) out₁ t₁ = hwObs ∧
      coreTimingTrace (fun k => qget((vs₂ k).1 .cpuAclk)) out₂ t₂ = hwObs) ∧
    (DebugAclkIdle qget((vs₁ t₁).1 .debugAclk) ∧ (env₁ t₁).codeMem = (env₁ 0).codeMem ∧
     regs₁T ⟨0, by decide⟩ = 0#32 ∧ regs₁T ⟨10, by decide⟩ = (if xs₁ == ys₁ then 1#32 else 0#32) ∧
     regs₁T ⟨2, by decide⟩ = sp0 ∧ (∀ r ∈ calleeSavedRegs, regs₁T r = regs₁0 r) ∧
     PhysMemHasWords32 mem₁T xPtr xs₁ ∧ PhysMemHasWords32 mem₁T yPtr ys₁) ∧
    (DebugAclkIdle qget((vs₂ t₂).1 .debugAclk) ∧ (env₂ t₂).codeMem = (env₂ 0).codeMem ∧
     regs₂T ⟨0, by decide⟩ = 0#32 ∧ regs₂T ⟨10, by decide⟩ = (if xs₂ == ys₂ then 1#32 else 0#32) ∧
     regs₂T ⟨2, by decide⟩ = sp0 ∧ (∀ r ∈ calleeSavedRegs, regs₂T r = regs₂0 r) ∧
     PhysMemHasWords32 mem₂T xPtr xs₂ ∧ PhysMemHasWords32 mem₂T yPtr ys₂) :=
  ctMemEqual32_ct_vexCore_bridge baseAddr ra sp0 xPtr yPtr n xs₁ ys₁ xs₂ ys₂ vs₁ vs₂ env₁ env₂
    inps₁ inps₂ t₁ t₂ hCode hStack.1 hStack.2.1 hStack.2.2 hInit₁.1 hInit₁.2.1 hInit₂.1 hInit₂.2.1
    hBuf.1 hBuf.2.1 hBuf.2.2.1 hBuf.2.2.2 hRun₁ hRun₂ hPub0 hPubIn hDbgRstEq
    hInit₁.2.2.1 hInit₁.2.2.2.1 hInit₂.2.2.1 hInit₂.2.2.2.1
    hInit₁.2.2.2.2.1 hInit₁.2.2.2.2.2.1 hInit₁.2.2.2.2.2.2.1
    hInit₁.2.2.2.2.2.2.2.1 hInit₁.2.2.2.2.2.2.2.2.1 hInit₁.2.2.2.2.2.2.2.2.2
    hInit₂.2.2.2.2.1 hInit₂.2.2.2.2.2.1 hInit₂.2.2.2.2.2.2.1
    hInit₂.2.2.2.2.2.2.2.1 hInit₂.2.2.2.2.2.2.2.2.1 hInit₂.2.2.2.2.2.2.2.2.2

/-- **2. Whole-Chip Quartz RTL (`QuartzChipClosedRun`, 11,548 FF) — `ctMemEqual32` CT:**
Running `ctMemEqual32Bytes` on the full 5-clock-domain, 11,548-FF, 18-SRAM `qBaochip1xSiliconWrap`
SoC across any two secret buffer pairs `(xs₁, ys₁)` and `(xs₂, ys₂)` proves exact functional
correctness AND **`t₁ = t₂ ∧ quartzChipTimingTrace₁ = quartzChipTimingTrace₂`**! -/
theorem bao1xQuartz_ct_memequal32_correct_and_ct
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (n : Nat)
    (xs₁ ys₁ xs₂ ys₂ : List (BitVec 32))
    (q0₁ q0₂ : Baochip1xState.interp)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState) (t₁ t₂ : Nat)
    (hCode : Bao1xCodeLayout ctMemEqual32Bytes baseAddr ra)
    (hStack : Bao1xCtMemEqualStackLayout sp0)
    (hBuf : Bao1xCtMemEqualBufLayout xPtr yPtr sp0 n)
    (hRun₁ : Bao1xQuartzChipRun ctMemEqual32Bytes baseAddr ra q0₁ inputs₁ ramTrace₁ envTrace₁
      coreEnv₁ t₁)
    (hRun₂ : Bao1xQuartzChipRun ctMemEqual32Bytes baseAddr ra q0₂ inputs₂ ramTrace₂ envTrace₂
      coreEnv₂ t₂)
    (hPub0 : Bao1xCtChipPubInit (q0₁, ramTrace₁ 0) (q0₂, ramTrace₂ 0) (envTrace₁ 0) (envTrace₂ 0))
    (hPubIn : Bao1xCtChipPubInputsEq q0₁ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂))
    (hInit₁ : Bao1xCtMemEqualInit ra sp0 xPtr yPtr n xs₁ ys₁
      (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1)
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₁.vexCore.cpuAclk)) (envTrace₁ 0).extMem))
    (hInit₂ : Bao1xCtMemEqualInit ra sp0 xPtr yPtr n xs₂ ys₂
      (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1)
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₂.vexCore.cpuAclk)) (envTrace₂ 0).extMem)) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let _st₁T := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t₁
    let _st₂T := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t₂
    let regs₁0 := qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1
    let regs₁T := qvecGet (cpuRegFile qget(_st₁T.vexCore.cpuAclk)).2.2.1
    let mem₁T :=
      applyPendingDbusWrites (cpuDbusAxi qget(_st₁T.vexCore.cpuAclk)) (envTrace₁ t₁).extMem
    let regs₂0 := qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1
    let regs₂T := qvecGet (cpuRegFile qget(_st₂T.vexCore.cpuAclk)).2.2.1
    let mem₂T :=
      applyPendingDbusWrites (cpuDbusAxi qget(_st₂T.vexCore.cpuAclk)) (envTrace₂ t₂).extMem
    t₁ = t₂ ∧
    quartzChipTimingTrace q0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      quartzChipTimingTrace q0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (DebugAclkIdle qget(_st₁T.vexCore.debugAclk) ∧
     qget(_st₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     regs₁T ⟨0, by decide⟩ = 0#32 ∧ regs₁T ⟨10, by decide⟩ = (if xs₁ == ys₁ then 1#32 else 0#32) ∧
     regs₁T ⟨2, by decide⟩ = sp0 ∧ (∀ r ∈ calleeSavedRegs, regs₁T r = regs₁0 r) ∧
     PhysMemHasWords32 mem₁T xPtr xs₁ ∧ PhysMemHasWords32 mem₁T yPtr ys₁) ∧
    (DebugAclkIdle qget(_st₂T.vexCore.debugAclk) ∧
     qget(_st₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     regs₂T ⟨0, by decide⟩ = 0#32 ∧ regs₂T ⟨10, by decide⟩ = (if xs₂ == ys₂ then 1#32 else 0#32) ∧
     regs₂T ⟨2, by decide⟩ = sp0 ∧ (∀ r ∈ calleeSavedRegs, regs₂T r = regs₂0 r) ∧
     PhysMemHasWords32 mem₂T xPtr xs₂ ∧ PhysMemHasWords32 mem₂T yPtr ys₂) :=
  ctMemEqual32_ct_quartz_bridge baseAddr ra sp0 xPtr yPtr n xs₁ ys₁ xs₂ ys₂ q0₁ q0₂
    inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ t₁ t₂
    hCode hStack.1 hStack.2.1 hStack.2.2 hInit₁.1 hInit₁.2.1 hInit₂.1 hInit₂.2.1
    hBuf.1 hBuf.2.1 hBuf.2.2.1 hBuf.2.2.2 hRun₁ hRun₂ hPub0 hPubIn
    hInit₁.2.2.1 hInit₁.2.2.2.1 hInit₂.2.2.1 hInit₂.2.2.2.1
    hInit₁.2.2.2.2.1 hInit₁.2.2.2.2.2.1 hInit₁.2.2.2.2.2.2.1
    hInit₁.2.2.2.2.2.2.2.1 hInit₁.2.2.2.2.2.2.2.2.1 hInit₁.2.2.2.2.2.2.2.2.2
    hInit₂.2.2.2.2.1 hInit₂.2.2.2.2.2.1 hInit₂.2.2.2.2.2.2.1
    hInit₂.2.2.2.2.2.2.2.1 hInit₂.2.2.2.2.2.2.2.2.1 hInit₂.2.2.2.2.2.2.2.2.2

/-- **3. Synthesized Gate-Level Silicon (`SiliconChipClosedRun`, 11,548 FF) — `ctMemEqual32` CT:**
Running `ctMemEqual32Bytes` on any synthesized 11,548-FF Baochip-1x gate-level silicon netlist
`siliconStep` coupled to Quartz via `(hBij, hStep)` proves exact functional correctness AND
**`t₁ = t₂ ∧ siliconChipTimingTrace₁ = siliconChipTimingTrace₂`**! -/
theorem bao1xSilicon_ct_memequal32_correct_and_ct
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (n : Nat)
    (xs₁ ys₁ xs₂ ys₂ : List (BitVec 32))
    (a0₁ a0₂ : BitVec Baochip1xState.size)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState) (t₁ t₂ : Nat)
    (hCode : Bao1xCodeLayout ctMemEqual32Bytes baseAddr ra)
    (hStack : Bao1xCtMemEqualStackLayout sp0)
    (hBuf : Bao1xCtMemEqualBufLayout xPtr yPtr sp0 n)
    (hRun₁ : Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      ctMemEqual32Bytes baseAddr ra a0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁)
    (hRun₂ : Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      ctMemEqual32Bytes baseAddr ra a0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂)
    (hPub0 : Bao1xCtSiliconPubInit hBij invBit a0₁ a0₂ (ramTrace₁ 0) (ramTrace₂ 0)
      (envTrace₁ 0) (envTrace₂ 0))
    (hPubIn : Bao1xCtChipPubInputsEq (unpackSiliconState hBij invBit a0₁)
      inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂))
    (hInit₁ : Bao1xCtMemEqualInit ra sp0 xPtr yPtr n xs₁ ys₁ (siliconAbsReg hBij invBit a0₁)
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₁) (envTrace₁ 0).extMem))
    (hInit₂ : Bao1xCtMemEqualInit ra sp0 xPtr yPtr n xs₂ ys₂ (siliconAbsReg hBij invBit a0₂)
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₂) (envTrace₂ 0).extMem)) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let a₁T := siliconStateAt siliconStep a0₁ eff₁ t₁
    let a₂T := siliconStateAt siliconStep a0₂ eff₂ t₂
    let _q₁T := unpackSiliconState hBij invBit a₁T
    let _q₂T := unpackSiliconState hBij invBit a₂T
    let mem₁T := applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₁T) (envTrace₁ t₁).extMem
    let mem₂T := applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₂T) (envTrace₂ t₂).extMem
    t₁ = t₂ ∧
    siliconChipTimingTrace siliconStep a0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      siliconChipTimingTrace siliconStep a0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (DebugAclkIdle qget(_q₁T.vexCore.debugAclk) ∧
     qget(_q₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₁T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₁T ⟨10, by decide⟩ = (if xs₁ == ys₁ then 1#32 else 0#32) ∧
     siliconAbsReg hBij invBit a₁T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₁T r = siliconAbsReg hBij invBit a0₁ r) ∧
     PhysMemHasWords32 mem₁T xPtr xs₁ ∧ PhysMemHasWords32 mem₁T yPtr ys₁) ∧
    (DebugAclkIdle qget(_q₂T.vexCore.debugAclk) ∧
     qget(_q₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₂T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₂T ⟨10, by decide⟩ = (if xs₂ == ys₂ then 1#32 else 0#32) ∧
     siliconAbsReg hBij invBit a₂T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₂T r = siliconAbsReg hBij invBit a0₂ r) ∧
     PhysMemHasWords32 mem₂T xPtr xs₂ ∧ PhysMemHasWords32 mem₂T yPtr ys₂) :=
  ctMemEqual32_ct_silicon_bridge hBij invBit hStep baseAddr ra sp0 xPtr yPtr n xs₁ ys₁ xs₂ ys₂
    a0₁ a0₂ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ t₁ t₂
    hCode hStack.1 hStack.2.1 hStack.2.2 hInit₁.1 hInit₁.2.1 hInit₂.1 hInit₂.2.1
    hBuf.1 hBuf.2.1 hBuf.2.2.1 hBuf.2.2.2 hRun₁ hRun₂ hPub0 hPubIn
    hInit₁.2.2.1 hInit₁.2.2.2.1 hInit₂.2.2.1 hInit₂.2.2.2.1
    hInit₁.2.2.2.2.1 hInit₁.2.2.2.2.2.1 hInit₁.2.2.2.2.2.2.1
    hInit₁.2.2.2.2.2.2.2.1 hInit₁.2.2.2.2.2.2.2.2.1 hInit₁.2.2.2.2.2.2.2.2.2
    hInit₂.2.2.2.2.1 hInit₂.2.2.2.2.2.1 hInit₂.2.2.2.2.2.2.1
    hInit₂.2.2.2.2.2.2.2.1 hInit₂.2.2.2.2.2.2.2.2.1 hInit₂.2.2.2.2.2.2.2.2.2

/-- **4. Flagship CT-3 Certificate Corollary (`Baochip1xSiliconCorrectness`) — `ctMemEqual32`:**
1-line instantiation directly from the master auditor-facing `Baochip1xSiliconCorrectness`
certificate proving functional correctness AND exact gate-level silicon timing noninterference
**`t₁ = t₂ ∧ siliconChipTimingTrace₁ = siliconChipTimingTrace₂`** on CEC-verified 11,548-FF
Baochip-1x silicon! -/
theorem bao1xSilicon_ct_memequal32_of_cert
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (n : Nat)
    (xs₁ ys₁ xs₂ ys₂ : List (BitVec 32))
    (a0₁ a0₂ : BitVec Baochip1xState.size)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState) (t₁ t₂ : Nat) :
    let hBij := Classical.choice hCert.bijection.2.2
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let a₁T := siliconStateAt siliconStep a0₁ eff₁ t₁
    let a₂T := siliconStateAt siliconStep a0₂ eff₂ t₂
    let _q₁T := unpackSiliconState hBij invBit a₁T
    let _q₂T := unpackSiliconState hBij invBit a₂T
    let mem₁T := applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₁T) (envTrace₁ t₁).extMem
    let mem₂T := applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₂T) (envTrace₂ t₂).extMem
    Bao1xCodeLayout ctMemEqual32Bytes baseAddr ra →
    Bao1xCtMemEqualStackLayout sp0 →
    Bao1xCtMemEqualBufLayout xPtr yPtr sp0 n →
    Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      ctMemEqual32Bytes baseAddr ra a0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁ →
    Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      ctMemEqual32Bytes baseAddr ra a0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂ →
    Bao1xCtSiliconPubInit hBij invBit a0₁ a0₂ (ramTrace₁ 0) (ramTrace₂ 0)
      (envTrace₁ 0) (envTrace₂ 0) →
    Bao1xCtChipPubInputsEq (unpackSiliconState hBij invBit a0₁)
      inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂) →
    Bao1xCtMemEqualInit ra sp0 xPtr yPtr n xs₁ ys₁ (siliconAbsReg hBij invBit a0₁)
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₁) (envTrace₁ 0).extMem) →
    Bao1xCtMemEqualInit ra sp0 xPtr yPtr n xs₂ ys₂ (siliconAbsReg hBij invBit a0₂)
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₂) (envTrace₂ 0).extMem) →
    t₁ = t₂ ∧
    siliconChipTimingTrace siliconStep a0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      siliconChipTimingTrace siliconStep a0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (DebugAclkIdle qget(_q₁T.vexCore.debugAclk) ∧
     qget(_q₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₁T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₁T ⟨10, by decide⟩ = (if xs₁ == ys₁ then 1#32 else 0#32) ∧
     siliconAbsReg hBij invBit a₁T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₁T r = siliconAbsReg hBij invBit a0₁ r) ∧
     PhysMemHasWords32 mem₁T xPtr xs₁ ∧ PhysMemHasWords32 mem₁T yPtr ys₁) ∧
    (DebugAclkIdle qget(_q₂T.vexCore.debugAclk) ∧
     qget(_q₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₂T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₂T ⟨10, by decide⟩ = (if xs₂ == ys₂ then 1#32 else 0#32) ∧
     siliconAbsReg hBij invBit a₂T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₂T r = siliconAbsReg hBij invBit a0₂ r) ∧
     PhysMemHasWords32 mem₂T xPtr xs₂ ∧ PhysMemHasWords32 mem₂T yPtr ys₂) :=
  fun hCode hStack hBuf hRun₁ hRun₂ hPub0 hPubIn hInit₁ hInit₂ =>
    ctMemEqual32_ct_silicon_cert_bridge hCert baseAddr ra sp0 xPtr yPtr n xs₁ ys₁ xs₂ ys₂
      a0₁ a0₂ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ t₁ t₂
      hCode hStack.1 hStack.2.1 hStack.2.2 hInit₁.1 hInit₁.2.1 hInit₂.1 hInit₂.2.1
      hBuf.1 hBuf.2.1 hBuf.2.2.1 hBuf.2.2.2 hRun₁ hRun₂ hPub0 hPubIn
      hInit₁.2.2.1 hInit₁.2.2.2.1 hInit₂.2.2.1 hInit₂.2.2.2.1
      hInit₁.2.2.2.2.1 hInit₁.2.2.2.2.2.1 hInit₁.2.2.2.2.2.2.1
      hInit₁.2.2.2.2.2.2.2.1 hInit₁.2.2.2.2.2.2.2.2.1 hInit₁.2.2.2.2.2.2.2.2.2
      hInit₂.2.2.2.2.1 hInit₂.2.2.2.2.2.1 hInit₂.2.2.2.2.2.2.1
      hInit₂.2.2.2.2.2.2.2.1 hInit₂.2.2.2.2.2.2.2.2.1 hInit₂.2.2.2.2.2.2.2.2.2

/-- **5. Certificate Corollary (`Baochip1xSiliconCorrectness`) — `addMul32` Constant-Time:**
1-line instantiation directly from `Baochip1xSiliconCorrectness` proving `a0 = a * b + c` AND
exact gate-level silicon timing noninterference
**`t₁ = t₂ ∧ siliconChipTimingTrace₁ = siliconChipTimingTrace₂`** across any two secret input
triples `(a₁, b₁, c₁)` and `(a₂, b₂, c₂)`! -/
theorem bao1xSilicon_ct_addMul32_of_cert
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (baseAddr ra sp0 a₁ b₁ c₁ a₂ b₂ c₂ : BitVec 32)
    (a0₁ a0₂ : BitVec Baochip1xState.size)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState) (t₁ t₂ : Nat) :
    let hBij := Classical.choice hCert.bijection.2.2
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let a₁T := siliconStateAt siliconStep a0₁ eff₁ t₁
    let a₂T := siliconStateAt siliconStep a0₂ eff₂ t₂
    let _q₁T := unpackSiliconState hBij invBit a₁T
    let _q₂T := unpackSiliconState hBij invBit a₂T
    Bao1xCodeLayout addMul32Bytes baseAddr ra →
    Bao1xStackLayout sp0 addMul32StackBound →
    Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      addMul32Bytes baseAddr ra a0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁ →
    Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      addMul32Bytes baseAddr ra a0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂ →
    Bao1xCtSiliconPubInit hBij invBit a0₁ a0₂ (ramTrace₁ 0) (ramTrace₂ 0)
      (envTrace₁ 0) (envTrace₂ 0) →
    Bao1xCtChipPubInputsEq (unpackSiliconState hBij invBit a0₁)
      inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂) →
    Bao1xCtAddMulInit ra sp0 a₁ b₁ c₁ (siliconAbsReg hBij invBit a0₁) →
    Bao1xCtAddMulInit ra sp0 a₂ b₂ c₂ (siliconAbsReg hBij invBit a0₂) →
    t₁ = t₂ ∧
    siliconChipTimingTrace siliconStep a0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      siliconChipTimingTrace siliconStep a0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (DebugAclkIdle qget(_q₁T.vexCore.debugAclk) ∧
     qget(_q₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₁T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₁T ⟨10, by decide⟩ = a₁ * b₁ + c₁ ∧
     siliconAbsReg hBij invBit a₁T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₁T r = siliconAbsReg hBij invBit a0₁ r)) ∧
    (DebugAclkIdle qget(_q₂T.vexCore.debugAclk) ∧
     qget(_q₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₂T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₂T ⟨10, by decide⟩ = a₂ * b₂ + c₂ ∧
     siliconAbsReg hBij invBit a₂T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₂T r = siliconAbsReg hBij invBit a0₂ r)) :=
  fun hCode hStack hRun₁ hRun₂ hPub0 hPubIn hInit₁ hInit₂ =>
    addMul32_ct_silicon_cert_bridge hCert baseAddr ra sp0 a₁ b₁ c₁ a₂ b₂ c₂
      a0₁ a0₂ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ t₁ t₂
      hCode hStack hRun₁ hRun₂ hPub0 hPubIn
      hInit₁.1 hInit₁.2.1 hInit₁.2.2.1 hInit₁.2.2.2.1 hInit₁.2.2.2.2.1 hInit₁.2.2.2.2.2
      hInit₂.1 hInit₂.2.1 hInit₂.2.2.1 hInit₂.2.2.2.1 hInit₂.2.2.2.2.1 hInit₂.2.2.2.2.2

/-- **6. Live Two-Secret Constant-Time Non-Vacuity Witness (41-Cycle `addMul32` + 242-Cycle
`ctMemEqual32`):**
Simultaneously witnesses:
1. Live 41-cycle `VexCoreBusStep` execution of `addMul32Bytes` on `(6, 7, 0) → 42` vs
   `(13, 19, 5) → 252` with bit-for-bit identical `coreTimingTrace` across all 41 cycles; and
2. Live 242-cycle `VexCoreBusStep` execution of `ctMemEqual32Bytes` on
   `[0x12345678] == [0x12345678] → 1` vs `[0x12345678] != [0xdeadbeef] → 0` with bit-for-bit
   identical `coreTimingTrace` across all 242 cycles! -/
theorem bao1x_ct_endToEnd_nonvacuity_witness :
    (let vsA := ctVexStateTrace addMulCore0 addMulRamTrace addMulEnvTrace
     let vsB := ctVexStateTrace addMulBCore0 addMulBRamTrace addMulBEnvTrace
     let outsA := ctVexOutTrace addMulCore0 addMulRamTrace addMulEnvTrace
     let outsB := ctVexOutTrace addMulBCore0 addMulBRamTrace addMulBEnvTrace
     let obsTraceA := coreTimingTrace (fun t => qget((vsA t).1 .cpuAclk)) outsA addMulCycles
     let obsTraceB := coreTimingTrace (fun t => qget((vsB t).1 .cpuAclk)) outsB addMulCycles
     coreInvConcrete.holds (qget((vsA 0).1 .cpuAclk), (vsA 0).2) ∧
     coreInvConcrete.holds (qget((vsB 0).1 .cpuAclk), (vsB 0).2) ∧
     PhysMemHasBytes (addMulEnvTrace 0).extMem addMulBaseAddr addMul32Bytes ∧
     PhysMemHasBytes (addMulBEnvTrace 0).extMem addMulBaseAddr addMul32Bytes ∧
     absPc qget((vsA 0).1 .cpuAclk) = addMulBaseAddr ∧
     absPc qget((vsB 0).1 .cpuAclk) = addMulBaseAddr ∧
     absReg qget((vsA 0).1 .cpuAclk) regA0 = 6#32 ∧
     absReg qget((vsA 0).1 .cpuAclk) regA1 = 7#32 ∧
     absReg qget((vsA 0).1 .cpuAclk) regA2 = 0#32 ∧
     absReg qget((vsB 0).1 .cpuAclk) regA0 = 13#32 ∧
     absReg qget((vsB 0).1 .cpuAclk) regA1 = 19#32 ∧
     absReg qget((vsB 0).1 .cpuAclk) regA2 = 5#32 ∧
     (∀ t ≤ addMulCycles, DebugAclkIdle qget((vsA t).1 .debugAclk)) ∧
     (∀ t ≤ addMulCycles, DebugAclkIdle qget((vsB t).1 .debugAclk)) ∧
     (∀ t < addMulCycles,
       VexCoreBusStep (vsA t) (addMulEnvTrace t) addMulBaseVexIn
         (vsA (t + 1)) (addMulEnvTrace (t + 1)) ∧
       VexCoreBusStep (vsB t) (addMulBEnvTrace t) addMulBaseVexIn
         (vsB (t + 1)) (addMulBEnvTrace (t + 1)) ∧
       absPc qget((vsA t).1 .cpuAclk) ≠ addMulRa ∧
       absPc qget((vsB t).1 .cpuAclk) ≠ addMulRa) ∧
     absPc qget((vsA addMulCycles).1 .cpuAclk) = addMulRa ∧
     absPc qget((vsB addMulCycles).1 .cpuAclk) = addMulRa ∧
     absReg qget((vsA addMulCycles).1 .cpuAclk) regA0 = 42#32 ∧
     absReg qget((vsB addMulCycles).1 .cpuAclk) regA0 = 252#32 ∧
     absReg qget((vsA addMulCycles).1 .cpuAclk) regA0 ≠
       absReg qget((vsB addMulCycles).1 .cpuAclk) regA0 ∧
     absReg qget((vsA addMulCycles).1 .cpuAclk) regSp = addMulSp0 ∧
     absReg qget((vsB addMulCycles).1 .cpuAclk) regSp = addMulSp0 ∧
     absReg qget((vsA addMulCycles).1 .cpuAclk) regZero = 0#32 ∧
     absReg qget((vsB addMulCycles).1 .cpuAclk) regZero = 0#32 ∧
     (∀ r ∈ calleeSavedRegs,
       absReg qget((vsA addMulCycles).1 .cpuAclk) r = absReg qget((vsA 0).1 .cpuAclk) r ∧
       absReg qget((vsB addMulCycles).1 .cpuAclk) r = absReg qget((vsB 0).1 .cpuAclk) r) ∧
     (addMulEnvTrace addMulCycles).extMem.readWord32 0x6000_1ff0#32 = 42#32 ∧
     (addMulBEnvTrace addMulCycles).extMem.readWord32 0x6000_1ff0#32 = 252#32 ∧
     PhysMemHasBytes (addMulEnvTrace addMulCycles).extMem addMulBaseAddr addMul32Bytes ∧
     PhysMemHasBytes (addMulBEnvTrace addMulCycles).extMem addMulBaseAddr addMul32Bytes ∧
     obsTraceA = obsTraceB ∧
     obsTraceA.length = addMulCycles) ∧
    (let vsEq := ctVexStateTrace ctMemCore0 ctMemRamTraceEq ctMemEnvTraceEq
     let vsNeq := ctVexStateTrace ctMemCore0 ctMemRamTraceNeq ctMemEnvTraceNeq
     let outsEq := ctVexOutTrace ctMemCore0 ctMemRamTraceEq ctMemEnvTraceEq
     let outsNeq := ctVexOutTrace ctMemCore0 ctMemRamTraceNeq ctMemEnvTraceNeq
     let obsTraceEq := coreTimingTrace (fun t => qget((vsEq t).1 .cpuAclk)) outsEq ctMemCycles
     let obsTraceNeq := coreTimingTrace (fun t => qget((vsNeq t).1 .cpuAclk)) outsNeq ctMemCycles
     coreInvConcrete.holds (qget((vsEq 0).1 .cpuAclk), (vsEq 0).2) ∧
     coreInvConcrete.holds (qget((vsNeq 0).1 .cpuAclk), (vsNeq 0).2) ∧
     PhysMemHasBytes (ctMemEnvTraceEq 0).extMem addMulBaseAddr ctMemEqual32Bytes ∧
     PhysMemHasBytes (ctMemEnvTraceNeq 0).extMem addMulBaseAddr ctMemEqual32Bytes ∧
     PhysMemHasWords32 (ctMemEnvTraceEq 0).extMem ctMemXPtr [ctMemWordX] ∧
     PhysMemHasWords32 (ctMemEnvTraceEq 0).extMem ctMemYPtr [ctMemWordYEq] ∧
     PhysMemHasWords32 (ctMemEnvTraceNeq 0).extMem ctMemXPtr [ctMemWordX] ∧
     PhysMemHasWords32 (ctMemEnvTraceNeq 0).extMem ctMemYPtr [ctMemWordYNeq] ∧
     absPc qget((vsEq 0).1 .cpuAclk) = addMulBaseAddr ∧
     absReg qget((vsEq 0).1 .cpuAclk) regA0 = ctMemXPtr ∧
     absReg qget((vsEq 0).1 .cpuAclk) regA1 = ctMemYPtr ∧
     absReg qget((vsEq 0).1 .cpuAclk) regA2 = ctMemN ∧
     (∀ t ≤ ctMemCycles, DebugAclkIdle qget((vsEq t).1 .debugAclk)) ∧
     (∀ t ≤ ctMemCycles, DebugAclkIdle qget((vsNeq t).1 .debugAclk)) ∧
     (∀ t < ctMemCycles,
       VexCoreBusStep (vsEq t) (ctMemEnvTraceEq t) addMulBaseVexIn
         (vsEq (t + 1)) (ctMemEnvTraceEq (t + 1)) ∧
       VexCoreBusStep (vsNeq t) (ctMemEnvTraceNeq t) addMulBaseVexIn
         (vsNeq (t + 1)) (ctMemEnvTraceNeq (t + 1)) ∧
       absPc qget((vsEq t).1 .cpuAclk) ≠ addMulRa ∧
       absPc qget((vsNeq t).1 .cpuAclk) ≠ addMulRa) ∧
     absPc qget((vsEq ctMemCycles).1 .cpuAclk) = addMulRa ∧
     absPc qget((vsNeq ctMemCycles).1 .cpuAclk) = addMulRa ∧
     absReg qget((vsEq ctMemCycles).1 .cpuAclk) regA0 = 1#32 ∧
     absReg qget((vsNeq ctMemCycles).1 .cpuAclk) regA0 = 0#32 ∧
     absReg qget((vsEq ctMemCycles).1 .cpuAclk) regA0 ≠
       absReg qget((vsNeq ctMemCycles).1 .cpuAclk) regA0 ∧
     absReg qget((vsEq ctMemCycles).1 .cpuAclk) regSp = addMulSp0 ∧
     absReg qget((vsNeq ctMemCycles).1 .cpuAclk) regSp = addMulSp0 ∧
     absReg qget((vsEq ctMemCycles).1 .cpuAclk) regZero = 0#32 ∧
     absReg qget((vsNeq ctMemCycles).1 .cpuAclk) regZero = 0#32 ∧
     (∀ r ∈ calleeSavedRegs,
       absReg qget((vsEq ctMemCycles).1 .cpuAclk) r = absReg qget((vsEq 0).1 .cpuAclk) r ∧
       absReg qget((vsNeq ctMemCycles).1 .cpuAclk) r = absReg qget((vsNeq 0).1 .cpuAclk) r) ∧
     PhysMemHasBytes (ctMemEnvTraceEq ctMemCycles).extMem addMulBaseAddr ctMemEqual32Bytes ∧
     PhysMemHasBytes (ctMemEnvTraceNeq ctMemCycles).extMem addMulBaseAddr ctMemEqual32Bytes ∧
     PhysMemHasWords32 (ctMemEnvTraceEq ctMemCycles).extMem ctMemXPtr [ctMemWordX] ∧
     PhysMemHasWords32 (ctMemEnvTraceEq ctMemCycles).extMem ctMemYPtr [ctMemWordYEq] ∧
     PhysMemHasWords32 (ctMemEnvTraceNeq ctMemCycles).extMem ctMemXPtr [ctMemWordX] ∧
     PhysMemHasWords32 (ctMemEnvTraceNeq ctMemCycles).extMem ctMemYPtr [ctMemWordYNeq] ∧
     obsTraceEq = obsTraceNeq ∧
     obsTraceEq.length = ctMemCycles) :=
  ⟨bao1x_core_ct_addMul32_two_secret_witness, bao1x_core_ct_memequal32_two_secret_witness⟩

end

/-! ## 3. Compile-Time Transitive Dependency-Closure TCB Firewall Audit -/

/-- info:
TCB_FIREWALL_OK: 6 exported theorems audited, 0 forbidden transitive type dependencies
-/
#guard_msgs in
run_meta do
  let env ← Lean.getEnv
  let roots : List Lean.Name := [
    ``bao1xVexCore_ct_memequal32_correct_and_ct,
    ``bao1xQuartz_ct_memequal32_correct_and_ct,
    ``bao1xSilicon_ct_memequal32_correct_and_ct,
    ``bao1xSilicon_ct_memequal32_of_cert,
    ``bao1xSilicon_ct_addMul32_of_cert,
    ``bao1x_ct_endToEnd_nonvacuity_witness
  ]
  let forbidden : List String := [
    "Kraken.",
    "LeanQbe.T.IL",
    "LeanQbe.T.Flat",
    "LeanQbe.T.Module",
    "LeanQbe.T.WPLemmas",
    "LeanQbe.T.CT.",
    "LeanQbe.T.Rv32.Base",
    "LeanQbe.T.Rv32.Wp",
    "LeanQbe.T.Rv32.Isel",
    "LeanQbe.T.Rv32.Compile",
    "LeanQbe.T.Rv32.CtIsel",
    "LeanQbe.T.Rv32.CtCompile",
    "LeanQbe.T.Rv32.Assemble",
    "LeanQbe.T.Rv32.ByteSemBridge",
    "LeanQbe.T.Rv32.OracleRv32im",
    "LeanQbe.T.Rv32.Examples.SumArray32Spec",
    "LeanQbe.T.Rv32.Examples.CompiledBytes",
    "LeanQbe.T.Rv32.Examples.CtMemEqual32Spec",
    "LeanQbe.T.Rv32.Examples.CtMemEqual32Bytes",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.DecodeBridge",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.DecodeDatapath",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.WbToKraken",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.CoreRefinesKraken",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Baochip1xRefinesKraken",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtCoreRefines",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtRefinesKraken",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndCore",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndAddMul",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtMemEqualPolicy",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtMemEqualDatapath",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtAddMulPolicy",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtSpecExBridge",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtEndToEndBridge"
  ]
  let mut visited : Lean.NameSet := {}
  let mut queue : List Lean.Name := []
  for r in roots do
    let some ci := env.find? r | throwError "Missing root theorem {r}"
    for c in ci.type.getUsedConstants do
      if !visited.contains c then
        visited := visited.insert c
        queue := c :: queue
  let mut violations : List String := []
  while !queue.isEmpty do
    let c :: rest := queue | break
    queue := rest
    let s := c.toString
    let modStr : String :=
      match env.getModuleIdxFor? c with
      | some idx => (env.header.moduleNames[idx.toNat]!).toString
      | none => ""
    let isForbidden (name : String) : Bool :=
      forbidden.any fun p =>
        if p == "LeanQbe.T.Rv32.Examples.CompiledBytes" ||
           p == "LeanQbe.T.Rv32.Examples.CtMemEqual32Bytes" then
          name == p || name.startsWith (p ++ ".")
        else
          name.startsWith p
    if isForbidden s then
      violations := s :: violations
    if !modStr.isEmpty && isForbidden modStr then
      violations := s!"{s} (from {modStr})" :: violations
    if let some ci := env.find? c then
      for d in ci.type.getUsedConstants do
        if !visited.contains d then
          visited := visited.insert d
          queue := d :: queue
      if let some v := ci.value? then
        for d in v.getUsedConstants do
          if !visited.contains d then
            visited := visited.insert d
            queue := d :: queue
  if !violations.isEmpty then
    throwError "TCB_FIREWALL_VIOLATION: {violations}"
  Lean.logInfo (s!"TCB_FIREWALL_OK: {roots.length} exported theorems audited, " ++
    "0 forbidden transitive type dependencies")

/-! ## 4. Strict Axiom Hygiene Audit (`<= std3`, All 6 Theorems) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xVexCore_ct_memequal32_correct_and_ct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xVexCore_ct_memequal32_correct_and_ct

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xQuartz_ct_memequal32_correct_and_ct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xQuartz_ct_memequal32_correct_and_ct

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xSilicon_ct_memequal32_correct_and_ct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xSilicon_ct_memequal32_correct_and_ct

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xSilicon_ct_memequal32_of_cert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xSilicon_ct_memequal32_of_cert

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xSilicon_ct_addMul32_of_cert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xSilicon_ct_addMul32_of_cert

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1x_ct_endToEnd_nonvacuity_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1x_ct_endToEnd_nonvacuity_witness

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
