/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Baochip1xCorrectnessSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.BusModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.FabricM2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeInv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.ICacheCoh
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.ChipTraceSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xConcreteWitness
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndAddMul
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndSumArray
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import Lean

/-!
# Baochip-1x Milestone 4 End-to-End Silicon Correctness — Public Auditor Entrypoint
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEnd`)

**100% TCB-Free Public Interface:** Every theorem statement in this module depends **exclusively**
on:
- concrete RV32IM machine-code byte arrays (`addMul32Bytes`, `sumArray32Bytes`, `rv32NopPad16`),
- the Baochip-1x RTL / 11,548-FF silicon netlist definitions (`qBaochip1xSiliconWrap`,
  `Baochip1xSiliconCorrectness`, `SiliconStepEquiv`),
- hardware bus / SRAM / trace definitions (`VexCoreBusStep`, `QuartzChipClosedRun`,
  `SiliconChipClosedRun`, `ChipM2FabricCoupled`), and
- pure Lean arithmetic (`a * b + c`, `xs.foldl (· + ·) 0#32`).

**Zero** `Kraken.*` ISA semantics, **zero** LeanQBE compiler / IL / flat-IR / isel / assembler
definitions, **zero** `CoreStepGuard` / `PipeGhost` / `hNoEbreak`, and **zero** private bridge
modules appear anywhere in the transitive type closure of the 9 exported theorems — enforced at
compile time by the `run_meta` transitive dependency-closure audit at the end of this file.

## Exported Theorems (all strictly `<= std3`)
1. `bao1xVexCore_runs_addMul32_correct` — 3-clock-domain `VexCoreBusStep` (`a * b + c`)
2. `bao1xVexCore_runs_sumArray32_correct` — 3-clock-domain `VexCoreBusStep` (`xs.foldl (· + ·) 0`)
3. `bao1xQuartz_runs_addMul32_correct` — 11,548-FF whole-chip `QuartzChipClosedRun` (`a * b + c`)
4. `bao1xQuartz_runs_sumArray32_correct` — 11,548-FF whole-chip `QuartzChipClosedRun` (`sumArray32`)
5. `bao1xSilicon_runs_addMul32_correct` — synthesized gate-level netlist `SiliconChipClosedRun`
6. `bao1xSilicon_runs_sumArray32_correct` — synthesized gate-level netlist `SiliconChipClosedRun`
7. `bao1xSilicon_runs_addMul32_of_cert` — 1-line corollary from `Baochip1xSiliconCorrectness`
8. `bao1xSilicon_runs_sumArray32_of_cert` — 1-line corollary from `Baochip1xSiliconCorrectness`
9. `bao1x_endToEnd_nonvacuity_witness` — live 41-cycle `addMul32(6, 7, 0) = 42` + chip + array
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

/-! ## 1. Audit-Ready Public Layout & Execution Trace Bundles -/

/-- 16-byte RV32I `nop` (`addi x0, x0, 0 = 0x00000013`) fetch-prefetch padding appended after a
compiled machine-code image in M2 SRAM. -/
def rv32NopPad16 : ByteArray :=
  ByteArray.mk #[
    0x13, 0x00, 0x00, 0x00,
    0x13, 0x00, 0x00, 0x00,
    0x13, 0x00, 0x00, 0x00,
    0x13, 0x00, 0x00, 0x00
  ]

/-- Code-image placement and return-address hygiene in M2 SRAM: `baseAddr` is 4-byte aligned,
`img ++ rv32NopPad16` fits inside the M2 SRAM aperture, and `ra` is 4-byte aligned outside `img`. -/
def Bao1xCodeLayout (img : ByteArray) (baseAddr ra : BitVec 32) : Prop :=
  InM2Aperture baseAddr (img.size + 16) ∧
  baseAddr.toNat % 4 = 0 ∧
  ra.toNat % 4 = 0 ∧
  RaOutside32 baseAddr img.size ra

/-- ILP32 stack-frame placement in M2 SRAM: `sp0` is 16-byte aligned and `[sp0 - stackBytes, sp0)`
fits without underflow inside the M2 SRAM aperture. -/
def Bao1xStackLayout (sp0 : BitVec 32) (stackBytes : Nat) : Prop :=
  sp0.toNat % 16 = 0 ∧
  stackBytes ≤ sp0.toNat ∧
  InM2Aperture (sp0 - BitVec.ofNat 32 stackBytes) stackBytes

/-- Input array placement in M2 SRAM disjoint from `[sp0 - stackBytes, sp0)`, with `sp0 ∈ M2`. -/
def Bao1xArrayLayout (arrPtr sp0 : BitVec 32) (stackBytes : Nat) (xs : List (BitVec 32)) : Prop :=
  InM2Addr sp0 ∧
  InM2Aperture arrPtr (4 * xs.length) ∧
  (arrPtr.toNat + 4 * xs.length ≤ sp0.toNat - stackBytes ∨ sp0.toNat ≤ arrPtr.toNat)

/-- Clean `t`-cycle 3-clock-domain `VexCoreBusStep` execution starting at `baseAddr` with
`img ++ rv32NopPad16` loaded and returning to `ra` for the first time at cycle `t`. -/
def Bao1xVexCoreRun (img : ByteArray) (baseAddr ra : BitVec 32)
    (vs : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env : Nat → Bao1xBusEnvState) (inps : Nat → Core.VexCoreIn.interp) (t : Nat) : Prop :=
  Bao1xCleanVexEntry (img ++ rv32NopPad16) baseAddr (vs 0) (env 0) baseAddr ∧
  (Fetch.FetchStateRec.ofQ (cpuFetch qget((vs 0).1 .cpuAclk))).inc = 0#1 ∧
  ICacheNoTagError (qget((vs 0).1 .cpuAclk), (vs 0).2) ∧
  (∀ k < t, VexCoreBusStep (vs k) (env k) (inps k) (vs (k + 1)) (env (k + 1))) ∧
  (∀ k < t, qget((inps k) .ticks.tickAclkPos) = 1#1) ∧
  (∀ k < t, qget((inps k) .rst) = 0#1) ∧
  (∀ k < t,
    qget((vs k).1 .jtagTckPos.flowCcSrc.target) =
      qget((vs k).1 .debugAclk.jtagAclk.flowCcDst.buf0)) ∧
  (∀ k < t, absPc qget((vs k).1 .cpuAclk) ≠ ra) ∧
  absPc qget((vs t).1 .cpuAclk) = ra

/-- Clean `t`-cycle whole-chip 11,548-FF `QuartzChipClosedRun` execution starting at `baseAddr` with
`img ++ rv32NopPad16` loaded and returning to `ra` for the first time at cycle `t`. -/
def Bao1xQuartzChipRun (img : ByteArray) (baseAddr ra : BitVec 32)
    (q0 : Baochip1xState.interp) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat) : Prop :=
  let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
  Bao1xCleanChipEntry (img ++ rv32NopPad16) baseAddr (q0, ramTrace 0) (envTrace 0) baseAddr ∧
  (Fetch.FetchStateRec.ofQ (cpuFetch qget(q0.vexCore.cpuAclk))).inc = 0#1 ∧
  ICacheNoTagError (qget(q0.vexCore.cpuAclk), (ramTrace 0).cache) ∧
  Bao1xCleanPinSchedule inputs t ∧
  QuartzChipClosedRun q0 inputs ramTrace envTrace t ∧
  ChipM2FabricCoupled q0 inputs ramTrace envTrace coreEnv t ∧
  (∀ k < t,
    let _st := qBaochip1xSiliconWrap.stateAt q0 effIn k
    qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
      qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0)) ∧
  (∀ k < t, absPc qget((qBaochip1xSiliconWrap.stateAt q0 effIn k) .vexCore.cpuAclk) ≠ ra) ∧
  absPc qget((qBaochip1xSiliconWrap.stateAt q0 effIn t) .vexCore.cpuAclk) = ra

/-- Clean `t`-cycle synthesized 11,548-FF silicon gate-level netlist `SiliconChipClosedRun`
execution starting at `baseAddr` with `img ++ rv32NopPad16` loaded and returning to `ra` for the
first time at cycle `t`. -/
def Bao1xSiliconNetlistRun
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool)
    (img : ByteArray) (baseAddr ra : BitVec 32)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat) : Prop :=
  let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
  let q0 := unpackSiliconState hBij invBit a0
  Bao1xCleanChipEntry (img ++ rv32NopPad16) baseAddr (q0, ramTrace 0) (envTrace 0) baseAddr ∧
  (Fetch.FetchStateRec.ofQ (cpuFetch qget(q0.vexCore.cpuAclk))).inc = 0#1 ∧
  ICacheNoTagError (qget(q0.vexCore.cpuAclk), (ramTrace 0).cache) ∧
  Bao1xCleanPinSchedule inputs t ∧
  SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace t ∧
  ChipM2FabricCoupled q0 inputs ramTrace envTrace coreEnv t ∧
  (∀ k < t,
    let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k)
    qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
      qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0)) ∧
  (∀ k < t, siliconAbsPc hBij invBit (siliconStateAt siliconStep a0 effIn k) ≠ ra) ∧
  siliconAbsPc hBij invBit (siliconStateAt siliconStep a0 effIn t) = ra

end

public section

/-! ## 2. Exported End-to-End Hardware & Silicon Correctness Theorems (All 9, `<= std3`) -/

/-- **1. VexRiscv Core (`VexCoreBusStep`) — `addMul32` (`a * b + c`):**
Running `addMul32Bytes` on the 3-clock-domain VexRiscv core + 16 cache SRAMs + M2 bus returns
`a0 = a * b + c`, preserves `sp = sp0`, `x0 = 0`, all 12 callee-saved registers `s0..s11`,
`DebugAclkIdle`, and `codeMem`. -/
theorem bao1xVexCore_runs_addMul32_correct
    (baseAddr ra sp0 a b c : BitVec 32)
    (vs : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env : Nat → Bao1xBusEnvState) (inps : Nat → Core.VexCoreIn.interp) (t : Nat)
    (hCode : Bao1xCodeLayout addMul32Bytes baseAddr ra)
    (hStack : Bao1xStackLayout sp0 addMul32StackBound)
    (hRun : Bao1xVexCoreRun addMul32Bytes baseAddr ra vs env inps t)
    (hX0 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨10, by decide⟩ = a)
    (hA1 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨11, by decide⟩ = b)
    (hA2 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨12, by decide⟩ = c) :
    let regs0 := qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1
    let regsT := qvecGet (cpuRegFile qget((vs t).1 .cpuAclk)).2.2.1
    DebugAclkIdle qget((vs t).1 .debugAclk) ∧
    (env t).codeMem = (env 0).codeMem ∧
    regsT ⟨0, by decide⟩ = 0#32 ∧
    regsT ⟨10, by decide⟩ = a * b + c ∧
    regsT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ calleeSavedRegs, regsT r = regs0 r) :=
  addMul32_vexCore_bridge baseAddr ra sp0 a b c vs env inps t
    hRun.1 hRun.2.1 hRun.2.2.1 hCode.1 hCode.2.1 hCode.2.2.1 hCode.2.2.2
    hStack.1 hStack.2.1 hStack.2.2 hX0 hRa hSp hA0 hA1 hA2
    hRun.2.2.2.1 hRun.2.2.2.2.1 hRun.2.2.2.2.2.1 hRun.2.2.2.2.2.2.1
    hRun.2.2.2.2.2.2.2.1 hRun.2.2.2.2.2.2.2.2

/-- **2. VexRiscv Core (`VexCoreBusStep`) — `sumArray32` (`xs.foldl (· + ·) 0#32`):**
Running `sumArray32Bytes` on the 3-clock-domain VexRiscv core + 16 cache SRAMs + M2 bus returns
`a0 = xs.foldl (· + ·) 0#32`, preserves `sp = sp0`, `x0 = 0`, all 12 callee-saved registers
`s0..s11`, `DebugAclkIdle`, `codeMem`, and the input array `xs` in M2 memory. -/
theorem bao1xVexCore_runs_sumArray32_correct
    (baseAddr ra sp0 arrPtr : BitVec 32) (xs : List (BitVec 32))
    (vs : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env : Nat → Bao1xBusEnvState) (inps : Nat → Core.VexCoreIn.interp) (t : Nat)
    (hCode : Bao1xCodeLayout sumArray32Bytes baseAddr ra)
    (hStack : Bao1xStackLayout sp0 sumArray32StackBound)
    (hArr : Bao1xArrayLayout arrPtr sp0 sumArray32StackBound xs)
    (hRun : Bao1xVexCoreRun sumArray32Bytes baseAddr ra vs env inps t)
    (hArr0 : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs 0).1 .cpuAclk)) (env 0).extMem) arrPtr xs)
    (hX0 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨10, by decide⟩ = arrPtr)
    (hA1 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨11, by decide⟩ =
      BitVec.ofNat 32 xs.length) :
    let regs0 := qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1
    let regsT := qvecGet (cpuRegFile qget((vs t).1 .cpuAclk)).2.2.1
    let memT  := applyPendingDbusWrites (cpuDbusAxi qget((vs t).1 .cpuAclk)) (env t).extMem
    DebugAclkIdle qget((vs t).1 .debugAclk) ∧
    (env t).codeMem = (env 0).codeMem ∧
    regsT ⟨0, by decide⟩ = 0#32 ∧
    regsT ⟨10, by decide⟩ = xs.foldl (· + ·) 0#32 ∧
    regsT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ calleeSavedRegs, regsT r = regs0 r) ∧
    PhysMemHasWords32 memT arrPtr xs :=
  sumArray32_vexCore_bridge baseAddr ra sp0 arrPtr xs vs env inps t
    hRun.1 hRun.2.1 hRun.2.2.1 hCode.1 hCode.2.1 hCode.2.2.1 hCode.2.2.2
    hStack.1 hStack.2.1 hStack.2.2 hArr.1 hArr.2.1 hArr.2.2 hArr0 hX0 hRa hSp hA0 hA1
    hRun.2.2.2.1 hRun.2.2.2.2.1 hRun.2.2.2.2.2.1 hRun.2.2.2.2.2.2.1
    hRun.2.2.2.2.2.2.2.1 hRun.2.2.2.2.2.2.2.2

/-- **3. Whole-Chip Quartz RTL (`QuartzChipClosedRun`) — `addMul32` (`a * b + c`):**
Running `addMul32Bytes` on the full 5-clock-domain, 11,548-FF, 18-SRAM `qBaochip1xSiliconWrap`
SoC returns `a0 = a * b + c`, preserves `sp = sp0`, `x0 = 0`, all 12 callee-saved registers
`s0..s11`, `DebugAclkIdle`, and `debugResetSync = (0, 0)`. -/
theorem bao1xQuartz_runs_addMul32_correct
    (baseAddr ra sp0 a b c : BitVec 32)
    (q0 : Baochip1xState.interp) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat)
    (hCode : Bao1xCodeLayout addMul32Bytes baseAddr ra)
    (hStack : Bao1xStackLayout sp0 addMul32StackBound)
    (hRun : Bao1xQuartzChipRun addMul32Bytes baseAddr ra q0 inputs ramTrace envTrace coreEnv t)
    (hX0 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨10, by decide⟩ = a)
    (hA1 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨11, by decide⟩ = b)
    (hA2 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨12, by decide⟩ = c) :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let _stT := qBaochip1xSiliconWrap.stateAt q0 effIn t
    let regs0 := qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1
    let regsT := qvecGet (cpuRegFile qget(_stT.vexCore.cpuAclk)).2.2.1
    DebugAclkIdle qget(_stT.vexCore.debugAclk) ∧
    qget(_stT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    regsT ⟨0, by decide⟩ = 0#32 ∧
    regsT ⟨10, by decide⟩ = a * b + c ∧
    regsT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ calleeSavedRegs, regsT r = regs0 r) :=
  addMul32_quartz_bridge baseAddr ra sp0 a b c q0 inputs ramTrace envTrace coreEnv t
    hRun.1 hRun.2.1 hRun.2.2.1 hCode.1 hCode.2.1 hCode.2.2.1 hCode.2.2.2
    hStack.1 hStack.2.1 hStack.2.2 hX0 hRa hSp hA0 hA1 hA2
    hRun.2.2.2.1 hRun.2.2.2.2.1 hRun.2.2.2.2.2.1 hRun.2.2.2.2.2.2.1
    hRun.2.2.2.2.2.2.2.1 hRun.2.2.2.2.2.2.2.2

/-- **4. Whole-Chip Quartz RTL (`QuartzChipClosedRun`) — `sumArray32` (`xs.foldl (· + ·) 0`):**
Running `sumArray32Bytes` on the full 5-clock-domain, 11,548-FF, 18-SRAM `qBaochip1xSiliconWrap`
SoC returns `a0 = xs.foldl (· + ·) 0#32`, preserves `sp = sp0`, `x0 = 0`, all 12 callee-saved
registers `s0..s11`, `DebugAclkIdle`, `debugResetSync = (0, 0)`, and the input array `xs`. -/
theorem bao1xQuartz_runs_sumArray32_correct
    (baseAddr ra sp0 arrPtr : BitVec 32) (xs : List (BitVec 32))
    (q0 : Baochip1xState.interp) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat)
    (hCode : Bao1xCodeLayout sumArray32Bytes baseAddr ra)
    (hStack : Bao1xStackLayout sp0 sumArray32StackBound)
    (hArr : Bao1xArrayLayout arrPtr sp0 sumArray32StackBound xs)
    (hRun : Bao1xQuartzChipRun sumArray32Bytes baseAddr ra q0 inputs ramTrace envTrace coreEnv t)
    (hArr0 : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0.vexCore.cpuAclk)) (envTrace 0).extMem) arrPtr xs)
    (hX0 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨10, by decide⟩ = arrPtr)
    (hA1 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨11, by decide⟩ =
      BitVec.ofNat 32 xs.length) :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let _stT := qBaochip1xSiliconWrap.stateAt q0 effIn t
    let regs0 := qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1
    let regsT := qvecGet (cpuRegFile qget(_stT.vexCore.cpuAclk)).2.2.1
    let memT  := applyPendingDbusWrites (cpuDbusAxi qget(_stT.vexCore.cpuAclk)) (envTrace t).extMem
    DebugAclkIdle qget(_stT.vexCore.debugAclk) ∧
    qget(_stT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    regsT ⟨0, by decide⟩ = 0#32 ∧
    regsT ⟨10, by decide⟩ = xs.foldl (· + ·) 0#32 ∧
    regsT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ calleeSavedRegs, regsT r = regs0 r) ∧
    PhysMemHasWords32 memT arrPtr xs :=
  sumArray32_quartz_bridge baseAddr ra sp0 arrPtr xs q0 inputs ramTrace envTrace coreEnv t
    hRun.1 hRun.2.1 hRun.2.2.1 hCode.1 hCode.2.1 hCode.2.2.1 hCode.2.2.2
    hStack.1 hStack.2.1 hStack.2.2 hArr.1 hArr.2.1 hArr.2.2 hArr0 hX0 hRa hSp hA0 hA1
    hRun.2.2.2.1 hRun.2.2.2.2.1 hRun.2.2.2.2.2.1 hRun.2.2.2.2.2.2.1
    hRun.2.2.2.2.2.2.2.1 hRun.2.2.2.2.2.2.2.2

/-- **5. Synthesized Silicon Gate-Level Netlist (`SiliconChipClosedRun`) — `addMul32`:**
Running `addMul32Bytes` on the synthesized 11,548-FF TSMC 22nm Baochip-1x gate-level netlist
`siliconStep` (coupled to Quartz via `(hBij, hStep)`) returns `a0 = a * b + c` and preserves
`sp = sp0`, `x0 = 0`, all 12 callee-saved registers `s0..s11`, `DebugAclkIdle`, and
`debugResetSync = (0, 0)`. -/
theorem bao1xSilicon_runs_addMul32_correct
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    (baseAddr ra sp0 a b c : BitVec 32)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat)
    (hCode : Bao1xCodeLayout addMul32Bytes baseAddr ra)
    (hStack : Bao1xStackLayout sp0 addMul32StackBound)
    (hRun : Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      addMul32Bytes baseAddr ra a0 inputs ramTrace envTrace coreEnv t)
    (hX0 : siliconAbsReg hBij invBit a0 ⟨0, by decide⟩ = 0#32)
    (hRa : siliconAbsReg hBij invBit a0 ⟨1, by decide⟩ = ra)
    (hSp : siliconAbsReg hBij invBit a0 ⟨2, by decide⟩ = sp0)
    (hA0 : siliconAbsReg hBij invBit a0 ⟨10, by decide⟩ = a)
    (hA1 : siliconAbsReg hBij invBit a0 ⟨11, by decide⟩ = b)
    (hA2 : siliconAbsReg hBij invBit a0 ⟨12, by decide⟩ = c) :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let aT := siliconStateAt siliconStep a0 effIn t
    let _qT := unpackSiliconState hBij invBit aT
    DebugAclkIdle qget(_qT.vexCore.debugAclk) ∧
    qget(_qT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    siliconAbsReg hBij invBit aT ⟨0, by decide⟩ = 0#32 ∧
    siliconAbsReg hBij invBit aT ⟨10, by decide⟩ = a * b + c ∧
    siliconAbsReg hBij invBit aT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ calleeSavedRegs,
      siliconAbsReg hBij invBit aT r = siliconAbsReg hBij invBit a0 r) :=
  addMul32_silicon_bridge hBij invBit hStep baseAddr ra sp0 a b c a0 inputs ramTrace
    envTrace coreEnv t hRun.1 hRun.2.1 hRun.2.2.1 hCode.1 hCode.2.1 hCode.2.2.1 hCode.2.2.2
    hStack.1 hStack.2.1 hStack.2.2 hX0 hRa hSp hA0 hA1 hA2
    hRun.2.2.2.1 hRun.2.2.2.2.1 hRun.2.2.2.2.2.1 hRun.2.2.2.2.2.2.1
    hRun.2.2.2.2.2.2.2.1 hRun.2.2.2.2.2.2.2.2

/-- **6. Synthesized Silicon Gate-Level Netlist (`SiliconChipClosedRun`) — `sumArray32`:**
Running `sumArray32Bytes` on the synthesized 11,548-FF TSMC 22nm Baochip-1x gate-level netlist
`siliconStep` (coupled to Quartz via `(hBij, hStep)`) returns `a0 = xs.foldl (· + ·) 0#32` and
preserves `sp = sp0`, `x0 = 0`, all 12 callee-saved registers `s0..s11`, `DebugAclkIdle`,
`debugResetSync = (0, 0)`, and the input array `xs` in M2 memory. -/
theorem bao1xSilicon_runs_sumArray32_correct
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    (baseAddr ra sp0 arrPtr : BitVec 32) (xs : List (BitVec 32))
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat)
    (hCode : Bao1xCodeLayout sumArray32Bytes baseAddr ra)
    (hStack : Bao1xStackLayout sp0 sumArray32StackBound)
    (hArr : Bao1xArrayLayout arrPtr sp0 sumArray32StackBound xs)
    (hRun : Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      sumArray32Bytes baseAddr ra a0 inputs ramTrace envTrace coreEnv t)
    (hArr0 : PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0) (envTrace 0).extMem) arrPtr xs)
    (hX0 : siliconAbsReg hBij invBit a0 ⟨0, by decide⟩ = 0#32)
    (hRa : siliconAbsReg hBij invBit a0 ⟨1, by decide⟩ = ra)
    (hSp : siliconAbsReg hBij invBit a0 ⟨2, by decide⟩ = sp0)
    (hA0 : siliconAbsReg hBij invBit a0 ⟨10, by decide⟩ = arrPtr)
    (hA1 : siliconAbsReg hBij invBit a0 ⟨11, by decide⟩ = BitVec.ofNat 32 xs.length) :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let aT := siliconStateAt siliconStep a0 effIn t
    let _qT := unpackSiliconState hBij invBit aT
    let memT := applyPendingDbusWrites (siliconDbusAxiState hBij invBit aT) (envTrace t).extMem
    DebugAclkIdle qget(_qT.vexCore.debugAclk) ∧
    qget(_qT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    siliconAbsReg hBij invBit aT ⟨0, by decide⟩ = 0#32 ∧
    siliconAbsReg hBij invBit aT ⟨10, by decide⟩ = xs.foldl (· + ·) 0#32 ∧
    siliconAbsReg hBij invBit aT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ calleeSavedRegs,
      siliconAbsReg hBij invBit aT r = siliconAbsReg hBij invBit a0 r) ∧
    PhysMemHasWords32 memT arrPtr xs :=
  sumArray32_silicon_bridge hBij invBit hStep baseAddr ra sp0 arrPtr xs a0 inputs ramTrace
    envTrace coreEnv t hRun.1 hRun.2.1 hRun.2.2.1 hCode.1 hCode.2.1 hCode.2.2.1 hCode.2.2.2
    hStack.1 hStack.2.1 hStack.2.2 hArr.1 hArr.2.1 hArr.2.2 hArr0 hX0 hRa hSp hA0 hA1
    hRun.2.2.2.1 hRun.2.2.2.2.1 hRun.2.2.2.2.2.1 hRun.2.2.2.2.2.2.1
    hRun.2.2.2.2.2.2.2.1 hRun.2.2.2.2.2.2.2.2

/-- **7. Master Certificate Corollary (`Baochip1xSiliconCorrectness`) — `addMul32`:**
1-line instantiation of `bao1xSilicon_runs_addMul32_correct` directly from the auditor-facing
`Baochip1xSiliconCorrectness` silicon equivalence certificate. -/
theorem bao1xSilicon_runs_addMul32_of_cert
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (baseAddr ra sp0 a b c : BitVec 32)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat) :
    let hBij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let aT := siliconStateAt siliconStep a0 effIn t
    let _qT := unpackSiliconState hBij invBit aT
    Bao1xCodeLayout addMul32Bytes baseAddr ra →
    Bao1xStackLayout sp0 addMul32StackBound →
    Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      addMul32Bytes baseAddr ra a0 inputs ramTrace envTrace coreEnv t →
    siliconAbsReg hBij invBit a0 ⟨0, by decide⟩ = 0#32 →
    siliconAbsReg hBij invBit a0 ⟨1, by decide⟩ = ra →
    siliconAbsReg hBij invBit a0 ⟨2, by decide⟩ = sp0 →
    siliconAbsReg hBij invBit a0 ⟨10, by decide⟩ = a →
    siliconAbsReg hBij invBit a0 ⟨11, by decide⟩ = b →
    siliconAbsReg hBij invBit a0 ⟨12, by decide⟩ = c →
    DebugAclkIdle qget(_qT.vexCore.debugAclk) ∧
    qget(_qT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    siliconAbsReg hBij invBit aT ⟨0, by decide⟩ = 0#32 ∧
    siliconAbsReg hBij invBit aT ⟨10, by decide⟩ = a * b + c ∧
    siliconAbsReg hBij invBit aT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ calleeSavedRegs,
      siliconAbsReg hBij invBit aT r = siliconAbsReg hBij invBit a0 r) :=
  fun hCode hStack hRun hX0 hRa hSp hA0 hA1 hA2 =>
    addMul32_silicon_cert_bridge hCert baseAddr ra sp0 a b c a0 inputs ramTrace envTrace coreEnv t
      hRun.1 hRun.2.1 hRun.2.2.1 hCode.1 hCode.2.1 hCode.2.2.1 hCode.2.2.2
      hStack.1 hStack.2.1 hStack.2.2 hX0 hRa hSp hA0 hA1 hA2
      hRun.2.2.2.1 hRun.2.2.2.2.1 hRun.2.2.2.2.2.1 hRun.2.2.2.2.2.2.1
      hRun.2.2.2.2.2.2.2.1 hRun.2.2.2.2.2.2.2.2

/-- **8. Master Certificate Corollary (`Baochip1xSiliconCorrectness`) — `sumArray32`:**
1-line instantiation of `bao1xSilicon_runs_sumArray32_correct` directly from the auditor-facing
`Baochip1xSiliconCorrectness` silicon equivalence certificate. -/
theorem bao1xSilicon_runs_sumArray32_of_cert
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (baseAddr ra sp0 arrPtr : BitVec 32) (xs : List (BitVec 32))
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat) :
    let hBij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let aT := siliconStateAt siliconStep a0 effIn t
    let _qT := unpackSiliconState hBij invBit aT
    let memT := applyPendingDbusWrites (siliconDbusAxiState hBij invBit aT) (envTrace t).extMem
    Bao1xCodeLayout sumArray32Bytes baseAddr ra →
    Bao1xStackLayout sp0 sumArray32StackBound →
    Bao1xArrayLayout arrPtr sp0 sumArray32StackBound xs →
    Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      sumArray32Bytes baseAddr ra a0 inputs ramTrace envTrace coreEnv t →
    PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0) (envTrace 0).extMem) arrPtr xs →
    siliconAbsReg hBij invBit a0 ⟨0, by decide⟩ = 0#32 →
    siliconAbsReg hBij invBit a0 ⟨1, by decide⟩ = ra →
    siliconAbsReg hBij invBit a0 ⟨2, by decide⟩ = sp0 →
    siliconAbsReg hBij invBit a0 ⟨10, by decide⟩ = arrPtr →
    siliconAbsReg hBij invBit a0 ⟨11, by decide⟩ = BitVec.ofNat 32 xs.length →
    DebugAclkIdle qget(_qT.vexCore.debugAclk) ∧
    qget(_qT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    siliconAbsReg hBij invBit aT ⟨0, by decide⟩ = 0#32 ∧
    siliconAbsReg hBij invBit aT ⟨10, by decide⟩ = xs.foldl (· + ·) 0#32 ∧
    siliconAbsReg hBij invBit aT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ calleeSavedRegs,
      siliconAbsReg hBij invBit aT r = siliconAbsReg hBij invBit a0 r) ∧
    PhysMemHasWords32 memT arrPtr xs :=
  fun hCode hStack hArr hRun hArr0 hX0 hRa hSp hA0 hA1 =>
    sumArray32_silicon_cert_bridge hCert baseAddr ra sp0 arrPtr xs a0 inputs ramTrace envTrace
      coreEnv t hRun.1 hRun.2.1 hRun.2.2.1 hCode.1 hCode.2.1 hCode.2.2.1 hCode.2.2.2
      hStack.1 hStack.2.1 hStack.2.2 hArr.1 hArr.2.1 hArr.2.2 hArr0 hX0 hRa hSp hA0 hA1
      hRun.2.2.2.1 hRun.2.2.2.2.1 hRun.2.2.2.2.2.1 hRun.2.2.2.2.2.2.1
      hRun.2.2.2.2.2.2.2.1 hRun.2.2.2.2.2.2.2.2

/-- **9. Live Concrete Non-Vacuity Witness (41-Cycle `addMul32(6, 7, 0) = 42` + Chip + Array):**
Simultaneously witnesses:
1. A live 41-cycle `CoreBusStep` execution of `addMul32Bytes` on the Quartz VexRiscv core + 16
   cache SRAMs + M2 bus computing `a0 = 6 * 7 + 0 = 42#32`, preserving `sp`, `s0..s11`, `x0 = 0`,
   and returning to `ra`;
2. A live whole-chip `qBaochip1xSiliconWrap` entry step matching cycle 1 of the core trace; and
3. A live `sumArray32Bytes` 1-element (`[42#32]`) entry step on the VexRiscv core + 16 SRAMs. -/
theorem bao1x_endToEnd_nonvacuity_witness :
    (addMulCpuTrace 0 = qget(addMulCore0.cpuAclk) ∧
     addMulRamTrace 0 = addMulRams0 ∧
     addMulEnvTrace 0 = addMulBusEnv0 ∧
     CoreCleanPinSchedule addMulCpuInputs addMulCycles ∧
     DebugAclkIdle qget(addMulCore0.debugAclk) ∧
     coreInvConcrete.holds (addMulCpuTrace 0, addMulRamTrace 0) ∧
     PhysMemHasBytes (addMulEnvTrace 0).extMem addMulBaseAddr addMul32Bytes ∧
     absPc (addMulCpuTrace 0) = addMulBaseAddr ∧
     absReg (addMulCpuTrace 0) regA0 = 6#32 ∧
     absReg (addMulCpuTrace 0) regA1 = 7#32 ∧
     absReg (addMulCpuTrace 0) regA2 = 0#32 ∧
     absReg (addMulCpuTrace 0) regRa = addMulRa ∧
     absReg (addMulCpuTrace 0) regSp = addMulSp0 ∧
     (∀ t < addMulCycles,
       Invariants.CoreBridge.CoreWithRamsStep
         (addMulCpuTrace t, addMulRamTrace t) (addMulCpuInputs t)
         (addMulCpuTrace (t + 1), addMulRamTrace (t + 1)) ∧
       Bao1xBusEnvStep
         (busCmdOfCoreOut (cpuAclkStepFn (addMulCpuTrace t)
           (feedRamsToCpuAclk (addMulRamTrace t) (addMulCpuInputs t))).2)
         (addMulEnvTrace t) (addMulEnvTrace (t + 1)) ∧
       absPc (addMulCpuTrace t) ≠ addMulRa) ∧
     (∀ t ≤ addMulCycles,
       let _qT := qVexRiscvCore.stateAt addMulCore0 addMulEffVexInputs t
       qget(_qT.cpuAclk) = addMulCpuTrace t ∧
       DebugAclkIdle qget(_qT.debugAclk)) ∧
     absPc (addMulCpuTrace addMulCycles) = addMulRa ∧
     absReg (addMulCpuTrace addMulCycles) regA0 = 42#32 ∧
     absReg (addMulCpuTrace addMulCycles) regSp = addMulSp0 ∧
     absReg (addMulCpuTrace addMulCycles) regZero = 0#32 ∧
     (∀ r ∈ calleeSavedRegs,
       absReg (addMulCpuTrace addMulCycles) r = absReg (addMulCpuTrace 0) r) ∧
     (addMulEnvTrace addMulCycles).extMem.readWord32 0x6000_1ff0#32 = 42#32 ∧
     PhysMemHasBytes (addMulEnvTrace addMulCycles).extMem addMulBaseAddr addMul32Bytes) ∧
    (Bao1xCleanPins addMulChipIn0 ∧
     let res := qBaochip1xSiliconWrap.stepFn addMulChip0
       (feedRamsToBaochip1x addMulRams0 addMulChipIn0)
     qget(res.1 .vexCore.cpuAclk) = addMulCpuTrace 1 ∧
     DebugAclkIdle qget(res.1 .vexCore.debugAclk) ∧
     CacheRams16Step (projCmdsFromBaochip1xOut res.2) (addMulRamTrace 0) (addMulRamTrace 1)) ∧
    (let inp0 := feedCoreBusEnv sumArrBusEnv0 addMulBaseCpuIn
     let vexIn0 := CoreRefinesDispatch.feedRamsToVexCore sumArrRams0
       (feedVexCoreBusEnv sumArrBusEnv0 addMulBaseVexIn)
     CoreCleanPins inp0 ∧
     DebugAclkIdle qget(sumArrCore0.debugAclk) ∧
     coreInvConcrete.holds (qget(sumArrCore0.cpuAclk), sumArrRams0) ∧
     PhysMemHasBytes sumArrBusEnv0.extMem addMulBaseAddr sumArray32Bytes ∧
     PhysMemHasWords32 sumArrBusEnv0.extMem sumArrPtr [42#32] ∧
     absPc qget(sumArrCore0.cpuAclk) = addMulBaseAddr ∧
     absReg qget(sumArrCore0.cpuAclk) regA0 = sumArrPtr ∧
     absReg qget(sumArrCore0.cpuAclk) regA1 = 1#32 ∧
     Invariants.CoreBridge.CoreWithRamsStep (qget(sumArrCore0.cpuAclk), sumArrRams0) inp0
       (CpuAclkState.unpack sumArrCpuSt_1, sumArrRams1) ∧
     Bao1xBusEnvStep
       (busCmdOfCoreOut (cpuAclkStepFn qget(sumArrCore0.cpuAclk)
         (feedRamsToCpuAclk sumArrRams0 inp0)).2)
       sumArrBusEnv0 sumArrBusEnv0 ∧
     qget((qVexRiscvCore.stepFn sumArrCore0 vexIn0).1 .cpuAclk) =
       CpuAclkState.unpack sumArrCpuSt_1 ∧
     DebugAclkIdle qget((qVexRiscvCore.stepFn sumArrCore0 vexIn0).1 .debugAclk)) :=
  ⟨bao1x_core_exec_addMul32_witness,
   bao1x_chip_addMul32_entry_step,
   bao1x_core_sumArray32_1elem_entry_witness⟩

end

/-! ## 3. Compile-Time Transitive Dependency-Closure TCB Firewall Audit -/

/-- info:
TCB_FIREWALL_OK: 9 exported theorems audited, 0 forbidden transitive type dependencies
-/
#guard_msgs in
run_meta do
  let env ← Lean.getEnv
  let roots : List Lean.Name := [
    ``bao1xVexCore_runs_addMul32_correct,
    ``bao1xVexCore_runs_sumArray32_correct,
    ``bao1xQuartz_runs_addMul32_correct,
    ``bao1xQuartz_runs_sumArray32_correct,
    ``bao1xSilicon_runs_addMul32_correct,
    ``bao1xSilicon_runs_sumArray32_correct,
    ``bao1xSilicon_runs_addMul32_of_cert,
    ``bao1xSilicon_runs_sumArray32_of_cert,
    ``bao1x_endToEnd_nonvacuity_witness
  ]
  let forbidden : List String := [
    "Kraken.",
    "LeanQbe.T.IL",
    "LeanQbe.T.Flat",
    "LeanQbe.T.Module",
    "LeanQbe.T.WPLemmas",
    "LeanQbe.T.Rv32.Base",
    "LeanQbe.T.Rv32.Wp",
    "LeanQbe.T.Rv32.Isel",
    "LeanQbe.T.Rv32.Compile",
    "LeanQbe.T.Rv32.Assemble",
    "LeanQbe.T.Rv32.ByteSemBridge",
    "LeanQbe.T.Rv32.OracleRv32im",
    "LeanQbe.T.Rv32.Examples.SumArray32Spec",
    "LeanQbe.T.Rv32.Examples.CompiledBytes",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.DecodeBridge",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.DecodeDatapath",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.WbToKraken",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.CoreRefinesKraken",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Baochip1xRefinesKraken",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndCore",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndAddMul",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndSumArray",
    "LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xSumArrayDatapath"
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
        if p == "LeanQbe.T.Rv32.Examples.CompiledBytes" then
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

/-! ## 4. Strict Axiom Hygiene Audit (`<= std3`, All 9 Theorems) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xVexCore_runs_addMul32_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xVexCore_runs_addMul32_correct

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xVexCore_runs_sumArray32_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xVexCore_runs_sumArray32_correct

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xQuartz_runs_addMul32_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xQuartz_runs_addMul32_correct

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xQuartz_runs_sumArray32_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xQuartz_runs_sumArray32_correct

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xSilicon_runs_addMul32_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xSilicon_runs_addMul32_correct

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xSilicon_runs_sumArray32_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xSilicon_runs_sumArray32_correct

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xSilicon_runs_addMul32_of_cert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xSilicon_runs_addMul32_of_cert

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xSilicon_runs_sumArray32_of_cert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xSilicon_runs_sumArray32_of_cert

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1x_endToEnd_nonvacuity_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1x_endToEnd_nonvacuity_witness

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
