/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Rv32.Examples.CtMemEqual32BytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xConcreteWitness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObsBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessAddMulB
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceEq
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceNeq
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessAddMulA
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemPre0
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemPre1
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemEq0
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemEq1
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemNeq0
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemNeq1
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import Lean

/-!
# Concrete Live-Bao1x Two-Secret Equal-Cycle Constant-Time Execution Witnesses
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtConcreteWitness`)

100% Kraken-free & compiler-free (`0` `Kraken.*` imports, `0` `LeanQbe.T.IL` imports, `0`
`import all`, strictly `<= std3`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings)
kernel-checked live hardware non-vacuity and constant-time witnesses directly on Baochip-1x
`Core.qVexRiscvCore` (`4,625` FF) coupled with `CacheRams16` and `Bao1xBusEnvState`
(`VexCoreBusStep`):

1. **`bao1x_core_ct_addMul32_two_secret_witness` (`addMul32Bytes`, 68 B / 17 instrs, 41 cycles):**
   - Run A `(6, 7, 0) → a0 = 42#32` vs Run B `(13, 19, 5) → a0 = 252#32`,
   - Both execute validly on live `VexCoreBusStep` in **exact 41 cycles**, with `42#32 ≠ 252#32`
     and **bit-for-bit identical `coreTimingTrace` across all 41 cycles `0..40`**.
2. **`bao1x_core_ct_memequal32_two_secret_witness` (`ctMemEqual32Bytes`, 408 B / 102 instrs,
   242 cycles):**
   - Run Eq `[0x12345678] == [0x12345678] → a0 = 1#32` vs Run Neq
     `[0x12345678] != [0xdeadbeef] → a0 = 0#32`,
   - Both execute validly on live `VexCoreBusStep` in **exact 242 cycles**, with `1#32 ≠ 0#32`
     and **bit-for-bit identical `coreTimingTrace` across all 242 cycles `0..241`**.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Rv32.Examples
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

local elab "kernel_rfl" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (α, lhs, _) := ty.consumeMData.eq? | throwError "kernel_rfl: expected Eq, got {ty}"
  let u ← Lean.Meta.getLevel α
  g.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) α lhs)

public section

/-! ## 1. Benchmark 1: `addMul32` Two-Secret Equal-Cycle Witness (41 Cycles) -/

private abbrev AmObsEq (t : Nat) : Prop :=
  coreTimingObsOfCoreOut (addMulCpuTrace t) (addMulAOutTrace t) =
  coreTimingObsOfCoreOut (addMulBCpuTrace t) (addMulBOutTrace t)

private abbrev CtObsEq (t : Nat) : Prop :=
  coreTimingObsOfCoreOut (ctMemCpuTraceEq t) (ctMemOutTraceEq t) =
  coreTimingObsOfCoreOut (ctMemCpuTraceNeq t) (ctMemOutTraceNeq t)

private abbrev obsIdle (wbF : BitVec 1) (wbP : BitVec 32) : CoreTimingObs :=
  CoreTimingObs.mk 0#1 0x00000000#32 5#3 0#1 0x00000000#32 0#8 0#3
    0#1 0x0#4 0#1 0#1 0x00000000#32 0#8 0#3 1#1 1#1 wbF wbP

private abbrev obsWr (awV : BitVec 1) (awA : BitVec 32) (awS : BitVec 3)
    (wV : BitVec 1) (wS : BitVec 4) (wL wbF : BitVec 1) (wbP : BitVec 32) : CoreTimingObs :=
  CoreTimingObs.mk 0#1 0x00000000#32 5#3 awV awA 0#8 awS
    wV wS wL 0#1 0x00000000#32 0#8 0#3 1#1 1#1 wbF wbP

private theorem amObsEq_of_lit (t : Nat) (o : CoreTimingObs)
    (hA : coreTimingObsOfCoreOut (addMulCpuTrace t) (addMulAOutTrace t) = o)
    (hB : coreTimingObsOfCoreOut (addMulBCpuTrace t) (addMulBOutTrace t) = o) :
    AmObsEq t :=
  hA.trans hB.symm

private theorem ctObsEq_of_lit (t : Nat) (o : CoreTimingObs)
    (hE : coreTimingObsOfCoreOut (ctMemCpuTraceEq t) (ctMemOutTraceEq t) = o)
    (hN : coreTimingObsOfCoreOut (ctMemCpuTraceNeq t) (ctMemOutTraceNeq t) = o) :
    CtObsEq t :=
  hE.trans hN.symm

private theorem addMul_obs_0 : AmObsEq 0 :=
  amObsEq_of_lit 0 (obsIdle 0#1 0x00000000#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_1 : AmObsEq 1 :=
  amObsEq_of_lit 1 (obsIdle 0#1 0x00000000#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_2 : AmObsEq 2 :=
  amObsEq_of_lit 2 (obsIdle 0#1 0x00000000#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_3 : AmObsEq 3 :=
  amObsEq_of_lit 3 (obsIdle 0#1 0x60000000#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_4 : AmObsEq 4 :=
  amObsEq_of_lit 4 (obsIdle 0#1 0x60000000#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_5 : AmObsEq 5 :=
  amObsEq_of_lit 5 (obsIdle 1#1 0x60000000#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_6 : AmObsEq 6 :=
  amObsEq_of_lit 6 (obsIdle 1#1 0x60000004#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_7 : AmObsEq 7 :=
  amObsEq_of_lit 7 (obsWr 1#1 0x60001ff4#32 2#3 1#1 0xf#4 1#1 1#1 0x60000008#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_8 : AmObsEq 8 :=
  amObsEq_of_lit 8 (obsWr 1#1 0x60001fe0#32 2#3 1#1 0xf#4 1#1 1#1 0x6000000c#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_9 : AmObsEq 9 :=
  amObsEq_of_lit 9 (obsWr 1#1 0x60001fe4#32 2#3 1#1 0xf#4 1#1 1#1 0x60000010#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_10 : AmObsEq 10 :=
  amObsEq_of_lit 10 (obsWr 1#1 0x60001fe8#32 2#3 1#1 0xf#4 1#1 1#1 0x60000014#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_11 : AmObsEq 11 :=
  amObsEq_of_lit 11 (obsIdle 1#1 0x60000018#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_12 : AmObsEq 12 :=
  amObsEq_of_lit 12 (obsIdle 0#1 0x6000001c#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_13 : AmObsEq 13 :=
  amObsEq_of_lit 13 (obsIdle 0#1 0x6000001c#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_14 : AmObsEq 14 :=
  amObsEq_of_lit 14 (obsIdle 1#1 0x6000001c#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_15 : AmObsEq 15 :=
  amObsEq_of_lit 15 (obsIdle 0#1 0x60000020#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_16 : AmObsEq 16 :=
  amObsEq_of_lit 16 (obsIdle 0#1 0x60000020#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_17 : AmObsEq 17 :=
  amObsEq_of_lit 17 (obsIdle 1#1 0x60000020#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_18 : AmObsEq 18 :=
  amObsEq_of_lit 18 (obsWr 1#1 0x60001fec#32 2#3 1#1 0xf#4 1#1 0#1 0x60000024#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_19 : AmObsEq 19 :=
  amObsEq_of_lit 19 (obsIdle 0#1 0x60000028#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_20 : AmObsEq 20 :=
  amObsEq_of_lit 20 (obsIdle 0#1 0x6000002c#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_21 : AmObsEq 21 :=
  amObsEq_of_lit 21 (obsIdle 0#1 0x6000002c#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_22 : AmObsEq 22 :=
  amObsEq_of_lit 22 (obsIdle 0#1 0x60000024#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_23 : AmObsEq 23 :=
  amObsEq_of_lit 23 (obsIdle 0#1 0x60000024#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_24 : AmObsEq 24 :=
  amObsEq_of_lit 24 (obsIdle 1#1 0x60000024#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_25 : AmObsEq 25 :=
  amObsEq_of_lit 25 (obsIdle 1#1 0x60000028#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_26 : AmObsEq 26 :=
  amObsEq_of_lit 26 (obsIdle 0#1 0x6000002c#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_27 : AmObsEq 27 :=
  amObsEq_of_lit 27 (obsIdle 0#1 0x6000002c#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_28 : AmObsEq 28 :=
  amObsEq_of_lit 28 (obsIdle 1#1 0x6000002c#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_29 : AmObsEq 29 :=
  amObsEq_of_lit 29 (obsIdle 1#1 0x60000030#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_30 : AmObsEq 30 :=
  amObsEq_of_lit 30 (obsWr 1#1 0x60001ff0#32 2#3 1#1 0xf#4 1#1 0#1 0x60000034#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_31 : AmObsEq 31 :=
  amObsEq_of_lit 31 (obsIdle 0#1 0x60000038#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_32 : AmObsEq 32 :=
  amObsEq_of_lit 32 (obsIdle 0#1 0x6000003c#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_33 : AmObsEq 33 :=
  amObsEq_of_lit 33 (obsIdle 0#1 0x60000040#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_34 : AmObsEq 34 :=
  amObsEq_of_lit 34 (obsIdle 0#1 0x60000034#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_35 : AmObsEq 35 :=
  amObsEq_of_lit 35 (obsIdle 0#1 0x60000034#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_36 : AmObsEq 36 :=
  amObsEq_of_lit 36 (obsIdle 1#1 0x60000034#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_37 : AmObsEq 37 :=
  amObsEq_of_lit 37 (obsIdle 1#1 0x60000038#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_38 : AmObsEq 38 :=
  amObsEq_of_lit 38 (obsIdle 1#1 0x6000003c#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_39 : AmObsEq 39 :=
  amObsEq_of_lit 39 (obsIdle 0#1 0x60000040#32) (by kernel_rfl) (by kernel_rfl)
private theorem addMul_obs_40 : AmObsEq 40 :=
  amObsEq_of_lit 40 (obsIdle 1#1 0x60000040#32) (by kernel_rfl) (by kernel_rfl)

private theorem addMul_obs_eq_pointwise (t : Nat) (ht : t < addMulCycles) :
    AmObsEq t := by
  match t, ht with
  | 0, _ => exact addMul_obs_0
  | 1, _ => exact addMul_obs_1
  | 2, _ => exact addMul_obs_2
  | 3, _ => exact addMul_obs_3
  | 4, _ => exact addMul_obs_4
  | 5, _ => exact addMul_obs_5
  | 6, _ => exact addMul_obs_6
  | 7, _ => exact addMul_obs_7
  | 8, _ => exact addMul_obs_8
  | 9, _ => exact addMul_obs_9
  | 10, _ => exact addMul_obs_10
  | 11, _ => exact addMul_obs_11
  | 12, _ => exact addMul_obs_12
  | 13, _ => exact addMul_obs_13
  | 14, _ => exact addMul_obs_14
  | 15, _ => exact addMul_obs_15
  | 16, _ => exact addMul_obs_16
  | 17, _ => exact addMul_obs_17
  | 18, _ => exact addMul_obs_18
  | 19, _ => exact addMul_obs_19
  | 20, _ => exact addMul_obs_20
  | 21, _ => exact addMul_obs_21
  | 22, _ => exact addMul_obs_22
  | 23, _ => exact addMul_obs_23
  | 24, _ => exact addMul_obs_24
  | 25, _ => exact addMul_obs_25
  | 26, _ => exact addMul_obs_26
  | 27, _ => exact addMul_obs_27
  | 28, _ => exact addMul_obs_28
  | 29, _ => exact addMul_obs_29
  | 30, _ => exact addMul_obs_30
  | 31, _ => exact addMul_obs_31
  | 32, _ => exact addMul_obs_32
  | 33, _ => exact addMul_obs_33
  | 34, _ => exact addMul_obs_34
  | 35, _ => exact addMul_obs_35
  | 36, _ => exact addMul_obs_36
  | 37, _ => exact addMul_obs_37
  | 38, _ => exact addMul_obs_38
  | 39, _ => exact addMul_obs_39
  | 40, _ => exact addMul_obs_40
  | _ + 41, h => dsimp only [addMulCycles] at h; omega

/-- **Live Bao1x Two-Secret Equal-Cycle Constant-Time Witness (`addMul32`, 41 Cycles):**
Proves that Run A `(a, b, c) = (6, 7, 0) → a0 = 42#32` and Run B `(13, 19, 5) → a0 = 252#32`
both execute validly on live 3-clock-domain `VexCoreBusStep`
(`Core.qVexRiscvCore ⊗ CacheRams16 ⊗ Bao1xBusEnvState`) in **exact 41 cycles**, producing
distinct secret outputs (`42#32 ≠ 252#32`) with **bit-for-bit identical `coreTimingTrace` across
all 41 clock cycles `0..40`**. -/
theorem bao1x_core_ct_addMul32_two_secret_witness :
    let vsA := ctVexStateTrace addMulCore0 addMulRamTrace addMulEnvTrace
    let vsB := ctVexStateTrace addMulBCore0 addMulBRamTrace addMulBEnvTrace
    let outsA := ctVexOutTrace addMulCore0 addMulRamTrace addMulEnvTrace
    let outsB := ctVexOutTrace addMulBCore0 addMulBRamTrace addMulBEnvTrace
    let obsTraceA := coreTimingTrace (fun t => qget((vsA t).1 .cpuAclk)) outsA addMulCycles
    let obsTraceB := coreTimingTrace (fun t => qget((vsB t).1 .cpuAclk)) outsB addMulCycles
    -- Clean initial states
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
    -- Live 41-cycle VexCoreBusStep traces + DebugAclkIdle + non-early return
    (∀ t ≤ addMulCycles, DebugAclkIdle qget((vsA t).1 .debugAclk)) ∧
    (∀ t ≤ addMulCycles, DebugAclkIdle qget((vsB t).1 .debugAclk)) ∧
    (∀ t < addMulCycles,
      VexCoreBusStep (vsA t) (addMulEnvTrace t) addMulBaseVexIn
        (vsA (t + 1)) (addMulEnvTrace (t + 1)) ∧
      VexCoreBusStep (vsB t) (addMulBEnvTrace t) addMulBaseVexIn
        (vsB (t + 1)) (addMulBEnvTrace (t + 1)) ∧
      absPc qget((vsA t).1 .cpuAclk) ≠ addMulRa ∧
      absPc qget((vsB t).1 .cpuAclk) ≠ addMulRa) ∧
    -- Exact equal-cycle return at cycle 41 with distinct outputs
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
    -- Bit-for-bit identical physical CoreTimingObs trace across all 41 cycles
    obsTraceA = obsTraceB ∧
    obsTraceA.length = addMulCycles := by
  have hW := bao1x_core_exec_addMul32_witness
  have hCpuA0 : addMulCpuTrace 0 = qget(addMulCore0.cpuAclk) := hW.1
  have hRamA0 : addMulRamTrace 0 = addMulRams0 := hW.2.1
  have hRunA := vexCoreBusRun_of_cpuTrace addMulCore0 addMulCpuTrace addMulRamTrace
    addMulEnvTrace addMulAOutTrace addMulRa addMulCycles hCpuA0
    debugAclkQuiescentZero_default jtagTckQuiescent_default addMulA_cycle_all
  have hRunB := vexCoreBusRun_of_cpuTrace addMulBCore0 addMulBCpuTrace addMulBRamTrace
    addMulBEnvTrace addMulBOutTrace addMulRa addMulCycles addMulBCpuTrace_0_eq
    debugAclkQuiescentZero_default jtagTckQuiescent_default addMulB_cycle_all
  have hFinB := addMulB_final_regs
  have hRegsB0 := mkCleanCoreState_regs addMulBaseAddr addMulRa addMulSp0 13#32 19#32 5#32
  have hCpuA41 : qget((ctVexStateTrace addMulCore0 addMulRamTrace addMulEnvTrace
      addMulCycles).1 .cpuAclk) = addMulCpuTrace addMulCycles :=
    (hRunA.1 addMulCycles (Nat.le_refl _)).1
  have hCpuB41 : qget((ctVexStateTrace addMulBCore0 addMulBRamTrace addMulBEnvTrace
      addMulCycles).1 .cpuAclk) = addMulBCpuTrace addMulCycles :=
    (hRunB.1 addMulCycles (Nat.le_refl _)).1
  have hCpuA0v : qget((ctVexStateTrace addMulCore0 addMulRamTrace addMulEnvTrace 0).1 .cpuAclk) =
      addMulCpuTrace 0 := (hRunA.1 0 (Nat.zero_le _)).1
  have hCpuB0v : qget((ctVexStateTrace addMulBCore0 addMulBRamTrace addMulBEnvTrace 0).1 .cpuAclk) =
      addMulBCpuTrace 0 := (hRunB.1 0 (Nat.zero_le _)).1
  have hA0A : absReg (addMulCpuTrace addMulCycles) regA0 = 42#32 :=
    hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hObsEq :
      coreTimingTrace
        (fun t => qget((ctVexStateTrace addMulCore0 addMulRamTrace addMulEnvTrace t).1 .cpuAclk))
        (ctVexOutTrace addMulCore0 addMulRamTrace addMulEnvTrace) addMulCycles =
      coreTimingTrace
        (fun t => qget((ctVexStateTrace addMulBCore0 addMulBRamTrace addMulBEnvTrace t).1 .cpuAclk))
        (ctVexOutTrace addMulBCore0 addMulBRamTrace addMulBEnvTrace) addMulCycles := by
    rw [hRunA.2.2.2.2.2, hRunB.2.2.2.2.2]
    exact coreTimingTrace_eq_of_pointwise addMulCpuTrace addMulBCpuTrace
      addMulAOutTrace addMulBOutTrace addMulCycles addMul_obs_eq_pointwise
  refine ⟨?_, ?_, mkCodeMem_hasBytes addMulBaseAddr addMul32Bytes (by decide),
    mkCodeMem_hasBytes addMulBaseAddr addMul32Bytes (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun t ht => (hRunA.1 t ht).2, fun t ht => (hRunB.1 t ht).2, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, addMulB_final_extMem_result,
    hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, addMulB_final_extMem_hasBytes,
    hObsEq, ?_⟩
  · change coreInvConcrete.holds (qget(addMulCore0.cpuAclk), addMulRamTrace 0)
    rw [hRamA0]
    exact mkCleanCoreState_coreInvConcrete addMulBaseAddr addMulRa addMulSp0 6#32 7#32 0#32
      (by decide) addMulBaseAddr addMul32Bytes addMulCodeMem addMulStackLines
  · change coreInvConcrete.holds (qget(addMulBCore0.cpuAclk), addMulBRamTrace 0)
    rw [addMulBRamTrace_0_eq]
    exact mkCleanCoreState_coreInvConcrete addMulBaseAddr addMulRa addMulSp0 13#32 19#32 5#32
      (by decide) addMulBaseAddr addMul32Bytes addMulCodeMem addMulStackLines
  · exact mkCleanCoreState_absPc addMulBaseAddr addMulRa addMulSp0 6#32 7#32 0#32
  · exact mkCleanCoreState_absPc addMulBaseAddr addMulRa addMulSp0 13#32 19#32 5#32
  · exact (mkCleanCoreState_regs addMulBaseAddr addMulRa addMulSp0 6#32 7#32 0#32).2.2.2.1
  · exact (mkCleanCoreState_regs addMulBaseAddr addMulRa addMulSp0 6#32 7#32 0#32).2.2.2.2.1
  · exact (mkCleanCoreState_regs addMulBaseAddr addMulRa addMulSp0 6#32 7#32 0#32).2.2.2.2.2.1
  · exact hRegsB0.2.2.2.1
  · exact hRegsB0.2.2.2.2.1
  · exact hRegsB0.2.2.2.2.2.1
  · intro t ht
    exact ⟨hRunA.2.2.1 t ht, hRunB.2.2.1 t ht, hRunA.2.2.2.2.1 t ht, hRunB.2.2.2.2.1 t ht⟩
  · rw [hCpuA41]; exact hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hCpuB41]; exact hFinB.1
  · rw [hCpuA41]; exact hA0A
  · rw [hCpuB41]; exact hFinB.2.1
  · rw [hCpuA41, hCpuB41, hA0A, hFinB.2.1]; decide
  · rw [hCpuA41]; exact hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hCpuB41]; exact hFinB.2.2.1
  · rw [hCpuA41]; exact hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hCpuB41]; exact hFinB.2.2.2.1
  · intro r hr
    rw [hCpuA41, hCpuA0v, hCpuB41, hCpuB0v]
    refine ⟨hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r hr, ?_⟩
    have hB0 : absReg qget(addMulBCore0.cpuAclk) r = 0#32 := hRegsB0.2.2.2.2.2.2 r hr
    rw [addMulBCpuTrace_0_eq, hB0]; exact hFinB.2.2.2.2 r hr
  · simp [coreTimingTrace]

/-! ## 2. Benchmark 2: `ctMemEqual32(1)` Two-Secret Equal-Cycle Witness (242 Cycles) -/

private theorem ctMemEq_cycle_all (t : Nat) (ht : t < ctMemCycles) :
    CtCycleStep ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq addMulRa t := by
  by_cases h1 : t < 63
  · exact (ctMemPre0_all t (Nat.zero_le t) h1).1
  · by_cases h2 : t < 126
    · exact (ctMemPre1_all t (by omega) h2).1
    · by_cases h3 : t < 184
      · exact ctMemEq0_all t (by omega) h3
      · exact ctMemEq1_all t (by omega) ht

private theorem ctMemNeq_cycle_all (t : Nat) (ht : t < ctMemCycles) :
    CtCycleStep ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq addMulRa t := by
  by_cases h1 : t < 63
  · exact (ctMemPre0_all t (Nat.zero_le t) h1).2
  · by_cases h2 : t < 126
    · exact (ctMemPre1_all t (by omega) h2).2
    · by_cases h3 : t < 184
      · exact ctMemNeq0_all t (by omega) h3
      · exact ctMemNeq1_all t (by omega) ht

private theorem ctMem_obs_eq_of_common (t : Nat) (st : BitVec 4213) (out : BitVec 1118)
    (h1 : ctMemCpuTraceEq t = CpuAclkState.unpack st)
    (h2 : ctMemCpuTraceNeq t = CpuAclkState.unpack st)
    (h3 : ctMemOutTraceEq t = VexCoreOut.unpack out)
    (h4 : ctMemOutTraceNeq t = VexCoreOut.unpack out) :
    coreTimingObsOfCoreOut (ctMemCpuTraceEq t) (ctMemOutTraceEq t) =
    coreTimingObsOfCoreOut (ctMemCpuTraceNeq t) (ctMemOutTraceNeq t) := by
  rw [h1, h2, h3, h4]

private theorem ctMem_obs_eq_prefix (t : Nat) (ht : t < ctMemDivCycle) :
    coreTimingObsOfCoreOut (ctMemCpuTraceEq t) (ctMemOutTraceEq t) =
    coreTimingObsOfCoreOut (ctMemCpuTraceNeq t) (ctMemOutTraceNeq t) := by
  match t, ht with
  | 0, _ =>
    exact ctMem_obs_eq_of_common 0 ctMemPreCpuSt_0 ctMemPreOut_0
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 1, _ =>
    exact ctMem_obs_eq_of_common 1 ctMemPreCpuSt_1 ctMemPreOut_1
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 2, _ =>
    exact ctMem_obs_eq_of_common 2 ctMemPreCpuSt_2 ctMemPreOut_2
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 3, _ =>
    exact ctMem_obs_eq_of_common 3 ctMemPreCpuSt_3 ctMemPreOut_3
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 4, _ =>
    exact ctMem_obs_eq_of_common 4 ctMemPreCpuSt_4 ctMemPreOut_4
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 5, _ =>
    exact ctMem_obs_eq_of_common 5 ctMemPreCpuSt_5 ctMemPreOut_5
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 6, _ =>
    exact ctMem_obs_eq_of_common 6 ctMemPreCpuSt_6 ctMemPreOut_6
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 7, _ =>
    exact ctMem_obs_eq_of_common 7 ctMemPreCpuSt_7 ctMemPreOut_7
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 8, _ =>
    exact ctMem_obs_eq_of_common 8 ctMemPreCpuSt_8 ctMemPreOut_8
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 9, _ =>
    exact ctMem_obs_eq_of_common 9 ctMemPreCpuSt_9 ctMemPreOut_9
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 10, _ =>
    exact ctMem_obs_eq_of_common 10 ctMemPreCpuSt_10 ctMemPreOut_10
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 11, _ =>
    exact ctMem_obs_eq_of_common 11 ctMemPreCpuSt_11 ctMemPreOut_11
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 12, _ =>
    exact ctMem_obs_eq_of_common 12 ctMemPreCpuSt_12 ctMemPreOut_12
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 13, _ =>
    exact ctMem_obs_eq_of_common 13 ctMemPreCpuSt_13 ctMemPreOut_13
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 14, _ =>
    exact ctMem_obs_eq_of_common 14 ctMemPreCpuSt_14 ctMemPreOut_14
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 15, _ =>
    exact ctMem_obs_eq_of_common 15 ctMemPreCpuSt_15 ctMemPreOut_15
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 16, _ =>
    exact ctMem_obs_eq_of_common 16 ctMemPreCpuSt_16 ctMemPreOut_16
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 17, _ =>
    exact ctMem_obs_eq_of_common 17 ctMemPreCpuSt_17 ctMemPreOut_17
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 18, _ =>
    exact ctMem_obs_eq_of_common 18 ctMemPreCpuSt_18 ctMemPreOut_18
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 19, _ =>
    exact ctMem_obs_eq_of_common 19 ctMemPreCpuSt_19 ctMemPreOut_19
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 20, _ =>
    exact ctMem_obs_eq_of_common 20 ctMemPreCpuSt_20 ctMemPreOut_20
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 21, _ =>
    exact ctMem_obs_eq_of_common 21 ctMemPreCpuSt_21 ctMemPreOut_21
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 22, _ =>
    exact ctMem_obs_eq_of_common 22 ctMemPreCpuSt_22 ctMemPreOut_22
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 23, _ =>
    exact ctMem_obs_eq_of_common 23 ctMemPreCpuSt_23 ctMemPreOut_23
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 24, _ =>
    exact ctMem_obs_eq_of_common 24 ctMemPreCpuSt_24 ctMemPreOut_24
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 25, _ =>
    exact ctMem_obs_eq_of_common 25 ctMemPreCpuSt_25 ctMemPreOut_25
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 26, _ =>
    exact ctMem_obs_eq_of_common 26 ctMemPreCpuSt_26 ctMemPreOut_26
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 27, _ =>
    exact ctMem_obs_eq_of_common 27 ctMemPreCpuSt_27 ctMemPreOut_27
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 28, _ =>
    exact ctMem_obs_eq_of_common 28 ctMemPreCpuSt_28 ctMemPreOut_28
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 29, _ =>
    exact ctMem_obs_eq_of_common 29 ctMemPreCpuSt_29 ctMemPreOut_29
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 30, _ =>
    exact ctMem_obs_eq_of_common 30 ctMemPreCpuSt_30 ctMemPreOut_30
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 31, _ =>
    exact ctMem_obs_eq_of_common 31 ctMemPreCpuSt_31 ctMemPreOut_31
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 32, _ =>
    exact ctMem_obs_eq_of_common 32 ctMemPreCpuSt_32 ctMemPreOut_32
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 33, _ =>
    exact ctMem_obs_eq_of_common 33 ctMemPreCpuSt_33 ctMemPreOut_33
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 34, _ =>
    exact ctMem_obs_eq_of_common 34 ctMemPreCpuSt_34 ctMemPreOut_34
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 35, _ =>
    exact ctMem_obs_eq_of_common 35 ctMemPreCpuSt_35 ctMemPreOut_35
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 36, _ =>
    exact ctMem_obs_eq_of_common 36 ctMemPreCpuSt_36 ctMemPreOut_36
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 37, _ =>
    exact ctMem_obs_eq_of_common 37 ctMemPreCpuSt_37 ctMemPreOut_37
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 38, _ =>
    exact ctMem_obs_eq_of_common 38 ctMemPreCpuSt_38 ctMemPreOut_38
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 39, _ =>
    exact ctMem_obs_eq_of_common 39 ctMemPreCpuSt_39 ctMemPreOut_39
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 40, _ =>
    exact ctMem_obs_eq_of_common 40 ctMemPreCpuSt_40 ctMemPreOut_40
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 41, _ =>
    exact ctMem_obs_eq_of_common 41 ctMemPreCpuSt_41 ctMemPreOut_41
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 42, _ =>
    exact ctMem_obs_eq_of_common 42 ctMemPreCpuSt_42 ctMemPreOut_42
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 43, _ =>
    exact ctMem_obs_eq_of_common 43 ctMemPreCpuSt_43 ctMemPreOut_43
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 44, _ =>
    exact ctMem_obs_eq_of_common 44 ctMemPreCpuSt_44 ctMemPreOut_44
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 45, _ =>
    exact ctMem_obs_eq_of_common 45 ctMemPreCpuSt_45 ctMemPreOut_45
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 46, _ =>
    exact ctMem_obs_eq_of_common 46 ctMemPreCpuSt_46 ctMemPreOut_46
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 47, _ =>
    exact ctMem_obs_eq_of_common 47 ctMemPreCpuSt_47 ctMemPreOut_47
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 48, _ =>
    exact ctMem_obs_eq_of_common 48 ctMemPreCpuSt_48 ctMemPreOut_48
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 49, _ =>
    exact ctMem_obs_eq_of_common 49 ctMemPreCpuSt_49 ctMemPreOut_49
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 50, _ =>
    exact ctMem_obs_eq_of_common 50 ctMemPreCpuSt_50 ctMemPreOut_50
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 51, _ =>
    exact ctMem_obs_eq_of_common 51 ctMemPreCpuSt_51 ctMemPreOut_51
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 52, _ =>
    exact ctMem_obs_eq_of_common 52 ctMemPreCpuSt_52 ctMemPreOut_52
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 53, _ =>
    exact ctMem_obs_eq_of_common 53 ctMemPreCpuSt_53 ctMemPreOut_53
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 54, _ =>
    exact ctMem_obs_eq_of_common 54 ctMemPreCpuSt_54 ctMemPreOut_54
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 55, _ =>
    exact ctMem_obs_eq_of_common 55 ctMemPreCpuSt_55 ctMemPreOut_55
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 56, _ =>
    exact ctMem_obs_eq_of_common 56 ctMemPreCpuSt_56 ctMemPreOut_56
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 57, _ =>
    exact ctMem_obs_eq_of_common 57 ctMemPreCpuSt_57 ctMemPreOut_57
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 58, _ =>
    exact ctMem_obs_eq_of_common 58 ctMemPreCpuSt_58 ctMemPreOut_58
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 59, _ =>
    exact ctMem_obs_eq_of_common 59 ctMemPreCpuSt_59 ctMemPreOut_59
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 60, _ =>
    exact ctMem_obs_eq_of_common 60 ctMemPreCpuSt_60 ctMemPreOut_60
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 61, _ =>
    exact ctMem_obs_eq_of_common 61 ctMemPreCpuSt_61 ctMemPreOut_61
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 62, _ =>
    exact ctMem_obs_eq_of_common 62 ctMemPreCpuSt_62 ctMemPreOut_62
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 63, _ =>
    exact ctMem_obs_eq_of_common 63 ctMemPreCpuSt_63 ctMemPreOut_63
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 64, _ =>
    exact ctMem_obs_eq_of_common 64 ctMemPreCpuSt_64 ctMemPreOut_64
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 65, _ =>
    exact ctMem_obs_eq_of_common 65 ctMemPreCpuSt_65 ctMemPreOut_65
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 66, _ =>
    exact ctMem_obs_eq_of_common 66 ctMemPreCpuSt_66 ctMemPreOut_66
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 67, _ =>
    exact ctMem_obs_eq_of_common 67 ctMemPreCpuSt_67 ctMemPreOut_67
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 68, _ =>
    exact ctMem_obs_eq_of_common 68 ctMemPreCpuSt_68 ctMemPreOut_68
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 69, _ =>
    exact ctMem_obs_eq_of_common 69 ctMemPreCpuSt_69 ctMemPreOut_69
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 70, _ =>
    exact ctMem_obs_eq_of_common 70 ctMemPreCpuSt_70 ctMemPreOut_70
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 71, _ =>
    exact ctMem_obs_eq_of_common 71 ctMemPreCpuSt_71 ctMemPreOut_71
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 72, _ =>
    exact ctMem_obs_eq_of_common 72 ctMemPreCpuSt_72 ctMemPreOut_72
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 73, _ =>
    exact ctMem_obs_eq_of_common 73 ctMemPreCpuSt_73 ctMemPreOut_73
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 74, _ =>
    exact ctMem_obs_eq_of_common 74 ctMemPreCpuSt_74 ctMemPreOut_74
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 75, _ =>
    exact ctMem_obs_eq_of_common 75 ctMemPreCpuSt_75 ctMemPreOut_75
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 76, _ =>
    exact ctMem_obs_eq_of_common 76 ctMemPreCpuSt_76 ctMemPreOut_76
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 77, _ =>
    exact ctMem_obs_eq_of_common 77 ctMemPreCpuSt_77 ctMemPreOut_77
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 78, _ =>
    exact ctMem_obs_eq_of_common 78 ctMemPreCpuSt_78 ctMemPreOut_78
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 79, _ =>
    exact ctMem_obs_eq_of_common 79 ctMemPreCpuSt_79 ctMemPreOut_79
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 80, _ =>
    exact ctMem_obs_eq_of_common 80 ctMemPreCpuSt_80 ctMemPreOut_80
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 81, _ =>
    exact ctMem_obs_eq_of_common 81 ctMemPreCpuSt_81 ctMemPreOut_81
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 82, _ =>
    exact ctMem_obs_eq_of_common 82 ctMemPreCpuSt_82 ctMemPreOut_82
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 83, _ =>
    exact ctMem_obs_eq_of_common 83 ctMemPreCpuSt_83 ctMemPreOut_83
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 84, _ =>
    exact ctMem_obs_eq_of_common 84 ctMemPreCpuSt_84 ctMemPreOut_84
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 85, _ =>
    exact ctMem_obs_eq_of_common 85 ctMemPreCpuSt_85 ctMemPreOut_85
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 86, _ =>
    exact ctMem_obs_eq_of_common 86 ctMemPreCpuSt_86 ctMemPreOut_86
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 87, _ =>
    exact ctMem_obs_eq_of_common 87 ctMemPreCpuSt_87 ctMemPreOut_87
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 88, _ =>
    exact ctMem_obs_eq_of_common 88 ctMemPreCpuSt_88 ctMemPreOut_88
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 89, _ =>
    exact ctMem_obs_eq_of_common 89 ctMemPreCpuSt_89 ctMemPreOut_89
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 90, _ =>
    exact ctMem_obs_eq_of_common 90 ctMemPreCpuSt_90 ctMemPreOut_90
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 91, _ =>
    exact ctMem_obs_eq_of_common 91 ctMemPreCpuSt_91 ctMemPreOut_91
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 92, _ =>
    exact ctMem_obs_eq_of_common 92 ctMemPreCpuSt_92 ctMemPreOut_92
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 93, _ =>
    exact ctMem_obs_eq_of_common 93 ctMemPreCpuSt_93 ctMemPreOut_93
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 94, _ =>
    exact ctMem_obs_eq_of_common 94 ctMemPreCpuSt_94 ctMemPreOut_94
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 95, _ =>
    exact ctMem_obs_eq_of_common 95 ctMemPreCpuSt_95 ctMemPreOut_95
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 96, _ =>
    exact ctMem_obs_eq_of_common 96 ctMemPreCpuSt_96 ctMemPreOut_96
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 97, _ =>
    exact ctMem_obs_eq_of_common 97 ctMemPreCpuSt_97 ctMemPreOut_97
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 98, _ =>
    exact ctMem_obs_eq_of_common 98 ctMemPreCpuSt_98 ctMemPreOut_98
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 99, _ =>
    exact ctMem_obs_eq_of_common 99 ctMemPreCpuSt_99 ctMemPreOut_99
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 100, _ =>
    exact ctMem_obs_eq_of_common 100 ctMemPreCpuSt_100 ctMemPreOut_100
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 101, _ =>
    exact ctMem_obs_eq_of_common 101 ctMemPreCpuSt_101 ctMemPreOut_101
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 102, _ =>
    exact ctMem_obs_eq_of_common 102 ctMemPreCpuSt_102 ctMemPreOut_102
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 103, _ =>
    exact ctMem_obs_eq_of_common 103 ctMemPreCpuSt_103 ctMemPreOut_103
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 104, _ =>
    exact ctMem_obs_eq_of_common 104 ctMemPreCpuSt_104 ctMemPreOut_104
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 105, _ =>
    exact ctMem_obs_eq_of_common 105 ctMemPreCpuSt_105 ctMemPreOut_105
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 106, _ =>
    exact ctMem_obs_eq_of_common 106 ctMemPreCpuSt_106 ctMemPreOut_106
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 107, _ =>
    exact ctMem_obs_eq_of_common 107 ctMemPreCpuSt_107 ctMemPreOut_107
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 108, _ =>
    exact ctMem_obs_eq_of_common 108 ctMemPreCpuSt_108 ctMemPreOut_108
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 109, _ =>
    exact ctMem_obs_eq_of_common 109 ctMemPreCpuSt_109 ctMemPreOut_109
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 110, _ =>
    exact ctMem_obs_eq_of_common 110 ctMemPreCpuSt_110 ctMemPreOut_110
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 111, _ =>
    exact ctMem_obs_eq_of_common 111 ctMemPreCpuSt_111 ctMemPreOut_111
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 112, _ =>
    exact ctMem_obs_eq_of_common 112 ctMemPreCpuSt_112 ctMemPreOut_112
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 113, _ =>
    exact ctMem_obs_eq_of_common 113 ctMemPreCpuSt_113 ctMemPreOut_113
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 114, _ =>
    exact ctMem_obs_eq_of_common 114 ctMemPreCpuSt_114 ctMemPreOut_114
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 115, _ =>
    exact ctMem_obs_eq_of_common 115 ctMemPreCpuSt_115 ctMemPreOut_115
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 116, _ =>
    exact ctMem_obs_eq_of_common 116 ctMemPreCpuSt_116 ctMemPreOut_116
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 117, _ =>
    exact ctMem_obs_eq_of_common 117 ctMemPreCpuSt_117 ctMemPreOut_117
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 118, _ =>
    exact ctMem_obs_eq_of_common 118 ctMemPreCpuSt_118 ctMemPreOut_118
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 119, _ =>
    exact ctMem_obs_eq_of_common 119 ctMemPreCpuSt_119 ctMemPreOut_119
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 120, _ =>
    exact ctMem_obs_eq_of_common 120 ctMemPreCpuSt_120 ctMemPreOut_120
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 121, _ =>
    exact ctMem_obs_eq_of_common 121 ctMemPreCpuSt_121 ctMemPreOut_121
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 122, _ =>
    exact ctMem_obs_eq_of_common 122 ctMemPreCpuSt_122 ctMemPreOut_122
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 123, _ =>
    exact ctMem_obs_eq_of_common 123 ctMemPreCpuSt_123 ctMemPreOut_123
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 124, _ =>
    exact ctMem_obs_eq_of_common 124 ctMemPreCpuSt_124 ctMemPreOut_124
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | 125, _ =>
    exact ctMem_obs_eq_of_common 125 ctMemPreCpuSt_125 ctMemPreOut_125
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  | _ + 126, h => dsimp only [ctMemDivCycle] at h; omega

private theorem ctMem_obs_126 : CtObsEq 126 :=
  ctObsEq_of_lit 126 (obsIdle 0#1 0x60000118#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_127 : CtObsEq 127 :=
  ctObsEq_of_lit 127 (obsIdle 1#1 0x60000118#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_128 : CtObsEq 128 :=
  ctObsEq_of_lit 128 (obsIdle 1#1 0x6000011c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_129 : CtObsEq 129 :=
  ctObsEq_of_lit 129 (obsIdle 0#1 0x60000120#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_130 : CtObsEq 130 :=
  ctObsEq_of_lit 130 (obsIdle 0#1 0x60000120#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_131 : CtObsEq 131 :=
  ctObsEq_of_lit 131 (obsIdle 1#1 0x60000120#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_132 : CtObsEq 132 :=
  ctObsEq_of_lit 132 (obsIdle 0#1 0x60000124#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_133 : CtObsEq 133 :=
  ctObsEq_of_lit 133 (obsIdle 1#1 0x60000124#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_134 : CtObsEq 134 :=
  ctObsEq_of_lit 134 (obsIdle 1#1 0x60000128#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_135 : CtObsEq 135 :=
  ctObsEq_of_lit 135 (obsIdle 0#1 0x6000012c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_136 : CtObsEq 136 :=
  ctObsEq_of_lit 136 (obsIdle 0#1 0x6000012c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_137 : CtObsEq 137 :=
  ctObsEq_of_lit 137 (obsIdle 1#1 0x6000012c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_138 : CtObsEq 138 :=
  ctObsEq_of_lit 138 (obsIdle 0#1 0x60000130#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_139 : CtObsEq 139 :=
  ctObsEq_of_lit 139 (obsIdle 1#1 0x60000130#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_140 : CtObsEq 140 :=
  ctObsEq_of_lit 140 (obsIdle 1#1 0x60000134#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_141 : CtObsEq 141 :=
  ctObsEq_of_lit 141 (obsIdle 0#1 0x60000138#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_142 : CtObsEq 142 :=
  ctObsEq_of_lit 142 (obsIdle 0#1 0x60000138#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_143 : CtObsEq 143 :=
  ctObsEq_of_lit 143 (obsIdle 1#1 0x60000138#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_144 : CtObsEq 144 :=
  ctObsEq_of_lit 144 (obsIdle 0#1 0x6000013c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_145 : CtObsEq 145 :=
  ctObsEq_of_lit 145 (obsIdle 1#1 0x6000013c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_146 : CtObsEq 146 :=
  ctObsEq_of_lit 146 (obsIdle 1#1 0x60000140#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_147 : CtObsEq 147 :=
  ctObsEq_of_lit 147 (obsWr 1#1 0x60001fd8#32 2#3 1#1 0xf#4 1#1 1#1 0x60000144#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_148 : CtObsEq 148 :=
  ctObsEq_of_lit 148 (obsIdle 0#1 0x60000148#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_149 : CtObsEq 149 :=
  ctObsEq_of_lit 149 (obsIdle 0#1 0x6000014c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_150 : CtObsEq 150 :=
  ctObsEq_of_lit 150 (obsIdle 0#1 0x6000014c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_151 : CtObsEq 151 :=
  ctObsEq_of_lit 151 (obsIdle 0#1 0x6000014c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_152 : CtObsEq 152 :=
  ctObsEq_of_lit 152 (obsIdle 0#1 0x60000148#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_153 : CtObsEq 153 :=
  ctObsEq_of_lit 153 (obsIdle 1#1 0x60000148#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_154 : CtObsEq 154 :=
  ctObsEq_of_lit 154 (obsIdle 0#1 0x6000014c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_155 : CtObsEq 155 :=
  ctObsEq_of_lit 155 (obsIdle 0#1 0x6000014c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_156 : CtObsEq 156 :=
  ctObsEq_of_lit 156 (obsIdle 1#1 0x6000014c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_157 : CtObsEq 157 :=
  ctObsEq_of_lit 157 (obsIdle 1#1 0x60000150#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_158 : CtObsEq 158 :=
  ctObsEq_of_lit 158 (obsWr 1#1 0x60001fdc#32 2#3 1#1 0xf#4 1#1 1#1 0x60000154#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_159 : CtObsEq 159 :=
  ctObsEq_of_lit 159 (obsIdle 0#1 0x60000158#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_160 : CtObsEq 160 :=
  ctObsEq_of_lit 160 (obsIdle 0#1 0x6000015c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_161 : CtObsEq 161 :=
  ctObsEq_of_lit 161 (obsIdle 0#1 0x6000015c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_162 : CtObsEq 162 :=
  ctObsEq_of_lit 162 (obsIdle 0#1 0x6000015c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_163 : CtObsEq 163 :=
  ctObsEq_of_lit 163 (obsIdle 0#1 0x60000158#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_164 : CtObsEq 164 :=
  ctObsEq_of_lit 164 (obsIdle 1#1 0x60000158#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_165 : CtObsEq 165 :=
  ctObsEq_of_lit 165 (obsIdle 0#1 0x6000015c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_166 : CtObsEq 166 :=
  ctObsEq_of_lit 166 (obsIdle 0#1 0x6000015c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_167 : CtObsEq 167 :=
  ctObsEq_of_lit 167 (obsIdle 1#1 0x6000015c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_168 : CtObsEq 168 :=
  ctObsEq_of_lit 168 (obsIdle 1#1 0x60000160#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_169 : CtObsEq 169 :=
  ctObsEq_of_lit 169 (obsWr 1#1 0x60001fe0#32 2#3 1#1 0xf#4 1#1 1#1 0x60000164#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_170 : CtObsEq 170 :=
  ctObsEq_of_lit 170 (obsIdle 1#1 0x60000168#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_171 : CtObsEq 171 :=
  ctObsEq_of_lit 171 (obsIdle 0#1 0x6000016c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_172 : CtObsEq 172 :=
  ctObsEq_of_lit 172 (obsIdle 1#1 0x6000016c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_173 : CtObsEq 173 :=
  ctObsEq_of_lit 173 (obsIdle 1#1 0x60000170#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_174 : CtObsEq 174 :=
  ctObsEq_of_lit 174 (obsWr 1#1 0x60001fe4#32 2#3 1#1 0xf#4 1#1 0#1 0x60000174#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_175 : CtObsEq 175 :=
  ctObsEq_of_lit 175 (obsIdle 0#1 0x60000178#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_176 : CtObsEq 176 :=
  ctObsEq_of_lit 176 (obsIdle 0#1 0x60000178#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_177 : CtObsEq 177 :=
  ctObsEq_of_lit 177 (obsIdle 0#1 0x60000178#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_178 : CtObsEq 178 :=
  ctObsEq_of_lit 178 (obsIdle 0#1 0x60000174#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_179 : CtObsEq 179 :=
  ctObsEq_of_lit 179 (obsIdle 1#1 0x60000174#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_180 : CtObsEq 180 :=
  ctObsEq_of_lit 180 (obsIdle 0#1 0x60000178#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_181 : CtObsEq 181 :=
  ctObsEq_of_lit 181 (obsIdle 0#1 0x60000178#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_182 : CtObsEq 182 :=
  ctObsEq_of_lit 182 (obsIdle 1#1 0x60000178#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_183 : CtObsEq 183 :=
  ctObsEq_of_lit 183 (obsWr 1#1 0x60001fe8#32 2#3 1#1 0xf#4 1#1 1#1 0x6000017c#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_184 : CtObsEq 184 :=
  ctObsEq_of_lit 184 (obsIdle 0#1 0x60000180#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_185 : CtObsEq 185 :=
  ctObsEq_of_lit 185 (obsIdle 0#1 0x60000180#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_186 : CtObsEq 186 :=
  ctObsEq_of_lit 186 (obsIdle 1#1 0x60000180#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_187 : CtObsEq 187 :=
  ctObsEq_of_lit 187 (obsWr 1#1 0x60001fec#32 2#3 1#1 0xf#4 1#1 1#1 0x60000184#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_188 : CtObsEq 188 :=
  ctObsEq_of_lit 188 (obsIdle 0#1 0x60000188#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_189 : CtObsEq 189 :=
  ctObsEq_of_lit 189 (obsIdle 0#1 0x60000188#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_190 : CtObsEq 190 :=
  ctObsEq_of_lit 190 (obsIdle 1#1 0x60000188#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_191 : CtObsEq 191 :=
  ctObsEq_of_lit 191 (obsWr 1#1 0x60001fb4#32 2#3 1#1 0xf#4 1#1 1#1 0x6000018c#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_192 : CtObsEq 192 :=
  ctObsEq_of_lit 192 (obsIdle 0#1 0x60000190#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_193 : CtObsEq 193 :=
  ctObsEq_of_lit 193 (obsIdle 0#1 0x60000190#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_194 : CtObsEq 194 :=
  ctObsEq_of_lit 194 (obsIdle 1#1 0x60000190#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_195 : CtObsEq 195 :=
  ctObsEq_of_lit 195 (obsWr 1#1 0x60001fb8#32 2#3 1#1 0xf#4 1#1 1#1 0x60000194#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_196 : CtObsEq 196 :=
  ctObsEq_of_lit 196 (obsIdle 0#1 0x60000048#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_197 : CtObsEq 197 :=
  ctObsEq_of_lit 197 (obsIdle 1#1 0x60000048#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_198 : CtObsEq 198 :=
  ctObsEq_of_lit 198 (obsIdle 1#1 0x6000004c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_199 : CtObsEq 199 :=
  ctObsEq_of_lit 199 (obsIdle 0#1 0x60000050#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_200 : CtObsEq 200 :=
  ctObsEq_of_lit 200 (obsIdle 0#1 0x60000050#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_201 : CtObsEq 201 :=
  ctObsEq_of_lit 201 (obsIdle 1#1 0x60000050#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_202 : CtObsEq 202 :=
  ctObsEq_of_lit 202 (obsIdle 1#1 0x60000054#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_203 : CtObsEq 203 :=
  ctObsEq_of_lit 203 (obsWr 1#1 0x60001fbc#32 2#3 1#1 0xf#4 1#1 0#1 0x60000058#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_204 : CtObsEq 204 :=
  ctObsEq_of_lit 204 (obsIdle 0#1 0x6000005c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_205 : CtObsEq 205 :=
  ctObsEq_of_lit 205 (obsIdle 0#1 0x6000005c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_206 : CtObsEq 206 :=
  ctObsEq_of_lit 206 (obsIdle 0#1 0x6000005c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_207 : CtObsEq 207 :=
  ctObsEq_of_lit 207 (obsIdle 0#1 0x60000058#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_208 : CtObsEq 208 :=
  ctObsEq_of_lit 208 (obsIdle 1#1 0x60000058#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_209 : CtObsEq 209 :=
  ctObsEq_of_lit 209 (obsIdle 0#1 0x6000005c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_210 : CtObsEq 210 :=
  ctObsEq_of_lit 210 (obsIdle 0#1 0x6000005c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_211 : CtObsEq 211 :=
  ctObsEq_of_lit 211 (obsIdle 1#1 0x6000005c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_212 : CtObsEq 212 :=
  ctObsEq_of_lit 212 (obsIdle 1#1 0x60000060#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_213 : CtObsEq 213 :=
  ctObsEq_of_lit 213 (obsIdle 1#1 0x60000064#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_214 : CtObsEq 214 :=
  ctObsEq_of_lit 214 (obsIdle 0#1 0x60000068#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_215 : CtObsEq 215 :=
  ctObsEq_of_lit 215 (obsIdle 1#1 0x60000068#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_216 : CtObsEq 216 :=
  ctObsEq_of_lit 216 (obsIdle 1#1 0x6000006c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_217 : CtObsEq 217 :=
  ctObsEq_of_lit 217 (obsIdle 1#1 0x60000070#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_218 : CtObsEq 218 :=
  ctObsEq_of_lit 218 (obsWr 1#1 0x60001fc0#32 2#3 1#1 0xf#4 1#1 0#1 0x60000074#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_219 : CtObsEq 219 :=
  ctObsEq_of_lit 219 (obsIdle 0#1 0x60000078#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_220 : CtObsEq 220 :=
  ctObsEq_of_lit 220 (obsIdle 0#1 0x6000007c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_221 : CtObsEq 221 :=
  ctObsEq_of_lit 221 (obsIdle 0#1 0x60000080#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_222 : CtObsEq 222 :=
  ctObsEq_of_lit 222 (obsIdle 0#1 0x60000074#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_223 : CtObsEq 223 :=
  ctObsEq_of_lit 223 (obsIdle 1#1 0x60000074#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_224 : CtObsEq 224 :=
  ctObsEq_of_lit 224 (obsIdle 1#1 0x60000078#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_225 : CtObsEq 225 :=
  ctObsEq_of_lit 225 (obsIdle 1#1 0x6000007c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_226 : CtObsEq 226 :=
  ctObsEq_of_lit 226 (obsIdle 1#1 0x60000080#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_227 : CtObsEq 227 :=
  ctObsEq_of_lit 227 (obsIdle 1#1 0x60000084#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_228 : CtObsEq 228 :=
  ctObsEq_of_lit 228 (obsIdle 1#1 0x60000088#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_229 : CtObsEq 229 :=
  ctObsEq_of_lit 229 (obsIdle 1#1 0x6000008c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_230 : CtObsEq 230 :=
  ctObsEq_of_lit 230 (obsIdle 1#1 0x60000090#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_231 : CtObsEq 231 :=
  ctObsEq_of_lit 231 (obsWr 1#1 0x60001fc4#32 2#3 1#1 0xf#4 1#1 0#1 0x60000094#32)
    (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_232 : CtObsEq 232 :=
  ctObsEq_of_lit 232 (obsIdle 0#1 0x60000098#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_233 : CtObsEq 233 :=
  ctObsEq_of_lit 233 (obsIdle 0#1 0x6000009c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_234 : CtObsEq 234 :=
  ctObsEq_of_lit 234 (obsIdle 0#1 0x600000a0#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_235 : CtObsEq 235 :=
  ctObsEq_of_lit 235 (obsIdle 0#1 0x60000094#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_236 : CtObsEq 236 :=
  ctObsEq_of_lit 236 (obsIdle 0#1 0x60000094#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_237 : CtObsEq 237 :=
  ctObsEq_of_lit 237 (obsIdle 1#1 0x60000094#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_238 : CtObsEq 238 :=
  ctObsEq_of_lit 238 (obsIdle 1#1 0x60000098#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_239 : CtObsEq 239 :=
  ctObsEq_of_lit 239 (obsIdle 1#1 0x6000009c#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_240 : CtObsEq 240 :=
  ctObsEq_of_lit 240 (obsIdle 0#1 0x600000a0#32) (by kernel_rfl) (by kernel_rfl)
private theorem ctMem_obs_241 : CtObsEq 241 :=
  ctObsEq_of_lit 241 (obsIdle 1#1 0x600000a0#32) (by kernel_rfl) (by kernel_rfl)

private theorem ctMem_obs_eq_suffix (t : Nat) (hlo : ctMemDivCycle ≤ t) (hhi : t < ctMemCycles) :
    CtObsEq t := by
  have hEq : t = 126 + (t - 126) := by dsimp only [ctMemDivCycle] at hlo; omega
  have hLt : t - 126 < 116 := by dsimp only [ctMemDivCycle, ctMemCycles] at hlo hhi; omega
  rw [hEq]
  generalize t - 126 = k at hLt ⊢
  match k, hLt with
  | 0, _ => exact ctMem_obs_126
  | 1, _ => exact ctMem_obs_127
  | 2, _ => exact ctMem_obs_128
  | 3, _ => exact ctMem_obs_129
  | 4, _ => exact ctMem_obs_130
  | 5, _ => exact ctMem_obs_131
  | 6, _ => exact ctMem_obs_132
  | 7, _ => exact ctMem_obs_133
  | 8, _ => exact ctMem_obs_134
  | 9, _ => exact ctMem_obs_135
  | 10, _ => exact ctMem_obs_136
  | 11, _ => exact ctMem_obs_137
  | 12, _ => exact ctMem_obs_138
  | 13, _ => exact ctMem_obs_139
  | 14, _ => exact ctMem_obs_140
  | 15, _ => exact ctMem_obs_141
  | 16, _ => exact ctMem_obs_142
  | 17, _ => exact ctMem_obs_143
  | 18, _ => exact ctMem_obs_144
  | 19, _ => exact ctMem_obs_145
  | 20, _ => exact ctMem_obs_146
  | 21, _ => exact ctMem_obs_147
  | 22, _ => exact ctMem_obs_148
  | 23, _ => exact ctMem_obs_149
  | 24, _ => exact ctMem_obs_150
  | 25, _ => exact ctMem_obs_151
  | 26, _ => exact ctMem_obs_152
  | 27, _ => exact ctMem_obs_153
  | 28, _ => exact ctMem_obs_154
  | 29, _ => exact ctMem_obs_155
  | 30, _ => exact ctMem_obs_156
  | 31, _ => exact ctMem_obs_157
  | 32, _ => exact ctMem_obs_158
  | 33, _ => exact ctMem_obs_159
  | 34, _ => exact ctMem_obs_160
  | 35, _ => exact ctMem_obs_161
  | 36, _ => exact ctMem_obs_162
  | 37, _ => exact ctMem_obs_163
  | 38, _ => exact ctMem_obs_164
  | 39, _ => exact ctMem_obs_165
  | 40, _ => exact ctMem_obs_166
  | 41, _ => exact ctMem_obs_167
  | 42, _ => exact ctMem_obs_168
  | 43, _ => exact ctMem_obs_169
  | 44, _ => exact ctMem_obs_170
  | 45, _ => exact ctMem_obs_171
  | 46, _ => exact ctMem_obs_172
  | 47, _ => exact ctMem_obs_173
  | 48, _ => exact ctMem_obs_174
  | 49, _ => exact ctMem_obs_175
  | 50, _ => exact ctMem_obs_176
  | 51, _ => exact ctMem_obs_177
  | 52, _ => exact ctMem_obs_178
  | 53, _ => exact ctMem_obs_179
  | 54, _ => exact ctMem_obs_180
  | 55, _ => exact ctMem_obs_181
  | 56, _ => exact ctMem_obs_182
  | 57, _ => exact ctMem_obs_183
  | 58, _ => exact ctMem_obs_184
  | 59, _ => exact ctMem_obs_185
  | 60, _ => exact ctMem_obs_186
  | 61, _ => exact ctMem_obs_187
  | 62, _ => exact ctMem_obs_188
  | 63, _ => exact ctMem_obs_189
  | 64, _ => exact ctMem_obs_190
  | 65, _ => exact ctMem_obs_191
  | 66, _ => exact ctMem_obs_192
  | 67, _ => exact ctMem_obs_193
  | 68, _ => exact ctMem_obs_194
  | 69, _ => exact ctMem_obs_195
  | 70, _ => exact ctMem_obs_196
  | 71, _ => exact ctMem_obs_197
  | 72, _ => exact ctMem_obs_198
  | 73, _ => exact ctMem_obs_199
  | 74, _ => exact ctMem_obs_200
  | 75, _ => exact ctMem_obs_201
  | 76, _ => exact ctMem_obs_202
  | 77, _ => exact ctMem_obs_203
  | 78, _ => exact ctMem_obs_204
  | 79, _ => exact ctMem_obs_205
  | 80, _ => exact ctMem_obs_206
  | 81, _ => exact ctMem_obs_207
  | 82, _ => exact ctMem_obs_208
  | 83, _ => exact ctMem_obs_209
  | 84, _ => exact ctMem_obs_210
  | 85, _ => exact ctMem_obs_211
  | 86, _ => exact ctMem_obs_212
  | 87, _ => exact ctMem_obs_213
  | 88, _ => exact ctMem_obs_214
  | 89, _ => exact ctMem_obs_215
  | 90, _ => exact ctMem_obs_216
  | 91, _ => exact ctMem_obs_217
  | 92, _ => exact ctMem_obs_218
  | 93, _ => exact ctMem_obs_219
  | 94, _ => exact ctMem_obs_220
  | 95, _ => exact ctMem_obs_221
  | 96, _ => exact ctMem_obs_222
  | 97, _ => exact ctMem_obs_223
  | 98, _ => exact ctMem_obs_224
  | 99, _ => exact ctMem_obs_225
  | 100, _ => exact ctMem_obs_226
  | 101, _ => exact ctMem_obs_227
  | 102, _ => exact ctMem_obs_228
  | 103, _ => exact ctMem_obs_229
  | 104, _ => exact ctMem_obs_230
  | 105, _ => exact ctMem_obs_231
  | 106, _ => exact ctMem_obs_232
  | 107, _ => exact ctMem_obs_233
  | 108, _ => exact ctMem_obs_234
  | 109, _ => exact ctMem_obs_235
  | 110, _ => exact ctMem_obs_236
  | 111, _ => exact ctMem_obs_237
  | 112, _ => exact ctMem_obs_238
  | 113, _ => exact ctMem_obs_239
  | 114, _ => exact ctMem_obs_240
  | 115, _ => exact ctMem_obs_241
  | _ + 116, h => omega

private theorem ctMem_obs_eq_pointwise (t : Nat) (ht : t < ctMemCycles) :
    coreTimingObsOfCoreOut (ctMemCpuTraceEq t) (ctMemOutTraceEq t) =
    coreTimingObsOfCoreOut (ctMemCpuTraceNeq t) (ctMemOutTraceNeq t) := by
  by_cases hpre : t < ctMemDivCycle
  · exact ctMem_obs_eq_prefix t hpre
  · exact ctMem_obs_eq_suffix t (by omega) ht

/-- **Live Bao1x Two-Secret Equal-Cycle Constant-Time Witness (`ctMemEqual32(1)`, 242 Cycles):**
Proves that Run Eq (`xs = [0x12345678#32], ys = [0x12345678#32] → a0 = 1#32`) and Run Neq
(`xs = [0x12345678#32], ys = [0xdeadbeef#32] → a0 = 0#32`) both execute the compiled 408-byte
RV32IM binary `ctMemEqual32Bytes` validly on live 3-clock-domain `VexCoreBusStep`
(`Core.qVexRiscvCore ⊗ CacheRams16 ⊗ Bao1xBusEnvState`) in the **exact same 242 clock cycles**,
producing distinct outputs (`1#32 ≠ 0#32`) with **bit-for-bit identical `coreTimingTrace` across
all 242 clock cycles `0..241`**. -/
theorem bao1x_core_ct_memequal32_two_secret_witness :
    let vsEq := ctVexStateTrace ctMemCore0 ctMemRamTraceEq ctMemEnvTraceEq
    let vsNeq := ctVexStateTrace ctMemCore0 ctMemRamTraceNeq ctMemEnvTraceNeq
    let outsEq := ctVexOutTrace ctMemCore0 ctMemRamTraceEq ctMemEnvTraceEq
    let outsNeq := ctVexOutTrace ctMemCore0 ctMemRamTraceNeq ctMemEnvTraceNeq
    let obsTraceEq := coreTimingTrace (fun t => qget((vsEq t).1 .cpuAclk)) outsEq ctMemCycles
    let obsTraceNeq := coreTimingTrace (fun t => qget((vsNeq t).1 .cpuAclk)) outsNeq ctMemCycles
    -- Clean initial states & secret input arrays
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
    -- Live 242-cycle VexCoreBusStep traces + DebugAclkIdle + non-early return
    (∀ t ≤ ctMemCycles, DebugAclkIdle qget((vsEq t).1 .debugAclk)) ∧
    (∀ t ≤ ctMemCycles, DebugAclkIdle qget((vsNeq t).1 .debugAclk)) ∧
    (∀ t < ctMemCycles,
      VexCoreBusStep (vsEq t) (ctMemEnvTraceEq t) addMulBaseVexIn
        (vsEq (t + 1)) (ctMemEnvTraceEq (t + 1)) ∧
      VexCoreBusStep (vsNeq t) (ctMemEnvTraceNeq t) addMulBaseVexIn
        (vsNeq (t + 1)) (ctMemEnvTraceNeq (t + 1)) ∧
      absPc qget((vsEq t).1 .cpuAclk) ≠ addMulRa ∧
      absPc qget((vsNeq t).1 .cpuAclk) ≠ addMulRa) ∧
    -- Exact equal-cycle return at cycle 242 with distinct outputs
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
    -- Bit-for-bit identical physical CoreTimingObs trace across all 242 cycles
    obsTraceEq = obsTraceNeq ∧
    obsTraceEq.length = ctMemCycles := by
  have hRunEq := vexCoreBusRun_of_cpuTrace ctMemCore0 ctMemCpuTraceEq ctMemRamTraceEq
    ctMemEnvTraceEq ctMemOutTraceEq addMulRa ctMemCycles ctMemCpuTraceEq_0_eq
    debugAclkQuiescentZero_default jtagTckQuiescent_default ctMemEq_cycle_all
  have hRunNeq := vexCoreBusRun_of_cpuTrace ctMemCore0 ctMemCpuTraceNeq ctMemRamTraceNeq
    ctMemEnvTraceNeq ctMemOutTraceNeq addMulRa ctMemCycles ctMemCpuTraceNeq_0_eq
    debugAclkQuiescentZero_default jtagTckQuiescent_default ctMemNeq_cycle_all
  have hFinEq := ctMemEq_final_regs
  have hFinNeq := ctMemNeq_final_regs
  have hRegs0 := mkCleanCoreState_regs addMulBaseAddr addMulRa addMulSp0 ctMemXPtr ctMemYPtr ctMemN
  have hCpuEqF : qget((ctVexStateTrace ctMemCore0 ctMemRamTraceEq ctMemEnvTraceEq
      ctMemCycles).1 .cpuAclk) = ctMemCpuTraceEq ctMemCycles :=
    (hRunEq.1 ctMemCycles (Nat.le_refl _)).1
  have hCpuNeqF : qget((ctVexStateTrace ctMemCore0 ctMemRamTraceNeq ctMemEnvTraceNeq
      ctMemCycles).1 .cpuAclk) = ctMemCpuTraceNeq ctMemCycles :=
    (hRunNeq.1 ctMemCycles (Nat.le_refl _)).1
  have hObsEq :
      coreTimingTrace
        (fun t => qget((ctVexStateTrace ctMemCore0 ctMemRamTraceEq ctMemEnvTraceEq t).1 .cpuAclk))
        (ctVexOutTrace ctMemCore0 ctMemRamTraceEq ctMemEnvTraceEq) ctMemCycles =
      coreTimingTrace
        (fun t => qget((ctVexStateTrace ctMemCore0 ctMemRamTraceNeq ctMemEnvTraceNeq t).1 .cpuAclk))
        (ctVexOutTrace ctMemCore0 ctMemRamTraceNeq ctMemEnvTraceNeq) ctMemCycles := by
    rw [hRunEq.2.2.2.2.2, hRunNeq.2.2.2.2.2]
    exact coreTimingTrace_eq_of_pointwise ctMemCpuTraceEq ctMemCpuTraceNeq
      ctMemOutTraceEq ctMemOutTraceNeq ctMemCycles ctMem_obs_eq_pointwise
  refine ⟨?_, ?_, ctMemExtMemEq0_hasBytes, ctMemExtMemNeq0_hasBytes,
    ctMemExtMemEq0_hasWordsX, ctMemExtMemEq0_hasWordsY,
    ctMemExtMemNeq0_hasWordsX, ctMemExtMemNeq0_hasWordsY,
    mkCleanCoreState_absPc addMulBaseAddr addMulRa addMulSp0 ctMemXPtr ctMemYPtr ctMemN,
    hRegs0.2.2.2.1, hRegs0.2.2.2.2.1, hRegs0.2.2.2.2.2.1,
    fun t ht => (hRunEq.1 t ht).2, fun t ht => (hRunNeq.1 t ht).2, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ctMemEq_final_extMem_hasBytes, ctMemNeq_final_extMem_hasBytes,
    ctMemEq_final_extMem_hasWordsX, ctMemEq_final_extMem_hasWordsY,
    ctMemNeq_final_extMem_hasWordsX, ctMemNeq_final_extMem_hasWordsY,
    hObsEq, ?_⟩
  · change coreInvConcrete.holds (qget(ctMemCore0.cpuAclk), ctMemRamTraceEq 0)
    rw [ctMemRamTraceEq_0_eq]
    exact mkCleanCoreState_coreInvConcrete addMulBaseAddr addMulRa addMulSp0
      ctMemXPtr ctMemYPtr ctMemN (by decide)
      addMulBaseAddr ctMemEqual32Bytes ctMemExtMemEq0 ctMemDataLines
  · change coreInvConcrete.holds (qget(ctMemCore0.cpuAclk), ctMemRamTraceNeq 0)
    rw [ctMemRamTraceNeq_0_eq]
    exact mkCleanCoreState_coreInvConcrete addMulBaseAddr addMulRa addMulSp0
      ctMemXPtr ctMemYPtr ctMemN (by decide)
      addMulBaseAddr ctMemEqual32Bytes ctMemExtMemNeq0 ctMemDataLines
  · intro t ht
    exact ⟨hRunEq.2.2.1 t ht, hRunNeq.2.2.1 t ht, hRunEq.2.2.2.2.1 t ht, hRunNeq.2.2.2.2.1 t ht⟩
  · rw [hCpuEqF]; exact hFinEq.1
  · rw [hCpuNeqF]; exact hFinNeq.1
  · rw [hCpuEqF]; exact hFinEq.2.1
  · rw [hCpuNeqF]; exact hFinNeq.2.1
  · rw [hCpuEqF, hCpuNeqF, hFinEq.2.1, hFinNeq.2.1]; decide
  · rw [hCpuEqF]; exact hFinEq.2.2.1
  · rw [hCpuNeqF]; exact hFinNeq.2.2.1
  · rw [hCpuEqF]; exact hFinEq.2.2.2.1
  · rw [hCpuNeqF]; exact hFinNeq.2.2.2.1
  · intro r hr
    rw [hCpuEqF, hCpuNeqF]
    have h0 : absReg qget(ctMemCore0.cpuAclk) r = 0#32 := hRegs0.2.2.2.2.2.2 r hr
    exact ⟨(hFinEq.2.2.2.2 r hr).trans h0.symm, (hFinNeq.2.2.2.2 r hr).trans h0.symm⟩
  · simp [coreTimingTrace]

end

/-! ## 3. Compile-Time TCB-Firewall & Strict Axiom Hygiene Audit (`<= std3`) -/

/-- info: TCB_FIREWALL_OK: 2 exported theorems audited, 0 forbidden transitive type dependencies -/
#guard_msgs in
run_meta do
  let env ← Lean.getEnv
  let roots : List Lean.Name :=
    [ ``bao1x_core_ct_addMul32_two_secret_witness
    , ``bao1x_core_ct_memequal32_two_secret_witness ]
  let forbidden : List String :=
    [ "Kraken."
    , "LeanQbe.T.IL"
    , "LeanQbe.T.Flat"
    , "LeanQbe.T.WP"
    , "LeanQbe.T.Ops"
    , "LeanQbe.T.CT"
    , "LeanQbe.T.Rv32.Compile"
    , "LeanQbe.T.Rv32.Assemble"
    , "LeanQbe.T.Rv32.OracleRv32im"
    , "LeanQbe.T.Rv32.Examples.CompiledBytes"
    , "LeanQbe.T.Rv32.Examples.CtMemEqual32Bytes" ]
  let mut visited : Lean.NameSet := {}
  let mut queue : List Lean.Name := []
  for r in roots do
    let some ci := env.find? r | throwError "missing exported theorem {r}"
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

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1x_core_ct_addMul32_two_secret_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1x_core_ct_addMul32_two_secret_witness

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1x_core_ct_memequal32_two_secret_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1x_core_ct_memequal32_two_secret_witness

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
