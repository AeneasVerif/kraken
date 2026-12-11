/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessAddMulData
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import Lean

/-!
# Kernel-Checked 41-Cycle Trace Shard for `addMul32(13, 19, 5)` (Run B)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessAddMulB`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Rv32.Examples
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

local elab "kernel_rfl" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (α, lhs, _) := ty.consumeMData.eq? | throwError "kernel_rfl: expected Eq, got {ty}"
  let u ← Lean.Meta.getLevel α
  g.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) α lhs)

@[expose] public section

def addMulBDcMem0_0 : BitVec 10 → BitVec 32 := (addMulRams0.dcacheData ⟨0, by decide⟩).mem
def addMulBDcMem0_1 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3fd#10 0x60001000#32 addMulBDcMem0_0
def addMulBDcMem0_2 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f8#10 0x0000000d#32 addMulBDcMem0_1
def addMulBDcMem0_3 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f9#10 0x00000013#32 addMulBDcMem0_2
def addMulBDcMem0_4 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3fa#10 0x00000005#32 addMulBDcMem0_3
def addMulBDcMem0_5 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3fb#10 0x000000f7#32 addMulBDcMem0_4
def addMulBDcMem0_6 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3fc#10 0x000000fc#32 addMulBDcMem0_5

def addMulBExtMem_0 : PhysMem := addMulCodeMem
def addMulBExtMem_1 : PhysMem :=
  addMulBExtMem_0.writeMasked32 (wordAlign32 0x60001ff4#32) 0x60001000#32 0xf#4
def addMulBExtMem_2 : PhysMem :=
  addMulBExtMem_1.writeMasked32 (wordAlign32 0x60001fe0#32) 0x0000000d#32 0xf#4
def addMulBExtMem_3 : PhysMem :=
  addMulBExtMem_2.writeMasked32 (wordAlign32 0x60001fe4#32) 0x00000013#32 0xf#4
def addMulBExtMem_4 : PhysMem :=
  addMulBExtMem_3.writeMasked32 (wordAlign32 0x60001fe8#32) 0x00000005#32 0xf#4
def addMulBExtMem_5 : PhysMem :=
  addMulBExtMem_4.writeMasked32 (wordAlign32 0x60001fec#32) 0x000000f7#32 0xf#4
def addMulBExtMem_6 : PhysMem :=
  addMulBExtMem_5.writeMasked32 (wordAlign32 0x60001ff0#32) 0x000000fc#32 0xf#4

def addMulBCpuTrace : Nat → CpuAclkState.interp
  | 0 => CpuAclkState.unpack addMulBCpuSt_0
  | 1 => CpuAclkState.unpack addMulBCpuSt_1
  | 2 => CpuAclkState.unpack addMulBCpuSt_2
  | 3 => CpuAclkState.unpack addMulBCpuSt_3
  | 4 => CpuAclkState.unpack addMulBCpuSt_4
  | 5 => CpuAclkState.unpack addMulBCpuSt_5
  | 6 => CpuAclkState.unpack addMulBCpuSt_6
  | 7 => CpuAclkState.unpack addMulBCpuSt_7
  | 8 => CpuAclkState.unpack addMulBCpuSt_8
  | 9 => CpuAclkState.unpack addMulBCpuSt_9
  | 10 => CpuAclkState.unpack addMulBCpuSt_10
  | 11 => CpuAclkState.unpack addMulBCpuSt_11
  | 12 => CpuAclkState.unpack addMulBCpuSt_12
  | 13 => CpuAclkState.unpack addMulBCpuSt_13
  | 14 => CpuAclkState.unpack addMulBCpuSt_14
  | 15 => CpuAclkState.unpack addMulBCpuSt_15
  | 16 => CpuAclkState.unpack addMulBCpuSt_16
  | 17 => CpuAclkState.unpack addMulBCpuSt_17
  | 18 => CpuAclkState.unpack addMulBCpuSt_18
  | 19 => CpuAclkState.unpack addMulBCpuSt_19
  | 20 => CpuAclkState.unpack addMulBCpuSt_20
  | 21 => CpuAclkState.unpack addMulBCpuSt_21
  | 22 => CpuAclkState.unpack addMulBCpuSt_22
  | 23 => CpuAclkState.unpack addMulBCpuSt_23
  | 24 => CpuAclkState.unpack addMulBCpuSt_24
  | 25 => CpuAclkState.unpack addMulBCpuSt_25
  | 26 => CpuAclkState.unpack addMulBCpuSt_26
  | 27 => CpuAclkState.unpack addMulBCpuSt_27
  | 28 => CpuAclkState.unpack addMulBCpuSt_28
  | 29 => CpuAclkState.unpack addMulBCpuSt_29
  | 30 => CpuAclkState.unpack addMulBCpuSt_30
  | 31 => CpuAclkState.unpack addMulBCpuSt_31
  | 32 => CpuAclkState.unpack addMulBCpuSt_32
  | 33 => CpuAclkState.unpack addMulBCpuSt_33
  | 34 => CpuAclkState.unpack addMulBCpuSt_34
  | 35 => CpuAclkState.unpack addMulBCpuSt_35
  | 36 => CpuAclkState.unpack addMulBCpuSt_36
  | 37 => CpuAclkState.unpack addMulBCpuSt_37
  | 38 => CpuAclkState.unpack addMulBCpuSt_38
  | 39 => CpuAclkState.unpack addMulBCpuSt_39
  | 40 => CpuAclkState.unpack addMulBCpuSt_40
  | _ => CpuAclkState.unpack addMulBCpuSt_41

def addMulBOutTrace : Nat → VexCoreOut.interp
  | 0 => VexCoreOut.unpack addMulBOut_0
  | 1 => VexCoreOut.unpack addMulBOut_1
  | 2 => VexCoreOut.unpack addMulBOut_2
  | 3 => VexCoreOut.unpack addMulBOut_3
  | 4 => VexCoreOut.unpack addMulBOut_4
  | 5 => VexCoreOut.unpack addMulBOut_5
  | 6 => VexCoreOut.unpack addMulBOut_6
  | 7 => VexCoreOut.unpack addMulBOut_7
  | 8 => VexCoreOut.unpack addMulBOut_8
  | 9 => VexCoreOut.unpack addMulBOut_9
  | 10 => VexCoreOut.unpack addMulBOut_10
  | 11 => VexCoreOut.unpack addMulBOut_11
  | 12 => VexCoreOut.unpack addMulBOut_12
  | 13 => VexCoreOut.unpack addMulBOut_13
  | 14 => VexCoreOut.unpack addMulBOut_14
  | 15 => VexCoreOut.unpack addMulBOut_15
  | 16 => VexCoreOut.unpack addMulBOut_16
  | 17 => VexCoreOut.unpack addMulBOut_17
  | 18 => VexCoreOut.unpack addMulBOut_18
  | 19 => VexCoreOut.unpack addMulBOut_19
  | 20 => VexCoreOut.unpack addMulBOut_20
  | 21 => VexCoreOut.unpack addMulBOut_21
  | 22 => VexCoreOut.unpack addMulBOut_22
  | 23 => VexCoreOut.unpack addMulBOut_23
  | 24 => VexCoreOut.unpack addMulBOut_24
  | 25 => VexCoreOut.unpack addMulBOut_25
  | 26 => VexCoreOut.unpack addMulBOut_26
  | 27 => VexCoreOut.unpack addMulBOut_27
  | 28 => VexCoreOut.unpack addMulBOut_28
  | 29 => VexCoreOut.unpack addMulBOut_29
  | 30 => VexCoreOut.unpack addMulBOut_30
  | 31 => VexCoreOut.unpack addMulBOut_31
  | 32 => VexCoreOut.unpack addMulBOut_32
  | 33 => VexCoreOut.unpack addMulBOut_33
  | 34 => VexCoreOut.unpack addMulBOut_34
  | 35 => VexCoreOut.unpack addMulBOut_35
  | 36 => VexCoreOut.unpack addMulBOut_36
  | 37 => VexCoreOut.unpack addMulBOut_37
  | 38 => VexCoreOut.unpack addMulBOut_38
  | 39 => VexCoreOut.unpack addMulBOut_39
  | _ => VexCoreOut.unpack addMulBOut_40

abbrev mkAddMulBRam (dm : BitVec 10 → BitVec 32)
    (icB : BitVec 64) (icT dcT : BitVec 22) (dcD : BitVec 32) : CacheRams16 :=
  mkTraceRams addMulRams0 dm icB icT dcT dcD

def addMulBRamTrace : Nat → CacheRams16
  | 0 => mkAddMulBRam addMulBDcMem0_0 0x0000000000000000#64 0x000000#22 0x000000#22 0x00000000#32
  | 1 => mkAddMulBRam addMulBDcMem0_0 0x00112a23fe010113#64 0x180001#22 0x000000#22 0x00000000#32
  | 2 => mkAddMulBRam addMulBDcMem0_0 0x00112a23fe010113#64 0x180001#22 0x000000#22 0x00000000#32
  | 3 => mkAddMulBRam addMulBDcMem0_0 0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
  | 4 => mkAddMulBRam addMulBDcMem0_0 0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
  | 5 => mkAddMulBRam addMulBDcMem0_0 0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32
  | 6 => mkAddMulBRam addMulBDcMem0_0 0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32
  | 7 => mkAddMulBRam addMulBDcMem0_1 0x026282b300412303#64 0x180001#22 0x180005#22 0x00000000#32
  | 8 => mkAddMulBRam addMulBDcMem0_2 0x026282b300412303#64 0x180001#22 0x180005#22 0x00000000#32
  | 9 => mkAddMulBRam addMulBDcMem0_3 0x00c1228300512623#64 0x180001#22 0x180005#22 0x0000000d#32
  | 10 => mkAddMulBRam addMulBDcMem0_4 0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
  | 11 => mkAddMulBRam addMulBDcMem0_4 0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
  | 12 => mkAddMulBRam addMulBDcMem0_4 0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
  | 13 => mkAddMulBRam addMulBDcMem0_4 0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
  | 14 => mkAddMulBRam addMulBDcMem0_4 0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
  | 15 => mkAddMulBRam addMulBDcMem0_4 0x006282b300812303#64 0x180001#22 0x180005#22 0x00000013#32
  | 16 => mkAddMulBRam addMulBDcMem0_4 0x006282b300812303#64 0x180001#22 0x180005#22 0x00000000#32
  | 17 => mkAddMulBRam addMulBDcMem0_4 0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32
  | 18 => mkAddMulBRam addMulBDcMem0_5 0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
  | 19 => mkAddMulBRam addMulBDcMem0_5 0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
  | 20 => mkAddMulBRam addMulBDcMem0_5 0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000005#32
  | 21 => mkAddMulBRam addMulBDcMem0_5 0x006282b300812303#64 0x180001#22 0x180005#22 0x00000005#32
  | 22 => mkAddMulBRam addMulBDcMem0_5 0x006282b300812303#64 0x180001#22 0x180005#22 0x00000005#32
  | 23 => mkAddMulBRam addMulBDcMem0_5 0x0101250300512823#64 0x180001#22 0x180005#22 0x000000f7#32
  | 24 => mkAddMulBRam addMulBDcMem0_5 0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
  | 25 => mkAddMulBRam addMulBDcMem0_5 0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
  | 26 => mkAddMulBRam addMulBDcMem0_5 0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
  | 27 => mkAddMulBRam addMulBDcMem0_5 0x0201011301412083#64 0x180001#22 0x180005#22 0x00000005#32
  | 28 => mkAddMulBRam addMulBDcMem0_5 0x0201011301412083#64 0x180001#22 0x180005#22 0x00000000#32
  | 29 => mkAddMulBRam addMulBDcMem0_5 0x0000000000008067#64 0x180001#22 0x180005#22 0x00000000#32
  | 30 => mkAddMulBRam addMulBDcMem0_6 0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
  | 31 => mkAddMulBRam addMulBDcMem0_6 0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
  | 32 => mkAddMulBRam addMulBDcMem0_6 0x0101250300512823#64 0x180001#22 0x180005#22 0x60001000#32
  | 33 => mkAddMulBRam addMulBDcMem0_6 0x0201011301412083#64 0x180001#22 0x180005#22 0x60001000#32
  | 34 => mkAddMulBRam addMulBDcMem0_6 0x0201011301412083#64 0x180001#22 0x180005#22 0x60001000#32
  | 35 => mkAddMulBRam addMulBDcMem0_6 0x0000000000008067#64 0x180001#22 0x180005#22 0x000000fc#32
  | 36 => mkAddMulBRam addMulBDcMem0_6 0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
  | 37 => mkAddMulBRam addMulBDcMem0_6 0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
  | 38 => mkAddMulBRam addMulBDcMem0_6 0x0000000000000000#64 0x180001#22 0x180005#22 0x60001000#32
  | 39 => mkAddMulBRam addMulBDcMem0_6 0x0000000000000000#64 0x180001#22 0x180005#22 0x60001000#32
  | 40 => mkAddMulBRam addMulBDcMem0_6 0x00112a23fe010113#64 0x180001#22 0x180005#22 0x60001000#32
  | _ => mkAddMulBRam addMulBDcMem0_6 0x00112a23fe010113#64 0x180001#22 0x180005#22 0x60001000#32

def addMulBEnvTrace : Nat → Bao1xBusEnvState
  | 0 => mkTraceBusEnv addMulCodeMem addMulBExtMem_0 0#1
  | 1 => mkTraceBusEnv addMulCodeMem addMulBExtMem_0 0#1
  | 2 => mkTraceBusEnv addMulCodeMem addMulBExtMem_0 0#1
  | 3 => mkTraceBusEnv addMulCodeMem addMulBExtMem_0 0#1
  | 4 => mkTraceBusEnv addMulCodeMem addMulBExtMem_0 0#1
  | 5 => mkTraceBusEnv addMulCodeMem addMulBExtMem_0 0#1
  | 6 => mkTraceBusEnv addMulCodeMem addMulBExtMem_0 0#1
  | 7 => mkTraceBusEnv addMulCodeMem addMulBExtMem_0 0#1
  | 8 => mkTraceBusEnv addMulCodeMem addMulBExtMem_1 1#1
  | 9 => mkTraceBusEnv addMulCodeMem addMulBExtMem_2 1#1
  | 10 => mkTraceBusEnv addMulCodeMem addMulBExtMem_3 1#1
  | 11 => mkTraceBusEnv addMulCodeMem addMulBExtMem_4 1#1
  | 12 => mkTraceBusEnv addMulCodeMem addMulBExtMem_4 0#1
  | 13 => mkTraceBusEnv addMulCodeMem addMulBExtMem_4 0#1
  | 14 => mkTraceBusEnv addMulCodeMem addMulBExtMem_4 0#1
  | 15 => mkTraceBusEnv addMulCodeMem addMulBExtMem_4 0#1
  | 16 => mkTraceBusEnv addMulCodeMem addMulBExtMem_4 0#1
  | 17 => mkTraceBusEnv addMulCodeMem addMulBExtMem_4 0#1
  | 18 => mkTraceBusEnv addMulCodeMem addMulBExtMem_4 0#1
  | 19 => mkTraceBusEnv addMulCodeMem addMulBExtMem_5 1#1
  | 20 => mkTraceBusEnv addMulCodeMem addMulBExtMem_5 0#1
  | 21 => mkTraceBusEnv addMulCodeMem addMulBExtMem_5 0#1
  | 22 => mkTraceBusEnv addMulCodeMem addMulBExtMem_5 0#1
  | 23 => mkTraceBusEnv addMulCodeMem addMulBExtMem_5 0#1
  | 24 => mkTraceBusEnv addMulCodeMem addMulBExtMem_5 0#1
  | 25 => mkTraceBusEnv addMulCodeMem addMulBExtMem_5 0#1
  | 26 => mkTraceBusEnv addMulCodeMem addMulBExtMem_5 0#1
  | 27 => mkTraceBusEnv addMulCodeMem addMulBExtMem_5 0#1
  | 28 => mkTraceBusEnv addMulCodeMem addMulBExtMem_5 0#1
  | 29 => mkTraceBusEnv addMulCodeMem addMulBExtMem_5 0#1
  | 30 => mkTraceBusEnv addMulCodeMem addMulBExtMem_5 0#1
  | 31 => mkTraceBusEnv addMulCodeMem addMulBExtMem_6 1#1
  | 32 => mkTraceBusEnv addMulCodeMem addMulBExtMem_6 0#1
  | 33 => mkTraceBusEnv addMulCodeMem addMulBExtMem_6 0#1
  | 34 => mkTraceBusEnv addMulCodeMem addMulBExtMem_6 0#1
  | 35 => mkTraceBusEnv addMulCodeMem addMulBExtMem_6 0#1
  | 36 => mkTraceBusEnv addMulCodeMem addMulBExtMem_6 0#1
  | 37 => mkTraceBusEnv addMulCodeMem addMulBExtMem_6 0#1
  | 38 => mkTraceBusEnv addMulCodeMem addMulBExtMem_6 0#1
  | 39 => mkTraceBusEnv addMulCodeMem addMulBExtMem_6 0#1
  | 40 => mkTraceBusEnv addMulCodeMem addMulBExtMem_6 0#1
  | _ => mkTraceBusEnv addMulCodeMem addMulBExtMem_6 0#1

end

public section

theorem addMulBCpuTrace_0_eq : addMulBCpuTrace 0 = qget(addMulBCore0.cpuAclk) := by
  kernel_rfl

theorem addMulBRamTrace_0_eq : addMulBRamTrace 0 = addMulRams0 :=
  mkTraceRams_eq_preloaded addMulBaseAddr addMul32Bytes addMulCodeMem addMulStackLines

private theorem addMulB_cycle_0 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 0 addMulBTap_0 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_0
      0x0000000000000000#64 0x000000#22 0x000000#22 0x00000000#32
      0x00112a23fe010113#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack addMulBOut_0) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_0 0#1
      (VexCoreOut.unpack addMulBOut_0) (by kernel_rfl)

private theorem addMulB_cycle_1 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 1 addMulBTap_1 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_0
      0x00112a23fe010113#64 0x180001#22 0x000000#22 0x00000000#32
      0x00112a23fe010113#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack addMulBOut_1) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_0 0#1
      (VexCoreOut.unpack addMulBOut_1) (by kernel_rfl)

private theorem addMulB_cycle_2 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 2 addMulBTap_2 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_0
      0x00112a23fe010113#64 0x180001#22 0x000000#22 0x00000000#32
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack addMulBOut_2) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_0 0#1
      (VexCoreOut.unpack addMulBOut_2) (by kernel_rfl)

private theorem addMulB_cycle_3 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 3 addMulBTap_3 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_0
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack addMulBOut_3) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_0 0#1
      (VexCoreOut.unpack addMulBOut_3) (by kernel_rfl)

private theorem addMulB_cycle_4 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 4 addMulBTap_4 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_0
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulBOut_4) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_0 0#1
      (VexCoreOut.unpack addMulBOut_4) (by kernel_rfl)

private theorem addMulB_cycle_5 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 5 addMulBTap_5 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_0
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulBOut_5) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_0 0#1
      (VexCoreOut.unpack addMulBOut_5) (by kernel_rfl)

private theorem addMulB_cycle_6 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 6 addMulBTap_6 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 addMulRams0 addMulBDcMem0_0
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32 0x3fd#10 0x60001000#32
      0x026282b300412303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulBOut_6) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_0 0#1
      (VexCoreOut.unpack addMulBOut_6) (by kernel_rfl)

private theorem addMulB_cycle_7 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 7 addMulBTap_7 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 addMulRams0 addMulBDcMem0_1
      0x026282b300412303#64 0x180001#22 0x180005#22 0x00000000#32 0x3f8#10 0x0000000d#32
      0x026282b300412303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulBOut_7) (by kernel_rfl)
  · exact traceBusEnv_step_wr addMulCodeMem addMulBExtMem_0 0#1 0x60001ff4#32 0x60001000#32
      (VexCoreOut.unpack addMulBOut_7) (by kernel_rfl)

private theorem addMulB_cycle_8 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 8 addMulBTap_8 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 addMulRams0 addMulBDcMem0_2
      0x026282b300412303#64 0x180001#22 0x180005#22 0x00000000#32 0x3f9#10 0x00000013#32
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x0000000d#32
      (VexCoreOut.unpack addMulBOut_8) (by kernel_rfl)
  · exact traceBusEnv_step_wr addMulCodeMem addMulBExtMem_1 1#1 0x60001fe0#32 0x0000000d#32
      (VexCoreOut.unpack addMulBOut_8) (by kernel_rfl)

private theorem addMulB_cycle_9 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 9 addMulBTap_9 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 addMulRams0 addMulBDcMem0_3
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x0000000d#32 0x3fa#10 0x00000005#32
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
      (VexCoreOut.unpack addMulBOut_9) (by kernel_rfl)
  · exact traceBusEnv_step_wr addMulCodeMem addMulBExtMem_2 1#1 0x60001fe4#32 0x00000013#32
      (VexCoreOut.unpack addMulBOut_9) (by kernel_rfl)

private theorem addMulB_cycle_10 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 10 addMulBTap_10 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_4
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
      (VexCoreOut.unpack addMulBOut_10) (by kernel_rfl)
  · exact traceBusEnv_step_wr addMulCodeMem addMulBExtMem_3 1#1 0x60001fe8#32 0x00000005#32
      (VexCoreOut.unpack addMulBOut_10) (by kernel_rfl)

private theorem addMulB_cycle_11 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 11 addMulBTap_11 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_4
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
      (VexCoreOut.unpack addMulBOut_11) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_4 1#1
      (VexCoreOut.unpack addMulBOut_11) (by kernel_rfl)

private theorem addMulB_cycle_12 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 12 addMulBTap_12 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_4
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
      (VexCoreOut.unpack addMulBOut_12) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_4 0#1
      (VexCoreOut.unpack addMulBOut_12) (by kernel_rfl)

private theorem addMulB_cycle_13 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 13 addMulBTap_13 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_4
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
      (VexCoreOut.unpack addMulBOut_13) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_4 0#1
      (VexCoreOut.unpack addMulBOut_13) (by kernel_rfl)

private theorem addMulB_cycle_14 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 14 addMulBTap_14 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_4
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000013#32
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000013#32
      (VexCoreOut.unpack addMulBOut_14) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_4 0#1
      (VexCoreOut.unpack addMulBOut_14) (by kernel_rfl)

private theorem addMulB_cycle_15 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 15 addMulBTap_15 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_4
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000013#32
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulBOut_15) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_4 0#1
      (VexCoreOut.unpack addMulBOut_15) (by kernel_rfl)

private theorem addMulB_cycle_16 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 16 addMulBTap_16 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_4
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulBOut_16) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_4 0#1
      (VexCoreOut.unpack addMulBOut_16) (by kernel_rfl)

private theorem addMulB_cycle_17 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 17 addMulBTap_17 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 addMulRams0 addMulBDcMem0_4
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32 0x3fb#10 0x000000f7#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
      (VexCoreOut.unpack addMulBOut_17) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_4 0#1
      (VexCoreOut.unpack addMulBOut_17) (by kernel_rfl)

private theorem addMulB_cycle_18 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 18 addMulBTap_18 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_5
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
      (VexCoreOut.unpack addMulBOut_18) (by kernel_rfl)
  · exact traceBusEnv_step_wr addMulCodeMem addMulBExtMem_4 0#1 0x60001fec#32 0x000000f7#32
      (VexCoreOut.unpack addMulBOut_18) (by kernel_rfl)

private theorem addMulB_cycle_19 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 19 addMulBTap_19 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_5
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000005#32
      (VexCoreOut.unpack addMulBOut_19) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_5 1#1
      (VexCoreOut.unpack addMulBOut_19) (by kernel_rfl)

private theorem addMulB_cycle_20 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 20 addMulBTap_20 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_5
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000005#32
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000005#32
      (VexCoreOut.unpack addMulBOut_20) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_5 0#1
      (VexCoreOut.unpack addMulBOut_20) (by kernel_rfl)

private theorem addMulB_cycle_21 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 21 addMulBTap_21 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_5
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000005#32
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000005#32
      (VexCoreOut.unpack addMulBOut_21) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_5 0#1
      (VexCoreOut.unpack addMulBOut_21) (by kernel_rfl)

private theorem addMulB_cycle_22 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 22 addMulBTap_22 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_5
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000005#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x000000f7#32
      (VexCoreOut.unpack addMulBOut_22) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_5 0#1
      (VexCoreOut.unpack addMulBOut_22) (by kernel_rfl)

private theorem addMulB_cycle_23 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 23 addMulBTap_23 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_5
      0x0101250300512823#64 0x180001#22 0x180005#22 0x000000f7#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
      (VexCoreOut.unpack addMulBOut_23) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_5 0#1
      (VexCoreOut.unpack addMulBOut_23) (by kernel_rfl)

private theorem addMulB_cycle_24 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 24 addMulBTap_24 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_5
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
      (VexCoreOut.unpack addMulBOut_24) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_5 0#1
      (VexCoreOut.unpack addMulBOut_24) (by kernel_rfl)

private theorem addMulB_cycle_25 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 25 addMulBTap_25 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_5
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
      (VexCoreOut.unpack addMulBOut_25) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_5 0#1
      (VexCoreOut.unpack addMulBOut_25) (by kernel_rfl)

private theorem addMulB_cycle_26 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 26 addMulBTap_26 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_5
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000005#32
      0x0201011301412083#64 0x180001#22 0x180005#22 0x00000005#32
      (VexCoreOut.unpack addMulBOut_26) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_5 0#1
      (VexCoreOut.unpack addMulBOut_26) (by kernel_rfl)

private theorem addMulB_cycle_27 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 27 addMulBTap_27 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_5
      0x0201011301412083#64 0x180001#22 0x180005#22 0x00000005#32
      0x0201011301412083#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulBOut_27) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_5 0#1
      (VexCoreOut.unpack addMulBOut_27) (by kernel_rfl)

private theorem addMulB_cycle_28 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 28 addMulBTap_28 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_5
      0x0201011301412083#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000000000008067#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulBOut_28) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_5 0#1
      (VexCoreOut.unpack addMulBOut_28) (by kernel_rfl)

private theorem addMulB_cycle_29 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 29 addMulBTap_29 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 addMulRams0 addMulBDcMem0_5
      0x0000000000008067#64 0x180001#22 0x180005#22 0x00000000#32 0x3fc#10 0x000000fc#32
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulBOut_29) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_5 0#1
      (VexCoreOut.unpack addMulBOut_29) (by kernel_rfl)

private theorem addMulB_cycle_30 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 30 addMulBTap_30 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_6
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulBOut_30) (by kernel_rfl)
  · exact traceBusEnv_step_wr addMulCodeMem addMulBExtMem_5 0#1 0x60001ff0#32 0x000000fc#32
      (VexCoreOut.unpack addMulBOut_30) (by kernel_rfl)

private theorem addMulB_cycle_31 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 31 addMulBTap_31 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_6
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulBOut_31) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_6 1#1
      (VexCoreOut.unpack addMulBOut_31) (by kernel_rfl)

private theorem addMulB_cycle_32 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 32 addMulBTap_32 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_6
      0x0101250300512823#64 0x180001#22 0x180005#22 0x60001000#32
      0x0201011301412083#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulBOut_32) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_6 0#1
      (VexCoreOut.unpack addMulBOut_32) (by kernel_rfl)

private theorem addMulB_cycle_33 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 33 addMulBTap_33 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_6
      0x0201011301412083#64 0x180001#22 0x180005#22 0x60001000#32
      0x0201011301412083#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulBOut_33) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_6 0#1
      (VexCoreOut.unpack addMulBOut_33) (by kernel_rfl)

private theorem addMulB_cycle_34 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 34 addMulBTap_34 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_6
      0x0201011301412083#64 0x180001#22 0x180005#22 0x60001000#32
      0x0000000000008067#64 0x180001#22 0x180005#22 0x000000fc#32
      (VexCoreOut.unpack addMulBOut_34) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_6 0#1
      (VexCoreOut.unpack addMulBOut_34) (by kernel_rfl)

private theorem addMulB_cycle_35 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 35 addMulBTap_35 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_6
      0x0000000000008067#64 0x180001#22 0x180005#22 0x000000fc#32
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulBOut_35) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_6 0#1
      (VexCoreOut.unpack addMulBOut_35) (by kernel_rfl)

private theorem addMulB_cycle_36 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 36 addMulBTap_36 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_6
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulBOut_36) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_6 0#1
      (VexCoreOut.unpack addMulBOut_36) (by kernel_rfl)

private theorem addMulB_cycle_37 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 37 addMulBTap_37 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_6
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x0000000000000000#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulBOut_37) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_6 0#1
      (VexCoreOut.unpack addMulBOut_37) (by kernel_rfl)

private theorem addMulB_cycle_38 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 38 addMulBTap_38 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_6
      0x0000000000000000#64 0x180001#22 0x180005#22 0x60001000#32
      0x0000000000000000#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulBOut_38) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_6 0#1
      (VexCoreOut.unpack addMulBOut_38) (by kernel_rfl)

private theorem addMulB_cycle_39 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 39 addMulBTap_39 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_6
      0x0000000000000000#64 0x180001#22 0x180005#22 0x60001000#32
      0x00112a23fe010113#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulBOut_39) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_6 0#1
      (VexCoreOut.unpack addMulBOut_39) (by kernel_rfl)

private theorem addMulB_cycle_40 :
    CtCycleStepOk addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa 40 addMulBTap_40 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulBDcMem0_6
      0x00112a23fe010113#64 0x180001#22 0x180005#22 0x60001000#32
      0x00112a23fe010113#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulBOut_40) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulBExtMem_6 0#1
      (VexCoreOut.unpack addMulBOut_40) (by kernel_rfl)

theorem addMulB_cycle_all (t : Nat) (ht : t < addMulCycles) :
    CtCycleStep addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace
      addMulRa t := by
  match t, ht with
  | 0, _ => exact ⟨_, _, _, addMulB_cycle_0⟩
  | 1, _ => exact ⟨_, _, _, addMulB_cycle_1⟩
  | 2, _ => exact ⟨_, _, _, addMulB_cycle_2⟩
  | 3, _ => exact ⟨_, _, _, addMulB_cycle_3⟩
  | 4, _ => exact ⟨_, _, _, addMulB_cycle_4⟩
  | 5, _ => exact ⟨_, _, _, addMulB_cycle_5⟩
  | 6, _ => exact ⟨_, _, _, addMulB_cycle_6⟩
  | 7, _ => exact ⟨_, _, _, addMulB_cycle_7⟩
  | 8, _ => exact ⟨_, _, _, addMulB_cycle_8⟩
  | 9, _ => exact ⟨_, _, _, addMulB_cycle_9⟩
  | 10, _ => exact ⟨_, _, _, addMulB_cycle_10⟩
  | 11, _ => exact ⟨_, _, _, addMulB_cycle_11⟩
  | 12, _ => exact ⟨_, _, _, addMulB_cycle_12⟩
  | 13, _ => exact ⟨_, _, _, addMulB_cycle_13⟩
  | 14, _ => exact ⟨_, _, _, addMulB_cycle_14⟩
  | 15, _ => exact ⟨_, _, _, addMulB_cycle_15⟩
  | 16, _ => exact ⟨_, _, _, addMulB_cycle_16⟩
  | 17, _ => exact ⟨_, _, _, addMulB_cycle_17⟩
  | 18, _ => exact ⟨_, _, _, addMulB_cycle_18⟩
  | 19, _ => exact ⟨_, _, _, addMulB_cycle_19⟩
  | 20, _ => exact ⟨_, _, _, addMulB_cycle_20⟩
  | 21, _ => exact ⟨_, _, _, addMulB_cycle_21⟩
  | 22, _ => exact ⟨_, _, _, addMulB_cycle_22⟩
  | 23, _ => exact ⟨_, _, _, addMulB_cycle_23⟩
  | 24, _ => exact ⟨_, _, _, addMulB_cycle_24⟩
  | 25, _ => exact ⟨_, _, _, addMulB_cycle_25⟩
  | 26, _ => exact ⟨_, _, _, addMulB_cycle_26⟩
  | 27, _ => exact ⟨_, _, _, addMulB_cycle_27⟩
  | 28, _ => exact ⟨_, _, _, addMulB_cycle_28⟩
  | 29, _ => exact ⟨_, _, _, addMulB_cycle_29⟩
  | 30, _ => exact ⟨_, _, _, addMulB_cycle_30⟩
  | 31, _ => exact ⟨_, _, _, addMulB_cycle_31⟩
  | 32, _ => exact ⟨_, _, _, addMulB_cycle_32⟩
  | 33, _ => exact ⟨_, _, _, addMulB_cycle_33⟩
  | 34, _ => exact ⟨_, _, _, addMulB_cycle_34⟩
  | 35, _ => exact ⟨_, _, _, addMulB_cycle_35⟩
  | 36, _ => exact ⟨_, _, _, addMulB_cycle_36⟩
  | 37, _ => exact ⟨_, _, _, addMulB_cycle_37⟩
  | 38, _ => exact ⟨_, _, _, addMulB_cycle_38⟩
  | 39, _ => exact ⟨_, _, _, addMulB_cycle_39⟩
  | 40, _ => exact ⟨_, _, _, addMulB_cycle_40⟩
  | _ + 41, h => dsimp only [addMulCycles] at h; omega

theorem addMulB_final_extMem_hasBytes :
    PhysMemHasBytes (addMulBEnvTrace addMulCycles).extMem addMulBaseAddr addMul32Bytes := by
  have h0 : PhysMemHasBytes addMulBExtMem_0 addMulBaseAddr addMul32Bytes :=
    mkCodeMem_hasBytes addMulBaseAddr addMul32Bytes (by decide)
  have h1 := ctWriteMasked32_preserves_bytes_above h0
    (wordAddr := wordAlign32 0x60001ff4#32) (data := 0x60001000#32) (by decide) (by decide)
  have h2 := ctWriteMasked32_preserves_bytes_above h1
    (wordAddr := wordAlign32 0x60001fe0#32) (data := 0x0000000d#32) (by decide) (by decide)
  have h3 := ctWriteMasked32_preserves_bytes_above h2
    (wordAddr := wordAlign32 0x60001fe4#32) (data := 0x00000013#32) (by decide) (by decide)
  have h4 := ctWriteMasked32_preserves_bytes_above h3
    (wordAddr := wordAlign32 0x60001fe8#32) (data := 0x00000005#32) (by decide) (by decide)
  have h5 := ctWriteMasked32_preserves_bytes_above h4
    (wordAddr := wordAlign32 0x60001fec#32) (data := 0x000000f7#32) (by decide) (by decide)
  exact ctWriteMasked32_preserves_bytes_above h5
    (wordAddr := wordAlign32 0x60001ff0#32) (data := 0x000000fc#32) (by decide) (by decide)

theorem addMulB_final_extMem_result :
    (addMulBEnvTrace addMulCycles).extMem.readWord32 0x6000_1ff0#32 = 252#32 := by
  change (addMulBExtMem_5.writeMasked32 (wordAlign32 0x60001ff0#32)
    0x000000fc#32 0xf#4).readWord32 0x6000_1ff0#32 = 252#32
  have hAlign : wordAlign32 0x60001ff0#32 = 0x6000_1ff0#32 := by decide
  rw [hAlign]
  exact readWord32_writeMasked32_full addMulBExtMem_5 0x6000_1ff0#32 0x000000fc#32

theorem addMulB_final_regs :
    absPc (addMulBCpuTrace addMulCycles) = addMulRa ∧
    absReg (addMulBCpuTrace addMulCycles) regA0 = 252#32 ∧
    absReg (addMulBCpuTrace addMulCycles) regSp = addMulSp0 ∧
    absReg (addMulBCpuTrace addMulCycles) regZero = 0#32 ∧
    ∀ r ∈ calleeSavedRegs, absReg (addMulBCpuTrace addMulCycles) r = 0#32 := by
  refine ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, ?_⟩
  intro r hr
  simp only [calleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    kernel_rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
