/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessAddMulData
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon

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

def addMulBDcMemAt : Nat → (BitVec 10 → BitVec 32)
  | 0 => addMulBDcMem0_0 | 1 => addMulBDcMem0_1 | 2 => addMulBDcMem0_2 | 3 => addMulBDcMem0_3
  | 4 => addMulBDcMem0_4 | 5 => addMulBDcMem0_5 | _ => addMulBDcMem0_6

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

def addMulBExtMemAt : Nat → PhysMem
  | 0 => addMulBExtMem_0 | 1 => addMulBExtMem_1 | 2 => addMulBExtMem_2 | 3 => addMulBExtMem_3
  | 4 => addMulBExtMem_4 | 5 => addMulBExtMem_5 | _ => addMulBExtMem_6

def addMulDcRdB (t : Nat) : BitVec 32 :=
  if t < 23 then
    if t < 9 then 0x00000000#32 else if t < 10 then 0x0000000d#32
    else if t < 16 then 0x00000013#32 else if t < 18 then 0x00000000#32 else 0x00000005#32
  else
    if t < 24 then 0x000000f7#32 else if t < 28 then 0x00000005#32
    else if t < 30 then 0x00000000#32 else if t < 35 then 0x60001000#32
    else if t < 36 then 0x000000fc#32 else 0x60001000#32

def addMulBCpuTrace (t : Nat) : CpuAclkState.interp :=
  CpuAclkState.unpack (addMulBCpuPacked t)

def addMulBOutTrace (t : Nat) : VexCoreOut.interp :=
  VexCoreOut.unpack (addMulBOutPacked t)

def addMulBRamTrace (t : Nat) : CacheRams16 :=
  mkTraceRams addMulRams0 (addMulBDcMemAt (addMulDcIdx t))
    (addMulIcB t) (addMulIcT t) (addMulDcT t) (addMulDcRdB t)

def addMulBEnvTrace (t : Nat) : Bao1xBusEnvState :=
  let p := addMulEnvIdxBv t
  mkTraceBusEnv addMulCodeMem (addMulBExtMemAt p.1) p.2

end

public section

theorem addMulBCpuTrace_0_eq : addMulBCpuTrace 0 = qget(addMulBCore0.cpuAclk) := by
  ct_kernel_rfl

theorem addMulBRamTrace_0_eq : addMulBRamTrace 0 = addMulRams0 :=
  mkTraceRams_eq_preloaded addMulBaseAddr addMul32Bytes addMulCodeMem addMulStackLines

private theorem addMulB_cycle_range (t : Nat) (hlo : 0 ≤ t) (hhi : t < addMulCycles) :
    CtCycleStep addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace addMulRa t := by
  ct_step_trace

theorem addMulB_cycle_all (t : Nat) (ht : t < addMulCycles) :
    CtCycleStep addMulBCpuTrace addMulBRamTrace addMulBEnvTrace addMulBOutTrace addMulRa t :=
  addMulB_cycle_range t (Nat.zero_le t) ht

theorem addMulB_final_extMem_hasBytes :
    PhysMemHasBytes (addMulBEnvTrace addMulCycles).extMem addMulBaseAddr addMul32Bytes := by
  change PhysMemHasBytes
    (writeAlignedWords32 addMulCodeMem
      [(0x60001ff4#32, 0x60001000#32), (0x60001fe0#32, 0x0000000d#32),
       (0x60001fe4#32, 0x00000013#32), (0x60001fe8#32, 0x00000005#32),
       (0x60001fec#32, 0x000000f7#32), (0x60001ff0#32, 0x000000fc#32)])
    addMulBaseAddr addMul32Bytes
  exact ctWriteAlignedList_preserves_bytes_above addMul32Bytes_size
    (mkCodeMem_hasBytes addMulBaseAddr addMul32Bytes (by decide)) (by decide)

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
    ∀ r ∈ calleeSavedRegs, absReg (addMulBCpuTrace addMulCycles) r = 0#32 :=
  ctMemFinalRegs_of_check (addMulBCpuTrace addMulCycles) addMulRa addMulSp0 252#32
    (by ct_kernel_rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
