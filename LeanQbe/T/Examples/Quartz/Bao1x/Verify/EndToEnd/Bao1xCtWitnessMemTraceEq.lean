/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemPreData0
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemPreData1
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemEqData0
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemEqData1

/-!
# 242-Cycle Hardware Trace Definitions for `ctMemEqual32(1)` (Eq)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceEq`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Rv32.Examples
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

@[expose] public section

def ctMemDcMemEq_0 : BitVec 10 → BitVec 32 := (ctMemRamsEq0.dcacheData ⟨0, by decide⟩).mem
def ctMemDcMemEq_1 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3fc#10 0x60001000#32 ctMemDcMemEq_0
def ctMemDcMemEq_2 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3e8#10 0x60003000#32 ctMemDcMemEq_1
def ctMemDcMemEq_3 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3e9#10 0x60003020#32 ctMemDcMemEq_2
def ctMemDcMemEq_4 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ea#10 0x00000001#32 ctMemDcMemEq_3
def ctMemDcMemEq_5 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3eb#10 0x60003000#32 ctMemDcMemEq_4
def ctMemDcMemEq_6 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ec#10 0x60003020#32 ctMemDcMemEq_5
def ctMemDcMemEq_7 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3fa#10 0x00000000#32 ctMemDcMemEq_6
def ctMemDcMemEq_8 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3fb#10 0x00000000#32 ctMemDcMemEq_7
def ctMemDcMemEq_9 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ed#10 0x00000000#32 ctMemDcMemEq_8
def ctMemDcMemEq_10 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ee#10 0x00000000#32 ctMemDcMemEq_9
def ctMemDcMemEq_11 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ef#10 0x00000001#32 ctMemDcMemEq_10
def ctMemDcMemEq_12 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f0#10 0x00000000#32 ctMemDcMemEq_11
def ctMemDcMemEq_13 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f1#10 0x60003000#32 ctMemDcMemEq_12
def ctMemDcMemEq_14 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f2#10 0x60003000#32 ctMemDcMemEq_13
def ctMemDcMemEq_15 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f3#10 0x12345678#32 ctMemDcMemEq_14
def ctMemDcMemEq_16 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f4#10 0x60003020#32 ctMemDcMemEq_15
def ctMemDcMemEq_17 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f5#10 0x60003020#32 ctMemDcMemEq_16
def ctMemDcMemEq_18 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f6#10 0x12345678#32 ctMemDcMemEq_17
def ctMemDcMemEq_19 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f7#10 0x00000000#32 ctMemDcMemEq_18
def ctMemDcMemEq_20 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f8#10 0x00000000#32 ctMemDcMemEq_19
def ctMemDcMemEq_21 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f9#10 0x00000001#32 ctMemDcMemEq_20
def ctMemDcMemEq_22 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3fa#10 0x00000001#32 ctMemDcMemEq_21
def ctMemDcMemEq_23 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3fb#10 0x00000000#32 ctMemDcMemEq_22
def ctMemDcMemEq_24 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ed#10 0x00000001#32 ctMemDcMemEq_23
def ctMemDcMemEq_25 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ee#10 0x00000000#32 ctMemDcMemEq_24
def ctMemDcMemEq_26 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ef#10 0x00000000#32 ctMemDcMemEq_25
def ctMemDcMemEq_27 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f0#10 0x00000001#32 ctMemDcMemEq_26
def ctMemDcMemEq_28 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f1#10 0x00000001#32 ctMemDcMemEq_27

def ctMemDcMemEqAt : Nat → (BitVec 10 → BitVec 32)
  | 0 => ctMemDcMemEq_0 | 1 => ctMemDcMemEq_1 | 2 => ctMemDcMemEq_2 | 3 => ctMemDcMemEq_3
  | 4 => ctMemDcMemEq_4 | 5 => ctMemDcMemEq_5 | 6 => ctMemDcMemEq_6 | 7 => ctMemDcMemEq_7
  | 8 => ctMemDcMemEq_8 | 9 => ctMemDcMemEq_9 | 10 => ctMemDcMemEq_10 | 11 => ctMemDcMemEq_11
  | 12 => ctMemDcMemEq_12 | 13 => ctMemDcMemEq_13 | 14 => ctMemDcMemEq_14 | 15 => ctMemDcMemEq_15
  | 16 => ctMemDcMemEq_16 | 17 => ctMemDcMemEq_17 | 18 => ctMemDcMemEq_18 | 19 => ctMemDcMemEq_19
  | 20 => ctMemDcMemEq_20 | 21 => ctMemDcMemEq_21 | 22 => ctMemDcMemEq_22 | 23 => ctMemDcMemEq_23
  | 24 => ctMemDcMemEq_24 | 25 => ctMemDcMemEq_25 | 26 => ctMemDcMemEq_26 | 27 => ctMemDcMemEq_27
  | _ => ctMemDcMemEq_28

def ctMemExtMemEq_0 : PhysMem := ctMemExtMemEq0
def ctMemExtMemEq_1 : PhysMem :=
  ctMemExtMemEq_0.writeMasked32 (wordAlign32 0x60001ff0#32) 0x60001000#32 0xf#4
def ctMemExtMemEq_2 : PhysMem :=
  ctMemExtMemEq_1.writeMasked32 (wordAlign32 0x60001fa0#32) 0x60003000#32 0xf#4
def ctMemExtMemEq_3 : PhysMem :=
  ctMemExtMemEq_2.writeMasked32 (wordAlign32 0x60001fa4#32) 0x60003020#32 0xf#4
def ctMemExtMemEq_4 : PhysMem :=
  ctMemExtMemEq_3.writeMasked32 (wordAlign32 0x60001fa8#32) 0x00000001#32 0xf#4
def ctMemExtMemEq_5 : PhysMem :=
  ctMemExtMemEq_4.writeMasked32 (wordAlign32 0x60001fac#32) 0x60003000#32 0xf#4
def ctMemExtMemEq_6 : PhysMem :=
  ctMemExtMemEq_5.writeMasked32 (wordAlign32 0x60001fb0#32) 0x60003020#32 0xf#4
def ctMemExtMemEq_7 : PhysMem :=
  ctMemExtMemEq_6.writeMasked32 (wordAlign32 0x60001fe8#32) 0x00000000#32 0xf#4
def ctMemExtMemEq_8 : PhysMem :=
  ctMemExtMemEq_7.writeMasked32 (wordAlign32 0x60001fec#32) 0x00000000#32 0xf#4
def ctMemExtMemEq_9 : PhysMem :=
  ctMemExtMemEq_8.writeMasked32 (wordAlign32 0x60001fb4#32) 0x00000000#32 0xf#4
def ctMemExtMemEq_10 : PhysMem :=
  ctMemExtMemEq_9.writeMasked32 (wordAlign32 0x60001fb8#32) 0x00000000#32 0xf#4
def ctMemExtMemEq_11 : PhysMem :=
  ctMemExtMemEq_10.writeMasked32 (wordAlign32 0x60001fbc#32) 0x00000001#32 0xf#4
def ctMemExtMemEq_12 : PhysMem :=
  ctMemExtMemEq_11.writeMasked32 (wordAlign32 0x60001fc0#32) 0x00000000#32 0xf#4
def ctMemExtMemEq_13 : PhysMem :=
  ctMemExtMemEq_12.writeMasked32 (wordAlign32 0x60001fc4#32) 0x60003000#32 0xf#4
def ctMemExtMemEq_14 : PhysMem :=
  ctMemExtMemEq_13.writeMasked32 (wordAlign32 0x60001fc8#32) 0x60003000#32 0xf#4
def ctMemExtMemEq_15 : PhysMem :=
  ctMemExtMemEq_14.writeMasked32 (wordAlign32 0x60001fcc#32) 0x12345678#32 0xf#4
def ctMemExtMemEq_16 : PhysMem :=
  ctMemExtMemEq_15.writeMasked32 (wordAlign32 0x60001fd0#32) 0x60003020#32 0xf#4
def ctMemExtMemEq_17 : PhysMem :=
  ctMemExtMemEq_16.writeMasked32 (wordAlign32 0x60001fd4#32) 0x60003020#32 0xf#4
def ctMemExtMemEq_18 : PhysMem :=
  ctMemExtMemEq_17.writeMasked32 (wordAlign32 0x60001fd8#32) 0x12345678#32 0xf#4
def ctMemExtMemEq_19 : PhysMem :=
  ctMemExtMemEq_18.writeMasked32 (wordAlign32 0x60001fdc#32) 0x00000000#32 0xf#4
def ctMemExtMemEq_20 : PhysMem :=
  ctMemExtMemEq_19.writeMasked32 (wordAlign32 0x60001fe0#32) 0x00000000#32 0xf#4
def ctMemExtMemEq_21 : PhysMem :=
  ctMemExtMemEq_20.writeMasked32 (wordAlign32 0x60001fe4#32) 0x00000001#32 0xf#4
def ctMemExtMemEq_22 : PhysMem :=
  ctMemExtMemEq_21.writeMasked32 (wordAlign32 0x60001fe8#32) 0x00000001#32 0xf#4
def ctMemExtMemEq_23 : PhysMem :=
  ctMemExtMemEq_22.writeMasked32 (wordAlign32 0x60001fec#32) 0x00000000#32 0xf#4
def ctMemExtMemEq_24 : PhysMem :=
  ctMemExtMemEq_23.writeMasked32 (wordAlign32 0x60001fb4#32) 0x00000001#32 0xf#4
def ctMemExtMemEq_25 : PhysMem :=
  ctMemExtMemEq_24.writeMasked32 (wordAlign32 0x60001fb8#32) 0x00000000#32 0xf#4
def ctMemExtMemEq_26 : PhysMem :=
  ctMemExtMemEq_25.writeMasked32 (wordAlign32 0x60001fbc#32) 0x00000000#32 0xf#4
def ctMemExtMemEq_27 : PhysMem :=
  ctMemExtMemEq_26.writeMasked32 (wordAlign32 0x60001fc0#32) 0x00000001#32 0xf#4
def ctMemExtMemEq_28 : PhysMem :=
  ctMemExtMemEq_27.writeMasked32 (wordAlign32 0x60001fc4#32) 0x00000001#32 0xf#4

def ctMemExtMemEqAt : Nat → PhysMem
  | 0 => ctMemExtMemEq_0 | 1 => ctMemExtMemEq_1 | 2 => ctMemExtMemEq_2 | 3 => ctMemExtMemEq_3
  | 4 => ctMemExtMemEq_4 | 5 => ctMemExtMemEq_5 | 6 => ctMemExtMemEq_6 | 7 => ctMemExtMemEq_7
  | 8 => ctMemExtMemEq_8 | 9 => ctMemExtMemEq_9 | 10 => ctMemExtMemEq_10 | 11 => ctMemExtMemEq_11
  | 12 => ctMemExtMemEq_12 | 13 => ctMemExtMemEq_13 | 14 => ctMemExtMemEq_14
  | 15 => ctMemExtMemEq_15 | 16 => ctMemExtMemEq_16 | 17 => ctMemExtMemEq_17
  | 18 => ctMemExtMemEq_18 | 19 => ctMemExtMemEq_19 | 20 => ctMemExtMemEq_20
  | 21 => ctMemExtMemEq_21 | 22 => ctMemExtMemEq_22 | 23 => ctMemExtMemEq_23
  | 24 => ctMemExtMemEq_24 | 25 => ctMemExtMemEq_25 | 26 => ctMemExtMemEq_26
  | 27 => ctMemExtMemEq_27 | _ => ctMemExtMemEq_28

def ctMemEqDcRdSuffix (t : Nat) : BitVec 32 :=
  if t < 63 then
    if t < 26 then
      if t < 19 then 0x12345678#32 else if t < 20 then 0x00000000#32
      else if t < 21 then 0x12345678#32 else 0x00000000#32
    else
      if t < 30 then 0x12345678#32 else if t < 52 then 0x00000000#32
      else if t < 55 then 0x00000001#32 else if t < 60 then 0x00000000#32 else 0x00000001#32
  else
    if t < 103 then
      if t < 70 then 0x00000000#32 else if t < 81 then 0x00000001#32
      else if t < 96 then 0x00000000#32 else 0x00000001#32
    else
      if t < 105 then 0x60003000#32 else if t < 110 then 0x60001000#32
      else if t < 111 then 0x00000001#32 else if t < 115 then 0x60001000#32 else 0x00000000#32

def ctMemCpuPackedEq (t : Nat) : BitVec 4213 :=
  if t < 127 then ctMemPreCpuPacked t else ctMemEqCpuPackedSuffix (t - 127)

def ctMemOutPackedEq (t : Nat) : BitVec 1118 :=
  if t < 126 then ctMemPreOutPacked t else ctMemEqOutPackedSuffix (t - 126)

def ctMemCpuTraceEq (t : Nat) : CpuAclkState.interp :=
  CpuAclkState.unpack (ctMemCpuPackedEq t)

def ctMemOutTraceEq (t : Nat) : VexCoreOut.interp :=
  VexCoreOut.unpack (ctMemOutPackedEq t)

def ctMemDcRdEq (t : Nat) : BitVec 32 :=
  if t < 126 then ctMemPreDcRd t else ctMemEqDcRdSuffix (t - 126)

def ctMemRamTraceEq (t : Nat) : CacheRams16 :=
  mkTraceRams ctMemRamsEq0 (ctMemDcMemEqAt (ctMemDcIdx t))
    (ctMemIcB t) (ctMemIcT t) (ctMemDcT t) (ctMemDcRdEq t)

def ctMemEnvTraceEq (t : Nat) : Bao1xBusEnvState :=
  let p := ctMemEnvIdxBv t
  mkTraceBusEnv ctMemCodeMem (ctMemExtMemEqAt p.1) p.2

end

public section

private def ctMemExtWritesEq : List (BitVec 32 × BitVec 32) :=
  [(0x60001ff0#32, 0x60001000#32), (0x60001fa0#32, 0x60003000#32),
   (0x60001fa4#32, 0x60003020#32), (0x60001fa8#32, 0x00000001#32),
   (0x60001fac#32, 0x60003000#32), (0x60001fb0#32, 0x60003020#32),
   (0x60001fe8#32, 0x00000000#32), (0x60001fec#32, 0x00000000#32),
   (0x60001fb4#32, 0x00000000#32), (0x60001fb8#32, 0x00000000#32),
   (0x60001fbc#32, 0x00000001#32), (0x60001fc0#32, 0x00000000#32),
   (0x60001fc4#32, 0x60003000#32), (0x60001fc8#32, 0x60003000#32),
   (0x60001fcc#32, 0x12345678#32), (0x60001fd0#32, 0x60003020#32),
   (0x60001fd4#32, 0x60003020#32), (0x60001fd8#32, 0x12345678#32),
   (0x60001fdc#32, 0x00000000#32), (0x60001fe0#32, 0x00000000#32),
   (0x60001fe4#32, 0x00000001#32), (0x60001fe8#32, 0x00000001#32),
   (0x60001fec#32, 0x00000000#32), (0x60001fb4#32, 0x00000001#32),
   (0x60001fb8#32, 0x00000000#32), (0x60001fbc#32, 0x00000000#32),
   (0x60001fc0#32, 0x00000001#32), (0x60001fc4#32, 0x00000001#32)]

theorem ctMemRamTraceEq_0_eq : ctMemRamTraceEq 0 = ctMemRamsEq0 :=
  mkTraceRams_eq_preloaded addMulBaseAddr ctMemEqual32Bytes ctMemExtMemEq0 ctMemDataLines

theorem ctMemEq_final_extMem_hasBytes :
    PhysMemHasBytes (ctMemEnvTraceEq ctMemCycles).extMem addMulBaseAddr ctMemEqual32Bytes := by
  change PhysMemHasBytes (writeAlignedWords32 ctMemExtMemEq0 ctMemExtWritesEq)
    addMulBaseAddr ctMemEqual32Bytes
  exact ctWriteAlignedList_preserves_bytes_above (by decide : ctMemEqual32Bytes.size = 408)
    ctMemExtMemEq0_hasBytes (by decide)

theorem ctMemEq_final_extMem_hasWordsX :
    PhysMemHasWords32 (ctMemEnvTraceEq ctMemCycles).extMem ctMemXPtr [ctMemWordX] := by
  change PhysMemHasWords32 (writeAlignedWords32 ctMemExtMemEq0 ctMemExtWritesEq)
    ctMemXPtr [ctMemWordX]
  exact ctWriteAlignedList_preserves_words32_singleton (by decide)
    ctMemExtMemEq0_hasWordsX (by decide)

theorem ctMemEq_final_extMem_hasWordsY :
    PhysMemHasWords32 (ctMemEnvTraceEq ctMemCycles).extMem ctMemYPtr [ctMemWordYEq] := by
  change PhysMemHasWords32 (writeAlignedWords32 ctMemExtMemEq0 ctMemExtWritesEq)
    ctMemYPtr [ctMemWordYEq]
  exact ctWriteAlignedList_preserves_words32_singleton (by decide)
    ctMemExtMemEq0_hasWordsY (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
