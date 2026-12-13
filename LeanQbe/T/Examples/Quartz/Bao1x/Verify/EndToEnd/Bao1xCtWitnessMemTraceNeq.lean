/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemPreData0
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemPreData1
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemNeqData0
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemNeqData1

/-!
# 242-Cycle Hardware Trace Definitions for `ctMemEqual32(1)` (Neq)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceNeq`)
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

def ctMemDcMemNeq_0 : BitVec 10 → BitVec 32 := (ctMemRamsNeq0.dcacheData ⟨0, by decide⟩).mem
def ctMemDcMemNeq_1 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3fc#10 0x60001000#32 ctMemDcMemNeq_0
def ctMemDcMemNeq_2 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3e8#10 0x60003000#32 ctMemDcMemNeq_1
def ctMemDcMemNeq_3 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3e9#10 0x60003020#32 ctMemDcMemNeq_2
def ctMemDcMemNeq_4 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ea#10 0x00000001#32 ctMemDcMemNeq_3
def ctMemDcMemNeq_5 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3eb#10 0x60003000#32 ctMemDcMemNeq_4
def ctMemDcMemNeq_6 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ec#10 0x60003020#32 ctMemDcMemNeq_5
def ctMemDcMemNeq_7 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3fa#10 0x00000000#32 ctMemDcMemNeq_6
def ctMemDcMemNeq_8 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3fb#10 0x00000000#32 ctMemDcMemNeq_7
def ctMemDcMemNeq_9 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ed#10 0x00000000#32 ctMemDcMemNeq_8
def ctMemDcMemNeq_10 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ee#10 0x00000000#32 ctMemDcMemNeq_9
def ctMemDcMemNeq_11 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ef#10 0x00000001#32 ctMemDcMemNeq_10
def ctMemDcMemNeq_12 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f0#10 0x00000000#32 ctMemDcMemNeq_11
def ctMemDcMemNeq_13 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f1#10 0x60003000#32 ctMemDcMemNeq_12
def ctMemDcMemNeq_14 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f2#10 0x60003000#32 ctMemDcMemNeq_13
def ctMemDcMemNeq_15 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f3#10 0x12345678#32 ctMemDcMemNeq_14
def ctMemDcMemNeq_16 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f4#10 0x60003020#32 ctMemDcMemNeq_15
def ctMemDcMemNeq_17 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f5#10 0x60003020#32 ctMemDcMemNeq_16
def ctMemDcMemNeq_18 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f6#10 0xdeadbeef#32 ctMemDcMemNeq_17
def ctMemDcMemNeq_19 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f7#10 0xcc99e897#32 ctMemDcMemNeq_18
def ctMemDcMemNeq_20 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f8#10 0xcc99e897#32 ctMemDcMemNeq_19
def ctMemDcMemNeq_21 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f9#10 0x00000001#32 ctMemDcMemNeq_20
def ctMemDcMemNeq_22 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3fa#10 0x00000001#32 ctMemDcMemNeq_21
def ctMemDcMemNeq_23 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3fb#10 0xcc99e897#32 ctMemDcMemNeq_22
def ctMemDcMemNeq_24 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ed#10 0x00000001#32 ctMemDcMemNeq_23
def ctMemDcMemNeq_25 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ee#10 0xcc99e897#32 ctMemDcMemNeq_24
def ctMemDcMemNeq_26 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3ef#10 0x00000000#32 ctMemDcMemNeq_25
def ctMemDcMemNeq_27 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f0#10 0x00000000#32 ctMemDcMemNeq_26
def ctMemDcMemNeq_28 : BitVec 10 → BitVec 32 :=
  updWordMem10 0x3f1#10 0x00000000#32 ctMemDcMemNeq_27

def ctMemDcMemNeqAt : Nat → (BitVec 10 → BitVec 32)
  | 0 => ctMemDcMemNeq_0 | 1 => ctMemDcMemNeq_1 | 2 => ctMemDcMemNeq_2 | 3 => ctMemDcMemNeq_3
  | 4 => ctMemDcMemNeq_4 | 5 => ctMemDcMemNeq_5 | 6 => ctMemDcMemNeq_6 | 7 => ctMemDcMemNeq_7
  | 8 => ctMemDcMemNeq_8 | 9 => ctMemDcMemNeq_9 | 10 => ctMemDcMemNeq_10 | 11 => ctMemDcMemNeq_11
  | 12 => ctMemDcMemNeq_12 | 13 => ctMemDcMemNeq_13 | 14 => ctMemDcMemNeq_14
  | 15 => ctMemDcMemNeq_15 | 16 => ctMemDcMemNeq_16 | 17 => ctMemDcMemNeq_17
  | 18 => ctMemDcMemNeq_18 | 19 => ctMemDcMemNeq_19 | 20 => ctMemDcMemNeq_20
  | 21 => ctMemDcMemNeq_21 | 22 => ctMemDcMemNeq_22 | 23 => ctMemDcMemNeq_23
  | 24 => ctMemDcMemNeq_24 | 25 => ctMemDcMemNeq_25 | 26 => ctMemDcMemNeq_26
  | 27 => ctMemDcMemNeq_27 | _ => ctMemDcMemNeq_28

def ctMemExtMemNeq_0 : PhysMem := ctMemExtMemNeq0
def ctMemExtMemNeq_1 : PhysMem :=
  ctMemExtMemNeq_0.writeMasked32 (wordAlign32 0x60001ff0#32) 0x60001000#32 0xf#4
def ctMemExtMemNeq_2 : PhysMem :=
  ctMemExtMemNeq_1.writeMasked32 (wordAlign32 0x60001fa0#32) 0x60003000#32 0xf#4
def ctMemExtMemNeq_3 : PhysMem :=
  ctMemExtMemNeq_2.writeMasked32 (wordAlign32 0x60001fa4#32) 0x60003020#32 0xf#4
def ctMemExtMemNeq_4 : PhysMem :=
  ctMemExtMemNeq_3.writeMasked32 (wordAlign32 0x60001fa8#32) 0x00000001#32 0xf#4
def ctMemExtMemNeq_5 : PhysMem :=
  ctMemExtMemNeq_4.writeMasked32 (wordAlign32 0x60001fac#32) 0x60003000#32 0xf#4
def ctMemExtMemNeq_6 : PhysMem :=
  ctMemExtMemNeq_5.writeMasked32 (wordAlign32 0x60001fb0#32) 0x60003020#32 0xf#4
def ctMemExtMemNeq_7 : PhysMem :=
  ctMemExtMemNeq_6.writeMasked32 (wordAlign32 0x60001fe8#32) 0x00000000#32 0xf#4
def ctMemExtMemNeq_8 : PhysMem :=
  ctMemExtMemNeq_7.writeMasked32 (wordAlign32 0x60001fec#32) 0x00000000#32 0xf#4
def ctMemExtMemNeq_9 : PhysMem :=
  ctMemExtMemNeq_8.writeMasked32 (wordAlign32 0x60001fb4#32) 0x00000000#32 0xf#4
def ctMemExtMemNeq_10 : PhysMem :=
  ctMemExtMemNeq_9.writeMasked32 (wordAlign32 0x60001fb8#32) 0x00000000#32 0xf#4
def ctMemExtMemNeq_11 : PhysMem :=
  ctMemExtMemNeq_10.writeMasked32 (wordAlign32 0x60001fbc#32) 0x00000001#32 0xf#4
def ctMemExtMemNeq_12 : PhysMem :=
  ctMemExtMemNeq_11.writeMasked32 (wordAlign32 0x60001fc0#32) 0x00000000#32 0xf#4
def ctMemExtMemNeq_13 : PhysMem :=
  ctMemExtMemNeq_12.writeMasked32 (wordAlign32 0x60001fc4#32) 0x60003000#32 0xf#4
def ctMemExtMemNeq_14 : PhysMem :=
  ctMemExtMemNeq_13.writeMasked32 (wordAlign32 0x60001fc8#32) 0x60003000#32 0xf#4
def ctMemExtMemNeq_15 : PhysMem :=
  ctMemExtMemNeq_14.writeMasked32 (wordAlign32 0x60001fcc#32) 0x12345678#32 0xf#4
def ctMemExtMemNeq_16 : PhysMem :=
  ctMemExtMemNeq_15.writeMasked32 (wordAlign32 0x60001fd0#32) 0x60003020#32 0xf#4
def ctMemExtMemNeq_17 : PhysMem :=
  ctMemExtMemNeq_16.writeMasked32 (wordAlign32 0x60001fd4#32) 0x60003020#32 0xf#4
def ctMemExtMemNeq_18 : PhysMem :=
  ctMemExtMemNeq_17.writeMasked32 (wordAlign32 0x60001fd8#32) 0xdeadbeef#32 0xf#4
def ctMemExtMemNeq_19 : PhysMem :=
  ctMemExtMemNeq_18.writeMasked32 (wordAlign32 0x60001fdc#32) 0xcc99e897#32 0xf#4
def ctMemExtMemNeq_20 : PhysMem :=
  ctMemExtMemNeq_19.writeMasked32 (wordAlign32 0x60001fe0#32) 0xcc99e897#32 0xf#4
def ctMemExtMemNeq_21 : PhysMem :=
  ctMemExtMemNeq_20.writeMasked32 (wordAlign32 0x60001fe4#32) 0x00000001#32 0xf#4
def ctMemExtMemNeq_22 : PhysMem :=
  ctMemExtMemNeq_21.writeMasked32 (wordAlign32 0x60001fe8#32) 0x00000001#32 0xf#4
def ctMemExtMemNeq_23 : PhysMem :=
  ctMemExtMemNeq_22.writeMasked32 (wordAlign32 0x60001fec#32) 0xcc99e897#32 0xf#4
def ctMemExtMemNeq_24 : PhysMem :=
  ctMemExtMemNeq_23.writeMasked32 (wordAlign32 0x60001fb4#32) 0x00000001#32 0xf#4
def ctMemExtMemNeq_25 : PhysMem :=
  ctMemExtMemNeq_24.writeMasked32 (wordAlign32 0x60001fb8#32) 0xcc99e897#32 0xf#4
def ctMemExtMemNeq_26 : PhysMem :=
  ctMemExtMemNeq_25.writeMasked32 (wordAlign32 0x60001fbc#32) 0x00000000#32 0xf#4
def ctMemExtMemNeq_27 : PhysMem :=
  ctMemExtMemNeq_26.writeMasked32 (wordAlign32 0x60001fc0#32) 0x00000000#32 0xf#4
def ctMemExtMemNeq_28 : PhysMem :=
  ctMemExtMemNeq_27.writeMasked32 (wordAlign32 0x60001fc4#32) 0x00000000#32 0xf#4

def ctMemExtMemNeqAt : Nat → PhysMem
  | 0 => ctMemExtMemNeq_0 | 1 => ctMemExtMemNeq_1 | 2 => ctMemExtMemNeq_2 | 3 => ctMemExtMemNeq_3
  | 4 => ctMemExtMemNeq_4 | 5 => ctMemExtMemNeq_5 | 6 => ctMemExtMemNeq_6 | 7 => ctMemExtMemNeq_7
  | 8 => ctMemExtMemNeq_8 | 9 => ctMemExtMemNeq_9 | 10 => ctMemExtMemNeq_10
  | 11 => ctMemExtMemNeq_11 | 12 => ctMemExtMemNeq_12 | 13 => ctMemExtMemNeq_13
  | 14 => ctMemExtMemNeq_14 | 15 => ctMemExtMemNeq_15 | 16 => ctMemExtMemNeq_16
  | 17 => ctMemExtMemNeq_17 | 18 => ctMemExtMemNeq_18 | 19 => ctMemExtMemNeq_19
  | 20 => ctMemExtMemNeq_20 | 21 => ctMemExtMemNeq_21 | 22 => ctMemExtMemNeq_22
  | 23 => ctMemExtMemNeq_23 | 24 => ctMemExtMemNeq_24 | 25 => ctMemExtMemNeq_25
  | 26 => ctMemExtMemNeq_26 | 27 => ctMemExtMemNeq_27 | _ => ctMemExtMemNeq_28

def ctMemNeqDcRdSuffix (t : Nat) : BitVec 32 :=
  if t < 60 then
    if t < 37 then
      if t < 19 then 0xdeadbeef#32 else if t < 20 then 0x00000000#32
      else if t < 21 then 0x12345678#32 else if t < 26 then 0x00000000#32
      else if t < 30 then 0xdeadbeef#32 else 0x00000000#32
    else
      if t < 41 then 0xcc99e897#32 else if t < 52 then 0x00000000#32
      else if t < 55 then 0x00000001#32 else if t < 56 then 0x00000000#32
      else if t < 59 then 0xcc99e897#32 else 0x00000000#32
  else
    if t < 85 then
      if t < 63 then 0x00000001#32 else if t < 64 then 0x00000000#32
      else if t < 67 then 0xcc99e897#32 else if t < 70 then 0x00000000#32
      else if t < 81 then 0x00000001#32 else 0x00000000#32
    else
      if t < 105 then
        if t < 90 then 0xcc99e897#32 else if t < 103 then 0x00000000#32 else 0x60003000#32
      else
        if t < 110 then 0x60001000#32 else if t < 111 then 0x00000000#32
        else if t < 115 then 0x60001000#32 else 0x00000000#32

def ctMemCpuPackedNeq (t : Nat) : BitVec 4213 :=
  if t < 127 then ctMemPreCpuPacked t else ctMemNeqCpuPackedSuffix (t - 127)

def ctMemOutPackedNeq (t : Nat) : BitVec 1118 :=
  if t < 126 then ctMemPreOutPacked t else ctMemNeqOutPackedSuffix (t - 126)

def ctMemCpuTraceNeq (t : Nat) : CpuAclkState.interp :=
  CpuAclkState.unpack (ctMemCpuPackedNeq t)

def ctMemOutTraceNeq (t : Nat) : VexCoreOut.interp :=
  VexCoreOut.unpack (ctMemOutPackedNeq t)

def ctMemDcRdNeq (t : Nat) : BitVec 32 :=
  if t < 126 then ctMemPreDcRd t else ctMemNeqDcRdSuffix (t - 126)

def ctMemRamTraceNeq (t : Nat) : CacheRams16 :=
  mkTraceRams ctMemRamsNeq0 (ctMemDcMemNeqAt (ctMemDcIdx t))
    (ctMemIcB t) (ctMemIcT t) (ctMemDcT t) (ctMemDcRdNeq t)

def ctMemEnvTraceNeq (t : Nat) : Bao1xBusEnvState :=
  let p := ctMemEnvIdxBv t
  mkTraceBusEnv ctMemCodeMem (ctMemExtMemNeqAt p.1) p.2

end

public section

private def ctMemExtWritesNeq : List (BitVec 32 × BitVec 32) :=
  [(0x60001ff0#32, 0x60001000#32), (0x60001fa0#32, 0x60003000#32),
   (0x60001fa4#32, 0x60003020#32), (0x60001fa8#32, 0x00000001#32),
   (0x60001fac#32, 0x60003000#32), (0x60001fb0#32, 0x60003020#32),
   (0x60001fe8#32, 0x00000000#32), (0x60001fec#32, 0x00000000#32),
   (0x60001fb4#32, 0x00000000#32), (0x60001fb8#32, 0x00000000#32),
   (0x60001fbc#32, 0x00000001#32), (0x60001fc0#32, 0x00000000#32),
   (0x60001fc4#32, 0x60003000#32), (0x60001fc8#32, 0x60003000#32),
   (0x60001fcc#32, 0x12345678#32), (0x60001fd0#32, 0x60003020#32),
   (0x60001fd4#32, 0x60003020#32), (0x60001fd8#32, 0xdeadbeef#32),
   (0x60001fdc#32, 0xcc99e897#32), (0x60001fe0#32, 0xcc99e897#32),
   (0x60001fe4#32, 0x00000001#32), (0x60001fe8#32, 0x00000001#32),
   (0x60001fec#32, 0xcc99e897#32), (0x60001fb4#32, 0x00000001#32),
   (0x60001fb8#32, 0xcc99e897#32), (0x60001fbc#32, 0x00000000#32),
   (0x60001fc0#32, 0x00000000#32), (0x60001fc4#32, 0x00000000#32)]

theorem ctMemRamTraceNeq_0_eq : ctMemRamTraceNeq 0 = ctMemRamsNeq0 :=
  mkTraceRams_eq_preloaded addMulBaseAddr ctMemEqual32Bytes ctMemExtMemNeq0 ctMemDataLines

theorem ctMemNeq_final_extMem_hasBytes :
    PhysMemHasBytes (ctMemEnvTraceNeq ctMemCycles).extMem addMulBaseAddr ctMemEqual32Bytes := by
  change PhysMemHasBytes (writeAlignedWords32 ctMemExtMemNeq0 ctMemExtWritesNeq)
    addMulBaseAddr ctMemEqual32Bytes
  exact ctWriteAlignedList_preserves_bytes_above (by decide : ctMemEqual32Bytes.size = 408)
    ctMemExtMemNeq0_hasBytes (by decide)

theorem ctMemNeq_final_extMem_hasWordsX :
    PhysMemHasWords32 (ctMemEnvTraceNeq ctMemCycles).extMem ctMemXPtr [ctMemWordX] := by
  change PhysMemHasWords32 (writeAlignedWords32 ctMemExtMemNeq0 ctMemExtWritesNeq)
    ctMemXPtr [ctMemWordX]
  exact ctWriteAlignedList_preserves_words32_singleton (by decide)
    ctMemExtMemNeq0_hasWordsX (by decide)

theorem ctMemNeq_final_extMem_hasWordsY :
    PhysMemHasWords32 (ctMemEnvTraceNeq ctMemCycles).extMem ctMemYPtr [ctMemWordYNeq] := by
  change PhysMemHasWords32 (writeAlignedWords32 ctMemExtMemNeq0 ctMemExtWritesNeq)
    ctMemYPtr [ctMemWordYNeq]
  exact ctWriteAlignedList_preserves_words32_singleton (by decide)
    ctMemExtMemNeq0_hasWordsY (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
