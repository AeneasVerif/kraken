/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Rv32.Examples.CtMemEqual32BytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xConcreteWitness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObsBase
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import Lean

/-!
# Shared Infrastructure for Concrete Live-Bao1x Constant-Time Execution Witnesses
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon`)

100% Kraken-free & compiler-free (`0` `Kraken.*` imports, `0` `LeanQbe.T.IL` imports, strictly
`<= std3`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings) reusable helpers for
lifting concrete kernel-checked `Core.stepCpuAclk` execution traces to full 3-clock-domain
`VexCoreBusStep` (`Core.qVexRiscvCore ⊗ CacheRams16 ⊗ Bao1xBusEnvState`) traces with bit-exact
`coreTimingTrace` projections, plus shared initial states and balanced-tree RAM/bus schedules for:
- `addMul32` Run A `(6, 7, 0) → 42` vs Run B `(13, 19, 5) → 252` (`41` cycles),
- `ctMemEqual32` Run Eq `[0x12345678] == [0x12345678] → 1` vs Run Neq
  `[0x12345678] != [0xdeadbeef] → 0` (`242` cycles).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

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
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

@[expose] public section

/-! ## 1. 3-Clock-Domain `VexCoreBusStep` Trace Constructors & Timing-Trace Lifter -/

/-- Closed-loop per-cycle `VexCoreIn` feeding both `ramTrace t` and `envTrace t`. -/
def ctVexEffInputs (ramTrace : Nat → CacheRams16) (envTrace : Nat → Bao1xBusEnvState)
    (t : Nat) : VexCoreIn.interp :=
  KrakenRefines.feedRamsToVexCore (ramTrace t) (feedVexCoreBusEnv (envTrace t) addMulBaseVexIn)

/-- Closed-loop 3-clock-domain `VexCoreState ⊗ CacheRams16` trace starting from `core0`. -/
def ctVexStateTrace (core0 : VexCoreState.interp) (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (t : Nat) :
    CoreInv.CoreWithRams VexCoreState.interp :=
  (qVexRiscvCore.stateAt core0 (ctVexEffInputs ramTrace envTrace) t, ramTrace t)

/-- Closed-loop per-cycle `VexCoreOut` emitted by `qVexRiscvCore.stepFn` along `ctVexStateTrace`. -/
def ctVexOutTrace (core0 : VexCoreState.interp) (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (t : Nat) : VexCoreOut.interp :=
  (qVexRiscvCore.stepFn (ctVexStateTrace core0 ramTrace envTrace t).1
    (ctVexEffInputs ramTrace envTrace t)).2

/-! ## 2. Concrete Initial States & Shared Schedules for `addMul32` and `ctMemEqual32(1)` -/

abbrev addMulBArgA0 : BitVec 32 := 13#32
abbrev addMulBArgA1 : BitVec 32 := 19#32
abbrev addMulBArgA2 : BitVec 32 := 5#32

def addMulBCore0 : VexCoreState.interp :=
  mkCleanCoreState addMulBaseAddr addMulRa addMulSp0 addMulBArgA0 addMulBArgA1 addMulBArgA2

abbrev ctMemXPtr     : BitVec 32 := 0x6000_3000#32
abbrev ctMemYPtr     : BitVec 32 := 0x6000_3020#32
abbrev ctMemWordX    : BitVec 32 := 0x12345678#32
abbrev ctMemWordYEq  : BitVec 32 := 0x12345678#32
abbrev ctMemWordYNeq : BitVec 32 := 0xdeadbeef#32
abbrev ctMemN        : BitVec 32 := 1#32
abbrev ctMemCycles   : Nat       := 242
abbrev ctMemDivCycle : Nat       := 126

def ctMemDataLines : List (BitVec 32) :=
  [0x6000_1fa0#32, 0x6000_1fc0#32, 0x6000_1fe0#32, ctMemXPtr, ctMemYPtr]

def ctMemCodeMem : PhysMem :=
  mkCodeMem addMulBaseAddr ctMemEqual32Bytes

def ctMemExtMemEq0 : PhysMem :=
  writeWords32 ctMemYPtr [ctMemWordYEq] (writeWords32 ctMemXPtr [ctMemWordX] ctMemCodeMem)

def ctMemExtMemNeq0 : PhysMem :=
  writeWords32 ctMemYPtr [ctMemWordYNeq] (writeWords32 ctMemXPtr [ctMemWordX] ctMemCodeMem)

def ctMemCore0 : VexCoreState.interp :=
  mkCleanCoreState addMulBaseAddr addMulRa addMulSp0 ctMemXPtr ctMemYPtr ctMemN

def ctMemRamsEq0 : CacheRams16 :=
  mkPreloadedCacheRams16 addMulBaseAddr ctMemEqual32Bytes ctMemExtMemEq0 ctMemDataLines

def ctMemRamsNeq0 : CacheRams16 :=
  mkPreloadedCacheRams16 addMulBaseAddr ctMemEqual32Bytes ctMemExtMemNeq0 ctMemDataLines

def ctMemBusEnvEq0 : Bao1xBusEnvState :=
  Bao1xBusEnvState.init ctMemCodeMem ctMemExtMemEq0

def ctMemBusEnvNeq0 : Bao1xBusEnvState :=
  Bao1xBusEnvState.init ctMemCodeMem ctMemExtMemNeq0

/-- Shared `dcacheData[0]` write-snapshot index schedule across Eq/Neq `ctMemEqual32(1)` runs. -/
def ctMemDcIdx (t : Nat) : Nat :=
  if t < 76 then
    if t < 20 then
      if t < 9 then
        if t < 7 then 0 else if t < 8 then 1 else 2
      else
        if t < 10 then 3 else if t < 14 then 4 else if t < 18 then 5 else 6
    else
      if t < 30 then
        if t < 22 then 7 else if t < 26 then 8 else 9
      else
        if t < 38 then 10 else if t < 56 then 11 else if t < 67 then 12 else 13
  else
    if t < 174 then
      if t < 119 then
        if t < 104 then 14 else if t < 110 then 15 else 16
      else
        if t < 147 then 17 else if t < 158 then 18 else if t < 169 then 19 else 20
    else
      if t < 195 then
        if t < 183 then 21 else if t < 187 then 22 else if t < 191 then 23 else 24
      else
        if t < 203 then 25 else if t < 218 then 26 else if t < 231 then 27 else 28

/-- Shared `icacheBanks[0].rdReg` schedule across Eq/Neq `ctMemEqual32(1)` runs. -/
def ctMemIcB (t : Nat) : BitVec 64 :=
  if t < 125 then
    if t < 55 then
      if t < 27 then
        if t < 11 then
          if t < 1 then 0x0000000000000000#64 else if t < 3 then 0x04112823fa010113#64
          else if t < 5 then 0x00b1222300a12023#64 else if t < 7 then 0x0001228300c12423#64
          else 0x0041228300512623#64
        else
          if t < 15 then 0x0000029300512823#64 else if t < 17 then 0x0000029304512423#64
          else if t < 19 then 0x0481228304512623#64 else if t < 23 then 0x04c1228300512a23#64
          else 0x0040006f00512c23#64
      else
        if t < 41 then
          if t < 30 then 0x0081230301412283#64 else if t < 34 then 0x00512e230062b2b3#64
          else if t < 36 then 0x0402946301c12283#64 else if t < 39 then 0x0000031301812283#64
          else 0x0402946301c12283#64
        else
          if t < 45 then 0x0000031301812283#64 else if t < 46 then 0x0012b293406282b3#64
          else if t < 47 then 0x0141228300008067#64 else if t < 49 then 0x006292b300200313#64
          else if t < 53 then 0x00c1228302512023#64 else 0x006282b302012303#64
    else
      if t < 89 then
        if t < 69 then
          if t < 58 then 0x0241228302512223#64 else if t < 60 then 0x006282b302012303#64
          else if t < 64 then 0x0241228302512223#64 else if t < 68 then 0x0281228302512423#64
          else 0x0241228302512223#64
        else
          if t < 73 then 0x0281228302512423#64 else if t < 77 then 0x0012c3830002c303#64
          else if t < 78 then 0x0281228302512423#64 else if t < 82 then 0x0012c3830002c303#64
          else if t < 86 then 0x0073633300839393#64 else 0x010393930022c383#64
      else
        if t < 107 then
          if t < 94 then 0x0032c38300736333#64 else if t < 98 then 0x007362b301839393#64
          else if t < 101 then 0x0101228302512623#64 else if t < 103 then 0x006282b302012303#64
          else 0x0301228302512823#64
        else
          if t < 111 then 0x0341228302512a23#64 else if t < 112 then 0x0301228302512823#64
          else if t < 116 then 0x0341228302512a23#64 else if t < 120 then 0x0012c3830002c303#64
          else if t < 121 then 0x0341228302512a23#64 else 0x0012c3830002c303#64
  else
    if t < 193 then
      if t < 160 then
        if t < 144 then
          if t < 129 then 0x0073633300839393#64 else if t < 132 then 0x010393930022c383#64
          else if t < 137 then 0x0032c38300736333#64 else if t < 141 then 0x007362b301839393#64
          else 0x02c1228302512c23#64
        else
          if t < 146 then 0x0062c2b303812303#64 else if t < 149 then 0x0181228302512e23#64
          else if t < 151 then 0x0062c2b303812303#64 else if t < 155 then 0x0181228302512e23#64
          else if t < 157 then 0x0062e2b303c12303#64 else 0x0141228304512023#64
      else
        if t < 175 then
          if t < 162 then 0x0062e2b303c12303#64 else if t < 166 then 0x0141228304512023#64
          else if t < 168 then 0x006282b300100313#64 else if t < 171 then 0x0441228304512223#64
          else 0x0401228304512423#64
        else
          if t < 176 then 0x0441228304512223#64 else if t < 180 then 0x0401228304512423#64
          else if t < 184 then 0x0481228304512623#64 else if t < 188 then 0x04c1228300512a23#64
          else if t < 192 then 0xeb5ff06f00512c23#64 else 0x0000000000000000#64
    else
      if t < 220 then
        if t < 206 then
          if t < 195 then 0x0081230301412283#64 else if t < 199 then 0x00512e230062b2b3#64
          else if t < 201 then 0x0402946301c12283#64 else if t < 204 then 0x0000031301812283#64
          else 0x0402946301c12283#64
        else
          if t < 210 then 0x0000031301812283#64 else if t < 213 then 0x0012b293406282b3#64
          else if t < 215 then 0x0201228302512023#64 else if t < 217 then 0x0000039300100313#64
          else if t < 219 then 0x00734333405002b3#64 else 0x0201228302512023#64
      else
        if t < 230 then
          if t < 222 then 0x0000039300100313#64 else if t < 224 then 0x00734333405002b3#64
          else if t < 226 then 0x0063c2b300537333#64 else if t < 228 then 0x0241250302512223#64
          else 0x0601011305012083#64
        else
          if t < 233 then 0x0141228300008067#64 else if t < 234 then 0x0241250302512223#64
          else if t < 236 then 0x0601011305012083#64 else if t < 239 then 0x0141228300008067#64
          else if t < 241 then 0x006292b300200313#64 else 0x04112823fa010113#64

/-- Shared `icacheTags[0].rdReg` schedule across Eq/Neq `ctMemEqual32(1)` runs. -/
def ctMemIcT (t : Nat) : BitVec 22 :=
  if t < 1 then 0x000000#22 else 0x180001#22

/-- Shared `dcacheTags[0].rdReg` schedule across Eq/Neq `ctMemEqual32(1)` runs. -/
def ctMemDcT (t : Nat) : BitVec 22 :=
  if t < 102 then
    if t < 5 then 0x000000#22 else if t < 83 then 0x180005#22 else 0x18000d#22
  else
    if t < 126 then 0x180005#22 else if t < 145 then 0x18000d#22 else if t < 241 then 0x180005#22
    else 0x18000d#22

/-- Shared prefix (`t < 126`) `dcacheData[0].rdReg` schedule across Eq/Neq `ctMemEqual32(1)`. -/
def ctMemPreDcRd (t : Nat) : BitVec 32 :=
  if t < 56 then
    if t < 32 then
      if t < 9 then 0x00000000#32 else if t < 12 then 0x60003000#32
      else if t < 13 then 0x00000000#32 else if t < 16 then 0x60003020#32 else 0x00000000#32
    else
      if t < 36 then 0x00000001#32 else if t < 42 then 0x00000000#32
      else if t < 46 then 0x00000001#32 else if t < 55 then 0x00000000#32 else 0x60003000#32
  else
    if t < 102 then
      if t < 71 then 0x00000000#32 else if t < 74 then 0x60003000#32
      else if t < 80 then 0x00000000#32 else if t < 83 then 0x60003000#32 else 0x12345678#32
    else
      if t < 103 then 0x00000000#32 else if t < 104 then 0x60003020#32
      else if t < 114 then 0x00000000#32 else if t < 117 then 0x60003020#32
      else if t < 123 then 0x00000000#32 else 0x60003020#32

/-- Shared `(extMemIdx, bValid)` bus-environment schedule across Eq/Neq `ctMemEqual32(1)` runs. -/
def ctMemEnvIdxBv (t : Nat) : Nat × BitVec 1 :=
  if t < 106 then
    if t < 24 then
      if t < 15 then
        if t < 8 then (0, 0#1) else if t < 9 then (1, 1#1) else if t < 10 then (2, 1#1)
        else if t < 11 then (3, 1#1) else if t < 12 then (4, 1#1) else (4, 0#1)
      else
        if t < 20 then
          if t < 16 then (5, 1#1) else if t < 19 then (5, 0#1) else (6, 1#1)
        else
          if t < 21 then (6, 0#1) else if t < 22 then (7, 1#1) else if t < 23 then (7, 0#1)
          else (8, 1#1)
    else
      if t < 57 then
        if t < 31 then
          if t < 27 then (8, 0#1) else if t < 28 then (9, 1#1) else (9, 0#1)
        else
          if t < 32 then (10, 1#1) else if t < 39 then (10, 0#1) else if t < 40 then (11, 1#1)
          else (11, 0#1)
      else
        if t < 69 then
          if t < 58 then (12, 1#1) else if t < 68 then (12, 0#1) else (13, 1#1)
        else
          if t < 77 then (13, 0#1) else if t < 78 then (14, 1#1) else if t < 105 then (14, 0#1)
          else (15, 1#1)
  else
    if t < 184 then
      if t < 149 then
        if t < 111 then (15, 0#1) else if t < 112 then (16, 1#1) else if t < 120 then (16, 0#1)
        else if t < 121 then (17, 1#1) else if t < 148 then (17, 0#1) else (18, 1#1)
      else
        if t < 170 then
          if t < 159 then (18, 0#1) else if t < 160 then (19, 1#1) else (19, 0#1)
        else
          if t < 171 then (20, 1#1) else if t < 175 then (20, 0#1) else if t < 176 then (21, 1#1)
          else (21, 0#1)
    else
      if t < 197 then
        if t < 189 then
          if t < 185 then (22, 1#1) else if t < 188 then (22, 0#1) else (23, 1#1)
        else
          if t < 192 then (23, 0#1) else if t < 193 then (24, 1#1) else if t < 196 then (24, 0#1)
          else (25, 1#1)
      else
        if t < 219 then
          if t < 204 then (25, 0#1) else if t < 205 then (26, 1#1) else (26, 0#1)
        else
          if t < 220 then (27, 1#1) else if t < 232 then (27, 0#1) else if t < 233 then (28, 1#1)
          else (28, 0#1)

/-! ### Lockstep Prefix Definitional Tuple Checkers -/

/-- Scalar check that Eq and Neq RAM/bus traces present identical registered inputs to `Core`. -/
def checkCtPreFeed (ramEq ramNeq : CacheRams16) (envEq envNeq : Bao1xBusEnvState) : Bool :=
  ((ramNeq.icacheBanks ⟨0, by decide⟩).rdReg == (ramEq.icacheBanks ⟨0, by decide⟩).rdReg) &&
  ((ramNeq.icacheTags ⟨0, by decide⟩).rdReg == (ramEq.icacheTags ⟨0, by decide⟩).rdReg) &&
  ((ramNeq.dcacheTags ⟨0, by decide⟩).rdReg == (ramEq.dcacheTags ⟨0, by decide⟩).rdReg) &&
  ((ramNeq.dcacheData ⟨0, by decide⟩).rdReg == (ramEq.dcacheData ⟨0, by decide⟩).rdReg) &&
  (envNeq.bValid == envEq.bValid)

/-- Tuple type capturing one lockstep Eq/Neq prefix cycle checked by definitional `Eq`. -/
abbrev CtPreCycleTuple : Type :=
  CtCycleTuple ×
    CpuAclkState.interp × CpuAclkState.interp ×
    CpuAclkState.interp × CpuAclkState.interp ×
    VexCoreOut.interp × VexCoreOut.interp × Bool ×
    CacheRams16 × CacheRams16 × Bool × Bao1xBusEnvState × Bao1xBusEnvState × Bool

/-- Single-cycle actual computation tuple for lockstep Eq/Neq `CtCycleStep`. -/
def ctPreCycleActual
    (cpuEq cpuNeq : Nat → CpuAclkState.interp)
    (ramEq ramNeq : Nat → CacheRams16)
    (envEq envNeq : Nat → Bao1xBusEnvState)
    (outEq outNeq : Nat → VexCoreOut.interp)
    (ra : BitVec 32) (t : Nat) : CtPreCycleTuple :=
  (ctCycleActual cpuEq ramEq envEq outEq ra t,
   cpuEq t, cpuNeq t, cpuEq (t + 1), cpuNeq (t + 1), outEq t, outNeq t,
   checkCtPreFeed (ramEq t) (ramNeq t) (envEq t) (envNeq t),
   ramNeq t, ramNeq (t + 1), checkCtRamsStep (ramNeq t) (ramNeq (t + 1)) (outNeq t),
   envNeq t, envNeq (t + 1), checkCtBusStep (outNeq t))

/-- Single-cycle expected tuple matched definitionally against `ctPreCycleActual`. -/
def ctPreCycleExpected
    (cpuEq : Nat → CpuAclkState.interp)
    (ramEq ramNeq : Nat → CacheRams16)
    (envEq envNeq : Nat → Bao1xBusEnvState)
    (outEq outNeq : Nat → VexCoreOut.interp)
    (midCpu0 midCpu1 : CpuAclkState.interp) (midOut0 : VexCoreOut.interp)
    (t : Nat) : CtPreCycleTuple :=
  let ram0 := ramNeq t
  let ram1 := ramNeq (t + 1)
  let env0 := envNeq t
  let out0 := outNeq t
  (ctCycleExpected cpuEq ramEq envEq outEq t,
   midCpu0, midCpu0, midCpu1, midCpu1, midOut0, midOut0, true,
   mkTraceRamsSame ram0, nextTraceRams ram0 ram1 out0, true,
   mkTraceBusEnv env0.codeMem env0.extMem env0.bValid, nextTraceBusEnv env0 out0, true)

end

public section

/-! ## 3. Universal Lifting & Disjoint-Memory Preservation Lemmas -/

private theorem ctVexEffInputs_ticks (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (k : Nat) :
    qget((ctVexEffInputs ramTrace envTrace k) .ticks) = (1#1, 1#1, 1#1, ()) := rfl

private theorem ctVexEffInputs_rst (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (k : Nat) :
    qget((ctVexEffInputs ramTrace envTrace k) .rst) = 0#1 := rfl

private theorem ctVexEffInputs_dbgRst (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (k : Nat) :
    qget((ctVexEffInputs ramTrace envTrace k) .debugReset) = 0#1 := rfl

private theorem ctVexEffInputs_jtag (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (k : Nat) :
    qget((ctVexEffInputs ramTrace envTrace k) .jtag) = Debug.JtagDataPinsIn.default := rfl

private theorem ctVexEffInputs_cpuIn_eq (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (k : Nat) :
    let _inp := ctVexEffInputs ramTrace envTrace k
    (0#1, qget(_inp.externalResetVector), qget(_inp.extIrq), qget(_inp.ibusRsp),
     qget(_inp.dbusAxi), qget(_inp.sramRd), Debug.DebugAclkMooreOut.default, 0#1, ()) =
    feedRamsToCpuAclk (ramTrace k) (feedCoreBusEnv (envTrace k) addMulBaseCpuIn) := rfl

private theorem ct_quiescent_fcc_eq (st : VexCoreState.interp)
    (hQ : DebugAclkQuiescentZero qget(st.debugAclk))
    (hJ : JtagTckQuiescent qget(st.jtagTckPos) qget(st.jtagTckNeg)) :
    qget(st.jtagTckPos.flowCcSrc.target) = qget(st.debugAclk.jtagAclk.flowCcDst.buf0) := by
  rcases st with ⟨cpu, ⟨p, s, ja, inj, ⟨⟩⟩, ⟨tap, ⟨tgt, dat, ⟨⟩⟩, ⟨⟩⟩, tn, ⟨⟩⟩
  rcases hQ with ⟨_, _, _, _, hJtagAclk, _⟩
  rcases hJ with ⟨hTp, _⟩
  dsimp only [QPath.get, QType.structGetAt] at hJtagAclk hTp ⊢
  rw [hJtagAclk]
  rcases hTp with h1 | h2
  · have hEq : tgt = 0#1 := congrArg (fun x : Debug.JtagTckPosState.interp => x.2.1.1) h1
    rw [hEq]; rfl
  · have hEq : tgt = 0#1 := congrArg (fun x : Debug.JtagTckPosState.interp => x.2.1.1) h2
    rw [hEq]; rfl

/-- Universal lift from a kernel-checked `N`-cycle `CtCycleStep` witness to a complete
3-clock-domain `VexCoreBusStep` execution trace with exact `coreTimingTrace` coupling. -/
theorem vexCoreBusRun_of_cpuTrace
    (core0 : VexCoreState.interp) (cpuTrace : Nat → CpuAclkState.interp)
    (ramTrace : Nat → CacheRams16) (envTrace : Nat → Bao1xBusEnvState)
    (outTrace : Nat → VexCoreOut.interp) (ra : BitVec 32) (N : Nat)
    (hCpu0 : cpuTrace 0 = qget(core0.cpuAclk))
    (hQ0 : DebugAclkQuiescentZero qget(core0.debugAclk))
    (hJ0 : JtagTckQuiescent qget(core0.jtagTckPos) qget(core0.jtagTckNeg))
    (hAll : ∀ t < N, CtCycleStep cpuTrace ramTrace envTrace outTrace ra t) :
    let vs := ctVexStateTrace core0 ramTrace envTrace
    let outs := ctVexOutTrace core0 ramTrace envTrace
    (∀ t ≤ N, qget((vs t).1 .cpuAclk) = cpuTrace t ∧ DebugAclkIdle qget((vs t).1 .debugAclk)) ∧
    (∀ t < N, outs t = outTrace t) ∧
    (∀ t < N,
      VexCoreBusStep (vs t) (envTrace t) addMulBaseVexIn (vs (t + 1)) (envTrace (t + 1))) ∧
    (∀ t < N,
      qget((vs t).1 .jtagTckPos.flowCcSrc.target) =
        qget((vs t).1 .debugAclk.jtagAclk.flowCcDst.buf0)) ∧
    (∀ t < N, absPc qget((vs t).1 .cpuAclk) ≠ ra) ∧
    coreTimingTrace (fun t => qget((vs t).1 .cpuAclk)) outs N =
      coreTimingTrace cpuTrace outTrace N := by
  have hInv : ∀ t ≤ N,
      let _qT := qVexRiscvCore.stateAt core0 (ctVexEffInputs ramTrace envTrace) t
      qget(_qT.cpuAclk) = cpuTrace t ∧
      DebugAclkQuiescentZero qget(_qT.debugAclk) ∧
      JtagTckQuiescent qget(_qT.jtagTckPos) qget(_qT.jtagTckNeg) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨hCpu0.symm, hQ0, hJ0⟩
    | succ k ih =>
      intro hle
      obtain ⟨hCpuK, hQK, hJK⟩ := ih (Nat.le_of_succ_le hle)
      obtain ⟨tap, ds, df, hStep, hEb, _, _, _⟩ := hAll k (Nat.lt_of_succ_le hle)
      have hLift := qVexRiscvCore_step_of_cpuStep
        (qVexRiscvCore.stateAt core0 (ctVexEffInputs ramTrace envTrace) k)
        (ctVexEffInputs ramTrace envTrace k)
        (cpuTrace (k + 1)) (outTrace k) (Debug.DebugCoreTapIn.unpack tap) ds df
        hQK hJK (ctVexEffInputs_ticks ramTrace envTrace k)
        (ctVexEffInputs_rst ramTrace envTrace k)
        (ctVexEffInputs_dbgRst ramTrace envTrace k)
        (ctVexEffInputs_jtag ramTrace envTrace k)
        (by rw [hCpuK, ctVexEffInputs_cpuIn_eq ramTrace envTrace k]; exact hStep) hEb
      exact ⟨hLift.1, hLift.2.2.1, hLift.2.2.2⟩
  have hOut : ∀ t < N, ctVexOutTrace core0 ramTrace envTrace t = outTrace t := by
    intro t ht
    obtain ⟨hCpuT, hQT, hJT⟩ := hInv t (Nat.le_of_lt ht)
    obtain ⟨tap, ds, df, hStep, hEb, _, _, _⟩ := hAll t ht
    have hLift := qVexRiscvCore_step_of_cpuStep
      (qVexRiscvCore.stateAt core0 (ctVexEffInputs ramTrace envTrace) t)
      (ctVexEffInputs ramTrace envTrace t)
      (cpuTrace (t + 1)) (outTrace t) (Debug.DebugCoreTapIn.unpack tap) ds df
      hQT hJT (ctVexEffInputs_ticks ramTrace envTrace t)
      (ctVexEffInputs_rst ramTrace envTrace t)
      (ctVexEffInputs_dbgRst ramTrace envTrace t)
      (ctVexEffInputs_jtag ramTrace envTrace t)
      (by rw [hCpuT, ctVexEffInputs_cpuIn_eq ramTrace envTrace t]; exact hStep) hEb
    exact hLift.2.1
  refine ⟨?_, hOut, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨hC, hQ, _⟩ := hInv t ht
    exact ⟨hC, hQ.1⟩
  · intro t ht
    obtain ⟨_, _, _, _, _, hRams, hBus, _⟩ := hAll t ht
    have hOt := hOut t ht
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · change CacheRams16Step (projCmdsFromCoreOut (ctVexOutTrace core0 ramTrace envTrace t))
        (ramTrace t) (ramTrace (t + 1))
      rw [hOt]
      exact hRams
    · change Bao1xBusEnvStep (busCmdOfCoreOut (ctVexOutTrace core0 ramTrace envTrace t))
        (envTrace t) (envTrace (t + 1))
      rw [hOt]
      exact hBus
  · intro t ht
    obtain ⟨_, hQT, hJT⟩ := hInv t (Nat.le_of_lt ht)
    exact ct_quiescent_fcc_eq _ hQT hJT
  · intro t ht
    obtain ⟨hCpuT, _, _⟩ := hInv t (Nat.le_of_lt ht)
    obtain ⟨_, _, _, _, _, _, _, hNe⟩ := hAll t ht
    change absPc qget((qVexRiscvCore.stateAt core0 (ctVexEffInputs ramTrace envTrace) t) .cpuAclk) ≠
      ra
    rw [hCpuT]
    exact hNe
  · unfold coreTimingTrace
    apply List.map_congr_left
    intro t ht
    have hlt : t < N := List.mem_range.mp ht
    have hCpuT : qget((ctVexStateTrace core0 ramTrace envTrace t).1 .cpuAclk) = cpuTrace t :=
      (hInv t (Nat.le_of_lt hlt)).1
    dsimp only
    rw [hCpuT, hOut t hlt]

/-- Pointwise `CoreTimingObs` equality across `0 .. N - 1` yields `coreTimingTrace` equality. -/
theorem coreTimingTrace_eq_of_pointwise
    (st1 st2 : Nat → CpuAclkState.interp) (out1 out2 : Nat → VexCoreOut.interp) (N : Nat)
    (h : ∀ t < N, coreTimingObsOfCoreOut (st1 t) (out1 t) =
                  coreTimingObsOfCoreOut (st2 t) (out2 t)) :
    coreTimingTrace st1 out1 N = coreTimingTrace st2 out2 N := by
  unfold coreTimingTrace
  apply List.map_congr_left
  intro t ht
  exact h t (List.mem_range.mp ht)

theorem ctWriteMasked32_preserves_word32_disjoint
    {mem : PhysMem} {target wordAddr data w : BitVec 32}
    (hMem : mem.readWord32 target = w)
    (hDisj : wordAddr.toNat + 4 ≤ target.toNat ∨ target.toNat + 4 ≤ wordAddr.toNat)
    (hNoWrapT : target.toNat + 4 ≤ 2 ^ 32)
    (hNoWrapW : wordAddr.toNat + 4 ≤ 2 ^ 32) :
    (mem.writeMasked32 wordAddr data 0xf#4).readWord32 target = w := by
  have hByte : ∀ j : Nat, j < 4 →
      (mem.writeMasked32 wordAddr data 0xf#4) (target + BitVec.ofNat 32 j) =
      mem (target + BitVec.ofNat 32 j) := by
    intro j hj
    rw [PhysMem.writeMasked32_disjoint_byte]
    intro k hk _ heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    have h1 : target.toNat + j < 2 ^ 32 := by omega
    have h2 : wordAddr.toNat + k < 2 ^ 32 := by omega
    omega
  rw [← hMem]
  unfold PhysMem.readWord32
  have hb0 : (mem.writeMasked32 wordAddr data 0xf#4) target = mem target := by
    have h := hByte 0 (by decide)
    simpa using h
  rw [hb0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]

theorem ctWriteMasked32_preserves_words32_singleton
    {mem : PhysMem} {arrPtr wordAddr data w : BitVec 32}
    (hMem : PhysMemHasWords32 mem arrPtr [w])
    (hDisj : wordAddr.toNat + 4 ≤ arrPtr.toNat ∨ arrPtr.toNat + 4 ≤ wordAddr.toNat)
    (hNoWrapA : arrPtr.toNat + 4 ≤ 2 ^ 32)
    (hNoWrapW : wordAddr.toNat + 4 ≤ 2 ^ 32) :
    PhysMemHasWords32 (mem.writeMasked32 wordAddr data 0xf#4) arrPtr [w] := by
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  have h0 : mem.readWord32 arrPtr = w := by simpa using hMem 0 (by simp)
  simpa using ctWriteMasked32_preserves_word32_disjoint h0 hDisj hNoWrapA hNoWrapW

theorem ctWriteAlignedList_preserves_words32_singleton
    {arrPtr w : BitVec 32} (hNoWrapA : arrPtr.toNat + 4 ≤ 2 ^ 32)
    {wrs : List (BitVec 32 × BitVec 32)} {mem : PhysMem}
    (hMem : PhysMemHasWords32 mem arrPtr [w])
    (hAll : (wrs.all fun p =>
      decide (((wordAlign32 p.1).toNat + 4 ≤ arrPtr.toNat ∨
          arrPtr.toNat + 4 ≤ (wordAlign32 p.1).toNat) ∧
        (wordAlign32 p.1).toNat + 4 ≤ 2 ^ 32)) = true) :
    PhysMemHasWords32 (writeAlignedWords32 mem wrs) arrPtr [w] := by
  induction wrs generalizing mem with
  | nil => exact hMem
  | cons p rest ih =>
    rcases p with ⟨a, d⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hAll
    exact ih (ctWriteMasked32_preserves_words32_singleton (wordAddr := wordAlign32 a) (data := d)
      hMem hAll.1.1 hNoWrapA hAll.1.2) hAll.2

theorem ctMemExtMemEq0_hasBytes :
    PhysMemHasBytes ctMemExtMemEq0 addMulBaseAddr ctMemEqual32Bytes := by
  have h0 : PhysMemHasBytes ctMemCodeMem addMulBaseAddr ctMemEqual32Bytes :=
    mkCodeMem_hasBytes addMulBaseAddr ctMemEqual32Bytes (by decide)
  have h1 := ctWriteMasked32_preserves_bytes_above h0
    (wordAddr := ctMemXPtr + BitVec.ofNat 32 0) (data := ctMemWordX) (by decide) (by decide)
  exact ctWriteMasked32_preserves_bytes_above h1
    (wordAddr := ctMemYPtr + BitVec.ofNat 32 0) (data := ctMemWordYEq) (by decide) (by decide)

theorem ctMemExtMemNeq0_hasBytes :
    PhysMemHasBytes ctMemExtMemNeq0 addMulBaseAddr ctMemEqual32Bytes := by
  have h0 : PhysMemHasBytes ctMemCodeMem addMulBaseAddr ctMemEqual32Bytes :=
    mkCodeMem_hasBytes addMulBaseAddr ctMemEqual32Bytes (by decide)
  have h1 := ctWriteMasked32_preserves_bytes_above h0
    (wordAddr := ctMemXPtr + BitVec.ofNat 32 0) (data := ctMemWordX) (by decide) (by decide)
  exact ctWriteMasked32_preserves_bytes_above h1
    (wordAddr := ctMemYPtr + BitVec.ofNat 32 0) (data := ctMemWordYNeq) (by decide) (by decide)

theorem ctMemExtMemEq0_hasWordsX :
    PhysMemHasWords32 ctMemExtMemEq0 ctMemXPtr [ctMemWordX] := by
  have hx : PhysMemHasWords32
      (writeWords32 ctMemXPtr [ctMemWordX] ctMemCodeMem) ctMemXPtr [ctMemWordX] := by
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact readWord32_writeMasked32_full ctMemCodeMem (ctMemXPtr + BitVec.ofNat 32 0) ctMemWordX
  exact ctWriteMasked32_preserves_words32_singleton hx
    (wordAddr := ctMemYPtr + BitVec.ofNat 32 0) (data := ctMemWordYEq)
    (Or.inr (by decide)) (by decide) (by decide)

theorem ctMemExtMemNeq0_hasWordsX :
    PhysMemHasWords32 ctMemExtMemNeq0 ctMemXPtr [ctMemWordX] := by
  have hx : PhysMemHasWords32
      (writeWords32 ctMemXPtr [ctMemWordX] ctMemCodeMem) ctMemXPtr [ctMemWordX] := by
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact readWord32_writeMasked32_full ctMemCodeMem (ctMemXPtr + BitVec.ofNat 32 0) ctMemWordX
  exact ctWriteMasked32_preserves_words32_singleton hx
    (wordAddr := ctMemYPtr + BitVec.ofNat 32 0) (data := ctMemWordYNeq)
    (Or.inr (by decide)) (by decide) (by decide)

theorem ctMemExtMemEq0_hasWordsY :
    PhysMemHasWords32 ctMemExtMemEq0 ctMemYPtr [ctMemWordYEq] := by
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  exact readWord32_writeMasked32_full
    (writeWords32 ctMemXPtr [ctMemWordX] ctMemCodeMem)
    (ctMemYPtr + BitVec.ofNat 32 0) ctMemWordYEq

theorem ctMemExtMemNeq0_hasWordsY :
    PhysMemHasWords32 ctMemExtMemNeq0 ctMemYPtr [ctMemWordYNeq] := by
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  exact readWord32_writeMasked32_full
    (writeWords32 ctMemXPtr [ctMemWordX] ctMemCodeMem)
    (ctMemYPtr + BitVec.ofNat 32 0) ctMemWordYNeq

end

meta section
open Lean Meta Elab Tactic

/-- Assign `Eq.refl α lhs` directly to the goal, deferring reduction to the kernel. -/
elab "ct_kernel_rfl" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (α, lhs, _) := ty.consumeMData.eq?
    | throwError "ct_kernel_rfl: expected Eq, got {ty}"
  let u ← getLevel α
  g.assign (mkApp2 (mkConst ``Eq.refl [u]) α lhs)

end

public section

private theorem feed_trace_irrel (b1 b2 : CacheRams16) (dm1 dm2 : BitVec 10 → BitVec 32)
    (c1 c2 e1 e2 : PhysMem) (icB : BitVec 64) (icT dcT : BitVec 22) (dcD : BitVec 32)
    (bv : BitVec 1) :
    feedRamsToCpuAclk (mkTraceRams b1 dm1 icB icT dcT dcD)
      (feedCoreBusEnv (mkTraceBusEnv c1 e1 bv) addMulBaseCpuIn) =
    feedRamsToCpuAclk (mkTraceRams b2 dm2 icB icT dcT dcD)
      (feedCoreBusEnv (mkTraceBusEnv c2 e2 bv) addMulBaseCpuIn) := by ct_kernel_rfl

private theorem ctPre_feed_eq_of_check (ramEq ramNeq : CacheRams16)
    (envEq envNeq : Bao1xBusEnvState)
    (hRamEq : ramEq = mkTraceRamsSame ramEq)
    (hRamNeq : ramNeq = mkTraceRamsSame ramNeq)
    (hEnvEq : envEq = mkTraceBusEnv envEq.codeMem envEq.extMem envEq.bValid)
    (hEnvNeq : envNeq = mkTraceBusEnv envNeq.codeMem envNeq.extMem envNeq.bValid)
    (hMatch : checkCtPreFeed ramEq ramNeq envEq envNeq = true) :
    feedRamsToCpuAclk ramNeq (feedCoreBusEnv envNeq addMulBaseCpuIn) =
    feedRamsToCpuAclk ramEq (feedCoreBusEnv envEq addMulBaseCpuIn) := by
  dsimp only [checkCtPreFeed] at hMatch
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    beq_iff_eq, beq_iff_eq, beq_iff_eq, beq_iff_eq, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨⟨⟨hIcB, hIcT⟩, hDcT⟩, hDcD⟩, hBv⟩
  have hEqGoal :
      feedRamsToCpuAclk ramNeq (feedCoreBusEnv envNeq addMulBaseCpuIn) =
      feedRamsToCpuAclk (mkTraceRamsSame ramNeq)
        (feedCoreBusEnv (mkTraceBusEnv envNeq.codeMem envNeq.extMem envNeq.bValid)
          addMulBaseCpuIn) :=
    (congrArg (fun r => feedRamsToCpuAclk r (feedCoreBusEnv envNeq addMulBaseCpuIn)) hRamNeq).trans
      (congrArg (fun e => feedRamsToCpuAclk (mkTraceRamsSame ramNeq)
        (feedCoreBusEnv e addMulBaseCpuIn)) hEnvNeq)
  have hEqTarget :
      feedRamsToCpuAclk ramEq (feedCoreBusEnv envEq addMulBaseCpuIn) =
      feedRamsToCpuAclk (mkTraceRamsSame ramEq)
        (feedCoreBusEnv (mkTraceBusEnv envEq.codeMem envEq.extMem envEq.bValid)
          addMulBaseCpuIn) :=
    (congrArg (fun r => feedRamsToCpuAclk r (feedCoreBusEnv envEq addMulBaseCpuIn)) hRamEq).trans
      (congrArg (fun e => feedRamsToCpuAclk (mkTraceRamsSame ramEq)
        (feedCoreBusEnv e addMulBaseCpuIn)) hEnvEq)
  refine hEqGoal.trans (Eq.trans ?_ hEqTarget.symm)
  dsimp only [mkTraceRamsSame]
  rw [hIcB, hIcT, hDcT, hDcD, hBv]
  exact feed_trace_irrel ramNeq ramEq _ _ _ _ _ _ _ _ _ _ _

/-- Lift a single-cycle `ctPreCycleActual = ctPreCycleExpected` proof to lockstep `CtCycleStep`. -/
theorem ctPreCycleStep_of_eq
    (cpuEq cpuNeq : Nat → CpuAclkState.interp)
    (ramEq ramNeq : Nat → CacheRams16)
    (envEq envNeq : Nat → Bao1xBusEnvState)
    (outEq outNeq : Nat → VexCoreOut.interp)
    (ra : BitVec 32) (midCpu0 midCpu1 : CpuAclkState.interp) (midOut0 : VexCoreOut.interp)
    (t : Nat)
    (h : ctPreCycleActual cpuEq cpuNeq ramEq ramNeq envEq envNeq outEq outNeq ra t =
         ctPreCycleExpected cpuEq ramEq ramNeq envEq envNeq outEq outNeq
           midCpu0 midCpu1 midOut0 t) :
    CtCycleStep cpuEq ramEq envEq outEq ra t ∧
    CtCycleStep cpuNeq ramNeq envNeq outNeq ra t := by
  dsimp only [ctPreCycleActual, ctPreCycleExpected] at h
  have hEqSide := congrArg Prod.fst h
  rcases ctCycleStep_of_eq cpuEq ramEq envEq outEq ra t hEqSide with
    ⟨tap, ds, df, hStepEq, hEb, hRamsEq, hBusEq, hPc⟩
  dsimp only [ctCycleActual, ctCycleExpected] at hEqSide
  have hRamEq0 := congrArg (fun p => p.2.1) hEqSide
  have hEnvEq0 := congrArg (fun p => p.2.2.2.2.1) hEqSide
  have hEq0 : cpuEq t = midCpu0 := congrArg (fun p => p.2.1) h
  have hNeq0 : cpuNeq t = midCpu0 := congrArg (fun p => p.2.2.1) h
  have hEq1 : cpuEq (t + 1) = midCpu1 := congrArg (fun p => p.2.2.2.1) h
  have hNeq1 : cpuNeq (t + 1) = midCpu1 := congrArg (fun p => p.2.2.2.2.1) h
  have hOutEq : outEq t = midOut0 := congrArg (fun p => p.2.2.2.2.2.1) h
  have hOutNeq : outNeq t = midOut0 := congrArg (fun p => p.2.2.2.2.2.2.1) h
  have hFeedChk := congrArg (fun p => p.2.2.2.2.2.2.2.1) h
  have hR0 := congrArg (fun p => p.2.2.2.2.2.2.2.2.1) h
  have hR1 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.1) h
  have hRChk := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.1) h
  have hE0 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.2.1) h
  have hE1 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.2.2.1) h
  have hEChk := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.2.2.2) h
  have hC0 : cpuNeq t = cpuEq t := hNeq0.trans hEq0.symm
  have hC1 : cpuNeq (t + 1) = cpuEq (t + 1) := hNeq1.trans hEq1.symm
  have hOut : outNeq t = outEq t := hOutNeq.trans hOutEq.symm
  have hIn := ctPre_feed_eq_of_check _ _ _ _ hRamEq0 hR0 hEnvEq0 hE0 hFeedChk
  have hStepNeq :
      combEval stepCpuAclk
        (cpuNeq t, feedRamsToCpuAclk (ramNeq t)
          (feedCoreBusEnv (envNeq t) addMulBaseCpuIn)) =
      (cpuNeq (t + 1), outNeq t, Debug.DebugCoreTapIn.unpack tap, ds, df, ()) := by
    rw [hC0, hC1, hOut, hIn]
    exact hStepEq
  exact
    ⟨⟨tap, ds, df, hStepEq, hEb, hRamsEq, hBusEq, hPc⟩,
     ⟨tap, ds, df, hStepNeq, hEb,
      traceRams_step_auto _ _ _ hR0 hR1 hRChk,
      traceBusEnv_step_auto _ _ _ hE0 hE1 hEChk,
      hC0 ▸ hPc⟩⟩

end

/-! ## 4. Per-Cycle Kernel `ct_step_trace` & `ct_obs_eq_trace` Tactics -/

meta section CtStepTraceElab
open Lean Meta Elab Tactic

private def findRangeBounds (tExpr : Lean.Expr) :
    MetaM (FVarId × Nat × FVarId × Nat) := do
  let mut loFound : Option (FVarId × Nat) := none
  let mut hiFound : Option (FVarId × Nat) := none
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then
      continue
    let lty := (← instantiateMVars ldecl.type).consumeMData
    if lty.isAppOfArity ``LE.le 4 then
      let args := lty.getAppArgs
      if (← isDefEq args[3]! tExpr) then
        if let some lo ← getNatValue? (← whnf args[2]!) then
          loFound := some (ldecl.fvarId, lo)
    else if lty.isAppOfArity ``LT.lt 4 then
      let args := lty.getAppArgs
      if (← isDefEq args[2]! tExpr) then
        if let some hi ← getNatValue? (← whnf args[3]!) then
          hiFound := some (ldecl.fvarId, hi)
  let some (hlo, lo) := loFound
    | throwError "ct_step_trace: missing `lo ≤ t` hypothesis in local context"
  let some (hhi, hi) := hiFound
    | throwError "ct_step_trace: missing `t < hi` hypothesis in local context"
  unless lo ≤ hi do
    throwError "ct_step_trace: empty/invalid range [{lo}, {hi})"
  return (hlo, lo, hhi, hi)

private partial def reducePackedArg (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := e.consumeMData
  if e.isConst then
    return e
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    let dec ← whnf args[2]!
    if dec.isAppOf ``Decidable.isTrue then
      return ← reducePackedArg args[3]!
    if dec.isAppOf ``Decidable.isFalse then
      return ← reducePackedArg args[4]!
  if let .app f x := e then
    if (← inferType x).isConstOf ``Nat && (← getNatValue? x).isNone then
      return ← reducePackedArg (.app f (← whnf x))
  match ← reduceMatcher? e with
  | .reduced e' => return ← reducePackedArg e'
  | _ =>
    if let some e' ← unfoldDefinition? e then
      return ← reducePackedArg e'
    return e

private partial def reduceTraceUnpack (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``QType.unpack then
    let args := e.getAppArgs
    if h : args.size > 0 then
      let lastIdx := args.size - 1
      return mkAppN e.getAppFn (args.set! lastIdx (← reducePackedArg args[lastIdx]))
    return e
  let e ← whnfCore e
  if e.getAppFn.isConstOf ``QType.unpack then
    let args := e.getAppArgs
    if h : args.size > 0 then
      let lastIdx := args.size - 1
      return mkAppN e.getAppFn (args.set! lastIdx (← reducePackedArg args[lastIdx]))
    return e
  match ← reduceMatcher? e with
  | .reduced e' => return ← reduceTraceUnpack e'
  | _ =>
    if let some e' ← unfoldDefinition? e then
      return ← reduceTraceUnpack e'
    return e

/-- Prove `[lo, hi)` `CtCycleStep` (or Eq ∧ Neq `CtCycleStep`) goals by emitting one standalone
`private theorem` per cycle via `addDecl` so the kernel releases temporary caches per cycle. -/
elab "ct_step_trace" : tactic => withMainContext do
  let mvar ← getMainGoal
  let gTy := (← instantiateMVars (← mvar.getType)).consumeMData
  let (isPair, argsEq, argsNeq, tExpr) ←
    if gTy.isAppOfArity ``CtCycleStep 6 then
      let a := gTy.getAppArgs
      pure (false, #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!], #[], a[5]!)
    else if gTy.isAppOfArity ``And 2 then
      let lhs := gTy.getAppArgs[0]!.consumeMData
      let rhs := gTy.getAppArgs[1]!.consumeMData
      unless lhs.isAppOfArity ``CtCycleStep 6 && rhs.isAppOfArity ``CtCycleStep 6 do
        throwError "ct_step_trace: expected CtCycleStep ∧ CtCycleStep, got {gTy}"
      let a := lhs.getAppArgs
      let b := rhs.getAppArgs
      unless (← isDefEq a[4]! b[4]!) && (← isDefEq a[5]! b[5]!) do
        throwError "ct_step_trace: Eq/Neq cycles or return addresses do not match in {gTy}"
      pure (true, #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!],
        #[b[0]!, b[1]!, b[2]!, b[3]!], a[5]!)
    else
      throwError "ct_step_trace: expected CtCycleStep or conjunction goal, got {gTy}"
  let (hloFVar, lo, hhiFVar, hi) ← findRangeBounds tExpr
  let baseName := (← Term.getDeclName?).getD `ctStep
  let predLam ← withLocalDeclD `t (mkConst ``Nat) fun tv => do
    let cEq := mkAppN (mkConst ``CtCycleStep) (argsEq.push tv)
    let body :=
      if !isPair then cEq
      else mkApp2 (mkConst ``And) cEq
        (mkAppN (mkConst ``CtCycleStep) (argsNeq ++ #[argsEq[4]!, tv]))
    mkLambdaFVars #[tv] body
  let mut stepNames : Array Name := #[]
  for t in [lo:hi] do
    let tLit := mkNatLit t
    let stepTy :=
      if !isPair then
        mkAppN (mkConst ``CtCycleStep) (argsEq.push tLit)
      else
        mkApp2 (mkConst ``And)
          (mkAppN (mkConst ``CtCycleStep) (argsEq.push tLit))
          (mkAppN (mkConst ``CtCycleStep) (argsNeq ++ #[argsEq[4]!, tLit]))
    let stepVal ←
      if !isPair then
        let lhs := mkAppN (mkConst ``ctCycleActual) (argsEq.push tLit)
        let rflPrf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``CtCycleTuple) lhs
        pure <| mkAppN (mkConst ``ctCycleStep_of_eq) (argsEq ++ #[tLit, rflPrf])
      else
        let midCpu0 ← reduceTraceUnpack (mkApp argsEq[0]! tLit)
        let midCpu1 ← reduceTraceUnpack (mkApp argsEq[0]! (mkNatLit (t + 1)))
        let midOut0 ← reduceTraceUnpack (mkApp argsEq[3]! tLit)
        let pairArgs :=
          #[argsEq[0]!, argsNeq[0]!, argsEq[1]!, argsNeq[1]!,
            argsEq[2]!, argsNeq[2]!, argsEq[3]!, argsNeq[3]!, argsEq[4]!, tLit]
        let lhs := mkAppN (mkConst ``ctPreCycleActual) pairArgs
        let rflPrf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``CtPreCycleTuple) lhs
        pure <| mkAppN (mkConst ``ctPreCycleStep_of_eq)
          #[argsEq[0]!, argsNeq[0]!, argsEq[1]!, argsNeq[1]!,
            argsEq[2]!, argsNeq[2]!, argsEq[3]!, argsNeq[3]!,
            argsEq[4]!, midCpu0, midCpu1, midOut0, tLit, rflPrf]
    let auxName := mkPrivateName (← getEnv) (baseName ++ Name.mkSimple s!"step_{t}")
    withCurrHeartbeats do
      withoutExporting <| addDecl <| .thmDecl {
        name := auxName
        levelParams := []
        type := stepTy
        value := stepVal
      }
    stepNames := stepNames.push auxName
  let mut acc := mkApp2 (mkConst ``ctRange_nil) predLam (mkNatLit hi)
  for off in [:stepNames.size] do
    let idx := stepNames.size - 1 - off
    let tLit := mkNatLit (lo + idx)
    acc := mkAppN (mkConst ``ctRange_cons)
      #[predLam, tLit, mkNatLit hi, mkConst stepNames[idx]!, acc]
  mvar.assign (mkAppN acc #[tExpr, mkFVar hloFVar, mkFVar hhiFVar])

/-- Prove `[lo, hi)` `coreTimingObsOfCoreOut` equality goals by emitting one standalone
`private theorem` per cycle via `addDecl`. -/
elab "ct_obs_eq_trace" : tactic => withMainContext do
  let mvar ← getMainGoal
  let gTy := (← instantiateMVars (← mvar.getType)).consumeMData
  let some (α, lhs0, rhs0) := gTy.eq?
    | throwError "ct_obs_eq_trace: expected Eq goal, got {gTy}"
  let lhs := lhs0.consumeMData
  let rhs := rhs0.consumeMData
  unless lhs.isAppOfArity ``coreTimingObsOfCoreOut 2 &&
      rhs.isAppOfArity ``coreTimingObsOfCoreOut 2 do
    throwError "ct_obs_eq_trace: expected coreTimingObsOfCoreOut equality, got {gTy}"
  let la := lhs.getAppArgs
  let ra := rhs.getAppArgs
  let .app cpu1 tExpr := la[0]!.consumeMData
    | throwError "ct_obs_eq_trace: expected application `cpu1 t`, got {la[0]!}"
  let .app out1 t1 := la[1]!.consumeMData
    | throwError "ct_obs_eq_trace: expected application `out1 t`, got {la[1]!}"
  let .app cpu2 t2 := ra[0]!.consumeMData
    | throwError "ct_obs_eq_trace: expected application `cpu2 t`, got {ra[0]!}"
  let .app out2 t3 := ra[1]!.consumeMData
    | throwError "ct_obs_eq_trace: expected application `out2 t`, got {ra[1]!}"
  unless (← isDefEq tExpr t1) && (← isDefEq tExpr t2) && (← isDefEq tExpr t3) do
    throwError "ct_obs_eq_trace: cycle index mismatch across arguments"
  let (hloFVar, lo, hhiFVar, hi) ← findRangeBounds tExpr
  let u ← getLevel α
  let baseName := (← Term.getDeclName?).getD `ctObsEq
  let obsConst := mkConst ``coreTimingObsOfCoreOut
  let predLam ← withLocalDeclD `t (mkConst ``Nat) fun tv => do
    let l := mkApp2 obsConst (mkApp cpu1 tv) (mkApp out1 tv)
    let r := mkApp2 obsConst (mkApp cpu2 tv) (mkApp out2 tv)
    mkLambdaFVars #[tv] (mkApp3 (mkConst ``Eq [u]) α l r)
  let mut stepNames : Array Name := #[]
  for t in [lo:hi] do
    let tLit := mkNatLit t
    let l := mkApp2 obsConst (mkApp cpu1 tLit) (mkApp out1 tLit)
    let r := mkApp2 obsConst (mkApp cpu2 tLit) (mkApp out2 tLit)
    let stepTy := mkApp3 (mkConst ``Eq [u]) α l r
    let stepVal := mkApp2 (mkConst ``Eq.refl [u]) α l
    let auxName := mkPrivateName (← getEnv) (baseName ++ Name.mkSimple s!"obs_{t}")
    withCurrHeartbeats do
      withoutExporting <| addDecl <| .thmDecl {
        name := auxName
        levelParams := []
        type := stepTy
        value := stepVal
      }
    stepNames := stepNames.push auxName
  let mut acc := mkApp2 (mkConst ``ctRange_nil) predLam (mkNatLit hi)
  for off in [:stepNames.size] do
    let idx := stepNames.size - 1 - off
    let tLit := mkNatLit (lo + idx)
    acc := mkAppN (mkConst ``ctRange_cons)
      #[predLam, tLit, mkNatLit hi, mkConst stepNames[idx]!, acc]
  mvar.assign (mkAppN acc #[tExpr, mkFVar hloFVar, mkFVar hhiFVar])

end CtStepTraceElab

/-! ## 5. Strict Axiom Hygiene Audit (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.vexCoreBusRun_of_cpuTrace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vexCoreBusRun_of_cpuTrace

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
