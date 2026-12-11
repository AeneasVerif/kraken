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
`coreTimingTrace` projections, plus shared initial states for:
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

/-- Single-cycle kernel-checkable witness obligation for a concrete `(cpu, ram, env, out)` trace. -/
def CtCycleStepOk (cpuTrace : Nat → CpuAclkState.interp) (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (outTrace : Nat → VexCoreOut.interp)
    (ra : BitVec 32) (t : Nat) (tap : BitVec 79) (ds df : BitVec 1) : Prop :=
  combEval stepCpuAclk
    (cpuTrace t,
      feedRamsToCpuAclk (ramTrace t) (feedCoreBusEnv (envTrace t) addMulBaseCpuIn)) =
    (cpuTrace (t + 1), outTrace t, Debug.DebugCoreTapIn.unpack tap, ds, df, ()) ∧
  qget((Debug.DebugCoreTapIn.unpack tap) .pipe.execEbreak) = 0#1 ∧
  CacheRams16Step (projCmdsFromCoreOut (outTrace t)) (ramTrace t) (ramTrace (t + 1)) ∧
  Bao1xBusEnvStep (busCmdOfCoreOut (outTrace t)) (envTrace t) (envTrace (t + 1)) ∧
  absPc (cpuTrace t) ≠ ra

/-- Existential per-cycle witness obligation (hiding `tap, ds, df`). -/
def CtCycleStep (cpuTrace : Nat → CpuAclkState.interp) (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (outTrace : Nat → VexCoreOut.interp)
    (ra : BitVec 32) (t : Nat) : Prop :=
  ∃ tap ds df, CtCycleStepOk cpuTrace ramTrace envTrace outTrace ra t tap ds df

/-! ## 2. Concrete Initial States for `addMul32` Run A/B and `ctMemEqual32(1)` Eq/Neq -/

/-- Packed `VexCoreOut` trace for `addMul32(6, 7, 0)` (reusing `Bao1xConcreteWitnessData`). -/
def addMulAOutTrace : Nat → VexCoreOut.interp
  | 0  => VexCoreOut.unpack addMulOut_0
  | 1  => VexCoreOut.unpack addMulOut_1
  | 2  => VexCoreOut.unpack addMulOut_2
  | 3  => VexCoreOut.unpack addMulOut_3
  | 4  => VexCoreOut.unpack addMulOut_4
  | 5  => VexCoreOut.unpack addMulOut_5
  | 6  => VexCoreOut.unpack addMulOut_6
  | 7  => VexCoreOut.unpack addMulOut_7
  | 8  => VexCoreOut.unpack addMulOut_8
  | 9  => VexCoreOut.unpack addMulOut_9
  | 10 => VexCoreOut.unpack addMulOut_10
  | 11 => VexCoreOut.unpack addMulOut_11
  | 12 => VexCoreOut.unpack addMulOut_12
  | 13 => VexCoreOut.unpack addMulOut_13
  | 14 => VexCoreOut.unpack addMulOut_14
  | 15 => VexCoreOut.unpack addMulOut_15
  | 16 => VexCoreOut.unpack addMulOut_16
  | 17 => VexCoreOut.unpack addMulOut_17
  | 18 => VexCoreOut.unpack addMulOut_18
  | 19 => VexCoreOut.unpack addMulOut_19
  | 20 => VexCoreOut.unpack addMulOut_20
  | 21 => VexCoreOut.unpack addMulOut_21
  | 22 => VexCoreOut.unpack addMulOut_22
  | 23 => VexCoreOut.unpack addMulOut_23
  | 24 => VexCoreOut.unpack addMulOut_24
  | 25 => VexCoreOut.unpack addMulOut_25
  | 26 => VexCoreOut.unpack addMulOut_26
  | 27 => VexCoreOut.unpack addMulOut_27
  | 28 => VexCoreOut.unpack addMulOut_28
  | 29 => VexCoreOut.unpack addMulOut_29
  | 30 => VexCoreOut.unpack addMulOut_30
  | 31 => VexCoreOut.unpack addMulOut_31
  | 32 => VexCoreOut.unpack addMulOut_32
  | 33 => VexCoreOut.unpack addMulOut_33
  | 34 => VexCoreOut.unpack addMulOut_34
  | 35 => VexCoreOut.unpack addMulOut_35
  | 36 => VexCoreOut.unpack addMulOut_36
  | 37 => VexCoreOut.unpack addMulOut_37
  | 38 => VexCoreOut.unpack addMulOut_38
  | 39 => VexCoreOut.unpack addMulOut_39
  | _  => VexCoreOut.unpack addMulOut_40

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

/-! ### Reusable Definitional Tuple Checkers & Range Prover -/

/-- Reconstruct a `CacheRams16` trace snapshot via `mkTraceRams` from its own fields. -/
def mkTraceRamsSame (r : CacheRams16) : CacheRams16 :=
  mkTraceRams r (r.dcacheData ⟨0, by decide⟩).mem
    (r.icacheBanks ⟨0, by decide⟩).rdReg
    (r.icacheTags ⟨0, by decide⟩).rdReg
    (r.dcacheTags ⟨0, by decide⟩).rdReg
    (r.dcacheData ⟨0, by decide⟩).rdReg

/-- Expected next `CacheRams16` trace snapshot given `r`, `r'`, and `out`. -/
def nextTraceRams (r r' : CacheRams16) (out : VexCoreOut.interp) : CacheRams16 :=
  let cDcD0 := (projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩
  let dcMem' :=
    if ramWrEn (ramCmdWr cDcD0) == 1#1 then
      updWordMem10 (ramWrAddr (ramCmdWr cDcD0)) (ramWrData (ramCmdWr cDcD0))
        (r.dcacheData ⟨0, by decide⟩).mem
    else
      (r.dcacheData ⟨0, by decide⟩).mem
  mkTraceRams r dcMem'
    (r'.icacheBanks ⟨0, by decide⟩).rdReg
    (r'.icacheTags ⟨0, by decide⟩).rdReg
    (r'.dcacheTags ⟨0, by decide⟩).rdReg
    (r'.dcacheData ⟨0, by decide⟩).rdReg

/-- Unified boolean `CacheRams16Step` checker dispatching on `dcacheData[0]` write-enable. -/
def checkCtRamsStep (r r' : CacheRams16) (out : VexCoreOut.interp) : Bool :=
  let cDcD0 := (projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩
  let dcMem0 := (r.dcacheData ⟨0, by decide⟩).mem
  let icB0 := (r.icacheBanks ⟨0, by decide⟩).rdReg
  let icT0 := (r.icacheTags ⟨0, by decide⟩).rdReg
  let dcT0 := (r.dcacheTags ⟨0, by decide⟩).rdReg
  let dcD0 := (r.dcacheData ⟨0, by decide⟩).rdReg
  let icB0' := (r'.icacheBanks ⟨0, by decide⟩).rdReg
  let icT0' := (r'.icacheTags ⟨0, by decide⟩).rdReg
  let dcT0' := (r'.dcacheTags ⟨0, by decide⟩).rdReg
  let dcD0' := (r'.dcacheData ⟨0, by decide⟩).rdReg
  if ramWrEn (ramCmdWr cDcD0) == 1#1 then
    checkDcWr0Rams r dcMem0 icB0 icT0 dcT0 dcD0
      (ramWrAddr (ramCmdWr cDcD0)) (ramWrData (ramCmdWr cDcD0))
      icB0' icT0' dcT0' dcD0' out
  else
    checkNoWrRams r dcMem0 icB0 icT0 dcT0 dcD0 icB0' icT0' dcT0' dcD0' out

/-- Unified boolean `Bao1xBusEnvStep` checker dispatching on `awValid`. -/
def checkCtBusStep (out : VexCoreOut.interp) : Bool :=
  let b := busCmdOfCoreOut out
  if b.awValid == 1#1 then checkBusWr b.awAddr b.wData out else checkBusNoWr out

/-- Expected next `Bao1xBusEnvState` snapshot given `env` and `out`. -/
def nextTraceBusEnv (env : Bao1xBusEnvState) (out : VexCoreOut.interp) : Bao1xBusEnvState :=
  let b := busCmdOfCoreOut out
  if b.awValid == 1#1 then
    mkTraceBusEnv env.codeMem
      (env.extMem.writeMasked32 (wordAlign32 b.awAddr) b.wData 0xf#4) 1#1
  else
    mkTraceBusEnv env.codeMem env.extMem 0#1

/-- Tuple type capturing one cycle of `CtCycleStep` obligations checked by definitional `Eq`. -/
abbrev CtCycleTuple : Type :=
  (CpuAclkState.interp × VexCoreOut.interp × BitVec 1 × Bool) ×
    CacheRams16 × CacheRams16 × Bool × Bao1xBusEnvState × Bao1xBusEnvState × Bool

/-- Combinational CPU step output projection tuple for `CtCycleStep`. -/
def ctCycleCpuTuple
    (cpuTrace : Nat → CpuAclkState.interp) (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (ra : BitVec 32) (t : Nat) :
    CpuAclkState.interp × VexCoreOut.interp × BitVec 1 × Bool :=
  let cpu0 := cpuTrace t
  match combEval stepCpuAclk
      (cpu0, feedRamsToCpuAclk (ramTrace t) (feedCoreBusEnv (envTrace t) addMulBaseCpuIn)) with
  | (c', o', tapV, _, _, _) => (c', o', qget(tapV .pipe.execEbreak), absPc cpu0 != ra)

/-- Single-cycle actual computation tuple for `CtCycleStep`. -/
def ctCycleActual
    (cpuTrace : Nat → CpuAclkState.interp) (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (outTrace : Nat → VexCoreOut.interp)
    (ra : BitVec 32) (t : Nat) : CtCycleTuple :=
  let ram0 := ramTrace t
  let ram1 := ramTrace (t + 1)
  let env0 := envTrace t
  let env1 := envTrace (t + 1)
  let out0 := outTrace t
  (ctCycleCpuTuple cpuTrace ramTrace envTrace ra t,
   ram0, ram1, checkCtRamsStep ram0 ram1 out0,
   env0, env1, checkCtBusStep out0)

/-- Single-cycle expected tuple matched definitionally against `ctCycleActual`. -/
def ctCycleExpected
    (cpuTrace : Nat → CpuAclkState.interp) (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (outTrace : Nat → VexCoreOut.interp)
    (t : Nat) : CtCycleTuple :=
  let ram0 := ramTrace t
  let ram1 := ramTrace (t + 1)
  let env0 := envTrace t
  let out0 := outTrace t
  ((cpuTrace (t + 1), out0, 0#1, true),
   mkTraceRamsSame ram0, nextTraceRams ram0 ram1 out0, true,
   mkTraceBusEnv env0.codeMem env0.extMem env0.bValid, nextTraceBusEnv env0 out0, true)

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

theorem ctAbsPc_ne_of_check {st : BitVec CpuAclkState.size} {ra : BitVec 32}
    (h : (absPc (CpuAclkState.unpack st) != ra) = true) :
    absPc (CpuAclkState.unpack st) ≠ ra := by
  intro heq
  rw [heq, bne_self_eq_false] at h
  exact Bool.false_ne_true h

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

theorem ctWriteMasked32_preserves_bytes_above
    {mem : PhysMem} {base wordAddr data : BitVec 32} {bs : ByteArray}
    (hMem : PhysMemHasBytes mem base bs)
    (hDisj : base.toNat + bs.size ≤ wordAddr.toNat)
    (hNoWrapW : wordAddr.toNat + 4 ≤ 2 ^ 32) :
    PhysMemHasBytes (mem.writeMasked32 wordAddr data 0xf#4) base bs := by
  intro i hi
  rw [PhysMem.writeMasked32_disjoint_byte]
  · exact hMem i hi
  · intro k hk _ heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    have h1 : base.toNat + i < 2 ^ 32 := by omega
    have h2 : wordAddr.toNat + k < 2 ^ 32 := by omega
    omega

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

theorem traceRams_step_auto (r r' : CacheRams16) (out : VexCoreOut.interp)
    (hR : r = mkTraceRamsSame r)
    (hR' : r' = nextTraceRams r r' out)
    (hChk : checkCtRamsStep r r' out = true) :
    CacheRams16Step (projCmdsFromCoreOut out) r r' := by
  have hEq1 :
      CacheRams16Step (projCmdsFromCoreOut out) r r' =
      CacheRams16Step (projCmdsFromCoreOut out) (mkTraceRamsSame r) (nextTraceRams r r' out) :=
    (congrArg (fun x => CacheRams16Step (projCmdsFromCoreOut out) x r') hR).trans
      (congrArg (fun y => CacheRams16Step (projCmdsFromCoreOut out) (mkTraceRamsSame r) y) hR')
  refine hEq1.mpr ?_
  dsimp only [mkTraceRamsSame]
  cases hWr : ramWrEn (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩)) == 1#1
  · have hChk' : checkNoWrRams r (r.dcacheData ⟨0, by decide⟩).mem
        (r.icacheBanks ⟨0, by decide⟩).rdReg (r.icacheTags ⟨0, by decide⟩).rdReg
        (r.dcacheTags ⟨0, by decide⟩).rdReg (r.dcacheData ⟨0, by decide⟩).rdReg
        (r'.icacheBanks ⟨0, by decide⟩).rdReg (r'.icacheTags ⟨0, by decide⟩).rdReg
        (r'.dcacheTags ⟨0, by decide⟩).rdReg (r'.dcacheData ⟨0, by decide⟩).rdReg
        out = true := by
      simpa only [checkCtRamsStep, hWr, Bool.false_eq_true, ↓reduceIte] using hChk
    have hNext : nextTraceRams r r' out = mkTraceRams r (r.dcacheData ⟨0, by decide⟩).mem
        (r'.icacheBanks ⟨0, by decide⟩).rdReg (r'.icacheTags ⟨0, by decide⟩).rdReg
        (r'.dcacheTags ⟨0, by decide⟩).rdReg (r'.dcacheData ⟨0, by decide⟩).rdReg := by
      simp only [nextTraceRams, hWr, Bool.false_eq_true, ↓reduceIte]
    rw [hNext]
    exact traceRams_step_noWr r (r.dcacheData ⟨0, by decide⟩).mem
      (r.icacheBanks ⟨0, by decide⟩).rdReg (r.icacheTags ⟨0, by decide⟩).rdReg
      (r.dcacheTags ⟨0, by decide⟩).rdReg (r.dcacheData ⟨0, by decide⟩).rdReg
      (r'.icacheBanks ⟨0, by decide⟩).rdReg (r'.icacheTags ⟨0, by decide⟩).rdReg
      (r'.dcacheTags ⟨0, by decide⟩).rdReg (r'.dcacheData ⟨0, by decide⟩).rdReg
      out hChk'
  · have hChk' : checkDcWr0Rams r (r.dcacheData ⟨0, by decide⟩).mem
        (r.icacheBanks ⟨0, by decide⟩).rdReg (r.icacheTags ⟨0, by decide⟩).rdReg
        (r.dcacheTags ⟨0, by decide⟩).rdReg (r.dcacheData ⟨0, by decide⟩).rdReg
        (ramWrAddr (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩)))
        (ramWrData (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩)))
        (r'.icacheBanks ⟨0, by decide⟩).rdReg (r'.icacheTags ⟨0, by decide⟩).rdReg
        (r'.dcacheTags ⟨0, by decide⟩).rdReg (r'.dcacheData ⟨0, by decide⟩).rdReg
        out = true := by
      simpa only [checkCtRamsStep, hWr, ↓reduceIte] using hChk
    have hNext : nextTraceRams r r' out = mkTraceRams r
        (updWordMem10
          (ramWrAddr (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩)))
          (ramWrData (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩)))
          (r.dcacheData ⟨0, by decide⟩).mem)
        (r'.icacheBanks ⟨0, by decide⟩).rdReg (r'.icacheTags ⟨0, by decide⟩).rdReg
        (r'.dcacheTags ⟨0, by decide⟩).rdReg (r'.dcacheData ⟨0, by decide⟩).rdReg := by
      simp only [nextTraceRams, hWr, ↓reduceIte]
    rw [hNext]
    exact traceRams_step_dcWr0 r (r.dcacheData ⟨0, by decide⟩).mem
      (r.icacheBanks ⟨0, by decide⟩).rdReg (r.icacheTags ⟨0, by decide⟩).rdReg
      (r.dcacheTags ⟨0, by decide⟩).rdReg (r.dcacheData ⟨0, by decide⟩).rdReg
      (ramWrAddr (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩)))
      (ramWrData (ramCmdWr ((projCmdsFromCoreOut out).dcacheData ⟨0, by decide⟩)))
      (r'.icacheBanks ⟨0, by decide⟩).rdReg (r'.icacheTags ⟨0, by decide⟩).rdReg
      (r'.dcacheTags ⟨0, by decide⟩).rdReg (r'.dcacheData ⟨0, by decide⟩).rdReg
      out hChk'

theorem traceBusEnv_step_auto (env env' : Bao1xBusEnvState) (out : VexCoreOut.interp)
    (hE : env = mkTraceBusEnv env.codeMem env.extMem env.bValid)
    (hE' : env' = nextTraceBusEnv env out)
    (hChk : checkCtBusStep out = true) :
    Bao1xBusEnvStep (busCmdOfCoreOut out) env env' := by
  have hEq1 :
      Bao1xBusEnvStep (busCmdOfCoreOut out) env env' =
      Bao1xBusEnvStep (busCmdOfCoreOut out)
        (mkTraceBusEnv env.codeMem env.extMem env.bValid) (nextTraceBusEnv env out) :=
    (congrArg (fun x => Bao1xBusEnvStep (busCmdOfCoreOut out) x env') hE).trans
      (congrArg (fun y =>
        Bao1xBusEnvStep (busCmdOfCoreOut out)
          (mkTraceBusEnv env.codeMem env.extMem env.bValid) y) hE')
  refine hEq1.mpr ?_
  cases hWr : (busCmdOfCoreOut out).awValid == 1#1
  · have hChk' : checkBusNoWr out = true := by
      simpa only [checkCtBusStep, hWr, Bool.false_eq_true, ↓reduceIte] using hChk
    have hNext : nextTraceBusEnv env out = mkTraceBusEnv env.codeMem env.extMem 0#1 := by
      simp only [nextTraceBusEnv, hWr, Bool.false_eq_true, ↓reduceIte]
    rw [hNext]
    exact traceBusEnv_step_noWr env.codeMem env.extMem env.bValid out hChk'
  · have hChk' :
        checkBusWr (busCmdOfCoreOut out).awAddr (busCmdOfCoreOut out).wData out = true := by
      simpa only [checkCtBusStep, hWr, ↓reduceIte] using hChk
    have hNext : nextTraceBusEnv env out =
        mkTraceBusEnv env.codeMem
          (env.extMem.writeMasked32 (wordAlign32 (busCmdOfCoreOut out).awAddr)
            (busCmdOfCoreOut out).wData 0xf#4) 1#1 := by
      simp only [nextTraceBusEnv, hWr, ↓reduceIte]
    rw [hNext]
    exact traceBusEnv_step_wr env.codeMem env.extMem env.bValid
      (busCmdOfCoreOut out).awAddr (busCmdOfCoreOut out).wData out hChk'

/-- Lift a single-cycle `ctCycleActual = ctCycleExpected` witness to `CtCycleStep`. -/
theorem ctCycleStep_of_eq
    (cpuTrace : Nat → CpuAclkState.interp) (ramTrace : Nat → CacheRams16)
    (envTrace : Nat → Bao1xBusEnvState) (outTrace : Nat → VexCoreOut.interp)
    (ra : BitVec 32) (t : Nat)
    (h : ctCycleActual cpuTrace ramTrace envTrace outTrace ra t =
         ctCycleExpected cpuTrace ramTrace envTrace outTrace t) :
    CtCycleStep cpuTrace ramTrace envTrace outTrace ra t := by
  dsimp only [ctCycleActual, ctCycleExpected, ctCycleCpuTuple] at h
  have hFst := congrArg Prod.fst h
  have hR0 := congrArg (fun p => p.2.1) h
  have hR1 := congrArg (fun p => p.2.2.1) h
  have hRChk := congrArg (fun p => p.2.2.2.1) h
  have hE0 := congrArg (fun p => p.2.2.2.2.1) h
  have hE1 := congrArg (fun p => p.2.2.2.2.2.1) h
  have hEChk := congrArg (fun p => p.2.2.2.2.2.2) h
  cases hRes : combEval stepCpuAclk
      (cpuTrace t, feedRamsToCpuAclk (ramTrace t)
        (feedCoreBusEnv (envTrace t) addMulBaseCpuIn)) with
  | mk c' rest =>
    rcases rest with ⟨o', tapV, ds, df, ⟨⟩⟩
    rw [hRes] at hFst
    dsimp only at hFst
    have hCpu : c' = cpuTrace (t + 1) := congrArg Prod.fst hFst
    have hOut : o' = outTrace t := congrArg (fun p => p.2.1) hFst
    have hEb : qget(tapV .pipe.execEbreak) = 0#1 := congrArg (fun p => p.2.2.1) hFst
    have hPc : (absPc (cpuTrace t) != ra) = true := congrArg (fun p => p.2.2.2) hFst
    refine ⟨Debug.DebugCoreTapIn.pack tapV, ds, df, ?_, ?_,
      traceRams_step_auto _ _ _ hR0 hR1 hRChk,
      traceBusEnv_step_auto _ _ _ hE0 hE1 hEChk,
      bne_iff_ne.mp hPc⟩
    · rw [QType.unpack_pack, ← hCpu, ← hOut]; exact hRes
    · rw [QType.unpack_pack]; exact hEb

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

/-- Empty upper-bound base case for cycle-range assembly. -/
theorem ctRange_nil {P : Nat → Prop} (hi : Nat) :
    ∀ t, hi ≤ t → t < hi → P t := by
  intro _ hlo hhi
  omega

/-- Prepend one verified cycle `lo` onto a verified `[lo + 1, hi)` range. -/
theorem ctRange_cons {P : Nat → Prop} (lo hi : Nat)
    (hHead : P lo) (hTail : ∀ t, lo + 1 ≤ t → t < hi → P t) :
    ∀ t, lo ≤ t → t < hi → P t := by
  intro t hlo hhi
  by_cases hEq : t = lo
  · subst hEq; exact hHead
  · exact hTail t (by omega) hhi

/-- Shared final-register checker for `ctMemEq_final_regs` and `ctMemNeq_final_regs`. -/
theorem ctMemFinalRegs_of_check (st : CpuAclkState.interp) (ra sp a0 : BitVec 32)
    (h : (absPc st == ra && absReg st regA0 == a0 && absReg st regSp == sp &&
          absReg st regZero == 0#32 &&
          calleeSavedRegs.all (fun r => absReg st r == 0#32)) = true) :
    absPc st = ra ∧ absReg st regA0 = a0 ∧ absReg st regSp = sp ∧
    absReg st regZero = 0#32 ∧ ∀ r ∈ calleeSavedRegs, absReg st r = 0#32 := by
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    beq_iff_eq, beq_iff_eq, beq_iff_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hPc, hA0⟩, hSp⟩, hZ⟩, hCallee⟩
  exact ⟨hPc, hA0, hSp, hZ, fun r hr => beq_iff_eq.mp (hCallee r hr)⟩

end

/-! ## 4. Per-Cycle Kernel `ct_step_trace` Tactic -/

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

private partial def reduceTraceUnpack (e : Lean.Expr) : MetaM Lean.Expr := do
  if e.getAppFn.isConstOf ``QType.unpack then
    return e
  let e ← whnfCore e
  if e.getAppFn.isConstOf ``QType.unpack then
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

end CtStepTraceElab

/-! ## 5. Strict Axiom Hygiene Audit (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.vexCoreBusRun_of_cpuTrace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vexCoreBusRun_of_cpuTrace

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
