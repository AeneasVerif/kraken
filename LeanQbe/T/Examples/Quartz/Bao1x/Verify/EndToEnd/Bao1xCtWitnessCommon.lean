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

end

/-! ## 4. Strict Axiom Hygiene Audit (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.vexCoreBusRun_of_cpuTrace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vexCoreBusRun_of_cpuTrace

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
