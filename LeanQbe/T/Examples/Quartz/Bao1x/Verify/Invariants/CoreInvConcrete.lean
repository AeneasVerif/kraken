/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CacheSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreUnitsSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.PipeArbFetchRegSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CsrMmuSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreStageSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreCpuStepView

@[expose] public section

/-!
# Concrete `CoreInvBundle` Instantiation on Live `Core.CpuAclkState × CacheRams16`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete`)

Zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings)
concrete instantiation of `CoreInv.CoreInvBundle (CoreInv.CoreWithRams Core.CpuAclkState.interp)`:

1. **Concrete 10-Unit `coreInvConcrete : CoreInvBundle CoreBridge.CoreWithRams`:**
   Binds all `10` unit invariants (`fetchDecompInv`, `pipeStagesInv`, `regFileInv`, `mulDivInv`,
   `aesZknInv`, `csrTrapInv`, `mmuInv`, `cacheInv`, `dbusAxiInv`, `debugIdleInv`) directly to live
   `CpuAclkState.interp × CacheRams16` and connects `regFileInv` directly to
   `CoreBridge.absIsa`'s `x0Zero` invariant (`absIsa_x0Zero_of_coreInv`).
2. **Whole-Core Synchronous Reset Establishment (`coreWithRamsStep_reset_establishes`):**
   Proves that holding `inp.rst = 1#1` for 1 cycle on `CoreBridge.CoreWithRamsStep` establishes
   all `10` unit invariants of `coreInvConcrete` (`coreInvConcrete.holds s'`) AND all hardware
   `ResetState` clauses across `Fetch`, `Decomp`, `StageRegs`, `RegFile`, `MulDiv`, `CsrTrap`,
   `Mmu`, `ICache`, `DataCache`, and `DbusAxi` from ANY arbitrary power-on state!
3. **Concrete Single-Step Preservation Theorems on Live `CoreBridge.CoreWithRamsStep`:**
   - `coreStep_preserves_dbusAxiInv`: unconditional preservation of `DbusAxiHwInv ∧
     DbusAxiSingleBeatInv` (wiring `DataCache`'s `cmdLast = 1#1`).
   - `coreStep_preserves_mulDivInv`: unconditional preservation of `div.counter ≤ 33`.
   - `coreStep_preserves_ptwState_isArch`: unconditional preservation of `PtwState.isArch`
     (`mmu.ptw.state ≤ 4#3`).
   - `coreStep_preserves_csrPrivMpp_isArch`: unconditional preservation of
     `privilege.isArch ∧ mstatus.mpp.isArch`.
   - `coreStep_preserves_debugIdleInv`: preservation of `ex.valid = 1 → ex.ctrl.doEbreak = 0`
     under `inp.dbgMoore.cpuCtrl.debugUsed = 0#1` (discharged by
     `CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu`).
   - `coreStep_preserves_regFileInv`: preservation of `RegFileHwInv` (`¬bootX0Clr → regFile[0] = 0`
     and `wbBuf` coherence) from `coreInvConcrete.pipeStagesInv` + `coreInvConcrete.regFileInv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CacheSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreUnitsSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.PipeArbFetchRegSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CsrMmuSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreStageSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs

/-! ## 1. Named Unit Accessors on `Core.CpuAclkState.interp` (`qget`) -/

abbrev cpuFetch   (st : CpuAclkState.interp) : Fetch.FetchState.interp          := qget(st.fetch)
abbrev cpuDecomp  (st : CpuAclkState.interp) : Fetch.DecompState.interp         := qget(st.decomp)
abbrev cpuStages  (st : CpuAclkState.interp) : StageRegs.PipeStagesState.interp := qget(st.stages)
abbrev cpuRegFile (st : CpuAclkState.interp) : RegFile.RegFileState.interp      := qget(st.regFile)
abbrev cpuMulDiv  (st : CpuAclkState.interp) : MulDiv.MulDivState.qtype.interp  := qget(st.mulDiv)
abbrev cpuAesZkn  (st : CpuAclkState.interp) : AesZkn.AesZknState.qtype.interp  := qget(st.aesZkn)
abbrev cpuCsrTrap (st : CpuAclkState.interp) : CsrTrap.CsrTrapState.interp      := qget(st.csrTrap)
abbrev cpuMmu     (st : CpuAclkState.interp) : Mmu.MmuState.qtype.interp        := qget(st.mmu)
abbrev cpuICache  (st : CpuAclkState.interp) : ICache.ICacheState.interp        := qget(st.icache)
abbrev cpuDCache  (st : CpuAclkState.interp) : DataCache.DataCacheState.interp  := qget(st.dcache)
abbrev cpuDbusAxi (st : CpuAclkState.interp) : DbusAxi.DbusAxiState.interp      := qget(st.dbusAxi)

/-! ## 2. Concrete 10-Unit `CoreInvBundle` on `CoreWithRams CpuAclkState.interp` -/

/-- 1. Concrete Fetch + RVC Decomp invariant (`pcReg[0] = 0` when booted,
`¬(bufValid ∧ throw2Reg)`). -/
def concreteFetchDecompInv (s : CoreBridge.CoreWithRams) : Prop :=
  let f := Fetch.FetchStateRec.ofQ (cpuFetch s.1)
  let d := Fetch.DecompStateRec.ofQ (cpuDecomp s.1)
  (f.booted = 1#1 → f.pcReg.extractLsb' 0 1 = 0#1) ∧
  ¬(d.bufValid = 1#1 ∧ d.throw2Reg = 1#1)

/-- 2. Concrete Pipeline Stages invariant (`x0` protection across Ex/Mem/WB, PTW exclusion,
and post-reset empty-WB `bootX0Clr = 1 → wb.valid = 0`). -/
def concretePipeStagesInv (s : CoreBridge.CoreWithRams) : Prop :=
  let st := StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)
  let rf := RegFile.RegFileStateRec.ofQ (cpuRegFile s.1)
  (st.ex.valid = 1#1 → st.ex.ctrl.mem.wb.rfWe = 1#1 → st.ex.inst.extractLsb' 7 5 ≠ 0#5) ∧
  (st.mem.valid = 1#1 → st.mem.ctrl.wb.rfWe = 1#1 → st.mem.inst.rd ≠ 0#5) ∧
  (st.wb.valid = 1#1 → st.wb.ctrl.rfWe = 1#1 → st.wb.inst.rd ≠ 0#5) ∧
  (st.ptwShare.mem = 1#1 → st.mem.valid = 0#1 ∧ st.mem.ctrl.wb.memLrsc = 0#1) ∧
  (st.ptwShare.wb = 1#1 → st.wb.valid = 0#1 ∧ st.wb.ctrl.memLrsc = 0#1) ∧
  (rf.bootX0Clr = 1#1 → st.wb.valid = 0#1)

/-- 3. Concrete RegFile hardware invariant (`¬bootX0Clr → regFile[0] = 0`, `wbBuf` coherence). -/
def concreteRegFileInv (s : CoreBridge.CoreWithRams) : Prop :=
  RegFileHwInv (RegFile.RegFileStateRec.ofQ (cpuRegFile s.1))

/-- 4. Concrete MulDiv hardware invariant (`div.counter ≤ 33`). -/
def concreteMulDivInv (s : CoreBridge.CoreWithRams) : Prop :=
  (MulDiv.DivRegsState.ofQ (cpuMulDiv s.1).1).counter.toNat ≤ 33

/-- 5. Concrete AesZkn stage-validity invariant (guarded by `wb.valid ∧ wb.ctrl.isAes`;
discharged vacuously on reset and coupled to `AuditCaveats.noAesMemStall` during execution). -/
def concreteAesZknInv (s : CoreBridge.CoreWithRams) : Prop :=
  let st := StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)
  st.wb.valid = 1#1 → st.wb.ctrl.isAes = 1#1 → st.wb.ctrl.memEn = 0#1 ∧ st.wb.ctrl.isMul = 0#1

/-- 6. Concrete CsrTrap hardware invariant (`privilege.isArch`, `mstatus.mpp.isArch`,
`pendingIrq.valid → code ≤ 5`, and `libPcValids` thermometer code). -/
def concreteCsrTrapInv (s : CoreBridge.CoreWithRams) : Prop :=
  let c := cpuCsrTrap s.1
  let lib := c.2.1.2.2.1.2.2.2.2.1
  privBitsIsArch c.1.1 ∧
  privBitsIsArch c.1.2.1.1 ∧
  (c.2.1.1.1 = 1#1 → c.2.1.1.2.2.1.toNat ≤ 5) ∧
  (lib = 0#3 ∨ lib = 1#3 ∨ lib = 3#3 ∨ lib = 7#3)

/-- 7. Concrete Sv32 MMU hardware invariant (`ptw.state ≤ 4`, active `portSortedOh ∈ {01, 10}`). -/
def concreteMmuInv (s : CoreBridge.CoreWithRams) : Prop :=
  let ptw := (cpuMmu s.1).2.2.1
  ptwStateIsArchBv (asPtwBv3 ptw.1) ∧
  (ptw.1 ≠ 0#3 → ptw.2.1 = 1#2 ∨ ptw.2.1 = 2#2)

/-- 8. Concrete ICache + DataCache + `CacheRams16` invariant (hardware control invariants +
post-reset flush-parameterized tag uniqueness on `CacheRams16`). -/
def concreteCacheInv (s : CoreBridge.CoreWithRams) : Prop :=
  let ic := cpuICache s.1
  let dc := cpuDCache s.1
  let icL := icLoader ic
  let dcC := dcCtrl dc
  (icLdrCmdSent icL = 1#1 → icLdrValid icL = 1#1) ∧
  (icLdrValid icL = 0#1 → icLdrWordIndex icL = 0#2 ∧ icLdrHadError icL = 0#1) ∧
  isOneHot4 (dcCtrlLoaderWays dcC) ∧
  (dcCtrlLoaderValid dcC = 0#1 → dcCtrlLoaderCounter dcC = 0#3 ∧ dcCtrlLoaderError dcC = 0#1) ∧
  (dcCtrlFlusherStart dcC = 1#1 → dcCtrlFlusherWaitDone dcC = 0#1) ∧
  (∀ (set : BitVec 7), icLdrFlushPending icL = 0#1 → icacheSetFlushed ic set →
    ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
      tagWordValid ((s.2.icacheTags w1).mem set) = 1#1 →
      tagWordAddr ((s.2.icacheTags w1).mem set) = tag →
      tagWordValid ((s.2.icacheTags w2).mem set) = 1#1 →
      tagWordAddr ((s.2.icacheTags w2).mem set) = tag →
      w1 = w2) ∧
  (∀ (set : BitVec 7), dcacheSetFlushed dc set →
    ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
      tagWordValid ((s.2.dcacheTags w1).mem set) = 1#1 →
      tagWordAddr ((s.2.dcacheTags w1).mem set) = tag →
      tagWordValid ((s.2.dcacheTags w2).mem set) = 1#1 →
      tagWordAddr ((s.2.dcacheTags w2).mem set) = tag →
      w1 = w2)

/-- 9. Concrete DbusAxi hardware invariant (`DbusAxiHwInv ∧ DbusAxiSingleBeatInv`). -/
def concreteDbusAxiInv (s : CoreBridge.CoreWithRams) : Prop :=
  let axi := DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)
  DbusAxiHwInv axi ∧ DbusAxiSingleBeatInv axi

/-- 10. Concrete CPU-side Debug-idle invariant (`ex.valid = 1 → ex.ctrl.doEbreak = 0`). -/
def concreteDebugIdleInv (s : CoreBridge.CoreWithRams) : Prop :=
  let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex
  ex.valid = 1#1 → ex.ctrl.doEbreak = 0#1

/-- **Concrete `CoreInvBundle` Instantiation on Live `CpuAclkState × CacheRams16`:**
Instantiates all `10` unit invariants of `CoreInv.CoreInvBundle`. -/
def coreInvConcrete : CoreInvBundle CoreBridge.CoreWithRams where
  fetchDecompInv := concreteFetchDecompInv
  pipeStagesInv  := concretePipeStagesInv
  regFileInv     := concreteRegFileInv
  mulDivInv      := concreteMulDivInv
  aesZknInv      := concreteAesZknInv
  csrTrapInv     := concreteCsrTrapInv
  mmuInv         := concreteMmuInv
  cacheInv       := concreteCacheInv
  dbusAxiInv     := concreteDbusAxiInv
  debugIdleInv   := concreteDebugIdleInv

/-- **Bridge to `CoreBridge.absIsa`:**
Whenever `coreInvConcrete.regFileInv s` holds and `bootX0Clr = 0#1`, the architectural
abstraction `CoreBridge.absIsa s.1 mem` satisfies `ArchState.x0Zero` (`regs 0 = 0#32`). -/
theorem absIsa_x0Zero_of_coreInv (s : CoreBridge.CoreWithRams) (mem : PhysMem)
    (hRf : coreInvConcrete.regFileInv s)
    (hNoClr : (RegFile.RegFileStateRec.ofQ (cpuRegFile s.1)).bootX0Clr = 0#1) :
    (CoreBridge.absIsa s.1 mem).x0Zero := by
  have hx0 := hRf.1 hNoClr
  rcases s with ⟨⟨ft, dec, stgs, ⟨clr, buf, rf, ⟨⟩⟩, md, aes, csr, mmu, ic, dc, axi, ⟨⟩⟩, rams⟩
  cases rf with
  | cons hd tl =>
    exact hx0

/-! ## 3. Whole-Core Synchronous Reset State & Establishment (`rst = 1#1`) -/

/-- Whole-core synchronous `ResetState` predicate covering all resettable components of
`CpuAclkState.interp`. -/
def CoreResetState (st : CpuAclkState.interp) : Prop :=
  let f := Fetch.FetchStateRec.ofQ (cpuFetch st)
  let d := Fetch.DecompStateRec.ofQ (cpuDecomp st)
  let p := StageRegs.PipeStagesStateRec.ofQ (cpuStages st)
  let r := RegFile.RegFileStateRec.ofQ (cpuRegFile st)
  let m := MulDiv.DivRegsState.ofQ (cpuMulDiv st).1
  let c := cpuCsrTrap st
  let a := DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi st)
  (f.booted = 0#1 ∧ f.inc = 0#1 ∧ f.s1InValid = 0#1 ∧ f.s2Valid = 0#1) ∧
  (d.bufValid = 0#1 ∧ d.throw2Reg = 0#1) ∧
  (p.ex.valid = 0#1 ∧ p.mem.valid = 0#1 ∧ p.wb.valid = 0#1 ∧
   p.ptwShare.mem = 0#1 ∧ p.ptwShare.wb = 0#1) ∧
  (r.bootX0Clr = 1#1 ∧ r.wbBuf.valid = 0#1) ∧
  m.counter = 0#6 ∧
  (c.1.1 = PrivMode.machine.toQ ∧ c.1.2.1.1 = PrivMode.machine.toQ ∧
   c.2.1.1.1 = 0#1 ∧ c.2.1.2.2.1.2.2.2.2.1 = 0#3) ∧
  (cpuMmu st).2.2.1.1 = 0#3 ∧
  ICacheResetState (cpuICache st) ∧
  DataCacheResetState (cpuDCache st) ∧
  (a.m2s.valid = 0#1 ∧ a.s2m.valid = 0#1 ∧ a.pendingWrites = 0#3 ∧
   a.inBurst = 0#1 ∧ a.forkAddrEn = 1#1 ∧ a.forkDataEn = 1#1 ∧ a.rsp.valid = 0#1)

/-- `CoreResetState` immediately implies all `10` unit invariants of `coreInvConcrete`
for ANY arbitrary `CacheRams16` contents! -/
theorem coreInvConcrete_of_resetState (s : CoreBridge.CoreWithRams)
    (hRst : CoreResetState s.1) :
    coreInvConcrete.holds s := by
  rcases hRst with ⟨⟨hBoot, _, _, _⟩, ⟨hBufV, _⟩, ⟨hExV, hMemV, hWbV, hPtwM, hPtwW⟩,
    ⟨hClr, hWbBufV⟩, hDivCnt, ⟨hPriv, hMpp, hPiV, hLib⟩, hPtwSt, hIcRst, hDcRst,
    ⟨hM2sV, hS2mV, hPw, hInB, hFA, _, _⟩⟩
  refine CoreInvBundle.holds_intro coreInvConcrete s ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨fun h => absurd (hBoot.symm.trans h) (by decide),
      fun ⟨h, _⟩ => absurd (hBufV.symm.trans h) (by decide)⟩
  · refine ⟨fun h => absurd (hExV.symm.trans h) (by decide),
      fun h => absurd (hMemV.symm.trans h) (by decide),
      fun h => absurd (hWbV.symm.trans h) (by decide),
      fun h => absurd (hPtwM.symm.trans h) (by decide),
      fun h => absurd (hPtwW.symm.trans h) (by decide),
      fun _ => hWbV⟩
  · exact ⟨fun h => absurd (hClr.symm.trans h) (by decide),
      fun h => absurd (hWbBufV.symm.trans h) (by decide)⟩
  · dsimp only [coreInvConcrete, concreteMulDivInv]; rw [hDivCnt]; decide
  · intro h; exact absurd (hWbV.symm.trans h) (by decide)
  · refine ⟨?_, ?_, fun h => absurd (hPiV.symm.trans h) (by decide), Or.inl hLib⟩
    · change privBitsIsArch (cpuCsrTrap s.1).1.1
      simp [privBitsIsArch, hPriv, PrivMode.toQ, PrivMode.ofQ, PrivMode.isArch]
    · change privBitsIsArch (cpuCsrTrap s.1).1.2.1.1
      simp [privBitsIsArch, hMpp, PrivMode.toQ, PrivMode.ofQ, PrivMode.isArch]
  · refine ⟨?_, fun h => absurd hPtwSt h⟩
    change ptwStateIsArchBv (asPtwBv3 (cpuMmu s.1).2.2.1.1)
    dsimp only [ptwStateIsArchBv, asPtwBv3]
    rw [hPtwSt]; decide
  · rcases hIcRst with ⟨hIcFp, hIcV, hIcErr, hIcCmd, _, hIcWi⟩
    rcases hDcRst with ⟨hDcFw, hDcFc, _, _, _, hDcLv, hDcLc, hDcLw, hDcLe⟩
    refine ⟨fun h => absurd (hIcCmd.symm.trans h) (by decide),
      fun _ => ⟨hIcWi, hIcErr⟩,
      Or.inl hDcLw,
      fun _ => ⟨hDcLc, hDcLe⟩,
      fun _ => hDcFw,
      fun _ hFp0 => absurd (hIcFp.symm.trans hFp0) (by decide),
      fun set hFl => ?_⟩
    exfalso
    rcases hFl with hBit7 | hLt
    · rw [hDcFc] at hBit7; exact absurd hBit7 (by decide)
    · rw [hDcFc] at hLt; exact Nat.not_lt_zero set.toNat hLt
  · exact ⟨⟨fun h => absurd (hM2sV.symm.trans h) (by decide), Or.inl hFA, by simp [hPw]⟩,
      ⟨hInB, fun h => absurd (hS2mV.symm.trans h) (by decide),
        fun h => absurd (hM2sV.symm.trans h) (by decide)⟩⟩
  · intro h; exact absurd (hExV.symm.trans h) (by decide)

/-! ## 4. Modular `stepCpuAclk` Component Projection & Unit Preservation Helpers -/

private theorem qMulDiv_counter_le_33 (st : MulDiv.MulDivState.qtype.interp)
    (inp : MulDiv.MulDivIn.qtype.interp)
    (hLe : (MulDiv.DivRegsState.ofQ st.1).counter.toNat ≤ 33) :
    (MulDiv.DivRegsState.ofQ ((MulDiv.qMulDiv.stepFn st inp).1).1).counter.toNat ≤ 33 := by
  have hStep : ∀ (cnt : BitVec 6) (c1 c2 : BitVec 1), cnt.toNat ≤ 33 →
      (if (c1 != 0#1) = true then 0#6
       else if (c2 != 0#1) = true then (if (BitVec.ofBool (cnt == 33#6) != 0#1) = true then 0#6
         else cnt + 1#6)
       else cnt).toNat ≤ 33 := by
    intro cnt c1 c2 hC
    rcases bv1_cases c1 with rfl | rfl
    · rcases bv1_cases c2 with rfl | rfl
      · exact hC
      · simp only [show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
          Bool.false_eq_true, ↓reduceIte]
        by_cases h33 : cnt = 33#6
        · subst h33; decide
        · have hBeq : (cnt == 33#6) = false := beq_false_of_ne h33
          simp only [hBeq, bv1_ofBool_false, show (0#1 != 0#1) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          have hLt33 : cnt.toNat < 33 :=
            Nat.lt_of_le_of_ne hC fun h => h33 (BitVec.eq_of_toNat_eq h)
          have hAdd : (cnt + 1#6).toNat = cnt.toNat + 1 := by
            rw [BitVec.toNat_add]; simp; omega
          omega
    · simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte]; decide
  exact hStep _ _ _ hLe

private theorem dcacheWbComb_cmdLast_eq_one (inp : DataCache.DCacheWbCombIn.interp) :
    (DataCache.dcacheWbCombMod.eval inp).2.1.2.2.2.2.2.2.2.1 = 1#1 := by
  rfl

private theorem qStageRegsStep_preserves_doEbreak
    (rst : BitVec 1) (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp)
    (hInv : (StageRegs.PipeStagesStateRec.ofQ st).ex.valid = 1#1 →
            (StageRegs.PipeStagesStateRec.ofQ st).ex.ctrl.doEbreak = 0#1)
    (hDecNoEb : dp.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1) :
    let st' := (StageRegs.qStageRegsStep.stepFn st (rst, arb, dp, ())).1
    (StageRegs.PipeStagesStateRec.ofQ st').ex.valid = 1#1 →
    (StageRegs.PipeStagesStateRec.ofQ st').ex.ctrl.doEbreak = 0#1 := by
  dsimp only
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  rcases bv1_cases rst with rfl | rfl
  · rcases bv1_cases exS with rfl | rfl
    · intro _; exact hDecNoEb
    · intro hV'; exact hInv ((bv1_and_eq_one_iff _ _).mp hV').2
  · intro hV'; change 0#1 = 1#1 at hV'; exact absurd hV' (by decide)

private theorem qStageRegsStep_reset_establishes
    (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp) :
    let p := StageRegs.PipeStagesStateRec.ofQ
      (StageRegs.qStageRegsStep.stepFn st (1#1, arb, dp, ())).1
    p.ex.valid = 0#1 ∧ p.mem.valid = 0#1 ∧ p.wb.valid = 0#1 ∧
    p.ptwShare.mem = 0#1 ∧ p.ptwShare.wb = 0#1 :=
  ⟨rfl, rfl, rfl, bv1_zero_and _, bv1_zero_and _⟩

private theorem qFetchStep_reset_establishes
    (st : Fetch.FetchState.interp) (resetVec : BitVec 32) (fIn : Fetch.FetchStepIn.interp) :
    let f := Fetch.FetchStateRec.ofQ (Fetch.qFetchStep.stepFn st (1#1, resetVec, fIn, ())).1
    f.booted = 0#1 ∧ f.inc = 0#1 ∧ f.s1InValid = 0#1 ∧ f.s2Valid = 0#1 := by
  have h0 : ∀ x y : BitVec 1, (if ((1#1 ||| x) != 0#1) = true then 0#1 else y) = 0#1 := by
    intro x y; rw [bv1_one_or]; rfl
  exact ⟨rfl, h0 _ _, rfl, rfl⟩

private theorem qDecompStep_reset_establishes
    (st : Fetch.DecompState.interp) (resetVec : BitVec 32) (dIn : Fetch.DecompStepIn.interp) :
    let d := Fetch.DecompStateRec.ofQ (Fetch.qDecompStep.stepFn st (1#1, resetVec, dIn, ())).1
    d.bufValid = 0#1 ∧ d.throw2Reg = 0#1 := by
  have h0 : ∀ x y : BitVec 1, (if ((1#1 ||| x) != 0#1) = true then 0#1 else y) = 0#1 := by
    intro x y; rw [bv1_one_or]; rfl
  exact ⟨h0 _ _, h0 _ _⟩

private theorem qRegFileNext_toQ_ofQ (st : RegFile.RegFileState.interp) :
    (RegFile.RegFileStateRec.ofQ st).toQ = st := by
  rcases st with ⟨clr, ⟨bV, bA, bD, ⟨⟩⟩, rf, ⟨⟩⟩
  rfl

private theorem qRegFileNext_reset_establishes
    (st : RegFile.RegFileState.interp) (wbRd : BitVec 5) (wbFinal : BitVec 32) (wbFire : BitVec 1) :
    let r := RegFile.RegFileStateRec.ofQ
      (RegFile.qRegFileNext.stepFn st (1#1, wbRd, wbFinal, wbFire, ())).1
    r.bootX0Clr = 1#1 ∧ r.wbBuf.valid = 0#1 := by
  have h := regFile_reset_establishes (RegFile.RegFileStateRec.ofQ st) wbRd wbFinal wbFire
  dsimp only [regFileNextEval] at h
  rw [qRegFileNext_toQ_ofQ] at h
  exact h

private theorem qRegFileNext_hwInv_preserved
    (rst : BitVec 1) (st : RegFile.RegFileState.interp)
    (wbRd : BitVec 5) (wbFinal : BitVec 32) (wbFire : BitVec 1)
    (hInv : RegFileHwInv (RegFile.RegFileStateRec.ofQ st))
    (hRdNz : wbFire = 1#1 → wbRd ≠ 0#5)
    (hClrNoFire : (RegFile.RegFileStateRec.ofQ st).bootX0Clr = 1#1 → wbFire = 0#1) :
    RegFileHwInv (RegFile.RegFileStateRec.ofQ
      (RegFile.qRegFileNext.stepFn st (rst, wbRd, wbFinal, wbFire, ())).1) := by
  have h := regFile_hwInv_preserved rst (RegFile.RegFileStateRec.ofQ st) wbRd wbFinal wbFire
    hInv hRdNz hClrNoFire
  rw [qRegFileNext_toQ_ofQ] at h
  exact h

private theorem wbStageComb_eval_wbFire_implies (inp : RegFile.WbStageIn.interp) :
    (evalQFns RegFile.wbStageCombFn inp).2.2.2.2.1 = 1#1 →
    inp.1 = 1#1 ∧ inp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#1 := by
  intro hF
  have ⟨hWe, hRest⟩ := (bv1_and_eq_one_iff _ _).mp hF
  exact ⟨((bv1_and_eq_one_iff _ _).mp hRest).1, hWe⟩

private theorem qMulDiv_reset_counter (st : MulDiv.MulDivState.qtype.interp)
    (mdIn : MulDiv.MulDivIn.qtype.interp) (hRst : mdIn.1.1 = 1#1) :
    (MulDiv.DivRegsState.ofQ ((MulDiv.qMulDiv.stepFn st mdIn).1).1).counter = 0#6 := by
  rcases mdIn with
    ⟨⟨rst, wbs, mv, mid, m13, eid, e13, rs1s, rs2s, ers1, ers2, ⟨⟩⟩, mstk, emo, wmo, ⟨⟩⟩
  dsimp only at hRst; subst hRst
  exact mulDiv_reset_establishes st wbs mv mid m13 eid e13 rs1s rs2s ers1 ers2 mstk emo wmo

private theorem dbusAxi_toQ_ofQ (st : DbusAxi.DbusAxiState.interp) :
    (DbusAxi.DbusAxiStateRec.ofQ st).toQ = st := by
  rcases st with ⟨⟨mV, ⟨m1, m2, m3, m4, m5, m6, ⟨⟩⟩, ⟨⟩⟩,
                  ⟨sV, ⟨s1, s2, s3, s4, s5, s6, ⟨⟩⟩, ⟨⟩⟩,
                  pw, inB, fA, fD, ⟨r1, r2, r3, ⟨⟩⟩, ⟨⟩⟩
  rfl

private theorem dbusAxiIn_toQ_ofQ (inp : DbusAxi.DbusAxiIn.interp) :
    (DbusAxi.DbusAxiInRec.ofQ inp).toQ = inp := by
  rcases inp with ⟨cV, ⟨c1, c2, c3, c4, c5, c6, ⟨⟩⟩, awR, wR, bV, arR, rV, rRsp, rD, ⟨⟩⟩
  rcases bv2_cases rRsp with rfl | rfl | rfl | rfl <;> rfl

/-! ## 5. O(N) DAG-Preserving `stepCpuAclk` Decomposition & Core-Level Theorems -/

private def StepCpuAclkStateGoal (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) : Prop :=
  (∃ fIn : Fetch.FetchStepIn.interp,
    cpuFetch cpuN = (Fetch.qFetchStep.stepFn (cpuFetch st) (inp.1, inp.2.1, fIn, ())).1) ∧
  (∃ dIn : Fetch.DecompStepIn.interp,
    cpuDecomp cpuN = (Fetch.qDecompStep.stepFn (cpuDecomp st) (inp.1, inp.2.1, dIn, ())).1) ∧
  (∃ (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp),
    (inp.2.2.2.2.2.2.1.1.1 = 0#1 → dp.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1) ∧
    cpuStages cpuN = (StageRegs.qStageRegsStep.stepFn (cpuStages st) (inp.1, arb, dp, ())).1) ∧
  (∃ (wbIn : RegFile.WbStageIn.interp),
    wbIn.1 = (cpuStages st).2.2.1.1 ∧
    wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.2.1 ∧
    let wbOut := evalQFns RegFile.wbStageCombFn wbIn
    cpuRegFile cpuN = (RegFile.qRegFileNext.stepFn (cpuRegFile st)
      (inp.1, (cpuStages st).2.2.1.2.2.1.2.2.1, wbOut.1, wbOut.2.2.2.2.1, ())).1) ∧
  (∃ mdIn : MulDiv.MulDivIn.qtype.interp,
    mdIn.1.1 = inp.1 ∧
    cpuMulDiv cpuN = (MulDiv.qMulDiv.stepFn (cpuMulDiv st) mdIn).1) ∧
  (∃ (csrEIn : CsrTrap.CsrTrapEarlyIn.interp) (rmw : CsrTrap.CsrRmwOut.interp)
     (ctrl : CsrTrap.CsrStageCtrlIn.interp) (extIrq : BitVec 32)
     (dec : CsrTrap.CsrDecodeNextIn.interp) (exe : CsrTrap.CsrExecuteNextIn.interp)
     (wb : CsrTrap.CsrWbNextIn.interp) (dbg : DebugCoreCtrl.interp),
    csrEIn.1 = cpuCsrTrap st ∧
    cpuCsrTrap cpuN = CsrTrap.csrTrapNextMod.eval
      (inp.1, cpuCsrTrap st, CsrTrap.csrTrapEarlyMod.eval csrEIn, rmw, ctrl, extIrq,
       dec, exe, wb, dbg, ())) ∧
  (∃ (comb : Mmu.MmuLookupOut.qtype.interp) (late : Mmu.MmuLateIn.qtype.interp),
    cpuMmu cpuN = Mmu.mmuNext.eval (inp.1, (cpuMmu st, (comb, late)))) ∧
  (∃ icIn : ICache.ICacheNextModIn.interp,
    icIn.1 = inp.1 ∧
    cpuICache cpuN = (evalQFns ICache.icacheNextFn icIn).1) ∧
  (∃ dcIn : DataCache.DCacheNextIn.interp,
    dcIn.1 = inp.1 ∧
    cpuDCache cpuN = (DataCache.dcacheNextMod.eval dcIn).1) ∧
  (∃ axiIn : DbusAxi.DbusAxiIn.interp,
    axiIn.2.1.2.2.2.2.2.1 = 1#1 ∧
    cpuDbusAxi cpuN = DbusAxi.dbusAxiNext.eval (inp.1, (cpuDbusAxi st, axiIn)))

/-- O(N) DAG-preserving decomposition of live `Core.stepCpuAclk` into its `10` standalone
unit next-state calls via `CoreCpuStepView.stepCpuAclk_canonView`. -/
private theorem stepCpuAclk_decompose (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :
    StepCpuAclkStateGoal st inp (CoreBridge.cpuAclkStepFn st inp).1 := by
  obtain ⟨c⟩ := CoreCpuStepView.stepCpuAclk_canonView st inp
  have hDcTail := c.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hAxiTail := hDcTail.2.2.2.2.2.2.2.2.2.2.2
  have hRf := c.hW4Pipe.2.2.2.1
  rw [c.hW2.2.2.2.2.2.2] at hRf
  have hCsr := c.hW4PrivMem.1
  rw [c.hW4PrivMem.2.1, c.hW1.2.2.2.1] at hCsr
  have hDoEb : inp.2.2.2.2.2.2.1.1.1 = 0#1 → c.stgDp.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1 := by
    intro hDbg0
    rw [c.hW4Pipe.2.2.1]
    have hProj : ∀ (d : Decode.DecodedCtrl.interp) (eb : BitVec 1),
        (Core.mkDecExCtrl (var := QType.interp) (fn := QType.interpFn)
          (.const d) (.const eb)).interp.2.2.2.2.2.2.2.1 = eb := fun _ _ => rfl
    rw [hProj, hDbg0]; simp
  refine ⟨⟨c.fIn, c.hW4Front.1⟩, ⟨c.dIn, c.hW4Front.2.1⟩, ⟨c.stgArb, c.stgDp, hDoEb, c.hW4Pipe.1⟩,
    ⟨_, rfl, rfl, hRf⟩, ⟨_, rfl, c.hW4Pipe.2.2.2.2.1⟩,
    ⟨c.csrEIn, c.csrRmw, _, _, _, _, _, _, ?_, hCsr⟩,
    ⟨c.mmuComb, c.mmuLateIn, c.hW4PrivMem.2.2.1⟩,
    ⟨c.icNextIn, ?_, c.hW4Front.2.2.1⟩,
    ⟨c.dcIn, hDcTail.2.1, hDcTail.1⟩,
    ⟨c.axiNextIn, ?_, hAxiTail.1⟩⟩
  · rw [c.hW1.2.2.2.2.1]
  · rw [c.hW4Front.2.2.2.2.2]
  · rw [hAxiTail.2, c.hW1.2.2.1]
    exact dcacheWbComb_cmdLast_eq_one _

/-- **Whole-Core Synchronous Reset Establishment on Live `CoreBridge.CoreWithRamsStep`:**
From ANY arbitrary power-on state `s : CoreBridge.CoreWithRams` (arbitrary flops + arbitrary
16 cache SRAMs), holding `inp.rst = 1#1` for 1 active clock edge establishes BOTH
`CoreResetState s'.1` AND all `10` invariants of `coreInvConcrete.holds s'`! -/
theorem coreWithRamsStep_reset_establishes
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (hStep : CoreBridge.CoreWithRamsStep s inp s')
    (hRst : inp.1 = 1#1) :
    CoreResetState s'.1 ∧ coreInvConcrete.holds s' := by
  obtain ⟨hCpu, _⟩ := hStep
  have hResetSt : CoreResetState s'.1 := by
    rw [hCpu]
    have hEffRst : (CoreBridge.feedRamsToCpuAclk s.2 inp).1 = 1#1 := hRst
    obtain ⟨⟨fIn, hFt⟩, ⟨dIn, hDec⟩, ⟨arb, dp, _, hStg⟩, ⟨wbIn, _, _, hRf⟩,
      ⟨mdIn, hMdR, hMd⟩, ⟨csrEIn, rmw, ctrl, extIrq, dec, exe, wb, dbg, _, hCsr⟩,
      ⟨comb, late, hMmu⟩, ⟨icIn, hIcR, hIc⟩, ⟨dcIn, hDcR, hDc⟩, ⟨axiIn, _, hAxi⟩⟩ :=
      stepCpuAclk_decompose s.1 (CoreBridge.feedRamsToCpuAclk s.2 inp)
    rw [hEffRst] at hFt hDec hStg hRf hMdR hCsr hMmu hIcR hDcR hAxi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hFt]
      exact qFetchStep_reset_establishes (cpuFetch s.1) _ fIn
    · rw [hDec]
      exact qDecompStep_reset_establishes (cpuDecomp s.1) _ dIn
    · rw [hStg]
      exact qStageRegsStep_reset_establishes (cpuStages s.1) arb dp
    · rw [hRf]
      exact qRegFileNext_reset_establishes (cpuRegFile s.1) _ _ _
    · rw [hMd]
      exact qMulDiv_reset_counter (cpuMulDiv s.1) mdIn hMdR
    · rw [hCsr]
      have hC := csrTrap_reset_establishes (cpuCsrTrap s.1)
        (CsrTrap.csrTrapEarlyMod.eval csrEIn) rmw ctrl extIrq dec exe wb dbg
      exact ⟨hC.1, hC.2.1.symm ▸ rfl, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · rw [hMmu]
      exact (mmu_reset_establishes (cpuMmu s.1) comb late).1
    · rw [hIc]
      exact icache_reset_establishes icIn hIcR
    · rw [hDc]
      exact dcache_reset_establishes dcIn hDcR
    · rw [hAxi]
      have hA := dbusAxi_reset_establishes_hwInv (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1))
        (DbusAxi.DbusAxiInRec.ofQ axiIn)
      rw [dbusAxi_toQ_ofQ, dbusAxiIn_toQ_ofQ] at hA
      exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1⟩
  exact ⟨hResetSt, coreInvConcrete_of_resetState s' hResetSt⟩

/-- **Concrete Single-Step Preservation 1 (`coreStep_preserves_dbusAxiInv`):**
Directly on live `CoreBridge.CoreWithRamsStep`, `coreInvConcrete.dbusAxiInv`
(`DbusAxiHwInv ∧ DbusAxiSingleBeatInv`) is UNCONDITIONALLY preserved! -/
theorem coreStep_preserves_dbusAxiInv
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (hInv : coreInvConcrete.dbusAxiInv s)
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    coreInvConcrete.dbusAxiInv s' := by
  obtain ⟨hCpu, _⟩ := hStep
  dsimp only [coreInvConcrete, concreteDbusAxiInv] at hInv ⊢
  rw [hCpu]
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨axiIn, hLast, hAxi⟩⟩ :=
    stepCpuAclk_decompose s.1 (CoreBridge.feedRamsToCpuAclk s.2 inp)
  rw [hAxi]
  have h1 := (dbusAxi_hwInv_preserved (CoreBridge.feedRamsToCpuAclk s.2 inp).1
    (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)) (DbusAxi.DbusAxiInRec.ofQ axiIn) hInv.1).1
  have h2 := dbusAxi_singleBeat_preserved (CoreBridge.feedRamsToCpuAclk s.2 inp).1
    (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)) (DbusAxi.DbusAxiInRec.ofQ axiIn) hInv.2 hLast
  rw [dbusAxi_toQ_ofQ, dbusAxiIn_toQ_ofQ] at h1 h2
  exact ⟨h1, h2⟩

/-- **Concrete Single-Step Preservation 2 (`coreStep_preserves_mulDivInv`):**
Directly on live `CoreBridge.CoreWithRamsStep`, `coreInvConcrete.mulDivInv`
(`div.counter ≤ 33`) is UNCONDITIONALLY preserved! -/
theorem coreStep_preserves_mulDivInv
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (hInv : coreInvConcrete.mulDivInv s)
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    coreInvConcrete.mulDivInv s' := by
  obtain ⟨hCpu, _⟩ := hStep
  dsimp only [coreInvConcrete, concreteMulDivInv] at hInv ⊢
  rw [hCpu]
  obtain ⟨_, _, _, _, ⟨mdIn, _, hMd⟩, _, _, _, _, _⟩ :=
    stepCpuAclk_decompose s.1 (CoreBridge.feedRamsToCpuAclk s.2 inp)
  rw [hMd]
  exact qMulDiv_counter_le_33 (cpuMulDiv s.1) mdIn hInv

/-- **Concrete Single-Step Preservation 3 (`coreStep_preserves_ptwState_isArch`):**
Directly on live `CoreBridge.CoreWithRamsStep`, `PtwState.isArch` (`mmu.ptw.state ≤ 4#3`, the core
component of `coreInvConcrete.mmuInv`) is UNCONDITIONALLY preserved! -/
theorem coreStep_preserves_ptwState_isArch
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (hArch : ptwStateIsArchBv (asPtwBv3 (cpuMmu s.1).2.2.1.1))
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    ptwStateIsArchBv (asPtwBv3 (cpuMmu s'.1).2.2.1.1) := by
  obtain ⟨hCpu, _⟩ := hStep
  rw [hCpu]
  obtain ⟨_, _, _, _, _, _, ⟨comb, late, hMmu⟩, _, _, _⟩ :=
    stepCpuAclk_decompose s.1 (CoreBridge.feedRamsToCpuAclk s.2 inp)
  rw [hMmu]
  exact mmu_ptwState_isArch_preserved _ (cpuMmu s.1) comb late (Or.inr hArch)

/-- **Concrete Single-Step Preservation 4 (`coreStep_preserves_csrPrivMpp_isArch`):**
Directly on live `CoreBridge.CoreWithRamsStep`, `privilege.isArch ∧ mstatus.mpp.isArch`
(from `coreInvConcrete.csrTrapInv`) is UNCONDITIONALLY preserved! -/
theorem coreStep_preserves_csrPrivMpp_isArch
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (hPriv : privBitsIsArch (cpuCsrTrap s.1).1.1)
    (hMpp  : privBitsIsArch (cpuCsrTrap s.1).1.2.1.1)
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    privBitsIsArch (cpuCsrTrap s'.1).1.1 ∧ privBitsIsArch (cpuCsrTrap s'.1).1.2.1.1 := by
  obtain ⟨hCpu, _⟩ := hStep
  rw [hCpu]
  obtain ⟨_, _, _, _, _, ⟨csrEIn, rmw, ctrl, extIrq, dec, exe, wb, dbg, hESt, hCsr⟩, _, _, _, _⟩ :=
    stepCpuAclk_decompose s.1 (CoreBridge.feedRamsToCpuAclk s.2 inp)
  rw [hCsr]
  rcases csrEIn with ⟨eSt, eDbg, eExV, eExEnv, eWb, ⟨⟩⟩
  dsimp only at hESt; subst hESt
  exact csrTrapNext_priv_mpp_isArch_preserved _ (cpuCsrTrap s.1) _ rmw ctrl extIrq dec exe wb dbg
    hPriv hMpp (csrTrapEarly_effPriv_isArch (cpuCsrTrap s.1) eDbg eExV eExEnv eWb hPriv)

/-- **Concrete Single-Step Preservation 5 (`coreStep_preserves_debugIdleInv`):**
Directly on live `CoreBridge.CoreWithRamsStep`, whenever `inp.dbgMoore.cpuCtrl.debugUsed = 0#1`
(discharged by `CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu`), `coreInvConcrete.debugIdleInv`
(`ex.valid = 1#1 → ex.ctrl.doEbreak = 0#1`) is preserved! -/
theorem coreStep_preserves_debugIdleInv
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (hInv : coreInvConcrete.debugIdleInv s)
    (hDbgUnused : inp.2.2.2.2.2.2.1.1.1 = 0#1)
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    coreInvConcrete.debugIdleInv s' := by
  obtain ⟨hCpu, _⟩ := hStep
  dsimp only [coreInvConcrete, concreteDebugIdleInv] at hInv ⊢
  rw [hCpu]
  obtain ⟨_, _, ⟨arb, dp, hNoEb, hStg⟩, _, _, _, _, _, _, _⟩ :=
    stepCpuAclk_decompose s.1 (CoreBridge.feedRamsToCpuAclk s.2 inp)
  rw [hStg]
  exact qStageRegsStep_preserves_doEbreak _ (cpuStages s.1) arb dp hInv (hNoEb hDbgUnused)

/-- **Concrete Single-Step Preservation 6 (`coreStep_preserves_regFileInv`):**
Directly on live `CoreBridge.CoreWithRamsStep`, `coreInvConcrete.regFileInv` (`RegFileHwInv`:
`¬bootX0Clr → regFile[0] = 0#32` and `wbBuf` coherence) is preserved from
`coreInvConcrete.pipeStagesInv s` and `coreInvConcrete.regFileInv s`! -/
theorem coreStep_preserves_regFileInv
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (hPipe : coreInvConcrete.pipeStagesInv s)
    (hRf   : coreInvConcrete.regFileInv s)
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    coreInvConcrete.regFileInv s' := by
  obtain ⟨hCpu, _⟩ := hStep
  dsimp only [coreInvConcrete, concreteRegFileInv, concretePipeStagesInv,
    StageRegs.PipeStagesStateRec.ofQ, StageRegs.WbStageRec.ofQ, StageRegs.WbCtrlRec.ofQ,
    StageRegs.WbInstFieldsRec.ofQ] at hPipe hRf ⊢
  rw [hCpu]
  obtain ⟨_, _, _, ⟨wbIn, hWbV, hWbWe, hRfNext⟩, _, _, _, _, _, _⟩ :=
    stepCpuAclk_decompose s.1 (CoreBridge.feedRamsToCpuAclk s.2 inp)
  rw [hRfNext]
  refine qRegFileNext_hwInv_preserved _ (cpuRegFile s.1) _ _ _ hRf ?_ ?_
  · intro hFire
    have ⟨hV, hWe⟩ := wbStageComb_eval_wbFire_implies wbIn hFire
    rw [hWbV] at hV; rw [hWbWe] at hWe
    exact hPipe.2.2.1 hV hWe
  · intro hClr
    rcases bv1_cases (evalQFns RegFile.wbStageCombFn wbIn).2.2.2.2.1 with h0 | h1
    · exact h0
    · have ⟨hV, _⟩ := wbStageComb_eval_wbFire_implies wbIn h1
      rw [hWbV] at hV
      exact absurd ((hPipe.2.2.2.2.2 hClr).symm.trans hV) (by decide)

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete

end
