/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.GpioPulseProg
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.BdmaFilterProg
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.FifoPipelineProg
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopCoreGpioBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopSiliconTransfer
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.ProgCommon
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Wave-3 Top-Level Bridge: L5 Firmware → L3 `qPicoRv32` Hardware & L2/L6 Silicon Transfer
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopCoreProgramBridge`)

Closes the two vertical composition bridges documented in `Bio/README.md` (`<= std3`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero CEC/AIG/solver imports):

1. **Layer L5 Symbolic Firmware → Fabricated `1,202`-FF `qPicoRv32` Refinement (Layer L3):**
   Composes W2-C's `CoreRefinesBioMachine` (`qPicoRv32_refines_bioCoreSteps` and
   `qPicoRv32_reset_and_run_refines`) directly with W2-E's Layer L5 symbolic programs:
   - `qPicoRv32_exec_gpioPulseProg` & `qPicoRv32_gpioPulse_blocks_without_quantum`: from-reset
     cycle-accurate `qPicoRv32` execution of `GpioPulseProg` across arbitrary `n` quanta, matching
     `gpioPulseExpectedOut` on every quantum with full framing and `x20` quantum-barrier blocking.
   - `qPicoRv32_exec_bdmaFilterProg_{allowed,disallowed,unmapped}` &
     `qPicoRv32_exec_bdmaFilterProg`: from-reset cycle-accurate `qPicoRv32` execution of
     `BdmaFilterProg` directly invoking W2-E's allowed-write, disallowed-gutter-isolated (E11),
     and unmapped-`DECERR` theorems.
   - `qPicoRv32_refines_bioCoreSteps_of_inv` & `qPicoRv32_exec_fifoCore0Kernel`: full vertical
     chain **`Kraken.RISCV.byteStep1 .rv32imc` → `BioIsa.BioCoreSteps` → fabricated `1,202`-FF
     `qPicoRv32`** lifting `FifoPipelineProg.fifoPipeCore0_compute_via_kraken` (`MUL`+`ADD`,
     `a3 = a * x + b`) plus from-reset full-iteration `qPicoRv32_exec_fifoCore0_from_reset`.
2. **L2/L6 Silicon Step-Equivalence Transfer Bridge (`BioSiliconStepEquiv`):**
   Parameterized over any `BioSiliconStepEquiv` definitionally matching
   `ZeroGapGeneric.QSeqSiliconStepEquiv qBioBdmaSiliconWrap pinPred projOut siliconStep rmap invBit`
   with zero solver/CEC imports:
   - `bioSiliconStepEquiv_trace`: multi-cycle trace equivalence preserving `StatesRelated` across
     all `11,849` flip-flops and `projOut` across all connected primary outputs.
   - `bioSiliconWithRams4Run_iff_quartz` & `bioSilicon_transfer_hyperproperty`: universal
     `I`-indexed `n`-trace property and hyperproperty transfer onto closed-loop
     `(siliconStep ⊗ BioRams4)`.
   - `siliconStep_inherits_top_props`: zero-extra-proof transfer of
     `qBioBdma_bdma_protected_exclusion`, `stepBioBdmaClosedLoop_imem_enabled_noninterference`,
     `qBioBdma_sfr_cfginfo`, `qBioBdma_alias_page_eq`, `qBioBdma_irq_silicon_spec`, and
     `qBioBdma_disabled_cores_cannot_op_fifo` directly onto any CEC-verified `siliconStep`!
3. **Constructive Non-Vacuity Witnesses:**
   - `qPicoRv32_l5_programs_nonvacuous` & `bioSiliconStepEquiv_self_nonvacuous`.

*Scope boundary:* Single-core `qPicoRv32 ⊑ BioIsa.stepCore` is proved end-to-end; lifting
4-core top-level `qBioBdma ⊑ BioSystem` (multi-core interleaving & CDC) remains future work.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs

public section

/-! ## 3. Deliverable 2.2: Cycle-Accurate `qPicoRv32` Execution of `BdmaFilterProg` (`<= std3`) -/

/-- Lift `(core, shared)` into a `BioSystem` with all cores enabled so single-core `.coreStep cid`
traces in W2-E's `BdmaFilterProg` coincide identically with `bioCoreSteps cid core shared`. -/
@[expose] def mkSingleCoreSys (cid : CoreId) (core : BioCoreState) (shared : BioSharedState) :
    BioSystem :=
  { cores := (Vec4.replicate core).set cid core
  , coreEnabled := Vec4.replicate true
  , quantumEpoch := Vec4.replicate 0
  , shared := shared }

private theorem runTrace_two_coreSteps_eq_bioCoreSteps (cid : CoreId)
    (core : BioCoreState) (shared : BioSharedState) :
    let s0 := mkSingleCoreSys cid core shared
    let sFinal := runTrace s0 [.coreStep cid, .coreStep cid]
    (sFinal.cores.get cid, sFinal.shared) = bioCoreSteps cid core shared [{}, {}] := by
  dsimp only [runTrace, List.foldl, stepSystem, mkSingleCoreSys, bioCoreSteps]
  have hen : (Vec4.replicate true).get cid = true := by
    rcases cid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]

private theorem bdmaFilter_traceStepPrecond (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (addr val : BitVec 32)
    (him : bdmaFilterImemLoaded (shared.imems.get cid))
    (hnqr8 : NoQuantaRdAt cid shared 8#32)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0#32)
    (ha0 : core.regs.X10 = addr) (ha1 : core.regs.X11 = val)
    (hal : isAligned .W32 addr = true)
    (hne0 : addr.extractLsb' 28 4 ≠ 0#4) :
    TraceStepPrecond cid core shared [{}, {}] := by
  have hdec0 : bioDecode ((bdmaFilterWords[0]'(by decide)).extractLsb' 0 16)
      (bdmaFilterWords[0]'(by decide)) =
      some ⟨⟨.SW .a1 { base := .a0, offset := .int64 0 }⟩, 4, .a0, .a1, true, true, none⟩ := rfl
  have hdec1 : bioDecode ((bdmaFilterWords[1]'(by decide)).extractLsb' 0 16)
      (bdmaFilterWords[1]'(by decide)) =
      some ⟨⟨.LW .a2 { base := .a0, offset := .int64 0 }⟩, 4, .a0, .x0,
        true, false, some .a2⟩ := rfl
  have hAlign : addr &&& ~~~3#32 = addr := by
    have h02 : addr.extractLsb' 0 2 = 0#2 := by
      unfold isAligned at hal; exact beq_iff_eq.mp hal
    have hb0 : addr.getLsbD 0 = false := by
      have h := congrArg (fun x : BitVec 2 => x.getLsbD 0) h02
      simp only [BitVec.getLsbD_extractLsb', show 0 < 2 by decide, decide_true, Bool.true_and,
        Nat.zero_add, BitVec.getLsbD_zero] at h; exact h
    have hb1 : addr.getLsbD 1 = false := by
      have h := congrArg (fun x : BitVec 2 => x.getLsbD 1) h02
      simp only [BitVec.getLsbD_extractLsb', show 1 < 2 by decide, decide_true, Bool.true_and,
        Nat.zero_add, BitVec.getLsbD_zero] at h; exact h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
    by_cases h2 : i < 2
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [hb0, Bool.false_and]
      · simp only [hb1, Bool.false_and]
    · have h3 : (3#32 : BitVec 32).getLsbD i = false := by
        have hpow : 4 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i); omega
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
          show 3 % 2 ^ 32 = 3 from rfl, Nat.div_eq_of_lt (by omega : 3 < 2 ^ i)]; rfl
      simp only [hi, decide_true, h3, Bool.not_false, Bool.and_true]
  have hWriteImems : ∀ sh : BioSharedState, (bioWriteWord32 cid sh addr val).imems = sh.imems := by
    intro sh
    unfold bioWriteWord32 bioWriteMasked routeAddr
    dsimp only
    rw [hAlign, beq_false_of_ne hne0]
    cases (addr.extractLsb' 29 3 == 0b010#3)
    · cases (addr.extractLsb' 29 3 == 0b011#3)
      · rfl
      · cases filterAllows sh.filter addr <;> rfl
    · cases filterAllows sh.filter addr <;> rfl
  have hReadLocalKeep : ∀ (a : BitVec 32), a.toNat < 0x1000 →
      bioReadWord32 cid (bioWriteWord32 cid shared addr val) a = bioReadWord32 cid shared a := by
    intro a ha
    unfold bioReadWord32
    have hflt : (bioWriteWord32 cid shared addr val).filter = shared.filter := by
      unfold bioWriteWord32 bioWriteMasked routeAddr; dsimp only; rw [hAlign, beq_false_of_ne hne0]
      cases (addr.extractLsb' 29 3 == 0b010#3)
      · cases (addr.extractLsb' 29 3 == 0b011#3)
        · rfl
        · cases filterAllows shared.filter addr <;> rfl
      · cases filterAllows shared.filter addr <;> rfl
    rw [hflt, routeAddr_localRam_of_lt_0x1000 _ _ ha, hWriteImems]
  have hPre0 : StepPrecond cid core shared {} := by
    have ⟨hfh, hfw⟩ := fetch_local_word cid shared 0 _ (by omega) (him 0 (by decide))
    unfold StepPrecond
    rw [hnt, hnp, hpc]
    simp only [Bool.false_eq_true, ↓reduceIte, hfh, hfw, hdec0]
    refine ⟨rfl,
      noQuantaRdAt_of_local_word cid shared 1 _ (by omega) (him 1 (by decide))
        (by decide) (by decide),
      ?_, fun _ h => by cases h⟩
    intro k rs1 rs2 imm64 hop
    cases k with
    | sb => cases hop
    | sh => cases hop
    | sw =>
      cases hop
      have hEv0 : buildKrakenEvalRegs cid core shared {}
          ⟨⟨.SW .a1 { base := .a0, offset := .int64 0 }⟩, 4, .a0, .a1, true, true, none⟩ =
          core.regs.toRegFile := rfl
      have hPop0 : popMaskedFifos shared (bioFifoRdMask
          ⟨⟨.SW .a1 { base := .a0, offset := .int64 0 }⟩, 4, .a0, .a1, true, true, none⟩) =
          shared := rfl
      have h0add : (core.regs.toRegFile.get .a0 + (0 : Int64).toBitVec.setWidth 32) = addr := by
        rw [BioRegs.toRegFile_get_lt16 _ (by decide)]
        change core.regs.X10 + 0#32 = addr; rw [ha0, BitVec.add_zero]
      have ha1Eq : core.regs.toRegFile.get .a1 = val := by
        rw [BioRegs.toRegFile_get_lt16 _ (by decide)]; exact ha1
      dsimp only
      rw [hEv0, hPop0, h0add, ha1Eq]
      exact ⟨hReadLocalKeep _ (by decide), hReadLocalKeep _ (by decide),
        hReadLocalKeep _ (by decide)⟩
  -- Compute step 1 cleanly so we can discharge step 2 (`lw a2, 0(a0)`)
  have hStep0 : stepCore cid core shared {} =
      ({ core with pc := 4#32 }, bioWriteWord32 cid shared addr val, .stepped) := by
    rw [stepCore_eq_clean_of_word cid core shared {} 0 _ _ (by omega) hnt hnp hpc
      (him 0 (by decide)) hdec0 rfl]
    unfold stepCoreCleanOp
    have hrb : checkArchReadBlock core shared
        (.SW .a1 { base := .a0, offset := .int64 0 }) = none := rfl
    rw [hrb, show archFifoRdMask (.SW .a1 { base := .a0, offset := .int64 0 }) = 0#4 from rfl,
      show popMaskedFifos shared 0#4 = shared from rfl]
    have hev : archEvalRegs cid core shared {}
        (.SW .a1 { base := .a0, offset := .int64 0 }) = core.regs.toRegFile := rfl
    rw [hev]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.store, MemExpr.eval, ConstExpr.interp!,
      MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg, Config.bits, Xlen.bits]
    have ha0' : core.regs.get .a0 = addr := ha0
    have ha1' : core.regs.get .a1 = val := ha1
    simp only [BioRegs.toRegFile_get_lt16 _ (by decide : Reg.a0.toNat < 16),
      BioRegs.toRegFile_get_lt16 _ (by decide : Reg.a1.toNat < 16),
      ha0', ha1', show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
      hal, hpc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hreq : ∀ (a b : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32),
        evalBioEffects cid shared (Kraken.require_access .require_write_access a b ok) =
          evalBioEffects cid shared (ok ()) := fun _ _ _ => by
      dsimp only [Kraken.require_access]; split <;> rfl
    have hld0 : Mem.loadInt (∅ : Mem 32) addr 4 = none := by
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
      simp [List.range, List.range.loop, Std.ExtHashMap.get?_eq_getElem?]
    rw [hreq, hld0]
    dsimp only [evalBioEffects]
    simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq]
    rfl
  have him1 : bdmaFilterImemLoaded ((bioWriteWord32 cid shared addr val).imems.get cid) := by
    rw [hWriteImems]; exact him
  have hnqr8' : NoQuantaRdAt cid (bioWriteWord32 cid shared addr val) 8#32 := by
    have h1 : bioReadWord32 cid (bioWriteWord32 cid shared addr val) 8#32 =
        bioReadWord32 cid shared 8#32 := hReadLocalKeep 8#32 (by decide)
    have h2 : bioReadWord32 cid (bioWriteWord32 cid shared addr val) (8#32 + 2#32) =
        bioReadWord32 cid shared (8#32 + 2#32) := hReadLocalKeep (8#32 + 2#32) (by decide)
    unfold NoQuantaRdAt picoLatchedWord bioFetchHalf bioFetchWord32 bioReadHalf at hnqr8 ⊢
    simp only [show (8#32 : BitVec 32).getLsbD 1 = false from rfl,
      show (8#32 + 2#32 : BitVec 32).getLsbD 1 = true from rfl,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnqr8 ⊢
    rw [h1, h2]; exact hnqr8
  have hPre1 : StepPrecond cid { core with pc := 4#32 } (bioWriteWord32 cid shared addr val) {} :=
    stepPrecond_of_nonStore_local_word cid { core with pc := 4#32 }
      (bioWriteWord32 cid shared addr val) {} 1 _ _ (by omega) hnt hnp rfl
      (him1 1 (by decide)) hdec1 rfl hnqr8' (fun k _ _ _ h => by cases k <;> cases h) rfl
  exact ⟨hPre0, by rw [hStep0]; exact ⟨hPre1, trivial⟩⟩

private theorem top3_ne_zero_nibble_top {addr : BitVec 32} (hw : isBdmaWindowAddr addr) :
    addr.extractLsb' 28 4 ≠ 0#4 := by
  intro heq
  rcases hw with hmem | hperi
  · have hb := congrArg (fun x : BitVec 4 => x.getLsbD 1) heq
    have hb2 := congrArg (fun x : BitVec 3 => x.getLsbD 0) hmem
    simp at hb hb2; rw [hb] at hb2; cases hb2
  · have hb := congrArg (fun x : BitVec 4 => x.getLsbD 2) heq
    have hb2 := congrArg (fun x : BitVec 3 => x.getLsbD 1) hperi
    simp at hb hb2; rw [hb] at hb2; cases hb2

private theorem vec4_replicate_get_top {α : Type} (x : α) (i : Fin 4) :
    (Vec4.replicate x).get i = x := by
  rcases i with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem mkSingleCoreSys_core_get (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) :
    (mkSingleCoreSys cid core shared).cores.get cid = core :=
  Vec4.get_set_same _ _ _

/-- **Cycle-Accurate `qPicoRv32` Execution of `BdmaFilterProg` (Allowed Access, `<= std3`):**
Composes `qPicoRv32_reset_and_run_refines` directly with
`BdmaFilterProg.bdmaFilterProg_allowed_writes_target`. -/
theorem qPicoRv32_exec_bdmaFilterProg_allowed (cid : CoreId) (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared0 : BioSharedState) (startupEnv : BioCoreEnv)
    (rstInp : PicoRv32In) (addr val : BitVec 32) (k : Fin 4)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (ha0 : core0.regs.X10 = addr) (ha1 : core0.regs.X11 = val)
    (hal : isAligned .W32 addr = true) (hwin : isBdmaWindowAddr addr)
    (hmatch : filterRangeMatches (shared0.filter.rangeAt k) (addr.extractLsb' 12 20) = true)
    (him : bdmaFilterImemLoaded (shared0.imems.get cid))
    (hnqr8 : NoQuantaRdAt cid shared0 8#32) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let coreRst := BioCoreState.reset core0
    let (core', shared') := bioCoreSteps cid coreRst shared0 [{}, {}]
    (∃ (counts : List Nat) (q' : PicoRv32State),
      counts.length = 2 ∧
      (∀ c ∈ counts, c ≥ 1) ∧
      runPicoCoreTrace cid qRst shared0 ((startupEnv, true) :: expandStepEnvs [{}, {}] counts) =
        (q', shared') ∧
      CoreBoundaryRel cid q' core' shared') ∧
    shared'.extMem.readWord (addr.extractLsb' 2 30) = val ∧
    (∀ w : BitVec 30, w ≠ addr.extractLsb' 2 30 →
      shared'.extMem.readWord w = shared0.extMem.readWord w) ∧
    core'.regs.get .a2 = val ∧
    core'.pc = 8#32 ∧
    core'.trapped = false := by
  have hnqrPc0 : NoQuantaRdAt cid shared0 0#32 :=
    noQuantaRdAt_of_local_word cid shared0 0 _ (by omega) (him 0 (by decide))
      (by decide) (by decide)
  have hPre := bdmaFilter_traceStepPrecond cid (BioCoreState.reset core0) shared0 addr val
    him hnqr8 rfl rfl rfl ha0 ha1 hal (top3_ne_zero_nibble_top hwin)
  have hRef := qPicoRv32_reset_and_run_refines cid q0 core0 shared0 startupEnv rstInp [{}, {}]
    hregs0 hnqr0Dec hrst hnqrPc0 hPre
  let s0 := mkSingleCoreSys cid (BioCoreState.reset core0) shared0
  have hc0 : s0.cores.get cid = BioCoreState.reset core0 := mkSingleCoreSys_core_get cid _ _
  have hBdma := bdmaFilterProg_allowed_writes_target s0 cid addr val k
    (vec4_replicate_get_top true cid) him
    (by rw [hc0]; rfl) (by rw [hc0]; rfl) (by rw [hc0]; rfl)
    (by rw [hc0]; exact ha0) (by rw [hc0]; exact ha1) hal hwin hmatch
  have hEq := runTrace_two_coreSteps_eq_bioCoreSteps cid (BioCoreState.reset core0) shared0
  dsimp only at hRef hBdma hEq ⊢
  have hC : (bioCoreSteps cid (BioCoreState.reset core0) shared0 [{}, {}]).1 =
      (runTrace s0 [.coreStep cid, .coreStep cid]).cores.get cid := (congrArg Prod.fst hEq).symm
  have hS : (bioCoreSteps cid (BioCoreState.reset core0) shared0 [{}, {}]).2 =
      (runTrace s0 [.coreStep cid, .coreStep cid]).shared := (congrArg Prod.snd hEq).symm
  refine ⟨hRef, by rw [hS]; exact hBdma.2.1, by rw [hS]; exact hBdma.2.2.1,
    by rw [hC]; exact hBdma.2.2.2.1, by rw [hC]; exact hBdma.2.2.2.2.1,
    by rw [hC]; exact hBdma.2.2.2.2.2.1⟩

/-- **Cycle-Accurate `qPicoRv32` Execution of `BdmaFilterProg` (Disallowed Protected Isolation
& E11 Gutter Redirection, `<= std3`):**
Composes `qPicoRv32_reset_and_run_refines` directly with
`BdmaFilterProg.bdmaFilterProg_disallowed_preserves_protected`. -/
theorem qPicoRv32_exec_bdmaFilterProg_disallowed (cid : CoreId) (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared0 : BioSharedState) (startupEnv : BioCoreEnv)
    (rstInp : PicoRv32In) (Protected : BitVec 30 → Prop) (addr val : BitVec 32)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (ha0 : core0.regs.X10 = addr) (ha1 : core0.regs.X11 = val)
    (hal : isAligned .W32 addr = true) (hwin : isBdmaWindowAddr addr)
    (hdis : shared0.filter.disableFilterMem = false)
    (hdeny : ∀ k : Fin 4,
      filterRangeMatches (shared0.filter.rangeAt k) (addr.extractLsb' 12 20) = false)
    (hgutter : ¬ Protected ((bdmaGutterOf shared0.filter addr).extractLsb' 2 30))
    (him : bdmaFilterImemLoaded (shared0.imems.get cid))
    (hnqr8 : NoQuantaRdAt cid shared0 8#32) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let coreRst := BioCoreState.reset core0
    let gutter := bdmaGutterOf shared0.filter addr
    let (core', shared') := bioCoreSteps cid coreRst shared0 [{}, {}]
    (∃ (counts : List Nat) (q' : PicoRv32State),
      counts.length = 2 ∧
      (∀ c ∈ counts, c ≥ 1) ∧
      runPicoCoreTrace cid qRst shared0 ((startupEnv, true) :: expandStepEnvs [{}, {}] counts) =
        (q', shared') ∧
      CoreBoundaryRel cid q' core' shared') ∧
    (∀ w : BitVec 30, Protected w → shared'.extMem.readWord w = shared0.extMem.readWord w) ∧
    (∀ w : BitVec 30, w ≠ gutter.extractLsb' 2 30 →
      shared'.extMem.readWord w = shared0.extMem.readWord w) ∧
    shared'.extMem.readWord (gutter.extractLsb' 2 30) = val ∧
    core'.regs.get .a2 = val ∧
    core'.pc = 8#32 ∧
    core'.trapped = false := by
  have hnqrPc0 : NoQuantaRdAt cid shared0 0#32 :=
    noQuantaRdAt_of_local_word cid shared0 0 _ (by omega) (him 0 (by decide))
      (by decide) (by decide)
  have hPre := bdmaFilter_traceStepPrecond cid (BioCoreState.reset core0) shared0 addr val
    him hnqr8 rfl rfl rfl ha0 ha1 hal (top3_ne_zero_nibble_top hwin)
  have hRef := qPicoRv32_reset_and_run_refines cid q0 core0 shared0 startupEnv rstInp [{}, {}]
    hregs0 hnqr0Dec hrst hnqrPc0 hPre
  let s0 := mkSingleCoreSys cid (BioCoreState.reset core0) shared0
  have hc0 : s0.cores.get cid = BioCoreState.reset core0 := mkSingleCoreSys_core_get cid _ _
  have hBdma := bdmaFilterProg_disallowed_preserves_protected s0 cid Protected addr val
    (vec4_replicate_get_top true cid) him
    (by rw [hc0]; rfl) (by rw [hc0]; rfl) (by rw [hc0]; rfl)
    (by rw [hc0]; exact ha0) (by rw [hc0]; exact ha1) hal hwin hdis hdeny hgutter
  have hEq := runTrace_two_coreSteps_eq_bioCoreSteps cid (BioCoreState.reset core0) shared0
  dsimp only at hRef hBdma hEq ⊢
  have hC : (bioCoreSteps cid (BioCoreState.reset core0) shared0 [{}, {}]).1 =
      (runTrace s0 [.coreStep cid, .coreStep cid]).cores.get cid := (congrArg Prod.fst hEq).symm
  have hS : (bioCoreSteps cid (BioCoreState.reset core0) shared0 [{}, {}]).2 =
      (runTrace s0 [.coreStep cid, .coreStep cid]).shared := (congrArg Prod.snd hEq).symm
  refine ⟨hRef, by rw [hS]; exact hBdma.2.1, by rw [hS]; exact hBdma.2.2.1,
    by rw [hS]; exact hBdma.2.2.2.1, by rw [hC]; exact hBdma.2.2.2.2.1,
    by rw [hC]; exact hBdma.2.2.2.2.2.1, by rw [hC]; exact hBdma.2.2.2.2.2.2.1⟩

/-- **Cycle-Accurate `qPicoRv32` Execution of `BdmaFilterProg` (Unmapped `DECERR`, `<= std3`):**
Composes `qPicoRv32_reset_and_run_refines` directly with
`BdmaFilterProg.bdmaFilterProg_unmapped_decerr_isolated`. -/
theorem qPicoRv32_exec_bdmaFilterProg_unmapped (cid : CoreId) (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared0 : BioSharedState) (startupEnv : BioCoreEnv)
    (rstInp : PicoRv32In) (addr val : BitVec 32)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (ha0 : core0.regs.X10 = addr) (ha1 : core0.regs.X11 = val)
    (hal : isAligned .W32 addr = true)
    (hne0 : addr.extractLsb' 28 4 ≠ 0#4)
    (hneP : addr.extractLsb' 29 3 ≠ 0b010#3)
    (hneM : addr.extractLsb' 29 3 ≠ 0b011#3)
    (him : bdmaFilterImemLoaded (shared0.imems.get cid))
    (hnqr8 : NoQuantaRdAt cid shared0 8#32) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let coreRst := BioCoreState.reset core0
    let (core', shared') := bioCoreSteps cid coreRst shared0 [{}, {}]
    (∃ (counts : List Nat) (q' : PicoRv32State),
      counts.length = 2 ∧
      (∀ c ∈ counts, c ≥ 1) ∧
      runPicoCoreTrace cid qRst shared0 ((startupEnv, true) :: expandStepEnvs [{}, {}] counts) =
        (q', shared') ∧
      CoreBoundaryRel cid q' core' shared') ∧
    shared'.extMem = shared0.extMem ∧
    core'.regs.get .a2 = 0#32 ∧
    core'.pc = 8#32 ∧
    core'.trapped = false := by
  have hnqrPc0 : NoQuantaRdAt cid shared0 0#32 :=
    noQuantaRdAt_of_local_word cid shared0 0 _ (by omega) (him 0 (by decide))
      (by decide) (by decide)
  have hPre := bdmaFilter_traceStepPrecond cid (BioCoreState.reset core0) shared0 addr val
    him hnqr8 rfl rfl rfl ha0 ha1 hal hne0
  have hRef := qPicoRv32_reset_and_run_refines cid q0 core0 shared0 startupEnv rstInp [{}, {}]
    hregs0 hnqr0Dec hrst hnqrPc0 hPre
  let s0 := mkSingleCoreSys cid (BioCoreState.reset core0) shared0
  have hc0 : s0.cores.get cid = BioCoreState.reset core0 := mkSingleCoreSys_core_get cid _ _
  have hBdma := bdmaFilterProg_unmapped_decerr_isolated s0 cid addr val
    (vec4_replicate_get_top true cid) him
    (by rw [hc0]; rfl) (by rw [hc0]; rfl) (by rw [hc0]; rfl)
    (by rw [hc0]; exact ha0) (by rw [hc0]; exact ha1) hal hne0 hneP hneM
  have hEq := runTrace_two_coreSteps_eq_bioCoreSteps cid (BioCoreState.reset core0) shared0
  dsimp only at hRef hBdma hEq ⊢
  have hC : (bioCoreSteps cid (BioCoreState.reset core0) shared0 [{}, {}]).1 =
      (runTrace s0 [.coreStep cid, .coreStep cid]).cores.get cid := (congrArg Prod.fst hEq).symm
  have hS : (bioCoreSteps cid (BioCoreState.reset core0) shared0 [{}, {}]).2 =
      (runTrace s0 [.coreStep cid, .coreStep cid]).shared := (congrArg Prod.snd hEq).symm
  refine ⟨hRef, by rw [hS]; exact hBdma.2.1, by rw [hC]; exact hBdma.2.2.1,
    by rw [hC]; exact hBdma.2.2.2.1, by rw [hC]; exact hBdma.2.2.2.2.1⟩

/-- **Unified `qPicoRv32` `BdmaFilterProg` Execution Theorem (`qPicoRv32_exec_bdmaFilterProg`,
`<= std3`):** Single-entry bundle covering allowed writes, disallowed protected isolation +
E11 gutter redirection, and unmapped `DECERR` drops on fabricated `1,202`-FF `qPicoRv32`. -/
theorem qPicoRv32_exec_bdmaFilterProg (cid : CoreId) (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared0 : BioSharedState) (startupEnv : BioCoreEnv)
    (rstInp : PicoRv32In) (Protected : BitVec 30 → Prop) (addr val : BitVec 32)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (ha0 : core0.regs.X10 = addr) (ha1 : core0.regs.X11 = val)
    (hal : isAligned .W32 addr = true)
    (hne0 : addr.extractLsb' 28 4 ≠ 0#4)
    (him : bdmaFilterImemLoaded (shared0.imems.get cid))
    (hnqr8 : NoQuantaRdAt cid shared0 8#32) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let coreRst := BioCoreState.reset core0
    let (core', shared') := bioCoreSteps cid coreRst shared0 [{}, {}]
    (∃ (counts : List Nat) (q' : PicoRv32State),
      counts.length = 2 ∧ (∀ c ∈ counts, c ≥ 1) ∧
      runPicoCoreTrace cid qRst shared0 ((startupEnv, true) :: expandStepEnvs [{}, {}] counts) =
        (q', shared') ∧
      CoreBoundaryRel cid q' core' shared') ∧
    (∀ k : Fin 4, isBdmaWindowAddr addr →
      filterRangeMatches (shared0.filter.rangeAt k) (addr.extractLsb' 12 20) = true →
      shared'.extMem.readWord (addr.extractLsb' 2 30) = val ∧ core'.regs.get .a2 = val) ∧
    (isBdmaWindowAddr addr → shared0.filter.disableFilterMem = false →
      (∀ k : Fin 4,
        filterRangeMatches (shared0.filter.rangeAt k) (addr.extractLsb' 12 20) = false) →
      ¬ Protected ((bdmaGutterOf shared0.filter addr).extractLsb' 2 30) →
      (∀ w, Protected w → shared'.extMem.readWord w = shared0.extMem.readWord w) ∧
      shared'.extMem.readWord ((bdmaGutterOf shared0.filter addr).extractLsb' 2 30) = val) ∧
    (addr.extractLsb' 29 3 ≠ 0b010#3 → addr.extractLsb' 29 3 ≠ 0b011#3 →
      shared'.extMem = shared0.extMem ∧ core'.regs.get .a2 = 0#32) := by
  have hnqrPc0 : NoQuantaRdAt cid shared0 0#32 :=
    noQuantaRdAt_of_local_word cid shared0 0 _ (by omega) (him 0 (by decide))
      (by decide) (by decide)
  have hPre := bdmaFilter_traceStepPrecond cid (BioCoreState.reset core0) shared0 addr val
    him hnqr8 rfl rfl rfl ha0 ha1 hal hne0
  have hRef := qPicoRv32_reset_and_run_refines cid q0 core0 shared0 startupEnv rstInp [{}, {}]
    hregs0 hnqr0Dec hrst hnqrPc0 hPre
  refine ⟨hRef, ?_, ?_, ?_⟩
  · intro k hwin hm
    have h := qPicoRv32_exec_bdmaFilterProg_allowed cid q0 core0 shared0 startupEnv rstInp
      addr val k hregs0 hnqr0Dec hrst ha0 ha1 hal hwin hm him hnqr8
    exact ⟨h.2.1, h.2.2.2.1⟩
  · intro hwin hdis hdeny hgut
    have h := qPicoRv32_exec_bdmaFilterProg_disallowed cid q0 core0 shared0 startupEnv rstInp
      Protected addr val hregs0 hnqr0Dec hrst ha0 ha1 hal hwin hdis hdeny hgut him hnqr8
    exact ⟨h.2.1, h.2.2.2.1⟩
  · intro hneP hneM
    have h := qPicoRv32_exec_bdmaFilterProg_unmapped cid q0 core0 shared0 startupEnv rstInp
      addr val hregs0 hnqr0Dec hrst ha0 ha1 hal hne0 hneP hneM him hnqr8
    exact ⟨h.2.1, h.2.2.1⟩

/-! ## 4. Deliverable 2.3: Vertical Chain `Kraken.RISCV → BioMachine → qPicoRv32` -/

/-- **General `BioCoreSteps` → Fabricated `1,202`-FF `qPicoRv32` Lift
(`qPicoRv32_refines_bioCoreSteps_of_inv`, `<= std3`):**
Any `BioCoreSteps cid n` derivation (including those produced by
`KrakenBridge.bioCore_runs_of_kraken_eventually`!) whose states preserve an invariant `Inv`
implying `StepPrecond` executes cycle-accurately on fabricated `1,202`-FF `qPicoRv32` via
`runPicoCoreTrace` and re-establishes `CoreBoundaryRel`. -/
theorem qPicoRv32_refines_bioCoreSteps_of_inv
    (cid : CoreId) (Inv : BioCoreState → BioSharedState → Prop)
    (hPre : ∀ c sh env, Inv c sh → StepPrecond cid c sh env)
    (hStep : ∀ c sh env c' sh', Inv c sh →
      stepCore cid c sh env = (c', sh', .stepped) → Inv c' sh')
    {n : Nat} {core0 core' : BioCoreState} {shared0 shared' : BioSharedState}
    (hSteps : BioCoreSteps cid n core0 shared0 core' shared')
    (hInv0 : Inv core0 shared0)
    {q0 : PicoRv32State} (hRel0 : CoreBoundaryRel cid q0 core0 shared0) :
    ∃ (envs : List BioCoreEnv) (counts : List Nat) (q' : PicoRv32State),
      envs.length = n ∧
      counts.length = n ∧
      (∀ c ∈ counts, c ≥ 1) ∧
      bioCoreSteps cid core0 shared0 envs = (core', shared') ∧
      runPicoCoreTrace cid q0 shared0 (expandStepEnvs envs counts) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  revert hInv0 hRel0
  induction hSteps generalizing q0 with
  | zero c sh =>
    intro _ hRel0
    exact ⟨[], [], q0, rfl, rfl, (fun _ h => nomatch h), rfl, rfl, hRel0⟩
  | step env hst hrest ih =>
    intro hInv0 hRel0
    have hPre1 := hPre _ _ env hInv0
    have hStepRef := qPicoRv32_refines_stepCore cid q0 _ _ env hRel0 hPre1
    rw [hst] at hStepRef
    obtain ⟨k1, hk1, q1, hrun1, hrel1⟩ := hStepRef
    obtain ⟨envsR, countsR, q', hlenE, hlenC, hposC, hbioR, hrunR, hrelR⟩ :=
      ih (hStep _ _ env _ _ hInv0 hst) hrel1
    refine ⟨env :: envsR, k1 :: countsR, q', by simp [hlenE], by simp [hlenC], ?_, ?_, ?_, hrelR⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact hk1
      · exact hposC c hmem
    · simp only [bioCoreSteps, hst]; exact hbioR
    · dsimp only [expandStepEnvs]
      rw [runPicoCoreTrace_append, runPicoCoreTrace_replicate, hrun1]
      exact hrunR

private theorem stepCoreCleanOp_mul_add_core0 (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (op : Operation) (rd rs1 rs2 : Reg)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (h1 : rs1.toNat < 16) (h2 : rs2.toNat < 16)
    (hop : op = .MUL rd rs1 rs2 ∨ op = .ADD rd rs1 rs2) :
    let res := stepCoreCleanOp 0 c sh env op 4
    res.1.trapped = c.trapped ∧
    res.1.pendingWb = c.pendingWb ∧
    res.1.pc = ((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32 ∧
    res.2.1 = sh := by
  have hm1 : fifoMaskOfReg rs1 = 0#4 := by cases rs1 <;> first | rfl | exact absurd h1 (by decide)
  have hm2 : fifoMaskOfReg rs2 = 0#4 := by cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have he1 : (some rs1 == some .x30) = false := by
    cases rs1 <;> first | rfl | exact absurd h1 (by decide)
  have he2 : (some rs2 == some .x30) = false := by
    cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock sh env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite c sh rd w = ({ c with regs := c.regs.set rd w }, sh) :=
    fun w => by cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hpcEq :
      (Int64.ofBitVec ((((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth
        32 &&& ~~~1#32 = ((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  have hchk : ∀ op : Operation, opSrcRegs op = (some rs1, some rs2) → opArchRd op = some rd →
      (op = .MUL rd rs1 rs2 ∨ op = .ADD rd rs1 rs2) →
      let res := stepCoreCleanOp 0 c sh env op 4
      res.1.trapped = c.trapped ∧ res.1.pendingWb = c.pendingWb ∧
      res.1.pc = ((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32 ∧ res.2.1 = sh := by
    intro op hsrc hord hop'
    have hrb : checkArchReadBlock c sh op = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      rw [hsrc]; simp only [hm1, hm2, he1, he2]; rfl
    have ham : archFifoRdMask op = 0#4 := by
      unfold archFifoRdMask; rw [hsrc]; dsimp only; rw [hm1, hm2]; rfl
    unfold stepCoreCleanOp
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl, hord]
    rcases hop' with rfl | rfl <;> (
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects]
      simp only [Option.map_some, hcw, hdw, hpcEq, and_self])
  rcases hop with rfl | rfl
  · exact hchk _ rfl (by dsimp only [opArchRd, bioDestReg]; simp [hrdne]) (Or.inl rfl)
  · exact hchk _ rfl (by dsimp only [opArchRd, bioDestReg]; simp [hrdne]) (Or.inr rfl)

private def FifoCore0LoopInv (c : BioCoreState) (sh : BioSharedState) : Prop :=
  c.trapped = false ∧
  c.pendingWb = none ∧
  fifoPipeCore0ImemLoaded (sh.imems.get 0) ∧
  NoQuantaRdAt 0 sh 20#32 ∧
  (c.pc = 0#32 ∨ c.pc = 4#32 ∨ c.pc = 8#32 ∨ c.pc = 12#32 ∨ c.pc = 16#32)

private theorem fifoCore0LoopInv_pre (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (hInv : FifoCore0LoopInv c sh) :
    StepPrecond 0 c sh env := by
  rcases hInv with ⟨hnt, hnp, him, hnqr20, hpc⟩
  rcases hpc with h0 | h4 | h8 | h12 | h16
  · have hdec : bioDecode ((fifoPipeCore0Words[0]'(by decide)).extractLsb' 0 16)
        (fifoPipeCore0Words[0]'(by decide)) =
        some ⟨⟨.ADDI .a0 .x16 (.int64 0)⟩, 4, .x16, .x0, true, false, some .a0⟩ := rfl
    exact stepPrecond_of_nonStore_local_word 0 c sh env 0 _ _ (by omega) hnt hnp h0
      (him 0 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word 0 sh 1 _ (by omega) (him 1 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) rfl
  · have hdec : bioDecode ((fifoPipeCore0Words[1]'(by decide)).extractLsb' 0 16)
        (fifoPipeCore0Words[1]'(by decide)) =
        some ⟨⟨.MUL .a3 .a1 .a0⟩, 4, .a1, .a0, true, true, some .a3⟩ := rfl
    exact stepPrecond_of_nonStore_local_word 0 c sh env 1 _ _ (by omega) hnt hnp h4
      (him 1 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word 0 sh 2 _ (by omega) (him 2 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) rfl
  · have hdec : bioDecode ((fifoPipeCore0Words[2]'(by decide)).extractLsb' 0 16)
        (fifoPipeCore0Words[2]'(by decide)) =
        some ⟨⟨.ADD .a3 .a3 .a2⟩, 4, .a3, .a2, true, true, some .a3⟩ := rfl
    exact stepPrecond_of_nonStore_local_word 0 c sh env 2 _ _ (by omega) hnt hnp h8
      (him 2 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word 0 sh 3 _ (by omega) (him 3 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) rfl
  · have hdec : bioDecode ((fifoPipeCore0Words[3]'(by decide)).extractLsb' 0 16)
        (fifoPipeCore0Words[3]'(by decide)) =
        some ⟨⟨.ADDI .x17 .a3 (.int64 0)⟩, 4, .a3, .x0, true, false, some .x17⟩ := rfl
    exact stepPrecond_of_nonStore_local_word 0 c sh env 3 _ _ (by omega) hnt hnp h12
      (him 3 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word 0 sh 4 _ (by omega) (him 4 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) rfl
  · have hdec : bioDecode ((fifoPipeCore0Words[4]'(by decide)).extractLsb' 0 16)
        (fifoPipeCore0Words[4]'(by decide)) =
        some ⟨⟨.JAL .x0 (.int64 (-16))⟩, 4, .x31, .x17, false, false, none⟩ := rfl
    exact stepPrecond_of_nonStore_local_word 0 c sh env 4 _ _ (by omega) hnt hnp h16
      (him 4 (by decide)) hdec rfl hnqr20 (fun k _ _ _ h => by cases k <;> cases h) rfl

private theorem fifoCore0LoopInv_step (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (c' : BioCoreState) (sh' : BioSharedState)
    (hInv : FifoCore0LoopInv c sh) (hst : stepCore 0 c sh env = (c', sh', .stepped)) :
    FifoCore0LoopInv c' sh' := by
  rcases hInv with ⟨hnt, hnp, him, hnqr20, hpc⟩
  have hKeepNqr : ∀ sh1 : BioSharedState,
      sh1.imems = sh.imems → sh1.filter = sh.filter → sh1.extMem = sh.extMem →
      NoQuantaRdAt 0 sh1 20#32 := by
    intro sh1 hi hf he
    unfold NoQuantaRdAt picoLatchedWord bioFetchHalf bioFetchWord32 bioReadHalf bioReadWord32
      at hnqr20 ⊢
    rw [hi, hf, he]; exact hnqr20
  rcases hpc with h0 | h4 | h8 | h12 | h16
  · have hcl := stepCore_eq_clean_of_word 0 c sh env 0 _
      ⟨⟨.ADDI .a0 .x16 (.int64 0)⟩, 4, .x16, .x0, true, false, some .a0⟩
      (by omega) hnt hnp h0 (him 0 (by decide)) rfl rfl
    rw [hcl] at hst
    cases hr : (sh.fifos.get 0).readable
    · have hemp : stepCoreCleanOp 0 c sh env (.ADDI .a0 .x16 (.int64 0)) 4 = _ :=
        stepCoreCleanOp_mv_popFifo_empty 0 c sh env 0 .a0 4 hr
      rw [hemp] at hst; cases hst
    · have hok : stepCoreCleanOp 0 c sh env (.ADDI .a0 .x16 (.int64 0)) 4 = _ :=
        stepCoreCleanOp_mv_popFifo_ok 0 c sh env 0 .a0 4 (by decide) (by decide) hr
      rw [hok] at hst
      injection hst with hc' hrest; injection hrest with hsh' _
      subst hc'; subst hsh'
      refine ⟨hnt, hnp, him, hKeepNqr _ rfl rfl rfl, Or.inr (Or.inl (by simp [h0]))⟩
  · have hcl := stepCore_eq_clean_of_word 0 c sh env 1 _
      ⟨⟨.MUL .a3 .a1 .a0⟩, 4, .a1, .a0, true, true, some .a3⟩
      (by omega) hnt hnp h4 (him 1 (by decide)) rfl rfl
    have hm := stepCoreCleanOp_mul_add_core0 c sh env (.MUL .a3 .a1 .a0) .a3 .a1 .a0
      (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
    rw [hcl] at hst
    have hEq1 : (stepCoreCleanOp 0 c sh env (.MUL .a3 .a1 .a0) 4).1 = c' :=
      congrArg Prod.fst hst
    have hEq2 : (stepCoreCleanOp 0 c sh env (.MUL .a3 .a1 .a0) 4).2.1 = sh' :=
      congrArg (fun x => x.2.1) hst
    rw [← hEq1, ← hEq2]
    refine ⟨hm.1.trans hnt, hm.2.1.trans hnp, by rw [hm.2.2.2]; exact him,
      by rw [hm.2.2.2]; exact hnqr20,
      Or.inr (Or.inr (Or.inl (by rw [hm.2.2.1, h4]; rfl)))⟩
  · have hcl := stepCore_eq_clean_of_word 0 c sh env 2 _
      ⟨⟨.ADD .a3 .a3 .a2⟩, 4, .a3, .a2, true, true, some .a3⟩
      (by omega) hnt hnp h8 (him 2 (by decide)) rfl rfl
    have hm := stepCoreCleanOp_mul_add_core0 c sh env (.ADD .a3 .a3 .a2) .a3 .a3 .a2
      (by decide) (by decide) (by decide) (by decide) (Or.inr rfl)
    rw [hcl] at hst
    have hEq1 : (stepCoreCleanOp 0 c sh env (.ADD .a3 .a3 .a2) 4).1 = c' :=
      congrArg Prod.fst hst
    have hEq2 : (stepCoreCleanOp 0 c sh env (.ADD .a3 .a3 .a2) 4).2.1 = sh' :=
      congrArg (fun x => x.2.1) hst
    rw [← hEq1, ← hEq2]
    refine ⟨hm.1.trans hnt, hm.2.1.trans hnp, by rw [hm.2.2.2]; exact him,
      by rw [hm.2.2.2]; exact hnqr20,
      Or.inr (Or.inr (Or.inr (Or.inl (by rw [hm.2.2.1, h8]; rfl))))⟩
  · have hcl := stepCore_eq_clean_of_word 0 c sh env 3 _
      ⟨⟨.ADDI .x17 .a3 (.int64 0)⟩, 4, .a3, .x0, true, false, some .x17⟩
      (by omega) hnt hnp h12 (him 3 (by decide)) rfl rfl
    rw [hcl] at hst
    cases hw : (sh.fifos.get 1).writable
    · have hfl : stepCoreCleanOp 0 c sh env (.ADDI .x17 .a3 (.int64 0)) 4 = _ :=
        stepCoreCleanOp_mv_pushFifo_full 0 c sh env 1 .a3 4 (by decide) hw
      rw [hfl] at hst; cases hst
    · have hok : stepCoreCleanOp 0 c sh env (.ADDI .x17 .a3 (.int64 0)) 4 = _ :=
        stepCoreCleanOp_mv_pushFifo_ok 0 c sh env 1 .a3 4 (by decide) hw
      rw [hok] at hst
      injection hst with hc' hrest; injection hrest with hsh' _
      subst hc'; subst hsh'
      refine ⟨hnt, hnp, him, hKeepNqr _ rfl rfl rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (by simp [h12]))))⟩
  · have hcl := stepCore_eq_clean_of_word 0 c sh env 4 _
      ⟨⟨.JAL .x0 (.int64 (-16))⟩, 4, .x31, .x17, false, false, none⟩
      (by omega) hnt hnp h16 (him 4 (by decide)) rfl rfl
    rw [hcl, stepCoreCleanOp_jal_x0 0 c sh env (-16) 4] at hst
    injection hst with hc' hrest; injection hrest with hsh' _
    subst hc'; subst hsh'
    refine ⟨hnt, hnp, him, hnqr20, Or.inl (by simp [h16])⟩

/-- **Full Vertical Chain `Kraken.RISCV → BioMachine → qPicoRv32 (1,202 FF)`
(`qPicoRv32_exec_fifoCore0Kernel`, `<= std3`):**
Composes `FifoPipelineProg.fifoPipeCore0_compute_via_kraken` (lifting `Kraken.RISCV.Eventually
(byteStep1 .rv32imc ...)` into `BioCoreSteps`) directly with `qPicoRv32_refines_bioCoreSteps_of_inv`
on fabricated `1,202`-FF `qPicoRv32`, proving that Core 0's `Zmmul` (`MUL`+`ADD`) affine kernel
computes `a3 = a * x + b` on the cycle-accurate Quartz hardware model while framing all BIO
device state! -/
theorem qPicoRv32_exec_fifoCore0Kernel (x a b : BitVec 32)
    (q0 : PicoRv32State) (core0 : BioCoreState) (shared0 : BioSharedState)
    (hRel0 : CoreBoundaryRel 0 q0 core0 shared0)
    (hnt : core0.trapped = false) (hnp : core0.pendingWb = none) (hpc : core0.pc = 4#32)
    (hx : core0.regs.X10 = x) (ha : core0.regs.X11 = a) (hb : core0.regs.X12 = b)
    (him : fifoPipeCore0ImemLoaded (shared0.imems.get 0))
    (hnqr20 : NoQuantaRdAt 0 shared0 20#32) :
    ∃ (n : Nat) (envs : List BioCoreEnv) (counts : List Nat)
      (q' : PicoRv32State) (core' : BioCoreState) (shared' : BioSharedState),
      BioCoreSteps 0 n core0 shared0 core' shared' ∧
      envs.length = n ∧
      counts.length = n ∧
      (∀ c ∈ counts, c ≥ 1) ∧
      runPicoCoreTrace 0 q0 shared0 (expandStepEnvs envs counts) = (q', shared') ∧
      CoreBoundaryRel 0 q' core' shared' ∧
      core' = { core0 with pc := 12#32, regs := core0.regs.set .a3 (a * x + b) } ∧
      core'.regs.get .a3 = a * x + b ∧
      shared'.fifos = shared0.fifos ∧
      shared'.gpio = shared0.gpio ∧
      shared'.eventBits = shared0.eventBits ∧
      shared'.fifoEvents = shared0.fifoEvents ∧
      shared'.filter = shared0.filter ∧
      shared'.irqCfg = shared0.irqCfg := by
  obtain ⟨n, core', shared', hSteps, hCore', hFif, hGpio, hEv, hFev, hFlt, hIrq, _⟩ :=
    fifoPipeCore0_compute_via_kraken x a b core0 shared0 hnt hnp hpc hx ha hb him
  have hInv0 : FifoCore0LoopInv core0 shared0 := ⟨hnt, hnp, him, hnqr20, Or.inr (Or.inl hpc)⟩
  obtain ⟨envs, counts, q', hlenE, hlenC, hposC, _, hrun, hrel'⟩ :=
    qPicoRv32_refines_bioCoreSteps_of_inv 0 FifoCore0LoopInv fifoCore0LoopInv_pre
      fifoCore0LoopInv_step hSteps hInv0 hRel0
  have ha3 : core'.regs.get .a3 = a * x + b := by
    rw [hCore']; exact BioRegs.get_set_same (r := .a3) _ (by decide) (by decide) _
  exact ⟨n, envs, counts, q', core', shared', hSteps, hlenE, hlenC, hposC, hrun, hrel',
    hCore', ha3, hFif, hGpio, hEv, hFev, hFlt, hIrq⟩

/-- **From-Reset Full Core 0 Iteration (`qPicoRv32_exec_fifoCore0_from_reset`, `<= std3`):**
Starting directly from hardware reset (`resetn = 0#1`) on fabricated `1,202`-FF `qPicoRv32` with
`a1 = a`, `a2 = b`, readable FIFO 0 holding head `x`, and writable FIFO 1, executes
`mv a0, x16` → `Kraken.RISCV` `mul`+`add` → `mv x17, a3` → `j loop0`, pushing `a * x + b` into
FIFO 1 and returning to `pc = 0#32`! -/
theorem qPicoRv32_exec_fifoCore0_from_reset (x a b : BitVec 32)
    (q0 : PicoRv32State) (core0 : BioCoreState) (shared0 : BioSharedState)
    (startupEnv : BioCoreEnv) (rstInp : PicoRv32In)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (ha : core0.regs.X11 = a) (hb : core0.regs.X12 = b)
    (him : fifoPipeCore0ImemLoaded (shared0.imems.get 0))
    (hnqr20 : NoQuantaRdAt 0 shared0 20#32)
    (hF0Rd : (shared0.fifos.get 0).readable = true)
    (hF0Head : (shared0.fifos.get 0).pop.1 = x)
    (hF1Wr : (shared0.fifos.get 1).writable = true) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (trace : List (BioCoreEnv × Bool)) (qFinal : PicoRv32State)
      (coreFinal : BioCoreState) (sharedFinal : BioSharedState),
      runPicoCoreTrace 0 qRst shared0 ((startupEnv, true) :: trace) = (qFinal, sharedFinal) ∧
      CoreBoundaryRel 0 qFinal coreFinal sharedFinal ∧
      coreFinal.pc = 0#32 ∧
      coreFinal.regs.get .a3 = a * x + b ∧
      sharedFinal.fifos.get 0 = (shared0.fifos.get 0).pop.2 ∧
      sharedFinal.fifos.get 1 = (shared0.fifos.get 1).push (a * x + b) := by
  have hnqrPc0 : NoQuantaRdAt 0 shared0 0#32 :=
    noQuantaRdAt_of_local_word 0 shared0 0 _ (by omega) (him 0 (by decide))
      (by decide) (by decide)
  obtain ⟨qPost, hPost, hRelPost⟩ := qPicoRv32_reset_establishes_rel 0 q0 core0 shared0 startupEnv
    rstInp hregs0 hnqr0Dec hrst hnqrPc0
  let cRst := BioCoreState.reset core0
  have hInv0 : FifoCore0LoopInv cRst shared0 := ⟨rfl, rfl, him, hnqr20, Or.inl rfl⟩
  -- Step 1: `mv a0, x16` (pop `x` from FIFO 0)
  have hSt0 : stepCore 0 cRst shared0 {} =
      ({ cRst with pc := 4#32, regs := cRst.regs.set .a0 x },
       { shared0 with fifos := shared0.fifos.set 0 (shared0.fifos.get 0).pop.2 }, .stepped) := by
    rw [stepCore_eq_clean_of_word 0 cRst shared0 {} 0 _
      ⟨⟨.ADDI .a0 .x16 (.int64 0)⟩, 4, .x16, .x0, true, false, some .a0⟩
      (by omega) rfl rfl rfl (him 0 (by decide)) rfl rfl]
    have hok : stepCoreCleanOp 0 cRst shared0 {} (.ADDI .a0 .x16 (.int64 0)) 4 = _ :=
      stepCoreCleanOp_mv_popFifo_ok 0 cRst shared0 {} 0 .a0 4 (by decide) (by decide) hF0Rd
    rw [hok]
    cases hEnt : (shared0.fifos.get 0).entries with
    | nil => simp [BioFifo.readable, hEnt] at hF0Rd
    | cons hd tl =>
      simp only [BioFifo.pop, hEnt] at hF0Head ⊢
      subst hF0Head
      simp only [cRst, BioCoreState.reset]; rfl
  have hRef0 :=
    qPicoRv32_refines_stepCore 0 qPost cRst shared0 {} hRelPost (fifoCore0LoopInv_pre _ _ _ hInv0)
  rw [hSt0] at hRef0
  obtain ⟨k0, _, q1, hRun0, hRel1⟩ := hRef0
  let c1 := { cRst with pc := 4#32, regs := cRst.regs.set .a0 x }
  let sh1 := { shared0 with fifos := shared0.fifos.set 0 (shared0.fifos.get 0).pop.2 }
  -- Steps 2..3: `Kraken.RISCV` `MUL`+`ADD` via `qPicoRv32_exec_fifoCore0Kernel`!
  have hnqr20_1 : NoQuantaRdAt 0 sh1 20#32 := by
    unfold NoQuantaRdAt picoLatchedWord bioFetchHalf bioFetchWord32 bioReadHalf bioReadWord32
      at hnqr20 ⊢
    exact hnqr20
  have hStepPresInv : ∀ {m : Nat} {ca cb : BioCoreState} {sha shb : BioSharedState},
      BioCoreSteps 0 m ca sha cb shb → FifoCore0LoopInv ca sha → FifoCore0LoopInv cb shb := by
    intro m ca cb sha shb hs hi
    induction hs with
    | zero _ _ => exact hi
    | step env h1 _ ih => exact ih (fifoCore0LoopInv_step _ _ env _ _ hi h1)
  obtain ⟨_, envsK', countsK', q2', c2', sh2', hStepsK', _, _, _, hRunK', hRel2', hC2', hA3',
    hFif2', _, _, _, _, _⟩ :=
    qPicoRv32_exec_fifoCore0Kernel x a b q1 c1 sh1 hRel1 rfl rfl rfl
      (by dsimp only [c1]; exact BioRegs.get_set_same (r := .a0) _ (by decide) (by decide) _)
      (by dsimp only [c1]; change (cRst.regs.set .a0 x).get .a1 = a
          rw [BioRegs.get_set_of_ne _ (by decide)]; exact ha)
      (by dsimp only [c1]; change (cRst.regs.set .a0 x).get .a2 = b
          rw [BioRegs.get_set_of_ne _ (by decide)]; exact hb)
      him hnqr20_1
  have hInv2' : FifoCore0LoopInv c2' sh2' :=
    hStepPresInv hStepsK' (fifoCore0LoopInv_step cRst shared0 {} c1 sh1 hInv0 hSt0)
  have hF1Wr2' : (sh2'.fifos.get 1).writable = true := by
    rw [hFif2']; dsimp only [sh1]; rw [Vec4.get_set_of_ne _ (by decide)]; exact hF1Wr
  have hSt3 : stepCore 0 c2' sh2' {} =
      ({ c2' with pc := 16#32 },
       { sh2' with fifos := sh2'.fifos.set 1 ((sh2'.fifos.get 1).push (a * x + b)) },
       .stepped) := by
    rw [stepCore_eq_clean_of_word 0 c2' sh2' {} 3 _
      ⟨⟨.ADDI .x17 .a3 (.int64 0)⟩, 4, .a3, .x0, true, false, some .x17⟩
      (by omega) hInv2'.1 hInv2'.2.1 (by rw [hC2']) (hInv2'.2.2.1 3 (by decide)) rfl rfl]
    have hok : stepCoreCleanOp 0 c2' sh2' {} (.ADDI .x17 .a3 (.int64 0)) 4 = _ :=
      stepCoreCleanOp_mv_pushFifo_ok 0 c2' sh2' {} 1 .a3 4 (by decide) hF1Wr2'
    rw [hok]
    have hpc12 : c2'.pc = 12#32 := by rw [hC2']
    have hx13 : c2'.regs.get .a3 = a * x + b := hA3'
    simp only [hpc12, hx13]; rfl
  have hRef3 :=
    qPicoRv32_refines_stepCore 0 q2' c2' sh2' {} hRel2' (fifoCore0LoopInv_pre _ _ _ hInv2')
  rw [hSt3] at hRef3
  obtain ⟨k3, _, q3, hRun3, hRel3⟩ := hRef3
  let c3 := { c2' with pc := 16#32 }
  let sh3 := { sh2' with fifos := sh2'.fifos.set 1 ((sh2'.fifos.get 1).push (a * x + b)) }
  have hInv3 : FifoCore0LoopInv c3 sh3 := fifoCore0LoopInv_step c2' sh2' {} c3 sh3 hInv2' hSt3
  -- Step 5: `j loop0` (`pc := 0#32`)
  have hSt4 : stepCore 0 c3 sh3 {} = ({ c3 with pc := 0#32 }, sh3, .stepped) := by
    rw [stepCore_eq_clean_of_word 0 c3 sh3 {} 4 _
      ⟨⟨.JAL .x0 (.int64 (-16))⟩, 4, .x31, .x17, false, false, none⟩
      (by omega) hInv3.1 hInv3.2.1 rfl (hInv3.2.2.1 4 (by decide)) rfl rfl]
    rw [stepCoreCleanOp_jal_x0 0 c3 sh3 {} (-16) 4]
    simp only [c3]; rfl
  have hRef4 :=
    qPicoRv32_refines_stepCore 0 q3 c3 sh3 {} hRel3 (fifoCore0LoopInv_pre _ _ _ hInv3)
  rw [hSt4] at hRef4
  obtain ⟨k4, _, q4, hRun4, hRel4⟩ := hRef4
  let fullTr : List (BioCoreEnv × Bool) :=
    List.replicate k0 (({} : BioCoreEnv), true) ++ expandStepEnvs envsK' countsK' ++
      List.replicate k3 (({} : BioCoreEnv), true) ++ List.replicate k4 (({} : BioCoreEnv), true)
  refine ⟨fullTr, q4, { c3 with pc := 0#32 }, sh3, ?_, hRel4, rfl, hA3', ?_, ?_⟩
  · dsimp only [fullTr]
    change runPicoCoreTrace 0 _ shared0 ((startupEnv, true) :: _) = (q4, sh3)
    dsimp only [runPicoCoreTrace]
    rw [hPost, runPicoCoreTrace_append, runPicoCoreTrace_append, runPicoCoreTrace_append,
      runPicoCoreTrace_replicate, hRun0]
    dsimp only
    rw [hRunK']
    dsimp only
    rw [runPicoCoreTrace_replicate, runPicoCoreTrace_replicate, hRun3]
    dsimp only
    exact hRun4
  · change (sh2'.fifos.set 1 ((sh2'.fifos.get 1).push (a * x + b))).get 0 = _
    rw [Vec4.get_set_of_ne _ (by decide), hFif2']
    dsimp only [sh1]; exact Vec4.get_set_same _ _ _
  · change (sh2'.fifos.set 1 ((sh2'.fifos.get 1).push (a * x + b))).get 1 = _
    rw [Vec4.get_set_same, hFif2']
    dsimp only [sh1]; rw [Vec4.get_set_of_ne shared0.fifos (by decide)]

/-! ## 5. Constructive Non-Vacuity Witness for L5 → L3 Hardware Refinement (`<= std3`) -/

/-- Pre-reset `PicoRv32State` with `x10 = a0`, `x11 = a1`, `x12 = a2` initialized for witnesses
(hardware storage order in `PicoRegsBio` is `regs[15 - i]` for `x1..x15`). -/
@[expose] def mkWitnessQ0Regs (a0 a1 a2 : BitVec 32) : PicoRv32State :=
  let v : QVec (BitVec 32) 15 :=
    QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32
      (QVec.cons a2 (QVec.cons a1 (QVec.cons a0
        (QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32
          (QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32 .nil))))))))))))))
  { witnessQ0 with cpuregs := { witnessQ0.cpuregs with regs := v } }

/-- Matching pre-reset architectural `BioCoreState` for `mkWitnessQ0Regs a0 a1 a2`. -/
@[expose] def mkWitnessCore0Regs (a0 a1 a2 : BitVec 32) : BioCoreState :=
  { regs := { ({} : BioRegs) with X2 := 0#32, X10 := a0, X11 := a1, X12 := a2 } }

private theorem absBioRegs_mkWitnessQ0Regs (a0 a1 a2 : BitVec 32) :
    absBioRegs (mkWitnessQ0Regs a0 a1 a2).cpuregs.regs = (mkWitnessCore0Regs a0 a1 a2).regs := by
  dsimp only [mkWitnessQ0Regs, mkWitnessCore0Regs, absBioRegs, readReg, regStorageIdx]
  rfl

private theorem fetchNoQuantaRd_mkWitnessQ0Regs (a0 a1 a2 : BitVec 32) :
    FetchNoQuantaRd (mkWitnessQ0Regs a0 a1 a2).core.dec :=
  ⟨by change (0#5 : BitVec 5) ≠ 20#5; decide, by change (0#5 : BitVec 5) ≠ 20#5; decide⟩

private theorem gpioWitnessImem_word7 :
    (({} : Imem).loadWords 0#10 gpioPulseWords).readWord 7#10 = 0#32 := rfl

private theorem bdmaWitnessImem_word2 :
    (({} : Imem).loadWords 0#10 bdmaFilterWords).readWord 2#10 = 0#32 := rfl

private theorem fifoWitnessImem_word5 :
    (({} : Imem).loadWords 0#10 fifoPipeCore0Words).readWord 5#10 = 0#32 := rfl

private theorem witness_gpio_abstract (q0 : PicoRv32State) (c0 : BioCoreState)
    (sh0 : BioSharedState) (hregs : absBioRegs q0.cpuregs.regs = c0.regs)
    (hnqr : FetchNoQuantaRd q0.core.dec) (ha0 : c0.regs.X10 = 0x5#32)
    (him : gpioPulseImemLoaded (sh0.imems.get 0)) (hnqr28 : NoQuantaRdAt 0 sh0 28#32)
    (hout : sh0.gpio.out = 0xF0#32) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ witnessRstInp.toQ).1
    ∃ (cnt0 cnt1 : List Nat) (qA qB : PicoRv32State) (shA shB : BioSharedState),
      runPicoCoreTrace 0 qRst sh0 ((({} : BioCoreEnv), true) ::
        expandStepEnvs (gpioPulseCoreEnvs 1) cnt0) = (qA, shA) ∧
      runPicoCoreTrace 0 qRst sh0 ((({} : BioCoreEnv), true) ::
        expandStepEnvs (gpioPulseCoreEnvs 2) cnt1) = (qB, shB) ∧
      shA.gpio.out = 0xF5#32 ∧ shB.gpio.out = 0xF0#32 := by
  have hExec := qPicoRv32_exec_gpioPulseProg 0 q0 c0 sh0 {} witnessRstInp 0x5#32 2
    hregs hnqr rfl ha0 him hnqr28
  obtain ⟨cnt0, qA, _, _, hRun0, _, hOut0, _, _⟩ := hExec.2.1 0 (by omega)
  obtain ⟨cnt1, qB, _, _, hRun1, _, hOut1, _, _⟩ := hExec.2.1 1 (by omega)
  exact ⟨cnt0, cnt1, qA, qB, _, _, hRun0, hRun1,
    by rw [hOut0, hout]; decide, by rw [hOut1, hout]; decide⟩

private theorem witness_bdma_abstract (q0 : PicoRv32State) (c0 : BioCoreState)
    (sh0 : BioSharedState) (hregs : absBioRegs q0.cpuregs.regs = c0.regs)
    (hnqr : FetchNoQuantaRd q0.core.dec)
    (ha0 : c0.regs.X10 = 0x6002_0000#32) (ha1 : c0.regs.X11 = 0xDEAD_BEEF#32)
    (him : bdmaFilterImemLoaded (sh0.imems.get 0)) (hnqr8 : NoQuantaRdAt 0 sh0 8#32)
    (hflt : sh0.filter = bdmaWitnessFilter)
    (hprot : sh0.extMem.readWord ((0x6002_0000#32).extractLsb' 2 30) = 0x5555_AAAA#32) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ witnessRstInp.toQ).1
    ∃ (cnt : List Nat) (qF : PicoRv32State) (shF : BioSharedState),
      runPicoCoreTrace 0 qRst sh0 ((({} : BioCoreEnv), true) :: expandStepEnvs [{}, {}] cnt) =
        (qF, shF) ∧
      shF.extMem.readWord ((0x6002_0000#32).extractLsb' 2 30) = 0x5555_AAAA#32 ∧
      shF.extMem.readWord ((0x6000_0F00#32).extractLsb' 2 30) = 0xDEAD_BEEF#32 := by
  have hExec := qPicoRv32_exec_bdmaFilterProg_disallowed 0 q0 c0 sh0 {} witnessRstInp
    (fun w => w = (0x6002_0000#32).extractLsb' 2 30) 0x6002_0000#32 0xDEAD_BEEF#32
    hregs hnqr rfl ha0 ha1 (by decide) (Or.inl (by decide)) (by rw [hflt]; rfl)
    (fun k => by
      rw [hflt]; rcases k with ⟨nk, hk⟩; match nk, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl)
    (by rw [hflt]; decide) him hnqr8
  obtain ⟨cnt, qF, _, _, hRun, _⟩ := hExec.1
  have hGut : bdmaGutterOf sh0.filter 0x6002_0000#32 = 0x6000_0F00#32 := by rw [hflt]; rfl
  refine ⟨cnt, qF, _, hRun, (hExec.2.1 _ rfl).trans hprot, ?_⟩
  have hW := hExec.2.2.2.1
  dsimp only at hW
  rw [hGut] at hW
  exact hW

private theorem witness_fifo_abstract (q0 : PicoRv32State) (c0 : BioCoreState)
    (sh0 : BioSharedState) (hregs : absBioRegs q0.cpuregs.regs = c0.regs)
    (hnqr : FetchNoQuantaRd q0.core.dec)
    (ha : c0.regs.X11 = 6#32) (hb : c0.regs.X12 = 5#32)
    (him : fifoPipeCore0ImemLoaded (sh0.imems.get 0)) (hnqr20 : NoQuantaRdAt 0 sh0 20#32)
    (hf0r : (sh0.fifos.get 0).readable = true) (hf0h : (sh0.fifos.get 0).pop.1 = 7#32)
    (hf1e : sh0.fifos.get 1 = {}) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ witnessRstInp.toQ).1
    ∃ (tr : List (BioCoreEnv × Bool)) (qF : PicoRv32State) (shF : BioSharedState),
      runPicoCoreTrace 0 qRst sh0 ((({} : BioCoreEnv), true) :: tr) = (qF, shF) ∧
      (shF.fifos.get 1).pop.1 = 47#32 := by
  obtain ⟨tr, qF, _, shF, hRun, _, _, _, _, hF1⟩ :=
    qPicoRv32_exec_fifoCore0_from_reset 7#32 6#32 5#32 q0 c0 sh0 {} witnessRstInp
      hregs hnqr rfl ha hb him hnqr20 hf0r hf0h (by rw [hf1e]; rfl)
  exact ⟨tr, qF, shF, hRun, by rw [hF1, hf1e]; decide⟩

/-- **Non-Vacuity Witness for L5 → L3 Hardware Refinement (`qPicoRv32_l5_programs_nonvacuous`,
`<= std3`):** Constructively witnesses ALL three verified BIO firmware programs running from
hardware reset (`resetn = 0#1`) on fabricated `1,202`-FF `qPicoRv32`:
1. `GpioPulseProg`: `mask = 0x5`, background `0xF0`, `n = 2` quanta → `0xF5` then `0xF0`.
2. `BdmaFilterProg`: disallowed write to `0x6002_0000` with `disableFilterMem = false` preserves
   protected word and redirects `0xDEAD_BEEF` to `memGutter = 0x6000_0F00`.
3. `FifoPipelineProg`: Core 0 full iteration from reset (`x = 7, a = 6, b = 5`) computes
   `a3 = 6 * 7 + 5 = 47` via `Kraken.RISCV → BioMachine → qPicoRv32` and pushes `47#32` to
   FIFO 1. -/
theorem qPicoRv32_l5_programs_nonvacuous :
    -- 1. `GpioPulseProg` on `qPicoRv32` from reset
    (let q0 := mkWitnessQ0Regs 0x5#32 0#32 0#32
     let sh0 : BioSharedState :=
       { ({} : BioSharedState) with
         imems := ({} : BioSharedState).imems.set 0 (({} : Imem).loadWords 0#10 gpioPulseWords)
         gpio := { ({} : GpioState) with out := 0xF0#32 } }
     let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ witnessRstInp.toQ).1
     ∃ (cnt0 cnt1 : List Nat) (qA qB : PicoRv32State) (shA shB : BioSharedState),
       runPicoCoreTrace 0 qRst sh0 ((({} : BioCoreEnv), true) ::
         expandStepEnvs (gpioPulseCoreEnvs 1) cnt0) = (qA, shA) ∧
       runPicoCoreTrace 0 qRst sh0 ((({} : BioCoreEnv), true) ::
         expandStepEnvs (gpioPulseCoreEnvs 2) cnt1) = (qB, shB) ∧
       shA.gpio.out = 0xF5#32 ∧ shB.gpio.out = 0xF0#32) ∧
    -- 2. `BdmaFilterProg` disallowed isolation on `qPicoRv32` from reset
    (let q0 := mkWitnessQ0Regs 0x6002_0000#32 0xDEAD_BEEF#32 0#32
     let sh0 : BioSharedState :=
       { ({} : BioSharedState) with
         imems := ({} : BioSharedState).imems.set 0 (({} : Imem).loadWords 0#10 bdmaFilterWords)
         filter := bdmaWitnessFilter
         extMem :=
           ({} : WordMem 30).writeWord ((0x6002_0000#32).extractLsb' 2 30) 0x5555_AAAA#32 }
     let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ witnessRstInp.toQ).1
     ∃ (cnt : List Nat) (qF : PicoRv32State) (shF : BioSharedState),
       runPicoCoreTrace 0 qRst sh0 ((({} : BioCoreEnv), true) :: expandStepEnvs [{}, {}] cnt) =
         (qF, shF) ∧
       shF.extMem.readWord ((0x6002_0000#32).extractLsb' 2 30) = 0x5555_AAAA#32 ∧
       shF.extMem.readWord ((0x6000_0F00#32).extractLsb' 2 30) = 0xDEAD_BEEF#32) ∧
    -- 3. `FifoPipelineProg` Core 0 (`Kraken.RISCV → BioMachine → qPicoRv32`) from reset
    (let q0 := mkWitnessQ0Regs 0#32 6#32 5#32
     let sh0 : BioSharedState :=
       { ({} : BioSharedState) with
         imems := ({} : BioSharedState).imems.set 0 (({} : Imem).loadWords 0#10 fifoPipeCore0Words)
         fifos := ({} : BioSharedState).fifos.set 0 (({} : BioFifo).push 7#32) }
     let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ witnessRstInp.toQ).1
     ∃ (tr : List (BioCoreEnv × Bool)) (qF : PicoRv32State) (shF : BioSharedState),
       runPicoCoreTrace 0 qRst sh0 ((({} : BioCoreEnv), true) :: tr) = (qF, shF) ∧
       (shF.fifos.get 1).pop.1 = 47#32) := by
  refine ⟨?_, ?_, ?_⟩
  · exact witness_gpio_abstract _ (mkWitnessCore0Regs 0x5#32 0#32 0#32) _
      (absBioRegs_mkWitnessQ0Regs _ _ _) (fetchNoQuantaRd_mkWitnessQ0Regs _ _ _) rfl
      (gpioPulseImemLoaded_loadWords _)
      (noQuantaRdAt_of_local_word 0 _ 7 0#32 (by omega) gpioWitnessImem_word7
        (by decide) (by decide))
      rfl
  · exact witness_bdma_abstract _ (mkWitnessCore0Regs 0x6002_0000#32 0xDEAD_BEEF#32 0#32) _
      (absBioRegs_mkWitnessQ0Regs _ _ _) (fetchNoQuantaRd_mkWitnessQ0Regs _ _ _) rfl rfl
      (bdmaFilterImemLoaded_loadWords _)
      (noQuantaRdAt_of_local_word 0 _ 2 0#32 (by omega) bdmaWitnessImem_word2
        (by decide) (by decide))
      rfl (WordMem.readWord_writeWord_same _ _ _)
  · exact witness_fifo_abstract _ (mkWitnessCore0Regs 0#32 6#32 5#32) _
      (absBioRegs_mkWitnessQ0Regs _ _ _) (fetchNoQuantaRd_mkWitnessQ0Regs _ _ _) rfl rfl
      (fifoPipeCore0ImemLoaded_loadWords _)
      (noQuantaRdAt_of_local_word 0 _ 5 0#32 (by omega) fifoWitnessImem_word5
        (by decide) (by decide))
      rfl rfl rfl

/-! ## 6. Axiom Hygiene Guards (`<= std3`) -/

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qPicoRv32_exec_gpioPulseProg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_exec_gpioPulseProg

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qPicoRv32_exec_bdmaFilterProg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_exec_bdmaFilterProg

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qPicoRv32_exec_fifoCore0Kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_exec_fifoCore0Kernel

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qPicoRv32_exec_fifoCore0_from_reset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_exec_fifoCore0_from_reset

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qPicoRv32_l5_programs_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_l5_programs_nonvacuous

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
