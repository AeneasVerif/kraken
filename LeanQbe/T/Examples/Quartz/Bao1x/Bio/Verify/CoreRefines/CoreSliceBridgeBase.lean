/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
import LeanQbe.T.OpsLemmas

/-!
# L3 ↔ L1 Core-Slice & BDMA Filter Bridge Base (`CoreSliceBridgeBase`)

BDMA filter/crossbar routing agreement (`routeAddr_agrees_evalFilter`) and L3 ↔ L1
single-core local-IMEM closed-loop refinement (`coreSlice_imem_refines_*_stream`),
re-exported by `CoreSliceBridge`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

open Kraken.RISCV LeanQbe.T.Examples.Quartz LeanQbe.T.Examples.Quartz.Bao1x.Arch
  LeanQbe.T.Examples.Quartz.Bao1x.Verify LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
  LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open ApbSfr Axil.Types Axil.Filter BioBdmaTypes BioBdmaWiring Glue.PerCoreGlue ImemRam
  PicoRegsBio PicoFastMul PicoRv32 PicoRv32.Alu PicoRv32.Core PicoRv32.Fsm PicoRv32.MemIf

public section

/-! ## 1. BDMA Filter & Crossbar Routing Agreement (`routeAddr_agrees_evalFilter`) -/

/-- Translate `BioIsa.FilterConfig` + target gutter (`periGutter` or `memGutter`) into the L1
`Axil.Filter.AxilFilterCfg` record (matching silicon E11: both `peri_filter` and `mem_filter`
use `disableFilterMem`). -/
@[expose] def axilFilterCfgOfBio (cfg : FilterConfig) (gutter : BitVec 32) : AxilFilterCfg :=
  { base := .cons cfg.r0.base (.cons cfg.r1.base (.cons cfg.r2.base (.cons cfg.r3.base .nil)))
  , length :=
      .cons cfg.r0.length (.cons cfg.r1.length (.cons cfg.r2.length (.cons cfg.r3.length .nil)))
  , gutter := gutter
  , disable_filter := BitVec.ofBool cfg.disableFilterMem }

private theorem zext21_bio_add_toNat (a b : BitVec 20) :
    (a.zeroExtend 21 + b.zeroExtend 21).toNat = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Exact equivalence between `BioIsa.Memory.filterRangeMatches` and
`Bio.Arch.Axil.Filter.inRangeBool` on any 32-bit address. -/
theorem filterRangeMatches_eq_inRangeBool (r : FilterRange) (addr : BitVec 32) :
    filterRangeMatches r (addr.extractLsb' 12 20) = inRangeBool addr r.base r.length := by
  unfold filterRangeMatches inRangeBool satBoundNat pageOf
  dsimp only
  have hsum : (r.base.zeroExtend 21 + r.length.zeroExtend 21).toNat =
      r.base.toNat + r.length.toNat := zext21_bio_add_toNat r.base r.length
  have hbnd :
      (if (0x0FFFFF#21).ult (r.base.zeroExtend 21 + r.length.zeroExtend 21) then 0xFFFFF#20
       else (r.base.zeroExtend 21 + r.length.zeroExtend 21).truncate 20).toNat =
      min (r.base.toNat + r.length.toNat) 0xFFFFF := by
    rw [BitVec.ult_eq_decide, hsum, show (0x0FFFFF#21).toNat = 0xFFFFF from rfl]
    by_cases hgt : 0xFFFFF < r.base.toNat + r.length.toNat
    · simp only [hgt, decide_true, ↓reduceIte, BitVec.toNat_ofNat]
      exact (Nat.min_eq_right (Nat.le_of_lt hgt)).symm
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.truncate,
        BitVec.toNat_setWidth, hsum]
      have hle : r.base.toNat + r.length.toNat ≤ 0xFFFFF := Nat.le_of_not_lt hgt
      rw [Nat.mod_eq_of_lt (by omega), Nat.min_eq_left hle]
  rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide, hbnd]
  have h1 : (!decide ((addr.extractLsb' 12 20).toNat < r.base.toNat)) =
      decide (r.base.toNat ≤ (addr.extractLsb' 12 20).toNat) := by
    by_cases hle : r.base.toNat ≤ (addr.extractLsb' 12 20).toNat
    · rw [decide_eq_true hle, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false hle, decide_eq_true (by omega)]; rfl
  rw [h1]

/-- Exact equivalence between `BioIsa.Memory.filterAllows` and
`Bio.Arch.Axil.Filter.filterAllowedBool` (under `axilFilterCfgOfBio`). -/
theorem filterAllows_eq_filterAllowedBool (cfg : FilterConfig) (gutter addr : BitVec 32) :
    filterAllows cfg addr = filterAllowedBool addr (axilFilterCfgOfBio cfg gutter) := by
  unfold filterAllows filterAllowedBool inAnyRangeBool axilFilterCfgOfBio cfgBase cfgLength
  dsimp only [QVec.getD]
  rw [filterRangeMatches_eq_inRangeBool cfg.r0 addr, filterRangeMatches_eq_inRangeBool cfg.r1 addr,
      filterRangeMatches_eq_inRangeBool cfg.r2 addr, filterRangeMatches_eq_inRangeBool cfg.r3 addr]
  cases cfg.disableFilterMem <;> simp [Bool.or_assoc]

/-- Propositional equivalence: `BioIsa.Memory.filterAllows` agrees with
`Bio.Arch.Axil.Filter.FilterAllowed` (`InAnyRange ∨ disable_filter = 1`). -/
theorem filterAllows_iff_filterAllowed (cfg : FilterConfig) (gutter addr : BitVec 32) :
    filterAllows cfg addr = true ↔ FilterAllowed addr (axilFilterCfgOfBio cfg gutter) := by
  rw [filterAllows_eq_filterAllowedBool cfg gutter addr, filterAllowedBool_eq_true_iff]

theorem aligned_extractLsb'_hi (addr : BitVec 32) {s len : Nat}
    (hs : 2 ≤ s) (hle : s + len ≤ 32) :
    (addr &&& ~~~3#32).extractLsb' s len = addr.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h3 : (3#32).getLsbD (s + i) = false := by
    have hpow : 4 ≤ 2 ^ (s + i) :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      show 3 % 2 ^ 32 = 3 from rfl, Nat.div_eq_of_lt (by omega : 3 < 2 ^ (s + i))]; rfl
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_and,
    BitVec.getLsbD_not, show s + i < 32 by omega, h3, Bool.not_false, Bool.and_true]

/-- Word-aligning `addr &&& ~~~3#32` preserves crossbar window membership (`inPeriWindow`,
`inMemWindow`, `inAnyWindow`) and local-RAM prefix `addr[31:28]`. -/
theorem aligned_window_eq (addr : BitVec 32) :
    (addr &&& ~~~3#32).extractLsb' 28 4 = addr.extractLsb' 28 4 ∧
    inPeriWindow (addr &&& ~~~3#32) = inPeriWindow addr ∧
    inMemWindow (addr &&& ~~~3#32) = inMemWindow addr ∧
    inAnyWindow (addr &&& ~~~3#32) = inAnyWindow addr := by
  have h29 := aligned_extractLsb'_hi addr (s := 29) (len := 3) (by omega) (by omega)
  exact ⟨aligned_extractLsb'_hi addr (s := 28) (len := 4) (by omega) (by omega),
    by unfold inPeriWindow; rw [h29], by unfold inMemWindow; rw [h29],
    by unfold inAnyWindow inPeriWindow inMemWindow; rw [h29]⟩

private theorem inAnyWindow_false_of_local (addr : BitVec 32)
    (hloc : addr.extractLsb' 28 4 = 0#4) : inAnyWindow addr = false := by
  have h29 : addr.extractLsb' 29 3 = 0#3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun x => x.getLsbD (i + 1)) hloc
    simp only [BitVec.getLsbD_extractLsb', show i + 1 < 4 by omega, hi, decide_true,
      Bool.true_and, show 28 + (i + 1) = 29 + i by omega, BitVec.getLsbD_zero] at hb ⊢
    exact hb
  simp [inAnyWindow, inPeriWindow, inMemWindow, periAddrPrefix, memAddrPrefix, h29]

/-- **BDMA Filter & Crossbar Routing Agreement (`routeAddr_agrees_evalFilter`):**
`BioIsa.Memory.routeAddr` agrees identically with L1 `Axil.Types.{inPeriWindow, inMemWindow,
inAnyWindow}` and `Axil.Filter.evalFilter` across all 4 regions (`localRam`, `bdmaPeri`,
`bdmaMem`, `bdmaUnmapped`). -/
theorem routeAddr_agrees_evalFilter (cfg : FilterConfig) (addr : BitVec 32)
    (req : AxilReq) (rsp : AxilRsp)
    (har : req.ar.addr = addr &&& ~~~3#32) (haw : req.aw.addr = addr &&& ~~~3#32) :
    let aligned := addr &&& ~~~3#32
    let periOut := evalFilter { s := req, m := rsp, cfg := axilFilterCfgOfBio cfg cfg.periGutter }
    let memOut  := evalFilter { s := req, m := rsp, cfg := axilFilterCfgOfBio cfg cfg.memGutter }
    (addr.extractLsb' 28 4 = 0#4 →
      routeAddr cfg addr = .localRam (aligned.extractLsb' 2 10) ∧ inAnyWindow addr = false) ∧
    (inPeriWindow addr = true →
      routeAddr cfg addr = .bdmaPeri periOut.m.ar.addr (!filterAllows cfg aligned) ∧
      periOut.m.aw.addr = periOut.m.ar.addr) ∧
    (inMemWindow addr = true →
      routeAddr cfg addr = .bdmaMem memOut.m.ar.addr (!filterAllows cfg aligned) ∧
      memOut.m.aw.addr = memOut.m.ar.addr) ∧
    (addr.extractLsb' 28 4 ≠ 0#4 → inAnyWindow addr = false →
      routeAddr cfg addr = .bdmaUnmapped) := by
  have ⟨h28, hperi, hmem, _⟩ := aligned_window_eq addr
  let periIn : AxilFilterIn := { s := req, m := rsp, cfg := axilFilterCfgOfBio cfg cfg.periGutter }
  let memIn  : AxilFilterIn := { s := req, m := rsp, cfg := axilFilterCfgOfBio cfg cfg.memGutter }
  have hperiEval : (evalFilter periIn).m.ar.addr =
      filterAddr (addr &&& ~~~3#32) (axilFilterCfgOfBio cfg cfg.periGutter) ∧
      (evalFilter periIn).m.aw.addr =
      filterAddr (addr &&& ~~~3#32) (axilFilterCfgOfBio cfg cfg.periGutter) := by
    rw [evalFilter_spec]; simp [periIn, har, haw]
  have hmemEval : (evalFilter memIn).m.ar.addr =
      filterAddr (addr &&& ~~~3#32) (axilFilterCfgOfBio cfg cfg.memGutter) ∧
      (evalFilter memIn).m.aw.addr =
      filterAddr (addr &&& ~~~3#32) (axilFilterCfgOfBio cfg cfg.memGutter) := by
    rw [evalFilter_spec]; simp [memIn, har, haw]
  refine ⟨fun hloc => ⟨by unfold routeAddr; dsimp only; rw [h28, hloc]; rfl,
    inAnyWindow_false_of_local addr hloc⟩, ?_, ?_, ?_⟩
  · intro hp
    have hnotLoc : (addr &&& ~~~3#32).extractLsb' 28 4 ≠ 0#4 := fun h0 => by
      have hfa := inAnyWindow_false_of_local addr (h28.symm.trans h0); simp [inAnyWindow, hp] at hfa
    have hp' : (addr &&& ~~~3#32).extractLsb' 29 3 = 0b010#3 := by
      rw [← hperi] at hp; exact beq_iff_eq.mp hp
    refine ⟨?_, hperiEval.2.trans hperiEval.1.symm⟩
    unfold routeAddr; dsimp only
    rw [beq_false_of_ne hnotLoc,
        show ((addr &&& ~~~3#32).extractLsb' 29 3 == 0b010#3) = true from beq_iff_eq.mpr hp']
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (if filterAllows cfg (addr &&& ~~~3#32) = true then _ else _) =
      AddrRegion.bdmaPeri (evalFilter periIn).m.ar.addr (!filterAllows cfg (addr &&& ~~~3#32))
    rw [hperiEval.1, filterAddr, ← filterAllows_eq_filterAllowedBool]
    cases filterAllows cfg (addr &&& ~~~3#32) <;> rfl
  · intro hm
    have hnotLoc : (addr &&& ~~~3#32).extractLsb' 28 4 ≠ 0#4 := fun h0 => by
      have hfa := inAnyWindow_false_of_local addr (h28.symm.trans h0); simp [inAnyWindow, hm] at hfa
    have hm' : (addr &&& ~~~3#32).extractLsb' 29 3 = 0b011#3 := by
      rw [← hmem] at hm; exact beq_iff_eq.mp hm
    refine ⟨?_, hmemEval.2.trans hmemEval.1.symm⟩
    unfold routeAddr; dsimp only
    rw [beq_false_of_ne hnotLoc,
        show ((addr &&& ~~~3#32).extractLsb' 29 3 == 0b010#3) = false by rw [hm']; decide,
        show ((addr &&& ~~~3#32).extractLsb' 29 3 == 0b011#3) = true from beq_iff_eq.mpr hm']
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (if filterAllows cfg (addr &&& ~~~3#32) = true then _ else _) =
      AddrRegion.bdmaMem (evalFilter memIn).m.ar.addr (!filterAllows cfg (addr &&& ~~~3#32))
    rw [hmemEval.1, filterAddr, ← filterAllows_eq_filterAllowedBool]
    cases filterAllows cfg (addr &&& ~~~3#32) <;> rfl
  · intro hnotLoc hnotAny
    have hpF : (addr &&& ~~~3#32).extractLsb' 29 3 ≠ 0b010#3 := fun heq => by
      have hpT : inPeriWindow addr = true := by
        rw [← hperi]; unfold inPeriWindow; exact beq_iff_eq.mpr heq
      simp [inAnyWindow, hpT] at hnotAny
    have hmF : (addr &&& ~~~3#32).extractLsb' 29 3 ≠ 0b011#3 := fun heq => by
      have hmT : inMemWindow addr = true := by
        rw [← hmem]; unfold inMemWindow; exact beq_iff_eq.mpr heq
      simp [inAnyWindow, hmT] at hnotAny
    unfold routeAddr; dsimp only
    rw [beq_false_of_ne (by rw [h28]; exact hnotLoc), beq_false_of_ne hpF, beq_false_of_ne hmF]; rfl

/-! ## 2. L3 ↔ L1 Single-Core Local-IMEM Closed-Loop Bridge
(`stepCoreSliceFn` ⊗ `bioram1kx32Step` ⊑ `stepPicoCore` ⊑ `stepCore`) -/

/-- Pack 4 Boolean FIFO flags (`readable` or `writable`) into a 4-bit hardware bus mask. -/
@[expose] def mkFifoFlags4 (f : FifoId → Bool) : BitVec 4 :=
  (BitVec.ofBool (f ⟨3, by decide⟩) ++
   (BitVec.ofBool (f ⟨2, by decide⟩) ++
    (BitVec.ofBool (f ⟨1, by decide⟩) ++
     BitVec.ofBool (f ⟨0, by decide⟩)))).cast (by decide)

private theorem fifo_stall_mask_eq (req : BitVec 4) (b0 b1 b2 b3 : Bool) :
    let mask : BitVec 4 :=
      (BitVec.ofBool b3 ++ (BitVec.ofBool b2 ++
        (BitVec.ofBool b1 ++ BitVec.ofBool b0))).cast (by decide)
    ((req &&& ~~~mask) != 0#4) =
      ((req.getLsbD 0 && !b0) || (req.getLsbD 1 && !b1) ||
       (req.getLsbD 2 && !b2) || (req.getLsbD 3 && !b3)) := by
  revert req b0 b1 b2 b3; decide

private theorem perCoreGlue_proj_stall (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).2).stall =
      let rdEmpty := BitVec.ofBool ((inp.mach_regfifo_rd &&& ~~~inp.regfifo_readable) == 0#4)
      let wrFull := BitVec.ofBool ((inp.mach_regfifo_wr &&& ~~~inp.regfifo_writable) == 0#4)
      (inp.quanta_halt &&& BitVec.ofBool (st.quantum == 0#1)) |||
      (BitVec.ofBool (rdEmpty == 0#1) |||
       (BitVec.ofBool (wrFull == 0#1) |||
        (inp.stalling_for_event ||| BitVec.ofBool (st.en_sync == 0#1)))) := rfl

private theorem perCoreGlue_proj_coreClkEn (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).2).core_clk_en =
      BitVec.ofBool ((PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).2).stall == 0#1) |||
        inp.cmatpg := rfl

private theorem perCoreGlue_proj_mergedReady (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).2).merged_mem_ready =
      if st.ext_addr != 0#1 then inp.dma_ready &&& BitVec.ofBool (inp.dma_owner == inp.core_id)
      else st.mem_valid_d &&& (BitVec.ofBool (st.dead_cycle == 0#1) &&& inp.mem_valid) := rfl

private theorem perCoreGlue_proj_imemPins (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    let out := PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).2
    let nxt := PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1
    out.ram_addr =
      (if st.en_sync != 0#1 then inp.mem_addr.extractLsb' 2 10 else st.host_mem_addr_sync1) ∧
    out.imem_ce_n =
      BitVec.ofBool ((inp.mem_valid |||
        (st.psel_sync1 &&& BitVec.ofBool (st.en_sync == 0#1))) == 0#1) ∧
    nxt.en_sync =
      (if BitVec.ofBool (inp.reset_n == 0#1) != 0#1 then 0#1
       else if inp.ctl_action_sync != 0#1 then inp.en else st.en_sync) ∧
    nxt.ext_addr = BitVec.ofBool (BitVec.ofBool (inp.mem_la_addr.extractLsb' 28 4 == 0#4) == 0#1) ∧
    nxt.mem_valid_d =
      ((inp.mem_valid &&& BitVec.ofBool (st.ext_addr == 0#1)) |||
        (inp.quanta_halt &&& st.mem_valid_d)) ∧
    nxt.dead_cycle =
      (st.mem_valid_d &&&
        (st.mem_valid_d &&& (BitVec.ofBool (st.dead_cycle == 0#1) &&& inp.mem_valid))) ∧
    nxt.core_clk_count =
      (if BitVec.ofBool (st.en_sync == 0#1) != 0#1 then 0#30 else st.core_clk_count + 1#30) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pure Lean functional evaluation of `BioBdmaWiring.stepCoreSliceFn` (exact 1:1 match to the
fabricated Quartz slice kernel, keeping `qPerCoreGlue.stepFn` opaque for zero `whnf` overhead). -/
@[expose] noncomputable def stepCoreSliceEval (inp : CoreSliceIn) : CoreSliceOut :=
  let pcSt := inp.pcGlueSt
  let cSt := inp.coreSt
  let cMemValid := cSt.core.mem.mem_valid
  let memReady := pcSt.mem_valid_d &&& (BitVec.ofBool (pcSt.dead_cycle == 0#1) &&& cMemValid)
  let mergedReady :=
    if pcSt.ext_addr != 0#1 then
      inp.dma_ready &&& BitVec.ofBool (inp.dma_owner == inp.core_id)
    else memReady
  let imemReadQ := if inp.cmatpg != 0#1 then inp.imemSt.undft_q else inp.imem_rb_q
  let mergedRdata := if pcSt.ext_addr != 0#1 then inp.dma_rdata else imemReadQ
  let coreRstn := (BitVec.ofBool (inp.a_restart == 0#1) &&& inp.reset_n) ||| inp.cmatpg
  let (cRun, cOut) := picoRv32EvalStep cSt
    { resetn := coreRstn, mem_ready := mergedReady, mem_rdata := mergedRdata
    , regfifo_rdata_0 := inp.regfifo_rdata_0, regfifo_rdata_1 := inp.regfifo_rdata_1
    , regfifo_rdata_2 := inp.regfifo_rdata_2, regfifo_rdata_3 := inp.regfifo_rdata_3
    , gpio_pins := inp.gpio_in_maybe_snapped, aggregated_events := inp.aggregated_events
    , core_id := inp.core_id, clk_count := pcSt.core_clk_count }
  let pcIn : PerCoreGlueIn :=
    { core_id := inp.core_id, reset_n := inp.reset_n, cmatpg := inp.cmatpg
    , ctl_action_sync := inp.ctl_action_sync, en := inp.en, clkdiv_restart := inp.clkdiv_restart
    , a_restart := inp.a_restart, use_extclk_aclk := inp.use_extclk_aclk
    , extclk_gpio_aclk := inp.extclk_gpio_aclk, gpio_in_sync1 := inp.gpio_in_sync1
    , penable := inp.penable, quanta_halt := cOut.quanta_halt, mach_regfifo_rd := cOut.regfifo_rd
    , mach_regfifo_wr := cOut.regfifo_wr, regfifo_readable := inp.regfifo_readable
    , regfifo_writable := inp.regfifo_writable, stalling_for_event := cOut.stalling_for_event
    , apbs_imem_psel := inp.apbs_imem.psel, apbs_imem_pwrite := inp.apbs_imem.pwrite
    , apbs_imem_penable := inp.apbs_imem.penable, apbs_imem_paddr := inp.apbs_imem.paddr
    , apbs_imem_pwdata := inp.apbs_imem.pwdata, mem_valid := cOut.mem_valid
    , mem_addr := cOut.mem_addr, mem_wdata := cOut.mem_wdata, mem_wstrb := cOut.mem_wstrb
    , mem_la_addr := cOut.mem_la_addr, ram_rd_data := imemReadQ, dma_ready := inp.dma_ready
    , dma_owner := inp.dma_owner, dma_rdata := inp.dma_rdata }
  let pcStep := qPerCoreGlue.stepFn pcSt.toQ pcIn.toQ
  let pcRun := PerCoreGlueState.ofQ pcStep.1; let pcOut := PerCoreGlueOut.ofQ pcStep.2
  let cAsync := PicoRv32State.ofQ ((coreAsyncRstFn QType.interp QType.interpFn).interp cSt.toQ)
  let cNext := if (inp.tick_aclk &&& pcOut.core_clk_en) != 0#1 then cRun
    else if BitVec.ofBool (coreRstn == 0#1) != 0#1 then cAsync else cSt
  let (imemRun, imemOut) := imemRamStepSpec inp.imemSt
    { tick_clk_neg := inp.tick_aclk_neg, addr := pcOut.ram_addr, d := pcOut.ram_wr_data
    , wr_n := pcOut.imem_wr_n, ce_n := pcOut.imem_ce_n, wr_mask_n := pcOut.imem_wr_mask_n
    , rbs_ramtrm := inp.rbif_ramtrm, rb_q := imemReadQ }
  let imemObsCone :=
    imemOut.mem.cen.setWidth 32 ^^^ imemOut.mem.gwen.setWidth 32 ^^^ imemOut.mem.wen ^^^
      imemOut.mem.a.setWidth 32 ^^^ imemOut.mem.d ^^^ inp.rbif_ramtrm.setWidth 32
  { coreSt := cNext, pcGlueSt := if inp.tick_aclk != 0#1 then pcRun else pcSt
  , imemSt := if (inp.cmatpg &&& inp.tick_aclk_neg) != 0#1 then { undft_q := imemObsCone }
      else imemRun
  , coreOut := cOut, pcGlueOut := pcOut, imemOut := imemOut
  , imemTrim :=
      { ema := inp.rbif_ramtrm.extractLsb' 13 3, emaw := inp.rbif_ramtrm.extractLsb' 8 2
      , emas := inp.rbif_ramtrm.extractLsb' 7 1, wabl := inp.rbif_ramtrm.extractLsb' 6 1
      , wablm := inp.rbif_ramtrm.extractLsb' 3 2, rawl := inp.rbif_ramtrm.extractLsb' 2 1
      , rawlm := inp.rbif_ramtrm.extractLsb' 0 2, ret1n := 1#1 } }

/-- Exact denotational bridge between fabricated `BioBdmaWiring.stepCoreSliceFn` and
`stepCoreSliceEval`. -/
theorem stepCoreSliceFn_eq_eval (inp : CoreSliceIn) :
    CoreSliceOut.ofQ ((stepCoreSliceFn QType.interp QType.interpFn).interp inp.toQ) =
      stepCoreSliceEval inp := by
  unfold stepCoreSliceFn
  rw [bindQFns_interp, bindQFns_interp, bindQFns_interp, bindQFns_interp]
  dsimp only [QFns.interp]
  generalize hCore : (qPicoRv32.step QType.interp QType.interpFn).interp = coreF
  generalize hAsync : (coreAsyncRstFn QType.interp QType.interpFn).interp = asyncF
  generalize hPc : (qPerCoreGlue.step QType.interp QType.interpFn).interp = pcF
  generalize hImem : (qImemRam.step QType.interp QType.interpFn).interp = imemF
  have hcoreF : ∀ (s : PicoRv32State) (i : PicoRv32In),
      coreF (s.toQ, i.toQ) = ((picoRv32EvalStep s i).1.toQ, (picoRv32EvalStep s i).2.toQ) :=
    fun s i => by rw [← hCore]; exact qPicoRv32_stepFn_eq s i
  have hpcF : ∀ (s : PerCoreGlueState) (i : PerCoreGlueIn),
      pcF (s.toQ, i.toQ) =
        ((PerCoreGlueState.ofQ (qPerCoreGlue.stepFn s.toQ i.toQ).1).toQ,
         (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn s.toQ i.toQ).2).toQ) :=
    fun s i => by
      rw [← hPc, PerCoreGlueState.toQ_ofQ, PerCoreGlueOut.toQ_ofQ]; rfl
  have himemF : ∀ (s : ImemRamState) (i : ImemRamIn),
      imemF (s.toQ, i.toQ) = ((imemRamStepSpec s i).1.toQ, (imemRamStepSpec s i).2.toQ) :=
    fun s i => by
      have h := qImemRam_stepFn_eq s i
      dsimp only [QSeqModule.stepFn] at h
      rw [← hImem]
      have h1 := congrArg (fun p => (ImemRamState.toQ p.1, ImemRamOut.toQ p.2)) h
      simp only [Prod.mk.injEq, ImemRamState.toQ_ofQ, ImemRamOut.toQ_ofQ] at h1
      exact Prod.ext h1.1 h1.2
  clear hCore hPc hImem
  rcases inp with ⟨cid, tka, tkn, rn, cm, act, eni, cdr, ar, uec, egc, gis, gms, aev, pen,
    rf0, rf1, rf2, rf3, frb, fwb, ⟨aps, apa, ape, apw, apd⟩, trm, rbq, dr, do', drd,
    cSt, pcSt, imSt⟩
  let inp0 : CoreSliceIn :=
    ⟨cid, tka, tkn, rn, cm, act, eni, cdr, ar, uec, egc, gis, gms, aev, pen,
     rf0, rf1, rf2, rf3, frb, fwb, ⟨aps, apa, ape, apw, apd⟩, trm, rbq, dr, do', drd,
     cSt, pcSt, imSt⟩
  let P : CoreSliceOut.qtype.interp → Prop := fun r =>
    CoreSliceOut.ofQ r = stepCoreSliceEval inp0
  change P _
  -- Peel every `let` / `bind` of `stepCoreSliceFn` sequentially so each term stays O(1)
  apply QuartzSimp.qLet; intro pcStQ hpcStQ; apply QuartzSimp.qLet; intro cStQ hcStQ
  apply QuartzSimp.qLet; intro cMemValQ hcMemValQ; apply QuartzSimp.qLet; intro memRdyQ hmemRdyQ
  apply QuartzSimp.qLet; intro mergedRdyQ hmergedRdyQ; apply QuartzSimp.qLet; intro imemRdQ himemRdQ
  apply QuartzSimp.qLet; intro mergedRdataQ hmergedRdataQ
  apply QuartzSimp.qLet; intro coreRstnQ hcoreRstnQ
  have hpcStEq : pcStQ = pcSt.toQ := hpcStQ; have hcStEq : cStQ = cSt.toQ := hcStQ
  have hcMemValEq : cMemValQ = cSt.core.mem.mem_valid := by
    rw [hcMemValQ, hcStEq]; cases cSt; rename_i lc _ _; cases lc; rename_i mm _ _; cases mm; rfl
  have hmemRdyEq : memRdyQ =
      pcSt.mem_valid_d &&& (BitVec.ofBool (pcSt.dead_cycle == 0#1) &&& cSt.core.mem.mem_valid) := by
    rw [hmemRdyQ]; dsimp only [QExpr.interp, QUnop.interp, QBinop.interp, QPath.get,
      QType.structGetAt]; rw [hpcStEq, hcMemValEq]; cases pcSt; rfl
  let mergedReady : BitVec 1 :=
    if pcSt.ext_addr != 0#1 then dr &&& BitVec.ofBool (do' == cid)
    else pcSt.mem_valid_d &&& (BitVec.ofBool (pcSt.dead_cycle == 0#1) &&& cSt.core.mem.mem_valid)
  have hmergedRdyEq : mergedRdyQ = mergedReady := by
    rw [hmergedRdyQ]; dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt,
      mergedReady]; rw [hpcStEq, hmemRdyEq]; cases pcSt; rfl
  let imemReadQ : BitVec 32 := if cm != 0#1 then imSt.undft_q else rbq
  have himemRdEq : imemRdQ = imemReadQ := by
    rw [himemRdQ]; dsimp only [QExpr.interp, QPath.get, QType.structGetAt, imemReadQ]
    cases imSt; rfl
  let mergedRdata : BitVec 32 := if pcSt.ext_addr != 0#1 then drd else imemReadQ
  have hmergedRdataEq : mergedRdataQ = mergedRdata := by
    rw [hmergedRdataQ]; dsimp only [QExpr.interp, QPath.get, QType.structGetAt, mergedRdata]
    rw [hpcStEq, himemRdEq]; cases pcSt; rfl
  let coreRstn : BitVec 1 := (BitVec.ofBool (ar == 0#1) &&& rn) ||| cm
  have hcoreRstnEq : coreRstnQ = coreRstn := hcoreRstnQ
  apply QuartzSimp.qBind; intro cInQ hcInQ
  let cIn : PicoRv32In :=
    { resetn := coreRstn, mem_ready := mergedReady, mem_rdata := mergedRdata
    , regfifo_rdata_0 := rf0, regfifo_rdata_1 := rf1, regfifo_rdata_2 := rf2
    , regfifo_rdata_3 := rf3, gpio_pins := gms, aggregated_events := aev, core_id := cid
    , clk_count := pcSt.core_clk_count }
  have hcInEq : cInQ = cIn.toQ := by
    rw [hcInQ]; dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    rw [hcoreRstnEq, hmergedRdyEq, hmergedRdataEq, hpcStEq]; cases pcSt; rfl
  apply QuartzSimp.qLet; intro cPairQ hcPairQ; apply QuartzSimp.qLet; intro cRunQ hcRunQ
  apply QuartzSimp.qLet; intro cOutQ hcOutQ
  let cRes := picoRv32EvalStep cSt cIn; let cRun := cRes.1; let cOut := cRes.2
  have hcPairEq : cPairQ = (cRun.toQ, cOut.toQ) := by
    rw [hcPairQ]; dsimp only [QExpr.interp]; rw [hcStEq, hcInEq]; exact hcoreF cSt cIn
  have hcRunEq : cRunQ = cRun.toQ := by rw [hcRunQ, hcPairEq]; rfl
  have hcOutEq : cOutQ = cOut.toQ := by rw [hcOutQ, hcPairEq]; rfl
  apply QuartzSimp.qBind; intro pcInQ hpcInQ
  let pcIn : PerCoreGlueIn :=
    { core_id := cid, reset_n := rn, cmatpg := cm, ctl_action_sync := act, en := eni
    , clkdiv_restart := cdr, a_restart := ar, use_extclk_aclk := uec, extclk_gpio_aclk := egc
    , gpio_in_sync1 := gis, penable := pen, quanta_halt := cOut.quanta_halt
    , mach_regfifo_rd := cOut.regfifo_rd, mach_regfifo_wr := cOut.regfifo_wr
    , regfifo_readable := frb, regfifo_writable := fwb
    , stalling_for_event := cOut.stalling_for_event
    , apbs_imem_psel := aps, apbs_imem_pwrite := apw, apbs_imem_penable := ape
    , apbs_imem_paddr := apa, apbs_imem_pwdata := apd, mem_valid := cOut.mem_valid
    , mem_addr := cOut.mem_addr, mem_wdata := cOut.mem_wdata, mem_wstrb := cOut.mem_wstrb
    , mem_la_addr := cOut.mem_la_addr, ram_rd_data := imemReadQ, dma_ready := dr
    , dma_owner := do', dma_rdata := drd }
  have hpcInEq : pcInQ = pcIn.toQ := by
    rw [hpcInQ]; dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      CoreSliceIn.toQ, ApbSlaveIn.toQ]; rw [hcOutEq, himemRdEq]
    dsimp only [pcIn, PerCoreGlueIn.qtype, PerCoreGlueIn.toQ, PicoRv32Out.toQ,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  apply QuartzSimp.qLet; intro pcPairQ hpcPairQ; apply QuartzSimp.qLet; intro pcRunQ hpcRunQ
  apply QuartzSimp.qLet; intro pcOutQ hpcOutQ
  let pcStep := qPerCoreGlue.stepFn pcSt.toQ pcIn.toQ
  let pcRun := PerCoreGlueState.ofQ pcStep.1; let pcOut := PerCoreGlueOut.ofQ pcStep.2
  have hpcPairEq : pcPairQ = (pcRun.toQ, pcOut.toQ) := by
    rw [hpcPairQ]; dsimp only [QExpr.interp]; rw [hpcStEq, hpcInEq]; exact hpcF pcSt pcIn
  have hpcRunEq : pcRunQ = pcRun.toQ := by rw [hpcRunQ, hpcPairEq]; rfl
  have hpcOutEq : pcOutQ = pcOut.toQ := by rw [hpcOutQ, hpcPairEq]; rfl
  apply QuartzSimp.qLet; intro coreTickQ hcoreTickQ
  let coreTick : BitVec 1 := tka &&& pcOut.core_clk_en
  have hcoreTickEq : coreTickQ = coreTick := by
    rw [hcoreTickQ]; dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt,
      coreTick]; rw [hpcOutEq]; cases pcOut; rfl
  have hite : ∀ {α β : Type} (f : α → β) (p : Prop) [Decidable p] (x y : α),
      f (if p then x else y) = if p then f x else f y := fun _ _ _ _ _ => by split <;> rfl
  apply QuartzSimp.qLet; intro cNextQ hcNextQ
  let cNext : PicoRv32State :=
    if coreTick != 0#1 then cRun
    else if BitVec.ofBool (coreRstn == 0#1) != 0#1 then
      PicoRv32State.ofQ ((coreAsyncRstFn QType.interp QType.interpFn).interp cSt.toQ)
    else cSt
  have hcNextEq : PicoRv32State.ofQ cNextQ = cNext := by
    have hq : cNextQ = if coreTick != 0#1 then cRun.toQ
        else if BitVec.ofBool (coreRstn == 0#1) != 0#1 then
          (coreAsyncRstFn QType.interp QType.interpFn).interp cSt.toQ else cSt.toQ := by
      rw [hcNextQ]; dsimp only [QExpr.interp, QUnop.interp]
      rw [hcoreTickEq, hcRunEq, hcoreRstnEq, hcStEq, ← hAsync]; rfl
    rw [hq]; dsimp only [cNext]
    rw [hite PicoRv32State.ofQ, hite PicoRv32State.ofQ, PicoRv32State.ofQ_toQ,
      PicoRv32State.ofQ_toQ]
  apply QuartzSimp.qLet; intro pcNextQ hpcNextQ
  let pcNext : PerCoreGlueState := if tka != 0#1 then pcRun else pcSt
  have hpcNextEq : PerCoreGlueState.ofQ pcNextQ = pcNext := by
    have hq : pcNextQ = if tka != 0#1 then pcRun.toQ else pcSt.toQ := by
      rw [hpcNextQ]; dsimp only [QExpr.interp, QPath.get, QType.structGetAt]
      rw [hpcRunEq, hpcStEq]; rfl
    rw [hq]; dsimp only [pcNext]
    rw [hite PerCoreGlueState.ofQ, PerCoreGlueState.ofQ_toQ, PerCoreGlueState.ofQ_toQ]
  apply QuartzSimp.qBind; intro imemInQ himemInQ
  let imemIn : ImemRamIn :=
    { tick_clk_neg := tkn, addr := pcOut.ram_addr, d := pcOut.ram_wr_data
    , wr_n := pcOut.imem_wr_n, ce_n := pcOut.imem_ce_n, wr_mask_n := pcOut.imem_wr_mask_n
    , rbs_ramtrm := trm, rb_q := imemReadQ }
  have himemInEq : imemInQ = imemIn.toQ := by
    rw [himemInQ]; dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    rw [hpcOutEq, himemRdEq]; dsimp only [imemIn]; cases pcOut; rfl
  apply QuartzSimp.qLet; intro imemPairQ himemPairQ; apply QuartzSimp.qLet; intro imemRunQ himemRunQ
  apply QuartzSimp.qLet; intro imemOutQ himemOutQ
  let imemRes := imemRamStepSpec imSt imemIn; let imemRun := imemRes.1; let imemOut := imemRes.2
  have himemPairEq : imemPairQ = (imemRun.toQ, imemOut.toQ) := by
    rw [himemPairQ]; dsimp only [QExpr.interp, QPath.get, QType.structGetAt]
    rw [himemInEq]; exact himemF imSt imemIn
  have himemRunEq : imemRunQ = imemRun.toQ := by rw [himemRunQ, himemPairEq]; rfl
  have himemOutEq : imemOutQ = imemOut.toQ := by rw [himemOutQ, himemPairEq]; rfl
  apply QuartzSimp.qLet; intro imemObsQ himemObsQ
  let imemObsCone : BitVec 32 :=
    imemOut.mem.cen.setWidth 32 ^^^ imemOut.mem.gwen.setWidth 32 ^^^ imemOut.mem.wen ^^^
      imemOut.mem.a.setWidth 32 ^^^ imemOut.mem.d ^^^ trm.setWidth 32
  have himemObsEq : imemObsQ = imemObsCone := by
    rw [himemObsQ]; dsimp only [QExpr.interp, QUnop.interp, QBinop.interp, QPath.get,
      QType.structGetAt, imemObsCone]; rw [himemOutEq]; cases imemOut; rename_i _ mm; cases mm; rfl
  apply QuartzSimp.qBind; intro imemNextQ himemNextQ
  let imemNext : ImemRamState :=
    if (cm &&& tkn) != 0#1 then { undft_q := imemObsCone } else imemRun
  have himemNextEq : ImemRamState.ofQ imemNextQ = imemNext := by
    have hq : imemNextQ =
        if (cm &&& tkn) != 0#1 then ({ undft_q := imemObsCone } : ImemRamState).toQ
        else imemRun.toQ := by
      rw [himemNextQ]; dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp, QPath.get,
        QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt, QType.default,
        QType.defaultStruct]
      rw [himemObsEq, himemRunEq]; rfl
    rw [hq]; dsimp only [imemNext]
    rw [hite ImemRamState.ofQ, ImemRamState.ofQ_toQ, ImemRamState.ofQ_toQ]
  apply QuartzSimp.qBind; intro imemTrimQ himemTrimQ
  let imemTrim : Bioram1kx32Trim :=
    { ema := trm.extractLsb' 13 3, emaw := trm.extractLsb' 8 2
    , emas := trm.extractLsb' 7 1, wabl := trm.extractLsb' 6 1
    , wablm := trm.extractLsb' 3 2, rawl := trm.extractLsb' 2 1
    , rawlm := trm.extractLsb' 0 2, ret1n := 1#1 }
  have himemTrimEq : Bioram1kx32Trim.ofQ imemTrimQ = imemTrim := by
    rw [himemTrimQ]; dsimp only [mkBioramTrim, QEExpr.interp, QExpr.interp, QUnop.interp,
      QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct, imemTrim]; rfl
  dsimp only [P, QEExpr.interp, QExpr.interp, QPath.upd, QPath.plug, QType.structUpdAt,
    QType.default, QType.defaultStruct, CoreSliceOut.qtype, CoreSliceOut.ofQ, stepCoreSliceEval]
  rw [hcNextEq, hpcNextEq, himemNextEq, hcOutEq, hpcOutEq, himemOutEq, himemTrimEq,
    PicoRv32Out.ofQ_toQ, PerCoreGlueOut.ofQ_toQ, ImemRamOut.ofQ_toQ]

/-- Closed-loop single-core hardware state: `qPicoRv32` (`1,202` FF) + `qPerCoreGlue` (`192` FF) +
`qImemRam` (`32` FF) + external synchronous `bioram1kx32` (`1024 × 32` SRAM with 1-cycle
registered `q`). -/
structure CoreSliceLocalState where
  coreSt : PicoRv32State
  pcSt : PerCoreGlueState
  imemSt : ImemRamState
  ram : Bioram1kx32State

/-- Functional (non-ATPG, non-reset) per-cycle host/clock pins into a single core slice. -/
structure CoreSliceHostPins where
  tick_aclk_neg : BitVec 1 := 0#1
  ctl_action_sync : BitVec 1 := 0#1
  en : BitVec 1 := 1#1
  clkdiv_restart : BitVec 1 := 0#1
  use_extclk_aclk : BitVec 1 := 0#1
  extclk_gpio : BitVec 5 := 0#5
  gpio_in_sync1 : BitVec 32 := 0#32
  penable : BitVec 1 := 0#1
  apbs_imem : ApbSlaveIn :=
    { psel := 0#1, paddr := 0#12, penable := 0#1, pwrite := 0#1, pwdata := 0#32 }
  rbif_ramtrm : BitVec 16 := 0#16
  dma_ready : BitVec 1 := 0#1
  dma_owner : BitVec 2 := 0#2
  dma_rdata : BitVec 32 := 0#32

/-- Assemble `CoreSliceIn` for active functional `aclk` edge (`tick_aclk = 1, reset_n = 1,
a_restart = 0, cmatpg = 0`) from `CoreSliceLocalState` and peripheral state `shared`. -/
@[expose] def mkCoreSliceLocalIn (cid : CoreId) (s : CoreSliceLocalState)
    (shared : BioSharedState) (pins : CoreSliceHostPins) : CoreSliceIn :=
  { core_id := BitVec.ofNat 2 cid.val, tick_aclk := 1#1, tick_aclk_neg := pins.tick_aclk_neg
  , reset_n := 1#1, cmatpg := 0#1, ctl_action_sync := pins.ctl_action_sync, en := pins.en
  , clkdiv_restart := pins.clkdiv_restart, a_restart := 0#1
  , use_extclk_aclk := pins.use_extclk_aclk, extclk_gpio_aclk := pins.extclk_gpio
  , gpio_in_sync1 := pins.gpio_in_sync1, gpio_in_maybe_snapped := shared.gpio.visibleInPins
  , aggregated_events := shared.aggregatedEvents, penable := pins.penable
  , regfifo_rdata_0 := (shared.fifos.get ⟨0, by decide⟩).peek
  , regfifo_rdata_1 := (shared.fifos.get ⟨1, by decide⟩).peek
  , regfifo_rdata_2 := (shared.fifos.get ⟨2, by decide⟩).peek
  , regfifo_rdata_3 := (shared.fifos.get ⟨3, by decide⟩).peek
  , regfifo_readable := mkFifoFlags4 (fun i => (shared.fifos.get i).readable)
  , regfifo_writable := mkFifoFlags4 (fun i => (shared.fifos.get i).writable)
  , apbs_imem := pins.apbs_imem, rbif_ramtrm := pins.rbif_ramtrm, imem_rb_q := s.ram.q
  , dma_ready := pins.dma_ready, dma_owner := pins.dma_owner, dma_rdata := pins.dma_rdata
  , coreSt := s.coreSt, pcGlueSt := s.pcSt, imemSt := s.imemSt }

/-- Single-cycle closed-loop step of fabricated `BioBdmaWiring.stepCoreSliceFn` coupled with
synchronous `ImemRam.bioram1kx32Step` (and shared peripheral device updates). -/
@[expose] def stepCoreSliceClosedLoop (cid : CoreId) (s : CoreSliceLocalState)
    (shared : BioSharedState) (pins : CoreSliceHostPins) :
    CoreSliceLocalState × BioSharedState × CoreSliceOut :=
  let out := CoreSliceOut.ofQ ((stepCoreSliceFn QType.interp QType.interpFn).interp
    (mkCoreSliceLocalIn cid s shared pins).toQ)
  let (ram', _) := bioram1kx32Step s.ram out.imemOut.mem
  let sh' := applyHwOutToShared cid shared out.coreOut
    (out.pcGlueOut.stall != 0#1) (out.pcGlueOut.merged_mem_ready != 0#1)
  ({ coreSt := out.coreSt, pcSt := out.pcGlueSt, imemSt := out.imemSt, ram := ram' }, sh', out)

/-- Extract the architectural `BioCoreEnv` observed by core `cid` from `PerCoreGlueState`. -/
@[expose] def sliceEnvOf (pcSt : PerCoreGlueState) : BioCoreEnv :=
  { clkCount := pcSt.core_clk_count, quantum := pcSt.quantum != 0#1 }

/-- Local `REGISTER_RAM` `mem_ready` Boolean generated by `PerCoreGlue` on `s`. -/
@[expose] def sliceLocalMemReady (s : CoreSliceLocalState) : Bool :=
  (s.pcSt.mem_valid_d != 0#1) && (s.pcSt.dead_cycle == 0#1) && (s.coreSt.core.mem.mem_valid != 0#1)

/-- Bit-mask equality: `bioram1kx32Step` byte-mask merge equals `BioIsa.mergeWordMask`. -/
theorem bioram_writeMask_eq_mergeWordMask (old d : BitVec 32) (wstrb : BitVec 4) :
    let writeMask := ~~~expandByteMask4 (~~~wstrb)
    (d &&& writeMask) ||| (old &&& ~~~writeMask) = mergeWordMask old d wstrb := by
  have hbyte : ∀ (m : BitVec 4) (k : Fin 32),
      (~~~expandByteMask4 (~~~m)).getLsbD k.val = m.getLsbD (k.val / 8) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := hbyte wstrb ⟨i, hi⟩
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  have hnb : (!(expandByteMask4 (~~~wstrb)).getLsbD i) = wstrb.getLsbD (i / 8) := by
    simpa [BitVec.getLsbD_not, hi] using hb
  rw [hnb]
  unfold mergeWordMask
  have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hcases with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show i / 8 = 0 by omega]
    simp only [BitVec.getLsbD_append, show i < 24 by omega, show i < 16 by omega, h, ↓reduceIte]
    cases wstrb.getLsbD 0 <;> simp [h]
  · rw [show i / 8 = 1 by omega]
    simp only [BitVec.getLsbD_append, show i < 24 by omega, show i < 16 by omega,
      show ¬(i < 8) by omega, ↓reduceIte]
    cases wstrb.getLsbD 1 <;> simp [show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  · rw [show i / 8 = 2 by omega]
    simp only [BitVec.getLsbD_append, show i < 24 by omega, show ¬(i < 16) by omega, ↓reduceIte]
    cases wstrb.getLsbD 2 <;> simp [show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
  · rw [show i / 8 = 3 by omega]
    simp only [BitVec.getLsbD_append, show ¬(i < 24) by omega, ↓reduceIte]
    cases wstrb.getLsbD 3 <;> simp [show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]

/-- Idempotence of masked word write (`mergeWordMask` applied twice with the same `(d, wstrb)`):
proves that `PerCoreGlue`'s ungated `imem_wr_n` writing on both store wait cycle 1 and store
commit cycle 2 produces the exact single-write architectural result. -/
theorem mergeWordMask_idem (old d : BitVec 32) (wstrb : BitVec 4) :
    mergeWordMask (mergeWordMask old d wstrb) d wstrb = mergeWordMask old d wstrb := by
  rw [← bioram_writeMask_eq_mergeWordMask, ← bioram_writeMask_eq_mergeWordMask]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases d.getLsbD i <;> cases old.getLsbD i <;>
    cases (expandByteMask4 (~~~wstrb)).getLsbD i <;> rfl

private theorem memCombEval_rdata_irrel_not_ready (rstn br : BitVec 1) (m : PicoMemState)
    (np : BitVec 31) (op1 op2 rd1 rd2 : BitVec 32) :
    let mc1 := memCombEval
      { resetn := rstn, mem := m, next_pc_hi := np, reg_op1 := op1, reg_op2 := op2
      , latched_branch := br, mem_ready := 0#1, mem_rdata := rd1 }
    let mc2 := memCombEval
      { resetn := rstn, mem := m, next_pc_hi := np, reg_op1 := op1, reg_op2 := op2
      , latched_branch := br, mem_ready := 0#1, mem_rdata := rd2 }
    mc1.clear_prefetched_high_word = mc2.clear_prefetched_high_word ∧
    mc1.mem_la_firstword = mc2.mem_la_firstword ∧
    mc1.mem_la_use_prefetched_high_word = mc2.mem_la_use_prefetched_high_word ∧
    mc1.mem_xfer = mc2.mem_xfer ∧ mc1.mem_done = mc2.mem_done ∧
    mc1.mem_la_read = mc2.mem_la_read ∧ mc1.mem_la_write = mc2.mem_la_write ∧
    mc1.mem_la_addr = mc2.mem_la_addr ∧ mc1.mem_la_wdata = mc2.mem_la_wdata ∧
    mc1.mem_la_wstrb = mc2.mem_la_wstrb ∧ mc1.mem_rdata_latched = mc2.mem_rdata_latched := by
  dsimp only [memCombEval]
  simp only [QuartzSimp.bv1_zero_ne_zero, Bool.and_false, Bool.false_or]
  generalize ((((m.mem_do_prefetch != 0#1) || (m.mem_do_rinst != 0#1)) &&
    (np.extractLsb' 0 1 != 0#1) && !(m.mem_la_secondword != 0#1)) &&
    (m.prefetched_high_word != 0#1) &&
    !((if (br != 0#1) || !(rstn != 0#1) then 1#1
       else if !(m.prefetched_high_word != 0#1) then 0#1
       else m.clear_prefetched_high_word_q) != 0#1)) = usePhw
  cases usePhw <;> simp

private theorem stepMemIfEval_rdata_irrel_not_ready (rstn trap br : BitVec 1) (m : PicoMemState)
    (np : BitVec 31) (op1 op2 rd1 rd2 : BitVec 32)
    (nws : BitVec 2) (npr nri nrd nwr : BitVec 1)
    (hnotPhw1 : m.mem_state = 1#2 → m.prefetched_high_word = 0#1) :
    let mc1 := memCombEval
      { resetn := rstn, mem := m, next_pc_hi := np, reg_op1 := op1, reg_op2 := op2
      , latched_branch := br, mem_ready := 0#1, mem_rdata := rd1 }
    let mc2 := memCombEval
      { resetn := rstn, mem := m, next_pc_hi := np, reg_op1 := op1, reg_op2 := op2
      , latched_branch := br, mem_ready := 0#1, mem_rdata := rd2 }
    stepMemIfEval
      { resetn := rstn, trap := trap, mem_ready := 0#1, mem_rdata := rd1, mem := m, mc := mc1
      , next_mem_wordsize := nws, next_mem_do_prefetch := npr, next_mem_do_rinst := nri
      , next_mem_do_rdata := nrd, next_mem_do_wdata := nwr } =
    stepMemIfEval
      { resetn := rstn, trap := trap, mem_ready := 0#1, mem_rdata := rd2, mem := m, mc := mc2
      , next_mem_wordsize := nws, next_mem_do_prefetch := npr, next_mem_do_rinst := nri
      , next_mem_do_rdata := nrd, next_mem_do_wdata := nwr } := by
  have hm := memCombEval_rdata_irrel_not_ready rstn br m np op1 op2 rd1 rd2
  dsimp only [stepMemIfEval]
  rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
  by_cases hst1 : m.mem_state = 1#2
  · have hphw0 : m.prefetched_high_word = 0#1 := hnotPhw1 hst1
    have hxfer0 : (memCombEval
      { resetn := rstn, mem := m, next_pc_hi := np, reg_op1 := op1, reg_op2 := op2
      , latched_branch := br, mem_ready := 0#1, mem_rdata := rd2 }).mem_xfer = 0#1 := by
      dsimp only [memCombEval]; simp [hphw0]
    simp [hst1, hxfer0]
  · simp [beq_false_of_ne hst1]

/-- When `mem_ready = 0#1` and `cpu_state ≠ cpuStateLdmem` (and `mem_state ≠ 1#2` or
`prefetched_high_word = 0#1`), `picoRv32EvalStep` is completely independent of `inp.mem_rdata`. -/
theorem picoRv32EvalStep_rdata_irrel_of_not_ready (q : PicoRv32State) (inp1 : PicoRv32In)
    (rdata2 : BitVec 32) (hmr0 : inp1.mem_ready = 0#1)
    (hnotLd : q.core.exec.cpu_state ≠ cpuStateLdmem)
    (hnotPhw1 : q.core.mem.mem_state = 1#2 → q.core.mem.prefetched_high_word = 0#1) :
    picoRv32EvalStep q inp1 = picoRv32EvalStep q { inp1 with mem_rdata := rdata2 } := by
  dsimp only [picoRv32EvalStep]; rw [hmr0]
  let wb := wbCombEval { resetn := inp1.resetn, exec := q.core.exec, dec := q.core.dec }
  let np := wb.next_pc_hi
  let regsIn : PicoRegsBioIn :=
    { reset_n := inp1.resetn, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1
    , ren2 := wb.cpuregs_ren2, waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1
    , raddr2 := wb.cpuregs_raddr2, wdata := wb.cpuregs_wdata
    , regfifo_rdata_0 := inp1.regfifo_rdata_0, regfifo_rdata_1 := inp1.regfifo_rdata_1
    , regfifo_rdata_2 := inp1.regfifo_rdata_2, regfifo_rdata_3 := inp1.regfifo_rdata_3
    , gpio_pins := inp1.gpio_pins, aggregated_events := inp1.aggregated_events
    , core_id := inp1.core_id, clk_count := inp1.clk_count }
  let mkMc (rd : BitVec 32) := memCombEval
    { resetn := inp1.resetn, mem := q.core.mem, next_pc_hi := np
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := q.core.exec.latched_branch, mem_ready := 0#1, mem_rdata := rd }
  let mc1 := mkMc inp1.mem_rdata; let mc2 := mkMc rdata2
  have hm : mc1.clear_prefetched_high_word = mc2.clear_prefetched_high_word ∧
      mc1.mem_la_firstword = mc2.mem_la_firstword ∧
      mc1.mem_la_use_prefetched_high_word = mc2.mem_la_use_prefetched_high_word ∧
      mc1.mem_xfer = mc2.mem_xfer ∧ mc1.mem_done = mc2.mem_done ∧
      mc1.mem_la_read = mc2.mem_la_read ∧ mc1.mem_la_write = mc2.mem_la_write ∧
      mc1.mem_la_addr = mc2.mem_la_addr ∧ mc1.mem_la_wdata = mc2.mem_la_wdata ∧
      mc1.mem_la_wstrb = mc2.mem_la_wstrb ∧ mc1.mem_rdata_latched = mc2.mem_rdata_latched :=
    memCombEval_rdata_irrel_not_ready inp1.resetn q.core.exec.latched_branch
      q.core.mem np q.core.exec.reg_op1 q.core.exec.reg_op2 inp1.mem_rdata rdata2
  let mkF (mc : MemCombOut) : StepFsmIn :=
    { resetn := inp1.resetn, exec := q.core.exec, dec := q.core.dec, mem := q.core.mem
    , instr_trap := instrTrapEval q.core.dec
    , alu_out := (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out
    , alu_out_0 := (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out_0
    , mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word
    , cpuregs_rdata1 := (picoRegsBioEvalOut q.cpuregs regsIn).rdata1
    , cpuregs_rdata2 := (picoRegsBioEvalOut q.cpuregs regsIn).rdata2
    , pcpi_mul_wr := (picoFastMulEvalOut q.pcpi_mul).pcpi_wr
    , pcpi_mul_rd := (picoFastMulEvalOut q.pcpi_mul).pcpi_rd
    , pcpi_mul_wait := (picoFastMulEvalOut q.pcpi_mul).pcpi_wait
    , pcpi_mul_ready := (picoFastMulEvalOut q.pcpi_mul).pcpi_ready }
  have hfsmEq : stepCpuFsmEval (mkF mc1) = stepCpuFsmEval (mkF mc2) := by
    dsimp only [mkF]; rw [hm.2.2.2.2.1]
    dsimp only [stepCpuFsmEval, fsmExecMemEval, fsmFetchEval, fsmLdRs1Eval]
    simp [beq_false_of_ne hnotLd]
  have hmemIf : ∀ nws npr nri nrd nwr,
      stepMemIfEval
        { resetn := inp1.resetn, trap := q.core.exec.trap, mem_ready := 0#1
        , mem_rdata := inp1.mem_rdata, mem := q.core.mem, mc := mc1, next_mem_wordsize := nws
        , next_mem_do_prefetch := npr, next_mem_do_rinst := nri, next_mem_do_rdata := nrd
        , next_mem_do_wdata := nwr } =
      stepMemIfEval
        { resetn := inp1.resetn, trap := q.core.exec.trap, mem_ready := 0#1
        , mem_rdata := rdata2, mem := q.core.mem, mc := mc2, next_mem_wordsize := nws
        , next_mem_do_prefetch := npr, next_mem_do_rinst := nri, next_mem_do_rdata := nrd
        , next_mem_do_wdata := nwr } := fun nws npr nri nrd nwr =>
    stepMemIfEval_rdata_irrel_not_ready inp1.resetn q.core.exec.trap q.core.exec.latched_branch
      q.core.mem np q.core.exec.reg_op1 q.core.exec.reg_op2 inp1.mem_rdata rdata2
      nws npr nri nrd nwr hnotPhw1
  have hmc1Eq : memCombEval
      { resetn := inp1.resetn, mem := q.core.mem, next_pc_hi := np
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := 0#1
      , mem_rdata := inp1.mem_rdata } = mc1 := rfl
  have hmc2Eq : memCombEval
      { resetn := inp1.resetn, mem := q.core.mem, next_pc_hi := np
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := 0#1
      , mem_rdata := rdata2 } = mc2 := rfl
  dsimp only [mkF] at hfsmEq
  rw [hmc1Eq, hmc2Eq, hfsmEq, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.2.2.2, hmemIf]

/-- Exact `PicoRv32State` agreement up to the dead `reg_out` register while waiting in
`cpuStateLdmem` (`latched_branch = 0#1`): on a `mem_ready = 0` wait cycle in `cpuStateLdmem`,
`picorv32` unconditionally latches `reg_out := lVal` from the bus before `mem_ready = 1`, where
`reg_out` is neither written back (`inFetch = false`) nor used for `nextPcHi`
(`latched_branch = 0#1`), and is overwritten cleanly on the subsequent `mem_ready = 1` commit
cycle before transitioning to `cpuStateFetch`. -/
@[expose] def PicoStateEqModLdmemRegOut (q1 q2 : PicoRv32State) : Prop :=
  q1 = q2 ∨
  (q1.core.exec.cpu_state = cpuStateLdmem ∧
   q1.core.exec.latched_branch = 0#1 ∧
   ∃ r : BitVec 32,
     q2 = { q1 with core := { q1.core with exec := { q1.core.exec with reg_out := r } } })

private def PicoOutRelLdmem (o1 o2 : PicoRv32Out) : Prop :=
  o1.mem_valid = o2.mem_valid ∧ o1.mem_instr = o2.mem_instr ∧ o1.mem_addr = o2.mem_addr ∧
  o1.mem_wdata = o2.mem_wdata ∧ o1.mem_wstrb = o2.mem_wstrb ∧ o1.mem_la_addr = o2.mem_la_addr ∧
  o1.regfifo_rd = o2.regfifo_rd ∧ o1.quanta_halt = o2.quanta_halt ∧
  o1.stalling_for_event = o2.stalling_for_event ∧ o1.regfifo_wr = 0#4 ∧ o2.regfifo_wr = 0#4 ∧
  o1.gpio_set_valid = 0#1 ∧ o2.gpio_set_valid = 0#1 ∧ o1.gpio_clr_valid = 0#1 ∧
  o2.gpio_clr_valid = 0#1 ∧ o1.gpdir_set_valid = 0#1 ∧ o2.gpdir_set_valid = 0#1 ∧
  o1.gpdir_clr_valid = 0#1 ∧ o2.gpdir_clr_valid = 0#1 ∧ o1.event_set_valid = 0#1 ∧
  o2.event_set_valid = 0#1 ∧ o1.event_clr_valid = 0#1 ∧ o2.event_clr_valid = 0#1

private theorem picoRv32EvalStep_ldmem_mod_regOut (q1 : PicoRv32State) (r : BitVec 32)
    (inp1 : PicoRv32In) (rdata2 : BitVec 32)
    (hrst : inp1.resetn = 1#1)
    (hld : q1.core.exec.cpu_state = cpuStateLdmem)
    (hbr0 : q1.core.exec.latched_branch = 0#1)
    (hcase : inp1.mem_rdata = rdata2 ∨
      (inp1.mem_ready = 0#1 ∧
       (q1.core.mem.mem_state = 1#2 → q1.core.mem.prefetched_high_word = 0#1) ∧
       q1.core.mem.mem_do_rinst = 0#1)) :
    let q2 : PicoRv32State :=
      { q1 with core := { q1.core with exec := { q1.core.exec with reg_out := r } } }
    let ev1 := picoRv32EvalStep q1 inp1
    let ev2 := picoRv32EvalStep q2 { inp1 with mem_rdata := rdata2 }
    PicoStateEqModLdmemRegOut ev1.1 ev2.1 ∧ PicoOutRelLdmem ev1.2 ev2.2 := by
  dsimp only [picoRv32EvalStep]
  let wb1 := wbCombEval { resetn := inp1.resetn, exec := q1.core.exec, dec := q1.core.dec }
  let wb2 := wbCombEval
    { resetn := inp1.resetn, exec := { q1.core.exec with reg_out := r }, dec := q1.core.dec }
  have hwb : wb1.next_pc_hi = q1.core.exec.reg_next_pc_hi ∧
      wb2.next_pc_hi = q1.core.exec.reg_next_pc_hi ∧ wb1.cpuregs_wen = 0#1 ∧
      wb2.cpuregs_wen = 0#1 ∧ wb1.cpuregs_ren1 = 0#1 ∧ wb2.cpuregs_ren1 = 0#1 ∧
      wb1.cpuregs_ren2 = 0#1 ∧ wb2.cpuregs_ren2 = 0#1 ∧ wb1.cpuregs_waddr = wb2.cpuregs_waddr ∧
      wb1.cpuregs_raddr1 = wb2.cpuregs_raddr1 ∧ wb1.cpuregs_raddr2 = wb2.cpuregs_raddr2 := by
    dsimp only [wb1, wb2, wbCombEval]; rw [hld, hbr0]
    simp [cpuStateLdmem, cpuStateFetch, cpuStateLdRs1]
  let mkR (wb : WbCombOut) : PicoRegsBioIn :=
    { reset_n := inp1.resetn, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1
    , ren2 := wb.cpuregs_ren2, waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1
    , raddr2 := wb.cpuregs_raddr2, wdata := wb.cpuregs_wdata
    , regfifo_rdata_0 := inp1.regfifo_rdata_0, regfifo_rdata_1 := inp1.regfifo_rdata_1
    , regfifo_rdata_2 := inp1.regfifo_rdata_2, regfifo_rdata_3 := inp1.regfifo_rdata_3
    , gpio_pins := inp1.gpio_pins, aggregated_events := inp1.aggregated_events
    , core_id := inp1.core_id, clk_count := inp1.clk_count }
  let regsIn1 := mkR wb1; let regsIn2 := mkR wb2
  have hregsNext : picoRegsBioEvalNext q1.cpuregs regsIn1 =
      picoRegsBioEvalNext q1.cpuregs regsIn2 := by
    dsimp only [picoRegsBioEvalNext, regsIn1, regsIn2, mkR]; rw [hwb.2.2.1, hwb.2.2.2.1]; simp
  let ro1 := picoRegsBioEvalOut q1.cpuregs regsIn1; let ro2 := picoRegsBioEvalOut q1.cpuregs regsIn2
  have hro : ro1.rdata1 = ro2.rdata1 ∧ ro1.rdata2 = ro2.rdata2 ∧ ro1.regfifo_rd = ro2.regfifo_rd ∧
      ro1.quanta_halt = ro2.quanta_halt ∧ ro1.stalling_for_event = ro2.stalling_for_event ∧
      ro1.regfifo_wr = 0#4 ∧ ro2.regfifo_wr = 0#4 ∧ ro1.gpio_set_valid = 0#1 ∧
      ro2.gpio_set_valid = 0#1 ∧ ro1.gpio_clr_valid = 0#1 ∧ ro2.gpio_clr_valid = 0#1 ∧
      ro1.gpdir_set_valid = 0#1 ∧ ro2.gpdir_set_valid = 0#1 ∧ ro1.gpdir_clr_valid = 0#1 ∧
      ro2.gpdir_clr_valid = 0#1 ∧ ro1.event_set_valid = 0#1 ∧ ro2.event_set_valid = 0#1 ∧
      ro1.event_clr_valid = 0#1 ∧ ro2.event_clr_valid = 0#1 := by
    dsimp only [ro1, ro2, picoRegsBioEvalOut, regsIn1, regsIn2, mkR]
    rw [hwb.2.2.1, hwb.2.2.2.1, hwb.2.2.2.2.1, hwb.2.2.2.2.2.1, hwb.2.2.2.2.2.2.1,
        hwb.2.2.2.2.2.2.2.1, hwb.2.2.2.2.2.2.2.2.2.1, hwb.2.2.2.2.2.2.2.2.2.2]
    simp [picoRegsBioLookup]
  let mkMc (np : BitVec 31) (rd : BitVec 32) := memCombEval
    { resetn := inp1.resetn, mem := q1.core.mem, next_pc_hi := np, reg_op1 := q1.core.exec.reg_op1
    , reg_op2 := q1.core.exec.reg_op2, latched_branch := q1.core.exec.latched_branch
    , mem_ready := inp1.mem_ready, mem_rdata := rd }
  let mc1 := mkMc wb1.next_pc_hi inp1.mem_rdata; let mc2 := mkMc wb2.next_pc_hi rdata2
  let mkF (ex : PicoExecState) (mc : MemCombOut) (ro : PicoRegsBioOut) : StepFsmIn :=
    { resetn := inp1.resetn, exec := ex, dec := q1.core.dec, mem := q1.core.mem
    , instr_trap := instrTrapEval q1.core.dec
    , alu_out := (picoAluEval q1.core.dec q1.core.exec.reg_op1 q1.core.exec.reg_op2).alu_out
    , alu_out_0 := (picoAluEval q1.core.dec q1.core.exec.reg_op1 q1.core.exec.reg_op2).alu_out_0
    , mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word, cpuregs_rdata1 := ro.rdata1
    , cpuregs_rdata2 := ro.rdata2, pcpi_mul_wr := (picoFastMulEvalOut q1.pcpi_mul).pcpi_wr
    , pcpi_mul_rd := (picoFastMulEvalOut q1.pcpi_mul).pcpi_rd
    , pcpi_mul_wait := (picoFastMulEvalOut q1.pcpi_mul).pcpi_wait
    , pcpi_mul_ready := (picoFastMulEvalOut q1.pcpi_mul).pcpi_ready }
  let mkO (mc : MemCombOut) (ro : PicoRegsBioOut) : PicoRv32Out :=
    { trap := q1.core.exec.trap, mem_valid := q1.core.mem.mem_valid
    , mem_instr := q1.core.mem.mem_instr
    , mem_addr := (q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide)
    , mem_wdata := q1.core.mem.mem_wdata, mem_wstrb := q1.core.mem.mem_wstrb
    , mem_la_read := mc.mem_la_read, mem_la_write := mc.mem_la_write
    , mem_la_addr := mc.mem_la_addr, mem_la_wdata := mc.mem_la_wdata
    , mem_la_wstrb := mc.mem_la_wstrb, regfifo_rd := ro.regfifo_rd
    , regfifo_wdata := ro.regfifo_wdata, regfifo_wr := ro.regfifo_wr
    , quanta_halt := ro.quanta_halt, gpio_set := ro.gpio_set, gpio_clr := ro.gpio_clr
    , gpdir_set := ro.gpdir_set, gpdir_clr := ro.gpdir_clr, gpio_set_valid := ro.gpio_set_valid
    , gpio_clr_valid := ro.gpio_clr_valid, gpdir_set_valid := ro.gpdir_set_valid
    , gpdir_clr_valid := ro.gpdir_clr_valid, stalling_for_event := ro.stalling_for_event
    , event_set := ro.event_set, event_set_valid := ro.event_set_valid
    , event_clr := ro.event_clr, event_clr_valid := ro.event_clr_valid
    , dbg_pc := (q1.core.exec.dbg_pc_hi ++ 0#1).cast (by decide) }
  have mkOut : ∀ (hmla : mc1.mem_la_addr = mc2.mem_la_addr),
      PicoOutRelLdmem (mkO mc1 ro1) (mkO mc2 ro2) := fun hmla =>
    ⟨rfl, rfl, rfl, rfl, rfl, hmla, hro.2.2.1, hro.2.2.2.1, hro.2.2.2.2.1, hro.2.2.2.2.2.1,
      hro.2.2.2.2.2.2.1, hro.2.2.2.2.2.2.2.1, hro.2.2.2.2.2.2.2.2.1, hro.2.2.2.2.2.2.2.2.2.1,
      hro.2.2.2.2.2.2.2.2.2.2.1, hro.2.2.2.2.2.2.2.2.2.2.2.1, hro.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hro.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hro.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hro.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hro.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hro.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hro.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hmc1E : mkMc wb1.next_pc_hi inp1.mem_rdata = mc1 := rfl
  have hmc2E : mkMc wb2.next_pc_hi rdata2 = mc2 := rfl
  let f1 := stepCpuFsmEval (mkF q1.core.exec mc1 ro1)
  let f2 := stepCpuFsmEval (mkF { q1.core.exec with reg_out := r } mc2 ro2)
  have hf1E : stepCpuFsmEval (mkF q1.core.exec mc1 ro1) = f1 := rfl
  have hf2E : stepCpuFsmEval (mkF { q1.core.exec with reg_out := r } mc2 ro2) = f2 := rfl
  dsimp only [wb1, wb2, regsIn1, regsIn2, mkR, ro1, ro2, mkF,
    mkMc] at hmc1E hmc2E hf1E hf2E hregsNext
  rcases hcase with hrdEq | ⟨hmr0, hnotPhw1, hri0⟩
  · have hmcEq : mc1 = mc2 := by dsimp only [mc1, mc2, mkMc]; rw [hwb.1, hwb.2.1, hrdEq]
    have hfsmEq : f1 = f2 := by
      dsimp only [f1, f2, mkF]; rw [hmcEq, hro.1, hro.2.1]
      dsimp only [stepCpuFsmEval, fsmExecMemEval, fsmFetchEval, fsmLdRs1Eval]
      rw [hld]; simp [cpuStateLdmem, cpuStateFetch, cpuStateLdRs1, cpuStateExec, cpuStateStmem,
        cpuStateTrap]
    refine ⟨Or.inl ?_, mkOut (congrArg (·.mem_la_addr) hmcEq)⟩
    change ({ core := _, cpuregs := _, pcpi_mul := _ } : PicoRv32State) = _
    rw [hmc1E, hmc2E, hf1E, hf2E, hfsmEq, hmcEq, hregsNext, hrdEq]
  · have hm : mc1.clear_prefetched_high_word = mc2.clear_prefetched_high_word ∧
        mc1.mem_la_firstword = mc2.mem_la_firstword ∧
        mc1.mem_la_use_prefetched_high_word = mc2.mem_la_use_prefetched_high_word ∧
        mc1.mem_xfer = mc2.mem_xfer ∧ mc1.mem_done = mc2.mem_done ∧
        mc1.mem_la_read = mc2.mem_la_read ∧ mc1.mem_la_write = mc2.mem_la_write ∧
        mc1.mem_la_addr = mc2.mem_la_addr ∧ mc1.mem_la_wdata = mc2.mem_la_wdata ∧
        mc1.mem_la_wstrb = mc2.mem_la_wstrb ∧ mc1.mem_rdata_latched = mc2.mem_rdata_latched := by
      dsimp only [mc1, mc2, mkMc]; rw [hwb.1, hwb.2.1, hmr0]
      exact memCombEval_rdata_irrel_not_ready inp1.resetn q1.core.exec.latched_branch
        q1.core.mem q1.core.exec.reg_next_pc_hi q1.core.exec.reg_op1 q1.core.exec.reg_op2
        inp1.mem_rdata rdata2
    have hlFinF : (!(q1.core.mem.mem_do_prefetch != 0#1) && (mc2.mem_done != 0#1)) = false := by
      by_cases hp : (q1.core.mem.mem_do_prefetch != 0#1) = true
      · simp [hp]
      · have hp0 : (q1.core.mem.mem_do_prefetch != 0#1) = false := Bool.eq_false_iff.mpr hp
        have hmd0 : mc2.mem_done = 0#1 := by
          dsimp only [mc2, mkMc, memCombEval]; rw [hmr0, hri0]; simp [hp0]
        simp [hmd0]
    have hmemIf : ∀ nws npr nri nrd nwr,
        stepMemIfEval
          { resetn := inp1.resetn, trap := q1.core.exec.trap, mem_ready := inp1.mem_ready
          , mem_rdata := inp1.mem_rdata, mem := q1.core.mem, mc := mc1, next_mem_wordsize := nws
          , next_mem_do_prefetch := npr, next_mem_do_rinst := nri, next_mem_do_rdata := nrd
          , next_mem_do_wdata := nwr } =
        stepMemIfEval
          { resetn := inp1.resetn, trap := q1.core.exec.trap, mem_ready := inp1.mem_ready
          , mem_rdata := rdata2, mem := q1.core.mem, mc := mc2, next_mem_wordsize := nws
          , next_mem_do_prefetch := npr, next_mem_do_rinst := nri, next_mem_do_rdata := nrd
          , next_mem_do_wdata := nwr } := fun nws npr nri nrd nwr => by
      dsimp only [mc1, mc2, mkMc]; rw [hwb.1, hwb.2.1, hmr0]
      exact stepMemIfEval_rdata_irrel_not_ready inp1.resetn q1.core.exec.trap
        q1.core.exec.latched_branch q1.core.mem q1.core.exec.reg_next_pc_hi q1.core.exec.reg_op1
        q1.core.exec.reg_op2 inp1.mem_rdata rdata2 nws npr nri nrd nwr hnotPhw1
    have hfsmRel :
        f1.exec.cpu_state = cpuStateLdmem ∧ f1.exec.latched_branch = 0#1 ∧
        f2.exec = { f1.exec with reg_out := f2.exec.reg_out } ∧
        f1.next_mem_wordsize = f2.next_mem_wordsize ∧
        f1.next_mem_do_prefetch = f2.next_mem_do_prefetch ∧
        f1.next_mem_do_rinst = f2.next_mem_do_rinst ∧
        f1.next_mem_do_rdata = f2.next_mem_do_rdata ∧
        f1.next_mem_do_wdata = f2.next_mem_do_wdata ∧
        f1.next_decoder_trigger = f2.next_decoder_trigger ∧
        f1.next_decoder_pseudo = f2.next_decoder_pseudo := by
      dsimp only [f1, f2, mkF, stepCpuFsmEval, fsmExecMemEval, fsmFetchEval, fsmLdRs1Eval]
      rw [hm.2.2.2.2.1, hro.1, hro.2.1, hrst, hld, hbr0]
      simp [cpuStateLdmem, cpuStateFetch, cpuStateLdRs1, cpuStateExec, cpuStateStmem, cpuStateTrap,
        Bool.and_assoc, hlFinF]
    refine ⟨Or.inr ⟨hfsmRel.1, hfsmRel.2.1, f2.exec.reg_out, ?_⟩, mkOut hm.2.2.2.2.2.2.2.1⟩
    rw [hmc1E, hmc2E, hf1E, hf2E, hfsmRel.2.2.1, hfsmRel.2.2.2.1, hfsmRel.2.2.2.2.1,
        hfsmRel.2.2.2.2.2.1, hfsmRel.2.2.2.2.2.2.1, hfsmRel.2.2.2.2.2.2.2.1,
        hfsmRel.2.2.2.2.2.2.2.2.1, hfsmRel.2.2.2.2.2.2.2.2.2, hm.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2, hmemIf, hregsNext]

private def mkSlicePcIn (cid : CoreId) (shared : BioSharedState) (pins : CoreSliceHostPins)
    (ramQ : BitVec 32) (cOut : PicoRv32Out) : PerCoreGlueIn :=
  { core_id := BitVec.ofNat 2 cid.val, reset_n := 1#1, cmatpg := 0#1
  , ctl_action_sync := pins.ctl_action_sync, en := pins.en
  , clkdiv_restart := pins.clkdiv_restart, a_restart := 0#1
  , use_extclk_aclk := pins.use_extclk_aclk, extclk_gpio_aclk := pins.extclk_gpio
  , gpio_in_sync1 := pins.gpio_in_sync1, penable := pins.penable
  , quanta_halt := cOut.quanta_halt, mach_regfifo_rd := cOut.regfifo_rd
  , mach_regfifo_wr := cOut.regfifo_wr
  , regfifo_readable := mkFifoFlags4 (fun i => (shared.fifos.get i).readable)
  , regfifo_writable := mkFifoFlags4 (fun i => (shared.fifos.get i).writable)
  , stalling_for_event := cOut.stalling_for_event
  , apbs_imem_psel := pins.apbs_imem.psel, apbs_imem_pwrite := pins.apbs_imem.pwrite
  , apbs_imem_penable := pins.apbs_imem.penable, apbs_imem_paddr := pins.apbs_imem.paddr
  , apbs_imem_pwdata := pins.apbs_imem.pwdata
  , mem_valid := cOut.mem_valid, mem_addr := cOut.mem_addr, mem_wdata := cOut.mem_wdata
  , mem_wstrb := cOut.mem_wstrb, mem_la_addr := cOut.mem_la_addr
  , ram_rd_data := ramQ, dma_ready := pins.dma_ready, dma_owner := pins.dma_owner
  , dma_rdata := pins.dma_rdata }

private theorem perCoreGlue_stall_eq_hwCoreStall (cid : CoreId) (pcSt : PerCoreGlueState)
    (shared : BioSharedState) (pins : CoreSliceHostPins) (ramQ : BitVec 32) (cOut : PicoRv32Out)
    (hEn : pcSt.en_sync = 1#1) :
    ((PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn pcSt.toQ
        (mkSlicePcIn cid shared pins ramQ cOut).toQ).2).stall != 0#1) =
    hwCoreStall shared
      { clkCount := pcSt.core_clk_count, quantum := pcSt.quantum != 0#1 } cOut := by
  rw [perCoreGlue_proj_stall]; dsimp only [mkSlicePcIn]; rw [hEn]
  have hbv4 : ∀ x : BitVec 4,
      BitVec.ofBool (BitVec.ofBool (x == 0#4) == 0#1) = BitVec.ofBool (x != 0#4) := by decide
  have hbv1_or : ∀ a b : BitVec 1, ((a ||| b) != 0#1) = ((a != 0#1) || (b != 0#1)) := by decide
  have hbv1_ofB : ∀ b : Bool, (BitVec.ofBool b != 0#1) = b := by decide
  have hqh : ∀ a b : BitVec 1,
      ((a &&& BitVec.ofBool (b == 0#1)) != 0#1) = ((a != 0#1) && !(b != 0#1)) := by decide
  simp only [show ((1#1 : BitVec 1) == 0#1) = false from rfl, BitVec.ofBool_false,
    hbv4, hbv1_or, hbv1_ofB, hqh, mkFifoFlags4, fifo_stall_mask_eq, hwCoreStall,
    show ((0 : BitVec 1) != 0#1) = false from rfl, Bool.or_false]
  ac_rfl

private theorem perCoreGlue_mergedReady_local (cid : CoreId) (pcSt : PerCoreGlueState)
    (shared : BioSharedState) (pins : CoreSliceHostPins) (ramQ : BitVec 32) (cOut : PicoRv32Out)
    (hExt : pcSt.ext_addr = 0#1) :
    ((PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn pcSt.toQ
        (mkSlicePcIn cid shared pins ramQ cOut).toQ).2).merged_mem_ready != 0#1) =
    ((pcSt.mem_valid_d != 0#1) && (pcSt.dead_cycle == 0#1) && (cOut.mem_valid != 0#1)) := by
  rw [perCoreGlue_proj_mergedReady]; dsimp only [mkSlicePcIn]; rw [hExt]
  simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
  exact (by decide : ∀ a b c : BitVec 1,
    ((a &&& (BitVec.ofBool (b == 0#1) &&& c)) != 0#1) =
      ((a != 0#1) && (b == 0#1) && (c != 0#1))) _ _ _

private theorem bv1_local_mr_eq (a b c : BitVec 1) :
    (a &&& (BitVec.ofBool (b == 0#1) &&& c)) =
      BitVec.ofBool ((a != 0#1) && (b == 0#1) && (c != 0#1)) := by revert a b c; decide

private theorem bv1_clk_en_eq (x : BitVec 1) :
    ((1#1 &&& (BitVec.ofBool (x == 0#1) ||| 0#1)) != 0#1) = !(x != 0#1) := by revert x; decide

/-- **1-Cycle Core-Slice ↔ `stepPicoCore` Bridge (`coreSlice_step_eq_stepPicoCore`):**
On any active functional `aclk` edge (`en_sync = 1, ext_addr = 0, cmatpg = 0, reset_n = 1,
a_restart = 0`), stepping fabricated `BioBdmaWiring.stepCoreSliceFn ⊗ bioram1kx32Step` agrees
EXACTLY with L3 `stepPicoCore cid s.coreSt shared (sliceEnvOf s.pcSt) (sliceLocalMemReady s)`
whenever `s.ram.q` matches `bioReadWord32` on ready reads (or `mem_ready = 0` on non-`ldmem` wait
cycles)! -/
theorem coreSlice_step_eq_stepPicoCore (cid : CoreId) (s : CoreSliceLocalState)
    (shared : BioSharedState) (pins : CoreSliceHostPins)
    (hEn : s.pcSt.en_sync = 1#1) (hExt : s.pcSt.ext_addr = 0#1)
    (hRdata :
      s.ram.q = bioReadWord32 cid shared ((s.coreSt.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) ∨
      (sliceLocalMemReady s = false ∧ s.coreSt.core.exec.cpu_state ≠ cpuStateLdmem ∧
        (s.coreSt.core.mem.mem_state = 1#2 → s.coreSt.core.mem.prefetched_high_word = 0#1))) :
    let (s', sh', out) := stepCoreSliceClosedLoop cid s shared pins
    let mr := sliceLocalMemReady s
    let env := sliceEnvOf s.pcSt
    (s'.coreSt, sh') = stepPicoCore cid s.coreSt shared env mr ∧
    (out.pcGlueOut.merged_mem_ready != 0#1) = mr ∧
    (out.pcGlueOut.stall != 0#1) = hwCoreStall shared env out.coreOut ∧
    s'.pcSt.core_clk_count = s.pcSt.core_clk_count + 1#30 := by
  dsimp only [stepCoreSliceClosedLoop]; rw [stepCoreSliceFn_eq_eval]
  dsimp only [stepCoreSliceEval, mkCoreSliceLocalIn, sliceEnvOf, sliceLocalMemReady]
  rw [hExt]
  simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte,
    show (BitVec.ofBool ((0#1 : BitVec 1) == 0#1) &&& 1#1) ||| 0#1 = 1#1 from rfl]
  have hstepEq :
      picoRv32EvalStep s.coreSt
        { resetn := 1#1
        , mem_ready := s.pcSt.mem_valid_d &&& (BitVec.ofBool (s.pcSt.dead_cycle == 0#1) &&&
            s.coreSt.core.mem.mem_valid)
        , mem_rdata := s.ram.q, regfifo_rdata_0 := (shared.fifos.get ⟨0, by decide⟩).peek
        , regfifo_rdata_1 := (shared.fifos.get ⟨1, by decide⟩).peek
        , regfifo_rdata_2 := (shared.fifos.get ⟨2, by decide⟩).peek
        , regfifo_rdata_3 := (shared.fifos.get ⟨3, by decide⟩).peek
        , gpio_pins := shared.gpio.visibleInPins, aggregated_events := shared.aggregatedEvents
        , core_id := BitVec.ofNat 2 cid.val, clk_count := s.pcSt.core_clk_count } =
      picoRv32EvalStep s.coreSt
        (mkPicoCoreIn cid s.coreSt shared
          { clkCount := s.pcSt.core_clk_count, quantum := s.pcSt.quantum != 0#1 }
          ((s.pcSt.mem_valid_d != 0#1) && (s.pcSt.dead_cycle == 0#1) &&
            (s.coreSt.core.mem.mem_valid != 0#1))) := by
    rw [bv1_local_mr_eq]
    rcases hRdata with hr | ⟨hmrF, hnotLd, hnotPhw1⟩
    · dsimp only [mkPicoCoreIn]; rw [hr]
    · dsimp only [sliceLocalMemReady] at hmrF
      exact picoRv32EvalStep_rdata_irrel_of_not_ready s.coreSt _
        (bioReadWord32 cid shared ((s.coreSt.core.mem.mem_addr_hi ++ 0#2).cast (by decide)))
        (by rw [hmrF]; rfl) hnotLd hnotPhw1
  rw [hstepEq]
  let cIn0 := mkPicoCoreIn cid s.coreSt shared
    { clkCount := s.pcSt.core_clk_count, quantum := s.pcSt.quantum != 0#1 }
    ((s.pcSt.mem_valid_d != 0#1) && (s.pcSt.dead_cycle == 0#1) &&
      (s.coreSt.core.mem.mem_valid != 0#1))
  let pcIn0 := mkSlicePcIn cid shared pins s.ram.q (picoRv32EvalStep s.coreSt cIn0).2
  have hpcClk := perCoreGlue_proj_coreClkEn s.pcSt pcIn0
  have hstallEq := perCoreGlue_stall_eq_hwCoreStall cid s.pcSt shared pins s.ram.q
    (picoRv32EvalStep s.coreSt cIn0).2 hEn
  have hmrOut := perCoreGlue_mergedReady_local cid s.pcSt shared pins s.ram.q
    (picoRv32EvalStep s.coreSt cIn0).2 hExt
  rw [show (picoRv32EvalStep s.coreSt cIn0).2.mem_valid = s.coreSt.core.mem.mem_valid from rfl]
    at hmrOut
  have hcntOut :
      (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn s.pcSt.toQ pcIn0.toQ).1).core_clk_count =
      s.pcSt.core_clk_count + 1#30 := by
    rw [(perCoreGlue_proj_imemPins s.pcSt pcIn0).2.2.2.2.2.2, hEn]; rfl
  dsimp only [pcIn0, mkSlicePcIn] at hpcClk hstallEq hmrOut hcntOut
  refine ⟨?_, hmrOut, hstallEq,
    by simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte]; exact hcntOut⟩
  rw [stepPicoCore_eq_eval]; dsimp only
  rw [hpcClk, bv1_clk_en_eq, hstallEq, hmrOut]
  cases hwCoreStall shared
      { clkCount := s.pcSt.core_clk_count, quantum := s.pcSt.quantum != 0#1 }
      (picoRv32EvalStep s.coreSt cIn0).2 <;> simp

/-- **Generalized 1-Cycle Core-Slice ↔ `stepPicoCore` Bridge (`coreSlice_step_rel_stepPicoCore`,
closing R122 P2):** Relates `stepCoreSliceClosedLoop` and `stepPicoCore` modulo
`PicoStateEqModLdmemRegOut` across ALL local-IMEM cycles, including `cpuStateLdmem` wait cycles
(`mem_ready = 0` before `bioram1kx32` readback completes, with arbitrary stale `ram.q`). -/
theorem coreSlice_step_rel_stepPicoCore (cid : CoreId) (s : CoreSliceLocalState)
    (q : PicoRv32State) (shared : BioSharedState) (pins : CoreSliceHostPins)
    (hrelQ : PicoStateEqModLdmemRegOut s.coreSt q)
    (hEn : s.pcSt.en_sync = 1#1) (hExt : s.pcSt.ext_addr = 0#1)
    (hRdata :
      s.ram.q = bioReadWord32 cid shared ((s.coreSt.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) ∨
      (sliceLocalMemReady s = false ∧
       (s.coreSt.core.mem.mem_state = 1#2 → s.coreSt.core.mem.prefetched_high_word = 0#1) ∧
       (s.coreSt.core.exec.cpu_state = cpuStateLdmem →
         s.coreSt.core.exec.latched_branch = 0#1 ∧ s.coreSt.core.mem.mem_do_rinst = 0#1))) :
    let (s', sh', _) := stepCoreSliceClosedLoop cid s shared pins
    let (q', shP) := stepPicoCore cid q shared (sliceEnvOf s.pcSt) (sliceLocalMemReady s)
    PicoStateEqModLdmemRegOut s'.coreSt q' ∧ sh' = shP := by
  by_cases hExact :
      s.coreSt = q ∧ (s.ram.q = bioReadWord32 cid shared
          ((s.coreSt.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) ∨
        s.coreSt.core.exec.cpu_state ≠ cpuStateLdmem)
  · rcases hExact with ⟨rfl, h1⟩
    have hRd' : s.ram.q = bioReadWord32 cid shared
          ((s.coreSt.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) ∨
        (sliceLocalMemReady s = false ∧ s.coreSt.core.exec.cpu_state ≠ cpuStateLdmem ∧
          (s.coreSt.core.mem.mem_state = 1#2 → s.coreSt.core.mem.prefetched_high_word = 0#1)) := by
      rcases h1 with hr | hne
      · exact Or.inl hr
      · rcases hRdata with hr | ⟨hmrF, hphw, _⟩
        · exact Or.inl hr
        · exact Or.inr ⟨hmrF, hne, hphw⟩
    have hall := coreSlice_step_eq_stepPicoCore cid s shared pins hEn hExt hRd'
    rcases hs : stepCoreSliceClosedLoop cid s shared pins with ⟨s', sh', out⟩
    rcases hp : stepPicoCore cid s.coreSt shared (sliceEnvOf s.pcSt) (sliceLocalMemReady s) with
      ⟨q', shP⟩
    rw [hs] at hall; dsimp only at hall ⊢; rw [hp] at hall
    rcases Prod.mk.inj hall.1 with ⟨hq', hsh'⟩; exact ⟨Or.inl hq', hsh'⟩
  · have hld : s.coreSt.core.exec.cpu_state = cpuStateLdmem := by
      by_cases h : s.coreSt.core.exec.cpu_state = cpuStateLdmem
      · exact h
      · rcases hrelQ with rfl | ⟨hld', _, _⟩
        · exact False.elim (hExact ⟨rfl, Or.inr h⟩)
        · exact False.elim (h hld')
    have ⟨hbr0, r, hqEq⟩ : s.coreSt.core.exec.latched_branch = 0#1 ∧ ∃ r : BitVec 32,
        q = { s.coreSt with core := { s.coreSt.core with exec :=
          { s.coreSt.core.exec with reg_out := r } } } := by
      rcases hrelQ with rfl | ⟨_, hbr, r, hq⟩
      · rcases hRdata with hr | ⟨_, _, hldInv⟩
        · exact False.elim (hExact ⟨rfl, Or.inl hr⟩)
        · exact ⟨(hldInv hld).1, s.coreSt.core.exec.reg_out, by cases s.coreSt; rfl⟩
      · exact ⟨hbr, r, hq⟩
    subst hqEq
    dsimp only [stepCoreSliceClosedLoop]; rw [stepCoreSliceFn_eq_eval, stepPicoCore_eq_eval]
    dsimp only [stepCoreSliceEval, mkCoreSliceLocalIn, sliceEnvOf, sliceLocalMemReady]
    rw [hExt]
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte,
      show (BitVec.ofBool ((0#1 : BitVec 1) == 0#1) &&& 1#1) ||| 0#1 = 1#1 from rfl]
    let cInSlice : PicoRv32In :=
      { resetn := 1#1
      , mem_ready := BitVec.ofBool ((s.pcSt.mem_valid_d != 0#1) && (s.pcSt.dead_cycle == 0#1) &&
          (s.coreSt.core.mem.mem_valid != 0#1))
      , mem_rdata := s.ram.q, regfifo_rdata_0 := (shared.fifos.get ⟨0, by decide⟩).peek
      , regfifo_rdata_1 := (shared.fifos.get ⟨1, by decide⟩).peek
      , regfifo_rdata_2 := (shared.fifos.get ⟨2, by decide⟩).peek
      , regfifo_rdata_3 := (shared.fifos.get ⟨3, by decide⟩).peek
      , gpio_pins := shared.gpio.visibleInPins, aggregated_events := shared.aggregatedEvents
      , core_id := BitVec.ofNat 2 cid.val, clk_count := s.pcSt.core_clk_count }
    let rdata2 := bioReadWord32 cid shared ((s.coreSt.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
    have hcase : cInSlice.mem_rdata = rdata2 ∨ (cInSlice.mem_ready = 0#1 ∧
        (s.coreSt.core.mem.mem_state = 1#2 → s.coreSt.core.mem.prefetched_high_word = 0#1) ∧
        s.coreSt.core.mem.mem_do_rinst = 0#1) := by
      rcases hRdata with hr | ⟨hmrF, hphw, hldInv⟩
      · exact Or.inl hr
      · dsimp only [sliceLocalMemReady] at hmrF
        exact Or.inr ⟨by dsimp only [cInSlice]; rw [hmrF]; rfl, hphw, (hldInv hld).2⟩
    have ⟨hStRel, hMv, hMi, hMa, hMw, hMs, _, hFrd, hQh, hSe, hFw1, hFw2, hGs1, hGs2, hGc1, hGc2,
        hDs1, hDs2, hDc1, hDc2, hEs1, hEs2, hEc1, hEc2⟩ :=
      picoRv32EvalStep_ldmem_mod_regOut s.coreSt r cInSlice rdata2 rfl hld hbr0 hcase
    have hcInMk : mkPicoCoreIn cid
          { s.coreSt with core := { s.coreSt.core with exec :=
            { s.coreSt.core.exec with reg_out := r } } }
          shared { clkCount := s.pcSt.core_clk_count, quantum := s.pcSt.quantum != 0#1 }
          ((s.pcSt.mem_valid_d != 0#1) && (s.pcSt.dead_cycle == 0#1) &&
            (s.coreSt.core.mem.mem_valid != 0#1)) = { cInSlice with mem_rdata := rdata2 } := rfl
    rw [bv1_local_mr_eq]
    let pcIn0 := mkSlicePcIn cid shared pins s.ram.q (picoRv32EvalStep s.coreSt cInSlice).2
    have hpcClk := perCoreGlue_proj_coreClkEn s.pcSt pcIn0
    have hstallEq :
        ((PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn s.pcSt.toQ pcIn0.toQ).2).stall != 0#1) =
        hwCoreStall shared { clkCount := s.pcSt.core_clk_count, quantum := s.pcSt.quantum != 0#1 }
          (picoRv32EvalStep { s.coreSt with core := { s.coreSt.core with exec :=
            { s.coreSt.core.exec with reg_out := r } } }
            { cInSlice with mem_rdata := rdata2 }).2 := by
      rw [perCoreGlue_stall_eq_hwCoreStall cid s.pcSt shared pins s.ram.q _ hEn]
      dsimp only [hwCoreStall]; rw [hFrd, hQh, hSe, hFw1, hFw2]
    have hmr1 := perCoreGlue_mergedReady_local cid s.pcSt shared pins s.ram.q
      (picoRv32EvalStep s.coreSt cInSlice).2 hExt
    rw [show (picoRv32EvalStep s.coreSt cInSlice).2.mem_valid = s.coreSt.core.mem.mem_valid
      from rfl] at hmr1
    have hApplyEq : ∀ (st mr : Bool),
        applyHwOutToShared cid shared (picoRv32EvalStep s.coreSt cInSlice).2 st mr =
        applyHwOutToShared cid shared (picoRv32EvalStep { s.coreSt with core :=
          { s.coreSt.core with exec := { s.coreSt.core.exec with reg_out := r } } }
          { cInSlice with mem_rdata := rdata2 }).2 st mr := fun st mr => by
      dsimp only [applyHwOutToShared, applyHwWriteOutputsFromCore]
      rw [hMv, hMi, hMs, hMa, hMw, hFrd, hFw1, hFw2, hGs1, hGs2, hGc1, hGc2, hDs1, hDs2, hDc1,
          hDc2, hEs1, hEs2, hEc1, hEc2]; simp
    dsimp only [pcIn0, mkSlicePcIn, cInSlice] at hpcClk hstallEq hmr1 hStRel hApplyEq hcInMk
    change PicoStateEqModLdmemRegOut _ _ ∧ _
    rw [hcInMk, hpcClk, bv1_clk_en_eq, hstallEq, hmr1]
    refine ⟨?_, hApplyEq _ _⟩
    cases hwCoreStall shared
        { clkCount := s.pcSt.core_clk_count, quantum := s.pcSt.quantum != 0#1 }
        (picoRv32EvalStep { s.coreSt with core := { s.coreSt.core with exec :=
          { s.coreSt.core.exec with reg_out := r } } } { cInSlice with mem_rdata := rdata2 }).2
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]; exact hStRel
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = false from rfl]
      exact Or.inr ⟨hld, hbr0, r, rfl⟩

/-- **Local-IMEM `REGISTER_RAM` 2-Cycle Readiness Lemma (`coreSlice_local_imem_two_cycle_ready`):**
Whenever `qPicoRv32` holds a local-IMEM bus request (`mem_valid = 1#1`) and `PerCoreGlue` currently
deasserts `mem_ready` (`mem_valid_d = 0 ∨ dead_cycle = 1`, wait cycle 1), stepping
`stepCoreSliceClosedLoop` once latches `bioram1kx32.q := s.ram.mem (mem_addr_hi[9:0])`, sets
`pcSt'.mem_valid_d = 1#1, dead_cycle = 0#1`, and guarantees `sliceLocalMemReady s' = true` on the
very next cycle whenever `mem_valid` remains `1#1`! -/
theorem coreSlice_local_imem_two_cycle_ready (cid : CoreId) (s : CoreSliceLocalState)
    (shared : BioSharedState) (pins : CoreSliceHostPins)
    (hEn : s.pcSt.en_sync = 1#1) (hExt : s.pcSt.ext_addr = 0#1)
    (hKeepEn : pins.ctl_action_sync = 0#1 ∨ pins.en = 1#1)
    (hVal1 : s.coreSt.core.mem.mem_valid = 1#1) (hWait : sliceLocalMemReady s = false)
    (hLocalLa : (stepCoreSliceClosedLoop cid s shared pins).2.2.coreOut.mem_la_addr.extractLsb' 28 4
      = 0#4) :
    let (s', _, _) := stepCoreSliceClosedLoop cid s shared pins
    s'.pcSt.en_sync = 1#1 ∧ s'.pcSt.ext_addr = 0#1 ∧ s'.pcSt.mem_valid_d = 1#1 ∧
    s'.pcSt.dead_cycle = 0#1 ∧
    s'.ram.q = s.ram.mem (s.coreSt.core.mem.mem_addr_hi.extractLsb' 0 10) ∧
    (s'.coreSt.core.mem.mem_valid = 1#1 → sliceLocalMemReady s' = true) := by
  dsimp only [stepCoreSliceClosedLoop] at hLocalLa ⊢
  rw [stepCoreSliceFn_eq_eval] at hLocalLa ⊢
  dsimp only [stepCoreSliceEval, mkCoreSliceLocalIn, imemRamStepSpec, bioram1kx32Step,
    sliceLocalMemReady] at hLocalLa hWait ⊢
  let cIn0 : PicoRv32In :=
    { resetn := (BitVec.ofBool ((0#1 : BitVec 1) == 0#1) &&& 1#1) ||| 0#1
    , mem_ready := if s.pcSt.ext_addr != 0#1 then
        pins.dma_ready &&& BitVec.ofBool (pins.dma_owner == BitVec.ofNat 2 cid.val)
      else s.pcSt.mem_valid_d &&&
        (BitVec.ofBool (s.pcSt.dead_cycle == 0#1) &&& s.coreSt.core.mem.mem_valid)
    , mem_rdata := if s.pcSt.ext_addr != 0#1 then pins.dma_rdata
      else if (0#1 : BitVec 1) != 0#1 then s.imemSt.undft_q else s.ram.q
    , regfifo_rdata_0 := (shared.fifos.get ⟨0, by decide⟩).peek
    , regfifo_rdata_1 := (shared.fifos.get ⟨1, by decide⟩).peek
    , regfifo_rdata_2 := (shared.fifos.get ⟨2, by decide⟩).peek
    , regfifo_rdata_3 := (shared.fifos.get ⟨3, by decide⟩).peek
    , gpio_pins := shared.gpio.visibleInPins, aggregated_events := shared.aggregatedEvents
    , core_id := BitVec.ofNat 2 cid.val, clk_count := s.pcSt.core_clk_count }
  let pcIn0 := mkSlicePcIn cid shared pins
    (if (0#1 : BitVec 1) != 0#1 then s.imemSt.undft_q else s.ram.q)
    (picoRv32EvalStep s.coreSt cIn0).2
  let pcRes := qPerCoreGlue.stepFn s.pcSt.toQ pcIn0.toQ
  have hpc := perCoreGlue_proj_imemPins s.pcSt pcIn0
  have hcMv : (picoRv32EvalStep s.coreSt cIn0).2.mem_valid = 1#1 := hVal1
  have hcMa : ((picoRv32EvalStep s.coreSt cIn0).2.mem_addr).extractLsb' 2 10 =
      s.coreSt.core.mem.mem_addr_hi.extractLsb' 0 10 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((s.coreSt.core.mem.mem_addr_hi ++ 0#2).extractLsb' 2 10).getLsbD i = _
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬(2 + i < 2) by omega, ↓reduceIte, show 2 + i - 2 = i by omega, Nat.zero_add]
  have hmr0 :
      (s.pcSt.mem_valid_d &&& (BitVec.ofBool (s.pcSt.dead_cycle == 0#1) &&& 1#1)) = 0#1 := by
    rw [hVal1] at hWait
    exact (by decide : ∀ a b : BitVec 1, ((a != 0#1) && (b == 0#1) && (1#1 != 0#1)) = false →
      (a &&& (BitVec.ofBool (b == 0#1) &&& 1#1)) = 0#1) _ _ hWait
  have haddr : (PerCoreGlueOut.ofQ pcRes.2).ram_addr =
      s.coreSt.core.mem.mem_addr_hi.extractLsb' 0 10 := by
    rw [hpc.1]; dsimp only [pcIn0, mkSlicePcIn]; rw [hEn, hcMa]; rfl
  have hcen : (PerCoreGlueOut.ofQ pcRes.2).imem_ce_n = 0#1 := by
    rw [hpc.2.1]; dsimp only [pcIn0, mkSlicePcIn]; rw [hEn, hcMv]
    exact (by decide : ∀ x : BitVec 1,
      BitVec.ofBool ((1#1 ||| (x &&& BitVec.ofBool ((1#1 : BitVec 1) == 0#1))) == 0#1) = 0#1) _
  have hen' : (PerCoreGlueState.ofQ pcRes.1).en_sync = 1#1 := by
    rw [hpc.2.2.1]; dsimp only [pcIn0, mkSlicePcIn]; rw [hEn]
    rcases hKeepEn with h | h <;> simp [h]
  have hea : (PerCoreGlueState.ofQ pcRes.1).ext_addr = 0#1 := by
    rw [hpc.2.2.2.1]; dsimp only [pcIn0, mkSlicePcIn]
    rw [show (picoRv32EvalStep s.coreSt cIn0).2.mem_la_addr.extractLsb' 28 4 = 0#4 from hLocalLa]
    rfl
  have hmvd : (PerCoreGlueState.ofQ pcRes.1).mem_valid_d = 1#1 := by
    rw [hpc.2.2.2.2.1]; dsimp only [pcIn0, mkSlicePcIn]; rw [hExt, hcMv]
    exact (by decide : ∀ a b : BitVec 1,
      ((1#1 &&& BitVec.ofBool ((0#1 : BitVec 1) == 0#1)) ||| (a &&& b)) = 1#1) _ _
  have hdc : (PerCoreGlueState.ofQ pcRes.1).dead_cycle = 0#1 := by
    rw [hpc.2.2.2.2.2.1]; dsimp only [pcIn0, mkSlicePcIn]; rw [hcMv, hmr0]
    exact (by decide : ∀ a : BitVec 1, (a &&& 0#1) = 0#1) _
  dsimp only [pcRes, pcIn0, mkSlicePcIn, cIn0] at haddr hcen hen' hea hmvd hdc
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte, haddr, hcen, hen', hea, hmvd, hdc]
  exact ⟨trivial, trivial, trivial, trivial, trivial, fun hv => by rw [hv]; rfl⟩

/-- Run `stepCoreSliceClosedLoop` for `K` consecutive rising `aclk` cycles under host pin stream
`pins : Nat → CoreSliceHostPins`, recording the hardware-generated `(envs, readys)` streams. -/
@[expose] def runCoreSliceClosedLoop (cid : CoreId) (s : CoreSliceLocalState)
    (shared : BioSharedState) (pins : Nat → CoreSliceHostPins) (t0 : Nat) :
    Nat → CoreSliceLocalState × BioSharedState
  | 0 => (s, shared)
  | n + 1 =>
    let (s1, sh1, _) := stepCoreSliceClosedLoop cid s shared (pins t0)
    runCoreSliceClosedLoop cid s1 sh1 pins (t0 + 1) n

/-- Concrete per-cycle `BioCoreEnv` stream generated by `PerCoreGlue` along a closed-loop run. -/
@[expose] def sliceEnvsStream (cid : CoreId) (s : CoreSliceLocalState)
    (shared : BioSharedState) (pins : Nat → CoreSliceHostPins) (t0 : Nat) (t : Nat) : BioCoreEnv :=
  let (st, _) := runCoreSliceClosedLoop cid s shared pins t0 (t - t0)
  sliceEnvOf st.pcSt

/-- Concrete per-cycle `REGISTER_RAM` `mem_ready` stream generated by `PerCoreGlue` along a
closed-loop run. -/
@[expose] def sliceReadysStream (cid : CoreId) (s : CoreSliceLocalState)
    (shared : BioSharedState) (pins : Nat → CoreSliceHostPins) (t0 : Nat) (t : Nat) : Bool :=
  let (st, _) := runCoreSliceClosedLoop cid s shared pins t0 (t - t0)
  sliceLocalMemReady st

private theorem runCoreSliceClosedLoop_add (cid : CoreId) (s : CoreSliceLocalState)
    (shared : BioSharedState) (pins : Nat → CoreSliceHostPins) (t0 a b : Nat) :
    runCoreSliceClosedLoop cid s shared pins t0 (a + b) =
      let (s1, sh1) := runCoreSliceClosedLoop cid s shared pins t0 a
      runCoreSliceClosedLoop cid s1 sh1 pins (t0 + a) b := by
  induction a generalizing s shared t0 with
  | zero => simp [runCoreSliceClosedLoop]
  | succ m ih =>
    simp only [Nat.succ_add, runCoreSliceClosedLoop]
    rw [ih _ _ (t0 + 1), show t0 + 1 + m = t0 + (m + 1) by omega]

/-- Every `CoreBoundaryRel` state is in `cpuStateFetch`, `cpuStateLdRs1`, or `cpuStateTrap`
(never `cpuStateLdmem`), so `PicoStateEqModLdmemRegOut` collapses to exact bit-for-bit equality at
every architectural instruction boundary. -/
theorem coreBoundaryRel_cpuState_ne_ldmem {cid : CoreId} {q : PicoRv32State}
    {core : BioCoreState} {shared : BioSharedState}
    (h : CoreBoundaryRel cid q core shared) :
    q.core.exec.cpu_state ≠ cpuStateLdmem := by
  rcases h with ⟨_, _, hcb⟩ | ⟨_, _, _, hcs, _, _⟩ | ⟨_, _, _, _, _, hcs, _, _, _, _⟩
  · cases hcb with
    | fetchWait _ hcs _ _ _ _ _ => rw [hcs]; decide
    | readyLdRs1 _ hcs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hcs]; decide
    | readyJal _ hcs _ _ _ _ _ => rw [hcs]; decide
    | stalledPureWb _ hcs _ _ _ _ _ _ _ _ => rw [hcs]; decide
  · rw [hcs]; decide
  · rw [hcs]; decide

/-- Active local-IMEM cycle condition for `CoreSliceLocalState`: `en_sync = 1`, `ext_addr = 0`,
and either `ram.q` matches `bioReadWord32` or `mem_ready = 0` with valid wait-cycle state
(permitting arbitrary stale `ram.q` on `cpuStateLdmem` local-RAM load wait cycles). -/
@[expose] def CoreSliceLocalCycleOk (cid : CoreId) (s : CoreSliceLocalState)
    (sh : BioSharedState) : Prop :=
  s.pcSt.en_sync = 1#1 ∧ s.pcSt.ext_addr = 0#1 ∧
  (s.ram.q = bioReadWord32 cid sh ((s.coreSt.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) ∨
    (sliceLocalMemReady s = false ∧
     (s.coreSt.core.mem.mem_state = 1#2 → s.coreSt.core.mem.prefetched_high_word = 0#1) ∧
     (s.coreSt.core.exec.cpu_state = cpuStateLdmem →
       s.coreSt.core.exec.latched_branch = 0#1 ∧ s.coreSt.core.mem.mem_do_rinst = 0#1)))

/-- **Multi-Cycle Closed-Loop Core-Slice ↔ `runPicoCoreStream` Simulation
(`coreSlice_imem_refines_stepPicoCore_stream`, R122 P2 relaxed for local-RAM loads):**
Over ANY `K` rising `aclk` cycles satisfying `CoreSliceLocalCycleOk` (including `cpuStateLdmem`
local-RAM load wait cycles with arbitrary stale `ram.q`), `stepCoreSliceFn ⊗ bioram1kx32Step`
matches `runPicoCoreStream` modulo `PicoStateEqModLdmemRegOut`, and agrees **bit-for-bit**
outside `cpuStateLdmem` (in particular at every `CoreBoundaryRel` boundary)! -/
theorem coreSlice_imem_refines_stepPicoCore_stream (cid : CoreId) (s0 : CoreSliceLocalState)
    (sh0 : BioSharedState) (pins : Nat → CoreSliceHostPins) (t0 K : Nat)
    (hLocal : ∀ j < K,
      let (sj, shj) := runCoreSliceClosedLoop cid s0 sh0 pins t0 j
      CoreSliceLocalCycleOk cid sj shj) :
    let (sK, shK) := runCoreSliceClosedLoop cid s0 sh0 pins t0 K
    let (qK, shP) := runPicoCoreStream cid s0.coreSt sh0
      (sliceEnvsStream cid s0 sh0 pins t0) (sliceReadysStream cid s0 sh0 pins t0) t0 K
    PicoStateEqModLdmemRegOut sK.coreSt qK ∧ shK = shP ∧
    (qK.core.exec.cpu_state ≠ cpuStateLdmem → sK.coreSt = qK) := by
  have hmain :
      let (sK, shK) := runCoreSliceClosedLoop cid s0 sh0 pins t0 K
      let (qK, shP) := runPicoCoreStream cid s0.coreSt sh0
        (sliceEnvsStream cid s0 sh0 pins t0) (sliceReadysStream cid s0 sh0 pins t0) t0 K
      PicoStateEqModLdmemRegOut sK.coreSt qK ∧ shK = shP := by
    induction K with
    | zero => exact ⟨Or.inl rfl, rfl⟩
    | succ m ih =>
      have hPrev := ih (fun j hj => hLocal j (by omega))
      dsimp only at hPrev ⊢; rw [runPicoCoreStream_add, runCoreSliceClosedLoop_add]
      dsimp only; rw [runPicoCoreStream_one]
      rcases hm : runCoreSliceClosedLoop cid s0 sh0 pins t0 m with ⟨sm, shm⟩
      rcases hp : runPicoCoreStream cid s0.coreSt sh0
        (sliceEnvsStream cid s0 sh0 pins t0) (sliceReadysStream cid s0 sh0 pins t0) t0 m with
        ⟨qm, shPm⟩
      rw [hm, hp] at hPrev; rcases hPrev with ⟨hrelM, rfl⟩
      have hLocM := hLocal m (by omega); rw [hm] at hLocM
      have hEnvM : sliceEnvsStream cid s0 sh0 pins t0 (t0 + m) = sliceEnvOf sm.pcSt := by
        unfold sliceEnvsStream; rw [Nat.add_sub_cancel_left, hm]
      have hRdyM : sliceReadysStream cid s0 sh0 pins t0 (t0 + m) = sliceLocalMemReady sm := by
        unfold sliceReadysStream; rw [Nat.add_sub_cancel_left, hm]
      dsimp only [runCoreSliceClosedLoop]; rw [hEnvM, hRdyM]
      exact coreSlice_step_rel_stepPicoCore cid sm qm shm (pins (t0 + m))
        hrelM hLocM.1 hLocM.2.1 hLocM.2.2
  dsimp only at hmain ⊢; refine ⟨hmain.1, hmain.2, fun hne => ?_⟩
  rcases hmain.1 with heq | ⟨hld, _, r, hqEq⟩
  · exact heq
  · rw [hqEq] at hne; exact absurd hld hne

/-- **End-to-End L1 Core-Slice ⊑ `BioMachine` Composed Refinement
(`coreSlice_imem_refines_bioCoreSteps_stream`, R122 P2 relaxed for local-RAM loads):**
Chains `coreSlice_imem_refines_stepPicoCore_stream` with `qPicoRv32_refines_bioCoreSteps_stream`
over `stepCoreSliceFn ⊗ bioram1kx32Step` (supporting arbitrary local-RAM `LW`/`LH`/`LB` wait
cycles) under the concrete `PerCoreGlue`-generated `sliceEnvsStream` and `sliceReadysStream`! -/
theorem coreSlice_imem_refines_bioCoreSteps_stream (cid : CoreId) (s0 : CoreSliceLocalState)
    (core0 : BioCoreState) (sh0 : BioSharedState) (pins : Nat → CoreSliceHostPins) (t0 n : Nat)
    (hlive : BusLive (sliceReadysStream cid s0 sh0 pins t0))
    (hrel : CoreBoundaryRel cid s0.coreSt core0 sh0)
    (hLocalAll : ∀ j,
      let (sj, shj) := runCoreSliceClosedLoop cid s0 sh0 pins t0 j
      CoreSliceLocalCycleOk cid sj shj)
    (Inv : BioCoreState → BioSharedState → Prop) (hInv0 : Inv core0 sh0)
    (hInvPre : ∀ c sh t, Inv c sh →
      StepPrecondStream cid c sh (sliceEnvsStream cid s0 sh0 pins t0 t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (sliceEnvsStream cid s0 sh0 pins t0 tRd).clkCount
        , quantum := (sliceEnvsStream cid s0 sh0 pins t0 tWb).quantum }
      let (c', sh', _) := stepCore cid c sh stepEnv
      Inv c' sh') :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv),
      K ≥ n ∧ stepEnvs.length = n ∧
      StreamSampleAligned (sliceEnvsStream cid s0 sh0 pins t0) t0 K stepEnvs ∧
      let (sK, shK) := runCoreSliceClosedLoop cid s0 sh0 pins t0 K
      let (core', shared') := bioCoreSteps cid core0 sh0 stepEnvs
      shK = shared' ∧ CoreBoundaryRel cid sK.coreSt core' shared' := by
  obtain ⟨K, stepEnvs, q', hK, hlen, halign, hrun, hrel'⟩ :=
    qPicoRv32_refines_bioCoreSteps_stream cid s0.coreSt core0 sh0
      (sliceEnvsStream cid s0 sh0 pins t0) (sliceReadysStream cid s0 sh0 pins t0) t0 n
      hlive hrel Inv hInv0 hInvPre hInvNext
  have hslice := coreSlice_imem_refines_stepPicoCore_stream cid s0 sh0 pins t0 K
    (fun j _ => hLocalAll j)
  dsimp only at hslice hrun ⊢; rw [hrun] at hslice; rcases hslice with ⟨_, hshEq, hqEqFn⟩
  have hqEq : (runCoreSliceClosedLoop cid s0 sh0 pins t0 K).1.coreSt = q' :=
    hqEqFn (coreBoundaryRel_cpuState_ne_ldmem hrel')
  refine ⟨K, stepEnvs, hK, hlen, halign, hshEq, ?_⟩; rw [hqEq]; exact hrel'


end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
