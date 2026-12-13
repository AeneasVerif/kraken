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
# L3 ↔ L1 Core-Slice, BDMA Filter, & `Kraken.RISCV` Stream Bridge
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreSliceBridge`)

Bridges Layer L1 (`Bio.Arch`), Layer L3 (`CoreRefines`), `BioIsa`, and `Kraken.RISCV`:
1. `routeAddr_agrees_evalFilter`: `BioIsa.Memory.routeAddr` ↔ `Axil.Filter.evalFilter` + `Crossbar`.
2. `coreSlice_imem_refines_{stepPicoCore,bioCoreSteps}_stream` &
   `coreSlice_ldmem_refines_stream_nonvacuous`: `stepCoreSliceFn ⊗ bioram1kx32Step` ⊑ `stepPicoCore`
   ⊑ `BioCoreSteps` (including local-RAM `cpuStateLdmem` wait cycles).
3. `kraken_eventually_refines_qPicoRv32_stream` & `_nonvacuous`:
   `Kraken.RISCV.Eventually (byteStep1 Config.rv32imc ...)` → fabricated `qPicoRv32` under
   arbitrary `envs` and `BusLive readys`, preserving BIO devices and `bioOffDmemPreserved`.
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

private theorem aligned_extractLsb'_hi (addr : BitVec 32) {s len : Nat}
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

/-! ## 3. Direct `Kraken.RISCV.Eventually` → Fabricated `qPicoRv32` Stream Bridge -/

/-- Formal unification of `CoreRefines.bioCoreSteps` and `BioIsa.bioCoreRunEnvs` (closing R1 m4 &
R3 Minor 15). -/
theorem bioCoreSteps_eq_bioCoreRunEnvs (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (envs : List BioCoreEnv) :
    bioCoreSteps cid core shared envs = bioCoreRunEnvs cid core shared envs := by
  induction envs generalizing core shared with
  | nil => rfl
  | cons e rest ih =>
    simp only [bioCoreSteps, bioCoreRunEnvs]
    exact ih _ _

/-- Word-level disjointness of a routed BIO address from `dmem`: every canonical byte backing
`bioReadWord32 cid shared addr` lies outside `dmem`, so `bioOffDmemPreserved` preserves
`bioReadWord32 cid _ addr` automatically. -/
@[expose] def BioWordDisjointFromDmem (cfg : FilterConfig) (dmem : Mem 32) (addr : BitVec 32) :
    Prop :=
  match routeAddr cfg addr with
  | .localRam w => ∀ k : Nat, k < 4 → (0#20 ++ w ++ 0#2) + BitVec.ofNat 32 k ∉ dmem
  | .bdmaPeri busAddr _ =>
    ∀ k : Nat, k < 4 → (busAddr.extractLsb' 2 30 ++ 0#2) + BitVec.ofNat 32 k ∉ dmem
  | .bdmaMem busAddr _ =>
    ∀ k : Nat, k < 4 → (busAddr.extractLsb' 2 30 ++ 0#2) + BitVec.ofNat 32 k ∉ dmem
  | .bdmaUnmapped => True

private theorem bioReadWord32_preserved_of_offDmem {cid : CoreId} {dmem : Mem 32}
    {sh1 sh2 : BioSharedState} {addr : BitVec 32}
    (hflt : sh2.filter = sh1.filter)
    (hoff : bioOffDmemPreserved cid dmem sh1 sh2)
    (hdisj : BioWordDisjointFromDmem sh1.filter dmem addr) :
    bioReadWord32 cid sh2 addr = bioReadWord32 cid sh1 addr := by
  unfold bioReadWord32
  unfold BioWordDisjointFromDmem at hdisj
  rw [hflt]
  cases hrt : routeAddr sh1.filter addr with
  | localRam w => rw [hrt] at hdisj; exact hoff.2.1 w hdisj
  | bdmaPeri ba _ => rw [hrt] at hdisj; exact hoff.2.2 (ba.extractLsb' 2 30) hdisj
  | bdmaMem ba _ => rw [hrt] at hdisj; exact hoff.2.2 (ba.extractLsb' 2 30) hdisj
  | bdmaUnmapped => rfl

/-- Static + initial-state stream safety certificate for lifting `Kraken.RISCV.Eventually
(byteStep1 Config.rv32imc img baseAddr)` directly onto fabricated `qPicoRv32` under arbitrary
`BusLive readys` and arbitrary per-cycle `envs : Nat → BioCoreEnv` (closing R5 MAJOR-5 & R122 P1).
Out-of-image conditional branch targets are required to be disjoint from `dmem` (so stores into
`dmem` preserve `NoQuantaRdAt` automatically via `bioOffDmemPreserved`, with zero vacuous
quantification over `dmem` addresses). -/
@[expose] def BioImageStreamSafe (cid : CoreId) (shared : BioSharedState)
    (img : ByteArray) (baseAddr : BitVec 32) (dmem : Mem 32) : Prop :=
  BioImagePureRv32e img baseAddr ∧
  baseAddr.toNat % 4 = 0 ∧
  baseAddr.toNat + img.size + 8 ≤ 2 ^ 32 ∧
  (∀ off : Nat, off < img.size + 8 →
    isFlatBioAddr shared.filter (baseAddr + BitVec.ofNat 32 off)) ∧
  (∀ a : BitVec 32, a ∈ dmem →
    ¬(baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + img.size + 8)) ∧
  (∀ off : Nat, off ≤ img.size → off % 2 = 0 →
    NoQuantaRdAt cid shared (baseAddr + BitVec.ofNat 32 off) ∧
    NoQuantaRdWord
      (0#16 ++ (bioReadWord32 cid shared (baseAddr + BitVec.ofNat 32 off)).extractLsb' 16 16)) ∧
  (∀ (off : Nat) (d : DecodedBioInstr) (k : PicoBranchKind) (rs1 rs2 : Reg) (imm64 : Int64),
    off < img.size → off % 2 = 0 →
    bioDecode (bioFetchHalf cid shared (baseAddr + BitVec.ofNat 32 off))
      (bioFetchWord32 cid shared (baseAddr + BitVec.ofNat 32 off)) = some d →
    d.instr.op = k.toOp rs1 rs2 imm64 →
    let tgt := ((baseAddr + BitVec.ofNat 32 off) + imm64.toBitVec.setWidth 32) &&& ~~~1#32
    ¬(baseAddr.toNat ≤ tgt.toNat ∧ tgt.toNat ≤ baseAddr.toNat + img.size) →
    NoQuantaRdAt cid shared tgt ∧
    BioWordDisjointFromDmem shared.filter dmem tgt ∧
    BioWordDisjointFromDmem shared.filter dmem (tgt + 2#32) ∧
    BioWordDisjointFromDmem shared.filter dmem (tgt + 4#32))

private theorem bv32_and_not3_toNat (x : BitVec 32) :
    (x &&& ~~~3#32).toNat = (x.toNat / 4) * 4 := by
  have hbv : x &&& ~~~3#32 = (x >>> 2) <<< 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    by_cases h2 : 2 ≤ i
    · have h3 : (3#32).getLsbD i = false := by
        have hp : 4 ≤ 2 ^ i :=
          Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) h2)
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit,
          Nat.shiftRight_eq_div_pow, show 3 % 2 ^ 32 = 3 from rfl,
          Nat.div_eq_of_lt (by omega : 3 < 2 ^ i)]; rfl
      simp [h2, h3, show 2 + (i - 2) = i by omega]
    · have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl
      · simp
      · simp
  rw [hbv, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; have := x.isLt; omega

private theorem readWord32_preserved_in_img_margin {cid : CoreId} {img : ByteArray}
    {baseAddr : BitVec 32} {dmem : Mem 32} {sh1 sh2 : BioSharedState}
    (hflt : sh2.filter = sh1.filter)
    (hbal4 : baseAddr.toNat % 4 = 0)
    (hbound : baseAddr.toNat + img.size + 8 ≤ 2 ^ 32)
    (hflat : ∀ off : Nat, off < img.size + 8 →
      isFlatBioAddr sh1.filter (baseAddr + BitVec.ofNat 32 off))
    (hdisj : ∀ a : BitVec 32, a ∈ dmem →
      ¬(baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + img.size + 8))
    (hoff : bioOffDmemPreserved cid dmem sh1 sh2)
    {off : Nat} (hoffLt : off ≤ img.size + 4) :
    bioReadWord32 cid sh2 (baseAddr + BitVec.ofNat 32 off) =
      bioReadWord32 cid sh1 (baseAddr + BitVec.ofNat 32 off) := by
  refine bioReadWord32_preserved_of_offDmem hflt hoff ?_
  let a := baseAddr + BitVec.ofNat 32 off
  have haNat : a.toNat = baseAddr.toNat + off := by
    simp only [a, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hwNat : (a &&& ~~~3#32).toNat = ((baseAddr.toNat + off) / 4) * 4 := by
    rw [bv32_and_not3_toNat, haNat]
  have hOut : ∀ k < 4, (a &&& ~~~3#32) + BitVec.ofNat 32 k ∉ dmem := fun k hk hm =>
    hdisj _ hm (by simp only [BitVec.toNat_add, hwNat, BitVec.toNat_ofNat]; omega)
  have hflatA := hflat off (by omega)
  have hrecon30 : (a &&& ~~~3#32).extractLsb' 2 30 ++ 0#2 = a &&& ~~~3#32 :=
    BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, show (0#2 : BitVec 2).toNat = 0
        from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.or_zero, hwNat,
        show (2 ^ 2 : Nat) = 4 from rfl, show (2 ^ 30 : Nat) = 1073741824 from rfl]; omega)
  unfold BioWordDisjointFromDmem
  rcases hflatA with hloc | hperi | hmem
  · rw [haNat] at hloc
    have htop : (a &&& ~~~3#32).extractLsb' 28 4 = 0#4 :=
      BitVec.eq_of_toNat_eq (by
        simp only [BitVec.extractLsb'_toNat, show (0#4 : BitVec 4).toNat = 0 from rfl,
          Nat.shiftRight_eq_div_pow, hwNat, show (2 ^ 28 : Nat) = 268435456 from rfl,
          show (2 ^ 4 : Nat) = 16 from rfl]; omega)
    have hrt : routeAddr sh1.filter a = .localRam ((a &&& ~~~3#32).extractLsb' 2 10) := by
      unfold routeAddr; dsimp only; rw [htop]; rfl
    rw [hrt]
    have hrecon10 : 0#20 ++ (a &&& ~~~3#32).extractLsb' 2 10 ++ 0#2 = a &&& ~~~3#32 :=
      BitVec.eq_of_toNat_eq (by
        simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat,
          show (0#2 : BitVec 2).toNat = 0 from rfl, show (0#20 : BitVec 20).toNat = 0 from rfl,
          Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.or_zero, Nat.zero_mul, Nat.zero_or,
          hwNat, show (2 ^ 2 : Nat) = 4 from rfl, show (2 ^ 10 : Nat) = 1024 from rfl]; omega)
    intro k hk; rw [hrecon10]; exact hOut k hk
  · rw [hperi]; intro k hk; rw [hrecon30]; exact hOut k hk
  · rw [hmem]; intro k hk; rw [hrecon30]; exact hOut k hk

private theorem bioReadHalf_eq_bytes_s (cid : CoreId) (shared : BioSharedState) {a : BitVec 32}
    (heven : a.getLsbD 0 = false) :
    bioReadHalf cid shared a = bioReadByte cid shared (a + 1#32) ++ bioReadByte cid shared a := by
  have hm2 : a.toNat % 2 = 0 := by
    rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at heven; omega
  have hlt := a.isLt
  have hsw : (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 := BitVec.eq_of_toNat_eq (by
    rw [bv32_and_not3_toNat, bv32_and_not3_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hw : bioReadWord32 cid shared (a + 1#32) = bioReadWord32 cid shared a := by
    unfold bioReadWord32 routeAddr; rw [hsw]
  have hb1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.one_and_eq_mod_two]
    by_cases h0 : (a.toNat / 2) % 2 = 0
    · rw [h0]; rfl
    · rw [show (a.toNat / 2) % 2 = 1 by omega]; rfl
  have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
    simp only [BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat, hb1]
    by_cases h1 : (a.toNat / 2) % 2 = 1
    · rw [decide_eq_true h1]; simp only [↓reduceIte]; omega
    · rw [decide_eq_false h1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
    have hmod : a.toNat % 4 = if a.getLsbD 1 then 2 else 0 := by
      simpa [BitVec.extractLsb'] using hl0
    have ha1 : (a + 1#32).toNat = a.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]; omega
    simp only [BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat, ha1,
      show (2 ^ 2 : Nat) = 4 from rfl]
    cases hb : a.getLsbD 1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hmod ⊢ <;> omega
  unfold bioReadHalf bioReadByte; rw [hw, hl0, hl1]
  cases a.getLsbD 1 <;>
    (simp only [Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
     by_cases h8 : i < 8
     · simp [h8]
     · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
         show 24 + (i - 8) = 16 + i by omega])

private theorem bioFetchHalf_eq_readU16LE_s {cid : CoreId} {shared : BioSharedState}
    {img : ByteArray} {baseAddr pc : BitVec 32} (heven : pc.getLsbD 0 = false)
    (hcode : bioCodeMatchesImage cid shared img baseAddr) (hle : baseAddr.toNat ≤ pc.toNat)
    (h2 : pc.toNat - baseAddr.toNat + 2 ≤ img.size) :
    bioFetchHalf cid shared pc = readU16LE img (pc.toNat - baseAddr.toNat) := by
  have hbo := hcode.1; let off := pc.toNat - baseAddr.toNat
  have hpc0 : baseAddr + BitVec.ofNat 32 off = pc :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hpc1 : baseAddr + BitVec.ofNat 32 (off + 1) = pc + 1#32 :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  unfold bioFetchHalf readU16LE; conv => lhs; rw [bioReadHalf_eq_bytes_s cid shared heven, ← hpc1,
    ← hpc0, hcode.2.2 off (by omega), hcode.2.2 (off + 1) (by omega)]

private theorem bioFetchWord32_eq_readU32LE_s {cid : CoreId} {shared : BioSharedState}
    {img : ByteArray} {baseAddr pc : BitVec 32} (heven : pc.getLsbD 0 = false)
    (hcode : bioCodeMatchesImage cid shared img baseAddr) (hle : baseAddr.toNat ≤ pc.toNat)
    (h4 : pc.toNat - baseAddr.toNat + 4 ≤ img.size) :
    bioFetchWord32 cid shared pc = readU32LE img (pc.toNat - baseAddr.toNat) := by
  have hbo := hcode.1; let off := pc.toNat - baseAddr.toNat
  have hm2 : pc.toNat % 2 = 0 := by
    rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at heven; omega
  have heven2 : (pc + 2#32).getLsbD 0 = false := by
    rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not, BitVec.toNat_add,
        show (2#32 : BitVec 32).toNat = 2 from rfl]; omega
  have hle2 : baseAddr.toNat ≤ (pc + 2#32).toNat := by
    simp only [BitVec.toNat_add, show (2#32 : BitVec 32).toNat = 2 from rfl]; omega
  have hsub2 : (pc + 2#32).toNat - baseAddr.toNat = off + 2 := by
    simp only [BitVec.toNat_add, show (2#32 : BitVec 32).toNat = 2 from rfl, off]; omega
  have hlo : bioReadHalf cid shared pc = readU16LE img off :=
    bioFetchHalf_eq_readU16LE_s heven hcode hle (by omega)
  have hhi : bioReadHalf cid shared (pc + 2#32) = readU16LE img (off + 2) := by
    have h := bioFetchHalf_eq_readU16LE_s heven2 hcode hle2 (by omega); rwa [hsub2] at h
  unfold bioFetchWord32 readU32LE; rw [hhi, hlo]; unfold readU16LE
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h8 : i < 8
  · simp only [BitVec.getLsbD_append, show i < 24 by omega, show i < 16 by omega, h8, ↓reduceIte]
    rfl
  · by_cases h16 : i < 16
    · simp only [BitVec.getLsbD_append, show i < 24 by omega, h16, h8, ↓reduceIte]; rfl
    · by_cases h24 : i < 24
      · simp only [BitVec.getLsbD_append, show (8 + 8 : Nat) = 16 from rfl, h24, h16,
          show i - 16 < 8 by omega, ↓reduceIte]; rfl
      · simp only [BitVec.getLsbD_append, show (8 + 8 : Nat) = 16 from rfl, h24, h16,
          show ¬(i - 16 < 8) by omega, show i - 16 - 8 = i - 24 by omega,
          show off + 2 + 1 = off + 3 by omega, ↓reduceIte]; rfl

private theorem bioImagePureRv32e_decode_s {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState}
    {ks : Kraken.RISCV.MachineState 32} {Q : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : BioKrakenRel cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks Q)
    (hpure : BioImagePureRv32e img baseAddr) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf cid shared core.pc) (bioFetchWord32 cid shared core.pc) = some d ∧
      isPureRv32eBioInstr d = true ∧ core.pc.toNat - baseAddr.toNat + d.size ≤ img.size := by
  obtain ⟨ks1, hr1, _⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr1
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; change (core.pc.setWidth 64).toNat = core.pc.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := core.pc.isLt; omega)
  have hle : baseAddr.toNat ≤ core.pc.toNat := by have := hin.2.1; omega
  have hin' : pcInImage baseAddr img.size (Int64.ofBitVec (core.pc.zeroExtend 64)) := by
    rwa [← hrel.pcEq]
  unfold fetchDecode at hfd; simp only [hin, ↓reduceIte, hpcNat] at hfd
  split at hfd; rotate_left; · cases hfd
  split at hfd; rotate_left; · cases hfd
  rename_i hal h2
  have himg := hpure core.pc hrel.pcEven hin' h2
  have hlo := bioFetchHalf_eq_readU16LE_s hrel.pcEven hrel.codeEq hle h2
  by_cases h32 : ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
  · simp only [h32, ↓reduceIte] at hfd himg
    split at hfd; rotate_left; · cases hfd
    rename_i h4; rw [show Config.rv32imc.hasExt32 = false from rfl] at hfd
    have hw32 := bioFetchWord32_eq_readU32LE_s hrel.pcEven hrel.codeEq hle h4
    cases hd32 : decode32 .RV32 (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
    | none => rw [hd32] at hfd; cases hfd
    | some ins0 =>
      have hbio := himg h4 (by rw [hd32]; rfl); rw [hlo, hw32]
      cases hdec : bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
          (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
      | none => rw [hdec] at hbio; exact hbio.elim
      | some d =>
        rw [hdec] at hbio
        have hsz4 : d.size = 4 := by
          unfold bioDecode at hdec; simp only [h32, ↓reduceIte, hd32] at hdec
          split at hdec <;> cases hdec; rfl
        exact ⟨d, rfl, hbio, by rw [hsz4]; exact h4⟩
  · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hfd himg; dsimp only [Config.rv32imc] at hfd
    cases hd16 : decode16 .RV32 (readU16LE img (core.pc.toNat - baseAddr.toNat)) with
    | none => rw [hd16] at hfd; cases hfd
    | some ins0 =>
      have hbio := himg (by rw [hd16]; rfl)
      have hrvc : ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) =
          false := Bool.eq_false_iff.mpr h32
      rw [hlo, show bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
          (bioFetchWord32 cid shared core.pc) =
          bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
            (0#16 ++ readU16LE img (core.pc.toNat - baseAddr.toNat)) by
          unfold bioDecode; simp [hrvc]]
      cases hdec : bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
          (0#16 ++ readU16LE img (core.pc.toNat - baseAddr.toNat)) with
      | none => rw [hdec] at hbio; exact hbio.elim
      | some d =>
        rw [hdec] at hbio
        have hsz2 : d.size = 2 := by
          unfold bioDecode at hdec; simp only [hrvc, Bool.false_eq_true, ↓reduceIte, hd16] at hdec
          split at hdec <;> cases hdec; rfl
        exact ⟨d, rfl, hbio, by rw [hsz2]; exact h2⟩

private theorem bv32_and_not1_of_even {x : BitVec 32} (heven : x.getLsbD 0 = false) :
    x &&& ~~~1#32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h0 : i = 0
  · subst h0; rw [BitVec.getLsbD_and, heven]; rfl
  · have h1 : (1#32).getLsbD i = false := by
      have hp : 2 ≤ 2 ^ i :=
        Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        show 1 % 2 ^ 32 = 1 from rfl, Nat.div_eq_of_lt (by omega : 1 < 2 ^ i)]; rfl
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, h1, decide_true, Bool.not_false,
      Bool.and_true]

private theorem store_step_shared_eq {cid : CoreId} {core : BioCoreState} {shared : BioSharedState}
    {env : BioCoreEnv} {d : DecodedBioInstr} {k : PicoStoreKind} {rs1 rs2 : Reg} {imm64 : Int64}
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (heven : core.pc.getLsbD 0 = false)
    (hdec : bioDecode (bioFetchHalf cid shared core.pc) (bioFetchWord32 cid shared core.pc) =
      some d)
    (hbio : isPureRv32eBioInstr d = true)
    (hop : d.instr.op = k.toOp rs1 rs2 imm64) :
    let evalRegs := buildKrakenEvalRegs cid core shared env d
    let sh1 := popMaskedFifos shared (bioFifoRdMask d)
    let addr := evalRegs.get rs1 + imm64.toBitVec.setWidth 32
    sh1 = shared ∧
    (stepCore cid core shared env).2.1 =
      match (generalizing := false) k with
      | .sb => bioWriteByte cid sh1 addr ((evalRegs.get rs2).setWidth 8)
      | .sh => bioWriteHalf cid sh1 addr ((evalRegs.get rs2).setWidth 16)
      | .sw => bioWriteWord32 cid sh1 addr (evalRegs.get rs2) := by
  have hwf : bioWellFormedInstr d = true := ((Bool.and_eq_true _ _).mp hbio).1
  have hpureOp : opUsesOnlyRv32eRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hbio).2
  have hports := (bioDecode_spec hdec).2.1
  have hpcAnd : core.pc &&& ~~~1#32 = core.pc := bv32_and_not1_of_even heven
  have hs12 : opSrcRegs d.instr.op = (some rs1, some rs2) := by rw [hop]; cases k <;> rfl
  have hr1 : d.raddr1 = rs1 ∧ d.ren1 = true := hports.1 rs1 (by rw [hs12])
  have hr2 : d.raddr2 = rs2 ∧ d.ren2 = true := hports.2.1 rs2 (by rw [hs12])
  have hlt1 : rs1.toNat < 16 := by
    unfold opUsesOnlyRv32eRegs at hpureOp; simp only [Bool.and_eq_true] at hpureOp
    have h := hpureOp.1.2; rw [hs12] at h; simpa using h
  have hlt2 : rs2.toNat < 16 := by
    unfold opUsesOnlyRv32eRegs at hpureOp; simp only [Bool.and_eq_true] at hpureOp
    have h := hpureOp.2; rw [hs12] at h; simpa using h
  have hfm : ∀ r : Reg, r.toNat < 16 → fifoMaskOfReg r = 0#4 := fun r hr => by
    cases r <;> first | rfl | exact absurd hr (by decide)
  have hmask0 : bioFifoRdMask d = 0#4 := by
    have h1 : ∀ (r : Reg) (en : Bool), r.toNat < 16 → (match r with
      | .x16 => if en then 1#4 else 0#4 | .x17 => if en then 2#4 else 0#4
      | .x18 => if en then 4#4 else 0#4 | .x19 => if en then 8#4 else 0#4
      | _ => 0#4) = 0#4 := fun r _ hr => by cases r <;> first | rfl | exact absurd hr (by decide)
    have h2 : ∀ (r : Reg) (en : Bool) (m : BitVec 4), r.toNat < 16 → (match r with
      | .x16 => if en then m ||| 1#4 else m &&& ~~~1#4
      | .x17 => if en then m ||| 2#4 else m &&& ~~~2#4
      | .x18 => if en then m ||| 4#4 else m &&& ~~~4#4
      | .x19 => if en then m ||| 8#4 else m &&& ~~~8#4 | _ => m) = m := fun r _ _ hr => by
      cases r <;> first | rfl | exact absurd hr (by decide)
    unfold bioFifoRdMask; rw [hr1.1, hr2.1]; exact (h2 rs2 d.ren2 _ hlt2).trans (h1 rs1 d.ren1 hlt1)
  have hsh1 : popMaskedFifos shared (bioFifoRdMask d) = shared := by
    rw [hmask0]; exact popMaskedFifos_zero shared
  have hregsEq : buildKrakenEvalRegs cid core shared env d = core.regs.toRegFile := by
    unfold buildKrakenEvalRegs; rw [hr1.1, hr2.1]
    simp [show ¬(rs1.toNat ≥ 16) by omega, show ¬(rs2.toNat ≥ 16) by omega]
  have hdecAnd : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d := by rw [hpcAnd]; exact hdec
  refine ⟨hsh1, ?_⟩
  rw [stepCore_eq_clean_of_wellFormed cid core shared env hnt hnp hdecAnd hwf]
  dsimp only [stepCoreCleanOp]
  have harchMask : archFifoRdMask d.instr.op = 0#4 := by
    unfold archFifoRdMask; rw [hs12]; dsimp only; rw [hfm rs1 hlt1, hfm rs2 hlt2]; rfl
  have hne30 : ∀ r : Reg, r.toNat < 16 → (some r == some .x30) = false := fun r hr => by
    cases r <;> first | rfl | exact absurd hr (by decide)
  have hcrb : checkArchReadBlock core shared d.instr.op = none := by
    unfold checkArchReadBlock; rw [harchMask, show archEventRd d.instr.op = false by
      unfold archEventRd; rw [hs12]; simp [hne30 rs1 hlt1, hne30 rs2 hlt2]]; rfl
  have harchRegs : archEvalRegs cid core shared env d.instr.op = core.regs.toRegFile := by
    unfold archEvalRegs; rw [hs12]
    simp [show ¬(rs1.toNat ≥ 16) by omega, show ¬(rs2.toNat ≥ 16) by omega]
  have hrdNone : opArchRd d.instr.op = none := by rw [hop]; cases k <;> rfl
  rw [hcrb, harchMask, popMaskedFifos_zero, harchRegs, hpcAnd, hrdNone, hsh1, hregsEq]; dsimp only
  let dmc : MemCombIn :=
    { resetn := 1#1
    , mem := { PicoMemState.ofQ (QType.default PicoMemState.qtype) with
        mem_wordsize := storeWordsize k }
    , next_pc_hi := 0#31, reg_op1 := core.regs.toRegFile.get rs1 + imm64.toBitVec.setWidth 32
    , reg_op2 := core.regs.toRegFile.get rs2, latched_branch := 0#1, mem_ready := 1#1
    , mem_rdata := 0#32 }
  rw [datapath_store cid shared core.regs.toRegFile core.pc d.size dmc hop rfl rfl rfl]; dsimp only
  cases k
  · exact memComb_store_eq cid shared dmc .sb rfl
  · exact memComb_store_eq cid shared dmc .sh rfl
  · exact memComb_store_eq cid shared dmc .sw rfl

/-- **Direct `Kraken.RISCV.Eventually` → Fabricated `qPicoRv32` Stream Refinement
(`kraken_eventually_refines_qPicoRv32_stream`, closing R5 MAJOR-5 & R1 m4 & R3 M6):**
Composes any terminating `Kraken.RISCV.Eventually (byteStep1 Config.rv32imc img baseAddr)` proof
directly onto fabricated 1,202-FF `qPicoRv32` under arbitrary per-cycle varying `envs : Nat →
BioCoreEnv` and arbitrary `BusLive readys` (including `REGISTER_RAM` / BDMA wait states), while
preserving ALL BIO device state AND off-`dmem` memory (`bioOffDmemPreserved`)! -/
theorem kraken_eventually_refines_qPicoRv32_stream
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {q₀ : PicoRv32State} {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : Kraken.RISCV.MachineState 32} {P : Kraken.RISCV.MachineState 32 → Prop}
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hbdry₀ : CoreBoundaryRel cid q₀ core₀ shared₀)
    (hrel₀ : BioKrakenRel cid img baseAddr core₀ shared₀ ks₀)
    (hsafe₀ : BioImageStreamSafe cid shared₀ img baseAddr ks₀.data.dmem)
    (hev : Eventually (byteStep1 Config.rv32imc img baseAddr)
             (fun ks => ks.pc = ra ∧ P ks) ks₀) :
    ∃ (K n : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (core' : BioCoreState) (shared' : BioSharedState) (ks' : Kraken.RISCV.MachineState 32),
      K ≥ n ∧ stepEnvs.length = n ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps cid core₀ shared₀ stepEnvs = (core', shared') ∧
      runPicoCoreStream cid q₀ shared₀ envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      BioKrakenRel cid img baseAddr core' shared' ks' ∧ ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' ∧
      core'.gpioMask = core₀.gpioMask ∧ core'.eventMask = core₀.eventMask ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.fifoEvents = shared₀.fifoEvents ∧
      shared'.filter = shared₀.filter ∧ shared'.irqCfg = shared₀.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared₀.imems.get c') := by
  induction hev generalizing q₀ core₀ shared₀ t0 with
  | done ks hp =>
    exact ⟨0, 0, [], q₀, core₀, shared₀, ks, Nat.le_refl 0, rfl, rfl, rfl, rfl, hbdry₀, hrel₀,
      hp.1, hp.2, fun _ => Iff.rfl, ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | step ks midP hstep _ ih =>
    by_cases hin : pcInImage baseAddr img.size ks.pc
    · rcases hsafe₀ with ⟨hpure, hbal4, hbound, hflat8, hdisj8, hnqrIn, hnqrOut⟩
      have hpcNat : ks.pc.toUInt64.toNat = core₀.pc.toNat := by
        rw [hrel₀.pcEq]; change (core₀.pc.setWidth 64).toNat = core₀.pc.toNat
        rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := core₀.pc.isLt; omega)
      have hpcGe : baseAddr.toNat ≤ core₀.pc.toNat := by have := hin.2.1; omega
      have hpcAnd : core₀.pc &&& ~~~1#32 = core₀.pc := bv32_and_not1_of_even hrel₀.pcEven
      obtain ⟨d, hdec, hbio, hszIn⟩ := bioImagePureRv32e_decode_s hrel₀ hin hstep hpure
      have hwf : bioWellFormedInstr d = true := ((Bool.and_eq_true _ _).mp hbio).1
      have href : bioRefinableInstr d = true := bioWellFormedInstr_implies_refinable hwf
      have hszEven : d.size % 2 = 0 := by
        rcases (bioDecode_spec hdec).2.2.1 with h2 | h4
        · rw [h2]
        · rw [h4]
      have hpcMod2 : core₀.pc.toNat % 2 = 0 := by
        have h := hrel₀.pcEven
        rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at h; omega
      have hnextOff : core₀.pc.toNat - baseAddr.toNat + d.size ≤ img.size ∧
          (core₀.pc.toNat - baseAddr.toNat + d.size) % 2 = 0 := ⟨hszIn, by omega⟩
      have hnextEq : core₀.pc + BitVec.ofNat 32 d.size =
          baseAddr + BitVec.ofNat 32 (core₀.pc.toNat - baseAddr.toNat + d.size) :=
        BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      have hpreS : ∀ t, StepPrecondStream cid core₀ shared₀ (envs t) := by
        intro t
        have hsimT := stepCore_simulates_byteStep1_full (env := envs t) hrel₀ hin hstep
          (by rw [hdec]; exact hbio)
        refine ⟨?_, ?_⟩
        · dsimp only [StepPrecond]
          rw [hrel₀.notTrapped, hrel₀.noPending, hpcAnd, hdec]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨href, ?_, ?_⟩
          · rw [hnextEq]; exact (hnqrIn _ hnextOff.1 hnextOff.2).1
          · intro k rs1 rs2 imm64 hop
            have hfltS := hsimT.2.2.2.2.2.2.2.1
            have hoffS := hsimT.2.2.2.2.2.2.2.2.2.2.1
            have ⟨hsh1, hshEq⟩ := store_step_shared_eq (env := envs t) hrel₀.notTrapped
              hrel₀.noPending hrel₀.pcEven hdec hbio hop
            rw [hsh1] at hshEq ⊢
            have hgoal :
                bioReadWord32 cid (stepCore cid core₀ shared₀ (envs t)).2.1
                  (core₀.pc + BitVec.ofNat 32 d.size) =
                  bioReadWord32 cid shared₀ (core₀.pc + BitVec.ofNat 32 d.size) ∧
                bioReadWord32 cid (stepCore cid core₀ shared₀ (envs t)).2.1
                  (core₀.pc + BitVec.ofNat 32 d.size + 2#32) =
                  bioReadWord32 cid shared₀ (core₀.pc + BitVec.ofNat 32 d.size + 2#32) ∧
                bioReadWord32 cid (stepCore cid core₀ shared₀ (envs t)).2.1
                  (core₀.pc + BitVec.ofNat 32 d.size + 4#32) =
                  bioReadWord32 cid shared₀ (core₀.pc + BitVec.ofNat 32 d.size + 4#32) := by
              have hnext2 : core₀.pc + BitVec.ofNat 32 d.size + 2#32 =
                  baseAddr + BitVec.ofNat 32 (core₀.pc.toNat - baseAddr.toNat + d.size + 2) :=
                BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              have hnext4 : core₀.pc + BitVec.ofNat 32 d.size + 4#32 =
                  baseAddr + BitVec.ofNat 32 (core₀.pc.toNat - baseAddr.toNat + d.size + 4) :=
                BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              rw [hnext2, hnext4, hnextEq]
              exact ⟨readWord32_preserved_in_img_margin hfltS hbal4 hbound hflat8 hdisj8 hoffS
                  (by omega),
                readWord32_preserved_in_img_margin hfltS hbal4 hbound hflat8 hdisj8 hoffS
                  (by omega),
                readWord32_preserved_in_img_margin hfltS hbal4 hbound hflat8 hdisj8 hoffS
                  (by omega)⟩
            cases k <;> (dsimp only at hshEq ⊢; rwa [← hshEq])
        · dsimp only
          rw [hrel₀.notTrapped, hrel₀.noPending, hpcAnd, hdec]
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro k rs1 rs2 imm64 hop _
          have htgtEven : ((core₀.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).getLsbD 0 =
              false := by simp
          refine ⟨?_, fun _ => ?_⟩
          · by_cases hInTgt :
                baseAddr.toNat ≤ ((core₀.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat ∧
                ((core₀.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat ≤
                  baseAddr.toNat + img.size
            · have htMod2 :
                  ((core₀.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0 := by
                rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at htgtEven; omega
              have htEq : (core₀.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32 =
                  baseAddr + BitVec.ofNat 32
                    (((core₀.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat -
                      baseAddr.toNat) :=
                BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              rw [htEq]; exact (hnqrIn _ (by omega) (by omega)).1
            · let pOff := core₀.pc.toNat - baseAddr.toNat
              have hpcOff : core₀.pc = baseAddr + BitVec.ofNat 32 pOff :=
                BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              have hdecOff : bioDecode (bioFetchHalf cid shared₀ (baseAddr + BitVec.ofNat 32 pOff))
                  (bioFetchWord32 cid shared₀ (baseAddr + BitVec.ofNat 32 pOff)) = some d := by
                rw [← hpcOff]; exact hdec
              have hbrSafe := hnqrOut pOff d k rs1 rs2 imm64 (by have := hin.2.2; omega)
                (by omega) hdecOff hop (by rw [← hpcOff]; exact hInTgt)
              rw [← hpcOff] at hbrSafe; exact hbrSafe.1
          · rw [hnextEq]; exact (hnqrIn _ hnextOff.1 hnextOff.2).2
      obtain ⟨k1, tRd, tWb, q1, hk1, htLo, htMid, htHi, hrun1, hbdry1⟩ :=
        qPicoRv32_refines_stepCore_stream cid q₀ core₀ shared₀ envs readys t0 hlive hbdry₀ hpreS
      let e1 : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      have hsim1 := stepCore_simulates_byteStep1_full (env := e1) hrel₀ hin hstep
        (by rw [hdec]; exact hbio)
      have hrun1_e : runPicoCoreStream cid q₀ shared₀ envs readys t0 k1 =
          (q1, (stepCore cid core₀ shared₀ e1).2.1) := hrun1
      have hbdry1_e : CoreBoundaryRel cid q1 (stepCore cid core₀ shared₀ e1).1
          (stepCore cid core₀ shared₀ e1).2.1 := hbdry1
      rcases hstep_res : stepCore cid core₀ shared₀ e1 with ⟨c1, sh1, st1⟩
      rw [hstep_res] at hrun1_e hbdry1_e
      dsimp only at hrun1_e hbdry1_e hsim1; rw [hstep_res] at hsim1
      rcases hsim1 with ⟨hst1, hgm, hem, hfif, hgp, hevb, hfev, hflt, hirq, him, hoff1,
        ks1, hdom1, hrel1, hmid1⟩
      subst hst1
      have hsafe1 : BioImageStreamSafe cid sh1 img baseAddr ks1.data.dmem := by
        refine ⟨hpure, hbal4, hbound, fun off ho => hflt.symm ▸ hflat8 off ho,
          fun a ha => hdisj8 a ((hdom1 a).mp ha), ?_, ?_⟩
        · intro off hoffLe hoffEv
          have hw0 := readWord32_preserved_in_img_margin hflt hbal4 hbound hflat8 hdisj8 hoff1
            (off := off) (by omega)
          have ha2 : baseAddr + BitVec.ofNat 32 off + 2#32 = baseAddr + BitVec.ofNat 32 (off + 2) :=
            BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          have ha4 : baseAddr + BitVec.ofNat 32 off + 4#32 = baseAddr + BitVec.ofNat 32 (off + 4) :=
            BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          have hmeq : InstrMemEqAt cid shared₀ sh1 (baseAddr + BitVec.ofNat 32 off) :=
            ⟨hw0,
             by rw [ha2]; exact readWord32_preserved_in_img_margin hflt hbal4 hbound hflat8 hdisj8
                  hoff1 (off := off + 2) (by omega),
             by rw [ha4]; exact readWord32_preserved_in_img_margin hflt hbal4 hbound hflat8 hdisj8
                  hoff1 (off := off + 4) (by omega)⟩
          exact ⟨by dsimp only [NoQuantaRdAt]; rw [picoLatchedWord_eq_of_mem hmeq]
                    exact (hnqrIn off hoffLe hoffEv).1,
                 by rw [hw0]; exact (hnqrIn off hoffLe hoffEv).2⟩
        · intro off d' k' rs1' rs2' imm64' hoffLt hoffEv hdec1 hop' tgt htgtOut
          have hw0 := readWord32_preserved_in_img_margin hflt hbal4 hbound hflat8 hdisj8 hoff1
            (off := off) (by omega)
          have hw2 := readWord32_preserved_in_img_margin hflt hbal4 hbound hflat8 hdisj8 hoff1
            (off := off + 2) (by omega)
          have hadd2 : baseAddr + BitVec.ofNat 32 off + 2#32 =
              baseAddr + BitVec.ofNat 32 (off + 2) :=
            BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          rw [show bioFetchHalf cid sh1 (baseAddr + BitVec.ofNat 32 off) =
                bioFetchHalf cid shared₀ (baseAddr + BitVec.ofNat 32 off) by
                unfold bioFetchHalf bioReadHalf; rw [hw0],
              show bioFetchWord32 cid sh1 (baseAddr + BitVec.ofNat 32 off) =
                bioFetchWord32 cid shared₀ (baseAddr + BitVec.ofNat 32 off) by
                unfold bioFetchWord32 bioReadHalf; rw [hw0, hadd2, hw2]] at hdec1
          obtain ⟨hnqr0, hd0, hd2, hd4⟩ :=
            hnqrOut off d' k' rs1' rs2' imm64' hoffLt hoffEv hdec1 hop' htgtOut
          have hmeqTgt : InstrMemEqAt cid shared₀ sh1 tgt :=
            ⟨bioReadWord32_preserved_of_offDmem hflt hoff1 hd0,
             bioReadWord32_preserved_of_offDmem hflt hoff1 hd2,
             bioReadWord32_preserved_of_offDmem hflt hoff1 hd4⟩
          have hdisjLift : ∀ a, BioWordDisjointFromDmem shared₀.filter ks.data.dmem a →
              BioWordDisjointFromDmem sh1.filter ks1.data.dmem a := fun a hd => by
            unfold BioWordDisjointFromDmem at hd ⊢; rw [hflt]
            cases hrt : routeAddr shared₀.filter a <;> rw [hrt] at hd <;>
              first | trivial | exact fun k hk hm => hd k hk ((hdom1 _).mp hm)
          exact ⟨by dsimp only [NoQuantaRdAt]; rw [picoLatchedWord_eq_of_mem hmeqTgt]; exact hnqr0,
            hdisjLift _ hd0, hdisjLift _ hd2, hdisjLift _ hd4⟩
      obtain ⟨K2, n2, restEnvs, q2, core', shared', ks', hK2, hlen2, halign2, hbio2, hrun2,
        hbdry2, hrel2, hra2, hP2, hdom2, hoff2, hgm2, hem2, hfif2, hgp2, hevb2, hfev2, hflt2,
        hirq2, him2⟩ := ih ks1 hmid1 (t0 + k1) hbdry1_e hrel1 hsafe1
      refine ⟨k1 + K2, n2 + 1, e1 :: restEnvs, q2, core', shared', ks', by omega,
        by simp [hlen2], ?_, ?_, ?_, hbdry2, hrel2, hra2, hP2,
        fun a => (hdom2 a).trans (hdom1 a), ?_,
        hgm2.trans hgm, hem2.trans hem, hfif2.trans hfif, hgp2.trans hgp,
        hevb2.trans hevb, hfev2.trans hfev, hflt2.trans hflt, hirq2.trans hirq,
        fun c' hne => (him2 c' hne).trans (him c' hne)⟩
      · refine ⟨k1, tRd, tWb, hk1, by omega, htLo, htMid, htHi, rfl, ?_⟩
        simpa [Nat.add_sub_cancel_left] using halign2
      · dsimp only [bioCoreSteps]; rw [hstep_res]; exact hbio2
      · rw [runPicoCoreStream_add, hrun1_e]; exact hrun2
      · exact ⟨fun a hnd hfa =>
            (hoff2.1 a (fun h => hnd ((hdom1 a).mp h)) (hflt ▸ hfa)).trans (hoff1.1 a hnd hfa),
          fun w hnd =>
            (hoff2.2.1 w (fun k hk h => hnd k hk ((hdom1 _).mp h))).trans (hoff1.2.1 w hnd),
          fun w hnd =>
            (hoff2.2.2 w (fun k hk h => hnd k hk ((hdom1 _).mp h))).trans (hoff1.2.2 w hnd)⟩
    · have hmid : midP ks := by
        unfold byteStep1 stepB at hstep
        simp only [hin, ↓reduceIte, Kraken.Effects.All] at hstep
        exact hstep
      exact ih ks hmid t0 hbdry₀ hrel₀ hsafe₀

/-! ## 4. Constructive Non-Vacuity Witnesses (`R122 P1` & `R122 P2`) -/

/-- **Constructive Local-RAM Load Wait-Cycle Non-Vacuity Witness
(`coreSlice_ldmem_refines_stream_nonvacuous`, closing R122 P2):**
For ANY core `cid` and ANY symbolic `(stale, loadVal : BitVec 32)` (including `stale ≠ loadVal`),
instantiates `coreSlice_imem_refines_stepPicoCore_stream` across a 2-cycle local-RAM `LW`
(`cpuStateLdmem` `mem_ready = 0` wait cycle with stale `ram.q = stale` followed by `mem_ready = 1`
commit cycle latching `ram.q = loadVal`), recovering exact bit-for-bit `s2.coreSt = q2`,
`s2.coreSt.core.exec.cpu_state = cpuStateFetch`, and `s2.coreSt.core.exec.reg_out = loadVal`! -/
theorem coreSlice_ldmem_refines_stream_nonvacuous (cid : CoreId) (stale loadVal : BitVec 32) :
    ∃ (s0 : CoreSliceLocalState) (sh0 : BioSharedState) (pins : Nat → CoreSliceHostPins),
      s0.coreSt.core.exec.cpu_state = cpuStateLdmem ∧
      sliceLocalMemReady s0 = false ∧ s0.ram.q = stale ∧ bioReadWord32 cid sh0 0x100#32 = loadVal ∧
      let (s2, sh2) := runCoreSliceClosedLoop cid s0 sh0 pins 0 2
      let (q2, shP) := runPicoCoreStream cid s0.coreSt sh0
        (sliceEnvsStream cid s0 sh0 pins 0) (sliceReadysStream cid s0 sh0 pins 0) 0 2
      s2.coreSt = q2 ∧ sh2 = shP ∧
      s2.coreSt.core.exec.cpu_state = cpuStateFetch ∧ s2.coreSt.core.exec.reg_out = loadVal := by
  let imem0 : WordMem 10 := ({} : WordMem 10).writeWord 64#10 loadVal
  let sh0 : BioSharedState := { ({} : BioSharedState) with
    imems := ({} : BioSharedState).imems.set cid imem0 }
  let m0 : PicoMemState := { PicoMemState.ofQ (QType.default PicoMemState.qtype) with
    mem_valid := 1#1, mem_addr_hi := 64#30, mem_state := 1#2, mem_do_rdata := 1#1 }
  let ex0 : PicoExecState := { PicoExecState.ofQ (QType.default PicoExecState.qtype) with
    reg_op1 := 0x100#32, pcpi_timeout_counter := 0xf#4, cpu_state := cpuStateLdmem
    latched_store := 1#1, latched_is_lu := 1#1, latched_rd := 1#5 }
  let q0 : PicoRv32State :=
    { core := { mem := m0, dec := PicoDecState.ofQ (QType.default PicoDecState.qtype), exec := ex0 }
    , cpuregs := { regs := QVec.replicate 15 0#32, gpio_mask := 0xffffffff#32, event_mask := 0#32 }
    , pcpi_mul := PicoFastMulState.ofQ (QType.default PicoFastMulState.qtype) }
  let q1 : PicoRv32State := { q0 with core := { q0.core with
    mem := { m0 with last_mem_valid := 1#1 },
    exec := { ex0 with reg_out := loadVal, pcpi_timeout_counter := 0xf#4 } } }
  let s0 : CoreSliceLocalState :=
    { coreSt := q0
    , pcSt := { PerCoreGlueState.ofQ (QType.default PerCoreGlueState.qtype) with en_sync := 1#1 }
    , imemSt := { undft_q := 0#32 }
    , ram := { mem := fun idx => (sh0.imems.get cid).readWord idx, q := stale } }
  let pins : Nat → CoreSliceHostPins := fun _ => {}
  have hread100 : bioReadWord32 cid sh0 0x100#32 = loadVal := by
    unfold bioReadWord32 routeAddr; dsimp only [sh0, imem0]
    rw [show ((0x100#32 &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true from rfl]
    simp only [↓reduceIte]; rw [Vec4.get_set_same,
      show (0x100#32 &&& ~~~3#32).extractLsb' 2 10 = 64#10 from rfl,
      WordMem.readWord_writeWord_same]
  have haddr100 : ((m0.mem_addr_hi ++ 0#2).cast (by decide) : BitVec 32) = 0x100#32 := by
    dsimp only [m0]; decide
  have hloc0 : CoreSliceLocalCycleOk cid s0 sh0 :=
    ⟨rfl, rfl, Or.inr ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
  have hLocalLa : (stepCoreSliceClosedLoop cid s0 sh0 (pins 0)).2.2.coreOut.mem_la_addr.extractLsb'
      28 4 = 0#4 := by
    dsimp only [stepCoreSliceClosedLoop]; rw [stepCoreSliceFn_eq_eval]
    dsimp only [stepCoreSliceEval, mkCoreSliceLocalIn, s0, q0, m0, ex0, picoRv32EvalStep,
      wbCombEval, memCombEval, PicoMemState.ofQ, PicoMemState.qtype, PicoExecState.ofQ,
      PicoExecState.qtype, PicoDecState.ofQ, PicoDecState.qtype, PerCoreGlueState.ofQ,
      PerCoreGlueState.qtype, QType.default, QType.defaultStruct]
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact (by decide :
      ((BitVec.extractLsb' 2 30 256#32 ++ 0#2).cast (by decide) : BitVec 32).extractLsb' 28 4 =
        0#4)
  have htwo := coreSlice_local_imem_two_cycle_ready cid s0 sh0 (pins 0) rfl rfl (Or.inl rfl)
    rfl rfl hLocalLa
  have hrel1 := coreSlice_step_rel_stepPicoCore cid s0 q0 sh0 (pins 0) (Or.inl rfl)
    hloc0.1 hloc0.2.1 hloc0.2.2
  have hrecon32 : BitVec.ofNat 16 (loadVal.toNat >>> 16) ++
      (BitVec.ofNat 8 (loadVal.toNat >>> 8) ++ loadVal.setWidth 8) = loadVal := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h8 : i < 8
    · simp only [BitVec.getLsbD_append, show i < 16 by omega, h8, ↓reduceIte,
        BitVec.getLsbD_setWidth, decide_true, Bool.true_and]
    · by_cases h16 : i < 16
      · simp only [BitVec.getLsbD_append, h16, h8, ↓reduceIte, BitVec.getLsbD_ofNat,
          show i - 8 < 8 by omega, decide_true, Bool.true_and, Nat.testBit_shiftRight,
          show 8 + (i - 8) = i by omega]; rfl
      · simp only [BitVec.getLsbD_append, h16, ↓reduceIte, BitVec.getLsbD_ofNat,
          show i - 16 < 16 by omega, decide_true, Bool.true_and, Nat.testBit_shiftRight,
          show 16 + (i - 16) = i by omega]; rfl
  have hq1Eval :
      stepPicoCore cid q0 sh0 (sliceEnvOf s0.pcSt) (sliceLocalMemReady s0) = (q1, sh0) := by
    rw [stepPicoCore_eq_eval]; dsimp only [mkPicoCoreIn, sliceEnvOf, sliceLocalMemReady, s0]
    rw [haddr100, hread100]
    dsimp only [picoRv32EvalStep, wbCombEval, memCombEval, instrTrapEval, picoAluEval,
      picoRegsBioEvalNext, picoRegsBioEvalOut, picoFastMulEvalNext, picoFastMulEvalOut,
      stepCpuFsmEval, fsmFetchEval, fsmLdRs1Eval, fsmExecMemEval, stepDecodeEval, stepMemIfEval,
      expandRvcMemEval, hwCoreStall, applyHwOutToShared, applyHwWriteOutputsFromCore,
      popMaskedFifos, q0, q1, m0, ex0, PicoMemState.ofQ, PicoMemState.qtype, PicoDecState.ofQ,
      PicoDecState.qtype, PicoClassFlags.ofQ, PicoClassFlags.qtype, PicoInstrFlow.ofQ,
      PicoInstrFlow.qtype, PicoInstrMem.ofQ, PicoInstrMem.qtype, PicoInstrAluImm.ofQ,
      PicoInstrAluImm.qtype, PicoInstrAluReg.ofQ, PicoInstrAluReg.qtype, PicoExecState.ofQ,
      PicoExecState.qtype, PicoFastMulState.ofQ, PicoFastMulState.qtype, PerCoreGlueState.ofQ,
      PerCoreGlueState.qtype, QType.default, QType.defaultStruct, cpuStateLdmem, cpuStateFetch,
      cpuStateLdRs1, cpuStateExec, cpuStateStmem, cpuStateTrap]
    simp [BitVec.extractLsb', BitVec.cast_eq, hrecon32]
  rcases hs1 : stepCoreSliceClosedLoop cid s0 sh0 (pins 0) with ⟨s1, sh1, out1⟩
  rw [hs1] at htwo hrel1; dsimp only at htwo hrel1; rw [hq1Eval] at hrel1; dsimp only at hrel1
  rcases hrel1 with ⟨hrel1Q, rfl⟩
  have hm1Eq : s1.coreSt.core.mem = { m0 with last_mem_valid := 1#1 } := by
    rcases hrel1Q with h | ⟨_, _, _, h⟩
    · rw [h]
    · exact (congrArg (fun x => x.core.mem) h).symm
  have hram1 : s1.ram.q = loadVal := by
    rw [htwo.2.2.2.2.1]; dsimp only [s0, sh0, imem0]
    rw [Vec4.get_set_same, show q0.core.mem.mem_addr_hi.extractLsb' 0 10 = 64#10 from rfl,
      WordMem.readWord_writeWord_same]
  have hLocal : ∀ j < 2,
      let (sj, shj) := runCoreSliceClosedLoop cid s0 sh0 pins 0 j
      CoreSliceLocalCycleOk cid sj shj := by
    intro j hj; have h01 : j = 0 ∨ j = 1 := by omega
    rcases h01 with rfl | rfl
    · exact hloc0
    · dsimp only [runCoreSliceClosedLoop]; rw [hs1]; refine ⟨htwo.1, htwo.2.1, Or.inl ?_⟩
      rw [hram1, hm1Eq]; dsimp only; rw [haddr100]; exact hread100.symm
  have href := coreSlice_imem_refines_stepPicoCore_stream cid s0 sh0 pins 0 2 hLocal
  have hq2Eval : let (q2, _) := stepPicoCore cid q1 sh0 (sliceEnvOf s1.pcSt) true
      q2.core.exec.cpu_state = cpuStateFetch ∧ q2.core.exec.reg_out = loadVal := by
    dsimp only; rw [stepPicoCore_eq_eval]; dsimp only [mkPicoCoreIn, sliceEnvOf, q1]
    rw [haddr100, hread100]
    dsimp only [picoRv32EvalStep, wbCombEval, memCombEval, instrTrapEval, picoAluEval,
      picoRegsBioEvalNext, picoRegsBioEvalOut, picoFastMulEvalNext, picoFastMulEvalOut,
      stepCpuFsmEval, fsmFetchEval, fsmLdRs1Eval, fsmExecMemEval, stepDecodeEval, stepMemIfEval,
      expandRvcMemEval, hwCoreStall, applyHwOutToShared, applyHwWriteOutputsFromCore,
      popMaskedFifos, q0, m0, ex0, PicoMemState.ofQ, PicoMemState.qtype, PicoDecState.ofQ,
      PicoDecState.qtype, PicoExecState.ofQ, PicoExecState.qtype, PicoFastMulState.ofQ,
      PicoFastMulState.qtype, QType.default, QType.defaultStruct, cpuStateLdmem, cpuStateFetch,
      cpuStateLdRs1, cpuStateExec, cpuStateStmem, cpuStateTrap]
    simp [BitVec.extractLsb', BitVec.cast_eq, hrecon32]
  have hrdy1 : sliceReadysStream cid s0 sh0 pins 0 1 = true := by
    unfold sliceReadysStream; rw [show (1 - 0 : Nat) = 1 from rfl]
    dsimp only [runCoreSliceClosedLoop]; rw [hs1]; exact htwo.2.2.2.2.2 (by rw [hm1Eq])
  have hrun2 : runPicoCoreStream cid s0.coreSt sh0 (sliceEnvsStream cid s0 sh0 pins 0)
      (sliceReadysStream cid s0 sh0 pins 0) 0 2 =
      stepPicoCore cid q1 sh0 (sliceEnvOf s1.pcSt) true := by
    dsimp only [runPicoCoreStream, s0]
    rw [show sliceEnvsStream cid s0 sh0 pins 0 0 = sliceEnvOf s0.pcSt from rfl,
        show sliceReadysStream cid s0 sh0 pins 0 0 = sliceLocalMemReady s0 from rfl,
        hq1Eval, hrdy1, show sliceEnvsStream cid s0 sh0 pins 0 1 = sliceEnvOf s1.pcSt by
          unfold sliceEnvsStream; rw [show (1 - 0 : Nat) = 1 from rfl]
          dsimp only [runCoreSliceClosedLoop]; rw [hs1]]
  refine ⟨s0, sh0, pins, rfl, rfl, rfl, hread100, ?_⟩
  dsimp only at href ⊢; rw [hrun2] at href ⊢
  rcases hq2 : stepPicoCore cid q1 sh0 (sliceEnvOf s1.pcSt) true with ⟨q2, shP⟩
  rw [hq2] at href hq2Eval; dsimp only at href hq2Eval ⊢
  have hqEq : (runCoreSliceClosedLoop cid s0 sh0 pins 0 2).1.coreSt = q2 :=
    href.2.2 (by rw [hq2Eval.1]; decide)
  exact ⟨hqEq, href.2.1, by rw [hqEq]; exact hq2Eval.1, by rw [hqEq]; exact hq2Eval.2⟩

private theorem toBytes4_getElem (v : BitVec 32) (k : Nat) (hk : k < 4) :
    ((Int.toBytes 4 v.toInt)[k]'(by rw [Int.toBytes_length]; exact hk)).toBitVec =
      v.extractLsb' (8 * k) 8 := by
  have hv := v.isLt
  have hi : v.toInt = if v.toNat < 2 ^ 31 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 32 := by
    rw [BitVec.toInt]; split <;> omega
  have hu : ∀ z : Int, ((z.take 8).toNat.toUInt8).toBitVec.toNat = (z % 256).toNat := fun z => by
    change ((z % 256).toNat % 256) = (z % 256).toNat; omega
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;>
    (apply BitVec.eq_of_toNat_eq; simp only [Int.toBytes, List.getElem_cons_zero,
      List.getElem_cons_succ, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      hu, hi]; split <;> omega)

/-- **Constructive Non-Vacuity Witness for `kraken_eventually_refines_qPicoRv32_stream`
(`kraken_eventually_refines_qPicoRv32_stream_nonvacuous`, closing R122 P1):**
Instantiates `kraken_eventually_refines_qPicoRv32_stream` on `bioBridgeDemoImg`
(`mul a2, a0, a1; addi a2, a2, 7; sw a2, 0(a3)` at `0#32`) with a **live local-RAM data word**
`dmem₀ = [0x100..0x103]` (the exact configuration that was vacuous under old `hNoStoreOutside`),
arbitrary symbolic `(a, b, initWord : BitVec 32)`, arbitrary varying `envs : Nat → BioCoreEnv`,
and arbitrary `BusLive readys`! -/
theorem kraken_eventually_refines_qPicoRv32_stream_nonvacuous
    (cid : CoreId) (a b initWord : BitVec 32)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat) (hlive : BusLive readys) :
    ∃ (q₀ : PicoRv32State) (core₀ : BioCoreState) (shared₀ : BioSharedState)
      (K n : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (core' : BioCoreState) (shared' : BioSharedState),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps cid core₀ shared₀ stepEnvs = (core', shared') ∧
      runPicoCoreStream cid q₀ shared₀ envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      core'.pc = 12#32 ∧ core'.regs.get .a2 = a * b + 7#32 ∧
      bioReadWord32 cid shared' 0x100#32 = a * b + 7#32 ∧
      bioReadWord32 cid shared' 0x104#32 = 0#32 ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits := by
  let w0 := bioBridgeDemoWords[0]'(by decide); let w1 := bioBridgeDemoWords[1]'(by decide)
  let w2 := bioBridgeDemoWords[2]'(by decide)
  let imem₀ : WordMem 10 := ((((({} : WordMem 10).writeWord 0#10 w0).writeWord 1#10 w1).writeWord
    2#10 w2).writeWord 64#10 initWord)
  let shared₀ : BioSharedState := { ({} : BioSharedState) with
    imems := ({} : BioSharedState).imems.set cid imem₀ }
  let core₀ : BioCoreState := { BioCoreState.reset ({} : BioCoreState) with
    regs := { ({} : BioRegs) with X2 := 0#32, X10 := a, X11 := b, X13 := 0x100#32 } }
  let q₀ : PicoRv32State :=
    { core := { mem := PicoMemState.ofQ (QType.default PicoMemState.qtype)
              , dec := PicoDecState.ofQ (QType.default PicoDecState.qtype)
              , exec := { PicoExecState.ofQ (QType.default PicoExecState.qtype) with
                  cpu_state := cpuStateFetch, pcpi_timeout_counter := 0xf#4 } }
    , cpuregs := { regs := writeReg (writeReg (writeReg (QVec.replicate 15 0#32) 10#4 a)
                     11#4 b) 13#4 0x100#32
                 , gpio_mask := 0xffffffff#32, event_mask := 0#32 }
    , pcpi_mul := PicoFastMulState.ofQ (QType.default PicoFastMulState.qtype) }
  let dmem₀ : Mem 32 := (Int.toBytes 4 initWord.toInt).At 0x100#32
  let ks₀ : Kraken.RISCV.MachineState 32 :=
    ⟨{ regs := core₀.regs.toRegFile, dmem := dmem₀, csrs := {} }, Int64.ofNat 0⟩
  have hregs0 : absBioRegs q₀.cpuregs.regs = core₀.regs := by
    have h0 : absBioRegs (QVec.replicate 15 0#32) = { ({} : BioRegs) with X2 := 0#32 } := by
      dsimp only [absBioRegs]; congr 1 <;> decide
    dsimp only [q₀, core₀]
    rw [show (13#4 : BitVec 4) = Reg.x13.toBitVec5.extractLsb' 0 4 from rfl,
      absBioRegs_writeReg _ .x13 (by decide),
      show (11#4 : BitVec 4) = Reg.x11.toBitVec5.extractLsb' 0 4 from rfl,
      absBioRegs_writeReg _ .x11 (by decide),
      show (10#4 : BitVec 4) = Reg.x10.toBitVec5.extractLsb' 0 4 from rfl,
      absBioRegs_writeReg _ .x10 (by decide), h0]; rfl
  have hbdry₀ : CoreBoundaryRel cid q₀ core₀ shared₀ :=
    .clean rfl rfl (.fetchWait ⟨hregs0, rfl, rfl, rfl, rfl, rfl, (by dsimp only [q₀]; decide), rfl⟩
      rfl rfl rfl (by dsimp only [q₀, core₀]; decide)
      (.idle rfl rfl rfl rfl rfl rfl rfl ⟨Or.inl rfl, fun h => by dsimp only [core₀] at h; cases h⟩)
      ⟨by dsimp only [q₀]; decide, by dsimp only [q₀]; decide⟩)
  have hrw : ∀ idx : BitVec 10, (shared₀.imems.get cid).readWord idx =
      if idx = 64#10 then initWord else if idx = 2#10 then w2
      else if idx = 1#10 then w1 else if idx = 0#10 then w0 else 0#32 := by
    intro idx; dsimp only [shared₀, imem₀]; rw [Vec4.get_set_same]
    by_cases h64 : idx = 64#10; · subst h64; simp [WordMem.readWord_writeWord_same]
    rw [WordMem.readWord_writeWord_ne _ (Ne.symm h64)]; simp only [h64, ↓reduceIte]
    by_cases h2 : idx = 2#10; · subst h2; simp [WordMem.readWord_writeWord_same]
    rw [WordMem.readWord_writeWord_ne _ (Ne.symm h2)]; simp only [h2, ↓reduceIte]
    by_cases h1 : idx = 1#10; · subst h1; simp [WordMem.readWord_writeWord_same]
    rw [WordMem.readWord_writeWord_ne _ (Ne.symm h1)]; simp only [h1, ↓reduceIte]
    by_cases h0 : idx = 0#10; · subst h0; simp [WordMem.readWord_writeWord_same]
    rw [WordMem.readWord_writeWord_ne _ (Ne.symm h0)]; simp [h0]; rfl
  have hread : ∀ addr : BitVec 32, addr.toNat < 20 → bioReadWord32 cid shared₀ addr =
      if addr.extractLsb' 2 10 = 2#10 then w2 else if addr.extractLsb' 2 10 = 1#10 then w1
      else if addr.extractLsb' 2 10 = 0#10 then w0 else 0#32 := by
    intro addr ha
    have hrt : routeAddr shared₀.filter addr = .localRam (addr.extractLsb' 2 10) := by
      unfold routeAddr; dsimp only
      have htop : (addr &&& ~~~3#32).extractLsb' 28 4 = 0#4 := BitVec.eq_of_toNat_eq (by
        simp only [BitVec.extractLsb'_toNat, show (0#4 : BitVec 4).toNat = 0 from rfl,
          Nat.shiftRight_eq_div_pow, bv32_and_not3_toNat, show (2 ^ 28 : Nat) = 268435456 from rfl,
          show (2 ^ 4 : Nat) = 16 from rfl]; omega)
      rw [htop]; simp only [beq_self_eq_true, ↓reduceIte]
      congr 1; exact aligned_extractLsb'_hi addr (s := 2) (len := 10) (by omega) (by omega)
    have hne64 : addr.extractLsb' 2 10 ≠ 64#10 := fun h => by
      have := congrArg BitVec.toNat h
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, show (2 ^ 2 : Nat) = 4
        from rfl, show (2 ^ 10 : Nat) = 1024 from rfl, show (64#10 : BitVec 10).toNat = 64
        from rfl] at this; omega
    unfold bioReadWord32; rw [hrt]; dsimp only; rw [hrw]; simp only [hne64, ↓reduceIte]
  have hcode : bioCodeMatchesImage cid shared₀ bioBridgeDemoImg 0#32 := by
    refine ⟨by decide, fun off ho => Or.inl (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; change off < 12 at ho; omega),
      fun off ho => ?_⟩
    change off < 12 at ho
    have hc : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 6 ∨
        off = 7 ∨ off = 8 ∨ off = 9 ∨ off = 10 ∨ off = 11 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold bioReadByte; rw [hread _ (by decide)]; decide)
  have hrel₀ : BioKrakenRel cid bioBridgeDemoImg 0#32 core₀ shared₀ ks₀ := by
    refine ⟨rfl, rfl, (by dsimp only [core₀]; decide), rfl,
      fun _ hr => BioRegs.toRegFile_get_lt16 core₀.regs hr, ?_, ?_, hcode, ?_⟩
    · intro addr byte hg
      rw [Std.ExtHashMap.get?_eq_getElem?,
          get?_At _ 0x100#32 addr (by rw [Int.toBytes_length]; decide)] at hg
      have hlt4 : (addr - 0x100#32).toNat < 4 := by
        by_cases h : (addr - 0x100#32).toNat < 4; · exact h
        · rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega)] at hg; cases hg
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hlt4)] at hg
      simp only [Option.some.injEq] at hg; subst hg; rw [toBytes4_getElem initWord _ hlt4]
      have h0 : addr = 0x100#32 + (addr - 0x100#32) := by
        rw [BitVec.add_comm, BitVec.sub_add_cancel]
      have hc : (addr - 0x100#32).toNat = 0 ∨ (addr - 0x100#32).toNat = 1 ∨
          (addr - 0x100#32).toNat = 2 ∨ (addr - 0x100#32).toNat = 3 := by omega
      have ha4 : addr = 0x100#32 ∨ addr = 0x101#32 ∨ addr = 0x102#32 ∨ addr = 0x103#32 := by
        rcases hc with h | h | h | h
        · exact Or.inl (by rw [h0, BitVec.eq_of_toNat_eq (y := 0#32) h]; rfl)
        · exact Or.inr (Or.inl (by rw [h0, BitVec.eq_of_toNat_eq (y := 1#32) h]; rfl))
        · exact Or.inr (Or.inr (Or.inl (by rw [h0, BitVec.eq_of_toNat_eq (y := 2#32) h]; rfl)))
        · exact Or.inr (Or.inr (Or.inr (by rw [h0, BitVec.eq_of_toNat_eq (y := 3#32) h]; rfl)))
      rcases ha4 with rfl | rfl | rfl | rfl <;>
        (unfold bioReadByte bioReadWord32 routeAddr; dsimp only
         rw [show ((_ &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true by decide,
             show ((_ &&& ~~~3#32).extractLsb' 2 10) = 64#10 by decide]
         simp only [↓reduceIte, hrw]; rfl)
    · intro addr ha; rw [mem_At_iff, Int.toBytes_length] at ha; rcases ha with ⟨j, hj, rfl⟩
      left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · intro addr ha; rw [mem_At_iff, Int.toBytes_length] at ha; rcases ha with ⟨j, hj, rfl⟩
      change ¬(0 ≤ _ ∧ _ < 0 + 12); simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsafe₀ : BioImageStreamSafe cid shared₀ bioBridgeDemoImg 0#32 dmem₀ := by
    refine ⟨?_, rfl, by decide, fun off ho => Or.inl (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; change off < 12 + 8 at ho; omega),
      fun addr ha => (by
        rw [mem_At_iff, Int.toBytes_length] at ha; rcases ha with ⟨j, hj, rfl⟩
        change ¬(0 ≤ _ ∧ _ < 0 + 12 + 8); simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      ?_, ?_⟩
    · intro pc heven hin; dsimp only; intro _
      have hlt : pc.toNat < 12 := by
        have h := hin.2.2; change (pc.setWidth 64).toNat < 0 + 12 at h
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := pc.isLt; omega)] at h; omega
      have hm2 : pc.toNat % 2 = 0 := by
        rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at heven; omega
      have hc : pc.toNat = 0 ∨ pc.toNat = 2 ∨ pc.toNat = 4 ∨
          pc.toNat = 6 ∨ pc.toNat = 8 ∨ pc.toNat = 10 := by omega
      rcases hc with h | h | h | h | h | h <;>
        (rw [h, show ∀ n, n - (0#32).toNat = n from Nat.sub_zero];
         first | (rw [ite_eq_left (by decide)]; intro _ _; rfl)
               | (rw [ite_eq_right (by decide)]; intro _; rfl))
    · intro off ho _; change off ≤ 12 at ho
      have hc : off = 0 ∨ off = 2 ∨ off = 4 ∨ off = 6 ∨ off = 8 ∨ off = 10 ∨ off = 12 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (unfold NoQuantaRdAt NoQuantaRdWord picoLatchedWord bioFetchHalf bioFetchWord32 bioReadHalf
         dsimp only; repeat rw [hread _ (by decide)]
         decide)
    · intro off d k rs1 rs2 imm64 ho _ hdec hop; change off < 12 at ho
      have hc : off = 0 ∨ off = 2 ∨ off = 4 ∨ off = 6 ∨ off = 8 ∨ off = 10 := by omega
      have hchk : (match bioDecode (bioFetchHalf cid shared₀ (0#32 + BitVec.ofNat 32 off))
          (bioFetchWord32 cid shared₀ (0#32 + BitVec.ofNat 32 off)) with
        | some di => match di.instr.op with
          | .BEQ .. | .BNE .. | .BLT .. | .BGE .. | .BLTU .. | .BGEU .. => true | _ => false
        | none => false) = false := by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (unfold bioFetchHalf bioFetchWord32 bioReadHalf; dsimp only
           repeat rw [hread _ (by decide)]
           decide)
      rw [hdec] at hchk; dsimp only at hchk; rw [hop] at hchk; cases k <;> cases hchk
  let resVal : BitVec 32 := a * b + 7#32
  let ks1 : Kraken.RISCV.MachineState 32 :=
    ⟨{ ks₀.data with regs := ks₀.data.regs.set .a2 (a * b) }, Int64.ofNat 4⟩
  let ks2 : Kraken.RISCV.MachineState 32 :=
    ⟨{ ks1.data with regs := ks1.data.regs.set .a2 resVal }, Int64.ofNat 8⟩
  let ks3 : Kraken.RISCV.MachineState 32 :=
    ⟨{ ks2.data with dmem := Mem.storeInt dmem₀ 0x100#32 4 resVal.toInt }, Int64.ofNat 12⟩
  have hload0 :
      Mem.loadInt dmem₀ 0x100#32 4 = some (Int.ofBytes (Int.toBytes 4 initWord.toInt)) := by
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
    have hg : ∀ k, k < 4 → dmem₀.get? (0x100#32 + BitVec.ofNat 32 k) =
        (Int.toBytes 4 initWord.toInt)[k]? := fun k hk =>
      get?_At_idx _ 0x100#32 k (by omega) (by rw [Int.toBytes_length]; decide)
    have hl0 := hg 0 (by omega); have hl1 := hg 1 (by omega)
    have hl2 := hg 2 (by omega); have hl3 := hg 3 (by omega); rw [BitVec.add_zero] at hl0
    have hlen : (Int.toBytes 4 initWord.toInt).length = 4 := Int.toBytes_length 4 _
    rcases hbs : Int.toBytes 4 initWord.toInt with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;>
      first | (rw [hbs] at hlen; cases hlen) | skip
    rw [hbs] at hl0 hl1 hl2 hl3
    simp only [List.range, List.range.loop, List.map, List.mapM, List.mapM.loop, id_eq,
      BitVec.add_zero, hl0, hl1, hl2, hl3, List.getElem?_cons_zero, List.getElem?_cons_succ]; rfl
  have hstep0 : byteStep1 Config.rv32imc bioBridgeDemoImg 0#32 ks₀ (· = ks1) := by
    refine byteStep1_of_fetch32 (show pcInImage 0#32 12 (Int64.ofNat 0) by decide) rfl
      (show (Int64.ofNat 0).toUInt64.toNat - (0#32).toNat + 4 ≤ 12 by decide)
      (by decide : decode32 .RV32 (readU32LE bioBridgeDemoImg 0) = some ⟨.MUL .a2 .a0 .a1⟩) ?_
    unfold execDecoded; dsimp only [Instr.interp, Directive.interp, Operation.interp,
      MachineData.setReg, Kraken.Effects.All, ks₀]
    rw [BioRegs.toRegFile_get_lt16 _ (by decide), BioRegs.toRegFile_get_lt16 _ (by decide)]; rfl
  have hstep1 : byteStep1 Config.rv32imc bioBridgeDemoImg 0#32 ks1 (· = ks2) := by
    refine byteStep1_of_fetch32 (show pcInImage 0#32 12 (Int64.ofNat 4) by decide)
      (show (Int64.ofNat 4).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 4).toUInt64.toNat - (0#32).toNat + 4 ≤ 12 by decide)
      (by decide : decode32 .RV32 (readU32LE bioBridgeDemoImg 4) =
        some ⟨.ADDI .a2 .a2 (.int64 7)⟩) ?_
    unfold execDecoded; dsimp only [Instr.interp, Directive.interp, Operation.interp,
      MachineData.setReg, Kraken.Effects.All]; rw [RegFile.get_set_same _ (by decide) (a * b)]; rfl
  have hstep2 : byteStep1 Config.rv32imc bioBridgeDemoImg 0#32 ks2 (· = ks3) := by
    refine byteStep1_of_fetch32 (show pcInImage 0#32 12 (Int64.ofNat 8) by decide)
      (show (Int64.ofNat 8).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 8).toUInt64.toNat - (0#32).toNat + 4 ≤ 12 by decide)
      (by decide : decode32 .RV32 (readU32LE bioBridgeDemoImg 8) =
        some ⟨.SW .a2 { base := .a3, offset := .int64 0 }⟩) ?_
    unfold execDecoded; dsimp only [Instr.interp, Directive.interp, Operation.interp,
      MachineData.store, MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits]
    have hga3 : ks2.data.regs.get .a3 = 0x100#32 := by
      dsimp only [ks2, ks1, ks₀]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          BioRegs.toRegFile_get_lt16 _ (by decide)]; rfl
    have hme : ∀ [Kraken.Labels] (p : Std.Rco Int64),
        ({ base := Reg.a3, offset := ConstExpr.int64 0 } : MemExpr).eval ks2.data.regs p =
          0x100#32 := by
      intro _ _; unfold MemExpr.eval; dsimp only [ConstExpr.interp!]; rw [hga3]; rfl
    simp only [hme, isAligned,
      show ((0x100#32 : BitVec 32).extractLsb' 0 2 == 0#2) = true from rfl, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, Kraken.Effects.All_require_write_access]
    change Kraken.Effects.All _ (match Mem.loadInt dmem₀ 0x100#32 4 with | some _ => _ | none => _)
    rw [hload0]; dsimp only [Kraken.Effects.All]; rfl
  have hev : Eventually (byteStep1 Config.rv32imc bioBridgeDemoImg 0#32)
      (fun ks => ks.pc = Int64.ofNat 12 ∧ ks = ks3) ks₀ :=
    .step ks₀ _ hstep0 fun _ h1 => by
      subst h1; exact .step ks1 _ hstep1 fun _ h2 => by
        subst h2; exact .step ks2 _ hstep2 fun _ h3 => by subst h3; exact .done ks3 ⟨rfl, rfl⟩
  obtain ⟨K, n, stepEnvs, q', core', shared', ks', hK, hlen, halign, hbio, hrun, hbdry',
    hrel', _, rfl, _, hoff', _, _, hfif, hgp, hevb, _, hflt, _, _⟩ :=
    kraken_eventually_refines_qPicoRv32_stream envs readys t0 hlive hbdry₀ hrel₀ hsafe₀ hev
  have hpc' : core'.pc = 12#32 := by
    have h := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hrel'.pcEq
    rw [show (Int64.ofBitVec (core'.pc.zeroExtend 64)).toBitVec = core'.pc.zeroExtend 64 from rfl,
        BitVec.eq_of_toNat_eq (by simp :
          ((core'.pc.zeroExtend 64).setWidth 32).toNat = core'.pc.toNat)] at h; exact h.symm
  have ha2' : core'.regs.get .a2 = resVal := by
    have h := hrel'.regsEq .a2 (by decide)
    rw [RegFile.get_set_same (r := .a2) _ (by decide) resVal] at h; exact h.symm
  have hmem100 : bioReadWord32 cid shared' 0x100#32 = resVal := by
    have hbyte : ∀ k < 4, (bioReadWord32 cid shared' 0x100#32).extractLsb' (8 * k) 8 =
        resVal.extractLsb' (8 * k) 8 := fun k hk => by
      have hg : ks3.data.dmem.get? (0x100#32 + BitVec.ofNat 32 k) =
          some ((Int.toBytes 4 resVal.toInt)[k]'(by rw [Int.toBytes_length]; exact hk)) := by
        dsimp only [ks3]; rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def,
          Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          get?_At _ 0x100#32 _ (by rw [Int.toBytes_length]; decide),
          show (0x100#32 + BitVec.ofNat 32 k - 0x100#32).toNat = k by
            rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega,
          List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hk)]; rfl
      have hrb := (hrel'.memEq _ _ hg).trans (toBytes4_getElem resVal k hk)
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;>
        (unfold bioReadByte bioReadWord32 routeAddr at hrb; unfold bioReadWord32 routeAddr
         rw [show ((0x100#32 + _) &&& ~~~3#32) = (0x100#32 &&& ~~~3#32) by decide] at hrb
         exact hrb)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hc : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    rcases hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [BitVec.getLsbD_extractLsb', h] using congrArg (·.getLsbD i) (hbyte 0 (by omega))
    · simpa [BitVec.getLsbD_extractLsb', show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
        using congrArg (·.getLsbD (i - 8)) (hbyte 1 (by omega))
    · simpa [BitVec.getLsbD_extractLsb', show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
        using congrArg (·.getLsbD (i - 16)) (hbyte 2 (by omega))
    · simpa [BitVec.getLsbD_extractLsb', show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
        using congrArg (·.getLsbD (i - 24)) (hbyte 3 (by omega))
  have hmem104 : bioReadWord32 cid shared' 0x104#32 = 0#32 := by
    rw [bioReadWord32_preserved_of_offDmem hflt hoff' (addr := 0x104#32) (by
      unfold BioWordDisjointFromDmem routeAddr; dsimp only
      rw [show ((0x104#32 &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true by decide]
      simp only [↓reduceIte]
      intro k hk hm; rw [mem_At_iff, Int.toBytes_length] at hm; rcases hm with ⟨j, hj, heq⟩
      have := congrArg BitVec.toNat heq
      rw [show 0#20 ++ (0x104#32 &&& ~~~3#32).extractLsb' 2 10 ++ 0#2 = 0x104#32 by decide] at this
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
    unfold bioReadWord32 routeAddr; dsimp only
    rw [show ((0x104#32 &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true by decide,
        show ((0x104#32 &&& ~~~3#32).extractLsb' 2 10) = 65#10 by decide]
    simp only [↓reduceIte, hrw, show (65#10 : BitVec 10) ≠ 64#10 by decide,
      show (65#10 : BitVec 10) ≠ 2#10 by decide, show (65#10 : BitVec 10) ≠ 1#10 by decide,
      show (65#10 : BitVec 10) ≠ 0#10 by decide]
  exact ⟨q₀, core₀, shared₀, K, n, stepEnvs, q', core', shared', hK, hlen, halign, hbio, hrun,
    hbdry', hpc', ha2', hmem100, hmem104, hfif, hgp, hevb⟩

/-! ## 5. Axiom Hygiene Guards (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.routeAddr_agrees_evalFilter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms routeAddr_agrees_evalFilter

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.coreSlice_imem_refines_bioCoreSteps_stream'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coreSlice_imem_refines_bioCoreSteps_stream

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.coreSlice_ldmem_refines_stream_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coreSlice_ldmem_refines_stream_nonvacuous

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.kraken_eventually_refines_qPicoRv32_stream'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kraken_eventually_refines_qPicoRv32_stream

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
