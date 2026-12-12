/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankTheorems
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaQuirkProps
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.SubsystemDatasheet
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopBdmaProj
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopImemNiLeaf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopImemNiProj
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x BIO Wave-3 Top-Level Datasheet Lift onto `qBioBdma` & `stepBioBdmaClosedLoop`
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopDatasheetLift`)

Closes the Layer L4 → Top-Level composition gap documented in `Bio/README.md` by lifting the key
Layer L4 security and datasheet theorems directly onto the real `11,849`-FF `qBioBdma`,
`qBioBdmaSiliconWrap` (at `test_se = 0#1`), and closed-loop `stepBioBdmaClosedLoop`
(`BioBdmaFullState` with all 4 `bioram1kx32` RAMs closed-loop):

1. **BDMA Protected-Region Exclusion, Top-Page Gutter, & `sfr_config[6..7]` Quirk on `qBioBdma`:**
   - `axi_aw_bodge_word_and_page`: `HclkGlue.axi_aw_bodge` preserves both the 4 KiB page (`pageOf`)
     and the 32-bit word (`&&& 0xfffffffc#32`), and equals `aw` identically when `w_strb = 0xf#4`.
   - `qBioBdma_bdma_protected_exclusion` & `qBioBdmaSiliconWrap_bdma_protected_exclusion`: over
     arbitrary multi-cycle execution of `11,849`-FF `qBioBdma` / `qBioBdmaSiliconWrap` (at
     `test_se = 0#1`), whenever `sfr_config[7] = 0#1`, NO read or write emitted on top-level
     `axim` or `bridge_cut` (`peri_axi2ahb`) ever presents an address in `Protected`.
     *Audit R99 `P1-9` note:* Post-CDC `axil_filter` exclusion holds **unconditionally** without
     any `a_restart` or `noEco13` precondition because `mem_filter`/`peri_filter` sit downstream
     of `mem_cdc`/`peri_cdc` directly on the external bus ports. By contrast, crossbar `DECERR` /
     1:1 read conservation (`BdmaIsolation.bdma_crossbar_window_and_decerr_trace`) explicitly
     requires `noEco13Crossbar`, which in `qBioBdma` is preserved only when the host does not
     assert per-core `a_restart[j]` mid-DMA-read (`a_restart = 0#4`).
   - `qBioBdma_top_page_always_gutter`: page `0xFFFFF` is unconditionally redirected to `gutter`
     on both `axim` and `bridge_cut`.
   - `qBioBdma_sfr_config_bit6_bit7_quirk`: combines `BioBdmaQuirkProps`'s `sfr_config[6]`
     invisibility with `sfr_config[7] = 1#1` disabling BOTH `mem_filter` and `peri_filter`.
2. **Closed-Loop Enabled-Core IMEM Non-Interference on `stepBioBdmaClosedLoop`:**
   - `stepBioBdmaClosedLoop_enSync_preserved` &
     `stepBioBdmaClosedLoop_imem_enabled_noninterference`:
     over arbitrary multi-cycle execution of `runBioBdmaClosedLoop`, while core `j` remains
     enabled (`en_sync[j] = 1#1`), arbitrary host APB activity on `apbs_imem[j]` never modifies
     any of the 4 `bioram1kx32` RAMs, never disturbs any of the 4 `qPicoRv32` cores or other
     functional flops, and produces bit-identical `imem_cmd[0..3]` and non-`apbx_imem` outputs.
3. **Top-Level `sfr_cfginfo`, Alias-Page Equivalence, Silicon IRQ Spec (+ `bio_bdma.sv:1067` Bug
   Witness on `qBioBdma`), & Disabled-Core FIFO Isolation:**
   - `qBioBdma_sfr_cfginfo`, `qBioBdma_alias_page_eq`, `qBioBdma_irq_silicon_spec`,
     `qBioBdma_irq_silicon_bug_witness`, `qBioBdma_disabled_cores_cannot_op_fifo`.
4. **Non-Vacuity Witness (`qBioBdma_top_datasheet_nonvacuous`):**
   Constructively exhibits states and inputs on `qBioBdma` / `stepBioBdmaClosedLoop` satisfying all
   hypotheses simultaneously.

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankTheorems
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaQuirkProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.SubsystemDatasheet

public section

/-- Field projections on `BioBdmaSiliconWrapIn` and `BioBdmaIn` for clean trace statements. -/
abbrev bioWrapTestSe (w : BioBdmaSiliconWrapIn.qtype.interp) : BitVec 1 := qget(w.test_se)
abbrev bioWrapInp (w : BioBdmaSiliconWrapIn.qtype.interp) : BioBdmaIn.qtype.interp :=
  qget(w.inner)
abbrev bioInAximRsp (i : BioBdmaIn.qtype.interp) : AxilRsp.qtype.interp :=
  qget(i.func.axim_rsp)
abbrev bioInBridgeCutAxiRsp (i : BioBdmaIn.qtype.interp) : AxilRsp.qtype.interp :=
  qget(i.func.bridge_cut.axiRsp)
abbrev bioInAhbmHready (i : BioBdmaIn.qtype.interp) : BitVec 1 :=
  qget(i.func.ahbm.hready)
abbrev bioStateSfrBank (s : BioBdmaState.qtype.interp) : BioSfrBankState.qtype.interp :=
  qget(s.sfrBank)
abbrev bioStateEvHi (s : BioBdmaState.qtype.interp) : BitVec 8 :=
  qget(s.sharedAclkGlue.event.aggregated_events_hi)
abbrev bioStateCdcL2pBank (s : BioBdmaState.qtype.interp) : CdcL2pBankState.qtype.interp :=
  qget(s.cdcL2pBank)

/-! ## 1. `HclkGlue.axi_aw_bodge` Word & 4 KiB Page Preservation (`<= std3`) -/

private theorem bv32_and_ffc_toNat (x : BitVec 32) :
    (x &&& 0xfffffffc#32).toNat = (x.toNat / 4) * 4 := by
  have hEq : x &&& 0xfffffffc#32 = (x >>> 2) <<< 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      decide_true, Bool.true_and]
    by_cases h2 : i < 2
    · have hcases : i = 0 ∨ i = 1 := by omega
      rcases hcases with rfl | rfl
      · rw [show (0xfffffffc#32 : BitVec 32).getLsbD 0 = false from rfl]; simp
      · rw [show (0xfffffffc#32 : BitVec 32).getLsbD 1 = false from rfl]; simp
    · have hMask : (0xfffffffc#32 : BitVec 32).getLsbD i = true := by
        have : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
            i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
            i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨
            i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hSub : 2 + (i - 2) = i := by omega
      simp [hMask, hSub, show ¬(i < 2) by omega]
  rw [hEq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  have hLt := x.isLt
  rw [Nat.shiftRight_eq_div_pow x.toNat 2, Nat.shiftLeft_eq _ 2, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_aligned_add_small_word (aw : BitVec 32) (off : BitVec 2) :
    let b := (aw &&& 0xfffffffc#32) + off.zeroExtend 32
    (b &&& 0xfffffffc#32) = (aw &&& 0xfffffffc#32) ∧ pageOf b = pageOf aw := by
  have hMod4 := bv32_and_ffc_toNat aw
  have hOffLt : off.toNat < 4 := off.isLt
  have hOffZE : (off.zeroExtend 32).toNat = off.toNat := by
    change (off.setWidth 32).toNat = off.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hAwLt := aw.isLt
  have hAddNat : ((aw &&& 0xfffffffc#32) + off.zeroExtend 32).toNat =
      (aw.toNat / 4) * 4 + off.toNat := by
    rw [BitVec.toNat_add, hMod4, hOffZE, Nat.mod_eq_of_lt (by omega)]
  have hDiv4 : ((aw &&& 0xfffffffc#32) + off.zeroExtend 32).toNat / 4 = aw.toNat / 4 := by
    rw [hAddNat]; omega
  have hDiv4096 : ((aw &&& 0xfffffffc#32) + off.zeroExtend 32).toNat / 4096 = aw.toNat / 4096 := by
    rw [hAddNat]; omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [bv32_and_ffc_toNat, hDiv4, hMod4]
  · unfold pageOf
    apply BitVec.eq_of_toNat_eq
    change (((aw &&& 0xfffffffc#32) + off.zeroExtend 32).toNat >>> 12) % 2 ^ 20 =
      (aw.toNat >>> 12) % 2 ^ 20
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show 2 ^ 12 = 4096 from rfl,
      hDiv4096]

/-- **AHB Size-Bodge Address Preservation (`axi_aw_bodge_word_and_page`, `<= std3`):**
Across ALL 32-bit `aw_addr`, ALL 4-bit `w_strb`, and ALL `hready`, `HclkGlue.axi_aw_bodge`
(`bio_bdma.sv:1483-1521`):
1. Preserves the 4 KiB page (`pageOf b = pageOf aw`), hence preserves `axil_filter` range
   membership `InAnyRange` identically.
2. Preserves the 32-bit word address (`b &&& 0xfffffffc#32 = aw &&& 0xfffffffc#32`).
3. Equals `aw` verbatim on full-word writes (`stb = 0xf#4`). -/
theorem axi_aw_bodge_word_and_page (aw : BitVec 32) (stb : BitVec 4) (hready : BitVec 1) :
    let b := (HclkGlueOut.ofQ (evalQFns qHclkGlue.body (HclkGlueIn.toQ
      { peri_cdc_axil_aw_addr := aw, peri_cdc_axil_w_strb := stb,
        ahbm_hready := hready }))).axi_aw_bodge
    pageOf b = pageOf aw ∧
    (b &&& 0xfffffffc#32) = (aw &&& 0xfffffffc#32) ∧
    (stb = 0xf#4 → b = aw) := by
  have hSpec := hclkGlue_ahb_size_bodge_spec aw stb hready
  dsimp only at hSpec ⊢
  refine ⟨?_, ?_, fun hf => (hSpec.2.2.2.2.2.2.2.1 hf).2.2⟩
  · by_cases h1 : stb = 0x1#4
    · rw [(hSpec.2.1 h1).2.2]
      have h := (bv32_aligned_add_small_word aw 0#2).2
      simpa only [show (0#2 : BitVec 2).zeroExtend 32 = 0#32 from rfl, BitVec.add_zero] using h
    · by_cases h2 : stb = 0x2#4
      · rw [(hSpec.2.2.1 h2).2.2]; exact (bv32_aligned_add_small_word aw 1#2).2
      · by_cases h4 : stb = 0x4#4
        · rw [(hSpec.2.2.2.1 h4).2.2]; exact (bv32_aligned_add_small_word aw 2#2).2
        · by_cases h8 : stb = 0x8#4
          · rw [(hSpec.2.2.2.2.1 h8).2.2]; exact (bv32_aligned_add_small_word aw 3#2).2
          · by_cases h3 : stb = 0x3#4
            · rw [(hSpec.2.2.2.2.2.1 h3).2.2]
              have h := (bv32_aligned_add_small_word aw 0#2).2
              simpa only [show (0#2 : BitVec 2).zeroExtend 32 = 0#32 from rfl,
                BitVec.add_zero] using h
            · by_cases hc : stb = 0xc#4
              · rw [(hSpec.2.2.2.2.2.2.1 hc).2.2]; exact (bv32_aligned_add_small_word aw 2#2).2
              · by_cases hf : stb = 0xf#4
                · rw [(hSpec.2.2.2.2.2.2.2.1 hf).2.2]
                · rw [(hSpec.2.2.2.2.2.2.2.2.1 h1 h2 h4 h8 h3 hc hf).2.2]
  · by_cases h1 : stb = 0x1#4
    · rw [(hSpec.2.1 h1).2.2]
      have h := (bv32_aligned_add_small_word aw 0#2).1
      simpa only [show (0#2 : BitVec 2).zeroExtend 32 = 0#32 from rfl, BitVec.add_zero] using h
    · by_cases h2 : stb = 0x2#4
      · rw [(hSpec.2.2.1 h2).2.2]; exact (bv32_aligned_add_small_word aw 1#2).1
      · by_cases h4 : stb = 0x4#4
        · rw [(hSpec.2.2.2.1 h4).2.2]; exact (bv32_aligned_add_small_word aw 2#2).1
        · by_cases h8 : stb = 0x8#4
          · rw [(hSpec.2.2.2.2.1 h8).2.2]; exact (bv32_aligned_add_small_word aw 3#2).1
          · by_cases h3 : stb = 0x3#4
            · rw [(hSpec.2.2.2.2.2.1 h3).2.2]
              have h := (bv32_aligned_add_small_word aw 0#2).1
              simpa only [show (0#2 : BitVec 2).zeroExtend 32 = 0#32 from rfl,
                BitVec.add_zero] using h
            · by_cases hc : stb = 0xc#4
              · rw [(hSpec.2.2.2.2.2.2.1 hc).2.2]; exact (bv32_aligned_add_small_word aw 2#2).1
              · by_cases hf : stb = 0xf#4
                · rw [(hSpec.2.2.2.2.2.2.2.1 hf).2.2]
                · rw [(hSpec.2.2.2.2.2.2.2.2.1 h1 h2 h4 h8 h3 hc hf).2.2]

private theorem inAnyRange_of_pageOf_eq {a b : BitVec 32} {cfg : AxilFilterCfg}
    (hEq : pageOf a = pageOf b) :
    InAnyRange a cfg ↔ InAnyRange b cfg := by
  simp only [InAnyRange, InRange, hEq]

/-! ## 2. Top-Level BDMA Protected-Region Exclusion, Top-Page Gutter, & Bit-6/7 Quirk (`<= std3`) -/

/-- **Top-Level BDMA Protected-Region Exclusion on `11,849`-FF `qBioBdma` (`<= std3`):**
Over ANY multi-cycle execution trace `tr : Nat → BioBdmaIn.qtype.interp` of the real `11,849`-FF
`qBioBdma` (with arbitrary 4-core programs, arbitrary `pclk`/`aclk`/`hclk`/`aclk↓` interleavings,
and ZERO `a_restart`/`noEco13` precondition — post-CDC `axil_filter` sits directly at the external
bus boundary; note Audit R99 `P1-9` applies only to crossbar `DECERR` / 1:1 read conservation,
which additionally requires `a_restart = 0#4` / `noEco13`):
At EVERY cycle `t` where `sfr_config[7] = 0#1` (`disable_filter_mem = 0`):
1. Both `axim.aw.addr` and `axim.ar.addr` lie inside one of the 4 SFR-programmed whitelist ranges
   or equal `mem_gutter`, and NEVER lie in `Protected`.
2. `bridge_cut.araddr` lies inside the 4 whitelist ranges or equals `peri_gutter`, and NEVER lies
   in `Protected`.
3. `bridge_cut.awaddr` (`HclkGlue.axi_aw_bodge` of `peri_filter.m.aw.addr`) lies inside the 4
   whitelist ranges OR shares the exact 32-bit word (`&&& 0xfffffffc#32`) and 4 KiB page of
   `peri_gutter` (and equals `peri_gutter` verbatim whenever `wstrb = 0xf#4`), and NEVER lies in
   `Protected` (provided `Protected` excludes the 4-byte word of `peri_gutter`). -/
theorem qBioBdma_bdma_protected_exclusion
    (s0 : BioBdmaState.qtype.interp) (tr : Nat → BioBdmaIn.qtype.interp)
    (Protected : BitVec 32 → Prop) (t : Nat)
    (hEn : (bioStateMainSfr (qBioBdma.stateAt s0 tr t)).coreFifo.config.extractLsb' 7 1 = 0#1)
    (hDisj : ∀ a, InAnyRange a (memFilterCfgOfState (bioStateMainSfr (qBioBdma.stateAt s0 tr t))) →
      ¬ Protected a)
    (hMemGutter : ¬ Protected (bioStateMainSfr (qBioBdma.stateAt s0 tr t)).dmaFilter.memGutter)
    (hPeriGutterWord : ∀ a, (a &&& 0xfffffffc#32) =
      ((bioStateMainSfr (qBioBdma.stateAt s0 tr t)).dmaFilter.periGutter &&& 0xfffffffc#32) →
      ¬ Protected a) :
    let st := qBioBdma.stateAt s0 tr t
    let ms := bioStateMainSfr st
    let out := qBioBdma.outAt s0 tr t
    let axim := bioOutAximAxil out
    let br := bioOutBridgeCutRec out
    (InAnyRange axim.aw.addr (memFilterCfgOfState ms) ∨ axim.aw.addr = ms.dmaFilter.memGutter) ∧
    (InAnyRange axim.ar.addr (memFilterCfgOfState ms) ∨ axim.ar.addr = ms.dmaFilter.memGutter) ∧
    (InAnyRange br.awaddr (periFilterCfgOfState ms) ∨
      ((br.awaddr &&& 0xfffffffc#32) = (ms.dmaFilter.periGutter &&& 0xfffffffc#32) ∧
       pageOf br.awaddr = pageOf ms.dmaFilter.periGutter ∧
       (br.wstrb = 0xf#4 → br.awaddr = ms.dmaFilter.periGutter))) ∧
    (InAnyRange br.araddr (periFilterCfgOfState ms) ∨ br.araddr = ms.dmaFilter.periGutter) ∧
    ¬ Protected axim.aw.addr ∧
    ¬ Protected axim.ar.addr ∧
    ¬ Protected br.awaddr ∧
    ¬ Protected br.araddr := by
  dsimp only [QSeqModule.outAt]
  let st := qBioBdma.stateAt s0 tr t
  let ms := bioStateMainSfr st
  let mIn : AxilFilterIn :=
    { s := (cdcOut (bioStateMemCdc st)).m
    , m := AxilRsp.ofQ (bioInAximRsp (tr t))
    , cfg := memFilterCfgOfState ms }
  let pIn : AxilFilterIn :=
    { s := (cdcOut (bioStatePeriCdc st)).m
    , m := AxilRsp.ofQ (bioInBridgeCutAxiRsp (tr t))
    , cfg := periFilterCfgOfState ms }
  have hProj := stepBioBdmaOf_bdma_filter_outs Axil.Adapter.qPicoAxilAdapter
    Axil.Crossbar.qCrossbar st (tr t)
  dsimp only at hProj
  have hProj' :
      bioOutAximAxil (qBioBdma.stepFn st (tr t)).2 = (evalFilter mIn).m ∧
      (bioOutBridgeCutRec (qBioBdma.stepFn st (tr t)).2).awaddr =
        (HclkGlueOut.ofQ (evalQFns qHclkGlue.body (HclkGlueIn.toQ
          { peri_cdc_axil_aw_addr := (evalFilter pIn).m.aw.addr
          , peri_cdc_axil_w_strb := (evalFilter pIn).m.w.strb
          , ahbm_hready := bioInAhbmHready (tr t) }))).axi_aw_bodge ∧
      (bioOutBridgeCutRec (qBioBdma.stepFn st (tr t)).2).araddr = (evalFilter pIn).m.ar.addr ∧
      (bioOutBridgeCutRec (qBioBdma.stepFn st (tr t)).2).wstrb = (evalFilter pIn).m.w.strb :=
    hProj
  have hPeriGutter : ¬ Protected ms.dmaFilter.periGutter := hPeriGutterWord _ rfl
  have hmIso := evalFilter_trace_isolation (fun _ => mIn) 0 hEn
  have hpIso := evalFilter_trace_isolation (fun _ => pIn) 0 hEn
  have hmExcl := evalFilter_trace_excludes_protected (fun _ => mIn) Protected 0 hEn
    hDisj hMemGutter
  have hpExcl := evalFilter_trace_excludes_protected (fun _ => pIn) Protected 0 hEn
    hDisj hPeriGutter
  have hBodge := axi_aw_bodge_word_and_page (evalFilter pIn).m.aw.addr (evalFilter pIn).m.w.strb
    (bioInAhbmHready (tr t))
  dsimp only at hBodge
  have hBrAw : InAnyRange (bioOutBridgeCutRec (qBioBdma.stepFn st (tr t)).2).awaddr
      (periFilterCfgOfState ms) ∨
      (((bioOutBridgeCutRec (qBioBdma.stepFn st (tr t)).2).awaddr &&& 0xfffffffc#32) =
        (ms.dmaFilter.periGutter &&& 0xfffffffc#32) ∧
       pageOf (bioOutBridgeCutRec (qBioBdma.stepFn st (tr t)).2).awaddr =
        pageOf ms.dmaFilter.periGutter ∧
       ((bioOutBridgeCutRec (qBioBdma.stepFn st (tr t)).2).wstrb = 0xf#4 →
        (bioOutBridgeCutRec (qBioBdma.stepFn st (tr t)).2).awaddr = ms.dmaFilter.periGutter)) := by
    rw [hProj'.2.1, hProj'.2.2.2]
    rcases hpIso.1 with hInR | hGut
    · exact Or.inl ((inAnyRange_of_pageOf_eq hBodge.1).mpr hInR)
    · right
      refine ⟨by rw [hBodge.2.1, hGut]; rfl, by rw [hBodge.1, hGut]; rfl,
        fun hF => (hBodge.2.2 hF).trans hGut⟩
  have hBrAwExcl : ¬ Protected (bioOutBridgeCutRec (qBioBdma.stepFn st (tr t)).2).awaddr := by
    rcases hBrAw with hInR | ⟨hW, _, _⟩
    · exact hDisj _ hInR
    · exact hPeriGutterWord _ hW
  change (InAnyRange (bioOutAximAxil (qBioBdma.stepFn st (tr t)).2).aw.addr
      (memFilterCfgOfState ms) ∨ _) ∧ _
  refine ⟨?_, ?_, hBrAw, ?_, ?_, ?_, hBrAwExcl, ?_⟩
  · rw [hProj'.1]; exact hmIso.1
  · rw [hProj'.1]; exact hmIso.2
  · rw [hProj'.2.2.1]; exact hpIso.2
  · rw [hProj'.1]; exact hmExcl.1
  · rw [hProj'.1]; exact hmExcl.2
  · rw [hProj'.2.2.1]; exact hpExcl.2

/-- **Silicon-Wrapper Trace Reduction (`qBioBdmaSiliconWrap_trace_test_se_zero`, `<= std3`):**
Whenever `test_se = 0#1` on every cycle, `qBioBdmaSiliconWrap.stateAt` and `.outAt` coincide
identically with `qBioBdma.stateAt` and `.outAt`. -/
theorem qBioBdmaSiliconWrap_trace_test_se_zero
    (s0 : BioBdmaState.qtype.interp) (tr : Nat → BioBdmaSiliconWrapIn.qtype.interp)
    (hSe : ∀ k, bioWrapTestSe (tr k) = 0#1) :
    let trFunc : Nat → BioBdmaIn.qtype.interp := fun k => bioWrapInp (tr k)
    (∀ k, qBioBdmaSiliconWrap.stateAt s0 tr k = qBioBdma.stateAt s0 trFunc k) ∧
    (∀ k, qBioBdmaSiliconWrap.outAt s0 tr k = qBioBdma.outAt s0 trFunc k) := by
  have hInpEq : ∀ k, tr k = (0#1, bioWrapInp (tr k), ()) := fun k => by
    have hk := hSe k
    generalize hW : tr k = w
    rw [hW] at hk
    rcases w with ⟨se, inp, ⟨⟩⟩
    have hse : se = 0#1 := hk; subst hse; rfl
  have hSt : ∀ k, qBioBdmaSiliconWrap.stateAt s0 tr k =
      qBioBdma.stateAt s0 (fun i => bioWrapInp (tr i)) k := by
    intro k; induction k with
    | zero => rfl
    | succ m ih =>
      dsimp only [QSeqModule.stateAt]
      rw [ih, hInpEq m, qBioBdmaSiliconWrap_test_se_zero]
      rfl
  refine ⟨hSt, fun k => ?_⟩
  dsimp only [QSeqModule.outAt]
  rw [hSt k, hInpEq k, qBioBdmaSiliconWrap_test_se_zero]
  rfl

/-- **Top-Level BDMA Protected-Region Exclusion on `qBioBdmaSiliconWrap` (`test_se = 0#1`,
`<= std3`):** Lifts `qBioBdma_bdma_protected_exclusion` directly onto the fabricated silicon-pin
wrapper `qBioBdmaSiliconWrap` (the exact target of whole-block CEC!). -/
theorem qBioBdmaSiliconWrap_bdma_protected_exclusion
    (s0 : BioBdmaState.qtype.interp) (tr : Nat → BioBdmaSiliconWrapIn.qtype.interp)
    (hSe : ∀ k, bioWrapTestSe (tr k) = 0#1)
    (Protected : BitVec 32 → Prop) (t : Nat)
    (hEn : (bioStateMainSfr (qBioBdmaSiliconWrap.stateAt s0 tr t)).coreFifo.config.extractLsb' 7 1 =
      0#1)
    (hDisj : ∀ a, InAnyRange a
      (memFilterCfgOfState (bioStateMainSfr (qBioBdmaSiliconWrap.stateAt s0 tr t))) →
      ¬ Protected a)
    (hMemGutter :
      ¬ Protected (bioStateMainSfr (qBioBdmaSiliconWrap.stateAt s0 tr t)).dmaFilter.memGutter)
    (hPeriGutterWord : ∀ a, (a &&& 0xfffffffc#32) =
      ((bioStateMainSfr (qBioBdmaSiliconWrap.stateAt s0 tr t)).dmaFilter.periGutter &&&
        0xfffffffc#32) → ¬ Protected a) :
    let out := qBioBdmaSiliconWrap.outAt s0 tr t
    let axim := bioOutAximAxil out
    let br := bioOutBridgeCutRec out
    ¬ Protected axim.aw.addr ∧ ¬ Protected axim.ar.addr ∧
    ¬ Protected br.awaddr ∧ ¬ Protected br.araddr := by
  have ⟨hSt, hOut⟩ := qBioBdmaSiliconWrap_trace_test_se_zero s0 tr hSe
  dsimp only at hSt hOut ⊢
  rw [hSt t] at hEn hDisj hMemGutter hPeriGutterWord
  have hExcl := qBioBdma_bdma_protected_exclusion s0 (fun k => bioWrapInp (tr k)) Protected t
    hEn hDisj hMemGutter hPeriGutterWord
  rw [hOut t]
  exact ⟨hExcl.2.2.2.2.1, hExcl.2.2.2.2.2.1, hExcl.2.2.2.2.2.2.1, hExcl.2.2.2.2.2.2.2⟩

/-- **Top-Page (`0xFFFFF`) Unconditionally Redirected to Gutter on `11,849`-FF `qBioBdma`
(`<= std3`):** Over any multi-cycle execution of `qBioBdma` where `sfr_config[7] = 0#1`, any
read or write targeting page `0xFFFFF` is redirected to `mem_gutter` on `axim`, to `peri_gutter`
on `bridge_cut.araddr`, and to `peri_gutter`'s 32-bit word (exact `peri_gutter` on `wstrb = 0xf#4`)
on `bridge_cut.awaddr`, regardless of ALL 4 programmed filter ranges! -/
theorem qBioBdma_top_page_always_gutter
    (s0 : BioBdmaState.qtype.interp) (tr : Nat → BioBdmaIn.qtype.interp) (t : Nat)
    (hEn : (bioStateMainSfr (qBioBdma.stateAt s0 tr t)).coreFifo.config.extractLsb' 7 1 = 0#1) :
    let st := qBioBdma.stateAt s0 tr t
    let ms := bioStateMainSfr st
    let out := qBioBdma.outAt s0 tr t
    let axim := bioOutAximAxil out
    let br := bioOutBridgeCutRec out
    (pageOf (cdcOut (bioStateMemCdc st)).m.aw.addr = 0xFFFFF#20 →
      axim.aw.addr = ms.dmaFilter.memGutter) ∧
    (pageOf (cdcOut (bioStateMemCdc st)).m.ar.addr = 0xFFFFF#20 →
      axim.ar.addr = ms.dmaFilter.memGutter) ∧
    (pageOf (cdcOut (bioStatePeriCdc st)).m.aw.addr = 0xFFFFF#20 →
      (br.awaddr &&& 0xfffffffc#32) = (ms.dmaFilter.periGutter &&& 0xfffffffc#32) ∧
      pageOf br.awaddr = pageOf ms.dmaFilter.periGutter ∧
      (br.wstrb = 0xf#4 → br.awaddr = ms.dmaFilter.periGutter)) ∧
    (pageOf (cdcOut (bioStatePeriCdc st)).m.ar.addr = 0xFFFFF#20 →
      br.araddr = ms.dmaFilter.periGutter) := by
  dsimp only [QSeqModule.outAt]
  let st := qBioBdma.stateAt s0 tr t
  let ms := bioStateMainSfr st
  let mIn : AxilFilterIn :=
    { s := (cdcOut (bioStateMemCdc st)).m
    , m := AxilRsp.ofQ (bioInAximRsp (tr t))
    , cfg := memFilterCfgOfState ms }
  let pIn : AxilFilterIn :=
    { s := (cdcOut (bioStatePeriCdc st)).m
    , m := AxilRsp.ofQ (bioInBridgeCutAxiRsp (tr t))
    , cfg := periFilterCfgOfState ms }
  have hProj := stepBioBdmaOf_bdma_filter_outs Axil.Adapter.qPicoAxilAdapter
    Axil.Crossbar.qCrossbar st (tr t)
  dsimp only at hProj
  have hProj' :
      bioOutAximAxil (qBioBdma.stepFn st (tr t)).2 = (evalFilter mIn).m ∧
      (bioOutBridgeCutRec (qBioBdma.stepFn st (tr t)).2).awaddr =
        (HclkGlueOut.ofQ (evalQFns qHclkGlue.body (HclkGlueIn.toQ
          { peri_cdc_axil_aw_addr := (evalFilter pIn).m.aw.addr
          , peri_cdc_axil_w_strb := (evalFilter pIn).m.w.strb
          , ahbm_hready := bioInAhbmHready (tr t) }))).axi_aw_bodge ∧
      (bioOutBridgeCutRec (qBioBdma.stepFn st (tr t)).2).araddr = (evalFilter pIn).m.ar.addr ∧
      (bioOutBridgeCutRec (qBioBdma.stepFn st (tr t)).2).wstrb = (evalFilter pIn).m.w.strb :=
    hProj
  have hBodge := axi_aw_bodge_word_and_page (evalFilter pIn).m.aw.addr (evalFilter pIn).m.w.strb
    (bioInAhbmHready (tr t))
  dsimp only at hBodge
  change (pageOf (cdcOut (bioStateMemCdc st)).m.aw.addr = 0xFFFFF#20 →
    (bioOutAximAxil (qBioBdma.stepFn st (tr t)).2).aw.addr = ms.dmaFilter.memGutter) ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hTop; rw [hProj'.1]; exact evalFilter_top_page_always_gutter mIn hEn hTop
  · intro hTop; rw [hProj'.1]
    exact (evalFilter_disallowed_read mIn hEn
      (fun ⟨k, hk⟩ => inRange_top_page_unmatchable _ _ _ hTop hk)).1
  · intro hTop
    have hGut := evalFilter_top_page_always_gutter pIn hEn hTop
    rw [hProj'.2.1, hProj'.2.2.2]
    exact ⟨by rw [hBodge.2.1, hGut]; rfl, by rw [hBodge.1, hGut]; rfl,
      fun hf => (hBodge.2.2 hf).trans hGut⟩
  · intro hTop; rw [hProj'.2.2.1]
    exact (evalFilter_disallowed_read pIn hEn
      (fun ⟨k, hk⟩ => inRange_top_page_unmatchable _ _ _ hTop hk)).1

/-- **Top-Level Silicon Wiring Quirk (`bio_bdma.sv:1478`, `sfr_config[6]` vs `sfr_config[7]`,
`<= std3`):** On the real `11,849`-FF `qBioBdma`:
1. Flipping `sfr_config[6]` (`disable_filter_peri`) has ZERO observable effect on `bridge_cut`,
   `axim`, `ahbm`, `bio_gpio_po`, `bio_gpio_oe`, `irq`, or `imem_cmd`.
2. Setting `sfr_config[7] = 1#1` (`disable_filter_mem = 1`, even when `sfr_config[6] = 0#1`!)
   disables BOTH `mem_filter` (`axim` forwards raw `mem_cdc`) and `peri_filter` (`bridge_cut`
   forwards raw `peri_cdc` through `axi_aw_bodge`). -/
theorem qBioBdma_sfr_config_bit6_bit7_quirk
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) :
    let cfg' := qget(st.sfrBank.main.coreFifo.config) ^^^ 0x040#10
    let st' : BioBdmaState.qtype.interp := qupd(st with sfrBank :=
      qupd(qget(st.sfrBank) with main :=
        qupd(qget(st.sfrBank.main) with coreFifo :=
          qupd(qget(st.sfrBank.main.coreFifo) with config := cfg'))))
    let o1 := (qBioBdma.stepFn st inp).2
    let o2 := (qBioBdma.stepFn st' inp).2
    (bioOutBridgeCut o2 = bioOutBridgeCut o1 ∧
     bioOutAxim o2 = bioOutAxim o1 ∧
     bioOutAhbm o2 = bioOutAhbm o1 ∧
     bioOutGpioPo o2 = bioOutGpioPo o1 ∧
     bioOutGpioOe o2 = bioOutGpioOe o1 ∧
     bioOutIrq o2 = bioOutIrq o1 ∧
     bioOutImemCmd o2 = bioOutImemCmd o1) ∧
    ((bioStateMainSfr st).coreFifo.config.extractLsb' 7 1 = 1#1 →
      let mRaw := (cdcOut (bioStateMemCdc st)).m
      let pRaw := (cdcOut (bioStatePeriCdc st)).m
      bioOutAximAxil o1 = mRaw ∧
      (bioOutBridgeCutRec o1).araddr = pRaw.ar.addr ∧
      (bioOutBridgeCutRec o1).wstrb = pRaw.w.strb ∧
      (bioOutBridgeCutRec o1).awaddr =
        (HclkGlueOut.ofQ (evalQFns qHclkGlue.body (HclkGlueIn.toQ
          { peri_cdc_axil_aw_addr := pRaw.aw.addr
          , peri_cdc_axil_w_strb  := pRaw.w.strb
          , ahbm_hready           := qget(inp.func.ahbm.hready) }))).axi_aw_bodge) := by
  refine ⟨stepBioBdma_disable_filter_peri_ignored st inp, ?_⟩
  intro hDis7
  have hProj := stepBioBdmaOf_bdma_filter_outs Axil.Adapter.qPicoAxilAdapter
    Axil.Crossbar.qCrossbar st inp
  dsimp only at hProj ⊢
  have hBypass : ∀ (fIn : AxilFilterIn), fIn.cfg.disable_filter = 1#1 →
      (evalFilter fIn).m = fIn.s := fun fIn hD => by
    rw [evalFilter_spec]; simp [filterAddr, filterAllowedBool, hD]
  have hmB : (evalFilter
      { s := (cdcOut (bioStateMemCdc st)).m
      , m := AxilRsp.ofQ qget(inp.func.axim_rsp)
      , cfg := memFilterCfgOfState (bioStateMainSfr st) }).m =
      (cdcOut (bioStateMemCdc st)).m :=
    hBypass _ hDis7
  have hpB : (evalFilter
      { s := (cdcOut (bioStatePeriCdc st)).m
      , m := AxilRsp.ofQ qget(inp.func.bridge_cut.axiRsp)
      , cfg := periFilterCfgOfState (bioStateMainSfr st) }).m =
      (cdcOut (bioStatePeriCdc st)).m :=
    hBypass _ hDis7
  dsimp only [qBioBdma]
  rw [hProj.1, hProj.2.1, hProj.2.2.1, hProj.2.2.2, hmB, hpB]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 3. Top-Level Closed-Loop IMEM Enabled-Core Non-Interference (`<= std3`) -/

/-- Agreement of two closed-loop `BioBdmaFullState` values everywhere except core `j`'s host-APB
IMEM synchronizer flops and the shared `hostRdata` readback mux (all 4 `bioram1kx32` RAMs and all
4 `qPicoRv32` cores match bit-for-bit!). -/
@[expose] def BioBdmaFullEqExceptHostImemApb (j : Fin 4) (f1 f2 : BioBdmaFullState) : Prop :=
  BioBdmaChipEqExceptHostImemApb j f1.chip f2.chip ∧ f1.rams = f2.rams

/-- Agreement of two `BioBdmaClosedLoopIn` bundles everywhere except `apbs_imem[j]`. -/
@[expose] def BioBdmaClosedLoopInEqExceptImemApb (j : Fin 4)
    (i1 i2 : BioBdmaClosedLoopIn) : Prop :=
  i1.ticks = i2.ticks ∧
  i1.reset_n = i2.reset_n ∧
  i1.cmatpg = i2.cmatpg ∧
  i1.cmbist = i2.cmbist ∧
  i1.sramtrm = i2.sramtrm ∧
  i1.rbif_ramtrm = i2.rbif_ramtrm ∧
  i1.bio_gpio_pi = i2.bio_gpio_pi ∧
  i1.dmareq = i2.dmareq ∧
  i1.apbs = i2.apbs ∧
  (∀ k : Fin 4, k ≠ j →
    i1.apbs_imem.getD (QType.default ApbSlaveIn.qtype) k.val =
      i2.apbs_imem.getD (QType.default ApbSlaveIn.qtype) k.val) ∧
  i1.apbs_fifo = i2.apbs_fifo ∧
  i1.axim_rsp = i2.axim_rsp ∧
  i1.ahbm = i2.ahbm ∧
  i1.bridge_cut = i2.bridge_cut

theorem bioBdmaFullEqExceptHostImemApb_refl (j : Fin 4) (f : BioBdmaFullState) :
    BioBdmaFullEqExceptHostImemApb j f f :=
  ⟨bioBdmaChipEqExceptHostImemApb_refl j f.chip, rfl⟩

/-- Closed-loop `en_sync[j] = 1#1` preservation across `stepBioBdmaClosedLoop` (`<= std3`). -/
theorem stepBioBdmaClosedLoop_enSync_preserved
    (st : BioBdmaFullState) (inp : BioBdmaClosedLoopIn) (j : Fin 4)
    (hEn : (bioStatePerCoreGlue st.chip j).en_sync = 1#1)
    (hRstN : inp.reset_n = 1#1)
    (hKeep : qget(inp.ticks.tick_aclk) = 0#1 ∨
      (bioStateMainSfr st.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 1#1) :
    (bioStatePerCoreGlue (stepBioBdmaClosedLoop st inp).1.chip j).en_sync = 1#1 :=
  stepBioBdmaOf_enSync_preserved Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar
    st.chip (feedBioRams4 st.rams inp) j hEn hRstN hKeep

/-- Single-step closed-loop IMEM enabled-core non-interference on `stepBioBdmaClosedLoop`
(`<= std3`). -/
theorem stepBioBdmaClosedLoop_imem_enabled_noninterference_step
    (j : Fin 4) (f1 f2 : BioBdmaFullState) (i1 i2 : BioBdmaClosedLoopIn)
    (hEn : (bioStatePerCoreGlue f1.chip j).en_sync = 1#1)
    (hSt : BioBdmaFullEqExceptHostImemApb j f1 f2)
    (hIn : BioBdmaClosedLoopInEqExceptImemApb j i1 i2) :
    let r1 := stepBioBdmaClosedLoop f1 i1
    let r2 := stepBioBdmaClosedLoop f2 i2
    BioBdmaFullEqExceptHostImemApb j r1.1 r2.1 ∧
    BioBdmaOutEqExceptImemPrdata r1.2 r2.2 := by
  rcases hSt with ⟨hChip, hRams⟩
  rcases hIn with ⟨hT, hRn, hCm, hCb, hStm, hRtrm, hGpi, hDrq, hApbs, hApbOth,
    hApbf, hAxr, hAhb, hBr⟩
  have hFeedIn :
      BioBdmaInEqExceptImemApb j (feedBioRams4 f1.rams i1) (feedBioRams4 f2.rams i2) := by
    refine ⟨hT, hRn, hCm, hCb, hStm, hRtrm, hGpi, hDrq, hApbs, hApbOth, hApbf, hAxr, hAhb, ?_, hBr⟩
    dsimp only [feedBioRams4, QPath.get, QType.structGetAt]; rw [hRams]
  have hStep := stepBioBdmaOf_imem_enabled_noninterference_step
    Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar j
    f1.chip f2.chip (feedBioRams4 f1.rams i1) (feedBioRams4 f2.rams i2) hEn hChip hFeedIn
  have hImemCmd :
      bioOutImemCmd (qBioBdma.stepFn f1.chip (feedBioRams4 f1.rams i1)).2 =
      bioOutImemCmd (qBioBdma.stepFn f2.chip (feedBioRams4 f2.rams i2)).2 :=
    hStep.2.2.2.2.2.2.2.2.2.1
  dsimp only [stepBioBdmaClosedLoop, stepBioBdmaClosedLoopOf]
  refine ⟨⟨hStep.1, ?_⟩, hStep.2⟩
  dsimp only [stepBioRams4]
  change (if qget(i1.ticks.tick_aclk) = 1#1 ∧ i1.cmatpg = 0#1 ∧ i1.cmbist = 0#1 then
      fun j => (bioram1kx32Step (f1.rams j)
        (bioramCmdFromInterp
          ((bioOutImemCmd (qBioBdma.stepFn f1.chip (feedBioRams4 f1.rams i1)).2).getD _ j.val))).1
    else f1.rams) =
    (if qget(i2.ticks.tick_aclk) = 1#1 ∧ i2.cmatpg = 0#1 ∧ i2.cmbist = 0#1 then
      fun j => (bioram1kx32Step (f2.rams j)
        (bioramCmdFromInterp
          ((bioOutImemCmd (qBioBdma.stepFn f2.chip (feedBioRams4 f2.rams i2)).2).getD _ j.val))).1
    else f2.rams)
  rw [hImemCmd, hT, hCm, hCb, hRams]

/-- **Multi-Cycle Closed-Loop IMEM Enabled-Core Non-Interference on `stepBioBdmaClosedLoop`
(`<= std3`):** Over ANY `n`-cycle execution of `runBioBdmaClosedLoop` (`11,849`-FF `qBioBdma`
coupled closed-loop with all 4 `bioram1kx32` RAMs!), while core `j` stays enabled
(`en_sync[j] = 1#1` for all `t < n`), arbitrary host APB activity on `apbs_imem[j]` NEVER modifies
ANY of the 4 `bioram1kx32` RAMs (`rams`), NEVER interferes with core `j` (or any other core's
execution or `imem_cmd`), and yields bit-identical chip state outside core `j`'s host-APB sync
flops & `hostRdata` plus bit-identical non-`apbx_imem` outputs at every cycle! -/
theorem stepBioBdmaClosedLoop_imem_enabled_noninterference
    (j : Fin 4) (f1 f2 : BioBdmaFullState)
    (tr1 tr2 : Nat → BioBdmaClosedLoopIn) (n : Nat)
    (hInit : BioBdmaFullEqExceptHostImemApb j f1 f2)
    (hTr : ∀ t < n, BioBdmaClosedLoopInEqExceptImemApb j (tr1 t) (tr2 t))
    (hEn : ∀ t < n,
      (bioStatePerCoreGlue (runBioBdmaClosedLoop f1 tr1 t).chip j).en_sync = 1#1) :
    (∀ t ≤ n,
      BioBdmaFullEqExceptHostImemApb j
        (runBioBdmaClosedLoop f1 tr1 t) (runBioBdmaClosedLoop f2 tr2 t)) ∧
    (∀ t ≤ n,
      (runBioBdmaClosedLoop f1 tr1 t).rams = (runBioBdmaClosedLoop f2 tr2 t).rams) ∧
    (∀ t < n,
      BioBdmaOutEqExceptImemPrdata
        (stepBioBdmaClosedLoop (runBioBdmaClosedLoop f1 tr1 t) (tr1 t)).2
        (stepBioBdmaClosedLoop (runBioBdmaClosedLoop f2 tr2 t) (tr2 t)).2) := by
  have hState : ∀ t ≤ n,
      BioBdmaFullEqExceptHostImemApb j
        (runBioBdmaClosedLoop f1 tr1 t) (runBioBdmaClosedLoop f2 tr2 t) := by
    intro t
    induction t with
    | zero => intro _; exact hInit
    | succ m ih =>
      intro hm
      have hlt : m < n := by omega
      exact (stepBioBdmaClosedLoop_imem_enabled_noninterference_step j _ _ (tr1 m) (tr2 m)
        (hEn m hlt) (ih (by omega)) (hTr m hlt)).1
  refine ⟨hState, fun t ht => (hState t ht).2, fun t ht => ?_⟩
  exact (stepBioBdmaClosedLoop_imem_enabled_noninterference_step j _ _ (tr1 t) (tr2 t)
    (hEn t ht) (hState t (Nat.le_of_lt ht)) (hTr t ht)).2

/-! ## 4. Top-Level `sfr_cfginfo`, Alias-Page Equivalence, IRQ Silicon Spec & Bug Witness, &
Disabled-Core FIFO Isolation (`<= std3`) -/

/-- **Top-Level `sfr_cfginfo` Readback on `qBioBdma` & `stepBioBdmaClosedLoop` (`<= std3`):**
Reading APB offset `0x004` at any cycle of `qBioBdma` (and `stepBioBdmaClosedLoop`) returns the
silicon hardware ID `0x10000408` with `pready = 1`, `pslverr = 0`. -/
theorem qBioBdma_sfr_cfginfo
    (st : BioBdmaFullState) (inp : BioBdmaClosedLoopIn)
    (hPsel : qget(inp.apbs.psel) = 1#1) (hPaddr : qget(inp.apbs.paddr) = 0x004#12)
    (hPenable : qget(inp.apbs.penable) = 1#1) (hPwrite : qget(inp.apbs.pwrite) = 0#1) :
    bioOutApbx (qBioBdma.stepFn st.chip (feedBioRams4 st.rams inp)).2 =
      (0x10000408#32, 1#1, 0#1, ()) ∧
    bioOutApbx (stepBioBdmaClosedLoop st inp).2 = (0x10000408#32, 1#1, 0#1, ()) :=
  ⟨stepBioBdma_sfr_cfginfo_readback st.chip (feedBioRams4 st.rams inp)
     hPsel hPaddr hPenable hPwrite,
   stepBioBdmaClosedLoop_sfr_cfginfo_readback st inp hPsel hPaddr hPenable hPwrite⟩

/-- **Top-Level Alias-Page Status Readback Equivalence on `11,849`-FF `qBioBdma` (`<= std3`):**
Lifts `SubsystemDatasheet.bio_alias_page_equivalence` directly onto `qBioBdma`: reading `FLEVEL`
(`0x00C`), `RXF[p]` (`0x020 + 4*p`), or `EVENT_STATUS` (`0x040`) on alias page `p` (`apbs_fifo[p]`)
returns the **exact same `ApbSlaveOut`** as on main APB `apbs`! -/
theorem qBioBdma_alias_page_eq
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp)
    (p : Fin 4) (addr : BitVec 12)
    (hAddr : addr = BitVec.ofNat 12 addrFlevel ∨
             addr = BitVec.ofNat 12 (addrAliasRxf p.1) ∨
             addr = BitVec.ofNat 12 addrEventStatus)
    (hMain : ApbSlaveIn.ofQ qget(inp.func.apbs) = apbReadAccessRec addr)
    (hPage : ApbSlaveIn.ofQ
      (qget(inp.func.apbs_fifo).getD (QType.default ApbSlaveIn.qtype) p.val) =
      apbReadAccessRec addr) :
    let out := (qBioBdma.stepFn st inp).2
    bioOutApbxFifo out p = ApbSlaveOut.ofQ (bioOutApbx out) := by
  obtain ⟨bankIn, _, hApbs, hFifo, hOutMain, hOutAlias⟩ :=
    stepBioBdmaOf_apb_outs Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar st inp p
  have hMain' : bankIn.apbs = apbReadAccessRec addr := hApbs.trans hMain
  have hPage' : bankIn.apbsFifo.getD apbIdleRec p.1 = apbReadAccessRec addr := by
    have hGet : ∀ (v : (QType.array ApbSlaveIn.qtype 4).interp) (q : Fin 4),
        (QVec.cons (ApbSlaveIn.ofQ (v.getD (QType.default ApbSlaveIn.qtype) 0))
          (QVec.cons (ApbSlaveIn.ofQ (v.getD (QType.default ApbSlaveIn.qtype) 1))
            (QVec.cons (ApbSlaveIn.ofQ (v.getD (QType.default ApbSlaveIn.qtype) 2))
              (QVec.cons (ApbSlaveIn.ofQ (v.getD (QType.default ApbSlaveIn.qtype) 3))
                .nil)))).getD apbIdleRec q.val =
          ApbSlaveIn.ofQ (v.getD (QType.default ApbSlaveIn.qtype) q.val) := by
      intro v ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [hFifo, hGet]
    exact hPage
  have hMatch := qBioSfrBank_alias_exact_match p (BioSfrBankState.ofQ qget(st.sfrBank))
    bankIn addr hAddr hMain' hPage'
  dsimp only [qBioBdma] at hMatch ⊢
  rw [hOutAlias, hOutMain]
  exact hMatch

/-- **Top-Level Silicon IRQ Semantics on `11,849`-FF `qBioBdma` (`<= std3`):**
Lifts `SubsystemDatasheet.bio_irq_silicon_spec` directly onto `qBioBdma`:
1. Top-level output `out.irq` equals the Moore register `st.pclkGlue.irq.irq`.
2. On every active `tick_pclk = 1#1, reset_n = 1#1` cycle, next `irq_agg_q` and `irq[0..3]` satisfy
   the exact silicon `bio_bdma.sv:1067` equations (where edge-triggered `irq[1..3]` gate against
   `~irq_agg_q[0]`!).
3. When `reset_n = 0#1`, next `irq = 0#4` asynchronously regardless of `tick_pclk`. -/
theorem qBioBdma_irq_silicon_spec
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) :
    let res := qBioBdma.stepFn st inp
    let ms := bioStateMainSfr st
    let ev := bioStateAggEvents st
    let irq0 := bioStateIrqGlue st
    let next := bioStateIrqGlue res.1
    let a0 := (ms.qdivIoIrq.irqmask.getD 0#32 0 &&& ev) != 0#32
    let a1 := (ms.qdivIoIrq.irqmask.getD 0#32 1 &&& ev) != 0#32
    let a2 := (ms.qdivIoIrq.irqmask.getD 0#32 2 &&& ev) != 0#32
    let a3 := (ms.qdivIoIrq.irqmask.getD 0#32 3 &&& ev) != 0#32
    let prev0 := irq0.irq_agg_q.getLsbD 0
    let ed := ms.qdivIoIrq.irqEdge
    bioOutIrq res.2 = irq0.irq ∧
    (qget(inp.ticks.tick_pclk) = 1#1 → qget(inp.func.reset_n) = 1#1 →
      next.irq_agg_q = BitVec.ofBool a0 ∧
      next.irq.getLsbD 0 = (if ed.getLsbD 0 then a0 && !prev0 else a0) ∧
      next.irq.getLsbD 1 = (if ed.getLsbD 1 then a1 && !prev0 else a1) ∧
      next.irq.getLsbD 2 = (if ed.getLsbD 2 then a2 && !prev0 else a2) ∧
      next.irq.getLsbD 3 = (if ed.getLsbD 3 then a3 && !prev0 else a3)) ∧
    (qget(inp.func.reset_n) = 0#1 → next.irq = 0#4) := by
  have hProj := stepBioBdmaOf_irq_proj Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar st inp
  dsimp only [qBioBdma] at hProj ⊢
  refine ⟨hProj.1, fun hTkP hRstN => ?_, hProj.2.2⟩
  rw [hProj.2.1 hTkP]
  exact qIrqGlue_step_spec (bioStateIrqGlue st) _ hRstN

/-- **Top-Level Silicon IRQ Bug Witness (`bio_bdma.sv:1067` `irq_agg_q[0]` truncation) Directly on
`11,849`-FF `qBioBdma` (`<= std3`):**
For ANY `11,849`-FF `qBioBdma` state configured with `irqmask0 = 0x1`, `irqmask1 = 0x2`,
`irq_edge = 0b0010` (ch1 edge-triggered), `irq_agg_q = 0#1`:
- **Trace A (buggy suppression):** stepping `qBioBdma.stepFn` on `tick_pclk = 1#1, reset_n = 1#1`
  with `aggEvents = 0x1#32` latches `irq_agg_q = 1#1` and `irq[1] = false`; then on a subsequent
  state with `aggEvents = 0x3#32` (ch1 rising `0 → 1` while ch0 stays active!), stepping
  `qBioBdma.stepFn` keeps **`irq[1] = false`** (observed directly on top-level `bioOutIrq`!).
- **Trace B (contrast with ch0 inactive):** stepping `qBioBdma.stepFn` with `aggEvents = 0x0#32`
  keeps `irq_agg_q = 0#1`; then with `aggEvents = 0x3#32`, stepping `qBioBdma.stepFn` fires
  **`irq[1] = true`** (observed directly on top-level `bioOutIrq`!). -/
theorem qBioBdma_irq_silicon_bug_witness
    (sA0 sA1' sB0 sB1' : BioBdmaState.qtype.interp)
    (inp0 inp1 inpObs : BioBdmaIn.qtype.interp)
    (hTk0 : qget(inp0.ticks.tick_pclk) = 1#1) (hRn0 : qget(inp0.func.reset_n) = 1#1)
    (hTk1 : qget(inp1.ticks.tick_pclk) = 1#1) (hRn1 : qget(inp1.func.reset_n) = 1#1)
    (hCfg : ∀ s ∈ [sA0, sA1', sB0, sB1'],
      (bioStateMainSfr s).qdivIoIrq.irqmask.getD 0#32 0 = 0x1#32 ∧
      (bioStateMainSfr s).qdivIoIrq.irqmask.getD 0#32 1 = 0x2#32 ∧
      (bioStateMainSfr s).qdivIoIrq.irqEdge = 0b0010#4)
    (hIrqA0 : (bioStateIrqGlue sA0).irq_agg_q = 0#1)
    (hEvA0 : bioStateAggEvents sA0 = 0x1#32)
    (hEvB0 : bioStateAggEvents sB0 = 0x0#32)
    (hLinkA : bioStateIrqGlue sA1' = bioStateIrqGlue (qBioBdma.stepFn sA0 inp0).1)
    (hLinkB : bioStateIrqGlue sB1' = bioStateIrqGlue (qBioBdma.stepFn sB0 inp0).1)
    (hEvA1 : bioStateAggEvents sA1' = 0x3#32)
    (hEvB1 : bioStateAggEvents sB1' = 0x3#32) :
    let sA1 := (qBioBdma.stepFn sA0 inp0).1
    let sA2 := (qBioBdma.stepFn sA1' inp1).1
    let sB1 := (qBioBdma.stepFn sB0 inp0).1
    let sB2 := (qBioBdma.stepFn sB1' inp1).1
    (bioStateIrqGlue sA1).irq_agg_q = 1#1 ∧
    (bioStateIrqGlue sA1).irq.getLsbD 1 = false ∧
    (bioOutIrq (qBioBdma.stepFn sA2 inpObs).2).getLsbD 1 = false ∧
    (bioStateIrqGlue sB1).irq_agg_q = 0#1 ∧
    (bioOutIrq (qBioBdma.stepFn sB2 inpObs).2).getLsbD 1 = true := by
  have cA0 := hCfg sA0 (by simp); have cA1 := hCfg sA1' (by simp)
  have cB0 := hCfg sB0 (by simp); have cB1 := hCfg sB1' (by simp)
  have spA0 := (qBioBdma_irq_silicon_spec sA0 inp0).2.1 hTk0 hRn0
  have spA1 := (qBioBdma_irq_silicon_spec sA1' inp1).2.1 hTk1 hRn1
  have spB0 := (qBioBdma_irq_silicon_spec sB0 inp0).2.1 hTk0 hRn0
  have spB1 := (qBioBdma_irq_silicon_spec sB1' inp1).2.1 hTk1 hRn1
  have obsA2 := (qBioBdma_irq_silicon_spec (qBioBdma.stepFn sA1' inp1).1 inpObs).1
  have obsB2 := (qBioBdma_irq_silicon_spec (qBioBdma.stepFn sB1' inp1).1 inpObs).1
  dsimp only at spA0 spA1 spB0 spB1 obsA2 obsB2 ⊢
  have hQ_A1 : (bioStateIrqGlue (qBioBdma.stepFn sA0 inp0).1).irq_agg_q = 1#1 := by
    rw [spA0.1, cA0.1, hEvA0]; decide
  have hI_A1 : (bioStateIrqGlue (qBioBdma.stepFn sA0 inp0).1).irq.getLsbD 1 = false := by
    rw [spA0.2.2.1, cA0.2.1, cA0.2.2, hEvA0, hIrqA0]; decide
  have hI_A2 : (bioStateIrqGlue (qBioBdma.stepFn sA1' inp1).1).irq.getLsbD 1 = false := by
    rw [spA1.2.2.1, cA1.2.1, cA1.2.2, hEvA1, hLinkA, hQ_A1]; decide
  have hQ_B1 : (bioStateIrqGlue (qBioBdma.stepFn sB0 inp0).1).irq_agg_q = 0#1 := by
    rw [spB0.1, cB0.1, hEvB0]; decide
  have hI_B2 : (bioStateIrqGlue (qBioBdma.stepFn sB1' inp1).1).irq.getLsbD 1 = true := by
    rw [spB1.2.2.1, cB1.2.1, cB1.2.2, hEvB1, hLinkB, hQ_B1]; decide
  exact ⟨hQ_A1, hI_A1, by rw [obsA2]; exact hI_A2, hQ_B1, by rw [obsB2]; exact hI_B2⟩

/-- **Top-Level Disabled-Core FIFO Isolation on `11,849`-FF `qBioBdma` (`<= std3`):**
Lifts `SubsystemDatasheet.bio_disabled_cores_cannot_op_fifo` directly onto `qBioBdma`:
when all 4 cores are disabled (`en_sync[0..3] = 0#1`), host FIFO CDC pulses are quiescent,
`reset_n = 1#1`, and `a_restart = 0#4`, EVERY FIFO `k : Fin 4` satisfying `RegFifoInv` preserves
`RegFifoInv` and leaves its abstract queue `absQueue` **completely unchanged** across
`qBioBdma.stepFn`, regardless of all 4 `qPicoRv32` core states! -/
theorem qBioBdma_disabled_cores_cannot_op_fifo
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) (k : Fin 4)
    (hEn : ∀ j : Fin 4, (bioStatePerCoreGlue st j).en_sync = 0#1)
    (hHostCdc : BioHostFifoCdcQuiescent qget(st.cdcL2pBank))
    (hRstN : qget(inp.func.reset_n) = 1#1)
    (hARst : qget(st.sharedAclkGlue.hostSync.a_restart) = 0#4)
    (hInv : RegFifoInv (bioStateFifo st k)) :
    let stNext := (qBioBdma.stepFn st inp).1
    RegFifoInv (bioStateFifo stNext k) ∧
    absQueue (bioStateFifo stNext k) = absQueue (bioStateFifo st k) := by
  obtain ⟨wd, hStep⟩ := stepBioBdmaOf_disabled_fifo_proj
    Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar st inp k hEn hHostCdc hRstN hARst
  dsimp only [qBioBdma] at hStep ⊢
  rw [hStep]
  cases (qget(inp.ticks.tick_aclk) != 0#1)
  · exact ⟨hInv, rfl⟩
  · simp only [↓reduceIte]
    let idleIn : RegFifoIn := { reset := 0#1, wdata := wd, we := 0#1, re := 0#1 }
    have hInvN := qRegFifo_inv_preserved (bioStateFifo st k) idleIn hInv
    have hAbsN := (qRegFifo_absQueue_step (bioStateFifo st k) idleIn hInv rfl).2
    simp only [idleIn, BitVec.reduceEq, and_false, ↓reduceIte] at hAbsN
    exact ⟨hInvN, hAbsN⟩

/-! ## 5. Concrete Non-Vacuity Witness on `qBioBdma` & `stepBioBdmaClosedLoop` (`<= std3`) -/

@[expose] def mkTopWitnessChip (en0 : BitVec 1) (enCtrl : BitVec 4)
    (irqM0 irqM1 : BitVec 32) (irqEd : BitVec 4) (evLo : BitVec 24) :
    BioBdmaState.qtype.interp :=
  let pc0 := qupd(QType.default PerCoreGlueState.qtype with en_sync := en0)
  let pcArr := QVec.cons pc0 (QVec.cons (QType.default PerCoreGlueState.qtype)
    (QVec.cons (QType.default PerCoreGlueState.qtype)
      (QVec.cons (QType.default PerCoreGlueState.qtype) .nil)))
  let ms := MainSfrState.ofQ (QType.default MainSfrState.qtype)
  let ms' : MainSfrState :=
    { ms with
      coreFifo := { ms.coreFifo with
        ctrl := { ms.coreFifo.ctrl with regularBits := enCtrl.zeroExtend 12 }
        config := 0#10 }
      qdivIoIrq := { ms.qdivIoIrq with
        irqmask := QVec.cons irqM0 (QVec.cons irqM1 (QVec.cons 0#32 (QVec.cons 0#32 .nil)))
        irqEdge := irqEd }
      dmaFilter := { ms.dmaFilter with
        filterBase := QVec.cons 0x60010#20 (QVec.cons 0#20 (QVec.cons 0#20 (QVec.cons 0#20 .nil)))
        filterBounds := QVec.cons 0x00004#20 (QVec.cons 0#20 (QVec.cons 0#20 (QVec.cons 0#20 .nil)))
        memGutter := 0x60000F00#32
        periGutter := 0x40000F00#32 } }
  let sfr' : BioSfrBankState.qtype.interp :=
    (ms'.toQ, QType.default (.array AliasSfrState.qtype 4), ())
  let ev' : Arch.Glue.FifoEventGlue.EventGlueState.qtype.interp :=
    (0#8, 0#1, 0#24, 0#1, 0#24, (evLo, ()), ())
  let sh' : Arch.Glue.SharedAclkGlue.SharedAclkGlueState.qtype.interp :=
    (QType.default Arch.Glue.HostSyncGlue.HostAclkSyncState.qtype,
     QType.default Arch.Glue.HostSyncGlue.DmaReqEventState.qtype,
     QType.default Arch.Glue.HostSyncGlue.HostMemRdataState.qtype,
     ev',
     QType.default Arch.Glue.GpioGlue.GpioGlueState.qtype,
     QType.default Arch.Glue.DmaArbGlue.DmaArbState.qtype, ())
  (QType.default (.array PicoRv32.PicoRv32State.qtype 4),
   QType.default (.array RegFifoState.qtype 4),
   QType.default (.array PioDivider.PioDividerState.qtype 4),
   QType.default CdcBlinded.CdcBlindedState.qtype,
   QType.default (.array ImemRamState.qtype 4),
   sfr',
   QType.default PicoAxilAdapterState.qtype,
   QType.default CrossbarState.qtype,
   QType.default AxilCdcState.qtype,
   QType.default AxilCdcState.qtype,
   pcArr,
   sh',
   QType.default PclkGlueState.qtype,
   QType.default CdcL2pBankState.qtype, ())

private theorem mkTopWitnessChip_fields (en0 : BitVec 1) (enCtrl : BitVec 4)
    (irqM0 irqM1 : BitVec 32) (irqEd : BitVec 4) (evLo : BitVec 24) :
    let s := mkTopWitnessChip en0 enCtrl irqM0 irqM1 irqEd evLo
    (bioStatePerCoreGlue s 0).en_sync = en0 ∧
    (bioStatePerCoreGlue s 1).en_sync = 0#1 ∧
    (bioStatePerCoreGlue s 2).en_sync = 0#1 ∧
    (bioStatePerCoreGlue s 3).en_sync = 0#1 ∧
    (bioStateMainSfr s).coreFifo.config = 0#10 ∧
    (bioStateMainSfr s).coreFifo.ctrl.regularBits = enCtrl.zeroExtend 12 ∧
    (bioStateMainSfr s).qdivIoIrq.irqmask.getD 0#32 0 = irqM0 ∧
    (bioStateMainSfr s).qdivIoIrq.irqmask.getD 0#32 1 = irqM1 ∧
    (bioStateMainSfr s).qdivIoIrq.irqEdge = irqEd ∧
    (bioStateMainSfr s).dmaFilter.memGutter = 0x60000F00#32 ∧
    (bioStateMainSfr s).dmaFilter.periGutter = 0x40000F00#32 ∧
    (bioStateIrqGlue s).irq_agg_q = 0#1 ∧
    bioStateAggEvents s = evLo.zeroExtend 32 ∧
    qget(s.sharedAclkGlue.hostSync.a_restart) = 0#4 ∧
    bioStateCdcL2pBank s = QType.default CdcL2pBankState.qtype ∧
    bioStateFifo s 0 = RegFifoState.ofQ (QType.default RegFifoState.qtype) ∧
    (bioStateMainSfr s).dmaFilter.filterBase =
      QVec.cons 0x60010#20 (QVec.cons 0#20 (QVec.cons 0#20 (QVec.cons 0#20 .nil))) ∧
    (bioStateMainSfr s).dmaFilter.filterBounds =
      QVec.cons 0x00004#20 (QVec.cons 0#20 (QVec.cons 0#20 (QVec.cons 0#20 .nil))) ∧
    bioStateEvHi s = 0#8 := by
  dsimp only [mkTopWitnessChip, bioStatePerCoreGlue, bioStateMainSfr, bioStateIrqGlue,
    bioStateAggEvents, bioStateFifo, bioStateCdcL2pBank, bioStateEvHi]
  have hSfr : ∀ m : MainSfrState, MainSfrState.ofQ m.toQ = m := MainSfrState.ofQ_toQ
  have hPc0 :
      PerCoreGlueState.ofQ (qupd(QType.default PerCoreGlueState.qtype with en_sync := en0)) =
      { PerCoreGlueState.ofQ (QType.default PerCoreGlueState.qtype) with en_sync := en0 } := by
    generalize QType.default PerCoreGlueState.qtype = p
    rcases p with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · change (PerCoreGlueState.ofQ
      (qupd(QType.default PerCoreGlueState.qtype with en_sync := en0))).en_sync = en0
    rw [hPc0]
  · change (MainSfrState.ofQ (MainSfrState.toQ _)).coreFifo.config = 0#10; rw [hSfr]
  · change (MainSfrState.ofQ (MainSfrState.toQ _)).coreFifo.ctrl.regularBits = _; rw [hSfr]
  · change (MainSfrState.ofQ (MainSfrState.toQ _)).qdivIoIrq.irqmask.getD 0#32 0 = irqM0
    rw [hSfr]; rfl
  · change (MainSfrState.ofQ (MainSfrState.toQ _)).qdivIoIrq.irqmask.getD 0#32 1 = irqM1
    rw [hSfr]; rfl
  · change (MainSfrState.ofQ (MainSfrState.toQ _)).qdivIoIrq.irqEdge = irqEd; rw [hSfr]
  · change (MainSfrState.ofQ (MainSfrState.toQ _)).dmaFilter.memGutter = _; rw [hSfr]
  · change (MainSfrState.ofQ (MainSfrState.toQ _)).dmaFilter.periGutter = _; rw [hSfr]
  · change qCat (0#8 : BitVec 8) evLo = evLo.zeroExtend 32
    apply BitVec.eq_of_toNat_eq
    have hlt : evLo.toNat < 2 ^ 24 := evLo.isLt
    simp only [qCat, BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_ofNat,
      BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · change (MainSfrState.ofQ (MainSfrState.toQ _)).dmaFilter.filterBase = _; rw [hSfr]
  · change (MainSfrState.ofQ (MainSfrState.toQ _)).dmaFilter.filterBounds = _; rw [hSfr]

private theorem bioSfrBank_pclk_idle_keeps_irq_cfg (stSfr : BioSfrBankState.qtype.interp)
    (bIn : BioSfrBankIn.qtype.interp)
    (hrn : qget(bIn.resetn) = 1#1) (hid : ApbSlaveIn.ofQ qget(bIn.apbs) = apbIdleRec) :
    let nxt := MainSfrState.ofQ (qBioSfrBank.stepFn stSfr bIn).1.1
    let cur := MainSfrState.ofQ stSfr.1
    nxt.qdivIoIrq.irqmask = cur.qdivIoIrq.irqmask ∧
    nxt.qdivIoIrq.irqEdge = cur.qdivIoIrq.irqEdge := by
  rw [bioSfrBank_stepFn_raw]
  have hM : MainSfrState.ofQ (BioSfrBankState.toQ _).1 =
      (pureBioSfrBankStep (BioSfrBankState.ofQ stSfr) (BioSfrBankIn.ofQ bIn)).1.main :=
    MainSfrState.ofQ_toQ _
  dsimp only; rw [hM]
  dsimp only [pureBioSfrBankStep, pureMainSfrStep, pureMainQdivIoIrqStep]
  have hrn' : (BioSfrBankIn.ofQ bIn).resetn = 1#1 := hrn
  have hid' : (BioSfrBankIn.ofQ bIn).apbs = apbIdleRec := hid
  rw [hrn', hid']
  have hIdleF : ∀ lk : BitVec 1, isApbWr apbIdleRec lk = false := fun lk => by
    rcases bv1_cases lk with rfl | rfl <;> decide
  have hRnF : ((1#1 : BitVec 1) == 0#1) = false := by decide
  dsimp only [updReg]
  simp only [hIdleF, hRnF, Bool.false_eq_true, ↓reduceIte, BioSfrBankState.ofQ]
  refine ⟨?_, rfl⟩
  generalize (MainSfrState.ofQ stSfr.1).qdivIoIrq.irqmask = v
  cases v with
  | cons a0 t1 => cases t1 with | cons a1 t2 => cases t2 with
    | cons a2 t3 => cases t3 with | cons a3 t4 => cases t4 with | nil => rfl

private theorem bioBdma_set_evAgg_keeps (s : BioBdmaState.qtype.interp) :
    let s' := qupd(s with sharedAclkGlue :=
      qupd(qget(s.sharedAclkGlue) with event :=
        qupd(qget(s.sharedAclkGlue.event) with event_aggregator := (0x3#24, ()))))
    bioStateMainSfr s' = bioStateMainSfr s ∧
    bioStateIrqGlue s' = bioStateIrqGlue s ∧
    (bioStateEvHi s = 0#8 → bioStateAggEvents s' = 0x3#32) := by
  refine ⟨rfl, rfl, fun h0 => ?_⟩
  change qCat (bioStateEvHi s) 0x3#24 = 0x3#32
  rw [h0]; decide

private theorem stepCdcL2p_default_out
    (stE : QExpr QType.interp QType.interpFn CdcL2pState.qtype)
    (hDef : stE.interp = QType.default CdcL2pState.qtype)
    (inp : QExpr QType.interp QType.interpFn CdcL2pIn.qtype) :
    (stepCdcL2p (var := QType.interp) (fn := QType.interpFn) stE inp).interp.2 = (0#1, ()) := by
  apply qPeelAny (fun r : (QType.pair CdcL2pState.qtype CdcL2pOut.qtype).interp => r.2 = (0#1, ()))
  intro Q hQ; dsimp only [stepCdcL2p]
  refine qLet fun s hS => qSL fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun o hO => ?_
  apply hQ; dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]
  rw [hO, hS, hDef]; rfl

private theorem stepCdcL2pVec4_default_out
    (r tP tA : QExpr QType.interp QType.interpFn .bool)
    (stsE : QExpr QType.interp QType.interpFn (.array CdcL2pState.qtype 4))
    (hDef : stsE.interp = QType.default (.array CdcL2pState.qtype 4))
    (inp : QExpr QType.interp QType.interpFn (.bits 4)) :
    (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn) r tP tA stsE inp).interp.2 =
      0#4 := by
  apply qPeelAny (fun res : (QType.pair (.array CdcL2pState.qtype 4) (.bits 4)).interp =>
    res.2 = 0#4)
  intro Q hQ; dsimp only [stepCdcL2pVec4]
  refine qSL fun _ => qSL fun _ => qSL fun _ => qLet fun ss hSS => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ =>
    qBind fun a0 hA0 => qBind fun a1 hA1 => qBind fun a2 hA2 => qBind fun a3 hA3 =>
    qSB fun _ => qLet fun ob hOb => ?_
  apply hQ; dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]
  have eSS : ss = QType.default (.array CdcL2pState.qtype 4) := hSS.trans hDef; clear hSS; subst ss
  have e0 : a0.2 = (0#1, ()) := by rw [hA0]; exact stepCdcL2p_default_out _ rfl _
  have e1 : a1.2 = (0#1, ()) := by rw [hA1]; exact stepCdcL2p_default_out _ rfl _
  have e2 : a2.2 = (0#1, ()) := by rw [hA2]; exact stepCdcL2p_default_out _ rfl _
  have e3 : a3.2 = (0#1, ()) := by rw [hA3]; exact stepCdcL2p_default_out _ rfl _
  rw [hOb]; change qCat a3.2.1 (qCat a2.2.1 (qCat a1.2.1 a0.2.1)) = 0#4
  rw [e0, e1, e2, e3]; rfl

private theorem cdcL2pBank_default_quiescent :
    BioHostFifoCdcQuiescent (QType.default CdcL2pBankState.qtype) := by
  dsimp only [BioHostFifoCdcQuiescent, QSeqModule.stepFn, qCdcL2pBank, mkSeq, cdcL2pBankStepFn,
    QFns.interp]
  apply qPeel (fun res : (QType.pair CdcL2pBankState.qtype CdcL2pBankOut.qtype).interp =>
    res.2.2.1 = 0#4 ∧ res.2.2.2.2.2.2.2.2.2.1 = 0#4 ∧ res.2.2.2.1 = 0#4 ∧
    res.2.2.2.2.2.2.2.2.2.2.1 = 0#4 ∧ res.2.2.2.2.2.2.1 = 0#1)
  intro Q hQ; dsimp only [stepCdcL2pBank]
  refine qFst fun st hSt => qSnd fun inp hInp =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ =>
    qSB fun _ => qBind fun rPsh hPsh => qBind fun rPul hPul =>
    qSB fun _ => qSB fun _ => qBind fun rFcl hFcl =>
    qSB fun _ => qSB fun _ => qBind fun rPsA hPsA => qBind fun rPlA hPlA =>
    qSB fun _ => qBind fun out hOut => ?_
  apply hQ; dsimp only [QEExpr.interp, QExpr.interp]
  have eSt : st = QType.default CdcL2pBankState.qtype := hSt; clear hSt; subst st
  have ePsh : rPsh.2 = 0#4 := by rw [hPsh]; exact stepCdcL2pVec4_default_out _ _ _ _ rfl _
  have ePul : rPul.2 = 0#4 := by rw [hPul]; exact stepCdcL2pVec4_default_out _ _ _ _ rfl _
  have eFcl : rFcl.2 = (0#1, ()) := by rw [hFcl]; exact stepCdcL2p_default_out _ rfl _
  have ePsA : rPsA.2 = 0#4 := by rw [hPsA]; exact stepCdcL2pVec4_default_out _ _ _ _ rfl _
  have ePlA : rPlA.2 = 0#4 := by rw [hPlA]; exact stepCdcL2pVec4_default_out _ _ _ _ rfl _
  rw [hOut]
  generalize CdcL2pBankOut.qtype.default = dO
  rcases dO with ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  exact ⟨ePsh, ePsA, ePul, ePlA, congrArg Prod.fst eFcl⟩

private theorem bioBdma_pclk_idle_sfr_next (s : BioBdmaState.qtype.interp)
    (inp : BioBdmaIn.qtype.interp)
    (hTkP : qget(inp.ticks.tick_pclk) = 1#1) (hRstN : qget(inp.func.reset_n) = 1#1)
    (hApb : ApbSlaveIn.ofQ qget(inp.func.apbs) = apbIdleRec) :
    ∃ bIn : BioSfrBankIn.qtype.interp,
      qget(bIn.resetn) = 1#1 ∧ ApbSlaveIn.ofQ qget(bIn.apbs) = apbIdleRec ∧
      bioStateSfrBank (qBioBdma.stepFn s inp).1 =
        (qBioSfrBank.stepFn (bioStateSfrBank s) bIn).1 := by
  dsimp only [QSeqModule.stepFn, qBioBdma, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    ∃ bIn : BioSfrBankIn.qtype.interp, qget(bIn.resetn) = 1#1 ∧
      ApbSlaveIn.ofQ qget(bIn.apbs) = apbIdleRec ∧
      bioStateSfrBank res.1 = (qBioSfrBank.stepFn (bioStateSfrBank s) bIn).1)
  intro Q hQ
  refine qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun tks hTks => qLet fun f hF =>
    qSL fun _ => qLet fun tkP hTkP' => qSL fun _ => qSL fun _ =>
    qLet fun rstN hRstN' => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun sfrIn hSfrIn => qLet fun sfrTup hSfrTup =>
    qFst fun sfrRun hSfrRun => qSL fun _ => qLet fun sfrN hSfrN => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun stNext hStNext => qSB fun _ => qSB fun _ => ?_
  apply hQ
  have eSt : st_ = s := hSt; clear hSt; subst st_
  have eInp : inp_ = inp := hInp; clear hInp; subst inp_
  have eTks : tks = qget(inp.ticks) := hTks; clear hTks; subst tks
  have eF : f = qget(inp.func) := hF; clear hF; subst f
  have eTkP : tkP = 1#1 := hTkP'.trans hTkP; clear hTkP'; subst tkP
  have eRstN : rstN = 1#1 := hRstN'.trans hRstN; clear hRstN'; subst rstN
  refine ⟨sfrIn, by rw [hSfrIn]; rfl, by rw [hSfrIn]; exact hApb, ?_⟩
  dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]
  rw [hStNext]
  generalize BioBdmaState.qtype.default = dSt
  rcases dSt with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change sfrN = (qBioSfrBank.stepFn (bioStateSfrBank s) sfrIn).1
  rw [hSfrN, hSfrRun, hSfrTup]; rfl

private theorem bioBdma_no_aclk_evHi_keep (s : BioBdmaState.qtype.interp)
    (inp : BioBdmaIn.qtype.interp)
    (hTkA : qget(inp.ticks.tick_aclk) = 0#1) (hRstN : qget(inp.func.reset_n) = 1#1)
    (h0 : bioStateEvHi s = 0#8) :
    bioStateEvHi (qBioBdma.stepFn s inp).1 = 0#8 := by
  dsimp only [QSeqModule.stepFn, qBioBdma, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    bioStateEvHi res.1 = 0#8)
  intro Q hQ
  refine qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun tks hTks => qLet fun f hF =>
    qLet fun tkA hTkA' => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun rstN hRstN' => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun shN hShN => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSB fun _ => qBind fun stNext hStNext => qSB fun _ => qSB fun _ => ?_
  apply hQ
  have eSt : st_ = s := hSt; clear hSt; subst st_
  have eInp : inp_ = inp := hInp; clear hInp; subst inp_
  have eTks : tks = qget(inp.ticks) := hTks; clear hTks; subst tks
  have eF : f = qget(inp.func) := hF; clear hF; subst f
  have eTkA : tkA = 0#1 := hTkA'.trans hTkA; clear hTkA'; subst tkA
  have eRstN : rstN = 1#1 := hRstN'.trans hRstN; clear hRstN'; subst rstN
  dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]
  rw [hStNext]
  generalize BioBdmaState.qtype.default = dSt
  rcases dSt with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change qget(shN.event.aggregated_events_hi) = 0#8
  have hShEq : shN = qget(s.sharedAclkGlue) := hShN
  rw [hShEq]; exact h0

@[expose] def mkTopWitnessClosedIn (tkA tkP : BitVec 1) (apbMain apbImem0 apbFifo0 : ApbSlaveIn) :
    BioBdmaClosedLoopIn where
  ticks       := (tkA, tkP, 0#1, 0#1, ())
  reset_n     := 1#1
  cmatpg      := 0#1
  cmbist      := 0#1
  sramtrm     := 0#3
  rbif_ramtrm := QVec.cons 0#16 (QVec.cons 0#16 (QVec.cons 0#16 (QVec.cons 0#16 .nil)))
  bio_gpio_pi := 0#32
  dmareq      := 0#192
  apbs        := apbMain.toQ
  apbs_imem   := QVec.cons apbImem0.toQ (QVec.cons apbIdleRec.toQ
    (QVec.cons apbIdleRec.toQ (QVec.cons apbIdleRec.toQ .nil)))
  apbs_fifo   := QVec.cons apbFifo0.toQ (QVec.cons apbIdleRec.toQ
    (QVec.cons apbIdleRec.toQ (QVec.cons apbIdleRec.toQ .nil)))
  axim_rsp    := QType.default AxilRsp.qtype
  ahbm        := QType.default AhbmSlaveIn.qtype
  bridge_cut  := QType.default BridgeCutIn.qtype

/-- **Unified Top-Level Datasheet Non-Vacuity Witness (`qBioBdma_top_datasheet_nonvacuous`,
`<= std3`):** Constructively witnesses on the real `11,849`-FF `qBioBdma` & `stepBioBdmaClosedLoop`
that EVERY lifted top-level theorem's hypotheses are simultaneously satisfiable:
1. BDMA protected-region exclusion (`Protected a := pageOf a = 0x60020#20`, outside whitelist
   `[0x60010, 0x60014)` and distinct from both gutters `0x60000F00` / `0x40000F00`).
2. 2-cycle closed-loop enabled-core IMEM non-interference (`en_sync[0] = 1#1`, active host APB
   write on `apbs_imem[0]` vs idle).
3. `sfr_cfginfo` readback (`0x10000408`) and alias-page-0 `FLEVEL` readback equality.
4. Silicon `bio_bdma.sv:1067` `irq_agg_q[0]` edge-suppression bug directly on `qBioBdma`.
5. Disabled-core FIFO isolation preserving `RegFifoInv` and `absQueue` on FIFO 0. -/
theorem qBioBdma_top_datasheet_nonvacuous :
    let Protected : BitVec 32 → Prop := fun a => pageOf a = 0x60020#20
    let sEn := mkTopWitnessChip 1#1 0b0001#4 0x1#32 0x2#32 0b0010#4 0x0#24
    let sDis := mkTopWitnessChip 0#1 0b0000#4 0x1#32 0x2#32 0b0010#4 0x0#24
    let fEn : BioBdmaFullState := { chip := sEn, rams := BioRams4.zero }
    let iCfg := mkTopWitnessClosedIn 0#1 0#1 (apbReadAccessRec 0x004#12) apbIdleRec apbIdleRec
    let iFlev := mkTopWitnessClosedIn 0#1 0#1 (apbReadAccessRec (BitVec.ofNat 12 addrFlevel))
      apbIdleRec (apbReadAccessRec (BitVec.ofNat 12 addrFlevel))
    let iWrImem := mkTopWitnessClosedIn 0#1 0#1 apbIdleRec
      (apbWriteAccessRec 0x000#12 0xDEADBEEF#32) apbIdleRec
    let iIdle := mkTopWitnessClosedIn 0#1 0#1 apbIdleRec apbIdleRec apbIdleRec
    -- 1. BDMA protected exclusion on `qBioBdma`
    (let out := qBioBdma.outAt sEn (fun _ => feedBioRams4 BioRams4.zero iIdle) 0
     ¬ Protected (bioOutAximAxil out).aw.addr ∧
     ¬ Protected (bioOutAximAxil out).ar.addr ∧
     ¬ Protected (bioOutBridgeCutRec out).awaddr ∧
     ¬ Protected (bioOutBridgeCutRec out).araddr) ∧
    -- 2. Closed-loop enabled-core IMEM non-interference over 2 cycles
    ((runBioBdmaClosedLoop fEn (fun _ => iWrImem) 2).rams =
      (runBioBdmaClosedLoop fEn (fun _ => iIdle) 2).rams) ∧
    -- 3. `sfr_cfginfo` readback & alias-page 0 `FLEVEL` match
    (bioOutApbx (stepBioBdmaClosedLoop fEn iCfg).2 = (0x10000408#32, 1#1, 0#1, ()) ∧
     bioOutApbxFifo (qBioBdma.stepFn sEn (feedBioRams4 BioRams4.zero iFlev)).2 0 =
       ApbSlaveOut.ofQ (bioOutApbx (qBioBdma.stepFn sEn (feedBioRams4 BioRams4.zero iFlev)).2)) ∧
    -- 4. Silicon `bio_bdma.sv:1067` `irq_agg_q[0]` bug witness on `11,849`-FF `qBioBdma`
    (let sA0 := mkTopWitnessChip 0#1 0#4 0x1#32 0x2#32 0b0010#4 0x1#24
     let sB0 := mkTopWitnessChip 0#1 0#4 0x1#32 0x2#32 0b0010#4 0x0#24
     let inpP := feedBioRams4 BioRams4.zero
       (mkTopWitnessClosedIn 0#1 1#1 apbIdleRec apbIdleRec apbIdleRec)
     let sA1 := (qBioBdma.stepFn sA0 inpP).1
     let sB1 := (qBioBdma.stepFn sB0 inpP).1
     let sA1' := qupd(sA1 with sharedAclkGlue :=
       qupd(qget(sA1.sharedAclkGlue) with event :=
         qupd(qget(sA1.sharedAclkGlue.event) with event_aggregator := (0x3#24, ()))))
     let sB1' := qupd(sB1 with sharedAclkGlue :=
       qupd(qget(sB1.sharedAclkGlue) with event :=
         qupd(qget(sB1.sharedAclkGlue.event) with event_aggregator := (0x3#24, ()))))
     (bioStateIrqGlue sA1).irq_agg_q = 1#1 ∧
     (bioOutIrq (qBioBdma.stepFn (qBioBdma.stepFn sA1' inpP).1 inpP).2).getLsbD 1 = false ∧
     (bioOutIrq (qBioBdma.stepFn (qBioBdma.stepFn sB1' inpP).1 inpP).2).getLsbD 1 = true) ∧
    -- 5. Disabled-core FIFO isolation on `qBioBdma`
    (let sDisNext := (qBioBdma.stepFn sDis (feedBioRams4 BioRams4.zero iIdle)).1
     RegFifoInv (bioStateFifo sDisNext 0) ∧
     absQueue (bioStateFifo sDisNext 0) = absQueue (bioStateFifo sDis 0)) := by
  have hEnF := mkTopWitnessChip_fields 1#1 0b0001#4 0x1#32 0x2#32 0b0010#4 0x0#24
  have hDisF := mkTopWitnessChip_fields 0#1 0b0000#4 0x1#32 0x2#32 0b0010#4 0x0#24
  have hA0F := mkTopWitnessChip_fields 0#1 0#4 0x1#32 0x2#32 0b0010#4 0x1#24
  have hB0F := mkTopWitnessChip_fields 0#1 0#4 0x1#32 0x2#32 0b0010#4 0x0#24
  dsimp only at hEnF hDisF hA0F hB0F
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- 1. BDMA protected exclusion
    have hDisj : ∀ a, InAnyRange a
        (memFilterCfgOfState (bioStateMainSfr (mkTopWitnessChip 1#1 0b0001#4 0x1#32 0x2#32
          0b0010#4 0x0#24))) → ¬ (pageOf a = 0x60020#20) := by
      intro a ⟨k, hk⟩ hTop
      dsimp only [InRange, memFilterCfgOfState] at hk
      rw [hEnF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hEnF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTop] at hk
      rcases k with ⟨nk, hnk⟩
      match nk, hnk with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp [cfgBase, cfgLength, satBoundNat] at hk
    have hPeriW : ∀ a : BitVec 32, (a &&& 0xfffffffc#32) =
        ((bioStateMainSfr (mkTopWitnessChip 1#1 0b0001#4 0x1#32 0x2#32 0b0010#4
          0x0#24)).dmaFilter.periGutter &&& 0xfffffffc#32) → ¬ (pageOf a = 0x60020#20) := by
      intro a hw hTop
      rw [hEnF.2.2.2.2.2.2.2.2.2.2.1] at hw
      have hp : pageOf (a &&& 0xfffffffc#32) = pageOf a := by
        have h := (bv32_aligned_add_small_word a 0#2).2
        simpa only [show (0#2 : BitVec 2).zeroExtend 32 = 0#32 from rfl, BitVec.add_zero] using h
      have hp' := congrArg pageOf hw
      rw [hp, hTop] at hp'
      exact absurd hp' (by decide)
    have hEx := qBioBdma_bdma_protected_exclusion
      (mkTopWitnessChip 1#1 0b0001#4 0x1#32 0x2#32 0b0010#4 0x0#24)
      (fun _ => feedBioRams4 BioRams4.zero
        (mkTopWitnessClosedIn 0#1 0#1 apbIdleRec apbIdleRec apbIdleRec))
      (fun a => pageOf a = 0x60020#20) 0
      (by dsimp only [QSeqModule.stateAt]; rw [hEnF.2.2.2.2.1]; rfl)
      hDisj
      (by dsimp only [QSeqModule.stateAt]; rw [hEnF.2.2.2.2.2.2.2.2.2.1]; decide)
      hPeriW
    exact ⟨hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2⟩
  · -- 2. 2-cycle closed-loop enabled-core IMEM non-interference
    let fEn : BioBdmaFullState :=
      { chip := mkTopWitnessChip 1#1 0b0001#4 0x1#32 0x2#32 0b0010#4 0x0#24
      , rams := BioRams4.zero }
    let iWr := mkTopWitnessClosedIn 0#1 0#1 apbIdleRec
      (apbWriteAccessRec 0x000#12 0xDEADBEEF#32) apbIdleRec
    let iId := mkTopWitnessClosedIn 0#1 0#1 apbIdleRec apbIdleRec apbIdleRec
    have hEn0 : (bioStatePerCoreGlue (runBioBdmaClosedLoop fEn (fun _ => iWr) 0).chip 0).en_sync =
        1#1 := hEnF.1
    have hEn1 : (bioStatePerCoreGlue (runBioBdmaClosedLoop fEn (fun _ => iWr) 1).chip 0).en_sync =
        1#1 :=
      stepBioBdmaClosedLoop_enSync_preserved fEn iWr 0 hEn0 rfl (Or.inl rfl)
    have hNI := stepBioBdmaClosedLoop_imem_enabled_noninterference 0 fEn fEn
      (fun _ => iWr) (fun _ => iId) 2 (bioBdmaFullEqExceptHostImemApb_refl 0 fEn)
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k hk => by
          rcases k with ⟨nk, hnk⟩; match nk, hnk with
          | 0, _ => exact absurd rfl hk | 1, _ | 2, _ | 3, _ => rfl,
        rfl, rfl, rfl, rfl⟩)
      (fun t ht => by
        match t, ht with
        | 0, _ => exact hEn0
        | 1, _ => exact hEn1)
    exact hNI.2.1 2 (Nat.le_refl 2)
  · -- 3a. `sfr_cfginfo` readback
    exact (qBioBdma_sfr_cfginfo _ _ rfl rfl rfl rfl).2
  · -- 3b. Alias-page 0 `FLEVEL` readback equality
    exact qBioBdma_alias_page_eq _ _ 0 (BitVec.ofNat 12 addrFlevel) (Or.inl rfl)
      (ApbSlaveIn.ofQ_toQ _) (ApbSlaveIn.ofQ_toQ _)
  · -- 4. Silicon `bio_bdma.sv:1067` IRQ bug witness on `qBioBdma`
    let sA0 := mkTopWitnessChip 0#1 0#4 0x1#32 0x2#32 0b0010#4 0x1#24
    let sB0 := mkTopWitnessChip 0#1 0#4 0x1#32 0x2#32 0b0010#4 0x0#24
    let inpP := feedBioRams4 BioRams4.zero
      (mkTopWitnessClosedIn 0#1 1#1 apbIdleRec apbIdleRec apbIdleRec)
    let sA1 := (qBioBdma.stepFn sA0 inpP).1
    let sB1 := (qBioBdma.stepFn sB0 inpP).1
    let sA1' := qupd(sA1 with sharedAclkGlue :=
      qupd(qget(sA1.sharedAclkGlue) with event :=
        qupd(qget(sA1.sharedAclkGlue.event) with event_aggregator := (0x3#24, ()))))
    let sB1' := qupd(sB1 with sharedAclkGlue :=
      qupd(qget(sB1.sharedAclkGlue) with event :=
        qupd(qget(sB1.sharedAclkGlue.event) with event_aggregator := (0x3#24, ()))))
    have hSfrKeep : ∀ s : BioBdmaState.qtype.interp,
        (bioStateMainSfr s).qdivIoIrq.irqmask.getD 0#32 0 = 0x1#32 →
        (bioStateMainSfr s).qdivIoIrq.irqmask.getD 0#32 1 = 0x2#32 →
        (bioStateMainSfr s).qdivIoIrq.irqEdge = 0b0010#4 →
        let s1 := (qBioBdma.stepFn s inpP).1
        (bioStateMainSfr s1).qdivIoIrq.irqmask.getD 0#32 0 = 0x1#32 ∧
        (bioStateMainSfr s1).qdivIoIrq.irqmask.getD 0#32 1 = 0x2#32 ∧
        (bioStateMainSfr s1).qdivIoIrq.irqEdge = 0b0010#4 := by
      intro s hm0 hm1 hed
      obtain ⟨bIn, hrn, hid, hEq⟩ :=
        bioBdma_pclk_idle_sfr_next s inpP rfl rfl (ApbSlaveIn.ofQ_toQ _)
      have hK := bioSfrBank_pclk_idle_keeps_irq_cfg (bioStateSfrBank s) bIn hrn hid
      dsimp only at hK
      have hm0' :
          (MainSfrState.ofQ (bioStateSfrBank s).1).qdivIoIrq.irqmask.getD 0#32 0 = 0x1#32 := hm0
      have hm1' :
          (MainSfrState.ofQ (bioStateSfrBank s).1).qdivIoIrq.irqmask.getD 0#32 1 = 0x2#32 := hm1
      have hed' : (MainSfrState.ofQ (bioStateSfrBank s).1).qdivIoIrq.irqEdge = 0b0010#4 := hed
      change (MainSfrState.ofQ
          (bioStateSfrBank (qBioBdma.stepFn s inpP).1).1).qdivIoIrq.irqmask.getD
          0#32 0 = 0x1#32 ∧
        (MainSfrState.ofQ (bioStateSfrBank (qBioBdma.stepFn s inpP).1).1).qdivIoIrq.irqmask.getD
          0#32 1 = 0x2#32 ∧
        (MainSfrState.ofQ (bioStateSfrBank (qBioBdma.stepFn s inpP).1).1).qdivIoIrq.irqEdge =
          0b0010#4
      rw [hEq, hK.1, hK.2]
      exact ⟨hm0', hm1', hed'⟩
    have hA1K := hSfrKeep sA0 hA0F.2.2.2.2.2.2.1 hA0F.2.2.2.2.2.2.2.1 hA0F.2.2.2.2.2.2.2.2.1
    have hB1K := hSfrKeep sB0 hB0F.2.2.2.2.2.2.1 hB0F.2.2.2.2.2.2.2.1 hB0F.2.2.2.2.2.2.2.2.1
    have hUpA := bioBdma_set_evAgg_keeps sA1
    have hUpB := bioBdma_set_evAgg_keeps sB1
    have hWit := qBioBdma_irq_silicon_bug_witness sA0 sA1' sB0 sB1' inpP inpP inpP
      rfl rfl rfl rfl
      (by intro s hs
          rcases List.mem_cons.mp hs with rfl | hs1
          · exact ⟨hA0F.2.2.2.2.2.2.1, hA0F.2.2.2.2.2.2.2.1, hA0F.2.2.2.2.2.2.2.2.1⟩
          rcases List.mem_cons.mp hs1 with rfl | hs2
          · rw [hUpA.1]; exact hA1K
          rcases List.mem_cons.mp hs2 with rfl | hs3
          · exact ⟨hB0F.2.2.2.2.2.2.1, hB0F.2.2.2.2.2.2.2.1, hB0F.2.2.2.2.2.2.2.2.1⟩
          rcases List.mem_cons.mp hs3 with rfl | hs4
          · rw [hUpB.1]; exact hB1K
          cases hs4)
      hA0F.2.2.2.2.2.2.2.2.2.2.2.1
      hA0F.2.2.2.2.2.2.2.2.2.2.2.2.1 hB0F.2.2.2.2.2.2.2.2.2.2.2.2.1
      hUpA.2.1 hUpB.2.1
      (hUpA.2.2
        (bioBdma_no_aclk_evHi_keep sA0 inpP rfl rfl hA0F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
      (hUpB.2.2
        (bioBdma_no_aclk_evHi_keep sB0 inpP rfl rfl hB0F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
    exact ⟨hWit.1, hWit.2.2.1, hWit.2.2.2.2⟩
  · -- 5. Disabled-core FIFO isolation on `qBioBdma`
    have hAllDis : ∀ j : Fin 4,
        (bioStatePerCoreGlue (mkTopWitnessChip 0#1 0b0000#4 0x1#32 0x2#32 0b0010#4 0x0#24)
          j).en_sync = 0#1 := fun j => by
      rcases j with ⟨nj, hnj⟩
      match nj, hnj with
      | 0, _ => exact hDisF.1 | 1, _ => exact hDisF.2.1
      | 2, _ => exact hDisF.2.2.1 | 3, _ => exact hDisF.2.2.2.1
    have hCdcQ : BioHostFifoCdcQuiescent
        (bioStateCdcL2pBank (mkTopWitnessChip 0#1 0b0000#4 0x1#32 0x2#32 0b0010#4 0x0#24)) := by
      rw [hDisF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact cdcL2pBank_default_quiescent
    have hInv0 : RegFifoInv (bioStateFifo
        (mkTopWitnessChip 0#1 0b0000#4 0x1#32 0x2#32 0b0010#4 0x0#24) 0) := by
      rw [hDisF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact ⟨by decide, by decide⟩
    exact qBioBdma_disabled_cores_cannot_op_fifo _ _ 0 hAllDis hCdcQ rfl
      hDisF.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hInv0

/-! ## 6. Axiom Hygiene Guards (`<= std3`) -/

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.axi_aw_bodge_word_and_page'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms axi_aw_bodge_word_and_page

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qBioBdma_bdma_protected_exclusion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBioBdma_bdma_protected_exclusion

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qBioBdmaSiliconWrap_bdma_protected_exclusion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBioBdmaSiliconWrap_bdma_protected_exclusion

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qBioBdma_top_page_always_gutter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBioBdma_top_page_always_gutter

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qBioBdma_sfr_config_bit6_bit7_quirk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBioBdma_sfr_config_bit6_bit7_quirk

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.stepBioBdmaClosedLoop_imem_enabled_noninterference'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepBioBdmaClosedLoop_imem_enabled_noninterference

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qBioBdma_sfr_cfginfo'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBioBdma_sfr_cfginfo

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qBioBdma_alias_page_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBioBdma_alias_page_eq

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qBioBdma_irq_silicon_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBioBdma_irq_silicon_spec

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qBioBdma_irq_silicon_bug_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBioBdma_irq_silicon_bug_witness

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qBioBdma_disabled_cores_cannot_op_fifo'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBioBdma_disabled_cores_cannot_op_fifo

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qBioBdma_top_datasheet_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBioBdma_top_datasheet_nonvacuous

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
