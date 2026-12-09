/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean.Data.Json
public import Lean.Data.Json
public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra

@[expose] public section

/-!
# Whole-Chip `cram_axi` Interconnect, Pin/SRAM Partition & Async-Reset Specification
  (`LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipWiringSpec`)

Exact, machine-verified wiring ledger extracted from `vex-redacted-clean.v` (`cram_axi` top module,
`11,548` flip-flops) via `WholeChipInfra.elabFullCramAxi11548` and `auditCramAxiToVexWiring` to
accelerate Milestone B (`CramAxiSoc.lean` + `CramAxiSocCec.lean`) and Milestone A
(`Baochip1x.lean` + `Baochip1xWholeCec.lean`):

1. **`VexRiscvAxi4 ↔ CramAxiSoc` Signal Bindings:** IBus (`18` ports / `134` bits), DBus (`39`
   ports / `210` bits into `axi_crossbar` 1×3), JTAG (`4` ports), Reset & Boot (`reset =
   debug_reset || rst`, `debugReset = !jtag_trst_n`, `debug_resetOut → reset_debug_logic_reg`,
   `externalResetVector` mux), IRQs (`{0..23, 30}` = `25` active lines), `satpAsid`, `privilege`,
   `inWfi → sleep_req`, and the two DFT-shared functional scan-out nets (`test_so122` /
   `test_so123` on `dBusAxi_aw_payload_addr[24, 16]`).
2. **All `18` Cut `rdram*` SRAM Macro Bindings:** exact hierarchical paths, macro cell types,
   wrapper module names, `rbif_rdram*` channel assignments (`rbif_rdram1kx32_{0..1}` → Mailbox,
   `rbif_rdram1kx32_{2..5}` → DCache data, `rbif_rdram128x22_{0..3}` → DCache tags,
   `rbif_rdram128x22_{4..7}` → ICache tags, `rbif_rdram512x64_{0..3}` → ICache banks),
   `1,248` `aclk↓` observation flops, `624` `bb_out` PI bits, and `1,354` `bb_in` PO bits.
3. **Exact Partition of All `4,358` Primary Inputs & `3,166` Primary Outputs** (plus all `292`
   tied/masked DFT/CTS top ports of the `682`-port `cram_axi` top module), paired with
   canonical PO shard groups for 100%-PO `WholeChipInfra.buildNamedPoShards` verification.
4. **Exact Subsystem Breakdown of All `1,210` `D-MB-CDN` Async-Clear & `3` `SDFSNQOPPSBD`
   Async-Set Flops** (and all `38` sync-only `axi_crossbar` arbiter flops) so
   `qBaochip1xSiliconWrap`'s per-domain `asyncRst` overlays are bit-exact on the first try.
5. **Executable Live Cross-Verifier (`verifyWiringSpecAgainstSilicon`):** checks every table
   against `elabFullCramAxi11548` + `auditCramAxiToVexWiring` with zero discrepancies!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipWiringSpec

open Lean
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra

/-! ## 1. `VexRiscvAxi4 ↔ CramAxiSoc` Signal Interconnect Specification -/

/-- One functional signal group or port binding between `VexRiscvAxi4` and `CramAxiSoc` /
  `cram_axi`.
-/
structure VexSocBinding where
  channel : String
  vexSignal : String
  direction : String
  width : Nat
  cramAxiNet : String
  peerOrEquation : String
  notes : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- Exact `VexRiscvAxi4 ↔ CramAxiSoc` functional signal binding table (for Milestone A stitching).
-/
def vexSocBindings : List VexSocBinding :=
  [ -- Clocks (8 ports, 8 bits; all trace back to top `aclk` posedge)
    { channel := "clock",
      vexSignal := "clk + 7 CTS branches (ZCTSNET_{1,5,6,8}, ctosc_gls_{5,48,56})"
    , direction := "in", width := 8, cramAxiNet := "clock_opt_cts_func1_*"
    , peerOrEquation := "unified aclk↑ clock tree (0 parent ICGs, even inversions)" }
  -- Reset & Boot (4 ports, 35 bits)
  , { channel := "reset_boot", vexSignal := "reset", direction := "in", width := 1
    , cramAxiNet := "n_90_net_"
    , peerOrEquation := "U2259:OR2D(debug_reset, BUFFD(rst)) = debug_reset || rst" }
  , { channel := "reset_boot", vexSignal := "debugReset", direction := "in", width := 1
    , cramAxiNet := "place_opt_HFSNET_435"
    , peerOrEquation := "place_opt_HFSINV_1736_fp_88024:INVD(jtag_trst_n) = !jtag_trst_n" }
  , { channel := "reset_boot", vexSignal := "debug_resetOut", direction := "out", width := 1
    , cramAxiNet := "o_resetOut"
    , peerOrEquation :=
      "reset_debug_logic_reg.D (2-FF DebugResetSync -> debug_reset_reg -> debug_reset)" }
  , { channel := "reset_boot", vexSignal := "externalResetVector[31:0]", direction := "in"
    , width := 32
    , cramAxiNet := "{cramsoc_vexriscvaxi_reset_mux_31..20, n2, n1, ..17..16, n5, ..14..0}"
    , peerOrEquation :=
      "trimming_reset_ena ? trimming_reset : defaultBootVec (also latched into resetStatus)"
    , notes := "bits [19,18,15] routed via internal wires n2, n1, n5" }
  -- Interrupts (3 ports, 34 bits)
  , { channel := "interrupt", vexSignal := "timerInterrupt", direction := "in", width := 1
    , cramAxiNet := "1'h0", peerOrEquation := "tied constant 0" }
  , { channel := "interrupt", vexSignal := "softwareInterrupt", direction := "in", width := 1
    , cramAxiNet := "1'h0", peerOrEquation := "tied constant 0" }
  , { channel := "interrupt", vexSignal := "externalInterruptArray[31:0]", direction := "in"
    , width := 32
    , cramAxiNet := "{1'h0, cramsoc_interrupt_30, 6'h00, cramsoc_interrupt[23:0]}"
    , peerOrEquation := "25 active IRQ lines {0..23, 30}; bits {24..29, 31} tied constant 0" }
  -- JTAG (4 ports, 4 bits)
  , { channel := "jtag", vexSignal := "jtag_tck", direction := "in", width := 1
    , cramAxiNet := "jtag_tck", peerOrEquation := "direct top-level port cram_axi.jtag_tck" }
  , { channel := "jtag", vexSignal := "jtag_tdi", direction := "in", width := 1
    , cramAxiNet := "jtag_tdi", peerOrEquation := "direct top-level port cram_axi.jtag_tdi" }
  , { channel := "jtag", vexSignal := "jtag_tms", direction := "in", width := 1
    , cramAxiNet := "jtag_tms", peerOrEquation := "direct top-level port cram_axi.jtag_tms" }
  , { channel := "jtag", vexSignal := "jtag_tdo", direction := "out", width := 1
    , cramAxiNet := "jtag_tdo", peerOrEquation := "direct top-level port cram_axi.jtag_tdo" }
  -- CSR / MMU / Power Status (5 ports, 35 bits)
  , { channel := "csr_mmu_status", vexSignal := "CsrPlugin_inWfi", direction := "out", width := 1
    , cramAxiNet := "cramsoc_wfi_active"
    , peerOrEquation :=
      "U2030:AN3D(idleSleepReady, cpu_int_active, cramsoc_wfi_active) -> sleep_req" }
  , { channel := "csr_mmu_status", vexSignal := "CsrPlugin_privilege[1:0]", direction := "out"
    , width := 2
    , cramAxiNet := "cramsoc_privilege"
    , peerOrEquation := "U778:OR2D(priv[1], priv[0]) -> CoreUser (non-U-mode privilege check)" }
  , { channel := "csr_mmu_status", vexSignal := "MmuPlugin_satp_asid[8:0]", direction := "out"
    , width := 9
    , cramAxiNet := "cramsoc_satp_asid"
    , peerOrEquation := "CoreUser ASID lookup/isolation table" }
  , { channel := "csr_mmu_status", vexSignal := "MmuPlugin_satp_mode", direction := "out"
    , width := 1
    , cramAxiNet := "SYNOPSYS_UNCONNECTED_725", peerOrEquation := "unconnected (pruned)" }
  , { channel := "csr_mmu_status", vexSignal := "MmuPlugin_satp_ppn[21:0]", direction := "out"
    , width := 22
    , cramAxiNet := "SYNOPSYS_UNCONNECTED_{726..747}", peerOrEquation := "unconnected (pruned)" }
  -- IBus AXI (18 ports, 134 bits)
  , { channel := "iBusAxi"
    , vexSignal := "iBusAxi_ar_{valid,addr,id,len,size,burst,lock,cache,prot}, r_ready"
    , direction := "out", width := 56, cramAxiNet := "ibus_axi_*"
    , peerOrEquation :=
      "direct top-level ports cram_axi.ibus_axi_* (arvalid/rready also tap IdleSleepCtrl)" }
  , { channel := "iBusAxi", vexSignal := "iBusAxi_ar_payload_{region[3:0], qos[3:0]}"
    , direction := "out", width := 8, cramAxiNet := "SYNOPSYS_UNCONNECTED_{748..755}"
    , peerOrEquation := "unconnected (pruned)" }
  , { channel := "iBusAxi"
    , vexSignal := "iBusAxi_{ar_ready, r_valid, r_payload_data[63:0], r_payload_resp[1:0]}"
    , direction := "in", width := 68, cramAxiNet := "ibus_axi_*"
    , peerOrEquation :=
      "direct top-level ports cram_axi.ibus_axi_* (rvalid also taps IdleSleepCtrl)" }
  , { channel := "iBusAxi", vexSignal := "iBusAxi_r_payload_{id[0], last[0]}"
    , direction := "in", width := 2, cramAxiNet := "1'h0, 1'h0"
    , peerOrEquation := "tied constant 0" }
  -- DBus AXI (39 ports, 210 bits)
  , { channel := "dBusAxi", vexSignal := "dBusAxi_{aw,w,b_ready,ar,r_ready} active master outputs"
    , direction := "out", width := 159, cramAxiNet := "cramsoc_dbus_axi_*"
    , peerOrEquation :=
      "axi_crossbar slave 0 (s_axi_*); aw_payload_addr[24,16] share test_so122/test_so123"
    , notes :=
      "test_so122/test_so123 left open at top harness, keeping internal crossbar wires intact" }
  , { channel := "dBusAxi", vexSignal := "dBusAxi_{aw,ar}_payload_region[3:0]"
    , direction := "out", width := 8, cramAxiNet := "SYNOPSYS_UNCONNECTED_{756..763}"
    , peerOrEquation := "unconnected (pruned)" }
  , { channel := "dBusAxi"
    , vexSignal := "dBusAxi_{aw_ready,w_ready,b_valid,ar_ready,r_valid,r_data[31:0],r_resp[1:0]}"
    , direction := "in", width := 38, cramAxiNet := "cramsoc_dbus_axi_*"
    , peerOrEquation := "axi_crossbar slave 0 response signals" }
  , { channel := "dBusAxi"
    , vexSignal :=
      "dBusAxi_{b_payload_id[0], b_payload_resp[1:0], r_payload_id[0], r_payload_last[0]}"
    , direction := "in", width := 5, cramAxiNet := "1'h0, 2'h0, 1'h0, 1'h0"
    , peerOrEquation := "tied constant 0" }
  -- SRAM BIST/trim control (3 ports, 5 bits)
  , { channel := "sram_bist_trim", vexSignal := "CMBIST, CMATPG, sramtrm[2:0]"
    , direction := "in", width := 5,
      cramAxiNet := "cmbist, place_opt_HFSNET_1001, {vexsramtrm[2], HFSNET_819, vexsramtrm[0]}"
    , peerOrEquation := "CMBIST=0, CMATPG=0 in functional mode; sramtrm <- vexsramtrm[2:0]" } ]

/-- One active interrupt line mapped into `VexRiscvAxi4.externalInterruptArray[31:0]`. -/
structure IrqSourceEntry where
  irqBit : Nat
  sourcePeripheral : String
  clockDomain : String
  notes : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- Bitmask of all `25` active bits `{0..23, 30}` in `VexRiscvAxi4.externalInterruptArray[31:0]`. -/
def vexActiveIrqMask32 : UInt32 := 0x40FFFFFF

/-- Complete `25`-entry active interrupt source map feeding `VexRiscvAxi4.externalInterruptArray`.
-/
def irqSourceTable : List IrqSourceEntry :=
  ((List.range 20).map fun k =>
    { irqBit := k
    , sourcePeripheral := s!"irqarray{k}"
    , clockDomain := "aclk↑ / always_on↑ (dual-clock bank)"
    , notes := s!"16-bit external bank irqarray_bank{k}" }) ++
  [ { irqBit := 20, sourcePeripheral := "ticktimer", clockDomain := "aclk↑ / always_on↑"
    , notes := "ticktimer alarm / msleep IRQ" }
  , { irqBit := 21, sourcePeripheral := "susres", clockDomain := "aclk↑ / always_on↑"
    , notes := "susres soft_int IRQ" }
  , { irqBit := 22, sourcePeripheral := "mailbox (host)", clockDomain := "aclk↑"
    , notes := "mailbox available / error / abort_init / abort_done" }
  , { irqBit := 23, sourcePeripheral := "mb_client (client)", clockDomain := "aclk↑"
    , notes := "mb_client available / error / abort_init / abort_done" }
  , { irqBit := 30, sourcePeripheral := "cramsoc_timer", clockDomain := "aclk↑"
    , notes := "cramsoc_zero1 && cramsoc_zero2 (zero_pending & enable)" } ]

/-- `axi_crossbar` 1×3 master-port routing inside `cram_axi`. -/
structure AxiCrossbarMasterRoute where
  masterIdx : Nat
  internalBusPrefix : String
  targetInst : String
  targetModOrPort : String
  deriving DecidableEq, Repr, Inhabited

def axiCrossbarMasterTable : List AxiCrossbarMasterRoute :=
  [ { masterIdx := 0, internalBusPrefix := "cramsoc_dbus_peri_*"
    , targetInst := "axi_axil_adapter"
    , targetModOrPort := "axi_axil_adapter_20_20_1_20_1_01 -> top p_axi_*" }
  , { masterIdx := 1, internalBusPrefix := "cramsoc_axi_csr_*"
    , targetInst := "axi_axil_adapter_1"
    , targetModOrPort :=
      "axi_axil_adapter_20_20_1_20_1_00 -> internal socbushandler_* (CSR bridge)" }
  , { masterIdx := 2, internalBusPrefix := "dbus_axi_*"
    , targetInst := "<top>"
    , targetModOrPort := "direct top-level ports cram_axi.dbus_axi_*" } ]

/-- DFT scan-out top ports that also carry live functional `VexRiscvAxi4 → axi_crossbar` bits. -/
structure DftSharedFuncWire where
  scanOutPort : String
  vexPort : String
  vexBit : Nat
  sinkInst : String
  sinkPort : String
  sinkBit : Nat
  deriving DecidableEq, Repr, Inhabited

def dftSharedFuncWires : List DftSharedFuncWire :=
  [ { scanOutPort := "test_so122", vexPort := "dBusAxi_aw_payload_addr", vexBit := 24
    , sinkInst := "axi_crossbar", sinkPort := "s_axi_awaddr", sinkBit := 24 }
  , { scanOutPort := "test_so123", vexPort := "dBusAxi_aw_payload_addr", vexBit := 16
    , sinkInst := "axi_crossbar", sinkPort := "s_axi_awaddr", sinkBit := 16 } ]

theorem vexSocInterconnect_accounting :
    irqSourceTable.length = 25 ∧
    (irqSourceTable.map (·.irqBit)).Nodup ∧
    (vexSocBindings.foldl (fun acc b => acc + b.width) 0) = 465 ∧
    (465 + 3946 + 159 = 4570) ∧
    dftSharedFuncWires.length = 2 := by
  decide

/-! ## 2. Exact `18` Cut `rdram*` SRAM Macro Bindings (`cutSramMacroTable`) -/

inductive SramOwnerGroup where
  | mailboxData
  | dcacheData
  | dcacheTags
  | icacheTags
  | icacheBanks
  deriving DecidableEq, Repr, Inhabited

/-- Exact binding of one cut `rdram*` SRAM macro inside `H_cram_axi_11548`. -/
structure CutSramMacroBinding where
  hierInstPath : String
  macroCell : String
  wrapperModName : String
  ownerGroup : SramOwnerGroup
  slotIdx : Nat
  topRbifChannel : String
  vexLocalRbifChannel? : Option String
  obsFlopsAclkNeg : Nat
  bbOutPiBits : Nat
  bbInPoBits : Nat
  cutPortCount : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Complete 18-macro table of all cut `rdram*` SRAM macros in `cram_axi` (`allowBlackboxOracle =
  false`). -/
def cutSramMacroTable : List CutSramMacroBinding :=
  [ -- 2 × Mailbox unmasked 1024×32 SRAMs (`rbif_rdram1kx32_{0..1}`, 128 aclk↓ FFs)
    { hierInstPath := "u/Ram_1w_1rs/gen_RAM_DP_1024_32_wrmask0_m"
    , macroCell := "rdram1kx32"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_1024_32_400_20_0_a_20_0_a_20_I_rbs_rbif_slavedp_AW_10_DW_321"
    , ownerGroup := .mailboxData, slotIdx := 0
    , topRbifChannel := "rbif_rdram1kx32_0", vexLocalRbifChannel? := none
    , obsFlopsAclkNeg := 64, bbOutPiBits := 32, bbInPoBits := 97, cutPortCount := 14 }
  , { hierInstPath := "u/Ram_1w_1rs_1/gen_RAM_DP_1024_32_wrmask0_m"
    , macroCell := "rdram1kx32"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_1024_32_400_20_0_a_20_0_a_20_I_rbs_rbif_slavedp_AW_10_DW_320"
    , ownerGroup := .mailboxData, slotIdx := 1
    , topRbifChannel := "rbif_rdram1kx32_1", vexLocalRbifChannel? := none
    , obsFlopsAclkNeg := 64, bbOutPiBits := 32, bbInPoBits := 97, cutPortCount := 14 }
  -- 4 × DCache Data byte-masked 1024×32 SRAMs (`VexRiscv.rbif_rdram1kx32_{0..3}` ->
  -- `cram_axi.rbif_rdram1kx32_{2..5}`, 256 aclk↓ FFs)
  , { hierInstPath := "u/VexRiscvAxi4/dataCache_1/ways_0_data/gen_RAM_DP_1024_32_wrmask1_m"
    , macroCell := "rdram1kx32"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_1024_32_1024_32_0_auto_dontCare_10_32_4_1_10_32_I_rbs_rbif_slavedp_AW" ++
        "_10_DW_323"
    , ownerGroup := .dcacheData, slotIdx := 0
    , topRbifChannel := "rbif_rdram1kx32_2", vexLocalRbifChannel? := some "rbif_rdram1kx32_0"
    , obsFlopsAclkNeg := 64, bbOutPiBits := 32, bbInPoBits := 97, cutPortCount := 14 }
  , { hierInstPath := "u/VexRiscvAxi4/dataCache_1/ways_1_data/gen_RAM_DP_1024_32_wrmask1_m"
    , macroCell := "rdram1kx32"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_1024_32_1024_32_0_auto_dontCare_10_32_4_1_10_32_I_rbs_rbif_slavedp_AW" ++
        "_10_DW_322"
    , ownerGroup := .dcacheData, slotIdx := 1
    , topRbifChannel := "rbif_rdram1kx32_3", vexLocalRbifChannel? := some "rbif_rdram1kx32_1"
    , obsFlopsAclkNeg := 64, bbOutPiBits := 32, bbInPoBits := 97, cutPortCount := 14 }
  , { hierInstPath := "u/VexRiscvAxi4/dataCache_1/ways_2_data/gen_RAM_DP_1024_32_wrmask1_m"
    , macroCell := "rdram1kx32"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_1024_32_1024_32_0_auto_dontCare_10_32_4_1_10_32_I_rbs_rbif_slavedp_AW" ++
        "_10_DW_321"
    , ownerGroup := .dcacheData, slotIdx := 2
    , topRbifChannel := "rbif_rdram1kx32_4", vexLocalRbifChannel? := some "rbif_rdram1kx32_2"
    , obsFlopsAclkNeg := 64, bbOutPiBits := 32, bbInPoBits := 97, cutPortCount := 14 }
  , { hierInstPath := "u/VexRiscvAxi4/dataCache_1/ways_3_data/gen_RAM_DP_1024_32_wrmask1_m"
    , macroCell := "rdram1kx32"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_1024_32_1024_32_0_auto_dontCare_10_32_4_1_10_32_I_rbs_rbif_slavedp_AW" ++
        "_10_DW_320"
    , ownerGroup := .dcacheData, slotIdx := 3
    , topRbifChannel := "rbif_rdram1kx32_5", vexLocalRbifChannel? := some "rbif_rdram1kx32_3"
    , obsFlopsAclkNeg := 64, bbOutPiBits := 32, bbInPoBits := 97, cutPortCount := 14 }
  -- 4 × DCache Tags 128×22 SRAMs (`rbif_rdram128x22_{0..3}`, 176 aclk↓ FFs)
  , { hierInstPath := "u/VexRiscvAxi4/dataCache_1/ways_0_tags/gen_RAM_DP_128_22_m"
    , macroCell := "rdram128x22"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_223"
    , ownerGroup := .dcacheTags, slotIdx := 0
    , topRbifChannel := "rbif_rdram128x22_0", vexLocalRbifChannel? := some "rbif_rdram128x22_0"
    , obsFlopsAclkNeg := 44, bbOutPiBits := 22, bbInPoBits := 49, cutPortCount := 13 }
  , { hierInstPath := "u/VexRiscvAxi4/dataCache_1/ways_1_tags/gen_RAM_DP_128_22_m"
    , macroCell := "rdram128x22"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_222"
    , ownerGroup := .dcacheTags, slotIdx := 1
    , topRbifChannel := "rbif_rdram128x22_1", vexLocalRbifChannel? := some "rbif_rdram128x22_1"
    , obsFlopsAclkNeg := 44, bbOutPiBits := 22, bbInPoBits := 49, cutPortCount := 13 }
  , { hierInstPath := "u/VexRiscvAxi4/dataCache_1/ways_2_tags/gen_RAM_DP_128_22_m"
    , macroCell := "rdram128x22"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_221"
    , ownerGroup := .dcacheTags, slotIdx := 2
    , topRbifChannel := "rbif_rdram128x22_2", vexLocalRbifChannel? := some "rbif_rdram128x22_2"
    , obsFlopsAclkNeg := 44, bbOutPiBits := 22, bbInPoBits := 49, cutPortCount := 13 }
  , { hierInstPath := "u/VexRiscvAxi4/dataCache_1/ways_3_tags/gen_RAM_DP_128_22_m"
    , macroCell := "rdram128x22"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_220"
    , ownerGroup := .dcacheTags, slotIdx := 3
    , topRbifChannel := "rbif_rdram128x22_3", vexLocalRbifChannel? := some "rbif_rdram128x22_3"
    , obsFlopsAclkNeg := 44, bbOutPiBits := 22, bbInPoBits := 49, cutPortCount := 13 }
  -- 4 × ICache Tags 128×22 SRAMs (`ICache.rbif_rdram128x22_{0..3}` ->
  -- `cram_axi.rbif_rdram128x22_{4..7}`, 176 aclk↓ FFs)
  , { hierInstPath := "u/VexRiscvAxi4/IBusCachedPlugin_cache/ways_0_tags/gen_RAM_DP_128_22_m"
    , macroCell := "rdram128x22"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_227"
    , ownerGroup := .icacheTags, slotIdx := 0
    , topRbifChannel := "rbif_rdram128x22_4", vexLocalRbifChannel? := some "rbif_rdram128x22_4"
    , obsFlopsAclkNeg := 44, bbOutPiBits := 22, bbInPoBits := 49, cutPortCount := 13 }
  , { hierInstPath := "u/VexRiscvAxi4/IBusCachedPlugin_cache/ways_1_tags/gen_RAM_DP_128_22_m"
    , macroCell := "rdram128x22"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_226"
    , ownerGroup := .icacheTags, slotIdx := 1
    , topRbifChannel := "rbif_rdram128x22_5", vexLocalRbifChannel? := some "rbif_rdram128x22_5"
    , obsFlopsAclkNeg := 44, bbOutPiBits := 22, bbInPoBits := 49, cutPortCount := 13 }
  , { hierInstPath := "u/VexRiscvAxi4/IBusCachedPlugin_cache/ways_2_tags/gen_RAM_DP_128_22_m"
    , macroCell := "rdram128x22"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_225"
    , ownerGroup := .icacheTags, slotIdx := 2
    , topRbifChannel := "rbif_rdram128x22_6", vexLocalRbifChannel? := some "rbif_rdram128x22_6"
    , obsFlopsAclkNeg := 44, bbOutPiBits := 22, bbInPoBits := 49, cutPortCount := 13 }
  , { hierInstPath := "u/VexRiscvAxi4/IBusCachedPlugin_cache/ways_3_tags/gen_RAM_DP_128_22_m"
    , macroCell := "rdram128x22"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_224"
    , ownerGroup := .icacheTags, slotIdx := 3
    , topRbifChannel := "rbif_rdram128x22_7", vexLocalRbifChannel? := some "rbif_rdram128x22_7"
    , obsFlopsAclkNeg := 44, bbOutPiBits := 22, bbInPoBits := 49, cutPortCount := 13 }
  -- 4 × ICache Data Banks 512×64 SRAMs (`rbif_rdram512x64_{0..3}`, 512 aclk↓ FFs)
  , { hierInstPath := "u/VexRiscvAxi4/IBusCachedPlugin_cache/banks_0/gen_RAM_DP_512_64_m"
    , macroCell := "rdram512x64"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_512_64_512_64_0_auto_dontCare_9_64_1_0_9_64_I_rbs_rbif_slavedp_AW_9_DW_643"
    , ownerGroup := .icacheBanks, slotIdx := 0
    , topRbifChannel := "rbif_rdram512x64_0", vexLocalRbifChannel? := some "rbif_rdram512x64_0"
    , obsFlopsAclkNeg := 128, bbOutPiBits := 64, bbInPoBits := 95, cutPortCount := 13 }
  , { hierInstPath := "u/VexRiscvAxi4/IBusCachedPlugin_cache/banks_1/gen_RAM_DP_512_64_m"
    , macroCell := "rdram512x64"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_512_64_512_64_0_auto_dontCare_9_64_1_0_9_64_I_rbs_rbif_slavedp_AW_9_DW_642"
    , ownerGroup := .icacheBanks, slotIdx := 1
    , topRbifChannel := "rbif_rdram512x64_1", vexLocalRbifChannel? := some "rbif_rdram512x64_1"
    , obsFlopsAclkNeg := 128, bbOutPiBits := 64, bbInPoBits := 95, cutPortCount := 13 }
  , { hierInstPath := "u/VexRiscvAxi4/IBusCachedPlugin_cache/banks_2/gen_RAM_DP_512_64_m"
    , macroCell := "rdram512x64"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_512_64_512_64_0_auto_dontCare_9_64_1_0_9_64_I_rbs_rbif_slavedp_AW_9_DW_641"
    , ownerGroup := .icacheBanks, slotIdx := 2
    , topRbifChannel := "rbif_rdram512x64_2", vexLocalRbifChannel? := some "rbif_rdram512x64_2"
    , obsFlopsAclkNeg := 128, bbOutPiBits := 64, bbInPoBits := 95, cutPortCount := 13 }
  , { hierInstPath := "u/VexRiscvAxi4/IBusCachedPlugin_cache/banks_3/gen_RAM_DP_512_64_m"
    , macroCell := "rdram512x64"
    , wrapperModName :=
      "Ram_1w_1rs_RAM_DP_512_64_512_64_0_auto_dontCare_9_64_1_0_9_64_I_rbs_rbif_slavedp_AW_9_DW_640"
    , ownerGroup := .icacheBanks, slotIdx := 3
    , topRbifChannel := "rbif_rdram512x64_3", vexLocalRbifChannel? := some "rbif_rdram512x64_3"
    , obsFlopsAclkNeg := 128, bbOutPiBits := 64, bbInPoBits := 95, cutPortCount := 13 } ]

theorem cutSramMacroTable_exact_18 :
    cutSramMacroTable.length = 18 ∧
    (cutSramMacroTable.map (·.hierInstPath)).Nodup ∧
    (cutSramMacroTable.map (·.topRbifChannel)).Nodup ∧
    (cutSramMacroTable.foldl (fun acc r => acc + r.obsFlopsAclkNeg) 0) = 1248 ∧
    ((cutSramMacroTable.filter (·.ownerGroup == .mailboxData)).foldl
      (fun acc r => acc + r.obsFlopsAclkNeg) 0) = 128 ∧
    ((cutSramMacroTable.filter (·.ownerGroup != .mailboxData)).foldl
      (fun acc r => acc + r.obsFlopsAclkNeg) 0) = 1120 ∧
    (cutSramMacroTable.foldl (fun acc r => acc + r.bbOutPiBits) 0) = 624 ∧
    (cutSramMacroTable.foldl (fun acc r => acc + r.bbInPoBits) 0) = 1354 ∧
    (cutSramMacroTable.foldl (fun acc r => acc + r.cutPortCount) 0) = 240 := by
  decide

/-! ## 3. Exact Partition of All `4,358` PIs, `3,166` POs & `292` Tied/Masked DFT/CTS Ports -/

/-- One disjoint I/O partition bucket for `H_cram_axi_11548` (`nlTicks`). -/
structure IoGroupEntry where
  groupId : String
  kind : String
  portCount : Nat
  bitCount : Nat
  notes : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- Exact partition of all `4,358` primary inputs of `nlTicks` (`5` domain ticks + `4,353` raw PIs).
-/
def cramAxiPiPartition : List IoGroupEntry :=
  [ -- 5 discrete clock-domain tick enables synthesized by `ticksToEnables`
    { groupId := "domain_ticks_5", kind := "ticks", portCount := 5, bitCount := 5
    , notes := "always_on↑, aclk↑, aclk↓, jtag_tck↑, jtag_tck↓" }
  -- 3 raw clock pins on `H_cram_axi_11548`
  , { groupId := "clock_pins", kind := "clocks", portCount := 3, bitCount := 3
    , notes := "aclk, always_on (unified with ZCTSNET_{22,24,26}), jtag_tck" }
  -- 68 external functional SoC input ports (564 bits)
  , { groupId := "reset_trim", kind := "soc_func", portCount := 3, bitCount := 34
    , notes := "rst[1], trimming_reset[32], trimming_reset_ena[1]" }
  , { groupId := "ibus_axi", kind := "soc_func", portCount := 13, bitCount := 78
    , notes := "IBus AXI external slave responses (arready, rvalid, rdata[63:0], rresp, ...)" }
  , { groupId := "dbus_axi", kind := "soc_func", portCount := 13, bitCount := 46
    , notes := "DBus AXI external slave responses (awready, wready, b*, arready, r*)" }
  , { groupId := "p_axi", kind := "soc_func", portCount := 8, bitCount := 41
    , notes := "Peripheral AXI-Lite external slave responses" }
  , { groupId := "jtag", kind := "soc_func", portCount := 3, bitCount := 3
    , notes := "jtag_tdi, jtag_tms, jtag_trst_n" }
  , { groupId := "irqarray_banks", kind := "soc_func", portCount := 20, bitCount := 320
    , notes := "irqarray_bank0..19 (20 × 16-bit external interrupt inputs)" }
  , { groupId := "mailbox", kind := "soc_func", portCount := 5, bitCount := 36
    , notes := "mbox_w_dat[32], mbox_w_valid, mbox_r_ready, mbox_w_abort, mbox_r_abort" }
  , { groupId := "coreuser", kind := "soc_func", portCount := 2, bitCount := 3
    , notes := "default_user[2], default_mm[1]" }
  , { groupId := "sys_misc", kind := "soc_func", portCount := 1, bitCount := 3
    , notes := "vexsramtrm[3]" }
  -- 200 external `rbif_rdram*` SRAM-BIST/trim input ports (3,162 bits; BIST muxed out at cmbist=0)
  , { groupId := "rbif_mbox_1kx32", kind := "sram_rbif", portCount := 24, bitCount := 338
    , notes := "rbif_rdram1kx32_{0..1}__ram* BIST/trim inputs (Mailbox)" }
  , { groupId := "rbif_dcache_1kx32", kind := "sram_rbif", portCount := 44, bitCount := 672
    , notes := "rbif_rdram1kx32_{2..5}__ram* BIST/trim inputs (DCache data)" }
  , { groupId := "rbif_tags_128x22", kind := "sram_rbif", portCount := 88, bitCount := 976
    , notes := "rbif_rdram128x22_{0..7}__ram* BIST/trim inputs (DCache 0..3 + ICache 4..7 tags)" }
  , { groupId := "rbif_icache_512x64", kind := "sram_rbif", portCount := 44, bitCount := 1176
    , notes := "rbif_rdram512x64_{0..3}__ram* BIST/trim inputs (ICache banks)" }
  -- 18 cut SRAM macro read-data ports (`bb_out__*__qa`, 624 bits)
  , { groupId := "cut_sram_mbox_qa", kind := "cut_sram", portCount := 2, bitCount := 64
    , notes := "2 × rdram1kx32 qa[31:0] (Mailbox)" }
  , { groupId := "cut_sram_dcache_data_qa", kind := "cut_sram", portCount := 4, bitCount := 128
    , notes := "4 × rdram1kx32 qa[31:0] (DCache data)" }
  , { groupId := "cut_sram_dcache_tags_qa", kind := "cut_sram", portCount := 4, bitCount := 88
    , notes := "4 × rdram128x22 qa[21:0] (DCache tags)" }
  , { groupId := "cut_sram_icache_tags_qa", kind := "cut_sram", portCount := 4, bitCount := 88
    , notes := "4 × rdram128x22 qa[21:0] (ICache tags)" }
  , { groupId := "cut_sram_icache_banks_qa", kind := "cut_sram", portCount := 4, bitCount := 256
    , notes := "4 × rdram512x64 qa[63:0] (ICache banks)" } ]

/-- Exact partition of all `3,166` primary outputs of `nlRaw` / `nlTicks`. -/
def cramAxiPoPartition : List IoGroupEntry :=
  [ -- 83 external functional SoC output ports (564 bits)
    { groupId := "ibus_axi", kind := "soc_func", portCount := 31, bitCount := 205
    , notes := "IBus AXI master outputs (ar*, rready, plus tied-off write channels)" }
  , { groupId := "dbus_axi", kind := "soc_func", portCount := 31, bitCount := 169
    , notes := "DBus AXI crossbar M2 master outputs (aw*, w*, bready, ar*, rready)" }
  , { groupId := "p_axi", kind := "soc_func", portCount := 11, bitCount := 111
    , notes := "Peripheral AXI-Lite master outputs (via axi_axil_adapter)" }
  , { groupId := "jtag", kind := "soc_func", portCount := 1, bitCount := 1
    , notes := "jtag_tdo" }
  , { groupId := "mailbox", kind := "soc_func", portCount := 5, bitCount := 36
    , notes := "mbox_r_dat[32], mbox_w_ready, mbox_w_done, mbox_r_valid, mbox_r_done" }
  , { groupId := "coreuser", kind := "soc_func", portCount := 2, bitCount := 9
    , notes := "coreuser_vex[8], vex_mm[1]" }
  , { groupId := "sys_misc", kind := "soc_func", portCount := 2, bitCount := 33
    , notes := "sleep_req[1], test[32]" }
  -- 36 external `rbif_rdram*` SRAM-BIST readback ports (`ramrdata` / `ramrdatab`, 1,248 bits)
  , { groupId := "rbif_mbox_1kx32", kind := "sram_rbif", portCount := 4, bitCount := 128
    , notes := "rbif_rdram1kx32_{0..1}__ramrdata{,b} (Mailbox)" }
  , { groupId := "rbif_dcache_1kx32", kind := "sram_rbif", portCount := 8, bitCount := 256
    , notes := "rbif_rdram1kx32_{2..5}__ramrdata{,b} (DCache data)" }
  , { groupId := "rbif_tags_128x22", kind := "sram_rbif", portCount := 16, bitCount := 352
    , notes := "rbif_rdram128x22_{0..7}__ramrdata{,b} (DCache + ICache tags)" }
  , { groupId := "rbif_icache_512x64", kind := "sram_rbif", portCount := 8, bitCount := 512
    , notes := "rbif_rdram512x64_{0..3}__ramrdata{,b} (ICache banks)" }
  -- 222 cut SRAM macro command/data/trim input cones (`bb_in__*`, 1,354 bits)
  , { groupId := "cut_sram_mbox_in", kind := "cut_sram", portCount := 26, bitCount := 194
    , notes := "2 × rdram1kx32 input cones (97 bits each)" }
  , { groupId := "cut_sram_dcache_data_in", kind := "cut_sram", portCount := 52, bitCount := 388
    , notes := "4 × rdram1kx32 input cones (97 bits each)" }
  , { groupId := "cut_sram_dcache_tags_in", kind := "cut_sram", portCount := 48, bitCount := 196
    , notes := "4 × rdram128x22 input cones (49 bits each)" }
  , { groupId := "cut_sram_icache_tags_in", kind := "cut_sram", portCount := 48, bitCount := 196
    , notes := "4 × rdram128x22 input cones (49 bits each)" }
  , { groupId := "cut_sram_icache_banks_in", kind := "cut_sram", portCount := 48, bitCount := 380
    , notes := "4 × rdram512x64 input cones (95 bits each)" } ]

/-- Exact accounting of the `292` DFT/scan/CTS top ports tied or left open in `H_cram_axi_11548`. -/
def cramAxiDftCtsTiePartition : List IoGroupEntry :=
  [ { groupId := "dft_zero_ctrl", kind := "tied_zero", portCount := 6, bitCount := 6
    , notes :=
      "test_se=0, cmatpg=0, cmbist=0, cts1=0, Internal_scan_in=0, ScanCompression_mode_in=0 " ++
        "(note: cts0 is internal DCCKBD(aclk))" }
  , { groupId := "dft_zero_test_si", kind := "tied_zero", portCount := 159, bitCount := 159
    , notes := "test_si* scan-chain inputs tied to 0" }
  , { groupId := "cts_always_on", kind := "tied_always_on", portCount := 3, bitCount := 3
    , notes := "clock_opt_cts_func1_ZCTSNET_{22,24,26} tied to always_on" }
  , { groupId := "dft_open_test_so", kind := "open_scan_out", portCount := 124, bitCount := 124
    , notes :=
      "test_so* scan-chain taps left open (test_so122/123 preserved internally on Vex->xbar)" } ]

theorem cramAxiPiPartition_exact_4358 :
    (cramAxiPiPartition.foldl (fun acc g => acc + g.bitCount) 0) = 4358 ∧
    ((cramAxiPiPartition.filter (·.kind == "ticks")).foldl (fun acc g => acc + g.bitCount) 0) = 5 ∧
    ((cramAxiPiPartition.filter (·.kind == "clocks")).foldl (fun acc g => acc + g.bitCount) 0) = 3 ∧
    ((cramAxiPiPartition.filter (·.kind == "soc_func")).foldl (fun acc g =>
      acc + g.bitCount) 0) = 564 ∧
    ((cramAxiPiPartition.filter (·.kind == "sram_rbif")).foldl (fun acc g =>
      acc + g.bitCount) 0) = 3162 ∧
    ((cramAxiPiPartition.filter (·.kind == "cut_sram")).foldl (fun acc g =>
      acc + g.bitCount) 0) = 624 := by
  decide

theorem cramAxiPoPartition_exact_3166 :
    (cramAxiPoPartition.foldl (fun acc g => acc + g.bitCount) 0) = 3166 ∧
    ((cramAxiPoPartition.filter (·.kind == "soc_func")).foldl (fun acc g =>
      acc + g.bitCount) 0) = 564 ∧
    ((cramAxiPoPartition.filter (·.kind == "sram_rbif")).foldl (fun acc g =>
      acc + g.bitCount) 0) = 1248 ∧
    ((cramAxiPoPartition.filter (·.kind == "cut_sram")).foldl (fun acc g =>
      acc + g.bitCount) 0) = 1354 := by
  decide

theorem cramAxiTopPortCount_exact_682 :
    let topInPorts := (cramAxiPiPartition.filter fun g =>
      g.kind == "clocks" || g.kind == "soc_func" || g.kind == "sram_rbif").foldl
        (fun acc g => acc + g.portCount) 0
    let topOutPorts := (cramAxiPoPartition.filter fun g =>
      g.kind == "soc_func" || g.kind == "sram_rbif").foldl
        (fun acc g => acc + g.portCount) 0
    let dftPorts := cramAxiDftCtsTiePartition.foldl (fun acc g => acc + g.portCount) 0
    topInPorts = 271 ∧ topOutPorts = 119 ∧ dftPorts = 292 ∧
    topInPorts + topOutPorts + dftPorts = 682 := by
  decide

/-- Classify any raw (non-tick) PI port name of `cutMod` (`H_cram_axi_11548`) into its exact
`cramAxiPiPartition` `groupId`. -/
def classifyCramAxiRawPiPort (p : String) : String :=
  if p == "aclk" || p == "always_on" || p == "jtag_tck" then "clock_pins"
  else if p == "rst" || p == "trimming_reset" || p == "trimming_reset_ena" then "reset_trim"
  else if p.startsWith "ibus_axi_" then "ibus_axi"
  else if p.startsWith "dbus_axi_" then "dbus_axi"
  else if p.startsWith "p_axi_" then "p_axi"
  else if p.startsWith "jtag_" then "jtag"
  else if p.startsWith "irqarray_bank" then "irqarray_banks"
  else if p.startsWith "mbox_" then "mailbox"
  else if p == "default_user" || p == "default_mm" then "coreuser"
  else if p == "vexsramtrm" then "sys_misc"
  else if p.startsWith "rbif_rdram1kx32_0__" ||
    p.startsWith "rbif_rdram1kx32_1__" then "rbif_mbox_1kx32"
  else if p.startsWith "rbif_rdram1kx32_" then "rbif_dcache_1kx32"
  else if p.startsWith "rbif_rdram128x22_" then "rbif_tags_128x22"
  else if p.startsWith "rbif_rdram512x64_" then "rbif_icache_512x64"
  else if p.startsWith "bb_out__u_Ram_1w_1rs" then "cut_sram_mbox_qa"
  else if p.startsWith "bb_out__u_VexRiscvAxi4_dataCache_1_ways_" &&
    p.contains "_data_" then "cut_sram_dcache_data_qa"
  else if p.startsWith "bb_out__u_VexRiscvAxi4_dataCache_1_ways_" &&
    p.contains "_tags_" then "cut_sram_dcache_tags_qa"
  else if p.startsWith "bb_out__u_VexRiscvAxi4_IBusCachedPlugin_cache_ways_"
    then "cut_sram_icache_tags_qa"
  else if p.startsWith "bb_out__u_VexRiscvAxi4_IBusCachedPlugin_cache_banks_"
    then "cut_sram_icache_banks_qa"
  else s!"unclassified_pi:{p}"

/-- Classify any PO port name of `cutMod` (`H_cram_axi_11548`) into its exact `cramAxiPoPartition`
`groupId`. -/
def classifyCramAxiPoPort (p : String) : String :=
  if p.startsWith "ibus_axi_" then "ibus_axi"
  else if p.startsWith "dbus_axi_" then "dbus_axi"
  else if p.startsWith "p_axi_" then "p_axi"
  else if p == "jtag_tdo" then "jtag"
  else if p.startsWith "mbox_" then "mailbox"
  else if p == "coreuser_vex" || p == "vex_mm" then "coreuser"
  else if p == "sleep_req" || p == "test" then "sys_misc"
  else if p.startsWith "rbif_rdram1kx32_0__" ||
    p.startsWith "rbif_rdram1kx32_1__" then "rbif_mbox_1kx32"
  else if p.startsWith "rbif_rdram1kx32_" then "rbif_dcache_1kx32"
  else if p.startsWith "rbif_rdram128x22_" then "rbif_tags_128x22"
  else if p.startsWith "rbif_rdram512x64_" then "rbif_icache_512x64"
  else if p.startsWith "bb_in__u_Ram_1w_1rs" then "cut_sram_mbox_in"
  else if p.startsWith "bb_in__u_VexRiscvAxi4_dataCache_1_ways_" &&
    p.contains "_data_" then "cut_sram_dcache_data_in"
  else if p.startsWith "bb_in__u_VexRiscvAxi4_dataCache_1_ways_" &&
    p.contains "_tags_" then "cut_sram_dcache_tags_in"
  else if p.startsWith "bb_in__u_VexRiscvAxi4_IBusCachedPlugin_cache_ways_"
    then "cut_sram_icache_tags_in"
  else if p.startsWith "bb_in__u_VexRiscvAxi4_IBusCachedPlugin_cache_banks_"
    then "cut_sram_icache_banks_in"
  else s!"unclassified_po:{p}"

/-- Canonical `16` disjoint PO-shard predicates covering 100% of all `3,166` primary outputs of
`cram_axi` — directly consumable by `WholeChipInfra.buildNamedPoShards` for 16-way parallel PO CEC!
-/
def cramAxiCanonicalPoShardGroups : Array (String × (String → Bool) × String) :=
  cramAxiPoPartition.toArray.map fun g =>
    (s!"po_{g.groupId}", fun p => classifyCramAxiPoPort p == g.groupId,
      s!"{g.bitCount} PO bits ({g.kind}): {g.notes}")

/-! ## 4. Exact Async-Clear (`1,210`) & Async-Set (`3`) Flop Breakdown by Subsystem -/

/-- Top-level Baochip-1x architectural subsystem partition (`11,548` FF). -/
inductive ChipSubsystem where
  | vexCore
  | axiFabric
  | sramWrappers
  | csrPeriphs
  deriving DecidableEq, Repr, Inhabited

def ChipSubsystem.label : ChipSubsystem → String
  | .vexCore => "VexCore"
  | .axiFabric => "AxiFabric"
  | .sramWrappers => "SramWrappers"
  | .csrPeriphs => "CsrPeriphs"

/-- Exact `(subsystem, unit, clockDomain, resetClass)` slice accounting for all `11,548` flops. -/
structure AsyncResetSliceEntry where
  subsys : ChipSubsystem
  unitName : String
  clockDomain : String
  totalFlops : Nat
  syncOrNoneFlops : Nat
  asyncClearFlops : Nat
  asyncSetFlops : Nat
  resetRoot : String
  notes : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- Exact breakdown of all `11,548` flops across subsystems, clock domains, and async reset classes.
Critical for `qBaochip1xSiliconWrap` (Decisions 12 & 13):
- `VexCore` (`4,625` FF): `0` async flops.
- `CsrPeriphs` (`4,424` FF): `0` async flops.
- `SramWrappers` (`1,249` FF): `1,248` `aclk↓` `Ram_1w_1rs_*` flops have `0` async resets; ONLY
  `fdre_cosim/inner_Q_reg` (`1` `aclk↑` FF) has async-clear (`CDN`, `rst` active-high).
- `AxiFabric` (`1,250` FF, all `aclk↑`): `axi_axil_adapter` (`248`) and `axi_axil_adapter_1` (`248`)
  are 100% async-clear (`CDN`, `rst` active-high); `axi_crossbar` (`754`) splits into `713`
  async-clear (`CDN`, `rst` active-high), `3` async-set (`SDN`, `rst` active-high:
  `m_ifaces_{0,1,2}__w_select_new_reg_reg`), and `38` **sync-only** arbiter flops (`none` async)! -/
def asyncResetSubsysTable : List AsyncResetSliceEntry :=
  [ { subsys := .vexCore, unitName := "VexRiscvAxi4 (aclk↑)", clockDomain := "aclk↑"
    , totalFlops := 4540, syncOrNoneFlops := 4540, asyncClearFlops := 0, asyncSetFlops := 0
    , resetRoot := "none",
      notes := "CPU pipeline, caches ctrl, MMU, CSR, AES, DebugPlugin/SystemDebugger" }
  , { subsys := .vexCore, unitName := "JtagBridge (tck↑)", clockDomain := "jtag_tck↑"
    , totalFlops := 84, syncOrNoneFlops := 84, asyncClearFlops := 0, asyncSetFlops := 0
    , resetRoot := "none", notes := "JTAG TAP FSM + shift/capture registers" }
  , { subsys := .vexCore, unitName := "JtagBridge (tck↓)", clockDomain := "jtag_tck↓"
    , totalFlops := 1, syncOrNoneFlops := 1, asyncClearFlops := 0, asyncSetFlops := 0
    , resetRoot := "none", notes := "JTAG TDO negedge output flop" }
  , { subsys := .axiFabric, unitName := "axi_axil_adapter (M0 -> p_axi)", clockDomain := "aclk↑"
    , totalFlops := 248, syncOrNoneFlops := 0, asyncClearFlops := 248, asyncSetFlops := 0
    , resetRoot := "rst (high -> CDN)", notes := "100% D-MB-CDN async-clear" }
  , { subsys := .axiFabric, unitName := "axi_axil_adapter_1 (M1 -> CSR)", clockDomain := "aclk↑"
    , totalFlops := 248, syncOrNoneFlops := 0, asyncClearFlops := 248, asyncSetFlops := 0
    , resetRoot := "rst (high -> CDN)", notes := "100% D-MB-CDN async-clear" }
  , { subsys := .axiFabric, unitName := "axi_crossbar (non-arbiter regs)", clockDomain := "aclk↑"
    , totalFlops := 716, syncOrNoneFlops := 0, asyncClearFlops := 713, asyncSetFlops := 3
    , resetRoot := "rst (high -> CDN/SDN)",
      notes := "713 CDN async-clear + 3 SDN async-set (m_ifaces_{0..2}__w_select_new_reg_reg)" }
  , { subsys := .axiFabric, unitName := "axi_crossbar (8 arbiter submodules)"
    , clockDomain := "aclk↑"
    , totalFlops := 38, syncOrNoneFlops := 38, asyncClearFlops := 0, asyncSetFlops := 0
    , resetRoot := "none (sync-only SDFK)", notes := "DO NOT async-clear when tick_aclk_pos=0!" }
  , { subsys := .sramWrappers, unitName := "16 VexRiscv cache Ram_1w_1rs_*", clockDomain := "aclk↓"
    , totalFlops := 1120, syncOrNoneFlops := 1120, asyncClearFlops := 0, asyncSetFlops := 0
    , resetRoot := "none",
      notes := "ICache banks 512 + ICache tags 176 + DCache tags 176 + DCache data 256" }
  , { subsys := .sramWrappers, unitName := "2 Mailbox Ram_1w_1rs_*", clockDomain := "aclk↓"
    , totalFlops := 128, syncOrNoneFlops := 128, asyncClearFlops := 0, asyncSetFlops := 0
    , resetRoot := "none", notes := "Ram_1w_1rs (64) + Ram_1w_1rs_1 (64)" }
  , { subsys := .sramWrappers, unitName := "fdre_cosim", clockDomain := "aclk↑"
    , totalFlops := 1, syncOrNoneFlops := 0, asyncClearFlops := 1, asyncSetFlops := 0
    , resetRoot := "rst (high -> CDN)", notes := "fdre_cosim/inner_Q_reg async-clear" }
  , { subsys := .csrPeriphs, unitName := "CsrPeriphs (aclk↑)", clockDomain := "aclk↑"
    , totalFlops := 3062, syncOrNoneFlops := 3062, asyncClearFlops := 0, asyncSetFlops := 0
    , resetRoot := "none",
      notes := "CSR bridge, IRQ CSR side, mailbox, coreuser, timers, sync banks" }
  , { subsys := .csrPeriphs, unitName := "CsrPeriphs (always_on↑)", clockDomain := "always_on↑"
    , totalFlops := 1362, syncOrNoneFlops := 1362, asyncClearFlops := 0, asyncSetFlops := 0
    , resetRoot := "none",
      notes := "always_on (1) + ZCTSNET_22 (29) + ZCTSNET_24 (51) + ZCTSNET_26 (1281)" } ]

/-- Exact hierarchical instance paths (stripped of leading `u/`) of all `3` `SDFSNQOPPSBD`
async-set flip-flops in `cram_axi` (all in `axi_crossbar`, active-high `rst → SDN`). -/
def asyncSetFlopPaths : List String :=
  [ "axi_crossbar/axi_crossbar_wr_inst/m_ifaces_0__w_select_new_reg_reg"
  , "axi_crossbar/axi_crossbar_wr_inst/m_ifaces_1__w_select_new_reg_reg"
  , "axi_crossbar/axi_crossbar_wr_inst/m_ifaces_2__w_select_new_reg_reg" ]

/-- Exact hierarchical instance path of the `1` `SramWrappers` async-clear flip-flop. -/
def fdreCosimAsyncClearPath : String :=
  "fdre_cosim/inner_Q_reg"

/-- Exact prefixes and flop counts of the `8` sync-only (`reset_kind = none`) arbiter submodules
inside `axi_crossbar` (`9 + 10 + 9 + 10 = 38` FFs) that must NOT be overwritten by the
`AxiFabric` `asyncRst` overlay when `tick_aclk_pos = 0`. -/
def axiCrossbarSyncOnlyArbiters : List (String × Nat) :=
  [ ("axi_crossbar/axi_crossbar_rd_inst/m_ifaces_0__a_arb_inst/", 3)
  , ("axi_crossbar/axi_crossbar_rd_inst/m_ifaces_1__a_arb_inst/", 3)
  , ("axi_crossbar/axi_crossbar_rd_inst/m_ifaces_2__a_arb_inst/", 3)
  , ("axi_crossbar/axi_crossbar_rd_inst/s_ifaces_0__r_arb_inst/", 10)
  , ("axi_crossbar/axi_crossbar_wr_inst/m_ifaces_0__a_arb_inst/", 3)
  , ("axi_crossbar/axi_crossbar_wr_inst/m_ifaces_1__a_arb_inst/", 3)
  , ("axi_crossbar/axi_crossbar_wr_inst/m_ifaces_2__a_arb_inst/", 3)
  , ("axi_crossbar/axi_crossbar_wr_inst/s_ifaces_0__b_arb_inst/", 10) ]

theorem asyncResetSubsysTable_exact_11548 :
    (asyncResetSubsysTable.foldl (fun acc r => acc + r.totalFlops) 0) = 11548 ∧
    (asyncResetSubsysTable.foldl (fun acc r => acc + r.syncOrNoneFlops) 0) = 10335 ∧
    (asyncResetSubsysTable.foldl (fun acc r => acc + r.asyncClearFlops) 0) = 1210 ∧
    (asyncResetSubsysTable.foldl (fun acc r => acc + r.asyncSetFlops) 0) = 3 ∧
    (asyncResetSubsysTable.all fun r =>
      r.totalFlops == r.syncOrNoneFlops + r.asyncClearFlops + r.asyncSetFlops) = true ∧
    ((asyncResetSubsysTable.filter (·.subsys == .vexCore)).foldl (fun acc r =>
      acc + r.totalFlops) 0) = 4625 ∧
    ((asyncResetSubsysTable.filter (·.subsys == .axiFabric)).foldl (fun acc r =>
      acc + r.totalFlops) 0) = 1250 ∧
    ((asyncResetSubsysTable.filter (·.subsys == .sramWrappers)).foldl (fun acc r =>
      acc + r.totalFlops) 0) = 1249 ∧
    ((asyncResetSubsysTable.filter (·.subsys == .csrPeriphs)).foldl (fun acc r =>
      acc + r.totalFlops) 0) = 4424 ∧
    ((asyncResetSubsysTable.filter (·.clockDomain == "aclk↑")).foldl (fun acc r =>
      acc + r.totalFlops) 0) = 8853 ∧
    ((asyncResetSubsysTable.filter (·.clockDomain == "always_on↑")).foldl (fun acc r =>
      acc + r.totalFlops) 0) = 1362 ∧
    ((asyncResetSubsysTable.filter (·.clockDomain == "aclk↓")).foldl (fun acc r =>
      acc + r.totalFlops) 0) = 1248 ∧
    ((asyncResetSubsysTable.filter (·.clockDomain == "jtag_tck↑")).foldl (fun acc r =>
      acc + r.totalFlops) 0) = 84 ∧
    ((asyncResetSubsysTable.filter (·.clockDomain == "jtag_tck↓")).foldl (fun acc r =>
      acc + r.totalFlops) 0) = 1 ∧
    asyncSetFlopPaths.length = 3 ∧
    (axiCrossbarSyncOnlyArbiters.foldl (fun acc p => acc + p.2) 0) = 38 := by
  decide

/-- Classify a `flop_table.jsonl` / unwrapped `H_cram_axi_11548` flop instance path into its
top-level `ChipSubsystem`. -/
def classifyFlopSubsystem (instPath : String) : ChipSubsystem :=
  if instPath.startsWith "VexRiscvAxi4/" then
    if instPath.contains "/rbmux/" || instPath.contains "undft_qa_reg" then .sramWrappers
    else .vexCore
  else if instPath.startsWith "axi_axil_adapter/" ||
          instPath.startsWith "axi_axil_adapter_1/" ||
          instPath.startsWith "axi_crossbar/" then .axiFabric
  else if instPath.startsWith "Ram_1w_1rs" || instPath.startsWith "fdre_cosim" then .sramWrappers
  else .csrPeriphs

/-- Check whether `instPath` belongs to one of the `8` sync-only `axi_crossbar` arbiter submodules.
-/
def isAxiCrossbarSyncOnlyArbiterInst (instPath : String) : Bool :=
  axiCrossbarSyncOnlyArbiters.any fun (pfx, _) => instPath.startsWith pfx

/-- Expected async reset class (`"none"`, `"async_clear"`, or `"async_set"`) for any `cram_axi`
flop instance path — encodes the exact `qBaochip1xSiliconWrap` `asyncRst` overlay law! -/
def expectedFlopAsyncResetClass (instPath : String) : String :=
  if asyncSetFlopPaths.contains instPath then
    "async_set"
  else if instPath == fdreCosimAsyncClearPath then
    "async_clear"
  else if instPath.startsWith "axi_axil_adapter/" || instPath.startsWith "axi_axil_adapter_1/" then
    "async_clear"
  else if instPath.startsWith "axi_crossbar/" then
    if isAxiCrossbarSyncOnlyArbiterInst instPath then "none" else "async_clear"
  else
    "none"

/-! ## 5. Live Silicon Cross-Verification Against `elabFullCramAxi11548` -/

/-- Machine-checked verification report comparing `WholeChipWiringSpec` tables against the live
elaborated `11,548`-FF `cram_axi` netlist. -/
structure WiringSpecVerification where
  sramMacrosMatched : Nat
  sramMismatches : List String
  piBitsChecked : Nat
  piMismatches : List String
  poBitsChecked : Nat
  poMismatches : List String
  poShardCount : Nat
  poShardUncovered : Nat
  flopsChecked : Nat
  asyncClearVerified : Nat
  asyncSetVerified : Nat
  syncOrNoneVerified : Nat
  resetRuleMismatches : List String
  vexPortsVerified : Nat
  vexBitsVerified : Nat
  dftSharedNotes : List String
  rbifRemapNotes : List String
  allPassed : Bool
  deriving Repr, Inhabited

def wiringSpecVerificationToJson (v : WiringSpecVerification) : Json :=
  Json.mkObj
    [ ("all_passed", Json.bool v.allPassed)
    , ("sram_macros_matched", Json.num v.sramMacrosMatched)
    , ("sram_mismatches", Json.arr (v.sramMismatches.map Json.str).toArray)
    , ("pi_bits_checked", Json.num v.piBitsChecked)
    , ("pi_mismatches", Json.arr (v.piMismatches.map Json.str).toArray)
    , ("po_bits_checked", Json.num v.poBitsChecked)
    , ("po_mismatches", Json.arr (v.poMismatches.map Json.str).toArray)
    , ("po_shard_count", Json.num v.poShardCount)
    , ("po_shard_uncovered", Json.num v.poShardUncovered)
    , ("flops_checked", Json.num v.flopsChecked)
    , ("async_clear_verified", Json.num v.asyncClearVerified)
    , ("async_set_verified", Json.num v.asyncSetVerified)
    , ("sync_or_none_verified", Json.num v.syncOrNoneVerified)
    , ("reset_rule_mismatches", Json.arr (v.resetRuleMismatches.map Json.str).toArray)
    , ("vex_ports_verified", Json.num v.vexPortsVerified)
    , ("vex_bits_verified", Json.num v.vexBitsVerified)
    , ("dft_shared_notes", Json.arr (v.dftSharedNotes.map Json.str).toArray)
    , ("rbif_remap_notes", Json.arr (v.rbifRemapNotes.map Json.str).toArray) ]

/-- Live cross-check verifying EVERY table in `WholeChipWiringSpec` (`18` SRAM macros, `4,358` PIs,
`3,166` POs + `16` PO shards with `0` uncovered bits, all `11,548` flops' subsystem & async-reset
overlay predictions, and `cram_axi → VexRiscvAxi4` wiring) directly against `(ctx, elabRes)`. -/
def verifyWiringSpecAgainstSilicon (ctx : SiliconDesignCtx) (e : FullCramAxiElab) :
    IO WiringSpecVerification := do
  -- 1. Verify all 18 cut SRAM macro paths & cell types 1-to-1
  let mut actualSram : Std.HashMap String String := {}
  for (instNm, cellTp) in e.cutSramMacroNames do
    actualSram := actualSram.insert instNm cellTp
  let mut sramOk : Nat := 0
  let mut sramErrs : Array String := #[]
  for row in cutSramMacroTable do
    match actualSram.get? row.hierInstPath with
    | some ct =>
      if ct == row.macroCell then sramOk := sramOk + 1
      else
        sramErrs := sramErrs.push
          s!"SRAM `{row.hierInstPath}` cell mismatch: actual={ct} vs spec={row.macroCell}"
    | none =>
      sramErrs :=
        sramErrs.push s!"SRAM `{row.hierInstPath}` missing from elaborated cutSramMacroNames"
  if e.cutSramMacroNames.size != cutSramMacroTable.length then
    sramErrs :=
      sramErrs.push (
        s!"SRAM count mismatch: actual={e.cutSramMacroNames.size} vs " ++
          s!"spec={cutSramMacroTable.length}")

  -- 2. Verify all 4,358 PI bits (`5` domain ticks + `4,353` raw PIs)
  let mut piCounts : Std.HashMap String Nat := {}
  piCounts := piCounts.insert "domain_ticks_5" e.domains.size
  for (pName, _) in e.piBitKeysMsb do
    let g := classifyCramAxiRawPiPort pName
    piCounts := piCounts.insert g (piCounts.getD g 0 + 1)
  let mut piErrs : Array String := #[]
  let mut specPiGroups : Std.HashSet String := {}
  for row in cramAxiPiPartition do
    specPiGroups := specPiGroups.insert row.groupId
    let got := piCounts.getD row.groupId 0
    if got != row.bitCount then
      piErrs :=
        piErrs.push s!"PI group `{row.groupId}` mismatch: actual={got} vs spec={row.bitCount}"
  for (g, cnt) in piCounts.toList do
    if !specPiGroups.contains g then
      piErrs := piErrs.push s!"unexpected PI group `{g}` ({cnt} bits)"

  -- 3. Verify all 3,166 PO bits & 16-shard `buildNamedPoShards` 100% coverage
  let mut poCounts : Std.HashMap String Nat := {}
  let poPortNames := e.poBitKeysMsb.map Prod.fst
  for pName in poPortNames do
    let g := classifyCramAxiPoPort pName
    poCounts := poCounts.insert g (poCounts.getD g 0 + 1)
  let mut poErrs : Array String := #[]
  let mut specPoGroups : Std.HashSet String := {}
  for row in cramAxiPoPartition do
    specPoGroups := specPoGroups.insert row.groupId
    let got := poCounts.getD row.groupId 0
    if got != row.bitCount then
      poErrs :=
        poErrs.push s!"PO group `{row.groupId}` mismatch: actual={got} vs spec={row.bitCount}"
  for (g, cnt) in poCounts.toList do
    if !specPoGroups.contains g then
      poErrs := poErrs.push s!"unexpected PO group `{g}` ({cnt} bits)"
  let (poShards,
    poUncovered) ← IO.ofExcept (buildNamedPoShards poPortNames cramAxiCanonicalPoShardGroups)

  -- 4. Verify EVERY ONE of the 11,548 flops against `expectedFlopAsyncResetClass` &
  -- `classifyFlopSubsystem`
  let mut nClear : Nat := 0
  let mut nSet : Nat := 0
  let mut nNone : Nat := 0
  let mut rstErrs : Array String := #[]
  let mut subCounts : Std.HashMap String Nat := {}
  for i in [0:e.nlRaw.flops.size] do
    let ef := e.nlRaw.flops[i]!
    let tf := e.report.flops[i]!
    let (origInst, _) := unwrapHarnessFlopInst tf.instName
    let sub := classifyFlopSubsystem origInst
    subCounts := subCounts.insert sub.label (subCounts.getD sub.label 0 + 1)
    let actualRst :=
      if ef.rst.kind == .async then "async_clear"
      else if ef.rst.setKind == .async then "async_set"
      else "none"
    let expRst := expectedFlopAsyncResetClass origInst
    if actualRst != expRst && rstErrs.size < 16 then
      rstErrs :=
        rstErrs.push
          s!"reset rule mismatch on `{origInst}`: actual={actualRst} vs expected={expRst}"
    if actualRst == "async_clear" then nClear := nClear + 1
    else if actualRst == "async_set" then nSet := nSet + 1
    else nNone := nNone + 1

  for (lbl, expCnt) in [("VexCore", 4625), ("AxiFabric", 1250), ("SramWrappers", 1249),
    ("CsrPeriphs", 4424)] do
    let got := subCounts.getD lbl 0
    if got != expCnt then
      rstErrs :=
        rstErrs.push s!"subsystem `{lbl}` flop count mismatch: actual={got} vs spec={expCnt}"

  -- 5. Cross-check `auditCramAxiToVexWiring`
  let vexWiring ← IO.ofExcept (auditCramAxiToVexWiring ctx.rawDesign)
  if vexWiring.totalPorts != 453 || vexWiring.totalBits != 4570 then
    rstErrs :=
      rstErrs.push (
        s!"VexRiscvAxi4 port/bit count mismatch: " ++
          s!"({vexWiring.totalPorts},{vexWiring.totalBits}) vs (453,4570)")

  let allPass :=
    sramOk == 18 && sramErrs.isEmpty &&
    e.nlTicks.piIds.size == 4358 && piErrs.isEmpty &&
    e.nlTicks.poSigs.size == 3166 && poErrs.isEmpty &&
    poShards.size == 16 && poUncovered.isEmpty &&
    e.nlRaw.flops.size == 11548 && nClear == 1210 && nSet == 3 && nNone == 10335 &&
    rstErrs.isEmpty

  return {
    sramMacrosMatched := sramOk
    sramMismatches := sramErrs.toList
    piBitsChecked := e.nlTicks.piIds.size
    piMismatches := piErrs.toList
    poBitsChecked := e.nlTicks.poSigs.size
    poMismatches := poErrs.toList
    poShardCount := poShards.size
    poShardUncovered := poUncovered.size
    flopsChecked := e.nlRaw.flops.size
    asyncClearVerified := nClear
    asyncSetVerified := nSet
    syncOrNoneVerified := nNone
    resetRuleMismatches := rstErrs.toList
    vexPortsVerified := vexWiring.totalPorts
    vexBitsVerified := vexWiring.totalBits
    dftSharedNotes := vexWiring.dftSharedFuncNotes.toList
    rbifRemapNotes := vexWiring.rbifRemapNotes.toList
    allPassed := allPass
  }

/-- End-to-end executable audit verifying:
1. All `WholeChipWiringSpec` tables against live `11,548`-FF `elabFullCramAxi11548` (`0`
mismatches),
2. 16-way parallel PO + FF Native CEC dispatch (`maxWorkers := 16`, `buildPoShard`,
`slicePairPoCoi`). -/
def runWiringSpecAudit : IO UInt32 := do
  IO.println "=== [1/2] Live Silicon Cross-Verification of WholeChipWiringSpec ==="
  let (ctx, e) ← elabFullCramAxi11548
  let v ← verifyWiringSpecAgainstSilicon ctx e
  IO.println (
    s!"[WIRING] SRAM macros matched: {v.sramMacrosMatched}/18 " ++
      s!"(mismatches={v.sramMismatches.length})")
  IO.println
    s!"[WIRING] PIs checked:         {v.piBitsChecked}/4358 (mismatches={v.piMismatches.length})"
  IO.println (
    s!"[WIRING] POs checked:         {v.poBitsChecked}/3166 " ++
      s!"(mismatches={v.poMismatches.length}, shards={v.poShardCount}, " ++
      s!"uncovered={v.poShardUncovered})")
  IO.println (
    s!"[WIRING] Flops checked:       {v.flopsChecked}/11548 " ++
      s!"(async_clear={v.asyncClearVerified}, async_set={v.asyncSetVerified}, " ++
      s!"sync/none={v.syncOrNoneVerified}, ruleMismatches={v.resetRuleMismatches.length})")
  IO.println s!"[WIRING] VexRiscvAxi4 ports:  {v.vexPortsVerified} ports / {v.vexBitsVerified} bits"
  for err in v.sramMismatches ++ v.piMismatches ++ v.poMismatches ++ v.resetRuleMismatches do
    IO.eprintln s!"  [ERR] {err}"

  IO.println "\n=== [2/2] 16-Way Parallel PO+FF CEC Smoke Test (`maxWorkers := 16`) ==="
  let smoke ← smokeTestParallelCec { maxWorkers := 16, verbose := true }
  IO.println (
    s!"[SMOKE16] {smoke.passedShards}/{smoke.totalShards} passed (maxJobs={smoke.maxJobs}, " ++
      s!"wall={smoke.totalWallMs}ms, sumShardWall={smoke.sumShardWallMs}ms)")

  let ok := v.allPassed && smoke.allPassed
  IO.println s!"\n=== WholeChipWiringSpec AUDIT VERDICT: {if ok then "PASS" else "FAIL"} ==="
  return if ok then 0 else 1

end LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipWiringSpec

end
