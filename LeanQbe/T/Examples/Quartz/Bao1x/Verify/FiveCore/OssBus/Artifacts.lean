/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Open-Source Baochip-1x BIO-Simulation Bus Provenance, Synthesis Pins & Bug Ledger
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts`)

Strictly Tier-0 (`Init`-only, `<= std3`) provenance ledger, Yosys `0.65` gate-level synthesis
pins, and transparent M1–M9 RTL bug / protocol-quirk catalog for the public open-source
VexRiscv ↔ BIO interconnect in `github.com/baochip/*`:

- **Path 1 (`baochip-1x` `oss-sim` `verilate/bao_common.py` + `bao_soc.py`, default
  `vex-sim --view bao_soc.py`):**
  `cram_axi.p_axi_*` → `pxbar` (`axil_crossbar` 2×15, M slots 2..10 = 9 BIO 4 KiB pages
  `0x5012_4000..0x5012_CFFF`) → `9 × axil_cdc` (`sys_clk → p_clk`, `clkmode = 2'b00`) →
  `9 × axi2ahb` (`deps/axi2ahb/*.v`, `p_clk`) → `9 × AHB2APB` (`deps/soc_oss/apb.py`, `p_clk`) →
  `bio_bdma.{apbs, apbs_imem[0..3], apbs_fifo[0..3]}`.
- **Path 2 (`baochip-1x` `oss-sim` `rtl/modules/amba/rtl/oss_ahb_*.sv` + `apb_mux`):**
  Open-source replacement for ARM CMSDK `cmsdk_ahb_to_apb` (`oss_ahb_to_apb.sv`, `56` FF) +
  `amba_components.sv` `apb_mux` (1→16, `apbper[4..12]` → `bio_bdma`) + `oss_ahb_to_ahb_sync.sv`
  (`83`/`91` FF).

No Verilog/SystemVerilog files are committed to this repository; live Tier-1 CEC targets locate
the Yosys-0.65-synthesized netlists via `BAOCHIP_OSS_BUS_NETLIST_DIR` and verify sizes and SHA-256
digests against the pins recorded here.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts

public section

/-! ## 1. Upstream Open-Source Repository & Toolchain Pins -/

/-- Pinned public upstream open-source repository / submodule commit. -/
structure OssRepoPin where
  repo      : String
  branch    : String
  commitSha : String
  role      : String
  deriving DecidableEq, Repr

/-- Environment variable pointing to the directory containing Yosys-synthesized `*_gl.v` files. -/
@[expose] def ossBusEnvDirVar : String := "BAOCHIP_OSS_BUS_NETLIST_DIR"

/-- Exact Yosys synthesizer version and SHA used to produce all pinned gate-level netlists. -/
@[expose] def yosysVersionPin : String :=
  "Yosys 0.65 (git sha1 b85cad634782fafac275e5f540c056bfacb2b5d2)"

/-- Target standard-cell library matching `LeanQbe.T.Examples.Cec.Netlist.Cells.genericCellLib`. -/
@[expose] def targetCellLibName : String := "Cec.Netlist.Cells.genericCellLib"

@[expose] def baochip1xOssSimPin : OssRepoPin :=
  { repo      := "https://github.com/baochip/baochip-1x.git"
  , branch    := "oss-sim"
  , commitSha := "40a7b05be7688a2217251cc82cfd505146ad7788"
  , role      := "Primary OSS SoC + BIO simulation RTL, Migen builders & oss_ahb_* bridges" }

@[expose] def verilogAxiSubmodPin : OssRepoPin :=
  { repo      := "https://github.com/buncram/verilog-axi.git"
  , branch    := "baochip-1x/deps/verilog-axi"
  , commitSha := "cef527cca80841c2da8fe111a186a557767aebd1"
  , role      := "Clean Alex Forencich axil_crossbar/axil_cdc/axil_register (no ECO #13)" }

@[expose] def migenSubmodPin : OssRepoPin :=
  { repo      := "https://github.com/buncram/migen.git"
  , branch    := "baochip-1x/deps/migen"
  , commitSha := "991c796f804e258baa7a57c8d1307b927d51851d"
  , role      := "Migen FHDL compiler emitting AHB2APB (deps/soc_oss/apb.py) & wrappers" }

@[expose] def litexSubmodPin : OssRepoPin :=
  { repo      := "https://github.com/buncram/litex.git"
  , branch    := "baochip-1x/deps/litex"
  , commitSha := "ed2b52efce707f8aef6f93379f692ecec87b4d8d"
  , role      := "LiteX AXILiteInterface and AHBInterface definitions" }

@[expose] def vexSimPin : OssRepoPin :=
  { repo      := "https://github.com/baochip/vex-sim.git"
  , branch    := "main"
  , commitSha := "8467185d88c6977ac13671538ccf8bf9906b3f70"
  , role      := "Verilator runner (default --view bao_soc.py, baochip-1x 97354124f)" }

@[expose] def bioSimPin : OssRepoPin :=
  { repo      := "https://github.com/baochip/bio-sim.git"
  , branch    := "main"
  , commitSha := "7e9c9615e1c900c7ddae1c4645a87078b217abc3"
  , role      := "Standalone BIO harness (C++ APB driver; identical rtl/axi2ahb/*.v)" }

/-- All six upstream public repositories / submodules audited in Phase 1. -/
@[expose] def allOssRepoPins : List OssRepoPin :=
  [ baochip1xOssSimPin
  , verilogAxiSubmodPin
  , migenSubmodPin
  , litexSubmodPin
  , vexSimPin
  , bioSimPin ]

/-! ## 2. Yosys `0.65` Synthesized Gate-Level Netlist Pins -/

/-- Cryptographic and structural pin for a Yosys-0.65-synthesized gate-level Verilog netlist. -/
structure OssSynthPin where
  fileName  : String
  topModule : String
  byteSize  : Nat
  sha256Hex : String
  flopCount : Nat
  clockDomains : List String
  deriving DecidableEq, Repr

@[expose] def ahb2ApbSynthPin : OssSynthPin :=
  { fileName     := "ahb2apb_bio_sfr_gl.v"
  , topModule    := "ahb2apb_bio_sfr"
  , byteSize     := 26849
  , sha256Hex    := "75820b0068552c47fee369f82f7eb27b85b1926d5d4e370a12bcf8d09ea9b01d"
  , flopCount    := 84
  , clockDomains := ["sys_clk"] }

@[expose] def axilCdcSynthPin : OssSynthPin :=
  { fileName     := "axil_cdc_gl.v"
  , topModule    := "axil_cdc"
  , byteSize     := 92914
  , sha256Hex    := "0410c03afd27166c8d5a746b92760a46c2d6c8860447f8db62134e28b592815c"
  , flopCount    := 322
  , clockDomains := ["s_clk", "m_clk"] }

@[expose] def axi2AhbSynthPin : OssSynthPin :=
  { fileName     := "axi2ahb_gl.v"
  , topModule    := "axi2ahb"
  , byteSize     := 1024594
  , sha256Hex    := "b89f1e828f72a01cccf0563b0b1505e9f03abf8521f1f2725ef3144b9ac64803"
  , flopCount    := 2428
  , clockDomains := ["clk"] }

@[expose] def ossBioChanSynthPin : OssSynthPin :=
  { fileName     := "oss_bio_chan_gl.v"
  , topModule    := "oss_bio_chan"
  , byteSize     := 1137643
  , sha256Hex    := "c0fee491a4112997dc8141145eb10e5cebf3301ee9328f674728fbd593ecf243"
  , flopCount    := 2607
  , clockDomains := ["sys_clk", "p_clk"] }

@[expose] def ossBioChanImem0SynthPin : OssSynthPin :=
  { fileName     := "oss_bio_chan_imem0_gl.v"
  , topModule    := "oss_bio_chan_imem0"
  , byteSize     := 1138210
  , sha256Hex    := "9b46f6cc1c3240fc7ec64a96d05b5c83aec3d082e1b6297e6f769c8b523e7385"
  , flopCount    := 2607
  , clockDomains := ["sys_clk", "p_clk"] }

@[expose] def ossBioChanImem1SynthPin : OssSynthPin :=
  { fileName     := "oss_bio_chan_imem1_gl.v"
  , topModule    := "oss_bio_chan_imem1"
  , byteSize     := 1136885
  , sha256Hex    := "2f1d43e1719f47ade35b4f16e3c7607577fcf75a5ee7631217ddbcb07be3499c"
  , flopCount    := 2607
  , clockDomains := ["sys_clk", "p_clk"] }

@[expose] def ossBioChanImem2SynthPin : OssSynthPin :=
  { fileName     := "oss_bio_chan_imem2_gl.v"
  , topModule    := "oss_bio_chan_imem2"
  , byteSize     := 1137342
  , sha256Hex    := "af6ee65eb1251070f641da22c7f0596c23825eb8dc52cc96a41f4f3731fe7183"
  , flopCount    := 2607
  , clockDomains := ["sys_clk", "p_clk"] }

@[expose] def ossBioChanImem3SynthPin : OssSynthPin :=
  { fileName     := "oss_bio_chan_imem3_gl.v"
  , topModule    := "oss_bio_chan_imem3"
  , byteSize     := 1136909
  , sha256Hex    := "6243806acd0b58468d5e84c9aa3e9800a924481d7633a5e210bd1478bc8fa034"
  , flopCount    := 2607
  , clockDomains := ["sys_clk", "p_clk"] }

@[expose] def ossBioChanFifo0SynthPin : OssSynthPin :=
  { fileName     := "oss_bio_chan_fifo0_gl.v"
  , topModule    := "oss_bio_chan_fifo0"
  , byteSize     := 1136971
  , sha256Hex    := "f4ae2701f2972b25d5aa6cd44287383a0ed996b8000ced7597e33ab2af66fb00"
  , flopCount    := 2607
  , clockDomains := ["sys_clk", "p_clk"] }

@[expose] def ossBioChanFifo1SynthPin : OssSynthPin :=
  { fileName     := "oss_bio_chan_fifo1_gl.v"
  , topModule    := "oss_bio_chan_fifo1"
  , byteSize     := 1136461
  , sha256Hex    := "8b8c8c107d7812f6632b6f44df90578d2672da0a34ccbc89cbbefb52357a2995"
  , flopCount    := 2607
  , clockDomains := ["sys_clk", "p_clk"] }

@[expose] def ossBioChanFifo2SynthPin : OssSynthPin :=
  { fileName     := "oss_bio_chan_fifo2_gl.v"
  , topModule    := "oss_bio_chan_fifo2"
  , byteSize     := 1136834
  , sha256Hex    := "4cca2823d37f25b8afca9cef20c7fea0fa443f6053f6b3b6ec04d2861f071906"
  , flopCount    := 2607
  , clockDomains := ["sys_clk", "p_clk"] }

@[expose] def ossBioChanFifo3SynthPin : OssSynthPin :=
  { fileName     := "oss_bio_chan_fifo3_gl.v"
  , topModule    := "oss_bio_chan_fifo3"
  , byteSize     := 1136079
  , sha256Hex    := "5492af93a0233818927d53a2512c59fd37d640a98be795a170449a2d509c4ebc"
  , flopCount    := 2607
  , clockDomains := ["sys_clk", "p_clk"] }

@[expose] def ossPxbar1x9BioSynthPin : OssSynthPin :=
  { fileName     := "oss_pxbar_1x9_bio_gl.v"
  , topModule    := "oss_pxbar_1x9_bio"
  , byteSize     := 1253443
  , sha256Hex    := "62e21dc442d26aed3040b09006a38a4ba79cc46800ebcce3671524741fd6a5fb"
  , flopCount    := 2158
  , clockDomains := ["sys_clk"] }

@[expose] def ossPxbar2x9BioSynthPin : OssSynthPin :=
  { fileName     := "oss_pxbar_2x9_bio_gl.v"
  , topModule    := "oss_pxbar_2x9_bio"
  , byteSize     := 2533731
  , sha256Hex    := "60ff3646ae4e2e556b8870231c00e6a58d1b6117bb7aa03f7e23680338efbfda"
  , flopCount    := 3416
  , clockDomains := ["sys_clk"] }

@[expose] def ossPxbar2x15FullSynthPin : OssSynthPin :=
  { fileName     := "oss_pxbar_2x15_full_gl.v"
  , topModule    := "oss_pxbar_2x15_full"
  , byteSize     := 3766090
  , sha256Hex    := "e95e7f62b5af816cac1bb06ca598ab36dd8c996abd77a394057f8d70d28552a7"
  , flopCount    := 4892
  , clockDomains := ["sys_clk"] }

@[expose] def ossBioBus1x9SynthPin : OssSynthPin :=
  { fileName     := "oss_bio_bus_1x9_gl.v"
  , topModule    := "oss_bio_bus_1x9"
  , byteSize     := 12039684
  , sha256Hex    := "da779017418eab01acba031fa29dba02dc90d91062de2de2fe05f4075add4ab3"
  , flopCount    := 25397
  , clockDomains := ["sys_clk", "p_clk"] }

@[expose] def ossAhbToApbSynthPin : OssSynthPin :=
  { fileName     := "oss_ahb_to_apb_gl.v"
  , topModule    := "oss_ahb_to_apb"
  , byteSize     := 15995
  , sha256Hex    := "bf407c6f0f7820090e5ee4fd69e894cadd455c18699d63c58bd65ca004e9f299"
  , flopCount    := 56
  , clockDomains := ["HCLK"] }

@[expose] def ossAhbToApbBioMuxSynthPin : OssSynthPin :=
  { fileName     := "oss_ahb_to_apb_bio_mux_gl.v"
  , topModule    := "oss_ahb_to_apb_bio_mux"
  , byteSize     := 79106
  , sha256Hex    := "7637330455e4032810899182dab0231a2fe06a507e392859539115e11ad8adda"
  , flopCount    := 56
  , clockDomains := ["HCLK"] }

@[expose] def ossAhbToAhbSyncB0SynthPin : OssSynthPin :=
  { fileName     := "oss_ahb_to_ahb_sync_b0_gl.v"
  , topModule    := "oss_ahb_to_ahb_sync"
  , byteSize     := 24930
  , sha256Hex    := "1c005de44a78f82e48fe4dd600fd0eda99455e92158b59259a65b75b886e4dbe"
  , flopCount    := 83
  , clockDomains := ["HCLK"] }

@[expose] def ossAhbToAhbSyncB1SynthPin : OssSynthPin :=
  { fileName     := "oss_ahb_to_ahb_sync_b1_gl.v"
  , topModule    := "oss_ahb_to_ahb_sync"
  , byteSize     := 28407
  , sha256Hex    := "e71ef307a44269025140b2a584d72f52253061aeeea443a2d8b2b8e0b3e94022"
  , flopCount    := 91
  , clockDomains := ["HCLK"] }

/-- Complete list of all 20 Yosys-0.65-synthesized OSS BIO bus gate-level netlist pins
(19 individual/subsystem netlists across all 9 BIO ports + 20th flat `25,397`-FF `1×9` bus). -/
@[expose] def allOssSynthPins : List OssSynthPin :=
  [ ahb2ApbSynthPin
  , axilCdcSynthPin
  , axi2AhbSynthPin
  , ossBioChanSynthPin
  , ossBioChanImem0SynthPin
  , ossBioChanImem1SynthPin
  , ossBioChanImem2SynthPin
  , ossBioChanImem3SynthPin
  , ossBioChanFifo0SynthPin
  , ossBioChanFifo1SynthPin
  , ossBioChanFifo2SynthPin
  , ossBioChanFifo3SynthPin
  , ossPxbar1x9BioSynthPin
  , ossPxbar2x9BioSynthPin
  , ossPxbar2x15FullSynthPin
  , ossBioBus1x9SynthPin
  , ossAhbToApbSynthPin
  , ossAhbToApbBioMuxSynthPin
  , ossAhbToAhbSyncB0SynthPin
  , ossAhbToAhbSyncB1SynthPin ]

/-- Look up a synthesized gate-level netlist pin by exact file name. -/
def lookupOssSynthPin (fileName : String) : Option OssSynthPin :=
  allOssSynthPins.find? (fun p => p.fileName == fileName)

/-! ## 3. Transparent M1–M9 RTL Bug, Protocol-Violation & Quirk Catalog -/

/-- Classification of an audited RTL discrepancy against AMBA specs and `AmbaBus.lean`. -/
inductive OssBusQuirkKind where
  | rtlBug
  | apbProtocolViolation
  | compositionalPrecondition
  | wiringQuirk
  | simConfigNote
  deriving DecidableEq, Repr

/-- Structured audit record for one open-source bus RTL discrepancy (`M1`..`M9`). -/
structure OssBusQuirk where
  code          : String
  location      : String
  kind          : OssBusQuirkKind
  summary       : String
  ambaBusImpact : String
  deriving DecidableEq, Repr

/-- Full structured M1–M9 audit catalog of Path 1 (`bao_soc.py`) open-source BIO-sim bus RTL. -/
@[expose] def allOssBusQuirks : List OssBusQuirk :=
  [ { code := "M1"
    , location := "deps/soc_oss/axil_ahb_adapter.py:142,164 + deps/soc_oss/apb.py:38-44,66,78"
    , kind := .rtlBug
    , summary :=
        "AWSIZE/ARSIZE driven with log2_int(32)=5 truncated to 2'b01 (16-bit); AHB2APB emits " ++
        "PSTRB=4'b0011 on every write AND read (Yosys hardwires pstrb[3:2]=TIE0)."
    , ambaBusImpact :=
        "Benign for bio_bdma + AmbaBus.lean: all 32 WDATA->HWDATA->PWDATA bits pass intact, " ++
        "ALEN=0 skips HADDR increment, and bio_bdma ignores PSTRB." }
  , { code := "M2"
    , location := "deps/axi2ahb/axi2ahb_wr_fifo.v:46"
    , kind := .rtlBug
    , summary :=
        "WSTRB input is declared but completely ignored; partial-strobe writes execute as full " ++
        "32-bit writes."
    , ambaBusImpact :=
        "Conservatively covered by AmbaBus.lean (NextPclkCtrlEnRel + CommitOpSem havoc " ++
        "w.strb != 0xF#4 and latch cfgTainted)." }
  , { code := "M3"
    , location := "deps/soc_oss/apb.py:86-96 (AHB2APB DATA-PHASE-READ)"
    , kind := .apbProtocolViolation
    , summary :=
        "DATA-PHASE-READ omits NextValue(apb.psel, 0) on return to ADDRESS-PHASE, emitting a " ++
        "spurious 1-cycle PSEL=1, PENABLE=0 phantom SETUP phase before IDLE (violates APB §2.1)."
    , ambaBusImpact :=
        "Benign for bio_bdma + AmbaBus.lean: bio_bdma gates all SFR/FIFO/IMEM actions on " ++
        "psel & penable; PENABLE=0 masks the phantom cycle." }
  , { code := "M4"
    , location := "deps/soc_oss/apb.py:109-115 (AHB2APB DATA-PHASE-WRITE2)"
    , kind := .apbProtocolViolation
    , summary :=
        "DATA-PHASE-WRITE2 ignores apb.pready and terminates unconditionally after 1 ACCESS " ++
        "cycle; ahb.resp drops to 0 before HREADY=1 so axi2ahb misses PSLVERR."
    , ambaBusImpact :=
        "Benign for bio_bdma + AmbaBus.lean: all 9 bio_bdma APB ports tie pready=1, pslverr=0." }
  , { code := "M5"
    , location := "deps/axi2ahb/axi2ahb_wr_fifo.v:121-131"
    , kind := .rtlBug
    , summary :=
        "1-entry resp_fifo.full (resp_full) is unconnected; a 2nd completing AHB write while " ++
        "BREADY=0 silently drops BVALID (permanent AXI deadlock in standalone axi2ahb)."
    , ambaBusImpact :=
        "Provably unreachable in bao_soc.py: upstream axil_cdc_wr is strictly 1-outstanding " ++
        "and holds m_axil_bready=1 until BVALID is consumed." }
  , { code := "M6"
    , location := "deps/axi2ahb/axi2ahb_cmd.v:143 + wr_fifo.v:82 + rd_fifo.v:73,96"
    , kind := .rtlBug
    , summary :=
        "cmd_fifo pops on ahb_finish (AHB address phase) before wr_fifo/rd_fifo sample " ++
        "cmd_err/cmd_id on ahb_last (AHB data phase), dropping or misattributing alignment errors."
    , ambaBusImpact :=
        "Benign for AmbaBus.lean: aligned 32-bit accesses have cmd_err=0 and AID=0; unaligned " ++
        "accesses havoc to True in AmbaBus.lean." }
  , { code := "M7"
    , location := "AmbaBus.lean:548,608 (pclkCtrlEn) vs independent WR/RD paths"
    , kind := .compositionalPrecondition
    , summary :=
        "pxbar, axil_cdc, and axi2ahb do not serialize an AR read behind an in-flight AW+W " ++
        "write; an unfenced AXI master could read stale SFR_CTRL before BVALID."
    , ambaBusImpact :=
        "Sound for Baochip-1x with ZERO change to AmbaBus.lean: VexRiscv DbusAxi.haltWhen " ++
        "stalls AR while pendingWrites!=0, adapter0 waits for p_axi_bvalid, and oss_bio_chan " ++
        "asserts BVALID strictly after APB ACCESS updates bio_bdma.sfr_ctrl." }
  , { code := "M8"
    , location := "deps/verilog-axi/rtl/axil_crossbar.v:165-167,217-218 vs axil_crossbar.py:245"
    , kind := .wiringQuirk
    , summary :=
        "axil_crossbar.v omits forwarding M_*_REG_TYPE to wr/rd sub-instances, leaving master " ++
        "B/R channels bypassed (M_B_REG_TYPE=0, M_R_REG_TYPE=0) instead of 1/2."
    , ambaBusImpact :=
        "Harmless functionally (lower latency); critical so Quartz Pxbar matches netlist 1:1." }
  , { code := "M9"
    , location := "verilate/bao_soc.py:368-370,523-537 + apb.py:45,58-59"
    , kind := .simConfigNote
    , summary :=
        "Verilator realistic=True runs f_aclk=800MHz, f_pclk=100MHz (8x>=3x, A1 holds); xsim " ++
        "runs 100/100MHz (violates A1). AHB2APB masks addr[31:24] (safe behind pxbar) and " ++
        "leaves ahb.sel=0 (APBACTIVE unused by bio_bdma)."
    , ambaBusImpact :=
        "Satisfies A1 ClockOK in Verilator default mode and under AmbaBus.lean's A1 assumption." } ]

/-- Concise human-readable `(code, description)` ledger of all 9 audited OSS bus quirks. -/
@[expose] def canonicalOssBusQuirks : List (String × String) :=
  [ ("M1 AWSIZE/PSTRB bug",    "log2_int(32)=5 -> 2'b01; PSTRB=0011 on wr/rd (pstrb[3:2]=TIE0)")
  , ("M2 WSTRB dropped",       "axi2ahb_wr_fifo ignores WSTRB; AmbaBus havocs strb != 0xF")
  , ("M3 Read phantom PSEL",   "apb.py DATA-PHASE-READ forgets psel<=0; PENABLE=0 masks in BIO")
  , ("M4 Write ignores PREADY","apb.py DATA-PHASE-WRITE2 ignores pready; BIO ties pready=1")
  , ("M5 resp_full ignored",   "axi2ahb_wr_fifo resp_full unconnected; unreachable w/ axil_cdc")
  , ("M6 Early cmd_fifo pop",  "cmd_fifo pops in addr phase before data-phase err/id sample")
  , ("M7 WR/RD SFR_CTRL fence","Relies on cram_axi DbusAxi.haltWhen + adapter0 BVALID wait")
  , ("M8 pxbar M_*_REG_TYPE",  "axil_crossbar.v omits M_*_REG_TYPE pass-down (M_B=0, M_R=0)")
  , ("M9 Sim clock & ahb.sel", "Verilator 800/100MHz OK (xsim 100/100MHz violates A1)") ]

/-! ## 4. Kernel-Checked Pin & Catalog Invariants (`<= std3`) -/

theorem allOssRepoPins_count : allOssRepoPins.length = 6 := rfl

theorem allOssSynthPins_count : allOssSynthPins.length = 20 := rfl

theorem allOssBusQuirks_count : allOssBusQuirks.length = 9 := rfl

theorem canonicalOssBusQuirks_count : canonicalOssBusQuirks.length = 9 := rfl

theorem allOssSynthPins_sha256_len64 :
    allOssSynthPins.all (fun p => p.sha256Hex.length == 64 && p.byteSize > 0 && p.flopCount > 0) =
      true := by
  decide

theorem allOssRepoPins_sha_len40 :
    allOssRepoPins.all (fun p => p.commitSha.length == 40) = true := by
  decide

end

/-! ## 5. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts.allOssSynthPins_sha256_len64'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms allOssSynthPins_sha256_len64

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts.canonicalOssBusQuirks_count'
does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms canonicalOssBusQuirks_count

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
