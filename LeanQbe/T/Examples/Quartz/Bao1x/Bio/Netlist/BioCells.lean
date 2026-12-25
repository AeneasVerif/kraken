/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.StdCells51
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.StdCellsSeq

/-!
# Baochip-1x BIO Subsystem Standard-Cell & Composite-Wrapper Library (`BioCells`)

Complete Tier-0 (`<= std3`) standard-cell library covering all **`130`** leaf cell types in
`bio-labeled-redacted.v` (`69,665` leaf instances across `bio_bdma`, `971` modules in file):

- **`92` combinational cells** (`bioCombEntries`): `86` reused verbatim from `StdCells51`
  (all except unused `CKBD`) plus `6` BIO-only cells (`INR4D`, `MUX2ND`, `MUX3D`, `MUX4D`,
  `ND3OPTD`, `XNR3D`) across `4` new Boolean equations (`eq52` .. `eq55`) and `2` aliases.
- **`24` one-bit sequential / ICG / latch primitives** (`bioSeqPrimEntries`): `22` single-bit
  flip-flops (`17` reused from `StdCellsSeq` + `7` BIO-only variants including new dual-output
  async-set `arch13_SDFSND`), `1` integrated clock gate (`CKLNQD`), and `1` active-low DFT
  lockup latch (`LNQD`), plus internal wrapper target `SDFSNQD` (`arch09_SDFSNQOPPSBD`).
- **`12` composite sequential wrappers** (`bioCompositeWrapperModules`, pure-Lean `NetlistModule`
  ASTs with zero checked-in `.v` files): `4` synchronous clear/set `SDFK*` scan flops and `8`
  multi-bit daisy-chained scan banks (`MB2/4SRLSDFQD`, `MB2/4SRLSDFKCNQD`, `MB2/4SRLSDFCNQD`
  with silicon-canonical `D-MB-CDN` async clear, and BIO-new `MB2/4SRLSDFSNQD` with async set).
  Provably disjoint from `bioCellLib` and structurally inlined by `Hier.flattenDesign`.
- **`2` hard-macro / blackbox cut specs** (`bioBlackboxEntries`): `bioram1kx32` (`1024 x 32`
  single-port instruction RAM macro, `4` instances) and `CM7AAB_DW_640` (redacted AXI-to-AHB
  bridge blackbox `peri_axi2ahb`, `1` instance, `108` ports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells

open LeanQbe.T.Examples.Cec.Netlist
open StdCells51
open StdCellsSeq

public section

/-! ## 1. BIO-New Combinational Equations (`eq52` .. `eq55`) & `92`-Cell Combinational Table -/

/-- Eq 52 (`INR4D`): `ZN = ~(~A1 | B1 | B2 | B3)` -/
@[expose] def eq52_INR4D : CellKind :=
  .comb
    { inputs := ["A1", "B1", "B2", "B3"]
    , outputs := [("ZN",
        .not (.or (.or (.or (.not (.pin "A1")) (.pin "B1")) (.pin "B2")) (.pin "B3")))] }

/-- Eq 53 (`MUX3D`): `Z = S1 ? I2 : (S0 ? I1 : I0)` -/
@[expose] def eq53_MUX3D : CellKind :=
  .comb
    { inputs := ["I0", "I1", "I2", "S0", "S1"]
    , outputs := [("Z",
        .ite (.pin "S1") (.pin "I2") (.ite (.pin "S0") (.pin "I1") (.pin "I0")))] }

/-- Eq 54 (`MUX4D`): `Z = S1 ? (S0 ? I3 : I2) : (S0 ? I1 : I0)` -/
@[expose] def eq54_MUX4D : CellKind :=
  .comb
    { inputs := ["I0", "I1", "I2", "I3", "S0", "S1"]
    , outputs := [("Z",
        .ite (.pin "S1")
          (.ite (.pin "S0") (.pin "I3") (.pin "I2"))
          (.ite (.pin "S0") (.pin "I1") (.pin "I0")))] }

/-- Eq 55 (`XNR3D`): `ZN = ~(A1 ^ A2 ^ A3)` -/
@[expose] def eq55_XNR3D : CellKind :=
  .comb
    { inputs := ["A1", "A2", "A3"]
    , outputs := [("ZN", .not (.xor (.xor (.pin "A1") (.pin "A2")) (.pin "A3")))] }

/-- The `6` combinational standard cells appearing in BIO beyond `StdCells51`. -/
@[expose] def bioExtraCombEntries : List (String × CellKind) :=
  [ ("INR4D", eq52_INR4D)
  , ("MUX2ND", eq28_MUX2NOPTD)
  , ("MUX3D", eq53_MUX3D)
  , ("MUX4D", eq54_MUX4D)
  , ("ND3OPTD", eq30_ND3)
  , ("XNR3D", eq55_XNR3D)
  ]

/-- The `86` combinational standard cells shared between `StdCells51` and BIO
(all `87` `StdCells51` entries except `CKBD`, which does not appear in BIO). -/
@[expose] def bioSharedCombEntries : List (String × CellKind) :=
  stdCells51Entries.filter (fun e => e.1 != "CKBD")

/-- Complete `92`-entry combinational standard-cell table for `bio-labeled-redacted.v`. -/
@[expose] def bioCombEntries : List (String × CellKind) :=
  bioSharedCombEntries ++ bioExtraCombEntries

/-! ## 2. One-Bit Sequential / ICG / Latch Primitives (`24` BIO-Used + `SDFSNQD` Helper) -/

/-- Archetype 13 (`SDFSND`): posedge scan D flip-flop with active-low async set `SDN`,
dual `Q` + `QN` outputs. -/
@[expose] def arch13_SDFSND : CellKind :=
  .dff
    { clkPin := "CP"
    , clkPol := .posedge
    , lanes :=
        [{ dPin := "D", qPin := "Q", qnPin := some "QN"
         , rst := {}, preset := sdnAsyncSet, scan := some {} }] }

/-- All `11` distinct one-bit sequential / ICG / latch `CellKind` archetypes used in BIO. -/
@[expose] def bioSeqArchetypes : List CellKind :=
  [ arch01_DFQD
  , arch02_SDFQD
  , arch03_SDFD
  , arch04_SDFQND
  , arch06_SDFCNQD
  , arch07_SDFSYNCND
  , arch08_SDFCNQNOPTQD
  , arch09_SDFSNQOPPSBD
  , arch13_SDFSND
  , arch10_CKLNQD
  , arch12_LNQD
  ]

/-- The `24` one-bit sequential (`22` DFF + `1` `CKLNQD` ICG + `1` `LNQD` lockup latch)
primitives instantiated directly as leaf cells in `bio-labeled-redacted.v`. -/
@[expose] def bioSeqPrimEntries : List (String × CellKind) :=
  [ ("DFQD", arch01_DFQD)
  , ("SDFQD", arch02_SDFQD)
  , ("SDFQOPPSAD", arch02_SDFQD)
  , ("SDFQOPPSBD", arch02_SDFQD)
  , ("SDFQOPTBAD", arch02_SDFQD)
  , ("SDFQOPTBD", arch02_SDFQD)
  , ("SDFQOPTQD", arch02_SDFQD)
  , ("SDFSYNQD", arch02_SDFQD)
  , ("SDFD", arch03_SDFD)
  , ("SDFQND", arch04_SDFQND)
  , ("SDFQNOPTBAD", arch04_SDFQND)
  , ("SDFQNOPTQD", arch04_SDFQND)
  , ("SDFSYNQND", arch04_SDFQND)
  , ("SDFCNQD", arch06_SDFCNQD)
  , ("SDFCNQOPPSBD", arch06_SDFCNQD)
  , ("SDFSYNCNQD", arch06_SDFCNQD)
  , ("SDFSYNCND", arch07_SDFSYNCND)
  , ("SDFCND", arch07_SDFSYNCND)
  , ("SDFCNOPTBD", arch07_SDFSYNCND)
  , ("SDFCNQNOPTBAD", arch08_SDFCNQNOPTQD)
  , ("SDFSNQOPPSBD", arch09_SDFSNQOPPSBD)
  , ("SDFSND", arch13_SDFSND)
  , ("CKLNQD", arch10_CKLNQD)
  , ("LNQD", arch12_LNQD)
  ]

/-- Internal one-bit primitive `SDFSNQD` instantiated inside the `MB2SRLSDFSNQD` and
`MB4SRLSDFSNQD` composite wrappers (not directly instantiated in `bio-labeled-redacted.v`). -/
@[expose] def bioHelperSeqPrimEntries : List (String × CellKind) :=
  [ ("SDFSNQD", arch09_SDFSNQOPPSBD) ]

/-! ## 3. BIO Hard-Macro & Blackbox Cut Specifications (`bioram1kx32`, `CM7AAB_DW_640`) -/

/-- `bioram1kx32`: `1024 x 32`-bit single-port instruction-RAM hard macro (`4` instances in
`bio_bdma`, one per PicoRV32 core under `mach_{0..3}__imem/gen_RAM_SP_1024_32_m`). -/
@[expose] def bb_bioram1kx32 : CellKind :=
  .blackbox
    { ports :=
        [ { name := "q", dir := .output, width := 32 }
        , { name := "clk", dir := .input, width := 1 }
        , { name := "cen", dir := .input, width := 1 }
        , { name := "wen", dir := .input, width := 32 }
        , { name := "a", dir := .input, width := 10 }
        , { name := "d", dir := .input, width := 32 }
        , { name := "ema", dir := .input, width := 3 }
        , { name := "emaw", dir := .input, width := 2 }
        , { name := "emas", dir := .input, width := 1 }
        , { name := "gwen", dir := .input, width := 1 }
        , { name := "ret1n", dir := .input, width := 1 }
        , { name := "wabl", dir := .input, width := 1 }
        , { name := "wablm", dir := .input, width := 2 }
        , { name := "rawl", dir := .input, width := 1 }
        , { name := "rawlm", dir := .input, width := 2 }
        ] }

/-- `CM7AAB_DW_640`: redacted third-party AXI-to-AHB bridge blackbox (`1` instance,
`peri_axi2ahb`, `108` ports: `310` input bits and `221` output bits, matching both
`bio-labeled-redacted.v` and `oss_replacements.v`). -/
@[expose] def bb_cm7aab_dw_640 : CellKind :=
  .blackbox
    { ports :=
        [ { name := "CLK", dir := .input, width := 1 }
        , { name := "nSYSRESET", dir := .input, width := 1 }
        , { name := "AWADDR", dir := .input, width := 32 }
        , { name := "AWBURST", dir := .input, width := 2 }
        , { name := "AWID", dir := .input, width := 16 }
        , { name := "AWLEN", dir := .input, width := 8 }
        , { name := "AWSIZE", dir := .input, width := 2 }
        , { name := "AWLOCK", dir := .input, width := 1 }
        , { name := "AWPROT", dir := .input, width := 3 }
        , { name := "AWCACHE", dir := .input, width := 4 }
        , { name := "AWUSER", dir := .input, width := 16 }
        , { name := "AWSPARSE", dir := .input, width := 1 }
        , { name := "AWVALID", dir := .input, width := 1 }
        , { name := "AWREADY", dir := .output, width := 1 }
        , { name := "ARADDR", dir := .input, width := 32 }
        , { name := "ARBURST", dir := .input, width := 2 }
        , { name := "ARCACHE", dir := .input, width := 4 }
        , { name := "ARID", dir := .input, width := 16 }
        , { name := "ARLEN", dir := .input, width := 8 }
        , { name := "ARLOCK", dir := .input, width := 1 }
        , { name := "ARPROT", dir := .input, width := 3 }
        , { name := "ARREADY", dir := .output, width := 1 }
        , { name := "ARSIZE", dir := .input, width := 2 }
        , { name := "ARUSER", dir := .input, width := 16 }
        , { name := "ARVALID", dir := .input, width := 1 }
        , { name := "WLAST", dir := .input, width := 1 }
        , { name := "WSTRB", dir := .input, width := 4 }
        , { name := "WDATA", dir := .input, width := 32 }
        , { name := "WUSER", dir := .input, width := 16 }
        , { name := "WVALID", dir := .input, width := 1 }
        , { name := "WREADY", dir := .output, width := 1 }
        , { name := "RREADY", dir := .input, width := 1 }
        , { name := "RVALID", dir := .output, width := 1 }
        , { name := "RID", dir := .output, width := 16 }
        , { name := "RLAST", dir := .output, width := 1 }
        , { name := "RDATA", dir := .output, width := 32 }
        , { name := "RUSER", dir := .output, width := 16 }
        , { name := "RRESP", dir := .output, width := 2 }
        , { name := "BREADY", dir := .input, width := 1 }
        , { name := "BVALID", dir := .output, width := 1 }
        , { name := "BID", dir := .output, width := 16 }
        , { name := "BRESP", dir := .output, width := 2 }
        , { name := "HTRANS", dir := .output, width := 2 }
        , { name := "HBURST", dir := .output, width := 3 }
        , { name := "HADDR", dir := .output, width := 32 }
        , { name := "HWRITE", dir := .output, width := 1 }
        , { name := "HSIZE", dir := .output, width := 3 }
        , { name := "HWDATA", dir := .output, width := 32 }
        , { name := "HPROT", dir := .output, width := 4 }
        , { name := "HMASTLOCK", dir := .output, width := 1 }
        , { name := "HREADY", dir := .input, width := 1 }
        , { name := "HRDATA", dir := .input, width := 32 }
        , { name := "HRESP", dir := .input, width := 1 }
        , { name := "EXREQ", dir := .output, width := 1 }
        , { name := "EXRESP", dir := .input, width := 1 }
        , { name := "HAUSER", dir := .output, width := 16 }
        , { name := "HWUSER", dir := .output, width := 16 }
        , { name := "HRUSER", dir := .input, width := 16 }
        , { name := "test_se", dir := .input, width := 1 }
        , { name := "test_si2", dir := .input, width := 1 }
        , { name := "test_si4", dir := .input, width := 1 }
        , { name := "test_si5", dir := .input, width := 1 }
        , { name := "test_si8", dir := .input, width := 1 }
        , { name := "test_si12", dir := .input, width := 1 }
        , { name := "test_si15", dir := .input, width := 1 }
        , { name := "test_si16", dir := .input, width := 1 }
        , { name := "test_si17", dir := .input, width := 1 }
        , { name := "test_si18", dir := .input, width := 1 }
        , { name := "test_si19", dir := .input, width := 1 }
        , { name := "test_si23", dir := .input, width := 1 }
        , { name := "test_si26", dir := .input, width := 1 }
        , { name := "test_si27", dir := .input, width := 1 }
        , { name := "test_si28", dir := .input, width := 1 }
        , { name := "test_si29", dir := .input, width := 1 }
        , { name := "test_si30", dir := .input, width := 1 }
        , { name := "test_si31", dir := .input, width := 1 }
        , { name := "test_si32", dir := .input, width := 1 }
        , { name := "test_si33", dir := .input, width := 1 }
        , { name := "test_si34", dir := .input, width := 1 }
        , { name := "test_si35", dir := .input, width := 1 }
        , { name := "test_si36", dir := .input, width := 1 }
        , { name := "test_si37", dir := .input, width := 1 }
        , { name := "test_si38", dir := .input, width := 1 }
        , { name := "test_so1", dir := .output, width := 1 }
        , { name := "test_so2", dir := .output, width := 1 }
        , { name := "test_so3", dir := .output, width := 1 }
        , { name := "test_so6", dir := .output, width := 1 }
        , { name := "test_so9", dir := .output, width := 1 }
        , { name := "test_so14", dir := .output, width := 1 }
        , { name := "test_so15", dir := .output, width := 1 }
        , { name := "test_so16", dir := .output, width := 1 }
        , { name := "test_so17", dir := .output, width := 1 }
        , { name := "test_so20", dir := .output, width := 1 }
        , { name := "test_so21", dir := .output, width := 1 }
        , { name := "test_so24", dir := .output, width := 1 }
        , { name := "test_so25", dir := .output, width := 1 }
        , { name := "test_so26", dir := .output, width := 1 }
        , { name := "test_so27", dir := .output, width := 1 }
        , { name := "test_so28", dir := .output, width := 1 }
        , { name := "test_so29", dir := .output, width := 1 }
        , { name := "test_so30", dir := .output, width := 1 }
        , { name := "test_so31", dir := .output, width := 1 }
        , { name := "test_so32", dir := .output, width := 1 }
        , { name := "clock_opt_cts_func1_ZCTSNET_0", dir := .input, width := 1 }
        , { name := "clock_opt_cts_func1_ZCTSNET_1", dir := .input, width := 1 }
        , { name := "clock_opt_cts_func1_ctosc_gls_5", dir := .input, width := 1 }
        , { name := "clock_opt_cts_func1_ctosc_gls_14", dir := .input, width := 1 }
        , { name := "clock_opt_cts_func1_ctosc_gls_62", dir := .input, width := 1 }
        ] }

/-- The `2` blackbox / hard-macro entries in `bio-labeled-redacted.v`. -/
@[expose] def bioBlackboxEntries : List (String × CellKind) :=
  [ ("bioram1kx32", bb_bioram1kx32)
  , ("CM7AAB_DW_640", bb_cm7aab_dw_640)
  ]

/-! ## 4. Pure-Lean Composite Sequential Wrappers (`12` BIO Composite Cell Modules) -/

@[expose] def mkIn (nm : String) : NetDecl := { dir := some .input, range := none, name := nm }
@[expose] def mkOut (nm : String) : NetDecl := { dir := some .output, range := none, name := nm }
@[expose] def mkWire (nm : String) : NetDecl := { dir := none, range := none, name := nm }
@[expose] def conn (p w : String) : PortConn := { port := p, expr := some (.ident w) }

/-- Structural wrapper for `SDFKCNQD`: `D_eff = SE ? SI : (D & CN)` at `posedge CP`. -/
@[expose] def wrap_SDFKCNQD : NetlistModule :=
  { name := "SDFKCNQD"
  , ports := ["SI", "D", "SE", "CP", "CN", "Q"]
  , decls := [mkIn "SI", mkIn "D", mkIn "SE", mkIn "CP", mkIn "CN", mkOut "Q", mkWire "dg"]
  , insts :=
      [ { cellType := "AN2D", instName := "g"
        , conns := [conn "A1" "D", conn "A2" "CN", conn "Z" "dg"] }
      , { cellType := "SDFQD", instName := "f"
        , conns := [conn "SI" "SI", conn "D" "dg", conn "SE" "SE", conn "CP" "CP", conn "Q" "Q"] }
      ] }

/-- Structural wrapper for `SDFKCND`: `D_eff = SE ? SI : (D & CN)` at `posedge CP`,
dual `Q`/`QN`. -/
@[expose] def wrap_SDFKCND : NetlistModule :=
  { name := "SDFKCND"
  , ports := ["SI", "D", "SE", "CP", "CN", "Q", "QN"]
  , decls :=
      [mkIn "SI", mkIn "D", mkIn "SE", mkIn "CP", mkIn "CN", mkOut "Q", mkOut "QN", mkWire "dg"]
  , insts :=
      [ { cellType := "AN2D", instName := "g"
        , conns := [conn "A1" "D", conn "A2" "CN", conn "Z" "dg"] }
      , { cellType := "SDFD", instName := "f"
        , conns :=
            [ conn "SI" "SI", conn "D" "dg", conn "SE" "SE", conn "CP" "CP"
            , conn "Q" "Q", conn "QN" "QN" ] }
      ] }

/-- Structural wrapper for `SDFKSNQD`: `D_eff = SE ? SI : (D | ~SN)` at `posedge CP`. -/
@[expose] def wrap_SDFKSNQD : NetlistModule :=
  { name := "SDFKSNQD"
  , ports := ["SI", "D", "SE", "CP", "SN", "Q"]
  , decls :=
      [ mkIn "SI", mkIn "D", mkIn "SE", mkIn "CP", mkIn "SN", mkOut "Q"
      , mkWire "snb", mkWire "dg" ]
  , insts :=
      [ { cellType := "INVD", instName := "i", conns := [conn "I" "SN", conn "ZN" "snb"] }
      , { cellType := "OR2D", instName := "g"
        , conns := [conn "A1" "D", conn "A2" "snb", conn "Z" "dg"] }
      , { cellType := "SDFQD", instName := "f"
        , conns := [conn "SI" "SI", conn "D" "dg", conn "SE" "SE", conn "CP" "CP", conn "Q" "Q"] }
      ] }

/-- Structural wrapper for `SDFKSND`: `D_eff = SE ? SI : (D | ~SN)` at `posedge CP`,
dual `Q`/`QN`. -/
@[expose] def wrap_SDFKSND : NetlistModule :=
  { name := "SDFKSND"
  , ports := ["SI", "D", "SE", "CP", "SN", "Q", "QN"]
  , decls :=
      [ mkIn "SI", mkIn "D", mkIn "SE", mkIn "CP", mkIn "SN", mkOut "Q", mkOut "QN"
      , mkWire "snb", mkWire "dg" ]
  , insts :=
      [ { cellType := "INVD", instName := "i", conns := [conn "I" "SN", conn "ZN" "snb"] }
      , { cellType := "OR2D", instName := "g"
        , conns := [conn "A1" "D", conn "A2" "snb", conn "Z" "dg"] }
      , { cellType := "SDFD", instName := "f"
        , conns :=
            [ conn "SI" "SI", conn "D" "dg", conn "SE" "SE", conn "CP" "CP"
            , conn "Q" "Q", conn "QN" "QN" ] }
      ] }

/-- Helper building a `2`-bit daisy-chained multi-bit scan bank (`SI -> u1.Q1 -> u2.Q2`). -/
@[expose] def mkMb2Wrapper (modName leafCell : String)
    (extraPin? : Option (String × String) := none) : NetlistModule :=
  let extraPorts := match extraPin? with | some (p, _) => [p] | none => []
  let extraDecls := extraPorts.map mkIn
  let extraConn := match extraPin? with | some (p, cp) => [conn cp p] | none => []
  { name := modName
  , ports := extraPorts ++ ["CP", "D1", "D2", "Q1", "Q2", "SE", "SI"]
  , decls :=
      extraDecls ++
        [mkIn "CP", mkIn "D1", mkIn "D2", mkOut "Q1", mkOut "Q2", mkIn "SE", mkIn "SI"]
  , insts :=
      [ { cellType := leafCell, instName := "u1"
        , conns :=
            [conn "SI" "SI", conn "D" "D1", conn "SE" "SE", conn "CP" "CP"] ++
              extraConn ++ [conn "Q" "Q1"] }
      , { cellType := leafCell, instName := "u2"
        , conns :=
            [conn "SI" "Q1", conn "D" "D2", conn "SE" "SE", conn "CP" "CP"] ++
              extraConn ++ [conn "Q" "Q2"] }
      ] }

/-- Helper building a `4`-bit daisy-chained multi-bit scan bank (`SI -> Q1 -> Q2 -> Q3 -> Q4`). -/
@[expose] def mkMb4Wrapper (modName leafCell : String)
    (extraPin? : Option (String × String) := none) : NetlistModule :=
  let extraPorts := match extraPin? with | some (p, _) => [p] | none => []
  let extraDecls := extraPorts.map mkIn
  let extraConn := match extraPin? with | some (p, cp) => [conn cp p] | none => []
  { name := modName
  , ports := extraPorts ++ ["CP", "D1", "D2", "D3", "D4", "Q1", "Q2", "Q3", "Q4", "SE", "SI"]
  , decls :=
      extraDecls ++
        [ mkIn "CP", mkIn "D1", mkIn "D2", mkIn "D3", mkIn "D4"
        , mkOut "Q1", mkOut "Q2", mkOut "Q3", mkOut "Q4", mkIn "SE", mkIn "SI" ]
  , insts :=
      [ { cellType := leafCell, instName := "u1"
        , conns :=
            [conn "SI" "SI", conn "D" "D1", conn "SE" "SE", conn "CP" "CP"] ++
              extraConn ++ [conn "Q" "Q1"] }
      , { cellType := leafCell, instName := "u2"
        , conns :=
            [conn "SI" "Q1", conn "D" "D2", conn "SE" "SE", conn "CP" "CP"] ++
              extraConn ++ [conn "Q" "Q2"] }
      , { cellType := leafCell, instName := "u3"
        , conns :=
            [conn "SI" "Q2", conn "D" "D3", conn "SE" "SE", conn "CP" "CP"] ++
              extraConn ++ [conn "Q" "Q3"] }
      , { cellType := leafCell, instName := "u4"
        , conns :=
            [conn "SI" "Q3", conn "D" "D4", conn "SE" "SE", conn "CP" "CP"] ++
              extraConn ++ [conn "Q" "Q4"] }
      ] }

/-- `MB2SRLSDFQD`: `2 x SDFQD`, no clear/set, scan chain `SI -> Q1 -> Q2`. -/
@[expose] def wrap_MB2SRLSDFQD : NetlistModule :=
  mkMb2Wrapper "MB2SRLSDFQD" "SDFQD"

/-- `MB4SRLSDFQD`: `4 x SDFQD`, no clear/set, scan chain `SI -> Q1 -> Q2 -> Q3 -> Q4`. -/
@[expose] def wrap_MB4SRLSDFQD : NetlistModule :=
  mkMb4Wrapper "MB4SRLSDFQD" "SDFQD"

/-- `MB2SRLSDFKCNQD`: `2 x SDFKCNQD`, sync active-low clear `CN`. -/
@[expose] def wrap_MB2SRLSDFKCNQD : NetlistModule :=
  mkMb2Wrapper "MB2SRLSDFKCNQD" "SDFKCNQD" (some ("CN", "CN"))

/-- `MB4SRLSDFKCNQD`: `4 x SDFKCNQD`, sync active-low clear `CN`. -/
@[expose] def wrap_MB4SRLSDFKCNQD : NetlistModule :=
  mkMb4Wrapper "MB4SRLSDFKCNQD" "SDFKCNQD" (some ("CN", "CN"))

/-- `MB2SRLSDFCNQD` (silicon-canonical `D-MB-CDN`): `2 x SDFCNQD`, ASYNC active-low clear `CDN`. -/
@[expose] def wrap_MB2SRLSDFCNQD : NetlistModule :=
  mkMb2Wrapper "MB2SRLSDFCNQD" "SDFCNQD" (some ("CDN", "CDN"))

/-- `MB4SRLSDFCNQD` (silicon-canonical `D-MB-CDN`): `4 x SDFCNQD`, ASYNC active-low clear `CDN`. -/
@[expose] def wrap_MB4SRLSDFCNQD : NetlistModule :=
  mkMb4Wrapper "MB4SRLSDFCNQD" "SDFCNQD" (some ("CDN", "CDN"))

/-- `MB2SRLSDFSNQD` (BIO-new): `2 x SDFSNQD`, ASYNC active-low set `SDN`. -/
@[expose] def wrap_MB2SRLSDFSNQD : NetlistModule :=
  mkMb2Wrapper "MB2SRLSDFSNQD" "SDFSNQD" (some ("SDN", "SDN"))

/-- `MB4SRLSDFSNQD` (BIO-new): `4 x SDFSNQD`, ASYNC active-low set `SDN`. -/
@[expose] def wrap_MB4SRLSDFSNQD : NetlistModule :=
  mkMb4Wrapper "MB4SRLSDFSNQD" "SDFSNQD" (some ("SDN", "SDN"))

/-- Negative-control vendor-`mbdff.v` variant of `MB2SRLSDFCNQD` (sync `SDFKCNQD` on `CDN`). -/
@[expose] def wrap_MB2SRLSDFCNQD_vendorSync : NetlistModule :=
  mkMb2Wrapper "MB2SRLSDFCNQD" "SDFKCNQD" (some ("CDN", "CN"))

/-- Negative-control vendor-`mbdff.v` variant of `MB4SRLSDFCNQD` (sync `SDFKCNQD` on `CDN`). -/
@[expose] def wrap_MB4SRLSDFCNQD_vendorSync : NetlistModule :=
  mkMb4Wrapper "MB4SRLSDFCNQD" "SDFKCNQD" (some ("CDN", "CN"))

/-- All `12` silicon-canonical BIO composite sequential wrapper modules (Design D2: inlined by
`Hier.flattenDesign` and excluded from `bioCellLib`). -/
@[expose] def bioCompositeWrapperModules : List NetlistModule :=
  [ wrap_SDFKCNQD
  , wrap_SDFKCND
  , wrap_SDFKSNQD
  , wrap_SDFKSND
  , wrap_MB2SRLSDFQD
  , wrap_MB4SRLSDFQD
  , wrap_MB2SRLSDFKCNQD
  , wrap_MB4SRLSDFKCNQD
  , wrap_MB2SRLSDFCNQD
  , wrap_MB4SRLSDFCNQD
  , wrap_MB2SRLSDFSNQD
  , wrap_MB4SRLSDFSNQD
  ]

/-- Names of all `12` BIO composite sequential wrapper modules. -/
@[expose] def bioCompositeWrapperNames : List String :=
  bioCompositeWrapperModules.map (·.name)

/-! ## 5. Combined `bioCellLib` & Complete `130`-Cell Inventory -/

/-- All `119` primitive + helper + blackbox entries in `bioCellLib` (`92` comb + `24` BIO-used
one-bit seq/ICG/latch + `1` wrapper-helper `SDFSNQD` + `2` blackboxes). -/
@[expose] def bioPrimitiveEntries : List (String × CellKind) :=
  bioCombEntries ++ bioSeqPrimEntries ++ bioHelperSeqPrimEntries ++ bioBlackboxEntries

/-- Fast `HashMap`-backed BIO `CellLib` (`O(1)` lookup for whole-subsystem lowering). -/
@[expose] def bioCellLib : CellLib :=
  CellLib.ofList bioPrimitiveEntries

/-- Pure `List`-backed BIO `CellLib` (kernel-reducible without `HashMap` opacity). -/
@[expose] def bioCellLibPure : CellLib :=
  ⟨fun name => (bioPrimitiveEntries.find? (fun e => e.1 == name)).map Prod.snd⟩

/-- Exact list of all `130` leaf cell type names appearing in `bio-labeled-redacted.v`
(`92` comb + `24` one-bit seq/ICG/latch + `12` composite wrappers + `2` blackboxes). -/
@[expose] def bioLeafCellNames : List String :=
  (bioCombEntries.map Prod.fst) ++
  (bioSeqPrimEntries.map Prod.fst) ++
  bioCompositeWrapperNames ++
  (bioBlackboxEntries.map Prod.fst)

/-- Classify any of the `130` raw BIO leaf cell types into its flip-flop bit width (`0` for
non-DFF cells, `1` for 1-bit DFFs and `SDFK*`, `2` for `MB2*`, `4` for `MB4*`). -/
@[expose] def bioRawCellFfBits (cellName : String) : Nat :=
  if cellName.startsWith "MB4" then 4
  else if cellName.startsWith "MB2" then 2
  else if cellName.startsWith "SDFK" then 1
  else
    match bioCellLibPure.lookup cellName with
    | some (.dff spec) => spec.lanes.length
    | _ => 0

/-- Return `true` iff `cellName` is a BIO integrated clock gate (`CKLNQD`). -/
@[expose] def bioRawCellIsIcg (cellName : String) : Bool :=
  match bioCellLibPure.lookup cellName with
  | some (.icg _) => true
  | _ => false

/-- Return `true` iff `cellName` is a BIO scan lockup latch (`LNQD`). -/
@[expose] def bioRawCellIsLatch (cellName : String) : Bool :=
  match bioCellLibPure.lookup cellName with
  | some (.latch _) => true
  | _ => false

/-- Return `true` iff `cellName` is a BIO hard-macro or redacted blackbox. -/
@[expose] def bioRawCellIsBlackbox (cellName : String) : Bool :=
  match bioCellLibPure.lookup cellName with
  | some (.blackbox _) => true
  | _ => false

/-- Return `true` iff `cellName` is one of the `12` BIO composite sequential wrappers. -/
@[expose] def bioRawCellIsComposite (cellName : String) : Bool :=
  bioCompositeWrapperNames.contains cellName

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells
