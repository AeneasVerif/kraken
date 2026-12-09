module

public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCells51

/-!
# Canonical Sequential / ICG / Latch / SRAM Standard-Cell Library
(`LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq`)

Silicon-canonical TSMC 22ULP sequential cell library for `vex-redacted-clean.v` (Task BQ-1b):
- **Design D1 (One-bit primitives only):** 12 distinct `CellKind` archetypes mapped across
  24 primitive cell names (`DFQD`, 19 `SDF*` scan flip-flops, `CKLNQD` ICG, and `LHQD`/`LNQD`
  transparent lockup latches).
- **Design D2 & D3 (Composite wrappers out-of-lib):** The 12 composite cells (`6` `SDFK*`
  data-path synchronous clear/set scan flops and `6` `MB2*`/`MB4*` multi-bit banks) are
  structural wrapper modules in `Cells/tsmc_seq_wrappers.v` (and negative-control
  `Cells/tsmc_seq_wrappers_vendor_sync.v`) inlined by `Hier.flattenDesign`, and are provably
  excluded from `tsmcLib`.
- **Design D4 (SRAM macros):** `rdram128x22`, `rdram1kx32`, and `rdram512x64` registered as
  `.blackbox` entries with exact port lists and bit widths.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq

open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCells51

@[expose] public section

/-! ## 1. The 12 One-Bit Sequential / ICG / Latch Archetypes (Design D1) -/

/-- Active-low asynchronous clear (`CDN = 0` clears `Q := false`). -/
def cdnAsyncClear : DffResetSpec :=
  { kind := .async, pin := some "CDN", pol := .low, resetVal := false }

/-- Active-low asynchronous set (`SDN = 0` sets `Q := true`). -/
def sdnAsyncSet : DffResetSpec :=
  { kind := .async, pin := some "SDN", pol := .low, resetVal := true }

/-- Archetype 01 (`DFQD`): non-scan posedge D flip-flop, `Q` output only. -/
def arch01_DFQD : CellKind :=
  .dff
    { clkPin := "CP"
    , clkPol := .posedge
    , lanes := [
      { dPin := "D", qPin := "Q", qnPin := none, rst := {}, preset := {},
        scan := none }] }

/-- Archetype 02 (`SDFQD`, `SDFQOPPSAD`, `SDFQOPPSBD`, `SDFQOPTBAD`, `SDFQOPTBD`, `SDFQOPTQD`,
`SDFSYNQD`): posedge scan D flip-flop, `Q` output only. -/
def arch02_SDFQD : CellKind :=
  .dff
    { clkPin := "CP"
    , clkPol := .posedge
    , lanes :=
        [{ dPin := "D", qPin := "Q", qnPin := none, rst := {}, preset := {}, scan := some {} }] }

/-- Archetype 03 (`SDFD`): posedge scan D flip-flop, dual `Q` + `QN` outputs. -/
def arch03_SDFD : CellKind :=
  .dff
    { clkPin := "CP"
    , clkPol := .posedge
    , lanes :=
        [{ dPin := "D", qPin := "Q", qnPin := some "QN"
         , rst := {}, preset := {}, scan := some {} }] }

/-- Archetype 04 (`SDFQND`): posedge scan D flip-flop, inverted `QN` output only (`qPin := ""`
synthesizes internal `q_int` storage net and drives `QN = ~q_int`). -/
def arch04_SDFQND : CellKind :=
  .dff
    { clkPin := "CP"
    , clkPol := .posedge
    , lanes :=
        [{ dPin := "D", qPin := "", qnPin := some "QN"
         , rst := {}, preset := {}, scan := some {} }] }

/-- Archetype 05 (`SDFND`): negedge (`CPN`) scan D flip-flop, dual `Q` + `QN` outputs. -/
def arch05_SDFND : CellKind :=
  .dff
    { clkPin := "CPN"
    , clkPol := .negedge
    , lanes :=
        [{ dPin := "D", qPin := "Q", qnPin := some "QN"
         , rst := {}, preset := {}, scan := some {} }] }

/-- Archetype 06 (`SDFCNQD`, `SDFCNQOPPSAD`, `SDFCNQOPPSBD`, `SDFCNQOPTBAD`, `SDFCNQOPTBD`,
`SDFCNQOPTQD`, `SDFSYNCNQD`): posedge scan D flip-flop with active-low async clear `CDN`,
`Q` output only. -/
def arch06_SDFCNQD : CellKind :=
  .dff
    { clkPin := "CP"
    , clkPol := .posedge
    , lanes :=
        [{ dPin := "D", qPin := "Q", qnPin := none
         , rst := cdnAsyncClear, preset := {}, scan := some {} }] }

/-- Archetype 07 (`SDFSYNCND`): posedge scan D flip-flop with active-low async clear `CDN`,
dual `Q` + `QN` outputs. -/
def arch07_SDFSYNCND : CellKind :=
  .dff
    { clkPin := "CP"
    , clkPol := .posedge
    , lanes :=
        [{ dPin := "D", qPin := "Q", qnPin := some "QN"
         , rst := cdnAsyncClear, preset := {}, scan := some {} }] }

/-- Archetype 08 (`SDFCNQNOPTQD`): posedge scan D flip-flop with active-low async clear `CDN`,
inverted `QN` output only. -/
def arch08_SDFCNQNOPTQD : CellKind :=
  .dff
    { clkPin := "CP"
    , clkPol := .posedge
    , lanes :=
        [{ dPin := "D", qPin := "", qnPin := some "QN"
         , rst := cdnAsyncClear, preset := {}, scan := some {} }] }

/-- Archetype 09 (`SDFSNQOPPSBD`): posedge scan D flip-flop with active-low async set `SDN`,
`Q` output only. -/
def arch09_SDFSNQOPPSBD : CellKind :=
  .dff
    { clkPin := "CP"
    , clkPol := .posedge
    , lanes :=
        [{ dPin := "D", qPin := "Q", qnPin := none
         , rst := {}, preset := sdnAsyncSet, scan := some {} }] }

/-- Archetype 10 (`CKLNQD`): posedge integrated clock-gating cell (`Q = latch(E | TE) & CP`). -/
def arch10_CKLNQD : CellKind :=
  .icg
    { clkPin := "CP"
    , enPin := "E"
    , enPol := .high
    , tePin := some "TE"
    , gclkPin := "Q"
    , edgePol := .posedge }

/-- Archetype 11 (`LHQD`): active-high transparent DFT lockup latch (`E = 1 => Q = D`;
hold phase explicitly abstracted under gate `G-LATCH`). -/
def arch11_LHQD : CellKind :=
  .latch
    { dPin := "D"
    , enPin := "E"
    , enPol := .high
    , qPin := "Q"
    , qnPin := none
    , transparent := true }

/-- Archetype 12 (`LNQD`): active-low transparent DFT lockup latch (`EN = 0 => Q = D`;
hold phase explicitly abstracted under gate `G-LATCH`). -/
def arch12_LNQD : CellKind :=
  .latch
    { dPin := "D"
    , enPin := "EN"
    , enPol := .low
    , qPin := "Q"
    , qnPin := none
    , transparent := true }

/-- All 12 distinct one-bit sequential / ICG / latch `CellKind` archetypes. -/
def seqArchetypes : List CellKind :=
  [ arch01_DFQD
  , arch02_SDFQD
  , arch03_SDFD
  , arch04_SDFQND
  , arch05_SDFND
  , arch06_SDFCNQD
  , arch07_SDFSYNCND
  , arch08_SDFCNQNOPTQD
  , arch09_SDFSNQOPPSBD
  , arch10_CKLNQD
  , arch11_LHQD
  , arch12_LNQD
  ]

/-! ## 2. The 24 One-Bit Primitive Sequential / ICG / Latch Entries (Design D1) -/

def stdCellsSeqPrimEntries : List (String × CellKind) :=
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
  , ("SDFND", arch05_SDFND)
  , ("SDFCNQD", arch06_SDFCNQD)
  , ("SDFCNQOPPSAD", arch06_SDFCNQD)
  , ("SDFCNQOPPSBD", arch06_SDFCNQD)
  , ("SDFCNQOPTBAD", arch06_SDFCNQD)
  , ("SDFCNQOPTBD", arch06_SDFCNQD)
  , ("SDFCNQOPTQD", arch06_SDFCNQD)
  , ("SDFSYNCNQD", arch06_SDFCNQD)
  , ("SDFSYNCND", arch07_SDFSYNCND)
  , ("SDFCNQNOPTQD", arch08_SDFCNQNOPTQD)
  , ("SDFSNQOPPSBD", arch09_SDFSNQOPPSBD)
  , ("CKLNQD", arch10_CKLNQD)
  , ("LHQD", arch11_LHQD)
  , ("LNQD", arch12_LNQD)
  ]

/-! ## 3. The 3 Dual-Port SRAM Macro Blackbox Entries (Design D4) -/

/-- `rdram128x22`: 128 x 22-bit 1R/1W dual-port register-file macro (no bit write mask). -/
def bb_rdram128x22 : CellKind :=
  .blackbox
    { ports :=
        [ { name := "qa", dir := .output, width := 22 }
        , { name := "clka", dir := .input, width := 1 }
        , { name := "cena", dir := .input, width := 1 }
        , { name := "aa", dir := .input, width := 7 }
        , { name := "clkb", dir := .input, width := 1 }
        , { name := "cenb", dir := .input, width := 1 }
        , { name := "ab", dir := .input, width := 7 }
        , { name := "db", dir := .input, width := 22 }
        , { name := "stov", dir := .input, width := 1 }
        , { name := "emaa", dir := .input, width := 3 }
        , { name := "emasa", dir := .input, width := 1 }
        , { name := "emab", dir := .input, width := 3 }
        , { name := "ret1n", dir := .input, width := 1 }
        ] }

/-- `rdram1kx32`: 1024 x 32-bit 1R/1W dual-port register-file macro (32-bit active-low `wenb`). -/
def bb_rdram1kx32 : CellKind :=
  .blackbox
    { ports :=
        [ { name := "qa", dir := .output, width := 32 }
        , { name := "clka", dir := .input, width := 1 }
        , { name := "cena", dir := .input, width := 1 }
        , { name := "aa", dir := .input, width := 10 }
        , { name := "clkb", dir := .input, width := 1 }
        , { name := "cenb", dir := .input, width := 1 }
        , { name := "wenb", dir := .input, width := 32 }
        , { name := "ab", dir := .input, width := 10 }
        , { name := "db", dir := .input, width := 32 }
        , { name := "stov", dir := .input, width := 1 }
        , { name := "emaa", dir := .input, width := 3 }
        , { name := "emasa", dir := .input, width := 1 }
        , { name := "emab", dir := .input, width := 3 }
        , { name := "ret1n", dir := .input, width := 1 }
        ] }

/-- `rdram512x64`: 512 x 64-bit 1R/1W dual-port register-file macro (no bit write mask). -/
def bb_rdram512x64 : CellKind :=
  .blackbox
    { ports :=
        [ { name := "qa", dir := .output, width := 64 }
        , { name := "clka", dir := .input, width := 1 }
        , { name := "cena", dir := .input, width := 1 }
        , { name := "aa", dir := .input, width := 9 }
        , { name := "clkb", dir := .input, width := 1 }
        , { name := "cenb", dir := .input, width := 1 }
        , { name := "ab", dir := .input, width := 9 }
        , { name := "db", dir := .input, width := 64 }
        , { name := "stov", dir := .input, width := 1 }
        , { name := "emaa", dir := .input, width := 3 }
        , { name := "emasa", dir := .input, width := 1 }
        , { name := "emab", dir := .input, width := 3 }
        , { name := "ret1n", dir := .input, width := 1 }
        ] }

def sramMacroEntries : List (String × CellKind) :=
  [ ("rdram128x22", bb_rdram128x22)
  , ("rdram1kx32", bb_rdram1kx32)
  , ("rdram512x64", bb_rdram512x64)
  ]

/-! ## 4. Combined TSMC Standard-Cell Library (`tsmcLib`) & Structural Sanity Lemmas -/

/-- All 27 non-combinational `CellLib` entries (24 one-bit primitives + 3 SRAM blackboxes). -/
def stdCellsSeqEntries : List (String × CellKind) :=
  stdCellsSeqPrimEntries ++ sramMacroEntries

/-- Complete 114-entry TSMC primitive + SRAM lookup list (`87` comb + `24` seq/ICG/latch + `3`
  SRAM).
-/
def tsmcEntries : List (String × CellKind) :=
  stdCells51Entries ++ stdCellsSeqEntries

/-- Canonical `HashMap`-backed TSMC `CellLib` (`O(1)` lookup for whole-netlist lowering). -/
def tsmcLib : CellLib :=
  CellLib.ofList tsmcEntries

/-- Pure `List`-backed TSMC `CellLib` (kernel-reducible without `HashMap` opacity). -/
def tsmcLibPure : CellLib :=
  ⟨fun name => (tsmcEntries.find? (fun e => e.1 == name)).map Prod.snd⟩

/-- The 12 composite sequential cells modelled as structural Verilog wrapper modules in
`Cells/tsmc_seq_wrappers.v` (Design D2: must NOT appear in `tsmcLib`). -/
def compositeWrapperNames : List String :=
  [ "SDFKCNQD", "SDFKCND", "SDFKSNQD", "SDFKSND", "SDFKCSNQD", "SDFKCSND"
  , "MB2SRLSDFQD", "MB4SRLSDFQD", "MB2SRLSDFKCNQD", "MB4SRLSDFKCNQD"
  , "MB2SRLSDFCNQD", "MB4SRLSDFCNQD"
  ]

theorem seqArchetypes_length : seqArchetypes.length = 12 := rfl

theorem stdCellsSeqPrimEntries_length : stdCellsSeqPrimEntries.length = 24 := rfl

theorem sramMacroEntries_length : sramMacroEntries.length = 3 := rfl

theorem stdCellsSeqEntries_length : stdCellsSeqEntries.length = 27 := rfl

theorem tsmcEntries_length : tsmcEntries.length = 114 := rfl

theorem compositeWrapperNames_length : compositeWrapperNames.length = 12 := rfl

/-- Design D2 machine-checked: none of the 12 composite wrapper cells are in `tsmcEntries`. -/
theorem compositeWrapperNames_disjoint :
    compositeWrapperNames.all (fun n => !((tsmcEntries.map Prod.fst).contains n)) = true := rfl

/-- Every primitive entry maps to one of the 12 canonical `seqArchetypes`. -/
theorem stdCellsSeqPrimEntries_in_archetypes :
    stdCellsSeqPrimEntries.all (fun e => seqArchetypes.contains e.2) = true := rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq
