/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x SoC SRAM Wrappers & `fdre_cosim` V2
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers`)

Clean Stage-4 Quartz V2 architectural specifications covering **1,249** taped-out flip-flops
(`1,120` VexRiscv cache RAMs + `128` Mailbox RAMs + `1` `fdreCosim`):

- **Parametric `SramGeom` / `qRam1w1rs` (`18` macros, `1,248` FF):**
    - Unified `maskW` aligned directly with `LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude`
    (`BankRamCmd`, `TagRamCmd`,
    `DataRamCmd`, `MboxRamCmd`): `maskW = 0` for unmasked geometries (`512×64`, `128×22`,
    `1024×32`), `maskW = 4` for 4-byte-masked `1024×32`.
  - Embeds `cmd : Ram1w1rsCmd g.addrW g.dataW g.maskW` directly inside `RamIn g`.
- **Tick-Free `qFdreCosim` (`1` FF):**
  - Eliminates `FdreIn withTick` `Bool`-dependent field hack via explicit `rst : BitVec 1`
    and `fdreAsyncRst` overlay (`0#1` on `!tick && rst`).

Strictly RTL + `.Wf` + dimension/noPadding proofs only (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`, `camelCase`) -/

-- Cut SRAM macro trim & retention pins (`9` bits).
quartz_struct! RamMacroTrim where
  stov  : BitVec 1
  emaa  : BitVec 3
  emasa : BitVec 1
  emab  : BitVec 3
  ret1n : BitVec 1

-- Clean tick-free `fdre_cosim` input (`3` bits; explicit `rst`, no `withTick` Bool hack).
quartz_struct! FdreIn where
  rst : BitVec 1
  ce  : BitVec 1
  d   : BitVec 1

-- 1-flop `fdre_cosim` state.
quartz_struct! FdreState where
  q : BitVec 1

end

@[expose] public section

/-! ## 2. Parametric SRAM Geometry Descriptor (`SramGeom`, Unified `maskW`) -/

/-- Geometry parameters for a `Ram_1w_1rs_*` dual-port SRAM wrapper macro.
`maskW = 0` for unmasked macros (`512×64`, `128×22`, `1024×32`), `maskW = 4` for byte-masked
`1024×32`. -/
structure SramGeom where
  name      : String
  addrW     : Nat
  dataW     : Nat
  maskW     : Nat
  wenbW     : Nat
  hasWrMask : Bool := maskW > 1
  deriving DecidableEq, Repr

/-- `512 × 64` unmasked ICache bank geometry (`128` FF × `4` = `512` FF, `BankRamCmd`). -/
def geom512x64 : SramGeom :=
  { name := "Ram_1w_1rs_512x64", addrW := 9, dataW := 64, maskW := 0, wenbW := 0 }

/-- `128 × 22` unmasked ICache/DCache tag geometry (`44` FF × `8` = `352` FF, `TagRamCmd`). -/
def geom128x22 : SramGeom :=
  { name := "Ram_1w_1rs_128x22", addrW := 7, dataW := 22, maskW := 0, wenbW := 0 }

/-- `1024 × 32` 4-byte-masked DCache data geometry (`64` FF × `4` = `256` FF, `DataRamCmd`). -/
def geom1024x32m4 : SramGeom :=
  { name := "Ram_1w_1rs_1024x32_wrmask1", addrW := 10, dataW := 32, maskW := 4, wenbW := 32 }

/-- `1024 × 32` unmasked Mailbox/CRAM data geometry (`64` FF × `2` = `128` FF, `MboxRamCmd`). -/
def geom1024x32 : SramGeom :=
  { name := "Ram_1w_1rs_1024x32_wrmask0", addrW := 10, dataW := 32, maskW := 0, wenbW := 32 }

/-! ## 3. Parametric SRAM Wrapper Port & State Schemas -/

/-- Single-port MBIST `rbs_ram*` control bundle reused identically for Port A and Port B. -/
abbrev RbsPort (addrW dataW : Nat) : QType := .struct "RbsPort"
  [ ("clk", .bool), ("cen", .bool), ("addr", .bits addrW)
  , ("wen", .bits dataW), ("gwen", .bool), ("wdata", .bits dataW) ]

/-- Complete `Ram_1w_1rs_*` wrapper input bundle directly embedding `Ram1w1rsCmd`. -/
abbrev RamIn (g : SramGeom) : QType := .struct "RamIn"
  [ ("tickRdClkNeg", .bool), ("wrClk", .bool), ("rdClk", .bool)
  , ("cmd", Ram1w1rsCmd g.addrW g.dataW g.maskW)
  , ("sramTrm", .bits 3)
  , ("rbsA", RbsPort g.addrW g.dataW), ("rbsB", RbsPort g.addrW g.dataW)
  , ("rbsRamTrm", .bits 16), ("cmBist", .bool), ("cmAtpg", .bool), ("bbOutQa", .bits g.dataW) ]

/-- Negedge `rd_clk↓` ATPG observability state (`2 × dataW` flip-flops). -/
abbrev RamObsState (dataW : Nat) : QType := .struct "RamObsState"
  [ ("undftQa", .bits dataW), ("undftQb", .bits dataW) ]

/-- Cut SRAM macro Port A (read) pins. -/
abbrev RamMacroPortA (addrW : Nat) : QType := .struct "RamMacroPortA"
  [ ("clka", .bool), ("cena", .bool), ("aa", .bits addrW) ]

/-- Cut SRAM macro Port B (write) pins (`wenbW = 0` elides `wenb`). -/
abbrev RamMacroPortB (addrW dataW wenbW : Nat) : QType := .struct "RamMacroPortB"
  [ ("clkb", .bool), ("cenb", .bool), ("wenb", .bits wenbW)
  , ("ab", .bits addrW), ("db", .bits dataW) ]

/-- Complete `Ram_1w_1rs_*` wrapper output bundle. -/
abbrev RamOut (g : SramGeom) : QType := .struct "RamOut"
  [ ("rdData", .bits g.dataW), ("rbsRamRdata", .bits g.dataW), ("rbsRamRdatab", .bits g.dataW)
  , ("macroA", RamMacroPortA g.addrW)
  , ("macroB", RamMacroPortB g.addrW g.dataW g.wenbW)
  , ("macroTrim", RamMacroTrim.qtype) ]

/-! ## 4. Parametric `Ram_1w_1rs_*` Next-State & Output Logic (`100%` Quartz V2) -/

/-- Expand `wr_mask` via `LeanQbe.T.Examples.Quartz.Bao1x.Arch.qByteExpand4` when `g.hasWrMask` is
  set. -/
@[reducible] def ramByteMask (g : SramGeom) {var fn}
    (wrMask : QExpr var fn (.bits g.maskW)) : QExpr var fn (.bits g.dataW) :=
  (quartz| zext(g.dataW, $qByteExpand4(zext(4, $wrMask))))

/-- Negedge `rd_clk↓` ATPG observability state transition (`undftQa`, `undftQb`). -/
def stepRamState (g : SramGeom) {var fn}
    (arg : QExpr var fn (.pair (RamObsState g.dataW) (RamIn g))) :
    QEExpr var fn (RamObsState g.dataW) :=
  (quartz|
    let (st, inp) := $arg
    let cmd    := inp.cmd
    let flopEn := inp.tickRdClkNeg && (cmd.rd.rd_en || inp.cmAtpg)
    let trmZ   := zext(g.dataW, inp.rbsRamTrm)
    let qaCone := ~~~(zext(g.dataW, cmd.rd.rd_addr) ^^^ zext(g.dataW, cmd.rd.rd_en)) ^^^ trmZ
    let qbBase := trmZ ^^^ zext(g.dataW, cmd.wr.wr_addr) ^^^ cmd.wr.wr_data ^^^
                    zext(g.dataW, cmd.wr.wr_en)
    let qbCone := $(if g.hasWrMask then
      (quartz| ~~~(qbBase ^^^ $(ramByteMask g (quartz| cmd.wr.wr_mask))))
    else
      (quartz| qbBase))
    { st with
      undftQa := $qClockGate(flopEn, st.undftQa, qaCone),
      undftQb := $qClockGate(flopEn, st.undftQb, qbCone) })

/-- Functional / MBIST / ATPG output muxes & cut SRAM macro pins. -/
def stepRamOut (g : SramGeom) {var fn}
    (arg : QExpr var fn (.pair (RamObsState g.dataW) (RamIn g))) :
    QEExpr var fn (RamOut g) :=
  let onesA : BitVec g.addrW := ~~~0#(g.addrW)
  let onesD : BitVec g.dataW := ~~~0#(g.dataW)
  (quartz|
    let (st, inp) := $arg
    let cmd    := inp.cmd
    let wrEn   := cmd.wr.wr_en
    let rdEn   := cmd.rd.rd_en
    let trm    := inp.sramTrm
    let cmBist := inp.cmBist
    let cmAtpg := inp.cmAtpg
    let funcWenB := $(if g.hasWrMask then
      (quartz| ~~~$(ramByteMask g (quartz| cmd.wr.wr_mask)))
    else
      (quartz| 0#(g.dataW)))
    let bbWenB : .bits g.wenbW := $(match g.wenbW with
      | 0     => (quartz| 0#0)
      | w + 1 =>
        let sel : QExpr var fn (.bits g.dataW) :=
          (quartz| if cmAtpg then const(onesD) else if cmBist then inp.rbsB.wen else funcWenB)
        (quartz| zext(w + 1, $sel)))
    let rdData := if cmAtpg then st.undftQa else inp.bbOutQa
    let macA : RamMacroPortA g.addrW :=
      { clka := !cmAtpg && (if cmBist then inp.rbsA.clk else (inp.rdClk && rdEn)),
        cena := if cmAtpg then true else if cmBist then inp.rbsA.cen else !rdEn,
        aa   := if cmAtpg then const(onesA) else if cmBist then inp.rbsA.addr else cmd.rd.rd_addr }
    let macB : RamMacroPortB g.addrW g.dataW g.wenbW :=
      { clkb := !cmAtpg && (if cmBist then inp.rbsA.clk else (inp.rdClk && wrEn)),
        cenb := if cmAtpg then true else if cmBist then inp.rbsB.cen else !wrEn,
        wenb := bbWenB,
        ab   := if cmAtpg then const(onesA) else if cmBist then inp.rbsB.addr else cmd.wr.wr_addr,
        db   := if cmAtpg then const(onesD) else if cmBist then inp.rbsB.wdata else cmd.wr.wr_data }
    let macTrim : RamMacroTrim.qtype :=
      { stov := false, emaa := trm, emasa := false,
        emab := trm[1] ++ !trm[1] ++ false, ret1n := true }
    { rdData := rdData, rbsRamRdata := rdData, rbsRamRdatab := 0#(g.dataW),
      macroA := macA, macroB := macB, macroTrim := macTrim : RamOut g })

/-- Single parametric `QSeqModule` generator for all `18` `Ram_1w_1rs_*` SRAM wrappers. -/
def qRam1w1rs (g : SramGeom) (modName : String := g.name) :
    QSeqModule (RamIn g) (RamObsState g.dataW) (RamOut g) :=
  mkSeq modName fun {_var _fn} =>
    (quartz|
      let fn stepState (a : .pair (RamObsState g.dataW) (RamIn g)) : RamObsState g.dataW :=
        $(stepRamState g (quartz| a))
      let fn stepOut (a : .pair (RamObsState g.dataW) (RamIn g)) : RamOut g :=
        $(stepRamOut g (quartz| a))
      fn step (arg) := (stepState(arg), stepOut(arg)))

def qRam512x64          := qRam1w1rs geom512x64
def qRam128x22          := qRam1w1rs geom128x22
def qRam1024x32Mask4    := qRam1w1rs geom1024x32m4
def qRam1024x32Unmasked := qRam1w1rs geom1024x32

/-! ## 5. Tick-Free `fdre_cosim` V2 (`1` FF) + Async-Reset Overlay -/

/-- Async-clear overlay for `FdreState` (applied when `!tick && rst` in multi-domain wrappers). -/
@[reducible] def fdreAsyncRst {var fn} : QExpr var fn FdreState.qtype :=
  .const FdreState.qtype.default

/-- Tick-free `fdre_cosim` (`1` FF: `D = 1` tied high, async clear `rst`, enable `ce`). -/
def qFdreCosim : QSeqModule FdreIn.qtype FdreState.qtype .bool :=
  mkSeq "fdre_cosim" fun {_var _fn} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        let cur := st.q
        let nxt := if inp.rst then false else if inp.ce then true else cur
        ({ st with q := nxt }, cur))

/-! ## 6. Dimension, Padding-Freedom & PHOAS Well-Formedness Proofs (`<= std3`) -/

theorem sramWrappers_dims_noPadding :
    (RamObsState geom512x64.dataW).size = 128 ∧
    (RamObsState geom128x22.dataW).size = 44 ∧
    (RamObsState geom1024x32m4.dataW).size = 64 ∧
    (RamObsState geom1024x32.dataW).size = 64 ∧
    FdreState.qtype.size = 1 ∧
    (4 * (RamObsState geom512x64.dataW).size + 8 * (RamObsState geom128x22.dataW).size +
     4 * (RamObsState geom1024x32m4.dataW).size + 2 * (RamObsState geom1024x32.dataW).size +
     FdreState.qtype.size = 1249) ∧
    (RamObsState geom512x64.dataW).hasNoPadding = true ∧
    (RamObsState geom128x22.dataW).hasNoPadding = true ∧
    (RamObsState geom1024x32m4.dataW).hasNoPadding = true ∧
    (RamObsState geom1024x32.dataW).hasNoPadding = true ∧
    FdreState.qtype.hasNoPadding = true ∧
    FdreIn.qtype.hasNoPadding = true ∧
    RamMacroTrim.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem qRam512x64_wf : qRam512x64.Wf := by
  dsimp only [QSeqModule.Wf, qRam512x64, qRam1w1rs, mkSeq, stepRamState, stepRamOut,
    ramByteMask, qByteExpand4, qClockGate, geom512x64]
  quartz_wf

theorem qRam128x22_wf : qRam128x22.Wf := by
  dsimp only [QSeqModule.Wf, qRam128x22, qRam1w1rs, mkSeq, stepRamState, stepRamOut,
    ramByteMask, qByteExpand4, qClockGate, geom128x22]
  quartz_wf

theorem qRam1024x32Mask4_wf : qRam1024x32Mask4.Wf := by
  dsimp only [QSeqModule.Wf, qRam1024x32Mask4, qRam1w1rs, mkSeq, stepRamState, stepRamOut,
    ramByteMask, qByteExpand4, qClockGate, geom1024x32m4]
  quartz_wf

theorem qRam1024x32Unmasked_wf : qRam1024x32Unmasked.Wf := by
  dsimp only [QSeqModule.Wf, qRam1024x32Unmasked, qRam1w1rs, mkSeq, stepRamState, stepRamOut,
    ramByteMask, qByteExpand4, qClockGate, geom1024x32]
  quartz_wf

theorem qFdreCosim_wf : qFdreCosim.Wf := by
  dsimp only [QSeqModule.Wf, qFdreCosim, mkSeq]
  quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
