/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.HmacHkdf.Spec
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.SocBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

@[expose] public section

/-!
# Baochip-1x Auditor-Facing Whole-Chip Silicon Correctness Specification
  (`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Baochip1xCorrectnessSpec`)

Zero AIG / CEC / SAT / ARiSCA / QBE / solver imports (`<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings). Readable end-to-end by an external hardware or security auditor:

1. **Explicit Physical Boundary Constraints (`SiliconFunctionalPins`, `FunctionalPins`):**
   Enumerates the exact `7` DFT/BIST/user zero tie-offs (`testSe`, `buser`, `ruser`,
   `cacheSramExt.{cmBist,cmAtpg}`, `mboxSramExt.{cmBist,cmAtpg}`) and shared physical pin
   equalities (`aclk`, `sramTrm`, `rbif_rdram1kx32_0__ramclk{,b}`) matching
   `WholeChipAlign.buildFullPiAlignment`.
2. **Exact `2,319`-Bit Connected Primary Output Projection (`SiliconOut`, `projSiliconOut`,
   `projChipRams18Cmds`):**
   Projects `Baochip1xOut` (`3,591` bits) onto the exact `2,319` connected external and cut-SRAM
   pins of `cram_axi`, with `projChipRams18Cmd_of_projSiliconOut` proving that all `18` cut SRAM
   commands (`16` cache + `2` mailbox) factor 100% through `projSiliconOut`.
3. **Non-Vacuous Step Equivalence & `18`-SRAM Coupled Runs (`SiliconStepEquiv`,
   `SiliconWithRams18Run`, `QuartzWithRams18Run`, `SiliconWithRams18Run.exists_run`):**
   Replaces unconditional `SingleStepEquiv` with the exact physical functional-pin + `2,319`-bit
   connected-output contract, coupled closed-loop with all `18` behavioral SRAMs (`ChipRams18`)
   across all `5` clock domains.
4. **Master Auditor Certificate (`Baochip1xSiliconCorrectness`) & Universal Hyperproperty Transfer
   (`Baochip1xSiliconCorrectness.transfer_hyperproperty`):**
   Unites Use Case 1A (multi-clock `ChipRams18` equivalence), 1B (clean synchronous `qBaochip1x`
   equivalence), 1C (whole-chip `1,248`-FF ATPG erasure, `412`-FF debug decoupling, and
   `1,210`/`3`/`38` async-reset partition directly on `siliconStep`), Use Case 2 (end-to-end
   `11,548`-FF `ChipRams18` → `Rv32Trace` refinement under `AuditCaveats`), and Use Case 3
   (SHA-256-pinned `SiliconArtifactRoot`), plus universal `I`-indexed `n`-trace property &
   hyperproperty transfer from `(qBaochip1xSiliconWrap ⊗ ChipRams18)` to
   `(siliconStep ⊗ ChipRams18)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec

open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.SocBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18

/-! ## 1. Physical Boundary Pin-Tie & Shared-Pin Constraints (`SiliconFunctionalPins`) -/

/-- **Physical Boundary Pin-Tie & Shared-Pin Constraints (`H_cram_axi_11548`):**
Explicitly enumerates all `7` functional DFT/BIST/user zero tie-offs and all shared physical pin
equalities assumed at the taped-out `cram_axi` top boundary (matching
`WholeChipAlign.buildFullPiAlignment` 100%). -/
def SiliconFunctionalPins (wInp : Baochip1xSiliconWrapIn.interp) : Prop :=
  -- 1. DFT scan, MBIST, ATPG, and unused AXI user pins tied to 0
  qget(wInp.testSe) = 0#1 ∧
  qget(wInp.func.m2WrIn.buser) = 0#1 ∧
  qget(wInp.func.m2RdIn.ruser) = 0#1 ∧
  qget(wInp.func.cacheSramExt.cmBist) = 0#1 ∧
  qget(wInp.func.cacheSramExt.cmAtpg) = 0#1 ∧
  qget(wInp.func.mboxSramExt.cmBist) = 0#1 ∧
  qget(wInp.func.mboxSramExt.cmAtpg) = 0#1 ∧
  -- 2. Shared physical top-level pins (`aclk`, `vexsramtrm[2:0]`, `rbif_rdram1kx32_0__ramclk{,b}`)
  qget(wInp.func.cacheSramExt.aclk) = qget(wInp.func.mboxSramExt.aclk) ∧
  qget(wInp.func.cacheSramExt.sramTrm) = qget(wInp.func.mboxSramExt.sramTrm) ∧
  (∀ w : Fin 4,
    let rc0  := qget(wInp.func.mboxSramExt.rbif0Ramclk)
    let rcb0 := qget(wInp.func.mboxSramExt.rbif0Ramclkb)
    qget((qvec4Get qget(wInp.func.cacheSramExt.icBankRbif) w) .ramclk)  = rc0  ∧
    qget((qvec4Get qget(wInp.func.cacheSramExt.icBankRbif) w) .ramclkb) = rcb0 ∧
    qget((qvec4Get qget(wInp.func.cacheSramExt.icTagRbif)  w) .ramclk)  = rc0  ∧
    qget((qvec4Get qget(wInp.func.cacheSramExt.icTagRbif)  w) .ramclkb) = rcb0 ∧
    qget((qvec4Get qget(wInp.func.cacheSramExt.dcTagRbif)  w) .ramclk)  = rc0  ∧
    qget((qvec4Get qget(wInp.func.cacheSramExt.dcTagRbif)  w) .ramclkb) = rcb0 ∧
    qget((qvec4Get qget(wInp.func.cacheSramExt.dcDataRbif) w) .ramclk)  = rc0  ∧
    qget((qvec4Get qget(wInp.func.cacheSramExt.dcDataRbif) w) .ramclkb) = rcb0)

/-- Functional-mode pin constraints for synchronous `qBaochip1x` (all 5 clocks active). -/
def FunctionalPins (inp : Baochip1xIn.interp) : Prop :=
  SiliconFunctionalPins (functionalWrapIn inp)

/-- `feedChipRams18` only updates cut-SRAM `qa` read-return pins and preserves
`SiliconFunctionalPins` identically. -/
theorem siliconFunctionalPins_feedChipRams18 (rams : ChipRams18)
    (wInp : Baochip1xSiliconWrapIn.interp) :
    SiliconFunctionalPins (feedChipRams18 rams wInp) ↔ SiliconFunctionalPins wInp := by
  dsimp only [SiliconFunctionalPins, feedChipRams18, feedChipRams18In, feedRamsToCacheSramExt,
    feedMboxRamsToExt, QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
  exact Iff.rfl

/-- `feedChipRams18In` preserves `FunctionalPins` identically. -/
theorem functionalPins_feedChipRams18In (rams : ChipRams18) (inp : Baochip1xIn.interp) :
    FunctionalPins (feedChipRams18In rams inp) ↔ FunctionalPins inp :=
  siliconFunctionalPins_feedChipRams18 rams (functionalWrapIn inp)

/-! ## 2. Exact `2,319`-Bit Connected Primary Output Schema (`SiliconOut`, `projSiliconOut`) -/

/-- Connected subset of `RamOut g`: keeps MBIST `rbsRamRdata`, Port-A `macroA`, Port-B `macroB`,
and `macroTrim`; drops only internal `rdData` and unused `rbsRamRdatab`. -/
abbrev SiliconRamOut (g : SramGeom) : QType := .struct "SiliconRamOut"
  [ ("rbsRamRdata", .bits g.dataW)
  , ("macroA",      RamMacroPortA g.addrW)
  , ("macroB",      RamMacroPortB g.addrW g.dataW g.wenbW)
  , ("macroTrim",   RamMacroTrim.qtype) ]

/-- Connected subset of `AxiLiteAddr` (`35` bits: drops unconnected `prot[1]`). -/
abbrev SiliconAxiLiteAddr : QType := .struct "SiliconAxiLiteAddr"
  [ ("addr",  .bits 32)
  , ("prot0", .bool)
  , ("prot2", .bool)
  , ("valid", .bool) ]

/-- Connected subset of `AxiAddrChan` for M2 `dbus_axi_aw*` (`56` bits: drops unconnected
`qos[3:1]`, `region`, `user`). -/
abbrev SiliconAxiAwChan : QType := .struct "SiliconAxiAwChan"
  [ ("id",    .bool)
  , ("addr",  .bits 32)
  , ("len",   .bits 8)
  , ("size",  .bits 3)
  , ("burst", .bits 2)
  , ("lock",  .bool)
  , ("cache", .bits 4)
  , ("prot",  .bits 3)
  , ("qos0",  .bool)
  , ("valid", .bool) ]

/-- Connected subset of `AxiAddrChan` for M2 `dbus_axi_ar*` (`55` bits: drops unconnected
`qos`, `region`, `user`). -/
abbrev SiliconAxiArChan : QType := .struct "SiliconAxiArChan"
  [ ("id",    .bool)
  , ("addr",  .bits 32)
  , ("len",   .bits 8)
  , ("size",  .bits 3)
  , ("burst", .bits 2)
  , ("lock",  .bool)
  , ("cache", .bits 4)
  , ("prot",  .bits 3)
  , ("valid", .bool) ]

/-- Exact `2,319`-bit connected output schema of taped-out `cram_axi` (`Baochip1xOut` minus the
`1,272` internal/unconnected struct bits), matching `WholeChipAlign.buildFullPoAlignment`. -/
abbrev SiliconOut : QType := .struct "SiliconOut"
  [ ("ibusValid",   .bool)
  , ("ibusAddr",    .bits 32)
  , ("jtagTdo",     .bool)
  , ("pAxiAw",      SiliconAxiLiteAddr)
  , ("pAxiW",       AxiLiteW.qtype)
  , ("pAxiBready",  .bool)
  , ("pAxiAr",      SiliconAxiLiteAddr)
  , ("pAxiRready",  .bool)
  , ("m2Aw",        SiliconAxiAwChan)
  , ("m2W",         AxiWChan.qtype)
  , ("m2Bready",    .bool)
  , ("m2Ar",        SiliconAxiArChan)
  , ("m2Rready",    .bool)
  , ("coreuserVex", .bits 8)
  , ("vexMm",       .bool)
  , ("sleepReq",    .bool)
  , ("mboxWReady",  .bool)
  , ("mboxRValid",  .bool)
  , ("mboxRDone",   .bool)
  , ("mboxRAbort",  .bool)
  , ("mboxRDat",    .bits 32)
  , ("icacheBanks", .array (SiliconRamOut geom512x64) 4)
  , ("icacheTags",  .array (SiliconRamOut geom128x22) 4)
  , ("dcacheTags",  .array (SiliconRamOut geom128x22) 4)
  , ("dcacheData",  .array (SiliconRamOut geom1024x32m4) 4)
  , ("mboxRam0",    SiliconRamOut geom1024x32)
  , ("mboxRam1",    SiliconRamOut geom1024x32) ]

/-- Exact `2,319`-bit width and zero-padding certificate for `SiliconOut` (`<= std3`). -/
theorem siliconOut_size_wf_noPadding :
    SiliconOut.size = 2319 ∧ SiliconOut.wf = true ∧ SiliconOut.hasNoPadding = true := by
  decide

/-- Project one `RamOut g` to its connected `SiliconRamOut g` pins. -/
def projSiliconRamOut {g : SramGeom} (rOut : (RamOut g).interp) : (SiliconRamOut g).interp :=
  (qget(rOut.rbsRamRdata), qget(rOut.macroA), qget(rOut.macroB), qget(rOut.macroTrim), ())

/-- Project one `AxiLiteAddr` to its connected `SiliconAxiLiteAddr` pins (`35` bits). -/
def projSiliconAxiLiteAddr (a : AxiLiteAddr.qtype.interp) : SiliconAxiLiteAddr.interp :=
  (qget(a.addr), qget(a.prot).extractLsb' 0 1, qget(a.prot).extractLsb' 2 1, qget(a.valid), ())

/-- Project M2 `AxiAddrChan` AW to its connected `SiliconAxiAwChan` pins (`56` bits). -/
def projSiliconAxiAwChan (c : AxiAddrChan.qtype.interp) : SiliconAxiAwChan.interp :=
  (qget(c.payload.id), qget(c.payload.addr), qget(c.payload.len), qget(c.payload.size),
   qget(c.payload.burst), qget(c.payload.lock), qget(c.payload.cache), qget(c.payload.prot),
   qget(c.payload.qos).extractLsb' 0 1, qget(c.valid), ())

/-- Project M2 `AxiAddrChan` AR to its connected `SiliconAxiArChan` pins (`55` bits). -/
def projSiliconAxiArChan (c : AxiAddrChan.qtype.interp) : SiliconAxiArChan.interp :=
  (qget(c.payload.id), qget(c.payload.addr), qget(c.payload.len), qget(c.payload.size),
   qget(c.payload.burst), qget(c.payload.lock), qget(c.payload.cache), qget(c.payload.prot),
   qget(c.valid), ())

/-- Project whole-chip `Baochip1xOut` to its structured `2,319`-bit connected `SiliconOut`. -/
def projSiliconOutStruct (out : Baochip1xOut.interp) : SiliconOut.interp :=
  (qget(out.ibusCmd.cmdValid), qget(out.ibusCmd.cmdAddr), qget(out.jtagTdo),
   projSiliconAxiLiteAddr qget(out.pAxiReq.aw), qget(out.pAxiReq.w), qget(out.pAxiReq.bready),
   projSiliconAxiLiteAddr qget(out.pAxiReq.ar), qget(out.pAxiReq.rready),
   projSiliconAxiAwChan qget(out.m2Aw), qget(out.m2W), qget(out.m2Bready),
   projSiliconAxiArChan qget(out.m2Ar), qget(out.m2Rready),
   qget(out.coreuserVex), qget(out.vexMm), qget(out.sleepReq),
   qget(out.mboxWReady), qget(out.mboxRValid), qget(out.mboxRDone), qget(out.mboxRAbort),
   qget(out.mboxRDat),
   qvec4OfFn (fun w => projSiliconRamOut (qvec4Get qget(out.cacheSramsOut.icacheBanks) w)),
   qvec4OfFn (fun w => projSiliconRamOut (qvec4Get qget(out.cacheSramsOut.icacheTags) w)),
   qvec4OfFn (fun w => projSiliconRamOut (qvec4Get qget(out.cacheSramsOut.dcacheTags) w)),
   qvec4OfFn (fun w => projSiliconRamOut (qvec4Get qget(out.cacheSramsOut.dcacheData) w)),
   projSiliconRamOut qget(out.mboxRam0),
   projSiliconRamOut qget(out.mboxRam1), ())

/-- Exact `2,319`-bit packed projection of all connected external & cut-SRAM primary outputs of
`Baochip1xOut`. -/
def projSiliconOut (out : Baochip1xOut.interp) : BitVec 2319 :=
  SiliconOut.pack (projSiliconOutStruct out)

/-- Project an unmasked `Ram1w1rsCmd` (`maskW = 0`) from a connected `SiliconRamOut`. -/
def projSiliconRamCmdUnmasked {g : SramGeom} (rOut : (SiliconRamOut g).interp) :
    (Ram1w1rsCmd g.addrW g.dataW 0).interp :=
  let ma := qget(rOut.macroA)
  let mb := qget(rOut.macroB)
  ((~~~(ramMacBCenb mb), 0#0, ramMacBAb mb, ramMacBDb mb, ()),
   (~~~(ramMacACena ma), ramMacAAa ma, ()), ())

/-- Project a 4-byte-masked `DataRamCmd` from a connected `SiliconRamOut geom1024x32m4`. -/
def projSiliconRamCmdMasked4 (rOut : (SiliconRamOut geom1024x32m4).interp) : DataRamCmd.interp :=
  let ma := qget(rOut.macroA)
  let mb := qget(rOut.macroB)
  ((~~~(ramMacBCenb mb), recoverByteMask4 (ramMacBWenb mb), ramMacBAb mb, ramMacBDb mb, ()),
   (~~~(ramMacACena ma), ramMacAAa ma, ()), ())

/-- Project all `18` behavioral cut-SRAM commands (`16` cache + `2` mailbox) from a structured
`SiliconOut`. -/
def projChipRams18CmdsStruct (sOut : SiliconOut.interp) : ChipRams18Cmd :=
  { cache :=
    { icacheBanks := fun w => projSiliconRamCmdUnmasked (qvec4Get qget(sOut.icacheBanks) w)
    , icacheTags  := fun w => projSiliconRamCmdUnmasked (qvec4Get qget(sOut.icacheTags) w)
    , dcacheTags  := fun w => projSiliconRamCmdUnmasked (qvec4Get qget(sOut.dcacheTags) w)
    , dcacheData  := fun w => projSiliconRamCmdMasked4  (qvec4Get qget(sOut.dcacheData) w) }
  , mbox := fun c =>
      match c with
      | ⟨0, _⟩ => projSiliconRamCmdUnmasked qget(sOut.mboxRam0)
      | ⟨1, _⟩ => projSiliconRamCmdUnmasked qget(sOut.mboxRam1) }

/-- Project all `18` behavioral cut-SRAM commands (`16` cache + `2` mailbox) directly from a
packed `2,319`-bit connected silicon output vector. -/
def projChipRams18Cmds (out2319 : BitVec 2319) : ChipRams18Cmd :=
  projChipRams18CmdsStruct (SiliconOut.unpack out2319)

private theorem qvec4Get_qvec4OfFn {α : Type} (f : Fin 4 → α) (w : Fin 4) :
    qvec4Get (qvec4OfFn f) w = f w := by
  rcases w with ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- **All-18-SRAM Connected-PO Factorization (`projChipRams18Cmd_of_projSiliconOut`):**
All `18` behavioral cut-SRAM commands (`16` cache + `2` mailbox) factor 100% through the `2,319`
connected silicon primary outputs `projSiliconOut out`! -/
theorem projChipRams18Cmd_of_projSiliconOut (out : Baochip1xOut.interp) :
    projChipRams18Cmds (projSiliconOut out) = projChipRams18Cmd out := by
  unfold projChipRams18Cmds projChipRams18CmdsStruct projSiliconOut
  rw [QType.unpack_pack]
  dsimp only [projSiliconOutStruct, projChipRams18Cmd, projCmdsFromBaochip1xOut,
    projCmdsFromVexCacheSramsOut, projMboxRamsCmd, baochip1xOutCacheSrams,
    baochip1xOutMboxRam0, baochip1xOutMboxRam1, projSiliconRamOut,
    projSiliconRamCmdUnmasked, projSiliconRamCmdMasked4, projRamCmdUnmasked, projRamCmdMasked4,
    ramOutMacA, ramOutMacB, QPath.get, QType.structGetAt]
  congr 1
  congr 1
  · funext w; rw [qvec4Get_qvec4OfFn]; rfl
  · funext w; rw [qvec4Get_qvec4OfFn]; rfl
  · funext w; rw [qvec4Get_qvec4OfFn]; rfl
  · funext w; rw [qvec4Get_qvec4OfFn]; rfl

/-! ## 3. Non-Vacuous `SiliconStepEquiv` & Coupled `18`-SRAM Multi-Cycle Runs -/

/-- Unpack a `11,548`-FF silicon flop vector `a` back to structured `Baochip1xState.interp` via
any bijective register map `hBij : BijectiveRMap Baochip1xState.size rmap` and optional per-flop
polarity inversion `invBit`. -/
abbrev unpackSiliconState
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (a : BitVec Baochip1xState.size) : Baochip1xState.interp :=
  Baochip1xState.unpack (unapplyRMap hBij invBit a)

/-- State of `siliconStep` after `t` cycles starting from `a0 : BitVec Baochip1xState.size`. -/
def siliconStateAt
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp) :
    Nat → BitVec Baochip1xState.size
  | 0     => a0
  | t + 1 => (siliconStep (siliconStateAt siliconStep a0 inputs t) (inputs t)).1

/-- Connected `2,319`-bit primary output of `siliconStep` at cycle `t`. -/
def siliconOutAt
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp) (t : Nat) :
    BitVec 2319 :=
  (siliconStep (siliconStateAt siliconStep a0 inputs t) (inputs t)).2

/-- **Non-Vacuous Physical Single-Step Equivalence (`SiliconStepEquiv`):**
For every `RMap`-related pair `(q, a)` and every input `wInp` satisfying `SiliconFunctionalPins`,
stepping `qBaochip1xSiliconWrap` and `siliconStep` produces `RMap`-related next states across all
`11,548` flip-flops AND bit-identical connected outputs across all `2,319` connected primary
outputs. -/
def SiliconStepEquiv
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (rmap : Fin Baochip1xState.size → Fin Baochip1xState.size)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false) : Prop :=
  ∀ (q : Baochip1xState.interp) (a : BitVec Baochip1xState.size)
    (wInp : Baochip1xSiliconWrapIn.interp),
    SiliconFunctionalPins wInp →
    StatesRelated rmap invBit q a →
    let (q', qOut) := qBaochip1xSiliconWrap.stepFn q wInp
    let (a', aOut) := siliconStep a wInp
    StatesRelated rmap invBit q' a' ∧ projSiliconOut qOut = aOut

/-- Multi-cycle trace induction under `SiliconStepEquiv`: preserves `StatesRelated` at every
`t ≤ k` and agrees on all `2,319` connected outputs at every `t < k`. -/
theorem siliconStepEquiv_trace
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    {q0 : Baochip1xState.interp} {a0 : BitVec Baochip1xState.size}
    (hInit : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t)) :
    (∀ t ≤ k,
      StatesRelated rmap invBit
        (qBaochip1xSiliconWrap.stateAt q0 inputs t)
        (siliconStateAt siliconStep a0 inputs t)) ∧
    (∀ t < k,
      projSiliconOut (qBaochip1xSiliconWrap.outAt q0 inputs t) =
        siliconOutAt siliconStep a0 inputs t) := by
  have hSt : ∀ t ≤ k,
      StatesRelated rmap invBit
        (qBaochip1xSiliconWrap.stateAt q0 inputs t)
        (siliconStateAt siliconStep a0 inputs t) := by
    intro t
    induction t with
    | zero => intro _; exact hInit
    | succ n ih =>
      intro hle
      have hlt : n < k := by omega
      exact (hStep _ _ (inputs n) (hPins n hlt) (ih (by omega))).1
  refine ⟨hSt, fun t ht => ?_⟩
  exact (hStep _ _ (inputs t) (hPins t ht) (hSt t (Nat.le_of_lt ht))).2

/-- A `k`-cycle coupled execution of `(siliconStep ⊗ ChipRams18)` across all `5` clock domains
and all `18` behavioral cut SRAM macros (`16` cache + `2` mailbox). -/
def SiliconWithRams18Run
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat) : Prop :=
  let effIn := fun t => feedChipRams18 (ramTrace t) (inputs t)
  ∀ t < k,
    ChipRams18Step (projChipRams18Cmds (siliconOutAt siliconStep a0 effIn t))
      (ramTrace t) (ramTrace (t + 1))

/-- Matching `k`-cycle coupled execution of `(qBaochip1xSiliconWrap ⊗ ChipRams18)` using
`projChipRams18Cmds (projSiliconOut _)`. -/
def QuartzWithRams18Run
    (q0 : Baochip1xState.interp) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat) : Prop :=
  let effIn := fun t => feedChipRams18 (ramTrace t) (inputs t)
  ∀ t < k,
    ChipRams18Step (projChipRams18Cmds (projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t)))
      (ramTrace t) (ramTrace (t + 1))

/-- `QuartzWithRams18Run` coincides identically with `Baochip1xChipRams18.QuartzWithChipRams18Run`
via `projChipRams18Cmd_of_projSiliconOut`. -/
theorem quartzWithRams18Run_iff_chipRams18Run
    (q0 : Baochip1xState.interp) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat) :
    QuartzWithRams18Run q0 inputs ramTrace k ↔
      QuartzWithChipRams18Run q0 inputs ramTrace k := by
  constructor <;> intro h t ht
  · have ht' := h t ht
    rwa [projChipRams18Cmd_of_projSiliconOut] at ht'
  · have ht' := h t ht
    rwa [projChipRams18Cmd_of_projSiliconOut]

/-- Non-vacuity / totality of `SiliconWithRams18Run`: from ANY arbitrary power-on flop vector
`a0 : BitVec Baochip1xState.size`, ANY initial `18`-SRAM state `rams0 : ChipRams18`, and ANY
5-clock input schedule `inputs`, there exists an infinite valid closed-loop hardware execution
`ramTrace`. -/
theorem SiliconWithRams18Run.exists_run
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (a0 : BitVec Baochip1xState.size) (rams0 : ChipRams18)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp) :
    ∃ ramTrace : Nat → ChipRams18,
      ramTrace 0 = rams0 ∧
      ∀ k : Nat, SiliconWithRams18Run siliconStep a0 inputs ramTrace k := by
  classical
  let build : Nat → BitVec Baochip1xState.size × ChipRams18 :=
    Nat.rec (a0, rams0) fun t prev =>
      let res := siliconStep prev.1 (feedChipRams18 prev.2 (inputs t))
      let rNext := (ChipRams18Step.exists_next (projChipRams18Cmds res.2) prev.2).choose
      (res.1, rNext)
  let ramTrace : Nat → ChipRams18 := fun t => (build t).2
  let effIn : Nat → Baochip1xSiliconWrapIn.interp :=
    fun t => feedChipRams18 (ramTrace t) (inputs t)
  have hSt : ∀ t : Nat, (build t).1 = siliconStateAt siliconStep a0 effIn t := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih =>
      change (siliconStep (build n).1 (effIn n)).1 =
        (siliconStep (siliconStateAt siliconStep a0 effIn n) (effIn n)).1
      rw [ih]
  refine ⟨ramTrace, rfl, fun k t _ => ?_⟩
  have hSpec := (ChipRams18Step.exists_next
    (projChipRams18Cmds (siliconStep (build t).1 (effIn t)).2) (build t).2).choose_spec
  have hOut : siliconOutAt siliconStep a0 effIn t = (siliconStep (build t).1 (effIn t)).2 := by
    simp only [siliconOutAt, hSt t]
  rw [hOut]
  exact hSpec

/-! ## 4. Whole-Chip Physical Isolation Predicates Directly on `siliconStep` -/

/-- All `5` clock-tick bits quiescent (`0#1` on `aclkPos`, `aonPos`, `aclkNeg`, `tckPos`,
`tckNeg`). -/
abbrev allIdleTicks5 : ClockTicks5.qtype.interp :=
  (0#1, 0#1, 0#1, 0#1, 0#1, ())

/-- Two `Baochip1xState` values agree on all `10,300` functional flip-flops (differing at most on
the `1,248` `aclk↓` ATPG observability flops: `1,120` `cacheSrams` + `128` `soc.{mboxSram0,1}`). -/
def FuncFlopsEq (q1 q2 : Baochip1xState.interp) : Prop :=
  qget(q1.vexCore) = qget(q2.vexCore) ∧
  qget(q1.soc.crossbar) = qget(q2.soc.crossbar) ∧
  qget(q1.soc.adapter0) = qget(q2.soc.adapter0) ∧
  qget(q1.soc.adapter1) = qget(q2.soc.adapter1) ∧
  qget(q1.soc.fdreCosim) = qget(q2.soc.fdreCosim) ∧
  qget(q1.soc.csrSubsys) = qget(q2.soc.csrSubsys)

/-- Whole-chip `1,248`-FF ATPG erasure directly on `siliconStep`: changing any of the `1,248`
`aclk↓` ATPG wrapper flops has ZERO effect on all `2,319` connected outputs and all `10,300`
functional next-state flops under `SiliconFunctionalPins`. -/
def WholeChipSiliconAtpgErasure
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (rmap : Fin Baochip1xState.size → Fin Baochip1xState.size)
    (invBit : Fin Baochip1xState.size → Bool) : Prop :=
  ∀ (q1 q2 : Baochip1xState.interp) (a1 a2 : BitVec Baochip1xState.size)
    (wInp : Baochip1xSiliconWrapIn.interp),
    SiliconFunctionalPins wInp →
    StatesRelated rmap invBit q1 a1 →
    StatesRelated rmap invBit q2 a2 →
    FuncFlopsEq q1 q2 →
    let (a1', o1) := siliconStep a1 wInp
    let (a2', o2) := siliconStep a2 wInp
    o1 = o2 ∧
    ∃ q1' q2' : Baochip1xState.interp,
      StatesRelated rmap invBit q1' a1' ∧
      StatesRelated rmap invBit q2' a2' ∧
      FuncFlopsEq q1' q2'

/-- Whole-chip `412`-FF JTAG/Debug decoupling directly on `siliconStep`: when `DebugAclk` is idle
with FCC quiescent, no EBREAK, and `aclkPos = 1#1`, `siliconStep` preserves `DebugAclkIdle` on
its related Quartz state. -/
def WholeChipSiliconDebugDecoupling
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (rmap : Fin Baochip1xState.size → Fin Baochip1xState.size)
    (invBit : Fin Baochip1xState.size → Bool) : Prop :=
  ∀ (q : Baochip1xState.interp) (a : BitVec Baochip1xState.size)
    (wInp : Baochip1xSiliconWrapIn.interp),
    SiliconFunctionalPins wInp →
    StatesRelated rmap invBit q a →
    qget(wInp.ticks.aclkPos) = 1#1 →
    DebugAclkIdle qget(q.vexCore.debugAclk) →
    qget(q.vexCore.jtagTckPos.flowCcSrc.target) =
      qget(q.vexCore.debugAclk.jtagAclk.flowCcDst.buf0) →
    (let vexIn := vexInOfBaochip1x q wInp
     let dbgMoore := combEval Arch.VexRiscv.Debug.debugAclkMooreOut qget(q.vexCore.debugAclk)
     let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) := vexIn
     qget((combEval stepCpuAclk
       (qget(q.vexCore.cpuAclk), (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore,
         qget(q.vexCore.jtagTckNeg.tdoReg), ()))) .dbgTap.pipe.execEbreak) = 0#1) →
    ∃ q' : Baochip1xState.interp,
      StatesRelated rmap invBit q' (siliconStep a wInp).1 ∧
      DebugAclkIdle qget(q'.vexCore.debugAclk)

/-- Whole-chip `1,210`-clear + `3`-set + `38`-sync-preserved async-reset partition directly on
`siliconStep` when all `5` clocks are idle (`allIdleTicks5`) and `rst = 1#1`. -/
def WholeChipSiliconAsyncReset
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (rmap : Fin Baochip1xState.size → Fin Baochip1xState.size)
    (invBit : Fin Baochip1xState.size → Bool) : Prop :=
  ∀ (q : Baochip1xState.interp) (a : BitVec Baochip1xState.size)
    (wInp : Baochip1xSiliconWrapIn.interp),
    SiliconFunctionalPins wInp →
    StatesRelated rmap invBit q a →
    qget(wInp.ticks) = allIdleTicks5 →
    qget(wInp.func.rst) = 1#1 →
    ∃ q' : Baochip1xState.interp,
      StatesRelated rmap invBit q' (siliconStep a wInp).1 ∧
      qget(q'.soc.crossbar) =
        (crossbarAsyncRst (var := QType.interp) (fn := QType.interpFn)
          (.const qget(q.soc.crossbar))).interp ∧
      qget(q'.soc.adapter0) = AxiAxilAdapterState.qtype.default ∧
      qget(q'.soc.adapter1) = AxiAxilAdapterState.qtype.default ∧
      qget(q'.soc.fdreCosim) = (0#1, ()) ∧
      qget(q'.soc.mboxSram0) = qget(q.soc.mboxSram0) ∧
      qget(q'.soc.mboxSram1) = qget(q.soc.mboxSram1) ∧
      qget(q'.soc.csrSubsys) = qget(q.soc.csrSubsys)

/-! ## 5. Cryptographic & Cell-Library Artifact Root & Master Correctness Certificate -/

/-- Decode a single ASCII hexadecimal digit into `0..15`. -/
def hexNibbleSpec (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- Decode a 64-char hex digest string into its 32-byte `List UInt8`. -/
def hexCharsToBytesSpec : List Char → List UInt8
  | hi :: lo :: rest =>
      UInt8.ofNat (hexNibbleSpec hi * 16 + hexNibbleSpec lo) :: hexCharsToBytesSpec rest
  | _ => []

/-- Canonical 32-byte SHA-256 digest target decoded from a 64-char lowercase hex string. -/
def hexToBytes32Spec (hex : String) : List UInt8 :=
  hexCharsToBytesSpec hex.toList

/-- Pinned SHA-256 hex digest of public taped-out `vex-labeled-redacted-clean.v`
(`baochip/vex-sim` @ `5ade4340797969f90fcc6d2211759b597eab243e`, `9,602,800` bytes). -/
def sha256HexVexRedactedClean : String :=
  "384a1f42a40e08994ca3a5c47ac3af6f61cb2f9c9204d11f68ba90de3049ba5b"

/-- Pinned SHA-256 hex digest of `Netlist/Cells/tsmc_seq_wrappers.v`. -/
def sha256HexTsmcSeqWrappers : String :=
  "7c61b69aec448544e062cc0621c55b6819072ec5312855985d6e69a7ce08e157"

/-- Pinned SHA-256 hex digest of `Netlist/StdCells51.lean`. -/
def sha256HexStdCells51Lean : String :=
  "2a1fc4237627827afe9dd08ad2448923d74e4355e2b4976b49ff6026116fd3b4"

/-- **Cryptographic & Cell-Library Artifact Root (`SiliconArtifactRoot`):**
Bundles existential SHA-256 preimage witnesses for `vex-labeled-redacted-clean.v`,
`tsmc_seq_wrappers.v`, and `StdCells51.lean`, together with `tcbProp` (instantiated in `WholeAttest`
with `WholeAttest.Baochip1xTcbRoot`: `CellLibAuditBundle`, `canonicalAssumptions_and_caveats_valid`,
the `52`-shard plan, and `WrapperAudit.CompositeWrappersRawReactiveVerified`) and the `4`-caveat
count.

**Scope note on existential preimage fields:** Inside `SiliconArtifactRoot` (and standalone
`Baochip1xSiliconCorrectness`), the three `∃ bs` fields assert SHA-256 preimage existence only
and do not by themselves tie `bs` to `siliconStep` or the compiled `StdCells51` module:
- Concrete `vex-labeled-redacted-clean.v` (`nlBs`) binding directly to `siliconStepOfElabWire` and
  `ByteSpanNetlistSat nlBs w v` is enforced by `ZeroGapCore.Baochip1xZeroGapCert` (and
  `LiveWholeChip.Live.baochip1x_silicon_verified`).
- Concrete `tsmc_seq_wrappers.v` (`canonicalWrappersSrc`) binding directly to the `12` parsed
  composite wrappers and their `RawNetlistReactiveRound` proofs is enforced inside
  `WholeAttest.Baochip1xTcbRoot` via `WrapperAudit.CompositeWrappersRawReactiveVerified`.
- Correspondence between on-disk `Netlist/StdCells51.lean` (attested by
  `Sha256Attest.stdCells51_sha256_verified`) and the imported Lean module `StdCells51` is part of
  the build/repository TCB. -/
structure SiliconArtifactRoot (tcbProp : Prop) : Prop where
  vexNetlist_sha256 :
    ∃ bs : List UInt8, sha256Digest bs = hexToBytes32Spec sha256HexVexRedactedClean
  seqWrappers_sha256 :
    ∃ bs : List UInt8, sha256Digest bs = hexToBytes32Spec sha256HexTsmcSeqWrappers
  stdCells51_sha256 :
    ∃ bs : List UInt8, sha256Digest bs = hexToBytes32Spec sha256HexStdCells51Lean
  cellLibAndWrappers : tcbProp
  caveatsCount       : canonicalAuditCaveatList.length = 4

/-- **MASTER AUDITOR-FACING BAOCHIP-1X SILICON CORRECTNESS CERTIFICATE (`<= std3`):**
Captures broad hardware, SoC, security, DFT, and RV32IMAC+Zkn+Sv32 software correctness across
all `11,548` flip-flops, all `5` clock domains, all `18` behavioral SRAMs (`ChipRams18`), and all
`2,319` connected primary outputs — with ZERO solver, AIG, miter, or shard plumbing exposed. -/
structure Baochip1xSiliconCorrectness
    (tcbProp : Prop)
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (rmap : Fin Baochip1xState.size → Fin Baochip1xState.size)
    (invBit : Fin Baochip1xState.size → Bool) : Prop where
  /-- **Use Case 3 (Artifact & TCB Root):** Existential SHA-256 preimage root, `tcbProp`, and
      caveat count (concrete `nlBs` binding to `siliconStep` lives in
      `ZeroGapCore.Baochip1xZeroGapCert`). -/
  artifacts : SiliconArtifactRoot tcbProp
  /-- **Exact Bijective `11,548`-FF State Partition (`hasNoPadding = true`, arbitrary `.undef`):**
      `4,625 VexCore + 1,120 CacheSramWrappers + 5,803 CramAxiSoc = 11,548` FFs. -/
  bijection :
    Baochip1xState.size = 11548 ∧
    Baochip1xState.hasNoPadding = true ∧
    Nonempty (BijectiveRMap Baochip1xState.size rmap)
  /-- **Use Case 1A (Cycle-Accurate Multi-Clock `18`-SRAM Equivalence):**
      From EVERY arbitrary power-on state `a0 : BitVec Baochip1xState.size` and EVERY initial
      `18`-SRAM state `rams0 : ChipRams18`, every `5`-clock-domain execution under
      `SiliconFunctionalPins` bisimulates `(qBaochip1xSiliconWrap ⊗ ChipRams18)` bit-for-bit on
      ALL `11,548` flops, ALL `18` SRAMs, and ALL `2,319` connected primary outputs! -/
  multiClockChip18Equiv :
    ∀ (a0 : BitVec Baochip1xState.size) (rams0 : ChipRams18),
      ∃ q0 : Baochip1xState.interp,
        StatesRelated rmap invBit q0 a0 ∧
        ∀ (inputs : Nat → Baochip1xSiliconWrapIn.interp) (ramTrace : Nat → ChipRams18) (k : Nat),
          ramTrace 0 = rams0 →
          (∀ t < k, SiliconFunctionalPins (inputs t)) →
          (SiliconWithRams18Run siliconStep a0 inputs ramTrace k ↔
            QuartzWithRams18Run q0 inputs ramTrace k) ∧
          (∀ t ≤ k,
            let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
            StatesRelated rmap invBit
              (qBaochip1xSiliconWrap.stateAt q0 effIn t)
              (siliconStateAt siliconStep a0 effIn t)) ∧
          (∀ t < k,
            let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
            projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t) =
              siliconOutAt siliconStep a0 effIn t)
  /-- **Use Case 1B (Clean Synchronous Functional Mode `qBaochip1x`):**
      When all `5` clocks tick together under `FunctionalPins`, silicon execution matches clean
      `qBaochip1x` cycle-for-cycle from every power-on state `a0`. -/
  functionalEquiv :
    ∀ a0 : BitVec Baochip1xState.size,
      ∃ q0 : Baochip1xState.interp,
        StatesRelated rmap invBit q0 a0 ∧
        ∀ (funcInputs : Nat → Baochip1xIn.interp) (t : Nat),
          (∀ j ≤ t, FunctionalPins (funcInputs j)) →
          let wInputs := wrapFunctionalInputs funcInputs
          StatesRelated rmap invBit
            (qBaochip1x.stateAt q0 funcInputs t)
            (siliconStateAt siliconStep a0 wInputs t) ∧
          projSiliconOut (qBaochip1x.outAt q0 funcInputs t) =
            siliconOutAt siliconStep a0 wInputs t
  /-- **Use Case 1C (Whole-Chip Physical Isolation Directly on `siliconStep`):**
      `1,248`-FF ATPG erasure, `412`-FF debug decoupling, and `1,210`/`3`/`38` async reset. -/
  atpgErasure1248    : WholeChipSiliconAtpgErasure siliconStep rmap invBit
  debugDecoupling412 : WholeChipSiliconDebugDecoupling siliconStep rmap invBit
  asyncReset1210_3   : WholeChipSiliconAsyncReset siliconStep rmap invBit
  /-- **Use Case 2 (End-to-End Silicon `ChipRams18` → RV32IMAC + Zkn + Zicsr + Sv32):**
      Every `k`-cycle coupled `(siliconStep ⊗ ChipRams18)` execution starting in a valid core state
      under explicit `AuditCaveats` preserves all `10` unit invariants and refines a legal
      `k`-event `Rv32Trace` on `ArchState`. -/
  siliconRefinesRv32 :
    ∀ (caveats : AuditCaveats) (mem : PhysMem)
      (a0 : BitVec Baochip1xState.size) (q0 : Baochip1xState.interp),
      StatesRelated rmap invBit q0 a0 →
      ∀ (inputs : Nat → Baochip1xSiliconWrapIn.interp) (ramTrace : Nat → ChipRams18),
        baochip1xInvBundle.holds (q0, (ramTrace 0).cache) →
        Baochip1xAuxInv (q0, (ramTrace 0).cache) →
        caveats.holds →
        ∀ k : Nat,
          (∀ t < k, SiliconFunctionalPins (inputs t)) →
          SiliconWithRams18Run siliconStep a0 inputs ramTrace k →
          (∀ t < k,
            let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
            let mboxIn := feedMboxToBaochip1x (ramTrace t).mbox (inputs t)
            Baochip1xCommitEnv
              (qBaochip1xSiliconWrap.stateAt q0 effIn t, (ramTrace t).cache) mboxIn) →
          let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
          let qK := qBaochip1xSiliconWrap.stateAt q0 effIn k
          let aK := siliconStateAt siliconStep a0 effIn k
          StatesRelated rmap invBit qK aK ∧
          baochip1xInvBundle.holds (qK, (ramTrace k).cache) ∧
          Baochip1xAuxInv (qK, (ramTrace k).cache) ∧
          ∃ evs : List Rv32Event,
            evs.length = k ∧
            Rv32Trace caveats evs
              (absIsa qget(q0.vexCore.cpuAclk) mem)
              (absIsa qget(qK.vexCore.cpuAclk) mem)

/-! ## 6. Whole-Chip Physical Isolation Proofs & Master Constructor (`<= std3`) -/

/-- Whenever `testSe = 0#1`, `qBaochip1xSiliconWrap.stepFn` reduces directly to
`baochip1xCoreStepFn`. -/
theorem qBaochip1xSiliconWrap_stepFn_of_testSe0
    (st : Baochip1xState.interp) (tks : ClockTicks5.qtype.interp) (inp : Baochip1xIn.interp) :
    qBaochip1xSiliconWrap.stepFn st (tks, 0#1, inp, ()) =
      (baochip1xCoreStepFn QType.interp QType.interpFn).interp (st, (tks, inp)) := by
  have hB : ∀ {a b t1 t2 : QType} (f : QFns QType.interp QType.interpFn t1 t2)
      (body : (t1.interp → t2.interp) → QFns QType.interp QType.interpFn a b)
      (x : a.interp) (P : (t1.interp → t2.interp) → b.interp → Prop),
      (∀ g, P g ((body g).interp x)) → P f.interp ((bindQFns f body).interp x) := by
    intro _ _ _ _ f body x P h; rw [FastWf.bindQFns_interp]; exact h _
  dsimp only [QSeqModule.stepFn, qBaochip1xSiliconWrap, mkSeq]
  refine hB _ _ _ (fun (f : (QType.pair Baochip1xState
      (QType.pair ClockTicks5.qtype Baochip1xIn)).interp →
      (QType.pair Baochip1xState Baochip1xOut).interp)
    (r : (QType.pair Baochip1xState Baochip1xOut).interp) =>
    r = f (st, (tks, inp))) fun f => rfl

private theorem qvec4_forall {α : Type} {P : QVec α 4 → Prop}
    (h : ∀ a0 a1 a2 a3, P (.cons a0 (.cons a1 (.cons a2 (.cons a3 .nil))))) :
    ∀ v, P v
  | .cons a0 (.cons a1 (.cons a2 (.cons a3 .nil))) => h a0 a1 a2 a3

private theorem qvec4_ext {α : Type} : ∀ {v1 v2 : QVec α 4},
    (∀ w : Fin 4, qvec4Get v1 w = qvec4Get v2 w) → v1 = v2
  | .cons a0 (.cons a1 (.cons a2 (.cons a3 .nil))),
    .cons b0 (.cons b1 (.cons b2 (.cons b3 .nil))), h => by
    have h0 : a0 = b0 := h ⟨0, by decide⟩
    have h1 : a1 = b1 := h ⟨1, by decide⟩
    have h2 : a2 = b2 := h ⟨2, by decide⟩
    have h3 : a3 = b3 := h ⟨3, by decide⟩
    subst h0; subst h1; subst h2; subst h3; rfl

private theorem stepRamWay4_obs_irrelevant (g : SramGeom) {RbifT : QType}
    (modName : String)
    (mkRbs : QExpr QType.interp QType.interpFn RbifT →
      QEExpr QType.interp QType.interpFn
        (.pair (RbsPort g.addrW g.dataW) (.pair (RbsPort g.addrW g.dataW) (.bits 16))))
    (tkNeg aclk : BitVec 1) (trm : BitVec 3)
    (sts1 sts2 : QVec (RamObsState g.dataW).interp 4)
    (cmds : QVec (Ram1w1rsCmd g.addrW g.dataW g.maskW).interp 4)
    (rbs : QVec RbifT.interp 4) (qas : QVec (BitVec g.dataW) 4) :
    (stepRamWay4 g ((qRam1w1rs g modName).step QType.interp QType.interpFn).interp mkRbs
      (.var tkNeg) (.var aclk) (.var 0#1) (.var 0#1) (.var trm)
      (.var sts1) (.var cmds) (.var rbs) (.var qas)).interp.2 =
    (stepRamWay4 g ((qRam1w1rs g modName).step QType.interp QType.interpFn).interp mkRbs
      (.var tkNeg) (.var aclk) (.var 0#1) (.var 0#1) (.var trm)
      (.var sts2) (.var cmds) (.var rbs) (.var qas)).interp.2 := by
  have hOne := fun o1 o2 inp hA =>
    SramModel.qRam1w1rs_obs_irrelevant g modName o1 o2 inp hA
  dsimp only [QSeqModule.stepFn] at hOne
  dsimp only [stepRamWay4, QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QVec.replicate, QVec.getD]
  simp only [show (0#2).toNat = 0 from rfl, show (1#2).toNat = 1 from rfl,
    show (2#2).toNat = 2 from rfl, show (3#2).toNat = 3 from rfl]
  dsimp only [QVec.modify]
  apply qvec4_ext
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact hOne _ _ _ rfl

private theorem qStepVexCacheSrams_obs_irrelevant
    (tkNeg : BitVec 1) (sram1 sram2 : VexCacheSramsState.interp)
    (cmds : CacheSramCmdOut.interp) (sExt : VexCacheSramExtIn.qtype.interp)
    (hBist : qget(sExt.cmBist) = 0#1) (hAtpg : qget(sExt.cmAtpg) = 0#1) :
    qget((evalQFns stepVexCacheSramsFn (tkNeg, sram1, cmds, sExt, ())) .out) =
    qget((evalQFns stepVexCacheSramsFn (tkNeg, sram2, cmds, sExt, ())) .out) := by
  rcases sExt with ⟨aclk, sramTrm, cBist, cAtpg, icBR, icTR, dcTR, dcDR, icBQ, icTQ, dcTQ, dcDQ, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hBist hAtpg
  subst hBist; subst hAtpg
  let sExt0 : VexCacheSramExtIn.qtype.interp :=
    (aclk, sramTrm, 0#1, 0#1, icBR, icTR, dcTR, dcDR, icBQ, icTQ, dcTQ, dcDQ, ())
  let cmdIcB := qget(cmds.icacheBanks)
  let cmdIcT := qget(cmds.icacheTags)
  let cmdDcT := qget(cmds.dcache.tagWays)
  let cmdDcD := qget(cmds.dcache.dataWays)
  let sIcB (s : VexCacheSramsState.interp) := qget(s.icacheBanks)
  let sIcT (s : VexCacheSramsState.interp) := qget(s.icacheTags)
  let sDcT (s : VexCacheSramsState.interp) := qget(s.dcacheTags)
  let sDcD (s : VexCacheSramsState.interp) := qget(s.dcacheData)
  have hEval : ∀ sSt : VexCacheSramsState.interp,
      qget((evalQFns stepVexCacheSramsFn (tkNeg, sSt, cmds, sExt0, ())) .out) =
      ((stepRamWay4 geom512x64
          ((qRam1w1rs geom512x64 geom512x64.name).step QType.interp QType.interpFn).interp
          mkRbs512x64 (.var tkNeg) (.var aclk) (.var 0#1) (.var 0#1) (.var sramTrm)
          (.var (sIcB sSt)) (.var cmdIcB) (.var icBR) (.var icBQ)).interp.2,
       (stepRamWay4 geom128x22
          ((qRam1w1rs geom128x22 geom128x22.name).step QType.interp QType.interpFn).interp
          mkRbs128x22 (.var tkNeg) (.var aclk) (.var 0#1) (.var 0#1) (.var sramTrm)
          (.var (sIcT sSt)) (.var cmdIcT) (.var icTR) (.var icTQ)).interp.2,
       (stepRamWay4 geom128x22
          ((qRam1w1rs geom128x22 geom128x22.name).step QType.interp QType.interpFn).interp
          mkRbs128x22 (.var tkNeg) (.var aclk) (.var 0#1) (.var 0#1) (.var sramTrm)
          (.var (sDcT sSt)) (.var cmdDcT) (.var dcTR) (.var dcTQ)).interp.2,
       (stepRamWay4 geom1024x32m4
          ((qRam1w1rs geom1024x32m4 geom1024x32m4.name).step QType.interp QType.interpFn).interp
          mkRbs1kx32 (.var tkNeg) (.var aclk) (.var 0#1) (.var 0#1) (.var sramTrm)
          (.var (sDcD sSt)) (.var cmdDcD) (.var dcDR) (.var dcDQ)).interp.2, ()) := by
    intro sSt
    dsimp only [evalQFns, stepVexCacheSramsFn, sExt0, qRam512x64, qRam128x22, qRam1024x32Mask4,
      cmdIcB, cmdIcT, cmdDcT, cmdDcD, sIcB, sIcT, sDcT, sDcD]
    erw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp]
    generalize ((qRam1w1rs geom512x64 geom512x64.name).step QType.interp QType.interpFn).interp = f5
    generalize ((qRam1w1rs geom128x22 geom128x22.name).step QType.interp QType.interpFn).interp = f1
    generalize ((qRam1w1rs geom1024x32m4 geom1024x32m4.name).step
      QType.interp QType.interpFn).interp = f0
    rfl
  change qget((evalQFns stepVexCacheSramsFn (tkNeg, sram1, cmds, sExt0, ())) .out) =
    qget((evalQFns stepVexCacheSramsFn (tkNeg, sram2, cmds, sExt0, ())) .out)
  rw [hEval sram1, hEval sram2]
  have h1 := stepRamWay4_obs_irrelevant geom512x64 geom512x64.name mkRbs512x64
    tkNeg aclk sramTrm (sIcB sram1) (sIcB sram2) cmdIcB icBR icBQ
  have h2 := stepRamWay4_obs_irrelevant geom128x22 geom128x22.name mkRbs128x22
    tkNeg aclk sramTrm (sIcT sram1) (sIcT sram2) cmdIcT icTR icTQ
  have h3 := stepRamWay4_obs_irrelevant geom128x22 geom128x22.name mkRbs128x22
    tkNeg aclk sramTrm (sDcT sram1) (sDcT sram2) cmdDcT dcTR dcTQ
  have h4 := stepRamWay4_obs_irrelevant geom1024x32m4 geom1024x32m4.name mkRbs1kx32
    tkNeg aclk sramTrm (sDcD sram1) (sDcD sram2) cmdDcD dcDR dcDQ
  rw [h1, h2, h3, h4]

/-- Reconstruct `Baochip1xOut` from `(vexOut, socOut, sramOut)` matching Phase 4 of
`baochip1xCoreStepFn`. -/
def baochip1xOutOfParts (vexOut : VexCoreOut.interp) (socOut : CramAxiSocOut.interp)
    (sramOut : VexCacheSramsOut.interp) : Baochip1xOut.interp :=
  (qget(vexOut.ibusCmd), qget(vexOut.jtagTdo),
   qget(socOut.pAxiReq), qget(socOut.m2Aw), qget(socOut.m2W), qget(socOut.m2Bready),
   qget(socOut.m2Ar), qget(socOut.m2Rready),
   qget(socOut.coreuserVex), qget(socOut.vexMm), qget(socOut.sleepReq),
   qget(socOut.mboxWReady), qget(socOut.mboxRValid), qget(socOut.mboxRDone),
   qget(socOut.mboxRAbort), qget(socOut.mboxRDat),
   QUnop.interp (.slice 24 1) qget(vexOut.dbusAxi.axiAw.addr),
   QUnop.interp (.slice 16 1) qget(vexOut.dbusAxi.axiAw.addr),
   sramOut, qget(socOut.mboxRam0), qget(socOut.mboxRam1), ())

private theorem bindQFns5_elim {a b t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : QType}
    (f1 : QFns QType.interp QType.interpFn t1 t2) (f2 : QFns QType.interp QType.interpFn t3 t4)
    (f3 : QFns QType.interp QType.interpFn t5 t6) (f4 : QFns QType.interp QType.interpFn t7 t8)
    (f5 : QFns QType.interp QType.interpFn t9 t10)
    (body : (t1.interp → t2.interp) → (t3.interp → t4.interp) → (t5.interp → t6.interp) →
      (t7.interp → t8.interp) → (t9.interp → t10.interp) →
      QFns QType.interp QType.interpFn a b)
    (x : a.interp)
    (P : (t1.interp → t2.interp) → (t3.interp → t4.interp) → (t5.interp → t6.interp) →
         (t7.interp → t8.interp) → (t9.interp → t10.interp) → b.interp → Prop)
    (h : ∀ g1 g2 g3 g4 g5, P g1 g2 g3 g4 g5 ((body g1 g2 g3 g4 g5).interp x)) :
    P f1.interp f2.interp f3.interp f4.interp f5.interp
      ((bindQFns f1 fun g1 => bindQFns f2 fun g2 => bindQFns f3 fun g3 =>
        bindQFns f4 fun g4 => bindQFns f5 fun g5 => body g1 g2 g3 g4 g5).interp x) := by
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  exact h _ _ _ _ _

/-- Single-step whole-chip decomposition exposing the exact `qVexRiscvCore`, `qCramAxiSoc`, and
`stepVexCacheSramsFn` sub-steps when `testSe = 0#1` and `cmAtpg = 0#1`. -/
theorem qBaochip1xSiliconWrap_step_decompose
    (q : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp)
    (hSe : qget(wInp.testSe) = 0#1) (hAtpg : qget(wInp.func.cacheSramExt.cmAtpg) = 0#1) :
    let r := qBaochip1xSiliconWrap.stepFn q wInp
    let socRes :=
      qCramAxiSoc.stepFn qget(q.soc) (socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func))
    let vexRes := Core.qVexRiscvCore.stepFn qget(q.vexCore) (vexInOfBaochip1x q wInp)
    qget(r.1 .vexCore) = vexRes.1 ∧
    qget(r.1 .soc) = socRes.1 ∧
    r.2 = baochip1xOutOfParts vexRes.2 socRes.2
      qget((evalQFns stepVexCacheSramsFn
        (qget(wInp.ticks.aclkNeg), qget(q.cacheSrams), vexOutSramCmd vexRes.2,
          qget(wInp.func.cacheSramExt), ())) .out) := by
  rcases wInp with ⟨tks, testSe, func, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hSe
  subst hSe
  dsimp only
  rw [qBaochip1xSiliconWrap_stepFn_of_testSe0]
  rcases q with ⟨vexSt, sramSt, socSt, ⟨⟩⟩
  rcases func with ⟨rst, jtagTrstN, jtag, ibusRsp, ibusMon, pAxiRsp,
    m2WrIn, m2RdIn, irqBanks, extMbox, defaultUser, defaultMm, trimmingReset,
    ⟨aclk, sramTrm, cBist, cAtpg, icBR, icTR, dcTR, dcDR, icBQ, icTQ, dcTQ, dcDQ, ⟨⟩⟩,
    mExt, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hAtpg
  subst hAtpg
  let sExt0 : VexCacheSramExtIn.qtype.interp :=
    (aclk, sramTrm, cBist, 0#1, icBR, icTR, dcTR, dcDR, icBQ, icTQ, dcTQ, dcDQ, ())
  let func0 : Baochip1xIn.interp :=
    (rst, jtagTrstN, jtag, ibusRsp, ibusMon, pAxiRsp,
     m2WrIn, m2RdIn, irqBanks, extMbox, defaultUser, defaultMm, trimmingReset, sExt0, mExt, ())
  dsimp only [baochip1xCoreStepFn, QSeqModule.stepFn,
    vexInOfBaochip1x, socInOfBaochip1x, combEval, evalQFns]
  refine bindQFns5_elim _ _ _ _ _ _ _
    (fun (gAxi : DbusAxi.DbusAxiState.interp → DbusAxi.DbusAxiOut.interp)
         (gDbg : Debug.DebugAclkState.interp → Debug.DebugAclkMooreOut.interp)
         (gSoc : (QType.pair CramAxiSocState CramAxiSocIn).interp →
           (QType.pair CramAxiSocState CramAxiSocOut).interp)
         (gVex : (QType.pair Core.VexCoreState Core.VexCoreIn).interp →
           (QType.pair Core.VexCoreState Core.VexCoreOut).interp)
         (gSram : VexCacheSramsStepIn.interp → VexCacheSramsStepOut.interp)
         (r : (QType.pair Baochip1xState Baochip1xOut).interp) =>
    let socIn := mkSocInFromMoore qget(vexSt.cpuAclk) (gAxi qget(vexSt.cpuAclk.dbusAxi))
      (gDbg qget(vexSt.debugAclk)) tks func0
    let socRes := gSoc (socSt, socIn)
    let vexRes := gVex (vexSt, mkVexInFromSocOut tks func0 sExt0 socRes.2)
    qget(r.1 .vexCore) = vexRes.1 ∧
    qget(r.1 .soc) = socRes.1 ∧
    r.2 = baochip1xOutOfParts vexRes.2 socRes.2
      qget((gSram (qget(tks.aclkNeg), sramSt, vexOutSramCmd vexRes.2, sExt0, ())) .out)) ?_
  intro gAxi gDbg gSoc gVex gSram
  revert icBQ icTQ dcTQ dcDQ
  refine qvec4_forall fun _ _ _ _ => qvec4_forall fun _ _ _ _ =>
    qvec4_forall fun _ _ _ _ => qvec4_forall fun _ _ _ _ => ?_
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, mkSocInFromMoore, mkVexInFromSocOut, baochip1xOutOfParts, vexOutSramCmd,
    QVec.getD, QVec.replicate, QVec.modify]
  exact ⟨rfl, rfl, rfl⟩

/-- Whole-chip `1,248`-FF ATPG erasure on `qBaochip1xSiliconWrap.stepFn`: changing any of the
`1,120` cache SRAM wrapper flops or `128` mailbox SRAM wrapper flops has zero effect on all
`Baochip1xOut` outputs and all `10,300` functional next-state flops under
`SiliconFunctionalPins`. -/
theorem qBaochip1xSiliconWrap_atpg_obs_irrelevant
    (q1 q2 : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp)
    (hPins : SiliconFunctionalPins wInp) (hFunc : FuncFlopsEq q1 q2) :
    let r1 := qBaochip1xSiliconWrap.stepFn q1 wInp
    let r2 := qBaochip1xSiliconWrap.stepFn q2 wInp
    r1.2 = r2.2 ∧ FuncFlopsEq r1.1 r2.1 := by
  rcases q1 with ⟨vex1, sram1, ⟨cb1, ad01, ad11, fd1, mb01, mb11, csr1, ⟨⟩⟩, ⟨⟩⟩
  rcases q2 with ⟨vex2, sram2, ⟨cb2, ad02, ad12, fd2, mb02, mb12, csr2, ⟨⟩⟩, ⟨⟩⟩
  rcases hFunc with ⟨hVex, hCb, hAd0, hAd1, hFd, hCsr⟩
  dsimp only [QPath.get, QType.structGetAt] at hVex hCb hAd0 hAd1 hFd hCsr
  subst hVex; subst hCb; subst hAd0; subst hAd1; subst hFd; subst hCsr
  let st1 : Baochip1xState.interp := (vex1, sram1, (cb1, ad01, ad11, fd1, mb01, mb11, csr1, ()), ())
  let st2 : Baochip1xState.interp := (vex1, sram2, (cb1, ad01, ad11, fd1, mb02, mb12, csr1, ()), ())
  rcases hPins with ⟨hSe, _, _, hCB, hCA, hMB, hMA, _⟩
  obtain ⟨hD1Vex, hD1Soc, hD1Out⟩ := qBaochip1xSiliconWrap_step_decompose st1 wInp hSe hCA
  obtain ⟨hD2Vex, hD2Soc, hD2Out⟩ := qBaochip1xSiliconWrap_step_decompose st2 wInp hSe hCA
  let sIn := socInOfBaochip1x st1 qget(wInp.ticks) qget(wInp.func)
  have hSInEq : socInOfBaochip1x st2 qget(wInp.ticks) qget(wInp.func) = sIn := rfl
  have hSoc := qCramAxiSoc_mboxSram_obs_irrelevant_tuple cb1 ad01 ad11 fd1 mb01 mb02 mb11 mb12 csr1
    sIn hMB hMA
  have hSocOut :
      (qCramAxiSoc.stepFn qget(st1.soc) sIn).2 = (qCramAxiSoc.stepFn qget(st2.soc) sIn).2 :=
    congrArg Prod.fst hSoc
  have hVexInEq : vexInOfBaochip1x st1 wInp = vexInOfBaochip1x st2 wInp := by
    dsimp only [vexInOfBaochip1x]
    apply congrArg (mkVexInFromSocOut _ _ _)
    change (qCramAxiSoc.stepFn qget(st1.soc) sIn).2 =
      (qCramAxiSoc.stepFn qget(st2.soc) (socInOfBaochip1x st2 qget(wInp.ticks) qget(wInp.func))).2
    rw [hSInEq]; exact hSocOut
  have hCacheOut : ∀ cmds : CacheSramCmdOut.interp,
      qget((evalQFns stepVexCacheSramsFn
        (qget(wInp.ticks.aclkNeg), qget(st1.cacheSrams), cmds, qget(wInp.func.cacheSramExt), ()))
        .out) =
      qget((evalQFns stepVexCacheSramsFn
        (qget(wInp.ticks.aclkNeg), qget(st2.cacheSrams), cmds, qget(wInp.func.cacheSramExt), ()))
        .out) :=
    fun cmds => qStepVexCacheSrams_obs_irrelevant
      qget(wInp.ticks.aclkNeg) sram1 sram2 cmds qget(wInp.func.cacheSramExt) hCB hCA
  have hSocNext : ∀ {α : Type} (proj : CramAxiSocState.interp → α),
      proj (qCramAxiSoc.stepFn qget(st1.soc) sIn).1 =
        proj (qCramAxiSoc.stepFn qget(st2.soc) sIn).1 →
      proj qget((qBaochip1xSiliconWrap.stepFn st1 wInp).1 .soc) =
        proj qget((qBaochip1xSiliconWrap.stepFn st2 wInp).1 .soc) := by
    intro α proj hp; rw [hD1Soc, hD2Soc, hSInEq]; exact hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (qBaochip1xSiliconWrap.stepFn st1 wInp).2 = (qBaochip1xSiliconWrap.stepFn st2 wInp).2
    have hVexEq : qget(st1.vexCore) = qget(st2.vexCore) := rfl
    rw [hD1Out, hD2Out, hSInEq, hSocOut, hVexInEq, hVexEq, hCacheOut]
  · change qget((qBaochip1xSiliconWrap.stepFn st1 wInp).1 .vexCore) =
      qget((qBaochip1xSiliconWrap.stepFn st2 wInp).1 .vexCore)
    rw [hD1Vex, hD2Vex, hVexInEq]; rfl
  · exact hSocNext (fun s => qget(s.crossbar)) (congrArg (fun x => x.2.1) hSoc)
  · exact hSocNext (fun s => qget(s.adapter0)) (congrArg (fun x => x.2.2.1) hSoc)
  · exact hSocNext (fun s => qget(s.adapter1)) (congrArg (fun x => x.2.2.2.1) hSoc)
  · exact hSocNext (fun s => qget(s.fdreCosim)) (congrArg (fun x => x.2.2.2.2.1) hSoc)
  · exact hSocNext (fun s => qget(s.csrSubsys)) (congrArg (fun x => x.2.2.2.2.2) hSoc)

/-- **Master Certificate Constructor (`baochip1xSiliconCorrectness_of_siliconStepEquiv`):**
Builds the complete `Baochip1xSiliconCorrectness` certificate (`<= std3`) directly from
`SiliconStepEquiv`, kernel-checked `BijectiveRMap Baochip1xState.size`, and
`SiliconArtifactRoot tcbProp`. -/
theorem baochip1xSiliconCorrectness_of_siliconStepEquiv
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hArtifacts : SiliconArtifactRoot tcbProp)
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (hStep : SiliconStepEquiv siliconStep rmap invBit) :
    Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit := by
  refine
    { artifacts := hArtifacts
    , bijection := ⟨baochip1x_state_hasNoPadding.1, baochip1x_state_hasNoPadding.2, ⟨hBij⟩⟩
    , multiClockChip18Equiv := ?_
    , functionalEquiv := ?_
    , atpgErasure1248 := ?_
    , debugDecoupling412 := ?_
    , asyncReset1210_3 := ?_
    , siliconRefinesRv32 := ?_ }
  · -- 1A: Multi-clock 18-SRAM equivalence
    intro a0 _rams0
    obtain ⟨q0, hInit⟩ := qBaochip1x_exists_related_quartzInit hBij invBit a0
    refine ⟨q0, hInit, fun inputs ramTrace k _ hPins => ?_⟩
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    have hEffPins : ∀ t < k, SiliconFunctionalPins (effIn t) :=
      fun t ht => (siliconFunctionalPins_feedChipRams18 (ramTrace t) (inputs t)).mpr (hPins t ht)
    obtain ⟨hSt, hOut⟩ := siliconStepEquiv_trace hStep hInit effIn k hEffPins
    refine ⟨?_, hSt, hOut⟩
    constructor
    · intro hSi t ht
      have hs := hSi t ht
      rwa [← hOut t ht] at hs
    · intro hQ t ht
      have hs := hQ t ht
      rwa [← hOut t ht]
  · -- 1B: Clean synchronous functional mode (`qBaochip1x`)
    intro a0
    obtain ⟨q0, hInit⟩ := qBaochip1x_exists_related_quartzInit hBij invBit a0
    refine ⟨q0, hInit, fun funcInputs t hPins => ?_⟩
    let wInputs := wrapFunctionalInputs funcInputs
    have hWPins : ∀ j < t + 1, SiliconFunctionalPins (wInputs j) :=
      fun j hj => hPins j (by omega)
    obtain ⟨hSt, hOut⟩ := siliconStepEquiv_trace hStep hInit wInputs (t + 1) hWPins
    have hStF := qBaochip1xSiliconWrap_stateAt_eq_functional q0 funcInputs t
    have hOutF : qBaochip1xSiliconWrap.outAt q0 wInputs t = qBaochip1x.outAt q0 funcInputs t := by
      simp only [QSeqModule.outAt, hStF, wInputs, wrapFunctionalInputs]
      rw [qBaochip1xSiliconWrap_functional_transparent]
    refine ⟨?_, ?_⟩
    · rw [← hStF]; exact hSt t (Nat.le_succ t)
    · rw [← hOutF]; exact hOut t (Nat.lt_succ_self t)
  · -- 1C.1: Whole-chip 1,248-FF ATPG erasure on `siliconStep`
    intro q1 q2 a1 a2 wInp hPins hR1 hR2 hFunc
    have hE1 := hStep q1 a1 wInp hPins hR1
    have hE2 := hStep q2 a2 wInp hPins hR2
    have hIrr := qBaochip1xSiliconWrap_atpg_obs_irrelevant q1 q2 wInp hPins hFunc
    dsimp only at hE1 hE2 hIrr ⊢
    refine ⟨?_, (qBaochip1xSiliconWrap.stepFn q1 wInp).1,
      (qBaochip1xSiliconWrap.stepFn q2 wInp).1, hE1.1, hE2.1, hIrr.2⟩
    rw [← hE1.2, ← hE2.2, hIrr.1]
  · -- 1C.2: Whole-chip 412-FF Debug decoupling on `siliconStep`
    intro q a wInp hPins hRel hAclk hIdle hFcc hNoEb
    have hE := hStep q a wInp hPins hRel
    rcases hPins with ⟨hSe, _, _, _, hCA, _⟩
    obtain ⟨hVexNext, _, _⟩ := qBaochip1xSiliconWrap_step_decompose q wInp hSe hCA
    refine ⟨(qBaochip1xSiliconWrap.stepFn q wInp).1, hE.1, ?_⟩
    have hDec := (qVexRiscvCore_debugIdle_decouples_cpu qget(q.vexCore) (vexInOfBaochip1x q wInp)
      hIdle hAclk hFcc hNoEb).1
    have hTransfer : ∀ v' : VexCoreState.interp,
        v' = (Core.qVexRiscvCore.stepFn qget(q.vexCore) (vexInOfBaochip1x q wInp)).1 →
        DebugAclkIdle qget(v'.debugAclk) := fun _ h => h ▸ hDec
    exact hTransfer _ hVexNext
  · -- 1C.3: Whole-chip 1,210-clear + 3-set + 38-sync async reset on `siliconStep`
    intro q a wInp hPins hRel hIdleTks hRst
    rcases wInp with ⟨tks, testSe, func, ⟨⟩⟩
    dsimp only [QPath.get, QType.structGetAt] at hIdleTks
    subst hIdleTks
    let idleWInp : Baochip1xSiliconWrapIn.interp := (allIdleTicks5, testSe, func, ())
    have hE := hStep q a idleWInp hPins hRel
    rcases hPins with ⟨hSe, _, _, _, hCA, _⟩
    obtain ⟨_, hSocNext, _⟩ := qBaochip1xSiliconWrap_step_decompose q idleWInp hSe hCA
    refine ⟨(qBaochip1xSiliconWrap.stepFn q idleWInp).1, hE.1, ?_⟩
    let sIn := socInOfBaochip1x q allIdleTicks5 func
    have hPos : qget(sIn.ticks.tickAclkPos) = 0#1 := rfl
    have hAon : qget(sIn.ticks.tickAonPos) = 0#1 := rfl
    have hNeg : qget(sIn.ticks.tickAclkNeg) = 0#1 := rfl
    have hRst' : qget(sIn.rst) = 1#1 := hRst
    have hSocEq : qget((qBaochip1xSiliconWrap.stepFn q idleWInp).1 .soc) =
        (qCramAxiSoc.stepFn qget(q.soc) sIn).1 := hSocNext
    have hA := qCramAxiSoc_asyncRst_exact_1210_3 qget(q.soc) sIn hPos hAon hNeg hRst'
    have hTransfer : ∀ s' : CramAxiSocState.interp, s' = (qCramAxiSoc.stepFn qget(q.soc) sIn).1 →
        qget(s'.crossbar) =
          (crossbarAsyncRst (var := QType.interp) (fn := QType.interpFn)
            (.const qget(q.soc.crossbar))).interp ∧
        qget(s'.adapter0) = AxiAxilAdapterState.qtype.default ∧
        qget(s'.adapter1) = AxiAxilAdapterState.qtype.default ∧
        qget(s'.fdreCosim) = (0#1, ()) ∧
        qget(s'.mboxSram0) = qget(q.soc.mboxSram0) ∧
        qget(s'.mboxSram1) = qget(q.soc.mboxSram1) ∧
        qget(s'.csrSubsys) = qget(q.soc.csrSubsys) := by
      rintro _ rfl; exact hA
    exact hTransfer _ hSocEq
  · -- 2: End-to-end 11,548-FF `ChipRams18` → `Rv32Trace`
    intro caveats mem a0 q0 hInit inputs ramTrace hInv0 hAux0 hCav k hPins hSiRun hBus
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    have hEffPins : ∀ t < k, SiliconFunctionalPins (effIn t) :=
      fun t ht => (siliconFunctionalPins_feedChipRams18 (ramTrace t) (inputs t)).mpr (hPins t ht)
    obtain ⟨hSt, hOut⟩ := siliconStepEquiv_trace hStep hInit effIn k hEffPins
    let inputsMbox := fun j => feedMboxToBaochip1x (ramTrace j).mbox (inputs j)
    let qTrace : Nat → CoreWithRams Baochip1xState.interp :=
      fun t => (qBaochip1xSiliconWrap.stateAt q0 effIn t, (ramTrace t).cache)
    have hCoreRun : CoreTraceRun qBaochip1xSiliconWrap.stepFn feedRamsToBaochip1x
        projCmdsFromBaochip1xOut inputsMbox qTrace k := by
      intro t ht
      have hEffAt : feedRamsToBaochip1x (ramTrace t).cache (inputsMbox t) = effIn t :=
        (feedChipRams18_eq_feedCache_feedMbox (ramTrace t) (inputs t)).symm
      have hSiStep := hSiRun t ht
      rw [← hOut t ht, projChipRams18Cmd_of_projSiliconOut] at hSiStep
      refine ⟨?_, ?_⟩
      · change qBaochip1xSiliconWrap.stateAt q0 effIn (t + 1) =
          (qBaochip1xSiliconWrap.stepFn (qBaochip1xSiliconWrap.stateAt q0 effIn t)
            (feedRamsToBaochip1x (ramTrace t).cache (inputsMbox t))).1
        rw [hEffAt]; rfl
      · change CacheRams16Step
          (projCmdsFromBaochip1xOut (qBaochip1xSiliconWrap.stepFn
            (qBaochip1xSiliconWrap.stateAt q0 effIn t)
            (feedRamsToBaochip1x (ramTrace t).cache (inputsMbox t))).2)
          (ramTrace t).cache (ramTrace (t + 1)).cache
        rw [hEffAt]
        exact hSiStep.1
    obtain ⟨hInvK, hAuxK, evs, hLen, hRvTr⟩ :=
      coreMultiStep_refines_rv32 (baochip1x_refines_rv32_dispatch caveats mem)
        inputsMbox qTrace hInv0 hAux0 hCav k hCoreRun hBus
    exact ⟨hSt k (Nat.le_refl k), hInvK, hAuxK, evs, hLen, hRvTr⟩

/-! ## 7. Universal `I`-Indexed `n`-Trace Property & Hyperproperty Transfer (`<= std3`) -/

/-- Exact inversion lemma: whenever `StatesRelated rmap invBit q a`,
`Baochip1xState.unpack (unapplyRMap bij invBit a) = q`. -/
theorem unpack_unapplyRMap_of_statesRelated
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (bij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool) {q : Baochip1xState.interp}
    {a : BitVec Baochip1xState.size}
    (hRel : StatesRelated rmap invBit q a) :
    Baochip1xState.unpack (unapplyRMap bij invBit a) = q := by
  rw [hRel, unapplyRMap_applyRMap bij invBit, QType.unpack_pack]

/-- **Universal Quartz → Silicon Trace & Hyperproperty Transfer (`<= std3`):**
For ANY index set `I` (`Unit` for 1-trace safety/liveness/SoC datasheet specs; `Bool` for 2-trace
noninterference / constant-time / tenant-isolation hyperproperties), ANY property `P` proved over
`k`-cycle `(qBaochip1xSiliconWrap ⊗ ChipRams18)` traces (all `k` step triples `(st_t, rams_t,
out_t)` plus final `(st_k, rams_k)`) transfers automatically to `(siliconStep ⊗ ChipRams18)`! -/
theorem Baochip1xSiliconCorrectness.transfer_hyperproperty
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    {I : Type} {k : Nat}
    (P : (I → Fin k → Baochip1xState.interp × ChipRams18 × BitVec 2319) →
         (I → Baochip1xState.interp × ChipRams18) → Prop)
    (hQuartz :
      ∀ (q0 : I → Baochip1xState.interp)
        (inputs : I → Nat → Baochip1xSiliconWrapIn.interp)
        (ramTrace : I → Nat → ChipRams18),
      (∀ i (t : Nat), t < k → SiliconFunctionalPins (inputs i t)) →
      (∀ i, QuartzWithRams18Run (q0 i) (inputs i) (ramTrace i) k) →
      P (fun i t =>
          let effIn := fun j => feedChipRams18 (ramTrace i j) (inputs i j)
          (qBaochip1xSiliconWrap.stateAt (q0 i) effIn t.val,
           ramTrace i t.val,
           projSiliconOut (qBaochip1xSiliconWrap.outAt (q0 i) effIn t.val)))
        (fun i =>
          let effIn := fun j => feedChipRams18 (ramTrace i j) (inputs i j)
          (qBaochip1xSiliconWrap.stateAt (q0 i) effIn k, ramTrace i k))) :
    ∀ (a0 : I → BitVec Baochip1xState.size)
      (inputs : I → Nat → Baochip1xSiliconWrapIn.interp)
      (ramTrace : I → Nat → ChipRams18),
      (∀ i (t : Nat), t < k → SiliconFunctionalPins (inputs i t)) →
      (∀ i, SiliconWithRams18Run siliconStep (a0 i) (inputs i) (ramTrace i) k) →
      let bij := Classical.choice hCert.bijection.2.2
      P (fun i t =>
          let effIn := fun j => feedChipRams18 (ramTrace i j) (inputs i j)
          (Baochip1xState.unpack
            (unapplyRMap bij invBit (siliconStateAt siliconStep (a0 i) effIn t.val)),
           ramTrace i t.val,
           siliconOutAt siliconStep (a0 i) effIn t.val))
        (fun i =>
          let effIn := fun j => feedChipRams18 (ramTrace i j) (inputs i j)
          (Baochip1xState.unpack
            (unapplyRMap bij invBit (siliconStateAt siliconStep (a0 i) effIn k)),
           ramTrace i k)) := by
  classical
  intro a0 inputs ramTrace hPins hSiRuns
  let bij := Classical.choice hCert.bijection.2.2
  have hEx : ∀ i : I, ∃ q0 : Baochip1xState.interp,
      QuartzWithRams18Run q0 (inputs i) (ramTrace i) k ∧
      (∀ t ≤ k,
        let effIn := fun j => feedChipRams18 (ramTrace i j) (inputs i j)
        StatesRelated rmap invBit
          (qBaochip1xSiliconWrap.stateAt q0 effIn t)
          (siliconStateAt siliconStep (a0 i) effIn t)) ∧
      (∀ t < k,
        let effIn := fun j => feedChipRams18 (ramTrace i j) (inputs i j)
        projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t) =
          siliconOutAt siliconStep (a0 i) effIn t) := by
    intro i
    obtain ⟨q0, _, hEq⟩ := hCert.multiClockChip18Equiv (a0 i) (ramTrace i 0)
    obtain ⟨hIff, hSt, hOut⟩ := hEq (inputs i) (ramTrace i) k rfl (hPins i)
    exact ⟨q0, hIff.mp (hSiRuns i), hSt, hOut⟩
  let q0 : I → Baochip1xState.interp := fun i => (hEx i).choose
  have hQSpec : ∀ i, _ := fun i => (hEx i).choose_spec
  have hP := hQuartz q0 inputs ramTrace hPins (fun i => (hQSpec i).1)
  have hStepEq :
      (fun i (t : Fin k) =>
        let effIn := fun j => feedChipRams18 (ramTrace i j) (inputs i j)
        (qBaochip1xSiliconWrap.stateAt (q0 i) effIn t.val,
         ramTrace i t.val,
         projSiliconOut (qBaochip1xSiliconWrap.outAt (q0 i) effIn t.val))) =
      (fun i (t : Fin k) =>
        let effIn := fun j => feedChipRams18 (ramTrace i j) (inputs i j)
        (Baochip1xState.unpack
          (unapplyRMap bij invBit (siliconStateAt siliconStep (a0 i) effIn t.val)),
         ramTrace i t.val,
         siliconOutAt siliconStep (a0 i) effIn t.val)) := by
    funext i t
    obtain ⟨_, hStI, hOutI⟩ := hQSpec i
    have hRel := hStI t.val (Nat.le_of_lt t.isLt)
    have hOut := hOutI t.val t.isLt
    have hUnp := (unpack_unapplyRMap_of_statesRelated bij invBit hRel).symm
    exact Prod.ext hUnp (Prod.ext rfl hOut)
  have hFinalEq :
      (fun i =>
        let effIn := fun j => feedChipRams18 (ramTrace i j) (inputs i j)
        (qBaochip1xSiliconWrap.stateAt (q0 i) effIn k, ramTrace i k)) =
      (fun i =>
        let effIn := fun j => feedChipRams18 (ramTrace i j) (inputs i j)
        (Baochip1xState.unpack
          (unapplyRMap bij invBit (siliconStateAt siliconStep (a0 i) effIn k)),
         ramTrace i k)) := by
    funext i
    obtain ⟨_, hStI, _⟩ := hQSpec i
    have hRel := hStI k (Nat.le_refl k)
    exact Prod.ext (unpack_unapplyRMap_of_statesRelated bij invBit hRel).symm rfl
  rw [hStepEq, hFinalEq] at hP
  exact hP

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec

end
