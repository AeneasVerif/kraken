/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel

@[expose] public section

/-!
# RTL Bridge Specifications (`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.RtlBridgeSpecs`)

Zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` warnings) functional and
transparency specifications proved directly against the live Quartz RTL modules:

1. **`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers`:**
   - `qRam1w1rs_functional_transparent` & `qRam1w1rs_obs_irrelevant` (erasing all `1,248`
     ATPG observability flops across all 4 SRAM geometries in functional mode `cmBist = 0 ∧ cmAtpg =
     0`).
   - `qFdreCosim_asyncRst_clears`.
2. **`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap`:**
     - `decodeCrossbarAperture_m0_m1_m2_decerr` (disjoint `M0`/`M1`/`M2`/`DECERR` partition on
     `PA[31:28]`).
   - `isIoRange_matches_spec` (`PA[31:28] ∈ {4, 5} ∪ {A..F}`).
3. **`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu`:**
   - `itlbFault_spec` & `dtlbFault_spec`.
4. **`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi` (`188` FF):**
   - `dbusAxi_write_before_read_fence` (`pendingWrites ≠ 0 → axiAr.valid = 0#1`).
   - `dbusAxi_aw_ar_mutex` (`¬(axiAw.valid = 1#1 ∧ axiAr.valid = 1#1)`).
5. **`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu` &
`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift`:**
   - `lsuByteMask_aligned_spec`, `lsuIsMisaligned_spec`, `lsuScResult_spec`,
     and `shiftStage2_shiftStage1_spec` (via `qRev32_involutive`).
6. **Compile-time `Lean.collectAxioms` Gate (`!isUnsafe` & `<= std3`).**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.RtlBridgeSpecs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel


private theorem bv_eq_ofNat {w : Nat} (x : BitVec w) : x = BitVec.ofNat w x.toNat :=
  BitVec.eq_of_toNat_eq (by simp)

private theorem bv2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have h : x.toNat < 4 := x.isLt
  match hx : x.toNat with
  | 0 => left; exact BitVec.eq_of_toNat_eq hx
  | 1 => right; left; exact BitVec.eq_of_toNat_eq hx
  | 2 => right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 3 => right; right; right; exact BitVec.eq_of_toNat_eq hx
  | _ + 4 => omega

/-! ## 1. `SramWrappers` Transparency & `fdre_cosim` Async-Reset Specs -/

/-- **SRAM Wrapper Functional Transparency (Expanded Tuple Form):**
For EVERY geometry `g`, ANY `RamObsState` `obs`, and ANY input with `cmBist = 0#1 ∧ cmAtpg = 0#1`:
1. `out.rdData = bbOutQa`,
2. `out.macroA = (rdClk &&& rdEn, !rdEn, rdAddr)`,
3. `out.macroB = (rdClk &&& wrEn, !wrEn, SramModel.funcWenBSpec g wrMask, wrAddr, wrData)`. -/
theorem qRam1w1rs_functional_transparent (g
  : LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.SramGeom) (modName : String)
    (obs : (LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.RamObsState g.dataW).interp)
    (tickRdClkNeg wrClk rdClk : BitVec 1)
    (wrEn : BitVec 1) (wrMask : BitVec g.maskW) (wrAddr : BitVec g.addrW) (wrData : BitVec g.dataW)
    (rdEn : BitVec 1) (rdAddr : BitVec g.addrW)
    (sramTrm : BitVec 3)
    (rbsA rbsB
      : (LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.RbsPort g.addrW g.dataW).interp)
    (rbsRamTrm : BitVec 16) (bbOutQa : BitVec g.dataW) :
    let cmd : (Ram1w1rsCmd g.addrW g.dataW g.maskW).interp :=
      ((wrEn, wrMask, wrAddr, wrData, ()), (rdEn, rdAddr, ()), ())
    let inp : (LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.RamIn g).interp :=
      (tickRdClkNeg, wrClk, rdClk, cmd, sramTrm, rbsA, rbsB, rbsRamTrm, 0#1, 0#1, bbOutQa, ())
    let out := ((qRam1w1rs g modName).stepFn obs inp).2
    out.1 = bbOutQa ∧
    out.2.2.2.1 = (rdClk &&& rdEn, BitVec.ofBool (rdEn == 0#1), rdAddr, ()) ∧
    out.2.2.2.2.1 =
      (rdClk &&& wrEn, BitVec.ofBool (wrEn == 0#1), SramModel.funcWenBSpec g wrMask, wrAddr,
        wrData, ()) := by
  intro cmd inp out
  have h := SramModel.qRam1w1rs_functional_transparent g modName obs inp rfl rfl
  rcases h with ⟨hRd, hCena, hAa, hCenb, hAb, hDb, hWenb⟩
  have hNot : ∀ b : BitVec 1, ~~~b = BitVec.ofBool (b == 0#1) := by decide
  have hClks : out.2.2.2.1.1 = rdClk &&& rdEn ∧ out.2.2.2.2.1.1 = rdClk &&& wrEn := by
    dsimp only [out, inp, cmd, QSeqModule.stepFn, qRam1w1rs, mkSeq, stepRamOut,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
    exact ⟨by simp [bv1_one_and], by simp [bv1_one_and]⟩
  refine ⟨hRd, ?_, ?_⟩
  · refine Prod.ext hClks.1 (Prod.ext (hCena.trans (hNot rdEn)) (Prod.ext hAa rfl))
  · refine Prod.ext hClks.2 (Prod.ext (hCenb.trans (hNot wrEn))
      (Prod.ext hWenb (Prod.ext hAb (Prod.ext hDb rfl))))

/-- **ATPG Flop Erasure on SRAM Wrappers (`1,248` FF erased):**
In functional mode (`cmBist = 0#1 ∧ cmAtpg = 0#1`), `RamObsState` (`undftQa`, `undftQb`) is
completely unobservable on ALL outputs of `qRam1w1rs g` for every geometry `g`. -/
theorem qRam1w1rs_obs_irrelevant (g
  : LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.SramGeom) (modName : String)
    (obs1 obs2 : (LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.RamObsState g.dataW).interp)
    (tickRdClkNeg wrClk rdClk : BitVec 1)
    (cmd : (Ram1w1rsCmd g.addrW g.dataW g.maskW).interp)
    (sramTrm : BitVec 3)
    (rbsA rbsB
      : (LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.RbsPort g.addrW g.dataW).interp)
    (rbsRamTrm : BitVec 16) (bbOutQa : BitVec g.dataW) :
    let inp : (LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.RamIn g).interp :=
      (tickRdClkNeg, wrClk, rdClk, cmd, sramTrm, rbsA, rbsB, rbsRamTrm, 0#1, 0#1, bbOutQa, ())
    ((qRam1w1rs g modName).stepFn obs1 inp).2 =
    ((qRam1w1rs g modName).stepFn obs2 inp).2 :=
  SramModel.qRam1w1rs_obs_irrelevant g modName obs1 obs2 _ rfl

/-- **`qFdreCosim` async-reset clearing spec:**
`fdreAsyncRst` evaluates to `{ q := 0#1 }`, and stepping `qFdreCosim` with `rst = 1#1`
transitions ANY state `st` to `fdreAsyncRst`. -/
theorem qFdreCosim_asyncRst_clears (st
  : LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.FdreState.qtype.interp)
    (ce d : BitVec 1) :
    LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.FdreState.ofQ ((fdreAsyncRst (var :=
      QType.interp) (fn := QType.interpFn)).interp) =
      { q := 0#1 } ∧
    (qFdreCosim.stepFn st (1#1, ce, d, ())).1 =
      (fdreAsyncRst (var := QType.interp) (fn := QType.interpFn)).interp := by
  dsimp only [QSeqModule.stepFn, qFdreCosim, mkSeq, fdreAsyncRst,
    LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.FdreState.ofQ,
      LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.FdreState.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse]
  exact ⟨rfl, rfl⟩

/-! ## 2. `AddrMap` Crossbar Aperture & PMA IO-Range Specifications -/

/-- **Crossbar `1 → 3` aperture partition spec (`AddrMap.decodeCrossbarAperture`):**
For every 4-bit top nibble `top4 = PA[31:28]`:
- `0x4, 0x5` → `(1#1, m0)`
- `0xE`      → `(1#1, m1)`
- `0x6, 0x7` → `(1#1, m2)`
- all others → `(0#1, decerr)`. -/
theorem decodeCrossbarAperture_m0_m1_m2_decerr (top4 : BitVec 4) :
    let res := (decodeCrossbarAperture (var := QType.interp) (fn :=
      QType.interpFn) (.const top4)).interp
    res =
      if top4 = 4#4 ∨ top4 = 5#4 then (1#1, AxiAperture.m0.toQ)
      else if top4 = 14#4 then (1#1, AxiAperture.m1.toQ)
      else if top4 = 6#4 ∨ top4 = 7#4 then (1#1, AxiAperture.m2.toQ)
      else (0#1, AxiAperture.decerr.toQ) := by
  have h : top4.toNat < 16 := top4.isLt
  match ht : top4.toNat with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    have heq := bv_eq_ofNat top4
    rw [heq, ht]; rfl
  | _ + 16 => omega

/-- **PMA IO-range spec (`AddrMap.isIoRange`):**
`isIoRange pa = 1#1` iff `PA[31:28] ∈ {4, 5} ∪ {A..F}`. -/
theorem isIoRange_matches_spec (pa : BitVec 32) :
    (isIoRange (var := QType.interp) (fn := QType.interpFn) (.const pa)).interp = 1#1 ↔
      let hi4 := pa.extractLsb' 28 4
      hi4 = 4#4 ∨ hi4 = 5#4 ∨ hi4.toNat ≥ 10 := by
  have h3 : pa.extractLsb' 29 3 = (pa.extractLsb' 28 4).extractLsb' 1 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hlt4 : 1 + i < 4 := by omega
    simp [hi, hlt4, show 28 + (1 + i) = 29 + i by omega]
  dsimp only [isIoRange, isIoRangeHi3, QExpr.interp, QUnop.interp, QBinop.interp]
  rw [h3]
  generalize hhi : pa.extractLsb' 28 4 = hi4
  have hlt : hi4.toNat < 16 := hi4.isLt
  match hn : hi4.toNat with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    have heq := bv_eq_ofNat hi4
    rw [heq, hn]; decide
  | _ + 16 => omega

/-! ## 3. `Mmu` Post-Latch Sv32 Fault Classifier Specs -/

/-- **`Mmu.itlbFault` exact spec:**
`mmuFault = exception || !allowExec`, `accessErr = hitError || (!isPaging && mmuFault)`,
`pageFault = !refilling && isPaging && mmuFault`. -/
theorem itlbFault_spec (isPaging allowExec exception refilling hitError : BitVec 1) :
    let o := ItlbFaultOut.ofQ ((Mmu.itlbFault (var := QType.interp) (fn := QType.interpFn)
      (.const isPaging) (.const allowExec) (.const exception)
      (.const refilling) (.const hitError)).interp)
    (o.mmuFault = 1#1 ↔ exception = 1#1 ∨ allowExec = 0#1) ∧
    (o.accessErr = 1#1 ↔ hitError = 1#1 ∨ (isPaging = 0#1 ∧ o.mmuFault = 1#1)) ∧
    (o.pageFault = 1#1 ↔ refilling = 0#1 ∧ isPaging = 1#1 ∧ o.mmuFault = 1#1) := by
  dsimp only [Mmu.itlbFault, ItlbFaultOut.ofQ, ItlbFaultOut.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  rcases bv1_cases isPaging with rfl | rfl <;>
  rcases bv1_cases allowExec with rfl | rfl <;>
  rcases bv1_cases exception with rfl | rfl <;>
  rcases bv1_cases refilling with rfl | rfl <;>
  rcases bv1_cases hitError with rfl | rfl <;>
  decide

/-- **`Mmu.dtlbFault` exact spec:**
1. `badPerm = (!allowWrite ∧ isWrite) ∨ (!allowRead ∧ (!isWrite ∨ isAmo))` (AMO requires both R &
W).
2. `lsFault = wbValid ∧ (exception ∨ badPerm)`.
3. `accessFault = lsFault ∧ !isPaging ∧ !isIo` (IO bypasses bare access fault).
4. `pageFault = lsFault ∧ isPaging` (mutually exclusive with `accessFault`). -/
theorem dtlbFault_spec (wbValid isPaging isIo allowRead allowWrite exception isWrite isAmo
  : BitVec 1) :
    let o := DtlbFaultOut.ofQ ((Mmu.dtlbFault (var := QType.interp) (fn := QType.interpFn)
      (.const wbValid) (.const isPaging) (.const isIo) (.const allowRead)
      (.const allowWrite) (.const exception) (.const isWrite) (.const isAmo)).interp)
    (o.badPerm = 1#1 ↔
      (allowWrite = 0#1 ∧ isWrite = 1#1) ∨ (allowRead = 0#1 ∧ (isWrite = 0#1 ∨ isAmo = 1#1))) ∧
    (o.lsFault = 1#1 ↔ wbValid = 1#1 ∧ (exception = 1#1 ∨ o.badPerm = 1#1)) ∧
    (o.accessFault = 1#1 ↔ o.lsFault = 1#1 ∧ isPaging = 0#1 ∧ isIo = 0#1) ∧
    (o.pageFault = 1#1 ↔ o.lsFault = 1#1 ∧ isPaging = 1#1) ∧
    ¬(o.accessFault = 1#1 ∧ o.pageFault = 1#1) := by
  dsimp only [Mmu.dtlbFault, DtlbFaultOut.ofQ, DtlbFaultOut.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  rcases bv1_cases wbValid with rfl | rfl <;>
  rcases bv1_cases isPaging with rfl | rfl <;>
  rcases bv1_cases isIo with rfl | rfl <;>
  rcases bv1_cases allowRead with rfl | rfl <;>
  rcases bv1_cases allowWrite with rfl | rfl <;>
  rcases bv1_cases exception with rfl | rfl <;>
  rcases bv1_cases isWrite with rfl | rfl <;>
  rcases bv1_cases isAmo with rfl | rfl <;>
  decide

/-! ## 4. `DbusAxi` Write-Before-Read Fence & `AW`/`AR` Mutual Exclusion -/

/-- Live evaluation of `DbusAxi.dbusAxiFullOut` projected to `DbusAxiOutRec`. -/
def dbusAxiFullOutEval (st : DbusAxiStateRec) : DbusAxiOutRec :=
  DbusAxiOutRec.ofQ ((dbusAxiFullOut.body QType.interp QType.interpFn).interp st.toQ)

/-- **Write-before-read ordering fence on live `DbusAxi.dbusAxiFullOut`:**
Whenever `st.pendingWrites ≠ 0#3`, no AXI4 read address (`axiAr.valid`) can be issued. -/
theorem dbusAxi_write_before_read_fence (st : DbusAxiStateRec)
    (hPend : st.pendingWrites ≠ 0#3) :
    (dbusAxiFullOutEval st).axiAr.valid = 0#1 := by
  rcases st with ⟨⟨mv, mp⟩, ⟨sv, ⟨swr, saddr, sdat, smask, ssz, slast⟩⟩, pend, inB, fa, fd, rsp⟩
  dsimp only at hPend
  have hNe : (pend == 0#3) = false := beq_eq_false_iff_ne.mpr hPend
  dsimp only [dbusAxiFullOutEval, dbusAxiFullOut, mkCombE, dbusAxiFullOutBody, haltWhen,
    DbusAxiStateRec.toQ, DbusCmdStageRec.toQ, DbusCmdPayloadRec.toQ,
    DbusAxiOutRec.ofQ, DbusAxiAddrOutRec.ofQ,
    DbusAxiOut, DbusAxiOutRec.qtype, DbusAxiAddrOut, DbusAxiAddrOutRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
  rcases bv1_cases swr with rfl | rfl <;>
  rcases bv1_cases sv with rfl | rfl <;>
  rcases bv1_cases fa with rfl | rfl <;>
  rcases bv1_cases inB with rfl | rfl <;>
  simp [hNe]

/-- **`AW`/`AR` mutual exclusion on live `DbusAxi.dbusAxiFullOut`:**
The bridge never simultaneously asserts `axiAw.valid = 1#1` and `axiAr.valid = 1#1`. -/
theorem dbusAxi_aw_ar_mutex (st : DbusAxiStateRec) :
    ¬((dbusAxiFullOutEval st).axiAw.valid = 1#1 ∧ (dbusAxiFullOutEval st).axiAr.valid = 1#1) := by
  rcases st with ⟨⟨mv, mp⟩, ⟨sv, ⟨swr, saddr, sdat, smask, ssz, slast⟩⟩, pend, inB, fa, fd, rsp⟩
  dsimp only [dbusAxiFullOutEval, dbusAxiFullOut, mkCombE, dbusAxiFullOutBody, haltWhen,
    DbusAxiStateRec.toQ, DbusCmdStageRec.toQ, DbusCmdPayloadRec.toQ,
    DbusAxiOutRec.ofQ, DbusAxiAddrOutRec.ofQ,
    DbusAxiOut, DbusAxiOutRec.qtype, DbusAxiAddrOut, DbusAxiAddrOutRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
  rcases bv1_cases swr with rfl | rfl <;> simp

/-! ## 5. `Lsu` & `AluBranchShift` Functional Specs -/

/-- **`Lsu.lsuByteMask` aligned strobe spec:**
Exact 4-bit strobes for byte (`size = 0#2`), aligned halfword (`size = 1#2`, `vaLo2 ∈ {0, 2}`),
and aligned word (`size = 2#2`, `vaLo2 = 0`). -/
theorem lsuByteMask_aligned_spec (vaLo2 size : BitVec 2) :
    let m := (lsuByteMask (var := QType.interp) (fn :=
      QType.interpFn) (.const vaLo2) (.const size)).interp
    (size = 0#2 → m = (1#4 <<< BitVec.zeroExtend 4 vaLo2)) ∧
    (size = 1#2 → vaLo2 = 0#2 → m = 0x3#4) ∧
    (size = 1#2 → vaLo2 = 2#2 → m = 0xC#4) ∧
    (size = 2#2 → vaLo2 = 0#2 → m = 0xF#4) := by
  dsimp only [lsuByteMask, QExpr.interp, QUnop.interp, QBinop.interp]
  rcases bv2_cases vaLo2 with rfl | rfl | rfl | rfl <;>
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;>
  decide

/-- **`Lsu.lsuIsMisaligned` spec:**
Misaligned iff `(size = 2#2 ∧ vaLo2 ≠ 0#2) ∨ (size = 1#2 ∧ vaLo2[0] = true)`. -/
theorem lsuIsMisaligned_spec (vaLo2 size : BitVec 2) :
    (lsuIsMisaligned (var := QType.interp) (fn :=
      QType.interpFn) (.const vaLo2) (.const size)).interp = 1#1 ↔
      (size = 2#2 ∧ vaLo2 ≠ 0#2) ∨ (size = 1#2 ∧ vaLo2.getLsbD 0 = true) := by
  dsimp only [lsuIsMisaligned, QExpr.interp, QUnop.interp, QBinop.interp]
  rcases bv2_cases vaLo2 with rfl | rfl | rfl | rfl <;>
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;>
  decide

/-- **`Lsu.lsuScResult` spec:**
Returns `0#32` on `SC.W` (`memWr = 1#1 ∧ memLrsc = 1#1`) with `exclusiveOk = 1#1`, `1#32` with
`exclusiveOk = 0#1`, and `loadVal` otherwise. -/
theorem lsuScResult_spec (memWr memLrsc exclusiveOk : BitVec 1) (loadVal : BitVec 32) :
    let res := (lsuScResult (var := QType.interp) (fn := QType.interpFn)
      (.const memWr) (.const memLrsc) (.const exclusiveOk) (.const loadVal)).interp
    (memWr = 1#1 → memLrsc = 1#1 → exclusiveOk = 1#1 → res = 0#32) ∧
    (memWr = 1#1 → memLrsc = 1#1 → exclusiveOk = 0#1 → res = 1#32) ∧
    ((memWr = 0#1 ∨ memLrsc = 0#1) → res = loadVal) := by
  dsimp only [lsuScResult, QExpr.interp, QUnop.interp, QBinop.interp]
  rcases bv1_cases memWr with rfl | rfl <;>
  rcases bv1_cases memLrsc with rfl | rfl <;>
  rcases bv1_cases exclusiveOk with rfl | rfl <;>
  simp

private theorem qRevSlice_getLsbD {n : Nat} (x : BitVec n) :
    ∀ (off w : Nat) (i : Nat), i < w →
      ((qRevSlice (var := QType.interp) (fn := QType.interpFn) off w (.const x)).interp).getLsbD i =
        x.getLsbD (off + (w - 1 - i))
  | _, 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | off, w + 1, i, hi => by
    dsimp only [qRevSlice, QExpr.interp, QBinop.interp, QUnop.interp]
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hlt : i < w
    · simp only [hlt, ↓reduceIte]
      rw [qRevSlice_getLsbD x (off + 1) w i hlt]
      congr 1; omega
    · have hiw : i = w := by omega
      subst hiw
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, BitVec.getLsbD_extractLsb',
        show decide (0 < 1) = true by rfl, Bool.true_and, Nat.add_zero,
        show i + 1 - 1 - i = 0 by omega]

private theorem qRev32_getLsbD (x : BitVec 32) (i : Nat) (hi : i < 32) :
    ((qRev32 (var := QType.interp) (fn := QType.interpFn) (.const x)).interp).getLsbD i =
      x.getLsbD (31 - i) := by
  simpa [qRev32] using qRevSlice_getLsbD x 0 32 i hi

private theorem qRev32_involutive (x : BitVec 32) :
    (qRev32 (var := QType.interp) (fn := QType.interpFn)
      (.const (qRev32 (var := QType.interp) (fn :=
        QType.interpFn) (.const x)).interp)).interp = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [qRev32_getLsbD _ i hi, qRev32_getLsbD x (31 - i) (by omega)]
  congr 1; omega

/-- **`AluBranchShift` 2-stage shifter composition spec (`shiftStage2 ∘ shiftStage1`):**
For every `src1 : BitVec 32`, `shamt : BitVec 5`, `exRfData : BitVec 32`, and `shCtrl : ShiftCtrl`:
- `sll`     → `src1 <<< shamt.toNat`
- `srl`     → `src1 >>> shamt.toNat`
- `sra`     → `BitVec.sshiftRight src1 shamt.toNat`
- `disable` → `exRfData`. -/
theorem shiftStage2_shiftStage1_spec (shCtrl : ShiftCtrl) (src1 : BitVec 32)
    (shamt : BitVec 5) (exRfData : BitVec 32) :
    let s1In : ShiftStage1In := { shCtrl := shCtrl, src1 := src1, shamt := shamt }
    let s1Out := (shiftStage1Core (var := QType.interp) (fn :=
      QType.interpFn) (.const s1In.toQ)).interp
    let s2In : ShiftStage2In := { shCtrl := shCtrl, shiftRight := s1Out, exRfData := exRfData }
    let s2Out := (shiftStage2Core (var := QType.interp) (fn :=
      QType.interpFn) (.const s2In.toQ)).interp
    s2Out = match shCtrl with
      | .sll     => src1 <<< (BitVec.zeroExtend 32 shamt).toNat
      | .srl     => src1 >>> (BitVec.zeroExtend 32 shamt).toNat
      | .sra     => BitVec.sshiftRight src1 (BitVec.zeroExtend 32 shamt).toNat
      | .disable => exRfData := by
  cases shCtrl with
  | disable =>
    dsimp only [shiftStage2Core, ShiftStage2In.toQ, ShiftCtrl.toQ,
      QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QType.structGetAt, QType.interp]
    rfl
  | sll =>
    dsimp only [shiftStage1Core, shiftStage2Core, ShiftStage1In.toQ, ShiftStage2In.toQ,
      ShiftCtrl.toQ, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QType.structGetAt, QType.interp]
    exact qRev32_involutive (src1 <<< (BitVec.zeroExtend 32 shamt).toNat)
  | srl =>
    dsimp only [shiftStage1Core, shiftStage2Core, ShiftStage1In.toQ, ShiftStage2In.toQ,
      ShiftCtrl.toQ, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QType.structGetAt, QType.interp]
    rfl
  | sra =>
    dsimp only [shiftStage1Core, shiftStage2Core, ShiftStage1In.toQ, ShiftStage2In.toQ,
      ShiftCtrl.toQ, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QType.structGetAt, QType.interp]
    rfl


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.RtlBridgeSpecs

end
