/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.FabricM2Base
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

public section

/-!
# Baochip-1x Whole-Chip M2 Fabric Round-Trips & Step Extraction
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.FabricM2`)

Continuation of `FabricM2Base` (100% Kraken-free, `0` `Kraken.*` imports, `<= std3`, `0` `sorry`,
`0` warnings), re-exporting all `FabricM2Base` declarations via `public import`:
- **3D (cont.):** Exact 6-cycle M2 read (`qAxiCrossbar_m2_read_single_roundtrip`) and 7-cycle M2
  write (`qAxiCrossbar_m2_write_single_roundtrip`) round-trips restoring `CrossbarM2IdleInv`.
- **3E:** Whole-SoC & whole-chip core + M2 fabric step extraction (`baochip1x_step_core_and_m2`,
  `baochip1x_m2_{r,b}Resp_forward`).
- **4:** Axiom hygiene audit (`#guard_msgs in #print axioms`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open LeanQbe.T.Examples.Quartz LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.AxiFabricSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec

/-- Construct a `Bao1xBusCmd` for an isolated Read crossbar cycle (no write activity). -/
def rdBusCmd (rdOut : CrossbarRdOut.qtype.interp) : Bao1xBusCmd :=
  let m2Ar := qvec3Get qget(rdOut.mAr.ports) ⟨2, by decide⟩
  { ibusCmdValid := 0#1, ibusCmdAddr := 0#32, awValid := 0#1, awAddr := 0#32, awId := 0#1
  , wValid := 0#1, wData := 0#32, wStrb := 0#4, bReady := 0#1
  , arValid := qget(m2Ar.valid), arAddr := qget(m2Ar.payload.addr)
  , arLen := qget(m2Ar.payload.len), arId := qget(m2Ar.payload.id)
  , rReady := qvec3Get qget(rdOut.mRready) ⟨2, by decide⟩ }

/-- Construct a `Bao1xBusCmd` for an isolated Write crossbar cycle (no read activity). -/
def wrBusCmd (wrOut : CrossbarWrOut.qtype.interp) : Bao1xBusCmd :=
  let m2Aw := qvec3Get qget(wrOut.mAw.ports) ⟨2, by decide⟩
  let m2W  := qvec3Get qget(wrOut.mWb.w) ⟨2, by decide⟩
  { ibusCmdValid := 0#1, ibusCmdAddr := 0#32
  , awValid := qget(m2Aw.valid), awAddr := qget(m2Aw.payload.addr), awId := qget(m2Aw.payload.id)
  , wValid := qget(m2W.valid), wData := qget(m2W.payload.data), wStrb := qget(m2W.payload.strb)
  , bReady := qvec3Get qget(wrOut.mWb.bready) ⟨2, by decide⟩
  , arValid := 0#1, arAddr := 0#32, arLen := 0#8, arId := 0#1, rReady := 0#1 }

private theorem envStep_rd_cases (e : Bao1xBusEnvState) (out : CrossbarRdOut.qtype.interp) :
    let _m2 := qvec3Get qget(out.mAr.ports) ⟨2, by decide⟩
    let e' := e.step (rdBusCmd out)
    (e.rValid = 0#1 → qget(_m2.valid) = 0#1 → e'.rValid = 0#1 ∧ e'.extMem = e.extMem) ∧
    (e.rValid = 0#1 → qget(_m2.valid) = 1#1 →
      e'.rValid = 1#1 ∧ e'.rData = e.extMem.readWord32 (wordAlign32 qget(_m2.payload.addr)) ∧
      e'.rRem = qget(_m2.payload.len) ∧ e'.rId = qget(_m2.payload.id) ∧ e'.extMem = e.extMem) ∧
    (e.rValid = 1#1 → qvec3Get qget(out.mRready) ⟨2, by decide⟩ = 0#1 →
      e'.rValid = 1#1 ∧ e'.rData = e.rData ∧ e'.rRem = e.rRem ∧ e'.rId = e.rId ∧
      e'.extMem = e.extMem) ∧
    (e.rValid = 1#1 → e.rRem = 0#8 → qvec3Get qget(out.mRready) ⟨2, by decide⟩ = 1#1 →
      qget(_m2.valid) = 0#1 → e'.rValid = 0#1 ∧ e'.extMem = e.extMem) := by
  dsimp only [rdBusCmd, Bao1xBusEnvState.step]
  generalize qget((qvec3Get qget(out.mAr.ports) ⟨2, by decide⟩) .valid) = mv
  generalize qvec3Get qget(out.mRready) ⟨2, by decide⟩ = rr
  refine ⟨fun h1 h2 => by simp [h1, h2], fun h1 h2 => by simp [h1, h2],
          fun h1 h2 => by simp [h1, h2], fun h1 h2 h3 h4 => by simp [h1, h2, h3, h4]⟩

private theorem envStep_wr_cases (e : Bao1xBusEnvState) (out : CrossbarWrOut.qtype.interp) :
    let _aw := qvec3Get qget(out.mAw.ports) ⟨2, by decide⟩
    let _w  := qvec3Get qget(out.mWb.w) ⟨2, by decide⟩
    let e'  := e.step (wrBusCmd out)
    (e.awPending = false → e.bValid = 0#1 → qget(_aw.valid) = 0#1 → qget(_w.valid) = 0#1 →
      e'.awPending = false ∧ e'.bValid = 0#1 ∧ e'.extMem = e.extMem) ∧
    (e.awPending = false → e.bValid = 0#1 → qget(_aw.valid) = 1#1 → qget(_w.valid) = 0#1 →
      e'.awPending = true ∧ e'.awAddr = qget(_aw.payload.addr) ∧ e'.awId = qget(_aw.payload.id) ∧
      e'.bValid = 0#1 ∧ e'.extMem = e.extMem) ∧
    (e.awPending = true → qget(_aw.valid) = 0#1 → qget(_w.valid) = 1#1 →
      e'.awPending = false ∧ e'.bValid = 1#1 ∧ e'.bId = e.awId ∧
      e'.extMem = e.extMem.writeMasked32 (wordAlign32 e.awAddr)
        qget(_w.payload.data) qget(_w.payload.strb)) ∧
    (e.awPending = false → e.bValid = 1#1 → qget(_aw.valid) = 0#1 → qget(_w.valid) = 0#1 →
      qvec3Get qget(out.mWb.bready) ⟨2, by decide⟩ = 0#1 →
      e'.awPending = false ∧ e'.bValid = 1#1 ∧ e'.bId = e.bId ∧ e'.extMem = e.extMem) ∧
    (e.awPending = false → e.bValid = 1#1 → qget(_aw.valid) = 0#1 → qget(_w.valid) = 0#1 →
      qvec3Get qget(out.mWb.bready) ⟨2, by decide⟩ = 1#1 →
      e'.awPending = false ∧ e'.bValid = 0#1 ∧ e'.extMem = e.extMem) := by
  dsimp only [wrBusCmd, Bao1xBusEnvState.step]
  generalize qget((qvec3Get qget(out.mAw.ports) ⟨2, by decide⟩) .valid) = awv
  generalize qget((qvec3Get qget(out.mWb.w) ⟨2, by decide⟩) .valid) = wv
  generalize qvec3Get qget(out.mWb.bready) ⟨2, by decide⟩ = br
  refine ⟨fun h1 h2 h3 h4 => by simp [h1, h2, h3, h4],
          fun h1 h2 h3 h4 => by simp [h1, h2, h3, h4],
          fun h1 h2 h3 => by simp [h1, h2, h3],
          fun h1 h2 h3 h4 h5 => by simp [h1, h2, h3, h4, h5],
          fun h1 h2 h3 h4 h5 => by simp [h1, h2, h3, h4, h5]⟩

private theorem mkAddrSt_projs (st sa ma : BitVec 1) (ms : AxiAperture.qtype.interp)
    (dec rc : BitVec 1) (tc : BitVec 5) (t0id : BitVec 1) (t0m : AxiAperture.qtype.interp)
    (t0c : BitVec 5) (t1id : BitVec 1) (t1m : AxiAperture.qtype.interp) (t1c : BitVec 5) :
    let _a := mkAddrSt st sa ma ms dec rc tc t0id t0m t0c t1id t1m t1c
    qget(_a.ctrl.mAvalid) = ma ∧ qget(_a.ctrl.sAready) = sa ∧
    qget(_a.ctrl.mSelect) = ms ∧ qget(_a.ctrl.mRcValid) = rc ∧
    qget(_a.ctrl.mDecerr) = dec :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem rd_m2_single_cycles
    (aId aL aU t0id t1id ge0 ge1 ge2 sr0 sr1 sr2 : BitVec 1)
    (aAddr : BitVec 32) (hTop : aAddr.extractLsb' 28 4 = 6#4 ∨ aAddr.extractLsb' 28 4 = 7#4)
    (cMSel t0m t1m : AxiAperture.qtype.interp) (rGe : BitVec 2) (rMk : BitVec 3)
    (dRid dRlast : BitVec 1) (dLen : BitVec 8)
    (p0a p1a p2a : AxiAddrPayload.qtype.interp)
    (ar0 rid0 : BitVec 1) (rr0 : AxiResp.qtype.interp) (rl0 ru0 ar1 rid1 : BitVec 1)
    (rr1 : AxiResp.qtype.interp) (rl1 ru1 : BitVec 1) (rd0d rd1d : BitVec 32)
    (aSz3 : BitVec 3) (aB2 : AxiBurst.qtype.interp) (aC4 aQ4 : BitVec 4) (aP3 : BitVec 3)
    (e0 : Bao1xBusEnvState) (he0 : e0.rValid = 0#1) :
    let sA : AxiSlaveAddrChan.qtype.interp :=
      (aId, aAddr, 0#8, aSz3, aB2, aL, aC4, aP3, aQ4, aU, 1#1, ())
    let sI : AxiSlaveAddrChan.qtype.interp :=
      (aId, aAddr, 0#8, aSz3, aB2, aL, aC4, aP3, aQ4, aU, 0#1, ())
    let p0' : AxiMasterRdIn.qtype.interp := (ar0, rid0, rd0d, rr0, rl0, ru0, 0#1, ())
    let p1' : AxiMasterRdIn.qtype.interp := (ar1, rid1, rd1d, rr1, rl1, ru1, 0#1, ())
    let mkMR (e : Bao1xBusEnvState) : AxiMasterRdInArray3.qtype.interp :=
      (qv3 p0' p1' e.m2RdIn, ())
    let a0 := mkAddrSt 0#1 0#1 0#1 cMSel 0#1 0#1 0#5 t0id t0m 0#5 t1id t1m 0#5
    let a1 := mkAddrSt 1#1 0#1 1#1 AxiAperture.m2.toQ 0#1 0#1 1#5 aId AxiAperture.m2.toQ
      1#5 t1id t1m 0#5
    let a3 := mkAddrSt 0#1 1#1 0#1 AxiAperture.m2.toQ 0#1 0#1 1#5 aId AxiAperture.m2.toQ
      1#5 t1id t1m 0#5
    let a4 := mkAddrSt 0#1 0#1 0#1 AxiAperture.m2.toQ 0#1 0#1 1#5 aId AxiAperture.m2.toQ
      1#5 t1id t1m 0#5
    let a6 := mkAddrSt 0#1 0#1 0#1 AxiAperture.m2.toQ 0#1 0#1 0#5 aId AxiAperture.m2.toQ
      0#5 t1id t1m 0#5
    let dec := mkRdDec dRid dRlast 0#1 dLen
    let payA := mkAddrPay sA aId
    let payI := mkAddrPay sI aId
    let q0 := if (sr0 != 0#1) = true then mkAddrPay sA (BitVec.ofBool (ge0 == 0#1) &&& aId) else p0a
    let q1 := if (sr1 != 0#1) = true then mkAddrPay sA (BitVec.ofBool (ge1 == 0#1) &&& aId) else p1a
    let q2 := if (sr2 != 0#1) = true then mkAddrPay sA (BitVec.ofBool (ge2 == 0#1) &&& aId) else p2a
    let st0 := mkRdSt a0 (mkArb4 0#4 0#1 rGe rMk) dec
      (mkRdM 0#3 0#1 0#1 ge0 p0a 0#1 sr0) (mkRdM 0#3 0#1 0#1 ge1 p1a 0#1 sr1)
      (mkRdM 0#3 0#1 0#1 ge2 p2a 0#1 sr2)
    let st1 := mkRdSt a1 (mkArb4 0#4 0#1 0#2 rMk) dec
      (mkRdM 0#3 0#1 0#1 0#1 q0 0#1 1#1) (mkRdM 0#3 0#1 0#1 0#1 q1 0#1 1#1)
      (mkRdM 0#3 0#1 0#1 0#1 q2 0#1 1#1)
    let st2 := mkRdSt a1 (mkArb4 0#4 0#1 0#2 rMk) dec
      (mkRdM 0#3 0#1 0#1 0#1 payA 0#1 1#1) (mkRdM 0#3 0#1 0#1 0#1 payA 0#1 1#1)
      (mkRdM 0#3 1#1 1#1 0#1 payA 0#1 1#1)
    let st3 := mkRdSt a3 (mkArb4 0#4 0#1 0#2 rMk) dec
      (mkRdM 0#3 0#1 0#1 0#1 payA 0#1 1#1) (mkRdM 0#3 0#1 0#1 0#1 payA 0#1 1#1)
      (mkRdM 1#3 0#1 0#1 0#1 payA 1#1 0#1)
    let st4 := mkRdSt a4 (mkArb4 0#4 0#1 0#2 rMk) dec
      (mkRdM 0#3 0#1 0#1 0#1 payA 0#1 1#1) (mkRdM 0#3 0#1 0#1 0#1 payA 0#1 1#1)
      (mkRdM 1#3 0#1 0#1 0#1 payA 0#1 1#1)
    let st5 := mkRdSt a4 (mkArb4 4#4 1#1 AxiAperture.m2.toQ 4#3) dec
      (mkRdM 0#3 0#1 0#1 0#1 payI 0#1 1#1) (mkRdM 0#3 0#1 0#1 0#1 payI 0#1 1#1)
      (mkRdM 1#3 0#1 0#1 0#1 payI 0#1 1#1)
    let st6 := mkRdSt a6 (mkArb4 0#4 0#1 0#2 4#3) dec
      (mkRdM 0#3 0#1 0#1 0#1 payI 0#1 1#1) (mkRdM 0#3 0#1 0#1 0#1 payI 0#1 1#1)
      (mkRdM 0#3 0#1 0#1 0#1 payI 0#1 1#1)
    (∃ sR0 : AxiRChan.qtype.interp,
      stepCrossbarRdFn st0 0#1 sA 1#1 (mkMR e0) =
        (st1, (0#1, sR0, (qv3 (p0a, 0#1, 0#1, ()) (p1a, 0#1, 0#1, ()) (p2a, 0#1, 0#1, ()), ()),
          qv3 0#1 0#1 0#1, ()))) ∧
    (∀ e, e.rValid = 0#1 → stepCrossbarRdFn st1 0#1 sA 1#1 (mkMR e) =
      (st2, (0#1, (rid0, rd0d, rr0, rl0, 0#1, 0#1, ()),
        (qv3 (q0, 0#1, 0#1, ()) (q1, 0#1, 0#1, ()) (q2, 0#1, 0#1, ()), ()),
        qv3 0#1 0#1 0#1, ()))) ∧
    (∀ e, e.rValid = 0#1 → stepCrossbarRdFn st2 0#1 sA 1#1 (mkMR e) =
      (st3, (0#1, (rid0, rd0d, rr0, rl0, 0#1, 0#1, ()),
        (qv3 (payA, 0#1, 0#1, ()) (payA, 0#1, 0#1, ()) (payA, 0#1, 0#1, ()), ()),
        qv3 0#1 0#1 0#1, ()))) ∧
    (∀ e, e.rValid = 0#1 → stepCrossbarRdFn st3 0#1 sA 1#1 (mkMR e) =
      (st4, (1#1, (rid0, rd0d, rr0, rl0, 0#1, 0#1, ()),
        (qv3 (payA, 0#1, 0#1, ()) (payA, 0#1, 0#1, ()) (payA, 0#1, 1#1, ()), ()),
        qv3 0#1 0#1 0#1, ()))) ∧
    (∀ e, e.rValid = 1#1 → e.rRem = 0#8 → stepCrossbarRdFn st4 0#1 sI 1#1 (mkMR e) =
      (st5, (0#1, (rid0, rd0d, rr0, rl0, 0#1, 0#1, ()),
        (qv3 (payA, 0#1, 0#1, ()) (payA, 0#1, 0#1, ()) (payA, 0#1, 0#1, ()), ()),
        qv3 0#1 0#1 0#1, ()))) ∧
    (∀ e, e.rValid = 1#1 → e.rRem = 0#8 → e.rId = aId → stepCrossbarRdFn st5 0#1 sI 1#1 (mkMR e) =
      (st6, (0#1, (aId, e.rData, AxiResp.okay.toQ, 1#1, 0#1, 1#1, ()),
        (qv3 (payI, 0#1, 0#1, ()) (payI, 0#1, 0#1, ()) (payI, 0#1, 0#1, ()), ()),
        qv3 0#1 0#1 1#1, ()))) := by
  have hBv0 : pack4Bits 0#1 0#1 0#1 0#1 = 0#4 := by decide
  have hBv4 : pack4Bits 0#1 1#1 0#1 0#1 = 4#4 := by decide
  have hM2Eq : ((2#2 : BitVec 2) == 0#2) = false ∧ ((2#2 : BitVec 2) == 1#2) = false ∧
      ((2#2 : BitVec 2) == 2#2) = true ∧ ((2#2 : BitVec 2) == 3#2) = false := by decide
  have hM2Eq : ((2#2 : BitVec 2) == 0#2) = false ∧ ((2#2 : BitVec 2) == 1#2) = false ∧
      ((2#2 : BitVec 2) == 2#2) = true ∧ ((2#2 : BitVec 2) == 3#2) = false ∧
      (2#2 : BitVec 2).extractLsb' 0 1 = 0#1 ∧
      (2#2 : BitVec 2).extractLsb' 1 1 = 1#1 := by decide
  have hM2Ap : (@BEq.beq (BitVec 2) _ AxiAperture.m2.toQ 0#2) = false ∧
      (@BEq.beq (BitVec 2) _ AxiAperture.m2.toQ 1#2) = false ∧
      (@BEq.beq (BitVec 2) _ AxiAperture.m2.toQ 2#2) = true ∧
      (@BEq.beq (BitVec 2) _ AxiAperture.m2.toQ 3#2) = false ∧
      BitVec.extractLsb' 0 1 (AxiAperture.m2.toQ : BitVec 2) = 0#1 ∧
      BitVec.extractLsb' 1 1 (AxiAperture.m2.toQ : BitVec 2) = 1#1 := by decide
  have h02B : (0#2 : BitVec 2).extractLsb' 0 1 = 0#1 ∧
      (0#2 : BitVec 2).extractLsb' 1 1 = 0#1 := by decide
  have h04B : (0#4 : BitVec 4).extractLsb' 2 1 = 0#1 := by decide
  have h44B : (4#4 : BitVec 4).extractLsb' 0 1 = 0#1 ∧ (4#4 : BitVec 4).extractLsb' 1 1 = 0#1 ∧
      (4#4 : BitVec 4).extractLsb' 2 1 = 1#1 ∧ (4#4 : BitVec 4).extractLsb' 3 1 = 0#1 := by decide
  have h01 : ((0#1 : BitVec 1) = 1#1) ↔ False := by decide
  let sA : AxiSlaveAddrChan.qtype.interp :=
    (aId, aAddr, 0#8, aSz3, aB2, aL, aC4, aP3, aQ4, aU, 1#1, ())
  let sI : AxiSlaveAddrChan.qtype.interp :=
    (aId, aAddr, 0#8, aSz3, aB2, aL, aC4, aP3, aQ4, aU, 0#1, ())
  let p0' : AxiMasterRdIn.qtype.interp := (ar0, rid0, rd0d, rr0, rl0, ru0, 0#1, ())
  let p1' : AxiMasterRdIn.qtype.interp := (ar1, rid1, rd1d, rr1, rl1, ru1, 0#1, ())
  have hSaA : qget(sA.valid) = 1#1 ∧ qget(sA.addr) = aAddr ∧ qget(sA.id) = aId := ⟨rfl, rfl, rfl⟩
  have hSaI : qget(sI.valid) = 0#1 ∧ qget(sI.id) = aId := ⟨rfl, rfl⟩
  have hP01 : qget(p0'.arready) = ar0 ∧ qget(p0'.rid) = rid0 ∧ qget(p0'.rdata) = rd0d ∧
      qget(p0'.rresp) = rr0 ∧ qget(p0'.rlast) = rl0 ∧ qget(p0'.ruser) = ru0 ∧
      qget(p0'.rvalid) = 0#1 ∧ qget(p1'.arready) = ar1 ∧ qget(p1'.rid) = rid1 ∧
      qget(p1'.rdata) = rd1d ∧ qget(p1'.rresp) = rr1 ∧ qget(p1'.rlast) = rl1 ∧
      qget(p1'.ruser) = ru1 ∧ qget(p1'.rvalid) = 0#1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hM2In : ∀ e : Bao1xBusEnvState,
      qget(e.m2RdIn.arready) = 1#1 ∧ qget(e.m2RdIn.rid) = e.rId ∧
      qget(e.m2RdIn.rdata) = e.rData ∧ qget(e.m2RdIn.rresp) = AxiResp.okay.toQ ∧
      qget(e.m2RdIn.rlast) = (if e.rRem == 0#8 then 1#1 else 0#1) ∧
      qget(e.m2RdIn.ruser) = 0#1 ∧ qget(e.m2RdIn.rvalid) = e.rValid :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, (stepCrossbarRdFn_decompose _ 0#4 0#1 rGe rMk dRid dRlast 0#1 dLen _ _ _
      0#1 sA 1#1 p0' p1' e0.m2RdIn).trans ?_⟩
    rotate_left 1
    simp only [mkAddrSt_projs, hSaA, hP01, hM2In, he0, quartz_simp]
    rw [rdMasterEval_cases.1, rdMasterEval_cases.1, rdMasterEval_cases.1]
    simp only [ite_self]
    rw [addrRouterEval_cases.2.1 _ _ _ _ _ _ hTop, hBv0, arb4Eval_cases.1]
    simp only [hSaA, h01, quartz_simp, ↓reduceIte]; rfl
  · intro e he
    refine (stepCrossbarRdFn_decompose _ 0#4 0#1 0#2 rMk dRid dRlast 0#1 dLen _ _ _
      0#1 sA 1#1 p0' p1' e.m2RdIn).trans ?_
    dsimp only [QUnop.interp]
    simp only [mkAddrSt_projs, hSaA, hP01, hM2In, he, hM2Ap, quartz_simp]
    rw [rdMasterEval_cases.1, rdMasterEval_cases.1, rdMasterEval_cases.2.1]
    simp only [hSaA, h01, ite_self, quartz_simp]
    rw [addrRouterEval_cases.2.2.1, hBv0, arb4Eval_cases.1]; rfl
  · intro e he
    refine (stepCrossbarRdFn_decompose _ 0#4 0#1 0#2 rMk dRid dRlast 0#1 dLen _ _ _
      0#1 sA 1#1 p0' p1' e.m2RdIn).trans ?_
    dsimp only [QExpr.interp, QUnop.interp]
    simp only [mkAddrSt_projs, hSaA, hP01, hM2In, he, hM2Ap, h02B,
      quartz_simp]
    rw [rdMasterEval_cases.1, rdMasterEval_cases.1, rdMasterEval_cases.2.2.1]
    simp only [hSaA, h01, quartz_simp, ↓reduceIte]
    rw [addrRouterEval_cases.2.2.2.1, hBv0, arb4Eval_cases.1]; rfl
  · intro e he
    refine (stepCrossbarRdFn_decompose _ 0#4 0#1 0#2 rMk dRid dRlast 0#1 dLen _ _ _
      0#1 sA 1#1 p0' p1' e.m2RdIn).trans ?_
    dsimp only [QUnop.interp]
    simp only [mkAddrSt_projs, hSaA, hP01, hM2In, he, quartz_simp]
    rw [rdMasterEval_cases.1, rdMasterEval_cases.1, rdMasterEval_cases.2.2.2.1]
    simp only [hSaA, quartz_simp]
    rw [addrRouterEval_cases.2.2.2.2.1, hBv0, arb4Eval_cases.1]; rfl
  · intro e he hrm
    refine (stepCrossbarRdFn_decompose _ 0#4 0#1 0#2 rMk dRid dRlast 0#1 dLen _ _ _
      0#1 sI 1#1 p0' p1' e.m2RdIn).trans ?_
    dsimp only [QUnop.interp]
    simp only [mkAddrSt_projs, hSaI, hP01, hM2In, he, hrm, h04B,
      quartz_simp, beq_self_eq_true, ↓reduceIte]
    rw [rdMasterEval_cases.1, rdMasterEval_cases.1, rdMasterEval_cases.2.2.2.2.1]
    simp only [hSaI, quartz_simp]
    rw [addrRouterEval_cases.2.2.2.2.2.1, hBv4, hBv0, arb4Eval_cases.2.1]; rfl
  · intro e he hrm hid
    refine (stepCrossbarRdFn_decompose _ 4#4 1#1 2#2 4#3 dRid dRlast 0#1 dLen
      _ _ _ 0#1 sI 1#1 p0' p1' e.m2RdIn).trans ?_
    dsimp only [QExpr.interp, QUnop.interp]
    simp only [mkAddrSt_projs, hSaI, hP01, hM2In, he, hrm, hid, hM2Eq, hM2Ap, h44B,
      quartz_simp, beq_self_eq_true, ↓reduceIte]
    rw [rdMasterEval_cases.1, rdMasterEval_cases.1, rdMasterEval_cases.2.2.2.2.2]
    simp only [hSaI, h01, quartz_simp, ↓reduceIte]
    rw [hBv0, hBv4, arb4Eval_cases.2.2, addrRouterEval_cases.2.2.2.2.2.2]; rfl

/-- **Exact 6-Cycle M2 Single-Beat Read Round-Trip (`qAxiCrossbar_m2_read_single_roundtrip`):**
From ANY `CrossbarRdM2IdleInv rd0` and idle M2 read channel (`env0.rValid = 0#1`) with quiescent
M0/M1 returns (`p0.rvalid = p1.rvalid = 0#1`), holding a single-beat M2 read (`sAr.valid = 1`,
`InM2Addr sAr.addr`, `sAr.len = 0`) across Cycles `0..3` and deasserting on Cycles `4..5`:
- **Cycles 0..2:** `sArready = 0`, `m2Ar.valid = 0`, `sR.valid = 0` (`3`-cycle request pipeline).
- **Cycle 3:** `sArready = 1` & `m2Ar.valid = 1` simultaneously (`addr, len = 0, id`).
- **Cycle 4:** `rArb` arbitrates M2 (`sR.valid = 0, m2Rready = 0`).
- **Cycle 5:** `sR.valid = 1`, `sR.data = env0.extMem.readWord32 (wordAlign32 sAr.addr)`,
  `sR.resp = okay`, `sR.last = 1`, `sR.id = sAr.id`, `m2Rready = 1`, restoring
  `CrossbarRdM2IdleInv` with `e6.rValid = 0`, `e6.extMem = env0.extMem`, M0/M1 quiescent. -/
theorem qAxiCrossbar_m2_read_single_roundtrip
    (rd0 : CrossbarRdState.qtype.interp) (env0 : Bao1xBusEnvState)
    (sAr : AxiSlaveAddrChan.qtype.interp) (p0 p1 : AxiMasterRdIn.qtype.interp)
    (hIdle : CrossbarRdM2IdleInv rd0) (hEnvRdIdle : env0.rValid = 0#1)
    (hVal : qget(sAr.valid) = 1#1) (hLen : qget(sAr.len) = 0#8) (hM2 : InM2Addr qget(sAr.addr))
    (hP0 : qget(p0.rvalid) = 0#1) (hP1 : qget(p1.rvalid) = 0#1) :
    let sArIdle : AxiSlaveAddrChan.qtype.interp := qupd(sAr with valid := 0#1)
    let mkMRd (e : Bao1xBusEnvState) : AxiMasterRdInArray3.qtype.interp :=
      (QVec.cons p0 (QVec.cons p1 (QVec.cons e.m2RdIn QVec.nil)), ())
    let c0 := stepCrossbarRdFn rd0  0#1 sAr     1#1 (mkMRd env0)
    let e1 := env0.step (rdBusCmd c0.2)
    let c1 := stepCrossbarRdFn c0.1 0#1 sAr     1#1 (mkMRd e1)
    let e2 := e1.step (rdBusCmd c1.2)
    let c2 := stepCrossbarRdFn c1.1 0#1 sAr     1#1 (mkMRd e2)
    let e3 := e2.step (rdBusCmd c2.2)
    let c3 := stepCrossbarRdFn c2.1 0#1 sAr     1#1 (mkMRd e3)
    let e4 := e3.step (rdBusCmd c3.2)
    let c4 := stepCrossbarRdFn c3.1 0#1 sArIdle 1#1 (mkMRd e4)
    let e5 := e4.step (rdBusCmd c4.2)
    let c5 := stepCrossbarRdFn c4.1 0#1 sArIdle 1#1 (mkMRd e5)
    let e6 := e5.step (rdBusCmd c5.2)
    qget(c0.2 .sArready) = 0#1 ∧ qget(c1.2 .sArready) = 0#1 ∧ qget(c2.2 .sArready) = 0#1 ∧
    qget((qvec3Get qget(c0.2 .mAr.ports) ⟨2, by decide⟩) .valid) = 0#1 ∧
    qget((qvec3Get qget(c1.2 .mAr.ports) ⟨2, by decide⟩) .valid) = 0#1 ∧
    qget((qvec3Get qget(c2.2 .mAr.ports) ⟨2, by decide⟩) .valid) = 0#1 ∧
    qget(c3.2 .sArready) = 1#1 ∧
    qget((qvec3Get qget(c3.2 .mAr.ports) ⟨2, by decide⟩) .valid) = 1#1 ∧
    qget((qvec3Get qget(c3.2 .mAr.ports) ⟨2, by decide⟩) .payload.addr) = qget(sAr.addr) ∧
    qget((qvec3Get qget(c3.2 .mAr.ports) ⟨2, by decide⟩) .payload.len) = 0#8 ∧
    qget((qvec3Get qget(c3.2 .mAr.ports) ⟨2, by decide⟩) .payload.id) = qget(sAr.id) ∧
    qget(c4.2 .sR.valid) = 0#1 ∧ qvec3Get qget(c4.2 .mRready) ⟨2, by decide⟩ = 0#1 ∧
    qget(c5.2 .sR.valid) = 1#1 ∧
    qget(c5.2 .sR.data) = env0.extMem.readWord32 (wordAlign32 qget(sAr.addr)) ∧
    qget(c5.2 .sR.resp) = AxiResp.okay.toQ ∧ qget(c5.2 .sR.last) = 1#1 ∧
    qget(c5.2 .sR.id) = qget(sAr.id) ∧ qvec3Get qget(c5.2 .mRready) ⟨2, by decide⟩ = 1#1 ∧
    CrossbarRdM2IdleInv c5.1 ∧ e6.rValid = 0#1 ∧ e6.extMem = env0.extMem ∧
    (∀ k : Fin 2,
      qget((qvec3Get qget(c0.2 .mAr.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c1.2 .mAr.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c2.2 .mAr.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c3.2 .mAr.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c4.2 .mAr.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c5.2 .mAr.ports) ⟨k.val, by omega⟩) .valid) = 0#1) := by
  rcases rd0 with ⟨⟨⟨cSt, cSAr, cMAv, cMSel, cDec, cRc, ⟨⟩⟩, ⟨tCnt, thrs, ⟨⟩⟩, ⟨⟩⟩,
                   ⟨rGr, rGv, rGe, rMk, ⟨⟩⟩, ⟨dRid, dRlast, dRval, dLen, ⟨⟩⟩, ms, ⟨⟩⟩
  match thrs, ms with
  | .cons ⟨t0id, t0m, t0c, ⟨⟩⟩ (.cons ⟨t1id, t1m, t1c, ⟨⟩⟩ .nil),
    .cons ⟨tc0, ⟨g0, gv0, ge0, ⟨⟩⟩, ⟨p0a, mv0, sr0, ⟨⟩⟩, ⟨⟩⟩
      (.cons ⟨tc1, ⟨g1, gv1, ge1, ⟨⟩⟩, ⟨p1a, mv1, sr1, ⟨⟩⟩, ⟨⟩⟩
        (.cons ⟨tc2, ⟨g2, gv2, ge2, ⟨⟩⟩, ⟨p2a, mv2, sr2, ⟨⟩⟩, ⟨⟩⟩ .nil)) =>
  rcases p0 with ⟨ar0, rid0, rd0d, rr0, rl0, ru0, rv0, ⟨⟩⟩
  rcases p1 with ⟨ar1, rid1, rd1d, rr1, rl1, ru1, rv1, ⟨⟩⟩
  rcases sAr with ⟨aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, aVal, ⟨⟩⟩
  rcases hIdle with ⟨hcSt, hcSAr, hcMAv, hcDec, hcRc, htCnt, ht0c, ht1c, hrGr, hrGv, hdRv, hMs⟩
  have hm0 := hMs ⟨0, by decide⟩; have hm1 := hMs ⟨1, by decide⟩; have hm2 := hMs ⟨2, by decide⟩
  dsimp only [qvec2Get, qvec3Get, qvecHead, qvecTail, QPath.get, QType.structGetAt]
    at hcSt hcSAr hcMAv hcDec hcRc htCnt ht0c ht1c hrGr hrGv hdRv hm0 hm1 hm2 hVal hLen hM2 hP0 hP1
  subst hcSt; subst hcSAr; subst hcMAv; subst hcDec; subst hcRc
  subst htCnt; subst ht0c; subst ht1c; subst hrGr; subst hrGv; subst hdRv
  subst hVal; subst hLen; subst hP0; subst hP1
  rcases hm0 with ⟨htc0, hg0, hgv0, hmv0⟩; subst htc0; subst hg0; subst hgv0; subst hmv0
  rcases hm1 with ⟨htc1, hg1, hgv1, hmv1⟩; subst htc1; subst hg1; subst hgv1; subst hmv1
  rcases hm2 with ⟨htc2, hg2, hgv2, hmv2⟩; subst htc2; subst hg2; subst hgv2; subst hmv2
  have hTop := m2Aperture_extract_top4 aAddr hM2.1 hM2.2
  obtain ⟨⟨sR0, hC0⟩, hC1, hC2, hC3, hC4, hC5⟩ := rd_m2_single_cycles
    aId aL aU t0id t1id ge0 ge1 ge2 sr0 sr1 sr2 aAddr hTop cMSel t0m t1m
    rGe rMk dRid dRlast dLen p0a p1a p2a ar0 rid0 rr0 rl0 ru0 ar1 rid1 rr1 rl1 ru1 rd0d rd1d
    aSz aB aC aQ aP env0 hEnvRdIdle
  let sA : AxiSlaveAddrChan.qtype.interp :=
    (aId, aAddr, 0#8, aSz, aB, aL, aC, aP, aQ, aU, 1#1, ())
  let sI : AxiSlaveAddrChan.qtype.interp :=
    (aId, aAddr, 0#8, aSz, aB, aL, aC, aP, aQ, aU, 0#1, ())
  let p0' : AxiMasterRdIn.qtype.interp := (ar0, rid0, rd0d, rr0, rl0, ru0, 0#1, ())
  let p1' : AxiMasterRdIn.qtype.interp := (ar1, rid1, rd1d, rr1, rl1, ru1, 0#1, ())
  let mkMR (e : Bao1xBusEnvState) : AxiMasterRdInArray3.qtype.interp := (qv3 p0' p1' e.m2RdIn, ())
  let rd0' := mkRdSt (mkAddrSt 0#1 0#1 0#1 cMSel 0#1 0#1 0#5 t0id t0m 0#5 t1id t1m 0#5)
    (mkArb4 0#4 0#1 rGe rMk) (mkRdDec dRid dRlast 0#1 dLen)
    (mkRdM 0#3 0#1 0#1 ge0 p0a 0#1 sr0) (mkRdM 0#3 0#1 0#1 ge1 p1a 0#1 sr1)
    (mkRdM 0#3 0#1 0#1 ge2 p2a 0#1 sr2)
  have hMain : ∀ (c0 c1 c2 c3 c4 c5 : CrossbarRdState.qtype.interp × CrossbarRdOut.qtype.interp)
      (e1 e2 e3 e4 e5 e6 : Bao1xBusEnvState),
      c0 = stepCrossbarRdFn rd0' 0#1 sA 1#1 (mkMR env0) → e1 = env0.step (rdBusCmd c0.2) →
      c1 = stepCrossbarRdFn c0.1 0#1 sA 1#1 (mkMR e1) → e2 = e1.step (rdBusCmd c1.2) →
      c2 = stepCrossbarRdFn c1.1 0#1 sA 1#1 (mkMR e2) → e3 = e2.step (rdBusCmd c2.2) →
      c3 = stepCrossbarRdFn c2.1 0#1 sA 1#1 (mkMR e3) → e4 = e3.step (rdBusCmd c3.2) →
      c4 = stepCrossbarRdFn c3.1 0#1 sI 1#1 (mkMR e4) → e5 = e4.step (rdBusCmd c4.2) →
      c5 = stepCrossbarRdFn c4.1 0#1 sI 1#1 (mkMR e5) → e6 = e5.step (rdBusCmd c5.2) →
      qget(c0.2 .sArready) = 0#1 ∧ qget(c1.2 .sArready) = 0#1 ∧ qget(c2.2 .sArready) = 0#1 ∧
      qget((qvec3Get qget(c0.2 .mAr.ports) ⟨2, by decide⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c1.2 .mAr.ports) ⟨2, by decide⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c2.2 .mAr.ports) ⟨2, by decide⟩) .valid) = 0#1 ∧
      qget(c3.2 .sArready) = 1#1 ∧
      qget((qvec3Get qget(c3.2 .mAr.ports) ⟨2, by decide⟩) .valid) = 1#1 ∧
      qget((qvec3Get qget(c3.2 .mAr.ports) ⟨2, by decide⟩) .payload.addr) = aAddr ∧
      qget((qvec3Get qget(c3.2 .mAr.ports) ⟨2, by decide⟩) .payload.len) = 0#8 ∧
      qget((qvec3Get qget(c3.2 .mAr.ports) ⟨2, by decide⟩) .payload.id) = aId ∧
      qget(c4.2 .sR.valid) = 0#1 ∧ qvec3Get qget(c4.2 .mRready) ⟨2, by decide⟩ = 0#1 ∧
      qget(c5.2 .sR.valid) = 1#1 ∧
      qget(c5.2 .sR.data) = env0.extMem.readWord32 (wordAlign32 aAddr) ∧
      qget(c5.2 .sR.resp) = AxiResp.okay.toQ ∧ qget(c5.2 .sR.last) = 1#1 ∧
      qget(c5.2 .sR.id) = aId ∧ qvec3Get qget(c5.2 .mRready) ⟨2, by decide⟩ = 1#1 ∧
      CrossbarRdM2IdleInv c5.1 ∧ e6.rValid = 0#1 ∧ e6.extMem = env0.extMem ∧
      (∀ k : Fin 2,
        qget((qvec3Get qget(c0.2 .mAr.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c1.2 .mAr.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c2.2 .mAr.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c3.2 .mAr.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c4.2 .mAr.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c5.2 .mAr.ports) ⟨k.val, by omega⟩) .valid) = 0#1) := by
    intro c0 c1 c2 c3 c4 c5 e1 e2 e3 e4 e5 e6 hc0 he1 hc1 he2 hc2 he3 hc3 he4 hc4 he5 hc5 he6
    rw [hC0] at hc0; subst hc0
    have hE1 : e1.rValid = 0#1 ∧ e1.extMem = env0.extMem := by
      rw [he1]; exact (envStep_rd_cases env0 _).1 hEnvRdIdle rfl
    rw [hC1 e1 hE1.1] at hc1; subst hc1
    have hE2 : e2.rValid = 0#1 ∧ e2.extMem = env0.extMem := by
      rw [he2, ← hE1.2]; exact (envStep_rd_cases e1 _).1 hE1.1 rfl
    rw [hC2 e2 hE2.1] at hc2; subst hc2
    have hE3 : e3.rValid = 0#1 ∧ e3.extMem = env0.extMem := by
      rw [he3, ← hE2.2]; exact (envStep_rd_cases e2 _).1 hE2.1 rfl
    rw [hC3 e3 hE3.1] at hc3; subst hc3
    have hE4 : e4.rValid = 1#1 ∧ e4.rData = env0.extMem.readWord32 (wordAlign32 aAddr) ∧
        e4.rRem = 0#8 ∧ e4.rId = aId ∧ e4.extMem = env0.extMem := by
      rw [he4, ← hE3.2]; exact (envStep_rd_cases e3 _).2.1 hE3.1 rfl
    rw [hC4 e4 hE4.1 hE4.2.2.1] at hc4; subst hc4
    have hE5 : e5.rValid = 1#1 ∧ e5.rData = env0.extMem.readWord32 (wordAlign32 aAddr) ∧
        e5.rRem = 0#8 ∧ e5.rId = aId ∧ e5.extMem = env0.extMem := by
      rw [he5, ← hE4.2.1, ← hE4.2.2.1, ← hE4.2.2.2.1, ← hE4.2.2.2.2]
      exact (envStep_rd_cases e4 _).2.2.1 hE4.1 rfl
    rw [hC5 e5 hE5.1 hE5.2.2.1 hE5.2.2.2.1] at hc5; subst hc5
    have hE6 : e6.rValid = 0#1 ∧ e6.extMem = env0.extMem := by
      rw [he6, ← hE5.2.2.2.2]; exact (envStep_rd_cases e5 _).2.2.2 hE5.1 hE5.2.2.1 rfl rfl
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, hE5.2.1, rfl, rfl, rfl, rfl, ?_, hE6.1, hE6.2, ?_⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨i, hi⟩ => ?_⟩
      match i, hi with | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl, rfl, rfl⟩
    · intro ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact hMain _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem wr_m2_single_cycles
    (aId aL aU wU t0id t1id ws0 ws1 ws2 ge0 ge1 ge2 sr0 sr1 sr2 wsr0 wsr1 wsr2 : BitVec 1)
    (aAddr wData : BitVec 32) (aLen : BitVec 8) (aSz : BitVec 3) (aB : AxiBurst.qtype.interp)
    (aC aQ wStrb : BitVec 4) (aP : BitVec 3)
    (hTop : aAddr.extractLsb' 28 4 = 6#4 ∨ aAddr.extractLsb' 28 4 = 7#4)
    (cMSel t0m t1m s0Ws : AxiAperture.qtype.interp) (bGe : BitVec 2) (bMk : BitVec 3)
    (s0Bid : BitVec 1) (p0a p1a p2a : AxiAddrPayload.qtype.interp)
    (mp0 mp1 mp2 tp0 tp1 tp2 : AxiWPayload.qtype.interp)
    (aw0 wr0p bid0 : BitVec 1) (br0 : AxiResp.qtype.interp) (bu0 aw1 wr1p bid1 : BitVec 1)
    (br1 : AxiResp.qtype.interp) (bu1 : BitVec 1)
    (e0 : Bao1xBusEnvState) (he0 : e0.bValid = 0#1) :
    let sA : AxiSlaveAddrChan.qtype.interp :=
      (aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, 1#1, ())
    let sI : AxiSlaveAddrChan.qtype.interp :=
      (aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, 0#1, ())
    let wPay : AxiWPayload.qtype.interp := (wData, wStrb, 1#1, ())
    let sWA : AxiWChan.qtype.interp := (wPay, wU, 1#1, ())
    let sWI : AxiWChan.qtype.interp := (wPay, wU, 0#1, ())
    let p0' : AxiMasterWrIn.qtype.interp := (aw0, wr0p, bid0, br0, bu0, 0#1, ())
    let p1' : AxiMasterWrIn.qtype.interp := (aw1, wr1p, bid1, br1, bu1, 0#1, ())
    let mkMW (e : Bao1xBusEnvState) : AxiMasterWrInArray3.qtype.interp :=
      (qv3 p0' p1' e.m2WrIn, ())
    let a0 := mkAddrSt 0#1 0#1 0#1 cMSel 0#1 0#1 0#5 t0id t0m 0#5 t1id t1m 0#5
    let a1 := mkAddrSt 1#1 0#1 1#1 AxiAperture.m2.toQ 0#1 0#1 1#5 aId AxiAperture.m2.toQ
      1#5 t1id t1m 0#5
    let a2 := mkAddrSt 0#1 1#1 0#1 AxiAperture.m2.toQ 0#1 0#1 1#5 aId AxiAperture.m2.toQ
      1#5 t1id t1m 0#5
    let a3 := mkAddrSt 0#1 0#1 0#1 AxiAperture.m2.toQ 0#1 0#1 1#5 aId AxiAperture.m2.toQ
      1#5 t1id t1m 0#5
    let a4 := mkAddrSt 0#1 0#1 0#1 AxiAperture.m2.toQ 0#1 0#1 0#5 aId AxiAperture.m2.toQ
      0#5 t1id t1m 0#5
    let apA := mkAddrPay sA aId
    let apI := mkAddrPay sI aId
    let p0_1 := if sr0 = 1#1 then mkAddrPay sA (BitVec.ofBool (ge0 == 0#1) &&& aId) else p0a
    let p1_1 := if sr1 = 1#1 then mkAddrPay sA (BitVec.ofBool (ge1 == 0#1) &&& aId) else p1a
    let p2_1 := if sr2 = 1#1 then mkAddrPay sA (BitVec.ofBool (ge2 == 0#1) &&& aId) else p2a
    let m0_1 := if wsr0 = 1#1 then wPay else if wr0p = 1#1 then tp0 else mp0
    let m1_1 := if wsr1 = 1#1 then wPay else if wr1p = 1#1 then tp1 else mp1
    let m2_1 := if wsr2 = 1#1 then wPay else tp2
    let s0_0 := mkWrS0 s0Ws 0#1 0#1 s0Bid 0#1
    let s0_1 := mkWrS0 AxiAperture.m2.toQ 0#1 1#1 s0Bid 0#1
    let s0_2 := mkWrS0 AxiAperture.m2.toQ 0#1 0#1 s0Bid 0#1
    let st0 := mkWrSt a0 0#1 (mkArb4 0#4 0#1 bGe bMk) s0_0
      (mkWrM 0#3 1#1 ws0 0#1 0#1 0#1 ge0 p0a 0#1 sr0 mp0 0#1 wsr0 tp0 0#1)
      (mkWrM 0#3 1#1 ws1 0#1 0#1 0#1 ge1 p1a 0#1 sr1 mp1 0#1 wsr1 tp1 0#1)
      (mkWrM 0#3 1#1 ws2 0#1 0#1 0#1 ge2 p2a 0#1 sr2 mp2 0#1 wsr2 tp2 0#1)
    let st1 := mkWrSt a1 1#1 (mkArb4 0#4 0#1 0#2 bMk) s0_0
      (mkWrM 0#3 1#1 ws0 0#1 0#1 0#1 0#1 p0_1 0#1 1#1 m0_1 0#1 1#1 tp0 0#1)
      (mkWrM 0#3 1#1 ws1 0#1 0#1 0#1 0#1 p1_1 0#1 1#1 m1_1 0#1 1#1 tp1 0#1)
      (mkWrM 0#3 1#1 ws2 0#1 0#1 0#1 0#1 p2_1 0#1 1#1 m2_1 0#1 1#1 tp2 0#1)
    let st2 := mkWrSt a1 0#1 (mkArb4 0#4 0#1 0#2 bMk) s0_1
      (mkWrM 0#3 1#1 ws0 0#1 0#1 0#1 0#1 apA 0#1 1#1 wPay 0#1 1#1 tp0 0#1)
      (mkWrM 0#3 1#1 ws1 0#1 0#1 0#1 0#1 apA 0#1 1#1 wPay 0#1 1#1 tp1 0#1)
      (mkWrM 0#3 1#1 ws2 0#1 1#1 1#1 0#1 apA 0#1 1#1 wPay 0#1 1#1 tp2 0#1)
    let st3 := mkWrSt a2 0#1 (mkArb4 0#4 0#1 0#2 bMk) s0_1
      (mkWrM 0#3 1#1 ws0 0#1 0#1 0#1 0#1 apA 0#1 1#1 wPay 0#1 1#1 tp0 0#1)
      (mkWrM 0#3 1#1 ws1 0#1 0#1 0#1 0#1 apA 0#1 1#1 wPay 0#1 1#1 tp1 0#1)
      (mkWrM 1#3 0#1 0#1 1#1 0#1 0#1 0#1 apA 1#1 0#1 wPay 0#1 1#1 tp2 0#1)
    let st4 := mkWrSt a3 0#1 (mkArb4 0#4 0#1 0#2 bMk) s0_2
      (mkWrM 0#3 1#1 ws0 0#1 0#1 0#1 0#1 apA 0#1 1#1 wPay 0#1 1#1 tp0 0#1)
      (mkWrM 0#3 1#1 ws1 0#1 0#1 0#1 0#1 apA 0#1 1#1 wPay 0#1 1#1 tp1 0#1)
      (mkWrM 1#3 1#1 0#1 0#1 0#1 0#1 0#1 apA 0#1 1#1 wPay 1#1 1#1 tp2 0#1)
    let st5 := mkWrSt a3 0#1 (mkArb4 0#4 0#1 0#2 bMk) s0_2
      (mkWrM 0#3 1#1 ws0 0#1 0#1 0#1 0#1 apI 0#1 1#1 wPay 0#1 1#1 tp0 0#1)
      (mkWrM 0#3 1#1 ws1 0#1 0#1 0#1 0#1 apI 0#1 1#1 wPay 0#1 1#1 tp1 0#1)
      (mkWrM 1#3 1#1 0#1 0#1 0#1 0#1 0#1 apI 0#1 1#1 wPay 0#1 1#1 tp2 0#1)
    let st6 := mkWrSt a3 0#1 (mkArb4 4#4 1#1 2#2 4#3) s0_2
      (mkWrM 0#3 1#1 ws0 0#1 0#1 0#1 0#1 apI 0#1 1#1 wPay 0#1 1#1 tp0 0#1)
      (mkWrM 0#3 1#1 ws1 0#1 0#1 0#1 0#1 apI 0#1 1#1 wPay 0#1 1#1 tp1 0#1)
      (mkWrM 1#3 1#1 0#1 0#1 0#1 0#1 0#1 apI 0#1 1#1 wPay 0#1 1#1 tp2 0#1)
    let st7 := mkWrSt a4 0#1 (mkArb4 0#4 0#1 0#2 4#3) s0_2
      (mkWrM 0#3 1#1 ws0 0#1 0#1 0#1 0#1 apI 0#1 1#1 wPay 0#1 1#1 tp0 0#1)
      (mkWrM 0#3 1#1 ws1 0#1 0#1 0#1 0#1 apI 0#1 1#1 wPay 0#1 1#1 tp1 0#1)
      (mkWrM 0#3 1#1 0#1 0#1 0#1 0#1 0#1 apI 0#1 1#1 wPay 0#1 1#1 tp2 0#1)
    (∃ sB0 : AxiBChan.qtype.interp,
      stepCrossbarWrFn st0 0#1 sA sWA 1#1 (mkMW e0) =
        (st1, (0#1, 0#1, sB0,
          (qv3 (p0a, 0#1, 0#1, ()) (p1a, 0#1, 0#1, ()) (p2a, 0#1, 0#1, ()), ()),
          (qv3 (mp0, 0#1, 0#1, ()) (mp1, 0#1, 0#1, ()) (mp2, 0#1, 0#1, ()),
           qv3 0#1 0#1 0#1, ()), ()))) ∧
    (∀ e, e.bValid = 0#1 → stepCrossbarWrFn st1 0#1 sA sWA 1#1 (mkMW e) =
      (st2, (0#1, 0#1, (bid0, AxiResp.okay.toQ, 0#1, 0#1, ()),
        (qv3 (p0_1, 0#1, 0#1, ()) (p1_1, 0#1, 0#1, ()) (p2_1, 0#1, 0#1, ()), ()),
        (qv3 (m0_1, 0#1, 0#1, ()) (m1_1, 0#1, 0#1, ()) (m2_1, 0#1, 0#1, ()),
         qv3 0#1 0#1 0#1, ()), ()))) ∧
    (∀ e, e.bValid = 0#1 → stepCrossbarWrFn st2 0#1 sA sWA 1#1 (mkMW e) =
      (st3, (0#1, 0#1, (bid0, AxiResp.okay.toQ, 0#1, 0#1, ()),
        (qv3 (apA, 0#1, 0#1, ()) (apA, 0#1, 0#1, ()) (apA, 0#1, 0#1, ()), ()),
        (qv3 (wPay, 0#1, 0#1, ()) (wPay, 0#1, 0#1, ()) (wPay, 0#1, 0#1, ()),
         qv3 0#1 0#1 0#1, ()), ()))) ∧
    (∀ e, e.bValid = 0#1 → stepCrossbarWrFn st3 0#1 sA sWA 1#1 (mkMW e) =
      (st4, (1#1, 1#1, (bid0, AxiResp.okay.toQ, 0#1, 0#1, ()),
        (qv3 (apA, 0#1, 0#1, ()) (apA, 0#1, 0#1, ()) (apA, 0#1, 1#1, ()), ()),
        (qv3 (wPay, 0#1, 0#1, ()) (wPay, 0#1, 0#1, ()) (wPay, 0#1, 0#1, ()),
         qv3 0#1 0#1 0#1, ()), ()))) ∧
    (∀ e, e.bValid = 0#1 → stepCrossbarWrFn st4 0#1 sI sWI 1#1 (mkMW e) =
      (st5, (0#1, 0#1, (bid0, AxiResp.okay.toQ, 0#1, 0#1, ()),
        (qv3 (apA, 0#1, 0#1, ()) (apA, 0#1, 0#1, ()) (apA, 0#1, 0#1, ()), ()),
        (qv3 (wPay, 0#1, 0#1, ()) (wPay, 0#1, 0#1, ()) (wPay, 0#1, 1#1, ()),
         qv3 0#1 0#1 0#1, ()), ()))) ∧
    (∀ e, e.bValid = 1#1 → stepCrossbarWrFn st5 0#1 sI sWI 1#1 (mkMW e) =
      (st6, (0#1, 0#1, (bid0, AxiResp.okay.toQ, 0#1, 0#1, ()),
        (qv3 (apI, 0#1, 0#1, ()) (apI, 0#1, 0#1, ()) (apI, 0#1, 0#1, ()), ()),
        (qv3 (wPay, 0#1, 0#1, ()) (wPay, 0#1, 0#1, ()) (wPay, 0#1, 0#1, ()),
         qv3 0#1 0#1 0#1, ()), ()))) ∧
    (∀ e, e.bValid = 1#1 → e.bId = aId → stepCrossbarWrFn st6 0#1 sI sWI 1#1 (mkMW e) =
      (st7, (0#1, 0#1, (aId, AxiResp.okay.toQ, 0#1, 1#1, ()),
        (qv3 (apI, 0#1, 0#1, ()) (apI, 0#1, 0#1, ()) (apI, 0#1, 0#1, ()), ()),
        (qv3 (wPay, 0#1, 0#1, ()) (wPay, 0#1, 0#1, ()) (wPay, 0#1, 0#1, ()),
         qv3 0#1 0#1 1#1, ()), ()))) := by
  have hBv0 : pack4Bits 0#1 0#1 0#1 0#1 = 0#4 := by decide
  have hBv4 : pack4Bits 0#1 1#1 0#1 0#1 = 4#4 := by decide
  have hM2Eq : ((2#2 : BitVec 2) == 0#2) = false ∧ ((2#2 : BitVec 2) == 1#2) = false ∧
      ((2#2 : BitVec 2) == 2#2) = true ∧ ((2#2 : BitVec 2) == 3#2) = false := by decide
  have hM2Eq : ((2#2 : BitVec 2) == 0#2) = false ∧ ((2#2 : BitVec 2) == 1#2) = false ∧
      ((2#2 : BitVec 2) == 2#2) = true ∧ ((2#2 : BitVec 2) == 3#2) = false ∧
      (2#2 : BitVec 2).extractLsb' 0 1 = 0#1 ∧
      (2#2 : BitVec 2).extractLsb' 1 1 = 1#1 := by decide
  have hM2Ap : (@BEq.beq (BitVec 2) _ AxiAperture.m2.toQ 0#2) = false ∧
      (@BEq.beq (BitVec 2) _ AxiAperture.m2.toQ 1#2) = false ∧
      (@BEq.beq (BitVec 2) _ AxiAperture.m2.toQ 2#2) = true ∧
      (@BEq.beq (BitVec 2) _ AxiAperture.m2.toQ 3#2) = false ∧
      BitVec.extractLsb' 0 1 (AxiAperture.m2.toQ : BitVec 2) = 0#1 ∧
      BitVec.extractLsb' 1 1 (AxiAperture.m2.toQ : BitVec 2) = 1#1 := by decide
  have h02B : (0#2 : BitVec 2).extractLsb' 0 1 = 0#1 ∧
      (0#2 : BitVec 2).extractLsb' 1 1 = 0#1 := by decide
  have hSl0 : (QUnop.slice 1 1).interp 0#2 = 0#1 ∧ (QUnop.slice 0 1).interp 0#2 = 0#1 := by decide
  have h04B : (0#4 : BitVec 4).extractLsb' 2 1 = 0#1 := by decide
  have h44B : (4#4 : BitVec 4).extractLsb' 0 1 = 0#1 ∧ (4#4 : BitVec 4).extractLsb' 1 1 = 0#1 ∧
      (4#4 : BitVec 4).extractLsb' 2 1 = 1#1 ∧ (4#4 : BitVec 4).extractLsb' 3 1 = 0#1 := by decide
  have h01 : ((0#1 : BitVec 1) = 1#1) ↔ False := by decide
  intro sA sI wPay sWA sWI p0' p1'
  have hSaA : qget(sA.valid) = 1#1 ∧ qget(sA.addr) = aAddr ∧ qget(sA.id) = aId := ⟨rfl, rfl, rfl⟩
  have hSaI : qget(sI.valid) = 0#1 ∧ qget(sI.addr) = aAddr ∧ qget(sI.id) = aId := ⟨rfl, rfl, rfl⟩
  have hSwA : qget(sWA.valid) = 1#1 ∧ qget(sWA.payload) = wPay ∧
      qget(sWA.payload.last) = 1#1 := ⟨rfl, rfl, rfl⟩
  have hSwI : qget(sWI.valid) = 0#1 ∧ qget(sWI.payload) = wPay ∧
      qget(sWI.payload.last) = 1#1 := ⟨rfl, rfl, rfl⟩
  have hP01 : qget(p0'.awready) = aw0 ∧ qget(p0'.wready) = wr0p ∧ qget(p0'.bid) = bid0 ∧
      qget(p0'.bresp) = br0 ∧ qget(p0'.buser) = bu0 ∧ qget(p0'.bvalid) = 0#1 ∧
      qget(p1'.awready) = aw1 ∧ qget(p1'.wready) = wr1p ∧ qget(p1'.bid) = bid1 ∧
      qget(p1'.bresp) = br1 ∧ qget(p1'.buser) = bu1 ∧ qget(p1'.bvalid) = 0#1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hM2In : ∀ e : Bao1xBusEnvState,
      qget(e.m2WrIn.awready) = 1#1 ∧ qget(e.m2WrIn.wready) = 1#1 ∧
      qget(e.m2WrIn.bid) = e.bId ∧ qget(e.m2WrIn.bresp) = AxiResp.okay.toQ ∧
      qget(e.m2WrIn.buser) = 0#1 ∧ qget(e.m2WrIn.bvalid) = e.bValid :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, (stepCrossbarWrFn_decompose _ 0#1 0#4 0#1 bGe bMk s0Ws 0#1 0#1 s0Bid 0#1 _ _ _
      0#1 sA sWA 1#1 p0' p1' e0.m2WrIn).trans ?_⟩
    rotate_left 1
    simp only [mkAddrSt_projs, hSaA, hSwA, hP01, hM2In, he0, quartz_simp]
    rw [wrMasterEval_cases.1, wrMasterEval_cases.1, wrMasterEval_cases.1]
    simp only [ite_self]
    rw [addrRouterEval_cases.2.1 _ _ _ _ _ _ hTop, hBv0, arb4Eval_cases.1]
    simp only [hSaA, h01, quartz_simp, ↓reduceIte]; rfl
  · intro e he
    refine (stepCrossbarWrFn_decompose _ 1#1 0#4 0#1 0#2 bMk s0Ws 0#1 0#1 s0Bid 0#1 _ _ _
      0#1 sA sWA 1#1 p0' p1' e.m2WrIn).trans ?_
    simp only [mkAddrSt_projs, hSaA, hSwA, hP01, hM2In, he, hM2Ap, quartz_simp]
    rw [wrMasterEval_cases.1, wrMasterEval_cases.1, wrMasterEval_cases.2.1]
    simp only [ite_self]
    rw [addrRouterEval_cases.2.2.1, hBv0, arb4Eval_cases.1]
    simp only [hSaA, hSl0, h01, quartz_simp, ↓reduceIte]; rfl
  · intro e he
    refine (stepCrossbarWrFn_decompose _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m2.toQ 0#1 1#1 s0Bid 0#1
      _ _ _ 0#1 sA sWA 1#1 p0' p1' e.m2WrIn).trans ?_
    dsimp only [QExpr.interp, QUnop.interp]
    simp only [mkAddrSt_projs, hSaA, hSwA, hP01, hM2In, he, hM2Ap,
      quartz_simp, ↓reduceIte]
    rw [wrMasterEval_cases.1, wrMasterEval_cases.1, wrMasterEval_cases.2.2.1]
    dsimp only [qMux3, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
    simp only [quartz_simp, ↓reduceIte]
    rw [addrRouterEval_cases.2.2.2.1, hBv0, arb4Eval_cases.1]
    simp only [hSaA, h02B, h01, quartz_simp, ↓reduceIte]; rfl
  · intro e he
    refine (stepCrossbarWrFn_decompose _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m2.toQ 0#1 1#1 s0Bid 0#1
      _ _ _ 0#1 sA sWA 1#1 p0' p1' e.m2WrIn).trans ?_
    dsimp only [QExpr.interp, QUnop.interp]
    simp only [mkAddrSt_projs, hSaA, hSwA, hP01, hM2In, he, hM2Ap,
      quartz_simp, ↓reduceIte]
    rw [wrMasterEval_cases.1, wrMasterEval_cases.1, wrMasterEval_cases.2.2.2.1]
    dsimp only [qMux3, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
    simp only [quartz_simp, ↓reduceIte]
    rw [addrRouterEval_cases.2.2.2.2.1, hBv0, arb4Eval_cases.1]
    simp only [hSaA, h02B, h01, quartz_simp, ↓reduceIte]; rfl
  · intro e he
    refine (stepCrossbarWrFn_decompose _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m2.toQ 0#1 0#1 s0Bid 0#1
      _ _ _ 0#1 sI sWI 1#1 p0' p1' e.m2WrIn).trans ?_
    dsimp only [QExpr.interp, QUnop.interp]
    simp only [mkAddrSt_projs, hSaI, hSwI, hP01, hM2In, he, hM2Ap,
      quartz_simp, ↓reduceIte]
    rw [wrMasterEval_cases.1, wrMasterEval_cases.1, wrMasterEval_cases.2.2.2.2.1]
    simp only [ite_self]
    rw [addrRouterEval_cases.2.2.2.2.2.1, hBv0, arb4Eval_cases.1]
    simp only [hSaI, h01, quartz_simp, ↓reduceIte]; rfl
  · intro e he
    refine (stepCrossbarWrFn_decompose _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m2.toQ 0#1 0#1 s0Bid 0#1
      _ _ _ 0#1 sI sWI 1#1 p0' p1' e.m2WrIn).trans ?_
    dsimp only [QExpr.interp, QUnop.interp]
    simp only [mkAddrSt_projs, hSaI, hSwI, hP01, hM2In, he, hM2Ap, h04B,
      quartz_simp, ↓reduceIte]
    rw [wrMasterEval_cases.1, wrMasterEval_cases.1, wrMasterEval_cases.2.2.2.2.2.1]
    simp only [ite_self]
    rw [addrRouterEval_cases.2.2.2.2.2.1, hBv4, hBv0, arb4Eval_cases.2.1]
    simp only [hSaI, h01, quartz_simp, ↓reduceIte]; rfl
  · intro e he hid
    refine (stepCrossbarWrFn_decompose _ 0#1 4#4 1#1 2#2 4#3 AxiAperture.m2.toQ 0#1 0#1 s0Bid 0#1
      _ _ _ 0#1 sI sWI 1#1 p0' p1' e.m2WrIn).trans ?_
    dsimp only [QExpr.interp, QUnop.interp]
    simp only [mkAddrSt_projs, hSaI, hSwI, hP01, hM2In, he, hid, hM2Eq, hM2Ap, h44B,
      quartz_simp, ↓reduceIte]
    rw [wrMasterEval_cases.1, wrMasterEval_cases.1, wrMasterEval_cases.2.2.2.2.2.2]
    simp only [h01, quartz_simp, ↓reduceIte]
    rw [addrRouterEval_cases.2.2.2.2.2.2, hBv0, hBv4, arb4Eval_cases.2.2]
    simp only [hSaI, h01, quartz_simp, ↓reduceIte]; rfl

/-- **Exact 7-Cycle M2 Single-Beat Write Round-Trip (`qAxiCrossbar_m2_write_single_roundtrip`):**
From ANY `CrossbarWrM2IdleInv wr0` and idle M2 write channel (`env0.awPending = false`,
`env0.bValid = 0#1`) with quiescent M0/M1 returns (`p0.bvalid = p1.bvalid = 0#1`), holding a
single-beat M2 write (`sAw.valid = 1`, `InM2Addr sAw.addr`, `sW.valid = 1`, `sW.payload.last = 1`)
across Cycles `0..3` and deasserting both on Cycles `4..6`:
- **Cycles 0..2:** `sAwready = 0, sWready = 0, m2Aw.valid = 0, m2W.valid = 0, sB.valid = 0`.
- **Cycle 3:** `sAwready = 1, sWready = 1, m2Aw.valid = 1 (addr, id), m2W.valid = 0` (`awPending`).
- **Cycle 4:** decoupled `m2W.valid = 1 (data, strb)`, committing `PhysMem.writeMasked32`.
- **Cycle 5:** `bArb` arbitrates M2 (`sB.valid = 0, m2Bready = 0`).
- **Cycle 6:** `sB.valid = 1, sB.resp = okay, sB.id = sAw.id, m2Bready = 1`, restoring
  `CrossbarWrM2IdleInv` with `e7.bValid = 0`, `e7.awPending = false`, updated `e7.extMem`, and
  M0/M1 `mAw.valid = mW.valid = 0` on every cycle `0..6`. -/
theorem qAxiCrossbar_m2_write_single_roundtrip
    (wr0 : CrossbarWrState.qtype.interp) (env0 : Bao1xBusEnvState)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp)
    (p0 p1 : AxiMasterWrIn.qtype.interp) (hIdle : CrossbarWrM2IdleInv wr0)
    (hAp : env0.awPending = false) (hBv : env0.bValid = 0#1)
    (hAwVal : qget(sAw.valid) = 1#1) (hM2 : InM2Addr qget(sAw.addr))
    (hWVal : qget(sW.valid) = 1#1) (hWLast : qget(sW.payload.last) = 1#1)
    (hP0 : qget(p0.bvalid) = 0#1) (hP1 : qget(p1.bvalid) = 0#1) :
    let sAwI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
    let sWI  : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
    let mkMWr (e : Bao1xBusEnvState) : AxiMasterWrInArray3.qtype.interp :=
      (QVec.cons p0 (QVec.cons p1 (QVec.cons e.m2WrIn QVec.nil)), ())
    let c0 := stepCrossbarWrFn wr0  0#1 sAw  sW  1#1 (mkMWr env0)
    let e1 := env0.step (wrBusCmd c0.2)
    let c1 := stepCrossbarWrFn c0.1 0#1 sAw  sW  1#1 (mkMWr e1)
    let e2 := e1.step (wrBusCmd c1.2)
    let c2 := stepCrossbarWrFn c1.1 0#1 sAw  sW  1#1 (mkMWr e2)
    let e3 := e2.step (wrBusCmd c2.2)
    let c3 := stepCrossbarWrFn c2.1 0#1 sAw  sW  1#1 (mkMWr e3)
    let e4 := e3.step (wrBusCmd c3.2)
    let c4 := stepCrossbarWrFn c3.1 0#1 sAwI sWI 1#1 (mkMWr e4)
    let e5 := e4.step (wrBusCmd c4.2)
    let c5 := stepCrossbarWrFn c4.1 0#1 sAwI sWI 1#1 (mkMWr e5)
    let e6 := e5.step (wrBusCmd c5.2)
    let c6 := stepCrossbarWrFn c5.1 0#1 sAwI sWI 1#1 (mkMWr e6)
    let e7 := e6.step (wrBusCmd c6.2)
    qget(c0.2 .sAwready) = 0#1 ∧ qget(c1.2 .sAwready) = 0#1 ∧ qget(c2.2 .sAwready) = 0#1 ∧
    qget(c0.2 .sWready) = 0#1 ∧ qget(c1.2 .sWready) = 0#1 ∧ qget(c2.2 .sWready) = 0#1 ∧
    qget(c3.2 .sAwready) = 1#1 ∧ qget(c3.2 .sWready) = 1#1 ∧
    qget((qvec3Get qget(c3.2 .mAw.ports) ⟨2, by decide⟩) .valid) = 1#1 ∧
    qget((qvec3Get qget(c3.2 .mAw.ports) ⟨2, by decide⟩) .payload.addr) = qget(sAw.addr) ∧
    qget((qvec3Get qget(c3.2 .mAw.ports) ⟨2, by decide⟩) .payload.id) = qget(sAw.id) ∧
    qget((qvec3Get qget(c3.2 .mWb.w) ⟨2, by decide⟩) .valid) = 0#1 ∧
    qget((qvec3Get qget(c4.2 .mAw.ports) ⟨2, by decide⟩) .valid) = 0#1 ∧
    qget((qvec3Get qget(c4.2 .mWb.w) ⟨2, by decide⟩) .valid) = 1#1 ∧
    qget((qvec3Get qget(c4.2 .mWb.w) ⟨2, by decide⟩) .payload.data) = qget(sW.payload.data) ∧
    qget((qvec3Get qget(c4.2 .mWb.w) ⟨2, by decide⟩) .payload.strb) = qget(sW.payload.strb) ∧
    qget(c5.2 .sB.valid) = 0#1 ∧ qvec3Get qget(c5.2 .mWb.bready) ⟨2, by decide⟩ = 0#1 ∧
    qget(c6.2 .sB.valid) = 1#1 ∧ qget(c6.2 .sB.resp) = AxiResp.okay.toQ ∧
    qget(c6.2 .sB.id) = qget(sAw.id) ∧ qvec3Get qget(c6.2 .mWb.bready) ⟨2, by decide⟩ = 1#1 ∧
    CrossbarWrM2IdleInv c6.1 ∧ e7.bValid = 0#1 ∧ e7.awPending = false ∧
    e7.extMem = env0.extMem.writeMasked32 (wordAlign32 qget(sAw.addr))
      qget(sW.payload.data) qget(sW.payload.strb) ∧
    (∀ k : Fin 2,
      qget((qvec3Get qget(c0.2 .mAw.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c1.2 .mAw.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c2.2 .mAw.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c3.2 .mAw.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c4.2 .mAw.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c5.2 .mAw.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c6.2 .mAw.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c0.2 .mWb.w) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c1.2 .mWb.w) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c2.2 .mWb.w) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c3.2 .mWb.w) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c4.2 .mWb.w) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c5.2 .mWb.w) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c6.2 .mWb.w) ⟨k.val, by omega⟩) .valid) = 0#1) := by
  rcases wr0 with ⟨⟨⟨cSt, cSAr, cMAv, cMSel, cDec, cRc, ⟨⟩⟩, ⟨tCnt, thrs, ⟨⟩⟩, ⟨⟩⟩, mWc,
                   ⟨bGr, bGv, bGe, bMk, ⟨⟩⟩, ⟨s0Ws, s0Wd, s0Wv, s0Bid, s0Bv, ⟨⟩⟩, ms, ⟨⟩⟩
  match thrs, ms with
  | .cons ⟨t0id, t0m, t0c, ⟨⟩⟩ (.cons ⟨t1id, t1m, t1c, ⟨⟩⟩ .nil),
    .cons ⟨⟨tc0, wn0, ws0, wv0, ⟨⟩⟩, ⟨g0, gv0, ge0, ⟨⟩⟩, ⟨p0a, mv0, sr0, ⟨⟩⟩,
           ⟨⟨mp0, mvv0, ⟨⟩⟩, wsr0, ⟨tp0, tvv0, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
      (.cons ⟨⟨tc1, wn1, ws1, wv1, ⟨⟩⟩, ⟨g1, gv1, ge1, ⟨⟩⟩, ⟨p1a, mv1, sr1, ⟨⟩⟩,
              ⟨⟨mp1, mvv1, ⟨⟩⟩, wsr1, ⟨tp1, tvv1, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
        (.cons ⟨⟨tc2, wn2, ws2, wv2, ⟨⟩⟩, ⟨g2, gv2, ge2, ⟨⟩⟩, ⟨p2a, mv2, sr2, ⟨⟩⟩,
                ⟨⟨mp2, mvv2, ⟨⟩⟩, wsr2, ⟨tp2, tvv2, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩ .nil)) =>
  rcases p0 with ⟨aw0, wr0p, bid0, br0, bu0, bv0, ⟨⟩⟩
  rcases p1 with ⟨aw1, wr1p, bid1, br1, bu1, bv1, ⟨⟩⟩
  rcases sAw with ⟨aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, aVal, ⟨⟩⟩
  rcases sW with ⟨⟨wData, wStrb, wLast, ⟨⟩⟩, wU, wVal, ⟨⟩⟩
  rcases hIdle with ⟨hcSt, hcSAr, hcMAv, hcDec, hcRc, htCnt, ht0c, ht1c, hmWc,
    hbGr, hbGv, hs0Wd, hs0Wv, hs0Bv, hMs⟩
  have hm0 := hMs ⟨0, by decide⟩; have hm1 := hMs ⟨1, by decide⟩; have hm2 := hMs ⟨2, by decide⟩
  dsimp only [qvec2Get, qvec3Get, qvecHead, qvecTail, QPath.get, QType.structGetAt]
    at hcSt hcSAr hcMAv hcDec hcRc htCnt ht0c ht1c hmWc hbGr hbGv hs0Wd hs0Wv hs0Bv hm0 hm1 hm2
      hAwVal hM2 hWVal hWLast hP0 hP1
  subst hcSt; subst hcSAr; subst hcMAv; subst hcDec; subst hcRc
  subst htCnt; subst ht0c; subst ht1c; subst hmWc; subst hbGr; subst hbGv
  subst hs0Wd; subst hs0Wv; subst hs0Bv; subst hAwVal; subst hWVal; subst hWLast
  subst hP0; subst hP1
  rcases hm0 with ⟨htc0, hwn0, hwv0, hg0, hgv0, hmv0, hmvv0, htvv0⟩
  subst htc0; subst hwn0; subst hwv0; subst hg0; subst hgv0; subst hmv0; subst hmvv0; subst htvv0
  rcases hm1 with ⟨htc1, hwn1, hwv1, hg1, hgv1, hmv1, hmvv1, htvv1⟩
  subst htc1; subst hwn1; subst hwv1; subst hg1; subst hgv1; subst hmv1; subst hmvv1; subst htvv1
  rcases hm2 with ⟨htc2, hwn2, hwv2, hg2, hgv2, hmv2, hmvv2, htvv2⟩
  subst htc2; subst hwn2; subst hwv2; subst hg2; subst hgv2; subst hmv2; subst hmvv2; subst htvv2
  have hTop := m2Aperture_extract_top4 aAddr hM2.1 hM2.2
  obtain ⟨⟨sB0, hC0⟩, hC1, hC2, hC3, hC4, hC5, hC6⟩ := wr_m2_single_cycles
    aId aL aU wU t0id t1id ws0 ws1 ws2 ge0 ge1 ge2 sr0 sr1 sr2 wsr0 wsr1 wsr2 aAddr wData aLen aSz
    aB aC aQ wStrb aP hTop cMSel t0m t1m s0Ws bGe bMk s0Bid p0a p1a p2a mp0 mp1 mp2 tp0 tp1 tp2
    aw0 wr0p bid0 br0 bu0 aw1 wr1p bid1 br1 bu1 env0 hBv
  let sA : AxiSlaveAddrChan.qtype.interp :=
    (aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, 1#1, ())
  let sI : AxiSlaveAddrChan.qtype.interp :=
    (aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, 0#1, ())
  let sWA : AxiWChan.qtype.interp := ((wData, wStrb, 1#1, ()), wU, 1#1, ())
  let sWI : AxiWChan.qtype.interp := ((wData, wStrb, 1#1, ()), wU, 0#1, ())
  let p0' : AxiMasterWrIn.qtype.interp := (aw0, wr0p, bid0, br0, bu0, 0#1, ())
  let p1' : AxiMasterWrIn.qtype.interp := (aw1, wr1p, bid1, br1, bu1, 0#1, ())
  let mkMW (e : Bao1xBusEnvState) : AxiMasterWrInArray3.qtype.interp := (qv3 p0' p1' e.m2WrIn, ())
  let wr0' := mkWrSt (mkAddrSt 0#1 0#1 0#1 cMSel 0#1 0#1 0#5 t0id t0m 0#5 t1id t1m 0#5) 0#1
    (mkArb4 0#4 0#1 bGe bMk) (mkWrS0 s0Ws 0#1 0#1 s0Bid 0#1)
    (mkWrM 0#3 1#1 ws0 0#1 0#1 0#1 ge0 p0a 0#1 sr0 mp0 0#1 wsr0 tp0 0#1)
    (mkWrM 0#3 1#1 ws1 0#1 0#1 0#1 ge1 p1a 0#1 sr1 mp1 0#1 wsr1 tp1 0#1)
    (mkWrM 0#3 1#1 ws2 0#1 0#1 0#1 ge2 p2a 0#1 sr2 mp2 0#1 wsr2 tp2 0#1)
  have hMain : ∀
      (c0 c1 c2 c3 c4 c5 c6 : CrossbarWrState.qtype.interp × CrossbarWrOut.qtype.interp)
      (e1 e2 e3 e4 e5 e6 e7 : Bao1xBusEnvState),
      c0 = stepCrossbarWrFn wr0' 0#1 sA sWA 1#1 (mkMW env0) → e1 = env0.step (wrBusCmd c0.2) →
      c1 = stepCrossbarWrFn c0.1 0#1 sA sWA 1#1 (mkMW e1) → e2 = e1.step (wrBusCmd c1.2) →
      c2 = stepCrossbarWrFn c1.1 0#1 sA sWA 1#1 (mkMW e2) → e3 = e2.step (wrBusCmd c2.2) →
      c3 = stepCrossbarWrFn c2.1 0#1 sA sWA 1#1 (mkMW e3) → e4 = e3.step (wrBusCmd c3.2) →
      c4 = stepCrossbarWrFn c3.1 0#1 sI sWI 1#1 (mkMW e4) → e5 = e4.step (wrBusCmd c4.2) →
      c5 = stepCrossbarWrFn c4.1 0#1 sI sWI 1#1 (mkMW e5) → e6 = e5.step (wrBusCmd c5.2) →
      c6 = stepCrossbarWrFn c5.1 0#1 sI sWI 1#1 (mkMW e6) → e7 = e6.step (wrBusCmd c6.2) →
      qget(c0.2 .sAwready) = 0#1 ∧ qget(c1.2 .sAwready) = 0#1 ∧ qget(c2.2 .sAwready) = 0#1 ∧
      qget(c0.2 .sWready) = 0#1 ∧ qget(c1.2 .sWready) = 0#1 ∧ qget(c2.2 .sWready) = 0#1 ∧
      qget(c3.2 .sAwready) = 1#1 ∧ qget(c3.2 .sWready) = 1#1 ∧
      qget((qvec3Get qget(c3.2 .mAw.ports) ⟨2, by decide⟩) .valid) = 1#1 ∧
      qget((qvec3Get qget(c3.2 .mAw.ports) ⟨2, by decide⟩) .payload.addr) = aAddr ∧
      qget((qvec3Get qget(c3.2 .mAw.ports) ⟨2, by decide⟩) .payload.id) = aId ∧
      qget((qvec3Get qget(c3.2 .mWb.w) ⟨2, by decide⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c4.2 .mAw.ports) ⟨2, by decide⟩) .valid) = 0#1 ∧
      qget((qvec3Get qget(c4.2 .mWb.w) ⟨2, by decide⟩) .valid) = 1#1 ∧
      qget((qvec3Get qget(c4.2 .mWb.w) ⟨2, by decide⟩) .payload.data) = wData ∧
      qget((qvec3Get qget(c4.2 .mWb.w) ⟨2, by decide⟩) .payload.strb) = wStrb ∧
      qget(c5.2 .sB.valid) = 0#1 ∧ qvec3Get qget(c5.2 .mWb.bready) ⟨2, by decide⟩ = 0#1 ∧
      qget(c6.2 .sB.valid) = 1#1 ∧ qget(c6.2 .sB.resp) = AxiResp.okay.toQ ∧
      qget(c6.2 .sB.id) = aId ∧ qvec3Get qget(c6.2 .mWb.bready) ⟨2, by decide⟩ = 1#1 ∧
      CrossbarWrM2IdleInv c6.1 ∧ e7.bValid = 0#1 ∧ e7.awPending = false ∧
      e7.extMem = env0.extMem.writeMasked32 (wordAlign32 aAddr) wData wStrb ∧
      (∀ k : Fin 2,
        qget((qvec3Get qget(c0.2 .mAw.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c1.2 .mAw.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c2.2 .mAw.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c3.2 .mAw.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c4.2 .mAw.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c5.2 .mAw.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c6.2 .mAw.ports) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c0.2 .mWb.w) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c1.2 .mWb.w) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c2.2 .mWb.w) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c3.2 .mWb.w) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c4.2 .mWb.w) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c5.2 .mWb.w) ⟨k.val, by omega⟩) .valid) = 0#1 ∧
        qget((qvec3Get qget(c6.2 .mWb.w) ⟨k.val, by omega⟩) .valid) = 0#1) := by
    intro c0 c1 c2 c3 c4 c5 c6 e1 e2 e3 e4 e5 e6 e7
      hc0 he1 hc1 he2 hc2 he3 hc3 he4 hc4 he5 hc5 he6 hc6 he7
    rw [hC0] at hc0; subst hc0
    have hE1 : e1.awPending = false ∧ e1.bValid = 0#1 ∧ e1.extMem = env0.extMem := by
      rw [he1]; exact (envStep_wr_cases env0 _).1 hAp hBv rfl rfl
    rw [hC1 e1 hE1.2.1] at hc1; subst hc1
    have hE2 : e2.awPending = false ∧ e2.bValid = 0#1 ∧ e2.extMem = env0.extMem := by
      rw [he2, ← hE1.2.2]; exact (envStep_wr_cases e1 _).1 hE1.1 hE1.2.1 rfl rfl
    rw [hC2 e2 hE2.2.1] at hc2; subst hc2
    have hE3 : e3.awPending = false ∧ e3.bValid = 0#1 ∧ e3.extMem = env0.extMem := by
      rw [he3, ← hE2.2.2]; exact (envStep_wr_cases e2 _).1 hE2.1 hE2.2.1 rfl rfl
    rw [hC3 e3 hE3.2.1] at hc3; subst hc3
    have hE4 : e4.awPending = true ∧ e4.awAddr = aAddr ∧ e4.awId = aId ∧
        e4.bValid = 0#1 ∧ e4.extMem = env0.extMem := by
      rw [he4, ← hE3.2.2]; exact (envStep_wr_cases e3 _).2.1 hE3.1 hE3.2.1 rfl rfl
    rw [hC4 e4 hE4.2.2.2.1] at hc4; subst hc4
    have hE5 : e5.awPending = false ∧ e5.bValid = 1#1 ∧ e5.bId = aId ∧
        e5.extMem = env0.extMem.writeMasked32 (wordAlign32 aAddr) wData wStrb := by
      rw [he5, ← hE4.2.1, ← hE4.2.2.1, ← hE4.2.2.2.2]
      exact (envStep_wr_cases e4 _).2.2.1 hE4.1 rfl rfl
    rw [hC5 e5 hE5.2.1] at hc5; subst hc5
    have hE6 : e6.awPending = false ∧ e6.bValid = 1#1 ∧ e6.bId = aId ∧
        e6.extMem = env0.extMem.writeMasked32 (wordAlign32 aAddr) wData wStrb := by
      rw [he6, ← hE5.2.2.1, ← hE5.2.2.2]
      exact (envStep_wr_cases e5 _).2.2.2.1 hE5.1 hE5.2.1 rfl rfl rfl
    rw [hC6 e6 hE6.2.1 hE6.2.2.1] at hc6; subst hc6
    have hE7 : e7.awPending = false ∧ e7.bValid = 0#1 ∧
        e7.extMem = env0.extMem.writeMasked32 (wordAlign32 aAddr) wData wStrb := by
      rw [he7, ← hE6.2.2.2]; exact (envStep_wr_cases e6 _).2.2.2.2 hE6.1 hE6.2.1 rfl rfl rfl
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, ?_, hE7.2.1, hE7.1, hE7.2.2, ?_⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun ⟨i, hi⟩ => ?_⟩
      match i, hi with | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro ⟨i, hi⟩
      match i, hi with
      | 0, _ | 1, _ =>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact hMain _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ### 3E. Whole-SoC & Whole-Chip Core + M2 Fabric Step Extraction -/

@[expose] def adWrIn (ad : AxiAxilAdapterOut.qtype.interp) : AxiMasterWrIn.qtype.interp :=
  (qget(ad.wrSlave.awready), qget(ad.wrSlave.wready), qget(ad.wrSlave.bid),
   qget(ad.wrSlave.bresp), 0#1, qget(ad.wrSlave.bvalid), ())

@[expose] def adRdIn (ad : AxiAxilAdapterOut.qtype.interp) : AxiMasterRdIn.qtype.interp :=
  (qget(ad.sArready), qget(ad.rdSlave.rid), qget(ad.rdSlave.rdata),
   qget(ad.rdSlave.rresp), qget(ad.rdSlave.rlast), 0#1, qget(ad.rdSlave.rvalid), ())

/-- Exact `CrossbarIn` built inside Phase 2 of `CramAxiSoc.qCramAxiSoc` from `(soc, inp)`:
M0/M1 slave responses come purely from `adapterCombOut soc.adapter{0,1}`, M2 comes directly
from `inp.{m2WrIn, m2RdIn}`, and slave channels come from `inp.{dbusAw, dbusW, dbusBready,
dbusAr, dbusRready}`. -/
@[expose] def cbInOfSoc (soc : CramAxiSocState.interp) (inp : CramAxiSocIn.interp) :
    CrossbarIn.qtype.interp :=
  let ad0 := (adapterCombOut (var := QType.interp) (fn := QType.interpFn)
    (.var qget(soc.adapter0))).interp
  let ad1 := (adapterCombOut (var := QType.interp) (fn := QType.interpFn)
    (.var qget(soc.adapter1))).interp
  (qget(inp.rst), qget(inp.dbusAw), qget(inp.dbusW), qget(inp.dbusBready),
   qget(inp.dbusAr), qget(inp.dbusRready),
   (QVec.cons (adWrIn ad0) (QVec.cons (adWrIn ad1) (QVec.cons qget(inp.m2WrIn) QVec.nil)), ()),
   (QVec.cons (adRdIn ad0) (QVec.cons (adRdIn ad1) (QVec.cons qget(inp.m2RdIn) QVec.nil)), ()), ())

/-- Synchronous reset (`tickAclkPos = 1#1 ∧ rst = 1#1`) establishes `CramAxiSocM2IdleInv` across
all `1,250` fabric flops (`754` crossbar + `2 × 248` adapters) from ANY `5,803`-FF SoC state. -/
private theorem cramAxiSocM2IdleInv_of_syncReset
    (soc : CramAxiSocState.interp) (inp : CramAxiSocIn.interp)
    (hPos : qget(inp.ticks.tickAclkPos) = 1#1) (hRst : qget(inp.rst) = 1#1) :
    CramAxiSocM2IdleInv (qCramAxiSoc.stepFn soc inp).1 := by
  rcases inp with ⟨⟨tkPos, tkAon, tkNeg, ⟨⟩⟩, rst, rest⟩
  dsimp only [QPath.get, QType.structGetAt] at hPos hRst
  subst hPos; subst hRst
  have hEq :
      let soc' := (qCramAxiSoc.stepFn soc ((1#1, tkAon, tkNeg, ()), 1#1, rest)).1
      qget(soc'.crossbar) =
        (qAxiCrossbar.stepFn qget(soc.crossbar)
          (cbInOfSoc soc ((1#1, tkAon, tkNeg, ()), 1#1, rest))).1 ∧
      qget(soc'.adapter0) = AxiAxilAdapterState.qtype.default ∧
      qget(soc'.adapter1) = AxiAxilAdapterState.qtype.default := by
    dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn, cbInOfSoc, adWrIn, adRdIn]
    repeat rw [FastWf.bindQFns_interp]
    generalize (qAxiCrossbar.step QType.interp QType.interpFn).interp = cbFn
    generalize (crossbarAsyncRstFn QType.interp QType.interpFn).interp = cbAsyncFn
    generalize (qAxiAxilAdapter.step QType.interp QType.interpFn).interp = adFn
    generalize (SramWrappers.qFdreCosim.step QType.interp QType.interpFn).interp = fdFn
    generalize (SramWrappers.qRam1024x32Unmasked.step QType.interp QType.interpFn).interp = ramFn
    generalize (CsrBus.csrBridgeFn QType.interp QType.interpFn).interp = brFn
    generalize (CsrSubsys.qCsrSubsys.step QType.interp QType.interpFn).interp = csrFn
    dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct, QVec.replicate, QVec.modify, QVec.getD, QExpr.btrue, QExpr.bfalse]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hEq.1]
    exact crossbarM2IdleInv_of_syncReset qget(soc.crossbar)
      (cbInOfSoc soc ((1#1, tkAon, tkNeg, ()), 1#1, rest)) rfl
  · rw [hEq.2.1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hEq.2.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 200000 in
/-- **Whole-SoC Crossbar & M0/M1 Adapter Extraction (`qCramAxiSoc_step_crossbar_and_adapters`):**
Whenever `tickAclkPos = 1#1 ∧ rst = 0#1`, stepping `qCramAxiSoc.stepFn soc inp`:
1. Advances `soc.crossbar` identically to `qAxiCrossbar.stepFn soc.crossbar (cbInOfSoc soc inp)`,
2. Exports all DBus slave returns (`dbusAwready, dbusWready, dbusB, dbusArready, dbusR`) and all
   M2 external master pins (`m2Aw, m2W, m2Bready, m2Ar, m2Rready`) identically from `qAxiCrossbar`,
3. Preserves `AdapterIdleInv` on `adapter0` (M0) and `adapter1` (M1) whenever the crossbar drives
   zero request valids onto M0/M1! -/
theorem qCramAxiSoc_step_crossbar_and_adapters
    (soc : CramAxiSocState.interp) (inp : CramAxiSocIn.interp)
    (hPos : qget(inp.ticks.tickAclkPos) = 1#1)
    (hRst : qget(inp.rst) = 0#1) :
    let socRes := qCramAxiSoc.stepFn soc inp
    let cbRes := qAxiCrossbar.stepFn qget(soc.crossbar) (cbInOfSoc soc inp)
    qget(socRes.1 .crossbar) = cbRes.1 ∧
    qget(socRes.2 .dbusAwready) = qget(cbRes.2 .sAwready) ∧
    qget(socRes.2 .dbusWready) = qget(cbRes.2 .sWready) ∧
    qget(socRes.2 .dbusB) = qget(cbRes.2 .sB) ∧
    qget(socRes.2 .dbusArready) = qget(cbRes.2 .sArready) ∧
    qget(socRes.2 .dbusR) = qget(cbRes.2 .sR) ∧
    qget(socRes.2 .m2Aw) = qvec3Get qget(cbRes.2 .mAw.ports) ⟨2, by decide⟩ ∧
    qget(socRes.2 .m2W) = qvec3Get qget(cbRes.2 .mWb.w) ⟨2, by decide⟩ ∧
    qget(socRes.2 .m2Bready) = qvec3Get qget(cbRes.2 .mWb.bready) ⟨2, by decide⟩ ∧
    qget(socRes.2 .m2Ar) = qvec3Get qget(cbRes.2 .mAr.ports) ⟨2, by decide⟩ ∧
    qget(socRes.2 .m2Rready) = qvec3Get qget(cbRes.2 .mRready) ⟨2, by decide⟩ ∧
    (AdapterIdleInv qget(soc.adapter0) →
      qget((qvec3Get qget(cbRes.2 .mAr.ports) ⟨0, by decide⟩) .valid) = 0#1 →
      qget((qvec3Get qget(cbRes.2 .mAw.ports) ⟨0, by decide⟩) .valid) = 0#1 →
      qget((qvec3Get qget(cbRes.2 .mWb.w) ⟨0, by decide⟩) .valid) = 0#1 →
      AdapterIdleInv qget(socRes.1 .adapter0)) ∧
    (AdapterIdleInv qget(soc.adapter1) →
      qget((qvec3Get qget(cbRes.2 .mAr.ports) ⟨1, by decide⟩) .valid) = 0#1 →
      qget((qvec3Get qget(cbRes.2 .mAw.ports) ⟨1, by decide⟩) .valid) = 0#1 →
      qget((qvec3Get qget(cbRes.2 .mWb.w) ⟨1, by decide⟩) .valid) = 0#1 →
      AdapterIdleInv qget(socRes.1 .adapter1)) := by
  rcases inp with ⟨⟨tkPos, tkAon, tkNeg, ⟨⟩⟩, rst, rest⟩
  dsimp only [QPath.get, QType.structGetAt] at hPos hRst
  subst hPos; subst hRst
  let inp0 : CramAxiSocIn.interp := ((1#1, tkAon, tkNeg, ()), 0#1, rest)
  let cbRes := qAxiCrossbar.stepFn qget(soc.crossbar) (cbInOfSoc soc inp0)
  have hQVec3 : ∀ {α : Type} (v : QVec α 3) (d : α),
      v.getD d 0 = qvec3Get v ⟨0, by decide⟩ ∧
      v.getD d 1 = qvec3Get v ⟨1, by decide⟩ ∧
      v.getD d 2 = qvec3Get v ⟨2, by decide⟩ := by
    intro α v d
    match v with | .cons _ (.cons _ (.cons _ .nil)) => exact ⟨rfl, rfl, rfl⟩
  have hCore :
      let socRes := qCramAxiSoc.stepFn soc inp0
      qget(socRes.1 .crossbar) = cbRes.1 ∧
      qget(socRes.2 .dbusAwready) = qget(cbRes.2 .sAwready) ∧
      qget(socRes.2 .dbusWready) = qget(cbRes.2 .sWready) ∧
      qget(socRes.2 .dbusB) = qget(cbRes.2 .sB) ∧
      qget(socRes.2 .dbusArready) = qget(cbRes.2 .sArready) ∧
      qget(socRes.2 .dbusR) = qget(cbRes.2 .sR) ∧
      qget(socRes.2 .m2Aw) = qvec3Get qget(cbRes.2 .mAw.ports) ⟨2, by decide⟩ ∧
      qget(socRes.2 .m2W) = qvec3Get qget(cbRes.2 .mWb.w) ⟨2, by decide⟩ ∧
      qget(socRes.2 .m2Bready) = qvec3Get qget(cbRes.2 .mWb.bready) ⟨2, by decide⟩ ∧
      qget(socRes.2 .m2Ar) = qvec3Get qget(cbRes.2 .mAr.ports) ⟨2, by decide⟩ ∧
      qget(socRes.2 .m2Rready) = qvec3Get qget(cbRes.2 .mRready) ⟨2, by decide⟩ ∧
      (∃ ad0In : AxiAxilAdapterIn.qtype.interp,
        qget(ad0In.sAr.valid) = qget((qvec3Get qget(cbRes.2 .mAr.ports) ⟨0, by decide⟩) .valid) ∧
        qget(ad0In.sAw.valid) = qget((qvec3Get qget(cbRes.2 .mAw.ports) ⟨0, by decide⟩) .valid) ∧
        qget(ad0In.sW.valid) = qget((qvec3Get qget(cbRes.2 .mWb.w) ⟨0, by decide⟩) .valid) ∧
        qget(socRes.1 .adapter0) = (qAxiAxilAdapter.stepFn qget(soc.adapter0) ad0In).1) ∧
      (∃ ad1In : AxiAxilAdapterIn.qtype.interp,
        qget(ad1In.sAr.valid) = qget((qvec3Get qget(cbRes.2 .mAr.ports) ⟨1, by decide⟩) .valid) ∧
        qget(ad1In.sAw.valid) = qget((qvec3Get qget(cbRes.2 .mAw.ports) ⟨1, by decide⟩) .valid) ∧
        qget(ad1In.sW.valid) = qget((qvec3Get qget(cbRes.2 .mWb.w) ⟨1, by decide⟩) .valid) ∧
        qget(socRes.1 .adapter1) = (qAxiAxilAdapter.stepFn qget(soc.adapter1) ad1In).1) := by
    dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn, cbRes, cbInOfSoc,
      adWrIn, adRdIn, inp0]
    repeat rw [FastWf.bindQFns_interp]
    generalize (qAxiCrossbar.step QType.interp QType.interpFn).interp = cbFn
    generalize (crossbarAsyncRstFn QType.interp QType.interpFn).interp = cbAsyncFn
    generalize (qAxiAxilAdapter.step QType.interp QType.interpFn).interp = adFn
    generalize (SramWrappers.qFdreCosim.step QType.interp QType.interpFn).interp = fdFn
    generalize (SramWrappers.qRam1024x32Unmasked.step QType.interp QType.interpFn).interp = ramFn
    generalize (CsrBus.csrBridgeFn QType.interp QType.interpFn).interp = brFn
    generalize (CsrSubsys.qCsrSubsys.step QType.interp QType.interpFn).interp = csrFn
    dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct, addrToAdapter, wToAdapter, QVec.replicate, QVec.modify,
      QExpr.btrue, QExpr.bfalse]
    have h02 : (0#2 : BitVec 2).toNat = 0 := rfl
    have h12 : (1#2 : BitVec 2).toNat = 1 := rfl
    have h22 : (2#2 : BitVec 2).toNat = 2 := rfl
    simp only [h02, h12, h22]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      (hQVec3 _ _).2.2, (hQVec3 _ _).2.2, (hQVec3 _ _).2.2, (hQVec3 _ _).2.2, (hQVec3 _ _).2.2,
      ⟨_, ?_, ?_, ?_, rfl⟩, ⟨_, ?_, ?_, ?_, rfl⟩⟩
    · exact congrArg (fun c : AxiAddrChan.qtype.interp => qget(c.valid)) (hQVec3 _ _).1
    · exact congrArg (fun c : AxiAddrChan.qtype.interp => qget(c.valid)) (hQVec3 _ _).1
    · exact congrArg (fun c : AxiWChan.qtype.interp => qget(c.valid)) (hQVec3 _ _).1
    · exact congrArg (fun c : AxiAddrChan.qtype.interp => qget(c.valid)) (hQVec3 _ _).2.1
    · exact congrArg (fun c : AxiAddrChan.qtype.interp => qget(c.valid)) (hQVec3 _ _).2.1
    · exact congrArg (fun c : AxiWChan.qtype.interp => qget(c.valid)) (hQVec3 _ _).2.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ⟨ad0In, ha0r, ha0w, ha0d, ha0s⟩,
          ⟨ad1In, ha1r, ha1w, ha1d, ha1s⟩⟩ := hCore
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_⟩
  · intro hAd0 hR0 hW0 hD0
    rw [ha0s]
    exact adapterIdleInv_preserved qget(soc.adapter0) ad0In hAd0
      (ha0r.trans hR0) (ha0w.trans hW0) (ha0d.trans hD0)
  · intro hAd1 hR1 hW1 hD1
    rw [ha1s]
    exact adapterIdleInv_preserved qget(soc.adapter1) ad1In hAd1
      (ha1r.trans hR1) (ha1w.trans hW1) (ha1d.trans hD1)

private theorem mkSocInFromMoore_feedRamsToBaochip1x
    (cpu : Core.CpuAclkState.interp) (axi : DbusAxi.DbusAxiOut.interp)
    (dbg : Debug.DebugAclkMooreOut.interp) (cRams : CacheRams16)
    (w : Baochip1xSiliconWrapIn.interp) :
    mkSocInFromMoore cpu axi dbg qget((feedRamsToBaochip1x cRams w) .ticks)
      qget((feedRamsToBaochip1x cRams w) .func) =
    mkSocInFromMoore cpu axi dbg qget(w.ticks) qget(w.func) := by
  rcases w with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm, trim,
    cExt, mExt, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [feedRamsToBaochip1x, feedRamsToBaochip1xIn, mkSocInFromMoore,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]

private theorem mkVexInFromSocOut_feedRamsToBaochip1x
    (cRams : CacheRams16) (w : Baochip1xSiliconWrapIn.interp) (sOut : CramAxiSocOut.interp) :
    mkVexInFromSocOut qget((feedRamsToBaochip1x cRams w) .ticks)
      qget((feedRamsToBaochip1x cRams w) .func)
      qget((feedRamsToBaochip1x cRams w) .func.cacheSramExt) sOut =
    Invariants.CoreRefinesDispatch.feedRamsToVexCore cRams
      (mkVexInFromSocOut qget(w.ticks) qget(w.func) qget(w.func.cacheSramExt) sOut) := by
  rcases w with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm, trim,
    ⟨aclk, trm, cB, cA, rB, rIT, rDT, rDD, qB, qIT, qDT, qDD, ⟨⟩⟩, mExt, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [feedRamsToBaochip1x, feedRamsToBaochip1xIn, feedRamsToCacheSramExt,
    Invariants.CoreRefinesDispatch.feedRamsToVexCore, mkVexInFromSocOut,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]

private theorem vexInOfBaochip1x_feedRamsToBaochip1x
    (st : Baochip1xState.interp) (cRams : CacheRams16) (w : Baochip1xSiliconWrapIn.interp) :
    vexInOfBaochip1x st (feedRamsToBaochip1x cRams w) =
      Invariants.CoreRefinesDispatch.feedRamsToVexCore cRams (vexInOfBaochip1x st w) := by
  have hS : socInOfBaochip1x st qget((feedRamsToBaochip1x cRams w) .ticks)
      qget((feedRamsToBaochip1x cRams w) .func) =
      socInOfBaochip1x st qget(w.ticks) qget(w.func) :=
    mkSocInFromMoore_feedRamsToBaochip1x _ _ _ cRams w
  have hO :
      (qCramAxiSoc.stepFn qget(st.soc)
        (socInOfBaochip1x st qget((feedRamsToBaochip1x cRams w) .ticks)
          qget((feedRamsToBaochip1x cRams w) .func))).2 =
      (qCramAxiSoc.stepFn qget(st.soc)
        (socInOfBaochip1x st qget(w.ticks) qget(w.func))).2 :=
    congrArg (fun x => (qCramAxiSoc.stepFn qget(st.soc) x).2) hS
  have h1 : ∀ (s1 s2 : CramAxiSocOut.interp), s1 = s2 →
      mkVexInFromSocOut qget((feedRamsToBaochip1x cRams w) .ticks)
        qget((feedRamsToBaochip1x cRams w) .func)
        qget((feedRamsToBaochip1x cRams w) .func.cacheSramExt) s1 =
      Invariants.CoreRefinesDispatch.feedRamsToVexCore cRams
        (mkVexInFromSocOut qget(w.ticks) qget(w.func) qget(w.func.cacheSramExt) s2) := by
    rintro s _ rfl
    exact mkVexInFromSocOut_feedRamsToBaochip1x cRams w s
  exact h1 _ _ hO

private theorem feedChipRams18_bus_pins (rams : ChipRams18) (env : Bao1xBusEnvState)
    (w : Baochip1xSiliconWrapIn.interp) :
    let _e := feedChipRams18 rams (feedChipBusEnv env w)
    qget((qget(_e.func)) .ibusRsp) = env.ibusRsp ∧
    qget((qget(_e.func)) .m2RdIn.rvalid) = env.rValid ∧
    qget((qget(_e.func)) .m2WrIn.bvalid) = env.bValid := by
  rcases w with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm, trim,
    cExt, mExt, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [feedChipRams18, feedChipRams18In, feedChipBusEnv, feedChipBusEnvIn,
    Bao1xBusEnvState.m2RdIn, Bao1xBusEnvState.m2WrIn, AxiMasterRdIn.toQ, AxiMasterWrIn.toQ,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
  exact ⟨rfl, rfl, rfl⟩

private theorem bao1xCleanPins_eff_and_mbox (rams : ChipRams18) (env : Bao1xBusEnvState)
    (w : Baochip1xSiliconWrapIn.interp) (hClean : Bao1xCleanPins w) :
    let _e := feedChipRams18 rams (feedChipBusEnv env w)
    let _m := feedMboxToBaochip1x rams.mbox (feedChipBusEnv env w)
    qget(_e.ticks) = ClockTicks5.allActive ∧
    qget(_e.testSe) = 0#1 ∧
    qget(_e.func.cacheSramExt.cmAtpg) = 0#1 ∧
    qget((qget(_e.func)) .rst) = 0#1 ∧
    qget(_m.ticks) = ClockTicks5.allActive ∧
    qget(_m.testSe) = 0#1 ∧
    qget(_m.func.cacheSramExt.cmBist) = 0#1 ∧
    qget(_m.func.cacheSramExt.cmAtpg) = 0#1 := by
  rcases hClean with ⟨⟨hSe, _, _, hCB, hCA, _, _, _⟩, hTks, hRst, _, _, _, _⟩
  rcases w with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm, trim,
    ⟨aclk, trm, cB, cA, rB, rIT, rDT, rDD, qB, qIT, qDT, qDD, ⟨⟩⟩, mExt, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hSe hCB hCA hTks hRst
  dsimp only [feedChipRams18, feedChipRams18In, feedMboxToBaochip1x, feedMboxToBaochip1xIn,
    feedRamsToCacheSramExt, feedChipBusEnv, feedChipBusEnvIn,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
  exact ⟨hTks, hSe, hCA, hRst, hTks, hSe, hCB, hCA⟩

private theorem cbInOfSoc_mkSoc_projs (soc : CramAxiSocState.interp)
    (cpu : Core.CpuAclkState.interp) (axi : DbusAxi.DbusAxiOut.interp)
    (dbg : Debug.DebugAclkMooreOut.interp) (inp : Baochip1xIn.interp) :
    let sIn := mkSocInFromMoore cpu axi dbg ClockTicks5.allActive inp
    let _cIn := cbInOfSoc soc sIn
    qget(sIn.ticks.tickAclkPos) = 1#1 ∧
    qget(sIn.rst) = qget(inp.rst) ∧
    qget(_cIn.rst) = qget(sIn.rst) ∧
    qget((qvec3Get qget(_cIn.mRd.ports) ⟨0, by decide⟩) .rvalid) = qget(soc.adapter0.rd.sR.rvalid) ∧
    qget((qvec3Get qget(_cIn.mRd.ports) ⟨1, by decide⟩) .rvalid) = qget(soc.adapter1.rd.sR.rvalid) ∧
    qget((qvec3Get qget(_cIn.mRd.ports) ⟨2, by decide⟩) .rvalid) = qget(inp.m2RdIn.rvalid) ∧
    qget((qvec3Get qget(_cIn.mWr.ports) ⟨0, by decide⟩) .bvalid) =
      qget(soc.adapter0.wr.sOut.bvalid) ∧
    qget((qvec3Get qget(_cIn.mWr.ports) ⟨1, by decide⟩) .bvalid) =
      qget(soc.adapter1.wr.sOut.bvalid) ∧
    qget((qvec3Get qget(_cIn.mWr.ports) ⟨2, by decide⟩) .bvalid) = qget(inp.m2WrIn.bvalid) ∧
    qget(_cIn.sAr.valid) = qget(axi.axiAr.valid) ∧
    qget(_cIn.sAr.addr) = qget(axi.axiAr.addr) ∧
    qget(_cIn.sAw.valid) = qget(axi.axiAw.valid) ∧
    qget(_cIn.sAw.addr) = qget(axi.axiAw.addr) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem vexInOfBaochip1x_projs (st : Baochip1xState.interp)
    (e : Baochip1xSiliconWrapIn.interp) (hTks : qget(e.ticks) = ClockTicks5.allActive) :
    let _vIn := vexInOfBaochip1x st e
    let _sOut := (qCramAxiSoc.stepFn qget(st.soc)
      (socInOfBaochip1x st ClockTicks5.allActive qget(e.func))).2
    qget(_vIn.ibusRsp) = qget((qget(e.func)) .ibusRsp) ∧
    qget(_vIn.dbusAxi) =
      (qget(_sOut.dbusAwready), qget(_sOut.dbusWready), qget(_sOut.dbusB),
       qget(_sOut.dbusArready), qget(_sOut.dbusR), ()) := by
  have h1 : ∀ (t : ClockTicks5.qtype.interp) (sOut : CramAxiSocOut.interp),
      qget((mkVexInFromSocOut t qget(e.func) qget(e.func.cacheSramExt) sOut) .ibusRsp) =
        qget((qget(e.func)) .ibusRsp) ∧
      qget((mkVexInFromSocOut t qget(e.func) qget(e.func.cacheSramExt) sOut) .dbusAxi) =
        (qget(sOut.dbusAwready), qget(sOut.dbusWready), qget(sOut.dbusB),
         qget(sOut.dbusArready), qget(sOut.dbusR), ()) := fun _ _ => ⟨rfl, rfl⟩
  refine ⟨(h1 _ _).1, ?_⟩
  have hUnf : vexInOfBaochip1x st e =
      mkVexInFromSocOut qget(e.ticks) qget(e.func) qget(e.func.cacheSramExt)
        (qCramAxiSoc.stepFn qget(st.soc) (socInOfBaochip1x st qget(e.ticks) qget(e.func))).2 := rfl
  rw [hUnf, hTks]
  exact (h1 _ _).2

set_option maxRecDepth 200000 in
private theorem baochip1x_step_decomp
    (s : Baochip1xState.interp) (e : Baochip1xSiliconWrapIn.interp)
    (hTk : qget(e.ticks) = ClockTicks5.allActive) (hS : qget(e.testSe) = 0#1)
    (hCa : qget(e.func.cacheSramExt.cmAtpg) = 0#1) :
    let res := qBaochip1xSiliconWrap.stepFn s e
    let socRes := qCramAxiSoc.stepFn qget(s.soc)
      (socInOfBaochip1x s ClockTicks5.allActive qget(e.func))
    let vexRes := Core.qVexRiscvCore.stepFn qget(s.vexCore) (vexInOfBaochip1x s e)
    qget(res.1 .soc) = socRes.1 ∧
    qget(res.2 .ibusCmd) = qget(vexRes.2 .ibusCmd) ∧
    qget(res.2 .m2Aw) = qget(socRes.2 .m2Aw) ∧
    qget(res.2 .m2W) = qget(socRes.2 .m2W) ∧
    qget(res.2 .m2Bready) = qget(socRes.2 .m2Bready) ∧
    qget(res.2 .m2Ar) = qget(socRes.2 .m2Ar) ∧
    qget(res.2 .m2Rready) = qget(socRes.2 .m2Rready) := by
  rcases s with ⟨vexSt, sramSt, socSt, ⟨⟩⟩
  rcases e with ⟨tks, tSe, ⟨rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm, trim,
    ⟨aclk, trm, cB, cA, rB, rIT, rDT, rDD, qB, qIT, qDT, qDD, ⟨⟩⟩, mExt, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hTk hS hCa
  subst hTk; subst hS; subst hCa
  match qB, qIT, qDT, qDD with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 .nil))),
    .cons i0 (.cons i1 (.cons i2 (.cons i3 .nil))),
    .cons t0 (.cons t1 (.cons t2 (.cons t3 .nil))),
    .cons d0 (.cons d1 (.cons d2 (.cons d3 .nil))) =>
  let st0 : Baochip1xState.interp := (vexSt, sramSt, socSt, ())
  let inp0 : Baochip1xIn.interp :=
    (rst, jTr, j, iRsp, iMon, pRsp, m2W, m2R, irqs, eMb, dU, dMm, trim,
      (aclk, trm, cB, 0#1, rB, rIT, rDT, rDD,
        .cons b0 (.cons b1 (.cons b2 (.cons b3 .nil))),
        .cons i0 (.cons i1 (.cons i2 (.cons i3 .nil))),
        .cons t0 (.cons t1 (.cons t2 (.cons t3 .nil))),
        .cons d0 (.cons d1 (.cons d2 (.cons d3 .nil))), ()), mExt, ())
  change
    let res := qBaochip1xSiliconWrap.stepFn st0 (ClockTicks5.allActive, 0#1, inp0, ())
    let socRes := qCramAxiSoc.stepFn qget(st0.soc)
      (socInOfBaochip1x st0 ClockTicks5.allActive inp0)
    let vexRes := Core.qVexRiscvCore.stepFn qget(st0.vexCore)
      (vexInOfBaochip1x st0 (ClockTicks5.allActive, 0#1, inp0, ()))
    qget(res.1 .soc) = socRes.1 ∧
    qget(res.2 .ibusCmd) = qget(vexRes.2 .ibusCmd) ∧
    qget(res.2 .m2Aw) = qget(socRes.2 .m2Aw) ∧
    qget(res.2 .m2W) = qget(socRes.2 .m2W) ∧
    qget(res.2 .m2Bready) = qget(socRes.2 .m2Bready) ∧
    qget(res.2 .m2Ar) = qget(socRes.2 .m2Ar) ∧
    qget(res.2 .m2Rready) = qget(socRes.2 .m2Rready)
  rw [qBaochip1xSiliconWrap_functional_transparent, qBaochip1x_stepFn_eq]
  dsimp only [baochip1xCoreStepFn]
  erw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
       FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  dsimp only [vexInOfBaochip1x, socInOfBaochip1x, st0, inp0, QSeqModule.stepFn, combEval]
  generalize (DbusAxi.dbusAxiFullOut.body QType.interp QType.interpFn).interp = fAxi
  generalize (Debug.debugAclkMooreOut.body QType.interp QType.interpFn).interp = fDbg
  generalize (qCramAxiSoc.step QType.interp QType.interpFn).interp = fSoc
  generalize (Core.qVexRiscvCore.step QType.interp QType.interpFn).interp = fVex
  generalize (stepVexCacheSramsFn QType.interp QType.interpFn).interp = fSram
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, mkSocInFromMoore, mkVexInFromSocOut, ClockTicks5.allActive,
    QVec.getD, QVec.replicate, QVec.modify]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem qpath_soc_projs (s : Baochip1xState.interp) (soc : CramAxiSocState.interp)
    (cb : CrossbarState.qtype.interp) (rd : CrossbarRdState.qtype.interp)
    (wr : CrossbarWrState.qtype.interp)
    (h1 : qget(s.soc) = soc) (h2 : qget(soc.crossbar) = cb)
    (h3 : qget(cb.rd) = rd) (h4 : qget(cb.wr) = wr) :
    qget(s.soc.crossbar) = cb ∧ qget(s.soc.crossbar.rd) = rd ∧ qget(s.soc.crossbar.wr) = wr ∧
    qget(s.soc.adapter0) = qget(soc.adapter0) ∧ qget(s.soc.adapter1) = qget(soc.adapter1) := by
  subst h1; subst h2; subst h3; subst h4; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem qpath_dbus_eq (sO : CramAxiSocOut.interp) (cO : CrossbarOut.qtype.interp)
    (h1 : qget(sO.dbusAwready) = qget(cO.sAwready))
    (h2 : qget(sO.dbusWready) = qget(cO.sWready)) (h3 : qget(sO.dbusB) = qget(cO.sB))
    (h4 : qget(sO.dbusArready) = qget(cO.sArready)) (h5 : qget(sO.dbusR) = qget(cO.sR)) :
    (qget(sO.dbusAwready), qget(sO.dbusWready), qget(sO.dbusB), qget(sO.dbusArready),
     qget(sO.dbusR), ()) =
    (qget(cO.sAwready), qget(cO.sWready), qget(cO.sB), qget(cO.sArready),
     qget(cO.sR), ()) := by
  rw [h1, h2, h3, h4, h5]

private theorem qpath_rd_acc_lift (s : Baochip1xState.interp) (rd : CrossbarRdState.qtype.interp)
    (hEq : qget(s.soc.crossbar.rd) = rd)
    (h1 : qget(rd.addr.ctrl.state) = 1#1) (h2 : qget(rd.addr.ctrl.mAvalid) = 1#1)
    (h3 : qget(rd.addr.ctrl.mSelect) = AxiAperture.m2.toQ)
    (h4 : qget(rd.addr.ctrl.mDecerr) = 0#1) (h5 : qget(rd.addr.ctrl.mRcValid) = 0#1) :
    qget(s.soc.crossbar.rd.addr.ctrl.state) = 1#1 ∧
    qget(s.soc.crossbar.rd.addr.ctrl.mAvalid) = 1#1 ∧
    qget(s.soc.crossbar.rd.addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧
    qget(s.soc.crossbar.rd.addr.ctrl.mDecerr) = 0#1 ∧
    qget(s.soc.crossbar.rd.addr.ctrl.mRcValid) = 0#1 := by
  subst hEq; exact ⟨h1, h2, h3, h4, h5⟩

private theorem qpath_wr_acc_lift (s : Baochip1xState.interp) (wr : CrossbarWrState.qtype.interp)
    (hEq : qget(s.soc.crossbar.wr) = wr)
    (h1 : qget(wr.addr.ctrl.state) = 1#1) (h2 : qget(wr.addr.ctrl.mAvalid) = 1#1)
    (h3 : qget(wr.addr.ctrl.mSelect) = AxiAperture.m2.toQ)
    (h4 : qget(wr.addr.ctrl.mDecerr) = 0#1) (h5 : qget(wr.addr.ctrl.mRcValid) = 0#1)
    (h6 : qget(wr.mWcValid) = 1#1) :
    qget(s.soc.crossbar.wr.addr.ctrl.state) = 1#1 ∧
    qget(s.soc.crossbar.wr.addr.ctrl.mAvalid) = 1#1 ∧
    qget(s.soc.crossbar.wr.addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧
    qget(s.soc.crossbar.wr.addr.ctrl.mDecerr) = 0#1 ∧
    qget(s.soc.crossbar.wr.addr.ctrl.mRcValid) = 0#1 ∧
    qget(s.soc.crossbar.wr.mWcValid) = 1#1 := by
  subst hEq; exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem qpath_cb_ports_eq (cO : CrossbarOut.qtype.interp)
    (rO : CrossbarRdOut.qtype.interp) (wO : CrossbarWrOut.qtype.interp)
    (hAr : qget(cO.mAr) = qget(rO.mAr)) (hAw : qget(cO.mAw) = qget(wO.mAw))
    (hWb : qget(cO.mWb) = qget(wO.mWb)) (k : Fin 3) :
    qget((qvec3Get qget(cO.mAr.ports) k) .valid) = qget((qvec3Get qget(rO.mAr.ports) k) .valid) ∧
    qget((qvec3Get qget(cO.mAw.ports) k) .valid) = qget((qvec3Get qget(wO.mAw.ports) k) .valid) ∧
    qget((qvec3Get qget(cO.mWb.w) k) .valid) = qget((qvec3Get qget(wO.mWb.w) k) .valid) :=
  ⟨congrArg (fun _a : AxiMasterAddrArray3.qtype.interp =>
      qget((qvec3Get qget(_a.ports) k) .valid)) hAr,
   congrArg (fun _a : AxiMasterAddrArray3.qtype.interp =>
      qget((qvec3Get qget(_a.ports) k) .valid)) hAw,
   congrArg (fun _wb : AxiMasterWArray3.qtype.interp =>
      qget((qvec3Get qget(_wb.w) k) .valid)) hWb⟩

/-- **Whole-Chip `11,548`-FF Core & M2 Fabric Step Extraction (`baochip1x_step_core_and_m2`):**
Composes `Baochip1xRefinesRv32.baochip1xSiliconWrap_step_vex_eq`,
`BusModel.feedChipBusEnv_comm_feedChipRams18`, `qCramAxiSoc_step_crossbar_and_adapters`, and
`qAxiCrossbar_{rd,wr}_m2_accept`: for ANY `Bao1xCleanPins wInp`,
`effIn := feedChipRams18 rams (feedChipBusEnv env wInp)` satisfies:
1. `effIn = feedChipBusEnv env (feedChipRams18 rams wInp)`,
2. `st.vexCore` advances identically to `Core.qVexRiscvCore.stepFn st.vexCore vexIn` and projects
   all `16` cache SRAM commands identically to `projCmdsFromCoreOut`,
3. **Zero-latency Port-E1 IBus:** `vexIn.ibusRsp = env.ibusRsp` and `out.ibusCmd = vexOut.ibusCmd`,
4. **Exact `CramAxiSoc` → `qAxiCrossbar` extraction:** `res.1 .soc.crossbar = cbRes.1`, all M2 pins
   equal `cbRes.2` port 2, and `vexIn.dbusAxi` receives `cbRes.2` slave return signals directly,
5. **M2-aperture routing & M0/M1 adapter isolation** under `CramAxiSocM2IdleInv qget(st.soc)`. -/
theorem baochip1x_step_core_and_m2
    (st : Baochip1xState.interp) (rams : ChipRams18) (env : Bao1xBusEnvState)
    (wInp : Baochip1xSiliconWrapIn.interp) (hClean : Bao1xCleanPins wInp) :
    let effIn := feedChipRams18 rams (feedChipBusEnv env wInp)
    let res := qBaochip1xSiliconWrap.stepFn st effIn
    let vexIn := vexInOfBaochip1x st effIn
    let vexRes := Core.qVexRiscvCore.stepFn qget(st.vexCore) vexIn
    let socIn := socInOfBaochip1x st ClockTicks5.allActive qget(effIn.func)
    let cbRes := qAxiCrossbar.stepFn qget(st.soc.crossbar) (cbInOfSoc qget(st.soc) socIn)
    let _axiOut := combEval DbusAxi.dbusAxiFullOut qget(st.vexCore.cpuAclk.dbusAxi)
    effIn = feedChipBusEnv env (feedChipRams18 rams wInp) ∧
    qget(res.1 .vexCore) = vexRes.1 ∧
    projCmdsFromBaochip1xOut res.2 = projCmdsFromCoreOut vexRes.2 ∧
    qget(vexIn.ibusRsp) = env.ibusRsp ∧
    qget(res.2 .ibusCmd) = qget(vexRes.2 .ibusCmd) ∧
    qget(res.1 .soc.crossbar) = cbRes.1 ∧
    qget(res.2 .m2Aw) = qvec3Get qget(cbRes.2 .mAw.ports) ⟨2, by decide⟩ ∧
    qget(res.2 .m2W) = qvec3Get qget(cbRes.2 .mWb.w) ⟨2, by decide⟩ ∧
    qget(res.2 .m2Bready) = qvec3Get qget(cbRes.2 .mWb.bready) ⟨2, by decide⟩ ∧
    qget(res.2 .m2Ar) = qvec3Get qget(cbRes.2 .mAr.ports) ⟨2, by decide⟩ ∧
    qget(res.2 .m2Rready) = qvec3Get qget(cbRes.2 .mRready) ⟨2, by decide⟩ ∧
    qget(vexIn.dbusAxi) =
      (qget(cbRes.2 .sAwready), qget(cbRes.2 .sWready), qget(cbRes.2 .sB),
       qget(cbRes.2 .sArready), qget(cbRes.2 .sR), ()) ∧
    (CramAxiSocM2IdleInv qget(st.soc) → env.rValid = 0#1 →
      qget(_axiOut.axiAr.valid) = 1#1 → InM2Addr qget(_axiOut.axiAr.addr) →
      qget(res.1 .soc.crossbar.rd.addr.ctrl.state) = 1#1 ∧
      qget(res.1 .soc.crossbar.rd.addr.ctrl.mAvalid) = 1#1 ∧
      qget(res.1 .soc.crossbar.rd.addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧
      qget(res.1 .soc.crossbar.rd.addr.ctrl.mDecerr) = 0#1 ∧
      qget(res.1 .soc.crossbar.rd.addr.ctrl.mRcValid) = 0#1) ∧
    (CramAxiSocM2IdleInv qget(st.soc) → env.bValid = 0#1 →
      qget(_axiOut.axiAw.valid) = 1#1 → InM2Addr qget(_axiOut.axiAw.addr) →
      qget(res.1 .soc.crossbar.wr.addr.ctrl.state) = 1#1 ∧
      qget(res.1 .soc.crossbar.wr.addr.ctrl.mAvalid) = 1#1 ∧
      qget(res.1 .soc.crossbar.wr.addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧
      qget(res.1 .soc.crossbar.wr.addr.ctrl.mDecerr) = 0#1 ∧
      qget(res.1 .soc.crossbar.wr.addr.ctrl.mRcValid) = 0#1 ∧
      qget(res.1 .soc.crossbar.wr.mWcValid) = 1#1) ∧
    (CramAxiSocM2IdleInv qget(st.soc) → env.rValid = 0#1 → env.bValid = 0#1 →
      (qget(_axiOut.axiAr.valid) = 0#1 ∨ InM2Addr qget(_axiOut.axiAr.addr)) →
      (qget(_axiOut.axiAw.valid) = 0#1 ∨ InM2Addr qget(_axiOut.axiAw.addr)) →
      AdapterIdleInv qget(res.1 .soc.adapter0) ∧ AdapterIdleInv qget(res.1 .soc.adapter1)) := by
  extract_lets effIn res vexIn vexRes socIn cbRes axiOut
  obtain ⟨hTks, hSe, hCA, hRst, hMTks, hMSe, hMCB, hMCA⟩ :=
    bao1xCleanPins_eff_and_mbox rams env wInp hClean
  let mboxBusIn := feedMboxToBaochip1x rams.mbox (feedChipBusEnv env wInp)
  have hFactor : effIn = feedRamsToBaochip1x rams.cache mboxBusIn :=
    feedChipRams18_eq_feedCache_feedMbox rams (feedChipBusEnv env wInp)
  have hVexInEq : vexIn =
      Invariants.CoreRefinesDispatch.feedRamsToVexCore rams.cache
        (vexInOfBaochip1x st mboxBusIn) := by
    change vexInOfBaochip1x st effIn = _; rw [hFactor]
    exact vexInOfBaochip1x_feedRamsToBaochip1x st rams.cache mboxBusIn
  have hResDef : qBaochip1xSiliconWrap.stepFn st effIn = res := rfl
  have hVexResDef : Core.qVexRiscvCore.stepFn qget(st.vexCore) vexIn = vexRes := rfl
  let socRes := qCramAxiSoc.stepFn qget(st.soc) socIn
  have hSocResDef : qCramAxiSoc.stepFn qget(st.soc) socIn = socRes := rfl
  let cbIn := cbInOfSoc qget(st.soc) socIn
  have hCbResDef : qAxiCrossbar.stepFn qget(st.soc.crossbar) cbIn = cbRes := rfl
  have hVex := baochip1xSiliconWrap_step_vex_eq st rams.cache mboxBusIn hMTks hMSe hMCB hMCA
  rw [← hFactor, ← hVexInEq, hResDef, hVexResDef] at hVex
  have hSocInDef : socInOfBaochip1x st ClockTicks5.allActive qget(effIn.func) = socIn := rfl
  have hVexInDef : vexInOfBaochip1x st effIn = vexIn := rfl
  have hDec := baochip1x_step_decomp st effIn hTks hSe hCA
  rw [hSocInDef, hVexInDef, hResDef, hSocResDef, hVexResDef] at hDec
  obtain ⟨hBusIb, hBusRv, hBusBv⟩ := feedChipRams18_bus_pins rams env wInp
  obtain ⟨hSocPos, hSocRstEq, hCbRstEq, hCbRd0, hCbRd1, hCbRd2p, hCbWr0, hCbWr1, hCbWr2p,
    hCbArVal, hCbArAddr, hCbAwVal, hCbAwAddr⟩ :=
    cbInOfSoc_mkSoc_projs qget(st.soc) qget(st.vexCore.cpuAclk) axiOut
      (combEval Debug.debugAclkMooreOut qget(st.vexCore.debugAclk)) qget(effIn.func)
  have hSocRst : qget(socIn.rst) = 0#1 := hSocRstEq.trans hRst
  have hCbRst : qget(cbIn.rst) = 0#1 := hCbRstEq.trans hSocRst
  have hCbRd2 := hCbRd2p.trans hBusRv; have hCbWr2 := hCbWr2p.trans hBusBv
  have hSoc := qCramAxiSoc_step_crossbar_and_adapters qget(st.soc) socIn hSocPos hSocRst
  have hCbStEq : qget((qget(st.soc)) .crossbar) = qget(st.soc.crossbar) := rfl
  have hAd0StEq : qget((qget(st.soc)) .adapter0) = qget(st.soc.adapter0) := rfl
  have hAd1StEq : qget((qget(st.soc)) .adapter1) = qget(st.soc.adapter1) := rfl
  rw [hCbStEq, hAd0StEq, hAd1StEq, hSocResDef, hCbResDef] at hSoc
  have hSp := qAxiCrossbar_stepFn_split qget(st.soc.crossbar) cbIn
  have hRdStEq : qget((qget(st.soc.crossbar)) .rd) = qget(st.soc.crossbar.rd) := rfl
  have hWrStEq : qget((qget(st.soc.crossbar)) .wr) = qget(st.soc.crossbar.wr) := rfl
  rw [hCbRst, hRdStEq, hWrStEq, hCbResDef] at hSp
  obtain ⟨hIb0, hDb0⟩ := vexInOfBaochip1x_projs st effIn hTks
  rw [hVexInDef] at hIb0; rw [hSocInDef, hVexInDef, hSocResDef] at hDb0
  obtain ⟨hResCb, hResRd, hResWr, hAd0Eq, hAd1Eq⟩ :=
    qpath_soc_projs res.1 socRes.1 cbRes.1 _ _ hDec.1 hSoc.1 hSp.1 hSp.2.1
  have hDb := hDb0.trans (qpath_dbus_eq socRes.2 cbRes.2 hSoc.2.1 hSoc.2.2.1 hSoc.2.2.2.1
    hSoc.2.2.2.2.1 hSoc.2.2.2.2.2.1)
  refine ⟨feedChipBusEnv_comm_feedChipRams18 rams env wInp, hVex.1, hVex.2, hIb0.trans hBusIb,
    hDec.2.1, hResCb, hDec.2.2.1.trans hSoc.2.2.2.2.2.2.1,
    hDec.2.2.2.1.trans hSoc.2.2.2.2.2.2.2.1, hDec.2.2.2.2.1.trans hSoc.2.2.2.2.2.2.2.2.1,
    hDec.2.2.2.2.2.1.trans hSoc.2.2.2.2.2.2.2.2.2.1,
    hDec.2.2.2.2.2.2.trans hSoc.2.2.2.2.2.2.2.2.2.2.1, hDb, ?_, ?_, ?_⟩
  · intro ⟨⟨hRdIdle, _⟩, hAd0, hAd1⟩ hEnvR hArV hArM2
    have h := qAxiCrossbar_rd_m2_accept qget(st.soc.crossbar.rd) qget(cbIn.sAr) qget(cbIn.sRready)
      qget(cbIn.mRd) hRdIdle (hCbArVal.trans hArV) (hCbArAddr.symm ▸ hArM2)
      (hCbRd0.trans hAd0.2.1) (hCbRd1.trans hAd1.2.1) (hCbRd2.trans hEnvR)
    exact qpath_rd_acc_lift res.1 _ hResRd h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
  · intro ⟨⟨_, hWrIdle⟩, hAd0, hAd1⟩ hEnvB hAwV hAwM2
    have h := qAxiCrossbar_wr_m2_accept qget(st.soc.crossbar.wr) qget(cbIn.sAw) qget(cbIn.sW)
      qget(cbIn.sBready) qget(cbIn.mWr) hWrIdle (hCbAwVal.trans hAwV) (hCbAwAddr.symm ▸ hAwM2)
      (hCbWr0.trans hAd0.2.2.2.2.1) (hCbWr1.trans hAd1.2.2.2.2.1) (hCbWr2.trans hEnvB)
    exact qpath_wr_acc_lift res.1 _ hResWr h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
  · intro ⟨⟨hRdIdle, hWrIdle⟩, hAd0, hAd1⟩ hEnvR hEnvB hArCase hAwCase
    have hPort := fun k => qpath_cb_ports_eq cbRes.2 _ _ hSp.2.2.2.2.1
      hSp.2.2.2.2.2.2.2.2.2.1 hSp.2.2.2.2.2.2.2.2.2.2 k
    have hMAr0 : ∀ k : Fin 3, qget((qvec3Get qget(cbRes.2 .mAr.ports) k) .valid) = 0#1 := by
      intro k; refine (hPort k).1.trans ?_
      rcases hArCase with hZ | hM2
      · exact (qAxiCrossbar_rd_m2Idle_preserved qget(st.soc.crossbar.rd) qget(cbIn.sAr)
          qget(cbIn.sRready) qget(cbIn.mRd) hRdIdle (hCbArVal.trans hZ)
          (hCbRd0.trans hAd0.2.1) (hCbRd1.trans hAd1.2.1) (hCbRd2.trans hEnvR)).2.2.2 k |>.1
      · rcases bv1_cases qget(axiOut.axiAr.valid) with hZ | hO
        · exact (qAxiCrossbar_rd_m2Idle_preserved qget(st.soc.crossbar.rd) qget(cbIn.sAr)
            qget(cbIn.sRready) qget(cbIn.mRd) hRdIdle (hCbArVal.trans hZ)
            (hCbRd0.trans hAd0.2.1) (hCbRd1.trans hAd1.2.1) (hCbRd2.trans hEnvR)).2.2.2 k |>.1
        · exact (qAxiCrossbar_rd_m2_accept qget(st.soc.crossbar.rd) qget(cbIn.sAr)
            qget(cbIn.sRready) qget(cbIn.mRd) hRdIdle (hCbArVal.trans hO) (hCbArAddr.symm ▸ hM2)
            (hCbRd0.trans hAd0.2.1) (hCbRd1.trans hAd1.2.1) (hCbRd2.trans hEnvR)
            ).2.2.2.2.2.2.2.2.2.2.2.2 k
    have hMWr0 : ∀ k : Fin 3, qget((qvec3Get qget(cbRes.2 .mAw.ports) k) .valid) = 0#1 ∧
        qget((qvec3Get qget(cbRes.2 .mWb.w) k) .valid) = 0#1 := by
      intro k
      rcases hAwCase with hZ | hM2
      · have h := (qAxiCrossbar_wr_m2Idle_preserved qget(st.soc.crossbar.wr) qget(cbIn.sAw)
          qget(cbIn.sW) qget(cbIn.sBready) qget(cbIn.mWr) hWrIdle (hCbAwVal.trans hZ)
          (hCbWr0.trans hAd0.2.2.2.2.1) (hCbWr1.trans hAd1.2.2.2.2.1)
          (hCbWr2.trans hEnvB)).2.2.2.2 k
        exact ⟨(hPort k).2.1.trans h.1, (hPort k).2.2.trans h.2.1⟩
      · rcases bv1_cases qget(axiOut.axiAw.valid) with hZ | hO
        · have h := (qAxiCrossbar_wr_m2Idle_preserved qget(st.soc.crossbar.wr) qget(cbIn.sAw)
            qget(cbIn.sW) qget(cbIn.sBready) qget(cbIn.mWr) hWrIdle (hCbAwVal.trans hZ)
            (hCbWr0.trans hAd0.2.2.2.2.1) (hCbWr1.trans hAd1.2.2.2.2.1)
            (hCbWr2.trans hEnvB)).2.2.2.2 k
          exact ⟨(hPort k).2.1.trans h.1, (hPort k).2.2.trans h.2.1⟩
        · have h := (qAxiCrossbar_wr_m2_accept qget(st.soc.crossbar.wr) qget(cbIn.sAw)
            qget(cbIn.sW) qget(cbIn.sBready) qget(cbIn.mWr) hWrIdle (hCbAwVal.trans hO)
            (hCbAwAddr.symm ▸ hM2) (hCbWr0.trans hAd0.2.2.2.2.1) (hCbWr1.trans hAd1.2.2.2.2.1)
            (hCbWr2.trans hEnvB)).2.2.2.2.2.2.2.2.2.2.2.2.2 k
          exact ⟨(hPort k).2.1.trans h.1, (hPort k).2.2.trans h.2⟩
    exact ⟨hAd0Eq.symm ▸ hSoc.2.2.2.2.2.2.2.2.2.2.2.1 hAd0 (hMAr0 ⟨0, by decide⟩)
             (hMWr0 ⟨0, by decide⟩).1 (hMWr0 ⟨0, by decide⟩).2,
           hAd1Eq.symm ▸ hSoc.2.2.2.2.2.2.2.2.2.2.2.2 hAd1 (hMAr0 ⟨1, by decide⟩)
             (hMWr0 ⟨1, by decide⟩).1 (hMWr0 ⟨1, by decide⟩).2⟩

/-- **Whole-Chip M2 Read-Response Forwarding (`baochip1x_m2_rResp_forward`):**
Whenever `st.soc.crossbar.rd.rArb` has granted M2, `VexCore`'s `dbusAxi` receives `env.rValid`,
`env.rData`, `AxiResp.okay` directly from `env.m2RdIn`, and `out.m2Rready = axiOut.axiRReady`. -/
theorem baochip1x_m2_rResp_forward
    (st : Baochip1xState.interp) (rams : ChipRams18) (env : Bao1xBusEnvState)
    (wInp : Baochip1xSiliconWrapIn.interp) (hClean : Bao1xCleanPins wInp)
    (hGv : qget(st.soc.crossbar.rd.rArb.grantValid) = 1#1)
    (hGe : qget(st.soc.crossbar.rd.rArb.grantEncoded) = AxiAperture.m2.toQ) :
    let effIn := feedChipRams18 rams (feedChipBusEnv env wInp)
    let res := qBaochip1xSiliconWrap.stepFn st effIn
    let _vexIn := vexInOfBaochip1x st effIn
    let _axiOut := combEval DbusAxi.dbusAxiFullOut qget(st.vexCore.cpuAclk.dbusAxi)
    qget(_vexIn.dbusAxi.r.valid) = env.rValid ∧ qget(_vexIn.dbusAxi.r.data) = env.rData ∧
    qget(_vexIn.dbusAxi.r.resp) = AxiResp.okay.toQ ∧
    qget(res.2 .m2Rready) = qget(_axiOut.axiRReady) := by
  have hStep := baochip1x_step_core_and_m2 st rams env wInp hClean
  let effIn := feedChipRams18 rams (feedChipBusEnv env wInp)
  let cbIn := cbInOfSoc qget(st.soc) (socInOfBaochip1x st ClockTicks5.allActive qget(effIn.func))
  have hSplit := qAxiCrossbar_stepFn_split qget(st.soc.crossbar) cbIn
  have hRdStEq : qget((qget(st.soc.crossbar)) .rd) = qget(st.soc.crossbar.rd) := rfl
  rw [hRdStEq] at hSplit
  have hFwd := qAxiCrossbar_rd_m2_rResp_forward qget(st.soc.crossbar.rd)
    qget(cbIn.rst) qget(cbIn.sAr) qget(cbIn.sRready) qget(cbIn.mRd) hGv hGe
  have hLift : ∀ (vIn : VexCoreIn.interp) (cO : CrossbarOut.qtype.interp)
      (rO : CrossbarRdOut.qtype.interp) (m2Rr arRdy : BitVec 1),
      qget(vIn.dbusAxi) = (qget(cO.sAwready), qget(cO.sWready), qget(cO.sB),
        qget(cO.sArready), qget(cO.sR), ()) →
      m2Rr = qvec3Get qget(cO.mRready) ⟨2, by decide⟩ →
      qget(cO.sR) = qget(rO.sR) → qget(cO.mRready) = qget(rO.mRready) →
      qget(rO.sR.valid) = env.rValid → qget(rO.sR.data) = env.rData →
      qget(rO.sR.resp) = AxiResp.okay.toQ → qvec3Get qget(rO.mRready) ⟨2, by decide⟩ = arRdy →
      qget(vIn.dbusAxi.r.valid) = env.rValid ∧ qget(vIn.dbusAxi.r.data) = env.rData ∧
      qget(vIn.dbusAxi.r.resp) = AxiResp.okay.toQ ∧ m2Rr = arRdy := by
    intro vIn cO rO m2Rr arRdy hDb hRr hSR hCRr h1 h2 h3 h4
    exact ⟨(congrArg (fun d : DBusAxiRspInRec.qtype.interp => qget(d.r.valid)) hDb).trans
        ((congrArg (fun r : AxiRChan.qtype.interp => qget(r.valid)) hSR).trans h1),
      (congrArg (fun d : DBusAxiRspInRec.qtype.interp => qget(d.r.data)) hDb).trans
        ((congrArg (fun r : AxiRChan.qtype.interp => qget(r.data)) hSR).trans h2),
      (congrArg (fun d : DBusAxiRspInRec.qtype.interp => qget(d.r.resp)) hDb).trans
        ((congrArg (fun r : AxiRChan.qtype.interp => qget(r.resp)) hSR).trans h3),
      hRr.trans ((congrArg (fun v : QVec (BitVec 1) 3 => qvec3Get v ⟨2, by decide⟩) hCRr).trans h4)⟩
  exact hLift _ _ _ _ _ hStep.2.2.2.2.2.2.2.2.2.2.2.1 hStep.2.2.2.2.2.2.2.2.2.2.1
    hSplit.2.2.2.1 hSplit.2.2.2.2.2.1 hFwd.1 hFwd.2.1 hFwd.2.2.1 hFwd.2.2.2.2.2.2.2

/-- **Whole-Chip M2 Write-Response Forwarding (`baochip1x_m2_bResp_forward`):**
Whenever `st.soc.crossbar.wr.bArb` has granted M2, `VexCore`'s `dbusAxi` receives `env.bValid`
directly from `env.m2WrIn`, and `out.m2Bready = axiOut.axiBReady`. -/
theorem baochip1x_m2_bResp_forward
    (st : Baochip1xState.interp) (rams : ChipRams18) (env : Bao1xBusEnvState)
    (wInp : Baochip1xSiliconWrapIn.interp) (hClean : Bao1xCleanPins wInp)
    (hGv : qget(st.soc.crossbar.wr.bArb.grantValid) = 1#1)
    (hGe : qget(st.soc.crossbar.wr.bArb.grantEncoded) = AxiAperture.m2.toQ) :
    let effIn := feedChipRams18 rams (feedChipBusEnv env wInp)
    let res := qBaochip1xSiliconWrap.stepFn st effIn
    let _vexIn := vexInOfBaochip1x st effIn
    let _axiOut := combEval DbusAxi.dbusAxiFullOut qget(st.vexCore.cpuAclk.dbusAxi)
    qget(_vexIn.dbusAxi.b.valid) = env.bValid ∧
    qget(res.2 .m2Bready) = qget(_axiOut.axiBReady) := by
  have hStep := baochip1x_step_core_and_m2 st rams env wInp hClean
  let effIn := feedChipRams18 rams (feedChipBusEnv env wInp)
  let cbIn := cbInOfSoc qget(st.soc) (socInOfBaochip1x st ClockTicks5.allActive qget(effIn.func))
  have hSplit := qAxiCrossbar_stepFn_split qget(st.soc.crossbar) cbIn
  have hWrStEq : qget((qget(st.soc.crossbar)) .wr) = qget(st.soc.crossbar.wr) := rfl
  rw [hWrStEq] at hSplit
  have hFwd := qAxiCrossbar_wr_m2_bResp_forward qget(st.soc.crossbar.wr)
    qget(cbIn.rst) qget(cbIn.sAw) qget(cbIn.sW) qget(cbIn.sBready) qget(cbIn.mWr) hGv hGe
  have hLift : ∀ (vIn : VexCoreIn.interp) (cO : CrossbarOut.qtype.interp)
      (wO : CrossbarWrOut.qtype.interp) (m2Br bRdy : BitVec 1),
      qget(vIn.dbusAxi) = (qget(cO.sAwready), qget(cO.sWready), qget(cO.sB),
        qget(cO.sArready), qget(cO.sR), ()) →
      m2Br = qvec3Get qget(cO.mWb.bready) ⟨2, by decide⟩ →
      qget(cO.sB) = qget(wO.sB) → qget(cO.mWb) = qget(wO.mWb) →
      qget(wO.sB.valid) = env.bValid → qvec3Get qget(wO.mWb.bready) ⟨2, by decide⟩ = bRdy →
      qget(vIn.dbusAxi.b.valid) = env.bValid ∧ m2Br = bRdy := by
    intro vIn cO wO m2Br bRdy hDb hBr hSB hCWb h1 h2
    exact ⟨(congrArg (fun d : DBusAxiRspInRec.qtype.interp => qget(d.b.valid)) hDb).trans
        ((congrArg (fun b : AxiBChan.qtype.interp => qget(b.valid)) hSB).trans h1),
      hBr.trans ((congrArg (fun wb : AxiMasterWArray3.qtype.interp =>
          qvec3Get qget(wb.bready) ⟨2, by decide⟩) hCWb).trans h2)⟩
  exact hLift _ _ _ _ _ hStep.2.2.2.2.2.2.2.2.2.2.2.1 hStep.2.2.2.2.2.2.2.2.1
    hSplit.2.2.2.2.2.2.2.2.1 hSplit.2.2.2.2.2.2.2.2.2.2 hFwd.1 hFwd.2.2.2.2.2

/-! ## 4. Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.QuartzChipClosedRun.exists_run'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms QuartzChipClosedRun.exists_run

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.SiliconChipClosedRun.exists_run'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SiliconChipClosedRun.exists_run

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.siliconChipClosedRun_iff_quartz'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms siliconChipClosedRun_iff_quartz

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.siliconChip_transfer_closedRun'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms siliconChip_transfer_closedRun

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.siliconChip_transfer_of_cert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms siliconChip_transfer_of_cert

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.qAxiCrossbar_m2_read_single_roundtrip'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms qAxiCrossbar_m2_read_single_roundtrip

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.qAxiCrossbar_m2_write_single_roundtrip'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms qAxiCrossbar_m2_write_single_roundtrip

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.baochip1x_step_core_and_m2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baochip1x_step_core_and_m2

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.baochip1x_m2_rResp_forward'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baochip1x_m2_rResp_forward

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.baochip1x_m2_bResp_forward'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baochip1x_m2_bResp_forward

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
