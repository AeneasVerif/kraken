/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Pxbar

/-!
# Universal (`∀`) Input-Discipline & Two-Clock Channel Refinement for Path 1 (`<= std3`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.RefinesSched`)

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero
CEC/AIG/SAT/solver imports):

1. **Universal Input-Discipline Schedule Predicates:**
   - `IsSysTick`, `IsPTick`, `IsIdleSysTick`, `IsIdleTick`, `PaddedPrefix`: models arbitrary
     asynchronous `f_sys : f_p` clock ratios, arbitrary idle `(sys_clk, p_clk)` pre/post padding,
     and arbitrary `prdata` on all non-read-ACCESS cycles.
   - `isApbPClkAccess`, `apbPClkAccessEvents`, `apbPClkAccessAddrEvents`: exact `p_clk`-edge APB
     ACCESS beats sampled by the `bio_bdma` APB slave (`tick_p_clk = 1 ∧ psel = 1 ∧ penable = 1`).
   - `BioChanCleanWriteSched`, `BioChanCleanReadSched`, `PxbarCleanWriteSched`,
     `PxbarCleanReadSched`: self-contained universal input-discipline predicates (`∀`, no
     unconstrained `∃ insPre insPost`).
2. **Universal (`∀`) `2,842`-FF `qBioChannel` Refinement (`Impl ⊆ Spec`):**
   - `bioChannel_write_clean_apb`: for **EVERY** idle state `st0` (`cmd.read ∈ {0, 1}`), **EVERY**
     aligned in-range write, and **EVERY** legal two-clock schedule `(insPre, insPost)` satisfying
     `BioChanCleanWriteSched`, `qBioChannel` emits **EXACTLY ONE** `p_clk`-edge APB write ACCESS
     `(1#1, addr[11:0], wdata)`, zero early `BVALID` on `insPre`, `BVALID=1, BRESP=0` in `insPost`,
     zero spurious APB ACCESS in `insPost`, and returns to `BioChanIdleInv`.
   - `bioChannel_read_clean_apb`: exact universal dual for reads (despite M3's phantom `PSEL=1,
     PENABLE=0`), returning exact `prdataVal` with `RRESP=0` and returning to `BioChanIdleInv`.
3. **Constructive Inhabitation Witnesses (Unpadded & Multi-Ratio Padded):**
   - `pxbarCleanWriteInputs_valid`, `pxbarCleanReadInputs_valid` (for arbitrary wait count `w`),
   - `bioChanCleanWriteSched_canon`, `bioChanCleanWriteSched_padded`,
   - `bioChanCleanReadSched_canon`, `bioChanCleanReadSched_padded`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel

public section

/-! ## 1. Universal Two-Clock & Crossbar Input-Discipline Predicates -/

/-- Valid single-clock-domain, reset-free, BIO-APB-ready (`pready = 1, pslverr = 0`) cycle for
`qBioChannel` (`2,842` FF). -/
@[expose] def BioChanCleanCycle (i : BioChanIn) : Prop :=
  i.sys_rst = 0#1 ∧ i.p_rst = 0#1 ∧ i.pready = 1#1 ∧ i.pslverr = 0#1 ∧
  ((i.ticks.tick_sys_clk = 1#1 ∧ i.ticks.tick_p_clk = 0#1) ∨
   (i.ticks.tick_sys_clk = 0#1 ∧ i.ticks.tick_p_clk = 1#1))

/-- Reset-free, BIO-APB-ready `sys_clk`-only tick (`tick_sys_clk = 1, tick_p_clk = 0`). -/
@[expose] def IsSysTick (i : BioChanIn) : Prop :=
  i.sys_rst = 0#1 ∧ i.p_rst = 0#1 ∧ i.pready = 1#1 ∧ i.pslverr = 0#1 ∧
  i.ticks.tick_sys_clk = 1#1 ∧ i.ticks.tick_p_clk = 0#1

/-- Reset-free, BIO-APB-ready `p_clk`-only tick (`tick_sys_clk = 0, tick_p_clk = 1`, arbitrary
`prdata` and arbitrary `s` bus wires). -/
@[expose] def IsPTick (i : BioChanIn) : Prop :=
  i.sys_rst = 0#1 ∧ i.p_rst = 0#1 ∧ i.pready = 1#1 ∧ i.pslverr = 0#1 ∧
  i.ticks.tick_sys_clk = 0#1 ∧ i.ticks.tick_p_clk = 1#1

/-- Idle `sys_clk` tick (`aw.valid = w.valid = ar.valid = 0`, arbitrary `bready`/`rready`). -/
@[expose] def IsIdleSysTick (i : BioChanIn) : Prop :=
  IsSysTick i ∧ i.s.aw.valid = 0#1 ∧ i.s.w.valid = 0#1 ∧ i.s.ar.valid = 0#1

/-- Idle tick on either clock domain (`IsIdleSysTick` or `IsPTick`). -/
@[expose] def IsIdleTick (i : BioChanIn) : Prop := IsIdleSysTick i ∨ IsPTick i

/-- `PaddedPrefix Pad preds tr`: `tr` executes active ticks matching `preds` in order, with
**arbitrarily many** padding ticks satisfying `Pad` inserted before each active tick (modeling
arbitrary asynchronous `f_sys : f_p` clock ratios while preserving exact CDC flag-flip edges). -/
inductive PaddedPrefix (Pad : BioChanIn → Prop) :
    List (BioChanIn → Prop) → List BioChanIn → Prop where
  | nil : PaddedPrefix Pad [] []
  | pad {i : BioChanIn} {p : BioChanIn → Prop} {ps : List (BioChanIn → Prop)}
      {tr : List BioChanIn} (hPad : Pad i) (hRest : PaddedPrefix Pad (p :: ps) tr) :
      PaddedPrefix Pad (p :: ps) (i :: tr)
  | step {p : BioChanIn → Prop} {i : BioChanIn} {ps : List (BioChanIn → Prop)}
      {tr : List BioChanIn} (hP : p i) (hRest : PaddedPrefix Pad ps tr) :
      PaddedPrefix Pad (p :: ps) (i :: tr)

/-- Actual APB ACCESS beat sampled by the `p_clk`-domain `bio_bdma` APB slave:
`tick_p_clk = 1 ∧ psel = 1 ∧ penable = 1`. -/
@[expose] def isApbPClkAccess (io : BioChanIn × BioChanOut) : Bool :=
  io.1.ticks.tick_p_clk == 1#1 && isApbAccess io.2

/-- Sequence of `(pwrite, paddr, pwdata)` beats sampled on `p_clk` edges by the BIO APB slave. -/
@[expose] def apbPClkAccessEvents (ins : List BioChanIn) (outs : List BioChanOut) :
    List (BitVec 1 × BitVec 12 × BitVec 32) :=
  ((ins.zip outs).filter isApbPClkAccess).map fun io => (io.2.pwrite, io.2.paddr, io.2.pwdata)

/-- Sequence of `(pwrite, paddr)` beats sampled on `p_clk` edges by the BIO APB slave. -/
@[expose] def apbPClkAccessAddrEvents (ins : List BioChanIn) (outs : List BioChanOut) :
    List (BitVec 1 × BitVec 12) :=
  ((ins.zip outs).filter isApbPClkAccess).map fun io => (io.2.pwrite, io.2.paddr)

/-- Single `sys_clk` write-issue tick: `aw = (addr, 0#3, 1)`, `w = (wdata, wstrb, 1)`, `ar = 0`. -/
@[expose] def IsWrLaunchTick (addr wdata : BitVec 32) (wstrb : BitVec 4) (i : BioChanIn) : Prop :=
  IsSysTick i ∧ i.s.aw.valid = 1#1 ∧ i.s.aw.addr = addr ∧ i.s.aw.prot = 0#3 ∧
  i.s.w.valid = 1#1 ∧ i.s.w.data = wdata ∧ i.s.w.strb = wstrb ∧ i.s.ar.valid = 0#1

/-- Single `sys_clk` read-issue tick: `ar = (addr, 0#3, 1)`, `aw = 0`, `w = 0`. -/
@[expose] def IsRdLaunchTick (addr : BitVec 32) (i : BioChanIn) : Prop :=
  IsSysTick i ∧ i.s.aw.valid = 0#1 ∧ i.s.w.valid = 0#1 ∧
  i.s.ar.valid = 1#1 ∧ i.s.ar.addr = addr ∧ i.s.ar.prot = 0#3

/-- Universal legal single-transaction two-clock write schedule `(insPre, insPost)` on `qBioChannel`
(`2,842` FF): allows arbitrary pre-idle `(sys_clk, p_clk)` padding, arbitrary cross-domain
interleaving (`PaddedPrefix`) at EVERY phase (arbitrary `f_sys : f_p` ratios), arbitrary `prdata`
on every `p_clk` tick, and arbitrary post-idle `(sys_clk, p_clk)` padding. -/
@[expose] def BioChanCleanWriteSched (cmdRd : BitVec 1) (addr wdata : BitVec 32) (wstrb : BitVec 4)
    (insPre insPost : List BioChanIn) : Prop :=
  ∃ (padPre launch syncReq acc body pRsp sSync1 sAck pSync2 sSync3 padPost : List BioChanIn),
    insPre = (((padPre ++ launch) ++ syncReq) ++ acc) ++ body ∧
    insPost = ((((pRsp ++ sSync1) ++ sAck) ++ pSync2) ++ sSync3) ++ padPost ∧
    (∀ i ∈ padPre, IsIdleTick i) ∧
    PaddedPrefix IsPTick [IsWrLaunchTick addr wdata wstrb, IsIdleSysTick] launch ∧
    PaddedPrefix IsIdleSysTick [IsPTick, IsPTick, IsPTick] syncReq ∧
    PaddedPrefix IsIdleSysTick (if cmdRd == 0#1 then [IsPTick] else [IsPTick, IsPTick]) acc ∧
    PaddedPrefix IsIdleSysTick [IsPTick, IsPTick, IsPTick, IsPTick, IsPTick, IsPTick] body ∧
    PaddedPrefix IsIdleSysTick [IsPTick] pRsp ∧
    PaddedPrefix IsPTick [IsIdleSysTick, IsIdleSysTick, IsIdleSysTick] sSync1 ∧
    (∃ i, sAck = [i] ∧ IsIdleSysTick i ∧ i.s.bready = 1#1) ∧
    PaddedPrefix IsIdleSysTick [IsPTick, IsPTick, IsPTick] pSync2 ∧
    PaddedPrefix IsPTick [IsIdleSysTick, IsIdleSysTick, IsIdleSysTick] sSync3 ∧
    (∀ i ∈ padPost, IsIdleTick i)

/-- Universal legal single-transaction two-clock read schedule `(insPre, insPost)` on `qBioChannel`
(`2,842` FF): allows arbitrary pre-idle `(sys_clk, p_clk)` padding, arbitrary cross-domain
interleaving (`PaddedPrefix`) at EVERY phase (arbitrary `f_sys : f_p` ratios), arbitrary `prdata`
on every non-ACCESS `p_clk` tick (pinning `prdata = prdataVal` solely on APB ACCESS cycle 4), and
arbitrary post-idle `(sys_clk, p_clk)` padding. -/
@[expose] def BioChanCleanReadSched (cmdRd : BitVec 1) (addr prdataVal : BitVec 32)
    (insPre insPost : List BioChanIn) : Prop :=
  ∃ (padPre launch syncReq acc body pRsp sSync1 sAck pSync2 sSync3 padPost : List BioChanIn),
    insPre = (((padPre ++ launch) ++ syncReq) ++ acc) ++ body ∧
    insPost = ((((pRsp ++ sSync1) ++ sAck) ++ pSync2) ++ sSync3) ++ padPost ∧
    (∀ i ∈ padPre, IsIdleTick i) ∧
    PaddedPrefix IsPTick [IsRdLaunchTick addr, IsIdleSysTick] launch ∧
    PaddedPrefix IsIdleSysTick [IsPTick, IsPTick, IsPTick] syncReq ∧
    PaddedPrefix IsIdleSysTick (if cmdRd == 1#1 then [IsPTick] else [IsPTick, IsPTick]) acc ∧
    PaddedPrefix IsIdleSysTick
      [IsPTick, IsPTick, IsPTick, fun i => IsPTick i ∧ i.prdata = prdataVal,
       IsPTick, IsPTick, IsPTick] body ∧
    PaddedPrefix IsIdleSysTick [IsPTick] pRsp ∧
    PaddedPrefix IsPTick [IsIdleSysTick, IsIdleSysTick, IsIdleSysTick] sSync1 ∧
    (∃ i, sAck = [i] ∧ IsIdleSysTick i ∧ i.s.rready = 1#1) ∧
    PaddedPrefix IsIdleSysTick [IsPTick, IsPTick, IsPTick] pSync2 ∧
    PaddedPrefix IsPTick [IsIdleSysTick, IsIdleSysTick, IsIdleSysTick] sSync3 ∧
    (∀ i ∈ padPost, IsIdleTick i)

/-- Reset-free, single-outstanding `p_axil` (`s0`) write schedule on `qOssPxbar2x15Full` (`4,892`
FF) with `dma_axil` (`s1`) and read channel quiescent (`A3 SoleBioHost`), arbitrary wait cycles
`w : Nat`, and arbitrary responses on all 14 non-target master ports. -/
@[expose] def PxbarCleanWriteSched (addr data : BitVec 32) (strb : BitVec 4) (bresp : BitVec 2)
    (port : BioPort) (w : Nat) (inputs : Nat → Pxbar2x15In) : Prop :=
  (∀ t, t ≤ 7 + w → (inputs t).rst = 0#1) ∧
  (∀ t, t ≤ 7 + w → (inputs t).s1.aw.valid = 0#1 ∧
                    (inputs t).s1.w.valid = 0#1 ∧ (inputs t).s1.bready = 1#1) ∧
  ((inputs 0).s0.aw = { addr := addr, valid := 1#1 } ∧
   (inputs 0).s0.w = { data := data, strb := strb, valid := 1#1 } ∧
   (inputs 0).s0.bready = 1#1) ∧
  (∀ t, 1 ≤ t → t ≤ 7 + w →
    (inputs t).s0.aw.valid = 0#1 ∧ (inputs t).s0.w.valid = 0#1 ∧ (inputs t).s0.bready = 1#1) ∧
  (∀ t, t ≤ 7 + w →
    (inputs t).s0.ar.valid = 0#1 ∧ (inputs t).s0.rready = 1#1 ∧
    (inputs t).s1.ar.valid = 0#1 ∧ (inputs t).s1.rready = 1#1) ∧
  ((inputs 4).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).awready = 1#1 ∧
  ((inputs 5).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).wready = 1#1 ∧
  (∀ t, 4 ≤ t → t < 6 + w →
    ((inputs t).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).b.valid = 0#1) ∧
  ((inputs (6 + w)).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).b =
    { resp := bresp, valid := 1#1 }

/-- Reset-free, single-outstanding `p_axil` (`s0`) read schedule on `qOssPxbar2x15Full` (`4,892` FF)
with `dma_axil` (`s1`) and write channel quiescent (`A3 SoleBioHost`), arbitrary wait cycles
`w : Nat`, and arbitrary responses on all 14 non-target master ports. -/
@[expose] def PxbarCleanReadSched (addr rdata : BitVec 32) (rresp : BitVec 2)
    (port : BioPort) (w : Nat) (inputs : Nat → Pxbar2x15In) : Prop :=
  (∀ t, t ≤ 6 + w → (inputs t).rst = 0#1) ∧
  (∀ t, t ≤ 6 + w → (inputs t).s1.ar.valid = 0#1 ∧ (inputs t).s1.rready = 1#1) ∧
  ((inputs 0).s0.ar = { addr := addr, valid := 1#1 } ∧ (inputs 0).s0.rready = 1#1) ∧
  (∀ t, 1 ≤ t → t ≤ 6 + w → (inputs t).s0.ar.valid = 0#1 ∧ (inputs t).s0.rready = 1#1) ∧
  (∀ t, t ≤ 6 + w →
    (inputs t).s0.aw.valid = 0#1 ∧ (inputs t).s0.w.valid = 0#1 ∧ (inputs t).s0.bready = 1#1 ∧
    (inputs t).s1.aw.valid = 0#1 ∧ (inputs t).s1.w.valid = 0#1 ∧ (inputs t).s1.bready = 1#1) ∧
  ((inputs 4).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).arready = 1#1 ∧
  (∀ t, 4 ≤ t → t < 5 + w →
    ((inputs t).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).r.valid = 0#1) ∧
  ((inputs (5 + w)).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).r =
    { data := rdata, resp := rresp, valid := 1#1 }

/-- Canonical constructive `Pxbar2x15In` write stream for any wait count `w : Nat`. -/
@[expose] def pxbarCleanWriteInputs (addr data : BitVec 32) (strb : BitVec 4) (bresp : BitVec 2)
    (port : BioPort) (w : Nat) (t : Nat) : Pxbar2x15In :=
  let s0Req : AxilReqNP :=
    if t = 0 then
      { aw := { addr := addr, valid := 1#1 }, w := { data := data, strb := strb, valid := 1#1 }
      , bready := 1#1, ar := { addr := 0#32, valid := 0#1 }, rready := 1#1 }
    else { axilReqNPZero with bready := 1#1, rready := 1#1 }
  let mRsp (j : Fin 15) : AxilRsp :=
    if j.val = (bioPortPxbar15Slot port).toNat then
      { awready := if t = 4 then 1#1 else 0#1, wready := if t = 5 then 1#1 else 0#1
      , b := { resp := bresp, valid := if t = 6 + w then 1#1 else 0#1 }
      , arready := 0#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
    else axilRspZero
  { rst := 0#1, s0 := s0Req, s1 := { axilReqNPZero with bready := 1#1, rready := 1#1 }
  , m := QVec.ofFn mRsp }

/-- Canonical constructive `Pxbar2x15In` read stream for any wait count `w : Nat`. -/
@[expose] def pxbarCleanReadInputs (addr rdata : BitVec 32) (rresp : BitVec 2)
    (port : BioPort) (w : Nat) (t : Nat) : Pxbar2x15In :=
  let s0Req : AxilReqNP :=
    if t = 0 then
      { axilReqNPZero with bready := 1#1, ar := { addr := addr, valid := 1#1 }, rready := 1#1 }
    else { axilReqNPZero with bready := 1#1, rready := 1#1 }
  let mRsp (j : Fin 15) : AxilRsp :=
    if j.val = (bioPortPxbar15Slot port).toNat then
      { awready := 0#1, wready := 0#1, b := { resp := 0#2, valid := 0#1 }
      , arready := if t = 4 then 1#1 else 0#1
      , r := { data := rdata, resp := rresp, valid := if t = 5 + w then 1#1 else 0#1 } }
    else axilRspZero
  { rst := 0#1, s0 := s0Req, s1 := { axilReqNPZero with bready := 1#1, rready := 1#1 }
  , m := QVec.ofFn mRsp }

theorem pxbarCleanWriteInputs_valid (addr data : BitVec 32) (strb : BitVec 4) (bresp : BitVec 2)
    (port : BioPort) (w : Nat) :
    PxbarCleanWriteSched addr data strb bresp port w
      (pxbarCleanWriteInputs addr data strb bresp port w) := by
  have hK : (bioPortPxbar15Slot port).toNat < 15 := by
    have := bioPortPxbar15Slot_bounds port; omega
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    fun t h1 _ => ?_, fun t _ => ?_, ?_, ?_, fun t h4 hlt => ?_, ?_⟩
  · have hne : t ≠ 0 := by omega
    simp [pxbarCleanWriteInputs, hne, axilReqNPZero]
  · by_cases h0 : t = 0 <;> simp [pxbarCleanWriteInputs, h0, axilReqNPZero]
  · unfold pxbarCleanWriteInputs; dsimp only
    rw [qvec_getD_ofFn axilRspZero _ ⟨(bioPortPxbar15Slot port).toNat, hK⟩]; simp
  · unfold pxbarCleanWriteInputs; dsimp only
    rw [qvec_getD_ofFn axilRspZero _ ⟨(bioPortPxbar15Slot port).toNat, hK⟩]; simp
  · unfold pxbarCleanWriteInputs; dsimp only
    rw [qvec_getD_ofFn axilRspZero _ ⟨(bioPortPxbar15Slot port).toNat, hK⟩]
    have hne : t ≠ 6 + w := by omega
    simp [hne]
  · unfold pxbarCleanWriteInputs; dsimp only
    rw [qvec_getD_ofFn axilRspZero _ ⟨(bioPortPxbar15Slot port).toNat, hK⟩]; simp

theorem pxbarCleanReadInputs_valid (addr rdata : BitVec 32) (rresp : BitVec 2)
    (port : BioPort) (w : Nat) :
    PxbarCleanReadSched addr rdata rresp port w (pxbarCleanReadInputs addr rdata rresp port w) := by
  have hK : (bioPortPxbar15Slot port).toNat < 15 := by
    have := bioPortPxbar15Slot_bounds port; omega
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    fun t h1 _ => ?_, fun t _ => ?_, ?_, fun t h4 hlt => ?_, ?_⟩
  · have hne : t ≠ 0 := by omega
    simp [pxbarCleanReadInputs, hne, axilReqNPZero]
  · by_cases h0 : t = 0 <;> simp [pxbarCleanReadInputs, h0, axilReqNPZero]
  · unfold pxbarCleanReadInputs; dsimp only
    rw [qvec_getD_ofFn axilRspZero _ ⟨(bioPortPxbar15Slot port).toNat, hK⟩]; simp
  · unfold pxbarCleanReadInputs; dsimp only
    rw [qvec_getD_ofFn axilRspZero _ ⟨(bioPortPxbar15Slot port).toNat, hK⟩]
    have hne : t ≠ 5 + w := by omega
    simp [hne]
  · unfold pxbarCleanReadInputs; dsimp only
    rw [qvec_getD_ofFn axilRspZero _ ⟨(bioPortPxbar15Slot port).toNat, hK⟩]; simp

theorem bioChanCleanCycle_of_sys {i : BioChanIn} (h : IsSysTick i) : BioChanCleanCycle i :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Or.inl h.2.2.2.2⟩

theorem bioChanCleanCycle_of_p {i : BioChanIn} (h : IsPTick i) : BioChanCleanCycle i :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Or.inr h.2.2.2.2⟩

theorem bioChanCleanCycle_of_idle {i : BioChanIn} (h : IsIdleTick i) : BioChanCleanCycle i :=
  h.elim (fun hs => bioChanCleanCycle_of_sys hs.1) bioChanCleanCycle_of_p

theorem paddedPrefix_all_clean {Pad : BioChanIn → Prop} {ps : List (BioChanIn → Prop)}
    {tr : List BioChanIn} (hPad : ∀ i, Pad i → BioChanCleanCycle i)
    (hPs : ∀ p ∈ ps, ∀ i, p i → BioChanCleanCycle i) (h : PaddedPrefix Pad ps tr) :
    ∀ i ∈ tr, BioChanCleanCycle i := by
  induction h with
  | nil => intro _ hi; cases hi
  | pad hp _ ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hxt
    · exact hPad _ hp
    · exact ih hPs x hxt
  | step hp _ ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hxt
    · exact hPs _ (List.mem_cons_self ..) _ hp
    · exact ih (fun p hpm => hPs p (List.mem_cons_of_mem _ hpm)) x hxt

theorem bioChanCleanWriteSched_all_clean {cmdRd : BitVec 1} {addr wdata : BitVec 32}
    {wstrb : BitVec 4} {insPre insPost : List BioChanIn}
    (h : BioChanCleanWriteSched cmdRd addr wdata wstrb insPre insPost) :
    (∀ i ∈ insPre, BioChanCleanCycle i) ∧ (∀ i ∈ insPost, BioChanCleanCycle i) := by
  rcases h with ⟨padPre, launch, syncReq, acc, body, pRsp, sSync1, sAck, pSync2, sSync3, padPost,
    hPre, hPost, h1, h2, h3, h4, h5, h6, h7, ⟨iAck, h8a, h8b, _⟩, h9, h10, h11⟩
  have hSysC : ∀ i, IsIdleSysTick i → BioChanCleanCycle i :=
    fun _ hi => bioChanCleanCycle_of_sys hi.1
  have hPC : ∀ i, IsPTick i → BioChanCleanCycle i := fun _ hi => bioChanCleanCycle_of_p hi
  have hAccPs : ∀ p ∈ (if cmdRd == 0#1 then [IsPTick] else [IsPTick, IsPTick]),
      ∀ i, p i → BioChanCleanCycle i := by
    split
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact hPC
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact hPC
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [hPre] at hi; simp only [List.mem_append] at hi
    rcases hi with (((hA | hB) | hC) | hD) | hE
    · exact bioChanCleanCycle_of_idle (h1 i hA)
    · exact paddedPrefix_all_clean hPC (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact fun _ hq => bioChanCleanCycle_of_sys hq.1
        · exact hSysC) h2 i hB
    · exact paddedPrefix_all_clean hSysC (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact hPC) h3 i hC
    · exact paddedPrefix_all_clean hSysC hAccPs h4 i hD
    · exact paddedPrefix_all_clean hSysC (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hPC) h5 i hE
  · rw [hPost] at hi; simp only [List.mem_append] at hi
    rcases hi with ((((hA | hB) | hC) | hD) | hE) | hF
    · exact paddedPrefix_all_clean hSysC (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact hPC) h6 i hA
    · exact paddedPrefix_all_clean hPC (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact hSysC) h7 i hB
    · rw [h8a] at hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      subst hC; exact hSysC _ h8b
    · exact paddedPrefix_all_clean hSysC (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact hPC) h9 i hD
    · exact paddedPrefix_all_clean hPC (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact hSysC) h10 i hE
    · exact bioChanCleanCycle_of_idle (h11 i hF)

theorem bioChanCleanReadSched_all_clean {cmdRd : BitVec 1} {addr prdataVal : BitVec 32}
    {insPre insPost : List BioChanIn}
    (h : BioChanCleanReadSched cmdRd addr prdataVal insPre insPost) :
    (∀ i ∈ insPre, BioChanCleanCycle i) ∧ (∀ i ∈ insPost, BioChanCleanCycle i) := by
  rcases h with ⟨padPre, launch, syncReq, acc, body, pRsp, sSync1, sAck, pSync2, sSync3, padPost,
    hPre, hPost, h1, h2, h3, h4, h5, h6, h7, ⟨iAck, h8a, h8b, _⟩, h9, h10, h11⟩
  have hSysC : ∀ i, IsIdleSysTick i → BioChanCleanCycle i :=
    fun _ hi => bioChanCleanCycle_of_sys hi.1
  have hPC : ∀ i, IsPTick i → BioChanCleanCycle i := fun _ hi => bioChanCleanCycle_of_p hi
  have hAccPs : ∀ p ∈ (if cmdRd == 1#1 then [IsPTick] else [IsPTick, IsPTick]),
      ∀ i, p i → BioChanCleanCycle i := by
    split
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact hPC
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact hPC
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [hPre] at hi; simp only [List.mem_append] at hi
    rcases hi with (((hA | hB) | hC) | hD) | hE
    · exact bioChanCleanCycle_of_idle (h1 i hA)
    · exact paddedPrefix_all_clean hPC (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact fun _ hq => bioChanCleanCycle_of_sys hq.1
        · exact hSysC) h2 i hB
    · exact paddedPrefix_all_clean hSysC (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact hPC) h3 i hC
    · exact paddedPrefix_all_clean hSysC hAccPs h4 i hD
    · exact paddedPrefix_all_clean hSysC (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hPC
        · exact hPC
        · exact hPC
        · exact fun _ hq => hPC _ hq.1
        · exact hPC
        · exact hPC
        · exact hPC) h5 i hE
  · rw [hPost] at hi; simp only [List.mem_append] at hi
    rcases hi with ((((hA | hB) | hC) | hD) | hE) | hF
    · exact paddedPrefix_all_clean hSysC (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact hPC) h6 i hA
    · exact paddedPrefix_all_clean hPC (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact hSysC) h7 i hB
    · rw [h8a] at hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      subst hC; exact hSysC _ h8b
    · exact paddedPrefix_all_clean hSysC (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact hPC) h9 i hD
    · exact paddedPrefix_all_clean hPC (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact hSysC) h10 i hE
    · exact bioChanCleanCycle_of_idle (h11 i hF)

/-! ## 2. Generic `PaddedPrefix`, `runBioChan` & Cross-Domain Padding Helpers -/

theorem runBioChan_len (base : BitVec 24) (st : BioChanState) (ins : List BioChanIn) :
    (runBioChan base st ins).2.length = ins.length := by
  induction ins generalizing st with
  | nil => rfl
  | cons _ tl ih => simp only [runBioChan, List.length_cons, ih]

theorem zip_append_of_len {α β : Type} {l1 l2 : List α} {r1 r2 : List β}
    (h : l1.length = r1.length) :
    (l1 ++ l2).zip (r1 ++ r2) = l1.zip r1 ++ l2.zip r2 := by
  induction l1 generalizing r1 with
  | nil => cases r1 with | nil => rfl | cons _ _ => simp at h
  | cons a t1 ih =>
    cases r1 with
    | nil => simp at h
    | cons b t2 => simp only [List.cons_append, List.zip_cons_cons, ih (Nat.succ.inj h)]

theorem apbEv_append {ins1 ins2 : List BioChanIn} {outs1 outs2 : List BioChanOut}
    (hLen : ins1.length = outs1.length) :
    apbPClkAccessEvents (ins1 ++ ins2) (outs1 ++ outs2) =
      apbPClkAccessEvents ins1 outs1 ++ apbPClkAccessEvents ins2 outs2 := by
  simp only [apbPClkAccessEvents, zip_append_of_len hLen, List.filter_append, List.map_append]

theorem apbAddrEv_append {ins1 ins2 : List BioChanIn} {outs1 outs2 : List BioChanOut}
    (hLen : ins1.length = outs1.length) :
    apbPClkAccessAddrEvents (ins1 ++ ins2) (outs1 ++ outs2) =
      apbPClkAccessAddrEvents ins1 outs1 ++ apbPClkAccessAddrEvents ins2 outs2 := by
  simp only [apbPClkAccessAddrEvents, zip_append_of_len hLen, List.filter_append, List.map_append]

theorem filter_pclk_nil {ins : List BioChanIn} {outs : List BioChanOut}
    (h : ∀ io ∈ ins.zip outs, isApbPClkAccess io = false) :
    (ins.zip outs).filter isApbPClkAccess = [] := by
  rw [List.filter_eq_nil_iff]; intro io hio; simp [h io hio]

theorem apbEv_nil {ins : List BioChanIn} {outs : List BioChanOut}
    (h : ∀ io ∈ ins.zip outs, isApbPClkAccess io = false) :
    apbPClkAccessEvents ins outs = [] := by simp [apbPClkAccessEvents, filter_pclk_nil h]

theorem apbAddrEv_nil {ins : List BioChanIn} {outs : List BioChanOut}
    (h : ∀ io ∈ ins.zip outs, isApbPClkAccess io = false) :
    apbPClkAccessAddrEvents ins outs = [] := by simp [apbPClkAccessAddrEvents, filter_pclk_nil h]

theorem paddedPrefix_nil_eq {Pad : BioChanIn → Prop} {tr : List BioChanIn}
    (h : PaddedPrefix Pad [] tr) : tr = [] := by
  cases h; rfl

theorem paddedPrefix_cons_split {Pad p : BioChanIn → Prop} {ps : List (BioChanIn → Prop)}
    {tr : List BioChanIn} (h : PaddedPrefix Pad (p :: ps) tr) :
    ∃ pre i rest, tr = pre ++ i :: rest ∧ (∀ x ∈ pre, Pad x) ∧ p i ∧ PaddedPrefix Pad ps rest := by
  generalize hEq : p :: ps = l at h
  induction h generalizing p ps with
  | nil => cases hEq
  | pad hp _ ih =>
    rcases ih hEq with ⟨pre, a, rest, rfl, hPre, hPa, hR⟩
    refine ⟨_ :: pre, a, rest, rfl, fun x hx => ?_, hPa, hR⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hp
    · exact hPre x hxt
  | step hp hRest _ =>
    cases hEq; exact ⟨[], _, _, rfl, (fun _ h => by cases h), hp, hRest⟩

theorem paddedPrefix_singleton_split {Pad p : BioChanIn → Prop} {tr : List BioChanIn}
    (h : PaddedPrefix Pad [p] tr) :
    ∃ pre i, tr = pre ++ [i] ∧ (∀ x ∈ pre, Pad x) ∧ p i := by
  rcases paddedPrefix_cons_split h with ⟨pre, i, rest, rfl, hPre, hPi, hRest⟩
  cases paddedPrefix_nil_eq hRest; exact ⟨pre, i, rfl, hPre, hPi⟩

theorem isApbPClk_of_pe0 {i : BioChanIn} {o : BioChanOut} (h : o.penable = 0#1) :
    isApbPClkAccess (i, o) = false := by simp [isApbPClkAccess, isApbAccess, h]

theorem isApbPClk_of_11 {i : BioChanIn} {o : BioChanOut}
    (ht : i.ticks.tick_p_clk = 1#1) (hs : o.psel = 1#1) (he : o.penable = 1#1) :
    isApbPClkAccess (i, o) = true := by simp [isApbPClkAccess, isApbAccess, ht, hs, he]

theorem bc_cdcWr_step (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (ph ph' : WrPhase) (hInv : CdcWrInv 0#2 st.cdc.wr ph)
    (hOk : WrStepOk 0#2 st.cdc.wr (cdcWrInOf (bioChanCdcIn st inp)))
    (hEq : nextWrPhase 0#2 st.cdc.wr (cdcWrInOf (bioChanCdcIn st inp)) ph = ph') :
    CdcWrInv 0#2 (stepBioChannel base st inp).1.cdc.wr ph' := by
  rw [stepBioChannel_split]; dsimp only; rw [stepCdc_split, ← hEq]
  exact cdcWrInv_step 0#2 st.cdc.wr (cdcWrInOf (bioChanCdcIn st inp)) ph hInv hOk

theorem bc_cdcRd_step (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (ph ph' : RdPhase) (hInv : CdcRdInv 0#2 st.cdc.rd ph)
    (hOk : RdStepOk 0#2 st.cdc.rd (cdcRdInOf (bioChanCdcIn st inp)))
    (hEq : nextRdPhase 0#2 st.cdc.rd (cdcRdInOf (bioChanCdcIn st inp)) ph = ph') :
    CdcRdInv 0#2 (stepBioChannel base st inp).1.cdc.rd ph' := by
  rw [stepBioChannel_split]; dsimp only; rw [stepCdc_split, ← hEq]
  exact cdcRdInv_step 0#2 st.cdc.rd (cdcRdInOf (bioChanCdcIn st inp)) ph hInv hOk

theorem bc_sysTick (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (hSys : IsSysTick inp) :
    let r := stepBioChannel base st inp
    let cI := bioChanCdcIn st inp
    r.1.cdc.wr.sDom = wrSNext 1#1 0#2 (cdcWrInOf cI).s st.cdc.wr.sDom st.cdc.wr.mDom ∧
    r.1.cdc.wr.mDom = st.cdc.wr.mDom ∧
    r.1.cdc.rd.sDom = rdSNext 1#1 0#2 (cdcRdInOf cI).s st.cdc.rd.sDom st.cdc.rd.mDom ∧
    r.1.cdc.rd.mDom = st.cdc.rd.mDom ∧ r.1.a2a = st.a2a ∧ r.1.apb = st.apb ∧
    r.2.s = (cdcOut st.cdc).s ∧ isApbPClkAccess (inp, r.2) = false := by
  rcases hSys with ⟨hSR, hPR, hPrdy, hPerr, hTkS, hTkP⟩
  dsimp only; rw [stepBioChannel_split]; dsimp only [bioChanCdcIn, bioChanApbIn]
  rw [stepCdc_split, stepCdcWr_spec, stepCdcRd_spec]
  simp only [cdcWrInOf, cdcRdInOf, cdcOut, cdcOutOf, wrMNext, rdMNext, isApbPClkAccess,
    hSR, hPR, hTkS, hTkP, show (0#1 == 1#1) = false by decide, Bool.false_or,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, and_self]

theorem bc_pTick (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (hP : IsPTick inp) :
    let r := stepBioChannel base st inp
    let cI := bioChanCdcIn st inp
    let pb := stepPBridge base st.a2a st.apb (cdcOut st.cdc).m inp.prdata
    r.1.cdc.wr.sDom = st.cdc.wr.sDom ∧
    r.1.cdc.wr.mDom = wrMNext 1#1 0#2 (cdcWrInOf cI).m st.cdc.wr.sDom st.cdc.wr.mDom ∧
    r.1.cdc.rd.sDom = st.cdc.rd.sDom ∧
    r.1.cdc.rd.mDom = rdMNext 1#1 0#2 (cdcRdInOf cI).m st.cdc.rd.sDom st.cdc.rd.mDom ∧
    r.1.a2a = pb.1 ∧ r.1.apb = pb.2.1 ∧ r.2.s = (cdcOut st.cdc).s ∧
    r.2.paddr = pb.2.2.2.paddr ∧ r.2.psel = pb.2.2.2.psel ∧ r.2.penable = pb.2.2.2.penable ∧
    r.2.pwdata = pb.2.2.2.pwdata ∧ r.2.pwrite = pb.2.2.2.pwrite := by
  rcases hP with ⟨hSR, hPR, hPrdy, hPerr, hTkS, hTkP⟩
  dsimp only
  have hPb := stepBioChannel_pTick_eq_pBridge base st inp hTkP hPR hPrdy hPerr
  refine ⟨?_, ?_, ?_, ?_, hPb.1, hPb.2.1, ?_,
    hPb.2.2.1, hPb.2.2.2.1, hPb.2.2.2.2.1, hPb.2.2.2.2.2.1, hPb.2.2.2.2.2.2.1⟩
  all_goals rw [stepBioChannel_split]; dsimp only [bioChanCdcIn]
  all_goals rw [stepCdc_split, stepCdcWr_spec, stepCdcRd_spec]
  all_goals simp only [cdcWrInOf, cdcRdInOf, cdcOut, cdcOutOf, wrSNext, rdSNext,
    hSR, hPR, hTkS, hTkP, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte]

theorem bc_wrOk0 (st : BioChanState) (inp : BioChanIn) (hSR : inp.sys_rst = 0#1)
    (hPR : inp.p_rst = 0#1) (hBv0 : (axi2AhbOutSpec st.a2a).bvalid = 0#1) :
    WrStepOk 0#2 st.cdc.wr (cdcWrInOf (bioChanCdcIn st inp)) :=
  ⟨hSR, hPR, rfl, fun h => by dsimp only [cdcWrInOf, bioChanCdcIn] at h; rw [hBv0] at h; cases h⟩

theorem bc_rdOk0 (st : BioChanState) (inp : BioChanIn) (hSR : inp.sys_rst = 0#1)
    (hPR : inp.p_rst = 0#1) (hRv0 : (axi2AhbOutSpec st.a2a).rvalid = 0#1) :
    RdStepOk 0#2 st.cdc.rd (cdcRdInOf (bioChanCdcIn st inp)) :=
  ⟨hSR, hPR, rfl, fun _ _ => hRv0⟩

theorem bc_idle_bv_rv0 {a : Axi2AhbState} (h : Axi2AhbIdleInv a) :
    (axi2AhbOutSpec a).bvalid = 0#1 ∧ (axi2AhbOutSpec a).rvalid = 0#1 := by
  dsimp only [axi2AhbOutSpec]; rw [h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1]; decide

theorem bc_rdIdle_stay_sys (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (hSys : IsSysTick inp) (hNoAr : inp.s.ar.valid = 0#1)
    (hInv : CdcRdInv 0#2 st.cdc.rd (.idle none)) :
    CdcRdInv 0#2 (stepBioChannel base st inp).1.cdc.rd (.idle none) :=
  bc_cdcRd_step base st inp (.idle none) (.idle none) hInv
    ⟨hSys.1, hSys.2.1, rfl, fun h _ => by rw [hInv.2.2.2.2.2.2.2.1] at h; cases h⟩
    (by dsimp only [nextRdPhase, cdcRdInOf, bioChanCdcIn]
        simp only [hNoAr, show (0#1 == 1#1) = false by decide, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte])

theorem bc_rdIdle_stay_p (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (hP : IsPTick inp) (hInv : CdcRdInv 0#2 st.cdc.rd (.idle none)) :
    CdcRdInv 0#2 (stepBioChannel base st inp).1.cdc.rd (.idle none) :=
  bc_cdcRd_step base st inp (.idle none) (.idle none) hInv
    ⟨hP.1, hP.2.1, rfl, fun h _ => by rw [hInv.2.2.2.2.2.2.2.1] at h; cases h⟩
    (by dsimp only [nextRdPhase, cdcRdInOf, bioChanCdcIn]
        simp only [hP.2.2.2.2.1, show (0#1 == 1#1) = false by decide, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte])

theorem bc_wrIdle_stay_sys (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (hSys : IsSysTick inp) (hNoAw : inp.s.aw.valid = 0#1) (hNoW : inp.s.w.valid = 0#1)
    (hInv : CdcWrInv 0#2 st.cdc.wr (.idle none)) (hBv0 : (axi2AhbOutSpec st.a2a).bvalid = 0#1) :
    CdcWrInv 0#2 (stepBioChannel base st inp).1.cdc.wr (.idle none) :=
  bc_cdcWr_step base st inp (.idle none) (.idle none) hInv (bc_wrOk0 st inp hSys.1 hSys.2.1 hBv0)
    (by dsimp only [nextWrPhase, cdcWrInOf, bioChanCdcIn]
        simp only [hNoAw, hNoW, show (0#1 == 1#1) = false by decide, Bool.false_eq_true,
          ↓reduceIte, ite_self])

theorem bc_wrIdle_stay_p (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (hP : IsPTick inp) (hInv : CdcWrInv 0#2 st.cdc.wr (.idle none))
    (hBv0 : (axi2AhbOutSpec st.a2a).bvalid = 0#1) :
    CdcWrInv 0#2 (stepBioChannel base st inp).1.cdc.wr (.idle none) :=
  bc_cdcWr_step base st inp (.idle none) (.idle none) hInv (bc_wrOk0 st inp hP.1 hP.2.1 hBv0)
    (by dsimp only [nextWrPhase, cdcWrInOf, bioChanCdcIn]
        simp only [hP.2.2.2.2.1, show (0#1 == 1#1) = false by decide,
          Bool.false_eq_true, ↓reduceIte])

theorem bc_wrS (base : BitVec 24) (s : BioChanState) (inp : BioChanIn)
    (hSys : IsSysTick inp)
    (ph ph' : WrPhase) (hNoAr : inp.s.ar.valid = 0#1) (hW : CdcWrInv 0#2 s.cdc.wr ph)
    (hR : CdcRdInv 0#2 s.cdc.rd (.idle none))
    (hOk : WrStepOk 0#2 s.cdc.wr (cdcWrInOf (bioChanCdcIn s inp)))
    (hEq : nextWrPhase 0#2 s.cdc.wr (cdcWrInOf (bioChanCdcIn s inp)) ph = ph') :
    let r := stepBioChannel base s inp
    CdcWrInv 0#2 r.1.cdc.wr ph' ∧ CdcRdInv 0#2 r.1.cdc.rd (.idle none) ∧
    r.1.a2a = s.a2a ∧ r.1.apb = s.apb ∧ r.1.cdc.wr.mDom = s.cdc.wr.mDom ∧
    r.1.cdc.rd.mDom = s.cdc.rd.mDom ∧ r.2.s.b = (wrOut s.cdc.wr).s.b ∧
    isApbPClkAccess (inp, r.2) = false := by
  have hs := bc_sysTick base s inp hSys
  exact ⟨bc_cdcWr_step base s inp ph ph' hW hOk hEq,
    bc_rdIdle_stay_sys base s inp hSys hNoAr hR,
    hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.1, hs.2.2.2.1,
    by rw [hs.2.2.2.2.2.2.1]; rfl, hs.2.2.2.2.2.2.2⟩

theorem bc_wrP (base : BitVec 24) (s : BioChanState) (inp : BioChanIn) (hP : IsPTick inp)
    (ph ph' : WrPhase) (hW : CdcWrInv 0#2 s.cdc.wr ph) (hR : CdcRdInv 0#2 s.cdc.rd (.idle none))
    (hA : Axi2AhbIdleInv s.a2a) (hAp : ApbIdle s.apb)
    (hAw : s.cdc.wr.mDom.m_axil_awvalid_reg = 0#1) (hWv : s.cdc.wr.mDom.m_axil_wvalid_reg = 0#1)
    (hEq : nextWrPhase 0#2 s.cdc.wr (cdcWrInOf (bioChanCdcIn s inp)) ph = ph') :
    let r := stepBioChannel base s inp
    CdcWrInv 0#2 r.1.cdc.wr ph' ∧ CdcRdInv 0#2 r.1.cdc.rd (.idle none) ∧
    Axi2AhbIdleInv r.1.a2a ∧ r.1.a2a.cmd.read = s.a2a.cmd.read ∧ ApbIdle r.1.apb ∧
    r.1.cdc.wr.sDom = s.cdc.wr.sDom ∧ r.2.s.b = (wrOut s.cdc.wr).s.b ∧
    isApbPClkAccess (inp, r.2) = false := by
  have hp := bc_pTick base s inp hP
  have hpb := pBridge_idle_step base s.a2a s.apb (cdcOut s.cdc).m inp.prdata
    hA hAp hAw hWv hR.2.2.2.2.2.2.2.1
  exact ⟨bc_cdcWr_step base s inp ph ph' hW (bc_wrOk0 s inp hP.1 hP.2.1 (bc_idle_bv_rv0 hA).1) hEq,
    bc_rdIdle_stay_p base s inp hP hR, hp.2.2.2.2.1 ▸ hpb.1, by rw [hp.2.2.2.2.1]; exact hpb.2.1,
    hp.2.2.2.2.2.1 ▸ hpb.2.2.1, hp.1, by rw [hp.2.2.2.2.2.2.1]; rfl,
    isApbPClk_of_pe0 (hp.2.2.2.2.2.2.2.2.2.1.trans hpb.2.2.2.2.2.2)⟩

theorem bc_rdS (base : BitVec 24) (s : BioChanState) (inp : BioChanIn)
    (hSys : IsSysTick inp)
    (ph ph' : RdPhase) (hNoAw : inp.s.aw.valid = 0#1) (hNoW : inp.s.w.valid = 0#1)
    (hW : CdcWrInv 0#2 s.cdc.wr (.idle none)) (hR : CdcRdInv 0#2 s.cdc.rd ph)
    (hBv0 : (axi2AhbOutSpec s.a2a).bvalid = 0#1)
    (hOk : RdStepOk 0#2 s.cdc.rd (cdcRdInOf (bioChanCdcIn s inp)))
    (hEq : nextRdPhase 0#2 s.cdc.rd (cdcRdInOf (bioChanCdcIn s inp)) ph = ph') :
    let r := stepBioChannel base s inp
    CdcWrInv 0#2 r.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 r.1.cdc.rd ph' ∧
    r.1.a2a = s.a2a ∧ r.1.apb = s.apb ∧ r.1.cdc.wr.mDom = s.cdc.wr.mDom ∧
    r.1.cdc.rd.mDom = s.cdc.rd.mDom ∧ r.2.s.r = (rdOut s.cdc.rd).s.r ∧
    isApbPClkAccess (inp, r.2) = false := by
  have hs := bc_sysTick base s inp hSys
  exact ⟨bc_wrIdle_stay_sys base s inp hSys hNoAw hNoW hW hBv0,
    bc_cdcRd_step base s inp ph ph' hR hOk hEq, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
    hs.2.1, hs.2.2.2.1, by rw [hs.2.2.2.2.2.2.1]; rfl, hs.2.2.2.2.2.2.2⟩

theorem bc_rdP (base : BitVec 24) (s : BioChanState) (inp : BioChanIn) (hP : IsPTick inp)
    (ph ph' : RdPhase) (hW : CdcWrInv 0#2 s.cdc.wr (.idle none)) (hR : CdcRdInv 0#2 s.cdc.rd ph)
    (hA : Axi2AhbIdleInv s.a2a) (hAp : ApbIdle s.apb)
    (hAr : s.cdc.rd.mDom.m_axil_arvalid_reg = 0#1)
    (hEq : nextRdPhase 0#2 s.cdc.rd (cdcRdInOf (bioChanCdcIn s inp)) ph = ph') :
    let r := stepBioChannel base s inp
    CdcWrInv 0#2 r.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 r.1.cdc.rd ph' ∧
    Axi2AhbIdleInv r.1.a2a ∧ r.1.a2a.cmd.read = s.a2a.cmd.read ∧ ApbIdle r.1.apb ∧
    r.1.cdc.rd.sDom = s.cdc.rd.sDom ∧ r.2.s.r = (rdOut s.cdc.rd).s.r ∧
    isApbPClkAccess (inp, r.2) = false := by
  have hp := bc_pTick base s inp hP
  have hpb := pBridge_idle_step base s.a2a s.apb (cdcOut s.cdc).m inp.prdata
    hA hAp hW.2.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.2.1 hAr
  exact ⟨bc_wrIdle_stay_p base s inp hP hW (bc_idle_bv_rv0 hA).1,
    bc_cdcRd_step base s inp ph ph' hR (bc_rdOk0 s inp hP.1 hP.2.1 (bc_idle_bv_rv0 hA).2) hEq,
    hp.2.2.2.2.1 ▸ hpb.1, by rw [hp.2.2.2.2.1]; exact hpb.2.1,
    hp.2.2.2.2.2.1 ▸ hpb.2.2.1, hp.2.2.1, by rw [hp.2.2.2.2.2.2.1]; rfl,
    isApbPClk_of_pe0 (hp.2.2.2.2.2.2.2.2.2.1.trans hpb.2.2.2.2.2.2)⟩

/-- **Arbitrary Idle Padding Preservation (`bioChannel_idle_pad_preserved`, `<= std3`):**
ANY finite interleaving of idle `sys_clk` and `p_clk` ticks preserves `BioChanIdleInv` and
`cmd.read`, with zero `BVALID`, zero `RVALID`, and zero `p_clk`-edge APB ACCESS beats. -/
theorem bioChannel_idle_pad_preserved (base : BitVec 24) (st0 : BioChanState)
    (pad : List BioChanIn) (hInv : BioChanIdleInv st0) (hPad : ∀ i ∈ pad, IsIdleTick i) :
    let res := runBioChan base st0 pad
    BioChanIdleInv res.1 ∧ res.1.a2a.cmd.read = st0.a2a.cmd.read ∧
    (∀ o ∈ res.2, o.s.b.valid = 0#1 ∧ o.s.r.valid = 0#1) ∧
    (∀ io ∈ pad.zip res.2, isApbPClkAccess io = false) := by
  induction pad generalizing st0 with
  | nil => exact ⟨hInv, rfl, (fun _ h => by cases h), fun _ h => by cases h⟩
  | cons i tl ih =>
    have hI0 := hPad i (List.mem_cons_self ..)
    have hITl : ∀ x ∈ tl, IsIdleTick x := fun x hx => hPad x (List.mem_cons_of_mem _ hx)
    rcases hInv with ⟨⟨hW0, hR0⟩, hA0, hF0, hPs0, hPe0⟩
    have hP0 : ApbIdle st0.apb := ⟨hF0, hPs0, hPe0⟩
    rw [runBioChan_cons_eq]; generalize hr : stepBioChannel base st0 i = r
    have hStep : BioChanIdleInv r.1 ∧ r.1.a2a.cmd.read = st0.a2a.cmd.read ∧
        r.2.s.b.valid = 0#1 ∧ r.2.s.r.valid = 0#1 ∧ isApbPClkAccess (i, r.2) = false := by
      rcases hI0 with ⟨hSys, hAw, hW, hAr⟩ | hPt
      · have hs := bc_sysTick base st0 i hSys; rw [hr] at hs
        have hW1 := bc_wrIdle_stay_sys base st0 i hSys hAw hW hW0 (bc_idle_bv_rv0 hA0).1
        have hR1 := bc_rdIdle_stay_sys base st0 i hSys hAr hR0
        rw [hr] at hW1 hR1
        refine ⟨⟨⟨hW1, hR1⟩, hs.2.2.2.2.1 ▸ hA0, hs.2.2.2.2.2.1 ▸ hF0,
            hs.2.2.2.2.2.1 ▸ hPs0, hs.2.2.2.2.2.1 ▸ hPe0⟩,
          by rw [hs.2.2.2.2.1], ?_, ?_, hs.2.2.2.2.2.2.2⟩
        · rw [hs.2.2.2.2.2.2.1]; exact hW0.2.2.2.2.2.1
        · rw [hs.2.2.2.2.2.2.1]; exact hR0.2.2.2.2.1
      · have hp := bc_pTick base st0 i hPt; rw [hr] at hp
        have hW1 := bc_wrIdle_stay_p base st0 i hPt hW0 (bc_idle_bv_rv0 hA0).1
        have hR1 := bc_rdIdle_stay_p base st0 i hPt hR0
        have hpb := pBridge_idle_step base st0.a2a st0.apb (cdcOut st0.cdc).m i.prdata
          hA0 hP0 hW0.2.2.2.2.2.2.2.2.1 hW0.2.2.2.2.2.2.2.2.2.1 hR0.2.2.2.2.2.2.2.1
        rw [hr] at hW1 hR1
        refine ⟨⟨⟨hW1, hR1⟩, hp.2.2.2.2.1 ▸ hpb.1, (hp.2.2.2.2.2.1 ▸ hpb.2.2.1).1,
            (hp.2.2.2.2.2.1 ▸ hpb.2.2.1).2.1, (hp.2.2.2.2.2.1 ▸ hpb.2.2.1).2.2⟩,
          by rw [hp.2.2.2.2.1]; exact hpb.2.1, ?_, ?_,
          isApbPClk_of_pe0 (hp.2.2.2.2.2.2.2.2.2.1.trans hpb.2.2.2.2.2.2)⟩
        · rw [hp.2.2.2.2.2.2.1]; exact hW0.2.2.2.2.2.1
        · rw [hp.2.2.2.2.2.2.1]; exact hR0.2.2.2.2.1
    rcases ih r.1 hStep.1 hITl with ⟨hInvF, hRdF, hOuts, hNoAcc⟩
    refine ⟨hInvF, hRdF.trans hStep.2.1, fun o ho => ?_, fun io hio => ?_⟩
    · rcases List.mem_cons.mp ho with rfl | hot
      · exact ⟨hStep.2.2.1, hStep.2.2.2.1⟩
      · exact hOuts o hot
    · simp only [List.zip_cons_cons, List.mem_cons] at hio
      rcases hio with rfl | hiot
      · exact hStep.2.2.2.2
      · exact hNoAcc io hiot

theorem bc_wr_sysPad_run (base : BitVec 24) (st0 : BioChanState) (pad : List BioChanIn)
    (ph : WrPhase) (hW0 : CdcWrInv 0#2 st0.cdc.wr ph) (hR0 : CdcRdInv 0#2 st0.cdc.rd (.idle none))
    (hPad : ∀ i ∈ pad, IsIdleSysTick i)
    (hOk : ∀ (t : BioChanState) (i : BioChanIn),
      CdcWrInv 0#2 t.cdc.wr ph → t.a2a = st0.a2a → IsIdleSysTick i →
      WrStepOk 0#2 t.cdc.wr (cdcWrInOf (bioChanCdcIn t i)))
    (hStay : ∀ (t : BioChanState) (i : BioChanIn), CdcWrInv 0#2 t.cdc.wr ph → IsIdleSysTick i →
      nextWrPhase 0#2 t.cdc.wr (cdcWrInOf (bioChanCdcIn t i)) ph = ph)
    (hBv : ∀ (t : BioChanState), CdcWrInv 0#2 t.cdc.wr ph → (wrOut t.cdc.wr).s.b.valid = 0#1) :
    let res := runBioChan base st0 pad
    CdcWrInv 0#2 res.1.cdc.wr ph ∧ CdcRdInv 0#2 res.1.cdc.rd (.idle none) ∧
    res.1.a2a = st0.a2a ∧ res.1.apb = st0.apb ∧
    res.1.cdc.wr.mDom = st0.cdc.wr.mDom ∧ res.1.cdc.rd.mDom = st0.cdc.rd.mDom ∧
    (cdcOut res.1.cdc).m = (cdcOut st0.cdc).m ∧
    (∀ o ∈ res.2, o.s.b.valid = 0#1) ∧ (∀ io ∈ pad.zip res.2, isApbPClkAccess io = false) := by
  induction pad generalizing st0 with
  | nil =>
    exact ⟨hW0, hR0, rfl, rfl, rfl, rfl, rfl, (fun _ h => by cases h), fun _ h => by cases h⟩
  | cons i tl ih =>
    have hI0 := hPad i (List.mem_cons_self ..)
    have hITl : ∀ x ∈ tl, IsIdleSysTick x := fun x hx => hPad x (List.mem_cons_of_mem _ hx)
    rw [runBioChan_cons_eq]; generalize hr : stepBioChannel base st0 i = r
    have ⟨w1, rd1, a1, p1, wm1, rm1, b1, ac1⟩ :=
      bc_wrS base st0 i hI0.1 ph ph hI0.2.2.2 hW0 hR0 (hOk st0 i hW0 rfl hI0) (hStay st0 i hW0 hI0)
    rw [hr] at w1 rd1 a1 p1 wm1 rm1 b1 ac1
    have hMEq : (cdcOut r.1.cdc).m = (cdcOut st0.cdc).m := by
      simp [cdcOut, cdcOutOf, wrOut, rdOut, wm1, rm1]
    rcases ih r.1 w1 rd1 hITl (fun t j ht ha hj => hOk t j ht (ha.trans a1) hj) with
      ⟨wF, rdF, aF, pF, wmF, rmF, mF, bF, acF⟩
    refine ⟨wF, rdF, aF.trans a1, pF.trans p1, wmF.trans wm1, rmF.trans rm1, mF.trans hMEq,
      fun o ho => ?_, fun io hio => ?_⟩
    · rcases List.mem_cons.mp ho with rfl | hot
      · rw [b1]; exact hBv st0 hW0
      · exact bF o hot
    · simp only [List.zip_cons_cons, List.mem_cons] at hio
      rcases hio with rfl | hiot
      · exact ac1
      · exact acF io hiot

theorem bc_wr_pPad_run (base : BitVec 24) (st0 : BioChanState) (pad : List BioChanIn)
    (ph : WrPhase) (hW0 : CdcWrInv 0#2 st0.cdc.wr ph) (hR0 : CdcRdInv 0#2 st0.cdc.rd (.idle none))
    (hA0 : Axi2AhbIdleInv st0.a2a) (hP0 : ApbIdle st0.apb) (hPad : ∀ i ∈ pad, IsPTick i)
    (hAw0 : ∀ (t : BioChanState), CdcWrInv 0#2 t.cdc.wr ph →
      t.cdc.wr.mDom.m_axil_awvalid_reg = 0#1 ∧ t.cdc.wr.mDom.m_axil_wvalid_reg = 0#1)
    (hStay : ∀ (t : BioChanState) (i : BioChanIn), CdcWrInv 0#2 t.cdc.wr ph → IsPTick i →
      nextWrPhase 0#2 t.cdc.wr (cdcWrInOf (bioChanCdcIn t i)) ph = ph) :
    let res := runBioChan base st0 pad
    CdcWrInv 0#2 res.1.cdc.wr ph ∧ CdcRdInv 0#2 res.1.cdc.rd (.idle none) ∧
    Axi2AhbIdleInv res.1.a2a ∧ res.1.a2a.cmd.read = st0.a2a.cmd.read ∧ ApbIdle res.1.apb ∧
    res.1.cdc.wr.sDom = st0.cdc.wr.sDom ∧
    (∀ o ∈ res.2, o.s.b.valid = (wrOut st0.cdc.wr).s.b.valid) ∧
    (∀ io ∈ pad.zip res.2, isApbPClkAccess io = false) := by
  induction pad generalizing st0 with
  | nil =>
    exact ⟨hW0, hR0, hA0, rfl, hP0, rfl, (fun _ h => by cases h), fun _ h => by cases h⟩
  | cons i tl ih =>
    have hI0 := hPad i (List.mem_cons_self ..)
    have hITl : ∀ x ∈ tl, IsPTick x := fun x hx => hPad x (List.mem_cons_of_mem _ hx)
    rw [runBioChan_cons_eq]; generalize hr : stepBioChannel base st0 i = r
    have ⟨w1, rd1, a1, ar1, p1, sD1, b1, ac1⟩ := bc_wrP base st0 i hI0 ph ph hW0 hR0 hA0 hP0
      (hAw0 st0 hW0).1 (hAw0 st0 hW0).2 (hStay st0 i hW0 hI0)
    rw [hr] at w1 rd1 a1 ar1 p1 sD1 b1 ac1
    rcases ih r.1 w1 rd1 a1 p1 hITl with ⟨wF, rdF, aF, arF, pF, sDF, bF, acF⟩
    refine ⟨wF, rdF, aF, arF.trans ar1, pF, sDF.trans sD1, fun o ho => ?_, fun io hio => ?_⟩
    · rcases List.mem_cons.mp ho with rfl | hot
      · rw [b1]
      · exact (bF o hot).trans (by simp [wrOut, sD1])
    · simp only [List.zip_cons_cons, List.mem_cons] at hio
      rcases hio with rfl | hiot
      · exact ac1
      · exact acF io hiot

theorem bc_rd_sysPad_run (base : BitVec 24) (st0 : BioChanState) (pad : List BioChanIn)
    (ph : RdPhase) (hW0 : CdcWrInv 0#2 st0.cdc.wr (.idle none)) (hR0 : CdcRdInv 0#2 st0.cdc.rd ph)
    (hBv0 : (axi2AhbOutSpec st0.a2a).bvalid = 0#1) (hPad : ∀ i ∈ pad, IsIdleSysTick i)
    (hOk : ∀ (t : BioChanState) (i : BioChanIn),
      CdcRdInv 0#2 t.cdc.rd ph → t.a2a = st0.a2a → IsIdleSysTick i →
      RdStepOk 0#2 t.cdc.rd (cdcRdInOf (bioChanCdcIn t i)))
    (hStay : ∀ (t : BioChanState) (i : BioChanIn), CdcRdInv 0#2 t.cdc.rd ph → IsIdleSysTick i →
      nextRdPhase 0#2 t.cdc.rd (cdcRdInOf (bioChanCdcIn t i)) ph = ph)
    (hRv : ∀ (t : BioChanState), CdcRdInv 0#2 t.cdc.rd ph → (rdOut t.cdc.rd).s.r.valid = 0#1) :
    let res := runBioChan base st0 pad
    CdcWrInv 0#2 res.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 res.1.cdc.rd ph ∧
    res.1.a2a = st0.a2a ∧ res.1.apb = st0.apb ∧
    res.1.cdc.wr.mDom = st0.cdc.wr.mDom ∧ res.1.cdc.rd.mDom = st0.cdc.rd.mDom ∧
    (cdcOut res.1.cdc).m = (cdcOut st0.cdc).m ∧
    (∀ o ∈ res.2, o.s.r.valid = 0#1) ∧ (∀ io ∈ pad.zip res.2, isApbPClkAccess io = false) := by
  induction pad generalizing st0 with
  | nil =>
    exact ⟨hW0, hR0, rfl, rfl, rfl, rfl, rfl, (fun _ h => by cases h), fun _ h => by cases h⟩
  | cons i tl ih =>
    have hI0 := hPad i (List.mem_cons_self ..)
    have hITl : ∀ x ∈ tl, IsIdleSysTick x := fun x hx => hPad x (List.mem_cons_of_mem _ hx)
    rw [runBioChan_cons_eq]; generalize hr : stepBioChannel base st0 i = r
    have ⟨w1, rd1, a1, p1, wm1, rm1, rO1, ac1⟩ := bc_rdS base st0 i hI0.1 ph ph
      hI0.2.1 hI0.2.2.1 hW0 hR0 hBv0 (hOk st0 i hR0 rfl hI0) (hStay st0 i hR0 hI0)
    rw [hr] at w1 rd1 a1 p1 wm1 rm1 rO1 ac1
    have hMEq : (cdcOut r.1.cdc).m = (cdcOut st0.cdc).m := by
      simp [cdcOut, cdcOutOf, wrOut, rdOut, wm1, rm1]
    rcases ih r.1 w1 rd1 (a1 ▸ hBv0) hITl (fun t j ht ha hj => hOk t j ht (ha.trans a1) hj) with
      ⟨wF, rdF, aF, pF, wmF, rmF, mF, rF, acF⟩
    refine ⟨wF, rdF, aF.trans a1, pF.trans p1, wmF.trans wm1, rmF.trans rm1, mF.trans hMEq,
      fun o ho => ?_, fun io hio => ?_⟩
    · rcases List.mem_cons.mp ho with rfl | hot
      · rw [rO1]; exact hRv st0 hR0
      · exact rF o hot
    · simp only [List.zip_cons_cons, List.mem_cons] at hio
      rcases hio with rfl | hiot
      · exact ac1
      · exact acF io hiot

theorem bc_rd_pPad_run (base : BitVec 24) (st0 : BioChanState) (pad : List BioChanIn)
    (ph : RdPhase) (hW0 : CdcWrInv 0#2 st0.cdc.wr (.idle none)) (hR0 : CdcRdInv 0#2 st0.cdc.rd ph)
    (hA0 : Axi2AhbIdleInv st0.a2a) (hP0 : ApbIdle st0.apb) (hPad : ∀ i ∈ pad, IsPTick i)
    (hAr0 : ∀ (t : BioChanState), CdcRdInv 0#2 t.cdc.rd ph → t.cdc.rd.mDom.m_axil_arvalid_reg = 0#1)
    (hStay : ∀ (t : BioChanState) (i : BioChanIn), CdcRdInv 0#2 t.cdc.rd ph → IsPTick i →
      nextRdPhase 0#2 t.cdc.rd (cdcRdInOf (bioChanCdcIn t i)) ph = ph) :
    let res := runBioChan base st0 pad
    CdcWrInv 0#2 res.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 res.1.cdc.rd ph ∧
    Axi2AhbIdleInv res.1.a2a ∧ res.1.a2a.cmd.read = st0.a2a.cmd.read ∧ ApbIdle res.1.apb ∧
    res.1.cdc.rd.sDom = st0.cdc.rd.sDom ∧
    (∀ o ∈ res.2, o.s.r.valid = (rdOut st0.cdc.rd).s.r.valid) ∧
    (∀ io ∈ pad.zip res.2, isApbPClkAccess io = false) := by
  induction pad generalizing st0 with
  | nil =>
    exact ⟨hW0, hR0, hA0, rfl, hP0, rfl, (fun _ h => by cases h), fun _ h => by cases h⟩
  | cons i tl ih =>
    have hI0 := hPad i (List.mem_cons_self ..)
    have hITl : ∀ x ∈ tl, IsPTick x := fun x hx => hPad x (List.mem_cons_of_mem _ hx)
    rw [runBioChan_cons_eq]; generalize hr : stepBioChannel base st0 i = r
    have ⟨w1, rd1, a1, ar1, p1, sD1, rO1, ac1⟩ := bc_rdP base st0 i hI0 ph ph hW0 hR0 hA0 hP0
      (hAr0 st0 hR0) (hStay st0 i hR0 hI0)
    rw [hr] at w1 rd1 a1 ar1 p1 sD1 rO1 ac1
    rcases ih r.1 w1 rd1 a1 p1 hITl with ⟨wF, rdF, aF, arF, pF, sDF, rF, acF⟩
    refine ⟨wF, rdF, aF, arF.trans ar1, pF, sDF.trans sD1, fun o ho => ?_, fun io hio => ?_⟩
    · rcases List.mem_cons.mp ho with rfl | hot
      · rw [rO1]
      · exact (rF o hot).trans (by simp [rdOut, sD1])
    · simp only [List.zip_cons_cons, List.mem_cons] at hio
      rcases hio with rfl | hiot
      · exact ac1
      · exact acF io hiot

-- Exact 3-tick `PaddedPrefix` 2-FF synchronizer flush helpers (zero trailing cross-domain drift!)
theorem bc_wr_3p_sync_pad (base : BitVec 24) (s : BioChanState) (tr : List BioChanIn)
    (ph ph' : WrPhase) (fVal : BitVec 1)
    (hW : CdcWrInv 0#2 s.cdc.wr ph) (hR : CdcRdInv 0#2 s.cdc.rd (.idle none))
    (hA : Axi2AhbIdleInv s.a2a) (hAp : ApbIdle s.apb)
    (hSync0 : s.cdc.wr.mDom.s_flag_sync_reg_1 = ~~~fVal ∧ s.cdc.wr.mDom.s_flag_sync_reg_2 = ~~~fVal)
    (hTr : PaddedPrefix IsIdleSysTick [IsPTick, IsPTick, IsPTick] tr)
    (hAw0 : ∀ (t : BioChanState), CdcWrInv 0#2 t.cdc.wr ph →
      t.cdc.wr.mDom.m_axil_awvalid_reg = 0#1 ∧ t.cdc.wr.mDom.m_axil_wvalid_reg = 0#1 ∧
      t.cdc.wr.sDom.s_flag_reg = fVal ∧ (wrOut t.cdc.wr).s.b.valid = 0#1)
    (hSysStay : ∀ (t : BioChanState) (i : BioChanIn), CdcWrInv 0#2 t.cdc.wr ph → IsIdleSysTick i →
      nextWrPhase 0#2 t.cdc.wr (cdcWrInOf (bioChanCdcIn t i)) ph = ph)
    (hPStay : ∀ (t : BioChanState) (i : BioChanIn),
      t.cdc.wr.mDom.s_flag_sync_reg_2 = ~~~fVal → IsPTick i →
      nextWrPhase 0#2 t.cdc.wr (cdcWrInOf (bioChanCdcIn t i)) ph = ph)
    (hPAdv : ∀ (t : BioChanState) (i : BioChanIn),
      t.cdc.wr.mDom.s_flag_sync_reg_2 = fVal → IsPTick i →
      nextWrPhase 0#2 t.cdc.wr (cdcWrInOf (bioChanCdcIn t i)) ph = ph') :
    let res := runBioChan base s tr
    CdcWrInv 0#2 res.1.cdc.wr ph' ∧ CdcRdInv 0#2 res.1.cdc.rd (.idle none) ∧
    Axi2AhbIdleInv res.1.a2a ∧ res.1.a2a.cmd.read = s.a2a.cmd.read ∧ ApbIdle res.1.apb ∧
    (∃ t : BioChanState, CdcWrInv 0#2 t.cdc.wr ph ∧ res.1.cdc.wr.sDom = t.cdc.wr.sDom) ∧
    (∀ o ∈ res.2, o.s.b.valid = 0#1) ∧ (∀ io ∈ tr.zip res.2, isApbPClkAccess io = false) := by
  rcases paddedPrefix_cons_split hTr with ⟨p1, i1, r1, rfl, hp1, hi1, hTr1⟩
  rcases paddedPrefix_cons_split hTr1 with ⟨p2, i2, r2, rfl, hp2, hi2, hTr2⟩
  rcases paddedPrefix_singleton_split hTr2 with ⟨p3, i3, rfl, hp3, hi3⟩
  have hOkPh : ∀ (st : BioChanState) (hA' : Axi2AhbIdleInv st.a2a) t i,
      CdcWrInv 0#2 t.cdc.wr ph → t.a2a = st.a2a → IsIdleSysTick i →
      WrStepOk 0#2 t.cdc.wr (cdcWrInOf (bioChanCdcIn t i)) := fun st hA' t i _ ha hi =>
    bc_wrOk0 t i hi.1.1 hi.1.2.1 (ha ▸ (bc_idle_bv_rv0 hA').1)
  rw [runBioChan_append]; generalize hP1 : runBioChan base s p1 = q1; dsimp only
  have hQ1 := bc_wr_sysPad_run base s p1 ph hW hR hp1 (hOkPh s hA) hSysStay
    (fun t ht => (hAw0 t ht).2.2.2)
  rw [hP1] at hQ1; rcases hQ1 with ⟨w1a, rd1a, a1a, p1a, wm1a, _, _, b1a, ac1a⟩
  rw [runBioChan_cons_eq]; generalize hI1 : stepBioChannel base q1.1 i1 = s1
  have ⟨w1, rd1, a1, ar1, ap1, _, b1, ac1⟩ := bc_wrP base q1.1 i1 hi1 ph ph w1a rd1a
    (a1a ▸ hA) (p1a ▸ hAp) (hAw0 q1.1 w1a).1 (hAw0 q1.1 w1a).2.1
    (hPStay q1.1 i1 (by rw [wm1a]; exact hSync0.2) hi1)
  rw [hI1] at w1 rd1 a1 ar1 ap1 b1 ac1
  have hS1 : s1.1.cdc.wr.mDom.s_flag_sync_reg_1 = fVal ∧
      s1.1.cdc.wr.mDom.s_flag_sync_reg_2 = ~~~fVal := by
    have h := (bc_pTick base q1.1 i1 hi1).2.1; rw [hI1] at h; rw [h]
    simp [wrMNext, (hAw0 q1.1 w1a).2.2.1, wm1a, hSync0.1]
  rw [runBioChan_append]; generalize hP2 : runBioChan base s1.1 p2 = q2; dsimp only
  have hQ2 := bc_wr_sysPad_run base s1.1 p2 ph w1 rd1 hp2 (hOkPh s1.1 a1) hSysStay
    (fun t ht => (hAw0 t ht).2.2.2)
  rw [hP2] at hQ2; rcases hQ2 with ⟨w2a, rd2a, a2a, p2a, wm2a, _, _, b2a, ac2a⟩
  rw [runBioChan_cons_eq]; generalize hI2 : stepBioChannel base q2.1 i2 = s2
  have ⟨w2, rd2, a2, ar2, ap2, _, b2, ac2⟩ := bc_wrP base q2.1 i2 hi2 ph ph w2a rd2a
    (a2a ▸ a1) (p2a ▸ ap1) (hAw0 q2.1 w2a).1 (hAw0 q2.1 w2a).2.1
    (hPStay q2.1 i2 (by rw [wm2a]; exact hS1.2) hi2)
  rw [hI2] at w2 rd2 a2 ar2 ap2 b2 ac2
  have hS2 : s2.1.cdc.wr.mDom.s_flag_sync_reg_2 = fVal := by
    have h := (bc_pTick base q2.1 i2 hi2).2.1; rw [hI2] at h; rw [h]
    simp [wrMNext, wm2a, hS1.1]
  rw [runBioChan_append]; generalize hP3 : runBioChan base s2.1 p3 = q3; dsimp only
  have hQ3 := bc_wr_sysPad_run base s2.1 p3 ph w2 rd2 hp3 (hOkPh s2.1 a2) hSysStay
    (fun t ht => (hAw0 t ht).2.2.2)
  rw [hP3] at hQ3; rcases hQ3 with ⟨w3a, rd3a, a3a, p3a, wm3a, _, _, b3a, ac3a⟩
  rw [runBioChan_singleton]; generalize hI3 : stepBioChannel base q3.1 i3 = s3
  have ⟨w3, rd3, a3, ar3, ap3, sD3, b3, ac3⟩ := bc_wrP base q3.1 i3 hi3 ph ph' w3a rd3a
    (a3a ▸ a2) (p3a ▸ ap2) (hAw0 q3.1 w3a).1 (hAw0 q3.1 w3a).2.1
    (hPAdv q3.1 i3 (by rw [wm3a]; exact hS2) hi3)
  rw [hI3] at w3 rd3 a3 ar3 ap3 sD3 b3 ac3
  have hl1 : p1.length = q1.2.length := (hP1 ▸ runBioChan_len base s p1).symm
  have hl2 : p2.length = q2.2.length := (hP2 ▸ runBioChan_len base s1.1 p2).symm
  have hl3 : p3.length = q3.2.length := (hP3 ▸ runBioChan_len base s2.1 p3).symm
  refine ⟨w3, rd3, a3, by rw [ar3, a3a, ar2, a2a, ar1, a1a], ap3, ⟨q3.1, w3a, sD3⟩,
    fun o ho => ?_, fun io hio => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h1 | rfl | h2 | rfl | h3 | rfl
    · exact b1a o h1
    · rw [b1]; exact (hAw0 q1.1 w1a).2.2.2
    · exact b2a o h2
    · rw [b2]; exact (hAw0 q2.1 w2a).2.2.2
    · exact b3a o h3
    · rw [b3]; exact (hAw0 q3.1 w3a).2.2.2
  · rw [zip_append_of_len hl1] at hio; simp only [List.mem_append, List.zip_cons_cons,
      List.mem_cons] at hio
    rcases hio with h1 | rfl | hRest
    · exact ac1a io h1
    · exact ac1
    · rw [zip_append_of_len hl2] at hRest; simp only [List.mem_append, List.zip_cons_cons,
        List.mem_cons] at hRest
      rcases hRest with h2 | rfl | hRest2
      · exact ac2a io h2
      · exact ac2
      · rw [zip_append_of_len hl3] at hRest2
        simp only [List.mem_append, List.zip_cons_cons, List.zip_nil_right,
          List.mem_cons, List.not_mem_nil, or_false] at hRest2
        rcases hRest2 with h3 | rfl
        · exact ac3a io h3
        · exact ac3

theorem bc_wr_3s_sync_pad (base : BitVec 24) (s : BioChanState) (tr : List BioChanIn)
    (ph ph' : WrPhase) (fVal : BitVec 1)
    (hW : CdcWrInv 0#2 s.cdc.wr ph) (hR : CdcRdInv 0#2 s.cdc.rd (.idle none))
    (hA : Axi2AhbIdleInv s.a2a) (hAp : ApbIdle s.apb)
    (hSync0 : s.cdc.wr.sDom.m_flag_sync_reg_1 = ~~~fVal ∧ s.cdc.wr.sDom.m_flag_sync_reg_2 = ~~~fVal)
    (hTr : PaddedPrefix IsPTick [IsIdleSysTick, IsIdleSysTick, IsIdleSysTick] tr)
    (hMFl : ∀ (t : BioChanState), CdcWrInv 0#2 t.cdc.wr ph →
      t.cdc.wr.mDom.m_axil_awvalid_reg = 0#1 ∧ t.cdc.wr.mDom.m_axil_wvalid_reg = 0#1 ∧
      t.cdc.wr.mDom.m_flag_reg = fVal)
    (hPStay : ∀ (t : BioChanState) (i : BioChanIn), CdcWrInv 0#2 t.cdc.wr ph → IsPTick i →
      nextWrPhase 0#2 t.cdc.wr (cdcWrInOf (bioChanCdcIn t i)) ph = ph)
    (hSStay : ∀ (t : BioChanState) (i : BioChanIn),
      t.cdc.wr.sDom.m_flag_sync_reg_2 = ~~~fVal → IsIdleSysTick i →
      nextWrPhase 0#2 t.cdc.wr (cdcWrInOf (bioChanCdcIn t i)) ph = ph)
    (hSAdv : ∀ (t : BioChanState) (i : BioChanIn),
      t.cdc.wr.sDom.m_flag_sync_reg_2 = fVal → IsIdleSysTick i →
      nextWrPhase 0#2 t.cdc.wr (cdcWrInOf (bioChanCdcIn t i)) ph = ph') :
    let res := runBioChan base s tr
    CdcWrInv 0#2 res.1.cdc.wr ph' ∧ CdcRdInv 0#2 res.1.cdc.rd (.idle none) ∧
    Axi2AhbIdleInv res.1.a2a ∧ ApbIdle res.1.apb ∧
    (∃ t : BioChanState, CdcWrInv 0#2 t.cdc.wr ph ∧ res.1.cdc.wr.mDom = t.cdc.wr.mDom) ∧
    (∀ io ∈ tr.zip res.2, isApbPClkAccess io = false) := by
  rcases paddedPrefix_cons_split hTr with ⟨p1, i1, r1, rfl, hp1, hi1, hTr1⟩
  rcases paddedPrefix_cons_split hTr1 with ⟨p2, i2, r2, rfl, hp2, hi2, hTr2⟩
  rcases paddedPrefix_singleton_split hTr2 with ⟨p3, i3, rfl, hp3, hi3⟩
  rw [runBioChan_append]; generalize hP1 : runBioChan base s p1 = q1; dsimp only
  have hQ1 := bc_wr_pPad_run base s p1 ph hW hR hA hAp hp1
    (fun t ht => ⟨(hMFl t ht).1, (hMFl t ht).2.1⟩) hPStay
  rw [hP1] at hQ1; rcases hQ1 with ⟨w1a, rd1a, a1a, _, ap1a, sD1a, _, ac1a⟩
  rw [runBioChan_cons_eq]; generalize hI1 : stepBioChannel base q1.1 i1 = s1
  have ⟨w1, rd1, a1, ap1, _, _, _, ac1⟩ := bc_wrS base q1.1 i1 hi1.1 ph ph hi1.2.2.2 w1a rd1a
    (bc_wrOk0 q1.1 i1 hi1.1.1 hi1.1.2.1 (bc_idle_bv_rv0 a1a).1)
    (hSStay q1.1 i1 (by rw [sD1a]; exact hSync0.2) hi1)
  rw [hI1] at w1 rd1 a1 ap1 ac1
  have hS1 : s1.1.cdc.wr.sDom.m_flag_sync_reg_1 = fVal ∧
      s1.1.cdc.wr.sDom.m_flag_sync_reg_2 = ~~~fVal := by
    have h := (bc_sysTick base q1.1 i1 hi1.1).1; rw [hI1] at h; rw [h]
    simp [wrSNext, (hMFl q1.1 w1a).2.2, sD1a, hSync0.1]
  rw [runBioChan_append]; generalize hP2 : runBioChan base s1.1 p2 = q2; dsimp only
  have hQ2 := bc_wr_pPad_run base s1.1 p2 ph w1 rd1 (a1 ▸ a1a) (ap1 ▸ ap1a) hp2
    (fun t ht => ⟨(hMFl t ht).1, (hMFl t ht).2.1⟩) hPStay
  rw [hP2] at hQ2; rcases hQ2 with ⟨w2a, rd2a, a2a, _, ap2a, sD2a, _, ac2a⟩
  rw [runBioChan_cons_eq]; generalize hI2 : stepBioChannel base q2.1 i2 = s2
  have ⟨w2, rd2, a2, ap2, _, _, _, ac2⟩ := bc_wrS base q2.1 i2 hi2.1 ph ph hi2.2.2.2 w2a rd2a
    (bc_wrOk0 q2.1 i2 hi2.1.1 hi2.1.2.1 (bc_idle_bv_rv0 a2a).1)
    (hSStay q2.1 i2 (by rw [sD2a]; exact hS1.2) hi2)
  rw [hI2] at w2 rd2 a2 ap2 ac2
  have hS2 : s2.1.cdc.wr.sDom.m_flag_sync_reg_2 = fVal := by
    have h := (bc_sysTick base q2.1 i2 hi2.1).1; rw [hI2] at h; rw [h]
    simp [wrSNext, sD2a, hS1.1]
  rw [runBioChan_append]; generalize hP3 : runBioChan base s2.1 p3 = q3; dsimp only
  have hQ3 := bc_wr_pPad_run base s2.1 p3 ph w2 rd2 (a2 ▸ a2a) (ap2 ▸ ap2a) hp3
    (fun t ht => ⟨(hMFl t ht).1, (hMFl t ht).2.1⟩) hPStay
  rw [hP3] at hQ3; rcases hQ3 with ⟨w3a, rd3a, a3a, _, ap3a, sD3a, _, ac3a⟩
  rw [runBioChan_singleton]; generalize hI3 : stepBioChannel base q3.1 i3 = s3
  have ⟨w3, rd3, a3, ap3, wm3, _, _, ac3⟩ := bc_wrS base q3.1 i3 hi3.1 ph ph' hi3.2.2.2 w3a rd3a
    (bc_wrOk0 q3.1 i3 hi3.1.1 hi3.1.2.1 (bc_idle_bv_rv0 a3a).1)
    (hSAdv q3.1 i3 (by rw [sD3a]; exact hS2) hi3)
  rw [hI3] at w3 rd3 a3 ap3 wm3 ac3
  have hl1 : p1.length = q1.2.length := (hP1 ▸ runBioChan_len base s p1).symm
  have hl2 : p2.length = q2.2.length := (hP2 ▸ runBioChan_len base s1.1 p2).symm
  have hl3 : p3.length = q3.2.length := (hP3 ▸ runBioChan_len base s2.1 p3).symm
  refine ⟨w3, rd3, a3 ▸ a3a, ap3 ▸ ap3a, ⟨q3.1, w3a, wm3⟩, fun io hio => ?_⟩
  rw [zip_append_of_len hl1] at hio; simp only [List.mem_append, List.zip_cons_cons,
    List.mem_cons] at hio
  rcases hio with h1 | rfl | hRest
  · exact ac1a io h1
  · exact ac1
  · rw [zip_append_of_len hl2] at hRest; simp only [List.mem_append, List.zip_cons_cons,
      List.mem_cons] at hRest
    rcases hRest with h2 | rfl | hRest2
    · exact ac2a io h2
    · exact ac2
    · rw [zip_append_of_len hl3] at hRest2
      simp only [List.mem_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at hRest2
      rcases hRest2 with h3 | rfl
      · exact ac3a io h3
      · exact ac3

theorem bc_rd_3p_sync_pad (base : BitVec 24) (s : BioChanState) (tr : List BioChanIn)
    (ph ph' : RdPhase) (fVal : BitVec 1)
    (hW : CdcWrInv 0#2 s.cdc.wr (.idle none)) (hR : CdcRdInv 0#2 s.cdc.rd ph)
    (hA : Axi2AhbIdleInv s.a2a) (hAp : ApbIdle s.apb)
    (hSync0 : s.cdc.rd.mDom.s_flag_sync_reg_1 = ~~~fVal ∧ s.cdc.rd.mDom.s_flag_sync_reg_2 = ~~~fVal)
    (hTr : PaddedPrefix IsIdleSysTick [IsPTick, IsPTick, IsPTick] tr)
    (hAr0 : ∀ (t : BioChanState), CdcRdInv 0#2 t.cdc.rd ph →
      t.cdc.rd.mDom.m_axil_arvalid_reg = 0#1 ∧ t.cdc.rd.sDom.s_flag_reg = fVal ∧
      (rdOut t.cdc.rd).s.r.valid = 0#1)
    (hSysStay : ∀ (t : BioChanState) (i : BioChanIn), CdcRdInv 0#2 t.cdc.rd ph → IsIdleSysTick i →
      nextRdPhase 0#2 t.cdc.rd (cdcRdInOf (bioChanCdcIn t i)) ph = ph)
    (hPStay : ∀ (t : BioChanState) (i : BioChanIn),
      t.cdc.rd.mDom.s_flag_sync_reg_2 = ~~~fVal → IsPTick i →
      nextRdPhase 0#2 t.cdc.rd (cdcRdInOf (bioChanCdcIn t i)) ph = ph)
    (hPAdv : ∀ (t : BioChanState) (i : BioChanIn),
      t.cdc.rd.mDom.s_flag_sync_reg_2 = fVal → IsPTick i →
      nextRdPhase 0#2 t.cdc.rd (cdcRdInOf (bioChanCdcIn t i)) ph = ph') :
    let res := runBioChan base s tr
    CdcWrInv 0#2 res.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 res.1.cdc.rd ph' ∧
    Axi2AhbIdleInv res.1.a2a ∧ res.1.a2a.cmd.read = s.a2a.cmd.read ∧ ApbIdle res.1.apb ∧
    (∃ t : BioChanState, CdcRdInv 0#2 t.cdc.rd ph ∧ res.1.cdc.rd.sDom = t.cdc.rd.sDom) ∧
    (∀ o ∈ res.2, o.s.r.valid = 0#1) ∧ (∀ io ∈ tr.zip res.2, isApbPClkAccess io = false) := by
  rcases paddedPrefix_cons_split hTr with ⟨p1, i1, r1, rfl, hp1, hi1, hTr1⟩
  rcases paddedPrefix_cons_split hTr1 with ⟨p2, i2, r2, rfl, hp2, hi2, hTr2⟩
  rcases paddedPrefix_singleton_split hTr2 with ⟨p3, i3, rfl, hp3, hi3⟩
  have hOkRd : ∀ (st : BioChanState) (hA' : Axi2AhbIdleInv st.a2a) t i,
      CdcRdInv 0#2 t.cdc.rd ph → t.a2a = st.a2a → IsIdleSysTick i →
      RdStepOk 0#2 t.cdc.rd (cdcRdInOf (bioChanCdcIn t i)) := fun st hA' t i _ ha hi =>
    bc_rdOk0 t i hi.1.1 hi.1.2.1 (ha ▸ (bc_idle_bv_rv0 hA').2)
  rw [runBioChan_append]; generalize hP1 : runBioChan base s p1 = q1; dsimp only
  have hQ1 := bc_rd_sysPad_run base s p1 ph hW hR (bc_idle_bv_rv0 hA).1 hp1 (hOkRd s hA)
    hSysStay (fun t ht => (hAr0 t ht).2.2)
  rw [hP1] at hQ1; rcases hQ1 with ⟨w1a, rd1a, a1a, p1a, _, rm1a, _, r1a, ac1a⟩
  rw [runBioChan_cons_eq]; generalize hI1 : stepBioChannel base q1.1 i1 = s1
  have ⟨w1, rd1, a1, ar1, ap1, _, rO1, ac1⟩ := bc_rdP base q1.1 i1 hi1 ph ph w1a rd1a
    (a1a ▸ hA) (p1a ▸ hAp) (hAr0 q1.1 rd1a).1
    (hPStay q1.1 i1 (by rw [rm1a]; exact hSync0.2) hi1)
  rw [hI1] at w1 rd1 a1 ar1 ap1 rO1 ac1
  have hS1 : s1.1.cdc.rd.mDom.s_flag_sync_reg_1 = fVal ∧
      s1.1.cdc.rd.mDom.s_flag_sync_reg_2 = ~~~fVal := by
    have h := (bc_pTick base q1.1 i1 hi1).2.2.2.1; rw [hI1] at h; rw [h]
    simp [rdMNext, (hAr0 q1.1 rd1a).2.1, rm1a, hSync0.1]
  rw [runBioChan_append]; generalize hP2 : runBioChan base s1.1 p2 = q2; dsimp only
  have hQ2 := bc_rd_sysPad_run base s1.1 p2 ph w1 rd1 (bc_idle_bv_rv0 a1).1 hp2 (hOkRd s1.1 a1)
    hSysStay (fun t ht => (hAr0 t ht).2.2)
  rw [hP2] at hQ2; rcases hQ2 with ⟨w2a, rd2a, a2a, p2a, _, rm2a, _, r2a, ac2a⟩
  rw [runBioChan_cons_eq]; generalize hI2 : stepBioChannel base q2.1 i2 = s2
  have ⟨w2, rd2, a2, ar2, ap2, _, rO2, ac2⟩ := bc_rdP base q2.1 i2 hi2 ph ph w2a rd2a
    (a2a ▸ a1) (p2a ▸ ap1) (hAr0 q2.1 rd2a).1
    (hPStay q2.1 i2 (by rw [rm2a]; exact hS1.2) hi2)
  rw [hI2] at w2 rd2 a2 ar2 ap2 rO2 ac2
  have hS2 : s2.1.cdc.rd.mDom.s_flag_sync_reg_2 = fVal := by
    have h := (bc_pTick base q2.1 i2 hi2).2.2.2.1; rw [hI2] at h; rw [h]
    simp [rdMNext, rm2a, hS1.1]
  rw [runBioChan_append]; generalize hP3 : runBioChan base s2.1 p3 = q3; dsimp only
  have hQ3 := bc_rd_sysPad_run base s2.1 p3 ph w2 rd2 (bc_idle_bv_rv0 a2).1 hp3 (hOkRd s2.1 a2)
    hSysStay (fun t ht => (hAr0 t ht).2.2)
  rw [hP3] at hQ3; rcases hQ3 with ⟨w3a, rd3a, a3a, p3a, _, rm3a, _, r3a, ac3a⟩
  rw [runBioChan_singleton]; generalize hI3 : stepBioChannel base q3.1 i3 = s3
  have ⟨w3, rd3, a3, ar3, ap3, sD3, rO3, ac3⟩ := bc_rdP base q3.1 i3 hi3 ph ph' w3a rd3a
    (a3a ▸ a2) (p3a ▸ ap2) (hAr0 q3.1 rd3a).1
    (hPAdv q3.1 i3 (by rw [rm3a]; exact hS2) hi3)
  rw [hI3] at w3 rd3 a3 ar3 ap3 sD3 rO3 ac3
  have hl1 : p1.length = q1.2.length := (hP1 ▸ runBioChan_len base s p1).symm
  have hl2 : p2.length = q2.2.length := (hP2 ▸ runBioChan_len base s1.1 p2).symm
  have hl3 : p3.length = q3.2.length := (hP3 ▸ runBioChan_len base s2.1 p3).symm
  refine ⟨w3, rd3, a3, by rw [ar3, a3a, ar2, a2a, ar1, a1a], ap3, ⟨q3.1, rd3a, sD3⟩,
    fun o ho => ?_, fun io hio => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h1 | rfl | h2 | rfl | h3 | rfl
    · exact r1a o h1
    · rw [rO1]; exact (hAr0 q1.1 rd1a).2.2
    · exact r2a o h2
    · rw [rO2]; exact (hAr0 q2.1 rd2a).2.2
    · exact r3a o h3
    · rw [rO3]; exact (hAr0 q3.1 rd3a).2.2
  · rw [zip_append_of_len hl1] at hio; simp only [List.mem_append, List.zip_cons_cons,
      List.mem_cons] at hio
    rcases hio with h1 | rfl | hRest
    · exact ac1a io h1
    · exact ac1
    · rw [zip_append_of_len hl2] at hRest; simp only [List.mem_append, List.zip_cons_cons,
        List.mem_cons] at hRest
      rcases hRest with h2 | rfl | hRest2
      · exact ac2a io h2
      · exact ac2
      · rw [zip_append_of_len hl3] at hRest2
        simp only [List.mem_append, List.zip_cons_cons, List.zip_nil_right,
          List.mem_cons, List.not_mem_nil, or_false] at hRest2
        rcases hRest2 with h3 | rfl
        · exact ac3a io h3
        · exact ac3

theorem bc_rd_3s_sync_pad (base : BitVec 24) (s : BioChanState) (tr : List BioChanIn)
    (ph ph' : RdPhase) (fVal : BitVec 1)
    (hW : CdcWrInv 0#2 s.cdc.wr (.idle none)) (hR : CdcRdInv 0#2 s.cdc.rd ph)
    (hA : Axi2AhbIdleInv s.a2a) (hAp : ApbIdle s.apb)
    (hSync0 : s.cdc.rd.sDom.m_flag_sync_reg_1 = ~~~fVal ∧ s.cdc.rd.sDom.m_flag_sync_reg_2 = ~~~fVal)
    (hTr : PaddedPrefix IsPTick [IsIdleSysTick, IsIdleSysTick, IsIdleSysTick] tr)
    (hMFl : ∀ (t : BioChanState), CdcRdInv 0#2 t.cdc.rd ph →
      t.cdc.rd.mDom.m_axil_arvalid_reg = 0#1 ∧ t.cdc.rd.mDom.m_flag_reg = fVal)
    (hPStay : ∀ (t : BioChanState) (i : BioChanIn), CdcRdInv 0#2 t.cdc.rd ph → IsPTick i →
      nextRdPhase 0#2 t.cdc.rd (cdcRdInOf (bioChanCdcIn t i)) ph = ph)
    (hSStay : ∀ (t : BioChanState) (i : BioChanIn),
      t.cdc.rd.sDom.m_flag_sync_reg_2 = ~~~fVal → IsIdleSysTick i →
      nextRdPhase 0#2 t.cdc.rd (cdcRdInOf (bioChanCdcIn t i)) ph = ph)
    (hSAdv : ∀ (t : BioChanState) (i : BioChanIn),
      t.cdc.rd.sDom.m_flag_sync_reg_2 = fVal → IsIdleSysTick i →
      nextRdPhase 0#2 t.cdc.rd (cdcRdInOf (bioChanCdcIn t i)) ph = ph') :
    let res := runBioChan base s tr
    CdcWrInv 0#2 res.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 res.1.cdc.rd ph' ∧
    Axi2AhbIdleInv res.1.a2a ∧ ApbIdle res.1.apb ∧
    (∃ t : BioChanState, CdcRdInv 0#2 t.cdc.rd ph ∧ res.1.cdc.rd.mDom = t.cdc.rd.mDom) ∧
    (∀ io ∈ tr.zip res.2, isApbPClkAccess io = false) := by
  rcases paddedPrefix_cons_split hTr with ⟨p1, i1, r1, rfl, hp1, hi1, hTr1⟩
  rcases paddedPrefix_cons_split hTr1 with ⟨p2, i2, r2, rfl, hp2, hi2, hTr2⟩
  rcases paddedPrefix_singleton_split hTr2 with ⟨p3, i3, rfl, hp3, hi3⟩
  rw [runBioChan_append]; generalize hP1 : runBioChan base s p1 = q1; dsimp only
  have hQ1 := bc_rd_pPad_run base s p1 ph hW hR hA hAp hp1 (fun t ht => (hMFl t ht).1) hPStay
  rw [hP1] at hQ1; rcases hQ1 with ⟨w1a, rd1a, a1a, _, ap1a, sD1a, _, ac1a⟩
  rw [runBioChan_cons_eq]; generalize hI1 : stepBioChannel base q1.1 i1 = s1
  have ⟨w1, rd1, a1, ap1, _, _, _, ac1⟩ :=
    bc_rdS base q1.1 i1 hi1.1 ph ph hi1.2.1 hi1.2.2.1 w1a rd1a
    (bc_idle_bv_rv0 a1a).1 (bc_rdOk0 q1.1 i1 hi1.1.1 hi1.1.2.1 (bc_idle_bv_rv0 a1a).2)
    (hSStay q1.1 i1 (by rw [sD1a]; exact hSync0.2) hi1)
  rw [hI1] at w1 rd1 a1 ap1 ac1
  have hS1 : s1.1.cdc.rd.sDom.m_flag_sync_reg_1 = fVal ∧
      s1.1.cdc.rd.sDom.m_flag_sync_reg_2 = ~~~fVal := by
    have h := (bc_sysTick base q1.1 i1 hi1.1).2.2.1; rw [hI1] at h; rw [h]
    simp [rdSNext, (hMFl q1.1 rd1a).2, sD1a, hSync0.1]
  rw [runBioChan_append]; generalize hP2 : runBioChan base s1.1 p2 = q2; dsimp only
  have hQ2 := bc_rd_pPad_run base s1.1 p2 ph w1 rd1 (a1 ▸ a1a) (ap1 ▸ ap1a) hp2
    (fun t ht => (hMFl t ht).1) hPStay
  rw [hP2] at hQ2; rcases hQ2 with ⟨w2a, rd2a, a2a, _, ap2a, sD2a, _, ac2a⟩
  rw [runBioChan_cons_eq]; generalize hI2 : stepBioChannel base q2.1 i2 = s2
  have ⟨w2, rd2, a2, ap2, _, _, _, ac2⟩ :=
    bc_rdS base q2.1 i2 hi2.1 ph ph hi2.2.1 hi2.2.2.1 w2a rd2a
    (bc_idle_bv_rv0 a2a).1 (bc_rdOk0 q2.1 i2 hi2.1.1 hi2.1.2.1 (bc_idle_bv_rv0 a2a).2)
    (hSStay q2.1 i2 (by rw [sD2a]; exact hS1.2) hi2)
  rw [hI2] at w2 rd2 a2 ap2 ac2
  have hS2 : s2.1.cdc.rd.sDom.m_flag_sync_reg_2 = fVal := by
    have h := (bc_sysTick base q2.1 i2 hi2.1).2.2.1; rw [hI2] at h; rw [h]
    simp [rdSNext, sD2a, hS1.1]
  rw [runBioChan_append]; generalize hP3 : runBioChan base s2.1 p3 = q3; dsimp only
  have hQ3 := bc_rd_pPad_run base s2.1 p3 ph w2 rd2 (a2 ▸ a2a) (ap2 ▸ ap2a) hp3
    (fun t ht => (hMFl t ht).1) hPStay
  rw [hP3] at hQ3; rcases hQ3 with ⟨w3a, rd3a, a3a, _, ap3a, sD3a, _, ac3a⟩
  rw [runBioChan_singleton]; generalize hI3 : stepBioChannel base q3.1 i3 = s3
  have ⟨w3, rd3, a3, ap3, _, rm3, _, ac3⟩ :=
    bc_rdS base q3.1 i3 hi3.1 ph ph' hi3.2.1 hi3.2.2.1 w3a rd3a
    (bc_idle_bv_rv0 a3a).1 (bc_rdOk0 q3.1 i3 hi3.1.1 hi3.1.2.1 (bc_idle_bv_rv0 a3a).2)
    (hSAdv q3.1 i3 (by rw [sD3a]; exact hS2) hi3)
  rw [hI3] at w3 rd3 a3 ap3 rm3 ac3
  have hl1 : p1.length = q1.2.length := (hP1 ▸ runBioChan_len base s p1).symm
  have hl2 : p2.length = q2.2.length := (hP2 ▸ runBioChan_len base s1.1 p2).symm
  have hl3 : p3.length = q3.2.length := (hP3 ▸ runBioChan_len base s2.1 p3).symm
  refine ⟨w3, rd3, a3 ▸ a3a, ap3 ▸ ap3a, ⟨q3.1, rd3a, rm3⟩, fun io hio => ?_⟩
  rw [zip_append_of_len hl1] at hio; simp only [List.mem_append, List.zip_cons_cons,
    List.mem_cons] at hio
  rcases hio with h1 | rfl | hRest
  · exact ac1a io h1
  · exact ac1
  · rw [zip_append_of_len hl2] at hRest; simp only [List.mem_append, List.zip_cons_cons,
      List.mem_cons] at hRest
    rcases hRest with h2 | rfl | hRest2
    · exact ac2a io h2
    · exact ac2
    · rw [zip_append_of_len hl3] at hRest2
      simp only [List.mem_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at hRest2
      rcases hRest2 with h3 | rfl
      · exact ac3a io h3
      · exact ac3

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
