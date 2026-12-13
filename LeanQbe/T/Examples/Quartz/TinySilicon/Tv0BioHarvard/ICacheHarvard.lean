/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio-Harvard` Unified `Split 1K` I-Cache / `512 B` D-TCM Controller
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.ICacheHarvard`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
100% Pure-FF (**`68` Pure-FFs**, zero latches, zero padding, zero dead FFs) cache, TCM, and
zero-copy posted-PSRAM-store controller for a single foundry
`RM_IHPSG13_1P_256x32_c2_bm_bist` (`256×32` = `1 KB`) SRAM macro:
- **Direct-mapped `512 B` I-Cache (`4 × 128 B` lines, `4 × 12b` tags) / I-TCM (`icacheMode`)**,
  with `icacheFreeze` pinning + 1-word uncached bypass and `FENCE.I` invalidation.
- **Pure `512 B` D-TCM (R6)** (`SRAM[128..255]`) + 1-word uncached PSRAM read + zero-copy posted
  PSRAM store launching directly into `QspiHarvard`.
- **Mandatory Foundry Pin Invariant (`IhpSram1pPinsOk`):** unconditionally drives `A_DLY = 1#1`,
  all BIST pins `= 0#1`, and `A_MEN = clkEn`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.ICacheHarvard

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel

public section

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`, Zero Padding) -/

-- Unified Split-1K I-Cache / 512B D-TCM Controller input bundle (`163` bits, zero padding).
quartz_struct! ICacheHarvardIn where
  rstN          : BitVec 1
  clkEn         : BitVec 1
  -- Instruction fetch request (registered PC `[20:2]` = 19b word addr in 2 MB XIP space)
  ifReq         : BitVec 1
  ifPcWord      : BitVec 19
  fenceI        : BitVec 1
  -- Data request (512B D-TCM / Uncached Flash or PSRAM Read / Posted PSRAM Store)
  dReq          : BitVec 1
  dIsStore      : BitVec 1
  dIsPsram      : BitVec 1
  dIsFlash      : BitVec 1
  dAddr         : BitVec 24
  dWdata        : BitVec 32
  dWstrb        : BitVec 4
  -- Configuration & kill-switches
  icacheMode    : BitVec 2
  icacheFreeze  : BitVec 1
  rawSpiBusy    : BitVec 1
  -- Unified QSPI burst engine interface (`6`-bit word idx covers 32-word I$ refill)
  qspiReady     : BitVec 1
  qspiWordValid : BitVec 1
  qspiWordIdx   : BitVec 5
  qspiWordData  : BitVec 32
  qspiRespDone  : BitVec 1
  -- SRAM readback data (`RM_IHPSG13_1P_256x32.A_DOUT`)
  sramDout      : BitVec 32

-- Unified Split-1K I-Cache / 512B D-TCM Controller state (`68` Pure-FFs, zero padding; R6).
-- `ccState`: `0 = IDLE`, `1 = REFILL_I`, `2 = PSRAM_RD`.
quartz_struct! ICacheHarvardState where
  ccState   : BitVec 2
  ccLineIdx : BitVec 2
  ccTag     : BitVec 12
  icValid   : BitVec 4
  icTag0    : BitVec 12
  icTag1    : BitVec 12
  icTag2    : BitVec 12
  icTag3    : BitVec 12

-- Unified Split-1K I-Cache / 512B D-TCM Controller output bundle (`183` bits, zero padding).
quartz_struct! ICacheHarvardOut where
  ifHit          : BitVec 1
  dHit           : BitVec 1
  stallReq       : BitVec 1
  postedDrain    : BitVec 1
  -- QSPI burst command outputs
  qspiStart      : BitVec 1
  qspiIsPsram    : BitVec 1
  qspiIsStore    : BitVec 1
  qspiBurstWords : BitVec 5
  qspiXferSize   : BitVec 2
  qspiAddr       : BitVec 24
  -- Complete foundry RM_IHPSG13_1P_256x32 Port-A + DLY + BIST pin bundle (`80` bits)
  sramMen        : BitVec 1
  sramWen        : BitVec 1
  sramRen        : BitVec 1
  sramAddr       : BitVec 8
  sramDin        : BitVec 32
  sramBm         : BitVec 32
  sramDly        : BitVec 1
  sramBistEn     : BitVec 1
  sramBistMen    : BitVec 1
  sramBistWen    : BitVec 1
  sramBistRen    : BitVec 1
  -- Readback passthroughs
  ifWord         : BitVec 32
  dWord          : BitVec 32

end

@[expose] public section

/-! ## 2. Reset State & Helper Combinators -/

def icacheHarvardReset : ICacheHarvardState where
  ccState   := 0#2
  ccLineIdx := 0#2
  ccTag     := 0#12
  icValid   := 0#4
  icTag0    := 0#12
  icTag1    := 0#12
  icTag2    := 0#12
  icTag3    := 0#12

/-- Extract the foundry `IhpSram1pFullPins 8 32` bundle from `ICacheHarvardOut`. -/
def ICacheHarvardOut.toSramFullPins (o : ICacheHarvardOut) : IhpSram1pFullPins 8 32 where
  men     := o.sramMen
  wen     := o.sramWen
  ren     := o.sramRen
  addr    := o.sramAddr
  din     := o.sramDin
  bm      := o.sramBm
  dly     := o.sramDly
  bistEn  := o.sramBistEn
  bistMen := o.sramBistMen
  bistWen := o.sramBistWen
  bistRen := o.sramBistRen

/-! ## 3. Synthesizable Unified `Split 1K` I-Cache / `512 B` D-TCM (`qICacheHarvard`) -/

/-- Synthesizable 100% Pure-FF unified `Split 1K` (`4×128B` I$ / I-TCM + pure `512 B` D-TCM +
uncached PSRAM read + zero-copy posted PSRAM store controller, `68` Pure-FFs, `QFns`). -/
def qICacheHarvard {var fn} :
    QFns var fn (.pair ICacheHarvardState.qtype ICacheHarvardIn.qtype)
      (.pair ICacheHarvardState.qtype ICacheHarvardOut.qtype) :=
  (quartz|
    fn icache_harvard_step (arg) :=
      let (st, inp) := arg
      -- Direct I-Cache tag lookup (`4 x 12b` tags; `ifPcWord = pc[20:2]`:
      -- off=`[4:0]`, idx=`[6:5]`, tag=`[18:7]`)
      let ifIdx := inp.ifPcWord[6:5]
      let ifTag := inp.ifPcWord[18:7]
      let ifWordOff := inp.ifPcWord[4:0]
      let ifLine14 := ifTag ++ ifIdx
      let icSelTag :=
        if ifIdx == 0#2 then st.icTag0
        else if ifIdx == 1#2 then st.icTag1
        else if ifIdx == 2#2 then st.icTag2
        else st.icTag3
      let icSelVal := (st.icValid >>> (0#2 ++ ifIdx))[0]
      let icTcmMode := inp.icacheMode != 0#2
      let ifHit := icTcmMode || (icSelVal && (icSelTag == ifTag))
      let ifMiss := inp.ifReq && (!ifHit)
      -- Pure 512B D-TCM + Uncached Flash/PSRAM Read + Zero-Copy Posted PSRAM Store
      let dIsExt := inp.dIsPsram || inp.dIsFlash
      let dLocalHit := !dIsExt
      let dPsramStReq := inp.dReq && inp.dIsPsram && inp.dIsStore
      let dNeedDrain := inp.dReq && dIsExt && (!inp.dIsStore) && (!inp.qspiReady)
      let dMiss := inp.dReq && dIsExt && (!inp.dIsStore)
      -- Unified FSM states: 0=IDLE, 1=REFILL_I, 2=PSRAM_RD
      let isIdle    := st.ccState == 0#2
      let isRefillI := st.ccState == 1#2
      let isRefillD := st.ccState == 2#2
      let startDemandI :=
        isIdle && inp.qspiReady && ifMiss && (!inp.fenceI) && (!inp.rawSpiBusy) && (!dNeedDrain)
      let startDemandD :=
        isIdle && inp.qspiReady && (!ifMiss) && dMiss && (!inp.fenceI) && (!inp.rawSpiBusy) &&
        (!dNeedDrain)
      let startPosted  := isIdle && inp.qspiReady && (!ifMiss) && dPsramStReq && (!inp.rawSpiBusy)
      -- Refill completion guards (strictly NEVER validate on freeze or FENCE.I!)
      let icRefillDone := isRefillI && inp.qspiRespDone && (!inp.fenceI)
      let icCommitLine := icRefillDone && (!inp.icacheFreeze)
      -- Unified single-port SRAM Port-A arbiter (`A_MEN = clkEn`, `A_DLY = 1`, BIST = 0)
      let icBypass := inp.icacheFreeze
      let refillSramWr := isRefillI && (!icBypass) && inp.qspiWordValid && (!inp.fenceI)
      let dSramAcc := inp.dReq && dLocalHit && (!refillSramWr)
      let dSramWr := dSramAcc && inp.dIsStore
      let dSramRd := dSramAcc && (!inp.dIsStore)
      let ifSramRd := inp.ifReq && ifHit && (!refillSramWr) && (!dSramAcc)
      let sramWen := inp.rstN && (refillSramWr || dSramWr)
      let sramRen := inp.rstN && (dSramRd || ifSramRd)
      -- FastAddr split SRAM word-address path (`1b` bank + `2b` line + `5b` word = `8b`):
      -- Uses fast registered-FSM `inp.ifReq` (mutually exclusive with `dReq` in `SocHarvard`)
      -- so `sramAddr` completely bypasses `isDtcm` (23b MSB cmp) & `dSramWr||dSramRd`!
      let sramAddrBank :=
        if refillSramWr then 0#1
        else if inp.ifReq then (inp.icacheMode[1] && inp.ifPcWord[7])
        else 1#1
      let sramAddrLine :=
        if refillSramWr then st.ccLineIdx
        else if inp.ifReq then ifIdx
        else inp.dAddr[8:7]
      let sramAddrWord :=
        if refillSramWr then inp.qspiWordIdx
        else if inp.ifReq then ifWordOff
        else inp.dAddr[6:2]
      let sramAddr := (sramAddrBank ++ sramAddrLine) ++ sramAddrWord
      let sramDin := if refillSramWr then inp.qspiWordData else inp.dWdata
      -- Direct byte-lane bit-mask (`refillSramWr || dWstrb[i]`, avoiding 32b post-mux)
      let bmByte0 := if refillSramWr || inp.dWstrb[0] then 0xFF#8 else 0x00#8
      let bmByte1 := if refillSramWr || inp.dWstrb[1] then 0xFF#8 else 0x00#8
      let bmByte2 := if refillSramWr || inp.dWstrb[2] then 0xFF#8 else 0x00#8
      let bmByte3 := if refillSramWr || inp.dWstrb[3] then 0xFF#8 else 0x00#8
      let sramBm  := ((bmByte3 ++ bmByte2) ++ bmByte1) ++ bmByte0
      -- I-Cache tag & valid bit updates (strictly pinned when frozen, cleared on reset/FENCE.I)
      let icMaskBit := (1#4 <<< (0#2 ++ st.ccLineIdx))
      let icValidN :=
        if !inp.rstN then 0#4
        else if inp.fenceI then 0#4
        else if icCommitLine then (st.icValid ||| icMaskBit)
        else st.icValid
      let icTag0N :=
        if !inp.rstN then 0#12
        else if icCommitLine && (st.ccLineIdx == 0#2) then st.ccTag
        else st.icTag0
      let icTag1N :=
        if !inp.rstN then 0#12
        else if icCommitLine && (st.ccLineIdx == 1#2) then st.ccTag
        else st.icTag1
      let icTag2N :=
        if !inp.rstN then 0#12
        else if icCommitLine && (st.ccLineIdx == 2#2) then st.ccTag
        else st.icTag2
      let icTag3N :=
        if !inp.rstN then 0#12
        else if icCommitLine && (st.ccLineIdx == 3#2) then st.ccTag
        else st.icTag3
      -- Next FSM state
      let ccStateN :=
        if !inp.rstN then 0#2
        else if isIdle then
          if startDemandI then 1#2
          else if startDemandD then 2#2
          else 0#2
        else if isRefillI then
          if inp.qspiRespDone then 0#2 else 1#2
        else if isRefillD then
          if inp.qspiRespDone then 0#2 else 2#2
        else 0#2
      let ccLineIdxN :=
        if !inp.rstN then 0#2
        else if startDemandI then ifIdx
        else st.ccLineIdx
      let ccTagN :=
        if !inp.rstN then 0#12
        else if startDemandI then ifTag
        else st.ccTag
      -- Zero-copy posted PSRAM store & 1-word uncached Flash/PSRAM read (T4: Flash strictly RO!)
      let postedStall := dPsramStReq && (!startPosted)
      let qspiStart := inp.rstN && (startDemandI || startDemandD || startPosted)
      let qspiIsPsram := (startDemandD && (!inp.dIsFlash)) || startPosted
      let qspiIsStore := startPosted
      let qspiBurstWords :=
        if startDemandI then (if icBypass then 0#5 else 31#5)
        else 0#5
      let dStXferSize :=
        if inp.dWstrb == 0xF#4 then 2#2
        else if (inp.dWstrb == 0x3#4) || (inp.dWstrb == 0xC#4) then 1#2
        else 0#2
      let qspiXferSize := if startPosted then dStXferSize else 2#2
      let qspiAddr :=
        if startDemandI then
          (if icBypass then ((0#3 ++ inp.ifPcWord) ++ 0#2) else ((0#3 ++ ifLine14) ++ 0#7))
        else if startDemandD then (inp.dAddr[23:2] ++ 0#2)
        else inp.dAddr
      let ifUncachedDone := isRefillI && icBypass && inp.qspiRespDone && (!inp.fenceI)
      let dUncachedDone := isRefillD && inp.qspiRespDone && (!inp.fenceI)
      let stallReq :=
        inp.rstN && ((ifMiss && (!ifUncachedDone)) || (dMiss && (!dUncachedDone)) || dNeedDrain ||
                     postedStall || (isRefillI && (!ifUncachedDone)) ||
                     (isRefillD && (!dUncachedDone)))
      let nxt : ICacheHarvardState.qtype :=
        { ccState := ccStateN, ccLineIdx := ccLineIdxN, ccTag := ccTagN
        , icValid := icValidN, icTag0 := icTag0N, icTag1 := icTag1N, icTag2 := icTag2N
        , icTag3 := icTag3N }
      let out : ICacheHarvardOut.qtype :=
        { ifHit := ifHit || ifUncachedDone, dHit := dLocalHit || dUncachedDone
        , stallReq := stallReq, postedDrain := dNeedDrain
        , qspiStart := qspiStart, qspiIsPsram := qspiIsPsram, qspiIsStore := qspiIsStore
        , qspiBurstWords := qspiBurstWords, qspiXferSize := qspiXferSize, qspiAddr := qspiAddr
        , sramMen := inp.clkEn, sramWen := sramWen, sramRen := sramRen
        , sramAddr := sramAddr, sramDin := sramDin, sramBm := sramBm
        , sramDly := 1#1, sramBistEn := 0#1, sramBistMen := 0#1
        , sramBistWen := 0#1, sramBistRen := 0#1
        , ifWord := if ifUncachedDone then inp.qspiWordData else inp.sramDout
        , dWord := if dUncachedDone then inp.qspiWordData else inp.sramDout }
      (nxt, out))

/-- Concrete single-cycle transition wrapper for `qICacheHarvard`. -/
def icacheHarvardStep (st : ICacheHarvardState) (inp : ICacheHarvardIn) :
    ICacheHarvardState × ICacheHarvardOut :=
  let r := (qICacheHarvard (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (ICacheHarvardState.ofQ r.1, ICacheHarvardOut.ofQ r.2)

end

public section

/-! ## 4. Machine-Checked Foundry Pin, Coherence, & Freeze Proofs (`<= std3`) -/

theorem icacheHarvard_sizes :
    ICacheHarvardIn.qtype.size = 163 ∧ ICacheHarvardIn.qtype.hasNoPadding = true ∧
    ICacheHarvardState.qtype.size = 68 ∧ ICacheHarvardState.qtype.hasNoPadding = true ∧
    ICacheHarvardOut.qtype.size = 182 ∧ ICacheHarvardOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 2048 in
theorem qICacheHarvard_wf :
    QFns.Wf (fun var fn => qICacheHarvard (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

private theorem bv1_zero_and (x : BitVec 1) : (0#1 &&& x) = 0#1 := by revert x; decide
private theorem bv1_and_zero (x : BitVec 1) : (x &&& 0#1) = 0#1 := by revert x; decide

private theorem bv8_fastAddr_dSram (a : BitVec 24) :
    (((1#1 ++ a.extractLsb' 7 2).cast (Nat.add_comm 1 2) ++ a.extractLsb' 2 5).cast
      (Nat.add_comm 3 5)) =
    (1#1 ++ a.extractLsb' 2 7).cast (Nat.add_comm 1 7) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp (config := { ground := true }) only [BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', Bool.true_and, ↓reduceIte]
  | _ + 8, hi => omega

private theorem bv8_fastAddr_ifSram (m1 : BitVec 1) (pc : BitVec 19) :
    ((((m1 &&& pc.extractLsb' 7 1) ++ pc.extractLsb' 5 2).cast (Nat.add_comm 1 2) ++
      pc.extractLsb' 0 5).cast (Nat.add_comm 3 5)) =
    (if (m1 != 0#1) = true then pc.extractLsb' 0 8
     else (((0#1 ++ pc.extractLsb' 5 2).cast (Nat.add_comm 1 2) ++
       pc.extractLsb' 0 5).cast (Nat.add_comm 3 5))) := by
  have hm : m1 = 0#1 ∨ m1 = 1#1 := by revert m1; decide
  rcases hm with rfl | rfl
  · simp
  · simp only [show (1#1 != 0#1) = true from rfl, ↓reduceIte]
    have h1 : (1#1 &&& pc.extractLsb' 7 1) = pc.extractLsb' 7 1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      match i, hi with | 0, _ => simp | _ + 1, hi => omega
    rw [h1]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp (config := { ground := true }) only [BitVec.getLsbD_cast, BitVec.getLsbD_append,
        BitVec.getLsbD_extractLsb', Bool.true_and, ↓reduceIte]
    | _ + 8, hi => omega

/-- **Mandatory Foundry SRAM Pin Contract (`IhpSram1pPinsOk`, `<= std3`):**
On EVERY clock cycle and across ALL states/inputs, `qICacheHarvard` unconditionally drives
`A_DLY = 1#1` and disables all BIST pins (`A_BIST_EN/MEN/WEN/REN = 0#1`), plus `A_MEN = clkEn`. -/
theorem icacheHarvard_sram_pins_ok (st : ICacheHarvardState) (inp : ICacheHarvardIn) :
    let (_, out) := icacheHarvardStep st inp
    IhpSram1pPinsOk out.toSramFullPins ∧ out.sramMen = inp.clkEn := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- **Reset Safety (`<= std3`):** active-low `rstN = 0#1` clears `icValid` and `ccState`,
and suppresses all SRAM writes/reads and QSPI starts. -/
theorem icacheHarvard_rst_clears_valid (st : ICacheHarvardState) (inp : ICacheHarvardIn)
    (hRst : inp.rstN = 0#1) :
    let (nxt, out) := icacheHarvardStep st inp
    nxt.icValid = 0#4 ∧ nxt.ccState = 0#2 ∧
    out.sramWen = 0#1 ∧ out.sramRen = 0#1 ∧ out.qspiStart = 0#1 := by
  rcases st with ⟨cs, cli, ct, iv, it0, it1, it2, it3⟩
  rcases inp with
    ⟨rn, ce, ifr, ifp, fi, dr, ds, dp, dfl, da, dw, dws, icm, icf, rsb, qr, qwv, qwi, qwd, qrd, sd⟩
  dsimp only at hRst ⊢; subst hRst
  dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
    ICacheHarvardState.ofQ, ICacheHarvardOut.ofQ, ICacheHarvardState.qtype, ICacheHarvardOut.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp (config := { ground := true }) only [bv1_zero_and, ↓reduceIte]
  repeat' constructor
  all_goals first | rfl | trivial

/-- **`FENCE.I` Coherence Invalidation (`<= std3`):** `fenceI = 1#1` clears all 4 I-Cache valid
bits. -/
theorem icacheHarvard_fenceI_invalidates_ic (st : ICacheHarvardState) (inp : ICacheHarvardIn)
    (hRst : inp.rstN = 1#1) (hFi : inp.fenceI = 1#1) :
    let (nxt, _) := icacheHarvardStep st inp
    nxt.icValid = 0#4 := by
  rcases st with ⟨cs, cli, ct, iv, it0, it1, it2, it3⟩
  rcases inp with
    ⟨rn, ce, ifr, ifp, fi, dr, ds, dp, dfl, da, dw, dws, icm, icf, rsb, qr, qwv, qwi, qwd, qrd, sd⟩
  dsimp only at hRst hFi ⊢; subst hRst; subst hFi
  dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
    ICacheHarvardState.ofQ, ICacheHarvardState.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp (config := { ground := true }) only [↓reduceIte]

/-- **I-Cache Freeze Pinning (`<= std3`):** when `rstN = 1`, `fenceI = 0`, and `icacheFreeze = 1`,
`icValid` and all 4 `icTag0..3` entries are unconditionally preserved (zero eviction!). -/
theorem icacheHarvard_icacheFreeze_preserves_tags (st : ICacheHarvardState) (inp : ICacheHarvardIn)
    (hRst : inp.rstN = 1#1) (hNoFi : inp.fenceI = 0#1) (hFrz : inp.icacheFreeze = 1#1) :
    let (nxt, _) := icacheHarvardStep st inp
    nxt.icValid = st.icValid ∧
    nxt.icTag0 = st.icTag0 ∧ nxt.icTag1 = st.icTag1 ∧
    nxt.icTag2 = st.icTag2 ∧ nxt.icTag3 = st.icTag3 := by
  rcases st with ⟨cs, cli, ct, iv, it0, it1, it2, it3⟩
  rcases inp with
    ⟨rn, ce, ifr, ifp, fi, dr, ds, dp, dfl, da, dw, dws, icm, icf, rsb, qr, qwv, qwi, qwd, qrd, sd⟩
  dsimp only at hRst hNoFi hFrz ⊢; subst hRst; subst hNoFi; subst hFrz
  dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
    ICacheHarvardState.ofQ, ICacheHarvardState.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero, ↓reduceIte]
  repeat' constructor
  all_goals first | rfl | trivial

/-- **FastAddr Exact SRAM Address Equivalence (`<= std3`):** across all states/inputs where
`refillSramWr = 0`, the split `1b + 2b + 5b` `sramAddr` path reproduces the exact D-TCM address
`1#1 ++ dAddr[8:2]` whenever `ifReq = 0`, and the exact I-Cache/I-TCM address whenever
`ifReq = 1` — completely bypassing `isDtcm` (23b MSB comparator) & `dSramWr||dSramRd`! -/
theorem icacheHarvard_fastAddr_exact (st : ICacheHarvardState) (inp : ICacheHarvardIn)
    (hNoRefill : (BitVec.ofBool (st.ccState == 1#2) &&&
      (BitVec.ofBool (inp.icacheFreeze == 0#1) &&&
      (inp.qspiWordValid &&& BitVec.ofBool (inp.fenceI == 0#1)))) = 0#1) :
    let (_, out) := icacheHarvardStep st inp
    (inp.ifReq = 0#1 → out.sramAddr = (1#1 ++ inp.dAddr.extractLsb' 2 7).cast (Nat.add_comm 1 7)) ∧
    (inp.ifReq = 1#1 →
      out.sramAddr =
        if (inp.icacheMode.extractLsb' 1 1 != 0#1) = true then inp.ifPcWord.extractLsb' 0 8
        else (((0#1 ++ inp.ifPcWord.extractLsb' 5 2).cast (Nat.add_comm 1 2) ++
          inp.ifPcWord.extractLsb' 0 5).cast (Nat.add_comm 3 5))) := by
  rcases st with ⟨cs, cli, ct, iv, it0, it1, it2, it3⟩
  rcases inp with
    ⟨rn, ce, ifr, ifp, fi, dr, ds, dp, dfl, da, dw, dws, icm, icf, rsb, qr, qwv, qwi, qwd, qrd, sd⟩
  dsimp only at hNoRefill ⊢
  refine ⟨fun hIf => ?_, fun hIf => ?_⟩
  · subst hIf
    change ((((if (BitVec.ofBool (cs == 1#2) &&& (BitVec.ofBool (icf == 0#1) &&&
        (qwv &&& BitVec.ofBool (fi == 0#1))) != 0#1) = true then 0#1
        else if ((0#1 : BitVec 1) != 0#1) = true then _ else 1#1) ++
      (if (BitVec.ofBool (cs == 1#2) &&& (BitVec.ofBool (icf == 0#1) &&&
        (qwv &&& BitVec.ofBool (fi == 0#1))) != 0#1) = true then cli
        else if ((0#1 : BitVec 1) != 0#1) = true then _ else da.extractLsb' 7 2)).cast
          (Nat.add_comm 1 2) ++
      (if (BitVec.ofBool (cs == 1#2) &&& (BitVec.ofBool (icf == 0#1) &&&
        (qwv &&& BitVec.ofBool (fi == 0#1))) != 0#1) = true then qwi
        else if ((0#1 : BitVec 1) != 0#1) = true then _ else da.extractLsb' 2 5)).cast
          (Nat.add_comm 3 5)) = _
    rw [hNoRefill]
    exact bv8_fastAddr_dSram da
  · subst hIf
    change ((((if (BitVec.ofBool (cs == 1#2) &&& (BitVec.ofBool (icf == 0#1) &&&
        (qwv &&& BitVec.ofBool (fi == 0#1))) != 0#1) = true then 0#1
        else if ((1#1 : BitVec 1) != 0#1) = true then
          (icm.extractLsb' 1 1 &&& ifp.extractLsb' 7 1) else 1#1) ++
      (if (BitVec.ofBool (cs == 1#2) &&& (BitVec.ofBool (icf == 0#1) &&&
        (qwv &&& BitVec.ofBool (fi == 0#1))) != 0#1) = true then cli
        else if ((1#1 : BitVec 1) != 0#1) = true then ifp.extractLsb' 5 2
        else da.extractLsb' 7 2)).cast (Nat.add_comm 1 2) ++
      (if (BitVec.ofBool (cs == 1#2) &&& (BitVec.ofBool (icf == 0#1) &&&
        (qwv &&& BitVec.ofBool (fi == 0#1))) != 0#1) = true then qwi
        else if ((1#1 : BitVec 1) != 0#1) = true then ifp.extractLsb' 0 5
        else da.extractLsb' 2 5)).cast (Nat.add_comm 3 5)) = _
    rw [hNoRefill]
    exact bv8_fastAddr_ifSram (icm.extractLsb' 1 1) ifp

#assert_std3 icacheHarvard_sizes
#assert_std3 qICacheHarvard_wf
#assert_std3 icacheHarvard_sram_pins_ok
#assert_std3 icacheHarvard_rst_clears_valid
#assert_std3 icacheHarvard_fenceI_invalidates_ic
#assert_std3 icacheHarvard_icacheFreeze_preserves_tags
#assert_std3 icacheHarvard_fastAddr_exact

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.ICacheHarvard
