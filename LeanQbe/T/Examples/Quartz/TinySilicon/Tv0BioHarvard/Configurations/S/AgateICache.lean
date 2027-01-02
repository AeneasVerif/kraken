/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateTypes
meta import LeanQbe.T.Examples.Quartz.Agate.DslElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Variant A4 (`S`) Split-1K I-Cache & `512 B` D-TCM Controller (`AgateICache`)

`80`-FF arbiter for the `256×32` SRAM macro (`RM_IHPSG13_1P_256x32`):
- **Word-0 Non-Aborting Early-Restart (`QSPI_CFG[13]` `earlyRestartEn`, reset `0`):** deletes
  `fillLo[4:0]` (`-5` FFs vs Patch 09), always fills full 32-word `[0..31]` lines from word `0`,
  commits `icValid` unconditionally on every completed refill, and NEVER aborts `REFILL_I` on
  `ifMiss`, `dExtReq`, `rawSpiBusy`, or `abortPref`.
- **Declarative Tag Lookups:** evaluates `ifTagHit`, `nextTagHit`, and `nextIfHit` directly via
  `aTagHit` with zero `luIdx`/`luTag` port-mux leaks.
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
open LeanQbe.T.Examples.Quartz.Agate LeanQbe.T.Examples.Quartz

public section
quartz_enum! (width := 2) IcFsm where
  | idle := 0 | refillI := 1 | refillD := 2 | prefI := 3
quartz_struct! AgateICacheIn where
  (rstN clkEn ifReq ifSpec fenceI dReq dIsStore dIsPsram dIsFlash : BitVec 1)
  (abortPref earlyRestartEn rawSpiBusy qspiReady qspiStreamHold qspiStreamHit : BitVec 1)
  (qspiWordValid qspiRespDone qRawEn : BitVec 1)
  (cacheCfg : BitVec 4) (ifPcWord : BitVec 19) (dAddr : BitVec 24) (dXferSize : BitVec 2)
  (dWdata qspiWordData : BitVec 32) (dWstrb : BitVec 4) (qspiWordIdx : BitVec 5)
quartz_struct! AgateICacheState where
  (ccState : IcFsm) (ccLineIdx : BitVec 2) (ccTag : BitVec 12) (prefPend prefAbortQ : BitVec 1)
  (icValid : BitVec 4) (icTag0 icTag1 icTag2 icTag3 : BitVec 12)
  (fillHi : BitVec 6) (earlyActive : BitVec 1) (lastPrefIdx : BitVec 2) (lastPrefValid : BitVec 1)
quartz_struct! AgateICacheOut where
  (ifHit qspiStart qspiAbort qspiIsPsram qspiIsStore qspiBurst32 : BitVec 1)
  (sramMen sramWen sramRen : BitVec 1) (qspiXferSize : BitVec 2) (qspiAddr : BitVec 24)
  (sramAddr : BitVec 8) (sramDin sramBm : BitVec 32)
end

@[expose] public section
@[reducible] def aTagHit (st : AExpr (.base AgateICacheState.qtype)) (idx : AB 2) (tag : AB 12) :
    ABool :=
  (agate| (($st).icValid >>> $idx)[0] &&
          ($aMux4($idx, ($st).icTag0, ($st).icTag1, ($st).icTag2, ($st).icTag3) == $tag))

/-- Variant A4 (`S`, `80` FFs) I-Cache / D-TCM controller with `QSPI_CFG[13]` early-restart. -/
def aICache : ASeqFns AgateICacheState.qtype AgateICacheIn.qtype AgateICacheOut.qtype :=
  (agate|
    fn simple_icache_a4_step (arg) :=
      let (st, inp) := arg
      -- 1. `CACHE_CFG` (`[1:0]=mode`, `[2]=bypass`, `[3]=prefDis`) & direct-mapped tag lookup
      let icMode := inp.cacheCfg[1:0]; let icBypass := inp.cacheCfg[2]; let isNormal := icMode == 0
      let ifIdx := inp.ifPcWord[6:5]; let ifTag := inp.ifPcWord[18:7]
      let ifWordOff := inp.ifPcWord[4:0]; let ifLine14 := ifTag ++ ifIdx
      let curLine14 := st.ccTag ++ st.ccLineIdx; let nextLine14 := curLine14 + 1
      let nextIf14 := ifLine14 + 1
      let isIdle := st.ccState == IcFsm.idle; let isRefillI := st.ccState == IcFsm.refillI
      let isPrefI := st.ccState == IcFsm.prefI
      let useNextLu := isRefillI && (!st.prefAbortQ) && inp.qspiRespDone && (!icBypass)
      let ifTagHit   := $aTagHit(st, ifIdx, ifTag)
      let nextTagHit := $aTagHit(st, nextLine14[1:0], nextLine14[13:2])
      let prefMatch  := (ifIdx == st.ccLineIdx) && (ifTag == st.ccTag)
      let partHit    := inp.earlyRestartEn && isNormal && st.earlyActive && (!st.prefAbortQ) &&
                        prefMatch && (ifWordOff.toNat < st.fillHi.toNat)
      let ifWordHit  := (ifTagHit && (!useNextLu)) || partHit
      let ifHit := (!isNormal) || ifWordHit; let ifMiss := inp.ifReq && (!inp.ifSpec) && (!ifHit)
      let dIsExt := inp.dIsPsram || inp.dIsFlash; let dExtReq := inp.dReq && dIsExt
      -- 2. Prefetch, non-aborting early-restart, & QSPI launch arbitration
      let idleOk := isIdle && (!st.prefAbortQ)
      let prefAllowed := isNormal && (!icBypass) && (!inp.cacheCfg[3]) && (!inp.qRawEn)
      let prefStop := inp.fenceI || inp.rawSpiBusy || inp.abortPref || dExtReq || (!prefAllowed)
      let ifHitVictim := inp.ifReq && ifHit && (ifIdx == st.ccLineIdx)
      let prefWait := st.prefPend && (!prefStop) && (!ifHitVictim)
      let hitLastPref := idleOk && st.lastPrefValid && inp.ifReq && (!inp.ifSpec) &&
                         ifWordHit && (ifIdx == st.lastPrefIdx)
      let schedPrefHit := hitLastPref && (!prefStop) && (!st.prefPend) &&
                          (!$aTagHit(st, nextIf14[1:0], nextIf14[13:2]))
      let prefPromote := isPrefI && (!st.prefAbortQ) && ifMiss && prefMatch &&
                         (!inp.fenceI) && (!icBypass) && isNormal
      let prefAbortNow := isPrefI && (!st.prefAbortQ) && (inp.fenceI || ((!inp.qspiRespDone) &&
        (prefStop || (ifMiss && (!prefMatch)) || ifHitVictim) && (!prefPromote)))
      let earlyAbortNow := isRefillI && st.earlyActive && (!st.prefAbortQ) &&
        (inp.fenceI || ((!inp.qspiRespDone) && (icBypass || (!isNormal))))
      let canLaunch := idleOk && inp.qspiReady && (!inp.fenceI) && (!inp.rawSpiBusy)
      let startDemI := canLaunch && ifMiss; let dMiss := dExtReq && (!inp.dIsStore)
      let startStrD := idleOk && inp.qspiStreamHold && inp.qspiStreamHit &&
        (!inp.fenceI) && (!inp.rawSpiBusy) && (!inp.abortPref) && (!ifMiss) && dMiss
      let startDemD := (canLaunch && dMiss) || startStrD
      let startPosted := canLaunch && inp.dReq && inp.dIsPsram && inp.dIsStore
      let startPrefI := canLaunch && prefWait && (!ifMiss)
      let streamDrain := idleOk && inp.qspiStreamHold && (!startStrD) &&
        (inp.fenceI || inp.rawSpiBusy || inp.abortPref || ifMiss || dExtReq || prefWait)
      let schedulePref := (useNextLu && (!st.prefAbortQ) && (!prefStop) && (!nextTagHit)) ||
                          schedPrefHit
      -- 3. SRAM Port-A arbiter & tag / FSM updates
      let refillWr := (isRefillI || (isPrefI && isNormal)) && (!st.prefAbortQ) &&
                      (!icBypass) && inp.qspiWordValid && (!inp.fenceI)
      let dSramAcc := inp.dReq && (!dIsExt) && (!refillWr)
      let launchNormI := startDemI && (!icBypass) && isNormal
      let icCommit := (isRefillI || isPrefI) && (!st.prefAbortQ) &&
                      inp.qspiRespDone && (!inp.fenceI) && (!icBypass) && isNormal
      let ccMask := $aOneHot4(st.ccLineIdx)
      let ccStateN := match st.ccState with
        | IcFsm.idle => if startDemI then IcFsm.refillI else if startDemD then IcFsm.refillD
                        else if startPrefI then IcFsm.prefI else IcFsm.idle
        | IcFsm.refillI => if st.prefAbortQ || ((!earlyAbortNow) && inp.qspiRespDone)
                           then IcFsm.idle else IcFsm.refillI
        | IcFsm.refillD => if inp.qspiRespDone then IcFsm.idle else IcFsm.refillD
        | _ => if st.prefAbortQ || ((!prefAbortNow) && inp.qspiRespDone) then IcFsm.idle
               else if prefPromote then IcFsm.refillI else IcFsm.prefI
      let (ccIdxN, ccTagN) := if schedPrefHit then (nextIf14[1:0], nextIf14[13:2])
                              else if startDemI then (ifIdx, ifTag)
                              else if schedulePref then (nextLine14[1:0], nextLine14[13:2])
                              else (st.ccLineIdx, st.ccTag)
      let stNext :=
        if !inp.rstN then default
        else { st with
               ccState := ccStateN, ccLineIdx := ccIdxN, ccTag := ccTagN
             , prefPend := if schedulePref then true
                           else if prefStop || ifMiss || ifHitVictim || startPrefI || st.prefAbortQ
                             then false else st.prefPend
             , prefAbortQ := prefAbortNow || earlyAbortNow
             , icValid := if inp.fenceI then 0 else if icCommit then st.icValid ||| ccMask
                          else if (!icBypass) && (refillWr || prefPromote)
                            then st.icValid &&& ~~~ccMask
                          else if launchNormI then st.icValid &&& ~~~($aOneHot4(ifIdx))
                          else st.icValid
             , icTag0 := if icCommit && (st.ccLineIdx == 0) then st.ccTag else st.icTag0
             , icTag1 := if icCommit && (st.ccLineIdx == 1) then st.ccTag else st.icTag1
             , icTag2 := if icCommit && (st.ccLineIdx == 2) then st.ccTag else st.icTag2
             , icTag3 := if icCommit && (st.ccLineIdx == 3) then st.ccTag else st.icTag3
             , fillHi := if inp.fenceI || launchNormI || startPrefI then 0
                         else if refillWr then wrap(st.fillHi.toNat + 1) else st.fillHi
             , earlyActive := if inp.fenceI then false else match st.ccState with
                 | IcFsm.idle    => if launchNormI then inp.earlyRestartEn else false
                 | IcFsm.refillI => if st.prefAbortQ || earlyAbortNow || inp.qspiRespDone
                                    then false else st.earlyActive
                 | IcFsm.prefI   => if (!st.prefAbortQ) && (!prefAbortNow) &&
                                       (!inp.qspiRespDone) && prefPromote
                                    then inp.earlyRestartEn else false
                 | _             => false
             , lastPrefIdx := if startPrefI then st.ccLineIdx else st.lastPrefIdx
             , lastPrefValid := if inp.fenceI || (!prefAllowed) || startDemI || prefAbortNow ||
                                   prefPromote || hitLastPref then false
                                else if startPrefI then true else st.lastPrefValid }
      (stNext,
        { ifHit := ifHit || (isRefillI && icBypass && inp.qspiRespDone && (!inp.fenceI))
        , qspiStart := inp.rstN && (startDemI || startPrefI || startDemD || startPosted)
        , qspiAbort := inp.rstN && (st.prefAbortQ || streamDrain)
        , qspiIsPsram := (startDemD && (!inp.dIsFlash)) || startPosted, qspiIsStore := startPosted
        , qspiBurst32 := (startDemI && (!icBypass)) || startPrefI
        , qspiXferSize := if startPosted then
                            match inp.dWstrb with | 0xF => 2#2 | 0x3 | 0xC => 1 | _ => 0
                          else if startDemD then inp.dXferSize else 2
        , qspiAddr := if startDemI || startPrefI then
                        0#3 ++ (if startPrefI then curLine14 else ifLine14) ++
                        (if startDemI && icBypass then ifWordOff else 0#5) ++ 0#2
                      else inp.dAddr
        , sramMen := inp.clkEn, sramWen := inp.rstN && (refillWr || (dSramAcc && inp.dIsStore))
        , sramRen := inp.rstN && ((dSramAcc && (!inp.dIsStore)) ||
                       (inp.ifReq && ifHit && (!refillWr) && (!dSramAcc) && (!inp.fenceI) &&
                        (!(isRefillI && icBypass))))
        , sramAddr := if refillWr then 0#1 ++ st.ccLineIdx ++ inp.qspiWordIdx
                      else if inp.ifReq then (icMode[1] && inp.ifPcWord[7]) ++ ifIdx ++ ifWordOff
                      else 1#1 ++ inp.dAddr[8:2]
        , sramDin := if refillWr then inp.qspiWordData else inp.dWdata
        , sramBm := $aExpandMask4(if refillWr then 0xF#4 else inp.dWstrb) }))
end

agate_lower qAgateICache := aICache

public section
theorem agateICache_sizes :
    AgateICacheState.qtype.size = 80 ∧ AgateICacheState.qtype.hasNoPadding = true := ⟨rfl, rfl⟩
#assert_std3 agateICache_sizes
end
end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
