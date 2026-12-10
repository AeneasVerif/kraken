/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts.Codec
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc

/-!
# Modular `W2AG` v1 Word-Level Certificates for `CramAxiSoc` (`0..18`)

Pure `<= std3` modular flattening (`0` child inlining!) of all `19` modules in `qCramAxiSoc`:
- `0..12`: `csrBridgeFn`, `irqBankStepFn`, `irqClusterFn` (calling `irqBankStepFn` 20× via
  `.call 1`), `mailboxSubsysFn`, `ticktimerSusresStepFn`, `qCramsocTimer`, `qD11cTime`,
  `qCoreUser`, `qIdleSleep`, `qResetStatus`, `qDebugResetSync`, `qCsrWtest`, `qCsrSubsys`.
- `13..18`: `qAxiCrossbar`, `qCrossbarAsyncRst`, `qAxiAxilAdapter`, `qFdreCosim`,
  `qRam1024x32Unmasked`, `qCramAxiSoc`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace QuartzWordCerts.Soc

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc

@[expose] public section

/-! ## 1. `19` Modular `ModWordFn` Definitions (`0..18`) -/

def fn0_csrBridge : ModWordFn := flattenModQFnsOpt [] csrBridgeFn
def fn1_irqBank : ModWordFn := flattenModQFnsOpt [] irqBankStepFn

def irqClusterCallees : List (Option Nat) := bindCallee irqBankStepFn 1
def fn2_irqCluster : ModWordFn := flattenModQFnsOpt irqClusterCallees irqClusterFn

def fn3_mailbox : ModWordFn := flattenModQFnsOpt [] mailboxSubsysFn
def fn4_ticktimer : ModWordFn := flattenModQFnsOpt [] ticktimerSusresStepFn
def fn5_cramsocTimer : ModWordFn := flattenModQSeq [] qCramsocTimer
def fn6_d11cTime : ModWordFn := flattenModQSeq [] qD11cTime
def fn7_coreUser : ModWordFn := flattenModQSeq [] qCoreUser
def fn8_idleSleep : ModWordFn := flattenModQSeq [] qIdleSleep
def fn9_resetStatus : ModWordFn := flattenModQSeq [] qResetStatus
def fn10_debugResetSync : ModWordFn := flattenModQSeq [] qDebugResetSync
def fn11_csrWtest : ModWordFn := flattenModQSeq [] qCsrWtest

def csrSubsysCallees : List (Option Nat) :=
  bindCallee csrBridgeFn 0 ++
  bindCallee irqClusterFn 2 ++
  bindCallee mailboxSubsysFn 3 ++
  bindCallee ticktimerSusresStepFn 4 ++
  bindCallee qCramsocTimer.step 5 ++
  bindCallee qD11cTime.step 6 ++
  bindCallee qCoreUser.step 7 ++
  bindCallee qIdleSleep.step 8 ++
  bindCallee qResetStatus.step 9 ++
  bindCallee qDebugResetSync.step 10 ++
  bindCallee qCsrWtest.step 11

def fn12_csrSubsys : ModWordFn := flattenModQSeq csrSubsysCallees qCsrSubsys

def fn13_axiCrossbar : ModWordFn := flattenModQSeq [] qAxiCrossbar
def fn14_crossbarAsyncRst : ModWordFn := flattenModQFnsOpt [] qCrossbarAsyncRst.body
def fn15_axiAxilAdapter : ModWordFn := flattenModQSeq [] qAxiAxilAdapter
def fn16_fdreCosim : ModWordFn := flattenModQSeq [] qFdreCosim
def fn17_ram1024x32Unmasked : ModWordFn := flattenModQSeq [] qRam1024x32Unmasked

def cramAxiSocCallees : List (Option Nat) :=
  bindCallee qAxiCrossbar.step 13 ++
  bindCallee qCrossbarAsyncRst.body 14 ++
  bindCallee qAxiAxilAdapter.step 15 ++
  bindCallee qFdreCosim.step 16 ++
  bindCallee qRam1024x32Unmasked.step 17 ++
  bindCallee csrBridgeFn 0 ++
  bindCallee qCsrSubsys.step 12

def fn18_cramAxiSoc : ModWordFn := flattenModQSeq cramAxiSocCallees qCramAxiSoc

/-- All `19` `CramAxiSoc` modular word functions in topological order (`0..18`). -/
def socFns : Array ModWordFn :=
  #[ fn0_csrBridge, fn1_irqBank, fn2_irqCluster, fn3_mailbox, fn4_ticktimer
   , fn5_cramsocTimer, fn6_d11cTime, fn7_coreUser, fn8_idleSleep, fn9_resetStatus
   , fn10_debugResetSync, fn11_csrWtest, fn12_csrSubsys, fn13_axiCrossbar
   , fn14_crossbarAsyncRst, fn15_axiAxilAdapter, fn16_fdreCosim
   , fn17_ram1024x32Unmasked, fn18_cramAxiSoc ]

end

public section

/-! ## 2. Per-Module `u32` Range Certificates (`<= std3`) -/

theorem fn0_u32 : modWordFnWordsU32 fn0_csrBridge = true := rfl
theorem fn1_u32 : modWordFnWordsU32 fn1_irqBank = true := rfl
set_option maxHeartbeats 800000 in
theorem fn2_u32 : modWordFnWordsU32 fn2_irqCluster = true := rfl
theorem fn3_u32 : modWordFnWordsU32 fn3_mailbox = true := rfl
theorem fn4_u32 : modWordFnWordsU32 fn4_ticktimer = true := rfl
theorem fn5_u32 : modWordFnWordsU32 fn5_cramsocTimer = true := rfl
theorem fn6_u32 : modWordFnWordsU32 fn6_d11cTime = true := rfl
theorem fn7_u32 : modWordFnWordsU32 fn7_coreUser = true := rfl
theorem fn8_u32 : modWordFnWordsU32 fn8_idleSleep = true := rfl
theorem fn9_u32 : modWordFnWordsU32 fn9_resetStatus = true := rfl
theorem fn10_u32 : modWordFnWordsU32 fn10_debugResetSync = true := rfl
theorem fn11_u32 : modWordFnWordsU32 fn11_csrWtest = true := rfl
theorem fn12_u32 : modWordFnWordsU32 fn12_csrSubsys = true := rfl
theorem fn13_u32 : modWordFnWordsU32 fn13_axiCrossbar = true := rfl
theorem fn14_u32 : modWordFnWordsU32 fn14_crossbarAsyncRst = true := rfl
theorem fn15_u32 : modWordFnWordsU32 fn15_axiAxilAdapter = true := rfl
theorem fn16_u32 : modWordFnWordsU32 fn16_fdreCosim = true := rfl
theorem fn17_u32 : modWordFnWordsU32 fn17_ram1024x32Unmasked = true := rfl
theorem fn18_u32 : modWordFnWordsU32 fn18_cramAxiSoc = true := rfl

theorem socFns_all_u32 : ∀ f ∈ socFns.toList, modWordFnWordsU32 f = true := by
  intro f hf
  change f ∈
    [ fn0_csrBridge, fn1_irqBank, fn2_irqCluster, fn3_mailbox, fn4_ticktimer
    , fn5_cramsocTimer, fn6_d11cTime, fn7_coreUser, fn8_idleSleep, fn9_resetStatus
    , fn10_debugResetSync, fn11_csrWtest, fn12_csrSubsys, fn13_axiCrossbar
    , fn14_crossbarAsyncRst, fn15_axiAxilAdapter, fn16_fdreCosim
    , fn17_ram1024x32Unmasked, fn18_cramAxiSoc ] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fn0_u32
  · exact fn1_u32
  · exact fn2_u32
  · exact fn3_u32
  · exact fn4_u32
  · exact fn5_u32
  · exact fn6_u32
  · exact fn7_u32
  · exact fn8_u32
  · exact fn9_u32
  · exact fn10_u32
  · exact fn11_u32
  · exact fn12_u32
  · exact fn13_u32
  · exact fn14_u32
  · exact fn15_u32
  · exact fn16_u32
  · exact fn17_u32
  · exact fn18_u32

/-! ## 3. Parametric `checkWf` & Soundness Bundle for Any Package Hosting `socFns` at `0..18` -/

/-- For any `pkg : ModWordPkg` whose slots `0..18` hold `socFns`, all `19` entries pass
`ModWordFn.checkWf` and slot `18` (`qCramAxiSoc`) is bit-exact against `qCramAxiSoc.step`! -/
theorem soc_wf_and_sound (pkg : ModWordPkg)
    (h0  : pkg.fns[0]?  = some fn0_csrBridge)
    (h1  : pkg.fns[1]?  = some fn1_irqBank)
    (h2  : pkg.fns[2]?  = some fn2_irqCluster)
    (h3  : pkg.fns[3]?  = some fn3_mailbox)
    (h4  : pkg.fns[4]?  = some fn4_ticktimer)
    (h5  : pkg.fns[5]?  = some fn5_cramsocTimer)
    (h6  : pkg.fns[6]?  = some fn6_d11cTime)
    (h7  : pkg.fns[7]?  = some fn7_coreUser)
    (h8  : pkg.fns[8]?  = some fn8_idleSleep)
    (h9  : pkg.fns[9]?  = some fn9_resetStatus)
    (h10 : pkg.fns[10]? = some fn10_debugResetSync)
    (h11 : pkg.fns[11]? = some fn11_csrWtest)
    (h12 : pkg.fns[12]? = some fn12_csrSubsys)
    (h13 : pkg.fns[13]? = some fn13_axiCrossbar)
    (h14 : pkg.fns[14]? = some fn14_crossbarAsyncRst)
    (h15 : pkg.fns[15]? = some fn15_axiAxilAdapter)
    (h16 : pkg.fns[16]? = some fn16_fdreCosim)
    (h17 : pkg.fns[17]? = some fn17_ram1024x32Unmasked)
    (h18 : pkg.fns[18]? = some fn18_cramAxiSoc) :
    (∀ (i : Nat) (hi : i < 19), (socFns[i]'hi).checkWf pkg i = true) ∧
    (∀ x : (QType.pair CramAxiSocState CramAxiSocIn).interp,
      pkg.evalFnW 18 (QType.pair CramAxiSocState CramAxiSocIn).size
        (QType.pair CramAxiSocState CramAxiSocOut).size
        ((QType.pair CramAxiSocState CramAxiSocIn).pack x) =
      (QType.pair CramAxiSocState CramAxiSocOut).pack
        ((qCramAxiSoc.step QType.interp QType.interpFn).interp x)) := by
  have hs0  := flattenModQFnsOpt_sound pkg 0  [] csrBridgeFn h0 csrBridgeFn_wf trivial
  have hs1  := flattenModQFnsOpt_sound pkg 1  [] irqBankStepFn h1 irqBankStepFn_wf trivial
  have hCal2 : CalleesOk pkg 2 irqClusterCallees (irqClusterFn QType.interp QType.interpFn) := by
    dsimp only [irqClusterCallees, irqClusterFn]
    exact calleesOk_bindQFns_last irqBankStepFn_wf _ (by decide)
      ⟨fn1_irqBank, h1, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs1 trivial
  have hs2  := flattenModQFnsOpt_sound pkg 2 irqClusterCallees irqClusterFn h2
    irqClusterFn_wf hCal2
  have hs3  := flattenModQFnsOpt_sound pkg 3  [] mailboxSubsysFn h3 mailboxSubsysFn_wf trivial
  have hs4  := flattenModQFnsOpt_sound pkg 4 [] ticktimerSusresStepFn h4
    ticktimerSusresStepFn_wf trivial
  have hs5  := flattenModQFnsOpt_sound pkg 5  [] qCramsocTimer.step h5 qCramsocTimer_wf.1 trivial
  have hs6  := flattenModQFnsOpt_sound pkg 6  [] qD11cTime.step h6 qD11cTime_wf.1 trivial
  have hs7  := flattenModQFnsOpt_sound pkg 7  [] qCoreUser.step h7 qCoreUser_wf.1 trivial
  have hs8  := flattenModQFnsOpt_sound pkg 8  [] qIdleSleep.step h8 qIdleSleep_wf.1 trivial
  have hs9  := flattenModQFnsOpt_sound pkg 9  [] qResetStatus.step h9 qResetStatus_wf.1 trivial
  have hs10 := flattenModQFnsOpt_sound pkg 10 [] qDebugResetSync.step h10
    qDebugResetSync_wf.1 trivial
  have hs11 := flattenModQFnsOpt_sound pkg 11 [] qCsrWtest.step h11 qCsrWtest_wf.1 trivial
  have hCal12 : CalleesOk pkg 12 csrSubsysCallees
      (qCsrSubsys.step QType.interp QType.interpFn) := by
    dsimp only [csrSubsysCallees, qCsrSubsys, mkSeq]
    refine calleesOk_bindQFns csrBridgeFn_wf _ _ (by decide)
      ⟨fn0_csrBridge, h0, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs0 ?_
    refine calleesOk_bindQFns irqClusterFn_wf _ _ (by decide)
      ⟨fn2_irqCluster, h2, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs2 ?_
    refine calleesOk_bindQFns mailboxSubsysFn_wf _ _ (by decide)
      ⟨fn3_mailbox, h3, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs3 ?_
    refine calleesOk_bindQFns ticktimerSusresStepFn_wf _ _ (by decide)
      ⟨fn4_ticktimer, h4, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs4 ?_
    refine calleesOk_bindQFns qCramsocTimer_wf.1 _ _ (by decide)
      ⟨fn5_cramsocTimer, h5, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs5 ?_
    refine calleesOk_bindQFns qD11cTime_wf.1 _ _ (by decide)
      ⟨fn6_d11cTime, h6, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs6 ?_
    refine calleesOk_bindQFns qCoreUser_wf.1 _ _ (by decide)
      ⟨fn7_coreUser, h7, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs7 ?_
    refine calleesOk_bindQFns qIdleSleep_wf.1 _ _ (by decide)
      ⟨fn8_idleSleep, h8, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs8 ?_
    refine calleesOk_bindQFns qResetStatus_wf.1 _ _ (by decide)
      ⟨fn9_resetStatus, h9, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs9 ?_
    refine calleesOk_bindQFns qDebugResetSync_wf.1 _ _ (by decide)
      ⟨fn10_debugResetSync, h10, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs10 ?_
    exact calleesOk_bindQFns_last qCsrWtest_wf.1 _ (by decide)
      ⟨fn11_csrWtest, h11, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs11 trivial
  have hs12 := flattenModQFnsOpt_sound pkg 12 csrSubsysCallees qCsrSubsys.step h12
    qCsrSubsys_wf.1 hCal12
  have hs13 := flattenModQFnsOpt_sound pkg 13 [] qAxiCrossbar.step h13 qAxiCrossbar_wf.1 trivial
  have hs14 := flattenModQFnsOpt_sound pkg 14 [] qCrossbarAsyncRst.body h14
    qCrossbarAsyncRst_wf trivial
  have hs15 := flattenModQFnsOpt_sound pkg 15 [] qAxiAxilAdapter.step h15
    qAxiAxilAdapter_wf.1 trivial
  have hs16 := flattenModQFnsOpt_sound pkg 16 [] qFdreCosim.step h16 qFdreCosim_wf.1 trivial
  have hs17 := flattenModQFnsOpt_sound pkg 17 [] qRam1024x32Unmasked.step h17
    qRam1024x32Unmasked_wf.1 trivial
  have hCal18 : CalleesOk pkg 18 cramAxiSocCallees
      (qCramAxiSoc.step QType.interp QType.interpFn) := by
    dsimp only [cramAxiSocCallees, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
    refine calleesOk_bindQFns qAxiCrossbar_wf.1 _ _ (by decide)
      ⟨fn13_axiCrossbar, h13, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs13 ?_
    refine calleesOk_bindQFns qCrossbarAsyncRst_wf _ _ (by decide)
      ⟨fn14_crossbarAsyncRst, h14, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs14 ?_
    refine calleesOk_bindQFns qAxiAxilAdapter_wf.1 _ _ (by decide)
      ⟨fn15_axiAxilAdapter, h15, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs15 ?_
    refine calleesOk_bindQFns qFdreCosim_wf.1 _ _ (by decide)
      ⟨fn16_fdreCosim, h16, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs16 ?_
    refine calleesOk_bindQFns qRam1024x32Unmasked_wf.1 _ _ (by decide)
      ⟨fn17_ram1024x32Unmasked, h17, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs17 ?_
    refine calleesOk_bindQFns csrBridgeFn_wf _ _ (by decide)
      ⟨fn0_csrBridge, h0, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs0 ?_
    exact calleesOk_bindQFns_last qCsrSubsys_wf.1 _ (by decide)
      ⟨fn12_csrSubsys, h12, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs12 trivial
  have hs18 := flattenModQFnsOpt_sound pkg 18 cramAxiSocCallees qCramAxiSoc.step h18
    qCramAxiSoc_wf.1 hCal18
  refine ⟨?_, hs18⟩
  intro i hi
  match i, hi with
  | 0, _  => exact flattenModQFnsOpt_checkWf pkg 0  [] csrBridgeFn csrBridgeFn_wf trivial
  | 1, _  => exact flattenModQFnsOpt_checkWf pkg 1  [] irqBankStepFn irqBankStepFn_wf trivial
  | 2, _  => exact flattenModQFnsOpt_checkWf pkg 2  irqClusterCallees irqClusterFn
               irqClusterFn_wf hCal2
  | 3, _  => exact flattenModQFnsOpt_checkWf pkg 3  [] mailboxSubsysFn mailboxSubsysFn_wf trivial
  | 4, _  => exact flattenModQFnsOpt_checkWf pkg 4  [] ticktimerSusresStepFn
               ticktimerSusresStepFn_wf trivial
  | 5, _  => exact flattenModQSeq_checkWf pkg 5  [] qCramsocTimer qCramsocTimer_wf trivial
  | 6, _  => exact flattenModQSeq_checkWf pkg 6  [] qD11cTime qD11cTime_wf trivial
  | 7, _  => exact flattenModQSeq_checkWf pkg 7  [] qCoreUser qCoreUser_wf trivial
  | 8, _  => exact flattenModQSeq_checkWf pkg 8  [] qIdleSleep qIdleSleep_wf trivial
  | 9, _  => exact flattenModQSeq_checkWf pkg 9  [] qResetStatus qResetStatus_wf trivial
  | 10, _ => exact flattenModQSeq_checkWf pkg 10 [] qDebugResetSync qDebugResetSync_wf trivial
  | 11, _ => exact flattenModQSeq_checkWf pkg 11 [] qCsrWtest qCsrWtest_wf trivial
  | 12, _ => exact flattenModQSeq_checkWf pkg 12 csrSubsysCallees qCsrSubsys qCsrSubsys_wf hCal12
  | 13, _ => exact flattenModQSeq_checkWf pkg 13 [] qAxiCrossbar qAxiCrossbar_wf trivial
  | 14, _ => exact flattenModQFnsOpt_checkWf pkg 14 [] qCrossbarAsyncRst.body
               qCrossbarAsyncRst_wf trivial
  | 15, _ => exact flattenModQSeq_checkWf pkg 15 [] qAxiAxilAdapter qAxiAxilAdapter_wf trivial
  | 16, _ => exact flattenModQSeq_checkWf pkg 16 [] qFdreCosim qFdreCosim_wf trivial
  | 17, _ => exact flattenModQSeq_checkWf pkg 17 [] qRam1024x32Unmasked
               qRam1024x32Unmasked_wf trivial
  | 18, _ => exact flattenModQSeq_checkWf pkg 18 cramAxiSocCallees qCramAxiSoc qCramAxiSoc_wf hCal18
  | _ + 19, h => omega

end

end QuartzWordCerts.Soc
