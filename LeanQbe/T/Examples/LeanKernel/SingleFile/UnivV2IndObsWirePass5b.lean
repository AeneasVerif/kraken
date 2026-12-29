/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeMinor
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinor
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage56
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs End-to-End Wire — Stage-5 Passes 5b–5d (`0` `hFieldBr`, `0` `hSync`)
  (`SingleFile/UnivV2IndObsWirePass5b`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Zero-Duplication Pass-5c & Pass-5d Lifts on Real `sfV2IndCanonPreEnv`:**
   - `v2ObsWire_pass5c_of_canon`: discharges `v2IndDeclRecPass5c` directly on real compiled
     `sfV2IndCanonPreEnv` (reusing `v2Obs_pass5c_recTy_walk` with ZERO `hFieldBr`).
   - `v2ObsWire_declRecAfterRecTy_of_canon`: discharges `v2IndDeclRecAfterRecTy` →
     `v2IndDeclRecOnLps` → `v2IndDeclRecFinish` directly on real compiled `sfV2IndCanonPreEnv`
     (reusing `v2Obs_declRecOnLps_walk` + `v2Obs_buildRule_of_canon` with ZERO `hFieldBr`).
2. **Inert-Precondition Pass-5b Minors Loop (`v2ObsWire_pass5b_minorsLoop_walk`):**
   - Constructively walks `v2IndDeclRecMinorsLoop` across ALL constructors `c ∈ lkIt.ctors`
     directly on real compiled `sfV2IndCanonPreEnv` using MR 200's `v2Obs_buildMinorInert_of_canon`
     (ZERO `hFieldBr`, ZERO `hSync`, ZERO semantic TC hypotheses!), threading `v2ObsEnvSlotsMatch`,
     `v2ObsLctxAllCdecl`, and `v2ObsTcCachesReadyAt` cleanly across every constructor!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsWirePass5b leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWirePass5b

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundBuild UnivV2SimpleIndSoundRec UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeRecBase
open UnivV2SimpleIndExtractTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsStage4 UnivV2IndObsStage5Base UnivV2IndObsStage56
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePass5Tr UnivV2IndObsDischargePass5Base
open UnivV2IndObsDischargePass5a
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFinalClosePass5Rule UnivV2IndObsFinalCloseBuildMinor
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeC1 UnivV2IndObsFieldBridgeClean
open UnivV2IndObsFieldBridgeMinor
open UnivV2IndObsWireBase
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Tail-Environment Congruence Helpers (Pass 5c & Pass 5d Reuse) -/

private def wp5bTailSkip (g : Sym) : Bool :=
  g == "lk_v2_ind_build_minor" || g == "lk_v2_ind_declare_rec" ||
  g == "lk_v2_ind_tc_whnf" || g == "lk_v2_ind_declare_ind_ctors"

private def wp5bTailEnv (Γc : Env) : Env :=
  fun g as bs xs m Q X =>
    if wp5bTailSkip g = true then True else Γc g as bs xs m Q X

private theorem wp5bTailEnv_eq_of_not {Γc : Env} {g : Sym} (hn : wp5bTailSkip g = false) :
    ∀ as bs xs m Q X, wp5bTailEnv Γc g as bs xs m Q X = Γc g as bs xs m Q X := by
  intro as bs xs m Q X; unfold wp5bTailEnv; simp [hn]

private theorem wp5bTailEnv_has_of_not {Γc : Env} {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (hn : wp5bTailSkip g = false) (h : Γc.Has g S) : (wp5bTailEnv Γc).Has g S := by
  intro xs m Q X hs; rw [wp5bTailEnv_eq_of_not hn]; exact h xs m Q X hs

private theorem wp5bTailEnv_postMono {Γc : Env} (hM : v2ObsEnvPostMono Γc) :
    v2ObsEnvPostMono (wp5bTailEnv Γc) := by
  intro g as bs xs m Q1 Q2 X himp h
  unfold wp5bTailEnv at h ⊢
  by_cases hs : wp5bTailSkip g = true
  · rw [ite_eq_left hs]; trivial
  · rw [ite_eq_right hs] at h ⊢; exact hM g as bs xs m Q1 Q2 X himp h

private theorem wp5bTailEnv_all {Γc : Env} (hA : v2ObsEnvAll Γc) :
    v2ObsEnvAll (wp5bTailEnv Γc) := by
  intro ι hne g as bs xs m Qs X hAll
  unfold wp5bTailEnv at hAll ⊢
  by_cases hs : wp5bTailSkip g = true
  · rw [ite_eq_left hs]; trivial
  · rw [ite_eq_right hs]
    exact hA (fun i => by have hi := hAll i; rwa [ite_eq_right hs] at hi)

private theorem wp5b_call_congr {Γ1 Γ2 : Env} {g : Sym} {as bs : List Ty} {xs : Tup Val as}
    {k1 k2 : Tup Val bs → Mem 64 → Prop} {m : Mem 64}
    (hEq : ∀ Q, Γ1 g as bs xs m Q (fun _ _ _ _ => False) →
      Γ2 g as bs xs m Q (fun _ _ _ _ => False))
    (hk : ∀ r m', k1 r m' → k2 r m')
    (h : v2Call Γ1 g as bs xs k1 m) : v2Call Γ2 g as bs xs k2 m := by
  obtain ⟨Q, hQ, h1⟩ := h; exact ⟨Q, hEq Q hQ, fun r m' hq => hk r m' (h1 r m' hq)⟩

private theorem wp5b_call1_congr {Γ1 Γ2 : Env} {g : Sym} {as : List Ty} {b : Ty}
    {xs : Tup Val as} {k1 k2 : Val b → Mem 64 → Prop} {m : Mem 64}
    (hEq : ∀ Q, Γ1 g as [b] xs m Q (fun _ _ _ _ => False) →
      Γ2 g as [b] xs m Q (fun _ _ _ _ => False))
    (hk : ∀ r m', k1 r m' → k2 r m')
    (h : v2Call1 Γ1 g as b xs k1 m) : v2Call1 Γ2 g as b xs k2 m := by
  obtain ⟨Q, hQ, h1⟩ := h; exact ⟨Q, hEq Q hQ, fun r m' hq => hk r.1 m' (h1 r m' hq)⟩

private theorem wp5b_call0_congr {Γ1 Γ2 : Env} {g : Sym} {as : List Ty} {xs : Tup Val as}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (hEq : ∀ Q, Γ1 g as [] xs m Q (fun _ _ _ _ => False) →
      Γ2 g as [] xs m Q (fun _ _ _ _ => False))
    (hk : ∀ m', k1 m' → k2 m')
    (h : v2Call0 Γ1 g as xs k1 m) : v2Call0 Γ2 g as xs k2 m := by
  obtain ⟨Q, hQ, h1⟩ := h; exact ⟨Q, hEq Q hQ, fun _ m' hq => hk m' (h1 _ m' hq)⟩

private theorem wp5b_decOpt_congr {Γ1 Γ2 : Env} {rt p : BitVec 64} {k1 k2 : Mem 64 → Prop}
    {m : Mem 64}
    (hEq : ∀ Q, Γ1 "lk_dec" [i64, i64] [i32] (rt, p, ()) m Q (fun _ _ _ _ => False) →
      Γ2 "lk_dec" [i64, i64] [i32] (rt, p, ()) m Q (fun _ _ _ _ => False))
    (hk : ∀ m', k1 m' → k2 m')
    (h : v2IndDecOpt Γ1 rt p k1 m) : v2IndDecOpt Γ2 rt p k2 m := by
  unfold v2IndDecOpt at h ⊢
  exact v2Obs_if_mono h (fun _ h1 => wp5b_call_congr hEq (fun _ _ h2 => hk _ h2) h1)
    (fun _ h1 => hk _ h1)

private theorem wp5b_finish_congr {Γc : Env} {st rt recTy recLps rules : BitVec 64}
    {Q : Post [i32]} {m : Mem 64}
    (h : v2IndDeclRecFinish (wp5bTailEnv Γc) st rt recTy recLps Q rules m) :
    v2IndDeclRecFinish Γc st rt recTy recLps Q rules m := by
  have toG : ∀ {g as bs xs mx Qx}, wp5bTailSkip g = false →
      wp5bTailEnv Γc g as bs xs mx Qx (fun _ _ _ _ => False) →
      Γc g as bs xs mx Qx (fun _ _ _ _ => False) := fun hn hg => by
    rwa [wp5bTailEnv_eq_of_not hn] at hg
  unfold v2IndDeclRecFinish at h ⊢
  refine v2Rd64_mono h fun _ _ h => wp5b_call0_congr (fun _ => toG (by decide)) (fun _ h => ?_) h
  refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
  refine wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
  refine v2Obs_if_mono h (fun _ h => ?_) (fun _ h => ?_)
  · exact wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h =>
      wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h =>
        wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h => h) h) h) h
  · refine v2Rd64_mono h fun _ _ h => wp5b_call0_congr (fun _ => toG (by decide)) (fun _ h => ?_) h
    refine v2Rd64_mono h fun _ _ h =>
      wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
    refine v2Obs_if_mono h (fun _ h => ?_) (fun _ h => ?_)
    · exact wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h =>
        wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h => h) h) h
    · refine v2Rd64_mono h fun _ _ h =>
        wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
      refine v2Rd64_mono h fun _ _ h =>
        wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
      refine wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
      refine wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
      refine v2Rd64_mono h fun _ _ h =>
        wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
      refine v2Rd32_mono h fun _ _ h =>
        wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
      refine v2Obs_if_mono h (fun _ h => h) (fun _ h => ?_)
      refine wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
      refine v2Obs_if_mono h (fun _ h => h) (fun _ h => ?_)
      refine v2Rd64_mono h fun _ _ h =>
        wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
      exact wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h => h) h

private theorem wp5b_rulesCons_congr {Γc : Env} {st rt recTy recLps : BitVec 64}
    {onDone1 onDone2 : BitVec 64 → Mem 64 → Prop} {Q : Post [i32]}
    (hDone : ∀ r m, onDone1 r m → onDone2 r m) :
    ∀ k rj rules m,
      v2IndDeclRecRulesConsLoop (wp5bTailEnv Γc) st rt recTy recLps onDone1 Q k rj rules m →
      v2IndDeclRecRulesConsLoop Γc st rt recTy recLps onDone2 Q k rj rules m := by
  have toG : ∀ {g as bs xs mx Qx}, wp5bTailSkip g = false →
      wp5bTailEnv Γc g as bs xs mx Qx (fun _ _ _ _ => False) →
      Γc g as bs xs mx Qx (fun _ _ _ _ => False) := fun hn hg => by
    rwa [wp5bTailEnv_eq_of_not hn] at hg
  intro k; induction k with
  | zero => intro _ _ _ ⟨h1, h2⟩; exact ⟨h1, hDone _ _ h2⟩
  | succ k ih =>
    intro rj rules m h
    unfold v2IndDeclRecRulesConsLoop at h ⊢
    refine v2Obs_if_mono h (fun _ h => ?_) (fun _ h => hDone _ _ h)
    refine v2Rd64_mono h fun _ _ h =>
      wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
    refine v2Wr64_mono h fun _ h => v2Obs_if_mono h (fun _ h => ?_) (fun _ h => ih _ _ _ h)
    exact wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h =>
      wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h =>
        wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h => h) h) h) h

private theorem wp5b_rulesBuild_congr {Γc : Env} {st rt recTy recLps recLvls : BitVec 64}
    {onDone1 onDone2 : BitVec 64 → Mem 64 → Prop} {Q : Post [i32]}
    (hDone : ∀ c m, onDone1 c m → onDone2 c m) :
    ∀ k cs cidx m,
      v2IndDeclRecRulesBuildLoop (wp5bTailEnv Γc) st rt recTy recLps recLvls onDone1 Q k cs cidx m →
      v2IndDeclRecRulesBuildLoop Γc st rt recTy recLps recLvls onDone2 Q k cs cidx m := by
  have toG : ∀ {g as bs xs mx Qx}, wp5bTailSkip g = false →
      wp5bTailEnv Γc g as bs xs mx Qx (fun _ _ _ _ => False) →
      Γc g as bs xs mx Qx (fun _ _ _ _ => False) := fun hn hg => by
    rwa [wp5bTailEnv_eq_of_not hn] at hg
  intro k; induction k with
  | zero =>
    intro cs cidx m h
    exact wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ ⟨h1, h2⟩ => ⟨h1, hDone _ _ h2⟩) h
  | succ k ih =>
    intro cs cidx m h
    unfold v2IndDeclRecRulesBuildLoop at h ⊢
    refine wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
    refine v2Obs_if_mono h (fun _ h => hDone _ _ h) (fun _ h => ?_)
    refine wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
    refine wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
    refine v2Obs_if_mono h (fun _ h => ?_) (fun _ h => ?_)
    · exact wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h =>
        wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h =>
          wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h =>
            wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h => h) h) h) h) h
    · refine v2Wr64_mono h fun _ h => ?_
      exact wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ih _ _ _ h) h

private theorem wp5b_onLps_congr {Γc : Env} {st rt recTy rlps rlvls : BitVec 64}
    {Q : Post [i32]} {m : Mem 64}
    (h : v2IndDeclRecOnLps (wp5bTailEnv Γc) st rt recTy Q rlps rlvls m) :
    v2IndDeclRecOnLps Γc st rt recTy Q rlps rlvls m := by
  have toG : ∀ {g as bs xs mx Qx}, wp5bTailSkip g = false →
      wp5bTailEnv Γc g as bs xs mx Qx (fun _ _ _ _ => False) →
      Γc g as bs xs mx Qx (fun _ _ _ _ => False) := fun hn hg => by
    rwa [wp5bTailEnv_eq_of_not hn] at hg
  unfold v2IndDeclRecOnLps at h ⊢
  refine v2Obs_if_mono h (fun _ h => ?_) (fun _ h => ?_)
  · exact wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h =>
      wp5b_decOpt_congr (fun _ => toG (by decide)) (fun _ h =>
        wp5b_decOpt_congr (fun _ => toG (by decide)) (fun _ h => h) h) h) h
  · refine wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
    refine v2Rd32_mono h fun _ _ h => v2Obs_if_mono h (fun _ h => ?_) (fun _ h => ?_)
    · refine v2Rd64_mono h fun _ _ ⟨kb, hkb⟩ => ⟨kb, ?_⟩
      exact wp5b_rulesBuild_congr (fun _ _ h =>
        wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ ⟨kc, hkc⟩ =>
          ⟨kc, wp5b_rulesCons_congr (fun _ _ => wp5b_finish_congr) kc _ _ _ hkc⟩) h)
        kb _ _ _ hkb
    · exact wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ => wp5b_finish_congr) h

private theorem wp5b_afterRecTy_congr {Γc : Env} {st rt recTy : BitVec 64}
    {Q : Post [i32]} {m : Mem 64}
    (h : v2IndDeclRecAfterRecTy (wp5bTailEnv Γc) st rt Q recTy m) :
    v2IndDeclRecAfterRecTy Γc st rt Q recTy m := by
  have toG : ∀ {g as bs xs mx Qx}, wp5bTailSkip g = false →
      wp5bTailEnv Γc g as bs xs mx Qx (fun _ _ _ _ => False) →
      Γc g as bs xs mx Qx (fun _ _ _ _ => False) := fun hn hg => by
    rwa [wp5bTailEnv_eq_of_not hn] at hg
  have hNonP : ∀ mN,
      v2Rd64 (st + 40#64) (fun lps1 =>
        v2Call0 (wp5bTailEnv Γc) "lk_inc" [i64] (lps1, ()) fun m1 =>
          v2Rd64 (st + 40#64) (fun lps2 =>
            v2Rd64 (st + 96#64) (fun lvls1 =>
              v2Call0 (wp5bTailEnv Γc) "lk_inc" [i64] (lvls1, ()) fun m2 =>
                v2Rd64 (st + 96#64) (fun lvls2 =>
                  v2IndDeclRecOnLps (wp5bTailEnv Γc) st rt recTy Q lps2 lvls2) m2)) m1) mN →
      v2Rd64 (st + 40#64) (fun lps1 =>
        v2Call0 Γc "lk_inc" [i64] (lps1, ()) fun m1 =>
          v2Rd64 (st + 40#64) (fun lps2 =>
            v2Rd64 (st + 96#64) (fun lvls1 =>
              v2Call0 Γc "lk_inc" [i64] (lvls1, ()) fun m2 =>
                v2Rd64 (st + 96#64) (fun lvls2 =>
                  v2IndDeclRecOnLps Γc st rt recTy Q lps2 lvls2) m2)) m1) mN := fun _ h =>
    v2Rd64_mono h fun _ _ h => wp5b_call0_congr (fun _ => toG (by decide)) (fun _ h =>
      v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h =>
        wp5b_call0_congr (fun _ => toG (by decide)) (fun _ h =>
          v2Rd64_mono h fun _ _ => wp5b_onLps_congr) h) h
  unfold v2IndDeclRecAfterRecTy at h ⊢
  refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
  refine v2Obs_if_mono h (fun _ => hNonP _) (fun _ h => ?_)
  refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
  refine v2Obs_if_mono h (fun _ => hNonP _) (fun _ h => ?_)
  refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
  refine wp5b_call0_congr (fun _ => toG (by decide)) (fun _ h => ?_) h
  refine v2Rd64_mono h fun _ _ h => wp5b_call0_congr (fun _ => toG (by decide)) (fun _ h => ?_) h
  refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
  refine v2Rd64_mono h fun _ _ h => wp5b_call0_congr (fun _ => toG (by decide)) (fun _ h => ?_) h
  refine v2Rd64_mono h fun _ _ h => wp5b_call0_congr (fun _ => toG (by decide)) (fun _ h => ?_) h
  refine v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h => ?_
  exact wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ => wp5b_onLps_congr) h

private theorem wp5b_pass5c_congr {Γc : Env} {st rt : BitVec 64} {Q : Post [i32]} {m : Mem 64}
    (h : v2IndDeclRecPass5c (wp5bTailEnv Γc) st rt Q m) :
    v2IndDeclRecPass5c Γc st rt Q m := by
  have toG : ∀ {g as bs xs mx Qx}, wp5bTailSkip g = false →
      wp5bTailEnv Γc g as bs xs mx Qx (fun _ _ _ _ => False) →
      Γc g as bs xs mx Qx (fun _ _ _ _ => False) := fun hn hg => by
    rwa [wp5bTailEnv_eq_of_not hn] at hg
  have hOnRecTy : ∀ rt5 recTy m16,
      v2IndDeclRecOnRecTy (wp5bTailEnv Γc) st rt Q rt5 recTy m16 →
      v2IndDeclRecOnRecTy Γc st rt Q rt5 recTy m16 := fun _ _ _ h =>
    wp5b_decOpt_congr (fun _ => toG (by decide)) (fun _ h =>
      v2Obs_if_mono h (fun _ h => h) (fun _ => wp5b_afterRecTy_congr)) h
  have hOnRt5 : ∀ rt4 rt5 m15,
      v2IndDeclRecOnRt5 (wp5bTailEnv Γc) st rt Q rt4 rt5 m15 →
      v2IndDeclRecOnRt5 Γc st rt Q rt4 rt5 m15 := fun _ _ _ h =>
    wp5b_decOpt_congr (fun _ => toG (by decide)) (fun _ h =>
      v2Obs_if_mono h (fun _ h =>
        wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ => hOnRecTy _ _ _) h)
        (fun _ => hOnRecTy _ _ _)) h
  have hOnRt4 : ∀ rt3 rt4 m13,
      v2IndDeclRecOnRt4 (wp5bTailEnv Γc) st rt Q rt3 rt4 m13 →
      v2IndDeclRecOnRt4 Γc st rt Q rt3 rt4 m13 := fun _ _ _ h =>
    wp5b_decOpt_congr (fun _ => toG (by decide)) (fun _ h =>
      v2Obs_if_mono h (fun _ h => v2Rd64_mono h fun _ _ h =>
        wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ => hOnRt5 _ _ _) h)
        (fun _ => hOnRt5 _ _ _)) h
  have hOnRt3 : ∀ rt2 rt3 m10,
      v2IndDeclRecOnRt3 (wp5bTailEnv Γc) st rt Q rt2 rt3 m10 →
      v2IndDeclRecOnRt3 Γc st rt Q rt2 rt3 m10 := fun _ _ _ h =>
    wp5b_decOpt_congr (fun _ => toG (by decide)) (fun _ h =>
      v2Rd64_mono h fun _ _ h => v2Wr64_mono h fun _ h =>
        v2Obs_if_mono h (fun _ h =>
          wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ => hOnRt4 _ _ _) h)
          (fun _ => hOnRt4 _ _ _)) h
  have hOnRt2 : ∀ rt1 rt2 m8,
      v2IndDeclRecOnRt2 (wp5bTailEnv Γc) st rt Q rt1 rt2 m8 →
      v2IndDeclRecOnRt2 Γc st rt Q rt1 rt2 m8 := fun _ _ _ h =>
    wp5b_decOpt_congr (fun _ => toG (by decide)) (fun _ h =>
      v2Obs_if_mono h (fun _ h => v2Rd64_mono h fun _ _ h =>
        wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ => hOnRt3 _ _ _) h)
        (fun _ => hOnRt3 _ _ _)) h
  have hOnCapp : ∀ ca0 capp m4,
      v2IndDeclRecOnCapp (wp5bTailEnv Γc) st rt ca0 Q capp m4 →
      v2IndDeclRecOnCapp Γc st rt ca0 Q capp m4 := fun _ _ _ h => by
    unfold v2IndDeclRecOnCapp at h ⊢
    refine v2Obs_if_mono h (fun _ h => ?_) (fun _ h => ?_)
    · exact v2Obs_if_mono h (fun _ h => v2Rd64_mono h fun _ _ h =>
        wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h => h) h) (fun _ h => h)
    · refine v2Rd64_mono h fun _ _ h => v2Wr64_mono h fun _ h => ?_
      refine wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
      refine wp5b_call_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
      exact v2Obs_if_mono h (fun _ h => v2Rd64_mono h fun _ _ h =>
        wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ => hOnRt2 _ _ _) h)
        (fun _ => hOnRt2 _ _ _)
  unfold v2IndDeclRecPass5c at h ⊢
  refine v2Rd64_mono h fun _ _ h => wp5b_call0_congr (fun _ => toG (by decide)) (fun _ h => ?_) h
  refine v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h => ?_
  refine wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ h => ?_) h
  refine v2Rd64_mono h fun _ _ h => wp5b_call0_congr (fun _ => toG (by decide)) (fun _ h => ?_) h
  exact v2Obs_if_mono h (fun _ h => v2Rd64_mono h fun _ _ h =>
    wp5b_call1_congr (fun _ => toG (by decide)) (fun _ _ => hOnCapp _ _ _) h)
    (fun _ => hOnCapp _ _ _)

private theorem wp5b_stage4Callees_tailEnv
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro))) :
    V2IndObsStage4Callees rt pool
      (wp5bTailEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hS4 := v2Obs_stage4Callees_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA
  rcases hS4 with ⟨hM, hA, _, hAdd, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    a14, a15, a16, a17, hAddAl⟩
  have hAddT : (wp5bTailEnv Γc).Has "lk_v2_ind_add_const" (v2IndAddConstSpec (wp5bTailEnv Γc)) := by
    intro xs m Q X hs
    rw [wp5bTailEnv_eq_of_not (by decide)]
    refine hAdd xs m Q X ?_
    rcases xs with ⟨st, ci, nm, ⟨⟩⟩
    dsimp only [v2IndAddConstSpec] at hs ⊢
    refine v2Rd64_mono hs fun _ _ h => v2Obs_if_mono h (fun _ h => h) (fun _ h => ?_)
    refine v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h => ?_
    exact wp5b_call1_congr (fun _ h' => by rwa [wp5bTailEnv_eq_of_not (by decide)] at h')
      (fun _ _ h => h) h
  refine ⟨wp5bTailEnv_postMono hM, wp5bTailEnv_all hA,
    (fun _ _ _ _ _ => by unfold wp5bTailEnv; rw [ite_eq_left (by decide)]; trivial),
    hAddT,
    wp5bTailEnv_has_of_not (by decide) a1, wp5bTailEnv_has_of_not (by decide) a2,
    wp5bTailEnv_has_of_not (by decide) a3, wp5bTailEnv_has_of_not (by decide) a4,
    wp5bTailEnv_has_of_not (by decide) a5, wp5bTailEnv_has_of_not (by decide) a6,
    wp5bTailEnv_has_of_not (by decide) a7, wp5bTailEnv_has_of_not (by decide) a8,
    wp5bTailEnv_has_of_not (by decide) a9, wp5bTailEnv_has_of_not (by decide) a10,
    wp5bTailEnv_has_of_not (by decide) a11, wp5bTailEnv_has_of_not (by decide) a12,
    wp5bTailEnv_has_of_not (by decide) a13, wp5bTailEnv_has_of_not (by decide) a14,
    wp5bTailEnv_has_of_not (by decide) a15, wp5bTailEnv_has_of_not (by decide) a16,
    wp5bTailEnv_has_of_not (by decide) a17,
    fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      wp5b_call1_congr (fun _ h => by rwa [wp5bTailEnv_eq_of_not (by decide)])
        (fun _ _ h => h) (hAddAl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)⟩

private theorem wp5b_pass5Callees_tailEnv
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool : BitVec 64} {lps : List LkName}
    {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isKB hasLEB : Bool} :
    V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors isKB hasLEB
      (wp5bTailEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) := by
  have hS4T := wp5b_stage4Callees_tailEnv deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA
  have hBase := v2Obs_pass5Callees_noFields_of_canon (env := env) (lkenv := lkenv) (rt := rt)
    (pool := pool) (lps := lps) (lkIt := lkIt) (params := params) (indices := indices)
    (resLvl := resLvl) (vCtors := []) (isKB := isKB) (hasLEB := hasLEB)
    deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA (fun _ h => nomatch h)
  rcases hBase with ⟨_, _, hConsLvl, hConsRule, hDecArr, hBuildR, hRecMk, hRecFin, hCinfoRec,
    _, hMkLoc, hInst, hMkAppN, hMkNm, hMkStr, hMkCd, hMkSort, hMkApp, hMkPi, _, hInfImp⟩
  exact ⟨hS4T,
    (fun _ _ _ _ _ => by unfold wp5bTailEnv; rw [ite_eq_left (by decide)]; trivial),
    wp5bTailEnv_has_of_not (by decide) hConsLvl,
    wp5bTailEnv_has_of_not (by decide) hConsRule,
    wp5bTailEnv_has_of_not (by decide) hDecArr,
    wp5bTailEnv_has_of_not (by decide) hBuildR,
    wp5bTailEnv_has_of_not (by decide) hRecMk,
    wp5bTailEnv_has_of_not (by decide) hRecFin,
    wp5bTailEnv_has_of_not (by decide) hCinfoRec,
    (fun _ _ _ _ _ => by unfold wp5bTailEnv; rw [ite_eq_left (by decide)]; trivial),
    wp5bTailEnv_has_of_not (by decide) hMkLoc,
    wp5bTailEnv_has_of_not (by decide) hInst,
    wp5bTailEnv_has_of_not (by decide) hMkAppN,
    wp5bTailEnv_has_of_not (by decide) hMkNm,
    wp5bTailEnv_has_of_not (by decide) hMkStr,
    wp5bTailEnv_has_of_not (by decide) hMkCd,
    wp5bTailEnv_has_of_not (by decide) hMkSort,
    wp5bTailEnv_has_of_not (by decide) hMkApp,
    wp5bTailEnv_has_of_not (by decide) hMkPi,
    (fun _ _ _ _ _ => by unfold wp5bTailEnv; rw [ite_eq_left (by decide)]; trivial),
    wp5bTailEnv_has_of_not (by decide) hInfImp⟩

private theorem wp5b_stage5Callees_tailEnv
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool : BitVec 64} {lps : List LkName}
    {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isKB hasLEB : Bool} :
    V2IndObsStage5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors isKB hasLEB
      (wp5bTailEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) := by
  have hP5 := wp5b_pass5Callees_tailEnv (env := env) (lkenv := lkenv) (rt := rt) (pool := pool)
    (lps := lps) (lkIt := lkIt) (params := params) (indices := indices) (resLvl := resLvl)
    (vCtors := vCtors) (isKB := isKB) (hasLEB := hasLEB) deps api hL2Sub ro hL1Le hB128
    hL1Wf hSemM hSemA
  refine ⟨hP5.1, hP5.2.1, hP5.2.2.1, hP5.2.2.2.1, hP5.2.2.2.2.1, hP5.2.2.2.2.2.1,
    hP5.2.2.2.2.2.2.1, hP5.2.2.2.2.2.2.2.1, hP5.2.2.2.2.2.2.2.2.1, ?_⟩
  intro st _ _ _ _ _ _ m4 Q hSt4 _ _
  rcases hSt4 with ⟨_, _, _, _, _, _, _, _, origTy, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPre4, _, _⟩
  have hm4 := hPre4.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndDeclareRecSpec
  refine ⟨rt, _, (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm4; fperm hm4),
    ⟨origTy, _, (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm4; fperm hm4),
      ⟨fun _ _ => False, by unfold wp5bTailEnv; rw [ite_eq_left (by decide)]; trivial,
       fun _ _ h => h.elim⟩⟩⟩

private theorem wp5b_inv_opt_add {H : LkHeapMap} {R R' : Bag} {p : BitVec 64}
    (hInv : v2HeapInv H (if p = 0#64 then R else rcAdd1 R p))
    (hEq : ∀ q, R' q = bagAdd (v2BagOfOptPtr p) R q) : v2HeapInv H R' := by
  have hB : (if p = 0#64 then R else rcAdd1 R p) = R' := by
    funext q; rw [hEq q]; by_cases hp : p = 0#64
    · rw [ite_eq_left hp, hp]; simp only [v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
    · rw [ite_eq_right hp]; simp only [rcAdd1, v2BagOfOptPtr, ite_eq_right hp, bagAdd, bagSingle]
      split <;> omega
  exact hB ▸ hInv

/-! ## 2. Public Zero-`hFieldBr` Pass-5c & Pass-5d Lifts on Real `sfV2IndCanonPreEnv` -/

public section

/-- Zero-`hFieldBr` compiled Pass-5d (`v2IndDeclRecAfterRecTy`) discharge directly on real
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` (reusing `v2Obs_declRecOnLps_walk` +
`v2Obs_buildRule_of_canon`!). -/
theorem v2ObsWire_declRecAfterRecTy_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn mC nMin tmpFv
      lparams origTy ctors elimLvl nIdxInit mMaj nAdd recTy : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm mCFid : LkName} {recTyE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hst192 : st + 192#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hnMinEq : nMin.toNat = lkIt.ctors.length) (hnMinLe : nMin.toNat ≤ 64)
    (hAddLt : nAdd.toNat < 68)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hminL : minors.length = 64)
    (htiL : ti.length = 16) (huiL : ui.length = 16) (hbuL : bu.length = 64)
    (huvL : uv.length = 64) (hvvL : vv.length = 64) (hxsL : xs.length = 32)
    (haddL : added.length = 68) (hrulL : rulesArr.length = 64)
    (hngB : ngC.toNat + lkIt.ctors.length * 20000 ≤ 0xFFFFFFFF)
    (hArOk : ∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hLps : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lparams)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ic)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hRn : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) rn)
    (hLvNe : lv ≠ 0#64) (hLv : LiveLevelsIn H lv (lps.map LkLevel.param))
    (hLvR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lv)
    (hMc : LiveExprIn H mC (.fvar mCFid))
    (hMcR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) mC)
    (hPar : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length),
      ∃ fid, LiveExprIn H (par[k]'hkl) (.fvar fid) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) (par[k]'hkl))
    (hMin : ∀ k (_hk : k < nMin.toNat) (hkl : k < minors.length),
      ∃ fid, LiveExprIn H (minors[k]'hkl) (.fvar fid) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) (minors[k]'hkl))
    (hRecTyNe : recTy ≠ 0#64) (hRecTy : LiveExprIn H recTy recTyE)
    (hElim :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      (hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H elimLvl .zero ∧
        TrExprS (vd.addIndTypes env) lkenv4 lps .empty recTyE (vd.recTypeExpr 0 vIt)) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl ∧
        TrExprS (vd.addIndTypes env) lkenv4 (uNm :: lps) .empty recTyE (vd.recTypeExpr 0 vIt)))
    (hKIff : (isK' ≠ 0#32) ↔ isKB = true) (hLEIff : (hasLE' ≠ 0#32) ↔ hasLEB = true)
    (hKeq : isKB = lkIt.isK) (hLEeq : hasLEB = lkIt.hasLargeElim)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
            idxArr added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m envData lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hOkQ : ∀ (lkenv5 : LkEnv) (m' : Mem 64),
      v2Stage6DeclOk env lkenv lkenv5 lps lkIt params indices resLvl vCtors hasLEB isKB →
      Q (0#32, ()) m') :
    v2IndDeclRecAfterRecTy (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      st rt Q recTy m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hCalT := wp5b_stage5Callees_tailEnv (env := env) (lkenv := lkenv) (rt := rt) (pool := pool)
    (lps := lps) (lkIt := lkIt) (params := params) (indices := indices) (resLvl := resLvl)
    (vCtors := vCtors) (isKB := isKB) (hasLEB := hasLEB) deps api hL2Sub ro hL1Le hB128
    hL1Wf hSemM hSemA
  have hCal' := hCalT
  rcases hCal' with ⟨hCal4, _, hConsLvl, _, _, _, _, _, _, _⟩
  rcases hCal4 with ⟨_, _, _, _, hInc, _, hIsSc, hTag, hGet, _, _, _, hConsNm, _, _, _, _, _, _,
    _, _, _⟩
  refine wp5b_afterRecTy_congr ?_
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)
  let Rall0 := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))
  have hLpsNe : lparams ≠ 0#64 := (v2_liveLps_liveObj hLps).1
  have hLvDb : ∀ u ∈ lps.map LkLevel.param, u.DepthBounded := fun u hu => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; exact Nat.zero_le _
  have goLps : ∀ {lpsR : List LkName} {H' : LkHeapMap} {rlps rlvls : BitVec 64} {m' : Mem 64},
      lpsR.Nodup →
      (let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
       let vd : VInductDecl :=
         { uvars := lps.length, params := params, types := [vIt], level := resLvl
         , largeElim := hasLEB, isK := isKB }
       vd.recUvars = lpsR.length) →
      (let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
       let vd : VInductDecl :=
         { uvars := lps.length, params := params, types := [vIt], level := resLvl
         , largeElim := hasLEB, isK := isKB }
       TrExprS (vd.addIndTypes env) lkenv4 lpsR .empty recTyE (vd.recTypeExpr 0 vIt)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H' →
      (rlps = 0#64 ∨ LiveLpsIn H' rlps lpsR) →
      (rlvls = 0#64 ∨ (LiveLevelsIn H' rlvls (lpsR.map LkLevel.param) ∧
        ∀ u ∈ lpsR.map LkLevel.param, u.DepthBounded)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teC H' ext envData td lctxN
        (bagAdd (v2BagOfOptPtr rlvls) (bagAdd (v2BagOfOptPtr rlps)
          (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
              idxArr added rulesArr F))) m' →
      v2IndDeclRecOnLps (wp5bTailEnv Γc) st rt recTy Q rlps rlvls m' := by
    intro lpsR H' rlps rlvls m' hNdR hUvarsR hTrR hLe0' hRLps hRLvls hPre'
    have hLeK : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H' :=
      hLe0'.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hAl' := v2Obs_al_of_tcPre hPre hPre'
      (hLe0'.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
    exact v2Obs_declRecOnLps_walk hCalT hSem4 hst192 hst2480 hnpLe hniLe hnMinEq hnMinLe hAddLt
      hparL htaL hminL htiL huiL hbuL huvL hvvL hxsL haddL hrulL hngB hArOk hNdR hUvarsR hTrR
      hKIff hLEIff hKeq hLEeq hHook
      (liveNameIn_mono_on hLeK (heapClosed_reach H _) hIndNmR hIndNm)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeK (fun _ hq => TwoZoneReach.root hq)
        indName hIndNmR)
      (liveExprIn_mono_on hLeK (heapClosed_reach H _) hIcR hIc)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeK (fun _ hq => TwoZoneReach.root hq)
        ic hIcR)
      (v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
        hLeK (heapClosed_reach H _)
        (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLeK (heapClosed_reach H _) hq)
        hCtorsR hCtors)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeK (fun _ hq => TwoZoneReach.root hq)
        ctors hCtorsR)
      (liveNameIn_mono_on hLeK (heapClosed_reach H _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx
        simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
        simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
      (liveNameIn_mono_on hLeK (heapClosed_reach H _) hRnR hRn)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeK (fun _ hq => TwoZoneReach.root hq)
        rn hRnR)
      (liveExprIn_mono_on hLeK (heapClosed_reach H _) hMcR hMc)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeK (fun _ hq => TwoZoneReach.root hq)
        mC hMcR)
      (fun j hj hjl => let ⟨fid, h1, h2⟩ := hPar j hj hjl
        ⟨fid, liveExprIn_mono_on hLeK (heapClosed_reach H _) h2 h1,
          heapReach_mono_leOn_sub (heapClosed_reach H _) hLeK (fun _ hq => TwoZoneReach.root hq)
            _ h2⟩)
      (fun j hj hjl => let ⟨fid, h1, h2⟩ := hMin j hj hjl
        ⟨fid, liveExprIn_mono_on hLeK (heapClosed_reach H _) h2 h1,
          heapReach_mono_leOn_sub (heapClosed_reach H _) hLeK (fun _ hq => TwoZoneReach.root hq)
            _ h2⟩)
      hRecTyNe (liveExprIn_mono_on hLe0' (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRecTyNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hRecTy)
      hRLps hRLvls hPre' hAl' hErrQ hOkQ
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndDeclRecAfterRecTy
  refine ⟨elimLvl, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm0; fperm hm0, ?_⟩
  dsimp only
  rcases hElim with ⟨hLEf, rfl, _, hTr0⟩ | ⟨hLEt, uNm, huNin, hElP, hElR, hTr1⟩
  · refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 1#32 ∧ m1 = m) hIsSc
      (by dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
          exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_left (by decide)]
    refine ⟨lparams, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm0; fperm hm0, ?_⟩
    dsimp only
    have hLpsRa : HeapReach H (rcSupp Rall0) lparams :=
      heapReach_mono_roots (fun q hq => by simp only [Rall0, rcSupp, bagAdd] at hq ⊢; omega) hLpsR
    refine ⟨_, v2_pos_inc_step hInc hLpsNe hPre (v2_liveLps_liveObj hLps).2
        (Or.inr (Or.inr hLpsRa)) fun m1 hLe01 hPre1 => ?_, fun _ _ h => h⟩
    let H1 := H.incAtN lparams 1
    refine ⟨lparams, _, by
        have hm := hPre1.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm,
      ⟨lv, _, by
        have hm := hPre1.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩⟩
    dsimp only
    have hLv1 := liveLevelsIn_mono_on hLe01 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLvR) hLv
    have hLvR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) lv :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq => TwoZoneReach.root hq)
          lv (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLvR))
    refine ⟨_, v2_pos_inc_step hInc hLvNe hPre1 (v2_liveLevels_liveObj hLv1).2
        (Or.inr (Or.inr hLvR1)) fun m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
    let H2 := H1.incAtN lv 1
    have hLe02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H2 :=
      LkHeapLeOn.trans hLe01 (hLe12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
    have hLe02_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H2 :=
      hLe02.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    refine ⟨lv, _, by
        have hm := hPre2.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩
    dsimp only
    exact goLps hSem4.1.1 (by simp [VInductDecl.recUvars, hLEf]) hTr0 hLe02
      (Or.inr (liveLpsIn_mono_on hLe02_k (heapClosed_reach H _) hLpsR hLps))
      (Or.inr ⟨liveLevelsIn_mono_on hLe02_k (heapClosed_reach H _) hLvR hLv, hLvDb⟩) hPre2
  · rcases hElP with ⟨pid, hcEl, hPidL⟩
    have hLh0 : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        _) m) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcEl.2.1]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_right (by decide)]
    refine ⟨elimLvl, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm0; fperm hm0, ?_⟩
    dsimp only
    obtain ⟨hdr, _, htag, _, _, hmHdr⟩ := liveCtor_sep hLh0 hcEl
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun t m2 => t = 4#32 ∧ m2 = m) hTag
      (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcEl.2.1]; decide)]
          exact ⟨hdr, _, by fperm hmHdr, by
            apply BitVec.eq_of_toNat_eq; simp [htag], rfl⟩)) fun t m2 ⟨ht, hm2⟩ => ?_
    cases ht; cases hm2; rw [ite_eq_right (by decide)]
    refine ⟨elimLvl, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm0; fperm hm0, ?_⟩
    dsimp only
    have ⟨hePid, _, _, hGetPid⟩ := v2_ctor_obj_cell64 (rt := rt) hcEl (k := 0) (by simp) (by simp)
    refine v2Obs_call1_of_has hGet (hGetPid (by decide) m hLh0 _ _ ?_)
    have hPidNe : pid ≠ 0#64 := v2_pos_liveName_ne_zero hPidL
    have hPidR : HeapReach H (rcSupp Rkeep) pid := TwoZoneReach.step hElR hePid
    have hPidRa : HeapReach H (rcSupp Rall0) pid :=
      heapReach_mono_roots (fun q hq => by simp only [Rall0, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        hPidR
    refine ⟨_, v2_pos_inc_step hInc hPidNe hPre (v2_liveName_liveObj hPidL)
        (Or.inr (Or.inr hPidRa)) fun m1 hLe01 hPre1 => ?_, fun _ _ h => h⟩
    let H1 := H.incAtN pid 1
    refine ⟨lparams, _, by
        have hm := hPre1.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩
    dsimp only
    have hLps1 := liveLpsIn_mono_on hLe01 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsR) hLps
    have hLpsR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr pid) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) lparams :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq => TwoZoneReach.root hq)
          lparams (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsR))
    refine ⟨_, v2_pos_inc_step hInc hLpsNe hPre1 (v2_liveLps_liveObj hLps1).2
        (Or.inr (Or.inr hLpsR1)) fun m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
    let H2 := H1.incAtN lparams 1
    have hLe02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H2 :=
      LkHeapLeOn.trans hLe01 (hLe12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
    refine ⟨lparams, _, by
        have hm := hPre2.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩
    dsimp only
    have hInvC1 : v2HeapInv H2 (rcAdd1 (rcAdd1 Rall0 pid) lparams) := by
      have hEq : rcAdd1 (rcAdd1 Rall0 pid) lparams =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr pid)
              (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) := by
        funext q; simp only [Rall0, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hPidNe, ite_eq_right hLpsNe]; simp only [bagSingle]
        split <;> split <;> omega
      exact hEq ▸ hPre2.2.2.2.2.2.2.2.2.1
    refine v2Obs_call1_of_has hConsNm ⟨H2, ext, Rall0, uNm, lps,
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln teC H2 ext envData td
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
              idxArr added rulesArr F))),
      hInvC1, hPre2.2.2.2.2.2.2.2.2.2.2.1,
      liveNameIn_mono_on hLe02 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hPidR) hPidL,
      liveLpsIn_mono_on hLe02 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hLpsR) hLps,
      hPre2.2.2.2.2.2.2.2.2.2.2.2, fun rlps H3 m3 hLe23 hInv3 hRlpsL hm3 => ?_⟩
    dsimp only
    have hLe03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H3 :=
      LkHeapLeOn.trans hLe02 (hLe23.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rall0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
    have hInv3' : v2HeapInv H3 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) :=
      wp5b_inv_opt_add hInv3 fun q => by simp only [Rall0, bagAdd]; omega
    have hPre3 := v2_cc_tcPre_of_baseStep (restBase := bagAdd (v2BagOfOptPtr recTy)
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) hPre2 hLe23 hInv3' hm3
    refine ⟨elimLvl, _, by
        have hm := hPre3.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩
    dsimp only
    have hEl3 : LiveLevelIn H3 elimLvl (.param uNm) :=
      liveLevelIn_mono_on hLe03 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hElR)
        ⟨pid, hcEl, hPidL⟩
    have hElR3 : HeapReach H3 (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) elimLvl :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03 (fun _ hq => TwoZoneReach.root hq)
          elimLvl (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hElR))
    refine ⟨_, v2_pos_inc_step hInc hcEl.1 hPre3 (v2_liveLevel_liveObj hEl3).2
        (Or.inr (Or.inr hElR3)) fun m4 hLe34 hPre4 => ?_, fun _ _ h => h⟩
    let H4 := H3.incAtN elimLvl 1
    refine ⟨lv, _, by
        have hm := hPre4.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩
    dsimp only
    have hLe04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H4 :=
      LkHeapLeOn.trans hLe03 (hLe34.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
    have hLv4 := liveLevelsIn_mono_on hLe04 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLvR) hLv
    have hLvR4 : HeapReach H4 (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))))) lv :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04 (fun _ hq => TwoZoneReach.root hq)
          lv (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLvR))
    refine ⟨_, v2_pos_inc_step hInc hLvNe hPre4 (v2_liveLevels_liveObj hLv4).2
        (Or.inr (Or.inr hLvR4)) fun m5 hLe45 hPre5 => ?_, fun _ _ h => h⟩
    let H5 := H4.incAtN lv 1
    have hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H5 :=
      LkHeapLeOn.trans hLe04 (hLe45.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
    refine ⟨elimLvl, _, by
        have hm := hPre5.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm,
      ⟨lv, _, by
        have hm := hPre5.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩⟩
    dsimp only
    let Rcons2 := bagAdd (v2BagOfOptPtr rlps) Rall0
    have hInvC2 : v2HeapInv H5 (rcAdd1 (rcAdd1 Rcons2 elimLvl) lv) := by
      have hEq : rcAdd1 (rcAdd1 Rcons2 elimLvl) lv =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr lv) (bagAdd (v2BagOfOptPtr elimLvl)
              (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
                (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) := by
        funext q; simp only [Rcons2, Rall0, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hcEl.1, ite_eq_right hLvNe]; simp only [bagSingle]
        split <;> split <;> omega
      exact hEq ▸ hPre5.2.2.2.2.2.2.2.2.1
    refine v2Obs_call1_of_has hConsLvl ⟨H5, ext, Rcons2, .param uNm, lps.map LkLevel.param,
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln teC H5 ext envData td
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
              idxArr added rulesArr F))),
      hInvC2, hPre5.2.2.2.2.2.2.2.2.2.2.1,
      liveLevelIn_mono_on hLe05 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hElR)
        ⟨pid, hcEl, hPidL⟩,
      liveLevelsIn_mono_on hLe05 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLvR)
        hLv,
      hPre5.2.2.2.2.2.2.2.2.2.2.2, fun rlvls H6 m6 hLe56 hInv6 hRlvlsL hm6 => ?_⟩
    dsimp only
    have hLe36 : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) H3 H6 :=
      LkHeapLeOn.trans hLe34 (LkHeapLeOn.trans
        (hLe45.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe34
            (fun _ hq => TwoZoneReach.root hq) p hp))
        (hLe56.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rcons2, Rall0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H3 _) (LkHeapLeOn.trans hLe34
            (hLe45.anti fun p' hp' => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe34
                (fun _ hq => TwoZoneReach.root hq) p' hp')))
            (fun _ hq => TwoZoneReach.root hq) p hp)))
    have hLe06 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H6 :=
      LkHeapLeOn.trans hLe05 (hLe56.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rcons2, Rall0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
    have hInv6' : v2HeapInv H6 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rlvls) (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) :=
      wp5b_inv_opt_add hInv6 fun q => by simp only [Rcons2, Rall0, bagAdd]; omega
    have hPre6 := v2_cc_tcPre_of_baseStep (restBase := bagAdd (v2BagOfOptPtr rlps)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))) hPre5
      (hLe56.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rcons2, Rall0, rcSupp, bagAdd] at hq ⊢; omega) hp) hInv6' hm6
    exact goLps (List.nodup_cons.mpr ⟨huNin, hSem4.1.1⟩) (by simp [VInductDecl.recUvars, hLEt])
      hTr1 hLe06
      (by by_cases hr0 : rlps = 0#64
          · exact Or.inl hr0
          · exact Or.inr (liveLpsIn_mono_on hLe36 (heapClosed_reach H3 _) (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hr0]
              simp only [bagSingle, ↓reduceIte]; omega)) (hRlpsL hr0)))
      (by by_cases hr0 : rlvls = 0#64
          · exact Or.inl hr0
          · refine Or.inr ⟨hRlvlsL hr0, fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact Nat.zero_le _
            · exact hLvDb u hu') hPre6

/-- Zero-`hFieldBr` compiled Pass-5c (`v2IndDeclRecPass5c`) discharge directly on real
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` (reusing `v2Obs_pass5c_recTy_walk`!). -/
theorem v2ObsWire_pass5c_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn mC nMin tmpFv
      lparams origTy ctors elimLvl mMaj nAdd : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool}
    {parFids idxFids minFids : List LkName} {mCFid majFid : LkName}
    {parDomEs idxDomEs minDomEs : List LkExpr} {elimU : LkLevel}
    {dCty1 dCty2 : List (LkName × LkExpr × LkBinderInfo)}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16) (hnMinLe : nMin.toNat ≤ 64)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hMinEq : nMin.toNat = vCtors.length)
    (hparL : par.length = 16) (hminL : minors.length = 64) (hidxL : idxArr.length = 16)
    (hParFL : parFids.length = params.length) (hParDL : parDomEs.length = params.length)
    (hIdxFL : idxFids.length = indices.length) (hIdxDL : idxDomEs.length = indices.length)
    (hMinFL : minFids.length = vCtors.length) (hMinDL : minDomEs.length = vCtors.length)
    (hAllNd : (parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid]).Nodup)
    (hNdL : v2ObsLctxNoDup H lctxN)
    (hDC1 : dCty1.length = 1 ∧ ∀ (h0 : 0 < dCty1.length),
      (dCty1[0]'h0).2.1 = v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        ((parFids ++ idxFids).map LkExpr.fvar))
    (hDC2 : dCty2.length = idxDomEs.length ∧
      ∀ k (hkd : k < dCty2.length) (hki : k < idxDomEs.length),
      (dCty2[k]'hkd).2.1 = idxDomEs[k]'hki)
    (hMc : LiveExprIn H mC (.fvar mCFid))
    (hMcTy : v2ObsLctxFvarTy H lctxN mCFid
      (v2ObsMkPiReal idxFids dCty2 (v2ObsMkPiReal [majFid] dCty1 (.sort elimU))))
    (hMcR : HeapReach H (rcSupp Rbase) mC)
    (hMaj : LiveExprIn H mMaj (.fvar majFid))
    (hMajTy : v2ObsLctxFvarTy H lctxN majFid
      (v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        ((parFids ++ idxFids).map LkExpr.fvar)))
    (hMajR : HeapReach H (rcSupp Rbase) mMaj)
    (hPar : ∀ k (hk : k < nparams.toNat) (hkl : k < par.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (parFids[k]'(by omega)) (parDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (par[k]'hkl))
    (hIdx : ∀ k (hk : k < nindices.toNat) (hkl : k < idxArr.length),
      LiveExprIn H (idxArr[k]'hkl) (.fvar (idxFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (idxFids[k]'(by omega)) (idxDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (idxArr[k]'hkl))
    (hMin : ∀ j (hj : j < nMin.toNat) (hjl : j < minors.length),
      LiveExprIn H (minors[j]'hjl) (.fvar (minFids[j]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (minFids[j]'(by omega)) (minDomEs[j]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (minors[j]'hjl))
    (hElim : (hasLEB = false ∧ lpsRec = lps ∧ elimU = .zero ∧ elimLvl = 1#64 ∧
        LiveLevelIn H elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps ∧ elimU = .param uNm ∧
        LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl))
    (hParTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      ∀ k (_hkf : k < parFids.length) (hkd : k < parDomEs.length) (hkp : k < paramsRec.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams .empty (parFids.take k) (paramsRec.take k))
          (parDomEs[k]'hkd) (paramsRec[k]'hkp))
    (hIdxTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let idxsRec := indices.map vd.shiftRec
      ∀ j (_hjf : j < idxFids.length) (hjd : j < idxDomEs.length) (hji : j < idxsRec.length),
        (idxDomEs[j]'hjd).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
            (idxFids.take j) (idxsRec.take j))
          (idxDomEs[j]'hjd) (idxsRec[j]'hji))
    (hMinTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δ2 := (v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid) (vd.motiveBase vIt)
      ∀ j (_hjf : j < minFids.length) (hjd : j < minDomEs.length) (hjm : j < vd.minorTele.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δ2 (minFids.take j) (vd.minorTele.take j))
          (minDomEs[j]'hjd) (vd.minorTele[j]'hjm))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) Rbase)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
            idxArr added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfter : ∀ (tmpFv' recTy : BitVec 64) (H' : LkHeapMap) (recTyE : LkExpr) (m' : Mem 64),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbase)))) H H' →
      recTy ≠ 0#64 → LiveExprIn H' recTy recTyE →
      ((hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H' elimLvl .zero ∧
        TrExprS (vd.addIndTypes env) lkenv4 lps .empty recTyE (vd.recTypeExpr 0 vIt)) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H' elimLvl (.param uNm) ∧
        HeapReach H' (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl ∧
        TrExprS (vd.addIndTypes env) lkenv4 (uNm :: lps) .empty recTyE (vd.recTypeExpr 0 vIt))) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teC H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn mC nMin tmpFv' minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
              idxArr added rulesArr F))) m' →
      V2IndObsEnvTableAligned m' ed lkenv4 →
      v2IndDeclRecAfterRecTy (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        st rt Q recTy m') :
    v2IndDeclRecPass5c (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt Q m := by
  have hP5T := wp5b_pass5Callees_tailEnv (env := env) (lkenv := lkenv) (rt := rt) (pool := pool)
    (lps := lps) (lkIt := lkIt) (params := params) (indices := indices) (resLvl := resLvl)
    (vCtors := vCtors) (isKB := isKB) (hasLEB := hasLEB) deps api hL2Sub ro hL1Le hB128
    hL1Wf hSemM hSemA
  have hLiftA : ∀ {recTy : BitVec 64} {m' : Mem 64},
      v2IndDeclRecAfterRecTy (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        st rt Q recTy m' →
      v2IndDeclRecAfterRecTy (wp5bTailEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
        st rt Q recTy m' := by
    intro recTy m' hG
    have hSub : ∀ g as bs xs mx Qx Xx,
        sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro g as bs xs mx Qx Xx →
        wp5bTailEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) g as bs xs mx Qx Xx := by
      intro g as bs xs mx Qx Xx hg; unfold wp5bTailEnv
      by_cases hs : wp5bTailSkip g = true
      · rw [ite_eq_left hs]; trivial
      · rw [ite_eq_right hs]; exact hg
    have hFinishL : ∀ rl rules mx,
        v2IndDeclRecFinish (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt recTy rl Q
          rules mx →
        v2IndDeclRecFinish (wp5bTailEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) st rt
          recTy rl Q rules mx := fun _ _ _ h => by
      unfold v2IndDeclRecFinish at h ⊢
      have hS := fun {f as bs xs mx Qx Xx} h => hSub f as bs xs mx Qx Xx h
      refine v2Rd64_mono h fun _ _ h => wp5b_call0_congr (fun _ => hS) (fun _ h => ?_) h
      refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
      refine wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
      refine v2Obs_if_mono h (fun _ h => ?_) (fun _ h => ?_)
      · exact wp5b_call_congr (fun _ => hS) (fun _ _ h =>
          wp5b_call_congr (fun _ => hS) (fun _ _ h =>
            wp5b_call_congr (fun _ => hS) (fun _ _ h => h) h) h) h
      · refine v2Rd64_mono h fun _ _ h => wp5b_call0_congr (fun _ => hS) (fun _ h => ?_) h
        refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
        refine v2Obs_if_mono h (fun _ h => ?_) (fun _ h => ?_)
        · exact wp5b_call_congr (fun _ => hS) (fun _ _ h =>
            wp5b_call_congr (fun _ => hS) (fun _ _ h => h) h) h
        · refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
          refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
          refine wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
          refine wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
          refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
          refine v2Rd32_mono h fun _ _ h => wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
          refine v2Obs_if_mono h (fun _ h => h) (fun _ h => ?_)
          refine wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
          refine v2Obs_if_mono h (fun _ h => h) (fun _ h => ?_)
          refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
          exact wp5b_call_congr (fun _ => hS) (fun _ _ h => h) h
    have hConsL : ∀ rl (onD1 onD2 : BitVec 64 → Mem 64 → Prop), (∀ r mx, onD1 r mx → onD2 r mx) →
        ∀ k rj rules mx,
          v2IndDeclRecRulesConsLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt recTy
            rl onD1 Q k rj rules mx →
          v2IndDeclRecRulesConsLoop
            (wp5bTailEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
            st rt recTy rl onD2 Q k rj rules mx := by
      have hS := fun {f as bs xs mx Qx Xx} h => hSub f as bs xs mx Qx Xx h
      intro rl onD1 onD2 hd k; induction k with
      | zero => intro _ _ _ ⟨h1, h2⟩; exact ⟨h1, hd _ _ h2⟩
      | succ k ih =>
        intro _ _ _ h; unfold v2IndDeclRecRulesConsLoop at h ⊢
        refine v2Obs_if_mono h (fun _ h => ?_) (fun _ h => hd _ _ h)
        refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
        refine v2Wr64_mono h fun _ h => v2Obs_if_mono h (fun _ h => ?_) (fun _ h => ih _ _ _ h)
        exact wp5b_call_congr (fun _ => hS) (fun _ _ h =>
          wp5b_call_congr (fun _ => hS) (fun _ _ h =>
            wp5b_call_congr (fun _ => hS) (fun _ _ h => h) h) h) h
    have hBuildL : ∀ rl rlv (onD1 onD2 : BitVec 64 → Mem 64 → Prop),
        (∀ c mx, onD1 c mx → onD2 c mx) → ∀ k cs cidx mx,
          v2IndDeclRecRulesBuildLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt recTy
            rl rlv onD1 Q k cs cidx mx →
          v2IndDeclRecRulesBuildLoop
            (wp5bTailEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
            st rt recTy rl rlv onD2 Q k cs cidx mx := by
      have hS := fun {f as bs xs mx Qx Xx} h => hSub f as bs xs mx Qx Xx h
      intro rl rlv onD1 onD2 hd k; induction k with
      | zero =>
        intro _ _ _ h
        exact wp5b_call1_congr (fun _ => hS) (fun _ _ ⟨h1, h2⟩ => ⟨h1, hd _ _ h2⟩) h
      | succ k ih =>
        intro _ _ _ h; unfold v2IndDeclRecRulesBuildLoop at h ⊢
        refine wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
        refine v2Obs_if_mono h (fun _ h => hd _ _ h) (fun _ h => ?_)
        refine wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
        refine wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
        refine v2Obs_if_mono h (fun _ h => ?_) (fun _ h => ?_)
        · exact wp5b_call_congr (fun _ => hS) (fun _ _ h =>
            wp5b_call_congr (fun _ => hS) (fun _ _ h =>
              wp5b_call_congr (fun _ => hS) (fun _ _ h =>
                wp5b_call_congr (fun _ => hS) (fun _ _ h => h) h) h) h) h
        · exact v2Wr64_mono h fun _ h =>
            wp5b_call1_congr (fun _ => hS) (fun _ _ h => ih _ _ _ h) h
    have hOnLpsL : ∀ rl rlv mx,
        v2IndDeclRecOnLps (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt recTy Q rl rlv
          mx →
        v2IndDeclRecOnLps (wp5bTailEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) st rt
          recTy Q rl rlv mx := fun _ _ _ h => by
      have hS := fun {f as bs xs mx Qx Xx} h => hSub f as bs xs mx Qx Xx h
      unfold v2IndDeclRecOnLps at h ⊢
      refine v2Obs_if_mono h (fun _ h => ?_) (fun _ h => ?_)
      · exact wp5b_call_congr (fun _ => hS) (fun _ _ h =>
          wp5b_decOpt_congr (fun _ => hS) (fun _ h =>
            wp5b_decOpt_congr (fun _ => hS) (fun _ h => h) h) h) h
      · refine wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
        refine v2Rd32_mono h fun _ _ h => v2Obs_if_mono h (fun _ h => ?_) (fun _ h => ?_)
        · refine v2Rd64_mono h fun _ _ ⟨kb, hkb⟩ => ⟨kb, ?_⟩
          exact hBuildL _ _ _ _ (fun _ _ h =>
            wp5b_call_congr (fun _ => hS) (fun _ _ ⟨kc, hkc⟩ =>
              ⟨kc, hConsL _ _ _ (fun _ _ => hFinishL _ _ _) kc _ _ _ hkc⟩) h) kb _ _ _ hkb
        · exact wp5b_call_congr (fun _ => hS) (fun _ _ => hFinishL _ _ _) h
    have hNonPL : ∀ mN,
        v2Rd64 (st + 40#64) (fun lps1 =>
          v2Call0 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) "lk_inc" [i64] (lps1, ())
            fun m1 => v2Rd64 (st + 40#64) (fun lps2 =>
              v2Rd64 (st + 96#64) (fun lvls1 =>
                v2Call0 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) "lk_inc" [i64]
                  (lvls1, ()) fun m2 => v2Rd64 (st + 96#64) (fun lvls2 =>
                    v2IndDeclRecOnLps (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
                      recTy Q lps2 lvls2) m2)) m1) mN →
        v2Rd64 (st + 40#64) (fun lps1 =>
          v2Call0 (wp5bTailEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) "lk_inc" [i64]
            (lps1, ()) fun m1 => v2Rd64 (st + 40#64) (fun lps2 =>
              v2Rd64 (st + 96#64) (fun lvls1 =>
                v2Call0 (wp5bTailEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) "lk_inc"
                  [i64] (lvls1, ()) fun m2 => v2Rd64 (st + 96#64) (fun lvls2 =>
                    v2IndDeclRecOnLps (wp5bTailEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod
                      semL2Plain ro)) st rt recTy Q lps2 lvls2) m2)) m1) mN := fun _ h =>
      v2Rd64_mono h fun _ _ h => wp5b_call0_congr (fun _ => hSub _ _ _ _ _ _ _) (fun _ h =>
        v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h =>
          wp5b_call0_congr (fun _ => hSub _ _ _ _ _ _ _) (fun _ h =>
            v2Rd64_mono h fun _ _ => hOnLpsL _ _ _) h) h
    have hS := fun {f as bs xs mx Qx Xx} h => hSub f as bs xs mx Qx Xx h
    unfold v2IndDeclRecAfterRecTy at hG ⊢
    refine v2Rd64_mono hG fun _ _ h => wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
    refine v2Obs_if_mono h (fun _ => hNonPL _) (fun _ h => ?_)
    refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
    refine v2Obs_if_mono h (fun _ => hNonPL _) (fun _ h => ?_)
    refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
    refine wp5b_call0_congr (fun _ => hS) (fun _ h => ?_) h
    refine v2Rd64_mono h fun _ _ h => wp5b_call0_congr (fun _ => hS) (fun _ h => ?_) h
    refine v2Rd64_mono h fun _ _ h => wp5b_call1_congr (fun _ => hS) (fun _ _ h => ?_) h
    refine v2Rd64_mono h fun _ _ h => wp5b_call0_congr (fun _ => hS) (fun _ h => ?_) h
    refine v2Rd64_mono h fun _ _ h => wp5b_call0_congr (fun _ => hS) (fun _ h => ?_) h
    refine v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h => ?_
    exact wp5b_call1_congr (fun _ => hS) (fun _ _ => hOnLpsL _ _ _) h
  exact wp5b_pass5c_congr
    (v2Obs_pass5c_recTy_walk hP5T hSem4 hEnvIndCl hnpLe hniLe hnMinLe hParEq hIdxEq hMinEq
      hparL hminL hidxL hParFL hParDL hIdxFL hIdxDL hMinFL hMinDL hAllNd hNdL hDC1 hDC2
      hMc hMcTy hMcR hMaj hMajTy hMajR hPar hIdx hMin hElim hParTr hIdxTr hMinTr hPre hAl
      hErrQ fun tmpFv' recTy H' recTyE m' h1 h2 h3 h4 h5 h6 =>
        hLiftA (hAfter tmpFv' recTy H' recTyE m' h1 h2 h3 h4 h5 h6))

/-! ## 3. Zero-`hFieldBr` Pass-5b Minors Loop Walk (`v2Obs_buildMinorInert_of_canon`) -/

private theorem wp5b_minors_nodup_append {α : Type} {a b c : List α} {x : α}
    (hNd : (a ++ b ++ c).Nodup) (hx : x ∉ a ++ b ++ c) :
    (a ++ (b ++ [x]) ++ c).Nodup := by
  have hPerm : (a ++ (b ++ [x]) ++ c).Perm (x :: (a ++ b ++ c)) := by
    have h1 : a ++ (b ++ [x]) ++ c = (a ++ b) ++ x :: c := by simp [List.append_assoc]
    rw [h1]; exact List.perm_middle
  exact hPerm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hx, hNd⟩)

private theorem wp5b_minors_mem_old {α : Type} {a b c : List α} {x f : α}
    (hf : f ∈ a ++ (b ++ [x]) ++ c) (hne : f ≠ x) : f ∈ a ++ b ++ c := by
  simp only [List.mem_append, List.mem_singleton] at hf ⊢
  rcases hf with ((h1 | (h2 | h3)) | h4)
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h2)
  · exact absurd h3 hne
  · exact Or.inr h4

private theorem wp5b_minors_liftBaseE {H H' : LkHeapMap} {ed : LkDecodeEnvData}
    {lh lh' ngPfx : BitVec 64} {lctxN lctxN' : List (BitVec 64)} {Rbase Rbig : Bag}
    (hL0 : LiveLctxChainMemSafe H lctxN lh) (hPush : lctxN' = lh' :: lctxN)
    (hL1 : LiveLctxChainMemSafe H' lctxN' lh')
    (hSub : ∀ q, Rbase q ≤ Rbig q)
    (hLe : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbig)))) H H') :
    ∀ p, HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbase))) p →
      HeapReach H' (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh' ngPfx Rbase))) p := by
  intro p hp
  have hSw : ∀ (x : BitVec 64), bagAdd ed.bag (v2ObsRecRkeep x ngPfx Rbase) =
      bagAdd (v2BagOfOptPtr x) (bagAdd ed.bag (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) :=
    fun x => by funext q; simp only [v2ObsRecRkeep, bagAdd]; omega
  rw [hSw lh']
  exact v2Obs_p5_lift_lctx_push (fun _ hq => hq) hL0 hPush hL1
    (hSw lh ▸ hLe.anti fun p' hp' => heapReach_mono_roots
      (fun q hq => by have := hSub q; simp only [v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp')
    p (hSw lh ▸ hp)

/-- **Zero-`hFieldBr` Pass-5b Minors Loop (`v2ObsWire_pass5b_minorsLoop_walk`):**
constructively walks `v2IndDeclRecMinorsLoop` across ALL constructors `c ∈ lkIt.ctors` directly on
real compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` using MR 200's
`v2Obs_buildMinorInert_of_canon` (NO `hFieldBr`, NO `hSync`, NO semantic TC hypotheses!), threading
`v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`, and `v2ObsTcCachesReadyAt` across every constructor! -/
theorem v2ObsWire_pass5b_minorsLoop_walk
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw nparams indName ic ngPfx nindices lv rn mC tmpFv
      lparams origTy ctors elimLvl mMaj nAdd ihStr : BitVec 64}
    {isK' hasLE' : BitVec 32}
    {par idxArr added rulesArr : List (BitVec 64)}
    {ed : LkDecodeEnvData} {Rbase : Bag}
    {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm mCFid majFid : LkName}
    {parFids idxFids : List LkName} {ihBs : List UInt8}
    {F : Mem 64 → Prop} {Q : Post [i32]}
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed)
    (hClean4 : v2ObsCtorFieldsClean lkenv4 lkIt = true)
    (hNonZ : lkNameToVName lkIt.name ≠ vNameNatZero)
    (hNonS : lkNameToVName lkIt.name ≠ vNameNatSucc)
    (hNonStr : lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hPosAll :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      ∀ vC ∈ vCtors, ∀ k (hk : k < vC.fields.length), vd.IsPosField k (vC.fields[k]'hk))
    (hVCLen : vCtors.length = lkIt.ctors.length) (hst192 : st + 192#64 ≠ 0#64)
    (hst2352 : st + 2352#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hParFL : parFids.length = params.length)
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (hctLe : lkIt.ctors.length ≤ 64) (hparL : par.length = 16)
    (hArOk : ∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m') :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    let paramsRec := params.map vd.shiftRec
    let Δ2 := (v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid) (vd.motiveBase vIt)
    ∀ (k : Nat) (csP nMin ngC lh ln : BitVec 64) (teC : BitVec 32)
      (ta minors ti ui bu uv vv xs lctxN : List (BitVec 64))
      (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
      (remCs : List LkConstructor) (minFids : List LkName) (minDomEs : List LkExpr)
      (m : Mem 64) (onDone : Mem 64 → Prop),
      k = remCs.length →
      remCs = lkIt.ctors.drop nMin.toNat →
      nMin.toNat + remCs.length = lkIt.ctors.length →
      minFids.length = nMin.toNat → minDomEs.length = nMin.toNat →
      (∀ f ∈ parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid],
        ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE) →
      (parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid]).Nodup →
      (∀ j (_hjf : j < minFids.length) (hjd : j < minDomEs.length) (hjm : j < vd.minorTele.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δ2 (minFids.take j) (vd.minorTele.take j))
          (minDomEs[j]'hjd) (vd.minorTele[j]'hjm)) →
      ta.length = 32 → minors.length = 64 → ti.length = 16 → ui.length = 16 →
      bu.length = 64 → uv.length = 64 → vv.length = 64 → xs.length = 32 →
      ngC.toNat + remCs.length * 20000 + lkIt.ctors.length * 20000 ≤ 0xFFFFFFFF →
      LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty) remCs csP →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) csP →
      LiveStrIn H ihStr ihBs →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) ihStr →
      LiveNameIn H indName lkIt.name →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) indName →
      LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) ic →
      LiveLevelsIn H lv (lps.map LkLevel.param) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) lv →
      LiveExprIn H mC (.fvar mCFid) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) mC →
      LiveNameIn H ngPfx pfxNm →
      v2ObsEnvSlotsMatch H ed lkenv4 → v2ObsLctxAllCdecl H lctxN →
      v2ObsLctxFreshAt pfxNm ngC H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsTcCachesReadyAt pfxNm ngC H envRaw ed lctxN td →
      (∀ j (hj : j < nparams.toNat) (hjl : j < par.length),
        LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'(by omega))) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
          (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) (par[j]'hjl)) →
      (∀ j (_hj : j < nMin.toNat) (hjl : j < minors.length) (hjf : j < minFids.length)
          (hjd : j < minDomEs.length),
        LiveExprIn H (minors[j]'hjl) (.fvar (minFids[j]'hjf)) ∧
        v2ObsLctxFvarTy H lctxN (minFids[j]'hjf) (minDomEs[j]'hjd) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
          (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) (minors[j]'hjl)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr ihStr)
          (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
              idxArr added rulesArr F))) m →
      V2IndObsEnvTableAligned m ed lkenv4 →
      (∀ (nMin' ng' lh' ln' : BitVec 64) (te' : BitVec 32)
        (ta' minors' ti' ui' bu' uv' vv' xs' lctxN' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
        (minFids' : List LkName) (minDomEs' : List LkExpr) (m' : Mem 64),
        let Rfin := bagAdd (v2BagOfArrPrefix nMin'.toNat minors') Rbase
        let Rkeep' := v2ObsRecRkeep lh' ngPfx Rfin
        nMin'.toNat = lkIt.ctors.length →
        minFids'.length = vCtors.length → minDomEs'.length = vCtors.length →
        (parFids ++ [mCFid] ++ minFids' ++ idxFids ++ [majFid]).Nodup →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
        (∀ f tyE, v2ObsLctxFvarTy H lctxN f tyE → v2ObsLctxFvarTy H' lctxN' f tyE) →
        (∀ j (_hjf : j < minFids'.length) (hjd : j < minDomEs'.length)
            (hjm : j < vd.minorTele.length),
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec
            (v2ObsPushLams Δ2 (minFids'.take j) (vd.minorTele.take j))
            (minDomEs'[j]'hjd) (vd.minorTele[j]'hjm)) →
        ta'.length = 32 → minors'.length = 64 → ti'.length = 16 → ui'.length = 16 →
        bu'.length = 64 → uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
        ng'.toNat + lkIt.ctors.length * 20000 ≤ 0xFFFFFFFF →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbase)))) H H' →
        (∀ p, HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) p →
          HeapReach H' (rcSupp Rkeep') p) →
        (∀ j (_hj : j < nMin'.toNat) (hjl : j < minors'.length) (hjf : j < minFids'.length)
            (hjd : j < minDomEs'.length),
          LiveExprIn H' (minors'[j]'hjl) (.fvar (minFids'[j]'hjf)) ∧
          v2ObsLctxFvarTy H' lctxN' (minFids'[j]'hjf) (minDomEs'[j]'hjd) ∧
          HeapReach H' (rcSupp Rkeep') (minors'[j]'hjl)) →
        v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed td' lctxN'
          (bagAdd (v2BagOfOptPtr ihStr) (bagAdd (v2BagOfOptPtr ngPfx) Rfin))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
            (v2RecBuildExtraMem st lv rn mC nMin' tmpFv minors' ti' ui' bu' uv' vv' xs'
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
                idxArr added rulesArr F))) m' →
        V2IndObsEnvTableAligned m' ed lkenv4 →
        onDone m') →
      v2IndDeclRecMinorsLoop Γc st rt ihStr onDone Q k csP m := by
  dsimp only
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let paramsRec := params.map vd.shiftRec
  let Δ2 := (v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid) (vd.motiveBase vIt)
  have hMinTeleLen : vd.minorTele.length = vCtors.length := by
    simp [VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go, vd,
      v2Obs_singleVd, vIt]
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hIsSc : Γc.Has "lk_is_scalar" lkIsScalarSpec := hL12.1.2.2.1
  have hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec := hL12.1.2.2.2.2.1
  have hDec : Γc.Has "lk_dec" lkDecExtCoreSpec := hL12.1.2.2.2.2.2.2.1
  have hBuildM : Γc.Has "lk_v2_ind_build_minor"
      (v2ObsBuildMinorInertSpec env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool) :=
    v2Obs_buildMinorInert_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hLvDb : ∀ u ∈ lps.map LkLevel.param, u.DepthBounded := fun u hu => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; exact Nat.zero_le _
  intro k; induction k with
  | zero =>
    intro csP nMin ngC lh ln teC ta minors ti ui bu uv vv xs lctxN H ext td remCs minFids
      minDomEs m onDone hk _ hSum hMfL hMdL _ hAllNd hMinTr htaL hminL htiL huiL hbuL huvL hvvL
      hxsL hngB hCs _ _ _ _ _ _ _ _ _ _ _ _ _ _ hFrL hNdL _ _ hMin hPre hAl hDone
    cases remCs with
    | cons _ _ => simp at hk
    | nil =>
      rw [hCs]
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 1#32 ∧ m1 = m) hIsSc
        (by dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
            exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
      cases hsc; cases hm1
      have hPre' := v2_pos_tcPre_rebag
        (R2 := bagAdd (v2BagOfOptPtr ihStr) (bagAdd (v2BagOfOptPtr ngPfx)
          (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))
        (fun q => by simp only [bagAdd]; omega) hPre
      refine ⟨by decide, hDone nMin ngC lh ln teC ta minors ti ui bu uv vv xs lctxN H ext td
        minFids minDomEs m (by omega) (by omega) (by omega) hAllNd hFrL hNdL (fun _ _ h => h) hMinTr
        htaL hminL htiL huiL hbuL huvL hvvL hxsL (by omega) (LkHeapLeOn.refl _ H)
        (fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
        (fun j hj hjl hjf hjd => let ⟨hL, hTy, _⟩ := hMin j hj hjl hjf hjd
          ⟨hL, hTy, TwoZoneReach.root (by
            have hne : minors[j]'hjl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hL).1
            have hpos := v2Obs_bagOfArrPrefix_pos hj hjl hne
            simp only [v2ObsRecRkeep, rcSupp, bagAdd]; omega)⟩) hPre' hAl⟩
  | succ k ih =>
    intro csP nMin ngC lh ln teC ta minors ti ui bu uv vv xs lctxN H ext td remCs minFids
      minDomEs m onDone hk hRemDrop hSum hMfL hMdL hAllInLctx hAllNd hMinTr htaL hminL htiL huiL
      hbuL huvL hvvL hxsL hngB hCs hCsR hIh hIhR hIndNm hIndNmR hIc hIcR hLv hLvR hMc hMcR hPfx
      hSlot hAllCd hFrL hNdL hRdy hPar hMin hPre hAl hDone
    cases remCs with
    | nil => simp at hk
    | cons c0 csTl =>
      rcases hCs with ⟨c0P, tlP, hcCs, hc0, hTl⟩
      have hLh : LkLiveHeapInv rt H m :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
          hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = m) hIsSc
        (by dsimp only [lkIsScalarSpec]; rw [hcCs.2.1]; exact ⟨rfl, rfl⟩))
        fun sc m1 ⟨hsc, hm1⟩ => ?_
      cases hsc; cases hm1; rw [ite_eq_right (by decide)]
      have ⟨eC0, _, _, hGetC0⟩ := v2_ctor_obj_cell64 (rt := rt) hcCs (k := 0) (by simp) (by simp)
      have ⟨eTl, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCs (k := 1) (by simp) (by simp)
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun c mx => c = c0P ∧ mx = m) hGet
        (hGetC0 (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun c mx ⟨hcEq, hmx⟩ => ?_
      cases hcEq; cases hmx
      have hc0Get : lkIt.ctors[nMin.toNat]? = some c0 := by
        simpa [List.head?_cons, List.head?_drop] using (congrArg List.head? hRemDrop).symm
      have hc0Mem : c0 ∈ lkIt.ctors := List.mem_of_getElem? hc0Get
      have hjm : nMin.toNat < vd.minorTele.length := by simp at hSum; omega
      have hvcLt : nMin.toNat < vCtors.length := by omega
      have hvcGet : vCtors[nMin.toNat]? = some (vCtors[nMin.toNat]'hvcLt) :=
        List.getElem?_eq_getElem hvcLt
      have hCtorTr0 := hSem4.1.2.2.2.2.2.2.2 nMin.toNat c0 (vCtors[nMin.toNat]'hvcLt) hc0Get hvcGet
      have hCtorTr4 : TrExprS (vd.addIndTypes env) lkenv4 lps .empty c0.type
          (vd.ctorTypeExpr vIt (vCtors[nMin.toNat]'hvcLt)) :=
        Env.QuotProofs.trExprS_mono_env ⟨fun _ _ h => h, fun _ h => h⟩ hSem4.2.2.1 hCtorTr0.2
      have hSubNd : (parFids ++ [mCFid] ++ minFids).Nodup :=
        (List.nodup_append.mp (by simpa [List.append_assoc] using hAllNd :
          ((parFids ++ [mCFid] ++ minFids) ++ (idxFids ++ [majFid])).Nodup)).1
      have hSubInLctx : ∀ f ∈ parFids ++ [mCFid] ++ minFids,
          ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE :=
        fun f hf => hAllInLctx f (by simp only [List.mem_append] at hf ⊢; exact Or.inl (Or.inl hf))
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun mfv m3 => ∃ lh' ln' ng' te' ta' ti' ui' bu' uv' vv' xs' lctxN' H' ext' td',
          ta'.length = 32 ∧ ti'.length = 16 ∧ ui'.length = 16 ∧ bu'.length = 64 ∧
          uv'.length = 64 ∧ vv'.length = 64 ∧ xs'.length = 32 ∧
          ng'.toNat ≤ ngC.toNat + 20000 ∧
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx
            (bagAdd (v2BagOfOptPtr ihStr) (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase))))))
            H H' ∧
          v2ObsEnvSlotsMatch H' ed lkenv4 ∧ v2ObsLctxAllCdecl H' lctxN' ∧
          v2ObsLctxFreshAt pfxNm ng' H' lctxN' ∧ v2ObsLctxNoDup H' lctxN' ∧
          v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed lctxN' td' ∧
          (mfv = 0#64 → te' ≠ 0#32 ∧ lh' = lh ∧ lctxN' = lctxN) ∧
          (mfv ≠ 0#64 → ∃ fid domE, LiveExprIn H' mfv (.fvar fid) ∧ lctxN' = lh' :: lctxN ∧
            v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid domE ∧
            (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ fid) ∧
            TrExprS (vd.addIndTypes env) lkenv4 lpsRec
              (v2ObsPushLams Δ2 minFids (vd.minorTele.take nMin.toNat)) domE
              (vd.minorTele[nMin.toNat]'hjm)) ∧
          v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed td' lctxN'
            (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx)
              (bagAdd (v2BagOfOptPtr ihStr) (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase))))
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
              (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti' ui' bu' uv' vv' xs'
                (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
                  idxArr added rulesArr F))) m3)
        hBuildM ⟨envRaw, stRaw, lh, ln, nparams, indName, ic, ngPfx, ngC, nindices, lv, rn, mC,
          nMin, tmpFv, teC, par, ta, minors, ti, ui, bu, uv, vv, xs, lctxN, H, ext, ed, td,
          bagAdd (v2BagOfOptPtr ihStr) (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase),
          lkIt.name, pfxNm, mCFid, .const lkIt.name (lps.map LkLevel.param),
          lps.map LkLevel.param, c0, vCtors[nMin.toNat]'hvcLt, ihBs, lkenv4, lpsRec,
          parFids, minFids,
          v2ObsPushLams Δ2 minFids (vd.minorTele.take nMin.toNat), nMin.toNat, hjm,
          v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
            idxArr added rulesArr F,
          hst192, hst2352, hst2480, hnpLe, hniLe, hParEq, hIdxEq, hparL, htaL, hminL, htiL, huiL,
          hbuL, huvL, hvvL, hxsL, (by simp at hngB; omega), (hArOk c0 hc0Mem).1,
          (hArOk c0 hc0Mem).2, hc0Get, hvcGet, hCtorTr0.1, hSem4.1.1, hEnvIndCl,
          hClean4, hNonZ, hNonS, hNonStr, hPosAll _ (List.getElem_mem hvcLt),
          hCtorTr4, hElim, rfl, rfl, rfl, hParFL, hMfL, hSubNd, hSubInLctx, rfl,
          hc0, TwoZoneReach.step hCsR eC0, hIh, hIhR, hIndNm, hIndNmR, hIc, hIcR,
          hLv, hLvDb, hLvR, hMc, hMcR, hPfx, hSlot, hAllCd, hFrL, hNdL, hRdy,
          fun k hk hkl _ => hPar k hk hkl, hAl, hPre,
          fun mfv lh' ln' ng' te' ta' ti' ui' bu' uv' vv' xs' lctxN' H' ext' td' m3
            h1 h2 h3 h4 h5 h6 h7 h8 h9 hsl' hcd' hfr' hnd' hrdy' h10 h11 h12 =>
            ⟨lh', ln', ng', te', ta', ti', ui', bu', uv', vv', xs', lctxN', H', ext', td',
             h1, h2, h3, h4, h5, h6, h7, h8, h9, hsl', hcd', hfr', hnd', hrdy', h10, h11, h12⟩⟩)
        fun mfv m3 ⟨lh', ln', ng', te', ta', ti', ui', bu', uv', vv', xs', lctxN', H', ext', td',
          hta', hti', hui', hbu', huv', hvv', hxs', hng', hLe, hSlot', hAllCd', hFrL', hNdL', hRdy',
          hmfv0, hmfvNe, hPre3⟩ => ?_
      by_cases hm0 : mfv = 0#64
      · rw [ite_eq_left hm0]
        have hIhNe : ihStr ≠ 0#64 := hIh.1
        have hPre3' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ihStr)
          (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))
          (fun q => by subst hm0; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
          hPre3
        refine ⟨_, v2_pos_dec_extra_step hDec hIhNe hPre3' fun _ _ m4 _ hPre4 => ?_, fun _ _ h => h⟩
        exact ⟨te', _, (by
            have hm4 := hPre4.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem at hm4; fperm hm4), hErrQ te' m4 (hmfv0 hm0).1⟩
      · rw [ite_eq_right hm0]
        have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
        have hMinLt : nMin.toNat < minors.length := by simp at hSum; omega
        have hOffMin : BitVec.ofNat 64 (nMin.toNat * 8) = nMin * 8#64 := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : nMin.toNat * 8 < 2 ^ 64)]
        obtain ⟨Rs, hS1, hS2⟩ := v2Obs_array64_split_idx minors (st + 528#64) nMin.toNat hMinLt mfv
        have hm3u := hm3
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
          v2RecBuildExtraMem v2RecFullExtraMem at hm3u
        rw [hS1, hOffMin] at hm3u
        refine ⟨nMin, _, by fperm hm3u,
          ⟨minors[nMin.toNat]'hMinLt, _, by fperm hm3u, fun m4 hm4 => ?_⟩⟩
        refine ⟨nMin, _, by fperm hm4, ⟨nMin, _, by fperm hm4, fun m5 hm5 => ?_⟩⟩
        have hNmin1 : (nMin + 1#64).toNat = nMin.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        let minors' := minors.set nMin.toNat mfv
        have hBagEq : bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr ihStr)
            (bagAdd (v2BagOfArrPrefix (nMin + 1#64).toNat minors') Rbase)) =
            bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx)
              (bagAdd (v2BagOfOptPtr ihStr)
                (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase))) := by
          rw [hNmin1, v2Obs_p5_bagArr_set_append hMinLt]
          funext q; simp only [bagAdd]; omega
        have hPre3Reb := v2_pos_tcPre_rebag
          (R2 := bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr ihStr)
            (bagAdd (v2BagOfArrPrefix (nMin + 1#64).toNat minors') Rbase)))
          (fun q => (congrFun hBagEq q).symm) hPre3
        have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed td' lctxN'
            (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr ihStr)
              (bagAdd (v2BagOfArrPrefix (nMin + 1#64).toNat minors') Rbase)))
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
              (v2RecBuildExtraMem st lv rn mC (nMin + 1#64) tmpFv minors' ti' ui' bu' uv' vv' xs'
                (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
                  idxArr added rulesArr F))) m5 :=
          v2_rec_full_tcPre_upd (nMin2 := nMin + 1#64) (min2 := minors') rfl (by simp [minors'])
            rfl rfl rfl rfl rfl rfl rfl rfl rfl hPre3Reb hPre3Reb.2.2.2.2.2.2.2.1
            hPre3Reb.2.2.2.2.2.2.2.2.1 (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                             v2RecBuildExtraMem v2RecFullExtraMem
                                           dsimp only [minors']; rw [hS2, hOffMin]; fperm hm5)
        have hLeK : LkHeapLeOn (HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx
            (bagAdd (v2BagOfOptPtr ihStr) (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))))
            H H' :=
          hLe.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega
        have hAl5 := v2Obs_al_of_tcPre hPre hPre5 (hLe.anti fun _ => heapReach_mono_roots
          fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hAl
        have hLh5 : LkLiveHeapInv rt H' m5 :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hPre5.2.2.2.2.2.2.2.2.2.2.2)
            hPre5.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
        have hcCs' := lkTwoZoneCtor_monoOn hLeK.to_lkHeapMonoOn hCsR hcCs
        have ⟨_, _, _, hGetTl'⟩ :=
          v2_ctor_obj_cell64 (rt := rt) hcCs' (k := 1) (by simp) (by simp)
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun tl mx => tl = tlP ∧ mx = m5) hGet
          (hGetTl' (by decide) m5 hLh5 _ _ ⟨rfl, rfl⟩)) fun tl mx ⟨htlEq, hmx⟩ => ?_
        cases htlEq; cases hmx
        let Rmin' := bagAdd (v2BagOfOptPtr ihStr)
          (bagAdd (v2BagOfArrPrefix (nMin + 1#64).toNat minors') Rbase)
        obtain ⟨fidNew, domNew, hMfvL, hPush', _, hMfvTy, hFreshNew, hMfvTr⟩ := hmfvNe hm0
        have hLiftLctxTy : ∀ f tyE, v2ObsLctxFvarTy H lctxN f tyE →
            v2ObsLctxFvarTy H' lctxN' f tyE := fun f tyE hty =>
          v2Obs_p5_lctxFvarTy_push hLeK hPre.2.2.2.2.2.2.2.1 (fun hne => by
            cases hPre.2.2.2.2.2.2.2.1 with
            | nil => exact absurd rfl hne
            | cons _ hc _ _ => exact TwoZoneReach.root (by
                simp only [v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1,
                  bagSingle, ↓reduceIte]; omega)) hPush' hty
        have hFidNotOld : fidNew ∉ parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid] :=
          fun hmem => let ⟨tyE, hty⟩ := hAllInLctx fidNew hmem; hFreshNew fidNew tyE hty rfl
        have hAllNd' :
            (parFids ++ [mCFid] ++ (minFids ++ [fidNew]) ++ idxFids ++ [majFid]).Nodup := by
          simpa [List.append_assoc] using wp5b_minors_nodup_append
            (a := parFids ++ [mCFid]) (b := minFids) (c := idxFids ++ [majFid])
            (by simpa [List.append_assoc] using hAllNd)
            (by simpa [List.append_assoc] using hFidNotOld)
        have hDropNext : csTl = lkIt.ctors.drop (nMin + 1#64).toNat := by
          rw [hNmin1, ← List.tail_drop, ← hRemDrop]; rfl
        have hLiftR := v2Obs_p5_lift_lctx_push (R2 := bagAdd (v2BagOfOptPtr ngPfx) Rmin')
          (fun q hq => by
            have hBagSub : v2BagOfArrPrefix nMin.toNat minors q ≤
                v2BagOfArrPrefix (nMin + 1#64).toNat minors' q := by
              rw [hNmin1, v2Obs_p5_bagArr_set_append hMinLt]; simp only [bagAdd]; omega
            simp only [Rmin', rcSupp, bagAdd] at hq ⊢; omega)
          hPre.2.2.2.2.2.2.2.1 hPush' hPre5.2.2.2.2.2.2.2.1 hLeK
        have hLiftBase := v2Obs_p5_lift_lctx_push (R2 := bagAdd (v2BagOfOptPtr ngPfx) Rbase)
          (fun _ hq => hq) hPre.2.2.2.2.2.2.2.1 hPush' hPre5.2.2.2.2.2.2.2.1 (hLeK.anti fun _ =>
            heapReach_mono_roots fun q hq => by simp only [v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
                                                omega)
        have hLiftBaseE := wp5b_minors_liftBaseE (Rbase := Rbase) hPre.2.2.2.2.2.2.2.1 hPush'
          hPre5.2.2.2.2.2.2.2.1 (fun q => by simp only [bagAdd]; omega) hLe
        have hPfx5 : LiveNameIn H' ngPfx pfxNm := liveNameIn_mono_on hLeK (heapClosed_reach H _)
          (TwoZoneReach.root (by have hne := v2_pos_liveName_ne_zero hPfx
                                 simp only [v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr,
                                   ite_eq_right hne, bagSingle, ↓reduceIte]; omega)) hPfx
        refine ih tlP (nMin + 1#64) ng' lh' ln' te' ta' minors' ti' ui' bu' uv' vv' xs' lctxN'
          H' ext' td' csTl (minFids ++ [fidNew]) (minDomEs ++ [domNew]) m5 onDone
          (by simp at hk; omega) hDropNext (by simp at hSum; omega) (by simp [hMfL, hNmin1])
          (by simp [hMdL, hNmin1])
          (fun f hf => by
            by_cases hfn : f = fidNew
            · exact ⟨domNew, hfn ▸ hMfvTy⟩
            · have hfOld : f ∈ parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid] := by
                simpa [List.append_assoc] using wp5b_minors_mem_old
                  (a := parFids ++ [mCFid]) (b := minFids) (c := idxFids ++ [majFid])
                  (by simpa [List.append_assoc] using hf) hfn
              exact let ⟨tyE, hty⟩ := hAllInLctx f hfOld; ⟨tyE, hLiftLctxTy f tyE hty⟩)
          hAllNd'
          (fun j hjf hjd hjm' => by
            by_cases hjlt : j < nMin.toNat
            · rw [List.take_append_of_le_length (by omega), List.getElem_append_left (by omega)]
              exact hMinTr j (by omega) (by omega) hjm'
            · have hjeq : j = nMin.toNat := by simp [hMfL] at hjf; omega
              subst hjeq; rw [List.take_append_of_le_length (by omega),
                List.take_of_length_le (by omega), List.getElem_append_right (by omega)]
              simpa [hMdL] using hMfvTr)
          hta' (by simp [minors', hminL]) hti' hui' hbu' huv' hvv' hxs'
          (by simp only [List.length_cons] at hngB; omega)
          (v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
            hLeK (heapClosed_reach H _)
            (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLeK (heapClosed_reach H _) hq)
            (TwoZoneReach.step hCsR eTl) hTl)
          (hLiftR tlP (TwoZoneReach.step hCsR eTl))
          (liveStrIn_mono_on hLeK hIhR hIh) (hLiftR ihStr hIhR)
          (liveNameIn_mono_on hLeK (heapClosed_reach H _) hIndNmR hIndNm) (hLiftR indName hIndNmR)
          (liveExprIn_mono_on hLeK (heapClosed_reach H _) hIcR hIc) (hLiftR ic hIcR)
          (liveLevelsIn_mono_on hLeK (heapClosed_reach H _) hLvR hLv) (hLiftR lv hLvR)
          (liveExprIn_mono_on hLeK (heapClosed_reach H _) hMcR hMc) (hLiftR mC hMcR) hPfx5
          hSlot' hAllCd' hFrL' hNdL' hRdy'
          (fun j hj hjl => let ⟨hL, hR⟩ := hPar j hj hjl
            ⟨liveExprIn_mono_on hLeK (heapClosed_reach H _) hR hL, hLiftR _ hR⟩)
          (fun j hj hjl hjf hjd => by
            by_cases hjlt : j < nMin.toNat
            · have hget : minors'[j]'hjl = minors[j]'(by simp [minors'] at hjl; exact hjl) :=
                List.getElem_set_ne (by omega) hjl
              obtain ⟨hL, hTy, hR⟩ :=
                hMin j hjlt (by simp [minors'] at hjl; exact hjl) (by omega) (by omega)
              rw [hget, List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
              exact ⟨liveExprIn_mono_on hLeK (heapClosed_reach H _) hR hL,
                hLiftLctxTy _ _ hTy, hLiftR _ hR⟩
            · have hjeq : j = nMin.toNat := by omega
              subst hjeq; have hget : minors'[nMin.toNat]'hjl = mfv := List.getElem_set_self hjl
              rw [hget, List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              simp only [hMfL, hMdL, Nat.sub_self, List.getElem_cons_zero]
              exact ⟨hMfvL, hMfvTy, TwoZoneReach.root (by
                have hpos := v2Obs_bagOfArrPrefix_pos (n := (nMin + 1#64).toNat)
                  (by omega) hjl (by rw [hget]; exact hm0)
                rw [hget] at hpos; simp only [v2ObsRecRkeep, rcSupp, bagAdd]; omega)⟩)
          hPre5 hAl5
          (fun a b c d e f g h i j k l m n o p q r s t u v w x y z hLiftTyF
              a1 a2 a3 a4 a5 a6 a7 a8 a9 a0 hLe' hLift' =>
            hDone a b c d e f g h i j k l m n o p q r s t u v w x y z
              (fun f tyE hty => hLiftTyF f tyE (hLiftLctxTy f tyE hty))
              a1 a2 a3 a4 a5 a6 a7 a8 a9 a0
              (LkHeapLeOn.trans (hLe.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
                (hLe'.anti fun p hp => hLiftBaseE p hp))
              (fun p hp => hLift' p (hLiftBase p hp)))

end

#assert_std3 v2ObsWire_declRecAfterRecTy_of_canon
#assert_std3 v2ObsWire_pass5c_of_canon
#assert_std3 v2ObsWire_pass5b_minorsLoop_walk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWirePass5b
