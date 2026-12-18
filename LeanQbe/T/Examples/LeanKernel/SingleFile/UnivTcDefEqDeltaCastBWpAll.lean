/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D 19-Rule `IsDefEqCastB` + Polymorphic-`Frame` `DefEq` Delta/Post-Delta WPs (`All`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) Wave-D Worker `SF-D5b` closure eliminating
`Sf2dToSfC2Bridge` and all remaining `SfDefEqWaveBEdgeGaps` by lifting ALL `5/5` second-half
`DefEq` contracts of `UnivTcFullCicCic3.TcLowerDefEqInvH` + `try_unfold_proj_app_realizes` directly
to `SF-C2`'s 19-rule `IsDefEqCastB` + `TcDefEqPairCastB` + `TcCastMeta` + `ConsumingStep2H` +
`BorrowStepH` + `FreshOwnedH` + polymorphic `(Frame : Type)`:

1. **`lazy_delta_step_realizes_{with_sort,typed,top}CastH` & `lazy_delta_proj_realizesCastH`**:
   - Direct 19-rule `IsDefEqCastB` + `ConsumingStep2H` + `TcDefEqPairCastB` proofs (NO
     `st ≠ 3#32 →` guard on `lazy_delta_step`, exact `st ≠ 2#32 →` polarity on `lazy_delta_proj`!).
2. **`TcLowerDefEqDeltaPartCastH` Assembly & Verbatim `TcLowerDefEqInvH` Patchers**:
   - `tcLowerDefEqDeltaPartCastH_of_{lower,liveHeap,concreteHeapCore,cicInvH}` (directly reusing
     `SF-2d`'s 15 compiled C0 specs!),
   - `TcLowerDefEqDeltaPartCastH.patch_tcLowerDefEqInvH_{top,sortBound}`.
3. **Closed `lkTcFullRecEnv` Rank-3/4/5 Proofs & Candid `Sort 8` Obstruction Theorem**:
   - `rank3_tryUnfoldProjApp_sortH`, `rank4_lazyDeltaStep_castB_direct`, and
     `rank5_lazyDeltaProj_castB_direct` (valid for ALL `InBound`, including `Sort 0..8` with
     untyped `Sort 8`!),
   - `lazy_delta_step_realizes_sort_top_obstruction` (formal `0`-`sorry` proof documenting the
     missing `.sort` fast-path on `hUnfProj` at `UnivTcFullCicCic3.lean:405` at `Sort 0..8`).
4. **Constructive Positive Fresh-Allocation & Joint Non-Vacuity Checks**:
   - `nv_fresh_alloc_consumingStep2H_sanity` & `nv_deltaCastB_joint_inhabited_sort8`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpAll

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCore2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicFuel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqDeltaCastBWpAll leaked arch imports: {arch.toList}"

private theorem ext_mem_by_anyCB (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_extCB {Γext Γc : Env} (hext : ExtSub Γext Γc)
    {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall Γc nm as bs xs cont m :=
  ⟨cont, hext (Extern.mk nm as bs) (ext_mem_by_anyCB _ hex) xs m cont (fun _ _ _ _ => False) h,
    fun _ _ hq => hq⟩

private theorem cCall_directCB {Γc : Env} {nm : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {cont : Post bs} (h : Γc nm as bs xs m cont (fun _ _ _ _ => False)) :
    cCall Γc nm as bs xs cont m :=
  ⟨cont, h, fun _ _ hq => hq⟩

local macro "ecallCB" hext:ident h:term : tactic =>
  `(tactic| (refine cCall_extCB $hext ($h) (by decide)))

local macro "mlistCB" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-! ## 1. `lazy_delta_step_realizes` Helpers & 19-Rule `IsDefEqCastB` Theorems -/

private theorem deltaStepQuickCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc
    invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 H1 S Fr k Δ lps a b a1 b1 aE bE a1E b1E a' b' a1' b1' A m Q}
    (hm : invH H1 Fr Δ lps k m) (hfp0 : LiveFootprint H0 S)
    (hc01 : ConsumingStep2H S H0 H1 a b a1 b1 0#32)
    (hda1E : LiveExprIn H1 a1 a1E) (hdb1E : LiveExprIn H1 b1 b1E)
    (hlcA1 : lkExprLC a1E) (hlcB1 : lkExprLC b1E)
    (hcohA1 : TrExprCohSub InBound bud env oc lkenv lps v Δ a1E)
    (hcohB1 : TrExprCohSub InBound bud env oc lkenv lps v Δ b1E)
    (htrA1 : TrExprS env lkenv lps Δ a1E a1') (htrB1 : TrExprS env lkenv lps Δ b1E b1')
    (hpair0 : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A)
    (hstepA : (a1E = aE ∧ a' = a1') ∨
      ∃ Ta, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' a1' Ta)
    (hstepB : (b1E = bE ∧ b' = b1') ∨
      ∃ Tb, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b' b1' Tb)
    (hQuick : TcCalleeQuickDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hQ : TcDeltaStepPostH Frame InBound bud env oc lkenv invH H0 S Fr k Δ lps v a b aE bE
      a' b' A Q) :
    leanTcDeltaStepQuick Γc rt tc a1 b1 Q m := by
  have hfp1 : LiveFootprint H1 S := liveFootprint_mono_on hfp0 hc01.1
  let Sab : BitVec 64 → Prop := HeapReach H1 (fun p => S p ∨ p = a1 ∨ p = b1)
  have hfpSab : LiveFootprint H1 Sab :=
    liveFootprint_reach (hs.inv_noDangling hm) fun p hp => by
      rcases hp with hSp | rfl | rfl
      · exact hfp1.2 p hSp
      · exact liveExprIn_liveObjAtH hda1E
      · exact liveExprIn_liveObjAtH hdb1E
  have hSsub : ∀ p, S p → Sab p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have ha1In : Sab a1 := TwoZoneReach.root (Or.inr (Or.inl rfl))
  have hb1In : Sab b1 := TwoZoneReach.root (Or.inr (Or.inr rfl))
  have hpair1 := pairCastB_after_step hmE hpair0 hstepA hstepB
  dsimp only [leanTcDeltaStepQuick]
  refine cCall_directCB (hQuick hm hfpSab ha1In hb1In hda1E hdb1E hlcA1 hlcB1 hcohA1 hcohB1
    htrA1 htrB1 hpair1 fun ok q err H2 m2 hbr2 hm2 hq => ?_)
  have hc02 : ConsumingStep2H S H0 H2 a b a1 b1 0#32 :=
    consumingStep2H_trans hc01 (consumingStep2H_of_borrow (err := 0#32) hSsub ha1In hb1In hbr2)
  have hda1E2 := liveExprIn_mono_on hbr2.1 hfpSab.1 ha1In hda1E
  have hdb1E2 := liveExprIn_mono_on hbr2.1 hfpSab.1 hb1In hdb1E
  have hbLive2 : LkLiveObjAtH H2 b1 := liveExprIn_liveObjAtH hdb1E2
  have hred : ∃ xE yE x' y',
      LiveExprIn H2 a1 xE ∧ LiveExprIn H2 b1 yE ∧ lkExprLC xE ∧ lkExprLC yE ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ xE ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ yE ∧
      TrExprS env lkenv lps Δ xE x' ∧ TrExprS env lkenv lps Δ yE y' ∧
      ((xE = aE ∧ a' = x') ∨
        ∃ Ta, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' x' Ta) ∧
      ((yE = bE ∧ b' = y') ∨
        ∃ Tb, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b' y' Tb) :=
    ⟨a1E, b1E, a1', b1', hda1E2, hdb1E2, hlcA1, hlcB1, hcohA1, hcohB1, htrA1, htrB1, hstepA, hstepB⟩
  dsimp only
  cases ok
  · simp only [↓reduceIte]
    exact extDec1NCastH hs hext 4 hm2 fun m3 hm3 =>
      hQ a1 b1 4#32 err H2 m3 (consumingStep2H_err_weaken hc02) hm3 hbLive2 fun _ =>
        ⟨fun hc => absurd hc (by decide), fun _ => hred⟩
  · simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases hq1 : q = 1#32
    · rw [ite_eq_left hq1]
      exact extDec1NCastH hs hext 4 hm2 fun m3 hm3 =>
        hQ a1 b1 2#32 0#32 H2 m3 hc02 hm3 hbLive2 fun _ =>
          ⟨fun _ => defeqCastB_pullback_pair hmE hstepA hstepB (hq rfl hq1),
           fun hne => absurd rfl hne⟩
    · rw [ite_eq_right hq1]
      by_cases hq0 : q = 0#32
      · rw [ite_eq_left hq0]
        exact extDec1NCastH hs hext 4 hm2 fun m3 hm3 =>
          hQ a1 b1 3#32 0#32 H2 m3 hc02 hm3 hbLive2 fun _ =>
            ⟨fun hc => absurd hc (by decide), fun _ => hred⟩
      · rw [ite_eq_right hq0]
        exact extDec1NCastH hs hext 4 hm2 fun m3 hm3 =>
          hQ a1 b1 0#32 0#32 H2 m3 hc02 hm3 hbLive2 fun _ =>
            ⟨fun hc => absurd hc (by decide), fun _ => hred⟩

private theorem deltaStepEqHintsCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc
    invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps dt ds a b aE bE a' b' A Ta Tb m Q}
    {ciT ciS : LkConstInfo} {nmT nmS : LkName} {lsT lsS : List LkLevel} {argsT argsS : List LkExpr}
    (hv : okV lps) (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hdAE : LiveExprIn H a aE) (hdBE : LiveExprIn H b bE)
    (hlcA : lkExprLC aE) (hlcB : lkExprLC bE)
    (hcohA : TrExprCohSub InBound bud env oc lkenv lps v Δ aE)
    (hcohB : TrExprCohSub InBound bud env oc lkenv lps v Δ bE)
    (htrA : TrExprS env lkenv lps Δ aE a') (htrB : TrExprS env lkenv lps Δ bE b')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A)
    (haT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' Ta)
    (hbT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' Tb)
    (hhsAB : LkHandlesSafe H S [a, b]) (hhsBA : LkHandlesSafe H S [b, a])
    (hdtCi : LiveCInfoIn H dt ciT) (hdsCi : LiveCInfoIn H ds ciS)
    (haEq : aE = argsT.foldl .app (.const nmT lsT))
    (hbEq : bE = argsS.foldl .app (.const nmS lsS))
    (hnmT : ciT.name = nmT) (hnmS : ciS.name = nmS)
    (hQuick : TcCalleeQuickDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hWhnfCore : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hDefEqArgs : TcCalleeDefEqArgsH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hQ : TcDeltaStepPostH Frame InBound bud env oc lkenv invH H S Fr k Δ lps v a b aE bE
      a' b' A Q) :
    leanTcDeltaStepEqHints Γc rt tc st pool dt ds a b Q m := by
  let retD (x y : BitVec 64) (s e : BitVec 32) :=
    cDec1N Γc rt 4 (fun m' => Q (x, y, s, e, ()) m')
  let unfoldBoth (x y : BitVec 64) (m1 : Mem 64) : Prop :=
    mTcUnfoldWhnfCore Γc rt tc x (fun ec => retD x y 4#32 ec) (fun wt =>
      cDec Γc rt x (cDec Γc rt 1#64 (
        mTcUnfoldWhnfCore Γc rt tc y (fun ec => retD wt y 4#32 ec) (fun ws =>
          cDec Γc rt y (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc wt ws Q)))))) m1
  have hretErr : ∀ H1 ec m1, ConsumingStep2H S H H1 a b a b 0#32 → invH H1 Fr Δ lps k m1 →
      LiveExprIn H1 a aE → LiveExprIn H1 b bE → retD a b 4#32 ec m1 :=
    fun H1 ec m1 hc1 hm1 hdA1 hdB1 =>
      extDec1NCastH hs hext 4 hm1 fun m2 hm2 =>
        hQ a b 4#32 ec H1 m2 (consumingStep2H_err_weaken hc1) hm2 (liveExprIn_liveObjAtH hdB1)
          fun _ => ⟨fun hc => absurd hc (by decide), fun _ =>
            ⟨aE, bE, a', b', hdA1, hdB1, hlcA, hlcB, hcohA, hcohB, htrA, htrB,
             stepEqCastB_refl aE a', stepEqCastB_refl bE b'⟩⟩
  have hunfoldBoth : ∀ H1 m1, ConsumingStep2H S H H1 a b a b 0#32 → invH H1 Fr Δ lps k m1 →
      LiveExprIn H1 a aE → LiveExprIn H1 b bE → unfoldBoth a b m1 :=
    fun H1 m1 hc1 hm1 hdA1 hdB1 => by
      dsimp only [unfoldBoth]
      have hfp1 := liveFootprint_mono_on hfp hc1.1
      have ⟨hab1, hba1Fn⟩ := hc1.2 S [] hfp (fun _ h => h) (fun _ h => nomatch h) hhsAB hhsBA
      let Sab1 : BitVec 64 → Prop := HeapReach H1 (fun p => S p ∨ p = a ∨ p = b)
      have hfpSab1 : LiveFootprint H1 Sab1 :=
        liveFootprint_reach (hs.inv_noDangling hm1) fun p hp => by
          rcases hp with hSp | rfl | rfl
          · exact hfp1.2 p hSp
          · exact liveExprIn_liveObjAtH hdA1
          · exact liveExprIn_liveObjAtH hdB1
      have hSsub1 : ∀ p, S p → Sab1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have ha1In : Sab1 a := TwoZoneReach.root (Or.inr (Or.inl rfl))
      have hb1In : Sab1 b := TwoZoneReach.root (Or.inr (Or.inr rfl))
      refine extUnfoldWhnfCoreCastH hs hext hv hm1 hfpSab1 ⟨aE, hdA1, hlcA, hcohA, htrA⟩ haT
        hWhnfCore
        (fun ec H' m' hbr' hm' =>
          hretErr H' ec m'
            (consumingStep2H_trans hc1
              (consumingStep2H_of_borrow (err := 0#32) hSsub1 ha1In hb1In hbr'))
            hm' (liveExprIn_mono_on hbr'.1 hfpSab1.1 ha1In hdA1)
            (liveExprIn_mono_on hbr'.1 hfpSab1.1 hb1In hdB1))
        fun wt H2 m2 hfrWt hm2 ⟨wt', ⟨wtE, hdwtE, hlcWt, hcohWt, htrWt⟩, hEqWt⟩ => ?_
      have hdB2 := liveExprIn_mono_on hfrWt.1.1 hfpSab1.1 hb1In hdB1
      have hfp2 := liveFootprint_mono_on hfp1 (LkHeapLeOn.anti hSsub1 hfrWt.1.1)
      let Swtb : BitVec 64 → Prop := HeapReach H2 (fun p => S p ∨ p = wt ∨ p = b)
      have hfpSwtb : LiveFootprint H2 Swtb :=
        liveFootprint_reach (hs.inv_noDangling hm2) fun p hp => by
          rcases hp with hSp | rfl | rfl
          · exact hfp2.2 p hSp
          · exact liveExprIn_liveObjAtH hdwtE
          · exact liveExprIn_liveObjAtH hdB2
      have hDropA : LkDecDropSafe H2 Swtb a :=
        lkDecDropSafe_left_of_fresh hfp1 (hs.inv_wf hm2) (hs.inv_noDangling hm2) hab1 hfrWt
      ecallCB hext hs.dec_drop_ok H2 Swtb Fr Δ lps k a m2 _ hm2 hfpSwtb hDropA
        fun _ H3 m3 hst3 hm3 => ?_
      have hc13 : ConsumingStep2H S H1 H3 a b wt b 0#32 :=
        consumingStep2H_replaceLeft (hs.inv_wf hm2) (hs.inv_noDangling hm2)
          (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrWt hst3
      have hc03 : ConsumingStep2H S H H3 a b wt b 0#32 := consumingStep2H_trans hc1 hc13
      have ⟨_, hbwt3Fn⟩ := hc13.2 S [] hfp1 (fun _ h => h) (fun _ h => nomatch h)
        hab1 (hba1Fn rfl)
      have hfp3 := liveFootprint_mono_on hfp1 hc13.1
      have hdwtE3 := liveExprIn_mono_on hst3.1 hfpSwtb.1 (TwoZoneReach.root (Or.inr (Or.inl rfl)))
        hdwtE
      have hdB3 :=
        liveExprIn_mono_on hst3.1 hfpSwtb.1 (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdB2
      ecallCB hext hs.dec_scalar_ok H3 Fr Δ lps k m3 _ hm3 fun _ m4 hm4 => ?_
      let Swtb3 : BitVec 64 → Prop := HeapReach H3 (fun p => S p ∨ p = wt ∨ p = b)
      have hfpSwtb3 : LiveFootprint H3 Swtb3 :=
        liveFootprint_reach (hs.inv_noDangling hm4) fun p hp => by
          rcases hp with hSp | rfl | rfl
          · exact hfp3.2 p hSp
          · exact liveExprIn_liveObjAtH hdwtE3
          · exact liveExprIn_liveObjAtH hdB3
      have hSsub3 : ∀ p, S p → Swtb3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hwt3In : Swtb3 wt := TwoZoneReach.root (Or.inr (Or.inl rfl))
      have hb3In : Swtb3 b := TwoZoneReach.root (Or.inr (Or.inr rfl))
      refine extUnfoldWhnfCoreCastH hs hext hv hm4 hfpSwtb3 ⟨bE, hdB3, hlcB, hcohB, htrB⟩ hbT
        hWhnfCore
        (fun ec H' m' hbr' hm' =>
          extDec1NCastH hs hext 4 hm' fun m'' hm'' =>
            hQ wt b 4#32 ec H' m''
              (consumingStep2H_err_weaken
                (consumingStep2H_trans hc03
                  (consumingStep2H_of_borrow (err := 0#32) hSsub3 hwt3In hb3In hbr')))
              hm'' (liveExprIn_liveObjAtH (liveExprIn_mono_on hbr'.1 hfpSwtb3.1 hb3In hdB3))
              fun _ => ⟨fun hc => absurd hc (by decide), fun _ =>
                ⟨wtE, bE, wt', b', liveExprIn_mono_on hbr'.1 hfpSwtb3.1 hwt3In hdwtE3,
                 liveExprIn_mono_on hbr'.1 hfpSwtb3.1 hb3In hdB3,
                 hlcWt, hlcB, hcohWt, hcohB, htrWt, htrB, Or.inr ⟨Ta, hEqWt⟩,
                 stepEqCastB_refl bE b'⟩⟩)
        fun ws H5 m5 hfrWs hm5 ⟨ws', ⟨wsE, hdwsE, hlcWs, hcohWs, htrWs⟩, hEqWs⟩ => ?_
      have hdwtE5 := liveExprIn_mono_on hfrWs.1.1 hfpSwtb3.1 hwt3In hdwtE3
      have hfp5 := liveFootprint_mono_on hfp3 (LkHeapLeOn.anti hSsub3 hfrWs.1.1)
      let Swtws : BitVec 64 → Prop := HeapReach H5 (fun p => S p ∨ p = wt ∨ p = ws)
      have hfpSwtws : LiveFootprint H5 Swtws :=
        liveFootprint_reach (hs.inv_noDangling hm5) fun p hp => by
          rcases hp with hSp | rfl | rfl
          · exact hfp5.2 p hSp
          · exact liveExprIn_liveObjAtH hdwtE5
          · exact liveExprIn_liveObjAtH hdwsE
      have hDropB : LkDecDropSafe H5 Swtws b :=
        lkDecDropSafe_right_of_fresh hfp3 (hs.inv_wf hm5) (hs.inv_noDangling hm5)
          (hbwt3Fn rfl) hfrWs
      ecallCB hext hs.dec_drop_ok H5 Swtws Fr Δ lps k b m5 _ hm5 hfpSwtws hDropB
        fun _ H6 m6 hst6 hm6 => ?_
      have hc36 : ConsumingStep2H S H3 H6 wt b wt ws 0#32 :=
        consumingStep2H_replaceRight (hs.inv_wf hm5) (hs.inv_noDangling hm5)
          (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrWs hst6
      have hdwtE6 := liveExprIn_mono_on hst6.1 hfpSwtws.1 (TwoZoneReach.root (Or.inr (Or.inl rfl)))
        hdwtE5
      have hdwsE6 := liveExprIn_mono_on hst6.1 hfpSwtws.1 (TwoZoneReach.root (Or.inr (Or.inr rfl)))
        hdwsE
      ecallCB hext hs.dec_scalar_ok H6 Fr Δ lps k m6 _ hm6 fun _ m7 hm7 =>
        deltaStepQuickCastH hmE hs hext hm7 hfp (consumingStep2H_trans hc03 hc36) hdwtE6 hdwsE6
          hlcWt hlcWs hcohWt hcohWs htrWt htrWs hpair (Or.inr ⟨Ta, hEqWt⟩) (Or.inr ⟨Tb, hEqWs⟩)
          hQuick hQ
  have hafterSame : ∀ sameDecl, (sameDecl = true → nmT = nmS) →
      cTag Γc a (fun tag0 m2 =>
        if tag0 ≠ 5#32 then unfoldBoth a b m2
        else cTag Γc b (fun tag1 m3 =>
          if tag1 ≠ 5#32 then unfoldBoth a b m3
          else if sameDecl = false then unfoldBoth a b m3
          else cCall1 Γc "lk_cinfo_hints" t1 i64 (dt, ()) (fun h2 =>
            cCall1 Γc "lk_rh_is_regular" t1 i32 (h2, ()) (fun reg m4 =>
              if reg = 0#32 then unfoldBoth a b m4
              else mTcPsetContains Γc rt tc (st + 184#64) a b (fun ec => retD a b 4#32 ec)
                (fun inFail m5 =>
                  if inFail = true then unfoldBoth a b m5
                  else cCall1 Γc "lk_expr_get_app_fn" t1 i64 (a, ()) (fun ft =>
                    cCall1 Γc "lk_expr_get_app_fn" t1 i64 (b, ()) (fun fs =>
                    cGet Γc ft 1#32 (fun lt => cGet Γc fs 1#32 (fun ls =>
                    mTcLevelListEquiv Γc tc lt ls (fun ec => retD a b 4#32 ec) (fun leq m6 =>
                      let afterArgs (okA : Bool) (m7 : Mem 64) : Prop :=
                        if okA = true then retD a b 2#32 0#32 m7
                        else mTcPsetInsert Γc rt tc (st + 184#64) a b (fun ec => retD a b 4#32 ec)
                          (unfoldBoth a b) m7
                      if leq = true then
                        cCall Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, a, b, ())
                          (fun (ok, aeq, err, ()) m7 =>
                            if ok = false then retD a b 4#32 err m7 else afterArgs aeq m7) m6
                      else afterArgs false m6))))) m5) m4)) m3) m2) m := by
    intro sameDecl hnmEq
    ecallCB hext ho.tag_expr_ok H Fr Δ lps k a aE m _ hm hdAE ?_
    dsimp only
    by_cases ht0 : BitVec.ofNat 32 (lkExprTag aE) ≠ 5#32
    · rw [ite_eq_left ht0]
      exact hunfoldBoth H m (consumingStep2H_refl S H a b 0#32) hm hdAE hdBE
    · rw [ite_eq_right ht0]
      ecallCB hext ho.tag_expr_ok H Fr Δ lps k b bE m _ hm hdBE ?_
      dsimp only
      by_cases ht1 : BitVec.ofNat 32 (lkExprTag bE) ≠ 5#32
      · rw [ite_eq_left ht1]
        exact hunfoldBoth H m (consumingStep2H_refl S H a b 0#32) hm hdAE hdBE
      · rw [ite_eq_right ht1]
        cases sameDecl
        · simp only [↓reduceIte]
          exact hunfoldBoth H m (consumingStep2H_refl S H a b 0#32) hm hdAE hdBE
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have hnmSame : nmT = nmS := hnmEq rfl
          ecallCB hext ho.cinfoHints_ok H Fr Δ lps k dt ciT m _ hm hdtCi fun h2 ⟨rh2, hrh2⟩ => ?_
          ecallCB hext ho.rhIsRegular_ok H Fr Δ lps k h2 rh2 m _ hm hrh2 fun reg => ?_
          dsimp only
          by_cases hreg : reg = 0#32
          · rw [ite_eq_left hreg]
            exact hunfoldBoth H m (consumingStep2H_refl S H a b 0#32) hm hdAE hdBE
          · rw [ite_eq_right hreg]
            let Sab0 : BitVec 64 → Prop := HeapReach H (fun p => S p ∨ p = a ∨ p = b)
            have hfpSab0 : LiveFootprint H Sab0 :=
              liveFootprint_reach (hs.inv_noDangling hm) fun p hp => by
                rcases hp with hSp | rfl | rfl
                · exact hfp.2 p hSp
                · exact liveExprIn_liveObjAtH hdAE
                · exact liveExprIn_liveObjAtH hdBE
            have hSsub0 : ∀ p, S p → Sab0 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
            have ha0In : Sab0 a := TwoZoneReach.root (Or.inr (Or.inl rfl))
            have hb0In : Sab0 b := TwoZoneReach.root (Or.inr (Or.inr rfl))
            refine extPsetContainsFailCastH hs ho hext hm hfpSab0 hdAE hdBE
              (fun ec H1 m1 hbr1 hm1 =>
                hretErr H1 ec m1 (consumingStep2H_of_borrow (err := 0#32) hSsub0 ha0In hb0In hbr1)
                  hm1 (liveExprIn_mono_on hbr1.1 hfpSab0.1 ha0In hdAE)
                  (liveExprIn_mono_on hbr1.1 hfpSab0.1 hb0In hdBE))
              fun inFail H1 m1 hext1 hm1 => ?_
            cases inFail
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hdAE1 := liveExprIn_mono hext1.1 hdAE
              have hdBE1 := liveExprIn_mono hext1.1 hdBE
              ecallCB hext ho.getAppFn_ok H1 Fr Δ lps k a _ m1 _ hm1 (haEq ▸ hdAE1) fun ft hft => ?_
              rw [lkExprAppDecomp_foldl_const] at hft
              ecallCB hext ho.getAppFn_ok H1 Fr Δ lps k b _ m1 _ hm1 (hbEq ▸ hdBE1) fun fs hfs => ?_
              rw [lkExprAppDecomp_foldl_const] at hfs
              ecallCB hext ho.ctorGet_const1 H1 Fr Δ lps k ft nmT lsT m1 _ hm1 hft fun lt hlt => ?_
              ecallCB hext ho.ctorGet_const1 H1 Fr Δ lps k fs nmS lsS m1 _ hm1 hfs fun ls hsl => ?_
              have hfpSab1 := liveFootprint_mono_on hfpSab0 hext1.1.to_on
              refine extLevelListEquivCastH hs ho hext hm1 hfpSab1 hlt hsl
                (fun ec H2 m2 hbr2 hm2 =>
                  let hbr02 := borrowStepH_trans (borrowStepH_of_heapExt hext1) hbr2
                  hretErr H2 ec m2
                    (consumingStep2H_of_borrow (err := 0#32) hSsub0 ha0In hb0In hbr02) hm2
                    (liveExprIn_mono_on hbr02.1 hfpSab0.1 ha0In hdAE)
                    (liveExprIn_mono_on hbr02.1 hfpSab0.1 hb0In hdBE))
                fun leq H2 m2 hext2 hm2 hleq => ?_
              have hext12 : LkHeapExt H H2 := LkHeapExt.trans hext1 hext2
              have hdAE2 := liveExprIn_mono hext12.1 hdAE
              have hdBE2 := liveExprIn_mono hext12.1 hdBE
              have hfp2 := liveFootprint_mono_on hfp hext12.1.to_on
              let Sab2 : BitVec 64 → Prop := HeapReach H2 (fun p => S p ∨ p = a ∨ p = b)
              have hfpSab2 : LiveFootprint H2 Sab2 :=
                liveFootprint_reach (hs.inv_noDangling hm2) fun p hp => by
                  rcases hp with hSp | rfl | rfl
                  · exact hfp2.2 p hSp
                  · exact liveExprIn_liveObjAtH hdAE2
                  · exact liveExprIn_liveObjAtH hdBE2
              have hSsub2 : ∀ p, S p → Sab2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
              have ha2In : Sab2 a := TwoZoneReach.root (Or.inr (Or.inl rfl))
              have hb2In : Sab2 b := TwoZoneReach.root (Or.inr (Or.inr rfl))
              have hafterArgsF : ∀ H3 m3, ConsumingStep2H S H H3 a b a b 0#32 →
                  invH H3 Fr Δ lps k m3 → LiveExprIn H3 a aE → LiveExprIn H3 b bE →
                  mTcPsetInsert Γc rt tc (st + 184#64) a b (fun ec => retD a b 4#32 ec)
                    (unfoldBoth a b) m3 := fun H3 m3 hc03 hm3 hdA3 hdB3 => by
                have hfp3 := liveFootprint_mono_on hfp hc03.1
                let Sab3 : BitVec 64 → Prop := HeapReach H3 (fun p => S p ∨ p = a ∨ p = b)
                have hfpSab3 : LiveFootprint H3 Sab3 :=
                  liveFootprint_reach (hs.inv_noDangling hm3) fun p hp => by
                    rcases hp with hSp | rfl | rfl
                    · exact hfp3.2 p hSp
                    · exact liveExprIn_liveObjAtH hdA3
                    · exact liveExprIn_liveObjAtH hdB3
                have hSsub3 : ∀ p, S p → Sab3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
                have ha3In : Sab3 a := TwoZoneReach.root (Or.inr (Or.inl rfl))
                have hb3In : Sab3 b := TwoZoneReach.root (Or.inr (Or.inr rfl))
                exact extPsetInsertFailCastH hs ho hext hm3 hfpSab3 hdA3 hdB3
                  (fun ec H4 m4 hbr4 hm4 =>
                    hretErr H4 ec m4
                      (consumingStep2H_trans hc03
                        (consumingStep2H_of_borrow (err := 0#32) hSsub3 ha3In hb3In hbr4))
                      hm4 (liveExprIn_mono_on hbr4.1 hfpSab3.1 ha3In hdA3)
                      (liveExprIn_mono_on hbr4.1 hfpSab3.1 hb3In hdB3))
                  fun H4 m4 hbr4 hm4 =>
                    hunfoldBoth H4 m4
                      (consumingStep2H_trans hc03
                        (consumingStep2H_of_borrow (err := 0#32) hSsub3 ha3In hb3In hbr4))
                      hm4 (liveExprIn_mono_on hbr4.1 hfpSab3.1 ha3In hdA3)
                      (liveExprIn_mono_on hbr4.1 hfpSab3.1 hb3In hdB3)
              cases leq
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact hafterArgsF H2 m2 (consumingStep2H_of_heapExt hext12) hm2 hdAE2 hdBE2
              · simp only [↓reduceIte]
                obtain ⟨us1, hus1⟩ := trExprS_foldl_app_const (haEq ▸ htrA)
                obtain ⟨us2, hus2⟩ := trExprS_foldl_app_const (hbEq ▸ htrB)
                have hsame : SameAppHeadH lps H2 a b :=
                  ⟨nmT, lsT, lsS, argsT, argsS, haEq ▸ hdAE2, hnmSame ▸ (hbEq ▸ hdBE2),
                    us1, us2, hus1, hus2, hleq rfl us1 us2 hus1 hus2⟩
                refine cCall_directCB (hDefEqArgs hm2 hfpSab2 ha2In hb2In hsame hdAE2 hdBE2
                  hlcA hlcB hcohA hcohB htrA htrB hpair fun ok aeq err H3 m3 hbr3 hm3 haeq => ?_)
                have hc03 : ConsumingStep2H S H H3 a b a b 0#32 :=
                  consumingStep2H_trans (consumingStep2H_of_heapExt hext12)
                    (consumingStep2H_of_borrow (err := 0#32) hSsub2 ha2In hb2In hbr3)
                have hdAE3 := liveExprIn_mono_on hbr3.1 hfpSab2.1 ha2In hdAE2
                have hdBE3 := liveExprIn_mono_on hbr3.1 hfpSab2.1 hb2In hdBE2
                dsimp only; cases ok
                · simp only [↓reduceIte]; exact hretErr H3 err m3 hc03 hm3 hdAE3 hdBE3
                · simp only [Bool.true_eq_false, ↓reduceIte]; cases aeq
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact hafterArgsF H3 m3 hc03 hm3 hdAE3 hdBE3
                  · simp only [↓reduceIte]
                    exact extDec1NCastH hs hext 4 hm3 fun m4 hm4 =>
                      hQ a b 2#32 0#32 H3 m4 hc03 hm4 (liveExprIn_liveObjAtH hdBE3) fun _ =>
                        ⟨fun _ => haeq rfl rfl, fun hne => absurd rfl hne⟩
            · simp only [↓reduceIte]
              exact hunfoldBoth H1 m1 (consumingStep2H_of_heapExt hext1) hm1
                (liveExprIn_mono hext1.1 hdAE) (liveExprIn_mono hext1.1 hdBE)
  dsimp only [leanTcDeltaStepEqHints]
  by_cases hds : dt = ds
  · rw [ite_eq_left hds]
    refine hafterSame true fun _ => ?_
    have hciEq : ciT = ciS := liveCInfoIn_func (ho.inv_wf hm) hdtCi (hds ▸ hdsCi)
    rw [← hnmT, hciEq, hnmS]
  · rw [ite_eq_right hds]
    ecallCB hext ho.cinfoName_ok H Fr Δ lps k dt ciT m _ hm hdtCi fun nt hnt => ?_
    ecallCB hext ho.cinfoName_ok H Fr Δ lps k ds ciS m _ hm hdsCi fun ns hns => ?_
    refine extNameEqCastH ho hext hm hnt hns fun neq hneq =>
      hafterSame neq fun ht => by rw [← hnmT, hneq ht, hnmS]

private theorem lazy_delta_step_coreCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool
    st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps a b aE bE a' b' A m Q} (hv : okV lps) (hm : invH H Fr Δ lps k m)
    (hfp : LiveFootprint H S) (hdAE : LiveExprIn H a aE) (hdBE : LiveExprIn H b bE)
    (hlcA : lkExprLC aE) (hlcB : lkExprLC bE)
    (hcohA : TrExprCohSub InBound bud env oc lkenv lps v Δ aE)
    (hcohB : TrExprCohSub InBound bud env oc lkenv lps v Δ bE)
    (htrA : TrExprS env lkenv lps Δ aE a') (htrB : TrExprS env lkenv lps Δ bE b')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A)
    (hhsAB : LkHandlesSafe H S [a, b]) (hhsBA : LkHandlesSafe H S [b, a])
    (hQuick : TcCalleeQuickDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hWhnfCore : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hDefEqArgs : TcCalleeDefEqArgsH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hUnfProj : TcCalleeUnfoldProjH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hUnfProjSort : ∀ {H0 S0 Fr0 x uE u' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 →
      S0 x → LiveExprIn H0 x (.sort uE) →
      (aE = .sort uE ∨ bE = .sort uE) → lkLevelToVLevel lps uE = some u' →
      ¬ InBound (u'.eval v + 1) →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → False) → Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : TcDeltaStepPostH Frame InBound bud env oc lkenv invH H S Fr k Δ lps v a b aE bE
      a' b' A Q) :
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False) := by
  have hretErr : ∀ H1 ec m1, ConsumingStep2H S H H1 a b a b 0#32 → invH H1 Fr Δ lps k m1 →
      LiveExprIn H1 a aE → LiveExprIn H1 b bE →
      cDec1N Γc rt 4 (fun m'' => Q (a, b, 4#32, ec, ()) m'') m1 :=
    fun H1 ec m1 hc1 hm1 hdA1 hdB1 =>
      extDec1NCastH hs hext 4 hm1 fun m2 hm2 =>
        hQ a b 4#32 ec H1 m2 (consumingStep2H_err_weaken hc1) hm2 (liveExprIn_liveObjAtH hdB1)
          fun _ => ⟨fun hc => absurd hc (by decide), fun _ =>
            ⟨aE, bE, a', b', hdA1, hdB1, hlcA, hlcB, hcohA, hcohB, htrA, htrB,
             stepEqCastB_refl aE a', stepEqCastB_refl bE b'⟩⟩
  have hunfLeft : ∀ {Ta} (haT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' Ta)
      H1 m1, ConsumingStep2H S H H1 a b a b 0#32 → invH H1 Fr Δ lps k m1 →
      LiveExprIn H1 a aE → LiveExprIn H1 b bE →
      mTcUnfoldWhnfCore Γc rt tc a
        (fun ec => cDec1N Γc rt 4 (fun m'' => Q (a, b, 4#32, ec, ()) m''))
        (fun wt => cDec Γc rt a (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc wt b Q))) m1 :=
    fun {Ta} haT H1 m1 hc1 hm1 hdA1 hdB1 => by
      have hfp1 := liveFootprint_mono_on hfp hc1.1
      have ⟨hab1, _⟩ := hc1.2 S [] hfp (fun _ h => h) (fun _ h => nomatch h) hhsAB hhsBA
      let Sab1 : BitVec 64 → Prop := HeapReach H1 (fun p => S p ∨ p = a ∨ p = b)
      have hfpSab1 : LiveFootprint H1 Sab1 :=
        liveFootprint_reach (hs.inv_noDangling hm1) fun p hp => by
          rcases hp with hSp | rfl | rfl
          · exact hfp1.2 p hSp
          · exact liveExprIn_liveObjAtH hdA1
          · exact liveExprIn_liveObjAtH hdB1
      have hSsub1 : ∀ p, S p → Sab1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have ha1In : Sab1 a := TwoZoneReach.root (Or.inr (Or.inl rfl))
      have hb1In : Sab1 b := TwoZoneReach.root (Or.inr (Or.inr rfl))
      refine extUnfoldWhnfCoreCastH hs hext hv hm1 hfpSab1 ⟨aE, hdA1, hlcA, hcohA, htrA⟩ haT
        hWhnfCore
        (fun ec H' m' hbr' hm' =>
          hretErr H' ec m'
            (consumingStep2H_trans hc1
              (consumingStep2H_of_borrow (err := 0#32) hSsub1 ha1In hb1In hbr'))
            hm' (liveExprIn_mono_on hbr'.1 hfpSab1.1 ha1In hdA1)
            (liveExprIn_mono_on hbr'.1 hfpSab1.1 hb1In hdB1))
        fun wt H2 m2 hfrWt hm2 ⟨wt', ⟨wtE, hdwtE, hlcWt, hcohWt, htrWt⟩, hEqWt⟩ => ?_
      have hdB2 := liveExprIn_mono_on hfrWt.1.1 hfpSab1.1 hb1In hdB1
      have hfp2 := liveFootprint_mono_on hfp1 (LkHeapLeOn.anti hSsub1 hfrWt.1.1)
      let Swtb : BitVec 64 → Prop := HeapReach H2 (fun p => S p ∨ p = wt ∨ p = b)
      have hfpSwtb : LiveFootprint H2 Swtb :=
        liveFootprint_reach (hs.inv_noDangling hm2) fun p hp => by
          rcases hp with hSp | rfl | rfl
          · exact hfp2.2 p hSp
          · exact liveExprIn_liveObjAtH hdwtE
          · exact liveExprIn_liveObjAtH hdB2
      have hDropA : LkDecDropSafe H2 Swtb a :=
        lkDecDropSafe_left_of_fresh hfp1 (hs.inv_wf hm2) (hs.inv_noDangling hm2) hab1 hfrWt
      ecallCB hext hs.dec_drop_ok H2 Swtb Fr Δ lps k a m2 _ hm2 hfpSwtb hDropA
        fun _ H3 m3 hst3 hm3 => ?_
      have hc03 : ConsumingStep2H S H H3 a b wt b 0#32 :=
        consumingStep2H_trans hc1
          (consumingStep2H_replaceLeft (hs.inv_wf hm2) (hs.inv_noDangling hm2)
            (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrWt hst3)
      have hdwtE3 := liveExprIn_mono_on hst3.1 hfpSwtb.1 (TwoZoneReach.root (Or.inr (Or.inl rfl)))
        hdwtE
      have hdB3 :=
        liveExprIn_mono_on hst3.1 hfpSwtb.1 (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdB2
      ecallCB hext hs.dec_scalar_ok H3 Fr Δ lps k m3 _ hm3 fun _ m4 hm4 =>
        deltaStepQuickCastH hmE hs hext hm4 hfp hc03 hdwtE3 hdB3 hlcWt hlcB hcohWt hcohB
          htrWt htrB hpair (Or.inr ⟨Ta, hEqWt⟩) (stepEqCastB_refl bE b') hQuick hQ
  have hunfRight : ∀ {Tb} (hbT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' Tb)
      H1 m1, ConsumingStep2H S H H1 a b a b 0#32 → invH H1 Fr Δ lps k m1 →
      LiveExprIn H1 a aE → LiveExprIn H1 b bE →
      mTcUnfoldWhnfCore Γc rt tc b
        (fun ec => cDec1N Γc rt 4 (fun m'' => Q (a, b, 4#32, ec, ()) m''))
        (fun ws => cDec Γc rt b (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc a ws Q))) m1 :=
    fun {Tb} hbT H1 m1 hc1 hm1 hdA1 hdB1 => by
      have hfp1 := liveFootprint_mono_on hfp hc1.1
      have ⟨_, hba1Fn⟩ := hc1.2 S [] hfp (fun _ h => h) (fun _ h => nomatch h) hhsAB hhsBA
      let Sab1 : BitVec 64 → Prop := HeapReach H1 (fun p => S p ∨ p = a ∨ p = b)
      have hfpSab1 : LiveFootprint H1 Sab1 :=
        liveFootprint_reach (hs.inv_noDangling hm1) fun p hp => by
          rcases hp with hSp | rfl | rfl
          · exact hfp1.2 p hSp
          · exact liveExprIn_liveObjAtH hdA1
          · exact liveExprIn_liveObjAtH hdB1
      have hSsub1 : ∀ p, S p → Sab1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have ha1In : Sab1 a := TwoZoneReach.root (Or.inr (Or.inl rfl))
      have hb1In : Sab1 b := TwoZoneReach.root (Or.inr (Or.inr rfl))
      refine extUnfoldWhnfCoreCastH hs hext hv hm1 hfpSab1 ⟨bE, hdB1, hlcB, hcohB, htrB⟩ hbT
        hWhnfCore
        (fun ec H' m' hbr' hm' =>
          hretErr H' ec m'
            (consumingStep2H_trans hc1
              (consumingStep2H_of_borrow (err := 0#32) hSsub1 ha1In hb1In hbr'))
            hm' (liveExprIn_mono_on hbr'.1 hfpSab1.1 ha1In hdA1)
            (liveExprIn_mono_on hbr'.1 hfpSab1.1 hb1In hdB1))
        fun ws H2 m2 hfrWs hm2 ⟨ws', ⟨wsE, hdwsE, hlcWs, hcohWs, htrWs⟩, hEqWs⟩ => ?_
      have hdA2 := liveExprIn_mono_on hfrWs.1.1 hfpSab1.1 ha1In hdA1
      have hfp2 := liveFootprint_mono_on hfp1 (LkHeapLeOn.anti hSsub1 hfrWs.1.1)
      let Saws : BitVec 64 → Prop := HeapReach H2 (fun p => S p ∨ p = a ∨ p = ws)
      have hfpSaws : LiveFootprint H2 Saws :=
        liveFootprint_reach (hs.inv_noDangling hm2) fun p hp => by
          rcases hp with hSp | rfl | rfl
          · exact hfp2.2 p hSp
          · exact liveExprIn_liveObjAtH hdA2
          · exact liveExprIn_liveObjAtH hdwsE
      have hDropB : LkDecDropSafe H2 Saws b :=
        lkDecDropSafe_right_of_fresh hfp1 (hs.inv_wf hm2) (hs.inv_noDangling hm2) (hba1Fn rfl) hfrWs
      ecallCB hext hs.dec_drop_ok H2 Saws Fr Δ lps k b m2 _ hm2 hfpSaws hDropB
        fun _ H3 m3 hst3 hm3 => ?_
      have hc03 : ConsumingStep2H S H H3 a b a ws 0#32 :=
        consumingStep2H_trans hc1
          (consumingStep2H_replaceRight (hs.inv_wf hm2) (hs.inv_noDangling hm2)
            (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrWs hst3)
      have hdA3 :=
        liveExprIn_mono_on hst3.1 hfpSaws.1 (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdA2
      have hdwsE3 := liveExprIn_mono_on hst3.1 hfpSaws.1 (TwoZoneReach.root (Or.inr (Or.inr rfl)))
        hdwsE
      ecallCB hext hs.dec_scalar_ok H3 Fr Δ lps k m3 _ hm3 fun _ m4 hm4 =>
        deltaStepQuickCastH hmE hs hext hm4 hfp hc03 hdA3 hdwsE3 hlcA hlcWs hcohA hcohWs
          htrA htrWs hpair (stepEqCastB_refl aE a') (Or.inr ⟨Tb, hEqWs⟩) hQuick hQ
  dsimp only [leanTcLazyDeltaReductionStepSpec, mTcStPool, mRd64]
  obtain ⟨envP, R, hptrs⟩ := ho.inv_ptrs hm
  refine ⟨st, cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R,
    by fperm hptrs, pool, cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆ R,
    by fperm hptrs, ?_⟩
  ecallCB hext ho.isDelta_ok H Fr Δ lps k a aE m _ hm hdAE fun dt H1 m1 hext1 hm1 hdt => ?_
  have hdBE1 : LiveExprIn H1 b bE := liveExprIn_mono hext1.1 hdBE
  ecallCB hext ho.isDelta_ok H1 Fr Δ lps k b bE m1 _ hm1 hdBE1 fun ds H2 m2 hext2 hm2 hds => ?_
  have hext12 : LkHeapExt H H2 := LkHeapExt.trans hext1 hext2
  have hfp2 := liveFootprint_mono_on hfp hext12.1.to_on
  have hdAE2 := liveExprIn_mono hext12.1 hdAE
  have hdBE2 := liveExprIn_mono hext2.1 hdBE1
  have hc02 : ConsumingStep2H S H H2 a b a b 0#32 := consumingStep2H_of_heapExt hext12
  dsimp only
  by_cases h00 : dt = 0#64 ∧ ds = 0#64
  · rw [ite_eq_left h00]
    exact extDec1NCastH hs hext 4 hm2 fun m3 hm3 =>
      hQ a b 1#32 0#32 H2 m3 hc02 hm3 (liveExprIn_liveObjAtH hdBE2) fun _ =>
        ⟨fun hc => absurd hc (by decide), fun _ =>
          ⟨aE, bE, a', b', hdAE2, hdBE2, hlcA, hlcB, hcohA, hcohB, htrA, htrB,
           stepEqCastB_refl aE a', stepEqCastB_refl bE b'⟩⟩
  · rw [ite_eq_right h00]
    let Sab2 : BitVec 64 → Prop := HeapReach H2 (fun p => S p ∨ p = a ∨ p = b)
    have hfpSab2 : LiveFootprint H2 Sab2 :=
      liveFootprint_reach (hs.inv_noDangling hm2) fun p hp => by
        rcases hp with hSp | rfl | rfl
        · exact hfp2.2 p hSp
        · exact liveExprIn_liveObjAtH hdAE2
        · exact liveExprIn_liveObjAtH hdBE2
    have hSsub2 : ∀ p, S p → Sab2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have ha2In : Sab2 a := TwoZoneReach.root (Or.inr (Or.inl rfl))
    have hb2In : Sab2 b := TwoZoneReach.root (Or.inr (Or.inr rfl))
    by_cases h10 : dt ≠ 0#64 ∧ ds = 0#64
    · rw [ite_eq_left h10]
      obtain ⟨_, nmT, lsT, argsT, _, haEq, _⟩ := hdt h10.1
      obtain ⟨Ta, haT⟩ := pairCastB_left_typed_of_ne_sort hpair
        (fun uE h => foldl_app_const_ne_sort (haEq ▸ h))
      have hdoRightTyped : ∀ {Tb}, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' Tb →
          cCall Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, b, ())
            (fun (ok, hvP, sn, err, ()) m3 =>
              if ok = false then cDec1N Γc rt 4 (fun m' => Q (a, b, 4#32, err, ()) m') m3
              else if hvP = true then
                cDec Γc rt b (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc a sn Q)) m3
              else mTcUnfoldWhnfCore Γc rt tc a
                (fun ec => cDec1N Γc rt 4 (fun m' => Q (a, b, 4#32, ec, ()) m'))
                (fun wt => cDec Γc rt a (cDec Γc rt 1#64
                  (leanTcDeltaStepQuick Γc rt tc wt b Q))) m3) m2 := fun {Tb} hbT => by
        refine cCall_directCB (hUnfProj hm2 hfpSab2 hb2In ⟨bE, hdBE2, hlcB, hcohB, htrB⟩ hbT
          fun ok hvP sn err H3 m3 hbr3 hm3 hsn => ?_)
        have hc03 := consumingStep2H_trans hc02
          (consumingStep2H_of_borrow (err := 0#32) hSsub2 ha2In hb2In hbr3)
        have hdAE3 := liveExprIn_mono_on hbr3.1 hfpSab2.1 ha2In hdAE2
        have hdBE3 := liveExprIn_mono_on hbr3.1 hfpSab2.1 hb2In hdBE2
        dsimp only; cases ok
        · simp only [↓reduceIte]; exact hretErr H3 err m3 hc03 hm3 hdAE3 hdBE3
        · simp only [Bool.true_eq_false, ↓reduceIte]; cases hvP
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hunfLeft haT H3 m3 hc03 hm3 hdAE3 hdBE3
          · simp only [↓reduceIte]
            obtain ⟨hfrSn, sn', ⟨snE, hdsnE, hlcSn, hcohSn, htrSn⟩, hEqSn⟩ := hsn rfl rfl
            have hfp3 := liveFootprint_mono_on hfp2 (LkHeapLeOn.anti hSsub2 hbr3.1)
            let Sasn : BitVec 64 → Prop := HeapReach H3 (fun p => S p ∨ p = a ∨ p = sn)
            have hfpSasn : LiveFootprint H3 Sasn :=
              liveFootprint_reach (hs.inv_noDangling hm3) fun p hp => by
                rcases hp with hSp | rfl | rfl
                · exact hfp3.2 p hSp
                · exact liveExprIn_liveObjAtH hdAE3
                · exact liveExprIn_liveObjAtH hdsnE
            have hDropB : LkDecDropSafe H3 Sasn b :=
              lkDecDropSafe_right_of_fresh hfp2 (hs.inv_wf hm3) (hs.inv_noDangling hm3)
                (lkHandlesSafe_mono_ext hext12 hhsBA) hfrSn
            ecallCB hext hs.dec_drop_ok H3 Sasn Fr Δ lps k b m3 _ hm3 hfpSasn hDropB
              fun _ H4 m4 hst4 hm4 => ?_
            have hc04 : ConsumingStep2H S H H4 a b a sn 0#32 :=
              consumingStep2H_trans hc02
                (consumingStep2H_replaceRight (hs.inv_wf hm3) (hs.inv_noDangling hm3)
                  (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrSn hst4)
            have hdAE4 := liveExprIn_mono_on hst4.1 hfpSasn.1
              (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdAE3
            have hdsnE4 := liveExprIn_mono_on hst4.1 hfpSasn.1
              (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdsnE
            ecallCB hext hs.dec_scalar_ok H4 Fr Δ lps k m4 _ hm4 fun _ m5 hm5 =>
              deltaStepQuickCastH hmE hs hext hm5 hfp hc04 hdAE4 hdsnE4 hlcA hlcSn hcohA hcohSn
                htrA htrSn hpair (stepEqCastB_refl aE a') (Or.inr ⟨Tb, hEqSn⟩) hQuick hQ
      rcases pairCastB_right_typed_or_sort hpair with ⟨_, hbT⟩ | ⟨uE, u', hbSort, hbV, huL⟩
      · exact hdoRightTyped hbT
      · by_cases hB : InBound (u'.eval v + 1)
        · exact hdoRightTyped (hbV ▸ HasTypeCastB.sort (lkLevelToVLevel_wf huL) hB)
        · refine cCall_directCB (hUnfProjSort hm2 hfpSab2 hb2In (hbSort ▸ hdBE2) (Or.inr hbSort)
            huL hB fun ok hvP _ err H3 m3 hbr3 hm3 hno => ?_)
          have hc03 := consumingStep2H_trans hc02
            (consumingStep2H_of_borrow (err := 0#32) hSsub2 ha2In hb2In hbr3)
          have hdAE3 := liveExprIn_mono_on hbr3.1 hfpSab2.1 ha2In hdAE2
          have hdBE3 := liveExprIn_mono_on hbr3.1 hfpSab2.1 hb2In hdBE2
          dsimp only; cases ok
          · simp only [↓reduceIte]; exact hretErr H3 err m3 hc03 hm3 hdAE3 hdBE3
          · simp only [Bool.true_eq_false, ↓reduceIte]; cases hvP
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact hunfLeft haT H3 m3 hc03 hm3 hdAE3 hdBE3
            · exact False.elim (hno rfl rfl)
    · rw [ite_eq_right h10]
      by_cases h01 : dt = 0#64 ∧ ds ≠ 0#64
      · rw [ite_eq_left h01]
        obtain ⟨_, nmS, lsS, argsS, _, hbEq, _⟩ := hds h01.2
        obtain ⟨Tb, hbT⟩ := pairCastB_right_typed_of_ne_sort hpair
          (fun uE h => foldl_app_const_ne_sort (hbEq ▸ h))
        have hdoLeftTyped : ∀ {Ta}, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' Ta →
            cCall Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, a, ())
              (fun (ok, hvP, tn, err, ()) m3 =>
                if ok = false then cDec1N Γc rt 4 (fun m' => Q (a, b, 4#32, err, ()) m') m3
                else if hvP = true then
                  cDec Γc rt a (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc tn b Q)) m3
                else mTcUnfoldWhnfCore Γc rt tc b
                  (fun ec => cDec1N Γc rt 4 (fun m' => Q (a, b, 4#32, ec, ()) m'))
                  (fun ws => cDec Γc rt b (cDec Γc rt 1#64
                    (leanTcDeltaStepQuick Γc rt tc a ws Q))) m3) m2 := fun {Ta} haT => by
          refine cCall_directCB (hUnfProj hm2 hfpSab2 ha2In ⟨aE, hdAE2, hlcA, hcohA, htrA⟩ haT
            fun ok hvP tn err H3 m3 hbr3 hm3 htn => ?_)
          have hc03 := consumingStep2H_trans hc02
            (consumingStep2H_of_borrow (err := 0#32) hSsub2 ha2In hb2In hbr3)
          have hdAE3 := liveExprIn_mono_on hbr3.1 hfpSab2.1 ha2In hdAE2
          have hdBE3 := liveExprIn_mono_on hbr3.1 hfpSab2.1 hb2In hdBE2
          dsimp only; cases ok
          · simp only [↓reduceIte]; exact hretErr H3 err m3 hc03 hm3 hdAE3 hdBE3
          · simp only [Bool.true_eq_false, ↓reduceIte]; cases hvP
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact hunfRight hbT H3 m3 hc03 hm3 hdAE3 hdBE3
            · simp only [↓reduceIte]
              obtain ⟨hfrTn, tn', ⟨tnE, hdtnE, hlcTn, hcohTn, htrTn⟩, hEqTn⟩ := htn rfl rfl
              have hfp3 := liveFootprint_mono_on hfp2 (LkHeapLeOn.anti hSsub2 hbr3.1)
              let Stnb : BitVec 64 → Prop := HeapReach H3 (fun p => S p ∨ p = tn ∨ p = b)
              have hfpStnb : LiveFootprint H3 Stnb :=
                liveFootprint_reach (hs.inv_noDangling hm3) fun p hp => by
                  rcases hp with hSp | rfl | rfl
                  · exact hfp3.2 p hSp
                  · exact liveExprIn_liveObjAtH hdtnE
                  · exact liveExprIn_liveObjAtH hdBE3
              have hDropA : LkDecDropSafe H3 Stnb a :=
                lkDecDropSafe_left_of_fresh hfp2 (hs.inv_wf hm3) (hs.inv_noDangling hm3)
                  (lkHandlesSafe_mono_ext hext12 hhsAB) hfrTn
              ecallCB hext hs.dec_drop_ok H3 Stnb Fr Δ lps k a m3 _ hm3 hfpStnb hDropA
                fun _ H4 m4 hst4 hm4 => ?_
              have hc04 : ConsumingStep2H S H H4 a b tn b 0#32 :=
                consumingStep2H_trans hc02
                  (consumingStep2H_replaceLeft (hs.inv_wf hm3) (hs.inv_noDangling hm3)
                    (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrTn hst4)
              have hdtnE4 := liveExprIn_mono_on hst4.1 hfpStnb.1
                (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdtnE
              have hdBE4 := liveExprIn_mono_on hst4.1 hfpStnb.1
                (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdBE3
              ecallCB hext hs.dec_scalar_ok H4 Fr Δ lps k m4 _ hm4 fun _ m5 hm5 =>
                deltaStepQuickCastH hmE hs hext hm5 hfp hc04 hdtnE4 hdBE4 hlcTn hlcB hcohTn hcohB
                  htrTn htrB hpair (Or.inr ⟨Ta, hEqTn⟩) (stepEqCastB_refl bE b') hQuick hQ
        rcases pairCastB_left_typed_or_sort hpair with ⟨_, haT⟩ | ⟨uE, u', haSort, haV, huL⟩
        · exact hdoLeftTyped haT
        · by_cases hB : InBound (u'.eval v + 1)
          · exact hdoLeftTyped (haV ▸ HasTypeCastB.sort (lkLevelToVLevel_wf huL) hB)
          · refine cCall_directCB (hUnfProjSort hm2 hfpSab2 ha2In (haSort ▸ hdAE2) (Or.inl haSort)
              huL hB fun ok hvP _ err H3 m3 hbr3 hm3 hno => ?_)
            have hc03 := consumingStep2H_trans hc02
              (consumingStep2H_of_borrow (err := 0#32) hSsub2 ha2In hb2In hbr3)
            have hdAE3 := liveExprIn_mono_on hbr3.1 hfpSab2.1 ha2In hdAE2
            have hdBE3 := liveExprIn_mono_on hbr3.1 hfpSab2.1 hb2In hdBE2
            dsimp only; cases ok
            · simp only [↓reduceIte]; exact hretErr H3 err m3 hc03 hm3 hdAE3 hdBE3
            · simp only [Bool.true_eq_false, ↓reduceIte]; cases hvP
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact hunfRight hbT H3 m3 hc03 hm3 hdAE3 hdBE3
              · exact False.elim (hno rfl rfl)
      · rw [ite_eq_right h01]
        have hdtNe : dt ≠ 0#64 := fun hz => h01 ⟨hz, fun hs0 => h00 ⟨hz, hs0⟩⟩
        have hdsNe : ds ≠ 0#64 := fun hz => h10 ⟨hdtNe, hz⟩
        obtain ⟨ciT, nmT, lsT, argsT, hdtCi1, haEq, hnmT⟩ := hdt hdtNe
        obtain ⟨ciS, nmS, lsS, argsS, hdsCi2, hbEq, hnmS⟩ := hds hdsNe
        obtain ⟨Ta, haT⟩ := pairCastB_left_typed_of_ne_sort hpair
          (fun uE h => foldl_app_const_ne_sort (haEq ▸ h))
        obtain ⟨Tb, hbT⟩ := pairCastB_right_typed_of_ne_sort hpair
          (fun uE h => foldl_app_const_ne_sort (hbEq ▸ h))
        have hdtCi2 : LiveCInfoIn H2 dt ciT := liveCInfoIn_mono hext2.1 hdtCi1
        ecallCB hext ho.cinfoHints_ok H2 Fr Δ lps k dt ciT m2 _ hm2 hdtCi2 fun ht ⟨rhT, hrhT⟩ => ?_
        ecallCB hext ho.cinfoHints_ok H2 Fr Δ lps k ds ciS m2 _ hm2 hdsCi2 fun hsH ⟨rhS, hrhS⟩ => ?_
        ecallCB hext ho.rhCompare_ok H2 Fr Δ lps k ht hsH rhT rhS m2 _ hm2 hrhT hrhS fun cmp => ?_
        dsimp only
        by_cases hc0 : cmp = 0#32
        · rw [ite_eq_left hc0]; exact hunfLeft haT H2 m2 hc02 hm2 hdAE2 hdBE2
        · rw [ite_eq_right hc0]
          by_cases hc2 : cmp = 2#32
          · rw [ite_eq_left hc2]; exact hunfRight hbT H2 m2 hc02 hm2 hdAE2 hdBE2
          · rw [ite_eq_right hc2]
            exact deltaStepEqHintsCastH hmE hs ho hext hv hm2 hfp2 hdAE2 hdBE2 hlcA hlcB
              hcohA hcohB htrA htrB hpair haT hbT
              (lkHandlesSafe_mono_ext hext12 hhsAB) (lkHandlesSafe_mono_ext hext12 hhsBA)
              hdtCi2 hdsCi2 haEq hbEq hnmT hnmS hQuick hWhnfCore hDefEqArgs
              fun a1 b1 stR errR H' m' hc' hm' hbL' hres =>
                hQ a1 b1 stR errR H' m' (consumingStep2H_trans hc02 hc') hm' hbL' hres

public section

/-- **Full 19-Rule `IsDefEqCastB` + `ConsumingStep2H` + `TcDefEqPairCastB` Proof of
`lean__tc_lazy_delta_reduction_step`** (NO `st ≠ 3#32 →` guard!), valid for ALL `InBound`
(including `Sort 0..8` with untyped `Sort 8`) via `TcCalleeUnfoldProjSortH`! -/
theorem lazy_delta_step_realizes_with_sortCastH {Frame : Type} {InBound bud env oc lkenv v okV rt
    pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps a b aE bE a' b' A m Q} (hv : okV lps) (hm : invH H Fr Δ lps k m)
    (hfp : LiveFootprint H S) (hdAE : LiveExprIn H a aE) (hdBE : LiveExprIn H b bE)
    (hlcA : lkExprLC aE) (hlcB : lkExprLC bE)
    (hcohA : TrExprCohSub InBound bud env oc lkenv lps v Δ aE)
    (hcohB : TrExprCohSub InBound bud env oc lkenv lps v Δ bE)
    (htrA : TrExprS env lkenv lps Δ aE a') (htrB : TrExprS env lkenv lps Δ bE b')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A)
    (hhsAB : LkHandlesSafe H S [a, b]) (hhsBA : LkHandlesSafe H S [b, a])
    (hQuick : TcCalleeQuickDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hWhnfCore : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hDefEqArgs : TcCalleeDefEqArgsH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hUnfProj : TcCalleeUnfoldProjH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hUnfProjSort : TcCalleeUnfoldProjSortH Frame rt tc invH Γc k Δ lps)
    (hQ : TcDeltaStepPostH Frame InBound bud env oc lkenv invH H S Fr k Δ lps v a b aE bE
      a' b' A Q) :
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False) :=
  lazy_delta_step_coreCastH hmE hs ho hext hv hm hfp hdAE hdBE hlcA hlcB hcohA hcohB htrA htrB
    hpair hhsAB hhsBA hQuick hWhnfCore hDefEqArgs hUnfProj
    (fun hm' hfp' hSx' hdx' _ _ _ hQ' => hUnfProjSort hm' hfp' hSx' hdx' hQ') hQ

/-- Exact verbatim `UnivTcFullCicCic3.TcLowerDefEqInvH.lazy_delta_step_realizes` whenever every
bare `.sort` operand lies within `InBound (u'.eval v + 1)` (`Sort 0..7` in `Sort 0..8`, or
unconditionally at `InBound := fun _ => True`). -/
theorem lazy_delta_step_realizes_typedCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool
    st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps a b aE bE a' b' A m Q} (hv : okV lps) (hm : invH H Fr Δ lps k m)
    (hfp : LiveFootprint H S) (hdAE : LiveExprIn H a aE) (hdBE : LiveExprIn H b bE)
    (hlcA : lkExprLC aE) (hlcB : lkExprLC bE)
    (hcohA : TrExprCohSub InBound bud env oc lkenv lps v Δ aE)
    (hcohB : TrExprCohSub InBound bud env oc lkenv lps v Δ bE)
    (htrA : TrExprS env lkenv lps Δ aE a') (htrB : TrExprS env lkenv lps Δ bE b')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A)
    (hSortOk : (∀ uE u', aE = .sort uE → lkLevelToVLevel lps uE = some u' →
        InBound (u'.eval v + 1)) ∧
      (∀ uE u', bE = .sort uE → lkLevelToVLevel lps uE = some u' → InBound (u'.eval v + 1)))
    (hhsAB : LkHandlesSafe H S [a, b]) (hhsBA : LkHandlesSafe H S [b, a])
    (hQuick : TcCalleeQuickDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hWhnfCore : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hDefEqArgs : TcCalleeDefEqArgsH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hUnfProj : TcCalleeUnfoldProjH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hQ : TcDeltaStepPostH Frame InBound bud env oc lkenv invH H S Fr k Δ lps v a b aE bE
      a' b' A Q) :
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False) :=
  lazy_delta_step_coreCastH hmE hs ho hext hv hm hfp hdAE hdBE hlcA hlcB hcohA hcohB htrA htrB
    hpair hhsAB hhsBA hQuick hWhnfCore hDefEqArgs hUnfProj
    (fun _ _ _ _ hdisj huL hnb _ =>
      False.elim (hnb (hdisj.elim
        (fun ha => hSortOk.1 _ _ ha huL) (fun hb => hSortOk.2 _ _ hb huL))))
    hQ

/-- Exact verbatim `UnivTcFullCicCic3.TcLowerDefEqInvH.lazy_delta_step_realizes` at unbounded
`InBound := fun _ => True` (ZERO extra hypotheses!). -/
theorem lazy_delta_step_realizes_topCastH {Frame : Type} {bud env oc lkenv v okV rt pool st tc
    invH Γext Γc}
    (hmE : TcCastMeta (fun _ => True) bud env oc lkenv)
    (hs : TcLowerCicDeltaCastOpsH Frame (fun _ => True) bud env oc lkenv v okV rt pool st tc invH
      Γext)
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps a b aE bE a' b' A m Q} (hv : okV lps) (hm : invH H Fr Δ lps k m)
    (hfp : LiveFootprint H S) (hdAE : LiveExprIn H a aE) (hdBE : LiveExprIn H b bE)
    (hlcA : lkExprLC aE) (hlcB : lkExprLC bE)
    (hcohA : TrExprCohSub (fun _ => True) bud env oc lkenv lps v Δ aE)
    (hcohB : TrExprCohSub (fun _ => True) bud env oc lkenv lps v Δ bE)
    (htrA : TrExprS env lkenv lps Δ aE a') (htrB : TrExprS env lkenv lps Δ bE b')
    (hpair : TcDefEqPairCastB (fun _ => True) bud env oc lps v Δ aE bE a' b' A)
    (hhsAB : LkHandlesSafe H S [a, b]) (hhsBA : LkHandlesSafe H S [b, a])
    (hQuick : TcCalleeQuickDefEqH Frame (fun _ => True) bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hWhnfCore : TcCalleeLkWhnfCoreH Frame (fun _ => True) bud env oc lkenv tc invH Γc k Δ lps v)
    (hDefEqArgs : TcCalleeDefEqArgsH Frame (fun _ => True) bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hUnfProj : TcCalleeUnfoldProjH Frame (fun _ => True) bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hQ : TcDeltaStepPostH Frame (fun _ => True) bud env oc lkenv invH H S Fr k Δ lps v a b aE bE
      a' b' A Q) :
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False) :=
  lazy_delta_step_realizes_typedCastH hmE hs ho hext hv hm hfp hdAE hdBE hlcA hlcB hcohA hcohB
    htrA htrB hpair ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ hhsAB hhsBA hQuick hWhnfCore
    hDefEqArgs hUnfProj hQ

end

/-! ## 2. `lazy_delta_proj_realizesCastH` (Exact `st ≠ 2#32 →` Polarity & `BorrowStepH`) -/

private theorem lazyDeltaProjLoopCastH_aux {Frame : Type} {InBound bud env oc lkenv v okV rt pool
    st tc invH Γext Γc}
    (hdm : TcDeltaCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 H1 H2 S Fr kOut Δ lps te se sn idx snN idxN te' se' teTy seTy teTyB seTyB tN' sN'
      tProjTy sProjTy A Ts Q}
    (hfp0 : LiveFootprint H0 S) (hSsn : S sn) (hSidx : S idx)
    (hfrTe : FreshOwnedH H0 H1 S te)
    (hfrSe : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = te)) se)
    (htrPT : TrProj env lkenv lps.length Δ.toVCtx snN idxN te' teTy tN' tProjTy)
    (htrPS : TrProj env lkenv lps.length Δ.toVCtx snN idxN se' seTy sN' sProjTy)
    (htT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A)
    (hsT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx sN' Ts)
    (hStep : TcCalleeLazyDeltaStepH Frame InBound bud env oc lkenv rt tc invH Γc kOut Δ lps v)
    (hReduceProj : TcCalleeReduceProjCoreH Frame InBound bud env oc lkenv tc invH Γc kOut Δ lps v)
    (hDefEqCore : TcCalleeDefEqCoreH Frame InBound bud env oc lkenv rt tc invH Γc kOut Δ lps v)
    (k : Nat) (hk : k ≤ kOut) (H : LkHeapMap) (a b : BitVec 64) (a' b' : VExpr) (m : Mem 64)
    (hc : ConsumingStep2H S H2 H te se a b 0#32)
    (hm : invH H Fr Δ lps k m)
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN)
    (hda : denVOfHC InBound bud env oc lkenv lps v H Δ a a')
    (hdb : denVOfHC InBound bud env oc lkenv lps v H Δ b b')
    (hdeqA : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx te' a' teTyB)
    (hdeqB : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx se' b' seTyB)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps kOut m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') :
    leanTcLazyDeltaProjLoop Γc rt tc sn idx Q (k + 1) a b m := by
  have hSsubTe : ∀ p, S p → HeapReach H1 (fun q => S q ∨ q = te) p :=
    fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hle02 : LkHeapLeOn S H0 H2 :=
    LkHeapLeOn.trans hfrTe.1.1 (LkHeapLeOn.anti hSsubTe hfrSe.1.1)
  have hfpH : LiveFootprint H S := liveFootprint_mono_on hfp0 (LkHeapLeOn.trans hle02 hc.1)
  have ⟨hab, hbaFn⟩ := handlesSafe2_of_fresh2_consuming_castB hfp0 hfrTe hfrSe hc
  have hdropToBr : ∀ {Hx mx x y errC k1} (hk1 : k1 ≤ kOut)
      (hcX : ConsumingStep2H S H2 Hx te se x y errC) (hlby : LkLiveObjAtH Hx y)
      (hmx : invH Hx Fr Δ lps k1 mx) (res : Tup Val tExpB),
      (res.1 = true → res.2.1 = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A) →
      cDec Γc rt x (cDec Γc rt y (fun m'' => Q res m'')) mx := by
    intro Hx mx x y errC k1 hk1 hcX hlby hmx res hres
    rcases res with ⟨ok, eq, errR, ⟨⟩⟩
    have hfpX : LiveFootprint Hx S := liveFootprint_mono_on hfp0 (LkHeapLeOn.trans hle02 hcX.1)
    have hSafeX : LkHandlesSafe Hx S [x, y] :=
      (handlesSafe2_of_fresh2_consuming_castB hfp0 hfrTe hfrSe hcX).1
    refine extDropHandleCastH hs hext hmx hfpX (fun z hz => by
      simp only [List.mem_singleton] at hz; subst hz; exact hlby) hSafeX
      fun H4 m4 hd1 hm4 hSafe4 => ?_
    have hsubSy : ∀ q, HeapReach Hx (fun p => S p ∨ p = y) q →
        HeapReach Hx (fun p => S p ∨ ∃ z ∈ [y], p = z) q := by
      intro q hq; induction hq with
      | root hr =>
        exact TwoZoneReach.root (hr.elim Or.inl fun h => Or.inr ⟨y, List.mem_cons_self, h⟩)
      | step _ hc' ih => exact TwoZoneReach.step ih hc'
    have hd1' : LkDecStep (HeapReach Hx (fun p => S p ∨ p = y)) x Hx H4 :=
      lkDecStep_anti_castB hsubSy hd1
    have hfp4 : LiveFootprint H4 S :=
      liveFootprint_mono_on hfpX
        (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hd1'.1)
    refine extDropHandleCastH (hs0 := []) hs hext hm4 hfp4 (fun _ h => nomatch h) hSafe4
      fun H5 m5 hd2 hm5 _ => ?_
    have hd2' : LkDecStep S y H4 H5 :=
      lkDecStep_anti_castB (fun _ hp => TwoZoneReach.root (Or.inl hp)) hd2
    exact hQ ok eq errR H5 m5
      (consumingStep2H_drop2_to_borrow hfp0 (hs.inv_wf hmx) (hs.inv_noDangling hmx)
        (hs.inv_wf hm4) (hs.inv_noDangling hm4) (hs.inv_wf hm5) (hs.inv_noDangling hm5)
        hfrTe hfrSe hcX hd1' hd2') (hs.inv_mono hk1 hm5) hres
  dsimp only [leanTcLazyDeltaProjLoop]
  obtain ⟨flV, Rfl, hmfl, hfle, hupd⟩ := hs.inv_fuel H Fr Δ lps k m hm
  refine ⟨flV, Rfl, hmfl, ?_⟩
  by_cases hfl0 : flV = 0#64
  · rw [ite_eq_left hfl0]
    let Sab : BitVec 64 → Prop := HeapReach H (fun p => S p ∨ p = a ∨ p = b)
    have hfpSab : LiveFootprint H Sab :=
      liveFootprint_reach (hs.inv_noDangling hm) fun p hp => by
        rcases hp with hSp | rfl | rfl
        · exact hfpH.2 p hSp
        · exact denVOfHC_liveObjAtH hda
        · exact denVOfHC_liveObjAtH hdb
    have hSsub : ∀ p, S p → Sab p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have haIn : Sab a := TwoZoneReach.root (Or.inr (Or.inl rfl))
    have hbIn : Sab b := TwoZoneReach.root (Or.inr (Or.inr rfl))
    refine extFailCastH hs hext hm hfpSab fun ec H' m' hbr' hm' => ?_
    exact hdropToBr hk
      (consumingStep2H_trans hc (consumingStep2H_of_borrow (err := 0#32) hSsub haIn hbIn hbr'))
      (lkLiveObjAtH_mono_on hbr'.1 hbIn (denVOfHC_liveObjAtH hdb)) hm' (false, false, ec, ())
      fun hcF => by cases hcF
  · rw [ite_eq_right hfl0]; intro m1 hm1
    have hflpos : 0 < flV.toNat := by
      have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
    cases k with
    | zero => omega
    | succ k' =>
      have hk'le : k' ≤ kOut := by omega
      have hm1' : invH H Fr Δ lps k' m1 := hs.inv_mono (by omega) (hupd hfl0 m1 hm1)
      obtain ⟨aE, hdAE, hlcA, hcohA, htrA⟩ := hda
      obtain ⟨bE, hdBE, hlcB, hcohB, htrB⟩ := hdb
      refine cCall_directCB (hStep hk'le hm1' hfpH hdAE hdBE hlcA hlcB hcohA hcohB htrA htrB
        (IsDefEqCastB.refl_r hdeqA) (IsDefEqCastB.refl_r hdeqB) hab (hbaFn rfl)
        fun a1 b1 st err H3 m2 hcStep hm2 hlb1 hstep => ?_)
      have hc03 : ConsumingStep2H S H2 H3 te se a1 b1 err := consumingStep2H_trans hc hcStep
      have hfp3 : LiveFootprint H3 S := liveFootprint_mono_on hfpH hcStep.1
      have hdecPair : ∀ Hx mx res (hcX : ConsumingStep2H S H2 Hx te se a1 b1 err),
          invH Hx Fr Δ lps k' mx → LkLiveObjAtH Hx b1 →
          (res.1 = true → res.2.1 = true →
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A) →
          cDec1N Γc rt 2 (cDec Γc rt a1 (cDec Γc rt b1 (fun m'' => Q res m''))) mx :=
        fun Hx mx res hcX hmx hlbx hres =>
          extDec1NCastH hs hext 2 hmx fun m3 hm3 => hdropToBr hk'le hcX hlbx hm3 res hres
      refine extDec1NCastH hs hext 4 hm2 fun m3 hm3 => ?_
      by_cases herr : err ≠ 0#32
      · rw [ite_eq_left herr]
        exact hdecPair H3 m3 (false, false, err, ()) hc03 hm3 hlb1 fun hcF => by cases hcF
      · rw [ite_eq_right herr]
        have herr0 : err = 0#32 := Decidable.of_not_not herr
        have hc03z : ConsumingStep2H S H2 H3 te se a1 b1 0#32 := herr0 ▸ hc03
        obtain ⟨hEq2, hRed⟩ := hstep herr0
        by_cases hs2 : st = 2#32
        · rw [ite_eq_left hs2]
          have hAB := hEq2 hs2
          have hBSe := hdm.castMeta.metaCast.defeq_cast (.symm hdeqB) (IsDefEqCastB.refl_r hAB)
          have hTeSe : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx te' se' teTyB :=
            .trans hdeqA (.trans hAB hBSe)
          exact hdecPair H3 m3 (true, true, 0#32, ()) hc03 hm3 hlb1 fun _ _ =>
            hdm.proj_congr htrPT htrPS hTeSe htT hsT
        · rw [ite_eq_right hs2]
          obtain ⟨a1', b1', hda1, hdb1, hdaEq, hdbEq⟩ := hRed hs2
          have hdeqA1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx te' a1' teTyB :=
            .trans hdeqA hdaEq
          have hdeqB1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx se' b1' seTyB :=
            .trans hdeqB hdbEq
          have hsn3 : LiveNameIn H3 sn snN := liveNameIn_mono_on hcStep.1 hfpH.1 hSsn hsn
          have hidx3 : LiveNatIn H3 idx idxN := liveNatIn_mono_on hcStep.1 hSidx hidx
          by_cases h13 : st = 1#32 ∨ st = 3#32
          · rw [ite_eq_left h13]
            let Sab3 : BitVec 64 → Prop := HeapReach H3 (fun p => S p ∨ p = a1 ∨ p = b1)
            have hfpSab3 : LiveFootprint H3 Sab3 :=
              liveFootprint_reach (hs.inv_noDangling hm3) fun p hp => by
                rcases hp with hSp | rfl | rfl
                · exact hfp3.2 p hSp
                · exact denVOfHC_liveObjAtH hda1
                · exact denVOfHC_liveObjAtH hdb1
            have hSsub3 : ∀ p, S p → Sab3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
            have ha1In3 : Sab3 a1 := TwoZoneReach.root (Or.inr (Or.inl rfl))
            have hb1In3 : Sab3 b1 := TwoZoneReach.root (Or.inr (Or.inr rfl))
            have hfb : ∀ Hx mx, BorrowStepH Sab3 H3 Hx → invH Hx Fr Δ lps k' mx →
                cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a1, b1, ())
                  (fun res => cDec1N Γc rt 2 (cDec Γc rt a1 (cDec Γc rt b1
                    (fun m'' => Q res m'')))) mx := fun Hx mx hbrx hmx => by
              have hfpSabX := liveFootprint_mono_on hfpSab3 hbrx.1
              have hdaX := denVOfHC_mono_on hbrx.1 hfpSab3.1 ha1In3 hda1
              have hdbX := denVOfHC_mono_on hbrx.1 hfpSab3.1 hb1In3 hdb1
              obtain ⟨a1E, hda1E, hlcA1, hcohA1, htrA1⟩ := hdaX
              obtain ⟨b1E, hdb1E, hlcB1, hcohB1, htrB1⟩ := hdbX
              refine cCall_directCB (hDefEqCore hk'le hmx hfpSabX ha1In3 hb1In3 hda1E hdb1E
                hlcA1 hlcB1 hcohA1 hcohB1 htrA1 htrB1
                (tcDefEqPairCastB_of_typed (IsDefEqCastB.refl_r hdeqA1)
                  (IsDefEqCastB.refl_r hdeqB1))
                fun ok eq errD H5 m5 hbr5 hm5 hdeqD => ?_)
              have hbr35 := borrowStepH_trans hbrx hbr5
              have hc05 : ConsumingStep2H S H2 H5 te se a1 b1 err :=
                consumingStep2H_trans hc03z
                  (consumingStep2H_of_borrow (err := err) hSsub3 ha1In3 hb1In3 hbr35)
              exact hdecPair H5 m5 (ok, eq, errD, ()) hc05 hm5
                (lkLiveObjAtH_mono_on hbr35.1 hb1In3 (denVOfHC_liveObjAtH hdb1))
                fun hok heq => by
                  have hA1B1 := hdeqD hok heq
                  have hB1Se :=
                    hdm.castMeta.metaCast.defeq_cast (.symm hdeqB1) (IsDefEqCastB.refl_r hA1B1)
                  exact hdm.proj_congr htrPT htrPS (.trans hdeqA1 (.trans hA1B1 hB1Se)) htT hsT
            ecallCB hext hs.toProjIdx_ok H3 Fr Δ lps k' idx idxN m3 _ hm3 hidx3
              fun idxV m4 hm4 hidxV => ?_
            dsimp only
            by_cases hff : idxV = 0xFFFFFFFFFFFFFFFF#64
            · rw [ite_eq_left hff]; exact hfb H3 m4 (borrowStepH_refl Sab3 H3) hm4
            · rw [ite_eq_right hff]
              have hidxEq : idxV.toNat = idxN := hidxV hff
              refine cCall_directCB (hReduceProj hk'le hm4 hfpSab3 ha1In3 hda1 hsn3 hidxEq
                hdeqA1 htrPT htT fun rawPt H5 m5 hbr5 hm5 hpt => ?_)
              refine extAdoptTcOptResCastH hs hext hfpSab3 hbr5 hm5 (fun h0 => (hpt h0).1)
                (fun ec H' m' hbr' hm' =>
                  hdecPair H' m' (false, false, ec, ())
                    (consumingStep2H_trans hc03z
                      (consumingStep2H_of_borrow (err := err) hSsub3 ha1In3 hb1In3 hbr'))
                    hm' (lkLiveObjAtH_mono_on hbr'.1 hb1In3 (denVOfHC_liveObjAtH hdb1))
                    fun hcF => by cases hcF)
                (hfb H5 m5 hbr5 hm5) fun hpt0 => ?_
              obtain ⟨hfrPt, pt', hdpt, hEqPt⟩ := hpt hpt0
              have hfpSab5 := liveFootprint_mono_on hfpSab3 hbr5.1
              have hdb15 := denVOfHC_mono_on hbr5.1 hfpSab3.1 hb1In3 hdb1
              have hsn5 := liveNameIn_mono_on hbr5.1 hfpSab3.1 (hSsub3 sn hSsn) hsn3
              let Spt5 : BitVec 64 → Prop := HeapReach H5 (fun p => Sab3 p ∨ p = rawPt)
              have hfpSpt5 : LiveFootprint H5 Spt5 :=
                liveFootprint_reach (hs.inv_noDangling hm5) fun p hp =>
                  hp.elim (hfpSab5.2 p) (· ▸ denVOfHC_liveObjAtH hdpt)
              have hSabSub5 : ∀ p, Sab3 p → Spt5 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
              have hPtIn5 : Spt5 rawPt := TwoZoneReach.root (Or.inr rfl)
              refine cCall_directCB (hReduceProj hk'le hm5 hfpSpt5 (hSabSub5 b1 hb1In3) hdb15 hsn5
                hidxEq hdeqB1 htrPS hsT fun rawPs H6 m6 hbr6 hm6 hps => ?_)
              refine extAdoptTcOptResCastH hs hext hfpSpt5 hbr6 hm6 (fun h0 => (hps h0).1)
                (fun ec H' m' hbr' hm' => by
                  have hfrPt' := freshOwnedH_comp_borrow hfpSab3 hSabSub5 hPtIn5
                    (hs.inv_wf hm') (hs.inv_noDangling hm') hfrPt hbr'
                  ecallCB hext hs.dec_drop_ok H' Sab3 Fr Δ lps k' rawPt m' _ hm'
                    (liveFootprint_mono_on hfpSab3 hfrPt'.1.1) hfrPt'.2.1 fun _ H7 m7 hst7 hm7 =>
                      let hbr37 := freshOwnedH_drop_to_borrow hfpSab3 (hs.inv_wf hm')
                        (hs.inv_noDangling hm') (hs.inv_wf hm7) (hs.inv_noDangling hm7) hfrPt' hst7
                      hdecPair H7 m7 (false, false, ec, ())
                        (consumingStep2H_trans hc03z
                          (consumingStep2H_of_borrow (err := err) hSsub3 ha1In3 hb1In3 hbr37))
                        hm7 (lkLiveObjAtH_mono_on hbr37.1 hb1In3 (denVOfHC_liveObjAtH hdb1))
                        fun hcF => by cases hcF)
                (by
                  have hfrPt6 := freshOwnedH_comp_borrow hfpSab3 hSabSub5 hPtIn5
                    (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrPt hbr6
                  ecallCB hext hs.dec_drop_ok H6 Sab3 Fr Δ lps k' rawPt m6 _ hm6
                    (liveFootprint_mono_on hfpSab3 hfrPt6.1.1) hfrPt6.2.1 fun _ H7 m7 hst7 hm7 =>
                      hfb H7 m7 (freshOwnedH_drop_to_borrow hfpSab3 (hs.inv_wf hm6)
                        (hs.inv_noDangling hm6) (hs.inv_wf hm7) (hs.inv_noDangling hm7) hfrPt6 hst7)
                        hm7)
                fun hps0 => ?_
              obtain ⟨hfrPs, ps', hdps, hEqPs⟩ := hps hps0
              have hdpt6 := denVOfHC_mono_on hbr6.1 hfpSpt5.1 hPtIn5 hdpt
              obtain ⟨ptE, hdptE6, hlcPt, hcohPt, htrPt⟩ := hdpt6
              obtain ⟨psE, hdpsE6, hlcPs, hcohPs, htrPs⟩ := hdps
              have hfpSpt6 := liveFootprint_mono_on hfpSpt5 hbr6.1
              let Sps6 : BitVec 64 → Prop := HeapReach H6 (fun p => Spt5 p ∨ p = rawPs)
              have hfpSps6 : LiveFootprint H6 Sps6 :=
                liveFootprint_reach (hs.inv_noDangling hm6) fun p hp =>
                  hp.elim (hfpSpt6.2 p) (· ▸ liveExprIn_liveObjAtH hdpsE6)
              have hSptSub6 : ∀ p, Spt5 p → Sps6 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
              have hPsIn6 : Sps6 rawPs := TwoZoneReach.root (Or.inr rfl)
              refine cCall_directCB (hDefEqCore hk'le hm6 hfpSps6 (hSptSub6 rawPt hPtIn5) hPsIn6
                hdptE6 hdpsE6 hlcPt hlcPs hcohPt hcohPs htrPt htrPs
                (tcDefEqPairCastB_of_typed (IsDefEqCastB.refl_r hEqPt) (IsDefEqCastB.refl_r hEqPs))
                fun ok eq errD H7 m7 hbr7 hm7 hptps => ?_)
              have hfrPs7 := freshOwnedH_comp_borrow hfpSpt5 hSptSub6 hPsIn6 (hs.inv_wf hm7)
                (hs.inv_noDangling hm7) hfrPs hbr7
              ecallCB hext hs.dec_drop_ok H7 Spt5 Fr Δ lps k' rawPs m7 _ hm7
                (liveFootprint_mono_on hfpSpt5 hfrPs7.1.1) hfrPs7.2.1 fun _ H8 m8 hst8 hm8 => ?_
              have hbr58 := freshOwnedH_drop_to_borrow hfpSpt5 (hs.inv_wf hm7)
                (hs.inv_noDangling hm7) (hs.inv_wf hm8) (hs.inv_noDangling hm8) hfrPs7 hst8
              have hfrPt8 := freshOwnedH_comp_borrow hfpSab3 hSabSub5 hPtIn5 (hs.inv_wf hm8)
                (hs.inv_noDangling hm8) hfrPt hbr58
              ecallCB hext hs.dec_drop_ok H8 Sab3 Fr Δ lps k' rawPt m8 _ hm8
                (liveFootprint_mono_on hfpSab3 hfrPt8.1.1) hfrPt8.2.1 fun _ H9 m9 hst9 hm9 => ?_
              have hbr39 := freshOwnedH_drop_to_borrow hfpSab3 (hs.inv_wf hm8)
                (hs.inv_noDangling hm8) (hs.inv_wf hm9) (hs.inv_noDangling hm9) hfrPt8 hst9
              exact hdecPair H9 m9 (ok, eq, errD, ())
                (consumingStep2H_trans hc03z
                  (consumingStep2H_of_borrow (err := err) hSsub3 ha1In3 hb1In3 hbr39))
                hm9 (lkLiveObjAtH_mono_on hbr39.1 hb1In3 (denVOfHC_liveObjAtH hdb1))
                fun hok heq => by
                  have hPtPs := hptps hok heq
                  have hPsS :=
                    hdm.castMeta.metaCast.defeq_cast (.symm hEqPs) (IsDefEqCastB.refl_r hPtPs)
                  exact .trans hEqPt (.trans hPtPs hPsS)
          · rw [ite_eq_right h13]
            exact extDec1NCastH hs hext 2 hm3 fun m4 hm4 =>
              lazyDeltaProjLoopCastH_aux hdm hs hext hfp0 hSsn hSidx hfrTe hfrSe htrPT htrPS
                htT hsT hStep hReduceProj hDefEqCore k' hk'le H3 a1 b1 a1' b1' m4 hc03z hm4
                hsn3 hidx3 hda1 hdb1 hdeqA1 hdeqB1 hQ
termination_by k

public section

/-- **Exact Verbatim `UnivTcFullCicCic3.TcLowerDefEqInvH.lazy_delta_proj_realizes` Proof**
directly over 19-rule `IsDefEqCastB` + `BorrowStepH` + `ConsumingStep2H` + polymorphic `Frame`
(with exact `st ≠ 2#32 →` polarity on `hStep` and zero `env.HasType → HasTypeCastB` conversion via
`trProj_inner_hasTypeCastB`!). -/
theorem lazy_delta_proj_realizesCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc
    invH Γext Γc}
    (hdm : TcDeltaCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps te se sn idx snN idxN teE seE tN' sN' A Ts m Q}
    (_hv : okV lps) (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hSte : S te) (hSse : S se) (hSsn : S sn) (hSidx : S idx)
    (hdte : LiveExprIn H te teE) (hdse : LiveExprIn H se seE)
    (hlcTe : lkExprLC teE) (hlcSe : lkExprLC seE)
    (hcohTe : TrExprCohSub InBound bud env oc lkenv lps v Δ teE)
    (hcohSe : TrExprCohSub InBound bud env oc lkenv lps v Δ seE)
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN)
    (htrT : TrExprS env lkenv lps Δ (.proj snN idxN teE) tN')
    (htrS : TrExprS env lkenv lps Δ (.proj snN idxN seE) sN')
    (htT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A)
    (hsT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx sN' Ts)
    (hStep : TcCalleeLazyDeltaStepH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hReduceProj : TcCalleeReduceProjCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hDefEqCore : TcCalleeDefEqCoreH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') :
    leanTcLazyDeltaProjReductionSpec Γc (rt, tc, te, se, sn, idx, ()) m Q
      (fun _ _ _ _ => False) := by
  cases htrT with
  | proj htrTe _ htrPT =>
    cases htrS with
    | proj htrSe _ htrPS =>
      obtain ⟨teTyB, hteTB⟩ := trProj_inner_hasTypeCastB hdm.castMeta htrPT htT
      obtain ⟨seTyB, hseTB⟩ := trProj_inner_hasTypeCastB hdm.castMeta htrPS hsT
      dsimp only [leanTcLazyDeltaProjReductionSpec]
      ecallCB hext hs.inc_ok H S Fr Δ lps k te m _ hm hfp (liveExprIn_liveObjAtH hdte)
        fun H1 m1 hbr1 hfrTe hm1 => ?_
      have hfp1 : LiveFootprint H1 S := liveFootprint_mono_on hfp hbr1.1
      have hdte1 := liveExprIn_mono_on hbr1.1 hfp.1 hSte hdte
      have hdse1 := liveExprIn_mono_on hbr1.1 hfp.1 hSse hdse
      let S1 : BitVec 64 → Prop := HeapReach H1 (fun p => S p ∨ p = te)
      have hfpS1 : LiveFootprint H1 S1 :=
        liveFootprint_reach (hs.inv_noDangling hm1) fun p hp =>
          hp.elim (hfp1.2 p) (· ▸ liveExprIn_liveObjAtH hdte1)
      have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      ecallCB hext hs.inc_ok H1 S1 Fr Δ lps k se m1 _ hm1 hfpS1 (liveExprIn_liveObjAtH hdse1)
        fun H2 m2 hbr2 hfrSe hm2 => ?_
      have hle02 : LkHeapLeOn S H H2 :=
        LkHeapLeOn.trans hbr1.1 (LkHeapLeOn.anti hSsub1 hbr2.1)
      have hdte2 := liveExprIn_mono_on hle02 hfp.1 hSte hdte
      have hdse2 := liveExprIn_mono_on hle02 hfp.1 hSse hdse
      have hsn2 := liveNameIn_mono_on hle02 hfp.1 hSsn hsn
      have hidx2 := liveNatIn_mono_on hle02 hSidx hidx
      exact ⟨k + 1, lazyDeltaProjLoopCastH_aux hdm hs hext hfp hSsn hSidx hfrTe hfrSe htrPT htrPS
        htT hsT hStep hReduceProj hDefEqCore k (Nat.le_refl k) H2 te se _ _ m2
        (consumingStep2H_refl S H2 te se 0#32) hm2 hsn2 hidx2
        ⟨teE, hdte2, hlcTe, hcohTe, htrTe⟩ ⟨seE, hdse2, hlcSe, hcohSe, htrSe⟩ hteTB hseTB hQ⟩

/-! ## 3. Second-Half `TcLowerDefEqDeltaPartCastH` Bundle & `TcLowerDefEqInvH` Patchers -/

/-- **Wave-D 19-Rule `IsDefEqCastB` + Polymorphic-`Frame` Second Half of `TcLowerDefEqInvH`**:
bundles ALL `5/5` second-half `DefEq` contracts (`const_after_delta_ok`, `fvar_after_delta_ok`,
`proj_match_after_delta_ok`, `lazy_delta_proj_realizes`, `lazy_delta_step_realizes_{with_sort,
typed}`) PLUS `try_unfold_proj_app_realizes` and `try_unfold_proj_app_sort_realizes` directly over
`SF-C2`'s `IsDefEqCastB` + `TcDefEqPairCastB` + `ConsumingStep2H` + `BorrowStepH` + polymorphic
`(Frame : Type)`! -/
structure TcLowerDefEqDeltaPartCastH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop) (Γext : Env) : Prop
    where
  const_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps pool' tN sN n1 l1 n2 l2 tN' sN' A m} {onErr : BitVec 32 → Mem 64 → Prop}
      {onNoName onNoLvl onEq : Mem 64 → Prop}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H tN (.const n1 l1) → LiveExprIn H sN (.const n2 l2) →
    TrExprS env lkenv lps Δ (.const n1 l1) tN' → TrExprS env lkenv lps Δ (.const n2 l2) sN' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A →
    (∃ Ts, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx sN' Ts) →
    (∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m') →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onNoName m') →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onNoLvl m') →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A → onEq m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m3 =>
        if neq = false then onNoName m3
        else cGet Γc tN 1#32 (fun tl => cGet Γc sN 1#32 (fun sl =>
          mTcLevelListEquiv Γc tc tl sl onErr (fun leq m4 =>
            if leq = true then onEq m4 else onNoLvl m4))) m3))) m
  fvar_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps pool' tN sN id1 id2 tN' sN' A m} {onNo onEq : Mem 64 → Prop},
    okV lps → invH H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H tN (.fvar id1) → LiveExprIn H sN (.fvar id2) →
    TrExprS env lkenv lps Δ (.fvar id1) tN' → TrExprS env lkenv lps Δ (.fvar id2) sN' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onNo m') →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A → onEq m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m4 => if neq = true then onEq m4 else onNo m4))) m
  proj_match_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps pool' tN sN sn1 i1 teE sn2 i2 seE m} {onNo : Mem 64 → Prop}
      {onMatch : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop},
    invH H Fr Δ lps k m → LiveFootprint H S → S tN → S sN →
    LiveExprIn H tN (.proj sn1 i1 teE) → LiveExprIn H sN (.proj sn2 i2 seE) →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onNo m') →
    (∀ te se sn2P ti2P H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      S te → S se → S sn2P → S ti2P →
      LiveExprIn H' te teE → LiveExprIn H' se seE → LiveNameIn H' sn2P sn1 → LiveNatIn H' ti2P i1 →
      sn1 = sn2 → i1 = i2 → onMatch te se sn2P ti2P m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m4 =>
        if neq = false then onNo m4
        else cGet Γc tN 1#32 (fun ti => cGet Γc sN 1#32 (fun si =>
          cCall1 Γc "lk_nat_beq" t3 i64 (pool', ti, si, ()) (fun ib m5 =>
            if ib = 0#64 then onNo m5
            else cGet Γc tN 2#32 (fun te => cGet Γc sN 2#32 (fun se =>
              cGet Γc tN 0#32 (fun sn2P => cGet Γc tN 1#32 (fun ti2P =>
                onMatch te se sn2P ti2P)))) m5))) m4))) m
  try_unfold_proj_app_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e e' A m Q}, invH H Fr Δ lps k m → LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') →
    leanTcTryUnfoldProjAppSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  try_unfold_proj_app_sort_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e uE m Q}, invH H Fr Δ lps k m → LiveExprIn H e (.sort uE) →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → False) → Q (ok, hv, r, err, ()) m') →
    leanTcTryUnfoldProjAppSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  lazy_delta_step_realizes_with_sort : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps a b aE bE a' b' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H a aE → LiveExprIn H b bE → lkExprLC aE → lkExprLC bE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ aE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ bE →
    TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
    TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A →
    LkHandlesSafe H S [a, b] → LkHandlesSafe H S [b, a] →
    TcCalleeQuickDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeDefEqArgsH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    TcCalleeUnfoldProjH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    TcCalleeUnfoldProjSortH Frame rt tc invH Γc k Δ lps →
    TcDeltaStepPostH Frame InBound bud env oc lkenv invH H S Fr k Δ lps v a b aE bE a' b' A Q →
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False)
  lazy_delta_step_realizes_typed : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps a b aE bE a' b' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H a aE → LiveExprIn H b bE → lkExprLC aE → lkExprLC bE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ aE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ bE →
    TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
    TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A →
    ((∀ uE u', aE = .sort uE → lkLevelToVLevel lps uE = some u' → InBound (u'.eval v + 1)) ∧
     (∀ uE u', bE = .sort uE → lkLevelToVLevel lps uE = some u' → InBound (u'.eval v + 1))) →
    LkHandlesSafe H S [a, b] → LkHandlesSafe H S [b, a] →
    TcCalleeQuickDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeDefEqArgsH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    TcCalleeUnfoldProjH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    TcDeltaStepPostH Frame InBound bud env oc lkenv invH H S Fr k Δ lps v a b aE bE a' b' A Q →
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False)
  lazy_delta_proj_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps te se sn idx snN idxN teE seE tN' sN' A Ts m Q}, okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S te → S se → S sn → S idx →
    LiveExprIn H te teE → LiveExprIn H se seE → lkExprLC teE → lkExprLC seE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ teE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ seE →
    LiveNameIn H sn snN → LiveNatIn H idx idxN →
    TrExprS env lkenv lps Δ (.proj snN idxN teE) tN' →
    TrExprS env lkenv lps Δ (.proj snN idxN seE) sN' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx sN' Ts →
    TcCalleeLazyDeltaStepH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    TcCalleeReduceProjCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeDefEqCoreH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') →
    leanTcLazyDeltaProjReductionSpec Γc (rt, tc, te, se, sn, idx, ()) m Q (fun _ _ _ _ => False)

/-- Master constructor of `TcLowerDefEqDeltaPartCastH` from `(TcDeltaCastMeta,
TcLowerCicDeltaCastOpsH, TcDeltaLowerOpsCastH)`. -/
theorem tcLowerDefEqDeltaPartCastH_of_lower {Frame : Type} {InBound bud env oc lkenv v okV rt pool
    st tc invH Γext}
    (hdm : TcDeltaCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) :
    TcLowerDefEqDeltaPartCastH Frame InBound bud env oc lkenv v okV rt tc invH Γext where
  const_after_delta_ok := fun hext => const_after_delta_okCastH hdm hs ho hext
  fvar_after_delta_ok := fun hext => fvar_after_delta_okCastH ho hext
  proj_match_after_delta_ok := fun hext => proj_match_after_delta_okCastH ho hext
  try_unfold_proj_app_realizes := fun hext => try_unfold_proj_app_realizesCastH hs ho hext
  try_unfold_proj_app_sort_realizes := fun hext => try_unfold_proj_app_sort_realizesCastH ho hext
  lazy_delta_step_realizes_with_sort := fun hext =>
    lazy_delta_step_realizes_with_sortCastH hdm.castMeta hs ho hext
  lazy_delta_step_realizes_typed := fun hext =>
    lazy_delta_step_realizes_typedCastH hdm.castMeta hs ho hext
  lazy_delta_proj_realizes := fun hext => lazy_delta_proj_realizesCastH hdm hs hext

/-- Concrete `LkLiveHeapInv` constructor reusing `SF-2d`'s 15 real compiled C0 specs via
`tcDeltaLowerOpsCastH_of_liveHeap`! -/
theorem tcLowerDefEqDeltaPartCastH_of_liveHeap {Frame : Type} {InBound bud env oc lkenv v okV rt
    pool st tc invH SLevEqv SFind Γext}
    (hdm : TcDeltaCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hb : TcLiveHeapBackedCastH Frame rt pool st tc invH)
    (he : TcLiveDeltaExternsCastH Frame rt pool st tc invH SLevEqv SFind Γext) :
    TcLowerDefEqDeltaPartCastH Frame InBound bud env oc lkenv v okV rt tc invH Γext :=
  tcLowerDefEqDeltaPartCastH_of_lower hdm hs (tcDeltaLowerOpsCastH_of_liveHeap hb he)

/-- Direct `LkConcreteHeapDen` / `(lkConcreteHeapDen rt).heapCore H` specialization! -/
theorem tcLowerDefEqDeltaPartCastH_of_concreteHeapCore {Frame : Type} {InBound bud env oc lkenv v
    okV rt pool st tc invH SLevEqv SFind Γext}
    (hinv : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m →
      LkHeapMpzWf H ∧ LkHeapLevelSizeWf H ∧ LkHeapNoDanglingH H ∧
      ∃ (envP : BitVec 64) (R : Mem 64 → Prop),
        ((lkConcreteHeapDen rt).heapCore H ⋆ cell64 tc st ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R) m)
    (hdm : TcDeltaCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (he : TcLiveDeltaExternsCastH Frame rt pool st tc invH SLevEqv SFind Γext) :
    TcLowerDefEqDeltaPartCastH Frame InBound bud env oc lkenv v okV rt tc invH Γext :=
  tcLowerDefEqDeltaPartCastH_of_liveHeap hdm hs (tcLiveHeapBackedCastH_of_concreteHeapCore hinv) he

/-- Direct zero-boilerplate constructor from `SF-C2`'s `TcLowerCicInvH` + concrete `LkLiveHeapInv`
backing + `SF-2d`'s 15 compiled C0 delta externs! -/
theorem tcLowerDefEqDeltaPartCastH_of_cicInvH {Frame : Type} {InBound bud env oc lkenv v okV rt
    pool st tc invH M SLevEqv SFind Γext}
    (hdm : TcDeltaCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hb : TcLiveHeapBackedCastH Frame rt pool st tc invH)
    (he : TcLiveDeltaExternsCastH Frame rt pool st tc invH SLevEqv SFind Γext) :
    TcLowerDefEqDeltaPartCastH Frame InBound bud env oc lkenv v okV rt tc invH Γext :=
  tcLowerDefEqDeltaPartCastH_of_liveHeap hdm (tcLowerCicDeltaCastOpsH_of_cicInvH hs) hb he

/-- Patch ALL `5/5` second-half fields of `UnivTcFullCicCic3.TcLowerDefEqInvH` directly at
unbounded `InBound := fun _ => True` (ZERO bridge axioms, ZERO extra hypotheses!). -/
theorem TcLowerDefEqDeltaPartCastH.patch_tcLowerDefEqInvH_top {Frame : Type}
    {bud env oc lkenv v okV rt pool st tc invH Γext}
    (hd : TcLowerDefEqDeltaPartCastH Frame (fun _ => True) bud env oc lkenv v okV rt tc invH Γext)
    (base : TcLowerDefEqInvH Frame (fun _ => True) bud env oc lkenv v okV rt pool st tc invH Γext) :
    TcLowerDefEqInvH Frame (fun _ => True) bud env oc lkenv v okV rt pool st tc invH Γext :=
  { base with
    lazy_delta_step_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hv hm hfp hdA hdB
        hlcA hlcB hcohA hcohB htrA htrB hpair hab hba hQ' hWC hArgs hUnf hPost =>
      hd.lazy_delta_step_realizes_typed hext hv hm hfp hdA hdB hlcA hlcB hcohA hcohB htrA htrB
        hpair ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ hab hba hQ' hWC hArgs hUnf hPost
    lazy_delta_proj_realizes := hd.lazy_delta_proj_realizes
    const_after_delta_ok := hd.const_after_delta_ok
    fvar_after_delta_ok := hd.fvar_after_delta_ok
    proj_match_after_delta_ok := hd.proj_match_after_delta_ok }

/-- Patch ALL `5/5` second-half fields of `UnivTcFullCicCic3.TcLowerDefEqInvH` for a bounded
`InBound` when the invariant guarantees every live `.sort` node in `invH` satisfies
`InBound (u'.eval v + 1)`.
Note: `hSortB` holds ONLY on invariants whose live heap never contains top-boundary `Sort 8`
(since checking `Sort 6` can allocate `Sort 7`/`Sort 8` via `is_prop`/`try_eta_expansion`);
general `Sort 0..8` callers should use `lazy_delta_step_realizes_with_sortCastH` together with
`rank4_lazyDeltaStep_castB_direct` / `rank5_lazyDeltaProj_castB_direct` (which do NOT depend on
`TcLowerDefEqInvH`!). -/
theorem TcLowerDefEqDeltaPartCastH.patch_tcLowerDefEqInvH_sortBound {Frame : Type}
    {InBound bud env oc lkenv v okV rt pool st tc invH Γext}
    (hd : TcLowerDefEqDeltaPartCastH Frame InBound bud env oc lkenv v okV rt tc invH Γext)
    (hSortB : ∀ {H Fr Δ lps k m p uE u'}, invH H Fr Δ lps k m → LiveExprIn H p (.sort uE) →
      lkLevelToVLevel lps uE = some u' → InBound (u'.eval v + 1))
    (base : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext) :
    TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext :=
  { base with
    lazy_delta_step_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hv hm hfp hdA hdB
        hlcA hlcB hcohA hcohB htrA htrB hpair hab hba hQ' hWC hArgs hUnf hPost =>
      hd.lazy_delta_step_realizes_typed hext hv hm hfp hdA hdB hlcA hlcB hcohA hcohB htrA htrB
        hpair
        ⟨fun _ _ hEq huL => hSortB hm (hEq ▸ hdA) huL,
         fun _ _ hEq huL => hSortB hm (hEq ▸ hdB) huL⟩
        hab hba hQ' hWC hArgs hUnf hPost
    lazy_delta_proj_realizes := hd.lazy_delta_proj_realizes
    const_after_delta_ok := hd.const_after_delta_ok
    fvar_after_delta_ok := hd.fvar_after_delta_ok
    proj_match_after_delta_ok := hd.proj_match_after_delta_ok }

/-! ## 4. Closed `lkTcFullRecEnv` Rank-3/4/5 Direct Proofs & `Sort 8` Obstruction Theorem -/

/-- Closed `lkTcFullRecEnv` Rank-3 `.sort` fast-path for `lean__tc_try_unfold_proj_app`:
discharges `hUnfProjSort` unconditionally for ALL `InBound` (including `Sort 0..8` with untyped
`Sort 8`!). -/
theorem rank3_tryUnfoldProjApp_sortH {Frame : Type} {InBound bud env oc lkenv v okV rt tc invH M
    Γext}
    (hd : TcLowerDefEqDeltaPartCastH Frame InBound bud env oc lkenv v okV rt tc invH Γext)
    {H S Fr k Δ lps e uE m Q} (hm : invH H Fr Δ lps k m) (hdE : LiveExprIn H e (.sort uE))
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → False) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_try_unfold_proj_app" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_try_unfold_proj_app ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistCB
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_try_unfold_proj_app) hmem ?_
  dsimp only [lkTcCoreStepEnv, lean__tc_try_unfold_proj_app]
  exact hd.try_unfold_proj_app_sort_realizes (extSub_stepPrev Γext _) hm hdE hQ

/-- **Direct Closed `lkTcFullRecEnv` Rank-4 Proof of `lean__tc_lazy_delta_reduction_step`**
for ALL `InBound` (including `Sort 0..8` with untyped top-boundary `Sort 8`!), taking ONLY
closed Rank-3 `lean__tc_quick_is_def_eq` and Rank-2 `lean__tc_is_def_eq_args` callees (ZERO
`TcLowerDefEqInvH` dependency — immune to `lazy_delta_step_realizes_sort_top_obstruction`!) and
automatically discharging `hUnfProjSort` via `rank3_tryUnfoldProjApp_sortH`! -/
theorem rank4_lazyDeltaStep_castB_direct {Frame : Type} {InBound bud env oc lkenv v okV rt tc invH
    M Γext fl}
    (hd : TcLowerDefEqDeltaPartCastH Frame InBound bud env oc lkenv v okV rt tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps a b aE bE a' b' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hQuickRank3 : TcCalleeQuickDefEqH Frame InBound bud env oc lkenv rt tc invH
      (lkTcFullRecEnv Γext (kBudget M k 3 0)) k Δ lps v)
    (hArgsRank2 : TcCalleeDefEqArgsH Frame InBound bud env oc lkenv rt tc invH
      (lkTcFullRecEnv Γext (kBudget M k 2 0)) k Δ lps v)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hdaE : LiveExprIn H a aE) (hdbE : LiveExprIn H b bE)
    (hlcA : lkExprLC aE) (hlcB : lkExprLC bE)
    (hcohA : TrExprCohSub InBound bud env oc lkenv lps v Δ aE)
    (hcohB : TrExprCohSub InBound bud env oc lkenv lps v Δ bE)
    (htrA : TrExprS env lkenv lps Δ aE a') (htrB : TrExprS env lkenv lps Δ bE b')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A)
    (hab : LkHandlesSafe H S [a, b]) (hba : LkHandlesSafe H S [b, a])
    (hQ : TcDeltaStepPostH Frame InBound bud env oc lkenv invH H S Fr k Δ lps v a b aE bE
      a' b' A Q) :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes
      (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_lazy_delta_reduction_step ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlistCB
  have hmemQ : lean__tc_quick_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistCB)
  have hmemW : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistCB)
  have hmemA : lean__tc_is_def_eq_args ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistCB)
  have hmemU : lean__tc_try_unfold_proj_app ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistCB)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_lazy_delta_reduction_step) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_lazy_delta_reduction_step]
  exact hd.lazy_delta_step_realizes_with_sort (extSub_stepPrev Γext _) hv hm hfp hdaE hdbE hlcA
    hlcB hcohA hcohB htrA htrB hpair hab hba
    (fun hm' hfp' hSx' hSy' hdx' hdy' hlcX' hlcY' hcohX' hcohY' htrX' htrY' hp' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemQ
        (hQuickRank3 hm' hfp' hSx' hSy' hdx' hdy' hlcX' hlcY' hcohX' hcohY' htrX' htrY' hp' hQ'))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (hfull.lkWhnfCore_ok hk hv hm' hfp' hS' hd' hT' hQ'))
    (fun hm' hfp' hSx' hSy' hsame hdx' hdy' hlcX' hlcY' hcohX' hcohY' htrX' htrY' hp' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemA
        (hArgsRank2 hm' hfp' hSx' hSy' hsame hdx' hdy' hlcX' hlcY' hcohX' hcohY' htrX' htrY'
          hp' hQ'))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemU
        (hfull.tryUnfoldProjApp_ok hk hv hm' hfp' hS' hd' hT' hQ'))
    (fun hm' _ _ hd' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemU
        (rank3_tryUnfoldProjApp_sortH hd hm' hd' hQ')) hQ

/-- **Direct Closed `lkTcFullRecEnv` Rank-5 Proof of `lean__tc_lazy_delta_proj_reduction`**
backed directly by `TcLowerDefEqDeltaPartCastH` + `rank4_lazyDeltaStep_castB_direct` (ZERO
`TcLowerDefEqInvH` dependency — valid for ALL `InBound` including `Sort 0..8`!). -/
theorem rank5_lazyDeltaProj_castB_direct {Frame : Type} {InBound bud env oc lkenv v okV rt pool st
    tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hd : TcLowerDefEqDeltaPartCastH Frame InBound bud env oc lkenv v okV rt tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps te se sn idx snN idxN teE seE tN' sN' A Ts m Q}
    (hk : k ≤ fl) (hv : okV lps)
    (hQuickRank3 : ∀ {k'}, k' ≤ k → TcCalleeQuickDefEqH Frame InBound bud env oc lkenv rt tc invH
      (lkTcFullRecEnv Γext (kBudget M k' 3 0)) k' Δ lps v)
    (hArgsRank2 : ∀ {k'}, k' ≤ k → TcCalleeDefEqArgsH Frame InBound bud env oc lkenv rt tc invH
      (lkTcFullRecEnv Γext (kBudget M k' 2 0)) k' Δ lps v)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hSte : S te) (hSse : S se) (hSsn : S sn) (hSidx : S idx)
    (hdte : LiveExprIn H te teE) (hdse : LiveExprIn H se seE)
    (hlcTe : lkExprLC teE) (hlcSe : lkExprLC seE)
    (hcohTe : TrExprCohSub InBound bud env oc lkenv lps v Δ teE)
    (hcohSe : TrExprCohSub InBound bud env oc lkenv lps v Δ seE)
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN)
    (htrT : TrExprS env lkenv lps Δ (.proj snN idxN teE) tN')
    (htrS : TrExprS env lkenv lps Δ (.proj snN idxN seE) sN')
    (htT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A)
    (hsT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx sN' Ts)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_lazy_delta_proj_reduction" t6 tExpB
      (rt, tc, te, se, sn, idx, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_lazy_delta_proj_reduction ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlistCB
  have hmemS : lean__tc_lazy_delta_reduction_step ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistCB)
  have hmemP : lk_tc_reduce_proj_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistCB)
  have hmemD : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistCB)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_lazy_delta_proj_reduction) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_lazy_delta_proj_reduction]
  have hltS : ∀ {k'}, k' ≤ k → kBudget M k' 4 0 ≤ kBudget M k 5 0 - 1 := fun {k'} hk' => by
    rcases Nat.eq_or_lt_of_le hk' with rfl | hlt
    · exact kBudget_sub1_rank (by omega) (Nat.zero_le M)
    · exact kBudget_sub1_fuel hlt (by omega) (Nat.zero_le M)
  have hltD : ∀ {k'}, k' ≤ k → kBudget M k' 0 0 ≤ kBudget M k 5 0 - 1 := fun {k'} hk' => by
    rcases Nat.eq_or_lt_of_le hk' with rfl | hlt
    · exact kBudget_sub1_rank (by omega) (Nat.zero_le M)
    · exact kBudget_sub1_fuel hlt (by omega) (Nat.zero_le M)
  exact hd.lazy_delta_proj_realizes (extSub_stepPrev Γext _) hv hm hfp hSte hSse hSsn hSidx
    hdte hdse hlcTe hlcSe hcohTe hcohSe hsn hidx htrT htrS htT hsT
    (fun hk' hm' hfp' hda' hdb' hlcA' hlcB' hcohA' hcohB' htrA' htrB' haT hbT hab hba hQ' =>
      lkTcFullStepPrev_fn (hltS hk') hmemS
        (rank4_lazyDeltaStep_castB_direct hd hfull (Nat.le_trans hk' hk) hv
          (hQuickRank3 hk') (hArgsRank2 hk') hm' hfp' hda' hdb' hlcA' hlcB' hcohA' hcohB'
          htrA' htrB' (tcDefEqPairCastB_of_typed haT hbT) hab hba
          fun a1 b1 st err H1 m'' hc hm'' hlb1 hstep =>
            hQ' a1 b1 st err H1 m'' hc hm'' hlb1 fun herr0 =>
              let ⟨heq2, hcont⟩ := hstep herr0
              ⟨heq2, fun hne2 =>
                let ⟨a1E, b1E, a1', b1', hda1, hdb1, hlc1, hlc2, hcoh1, hcoh2, htr1, htr2,
                  hAstep, hBstep⟩ := hcont hne2
                ⟨a1', b1', ⟨a1E, hda1, hlc1, hcoh1, htr1⟩, ⟨b1E, hdb1, hlc2, hcoh2, htr2⟩,
                  hAstep.elim (fun ⟨_, hEq⟩ => hEq ▸ haT) (fun ⟨_, hdeq⟩ =>
                    hmE.metaCast.defeq_cast hdeq haT),
                  hBstep.elim (fun ⟨_, hEq⟩ => hEq ▸ hbT) (fun ⟨_, hdeq⟩ =>
                    hmE.metaCast.defeq_cast hdeq hbT)⟩⟩))
    (fun hk' hm' hfp' hSc' hc' hsn0 hidx0 hdeqC htrP hprojT hQ' =>
      lkTcFullStepPrev_fn (hltS hk') hmemP
        (rank4_lkReduceProjCoreH hs hdI hfull (Nat.le_trans hk' hk) hv hm' hfp' hSc' hc' hsn0
          hidx0 hdeqC htrP hprojT hQ'))
    (fun hk' hm' hfp' hSa' hSb' hda' hdb' hlcA' hlcB' hcohA' hcohB' htrA' htrB' hp' hQ' =>
      lkTcFullStepPrev_fn (hltD hk') hmemD
        (hfull.cut.isDefEqCore_ok (Nat.le_trans hk' hk) hv hm' hfp' hSa' hSb' hda' hdb' hlcA'
          hlcB' hcohA' hcohB' htrA' htrB' hp' hQ')) hQ

/-- Thin `InBound := fun _ => True` corollary discharging `hQuickRank3`/`hArgsRank2` directly from
`TcLowerDefEqInvH` via `rank3_quickIsDefEqH` & `rank2_isDefEqArgsH`. -/
theorem rank4_lazyDeltaStep_castB_of_defEqInvH_top {Frame : Type} {bud env oc lkenv v okV rt pool
    st tc invH M Γext fl}
    (hmE : TcCastMeta (fun _ => True) bud env oc lkenv)
    (hs : TcLowerCicInvH Frame (fun _ => True) bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdE : TcLowerDefEqInvH Frame (fun _ => True) bud env oc lkenv v okV rt pool st tc invH Γext)
    (hd : TcLowerDefEqDeltaPartCastH Frame (fun _ => True) bud env oc lkenv v okV rt tc invH Γext)
    (hfull : TcFullCicAtH Frame (fun _ => True) bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps a b aE bE a' b' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hdaE : LiveExprIn H a aE) (hdbE : LiveExprIn H b bE)
    (hlcA : lkExprLC aE) (hlcB : lkExprLC bE)
    (hcohA : TrExprCohSub (fun _ => True) bud env oc lkenv lps v Δ aE)
    (hcohB : TrExprCohSub (fun _ => True) bud env oc lkenv lps v Δ bE)
    (htrA : TrExprS env lkenv lps Δ aE a') (htrB : TrExprS env lkenv lps Δ bE b')
    (hpair : TcDefEqPairCastB (fun _ => True) bud env oc lps v Δ aE bE a' b' A)
    (hab : LkHandlesSafe H S [a, b]) (hba : LkHandlesSafe H S [b, a])
    (hQ : TcDeltaStepPostH Frame (fun _ => True) bud env oc lkenv invH H S Fr k Δ lps v a b aE bE
      a' b' A Q) :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes
      (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False) :=
  rank4_lazyDeltaStep_castB_direct hd hfull hk hv
    (fun hm' hfp' hSx' hSy' hdx' hdy' hlcX' hlcY' hcohX' hcohY' htrX' htrY' hp' hQ' =>
      rank3_quickIsDefEqH hmE hs hdE hfull hk hv hm' hfp' hSx' hSy' hdx' hdy' hlcX' hlcY'
        hcohX' hcohY' htrX' htrY' hp' hQ')
    (fun hm' hfp' hSx' hSy' hsame hdx' hdy' hlcX' hlcY' hcohX' hcohY' htrX' htrY' hp' hQ' =>
      rank2_isDefEqArgsH hdE hfull hk hv hm' hfp' hSx' hSy' hsame hdx' hdy' hlcX' hlcY'
        hcohX' hcohY' htrX' htrY' hp' hQ')
    hm hfp hdaE hdbE hlcA hlcB hcohA hcohB htrA htrB hpair hab hba hQ

/-- Thin `InBound := fun _ => True` corollary discharging `hQuickRank3`/`hArgsRank2` directly from
`TcLowerDefEqInvH` via `rank3_quickIsDefEqH` & `rank2_isDefEqArgsH`. -/
theorem rank5_lazyDeltaProj_castB_of_defEqInvH_top {Frame : Type} {bud env oc lkenv v okV rt pool
    st tc invH M Γext fl}
    (hmE : TcCastMeta (fun _ => True) bud env oc lkenv)
    (hs : TcLowerCicInvH Frame (fun _ => True) bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame (fun _ => True) bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame (fun _ => True) bud env oc lkenv v okV rt pool st tc invH Γext)
    (hd : TcLowerDefEqDeltaPartCastH Frame (fun _ => True) bud env oc lkenv v okV rt tc invH Γext)
    (hfull : TcFullCicAtH Frame (fun _ => True) bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps te se sn idx snN idxN teE seE tN' sN' A Ts m Q}
    (hk : k ≤ fl) (hv : okV lps) (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hSte : S te) (hSse : S se) (hSsn : S sn) (hSidx : S idx)
    (hdte : LiveExprIn H te teE) (hdse : LiveExprIn H se seE)
    (hlcTe : lkExprLC teE) (hlcSe : lkExprLC seE)
    (hcohTe : TrExprCohSub (fun _ => True) bud env oc lkenv lps v Δ teE)
    (hcohSe : TrExprCohSub (fun _ => True) bud env oc lkenv lps v Δ seE)
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN)
    (htrT : TrExprS env lkenv lps Δ (.proj snN idxN teE) tN')
    (htrS : TrExprS env lkenv lps Δ (.proj snN idxN seE) sN')
    (htT : HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx tN' A)
    (hsT : HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx sN' Ts)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true →
        IsDefEqCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_lazy_delta_proj_reduction" t6 tExpB
      (rt, tc, te, se, sn, idx, ()) m Q (fun _ _ _ _ => False) :=
  rank5_lazyDeltaProj_castB_direct hmE hs hdI hd hfull hk hv
    (fun {_} hk' {_ _ _ _ _ _ _ _ _ _ _ _} hm' hfp' hSx' hSy' hdx' hdy' hlcX' hlcY'
        hcohX' hcohY' htrX' htrY' hp' hQ' =>
      rank3_quickIsDefEqH hmE hs hdE hfull (Nat.le_trans hk' hk) hv hm' hfp' hSx' hSy' hdx' hdy'
        hlcX' hlcY' hcohX' hcohY' htrX' htrY' hp' hQ')
    (fun {_} hk' {_ _ _ _ _ _ _ _ _ _ _ _} hm' hfp' hSx' hSy' hsame hdx' hdy' hlcX' hlcY'
        hcohX' hcohY' htrX' htrY' hp' hQ' =>
      rank2_isDefEqArgsH hdE hfull (Nat.le_trans hk' hk) hv hm' hfp' hSx' hSy' hsame hdx' hdy'
        hlcX' hlcY' hcohX' hcohY' htrX' htrY' hp' hQ')
    hm hfp hSte hSse hSsn hSidx hdte hdse hlcTe hlcSe hcohTe hcohSe hsn hidx htrT htrS htT hsT hQ

/-- **Candid `0`-`sorry` Obstruction Theorem (`lazy_delta_step_realizes_sort_top_obstruction`)**:
proves that `UnivTcFullCicCic3.TcLowerDefEqInvH.lazy_delta_step_realizes` (at bounded
`InBound := fun k => k ≤ 8`) is **formally uninhabitable** on any non-vacuous `Sort 0..8` state
where `a` is delta-reducible (`lk_tc_is_delta(tc, a) ≠ 0#64`) and `b` denotes a top-boundary
`Sort uE` with `u'.eval v ≥ 8` (`lk_tc_is_delta(tc, b) = 0#64`), because `hUnfProj` at
`UnivTcFullCicCic3.lean:405-413` requires `HasTypeCastB` without the `.sort` fast-path companion
that `SF-C2` added to `try_eta_exp_realizes` / `try_eta_struct_realizes`.
Closed completely by `lazy_delta_step_realizes_with_sortCastH` and
`rank4_lazyDeltaStep_castB_direct`! -/
theorem lazy_delta_step_realizes_sort_top_obstruction {Frame : Type} {bud env oc lkenv v okV rt
    pool st tc invH Γext}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {H S Fr k Δ lps a b aE uE u' a' A m}
    (hv : okV lps) (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hdaE : LiveExprIn H a aE) (hdbE : LiveExprIn H b (.sort uE))
    (hlcA : lkExprLC aE) (hcohA : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ aE)
    (htrA : TrExprS env lkenv lps Δ aE a') (huL : lkLevelToVLevel lps uE = some u')
    (huGe8 : 8 ≤ u'.eval v)
    (haT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' A)
    (hab : LkHandlesSafe H S [a, b]) (hba : LkHandlesSafe H S [b, a])
    (hDeltaA : ∀ Q X, Γext "lk_tc_is_delta" t2 t1 (tc, a, ()) m Q X →
      ∃ dt, dt ≠ 0#64 ∧ Q (dt, ()) m)
    (hDeltaB : ∀ Q X, Γext "lk_tc_is_delta" t2 t1 (tc, b, ()) m Q X → Q (0#64, ()) m)
    (hInvB : ∀ H0 Fr0 eE, invH H0 Fr0 Δ lps k m → LiveExprIn H0 b eE → eE = .sort uE)
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc invH Γext) :
    False := by
  let Γc : Env := fun nm as bs xs m' Q' X' =>
    if hnm : nm = "lean__tc_try_unfold_proj_app" then
      if has : as = t3 then
        let (_, _, x, _) := has ▸ xs
        ∃ (H0 : LkHeapMap) (Fr0 : Frame) (x' T : VExpr),
          invH H0 Fr0 Δ lps k m' ∧
          denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H0 Δ x x' ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx x' T
      else True
    else if nm = "lean__tc_quick_is_def_eq" ∨ nm = "lk_tc_whnf_core" ∨
        nm = "lean__tc_is_def_eq_args" then True
    else Γext nm as bs xs m' Q' X'
  have hExt : ExtSub Γext Γc := by
    intro ex hex xs m' Q' X' h
    have hnotU : ex.name ≠ "lean__tc_try_unfold_proj_app" := fun hEq =>
      lkTcFullRecExterns_no_internal ex hex (by
        rw [hEq]
        exact List.mem_map.mpr ⟨lean__tc_try_unfold_proj_app,
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistCB), rfl⟩)
    dsimp only [Γc]
    rw [dite_eq_right hnotU]
    split
    · trivial
    · exact h
  have hpair : TcDefEqPairCastB (fun k => k ≤ 8) bud env oc lps v Δ aE (.sort uE) a' (.sort u') A :=
    Or.inl ⟨haT, Or.inr ⟨uE, u', rfl, rfl, huL⟩⟩
  have hspec := hdE.lazy_delta_step_realizes hExt hv hm hfp hdaE hdbE hlcA (lkExprLC_sort uE)
    hcohA (trExprCohSub_of_noProj trivial) htrA (.sort huL) hpair hab hba
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      dsimp only [Γc]; rw [dite_eq_right (by decide), ite_eq_left (by decide)]; trivial)
    (fun _ _ _ _ _ _ => by
      dsimp only [Γc]; rw [dite_eq_right (by decide), ite_eq_left (by decide)]; trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      dsimp only [Γc]; rw [dite_eq_right (by decide), ite_eq_left (by decide)]; trivial)
    (fun {H0 _ Fr0 x x' T m' _} hm' _ _ hdx' hxT' _ => by
      dsimp only [Γc]; rw [dite_eq_left rfl, dite_eq_left rfl]
      exact ⟨H0, Fr0, x', T, hm', hdx', hxT'⟩)
    (Q := fun _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => trivial)
  dsimp only [leanTcLazyDeltaReductionStepSpec, mTcStPool, mRd64] at hspec
  obtain ⟨_, _, _, _, _, _, Q1, hQ1, hQ1post⟩ := hspec
  have h1 : Γext "lk_tc_is_delta" t2 t1 (tc, a, ()) m Q1 (fun _ _ _ _ => False) := by
    dsimp only [Γc] at hQ1
    rw [dite_eq_right (by decide), ite_eq_right (by decide)] at hQ1
    exact hQ1
  obtain ⟨dt, hdtNe, hdtQ⟩ := hDeltaA Q1 _ h1
  obtain ⟨Q2, hQ2, hQ2post⟩ := hQ1post (dt, ()) m hdtQ
  have h2 : Γext "lk_tc_is_delta" t2 t1 (tc, b, ()) m Q2 (fun _ _ _ _ => False) := by
    dsimp only [Γc] at hQ2
    rw [dite_eq_right (by decide), ite_eq_right (by decide)] at hQ2
    exact hQ2
  have hds0 := hQ2post (0#64, ()) m (hDeltaB Q2 _ h2)
  dsimp only at hds0
  rw [ite_eq_right (fun hc => hdtNe hc.1), ite_eq_left ⟨hdtNe, rfl⟩] at hds0
  obtain ⟨_, hU, _⟩ := hds0
  dsimp only [Γc] at hU
  rw [dite_eq_left rfl, dite_eq_left rfl] at hU
  obtain ⟨H0, Fr0, x', T, hm0, ⟨bE0, hdb0, _, _, htrB0⟩, hxT0⟩ := hU
  have hbEq : bE0 = .sort uE := hInvB H0 Fr0 bE0 hm0 hdb0
  subst hbEq
  cases htrB0 with
  | sort huL0 =>
    rw [huL] at huL0; injection huL0 with huEq; subst huEq
    have hlt := hmE.sort_inv hxT0
    omega

/-! ## 5. Constructive Positive Fresh-Allocation & Joint Non-Vacuity Checks -/

/-- **Positive Fresh-Allocation `ConsumingStep2H` Sanity Check**:
allocates TWO fresh `rc = 1#32` objects `r1 ≠ r2` on top of an arbitrary live heap `H0` containing
a live expression `p0`, allocates a THIRD fresh `rc = 1#32` object `r3`, replaces `r1` with `r3`
via `consumingStep2H_replaceLeft` (`ConsumingStep2H S H2 H4 r1 r2 r3 r2 0#32`), and drops `(r3, r2)`
via `consumingStep2H_drop2_to_borrow`, proving `BorrowStepH S H0 H6` AND preserving `LiveExprIn H6
p0 e0` AND `denVOfHC`! -/
theorem nv_fresh_alloc_consumingStep2H_sanity {InBound : Nat → Prop} {bud : VBudget}
    {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
    {H0 : LkHeapMap} {p0 r1 r2 r3 : BitVec 64} {e0 : LkExpr} {e0' : VExpr}
    {eo1 eo2 eo3 : LkHeapObj}
    (hwf0 : LkHeapWf H0) (hnd0 : LkHeapNoDanglingH H0)
    (hp0 : LiveExprIn H0 p0 e0) (hlc0 : lkExprLC e0)
    (hcoh0 : TrExprCohSub InBound bud env oc lkenv lps v Δ e0)
    (htr0 : TrExprS env lkenv lps Δ e0 e0')
    (hr10 : r1 ≠ 0#64) (hr1ns : isTaggedScalar r1 = false) (hf1 : H0 r1 = none)
    (hr20 : r2 ≠ 0#64) (hr2ns : isTaggedScalar r2 = false) (hf2 : H0 r2 = none)
    (hr30 : r3 ≠ 0#64) (hr3ns : isTaggedScalar r3 = false) (hf3 : H0 r3 = none)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (hrc1 : eo1.hdr.rc = 1#32) (hrc2 : eo2.hdr.rc = 1#32) (hrc3 : eo3.hdr.rc = 1#32)
    (hpay1 : eo1.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data))
    (hpay2 : eo2.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data))
    (hpay3 : eo3.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data)) :
    let S := HeapReach H0 (fun p => p = p0)
    let H1 := H0.insert r1 eo1
    let H2 := H1.insert r2 eo2
    let H3 := H2.insert r3 eo3
    let H4 := H3.erase r1
    let H5 := H4.erase r3
    let H6 := H5.erase r2
    FreshOwnedH H0 H1 S r1 ∧
    FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2 ∧
    ConsumingStep2H S H2 H4 r1 r2 r3 r2 0#32 ∧
    BorrowStepH S H0 H6 ∧
    denVOfHC InBound bud env oc lkenv lps v H6 Δ p0 e0' := by
  intro S H1 H2 H3 H4 H5 H6
  have hfpS : LiveFootprint H0 S :=
    liveFootprint_reach hnd0 fun p hp => hp ▸ liveExprIn_liveObjAtH hp0
  have hnotS : ∀ r, r ≠ 0#64 → isTaggedScalar r = false → H0 r = none → ¬ S r :=
    fun r hr0 hrns hf hSr => by
      rcases hfpS.2 r hSr with h0 | hsc | ⟨o0, ho0⟩
      · exact hr0 h0
      · rw [hrns] at hsc; cases hsc
      · rw [hf] at ho0; cases ho0
  have hwfIns : ∀ {H : LkHeapMap} {r : BitVec 64} {eo : LkHeapObj},
      LkHeapWf H → r ≠ 0#64 → isTaggedScalar r = false → LkHeapWf (H.insert r eo) :=
    fun {_ r _} hwf hr0 hrns p o hp => by
      by_cases hpr : p = r
      · subst hpr; exact ⟨hr0, hrns⟩
      · simp only [LkHeapMap.insert, hpr, ↓reduceIte] at hp; exact hwf p o hp
  have hndIns : ∀ {H : LkHeapMap} {r : BitVec 64} {eo : LkHeapObj},
      LkHeapNoDanglingH H → H r = none →
      eo.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data) →
      LkHeapNoDanglingH (H.insert r eo) :=
    fun {_ r _} hnd hf hpay q o hq c hc => by
      by_cases hqr : q = r
      · subst hqr; simp only [LkHeapMap.insert, ↓reduceIte] at hq; cases hq
        rw [hpay] at hc; simp only [LkObjPayload.children, List.mem_singleton] at hc
        subst hc; exact Or.inr (Or.inl (by decide))
      · simp only [LkHeapMap.insert, hqr, ↓reduceIte] at hq
        exact lkLiveObjAtH_mono_on (S := fun _ => True) (lkHeapLe_of_alloc hf).to_on trivial
          (hnd q o hq c hc)
  have hwfErs : ∀ {H : LkHeapMap} {r : BitVec 64}, LkHeapWf H → LkHeapWf (H.erase r) :=
    fun {_ r} hwf p o hp => by
      by_cases hpr : p = r
      · subst hpr; simp [LkHeapMap.erase] at hp
      · simp only [LkHeapMap.erase, hpr, ↓reduceIte] at hp; exact hwf p o hp
  have hndErs : ∀ {H : LkHeapMap} {r : BitVec 64},
      LkHeapNoDanglingH H → (∀ q o, H q = some o → r ∉ o.pay.children) →
      LkHeapNoDanglingH (H.erase r) :=
    fun {_ r} hnd hno q o hq c hc => by
      by_cases hqr : q = r
      · subst hqr; simp [LkHeapMap.erase] at hq
      · simp only [LkHeapMap.erase, hqr, ↓reduceIte] at hq
        have hne : c ≠ r := fun heq => hno q o hq (heq ▸ hc)
        rcases hnd q o hq c hc with rfl | hsc | ⟨oc, hoc⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · exact Or.inr (Or.inr ⟨oc, by simp [LkHeapMap.erase, hne, hoc]⟩)
  have hnoChild0 : ∀ r, r ≠ 0#64 → isTaggedScalar r = false → H0 r = none →
      ∀ q o, H0 q = some o → r ∉ o.pay.children := fun r hr0 hrns hf q o hq hc => by
    rcases hnd0 q o hq r hc with h0 | hsc | ⟨oc, hoc⟩
    · exact hr0 h0
    · rw [hrns] at hsc; cases hsc
    · rw [hf] at hoc; cases hoc
  have hfr1 : FreshOwnedH H0 H1 S r1 :=
    freshOwnedH_of_fresh_bvar hwf0 hnd0 hfpS hr10 hr1ns hf1 hrc1 hpay1
  have hwf1 : LkHeapWf H1 := hwfIns hwf0 hr10 hr1ns
  have hnd1 : LkHeapNoDanglingH H1 := hndIns hnd0 hf1 hpay1
  have hf2' : H1 r2 = none := by simp [H1, LkHeapMap.insert, h12.symm, hf2]
  have hfpS1 : LiveFootprint H1 S := liveFootprint_mono_on hfpS hfr1.1.1
  let Sr1 := HeapReach H1 (fun p => S p ∨ p = r1)
  have hfpSr1 : LiveFootprint H1 Sr1 :=
    liveFootprint_reach hnd1 fun p hp => hp.elim (hfpS1.2 p)
      (· ▸ Or.inr (Or.inr ⟨eo1, by simp [H1, LkHeapMap.insert]⟩))
  have hfr2 : FreshOwnedH H1 H2 Sr1 r2 :=
    freshOwnedH_of_fresh_bvar hwf1 hnd1 hfpSr1 hr20 hr2ns hf2' hrc2 hpay2
  have hwf2 : LkHeapWf H2 := hwfIns hwf1 hr20 hr2ns
  have hnd2 : LkHeapNoDanglingH H2 := hndIns hnd1 hf2' hpay2
  have hf3' : H2 r3 = none := by simp [H2, H1, LkHeapMap.insert, h13.symm, h23.symm, hf3]
  have hfpS2 : LiveFootprint H2 S :=
    liveFootprint_mono_on hfpS1
      (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hfr2.1.1)
  let Sr12 := HeapReach H2 (fun p => S p ∨ p = r1 ∨ p = r2)
  have hfpSr12 : LiveFootprint H2 Sr12 :=
    liveFootprint_reach hnd2 fun p hp => by
      rcases hp with hSp | rfl | rfl
      · exact hfpS2.2 p hSp
      · exact Or.inr (Or.inr ⟨eo1, by simp [H2, H1, LkHeapMap.insert, h12]⟩)
      · exact Or.inr (Or.inr ⟨eo2, by simp [H2, LkHeapMap.insert]⟩)
  have hfr3 : FreshOwnedH H2 H3 Sr12 r3 :=
    freshOwnedH_of_fresh_bvar hwf2 hnd2 hfpSr12 hr30 hr3ns hf3' hrc3 hpay3
  have hwf3 : LkHeapWf H3 := hwfIns hwf2 hr30 hr3ns
  have hnd3 : LkHeapNoDanglingH H3 := hndIns hnd2 hf3' hpay3
  have hnoR1in3 : ∀ q o, H3 q = some o → r1 ∉ o.pay.children := fun q o hq hc => by
    by_cases hq3 : q = r3
    · subst hq3; simp only [H3, LkHeapMap.insert, ↓reduceIte] at hq; cases hq
      rw [hpay3] at hc; simp only [LkObjPayload.children, List.mem_singleton] at hc
      exact absurd (hc ▸ hr1ns) (by decide)
    · simp only [H3, LkHeapMap.insert, hq3, ↓reduceIte] at hq
      by_cases hq2 : q = r2
      · subst hq2; simp only [H2, LkHeapMap.insert, ↓reduceIte] at hq; cases hq
        rw [hpay2] at hc; simp only [LkObjPayload.children, List.mem_singleton] at hc
        exact absurd (hc ▸ hr1ns) (by decide)
      · simp only [H2, LkHeapMap.insert, hq2, ↓reduceIte] at hq
        by_cases hq1 : q = r1
        · subst hq1; simp only [H1, LkHeapMap.insert, ↓reduceIte] at hq; cases hq
          rw [hpay1] at hc; simp only [LkObjPayload.children, List.mem_singleton] at hc
          exact absurd (hc ▸ hr1ns) (by decide)
        · simp only [H1, LkHeapMap.insert, hq1, ↓reduceIte] at hq
          exact hnoChild0 r1 hr10 hr1ns hf1 q o hq hc
  have hwf4 : LkHeapWf H4 := hwfErs hwf3
  have hnd4 : LkHeapNoDanglingH H4 := hndErs hnd3 hnoR1in3
  have hnotReach : ∀ {H : LkHeapMap} {R : BitVec 64 → Prop} {r : BitVec 64},
      (∀ q o, H q = some o → r ∉ o.pay.children) → (∀ p, R p → p ≠ r) →
      ¬ HeapReach H R r := fun {_ _ r} hno hR hr => by
    cases hr with
    | root hp => exact hR r hp rfl
    | step _ hedge =>
      rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨op, hp, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hmem⟩ |
        ⟨_, ⟨_, _, ⟨op, _, hp, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩, hmem⟩
      · exact hno _ op hp (by rw [hpay]; exact hmem)
      · cases hp
      · exact hno _ op hp (by rw [hpay]; exact hmem)
      · cases hp
  have hnotSr32 : ¬ HeapReach H3 (fun p => S p ∨ p = r3 ∨ p = r2) r1 :=
    hnotReach hnoR1in3 fun p hp hpr => by
      rcases hp with hSp | h1 | h2
      · exact hnotS r1 hr10 hr1ns hf1 (hpr ▸ hSp)
      · exact h13 (hpr.symm.trans h1)
      · exact h12 (hpr.symm.trans h2)
  have hst4 : LkDecStep (HeapReach H3 (fun p => S p ∨ p = r3 ∨ p = r2)) r1 H3 H4 :=
    lkDecStep_of_free (by simp [H3, H2, H1, LkHeapMap.insert, h13, h12]) hrc1 hnotSr32
  have hc24 : ConsumingStep2H S H2 H4 r1 r2 r3 r2 0#32 :=
    consumingStep2H_replaceLeft hwf3 hnd3 hwf4 hnd4 hfr3 hst4
  have hnoR3in4 : ∀ q o, H4 q = some o → r3 ∉ o.pay.children := fun q o hq hc => by
    by_cases hq1 : q = r1
    · subst hq1; simp [H4, LkHeapMap.erase] at hq
    · simp only [H4, LkHeapMap.erase, hq1, ↓reduceIte] at hq
      by_cases hq3 : q = r3
      · subst hq3; simp only [H3, LkHeapMap.insert, ↓reduceIte] at hq; cases hq
        rw [hpay3] at hc; simp only [LkObjPayload.children, List.mem_singleton] at hc
        exact absurd (hc ▸ hr3ns) (by decide)
      · simp only [H3, LkHeapMap.insert, hq3, ↓reduceIte] at hq
        by_cases hq2 : q = r2
        · subst hq2; simp only [H2, LkHeapMap.insert, ↓reduceIte] at hq; cases hq
          rw [hpay2] at hc; simp only [LkObjPayload.children, List.mem_singleton] at hc
          exact absurd (hc ▸ hr3ns) (by decide)
        · simp only [H2, H1, LkHeapMap.insert, hq2, hq1, ↓reduceIte] at hq
          exact hnoChild0 r3 hr30 hr3ns hf3 q o hq hc
  have hnoR2in5 : ∀ q o, H5 q = some o → r2 ∉ o.pay.children := fun q o hq hc => by
    by_cases hq3 : q = r3
    · subst hq3; simp [H5, LkHeapMap.erase] at hq
    · simp only [H5, LkHeapMap.erase, hq3, ↓reduceIte] at hq
      by_cases hq1 : q = r1
      · subst hq1; simp [H4, LkHeapMap.erase] at hq
      · simp only [H4, LkHeapMap.erase, hq1, ↓reduceIte] at hq
        simp only [H3, LkHeapMap.insert, hq3, ↓reduceIte] at hq
        by_cases hq2 : q = r2
        · subst hq2; simp only [H2, LkHeapMap.insert, ↓reduceIte] at hq; cases hq
          rw [hpay2] at hc; simp only [LkObjPayload.children, List.mem_singleton] at hc
          exact absurd (hc ▸ hr2ns) (by decide)
        · simp only [H2, H1, LkHeapMap.insert, hq2, hq1, ↓reduceIte] at hq
          exact hnoChild0 r2 hr20 hr2ns hf2 q o hq hc
  have hwf5 : LkHeapWf H5 := hwfErs hwf4
  have hnd5 : LkHeapNoDanglingH H5 := hndErs hnd4 hnoR3in4
  have hwf6 : LkHeapWf H6 := hwfErs hwf5
  have hnd6 : LkHeapNoDanglingH H6 := hndErs hnd5 hnoR2in5
  have hnotSr2 : ¬ HeapReach H4 (fun p => S p ∨ p = r2) r3 :=
    hnotReach hnoR3in4 fun p hp hpr => by
      rcases hp with hSp | h2
      · exact hnotS r3 hr30 hr3ns hf3 (hpr ▸ hSp)
      · exact h23.symm (hpr.symm.trans h2)
  have hst5 : LkDecStep (HeapReach H4 (fun p => S p ∨ p = r2)) r3 H4 H5 :=
    lkDecStep_of_free (by simp [H4, H3, LkHeapMap.erase, LkHeapMap.insert, h13.symm]) hrc3 hnotSr2
  have hst6 : LkDecStep S r2 H5 H6 :=
    lkDecStep_of_free
      (by simp [H5, H4, H3, H2, LkHeapMap.erase, LkHeapMap.insert, h23, h12.symm])
      hrc2 (hnotS r2 hr20 hr2ns hf2)
  have hbr06 : BorrowStepH S H0 H6 :=
    consumingStep2H_drop2_to_borrow hfpS hwf4 hnd4 hwf5 hnd5 hwf6 hnd6 hfr1 hfr2 hc24 hst5 hst6
  exact ⟨hfr1, hfr2, hc24, hbr06,
    ⟨e0, liveExprIn_mono_on hbr06.1 hfpS.1 (TwoZoneReach.root rfl) hp0, hlc0, hcoh0, htr0⟩⟩

end

/-! ### Private Witnesses for `nv_deltaCastB_joint_inhabited_sort8` -/

private def nvDSt : BitVec 64 := 0x2000#64
private def nvDTc : BitVec 64 := 0x2018#64
private def nvDRt : BitVec 64 := 0x3000#64
private def nvDPool : BitVec 64 := 0x4000#64
private def nvDEnvP : BitVec 64 := 0x5000#64
private def nvDSortPtr : BitVec 64 := 0x6000#64

private def nvDSortObj : LkHeapObj :=
  { hdr := lkMkCtorHdr 3 1 8
    cap := 24
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data) }

private def nvDHsort : LkHeapMap :=
  fun p => if p = nvDSortPtr then some nvDSortObj else none

private theorem nvDHsort_wf : LkHeapWf nvDHsort := fun p _ hp => by
  unfold nvDHsort at hp
  by_cases h : p = nvDSortPtr
  · subst h; exact ⟨by decide, by decide⟩
  · simp [h] at hp

private theorem nvDHsort_noDangling : LkHeapNoDanglingH nvDHsort := fun q o hq c hc => by
  unfold nvDHsort at hq
  by_cases h : q = nvDSortPtr
  · simp only [h, ↓reduceIte, Option.some.injEq] at hq; subst hq
    simp only [nvDSortObj, LkObjPayload.children, List.mem_singleton] at hc
    subst hc; exact Or.inr (Or.inl (by decide))
  · simp [h] at hq

private theorem nvDHsort_sort : LiveExprIn nvDHsort nvDSortPtr (.sort .zero) :=
  ⟨1#64, ⟨by decide, by decide, Or.inl ⟨nvDSortObj, by simp [nvDHsort], by decide, by decide, rfl⟩⟩,
    rfl, Nat.zero_le _⟩

private def nvDCells (fl : BitVec 64) (err : BitVec 32) : Mem 64 → Prop :=
  cell64 nvDSt nvDRt ⋆ (cell64 (nvDSt + 8#64) nvDPool ⋆ (cell64 (nvDSt + 16#64) nvDEnvP ⋆
  (cell64 nvDTc nvDSt ⋆ (Eq ((List.replicate 56 (0 : UInt8)).At (nvDTc + 8#64)) ⋆
  (cell64 (nvDTc + 64#64) fl ⋆ cell (t := i32) (nvDTc + 72#64) err)))))

private theorem nvD_at_cons {a a' : BitVec 64} {bs1 bs2 : List UInt8} {P : Mem 64 → Prop}
    (haddr : a + BitVec.ofNat 64 bs1.length = a') (hlen : bs1.length + bs2.length ≤ 2 ^ 64)
    (hP : Eq (bs2.At a') = P) : Eq ((bs1 ++ bs2).At a) = Eq (bs1.At a) ⋆ P := by
  rw [← hP, ← haddr]; exact Mem.At_append_sep bs1 bs2 a hlen

private theorem nvDCells_inhabited : ∃ m0 : Mem 64, (nvDCells 0#64 0#32 ⋆ emp) m0 := by
  let b1 := Int.toBytes 8 nvDRt.toInt
  let b2 := Int.toBytes 8 nvDPool.toInt
  let b3 := Int.toBytes 8 nvDEnvP.toInt
  let b4 := Int.toBytes 8 nvDSt.toInt
  let b5 := List.replicate 56 (0 : UInt8)
  let b6 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let b7 := Int.toBytes 4 ((toBits i32 0#32).setWidth 32).toInt
  let bs := b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++ b7)))))
  refine ⟨bs.At nvDSt, ?_⟩
  rw [sep_emp]
  have hEq : Eq (bs.At nvDSt) = nvDCells 0#64 0#32 := by
    unfold nvDCells cell64 cell
    refine nvD_at_cons (by simp only [b1, Int.toBytes_length])
      (by simp only [b1, b2, b3, b4, b5, b6, b7, List.length_append, List.length_replicate,
        Int.toBytes_length]; omega)
      (nvD_at_cons (by simp only [b2, Int.toBytes_length]; rfl)
      (by simp only [b2, b3, b4, b5, b6, b7, List.length_append, List.length_replicate,
        Int.toBytes_length]; omega)
      (nvD_at_cons (by simp only [b3, Int.toBytes_length]; rfl)
      (by simp only [b3, b4, b5, b6, b7, List.length_append, List.length_replicate,
        Int.toBytes_length]; omega)
      (nvD_at_cons (by simp only [b4, Int.toBytes_length])
      (by simp only [b4, b5, b6, b7, List.length_append, List.length_replicate,
        Int.toBytes_length]; omega)
      (nvD_at_cons (by simp only [b5, List.length_replicate]; rfl)
      (by simp only [b5, b6, b7, List.length_append, List.length_replicate,
        Int.toBytes_length]; omega)
      (nvD_at_cons (by simp only [b6, Int.toBytes_length]; rfl)
      (by simp only [b6, b7, Int.toBytes_length]; omega)
      rfl)))))
  exact hEq ▸ rfl

private def nvDInv :
    LkHeapMap → (Nat × (Mem 64 → Prop)) → VLCtx → List LkName → Nat → Mem 64 → Prop :=
  fun H Fr _ _ k m =>
    H = nvDHsort ∧ ∃ fl err, fl.toNat ≤ k ∧ (nvDCells fl err ⋆ Fr.2) m

private def nvDTopEnv : Env := fun _ _ _ _ _ _ _ => True

public section

/-- **Constructive Joint Non-Vacuity Check (`nv_deltaCastB_joint_inhabited_sort8`)**:
jointly inhabits `TcDeltaCastMeta (fun k => k ≤ 8)`, `TcLowerCicDeltaCastOpsH`,
`TcDeltaLowerOpsCastH`, and `TcLowerDefEqDeltaPartCastH` over polymorphic compound
`Frame := Nat × (Mem 64 → Prop)` on a concrete finite `Mem 64` and non-empty live heap containing
`LkExpr.sort .zero` (`0` axioms, `0` sorries)! -/
theorem nv_deltaCastB_joint_inhabited_sort8 :
    ∃ (budC : VBudget) (rt pool st tc sortPtr : BitVec 64)
      (H0 : LkHeapMap) (m0 : Mem 64)
      (invH : LkHeapMap → (Nat × (Mem 64 → Prop)) → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (Γext : Env),
      invH H0 (0, emp) .empty [] 0 m0 ∧
      LiveExprIn H0 sortPtr (.sort .zero) ∧
      TcDeltaCastMeta (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} ∧
      TcLowerCicDeltaCastOpsH (Nat × (Mem 64 → Prop)) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) (fun _ => True) rt pool st tc invH Γext ∧
      TcDeltaLowerOpsCastH (Nat × (Mem 64 → Prop)) rt pool st tc invH Γext ∧
      TcLowerDefEqDeltaPartCastH (Nat × (Mem 64 → Prop)) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) (fun _ => True) rt tc invH Γext := by
  obtain ⟨budC, hdm⟩ := tcDeltaCastMeta_empty
  obtain ⟨m0, hm0⟩ := nvDCells_inhabited
  have hcic : TcLowerCicDeltaCastOpsH (Nat × (Mem 64 → Prop)) (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} (fun _ => 0) (fun _ => True) nvDRt nvDPool nvDSt nvDTc
      nvDInv nvDTopEnv :=
    { inv_mono := fun hk ⟨hH, fl, err, hfl, hm⟩ => ⟨hH, fl, err, Nat.le_trans hfl hk, hm⟩
      inv_wf := fun ⟨hH, _⟩ => hH ▸ nvDHsort_wf
      inv_noDangling := fun ⟨hH, _⟩ => hH ▸ nvDHsort_noDangling
      inv_err := fun _ _ _ _ _ _ ⟨_, fl, err, _, hm⟩ => by
        unfold nvDCells at hm; exact ⟨err, _, fperm% hm⟩
      inv_fuel := fun _ _ _ _ _ _ ⟨hH, fl, err, hfl, hm⟩ => by
        unfold nvDCells at hm
        refine ⟨fl, _, fperm% hm, hfl, fun hnz m' hm' => ⟨hH, fl - 1#64, err, ?_, ?_⟩⟩
        · have hpos : 0 < fl.toNat := Nat.pos_of_ne_zero fun h0 => hnz (BitVec.eq_of_toNat_eq h0)
          have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
          rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, h1]; omega), h1]
          omega
        · unfold nvDCells; exact fperm% hm'
      setErr_ok := by intros; exact trivial
      inc_ok := by intros; exact trivial
      dec_scalar_ok := by intros; exact trivial
      dec_drop_ok := by intros; exact trivial
      exprEqv_ok := by intros; exact trivial
      psetInsert_fail_ok := by intros; exact trivial
      toProjIdx_ok := by intros; exact trivial
      unfoldDef_sound := by intros; exact trivial }
  have ho : TcDeltaLowerOpsCastH (Nat × (Mem 64 → Prop)) nvDRt nvDPool nvDSt nvDTc nvDInv
      nvDTopEnv :=
    { inv_wf := fun ⟨hH, _⟩ => hH ▸ nvDHsort_wf
      inv_noDangling := fun ⟨hH, _⟩ => hH ▸ nvDHsort_noDangling
      inv_ptrs := fun ⟨_, fl, err, _, hm⟩ => by
        unfold nvDCells at hm; exact ⟨nvDEnvP, _, fperm% hm⟩
      ctorGet_const0 := by intros; exact trivial
      ctorGet_const1 := by intros; exact trivial
      ctorGet_fvar0 := by intros; exact trivial
      ctorGet_proj0 := by intros; exact trivial
      ctorGet_proj1 := by intros; exact trivial
      ctorGet_proj2 := by intros; exact trivial
      tag_expr_ok := by intros; exact trivial
      nameEq_ok := by intros; exact trivial
      natBeq_ok := by intros; exact trivial
      levelListEquiv_ok := by intros; exact trivial
      getAppFn_ok := by intros; exact trivial
      isDelta_ok := by intros; exact trivial
      cinfoName_ok := by intros; exact trivial
      cinfoHints_ok := by intros; exact trivial
      rhCompare_ok := by intros; exact trivial
      rhIsRegular_ok := by intros; exact trivial
      psetContains_fail_ok := by intros; exact trivial }
  exact ⟨budC, nvDRt, nvDPool, nvDSt, nvDTc, nvDSortPtr, nvDHsort, m0, nvDInv, nvDTopEnv,
    ⟨rfl, 0#64, 0#32, Nat.le_refl 0, hm0⟩, nvDHsort_sort, hdm, hcic, ho,
    tcLowerDefEqDeltaPartCastH_of_lower hdm hcic ho⟩

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lazy_delta_step_realizes_with_sortCastH
#assert_std3 lazy_delta_step_realizes_typedCastH
#assert_std3 lazy_delta_step_realizes_topCastH
#assert_std3 lazy_delta_proj_realizesCastH
#assert_std3 TcLowerDefEqDeltaPartCastH
#assert_std3 tcLowerDefEqDeltaPartCastH_of_lower
#assert_std3 tcLowerDefEqDeltaPartCastH_of_liveHeap
#assert_std3 tcLowerDefEqDeltaPartCastH_of_concreteHeapCore
#assert_std3 tcLowerDefEqDeltaPartCastH_of_cicInvH
#assert_std3 TcLowerDefEqDeltaPartCastH.patch_tcLowerDefEqInvH_top
#assert_std3 TcLowerDefEqDeltaPartCastH.patch_tcLowerDefEqInvH_sortBound
#assert_std3 rank3_tryUnfoldProjApp_sortH
#assert_std3 rank4_lazyDeltaStep_castB_direct
#assert_std3 rank5_lazyDeltaProj_castB_direct
#assert_std3 rank4_lazyDeltaStep_castB_of_defEqInvH_top
#assert_std3 rank5_lazyDeltaProj_castB_of_defEqInvH_top
#assert_std3 lazy_delta_step_realizes_sort_top_obstruction
#assert_std3 nv_fresh_alloc_consumingStep2H_sanity
#assert_std3 nv_deltaCastB_joint_inhabited_sort8

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpAll
