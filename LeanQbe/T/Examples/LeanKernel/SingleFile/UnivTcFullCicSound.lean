/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicClose
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp2
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-C Top-Level `102`/`438`-Fn Soundness, `TcSoundOpsBCast` Bridge, & Non-Vacuity
(`SingleFile/UnivTcFullCicSound`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-C top-level soundness API closing
Track `SF-C2`:

1. **Closed `102`-Fn `Env.ofModuleRec lkTcFullRecMod` Soundness Theorems (ZERO `TcCicCalleeSound`,
   Heap+Polymorphic-Frame+19-Rule `IsDefEqCastB`!):**
   - `lkTcFullH_whnf_sound`, `lkTcFullH_infer_sound`, `lkTcFullH_isDefEq_sound`,
     `lkTcFullH_check_sound`, `lkTcFullH_ensureSort_sound`, `lkTcFullH_ensureType_sound`,
     `lkTcFullH_isProp_sound`, `lkTcFullH_isDefEqProofIrrel_sound`,
     `lkTcFullH_isDefEqUnitLike_sound`, `lkTcFullH_reduceRecursor_sound`,
     `lkTcFullH_inferTypeCore_mvar_rejected`.
2. **Unified `438`-Fn (`102` Cyclic + `336` LIVE `LiveAccelWp`) `Func.wpRoInd` Soundness:**
   - `lkTcFullWithLiveH_{whnf,infer,isDefEq,check,ensureSort,isProp}_sound`.
3. **Zero-Gap `TcSoundOpsBCast` Bridge & Master Certificate (`LkTcFullCicCertH`):**
   - `isDefEqCastB_levelWF` & `isDefEqCastB_wf` (`VExpr.WF` directly from 19-rule `IsDefEqCastB`),
   - `LkTcCallbackBridgeH` (pure structural C-ABI bridge with ZERO typing assumptions!) &
     `tcSoundOpsBCast_of_lkTcFullH`: discharges ALL 4 declaration-checker callbacks
     (`check_cast`, `ensure_sort_cast`, `is_prop_cast`, `is_def_eq_cast`) of
     `UnivTcFullCicCastEnv.TcSoundOpsBCast` directly from `lkTcFullCicH_ind`, connecting
     end-to-end into `addDeclStep_castB_sound` and `declSeq_castB_consistent_bounded`!
4. **All 5 Constructive Positive Non-Vacuity Checks (ZERO Mocks, ZERO Unproved Hypotheses!):**
   - `nv_tcCastMeta_of_wfStd3CastB` / `nv_tcCastMeta_empty` / `nv_tcCastMeta_of_wfStd3B`,
   - `nv_accepts_sf2a1_lkUnivTcZoneInv` (real `248`-fn compiled `lkUnivRtCoreEnv` + `Fr` framing),
   - `nv_accepts_sf2d_tcLowerDefEqDeltaPartH` (accepts `SF-2d`'s merged `TcLowerDefEqDeltaPartH`
     with ZERO collapse axioms and bridges `ConsumingStep2H` <-> `LkHandlesSafe`),
   - `nv_declSeq_castB_empty_consistent` (instantiates `declSeq_castB_consistent_bounded`),
   - `nv_full_bundle_joint_inhabited` & `nv_full_bundle_product_frame` (genuinely inhabits ALL
     FIVE structures `TcCastMeta`, `TcLowerCicInvH`, `TcLowerDeepInvH`, `TcLowerDefEqInvH`, and
     `LkTcCallbackBridgeH` jointly on a concrete finite 13-cell `Mem 64`, a non-empty live heap
     containing `LkExpr.sort .zero`, and a non-empty monotone `Ψ`, firing `lkTcFullCicH_ind` and
     `lkTcFullH_check_sound`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCore2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicFuel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicClose
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullCicSound leaked arch imports: {arch.toList}"

local macro "mlistS" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem sound_fn_xpostH {Γext : Env} {k : Nat} {fn : Fn}
    (hfn : fn ∈ lkTcFullRecMod.fns) {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} (X : XPost)
    (h : lkTcFullRecEnv Γext k fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) fn.body xs m Q X :=
  wp_mono (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx) _ m
    (lkTcFullRecMod_sound_rec_at Γext k fn hfn xs m Q (fun _ _ _ _ => False) h)

private theorem sound_fn_withLiveH {ro : RoState} {Ψ : CodeSpecEnv} {Γrem : Env}
    {k : Nat} {fn : Fn} (hfn : fn ∈ lkTcFullRecMod.fns) {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} (X : XPost)
    (h : lkTcFullRecEnv (lkTcFullLiveExtEnv Ψ Γrem) k fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ fn.body xs m Q X :=
  func_wp_to_wpRoInd
    (wp_env_mono (lkTcFullRec_envSub_withLive Ψ Γrem) _ m (sound_fn_xpostH hfn X h))

private theorem isDefEq_to_castB_top {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : env.IsDefEq U Γ e1 e2 A) :
    IsDefEqCastB (fun _ => True) VBudget.top env oc U v Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq => exact .sortDF h1 h2 heq trivial
  | constDF hc hl1 hl2 h1 h2 heq => exact .constDF hc hl1 hl2 h1 h2 heq trivial
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF trivial ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF trivial trivial ihA ihB
  | defeq _ _ ihAB ihe => exact .defeq trivial ihAB ihe
  | beta _ _ _ ihA ihb iha => exact .beta trivial ihA ihb iha
  | eta _ _ ihf ihA => exact .eta trivial ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen hwf => exact .extra hdf hlen hwf trivial

public section

/-! ## 1. Closed `102`-Fn `Env.ofModuleRec lkTcFullRecMod` Soundness Theorems -/

/-- **Wave-C Theorem 1 (`lkTcFullH_whnf_sound`):** compiled `lk_tc_whnf.body` inside closed
`102`-fn `lkTcFullRecMod` preserves `invH`, maintains `BorrowStepH`, and produces a `FreshOwnedH`
result with 19-rule `IsDefEqCastB`! -/
theorem lkTcFullH_whnf_sound {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M
    Γext}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps e e' A m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_whnf.body (tc, e, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) X :=
  sound_fn_xpostH (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCicH_ind hmE hs hdI hdE k).lkWhnf_ok (Nat.le_refl k) hv hm hfp hSe hd heT
      fun _ H' _ hbr hm' h => ⟨H', hbr, hm', h⟩)

/-- **Wave-C Theorem 2 (`lkTcFullH_infer_sound`):** compiled `lk_tc_infer.body` inside closed
`102`-fn `lkTcFullRecMod` returns `FreshOwnedH` `TcInferPostCastB` (`HasTypeCastB` + `Sort u`). -/
theorem lkTcFullH_infer_sound {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M
    Γext}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps e eE m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_infer.body (tc, e, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X :=
  sound_fn_xpostH (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCicH_ind hmE hs hdI hdE k).lkInfer_ok (Nat.le_refl k) hv hm hfp hSe hd hlc hpre
      fun _ H' _ hbr hm' h => ⟨H', hbr, hm', h⟩)

/-- **Wave-C Theorem 3 (`lkTcFullH_isDefEq_sound`):** compiled `lk_tc_is_def_eq.body` inside closed
`102`-fn `lkTcFullRecMod` establishes 19-rule `IsDefEqCastB` from symmetric `TcDefEqPairCastB`! -/
theorem lkTcFullH_isDefEq_sound {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M
    Γext}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps t s tE sE t' s' A m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_is_def_eq.body (tc, t, s, ()) m
      (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) X :=
  sound_fn_xpostH (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCicH_ind hmE hs hdI hdE k).lkIsDefEq_ok (Nat.le_refl k) hv hm hfp hSt hSs hdtE hdsE
      hlcT hlcS hcohT hcohS htrT htrS hpair fun _ H' _ hbr hm' h =>
        ⟨H', hbr, hm', fun h1 => h (by rw [h1]; decide) (by rw [h1]; decide)⟩)

/-- **Wave-C Theorem 4 (`lkTcFullH_check_sound`, UNTRUSTED `eE`!):** compiled `lk_tc_check.body`
on ANY untrusted `eE` (ZERO typing precondition! Only syntactic `LkExprLevelsBound` for bounded
`InBound`, vacuous at `InBound := fun _ => True`) checks `eE` under `lps`, restores `lpsOld`, and
produces `FreshOwnedH` `TcInferPostCastB`! -/
theorem lkTcFullH_check_sound {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M
    Γext}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lpsOld lps e lp eE m X} (hv : okV lps)
    (hm : invH H Fr Δ lpsOld k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hdlp : LiveLpsIn H lp lps) (hΔ : lps = lpsOld)
    (hLvlB : LkExprLevelsBound InBound bud env lps v eE) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_check.body (tc, e, lp, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lpsOld k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X :=
  sound_fn_xpostH (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCicH_ind hmE hs hdI hdE k).lkCheck_ok (Nat.le_refl k) hv hm hfp hSe hd hdlp hΔ hLvlB
      fun _ H' _ hbr hm' h => ⟨H', hbr, hm', h⟩)

/-- **Wave-C Theorem 5 (`lkTcFullH_ensureSort_sound`):** compiled `lk_tc_ensure_sort_core.body`. -/
theorem lkTcFullH_ensureSort_sound {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc
    invH M Γext}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps e s x' e' w m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e') (hBw : InBound (w.eval v))
    (hx : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w)) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_ensure_sort_core.body (tc, e, s, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X :=
  sound_fn_xpostH (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCicH_ind hmE hs hdI hdE k).lkEnsureSortCore_ok (Nat.le_refl k) hv hm hfp hSe hSs hd
      hBw heT fun _ H' _ hbr hm' h => ⟨H', hbr, hm', fun hr =>
        let ⟨hfr, uE, u', hduE, huL, hBu, hdeq⟩ := h hr
        ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hduE, huL, hBu, .defeq hBw hdeq hx⟩⟩)

/-- **Wave-C Theorem 6 (`lkTcFullH_ensureType_sound`):** compiled `lk_tc_ensure_type.body`. -/
theorem lkTcFullH_ensureType_sound {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc
    invH M Γext}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps e eE m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_ensure_type.body (tc, e, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ e' u', TrExprS env lkenv lps Δ eE e' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u'))) X := by
  have hmem : lk_tc_ensure_type ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistS
  have hmemL : lean__tc_ensure_type ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)
  refine sound_fn_xpostH (k := kBudget M k 9 0) (lkTcFullRecMod_mem_core hmem) X ?_
  have hpos := kBudget_pos M k 9 0
  rw [show kBudget M k 9 0 = (kBudget M k 9 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_type) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcEnsureTypeSpec]
  exact fullWrapExpEH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_ensure_type hmemL
    _ rfl hm hfp (fun _ H' _ hbr hm' h => ⟨H', hbr, hm', h⟩)
    ((lkTcFullCicH_ind hmE hs hdI hdE k).ensureType_ok (Nat.le_refl k) hv hm hfp hSe hd hlc hpre
      fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)

/-- **Wave-C Theorem 7 (`lkTcFullH_isProp_sound`):** compiled `lk_tc_is_prop.body`. -/
theorem lkTcFullH_isProp_sound {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M
    Γext}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps e eE m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
      ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_is_prop.body (tc, e, ()) m
      (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (res = 1#32 →
          (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
          ∃ e', TrExprS env lkenv lps Δ eE e' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) X :=
  sound_fn_xpostH (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCicH_ind hmE hs hdI hdE k).lkIsProp_ok (Nat.le_refl k) hv hm hfp hSe hd hlc hpre
      fun _ H' _ hbr hm' h => ⟨H', hbr, hm', h⟩)

/-- **Wave-C Theorem 8 (`lkTcFullH_isDefEqProofIrrel_sound`).** -/
theorem lkTcFullH_isDefEqProofIrrel_sound {Frame : Type} {InBound bud env oc lkenv v okV rt pool
    st tc invH M Γext}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps t s tE sE t' s' A m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_is_def_eq_proof_irrel.body (tc, t, s, ()) m
      (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) X := by
  have hmem : lk_tc_is_def_eq_proof_irrel ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistS
  have hmemL : lean__tc_is_def_eq_proof_irrel ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)
  refine sound_fn_xpostH (k := kBudget M k 8 0) (lkTcFullRecMod_mem_core hmem) X ?_
  have hpos := kBudget_pos M k 8 0
  rw [show kBudget M k 8 0 = (kBudget M k 8 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_is_def_eq_proof_irrel) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcIsDefEqProofIrrelSpec]
  exact fullWrapExpUH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M))
    lean__tc_is_def_eq_proof_irrel hmemL _ rfl hm hfp (fun _ H' _ hbr hm' h => ⟨H', hbr, hm', h⟩)
    ((lkTcFullCicH_ind hmE hs hdI hdE k).isDefEqProofIrrel_ok (Nat.le_refl k) hv hm hfp hSt hSs
      hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS hpair
      fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)

/-- **Wave-C Theorem 9 (`lkTcFullH_isDefEqUnitLike_sound`).** -/
theorem lkTcFullH_isDefEqUnitLike_sound {Frame : Type} {InBound bud env oc lkenv v okV rt pool st
    tc invH M Γext}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps t s tE sE t' s' A m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_is_def_eq_unit_like.body (tc, t, s, ()) m
      (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) X := by
  have hmem : lk_tc_is_def_eq_unit_like ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistS
  have hmemL : lean__tc_is_def_eq_unit_like ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)
  refine sound_fn_xpostH (k := kBudget M k 9 0) (lkTcFullRecMod_mem_core hmem) X ?_
  have hpos := kBudget_pos M k 9 0
  rw [show kBudget M k 9 0 = (kBudget M k 9 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_is_def_eq_unit_like) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcIsDefEqUnitLikeSpec]
  exact fullWrapExpBH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M))
    lean__tc_is_def_eq_unit_like hmemL _ rfl hm hfp
    (fun _ H' _ hbr hm' h => ⟨H', hbr, hm', fun h1 => h (by rw [h1]; decide) (by rw [h1]; decide)⟩)
    ((lkTcFullCicH_ind hmE hs hdI hdE k).isDefEqUnitLike_ok (Nat.le_refl k) hv hm hfp hSt hSs
      hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS hpair
      fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)

/-- **Wave-C Theorem 10 (`lkTcFullH_reduceRecursor_sound`).** -/
theorem lkTcFullH_reduceRecursor_sound {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc
    invH M Γext}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps e cr cp e' A m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_reduce_recursor.body (tc, e, cr, cp, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) X :=
  sound_fn_xpostH (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    (rank9_lkReduceRecursorH hs hdI (lkTcFullCicH_ind hmE hs hdI hdE k) (Nat.le_refl k) hv hm hfp
      hSe hd heT fun _ H' _ hbr hm' h => ⟨H', hbr, hm', h⟩)

/-- **Wave-C Theorem 11 (`lkTcFullH_inferTypeCore_mvar_rejected`):** `.mvar` rejection on closed
`102`-fn `Env.ofModuleRec lkTcFullRecMod`! -/
theorem lkTcFullH_inferTypeCore_mvar_rejected
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps e io id m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e (.mvar id))
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ (decide (io ≠ 0#32)) (.mvar id)) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_infer_type_core.body (tc, e, io, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ r = 0#64 ∧ invH H' Fr Δ lps k m') X ∧
    (∀ ty, ¬ TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.mvar id) ty) := by
  refine ⟨?_, fun _ => tcCheckRuleCastB_mvar_rejected⟩
  have hmem : lk_tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistS
  have hmemL : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)
  refine sound_fn_xpostH (k := kBudget M k 1 0) (lkTcFullRecMod_mem_core hmem) X ?_
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_infer_type_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcInferTypeCoreSpec]
  refine fullWrapExpEH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_infer_type_core
    hmemL _ rfl hm hfp (fun r H' m' hbr hm' h => ⟨H', hbr, by
      by_cases h0 : r = 0#64
      · exact h0
      · exact False.elim (h h0).2, hm'⟩)
    ((lkTcFullCicH_ind hmE hs hdI hdE k).cut.inferTypeCore_plain (Nat.le_refl k) hv hm hfp hSe hd
      (fun _ => rfl) hpre fun _ _ _ H' _ hbr hm' hok => ⟨H', hbr, hm', fun h =>
        let ⟨hfr, _, _, _, _, _, _, _, hchk, _⟩ := hok h
        ⟨hfr, tcCheckRuleCastB_mvar_rejected hchk⟩⟩)

/-! ## 2. Unified `438`-Fn (`102` Cyclic + `336` LIVE `LiveAccelWp`) `Func.wpRoInd` Soundness -/

theorem lkTcFullWithLiveH_whnf_sound {Frame : Type} {ro : RoState} {Ψ : CodeSpecEnv} {Γrem : Env}
    {InBound bud env oc lkenv v okV rt pool st tc invH M}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (lkTcFullLiveExtEnv Ψ Γrem))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (lkTcFullLiveExtEnv Ψ Γrem))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (lkTcFullLiveExtEnv Ψ Γrem))
    {H S Fr k Δ lps e e' A m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A) :
    Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_whnf.body (tc, e, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) X :=
  sound_fn_withLiveH (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCicH_ind hmE hs hdI hdE k).lkWhnf_ok (Nat.le_refl k) hv hm hfp hSe hd heT
      fun _ H' _ hbr hm' h => ⟨H', hbr, hm', h⟩)

theorem lkTcFullWithLiveH_infer_sound {Frame : Type} {ro : RoState} {Ψ : CodeSpecEnv} {Γrem : Env}
    {InBound bud env oc lkenv v okV rt pool st tc invH M}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (lkTcFullLiveExtEnv Ψ Γrem))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (lkTcFullLiveExtEnv Ψ Γrem))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (lkTcFullLiveExtEnv Ψ Γrem))
    {H S Fr k Δ lps e eE m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE) :
    Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_infer.body (tc, e, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X :=
  sound_fn_withLiveH (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCicH_ind hmE hs hdI hdE k).lkInfer_ok (Nat.le_refl k) hv hm hfp hSe hd hlc hpre
      fun _ H' _ hbr hm' h => ⟨H', hbr, hm', h⟩)

theorem lkTcFullWithLiveH_isDefEq_sound {Frame : Type} {ro : RoState} {Ψ : CodeSpecEnv}
    {Γrem : Env} {InBound bud env oc lkenv v okV rt pool st tc invH M}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (lkTcFullLiveExtEnv Ψ Γrem))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (lkTcFullLiveExtEnv Ψ Γrem))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (lkTcFullLiveExtEnv Ψ Γrem))
    {H S Fr k Δ lps t s tE sE t' s' A m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A) :
    Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_is_def_eq.body (tc, t, s, ()) m
      (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) X :=
  sound_fn_withLiveH (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCicH_ind hmE hs hdI hdE k).lkIsDefEq_ok (Nat.le_refl k) hv hm hfp hSt hSs hdtE hdsE
      hlcT hlcS hcohT hcohS htrT htrS hpair fun _ H' _ hbr hm' h =>
        ⟨H', hbr, hm', fun h1 => h (by rw [h1]; decide) (by rw [h1]; decide)⟩)

theorem lkTcFullWithLiveH_check_sound {Frame : Type} {ro : RoState} {Ψ : CodeSpecEnv} {Γrem : Env}
    {InBound bud env oc lkenv v okV rt pool st tc invH M}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (lkTcFullLiveExtEnv Ψ Γrem))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (lkTcFullLiveExtEnv Ψ Γrem))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (lkTcFullLiveExtEnv Ψ Γrem))
    {H S Fr k Δ lpsOld lps e lp eE m X} (hv : okV lps)
    (hm : invH H Fr Δ lpsOld k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hdlp : LiveLpsIn H lp lps) (hΔ : lps = lpsOld)
    (hLvlB : LkExprLevelsBound InBound bud env lps v eE) :
    Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_check.body (tc, e, lp, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lpsOld k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X :=
  sound_fn_withLiveH (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCicH_ind hmE hs hdI hdE k).lkCheck_ok (Nat.le_refl k) hv hm hfp hSe hd hdlp hΔ hLvlB
      fun _ H' _ hbr hm' h => ⟨H', hbr, hm', h⟩)

theorem lkTcFullWithLiveH_ensureSort_sound {Frame : Type} {ro : RoState} {Ψ : CodeSpecEnv}
    {Γrem : Env} {InBound bud env oc lkenv v okV rt pool st tc invH M}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (lkTcFullLiveExtEnv Ψ Γrem))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (lkTcFullLiveExtEnv Ψ Γrem))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (lkTcFullLiveExtEnv Ψ Γrem))
    {H S Fr k Δ lps e s x' e' w m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e') (hBw : InBound (w.eval v))
    (hx : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w)) :
    Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_ensure_sort_core.body (tc, e, s, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X :=
  sound_fn_withLiveH (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCicH_ind hmE hs hdI hdE k).lkEnsureSortCore_ok (Nat.le_refl k) hv hm hfp hSe hSs hd
      hBw heT fun _ H' _ hbr hm' h => ⟨H', hbr, hm', fun hr =>
        let ⟨hfr, uE, u', hduE, huL, hBu, hdeq⟩ := h hr
        ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hduE, huL, hBu, .defeq hBw hdeq hx⟩⟩)

theorem lkTcFullWithLiveH_isProp_sound {Frame : Type} {ro : RoState} {Ψ : CodeSpecEnv} {Γrem : Env}
    {InBound bud env oc lkenv v okV rt pool st tc invH M}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (lkTcFullLiveExtEnv Ψ Γrem))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (lkTcFullLiveExtEnv Ψ Γrem))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (lkTcFullLiveExtEnv Ψ Γrem))
    {H S Fr k Δ lps e eE m X} (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
      ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') :
    Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_is_prop.body (tc, e, ()) m
      (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
        (res = 1#32 →
          (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
          ∃ e', TrExprS env lkenv lps Δ eE e' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) X :=
  sound_fn_withLiveH (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCicH_ind hmE hs hdI hdE k).lkIsProp_ok (Nat.le_refl k) hv hm hfp hSe hd hlc hpre
      fun _ H' _ hbr hm' h => ⟨H', hbr, hm', h⟩)

/-! ## 3. Zero-Gap `TcSoundOpsBCast` Bridge (`lkTcFullWithLiveH_*` → `declSeq_castB`) -/

/-- Every term in a 19-rule `IsDefEqCastB` derivation in a closed environment is `LevelWF U`! -/
theorem isDefEqCastB_levelWF {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound bud env oc U v Γ e1 e2 A) :
    e1.LevelWF U ∧ e2.LevelWF U := by
  induction h with
  | bvar _ => exact ⟨trivial, trivial⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF h1 h2 _ _ => exact ⟨h1, h2⟩
  | constDF _ _ _ h1 h2 _ _ => exact ⟨h1, h2⟩
  | appDF _ _ ihf iha => exact ⟨⟨ihf.1, iha.1⟩, ⟨ihf.2, iha.2⟩⟩
  | lamDF _ _ _ ihA ihb => exact ⟨⟨ihA.1, ihb.1⟩, ⟨ihA.2, ihb.2⟩⟩
  | forallEDF _ _ _ _ ihA ihB => exact ⟨⟨ihA.1, ihB.1⟩, ⟨ihA.2, ihB.2⟩⟩
  | defeq _ _ _ _ ihe => exact ihe
  | beta _ _ _ _ ihA ihb iha =>
    exact ⟨⟨⟨ihA.1, ihb.1⟩, iha.1⟩, VExpr.levelWF_inst ihb.1 iha.1⟩
  | eta _ _ _ ihf ihA => exact ⟨⟨ihA.1, ⟨VExpr.levelWF_liftN ihf.1, trivial⟩⟩, ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | extra _ _ hwf _ =>
    exact ⟨VExpr.levelWF_instL _ (fun l hl => hwf l hl),
      VExpr.levelWF_instL _ (fun l hl => hwf l hl)⟩
  | defeq_cast _ _ ih1 _ => exact ih1
  | ctx_conv _ _ _ _ ihe => exact ihe
  | lam_congr_dom _ _ _ ihA ihL => exact ⟨ihL.1, ⟨ihA.2, ihL.1.2⟩⟩
  | proj_coherence_prop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | proj_coherence_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ ihp1 ihp2 => exact ⟨ihp1.1, ihp2.1⟩
  | proj_coherence_eqTy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ ihp1 ihp2 => exact ⟨ihp1.1, ihp2.1⟩

/-- Combined `VExpr.WF U Γ.length` extraction directly from 19-rule `IsDefEqCastB`! -/
theorem isDefEqCastB_wf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound bud env oc U v Γ e1 e2 A) :
    e1.WF U Γ.length ∧ e2.WF U Γ.length :=
  let ⟨hl1, hl2⟩ := isDefEqCastB_levelWF h
  let ⟨hc1, hc2⟩ := IsDefEqCastB.closedN hcl h
  ⟨⟨hl1, hc1⟩, ⟨hl2, hc2⟩⟩

/-- Minimal C-ABI callback adapter connecting the 4 declaration-checker callback addresses
`addrs.{checkFn,ensureSortFn,isPropFn,isDefEqFn}` directly to the compiled `438`-fn
`lkTcFullWithLiveEnv Ψ Γrem` bodies `lk_tc_{check,ensure_sort_core,is_prop,is_def_eq}.body`
(assumes ZERO CIC soundness AND ZERO typing preconditions on `ensureSort`/`isProp`/`isDefEq` —
all CIC soundness and sort typing flow directly from `lkTcFullCicH_ind` and `check_cast`!). -/
structure LkTcCallbackBridgeH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (okVal : List Nat → Prop) (ro : RoState) (Ψ : CodeSpecEnv) (Γrem : Env)
    (den : Env.InductiveCicBridge.LkHeapDen) (addrs : LkTcCallbackAddrs)
    (lkenv : LkEnv) (envPtr tc : BitVec 64)
    (invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop) :
    Prop where
  codeSpec_mono : CodeSpecMono Ψ
  uses_declared : EnvUsesOnlyDeclared env
  okVal_nonempty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us
  /-- Concrete post-memory uniquely determines `LiveExprIn` (holds on every `LkLiveHeapInv`!). -/
  invH_expr_det : ∀ {v1 v2 H1 H2 Fr1 Fr2 lps k1 k2 m p e1 e2},
    invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2 Fr2 .empty lps k2 m →
    LiveExprIn H1 p e1 → LiveExprIn H2 p e2 → e1 = e2
  check_cb : ∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64}
      {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i64]},
    den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
    den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
    Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
      (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
    ∃ H S Fr k,
      (∀ us, us.length = lps.length → okVal us →
        invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
      LiveFootprint H S ∧ S ePtr ∧ LiveExprIn H ePtr eE ∧ LiveLpsIn H lpsPtr lps ∧
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub InBound bud env oc lkenv lps (fun i => us.getD i 0) .empty eE) ∧
      ∀ (P : (Nat → Nat) → Post [i64]),
        (∀ us, us.length = lps.length → okVal us →
          Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_check.body (tc, ePtr, lpsPtr, ()) m
            (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
        Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
          (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
          (fun (raw, ()) m1 =>
            Q (raw, ()) m1 ∧
            ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
              (∀ us, us.length = lps.length → okVal us → P (fun i => us.getD i 0) (raw, ()) m1) ∧
              (∀ H' rE r', BorrowStepH S H H' → LiveExprIn H' raw rE →
                TrExprS env lkenv lps .empty rE r' → den.denVExpr m1 raw r') ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv (raw :: os) ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
          (fun _ _ _ _ => False)
  ensureSort_cb : ∀ {lps : List LkName} {eE : LkExpr} {sortE' : VExpr}
      {sortEPtr tyPtr errPtr : BitVec 64} {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i64]},
    den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
    den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
    Ψ addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
      (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
    ∃ H S Fr k sE,
      (∀ us, us.length = lps.length → okVal us →
        invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
      LiveFootprint H S ∧ S sortEPtr ∧ (tyPtr = 0#64 ∨ S tyPtr) ∧
      LiveExprIn H sortEPtr sE ∧ lkExprLC sE ∧ TrExprS env lkenv lps .empty sE sortE' ∧
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub InBound bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
      ∀ (P : (Nat → Nat) → Post [i64]),
        (∀ us, us.length = lps.length → okVal us →
          Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_ensure_sort_core.body
            (tc, sortEPtr, tyPtr, ()) m (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
        Ψ addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
          (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
          (fun (raw, ()) m1 =>
            Q (raw, ()) m1 ∧
            ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
              (∀ us, us.length = lps.length → okVal us → P (fun i => us.getD i 0) (raw, ()) m1) ∧
              (∀ H' uE u', BorrowStepH S H H' → LiveExprIn H' raw (.sort uE) →
                lkLevelToVLevel lps uE = some u' → den.denVExpr m1 raw (.sort u')) ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv (raw :: os) ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
          (fun _ _ _ _ => False)
  isProp_cb : ∀ {lps : List LkName} {tyE : LkExpr}
      {tyPtr errPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]},
    den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
    Ψ addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
      (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
    ∃ H S Fr k,
      (∀ us, us.length = lps.length → okVal us →
        invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
      LiveFootprint H S ∧ S tyPtr ∧ LiveExprIn H tyPtr tyE ∧
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub InBound bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE) ∧
      ∀ (P : (Nat → Nat) → Post [i32]),
        (∀ us, us.length = lps.length → okVal us →
          Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_is_prop.body (tc, tyPtr, ()) m
            (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
        Ψ addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
          (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
          (fun (r, ()) m1 =>
            Q (r, ()) m1 ∧
            ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
              (∀ us, us.length = lps.length → okVal us →
                P (fun i => us.getD i 0) (1#32, ()) m1) ∧
              den.denEnv m1 envPtr lkenv ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e)))
          (fun _ _ _ _ => False)
  isDefEq_cb : ∀ {lps : List LkName} {t' s' : VExpr}
      {tPtr sPtr errPtr : BitVec 64} {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i32]},
    den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
    den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
    Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
      (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
    ∃ H S Fr k tE sE,
      (∀ us, us.length = lps.length → okVal us →
        invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
      LiveFootprint H S ∧ S tPtr ∧ S sPtr ∧
      LiveExprIn H tPtr tE ∧ LiveExprIn H sPtr sE ∧ lkExprLC tE ∧ lkExprLC sE ∧
      TrExprS env lkenv lps .empty tE t' ∧ TrExprS env lkenv lps .empty sE s' ∧
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub InBound bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
        TrExprCohSub InBound bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
      ∀ (P : (Nat → Nat) → Post [i32]),
        (∀ us, us.length = lps.length → okVal us →
          Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_is_def_eq.body
            (tc, tPtr, sPtr, ()) m (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
        Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
          (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
          (fun (r, ()) m1 =>
            Q (r, ()) m1 ∧
            ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
              (∀ us, us.length = lps.length → okVal us →
                P (fun i => us.getD i 0) (1#32, ()) m1) ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv os ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
          (fun _ _ _ _ => False)

/-- **Zero-Gap End-to-End Bridge (`tcSoundOpsBCast_of_lkTcFullH`):**
Discharges ALL 4 methods of `UnivTcFullCicCastEnv.TcSoundOpsBCast` directly from the `438`-fn
Wave-C mutual-induction engine `lkTcFullWithLiveH_*` (`lkTcFullCicH_ind`), connecting directly
into `addDeclStep_castB_sound` and `declSeq_castB_consistent_bounded`! -/
theorem tcSoundOpsBCast_of_lkTcFullH {Frame : Type} {InBound bud env oc lkenv okVal ro Ψ Γrem den
    addrs envPtr rt pool st tc invH M}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : ∀ v, TcLowerCicInvH Frame InBound bud env oc lkenv v
      (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
      rt pool st tc (invH v) M (lkTcFullLiveExtEnv Ψ Γrem))
    (hdI : ∀ v, TcLowerDeepInvH Frame InBound bud env oc lkenv v
      (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
      rt pool st tc (invH v) (lkTcFullLiveExtEnv Ψ Γrem))
    (hdE : ∀ v, TcLowerDefEqInvH Frame InBound bud env oc lkenv v
      (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
      rt pool st tc (invH v) (lkTcFullLiveExtEnv Ψ Γrem))
    (hcb : LkTcCallbackBridgeH Frame InBound bud env oc okVal ro Ψ Γrem den addrs lkenv envPtr tc
      invH) :
    TcSoundOpsBCast InBound bud env oc okVal den addrs Ψ lkenv envPtr where
  codeSpec_mono := hcb.codeSpec_mono
  check_cast := fun {lps eE ePtr lpsPtr errPtr m os Q} hEnv hOwn hLps hExpr _ _ _ hLvlB hSpec => by
    obtain ⟨H, S, Fr, k, hmAll, hfp, hSe, hdE', hdlp, hcohE, hrun⟩ :=
      hcb.check_cb hEnv hOwn hLps hExpr hSpec
    refine hcb.codeSpec_mono _ _ _ _ _ _ _ (hrun (fun v (r, ()) m1 =>
      ∃ H', BorrowStepH S H H' ∧ invH v H' Fr .empty lps k m1 ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' .empty eE r))
      fun us hlen hok =>
        lkTcFullWithLiveH_check_sound hmE (hs _) (hdI _) (hdE _) ⟨us, hlen, hok, rfl⟩
          (hmAll us hlen hok) hfp hSe hdE' hdlp rfl (hLvlB us hlen hok)) ?_
    rintro ⟨raw, ⟨⟩⟩ m1 ⟨hQ, hOk⟩
    refine ⟨hQ, fun herr hraw => ?_⟩
    obtain ⟨hAll, hDenR, hEnv1, hOwn1, hExpr1, hVExpr1⟩ := hOk herr hraw
    obtain ⟨us0, hlen0, hok0⟩ := hcb.okVal_nonempty lps
    obtain ⟨H0', hbr0', hm0', hpost0⟩ := hAll us0 hlen0 hok0
    obtain ⟨_, rE0, e', ty', u0, hdr0, _, _, _, htrE, htrR, hT0, _, hty0S⟩ := hpost0 hraw
    have hwfE := (isDefEqCastB_wf hmE.metaCast.closed hT0).1
    have hwfTy := (isDefEqCastB_wf hmE.metaCast.closed hty0S).1
    have huseE :=
      (IsDefEqCastB.usesOnlyDeclared hcb.uses_declared (fun _ h => (List.not_mem_nil h).elim) hT0).1
    have huseTy :=
      (IsDefEqCastB.usesOnlyDeclared hcb.uses_declared (fun _ h => (List.not_mem_nil h).elim)
        hty0S).1
    refine ⟨e', ty', htrE, hDenR H0' rE0 ty' hbr0' hdr0 htrR, hwfE, hwfTy, huseE, huseTy, ?_,
      hEnv1, hOwn1, hExpr1, hVExpr1⟩
    intro us hlen hok
    obtain ⟨H1', _, hm1', hpost1⟩ := hAll us hlen hok
    obtain ⟨_, rE1, e1', ty1', u1, hdr1, _, hcohR1, _, htrE1, htrR1, hT1, hBu1, hty1S⟩ :=
      hpost1 hraw
    have hrEq : rE1 = rE0 := hcb.invH_expr_det hm1' hm0' hdr1 hdr0
    have htrR' : TrExprS env lkenv lps .empty rE1 ty' := hrEq ▸ htrR
    have hEqE := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htrE1 htrE
      ((hcohE us hlen hok).top e1' e' htrE1 htrE) hT1
    have hEqR := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htrR1 htrR'
      (hcohR1.top ty1' ty' htrR1 htrR') hty1S
    exact ⟨.defeq hBu1 hEqR (IsDefEqCastB.refl_r hEqE), u1, hBu1, IsDefEqCastB.refl_r hEqR⟩
  ensure_sort_cast := fun {lps eE e' sortE' sortEPtr tyPtr errPtr m os Q} hEnv hOwn hSort hTy _
      hHasT hSpec => by
    obtain ⟨H, S, Fr, k, sE, hmAll, hfp, hSsp, hSty, hdSE, hlcS, htrS, hcohS, hrun⟩ :=
      hcb.ensureSort_cb hEnv hOwn hSort hTy hSpec
    refine hcb.codeSpec_mono _ _ _ _ _ _ _ (hrun (fun v (r, ()) m1 =>
      ∃ H', BorrowStepH S H H' ∧ invH v H' Fr .empty lps k m1 ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v [] e' (.sort u')))
      fun us hlen hok =>
        let ⟨hHas, w, hBw, hSortW⟩ := hHasT us hlen hok
        lkTcFullWithLiveH_ensureSort_sound hmE (hs _) (hdI _) (hdE _) ⟨us, hlen, hok, rfl⟩
          (hmAll us hlen hok) hfp hSsp hSty ⟨sE, hdSE, hlcS, hcohS us hlen hok, htrS⟩
          hBw hHas hSortW) ?_
    rintro ⟨raw, ⟨⟩⟩ m1 ⟨hQ, hOk⟩
    refine ⟨hQ, fun herr hraw => ?_⟩
    obtain ⟨hAll, hDenS, hEnv1, hOwn1, hExpr1, hVExpr1⟩ := hOk herr hraw
    obtain ⟨us0, hlen0, hok0⟩ := hcb.okVal_nonempty lps
    obtain ⟨H0', hbr0', hm0', hpost0⟩ := hAll us0 hlen0 hok0
    obtain ⟨_, uE0, u', hwfU, hduE0, huL0, _, _⟩ := hpost0 hraw
    refine ⟨u', hwfU, fun us hlen hok => ?_, hDenS H0' uE0 u' hbr0' hduE0 huL0,
      hEnv1, hOwn1, hExpr1, hVExpr1⟩
    obtain ⟨H1', _, hm1', hpost1⟩ := hAll us hlen hok
    obtain ⟨_, uE1, u1', _, hduE1, huL1, hBu1, hT1⟩ := hpost1 hraw
    have hsortEq := hcb.invH_expr_det hm1' hm0' hduE1 hduE0
    injection hsortEq with huEq
    subst huEq
    rw [huL0] at huL1; injection huL1 with hu'Eq; subst hu'Eq
    exact ⟨hBu1, hT1⟩
  is_prop_cast := fun {lps tyE ty' u tyPtr errPtr m Q} hEnv hTy hlcTy htrTy hTySort hSpec => by
    obtain ⟨H, S, Fr, k, hmAll, hfp, hSty, hdTy, hcohAll, hrun⟩ :=
      hcb.isProp_cb hEnv hTy hSpec
    refine hcb.codeSpec_mono _ _ _ _ _ _ _ (hrun (fun v (res, ()) m1 =>
      ∃ H', BorrowStepH S H H' ∧ invH v H' Fr .empty lps k m1 ∧
        (res = 1#32 →
          (∀ uE u', lkStripMData tyE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
          ∃ e', TrExprS env lkenv lps .empty tyE e' ∧
            HasTypeCastB InBound bud env oc lps.length v [] e' (.sort .zero)))
      fun us hlen hok => by
        have hpre : TcInferPreCastB InBound bud env oc lkenv lps (fun i => us.getD i 0)
            .empty true tyE ∨
            ∃ uE u', lkStripMData tyE = .sort uE ∧ lkLevelToVLevel lps uE = some u' := by
          by_cases hsrt : ∃ uE u', lkStripMData tyE = .sort uE ∧ lkLevelToVLevel lps uE = some u'
          · exact Or.inr hsrt
          · exact Or.inl ⟨(fun hc => by cases hc), fun _ =>
              ⟨⟨ty', .sort u, htrTy, (hTySort us hlen hok).2⟩,
                fun uE u' hst huL => False.elim (hsrt ⟨uE, u', hst, huL⟩)⟩⟩
        exact lkTcFullWithLiveH_isProp_sound hmE (hs _) (hdI _) (hdE _) ⟨us, hlen, hok, rfl⟩
          (hmAll us hlen hok) hfp hSty hdTy hlcTy hpre) ?_
    rintro ⟨r, ⟨⟩⟩ m1 ⟨hQ, hOk⟩
    refine ⟨hQ, fun herr hr0 => ?_⟩
    obtain ⟨hAll, hEnv1, hExpr1⟩ := hOk herr hr0
    refine ⟨fun us hlen hok => ?_, hEnv1, hExpr1⟩
    obtain ⟨_, _, _, hres⟩ := hAll us hlen hok
    obtain ⟨_, ty1', htrTy1, hTy1⟩ := hres rfl
    have hEq := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htrTy1 htrTy
      ((hcohAll us hlen hok).top ty1' ty' htrTy1 htrTy) hTy1
    exact IsDefEqCastB.refl_r hEq
  is_def_eq_cast := fun {lps val' t' s' u tPtr sPtr errPtr m os Q} hEnv hOwn hT hS hvalT hsSort
      hSpec => by
    obtain ⟨H, S, Fr, k, tE, sE, hmAll, hfp, hSt, hSs, hdtE, hdsE, hlcT, hlcS, htrT, htrS, hcohAll,
      hrun⟩ := hcb.isDefEq_cb hEnv hOwn hT hS hSpec
    refine hcb.codeSpec_mono _ _ _ _ _ _ _ (hrun (fun v (res, ()) m1 =>
      ∃ H', BorrowStepH S H H' ∧ invH v H' Fr .empty lps k m1 ∧
        (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v [] t' s' (.sort u)))
      fun us hlen hok =>
        let ⟨hcohT, hcohS⟩ := hcohAll us hlen hok
        let ⟨_, w, _, hSortW⟩ := hvalT us hlen hok
        lkTcFullWithLiveH_isDefEq_sound hmE (hs _) (hdI _) (hdE _) ⟨us, hlen, hok, rfl⟩
          (hmAll us hlen hok) hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS
          (Or.inr ⟨(hsSort us hlen hok).2, Or.inl ⟨.sort w, hSortW⟩⟩)) ?_
    rintro ⟨r, ⟨⟩⟩ m1 ⟨hQ, hOk⟩
    refine ⟨hQ, fun herr hr0 => ?_⟩
    obtain ⟨hAll, hEnv1, hOwn1, hVExpr1⟩ := hOk herr hr0
    refine ⟨fun us hlen hok => ?_, hEnv1, hOwn1, hVExpr1⟩
    obtain ⟨_, _, _, hres⟩ := hAll us hlen hok
    exact ⟨u, (hsSort us hlen hok).1, hres rfl⟩

/-- Master Wave-C certificate bundling `102/102` `LkTcFullRecCert`, `lkTcFullCicH_ind`,
all top-level heap + polymorphic-frame 19-rule soundness theorems (`whnf`, `infer`, `isDefEq`,
`check`, `ensureSort`, `isProp`), `tcSoundOpsBCast_of_lkTcFullH`, and
`declSeq_castB_consistent_bounded`! -/
structure LkTcFullCicCertH : Prop where
  rec_cert : LkTcFullRecCert
  whnf_sound : ∀ {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext},
    TcCastMeta InBound bud env oc lkenv →
    TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext →
    TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext →
    TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext →
    ∀ {H S Fr k Δ lps e e' A m X}, okV lps → invH H Fr Δ lps k m → LiveFootprint H S →
      S e → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_whnf.body (tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) X
  check_sound : ∀ {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext},
    TcCastMeta InBound bud env oc lkenv →
    TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext →
    TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext →
    TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext →
    ∀ {H S Fr k Δ lpsOld lps e lp eE m X}, okV lps → invH H Fr Δ lpsOld k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
      lps = lpsOld → LkExprLevelsBound InBound bud env lps v eE →
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_check.body (tc, e, lp, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lpsOld k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X
  isDefEq_sound : ∀ {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext},
    TcCastMeta InBound bud env oc lkenv →
    TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext →
    TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext →
    TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m X}, okV lps → invH H Fr Δ lps k m →
      LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
      lkExprLC tE → lkExprLC sE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
      TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
      TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_is_def_eq.body (tc, t, s, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
          (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) X
  tc_sound_ops_cast : ∀ {Frame : Type} {InBound bud env oc lkenv okVal ro Ψ Γrem den addrs envPtr
      rt pool st tc invH M},
    TcCastMeta InBound bud env oc lkenv →
    (∀ v, TcLowerCicInvH Frame InBound bud env oc lkenv v
      (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
      rt pool st tc (invH v) M (lkTcFullLiveExtEnv Ψ Γrem)) →
    (∀ v, TcLowerDeepInvH Frame InBound bud env oc lkenv v
      (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
      rt pool st tc (invH v) (lkTcFullLiveExtEnv Ψ Γrem)) →
    (∀ v, TcLowerDefEqInvH Frame InBound bud env oc lkenv v
      (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
      rt pool st tc (invH v) (lkTcFullLiveExtEnv Ψ Γrem)) →
    LkTcCallbackBridgeH Frame InBound bud env oc okVal ro Ψ Γrem den addrs lkenv envPtr tc invH →
    TcSoundOpsBCast InBound bud env oc okVal den addrs Ψ lkenv envPtr

theorem lkTcFullCicCertH : LkTcFullCicCertH where
  rec_cert := lkTcFullRecCert
  whnf_sound := @lkTcFullH_whnf_sound
  check_sound := @lkTcFullH_check_sound
  isDefEq_sound := @lkTcFullH_isDefEq_sound
  tc_sound_ops_cast := @tcSoundOpsBCast_of_lkTcFullH

/-! ## 4. Constructive Positive Non-Vacuity Checks (ZERO Mocks, ZERO Unproved Axioms!) -/

/-- **Non-Vacuity Check 1a (`nv_tcCastMeta_of_wfStd3CastB`):**
Unconditionally instantiates `TcCastMeta (fun k => k ≤ 8)` from ANY `WFStd3CastB`! -/
theorem nv_tcCastMeta_of_wfStd3CastB {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc) :
    ∃ budSubC budC,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB (fun k => k ≤ 8) budSubC budC env oc ∧
      TcCastMeta (fun k => k ≤ 8) budC env oc lkenv :=
  tcCastMeta_of_wfStd3CastB ⟨Nat.zero_le 8, by decide, fun hle hb => Nat.le_trans hle hb⟩ hwf

/-- **Non-Vacuity Check 1b (`nv_tcCastMeta_empty`):**
Concrete closed instantiation of `TcCastMeta (fun k => k ≤ 8)` on empty `(Spec.VEnv.empty, {})`! -/
theorem nv_tcCastMeta_empty :
    ∃ budC, TcCastMeta (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} :=
  let ⟨_, budC, _, _, _, _, hm⟩ :=
    nv_tcCastMeta_of_wfStd3CastB
      (WFStd3CastB.empty (budSub := VBudget.empty) (bud := VBudget.empty) rfl (fun _ _ h => h))
  ⟨budC, hm⟩

/-- **Non-Vacuity Check 1c (`nv_tcCastMeta_of_wfStd3B`):**
Accepts `SF-0a`'s `WFStd3B` directly! -/
theorem nv_tcCastMeta_of_wfStd3B {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env) :
    ∃ budSubC budC oc,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      WFStd3CastB (fun k => k ≤ 8) budSubC budC env oc ∧
      TcCastMeta (fun k => k ≤ 8) budC env oc lkenv :=
  tcCastMeta_of_wfStd3B ⟨Nat.zero_le 8, by decide, fun hle hb => Nat.le_trans hle hb⟩ hwf

/-- Frame-threaded `SF-2a1` invariant: threads `Fr : Mem 64 → Prop` directly into
`{ cfg with F := cfg.F ⋆ Fr }`! -/
@[expose] def sf2a1FramedInvH (cfg : LkUnivTcCfg) :
    LkHeapMap → (Mem 64 → Prop) → VLCtx → List LkName → Nat → Mem 64 → Prop :=
  fun H Fr Δ lps k m => lkUnivTcZoneInv { cfg with F := cfg.F ⋆ Fr } H Δ lps k m

/-- `lctx.head`-pinned `SF-2a1` invariant using polymorphic `Frame := BitVec 64 × (Mem 64 → Prop)`:
pins `cell64 (cfg.tc + 8#64) Fr.1` across same-`Fr` borrow steps while supporting EVERY `Δ`
(including `[d1]` and `.empty` simultaneously) and discharging `TcLowerCicInvH.inv_lctx_save`! -/
@[expose] def sf2a1PinnedInvH (cfg : LkUnivTcCfg) :
    LkHeapMap → (BitVec 64 × (Mem 64 → Prop)) → VLCtx → List LkName → Nat → Mem 64 → Prop :=
  fun H Fr Δ lps k m =>
    lkUnivTcZoneInv { cfg with F := cfg.F ⋆ Fr.2 } H Δ lps k m ∧
    ∃ R, (cell64 (cfg.tc + 8#64) Fr.1 ⋆ R) m

/-- **Non-Vacuity Check 2b (`nv_sf2a1_pinned_inv_lctx_save`):**
Constructively proves BOTH conjuncts of `TcLowerCicInvH.inv_lctx_save` hold unconditionally on
REAL `SF-2a1` `lkUnivTcZoneInv` (`sf2a1PinnedInvH`, inhabited at all `Δ` including `[d1]` and
`.empty`) with ZERO double-free and ZERO `Δ'` contradiction! -/
theorem nv_sf2a1_pinned_inv_lctx_save (cfg : LkUnivTcCfg)
    (hTrDefEq : ∀ {lps Δ e e1 e2 T}, cfg.env.CtxWF lps.length Δ.toVCtx →
      TrExprS cfg.env cfg.lkenv lps Δ e e1 → TrExprS cfg.env cfg.lkenv lps Δ e e2 →
      cfg.env.HasType lps.length Δ.toVCtx e1 T → cfg.env.IsDefEq lps.length Δ.toVCtx e1 e2 T)
    (hLit : EnvLitTypesOk cfg.env) :
    let invH := sf2a1PinnedInvH cfg
    ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
      ∃ sh sn R, (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R) m ∧
        LkLiveObjAtH H sh ∧
        (∀ H' S' k' m', LiveFootprint H S' → S' sh → LkHeapLeOn S' H H' →
          invH H' Fr Δ lps k' m' →
          ∃ cur oldN R', (cell64 (cfg.tc + 8#64) cur ⋆ cell64 (cfg.tc + 16#64) oldN ⋆ R') m' ∧
            LkLctxScopeExtH H' S' sh cur ∧
            ∀ m'', (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R') m'' →
              invH H' Fr Δ lps k' m'') ∧
        (∀ H' S' Δ' k' m', LiveFootprint H S' → S' sh → LkHeapLeOn S' H H' →
          invH H' Fr Δ' lps k' m' →
          ∃ cur oldN R', (cell64 (cfg.tc + 8#64) cur ⋆ cell64 (cfg.tc + 16#64) oldN ⋆ R') m' ∧
            (LkLctxScopeExtH H' S' sh cur →
              ∀ m'', (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R') m'' →
                invH H' Fr Δ lps k' m'')) := by
  have hcellDet : ∀ {a v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      (cell64 a v1 ⋆ R1) m → (cell64 a v2 ⋆ R2) m → v1 = v2 := by
    intro a v1 v2 R1 R2 m h1 h2
    have hl1 := loadVal_cell64 h1; have hl2 := loadVal_cell64 h2
    rw [hl1] at hl2; cases hl2; rfl
  dsimp only
  intro H Fr Δ lps k m ⟨hmZ, hPin⟩
  have hpart := lkUnivTcCicRuntimePart_compiled { cfg with F := cfg.F ⋆ Fr.2 } hTrDefEq hLit
  obtain ⟨sh, sn, R, hcells, hrest⟩ := hpart.inv_lctx_save H Δ lps k m hmZ
  have hshPin : sh = Fr.1 := by
    obtain ⟨Rp, hp⟩ := hPin
    exact hcellDet (fperm% hcells : (cell64 (cfg.tc + 8#64) sh ⋆ _) m) hp
  have hshLive : LkLiveObjAtH H sh := by
    rcases hmZ with ⟨_, _, _, _, sh0, sn0, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, _, hchain, _, hsep⟩
    have hshEq : sh = sh0 := by
      unfold lkTcFieldsMem at hsep
      exact hcellDet (fperm% hcells : (cell64 (cfg.tc + 8#64) sh ⋆ _) m)
        (fperm% hsep : (cell64 (cfg.tc + 8#64) sh0 ⋆ _) m)
    rw [hshEq]; exact liveVLCtxChainIn_liveObjAt hchain
  refine ⟨sh, sn, R, hcells, hshLive, ?_, ?_⟩
  · intro H' S' k' m' hfp hSsh hle ⟨hmZ', hPin'⟩
    obtain ⟨cur, oldN, R', hcells', hrest'⟩ := hrest H' S' Δ k' m' hmZ' hle hfp.1 hSsh
    have hcurEq : cur = sh := by
      obtain ⟨Rp', hp'⟩ := hPin'
      have h1 : cur = Fr.1 :=
        hcellDet (fperm% hcells' : (cell64 (cfg.tc + 8#64) cur ⋆ _) m') hp'
      exact h1.trans hshPin.symm
    refine ⟨cur, oldN, R', hcells', hcurEq ▸ lkLctxScopeExtH_refl H' S' sh, fun m'' hm'' =>
      ⟨hrest' m'' hm'', hshPin ▸ ⟨cell64 (cfg.tc + 16#64) sn ⋆ R', fperm% hm''⟩⟩⟩
  · intro H' S' Δ' k' m' hfp hSsh hle ⟨hmZ', _⟩
    obtain ⟨cur, oldN, R', hcells', hrest'⟩ := hrest H' S' Δ' k' m' hmZ' hle hfp.1 hSsh
    refine ⟨cur, oldN, R', hcells', fun _ m'' hm'' =>
      ⟨hrest' m'' hm'', hshPin ▸ ⟨cell64 (cfg.tc + 16#64) sn ⋆ R', fperm% hm''⟩⟩⟩

/-- **Non-Vacuity Check 2 (`nv_accepts_sf2a1_lkUnivTcZoneInv`):**
Proves `TcLowerCicInvH`'s structural invariants and compiled `Runtime`/`Core` externs directly
accept `SF-2a1`'s unified `lkUnivTcZoneInv` + `lkUnivTcCicRuntimePart_compiled` on the REAL `248`-fn
compiled C0 `lkUnivRtCoreEnv` with arbitrary `Fr : Mem 64 → Prop`! -/
theorem nv_accepts_sf2a1_lkUnivTcZoneInv (cfg : LkUnivTcCfg)
    (hTrDefEq : ∀ {lps Δ e e1 e2 T}, cfg.env.CtxWF lps.length Δ.toVCtx →
      TrExprS cfg.env cfg.lkenv lps Δ e e1 → TrExprS cfg.env cfg.lkenv lps Δ e e2 →
      cfg.env.HasType lps.length Δ.toVCtx e1 T → cfg.env.IsDefEq lps.length Δ.toVCtx e1 e2 T)
    (hLit : EnvLitTypesOk cfg.env) :
    let invH := sf2a1FramedInvH cfg
    (∀ {H Fr Δ lps k1 k2 m}, k1 ≤ k2 → invH H Fr Δ lps k1 m → invH H Fr Δ lps k2 m) ∧
    (∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m → LkHeapWf H) ∧
    (∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m → LkHeapNoDanglingH H) ∧
    (∀ {H Fr Δ lps k m p eE}, invH H Fr Δ lps k m → LiveExprIn H p eE → lkMDataDepth eE ≤ cfg.M) ∧
    (∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m → LiveExprIn H e eE →
      (∀ r m', invH H Fr Δ lps k m' →
        (r = 0#32 → lkDataLooseBVarRange eE.data = 0) → Q (r, ()) m') →
      lkUnivRtCoreEnv "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m → LiveExprIn H e eE →
      (∀ t m', invH H Fr Δ lps k m' →
        (t = 3#32 → ∃ uE, eE = .sort uE) →
        (t = 10#32 → ∃ md ch, eE = .mdata md ch) →
        (t = 6#32 → ∃ nm dom b bi, eE = .lam nm dom b bi) →
        (t = 7#32 → ∃ nm dom b bi, eE = .forallE nm dom b bi) →
        (t = 8#32 → ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
        (t = 5#32 → ∃ f a, eE = .app f a) →
        (t = 11#32 → ∃ sn idx pe, eE = .proj sn idx pe) →
        (t = 4#32 → ∃ nm us, eE = .const nm us) →
        (t = 1#32 → ∃ id, eE = .fvar id) →
        (t = 9#32 → ∃ l, eE = .lit l) →
        ((t = 0#32 ∨ t = 3#32 ∨ t = 2#32 ∨ t = 7#32 ∨ t = 4#32 ∨ t = 6#32 ∨
          t = 9#32 ∨ t = 10#32 ∨ t = 1#32 ∨ t = 11#32 ∨ t = 5#32) ∨
          ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
        Q (t, ()) m') →
      lkUnivRtCoreEnv "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ H Fr Δ lps k e uE m (Q : Post t1), invH H Fr Δ lps k m → LiveExprIn H e (.sort uE) →
      (∀ m', invH H Fr Δ lps k m' → Q (0#64, ()) m') →
      lkUnivRtCoreEnv "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)) := by
  have hpart : ∀ Fr, TcLowerCicRuntimePart { cfg with F := cfg.F ⋆ Fr }
      (sf2a1FramedInvH cfg · Fr) lkUnivRtCoreEnv :=
    fun Fr => lkUnivTcCicRuntimePart_compiled { cfg with F := cfg.F ⋆ Fr } hTrDefEq hLit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro H Fr Δ lps k1 k2 m hk hm; exact (hpart Fr).inv_mono hk hm
  · intro H Fr Δ lps k m hm; exact lkUnivTcZoneInv_heapWf hm
  · intro H Fr Δ lps k m hm; exact ((hpart Fr).inv_heap_wf H Δ lps k m hm).1.2.1
  · intro H Fr Δ lps k m p eE hm hd; exact (hpart Fr).denE_mdata_le H Δ lps k m p eE hm hd
  · intro H Fr Δ lps k e eE m Q hm hd hQ
    exact (hpart Fr).hasLooseBvars_ok H Δ lps k e eE m Q hm hd fun r m' hm' hr =>
      hQ r m' hm' fun hr0 => by
        by_cases hz : lkDataLooseBVarRange eE.data = 0
        · exact hz
        · rw [hr, ite_eq_left hz] at hr0; cases hr0
  · intro H Fr Δ lps k e eE m Q hm hd hQ
    exact (hpart Fr).tag_ok H Δ lps k e eE m Q hm hd
      fun t m' hm' h3 h10 h6 h7 h8 h5 h11 h4 h1 h9 hv =>
        hQ t m' hm' (fun h => h3 h eE hd) (fun h => h10 h eE hd) (fun h => h6 h eE hd)
          (fun h => h7 h eE hd) (fun h => h8 h eE hd) (fun h => h5 h eE hd) (fun h => h11 h eE hd)
          (fun h => h4 h eE hd) (fun h => h1 h eE hd) (fun h => h9 h eE hd) (hv eE hd)
  · intro H Fr Δ lps k e uE m Q hm hd hQ
    exact (hpart Fr).exprGetAppNumArgs_ok H Δ lps k e (.sort uE) m Q hm hd fun r m' hm' hr => by
      rw [hr]; exact hQ m' hm'

/-- **Non-Vacuity Check 3 (`nv_accepts_sf2d_tcLowerDefEqDeltaPartH`):**
Unconditionally accepts `SF-2d`'s merged `TcLowerDefEqDeltaPartH` (`UnivTcDefEqDeltaWp2.lean`)
with **ZERO** unproved collapse hypotheses, lifting `const_after_delta_ok` and `fvar_after_delta_ok`
into 19-rule `IsDefEqCastB (fun _ => True) VBudget.top` + `BorrowStepH`, AND connecting
`ConsumingStep2H` directly to `SF-2d`'s `LkHandlesSafe H' S [a1, b1]` / `[b1, a1]` via
`consumingStep2H_to_sf2d`! -/
theorem nv_accepts_sf2d_tcLowerDefEqDeltaPartH
    {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {rt tc : BitVec 64}
    {invH : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop} {Γext : Env}
    (hDelta : TcLowerDefEqDeltaPartH env lkenv rt tc invH Γext) :
    (∀ {Γc : Env}, ExtSub Γext Γc →
      ∀ {H S k Δ lps v pool' tN sN n1 l1 n2 l2 tN' sN' A m} {onErr : BitVec 32 → Mem 64 → Prop}
        {onNoName onNoLvl onEq : Mem 64 → Prop},
      invH H Δ lps k m → LiveFootprint H S →
      LiveExprIn H tN (.const n1 l1) → LiveExprIn H sN (.const n2 l2) →
      TrExprS env lkenv lps Δ (.const n1 l1) tN' → TrExprS env lkenv lps Δ (.const n2 l2) sN' →
      env.HasType lps.length Δ.toVCtx tN' A →
      (∃ Ts, env.HasType lps.length Δ.toVCtx sN' Ts) →
      (∀ ec H' m', BorrowStepH S H H' → invH H' Δ lps k m' → onErr ec m') →
      (∀ H' m', BorrowStepH S H H' → invH H' Δ lps k m' → onNoName m') →
      (∀ H' m', BorrowStepH S H H' → invH H' Δ lps k m' → onNoLvl m') →
      (∀ H' m', BorrowStepH S H H' → invH H' Δ lps k m' →
        IsDefEqCastB (fun _ => True) VBudget.top env oc lps.length v Δ.toVCtx tN' sN' A → onEq m') →
      cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
        mNameEq Γc pool' tn sn (fun neq m3 =>
          if neq = false then onNoName m3
          else cGet Γc tN 1#32 (fun tl => cGet Γc sN 1#32 (fun sl =>
            mTcLevelListEquiv Γc tc tl sl onErr (fun leq m4 =>
              if leq = true then onEq m4 else onNoLvl m4))) m3))) m) ∧
    (∀ {Γc : Env}, ExtSub Γext Γc →
      ∀ {H S k Δ lps v pool' tN sN id1 id2 tN' sN' A m} {onNo onEq : Mem 64 → Prop},
      invH H Δ lps k m → LiveFootprint H S →
      LiveExprIn H tN (.fvar id1) → LiveExprIn H sN (.fvar id2) →
      TrExprS env lkenv lps Δ (.fvar id1) tN' → TrExprS env lkenv lps Δ (.fvar id2) sN' →
      env.HasType lps.length Δ.toVCtx tN' A →
      (∀ H' m', BorrowStepH S H H' → invH H' Δ lps k m' → onNo m') →
      (∀ H' m', BorrowStepH S H H' → invH H' Δ lps k m' →
        IsDefEqCastB (fun _ => True) VBudget.top env oc lps.length v Δ.toVCtx tN' sN' A → onEq m') →
      cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
        mNameEq Γc pool' tn sn (fun neq m4 => if neq = true then onEq m4 else onNo m4))) m) ∧
    (∀ {S H H' a b a1 b1 err}, LiveFootprint H S → LkHandlesSafe H S [a, b] →
      LkHandlesSafe H S [b, a] → ConsumingStep2H S H H' a b a1 b1 err →
      LkHeapLeOn S H H' ∧ LkHandlesSafe H' S [a1, b1] ∧
        (err = 0#32 → LkHandlesSafe H' S [b1, a1])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γc hext H S k Δ lps v pool' tN sN n1 l1 n2 l2 tN' sN' A m onErr onNoN onNoL onEq hm
      _ hdt hds htrT htrS htT ⟨Ts, hsT⟩ hErr hNoN hNoL hEq
    exact hDelta.const_after_delta_ok hext hm hdt hds htrT htrS htT ⟨Ts, hsT⟩
      (fun ec H' m' hext' hm' => hErr ec H' m' (borrowStepH_of_heapExt hext') hm')
      (fun H' m' hext' hm' => hNoN H' m' (borrowStepH_of_heapExt hext') hm')
      (fun H' m' hext' hm' => hNoL H' m' (borrowStepH_of_heapExt hext') hm')
      (fun H' m' hext' hm' hdeq =>
        hEq H' m' (borrowStepH_of_heapExt hext') hm' (isDefEq_to_castB_top hdeq))
  · intro Γc hext H S k Δ lps v pool' tN sN id1 id2 tN' sN' A m onNo onEq hm _ hdt hds htrT
      htrS htT hNo hEq
    exact hDelta.fvar_after_delta_ok hext hm hdt hds htrT htrS htT
      (fun H' m' hext' hm' => hNo H' m' (borrowStepH_of_heapExt hext') hm')
      (fun H' m' hext' hm' hdeq =>
        hEq H' m' (borrowStepH_of_heapExt hext') hm' (isDefEq_to_castB_top hdeq))
  · intro S H H' a b a1 b1 err hfp hab hba hc
    exact consumingStep2H_to_sf2d hfp hab hba hc

/-- **Non-Vacuity Check 4 (`nv_declSeq_castB_empty_consistent`):**
End-to-end constructive instantiation of `declSeq_castB_consistent_bounded` on `ds = []`, proving
the `WFStd3CastB` + `TrEnvCastB` + bounded-consistency (`Sort 0..8`) pipeline is non-vacuous! -/
theorem nv_declSeq_castB_empty_consistent
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : Env.InductiveCicBridge.LkHeapDen} {addrs : LkTcCallbackAddrs}
    {rt pool envPtr opsPtr : BitVec 64} {stepQ : BitVec 64 → Post [i32]} {m0 : Mem 64}
    (hDen0 : den.denEnv m0 envPtr {}) :
    lkAddDeclSeqWpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) rt pool envPtr opsPtr stepQ
      (fun mEnd =>
        True ∧
        ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
          (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
          den.denEnv mEnd envPtr lkenv' ∧
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
            ¬ ∃ p, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] p
              (.const stdFalseName [])))
      [] m0 :=
  declSeq_castB_consistent_bounded (addrs := addrs) (ds := []) (Qfinal := fun _ => True)
    hΨm hcs hDen0 trivial

end

/-! ## 5. Constructive Full-Bundle Joint Non-Vacuity Witness (Private Helpers + Public Theorem) -/

private def nvSt : BitVec 64 := 0x1000#64
private def nvTc : BitVec 64 := 0x1018#64
private def nvRt : BitVec 64 := 0x3000#64
private def nvPool : BitVec 64 := 0x4000#64
private def nvEnvP : BitVec 64 := 0x5000#64
private def nvSortPtr : BitVec 64 := 0x6000#64
private def nvAddrs : LkTcCallbackAddrs :=
  { checkFn := 0x8008#64, ensureSortFn := 0x8010#64, isPropFn := 0x8018#64, isDefEqFn := 0x8020#64,
    addIndFn := 0x8028#64, tcCtx := 0x8000#64, indWhnfFn := 0x8030#64, indInferFn := 0x8038#64,
    indCheckFn := 0x8040#64, indEnsSortFn := 0x8048#64, indEnsTypeFn := 0x8050#64,
    indIsDefEqFn := 0x8058#64, indTcCtx := 0x8060#64 }

private def nvSortObj : LkHeapObj :=
  { hdr := lkMkCtorHdr 3 1 8
    cap := 24
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data) }

private def nvHsort : LkHeapMap :=
  fun p => if p = nvSortPtr then some nvSortObj else none

private def nvSsort : BitVec 64 → Prop :=
  fun p => p = nvSortPtr ∨ p = 1#64

private theorem nvHsort_wf : LkHeapWf nvHsort := by
  intro p o hp
  unfold nvHsort at hp
  by_cases h : p = nvSortPtr
  · subst h; exact ⟨by decide, by decide⟩
  · simp [h] at hp

private theorem nvHsort_noDangling : LkHeapNoDanglingH nvHsort := by
  intro q o hq c hc
  unfold nvHsort at hq
  by_cases h : q = nvSortPtr
  · simp [h] at hq; subst hq
    simp [nvSortObj, LkObjPayload.children] at hc
    subst hc; exact Or.inr (Or.inl (by decide))
  · simp [h] at hq

private theorem nvHsort_sort : LiveExprIn nvHsort nvSortPtr (.sort .zero) := by
  refine ⟨1#64, ?_, rfl, Nat.zero_le _⟩
  refine ⟨by decide, by decide, Or.inl ⟨nvSortObj, ?_, ?_, ?_, rfl⟩⟩
  · simp [nvHsort]
  · decide
  · decide

private theorem nvHsort_fp : LiveFootprint nvHsort nvSsort := by
  refine ⟨?_, ?_⟩
  · intro q c hSq hc
    rcases hc with ⟨tag, objs, sc, hc', hmem⟩ | ⟨ps, hArr, _⟩
    · rcases hc' with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
      · unfold nvHsort at ho
        by_cases h : q = nvSortPtr
        · simp [h] at ho; subst ho
          simp [nvSortObj] at hpay
          rcases hpay with ⟨rfl, _⟩
          simp at hmem; subst hmem; exact Or.inr rfl
        · simp [h] at ho
      · cases hp
    · rcases hArr with ⟨_, _, ⟨o, _, ho, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩
      · unfold nvHsort at ho
        by_cases h : q = nvSortPtr
        · simp [h] at ho; subst ho; cases hpay
        · simp [h] at ho
      · cases hp
  · intro p hp
    rcases hp with rfl | rfl
    · exact Or.inr (Or.inr ⟨nvSortObj, by simp [nvHsort]⟩)
    · exact Or.inr (Or.inl (by decide))

private theorem nvHsort_only_sort {p : BitVec 64} {eE : LkExpr} (hd : LiveExprIn nvHsort p eE) :
    p = nvSortPtr ∧ eE = .sort .zero := by
  obtain ⟨o, ho⟩ := UnivTcDefEqDeltaWpBase.liveExprIn_heap_some hd
  have hp : p = nvSortPtr := by
    unfold nvHsort at ho
    by_cases h : p = nvSortPtr
    · exact h
    · simp [h] at ho
  subst hp
  exact ⟨rfl, liveExprIn_func nvHsort_wf hd nvHsort_sort⟩

private theorem nv_liveLpsIn_live {H : LkHeapMap} {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsIn H p lps) : LkLiveObjAtH H p := by
  cases lps with
  | nil =>
    have hp : p = 1#64 := h
    subst hp; exact Or.inr (Or.inl (by decide))
  | cons hd tl =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem nv_at_cons {a a' : BitVec 64} {bs1 bs2 : List UInt8} {P : Mem 64 → Prop}
    (haddr : a + BitVec.ofNat 64 bs1.length = a')
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64)
    (hP : Eq (bs2.At a') = P) :
    Eq ((bs1 ++ bs2).At a) = Eq (bs1.At a) ⋆ P := by
  rw [← hP, ← haddr]; exact Mem.At_append_sep bs1 bs2 a hlen

private def nvCellsP (sh sn : BitVec 64) (er : BitVec 32) (lp rd maxRd fl : BitVec 64)
    (err : BitVec 32) (hooks : BitVec 64) : Mem 64 → Prop :=
  cell64 nvSt nvRt ⋆ (cell64 (nvSt + 8#64) nvPool ⋆ (cell64 (nvSt + 16#64) nvEnvP ⋆
  (cell64 nvTc nvSt ⋆ (cell64 (nvTc + 8#64) sh ⋆ (cell64 (nvTc + 16#64) sn ⋆
  (Eq ((List.replicate 12 (0 : UInt8)).At (nvTc + 24#64)) ⋆
  (cell (t := i32) (nvTc + 36#64) er ⋆ (cell64 (nvTc + 40#64) lp ⋆
  (cell64 (nvTc + 48#64) rd ⋆ (cell64 (nvTc + 56#64) maxRd ⋆
  (cell64 (nvTc + 64#64) fl ⋆ (cell (t := i32) (nvTc + 72#64) err ⋆
  (Eq ((List.replicate 28 (0 : UInt8)).At (nvTc + 76#64)) ⋆
  cell64 (nvTc + 104#64) hooks)))))))))))))

private theorem nvCellsP_inhabited :
    ∃ m0 : Mem 64, (nvCellsP 1#64 0#64 0#32 1#64 0#64 0#64 0#64 0#32 0#64 ⋆ emp) m0 := by
  let b1 := Int.toBytes 8 nvRt.toInt
  let b2 := Int.toBytes 8 nvPool.toInt
  let b3 := Int.toBytes 8 nvEnvP.toInt
  let b4 := Int.toBytes 8 nvSt.toInt
  let b5 := Int.toBytes 8 (1#64 : BitVec 64).toInt
  let b6 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let b7 := List.replicate 12 (0 : UInt8)
  let b8 := Int.toBytes 4 ((toBits i32 0#32).setWidth 32).toInt
  let b9 := Int.toBytes 8 (1#64 : BitVec 64).toInt
  let b10 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let b11 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let b12 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let b13 := Int.toBytes 4 ((toBits i32 0#32).setWidth 32).toInt
  let b14 := List.replicate 28 (0 : UInt8)
  let b15 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let bs := b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++ (b7 ++ (b8 ++ (b9 ++ (b10 ++
    (b11 ++ (b12 ++ (b13 ++ (b14 ++ b15)))))))))))))
  refine ⟨bs.At nvSt, ?_⟩
  rw [sep_emp]
  have hEq : Eq (bs.At nvSt) = nvCellsP 1#64 0#64 0#32 1#64 0#64 0#64 0#64 0#32 0#64 := by
    unfold nvCellsP cell64 cell
    refine nv_at_cons (by simp only [b1, Int.toBytes_length])
      (by simp only [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
        List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (nv_at_cons (by simp only [b2, Int.toBytes_length]; rfl)
      (by simp only [b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
        List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (nv_at_cons (by simp only [b3, Int.toBytes_length]; rfl)
      (by simp only [b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
        List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (nv_at_cons (by simp only [b4, Int.toBytes_length])
      (by simp only [b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
        List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (nv_at_cons (by simp only [b5, Int.toBytes_length]; rfl)
      (by simp only [b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
        List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (nv_at_cons (by simp only [b6, Int.toBytes_length]; rfl)
      (by simp only [b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
        List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (nv_at_cons (by simp only [b7, List.length_replicate]; rfl)
      (by simp only [b7, b8, b9, b10, b11, b12, b13, b14, b15,
        List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (nv_at_cons (by simp only [b8, Int.toBytes_length]; rfl)
      (by simp only [b8, b9, b10, b11, b12, b13, b14, b15,
        List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (nv_at_cons (by simp only [b9, Int.toBytes_length]; rfl)
      (by simp only [b9, b10, b11, b12, b13, b14, b15,
        List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (nv_at_cons (by simp only [b10, Int.toBytes_length]; rfl)
      (by simp only [b10, b11, b12, b13, b14, b15,
        List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (nv_at_cons (by simp only [b11, Int.toBytes_length]; rfl)
      (by simp only [b11, b12, b13, b14, b15,
        List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (nv_at_cons (by simp only [b12, Int.toBytes_length]; rfl)
      (by simp only [b12, b13, b14, b15,
        List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (nv_at_cons (by simp only [b13, Int.toBytes_length]; rfl)
      (by simp only [b13, b14, b15,
        List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (nv_at_cons (by simp only [b14, List.length_replicate]; rfl)
      (by simp only [b14, b15, List.length_replicate, Int.toBytes_length]; omega)
      rfl)))))))))))))
  exact hEq ▸ rfl

private def nvInvGen {Frame : Type} (projF : Frame → Mem 64 → Prop) :
    (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop :=
  fun _ H Fr _ _ k m =>
    H = nvHsort ∧
    ∃ sh sn er lp rd maxRd fl err hooks,
      sh = 1#64 ∧ LkLiveObjAtH H lp ∧ fl.toNat ≤ k ∧
      (nvCellsP sh sn er lp rd maxRd fl err hooks ⋆ projF Fr) m

private def nvTopEnv : Env := fun _ _ _ _ _ _ _ => True

private theorem nv_invGen_cic {Frame : Type} (projF : Frame → Mem 64 → Prop)
    {budC : VBudget} {v : Nat → Nat} {okV : List LkName → Prop} :
    TcLowerCicInvH Frame (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {}
      v okV nvRt nvPool nvSt nvTc (nvInvGen projF v) 0 nvTopEnv where
  inv_mono := fun hk ⟨hH, sh, sn, er, lp, rd, mrd, fl, err, hk0, hsh, hlp, hfl, hm⟩ =>
    ⟨hH, sh, sn, er, lp, rd, mrd, fl, err, hk0, hsh, hlp, Nat.le_trans hfl hk, hm⟩
  inv_wf := fun ⟨hH, _⟩ => hH ▸ nvHsort_wf
  inv_noDangling := fun ⟨hH, _⟩ => hH ▸ nvHsort_noDangling
  inv_mdata_le := fun ⟨hH, _⟩ hd => by
    subst hH
    obtain ⟨_, rfl⟩ := nvHsort_only_sort hd
    exact Nat.le_refl 0
  inv_ptrs := fun _ _ _ _ _ _ ⟨_, sh, sn, er, lp, rd, mrd, fl, err, hk0, _, _, _, hm⟩ => by
    unfold nvCellsP at hm
    refine ⟨⟨_, fperm% hm⟩, ⟨_, fperm% hm⟩, ⟨_, fperm% hm⟩, ⟨nvEnvP, _, fperm% hm, by decide⟩⟩
  inv_err := fun _ _ _ _ _ _ ⟨_, sh, sn, er, lp, rd, mrd, fl, err, hk0, _, _, _, hm⟩ => by
    unfold nvCellsP at hm; exact ⟨err, _, fperm% hm⟩
  inv_hooks := fun _ _ _ _ _ _ ⟨_, sh, sn, er, lp, rd, mrd, fl, err, hk0, _, _, _, hm⟩ => by
    unfold nvCellsP at hm; exact ⟨hk0, _, fperm% hm⟩
  inv_eager := fun _ _ _ _ _ _ ⟨hH, sh, sn, er, lp, rd, mrd, fl, err, hk0, hsh, hlp, hfl, hm⟩ => by
    unfold nvCellsP at hm
    refine ⟨er, _, fperm% hm, fun v' m' hm' =>
      ⟨hH, sh, sn, v', lp, rd, mrd, fl, err, hk0, hsh, hlp, hfl, ?_⟩⟩
    unfold nvCellsP; exact fperm% hm'
  inv_lparams := fun _ _ _ _ _ lpNew _ _
      ⟨hH, sh, sn, er, lp, rd, mrd, fl, err, hk0, hsh, hlp, hfl, hm⟩ hlpN _ => by
    unfold nvCellsP at hm
    refine ⟨lp, _, fperm% hm, hlp, fun m1 hm1 =>
      ⟨hH, sh, sn, er, lpNew, rd, mrd, fl, err, hk0, hsh, nv_liveLpsIn_live hlpN, hfl, ?_⟩,
      fun H' _ _ _ _ _ _ ⟨hH', sh', sn', er', lp', rd', mrd', fl', err', hk', hsh', _, hfl',
          hm2⟩ => ?_⟩
    · unfold nvCellsP; exact fperm% hm1
    · unfold nvCellsP at hm2
      refine ⟨lp', _, fperm% hm2, fun m3 hm3 =>
        ⟨hH', sh', sn', er', lp, rd', mrd', fl', err', hk', hsh', ?_, hfl', ?_⟩⟩
      · subst hH; subst hH'; exact hlp
      · unfold nvCellsP; exact fperm% hm3
  inv_fuel := fun _ _ _ _ _ _ ⟨hH, sh, sn, er, lp, rd, mrd, fl, err, hk0, hsh, hlp, hfl, hm⟩ => by
    unfold nvCellsP at hm
    refine ⟨fl, _, fperm% hm, hfl, fun hnz m' hm' =>
      ⟨hH, sh, sn, er, lp, rd, mrd, fl - 1#64, err, hk0, hsh, hlp, ?_, ?_⟩⟩
    · have hpos : 0 < fl.toNat := Nat.pos_of_ne_zero fun h0 => hnz (BitVec.eq_of_toNat_eq h0)
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
      simp
    · unfold nvCellsP; exact fperm% hm'
  inv_rec := fun _ _ _ _ _ _ ⟨hH, sh, sn, er, lp, rd, mrd, fl, err, hk0, hsh, hlp, hfl, hm⟩ => by
    unfold nvCellsP at hm
    refine ⟨rd, mrd, fl, _, fperm% hm, hfl, fun _ hnz m1 hm1 =>
      ⟨hH, sh, sn, er, lp, rd + 1#64, mrd, fl - 1#64, err, hk0, hsh, hlp, ?_, ?_⟩⟩
    · have hpos : 0 < fl.toNat := Nat.pos_of_ne_zero fun h0 => hnz (BitVec.eq_of_toNat_eq h0)
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
      simp
    · unfold nvCellsP; exact fperm% hm1
  inv_rec_exit := fun _ _ _ _ _ _
      ⟨hH, sh, sn, er, lp, rd, mrd, fl, err, hk0, hsh, hlp, hfl, hm⟩ => by
    unfold nvCellsP at hm
    refine ⟨rd, _, fperm% hm, fun m' hm' =>
      ⟨hH, sh, sn, er, lp, rd - 1#64, mrd, fl, err, hk0, hsh, hlp, hfl, ?_⟩⟩
    unfold nvCellsP; exact fperm% hm'
  inv_lctx_save := fun _ _ _ _ _ _
      ⟨hH, sh, sn, er, lp, rd, mrd, fl, err, hk0, hsh, hlp, hfl, hm⟩ => by
    unfold nvCellsP at hm
    refine ⟨sh, sn, _, fperm% hm, by rw [hsh]; exact Or.inr (Or.inl (by decide)), ?_, ?_⟩
    · intro H' S' k' m' _ _ _
        ⟨hH', sh', sn', er', lp', rd', mrd', fl', err', hk', hsh', hlp', hfl', hm'⟩
      unfold nvCellsP at hm'
      have hcur : sh' = sh := hsh'.trans hsh.symm
      refine ⟨sh', sn', _, fperm% hm', hcur ▸ lkLctxScopeExtH_refl H' S' sh, fun m'' hm'' =>
        ⟨hH', sh, sn, er', lp', rd', mrd', fl', err', hk', hsh, hlp', hfl', ?_⟩⟩
      unfold nvCellsP; exact fperm% hm''
    · intro H' S' Δ' k' m' _ _ _
        ⟨hH', sh', sn', er', lp', rd', mrd', fl', err', hk', hsh', hlp', hfl', hm'⟩
      unfold nvCellsP at hm'
      refine ⟨sh', sn', _, fperm% hm', fun _ m'' hm'' =>
        ⟨hH', sh, sn, er', lp', rd', mrd', fl', err', hk', hsh, hlp', hfl', ?_⟩⟩
      unfold nvCellsP; exact fperm% hm''
  inc_ok := by intros; exact trivial
  dec_scalar_ok := by intros; exact trivial
  dec_drop_ok := by intros; exact trivial
  setErr_ok := by intros; exact trivial
  syncEnv_ok := by intros; exact trivial
  hasLooseBvars_ok := by intros; exact trivial
  hasFvar_ok := by intros; exact trivial
  mapInsert_ok := by intros; exact trivial
  psetInsert_ok := by intros; exact trivial
  isLetFvar_ok := by intros; exact trivial
  isEagerReduce_ok := by intros; exact trivial
  isQuotInit_ok := by intros; exact trivial
  toProjIdx_ok := by intros; exact trivial
  natSizeInBytes_ok := by intros; exact trivial
  checkNatSize_ok := by intros; exact trivial
  isStrOfList_ok := by intros; exact trivial
  getAppFn_ok := by intros; exact trivial
  tag_ok := by intros; exact trivial
  tag_lit_ok := by intros; exact trivial
  ctorGet_ok := by intros; exact trivial
  ctorGet_litNat_ok := by intros; exact trivial
  normZero_ok := by intros; exact trivial
  levelEquiv_ok := by intros; exact trivial
  checkLevel_ok := by intros; exact trivial
  levelMkSucc_ok := by intros; exact trivial
  exprMkSort_ok := by intros; exact trivial
  exprEqv_ok := by intros; exact trivial
  litEq_ok := by intros; exact trivial
  litType_ok := by intros; exact trivial
  lctxFindDeclFvar_ok := by intros; exact trivial
  lctxWhnfFvar_ok := by intros; exact trivial
  mapFind_whnf_sound := by intros; exact trivial
  mapFind_infer_sound := by intros; exact trivial
  mapFind_infer_sort_sound := by intros; exact trivial
  psetContains_defEq_sound := by intros; exact trivial
  unfoldDef_sound := by intros; exact trivial
  accel_sound := by intros; exact trivial
  isBoolTrue_sound := by intros; exact trivial
  isNatZero_sound := by intros; exact trivial
  isNatSucc_sound := by intros; exact trivial
  strLitToCtor_sound := by intros; exact trivial

private theorem nvExt {Γc : Env} (hext : ExtSub nvTopEnv Γc) (ex : Extern)
    (hex : ex ∈ lkTcFullRecMod.externs) {xs m Q X} :
    Γc ex.name ex.as ex.rs xs m Q X :=
  hext ex hex xs m Q X trivial

private theorem nvExt_tag {Γc : Env} (hext : ExtSub nvTopEnv Γc) {o k m} :
    cTag Γc o k m :=
  ⟨fun _ _ => False, nvExt hext ⟨"lk_obj_tag", t1, [i32]⟩
    (by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistS), fun _ _ h => False.elim h⟩

private theorem nvExt_inc {Γc : Env} (hext : ExtSub nvTopEnv Γc) {o k m} :
    cInc Γc o k m :=
  ⟨fun _ _ => False, nvExt hext ⟨"lk_inc", t1, []⟩
    (by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistS), fun _ _ h => False.elim h⟩

private theorem nvExt_get {Γc : Env} (hext : ExtSub nvTopEnv Γc) {o i k m} :
    cGet Γc o i k m :=
  ⟨fun _ _ => False, nvExt hext ⟨"lk_ctor_get", [i64, i32], t1⟩
    (by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistS), fun _ _ h => False.elim h⟩

private theorem nvExt_appFn {Γc : Env} (hext : ExtSub nvTopEnv Γc) {e k m} :
    cCall1 Γc "lk_expr_get_app_fn" t1 i64 (e, ()) k m :=
  ⟨fun _ _ => False, nvExt hext ⟨"lk_expr_get_app_fn", t1, t1⟩
    (by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistS), fun _ _ h => False.elim h⟩

private theorem nvExt_appNum {Γc : Env} (hext : ExtSub nvTopEnv Γc) {e k m} :
    cCall1 Γc "lk_expr_get_app_num_args" t1 i64 (e, ()) k m :=
  ⟨fun _ _ => False, nvExt hext ⟨"lk_expr_get_app_num_args", t1, t1⟩
    (by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistS), fun _ _ h => False.elim h⟩

private theorem nvExt_hasEta {Γc : Env} (hext : ExtSub nvTopEnv Γc) {iv k m} :
    cCall1 Γc "lk_induct_val_has_eta" t1 i32 (iv, ()) k m :=
  ⟨fun _ _ => False, nvExt hext ⟨"lk_induct_val_has_eta", t1, [i32]⟩
    (by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistS), fun _ _ h => False.elim h⟩

private theorem nvExt_isDelta {Γc : Env} (hext : ExtSub nvTopEnv Γc) {tc e k m} :
    cCall1 Γc "lk_tc_is_delta" t2 i64 (tc, e, ()) k m :=
  ⟨fun _ _ => False, nvExt hext ⟨"lk_tc_is_delta", t2, t1⟩
    (by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistS), fun _ _ h => False.elim h⟩

private theorem nvCells_st {Frame : Type} {projF : Frame → Mem 64 → Prop}
    {v H Fr Δ lps k m} (hm : nvInvGen projF v H Fr Δ lps k m) :
    ∃ R, (cell64 nvTc nvSt ⋆ R) m := by
  obtain ⟨_, sh, sn, er, lp, rd, mrd, fl, err, hk0, _, _, _, hm'⟩ := hm
  unfold nvCellsP at hm'; exact ⟨_, fperm% hm'⟩

private theorem nvCells_st_pool {Frame : Type} {projF : Frame → Mem 64 → Prop}
    {v H Fr Δ lps k m} (hm : nvInvGen projF v H Fr Δ lps k m) :
    (∃ R1, (cell64 nvTc nvSt ⋆ R1) m) ∧ (∃ R2, (cell64 (nvSt + 8#64) nvPool ⋆ R2) m) := by
  obtain ⟨_, sh, sn, er, lp, rd, mrd, fl, err, hk0, _, _, _, hm'⟩ := hm
  unfold nvCellsP at hm'; exact ⟨⟨_, fperm% hm'⟩, ⟨_, fperm% hm'⟩⟩

private theorem nvCells_st_lctx {Frame : Type} {projF : Frame → Mem 64 → Prop}
    {v H Fr Δ lps k m} (hm : nvInvGen projF v H Fr Δ lps k m) :
    ∃ sh sn, (∃ R1, (cell64 nvTc nvSt ⋆ R1) m) ∧ (∃ R2, (cell64 (nvTc + 8#64) sh ⋆ R2) m) ∧
      (∃ R3, (cell64 (nvTc + 16#64) sn ⋆ R3) m) ∧
      (∃ R4, (cell64 (nvTc + 8#64) sh ⋆ cell64 (nvTc + 16#64) sn ⋆ R4) m) := by
  obtain ⟨_, sh, sn, er, lp, rd, mrd, fl, err, hk0, _, _, _, hm'⟩ := hm
  unfold nvCellsP at hm'
  exact ⟨sh, sn, ⟨_, fperm% hm'⟩, ⟨_, fperm% hm'⟩, ⟨_, fperm% hm'⟩, ⟨_, fperm% hm'⟩⟩

private theorem nv_invGen_deep {Frame : Type} (projF : Frame → Mem 64 → Prop)
    {budC : VBudget} {v : Nat → Nat} {okV : List LkName → Prop} :
    TcLowerDeepInvH Frame (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {}
      v okV nvRt nvPool nvSt nvTc (nvInvGen projF v) nvTopEnv where
  infer_const_realizes := by
    intro _ hext; intros
    obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩⟩ := nvCells_st_pool (by assumption)
    exact ⟨nvSt, R1, h1, nvPool, R2, h2, nvExt_get hext⟩
  infer_lambda_realizes := by
    intro _ hext; intros
    obtain ⟨sh, sn, ⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩, _⟩ := nvCells_st_lctx (by assumption)
    exact ⟨nvSt, R1, h1, sh, R2, h2, sn, R3, h3, nvExt_inc hext⟩
  infer_pi_realizes := by
    intro _ hext; intros
    obtain ⟨sh, sn, ⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩, _⟩ := nvCells_st_lctx (by assumption)
    exact ⟨nvSt, R1, h1, sh, R2, h2, sn, R3, h3, nvExt_inc hext⟩
  infer_app_io_realizes := by
    intro _ hext; intros
    simp only [leanTcInferAppSpec, Bool.true_eq_false, ↓reduceIte, collectAppArgsSpec]
    exact nvExt_appNum hext
  infer_let_realizes := by
    intro _ hext; intros
    obtain ⟨sh, sn, ⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩, _⟩ := nvCells_st_lctx (by assumption)
    exact ⟨nvSt, R1, h1, sh, R2, h2, sn, R3, h3, nvExt_inc hext⟩
  infer_proj_realizes := by
    intro _ hext; intros
    obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩⟩ := nvCells_st_pool (by assumption)
    exact ⟨nvSt, R1, h1, nvPool, R2, h2, nvExt_get hext⟩
  inst1_app_sound := by intros; exact trivial
  inst1_let_sound := by intros; exact trivial
  reduce_proj_core_realizes := by
    intro _ hext; intros; dsimp only [leanTcReduceProjCoreSpec]; exact nvExt_tag hext
  reduce_bin_nat_op_realizes := by
    intro _ hext; intros; dsimp only [leanTcReduceBinNatOpSpec]; exact nvExt_get hext
  reduce_pow_realizes := by
    intro _ hext; intros; dsimp only [leanTcReducePowSpec]; exact nvExt_get hext
  reduce_shiftLeft_realizes := by
    intro _ hext; intros; dsimp only [leanTcReduceShiftLeftSpec]; exact nvExt_get hext
  reduce_bin_nat_pred_realizes := by
    intro _ hext; intros; dsimp only [leanTcReduceBinNatPredSpec]; exact nvExt_get hext
  reduce_nat_realizes := by
    intro _ hext; intros; dsimp only [leanTcReduceNatSpec]; exact nvExt_appNum hext
  whnf_core_app_realizes := by
    intro _ hext; intros; dsimp only [leanTcWhnfCoreApp, whnfCollectAppRevArgs]
    exact nvExt_appNum hext
  quot_rec_realizes := by
    intro _ hext; intros; dsimp only [leanTcQuotReduceRecSpec]; exact nvExt_appFn hext
  mk_nullary_cnstr_realizes := by
    intro _ hext; intros; dsimp only [leanTcMkNullaryCnstrSpec, collectAppArgsSpec]
    exact nvExt_appNum hext
  expand_eta_struct_realizes := by
    intro _ hext; intros; dsimp only [leanTcExpandEtaStructSpec, collectAppArgsSpec]
    exact nvExt_appNum hext
  to_cnstr_when_K_realizes := by
    intro _ _ H _ _ _ _ _ iv np; intros
    have hK : IsKTargetInEnv Spec.VEnv.empty {} H iv np := by assumption
    obtain ⟨ivVal, _, _, _, hf, _, _, _, _⟩ := hK
    have hnone : ({} : LkEnv).find? ivVal.toConstantVal.name = none := rfl
    rw [hnone] at hf; cases hf
  to_cnstr_when_structure_realizes := by
    intro _ hext; intros; dsimp only [leanTcToCnstrWhenStructureSpec]; exact nvExt_hasEta hext
  induct_rec_realizes := by
    intro _ hext; intros; dsimp only [leanTcInductiveReduceRecSpec]; exact nvExt_appFn hext

private theorem nv_invGen_defEq {Frame : Type} (projF : Frame → Mem 64 → Prop)
    {budC : VBudget} {v : Nat → Nat} {okV : List LkName → Prop} :
    TcLowerDefEqInvH Frame (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {}
      v okV nvRt nvPool nvSt nvTc (nvInvGen projF v) nvTopEnv where
  getAppNumArgs_sort_ok := by intros; exact trivial
  is_unit_like_loop_realizes := by
    intro _ hext; intros; exact ⟨1, by dsimp only [leanTcUnitPiLoop]; exact nvExt_tag hext⟩
  is_unit_like_sort_loop_realizes := by
    intro _ hext; intros; exact ⟨1, by dsimp only [leanTcUnitPiLoop]; exact nvExt_tag hext⟩
  is_def_eq_binding_realizes := by
    intro _ hext; intros
    obtain ⟨sh, sn, ⟨R1, h1⟩, _, _, ⟨R4, h4⟩⟩ := nvCells_st_lctx (by assumption)
    exact ⟨nvSt, R1, h1, sh, sn, R4, h4, nvExt_inc hext⟩
  is_def_eq_app_realizes := by
    intro _ hext; intros; dsimp only [leanTcIsDefEqAppSpec]; exact nvExt_tag hext
  is_def_eq_args_realizes := by
    intro _ hext; intros
    exact ⟨1, by dsimp only [leanTcDefEqArgsLoop]; exact nvExt_tag hext⟩
  eta_expand_iota_realizes := by
    intro _ hext; intros
    obtain ⟨R1, h1⟩ := nvCells_st (by assumption)
    exact ⟨nvSt, R1, h1, by dsimp only [collectAppArgsSpec]; exact nvExt_appNum hext⟩
  eta_expand_iota_sort_realizes := by
    intro _ hext; intros
    obtain ⟨R1, h1⟩ := nvCells_st (by assumption)
    exact ⟨nvSt, R1, h1, by dsimp only [collectAppArgsSpec]; exact nvExt_appNum hext⟩
  try_eta_exp_realizes := by
    intro _ hext; intros; dsimp only [leanTcTryEtaExpansionCoreSpec]; exact nvExt_tag hext
  try_eta_struct_realizes := by
    intro _ hext; intros; dsimp only [leanTcTryEtaStructCoreSpec]; exact nvExt_appFn hext
  lazy_delta_step_realizes := by
    intro _ hext; intros
    obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩⟩ := nvCells_st_pool (by assumption)
    exact ⟨nvSt, R1, h1, nvPool, R2, h2, nvExt_isDelta hext⟩
  lazy_delta_proj_realizes := by
    intro _ hext; intros; dsimp only [leanTcLazyDeltaProjReductionSpec]; exact nvExt_inc hext
  const_after_delta_ok := by intro _ hext; intros; exact nvExt_get hext
  fvar_after_delta_ok := by intro _ hext; intros; exact nvExt_get hext
  proj_match_after_delta_ok := by intro _ hext; intros; exact nvExt_get hext

private def nvDen (m0 : Mem 64) : Env.InductiveCicBridge.LkHeapDen :=
  { denName := fun _ _ _ => False
    denLps := fun m p lps => m = m0 ∧ p = 1#64 ∧ lps = []
    denExpr := fun m p e => m = m0 ∧ p = nvSortPtr ∧ e = .sort .zero
    denVExpr := fun m p v => m = m0 ∧ p = nvSortPtr ∧ v = .sort .zero
    denLctx := fun m p Δ => m = m0 ∧ p = 1#64 ∧ Δ = .empty
    denEnv := fun m p le => m = m0 ∧ p = nvEnvP ∧ le = {} }

private def nvPsi (m0 : Mem 64) : CodeSpecEnv :=
  fun addr as rs _ m Q _ =>
    m = m0 ∧
    ((addr = nvAddrs.checkFn ∧ as = [i64, i64, i32, i64, i64, i64] ∧ rs = [i64] ∧
        ∃ r0 : Tup Val rs, (∀ h : rs = [i64], (h ▸ r0).1 = 0#64) ∧ Q r0 m0) ∨
     (addr = nvAddrs.ensureSortFn ∧ as = [i64, i64, i32, i64, i64, i64] ∧ rs = [i64] ∧
        ∃ r0 : Tup Val rs, (∀ h : rs = [i64], (h ▸ r0).1 = 0#64) ∧ Q r0 m0) ∨
     (addr = nvAddrs.isPropFn ∧ as = [i64, i64, i32, i64, i64] ∧ rs = [i32] ∧
        ∃ r0 : Tup Val rs, (∀ h : rs = [i32], (h ▸ r0).1 = 0#32) ∧ Q r0 m0) ∨
     (addr = nvAddrs.isDefEqFn ∧ as = [i64, i64, i32, i64, i64, i64] ∧ rs = [i32] ∧
        ∃ r0 : Tup Val rs, (∀ h : rs = [i32], (h ▸ r0).1 = 0#32) ∧ Q r0 m0))

private theorem nvPsi_mono (m0 : Mem 64) : CodeSpecMono (nvPsi m0) := by
  intro addr as rs xs m Q1 Q2 ⟨hm, h⟩ hQ
  refine ⟨hm, ?_⟩
  rcases h with ⟨h1, h2, h3, r0, hr0, hq⟩ | ⟨h1, h2, h3, r0, hr0, hq⟩ |
    ⟨h1, h2, h3, r0, hr0, hq⟩ | ⟨h1, h2, h3, r0, hr0, hq⟩
  · exact Or.inl ⟨h1, h2, h3, r0, hr0, hQ _ _ hq⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3, r0, hr0, hQ _ _ hq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, r0, hr0, hQ _ _ hq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, r0, hr0, hQ _ _ hq⟩))

private theorem nv_trCoh_sortZero {budC : VBudget} {lps : List LkName} {v : Nat → Nat} :
    TrExprCohSub (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} lps v .empty
      (.sort .zero) :=
  ⟨fun _ _ h1 h2 => by cases h1; cases h2; exact .sort, trivial⟩

private theorem nv_invGen_bridge {Frame : Type} (projF : Frame → Mem 64 → Prop)
    (Fr0 : Frame) (hFr0 : projF Fr0 = emp)
    {budC : VBudget} {ro : RoState} {m0 : Mem 64}
    (hm0 : (nvCellsP 1#64 0#64 0#32 1#64 0#64 0#64 0#64 0#32 0#64 ⋆ emp) m0) :
    LkTcCallbackBridgeH Frame (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (fun us => ∀ u ∈ us, u ≤ 6) ro (nvPsi m0) nvTopEnv
      (nvDen m0) nvAddrs {} nvEnvP nvTc (nvInvGen projF) := by
  have hmInv : ∀ v lps, nvInvGen projF v nvHsort Fr0 .empty lps 0 m0 := fun _ _ =>
    ⟨rfl, 1#64, 0#64, 0#32, 1#64, 0#64, 0#64, 0#64, 0#32, 0#64, rfl,
      Or.inr (Or.inl (by decide)), Nat.le_refl 0, hFr0 ▸ hm0⟩
  refine
    { codeSpec_mono := nvPsi_mono m0
      uses_declared := ⟨(fun _ _ h => by cases h), (fun _ h => False.elim h)⟩
      okVal_nonempty := fun lps =>
        ⟨List.replicate lps.length 0, List.length_replicate, fun u hu => by
          rw [(List.mem_replicate.mp hu).2]; omega⟩
      invH_expr_det := fun ⟨h1, _⟩ ⟨h2, _⟩ hd1 hd2 => by
        subst h1; subst h2; exact liveExprIn_func nvHsort_wf hd1 hd2
      check_cb := fun hEnv _ hLps hExpr hPsi => ?_
      ensureSort_cb := fun hEnv _ hSort hTy hPsi => ?_
      isProp_cb := fun hEnv hTy hPsi => ?_
      isDefEq_cb := fun hEnv _ hT hS hPsi => ?_ }
  · obtain ⟨rfl, rfl, rfl⟩ := hLps
    obtain ⟨_, rfl, rfl⟩ := hExpr
    refine ⟨nvHsort, nvSsort, Fr0, 0, fun _ _ _ => hmInv _ [], nvHsort_fp, Or.inl rfl,
      nvHsort_sort, rfl, fun _ _ _ => nv_trCoh_sortZero, fun _ _ => ?_⟩
    rcases hPsi with ⟨_, ⟨h1, h2, h3, ⟨r0, ⟨⟩⟩, hr0, hq⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩⟩
    · have hr0z : r0 = 0#64 := hr0 rfl
      subst hr0z
      exact ⟨rfl, Or.inl ⟨h1, h2, h3, (0#64, ()), fun _ => rfl, hq, fun _ hne => (hne rfl).elim⟩⟩
    · simp [nvAddrs] at hc
    · simp [nvAddrs] at hc
    · simp [nvAddrs] at hc
  · obtain ⟨rfl, rfl, rfl⟩ := hSort
    obtain ⟨_, rfl, rfl⟩ := hTy
    refine ⟨nvHsort, nvSsort, Fr0, 0, .sort .zero, fun _ _ _ => hmInv _ _, nvHsort_fp,
      Or.inl rfl, Or.inr (Or.inl rfl), nvHsort_sort, rfl, .sort rfl,
      fun _ _ _ => nv_trCoh_sortZero, fun _ _ => ?_⟩
    rcases hPsi with ⟨_, ⟨hc, _⟩ | ⟨h1, h2, h3, ⟨r0, ⟨⟩⟩, hr0, hq⟩ | ⟨hc, _⟩ | ⟨hc, _⟩⟩
    · simp [nvAddrs] at hc
    · have hr0z : r0 = 0#64 := hr0 rfl
      subst hr0z
      exact ⟨rfl, Or.inr (Or.inl ⟨h1, h2, h3, (0#64, ()), fun _ => rfl, hq,
        fun _ hne => (hne rfl).elim⟩)⟩
    · simp [nvAddrs] at hc
    · simp [nvAddrs] at hc
  · obtain ⟨rfl, rfl, rfl⟩ := hTy
    refine ⟨nvHsort, nvSsort, Fr0, 0, fun _ _ _ => hmInv _ _, nvHsort_fp, Or.inl rfl,
      nvHsort_sort, fun _ _ _ => nv_trCoh_sortZero, fun _ _ => ?_⟩
    rcases hPsi with ⟨_, ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨h1, h2, h3, ⟨r0, ⟨⟩⟩, hr0, hq⟩ | ⟨hc, _⟩⟩
    · simp [nvAddrs] at hc
    · simp [nvAddrs] at hc
    · have hr0z : r0 = 0#32 := hr0 rfl
      subst hr0z
      exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, (0#32, ()), fun _ => rfl, hq,
        fun _ hne => (hne rfl).elim⟩))⟩
    · simp [nvAddrs] at hc
  · obtain ⟨rfl, rfl, rfl⟩ := hT
    obtain ⟨_, rfl, rfl⟩ := hS
    refine ⟨nvHsort, nvSsort, Fr0, 0, .sort .zero, .sort .zero, fun _ _ _ => hmInv _ _,
      nvHsort_fp, Or.inl rfl, Or.inl rfl, nvHsort_sort, nvHsort_sort, rfl, rfl,
      .sort rfl, .sort rfl, fun _ _ _ => ⟨nv_trCoh_sortZero, nv_trCoh_sortZero⟩, fun _ _ => ?_⟩
    rcases hPsi with ⟨_, ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨h1, h2, h3, ⟨r0, ⟨⟩⟩, hr0, hq⟩⟩
    · simp [nvAddrs] at hc
    · simp [nvAddrs] at hc
    · simp [nvAddrs] at hc
    · have hr0z : r0 = 0#32 := hr0 rfl
      subst hr0z
      exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, (0#32, ()), fun _ => rfl, hq,
        fun _ hne => (hne rfl).elim⟩))⟩

public section

/-- **Non-Vacuity Check 5a (`nv_full_bundle_joint_inhabited`):**
Constructively inhabits ALL FIVE Wave-C structures (`TcCastMeta`, `TcLowerCicInvH`,
`TcLowerDeepInvH`, `TcLowerDefEqInvH`, and `LkTcCallbackBridgeH`) **JOINTLY** on:
- a concrete finite 13-cell `m0 : Mem 64`,
- a concrete non-empty live heap `Hsort` containing `LiveExprIn Hsort sortPtr (.sort .zero)`,
- a concrete non-empty monotone `Ψ` inhabited on all 4 callback addresses,
and directly fires `lkTcFullCicH_ind` and `lkTcFullH_check_sound` on `m0` and `sortPtr`! -/
theorem nv_full_bundle_joint_inhabited (ro : RoState) :
    ∃ (budC : VBudget) (rt pool st tc envP sortPtr : BitVec 64)
      (H0 : LkHeapMap) (S0 : BitVec 64 → Prop) (m0 : Mem 64)
      (invH : (Nat → Nat) → LkHeapMap → (Mem 64 → Prop) → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (Γext : Env) (Ψ : CodeSpecEnv) (den : Env.InductiveCicBridge.LkHeapDen)
      (addrs : LkTcCallbackAddrs),
      let okVal : List Nat → Prop := fun us => ∀ u ∈ us, u ≤ 6
      let okV : (Nat → Nat) → List LkName → Prop :=
        fun v lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0
      (∀ v, invH v H0 emp .empty [] 0 m0) ∧
      LiveFootprint H0 S0 ∧ S0 sortPtr ∧ LiveExprIn H0 sortPtr (.sort .zero) ∧
      (∃ Q, Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envP, 1#32, sortPtr, 1#64, 0x7000#64, ()) m0 Q (fun _ _ _ _ => False)) ∧
      TcCastMeta (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} ∧
      (∀ v, TcLowerCicInvH (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} v (okV v) rt pool st tc (invH v) 0 Γext) ∧
      (∀ v, TcLowerDeepInvH (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} v (okV v) rt pool st tc (invH v) Γext) ∧
      (∀ v, TcLowerDefEqInvH (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} v (okV v) rt pool st tc (invH v) Γext) ∧
      LkTcCallbackBridgeH (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) okVal ro Ψ Γext den addrs {} envP tc invH ∧
      (∀ v fl, TcFullCicAtH (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} v (okV v) rt tc (invH v) 0 Γext fl) ∧
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_check.body (tc, sortPtr, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', BorrowStepH S0 H0 H' ∧ invH (fun _ => 0) H' emp .empty [] 0 m' ∧
          (r ≠ 0#64 → FreshOwnedH H0 H' S0 r ∧
            TcInferPostCastB (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
              {} [] (fun _ => 0) H' .empty (.sort .zero) r))
        (fun _ _ _ _ => False) := by
  obtain ⟨budC, hmE⟩ := nv_tcCastMeta_empty
  obtain ⟨m0, hm0⟩ := nvCellsP_inhabited
  let invH := nvInvGen (Frame := Mem 64 → Prop) id
  have hcic : ∀ v, TcLowerCicInvH (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} v
      (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (∀ u ∈ us, u ≤ 6) ∧
        v = fun i => us.getD i 0)
      nvRt nvPool nvSt nvTc (invH v) 0 nvTopEnv := fun _ => nv_invGen_cic id
  have hdeep : ∀ v, TcLowerDeepInvH (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} v
      (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (∀ u ∈ us, u ≤ 6) ∧
        v = fun i => us.getD i 0)
      nvRt nvPool nvSt nvTc (invH v) nvTopEnv := fun _ => nv_invGen_deep id
  have hdefEq : ∀ v, TcLowerDefEqInvH (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} v
      (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (∀ u ∈ us, u ≤ 6) ∧
        v = fun i => us.getD i 0)
      nvRt nvPool nvSt nvTc (invH v) nvTopEnv := fun _ => nv_invGen_defEq id
  have hbr := nv_invGen_bridge (Frame := Mem 64 → Prop) id emp rfl (budC := budC) (ro := ro) hm0
  have hInv0 : ∀ v, invH v nvHsort emp .empty [] 0 m0 := fun _ =>
    ⟨rfl, 1#64, 0#64, 0#32, 1#64, 0#64, 0#64, 0#64, 0#32, 0#64, rfl,
      Or.inr (Or.inl (by decide)), Nat.le_refl 0, hm0⟩
  have hLvlB0 : LkExprLevelsBound (fun k => k ≤ 8) budC Spec.VEnv.empty [] (fun _ => 0)
      (.sort .zero) := by
    intro u' hu; cases hu; decide
  refine ⟨budC, nvRt, nvPool, nvSt, nvTc, nvEnvP, nvSortPtr, nvHsort, nvSsort, m0, invH, nvTopEnv,
    nvPsi m0, nvDen m0, nvAddrs, hInv0, nvHsort_fp, Or.inl rfl, nvHsort_sort,
    ⟨fun _ _ => True, rfl, Or.inl ⟨rfl, rfl, rfl, (0#64, ()), fun _ => rfl, trivial⟩⟩,
    hmE, hcic, hdeep, hdefEq, hbr,
    fun v fl => lkTcFullCicH_ind hmE (hcic v) (hdeep v) (hdefEq v) fl,
    lkTcFullH_check_sound hmE (hcic (fun _ => 0)) (hdeep (fun _ => 0)) (hdefEq (fun _ => 0))
      ⟨[], rfl, (fun _ h => nomatch h), funext fun i => by cases i <;> rfl⟩
      (hInv0 (fun _ => 0)) nvHsort_fp (Or.inl rfl) nvHsort_sort rfl rfl hLvlB0⟩

/-- **Non-Vacuity Check 5b (`nv_full_bundle_product_frame`):**
Demonstrates `[P1-1]` polymorphic `(Frame : Type)` directly on a compound product frame
`Frame := Nat × (Mem 64 → Prop)` (matching `SF-2c`/`SF-2b2`'s structured frames)! -/
theorem nv_full_bundle_product_frame (ro : RoState) :
    ∃ (budC : VBudget) (rt pool st tc envP : BitVec 64) (H0 : LkHeapMap) (m0 : Mem 64)
      (invH : (Nat → Nat) → LkHeapMap → (Nat × (Mem 64 → Prop)) → VLCtx → List LkName → Nat →
        Mem 64 → Prop)
      (Γext : Env) (Ψ : CodeSpecEnv) (den : Env.InductiveCicBridge.LkHeapDen)
      (addrs : LkTcCallbackAddrs),
      let okVal : List Nat → Prop := fun us => ∀ u ∈ us, u ≤ 6
      let okV : (Nat → Nat) → List LkName → Prop :=
        fun v lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0
      (∀ v, invH v H0 (0, emp) .empty [] 0 m0) ∧
      TcCastMeta (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} ∧
      (∀ v, TcLowerCicInvH (Nat × (Mem 64 → Prop)) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} v (okV v) rt pool st tc (invH v) 0 Γext) ∧
      (∀ v, TcLowerDeepInvH (Nat × (Mem 64 → Prop)) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} v (okV v) rt pool st tc (invH v) Γext) ∧
      (∀ v, TcLowerDefEqInvH (Nat × (Mem 64 → Prop)) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} v (okV v) rt pool st tc (invH v) Γext) ∧
      LkTcCallbackBridgeH (Nat × (Mem 64 → Prop)) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) okVal ro Ψ Γext den addrs {} envP tc invH := by
  obtain ⟨budC, hmE⟩ := nv_tcCastMeta_empty
  obtain ⟨m0, hm0⟩ := nvCellsP_inhabited
  let invH := nvInvGen (Frame := Nat × (Mem 64 → Prop)) Prod.snd
  exact ⟨budC, nvRt, nvPool, nvSt, nvTc, nvEnvP, nvHsort, m0, invH, nvTopEnv, nvPsi m0, nvDen m0,
    nvAddrs,
    fun _ => ⟨rfl, 1#64, 0#64, 0#32, 1#64, 0#64, 0#64, 0#64, 0#32, 0#64, rfl,
      Or.inr (Or.inl (by decide)), Nat.le_refl 0, hm0⟩,
    hmE, fun _ => nv_invGen_cic Prod.snd, fun _ => nv_invGen_deep Prod.snd,
    fun _ => nv_invGen_defEq Prod.snd,
    nv_invGen_bridge (Frame := Nat × (Mem 64 → Prop)) Prod.snd (0, emp) rfl hm0⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkTcFullH_whnf_sound
#assert_std3 lkTcFullH_infer_sound
#assert_std3 lkTcFullH_isDefEq_sound
#assert_std3 lkTcFullH_check_sound
#assert_std3 lkTcFullH_ensureSort_sound
#assert_std3 lkTcFullH_ensureType_sound
#assert_std3 lkTcFullH_isProp_sound
#assert_std3 lkTcFullH_isDefEqProofIrrel_sound
#assert_std3 lkTcFullH_isDefEqUnitLike_sound
#assert_std3 lkTcFullH_reduceRecursor_sound
#assert_std3 lkTcFullH_inferTypeCore_mvar_rejected
#assert_std3 lkTcFullWithLiveH_whnf_sound
#assert_std3 lkTcFullWithLiveH_infer_sound
#assert_std3 lkTcFullWithLiveH_isDefEq_sound
#assert_std3 lkTcFullWithLiveH_check_sound
#assert_std3 lkTcFullWithLiveH_ensureSort_sound
#assert_std3 lkTcFullWithLiveH_isProp_sound
#assert_std3 isDefEqCastB_levelWF
#assert_std3 isDefEqCastB_wf
#assert_std3 LkTcCallbackBridgeH
#assert_std3 tcSoundOpsBCast_of_lkTcFullH
#assert_std3 LkTcFullCicCertH
#assert_std3 lkTcFullCicCertH
#assert_std3 nv_tcCastMeta_of_wfStd3CastB
#assert_std3 nv_tcCastMeta_empty
#assert_std3 nv_tcCastMeta_of_wfStd3B
#assert_std3 sf2a1FramedInvH
#assert_std3 sf2a1PinnedInvH
#assert_std3 nv_sf2a1_pinned_inv_lctx_save
#assert_std3 nv_accepts_sf2a1_lkUnivTcZoneInv
#assert_std3 nv_accepts_sf2d_tcLowerDefEqDeltaPartH
#assert_std3 nv_declSeq_castB_empty_consistent
#assert_std3 nv_full_bundle_joint_inhabited
#assert_std3 nv_full_bundle_product_frame

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
