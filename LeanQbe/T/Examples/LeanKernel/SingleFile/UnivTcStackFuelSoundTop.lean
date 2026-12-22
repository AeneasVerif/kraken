/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundLift
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Stack-Decoupled Arbitrary-Fuel TypeChecker & `lk_sf_ad_*` CIC Soundness Capstone
(`SingleFile/UnivTcStackFuelSoundTop`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
`0` new open hypothesis structures) capstone decoupling physical call-stack depth (`rdCap`, `ndCap`,
e.g. `max_rec_depth = 64` and `sfTcNatDepthRem nd ≤ ndCap` inside `8 MiB` `SfL2BudgetApi`) from
**ARBITRARY dynamic fuel `fl : Nat`** (`65536`, `2^64 - 1`, or unbounded `∀ fl : Nat`!) under the
`sfTcStackExt` preconditions (`sfTcGuardMem` framing, `.mdata` bound `M`, vector-buffer
disjointness, `noEta` / `lk_induct_val_has_eta = 0#32`) across ALL `7/7` compiled TypeChecker entry
points (`lk_tc_{whnf,infer,is_def_eq,check,ensure_sort_core,ensure_sort,is_prop}`) AND ALL `4/4`
declaration-checker callbacks (`lk_sf_ad_{check,ensure_sort,is_prop,is_def_eq}`) in `semL2 Γ₀`,
`sfCanonΓ2`, `sfCanonΓ3bPre`, `sfCanonΓWithNb`, `sf3bAdCode`, and `sf3bAdCodeWithNb`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundTop

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Core.Spec Core.ProofsTwoZone Env.Spec Spec Spec.Model Spec.ModelCast Spec.TcEnvMetaCastCore
open TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.EngineWpCore
open TypeChecker.EngineWpCore2 TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState SingleFile.Kernel SingleFile.Wp SingleFile.NativeBinCb
open SingleFile.FullWpCanon SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open SingleFile.UnivArenaDriverWpPlain
open SingleFile.UnivArenaDriverWpExt SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivTcCicRuntimeWpBase SingleFile.UnivTcDefEqDeltaWpBase
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCic SingleFile.UnivTcFullCicCic2
open SingleFile.UnivTcFullCicCic3 SingleFile.UnivTcFullCicClose SingleFile.UnivTcZeroAlgBase
open SingleFile.UnivCbBridgeWpBase SingleFile.UnivTcCbUnifiedBase SingleFile.UnivTcEnvBridgeBase
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundLift
open SingleFile.UnivTcBudgetStepSoundTop SingleFile.UnivTcStackFuelSoundBase
open SingleFile.UnivTcStackFuelSoundLift

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStackFuelSoundTop leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓWithNb

local macro "mlistST" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
local macro "mcoreST" : tactic =>
  `(tactic| exact lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistST))

private theorem sfStackAdDisj_b :
    ((["lk_sf_alloc_tc", "lk_sf_free_tc", "lk_sf_tc_err_to_ad_err", "lk_tc_check",
       "lk_tc_ensure_sort", "lk_tc_is_prop", "lk_tc_is_def_eq"].all fun n =>
        !(sf3aPostFns.map Fn.name).contains n) &&
     (["lk_tc_check", "lk_tc_ensure_sort", "lk_tc_is_prop", "lk_tc_is_def_eq"].all fun n =>
        !(lkSfIndHelperSrc_fns.map Fn.name).contains n)) = true := by
  t_kernel_rfl

private theorem not_mem_of_cf_st {xs : List String} {x : String} (h : xs.contains x = false) :
    x ∉ xs := fun hm => by have ht := List.contains_iff_mem.mpr hm; rw [h] at ht; cases ht

private theorem lkTcFullRecFns_disj_3aH_st :
    (lkTcFullRecFns.all fun f => !(lkSfIndHelperSrc_fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl
private theorem lkTcFullRecFns_disj_3aP_st :
    (lkTcFullRecFns.all fun f => !(sf3aPostFns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl
private theorem lkTcFullRecFns_disj_3bPre_st :
    (lkTcFullRecFns.all fun f => !(lkSfAdCbSrc_fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl
private theorem not_mem_all_st {fs gs : List Fn}
    (h : (fs.all fun f => !(gs.any fun g => g.name == f.name)) = true)
    {f : Fn} (hf : f ∈ fs) : f.name ∉ gs.map Fn.name := fun hm => by
  obtain ⟨g, hg, hEq⟩ := List.mem_map.mp hm; have hall := List.all_eq_true.mp h f hf
  have hany : (gs.any fun g => g.name == f.name) = true :=
    List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hEq⟩
  rw [hany] at hall; cases hall

public section

/-- Stack-guarded `7/7` CIC functional soundness conclusion predicate for ALL `7` compiled
TypeChecker entry points (`lk_tc_{whnf,infer,is_def_eq,check,ensure_sort_core,ensure_sort,is_prop}`)
in `Γ : Env` for **ARBITRARY dynamic fuel `fl : Nat`**, requiring ONLY runtime stack bounds
`(maxRd.toNat - rd.toNat ≤ rdCap, sfTcNatDepthRem nd ≤ ndCap)` and preserving `sfTcGuardMem`! -/
@[expose] def sfTcAll7StackCicIn {Frame : Type} (InBound : Nat → Prop) (bud : VBudget)
    (env : TypeChecker.EngineProofs.SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat)
    (okV : List LkName → Prop) (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (rdCap ndCap fl : Nat) (Γ : Env) : Prop :=
  (∀ {H S Fr k Δ lps e e' A rd maxRd nd m X}, k ≤ fl → okV lps → invH H Fr Δ lps k m →
    sfTcGuardMem tc rd maxRd nd m → maxRd.toNat - rd.toNat ≤ rdCap → sfTcNatDepthRem nd ≤ ndCap →
    LiveFootprint H S → S e → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    Γ "lk_tc_whnf" t2 t1 (tc, e, ()) m (fun (r, ()) m' => sfTcGuardMem tc rd maxRd nd m' ∧
      ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧ (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) X) ∧
  (∀ {H S Fr k Δ lps e eE rd maxRd nd m X}, k ≤ fl → okV lps → invH H Fr Δ lps k m →
    sfTcGuardMem tc rd maxRd nd m → maxRd.toNat - rd.toNat ≤ rdCap → sfTcNatDepthRem nd ≤ ndCap →
    LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
    Γ "lk_tc_infer" t2 t1 (tc, e, ()) m (fun (r, ()) m' => sfTcGuardMem tc rd maxRd nd m' ∧
      ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧ (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
  (∀ {H S Fr k Δ lps t s tE sE t' s' A rd maxRd nd m X}, k ≤ fl → okV lps → invH H Fr Δ lps k m →
    sfTcGuardMem tc rd maxRd nd m → maxRd.toNat - rd.toNat ≤ rdCap → sfTcNatDepthRem nd ≤ ndCap →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE → lkExprLC tE →
    lkExprLC sE → TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE → TrExprS env lkenv lps Δ tE t' →
    TrExprS env lkenv lps Δ sE s' → TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    Γ "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m (fun (res, ()) m' =>
      sfTcGuardMem tc rd maxRd nd m' ∧ ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
      (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) X) ∧
  (∀ {H S Fr k Δ lpsOld lps e lp eE rd maxRd nd m X}, k ≤ fl → okV lps →
    invH H Fr Δ lpsOld k m → sfTcGuardMem tc rd maxRd nd m →
    maxRd.toNat - rd.toNat ≤ rdCap → sfTcNatDepthRem nd ≤ ndCap →
    LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps → lps = lpsOld →
    LkExprLevelsBound InBound bud env lps v eE →
    Γ "lk_tc_check" t3 t1 (tc, e, lp, ()) m (fun (r, ()) m' => sfTcGuardMem tc rd maxRd nd m' ∧
      ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lpsOld k m' ∧ (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
  (∀ {H S Fr k Δ lps e s x' e' w rd maxRd nd m X}, k ≤ fl → okV lps → invH H Fr Δ lps k m →
    sfTcGuardMem tc rd maxRd nd m → maxRd.toNat - rd.toNat ≤ rdCap → sfTcNatDepthRem nd ≤ ndCap →
    LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
    let Q : Post t1 := fun (r, ()) m' => sfTcGuardMem tc rd maxRd nd m' ∧
      ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
        lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))
    Γ "lk_tc_ensure_sort_core" t3 t1 (tc, e, s, ()) m Q X ∧
    Γ "lk_tc_ensure_sort" t3 t1 (tc, e, s, ()) m Q X) ∧
  (∀ {H S Fr k Δ lps e eE rd maxRd nd m X}, k ≤ fl → okV lps → invH H Fr Δ lps k m →
    sfTcGuardMem tc rd maxRd nd m → maxRd.toNat - rd.toNat ≤ rdCap → sfTcNatDepthRem nd ≤ ndCap →
    LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
    (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
      ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
    Γ "lk_tc_is_prop" t2 [i32] (tc, e, ()) m (fun (res, ()) m' =>
      sfTcGuardMem tc rd maxRd nd m' ∧ ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
      (res = 1#32 →
        (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
        ∃ e', TrExprS env lkenv lps Δ eE e' ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) X)

/-- Stack-guarded cumulative `lkTcFullRecBelow` spec (automatically `SpecMono` and `XPost`-free!)
decoupling arbitrary dynamic depth `N` (e.g. `kBudget M 65536 6 0 + 1`) from physical stack caps
`(rdCap, ndCap)`. -/
@[expose] def sfStackBelowSpec (tc : BitVec 64) (rdCap ndCap M : Nat)
    (mdOf : BitVec 64 → Nat) (Γext : Env) (N : Nat) (f : Sym) (as bs : List Ty) : Spec as bs :=
  fun xs m Q _ =>
    ∃ (rd maxRd : BitVec 64) (nd : BitVec 32) (Q0 : Post bs),
      sfTcGuardMem tc rd maxRd nd m ∧ sfTcArgOk tc f as xs ∧
      maxRd.toNat - rd.toNat ≤ rdCap ∧ sfTcNatDepthRem nd ≤ ndCap ∧
      (∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q0 r m' → Q r m') ∧
      lkTcFullRecBelow (sfTcStackExt tc M mdOf Γext) N f as bs xs m Q0 (fun _ _ _ _ => False)

theorem sfStackBelowSpec_mono {tc : BitVec 64} {rdCap ndCap M N : Nat} {mdOf : BitVec 64 → Nat}
    {Γext : Env} {f : Sym} {as bs : List Ty} :
    SpecMono (sfStackBelowSpec tc rdCap ndCap M mdOf Γext N f as bs) := by
  intro xs m Q1 Q2 _ _ ⟨rd, maxRd, nd, Q0, hg, harg, hrd, hnd, hQ, hrec⟩ himp
  exact ⟨rd, maxRd, nd, Q0, hg, harg, hrd, hnd, fun r m' hg' hq0 => himp r m' (hQ r m' hg' hq0),
    hrec⟩

/-- Stack-only `8 MiB` (`8_388_608` B) budget decoupling theorem: at `M = 0`, `maxRd = 64`,
`stepCost = 2048` B, the physical stack bound fits strictly inside `8 MiB` for `ndCap ∈ {0, 64,
256}`
for **EVERY** dynamic fuel `fl : Nat` (including `65536` and `2^64 - 1`). -/
theorem sfTcStackFuel_8MiB_decoupled_bounds :
    (sfTcNonRecDepth + kStackBudget 0 64 0 6 0) * 2048 ≤ 8388608 ∧
    (sfTcNonRecDepth + kStackBudget 0 64 64 6 0) * 2048 ≤ 8388608 ∧
    (sfTcNonRecDepth + kStackBudget 0 64 256 6 0) * 2048 ≤ 8388608 ∧
    sfTcNonRecDepth + kStackBudget 0 64 0 6 0 ≤ sfTcSoundBudgetC 0 * 65 ∧
    8388608 < sfTcSoundBudgetC 0 * (65536 + 1) * 2048 := by
  decide

end

private theorem lkTcFullCicH_all7_stack_lift_t
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf Γext Γ}
    {rdCap ndCap fl : Nat} (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcStackExt tc M mdOf Γext))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf Γext))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf Γext))
    (hLift : ∀ {fn : Fn} {rk k : Nat} {rd maxRd : BitVec 64} {nd : BitVec 32}
      {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost},
      fn ∈ lkTcFullRecMod.fns → sfTcStackReach fn.name = true → sfTcStackRank fn.name ≤ 6 →
      rk ≤ 6 → k ≤ fl → sfTcFnArgMd mdOf fn.name fn.as xs = 0 →
      sfTcGuardMem tc rd maxRd nd m → sfTcArgOk tc fn.name fn.as xs →
      maxRd.toNat - rd.toNat ≤ rdCap → sfTcNatDepthRem nd ≤ ndCap →
      lkTcFullRecEnv (sfTcStackExt tc M mdOf Γext) (kBudget M k rk 0) fn.name fn.as fn.rs xs m Q
        (fun _ _ _ _ => False) →
      Γ fn.name fn.as fn.rs xs m (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ Q r m') X) :
    sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl Γ := by
  have hfull := lkTcFullCicH_ind hmE hs hdI hdE fl
  refine ⟨fun hk hv hm hg hrd hnd hfp hSe hd heT =>
      hLift (fn := lk_tc_whnf) (by mcoreST) rfl (by decide) (by decide) hk rfl hg rfl hrd hnd
        (hfull.lkWhnf_ok hk hv hm hfp hSe hd heT fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun hk hv hm hg hrd hnd hfp hSe hd hlc hpre =>
      hLift (fn := lk_tc_infer) (by mcoreST) rfl (by decide) (by decide) hk rfl hg rfl hrd hnd
        (hfull.lkInfer_ok hk hv hm hfp hSe hd hlc hpre fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun hk hv hm hg hrd hnd hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp =>
      hLift (fn := lk_tc_is_def_eq) (by mcoreST) rfl (by decide) (by decide) hk rfl hg rfl hrd hnd
        (hfull.lkIsDefEq_ok hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp
          fun _ H' _ hbr hm' h =>
            ⟨H', hbr, hm', fun h1 => by
              dsimp only at h1; exact h (by rw [h1]; decide) (by rw [h1]; decide)⟩),
    fun hk hv hm hg hrd hnd hfp hSe hd hdlp hΔ hLvlB =>
      hLift (fn := lk_tc_check) (by mcoreST) rfl (by decide) (by decide) hk rfl hg rfl hrd hnd
        (hfull.lkCheck_ok hk hv hm hfp hSe hd hdlp hΔ hLvlB
          fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun {H S Fr k Δ lps _ _ x' _ _ _ _ _ _ _} hk hv hm hg hrd hnd hfp hSe hSs hd hBw hx heT =>
      let P (H' : LkHeapMap) (r : BitVec 64) : Prop := FreshOwnedH H H' S r ∧
        ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          InBound (u'.eval v) ∧ HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u')
      ⟨hLift (fn := lk_tc_ensure_sort_core) (by mcoreST) rfl (by decide) (by decide) hk rfl hg rfl
        hrd hnd
        (hfull.lkEnsureSortCore_ok (Q := fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
          invH H' Fr Δ lps k m' ∧ (r ≠ 0#64 → P H' r)) hk hv hm hfp hSe hSs hd hBw heT
          fun _ H' _ hbr hm' h => ⟨H', hbr, hm', fun hr =>
            let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := h hr
            ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩),
       hLift (fn := lk_tc_ensure_sort) (rk := 5) (by mcoreST) rfl (by decide) (by decide)
         (Nat.le_refl fl) rfl hg rfl hrd hnd (by
        have hWrap := hfull.ensureSort_ok (Q := fun (ok, r, _, ()) m' => ∃ H', BorrowStepH S H H' ∧
          invH H' Fr Δ lps k m' ∧ (ok = true → P H' r)) hk hv hm hfp hSe hSs hd hBw heT
          fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', fun hok =>
            let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := hr hok
            ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩
        have hpos := kBudget_pos M fl 5 0
        rw [show kBudget M fl 5 0 = (kBudget M fl 5 0 - 1) + 1 by omega]
        refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort)
          (by dsimp only [lkTcCoreRecFns]; mlistST) ?_
        dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec]
        have hLe : kBudget M k 4 0 ≤ kBudget M fl 5 0 - 1 := by
          have hm1 := sfTcSound_kBudget_mono (M := M) (rk := 4) hk; unfold kBudget at hm1 ⊢; omega
        exact fullWrapExpEH hs hLe lean__tc_ensure_sort (by mcoreST) _ rfl hm hfp
          (fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩) hWrap)⟩,
    fun hk hv hm hg hrd hnd hfp hSe hd hlc hpre =>
      hLift (fn := lk_tc_is_prop) (by mcoreST) rfl (by decide) (by decide) hk rfl hg rfl hrd hnd
        (hfull.lkIsProp_ok hk hv hm hfp hSe hd hlc hpre
          fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)⟩

public section

section
variable {semL2 : Env → Env} {extSigs : List SigEntry} {stepCost minFloor maxB : Nat}
  {semAt : Env → Nat → Env}
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod extSigs stepCost minFloor maxB semAt)
include api

/-- Lift `lkTcFullRecEnv (sfTcStackExt tc M mdOf Γext) N` (for **ARBITRARY `N : Nat`**!) directly
into `semL2 Γ₀` under stack-only budget `B_ext + kStackBudget M rdCap ndCap rk md * stepCost ≤
  maxB`.
-/
theorem lkTcStackFuel_le_semL2 {Γ₀ Γext : Env} {B_ext M rdCap ndCap N : Nat}
    {tc rd maxRd : BitVec 64} {nd : BitVec 32} {mdOf : BitVec 64 → Nat}
    (hFloor : minFloor ≤ B_ext) (hmd : ∀ e, mdOf e ≤ M)
    (hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q,
      Γext ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) →
      semAt Γ₀ B_ext ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False))
    {fn : Fn} (hfn : fn ∈ lkTcFullRecMod.fns) (hreach : sfTcStackReach fn.name = true)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hg : sfTcGuardMem tc rd maxRd nd m) (harg : sfTcArgOk tc fn.name fn.as xs)
    (hrd : maxRd.toNat - rd.toNat ≤ rdCap) (hnd : sfTcNatDepthRem nd ≤ ndCap)
    (hB : B_ext + kStackBudget M rdCap ndCap (sfTcStackRank fn.name)
      (sfTcFnArgMd mdOf fn.name fn.as xs) * stepCost ≤ maxB)
    (hrec : lkTcFullRecEnv (sfTcStackExt tc M mdOf Γext) N fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False)) :
    semL2 Γ₀ fn.name fn.as fn.rs xs m
      (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ Q r m') (fun _ _ _ _ => False) := by
  have hKm := kStackBudget_mono (M := M) hrd hnd (Nat.le_refl (sfTcStackRank fn.name))
    (Nat.le_refl (sfTcFnArgMd mdOf fn.name fn.as xs))
  have hMul := Nat.mul_le_mul_right stepCost hKm
  have hB' : B_ext + kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
      (sfTcStackRank fn.name) (sfTcFnArgMd mdOf fn.name fn.as xs) * stepCost ≤ maxB := by omega
  exact api.hsem Γ₀ _ _ _ xs m _ _ (api.hbmono Γ₀ _ maxB hB' _ _ _ xs m _ _
    (lkTcFullRecEnv_stack_le_semAt api hFloor hmd hExt N fn hfn hreach rd maxRd nd xs m Q
      hg harg hB' hrec))

/-- Lift `lkTcFullRecEnv (sfTcStackExt tc M mdOf Γext) N` (for **ARBITRARY `N : Nat`**!) directly
into Pass-2 `sfCanonΓ2` under stack-only budget `B_ext + kStackBudget ... * stepCost ≤ maxB`. -/
theorem lkTcStackFuel_le_sfCanonΓ2 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain : Env → Env}
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    {Γext : Env} {B_ext M rdCap ndCap N : Nat} {tc rd maxRd : BitVec 64} {nd : BitVec 32}
    {mdOf : BitVec 64 → Nat} (hFloor : minFloor ≤ B_ext) (hmd : ∀ e, mdOf e ≤ M)
    (hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q,
      Γext ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) →
      semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) B_ext
        ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False))
    {fn : Fn} (hfn : fn ∈ lkTcFullRecMod.fns) (hreach : sfTcStackReach fn.name = true)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hg : sfTcGuardMem tc rd maxRd nd m) (harg : sfTcArgOk tc fn.name fn.as xs)
    (hrd : maxRd.toNat - rd.toNat ≤ rdCap) (hnd : sfTcNatDepthRem nd ≤ ndCap)
    (hB : B_ext + kStackBudget M rdCap ndCap (sfTcStackRank fn.name)
      (sfTcFnArgMd mdOf fn.name fn.as xs) * stepCost ≤ maxB)
    (hrec : lkTcFullRecEnv (sfTcStackExt tc M mdOf Γext) N fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False)) :
    sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro fn.name fn.as fn.rs xs m
      (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ Q r m') X := by
  have hKm := kStackBudget_mono (M := M) hrd hnd (Nat.le_refl (sfTcStackRank fn.name))
    (Nat.le_refl (sfTcFnArgMd mdOf fn.name fn.as xs))
  have hMul := Nat.mul_le_mul_right stepCost hKm
  have hB' : B_ext + kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
      (sfTcStackRank fn.name) (sfTcFnArgMd mdOf fn.name fn.as xs) * stepCost ≤ maxB := by omega
  exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro (lkTcFullRecMod_fns_sub_l2 fn hfn)
    (api.hbmono _ _ maxB hB' _ _ _ xs m _ _
      (lkTcFullRecEnv_stack_le_semAt api hFloor hmd hExt N fn hfn hreach rd maxRd nd xs m Q
        hg harg hB' hrec))

/-- Lift `lkTcFullRecEnv (sfTcStackExt tc M mdOf Γext) N` (for **ARBITRARY `N : Nat`**!) directly
into Pass-2 `sfCanonΓWithNb` under stack-only budget `B_ext + kStackBudget ... * stepCost ≤ maxB`.
  -/
theorem lkTcStackFuel_le_sfCanonΓWithNb {L1Mod L2PlainMod L2Mod : Module} {semL2Plain : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (bins : List VerifiedNativeBin) (ro : RoState)
    {Γext : Env} {B_ext M rdCap ndCap N : Nat} {tc rd maxRd : BitVec 64} {nd : BitVec 32}
    {mdOf : BitVec 64 → Nat} (hFloor : minFloor ≤ B_ext) (hmd : ∀ e, mdOf e ≤ M)
    (hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q,
      Γext ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) →
      semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain true ro) B_ext
        ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False))
    {fn : Fn} (hfn : fn ∈ lkTcFullRecMod.fns) (hreach : sfTcStackReach fn.name = true)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hg : sfTcGuardMem tc rd maxRd nd m) (harg : sfTcArgOk tc fn.name fn.as xs)
    (hrd : maxRd.toNat - rd.toNat ≤ rdCap) (hnd : sfTcNatDepthRem nd ≤ ndCap)
    (hB : B_ext + kStackBudget M rdCap ndCap (sfTcStackRank fn.name)
      (sfTcFnArgMd mdOf fn.name fn.as xs) * stepCost ≤ maxB)
    (hrec : lkTcFullRecEnv (sfTcStackExt tc M mdOf Γext) N fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False)) :
    sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro fn.name fn.as fn.rs xs m
      (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ Q r m') X :=
  sfCanonΓ_le_withNb deps bins ro _ _ _ xs m _ X
    (sfCanonΓ_of_L3bPre deps true ro _ _ _ xs m _ X
      (sfCanonΓ3bPre_of_Γ2 true ro (not_mem_all_st lkTcFullRecFns_disj_3aH_st hfn)
        (not_mem_all_st lkTcFullRecFns_disj_3aP_st hfn)
        (not_mem_all_st lkTcFullRecFns_disj_3bPre_st hfn)
        (lkTcStackFuel_le_sfCanonΓ2 api hL2Sub true ro hFloor hmd hExt hfn hreach hg harg hrd hnd
          hB hrec)))

/-- **Direct Stack-Decoupled Arbitrary-Fuel `7/7` CIC Soundness in `semL2 Γ₀`:**
for **EVERY `fl : Nat`** (`65536`, `2^64 - 1`, UNBOUNDED `Nat`!!), ALL `7` compiled TypeChecker
entry points hold in `semL2 Γ₀` (at `X := ⊥`) under `sfTcStackExt` (`sfTcGuardMem` framing,
`.mdata` bound `M`, vector-buffer disjointness, `noEta` / `lk_induct_val_has_eta = 0#32`) and
runtime guards (`maxRd.toNat - rd.toNat ≤ rdCap`, `sfTcNatDepthRem nd ≤ ndCap`) whenever the
physical stack bound `B_ext + kStackBudget M rdCap ndCap 6 0 * stepCost ≤ maxB` holds (`0` `fl` in
`maxB`!). -/
theorem lkTcStackFuel_all7_semL2
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
    {Γ₀ Γext : Env} {B_ext rdCap ndCap : Nat} (hFloor : minFloor ≤ B_ext) (hmd : ∀ e, mdOf e ≤ M)
    (hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q,
      Γext ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) →
      semAt Γ₀ B_ext ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False))
    (hB : B_ext + kStackBudget M rdCap ndCap 6 0 * stepCost ≤ maxB)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcStackExt tc M mdOf Γext))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf Γext))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf Γext)) :
    ∀ fl : Nat, sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
      (fun g a b xs m Q _ => semL2 Γ₀ g a b xs m Q (fun _ _ _ _ => False)) := fun _ =>
  lkTcFullCicH_all7_stack_lift_t hmE hs hdI hdE
    fun {fn _ _ _ _ _ xs _ _ _} hfn hreach hrk _ _ hmd0 hg harg hrd hnd hrec => by
    have hKle : kStackBudget M rdCap ndCap (sfTcStackRank fn.name)
        (sfTcFnArgMd mdOf fn.name fn.as xs) ≤ kStackBudget M rdCap ndCap 6 0 := by
      rw [hmd0]; exact kStackBudget_mono (Nat.le_refl _) (Nat.le_refl _) hrk (Nat.le_refl _)
    have hMul := Nat.mul_le_mul_right stepCost hKle
    exact lkTcStackFuel_le_semL2 api hFloor hmd hExt hfn hreach hg harg hrd hnd (by omega) hrec

end

section
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
include deps api hL2Sub

/-- **Master `7/7` Compiled `lk_tc_*` Stack-Decoupled Arbitrary-Fuel CIC Soundness in `sfCanonΓ2`
& `sfCanonΓWithNb`:** under `sfTcStackExt` (`sfTcGuardMem` framing, `.mdata` bound `M`,
vector-buffer disjointness, `noEta` / `lk_induct_val_has_eta = 0#32`), runtime guards
(`maxRd.toNat - rd.toNat ≤ rdCap`, `sfTcNatDepthRem nd ≤ ndCap`), and physical stack bound
`minFloor + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * stepCost ≤ maxB` (`0` `fl` in
`maxB`!), proves ALL `7` compiled TypeChecker entry points for **EVERY `fl : Nat`** (`65536`,
`2^64 - 1`, UNBOUNDED `Nat`!) directly in BOTH `sfCanonΓ2` AND Pass-2 `sfCanonΓWithNb`! -/
theorem lkTcStackFuel_compiled_all7_sfCanonΓ2_and_withNb
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfCanonΨ1b L1Mod L2PlainMod semL2Plain true ro))
    (rdCap ndCap : Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : minFloor + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * stepCost ≤ maxB)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ))) :
    ∀ fl : Nat,
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
        (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro) ∧
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
  have hBsplit : minFloor + sfTcNonRecDepth * stepCost +
      kStackBudget M rdCap ndCap 6 0 * stepCost ≤ maxB := by rw [Nat.add_mul] at hB; omega
  have hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q,
      sfTcCompiledExtEnv Ψ ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) →
      semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain true ro)
        (minFloor + sfTcNonRecDepth * stepCost) ex.name ex.as ex.rs xs m Q
        (fun _ _ _ _ => False) := fun ex hex _ _ _ he =>
    sfTcCompiledExtEnv_115_le_semAt deps api hL2Sub true ro hL1Le hΨM hΨLe (by omega) hex he
  intro fl
  refine ⟨lkTcFullCicH_all7_stack_lift_t hmE hs hdI hdE
      fun {fn _ _ _ _ _ xs _ _ _} hfn hreach hrk _ _ hmd0 hg harg hrd hnd hrec => ?_,
    lkTcFullCicH_all7_stack_lift_t hmE hs hdI hdE
      fun {fn _ _ _ _ _ xs _ _ _} hfn hreach hrk _ _ hmd0 hg harg hrd hnd hrec => ?_⟩
  · have hKle : kStackBudget M rdCap ndCap (sfTcStackRank fn.name)
        (sfTcFnArgMd mdOf fn.name fn.as xs) ≤ kStackBudget M rdCap ndCap 6 0 := by
      rw [hmd0]; exact kStackBudget_mono (Nat.le_refl _) (Nat.le_refl _) hrk (Nat.le_refl _)
    have hMul := Nat.mul_le_mul_right stepCost hKle
    exact lkTcStackFuel_le_sfCanonΓ2 api hL2Sub true ro (Nat.le_add_right _ _) hmd hExt
      hfn hreach hg harg hrd hnd (by omega) hrec
  · have hKle : kStackBudget M rdCap ndCap (sfTcStackRank fn.name)
        (sfTcFnArgMd mdOf fn.name fn.as xs) ≤ kStackBudget M rdCap ndCap 6 0 := by
      rw [hmd0]; exact kStackBudget_mono (Nat.le_refl _) (Nat.le_refl _) hrk (Nat.le_refl _)
    have hMul := Nat.mul_le_mul_right stepCost hKle
    exact lkTcStackFuel_le_sfCanonΓWithNb api deps hL2Sub bins ro (Nat.le_add_right _ _) hmd hExt
      hfn hreach hg harg hrd hnd (by omega) hrec

/-- **Complete `4/4` `lk_sf_ad_*` Stack-Decoupled Arbitrary-Fuel Realization in `sfCanonΓ3bPre`
& `sf3bAdCode`:** for **ANY** dynamic fuel `fl : Nat` (`65536`, `2^64 - 1`, UNBOUNDED!), lifts
ALL `4` real compiled `lk_sf_ad_{check,ensure_sort,is_prop,is_def_eq}` callbacks directly into
`sfCanonΓ3bPre` & `sf3bAdCode` (with `sfStackBelowSpec` carrying `sfTcStackExt` — `sfTcGuardMem`
framing, `.mdata` bound `M`, vector-buffer disjointness, `noEta` / `lk_induct_val_has_eta = 0#32` —
and runtime bounds `maxRd.toNat - rd.toNat ≤ rdCap`, `sfTcNatDepthRem nd ≤ ndCap`) under the
physical stack bound
`minFloor + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * stepCost ≤ maxB`! -/
theorem sfStackFuel_all4_ad_in_sf3bAdCode (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro))
    (tc : BitVec 64) (M rdCap ndCap fl : Nat) (mdOf : BitVec 64 → Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : minFloor + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * stepCost ≤ maxB)
    {pChk pES pIP pDE pAI : BitVec 64} (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI) :
    let K := kBudget M fl 6 0 + 1
    let Γs := sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) K
    sfAd4SpecsAt (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pChk pES pIP pDE
      (Γs "lk_tc_check" t3 t1) (Γs "lk_tc_ensure_sort" t3 t1)
      (Γs "lk_tc_is_prop" t2 [i32]) (Γs "lk_tc_is_def_eq" t3 [i32]) := by
  have hBsplit : minFloor + sfTcNonRecDepth * stepCost +
      kStackBudget M rdCap ndCap 6 0 * stepCost ≤ maxB := by rw [Nat.add_mul] at hB; omega
  have hB4 : minFloor + 4 * stepCost ≤ maxB := by
    have := Nat.mul_le_mul_right stepCost (by decide : 4 ≤ sfTcNonRecDepth); omega
  have hCb := sfCanonΓ3aPre_has_cb_alloc_free deps api hL2Sub modeV ro hL1Le hΨM hΨLe hB4
  have hDisj := sfStackAdDisj_b; simp only [Bool.and_eq_true] at hDisj
  have hNP : ∀ nm, nm ∈ ["lk_sf_alloc_tc", "lk_sf_free_tc", "lk_sf_tc_err_to_ad_err", "lk_tc_check",
      "lk_tc_ensure_sort", "lk_tc_is_prop", "lk_tc_is_def_eq"] → nm ∉ sf3aPostFns.map Fn.name :=
    fun nm hm => not_mem_of_cf_st (by simpa using List.all_eq_true.mp hDisj.1 nm hm)
  have hNI : ∀ nm, nm ∈ ["lk_tc_check", "lk_tc_ensure_sort", "lk_tc_is_prop", "lk_tc_is_def_eq"] →
      nm ∉ lkSfIndHelperSrc_fns.map Fn.name :=
    fun nm hm => not_mem_of_cf_st (by simpa using List.all_eq_true.mp hDisj.2 nm hm)
  have hxf3aPre : EnvXFree (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3aPre; exact foldFnEnv_xFree _ _ _ _
  have hxf3a : EnvXFree (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3a; exact foldFnEnv_xFree _ _ _ _
  have hL3a : ∀ {nm as bs} {S : Spec as bs}, nm ∉ sf3aPostFns.map Fn.name →
      (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has nm S →
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has nm S :=
    fun hnin h xs m Q X hs => by
      unfold sfCanonΓ3a; rw [foldFnEnv_eq_of_not_mem hnin]
      exact hxf3aPre _ _ _ _ _ _ _ _ (h xs m Q X hs)
  have hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q,
      sfTcCompiledExtEnv Ψ ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) →
      semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro)
        (minFloor + sfTcNonRecDepth * stepCost) ex.name ex.as ex.rs xs m Q
        (fun _ _ _ _ => False) := fun ex hex _ _ _ he =>
    sfTcCompiledExtEnv_115_le_semAt deps api hL2Sub modeV ro hL1Le hΨM hΨLe (by omega) hex he
  have hL2Wrap : ∀ {fn inner : Fn}, fn ∈ lkTcCoreRecFns → inner ∈ lkTcCoreRecFns →
      sfTcStackReach inner.name = true → sfTcStackRank inner.name < sfTcStackRank fn.name →
      sfTcStackRank fn.name ≤ 6 →
      fn.name ∉ sf3aPostFns.map Fn.name → fn.name ∉ lkSfIndHelperSrc_fns.map Fn.name →
      (∀ (Γ1 Γ2 : Env) (rd maxRd : BitVec 64) (nd : BitVec 32) (xs : Tup Val fn.as) (m : Mem 64)
          (Q1 Q2 : Post fn.rs),
        sfGuardExtOk tc rd maxRd nd M mdOf Γ1 Γ2 →
        sfGuardCallOk tc rd maxRd nd Γ1 Γ2 inner.name inner.as inner.rs →
        sfTcGuardMem tc rd maxRd nd m → sfTcArgOk tc fn.name fn.as xs →
        lkTcCoreStepEnv Γ1 fn.name fn.as fn.rs xs m Q1 (fun _ _ _ _ => False) →
        (∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') →
        lkTcCoreStepEnv Γ2 fn.name fn.as fn.rs xs m Q2 (fun _ _ _ _ => False)) →
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has fn.name
        (sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)
          fn.name fn.as fn.rs) := by
    intro fn inner hfn hinner hreachI hrkLt hrkLe hnp hni hStepWrap xs m Q X
      ⟨rd, maxRd, nd, Q0, hg, harg, hrd, hnd, hQ, hbelow⟩
    obtain ⟨j, _, hrec⟩ := (lkTcFullRecBelow_iff _ _ _ _ _ _ _ _ _).mp hbelow
    cases j with
    | zero => exact hrec.elim
    | succ j' =>
      let B5 := minFloor + sfTcNonRecDepth * stepCost
      let K := kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
        (sfTcStackRank fn.name) 0
      have hKpos : 0 < K := kStackBudget_pos _ _ _ _ _
      have hKle : K ≤ kStackBudget M rdCap ndCap 6 0 :=
        kStackBudget_mono hrd hnd hrkLe (Nat.le_refl _)
      have hMulK := Nat.mul_le_mul_right stepCost hKle
      have hBfn : B5 + K * stepCost ≤ maxB := by omega
      have hSc : stepCost ≤ B5 + K * stepCost := by
        have := Nat.mul_le_mul_right stepCost hKpos; omega
      have hSub : B5 + K * stepCost - stepCost = B5 + (K - 1) * stepCost := by
        have h1 : K * stepCost = (K - 1) * stepCost + stepCost := by
          have hEq : K = (K - 1) + 1 := by omega
          exact (congrArg (· * stepCost) hEq).trans (Nat.succ_mul _ _)
        omega
      have hfnM : fn ∈ lkTcFullRecMod.fns := lkTcFullRecMod_mem_core hfn
      have hinM : inner ∈ lkTcFullRecMod.fns := lkTcFullRecMod_mem_core hinner
      unfold sfCanonΓ3a sfCanonΓ3aPre; rw [foldFnEnv_eq_of_not_mem hnp, foldFnEnv_eq_of_not_mem hni]
      refine sfCanonΓ2_of_l2Api api hL2Sub modeV ro (lkTcFullRecMod_fns_sub_l2 fn hfnM)
        (api.hbmono _ (B5 + K * stepCost) maxB hBfn _ _ _ xs m Q _
          (api.step (lkTcFullRecMod_fns_sub_l2 fn hfnM) (by omega) hSc hBfn ?_))
      rw [hSub]
      let Γ2 := semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) (B5 + (K - 1) * stepCost)
      let Γ1 := lkTcFullStepPrev (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)) j'
      refine lkTcFullRecMod_step_wp Γ2 Γ2 (fun _ _ _ _ _ _ _ h => h) fn hfnM xs m Q _ ?_
      refine (lkTcFullStepEnv_core hfn).mpr (hStepWrap Γ1 Γ2 rd maxRd nd xs m Q0 Q
        (sfGuardExtOk_of_stackExt hmd fun ex hex ys m0 P0 he =>
          api.hbmono _ B5 (B5 + (K - 1) * stepCost) (Nat.le_add_right _ _) _ _ _ ys m0 P0 _
            (hExt ex hex ys m0 P0 he))
        (fun ys m0 P0 hargI hgI hprev => by
          rcases hprev with ⟨_, hbelI⟩ | ⟨hsig, _⟩
          · obtain ⟨i, _, hiRec⟩ := (lkTcFullRecBelow_iff _ (j' + 1) _ _ _ _ _ _ _).mp hbelI
            have hKi : kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
                (sfTcStackRank inner.name) (sfTcFnArgMd mdOf inner.name inner.as ys) ≤ K - 1 :=
              Nat.le_sub_one_of_lt (kStackBudget_rank_lt hrkLt (sfTcFnArgMd_le hmd _ _ ys))
            have hMul1 := Nat.mul_le_mul_right stepCost hKi
            have hMul2 := Nat.mul_le_mul_right stepCost (Nat.sub_le K 1)
            have hBi : B5 + kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
                (sfTcStackRank inner.name) (sfTcFnArgMd mdOf inner.name inner.as ys) * stepCost ≤
                maxB := by omega
            refine ⟨fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ P0 r m',
              api.hbmono _ _ (B5 + (K - 1) * stepCost) (by omega) _ _ _ ys m0 _ _
                (lkTcFullRecEnv_stack_le_semAt api (Nat.le_add_right _ _) hmd hExt i inner hinM
                  hreachI rd maxRd nd ys m0 P0 hgI hargI hBi hiRec),
              fun _ _ h => h⟩
          · obtain ⟨ex, hex, hE⟩ := List.mem_map.mp hsig
            have hnm : ex.name = inner.name := congrArg Prod.fst hE
            exact (lkTcFullRecExterns_no_internal ex hex (hnm ▸ List.mem_map_of_mem hinM)).elim)
        hg harg ((lkTcFullStepEnv_core hfn).mp hrec) hQ)
  have hPre : ∀ (pre : List Fn) {nm as bs} {S : Spec as bs}, nm ∉ pre.map Fn.name →
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has nm S →
      (foldFnEnv ro sfBotCodeSpec
        (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has nm S := by
    intro pre nm as bs S hnin h xs m Q X hs
    rw [foldFnEnv_eq_of_not_mem hnin]; exact hxf3a _ _ _ _ _ _ _ _ (h xs m Q X hs)
  have hAl3a := hL3a (hNP _ (by simp)) hCb.2.2.1; have hFr3a := hL3a (hNP _ (by simp)) hCb.2.2.2
  have hMp3a := hL3a (hNP _ (by simp)) hCb.1
  have hAdSplit : ∀ (pre post : List Fn) (f : Fn) (S : Spec f.as f.rs),
      lkSfAdCbSrc_fns = pre ++ f :: post → f.name ∉ post.map Fn.name →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) → Func.wp (foldFnEnv ro sfBotCodeSpec
        (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre)
        f.body xs m Q (fun _ _ _ _ => False)) →
      (∀ xs m Q X1 X2, S xs m Q X1 → S xs m Q X2) →
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has f.name S := by
    intro pre post f S hEq hnin hwp hX; unfold sfCanonΓ3bPre; rw [hEq]
    exact foldFnEnv_has_of_funcWp_split hxf3a hnin hwp hX
  let Γs := sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)
  let p1 := [lk_sf_ad_check]; let p2 := [lk_sf_ad_check, lk_sf_ad_ensure_sort]
  let p3 := [lk_sf_ad_check, lk_sf_ad_ensure_sort, lk_sf_ad_is_prop]
  have hChk3a := hL2Wrap (fn := lk_tc_check) (inner := lean__tc_check)
    (by dsimp only [lkTcCoreRecFns]; mlistST) (by dsimp only [lkTcCoreRecFns]; mlistST)
    rfl (by decide) (by decide) (hNP _ (by decide)) (hNI _ (by decide))
    fun Γ1 Γ2 rd maxRd nd ⟨tc', e, lp, ⟨⟩⟩ m Q1 Q2 hext hcal hg harg hstep hQ => by
      dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg; rcases harg with rfl
      dsimp only [lkTcCoreStepEnv, lk_tc_check, lkTcCheckSpec] at hstep ⊢
      exact cWrapExpE_g hext hcal hg hstep (fun _ => rfl) hQ
  have hEs3a := hL2Wrap (fn := lk_tc_ensure_sort) (inner := lean__tc_ensure_sort)
    (by dsimp only [lkTcCoreRecFns]; mlistST) (by dsimp only [lkTcCoreRecFns]; mlistST)
    rfl (by decide) (by decide) (hNP _ (by decide)) (hNI _ (by decide))
    fun Γ1 Γ2 rd maxRd nd ⟨tc', e, s, ⟨⟩⟩ m Q1 Q2 hext hcal hg harg hstep hQ => by
      dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg; rcases harg with rfl
      dsimp only [lkTcCoreStepEnv, lk_tc_ensure_sort, lkTcEnsureSortSpec] at hstep ⊢
      exact cWrapExpE_g hext hcal hg hstep (fun _ => rfl) hQ
  have hIp3a := hL2Wrap (fn := lk_tc_is_prop) (inner := lean__tc_is_prop)
    (by dsimp only [lkTcCoreRecFns]; mlistST) (by dsimp only [lkTcCoreRecFns]; mlistST)
    rfl (by decide) (by decide) (hNP _ (by decide)) (hNI _ (by decide))
    fun Γ1 Γ2 rd maxRd nd ⟨tc', e, ⟨⟩⟩ m Q1 Q2 hext hcal hg harg hstep hQ => by
      dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg; rcases harg with rfl
      dsimp only [lkTcCoreStepEnv, lk_tc_is_prop, lkTcIsPropSpec] at hstep ⊢
      exact cWrapExpB_g hext hcal hg hstep (fun _ => rfl) hQ
  have hDeq3a := hL2Wrap (fn := lk_tc_is_def_eq) (inner := lean__tc_is_def_eq)
    (by dsimp only [lkTcCoreRecFns]; mlistST) (by dsimp only [lkTcCoreRecFns]; mlistST)
    rfl (by decide) (by decide) (hNP _ (by decide)) (hNI _ (by decide))
    fun Γ1 Γ2 rd maxRd nd ⟨tc', t, s, ⟨⟩⟩ m Q1 Q2 hext hcal hg harg hstep hQ => by
      dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg; rcases harg with rfl
      dsimp only [lkTcCoreStepEnv, lk_tc_is_def_eq, lkTcIsDefEqSpec] at hstep ⊢
      exact cWrapExpB_g hext hcal hg hstep (fun _ => rfl) hQ
  have hChk3b := hAdSplit [] [lk_sf_ad_ensure_sort, lk_sf_ad_is_prop, lk_sf_ad_is_def_eq]
    lk_sf_ad_check (lkSfAdExprCbSpec sfCbAllocTcSpec (Γs "lk_tc_check" t3 t1) sfCbFreeTcSpec 13#32)
    rfl (by decide) (fun _ _ _ hs => lk_sf_ad_check_wp _ sfCbAllocTcSpec_mono sfStackBelowSpec_mono
      sfCbFreeTcSpec_mono (hPre [] (by decide) hAl3a) (hPre [] (by decide) hChk3a)
      (hPre [] (by decide) hMp3a) (hPre [] (by decide) hFr3a) _ _ _ _ hs) fun _ _ _ _ _ h => h
  have hEs3b := hAdSplit p1 [lk_sf_ad_is_prop, lk_sf_ad_is_def_eq] lk_sf_ad_ensure_sort
    (lkSfAdExprCbSpec sfCbAllocTcSpec (Γs "lk_tc_ensure_sort" t3 t1) sfCbFreeTcSpec 7#32)
    rfl (by decide) (fun _ _ _ hs => lk_sf_ad_ensure_sort_wp _ sfCbAllocTcSpec_mono
      sfStackBelowSpec_mono sfCbFreeTcSpec_mono (hPre p1 (by decide) hAl3a)
      (hPre p1 (by decide) hEs3a) (hPre p1 (by decide) hMp3a) (hPre p1 (by decide) hFr3a)
      _ _ _ _ hs) fun _ _ _ _ _ h => h
  have hIp3b := hAdSplit p2 [lk_sf_ad_is_def_eq] lk_sf_ad_is_prop
    (lkSfAdIsPropSpec sfCbAllocTcSpec (Γs "lk_tc_is_prop" t2 [i32]) sfCbFreeTcSpec)
    rfl (by decide) (fun _ _ _ hs => lk_sf_ad_is_prop_wp _ sfCbAllocTcSpec_mono
      sfStackBelowSpec_mono sfCbFreeTcSpec_mono (hPre p2 (by decide) hAl3a)
      (hPre p2 (by decide) hIp3a) (hPre p2 (by decide) hMp3a) (hPre p2 (by decide) hFr3a)
      _ _ _ _ hs) fun _ _ _ _ _ h => h
  have hDeq3b := hAdSplit p3 [] lk_sf_ad_is_def_eq
    (lkSfAdIsDefEqSpec sfCbAllocTcSpec (Γs "lk_tc_is_def_eq" t3 [i32]) sfCbFreeTcSpec)
    rfl (by decide) (fun _ _ _ hs => lk_sf_ad_is_def_eq_wp _ sfCbAllocTcSpec_mono
      sfStackBelowSpec_mono sfCbFreeTcSpec_mono (hPre p3 (by decide) hAl3a)
      (hPre p3 (by decide) hDeq3a) (hPre p3 (by decide) hMp3a) (hPre p3 (by decide) hFr3a)
      _ _ _ _ hs) fun _ _ _ _ _ h => h
  have hC := fun (f : Fn) (hf : f ∈ lkSfAdCbSrc_fns) {p S} (hp : ro.codeAddr f.name = some p)
      (hH : (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has f.name S)
      xs m Q X hs => sf3bAdCode_of_adCb modeV ro (f := f) hf hp (hH xs m Q X hs)
  exact ⟨⟨hChk3b, hEs3b, hIp3b, hDeq3b⟩,
    hC lk_sf_ad_check (by dsimp only [lkSfAdCbSrc_fns]; mlistST) hAd.1 hChk3b,
    hC lk_sf_ad_ensure_sort (by dsimp only [lkSfAdCbSrc_fns]; mlistST) hAd.2.1 hEs3b,
    hC lk_sf_ad_is_prop (by dsimp only [lkSfAdCbSrc_fns]; mlistST) hAd.2.2.1 hIp3b,
    hC lk_sf_ad_is_def_eq (by dsimp only [lkSfAdCbSrc_fns]; mlistST) hAd.2.2.2.1 hDeq3b⟩

/-- **Pass-2 `WithNb` `4/4` `lk_sf_ad_*` Stack-Decoupled Arbitrary-Fuel CIC Soundness in
`sfCanonΓWithNb` & `sf3bAdCodeWithNb`:** jointly wires `lkTcFullCicH_ind` CIC soundness for
**ARBITRARY `fl : Nat`** (`65536`, `2^64 - 1`, UNBOUNDED!) into ALL `4` compiled `lk_sf_ad_*`
callbacks under `sfTcStackExt` (`sfTcGuardMem` framing, `.mdata` bound `M`, vector-buffer
disjointness, `noEta` / `lk_induct_val_has_eta = 0#32`), runtime guards
(`maxRd.toNat - rd.toNat ≤ rdCap`, `sfTcNatDepthRem nd ≤ ndCap`), and physical stack bound
`minFloor + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * stepCost ≤ maxB`! -/
theorem sfStackFuel_all4_ad_cic_sound_in_withNb
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfCanonΨ1b L1Mod L2PlainMod semL2Plain true ro))
    (rdCap ndCap fl : Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : minFloor + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * stepCost ≤ maxB)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    {pChk pES pIP pDE pAI : BitVec 64} (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI) :
    let K := kBudget M fl 6 0 + 1
    let Γs := sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) K
    sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl Γs ∧
    sfAd4SpecsAt (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) pChk pES pIP pDE
      (Γs "lk_tc_check" t3 t1) (Γs "lk_tc_ensure_sort" t3 t1)
      (Γs "lk_tc_is_prop" t2 [i32]) (Γs "lk_tc_is_def_eq" t3 [i32]) := by
  have h3b := sfStackFuel_all4_ad_in_sf3bAdCode deps api hL2Sub true ro hL1Le hΨM hΨLe
    tc M rdCap ndCap fl mdOf hmd hB hAd
  have hLiftΓ : Env.le (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := fun g a b x m P E h =>
    sfCanonΓ_le_withNb deps bins ro g a b x m P E (sfCanonΓ_of_L3bPre deps true ro g a b x m P E h)
  have hLiftΨ := sf3bAdCode_le_sf3bAdCodeWithNb deps bins ro
  refine ⟨lkTcFullCicH_all7_stack_lift_t hmE hs hdI hdE
      fun {fn rk k rd maxRd nd xs m Q _} _ _ _ hrk hk _ hg harg hrd hnd hrec =>
        ⟨rd, maxRd, nd, Q, hg, harg, hrd, hnd, fun _ _ hg' hq => ⟨hg', hq⟩,
          (lkTcFullRecBelow_iff _ _ _ _ _ _ _ _ _).mpr ⟨kBudget M k rk 0, by
            have hm1 := sfTcSound_kBudget_mono (M := M) (rk := rk) hk
            unfold kBudget at hm1 ⊢; have := Nat.mul_le_mul_right (M + 2) hrk; omega, hrec⟩⟩,
    ⟨fun _ _ _ _ hs => hLiftΓ _ _ _ _ _ _ _ (h3b.1.1 _ _ _ _ hs),
     fun _ _ _ _ hs => hLiftΓ _ _ _ _ _ _ _ (h3b.1.2.1 _ _ _ _ hs),
     fun _ _ _ _ hs => hLiftΓ _ _ _ _ _ _ _ (h3b.1.2.2.1 _ _ _ _ hs),
     fun _ _ _ _ hs => hLiftΓ _ _ _ _ _ _ _ (h3b.1.2.2.2 _ _ _ _ hs)⟩,
    fun _ _ _ _ hs => hLiftΨ _ _ _ _ _ _ _ (h3b.2.1 _ _ _ _ hs),
    fun _ _ _ _ hs => hLiftΨ _ _ _ _ _ _ _ (h3b.2.2.1 _ _ _ _ hs),
    fun _ _ _ _ hs => hLiftΨ _ _ _ _ _ _ _ (h3b.2.2.2.1 _ _ _ _ hs),
    fun _ _ _ _ hs => hLiftΨ _ _ _ _ _ _ _ (h3b.2.2.2.2 _ _ _ _ hs)⟩

end
end

#assert_std3 sfTcAll7StackCicIn
#assert_std3 sfStackBelowSpec
#assert_std3 sfStackBelowSpec_mono
#assert_std3 sfTcStackFuel_8MiB_decoupled_bounds
#assert_std3 lkTcStackFuel_le_semL2
#assert_std3 lkTcStackFuel_le_sfCanonΓ2
#assert_std3 lkTcStackFuel_le_sfCanonΓWithNb
#assert_std3 lkTcStackFuel_all7_semL2
#assert_std3 lkTcStackFuel_compiled_all7_sfCanonΓ2_and_withNb
#assert_std3 sfStackFuel_all4_ad_in_sf3bAdCode
#assert_std3 sfStackFuel_all4_ad_cic_sound_in_withNb

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundTop
