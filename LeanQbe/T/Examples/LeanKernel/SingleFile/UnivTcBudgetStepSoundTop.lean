/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundLift
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Budget-Stepped TypeChecker & `lk_sf_ad_*` CIC Functional Soundness Capstone
(`SingleFile/UnivTcBudgetStepSoundTop`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` open structures)
finite-budget lifting of ALL `6 + 1` cyclic TypeChecker entry points (`lk_tc_*`) AND ALL `4`
declaration-checker callbacks (`lk_sf_ad_*`) directly onto `SfL2BudgetApi` (`semL2 Γ₀`, `sfCanonΓ2`,
`sfCanonΓ3bPre`, `sfCanonΓWithNb`, `sf3bAdCode`, `sf3bAdCodeWithNb`) for
`minFloor + sfTcSoundBudgetC M * (fl + 1) * stepCost ≤ maxB`.
-/

set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundTop
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Core.Spec Core.ProofsTwoZone Env.Spec Spec Spec.Model Spec.ModelCast Spec.TcEnvMetaCastCore
open TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.EngineWpCore
open TypeChecker.EngineWpCore2 TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState SingleFile.Kernel SingleFile.Wp SingleFile.NativeBinCb
open SingleFile.FullWpCanon SingleFile.FullWpL2Api SingleFile.UnivArenaDriverWpPlain
open SingleFile.UnivArenaDriverWpExt SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivTcCicRuntimeWpBase SingleFile.UnivTcDefEqDeltaWpBase
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCic SingleFile.UnivTcFullCicCic2
open SingleFile.UnivTcFullCicCic3 SingleFile.UnivTcFullCicClose SingleFile.UnivTcZeroAlgBase
open SingleFile.UnivCbBridgeWpBase SingleFile.UnivTcCbUnifiedBase SingleFile.UnivTcEnvBridgeBase
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundLift

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcBudgetStepSoundTop leaked arch imports: {arch.toList}"
attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓWithNb
local macro "mlistT" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
local macro "mcoreT" : tactic =>
  `(tactic| exact lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistT))
private theorem mTcEnsureErr_mono_t {Γc : Env} {tc : BitVec 64} {err : BitVec 32} {m1 : Mem 64}
    {P1 P2 : Mem 64 → Prop} (h : mTcEnsureErr Γc tc err P1 m1) (hi : ∀ m', P1 m' → P2 m') :
    mTcEnsureErr Γc tc err P2 m1 := by
  rcases h with ⟨cur, R3, h3, hbr⟩; refine ⟨cur, R3, h3, ?_⟩; dsimp only at hbr ⊢
  by_cases hc : cur = 0#32 ∧ err ≠ 0#32
  · rw [ite_eq_left hc] at hbr ⊢; rcases hbr with ⟨P, h1, h2⟩
    exact ⟨P, h1, fun r m2 hp => hi m2 (h2 r m2 hp)⟩
  · rw [ite_eq_right hc] at hbr ⊢; exact hi _ hbr
private theorem cWrapExpE_mono_t {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpE Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpE Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact mTcEnsureErr_mono_t hs fun m' => himp _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; rcases hs with ⟨P2, hc2, hk2⟩
    exact ⟨P2, hc2, fun r m2 hp2 => himp _ _ (hk2 r m2 hp2)⟩
private theorem cWrapExpB_mono_t {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpB Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpB Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact mTcEnsureErr_mono_t hs fun m' => himp _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; exact himp _ _ hs
private theorem lkTcFullRecBelow_core_mono_t {Γext : Env} {n : Nat} {fn : Fn}
    (hcore : fn ∈ lkTcCoreRecFns)
    (hspec : ∀ Γ xs m Q1 X1 Q2 X2, lkTcCoreStepEnv Γ fn.name fn.as fn.rs xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkTcCoreStepEnv Γ fn.name fn.as fn.rs xs m Q2 X2) :
    SpecMono (fun xs m Q _ =>
      lkTcFullRecBelow Γext n fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) := by
  intro xs m Q1 Q2 _ _ hk himp
  obtain ⟨j, hj, hrec⟩ := (lkTcFullRecBelow_iff Γext n _ _ _ _ _ _ _).mp hk
  refine (lkTcFullRecBelow_iff Γext n _ _ _ _ _ _ _).mpr ⟨j, hj, ?_⟩
  cases j with
  | zero => exact hrec.elim
  | succ _ =>
    exact lkTcFullRecEnv_core_intro hcore
      (hspec _ xs m Q1 _ Q2 _ ((lkTcFullStepEnv_core hcore).mp hrec) himp)
private theorem not_mem_of_cf_t {xs : List String} {x : String} (h : xs.contains x = false) :
    x ∉ xs := fun hm => by have ht := List.contains_iff_mem.mpr hm; rw [h] at ht; cases ht
private theorem sfEq_nodup_t {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {f g : Fn} (hf : f ∈ fs) (hg : g ∈ fs) (hnm : f.name = g.name) : f = g := by
  induction fs with | nil => cases hf | cons _ _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact (hnd.1 (hnm ▸ List.mem_map_of_mem hg')).elim
    · exact (hnd.1 (hnm.symm ▸ List.mem_map_of_mem hf')).elim
    · exact ih hnd.2 hf' hg'
private theorem sfCbHelper_checks_b :
    ((let sb : Sym → Bool := fun nm => nm == "lk_sf_tc_err_to_ad_err" ||
        nm == "lk_sf_sync_ctx_env" || nm == "lk_sf_alloc_tc" || nm == "lk_sf_free_tc"
      let ext : List SigEntry :=
        [("lk_tc_state_clear_caches", [i64], []), ("c0_mheap_malloc", [i64, i64], [i64]),
         ("lk_tc_init", [i64, i64, i32, i64, i64, i64], []), ("lk_tc_destroy", [i64], []),
         ("c0_mheap_free", [i64, i64], []), ("lk_inc", [i64], [])]
      (List.range lkSfIndHelperSrc_fns.length).all fun i =>
        match lkSfIndHelperSrc_fns[i]? with
        | none => true
        | some f => if sb f.name then fnNoCallInd f && f.checkCallsOk
            (((lkSfIndHelperSrc_fns.take i).filter fun g => sb g.name).map Fn.sig ++ ext) []
          else true) &&
     (["lk_tc_state_clear_caches", "c0_mheap_malloc", "lk_tc_init", "lk_tc_destroy",
       "c0_mheap_free", "lk_inc"].all fun n => !(lkSfIndHelperSrc_fns.map Fn.name).contains n &&
       !(sfCbWrapperFns.map Fn.name).contains n && !(lkTcFullRecMod.fns.map Fn.name).contains n) &&
     (["lk_sf_alloc_tc", "lk_sf_free_tc", "lk_sf_tc_err_to_ad_err", "lk_tc_check",
       "lk_tc_ensure_sort", "lk_tc_is_prop", "lk_tc_is_def_eq"].all fun n =>
         !(sf3aPostFns.map Fn.name).contains n) &&
     (["lk_tc_check", "lk_tc_ensure_sort", "lk_tc_is_prop", "lk_tc_is_def_eq"].all fun n =>
         !(lkSfIndHelperSrc_fns.map Fn.name).contains n)) = true := by t_kernel_rfl
private theorem lkSfIndHelperSrc_nodup_t : (lkSfIndHelperSrc_fns.map Fn.name).Nodup := by decide
private theorem sfMasterClosed_on_cbExt_t {ro : RoState} {Ψ : CodeSpecEnv} {nm : Sym}
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs}
    (hnCb : nm ∉ sfCbWrapperFns.map Fn.name) (hnRec : nm ∉ lkTcFullRecMod.fns.map Fn.name)
    (h : sfMasterTcCbClosedEnv ro Ψ nm as bs xs m Q (fun _ _ _ _ => False)) :
    sfFullCompiledTcEnv Ψ nm as bs xs m Q (fun _ _ _ _ => False) := by
  rcases h with h | h | h
  · exact ((Env.override_neg hnRec).mp h).elim Or.inl (·.elim Or.inr False.elim)
  · unfold sfCbFullEnv at h; rw [foldFnEnv_eq_of_not_mem hnCb] at h
    exact ((Env.override_neg hnRec).mp h).elim Or.inl (·.elim Or.inr False.elim)
  · unfold sfCbFullEnv at h; rw [foldFnEnv_eq_of_not_mem hnCb] at h
    exact ((Env.override_neg hnRec).mp h).elim Or.inl False.elim
private theorem sfB5_of_budgetC_t {M fl rk stepCost minFloor maxB : Nat} (hrk : rk ≤ 6)
    (hB : minFloor + sfTcSoundBudgetC M * (fl + 1) * stepCost ≤ maxB) :
    minFloor + sfTcNonRecDepth * stepCost ≤ maxB ∧
    minFloor + sfTcNonRecDepth * stepCost + kBudget M fl rk 0 * stepCost ≤ maxB := by
  have hMul := Nat.mul_le_mul_right stepCost (sfTcSound_steps_le_C M fl rk hrk)
  rw [Nat.add_mul] at hMul; exact ⟨by omega, by omega⟩
public section
/-- Pure `7/7` CIC functional soundness conclusion predicate for ALL `7` compiled TypeChecker entry
points (`lk_tc_{whnf,infer,is_def_eq,check,ensure_sort_core,ensure_sort,is_prop}`) in `Γ : Env`. -/
@[expose] def sfTcAll7CicIn {Frame : Type} (InBound : Nat → Prop) (bud : VBudget)
    (env : TypeChecker.EngineProofs.SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat)
    (okV : List LkName → Prop) (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (fl : Nat) (Γ : Env) : Prop :=
  (∀ {H S Fr k Δ lps e e' A m X}, k ≤ fl → okV lps → invH H Fr Δ lps k m → LiveFootprint H S →
    S e → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    Γ "lk_tc_whnf" t2 t1 (tc, e, ()) m (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
      invH H' Fr Δ lps k m' ∧ (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) X) ∧
  (∀ {H S Fr k Δ lps e eE m X}, k ≤ fl → okV lps → invH H Fr Δ lps k m → LiveFootprint H S →
    S e → LiveExprIn H e eE → lkExprLC eE →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
    Γ "lk_tc_infer" t2 t1 (tc, e, ()) m (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
      invH H' Fr Δ lps k m' ∧ (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
  (∀ {H S Fr k Δ lps t s tE sE t' s' A m X}, k ≤ fl → okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE → lkExprLC tE →
    lkExprLC sE → TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE → TrExprS env lkenv lps Δ tE t' →
    TrExprS env lkenv lps Δ sE s' → TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    Γ "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧
      invH H' Fr Δ lps k m' ∧
      (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) X) ∧
  (∀ {H S Fr k Δ lpsOld lps e lp eE m X}, k ≤ fl → okV lps → invH H Fr Δ lpsOld k m →
    LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps → lps = lpsOld →
    LkExprLevelsBound InBound bud env lps v eE →
    Γ "lk_tc_check" t3 t1 (tc, e, lp, ()) m (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
      invH H' Fr Δ lpsOld k m' ∧ (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
  (∀ {H S Fr k Δ lps e s x' e' w m X}, k ≤ fl → okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
    let Q : Post t1 := fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
        lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))
    Γ "lk_tc_ensure_sort_core" t3 t1 (tc, e, s, ()) m Q X ∧
    Γ "lk_tc_ensure_sort" t3 t1 (tc, e, s, ()) m Q X) ∧
  (∀ {H S Fr k Δ lps e eE m X}, k ≤ fl → okV lps → invH H Fr Δ lps k m → LiveFootprint H S →
    S e → LiveExprIn H e eE → lkExprLC eE →
    (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
      ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
    Γ "lk_tc_is_prop" t2 [i32] (tc, e, ()) m (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧
      invH H' Fr Δ lps k m' ∧ (res = 1#32 →
        (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
        ∃ e', TrExprS env lkenv lps Δ eE e' ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) X)
/-- Pure `4/4` `lk_sf_ad_{check,ensure_sort,is_prop,is_def_eq}` realization conclusion predicate
in `Γ` and indirect-call code table `Ψc` at callback addresses `pChk, pES, pIP, pDE`. -/
@[expose] def sfAd4SpecsAt (Γ : Env) (Ψc : CodeSpecEnv) (pChk pES pIP pDE : BitVec 64)
    (S_chk : Spec [i64, i64, i64] [i64]) (S_es : Spec [i64, i64, i64] [i64])
    (S_ip : Spec [i64, i64] [i32]) (S_deq : Spec [i64, i64, i64] [i32]) : Prop :=
  (Γ.Has "lk_sf_ad_check" (lkSfAdExprCbSpec sfCbAllocTcSpec S_chk sfCbFreeTcSpec 13#32) ∧
   Γ.Has "lk_sf_ad_ensure_sort" (lkSfAdExprCbSpec sfCbAllocTcSpec S_es sfCbFreeTcSpec 7#32) ∧
   Γ.Has "lk_sf_ad_is_prop" (lkSfAdIsPropSpec sfCbAllocTcSpec S_ip sfCbFreeTcSpec) ∧
   Γ.Has "lk_sf_ad_is_def_eq" (lkSfAdIsDefEqSpec sfCbAllocTcSpec S_deq sfCbFreeTcSpec)) ∧
  (∀ xs m Q X, lkSfAdExprCbSpec sfCbAllocTcSpec S_chk sfCbFreeTcSpec 13#32 xs m Q X →
    Ψc pChk [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
  (∀ xs m Q X, lkSfAdExprCbSpec sfCbAllocTcSpec S_es sfCbFreeTcSpec 7#32 xs m Q X →
    Ψc pES [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
  (∀ xs m Q X, lkSfAdIsPropSpec sfCbAllocTcSpec S_ip sfCbFreeTcSpec xs m Q X →
    Ψc pIP [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
  (∀ xs m Q X, lkSfAdIsDefEqSpec sfCbAllocTcSpec S_deq sfCbFreeTcSpec xs m Q X →
    Ψc pDE [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)
end
private theorem lkTcFullCicH_all7_lift_t
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext Γ} {fl : Nat}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hLift : ∀ {fn : Fn} {rk k : Nat} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
      {X : XPost}, fn ∈ lkTcFullRecMod.fns → rk ≤ 6 → k ≤ fl →
      lkTcFullRecEnv Γext (kBudget M k rk 0) fn.name fn.as fn.rs xs m Q
        (fun _ _ _ _ => False) → Γ fn.name fn.as fn.rs xs m Q X) :
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH fl Γ := by
  have hfull := lkTcFullCicH_ind hmE hs hdI hdE fl
  refine ⟨fun hk hv hm hfp hSe hd heT => hLift (fn := lk_tc_whnf) (by mcoreT) (by decide) hk
      (hfull.lkWhnf_ok hk hv hm hfp hSe hd heT fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun hk hv hm hfp hSe hd hlc hpre => hLift (fn := lk_tc_infer) (by mcoreT) (by decide) hk
      (hfull.lkInfer_ok hk hv hm hfp hSe hd hlc hpre fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp =>
      hLift (fn := lk_tc_is_def_eq) (by mcoreT) (by decide) hk
        (hfull.lkIsDefEq_ok hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp
          fun _ H' _ hbr hm' h =>
            ⟨H', hbr, hm', fun h1 => h (by rw [h1]; decide) (by rw [h1]; decide)⟩),
    fun hk hv hm hfp hSe hd hdlp hΔ hLvlB => hLift (fn := lk_tc_check) (by mcoreT) (by decide) hk
      (hfull.lkCheck_ok hk hv hm hfp hSe hd hdlp hΔ hLvlB
        fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun {H S Fr k Δ lps _ _ x' _ _ _ _} hk hv hm hfp hSe hSs hd hBw hx heT =>
      let P (H' : LkHeapMap) (r : BitVec 64) : Prop := FreshOwnedH H H' S r ∧
        ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          InBound (u'.eval v) ∧ HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u')
      ⟨hLift (fn := lk_tc_ensure_sort_core) (by mcoreT) (by decide) hk
        (hfull.lkEnsureSortCore_ok (Q := fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
          invH H' Fr Δ lps k m' ∧ (r ≠ 0#64 → P H' r)) hk hv hm hfp hSe hSs hd hBw heT
          fun _ H' _ hbr hm' h => ⟨H', hbr, hm', fun hr =>
            let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := h hr
            ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩),
       hLift (fn := lk_tc_ensure_sort) (rk := 5) (by mcoreT) (by decide) (Nat.le_refl fl) (by
        have hWrap := hfull.ensureSort_ok (Q := fun (ok, r, _, ()) m' => ∃ H', BorrowStepH S H H' ∧
          invH H' Fr Δ lps k m' ∧ (ok = true → P H' r)) hk hv hm hfp hSe hSs hd hBw heT
          fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', fun hok =>
            let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := hr hok
            ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩
        have hpos := kBudget_pos M fl 5 0
        rw [show kBudget M fl 5 0 = (kBudget M fl 5 0 - 1) + 1 by omega]
        refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort)
          (by dsimp only [lkTcCoreRecFns]; mlistT) ?_
        dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec]
        have hLe : kBudget M k 4 0 ≤ kBudget M fl 5 0 - 1 := by
          have hm1 := sfTcSound_kBudget_mono (M := M) (rk := 4) hk; unfold kBudget at hm1 ⊢; omega
        exact fullWrapExpEH hs hLe lean__tc_ensure_sort (by mcoreT) _ rfl hm hfp
          (fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩) hWrap)⟩,
    fun hk hv hm hfp hSe hd hlc hpre => hLift (fn := lk_tc_is_prop) (by mcoreT) (by decide) hk
      (hfull.lkIsProp_ok hk hv hm hfp hSe hd hlc hpre
        fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)⟩
public section
section
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
include deps api hL2Sub
/-- Lift ALL `115/115` `lkTcFullRecMod.externs` from `sfTcCompiledExtEnv Ψ` directly into
`semAt (sfCanonΓ1b ...) (minFloor + sfTcNonRecDepth * stepCost)` (`0` `hL2`/`hL2Asm`!). -/
theorem sfTcCompiledExtEnv_115_le_semAt (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro))
    (hB5 : minFloor + sfTcNonRecDepth * stepCost ≤ maxB) {ex : Extern}
    (hex : ex ∈ lkTcFullRecMod.externs) {xs : Tup Val ex.as} {m : Mem 64} {Q : Post ex.rs}
    {X1 X2 : XPost} (h : sfTcCompiledExtEnv Ψ ex.name ex.as ex.rs xs m Q X1) :
    semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro)
      (minFloor + sfTcNonRecDepth * stepCost) ex.name ex.as ex.rs xs m Q X2 :=
  ((sfTcCompiledLiftCore deps api hL2Sub modeV ro hL1Le hΨM hΨLe).2.1 hB5).2 ex hex xs m Q X1 X2 h
/-- Lift finite-depth `lkTcFullRecEnv (sfTcCompiledExtEnv Ψ) n` directly into `sfCanonΓ2`
for `minFloor + (sfTcNonRecDepth + n) * stepCost ≤ maxB` (`0` `hL2`/`hL2Asm`/`hExt`!). -/
theorem lkTcFullRecEnv_compiled_le_sfCanonΓ2 (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro))
    {n : Nat} (hB : minFloor + (sfTcNonRecDepth + n) * stepCost ≤ maxB) {fn : Fn}
    (hfn : fn ∈ lkTcFullRecMod.fns) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hrec : lkTcFullRecEnv (sfTcCompiledExtEnv Ψ) n fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False)) :
    sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro fn.name fn.as fn.rs xs m Q X := by
  have hB' : minFloor + sfTcNonRecDepth * stepCost + n * stepCost ≤ maxB := by
    rw [Nat.add_mul] at hB; omega
  exact lkTcFullRecEnv_le_sfCanonΓ2 api hL2Sub modeV ro (Nat.le_add_right _ _)
    (fun ex hex _ _ _ _ he => sfTcCompiledExtEnv_115_le_semAt deps api hL2Sub modeV ro hL1Le
      hΨM hΨLe (by omega) hex he) hB' hfn hrec
/-- Lift finite-depth `lkTcFullRecEnv (sfTcCompiledExtEnv Ψ) n` directly into Pass-2
`sfCanonΓWithNb` for `minFloor + (sfTcNonRecDepth + n) * stepCost ≤ maxB` (`0` `hL2`/`hL2Asm`!).
-/
theorem lkTcFullRecEnv_compiled_le_sfCanonΓWithNb (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfCanonΨ1b L1Mod L2PlainMod semL2Plain true ro))
    {n : Nat} (hB : minFloor + (sfTcNonRecDepth + n) * stepCost ≤ maxB) {fn : Fn}
    (hfn : fn ∈ lkTcFullRecMod.fns) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hrec : lkTcFullRecEnv (sfTcCompiledExtEnv Ψ) n fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False)) :
    sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro
      fn.name fn.as fn.rs xs m Q X := by
  have hB' : minFloor + sfTcNonRecDepth * stepCost + n * stepCost ≤ maxB := by
    rw [Nat.add_mul] at hB; omega
  exact lkTcFullRecEnv_le_sfCanonΓWithNb api deps hL2Sub bins ro (Nat.le_add_right _ _)
    (fun ex hex _ _ _ _ he => sfTcCompiledExtEnv_115_le_semAt deps api hL2Sub true ro hL1Le
      hΨM hΨLe (by omega) hex he) hB' hfn hrec
end
/-- Direct finite-budget CIC soundness for ALL `7` compiled TypeChecker entry points
(`lk_tc_{whnf,infer,is_def_eq,check,ensure_sort_core,ensure_sort,is_prop}`) directly in `semL2 Γ₀`
whenever `B_ext + kBudget M fl 6 0 * stepCost ≤ maxB` (`0` `Env.ofModuleRec`, `0` open structures!).
-/
theorem lkTcBudgetStep_all7_semL2
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M}
    {semL2 : Env → Env} {extSigs : List SigEntry} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod extSigs stepCost minFloor maxB semAt)
    {Γ₀ : Env} {B_ext fl : Nat} (hFloor : minFloor ≤ B_ext)
    (hB : B_ext + kBudget M fl 6 0 * stepCost ≤ maxB) (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M (semAt Γ₀ B_ext))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH (semAt Γ₀ B_ext))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (semAt Γ₀ B_ext)) :
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH fl (semL2 Γ₀) := by
  have hBOf : ∀ {rk k : Nat}, rk ≤ 6 → k ≤ fl → B_ext + kBudget M k rk 0 * stepCost ≤ maxB := by
    intro rk k hrk hk; have hm1 := sfTcSound_kBudget_mono (M := M) (rk := rk) hk
    have h1 : kBudget M k rk 0 ≤ kBudget M fl 6 0 := by
      unfold kBudget at hm1 ⊢; have := Nat.mul_le_mul_right (M + 2) hrk; omega
    have := Nat.mul_le_mul_right stepCost h1; omega
  refine lkTcFullCicH_all7_lift_t hmE hs hdI hdE fun {fn rk k xs m Q X} hfn hrk hk hrec => ?_
  have hpos := kBudget_pos M k rk 0; have hB' := hBOf hrk hk
  have hKeq : kBudget M k rk 0 = (kBudget M k rk 0 - 1) + 1 := by omega
  have hSub : B_ext + kBudget M k rk 0 * stepCost - stepCost =
      B_ext + (kBudget M k rk 0 - 1) * stepCost := by
    have : kBudget M k rk 0 * stepCost = (kBudget M k rk 0 - 1) * stepCost + stepCost :=
      (congrArg (· * stepCost) hKeq).trans (Nat.succ_mul _ _)
    omega
  have hSc : stepCost ≤ B_ext + kBudget M k rk 0 * stepCost := by
    have := Nat.mul_le_mul_right stepCost hpos; omega
  refine api.hsem Γ₀ _ _ _ xs m Q X (api.hbmono Γ₀ _ maxB hB' _ _ _ xs m Q X
    (api.step (lkTcFullRecMod_fns_sub_l2 fn hfn) (by omega) hSc hB' ?_))
  rw [hSub]
  refine wp_mono (fun _ _ h => h) (fun _ _ _ _ hf => hf.elim) _ m (lkTcFullRecMod_step_wp
    (semAt Γ₀ (B_ext + (kBudget M k rk 0 - 1) * stepCost))
    (lkTcFullStepPrev (semAt Γ₀ B_ext) (kBudget M k rk 0 - 1)) ?_ fn hfn xs m Q _ (hKeq ▸ hrec))
  intro g as bs ys m0 P0 E0 hprev; rcases hprev with ⟨hsig, hbelow⟩ | ⟨hsig, he⟩
  · obtain ⟨f', hf', hE⟩ := List.mem_map.mp hsig
    have h1 : f'.name = g := congrArg Prod.fst hE
    have h2 : f'.as = as := congrArg (fun t => t.2.1) hE
    have h3 : f'.rs = bs := congrArg (fun t => t.2.2) hE; subst h1 h2 h3
    obtain ⟨i, hiLt, hiRec⟩ := (lkTcFullRecBelow_iff (semAt Γ₀ B_ext) _ _ _ _ _ _ _ _).mp hbelow
    have hiMul := Nat.mul_le_mul_right stepCost (Nat.lt_succ_iff.mp hiLt)
    have hj1 := Nat.mul_le_mul_right stepCost (Nat.sub_le (kBudget M k rk 0) 1)
    exact api.hbmono Γ₀ (B_ext + i * stepCost) _ (by omega) _ _ _ ys m0 P0 E0
      (lkTcFullRecEnv_le_semAt api hFloor (fun _ _ _ _ _ _ h => h) i (by omega) f' hf'
        _ _ _ _ hiRec)
  · exact api.hbmono Γ₀ B_ext _ (Nat.le_add_right _ _) _ _ _ ys m0 P0 E0 he
section
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
include deps api hL2Sub
/-- **Master `7/7` Compiled `lk_tc_*` CIC Functional Soundness in `sfCanonΓ2` & `sfCanonΓWithNb`:**
under `minFloor + sfTcSoundBudgetC M * (fl + 1) * stepCost ≤ maxB`, lifts ALL `7` compiled
TypeChecker entry points (`lk_tc_{whnf,infer,is_def_eq,check,ensure_sort_core,ensure_sort,is_prop}`)
from `sfTcCompiledExtEnv Ψ` DIRECTLY into BOTH `sfCanonΓ2` AND Pass-2 `sfCanonΓWithNb`! -/
theorem lkTcBudgetStep_compiled_all7_sfCanonΓ2_and_withNb
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M}
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfCanonΨ1b L1Mod L2PlainMod semL2Plain true ro))
    (fl : Nat) (hB : minFloor + sfTcSoundBudgetC M * (fl + 1) * stepCost ≤ maxB)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv Ψ)) :
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH fl
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro) ∧
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH fl
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
  have hBkOf : ∀ {rk k : Nat}, rk ≤ 6 → k ≤ fl →
      minFloor + (sfTcNonRecDepth + kBudget M k rk 0) * stepCost ≤ maxB := fun {rk k} hrk hk => by
    have ⟨_, hBk'⟩ := sfB5_of_budgetC_t hrk hB
    have := Nat.mul_le_mul_right stepCost (sfTcSound_kBudget_mono (M := M) (rk := rk) hk)
    rw [Nat.add_mul]; omega
  exact ⟨lkTcFullCicH_all7_lift_t hmE hs hdI hdE fun hfn hrk hk hrec =>
      lkTcFullRecEnv_compiled_le_sfCanonΓ2 deps api hL2Sub true ro hL1Le hΨM hΨLe (hBkOf hrk hk)
        hfn hrec,
    lkTcFullCicH_all7_lift_t hmE hs hdI hdE fun hfn hrk hk hrec =>
      lkTcFullRecEnv_compiled_le_sfCanonΓWithNb deps api hL2Sub bins ro hL1Le hΨM hΨLe
        (hBkOf hrk hk) hfn hrec⟩
/-- Lift real compiled `lk_sf_tc_err_to_ad_err`, `lk_sf_sync_ctx_env`, `lk_sf_alloc_tc`
(`sfCbAllocTcSpec`), and `lk_sf_free_tc` (`sfCbFreeTcSpec`) directly into `sfCanonΓ3aPre`
for `minFloor + 4 * stepCost ≤ maxB` (`0` `hL2`/`hL2Asm`!). -/
theorem sfCanonΓ3aPre_has_cb_alloc_free (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro))
    (hB4 : minFloor + 4 * stepCost ≤ maxB) :
    let Γ3aPre := sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
    Γ3aPre.Has "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec ∧
    Γ3aPre.Has "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) ∧
    Γ3aPre.Has "lk_sf_alloc_tc" sfCbAllocTcSpec ∧
    Γ3aPre.Has "lk_sf_free_tc" sfCbFreeTcSpec := by
  let sb : Sym → Bool := fun nm => nm == "lk_sf_tc_err_to_ad_err" ||
    nm == "lk_sf_sync_ctx_env" || nm == "lk_sf_alloc_tc" || nm == "lk_sf_free_tc"
  let ext : List SigEntry :=
    [("lk_tc_state_clear_caches", [i64], []), ("c0_mheap_malloc", [i64, i64], [i64]),
     ("lk_tc_init", [i64, i64, i32, i64, i64, i64], []), ("lk_tc_destroy", [i64], []),
     ("c0_mheap_free", [i64, i64], []), ("lk_inc", [i64], [])]
  let extNms := ["lk_tc_state_clear_caches", "c0_mheap_malloc", "lk_tc_init", "lk_tc_destroy",
    "c0_mheap_free", "lk_inc"]
  have hChkAll := sfCbHelper_checks_b; simp only [Bool.and_eq_true] at hChkAll
  have hCal := (sfTcCompiledLiftCore deps api hL2Sub modeV ro hL1Le hΨM hΨLe).2.2 hB4
  have hLift : ∀ f ∈ lkSfIndHelperSrc_fns, sb f.name = true → ∀ xs m Q X,
      sfMasterTcCbClosedEnv ro Ψ f.name f.as f.rs xs m Q (fun _ _ _ _ => False) →
      sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro f.name f.as f.rs xs m Q X := by
    unfold sfCanonΓ3aPre
    refine env_le_foldFnEnv_of_topo (ro := ro) (Ψ := Ψ) (Ψ' := sfBotCodeSpec)
      (Γ_src := sfMasterTcCbClosedEnv ro Ψ)
      (Γ_base := sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (extAllowed := ext) (sb := sb) (by unfold sfCanonΓ2; exact extendSemEnv_xFree _ _ _)
      lkSfIndHelperSrc_nodup_t (fun f hf => lkSfIndLayer_fns_wf f
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hf)))) ?_ ?_ ?_ ?_
    · intro g _ _ hmem
      have hgN : g ∈ extNms := by
        dsimp only [ext] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h | h <;> cases h <;> simp [extNms]
      have hd := List.all_eq_true.mp hChkAll.1.1.2 g hgN
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd; exact not_mem_of_cf_t hd.1.1
    · intro _ _ _ hmem _ _ _ hsrc
      have hE : ∀ {nm as bs xs m Q}, nm ∈ extNms →
          sfMasterTcCbClosedEnv ro Ψ nm as bs xs m Q (fun _ _ _ _ => False) →
          sfFullCompiledTcEnv Ψ nm as bs xs m Q (fun _ _ _ _ => False) := fun hm h => by
        have hd := List.all_eq_true.mp hChkAll.1.1.2 _ hm
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
        exact sfMasterClosed_on_cbExt_t (not_mem_of_cf_t hd.1.2) (not_mem_of_cf_t hd.2) h
      dsimp only [ext] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h <;> cases h
      · exact hCal.1 _ _ _ _ (hE (by simp [extNms]) hsrc)
      · exact hCal.2.1 _ _ _ _ (hE (by simp [extNms]) hsrc)
      · exact hCal.2.2.1 _ _ _ _ (hE (by simp [extNms]) hsrc)
      · exact hCal.2.2.2.1 _ _ _ _ (hE (by simp [extNms]) hsrc)
      · exact hCal.2.2.2.2.1 _ _ _ _ (hE (by simp [extNms]) hsrc)
      · exact hCal.2.2.2.2.2 _ _ _ _ (hE (by simp [extNms]) hsrc)
    · intro f hf hsb xs m Q hsrc
      obtain ⟨g, hg, hgnm, _, _, hwp⟩ := sfMasterTcCbEnv_sound ro Ψ hΨM _ _ _ xs m Q _ hsrc
      have hMemCb : f ∈ sfCbWrapperFns := by
        dsimp only [lkSfIndHelperSrc_fns] at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          first | (dsimp only [sfCbWrapperFns]; mlistT; done)
                | (exfalso; dsimp only [sb] at hsb; revert hsb; decide)
      have ⟨hDisjFull, hDisjRec, _, hndCb⟩ := sfCbWrapperFns_disjoint_fullTc
      have hgCb : g ∈ sfCbWrapperFns := by
        dsimp only [sfMasterTcCbMod] at hg; simp only [List.mem_append] at hg
        rcases hg with (hg1 | hg2) | hg3
        · exact hg1
        · exact (hDisjRec f hMemCb (hgnm ▸ List.mem_map_of_mem hg2)).elim
        · exact (hDisjFull f hMemCb (hgnm ▸ List.mem_map_of_mem hg3)).elim
      have hgf := sfEq_nodup_t hndCb hgCb hMemCb hgnm; subst hgf; exact hwp
    · intro i hi hsi
      have hStep := List.all_eq_true.mp hChkAll.1.1.1 i (List.mem_range.mpr hi)
      dsimp only [sb] at hsi
      simp only [List.getElem?_eq_getElem hi, hsi, ↓reduceIte, Bool.and_eq_true] at hStep
      exact ⟨Fn.callsOk_of_checkCallsOk hStep.2, fun hnf => by rw [hStep.1] at hnf; cases hnf⟩
  have hAll9 := sfMasterTcCbEnv_has_all9_wrappers ro Ψ sfMasterBotRemEnv
  have hM : ∀ f ∈ lkSfIndHelperSrc_fns, sb f.name = true → ∀ S,
      (∀ xs m Q X, S xs m Q X → S xs m Q (fun _ _ _ _ => False)) →
      (sfMasterTcCbClosedEnv ro Ψ).Has f.name S →
      (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has f.name S :=
    fun f hf hsb _ hX hS _ _ _ _ hs => hLift f hf hsb _ _ _ _ (hS _ _ _ _ (hX _ _ _ _ hs))
  exact ⟨hM lk_sf_tc_err_to_ad_err (by dsimp only [lkSfIndHelperSrc_fns]; mlistT) rfl _
      (fun _ _ _ _ h => h) hAll9.1,
    hM lk_sf_sync_ctx_env (by dsimp only [lkSfIndHelperSrc_fns]; mlistT) rfl _
      (fun _ _ _ _ h => h) hAll9.2.1,
    hM lk_sf_alloc_tc (by dsimp only [lkSfIndHelperSrc_fns]; mlistT) rfl _
      (fun _ _ _ _ h => h) hAll9.2.2.1,
    hM lk_sf_free_tc (by dsimp only [lkSfIndHelperSrc_fns]; mlistT) rfl _
      (fun _ _ _ _ h => h) hAll9.2.2.2.1⟩
/-- **Complete `4/4` `lk_sf_ad_*` Budget-Stepped Realization in `sfCanonΓ3bPre` & `sf3bAdCode`:**
lifts ALL `4` real compiled `lk_sf_ad_{check,ensure_sort,is_prop,is_def_eq}` callbacks directly
into `sfCanonΓ3bPre` AND `sf3bAdCode` (`0` `hL2`/`hL2Asm`!). -/
theorem sfBudgetStep_all4_ad_in_sf3bAdCode (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro))
    (M fl : Nat) (hB : minFloor + sfTcSoundBudgetC M * (fl + 1) * stepCost ≤ maxB)
    {pChk pES pIP pDE pAI : BitVec 64} (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI) :
    let K := kBudget M fl 6 0 + 1
    sfAd4SpecsAt (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pChk pES pIP pDE
      (fun xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K "lk_tc_check" t3 t1 xs m Q
        (fun _ _ _ _ => False))
      (fun xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K "lk_tc_ensure_sort" t3 t1 xs m Q
        (fun _ _ _ _ => False))
      (fun xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K "lk_tc_is_prop" t2 [i32] xs m Q
        (fun _ _ _ _ => False))
      (fun xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K "lk_tc_is_def_eq" t3 [i32] xs m Q
        (fun _ _ _ _ => False)) := by
  have hB4 : minFloor + 4 * stepCost ≤ maxB := by
    have ⟨h5, _⟩ := sfB5_of_budgetC_t (M := M) (fl := fl) (rk := 0) (by decide) hB
    have := Nat.mul_le_mul_right stepCost (by decide : 4 ≤ sfTcNonRecDepth); omega
  have hCb := sfCanonΓ3aPre_has_cb_alloc_free deps api hL2Sub modeV ro hL1Le hΨM hΨLe hB4
  have hDisj := sfCbHelper_checks_b; simp only [Bool.and_eq_true] at hDisj
  have hNP : ∀ nm, nm ∈ ["lk_sf_alloc_tc", "lk_sf_free_tc", "lk_sf_tc_err_to_ad_err", "lk_tc_check",
      "lk_tc_ensure_sort", "lk_tc_is_prop", "lk_tc_is_def_eq"] → nm ∉ sf3aPostFns.map Fn.name :=
    fun nm hm => not_mem_of_cf_t (by simpa using List.all_eq_true.mp hDisj.1.2 nm hm)
  have hNI : ∀ nm, nm ∈ ["lk_tc_check", "lk_tc_ensure_sort", "lk_tc_is_prop", "lk_tc_is_def_eq"] →
      nm ∉ lkSfIndHelperSrc_fns.map Fn.name :=
    fun nm hm => not_mem_of_cf_t (by simpa using List.all_eq_true.mp hDisj.2 nm hm)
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
  have hL2to3a : ∀ {fn : Fn}, fn ∈ lkTcFullRecMod.fns → fn.name ∉ sf3aPostFns.map Fn.name →
      fn.name ∉ lkSfIndHelperSrc_fns.map Fn.name →
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has fn.name
        (fun xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)
          fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) := by
    intro fn hfn hnp hni xs m Q X hbelow
    obtain ⟨j, hj, hrec⟩ := (lkTcFullRecBelow_iff (sfTcCompiledExtEnv Ψ) _ _ _ _ _ _ _ _).mp hbelow
    have ⟨_, hBk'⟩ := sfB5_of_budgetC_t (M := M) (fl := fl) (rk := 6) (by decide) hB
    have hBk : minFloor + (sfTcNonRecDepth + j) * stepCost ≤ maxB := by
      have := Nat.mul_le_mul_right stepCost (Nat.lt_succ_iff.mp hj); rw [Nat.add_mul]; omega
    unfold sfCanonΓ3a sfCanonΓ3aPre; rw [foldFnEnv_eq_of_not_mem hnp, foldFnEnv_eq_of_not_mem hni]
    exact lkTcFullRecEnv_compiled_le_sfCanonΓ2 deps api hL2Sub modeV ro hL1Le hΨM hΨLe hBk hfn hrec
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
  let Γr : Env := fun g a b xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ)
    (kBudget M fl 6 0 + 1) g a b xs m Q (fun _ _ _ _ => False)
  let p1 := [lk_sf_ad_check]; let p2 := [lk_sf_ad_check, lk_sf_ad_ensure_sort]
  let p3 := [lk_sf_ad_check, lk_sf_ad_ensure_sort, lk_sf_ad_is_prop]
  have hME : ∀ {fn : Fn}, fn ∈ lkTcCoreRecFns →
      (∀ Γ xs m Q1 X1 Q2 X2, lkTcCoreStepEnv Γ fn.name fn.as fn.rs xs m Q1 X1 →
        (∀ r m', Q1 r m' → Q2 r m') → lkTcCoreStepEnv Γ fn.name fn.as fn.rs xs m Q2 X2) →
      SpecMono (Γr fn.name fn.as fn.rs) := fun hc hs => lkTcFullRecBelow_core_mono_t hc hs
  have hT := fun pre (fn : Fn) hfn h1 h2 h3 =>
    hPre pre h1 (hL2to3a (fn := fn) hfn (hNP _ h2) (hNI _ h3))
  have hChk3b := hAdSplit [] [lk_sf_ad_ensure_sort, lk_sf_ad_is_prop, lk_sf_ad_is_def_eq]
    lk_sf_ad_check (lkSfAdExprCbSpec sfCbAllocTcSpec (Γr "lk_tc_check" t3 t1) sfCbFreeTcSpec 13#32)
    rfl (by decide) (fun _ _ _ hs => lk_sf_ad_check_wp _ sfCbAllocTcSpec_mono
      (hME (fn := lk_tc_check) (by dsimp only [lkTcCoreRecFns]; mlistT)
        fun _ _ _ _ X1 _ X2 h hi => cWrapExpE_mono_t (X1 := X1) (X2 := X2) h hi)
      sfCbFreeTcSpec_mono (hPre [] (by decide) hAl3a)
      (hT [] lk_tc_check (by mcoreT) (by decide) (by decide) (by decide))
      (hPre [] (by decide) hMp3a) (hPre [] (by decide) hFr3a) _ _ _ _ hs) fun _ _ _ _ _ h => h
  have hEs3b := hAdSplit p1 [lk_sf_ad_is_prop, lk_sf_ad_is_def_eq] lk_sf_ad_ensure_sort
    (lkSfAdExprCbSpec sfCbAllocTcSpec (Γr "lk_tc_ensure_sort" t3 t1) sfCbFreeTcSpec 7#32)
    rfl (by decide) (fun _ _ _ hs => lk_sf_ad_ensure_sort_wp _ sfCbAllocTcSpec_mono
      (hME (fn := lk_tc_ensure_sort) (by dsimp only [lkTcCoreRecFns]; mlistT)
        fun _ _ _ _ X1 _ X2 h hi => cWrapExpE_mono_t (X1 := X1) (X2 := X2) h hi)
      sfCbFreeTcSpec_mono (hPre p1 (by decide) hAl3a)
      (hT p1 lk_tc_ensure_sort (by mcoreT) (by decide) (by decide) (by decide))
      (hPre p1 (by decide) hMp3a) (hPre p1 (by decide) hFr3a) _ _ _ _ hs) fun _ _ _ _ _ h => h
  have hIp3b := hAdSplit p2 [lk_sf_ad_is_def_eq] lk_sf_ad_is_prop
    (lkSfAdIsPropSpec sfCbAllocTcSpec (Γr "lk_tc_is_prop" t2 [i32]) sfCbFreeTcSpec)
    rfl (by decide) (fun _ _ _ hs => lk_sf_ad_is_prop_wp _ sfCbAllocTcSpec_mono
      (hME (fn := lk_tc_is_prop) (by dsimp only [lkTcCoreRecFns]; mlistT)
        fun _ _ _ _ X1 _ X2 h hi => cWrapExpB_mono_t (X1 := X1) (X2 := X2) h hi)
      sfCbFreeTcSpec_mono (hPre p2 (by decide) hAl3a)
      (hT p2 lk_tc_is_prop (by mcoreT) (by decide) (by decide) (by decide))
      (hPre p2 (by decide) hMp3a) (hPre p2 (by decide) hFr3a) _ _ _ _ hs) fun _ _ _ _ _ h => h
  have hDeq3b := hAdSplit p3 [] lk_sf_ad_is_def_eq
    (lkSfAdIsDefEqSpec sfCbAllocTcSpec (Γr "lk_tc_is_def_eq" t3 [i32]) sfCbFreeTcSpec)
    rfl (by decide) (fun _ _ _ hs => lk_sf_ad_is_def_eq_wp _ sfCbAllocTcSpec_mono
      (hME (fn := lk_tc_is_def_eq) (by dsimp only [lkTcCoreRecFns]; mlistT)
        fun _ _ _ _ X1 _ X2 h hi => cWrapExpB_mono_t (X1 := X1) (X2 := X2) h hi)
      sfCbFreeTcSpec_mono (hPre p3 (by decide) hAl3a)
      (hT p3 lk_tc_is_def_eq (by mcoreT) (by decide) (by decide) (by decide))
      (hPre p3 (by decide) hMp3a) (hPre p3 (by decide) hFr3a) _ _ _ _ hs) fun _ _ _ _ _ h => h
  have hC := fun (f : Fn) (hf : f ∈ lkSfAdCbSrc_fns) {p S} (hp : ro.codeAddr f.name = some p)
      (hH : (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has f.name S)
      xs m Q X hs => sf3bAdCode_of_adCb modeV ro (f := f) hf hp (hH xs m Q X hs)
  exact ⟨⟨hChk3b, hEs3b, hIp3b, hDeq3b⟩,
    hC lk_sf_ad_check (by dsimp only [lkSfAdCbSrc_fns]; mlistT) hAd.1 hChk3b,
    hC lk_sf_ad_ensure_sort (by dsimp only [lkSfAdCbSrc_fns]; mlistT) hAd.2.1 hEs3b,
    hC lk_sf_ad_is_prop (by dsimp only [lkSfAdCbSrc_fns]; mlistT) hAd.2.2.1 hIp3b,
    hC lk_sf_ad_is_def_eq (by dsimp only [lkSfAdCbSrc_fns]; mlistT) hAd.2.2.2.1 hDeq3b⟩
/-- **Pass-2 `WithNb` `4/4` `lk_sf_ad_*` CIC Functional Soundness in `sfCanonΓWithNb` &
`sf3bAdCodeWithNb`:** jointly wires `lkTcFullCicH_ind` CIC soundness (`sfTcAll7CicIn` over
`lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)`) into ALL `4` compiled `lk_sf_ad_*`
callbacks directly inside `sfCanonΓWithNb` AND `sf3bAdCodeWithNb`! -/
theorem sfBudgetStep_all4_ad_cic_sound_in_withNb
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M}
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfCanonΨ1b L1Mod L2PlainMod semL2Plain true ro))
    (fl : Nat) (hB : minFloor + sfTcSoundBudgetC M * (fl + 1) * stepCost ≤ maxB)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE pAI : BitVec 64} (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI) :
    let K := kBudget M fl 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH fl Γrec ∧
    sfAd4SpecsAt (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" t3 t1) (Γrec "lk_tc_ensure_sort" t3 t1)
      (Γrec "lk_tc_is_prop" t2 [i32]) (Γrec "lk_tc_is_def_eq" t3 [i32]) := by
  have h3b := sfBudgetStep_all4_ad_in_sf3bAdCode deps api hL2Sub true ro hL1Le hΨM hΨLe M fl hB hAd
  have hLiftΓ : Env.le (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := fun g a b x m P E h =>
    sfCanonΓ_le_withNb deps bins ro g a b x m P E (sfCanonΓ_of_L3bPre deps true ro g a b x m P E h)
  have hLiftΨ := sf3bAdCode_le_sf3bAdCodeWithNb deps bins ro
  refine ⟨lkTcFullCicH_all7_lift_t hmE hs hdI hdE fun {fn rk k xs m Q _} _ hrk hk hrec =>
      (lkTcFullRecBelow_iff (sfTcCompiledExtEnv Ψ) _ _ _ _ _ _ _ _).mpr
        ⟨kBudget M k rk 0, by
          have hm1 := sfTcSound_kBudget_mono (M := M) (rk := rk) hk
          unfold kBudget at hm1 ⊢; have := Nat.mul_le_mul_right (M + 2) hrk; omega, hrec⟩,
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
#assert_std3 sfTcAll7CicIn
#assert_std3 sfAd4SpecsAt
#assert_std3 sfTcCompiledExtEnv_115_le_semAt
#assert_std3 lkTcFullRecEnv_compiled_le_sfCanonΓ2
#assert_std3 lkTcFullRecEnv_compiled_le_sfCanonΓWithNb
#assert_std3 lkTcBudgetStep_all7_semL2
#assert_std3 lkTcBudgetStep_compiled_all7_sfCanonΓ2_and_withNb
#assert_std3 sfCanonΓ3aPre_has_cb_alloc_free
#assert_std3 sfBudgetStep_all4_ad_in_sf3bAdCode
#assert_std3 sfBudgetStep_all4_ad_cic_sound_in_withNb
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundTop
