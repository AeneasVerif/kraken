/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqApp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqBind
import LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 19g: `lazy_delta_reduction_step` (`rk = 4`) &
`lazy_delta_reduction` (`rk = 6`) (`SingleFile/UnivV2Tc4Part2DefEqDelta`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. `v2_mTcUnfoldWhnfCore`: `mTcUnfoldWhnfCore` combining `hUnfold` + `v2Rank_lkWhnfCore`.
2. `v2Rank_lazyDeltaReductionStep` (`rk = 4`): `lean__tc_lazy_delta_reduction_step`.
3. `v2Rank_lazyDeltaReduction` (`rk = 6`): `lean__tc_lazy_delta_reduction`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqDelta

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec (AllocMap)
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.DefEq TypeChecker.Whnf TypeChecker.EngineProofs
open TypeChecker.EngineWpState2 (lkTcIsDeltaSpec)
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpDefEq TypeChecker.EngineWpDefEq2
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Model
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase (lkExprLC TcCastMeta)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH liveExprIn_lkExprGetAppFnSpec liveExprIn_lkObjTagSpec
  liveExprIn_const_ctorGet0 lkExprAppDecomp)
open UnivTcTotalTermBase (MsStep msStep_trans msStep_of_heapExt RcReachMs lkExprGetAppFn)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivMpzBoundLeBase (msTcFixedMem)
open UnivMpzBoundLeReach (liveExprIn_mask_iff msReach_to_liveHeapInv)
open UnivMpzBoundLePart4 (liveCInfoIn_mask_iff msReach_envFindLocal_spec)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (lkExprFVarsGenFresh v2TcLkEnvNonIndBound8 v2TcEnvNoKernelHookShadow)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2InferMeta (v2_mAdoptTcRes)
open UnivV2Tc4Part2Whnf
open UnivV2Tc4Part2DefEqLower
open UnivV2Tc4Part2DefEqMeta
open UnivV2Tc4Part2DefEqDead
open UnivV2Tc4Part2DefEqApp
open UnivV2Tc4Part2DefEqBind
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2DefEqDelta leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem mext_tag : Extern.mk "lk_obj_tag" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_get : Extern.mk "lk_ctor_get" [i64, i32] t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_dec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_isDelta : Extern.mk "lk_tc_is_delta" t2 t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_cinfoHints :
    Extern.mk "lk_cinfo_hints" t1 t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_cinfoName : Extern.mk "lk_cinfo_name" t1 t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_rhIsReg :
    Extern.mk "lk_rh_is_regular" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_rhCmp : Extern.mk "lk_rh_compare" t2 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_getAppFn :
    Extern.mk "lk_expr_get_app_fn" t1 t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_hasFvar :
    Extern.mk "lk_expr_has_fvar" t1 [i32] ∈ lkTcFullRecMod.externs := by mext

private theorem dl_supp_add1 {R_env R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : rcSupp (rcFull R_env R) q) : rcSupp (rcFull R_env (rcAdd1 R x)) q := by
  unfold rcSupp rcFull at h ⊢; unfold rcAdd1; split <;> omega

private theorem dl_msStep_drop_add1 {R_env R : BitVec 64 → Nat} {x : BitVec 64} {H0 H1 : LkHeapMap}
    (h : MsStep R_env (rcAdd1 R x) H0 H1) : MsStep R_env R H0 H1 :=
  h.anti (heapReach_mono_root fun _ hq => dl_supp_add1 hq)

private theorem dl_reach_add1_root {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x : BitVec 64} :
    RcReachMs R_env (rcAdd1 R x) H x :=
  TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)

private theorem dl_reach_weaken_add1 {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x p : BitVec 64}
    (h : RcReachMs R_env R H p) : RcReachMs R_env (rcAdd1 R x) H p :=
  heapReach_mono_root (fun _ hq => dl_supp_add1 hq) p h

private theorem dl_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := by
  rcases hm with ⟨H_sub, _, _, _, H_real, cs, R_pin, R_ext, _, ngPfx, _, _, _, hH, _,
    _, _, _, _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _⟩
  intro q hq
  have hqTot : rcSupp (fun p => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx p + R_ext p) +
      rcFull cfg.R_env R p) q := by unfold rcSupp at hq ⊢; dsimp only; omega
  rw [hH]; apply UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mpr
  rcases hLive q hqTot with h0 | hsc | ⟨o, ho⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root hqTot) ho⟩)

private theorem dl_wf {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwf, _⟩
  exact hwf

private theorem dl_callStep_of_msStep {cfg Δ fvSt dyn R H1 H2} (h : MsStep cfg.R_env R H1 H2) :
    v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H1 H2 :=
  ⟨fun _ _ h0 => h0, fun _ _ h0 _ => h0, h, rfl, rfl, rfl, rfl, rfl⟩

private theorem dl_callStep_drop_add1 {cfg Δ fvSt1 fvSt2 dyn1 dyn2 R x H1 H2}
    (h : v2SemCallStep cfg Δ fvSt1 fvSt2 dyn1 dyn2 (rcAdd1 R x) H1 H2) :
    v2SemCallStep cfg Δ fvSt1 fvSt2 dyn1 dyn2 R H1 H2 :=
  ⟨h.1, h.2.1, dl_msStep_drop_add1 h.2.2.1, h.2.2.2⟩

private theorem dl_dec1N_ok {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Γext nStep H R A F Δ k m cont}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (n : Nat) (hQ : cont m) :
    cDec1N (lkTcFullStepPrev Γext nStep) cfg.rt n cont m := by
  induction n with
  | zero => exact hQ
  | succ n ih =>
    dsimp only [cDec1N, cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_dec_scalar_ok hm fun _ _ => ih)

private theorem dl_isDelta_named_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i64]}
    (_hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ ci, (ci ≠ 0#64 → ∃ (dv : LkDefinitionVal) (nm : LkName) (us : List LkLevel),
      cfg.lkenv.find? nm = some (.defnInfo dv) ∧ dv.toConstantVal.name = nm ∧
      LiveCInfoIn H ci (.defnInfo dv) ∧ RcReachMs cfg.R_env R H ci ∧
      lkExprGetAppFn eE = .const nm us) → Q (ci, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_delta" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm
    (UnivTcFullAssemblyWpBase.sfAssemblyCore_extraCompiledSpecs Ψ).has_isDelta
  have hEnvNm : ∀ nm ci, cfg.lkenv.find? nm = some ci → ci.name = nm := by
    intro nm ci hfind
    rcases hm with ⟨_, _, _, mEnv, H_real, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmEnv,
      _, _, _, _, _, _, hwf, _⟩
    obtain ⟨_, entries, cap, len, tomb, ver, upGen, qi, tl, slots, _, _, _, _, h1, h2, _⟩ :=
      hmEnv.1.1
    obtain ⟨ent, hent, hst1, hnmL, _, hciL⟩ := h2 nm ci hfind
    obtain ⟨_, _, nm0, ci0, hnm0, _, hci0, hciNm0, hfind0⟩ := h1 ent hent hst1
    have hnmEq : nm = nm0 := lkName_realizes_det (lkHeapWf_twoZoneWf hwf) hnmL hnm0
    subst hnmEq; rw [hfind] at hfind0; injection hfind0 with hciEq; subst hciEq; exact hciNm0
  rcases hm.to_memSafe with ⟨H0, hm0, hH0⟩
  have he0 : LiveExprIn H0 e eE := liveExprIn_mask_iff.mp (hH0 ▸ he)
  have hinv := msReach_to_liveHeapInv hm0
  have hptrs : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆ R0) m := by
    rcases hm0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hptrs⟩ := hptrs
  dsimp only [lkTcIsDeltaSpec]
  refine liveExprIn_lkExprGetAppFnSpec hinv he0 fun hdP hhd => ?_
  refine liveExprIn_lkObjTagSpec hinv hhd ?_; dsimp only
  cases hdec : (lkExprAppDecomp eE).1 with
  | const nm ls =>
    rw [hdec] at hhd
    have h4 : BitVec.ofNat 32 (UnivTcDefEqDeltaWpBase.lkExprTag (LkExpr.const nm ls)) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
    refine ⟨cfg.st, cfg.envP, _, by fperm hptrs, ?_⟩
    rw [ite_eq_right cfg.envPNe]
    refine ⟨cfg.rt, cfg.pool, _, hptrs, ?_⟩
    refine liveExprIn_const_ctorGet0 hinv hhd fun nmP hnm => ?_
    dsimp only [TypeChecker.EngineWpState.lkCps, UnivTcCicEnvWpBase.lkSfEnvFindRtLocalSpec]
    refine msReach_envFindLocal_spec hm0 ⟨_, by fperm hptrs⟩ hnm fun ci hci => ?_; dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]; exact hQ 0#64 fun h => absurd rfl h
    · rw [ite_eq_right hci0]
      obtain ⟨ciV, hciLive, hRci, _, hfind⟩ := hci hci0
      dsimp only [lkCinfoHasValueSpec, lkObjTagSpec]
      cases ciV with
      | defnInfo dv =>
        rcases hciLive with ⟨vp, hcCi, hdv⟩
        obtain ⟨hdr, _, htag, _, _, hmHdr⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv hcCi
        rw [ite_eq_right (by simp [hcCi.2.1])]
        refine ⟨hdr, _, by fperm hmHdr, ?_⟩
        have ht1 : hdr.tag.setWidth 32 = 1#32 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]; exact htag
        rw [ite_eq_left ht1, ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
        refine UnivTcDefEqDeltaWpBase.liveExprIn_const_ctorGet1 hinv hhd fun usP hus => ?_
        refine ⟨ls.length, UnivTcDefEqDeltaWpBase.liveList_lkListChainAt hinv hus, ?_⟩
        refine UnivTcDefEqDeltaWpBase.liveCInfoIn_lkCinfoNumLParamsSpec hinv
          (ci := .defnInfo dv) ⟨vp, hcCi, hdv⟩ ?_
        by_cases hlen : BitVec.ofNat 64 ls.length ≠
            BitVec.ofNat 64 (LkConstInfo.defnInfo dv).toConstantVal.levelParams.length
        · rw [ite_eq_left hlen]; exact hQ 0#64 fun h => absurd rfl h
        · rw [ite_eq_right hlen]
          refine hQ ci fun _ => ⟨dv, nm, ls, hfind, hEnvNm nm (.defnInfo dv) hfind,
            hH0 ▸ liveCInfoIn_mask_iff.mpr ⟨vp, hcCi, hdv⟩,
            hH0 ▸ UnivMpzBoundLeReach.rcReachMs_mask_iff.mpr hRci, ?_⟩
          have hEqFn : ∀ x : LkExpr, lkExprGetAppFn x = (lkExprAppDecomp x).1 := by
            intro x; induction x with
            | app f a ihf _ =>
              simp only [lkExprGetAppFn, lkExprAppDecomp]; exact ihf
            | _ => rfl
          rw [hEqFn, hdec]
      | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
        rcases hciLive with ⟨vp, hcCi, _⟩
        obtain ⟨hdr, _, htag, _, _, hmHdr⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv hcCi
        rw [ite_eq_right (by simp [hcCi.2.1])]
        refine ⟨hdr, _, by fperm hmHdr, ?_⟩
        have htNe : hdr.tag.setWidth 32 ≠ 1#32 := by
          intro h; have htn := congrArg BitVec.toNat h
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega), htag] at htn
          cases htn
        simp only [htNe, ↓reduceIte, ne_eq, not_true_eq_false]
        split <;> exact hQ 0#64 fun h => absurd rfl h
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ 0#64 fun h => absurd rfl h
    · rename_i hEq; dsimp only [UnivTcDefEqDeltaWpBase.lkExprTag] at hEq
      exact absurd hEq (by decide)

public section

/-! ## 1. `v2_mTcUnfoldWhnfCore` -/

theorem v2_mTcUnfoldWhnfCore {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl nStep}
    (_G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (_hvPos : ∀ i < lps.length, 1 ≤ v i) (_hcl : env.Closed)
    (_hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (_hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (_hAccel : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (hUnfold : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
          (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
          (∀ u, xE = .sort u → False) ∧
          (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
          (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
            CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
            TrExprS env cfg.lkenv lps Δ1 xE e1' →
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              cfg.lkenv lps v Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                cfg.lkenv lps v Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e eE m}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hk : k ≤ fl) (hnStep : kBudget 0 k 2 0 ≤ nStep)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hInv : v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
      v2Sort7Type lps v eE ∧ LiveExprIn H e eE ∧ RcReachMs cfg.R_env R H e ∧
      lkExprLC eE ∧ tcNoLitProjMData eE = true ∧
      ∃ e' A_ty, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lps.length v Δ.toVCtx e' A_ty)
    (hErr : ∀ ec fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      onErr ec m')
    (hOk : ∀ w wE fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R w) A F Δ k m' →
      LiveExprIn H' w wE →
      v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE wE →
      onOk w m') :
    mTcUnfoldWhnfCore (lkTcFullStepPrev Γext nStep) cfg.rt cfg.tc e onErr onOk m := by
  rcases hInv with ⟨hFv, hCp, hS7, he, hRe, hlc, hNo, e', A_ty, htr, hcb, hT⟩
  dsimp only [mTcUnfoldWhnfCore, cCall1]
  have hExtU : Extern.mk "lk_tc_unfold_definition" t2 t1 ∈ lkTcFullRecMod.externs := by mext
  refine cCall_fullRec_ext hExtU
    (hUnfold hm he hRe hlc hNo fun rawU H1 m1 dyn1 hst1 hdy1 hm1 hu => ?_)
  dsimp only
  have hStep01 : v2SemCallStep cfg Δ fvSt fvSt dyn dyn1 R H H1 :=
    ⟨fun _ _ h => h, fun _ _ h _ => h, hst1,
     hdy1.1, hdy1.2.1, hdy1.2.2.2.1, hdy1.2.2.2.2.1, hdy1.2.2.2.2.2.1⟩
  refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm1
    (fun ec H2 m2 dyn2 hst2 hdy2 hm2 =>
      hErr ec fvSt dyn2 H2 m2
        (v2SemCallStep_trans (v2Sem_to_noDangling hm) (dl_live_full hm) hStep01
          ⟨fun _ _ h => h, fun _ _ h _ => h, hst2,
           hdy2.1, hdy2.2.1, hdy2.2.2.2.1, hdy2.2.2.2.2.1, hdy2.2.2.2.2.2.1⟩)
        hFv hm2)
    fun huNe hm1' => ?_
  obtain ⟨uE, huL, huFv, huNotSort, huS7, huS6, huTy⟩ := hu huNe
  have hwf1 := dl_wf hm1'
  obtain ⟨u', hlcU, hNoU, htrU, hcbU, hdeqU⟩ := huTy Δ e' A_ty hwf1 htr hcb hT
  have huRel : v2SemWhnfRel bud env cfg.lkenv lps v fvSt eE uE :=
    ⟨hNoU, hlcU, fun S _ hIn id hid => hIn id (huFv id hid),
     fun u hEq => False.elim (huNotSort u hEq),
     fun _ => huS7, fun _ => huS6,
     fun Δ1 e1' T1 hwfD _ htr1 hcb1 hT1 =>
       let ⟨r', _, _, htrR, hcbR, hdeqR⟩ := huTy Δ1 e1' T1 hwfD htr1 hcb1 hT1
       ⟨r', htrR, hcbR, hdeqR⟩⟩
  have hWcMem : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn hnStep hWcMem
    (v2Rank_lkWhnfCore (extInv := extInv) hClean extMono ih hk hm1' hFv hCp
      (v2Sort7OrBareSort_of_sort7 (huS7 hS7))
      huL dl_reach_add1_root hlcU hNoU
      (Or.inl ⟨u', A_ty, htrU, hcbU, .trans (.symm hdeqU) hdeqU⟩)
      fun rawW fvSt2 dyn2 H2 m2 hst2 hFv2 hm2 hokW => ?_)
  dsimp only
  have hStep02 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (dl_live_full hm) hStep01
    (dl_callStep_drop_add1 hst2)
  refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm2
    (fun ec H3 m3 dyn3 hst3 hdy3 hm3 => by
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3)
        (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed fun _ H4 m4 hst4 hm4 hD4 =>
          hErr ec fvSt2 dyn3 H4 m4
            (v2SemCallStep_trans (v2Sem_to_noDangling hm) (dl_live_full hm) hStep02
              ⟨fun _ _ h => h, fun _ _ h _ => h,
               msStep_trans (v2Sem_to_noDangling hm2)
                 (fun q hq => dl_live_full hm2 q (by
                   by_cases h0 : rawW = 0#64
                   · rw [ite_eq_left h0]
                     unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega
                   · rw [ite_eq_right h0]
                     unfold rcSupp rcFull at hq ⊢; unfold rcAdd1
                     split <;> (try split) <;> omega))
                 (dl_msStep_drop_add1 hst3) hst4,
               hdy3.1, hdy3.2.1, hdy3.2.2.2.1, hdy3.2.2.2.2.1, hdy3.2.2.2.2.2.1⟩)
            hFv2 (hm4 hD4)))
    fun hwNe hm2' => ?_
  obtain ⟨wE, hwL, hwRel⟩ := hokW hwNe
  have hRswap : rcAdd1 (rcAdd1 R rawU) rawW = rcAdd1 (rcAdd1 R rawW) rawU := by
    funext p; unfold rcAdd1; omega
  have hm2s : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt2 dyn2
      H2 (rcAdd1 (rcAdd1 R rawW) rawU) A F Δ k m2 := hRswap ▸ hm2'
  dsimp only [cDec]
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm2s)
    (v2Sem_dec_ok (extInv := extInv) hm2s extMono extFramed fun _ H3 m3 hst3 hm3 hD3 => ?_)
  have hwL3 : LiveExprIn H3 rawW wE :=
    liveExprIn_mono_on hst3 (heapClosed_reach H2 _) dl_reach_add1_root hwL
  exact hOk rawW wE fvSt2 dyn2 H3 m3
    (v2SemCallStep_trans (v2Sem_to_noDangling hm) (dl_live_full hm) hStep02
      (dl_callStep_of_msStep (dl_msStep_drop_add1 hst3)))
    hFv2 (hm3 hD3) hwL3 (v2SemWhnfRel_trans (v2SemWhnfRel_mono_fvSt hst2.1 huRel) hwRel)

/-! ## 2. Rank 4 (`lean__tc_lazy_delta_reduction_step`) -/

end

section

variable {ro : RoState} {Ψ : CodeSpecEnv} {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg}
  {rawBase : AllocMap}
  {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
  {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
  {pfx0 : LkName} {ng0 : Nat} {Γext : Env} {fl : Nat}
  (G : V2NonIndGEnvState boundedHierarchy8 bud env)
  (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
  (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
  (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
  (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
  (hM0 : cfg.M = 0)
  (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
    e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
    ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
      sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
        (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
      Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
  (hAccel : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
    cfg.hooks ≠ 0#64 →
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
    LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
    (∀ m' dyn',
      dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
        H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
    Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
  (hUnfold : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
    LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
    lkExprLC xE → tcNoLitProjMData xE = true →
    (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
      dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
      dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
      dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
        H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
        (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
        (∀ u, xE = .sort u → False) ∧
        (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
        (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
        ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
          CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
          TrExprS env cfg.lkenv lps Δ1 xE e1' →
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            cfg.lkenv lps v Δ1 xE e1' →
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δ1.toVCtx e1' T1 →
          ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
            TrExprS env cfg.lkenv lps Δ1 rE r' ∧
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              cfg.lkenv lps v Δ1 rE r' ∧
            IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ1.toVCtx e1' r' T1) →
      Q0 (r, ()) m') →
    Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
  (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
    extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
  (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
  (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)

include G hmE hvPos hcl hLkNi hM0 hClean extMono extFramed ih

private theorem dl_deltaStep_quick
    {fvSt dyn H R A F Δ k a b aE bE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 (rcAdd1 R a) b) A F Δ k m)
    (hInv : v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
      v2Sort7OrBareSort lps v aE ∧ v2Sort7OrBareSort lps v bE ∧
      LiveExprIn H a aE ∧ LiveExprIn H b bE ∧
      lkExprLC aE ∧ lkExprLC bE ∧
      tcNoLitProjMData aE = true ∧ tcNoLitProjMData bE = true ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ aE bE)
    (hRet : ∀ {fvSt' dyn' H' m'} st err,
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' (rcAdd1 (rcAdd1 R a) b) H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAdd1 R a) b) A F Δ k m' →
      (err = 0#32 → st = 2#32 → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' aE bE) →
      cDec1N (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 4
        (fun m'' => Q (a, b, st, err, ()) m'') m') :
    leanTcDeltaStepQuick (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt cfg.tc a b Q m := by
  rcases hInv with ⟨hFv, hCp, hS7A, hS7B, haL, hbL, hlcA, hlcB, hNoA, hNoB, hPreAB⟩
  dsimp only [leanTcDeltaStepQuick]
  have hQMem : lean__tc_quick_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 3 0) (by simp [kBudget]) hQMem
    (v2Rank_quickIsDefEq (extInv := extInv) G hmE hvPos hcl hLkNi hM0 hClean extMono extFramed
      ih hk hm
      ⟨hFv, hCp, Or.inl ⟨hS7A, hS7B⟩, haL, dl_reach_weaken_add1 dl_reach_add1_root,
       hbL, dl_reach_add1_root, hlcA, hlcB, hNoA, hNoB, hPreAB⟩
      fun okQ q errQ fvSt2 dyn2 H2 m2 hst2 hFv2 hm2 hokQ _ => ?_)
  dsimp only
  cases okQ
  · simp only [↓reduceIte]
    exact hRet 4#32 errQ hst2 hFv2 hm2 fun _ h2 => absurd h2 (by decide)
  simp only [Bool.true_eq_false, ↓reduceIte]
  by_cases hq1 : q = 1#32
  · rw [ite_eq_left hq1]
    exact hRet 2#32 0#32 hst2 hFv2 hm2 fun _ _ => hokQ rfl hq1
  rw [ite_eq_right hq1]
  by_cases hq0 : q = 0#32
  · rw [ite_eq_left hq0]
    exact hRet 3#32 0#32 hst2 hFv2 hm2 fun _ h2 => absurd h2 (by decide)
  rw [ite_eq_right hq0]
  exact hRet 0#32 0#32 hst2 hFv2 hm2 fun _ h2 => absurd h2 (by decide)

include hNoSh hAccel hUnfold

private theorem dl_deltaStep_unfoldBoth
    {fvSt dyn H R A F Δ k p0 p1 tE sE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 (rcAdd1 R p0) p1) A F Δ k m)
    (hInv : v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
      v2Sort7OrBareSort lps v tE ∧ v2Sort7OrBareSort lps v sE ∧
      LiveExprIn H p0 tE ∧ LiveExprIn H p1 sE ∧
      lkExprLC tE ∧ lkExprLC sE ∧
      tcNoLitProjMData tE = true ∧ tcNoLitProjMData sE = true ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ tE sE ∧
      (∀ u, tE ≠ .sort u) ∧ (∀ u, sE ≠ .sort u))
    (hRetD : ∀ {fvSt' dyn' H' m'} a b st err,
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAdd1 R a) b) A F Δ k m' →
      (err = 0#32 → ∃ aE bE, LiveExprIn H' a aE ∧ LiveExprIn H' b bE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' tE aE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' sE bE ∧
        (st = 2#32 → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE)) →
      cDec1N (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 4
        (fun m'' => Q (a, b, st, err, ()) m'') m') :
    mTcUnfoldWhnfCore (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt cfg.tc p0
      (fun ec => cDec1N (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 4
        (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
      (fun wt => cDec (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt p0
        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 1#64
          (mTcUnfoldWhnfCore (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt cfg.tc p1
            (fun ec => cDec1N (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 4
              (fun m' => Q (wt, p1, 4#32, ec, ()) m'))
            (fun ws => cDec (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt p1
              (cDec (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 1#64
                (leanTcDeltaStepQuick (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1))
                  cfg.rt cfg.tc wt ws Q)))))) m := by
  rcases hInv with ⟨hFv, hCp, hS7T, hS7S, htL, hsL, hlcT, hlcS, hNoT, hNoS, hPre,
    hNotSortT, hNotSortS⟩
  have hS7T' : v2Sort7Type lps v tE := by
    rcases hS7T with h | ⟨u0, hEq⟩; exact h; exact absurd hEq (hNotSortT u0)
  have hS7S' : v2Sort7Type lps v sE := by
    rcases hS7S with h | ⟨u0, hEq⟩; exact h; exact absurd hEq (hNotSortS u0)
  have hTyT : ∃ e' A_ty, TrExprS env cfg.lkenv lps Δ tE e' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ tE e' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx e' A_ty := by
    rcases v2DefEqPre_to_whnfPre_l hPre with h | ⟨u0, hEq⟩
    · exact h
    · exact absurd hEq (hNotSortT u0)
  have hTyS : ∃ e' A_ty, TrExprS env cfg.lkenv lps Δ sE e' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ sE e' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx e' A_ty := by
    rcases v2DefEqPre_to_whnfPre_r hPre with h | ⟨u0, hEq⟩
    · exact h
    · exact absurd hEq (hNotSortS u0)
  have hRp0 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R p0) p1) H p0 :=
    dl_reach_weaken_add1 dl_reach_add1_root
  have hRp1 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R p0) p1) H p1 := dl_reach_add1_root
  have hLiveR : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q :=
    fun q hq => dl_live_full hm q (dl_supp_add1 (dl_supp_add1 hq))
  refine v2_mTcUnfoldWhnfCore (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
    extMono extFramed ih hk (by simp [kBudget]) hm ⟨hFv, hCp, hS7T', htL, hRp0, hlcT, hNoT, hTyT⟩
    (fun ec fvSt2 dyn2 H2 m2 hst2 hFv2 hm2 =>
      hRetD p0 p1 4#32 ec (dl_callStep_drop_add1 (dl_callStep_drop_add1 hst2)) hFv2 hm2 fun _ =>
        ⟨tE, sE, liveExprIn_mono_on hst2.2.2.1 (heapClosed_reach H _) hRp0 htL,
         liveExprIn_mono_on hst2.2.2.1 (heapClosed_reach H _) hRp1 hsL,
         v2SemWhnfRel_refl hNoT hlcT, v2SemWhnfRel_refl hNoS hlcS,
         fun h => absurd h (by decide)⟩)
    fun wt wtE fvSt2 dyn2 H2 m2 hst2 hFv2 hm2 hwtL hwtRel => ?_
  have hRswap : rcAdd1 (rcAdd1 (rcAdd1 R p0) p1) wt = rcAdd1 (rcAdd1 (rcAdd1 R wt) p1) p0 := by
    funext q; unfold rcAdd1; omega
  have hm2s : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt2 dyn2
      H2 (rcAdd1 (rcAdd1 (rcAdd1 R wt) p1) p0) A F Δ k m2 := hRswap ▸ hm2
  dsimp only [cDec]
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm2s)
    (v2Sem_dec_ok (extInv := extInv) hm2s extMono extFramed fun _ H3 m3 hst3 hm3 hD3 => ?_)
  have hm3' := hm3 hD3
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3')
    (v2Sem_dec_scalar_ok hm3' fun _ _ => ?_)
  have hst03 := v2SemCallStep_trans (v2Sem_to_noDangling hm) hLiveR
    (dl_callStep_drop_add1 (dl_callStep_drop_add1 hst2))
    (dl_callStep_of_msStep (dl_msStep_drop_add1 (dl_msStep_drop_add1 hst3)))
  have hwtL3 : LiveExprIn H3 wt wtE :=
    liveExprIn_mono_on hst3 (heapClosed_reach H2 _)
      (dl_reach_weaken_add1 dl_reach_add1_root) hwtL
  have hsL2 : LiveExprIn H2 p1 sE :=
    liveExprIn_mono_on hst2.2.2.1 (heapClosed_reach H _) hRp1 hsL
  have hsL3 : LiveExprIn H3 p1 sE :=
    liveExprIn_mono_on hst3 (heapClosed_reach H2 _) dl_reach_add1_root hsL2
  have hCp2 := v2CtxCompatCastB_of_callStep hst2 hCp
  refine v2_mTcUnfoldWhnfCore (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
    extMono extFramed ih hk (by simp [kBudget]) hm3'
    ⟨hFv2, hCp2, hS7S', hsL3, dl_reach_add1_root, hlcS, hNoS, hTyS⟩
    (fun ec fvSt4 dyn4 H4 m4 hst4 hFv4 hm4 =>
      hRetD wt p1 4#32 ec
        (v2SemCallStep_trans (v2Sem_to_noDangling hm) hLiveR hst03
          (dl_callStep_drop_add1 (dl_callStep_drop_add1 hst4)))
        hFv4 hm4 fun _ =>
        ⟨wtE, sE, liveExprIn_mono_on hst4.2.2.1 (heapClosed_reach H3 _)
          (dl_reach_weaken_add1 dl_reach_add1_root) hwtL3,
         liveExprIn_mono_on hst4.2.2.1 (heapClosed_reach H3 _) dl_reach_add1_root hsL3,
         v2SemWhnfRel_mono_fvSt hst4.1 hwtRel, v2SemWhnfRel_refl hNoS hlcS,
         fun h => absurd h (by decide)⟩)
    fun ws wsE fvSt4 dyn4 H4 m4 hst4 hFv4 hm4 hwsL hwsRel => ?_
  have hRswap4 : rcAdd1 (rcAdd1 (rcAdd1 R wt) p1) ws = rcAdd1 (rcAdd1 (rcAdd1 R wt) ws) p1 := by
    funext q; unfold rcAdd1; omega
  have hm4s : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn4
      H4 (rcAdd1 (rcAdd1 (rcAdd1 R wt) ws) p1) A F Δ k m4 := hRswap4 ▸ hm4
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4s)
    (v2Sem_dec_ok (extInv := extInv) hm4s extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
  have hm5' := hm5 hD5
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5')
    (v2Sem_dec_scalar_ok hm5' fun _ _ => ?_)
  have hst05 := v2SemCallStep_trans (v2Sem_to_noDangling hm) hLiveR hst03
    (v2SemCallStep_trans (v2Sem_to_noDangling hm3')
      (fun q hq => dl_live_full hm3' q (dl_supp_add1 (dl_supp_add1 hq)))
      (dl_callStep_drop_add1 (dl_callStep_drop_add1 hst4))
      (dl_callStep_of_msStep (dl_msStep_drop_add1 (dl_msStep_drop_add1 hst5))))
  have hwtL4 : LiveExprIn H4 wt wtE :=
    liveExprIn_mono_on hst4.2.2.1 (heapClosed_reach H3 _)
      (dl_reach_weaken_add1 dl_reach_add1_root) hwtL3
  have hwtL5 : LiveExprIn H5 wt wtE :=
    liveExprIn_mono_on hst5 (heapClosed_reach H4 _)
      (dl_reach_weaken_add1 dl_reach_add1_root) hwtL4
  have hwsL5 : LiveExprIn H5 ws wsE :=
    liveExprIn_mono_on hst5 (heapClosed_reach H4 _) dl_reach_add1_root hwsL
  have hwtRel4 := v2SemWhnfRel_mono_fvSt hst4.1 hwtRel
  have hCp5 := v2CtxCompatCastB_of_callStep hst05 hCp
  have hwf5 := dl_wf hm5'
  have hPre5 := v2DefEqPre_of_whnf_r hwf5 hCp5 hwsRel
    (v2DefEqPre_of_whnf_l hwf5 hCp5 hwtRel4 hPre)
  exact dl_deltaStep_quick (extInv := extInv) G hmE hvPos hcl hLkNi hM0 hClean extMono
    extFramed ih hk hm5'
    ⟨hFv4, hCp5, v2Sort7OrBareSort_of_sort7 (hwtRel4.2.2.2.2.1 (fun _ => hFv4) hS7T'),
     v2Sort7OrBareSort_of_sort7 (hwsRel.2.2.2.2.1 (fun _ => hFv4) hS7S'),
     hwtL5, hwsL5, hwtRel4.2.1, hwsRel.2.1, hwtRel4.1, hwsRel.1, hPre5⟩
    fun st err hst6 hFv6 hm6 hSt2 =>
      hRetD wt ws st err
        (v2SemCallStep_trans (v2Sem_to_noDangling hm) hLiveR hst05
          (dl_callStep_drop_add1 (dl_callStep_drop_add1 hst6)))
        hFv6 hm6 fun herr =>
          ⟨wtE, wsE,
           liveExprIn_mono_on hst6.2.2.1 (heapClosed_reach H5 _)
             (dl_reach_weaken_add1 dl_reach_add1_root) hwtL5,
           liveExprIn_mono_on hst6.2.2.1 (heapClosed_reach H5 _) dl_reach_add1_root hwsL5,
           v2SemWhnfRel_mono_fvSt hst6.1 hwtRel4, v2SemWhnfRel_mono_fvSt hst6.1 hwsRel,
           fun h2 => v2SemDefEqRel_of_whnf_l (v2SemWhnfRel_mono_fvSt hst6.1 hwtRel4)
             (v2SemDefEqRel_of_whnf_r (v2SemWhnfRel_mono_fvSt hst6.1 hwsRel) (hSt2 herr h2))⟩

include hConst

private theorem dl_deltaStep_eqHints
    {fvSt dyn H R A F Δ k p0 p1 dt ds dvT dvS nmT nmS usT usS tE sE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 (rcAdd1 R p0) p1) A F Δ k m)
    (hInv : v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
      v2Sort7OrBareSort lps v tE ∧ v2Sort7OrBareSort lps v sE ∧
      LiveExprIn H p0 tE ∧ LiveExprIn H p1 sE ∧
      lkExprLC tE ∧ lkExprLC sE ∧
      tcNoLitProjMData tE = true ∧ tcNoLitProjMData sE = true ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ tE sE ∧
      dvT.toConstantVal.name = nmT ∧ dvS.toConstantVal.name = nmS ∧
      LiveCInfoIn H dt (.defnInfo dvT) ∧ LiveCInfoIn H ds (.defnInfo dvS) ∧
      lkExprGetAppFn tE = .const nmT usT ∧ lkExprGetAppFn sE = .const nmS usS)
    (hRetD : ∀ {fvSt' dyn' H' m'} a b st err,
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAdd1 R a) b) A F Δ k m' →
      (err = 0#32 → ∃ aE bE, LiveExprIn H' a aE ∧ LiveExprIn H' b bE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' tE aE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' sE bE ∧
        (st = 2#32 → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE)) →
      cDec1N (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 4
        (fun m'' => Q (a, b, st, err, ()) m'') m') :
    leanTcDeltaStepEqHints (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1))
      cfg.rt cfg.tc cfg.st cfg.pool dt ds p0 p1 Q m := by
  rcases hInv with ⟨hFv, hCp, hS7T, hS7S, htL, hsL, hlcT, hlcS, hNoT, hNoS, hPre,
    hdvNmT, hdvNmS, hdtL, hdsL, hfnT, hfnS⟩
  have hRp0 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R p0) p1) H p0 :=
    dl_reach_weaken_add1 dl_reach_add1_root
  have hRp1 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R p0) p1) H p1 := dl_reach_add1_root
  have hNotSortT : ∀ u, tE ≠ .sort u := fun u hEq => by
    rw [hEq] at hfnT; simp [lkExprGetAppFn] at hfnT
  have hNotSortS : ∀ u, sE ≠ .sort u := fun u hEq => by
    rw [hEq] at hfnS; simp [lkExprGetAppFn] at hfnS
  have hUnfoldBoth : ∀ {fvSt1 dyn1 H1 m1},
      v2SemCallStep cfg Δ fvSt fvSt1 dyn dyn1 (rcAdd1 (rcAdd1 R p0) p1) H H1 →
      v2FvStSort7 lps v fvSt1 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
        H1 (rcAdd1 (rcAdd1 R p0) p1) A F Δ k m1 →
      mTcUnfoldWhnfCore (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt cfg.tc p0
        (fun ec => cDec1N (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 4
          (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
        (fun wt => cDec (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt p0
          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 1#64
            (mTcUnfoldWhnfCore (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt cfg.tc p1
              (fun ec => cDec1N (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 4
                (fun m' => Q (wt, p1, 4#32, ec, ()) m'))
              (fun ws => cDec (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt p1
                (cDec (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 1#64
                  (leanTcDeltaStepQuick (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1))
                    cfg.rt cfg.tc wt ws Q)))))) m1 := fun hst01 hFv1 hm1 =>
    dl_deltaStep_unfoldBoth G hmE hvPos hcl hLkNi hNoSh hM0 hClean hAccel hUnfold
      extMono extFramed ih hk hm1
      ⟨hFv1, v2CtxCompatCastB_of_callStep hst01 hCp, hS7T, hS7S,
       liveExprIn_mono_on hst01.2.2.1 (heapClosed_reach H _) hRp0 htL,
       liveExprIn_mono_on hst01.2.2.1 (heapClosed_reach H _) hRp1 hsL,
       hlcT, hlcS, hNoT, hNoS, hPre, hNotSortT, hNotSortS⟩
      fun a b st err hst' hFv' hm' hRes =>
        hRetD a b st err
          (v2SemCallStep_trans (v2Sem_to_noDangling hm)
            (fun q hq => dl_live_full hm q (dl_supp_add1 (dl_supp_add1 hq)))
            (dl_callStep_drop_add1 (dl_callStep_drop_add1 hst01)) hst') hFv' hm' hRes
  dsimp only [leanTcDeltaStepEqHints]
  have hAfterSame : ∀ (sameDecl : Bool), (sameDecl = true → nmT = nmS) →
      let Γc := lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)
      let retD (a b : BitVec 64) (s e : BitVec 32) :=
        cDec1N Γc cfg.rt 4 (fun m' => Q (a, b, s, e, ()) m')
      let unfoldBoth (a b : BitVec 64) (m1 : Mem 64) : Prop :=
        mTcUnfoldWhnfCore Γc cfg.rt cfg.tc a (fun ec => retD a b 4#32 ec) (fun wt =>
          cDec Γc cfg.rt a (cDec Γc cfg.rt 1#64 (
            mTcUnfoldWhnfCore Γc cfg.rt cfg.tc b (fun ec => retD wt b 4#32 ec) (fun ws =>
              cDec Γc cfg.rt b (cDec Γc cfg.rt 1#64
                (leanTcDeltaStepQuick Γc cfg.rt cfg.tc wt ws Q)))))) m1
      cTag Γc p0 (fun tag0 m2 =>
        if tag0 ≠ 5#32 then unfoldBoth p0 p1 m2
        else cTag Γc p1 (fun tag1 m3 =>
          if tag1 ≠ 5#32 then unfoldBoth p0 p1 m3
          else if sameDecl = false then unfoldBoth p0 p1 m3
          else cCall1 Γc "lk_cinfo_hints" t1 i64 (dt, ()) (fun h2 =>
            cCall1 Γc "lk_rh_is_regular" t1 i32 (h2, ()) (fun reg m4 =>
              if reg = 0#32 then unfoldBoth p0 p1 m4
              else mTcPsetContains Γc cfg.rt cfg.tc (cfg.st + 184#64) p0 p1
                (fun ec => retD p0 p1 4#32 ec)
                (fun inFail m5 =>
                  if inFail = true then unfoldBoth p0 p1 m5
                  else cCall1 Γc "lk_expr_get_app_fn" t1 i64 (p0, ()) (fun ft =>
                    cCall1 Γc "lk_expr_get_app_fn" t1 i64 (p1, ()) (fun fs =>
                    cGet Γc ft 1#32 (fun lt =>
                    cGet Γc fs 1#32 (fun ls =>
                    mTcLevelListEquiv Γc cfg.tc lt ls (fun ec => retD p0 p1 4#32 ec)
                      (fun leq m6 =>
                        let afterArgs (okA : Bool) (m7 : Mem 64) : Prop :=
                          if okA = true then retD p0 p1 2#32 0#32 m7
                          else mTcPsetInsert Γc cfg.rt cfg.tc (cfg.st + 184#64) p0 p1
                            (fun ec => retD p0 p1 4#32 ec) (unfoldBoth p0 p1) m7
                        if leq = true then
                          cCall Γc "lean__tc_is_def_eq_args" t4 tExpB
                            (cfg.rt, cfg.tc, p0, p1, ())
                            (fun (ok, aeq, err, ()) m7 =>
                              if ok = false then retD p0 p1 4#32 err m7
                              else afterArgs aeq m7) m6
                        else afterArgs false m6))))) m5) m4)) m3) m2) m := by
    intro sameDecl hSameNm
    dsimp only [cTag, cCall1, cGet]
    refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
      hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm htL
        fun tag0 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    by_cases ht5 : tag0 ≠ 5#32
    · rw [ite_eq_left ht5]; exact hUnfoldBoth (v2SemCallStep_refl _ _ _ _ _ _) hFv hm
    rw [ite_eq_right ht5]
    refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
      hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm hsL
        fun tag1 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    by_cases hs5 : tag1 ≠ 5#32
    · rw [ite_eq_left hs5]; exact hUnfoldBoth (v2SemCallStep_refl _ _ _ _ _ _) hFv hm
    rw [ite_eq_right hs5]
    cases sameDecl with
    | false =>
      simp only [↓reduceIte]; exact hUnfoldBoth (v2SemCallStep_refl _ _ _ _ _ _) hFv hm
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hNmEq : nmT = nmS := hSameNm rfl
      refine v2_cCall_clean (ex := Extern.mk "lk_cinfo_hints" t1 t1)
        hClean mext_cinfoHints (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_cinfoHints_ok hm hdtL fun h2 hh2L => ?_)
      dsimp only; intro _
      refine v2_cCall_clean (ex := Extern.mk "lk_rh_is_regular" t1 [i32])
        hClean mext_rhIsReg (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_rhIsRegular_ok hh2L fun reg => ?_)
      dsimp only; intro _
      by_cases hreg0 : reg = 0#32
      · rw [ite_eq_left hreg0]; exact hUnfoldBoth (v2SemCallStep_refl _ _ _ _ _ _) hFv hm
      rw [ite_eq_right hreg0]
      refine v2_mTcPsetContains_fail (extInv := extInv) hClean extMono hm htL hsL
        (fun ec H1 m1 dyn1 hext1 hdy1 hm1 =>
          hRetD p0 p1 4#32 ec
            ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext1,
             hdy1.1, hdy1.2.1, hdy1.2.2.2.1, hdy1.2.2.2.2.1, hdy1.2.2.2.2.2.1⟩ hFv hm1 fun _ =>
            ⟨tE, sE, liveExprIn_mono hext1.1 htL, liveExprIn_mono hext1.1 hsL,
             v2SemWhnfRel_refl hNoT hlcT, v2SemWhnfRel_refl hNoS hlcS,
             fun h => absurd h (by decide)⟩)
        fun inFail m1 hm1 => ?_
      by_cases hif : inFail = true
      · rw [ite_eq_left hif]; exact hUnfoldBoth (v2SemCallStep_refl _ _ _ _ _ _) hFv hm1
      rw [ite_eq_right hif]
      refine v2_cCall_clean (ex := Extern.mk "lk_expr_get_app_fn" t1 t1)
        hClean mext_getAppFn (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_getAppFn_ok hm1 htL hRp0 fun ft hRft hftL => ?_)
      dsimp only; intro _
      refine v2_cCall_clean (ex := Extern.mk "lk_expr_get_app_fn" t1 t1)
        hClean mext_getAppFn (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_getAppFn_ok hm1 hsL hRp1 fun fs hRfs hfsL => ?_)
      dsimp only; intro _
      have hftC : LiveExprIn H ft (.const nmT usT) := hfnT ▸ hftL
      have hfsC : LiveExprIn H fs (.const nmS usS) := hfnS ▸ hfsL
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm1 hftC hRft
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nmT, usT, rfl⟩))))))
          fun lt _ _ _ _ _ _ hC1T _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm1 hfsC hRfs
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nmS, usS, rfl⟩))))))
          fun ls _ _ _ _ _ _ hC1S _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      have hltL := hC1T nmT usT rfl rfl
      have hlsL := hC1S nmS usS rfl rfl
      refine v2_mTcLevelListEquiv (extInv := extInv) hClean extMono extFramed hm1 hltL hlsL
        (fun ec H2 m2 dyn2 hst2 hdy2 hm2 =>
          hRetD p0 p1 4#32 ec
            ⟨fun _ _ h => h, fun _ _ h _ => h, dl_msStep_drop_add1 (dl_msStep_drop_add1 hst2),
             hdy2.1, hdy2.2.1, hdy2.2.2.2.1, hdy2.2.2.2.2.1, hdy2.2.2.2.2.2.1⟩ hFv hm2 fun _ =>
            ⟨tE, sE, liveExprIn_mono_on hst2 (heapClosed_reach H _) hRp0 htL,
             liveExprIn_mono_on hst2 (heapClosed_reach H _) hRp1 hsL,
             v2SemWhnfRel_refl hNoT hlcT, v2SemWhnfRel_refl hNoS hlcS,
             fun h => absurd h (by decide)⟩)
        fun leq dyn2 H2 m2 hst2 hdy2 hm2 hLeq => ?_
      have hst02 : v2SemCallStep cfg Δ fvSt fvSt dyn dyn2 (rcAdd1 (rcAdd1 R p0) p1) H H2 :=
        ⟨fun _ _ h => h, fun _ _ h _ => h, hst2,
         hdy2.1, hdy2.2.1, hdy2.2.2.2.1, hdy2.2.2.2.2.1, hdy2.2.2.2.2.2.1⟩
      have htL2 : LiveExprIn H2 p0 tE := liveExprIn_mono_on hst2 (heapClosed_reach H _) hRp0 htL
      have hsL2 : LiveExprIn H2 p1 sE := liveExprIn_mono_on hst2 (heapClosed_reach H _) hRp1 hsL
      have hAfterArgs : ∀ {fvSt3 dyn3 H3 m3} (okA : Bool),
          v2SemCallStep cfg Δ fvSt fvSt3 dyn dyn3 (rcAdd1 (rcAdd1 R p0) p1) H H3 →
          v2FvStSort7 lps v fvSt3 →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt3 dyn3
            H3 (rcAdd1 (rcAdd1 R p0) p1) A F Δ k m3 →
          (okA = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt3 tE sE) →
          let Γc := lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)
          let retD (a b : BitVec 64) (s e : BitVec 32) :=
            cDec1N Γc cfg.rt 4 (fun m' => Q (a, b, s, e, ()) m')
          let unfoldBoth (a b : BitVec 64) (m1 : Mem 64) : Prop :=
            mTcUnfoldWhnfCore Γc cfg.rt cfg.tc a (fun ec => retD a b 4#32 ec) (fun wt =>
              cDec Γc cfg.rt a (cDec Γc cfg.rt 1#64 (
                mTcUnfoldWhnfCore Γc cfg.rt cfg.tc b (fun ec => retD wt b 4#32 ec) (fun ws =>
                  cDec Γc cfg.rt b (cDec Γc cfg.rt 1#64
                    (leanTcDeltaStepQuick Γc cfg.rt cfg.tc wt ws Q)))))) m1
          (if okA = true then retD p0 p1 2#32 0#32 m3
           else mTcPsetInsert Γc cfg.rt cfg.tc (cfg.st + 184#64) p0 p1
             (fun ec => retD p0 p1 4#32 ec) (unfoldBoth p0 p1) m3) := by
        intro fvSt3 dyn3 H3 m3 okA hst03 hFv3 hm3 hOkA
        cases okA with
        | true =>
          simp only [↓reduceIte]
          exact hRetD p0 p1 2#32 0#32 (dl_callStep_drop_add1 (dl_callStep_drop_add1 hst03)) hFv3 hm3
            fun _ => ⟨tE, sE, liveExprIn_mono_on hst03.2.2.1 (heapClosed_reach H _) hRp0 htL,
              liveExprIn_mono_on hst03.2.2.1 (heapClosed_reach H _) hRp1 hsL,
              v2SemWhnfRel_refl hNoT hlcT, v2SemWhnfRel_refl hNoS hlcS, fun _ => hOkA rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have htL3 : LiveExprIn H3 p0 tE :=
            liveExprIn_mono_on hst03.2.2.1 (heapClosed_reach H _) hRp0 htL
          have hsL3 : LiveExprIn H3 p1 sE :=
            liveExprIn_mono_on hst03.2.2.1 (heapClosed_reach H _) hRp1 hsL
          have hFrPair : ∀ {pfx ngIdx}, v2TcFVarStoreWf pfx0 pfx ng0 ngIdx fvSt3 →
              lkExprFVarsGenFresh pfx ngIdx tE ∧ lkExprFVarsGenFresh pfx ngIdx sE := fun hwfSt => by
            rcases hPre with ⟨_, _, _, _, _, _, htrT, htrS, _, _, _, _, _, _, _, _⟩ |
              ⟨_, _, _, _, htrT, htrS, _, _, _, _⟩ | ⟨u1, _, _, _, h1, _, _, _⟩
            · exact
                ⟨(v2Tc4_fvarsFresh_of_trExprS hwfSt (v2Tc4_lookupFVar_in_store hm3) hNoT htrT).1,
                 (v2Tc4_fvarsFresh_of_trExprS hwfSt (v2Tc4_lookupFVar_in_store hm3) hNoS htrS).1⟩
            · exact
                ⟨(v2Tc4_fvarsFresh_of_trExprS hwfSt (v2Tc4_lookupFVar_in_store hm3) hNoT htrT).1,
                 (v2Tc4_fvarsFresh_of_trExprS hwfSt (v2Tc4_lookupFVar_in_store hm3) hNoS htrS).1⟩
            · exact False.elim (hNotSortT u1 h1)
          refine v2_mTcPsetInsert (extInv := extInv) (slot := .fail) hClean extMono hm3 htL3 hsL3
            (fun _ hwfSt => ⟨(hFrPair hwfSt).1, (hFrPair hwfSt).2,
              v2Tc4_noMData_of_noLitProjMData hNoT, v2Tc4_noMData_of_noLitProjMData hNoS, trivial⟩)
            (fun _ hwfSt => ⟨(hFrPair hwfSt).2, (hFrPair hwfSt).1,
              v2Tc4_noMData_of_noLitProjMData hNoS, v2Tc4_noMData_of_noLitProjMData hNoT, trivial⟩)
            (fun ec H4 m4 dyn4 hst4 hdy4 hm4 =>
              hRetD p0 p1 4#32 ec
                (dl_callStep_drop_add1 (dl_callStep_drop_add1
                  (v2SemCallStep_trans (v2Sem_to_noDangling hm) (dl_live_full hm) hst03
                    ⟨fun _ _ h => h, fun _ _ h _ => h, hst4,
                     hdy4.1, hdy4.2.1, hdy4.2.2.2.1, hdy4.2.2.2.2.1, hdy4.2.2.2.2.2.1⟩)))
                hFv3 hm4 fun _ =>
                ⟨tE, sE,
                 liveExprIn_mono_on
                   (msStep_trans (v2Sem_to_noDangling hm) (dl_live_full hm) hst03.2.2.1 hst4)
                   (heapClosed_reach H _) hRp0 htL,
                 liveExprIn_mono_on
                   (msStep_trans (v2Sem_to_noDangling hm) (dl_live_full hm) hst03.2.2.1 hst4)
                   (heapClosed_reach H _) hRp1 hsL,
                 v2SemWhnfRel_refl hNoT hlcT, v2SemWhnfRel_refl hNoS hlcS,
                 fun h => absurd h (by decide)⟩)
            fun H4 m4 hst4 hm4 =>
              hUnfoldBoth
                (v2SemCallStep_trans (v2Sem_to_noDangling hm) (dl_live_full hm) hst03
                  (dl_callStep_of_msStep hst4)) hFv3 hm4
      cases leq with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hAfterArgs false hst02 hFv hm2 fun h => by cases h
      | true =>
        simp only [↓reduceIte]
        have hS7T' : v2Sort7Type lps v tE := by
          rcases hS7T with h | ⟨u0, hEq⟩; exact h; exact absurd hEq (hNotSortT u0)
        have hS7S' : v2Sort7Type lps v sE := by
          rcases hS7S with h | ⟨u0, hEq⟩; exact h; exact absurd hEq (hNotSortS u0)
        have hHeadRel :
            v2SemDefEqRel bud env cfg.lkenv lps v fvSt (lkExprGetAppFn tE) (lkExprGetAppFn sE) := by
          rw [hfnT, hfnS, hNmEq]
          exact v2SemDefEqRel_of_const_equiv hmE G hConst (hLeq rfl)
        have hArgsMem : lean__tc_is_def_eq_args ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
        refine cCall_fullRec_fn (j := kBudget 0 k 2 0) (by simp [kBudget]) hArgsMem
          (v2Rank_isDefEqArgs (extInv := extInv) G hmE hConst hLkNi hvPos hClean extMono extFramed
            ih hk hm2
            ⟨hFv, hCp, hS7T', hS7S', htL2, dl_reach_weaken_add1 dl_reach_add1_root, hsL2,
             dl_reach_add1_root, hlcT, hlcS, hNoT, hNoS, hPre, hHeadRel⟩
            fun okA aeq errA fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hokA => ?_)
        have hst03 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (dl_live_full hm) hst02 hst3
        dsimp only; cases okA
        · simp only [↓reduceIte]
          exact hRetD p0 p1 4#32 errA (dl_callStep_drop_add1 (dl_callStep_drop_add1 hst03))
            hFv3 hm3 fun _ =>
            ⟨tE, sE, liveExprIn_mono_on hst03.2.2.1 (heapClosed_reach H _) hRp0 htL,
             liveExprIn_mono_on hst03.2.2.1 (heapClosed_reach H _) hRp1 hsL,
             v2SemWhnfRel_refl hNoT hlcT, v2SemWhnfRel_refl hNoS hlcS,
             fun h => absurd h (by decide)⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          exact hAfterArgs aeq hst03 hFv3 hm3 fun h => hokA rfl h
  by_cases hdtEq : dt = ds
  · rw [ite_eq_left hdtEq]; subst hdtEq
    refine hAfterSame true fun _ => ?_
    have hCiEq : LkConstInfo.defnInfo dvT = .defnInfo dvS :=
      UnivHeapDen.liveCInfoIn_func (v2Sem_to_heapWf hm) hdtL hdsL
    injection hCiEq with hdvEq; rw [← hdvNmT, ← hdvNmS, hdvEq]
  · rw [ite_eq_right hdtEq]
    refine v2_cCall_clean (ex := Extern.mk "lk_cinfo_name" t1 t1)
      hClean mext_cinfoName (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_cinfoName_ok hm hdtL fun nt hntL => ?_)
    dsimp only; intro _
    refine v2_cCall_clean (ex := Extern.mk "lk_cinfo_name" t1 t1)
      hClean mext_cinfoName (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_cinfoName_ok hm hdsL fun ns hnsL => ?_)
    dsimp only; intro _
    refine v2_mNameEq hClean hm hntL hnsL (hAfterSame _ fun hEq => ?_)
    have h1 := of_decide_eq_true hEq
    rw [← hdvNmT, ← hdvNmS]; exact h1

end

public section

theorem v2Rank_lazyDeltaReductionStep {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hM0 : cfg.M = 0)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hAccel : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (hUnfold : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
          (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
          (∀ u, xE = .sort u → False) ∧
          (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
          (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
            CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
            TrExprS env cfg.lkenv lps Δ1 xE e1' →
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              cfg.lkenv lps v Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                cfg.lkenv lps v Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k p0 p1 tE sE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 (rcAdd1 R p0) p1) A F Δ k m)
    (hInv : v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
      v2Sort7OrBareSort lps v tE ∧ v2Sort7OrBareSort lps v sE ∧
      LiveExprIn H p0 tE ∧ LiveExprIn H p1 sE ∧
      lkExprLC tE ∧ lkExprLC sE ∧
      tcNoLitProjMData tE = true ∧ tcNoLitProjMData sE = true ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ tE sE)
    (hQ : ∀ a b st err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAdd1 R a) b) A F Δ k m' →
      (err = 0#32 → ∃ aE bE, LiveExprIn H' a aE ∧ LiveExprIn H' b bE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' tE aE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' sE bE ∧
        (st = 2#32 → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE)) →
      Q (a, b, st, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 4 0) "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes
      (cfg.rt, cfg.tc, p0, p1, ()) m Q (fun _ _ _ _ => False) := by
  rcases hInv with ⟨hFv, hCp, hS7T, hS7S, htL, hsL, hlcT, hlcS, hNoT, hNoS, hPre⟩
  have hFn : lean__tc_lazy_delta_reduction_step ∈ TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns := by
    dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns]; mfn
  rw [show kBudget 0 k 4 0 = (kBudget 0 k 4 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_defEqExt_intro hFn ?_
  dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtStepEnv, leanTcLazyDeltaReductionStepSpec,
    mTcStPool, cCall1]
  have hRp0 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R p0) p1) H p0 :=
    dl_reach_weaken_add1 dl_reach_add1_root
  have hRp1 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R p0) p1) H p1 := dl_reach_add1_root
  have hLiveR : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q :=
    fun q hq => dl_live_full hm q (dl_supp_add1 (dl_supp_add1 hq))
  have hRetD : ∀ {fvSt' dyn' H' m'} a b st err,
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAdd1 R a) b) A F Δ k m' →
      (err = 0#32 → ∃ aE bE, LiveExprIn H' a aE ∧ LiveExprIn H' b bE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' tE aE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' sE bE ∧
        (st = 2#32 → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE)) →
      cDec1N (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 4
        (fun m'' => Q (a, b, st, err, ()) m'') m' :=
    fun {fvSt' dyn' H' m'} a b st err hst' hFv' hm' hRes =>
      dl_dec1N_ok hClean hm' 4 (hQ a b st err fvSt' dyn' H' _ hst' hFv' hm' hRes)
  have hStepQuick : ∀ {fvSt' dyn' H' m'} a b aE bE,
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAdd1 R a) b) A F Δ k m' →
      LiveExprIn H' a aE → LiveExprIn H' b bE →
      v2SemWhnfRel bud env cfg.lkenv lps v fvSt' tE aE →
      v2SemWhnfRel bud env cfg.lkenv lps v fvSt' sE bE →
      leanTcDeltaStepQuick (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1))
        cfg.rt cfg.tc a b Q m' := by
    intro fvSt' dyn' H' m' a b aE bE hst' hFv' hm' haL hbL haRel hbRel
    have hCp' := v2CtxCompatCastB_of_callStep hst' hCp
    have hwf' := dl_wf hm'
    have hS7A : v2Sort7OrBareSort lps v aE := by
      rcases hS7T with h7 | ⟨u0, rfl⟩
      · exact v2Sort7OrBareSort_of_sort7 (haRel.2.2.2.2.1 (fun _ => hFv') h7)
      · rw [haRel.2.2.2.1 u0 rfl]; exact Or.inr ⟨u0, rfl⟩
    have hS7B : v2Sort7OrBareSort lps v bE := by
      rcases hS7S with h7 | ⟨u0, rfl⟩
      · exact v2Sort7OrBareSort_of_sort7 (hbRel.2.2.2.2.1 (fun _ => hFv') h7)
      · rw [hbRel.2.2.2.1 u0 rfl]; exact Or.inr ⟨u0, rfl⟩
    have hPreAB := v2DefEqPre_of_whnf_r hwf' hCp' hbRel
      (v2DefEqPre_of_whnf_l hwf' hCp' haRel hPre)
    exact dl_deltaStep_quick (extInv := extInv) G hmE hvPos hcl hLkNi hM0 hClean extMono
      extFramed ih hk hm'
      ⟨hFv', hCp', hS7A, hS7B, haL, hbL, haRel.2.1, hbRel.2.1, haRel.1, hbRel.1, hPreAB⟩
      fun st err hst2 hFv2 hm2 hSt2 =>
        hRetD a b st err
          (v2SemCallStep_trans (v2Sem_to_noDangling hm) hLiveR hst'
            (dl_callStep_drop_add1 (dl_callStep_drop_add1 hst2))) hFv2 hm2 fun herr =>
          ⟨aE, bE,
           liveExprIn_mono_on hst2.2.2.1 (heapClosed_reach H' _)
             (dl_reach_weaken_add1 dl_reach_add1_root) haL,
           liveExprIn_mono_on hst2.2.2.1 (heapClosed_reach H' _) dl_reach_add1_root hbL,
           v2SemWhnfRel_mono_fvSt hst2.1 haRel, v2SemWhnfRel_mono_fvSt hst2.1 hbRel,
           fun h2 => v2SemDefEqRel_of_whnf_l (v2SemWhnfRel_mono_fvSt hst2.1 haRel)
             (v2SemDefEqRel_of_whnf_r (v2SemWhnfRel_mono_fvSt hst2.1 hbRel) (hSt2 herr h2))⟩
  have hUnfoldLeft : (∀ u, tE ≠ .sort u) →
      mTcUnfoldWhnfCore (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt cfg.tc p0
        (fun ec => cDec1N (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 4
          (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
        (fun wt => cDec (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt p0
          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 1#64
            (leanTcDeltaStepQuick (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1))
              cfg.rt cfg.tc wt p1 Q))) m := by
    intro hNotSortT
    have hS7T' : v2Sort7Type lps v tE := by
      rcases hS7T with h | ⟨u0, hEq⟩; exact h; exact absurd hEq (hNotSortT u0)
    have hTyT : ∃ e' A_ty, TrExprS env cfg.lkenv lps Δ tE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ tE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lps.length v Δ.toVCtx e' A_ty := by
      rcases v2DefEqPre_to_whnfPre_l hPre with h | ⟨u0, hEq⟩
      · exact h
      · exact absurd hEq (hNotSortT u0)
    refine v2_mTcUnfoldWhnfCore (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
      extMono extFramed ih hk (by simp [kBudget]) hm ⟨hFv, hCp, hS7T', htL, hRp0, hlcT, hNoT, hTyT⟩
      (fun ec fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 =>
        hRetD p0 p1 4#32 ec (dl_callStep_drop_add1 (dl_callStep_drop_add1 hst1)) hFv1 hm1 fun _ =>
          ⟨tE, sE, liveExprIn_mono_on hst1.2.2.1 (heapClosed_reach H _) hRp0 htL,
           liveExprIn_mono_on hst1.2.2.1 (heapClosed_reach H _) hRp1 hsL,
           v2SemWhnfRel_refl hNoT hlcT, v2SemWhnfRel_refl hNoS hlcS,
           fun h => absurd h (by decide)⟩)
      fun wt wtE fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 hwtL hwtRel => ?_
    have hRswap : rcAdd1 (rcAdd1 (rcAdd1 R p0) p1) wt = rcAdd1 (rcAdd1 (rcAdd1 R wt) p1) p0 := by
      funext q; unfold rcAdd1; omega
    have hm1s : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
        H1 (rcAdd1 (rcAdd1 (rcAdd1 R wt) p1) p0) A F Δ k m1 := hRswap ▸ hm1
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm1s)
      (v2Sem_dec_ok (extInv := extInv) hm1s extMono extFramed fun _ H2 m2 hst2 hm2 hD2 => ?_)
    have hm2' := hm2 hD2
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm2')
      (v2Sem_dec_scalar_ok hm2' fun _ _ => ?_)
    have hst02 := v2SemCallStep_trans (v2Sem_to_noDangling hm) hLiveR
      (dl_callStep_drop_add1 (dl_callStep_drop_add1 hst1))
      (dl_callStep_of_msStep (dl_msStep_drop_add1 (dl_msStep_drop_add1 hst2)))
    have hwtL2 : LiveExprIn H2 wt wtE :=
      liveExprIn_mono_on hst2 (heapClosed_reach H1 _)
        (dl_reach_weaken_add1 dl_reach_add1_root) hwtL
    have hsL1 : LiveExprIn H1 p1 sE :=
      liveExprIn_mono_on hst1.2.2.1 (heapClosed_reach H _) hRp1 hsL
    have hsL2 : LiveExprIn H2 p1 sE :=
      liveExprIn_mono_on hst2 (heapClosed_reach H1 _) dl_reach_add1_root hsL1
    exact hStepQuick wt p1 wtE sE hst02 hFv1 hm2' hwtL2 hsL2 hwtRel (v2SemWhnfRel_refl hNoS hlcS)
  have hUnfoldRight : (∀ u, sE ≠ .sort u) →
      mTcUnfoldWhnfCore (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt cfg.tc p1
        (fun ec => cDec1N (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 4
          (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
        (fun ws => cDec (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt p1
          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1)) cfg.rt 1#64
            (leanTcDeltaStepQuick (lkTcFullStepPrev Γext (kBudget 0 k 4 0 - 1))
              cfg.rt cfg.tc p0 ws Q))) m := by
    intro hNotSortS
    have hS7S' : v2Sort7Type lps v sE := by
      rcases hS7S with h | ⟨u0, hEq⟩; exact h; exact absurd hEq (hNotSortS u0)
    have hTyS : ∃ e' A_ty, TrExprS env cfg.lkenv lps Δ sE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ sE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lps.length v Δ.toVCtx e' A_ty := by
      rcases v2DefEqPre_to_whnfPre_r hPre with h | ⟨u0, hEq⟩
      · exact h
      · exact absurd hEq (hNotSortS u0)
    refine v2_mTcUnfoldWhnfCore (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
      extMono extFramed ih hk (by simp [kBudget]) hm ⟨hFv, hCp, hS7S', hsL, hRp1, hlcS, hNoS, hTyS⟩
      (fun ec fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 =>
        hRetD p0 p1 4#32 ec (dl_callStep_drop_add1 (dl_callStep_drop_add1 hst1)) hFv1 hm1 fun _ =>
          ⟨tE, sE, liveExprIn_mono_on hst1.2.2.1 (heapClosed_reach H _) hRp0 htL,
           liveExprIn_mono_on hst1.2.2.1 (heapClosed_reach H _) hRp1 hsL,
           v2SemWhnfRel_refl hNoT hlcT, v2SemWhnfRel_refl hNoS hlcS,
           fun h => absurd h (by decide)⟩)
      fun ws wsE fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 hwsL hwsRel => ?_
    have hRswap : rcAdd1 (rcAdd1 (rcAdd1 R p0) p1) ws = rcAdd1 (rcAdd1 (rcAdd1 R p0) ws) p1 := by
      funext q; unfold rcAdd1; omega
    have hm1s : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
        H1 (rcAdd1 (rcAdd1 (rcAdd1 R p0) ws) p1) A F Δ k m1 := hRswap ▸ hm1
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm1s)
      (v2Sem_dec_ok (extInv := extInv) hm1s extMono extFramed fun _ H2 m2 hst2 hm2 hD2 => ?_)
    have hm2' := hm2 hD2
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm2')
      (v2Sem_dec_scalar_ok hm2' fun _ _ => ?_)
    have hst02 := v2SemCallStep_trans (v2Sem_to_noDangling hm) hLiveR
      (dl_callStep_drop_add1 (dl_callStep_drop_add1 hst1))
      (dl_callStep_of_msStep (dl_msStep_drop_add1 (dl_msStep_drop_add1 hst2)))
    have htL1 : LiveExprIn H1 p0 tE :=
      liveExprIn_mono_on hst1.2.2.1 (heapClosed_reach H _) hRp0 htL
    have htL2 : LiveExprIn H2 p0 tE :=
      liveExprIn_mono_on hst2 (heapClosed_reach H1 _)
        (dl_reach_weaken_add1 dl_reach_add1_root) htL1
    have hwsL2 : LiveExprIn H2 ws wsE :=
      liveExprIn_mono_on hst2 (heapClosed_reach H1 _) dl_reach_add1_root hwsL
    exact hStepQuick p0 ws tE wsE hst02 hFv1 hm2' htL2 hwsL2 (v2SemWhnfRel_refl hNoT hlcT) hwsRel
  -- Main body of `leanTcLazyDeltaReductionStepSpec`:
  obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := v2Sem_inv_ptrs hm
  refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_is_delta" t2 t1)
    hClean mext_isDelta (by decide) (by decide) (v2Sem_to_roDisj hm)
    (dl_isDelta_named_ok hLkNi hm htL fun dt hdt => ?_)
  dsimp only; intro _
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_is_delta" t2 t1)
    hClean mext_isDelta (by decide) (by decide) (v2Sem_to_roDisj hm)
    (dl_isDelta_named_ok hLkNi hm hsL fun ds hds => ?_)
  dsimp only; intro _
  by_cases h00 : dt = 0#64 ∧ ds = 0#64
  · rw [ite_eq_left h00]
    exact hRetD p0 p1 1#32 0#32 (v2SemCallStep_refl _ _ _ _ _ _) hFv hm fun _ =>
      ⟨tE, sE, htL, hsL, v2SemWhnfRel_refl hNoT hlcT, v2SemWhnfRel_refl hNoS hlcS,
       fun h => absurd h (by decide)⟩
  rw [ite_eq_right h00]
  by_cases h10 : dt ≠ 0#64 ∧ ds = 0#64
  · rw [ite_eq_left h10]
    obtain ⟨_, _, _, _, _, _, _, hfnT⟩ := hdt h10.1
    have hNotSortT : ∀ u, tE ≠ .sort u := fun u hEq => by
      rw [hEq] at hfnT; simp [lkExprGetAppFn] at hfnT
    have hProjMem : lean__tc_try_unfold_proj_app ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 k 3 0) (by simp [kBudget]) hProjMem
      (v2Dead_tryUnfoldProjApp_false (extInv := extInv) hClean extMono extFramed
        hm hsL hRp1 hNoS ?_)
    dsimp only; simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact hUnfoldLeft hNotSortT
  rw [ite_eq_right h10]
  by_cases h01 : dt = 0#64 ∧ ds ≠ 0#64
  · rw [ite_eq_left h01]
    obtain ⟨_, _, _, _, _, _, _, hfnS⟩ := hds h01.2
    have hNotSortS : ∀ u, sE ≠ .sort u := fun u hEq => by
      rw [hEq] at hfnS; simp [lkExprGetAppFn] at hfnS
    have hProjMem : lean__tc_try_unfold_proj_app ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 k 3 0) (by simp [kBudget]) hProjMem
      (v2Dead_tryUnfoldProjApp_false (extInv := extInv) hClean extMono extFramed
        hm htL hRp0 hNoT ?_)
    dsimp only; simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact hUnfoldRight hNotSortS
  rw [ite_eq_right h01]
  have hdtNe : dt ≠ 0#64 := fun h => by
    by_cases hds0 : ds = 0#64
    · exact h00 ⟨h, hds0⟩
    · exact h01 ⟨h, hds0⟩
  have hdsNe : ds ≠ 0#64 := fun h => h10 ⟨hdtNe, h⟩
  obtain ⟨dvT, nmT, usT, _, hdvNmT, hdtL, _, hfnT⟩ := hdt hdtNe
  obtain ⟨dvS, nmS, usS, _, hdvNmS, hdsL, _, hfnS⟩ := hds hdsNe
  have hNotSortT : ∀ u, tE ≠ .sort u := fun u hEq => by
    rw [hEq] at hfnT; simp [lkExprGetAppFn] at hfnT
  have hNotSortS : ∀ u, sE ≠ .sort u := fun u hEq => by
    rw [hEq] at hfnS; simp [lkExprGetAppFn] at hfnS
  refine v2_cCall_clean (ex := Extern.mk "lk_cinfo_hints" t1 t1)
    hClean mext_cinfoHints (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_cinfoHints_ok hm hdtL fun htP hhtL => ?_)
  dsimp only; intro _
  refine v2_cCall_clean (ex := Extern.mk "lk_cinfo_hints" t1 t1)
    hClean mext_cinfoHints (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_cinfoHints_ok hm hdsL fun hsP hhsL => ?_)
  dsimp only; intro _
  refine v2_cCall_clean (ex := Extern.mk "lk_rh_compare" t2 [i32])
    hClean mext_rhCmp (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_rhCompare_ok hhtL hhsL fun cmp => ?_)
  dsimp only; intro _
  by_cases hcmp0 : cmp = 0#32
  · rw [ite_eq_left hcmp0]; exact hUnfoldLeft hNotSortT
  rw [ite_eq_right hcmp0]
  by_cases hcmp2 : cmp = 2#32
  · rw [ite_eq_left hcmp2]; exact hUnfoldRight hNotSortS
  rw [ite_eq_right hcmp2]
  exact dl_deltaStep_eqHints G hmE hConst hvPos hcl hLkNi hNoSh hM0 hClean hAccel hUnfold
    extMono extFramed ih hk hm
    ⟨hFv, hCp, hS7T, hS7S, htL, hsL, hlcT, hlcS, hNoT, hNoS, hPre,
     hdvNmT, hdvNmS, hdtL, hdsL, hfnT, hfnS⟩ hRetD

/-! ## 3. Rank 6 (`lean__tc_lazy_delta_reduction`) -/

theorem v2Rank_lazyDeltaReduction {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed) (hUses : EnvUsesOnlyDeclared env)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hM0 : cfg.M = 0)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hAccel : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (hUnfold : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
          (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
          (∀ u, xE = .sort u → False) ∧
          (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
          (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
            CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
            TrExprS env cfg.lkenv lps Δ1 xE e1' →
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              cfg.lkenv lps v Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                cfg.lkenv lps v Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k a0 b0 tE sE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 (rcAdd1 R a0) b0) A F Δ k m)
    (hInv : v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
      v2Sort7OrBareSort lps v tE ∧ v2Sort7OrBareSort lps v sE ∧
      LiveExprIn H a0 tE ∧ LiveExprIn H b0 sE ∧
      lkExprLC tE ∧ lkExprLC sE ∧
      tcNoLitProjMData tE = true ∧ tcNoLitProjMData sE = true ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ tE sE)
    (hQ : ∀ a b st err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAdd1 R a) b) A F Δ k m' →
      (err = 0#32 → ∃ aE bE, LiveExprIn H' a aE ∧ LiveExprIn H' b bE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' tE aE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' sE bE ∧
        (st = 1#32 → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE)) →
      Q (a, b, st, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 6 0) "lean__tc_lazy_delta_reduction" t4 tDeltaRes
      (cfg.rt, cfg.tc, a0, b0, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_lazy_delta_reduction ∈ TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns := by
    dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns]; mfn
  rw [show kBudget 0 k 6 0 = (kBudget 0 k 6 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_defEqExt_intro hFn ?_
  dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtStepEnv, leanTcLazyDeltaReductionSpec]
  have hLoop : ∀ (n : Nat) {fvSt dyn H a b tE sE m}, dyn.fl.toNat ≤ n →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H (rcAdd1 (rcAdd1 R a) b) A F Δ k m →
      (v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
        v2Sort7OrBareSort lps v tE ∧ v2Sort7OrBareSort lps v sE ∧
        LiveExprIn H a tE ∧ LiveExprIn H b sE ∧
        lkExprLC tE ∧ lkExprLC sE ∧
        tcNoLitProjMData tE = true ∧ tcNoLitProjMData sE = true ∧
        v2DefEqPre bud env cfg.lkenv lps v Δ tE sE) →
      (∀ a' b' st err fvSt' dyn' H' m',
        v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
        v2FvStSort7 lps v fvSt' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 (rcAdd1 R a') b') A F Δ k m' →
        (err = 0#32 → ∃ aE bE, LiveExprIn H' a' aE ∧ LiveExprIn H' b' bE ∧
          v2SemWhnfRel bud env cfg.lkenv lps v fvSt' tE aE ∧
          v2SemWhnfRel bud env cfg.lkenv lps v fvSt' sE bE ∧
          (st = 1#32 → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE)) →
        Q (a', b', st, err, ()) m') →
      leanTcLazyDeltaLoop (lkTcFullStepPrev Γext (kBudget 0 k 6 0 - 1))
        cfg.rt cfg.tc Q (n + 1) a b m := by
    intro n; induction n with
    | zero =>
      intro fvSt dyn H a b tE sE m hflLe hm hI hQ0
      rcases hI with ⟨hFv, _, _, _, haL, hbL, hlcT, hlcS, hNoT, hNoS, _⟩
      dsimp only [leanTcLazyDeltaLoop]
      obtain ⟨Rfl, hRfl, _, _⟩ := v2Sem_inv_fuel hm
      have hfl0 : dyn.fl = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
      refine ⟨dyn.fl, Rfl, hRfl, ?_⟩
      rw [ite_eq_left hfl0]
      refine v2_mTcFail (extInv := extInv) hClean extMono hm (by decide)
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m1 dyn1 hext1 hdy1 hm1 =>
        dl_dec1N_ok hClean hm1 4 (hQ0 a b 3#32 ec fvSt dyn1 H1 m1
          ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext1,
           hdy1.1, hdy1.2.1, hdy1.2.2.2.1, hdy1.2.2.2.2.1, hdy1.2.2.2.2.2.1⟩ hFv hm1 fun _ =>
          ⟨tE, sE, liveExprIn_mono hext1.1 haL, liveExprIn_mono hext1.1 hbL,
           v2SemWhnfRel_refl hNoT hlcT, v2SemWhnfRel_refl hNoS hlcS,
           fun h => absurd h (by decide)⟩)
    | succ n ihN =>
      intro fvSt dyn H a b tE sE m hflLe hm hI hQ0
      rcases hI with ⟨hFv, hCp, hS7T, hS7S, haL, hbL, hlcT, hlcS, hNoT, hNoS, hPre⟩
      dsimp only [leanTcLazyDeltaLoop]
      obtain ⟨Rfl, hRfl, hflLeK, hUpdFl⟩ := v2Sem_inv_fuel hm
      obtain ⟨Rfl', hRfl', hRfl'Upd⟩ := v2_cell64_roDisj hRfl (v2Sem_to_roDisj hm)
      refine ⟨dyn.fl, Rfl', hRfl', ?_⟩
      by_cases hfl0 : dyn.fl = 0#64
      · rw [ite_eq_left hfl0]
        refine v2_mTcFail (extInv := extInv) hClean extMono hm (by decide)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m1 dyn1 hext1 hdy1 hm1 =>
          dl_dec1N_ok hClean hm1 4 (hQ0 a b 3#32 ec fvSt dyn1 H1 m1
            ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext1,
             hdy1.1, hdy1.2.1, hdy1.2.2.2.1, hdy1.2.2.2.2.1, hdy1.2.2.2.2.2.1⟩ hFv hm1 fun _ =>
            ⟨tE, sE, liveExprIn_mono hext1.1 haL, liveExprIn_mono hext1.1 hbL,
             v2SemWhnfRel_refl hNoT hlcT, v2SemWhnfRel_refl hNoS hlcS,
             fun h => absurd h (by decide)⟩)
      rw [ite_eq_right hfl0]; intro m1 hm1R
      obtain ⟨hm1F, hD1⟩ := hRfl'Upd _ m1 hm1R
      have hflPos : 0 < dyn.fl.toNat := by
        have : dyn.fl.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
      let dyn1 := { dyn with fl := dyn.fl - 1#64 }
      let k1 := min k n
      have hk1Le : k1 ≤ fl := by omega
      have hfl1Le : dyn1.fl.toNat ≤ k1 := by
        have hsub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
          have := dyn.fl.isLt; simp [BitVec.toNat_sub]; omega
        dsimp only [dyn1, k1]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
      have hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn1
          H (rcAdd1 (rcAdd1 R a) b) A F Δ k1 m1 :=
        v2TcSemInvB_mono (by dsimp only [k1]; omega) (hUpdFl hfl0 m1 hm1F hD1)
      have hOffMem : lean__tc_is_def_eq_offset ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
      refine cCall_fullRec_fn (j := kBudget 0 k1 1 0) (by simp only [kBudget, k1]; omega) hOffMem
        (v2Dead_isDefEqOffset_undef (extInv := extInv) hmE hUses hNoSh hClean extMono extFramed
          hm1 haL hbL hNoT hNoS hPre fun okOff rOff errOff H2 m2 hst2 hm2 hOff => ?_)
      dsimp only
      have hStep02 : v2SemCallStep cfg Δ fvSt fvSt dyn dyn1 R H H2 :=
        ⟨fun _ _ h => h, fun _ _ h _ => h, dl_msStep_drop_add1 (dl_msStep_drop_add1 hst2),
         rfl, rfl, rfl, rfl, rfl⟩
      have haL2 : LiveExprIn H2 a tE :=
        liveExprIn_mono_on hst2 (heapClosed_reach H _) (dl_reach_weaken_add1 dl_reach_add1_root) haL
      have hbL2 : LiveExprIn H2 b sE :=
        liveExprIn_mono_on hst2 (heapClosed_reach H _) dl_reach_add1_root hbL
      cases okOff
      · simp only [↓reduceIte]
        exact dl_dec1N_ok hClean hm2 4 (hQ0 a b 3#32 errOff fvSt dyn1 H2 m2 hStep02 hFv
          (v2TcSemInvB_mono (by dsimp only [k1]; omega) hm2) fun _ =>
          ⟨tE, sE, haL2, hbL2, v2SemWhnfRel_refl hNoT hlcT, v2SemWhnfRel_refl hNoS hlcS,
           fun h => absurd h (by decide)⟩)
      simp only [Bool.true_eq_false, ↓reduceIte, hOff rfl, ne_eq, not_true_eq_false, ↓reduceIte]
      let Γc := lkTcFullStepPrev Γext (kBudget 0 k 6 0 - 1)
      let retL (a' b' : BitVec 64) (s e : BitVec 32) :=
        cDec1N Γc cfg.rt 4 (cDec1N Γc cfg.rt 2 (fun m' => Q (a', b', s, e, ()) m'))
      let doStepCont (m0 : Mem 64) : Prop :=
        cCall Γc "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (cfg.rt, cfg.tc, a, b, ())
          (fun (a', b', st, err, ()) m3 =>
            cDec1N Γc cfg.rt 4 (fun m4 =>
              if err ≠ 0#32 then retL a' b' 3#32 err m4
              else if st = 1#32 then retL a' b' 2#32 0#32 m4
              else if st = 2#32 then retL a' b' 1#32 0#32 m4
              else if st = 3#32 then retL a' b' 0#32 0#32 m4
              else cDec1N Γc cfg.rt 2 (leanTcLazyDeltaLoop Γc cfg.rt cfg.tc Q (n + 1) a' b') m4)
            m3) m0
      have hDoStep : doStepCont m2 := by
        have hStepMem : lean__tc_lazy_delta_reduction_step ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_defEqExt
            (by dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns]; mfn)
        refine cCall_fullRec_fn (j := kBudget 0 k1 4 0) (by simp only [kBudget, k1]; omega) hStepMem
          (v2Rank_lazyDeltaReductionStep G hmE hConst hvPos hcl hLkNi hNoSh hM0 hClean hAccel
            hUnfold extMono extFramed ih hk1Le hm2
            ⟨hFv, hCp, hS7T, hS7S, haL2, hbL2, hlcT, hlcS, hNoT, hNoS, hPre⟩
            fun a' b' st err fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hStepRes => ?_)
        dsimp only
        have hStep03 := v2SemCallStep_trans (v2Sem_to_noDangling hm)
          (fun q hq => dl_live_full hm q (dl_supp_add1 (dl_supp_add1 hq))) hStep02 hst3
        have hm3K : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt3 dyn3
            H3 (rcAdd1 (rcAdd1 R a') b') A F Δ k m3 :=
          v2TcSemInvB_mono (by dsimp only [k1]; omega) hm3
        refine dl_dec1N_ok hClean hm3K 4 ?_
        by_cases herr : err ≠ 0#32
        · rw [ite_eq_left herr]
          exact dl_dec1N_ok hClean hm3K 4 (dl_dec1N_ok hClean hm3K 2
            (hQ0 a' b' 3#32 err fvSt3 dyn3 H3 m3 hStep03 hFv3 hm3K fun h0 => absurd h0 herr))
        rw [ite_eq_right herr]
        have herr0 : err = 0#32 := Decidable.of_not_not herr
        obtain ⟨a'E, b'E, ha'L, hb'L, ha'Rel, hb'Rel, hSt2⟩ := hStepRes herr0
        by_cases hs1 : st = 1#32
        · rw [ite_eq_left hs1]
          exact dl_dec1N_ok hClean hm3K 4 (dl_dec1N_ok hClean hm3K 2
            (hQ0 a' b' 2#32 0#32 fvSt3 dyn3 H3 m3 hStep03 hFv3 hm3K fun _ =>
              ⟨a'E, b'E, ha'L, hb'L, ha'Rel, hb'Rel, fun h => absurd h (by decide)⟩))
        rw [ite_eq_right hs1]
        by_cases hs2 : st = 2#32
        · rw [ite_eq_left hs2]
          exact dl_dec1N_ok hClean hm3K 4 (dl_dec1N_ok hClean hm3K 2
            (hQ0 a' b' 1#32 0#32 fvSt3 dyn3 H3 m3 hStep03 hFv3 hm3K fun _ =>
              ⟨a'E, b'E, ha'L, hb'L, ha'Rel, hb'Rel, fun _ => hSt2 hs2⟩))
        rw [ite_eq_right hs2]
        by_cases hs3 : st = 3#32
        · rw [ite_eq_left hs3]
          exact dl_dec1N_ok hClean hm3K 4 (dl_dec1N_ok hClean hm3K 2
            (hQ0 a' b' 0#32 0#32 fvSt3 dyn3 H3 m3 hStep03 hFv3 hm3K fun _ =>
              ⟨a'E, b'E, ha'L, hb'L, ha'Rel, hb'Rel, fun h => absurd h (by decide)⟩))
        rw [ite_eq_right hs3]
        refine dl_dec1N_ok hClean hm3K 2 ?_
        have hfl3Le : dyn3.fl.toNat ≤ n := by
          obtain ⟨_, _, hfl3K1, _⟩ := v2Sem_inv_fuel hm3
          dsimp only [k1] at hfl3K1; omega
        have hCp3 := v2CtxCompatCastB_of_callStep hStep03 hCp
        have hwf3 := dl_wf hm3K
        have hS7A' : v2Sort7OrBareSort lps v a'E := by
          rcases hS7T with h7 | ⟨u0, rfl⟩
          · exact v2Sort7OrBareSort_of_sort7 (ha'Rel.2.2.2.2.1 (fun _ => hFv3) h7)
          · rw [ha'Rel.2.2.2.1 u0 rfl]; exact Or.inr ⟨u0, rfl⟩
        have hS7B' : v2Sort7OrBareSort lps v b'E := by
          rcases hS7S with h7 | ⟨u0, rfl⟩
          · exact v2Sort7OrBareSort_of_sort7 (hb'Rel.2.2.2.2.1 (fun _ => hFv3) h7)
          · rw [hb'Rel.2.2.2.1 u0 rfl]; exact Or.inr ⟨u0, rfl⟩
        have hPre' := v2DefEqPre_of_whnf_r hwf3 hCp3 hb'Rel
          (v2DefEqPre_of_whnf_l hwf3 hCp3 ha'Rel hPre)
        refine ihN hfl3Le hm3K ⟨hFv3, hCp3, hS7A', hS7B', ha'L, hb'L, ha'Rel.2.1, hb'Rel.2.1,
          ha'Rel.1, hb'Rel.1, hPre'⟩ fun a'' b'' st' err' fvSt4 dyn4 H4 m4 hst4 hFv4 hm4 hRes4 =>
          hQ0 a'' b'' st' err' fvSt4 dyn4 H4 m4
            (v2SemCallStep_trans (v2Sem_to_noDangling hm)
              (fun q hq => dl_live_full hm q (dl_supp_add1 (dl_supp_add1 hq))) hStep03 hst4)
            hFv4 hm4 fun herr' =>
              let ⟨aE'', bE'', haL'', hbL'', haR'', hbR'', hEq''⟩ := hRes4 herr'
              ⟨aE'', bE'', haL'', hbL'',
               v2SemWhnfRel_trans (v2SemWhnfRel_mono_fvSt hst4.1 ha'Rel) haR'',
               v2SemWhnfRel_trans (v2SemWhnfRel_mono_fvSt hst4.1 hb'Rel) hbR'',
               fun h1 => v2SemDefEqRel_of_whnf_l (v2SemWhnfRel_mono_fvSt hst4.1 ha'Rel)
                 (v2SemDefEqRel_of_whnf_r (v2SemWhnfRel_mono_fvSt hst4.1 hb'Rel) (hEq'' h1))⟩
      have hTryNat : ∀ (onSomeA onSomeB : BitVec 64 → Mem 64 → Prop),
          cCall1 Γc "lk_tc_reduce_nat" t2 i64 (cfg.tc, a, ())
            (fun tvRaw => mAdoptTcOptRes Γc cfg.rt cfg.tc tvRaw
              (fun ec => cDec1N Γc cfg.rt 4 (fun m' => Q (a, b, 3#32, ec, ()) m'))
              (cCall1 Γc "lk_tc_reduce_nat" t2 i64 (cfg.tc, b, ())
                (fun svRaw => mAdoptTcOptRes Γc cfg.rt cfg.tc svRaw
                  (fun ec => cDec1N Γc cfg.rt 4 (fun m' => Q (a, b, 3#32, ec, ()) m'))
                  doStepCont onSomeB)) onSomeA) m2 := by
        intro onSomeA onSomeB
        have hLkRnZero : ∀ {x xE} {Qrn : Post [i64]},
            LiveExprIn H2 x xE → RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R a) b) H2 x →
            ((∃ x' A_ty, TrExprS env cfg.lkenv lps Δ xE x' ∧
                HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx x' A_ty) ∨
             ∃ u0, xE = .sort u0) →
            Qrn (0#64, ()) m2 →
            cCall Γc "lk_tc_reduce_nat" t2 [i64] (cfg.tc, x, ()) Qrn m2 := by
          intro x xE Qrn hxL hRx hxTy hQrn
          have hRnMem : lk_tc_reduce_nat ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_whnfRem
              (by dsimp only [TypeChecker.EngineWpWhnf.lkTcWhnfRemFns]; mfn)
          have hRnWhnf : lk_tc_reduce_nat ∈ TypeChecker.EngineWpWhnf.lkTcWhnfRemFns := by
            dsimp only [TypeChecker.EngineWpWhnf.lkTcWhnfRemFns]; mfn
          have hLeanRnMem : lean__tc_reduce_nat ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_whnfRem
              (by dsimp only [TypeChecker.EngineWpWhnf.lkTcWhnfRemFns]; mfn)
          refine cCall_fullRec_fn (j := 2) (by simp only [kBudget]; omega) hRnMem ?_
          refine lkTcFullRecEnv_whnfRem_intro (k := 1) hRnWhnf ?_
          dsimp only [TypeChecker.EngineWpWhnf.lkTcWhnfRemStepEnv,
            TypeChecker.EngineWpWhnf.lkTcReduceNatSpec]
          refine v2_cWrapExpOE hm2 ?_
          refine cCall_fullRec_fn (j := 1) (by omega) hLeanRnMem ?_
          rcases hxTy with ⟨x', A_ty, htrX, hTX⟩ | ⟨u0, rfl⟩
          · exact v2Dead_reduceNat_false (extInv := extInv) hClean extMono extFramed G.2.1 hNoSh
              hm2 hxL hRx htrX hTX (by simp only [Bool.true_eq_false, ↓reduceIte]; exact hQrn)
          · have hFn0 : lean__tc_reduce_nat ∈ TypeChecker.EngineWpWhnf.lkTcWhnfRemFns := by
              dsimp only [TypeChecker.EngineWpWhnf.lkTcWhnfRemFns]; mfn
            refine lkTcFullRecEnv_whnfRem_intro (k := 0) hFn0 ?_
            dsimp only [TypeChecker.EngineWpWhnf.lkTcWhnfRemStepEnv,
              TypeChecker.EngineWpWhnf.leanTcReduceNatSpec, cCall1]
            refine v2_cCall_clean (ex := Extern.mk "lk_expr_get_app_num_args" t1 [i64])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
              (v2Sem_getAppNumArgs_ok hm2 hxL fun nargs hn0 _ _ _ _ => ?_)
            dsimp only
            have h0 : nargs = 0#64 := BitVec.eq_of_toNat_eq
              (by simpa [Core.ProofsCoreAlgReplace.lkExprAppNumArgs] using hn0)
            rw [h0, ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) = 1#64)),
              ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) = 2#64))]
            simp only [Bool.true_eq_false, ↓reduceIte]; exact hQrn
        have hTyA : (∃ x' A_ty, TrExprS env cfg.lkenv lps Δ tE x' ∧
              HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx x' A_ty) ∨
            ∃ u0, tE = .sort u0 := by
          rcases v2DefEqPre_to_whnfPre_l hPre with ⟨x', A_ty, htrX, _, hTX⟩ | ⟨u0, hEq⟩
          · exact Or.inl ⟨x', A_ty, htrX, hTX⟩
          · exact Or.inr ⟨u0, hEq⟩
        have hTyB : (∃ x' A_ty, TrExprS env cfg.lkenv lps Δ sE x' ∧
              HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx x' A_ty) ∨
            ∃ u0, sE = .sort u0 := by
          rcases v2DefEqPre_to_whnfPre_r hPre with ⟨x', A_ty, htrX, _, hTX⟩ | ⟨u0, hEq⟩
          · exact Or.inl ⟨x', A_ty, htrX, hTX⟩
          · exact Or.inr ⟨u0, hEq⟩
        refine hLkRnZero haL2 (dl_reach_weaken_add1 dl_reach_add1_root) hTyA ?_
        dsimp only
        refine v2_mAdoptTcOptRes (extInv := extInv) hClean extMono extFramed
          (by rw [ite_eq_left rfl]; exact hm2)
          (fun ec H3 m3 hst3 hm3 =>
            dl_dec1N_ok hClean hm3 4 (hQ0 a b 3#32 ec fvSt dyn1 H3 m3
              (v2SemCallStep_trans (v2Sem_to_noDangling hm)
                (fun q hq => dl_live_full hm q (dl_supp_add1 (dl_supp_add1 hq))) hStep02
                (dl_callStep_of_msStep (dl_msStep_drop_add1 (dl_msStep_drop_add1 hst3))))
              hFv (v2TcSemInvB_mono (by dsimp only [k1]; omega) hm3) fun _ =>
              ⟨tE, sE,
               liveExprIn_mono_on hst3 (heapClosed_reach H2 _)
                 (dl_reach_weaken_add1 dl_reach_add1_root) haL2,
               liveExprIn_mono_on hst3 (heapClosed_reach H2 _) dl_reach_add1_root hbL2,
               v2SemWhnfRel_refl hNoT hlcT, v2SemWhnfRel_refl hNoS hlcS,
               fun h => absurd h (by decide)⟩))
          (fun _ hm2a => ?_) (fun h => absurd rfl h)
        refine hLkRnZero hbL2 dl_reach_add1_root hTyB ?_
        dsimp only
        exact v2_mAdoptTcOptRes (extInv := extInv) hClean extMono extFramed
          (by rw [ite_eq_left rfl]; exact hm2a)
          (fun ec H3 m3 hst3 hm3 =>
            dl_dec1N_ok hClean hm3 4 (hQ0 a b 3#32 ec fvSt dyn1 H3 m3
              (v2SemCallStep_trans (v2Sem_to_noDangling hm)
                (fun q hq => dl_live_full hm q (dl_supp_add1 (dl_supp_add1 hq))) hStep02
                (dl_callStep_of_msStep (dl_msStep_drop_add1 (dl_msStep_drop_add1 hst3))))
              hFv (v2TcSemInvB_mono (by dsimp only [k1]; omega) hm3) fun _ =>
              ⟨tE, sE,
               liveExprIn_mono_on hst3 (heapClosed_reach H2 _)
                 (dl_reach_weaken_add1 dl_reach_add1_root) haL2,
               liveExprIn_mono_on hst3 (heapClosed_reach H2 _) dl_reach_add1_root hbL2,
               v2SemWhnfRel_refl hNoT hlcT, v2SemWhnfRel_refl hNoS hlcS,
               fun h => absurd h (by decide)⟩))
          (fun _ _ => hDoStep) (fun h => absurd rfl h)
      have hChkEager : ∀ (P : Mem 64 → Prop), P m2 →
          mRd32 (cfg.tc + 36#64) (fun er m5 => if er ≠ 0#32 then P m5 else doStepCont m5) m2 := by
        intro P hP
        dsimp only [mRd32]
        obtain ⟨Re, hRe, _⟩ := v2Sem_inv_eager hm2
        refine ⟨dyn1.er, Re, hRe, ?_⟩
        by_cases her : dyn1.er ≠ 0#32
        · rw [ite_eq_left her]; exact hP
        · rw [ite_eq_right her]; exact hDoStep
      dsimp only [cCall1]
      refine v2_cCall_clean (ex := Extern.mk "lk_expr_has_fvar" t1 [i32])
        hClean mext_hasFvar (by decide) (by decide) (v2Sem_to_roDisj hm2)
        (v2Sem_hasFvar_ok hm2 haL2 fun hfa _ => ?_)
      dsimp only; intro _
      by_cases haF : hfa ≠ 0#32
      · rw [ite_eq_left haF]; exact hChkEager _ (hTryNat _ _)
      rw [ite_eq_right haF]
      refine v2_cCall_clean (ex := Extern.mk "lk_expr_has_fvar" t1 [i32])
        hClean mext_hasFvar (by decide) (by decide) (v2Sem_to_roDisj hm2)
        (v2Sem_hasFvar_ok hm2 hbL2 fun hfb _ => ?_)
      dsimp only; intro _
      by_cases hbF : hfb ≠ 0#32
      · rw [ite_eq_left hbF]; exact hChkEager _ (hTryNat _ _)
      · rw [ite_eq_right hbF]; exact hTryNat _ _
  exact ⟨dyn.fl.toNat + 1, hLoop dyn.fl.toNat (Nat.le_refl _) hm hInv hQ⟩

end

#assert_std3 v2_mTcUnfoldWhnfCore
#assert_std3 v2Rank_lazyDeltaReductionStep
#assert_std3 v2Rank_lazyDeltaReduction

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqDelta
