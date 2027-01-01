/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicWhnf
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqInfer
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqSteps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3c
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 4: Core TC Steps
(`SingleFile/UnivV2ArbCircuitDeclHooksTcCore`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Proves compiled `lkTcFullRecEnv` stepping theorems preserving `AkfTcInv`:
1. `akf_leanWhnfCoreEasy_ok`, `akf_whnfCoreEasy_ok`: `lk_tc_whnf_core` on easy tags (`3/4/6/7/9`).
2. `akf_ensureSortCore_sort_ok`, `akf_lkEnsureSort_sort_ok`, `akf_ensurePi_pi_ok`: tag-fastpath
   `ensure_sort` / `ensure_pi`.
3. `akf_quickDefEq_ok`, `akf_leanIsDefEq_quickEqv_ok`, `akf_lkIsDefEq_quickEqv_ok`:
   `quick_is_def_eq` & quick-eqv `is_def_eq`.
4. `akf_inferLit_ok`, `akf_inc_expr_ok`, `akf_inferSort_ok`, `akf_inferConst_ok`: leaf type
    inference
   for all literals, `.sort u`, and all 9 pinned / `Eq` constants (`io = false` and `io = true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksTcCore

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Spec
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.State
open TypeChecker.EngineProofs (lkTypeCheckerMem)
open TypeChecker.EngineWpCore (lkTcWhnfCoreSpec leanTcWhnfCoreSpec lkTcEnsureSortSpec
  leanTcEnsureSortSpec leanTcEnsureSortCoreSpec leanTcEnsurePiSpec leanTcEnsurePiCoreSpec
  lkTcIsDefEqSpec leanTcIsDefEqSpec leanTcInferLitSpec leanTcInferConstantSpec
  leanTcInferConstAfterCi leanTcCheckLevelsLoop leanTcInferTypeCoreSpec leanTcInferCoreCache
  cWrapExpE cWrapExpB mAdoptExpr)
open TypeChecker.EngineWpCore2 (lkTcCoreRecFns leanTcQuickIsDefEqSpec leanTcQuickAfterEqv)
open TypeChecker.EngineWpWhnf (leanTcWhnfCoreCachedSpec lkTcWhnfRemFns)
open TypeChecker.EngineWpDefEq3 (lkTcDefEqExtFns leanTcIsDefEqCoreSpec)
open TypeChecker.EngineWpFullRec
  (lkTcFullRecMod lkTcFullRecExterns lkTcFullRecEnv lkTcFullRecBelow_iff lkTcFullStepPrev
   lkTcFullRecEnv_core_intro lkTcFullRecEnv_whnfRem_intro lkTcFullRecEnv_defEqExt_intro
   lkTcFullRecMod_mem_core lkTcFullRecMod_mem_whnfRem lkTcFullRecMod_mem_defEqExt)
open TypeChecker.EngineWpState (SpecMono)
open Kernel Wp Wp2 FullWpCanon FullWpL2Api NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase
  (LkHeapExt LkLiveObjAtH LiveLevelsIn liveExprIn_liveObjAtH liveExprIn_lkObjTagSpec
   liveCtor_ctorGetSpec lkExprTag)
open UnivTcTotalTermBase (MsStep msStep_refl msStep_of_heapExt msStep_weaken_add1 RcReachMs
  liveExprIn_msStep liveExprIn_ne_zero)
open UnivTcTotalTermEnv (msLocRc)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivMpzBoundLeBase
open UnivMpzBoundLeNats (LkLevelNatsBound liveLevelIn_to_natsBound liveLevelIn_natsBound_mpzOnReach
  liveExprIn_natsBound_mpzOnReach lkHeapMpzBoundWfOnReach_rcAdd1)
open UnivMpzBoundLeReach
open UnivMpzBoundLeLInstLvl1 (lkAlgLe_level_mk_succ lkAlgLe_expr_mk_sort)
open UnivMpzBoundLeLvlChk2 (lkLevelCheckStructuralLeSpec)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_extra
  sfMpzBoundLeExtraSpecs)
open UnivMpzBoundLePart1Cache (liveExprIn_of_strictSub)
open UnivMpzBoundLePart3c (msReach_natSizeInBytes_ok)
open UnivMetaIndPreserveWitnessHelpers (lkEqIndValW lkEqReflValW)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b)
open UnivV2PinDynSem UnivV2PinDynCb UnivV2PinDynKissat
open UnivV2KissatSoundCb
open UnivV2Tc4Part2PolyRel (v2ExprInstRel v2LevelInstRel v2LevelListInstRel)
open UnivV2LiveKissatHitDefEqBase
open UnivV2LiveKissatHitDefEqOps
open UnivV2LiveKissatHitDefEqInfer (khds_tcStRt khds_tcStPool)
open UnivV2LiveKissatFileBase (kfEq1PiTy kfEqRefl1PiTy KfEqEnvOk)
open UnivV2LiveKissatFileCache
open UnivV2LiveKissatFileOps (kfLitTyExpr kf_dec1_ok kf_dec1N_ok)
open UnivV2ArbCircuitKissatPin (kwPinSpecsArb)
open UnivV2ArbCircuitDeclHooksBase
open UnivV2ArbCircuitDeclHooksCache
open UnivV2ArbCircuitDeclHooksOps
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2ArbCircuitDeclHooksTcCore leaked arch imports: {arch.toList}"

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn))

local macro "mem_extra_idx_kftc" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 0. Private Helpers: `v2ExprInstRel` Exact Evaluation, `levelMkSucc`, `exprMkSort`,
`checkLevel`, & `AkfTcInv` `MsStep` Transitivity -/

private theorem kftc_expr_eqv_refl :
    ∀ {e : LkExpr}, LkExprEmptyMData e → e.eqv e = true := by
  have hAux : ∀ (b : Bool) (e : LkExpr), LkExprEmptyMData e → e.eqWith b e = true := by
    intro b e; induction e with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intro _; simp [LkExpr.eqWith]
    | app _ _ ihf iha => rintro ⟨hf, ha⟩; simp [LkExpr.eqWith, ihf hf, iha ha]
    | lam _ _ _ _ ihd ihb | forallE _ _ _ _ ihd ihb =>
      rintro ⟨hd, hb⟩; simp [LkExpr.eqWith, ihd hd, ihb hb]
    | letE _ _ _ _ _ iht ihv ihb =>
      rintro ⟨ht, hv, hb⟩; simp [LkExpr.eqWith, iht ht, ihv hv, ihb hb]
    | mdata md _ ih => rintro ⟨rfl, he⟩; simp [LkExpr.eqWith, lkMDataBeq, ih he]
    | proj _ _ _ ih => intro he; simp [LkExpr.eqWith, ih he]
  exact fun {e} h => hAux false e h

private theorem kftc_liveNameIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => exact Or.inr (Or.inl (by rw [h]; decide))
  | str _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩)) (fun ⟨_, hp, _⟩ => nomatch hp)
  | num _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩)) (fun ⟨_, hp, _⟩ => nomatch hp)

private theorem kftc_liveLevelIn_of_strictSub {H_sub H : LkHeapMap} {roots : BitVec 64 → Prop}
    {p : BitVec 64} {u : LkLevel} (hSub : LkHeapStrictSub H_sub H roots)
    (hp : HeapReach H roots p) (hu : LiveLevelIn H p u) : LiveLevelIn H_sub p u := by
  have hle : LkHeapLeOn (HeapReach H roots) H H_sub := fun q o hq ho =>
    ⟨o, hSub.2.2.2 q o hq ho, rfl, rfl, rfl, rfl⟩
  exact liveLevelIn_mono_on hle (heapClosed_reach H roots) hp hu

private theorem kftc_liveLpsIn_of_strictSub {H_sub H : LkHeapMap} {roots : BitVec 64 → Prop}
    {p : BitVec 64} {lps : List LkName} (hSub : LkHeapStrictSub H_sub H roots)
    (hp : HeapReach H roots p) (hlps : LiveLpsIn H p lps) : LiveLpsIn H_sub p lps := by
  have hle : LkHeapLeOn (HeapReach H roots) H H_sub := fun q o hq ho =>
    ⟨o, hSub.2.2.2 q o hq ho, rfl, rfl, rfl, rfl⟩
  exact liveLpsIn_mono_on hle (heapClosed_reach H roots) hp hlps

private theorem kftc_liveCtor_objTag {rt p : BitVec 64} {H : LkHeapMap} {t : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p t objs sc)
    (ht : t < 256) (hQ : Q (BitVec.ofNat 32 t, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  obtain ⟨hdr, _, htag, _, _, hmC⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv hc
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hc.2.1]; decide)]
  have hEq : hdr.tag.setWidth 32 = BitVec.ofNat 32 t := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega), Nat.mod_eq_of_lt (by omega), htag]
  exact ⟨hdr, _, by fperm hmC, hEq ▸ hQ⟩

private theorem kftc_lvlInst_nil {u ru : LkLevel} (h : v2LevelInstRel [] [] u ru) : ru = u := by
  cases u <;> simpa [v2LevelInstRel] using h

private theorem kftc_lvlListInst_nil :
    ∀ {us rus : List LkLevel}, v2LevelListInstRel [] [] us rus → rus = us
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => False.elim h
  | _ :: _, _ :: _, ⟨ha, hb⟩ => by rw [kftc_lvlInst_nil ha, kftc_lvlListInst_nil hb]

private theorem kftc_exprInst_nil : ∀ {e rE : LkExpr}, v2ExprInstRel [] [] e rE → rE = e
  | .bvar _, _, h | .fvar _, _, h | .mvar _, _, h | .lit _, _, h => h
  | .sort _, _, ⟨_, hu, rfl⟩ => by rw [kftc_lvlInst_nil hu]
  | .const _ _, _, ⟨_, hus, rfl⟩ => by rw [kftc_lvlListInst_nil hus]
  | .app _ _, _, ⟨_, _, hf, ha, rfl⟩ => by rw [kftc_exprInst_nil hf, kftc_exprInst_nil ha]
  | .lam _ _ _ _, _, ⟨_, _, hd, hb, rfl⟩
  | .forallE _ _ _ _, _, ⟨_, _, hd, hb, rfl⟩ => by
    rw [kftc_exprInst_nil hd, kftc_exprInst_nil hb]
  | .letE _ _ _ _ _, _, ⟨_, _, _, ht, hv, hb, rfl⟩ => by
    rw [kftc_exprInst_nil ht, kftc_exprInst_nil hv, kftc_exprInst_nil hb]
  | .mdata _ _, _, ⟨_, he, rfl⟩ | .proj _ _ _, _, ⟨_, he, rfl⟩ => by rw [kftc_exprInst_nil he]

private theorem kftc_eq1_inst {rE : LkExpr}
    (h : v2ExprInstRel [lkStrName1 "u"] [.succ .zero] lkEqIndValW.toConstantVal.type rE) :
    rE = kfEq1PiTy := by
  unfold lkEqIndValW at h; unfold kfEq1PiTy
  rcases h with ⟨_, _, h1, ⟨_, _, h2, ⟨_, _, h3, h4, rfl⟩, rfl⟩, rfl⟩
  rcases h1 with ⟨_, hu1, rfl⟩; simp [v2LevelInstRel, lkLookupParam] at hu1; subst hu1
  subst h2; subst h3
  rcases h4 with ⟨_, hu4, rfl⟩; simp [v2LevelInstRel] at hu4; subst hu4; rfl

private theorem kftc_eqRefl1_inst {rE : LkExpr}
    (h : v2ExprInstRel [lkStrName1 "u"] [.succ .zero] lkEqReflValW.toConstantVal.type rE) :
    rE = kfEqRefl1PiTy := by
  unfold lkEqReflValW at h; unfold kfEqRefl1PiTy
  rcases h with ⟨_, _, h1, ⟨_, _, h2, h3, rfl⟩, rfl⟩
  rcases h1 with ⟨_, hu1, rfl⟩; simp [v2LevelInstRel, lkLookupParam] at hu1; subst hu1
  subst h2
  rcases h3 with ⟨_, _, ⟨_, _, ⟨_, _, hc, ha1, rfl⟩, ha2, rfl⟩, ha3, rfl⟩
  rcases hc with ⟨us', hus, rfl⟩
  cases us' with
  | nil => exact False.elim hus
  | cons u1 us1 =>
    rcases hus with ⟨hu, hnil⟩; simp [v2LevelInstRel, lkLookupParam] at hu; subst hu
    cases us1 with
    | nil => subst ha1; subst ha2; subst ha3; rfl
    | cons _ _ => exact False.elim hnil

private theorem kftc_algLe_consume {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R
    R_out A F d k m}
    {P : Prop} (hsub : ∀ q, R_out q ≤ R q)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hK : ∀ (H_real : LkHeapMap) (ext : AllocMap) (R_loc : BitVec 64 → Nat)
        (F_rest : Mem 64 → Prop),
      let R_tot := fun q => R_loc q + rcFull cfg.R_env R q
      let R_totOut := fun q => R_loc q + rcFull cfg.R_env R_out q
      LkHeapStrictSub H H_real (rcSupp R_tot) →
      LkExtFramed ext F_rest → LkAlgHeapInvLe cfg.M H_real R_tot →
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty ext ⋆ F_rest) m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H_real (rcSupp R_totOut)) H_real H' →
        LkAlgHeapInvLe cfg.M H' (if r = 0#64 then R_totOut else rcAdd1 R_totOut r) →
        LkHeapMpzBoundWfOnReach H'
          (rcSupp (if r = 0#64 then R_totOut else rcAdd1 R_totOut r)) →
        (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆ F_rest) m' →
        ∃ H'_sub, MsStep cfg.R_env R_out (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H'_sub) ∧
          LkHeapStrictSub H'_sub H'
            (rcSupp (if r = 0#64 then R_totOut else rcAdd1 R_totOut r)) ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H'_sub
            (if r = 0#64 then R_out else rcAdd1 R_out r) A F d k m') → P) : P := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hmF, hAF, hFrF, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
    hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let ext := allocMapUnion A_base A
  let F_rest := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  have hFr : LkExtFramed ext F_rest :=
    msReachEx_extFramed (dyn := dyn) (ngPfx := ngPfx) (ngIdx := ngIdx)
      hRaw (extFramed hmExt) hcsWf hFrF
  refine hK H_real ext R_loc F_rest hSub hFr ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    hmem fun r H' m' hle hSt' hB' hm' => ?_
  have hEqR : (if r = 0#64 then fun q => R_loc q + rcFull cfg.R_env R_out q
      else rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R_out q) r) =
      fun q => R_loc q + rcFull cfg.R_env (if r = 0#64 then R_out else rcAdd1 R_out r) q := by
    by_cases hr0 : r = 0#64
    · simp only [hr0, ↓reduceIte]
    · simp only [hr0, ↓reduceIte]; exact khd_rcAdd1_eq R_loc cfg.R_env R_out r
  let H'_sub := lkHeapReachPart H'
    (rcSupp (if r = 0#64 then fun q => R_loc q + rcFull cfg.R_env R_out q
      else rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R_out q) r))
  have hSub' := lkHeapReachPart_strictSub hB'
  have hSubOut : LkHeapStrictSub H H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R_out q)) :=
    ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr ho =>
      hSub.2.2.2 p o (heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp, rcFull, R_loc] at hq ⊢; have := hsub q; omega) p hr) ho⟩
  have hMs : MsStep cfg.R_env R_out H H'_sub :=
    kfc_strictSub_msStep hSubOut hle
      (fun q hq => by dsimp only [rcSupp, rcFull, R_loc] at hq ⊢; omega)
      (fun q hq => by
        by_cases hr0 : r = 0#64
        · simp only [hr0, ↓reduceIte]; dsimp only [rcSupp, rcFull, R_loc] at hq ⊢; omega
        · simp only [hr0, ↓reduceIte]; dsimp only [rcSupp, rcFull, rcAdd1, R_loc] at hq ⊢
          split <;> omega)
  have hLiveOut : ∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env R_out q) p →
      LkLiveObjAtH H_real p := fun p hp =>
    hLive p (by dsimp only [rcSupp, rcFull, R_loc] at hp ⊢; have := hsub p; omega)
  exact ⟨H'_sub, msStep_mask hMs, hSub',
    akf_repack_sameCs_direct extMono hC hmF hAF hFrF hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC
      hdisjBA hnd hLiveOut hcsWf hfl herr0 hlen hch hlp hng hngIdx hle
      (hEqR ▸ hSt') (hEqR ▸ hSub') hm'⟩

private theorem kftc_levelMkSucc_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H
    R A F d k u uE m}
    {Q : Post [i64]}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H (rcAdd1 R u) A F d
      k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' (if r = 0#64 then R
        else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → LiveLevelIn H' r (.succ uE) ∧ (LkLevel.succ uE).DepthBounded) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_level_mk_succ" [i64, i64] [i64] (cfg.rt, u, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLvlMkSuccExt
  refine kftc_algLe_consume (R_out := R) (fun q => by unfold rcAdd1; split <;> omega) hm
    (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hEq := khd_rcAdd1_eq R_loc cfg.R_env R u
  have huNb : LkLevelNatsBound uE := liveLevelIn_to_natsBound hSub.2.1 hu
  have huR : LiveLevelIn H_real u uE := liveLevelIn_mono (lkHeapStrictSub_le hSub) hu
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) :=
    kfc_mpzOnReach_mono_roots (lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1)
      fun q hq => by dsimp only [rcSupp, R_tot0, rcFull, rcAdd1] at hq ⊢; split <;> omega
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by dsimp only [rcSupp, R_tot0, rcFull, rcAdd1] at hq ⊢; split <;> omega)
  refine lkAlgLe_level_mk_succ hFr (hEq ▸ hSt) huR hdb hmTZ fun r H' m' hle hSt' hm' hres => ?_
  have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveLevelIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2.1 huNb)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    let ⟨_, hL, hdb'⟩ := hres hr0
    ⟨kftc_liveLevelIn_of_strictSub hSub'
      (TwoZoneReach.root (by
        rw [ite_eq_right hr0]; dsimp only [rcSupp, rcAdd1]; rw [ite_eq_left rfl]; omega)) hL, hdb'⟩

private theorem kftc_exprMkSort_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H
    R A F d k u uE m}
    {Q : Post [i64]}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H (rcAdd1 R u) A F d
      k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' (if r = 0#64 then R
        else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_mk_sort" [i64, i64] [i64] (cfg.rt, u, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hMkSortExt
  refine kftc_algLe_consume (R_out := R) (fun q => by unfold rcAdd1; split <;> omega) hm
    (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hEq := khd_rcAdd1_eq R_loc cfg.R_env R u
  have huNb : LkLevelNatsBound uE := liveLevelIn_to_natsBound hSub.2.1 hu
  have huR : LiveLevelIn H_real u uE := liveLevelIn_mono (lkHeapStrictSub_le hSub) hu
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) :=
    kfc_mpzOnReach_mono_roots (lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1)
      fun q hq => by dsimp only [rcSupp, R_tot0, rcFull, rcAdd1] at hq ⊢; split <;> omega
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by dsimp only [rcSupp, R_tot0, rcFull, rcAdd1] at hq ⊢; split <;> omega)
  refine lkAlgLe_expr_mk_sort hFr (hEq ▸ hSt) huR hdb hmTZ fun r H' m' hle hSt' hm' hres => ?_
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle
    hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2 trivial huNb)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    liveExprIn_of_strictSub hSub'
      (TwoZoneReach.root (by
        rw [ite_eq_right hr0]; dsimp only [rcSupp, rcAdd1]; rw [ite_eq_left rfl]; omega))
      (hres hr0).2

private theorem kftc_checkLevel_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H
    R A F d k u uE m}
    {Q : Post [i32]}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hu : LiveLevelIn H u uE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (r = 0#32 → SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' R A F d k m') →
      (r ≠ 0#32 → H' = H ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R
        A F d k m') →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_check_level" [i64, i64] [i32] (cfg.tc, u, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := TypeChecker.EngineWpState2.lkTcCheckLevelSpec
    lkLevelCheckStructuralLeSpec) (by mem_extra_idx_kftc 12)
  dsimp only [TypeChecker.EngineWpState2.lkTcCheckLevelSpec, TypeChecker.EngineWpState.lkCps]
  have hm0 := hm
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  refine ⟨dyn.lpP, _, by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases hlp0 : dyn.lpP = 0#64
  · rw [ite_eq_left hlp0]
    exact hQ 1#32 H m (msStep_refl _ _ _) (fun h => by cases h) (fun _ => ⟨rfl, hm0⟩)
  · rw [ite_eq_right hlp0]
    rcases hlp with h0 | ⟨lps, hlps, hlpR⟩
    · exact absurd h0 hlp0
    · refine ⟨cfg.st, cfg.rt, cfg.pool, _,
        by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
      dsimp only [lkLevelCheckStructuralLeSpec]
      have hExtFr := msReachEx_extFramed (dyn := dyn) (ngPfx := ngPfx) (ngIdx := ngIdx)
        hRaw (extFramed hmExt) hcsWf hFr
      have huNb : LkLevelNatsBound uE := liveLevelIn_to_natsBound hSub.2.1 hu
      have huR : LiveLevelIn H_real u uE := liveLevelIn_mono (lkHeapStrictSub_le hSub) hu
      have hlpsH : LiveLpsIn H dyn.lpP lps := by
        rcases hlpR with h1 | hR
        · rw [h1] at hlps ⊢; cases lps with
          | nil => exact rfl
          | cons _ _ => rcases hlps with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
        · exact kftc_liveLpsIn_of_strictSub hSub
            (heapReach_mono_root (fun q hq => by dsimp only [rcSupp, rcFull] at hq ⊢; omega) _ hR)
            hlps
      have hlpsNb : ∀ nm ∈ lps, UnivMpzBoundLeNats.LkNameNatsBound nm := by
        have hAux : ∀ (ls : List LkName) (p : BitVec 64), LiveLpsIn H p ls →
            ∀ nm ∈ ls, UnivMpzBoundLeNats.LkNameNatsBound nm := by
          intro ls; induction ls with
          | nil => intro _ _ _ h; cases h
          | cons x xs ih =>
            intro p hp nm hn; rcases hp with ⟨_, _, _, hx, htl⟩
            rcases List.mem_cons.mp hn with rfl | hmem'
            · exact UnivMpzBoundLeNats.liveNameIn_to_natsBound hSub.2.1 hx
            · exact ih _ htl nm hmem'
        exact hAux lps dyn.lpP hlpsH
      refine ⟨cfg.rtNe, H_real, uE, lps, allocMapUnion A_base A, _, hmpzLe, hcsSz, huR, hlps,
        huNb, hlpsNb, hExtFr, hmem, fun undef m' _ hUndef hm' => ?_⟩
      have hInv' : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k
        m' :=
        ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
         hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
         hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
         hch, Or.inr ⟨lps, hlps, hlpR⟩, hng, hngIdx, hm'⟩
      by_cases hr0 : undef = 0#64
      · rw [ite_eq_left hr0]
        exact hQ 1#32 H m' (msStep_refl _ _ _) (fun h => by cases h) (fun _ => ⟨rfl, hInv'⟩)
      · rw [ite_eq_right hr0]
        have hSet0 : ∀ code : BitVec 32, code ≠ 0#32 →
            TypeChecker.EngineProofs.lkTcSetErrSpec (cfg.tc, code, 0#64, 0#64, 0#64, ()) m'
              (fun () m2 => Q (0#32, ()) m2) (fun _ _ _ _ => False) := fun code hc =>
          msReach_setErr0_sameH (akf_inv_to_ms hInv') hc fun m2 hI2 =>
            hQ 0#32 H m2 (msStep_refl _ _ _) (fun _ => hI2) (fun h => absurd rfl h)
        by_cases hu2 : undef = 2#64
        · rw [ite_eq_left hu2]; exact hSet0 15#32 (by decide)
        · rw [ite_eq_right hu2]
          by_cases hu4 : undef = 4#64
          · rw [ite_eq_left hu4]; exact hSet0 4#32 (by decide)
          · rw [ite_eq_right hu4]
            by_cases hu6 : undef = 6#64
            · rw [ite_eq_left hu6]; exact hSet0 13#32 (by decide)
            · rw [ite_eq_right hu6]
              rcases hUndef hr0 with h | h | h | hsc | ⟨hL, nm, hnmR, hnmNb⟩
              · exact absurd h hu2
              · exact absurd h hu4
              · exact absurd h hu6
              · exact msReach_setErr_spec (extInv := extInv) (akf_inv_to_ms hInv')
                  (fun hle h => extMono hle h) (by decide) (Or.inl rfl) (Or.inl rfl)
                  (Or.inr (Or.inl hsc)) fun H2 m2 he2 hm2 =>
                    hQ 0#32 H2 m2 (msStep_mask (msStep_of_heapExt he2))
                      (fun _ => hm2) (fun h => absurd rfl h)
              · let R_tot0 := fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
                  rcFull cfg.R_env R q
                let roots' : BitVec 64 → Prop := fun q => rcSupp R_tot0 q ∨ q = undef
                have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
                have hBnm := UnivMpzBoundLeNats.liveNameIn_natsBound_mpzOnReach hwf hmpzLe
                  hnmR hnmNb
                have hBaug : LkHeapMpzBoundWfOnReach H_real roots' := by
                  have hSplit : ∀ q, HeapReach H_real roots' q →
                      HeapReach H_real (rcSupp R_tot0) q ∨ HeapReach H_real (Eq undef) q := by
                    intro q hq; induction hq with
                    | root h0 =>
                      rcases h0 with h1 | rfl
                      · exact Or.inl (TwoZoneReach.root h1)
                      · exact Or.inr (TwoZoneReach.root rfl)
                    | step _ hedge ih =>
                      rcases ih with h1 | h2
                      · exact Or.inl (TwoZoneReach.step h1 hedge)
                      · exact Or.inr (TwoZoneReach.step h2 hedge)
                  refine ⟨hB0.1, fun p o a s d ls c hr hp hpay => ?_⟩
                  rcases hSplit p hr with h1 | h2
                  · exact hB0.2 p o a s d ls c h1 hp hpay
                  · exact hBnm.2 p o a s d ls c h2 hp hpay
                let H_aug := lkHeapUnionReach H H_real roots'
                have hSubAugAll := lkHeapUnionReach_strictSub hSub hnd hwf
                  (LkHeapLe.refl H_real) hBaug
                have hSubAug : LkHeapStrictSub H_aug H_real (rcSupp R_tot0) :=
                  ⟨hSubAugAll.1, hSubAugAll.2.1, hSubAugAll.2.2.1,
                    fun p o hr hp => hSubAugAll.2.2.2 p o
                      (heapReach_mono_root (fun _ hq => Or.inl hq) p hr) hp⟩
                have hextAug : LkHeapExt H H_aug :=
                  lkHeapUnionReach_ext hSub (LkHeapExt.refl H_real)
                have hm1Aug : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H_aug R A F d k m' :=
                  ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
                   nodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSubAug, hdisjRE, hdisjRC, hdisjEC,
                   hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0,
                   hd1, hd2, hd3, hlen, hch, Or.inr ⟨lps, hlps, hlpR⟩, hng, hngIdx, hm'⟩
                have huLive : LkLiveObjAtH H_aug undef := by
                  rcases hL with h0 | hsc | ⟨ou, hou⟩
                  · exact Or.inl h0
                  · exact Or.inr (Or.inl hsc)
                  · exact Or.inr (Or.inr ⟨ou, hSubAugAll.2.2.2 undef ou
                      (TwoZoneReach.root (Or.inr rfl)) hou⟩)
                exact msReach_setErr_spec (extInv := extInv) hm1Aug
                  (fun hle h => extMono hle h) (by decide) (Or.inl rfl) (Or.inl rfl) huLive
                  fun H2 m2 he2 hm2 =>
                    hQ 0#32 H2 m2 (msStep_mask (msStep_of_heapExt (LkHeapExt.trans hextAug he2)))
                      (fun _ => hm2) (fun h => absurd rfl h)

/-! ## 1. Easy WHNF, `ensure_sort`, `ensure_pi`, `quick_is_def_eq`, & Quick-Eqv `is_def_eq` -/

public section

/-- `lean__tc_whnf_core` on easy tags (`3 = .sort`, `4 = .const`, `6 = .lam`, `7 = .forallE`,
`9 = .lit`) at depth `2`, preserving `AkfTcInv`. -/
theorem akf_leanWhnfCoreEasy_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase
    extInv H R A F d kf e eE
    cr cp m} {Q : Post [.bool, i64, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e eE)
    (hEasy : lkExprTag eE = 3 ∨ lkExprTag eE = 4 ∨ lkExprTag eE = 6 ∨
      lkExprTag eE = 7 ∨ lkExprTag eE = 9)
    (hQ : ∀ ok r ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' R A F
        d kf m') →
      (ok = true → r = e ∧ ∃ kf', kf' + 1 ≤ kf ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R e) A F d
          kf' m') →
      Q (ok, r, ec, ()) m') :
    lkTcFullRecEnv Γext 2 "lean__tc_whnf_core" [i64, i64, i64, .bool, .bool] [.bool, i64, i32]
      (cfgMs.rt, cfgMs.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnC : lean__tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnW : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnC ?_
  change leanTcWhnfCoreSpec (lkTcFullStepPrev Γext 1)
    (cfgMs.rt, cfgMs.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcWhnfCoreSpec]
  refine ⟨Q, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnW),
    (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
      lkTcFullRecEnv_whnfRem_intro hFnW ?_⟩⟩, fun _ _ hp => hp⟩
  change leanTcWhnfCoreCachedSpec (lkTcFullStepPrev Γext 0)
    (cfgMs.rt, cfgMs.tc, e, cr, cp, true, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcWhnfCoreCachedSpec]
  refine akf_scopedEnter_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm
    (fun m1 hI1 => akf_tcErrCode_ok
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
      hI1 (by decide) fun ec m2 hI2 =>
        hQ false 0#64 ec H m2 (msStep_refl _ _ _) (fun _ => hI2) (fun h => by cases h))
    fun kf' m1 hkf' hI1 => ?_
  have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
      (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = BitVec.ofNat 32 (lkExprTag eE) ∧ m' = m1)
        (msReach_to_liveHeapInv (akf_inv_to_ms hI1)) he ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
  rintro ⟨tg, ⟨⟩⟩ m1b ⟨rfl, hm1b⟩; subst m1b
  have hDisj : BitVec.ofNat 32 (lkExprTag eE) = 0#32 ∨ BitVec.ofNat 32 (lkExprTag eE) = 3#32 ∨
      BitVec.ofNat 32 (lkExprTag eE) = 2#32 ∨ BitVec.ofNat 32 (lkExprTag eE) = 7#32 ∨
      BitVec.ofNat 32 (lkExprTag eE) = 4#32 ∨ BitVec.ofNat 32 (lkExprTag eE) = 6#32 ∨
      BitVec.ofNat 32 (lkExprTag eE) = 9#32 := by
    rcases hEasy with h | h | h | h | h
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]))))))
  rw [ite_eq_left hDisj]
  exact ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
    (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
      (akf_inc_ok (extInv := extInv) extMono hI1 (liveExprIn_liveObjAtH he) fun H2 m2 hMs2 hI2 =>
        akf_recExit_ok hI2 fun m3 hI3 =>
          hQ true e 0#32 H2 m3 hMs2 (fun h => by cases h) fun _ => ⟨rfl, kf', hkf', hI3⟩)),
    fun _ _ hp => hp⟩

/-- `lk_tc_whnf_core` on easy tags (`3/4/6/7/9`) at depth `3`, preserving `AkfTcInv`. -/
theorem akf_whnfCoreEasy_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H
    R A F d kf e eE
    cr cp m} {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e eE)
    (hEasy : lkExprTag eE = 3 ∨ lkExprTag eE = 4 ∨ lkExprTag eE = 6 ∨
      lkExprTag eE = 7 ∨ lkExprTag eE = 9)
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (r = 0#64 → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' R A F d
        kf m') →
      (r ≠ 0#64 → r = e ∧ ∃ kf', kf' + 1 ≤ kf ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R e) A F d
          kf' m') →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext 3 "lk_tc_whnf_core" [i64, i64, i32, i32] [i64]
      (cfgMs.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 2 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnLk : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLn : lean__tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnLk ?_
  change lkTcWhnfCoreSpec (lkTcFullStepPrev Γext 2) (cfgMs.tc, e, cr, cp, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [lkTcWhnfCoreSpec, cWrapExpE, TypeChecker.EngineWpCore.mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hm)
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  refine ⟨_, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
    (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
      akf_leanWhnfCoreEasy_ok (extInv := extInv) extMono hLiftExt hm he hEasy
        fun ok r ec H1 m1 hMs1 hF1 hT1 => by
        cases ok
        · simp only [↓reduceIte]
          exact akf_ensureErr_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            (hF1 rfl) fun m2 hI2 => hQ 0#64 H1 m2 hMs1 (fun _ => hI2) (fun h => absurd rfl h)
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hrEq, kf', hkf', hI1⟩ := hT1 rfl; subst r
          exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            (hQ e H1 m1 hMs1 (fun h => absurd h (liveExprIn_ne_zero he))
              fun _ => ⟨rfl, kf', hkf', hI1⟩)⟩⟩, fun _ _ hp => hp⟩

/-- Tag-`3#32` fastpath for `lean__tc_ensure_sort_core` / `lean__tc_ensure_sort` /
`lk_tc_ensure_sort` on any `.sort uE`, preserving `AkfTcInv`. -/
theorem akf_ensureSortCore_sort_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase
    extInv H R A F d kf
    e uE orig m} {Q : Post [.bool, i64, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e (.sort uE))
    (hQ : ∀ H' m', MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R e) A F d
        kf m' →
      Q (true, e, 0#32, ()) m') :
    lkTcFullRecEnv Γext 1 "lean__tc_ensure_sort_core" [i64, i64, i64, i64] [.bool, i64, i32]
      (cfgMs.rt, cfgMs.tc, e, orig, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFn : TypeChecker.Whnf.lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFn ?_
  change leanTcEnsureSortCoreSpec (lkTcFullStepPrev Γext 0)
    (cfgMs.rt, cfgMs.tc, e, orig, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcEnsureSortCoreSpec]
  have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
      (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 3#32 ∧ m' = m)
        (msReach_to_liveHeapInv (akf_inv_to_ms hm)) he ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; rw [ite_eq_left rfl]
  exact ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
    (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
      (akf_inc_ok (extInv := extInv) extMono hm (liveExprIn_liveObjAtH he) hQ)),
    fun _ _ hp => hp⟩

theorem akf_lkEnsureSort_sort_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase
    extInv H R A F d kf
    e uE orig m} {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e (.sort uE))
    (hQ : ∀ H' m', MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R e) A F d
        kf m' →
      Q (e, ()) m') :
    lkTcFullRecEnv Γext 3 "lk_tc_ensure_sort" [i64, i64, i64] [i64]
      (cfgMs.tc, e, orig, ()) m Q (fun _ _ _ _ => False) := by
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnLk : lk_tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnES : lean__tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnEC : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnLk ?_
  change lkTcEnsureSortSpec (lkTcFullStepPrev Γext 2) (cfgMs.tc, e, orig, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [lkTcEnsureSortSpec, cWrapExpE, TypeChecker.EngineWpCore.mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hm)
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  refine ⟨_, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnES),
    (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
      lkTcFullRecEnv_core_intro hFnES ?_⟩⟩, fun _ _ hp => hp⟩
  change leanTcEnsureSortSpec (lkTcFullStepPrev Γext 1) (cfgMs.rt, cfgMs.tc, e, orig, ()) m _
    (fun _ _ _ _ => False)
  dsimp only [leanTcEnsureSortSpec]
  refine ⟨_, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnEC),
    (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
      akf_ensureSortCore_sort_ok (extInv := extInv) extMono hLiftExt hm he fun H1 m1 hMs1 hI1 => by
        simp only [Bool.true_eq_false, ↓reduceIte]
        exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
          (hQ H1 m1 hMs1 hI1)⟩⟩, fun _ _ hp => hp⟩

/-- Tag-`7#32` fastpath for `lean__tc_ensure_pi_core` / `lean__tc_ensure_pi` on any `.forallE`,
preserving `AkfTcInv`. -/
theorem akf_ensurePi_pi_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H R
    A F d kf
    e nm dom body bi orig m} {Q : Post [.bool, i64, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e (.forallE nm dom body bi))
    (hQ : ∀ H' m', MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R e) A F d
        kf m' →
      Q (true, e, 0#32, ()) m') :
    lkTcFullRecEnv Γext 2 "lean__tc_ensure_pi" [i64, i64, i64, i64] [.bool, i64, i32]
      (cfgMs.rt, cfgMs.tc, e, orig, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnEP : lean__tc_ensure_pi ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnEPC : lean__tc_ensure_pi_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnEP ?_
  change leanTcEnsurePiSpec (lkTcFullStepPrev Γext 1) (cfgMs.rt, cfgMs.tc, e, orig, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcEnsurePiSpec]
  refine ⟨Q, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnEPC),
    (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
      lkTcFullRecEnv_core_intro hFnEPC ?_⟩⟩, fun _ _ hp => hp⟩
  change leanTcEnsurePiCoreSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, e, orig, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcEnsurePiCoreSpec]
  have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
      (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 7#32 ∧ m' = m)
        (msReach_to_liveHeapInv (akf_inv_to_ms hm)) he ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; rw [ite_eq_left rfl]
  exact ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
    (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
      (akf_inc_ok (extInv := extInv) extMono hm (liveExprIn_liveObjAtH he) hQ)),
    fun _ _ hp => hp⟩

/-- `lean__tc_quick_is_def_eq` on `AkfTcInv` when EITHER `tE.eqv sE = true` OR `(tE, sE)` is a
non-binder/non-sort/non-mdata/non-equal-lit pair (covers ALL pairs encountered during
`akfThmDecl` checking!). -/
theorem akf_quickDefEq_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H R
    A F d kf t tE s sE m}
    {Q : Post [.bool, i32, i32]}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (ht : LiveExprIn H t tE) (hs : LiveExprIn H s sE)
    (hShape : tE.eqv sE = true ∨
      (lkExprTag tE ≠ lkExprTag sE ∨
        (lkExprTag tE ≠ 6 ∧ lkExprTag tE ≠ 7 ∧ lkExprTag tE ≠ 3 ∧
         lkExprTag tE ≠ 10 ∧ lkExprTag tE ≠ 9)))
    (hQ : ∀ ok r ec m',
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m' →
      (ok = true → r = 1#32 ∨ r = 2#32) →
      (ok = true → tE.eqv sE = true → r = 1#32) →
      (ok = true → r = 1#32 → tE.eqv sE = true ∨
        ∃ t' s' T, TrExprS env lkenv [] .empty tE t' ∧ TrExprS env lkenv [] .empty sE s' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t' s' T) →
      Q (ok, r, ec, ()) m') :
    lkTcFullRecEnv Γext 1 "lean__tc_quick_is_def_eq" [i64, i64, i64, i64] [.bool, i32, i32]
      (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFn : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFn ?_
  change leanTcQuickIsDefEqSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcQuickIsDefEqSpec]
  by_cases hts : t = s
  · rw [ite_eq_left hts]; subst hts
    have hEqE : tE = sE :=
      lkExpr_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf (akf_inv_to_ms hm))) ht hs
    subst hEqE
    have hEmptyT : LkExprEmptyMData tE := by
      rcases hm with ⟨_, _, _, H_real, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub, _, _,
        _, _, _, _, hmd, _⟩
      exact (hmd t tE (liveExprIn_mono (lkHeapStrictSub_le hSub) ht)).2
    exact hQ true 1#32 0#32 m hm (fun _ => Or.inl rfl) (fun _ _ => rfl)
      fun _ _ => Or.inl (kftc_expr_eqv_refl hEmptyT)
  · rw [ite_eq_right hts]
    obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hm)
    refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
    refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_eqv" [i64, i64, i64, i64] [i32]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_expr_eqv" [i64, i64, i64, i64] [i32])
        (by mext) (by decide) (by decide)
        (akf_exprEqv_ok hm ht hs fun eqv m1 h012 h1 h0 hI1 => by
          dsimp only
          by_cases h2 : eqv = 2#32
          · rw [ite_eq_left h2]
            exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
              hI1 fun ec m2 hI2 => hQ false 0#32 ec m2 hI2 (fun h => by cases h)
                (fun h => by cases h) (fun h => by cases h)
          · rw [ite_eq_right h2]
            by_cases hne0 : eqv ≠ 0#32
            · rw [ite_eq_left hne0]
              have hEq1 : eqv = 1#32 := by
                rcases h012 with rfl | rfl | rfl
                · exact absurd rfl hne0
                · rfl
                · exact absurd rfl h2
              exact hQ true 1#32 0#32 m1 hI1 (fun _ => Or.inl rfl) (fun _ _ => rfl)
                fun _ _ => Or.inl (h1 hEq1)
            · rw [ite_eq_right hne0]
              have hEq0 : eqv = 0#32 := Decidable.of_not_not hne0
              have hEqvF : tE.eqv sE = false := h0 hEq0
              have hSh := hShape.resolve_left (by rw [hEqvF]; decide)
              dsimp only [leanTcQuickAfterEqv]
              obtain ⟨Rp3, Rp4, hmp3, hmp4⟩ := khds_tcStPool (akf_inv_to_ms hI1)
              refine ⟨cfgMs.st, Rp3, hmp3, cfgMs.pool, Rp4, hmp4, ?_⟩
              refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_pset_contains"
                  [i64, i64, i64, i64, i64] [i32]) (by mext)
                (hLiftExt (ex := Extern.mk "lk_expr_pset_contains"
                    [i64, i64, i64, i64, i64] [i32]) (by mext) (by decide) (by decide)
                  (sfMpzBoundLe_lift_extra (by mem_extra_idx_kftc 35) _ _ _ _
                    (akf_psetContains_defEq_ok hI1 ht hs fun sc m2 hI2 hDef => by
                      dsimp only
                      by_cases hsc2 : sc = 2#32
                      · rw [ite_eq_left hsc2]
                        exact akf_failOom_ok
                          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
                          fun ec m3 hI3 => hQ false 0#32 ec m3 hI3 (fun h => by cases h)
                            (fun h => by cases h) (fun h => by cases h)
                      · rw [ite_eq_right hsc2]
                        by_cases hsc0 : sc ≠ 0#32
                        · rw [ite_eq_left hsc0]
                          exact hQ true 1#32 0#32 m2 hI2 (fun _ => Or.inl rfl)
                            (fun _ _ => rfl) fun _ _ => Or.inr (hDef hsc0 hsc2)
                        · rw [ite_eq_right hsc0]
                          have hTagT := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
                            (by mext) (by decide) (by decide)
                            (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
                              (liveExprIn_lkObjTagSpec
                                (Q := fun x m' => x.1 = BitVec.ofNat 32 (lkExprTag tE) ∧ m' = m2)
                                (msReach_to_liveHeapInv (akf_inv_to_ms hI2)) ht ⟨rfl, rfl⟩))
                          refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32])
                            (by mext) hTagT, ?_⟩
                          rintro ⟨_, ⟨⟩⟩ m2a ⟨rfl, hm2a⟩; subst m2a
                          have hTagS := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
                            (by mext) (by decide) (by decide)
                            (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
                              (liveExprIn_lkObjTagSpec
                                (Q := fun x m' => x.1 = BitVec.ofNat 32 (lkExprTag sE) ∧ m' = m2)
                                (msReach_to_liveHeapInv (akf_inv_to_ms hI2)) hs ⟨rfl, rfl⟩))
                          refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32])
                            (by mext) hTagS, ?_⟩
                          rintro ⟨_, ⟨⟩⟩ m2b ⟨rfl, hm2b⟩; subst m2b
                          by_cases htgEq : BitVec.ofNat 32 (lkExprTag tE) =
                              BitVec.ofNat 32 (lkExprTag sE)
                          · rw [ite_eq_left htgEq]
                            have htgNat : lkExprTag tE = lkExprTag sE := by
                              have hltT : lkExprTag tE < 2 ^ 32 := by
                                cases tE <;> simp [lkExprTag]
                              have hltS : lkExprTag sE < 2 ^ 32 := by
                                cases sE <;> simp [lkExprTag]
                              have h1 := congrArg BitVec.toNat htgEq
                              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt hltT, Nat.mod_eq_of_lt hltS] at h1
                              exact h1
                            have ⟨h6, h7, h3, h10, h9⟩ := hSh.resolve_left (fun h => h htgNat)
                            have hneN : ∀ k : Nat, k < 2 ^ 32 → lkExprTag tE ≠ k →
                                BitVec.ofNat 32 (lkExprTag tE) ≠ BitVec.ofNat 32 k := by
                              intro k hk hne heq
                              have hltT : lkExprTag tE < 2 ^ 32 := by
                                cases tE <;> simp [lkExprTag]
                              have h1 := congrArg BitVec.toNat heq
                              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt hltT, Nat.mod_eq_of_lt hk] at h1
                              exact hne h1
                            rw [ite_eq_right (not_or.mpr ⟨hneN 6 (by decide) h6,
                                hneN 7 (by decide) h7⟩),
                              ite_eq_right (hneN 3 (by decide) h3),
                              ite_eq_right (hneN 10 (by decide) h10),
                              ite_eq_right (hneN 9 (by decide) h9)]
                            exact hQ true 2#32 0#32 m2 hI2 (fun _ => Or.inr rfl)
                              (fun _ h => by rw [hEqvF] at h; cases h)
                              (fun _ h => by cases h)
                          · rw [ite_eq_right htgEq]
                            exact hQ true 2#32 0#32 m2 hI2 (fun _ => Or.inr rfl)
                              (fun _ h => by rw [hEqvF] at h; cases h)
                              (fun _ h => by cases h)))),
                fun _ _ hp => hp⟩)),
      fun _ _ hp => hp⟩

/-- `lean__tc_is_def_eq` (depth `3`) when `tE.eqv sE = true`: hits `quick_is_def_eq = 1#32`
and inserts `(t, s)` into `pDefEq` via `akf_psetInsert_defEq_ok`! -/
theorem akf_leanIsDefEq_quickEqv_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase
    extInv H R A F d kf
    t tE s sE t' T m} {Q : Post [.bool, .bool, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (ht : LiveExprIn H t tE) (hs : LiveExprIn H s sE) (hEqv : tE.eqv sE = true)
    (htr : TrExprS env lkenv [] .empty tE t')
    (hTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t' T)
    (hQ : ∀ ok eq ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' R A F d kf m' →
      (ok = true → eq = true) → Q (ok, eq, ec, ()) m') :
    lkTcFullRecEnv Γext 3 "lean__tc_is_def_eq" [i64, i64, i64, i64] [.bool, .bool, i32]
      (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnDe : lean__tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnC : lean__tc_is_def_eq_core ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mfn
  have hFnQ : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnDe ?_
  change leanTcIsDefEqSpec (lkTcFullStepPrev Γext 2) (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcIsDefEqSpec]
  refine ⟨fun (ok, eq, ec, ()) m1 =>
      (ok = false → Q (false, false, ec, ()) m1) ∧
      (ok = true → eq = true ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
        extInv H R A F d kf m1),
    Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnC),
      (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
        lkTcFullRecEnv_defEqExt_intro hFnC ?_⟩⟩, ?_⟩
  · change leanTcIsDefEqCoreSpec (lkTcFullStepPrev Γext 1) (cfgMs.rt, cfgMs.tc, t, s, ()) m _
      (fun _ _ _ _ => False)
    dsimp only [leanTcIsDefEqCoreSpec]
    refine akf_scopedEnter_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm
      (fun m1 hI1 => akf_tcErrCode_ok
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        hI1 (by decide) fun ec m2 hI2 =>
          ⟨fun _ => hQ false false ec H m2 (msStep_refl _ _ _) hI2 (fun h => by cases h),
           fun h => by cases h⟩)
      fun kf' m1 hkf' hI1 => ?_
    have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] [])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
        (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (akf_inv_to_ms hI1) rfl))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
    rintro ⟨⟩ m1b hm1b; subst m1b
    refine ⟨_, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnQ),
      (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
        akf_quickDefEq_ok hLiftExt hI1 ht hs (Or.inl hEqv) fun ok r ec m2 hI2 _ hT _ => (by
          cases ok
          · simp only [↓reduceIte]
            exact akf_recExit_ok hI2 fun m3 hI3 =>
              ⟨fun _ => hQ false false ec H m3 (msStep_refl _ _ _)
                (akf_inv_fuel_le (by omega) hI3) (fun h => by cases h), fun h => by cases h⟩
          · simp only [Bool.true_eq_false, ↓reduceIte]
            have hr1 := hT rfl hEqv; subst hr1
            rw [ite_eq_left (by decide)]
            exact akf_recExit_ok hI2 fun m3 hI3 =>
              ⟨(fun h => by cases h), fun _ => ⟨rfl, akf_inv_fuel_le (by omega) hI3⟩⟩)⟩⟩,
      fun _ _ hp => hp⟩
  · rintro ⟨ok, eq, ec, ⟨⟩⟩ m1 ⟨hF, hT⟩
    cases ok
    · simp only [↓reduceIte]; exact hF rfl
    · obtain ⟨heqT, hI1⟩ := hT rfl; subst heqT
      simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI1)
      refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
      have htrS : TrExprS env lkenv [] .empty sE t' :=
        UnivTcCicEnvWpBase.trExprS_of_eqv hEqv htr
      refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_pset_insert"
          [i64, i64, i64, i64, i64] [i32]) (by mext)
        (hLiftExt (ex := Extern.mk "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32])
          (by mext) (by decide) (by decide)
          (sfMpzBoundLe_lift_extra (by mem_extra_idx_kftc 36) _ _ _ _
            (akf_psetInsert_defEq_ok hI1 (fun hle h => extMono hle h) ht hs htr htrS hTy
              fun ins H2 m2 hMs2 hI2 => by
                dsimp only
                by_cases hi2 : ins = 2#32
                · rw [ite_eq_left hi2]
                  exact akf_failOom_ok
                    (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
                    fun ec2 m3 hI3 => hQ false false ec2 H2 m3 hMs2 hI3 (fun h => by cases h)
                · rw [ite_eq_right hi2]
                  exact hQ true true 0#32 H2 m2 hMs2 hI2 (fun _ => rfl)))),
        fun _ _ hp => hp⟩

/-- `lk_tc_is_def_eq` (depth `4`) when `tE.eqv sE = true`: returns `1#32` or `2#32` (OOM/fuel). -/
theorem akf_lkIsDefEq_quickEqv_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase
    extInv H R A F d kf
    t tE s sE t' T m} {Q : Post [i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (ht : LiveExprIn H t tE) (hs : LiveExprIn H s sE) (hEqv : tE.eqv sE = true)
    (htr : TrExprS env lkenv [] .empty tE t')
    (hTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t' T)
    (hQ : ∀ res H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' R A F d kf m' →
      (res = 1#32 ∨ res = 2#32) → Q (res, ()) m') :
    lkTcFullRecEnv Γext 4 "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False) := by
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 3 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnLk : lk_tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLn : lean__tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnLk ?_
  change lkTcIsDefEqSpec (lkTcFullStepPrev Γext 3) (cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [lkTcIsDefEqSpec, cWrapExpB, TypeChecker.EngineWpCore.mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hm)
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  refine ⟨_, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
    (lkTcFullRecBelow_iff Γext 4 _ _ _ _ _ _ _).mpr ⟨3, by omega,
      akf_leanIsDefEq_quickEqv_ok (extInv := extInv) extMono hLiftExt hm ht hs hEqv htr hTy
        fun ok eq ec H1 m1 hMs1 hI1 hT => by
          cases ok
          · simp only [↓reduceIte]
            exact akf_ensureErr_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2
              h))
              hI1 fun m2 hI2 => hQ 2#32 H1 m2 hMs1 hI2 (Or.inr rfl)
          · simp only [Bool.true_eq_false, ↓reduceIte, hT rfl]
            exact hQ 1#32 H1 m1 hMs1 hI1 (Or.inl rfl)⟩⟩, fun _ _ hp => hp⟩

/-! ## 2. Leaf Inference (`lean__tc_infer_lit`, `.sort .zero`, `lean__tc_infer_constant`) -/

/-- `lean__tc_infer_lit` (depth `1`) on any literal `(.lit lit)`: returns `kfLitTyExpr lit`. -/
theorem akf_inferLit_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H R A
    F d kf e lit m}
    {Q : Post [.bool, i64, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e (.lit lit))
    (hQ : ∀ ok r ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r (kfLitTyExpr lit) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R r) A F d
          kf m') →
      Q (ok, r, ec, ()) m') :
    lkTcFullRecEnv Γext 1 "lean__tc_infer_lit" [i64, i64, i64] [.bool, i64, i32]
      (cfgMs.rt, cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFn : lean__tc_infer_lit ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFn ?_
  change leanTcInferLitSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, e, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcInferLitSpec]
  rcases he with ⟨lp, hcE, hlit⟩
  have hGetL := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
      (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = lp ∧ m' = m)
        (msReach_to_liveHeapInv (akf_inv_to_ms hm)) hcE (i := 0) (by simp) (by decide) ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGetL, ?_⟩
  rintro ⟨lp', ⟨⟩⟩ m0b ⟨hlpEq, hm0b⟩; dsimp only at hlpEq; subst lp'; subst m0b
  have doMkTy : ∀ m1, AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F
    d kf m1 →
      (TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0) "lk_lit_type" [i64, i64] i64
        (cfgMs.rt, lp, ()) (fun ty => mAdoptExpr (lkTcFullStepPrev Γext 0) cfgMs.tc ty
          (fun ec m' => Q (false, 0#64, ec, ()) m') (fun v m' => Q (true, v, 0#32, ()) m'))) m1 :=
    fun m1 hI1 =>
    ⟨_, hLiftP (ex := Extern.mk "lk_lit_type" [i64, i64] [i64]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_lit_type" [i64, i64] [i64]) (by mext) (by decide) (by decide)
        (akf_litType_ok hI1 (fun hle h => extMono hle h) (fun h => extFramed h) hlit
          fun r H1 m2 hMs1 hI2 hRes => by
            dsimp only [mAdoptExpr]
            by_cases hr0 : r = 0#64
            · subst hr0; rw [ite_eq_left rfl] at hI2 ⊢
              exact akf_failOom_ok
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
                fun ec m3 hI3 => hQ false 0#64 ec H1 m3 hMs1 (fun _ => akf_inv_to_ms hI3)
                  (fun h => by cases h)
            · rw [ite_eq_right hr0] at hI2 ⊢
              exact hQ true r 0#32 H1 m2 hMs1 (fun h => by cases h)
                fun _ => ⟨hr0, hRes hr0, hI2⟩)),
      fun _ _ hp => hp⟩
  cases lit with
  | natVal n =>
    rcases hlit with ⟨np, hcL, hnat⟩
    have hTagL := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
        (kftc_liveCtor_objTag (Q := fun x m' => x.1 = 0#32 ∧ m' = m)
          (msReach_to_liveHeapInv (akf_inv_to_ms hm)) hcL (by decide) ⟨rfl, rfl⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagL, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m0d ⟨rfl, hm0d⟩; subst m0d; rw [ite_eq_left rfl]
    have hGetN := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
        (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = np ∧ m' = m)
          (msReach_to_liveHeapInv (akf_inv_to_ms hm)) hcL (i := 0) (by simp) (by decide)
          ⟨rfl, rfl⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGetN, ?_⟩
    rintro ⟨np', ⟨⟩⟩ m0c ⟨hnpEq, hm0c⟩; dsimp only at hnpEq; subst np'; subst m0c
    refine ⟨_, hLiftP (ex := Extern.mk "lk_nat_size_in_bytes" [i64] [i64]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_nat_size_in_bytes" [i64] [i64])
        (by mext) (by decide) (by decide)
        (msReach_natSizeInBytes_ok (akf_inv_to_ms hm) hnat fun _ =>
          ⟨_, hLiftP (ex := Extern.mk "lk_tc_check_nat_size" [i64, i64] [i32]) (by mext)
            (hLiftExt (ex := Extern.mk "lk_tc_check_nat_size" [i64, i64] [i32])
              (by mext) (by decide) (by decide)
              (sfMpzBoundLe_lift_asm hC.hLower.hChkNat _ _ _ _ (by
                dsimp only [TypeChecker.EngineProofs.lkTcCheckNatSizeSpec]
                have hmax : ∃ R0, (cell64 (cfgMs.tc + 112#64) cfgMs.natMax ⋆ R0) m := by
                  rcases akf_inv_to_ms hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                    hmem⟩
                  unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
                obtain ⟨R0, hR0⟩ := hmax
                refine ⟨cfgMs.natMax, R0, hR0, ?_⟩
                by_cases hov : cfgMs.natMax.ult (Runtime.ProofsMpzBridge2.lkNatSizeInBytes n) = true
                · rw [ite_eq_left hov]
                  exact msReach_setErr0_sameH (akf_inv_to_ms hm) (by decide) fun m1 hI1 => by
                    rw [ite_eq_left rfl]
                    exact UnivV2LiveKissatHitDefEqInfer.khds_tcErrCode_inv
                      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                      hI1 (by decide) fun ec m2 hI2 =>
                        hQ false 0#64 ec H m2 (msStep_refl _ _ _) (fun _ => hI2)
                          (fun h => by cases h)
                · rw [ite_eq_right hov]
                  rw [ite_eq_right (by decide)]; exact doMkTy m hm))),
            fun _ _ hp => hp⟩)),
      fun _ _ hp => hp⟩
  | strVal sbs =>
    rcases hlit with ⟨_, hcL, _⟩
    have hTagL := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
        (kftc_liveCtor_objTag (Q := fun x m' => x.1 = 1#32 ∧ m' = m)
          (msReach_to_liveHeapInv (akf_inv_to_ms hm)) hcL (by decide) ⟨rfl, rfl⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagL, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m0e ⟨rfl, hm0e⟩; subst m0e; rw [ite_eq_right (by decide)]; exact doMkTy m hm

/-- `lk_inc` on a live expression `x` (even one only rooted in TC caches, not yet in `R`),
preserving BOTH `AkfTcInv` AND `LiveExprIn H' x eE`! -/
theorem akf_inc_expr_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H R A F d k x
    eE m} {Q : Post []}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m) (hx :
      LiveExprIn H x eE)
    (hQ : ∀ H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LiveExprIn H' x eE →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' (rcAdd1 R x) A F d k
        m' → Q () m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_inc" [i64] [] (x, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.inc_has
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hRc0 : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hxL := liveExprIn_liveObjAtH hx
  have hxR : LkLiveObjAtH H_real x :=
    hxL.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      Or.inr (Or.inr ⟨o, hSub.1 _ _ ho⟩)
  have hpayWf := khd_twoZoneExt_payWf hmem
  refine UnivMpzBoundLeCoreOps.lkAlgLe_inc hRc0 hxR hmem fun m' hle hRc' hm' => ?_
  have hEqR := khd_rcAdd1_eq R_loc cfg.R_env R x
  have hB' : LkHeapMpzBoundWfOnReach (H_real.incAtN x 1)
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R x) q)) :=
    kfc_mpzOnReach_mono_roots (lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf hmpzLe hxL)
      fun q hq => by
        by_cases hqx : q = x
        · exact Or.inr hqx
        · left; rw [← hEqR] at hq; unfold rcSupp rcAdd1 at hq; simp only [hqx, ↓reduceIte] at hq
          exact hq
  let H'_sub := lkHeapReachPart (H_real.incAtN x 1)
    (rcSupp (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R x) q))
  have hSub' := lkHeapReachPart_strictSub hB'
  have hst' : MsStep cfg.R_env R H H'_sub :=
    kfc_strictSub_msStep hSub hle.to_on
      (fun q hq => by dsimp only [rcSupp, R_tot0] at hq ⊢; omega)
      (fun q hq => by dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega)
  have hx' : LiveExprIn H'_sub x eE :=
    liveExprIn_of_strictSub hSub' (TwoZoneReach.root (by
      simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
      (liveExprIn_mono hle (liveExprIn_mono (lkHeapStrictSub_le hSub) hx))
  exact hQ H'_sub m' (msStep_mask hst') hx'
    (akf_repack_sameCs_direct extMono hC hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC
      hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hle.to_on (hEqR ▸ hRc') hSub' hm')

/-- `lean__tc_infer_type_core` (depth `1`) on ANY `.sort u`, returning `.sort u.succ`
and preserving `AkfTcInv`. -/
theorem akf_inferSort_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H R A
    F d kf e u io m}
    {Q : Post [.bool, i64, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e (.sort u)) (hRe : RcReachMs cfgMs.R_env R H e)
    (hQ : ∀ ok r ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r (.sort u.succ) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R r) A F d
          kf m') →
      Q (ok, r, ec, ()) m') :
    lkTcFullRecEnv Γext 1 "lean__tc_infer_type_core" [i64, i64, i64, .bool] [.bool, i64, i32]
      (cfgMs.rt, cfgMs.tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFn : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFn ?_
  change leanTcInferTypeCoreSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, e, io, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcInferTypeCoreSpec]
  have hHlb := hLiftExt (ex := Extern.mk "lk_expr_has_loose_bvars" [i64] [i32])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.hasLooseBvars_has (e, ()) m (fun _ m' => m' = m) _ (by
      obtain ⟨hdr, R0, hda⟩ :=
        UnivTcCicRuntimeWpBase.lkLiveHeapInv_extract_expr_data
          (msReach_to_liveHeapInv (akf_inv_to_ms hm)) he
      exact ⟨hdr, (LkExpr.sort u).data, R0, hda, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_has_loose_bvars" [i64] [i32]) (by mext) hHlb, ?_⟩
  rintro ⟨hlb, ⟨⟩⟩ m0b hm0b; subst m0b
  by_cases hlb0 : hlb ≠ 0#32
  · rw [ite_eq_left hlb0]
    exact akf_fail_ok (extInv := extInv) (fun hle h => extMono hle h)
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
      hm (by decide) (liveExprIn_liveObjAtH he) (Or.inl rfl) (Or.inl rfl)
      fun ec H1 m1 hMs1 hI1 => hQ false 0#64 ec H1 m1 hMs1 (fun _ => hI1) (fun h => by cases h)
  rw [ite_eq_right hlb0]
  refine akf_scopedEnter_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm
    (fun m1 hI1 => akf_tcErrCode_ok
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI1 (by decide)
      fun ec m2 hI2 => hQ false 0#64 ec H m2 (msStep_refl _ _ _) (fun _ => akf_inv_to_ms hI2)
        (fun h => by cases h))
    fun kf' m1 hkf' hI1 => ?_
  have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) (by decide)
    (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
      (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (akf_inv_to_ms hI1) rfl))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
  rintro ⟨⟩ m1b hm1b; subst m1b
  obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI1)
  refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
  dsimp only [leanTcInferCoreCache]
  let slot : UnivTcCicEnvWpInv.SfCacheSlot := if io = true then .inferOnly else .infer
  have hSlotOk : slot = .infer ∨ slot = .inferOnly := by cases io <;> simp [slot]
  have hAddr : (if io = true then cfgMs.st + 64#64 else cfgMs.st + 40#64) =
      slot.addr cfgMs.st := by cases io <;> rfl
  rw [hAddr]
  refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64]) (by mext)
    (hLiftExt (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_extra (by mem_extra_idx_kftc 32) _ _ _ _
        (akf_mapFind_infer_ok hSlotOk hI1 he fun hit m2 hI2 hHit => ?_))),
    fun _ _ hp => hp⟩
  dsimp only
  by_cases h2 : hit = 2#64
  · rw [ite_eq_left h2]
    exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
      fun ec m3 hI3 => akf_recExit_ok hI3 fun m4 hI4 =>
        hQ false 0#64 ec H m4 (msStep_refl _ _ _)
          (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI4)) (fun h => by cases h)
  · rw [ite_eq_right h2]
    by_cases h0 : hit ≠ 0#64
    · rw [ite_eq_left h0]
      obtain ⟨vE, hvL, hvExp⟩ := hHit h0 h2
      have hVEq : vE = .sort u.succ := by
        unfold akfExpectedTy at hvExp; dsimp only at hvExp; injection hvExp
          with h; exact h.symm
      subst hVEq
      exact ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
        (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
          (akf_inc_expr_ok (extInv := extInv) extMono hI2 hvL
            fun H3 m3 hMs3 hv3 hI3 => akf_recExit_ok hI3 fun m4 hI4 =>
              hQ true hit 0#32 H3 m4 hMs3 (fun h => by cases h) fun _ =>
                ⟨h0, hv3, akf_inv_fuel_le (by omega) hI4⟩)),
        fun _ _ hp => hp⟩
    · rw [ite_eq_right h0]
      have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
        (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
          (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 3#32 ∧ m' = m2)
            (msReach_to_liveHeapInv (akf_inv_to_ms hI2)) he ⟨rfl, rfl⟩))
      refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m2a ⟨rfl, hm2a⟩; subst m2a
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      rcases he with ⟨up, hcE, hu⟩
      have hGetU := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) (by decide)
        (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
          (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = up ∧ m' = m2)
            (msReach_to_liveHeapInv (akf_inv_to_ms hI2)) hcE (i := 0) (by simp) (by decide)
            ⟨rfl, rfl⟩))
      refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGetU, ?_⟩
      rintro ⟨up', ⟨⟩⟩ m2b ⟨hupEq, hm2b⟩; dsimp only at hupEq; subst up'; subst m2b
      have doMkSort : ∀ m3, AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H
        R A F d kf' m3 →
          TypeChecker.EngineWpCore.cInc (lkTcFullStepPrev Γext 0) up
            (TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0) "lk_level_mk_succ"
              [i64, i64] i64 (cfgMs.rt, up, ()) (fun su =>
              mAdoptExpr (lkTcFullStepPrev Γext 0) cfgMs.tc su
                (fun ec => TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 0) cfgMs.rt 1#64
                  (TypeChecker.EngineWpCore.scopedRecDepthExit cfgMs.tc
                    (fun m'' => Q (false, 0#64, ec, ()) m'')))
                (fun suOk =>
                  TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0) "lk_expr_mk_sort"
                    [i64, i64] i64 (cfgMs.rt, suOk, ()) (fun tRaw =>
                    mAdoptExpr (lkTcFullStepPrev Γext 0) cfgMs.tc tRaw
                      (fun ec => TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 0) cfgMs.rt
                        1#64 (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 0) cfgMs.rt 1#64
                          (TypeChecker.EngineWpCore.scopedRecDepthExit cfgMs.tc
                            (fun m'' => Q (false, 0#64, ec, ()) m''))))
                      (fun tOk => TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 0) cfgMs.rt
                        1#64 (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 0) cfgMs.rt 1#64
                          (TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0)
                            "lk_expr_map_insert" [i64, i64, i64, i64, i64] i32
                            (cfgMs.rt, cfgMs.pool, slot.addr cfgMs.st, e, tOk, ()) (fun ins m5 =>
                              if ins = 2#32 then
                                TypeChecker.EngineWpCore.mTcFailOom (lkTcFullStepPrev Γext 0)
                                  cfgMs.tc (fun ec => TypeChecker.EngineWpCore.cDec
                                    (lkTcFullStepPrev Γext 0) cfgMs.rt tOk
                                    (TypeChecker.EngineWpCore.scopedRecDepthExit cfgMs.tc
                                      (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
                              else TypeChecker.EngineWpCore.scopedRecDepthExit cfgMs.tc
                                (fun m'' => Q (true, tOk, 0#32, ()) m'') m5)))))))) m3 := by
        intro m3 hI3
        refine ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
          (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
            (akf_inc_ok (extInv := extInv) extMono hI3
              (UnivTcInferCastBWpDefs.liveLevelIn_liveObjAtH hu.1) fun H4 m4 hMs4 hI4 => ?_)),
          fun _ _ hp => hp⟩
        have hRup : RcReachMs cfgMs.R_env R H up :=
          UnivTcTotalTermBase.rcReachMs_child_ctor hRe hcE (by simp)
        have hu4 : LiveLevelIn H4 up u :=
          liveLevelIn_mask_iff.mp (UnivTcTotalTermBase.liveLevelIn_msStep hMs4
            (rcReachMs_mask_iff.mpr hRup) (liveLevelIn_mask_iff.mpr hu.1))
        refine ⟨_, hLiftP (ex := Extern.mk "lk_level_mk_succ" [i64, i64] [i64]) (by mext)
          (hLiftExt (ex := Extern.mk "lk_level_mk_succ" [i64, i64] [i64])
            (by mext) (by decide) (by decide)
            (kftc_levelMkSucc_ok hI4 (fun hle h => extMono hle h) (fun h => extFramed h) hu4
              hu.2 fun su H5 m5 hMs5 hI5 hsu => ?_)),
          fun _ _ hp => hp⟩
        have hMs05 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
          khd_msStep_mask_trans (akf_inv_to_ms hI3) hMs4 hMs5
        dsimp only [mAdoptExpr]
        by_cases hsu0 : su = 0#64
        · subst hsu0; rw [ite_eq_left rfl] at hI5 ⊢
          exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            hI5 fun ec m6 hI6 => kf_dec1_ok
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
              (akf_recExit_ok hI6 fun m7 hI7 =>
                hQ false 0#64 ec H5 m7 hMs05
                  (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI7)) (fun h => by cases h))
        · rw [ite_eq_right hsu0] at hI5 ⊢
          obtain ⟨hsuL, hsuDb⟩ := hsu hsu0
          refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_mk_sort" [i64, i64] [i64]) (by mext)
            (hLiftExt (ex := Extern.mk "lk_expr_mk_sort" [i64, i64] [i64])
              (by mext) (by decide) (by decide)
              (kftc_exprMkSort_ok hI5 (fun hle h => extMono hle h) (fun h => extFramed h) hsuL
                hsuDb fun tRaw H6 m6 hMs6 hI6 htRaw => ?_)),
            fun _ _ hp => hp⟩
          have hMs06 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H6) :=
            khd_msStep_mask_trans (akf_inv_to_ms hI3) hMs05 hMs6
          dsimp only [mAdoptExpr]
          by_cases htr0 : tRaw = 0#64
          · subst htr0; rw [ite_eq_left rfl] at hI6 ⊢
            exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
              hI6 fun ec m7 hI7 => kf_dec1N_ok
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 2
                (akf_recExit_ok hI7 fun m8 hI8 =>
                  hQ false 0#64 ec H6 m8 hMs06
                    (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI8)) (fun h => by cases h))
          · rw [ite_eq_right htr0] at hI6 ⊢
            have ht6 := htRaw htr0
            have he6 : LiveExprIn H6 e (.sort u) :=
              liveExprIn_mask_iff.mp (liveExprIn_msStep hMs06 (rcReachMs_mask_iff.mpr hRe)
                (liveExprIn_mask_iff.mpr ⟨up, hcE, hu⟩))
            exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
              (kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                ⟨_, hLiftP (ex := Extern.mk "lk_expr_map_insert"
                    [i64, i64, i64, i64, i64] [i32]) (by mext)
                  (hLiftExt (ex := Extern.mk "lk_expr_map_insert"
                      [i64, i64, i64, i64, i64] [i32]) (by mext) (by decide) (by decide)
                    (sfMpzBoundLe_lift_extra (by mem_extra_idx_kftc 33) _ _ _ _
                      (akf_mapInsert_infer_ok hSlotOk hI6 (fun hle h => extMono hle h)
                        (fun h => extFramed h) he6 ht6 (by simp [akfExpectedTy])
                        fun ins H7 m7 hMs7 hI7 => by
                          have hMs07 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H)
                              (lkHeapMaskTwoZone H7) :=
                            khd_msStep_mask_trans (akf_inv_to_ms hI3) hMs06
                              (msStep_weaken_add1 hMs7)
                          dsimp only
                          by_cases hi2 : ins = 2#32
                          · rw [ite_eq_left hi2]
                            exact akf_failOom_ok
                              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                              hI7 fun ec m8 hI8 => akf_decObj_ok (extInv := extInv)
                                (fun hle h => extMono hle h) (fun h => extFramed h)
                                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                                hI8 fun H9 m9 hMs9 hI9 => akf_recExit_ok hI9 fun m10 hI10 =>
                                  hQ false 0#64 ec H9 m10
                                    (khd_msStep_mask_trans (akf_inv_to_ms hI3) hMs07 hMs9)
                                    (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI10))
                                    (fun h => by cases h)
                          · rw [ite_eq_right hi2]
                            exact akf_recExit_ok hI7 fun m8 hI8 =>
                              hQ true tRaw 0#32 H7 m8 hMs07 (fun h => by cases h) fun _ =>
                                ⟨htr0, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs7
                                    (TwoZoneReach.root (by
                                      simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
                                    (liveExprIn_mask_iff.mpr ht6)),
                                  akf_inv_fuel_le (by omega) hI8⟩))),
                  fun _ _ hp => hp⟩)
      by_cases hio : io = false
      · rw [ite_eq_left hio]
        refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_check_level" [i64, i64] [i32]) (by mext)
          (hLiftExt (ex := Extern.mk "lk_tc_check_level" [i64, i64] [i32])
            (by mext) (by decide) (by decide)
            (kftc_checkLevel_ok hI2 (fun hle h => extMono hle h) (fun h => extFramed h) hu.1
              fun ok H3 m3 hMs3 hF3 hT3 => by
                dsimp only
                by_cases hok0 : ok = 0#32
                · rw [ite_eq_left hok0]
                  exact UnivV2LiveKissatHitDefEqInfer.khds_tcErrCode_inv
                    (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                    (hF3 hok0) (by decide) fun ec m4 hI4 => kf_dec1_ok
                      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                      (UnivV2LiveKissatHitDefEqInfer.khds_recExit_inv hI4 fun m5 hI5 =>
                        hQ false 0#64 ec H3 m5 hMs3
                          (fun _ => msReach_fuel_le (by omega) hI5) (fun h => by cases h))
                · rw [ite_eq_right hok0]
                  obtain ⟨hH3Eq, hI3⟩ := hT3 hok0; subst H3; exact doMkSort m3 hI3)),
          fun _ _ hp => hp⟩
      · rw [ite_eq_right hio]; exact doMkSort m2 hI2

private theorem kftc_pinMatches_cval {got exp : LkConstInfo} {k : Nat}
    (h : lkSfPinMatchesInfo got exp k) : got.toConstantVal = exp.toConstantVal := by
  unfold lkSfPinMatchesInfo at h
  split at h
  · cases got <;> cases exp <;> simp at h <;>
      first | exact h | exact h.2 | exact h.2.2
  · split at h
    · cases got <;> cases exp <;> simp at h
      rw [h.2.2]
    · split at h
      · cases got <;> cases exp <;> simp at h
        exact h.2.2.1
      · split at h
        · cases got <;> cases exp <;> simp at h
          rw [h.2.2]
        · split at h
          · cases got <;> cases exp <;> simp at h
            rw [h.2.2]
          · split at h
            · cases got <;> cases exp <;> simp at h
              rw [h]
            · cases h

/-- `lean__tc_infer_constant` (depth `1`) on ANY constant `(.const nm us)` whose `akfExpectedTy`
is defined (`Nat`, `UInt64`, `String`, `ByteArray`, `ByteArray.mk`, `NativeBinWp.mk_bv_unsat`,
`evalNativeBinRc`, `Eq.{1}`, `Eq.refl.{1}`), for both `io = false` and `io = true`! -/
theorem akf_inferConst_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet : Nat}
    {bud env oc lkenv cfgMs rawBase extInv H R A F d kf e nm us tyE io m}
    {Q : Post [.bool, i64, i32]}
    (hLkenvEq : cfgMs.lkenv = lkenv)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e (.const nm us)) (hRe : RcReachMs cfgMs.R_env R H e)
    (hExp : akfExpectedTy progNat fuelNat workCap (.const nm us) = some tyE)
    (hQ : ∀ ok r ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r tyE ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R r) A F d
          kf m') →
      Q (ok, r, ec, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 1 "lean__tc_infer_constant" [i64, i64, i64, .bool]
      [.bool, i64, i32] (cfgMs.rt, cfgMs.tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hEnvOps := UnivMpzBoundLePart4.sfMpzBoundLe_envOps_compiled_rawExt cfgMs rawBase extInv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFn : lean__tc_infer_constant ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFn ?_
  change leanTcInferConstantSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, e, io, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcInferConstantSpec]
  obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hm)
  refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
  have he0 := he
  rcases he with ⟨nmP, lsP, hcE, hnm, hls⟩
  have hRls : RcReachMs cfgMs.R_env R H lsP :=
    UnivTcTotalTermBase.rcReachMs_child_ctor hRe hcE (by simp)
  have hGet0 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
      (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = nmP ∧ m' = m)
        (msReach_to_liveHeapInv (akf_inv_to_ms hm)) hcE (i := 0) (by simp) (by decide) ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGet0, ?_⟩
  rintro ⟨nmP', ⟨⟩⟩ m0a ⟨hnmEq, hm0a⟩; dsimp only at hnmEq; subst nmP'; subst m0a
  have hGet1 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
      (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = lsP ∧ m' = m)
        (msReach_to_liveHeapInv (akf_inv_to_ms hm)) hcE (i := 1) (by simp) (by decide) ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGet1, ?_⟩
  rintro ⟨lsP', ⟨⟩⟩ m0b ⟨hlsEq, hm0b⟩; dsimp only at hlsEq; subst lsP'; subst m0b
  have hEnvCells : ∃ R1 R2 R3 R4, (cell64 cfgMs.tc cfgMs.st ⋆ R1) m ∧
      (cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆ R2) m ∧ (cell64 cfgMs.st cfgMs.rt ⋆ R3) m ∧
      (cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ R4) m ∧ cfgMs.envP ≠ 0#64 := by
    rcases akf_inv_to_ms hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmEnv, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem
    exact ⟨_, _, _, _, by fperm hmem, by fperm hmem, by fperm hmem, by fperm hmem, hmEnv.1.1.1⟩
  obtain ⟨Re1, Re2, Re3, Re4, hme1, hme2, hme3, hme4, henvNe0⟩ := hEnvCells
  refine ⟨cfgMs.st, Re1, hme1, cfgMs.envP, Re2, hme2, ?_⟩
  dsimp only; rw [ite_eq_left henvNe0]
  refine ⟨cfgMs.rt, Re3, hme3, cfgMs.pool, Re4, hme4, ?_⟩
  refine ⟨_, hLiftP (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64]) (by mext)
    (hLiftExt (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64])
      (by mext) (by decide) (by decide)
      (khd_envFind_ok (akf_inv_to_ms hm) ⟨Re2, hme2⟩ hnm fun ci hci => ?_)),
    fun _ _ hp => hp⟩
  dsimp only [leanTcInferConstAfterCi]
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0]
    exact akf_fail_ok (extInv := extInv) (fun hle h => extMono hle h)
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
      hm (by decide) (liveExprIn_liveObjAtH he0) (Or.inl rfl)
      (kftc_liveNameIn_liveObjAtH hnm)
      fun ec H1 m1 hMs1 hI1 => hQ false 0#64 ec H1 m1 hMs1 (fun _ => hI1) (fun h => by cases h)
  · rw [ite_eq_right hci0]
    obtain ⟨cinfo, hciLive, hRci, _, hfind⟩ := hci hci0
    rw [hLkenvEq] at hfind
    have hCiSpec : (us = [] ∧ cinfo.toConstantVal.levelParams = [] ∧
        cinfo.toConstantVal.type = tyE) ∨
        (us = [.succ .zero] ∧ cinfo.toConstantVal.levelParams = [lkStrName1 "u"] ∧
         ((cinfo = .inductInfo lkEqIndValW ∧ tyE = kfEq1PiTy) ∨
          (cinfo = .ctorInfo lkEqReflValW ∧ tyE = kfEqRefl1PiTy))) := by
      have hPinAt : ∀ p ∈ kwPinSpecsArb progNat fuelNat workCap stubRet, p.name = nm →
          cinfo.toConstantVal = p.expected.toConstantVal := fun p hp hnmEq => by
        obtain ⟨got, hgF, hgM⟩ := hPins.2 p hp
        rw [hnmEq, hfind] at hgF; injection hgF with hg; subst hg
        exact kftc_pinMatches_cval hgM
      cases us with
      | nil =>
        unfold akfExpectedTy at hExp; dsimp only at hExp
        split at hExp
        · rename_i h; simp only [beq_iff_eq] at h; subst h; injection hExp with h; subst h
          have hc := hPinAt _ (by unfold kwPinSpecsArb; exact List.mem_cons_self) rfl
          exact Or.inl ⟨rfl, by rw [hc]; rfl, by rw [hc]; rfl⟩
        · split at hExp
          · rename_i h; simp only [beq_iff_eq] at h; subst h; injection hExp with h; subst h
            have hc := hPinAt _ (by unfold kwPinSpecsArb; iterate 5 apply List.mem_cons_of_mem
                                    exact List.mem_cons_self) rfl
            exact Or.inl ⟨rfl, by rw [hc]; rfl, by rw [hc]; rfl⟩
          · split at hExp
            · rename_i h; simp only [beq_iff_eq] at h; subst h; injection hExp with h; subst h
              have hc := hPinAt _ (by unfold kwPinSpecsArb; iterate 3 apply List.mem_cons_of_mem
                                      exact List.mem_cons_self) rfl
              exact Or.inl ⟨rfl, by rw [hc]; rfl, by rw [hc]; rfl⟩
            · split at hExp
              · rename_i h; simp only [beq_iff_eq] at h; subst h; injection hExp with h; subst h
                have hc := hPinAt _ (by unfold kwPinSpecsArb; iterate 6 apply List.mem_cons_of_mem
                                        exact List.mem_cons_self) rfl
                exact Or.inl ⟨rfl, by rw [hc]; rfl, by rw [hc]; rfl⟩
              · split at hExp
                · rename_i h; simp only [beq_iff_eq] at h; subst h; injection hExp with h; subst h
                  have hc := hPinAt _ (by unfold kwPinSpecsArb; iterate 7 apply List.mem_cons_of_mem
                                          exact List.mem_cons_self) rfl
                  exact Or.inl ⟨rfl, by rw [hc]; rfl, by rw [hc]; rfl⟩
                · split at hExp
                  · rename_i h; simp only [beq_iff_eq] at h; subst h; injection hExp with h; subst h
                    have hc := hPinAt _ (by unfold kwPinSpecsArb; iterate 9 apply
                      List.mem_cons_of_mem
                                            exact List.mem_cons_self) rfl
                    exact Or.inl ⟨rfl, by rw [hc]; rfl, by rw [hc]; rfl⟩
                  · split at hExp
                    · rename_i h; simp only [beq_iff_eq] at h; subst h
                      injection hExp with h; subst h
                      have hc := hPinAt _
                        (by unfold kwPinSpecsArb; iterate 10 apply List.mem_cons_of_mem
                            exact List.mem_cons_self) rfl
                      exact Or.inl ⟨rfl, by rw [hc]; rfl, by rw [hc]; rfl⟩
                    · cases hExp
      | cons u1 us1 =>
        cases u1 with
        | succ u0 =>
          cases u0 with
          | zero =>
            cases us1 with
            | nil =>
              unfold akfExpectedTy at hExp; dsimp only at hExp
              split at hExp
              · rename_i h; simp only [beq_iff_eq] at h; subst h; injection hExp with h; subst h
                rw [hEqEnv.1] at hfind; injection hfind with hciEq; subst hciEq
                exact Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
              · split at hExp
                · rename_i h; simp only [beq_iff_eq] at h; subst h; injection hExp with h; subst h
                  rw [hEqEnv.2.1] at hfind; injection hfind with hciEq; subst hciEq
                  exact Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
                · cases hExp
            | cons _ _ => simp [akfExpectedTy] at hExp
          | _ => simp [akfExpectedTy] at hExp
        | _ => simp [akfExpectedTy] at hExp
    have hGetLps := hLiftExt (ex := Extern.mk "lk_cinfo_lparams" [i64] [i64])
      (by mext) (by decide) (by decide)
      (hEnvOps.cinfoLparams_ok ⟨H, akf_inv_to_ms hm, rfl⟩
        (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciLive) (rcReachMs_mask_iff.mpr hRci)
        (Q := fun (ps, ()) m' => m' = m ∧ LiveLpsIn H ps cinfo.toConstantVal.levelParams ∧
          RcReachMs cfgMs.R_env R H ps)
        fun ps hps hRps => ⟨rfl, liveLpsIn_mask_iff.mp hps, rcReachMs_mask_iff.mp hRps⟩)
    refine ⟨_, hLiftP (ex := Extern.mk "lk_cinfo_lparams" [i64] [i64]) (by mext) hGetLps, ?_⟩
    rintro ⟨ps, ⟨⟩⟩ m0c ⟨hm0c, hps, hRps⟩; subst m0c
    have hLenP := hLiftExt (ex := Extern.mk "lk_list_length" [i64] [i64])
      (by mext) (by decide) (by decide)
      (hEnvOps.listLength_lps_ok ⟨H, akf_inv_to_ms hm, rfl⟩
        (liveLpsIn_mask_iff.mpr hps) (Q := fun _ m' => m' = m) fun _ => rfl)
    refine ⟨_, hLiftP (ex := Extern.mk "lk_list_length" [i64] [i64]) (by mext) hLenP, ?_⟩
    rintro ⟨np, ⟨⟩⟩ m0d hm0d; subst m0d
    have hLenL := hLiftExt (ex := Extern.mk "lk_list_length" [i64] [i64])
      (by mext) (by decide) (by decide)
      (hEnvOps.listLength_lvls_ok ⟨H, akf_inv_to_ms hm, rfl⟩
        (liveLvlsIn_mask_iff.mpr hls.1) (Q := fun _ m' => m' = m) fun _ => rfl)
    refine ⟨_, hLiftP (ex := Extern.mk "lk_list_length" [i64] [i64]) (by mext) hLenL, ?_⟩
    rintro ⟨nl, ⟨⟩⟩ m0e hm0e; subst m0e
    by_cases hlenNe : np ≠ nl
    · rw [ite_eq_left hlenNe]
      exact akf_fail_ok (extInv := extInv) (fun hle h => extMono hle h)
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        hm (by decide) (liveExprIn_liveObjAtH he0) (Or.inl rfl) (kftc_liveNameIn_liveObjAtH hnm)
        fun ec H1 m1 hMs1 hI1 => hQ false 0#64 ec H1 m1 hMs1 (fun _ => hI1) (fun h => by cases h)
    · rw [ite_eq_right hlenNe]
      have hInstRun : ∀ m1, AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H
        R A F d kf m1 →
          TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0) "lk_cinfo_type" [i64] i64
            (ci, ()) (fun cty =>
            TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0) "lk_expr_instantiate_lparams"
              [i64, i64, i64, i64, i64] i64 (cfgMs.rt, cfgMs.pool, cty, ps, lsP, ()) (fun res =>
              mAdoptExpr (lkTcFullStepPrev Γext 0) cfgMs.tc res
                (fun ec m' => Q (false, 0#64, ec, ()) m')
                (fun v m' => Q (true, v, 0#32, ()) m'))) m1 := by
        intro m1 hI1
        have hGetTy := hLiftExt (ex := Extern.mk "lk_cinfo_type" [i64] [i64])
          (by mext) (by decide) (by decide)
          (hEnvOps.cinfoType_ok ⟨H, akf_inv_to_ms hI1, rfl⟩
            (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciLive) (rcReachMs_mask_iff.mpr hRci)
            (Q := fun (ty, ()) m' => m' = m1 ∧ LiveExprIn H ty cinfo.toConstantVal.type)
            fun ty hty _ => ⟨rfl, liveExprIn_mask_iff.mp hty⟩)
        refine ⟨_, hLiftP (ex := Extern.mk "lk_cinfo_type" [i64] [i64]) (by mext) hGetTy, ?_⟩
        rintro ⟨cty, ⟨⟩⟩ m1a ⟨hm1a, hcty⟩; subst m1a
        have hvDb : ∀ v ∈ us, v.DepthBounded := fun v hv => by
          rcases hCiSpec with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · cases hv
          · simp only [List.mem_singleton] at hv; subst hv
            unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide
        refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_instantiate_lparams"
            [i64, i64, i64, i64, i64] [i64]) (by mext)
          (akf_instLParams_ok (extInv := extInv) (Ψ1b := Ψ1b) api ro (kB := kB)
            extMono extFramed hI1 hcty hps hls.1 hvDb fun res H2 m2 hMs2 hI2 hres => by
            dsimp only [mAdoptExpr]
            by_cases hr0 : res = 0#64
            · subst hr0; rw [ite_eq_left rfl] at hI2 ⊢
              exact akf_failOom_ok
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
                fun ec m3 hI3 => hQ false 0#64 ec H2 m3 hMs2 (fun _ => akf_inv_to_ms hI3)
                  (fun h => by cases h)
            · rw [ite_eq_right hr0] at hI2 ⊢
              obtain ⟨rE, hrL, hrel⟩ := hres hr0
              have hrEq : rE = tyE := by
                rcases hCiSpec with ⟨rfl, hlp0, hty0⟩ | ⟨rfl, hlp1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · rw [hlp0, hty0] at hrel; exact kftc_exprInst_nil hrel
                · rw [hlp1] at hrel; exact kftc_eq1_inst hrel
                · rw [hlp1] at hrel; exact kftc_eqRefl1_inst hrel
              subst hrEq
              exact hQ true res 0#32 H2 m2 hMs2 (fun h => by cases h) fun _ => ⟨hr0, hrL, hI2⟩),
          fun _ _ hp => hp⟩
      cases io
      · simp only [↓reduceIte]
        have hRunLvls : ∀ m1, AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv
          H R A F d kf m1 →
            ∃ n : Nat, leanTcCheckLevelsLoop (lkTcFullStepPrev Γext 0) cfgMs.tc
              (fun m3 => TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0) "lk_cinfo_type"
                [i64] i64 (ci, ()) (fun cty =>
                TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0)
                  "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] i64
                  (cfgMs.rt, cfgMs.pool, cty, ps, lsP, ()) (fun res =>
                  mAdoptExpr (lkTcFullStepPrev Γext 0) cfgMs.tc res
                    (fun ec m' => Q (false, 0#64, ec, ()) m')
                    (fun v m' => Q (true, v, 0#32, ()) m'))) m3) Q n lsP m1 := by
          intro m1 hI1
          rcases hCiSpec with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · refine ⟨1, ?_⟩; dsimp only [leanTcCheckLevelsLoop]
            have hls1 : lsP = 1#64 := hls.1
            have hRun := hInstRun m1 hI1
            rw [hls1] at hRun ⊢
            rw [ite_eq_right (by decide)]
            exact hRun
          · refine ⟨2, ?_⟩; dsimp only [leanTcCheckLevelsLoop]
            rcases hls with ⟨⟨hdP, tlP, hcLs, hhd, htl⟩, hdbLs⟩
            have hne0 : lsP ≠ 0#64 ∧ (lsP &&& 1#64) = 0#64 :=
              ⟨hcLs.1, by have h := hcLs.2.1; unfold isTaggedScalar at h; simpa using h⟩
            rw [ite_eq_left hne0]
            have hHd := hLiftExt (ex := Extern.mk "lk_list_head" [i64] [i64])
              (by mext) (by decide) (by decide)
              (hEnvOps.listHead_lvls_ok ⟨H, akf_inv_to_ms hI1, rfl⟩
                (liveLvlsIn_mask_iff.mpr ⟨hdP, tlP, hcLs, hhd, htl⟩) (rcReachMs_mask_iff.mpr hRls)
                (Q := fun (u, ()) m' => m' = m1 ∧ LiveLevelIn H u (.succ .zero))
                fun u hu _ => ⟨rfl, liveLevelIn_mask_iff.mp hu⟩)
            refine ⟨_, hLiftP (ex := Extern.mk "lk_list_head" [i64] [i64]) (by mext) hHd, ?_⟩
            rintro ⟨u, ⟨⟩⟩ m1a ⟨hm1a, hu⟩; subst m1a
            refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_check_level" [i64, i64] [i32]) (by mext)
              (hLiftExt (ex := Extern.mk "lk_tc_check_level" [i64, i64] [i32])
                (by mext) (by decide) (by decide)
                (kftc_checkLevel_ok hI1 (fun hle h => extMono hle h) (fun h => extFramed h) hu
                  fun ok H2 m2 hMs2 hF2 hT2 => by
                    dsimp only
                    by_cases hok0 : ok = 0#32
                    · rw [ite_eq_left hok0]
                      exact UnivV2LiveKissatHitDefEqInfer.khds_tcErrCode_inv
                        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                        (hF2 hok0) (by decide) fun ec m3 hI3 =>
                          hQ false 0#64 ec H2 m3 hMs2 (fun _ => hI3) (fun h => by cases h)
                    · rw [ite_eq_right hok0]
                      obtain ⟨hH2Eq, hI2⟩ := hT2 hok0; subst H2
                      have hTl := hLiftExt (ex := Extern.mk "lk_list_tail" [i64] [i64])
                        (by mext) (by decide) (by decide)
                        (hEnvOps.listTail_lvls_ok ⟨H, akf_inv_to_ms hI2, rfl⟩
                          (liveLvlsIn_mask_iff.mpr ⟨hdP, tlP, hcLs, hhd, htl⟩)
                          (rcReachMs_mask_iff.mpr hRls)
                          (Q := fun (t, ()) m' => m' = m2 ∧ LiveLevelsIn H t [])
                          fun t ht _ => ⟨rfl, liveLvlsIn_mask_iff.mp ht⟩)
                      refine ⟨_, hLiftP (ex := Extern.mk "lk_list_tail" [i64] [i64])
                        (by mext) hTl, ?_⟩
                      rintro ⟨t, ⟨⟩⟩ m2a ⟨hm2a, htNil⟩; subst m2a
                      dsimp only [leanTcCheckLevelsLoop]
                      have ht1 : t = 1#64 := htNil
                      rw [ht1, ite_eq_right (by decide)]
                      exact hInstRun m2 hI2)),
              fun _ _ hp => hp⟩
        have hDsCell : ∃ Rds, (cell (t := i32) (cfgMs.tc + 32#64) cfgMs.defSafety ⋆ Rds) m := by
          rcases akf_inv_to_ms hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
          unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
        obtain ⟨Rds, hmDs⟩ := hDsCell
        have hChkPart :
            TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0) "lk_cinfo_is_defn" [i64] i32
              (ci, ()) (fun isd m4 =>
                if isd ≠ 0#32 then
                  TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0) "lk_cinfo_val" [i64]
                    i64 (ci, ()) (fun dv =>
                    TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0) "lk_defn_val_safety"
                      [i64] i32 (dv, ()) (fun dsf m5 =>
                      if dsf = 2#32 then
                        TypeChecker.EngineWpCore.mRd32 (cfgMs.tc + 32#64) (fun ds m6 =>
                          if ds = 1#32 then
                            TypeChecker.EngineWpCore.mTcFail (lkTcFullStepPrev Γext 0) cfgMs.tc
                              13#32 e 0#64 nmP (fun ec m' => Q (false, 0#64, ec, ()) m') m6
                          else ∃ n : Nat, leanTcCheckLevelsLoop (lkTcFullStepPrev Γext 0) cfgMs.tc
                            (fun m3 => TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0)
                              "lk_cinfo_type" [i64] i64 (ci, ()) (fun cty =>
                              TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0)
                                "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] i64
                                (cfgMs.rt, cfgMs.pool, cty, ps, lsP, ()) (fun res =>
                                mAdoptExpr (lkTcFullStepPrev Γext 0) cfgMs.tc res
                                  (fun ec m' => Q (false, 0#64, ec, ()) m')
                                  (fun v m' => Q (true, v, 0#32, ()) m'))) m3) Q n lsP m6) m5
                      else ∃ n : Nat, leanTcCheckLevelsLoop (lkTcFullStepPrev Γext 0) cfgMs.tc
                        (fun m3 => TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0)
                          "lk_cinfo_type" [i64] i64 (ci, ()) (fun cty =>
                          TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0)
                            "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] i64
                            (cfgMs.rt, cfgMs.pool, cty, ps, lsP, ()) (fun res =>
                            mAdoptExpr (lkTcFullStepPrev Γext 0) cfgMs.tc res
                              (fun ec m' => Q (false, 0#64, ec, ()) m')
                              (fun v m' => Q (true, v, 0#32, ()) m'))) m3) Q n lsP m5)) m4
                else ∃ n : Nat, leanTcCheckLevelsLoop (lkTcFullStepPrev Γext 0) cfgMs.tc
                  (fun m3 => TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0)
                    "lk_cinfo_type" [i64] i64 (ci, ()) (fun cty =>
                    TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0)
                      "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] i64
                      (cfgMs.rt, cfgMs.pool, cty, ps, lsP, ()) (fun res =>
                      mAdoptExpr (lkTcFullStepPrev Γext 0) cfgMs.tc res
                        (fun ec m' => Q (false, 0#64, ec, ()) m')
                        (fun v m' => Q (true, v, 0#32, ()) m'))) m3) Q n lsP m4) m := by
          have hIsD := hLiftExt (ex := Extern.mk "lk_cinfo_is_defn" [i64] [i32])
            (by mext) (by decide) (by decide)
            (hEnvOps.cinfoIsDefn_ok ⟨H, akf_inv_to_ms hm, rfl⟩
              (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciLive)
              (Q := fun (isd, ()) m' => m' = m ∧ (isd ≠ 0#32 → ∃ dv, cinfo = .defnInfo dv))
              fun isd hisd => ⟨rfl, fun hne => by
                have h := hisd hne; cases cinfo <;> simp at h; exact ⟨_, rfl⟩⟩)
          refine ⟨_, hLiftP (ex := Extern.mk "lk_cinfo_is_defn" [i64] [i32]) (by mext) hIsD, ?_⟩
          rintro ⟨isd, ⟨⟩⟩ m1a ⟨hm1a, hIsDef⟩; subst m1a
          dsimp only
          by_cases hd0 : isd ≠ 0#32
          · rw [ite_eq_left hd0]
            obtain ⟨dval, hciDef⟩ := hIsDef hd0
            have hVal := hLiftExt (ex := Extern.mk "lk_cinfo_val" [i64] [i64])
              (by mext) (by decide) (by decide)
              (hEnvOps.cinfoVal_ok ⟨H, akf_inv_to_ms hm, rfl⟩
                (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciLive)
                (rcReachMs_mask_iff.mpr hRci)
                (Q := fun (dv, ()) m' => m' = m ∧
                  LkDefinitionVal.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty dval dv)
                fun dv _ hdv _ _ _ => ⟨rfl, hdv dval hciDef⟩)
            refine ⟨_, hLiftP (ex := Extern.mk "lk_cinfo_val" [i64] [i64]) (by mext) hVal, ?_⟩
            rintro ⟨dv, ⟨⟩⟩ m1b ⟨hm1b, hdv⟩; subst m1b
            have hSf := hLiftExt (ex := Extern.mk "lk_defn_val_safety" [i64] [i32])
              (by mext) (by decide) (by decide)
              (hEnvOps.defnValSafety_ok ⟨H, akf_inv_to_ms hm, rfl⟩ hdv
                (Q := fun _ m' => m' = m) fun _ => rfl)
            refine ⟨_, hLiftP (ex := Extern.mk "lk_defn_val_safety" [i64] [i32]) (by mext) hSf, ?_⟩
            rintro ⟨dsf, ⟨⟩⟩ m1c hm1c; subst m1c
            by_cases hsf2 : dsf = 2#32
            · rw [ite_eq_left hsf2]
              refine ⟨cfgMs.defSafety, Rds, hmDs, ?_⟩
              dsimp only
              by_cases hds1 : cfgMs.defSafety = 1#32
              · rw [ite_eq_left hds1]
                exact akf_fail_ok (extInv := extInv) (fun hle h => extMono hle h)
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                  hm (by decide) (liveExprIn_liveObjAtH he0) (Or.inl rfl)
                  (kftc_liveNameIn_liveObjAtH hnm)
                  fun ec H1 m1 hMs1 hI1' => hQ false 0#64 ec H1 m1 hMs1 (fun _ => hI1')
                    (fun h => by cases h)
              · rw [ite_eq_right hds1]; exact hRunLvls m hm
            · rw [ite_eq_right hsf2]; exact hRunLvls m hm
          · rw [ite_eq_right hd0]; exact hRunLvls m hm
        have hIsU := hLiftExt (ex := Extern.mk "lk_cinfo_is_unsafe" [i64] [i32])
          (by mext) (by decide) (by decide)
          (hEnvOps.cinfoIsUnsafe_ok ⟨H, akf_inv_to_ms hm, rfl⟩
            (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciLive)
            (Q := fun _ m' => m' = m) fun _ => rfl)
        refine ⟨_, hLiftP (ex := Extern.mk "lk_cinfo_is_unsafe" [i64] [i32]) (by mext) hIsU, ?_⟩
        rintro ⟨isu, ⟨⟩⟩ m0f hm0f; subst m0f
        dsimp only
        by_cases hu0 : isu ≠ 0#32
        · rw [ite_eq_left hu0]
          refine ⟨cfgMs.defSafety, Rds, hmDs, ?_⟩
          dsimp only
          by_cases hds0 : cfgMs.defSafety ≠ 0#32
          · rw [ite_eq_left hds0]
            exact akf_fail_ok (extInv := extInv) (fun hle h => extMono hle h)
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
              hm (by decide) (liveExprIn_liveObjAtH he0) (Or.inl rfl)
              (kftc_liveNameIn_liveObjAtH hnm)
              fun ec H1 m1 hMs1 hI1 => hQ false 0#64 ec H1 m1 hMs1 (fun _ => hI1)
                (fun h => by cases h)
          · rw [ite_eq_right hds0]; exact hChkPart
        · rw [ite_eq_right hu0]; exact hChkPart
      · simp only [Bool.true_eq_false, ↓reduceIte]; exact hInstRun m hm

end

#assert_std3 akf_leanWhnfCoreEasy_ok
#assert_std3 akf_whnfCoreEasy_ok
#assert_std3 akf_ensureSortCore_sort_ok
#assert_std3 akf_lkEnsureSort_sort_ok
#assert_std3 akf_ensurePi_pi_ok
#assert_std3 akf_quickDefEq_ok
#assert_std3 akf_leanIsDefEq_quickEqv_ok
#assert_std3 akf_lkIsDefEq_quickEqv_ok
#assert_std3 akf_inferLit_ok
#assert_std3 akf_inc_expr_ok
#assert_std3 akf_inferSort_ok
#assert_std3 akf_inferConst_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksTcCore
