/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundLift
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTopBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase

/-!
# V2 SingleFile Layer-1 / Layer-1b Glue Bridges (`SingleFile/UnivV2Layer1bGlue`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/
`abbrev .*Hyp`) bridges closing the last two Layer-1 / Layer-1b glue gaps:

1. **Gap 2 (`hΓ1b`) Arch-Free Elimination:**
   - `linkedCertSccTables_sem_mono_extSigs`: extSigs-scoped `Env.le` monotonicity for any
     non-empty `LinkedCertSccTables`.
   - `sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1` &
     `sfMpzBoundLeCompiledEnv_cleanL1b_le_Γ1b`: directly lift `sfMpzBoundLeCompiledEnv Ψ` on all
     clean Layer-1 (`sfTcReachL1Fns`) and Layer-1b (`sfCleanL1bMod.fns`) callees into
     `Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns`.
   - `sfMpzBoundLe_lowerOps_semAt_Γ1b_rawExt`, `sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt`, and
     `sfV2AdBridge_extSem_has_lifecycle_Γ1b`: discharge ALL `7` MR 128 TC entries and TC adapter
     lifecycle callees directly over `Γ1b` with **ZERO `hΓ1b` hypothesis** (extended to all `4`
     V2 TC adapters & live MR 172 `v2Plug_live` in `SingleFile/UnivV2Layer1bGlueTop`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.Std3CleanCacheWp
open TypeChecker.Spec TypeChecker.State TypeChecker.Engine TypeChecker.EngineProofs
open TypeChecker.EngineWpCore (cCall t1 t2 t3)
open TypeChecker.EngineWpState (SpecMono lkCps lkAppRevArgsMem)
open TypeChecker.EngineWpFullRec
open SingleFile.Kernel SingleFile.Wp SingleFile.FullWpCanon
open SingleFile.FullWpEmbed SingleFile.FullWpL2Api SingleFile.FullWpBadHdr
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivLeafQuotSafeBase SingleFile.UnivLeafQuotSafeWitness
open SingleFile.UnivTcCicEnvWpBase (lkEnvLiveMem_to_sfIsQuotInit liveCtor_sep)
open SingleFile.UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open SingleFile.UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open SingleFile.UnivTcCicEnvWpMaps (lkTcUnfoldDefinitionLiveSpec lkApplyRevArgsLiveSpec)
open SingleFile.UnivTcCicEnvWpCompiled (sfLowerExtraSpecs sfLowerCompiledEnv sfLowerBaseEnv)
open SingleFile.UnivTcCicEnvWpState (SfUnfoldCoreSpec SfUnfoldDefPlainSpec)
open SingleFile.UnivTcCicUnifiedWpBase (lkEnvLiveMemVerCov)
open SingleFile.UnivTcCicUnifiedWpUnfold (SfUnifiedUnfoldCoreSpec SfUnifiedUnfoldDefPlainSpec)
open SingleFile.UnivTcCicUnifiedWp (sfUnifiedExtraSpecs sfUnifiedCompiledEnv)
open SingleFile.UnivTcFullAssemblyWpBase (sfAssemblyCompiledEnv sfAssemblyCore_whnfRecCompiledSpecs)
open SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp bufA bufF)
open SingleFile.UnivTcDefEqDeltaWpBase (LkLiveObjAtH lkExprTag liveExprIn_lkObjTagSpec)
open SingleFile.UnivTcWhnfDeepWpInstBase (lkEnvLiveMemCov_to_liveMem)
open SingleFile.UnivTcZeroAlgBase (sfFullCompiledTcMod sfAlgAllCompiledEnv)
open SingleFile.UnivTcTotalTermBase SingleFile.UnivTcTotalTermCore
open SingleFile.UnivTcTotalTermEnv (sfTcTotalTermAlgExtSpecs sfMsUnfoldCoreSpec sfMsUnfoldDefSpec)
open SingleFile.UnivTcMemSafeLowerTop (sfTcMemSafeInvalidOpEnv)
open SingleFile.UnivMpzBoundLeBase SingleFile.UnivMpzBoundLeReach SingleFile.UnivMpzBoundLeEnv
open SingleFile.UnivMpzBoundLePart2 SingleFile.UnivMpzBoundLePart3a SingleFile.UnivMpzBoundLeTop
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundL1 SingleFile.UnivTcBudgetStepSoundLift
open SingleFile.UnivTcBudgetStepMemSafeBase SingleFile.UnivTcBudgetStepMemSafeTop
open SingleFile.UnivV2AccelTcSafeTopBridgeBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Layer1bGlue leaked arch imports: {arch.toList}"

/-! ## 0. ExtSigs-Scoped `LinkedCertSccTables.sem` Monotonicity -/

private theorem lg_env_lfp_mono {Φ₁ Φ₂ : Env → Env} (hm₂ : Env.mono Φ₂)
    (h : ∀ G, Env.le (Φ₁ G) (Φ₂ G)) : Env.le (Env.lfp Φ₁) (Env.lfp Φ₂) :=
  Env.lfp_le fun f as bs xs m P E hf =>
    Env.lfp_pre hm₂ f as bs xs m P E (h (Env.lfp Φ₂) f as bs xs m P E hf)

private theorem lg_env_sccStep_mono_ext {M : Module} {Γ₁ Γ₂ Γext₁ Γext₂ : Env}
    (h1 : Env.le Γ₁ Γ₂)
    (h2 : ∀ f as bs, (f, as, bs) ∈ M.externs.map Extern.sig →
      ∀ xs m Q X, Γext₁ f as bs xs m Q X → Γext₂ f as bs xs m Q X) :
    Env.le (Env.sccStep M Γ₁ Γext₁) (Env.sccStep M Γ₂ Γext₂) := by
  intro f as bs xs m Q X h
  rcases h with ⟨hf, hG⟩ | ⟨he, hE⟩
  · exact Or.inl ⟨hf, h1 f as bs xs m Q X hG⟩
  · exact Or.inr ⟨he, h2 f as bs he xs m Q X hE⟩

private theorem lg_budget_sccStep_mono_ext {BM : BudgetModule} {Γ₁ Γ₂ Γext₁ Γext₂ : Env}
    (h1 : Env.le Γ₁ Γ₂)
    (h2 : ∀ f as bs, (f, as, bs) ∈ BM.extSigs →
      ∀ xs m Q X, Γext₁ f as bs xs m Q X → Γext₂ f as bs xs m Q X) :
    Env.le (BudgetEnv.sccStep BM Γ₁ Γext₁) (BudgetEnv.sccStep BM Γ₂ Γext₂) := by
  intro f as bs xs m Q X h
  rcases h with ⟨hf, hG⟩ | ⟨he, hE⟩
  · exact Or.inl ⟨hf, h1 f as bs xs m Q X hG⟩
  · exact Or.inr ⟨he, h2 f as bs he xs m Q X hE⟩

private theorem lg_env_semScc_mono_extSigs (M : Module) {Γ₁ Γ₂ : Env}
    (hle : ∀ f as bs, (f, as, bs) ∈ M.externs.map Extern.sig →
      ∀ xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X) :
    Env.le (Env.semScc M Γ₁) (Env.semScc M Γ₂) := by
  refine lg_env_lfp_mono (sccOp_mono M Γ₂) fun G f as bs xs m Q X h => ?_
  rcases h with ⟨hsig, fn, hmem, hnm, ha, hr, hwp⟩
  exact ⟨hsig, fn, hmem, hnm, ha, hr,
    wp_env_mono (lg_env_sccStep_mono_ext (Env.le_refl G) hle) _ m hwp⟩

private theorem lg_budget_semScc_mono_extSigs (BM : BudgetModule) {Γ₁ Γ₂ : Env}
    (hle : ∀ f as bs, (f, as, bs) ∈ BM.extSigs →
      ∀ xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X) :
    BudgetEnv.le (BudgetEnv.semScc BM Γ₁) (BudgetEnv.semScc BM Γ₂) := by
  refine BudgetEnv.lfp_mono (BudgetEnv.sccOp_mono BM Γ₂) fun G sb f as bs xs m Q X h => ?_
  rcases h with ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, hwp⟩
  exact ⟨bfn, hmem, hnm, ha, hr, hmax, hmin,
    wp_env_mono (lg_budget_sccStep_mono_ext (Env.le_refl _) hle) _ m hwp⟩

private theorem lg_chunk_sem_mono_extSigs {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} (extSigs : List SigEntry) (c : Chunk T lt exits nX) {Γ₁ Γ₂ : Env}
    (hle : ∀ f as bs, (f, as, bs) ∈ extSigs →
      ∀ xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X) :
    Env.le (c.sem extSigs Γ₁) (c.sem extSigs Γ₂) := by
  cases c with
  | acyc cc =>
    have hE : ∀ f as bs, (f, as, bs) ∈ (externsOfSigs extSigs).map Extern.sig →
        ∀ xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X := by
      rw [externsOfSigs_map_sig]; exact hle
    exact lg_env_sccStep_mono_ext (lg_env_semScc_mono_extSigs _ hE) hE
  | recBudgetSCC _ bfs _ maxB expB _ =>
    have hE : ∀ f as bs,
        (f, as, bs) ∈ ({ fns := bfs, externs := externsOfSigs extSigs, exits := exits } :
          BudgetModule).extSigs →
        ∀ xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X := by
      dsimp only [BudgetModule.extSigs]; rw [externsOfSigs_map_sig]; exact hle
    exact lg_budget_sccStep_mono_ext
      (fun g a b x m' P E hg => lg_budget_semScc_mono_extSigs _ hE _ g a b x m' P E hg) hE

private theorem lg_chunkTables_sem_mono_extSigs {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} (extSigs : List SigEntry)
    (c : ChunkTables T lt tables exits nX) {Γ₁ Γ₂ : Env}
    (hle : ∀ f as bs, (f, as, bs) ∈ extSigs →
      ∀ xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X) :
    Env.le (c.sem extSigs Γ₁) (c.sem extSigs Γ₂) := by
  cases c with
  | legacy lc _ => exact lg_chunk_sem_mono_extSigs extSigs lc hle
  | acyc cc =>
    have hE : ∀ f as bs, (f, as, bs) ∈ (externsOfSigs extSigs).map Extern.sig →
        ∀ xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X := by
      rw [externsOfSigs_map_sig]; exact hle
    exact lg_env_sccStep_mono_ext (lg_env_semScc_mono_extSigs _ hE) hE
  | recBudgetSCC _ bfs _ maxB expB _ =>
    have hE : ∀ f as bs,
        (f, as, bs) ∈ ({ fns := bfs, externs := externsOfSigs extSigs, exits := exits } :
          BudgetModule).extSigs →
        ∀ xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X := by
      dsimp only [BudgetModule.extSigs]; rw [externsOfSigs_map_sig]; exact hle
    exact lg_budget_sccStep_mono_ext
      (fun g a b x m' P E hg => lg_budget_semScc_mono_extSigs _ hE _ g a b x m' P E hg) hE

public section

/-- **ExtSigs-Scoped `LinkedCertSccTables.sem` Monotonicity:**
for any non-empty `LinkedCertSccTables`, `Env.le (cert.sem Γ₁) (cert.sem Γ₂)` holds whenever
`Γ₁ ≤ Γ₂` on `extSigs` alone (regardless of `Γ₁`/`Γ₂` outside `extSigs`!). -/
theorem linkedCertSccTables_sem_mono_extSigs {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {extSigs : List SigEntry}
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (hne : cert.chunks ≠ []) {Γ₁ Γ₂ : Env}
    (hle : ∀ f as bs, (f, as, bs) ∈ extSigs →
      ∀ xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X) :
    Env.le (cert.sem Γ₁) (cert.sem Γ₂) := by
  unfold LinkedCertSccTables.sem
  cases hcs : cert.chunks with
  | nil => exact False.elim (hne hcs)
  | cons c cs =>
    dsimp only [semChunksTables]
    exact semChunksTables_mono cs (c.fns.map Fn.sig ++ extSigs)
      (lg_chunkTables_sem_mono_extSigs extSigs c hle)

end

/-! ## 1. `sfFullCompiledTcMod` Pool Partition & `sfMpzBoundLeCompiledEnv` → `Γ1b` Lifting -/

private def lgTcL1bNames : List String :=
  by_elab return Lean.toExpr (lkSfAccHookMod.fns.map Fn.name)
private def lgTcL2Names : List String :=
  by_elab return Lean.toExpr (lkSfTcEngineSccMod.fns.map Fn.name)
private def lgTcDeadCompNames : List String :=
  by_elab
    let comp := (sfFullCompiledTcMod.fns.map Fn.name).eraseDups
    let l1b := lkSfAccHookMod.fns.map Fn.name; let l2 := lkSfTcEngineSccMod.fns.map Fn.name
    return Lean.toExpr (comp.filter fun n =>
      !lkSfRtLiveNames.contains n && !l1b.contains n && !l2.contains n &&
      n != "lk_sf_tc_unfold_definition")

private theorem lgEq_of_mem_nodup {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {f g : Fn} (hf : f ∈ fs) (hg : g ∈ fs) (hnm : f.name = g.name) : f = g := by
  induction fs with | nil => cases hf | cons _ _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact (hnd.1 (hnm ▸ List.mem_map_of_mem hg')).elim
    · exact (hnd.1 (hnm.symm ▸ List.mem_map_of_mem hf')).elim
    · exact ih hnd.2 hf' hg'

private theorem lgMem_consH (hd : Fn) (tl : List Fn) : hd ∈ hd :: tl := List.mem_cons_self
private theorem lgMem_consT (hd e : Fn) (tl : List Fn) (h : e ∈ tl) : e ∈ hd :: tl :=
  List.mem_cons_of_mem hd h
private theorem lgMem_appL (e : Fn) (l r : List Fn) (h : e ∈ l) : e ∈ l ++ r :=
  List.mem_append_left r h
private theorem lgMem_appR (e : Fn) (l r : List Fn) (h : e ∈ r) : e ∈ l ++ r :=
  List.mem_append_right l h
private theorem lgForall_mem_nil {P : Fn → Prop} : ∀ f ∈ ([] : List Fn), P f := fun _ h => nomatch h
private theorem lgForall_mem_cons {P : Fn → Prop} {a : Fn} {as : List Fn} (ha : P a)
    (has : ∀ f ∈ as, P f) : ∀ f ∈ a :: as, P f :=
  fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (has _)
private theorem lgForall_mem_append {P : Fn → Prop} {l r : List Fn} (hl : ∀ f ∈ l, P f)
    (hr : ∀ f ∈ r, P f) : ∀ f ∈ l ++ r, P f :=
  fun f h => (List.mem_append.mp h).elim (hl f) (hr f)

private def lgPoolSpec (f : Fn) : Prop :=
  (lkSfRtLiveNames.contains f.name = true → sfTcBadUpstreamNames.contains f.name = false →
    f ∈ lkSfRtLiveMod.fns) ∧
  (lgTcL1bNames.contains f.name = true → f ∈ lkSfAccHookMod.fns) ∧
  (lgTcL2Names.contains f.name = true → f.name ≠ "lk_tc_unfold_definition" →
    f ∈ lkSfTcEngineSccMod.fns) ∧
  (f.name = "lk_sf_tc_unfold_definition" → f = lk_sf_tc_unfold_definition)

private def lgTcRtPool_fns : List Fn :=
  Core.Abstract.lkCoreFullMod.fns ++ Env.Decl.lkDecl_fns ++ Env.WhnfCore.lkWhnfCore_fns ++
  Env.C0pp1Prelude.lkC0pp1Util_fns ++ Runtime.RbMap.lkRbMap_fns ++ Core.ExprMap.lkExprMap_fns ++
  TypeChecker.LocalCtx.lkLocalCtx_fns

private theorem lgTcRtPool_sub_rtCore {f : Fn} (h : f ∈ lgTcRtPool_fns) :
    f ∈ lkSfRtCoreEnv_fns := by
  dsimp only [lgTcRtPool_fns] at h; dsimp only [lkSfRtCoreEnv_fns]
  simp only [List.mem_append] at h ⊢
  rcases h with (((((h | h) | h) | h) | h) | h) | h <;> simp [h]

private theorem lg_not_mem_of_tree_false {xs : List String} {t : SfStrTree}
    (hc : (xs.all fun s => t.mem s) = true) {s : String} (h : t.mem s = false) :
    xs.contains s = false := by
  cases hm : xs.contains s
  · rfl
  · have ht := List.all_eq_true.mp hc s (List.contains_iff_mem.mp hm); rw [h] at ht; cases ht

private theorem lgLiveTree_complete : (lkSfRtLiveNames.all fun s => sfLiveTree.mem s) = true := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  exact hD.1.1.1.1.1.1.1

private theorem lgL2Tree_complete : (lgTcL2Names.all fun s => sfL2Tree.mem s) = true := by
  t_kernel_rfl

private theorem lgPool_disj_all_b :
    ((lgTcRtPool_fns.all fun f => !lgTcL1bNames.contains f.name && !sfL2Tree.mem f.name &&
        (f.name != "lk_sf_tc_unfold_definition")) &&
     (lkSfAccHookMod.fns.all fun f => !sfLiveTree.mem f.name && !sfL2Tree.mem f.name &&
        (f.name != "lk_sf_tc_unfold_definition")) &&
     (lkTcEngineOwn_fns.all fun f => f.name == "lk_tc_set_err" ||
        (!sfLiveTree.mem f.name && !lgTcL1bNames.contains f.name &&
         (f.name != "lk_sf_tc_unfold_definition"))) &&
     (Env.CertSegs.lkEnvUpstreamCert_fns.all fun f => !sfLiveTree.mem f.name &&
        !lgTcL1bNames.contains f.name && !sfL2Tree.mem f.name &&
        (f.name != "lk_sf_tc_unfold_definition")) &&
     (lgTcDeadCompNames.all fun nm => !sfLiveTree.mem nm && !lgTcL1bNames.contains nm &&
        !sfL2Tree.mem nm && (nm != "lk_sf_tc_unfold_definition")) &&
     (Env.Environment.lkEnv_fns.all fun g => !lgTcL1bNames.contains g.name &&
        !sfL2Tree.mem g.name && (g.name != "lk_sf_tc_unfold_definition") &&
        (!sfLiveTree.mem g.name || (g.name != "lk_env_attach_upstream" &&
          g.name != "lk_env_detach_upstream"))) &&
     (Env.Environment.lkEnvRt_fns.all fun g => !lgTcL1bNames.contains g.name &&
        !sfL2Tree.mem g.name && (g.name != "lk_sf_tc_unfold_definition"))) = true := by t_kernel_rfl

private theorem lgFalse_of_eq {b : Bool} (h1 : b = false) (h2 : b = true) : False := by
  rw [h1] at h2; cases h2
private theorem lgNotLive_of_f {nm : String} (hf : sfIsLiveName nm = false)
    (hl : lkSfRtLiveNames.contains nm = true) : False := by
  rw [← sfIsLiveName_eq, hf] at hl; cases hl
private theorem lgNLv {s} (h : sfLiveTree.mem s = false) (hl : lkSfRtLiveNames.contains s = true) :
    False := lgFalse_of_eq (lg_not_mem_of_tree_false lgLiveTree_complete h) hl
private theorem lgNL2 {s} (h : sfL2Tree.mem s = false) (hl : lgTcL2Names.contains s = true) :
    False := lgFalse_of_eq (lg_not_mem_of_tree_false lgL2Tree_complete h) hl

private theorem lgPoolSpec_of_rtCore {f : Fn} (h : f ∈ lgTcRtPool_fns) : lgPoolSpec f := by
  have ha := lgPool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.1.1.1.1.1.1 f h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  exact ⟨fun hl _ => List.mem_filter.mpr ⟨lgTcRtPool_sub_rtCore h, hl⟩,
    fun h' => (lgFalse_of_eq hd.1.1 h').elim, fun h' _ => (lgNL2 hd.1.2 h').elim,
    fun heq => (hd.2 heq).elim⟩

private theorem lgPoolSpec_of_l1b {f : Fn} (h : f ∈ lkSfAccHookMod.fns) : lgPoolSpec f := by
  have ha := lgPool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.1.1.1.1.1.2 f h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  exact ⟨fun h' _ => (lgNLv hd.1.1 h').elim, fun _ => h,
    fun h' _ => (lgNL2 hd.1.2 h').elim, fun heq => (hd.2 heq).elim⟩

private theorem lgPoolSpec_of_engineOwn {f : Fn} (h : f ∈ lkTcEngineOwn_fns)
    (hneSet : f.name ≠ "lk_tc_set_err") : lgPoolSpec f := by
  have ha := lgPool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.1.1.1.1.2 f h
  have hns : (f.name == "lk_tc_set_err") = false := beq_false_of_ne hneSet
  simp only [hns, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  refine ⟨fun h' _ => (lgNLv hd.1.1 h').elim, fun h' => (lgFalse_of_eq hd.1.2 h').elim,
    fun _ hneUnf => ?_, fun heq => (hd.2 heq).elim⟩
  dsimp only [lkSfTcEngineSccMod, lkSfTcEngine_fns]; apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨h, by simp [bne, hns]⟩,
    by simp [beq_false_of_ne hneUnf]⟩

private theorem lgPoolSpec_of_lkEnv {f : Fn} (h : f ∈ Env.Environment.lkEnv_fns) :
    lgPoolSpec f := by
  have ha := lgPool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.1.2 f h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  refine ⟨fun hl hnb => ?_, fun h' => (lgFalse_of_eq hd.1.1.1 h').elim,
    fun h' _ => (lgNL2 hd.1.1.2 h').elim, fun heq => (hd.1.2 heq).elim⟩
  have hNotUp :
      (f.name != "lk_env_attach_upstream" && f.name != "lk_env_detach_upstream") = true := by
    have hg := hd.2; have hlt := List.all_eq_true.mp lgLiveTree_complete f.name
      (List.contains_iff_mem.mp hl); simp only [hlt, Bool.not_true, Bool.false_or] at hg; exact hg
  dsimp only [sfTcBadUpstreamNames] at hnb
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at hnb
  have hInLoc : f ∈ lkSfEnvLocalCore_fns := by
    dsimp only [lkSfEnvLocalCore_fns]; apply List.mem_append_right
    exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨h, hNotUp⟩,
      by simp [hnb.1, hnb.2.1, hnb.2.2.1, hnb.2.2.2.2.1]⟩
  exact List.mem_filter.mpr ⟨by dsimp only [lkSfRtCoreEnv_fns]; simp [hInLoc], hl⟩

private theorem lgPoolSpec_of_lkEnvRt {f : Fn} (h : f ∈ Env.Environment.lkEnvRt_fns)
    (h1 : (f.name == "lk_env_find_rt") = false) (h2 : (f.name == "lk_env_contains_rt") = false) :
    lgPoolSpec f := by
  have ha := lgPool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.2 f h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  refine ⟨fun hl _ => ?_, fun h' => (lgFalse_of_eq hd.1.1 h').elim,
    fun h' _ => (lgNL2 hd.1.2 h').elim, fun heq => (hd.2 heq).elim⟩
  have hInLoc : f ∈ lkSfEnvLocalRt_fns := List.mem_map.mpr ⟨f, h, by simp [h1, h2]⟩
  exact List.mem_filter.mpr ⟨by dsimp only [lkSfRtCoreEnv_fns]; simp [hInLoc], hl⟩

private theorem lgPoolSpec_of_disj {f : Fn} (hd : (!sfLiveTree.mem f.name &&
    !lgTcL1bNames.contains f.name && !sfL2Tree.mem f.name &&
    (f.name != "lk_sf_tc_unfold_definition")) = true) : lgPoolSpec f := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  exact ⟨fun h' _ => (lgNLv hd.1.1.1 h').elim, fun h' => (lgFalse_of_eq hd.1.1.2 h').elim,
    fun h' _ => (lgNL2 hd.1.2 h').elim, fun heq => (hd.2 heq).elim⟩

private theorem lgPoolSpec_of_upstream {f : Fn} (h : f ∈ Env.CertSegs.lkEnvUpstreamCert_fns) :
    lgPoolSpec f := by
  have ha := lgPool_disj_all_b; simp only [Bool.and_eq_true] at ha
  exact lgPoolSpec_of_disj (List.all_eq_true.mp ha.1.1.1.2 f h)

private theorem lgPoolSpec_of_dead {f : Fn} (h : lgTcDeadCompNames.contains f.name = true) :
    lgPoolSpec f := by
  have ha := lgPool_disj_all_b; simp only [Bool.and_eq_true] at ha
  exact lgPoolSpec_of_disj (List.all_eq_true.mp ha.1.1.2 f.name (List.mem_of_elem_eq_true h))

private theorem lgPoolSpec_sfEnvFindLocal : lgPoolSpec lk_sf_env_find_local :=
  ⟨fun hl _ => List.mem_filter.mpr
      ⟨by dsimp only [lkSfRtCoreEnv_fns, lkSfEnvLocalCore_fns]; simp, hl⟩,
   fun h => (lgFalse_of_eq (by t_kernel_rfl) h).elim,
   fun h _ => (lgFalse_of_eq (by t_kernel_rfl) h).elim, fun heq => by cases heq⟩

private theorem lgPoolSpec_sfEnvFindRtFn :
    lgPoolSpec { lk_sf_env_find_rt_local with name := "lk_env_find_rt" } :=
  ⟨fun hl _ => List.mem_filter.mpr ⟨by
      have hIn : { lk_sf_env_find_rt_local with name := "lk_env_find_rt" } ∈ lkSfEnvLocalRt_fns :=
        List.mem_map.mpr ⟨Env.Environment.lk_env_find_rt, List.mem_cons_self, rfl⟩
      dsimp only [lkSfRtCoreEnv_fns]; simp [hIn], hl⟩,
   fun h => (lgFalse_of_eq (by t_kernel_rfl) h).elim,
   fun h _ => (lgFalse_of_eq (by t_kernel_rfl) h).elim, fun heq => by cases heq⟩

private theorem lgPoolSpec_sfUnfoldAppSpine : lgPoolSpec lk_sf_tc_unfold_app_spine :=
  ⟨fun h _ => (lgNotLive_of_f (by t_kernel_rfl) h).elim,
   fun h => (lgFalse_of_eq (by t_kernel_rfl) h).elim,
   fun _ _ => List.mem_cons_self, fun heq => by cases heq⟩

private theorem lgPoolSpec_tcUnfoldDef : lgPoolSpec TypeChecker.State.lk_tc_unfold_definition :=
  ⟨fun h _ => (lgNotLive_of_f (by t_kernel_rfl) h).elim,
   fun h => (lgFalse_of_eq (by t_kernel_rfl) h).elim, fun _ hne => (hne rfl).elim,
   fun heq => by cases heq⟩

private theorem lgPoolSpec_tcSetErr : lgPoolSpec TypeChecker.State.lk_tc_set_err :=
  lgPoolSpec_of_l1b List.mem_cons_self

private theorem lgPoolSpec_sfTcUnfoldDef : lgPoolSpec lk_sf_tc_unfold_definition :=
  ⟨fun h _ => (lgNotLive_of_f (by t_kernel_rfl) h).elim,
   fun h => (lgFalse_of_eq (by t_kernel_rfl) h).elim,
   fun h _ => (lgFalse_of_eq (by t_kernel_rfl) h).elim, fun _ => rfl⟩

meta abbrev LgExprMap := Std.HashMap Lean.Expr Lean.Expr
meta abbrev LgPoolMaps := LgExprMap × LgExprMap × LgExprMap × LgExprMap × LgExprMap

meta partial def lgIndexMemTreeFn (e : Lean.Expr) (w : Lean.Expr → Lean.Expr → Lean.Expr)
    (acc : LgExprMap) : Lean.MetaM LgExprMap := do
  if let .letE _ _ v b _ := e then return ← lgIndexMemTreeFn (b.instantiate1 v) w acc
  if let some e' ← unwrapModFnsL1? e then return ← lgIndexMemTreeFn e' w acc
  if let some (l, r) := splitAppendL1? e then
    let acc ← lgIndexMemTreeFn l (fun x p => w x (Lean.mkApp4 (.const ``lgMem_appL []) x l r p)) acc
    return ← lgIndexMemTreeFn r (fun x p => w x (Lean.mkApp4 (.const ``lgMem_appR []) x l r p)) acc
  match e.getAppFnArgs with
  | (``List.nil, _) => return acc
  | (``List.cons, #[_, hd, tl]) =>
    let acc := if acc.contains hd then acc
      else acc.insert hd (w hd (Lean.mkApp2 (.const ``lgMem_consH []) hd tl))
    lgIndexMemTreeFn tl (fun x p => w x (Lean.mkApp4 (.const ``lgMem_consT []) hd x tl p)) acc
  | _ => match ← Lean.Meta.unfoldDefinition? e with
    | some e' => lgIndexMemTreeFn e' w acc | none => return acc

meta partial def lgBuildPoolSpecForList (e : Lean.Expr) (m : LgPoolMaps) :
    Lean.MetaM Lean.Expr := do
  let pFn := Lean.mkConst ``lgPoolSpec; let (rt, l1b, eng, env, envRt) := m
  if let .letE _ _ v b _ := e then return ← lgBuildPoolSpecForList (b.instantiate1 v) m
  if let some e' ← unwrapModFnsL1? e then return ← lgBuildPoolSpecForList e' m
  if let some (l, r) := splitAppendL1? e then
    return Lean.mkApp5 (.const ``lgForall_mem_append []) pFn l r
      (← lgBuildPoolSpecForList l m) (← lgBuildPoolSpecForList r m)
  match e.getAppFnArgs with
  | (``List.nil, _) => return Lean.mkApp (.const ``lgForall_mem_nil []) pFn
  | (``List.cons, #[_, hd, tl]) =>
    let rflB b := Lean.mkApp2 (.const ``Eq.refl [.succ .zero]) (.const ``Bool []) (.const b [])
    let k1 n := pure (Lean.mkConst n); let k2 n p := pure (Lean.mkApp2 (.const n []) hd p)
    let elem ←
      if hd.isConstOf ``SingleFile.UnivTcCicEnvWpCompiled.sfEnvFindRtFn then
        k1 ``lgPoolSpec_sfEnvFindRtFn
      else if hd.isConstOf ``lk_sf_env_find_local then k1 ``lgPoolSpec_sfEnvFindLocal
      else if hd.isConstOf ``lk_sf_tc_unfold_app_spine then k1 ``lgPoolSpec_sfUnfoldAppSpine
      else if hd.isConstOf ``TypeChecker.State.lk_tc_unfold_definition then
        k1 ``lgPoolSpec_tcUnfoldDef
      else if hd.isConstOf ``TypeChecker.State.lk_tc_set_err then k1 ``lgPoolSpec_tcSetErr
      else if hd.isConstOf ``lk_sf_tc_unfold_definition then k1 ``lgPoolSpec_sfTcUnfoldDef
      else if let some p := rt.get? hd then k2 ``lgPoolSpec_of_rtCore p
      else if let some p := env.get? hd then k2 ``lgPoolSpec_of_lkEnv p
      else if let some p := envRt.get? hd then
        pure (Lean.mkApp4 (.const ``lgPoolSpec_of_lkEnvRt []) hd p
          (rflB ``Bool.false) (rflB ``Bool.false))
      else if let some p := l1b.get? hd then k2 ``lgPoolSpec_of_l1b p
      else if let some p := eng.get? hd then
        let ne ← Lean.Meta.mkDecideProof (Lean.mkApp3 (.const ``Ne [.succ .zero])
          (.const ``String []) (Lean.mkApp (.const ``Fn.name []) hd) (Lean.toExpr "lk_tc_set_err"))
        pure (Lean.mkApp3 (.const ``lgPoolSpec_of_engineOwn []) hd p ne)
      else k2 ``lgPoolSpec_of_dead (rflB ``Bool.true)
    return Lean.mkApp5 (.const ``lgForall_mem_cons []) pFn hd tl elem
      (← lgBuildPoolSpecForList tl m)
  | (c, _) =>
    if c == ``Env.Environment.lkEnv_fns || c == ``Env.CertSegs.lkEnvTableFull_fns then
      return Lean.mkConst ``lgPoolSpec_of_lkEnv
    else if c == ``Env.CertSegs.lkEnvUpstreamCert_fns then
      return Lean.mkConst ``lgPoolSpec_of_upstream
    else match ← Lean.Meta.unfoldDefinition? e with
      | some e' => lgBuildPoolSpecForList e' m
      | none => throwError "lgBuildPoolSpecForList: cannot unfold {e}"

private theorem lgFullCompiledTcMod_sub_pool : ∀ f ∈ sfFullCompiledTcMod.fns, lgPoolSpec f :=
  by_elab do
    let ix e := lgIndexMemTreeFn e (fun _ p => p) {}
    let modFns c := Lean.mkApp (.const ``LeanQbe.T.Module.fns []) (.const c [])
    let ms : LgPoolMaps := (← ix (.const ``lgTcRtPool_fns []), ← ix (modFns ``lkSfAccHookMod),
      ← ix (.const ``lkTcEngineOwn_fns []), ← ix (.const ``Env.Environment.lkEnv_fns []),
      ← ix (.const ``Env.Environment.lkEnvRt_fns []))
    lgBuildPoolSpecForList (modFns ``sfFullCompiledTcMod) ms

private theorem lg_filter_split_at {fs : List Fn} {sb : Sym → Bool}
    {i : Nat} (hi : i < fs.length) (hsi : sb fs[i].name = true) :
    ∃ post, fs.filter (fun g => sb g.name) =
      ((fs.take i).filter fun g => sb g.name) ++ fs[i] :: post := by
  have hsp : fs = fs.take i ++ fs[i] :: fs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  refine ⟨(fs.drop (i + 1)).filter fun g => sb g.name, ?_⟩
  have h2 := congrArg (List.filter fun g => sb g.name) hsp
  rw [List.filter_append, List.filter_cons, ite_eq_left hsi] at h2; exact h2

private theorem lg_cleanL1bNames_sub_b :
    (sfTcCleanL1bNames.all fun n => lgTcL1bNames.contains n) = true := by t_kernel_rfl

private theorem lg_not_mem_of_cf {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (h : xs.contains x = false) : x ∉ xs := fun hm => by
  have ht := List.contains_iff_mem.mpr hm; rw [h] at ht; cases ht

private theorem lg_allFns_of_forall {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | _ :: _, h =>
    ⟨h _ List.mem_cons_self, lg_allFns_of_forall fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

mutual
private theorem lg_wpRoInd_callsOk_noExit_aux {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ : CodeSpecEnv}
    {allowed : List SigEntry} {rs : List Ty}
    (hΓ : ∀ g a b, (g, a, b) ∈ allowed →
      ∀ xs m P E, Γ₁ g a b xs m P E → Γ₂ g a b xs m P (fun _ _ _ _ => False))
    (hΨ : ∀ p a b xs m P E, Ψ p a b xs m P E → Ψ p a b xs m P (fun _ _ _ _ => False)) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {e₁ : Expr Val Cont rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs},
      Wf G D e₁ e₂ → e₂.callsOk allowed [] →
      ∀ {Q : Post rs} {E : XPost} (m : Mem 64),
        wpRoInd ro Γ₁ Ψ Q E e₁ m → wpRoInd ro Γ₂ Ψ Q (fun _ _ _ _ => False) e₁ m := by
  intro G D e₁ e₂ hwf hc
  cases hwf with
  | let_ _ hk =>
    intro Q E m h
    exact Op.wp_mono (fun r => lg_wpRoInd_callsOk_noExit_aux hΓ hΨ (hk r (Tup.units _)) hc m) h
  | roAddr _ hk =>
    intro Q E m ⟨p, hp, h⟩
    exact ⟨p, hp, lg_wpRoInd_callsOk_noExit_aux hΓ hΨ (hk p ()) hc m h⟩
  | fnAddr _ hk =>
    intro Q E m ⟨p, hp, h⟩
    exact ⟨p, hp, lg_wpRoInd_callsOk_noExit_aux hΓ hΨ (hk p ()) hc m h⟩
  | load _ _ hk =>
    intro Q E m ⟨v, hv, h⟩
    exact ⟨v, hv, lg_wpRoInd_callsOk_noExit_aux hΓ hΨ (hk v ()) hc m h⟩
  | store _ _ hk =>
    intro Q E m ⟨hok, h⟩
    exact ⟨hok, lg_wpRoInd_callsOk_noExit_aux hΓ hΨ hk hc _ h⟩
  | call f _ hk =>
    intro Q E m ⟨P, Ex, hG, hP, _⟩
    exact ⟨P, fun _ _ _ _ => False, hΓ f _ _ hc.1 _ m P Ex hG,
      fun r m' hr => lg_wpRoInd_callsOk_noExit_aux hΓ hΨ (hk r (Tup.units _)) hc.2 m' (hP r m' hr),
      fun _ _ _ _ hf => False.elim hf⟩
  | callTable tbl _ _ hk =>
    intro Q E m ⟨f, hget, P, Ex, hG, hP, _⟩
    exact ⟨f, hget, P, fun _ _ _ _ => False,
      hΓ f _ _ (hc.1 f (List.mem_of_getElem? hget)) _ m P Ex hG,
      fun r m' hr => lg_wpRoInd_callsOk_noExit_aux hΓ hΨ (hk r (Tup.units _)) hc.2 m' (hP r m' hr),
      fun _ _ _ _ hf => False.elim hf⟩
  | callInd _ _ hk =>
    intro Q E m ⟨P, Ex, hP0, hK, _⟩
    exact ⟨P, fun _ _ _ _ => False, hΨ _ _ _ _ m P Ex hP0,
      fun r m' hr => lg_wpRoInd_callsOk_noExit_aux hΓ hΨ (hk r (Tup.units _)) hc m' (hK r m' hr),
      fun _ _ _ _ hf => False.elim hf⟩
  | @stackalloc _ _ _ _ _ _ _ k₁ _ hbody hk =>
    intro Q E m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
    have hdone0 : ∀ res m_out,
        (∃ m', (Eq m' ⋆ region p _) m_out ∧ wpRoInd ro Γ₁ Ψ Q E (k₁ res) m') → done res m_out :=
      fun res m_out ⟨m', hm', hkr⟩ =>
        hdone res m_out ⟨m', hm',
          lg_wpRoInd_callsOk_noExit_aux hΓ hΨ (hk res (Tup.units _)) hc.2 m' hkr⟩
    have hsub := lg_wpRoInd_callsOk_noExit_aux hΓ hΨ (hbody p () done ()) hc.1 m_all
      (h p bs hal hlen hdisj m_all hm done hdone0)
    exact wpRoInd_mono (fun _ _ hr => hr) (fun _ _ _ _ hf => False.elim hf) _ m_all hsub
  | jnz _ ht he =>
    intro Q E m ⟨h1, h2⟩
    exact ⟨fun c => lg_wpRoInd_callsOk_noExit_aux hΓ hΨ ht hc.1 m (h1 c),
      fun c => lg_wpRoInd_callsOk_noExit_aux hΓ hΨ he hc.2 m (h2 c)⟩
  | jump _ _ | ret _ | hlt => intro _ _ _ h; exact h
  | exit _ _ => cases hc
  | group hbs hk =>
    intro Q E m h Js hcl
    exact lg_wpRoInd_callsOk_noExit_aux hΓ hΨ (hk Js (Tup.units _)) hc.2 m
      (h Js (lg_closedRoInd_callsOk_noExit_aux hΓ hΨ (hbs Js (Tup.units _)) hc.1 hcl))

private theorem lg_closedRoInd_callsOk_noExit_aux {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ : CodeSpecEnv}
    {allowed : List SigEntry} {rs : List Ty}
    (hΓ : ∀ g a b, (g, a, b) ∈ allowed →
      ∀ xs m P E, Γ₁ g a b xs m P E → Γ₂ g a b xs m P (fun _ _ _ _ => False))
    (hΨ : ∀ p a b xs m P E, Ψ p a b xs m P E → Ψ p a b xs m P (fun _ _ _ _ => False)) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {sig : List (List Ty)}
      {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      WfB G D bs₁ bs₂ → bs₂.callsOk allowed [] →
      ∀ {Q : Post rs} {E : XPost} {Js : Tup Cont sig},
        ClosedRoInd ro Γ₂ Ψ Q (fun _ _ _ _ => False) bs₁ Js →
        ClosedRoInd ro Γ₁ Ψ Q E bs₁ Js := by
  intro G D sig bs₁ bs₂ hwfb hcb Q E Js hcl
  cases hwfb with
  | nil => trivial
  | cons hb hbs =>
    exact ⟨fun xs m hwp =>
        hcl.1 xs m (lg_wpRoInd_callsOk_noExit_aux hΓ hΨ (hb xs (Tup.units _)) hcb.1 m hwp),
      lg_closedRoInd_callsOk_noExit_aux hΓ hΨ hbs hcb.2 hcl.2⟩
end

private theorem lg_func_wpRoInd_callsOk_noExit_conseq {ro : RoState} {Γ₁ Γ₂ : Env}
    {Ψ : CodeSpecEnv} {allowed : List SigEntry} {fn : Fn} (hwf : fn.Wf)
    (hc : fn.callsOk allowed [])
    (hΓ : ∀ g a b, (g, a, b) ∈ allowed →
      ∀ xs m P E, Γ₁ g a b xs m P E → Γ₂ g a b xs m P (fun _ _ _ _ => False))
    (hΨ : ∀ p a b xs m P E, Ψ p a b xs m P E → Ψ p a b xs m P (fun _ _ _ _ => False))
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {E : XPost}
    (hwp : Func.wpRoInd ro Γ₁ Ψ fn.body xs m Q E) :
    Func.wpRoInd ro Γ₂ Ψ fn.body xs m Q (fun _ _ _ _ => False) :=
  lg_wpRoInd_callsOk_noExit_aux hΓ hΨ
    (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as)) hc m hwp

private theorem lg_func_wp_botX_xFree {Γ : Env} {fn : Fn} (hwf : fn.Wf)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (h : Func.wp Γ fn.body xs m Q (fun _ _ _ _ => False)) :
    Func.wp (fun g a b y m0 P _ => Γ g a b y m0 P (fun _ _ _ _ => False))
      fn.body xs m Q (fun _ _ _ _ => False) :=
  (wp_iff_wpRoInd_empty _ m).mpr (func_wpRoInd_botX_env_xFree hwf ((wp_iff_wpRoInd_empty _ m).mp h))

private theorem lg_fnSig_env {Γ₁ Γ₂ : Env} {fs : List Fn} {g a b}
    (hm : (g, a, b) ∈ fs.map Fn.sig)
    (h : ∀ f ∈ fs, ∀ xs m Q X,
      Γ₁ f.name f.as f.rs xs m Q (fun _ _ _ _ => False) → Γ₂ f.name f.as f.rs xs m Q X)
    {xs m Q X} (h1 : Γ₁ g a b xs m Q (fun _ _ _ _ => False)) : Γ₂ g a b xs m Q X := by
  obtain ⟨fg, hfgM, hfgS⟩ := List.mem_map.mp hm
  have h1' : fg.name = g := congrArg Prod.fst hfgS
  have h2 : fg.as = a := congrArg (fun t => t.2.1) hfgS
  have h3 : fg.rs = b := congrArg (fun t => t.2.2) hfgS
  subst h1' h2 h3; exact h fg hfgM xs m Q X h1

private theorem lg_reachL1_wp_sound (ro : RoState) {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) {f : Fn} (hf : f ∈ sfTcReachL1Fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfMpzBoundLeCompiledEnv Ψ f.name f.as f.rs xs m Q X) :
    Func.wpRoInd ro (sfMpzBoundLeCompiledEnv Ψ) Ψ f.body xs m Q X := by
  obtain ⟨g, hg, hgnm, _, _, hwp⟩ := sfMpzBoundLeCompiledEnv_sound ro Ψ hΨM _ _ _ xs m Q X h
  have hlive : lkSfRtLiveNames.contains f.name = true := by
    rw [← sfIsLiveName_eq]; exact List.all_eq_true.mp sfL1L2_checks_all.2.1 f hf
  have hnobad : sfTcBadUpstreamNames.contains f.name = false := by
    simpa using List.all_eq_true.mp sfL1L2_checks_all.2.2.1 f hf
  have hgf := lgEq_of_mem_nodup lkSfRtLiveMod_fns_nodup
    ((lgFullCompiledTcMod_sub_pool g hg).1 (hgnm ▸ hlive) (hgnm ▸ hnobad))
    (sfL1L2_checks_all.2.2.2.2.1.subset hf) hgnm
  subst hgf; exact hwp

private theorem lg_cleanL1b_wp_sound (ro : RoState) {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {f : Fn} (hf : f ∈ lkSfAccHookMod.fns) (hc : sfTcCleanL1bName f.name = true)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfMpzBoundLeCompiledEnv Ψ f.name f.as f.rs xs m Q X) :
    Func.wpRoInd ro (sfMpzBoundLeCompiledEnv Ψ) Ψ f.body xs m Q X := by
  obtain ⟨g, hg, hgnm, _, _, hwp⟩ := sfMpzBoundLeCompiledEnv_sound ro Ψ hΨM _ _ _ xs m Q X h
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hok := List.all_eq_true.mp lg_cleanL1bNames_sub_b f.name (List.mem_of_elem_eq_true hc)
  have hgf := lgEq_of_mem_nodup (listNodup_nodup hD.1.1.1.1.1.2)
    ((lgFullCompiledTcMod_sub_pool g hg).2.1 (hgnm ▸ hok)) hf hgnm
  subst hgf; exact hwp

private theorem lg_cleanL2_wp_sound (ro : RoState) {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {f : Fn} (hf : f ∈ lkSfTcEngineSccMod.fns) (hc : sfTcCleanL2Name f.name = true)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfMpzBoundLeCompiledEnv Ψ f.name f.as f.rs xs m Q X) :
    Func.wpRoInd ro (sfMpzBoundLeCompiledEnv Ψ) Ψ f.body xs m Q X := by
  obtain ⟨g, hg, hgnm, _, _, hwp⟩ := sfMpzBoundLeCompiledEnv_sound ro Ψ hΨM _ _ _ xs m Q X h
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  have hneU : f.name ≠ "lk_tc_unfold_definition" := fun heq => by
    have h0 : sfTcCleanL2D1Names.contains "lk_tc_unfold_definition" = false := by t_kernel_rfl
    simp only [sfTcCleanL2Name, sfTcL2Depth, heq, h0] at hc; cases hc
  have hIn2 : lgTcL2Names.contains f.name = true := List.all_eq_true.mp (by t_kernel_rfl :
    (lkSfTcEngineSccMod.fns.all fun x => lgTcL2Names.contains x.name) = true) f hf
  have hgf := lgEq_of_mem_nodup (listNodup_nodup hS.2)
    ((lgFullCompiledTcMod_sub_pool g hg).2.2.1 (hgnm ▸ hIn2) (hgnm ▸ hneU)) hf hgnm
  subst hgf; exact hwp

private theorem lg_cleanGuard_of_mem_l2All {g : Sym} {a b : List Ty}
    (hmem : (g, a, b) ∈ sfTcCleanL2Sigs ++ sfTcCleanL2ExtSigs) :
    sfTcReachL1Name g = true ∨ sfTcCleanL1bName g = true ∨ sfTcCleanL2Name g = true := by
  rcases List.mem_append.mp hmem with h2 | he
  · obtain ⟨fg, hfg, hsig⟩ := List.mem_map.mp h2
    have hnm : fg.name = g := congrArg Prod.fst hsig
    exact Or.inr (Or.inr (hnm ▸ (List.mem_filter.mp hfg).2))
  · obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp he
    have hnm : ex.name = g := congrArg Prod.fst hsig
    have hor := Bool.or_eq_true_iff.mp (List.mem_filter.mp hex).2
    exact hor.elim (fun h1 => Or.inl (hnm ▸ h1)) (fun h1b => Or.inr (Or.inl (hnm ▸ h1b)))

attribute [local irreducible] sfCanonΓL1

private theorem lg_sfCanonΓL1_le_Γ1b (ro : RoState) (Ψ1b : CodeSpecEnv) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hNotLive : ∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
    intro nm hnm hlive
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlive
    have h1 := List.all_eq_true.mp hD.1.1.1.2 f.name hnm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have h2 := List.all_eq_true.mp lgLiveTree_complete f.name
      (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
    rw [h1.1] at h2; cases h2
  exact foldFnEnv_le hx1 hdom1 (listNodup_nodup hD.1.1.1.1.1.2) hNotLive

public section

/-- **Direct Layer-1 `sfMpzBoundLeCompiledEnv Ψ` → `sfCanonΓL1 lkSfRtLiveMod ro` Lift (`0` hyps):**
every function in `sfTcReachL1Fns` embeds directly from `sfMpzBoundLeCompiledEnv Ψ` into real
compiled `sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 (ro : RoState) {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) {f : Fn} (hf : f ∈ sfTcReachL1Fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X1 X : XPost}
    (h : sfMpzBoundLeCompiledEnv Ψ f.name f.as f.rs xs m Q X1) :
    sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m Q X := by
  have hwfAll : AllFns Fn.Wf sfTcReachL1Mod.fns :=
    lg_allFns_of_forall fun g hg => lkSfRtCoreEnv_fns_wf g (sfTcReachL1Fns_sublist_rtCore.subset hg)
  have hndReach := (sfL1L2_checks_all.2.2.2.2.1.map Fn.name).nodup lkSfRtLiveMod_fns_nodup
  have hModOk : ModuleOk (sfMpzBoundLeCompiledEnv Ψ) sfTcReachL1Mod :=
    { nodup := by change (sfTcReachL1Fns.map Fn.name ++ ([] : List Extern).map Extern.name).Nodup
                  rw [List.map_nil, List.append_nil]; exact hndReach
      fnsOk := fun pre g post hsp => by
        have htr := module_callsOk_of_checkAcyclicTrie sfL1L2_checks_all.1 hwfAll pre g post hsp
        have hgMem : g ∈ sfTcReachL1Fns := by
          change g ∈ sfTcReachL1Mod.fns; rw [hsp]; exact List.mem_append_right _ List.mem_cons_self
        have hNoInd := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.1 g hgMem
        exact ⟨htr.1, by simpa [sfTcReachL1Mod] using htr.2, fun y m0 P E hG =>
          (wp_iff_wpRoInd_empty _ m0).mpr (func_wpRoInd_callsOk_conseq
            (Ψ₂ := fun _ _ _ _ _ _ _ => False) htr.1 htr.2 (fun _ _ _ _ _ _ _ _ hg0 => hg0)
            (fun hnf => by rw [hNoInd] at hnf; cases hnf)
            (lg_reachL1_wp_sound RoState.empty hΨM hgMem hG))⟩ }
  have hnd := lkSfRtLiveMod_fns_nodup; have hSub := sfL1L2_checks_all.2.2.2.2.1
  unfold sfCanonΓL1; generalize lkSfRtLiveMod.fns = fnsL at hnd hSub ⊢
  exact foldFnEnv_embeds_moduleOk_sublist (Ψ := sfBotCodeSpec)
    (fun _ _ _ _ _ _ _ _ hx => hx.elim) hnd hSub hModOk rfl rfl f hf xs m Q _ X h

/-- **Direct Layer-1b `sfMpzBoundLeCompiledEnv Ψ` → `Γ1b` Lift (`0` `hΓ1b`!):**
every clean Layer-1b accel hook function in `lkSfAccHookMod.fns` embeds directly from
`sfMpzBoundLeCompiledEnv Ψ` into `foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro)
lkSfAccHookMod.fns` whenever `CodeSpecLe Ψ Ψ1b`! -/
theorem sfMpzBoundLeCompiledEnv_cleanL1b_le_Γ1b (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {f : Fn} (hf : f ∈ lkSfAccHookMod.fns) (hc : sfTcCleanL1bName f.name = true)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X1 X : XPost}
    (h : sfMpzBoundLeCompiledEnv Ψ f.name f.as f.rs xs m Q X1) :
    foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      f.name f.as f.rs xs m Q X := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  let Γsrc : Env := fun g a b x m0 P _ => ∃ E, sfMpzBoundLeCompiledEnv Ψ g a b x m0 P E
  refine env_le_foldFnEnv_of_topo (ro := ro) (Ψ := Ψ) (Ψ' := Ψ1b)
    (Γ_src := Γsrc) (Γ_base := sfCanonΓL1 lkSfRtLiveMod ro)
    (extAllowed := sfCleanL1bMod.externs.map Extern.sig) (sb := sfTcCleanL1bName)
    (by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _)
    (listNodup_nodup hD.1.1.1.1.1.2) lkSfAccHook_fns_wf
    (fun g _ _ hmem => by
      obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp hmem
      have hnm : ex.name = g := congrArg Prod.fst hsig; subst hnm
      have hok := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.1 ex hex
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      exact lg_not_mem_of_cf hok.2)
    (fun _ _ _ hmem x m0 P ⟨E, hsrc⟩ => by
      obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp hmem
      have hok := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.1 ex hex
      simp only [Bool.and_eq_true] at hok
      exact lg_fnSig_env (Γ₁ := Γsrc) (hsig ▸ List.mem_of_elem_eq_true hok.1)
        (fun _ hf' _ _ _ _ ⟨_, h'⟩ => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro hΨM hf' h')
        ⟨E, hsrc⟩)
    (fun g hg hgc x m0 P ⟨E, hsrc⟩ => by
      have hwp0 := lg_cleanL1b_wp_sound ro hΨM hg hgc hsrc
      have hwfAll : AllFns Fn.Wf sfCleanL1bMod.fns :=
        lg_allFns_of_forall fun g' hg' => lkSfAccHook_fns_wf g' (List.mem_filter.mp hg').1
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hg
      obtain ⟨post, hsp⟩ := lg_filter_split_at hidx hgc
      have hC := (module_callsOk_of_checkAcyclicTrie sfL1L2_checks_all.2.2.2.2.2.1 hwfAll _ _
        post hsp).2
      exact lg_func_wpRoInd_callsOk_noExit_conseq (lkSfAccHook_fns_wf _ hg) hC
        (fun _ _ _ _ _ _ _ E' h' => ⟨E', h'⟩)
        (fun p a b x0 m1 P1 E' hp => hΨM p a b x0 m1 P1 P1 E' _ hp (fun _ _ hq => hq)) hwp0) ?_
    f hf hc xs m Q X ⟨X1, h⟩
  intro i hi hci; obtain ⟨post, hsp⟩ := lg_filter_split_at hi hci
  have hwfAll : AllFns Fn.Wf sfCleanL1bMod.fns :=
    lg_allFns_of_forall fun g hg => lkSfAccHook_fns_wf g (List.mem_filter.mp hg).1
  have hCalls := (module_callsOk_of_checkAcyclicTrie sfL1L2_checks_all.2.2.2.2.2.1 hwfAll _ _ post
    hsp).2
  exact ⟨by simpa [sfCleanL1bMod] using hCalls, fun _ p a b x m0 P E hp => hΨLe p a b x m0 P E hp⟩

end

private theorem lg_guardExt_to_Γ1b (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {g a b} (hmem : (g, a, b) ∈ lkSfTcEngineSccMod.externs.map Extern.sig)
    (hGuard : sfTcReachL1Name g = true ∨ sfTcCleanL1bName g = true ∨ sfTcCleanL2Name g = true)
    {xs m Q X1 X} (hComp : sfMpzBoundLeCompiledEnv Ψ g a b xs m Q X1) :
    foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns g a b xs m Q X := by
  have hExtB := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.1 (g, a, b) hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hExtB
  let Γex : Env := fun g' a' b' x m0 P _ => ∃ E, sfMpzBoundLeCompiledEnv Ψ g' a' b' x m0 P E
  rcases hGuard with h1 | h1b | h2
  · have ht := hExtB.1.1; simp only [h1, ↓reduceIte] at ht
    exact lg_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m Q X (lg_fnSig_env (Γ₁ := Γex)
      (List.mem_of_elem_eq_true ht)
      (fun _ hf' _ _ _ _ ⟨_, h'⟩ => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro hΨM hf' h')
      ⟨X1, hComp⟩)
  · have ht := hExtB.1.2; simp only [h1b, ↓reduceIte] at ht
    exact lg_fnSig_env (Γ₁ := Γex) (List.mem_of_elem_eq_true ht) (fun _ hf' _ _ _ _ ⟨_, h'⟩ =>
      let ⟨hm', hc'⟩ := List.mem_filter.mp hf'
      sfMpzBoundLeCompiledEnv_cleanL1b_le_Γ1b ro hΨM hΨLe hm' hc' h') ⟨X1, hComp⟩
  · rw [hExtB.2] at h2; cases h2

/-- Direct depth-`d` (`1 ≤ d ≤ 4`) Layer-2 lifting from `sfMpzBoundLeCompiledEnv Ψ` into
`semAt Γ1b (minFloor + d * stepCost)` with ZERO `hΓ1b`! -/
public theorem sfMpzBoundLeCompiledEnv_l2Depth_le_semAt_Γ1b
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {D : Nat} (hD4 : D ≤ 4) (hBD : minFloor + D * stepCost ≤ maxB)
    {f : Fn} (hf : f ∈ lkSfTcEngineSccMod.fns)
    (h1 : 1 ≤ sfTcL2Depth f.name) (hd : sfTcL2Depth f.name ≤ D)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X1 X : XPost}
    (h : sfMpzBoundLeCompiledEnv Ψ f.name f.as f.rs xs m Q X1) :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
      (minFloor + D * stepCost) f.name f.as f.rs xs m Q X := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γsrc : Env := fun g a b x m0 P _ =>
    (sfTcReachL1Name g = true ∨ sfTcCleanL1bName g = true ∨ sfTcCleanL2Name g = true) ∧
    ∃ E, sfMpzBoundLeCompiledEnv Ψ g a b x m0 P E
  have hc : sfTcCleanL2Name f.name = true := by
    dsimp only [sfTcCleanL2Name]; simp [h1, Nat.le_trans hd hD4]
  refine env_le_semAt_of_l2Depth api (Γ₀ := Γ1b) (Γ_src := Γsrc) (Ψ := sfBotCodeSpec)
    (depth := sfTcL2Depth) (D := D) hBD ?_ ?_ ?_ ?_ D (Nat.le_refl D) f hf h1 hd xs m Q X
    ⟨Or.inr (Or.inr hc), X1, h⟩
  · intro g _ _ hmem; obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp hmem
    have hnm : ex.name = g := congrArg Prod.fst hsig; subst hnm
    exact lg_not_mem_of_cf
      (by simpa using List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.1 ex hex)
  · intro _ _ _ hmem _ _ _ _ ⟨hG, _, hC⟩
    exact lg_guardExt_to_Γ1b ro hΨM hΨLe hmem hG hC
  · intro g hg h1g hDg x m0 P _ ⟨_, _, hComp⟩
    have hcg : sfTcCleanL2Name g.name = true := by
      dsimp only [sfTcCleanL2Name]; simp [h1g, Nat.le_trans hDg hD4]
    have hSt := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.2.1 g hg
    simp only [hcg, ↓reduceIte, Bool.and_eq_true] at hSt
    have hCC := Fn.callsOk_of_checkCallsOk hSt.2
    have hwpE := (wp_iff_wpRoInd_empty _ m0).mpr (lg_func_wpRoInd_callsOk_noExit_conseq
      (Γ₂ := Γsrc) (Ψ := fun _ _ _ _ _ _ _ => False) (lkSfTcEngine_fns_wf g hg) hCC
      (fun _ _ _ hm _ _ _ E' hg0 => ⟨lg_cleanGuard_of_mem_l2All hm, E', hg0⟩)
      (fun _ _ _ _ _ _ _ hf => False.elim hf)
      (func_wpRoInd_callsOk_conseq (Ψ₂ := fun _ _ _ _ _ _ _ => False) (lkSfTcEngine_fns_wf g hg) hCC
        (fun _ _ _ _ _ _ _ _ hg0 => hg0) (fun hnf => by rw [hSt.1.1] at hnf; cases hnf)
        (lg_cleanL2_wp_sound RoState.empty hΨM hg hcg hComp)))
    exact (wp_iff_wpRoInd_empty _ m0).mp
      (wp_mono (fun _ _ hq => hq) (fun _ _ _ _ hf => False.elim hf) _ m0 hwpE)
  · intro g hg h1g hDg
    have hcg : sfTcCleanL2Name g.name = true := by
      dsimp only [sfTcCleanL2Name]; simp [h1g, Nat.le_trans hDg hD4]
    have hSt := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.2.1 g hg
    simp only [hcg, ↓reduceIte, Bool.and_eq_true] at hSt
    exact ⟨lkSfTcEngine_fns_wf g hg, hSt.1.1, Fn.callsOk_of_checkCallsOk hSt.1.2⟩

/-- Lift ALL `113` clean externs of `lkTcFullRecMod.externs` (`ex.name ≠ "lk_tc_unfold_definition"`
and `ex.name ≠ "lk_env_is_quot_init"`) directly into `semAt Γ1b k` for `minFloor + 3 * stepCost ≤
k ≤ maxB` (`0` `hΓ1b`!). -/
public theorem sfMpzBoundLe_lift_clean_externs_Γ1b
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {k : Nat} (hk : minFloor + 3 * stepCost ≤ k) (hmb : k ≤ maxB) :
    ∀ ex ∈ lkTcFullRecMod.externs,
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ xs m Q X1 X, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m Q X1 →
        semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
          ex.name ex.as ex.rs xs m Q X := by
  have hDep3 : (lkTcFullRecMod.externs.all fun ex =>
      ex.name == "lk_env_is_quot_init" || ex.name == "lk_tc_unfold_definition" ||
      !sfTcCleanL2Name ex.name || decide (sfTcL2Depth ex.name ≤ 3)) = true := by t_kernel_rfl
  let Γex : Env := fun g' a' b' x m0 P _ => ∃ E, sfMpzBoundLeCompiledEnv Ψ g' a' b' x m0 P E
  intro ⟨nm, as, rs⟩ hex hneU hneQ xs m Q X1 X h
  have hC := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨nm, as, rs⟩ hex
  simp only [beq_false_of_ne hneQ, beq_false_of_ne hneU, Bool.false_or, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true'] at hC
  rcases hC with ((⟨⟨h1S, hExt⟩, hNotL2⟩ | ⟨⟨h1bS, hExt⟩, hNotL2⟩) | h2S)
  · exact api.hext _ k nm as rs (List.mem_of_elem_eq_true hExt) (lg_not_mem_of_cf hNotL2) xs m Q X
      (lg_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m Q X (lg_fnSig_env (Γ₁ := Γex)
        (List.mem_of_elem_eq_true h1S)
        (fun _ hf' _ _ _ _ ⟨_, h'⟩ => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro hΨM hf' h')
        ⟨X1, h⟩))
  · exact api.hext _ k nm as rs (List.mem_of_elem_eq_true hExt) (lg_not_mem_of_cf hNotL2) xs m Q X
      (lg_fnSig_env (Γ₁ := Γex) (List.mem_of_elem_eq_true h1bS) (fun _ hf' _ _ _ _ ⟨_, h'⟩ =>
        let ⟨hm', hc'⟩ := List.mem_filter.mp hf'
        sfMpzBoundLeCompiledEnv_cleanL1b_le_Γ1b ro hΨM hΨLe hm' hc' h') ⟨X1, h⟩)
  · have hD3 := List.all_eq_true.mp hDep3 ⟨nm, as, rs⟩ hex
    simp only [beq_false_of_ne hneQ, beq_false_of_ne hneU, Bool.false_or, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hD3
    obtain ⟨fn, hfnF, hfnS⟩ := List.mem_map.mp (List.mem_of_elem_eq_true h2S)
    have h1' : fn.name = nm := congrArg Prod.fst hfnS
    have h2' : fn.as = as := congrArg (fun t => t.2.1) hfnS
    have h3' : fn.rs = rs := congrArg (fun t => t.2.2) hfnS
    subst h1' h2' h3'
    obtain ⟨hm', hc'⟩ := List.mem_filter.mp hfnF
    have h1 : 1 ≤ sfTcL2Depth fn.name := by
      dsimp only [sfTcCleanL2Name] at hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'; exact hc'.1
    have h3 : sfTcL2Depth fn.name ≤ 3 := hD3.resolve_left (by simp [hc'])
    exact api.hbmono _ (minFloor + 3 * stepCost) k hk _ _ _ xs m Q X
      (sfMpzBoundLeCompiledEnv_l2Depth_le_semAt_Γ1b api ro hΨM hΨLe (D := 3) (by omega)
        (by omega) hm' h1 h3 h)

/-! ## 2. Depth-4/5 Unfold, Local `is_quot_init`, & All-7 / All-4 `Γ1b` Capstones (`0` `hΓ1b`!) -/

private theorem lg_envOfTable_false {tbl : List SpecEntry} {f : Sym} {as bs : List Ty}
    {xs m Q X} (hno : (tbl.any fun e => e.name == f) = false)
    (h : Env.ofTable tbl f as bs xs m Q X) : False := by
  induction tbl with
  | nil => exact h
  | cons e es ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    rcases h with ⟨hEq, _⟩ | ⟨_, hRest⟩
    · exact hno.1 hEq.1
    · exact ih hno.2 hRest

private theorem lg_envOfTable_only_at {tbl : List SpecEntry} (idx : Nat) {e : SpecEntry}
    {f : Sym} {as bs : List Ty} {xs m Q X}
    (hget : tbl[idx]? = some e)
    (hpre : ((tbl.take idx).any fun e' => e'.name == f) = false)
    (hsuf : ((tbl.drop (idx + 1)).any fun e' => e'.name == f) = false)
    (h : Env.ofTable tbl f as bs xs m Q X) :
    ∃ hEq : e.name = f ∧ e.as = as ∧ e.rs = bs, e.cast hEq.2.1 hEq.2.2 xs m Q X := by
  induction idx generalizing tbl with
  | zero =>
    cases tbl with
    | nil => cases hget
    | cons a rest =>
      have ha : a = e := Option.some.inj hget; subst ha
      rcases h with hHit | ⟨_, hTail⟩
      · exact hHit
      · exact False.elim (lg_envOfTable_false hsuf hTail)
  | succ n ih =>
    cases tbl with
    | nil => cases hget
    | cons a rest =>
      simp only [List.take_succ_cons, List.any_cons, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne] at hpre
      rcases h with ⟨hEq, _⟩ | ⟨_, hRest⟩
      · exact False.elim (hpre.1 hEq.1)
      · exact ih hget hpre.2 hsuf hRest

private theorem lg_envOfTable_intro_idx {tbl : List SpecEntry} (idx : Nat) {e : SpecEntry}
    (hget : tbl[idx]? = some e)
    (hpre : ((tbl.take idx).any fun e' => e'.name == e.name) = false)
    {xs m Q X} (h : e.eff xs m Q X) :
    Env.ofTable tbl e.name e.as e.rs xs m Q X := by
  induction idx generalizing tbl with
  | zero =>
    cases tbl with
    | nil => cases hget
    | cons a rest =>
      have ha : a = e := Option.some.inj hget; subst ha
      exact Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩
  | succ n ih =>
    cases tbl with
    | nil => cases hget
    | cons a rest =>
      simp only [List.take_succ_cons, List.any_cons, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne] at hpre
      exact Or.inr ⟨fun hEq => hpre.1 hEq.1, ih hget hpre.2⟩

private theorem lg_no_unfold_univ :
    (SingleFile.UnivTcCicRuntimeWp.lkUnivRtCoreSpecsTable.any
      fun e => e.name == "lk_tc_unfold_definition") = false := by t_kernel_rfl
private theorem lg_no_unfold_rt :
    (Runtime.Cert.lkRuntimeCertSpecs.any
      fun e => e.name == "lk_tc_unfold_definition") = false := by t_kernel_rfl
private theorem lg_no_unfold_tcSt :
    (TypeChecker.EngineWpState2.lkTcStateFullCertSpecs.any
      fun e => e.name == "lk_tc_unfold_definition") = false := by t_kernel_rfl

private theorem lg_unfoldDef_elim {Ψ : CodeSpecEnv} {tc e : BitVec 64} {m : Mem 64}
    {Q : Post [i64]}
    (h : sfMpzBoundLeCompiledEnv Ψ "lk_tc_unfold_definition" [i64, i64] [i64]
      (tc, e, ()) m Q (fun _ _ _ _ => False)) :
    ∃ (SUnfoldCore : Spec [i64, i64] [i64]),
      (sfMpzBoundLeCompiledEnv Ψ).Has "lk_tc_unfold_definition_core" SUnfoldCore ∧
      lkTcUnfoldDefinitionLiveSpec SUnfoldCore lkDecExtCoreSpec
        (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hNoBase : ∀ {xs m0 Q0 X0}, sfLowerBaseEnv "lk_tc_unfold_definition" [i64, i64] [i64]
      xs m0 Q0 X0 → False := by
    intro xs m0 Q0 X0 hb
    rcases hb with (h1 | h2) | h3
    · exact lg_envOfTable_false lg_no_unfold_univ h1
    · exact lg_envOfTable_false lg_no_unfold_rt h2
    · exact lg_envOfTable_false lg_no_unfold_tcSt h3
  have hFromLow : ∀ {xs m0 Q0 X0},
      sfLowerCompiledEnv Ψ "lk_tc_unfold_definition" [i64, i64] [i64] xs m0 Q0 X0 →
      SfUnfoldDefPlainSpec xs m0 Q0 X0 := by
    intro xs m0 Q0 X0 hl
    rcases hl with hb | hex
    · exact False.elim (hNoBase hb)
    · obtain ⟨_, hcast⟩ := lg_envOfTable_only_at 40 (e := ⟨"lk_tc_unfold_definition",
        [i64, i64], [i64], SfUnfoldDefPlainSpec, false⟩) rfl rfl rfl hex
      exact hcast
  have hFromUni : sfUnifiedCompiledEnv Ψ "lk_tc_unfold_definition" [i64, i64] [i64]
      (tc, e, ()) m Q (fun _ _ _ _ => False) →
      ∃ (SUnfoldCore : Spec [i64, i64] [i64]),
        (sfMpzBoundLeCompiledEnv Ψ).Has "lk_tc_unfold_definition_core" SUnfoldCore ∧
        lkTcUnfoldDefinitionLiveSpec SUnfoldCore lkDecExtCoreSpec
          (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (tc, e, ()) m Q (fun _ _ _ _ => False) := by
    intro hu
    rcases hu with hLow | hUEx
    · refine ⟨SfUnfoldCoreSpec, fun _ _ _ _ hs => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inl (Or.inr (lg_envOfTable_intro_idx 39 (e := ⟨"lk_tc_unfold_definition_core",
          [i64, i64], [i64], SfUnfoldCoreSpec, false⟩) rfl rfl hs)))))))), hFromLow hLow⟩
    · obtain ⟨_, hcast⟩ := lg_envOfTable_only_at 11 (e := ⟨"lk_tc_unfold_definition",
        [i64, i64], [i64], SfUnifiedUnfoldDefPlainSpec, false⟩) rfl rfl rfl hUEx
      exact ⟨SfUnifiedUnfoldCoreSpec, fun _ _ _ _ hs => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inl (Or.inr (lg_envOfTable_intro_idx 10 (e := ⟨"lk_tc_unfold_definition_core",
          [i64, i64], [i64], SfUnifiedUnfoldCoreSpec, false⟩) rfl rfl hs))))))), hcast⟩
  have hFromAsm : sfAssemblyCompiledEnv Ψ "lk_tc_unfold_definition" [i64, i64] [i64]
      (tc, e, ()) m Q (fun _ _ _ _ => False) →
      ∃ (SUnfoldCore : Spec [i64, i64] [i64]),
        (sfMpzBoundLeCompiledEnv Ψ).Has "lk_tc_unfold_definition_core" SUnfoldCore ∧
        lkTcUnfoldDefinitionLiveSpec SUnfoldCore lkDecExtCoreSpec
          (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (tc, e, ()) m Q (fun _ _ _ _ => False) := by
    intro ha
    rcases ha with (hu | hAsmEx) | hLive
    · exact hFromUni hu
    · exact False.elim (lg_envOfTable_false rfl hAsmEx)
    · have hno : ((TypeChecker.LiveAccelWp.lkTcStateLiveCertSpecs Ψ).any
          fun e' => e'.name == "lk_tc_unfold_definition") = false := by
        dsimp only [TypeChecker.LiveAccelWp.lkTcStateLiveCertSpecs]
        rw [List.any_append, lg_no_unfold_tcSt]; rfl
      exact False.elim (lg_envOfTable_false hno hLive)
  rcases h with (((hFull | hTtEx) | hInvOp) | hMpzEx)
  · rcases hFull with hAsm | hAlg
    · exact hFromAsm hAsm
    · rcases hAlg with (((hNat | hExpr) | hLctx) | hLvl)
      · rcases hNat with hu | he
        · exact hFromUni hu
        · exact False.elim (lg_envOfTable_false rfl he)
      · rcases hExpr with hu | he
        · exact hFromUni hu
        · exact False.elim (lg_envOfTable_false rfl he)
      · rcases hLctx with hu | he
        · exact hFromUni hu
        · exact False.elim (lg_envOfTable_false rfl he)
      · rcases hLvl with ha | he
        · exact hFromAsm ha
        · exact False.elim (lg_envOfTable_false rfl he)
  · obtain ⟨_, hcast⟩ := lg_envOfTable_only_at 12 (e := ⟨"lk_tc_unfold_definition",
      [i64, i64], [i64], sfMsUnfoldDefSpec, false⟩) rfl rfl rfl hTtEx
    exact ⟨sfMsUnfoldCoreSpec, fun _ _ _ _ hs => Or.inl (Or.inl (Or.inr
      (lg_envOfTable_intro_idx 11 (e := ⟨"lk_tc_unfold_definition_core",
        [i64, i64], [i64], sfMsUnfoldCoreSpec, false⟩) rfl rfl hs))), hcast⟩
  · exact False.elim
      (by dsimp only [sfTcMemSafeInvalidOpEnv] at hInvOp; exact absurd hInvOp.1 (by decide))
  · obtain ⟨_, hcast⟩ := lg_envOfTable_only_at 38 (e := ⟨"lk_tc_unfold_definition",
      [i64, i64], [i64], sfMsUnfoldDefLe2Spec, false⟩) rfl rfl rfl hMpzEx
    exact ⟨sfMsUnfoldCoreLe2Spec, fun _ _ _ _ hs => Or.inr
      (lg_envOfTable_intro_idx 37 (e := ⟨"lk_tc_unfold_definition_core",
        [i64, i64], [i64], sfMsUnfoldCoreLe2Spec, false⟩) rfl rfl hs), hcast⟩

private theorem lg_tag_getAppFn_ne_app : ∀ e : Core.Spec.LkExpr,
    BitVec.ofNat 32 (lkExprTag (lkExprGetAppFn e)) ≠ 5#32
  | .app f _ => lg_tag_getAppFn_ne_app f
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lam _ _ _ _
  | .forallE _ _ _ _ | .letE _ _ _ _ _ | .lit _ | .mdata _ _ | .proj _ _ _ => by
      simp [lkExprGetAppFn, lkExprTag]

private theorem lg_array64_eq_of_sep : ∀ {xs ys : List (BitVec 64)} {a : BitVec 64}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64},
    xs.length = ys.length → (array64 a xs ⋆ R1) m → (array64 a ys ⋆ R2) m → xs = ys
  | [], [], _, _, _, _, _, _, _ => rfl
  | x :: xs, y :: ys, a, R1, R2, m, hlen, h1, h2 => by
      simp only [array64] at h1 h2
      have hxy : x = y := Option.some.inj
        ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
      rw [hxy, lg_array64_eq_of_sep (Nat.succ.inj hlen) (by fperm h1) (by fperm h2)]

private theorem lg_appRevArgsMem_reach {rt : BitVec 64} {R_env R : BitVec 64 → Nat}
    {H : Runtime.Spec.LkHeapMap} {mSp m : Mem 64} {P : Mem 64 → Prop}
    (hmSub : (P ⋆ Eq mSp) m) (hinv : LkLiveHeapInv rt H m) :
    ∀ {revArgs : List (BitVec 64)} {e hd : BitVec 64} {eE : Core.Spec.LkExpr},
      revArgs.length = Core.ProofsCoreAlgReplace.lkExprAppNumArgs eE →
      LiveExprIn H e eE → RcReachMs R_env R H e →
      lkAppRevArgsMem mSp e hd revArgs →
      ∀ p ∈ revArgs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p := by
  intro revArgs; induction revArgs with
  | nil => intro _ _ _ _ _ _ _ p hp; exact False.elim (List.not_mem_nil hp)
  | cons arg rest ih =>
    intro e hd eE hlen he hRe hsp p hp
    cases eE with
    | app fE aE =>
      rcases he with ⟨fp, ap, hc, hfp, hap⟩
      rcases hsp with ⟨fn, R0, R1, hmFn, hmArg, hRest⟩
      obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
      have hmFnAll : (cell64 (e + 8#64) fn ⋆ (P ⋆ R0)) m := by
        have h0 := sep_mono_r (fun _ heq => heq ▸ hmFn) hmSub; fperm h0
      have hmArgAll : (cell64 (e + 16#64) arg ⋆ (P ⋆ R1)) m := by
        have h0 := sep_mono_r (fun _ heq => heq ▸ hmArg) hmSub; fperm h0
      simp only [array64] at hmC
      have h16 : e + 8#64 + 8 = e + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [h16] at hmC
      have hfnEq : fn = fp := Option.some.inj
        ((loadVal_cell64 hmFnAll).symm.trans (loadVal_cell64 (by fperm hmC)))
      have hargEq : arg = ap := Option.some.inj
        ((loadVal_cell64 hmArgAll).symm.trans (loadVal_cell64 (by fperm hmC)))
      subst hfnEq; subst hargEq
      rcases List.mem_cons.mp hp with rfl | htl
      · exact ⟨aE, hap, rcReachMs_child_ctor hRe hc (by simp)⟩
      · exact ih (by simp [Core.ProofsCoreAlgReplace.lkExprAppNumArgs] at hlen; omega)
          hfp (rcReachMs_child_ctor hRe hc (by simp)) hRest p htl
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _
    | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [Core.ProofsCoreAlgReplace.lkExprAppNumArgs] at hlen

private theorem lg_tcInv_tcStRtHooks {cfg rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m) :
    ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.tc + 104#64) cfg.hooks ⋆ R0) m := by
  rcases hm with ⟨_, hm0, _⟩
  rcases hm0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  exact ⟨_, by fperm hmem⟩

private theorem lg_unfoldCore_semAt_Γ1b
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv)
    {k : Nat} (hk : minFloor + 3 * stepCost ≤ k) (hmb : k ≤ maxB)
    {H R A F d kf e eE m} {Q : Post t1}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hneApp : BitVec.ofNat 32 (lkExprTag eE) ≠ 5#32)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H'
        (if r = 0#64 then R else rcAdd1 R r) A F d kf m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_unfold_definition_core" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hs := sfMpzBoundLe_lowerOps_compiled_rawExt cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hAcc
  obtain ⟨SUnfoldCore, hCoreHas, hLive⟩ := lg_unfoldDef_elim (hs.expr.unfoldDef_ok hm he hRe hQ)
  rcases hm with ⟨Hraw, hmraw, rfl⟩
  have hinv := msReach_to_liveHeapInv hmraw
  have hTagRef : Runtime.Spec.lkObjTagSpec (e, ()) m
      (fun (t, ()) _ => t = BitVec.ofNat 32 (lkExprTag eE)) (fun _ _ _ _ => False) :=
    liveExprIn_lkObjTagSpec hinv (liveExprIn_mask_iff.mp he) rfl
  have hCoreSpec : SUnfoldCore (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
    dsimp only [lkTcUnfoldDefinitionLiveSpec, lkCps, Runtime.Spec.lkObjTagSpec] at hLive hTagRef
    by_cases hsc : isTaggedScalar e = true
    · rw [ite_eq_left hsc] at hLive hTagRef
      rw [hTagRef, ite_eq_right hneApp] at hLive; exact hLive
    · rw [ite_eq_right hsc] at hLive hTagRef
      rcases hTagRef with ⟨h0, R0, hm0, ht0⟩
      rcases hLive with ⟨h1, R1, hm1, hbr⟩
      rw [leanObjHdr_tag_det hm1 hm0, ht0, ite_eq_right hneApp] at hbr; exact hbr
  have hfCore : lk_tc_unfold_definition_core ∈ lkSfTcEngineSccMod.fns := by
    have hInOwn : lk_tc_unfold_definition_core ∈ lkTcEngineOwn_fns := by
      simp only [lkTcEngineOwn_fns, List.mem_append]
      refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
      dsimp only [lkTcState_fns, lkTcStateSrc_fns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨lk_tc_unfold_definition_core, List.mem_filter.mpr ⟨hInOwn, rfl⟩, rfl⟩)
  exact api.hbmono _ (minFloor + 3 * stepCost) k hk _ _ _ _ _ _ _
    (sfMpzBoundLeCompiledEnv_l2Depth_le_semAt_Γ1b api ro hΨM hΨLe (D := 3) (by omega)
      (by omega) hfCore (by decide) (by decide) (hCoreHas _ _ _ _ hCoreSpec))

private theorem lg_unfoldAppSpine_semAt_Γ1b
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv)
    {k : Nat} (hk : minFloor + 4 * stepCost ≤ k) (hmb : k ≤ maxB)
    {H R A F d kf e eE m} {Q : Post t1}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H'
        (if r = 0#64 then R else rcAdd1 R r) A F d kf m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_sf_tc_unfold_app_spine" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  have hs0 := sfMpzBoundLe_lowerOps_compiled_rawExt cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hAcc
  have hClean := sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := k - stepCost)
    (by omega) (by omega)
  have hs : TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv)
      (fun nm as bs xs m0 Q0 X0 =>
        if nm = "lk_tc_unfold_definition" ∨ nm = "lk_env_is_quot_init" then True
        else semAt Γ1b (k - stepCost) nm as bs xs m0 Q0 X0) :=
    tcMemSafeLower_map_env hs0
      (fun ex hex hneU xs m0 Q0 X0 h => by
        by_cases hQ0 : ex.name = "lk_env_is_quot_init"
        · rw [ite_eq_left (Or.inr hQ0)]; trivial
        · rw [ite_eq_right (by rintro (h1 | h2); exact hneU h1; exact hQ0 h2)]
          exact hClean ex hex hneU hQ0 xs m0 Q0 X0 X0 h)
      (fun _ _ _ _ => by rw [ite_eq_left (Or.inl rfl)]; trivial)
  have hCall : ∀ {nm as bs xs m0} {k0 : Post bs},
      nm ≠ "lk_tc_unfold_definition" → nm ≠ "lk_env_is_quot_init" →
      (if nm = "lk_tc_unfold_definition" ∨ nm = "lk_env_is_quot_init" then True
       else semAt Γ1b (k - stepCost) nm as bs xs m0 k0 (fun _ _ _ _ => False)) →
      cCall (semAt Γ1b (k - stepCost)) nm as bs xs k0 m0 := fun hneU hneQ h => by
    rw [ite_eq_right (by rintro (h1 | h2); exact hneU h1; exact hneQ h2)] at h
    exact ⟨_, h, fun _ _ hp => hp⟩
  obtain ⟨R0, hR0⟩ := lg_tcInv_tcStRtHooks hm
  refine api.hstep Γ1b k lk_sf_tc_unfold_app_spine List.mem_cons_self (by omega) (by omega) hmb
    (cfg.tc, e, ()) m Q _
    (lk_sf_tc_unfold_app_spine_cCall_wp (semAt Γ1b (k - stepCost)) (by fperm hR0) ?_)
  refine hCall (by decide) (by decide) (hs.expr.getAppFn_ok hm he hRe fun f0 hRf0 hf0 => ?_)
  refine ⟨_, lg_unfoldCore_semAt_Γ1b api ro hΨM hΨLe (rawBase := rawBase) (extInv := extInv)
    (fun hle h => extMono hle h) (fun h => extFramed h) hAcc (k := k - stepCost)
    (by omega) (by omega) hm hf0 hRf0 (lg_tag_getAppFn_ne_app eE)
    fun f H2 m2 hst2 hm2 hf2 => ?_, fun _ _ hp => hp⟩
  dsimp only
  by_cases hf0Eq : f = 0#64
  · rw [ite_eq_left hf0Eq]; rw [ite_eq_left hf0Eq] at hm2
    exact hQ 0#64 H2 m2 hst2 (by rw [ite_eq_left rfl]; exact hm2) (fun h => absurd rfl h)
  · rw [ite_eq_right hf0Eq]; rw [ite_eq_right hf0Eq] at hm2
    obtain ⟨fE, hfE⟩ := hf2 hf0Eq
    have he2 := liveExprIn_msStep hst2 hRe he
    have hRe2 := rcReachMs_step (hs.inv.inv_noDangling hm) (fun _ => hs.inv.inv_live_R hm) hst2 hRe
    have hRe2' := rcReachMs_add1 (x := f) hRe2
    refine hCall (by decide) (by decide) (hs.expr.getAppNumArgs_ok hm2 he2 fun n hnEq _ _ _ => ?_)
    let Γ' := semAt Γ1b (k - stepCost)
    let cont (data sz ret : BitVec 64) (m4 : Mem 64) : Prop :=
      if ret = 0#64 then
        cCall Γ' "lk_tc_set_err" [i64, i32, i64, i64, i64] []
          (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
          cCall Γ' "lk_tc_u64_vec_free" t2 [] (cfg.rt, data, ()) (fun () =>
            cCall Γ' "lk_dec" t2 [i32] (cfg.rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
      else
        cCall Γ' "lk_apply_rev_args" [i64, i64, i64, i64] t1 (cfg.rt, f, data, sz, ())
          (fun (out, ()) m5 =>
            if out = 0#64 then
              cCall Γ' "lk_tc_set_err" [i64, i32, i64, i64, i64] []
                (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                cCall Γ' "lk_tc_u64_vec_free" t2 [] (cfg.rt, data, ()) (fun () =>
                  cCall Γ' "lk_dec" t2 [i32] (cfg.rt, 1#64, ())
                    (fun _ m8 => Q (0#64, ()) m8))) m5
            else
              cCall Γ' "lk_tc_u64_vec_free" t2 [] (cfg.rt, data, ()) (fun () =>
                cCall Γ' "lk_dec" t2 [i32] (cfg.rt, 1#64, ())
                  (fun _ m7 => Q (out, ()) m7)) m5) m4
    have hCont : ∀ data sz capB ptrs ret m4,
        (data = 0#64 → ptrs = []) → ptrs.length ≤ 0x01000000 →
        UnivTcWhnfDeepWpBase.BufTok A data capB ptrs →
        (ret ≠ 0#64 → sz.toNat ≤ ptrs.length ∧
          ∀ p ∈ ptrs, ∃ aE, LiveExprIn H2 p aE ∧ RcReachMs cfg.R_env R H2 p) →
        SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H2 (rcAdd1 R f)
          (bufA A data capB) (bufF data capB ptrs F) d kf m4 →
        cont data sz ret m4 := by
      intro data sz capB ptrs ret m4 hd0 hlenB htok hret hm4
      have hTrans2 : ∀ {H3 H4}, MsStep cfg.R_env R H2 H3 → MsStep cfg.R_env R H3 H4 →
          MsStep cfg.R_env R H2 H4 := fun h1 h2 =>
        msStep_trans (hs.inv.inv_noDangling hm2)
          (fun q hq => hs.inv.inv_live_R hm2
            (by unfold rcSupp UnivTcWhnfDeepWpBase.rcFull at hq ⊢; unfold rcAdd1; omega)) h1 h2
      dsimp only [cont]
      by_cases hr0 : ret = 0#64
      · rw [ite_eq_left hr0]
        refine hCall (by decide) (by decide) (hs.inv.setErr_ok hm4 (by decide) (Or.inl rfl)
          (Or.inl rfl) (Or.inl rfl) fun H3 m5 hext3 hm5 => ?_)
        refine hCall (by decide) (by decide) (hs.vl.u64VecFree_ok htok hm5 fun m6 hm6 => ?_)
        refine hCall (by decide) (by decide) (hs.inv.dec_ok hm6 fun _ H4 m7 hst4 hm7 => ?_)
        exact hQ 0#64 H4 m7
          (msStep_trans_inv hs.inv hm hst2 (hTrans2 (msStep_of_heapExt hext3) hst4))
          (by rw [ite_eq_left rfl]; exact hm7) (fun h => absurd rfl h)
      · rw [ite_eq_right hr0]
        obtain ⟨hszLe, hptrs⟩ := hret hr0
        refine hCall (by decide) (by decide) (hs.expr.applyRevArgs_ok hm4 hd0 hlenB hfE hptrs
          hszLe fun out H3 m5 hst3 hm5 hout => ?_); dsimp only
        by_cases ho0 : out = 0#64
        · rw [ite_eq_left ho0]; rw [ite_eq_left ho0] at hm5
          refine hCall (by decide) (by decide) (hs.inv.setErr_ok hm5 (by decide) (Or.inl rfl)
            (Or.inl rfl) (Or.inl rfl) fun H4 m6 hext4 hm6 => ?_)
          refine hCall (by decide) (by decide) (hs.vl.u64VecFree_ok htok hm6 fun m7 hm7 => ?_)
          refine hCall (by decide) (by decide) (hs.inv.dec_scalar_ok hm7 fun _ m8 hm8 => ?_)
          exact hQ 0#64 H4 m8
            (msStep_trans_inv hs.inv hm hst2 (hTrans2 hst3 (msStep_of_heapExt hext4)))
            (by rw [ite_eq_left rfl]; exact hm8) (fun h => absurd rfl h)
        · rw [ite_eq_right ho0]; rw [ite_eq_right ho0] at hm5
          refine hCall (by decide) (by decide) (hs.vl.u64VecFree_ok htok hm5 fun m6 hm6 => ?_)
          refine hCall (by decide) (by decide) (hs.inv.dec_scalar_ok hm6 fun _ m7 hm7 => ?_)
          exact hQ out H3 m7 (msStep_trans_inv hs.inv hm hst2 hst3)
            (by rw [ite_eq_right ho0]; exact hm7) hout
    dsimp only
    by_cases hn0 : n = 0#64
    · rw [ite_eq_left hn0]
      exact hCont 0#64 0#64 0 [] e m2 (fun _ => rfl) (by decide) (fun h => absurd rfl h)
        (fun _ => ⟨by decide, fun _ h => False.elim (List.not_mem_nil h)⟩)
        (by simpa [bufA, bufF] using hm2)
    · rw [ite_eq_right hn0]
      refine hCall (by decide) (by decide)
        (hs.vl.u64VecAlloc_fresh_ok hm2 hn0 fun raw m4 hres => ?_)
      dsimp only
      rcases hres with ⟨rfl, hm4⟩ | ⟨capB, old, hraw0, holdLen, hnLe, htok, hm4⟩
      · rw [ite_eq_left rfl]
        exact hCont 0#64 0#64 0 [] 0#64 m4 (fun _ => rfl) (by decide) (fun h => absurd rfl h)
          (fun h => absurd rfl h) (by simpa [bufA, bufF] using hm4)
      · rw [ite_eq_right hraw0]
        rcases hm4 with ⟨H2raw, hm4raw, hH2Eq⟩
        have hFill0 := msReach_u64VecFillRev_spec hm4raw
          (liveExprIn_mask_iff.mp (hH2Eq ▸ he2)) (rcReachMs_mask_iff.mp (hH2Eq ▸ hRe2'))
          hraw0 holdLen hnEq hnLe
          (Q := fun (hd, ()) m5 =>
            ∀ revArgs' mSp', revArgs'.length = n.toNat → (array64 raw revArgs' ⋆ Eq mSp') m5 →
              (∀ p ∈ revArgs', ∃ aE, LiveExprIn H2 p aE ∧ RcReachMs cfg.R_env R H2 p) →
              cont raw n hd m5)
          (fun hd hdE ptrs m5 hlen _ _ _ hm5 revArgs' mSp' hrevLen hm5' hRevReach => by
            have hArrP : ∃ Rp, (array64 raw ptrs ⋆ Rp) m5 := by
              rcases hm5 with ⟨mF, _, _, _, _, _, _, _, _, _, _, _, _, hmF, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem5⟩
              rw [bufF, ite_eq_right hraw0] at hmF
              unfold UnivTcWhnfDeepWpBase.u64VecMem at hmF
              have ⟨R5, h0⟩ : ∃ R5, (Eq mF ⋆ R5) m5 := ⟨_, by fperm hmem5⟩
              have h1 := sep_mono (fun _ heq => heq ▸ hmF) h0
              exact ⟨_, by fperm h1⟩
            obtain ⟨Rp, hArrP⟩ := hArrP
            have hEqPtrs : ptrs = revArgs' :=
              lg_array64_eq_of_sep (hlen.trans hrevLen.symm) hArrP hm5'
            subst hEqPtrs
            have htok' : UnivTcWhnfDeepWpBase.BufTok A raw capB ptrs := fun hr => by
              have ⟨h1, h2, h3, h4⟩ := htok hr; exact ⟨h1, h2, by rwa [hlen, ← holdLen], h4⟩
            exact hCont raw n capB ptrs hd m5 (fun h => absurd h hraw0) (by omega) htok'
              (fun _ => ⟨by omega, hRevReach⟩) ⟨H2raw, hm5, hH2Eq⟩)
        rcases hFill0 with ⟨hd, revArgs, old', mSp, Rsp, hrevLen, hold', hlt, hsp, hRsp, hmSp, hF⟩
        have hRevR : ∀ p ∈ revArgs, ∃ aE, LiveExprIn H2 p aE ∧ RcReachMs cfg.R_env R H2 p := by
          have hRaw := lg_appRevArgsMem_reach hmSp (msReach_to_liveHeapInv hm4raw)
            (hrevLen.trans hnEq) (liveExprIn_mask_iff.mp (hH2Eq ▸ he2))
            (rcReachMs_mask_iff.mp (hH2Eq ▸ hRe2)) hsp
          intro p hp; obtain ⟨aE, haE, hRa⟩ := hRaw p hp
          exact ⟨aE, hH2Eq ▸ liveExprIn_mask_iff.mpr haE, hH2Eq ▸ rcReachMs_mask_iff.mpr hRa⟩
        have hFillReal : TypeChecker.EngineWpState.lkTcU64VecFillRevSpec (e, raw, n, ()) m4
            (fun (hd, ()) m5 => cont raw n hd m5) (fun _ _ _ _ => False) :=
          ⟨hd, revArgs, old', mSp, Rsp, hrevLen, hold', hlt, hsp, hRsp, hmSp,
            fun m5 hm5 => hF m5 hm5 revArgs mSp hrevLen hm5 hRevR⟩
        have hfFill : lk_tc_u64_vec_fill_rev ∈ lkSfTcEngineSccMod.fns := by
          have hInOwn : lk_tc_u64_vec_fill_rev ∈ lkTcEngineOwn_fns := by
            simp only [lkTcEngineOwn_fns, List.mem_append]
            refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
            dsimp only [lkTcState_fns, lkTcStateSrc_fns]
            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
          exact List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨lk_tc_u64_vec_fill_rev, List.mem_filter.mpr ⟨hInOwn, rfl⟩, rfl⟩)
        exact ⟨_, api.hbmono _ (minFloor + 1 * stepCost) (k - stepCost) (by omega) _ _ _ _ _ _ _
          (sfMpzBoundLeCompiledEnv_l2Depth_le_semAt_Γ1b api ro hΨM hΨLe (D := 1) (by omega)
            (by omega) hfFill (by decide) (by decide)
            (sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFillRev
              _ _ _ _ hFillReal)), fun _ _ hp => hp⟩

private theorem lg_unfoldDef_semAt_Γ1b
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv)
    {k : Nat} (hk : minFloor + tcMemSafeL2ExtDepth * stepCost ≤ k) (hmb : k ≤ maxB)
    {H R A F d kf e eE m} {Q : Post t1}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H'
        (if r = 0#64 then R else rcAdd1 R r) A F d kf m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_unfold_definition" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  have hs0 := sfMpzBoundLe_lowerOps_compiled_rawExt cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hAcc
  have hClean := sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := k - stepCost)
    (by unfold tcMemSafeL2ExtDepth at hk; omega) (by omega)
  have hFnMem : { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" } ∈
      lkSfTcEngineSccMod.fns := by
    have hInOwn : lk_tc_unfold_definition ∈ lkTcEngineOwn_fns := by
      simp only [lkTcEngineOwn_fns, List.mem_append]
      refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
      dsimp only [lkTcState_fns, lkTcStateSrc_fns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨lk_tc_unfold_definition, List.mem_filter.mpr ⟨hInOwn, rfl⟩, rfl⟩)
  have hLift : ∀ {nm as bs xs m0} {k0 : Post bs} (idx : Nat),
      lkTcFullRecExterns[idx]? = some (Extern.mk nm as bs) →
      (nm != "lk_tc_unfold_definition") = true → (nm != "lk_env_is_quot_init") = true →
      sfMpzBoundLeCompiledEnv Ψ nm as bs xs m0 k0 (fun _ _ _ _ => False) →
      cCall (semAt Γ1b (k - stepCost)) nm as bs xs k0 m0 :=
    fun {nm as bs xs m0 k0} idx hget hneU hneQ h =>
      ⟨_, hClean ⟨nm, as, bs⟩ (List.mem_of_getElem? hget)
        (fun heq => by dsimp only at heq; rw [heq] at hneU; cases hneU)
        (fun heq => by dsimp only at heq; rw [heq] at hneQ; cases hneQ) xs m0 k0 _ _ h,
        fun _ _ hp => hp⟩
  have hAfter : ∀ {H1 m1}, MsStep cfg.R_env R H H1 →
      SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H1 R A F d kf m1 →
      cCall (semAt Γ1b (k - stepCost)) "lk_obj_tag" t1 [i32] (e, ()) (fun (t, ()) m2 =>
        if t = 5#32 then
          cCall (semAt Γ1b (k - stepCost)) "lk_sf_tc_unfold_app_spine" t2 t1 (cfg.tc, e, ()) Q m2
        else
          cCall (semAt Γ1b (k - stepCost)) "lk_tc_unfold_definition_core" t2 t1
            (cfg.tc, e, ()) Q m2) m1 := fun {H1 m1} hst1 hm1 => by
    have he1 := liveExprIn_msStep hst1 hRe he
    have hRe1 := rcReachMs_step (hs0.inv.inv_noDangling hm)
      (fun _ => hs0.inv.inv_live_R hm) hst1 hRe
    refine hLift 0 rfl rfl rfl (hs0.inv.tag_expr_ok hm1 he1
      fun t h0 h1 h2 h3 h4 _ h6 h7 _ h9 h10 h11 hall => ?_)
    dsimp only
    by_cases ht5 : t = 5#32
    · rw [ite_eq_left ht5]
      exact ⟨_, lg_unfoldAppSpine_semAt_Γ1b api ro hΨM hΨLe (rawBase := rawBase) (extInv := extInv)
        (fun hle h => extMono hle h) (fun h => extFramed h) hAcc (k := k - stepCost)
        (by unfold tcMemSafeL2ExtDepth at hk; omega) (by omega) hm1 he1 hRe1
        fun r H2 m2 hst2 hm2 hr => hQ r H2 m2 (msStep_trans_inv hs0.inv hm hst1 hst2) hm2 hr,
        fun _ _ hp => hp⟩
    · rw [ite_eq_right ht5]
      have hneApp : BitVec.ofNat 32 (lkExprTag eE) ≠ 5#32 := by
        rcases hall with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          ⟨nm, ty, val, b, nd, rfl⟩
        · obtain ⟨_, rfl⟩ := h0 rfl; simp [lkExprTag]
        · obtain ⟨_, rfl⟩ := h3 rfl; simp [lkExprTag]
        · obtain ⟨_, rfl⟩ := h2 rfl; simp [lkExprTag]
        · obtain ⟨_, _, _, _, rfl⟩ := h7 rfl; simp [lkExprTag]
        · obtain ⟨_, _, rfl⟩ := h4 rfl; simp [lkExprTag]
        · obtain ⟨_, _, _, _, rfl⟩ := h6 rfl; simp [lkExprTag]
        · obtain ⟨_, rfl⟩ := h9 rfl; simp [lkExprTag]
        · obtain ⟨_, _, rfl⟩ := h10 rfl; simp [lkExprTag]
        · obtain ⟨_, rfl⟩ := h1 rfl; simp [lkExprTag]
        · obtain ⟨_, _, _, rfl⟩ := h11 rfl; simp [lkExprTag]
        · exact absurd rfl ht5
        · simp [lkExprTag]
      exact ⟨_, lg_unfoldCore_semAt_Γ1b api ro hΨM hΨLe (rawBase := rawBase) (extInv := extInv)
        (fun hle h => extMono hle h) (fun h => extFramed h) hAcc (k := k - stepCost)
        (by unfold tcMemSafeL2ExtDepth at hk; omega) (by omega) hm1 he1 hRe1 hneApp
        fun r H2 m2 hst2 hm2 hr => hQ r H2 m2 (msStep_trans_inv hs0.inv hm hst1 hst2) hm2 hr,
        fun _ _ hp => hp⟩
  obtain ⟨R0, hR0⟩ := lg_tcInv_tcStRtHooks hm
  refine api.hstep Γ1b k { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" }
    hFnMem (by unfold tcMemSafeL2ExtDepth at hk; omega)
    (by unfold tcMemSafeL2ExtDepth at hk; omega) hmb (cfg.tc, e, ()) m Q _
    (lk_sf_tc_unfold_definition_cCall_wp (semAt Γ1b (k - stepCost)) hR0 ?_)
  by_cases hhk : cfg.hooks = 0#64
  · rw [ite_eq_left hhk]; exact hAfter (msStep_refl cfg.R_env R H) hm
  · rw [ite_eq_right hhk]
    refine hLift 11 rfl rfl rfl
      (hs0.expr.accelDispatch_ok hm he hRe fun ar H1 m1 hst1 hm1 har => ?_)
    obtain ⟨err, Re, hme⟩ := hs0.inv.inv_err hm1
    refine ⟨err, Re, hme, ?_⟩
    by_cases herr : err ≠ 0#32
    · rw [ite_eq_left herr]
      by_cases har0 : ar ≠ 0#64
      · rw [ite_eq_left har0]; rw [ite_eq_right har0] at hm1
        refine hLift 3 rfl rfl rfl (hs0.inv.dec_ok hm1 fun _ H2 m2 hst2 hm2 => ?_)
        exact hQ 0#64 H2 m2 (msStep_trans_inv hs0.inv hm hst1 hst2)
          (by rw [ite_eq_left rfl]; exact hm2) (fun h => absurd rfl h)
      · rw [ite_eq_right har0]
        have harEq : ar = 0#64 := Classical.not_not.mp har0
        rw [ite_eq_left harEq] at hm1
        exact hQ 0#64 H1 m1 hst1 (by rw [ite_eq_left rfl]; exact hm1) (fun h => absurd rfl h)
    · rw [ite_eq_right herr]
      by_cases har0 : ar ≠ 0#64
      · rw [ite_eq_left har0]; exact hQ ar H1 m1 hst1 hm1 har
      · rw [ite_eq_right har0]
        have harEq : ar = 0#64 := Classical.not_not.mp har0
        rw [ite_eq_left harEq] at hm1
        exact hAfter hst1 hm1

public section

/-- **Parametric `153/153` `TcMemSafeLower` Directly in `semAt Γ1b (minFloor + 5 * stepCost)`
(`0` `hΓ1b`!):**
discharges ALL `153/153` lower operations directly over real compiled Layer-1 + Layer-1b
`Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns` (using local
`lk_sf_env_is_quot_init` for `isQuotInit_ok` and `sfMpzBoundLeCompiledEnv_sound` for all other
`114` externs)! -/
theorem sfMpzBoundLe_lowerOps_semAt_Γ1b_rawExt
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {Ψ Ψ1b : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv)
    (hB : minFloor + tcMemSafeL2ExtDepth * stepCost ≤ maxB) :
    TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv)
      (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        (minFloor + tcMemSafeL2ExtDepth * stepCost)) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ5 := semAt Γ1b (minFloor + tcMemSafeL2ExtDepth * stepCost)
  have hClean := sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe
    (k := minFloor + tcMemSafeL2ExtDepth * stepCost) (by unfold tcMemSafeL2ExtDepth; omega) hB
  let Γm : Env := fun nm as bs xs m0 Q0 X0 =>
    if nm == "lk_env_is_quot_init" then True else Γ5 nm as bs xs m0 Q0 X0
  have hsM : TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv) Γm :=
    tcMemSafeLower_map_env
      (sfMpzBoundLe_lowerOps_compiled_rawExt cfg rawBase extInv
        (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hAcc)
      (fun ex hex hneU xs m0 Q0 X0 h => by
        dsimp only [Γm]
        by_cases hQ0 : ex.name = "lk_env_is_quot_init"
        · simp [hQ0]
        · rw [ite_eq_right (by simpa [beq_iff_eq] using hQ0)]
          exact hClean ex hex hneU hQ0 xs m0 Q0 X0 X0 h)
      (fun hm he hRe hQ =>
        lg_unfoldDef_semAt_Γ1b api ro hΨM hΨLe (rawBase := rawBase) (extInv := extInv)
          (fun hle h => extMono hle h) (fun h => extFramed h) hAcc (Nat.le_refl _) hB
          hm he hRe hQ)
  have hQI : Γ5.Has "lk_env_is_quot_init" Wp.lkSfEnvIsQuotInitSpec := by
    have hC := sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
    exact api.has_ext (List.mem_of_elem_eq_true hC.1) (lg_not_mem_of_cf hC.2)
      fun xs m Q X hs => lg_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m Q X
        (sfCanonΓL1_has_env_is_quot_init ro lkSfRtLiveMod_fns_nodup xs m Q X hs)
  have hQI_ok : ∀ {H R A F d k envP m} {Q : Post [i32]},
      SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m →
      (∃ R4, (cell64 (cfg.st + 16#64) envP ⋆ R4) m) →
      (∀ qi, Q (qi, ()) m) →
      Γ5 "lk_env_is_quot_init" t1 [i32] (envP, ()) m Q (fun _ _ _ _ => False) := by
    intro H R A F d k envP m Q hm henvP hQ
    rcases hm with ⟨H0, ⟨mF, mExt, mEnv, H_real, dyn, cs, _, _, _, ngPfx, ngIdx, _, _, _, _, _,
      _, hmEnv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hmem⟩, rfl⟩
    obtain ⟨R4, hR4⟩ := henvP
    have henvEq : envP = cfg.envP := by
      unfold msTcFixedMem at hmem
      exact Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmem)))
    subst henvEq
    obtain ⟨Fe, hEqM⟩ : ∃ Fe, (Eq mEnv ⋆ Fe) m := ⟨_, by fperm hmem⟩
    have hCovM : (lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Fe) m :=
      sep_mono (fun _ h => h ▸ hmEnv.1) hEqM
    have hEnvM : (lkEnvLiveMem H_real cfg.envP cfg.lkenv ⋆ Fe) m :=
      sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem h.1) hCovM
    exact hQI (cfg.envP, ()) m Q _
      (lkEnvLiveMem_to_sfIsQuotInit (X := fun _ _ _ _ => False) hEnvM fun qi _ => hQ qi)
  exact
    { inv := by cases hsM.inv; constructor <;> assumption
      vl := by cases hsM.vl; constructor <;> assumption
      expr := by
        cases hsM.expr
        constructor
        all_goals
          first
          | assumption
          | (intro H R A F d k v n m Q hm hv hRv hQ
             refine hsM.expr.natSucc_ok hm hv hRv fun r H' m' hst hbr =>
               hQ r H' m' hst (hbr.imp id fun ⟨hr0, hOv⟩ => ⟨hr0, fun {Γ' cont onOk} hΓ' hCont => by
                 let Γ'' : Env := fun f as bs xs m0 P E =>
                   if f == "lk_env_is_quot_init" then True else Γ' f as bs xs m0 P E
                 have hΓ'' : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m0 P,
                     Γm ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) →
                     Γ'' ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) := by
                   intro ex hex x m0 P h1; dsimp only [Γm, Γ''] at h1 ⊢
                   by_cases hq : ex.name = "lk_env_is_quot_init"
                   · simp [hq]
                   · have hb : (ex.name == "lk_env_is_quot_init") = false := by
                       simpa [beq_iff_eq] using hq
                     rw [hb] at h1 ⊢; exact hΓ' hex x m0 P h1
                 exact hOv (Γ' := Γ'') (cont := cont) (onOk := onOk) hΓ'' hCont⟩))
          | (intro H R A F d k op v1 n1 v2 n2 m Q hm hv1 hRv1 hv2 hRv2 h24 hQ
             refine hsM.expr.reduceNatBinop_checked_ok hm hv1 hRv1 hv2 hRv2 h24
               fun r H' m' hst hbr =>
               hQ r H' m' hst (hbr.imp id fun ⟨hr0, hOv⟩ => ⟨hr0, fun {Γ' cont onOk} hΓ' hCont => by
                 let Γ'' : Env := fun f as bs xs m0 P E =>
                   if f == "lk_env_is_quot_init" then True else Γ' f as bs xs m0 P E
                 have hΓ'' : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m0 P,
                     Γm ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) →
                     Γ'' ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) := by
                   intro ex hex x m0 P h1; dsimp only [Γm, Γ''] at h1 ⊢
                   by_cases hq : ex.name = "lk_env_is_quot_init"
                   · simp [hq]
                   · have hb : (ex.name == "lk_env_is_quot_init") = false := by
                       simpa [beq_iff_eq] using hq
                     rw [hb] at h1 ⊢; exact hΓ' hex x m0 P h1
                 exact hOv (Γ' := Γ'') (cont := cont) (onOk := onOk) hΓ'' hCont⟩))
      env := by cases hsM.env; constructor <;> first | exact hQI_ok | assumption }

/-- **Parametric All-7 TC Entry Total Memory-Safety Directly Over `Γ1b` (`0` `hΓ1b`!):**
discharges ALL `7` MR 128 TC entries (`lk_tc_{check,ensure_sort,is_prop,is_def_eq,whnf,infer,
ensure_sort_core}`) directly in `semL2 (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro)
lkSfAccHookMod.fns)` with ZERO `hΓ1b` hypothesis! -/
theorem sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {Ψ Ψ1b : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv)
    {fl : Nat} (hB : minFloor + tcMemSafeDagConst cfg.M * (fl + 1) * stepCost ≤ maxB) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ1b "lk_tc_check" t3 t1 (cfg.tc, e, lp, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 Γ1b "lk_tc_ensure_sort" t3 t1 (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      semL2 Γ1b "lk_tc_is_prop" t2 [i32] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      semL2 Γ1b "lk_tc_is_def_eq" t3 [i32] (cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ1b "lk_tc_whnf" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
          ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ1b "lk_tc_infer" t2 t1 (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 Γ1b "lk_tc_ensure_sort_core" t3 t1 (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False)) := by
  have h5le : minFloor + tcMemSafeL2ExtDepth * stepCost ≤ maxB := by
    have h1 : tcMemSafeL2ExtDepth ≤ tcMemSafeDagConst cfg.M * (fl + 1) := by
      unfold tcMemSafeL2ExtDepth tcMemSafeDagConst
      have h2 : 13 * (cfg.M + 2) * 1 ≤ 13 * (cfg.M + 2) * (fl + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le fl))
      omega
    have h3 := Nat.mul_le_mul_right stepCost h1; omega
  exact lkTcFullMemSafe_budgetApi api lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod
    (sfMpzBoundLe_lowerOps_semAt_Γ1b_rawExt api ro cfg rawBase extInv
      (fun hle h => extMono hle h) (fun h => extFramed h) hΨM hΨLe hAcc h5le) (Nat.le_refl _)
    (fun k hk _ ex _ xs m Q X h => api.hbmono _ _ k hk ex.name ex.as ex.rs xs m Q X h) hB

private theorem lg_lifecycle_checks_b :
    ((let l1S := sfTcReachL1Fns.map Fn.sig
      let l2Ext := lkSfTcEngineSccMod.externs.map Extern.sig
      let l2Nms := lkSfTcEngineSccMod.fns.map Fn.name
      l1S.contains ("lk_dec", [i64, i64], [i32]) &&
      l1S.contains ("lk_lctx_init", [i64, i64], []) &&
      l1S.contains ("lk_lctx_destroy", [i64, i64], []) &&
      l2Ext.contains ("lk_dec", [i64, i64], [i32]) &&
      l2Ext.contains ("lk_lctx_init", [i64, i64], []) &&
      l2Ext.contains ("lk_lctx_destroy", [i64, i64], []) &&
      !l2Nms.contains "c0_mheap_malloc" &&
      !l2Nms.contains "c0_mheap_free" &&
      !l2Nms.contains "lk_inc" &&
      !l2Nms.contains "lk_dec" &&
      !l2Nms.contains "lk_lctx_init" &&
      !l2Nms.contains "lk_lctx_destroy" &&
      l2Nms.contains "lk_tc_init" &&
      l2Nms.contains "lk_tc_destroy")) = true := by t_kernel_rfl

/-- Direct `Γ1b` lifecycle specs (`c0_mheap_malloc`, `c0_mheap_free`, `lk_inc`, `lk_tc_init`,
`lk_tc_destroy`) in `extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b` (`0` `hΓ1b`!). -/
public theorem sfV2AdBridge_extSem_has_lifecycle_Γ1b
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ1b : CodeSpecEnv) (h2step : minFloor + 2 * stepCost ≤ maxB) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b
    Γ2.Has "c0_mheap_malloc" c0MheapMallocSpec ∧
    Γ2.Has "c0_mheap_free" c0MheapFreeSpec ∧
    Γ2.Has "lk_inc" lkIncSpec ∧
    Γ2.Has "lk_tc_init" lkTcInitSpec ∧
    Γ2.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  have hΨM0 : ∀ p a b, SpecMono (sfBotCodeSpec p a b) := fun _ _ _ _ _ _ _ _ _ h => h.elim
  have hS := sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.2.2.2.2; simp only [Bool.and_eq_true] at hS
  have hLC := lg_lifecycle_checks_b
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1Dec, h1LI⟩, h1LD⟩, hEDec⟩, hELI⟩, hELD⟩, hNMal⟩, hNFree⟩, hNInc⟩,
    hNDec⟩, hNLI⟩, hNLD⟩, hInInit⟩, hInDest⟩ := hLC
  let Γex : Env := fun g a b x m0 P _ => ∃ E, sfMpzBoundLeCompiledEnv sfBotCodeSpec g a b x m0 P E
  have hL1toΓ1b : ∀ {g a b} {S : Spec a b}, (g, a, b) ∈ sfTcReachL1Fns.map Fn.sig →
      (sfMpzBoundLeCompiledEnv sfBotCodeSpec).Has g S → Γ1b.Has g S :=
    fun hm hHas xs m Q X hs => lg_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m Q X
      (lg_fnSig_env (Γ₁ := Γex) hm
        (fun _ hf' _ _ _ _ ⟨_, h'⟩ => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro hΨM0 hf' h')
        ⟨X, hHas xs m Q X hs⟩)
  have hL1Ext : ∀ {g a b} {S : Spec a b}, (g, a, b) ∈ sfTcReachL1Fns.map Fn.sig →
      g ∉ lkSfTcEngineSccMod.fns.map Fn.name → S.XFree →
      (sfMpzBoundLeCompiledEnv sfBotCodeSpec).Has g S →
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has g S :=
    fun hm hnin hxf hHas xs m Q X hs => by
      dsimp only [extendSemEnv]; rw [ite_eq_right hnin]
      exact hL1toΓ1b hm hHas xs m Q _ (hxf xs m Q X _ hs)
  have hAsm : ∀ {g a b} {S : Spec a b},
      (SingleFile.UnivTcFullAssemblyWpBase.sfAssemblyCoreCompiledEnv sfBotCodeSpec).Has g S →
      (sfMpzBoundLeCompiledEnv sfBotCodeSpec).Has g S := fun h => sfMpzBoundLe_lift_asm h
  have hCal := SingleFile.UnivTcFullAssemblyWpBase.sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  have hNdT : (TypeChecker.EngineWpState2.lkTcStateFullCertSpecs.map SpecEntry.name).Nodup :=
    nodup_of_checkAcyclicTrie TypeChecker.EngineWpState2.lkTcStateFullCertMod_checkAcyclicTrie
      (by have h := congrArg (List.map Prod.fst)
            TypeChecker.EngineWpState2.lkTcStateFullCertSpecs_sigs
          simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
  have hSatT := Env.Sat.ofTable_self hNdT
  have hLctxI0 : (sfMpzBoundLeCompiledEnv sfBotCodeSpec).Has "lk_lctx_init"
      TypeChecker.LocalCtxProofs.lkLctxInitSpec := fun xs m Q X hs => by
    have hMem : ⟨"lk_lctx_init", [i64, i64], [],
        TypeChecker.LocalCtxProofs.lkLctxInitSpec, false⟩ ∈
        TypeChecker.EngineWpState2.lkTcStateFullCertSpecs := by
      dsimp only [TypeChecker.EngineWpState2.lkTcStateFullCertSpecs]
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
      dsimp only [TypeChecker.LocalCtxProofs.lkLocalCtxOwnSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    exact hAsm (fun _ _ _ _ h => Or.inl (Or.inl (Or.inl (Or.inr
      (Env.Sat.has_of_noExit_false hSatT hMem rfl _ _ _ _ h))))) xs m Q X hs
  have hLctxD0 : (sfMpzBoundLeCompiledEnv sfBotCodeSpec).Has "lk_lctx_destroy"
      TypeChecker.LocalCtxProofs.lkLctxDestroySpec := fun xs m Q X hs => by
    have hMem : ⟨"lk_lctx_destroy", [i64, i64], [],
        TypeChecker.LocalCtxProofs.lkLctxDestroySpec, false⟩ ∈
        TypeChecker.EngineWpState2.lkTcStateFullCertSpecs := by
      dsimp only [TypeChecker.EngineWpState2.lkTcStateFullCertSpecs]
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
      dsimp only [TypeChecker.LocalCtxProofs.lkLocalCtxOwnSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    exact hAsm (fun _ _ _ _ h => Or.inl (Or.inl (Or.inl (Or.inr
      (Env.Sat.has_of_noExit_false hSatT hMem rfl _ _ _ _ h))))) xs m Q X hs
  have hMal1 : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "c0_mheap_malloc" c0MheapMallocSpec := fun xs m Q X hs => by
    dsimp only [extendSemEnv]; rw [ite_eq_right (lg_not_mem_of_cf hNMal)]
    exact lg_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m Q _
      (sfCanonΓL1_has_mheap_malloc ro lkSfRtLiveMod_fns_nodup xs m Q _ hs)
  have hFree1 : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "c0_mheap_free" c0MheapFreeSpec := fun xs m Q X hs => by
    dsimp only [extendSemEnv]; rw [ite_eq_right (lg_not_mem_of_cf hNFree)]
    exact lg_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m Q _
      (sfCanonΓL1_has_mheap_free ro lkSfRtLiveMod_fns_nodup xs m Q _ hs)
  have hInc1 := hL1Ext (List.mem_of_elem_eq_true hS.1.1.1.2) (lg_not_mem_of_cf hNInc)
    (fun _ _ _ _ _ h => h) (hAsm hCal.hRtCore.inc_has)
  have hDec1 : Γ1b.Has "lk_dec" lkDecExtCoreSpec :=
    hL1toΓ1b (List.contains_iff_mem.mp h1Dec) (hAsm hCal.hDecExt)
  have hLctxI1 : Γ1b.Has "lk_lctx_init" TypeChecker.LocalCtxProofs.lkLctxInitSpec :=
    hL1toΓ1b (List.contains_iff_mem.mp h1LI) hLctxI0
  have hLctxD1 : Γ1b.Has "lk_lctx_destroy" TypeChecker.LocalCtxProofs.lkLctxDestroySpec :=
    hL1toΓ1b (List.contains_iff_mem.mp h1LD) hLctxD0
  have hMemL2 : ∀ {f : Fn}, f ∈ lkTcStateSrc_fns → (f.name != "lk_tc_set_err") = true →
      (f.name == "lk_tc_unfold_definition") = false → f ∈ lkSfTcEngineSccMod.fns := by
    intro f hf h1 h2
    have hown : f ∈ TypeChecker.Engine.lkTcEngineOwn_fns := by
      dsimp only [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hf)))
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨f, List.mem_filter.mpr ⟨hown, h1⟩, by simp [h2]⟩)
  have hInitMem : lk_tc_init ∈ lkSfTcEngineSccMod.fns :=
    hMemL2 (by dsimp only [lkTcStateSrc_fns]
               repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) rfl rfl
  have hClrMem : lk_tc_clear_err ∈ lkSfTcEngineSccMod.fns :=
    hMemL2 (by dsimp only [lkTcStateSrc_fns]
               repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) rfl rfl
  have hDestMem : lk_tc_destroy ∈ lkSfTcEngineSccMod.fns :=
    hMemL2 (by dsimp only [lkTcStateSrc_fns]
               repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) rfl rfl
  have hInitSem : (semL2 Γ1b).Has "lk_tc_init" lkTcInitSpec := fun xs m Q X hs =>
    api.hsem Γ1b _ _ _ xs m Q X (api.hbmono Γ1b (minFloor + stepCost) maxB (by omega)
      _ _ _ xs m Q X (api.hstep Γ1b (minFloor + stepCost) lk_tc_init
        hInitMem (by omega) (by omega) (by omega) xs m Q X
        (lk_tc_init_wp _
          (api.has_ext (List.contains_iff_mem.mp hELI) (lg_not_mem_of_cf hNLI) hLctxI1)
          xs m Q X hs)))
  have hClrAt : (semAt Γ1b (minFloor + stepCost)).Has "lk_tc_clear_err" lkTcClearErrExtCoreSpec :=
    fun xs m Q X hs => api.hstep Γ1b (minFloor + stepCost) lk_tc_clear_err
      hClrMem (by omega) (by omega) (by omega) xs m Q X
      (lk_tc_clear_err_extCore_wp _
        (api.has_ext (List.contains_iff_mem.mp hEDec) (lg_not_mem_of_cf hNDec) hDec1) xs m Q X hs)
  have hDestSem : (semL2 Γ1b).Has "lk_tc_destroy" lkTcDestroyExtCoreSpec := fun xs m Q X hs =>
    api.hsem Γ1b _ _ _ xs m Q X (api.hbmono Γ1b (minFloor + 2 * stepCost) maxB h2step
      _ _ _ xs m Q X (api.hstep Γ1b (minFloor + 2 * stepCost) lk_tc_destroy
        hDestMem (by omega) (by omega) h2step xs m Q X
        (lk_tc_destroy_extCore_wp _
          (by rwa [show minFloor + 2 * stepCost - stepCost = minFloor + stepCost by omega])
          (api.has_ext (List.contains_iff_mem.mp hELD) (lg_not_mem_of_cf hNLD) hLctxD1)
          xs m Q X hs)))
  exact ⟨hMal1, hFree1, hInc1,
    fun xs m Q _ hs => by
      dsimp only [extendSemEnv]; rw [ite_eq_left (List.contains_iff_mem.mp hInInit)]
      exact hInitSem xs m Q _ hs,
    fun xs m Q _ hs => by
      dsimp only [extendSemEnv]; rw [ite_eq_left (List.contains_iff_mem.mp hInDest)]
      exact hDestSem xs m Q _ hs⟩

end

#assert_std3 linkedCertSccTables_sem_mono_extSigs
#assert_std3 sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1
#assert_std3 sfMpzBoundLeCompiledEnv_cleanL1b_le_Γ1b
#assert_std3 sfMpzBoundLeCompiledEnv_l2Depth_le_semAt_Γ1b
#assert_std3 sfMpzBoundLe_lift_clean_externs_Γ1b
#assert_std3 sfMpzBoundLe_lowerOps_semAt_Γ1b_rawExt
#assert_std3 sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt
#assert_std3 sfV2AdBridge_extSem_has_lifecycle_Γ1b

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
