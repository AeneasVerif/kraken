/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `725/732`-Fn `sfMasterTcCbClosedEnv` + Mode-V → `sf3bAdCode` / `sfCanonΓWithNb` Bridge
(`SingleFile/UnivTcEnvBridgeBase`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
environment and `CodeSpecEnv` bridge lifting `sfMasterTcCbClosedEnv`, `sfIndCbEnv`, and
`SfStrictModeVAllClosedBundle` (with Kissat `bvSolveVerifiedBin`) directly into the real SingleFile
5-stage environments `sf3bAdCode`, `sfCanonΓ`, and `sfCanonΓWithNb`:

1. **`CodeSpecLe` Lattice & Canonical `sf3bAdCode` / `sfCanonΓWithNb` Embeddings:**
   - `CodeSpecLe`, `wpRoInd_codeSpec_lift`, `sf3bAdCodeWithNb`, `sfAdCodeSpecWithNb`,
     `sfModeVAdCodeWithNb`.
   - Unconditional embeddings of `sfBotCodeSpec` (`modeV = false` Plain), `sfModeVCodeSpec`
     (`modeV = true`), `sfCanonΨ1b`, and `sfModeVAndNbCodeSpec` (Mode-V + Kissat `bvSolve`) into
     `sf3bAdCode`, `sf3bAdCodeWithNb`, `sfAdCodeSpecWithNb`, and `sfModeVAdCodeWithNb`, plus
     `SpecMono` / `CodeSpecMono` proofs for all canonical SingleFile `CodeSpecEnv`s.
2. **`CodeSpecLe` Monotonicity of `sfFullCompiledTcEnv` & Zero-Downgrade Mode-V Certification:**
   - `sfFullCompiledTcEnv_codeSpec_mono`, `sfStrictModeVAccelSound_codeSpec_lift`.
   - `sfStrict_modeV_allClosed_sf3bAdCode_certified` (BOTH `modeV = true` AND `modeV = false`!),
     `sfStrict_modeV_allClosed_sfModeVAdCodeWithNb_certified`, and
     `sfStrict_modeV_bvSolveCb8_to_sfModeVAdCodeWithNb` (wiring
     `sfStrict_modeV_bvSolveCb8_selfClosed` + `bvSolve_universal_alignedSlabIndep` directly into
     `sfModeVAdCodeWithNb`).
3. **Unified Closed `732`-Fn `sfMasterTcIndCbClosedEnv` & Layer-2 → Layer-3a/3b Embedding:**
   - Unifies `725`-fn `sfMasterTcCbClosedEnv` and `12`-fn `sfIndCbEnv` (`7` extra `lk_sf_ind_*` +
     error helpers) into `sfMasterTcIndCbClosedEnv` with closed `Func.wpRoInd` soundness.
   - Lifts ALL `725/732` fns from `hL2 : Env.le (sfFullTcEnv Ψ sfMasterBotRemEnv) (sfCanonΓ2 ...)`
     into `sfCanonΓ3aPre`, `sfCanonΓ3bPre`, `sfCanonΓ`, and `sfCanonΓWithNb`!
4. **Callback-Table & Function-Pointer Realization (`SfAdOpsRoMatch` + `SfIndOpsRoMatch` →
   `LkTcCallbackAddrs`):**
   - Lifts all `4/4` `lk_sf_ad_{check,ensure_sort,is_prop,is_def_eq}` into `sf3bAdCode` /
     `sf3bAdCodeWithNb` and all `6/6` `lk_sf_ind_*` into `SfInd6CbSoundOps` on
     `sfIndCodeSpec (sfCanonΓ3aPre ...)` / `sfIndCodeSpec (sfCanonΓ3aPreWithNb ...)`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec (lkTcFullRecMod)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
  (lkTcAccelDispatchSpec lkTcStateLiveCertEnv lkTcStateLiveCertMod
   lkTcStateLiveCertSpecs lkTcStateLiveExtraSpecs)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti (bvSolveVerifiedBin)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
  (bvSolve_universal_alignedSlabIndep)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase (SfIndOpsRoMatch)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp (SfAdOpsRoMatch)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt (sf3bAdCode)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase (lkSfTcUnfoldDefinitionSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
  (envOr sfLowerCompiledEnv sfLowerExtraSpecs)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
  (sfUnifiedCompiledEnv sfUnifiedExtraSpecs)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
  (SfUnifiedTcCfg SfUnifiedCicMeta)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
  (sfAssemblyCoreMod sfAssemblyCoreCompiledEnv sfAssemblyCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop (sfAssemblyFullEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
  (sfAlgNatRecExtraFns sfAlgNatRecCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
  (sfAlgExprExtraFns sfAlgExprCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv
  (sfAlgLctxExtraFns sfAlgLctxCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
  (sfAlgLevelExtraFns sfAlgLevelCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
  (sfAlgAllCompiledEnv sfFullCompiledTcEnv sfFullCompiledTcMod sfFullTcEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
  (sfCbWrapperFns sfCbBaseEnv sfCbFullEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
  (sfMasterBotRemEnv sfMasterTcCbMod sfMasterTcCbClosedEnv sfFullTcEnv_bot_sound
   sfMasterTcCbEnv_sound sfFullCompiledTcEnv_sub_master sfFullTcEnv_sub_master)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpOps (sfIndCbEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop (SfInd6CbSoundOps)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase (SfStrictModeVAccelSound)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
  (SfStrictModeVAllClosedBundle sfStrict_modeV_allClosed_masterCbClosed_certified)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcEnvBridgeBase leaked arch imports: {arch.toList}"

private theorem sfIndHelper_noCallInd_b :
    lkSfIndHelperSrc_fns.all fnNoCallInd = true := by t_kernel_rfl

private theorem sfAdCb_noCallInd_b :
    lkSfAdCbSrc_fns.all fnNoCallInd = true := by t_kernel_rfl

private theorem sfIndHelper_disj_fullRec_b :
    (lkSfIndHelperSrc_fns.all fun f =>
      !(lkTcFullRecMod.fns.any fun g => g.name == f.name)) = true := by t_kernel_rfl

private theorem sfIndHelper_disj_asmCore_b :
    (lkSfIndHelperSrc_fns.all fun f =>
      !(sfAssemblyCoreMod.fns.any fun g => g.name == f.name)) = true := by t_kernel_rfl

private theorem sfIndHelper_disj_liveCert_b :
    (lkSfIndHelperSrc_fns.all fun f =>
      !(lkTcStateLiveCertMod.fns.any fun g => g.name == f.name)) = true := by t_kernel_rfl

private theorem sfIndHelper_disj_algNat_b :
    (lkSfIndHelperSrc_fns.all fun f =>
      !(sfAlgNatRecExtraFns.any fun g => g.name == f.name)) = true := by t_kernel_rfl

private theorem sfIndHelper_disj_algExpr_b :
    (lkSfIndHelperSrc_fns.all fun f =>
      !(sfAlgExprExtraFns.any fun g => g.name == f.name)) = true := by t_kernel_rfl

private theorem sfIndHelper_disj_algLctx_b :
    (lkSfIndHelperSrc_fns.all fun f =>
      !(sfAlgLctxExtraFns.any fun g => g.name == f.name)) = true := by t_kernel_rfl

private theorem sfIndHelper_disj_algLvl_b :
    (lkSfIndHelperSrc_fns.all fun f =>
      !(sfAlgLevelExtraFns.any fun g => g.name == f.name)) = true := by t_kernel_rfl

private theorem sf3aPost_disj_indHelper_b :
    (sf3aPostFns.all fun f =>
      !(lkSfIndHelperSrc_fns.any fun g => g.name == f.name)) = true := by t_kernel_rfl

private theorem sfAdCb_disj_indHelper_b :
    (lkSfAdCbSrc_fns.all fun f =>
      !(lkSfIndHelperSrc_fns.any fun g => g.name == f.name)) = true := by t_kernel_rfl

private theorem sfIndHelper_nodup_b : (lkSfIndHelperSrc_fns.map Fn.name).Nodup := by decide
private theorem sfAdCb_nodup_b : (lkSfAdCbSrc_fns.map Fn.name).Nodup := by decide

private theorem disj_of_all_not_any {fs gs : List Fn}
    (hb : (fs.all fun f => !(gs.any fun g => g.name == f.name)) = true) :
    ∀ g ∈ gs, g.name ∉ fs.map Fn.name := by
  intro g hg hmem
  obtain ⟨f, hf, hEq⟩ := List.mem_map.mp hmem
  have hall := List.all_eq_true.mp hb f hf
  have hany : (gs.any fun g0 => g0.name == f.name) = true :=
    List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hEq.symm⟩
  rw [hany] at hall; cases hall

private theorem sfIndHelper_disj_fullCompiled :
    ∀ g ∈ sfFullCompiledTcMod.fns, g.name ∉ lkSfIndHelperSrc_fns.map Fn.name := by
  intro g hg
  dsimp only [sfFullCompiledTcMod] at hg
  simp only [List.mem_append, or_assoc] at hg
  rcases hg with h1 | h2 | h3 | h4 | h5 | h6
  · exact disj_of_all_not_any sfIndHelper_disj_asmCore_b g h1
  · exact disj_of_all_not_any sfIndHelper_disj_liveCert_b g h2
  · exact disj_of_all_not_any sfIndHelper_disj_algNat_b g h3
  · exact disj_of_all_not_any sfIndHelper_disj_algExpr_b g h4
  · exact disj_of_all_not_any sfIndHelper_disj_algLctx_b g h5
  · exact disj_of_all_not_any sfIndHelper_disj_algLvl_b g h6

private theorem sfDom2_disj_of_deps {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState) :
    let dom2 := L2Mod.fns.map Fn.name ++ lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name
    EnvDomSub (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) dom2 ∧
    ∀ g ∈ dom2,
      g ∉ sf3aPostFns.map Fn.name ∧ g ∉ lkSfIndHelperSrc_fns.map Fn.name ∧
      g ∉ lkSfAdCbSrc_fns.map Fn.name := by
  have hDom1 : EnvDomSub (sfCanonΓL1 L1Mod ro) (L1Mod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa using envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := L1Mod.fns) envDomSub_bot
  have hDom1b : EnvDomSub (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro)
      (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name) := by
    unfold sfCanonΓ1b; exact envDomSub_foldFn hDom1
  have hDom2 : EnvDomSub (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (L2Mod.fns.map Fn.name ++ (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name)) := by
    unfold sfCanonΓ2; exact envDomSub_extendSem hDom1b
  refine ⟨fun g a b x m P E h => by
      simpa only [List.append_assoc] using hDom2 g a b x m P E h, fun g hg => ?_⟩
  have hnd := deps.hAllNodup
  have h1234 := (List.nodup_append.mp hnd).1
  have hg123 : g ∈ L1Mod.fns.map Fn.name ++ lkSfAccHookMod.fns.map Fn.name ++
      L2Mod.fns.map Fn.name := by
    simp only [List.mem_append] at hg ⊢
    rcases hg with (h2 | h1b) | h1
    · exact Or.inr h2
    · exact Or.inl (Or.inr h1b)
    · exact Or.inl (Or.inl h1)
  have hnin3a : g ∉ lkSfIndLayerMod.fns.map Fn.name := fun hm =>
    (List.nodup_append.mp h1234).2.2 g hg123 g hm rfl
  have hnin3b : g ∉ lkSfAdLayerMod.fns.map Fn.name := fun hm =>
    (List.nodup_append.mp hnd).2.2 g (List.mem_append_left _ hg123) g hm rfl
  have h3aEq : lkSfIndLayerMod.fns = lkSfIndHelperSrc_fns ++ sf3aPostFns := by
    dsimp only [lkSfIndLayerMod, lkSfIndLayer_fns, sf3aPostFns]; simp [List.append_assoc]
  have h3bEq : lkSfAdLayerMod.fns = lkSfAdCbSrc_fns ++ sf3bPostFns := by
    dsimp only [lkSfAdLayerMod, lkSfAdLayer_fns, sf3bPostFns]; simp [List.append_assoc]
  exact ⟨fun hm => hnin3a (by rw [h3aEq, List.map_append]; exact List.mem_append_right _ hm),
    fun hm => hnin3a (by rw [h3aEq, List.map_append]; exact List.mem_append_left _ hm),
    fun hm => hnin3b (by rw [h3bEq, List.map_append]; exact List.mem_append_left _ hm)⟩

private theorem foldFnEnv_mono_both {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hΨ : ∀ p as bs xs m Q X, Ψ₁ p as bs xs m Q X → Ψ₂ p as bs xs m Q X) :
    ∀ {fns : List Fn} {Γ₁ Γ₂ : Env}, Env.le Γ₁ Γ₂ →
      Env.le (foldFnEnv ro Ψ₁ Γ₁ fns) (foldFnEnv ro Ψ₂ Γ₂ fns)
  | [], _, _, hle => fun g a b xs m P _ h => hle g a b xs m P _ h
  | f :: fs, Γ₁, Γ₂, hle => by
    refine foldFnEnv_mono_both hΨ (fns := fs) fun g a b xs m P E h => ?_
    dsimp only [extendFnEnv] at h ⊢
    by_cases he : g = f.name
    · rw [ite_eq_left he] at h ⊢
      rcases h with ⟨rfl, rfl, hwp⟩
      exact ⟨rfl, rfl, wpRoInd_conseq (RoState.CodeExtends.refl ro) hle hΨ
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
    · rw [ite_eq_right he] at h ⊢; exact hle g a b xs m P _ h

private theorem foldFnEnv_post_mono_mem {ro : RoState} {Ψ : CodeSpecEnv} :
    ∀ {fns : List Fn} {Γ₀ : Env} {g : Sym} {as bs : List Ty},
      g ∈ fns.map Fn.name → SpecMono (foldFnEnv ro Ψ Γ₀ fns g as bs)
  | [], _, _, _, _, hm => by cases hm
  | f :: fs, Γ₀, g, as, bs, hm => by
    dsimp only [foldFnEnv]
    by_cases htl : g ∈ fs.map Fn.name
    · exact foldFnEnv_post_mono_mem htl
    · rcases List.mem_cons.mp hm with rfl | hmem
      · intro xs m Q₁ Q₂ X₁ X₂ h himp
        rw [foldFnEnv_eq_of_not_mem htl] at h ⊢
        dsimp only [extendFnEnv] at h ⊢; rw [ite_eq_left rfl] at h ⊢
        rcases h with ⟨rfl, rfl, hwp⟩
        exact ⟨rfl, rfl, wpRoInd_mono himp (fun _ _ _ _ hx => hx) _ m hwp⟩
      · exact absurd hmem htl

mutual
private theorem wpRoInd_noCallInd_change_aux {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} (hΓ : Env.le Γ₁ Γ₂) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {e₁ : Expr Val Cont rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs},
      Wf G D e₁ e₂ → exprNoCallInd e₂ = true →
      ∀ {Q : Post rs} {X : XPost} m,
        wpRoInd ro Γ₁ Ψ₁ Q X e₁ m → wpRoInd ro Γ₂ Ψ₂ Q X e₁ m := by
  intro G D e₁ e₂ hwf hno
  cases hwf with
  | let_ _ hk =>
    intro Q X m h
    exact Op.wp_mono (fun r => wpRoInd_noCallInd_change_aux hΓ (hk r (Tup.units _)) hno m) h
  | roAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩
    exact ⟨p, hp, wpRoInd_noCallInd_change_aux hΓ (hk p ()) hno m h⟩
  | fnAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩
    exact ⟨p, hp, wpRoInd_noCallInd_change_aux hΓ (hk p ()) hno m h⟩
  | load _ _ hk =>
    intro Q X m ⟨v, hv, h⟩
    exact ⟨v, hv, wpRoInd_noCallInd_change_aux hΓ (hk v ()) hno m h⟩
  | store _ _ hk =>
    intro Q X m ⟨hok, h⟩
    exact ⟨hok, wpRoInd_noCallInd_change_aux hΓ hk hno _ h⟩
  | call _ _ hk =>
    intro Q X m ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hΓ _ _ _ _ _ _ _ hG,
      fun r m' hr => wpRoInd_noCallInd_change_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callTable _ _ _ hk =>
    intro Q X m ⟨f, hfn, P, E, hG, hP, hE⟩
    exact ⟨f, hfn, P, E, hΓ _ _ _ _ _ _ _ hG,
      fun r m' hr => wpRoInd_noCallInd_change_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callInd _ _ _ => simp [exprNoCallInd] at hno
  | @stackalloc _ _ _ _ _ _ body₂ _ k₂ hbody hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno
    intro Q X m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
    exact wpRoInd_noCallInd_change_aux hΓ (hbody p () done ()) hno.1 m_all
      (h p bs hal hlen hdisj m_all hm done fun res m_out ⟨m', hm', hk'⟩ =>
        hdone res m_out ⟨m', hm',
          wpRoInd_noCallInd_change_aux hΓ (hk res (Tup.units _)) hno.2 m' hk'⟩)
  | @jnz _ _ _ _ _ t₂ _ e₂ _ ht he =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno
    intro Q X m ⟨h1, h2⟩
    exact ⟨fun c => wpRoInd_noCallInd_change_aux hΓ ht hno.1 m (h1 c),
      fun c => wpRoInd_noCallInd_change_aux hΓ he hno.2 m (h2 c)⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ h; exact h
  | @group _ _ _ _ bs₂ _ k₂ hbs hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno
    intro Q X m h Js hcl
    refine wpRoInd_noCallInd_change_aux hΓ (hk Js (Tup.units _)) hno.2 m (h Js ?_)
    rw [closedRoInd_iff] at hcl ⊢
    intro _ i xs m' hb
    exact hcl i xs m' (wpRoInd_noCallInd_blocks_aux hΓ (hbs Js (Tup.units _)) hno.1 i xs m' hb)

private theorem wpRoInd_noCallInd_blocks_aux {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} (hΓ : Env.le Γ₁ Γ₂) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {sig : List (List Ty)}
      {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      WfB G D bs₁ bs₂ → blocksNoCallInd bs₂ = true →
      ∀ {Q : Post rs} {X : XPost} {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) m,
        wpRoInd ro Γ₁ Ψ₁ Q X (bs₁.get i xs) m → wpRoInd ro Γ₂ Ψ₂ Q X (bs₁.get i xs) m := by
  intro G D sig bs₁ bs₂ hwfb hno
  cases hwfb with
  | nil => intro _ _ _ i; cases i
  | @cons _ _ _ _ _ b₂ _ bs₂' hb hbs =>
    simp only [blocksNoCallInd, Bool.and_eq_true] at hno
    intro Q X ts i xs m h
    cases i with
    | here => exact wpRoInd_noCallInd_change_aux hΓ (hb xs (Tup.units _)) hno.1 m h
    | there i' => exact wpRoInd_noCallInd_blocks_aux hΓ hbs hno.2 i' xs m h
end

private theorem func_wpRoInd_noCallInd_change {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {fn : Fn} (hΓ : Env.le Γ₁ Γ₂) (hwf : fn.Wf) (hno : fnNoCallInd fn = true)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Func.wpRoInd ro Γ₁ Ψ₁ fn.body xs m Q X) :
    Func.wpRoInd ro Γ₂ Ψ₂ fn.body xs m Q X :=
  wpRoInd_noCallInd_change_aux hΓ
    (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as)) hno m h

private theorem foldFnEnv_sublist_noCallInd_le {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {xs ys : List Fn} {Γ₁ Γ₂ : Env} {dom₁ : List Sym}
    (hsub : List.Sublist xs ys) :
    Env.le Γ₁ Γ₂ → EnvXFree Γ₁ → EnvDomSub Γ₁ dom₁ →
    (ys.map Fn.name).Nodup → (∀ nm ∈ ys.map Fn.name, nm ∉ dom₁) →
    (∀ f ∈ xs, f.Wf ∧ fnNoCallInd f = true) →
    Env.le (foldFnEnv ro Ψ₁ Γ₁ xs) (foldFnEnv ro Ψ₂ Γ₂ ys) := by
  induction hsub generalizing Γ₁ Γ₂ dom₁ with
  | slnil =>
    intro hle _ _ _ _ _ g a b vs m P _ h; exact hle g a b vs m P _ h
  | cons y hsub ih =>
    intro hle hx₁ hdom hnd hdisj hwf
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hny : y.name ∉ dom₁ := hdisj y.name List.mem_cons_self
    have hle' : Env.le Γ₁ (extendFnEnv ro Ψ₂ Γ₂ y) := fun g a b vs m P E h =>
      (extendFnEnv_eq_of_ne (fun he => hny (he ▸ hdom g a b vs m P E h))).mpr
        (hle g a b vs m P (fun _ _ _ _ => False) (hx₁ g a b vs m P E _ h))
    exact ih hle' hx₁ hdom hnd.2 (fun nm hnm => hdisj nm (List.mem_cons_of_mem _ hnm)) hwf
  | cons_cons f hsub ih =>
    intro hle _ hdom hnd hdisj hwf
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hfWf, hfNo⟩ := hwf f List.mem_cons_self
    have hle' : Env.le (extendFnEnv ro Ψ₁ Γ₁ f) (extendFnEnv ro Ψ₂ Γ₂ f) := by
      intro g a b vs m P E h; dsimp only [extendFnEnv] at h ⊢
      by_cases he : g = f.name
      · rw [ite_eq_left he] at h ⊢; rcases h with ⟨rfl, rfl, hwp⟩
        exact ⟨rfl, rfl, func_wpRoInd_noCallInd_change hle hfWf hfNo hwp⟩
      · rw [ite_eq_right he] at h ⊢; exact hle g a b vs m P _ h
    exact ih hle' (extendFnEnv_xFree ro Ψ₁ Γ₁ f) (envDomSub_extendFn hdom) hnd.2
      (fun nm hnm hm => (List.mem_cons.mp hm).elim (fun he => hnd.1 (he ▸ hnm))
        (hdisj nm (List.mem_cons_of_mem _ hnm)))
      (fun g hg => hwf g (List.mem_cons_of_mem _ hg))

private theorem foldFnEnv_mem_sound_b {ro : RoState} {Ψ : CodeSpecEnv} :
    ∀ {fns : List Fn} {Γ₀ : Env} {dom : List Sym},
      EnvXFree Γ₀ → EnvDomSub Γ₀ dom →
      (fns.map Fn.name).Nodup → (∀ nm ∈ fns.map Fn.name, nm ∉ dom) →
      ∀ nm as bs xs m Q X,
        nm ∈ fns.map Fn.name →
        foldFnEnv ro Ψ Γ₀ fns nm as bs xs m Q X →
        ∃ f ∈ fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (foldFnEnv ro Ψ Γ₀ fns) Ψ f.body (has ▸ xs) m
            (fun r m' => Q (hrs ▸ r) m') X
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _ => nomatch hmem
  | f0 :: fs, Γ₀, dom, hx, hdom, hnd, hdisj, nm, as, bs, xs, m, Q, X, hmem, hF => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnot0 : f0.name ∉ dom := hdisj f0.name List.mem_cons_self
    have hdisjFs : ∀ x ∈ fs.map Fn.name, x ∉ f0.name :: dom := fun x hxM hm =>
      (List.mem_cons.mp hm).elim (fun he => hnd.1 (he ▸ hxM))
        (hdisj x (List.mem_cons_of_mem _ hxM))
    by_cases hnm : nm = f0.name
    · subst hnm
      rw [foldFnEnv, foldFnEnv_eq_of_not_mem hnd.1] at hF
      dsimp only [extendFnEnv] at hF; rw [ite_eq_left rfl] at hF
      rcases hF with ⟨ha, hr, hwp⟩; subst ha; subst hr
      have hle1 := extendFnEnv_le_of_not_mem (ro := ro) (Ψ := Ψ) hx hdom hnot0
      have hle2 := foldFnEnv_le (ro := ro) (Ψ := Ψ) (extendFnEnv_xFree ro Ψ Γ₀ f0)
        (envDomSub_extendFn hdom) hnd.2 hdisjFs
      refine ⟨f0, List.mem_cons_self, rfl, rfl, rfl,
        wpRoInd_conseq (RoState.CodeExtends.refl ro)
          (fun g a b y m' P' E' hg => hle2 g a b y m' P' E' (hle1 g a b y m' P' E' hg))
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq)
          (fun _ _ _ _ hf => False.elim hf) _ m hwp⟩
    · simp only [List.map_cons, List.mem_cons] at hmem
      obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
        foldFnEnv_mem_sound_b (extendFnEnv_xFree ro Ψ Γ₀ f0) (envDomSub_extendFn hdom)
          hnd.2 hdisjFs nm as bs xs m Q X (hmem.resolve_left hnm) hF
      exact ⟨f, List.mem_cons_of_mem _ hf, hfn, has, hrs, hwp⟩

private theorem sfCbIndPrefix_sublist :
    List.Sublist
      [ lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc
      , lk_sf_ind_is_def_eq ]
      lkSfIndHelperSrc_fns := by
  have heq : lkSfIndHelperSrc_fns =
      [ lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err
      , lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc
      , lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort
      , lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq ] := rfl
  rw [heq]
  exact .cons_cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
    (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ .slnil)))))))))))

private theorem sfCanonΓ2_xFree_b {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) :
    EnvXFree (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
  fun _ _ _ _ _ _ _ _ h => h

private theorem sfCbFold_le_sfCanonΓ3bPre_gen {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hL2 : Env.le Γ₀ (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)) :
    Env.le (foldFnEnv ro Ψ (fun g a b x m P _ => Γ₀ g a b x m P (fun _ _ _ _ => False))
        sfCbWrapperFns)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
  let Γbase : Env := fun g a b x m P _ => Γ₀ g a b x m P (fun _ _ _ _ => False)
  let pre5 : List Fn :=
    [ lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc
    , lk_sf_ind_is_def_eq ]
  obtain ⟨hDom2, hDisj2⟩ := sfDom2_disj_of_deps deps modeV ro
  have hDomBase : EnvDomSub Γbase
      (L2Mod.fns.map Fn.name ++ lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name) :=
    fun g a b x m P _ hg => hDom2 g a b x m P _ (hL2 g a b x m P _ hg)
  have hL2Base : Env.le Γbase (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
    fun g a b x m P E hg =>
      sfCanonΓ2_xFree_b modeV ro g a b x m P (fun _ _ _ _ => False) E
        (hL2 g a b x m P (fun _ _ _ _ => False) hg)
  have hPre5 : Env.le (foldFnEnv ro Ψ Γbase pre5)
      (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3aPre
    exact foldFnEnv_sublist_noCallInd_le sfCbIndPrefix_sublist
      hL2Base (fun _ _ _ _ _ _ _ _ h => h) hDomBase sfIndHelper_nodup_b
      (fun nm hnm hm => (hDisj2 nm hm).2.1 hnm)
      (fun f hf =>
        let hfH := sfCbIndPrefix_sublist.subset hf
        ⟨lkSfIndHelperSrc_fns_wf f hfH, List.all_eq_true.mp sfIndHelper_noCallInd_b f hfH⟩)
  have hDomPre5 : EnvDomSub (foldFnEnv ro Ψ Γbase pre5)
      (pre5.map Fn.name ++
        (L2Mod.fns.map Fn.name ++ lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name)) :=
    envDomSub_foldFn hDomBase
  have hPre5To3a : Env.le (foldFnEnv ro Ψ Γbase pre5)
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    intro g a b x m P E hg
    have hnin3aP : g ∉ sf3aPostFns.map Fn.name := by
      rcases List.mem_append.mp (hDomPre5 g a b x m P E hg) with h1 | h2
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h1
        exact disj_of_all_not_any sf3aPost_disj_indHelper_b f (sfCbIndPrefix_sublist.subset hf)
      · exact (hDisj2 g h2).1
    unfold sfCanonΓ3a; rw [foldFnEnv_eq_of_not_mem hnin3aP]
    exact hPre5 g a b x m P _ hg
  have hDisjAd : ∀ nm ∈ lkSfAdCbSrc_fns.map Fn.name,
      nm ∉ pre5.map Fn.name ++
        (L2Mod.fns.map Fn.name ++ lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name) := by
    intro nm hnm hm
    rcases List.mem_append.mp hm with h1 | h2
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h1
      exact disj_of_all_not_any sfAdCb_disj_indHelper_b f (sfCbIndPrefix_sublist.subset hf) hnm
    · exact (hDisj2 nm h2).2.2 hnm
  have hSplit : sfCbWrapperFns = pre5 ++ lkSfAdCbSrc_fns := rfl
  unfold sfCanonΓ3bPre
  rw [hSplit, foldFnEnv_append ro Ψ (Γ₀ := Γbase) (fun _ _ _ _ _ _ _ _ hx => hx)]
  exact foldFnEnv_sublist_noCallInd_le (List.Sublist.refl _) hPre5To3a
    (foldFnEnv_xFree _ _ _ _) hDomPre5 sfAdCb_nodup_b
    hDisjAd (fun f hf => ⟨lkSfAdCbSrc_fns_wf f hf, List.all_eq_true.mp sfAdCb_noCallInd_b f hf⟩)

/-! ## 1. `CodeSpecLe` Lattice & Canonical `sf3bAdCode` / `sfCanonΓWithNb` Embeddings -/

public section

/-- Pointwise refinement on indirect-call `CodeSpecEnv`s (`Ψ₁ ≤ Ψ₂`). -/
@[expose] def CodeSpecLe (Ψ₁ Ψ₂ : CodeSpecEnv) : Prop :=
  ∀ p as bs xs m Q X, Ψ₁ p as bs xs m Q X → Ψ₂ p as bs xs m Q X

theorem CodeSpecLe.refl (Ψ : CodeSpecEnv) : CodeSpecLe Ψ Ψ :=
  fun _ _ _ _ _ _ _ h => h

theorem CodeSpecLe.trans {Ψ₁ Ψ₂ Ψ₃ : CodeSpecEnv}
    (h12 : CodeSpecLe Ψ₁ Ψ₂) (h23 : CodeSpecLe Ψ₂ Ψ₃) : CodeSpecLe Ψ₁ Ψ₃ :=
  fun p as bs xs m Q X h => h23 p as bs xs m Q X (h12 p as bs xs m Q X h)

theorem CodeSpecLe.of_bot (Ψ : CodeSpecEnv) : CodeSpecLe sfBotCodeSpec Ψ :=
  fun _ _ _ _ _ _ _ h => False.elim h

theorem CodeSpecLe.union_left (Ψ₁ Ψ₂ : CodeSpecEnv) :
    CodeSpecLe Ψ₁ (sfUnionCodeSpec Ψ₁ Ψ₂) :=
  fun _ _ _ _ _ _ _ h => Or.inl h

theorem CodeSpecLe.union_right (Ψ₁ Ψ₂ : CodeSpecEnv) :
    CodeSpecLe Ψ₂ (sfUnionCodeSpec Ψ₁ Ψ₂) :=
  fun _ _ _ _ _ _ _ h => Or.inr h

theorem CodeSpecLe.union_mono {Ψ₁ Ψ₁' Ψ₂ Ψ₂' : CodeSpecEnv}
    (h1 : CodeSpecLe Ψ₁ Ψ₁') (h2 : CodeSpecLe Ψ₂ Ψ₂') :
    CodeSpecLe (sfUnionCodeSpec Ψ₁ Ψ₂) (sfUnionCodeSpec Ψ₁' Ψ₂') :=
  fun p as bs xs m Q X h => h.elim (fun a => Or.inl (h1 p as bs xs m Q X a))
    (fun b => Or.inr (h2 p as bs xs m Q X b))

theorem wpRoInd_codeSpec_lift {ro : RoState} {Γ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hLe : CodeSpecLe Ψ₁ Ψ₂) {as rs : List Ty} {body : Func as rs}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wpRoInd ro Γ Ψ₁ body xs m Q X) :
    Func.wpRoInd ro Γ Ψ₂ body xs m Q X :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ hg => hg) hLe
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m h

theorem codeSpec_conforms_lift {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hΓ : EnvSub Γ₁ Γ₂) (hΨ : CodeSpecLe Ψ₁ Ψ₂)
    (hcs : CodeSpec.Conforms ro Γ₂ Ψ₁) :
    CodeSpec.Conforms ro Γ₁ Ψ₂ :=
  fun f p hp as bs xs m Q X h =>
    hΨ p as bs xs m Q X (hcs f p hp as bs xs m Q X (hΓ f as bs xs m Q X h))

theorem specMono_to_codeSpecMono {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) : CodeSpecMono Ψ :=
  fun p as bs xs m Q₁ Q₂ h himp => hΨM p as bs xs m Q₁ Q₂ _ _ h himp

theorem specMono_of_union {Ψ₁ Ψ₂ : CodeSpecEnv}
    (h1 : ∀ p as bs, SpecMono (Ψ₁ p as bs)) (h2 : ∀ p as bs, SpecMono (Ψ₂ p as bs)) :
    ∀ p as bs, SpecMono (sfUnionCodeSpec Ψ₁ Ψ₂ p as bs) :=
  fun p as bs xs m Q₁ Q₂ X₁ X₂ h himp =>
    h.elim (fun a => Or.inl (h1 p as bs xs m Q₁ Q₂ X₁ X₂ a himp))
      (fun b => Or.inr (h2 p as bs xs m Q₁ Q₂ X₁ X₂ b himp))

/-- Pass-2 `NativeBin` Layer-3b `sfAdCodeSpec` over `sfCanonΓ3bPreWithNb`. -/
abbrev sf3bAdCodeWithNb (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (bins : List VerifiedNativeBin) (ro : RoState) : CodeSpecEnv :=
  sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
    (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro

/-- Full Pass-2 `NativeBin` `sfAdCodeSpec` over `sfCanonΓWithNb`. -/
abbrev sfAdCodeSpecWithNb (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (bins : List VerifiedNativeBin) (ro : RoState) : CodeSpecEnv :=
  sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
    (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro

/-- Combined Mode-V + `NativeBin` (`lk_sf_ad_*`, `lk_sf_ad_add_inductive`,
`lk_sf_corevm_exec_cb`, `lk_sf_mode_v_cb`, AND `lk_sf_native_bin_cb`) indirect-call environment
for Pass-2 `sfCanonΓWithNb`! -/
abbrev sfModeVAdCodeWithNb (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (bins : List VerifiedNativeBin) (ro : RoState) : CodeSpecEnv :=
  sfUnionCodeSpec
    (sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
    (sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r bins) ro)

/-- `sfCanonΓ3aPre` monotonicity into Pass-2 `sfCanonΓ3aPreWithNb`. -/
theorem sfCanonΓ3aPre_le_withNb {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) (ro : RoState) :
    Env.le (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
  have h1b : Env.le (sfCanonΓ1b L1Mod L2PlainMod semL2Plain true ro)
      (sfCanonΓ1bWithNb L1Mod L2PlainMod semL2Plain bins ro) := by
    unfold sfCanonΓ1b sfCanonΓ1bWithNb
    exact foldFnEnv_mono_both (fun _ _ _ _ _ _ _ h => Or.inl h) (fun _ _ _ _ _ _ _ h => h)
  have h2 : Env.le (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sfCanonΓ2WithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
    intro g a b xs m P _ h
    unfold sfCanonΓ2 extendSemEnv at h; unfold sfCanonΓ2WithNb extendSemEnv
    by_cases hm : g ∈ L2Mod.fns.map Fn.name
    · rw [ite_eq_left hm] at h ⊢; exact deps.hSemMono _ _ h1b g a b xs m P _ h
    · rw [ite_eq_right hm] at h ⊢; exact h1b g a b xs m P _ h
  unfold sfCanonΓ3aPre sfCanonΓ3aPreWithNb
  exact foldFnEnv_mono_both (fun _ _ _ _ _ _ _ h => h) h2

/-- `sfCanonΓ3a` monotonicity into Pass-2 `sfCanonΓ3aWithNb`. -/
theorem sfCanonΓ3a_le_withNb {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) (ro : RoState) :
    Env.le (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sfCanonΓ3aWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
  have h3ap := sfCanonΓ3aPre_le_withNb deps bins ro
  unfold sfCanonΓ3a sfCanonΓ3aWithNb
  exact foldFnEnv_mono_both
    (fun _ _ _ _ _ _ _ ⟨f, hf, ha, hb, hca, hΓ⟩ => ⟨f, hf, ha, hb, hca, h3ap _ _ _ _ _ _ _ hΓ⟩)
    h3ap

/-- `sfCanonΓ3bPre` monotonicity into Pass-2 `sfCanonΓ3bPreWithNb`. -/
theorem sfCanonΓ3bPre_le_withNb {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) (ro : RoState) :
    Env.le (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
  unfold sfCanonΓ3bPre sfCanonΓ3bPreWithNb
  exact foldFnEnv_mono_both (fun _ _ _ _ _ _ _ h => h) (sfCanonΓ3a_le_withNb deps bins ro)

/-- `sfBotCodeSpec` embeds into `sf3bAdCode` for BOTH Plain (`modeV = false`) AND Mode-V
(`modeV = true`). -/
theorem sfBotCodeSpec_le_sf3bAdCode (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (modeV : Bool) (ro : RoState) :
    CodeSpecLe sfBotCodeSpec (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
  CodeSpecLe.of_bot _

/-- `sfModeVCodeSpec` (`lk_sf_mode_v_cb`) sits directly in Branch 4 of `sf3bAdCode` for ANY
`modeV : Bool`. -/
theorem sfModeVCodeSpec_le_sf3bAdCode (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (modeV : Bool) (ro : RoState) :
    CodeSpecLe (sfModeVCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain) ro)
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
  fun _ _ _ _ _ _ _ h => Or.inr (Or.inr (Or.inr h))

/-- Unified Layer-1b `sfCanonΨ1b` embeds unconditionally into `sf3bAdCode ... modeV ro`! -/
theorem sfCanonΨ1b_le_sf3bAdCode (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (modeV : Bool) (ro : RoState) :
    CodeSpecLe (sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro)
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
  cases modeV
  · exact sfBotCodeSpec_le_sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 false ro
  · exact sfModeVCodeSpec_le_sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro

private theorem sfAdCodeSpec_mono_env {Γplain Γ₁ Γ₂ : RoState → Env} {ro : RoState}
    (hle : Env.le (Γ₁ ro) (Γ₂ ro)) :
    CodeSpecLe (sfAdCodeSpec Γplain Γ₁ ro) (sfAdCodeSpec Γplain Γ₂ ro) := by
  intro p as bs xs m Q X h
  rcases h with ⟨f, hf, ha, hb, hca, hΓ⟩ | (⟨ha, hb, hca, hΓ⟩ | (⟨ha, hb, hca, hΓ⟩ | hMv))
  · exact Or.inl ⟨f, hf, ha, hb, hca, hle _ _ _ _ _ _ _ hΓ⟩
  · exact Or.inr (Or.inl ⟨ha, hb, hca, hle _ _ _ _ _ _ _ hΓ⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hca, hle _ _ _ _ _ _ _ hΓ⟩))
  · exact Or.inr (Or.inr (Or.inr hMv))

/-- Mode-V `sf3bAdCode ... true ro` embeds directly into Pass-2 `sf3bAdCodeWithNb ... bins ro`. -/
theorem sf3bAdCode_le_sf3bAdCodeWithNb {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) (ro : RoState) :
    CodeSpecLe (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) :=
  sfAdCodeSpec_mono_env (sfCanonΓ3bPre_le_withNb deps bins ro)

theorem sf3bAdCode_le_sfModeVAdCodeWithNb {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) (ro : RoState) :
    CodeSpecLe (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) :=
  (sf3bAdCode_le_sf3bAdCodeWithNb deps bins ro).trans (CodeSpecLe.union_left _ _)

theorem sfModeVAndNbCodeSpec_le_sfModeVAdCodeWithNb (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (bins : List VerifiedNativeBin) (ro : RoState) :
    CodeSpecLe
      (sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r bins) ro)
      (sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) :=
  CodeSpecLe.union_right _ _

theorem sfBotCodeSpec_specMono : ∀ p as bs, SpecMono (sfBotCodeSpec p as bs) :=
  fun _ _ _ _ _ _ _ _ _ h _ => False.elim h

theorem sfModeVCodeSpec_specMono (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) :
    ∀ p as bs,
      SpecMono (sfModeVCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain) ro p as bs) := by
  intro p as bs xs m Q₁ Q₂ X₁ X₂ ⟨ha, hb, hca, hΓ⟩ himp
  subst ha; subst hb
  exact ⟨rfl, rfl, hca, foldFnEnv_post_mono_mem
    (by decide : "lk_sf_mode_v_cb" ∈ lkSfModeVSrc_fns.map Fn.name) xs m Q₁ Q₂ X₁ X₂ hΓ himp⟩

theorem sfModeVAndNbCodeSpec_specMono (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (bins : List VerifiedNativeBin) (ro : RoState) :
    ∀ p as bs, SpecMono (sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r bins) ro p as bs) := by
  intro p as bs xs m Q₁ Q₂ X₁ X₂ h himp
  rcases h with hMv | ⟨hca, ha, hb, hNb⟩
  · exact Or.inl
      (sfModeVCodeSpec_specMono L1Mod L2PlainMod semL2Plain ro p as bs xs m Q₁ Q₂ X₁ X₂ hMv himp)
  · subst ha; subst hb
    exact Or.inr ⟨hca, rfl, rfl, foldFnEnv_post_mono_mem
      (by decide : "lk_sf_native_bin_cb" ∈ lkSfNativeBinMod.fns.map Fn.name)
      xs m Q₁ Q₂ X₁ X₂ hNb himp⟩

theorem sfIndCodeSpec_specMono (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) :
    ∀ p as bs, SpecMono
      (sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro p as bs) := by
  intro p as bs xs m Q₁ Q₂ X₁ X₂ ⟨f, hf, ha, hb, hca, hΓ⟩ himp
  subst ha; subst hb
  have hsub : ∀ g ∈ sfIndCbFns, g.name ∈ lkSfIndHelperSrc_fns.map Fn.name := by decide
  exact ⟨f, hf, rfl, rfl, hca, foldFnEnv_post_mono_mem (hsub f hf) xs m Q₁ Q₂ X₁ X₂ hΓ himp⟩

theorem sfIndCodeSpecWithNb_specMono (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (bins : List VerifiedNativeBin) (ro : RoState) :
    ∀ p as bs, SpecMono (sfIndCodeSpec
      (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro p as bs) := by
  intro p as bs xs m Q₁ Q₂ X₁ X₂ ⟨f, hf, ha, hb, hca, hΓ⟩ himp
  subst ha; subst hb
  have hsub : ∀ g ∈ sfIndCbFns, g.name ∈ lkSfIndHelperSrc_fns.map Fn.name := by decide
  exact ⟨f, hf, rfl, rfl, hca, foldFnEnv_post_mono_mem (hsub f hf) xs m Q₁ Q₂ X₁ X₂ hΓ himp⟩

private theorem sfCanonΓ3bPre_corevm_mono_aux {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name) :
    "lk_sf_corevm_exec_cb" ∉ lkSfAccHookMod.fns.map Fn.name ∧
    "lk_sf_corevm_exec_cb" ∉ L2Mod.fns.map Fn.name ∧
    "lk_sf_corevm_exec_cb" ∉ lkSfIndHelperSrc_fns.map Fn.name ∧
    "lk_sf_corevm_exec_cb" ∉ sf3aPostFns.map Fn.name ∧
    "lk_sf_corevm_exec_cb" ∉ lkSfAdCbSrc_fns.map Fn.name := by
  have hnd := deps.hAllNodup
  have h1234 := (List.nodup_append.mp hnd).1
  have h123 := (List.nodup_append.mp h1234).1
  have h12 := (List.nodup_append.mp h123).1
  have hnin3a : "lk_sf_corevm_exec_cb" ∉ lkSfIndLayerMod.fns.map Fn.name := fun hm =>
    (List.nodup_append.mp h1234).2.2 _
      (List.mem_append_left _ (List.mem_append_left _ hCoreVm)) _ hm rfl
  refine ⟨fun hm => (List.nodup_append.mp h12).2.2 _ hCoreVm _ hm rfl,
    fun hm => (List.nodup_append.mp h123).2.2 _ (List.mem_append_left _ hCoreVm) _ hm rfl,
    by decide,
    fun hm => hnin3a (by
      have heq : lkSfIndLayerMod.fns = lkSfIndHelperSrc_fns ++ sf3aPostFns := by
        dsimp only [lkSfIndLayerMod, lkSfIndLayer_fns, sf3aPostFns]; simp [List.append_assoc]
      rw [heq, List.map_append]; exact List.mem_append_right _ hm),
    by decide⟩

theorem sf3bAdCode_specMono {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name) :
    ∀ p as bs, SpecMono (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro p as bs) := by
  intro p as bs xs m Q₁ Q₂ X₁ X₂ h himp
  rcases h with ⟨f, hf, ha, hb, hca, hΓ⟩ | (⟨ha, hb, hca, hΓ⟩ | (⟨ha, hb, hca, hΓ⟩ | hMv))
  · subst ha; subst hb
    exact Or.inl ⟨f, hf, rfl, rfl, hca,
      foldFnEnv_post_mono_mem (List.mem_map_of_mem hf) xs m Q₁ Q₂ X₁ X₂ hΓ himp⟩
  · subst ha; subst hb
    have hmem : "lk_sf_ad_add_inductive" ∈ sf3aPostFns.map Fn.name := by
      dsimp only [sf3aPostFns]; rw [List.map_append]; exact List.mem_append_right _ (by decide)
    refine Or.inr (Or.inl ⟨rfl, rfl, hca, ?_⟩)
    unfold sfCanonΓ3bPre at hΓ ⊢
    rw [foldFnEnv_eq_of_not_mem
        (by decide : "lk_sf_ad_add_inductive" ∉ lkSfAdCbSrc_fns.map Fn.name)]
      at hΓ ⊢
    exact foldFnEnv_post_mono_mem hmem xs m Q₁ Q₂ _ _ hΓ himp
  · subst ha; subst hb
    obtain ⟨h1b, h2, h3aH, h3aP, h3bp⟩ := sfCanonΓ3bPre_corevm_mono_aux deps hCoreVm
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hca, ?_⟩))
    unfold sfCanonΓ3bPre sfCanonΓ3a sfCanonΓ3aPre sfCanonΓ2 extendSemEnv sfCanonΓ1b at hΓ ⊢
    rw [foldFnEnv_eq_of_not_mem h3bp, foldFnEnv_eq_of_not_mem h3aP,
      foldFnEnv_eq_of_not_mem h3aH, ite_eq_right h2, foldFnEnv_eq_of_not_mem h1b] at hΓ ⊢
    exact foldFnEnv_post_mono_mem hCoreVm xs m Q₁ Q₂ _ _ hΓ himp
  · exact Or.inr (Or.inr (Or.inr
      (sfModeVCodeSpec_specMono L1Mod L2PlainMod semL2Plain ro p as bs xs m Q₁ Q₂ X₁ X₂ hMv himp)))

theorem sf3bAdCodeWithNb_specMono {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name) :
    ∀ p as bs,
      SpecMono (sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro p as bs) := by
  intro p as bs xs m Q₁ Q₂ X₁ X₂ h himp
  rcases h with ⟨f, hf, ha, hb, hca, hΓ⟩ | (⟨ha, hb, hca, hΓ⟩ | (⟨ha, hb, hca, hΓ⟩ | hMv))
  · subst ha; subst hb
    exact Or.inl ⟨f, hf, rfl, rfl, hca,
      foldFnEnv_post_mono_mem (List.mem_map_of_mem hf) xs m Q₁ Q₂ X₁ X₂ hΓ himp⟩
  · subst ha; subst hb
    have hmem : "lk_sf_ad_add_inductive" ∈ sf3aPostFns.map Fn.name := by
      dsimp only [sf3aPostFns]; rw [List.map_append]; exact List.mem_append_right _ (by decide)
    refine Or.inr (Or.inl ⟨rfl, rfl, hca, ?_⟩)
    unfold sfCanonΓ3bPreWithNb at hΓ ⊢
    rw [foldFnEnv_eq_of_not_mem
        (by decide : "lk_sf_ad_add_inductive" ∉ lkSfAdCbSrc_fns.map Fn.name)]
      at hΓ ⊢
    exact foldFnEnv_post_mono_mem hmem xs m Q₁ Q₂ _ _ hΓ himp
  · subst ha; subst hb
    obtain ⟨h1b, h2, h3aH, h3aP, h3bp⟩ := sfCanonΓ3bPre_corevm_mono_aux deps hCoreVm
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hca, ?_⟩))
    unfold sfCanonΓ3bPreWithNb sfCanonΓ3aWithNb sfCanonΓ3aPreWithNb sfCanonΓ2WithNb extendSemEnv
      sfCanonΓ1bWithNb at hΓ ⊢
    rw [foldFnEnv_eq_of_not_mem h3bp, foldFnEnv_eq_of_not_mem h3aP,
      foldFnEnv_eq_of_not_mem h3aH, ite_eq_right h2, foldFnEnv_eq_of_not_mem h1b] at hΓ ⊢
    exact foldFnEnv_post_mono_mem hCoreVm xs m Q₁ Q₂ _ _ hΓ himp
  · exact Or.inr (Or.inr (Or.inr
      (sfModeVCodeSpec_specMono L1Mod L2PlainMod semL2Plain ro p as bs xs m Q₁ Q₂ X₁ X₂ hMv himp)))

theorem sfModeVAdCodeWithNb_specMono {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name) :
    ∀ p as bs,
      SpecMono (sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro p as bs) :=
  specMono_of_union (sf3bAdCodeWithNb_specMono deps bins ro hCoreVm)
    (sfModeVAndNbCodeSpec_specMono L1Mod L2PlainMod semL2Plain bins ro)

/-! ## 2. `CodeSpecLe` Monotonicity of `sfFullCompiledTcEnv` & Zero-Downgrade Mode-V Lifting -/

theorem lkCpp0TryReduceAccelSpecGen_codeSpec_mono {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hLe : CodeSpecLe Ψ₁ Ψ₂) (decS : Spec [i64, i64] [i32])
    {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lkCpp0TryReduceAccelSpecGen Ψ₁ decS xs m Q X) :
    lkCpp0TryReduceAccelSpecGen Ψ₂ decS xs m Q X := by
  rcases xs with ⟨rt, ctx, hooks, e, ⟨⟩⟩
  dsimp only [lkCpp0TryReduceAccelSpecGen] at h ⊢
  split
  · next hc => rw [ite_eq_left hc] at h; exact h
  · next hc =>
    rw [ite_eq_right hc] at h
    rcases h with ⟨cb, cbCtx, inH, wpM, hi, mi, rj, R, hmH, h1⟩
    refine ⟨cb, cbCtx, inH, wpM, hi, mi, rj, R, hmH, ?_⟩
    split
    · next hc => rw [ite_eq_left hc] at h1; exact h1
    · next hc =>
      rw [ite_eq_right hc] at h1
      split
      · next hc => rw [ite_eq_left hc] at h1; exact h1
      · next hc =>
        rw [ite_eq_right hc] at h1
        rcases h1 with ⟨eHdr, Re, hmE, h2⟩; refine ⟨eHdr, Re, hmE, ?_⟩
        split
        · next hc => rw [ite_eq_left hc] at h2; exact h2
        · next hc =>
          rw [ite_eq_right hc] at h2
          rcases h2 with ⟨eData, hED, h3⟩; refine ⟨eData, hED, ?_⟩
          split
          · next hc => rw [ite_eq_left hc] at h3; exact h3
          · next hc =>
            rw [ite_eq_right hc] at h3
            rcases h3 with ⟨argPtr, Ra, hmA, h4⟩; refine ⟨argPtr, Ra, hmA, ?_⟩
            split
            · next hc => rw [ite_eq_left hc] at h4; exact h4
            · next hc =>
              rw [ite_eq_right hc] at h4
              rcases h4 with ⟨aHdr, aData, hAD, h5⟩; refine ⟨aHdr, aData, hAD, ?_⟩
              split
              · next hc => rw [ite_eq_left hc] at h5; exact h5
              · next hc =>
                rw [ite_eq_right hc] at h5
                exact fun m1 hm1 =>
                  hLe cb [i64, i64, i64, i64] [i64] (rt, ctx, e, cbCtx, ()) m1 _ _ (h5 m1 hm1)

theorem lkCpp0TryReduceAccelGatedSpec_codeSpec_mono {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hLe : CodeSpecLe Ψ₁ Ψ₂)
    {xs : Tup Val [i64, i64, i64, i64, i32]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lkCpp0TryReduceAccelGatedSpec Ψ₁ xs m Q X) :
    lkCpp0TryReduceAccelGatedSpec Ψ₂ xs m Q X := by
  rcases xs with ⟨rt, ctx, hooks, e, flags, ⟨⟩⟩
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen] at h ⊢
  split
  · next hc => rw [ite_eq_left hc] at h; exact h
  · next hc => rw [ite_eq_right hc] at h; exact lkCpp0TryReduceAccelSpecGen_codeSpec_mono hLe _ h

theorem lkTcAccelDispatchSpec_codeSpec_mono {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hLe : CodeSpecLe Ψ₁ Ψ₂)
    {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lkTcAccelDispatchSpec Ψ₁ xs m Q X) :
    lkTcAccelDispatchSpec Ψ₂ xs m Q X := by
  rcases xs with ⟨tc, e, ⟨⟩⟩
  dsimp only [lkTcAccelDispatchSpec] at h ⊢
  rcases h with ⟨hooks, Rh0, hm0, h1⟩; refine ⟨hooks, Rh0, hm0, ?_⟩
  split
  · next hc => rw [ite_eq_left hc] at h1; exact h1
  · next hc =>
    rw [ite_eq_right hc] at h1
    rcases h1 with ⟨cb, cbCtx, inH, wpM, hi, mi, rj, Rh, hmH, h2⟩
    refine ⟨cb, cbCtx, inH, wpM, hi, mi, rj, Rh, hmH, ?_⟩
    split
    · next hc => rw [ite_eq_left hc] at h2; exact h2
    · next hc =>
      rw [ite_eq_right hc] at h2
      split
      · next hc => rw [ite_eq_left hc] at h2; exact h2
      · next hc =>
        rw [ite_eq_right hc] at h2
        rcases h2 with ⟨eHdr, Re, hmE, h3⟩; refine ⟨eHdr, Re, hmE, ?_⟩
        split
        · next hc => rw [ite_eq_left hc] at h3; exact h3
        · next hc =>
          rw [ite_eq_right hc] at h3
          rcases h3 with ⟨eData, hED, h4⟩; refine ⟨eData, hED, ?_⟩
          split
          · next hc => rw [ite_eq_left hc] at h4; exact h4
          · next hc =>
            rw [ite_eq_right hc] at h4
            rcases h4 with ⟨st, rt, Rst, hmSt, regs, live, Rm, hmM, hq⟩
            refine ⟨st, rt, Rst, hmSt, regs, live, Rm, hmM, fun raw m1 hp => ?_⟩
            have h5 := hq raw m1 hp
            dsimp only at h5 ⊢
            split
            · next hc => rw [ite_eq_left hc] at h5; exact h5
            · next hc =>
              rw [ite_eq_right hc] at h5
              rcases h5 with ⟨envP, fuel0, R1, h6⟩; refine ⟨envP, fuel0, R1, ?_⟩
              split
              · next hc =>
                rw [ite_eq_left hc] at h6
                exact ⟨h6.1, fun m2 hm2 =>
                  lkCpp0TryReduceAccelGatedSpec_codeSpec_mono hLe (h6.2 m2 hm2)⟩
              · next hc =>
                rw [ite_eq_right hc] at h6
                rcases h6 with ⟨envVer, hm1, hWr⟩
                exact ⟨envVer, hm1, fun m2 hm2 =>
                  lkCpp0TryReduceAccelGatedSpec_codeSpec_mono hLe (hWr m2 hm2)⟩

theorem lkSfTcUnfoldDefinitionSpec_accel_mono
    {S1 S2 SApp SCore : Spec [i64, i64] [i64]} {SDec : Spec [i64, i64] [i32]}
    (hA : ∀ xs m Q X, S1 xs m Q X → S2 xs m Q X)
    {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lkSfTcUnfoldDefinitionSpec S1 SApp SCore SDec xs m Q X) :
    lkSfTcUnfoldDefinitionSpec S2 SApp SCore SDec xs m Q X := by
  rcases xs with ⟨tc, e, ⟨⟩⟩
  dsimp only [lkSfTcUnfoldDefinitionSpec] at h ⊢
  rcases h with ⟨st, rt, hooks, R0, hm0, h1⟩
  refine ⟨st, rt, hooks, R0, hm0, ?_⟩
  split
  · next hc => rw [ite_eq_left hc] at h1; exact h1
  · next hc => rw [ite_eq_right hc] at h1; exact hA _ _ _ _ h1

private inductive ListRel {α : Type _} (R : α → α → Prop) : List α → List α → Prop
  | nil : ListRel R [] []
  | cons {a b : α} {xs ys : List α} : R a b → ListRel R xs ys → ListRel R (a :: xs) (b :: ys)

private theorem ofTable_mono_pointwise :
    ∀ {t1 t2 : List SpecEntry},
      ListRel (fun e1 e2 =>
        e1.name = e2.name ∧ e1.as = e2.as ∧ e1.rs = e2.rs ∧ e1.noExit = e2.noExit ∧
        ∀ (has : e1.as = e2.as) (hrs : e1.rs = e2.rs) xs m Q X,
          e1.spec xs m Q X → e2.spec (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) t1 t2 →
      EnvSub (Env.ofTable t1) (Env.ofTable t2)
  | [], [], .nil => fun _ _ _ _ _ _ _ h => False.elim h
  | e1 :: t1, e2 :: t2, .cons he ht => by
    intro nm as bs xs m Q X h
    rcases he with ⟨hnm, has, hrs, hne, hsp⟩
    rcases h with ⟨⟨rfl, rfl, rfl⟩, heff⟩ | ⟨hneNm, htail⟩
    · refine Or.inl ⟨⟨hnm.symm, has.symm, hrs.symm⟩, ?_⟩
      cases e1; cases e2; dsimp only at hnm has hrs hne hsp heff ⊢
      subst hnm; subst has; subst hrs; subst hne
      cases ‹Bool› <;> exact hsp rfl rfl xs m Q _ heff
    · exact Or.inr ⟨fun ⟨h1, h2, h3⟩ => hneNm ⟨hnm.trans h1, has.trans h2, hrs.trans h3⟩,
        ofTable_mono_pointwise ht nm as bs xs m Q X htail⟩

private theorem ofTable_entry_refl (e : SpecEntry) :
    e.name = e.name ∧ e.as = e.as ∧ e.rs = e.rs ∧ e.noExit = e.noExit ∧
    ∀ (has : e.as = e.as) (hrs : e.rs = e.rs) xs m Q X,
      e.spec xs m Q X → e.spec (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ h => h⟩

private theorem ofTable_entry_same {e : SpecEntry} {xs ys : List SpecEntry}
    (ht : ListRel (fun e1 e2 =>
      e1.name = e2.name ∧ e1.as = e2.as ∧ e1.rs = e2.rs ∧ e1.noExit = e2.noExit ∧
      ∀ (has : e1.as = e2.as) (hrs : e1.rs = e2.rs) xs m Q X,
        e1.spec xs m Q X → e2.spec (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) xs ys) :
    ListRel (fun e1 e2 =>
      e1.name = e2.name ∧ e1.as = e2.as ∧ e1.rs = e2.rs ∧ e1.noExit = e2.noExit ∧
      ∀ (has : e1.as = e2.as) (hrs : e1.rs = e2.rs) xs m Q X,
        e1.spec xs m Q X → e2.spec (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X)
      (e :: xs) (e :: ys) :=
  .cons (ofTable_entry_refl e) ht

private theorem forall2_append_refl {α : Type _} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) :
    ∀ {xs : List α} {ys1 ys2 : List α}, ListRel R ys1 ys2 →
      ListRel R (xs ++ ys1) (xs ++ ys2)
  | [], _, _, hy => hy
  | x :: _xs, _, _, hy => .cons (hrefl x) (forall2_append_refl hrefl hy)

/-- **Exact `CodeSpecLe` Monotonicity of `sfFullCompiledTcEnv Ψ`** (`614` unique compiled fns,
`0` mocks): any `CodeSpecLe Ψ₁ Ψ₂` lifts EVERY call in `sfFullCompiledTcEnv Ψ₁` directly into
`sfFullCompiledTcEnv Ψ₂`! -/
theorem sfFullCompiledTcEnv_codeSpec_mono {Ψ₁ Ψ₂ : CodeSpecEnv} (hLe : CodeSpecLe Ψ₁ Ψ₂) :
    EnvSub (sfFullCompiledTcEnv Ψ₁) (sfFullCompiledTcEnv Ψ₂) := by
  have hLowEx : EnvSub (Env.ofTable (sfLowerExtraSpecs Ψ₁))
      (Env.ofTable (sfLowerExtraSpecs Ψ₂)) := by
    apply ofTable_mono_pointwise; dsimp only [sfLowerExtraSpecs]
    iterate 42 apply ofTable_entry_same
    refine ListRel.cons ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ X h =>
      lkCpp0TryReduceAccelSpecGen_codeSpec_mono hLe _ (X := X) h⟩ ?_
    refine ListRel.cons ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ X h =>
      lkCpp0TryReduceAccelGatedSpec_codeSpec_mono hLe (X := X) h⟩ ?_
    refine ListRel.cons ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ X h =>
      lkTcAccelDispatchSpec_codeSpec_mono hLe (X := X) h⟩ ?_
    refine ListRel.cons ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ X h =>
      lkSfTcUnfoldDefinitionSpec_accel_mono (fun _ _ _ _ ha =>
        lkTcAccelDispatchSpec_codeSpec_mono hLe ha) (X := X) h⟩ .nil
  have hLow : EnvSub (sfLowerCompiledEnv Ψ₁) (sfLowerCompiledEnv Ψ₂) :=
    fun f a b x m Q X h => h.elim Or.inl (fun h2 => Or.inr (hLowEx f a b x m Q X h2))
  have hUniEx : EnvSub (Env.ofTable (sfUnifiedExtraSpecs Ψ₁))
      (Env.ofTable (sfUnifiedExtraSpecs Ψ₂)) := by
    apply ofTable_mono_pointwise; dsimp only [sfUnifiedExtraSpecs]
    iterate 13 apply ofTable_entry_same
    refine ListRel.cons ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ X h =>
      lkSfTcUnfoldDefinitionSpec_accel_mono (fun _ _ _ _ ha =>
        lkTcAccelDispatchSpec_codeSpec_mono hLe ha) (X := X) h⟩ .nil
  have hUni : EnvSub (sfUnifiedCompiledEnv Ψ₁) (sfUnifiedCompiledEnv Ψ₂) :=
    fun f a b x m Q X h => h.elim (fun h1 => Or.inl (hLow f a b x m Q X h1))
      (fun h2 => Or.inr (hUniEx f a b x m Q X h2))
  have hAsmCore : EnvSub (sfAssemblyCoreCompiledEnv Ψ₁) (sfAssemblyCoreCompiledEnv Ψ₂) :=
    fun f a b x m Q X h => h.elim (fun h1 => Or.inl (hUni f a b x m Q X h1)) Or.inr
  have hLive : EnvSub (lkTcStateLiveCertEnv Ψ₁) (lkTcStateLiveCertEnv Ψ₂) := by
    apply ofTable_mono_pointwise; dsimp only [lkTcStateLiveCertSpecs, lkTcStateLiveExtraSpecs]
    apply forall2_append_refl ofTable_entry_refl
    refine ListRel.cons ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ X h =>
      lkCpp0TryReduceAccelSpecGen_codeSpec_mono hLe _ (X := X) h⟩ ?_
    refine ListRel.cons ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ X h =>
      lkCpp0TryReduceAccelGatedSpec_codeSpec_mono hLe (X := X) h⟩ ?_
    refine ListRel.cons ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ X h =>
      lkTcAccelDispatchSpec_codeSpec_mono hLe (X := X) h⟩ .nil
  have hAsm : EnvSub (sfAssemblyCompiledEnv Ψ₁) (sfAssemblyCompiledEnv Ψ₂) :=
    fun f a b x m Q X h => h.elim (fun h1 => Or.inl (hAsmCore f a b x m Q X h1))
      (fun h2 => Or.inr (hLive f a b x m Q X h2))
  intro f a b x m Q X h
  rcases h with h1 | ((((hNat | hExpr) | hLctx) | hLvl))
  · exact Or.inl (hAsm f a b x m Q X h1)
  · exact Or.inr (Or.inl (Or.inl (Or.inl
      (hNat.elim (fun ha => Or.inl (hUni _ _ _ _ _ _ _ ha)) Or.inr))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr
      (hExpr.elim (fun ha => Or.inl (hUni _ _ _ _ _ _ _ ha)) Or.inr))))
  · exact Or.inr (Or.inl (Or.inr
      (hLctx.elim (fun ha => Or.inl (hUni _ _ _ _ _ _ _ ha)) Or.inr)))
  · exact Or.inr (Or.inr
      (hLvl.elim (fun ha => Or.inl (hAsm _ _ _ _ _ _ _ ha)) Or.inr))

theorem sfFullCompiledTcEnv_lift_masterCbClosed_of_codeSpecLe {ro : RoState}
    {Ψ₁ Ψ₂ : CodeSpecEnv} (hLe : CodeSpecLe Ψ₁ Ψ₂)
    (hΨ₂M : ∀ p as bs, SpecMono (Ψ₂ p as bs)) :
    EnvSub (sfFullCompiledTcEnv Ψ₁) (sfMasterTcCbClosedEnv ro Ψ₂) :=
  fun f a b x m Q X h =>
    sfFullCompiledTcEnv_sub_master ro Ψ₂ hΨ₂M sfMasterBotRemEnv f a b x m Q X
      (sfFullCompiledTcEnv_codeSpec_mono hLe f a b x m Q X h)

theorem sfStrictModeVAccelSound_codeSpec_lift {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hLe : CodeSpecLe Ψ₁ Ψ₂) (hModeV : SfStrictModeVAccelSound cfg Ψ₁) :
    SfStrictModeVAccelSound cfg Ψ₂ :=
  fun fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits misses
    rej fuel0 capRaw Fcall m2 Q hv hFr he heT hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore hQ =>
    lkCpp0TryReduceAccelGatedSpec_codeSpec_mono hLe
      (hModeV fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits
        misses rej fuel0 capRaw Fcall m2 Q hv hFr he heT hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore hQ)

/-- **Zero-Downgrade `725`-Fn Mode-V / Plain Certificate Directly on `sf3bAdCode ... modeV ro`.** -/
theorem sfStrict_modeV_allClosed_sf3bAdCode_certified
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {InBound bud env oc lkenv v okV}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name)
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) {Ψ₁ : CodeSpecEnv}
    (hLe : CodeSpecLe Ψ₁ (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hModeV : SfStrictModeVAccelSound cfg Ψ₁) :
    SfStrictModeVAllClosedBundle ro cfg
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
  sfStrict_modeV_allClosed_masterCbClosed_certified ro cfg
    (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    (sf3bAdCode_specMono deps modeV ro hCoreVm)
    hMeta (sfStrictModeVAccelSound_codeSpec_lift hLe hModeV)

/-- **Zero-Downgrade `725`-Fn Mode-V + `NativeBin` Certificate Directly on
`sfModeVAdCodeWithNb ... bins ro` (`sfCanonΓWithNb`).** -/
theorem sfStrict_modeV_allClosed_sfModeVAdCodeWithNb_certified
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {InBound bud env oc lkenv v okV}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name)
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) {Ψ₁ : CodeSpecEnv}
    (hLe : CodeSpecLe Ψ₁ (sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro))
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hModeV : SfStrictModeVAccelSound cfg Ψ₁) :
    SfStrictModeVAllClosedBundle ro cfg
      (sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) :=
  sfStrict_modeV_allClosed_masterCbClosed_certified ro cfg
    (sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
    (sfModeVAdCodeWithNb_specMono deps bins ro hCoreVm)
    hMeta (sfStrictModeVAccelSound_codeSpec_lift hLe hModeV)

/-- **Direct Kissat `bvSolveVerifiedBin` → `sfModeVAdCodeWithNb` Certificate:**
combines full zero-downgrade `725`-fn `SfStrictModeVAllClosedBundle` on `sfModeVAdCodeWithNb ...
[bvSolveVerifiedBin] ro` with unconditional `bvSolveVerifiedBin` `ModuleOk` + `nativeBinRcSpecCore`
via `bvSolve_universal_alignedSlabIndep`! -/
theorem sfStrict_modeV_bvSolveCb8_to_sfModeVAdCodeWithNb
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {InBound bud env oc lkenv v okV}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name)
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV)
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    {Ψnb : CodeSpecEnv}
    (hLe : CodeSpecLe Ψnb
      (sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro))
    (hBvSound : SfStrictModeVAccelSound cfg Ψnb) :
    SfStrictModeVAllClosedBundle ro cfg
      (sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) :=
  ⟨sfStrict_modeV_allClosed_sfModeVAdCodeWithNb_certified deps [bvSolveVerifiedBin] ro hCoreVm
    cfg hLe hMeta hBvSound,
   fun _ hmem =>
     nativeBinRcSpecCore_of_alignedSlabIndep bvSolveVerifiedBin
       bvSolve_universal_alignedSlabIndep hmem⟩

/-! ## 3. Unified Closed `732`-Fn `sfMasterTcIndCbClosedEnv` & Layer-2 → Layer-3a/3b Lifting -/

/-- Closed `732`-unique-fn backing module joining `725`-fn `sfMasterTcCbMod` with all `12`
`lkSfIndHelperSrc_fns` (`4/4` `lk_sf_ad_*` + `6/6` `lk_sf_ind_*`, `0` mocks, `0` externs,
`0` exits)! -/
@[expose] def sfMasterTcIndCbMod : LeanQbe.T.Module :=
  { fns := lkSfIndHelperSrc_fns ++ sfMasterTcCbMod.fns
    externs := []
    exits := [] }

/-- Unified closed `732`-fn execution environment combining `sfMasterTcCbClosedEnv ro Ψ` AND
`sfIndCbEnv ro Ψ (envOr (sfAlgAllCompiledEnv Ψ) sfMasterBotRemEnv)` via `envOr` (`0` mocks,
`0` shadowing!). -/
abbrev sfMasterTcIndCbClosedEnv (ro : RoState) (Ψ : CodeSpecEnv) : Env :=
  envOr (sfMasterTcCbClosedEnv ro Ψ)
    (sfIndCbEnv ro Ψ (envOr (sfAlgAllCompiledEnv Ψ) sfMasterBotRemEnv))

theorem sfMasterTcCbClosedEnv_sub_indCbClosed (ro : RoState) (Ψ : CodeSpecEnv) :
    EnvSub (sfMasterTcCbClosedEnv ro Ψ) (sfMasterTcIndCbClosedEnv ro Ψ) :=
  fun _ _ _ _ _ _ _ h => Or.inl h

theorem sfIndCbEnv_sub_indCbClosed (ro : RoState) (Ψ : CodeSpecEnv) :
    EnvSub (sfIndCbEnv ro Ψ (envOr (sfAlgAllCompiledEnv Ψ) sfMasterBotRemEnv))
      (sfMasterTcIndCbClosedEnv ro Ψ) :=
  fun _ _ _ _ _ _ _ h => Or.inr h

/-- **Closed Zero-Mock `732`-Fn `Func.wpRoInd` Soundness (`sfMasterTcIndCbClosedEnv_sound`).** -/
theorem sfMasterTcIndCbClosedEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfMasterTcIndCbClosedEnv ro Ψ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcIndCbMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfMasterTcIndCbClosedEnv ro Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  let Γalg := envOr (sfAlgAllCompiledEnv Ψ) sfMasterBotRemEnv
  let Γbase := sfCbBaseEnv Ψ Γalg
  have hBaseDom : EnvDomSub Γbase
      (lkTcFullRecMod.fns.map Fn.name ++ sfFullCompiledTcMod.fns.map Fn.name) := by
    intro nm as bs xs m Q X h
    obtain ⟨f, hf, hfn, _⟩ := sfFullTcEnv_bot_sound ro Ψ hΨM nm as bs xs m Q _ h
    rw [← hfn]; exact List.mem_append.mpr ((List.mem_append.mp hf).imp
      List.mem_map_of_mem List.mem_map_of_mem)
  have hDisj : ∀ x ∈ lkSfIndHelperSrc_fns.map Fn.name,
      x ∉ lkTcFullRecMod.fns.map Fn.name ++ sfFullCompiledTcMod.fns.map Fn.name := by
    intro x hx hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h1
      exact disj_of_all_not_any sfIndHelper_disj_fullRec_b g hg hx
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h2
      exact sfIndHelper_disj_fullCompiled g hg hx
  intro nm as bs xs m Q X h
  rcases h with hMaster | hInd
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ := sfMasterTcCbEnv_sound ro Ψ hΨM nm as bs xs m Q X hMaster
    exact ⟨f, List.mem_append_right _ hf, hfn, has, hrs,
      wpRoInd_conseq (RoState.CodeExtends.refl ro) (sfMasterTcCbClosedEnv_sub_indCbClosed ro Ψ)
        (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
  · by_cases hmem : nm ∈ lkSfIndHelperSrc_fns.map Fn.name
    · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
        foldFnEnv_mem_sound_b (fun _ _ _ _ _ _ _ _ hg => hg) hBaseDom sfIndHelper_nodup_b hDisj
          nm as bs xs m Q X hmem hInd
      exact ⟨f, List.mem_append_left _ hf, hfn, has, hrs,
        wpRoInd_conseq (RoState.CodeExtends.refl ro) (sfIndCbEnv_sub_indCbClosed ro Ψ)
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
    · rw [sfIndCbEnv, foldFnEnv_eq_of_not_mem hmem] at hInd
      obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
        sfFullTcEnv_bot_sound ro Ψ hΨM nm as bs xs m Q (fun _ _ _ _ => False) hInd
      have hSub : EnvSub (sfFullTcEnv Ψ sfMasterBotRemEnv) (sfMasterTcIndCbClosedEnv ro Ψ) :=
        fun g a b y m' P' E' hg =>
          sfMasterTcCbClosedEnv_sub_indCbClosed ro Ψ g a b y m' P' E'
            (sfFullTcEnv_sub_master ro Ψ sfMasterBotRemEnv g a b y m' P' E' hg)
      have hMemM : f ∈ sfMasterTcCbMod.fns := by
        dsimp only [sfMasterTcCbMod]
        rcases List.mem_append.mp hf with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_right _ h1)
        · exact List.mem_append_right _ h2
      exact ⟨f, List.mem_append_right _ hMemM, hfn, has, hrs,
        wpRoInd_conseq (RoState.CodeExtends.refl ro) hSub (fun _ _ _ _ _ _ _ hp => hp)
          (fun _ _ hq => hq) (fun _ _ _ _ hf0 => False.elim hf0) _ m hwp⟩

/-- **Layer-2 → Layer-3aPre Inductive Callback Lifting (`sfIndCbEnv_le_sfCanonΓ3aPre`):**
lifts ALL `12` compiled functions of `sfIndCbEnv` (`6` helpers + ALL `6/6` `lk_sf_ind_*`) into
`sfCanonΓ3aPre` (for BOTH `modeV = true` AND `modeV = false`!) from `deps` + `hL2`! -/
theorem sfIndCbEnv_le_sfCanonΓ3aPre {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState) (Ψ : CodeSpecEnv)
    (hL2 : Env.le (sfFullTcEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)) :
    Env.le (sfIndCbEnv ro Ψ (envOr (sfAlgAllCompiledEnv Ψ) sfMasterBotRemEnv))
      (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
  obtain ⟨hDom2, hDisj2⟩ := sfDom2_disj_of_deps deps modeV ro
  unfold sfIndCbEnv sfCanonΓ3aPre
  exact foldFnEnv_sublist_noCallInd_le (List.Sublist.refl _)
    (fun g a b x m P E hg =>
      sfCanonΓ2_xFree_b modeV ro g a b x m P (fun _ _ _ _ => False) E
        (hL2 g a b x m P _ hg))
    (fun _ _ _ _ _ _ _ _ h => h)
    (fun g a b x m P _ hg => hDom2 g a b x m P _ (hL2 g a b x m P _ hg))
    sfIndHelper_nodup_b (fun nm hnm hm => (hDisj2 nm hm).2.1 hnm)
    (fun f hf => ⟨lkSfIndHelperSrc_fns_wf f hf, List.all_eq_true.mp sfIndHelper_noCallInd_b f hf⟩)

theorem sfIndCbEnv_le_sfCanonΓ3aPreWithNb {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) (ro : RoState) (Ψ : CodeSpecEnv)
    (hL2 : Env.le (sfFullTcEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)) :
    Env.le (sfIndCbEnv ro Ψ (envOr (sfAlgAllCompiledEnv Ψ) sfMasterBotRemEnv))
      (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) :=
  fun g a b x m P E h =>
    sfCanonΓ3aPre_le_withNb deps bins ro g a b x m P E
      (sfIndCbEnv_le_sfCanonΓ3aPre deps true ro Ψ hL2 g a b x m P E h)

/-- **Full `732`-Fn Embedding into `sfCanonΓ3bPre` (`sfMasterTcIndCbClosedEnv_le_sfCanonΓ3bPre`):**
embeds ALL `725` master TC+CB functions AND ALL `12` `sfIndCbEnv` (`6/6` `lk_sf_ind_*`) functions
directly into `sfCanonΓ3bPre` (for BOTH `modeV = true` AND `modeV = false`!)! -/
theorem sfMasterTcIndCbClosedEnv_le_sfCanonΓ3bPre {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState) (Ψ : CodeSpecEnv)
    (hL2 : Env.le (sfFullTcEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
    (hL2Asm : Env.le (sfAssemblyFullEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)) :
    Env.le (sfMasterTcIndCbClosedEnv ro Ψ)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
  obtain ⟨hDom2, hDisj2⟩ := sfDom2_disj_of_deps deps modeV ro
  have hCbAlg := sfCbFold_le_sfCanonΓ3bPre_gen deps modeV ro Ψ hL2
  have hCbBot := sfCbFold_le_sfCanonΓ3bPre_gen deps modeV ro Ψ hL2Asm
  have hInd3aP := sfIndCbEnv_le_sfCanonΓ3aPre deps modeV ro Ψ hL2
  have hDomInd : EnvDomSub (sfIndCbEnv ro Ψ (envOr (sfAlgAllCompiledEnv Ψ) sfMasterBotRemEnv))
      (lkSfIndHelperSrc_fns.map Fn.name ++
        (L2Mod.fns.map Fn.name ++ lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name)) :=
    envDomSub_foldFn (fun g a b x m P _ hg => hDom2 g a b x m P _ (hL2 g a b x m P _ hg))
  intro g a b x m P E h
  rcases h with (hFull | (hCbA | hCbB)) | hInd
  · obtain ⟨h3aP, h3aH, h3bp⟩ := hDisj2 g (hDom2 g a b x m P E (hL2 g a b x m P E hFull))
    unfold sfCanonΓ3bPre sfCanonΓ3a sfCanonΓ3aPre
    rw [foldFnEnv_eq_of_not_mem h3bp, foldFnEnv_eq_of_not_mem h3aP, foldFnEnv_eq_of_not_mem h3aH]
    exact (by unfold sfCanonΓ2; exact extendSemEnv_xFree _ _ _ : EnvXFree _) _ _ _ _ _ _ _ _
      (hL2 g a b x m P E hFull)
  · exact hCbAlg g a b x m P E hCbA
  · exact hCbBot g a b x m P E hCbB
  · have hm := hDomInd g a b x m P E hInd
    have hninAd : g ∉ lkSfAdCbSrc_fns.map Fn.name :=
      (List.mem_append.mp hm).elim
        (fun h1 => let ⟨f, hf, hEq⟩ := List.mem_map.mp h1
          hEq ▸ disj_of_all_not_any sfAdCb_disj_indHelper_b f hf)
        (fun h2 => (hDisj2 g h2).2.2)
    have hnin3aP : g ∉ sf3aPostFns.map Fn.name :=
      (List.mem_append.mp hm).elim
        (fun h1 => let ⟨f, hf, hEq⟩ := List.mem_map.mp h1
          hEq ▸ disj_of_all_not_any sf3aPost_disj_indHelper_b f hf)
        (fun h2 => (hDisj2 g h2).1)
    unfold sfCanonΓ3bPre sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem hninAd, foldFnEnv_eq_of_not_mem hnin3aP]
    exact hInd3aP g a b x m P _ hInd

theorem sfMasterTcCbClosedEnv_le_sfCanonΓ3bPre {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState) (Ψ : CodeSpecEnv)
    (hL2 : Env.le (sfFullTcEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
    (hL2Asm : Env.le (sfAssemblyFullEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)) :
    Env.le (sfMasterTcCbClosedEnv ro Ψ)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
  fun g a b x m P E h =>
    sfMasterTcIndCbClosedEnv_le_sfCanonΓ3bPre deps modeV ro Ψ hL2 hL2Asm g a b x m P E (Or.inl h)

theorem sfMasterTcIndCbClosedEnv_le_sfCanonΓ {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState) (Ψ : CodeSpecEnv)
    (hL2 : Env.le (sfFullTcEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
    (hL2Asm : Env.le (sfAssemblyFullEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)) :
    Env.le (sfMasterTcIndCbClosedEnv ro Ψ)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
  fun g a b x m P E h =>
    FullWpCanon.sfCanonΓ_of_L3bPre deps modeV ro g a b x m P E
      (sfMasterTcIndCbClosedEnv_le_sfCanonΓ3bPre deps modeV ro Ψ hL2 hL2Asm g a b x m P E h)

theorem sfMasterTcIndCbClosedEnv_le_sfCanonΓWithNb {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) (ro : RoState) (Ψ : CodeSpecEnv)
    (hL2 : Env.le (sfFullTcEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    (hL2Asm : Env.le (sfAssemblyFullEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)) :
    Env.le (sfMasterTcIndCbClosedEnv ro Ψ)
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) :=
  fun g a b x m P E h =>
    sfCanonΓ_le_withNb deps bins ro g a b x m P E
      (sfMasterTcIndCbClosedEnv_le_sfCanonΓ deps true ro Ψ hL2 hL2Asm g a b x m P E h)

/-! ## 4. Callback-Table & Function-Pointer Realization (`SfAdOpsRoMatch` + `SfIndOpsRoMatch`) -/

/-- Canonical `LkTcCallbackAddrs` constructed from `SfAdOpsRoMatch` + `SfIndOpsRoMatch` +
outer/inductive `LkSfCtx` pointers `(ctxRaw, indCtxRaw)`. -/
@[expose] def sfCallbackAddrsOfRo (pChk pES pIP pDE pAI ctxRaw
    pW pI pC pS pT pD indCtxRaw : BitVec 64) : LkTcCallbackAddrs where
  checkFn := pChk
  ensureSortFn := pES
  isPropFn := pIP
  isDefEqFn := pDE
  addIndFn := pAI
  tcCtx := ctxRaw
  indWhnfFn := pW
  indInferFn := pI
  indCheckFn := pC
  indEnsSortFn := pS
  indEnsTypeFn := pT
  indIsDefEqFn := pD
  indTcCtx := indCtxRaw

theorem sf3bAdCode_of_adCb {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (modeV : Bool) (ro : RoState) {f : Fn} (hf : f ∈ lkSfAdCbSrc_fns) {p : BitVec 64}
    (haddr : ro.codeAddr f.name = some p)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
      f.name f.as f.rs xs m Q X) :
    sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro p f.as f.rs xs m Q X :=
  Or.inl ⟨f, hf, rfl, rfl, haddr, h⟩

theorem sfIndCodeSpec_of_indCb {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (modeV : Bool) (ro : RoState) {f : Fn} (hf : f ∈ sfIndCbFns) {p : BitVec 64}
    (haddr : ro.codeAddr f.name = some p)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
      f.name f.as f.rs xs m Q X) :
    sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro
      p f.as f.rs xs m Q X :=
  ⟨f, hf, rfl, rfl, haddr, h⟩

/-- **Complete `4/4` `lk_sf_ad_*` Realization (`sf3bAdCode_has_all4_ad_of_master`):**
lifts ALL `4` `LkAddDeclTcOps` callbacks directly from closed `725`-fn `sfMasterTcCbClosedEnv`
into `sf3bAdCode ... modeV ro` at `addrs.{checkFn,ensureSortFn,isPropFn,isDefEqFn}`! -/
theorem sf3bAdCode_has_all4_ad_of_master {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState) (Ψ : CodeSpecEnv)
    (hL2 : Env.le (sfFullTcEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
    (hL2Asm : Env.le (sfAssemblyFullEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψ3b := sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
    (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψ "lk_sf_ad_check"
      [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
      Ψ3b addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
    (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψ "lk_sf_ad_ensure_sort"
      [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
      Ψ3b addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
    (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψ "lk_sf_ad_is_prop"
      [i64, i64, i32, i64, i64] [i32] xs m Q X →
      Ψ3b addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
    (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψ "lk_sf_ad_is_def_eq"
      [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
      Ψ3b addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X) := by
  have hM := sfMasterTcCbClosedEnv_le_sfCanonΓ3bPre deps modeV ro Ψ hL2 hL2Asm
  have hmChk : lk_sf_ad_check ∈ lkSfAdCbSrc_fns := by
    dsimp only [lkSfAdCbSrc_fns]; exact List.mem_cons_self
  have hmES : lk_sf_ad_ensure_sort ∈ lkSfAdCbSrc_fns := by
    dsimp only [lkSfAdCbSrc_fns]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hmIP : lk_sf_ad_is_prop ∈ lkSfAdCbSrc_fns := by
    dsimp only [lkSfAdCbSrc_fns]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hmDE : lk_sf_ad_is_def_eq ∈ lkSfAdCbSrc_fns := by
    dsimp only [lkSfAdCbSrc_fns]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))
  exact ⟨fun xs m Q X h => sf3bAdCode_of_adCb modeV ro hmChk hAd.1 (hM _ _ _ xs m Q X h),
    fun xs m Q X h => sf3bAdCode_of_adCb modeV ro hmES hAd.2.1 (hM _ _ _ xs m Q X h),
    fun xs m Q X h => sf3bAdCode_of_adCb modeV ro hmIP hAd.2.2.1 (hM _ _ _ xs m Q X h),
    fun xs m Q X h => sf3bAdCode_of_adCb modeV ro hmDE hAd.2.2.2.1 (hM _ _ _ xs m Q X h)⟩

/-- **Complete `4/4` `lk_sf_ad_*` Realization on Pass-2 `sf3bAdCodeWithNb` (Mode-V + Kissat
`bvSolveVerifiedBin`!):** -/
theorem sf3bAdCodeWithNb_has_all4_ad_of_master {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) (ro : RoState) (Ψ : CodeSpecEnv)
    (hL2 : Env.le (sfFullTcEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    (hL2Asm : Env.le (sfAssemblyFullEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψnb := sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro
    (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψ "lk_sf_ad_check"
      [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
      Ψnb addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
    (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψ "lk_sf_ad_ensure_sort"
      [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
      Ψnb addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
    (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψ "lk_sf_ad_is_prop"
      [i64, i64, i32, i64, i64] [i32] xs m Q X →
      Ψnb addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
    (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψ "lk_sf_ad_is_def_eq"
      [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
      Ψnb addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X) := by
  have h4 := sf3bAdCode_has_all4_ad_of_master deps true ro Ψ hL2 hL2Asm
    (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS) (pT := pT) (pD := pD)
    (indCtxRaw := indCtxRaw) hAd
  have hle := sf3bAdCode_le_sf3bAdCodeWithNb deps bins ro
  exact ⟨fun xs m Q X h => hle _ _ _ xs m Q X (h4.1 xs m Q X h),
    fun xs m Q X h => hle _ _ _ xs m Q X (h4.2.1 xs m Q X h),
    fun xs m Q X h => hle _ _ _ xs m Q X (h4.2.2.1 xs m Q X h),
    fun xs m Q X h => hle _ _ _ xs m Q X (h4.2.2.2 xs m Q X h)⟩

/-- **Complete `6/6` `lk_sf_ind_*` Realization (`sfInd6CbSoundOps_of_sfMaster_L2`).** -/
theorem sfInd6CbSoundOps_of_sfMaster_L2 {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState)
    (hL2 : Env.le
      (sfFullTcEnv
        (sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
        sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
    {pW pI pC pS pT pD : BitVec 64}
    (hInd : SfIndOpsRoMatch ro pW pI pC pS pT pD) :
    let Ψi := sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV)
    SfInd6CbSoundOps Ψi ro (envOr (sfAlgAllCompiledEnv (Ψi ro)) sfMasterBotRemEnv)
      pW pI pC pS pT pD := by
  let Ψi := sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV)
  have hEmb := sfIndCbEnv_le_sfCanonΓ3aPre deps modeV ro (Ψi ro) hL2
  exact
    { roMatch := hInd
      whnf_conforms := fun xs m Q h =>
        sfIndCodeSpec_of_indCb modeV ro (f := lk_sf_ind_whnf) (by dsimp only [sfIndCbFns]; simp)
          hInd.1 (hEmb _ _ _ xs m Q _ h)
      infer_conforms := fun xs m Q h =>
        sfIndCodeSpec_of_indCb modeV ro (f := lk_sf_ind_infer) (by dsimp only [sfIndCbFns]; simp)
          hInd.2.1 (hEmb _ _ _ xs m Q _ h)
      check_conforms := fun xs m Q h =>
        sfIndCodeSpec_of_indCb modeV ro (f := lk_sf_ind_check) (by dsimp only [sfIndCbFns]; simp)
          hInd.2.2.1 (hEmb _ _ _ xs m Q _ h)
      ensureSort_conforms := fun xs m Q h =>
        sfIndCodeSpec_of_indCb modeV ro (f := lk_sf_ind_ensure_sort)
          (by dsimp only [sfIndCbFns]; simp) hInd.2.2.2.1 (hEmb _ _ _ xs m Q _ h)
      ensureType_conforms := fun xs m Q h =>
        sfIndCodeSpec_of_indCb modeV ro (f := lk_sf_ind_ensure_type)
          (by dsimp only [sfIndCbFns]; simp) hInd.2.2.2.2.1 (hEmb _ _ _ xs m Q _ h)
      isDefEq_conforms := fun xs m Q h =>
        sfIndCodeSpec_of_indCb modeV ro (f := lk_sf_ind_is_def_eq)
          (by dsimp only [sfIndCbFns]; simp) hInd.2.2.2.2.2 (hEmb _ _ _ xs m Q _ h) }

/-- **Complete `6/6` `lk_sf_ind_*` Realization on Pass-2 `sfCanonΓ3aPreWithNb` (Mode-V +
`NativeBin` `bvSolveVerifiedBin`!).** -/
theorem sfInd6CbSoundOps_withNb_of_sfMaster_L2 {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL2 : Env.le
      (sfFullTcEnv
        (sfIndCodeSpec (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
        sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    {pW pI pC pS pT pD : BitVec 64}
    (hInd : SfIndOpsRoMatch ro pW pI pC pS pT pD) :
    let Ψi := sfIndCodeSpec (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins)
    SfInd6CbSoundOps Ψi ro (envOr (sfAlgAllCompiledEnv (Ψi ro)) sfMasterBotRemEnv)
      pW pI pC pS pT pD := by
  let Ψi := sfIndCodeSpec (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins)
  have hEmb := sfIndCbEnv_le_sfCanonΓ3aPreWithNb deps bins ro (Ψi ro) hL2
  exact
    { roMatch := hInd
      whnf_conforms := fun xs m Q h =>
        ⟨lk_sf_ind_whnf, by dsimp only [sfIndCbFns]; simp, rfl, rfl, hInd.1, hEmb _ _ _ xs m Q _ h⟩
      infer_conforms := fun xs m Q h =>
        ⟨lk_sf_ind_infer, by dsimp only [sfIndCbFns]; simp, rfl, rfl, hInd.2.1,
          hEmb _ _ _ xs m Q _ h⟩
      check_conforms := fun xs m Q h =>
        ⟨lk_sf_ind_check, by dsimp only [sfIndCbFns]; simp, rfl, rfl, hInd.2.2.1,
          hEmb _ _ _ xs m Q _ h⟩
      ensureSort_conforms := fun xs m Q h =>
        ⟨lk_sf_ind_ensure_sort, by dsimp only [sfIndCbFns]; simp, rfl, rfl, hInd.2.2.2.1,
          hEmb _ _ _ xs m Q _ h⟩
      ensureType_conforms := fun xs m Q h =>
        ⟨lk_sf_ind_ensure_type, by dsimp only [sfIndCbFns]; simp, rfl, rfl, hInd.2.2.2.2.1,
          hEmb _ _ _ xs m Q _ h⟩
      isDefEq_conforms := fun xs m Q h =>
        ⟨lk_sf_ind_is_def_eq, by dsimp only [sfIndCbFns]; simp, rfl, rfl, hInd.2.2.2.2.2,
          hEmb _ _ _ xs m Q _ h⟩ }

end

/-! ## 5. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 CodeSpecLe
#assert_std3 CodeSpecLe.refl
#assert_std3 CodeSpecLe.trans
#assert_std3 CodeSpecLe.of_bot
#assert_std3 CodeSpecLe.union_left
#assert_std3 CodeSpecLe.union_right
#assert_std3 CodeSpecLe.union_mono
#assert_std3 wpRoInd_codeSpec_lift
#assert_std3 codeSpec_conforms_lift
#assert_std3 specMono_to_codeSpecMono
#assert_std3 specMono_of_union
#assert_std3 sf3bAdCodeWithNb
#assert_std3 sfAdCodeSpecWithNb
#assert_std3 sfModeVAdCodeWithNb
#assert_std3 sfCanonΓ3aPre_le_withNb
#assert_std3 sfCanonΓ3a_le_withNb
#assert_std3 sfCanonΓ3bPre_le_withNb
#assert_std3 sfBotCodeSpec_le_sf3bAdCode
#assert_std3 sfModeVCodeSpec_le_sf3bAdCode
#assert_std3 sfCanonΨ1b_le_sf3bAdCode
#assert_std3 sf3bAdCode_le_sf3bAdCodeWithNb
#assert_std3 sf3bAdCode_le_sfModeVAdCodeWithNb
#assert_std3 sfModeVAndNbCodeSpec_le_sfModeVAdCodeWithNb
#assert_std3 sfBotCodeSpec_specMono
#assert_std3 sfModeVCodeSpec_specMono
#assert_std3 sfModeVAndNbCodeSpec_specMono
#assert_std3 sfIndCodeSpec_specMono
#assert_std3 sfIndCodeSpecWithNb_specMono
#assert_std3 sf3bAdCode_specMono
#assert_std3 sf3bAdCodeWithNb_specMono
#assert_std3 sfModeVAdCodeWithNb_specMono
#assert_std3 lkCpp0TryReduceAccelSpecGen_codeSpec_mono
#assert_std3 lkCpp0TryReduceAccelGatedSpec_codeSpec_mono
#assert_std3 lkTcAccelDispatchSpec_codeSpec_mono
#assert_std3 lkSfTcUnfoldDefinitionSpec_accel_mono
#assert_std3 sfFullCompiledTcEnv_codeSpec_mono
#assert_std3 sfFullCompiledTcEnv_lift_masterCbClosed_of_codeSpecLe
#assert_std3 sfStrictModeVAccelSound_codeSpec_lift
#assert_std3 sfStrict_modeV_allClosed_sf3bAdCode_certified
#assert_std3 sfStrict_modeV_allClosed_sfModeVAdCodeWithNb_certified
#assert_std3 sfStrict_modeV_bvSolveCb8_to_sfModeVAdCodeWithNb
#assert_std3 sfMasterTcIndCbMod
#assert_std3 sfMasterTcIndCbClosedEnv
#assert_std3 sfMasterTcCbClosedEnv_sub_indCbClosed
#assert_std3 sfIndCbEnv_sub_indCbClosed
#assert_std3 sfMasterTcIndCbClosedEnv_sound
#assert_std3 sfIndCbEnv_le_sfCanonΓ3aPre
#assert_std3 sfIndCbEnv_le_sfCanonΓ3aPreWithNb
#assert_std3 sfMasterTcIndCbClosedEnv_le_sfCanonΓ3bPre
#assert_std3 sfMasterTcCbClosedEnv_le_sfCanonΓ3bPre
#assert_std3 sfMasterTcIndCbClosedEnv_le_sfCanonΓ
#assert_std3 sfMasterTcIndCbClosedEnv_le_sfCanonΓWithNb
#assert_std3 sfCallbackAddrsOfRo
#assert_std3 sf3bAdCode_of_adCb
#assert_std3 sfIndCodeSpec_of_indCb
#assert_std3 sf3bAdCode_has_all4_ad_of_master
#assert_std3 sf3bAdCodeWithNb_has_all4_ad_of_master
#assert_std3 sfInd6CbSoundOps_of_sfMaster_L2
#assert_std3 sfInd6CbSoundOps_withNb_of_sfMaster_L2

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
