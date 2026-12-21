/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.FullCert
public import LeanQbe.T.Examples.LeanKernel.Env.Cert
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
public import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Canonical Post-Monotonicity, Mode-V Domain, Real `L1`/`L3b` `AddDecl` Lifting & `SF-4a`
Pass-2 `L1b` Wiring (`SingleFile/UnivArenaSnapWpBase`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`/`axiom`/`unsafe`/
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Wave-E Track `SF-E2a` foundation:

1. **`EnvPostMono` & `sf3bAdCode_codeSpecMono`:** proves `LinkedCertSccTables.sem` postcondition
   monotonicity (`linkedCertSccTables_sem_postMono`), `foldFnEnv_postMono`,
   `sf3bAdCode_codeSpecMono`,
   and `sfEnvAddDeclRealSpec_mono` for `(sf3bEnvAt ... sf3bPreDeclHooks) "lk_env_add_decl"`.
2. **Real Compiled `L1`/`L3b` `Quot` & `AddDecl` Lifting (`0` `CodeSpec.Conforms`, `0` `lk_up_*`):**
   - `moduleOk_of_reordered_subset` embeds `lkCoreFullCertMod`, `lkEnvDeclFull`, and
     `lkQuotBuildCertMod` directly into `sfCanonΓL1 lkSfRtLiveMod ro`,
   - provides local-only `LkEnv`/`Quot`/`AddDecl` specs & WPs wired directly onto the general
     12-ctor `sfExprCheckStructuralGenSpec` and general 8-ctor arbitrary-`cap`
     `sfEnvUpdateCleanSingleGenSpec` (`[P0-4]`),
   - discharges `hDeclOut` unconditionally (`sf3bEnvAt_has_check_decl_hooks_real`) for
     `lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec (sfEnvAddDeclRealSpec ... ro)`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Replace Core.Instantiate Core.Spec
open Core.ProofsNameLevelCtors Core.ProofsCoreAlgExprEq2 Core.Abstract Core.Cert Core.FullCert
open Env.Decl Env.Environment Env.Quot Env.AddDecl Env.Spec Env.ProofsDecl Env.ProofsUpstreamBase
open Env.ProofsEnv Env.ProofsEnvMut Env.CertSegs Env.Cert Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open Env.QuotProofs Env.AddDeclProofs TypeChecker.Spec TypeChecker.State TypeChecker.AccelHook
open TypeChecker.Proofs TypeChecker.LiveAccelWp
open Kernel Wp ByteSemBridge ConcreteWitnesses KissatWitness FullWpEmbed FullWpBadHdr FullWpPlain
open FullWpCanon hiding sfCanonΓ_of_L1
open FullWpL1Env FullWpL1Check FullWpL1Clean UnivDecodeSpec UnivDecodeHelpersWp
open UnivAddDeclCoreWpQuotBuild UnivAddDeclCoreWpWitness UnivSingleFileTopWp
open NativeBinCb NativeBinWpCore NativeBinWp UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaDriverWpPlain UnivArenaDriverWpModeV UnivArenaSnapWpExprBase UnivArenaSnapWpCleanCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpBase leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfCanonΓ1bWithNb sfCanonΓWithNb sfNativeBinPlainΓ

/-! ## 1. Postcondition Monotonicity (`EnvPostMono`) & `CodeSpecMono (sf3bAdCode ... ro)` -/

/-- Postcondition monotonicity of an `Env`. -/
@[expose] def EnvPostMono (Γ : Env) : Prop :=
  ∀ f as bs xs m P P' E,
    (∀ r m', P r m' → P' r m') → Γ f as bs xs m P E → Γ f as bs xs m P' E

theorem env_semScc_postMono (M : Module) (Γext : Env) : EnvPostMono (Env.semScc M Γext) := by
  let S := Env.semScc M Γext
  let H : Env := fun f as bs xs m P E =>
    ∀ P' : Post bs, (∀ r m', P r m' → P' r m') → S f as bs xs m P' E
  have hHS : Env.le H S := fun _ _ _ _ _ _ _ h => h _ fun _ _ hp => hp
  have hpre : Env.le (Env.sccOp M Γext H) H := by
    intro f as bs xs m P E ⟨hsig, fn, hmem, hnm, ha, hr, hwp⟩ P' hPP'
    have hwpS : Func.wp (Env.sccStep M S Γext) fn.body (ha ▸ xs) m (hr ▸ P) E :=
      wp_env_mono (fun g a b x m' Q X h =>
        h.elim (fun ⟨hf, hg⟩ => Or.inl ⟨hf, hHS _ _ _ _ _ _ _ hg⟩)
        Or.inr) _ m hwp
    have hwpP' : Func.wp (Env.sccStep M S Γext) fn.body (ha ▸ xs) m (hr ▸ P') E := by
      subst hr
      exact wp_mono hPP' (fun _ _ _ _ hx => hx) _ m hwpS
    exact Env.lfp_pre (sccOp_mono M Γext) f as bs xs m P' E ⟨hsig, fn, hmem, hnm, ha, hr, hwpP'⟩
  exact fun f as bs xs m P P' E hPP' hS => Env.lfp_le hpre f as bs xs m P E hS P' hPP'

theorem budgetEnv_semScc_postMono (BM : BudgetModule) (Γext : Env) (sb : Nat) :
    EnvPostMono (BudgetEnv.semScc BM Γext sb) := by
  let S := BudgetEnv.semScc BM Γext
  let H : BudgetEnv := fun sb' f as bs xs m P E =>
    ∀ P' : Post bs, (∀ r m', P r m' → P' r m') → S sb' f as bs xs m P' E
  have hHS : BudgetEnv.le H S := fun _ _ _ _ _ _ _ _ h => h _ fun _ _ hp => hp
  have hpre : BudgetEnv.le (BudgetEnv.sccOp BM Γext H) H := by
    intro sb' f as bs xs m P E ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, hwp⟩ P' hPP'
    have hwpS : Func.wp (BudgetEnv.callSlot BM bfn (BudgetEnv.const Γext) S sb')
        bfn.toFn.body (ha ▸ xs) m (hr ▸ P) E :=
      wp_env_mono (BudgetEnv.sccStep_mono (hHS _) (Env.le_refl Γext)) _ m hwp
    have hwpP' : Func.wp (BudgetEnv.callSlot BM bfn (BudgetEnv.const Γext) S sb')
        bfn.toFn.body (ha ▸ xs) m (hr ▸ P') E := by
      subst hr
      exact wp_mono hPP' (fun _ _ _ _ hx => hx) _ m hwpS
    exact BudgetEnv.lfp_closed (BudgetEnv.sccOp_mono BM Γext) sb' f as bs xs m P' E
      ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, hwpP'⟩
  exact fun f as bs xs m P P' E hPP' hS => BudgetEnv.lfp_le hpre sb f as bs xs m P E hS P' hPP'

theorem chunk_sem_postMono {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (extSigs : List SigEntry) (c : Chunk T lt exits nX) {Γ₀ : Env} (hpm : EnvPostMono Γ₀) :
    EnvPostMono (c.sem extSigs Γ₀) := by
  cases c with
  | acyc cc =>
    intro f as bs xs m P P' E hPP' h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, env_semScc_postMono _ Γ₀ f as bs xs m P P' E hPP' h1⟩
    · exact Or.inr ⟨he, hpm f as bs xs m P P' E hPP' h2⟩
  | recBudgetSCC _ bfs _ maxB expB _ =>
    intro f as bs xs m P P' E hPP' h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, budgetEnv_semScc_postMono _ Γ₀ _ f as bs xs m P P' E hPP' h1⟩
    · exact Or.inr ⟨he, hpm f as bs xs m P P' E hPP' h2⟩

theorem chunkTables_sem_postMono {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (extSigs : List SigEntry)
    (c : ChunkTables T lt tables exits nX) {Γ₀ : Env} (hpm : EnvPostMono Γ₀) :
    EnvPostMono (c.sem extSigs Γ₀) := by
  cases c with
  | legacy lc _ => exact chunk_sem_postMono extSigs lc hpm
  | acyc cc =>
    intro f as bs xs m P P' E hPP' h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, env_semScc_postMono _ Γ₀ f as bs xs m P P' E hPP' h1⟩
    · exact Or.inr ⟨he, hpm f as bs xs m P P' E hPP' h2⟩
  | recBudgetSCC _ bfs _ maxB expB _ =>
    intro f as bs xs m P P' E hPP' h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, budgetEnv_semScc_postMono _ Γ₀ _ f as bs xs m P P' E hPP' h1⟩
    · exact Or.inr ⟨he, hpm f as bs xs m P P' E hPP' h2⟩

theorem semChunksTables_postMono {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} :
    ∀ (cs : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry)
      {Γ₀ : Env}, EnvPostMono Γ₀ → EnvPostMono (semChunksTables extSigs Γ₀ cs)
  | [], _, _, hpm => hpm
  | c :: cs, extSigs, _, hpm =>
    semChunksTables_postMono cs (c.fns.map Fn.sig ++ extSigs)
      (chunkTables_sem_postMono extSigs c hpm)

theorem linkedCertSccTables_sem_postMono {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {extSigs : List SigEntry}
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    {Γ₀ : Env} (hpm : EnvPostMono Γ₀) :
    EnvPostMono (cert.sem Γ₀) :=
  semChunksTables_postMono cert.chunks extSigs hpm

theorem extendFnEnv_postMono (ro : RoState) (Ψ : CodeSpecEnv) {Γ : Env}
    (hpm : EnvPostMono Γ) (f : Fn) : EnvPostMono (extendFnEnv ro Ψ Γ f) := by
  intro g as bs xs m P P' E hPP' h
  dsimp only [extendFnEnv] at h ⊢
  by_cases hg : g = f.name
  · rw [ite_eq_left hg] at h ⊢
    rcases h with ⟨ha, hr, hwp⟩; subst hr
    exact ⟨ha, rfl, wpRoInd_mono hPP' (fun _ _ _ _ hx => hx) _ m hwp⟩
  · rw [ite_eq_right hg] at h ⊢
    exact hpm g as bs xs m P P' _ hPP' h

theorem foldFnEnv_postMono (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ {Γ₀ : Env} (fns : List Fn), EnvPostMono Γ₀ → EnvPostMono (foldFnEnv ro Ψ Γ₀ fns)
  | _, [], hpm => fun g as bs xs m P P' _ hPP' h => hpm g as bs xs m P P' _ hPP' h
  | _, f :: fs, hpm => foldFnEnv_postMono ro Ψ fs (extendFnEnv_postMono ro Ψ hpm f)

theorem extendSemEnv_postMono (names : List Sym) {sem : Env → Env} {Γprev : Env}
    (hpm : EnvPostMono Γprev) (hspm : EnvPostMono (sem Γprev)) :
    EnvPostMono (extendSemEnv names sem Γprev) := by
  intro g as bs xs m P P' E hPP' h
  dsimp only [extendSemEnv] at h ⊢
  by_cases hm : g ∈ names
  · rw [ite_eq_left hm] at h ⊢; exact hspm g as bs xs m P P' _ hPP' h
  · rw [ite_eq_right hm] at h ⊢; exact hpm g as bs xs m P P' _ hPP' h

theorem sfCanonΓplain_postMono {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀)) (ro : RoState) :
    EnvPostMono (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) := by
  have hL1 : EnvPostMono (sfCanonΓL1 L1Mod ro) := by
    unfold sfCanonΓL1
    exact foldFnEnv_postMono ro sfBotCodeSpec L1Mod.fns (fun _ _ _ _ _ _ _ _ _ h => False.elim h)
  have h1b : EnvPostMono (sfCanonΓ1bPlain L1Mod ro) :=
    foldFnEnv_postMono ro sfBotCodeSpec lkSfAccHookMod.fns hL1
  have h2 : EnvPostMono (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) :=
    extendSemEnv_postMono _ h1b (hSP _ h1b)
  have hSy : EnvPostMono (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro) :=
    foldFnEnv_postMono ro sfBotCodeSpec [lk_sf_sync_ctx_env] h2
  unfold sfCanonΓplain
  exact foldFnEnv_postMono ro _ lkSfModeVSrc_fns hSy

theorem sfCanonΓ3bPre_postMono {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀)) (modeV : Bool) (ro : RoState) :
    EnvPostMono (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
  have hL1 : EnvPostMono (sfCanonΓL1 L1Mod ro) := by
    unfold sfCanonΓL1
    exact foldFnEnv_postMono ro sfBotCodeSpec L1Mod.fns (fun _ _ _ _ _ _ _ _ _ h => False.elim h)
  have h1b : EnvPostMono (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) := by
    unfold sfCanonΓ1b; exact foldFnEnv_postMono ro _ lkSfAccHookMod.fns hL1
  have h2 : EnvPostMono (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ2; exact extendSemEnv_postMono _ h1b (hS _ h1b)
  have h3aP : EnvPostMono (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3aPre; exact foldFnEnv_postMono ro _ lkSfIndHelperSrc_fns h2
  have h3a : EnvPostMono (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3a; exact foldFnEnv_postMono ro _ sf3aPostFns h3aP
  unfold sfCanonΓ3bPre
  exact foldFnEnv_postMono ro _ lkSfAdCbSrc_fns h3a

/-- Unconditional `CodeSpecMono` for `sf3bAdCode` (for ANY post-monotone `semL2Plain`, `semL2`,
discharged automatically by `linkedCertSccTables_sem_postMono`!). -/
theorem sf3bAdCode_codeSpecMono {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀))
    (modeV : Bool) (ro : RoState) :
    CodeSpecMono (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
  have hP := sfCanonΓplain_postMono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod) hSP ro
  have h3 := sfCanonΓ3bPre_postMono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod) (L2Mod := L2Mod)
    (semL2Plain := semL2Plain) hS modeV ro
  intro p as bs xs m Q1 Q2 h hQ
  rcases h with ⟨f, hf, ha, hb, hca, hG⟩ | (⟨ha, hb, hca, hG⟩ |
    (⟨ha, hb, hca, hG⟩ | ⟨ha, hb, hca, hG⟩))
  · subst hb; exact Or.inl ⟨f, hf, ha, rfl, hca, h3 _ _ _ _ _ _ _ _ hQ hG⟩
  · subst hb; exact Or.inr (Or.inl ⟨ha, rfl, hca, h3 _ _ _ _ _ _ _ _ hQ hG⟩)
  · subst hb; exact Or.inr (Or.inr (Or.inl ⟨ha, rfl, hca, h3 _ _ _ _ _ _ _ _ hQ hG⟩))
  · subst hb; exact Or.inr (Or.inr (Or.inr ⟨ha, rfl, hca, hP _ _ _ _ _ _ _ _ hQ hG⟩))

/-- Real compiled `lk_env_add_decl` specification extracted directly from
`sf3bEnvAt ... sf3bPreDeclHooks` (`0` `CodeSpec.Conforms`, `0` `lk_up_*`, `0` mocks!). -/
@[expose] def sfEnvAddDeclRealSpec (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (modeV : Bool) (ro : RoState) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclHooks
    "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32]

theorem sfEnvAddDeclRealSpec_mono {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀)) (modeV : Bool) (ro : RoState) :
    SpecMono (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
  have hpm := foldFnEnv_postMono ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    sf3bPreDeclHooks (sfCanonΓ3bPre_postMono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod)
      (L2Mod := L2Mod) (semL2Plain := semL2Plain) hS modeV ro)
  have hxf := foldFnEnv_xFree ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) sf3bPreDeclHooks
  intro xs m Q1 Q2 X1 X2 h hi
  exact hxf _ _ _ _ _ _ X1 X2 (hpm _ _ _ _ _ _ _ _ hi h)

/-- Unconditional discharge of `hDeclOut` in `sf3bEnvAt ... sf3bPreDeclsHooks` for real compiled
`lk_sf_check_decl_hooks` wrapping `sfEnvAddDeclRealSpec` (`0` `CodeSpec.Conforms`!). -/
theorem sf3bEnvAt_has_check_decl_hooks_real {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀))
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks"
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)) := by
  have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
  have hAdM := sfEnvAddDeclRealSpec_mono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod)
    (L2Mod := L2Mod)
    (semL2Plain := semL2Plain) hS modeV ro
  exact foldFnEnv_has_of_wpRoInd_split (pre := sf3bPreDeclHooks) (post := [lk_sf_check_decl]) hxb
    (by decide)
    (fun xs m Q hs => lk_sf_check_decl_hooks_wp ro _ _
      c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_malloc ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_free ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (fun _ _ _ _ h => h) xs m Q _ hs)
    (fun _ _ _ _ _ h => h)

/-! ## 2. Reordered Closed `ModuleOk` Embedding & Real `L1` `Core`/`Decl`/`Env`/`Quot` Lifting -/

/-- Lift ANY closed `ModuleOk ΓM M` onto ANY topologically reordered subset `fns'` whose
`checkAcyclicTrie = true` (`O(0)` re-proving of function WPs!). -/
theorem moduleOk_of_reordered_subset {ΓM : Env} {M : Module} (hM : ModuleOk ΓM M)
    {fns' : List Fn}
    (hchk : ({ fns := fns', externs := [], exits := [] } : Module).checkAcyclicTrie = true)
    (hSubM : ∀ f ∈ fns', f ∈ M.fns) :
    ModuleOk ΓM { fns := fns', externs := [], exits := [] } := by
  have hwfAll : AllFns Fn.Wf fns' := by
    have hwfMem : ∀ f ∈ fns', f.Wf := fun f hf => by
      obtain ⟨preM, postM, hspM⟩ := List.append_of_mem (hSubM f hf)
      exact (hM.fnsOk preM f postM hspM).1
    clear hSubM hchk hM
    induction fns' with
    | nil => trivial
    | cons g gs ih =>
      exact ⟨hwfMem g List.mem_cons_self, ih fun f hf => hwfMem f (List.mem_cons_of_mem _ hf)⟩
  have hnd : (fns'.map Fn.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclicTrie hchk
  refine ⟨by simpa [Module.namesNodup, Module.names] using hnd, fun pre f post hsp => ?_⟩
  have hc := module_callsOk_of_checkAcyclicTrie hchk hwfAll pre f post hsp
  dsimp only at hsp
  have hfM : f ∈ M.fns := hSubM f (hsp ▸ List.mem_append_right _ List.mem_cons_self)
  obtain ⟨preM, postM, hspM⟩ := List.append_of_mem hfM
  exact ⟨hc.1, hc.2, (hM.fnsOk preM f postM hspM).2.2⟩

end

private theorem sublist_prefix_of_nodup_s {α : Type _} {nm : α → Sym}
    {pre₁ post₁ pre₂ post₂ : List α} {x : α}
    (hnd : ((pre₂ ++ x :: post₂).map nm).Nodup)
    (hsub : List.Sublist (pre₁ ++ x :: post₁) (pre₂ ++ x :: post₂)) :
    List.Sublist pre₁ pre₂ := by
  obtain ⟨l₁, l₂, heq, hsub₁, hsub₂⟩ := List.sublist_append_iff.mp hsub
  have hndApp : (pre₂.map nm ++ nm x :: post₂.map nm).Nodup := by simpa [List.map_append] using hnd
  have hxNotL₁ : x ∉ l₁ := fun hm =>
    (List.nodup_append.mp hndApp).2.2 (nm x) (List.mem_map_of_mem (hsub₁.subset hm))
      (nm x) List.mem_cons_self rfl
  have hle : pre₁.length ≤ l₁.length := Classical.byContradiction fun hlt => by
    have hgt : l₁.length < pre₁.length := Nat.lt_of_not_ge hlt
    have hhd : l₂[0]? = some (pre₁[l₁.length]'hgt) := by
      have hget := congrArg (fun l => l[l₁.length]?) heq
      rw [List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
      exact hget.symm
    have hx_in_b : x ∈ l₂ :=
      (List.mem_append.mp (heq ▸ List.mem_append_right _ List.mem_cons_self)).resolve_left hxNotL₁
    have hnd1A : (pre₁.map nm ++ nm x :: post₁.map nm).Nodup := by
      simpa [List.map_append] using List.Nodup.sublist (hsub.map nm) hnd
    have hne : nm (pre₁[l₁.length]'hgt) ≠ nm x := fun heqNm =>
      (List.nodup_append.mp hnd1A).2.2 _
        (List.mem_map_of_mem (List.getElem_mem hgt)) (nm x) List.mem_cons_self heqNm
    cases hsub₂ with
    | cons _ htl =>
      exact (List.nodup_cons.mp (List.nodup_append.mp hndApp).2.1).1
        (List.mem_map_of_mem (htl.subset hx_in_b))
    | cons_cons _ _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hhd
      exact hne (congrArg nm hhd.symm)
  have hpreSubL1 : List.Sublist pre₁ l₁ := by
    have ht := congrArg (List.take pre₁.length) heq
    rw [List.take_left, List.take_append_of_le_length hle] at ht
    rw [ht]; exact List.take_sublist _ _
  exact hpreSubL1.trans hsub₁

mutual
private theorem expr_callsOk_mono_s {a₁ a₂ : List SigEntry}
    (ha : ∀ s ∈ a₁, s ∈ a₂) {rs : List Ty} :
    ∀ {e : Expr (fun _ => Unit) (fun _ => Unit) rs}, e.callsOk a₁ [] → e.callsOk a₂ []
  | .let_ _ k, h => expr_callsOk_mono_s ha (e := k (Tup.units _)) h
  | .roAddr _ k, h => expr_callsOk_mono_s ha (e := k ()) h
  | .fnAddr _ k, h => expr_callsOk_mono_s ha (e := k ()) h
  | .load _ _ k, h => expr_callsOk_mono_s ha (e := k ()) h
  | .store _ _ k, h => expr_callsOk_mono_s ha (e := k) h
  | .call _ _ k _, h => ⟨ha _ h.1, expr_callsOk_mono_s ha (e := k (Tup.units _)) h.2⟩
  | .callTable _ _ _ k, h =>
    ⟨fun f hf => ha _ (h.1 f hf), expr_callsOk_mono_s ha (e := k (Tup.units _)) h.2⟩
  | .callInd _ _ k, h => expr_callsOk_mono_s ha (e := k (Tup.units _)) h
  | .stackalloc _ _ body k, h =>
    ⟨expr_callsOk_mono_s ha (e := body () ()) h.1,
      expr_callsOk_mono_s ha (e := k (Tup.units _)) h.2⟩
  | .jnz _ t e, h => ⟨expr_callsOk_mono_s ha (e := t) h.1, expr_callsOk_mono_s ha (e := e) h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, h => nomatch h
  | .group bs k, h =>
    ⟨blocks_callsOk_mono_s ha (bs := bs (Tup.units _)) h.1,
      expr_callsOk_mono_s ha (e := k (Tup.units _)) h.2⟩

private theorem blocks_callsOk_mono_s {a₁ a₂ : List SigEntry}
    (ha : ∀ s ∈ a₁, s ∈ a₂) {rs : List Ty} :
    ∀ {sig : List (List Ty)} {bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      bs.callsOk a₁ [] → bs.callsOk a₂ []
  | [], .nil, _ => trivial
  | _ :: _, .cons b bs, h =>
    ⟨expr_callsOk_mono_s ha (e := b (Tup.units _)) h.1, blocks_callsOk_mono_s ha (bs := bs) h.2⟩
end

mutual
private theorem expr_callsOk_inter_s {a₁ a₂ : List SigEntry} {rs : List Ty} :
    ∀ {e : Expr (fun _ => Unit) (fun _ => Unit) rs},
      e.callsOk a₁ [] → e.callsOk a₂ [] → e.callsOk (a₁.filter fun s => decide (s ∈ a₂)) []
  | .let_ _ k, h1, h2 => expr_callsOk_inter_s (e := k (Tup.units _)) h1 h2
  | .roAddr _ k, h1, h2 => expr_callsOk_inter_s (e := k ()) h1 h2
  | .fnAddr _ k, h1, h2 => expr_callsOk_inter_s (e := k ()) h1 h2
  | .load _ _ k, h1, h2 => expr_callsOk_inter_s (e := k ()) h1 h2
  | .store _ _ k, h1, h2 => expr_callsOk_inter_s (e := k) h1 h2
  | .call _ _ k _, h1, h2 =>
    ⟨List.mem_filter.mpr ⟨h1.1, decide_eq_true h2.1⟩,
      expr_callsOk_inter_s (e := k (Tup.units _)) h1.2 h2.2⟩
  | .callTable _ _ _ k, h1, h2 =>
    ⟨fun f hf => List.mem_filter.mpr ⟨h1.1 f hf, decide_eq_true (h2.1 f hf)⟩,
      expr_callsOk_inter_s (e := k (Tup.units _)) h1.2 h2.2⟩
  | .callInd _ _ k, h1, h2 => expr_callsOk_inter_s (e := k (Tup.units _)) h1 h2
  | .stackalloc _ _ body k, h1, h2 =>
    ⟨expr_callsOk_inter_s (e := body () ()) h1.1 h2.1,
      expr_callsOk_inter_s (e := k (Tup.units _)) h1.2 h2.2⟩
  | .jnz _ t e, h1, h2 =>
    ⟨expr_callsOk_inter_s (e := t) h1.1 h2.1, expr_callsOk_inter_s (e := e) h1.2 h2.2⟩
  | .jump _ _, _, _ | .ret _, _, _ | .hlt, _, _ => trivial
  | .exit _ _, h1, _ => nomatch h1
  | .group bs k, h1, h2 =>
    ⟨blocks_callsOk_inter_s (bs := bs (Tup.units _)) h1.1 h2.1,
      expr_callsOk_inter_s (e := k (Tup.units _)) h1.2 h2.2⟩

private theorem blocks_callsOk_inter_s {a₁ a₂ : List SigEntry} {rs : List Ty} :
    ∀ {sig : List (List Ty)} {bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      bs.callsOk a₁ [] → bs.callsOk a₂ [] → bs.callsOk (a₁.filter fun s => decide (s ∈ a₂)) []
  | [], .nil, _, _ => trivial
  | _ :: _, .cons b bs, h1, h2 =>
    ⟨expr_callsOk_inter_s (e := b (Tup.units _)) h1.1 h2.1,
      blocks_callsOk_inter_s (bs := bs) h1.2 h2.2⟩
end

public section

/-- Conjunction property of a verification environment `Γ`. -/
@[expose] def SfEnvConj (Γ : Env) : Prop :=
  ∀ f as bs xs m Q₁ Q₂ X₁ X₂, Γ f as bs xs m Q₁ X₁ → Γ f as bs xs m Q₂ X₂ →
    Γ f as bs xs m (fun r m' => Q₁ r m' ∧ Q₂ r m')
      (fun g cs ys m' => X₁ g cs ys m' ∧ X₂ g cs ys m')

/-- Exit-free recursive `Func.wp` fold over a reversed function list (pure `Func.wp` prefix). -/
@[expose] def sfFoldWpEnvX : List Fn → Env
  | [] => fun _ _ _ _ _ _ _ => False
  | f :: fs =>
    let Γ := sfFoldWpEnvX fs
    fun g a b xs m Q _ =>
      if g = f.name then
        ∃ (ha : a = f.as) (hb : b = f.rs),
          f.body.wp Γ (ha ▸ xs) m (hb ▸ Q) (fun _ _ _ _ => False)
      else Γ g a b xs m Q (fun _ _ _ _ => False)

/-- Raw function prefix of `lkSfRtCoreEnv_fns` covering Core + Decl + LocalEnv + CleanCache + Quot.
-/
@[expose] def sfQuotPrefixRawFns : List Fn :=
  lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
  lkStd3CleanCache_fns ++ lkQuot_fns

/-- Live filtered prefix inside `lkSfRtLiveMod.fns` backing `sfQuotWpEnv`. -/
@[expose] def sfQuotLivePrefixFns : List Fn :=
  sfQuotPrefixRawFns.filter fun f => sfIsLiveName f.name

/-- Conjunctive `Func.wp` semantic environment over `sfQuotLivePrefixFns` refining
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` `lk_up_*`, `SfEnvConj` unconditionally!). -/
@[expose] def sfQuotWpEnv : Env :=
  sfFoldWpEnvX sfQuotLivePrefixFns.reverse

/-- Full live L1 function list (`lkSfRtCoreEnv_fns` filtered by `sfIsLiveName`) backing
`sfL1WpEnv` (covers ALL Core, Decl, Env, CleanCache, Quot, ExprMap, LocalCtx L1 functions!). -/
@[expose] def sfL1CoreLiveFns : List Fn :=
  lkSfRtCoreEnv_fns.filter fun f => sfIsLiveName f.name

/-- Conjunctive `Func.wp` semantic environment over ALL live L1 functions (`sfL1CoreLiveFns`),
refining `sfCanonΓL1 lkSfRtLiveMod ro` (`SfEnvConj`, `EnvPostMono`, `EnvXFree` unconditionally!). -/
@[expose] def sfL1WpEnv : Env :=
  sfFoldWpEnvX sfL1CoreLiveFns.reverse

end

attribute [local irreducible] sfQuotWpEnv sfL1WpEnv sfCanonΓL1

private theorem sfFoldWpEnvX_xFree : ∀ (fns : List Fn), EnvXFree (sfFoldWpEnvX fns)
  | [] => fun _ _ _ _ _ _ _ _ h => False.elim h
  | f :: fs => fun g a b xs m Q _ _ h => by
    dsimp only [sfFoldWpEnvX] at h ⊢; by_cases he : g = f.name
    · rw [ite_eq_left he] at h ⊢; exact h
    · rw [ite_eq_right he] at h ⊢; exact h

private theorem sfFoldWpEnvX_postMono : ∀ (fns : List Fn), EnvPostMono (sfFoldWpEnvX fns)
  | [] => fun _ _ _ _ _ _ _ _ _ h => False.elim h
  | f :: fs => fun g a b xs m P P' _ hPP' h => by
    dsimp only [sfFoldWpEnvX] at h ⊢; by_cases he : g = f.name
    · rw [ite_eq_left he] at h ⊢; rcases h with ⟨rfl, rfl, hwp⟩
      exact ⟨rfl, rfl, wp_mono hPP' (fun _ _ _ _ hx => hx) _ m hwp⟩
    · rw [ite_eq_right he] at h ⊢; exact sfFoldWpEnvX_postMono fs g a b xs m P P' _ hPP' h

private theorem sfFoldWpEnvX_conj : ∀ (fns : List Fn), (∀ f ∈ fns, f.Wf) →
    SfEnvConj (sfFoldWpEnvX fns)
  | [], _ => fun _ _ _ _ _ _ _ _ _ h => False.elim h
  | f :: fs, hwf => by
    have hIH := sfFoldWpEnvX_conj fs fun g hg => hwf g (List.mem_cons_of_mem _ hg)
    intro g a b xs m Q₁ Q₂ _ _ h₁ h₂; dsimp only [sfFoldWpEnvX] at h₁ h₂ ⊢
    by_cases he : g = f.name
    · rw [ite_eq_left he] at h₁ h₂ ⊢
      rcases h₁ with ⟨rfl, rfl, h1⟩; rcases h₂ with ⟨_, _, h2⟩
      exact ⟨rfl, rfl, wp_mono (fun _ _ hq => hq) (fun _ _ _ _ hx => hx.1) _ m
        (func_wp_conj_of_env hIH (hwf f (List.mem_cons_self ..)) h1 h2)⟩
    · rw [ite_eq_right he] at h₁ h₂ ⊢
      exact sfFoldWpEnvX_xFree fs _ _ _ _ _ _ _ _ (hIH g a b xs m Q₁ Q₂ _ _ h₁ h₂)

private theorem sfFoldWpEnvX_not_mem : ∀ {fns : List Fn} {g : Sym} {a b : List Ty},
    g ∉ fns.map Fn.name → ∀ xs m Q X, sfFoldWpEnvX fns g a b xs m Q X → False
  | [], _, _, _, _, _, _, _, _, h => h
  | f :: fs, g, a, b, hnin, xs, m, Q, _, h => by
    have hne : g ≠ f.name := fun heq => hnin (by simp [heq])
    dsimp only [sfFoldWpEnvX] at h; rw [ite_eq_right hne] at h
    exact sfFoldWpEnvX_not_mem (fun hm => hnin (List.mem_cons_of_mem _ hm)) xs m Q _ h

private theorem sfFoldWpEnvX_eq_of_not_mem {p q : List Fn} {g : Sym} {a b : List Ty}
    (hnin : g ∉ p.map Fn.name) :
    ∀ xs m Q X, sfFoldWpEnvX (p ++ q) g a b xs m Q X =
      sfFoldWpEnvX q g a b xs m Q (fun _ _ _ _ => False) := by
  induction p with
  | nil => intro xs m Q X; exact propext ⟨sfFoldWpEnvX_xFree q _ _ _ _ _ _ _ _,
      sfFoldWpEnvX_xFree q _ _ _ _ _ _ _ _⟩
  | cons f fs ih =>
    intro xs m Q X; have hne : g ≠ f.name := fun heq => hnin (by simp [heq])
    dsimp only [List.cons_append, sfFoldWpEnvX]; rw [ite_eq_right hne]
    exact ih (fun hm => hnin (List.mem_cons_of_mem _ hm)) xs m Q _

private theorem sfFoldWpEnvX_le_step {f : Fn} {fs : List Fn} (hnin : f.name ∉ fs.map Fn.name) :
    Env.le (sfFoldWpEnvX fs) (sfFoldWpEnvX (f :: fs)) := fun g _ _ xs m Q _ h => by
  have hne : g ≠ f.name := fun heq => sfFoldWpEnvX_not_mem hnin xs m Q _ (heq ▸ h)
  dsimp only [sfFoldWpEnvX]; rw [ite_eq_right hne]; exact sfFoldWpEnvX_xFree fs _ _ _ _ _ _ _ _ h

private theorem sfFoldWpEnvX_le_append : ∀ (p q : List Fn), ((p ++ q).map Fn.name).Nodup →
    Env.le (sfFoldWpEnvX q) (sfFoldWpEnvX (p ++ q))
  | [], _, _ => fun _ _ _ _ _ _ _ h => h
  | _ :: xs, q, hnd =>
    let ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    fun g a b args m Q X h =>
      sfFoldWpEnvX_le_step hx g a b args m Q X (sfFoldWpEnvX_le_append xs q hxs g a b args m Q X h)

private theorem nodup_reverse_s {α : Type _} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => by
    rw [List.reverse_cons]
    refine List.nodup_append.mpr ⟨nodup_reverse_s (List.nodup_cons.mp h).2, by simp, ?_⟩
    intro a ha b hb heq; rcases List.mem_singleton.mp hb with rfl; subst heq
    exact (List.nodup_cons.mp h).1 (List.mem_reverse.mp ha)

private theorem sfFoldWpEnvX_rev_le_foldFnEnv {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    (hx0 : EnvXFree Γ₀) :
    ∀ {rev fns : List Fn}, (fns.map Fn.name).Nodup → List.Sublist rev.reverse fns →
      Env.le (sfFoldWpEnvX rev) (foldFnEnv ro Ψ Γ₀ fns)
  | [], _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | f :: r, fns, hnd, hsub, g, a, b, xs, m, Q, E', h => by
    rw [List.reverse_cons] at hsub
    dsimp only [sfFoldWpEnvX] at h
    by_cases hg : g = f.name
    · rw [ite_eq_left hg] at h; subst hg; rcases h with ⟨rfl, rfl, hwp⟩
      have hfFns : f ∈ fns := hsub.subset (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨preR, postR, hsp⟩ := List.append_of_mem hfFns
      have hndSp : ((preR ++ f :: postR).map Fn.name).Nodup := hsp ▸ hnd
      have hPreSub : List.Sublist r.reverse preR := sublist_prefix_of_nodup_s hndSp (hsp ▸ hsub)
      have hndApp : (preR.map Fn.name ++ f.name :: postR.map Fn.name).Nodup := by
        simpa [List.map_append] using hndSp
      have hndPreR : (preR.map Fn.name).Nodup := (List.nodup_append.mp hndApp).1
      have hnotPost : f.name ∉ postR.map Fn.name :=
        (List.nodup_cons.mp (List.nodup_append.mp hndApp).2.1).1
      have hwpR : f.body.wp (foldFnEnv ro Ψ Γ₀ preR) xs m Q (fun _ _ _ _ => False) :=
        wp_env_mono (sfFoldWpEnvX_rev_le_foldFnEnv hx0 hndPreR hPreSub) _ m hwp
      rw [hsp]
      exact foldFnEnv_intro_split hx0 hnotPost (FullWpCanon.func_wp_to_wpRoInd hwpR)
    · rw [ite_eq_right hg] at h
      exact sfFoldWpEnvX_rev_le_foldFnEnv hx0 hnd
        ((List.sublist_append_left r.reverse [f]).trans hsub) g a b xs m Q E'
        (sfFoldWpEnvX_xFree r _ _ _ _ _ _ _ _ h)

private theorem list_sublist_filter_s {α : Type _} (p : α → Bool) :
    ∀ {l₁ l₂ : List α}, List.Sublist l₁ l₂ → List.Sublist (l₁.filter p) (l₂.filter p)
  | _, _, .slnil => .slnil
  | _, _, .cons a h => by
    simp only [List.filter_cons]; split
    · exact .cons a (list_sublist_filter_s p h)
    · exact list_sublist_filter_s p h
  | _, _, .cons_cons a h => by
    simp only [List.filter_cons]; split
    · exact .cons_cons a (list_sublist_filter_s p h)
    · exact list_sublist_filter_s p h

private theorem sfQuotPrefixRaw_sub_rtCoreEnv_s :
    List.Sublist sfQuotPrefixRawFns lkSfRtCoreEnv_fns := by
  dsimp only [sfQuotPrefixRawFns, lkSfRtCoreEnv_fns]
  have hL : List.Sublist (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++
      lkSfEnvLocalRt_fns ++ lkStd3CleanCache_fns)
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
        lkStd3CleanCache_fns ++ Env.WhnfCore.lkWhnfCore_fns ++ Env.C0pp1Prelude.lkC0pp1Util_fns ++
        Runtime.RbMap.lkRbMap_fns ++ lkSfBufferCore_fns ++ Core.ExprMap.lkExprMap_fns ++
        TypeChecker.LocalCtx.lkLocalCtx_fns) := by
    iterate 6 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    exact List.Sublist.refl _
  exact ((hL.append (List.Sublist.refl lkQuot_fns)).trans (List.sublist_append_left _ _)).trans
    (List.sublist_append_left _ _)

private theorem sfQuotLivePrefix_nodup_s (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfQuotLivePrefixFns.map Fn.name).Nodup :=
  hnd.sublist ((sublist_rtLive_filter_split sfQuotPrefixRaw_sub_rtCoreEnv_s).map Fn.name)

public section

theorem sfQuotWpEnv_conj : SfEnvConj sfQuotWpEnv := by
  have hwf : ∀ f ∈ sfQuotLivePrefixFns.reverse, f.Wf := fun f hf =>
    lkSfRtCoreEnv_fns_wf f (sfQuotPrefixRaw_sub_rtCoreEnv_s.subset
      (List.mem_filter.mp (List.mem_reverse.mp hf)).1)
  unfold sfQuotWpEnv; generalize sfQuotLivePrefixFns.reverse = revL at hwf ⊢
  exact sfFoldWpEnvX_conj revL hwf

theorem sfQuotWpEnv_postMono : EnvPostMono sfQuotWpEnv := by
  unfold sfQuotWpEnv; generalize sfQuotLivePrefixFns.reverse = revL
  exact sfFoldWpEnvX_postMono revL

theorem sfQuotWpEnv_xFree : EnvXFree sfQuotWpEnv := by
  unfold sfQuotWpEnv; generalize sfQuotLivePrefixFns.reverse = revL
  exact sfFoldWpEnvX_xFree revL

theorem sfQuotWpEnv_le_sfCanonΓL1 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    Env.le sfQuotWpEnv (sfCanonΓL1 lkSfRtLiveMod ro) := by
  have hsub : List.Sublist sfQuotLivePrefixFns.reverse.reverse lkSfRtLiveMod.fns := by
    rw [List.reverse_reverse]
    exact sublist_rtLive_filter_split sfQuotPrefixRaw_sub_rtCoreEnv_s
  unfold sfQuotWpEnv sfCanonΓL1
  generalize sfQuotLivePrefixFns.reverse = revL at hsub ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hsub ⊢
  exact sfFoldWpEnvX_rev_le_foldFnEnv (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hsub

theorem sfQuotWp_has_of_sub (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {callees : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hSub : List.Sublist (callees ++ [f]) sfQuotPrefixRawFns)
    (hLive : ((callees ++ [f]).map Fn.name).all sfIsLiveName = true)
    (hfWf : f.Wf)
    (hCalls : Module.checkFnsCallsOk [] (callees.map Fn.sig) [] [f] = true)
    (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp sfQuotWpEnv f.body xs m Q (fun _ _ _ _ => False)) :
    sfQuotWpEnv.Has f.name S := by
  have hSubF : List.Sublist (callees ++ [f]) sfQuotLivePrefixFns := by
    have h0 := list_sublist_filter_s (fun g : Fn => sfIsLiveName g.name) hSub
    have hEq : (callees ++ [f]).filter (fun g => sfIsLiveName g.name) = callees ++ [f] :=
      List.filter_eq_self.mpr fun g hg => List.all_eq_true.mp hLive g.name (List.mem_map_of_mem hg)
    rw [hEq] at h0; exact h0
  have hndS := sfQuotLivePrefix_nodup_s hnd
  have hcalls : f.callsOk (callees.map Fn.sig) [] := by
    simpa using Module.checkFnsCallsOk_ok [] (callees.map Fn.sig) [] [f] [] f [] hCalls rfl
  unfold sfQuotWpEnv at hWp ⊢
  generalize sfQuotLivePrefixFns = subL at hSubF hndS hWp ⊢
  have hfMem : f ∈ subL := hSubF.subset (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hfMem
  have hndSp : ((pre ++ f :: post).map Fn.name).Nodup := hsp ▸ hndS
  have hCalSub : List.Sublist callees pre := sublist_prefix_of_nodup_s hndSp (hsp ▸ hSubF)
  have hndApp : (pre.map Fn.name ++ f.name :: post.map Fn.name).Nodup := by
    simpa [List.map_append] using hndSp
  have hPreNotFPost : ∀ g ∈ pre.map Fn.name, g ∉ (f :: post).map Fn.name := fun g hg hm =>
    (List.nodup_append.mp hndApp).2.2 g hg g hm rfl
  have hspRev : subL.reverse = post.reverse ++ f :: pre.reverse := by
    rw [hsp, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
  have hndRev : ((post.reverse ++ f :: pre.reverse).map Fn.name).Nodup := by
    rw [← hspRev, List.map_reverse]; exact nodup_reverse_s hndS
  intro xs m Q X hs
  have hwp0 := hWp xs m Q (hxf xs m Q X _ hs)
  have hwpPre : f.body.wp (sfFoldWpEnvX pre.reverse) xs m Q (fun _ _ _ _ => False) := by
    refine func_wp_callsOk_noExit_conseq hfWf hcalls (fun g a b hmem x m' P' E' hG => ?_) hwp0
    obtain ⟨c, hc, hsig⟩ := List.mem_map.mp hmem
    have hnm : c.name = g := congrArg Prod.fst hsig
    have hnin : g ∉ (post.reverse ++ [f]).map Fn.name := fun hm => by
      apply hPreNotFPost g (hnm ▸ List.mem_map_of_mem (hCalSub.subset hc))
      rw [List.map_append] at hm
      rcases List.mem_append.mp hm with hp | hf1
      · rw [List.map_reverse] at hp; exact List.mem_cons_of_mem _ (List.mem_reverse.mp hp)
      · exact List.mem_singleton.mp hf1 ▸ List.mem_cons_self
    rw [hspRev] at hG
    have hG' : sfFoldWpEnvX ((post.reverse ++ [f]) ++ pre.reverse) g a b x m' P' E' := by
      simpa [List.append_assoc] using hG
    rw [sfFoldWpEnvX_eq_of_not_mem hnin] at hG'; exact hG'
  rw [hspRev]
  refine sfFoldWpEnvX_le_append post.reverse (f :: pre.reverse) hndRev _ _ _ _ _ _ _ ?_
  dsimp only [sfFoldWpEnvX]; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, hwpPre⟩

theorem sfL1WpEnv_conj : SfEnvConj sfL1WpEnv := by
  have hwf : ∀ f ∈ sfL1CoreLiveFns.reverse, f.Wf := fun f hf =>
    lkSfRtCoreEnv_fns_wf f (List.mem_filter.mp (List.mem_reverse.mp hf)).1
  unfold sfL1WpEnv; generalize sfL1CoreLiveFns.reverse = revL at hwf ⊢
  exact sfFoldWpEnvX_conj revL hwf

theorem sfL1WpEnv_postMono : EnvPostMono sfL1WpEnv := by
  unfold sfL1WpEnv; generalize sfL1CoreLiveFns.reverse = revL
  exact sfFoldWpEnvX_postMono revL

theorem sfL1WpEnv_xFree : EnvXFree sfL1WpEnv := by
  unfold sfL1WpEnv; generalize sfL1CoreLiveFns.reverse = revL
  exact sfFoldWpEnvX_xFree revL

theorem sfL1WpEnv_le_sfCanonΓL1 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    Env.le sfL1WpEnv (sfCanonΓL1 lkSfRtLiveMod ro) := by
  have hsub : List.Sublist sfL1CoreLiveFns.reverse.reverse lkSfRtLiveMod.fns := by
    rw [List.reverse_reverse]
    exact sublist_rtLive_filter_split (List.Sublist.refl lkSfRtCoreEnv_fns)
  unfold sfL1WpEnv sfCanonΓL1
  generalize sfL1CoreLiveFns.reverse = revL at hsub ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hsub ⊢
  exact sfFoldWpEnvX_rev_le_foldFnEnv (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hsub

theorem sfL1Wp_has_of_sub (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {callees : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hSub : List.Sublist (callees ++ [f]) lkSfRtCoreEnv_fns)
    (hLive : ((callees ++ [f]).map Fn.name).all sfIsLiveName = true)
    (hfWf : f.Wf)
    (hCalls : Module.checkFnsCallsOk [] (callees.map Fn.sig) [] [f] = true)
    (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp sfL1WpEnv f.body xs m Q (fun _ _ _ _ => False)) :
    sfL1WpEnv.Has f.name S := by
  have hSubF : List.Sublist (callees ++ [f]) sfL1CoreLiveFns := by
    have h0 := list_sublist_filter_s (fun g : Fn => sfIsLiveName g.name) hSub
    have hEq : (callees ++ [f]).filter (fun g => sfIsLiveName g.name) = callees ++ [f] :=
      List.filter_eq_self.mpr fun g hg => List.all_eq_true.mp hLive g.name (List.mem_map_of_mem hg)
    rw [hEq] at h0; exact h0
  have hndS : (sfL1CoreLiveFns.map Fn.name).Nodup :=
    hnd.sublist ((sublist_rtLive_filter_split (List.Sublist.refl lkSfRtCoreEnv_fns)).map Fn.name)
  have hcalls : f.callsOk (callees.map Fn.sig) [] := by
    simpa using Module.checkFnsCallsOk_ok [] (callees.map Fn.sig) [] [f] [] f [] hCalls rfl
  unfold sfL1WpEnv at hWp ⊢
  generalize sfL1CoreLiveFns = subL at hSubF hndS hWp ⊢
  have hfMem : f ∈ subL := hSubF.subset (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hfMem
  have hndSp : ((pre ++ f :: post).map Fn.name).Nodup := hsp ▸ hndS
  have hCalSub : List.Sublist callees pre := sublist_prefix_of_nodup_s hndSp (hsp ▸ hSubF)
  have hndApp : (pre.map Fn.name ++ f.name :: post.map Fn.name).Nodup := by
    simpa [List.map_append] using hndSp
  have hPreNotFPost : ∀ g ∈ pre.map Fn.name, g ∉ (f :: post).map Fn.name := fun g hg hm =>
    (List.nodup_append.mp hndApp).2.2 g hg g hm rfl
  have hspRev : subL.reverse = post.reverse ++ f :: pre.reverse := by
    rw [hsp, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
  have hndRev : ((post.reverse ++ f :: pre.reverse).map Fn.name).Nodup := by
    rw [← hspRev, List.map_reverse]; exact nodup_reverse_s hndS
  intro xs m Q X hs
  have hwp0 := hWp xs m Q (hxf xs m Q X _ hs)
  have hwpPre : f.body.wp (sfFoldWpEnvX pre.reverse) xs m Q (fun _ _ _ _ => False) := by
    refine func_wp_callsOk_noExit_conseq hfWf hcalls (fun g a b hmem x m' P' E' hG => ?_) hwp0
    obtain ⟨c, hc, hsig⟩ := List.mem_map.mp hmem
    have hnm : c.name = g := congrArg Prod.fst hsig
    have hnin : g ∉ (post.reverse ++ [f]).map Fn.name := fun hm => by
      apply hPreNotFPost g (hnm ▸ List.mem_map_of_mem (hCalSub.subset hc))
      rw [List.map_append] at hm
      rcases List.mem_append.mp hm with hp | hf1
      · rw [List.map_reverse] at hp; exact List.mem_cons_of_mem _ (List.mem_reverse.mp hp)
      · exact List.mem_singleton.mp hf1 ▸ List.mem_cons_self
    rw [hspRev] at hG
    have hG' : sfFoldWpEnvX ((post.reverse ++ [f]) ++ pre.reverse) g a b x m' P' E' := by
      simpa [List.append_assoc] using hG
    rw [sfFoldWpEnvX_eq_of_not_mem hnin] at hG'; exact hG'
  rw [hspRev]
  refine sfFoldWpEnvX_le_append post.reverse (f :: pre.reverse) hndRev _ _ _ _ _ _ _ ?_
  dsimp only [sfFoldWpEnvX]; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, hwpPre⟩

end

private theorem sfFoldWpEnvX_embeds_moduleOk_reordered {Γ₁ : Env} {M₁ : Module}
    {ordFns sub : List Fn}
    (hnd : (sub.map Fn.name).Nodup)
    (hM₁ : ModuleOk Γ₁ M₁) (hExt₁ : M₁.externs = []) (hEx₁ : M₁.exits = [])
    (hAllLive : ∀ f ∈ M₁.fns, sfIsLiveName f.name = true)
    (hOrdSub : List.Sublist (ordFns.filter fun f => sfIsLiveName f.name) sub)
    (hOrdAcyc : ∀ f ∈ M₁.fns, ∃ preO postO,
      ordFns = preO ++ f :: postO ∧ f.callsOk (preO.map Fn.sig) []) :
    ∀ f ∈ M₁.fns, ∀ xs m Q E E', Γ₁ f.name f.as f.rs xs m Q E →
      sfFoldWpEnvX sub.reverse f.name f.as f.rs xs m Q E' := by
  have hStrong : ∀ k (hk : k < M₁.fns.length),
      let f := M₁.fns[k]'hk
      ∀ xs m Q E E', Γ₁ f.name f.as f.rs xs m Q E →
        sfFoldWpEnvX sub.reverse f.name f.as f.rs xs m Q E' := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk f xs m Q E E' hΓ₁
      have hfM₁ : f ∈ M₁.fns := List.getElem_mem hk
      obtain ⟨preO, postO, hspO, hcO⟩ := hOrdAcyc f hfM₁
      have hLiveF : sfIsLiveName f.name = true := hAllLive f hfM₁
      have hFiltO : ordFns.filter (fun x => sfIsLiveName x.name) =
          preO.filter (fun x => sfIsLiveName x.name) ++
            f :: postO.filter (fun x => sfIsLiveName x.name) := by
        rw [hspO, List.filter_append, List.filter_cons, hLiveF]; rfl
      have hfSub : f ∈ sub :=
        hOrdSub.subset (hFiltO ▸ List.mem_append_right _ List.mem_cons_self)
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem hfSub
      have hndSp : ((pre ++ f :: post).map Fn.name).Nodup := hsp ▸ hnd
      have hPreSub : List.Sublist (preO.filter fun x => sfIsLiveName x.name) pre :=
        sublist_prefix_of_nodup_s hndSp (hsp ▸ hFiltO ▸ hOrdSub)
      have hndApp : (pre.map Fn.name ++ f.name :: post.map Fn.name).Nodup := by
        simpa [List.map_append] using hndSp
      have hPreNotFPost : ∀ g ∈ pre.map Fn.name, g ∉ (f :: post).map Fn.name := fun g hg hm =>
        (List.nodup_append.mp hndApp).2.2 g hg g hm rfl
      let pre₁ := M₁.fns.take k; let post₁ := M₁.fns.drop (k + 1)
      have hsp₁ : M₁.fns = pre₁ ++ f :: post₁ := by
        have h1 := (List.take_append_drop k M₁.fns).symm
        rw [List.drop_eq_getElem_cons hk] at h1; exact h1
      have hMf := hM₁.fnsOk pre₁ f post₁ hsp₁
      have hc₁ : f.callsOk (pre₁.map Fn.sig) [] := by simpa [hExt₁, hEx₁] using hMf.2.1
      have hcBoth := expr_callsOk_inter_s hc₁ hcO
      have hwpM : Func.wp Γ₁ f.body xs m Q E := hMf.2.2 xs m Q E hΓ₁
      have hspRev : sub.reverse = post.reverse ++ f :: pre.reverse := by
        rw [hsp, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
      have hndRev : ((post.reverse ++ f :: pre.reverse).map Fn.name).Nodup := by
        rw [← hspRev, List.map_reverse]; exact nodup_reverse_s hnd
      have hwpPre : Func.wp (sfFoldWpEnvX pre.reverse) f.body xs m Q (fun _ _ _ _ => False) := by
        refine func_wp_callsOk_noExit_conseq hMf.1 hcBoth (fun g a b hmem x m' P' Ex hG => ?_) hwpM
        obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hmem
        have hm2' : (g, a, b) ∈ preO.map Fn.sig := of_decide_eq_true hm2
        obtain ⟨c, hcPre₁, hsigC⟩ := List.mem_map.mp hm1
        obtain ⟨c', hcPreO, hsigC'⟩ := List.mem_map.mp hm2'
        rcases Prod.mk.inj hsigC with ⟨hnmC, habC⟩
        rcases Prod.mk.inj habC with ⟨haC, hbC⟩
        have hnmC' : c'.name = g := congrArg Prod.fst hsigC'
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hcPre₁
        have hjLt : j < k := by
          have hl : pre₁.length = k := List.length_take_of_le (Nat.le_of_lt hk); omega
        have hjM : j < M₁.fns.length := Nat.lt_trans hjLt hk
        have hgetM : M₁.fns[j]'hjM = c := by rw [← hget]; exact List.getElem_take.symm
        subst hnmC; subst haC; subst hbC
        have hFull := (hgetM ▸ ih j hjLt hjM) x m' P' Ex (fun _ _ _ _ => False) hG
        have hcLive : sfIsLiveName c'.name = true := by
          rw [hnmC']; exact hAllLive c (hgetM ▸ List.getElem_mem hjM)
        have hcPre : c' ∈ pre := hPreSub.subset (List.mem_filter.mpr ⟨hcPreO, hcLive⟩)
        have hnin : c.name ∉ (post.reverse ++ [f]).map Fn.name := fun hm => by
          apply hPreNotFPost c.name (hnmC' ▸ List.mem_map_of_mem hcPre)
          rw [List.map_append] at hm
          rcases List.mem_append.mp hm with hp | hf1
          · rw [List.map_reverse] at hp; exact List.mem_cons_of_mem _ (List.mem_reverse.mp hp)
          · exact List.mem_singleton.mp hf1 ▸ List.mem_cons_self
        rw [hspRev] at hFull
        have hF' : sfFoldWpEnvX ((post.reverse ++ [f]) ++ pre.reverse) c.name c.as c.rs x m' P'
            (fun _ _ _ _ => False) := by simpa [List.append_assoc] using hFull
        rw [sfFoldWpEnvX_eq_of_not_mem hnin] at hF'; exact hF'
      rw [hspRev]
      refine sfFoldWpEnvX_le_append post.reverse (f :: pre.reverse) hndRev _ _ _ _ _ _ _ ?_
      dsimp only [sfFoldWpEnvX]; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, hwpPre⟩
  intro f hfM₁ xs m Q E E' hΓ₁
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfM₁
  exact hStrong k hk xs m Q E E' hΓ₁

private theorem sfFoldWpEnvX_sub_le :
    ∀ {rev1 fns2 : List Fn}, (fns2.map Fn.name).Nodup → List.Sublist rev1.reverse fns2 →
      Env.le (sfFoldWpEnvX rev1) (sfFoldWpEnvX fns2.reverse)
  | [], _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | f :: r, fns2, hnd, hsub, g, a, b, xs, m, Q, E', h => by
    rw [List.reverse_cons] at hsub
    dsimp only [sfFoldWpEnvX] at h
    by_cases hg : g = f.name
    · rw [ite_eq_left hg] at h; subst hg; rcases h with ⟨rfl, rfl, hwp⟩
      have hf2 : f ∈ fns2 := hsub.subset (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf2
      have hndSp : ((pre ++ f :: post).map Fn.name).Nodup := hsp ▸ hnd
      have hPreSub : List.Sublist r.reverse pre := sublist_prefix_of_nodup_s hndSp (hsp ▸ hsub)
      have hndApp : (pre.map Fn.name ++ f.name :: post.map Fn.name).Nodup := by
        simpa [List.map_append] using hndSp
      have hndPre : (pre.map Fn.name).Nodup := (List.nodup_append.mp hndApp).1
      have hspRev : fns2.reverse = post.reverse ++ f :: pre.reverse := by
        rw [hsp, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
      have hndRev : ((post.reverse ++ f :: pre.reverse).map Fn.name).Nodup := by
        rw [← hspRev, List.map_reverse]; exact nodup_reverse_s hnd
      have hwpPre : f.body.wp (sfFoldWpEnvX pre.reverse) xs m Q (fun _ _ _ _ => False) :=
        wp_env_mono (sfFoldWpEnvX_sub_le hndPre hPreSub) _ m hwp
      rw [hspRev]
      refine sfFoldWpEnvX_le_append post.reverse (f :: pre.reverse) hndRev _ _ _ _ _ _ _ ?_
      dsimp only [sfFoldWpEnvX]; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, hwpPre⟩
    · rw [ite_eq_right hg] at h
      exact sfFoldWpEnvX_sub_le hnd ((List.sublist_append_left r.reverse [f]).trans hsub)
        g a b xs m Q E' (sfFoldWpEnvX_xFree r _ _ _ _ _ _ _ _ h)

public section

theorem sfQuotWpEnv_le_sfL1WpEnv (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    Env.le sfQuotWpEnv sfL1WpEnv := by
  have hndL1 : (sfL1CoreLiveFns.map Fn.name).Nodup :=
    hnd.sublist ((sublist_rtLive_filter_split (List.Sublist.refl lkSfRtCoreEnv_fns)).map Fn.name)
  have hsub : List.Sublist sfQuotLivePrefixFns.reverse.reverse sfL1CoreLiveFns := by
    rw [List.reverse_reverse]
    exact list_sublist_filter_s (fun f => sfIsLiveName f.name) sfQuotPrefixRaw_sub_rtCoreEnv_s
  unfold sfQuotWpEnv sfL1WpEnv
  generalize sfQuotLivePrefixFns.reverse = rev1 at hsub ⊢
  generalize sfL1CoreLiveFns = fns2 at hndL1 hsub ⊢
  exact sfFoldWpEnvX_sub_le hndL1 hsub

theorem sfL1WpEnv_embeds_moduleOk {Γ₁ : Env} {M₁ : Module} {ordFns : List Fn}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hM₁ : ModuleOk Γ₁ M₁) (hExt₁ : M₁.externs = []) (hEx₁ : M₁.exits = [])
    (hAllLive : ∀ f ∈ M₁.fns, sfIsLiveName f.name = true)
    (hOrdSub : List.Sublist ordFns lkSfRtCoreEnv_fns)
    (hOrdAcyc : ∀ f ∈ M₁.fns, ∃ preO postO,
      ordFns = preO ++ f :: postO ∧ f.callsOk (preO.map Fn.sig) []) :
    ∀ f ∈ M₁.fns, ∀ xs m Q E E', Γ₁ f.name f.as f.rs xs m Q E →
      sfL1WpEnv f.name f.as f.rs xs m Q E' := by
  have hndL1 : (sfL1CoreLiveFns.map Fn.name).Nodup :=
    hnd.sublist ((sublist_rtLive_filter_split (List.Sublist.refl lkSfRtCoreEnv_fns)).map Fn.name)
  have hSubF : List.Sublist (ordFns.filter fun f => sfIsLiveName f.name) sfL1CoreLiveFns :=
    list_sublist_filter_s (fun f => sfIsLiveName f.name) hOrdSub
  unfold sfL1WpEnv
  generalize sfL1CoreLiveFns = subL at hndL1 hSubF ⊢
  exact sfFoldWpEnvX_embeds_moduleOk_reordered hndL1 hM₁ hExt₁ hEx₁ hAllLive hSubF hOrdAcyc

end

private theorem lkCoreDecl_sub_rtCoreEnv :
    List.Sublist (lkCoreFullMod.fns ++ lkDecl_fns) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  iterate 12 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  exact List.Sublist.refl _

private theorem lkCoreFullMod_sub_rtCoreEnv :
    List.Sublist lkCoreFullMod.fns lkSfRtCoreEnv_fns :=
  (List.sublist_append_left _ _).trans lkCoreDecl_sub_rtCoreEnv

private theorem lkExprMod_sub_coreFullMod :
    List.Sublist Core.Expr.lkExprMod.fns lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, Core.ExprEq.lkExprEqMod]
  iterate 5 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  exact List.Sublist.refl _

private theorem lkDeclMod_sub_rtCoreEnv :
    List.Sublist Env.Decl.lkDeclMod.fns lkSfRtCoreEnv_fns :=
  (lkExprMod_sub_coreFullMod.append (List.Sublist.refl _)).trans lkCoreDecl_sub_rtCoreEnv

private theorem lkCoreDeclQuotBuild_sub_rtCoreEnv :
    List.Sublist (lkCoreFullMod.fns ++ lkDecl_fns ++ lkQuotBuild_fns) lkSfRtCoreEnv_fns := by
  have hQ : List.Sublist lkQuotBuild_fns lkQuot_fns := List.sublist_append_left _ _
  dsimp only [lkSfRtCoreEnv_fns]
  refine List.Sublist.trans (List.Sublist.trans (List.Sublist.append ?_ hQ)
    (List.sublist_append_left _ _)) (List.sublist_append_left _ _)
  iterate 9 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  exact List.Sublist.refl _

private theorem lkCoreFullMod_callsOk {pre f post} (hsp : lkCoreFullMod.fns = pre ++ f :: post) :
    f.callsOk (pre.map Fn.sig) [] := by
  have h := Core.Abstract.lkCoreFullMod_checkAcyclic
  unfold Module.checkAcyclic at h
  have h2 := (Bool.and_eq_true _ _).mp h
  simpa [lkCoreFullMod] using
    Module.checkFnsCallsOk_ok [] [] [] lkCoreFullMod.fns pre f post h2.2 hsp

private theorem lkDeclMod_callsOk {pre f post} (hsp : Env.Decl.lkDeclMod.fns = pre ++ f :: post) :
    f.callsOk (pre.map Fn.sig) [] := by
  have hwf : AllFns Fn.Wf Env.Decl.lkDeclMod.fns := by
    have hMem : ∀ g ∈ Env.Decl.lkDeclMod.fns, g.Wf :=
      fun g hg => lkSfRtCoreEnv_fns_wf g (lkDeclMod_sub_rtCoreEnv.subset hg)
    generalize Env.Decl.lkDeclMod.fns = fs at hMem ⊢
    induction fs with
    | nil => trivial
    | cons a as ih =>
      exact ⟨hMem a List.mem_cons_self, ih fun g hg => hMem g (List.mem_cons_of_mem _ hg)⟩
  simpa [Env.Decl.lkDeclMod] using
    (module_callsOk_of_checkAcyclicTrie Env.Decl.lkDeclMod_checkAcyclic hwf pre f post hsp).2

public section
@[expose] def sfCoreNoEmFns : List Fn :=
  lkCoreCertMod.fns ++ lkCoreHashMap_fns ++ lkCoreAlgBase_fns ++ lkCoreAlgLevelInst_fns

@[expose] def sfCoreDead25 : List Sym :=
  [ "c0_zero_words", "c0_calloc", "c0_freezero", "c0_mheap_usable_size", "lk_array_size"
  , "lk_level_depth", "lk_level_mk_mvar", "lk_expr_approx_depth", "lk_expr_has_level_mvar"
  , "lk_expr_mk_mvar", "lk_expr_update_sort", "lk_expr_update_const", "lk_expr_is_atomic"
  , "lk_name_get_root", "lk_name_quick_cmp", "lk_name_quick_lt", "lk_name_erase_macro_scopes"
  , "lk_name_append", "lk_expr_mk_arrow", "lk_expr_is_arrow", "lk_expr_abstract1"
  , "lk_expr_abstract_range", "lk_expr_abstract_array", "lk_level_get_undef_param"
  , "lk_expr_apply_beta" ]

@[expose] def sfCoreLiveCertFns : List Fn :=
  sfCoreNoEmFns.filter fun f => !sfCoreDead25.contains f.name
end

private theorem mem_core_of_mh {g : Fn} (h : g ∈ c0MultiHeapMod.fns) : g ∈ lkCoreFullMod.fns := by
  have h1 : g ∈ lkMpzBridgeMod.fns := by
    simp only [lkMpzBridgeMod, List.mem_append]; exact Or.inl (Or.inl (Or.inl h))
  simp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))))

private theorem mem_expr_of_mh {g : Fn} (h : g ∈ c0MultiHeapMod.fns) :
    g ∈ Core.Expr.lkExprMod.fns := by
  have h1 : g ∈ lkMpzBridgeMod.fns := by
    simp only [lkMpzBridgeMod, List.mem_append]; exact Or.inl (Or.inl (Or.inl h))
  simp only [Core.Expr.lkExprMod, lkLevelMod, lkNameMod, List.mem_append]
  exact Or.inl (Or.inl (Or.inl h1))

private meta def findFnMemProof (fnTy target : Lean.Expr) :
    Nat → Lean.Expr → Lean.MetaM (Option Lean.Expr)
  | 0, _ => return none
  | fuel + 1, l => do
    let u1 : Lean.Level := .succ .zero
    if l.isAppOfArity ``HAppend.hAppend 6 then
      let a := l.getArg! 4; let b := l.getArg! 5
      if let some p ← findFnMemProof fnTy target fuel a then
        return some (Lean.mkApp5 (.const ``List.mem_append_left [u1]) fnTy target a b p)
      if let some p ← findFnMemProof fnTy target fuel b then
        return some (Lean.mkApp5 (.const ``List.mem_append_right [u1]) fnTy target a b p)
      return none
    else if l.isAppOfArity ``List.append 3 then
      let a := l.getArg! 1; let b := l.getArg! 2
      if let some p ← findFnMemProof fnTy target fuel a then
        return some (Lean.mkApp5 (.const ``List.mem_append_left [u1]) fnTy target a b p)
      if let some p ← findFnMemProof fnTy target fuel b then
        return some (Lean.mkApp5 (.const ``List.mem_append_right [u1]) fnTy target a b p)
      return none
    else if l.isAppOfArity ``List.cons 3 then
      let h := l.getArg! 1; let t := l.getArg! 2
      if h == target then
        return some (Lean.mkApp3 (.const ``List.mem_cons_self [u1]) fnTy target t)
      if let some p ← findFnMemProof fnTy target fuel t then
        return some (Lean.mkApp5 (.const ``List.mem_cons_of_mem [u1]) fnTy h target t p)
      return none
    else if l.isAppOf ``List.nil then
      return none
    else if l.isAppOfArity ``LeanQbe.T.Module.fns 1 then
      if let some m' ← Lean.Meta.unfoldDefinition? (l.getArg! 0) then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← findFnMemProof fnTy target fuel (m'.getAppArgs[0]!)
      return none
    else if let .proj _ 0 m := l then
      if let some m' ← Lean.Meta.unfoldDefinition? m then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← findFnMemProof fnTy target fuel (m'.getAppArgs[0]!)
      return none
    else if l.isConst then
      if let some l' ← Lean.Meta.unfoldDefinition? l then
        return ← findFnMemProof fnTy target fuel l'
      return none
    else
      return none

local elab "core_mem" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← g.getType
  if !ty.isAppOfArity ``Membership.mem 5 then
    throwError "core_mem: expected membership goal, got {ty}"
  let fnTy := ty.getArg! 0
  let listExpr := ty.getArg! 3
  let target := ty.getArg! 4
  let some proof ← findFnMemProof fnTy target 500 listExpr
    | throwError "core_mem: could not find {target} in {listExpr}"
  g.assign proof

private theorem sfCoreNoEmFns_sub_coreFullMod :
    ∀ g ∈ sfCoreNoEmFns, g ∈ lkCoreFullMod.fns := by
  intro g hg; simp only [sfCoreNoEmFns, lkCoreCertMod, List.mem_append] at hg
  rcases hg with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7)
  · exact mem_core_of_mh h0
  · simp only [lkCoreLeanObj_fns, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      core_mem
  · simp only [lkCoreNameLevel_fns, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> core_mem
  · simp only [lkCoreExprReplace_fns, List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> core_mem
  · simp only [lkCoreStrUpdaters_fns, List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> core_mem
  · simp only [lkCoreHashMap_fns, List.mem_cons, List.not_mem_nil, or_false] at h5
    rcases h5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> core_mem
  · simp only [lkCoreAlgBase_fns, List.mem_cons, List.not_mem_nil, or_false] at h6
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> core_mem
  · simp only [lkCoreAlgLevelInst_fns, List.mem_cons, List.not_mem_nil, or_false] at h7
    rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> core_mem

private theorem sfCoreLiveCertMod_checkAcyclic :
    ({ fns := sfCoreLiveCertFns, externs := [], exits := [] } : Module).checkAcyclicTrie =
      true := by t_kernel_rfl

private theorem sfCoreLiveCertFns_all_live :
    sfCoreLiveCertFns.all (fun f => sfIsLiveName f.name) = true := by
  t_kernel_rfl

public section

/-- Embeds all live `lkCoreFullCertMod` (non-`ExprMap`) functions directly into conjunctive
`sfQuotWpEnv` (and hence into `sfCanonΓL1 lkSfRtLiveMod ro`)! -/
theorem sfQuotWpEnv_embeds_coreFullCert (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ f ∈ sfCoreLiveCertFns, ∀ xs m Q E E',
      lkCoreFullCertEnv f.name f.as f.rs xs m Q E →
      sfQuotWpEnv f.name f.as f.rs xs m Q E' := by
  have hOk := moduleOk_of_reordered_subset lkCoreFullCertMod_moduleOk sfCoreLiveCertMod_checkAcyclic
    (fun f hf => List.mem_append_left _ (List.mem_filter.mp hf).1)
  have hOrd : List.Sublist (lkCoreFullMod.fns.filter fun f => sfIsLiveName f.name)
      sfQuotLivePrefixFns := by
    refine list_sublist_filter_s _ ?_
    dsimp only [sfQuotPrefixRawFns]
    iterate 5 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    exact List.Sublist.refl _
  have hndS := sfQuotLivePrefix_nodup_s hnd
  unfold sfQuotWpEnv
  generalize sfQuotLivePrefixFns = subL at hOrd hndS ⊢
  exact sfFoldWpEnvX_embeds_moduleOk_reordered hndS hOk rfl rfl
    (fun g hg => List.all_eq_true.mp sfCoreLiveCertFns_all_live g hg)
    hOrd
    (fun g hg => by
      obtain ⟨preO, postO, hspO⟩ :=
        List.append_of_mem (sfCoreNoEmFns_sub_coreFullMod g (List.mem_filter.mp hg).1)
      exact ⟨preO, postO, hspO, lkCoreFullMod_callsOk hspO⟩)

theorem sfCanonΓL1_embeds_coreFullCert (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ f ∈ sfCoreLiveCertFns, ∀ xs m Q E E',
      lkCoreFullCertEnv f.name f.as f.rs xs m Q E →
      sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m Q E' :=
  fun f hf xs m Q E E' hΓ => sfQuotWpEnv_le_sfCanonΓL1 ro hnd f.name f.as f.rs xs m Q E'
    (sfQuotWpEnv_embeds_coreFullCert hnd f hf xs m Q E E' hΓ)

end

public section
@[expose] def sfEnvDeclPrefixFns : List Fn :=
  c0MultiHeapMod.fns ++ lkEnvRuntime_fns ++ lkEnvDeclFull_fns

@[expose] def sfEnvDeclDead26 : List Sym :=
  [ "c0_zero_words", "c0_calloc", "c0_freezero", "c0_mheap_usable_size", "lk_ctor_num_objs"
  , "lk_array_size", "lk_rh_is_opaque", "lk_rh_is_abbrev", "lk_rh_lt", "lk_defn_val_all"
  , "lk_thm_val_all", "lk_opaque_val_mk", "lk_opaque_val_all", "lk_quot_val_kind"
  , "lk_rec_val_all", "lk_cinfo_mk_opaque", "lk_cinfo_is_partial", "lk_cinfo_is_thm"
  , "lk_cinfo_is_ax", "lk_cinfo_is_opaque", "lk_cinfo_is_quot", "lk_decl_mk_opaque"
  , "lk_decl_mk_mutual_defn", "lk_decl_is_unsafe", "lk_induct_val_num_ctors"
  , "lk_induct_val_is_non_rec_structure" ]

@[expose] def sfEnvDeclLiveFns : List Fn :=
  sfEnvDeclPrefixFns.filter fun f => !sfEnvDeclDead26.contains f.name
end

private theorem sfEnvDeclPrefixFns_sub_declMod :
    ∀ g ∈ sfEnvDeclPrefixFns, g ∈ Env.Decl.lkDeclMod.fns := by
  intro g hg
  simp only [sfEnvDeclPrefixFns, Env.Decl.lkDeclMod, List.mem_append] at hg ⊢
  rcases hg with (h0 | h1) | h2
  · exact Or.inl (mem_expr_of_mh h0)
  · refine Or.inl ?_
    simp only [lkEnvRuntime_fns, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> core_mem
  · exact Or.inr h2

private theorem sfEnvDeclLiveMod_checkAcyclic :
    ({ fns := sfEnvDeclLiveFns, externs := [], exits := [] } : Module).checkAcyclicTrie = true := by
  t_kernel_rfl

private theorem sfEnvDeclLiveFns_all_live :
    sfEnvDeclLiveFns.all (fun f => sfIsLiveName f.name) = true := by
  t_kernel_rfl

public section

/-- Embeds all live `Env/Decl` + `Env/Runtime` functions directly from `lkEnvCertMod_moduleOk`
into conjunctive `sfQuotWpEnv` (and hence into `sfCanonΓL1 lkSfRtLiveMod ro`)! -/
theorem sfQuotWpEnv_embeds_envDeclCert (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ f ∈ sfEnvDeclLiveFns, ∀ xs m Q E E',
      lkEnvCertEnv f.name f.as f.rs xs m Q E →
      sfQuotWpEnv f.name f.as f.rs xs m Q E' := by
  have hOk := moduleOk_of_reordered_subset lkEnvCertMod_moduleOk sfEnvDeclLiveMod_checkAcyclic
    (fun f hf => by
      have hg := (List.mem_filter.mp hf).1
      dsimp only [lkEnvCertMod, sfEnvDeclPrefixFns] at hg ⊢
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg)))
  have hOrd : List.Sublist (Env.Decl.lkDeclMod.fns.filter fun f => sfIsLiveName f.name)
      sfQuotLivePrefixFns := by
    refine list_sublist_filter_s _ ?_
    have h1 : List.Sublist (Core.Expr.lkExprMod.fns ++ lkDecl_fns)
        (lkCoreFullMod.fns ++ lkDecl_fns) :=
      lkExprMod_sub_coreFullMod.append (List.Sublist.refl _)
    dsimp only [sfQuotPrefixRawFns]
    refine List.Sublist.trans h1 ?_
    iterate 4 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    exact List.Sublist.refl _
  have hndS := sfQuotLivePrefix_nodup_s hnd
  unfold sfQuotWpEnv
  generalize sfQuotLivePrefixFns = subL at hOrd hndS ⊢
  exact sfFoldWpEnvX_embeds_moduleOk_reordered hndS hOk rfl rfl
    (fun g hg => List.all_eq_true.mp sfEnvDeclLiveFns_all_live g hg)
    hOrd
    (fun g hg => by
      obtain ⟨preO, postO, hspO⟩ :=
        List.append_of_mem (sfEnvDeclPrefixFns_sub_declMod g (List.mem_filter.mp hg).1)
      exact ⟨preO, postO, hspO, lkDeclMod_callsOk hspO⟩)

theorem sfCanonΓL1_embeds_envDeclCert (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ f ∈ sfEnvDeclLiveFns, ∀ xs m Q E E',
      lkEnvCertEnv f.name f.as f.rs xs m Q E →
      sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m Q E' :=
  fun f hf xs m Q E E' hΓ => sfQuotWpEnv_le_sfCanonΓL1 ro hnd f.name f.as f.rs xs m Q E'
    (sfQuotWpEnv_embeds_envDeclCert hnd f hf xs m Q E E' hΓ)

end

public section
@[expose] def sfQuotBuildLiveFns : List Fn :=
  lkQuotBuildCertMod.fns.filter fun f => !sfCoreDead25.contains f.name
end

private theorem sfQuotBuildLiveMod_checkAcyclic :
    ({ fns := sfQuotBuildLiveFns, externs := [], exits := [] } : Module).checkAcyclicTrie =
      true := by t_kernel_rfl

private theorem sfQuotBuildLiveFns_all_live :
    sfQuotBuildLiveFns.all (fun f => sfIsLiveName f.name) = true := by
  t_kernel_rfl

private theorem lkQuotDeclDeps_sub_decl :
    ∀ g ∈ lkQuotDeclDeps_fns, g ∈ lkDecl_fns := by
  intro g hg
  simp only [lkQuotDeclDeps_fns, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> core_mem

public section

/-- Embeds all `17` `lkQuotBuild_fns` + dependencies directly from `lkQuotBuildCertMod_moduleOk`
into conjunctive `sfQuotWpEnv` (and hence into `sfCanonΓL1 lkSfRtLiveMod ro`)! -/
theorem sfQuotWpEnv_embeds_quotBuildCert (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ f ∈ sfQuotBuildLiveFns, ∀ xs m Q E E',
      lkQuotBuildCertEnv f.name f.as f.rs xs m Q E →
      sfQuotWpEnv f.name f.as f.rs xs m Q E' := by
  have hOk := moduleOk_of_reordered_subset lkQuotBuildCertMod_moduleOk
    sfQuotBuildLiveMod_checkAcyclic (fun _ hf => (List.mem_filter.mp hf).1)
  have hOrd : List.Sublist ((lkCoreFullMod.fns ++ lkDecl_fns ++ lkQuotBuild_fns).filter
      fun f => sfIsLiveName f.name) sfQuotLivePrefixFns := by
    refine list_sublist_filter_s _ ?_
    have hQ : List.Sublist lkQuotBuild_fns lkQuot_fns := List.sublist_append_left _ _
    dsimp only [sfQuotPrefixRawFns]
    refine List.Sublist.append ?_ hQ
    iterate 3 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    exact List.Sublist.refl _
  have hndS := sfQuotLivePrefix_nodup_s hnd
  unfold sfQuotWpEnv
  generalize sfQuotLivePrefixFns = subL at hOrd hndS ⊢
  exact sfFoldWpEnvX_embeds_moduleOk_reordered hndS hOk rfl rfl
    (fun g hg => List.all_eq_true.mp sfQuotBuildLiveFns_all_live g hg)
    hOrd
    (fun g hg => by
      have hgQb : g ∈ lkQuotBuildCertMod.fns := (List.mem_filter.mp hg).1
      simp only [lkQuotBuildCertMod, List.mem_append] at hgQb
      rcases hgQb with (h0 | h1) | h2
      · obtain ⟨preC, postC, hspC⟩ := List.append_of_mem
          (sfCoreNoEmFns_sub_coreFullMod g (by simp [sfCoreNoEmFns, h0]))
        exact ⟨preC, postC ++ lkDecl_fns ++ lkQuotBuild_fns,
          by simp [hspC, List.append_assoc], lkCoreFullMod_callsOk hspC⟩
      · obtain ⟨preD, postD, hspD⟩ := List.append_of_mem (lkQuotDeclDeps_sub_decl g h1)
        have hspDM : Env.Decl.lkDeclMod.fns = (Core.Expr.lkExprMod.fns ++ preD) ++ g :: postD := by
          simp [Env.Decl.lkDeclMod, hspD, List.append_assoc]
        have hcD := lkDeclMod_callsOk hspDM
        refine ⟨lkCoreFullMod.fns ++ preD, postD ++ lkQuotBuild_fns,
          by simp [hspD, List.append_assoc], expr_callsOk_mono_s (fun s hs => ?_) hcD⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
        exact List.mem_map_of_mem (by
          rcases List.mem_append.mp hc with hE | hP
          · exact List.mem_append_left _ (lkExprMod_sub_coreFullMod.subset hE)
          · exact List.mem_append_right _ hP)
      · obtain ⟨preQ, postQ, hspQ⟩ := List.append_of_mem h2
        have hspQb : lkQuotBuildCertMod.fns =
            (lkCoreCertMod.fns ++ lkQuotDeclDeps_fns ++ preQ) ++ g :: postQ := by
          simp [lkQuotBuildCertMod, hspQ, List.append_assoc]
        have hcQ : g.callsOk ((lkCoreCertMod.fns ++ lkQuotDeclDeps_fns ++ preQ).map Fn.sig) [] := by
          simpa [lkQuotBuildCertMod] using (lkQuotBuildCertMod_moduleOk.fnsOk _ g _ hspQb).2.1
        refine ⟨lkCoreFullMod.fns ++ lkDecl_fns ++ preQ, postQ,
          by simp [hspQ, List.append_assoc], expr_callsOk_mono_s (fun s hs => ?_) hcQ⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
        exact List.mem_map_of_mem (by
          simp only [List.mem_append] at hc ⊢
          rcases hc with (h0 | h1) | hP
          · exact Or.inl (Or.inl (sfCoreNoEmFns_sub_coreFullMod c (by simp [sfCoreNoEmFns, h0])))
          · exact Or.inl (Or.inr (lkQuotDeclDeps_sub_decl c h1))
          · exact Or.inr hP))

theorem sfCanonΓL1_embeds_quotBuildCert (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ f ∈ sfQuotBuildLiveFns, ∀ xs m Q E E',
      lkQuotBuildCertEnv f.name f.as f.rs xs m Q E →
      sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m Q E' :=
  fun f hf xs m Q E E' hΓ => sfQuotWpEnv_le_sfCanonΓL1 ro hnd f.name f.as f.rs xs m Q E'
    (sfQuotWpEnv_embeds_quotBuildCert hnd f hf xs m Q E E' hΓ)

end

/-! ## 4. Local-Only `LkEnv`, `Quot`, & `AddDecl` Specifications -/

public section

/-- Local-only `lk_env_add_const` spec (`allowOw = 0#32`, `0` `lk_up_*`!). -/
@[expose] def sfEnvAddConstLocalSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, ci, ()) m Q X =>
    lkSfEnvInsertCoreLocalSpec (rt, pool, env, ci, 0#32, ()) m Q X

/-- Local-only `lk_env_set_const` spec (`allowOw = 1#32`, `0` `lk_up_*`!). -/
@[expose] def sfEnvSetConstLocalSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, ci, ()) m Q X =>
    lkSfEnvInsertCoreLocalSpec (rt, pool, env, ci, 1#32, ()) m Q X

/-- Local-only `lk_env_find_rt` spec (ignoring `_rt`, `0` `lk_up_*`!). -/
@[expose] def sfEnvFindRtLocalSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_rt, pool, env, nm, ()) m Q X => lkSfEnvFindLocalSpec (pool, env, nm, ()) m Q X

/-- Local-only `lean::quot_check_fresh` spec (`lkSfEnvContainsLocalSpec`). -/
@[expose] def sfQuotCheckFreshLocalSpec : Spec [i64, i64, i64, i64] [.bool, i32] :=
  fun (_rt, pool, env, nm, ()) m Q _ =>
    lkCps lkSfEnvContainsLocalSpec (pool, env, nm, ()) (fun (c, ()) m1 =>
      if c ≠ 0#32 then Q (false, 2#32, ()) m1 else Q (true, 0#32, ()) m1) m

/-- Parametric `lean::env_add_quot` spec (`S_isQ`, `S_fresh`, `S_add` parameterized so both
local-only and `0`-upstream specs share the exact same WP proof!). -/
@[expose] def sfLeanEnvAddQuotGenSpec
    (S_isQ : Spec [i64] [i32]) (S_fresh : Spec [i64, i64, i64, i64] [.bool, i32])
    (S_add : Spec [i64, i64, i64, i64] [i32]) : Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, pool, env, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      lkDecList rt os (fun () m'' => Q (false, e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      lkQuotRbUnwind rt pool env n2 n1 n0 os (fun () m'' => Q (false, e, ()) m'') m'
    if rt = 0#64 ∨ env = 0#64 then Q (false, 13#32, ()) m
    else lkCps S_isQ (env, ()) (fun (qi, ()) m1 =>
    if qi ≠ 0#32 then Q (true, 0#32, ()) m1
    else lkExpVoidCps (lkLeanCheckEqTypeSpec lkExprEqvSpec sfEnvFindRtLocalSpec)
      (rt, pool, env, ()) errQ
    (lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x00040004746F7551#64, ()) errQ fun nmQ =>
    lkExpValCps lkQuotMkNameExpSpec (rt, nmQ, 0x0002000200006B6D#64, ()) (decErr [nmQ]) fun nmMk =>
    lkExpValCps lkQuotMkNameExpSpec (rt, nmQ, 0x000400047466696C#64, ())
      (decErr [nmMk, nmQ]) fun nmL =>
    lkExpValCps lkQuotMkNameExpSpec (rt, nmQ, 0x0003000300646E69#64, ())
      (decErr [nmL, nmMk, nmQ]) fun nmI =>
    let nms4 := [nmI, nmL, nmMk, nmQ]
    lkExpVoidCps S_fresh (rt, pool, env, nmQ, ()) (decErr nms4)
    (lkExpVoidCps S_fresh (rt, pool, env, nmMk, ()) (decErr nms4)
    (lkExpVoidCps S_fresh (rt, pool, env, nmL, ()) (decErr nms4)
    (lkExpVoidCps S_fresh (rt, pool, env, nmI, ()) (decErr nms4)
    (lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0002000200007145#64, ())
      (decErr nms4) fun nmEq =>
    lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0001000100000075#64, ())
      (decErr (nmEq :: nms4)) fun nmU =>
    lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0001000100000076#64, ())
      (decErr (nmU :: nmEq :: nms4)) fun nmV =>
    let nms7 := nmV :: nmU :: nmEq :: nms4
    lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps lkLevelMkParamSpec (rt, nmU, ()) (fun (lvlU, ()) m14 =>
    if lvlU = 0#64 then decErr nms7 15#32 m14
    else lkCps lkIncSpec (nmV, ()) (fun () =>
    lkCps lkLevelMkParamSpec (rt, nmV, ()) (fun (lvlV, ()) m15 =>
    if lvlV = 0#64 then decErr (lvlU :: nms7) 15#32 m15
    else lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps lkListConsSpec (rt, nmU, 1#64, ()) (fun (lpsU, ()) m16 =>
    if lpsU = 0#64 then decErr (lvlV :: lvlU :: nms7) 15#32 m16
    else lkCps lkQuotMkLpsUVSpec (rt, nmU, nmV, ()) (fun (lpsUV, ()) m17 =>
    let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
    if lpsUV = 0#64 then decErr (lpsU :: lvlV :: lvlU :: nms7) 15#32 m17
    else lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
    lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    let addS := lkQuotAddConstExpSpec S_add
    lkExpVoidCps addS (rt, pool, env, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps addS (rt, pool, env, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps addS (rt, pool, env, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps addS (rt, pool, env, ciI, ()) (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (env, ()) (fun () =>
      lkCps lkEnvIsEntryCleanSpec (pool, env, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := lkQuotRbUnwind rt pool env 0#64 0#64 0#64 all15
          (fun () m' => Q (true, 0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps lkEnvMarkQuotClean4Spec (pool, env, nmQ, nmMk, nmL, nmI, ()) (fun () => kEnd) mC
        else kEnd mC)))))))))) m17) m16)) m15)) m14))))))) m1) m

/-- Local-only `lean::env_add_quot` spec (`lkSfEnvIsQuotInitSpec` + `sfQuotCheckFreshLocalSpec` +
`sfEnvAddConstLocalSpec`). -/
@[expose] def sfLeanEnvAddQuotLocalSpec : Spec [i64, i64, i64] [.bool, i32] :=
  sfLeanEnvAddQuotGenSpec lkSfEnvIsQuotInitSpec sfQuotCheckFreshLocalSpec sfEnvAddConstLocalSpec

/-- Local-only `lk_env_add_quot` spec (`0` `lk_up_*`!). -/
@[expose] def sfEnvAddQuotLocalSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, pool, env, ()) m Q _ =>
    lkCps sfLeanEnvAddQuotLocalSpec (rt, pool, env, ())
      (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') m

/-- Local-only `lk_check_name` spec (`lkSfEnvContainsLocalSpec`). -/
@[expose] def sfCheckNameLocalSpec : Spec [i64, i64, i64] [i32] :=
  fun (pool, env, nm, ()) m Q _ =>
    if env = 0#64 ∨ nm = 0#64 then Q (13#32, ()) m
    else lkCps lkSfEnvContainsLocalSpec (pool, env, nm, ())
      (fun (c, ()) m' => Q (if c ≠ 0#32 then 2#32 else 0#32, ()) m') m

/-- Local-only `lean::check_constant_val` spec (`sfCheckNameLocalSpec` +
general 12-ctor `sfExprCheckStructuralGenSpec`). -/
@[expose] def sfLeanCheckConstantValLocalSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, cval, safety, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true then Q (false, 13#32, ()) m
    else if ops = 0#64 then Q (false, 13#32, ()) m
    else ∃ (chkFn esFn : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 ops chkFn ⋆ cell64 (ops + 8#64) esFn ⋆ R0) m ∧
      if chkFn = 0#64 ∨ esFn = 0#64 then Q (false, 13#32, ()) m
      else lkCps (lkFieldGetSpec 0) (cval, ()) (fun (nm, ()) =>
      lkCps (lkFieldGetSpec 1) (cval, ()) (fun (lps, ()) =>
      lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
      lkCps sfCheckNameLocalSpec (pool, env, nm, ()) (fun (e1, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) errQ
      (lkCps lkCheckDupUnivParamsSpec (pool, lps, ()) (fun (e2, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e2, ()) errQ
      (lkCps sfExprCheckStructuralGenSpec (rt, ty, ()) (fun (e3s, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e3s, ()) errQ
      (lkCps lkCheckNoMVarNoFVarSpec (ty, ()) (fun (e3, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e3, ()) errQ
      (lkCps lkCheckNoLooseBVarsSpec (ty, ()) (fun (e4, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e4, ()) errQ
      (lkExpValCps (lkTcExprCallSpec Ψ 0#64 13#32) (rt, ops, env, safety, ty, lps, ()) errQ
        fun sortE =>
      lkExpValCps (lkTcExprCallSpec Ψ 8#64 7#32) (rt, ops, env, safety, sortE, ty, ())
        (fun e m' => lkCps lkDecCoreSpec (rt, sortE, ()) (fun _ m'' => Q (false, e, ()) m'') m')
        fun ens =>
          lkCps lkDecCoreSpec (rt, ens, ()) (fun _ =>
          lkCps lkDecCoreSpec (rt, sortE, ()) (fun _ m'' => Q (true, 0#32, ()) m''))))))))))))))) m

/-- Local-only `lean::env_store_const` spec (real compiled `sfEnv{Add,Set}ConstLocalSpec` +
general 8-ctor arbitrary-`cap` `sfEnvUpdateCleanSingleGenSpec`). -/
@[expose] def sfEnvStoreConstLocalSpec : Spec [i64, i64, i64, i64, i32] [.bool, i32] :=
  lkEnvStoreConstSpec sfEnvAddConstLocalSpec sfEnvSetConstLocalSpec
    sfEnvUpdateCleanSingleGenSpec

/-- Local-only `lean::add_axiom` spec. -/
@[expose] def sfLeanAddAxiomLocalSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 0#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) m2 =>
      let store := fun m' => lkCps sfEnvStoreConstLocalSpec (rt, pool, env, decl, check, ()) Q m'
      if check ≠ 0#32 then
        lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
        lkCps (lkScalarU8GetSpec 8) (v, ()) (fun (iu, ()) =>
        lkExpVoidCps (sfLeanCheckConstantValLocalSpec Ψ)
          (rt, pool, env, cval, if iu ≠ 0#32 then 0#32 else 1#32, ops, ())
          (fun e m' => Q (false, e, ()) m') store)) m2
      else store m2) m1) m

/-- Local-only `lean::add_defn` spec. -/
@[expose] def sfLeanAddDefnLocalSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 1#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) =>
    lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
    lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
    lkCps (lkScalarU8GetSpec 32) (v, ()) (fun (safety, ()) m2 =>
      if safety = 0#32 then
        let postHdr := fun m3 =>
          lkExpVoidCps sfEnvStoreConstLocalSpec (rt, pool, env, decl, check, ()) errQ
            (fun m4 => if check ≠ 0#32 then
              lkExpVoidCps (lkLeanCheckValHasTypeSpec Ψ sfExprCheckStructuralGenSpec)
                (rt, env, cval, val, 0#32, ops, ())
                (fun e m5 => lkCps (lkFieldGetSpec 0) (cval, ()) (fun (nm, ()) =>
                  lkCps lkEnvEraseSpec (rt, pool, env, nm, ()) (fun _ m6 =>
                    Q (false, e, ()) m6)) m5)
                (fun m5 => Q (true, 0#32, ()) m5) m4
            else Q (true, 0#32, ()) m4) m3
        if check ≠ 0#32 then
          lkExpVoidCps (sfLeanCheckConstantValLocalSpec Ψ)
            (rt, pool, env, cval, 0#32, ops, ()) errQ postHdr m2
        else postHdr m2
      else
        let store := fun m3 =>
          lkCps sfEnvStoreConstLocalSpec (rt, pool, env, decl, check, ()) Q m3
        if check ≠ 0#32 then
          lkExpVoidCps (sfLeanCheckConstantValLocalSpec Ψ)
            (rt, pool, env, cval, 1#32, ops, ()) errQ
            (lkExpVoidCps (lkLeanCheckValHasTypeSpec Ψ sfExprCheckStructuralGenSpec)
              (rt, env, cval, val, 1#32, ops, ()) errQ store) m2
        else store m2)))) m1) m

/-- Local-only `lean::add_thm` spec. -/
@[expose] def sfLeanAddThmLocalSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 2#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) m2 =>
      let store := fun m' => lkCps sfEnvStoreConstLocalSpec (rt, pool, env, decl, check, ()) Q m'
      if check ≠ 0#32 then
        if ops = 0#64 then Q (false, 13#32, ()) m2
        else ∃ (propFn : BitVec 64) (Rp : Mem 64 → Prop),
          (cell64 (ops + 16#64) propFn ⋆ Rp) m2 ∧
          if propFn = 0#64 then Q (false, 13#32, ()) m2
          else lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
          lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
          lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
          lkExpVoidCps (sfLeanCheckConstantValLocalSpec Ψ)
            (rt, pool, env, cval, 1#32, ops, ()) errQ
          (lkExpBoolCps (lkTcIsPropSpec Ψ) (rt, ops, env, 1#32, ty, ()) errQ fun isP m3 =>
            if isP = false then Q (false, 12#32, ()) m3
            else lkExpVoidCps (lkLeanCheckValHasTypeSpec Ψ sfExprCheckStructuralGenSpec)
              (rt, env, cval, val, 1#32, ops, ()) errQ store m3)))) m2
      else store m2) m1) m

/-- Local-only `lean::add_opaque` spec. -/
@[expose] def sfLeanAddOpaqueLocalSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 3#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) m2 =>
      let store := fun m' => lkCps sfEnvStoreConstLocalSpec (rt, pool, env, decl, check, ()) Q m'
      if check ≠ 0#32 then
        lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
        lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
        lkExpVoidCps (sfLeanCheckConstantValLocalSpec Ψ)
          (rt, pool, env, cval, 1#32, ops, ()) errQ
        (lkExpVoidCps (lkLeanCheckValHasTypeSpec Ψ sfExprCheckStructuralGenSpec)
          (rt, env, cval, val, 1#32, ops, ()) errQ store))) m2
      else store m2) m1) m

/-- Local-only `lean::add_mutual` spec. -/
@[expose] def sfLeanAddMutualLocalSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  lkLeanAddMutualSpec (sfLeanCheckConstantValLocalSpec Ψ)
    (lkLeanCheckValHasTypeSpec Ψ sfExprCheckStructuralGenSpec) sfEnvStoreConstLocalSpec

/-- Local-only `lk_env_add_decl` spec (`0` `lk_up_*`, `0` `CodeSpec.Conforms`, backed 100% by real
compiled `lkSfFullMod` `L1` + `L3b`!). -/
@[expose] def sfEnvAddDeclLocalSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ sfEnvAddQuotLocalSpec
    (sfLeanAddAxiomLocalSpec Ψ) (sfLeanAddDefnLocalSpec Ψ) (sfLeanAddThmLocalSpec Ψ)
    (sfLeanAddOpaqueLocalSpec Ψ) (sfLeanAddMutualLocalSpec Ψ))

end

/-! ### Monotonicity & Local WP Lemmas for `lkQuotCore_fns` & `lkAddDecl_fns` -/

private theorem lkSfEnvIsQuotInitSpec_mono_s : SpecMono lkSfEnvIsQuotInitSpec := by
  rintro ⟨env, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkSfEnvIsQuotInitSpec] at h ⊢
  by_cases h0 : env = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢; rcases h with ⟨qi, R, hm, hq⟩; exact ⟨qi, R, hm, hi _ _ hq⟩

private theorem lkSfEnvContainsLocalSpec_mono_s : SpecMono lkSfEnvContainsLocalSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkSfEnvFindLocalSpec_mono h fun _ _ h1 => hi _ _ h1

private theorem lkSfEnvInsertSlotWrap_mono_s {env cinfo name h0 : BitVec 64} {allowOw : BitVec 32}
    {m : Mem 64} {Q1 Q2 : Post [i32]} (h : lkSfEnvInsertSlotWrap env cinfo name h0 allowOw m Q1)
    (hi : ∀ r m', Q1 r m' → Q2 r m') :
    lkSfEnvInsertSlotWrap env cinfo name h0 allowOw m Q2 := by
  have hSlotM : SpecMono lkEnvInsertSlotSpec := by
    rintro ⟨e, nm, hh, ci, ⟨⟩⟩ mx P1 P2 _ _ ⟨es, cap, len, tm, qi, tl, ver, up, ug, sl, R,
      hc, hp, hlt, hsl, hm, hins⟩ hpi
    refine ⟨es, cap, len, tm, qi, tl, ver, up, ug, sl, R, hc, hp, hlt, hsl, hm, ?_⟩
    cases hfd : lkEnvFindInsertSlot sl (cap - 1#64) (hh &&& (cap - 1#64)) cap cap cap.toNat with
    | none => rw [hfd] at hins; exact hpi _ _ hins
    | some p =>
      rw [hfd] at hins; dsimp only at hins ⊢
      intro m0 hm0
      exact lkIncSpec_mono _ _ _ _ _ _ (hins m0 hm0) fun () _ h1 =>
        lkIncSpec_mono _ _ _ _ _ _ h1 fun () _ ⟨R2, hm2, hk3⟩ =>
          ⟨R2, hm2, fun m3 hm3 => hpi _ _ (hk3 m3 hm3)⟩
  dsimp only [lkSfEnvInsertSlotWrap] at h ⊢
  by_cases hao : allowOw = 0#32
  · rw [ite_eq_left hao] at h ⊢; exact lkCps_mono hSlotM h hi
  · rw [ite_eq_right hao] at h ⊢; rcases h with ⟨qi, Rq, hm, hk⟩
    exact ⟨qi, Rq, hm, fun m' hm' => lkCps_mono hSlotM (hk m' hm') hi⟩

private theorem lkEnvRehashSpec_mono_s : SpecMono lkEnvRehashSpec := by
  rintro ⟨mh, env, nc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨oe, oc, len, tm, qi, tl, ver, up, ug, R, hbr⟩ hi
  refine ⟨oe, oc, len, tm, qi, tl, ver, up, ug, R, ?_⟩
  by_cases hb : nc = 0#64 ∨ (nc &&& (nc - 1#64)) ≠ 0#64 ∨ 67108864 < nc.toNat ∨ nc.toNat ≤ len.toNat
  · rw [ite_eq_left hb] at hbr ⊢; exact ⟨hbr.1, hi _ _ hbr.2⟩
  · rw [ite_eq_right hb] at hbr ⊢
    rcases hbr with ⟨regs, live, os, oa, hok, hm, hoom, hp⟩
    exact ⟨regs, live, os, oa, hok, hm, fun m1 h1 h2 => hi _ _ (hoom m1 h1 h2),
      fun ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 h8 =>
        hi _ _ (hp ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 h8)⟩

private theorem lkSfEnvInsertAfterLocalSpec_mono_s {rt env cinfo name h0 : BitVec 64}
    {allowOw : BitVec 32} {cap len tombs : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    (h : lkSfEnvInsertAfterLocalSpec rt env cinfo name h0 allowOw cap len tombs m Q1)
    (hi : ∀ r m', Q1 r m' → Q2 r m') :
    lkSfEnvInsertAfterLocalSpec rt env cinfo name h0 allowOw cap len tombs m Q2 := by
  dsimp only [lkSfEnvInsertAfterLocalSpec] at h ⊢
  by_cases hc0 : cap = 0#64
  · rw [ite_eq_left hc0] at h ⊢
    exact lkCps_mono lkEnvRehashSpec_mono_s h fun ⟨ok, ⟨⟩⟩ m2 h2 => by
      dsimp only at h2 ⊢; by_cases hok : ok = 0#64
      · rw [ite_eq_left hok] at h2 ⊢; exact hi _ _ h2
      · rw [ite_eq_right hok] at h2 ⊢; exact lkSfEnvInsertSlotWrap_mono_s h2 hi
  · rw [ite_eq_right hc0] at h ⊢
    by_cases hgr : (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = true
    · rw [ite_eq_left hgr] at h ⊢
      exact lkCps_mono lkEnvRehashSpec_mono_s h fun ⟨ok, ⟨⟩⟩ m2 h2 => by
        dsimp only at h2 ⊢; by_cases hok : ok = 0#64
        · rw [ite_eq_left hok] at h2 ⊢; exact hi _ _ h2
        · rw [ite_eq_right hok] at h2 ⊢; exact lkSfEnvInsertSlotWrap_mono_s h2 hi
    · rw [ite_eq_right hgr] at h ⊢; exact lkSfEnvInsertSlotWrap_mono_s h hi

private theorem lkSfEnvInsertCoreLocalSpec_mono_s : SpecMono lkSfEnvInsertCoreLocalSpec := by
  rintro ⟨rt, pool, env, cinfo, allowOw, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfEnvInsertCoreLocalSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ cinfo = 0#64 ∨ isTaggedScalar cinfo = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hb] at h ⊢
    refine lkCps_mono lkCinfoKindSpec_mono h fun ⟨k, ⟨⟩⟩ m0 h0 => ?_; dsimp only at h0 ⊢
    by_cases hk : k.toNat > 7
    · rw [ite_eq_left hk] at h0 ⊢; exact hi _ _ h0
    · rw [ite_eq_right hk] at h0 ⊢
      have hNmM : SpecMono (lkCinfoCValFieldSpec 0) := by
        rintro ⟨ci, ⟨⟩⟩ mx P1 P2 _ _ ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hq⟩ hpi
        exact ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hpi _ _ hq⟩
      refine lkCps_mono hNmM h0 fun ⟨name, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
      by_cases hn0 : name = 0#64
      · rw [ite_eq_left hn0] at h1 ⊢; exact hi _ _ h1
      · rw [ite_eq_right hn0] at h1 ⊢
        rcases h1 with ⟨qnm, hQnm, es, cap, len, tm, qi, tl, ver, up, ug, sl, R, hm1, hbr⟩
        refine ⟨qnm, hQnm, es, cap, len, tm, qi, tl, ver, up, ug, sl, R, hm1, ?_⟩
        by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
        · rw [ite_eq_left hloc] at hbr ⊢
          rcases hbr with ⟨kns, hp, hlt, hsl, hM, hfd⟩
          refine ⟨kns, hp, hlt, hsl, hM, ?_⟩
          cases hpr : lkEnvFindSlot sl kns qnm.hash qnm (cap - 1#64)
              (qnm.hash &&& (cap - 1#64)) cap.toNat with
          | none => rw [hpr] at hfd; exact lkSfEnvInsertAfterLocalSpec_mono_s hfd hi
          | some j =>
            rw [hpr] at hfd; dsimp only at hfd ⊢; by_cases hao : allowOw = 0#32
            · rw [ite_eq_left hao] at hfd ⊢; exact hi _ _ hfd
            · rw [ite_eq_right hao] at hfd ⊢
              exact lkCps_mono lkIncSpec_mono hfd fun () _ h2 =>
                lkCps_mono lkIncSpec_mono h2 fun () _ ⟨hm3, hk4⟩ =>
                  ⟨hm3, fun m4 hm4 => lkCps_mono lkDecCoreSpec_mono (hk4 m4 hm4) fun _ _ h5 =>
                    lkCps_mono lkDecCoreSpec_mono h5 fun _ _ h6 => hi _ _ h6⟩
        · rw [ite_eq_right hloc] at hbr ⊢; exact lkSfEnvInsertAfterLocalSpec_mono_s hbr hi

public theorem sfEnvAddConstLocalSpec_mono : SpecMono sfEnvAddConstLocalSpec :=
  fun ⟨rt, pool, env, ci, ⟨⟩⟩ m Q1 Q2 X1 X2 h hi =>
    lkSfEnvInsertCoreLocalSpec_mono_s (rt, pool, env, ci, 0#32, ()) m Q1 Q2 X1 X2 h hi

public theorem sfEnvSetConstLocalSpec_mono : SpecMono sfEnvSetConstLocalSpec :=
  fun ⟨rt, pool, env, ci, ⟨⟩⟩ m Q1 Q2 X1 X2 h hi =>
    lkSfEnvInsertCoreLocalSpec_mono_s (rt, pool, env, ci, 1#32, ()) m Q1 Q2 X1 X2 h hi

public theorem sfEnvFindRtLocalSpec_mono : SpecMono sfEnvFindRtLocalSpec :=
  fun ⟨_, pool, env, nm, ⟨⟩⟩ m Q1 Q2 X1 X2 h hi =>
    lkSfEnvFindLocalSpec_mono (pool, env, nm, ()) m Q1 Q2 X1 X2 h hi

public theorem sfQuotCheckFreshLocalSpec_mono : SpecMono sfQuotCheckFreshLocalSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkSfEnvContainsLocalSpec_mono_s h fun ⟨c, ⟨⟩⟩ _ h1 => by
    dsimp only at h1 ⊢; by_cases hc : c ≠ 0#32
    · rw [ite_eq_left hc] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hc] at h1 ⊢; exact hi _ _ h1

public theorem sfCheckNameLocalSpec_mono : SpecMono sfCheckNameLocalSpec := by
  rintro ⟨p, e, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [sfCheckNameLocalSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ n = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hb] at h ⊢
    exact lkCps_mono lkSfEnvContainsLocalSpec_mono_s h fun _ _ => hi _ _

public theorem sf_lk_env_contains_local_wp (Γ : Env)
    (hRaw : Γ.Has "lk_env_find_raw" lkSfEnvFindLocalSpec) :
    ∀ xs m Q X, lkSfEnvContainsLocalSpec xs m Q X →
      Func.wp Γ lk_env_contains.body xs m Q X := by
  dsimp [lk_env_contains]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_contains_body; dsimp only [lkSfEnvContainsLocalSpec] at hspec
  sym => fsteps; ftactic =>
    refine wp_call_m hRaw lkSfEnvFindLocalSpec_mono hspec fun ⟨ci, ⟨⟩⟩ _ hQ => ?_
    by_cases h0 : ci = 0#64
    · subst h0; simp only [not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
    · rw [ite_eq_left h0] at hQ; sym => fsteps

public theorem sf_lk_check_name_local_wp (Γ : Env)
    (hCont : Γ.Has "lk_env_contains" lkSfEnvContainsLocalSpec) :
    ∀ xs m Q X, sfCheckNameLocalSpec xs m Q X → Func.wp Γ lk_check_name.body xs m Q X := by
  dsimp [lk_check_name]; rintro ⟨pool, env, nm, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_check_name_body; dsimp only [sfCheckNameLocalSpec] at h
  by_cases hb : env = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases he : env = 0#64; · subst he; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have he : env ≠ 0#64 := fun hx => hb (Or.inl hx); have hn : nm ≠ 0#64 := fun hx => hb (Or.inr hx)
  sym => fsteps; ftactic =>
  refine wp_call_m hCont lkSfEnvContainsLocalSpec_mono_s h ?_; clear h; rintro ⟨c, ⟨⟩⟩ _ h
  by_cases hc : c ≠ 0#32; · rw [ite_eq_left hc] at h; sym => fsteps
  rw [ite_eq_right hc] at h; have hc0 : c = 0#32 := Classical.not_not.mp hc
  subst hc0; sym => fsteps

public theorem sf_lean__quot_check_fresh_local_wp (Γ : Env)
    (hCont : Γ.Has "lk_env_contains" lkSfEnvContainsLocalSpec) :
    ∀ xs m Q X, sfQuotCheckFreshLocalSpec xs m Q X →
      Func.wp Γ lean__quot_check_fresh.body xs m Q X := by
  dsimp [lean__quot_check_fresh]; rintro ⟨rt, pool, env, nm, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__quot_check_fresh_body; dsimp only [sfQuotCheckFreshLocalSpec] at h
  sym => fsteps; ftactic =>
  refine wp_call_m hCont lkSfEnvContainsLocalSpec_mono_s h ?_; clear h; rintro ⟨c, ⟨⟩⟩ _ h
  by_cases hc : c ≠ 0#32
  · rw [ite_eq_left hc] at h; sym => fsteps
  · rw [ite_eq_right hc] at h; have hc0 : c = 0#32 := Classical.not_not.mp hc
    subst hc0; sym => fsteps

private theorem wp_call_pm {Γ : Env} (hPM : EnvPostMono Γ) (hXF : EnvXFree Γ)
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs}
    (hHas : Γ.Has f S) {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost} {K : Post bs}
    (hS : lkCps S (vals args) K m)
    (hK : ∀ r m', K r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hXF _ _ _ _ _ _ _ X (hPM _ _ _ _ _ _ _ _ hK (hHas _ _ _ _ hS)),
    fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

local macro "sqstep" hPM:ident hXF:ident hFn:ident h:ident : tactic =>
  `(tactic| (refine wp_call_pm $hPM $hXF $hFn $h ?_; clear $h; rintro _ _ $h))
local macro "sqbind" hPM:ident hXF:ident hFn:ident h:ident v:ident : tactic =>
  `(tactic| (refine wp_call_pm $hPM $hXF $hFn $h ?_; clear $h; rintro ⟨$v, ⟨⟩⟩ _ $h))
local macro "squnwind" hPM:ident hXF:ident hDec:ident h:ident : tactic =>
  `(tactic| (try dsimp only [lkDecList] at $h:ident
             repeat (sqstep $hPM $hXF $hDec $h)
             sym => fsteps))
local macro "sqrb_unwind" hPM:ident hXF:ident hErase:ident hDec:ident h:ident : tactic =>
  `(tactic| (try dsimp only [lkQuotRbUnwind] at $h:ident
             sqstep $hPM $hXF $hErase $h; sqstep $hPM $hXF $hErase $h
             sqstep $hPM $hXF $hErase $h; squnwind $hPM $hXF $hDec $h))
local macro "sqtry_val" hPM:ident hXF:ident hFn:ident hDec:ident h:ident v:ident : tactic =>
  `(tactic| (refine wp_call_pm $hPM $hXF $hFn $h ?_; clear $h; rintro ⟨ok_, $v, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident
               sym => fsteps; ftactic => squnwind $hPM $hXF $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "sqtry_void" hPM:ident hXF:ident hFn:ident hDec:ident h:ident : tactic =>
  `(tactic| (refine wp_call_pm $hPM $hXF $hFn $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident
               sym => fsteps; ftactic => squnwind $hPM $hXF $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "sqtry_rb" hPM:ident hXF:ident hFn:ident hEr:ident hDec:ident h:ident : tactic =>
  `(tactic| (refine wp_call_pm $hPM $hXF $hFn $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident
               sym => fsteps; ftactic => sqrb_unwind $hPM $hXF $hEr $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "sqchk_eq" hPM:ident hXF:ident v:ident c:term:max hDec:ident h:ident : tactic =>
  `(tactic| (by_cases hc_ : $v = $c
             · rw [ite_eq_left hc_] at $h:ident; subst hc_
               sym => fsteps; ftactic => squnwind $hPM $hXF $hDec $h
             rw [ite_eq_right hc_] at $h:ident))

public theorem lkExprEqvSpec_mono_s : SpecMono lkExprEqvSpec := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨H, Hp, eA, eB, regs, live, mR, h1, h2, h3, h4, h5, h6, h7, hq⟩ hi
  exact ⟨H, Hp, eA, eB, regs, live, mR, h1, h2, h3, h4, h5, h6, h7,
    fun res regs' m' hg hm' hr => hi _ _ (hq res regs' m' hg hm' hr)⟩

public theorem sf_lean__env_add_quot_gen_wp (Γ : Env)
    (hPM : EnvPostMono Γ) (hXF : EnvXFree Γ)
    (S_isQ : Spec [i64] [i32]) (S_fresh : Spec [i64, i64, i64, i64] [.bool, i32])
    (S_add : Spec [i64, i64, i64, i64] [i32])
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsSpec)
    (hParam : Γ.Has "lk_level_mk_param" lkLevelMkParamSpec)
    (hIsQ : Γ.Has "lk_env_is_quot_init" S_isQ)
    (hMarkQ : Γ.Has "lk_env_mark_quot_init" lkEnvMarkQuotInitSpec)
    (hIsClean : Γ.Has "lk_env_is_entry_clean" lkEnvIsEntryCleanSpec)
    (hMkQ4 : Γ.Has "lk_env_mark_quot_clean4" lkEnvMarkQuotClean4Spec)
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseSpec)
    (hLpsUV : Γ.Has "lk_quot_mk_lps_uv" lkQuotMkLpsUVSpec)
    (hMkTy : Γ.Has "lk_quot_mk_type" lkQuotMkTypeSpec)
    (hMkMk : Γ.Has "lk_quot_mk_mk_type" lkQuotMkMkTypeSpec)
    (hMkLift : Γ.Has "lk_quot_mk_lift_type" lkQuotMkLiftTypeSpec)
    (hMkInd : Γ.Has "lk_quot_mk_ind_type" lkQuotMkIndTypeSpec)
    (hFresh : Γ.Has "lean__quot_check_fresh" S_fresh)
    (hAddE : Γ.Has "lean__quot_add_const" (lkQuotAddConstExpSpec S_add))
    (hMkNmE : Γ.Has "lean__quot_mk_name_exp" lkQuotMkNameExpSpec)
    (hMkCiE : Γ.Has "lean__quot_mk_cinfo_exp" lkQuotMkCinfoExpSpec)
    (hChk : Γ.Has "lean__check_eq_type"
      (lkLeanCheckEqTypeSpec lkExprEqvSpec sfEnvFindRtLocalSpec)) :
    ∀ xs m Q X, sfLeanEnvAddQuotGenSpec S_isQ S_fresh S_add xs m Q X →
      Func.wp Γ lean__env_add_quot.body xs m Q X := by
  dsimp [lean__env_add_quot]; rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__env_add_quot_body; dsimp only [sfLeanEnvAddQuotGenSpec] at h
  by_cases hb : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases hr0 : rt = 0#64; · subst hr0; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have hr0 : rt ≠ 0#64 := fun hx => hb (Or.inl hx)
  have he0 : env ≠ 0#64 := fun hx => hb (Or.inr hx)
  sym => fsteps; ftactic =>
  sqbind hPM hXF hIsQ h qi
  by_cases hqi : qi ≠ 0#32; · rw [ite_eq_left hqi] at h; sym => fsteps
  rw [ite_eq_right hqi] at h; have hqi0 : qi = 0#32 := Classical.not_not.mp hqi
  subst hqi0; sym => fsteps; ftactic =>
  refine wp_call_pm hPM hXF hChk h ?_; clear h; rintro ⟨ok, chk, ⟨⟩⟩ _ h
  cases ok; · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; clear hIsQ hChk; sym => fsteps; ftactic =>
  refine wp_call_pm hPM hXF hMkNmE h ?_; clear h; rintro ⟨ok1, nmQ, e1, ⟨⟩⟩ _ h
  cases ok1; · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
  sqtry_val hPM hXF hMkNmE hDec h nmMk; sym => fsteps; ftactic =>
  sqtry_val hPM hXF hMkNmE hDec h nmL; sym => fsteps; ftactic =>
  sqtry_val hPM hXF hMkNmE hDec h nmI; sym => fsteps; ftactic =>
  sqtry_void hPM hXF hFresh hDec h; sym => fsteps; ftactic =>
  sqtry_void hPM hXF hFresh hDec h; sym => fsteps; ftactic =>
  sqtry_void hPM hXF hFresh hDec h; sym => fsteps; ftactic =>
  sqtry_void hPM hXF hFresh hDec h; clear hFresh; sym => fsteps; ftactic =>
  sqtry_val hPM hXF hMkNmE hDec h nmEq; sym => fsteps; ftactic =>
  sqtry_val hPM hXF hMkNmE hDec h nmU; sym => fsteps; ftactic =>
  sqtry_val hPM hXF hMkNmE hDec h nmV; clear hMkNmE; sym => fsteps; ftactic =>
  sqstep hPM hXF hInc h; sqbind hPM hXF hParam h lvlU
  sqchk_eq hPM hXF lvlU 0#64 hDec h; sym => fsteps; ftactic =>
  sqstep hPM hXF hInc h; sqbind hPM hXF hParam h lvlV
  sqchk_eq hPM hXF lvlV 0#64 hDec h; sym => fsteps; ftactic =>
  sqstep hPM hXF hInc h; sqbind hPM hXF hCons h lpsU
  sqchk_eq hPM hXF lpsU 0#64 hDec h; sym => fsteps; ftactic =>
  sqbind hPM hXF hLpsUV h lpsUV
  sqchk_eq hPM hXF lpsUV 0#64 hDec h; clear hInc hParam hCons hLpsUV; sym => fsteps; ftactic =>
  sqstep hPM hXF hMkTy h; sqtry_val hPM hXF hMkCiE hDec h ciQ; sym => fsteps; ftactic =>
  sqstep hPM hXF hMkMk h; sqtry_val hPM hXF hMkCiE hDec h ciMk; sym => fsteps; ftactic =>
  sqstep hPM hXF hMkLift h; sqtry_val hPM hXF hMkCiE hDec h ciL; sym => fsteps; ftactic =>
  sqstep hPM hXF hMkInd h; sqtry_val hPM hXF hMkCiE hDec h ciI
  clear hMkTy hMkMk hMkLift hMkInd hMkCiE; sym => fsteps; ftactic =>
  sqtry_rb hPM hXF hAddE hErase hDec h; sym => fsteps; ftactic =>
  sqtry_rb hPM hXF hAddE hErase hDec h; sym => fsteps; ftactic =>
  sqtry_rb hPM hXF hAddE hErase hDec h; sym => fsteps; ftactic =>
  sqtry_rb hPM hXF hAddE hErase hDec h; sym => fsteps; ftactic =>
  sqstep hPM hXF hMarkQ h
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jc, ⟨⟩⟩ ⟨hJc, _⟩; dsimp only [Blocks.get] at hJc
    sqbind hPM hXF hIsClean h ec
    by_cases hec : ec ≠ 0#32
    · rw [ite_eq_left hec] at h; sym => fsteps; ftactic =>
        sqstep hPM hXF hMkQ4 h
        apply hJc; sqrb_unwind hPM hXF hErase hDec h
    · rw [ite_eq_right hec] at h; have hec0 : ec = 0#32 := Classical.not_not.mp hec; subst hec0
      sym => fsteps; ftactic => sqrb_unwind hPM hXF hErase hDec h

public theorem sf_lean__env_add_quot_local_wp (Γ : Env)
    (hPM : EnvPostMono Γ) (hXF : EnvXFree Γ)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsSpec)
    (hParam : Γ.Has "lk_level_mk_param" lkLevelMkParamSpec)
    (hIsQ : Γ.Has "lk_env_is_quot_init" lkSfEnvIsQuotInitSpec)
    (hMarkQ : Γ.Has "lk_env_mark_quot_init" lkEnvMarkQuotInitSpec)
    (hIsClean : Γ.Has "lk_env_is_entry_clean" lkEnvIsEntryCleanSpec)
    (hMkQ4 : Γ.Has "lk_env_mark_quot_clean4" lkEnvMarkQuotClean4Spec)
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseSpec)
    (hLpsUV : Γ.Has "lk_quot_mk_lps_uv" lkQuotMkLpsUVSpec)
    (hMkTy : Γ.Has "lk_quot_mk_type" lkQuotMkTypeSpec)
    (hMkMk : Γ.Has "lk_quot_mk_mk_type" lkQuotMkMkTypeSpec)
    (hMkLift : Γ.Has "lk_quot_mk_lift_type" lkQuotMkLiftTypeSpec)
    (hMkInd : Γ.Has "lk_quot_mk_ind_type" lkQuotMkIndTypeSpec)
    (hFresh : Γ.Has "lean__quot_check_fresh" sfQuotCheckFreshLocalSpec)
    (hAddE : Γ.Has "lean__quot_add_const" (lkQuotAddConstExpSpec sfEnvAddConstLocalSpec))
    (hMkNmE : Γ.Has "lean__quot_mk_name_exp" lkQuotMkNameExpSpec)
    (hMkCiE : Γ.Has "lean__quot_mk_cinfo_exp" lkQuotMkCinfoExpSpec)
    (hChk : Γ.Has "lean__check_eq_type"
      (lkLeanCheckEqTypeSpec lkExprEqvSpec sfEnvFindRtLocalSpec)) :
    ∀ xs m Q X, sfLeanEnvAddQuotLocalSpec xs m Q X →
      Func.wp Γ lean__env_add_quot.body xs m Q X :=
  sf_lean__env_add_quot_gen_wp Γ hPM hXF lkSfEnvIsQuotInitSpec sfQuotCheckFreshLocalSpec
    sfEnvAddConstLocalSpec hInc hDec hCons hParam hIsQ hMarkQ hIsClean hMkQ4 hErase hLpsUV
    hMkTy hMkMk hMkLift hMkInd hFresh hAddE hMkNmE hMkCiE hChk

private theorem sf_ad_guard4_split {rt env decl : BitVec 64} {P Q G : Prop}
    (h : if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then P else Q)
    (h1 : rt = 0#64 → P → G) (h2 : rt ≠ 0#64 → env = 0#64 → P → G)
    (h3 : rt ≠ 0#64 → env ≠ 0#64 → decl = 0#64 → P → G)
    (h4 : rt ≠ 0#64 → env ≠ 0#64 → decl ≠ 0#64 → decl &&& 1#64 ≠ 0#64 → P → G)
    (hok : rt ≠ 0#64 → env ≠ 0#64 → decl ≠ 0#64 → decl &&& 1#64 = 0#64 → Q → G) : G := by
  by_cases hr : rt = 0#64; · exact h1 hr (by rwa [ite_eq_left (Or.inl hr)] at h)
  by_cases he : env = 0#64; · exact h2 hr he (by rwa [ite_eq_left (Or.inr (.inl he))] at h)
  by_cases hd : decl = 0#64
  · exact h3 hr he hd (by rwa [ite_eq_left (Or.inr (.inr (.inl hd)))] at h)
  by_cases hs : isTaggedScalar decl = true
  · exact h4 hr he hd ((isTaggedScalar_iff_and1_ne decl).mp hs)
      (by rwa [ite_eq_left (Or.inr (.inr (.inr hs)))] at h)
  have hnot : ¬ (rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true) := by
    rintro (rfl | rfl | rfl | hs') <;>
      first | exact hr rfl | exact he rfl | exact hd rfl | exact hs hs'
  exact hok hr he hd ((isTaggedScalar_false_iff_and1_eq decl).mp (Bool.eq_false_iff.mpr hs))
    (by rwa [ite_eq_right hnot] at h)

local macro "sad_guard4" h:ident : tactic =>
  `(tactic|
    (refine sf_ad_guard4_split $h (fun hr hp => by subst hr; sym => fsteps)
       (fun h1 he hp => by subst he; sym => fsteps)
       (fun h1 h2 hd hp => by subst hd; sym => fsteps)
       (fun h1 h2 h3 hand hp => by sym => fsteps) ?_;
     clear $h; intro h1 h2 h3 h4 $h:ident))
local macro "srstep" hFn:ident hM:term:max h:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro _ _ $h))
local macro "srbind" hFn:ident hM:term:max h:ident v:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨$v, ⟨⟩⟩ _ $h))
local macro "srtry_void" hFn:ident hM:term:max h:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "srtry_val" hFn:ident hM:term:max h:ident v:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $v, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "srtry_bool" hFn:ident hM:term:max h:ident b:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $b, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))

private theorem lkFieldGetSpec_mono_s (i : Nat) : SpecMono (lkFieldGetSpec i) := by
  rintro ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩

private theorem lkCtorGetSpec_mono_s : SpecMono lkCtorGetSpec := by
  rintro ⟨p, i, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩

private theorem lkScalarU8GetSpec_mono_s (off : Nat) : SpecMono (lkScalarU8GetSpec off) := by
  rintro ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩

private theorem lkExpectOkRcSpec_mono_s : SpecMono lkExpectOkRcSpec := by
  rintro ⟨_, e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkExpectOkRcSpec] at h ⊢
  by_cases he : e ≠ 0#32
  · rw [ite_eq_left he] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right he] at h ⊢; exact hi _ _ h

private theorem lkCheckDupUnivParamsSpec_mono_s : SpecMono lkCheckDupUnivParamsSpec := by
  rintro ⟨p, l, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckDupUnivParamsSpec] at h ⊢
  by_cases hl : l = 0#64
  · rw [ite_eq_left hl] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hl] at h ⊢; rcases h with ⟨xs, hxs, hq⟩; exact ⟨xs, hxs, hi _ _ hq⟩

private theorem lkCheckNoMVarNoFVarSpec_mono_s : SpecMono lkCheckNoMVarNoFVarSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNoMVarNoFVarSpec] at h ⊢
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨hdr, Rh, hm, hbr⟩; refine ⟨hdr, Rh, hm, ?_⟩
  by_cases h2 : hdr.tag.setWidth 32 = 2#32; · rw [ite_eq_left h2] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right h2] at hbr ⊢
  by_cases h11 : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left h11] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right h11] at hbr ⊢
  by_cases hsz : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hsz] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hsz] at hbr ⊢; rcases hbr with ⟨d, Rd, hmd, hq⟩; exact ⟨d, Rd, hmd, hi _ _ hq⟩

private theorem lkCheckNoLooseBVarsSpec_mono_s : SpecMono lkCheckNoLooseBVarsSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNoLooseBVarsSpec] at h ⊢
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨hdr, Rh, hm, hbr⟩; refine ⟨hdr, Rh, hm, ?_⟩
  by_cases h1 : hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left h1] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right h1] at hbr ⊢
  by_cases hsz : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hsz] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hsz] at hbr ⊢; rcases hbr with ⟨d, Rd, hmd, hq⟩; exact ⟨d, Rd, hmd, hi _ _ hq⟩

private theorem lkTcExprCallSpec_mono_s {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ)
    (off : BitVec 64) (fb : BitVec 32) : SpecMono (lkTcExprCallSpec Ψ off fb) := by
  rintro ⟨rt, ops, env, saf, a0, a1, ⟨⟩⟩ m Q1 Q2 _ _ ⟨f, tc, oe, R1, hm1, hk1⟩ hi
  refine ⟨f, tc, oe, R1, hm1, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk1 mw hmw) ?_⟩
  rintro ⟨raw, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩; refine ⟨err, R2, hm2, ?_⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr ⊢
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr] at hbr ⊢; exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ => hi _ _
    · rw [ite_eq_right hr] at hbr ⊢; exact hi _ _ hbr
  · rw [ite_eq_right hb] at hbr ⊢; exact hi _ _ hbr

private theorem lkTcIsPropSpec_mono_s {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (lkTcIsPropSpec Ψ) := by
  rintro ⟨rt, ops, env, saf, ty, ⟨⟩⟩ m Q1 Q2 _ _ ⟨f, tc, oe, R1, hm1, hk1⟩ hi
  refine ⟨f, tc, oe, R1, hm1, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk1 mw hmw) ?_⟩
  rintro ⟨r, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩; refine ⟨err, R2, hm2, ?_⟩
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he] at hbr ⊢; exact hi _ _ hbr
  · rw [ite_eq_right he] at hbr ⊢; exact hi _ _ hbr

private theorem lkTcIsDefEqSpec_mono_s {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (lkTcIsDefEqSpec Ψ) := by
  rintro ⟨rt, ops, env, saf, t, s, ⟨⟩⟩ m Q1 Q2 _ _ ⟨f, tc, oe, R1, hm1, hk1⟩ hi
  refine ⟨f, tc, oe, R1, hm1, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk1 mw hmw) ?_⟩
  rintro ⟨r, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩; refine ⟨err, R2, hm2, ?_⟩
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he] at hbr ⊢; exact hi _ _ hbr
  · rw [ite_eq_right he] at hbr ⊢; exact hi _ _ hbr

public theorem sfEnvStoreConstLocalSpec_mono : SpecMono sfEnvStoreConstLocalSpec := by
  rintro ⟨rt, pool, env, ci, chk, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [sfEnvStoreConstLocalSpec, lkEnvStoreConstSpec] at h ⊢
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h ⊢
    exact lkCps_mono sfEnvAddConstLocalSpec_mono h fun ⟨rc, ⟨⟩⟩ _ h' => by
      dsimp only at h' ⊢; by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc] at h' ⊢; exact hi _ _ h'
      · rw [ite_eq_right hrc, ite_eq_left hc] at h' ⊢
        exact lkCps_mono sfEnvUpdateCleanSingleGenSpec_mono h' fun _ _ => hi _ _
  · rw [ite_eq_right hc] at h ⊢
    exact lkCps_mono sfEnvSetConstLocalSpec_mono h fun ⟨rc, ⟨⟩⟩ _ h' => by
      dsimp only at h' ⊢; by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc] at h' ⊢; exact hi _ _ h'
      · rw [ite_eq_right hrc, ite_eq_right hc] at h' ⊢
        exact lkCps_mono lkEnvInvalidateCleanSpec_mono h' fun _ _ => hi _ _

public theorem sfLeanCheckConstantValLocalSpec_mono {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (sfLeanCheckConstantValLocalSpec Ψ) := by
  rintro ⟨rt, pool, env, cval, saf, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [sfLeanCheckConstantValLocalSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; by_cases ho : ops = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact hi _ _ h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, eF, R0, hm0, hbr⟩; refine ⟨cF, eF, R0, hm0, ?_⟩
  by_cases hfn : cF = 0#64 ∨ eF = 0#64; · rw [ite_eq_left hfn] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hfn] at hbr ⊢
  exact lkCps_mono (lkFieldGetSpec_mono_s 0) hbr fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono_s 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono_s 2) h fun _ _ h =>
    lkCps_mono sfCheckNameLocalSpec_mono h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_s h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckDupUnivParamsSpec_mono_s h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_s h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono sfExprCheckStructuralGenSpec_mono h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_s h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoMVarNoFVarSpec_mono_s h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_s h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoLooseBVarsSpec_mono_s h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_s h (fun _ _ => hi _ _) fun _ h =>
    lkExpValCps_mono (lkTcExprCallSpec_mono_s hΨm 0#64 13#32) h (fun _ _ => hi _ _) fun _ _ h =>
    lkExpValCps_mono (lkTcExprCallSpec_mono_s hΨm 8#64 7#32) h
      (fun _ _ h' => lkCps_mono lkDecCoreSpec_mono h' fun _ _ => hi _ _)
      fun _ _ h => lkCps_mono lkDecCoreSpec_mono h fun _ _ h =>
        lkCps_mono lkDecCoreSpec_mono h fun _ _ => hi _ _

public theorem lkLeanCheckValHasTypeSpec_mono_s {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (lkLeanCheckValHasTypeSpec Ψ sfExprCheckStructuralGenSpec) := by
  rintro ⟨rt, env, cval, val, saf, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanCheckValHasTypeSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; by_cases ho : ops = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact hi _ _ h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, dF, R0, hm0, hbr⟩; refine ⟨cF, dF, R0, hm0, ?_⟩
  by_cases hfn : cF = 0#64 ∨ dF = 0#64; · rw [ite_eq_left hfn] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hfn] at hbr ⊢
  exact lkCps_mono sfExprCheckStructuralGenSpec_mono hbr fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_s h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoMVarNoFVarSpec_mono_s h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_s h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoLooseBVarsSpec_mono_s h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_s h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono (lkFieldGetSpec_mono_s 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono_s 2) h fun _ _ h =>
    lkExpValCps_mono (lkTcExprCallSpec_mono_s hΨm 0#64 13#32) h (fun _ _ => hi _ _) fun _ _ h =>
    lkExpBoolCps_mono (lkTcIsDefEqSpec_mono_s hΨm) h
      (fun _ _ h' => lkCps_mono lkDecCoreSpec_mono h' fun _ _ => hi _ _)
      fun deq _ h => lkCps_mono lkDecCoreSpec_mono h fun _ _ h' => by
        cases deq <;> exact hi _ _ h'

public theorem sf_lean__check_constant_val_local_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) (hNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hChkNm : Γ.Has "lk_check_name" sfCheckNameLocalSpec)
    (hDup : Γ.Has "lk_check_dup_univ_params" lkCheckDupUnivParamsSpec)
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" sfExprCheckStructuralGenSpec)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (lkTcExprCallSpec Ψ 0#64 13#32))
    (hEs : Γ.Has "lean__add_decl_tc_ensure_sort" (lkTcExprCallSpec Ψ 8#64 7#32)) :
    ∀ xs m Q X, sfLeanCheckConstantValLocalSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_constant_val.body xs m Q X := by
  dsimp [lean__check_constant_val]; rintro ⟨rt, pool, env, cval, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__check_constant_val_body
  dsimp only [sfLeanCheckConstantValLocalSpec] at h
  sad_guard4 h
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨chkFn, esFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hef : esFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hfn R0 hm0
  srstep hNm (lkFieldGetSpec_mono_s 0) hbr; srstep hLps (lkFieldGetSpec_mono_s 1) hbr
  srstep hTy (lkFieldGetSpec_mono_s 2) hbr; srstep hChkNm sfCheckNameLocalSpec_mono hbr
  srtry_void hOk lkExpectOkRcSpec_mono_s hbr; sym => fsteps; ftactic =>
  srstep hDup lkCheckDupUnivParamsSpec_mono_s hbr
  srtry_void hOk lkExpectOkRcSpec_mono_s hbr; sym => fsteps; ftactic =>
  srstep hStruct sfExprCheckStructuralGenSpec_mono hbr
  srtry_void hOk lkExpectOkRcSpec_mono_s hbr; sym => fsteps; ftactic =>
  srstep hMv lkCheckNoMVarNoFVarSpec_mono_s hbr
  srtry_void hOk lkExpectOkRcSpec_mono_s hbr; sym => fsteps; ftactic =>
  srstep hLb lkCheckNoLooseBVarsSpec_mono_s hbr
  srtry_void hOk lkExpectOkRcSpec_mono_s hbr; sym => fsteps; ftactic =>
  srtry_val hChk (lkTcExprCallSpec_mono_s hΨm 0#64 13#32) hbr sortE; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hEs (lkTcExprCallSpec_mono_s hΨm 8#64 7#32) hbr ?_; clear hbr
  rintro ⟨ok2, ens, e2, ⟨⟩⟩ _ hbr; cases ok2
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec lkDecCoreSpec_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  srstep hDec lkDecCoreSpec_mono hbr
  exact wpRoInd_call_m hDec lkDecCoreSpec_mono hbr fun _ _ _ => by sym => fsteps

public theorem sf_lean__add_axiom_local_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hAxU : Γ.Has "lk_ax_val_is_unsafe" (lkScalarU8GetSpec 8))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" sfEnvStoreConstLocalSpec)
    (hChkCv : Γ.Has "lean__check_constant_val" (sfLeanCheckConstantValLocalSpec Ψ)) :
    ∀ xs m Q X, sfLeanAddAxiomLocalSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_axiom.body xs m Q X := by
  dsimp [lean__add_axiom]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_axiom_body; dsimp only [sfLeanAddAxiomLocalSpec] at h
  sad_guard4 h; sym => fsteps; ftactic =>
  srbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 0#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk0 : k = 0#32 := Classical.not_not.mp hk; subst hk0
  sym => fsteps; ftactic =>
  srstep hVal (lkFieldGetSpec_mono_s 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    srstep hGet lkCtorGetSpec_mono_s h; sym => fsteps; ftactic =>
    srbind hAxU (lkScalarU8GetSpec_mono_s 8) h iu
    by_cases hiu : iu ≠ 0#32
    · rw [ite_eq_left hiu] at h; sym => fsteps; ftactic =>
      srtry_void hChkCv (sfLeanCheckConstantValLocalSpec_mono hΨm) h; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq
    rw [ite_eq_right hiu] at h; have hiu0 : iu = 0#32 := Classical.not_not.mp hiu; subst hiu0
    sym => fsteps; ftactic =>
    srtry_void hChkCv (sfLeanCheckConstantValLocalSpec_mono hΨm) h; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hchk0 : check = 0#32 := Classical.not_not.mp hchk
  subst hchk0; sym => fsteps; ftactic =>
  exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq

public theorem sf_lean__add_defn_local_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hCvNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hDefV : Γ.Has "lk_defn_val_value" (lkFieldGetSpec 1))
    (hSaf : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" sfEnvStoreConstLocalSpec)
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseSpec)
    (hChkCv : Γ.Has "lean__check_constant_val" (sfLeanCheckConstantValLocalSpec Ψ))
    (hChkVal : Γ.Has "lean__check_val_has_type"
      (lkLeanCheckValHasTypeSpec Ψ sfExprCheckStructuralGenSpec)) :
    ∀ xs m Q X, sfLeanAddDefnLocalSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_defn.body xs m Q X := by
  dsimp [lean__add_defn]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_defn_body; dsimp only [sfLeanAddDefnLocalSpec] at h
  sad_guard4 h; sym => fsteps; ftactic =>
  srbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 1#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk1 : k = 1#32 := Classical.not_not.mp hk; subst hk1
  sym => fsteps; ftactic =>
  srstep hVal (lkFieldGetSpec_mono_s 0) h; srstep hGet lkCtorGetSpec_mono_s h
  srstep hDefV (lkFieldGetSpec_mono_s 1) h; srbind hSaf (lkScalarU8GetSpec_mono_s 32) h safety
  by_cases hs0 : safety = 0#32
  · rw [ite_eq_left hs0] at h; subst hs0
    by_cases hchk : check ≠ 0#32
    · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
      srtry_void hChkCv (sfLeanCheckConstantValLocalSpec_mono hΨm) h; sym => fsteps; ftactic =>
      srtry_void hStore sfEnvStoreConstLocalSpec_mono h; rw [ite_eq_left hchk] at h
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hChkVal (lkLeanCheckValHasTypeSpec_mono_s hΨm) h ?_; clear h
      rintro ⟨ok, e, ⟨⟩⟩ _ h; cases ok
      · simp only [↓reduceIte] at h; sym => fsteps; ftactic =>
          srstep hCvNm (lkFieldGetSpec_mono_s 0) h
          exact wpRoInd_call_m hErase lkEnvEraseSpec_mono h fun _ _ _ => by sym => fsteps
      simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps
    rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
    sym => fsteps; ftactic =>
    srtry_void hStore sfEnvStoreConstLocalSpec_mono h
    simp only [not_true_eq_false, ↓reduceIte] at h; sym => fsteps
  rw [ite_eq_right hs0] at h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    srtry_void hChkCv (sfLeanCheckConstantValLocalSpec_mono hΨm) h; sym => fsteps; ftactic =>
    srtry_void hChkVal (lkLeanCheckValHasTypeSpec_mono_s hΨm) h; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
  sym => fsteps; ftactic =>
  exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq

public theorem sf_lean__add_thm_local_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hThmV : Γ.Has "lk_thm_val_value" (lkFieldGetSpec 1))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" sfEnvStoreConstLocalSpec)
    (hIsProp : Γ.Has "lean__add_decl_tc_is_prop" (lkTcIsPropSpec Ψ))
    (hChkCv : Γ.Has "lean__check_constant_val" (sfLeanCheckConstantValLocalSpec Ψ))
    (hChkVal : Γ.Has "lean__check_val_has_type"
      (lkLeanCheckValHasTypeSpec Ψ sfExprCheckStructuralGenSpec)) :
    ∀ xs m Q X, sfLeanAddThmLocalSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_thm.body xs m Q X := by
  dsimp [lean__add_thm]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_thm_body; dsimp only [sfLeanAddThmLocalSpec] at h
  sad_guard4 h; sym => fsteps; ftactic =>
  srbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 2#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk2 : k = 2#32 := Classical.not_not.mp hk; subst hk2
  sym => fsteps; ftactic =>
  srstep hVal (lkFieldGetSpec_mono_s 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h
    by_cases hops : ops = 0#64; · rw [ite_eq_left hops] at h; subst hops; sym => fsteps
    rw [ite_eq_right hops] at h; rcases h with ⟨propFn, Rp, hmp, hbr⟩
    by_cases hpf : propFn = 0#64; · rw [ite_eq_left hpf] at hbr; subst hpf; sym => fsteps
    rw [ite_eq_right hpf] at hbr; sym => fsteps; ftactic =>
    clear Rp hmp
    srstep hGet lkCtorGetSpec_mono_s hbr; srstep hTy (lkFieldGetSpec_mono_s 2) hbr
    srstep hThmV (lkFieldGetSpec_mono_s 1) hbr
    srtry_void hChkCv (sfLeanCheckConstantValLocalSpec_mono hΨm) hbr; sym => fsteps; ftactic =>
    srtry_bool hIsProp (lkTcIsPropSpec_mono_s hΨm) hbr isP
    cases isP; · simp only [↓reduceIte] at hbr; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
    srtry_void hChkVal (lkLeanCheckValHasTypeSpec_mono_s hΨm) hbr; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono hbr fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
  sym => fsteps; ftactic =>
  exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq

public theorem sf_lean__add_opaque_local_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hOpV : Γ.Has "lk_opaque_val_value" (lkFieldGetSpec 1))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" sfEnvStoreConstLocalSpec)
    (hChkCv : Γ.Has "lean__check_constant_val" (sfLeanCheckConstantValLocalSpec Ψ))
    (hChkVal : Γ.Has "lean__check_val_has_type"
      (lkLeanCheckValHasTypeSpec Ψ sfExprCheckStructuralGenSpec)) :
    ∀ xs m Q X, sfLeanAddOpaqueLocalSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_opaque.body xs m Q X := by
  dsimp [lean__add_opaque]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_opaque_body; dsimp only [sfLeanAddOpaqueLocalSpec] at h
  sad_guard4 h; sym => fsteps; ftactic =>
  srbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 3#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk3 : k = 3#32 := Classical.not_not.mp hk; subst hk3
  sym => fsteps; ftactic =>
  srstep hVal (lkFieldGetSpec_mono_s 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    srstep hGet lkCtorGetSpec_mono_s h; srstep hOpV (lkFieldGetSpec_mono_s 1) h
    srtry_void hChkCv (sfLeanCheckConstantValLocalSpec_mono hΨm) h; sym => fsteps; ftactic =>
    srtry_void hChkVal (lkLeanCheckValHasTypeSpec_mono_s hΨm) h; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
  sym => fsteps; ftactic =>
  exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq

public section

/-- Polymorphic wrapper WP for `lk_env_add_quot` accepting ANY `SpecMono S_lean`. -/
theorem sf_lk_env_add_quot_local_wp_gen (Γ : Env)
    (S_lean : Spec [i64, i64, i64] [.bool, i32]) (hLeanM : SpecMono S_lean)
    (hLean : Γ.Has "lean__env_add_quot" S_lean) :
    ∀ xs m Q X, (fun (rt, pool, env, ()) m Q _ =>
      lkCps S_lean (rt, pool, env, ())
        (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') m) xs m Q X →
      Func.wp Γ lk_env_add_quot.body xs m Q X := by
  dsimp [lk_env_add_quot]; rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_env_add_quot_body
  sym => fsteps; ftactic =>
  refine wp_call_m hLean hLeanM h ?_; rintro ⟨ok, err, ⟨⟩⟩ _ h; cases ok <;> sym => fsteps

end

/-! ## 5. Strict `<= std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 EnvPostMono
#assert_std3 env_semScc_postMono
#assert_std3 budgetEnv_semScc_postMono
#assert_std3 chunk_sem_postMono
#assert_std3 chunkTables_sem_postMono
#assert_std3 semChunksTables_postMono
#assert_std3 linkedCertSccTables_sem_postMono
#assert_std3 extendFnEnv_postMono
#assert_std3 foldFnEnv_postMono
#assert_std3 extendSemEnv_postMono
#assert_std3 sfCanonΓplain_postMono
#assert_std3 sfCanonΓ3bPre_postMono
#assert_std3 sf3bAdCode_codeSpecMono
#assert_std3 sfEnvAddDeclRealSpec
#assert_std3 sfEnvAddDeclRealSpec_mono
#assert_std3 sf3bEnvAt_has_check_decl_hooks_real
#assert_std3 moduleOk_of_reordered_subset
#assert_std3 SfEnvConj
#assert_std3 sfFoldWpEnvX
#assert_std3 sfQuotPrefixRawFns
#assert_std3 sfQuotLivePrefixFns
#assert_std3 sfQuotWpEnv
#assert_std3 sfQuotWpEnv_conj
#assert_std3 sfQuotWpEnv_postMono
#assert_std3 sfQuotWpEnv_xFree
#assert_std3 sfQuotWpEnv_le_sfCanonΓL1
#assert_std3 sfQuotWp_has_of_sub
#assert_std3 sfL1CoreLiveFns
#assert_std3 sfL1WpEnv
#assert_std3 sfL1WpEnv_conj
#assert_std3 sfL1WpEnv_postMono
#assert_std3 sfL1WpEnv_xFree
#assert_std3 sfL1WpEnv_le_sfCanonΓL1
#assert_std3 sfL1Wp_has_of_sub
#assert_std3 sfQuotWpEnv_le_sfL1WpEnv
#assert_std3 sfL1WpEnv_embeds_moduleOk
#assert_std3 sfCoreNoEmFns
#assert_std3 sfCoreDead25
#assert_std3 sfCoreLiveCertFns
#assert_std3 sfQuotWpEnv_embeds_coreFullCert
#assert_std3 sfCanonΓL1_embeds_coreFullCert
#assert_std3 sfEnvDeclPrefixFns
#assert_std3 sfEnvDeclDead26
#assert_std3 sfEnvDeclLiveFns
#assert_std3 sfQuotWpEnv_embeds_envDeclCert
#assert_std3 sfCanonΓL1_embeds_envDeclCert
#assert_std3 sfQuotBuildLiveFns
#assert_std3 sfQuotWpEnv_embeds_quotBuildCert
#assert_std3 sfCanonΓL1_embeds_quotBuildCert
#assert_std3 sfEnvAddConstLocalSpec
#assert_std3 sfEnvSetConstLocalSpec
#assert_std3 sfEnvFindRtLocalSpec
#assert_std3 sfQuotCheckFreshLocalSpec
#assert_std3 sfLeanEnvAddQuotGenSpec
#assert_std3 sfLeanEnvAddQuotLocalSpec
#assert_std3 sfEnvAddQuotLocalSpec
#assert_std3 sfCheckNameLocalSpec
#assert_std3 sfLeanCheckConstantValLocalSpec
#assert_std3 sfEnvStoreConstLocalSpec
#assert_std3 sfLeanAddAxiomLocalSpec
#assert_std3 sfLeanAddDefnLocalSpec
#assert_std3 sfLeanAddThmLocalSpec
#assert_std3 sfLeanAddOpaqueLocalSpec
#assert_std3 sfLeanAddMutualLocalSpec
#assert_std3 sfEnvAddDeclLocalSpec
#assert_std3 sfEnvAddConstLocalSpec_mono
#assert_std3 sfEnvSetConstLocalSpec_mono
#assert_std3 sfEnvFindRtLocalSpec_mono
#assert_std3 sfQuotCheckFreshLocalSpec_mono
#assert_std3 sfCheckNameLocalSpec_mono
#assert_std3 sfEnvStoreConstLocalSpec_mono
#assert_std3 sfLeanCheckConstantValLocalSpec_mono
#assert_std3 lkLeanCheckValHasTypeSpec_mono_s
#assert_std3 lkExprEqvSpec_mono_s
#assert_std3 sf_lk_env_contains_local_wp
#assert_std3 sf_lk_check_name_local_wp
#assert_std3 sf_lean__quot_check_fresh_local_wp
#assert_std3 sf_lean__env_add_quot_gen_wp
#assert_std3 sf_lean__env_add_quot_local_wp
#assert_std3 sf_lk_env_add_quot_local_wp_gen
#assert_std3 sf_lean__check_constant_val_local_wp
#assert_std3 sf_lean__add_axiom_local_wp
#assert_std3 sf_lean__add_defn_local_wp
#assert_std3 sf_lean__add_thm_local_wp
#assert_std3 sf_lean__add_opaque_local_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
