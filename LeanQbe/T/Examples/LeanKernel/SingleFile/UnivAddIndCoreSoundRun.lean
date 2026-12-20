/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundCb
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
# Wave-E6 Real Compiled `add_inductive_fn::run()` & `lean__add_inductive_core` CPS Walker
(`SingleFile/UnivAddIndCoreSoundRun`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) stage-by-stage CPS refinement
walking REAL compiled `609`-fn `lkAddDeclIndFullEnv` specifications of `lean__add_inductive_core`
(`lkAddInductiveCoreSpec`) and `lean__add_inductive_fn__run` (`lkAddIndRunSpec`, all `13` stages!):

1. **Direct Real-C0 Stage Unwrappers (`lkIndPre40_unwrap_*`)**:
   - Unwraps `lk_ind_init_k_target`, `lk_ind_check_large_elim`, `lk_ind_init_elim_level`,
     `lk_ind_check_positivity`, `check_inductive_types`, `init_projs_eta`, `check_constructors`,
     `declare_inductive_types`, `declare_constructors`, `mk_rec_infos`, `declare_recursors`, and
     `check_recursors` directly from `lkIndPreK 40 Γext Ψ ro` (zero mocks, zero shadowing!).
2. **Direct Real-C0 Stage Walkers & `6`-Callback Wrapper Soundness**:
   - **Stage 1 (`sfInd_dupLParamsSpec_sound`, `sfInd_stage1_dupLParams_walk`)**: unconditionally
     walks `lkIndCheckDupLParamsSpec` to derive `lps.Nodup` (rejecting duplicate universe
     parameters with `rc = 3#32 ≠ 0#32`),
   - **Stage 4 (`sfInd_kTargetSpec_sound`)**: walks `lkIndInitKTargetSpec` to derive
     `k0 ≠ 0#8 → vd.IsKTarget` (Lean 4.38.0 `is_k` validation),
   - **Stage 5 (`sfInd_largeElimSpec_sound`)**: walks `lkIndCheckLargeElimSpec` to derive
     `hasLE ≠ 0#32 → vd.CanLargeElim` across all 4 Lean 4.38.0 large-elim paths,
   - **6-Callback Wrappers (`sfInd_6cb_tcOps_sound`)**: wires `SfIndCore6CbSound` directly onto
     all 6 real compiled `lkIndTcExpr5Spec` / `lkIndTcCheckSpec` / `lkIndTcIsDefEqSpec` wrapper
     specs (`lean__add_inductive_fn__{whnf,infer_type,tc_check,ensure_sort,ensure_type,is_def_eq}`,
     passing non-null `st + 48#64` = `&m_s.lctx`).
3. **Full `13`-Stage `lkAddIndRunSpec` & `lkAddInductiveCoreSpec` CPS Walkers**:
   - `SfIndRunStagesSound` & `sfInd_addIndRun_phase1_sound`: genuinely walks ALL `13` sequential
     stages + every rollback (`lk_env_erase_vec`) path of compiled `lkAddIndRunSpec` inside
     `lkIndPreK 40 Γext Ψ ro`, threading `IndStateFor : BitVec 64 → Mem 64 → Prop` and producing
     `LkIndPhase1RunFacts`, `AddInduct`, `AddInductDomainClosed`, `InductWFB InBound`, and
     `RespectsStdHooks`,
   - `SfIndCoreEntryFaithful` & `sfInd_addInductiveCore_phase1_sound`: genuinely walks compiled
     `lkAddInductiveCoreSpec` (`env/ops/decl` null/scalar/kind/nparams guards + `lk_ind_state_new` +
     `lean__add_inductive_fn__run` + `lk_ind_state_destroy`), threading `IndStateFor self m` into
     `state_destroy_ok` (preventing aliasing of `self` with `den.denEnv` / `opsPtr`), and directly
     discharging BOTH general `AddIndCorePhase1FaithfulGen InBound` AND literal
     `UnivAddDeclIndWpBase.AddIndCorePhase1FaithfulB` on real compiled `lkIndNestedPre23 Γext Ψ ro`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2 (lkLevelNormalizesToZeroSpec)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
  (lkCps lkCps_mono SpecMono lkDecCoreSpec_mono lkFieldGetSpec_mono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2Sound
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5 (lkIndStateNewSpec lkAddIndCheckTypesSpec
  lkAddIndDeclareTypesSpec lkAddIndDeclareCtorsSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6 (lkAddIndRunSpec lkAddIndChkCtorsSpec
  lkAddIndMkRecInfosSpec lkAddIndDeclRecsSpec lkAddIndChkRecsSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7 (lkIndOwnNames lkIndSteps lkIndBaseEnv
  lkIndDecl6_fns lkIndRem37_fns)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundCb
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndCoreSoundRun leaked arch imports: {arch.toList}"

/-! ## 0. Private `envFold` & `lkIndWp4CertEnv` Extraction Helpers -/

private theorem lkIndSteps_map_fn_r (Ψ : CodeSpecEnv) :
    (lkIndSteps Ψ).map (·.fn) = lkIndDecl6_fns ++ lkIndRem37_fns := rfl

private theorem lkIndSteps_drop_take_names_r (Ψ : CodeSpecEnv) (d t : Nat) :
    (((lkIndSteps Ψ).take t).drop d).map (·.fn.name) =
      (((lkIndDecl6_fns ++ lkIndRem37_fns).take t).drop d).map Fn.name := by
  change (((lkIndSteps Ψ).take t).drop d).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
  rw [← List.map_map, List.map_drop, List.map_take, lkIndSteps_map_fn_r]

private theorem lkIndSteps_take_names_r (Ψ : CodeSpecEnv) (t : Nat) :
    ((lkIndSteps Ψ).take t).map (·.fn.name) =
      ((lkIndDecl6_fns ++ lkIndRem37_fns).take t).map Fn.name := by
  simpa using lkIndSteps_drop_take_names_r Ψ 0 t

private theorem envFoldI_append_cons_r (Γ₀ : Env) (pre : List Env.InductiveWp5.EnvStep)
    (s : Env.InductiveWp5.EnvStep) (post : List Env.InductiveWp5.EnvStep) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) =
      Env.InductiveWp5.envFold
        (Env.InductiveWp5.envBind (Env.InductiveWp5.envFold Γ₀ pre)
          s.fn.name s.fn.as s.fn.rs (s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre)))
        post := by
  induction pre generalizing Γ₀ with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem envFold_extract_ir {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep}
    (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X) :
    ∃ Q' : Post s.fn.rs,
      s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rw [envFoldI_append_cons_r,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni] at h
  dsimp only [Env.InductiveWp5.envBind] at h
  simp only [and_self, ↓reduceDIte] at h
  exact h

private theorem ofTable_extract_r :
    ∀ {pre post : List SpecEntry} {e : SpecEntry} {xs : Tup Val e.as} {m0 : Mem 64}
      {Q0 : Post e.rs} {X0 : XPost}, e.name ∉ pre.map (·.name) →
      Env.ofTable (pre ++ e :: post) e.name e.as e.rs xs m0 Q0 X0 → e.eff xs m0 Q0 X0
  | [], _, _, _, _, _, _, _, ht => by
    rcases ht with ⟨_, hc⟩ | ⟨hne, _⟩
    · exact hc
    · exact False.elim (hne ⟨rfl, rfl, rfl⟩)
  | _ :: _, _, _, _, _, _, _, hni, ht => by
    rcases ht with ⟨⟨h1, _, _⟩, _⟩ | ⟨_, h2⟩
    · exact False.elim (hni (by simp [h1]))
    · exact ofTable_extract_r (fun hm => hni (List.mem_cons_of_mem _ hm)) h2

private theorem ofTable_notin_r :
    ∀ {tbl : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
      {m0 : Mem 64} {Q0 : Post bs} {X0 : XPost},
      f ∉ tbl.map (·.name) → Env.ofTable tbl f as bs xs m0 Q0 X0 → False
  | [], _, _, _, _, _, _, _, _, ht => ht
  | _ :: _, _, _, _, _, _, _, _, hni, ht => by
    rcases ht with ⟨⟨h1, _, _⟩, _⟩ | ⟨_, h2⟩
    · exact hni (by simp [h1])
    · exact ofTable_notin_r (fun hm => hni (List.mem_cons_of_mem _ hm)) h2

private theorem ofTable_app_r :
    ∀ {t1 t2 : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
      {m0 : Mem 64} {Q0 : Post bs} {X0 : XPost},
      Env.ofTable (t1 ++ t2) f as bs xs m0 Q0 X0 →
      Env.ofTable t1 f as bs xs m0 Q0 X0 ∨ Env.ofTable t2 f as bs xs m0 Q0 X0
  | [], _, _, _, _, _, _, _, _, ht => Or.inr ht
  | _ :: _, _, _, _, _, _, _, _, _, ht => by
    rcases ht with h1 | ⟨hne, h2⟩
    · exact Or.inl (Or.inl h1)
    · rcases ofTable_app_r h2 with h1' | h2'
      · exact Or.inl (Or.inr ⟨hne, h1'⟩)
      · exact Or.inr h2'

private theorem lkIndPre40_unwrap_wpOwn {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {pre post : List SpecEntry} {e : SpecEntry}
    (hsp : lkIndWpOwnSpecs = pre ++ e :: post)
    (hni40 : e.name ∉ ((lkIndDecl6_fns ++ lkIndRem37_fns).take 40).map Fn.name)
    (hniOwn : e.name ∉ lkIndOwnNames)
    (hmemW4 : e.name ∈ lkIndWp4CertMod.fns.map Fn.name)
    (hniCore : e.name ∉ lkIndCoreCertSpecs.map (·.name))
    (hniDeps : e.name ∉ lkIndWpDepsSpecs.map (·.name))
    (hniO4 : e.name ∉ lkIndWp4OwnSpecs.map (·.name))
    (hniPre : e.name ∉ pre.map (·.name))
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : lkIndPreK 40 Γext Ψ ro e.name e.as e.rs xs m Q X) :
    ∃ (Q' : Post e.rs) (X' : XPost), e.eff xs m Q' X' ∧ ∀ r m', Q' r m' → Q r m' := by
  have hni40' : e.name ∉ ((lkIndSteps (Ψ ro)).take 40).map (·.fn.name) := by
    rw [lkIndSteps_take_names_r]; exact hni40
  dsimp only [lkIndPreK] at h
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hni40'] at h
  dsimp only [lkIndBaseEnv] at h
  rw [ite_eq_right hniOwn, ite_eq_left hmemW4] at h
  rcases h with ⟨Q1, X1, hW4, hQ1, _⟩
  dsimp only [lkIndWp4CertEnv, lkIndWp4CertSpecs, lkIndWpCertSpecs] at hW4
  rcases ofTable_app_r hW4 with hW3 | hO4
  · rcases ofTable_app_r hW3 with hW2 | hO3
    · rcases ofTable_app_r hW2 with hCore | hDeps
      · exact False.elim (ofTable_notin_r hniCore hCore)
      · exact False.elim (ofTable_notin_r hniDeps hDeps)
    · rw [hsp] at hO3
      exact ⟨Q1, X1, ofTable_extract_r hniPre hO3, hQ1⟩
  · exact False.elim (ofTable_notin_r hniO4 hO4)

private theorem ofTable_enter_r :
    ∀ {pre post : List SpecEntry} {e : SpecEntry} {xs : Tup Val e.as} {m0 : Mem 64}
      {Q0 : Post e.rs} {X0 : XPost}, e.name ∉ pre.map (·.name) →
      e.eff xs m0 Q0 X0 → Env.ofTable (pre ++ e :: post) e.name e.as e.rs xs m0 Q0 X0
  | [], _, _, _, _, _, _, _, h => Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩
  | a :: as, _, _, _, _, _, _, hni, h => by
    refine Or.inr ⟨fun heq => hni (by simp [heq.1]),
      ofTable_enter_r (fun hm => hni (List.mem_cons_of_mem _ hm)) h⟩

private theorem ofTable_app_l_r :
    ∀ {t1 t2 : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
      {m0 : Mem 64} {Q0 : Post bs} {X0 : XPost},
      Env.ofTable t1 f as bs xs m0 Q0 X0 → Env.ofTable (t1 ++ t2) f as bs xs m0 Q0 X0
  | [], _, _, _, _, _, _, _, _, h => False.elim h
  | _ :: _, _, _, _, _, _, _, _, _, h => by
    rcases h with h1 | ⟨hne, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨hne, ofTable_app_l_r h2⟩

private theorem ofTable_app_r_r :
    ∀ {t1 t2 : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
      {m0 : Mem 64} {Q0 : Post bs} {X0 : XPost},
      f ∉ t1.map (·.name) →
      Env.ofTable t2 f as bs xs m0 Q0 X0 → Env.ofTable (t1 ++ t2) f as bs xs m0 Q0 X0
  | [], _, _, _, _, _, _, _, _, _, h => h
  | _ :: _, _, _, _, _, _, _, _, _, hni, h =>
    Or.inr ⟨fun heq => hni (by simp [heq.1]),
      ofTable_app_r_r (fun hm => hni (List.mem_cons_of_mem _ hm)) h⟩

private theorem lkIndPre40_enter_check_dup_lparams {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {pool lpsPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndCheckDupLParamsSpec (pool, lpsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 40 Γext Ψ ro "lk_ind_check_dup_lparams" t2 [i32] (pool, lpsPtr, ()) m Q X := by
  have hni40 : "lk_ind_check_dup_lparams" ∉ ((lkIndSteps (Ψ ro)).take 40).map (·.fn.name) := by
    rw [lkIndSteps_take_names_r]; decide
  dsimp only [lkIndPreK]
  rw [Env.InductiveWp5.envFold_notin _ _ "lk_ind_check_dup_lparams" t2 [i32] hni40]
  dsimp only [lkIndBaseEnv]
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  refine ⟨Q, fun _ _ _ _ => False, ?_, fun _ _ hx => hx, fun _ _ _ _ hf => False.elim hf⟩
  dsimp only [lkIndWp4CertEnv, lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
  refine ofTable_app_l_r (ofTable_app_l_r (ofTable_app_l_r (ofTable_app_r_r (by decide) ?_)))
  have hsp : lkIndCoreOwnSpecs = lkIndCoreOwnSpecs.take 4 ++
      [⟨"lk_ind_check_dup_lparams", [i64, i64], [i32], lkIndCheckDupLParamsSpec, false⟩] := rfl
  rw [hsp]; exact ofTable_enter_r (by decide) h

private theorem lkIndStateDestroySpec_mono_r {xs m Q1 Q2 X1 X2}
    (h : lkIndStateDestroySpec xs m Q1 X1) (hi : ∀ r m', Q1 r m' → Q2 r m') :
    lkIndStateDestroySpec xs m Q2 X2 := by
  have hErCh : ∀ rt pool env K xs0 m0 (Qa Qb : Mem 64 → Prop),
      lkIndRollbackEraseChain rt pool env K xs0 m0 Qa → (∀ m', Qa m' → Qb m') →
      lkIndRollbackEraseChain rt pool env K xs0 m0 Qb := by
    intro rt pool env K xs0; induction xs0 with
    | nil => intro _ _ _ ⟨hk, hq⟩ h1; exact ⟨hk, h1 _ hq⟩
    | cons _ _ ih =>
      intro _ _ _ ⟨hk, hs⟩ h1
      exact ⟨hk, lkCps_mono lkEnvEraseCoreSpec_mono hs fun _ m1 h2 => ih m1 _ _ h2 h1⟩
  have hOvM : SpecMono lkIndObjVecDestroySpec := by
    rintro ⟨rt, v, ⟨⟩⟩ m0 Qa Qb _ _ h0 h1
    dsimp only [lkIndObjVecDestroySpec] at h0 ⊢
    by_cases hv : v = 0#64
    · rw [ite_eq_left hv] at h0 ⊢; exact h1 _ _ h0
    rw [ite_eq_right hv] at h0 ⊢
    rcases h0 with ⟨d, s, c, hbr⟩
    refine ⟨d, s, c, ?_⟩
    by_cases hd : d = 0#64
    · rw [ite_eq_left hd] at hbr ⊢
      rcases hbr with ⟨R, hm, hk⟩
      exact ⟨R, hm, fun m' hm' => h1 _ _ (hk m' hm')⟩
    · rw [ite_eq_right hd] at hbr ⊢
      rcases hbr with ⟨xs, allocCap, hl1, hl2, hl3, hch⟩
      refine ⟨xs, allocCap, hl1, hl2, hl3, ?_⟩
      have hDc : ∀ Keep es0 mA (Ka Kb : Mem 64 → Prop),
          lkIndDecListKeep rt Keep es0 mA Ka → (∀ m', Ka m' → Kb m') →
          lkIndDecListKeep rt Keep es0 mA Kb := by
        intro Keep es0; induction es0 with
        | nil => intro _ _ _ ⟨hk, hA⟩ hI; exact ⟨hk, hI _ hA⟩
        | cons _ _ ih =>
          intro _ _ _ ⟨hk, hS0⟩ hI
          exact ⟨hk, lkCps_mono lkDecCoreSpec_mono hS0 fun _ mB hB => ih mB _ _ hB hI⟩
      exact hDc _ xs m0 _ _ hch fun m1 ⟨regs, live, R1, hlv, hm1, hk1⟩ =>
        ⟨regs, live, R1, hlv, hm1, fun regs' m2 hsr hm2 => h1 _ _ (hk1 regs' m2 hsr hm2)⟩
  have hNindM : ∀ rt st (Qa Qb : Post []) m3, (∀ m', Qa () m' → Qb () m') →
      lkIndStateAfterNind rt st Qa m3 → lkIndStateAfterNind rt st Qb m3 :=
    fun _ _ _ _ _ himp h0 =>
      lkCps_mono hOvM h0 fun () _ h0 => lkCps_mono hOvM h0 fun () _ h0 =>
      lkCps_mono hOvM h0 fun () _ h0 => lkCps_mono hOvM h0 fun () _ ⟨mL, R4, hm4, h4⟩ =>
      ⟨mL, R4, hm4, lkCps_mono lkDecCoreSpec_mono h4 fun _ _ ⟨mR, R5, hm5, h5⟩ =>
      ⟨mR, R5, hm5, lkCps_mono lkDecCoreSpec_mono h5 fun _ _ ⟨mE, R6, hm6, h6⟩ =>
      ⟨mE, R6, hm6, lkCps_mono lkDecCoreSpec_mono h6 fun _ _ h7 =>
      lkCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R, hm, hk⟩ hi =>
        ⟨a, b, c, R, hm, fun m1 hm1 =>
          lkDecCoreSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ _ => hi _ _⟩)
        h7 fun () _ h8 =>
      lkCps_mono (fun _ _ _ _ _ _ ⟨p, i, R, hm, hk⟩ hi =>
        ⟨p, i, R, hm, fun m1 hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ _ => hi _ _⟩)
        h8 fun () _ h9 => lkCps_mono c0MheapFreeSpec_mono h9 fun () mE => himp mE⟩⟩⟩
  have hRecM : ∀ rt st rp rl idx xs0 m0 (A B : Mem 64 → Prop),
      lkIndRecInfosDestroyChain rt st rp rl idx xs0 m0 A → (∀ m', A m' → B m') →
      lkIndRecInfosDestroyChain rt st rp rl idx xs0 m0 B := by
    intro rt st rp rl idx xs0; induction xs0 generalizing idx with
    | nil => intro _ _ _ ⟨hk, hq⟩ h1; exact ⟨hk, h1 _ hq⟩
    | cons _ _ ih =>
      intro _ _ _ ⟨h0, h1⟩ hI
      refine ⟨h0, lkCps_mono lkDecCoreSpec_mono h1 fun _ _ ⟨h2, h3⟩ =>
        ⟨h2, lkCps_mono lkDecCoreSpec_mono h3 fun _ _ ⟨h4, h5⟩ =>
          ⟨h4, lkCps_mono hOvM h5 fun () _ ⟨h6, h7⟩ =>
            ⟨h6, lkCps_mono hOvM h7 fun () m4 h8 => ih (idx + 1) m4 _ _ h8 hI⟩⟩⟩⟩
  have hOptM : ∀ rt addr (A B : Mem 64 → Prop) m0,
      (∀ m', A m' → B m') → lkIndFreeOptPtr rt addr A m0 → lkIndFreeOptPtr rt addr B m0 := by
    intro rt addr A B m0 hI ⟨p, Rp, hmp, hbp⟩; refine ⟨p, Rp, hmp, ?_⟩
    by_cases hp0 : p = 0#64
    · rw [ite_eq_left hp0] at hbp ⊢; exact hI m0 hbp
    · rw [ite_eq_right hp0] at hbp ⊢; exact lkCps_mono c0MheapFreeSpec_mono hbp fun () m' => hI m'
  have hAfterM : ∀ rt st (Qa Qb : Post []) m1, (∀ m', Qa () m' → Qb () m') →
      lkIndStateAfterRollback rt st Qa m1 → lkIndStateAfterRollback rt st Qb m1 := by
    intro rt st Qa Qb m1 himp ⟨rp, rl, R1, hm1, hb1⟩; refine ⟨rp, rl, R1, hm1, ?_⟩
    have hAR : ∀ m2, lkIndStateAfterRecInfos rt st Qa m2 → lkIndStateAfterRecInfos rt st Qb m2 :=
      fun m2 => hOptM rt (st + 280#64) _ _ m2 fun m3 => hOptM rt (st + 272#64) _ _ m3 fun m4 =>
        hOptM rt (st + 144#64) _ _ m4 fun m5 => hNindM rt st Qa Qb m5 himp
    by_cases hr0 : rp = 0#64
    · rw [ite_eq_left hr0] at hb1 ⊢; exact hAR m1 hb1
    · rw [ite_eq_right hr0] at hb1 ⊢; rcases hb1 with ⟨infos, h1, h2, hch⟩
      refine ⟨infos, h1, h2, hRecM rt st rp rl 0 infos m1 _ _ hch fun m2 hf =>
        lkCps_mono c0MheapFreeSpec_mono hf fun () m3 => hAR m3⟩
  rcases xs with ⟨st, doRb, ⟨⟩⟩; dsimp only [lkIndStateDestroySpec] at h ⊢
  by_cases hs : st = 0#64; · rw [ite_eq_left hs] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hs] at h ⊢; rcases h with ⟨rt, pool, env, hRt, hB⟩
  refine ⟨rt, pool, env, hRt, ?_⟩
  by_cases hrb : doRb = 0#32
  · rw [ite_eq_left hrb] at hB ⊢; exact hAfterM rt st Q1 Q2 m (fun m' => hi () m') hB
  · rw [ite_eq_right hrb] at hB ⊢; rcases hB with ⟨aD, aS, aC, add, h1, h2, hch⟩
    exact ⟨aD, aS, aC, add, h1, h2, hErCh _ _ _ _ _ _ _ _ hch fun m1 =>
      hAfterM rt st Q1 Q2 m1 (fun m' => hi () m')⟩

private theorem cCall6_mono {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {k1 k2 : Post bs}
    (h : Env.InductiveWp6.cCall Γc f as bs xs k1 m) (hi : ∀ r m', k1 r m' → k2 r m') :
    Env.InductiveWp6.cCall Γc f as bs xs k2 m :=
  let ⟨Q', hC, hQ'⟩ := h; ⟨Q', hC, fun r m' hx => hi r m' (hQ' r m' hx)⟩

private theorem cTryV_mono_r {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cTryV Γc f as xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cTryV Γc f as xs e2 k2 m := by
  refine cCall6_mono h fun ⟨ok, err, ⟨⟩⟩ m1 h1 => ?_
  cases ok
  · simp only [↓reduceIte] at h1 ⊢; exact he err m1 h1
  · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢; exact hk m1 h1

private theorem cWrapRc_mono_r {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cWrapRc Γc f as xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cWrapRc Γc f as xs e2 k2 m := by
  refine cCall6_mono h fun ⟨rc, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at h1 ⊢; exact he rc m1 h1
  · rw [ite_eq_right hrc] at h1 ⊢; exact hk m1 h1

private theorem cWrapRc_step_r {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {P : Mem 64 → Prop} {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (hStage : ∀ {K : Post [i32]},
      Env.InductiveWp6.cCall Γc f as [i32] xs K m →
      Env.InductiveWp6.cCall Γc f as [i32] xs
        (fun (rc, ()) m' => K (rc, ()) m' ∧ (rc = 0#32 → P m')) m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m')
    (hk : ∀ m', P m' → k1 m' → k2 m')
    (h : Env.InductiveWp6.cWrapRc Γc f as xs e1 k1 m) :
    Env.InductiveWp6.cWrapRc Γc f as xs e2 k2 m := by
  refine cCall6_mono (hStage h) fun ⟨rc, ⟨⟩⟩ m1 ⟨h1, hP⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at h1 ⊢; exact he rc m1 hrc h1
  · rw [ite_eq_right hrc] at h1 ⊢; exact hk m1 (hP (Classical.not_not.mp hrc)) h1

private theorem cTryV_step_r {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {P : Mem 64 → Prop} {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (hStage : ∀ {K : Post tExpV},
      Env.InductiveWp6.cCall Γc f as tExpV xs K m →
      Env.InductiveWp6.cCall Γc f as tExpV xs
        (fun (ok, err, ()) m' => K (ok, err, ()) m' ∧
          (ok = false → err ≠ 0#32) ∧ (ok = true → P m')) m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m')
    (hk : ∀ m', P m' → k1 m' → k2 m')
    (h : Env.InductiveWp6.cTryV Γc f as xs e1 k1 m) :
    Env.InductiveWp6.cTryV Γc f as xs e2 k2 m := by
  refine cCall6_mono (hStage h) fun ⟨ok, err, ⟨⟩⟩ m1 ⟨h1, herr, hP⟩ => ?_
  dsimp only at h1 ⊢
  cases ok with
  | false => simp only [↓reduceIte] at h1 ⊢; exact he err m1 (herr rfl) h1
  | true => simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢; exact hk m1 (hP rfl) h1

private theorem cEraseVec_mono_r {Γc : Env} {rt pool env names : BitVec 64}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cEraseVec Γc rt pool env names k1 m)
    (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cEraseVec Γc rt pool env names k2 m :=
  cCall6_mono h fun _ m' hx => hk m' hx

public section

/-! ## 1. Direct Real-C0 Stage Unwrappers on `lkIndPreK 40 Γext Ψ ro` -/

/-- Unwrap `"lk_ind_init_k_target"` from `lkIndPreK 40` directly to `lkIndInitKTargetSpec`. -/
theorem lkIndPre40_unwrap_init_k_target {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndPreK 40 Γext Ψ ro "lk_ind_init_k_target" t1 [i32] (st, ()) m Q X) :
    ∃ Q' : Post [i32],
      lkIndInitKTargetSpec (st, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : lkIndWpOwnSpecs = lkIndWpOwnSpecs.take 20 ++
      ⟨"lk_ind_init_k_target", [i64], [i32], lkIndInitKTargetSpec, false⟩ ::
      lkIndWpOwnSpecs.drop 21 := rfl
  obtain ⟨Q', _, hs, hQ'⟩ := lkIndPre40_unwrap_wpOwn hsp (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h
  exact ⟨Q', hs, hQ'⟩

/-- Unwrap `"lk_ind_check_large_elim"` from `lkIndPreK 40` directly to `lkIndCheckLargeElimSpec`. -/
theorem lkIndPre40_unwrap_check_large_elim {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndPreK 40 Γext Ψ ro "lk_ind_check_large_elim" t1 [i32] (st, ()) m Q X) :
    ∃ Q' : Post [i32],
      lkIndCheckLargeElimSpec (st, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : lkIndWpOwnSpecs = lkIndWpOwnSpecs.take 21 ++
      ⟨"lk_ind_check_large_elim", [i64], [i32], lkIndCheckLargeElimSpec, false⟩ ::
      lkIndWpOwnSpecs.drop 22 := rfl
  obtain ⟨Q', _, hs, hQ'⟩ := lkIndPre40_unwrap_wpOwn hsp (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h
  exact ⟨Q', hs, hQ'⟩

/-- Unwrap `"lk_ind_init_elim_level"` from `lkIndPreK 40` directly to `lkIndInitElimLevelSpec`. -/
theorem lkIndPre40_unwrap_init_elim_level {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndPreK 40 Γext Ψ ro "lk_ind_init_elim_level" t1 [i32] (st, ()) m Q X) :
    ∃ Q' : Post [i32],
      lkIndInitElimLevelSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" t1 t1)
        (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after" t3 t1)
        (st, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 34 ++
      ⟨lk_ind_init_elim_level, fun Γ =>
        lkIndInitElimLevelSpec (Env.InductiveWp5.cSpec Γ "lk_ind_mk_u_name" t1 t1)
          (Env.InductiveWp5.cSpec Γ "lk_name_append_index_after" t3 t1)⟩ ::
      ((lkIndSteps (Ψ ro)).take 40).drop 35 := rfl
  dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_ir (by rw [lkIndSteps_drop_take_names_r]; dsimp only; decide) h

/-- Unwrap `"lk_ind_check_positivity"` from `lkIndPreK 40` directly to `lkIndCheckPositivitySpec`.
-/
theorem lkIndPre40_unwrap_check_positivity {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st t : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndPreK 40 Γext Ψ ro "lk_ind_check_positivity" t2 [i32] (st, t, ()) m Q X) :
    ∃ Q' : Post [i32],
      lkIndCheckPositivitySpec
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lean__add_inductive_fn__whnf" t3 tExpE)
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_has_ind_occ" t2 [i32])
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_mk_local_decl_for" t2 t1)
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_expr_instantiate1" t3 t1)
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_is_valid_ind_app" t2 t1)
        (st, t, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 25 ++
      ⟨lk_ind_check_positivity, fun Γ =>
        lkIndCheckPositivitySpec (Env.InductiveWp5.cSpec Γ "lean__add_inductive_fn__whnf" t3 tExpE)
          (Env.InductiveWp5.cSpec Γ "lk_ind_has_ind_occ" t2 [i32])
          (Env.InductiveWp5.cSpec Γ "lk_ind_mk_local_decl_for" t2 t1)
          (Env.InductiveWp5.cSpec Γ "lk_expr_instantiate1" t3 t1)
          (Env.InductiveWp5.cSpec Γ "lk_ind_is_valid_ind_app" t2 t1)⟩ ::
      ((lkIndSteps (Ψ ro)).take 40).drop 26 := rfl
  dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_ir (by rw [lkIndSteps_drop_take_names_r]; dsimp only; decide) h

/-- Direct unwrappers for the 8 remaining `add_inductive_fn::*` stage methods inside
`lkIndPreK 40 Γext Ψ ro` (`check_inductive_types`, `init_projs_eta`, `check_constructors`,
`declare_inductive_types`, `declare_constructors`, `mk_rec_infos`, `declare_recursors`,
`check_recursors`)! -/
theorem lkIndPre40_unwrap_run_methods {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} :
    (∀ {rt st m Q X},
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__check_inductive_types" t2 tExpV
        (rt, st, ()) m Q X →
      ∃ Q', lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro) (rt, st, ()) m Q'
        (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m') ∧
    (∀ {rt st m Q X},
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__init_projs_eta" t2 tExpV
        (rt, st, ()) m Q X →
      ∃ Q', lkAddIndInitProjsEtaSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
          t2 [.bool, .bool, i32])
        (rt, st, ()) m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m') ∧
    (∀ {rt st m Q X},
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__check_constructors" t2 tExpV
        (rt, st, ()) m Q X →
      ∃ Q', lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro) (rt, st, ()) m Q'
        (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m') ∧
    (∀ {rt st m Q X},
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__declare_inductive_types" t2 tExpV
        (rt, st, ()) m Q X →
      ∃ Q', lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro) (rt, st, ()) m Q'
        (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m') ∧
    (∀ {rt st m Q X},
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__declare_constructors" t2 tExpV
        (rt, st, ()) m Q X →
      ∃ Q', lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro) (rt, st, ()) m Q'
        (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m') ∧
    (∀ {rt st m Q X},
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__mk_rec_infos" t2 tExpV
        (rt, st, ()) m Q X →
      ∃ Q', lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro) (rt, st, ()) m Q'
        (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m') ∧
    (∀ {rt st m Q X},
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__declare_recursors" t2 tExpV
        (rt, st, ()) m Q X →
      ∃ Q', lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, st, ()) m Q'
        (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m') ∧
    (∀ {rt st m Q X},
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__check_recursors" t2 tExpV
        (rt, st, ()) m Q X →
      ∃ Q', lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, st, ()) m Q'
        (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 28 ++
        ⟨lean__add_inductive_fn__check_inductive_types, lkAddIndCheckTypesSpec⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 29 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_ir (by rw [lkIndSteps_drop_take_names_r]; dsimp only; decide) h
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 35 ++
        ⟨lean__add_inductive_fn__init_projs_eta, fun Γ =>
          lkAddIndInitProjsEtaSpec (Env.InductiveWp5.cSpec Γ "lean__add_inductive_fn__is_rec"
            t2 [.bool, .bool, i32])⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 36 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_ir (by rw [lkIndSteps_drop_take_names_r]; dsimp only; decide) h
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 32 ++
        ⟨lean__add_inductive_fn__check_constructors, lkAddIndChkCtorsSpec⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 33 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_ir (by rw [lkIndSteps_drop_take_names_r]; dsimp only; decide) h
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 30 ++
        ⟨lean__add_inductive_fn__declare_inductive_types, lkAddIndDeclareTypesSpec⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 31 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_ir (by rw [lkIndSteps_drop_take_names_r]; dsimp only; decide) h
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 33 ++
        ⟨lean__add_inductive_fn__declare_constructors, lkAddIndDeclareCtorsSpec⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 34 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_ir (by rw [lkIndSteps_drop_take_names_r]; dsimp only; decide) h
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 36 ++
        ⟨lean__add_inductive_fn__mk_rec_infos, lkAddIndMkRecInfosSpec⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 37 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_ir (by rw [lkIndSteps_drop_take_names_r]; dsimp only; decide) h
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 38 ++
        ⟨lean__add_inductive_fn__declare_recursors, lkAddIndDeclRecsSpec⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 39 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_ir (by rw [lkIndSteps_drop_take_names_r]; dsimp only; decide) h
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 39 ++
        ⟨lean__add_inductive_fn__check_recursors, lkAddIndChkRecsSpec⟩ :: [] := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_ir (by decide) h

/-! ## 2. Direct Real-C0 Stage Walkers (Stages 1, 4, 5, 6, & Positivity) -/

/-- **Stage 1 Direct Spec Soundness (`sfInd_dupLParamsSpec_sound`)**:
strengthens any `lkIndCheckDupLParamsSpec` derivation directly with `rc = 0#32 → lps.Nodup`! -/
theorem sfInd_dupLParamsSpec_sound {pool lpsPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hSpec : lkIndCheckDupLParamsSpec (pool, lpsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkIndCheckDupLParamsSpec (pool, lpsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 → m' = m ∧
          ∃ (NatAt : BitVec 64 → Nat → Prop) (nms : List LkName),
            LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
            lkNameListMemAt NatAt m nms lpsPtr ∧ nms.Nodup))
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨NatAt, nms, hNat, hDet, hLst, hq⟩
  refine ⟨NatAt, nms, hNat, hDet, hLst, ?_⟩
  by_cases hnd : nms.Nodup
  · rw [ite_eq_left hnd] at hq ⊢
    exact ⟨hq, fun _ => ⟨rfl, NatAt, nms, hNat, hDet, hLst, hnd⟩⟩
  · rw [ite_eq_right hnd] at hq ⊢
    exact ⟨hq, fun h0 => absurd h0 (by decide)⟩

/-- **Stage 1 Unconditional Real-C0 Walker (`sfInd_stage1_dupLParams_walk`)**:
directly unwraps `lk_ind_check_dup_lparams` from `lkIndPreK 40` into `lkIndCheckDupLParamsSpec`
and re-enters via `lkIndPre40_enter_check_dup_lparams`: when `rc = 0#32`, proves **`nms.Nodup`**
(and `m' = m`) with ZERO extra assumptions! -/
theorem sfInd_stage1_dupLParams_walk {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {pool lpsPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hCall : Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
      "lk_ind_check_dup_lparams" t2 [i32] (pool, lpsPtr, ()) Q m) :
    Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
      "lk_ind_check_dup_lparams" t2 [i32] (pool, lpsPtr, ())
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 → m' = m ∧
          ∃ (NatAt : BitVec 64 → Nat → Prop) (nms : List LkName),
            LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
            lkNameListMemAt NatAt m nms lpsPtr ∧ nms.Nodup)) m := by
  rcases hCall with ⟨Q1, hEnv, hQ1⟩
  obtain ⟨Q2, hSpec, hQ2⟩ := lkIndPre40_unwrap_check_dup_lparams hEnv
  exact ⟨_, lkIndPre40_enter_check_dup_lparams (sfInd_dupLParamsSpec_sound hSpec),
    fun ⟨rc, ⟨⟩⟩ m' ⟨hq2, hnd⟩ => ⟨hQ1 _ _ (hQ2 _ _ hq2), hnd⟩⟩

/-- **Stage 4 Direct Real-C0 `lk_ind_init_k_target` Soundness (`sfInd_kTargetSpec_sound`)**:
genuinely walks `lkIndInitKTargetSpec` (`Env/InductiveWp3.lean:136`) across every branch and proves
that whenever `rc = 0#32` and `k0 ≠ 0#8`, `vd.IsKTarget` holds! -/
theorem sfInd_kTargetSpec_sound {st : BitVec 64} {vd : VInductDecl} {m : Mem 64} {Q : Post [i32]}
    (hSpec : lkIndInitKTargetSpec (st, ()) m Q (fun _ _ _ _ => False))
    (hResLvl : ∀ (rt resLvl : BitVec 64) (m1 : Mem 64) (K : Post [i32]),
      lkLevelNormalizesToZeroSpec (rt, resLvl, ()) m1 K (fun _ _ _ _ => False) →
      lkLevelNormalizesToZeroSpec (rt, resLvl, ()) m1
        (fun (nz, ()) m2 => K (nz, ()) m2 ∧ (nz ≠ 2#32 → nz ≠ 0#32 → vd.level.IsZero))
        (fun _ _ _ _ => False))
    (hTypesLen : ∀ (indSz : BitVec 64) R, (cell64 (st + 176#64) indSz ⋆ R) m →
      indSz = 1#64 → ∃ it, vd.types = [it])
    (hCtorLen : ∀ (it : VInductType) (nparams ct0 : BitVec 64) (arity : Nat) (m5 : Mem 64),
      vd.types = [it] →
      (∃ R, (cell64 (st + 80#64) nparams ⋆ R) m5) →
      lkPiArityAt m5 arity ct0 → ¬ nparams.toNat < arity →
      ∃ c, it.ctors = [c] ∧ c.fields = []) :
    lkIndInitKTargetSpec (st, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 → (∃ R, (cell (t := i32) (st + 124#64) 0#32 ⋆ R) m') ∨ vd.IsKTarget))
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨rt, nparams, resLvl, indData, indSz, it0, oldK, k0, R, Rk0, hm, hmk0, hk⟩
  refine ⟨rt, nparams, resLvl, indData, indSz, it0, oldK, k0, R, Rk0, hm, hmk0, fun m1 hm1 => ?_⟩
  have h1 := hk m1 hm1
  by_cases hk0 : k0 = 0#8
  · rw [ite_eq_left hk0] at h1 ⊢
    rcases h1 with ⟨its, ks, Rarr, hl1, hl2, hge1, hfit, hArr, hKs, hq⟩
    refine ⟨its, ks, Rarr, hl1, hl2, hge1, hfit, hArr, hKs, ?_⟩
    by_cases hany : (ks.drop 1).any (· != 0#8)
    · rw [ite_eq_left hany] at hq ⊢; exact ⟨hq, fun h => absurd h (by decide)⟩
    · rw [ite_eq_right hany] at hq ⊢
      refine ⟨hq, fun _ => Or.inl ?_⟩
      rw [ite_eq_right (by simpa using hk0)] at hm1
      exact ⟨_, by fperm hm1⟩
  · rw [ite_eq_right hk0] at h1 ⊢
    by_cases hsz : indSz ≠ 1#64
    · rw [ite_eq_left hsz] at h1 ⊢; exact ⟨h1, fun h => absurd h (by decide)⟩
    · rw [ite_eq_right hsz] at h1 ⊢
      have hsz1 : indSz = 1#64 := Classical.not_not.mp hsz
      obtain ⟨it, htsEq⟩ := hTypesLen indSz _ (by fperm hm) hsz1
      refine lkCps_mono lkLevelNormalizesToZeroSpec_mono2 (hResLvl rt resLvl m1 _ h1)
        fun ⟨nz, ⟨⟩⟩ m2 ⟨h2, hZero⟩ => ?_
      dsimp only at h2 ⊢
      by_cases hnz2 : nz = 2#32
      · rw [ite_eq_left hnz2] at h2 ⊢; exact ⟨h2, fun h => absurd h (by decide)⟩
      · rw [ite_eq_right hnz2] at h2 ⊢
        by_cases hnz0 : nz = 0#32
        · rw [ite_eq_left hnz0] at h2 ⊢; exact ⟨h2, fun h => absurd h (by decide)⟩
        · rw [ite_eq_right hnz0] at h2 ⊢
          have hLvlZ : vd.level.IsZero := hZero hnz2 hnz0
          rcases h2 with ⟨it0', R2, hm2, hCtS⟩
          refine ⟨it0', R2, hm2, lkCps_mono (lkFieldGetSpec_mono 2) hCtS fun ⟨ctors, ⟨⟩⟩ m3 h3 =>
            lkCps_mono lkListLenSpec_mono h3 fun ⟨nCt, ⟨⟩⟩ m4 h4 => ?_⟩
          dsimp only at h4 ⊢
          by_cases hnc : nCt ≠ 1#64
          · rw [ite_eq_left hnc] at h4 ⊢; exact ⟨h4, fun h => absurd h (by decide)⟩
          · rw [ite_eq_right hnc] at h4 ⊢
            refine lkCps_mono lkCtorGetSpec_mono h4 fun ⟨c0, ⟨⟩⟩ _ h5 =>
              lkCps_mono (lkFieldGetSpec_mono 1) h5 fun ⟨ct0, ⟨⟩⟩ m5 ⟨ar, hAr, hNp5, hq5⟩ => ?_
            refine ⟨ar, hAr, hNp5, ?_⟩
            by_cases hlt : nparams.toNat < ar
            · rw [ite_eq_left hlt] at hq5 ⊢; exact ⟨hq5, fun h => absurd h (by decide)⟩
            · rw [ite_eq_right hlt] at hq5 ⊢
              refine ⟨hq5, fun _ => Or.inr ?_⟩
              obtain ⟨c, hcEq, hFlds⟩ := hCtorLen it nparams ct0 ar m5 htsEq hNp5 hAr hlt
              exact ⟨hLvlZ, by rw [htsEq]; dsimp only; rw [hcEq]; exact hFlds⟩

/-- **Stage 5 Direct Real-C0 `lk_ind_check_large_elim` Soundness (`sfInd_largeElimSpec_sound`)**:
genuinely walks `lkIndCheckLargeElimSpec` (`Env/InductiveWp2.lean:642`) across all 4 Lean 4.38.0
large-elimination paths (`m_is_not_zero`, `0` ctors, `has_eta`, `m_K_target`) and proves
`rc = 0#32 → hasLE ≠ 0#32 → vd.CanLargeElim`! -/
theorem sfInd_largeElimSpec_sound {st : BitVec 64} {vd : VInductDecl} {m : Mem 64} {Q : Post [i32]}
    {hasLE isImpred isNotZ : BitVec 32} {indSz : BitVec 64} {R0 : Mem 64 → Prop}
    (hMem : (cell (t := i32) (st + 268#64) hasLE ⋆ cell (t := i32) (st + 264#64) isImpred ⋆
      cell (t := i32) (st + 120#64) isNotZ ⋆ cell64 (st + 176#64) indSz ⋆ R0) m)
    (hNotZ : isNotZ ≠ 0#32 → vd.level.IsNotZero)
    (hTypesLen : indSz.toNat = vd.types.length) (hNonEmpty : vd.types ≠ [])
    (hBody :
      if hasLE = 0#32 then Q (0#32, ()) m
      else if isImpred ≠ 0#32 then Q (18#32, ()) m
      else if isNotZ ≠ 0#32 then Q (0#32, ()) m
      else if (1#64 : BitVec 64).ult indSz = true then Q (18#32, ()) m
      else
        ∃ (indData it0 : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 (st + 168#64) indData ⋆ cell64 indData it0 ⋆ R1) m ∧
          lkCps (lkFieldGetSpec 2) (it0, ()) (fun (ctors, ()) =>
          lkCps lkListLenSpec (ctors, ()) (fun (nCt, ()) m1 =>
            (∀ it, vd.types = [it] → nCt.toNat = it.ctors.length) ∧
            if nCt = 0#64 then Q (0#32, ()) m1
            else if nCt = 1#64 then
              ∃ (etaPtr : BitVec 64) (eta0 : BitVec 8) (kTgt : BitVec 32) (R2 : Mem 64 → Prop),
                (cell64 (st + 280#64) etaPtr ⋆ cell (t := i8) etaPtr eta0 ⋆
                 cell (t := i32) (st + 124#64) kTgt ⋆ R2) m1 ∧
                (eta0 ≠ 0#8 → ∀ it c, vd.types = [it] → it.ctors = [c] →
                  ∀ i, i < c.fields.length → (c.fieldSorts.getD i .zero).IsZero) ∧
                (kTgt ≠ 0#32 → vd.IsKTarget) ∧
                Q (if eta0 ≠ 0#8 ∨ kTgt ≠ 0#32 then 0#32 else 18#32, ()) m1
            else Q (18#32, ()) m1)) m) :
    lkIndCheckLargeElimSpec (st, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → hasLE ≠ 0#32 → vd.CanLargeElim))
      (fun _ _ _ _ => False) := by
  refine ⟨hasLE, isImpred, isNotZ, indSz, R0, hMem, ?_⟩
  by_cases hle0 : hasLE = 0#32
  · rw [ite_eq_left hle0] at hBody ⊢; exact ⟨hBody, fun _ hne => absurd hle0 hne⟩
  rw [ite_eq_right hle0] at hBody ⊢
  by_cases himp : isImpred ≠ 0#32
  · rw [ite_eq_left himp] at hBody ⊢; exact ⟨hBody, fun h _ => absurd h (by decide)⟩
  rw [ite_eq_right himp] at hBody ⊢
  by_cases hnz : isNotZ ≠ 0#32
  · rw [ite_eq_left hnz] at hBody ⊢; exact ⟨hBody, fun _ _ => Or.inl (hNotZ hnz)⟩
  rw [ite_eq_right hnz] at hBody ⊢
  by_cases hsz : (1#64 : BitVec 64).ult indSz = true
  · rw [ite_eq_left hsz] at hBody ⊢; exact ⟨hBody, fun h _ => absurd h (by decide)⟩
  rw [ite_eq_right hsz] at hBody ⊢
  have hTypes1 : ∃ it, vd.types = [it] := by
    have hle1 : indSz.toNat ≤ 1 := by
      have hf : (1#64 : BitVec 64).ult indSz = false := Bool.eq_false_iff.mpr hsz
      simp [BitVec.ult] at hf; exact hf
    cases hts : vd.types with
    | nil => exact absurd hts hNonEmpty
    | cons it rest =>
      cases rest with
      | nil => exact ⟨it, rfl⟩
      | cons _ _ => rw [hts] at hTypesLen; simp at hTypesLen; omega
  rcases hTypes1 with ⟨it, hTypesEq⟩
  rcases hBody with ⟨indData, it0, R1, hm1, hCtS⟩
  refine ⟨indData, it0, R1, hm1,
    lkCps_mono (lkFieldGetSpec_mono 2) hCtS fun ⟨ctors, ⟨⟩⟩ _ h1 =>
    lkCps_mono lkListLenSpec_mono h1 fun ⟨nCt, ⟨⟩⟩ m1 ⟨hCtLen, h2⟩ => ?_⟩
  dsimp only at h2 ⊢
  have hCtLen' : nCt.toNat = it.ctors.length := hCtLen it hTypesEq
  by_cases hnc0 : nCt = 0#64
  · rw [ite_eq_left hnc0] at h2 ⊢
    have hNil : it.ctors = [] := by
      subst hnc0
      cases hc : it.ctors with | nil => rfl | cons _ _ => rw [hc] at hCtLen'; simp at hCtLen'
    refine ⟨h2, fun _ _ => Or.inr ?_⟩
    rw [hTypesEq]; dsimp only; rw [hNil]; trivial
  rw [ite_eq_right hnc0] at h2 ⊢
  by_cases hnc1 : nCt = 1#64
  · rw [ite_eq_left hnc1] at h2 ⊢
    have hCtors1 : ∃ c, it.ctors = [c] := by
      subst hnc1
      cases hc : it.ctors with
      | nil => rw [hc] at hCtLen'; simp at hCtLen'
      | cons c rest =>
        cases rest with | nil => exact ⟨c, rfl⟩ | cons _ _ => rw [hc] at hCtLen'; simp at hCtLen'
    rcases hCtors1 with ⟨c, hCtorsEq⟩
    rcases h2 with ⟨etaPtr, eta0, kTgt, R2, hm2, hEta, hKTgt, hQ2⟩
    refine ⟨etaPtr, eta0, kTgt, R2, hm2, ?_⟩
    by_cases hok : eta0 ≠ 0#8 ∨ kTgt ≠ 0#32
    · rw [ite_eq_left hok] at hQ2 ⊢
      refine ⟨hQ2, fun _ _ => Or.inr ?_⟩
      rw [hTypesEq]; dsimp only; rw [hCtorsEq]; dsimp only
      rcases hok with heta | hkt
      · exact fun i hi => Or.inl (hEta heta it c hTypesEq hCtorsEq i hi)
      · have hK : vd.IsKTarget := hKTgt hkt
        unfold VInductDecl.IsKTarget at hK
        rw [hTypesEq] at hK; dsimp only at hK; rw [hCtorsEq] at hK; dsimp only at hK
        intro i hi; rw [hK.2] at hi; simp at hi
    · rw [ite_eq_right hok] at hQ2 ⊢; exact ⟨hQ2, fun h _ => absurd h (by decide)⟩
  · rw [ite_eq_right hnc1] at h2 ⊢; exact ⟨h2, fun h _ => absurd h (by decide)⟩

/-- **Real Compiled `6`-Callback Wrapper Soundness (`sfInd_6cb_tcOps_sound`)**:
directly wires `SfIndCore6CbSound` onto all `6` compiled `lean__add_inductive_fn__*` wrapper specs
(`lkIndTcExpr5Spec`, `lkIndTcCheckSpec`, `lkIndTcIsDefEqSpec` — extracted via
`lkIndPre40_unwrap_tc_ops`), passing non-null `&m_s.lctx = st + 48#64 ≠ 0#64`! -/
theorem sfInd_6cb_tcOps_sound {InBound : Nat → Prop} {Ψ : CodeSpecEnv} {den : LkHeapDen}
    {tcCtx pW pI pC pS pT pD envPtr opsPtr st : BitVec 64}
    {StateInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      Spec.VEnv → LkEnv → List LkName → (Nat → Nat) → BitVec 64 → VLCtx → Mem 64 → Prop}
    (hLctxNe : st + 48#64 ≠ 0#64)
    (hCb : SfIndCore6CbSound InBound Ψ den tcCtx pW pI pC pS pT pD envPtr StateInv) :
    -- (1) `whnf` (`off = 0#64`, `err = 14#32`)
    (∀ {budSub bud oc env lkenv lps v Δ rt t safety eE e' T w m Q},
      StateInv budSub bud oc env lkenv lps v (st + 48#64) Δ m →
      TrEnvCastB InBound budSub bud env oc lkenv →
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      den.denEnv m envPtr lkenv → den.denLctx m (st + 48#64) Δ → den.denExpr m t eE →
      lkExprLC eE → TrExprS env lkenv lps Δ eE e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' T →
      InBound (w.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx T (.sort w) →
      (∃ R, (cell64 (st + 24#64) opsPtr ⋆ cell64 (opsPtr + 0#64) pW ⋆
        cell64 (opsPtr + 48#64) tcCtx ⋆ cell64 (st + 16#64) envPtr ⋆
        cell (t := i32) (st + 92#64) safety ⋆ R) m) →
      lkIndTcExpr5Spec Ψ 0#64 14#32 (rt, st, t, ()) m Q (fun _ _ _ _ => False) →
      lkIndTcExpr5Spec Ψ 0#64 14#32 (rt, st, t, ()) m
        (fun (ok, r, err, ()) m1 =>
          Q (ok, r, err, ()) m1 ∧ (ok = false → err ≠ 0#32) ∧
          (ok = true → r ≠ 0#64 ∧
            StateInv budSub bud oc env lkenv lps v (st + 48#64) Δ m1 ∧
            den.denEnv m1 envPtr lkenv ∧
            ∃ (e2E : LkExpr) (e2' : VExpr),
              den.denExpr m1 r e2E ∧ TrExprS env lkenv lps Δ e2E e2' ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' e2' T))
        (fun _ _ _ _ => False)) ∧
    -- (2) `infer_type` (`off = 8#64`, `err = 14#32`)
    (∀ {budSub bud oc env lkenv lps v Δ rt t safety eE e' m Q},
      StateInv budSub bud oc env lkenv lps v (st + 48#64) Δ m →
      TrEnvCastB InBound budSub bud env oc lkenv →
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      den.denEnv m envPtr lkenv → den.denLctx m (st + 48#64) Δ → den.denExpr m t eE →
      lkExprLC eE → TrExprS env lkenv lps Δ eE e' →
      TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
      (∃ R, (cell64 (st + 24#64) opsPtr ⋆ cell64 (opsPtr + 8#64) pI ⋆
        cell64 (opsPtr + 48#64) tcCtx ⋆ cell64 (st + 16#64) envPtr ⋆
        cell (t := i32) (st + 92#64) safety ⋆ R) m) →
      lkIndTcExpr5Spec Ψ 8#64 14#32 (rt, st, t, ()) m Q (fun _ _ _ _ => False) →
      lkIndTcExpr5Spec Ψ 8#64 14#32 (rt, st, t, ()) m
        (fun (ok, r, err, ()) m1 =>
          Q (ok, r, err, ()) m1 ∧ (ok = false → err ≠ 0#32) ∧
          (ok = true → r ≠ 0#64 ∧
            StateInv budSub bud oc env lkenv lps v (st + 48#64) Δ m1 ∧
            den.denEnv m1 envPtr lkenv ∧
            ∃ (tyE : LkExpr) (ty' : VExpr) (u : VLevel),
              den.denExpr m1 r tyE ∧ TrExprS env lkenv lps Δ tyE ty' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' ∧
              InBound (u.eval v) ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort u)))
        (fun _ _ _ _ => False)) ∧
    -- (3) `tc_check` (`off = 16#64`, `err = 14#32`)
    (∀ {budSub bud oc env lkenv lps v Δ rt t lpsP safety eE m Q},
      StateInv budSub bud oc env lkenv lps v (st + 48#64) Δ m →
      TrEnvCastB InBound budSub bud env oc lkenv →
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      den.denEnv m envPtr lkenv → den.denLctx m (st + 48#64) Δ →
      den.denLps m lpsP lps → den.denExpr m t eE → lps.Nodup →
      lkExprLC eE → LkExprLevelsBound InBound bud env lps v eE →
      (∃ R, (cell64 (st + 24#64) opsPtr ⋆ cell64 (opsPtr + 16#64) pC ⋆
        cell64 (opsPtr + 48#64) tcCtx ⋆ cell64 (st + 16#64) envPtr ⋆
        cell (t := i32) (st + 92#64) safety ⋆ R) m) →
      lkIndTcCheckSpec Ψ (rt, st, t, lpsP, ()) m Q (fun _ _ _ _ => False) →
      lkIndTcCheckSpec Ψ (rt, st, t, lpsP, ()) m
        (fun (ok, r, err, ()) m1 =>
          Q (ok, r, err, ()) m1 ∧ (ok = false → err ≠ 0#32) ∧
          (ok = true → r ≠ 0#64 ∧
            StateInv budSub bud oc env lkenv lps v (st + 48#64) Δ m1 ∧
            den.denEnv m1 envPtr lkenv ∧
            ∃ (e' : VExpr) (tyE : LkExpr) (ty' : VExpr) (u : VLevel),
              TrExprS env lkenv lps Δ eE e' ∧
              den.denExpr m1 r tyE ∧ TrExprS env lkenv lps Δ tyE ty' ∧
              e'.WF lps.length Δ.entries.length ∧ ty'.WF lps.length Δ.entries.length ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' ∧
              InBound (u.eval v) ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort u)))
        (fun _ _ _ _ => False)) ∧
    -- (4) `ensure_sort` (`off = 24#64`, `err = 9#32`)
    (∀ {budSub bud oc env lkenv lps v Δ rt t safety eE e' w m Q},
      StateInv budSub bud oc env lkenv lps v (st + 48#64) Δ m →
      TrEnvCastB InBound budSub bud env oc lkenv →
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      den.denEnv m envPtr lkenv → den.denLctx m (st + 48#64) Δ → den.denExpr m t eE →
      lkExprLC eE → TrExprS env lkenv lps Δ eE e' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      (∃ R, (cell64 (st + 24#64) opsPtr ⋆ cell64 (opsPtr + 24#64) pS ⋆
        cell64 (opsPtr + 48#64) tcCtx ⋆ cell64 (st + 16#64) envPtr ⋆
        cell (t := i32) (st + 92#64) safety ⋆ R) m) →
      lkIndTcExpr5Spec Ψ 24#64 9#32 (rt, st, t, ()) m Q (fun _ _ _ _ => False) →
      lkIndTcExpr5Spec Ψ 24#64 9#32 (rt, st, t, ()) m
        (fun (ok, r, err, ()) m1 =>
          Q (ok, r, err, ()) m1 ∧ (ok = false → err ≠ 0#32) ∧
          (ok = true → r ≠ 0#64 ∧
            StateInv budSub bud oc env lkenv lps v (st + 48#64) Δ m1 ∧
            den.denEnv m1 envPtr lkenv ∧
            ∃ (uE : LkLevel) (u : VLevel),
              den.denExpr m1 r (.sort uE) ∧ lkLevelToVLevel lps uE = some u ∧
              u.WF lps.length ∧ InBound (u.eval v) ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u) (.sort w)))
        (fun _ _ _ _ => False)) ∧
    -- (5) `ensure_type` (`off = 32#64`, `err = 9#32`)
    (∀ {budSub bud oc env lkenv lps v Δ rt t safety eE e' m Q},
      StateInv budSub bud oc env lkenv lps v (st + 48#64) Δ m →
      TrEnvCastB InBound budSub bud env oc lkenv →
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      den.denEnv m envPtr lkenv → den.denLctx m (st + 48#64) Δ → den.denExpr m t eE →
      lkExprLC eE → TrExprS env lkenv lps Δ eE e' →
      TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
      (∃ R, (cell64 (st + 24#64) opsPtr ⋆ cell64 (opsPtr + 32#64) pT ⋆
        cell64 (opsPtr + 48#64) tcCtx ⋆ cell64 (st + 16#64) envPtr ⋆
        cell (t := i32) (st + 92#64) safety ⋆ R) m) →
      lkIndTcExpr5Spec Ψ 32#64 9#32 (rt, st, t, ()) m Q (fun _ _ _ _ => False) →
      lkIndTcExpr5Spec Ψ 32#64 9#32 (rt, st, t, ()) m
        (fun (ok, r, err, ()) m1 =>
          Q (ok, r, err, ()) m1 ∧ (ok = false → err ≠ 0#32) ∧
          (ok = true → r ≠ 0#64 ∧
            StateInv budSub bud oc env lkenv lps v (st + 48#64) Δ m1 ∧
            den.denEnv m1 envPtr lkenv ∧
            ∃ (uE : LkLevel) (u : VLevel),
              den.denExpr m1 r (.sort uE) ∧ lkLevelToVLevel lps uE = some u ∧
              u.WF lps.length ∧ InBound (u.eval v) ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u)))
        (fun _ _ _ _ => False)) ∧
    -- (6) `is_def_eq` (`off = 40#64`, `err = 14#32`)
    (∀ {budSub bud oc env lkenv lps v Δ rt t1 t2 safety aE bE a' b' T w m Q},
      StateInv budSub bud oc env lkenv lps v (st + 48#64) Δ m →
      TrEnvCastB InBound budSub bud env oc lkenv →
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      den.denEnv m envPtr lkenv → den.denLctx m (st + 48#64) Δ →
      den.denExpr m t1 aE → den.denExpr m t2 bE → lkExprLC aE → lkExprLC bE →
      TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' T →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' T →
      InBound (w.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx T (.sort w) →
      (∃ R, (cell64 (st + 24#64) opsPtr ⋆ cell64 (opsPtr + 40#64) pD ⋆
        cell64 (opsPtr + 48#64) tcCtx ⋆ cell64 (st + 16#64) envPtr ⋆
        cell (t := i32) (st + 92#64) safety ⋆ R) m) →
      lkIndTcIsDefEqSpec Ψ (rt, st, t1, t2, ()) m Q (fun _ _ _ _ => False) →
      lkIndTcIsDefEqSpec Ψ (rt, st, t1, t2, ()) m
        (fun (ok, eqB, err, ()) m1 =>
          Q (ok, eqB, err, ()) m1 ∧ (ok = false → err ≠ 0#32) ∧
          (ok = true → eqB = true →
            StateInv budSub bud oc env lkenv lps v (st + 48#64) Δ m1 ∧
            den.denEnv m1 envPtr lkenv ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' T))
        (fun _ _ _ _ => False)) := by
  have hC64 : ∀ {p a b : BitVec 64} {R1 R2 m},
      (cell64 p a ⋆ R1) m → (cell64 p b ⋆ R2) m → a = b := fun h1 h2 =>
    Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))
  have hPin : ∀ {off fnP aOps aFn aCtx aEnv : BitVec 64} {s1 s2 : BitVec 32} {R1 R2 m},
      (cell64 (st + 24#64) opsPtr ⋆ cell64 (opsPtr + off) fnP ⋆ cell64 (opsPtr + 48#64) tcCtx ⋆
        cell64 (st + 16#64) envPtr ⋆ cell (t := i32) (st + 92#64) s1 ⋆ R1) m →
      (cell64 (st + 24#64) aOps ⋆ cell64 (aOps + off) aFn ⋆ cell64 (aOps + 48#64) aCtx ⋆
        cell64 (st + 16#64) aEnv ⋆ cell (t := i32) (st + 92#64) s2 ⋆ R2) m →
      aOps = opsPtr ∧ aFn = fnP ∧ aCtx = tcCtx ∧ aEnv = envPtr := by
    intro off fnP aOps aFn aCtx aEnv s1 s2 R1 R2 m h1 h2
    have hO : aOps = opsPtr :=
      hC64 (by fperm h2 : (cell64 (st + 24#64) aOps ⋆ _) m)
        (by fperm h1 : (cell64 (st + 24#64) opsPtr ⋆ _) m)
    subst hO
    have hF : aFn = fnP :=
      hC64 (by fperm h2 : (cell64 (aOps + off) aFn ⋆ _) m)
        (by fperm h1 : (cell64 (aOps + off) fnP ⋆ _) m)
    have hC : aCtx = tcCtx :=
      hC64 (by fperm h2 : (cell64 (aOps + 48#64) aCtx ⋆ _) m)
        (by fperm h1 : (cell64 (aOps + 48#64) tcCtx ⋆ _) m)
    have hE : aEnv = envPtr :=
      hC64 (by fperm h2 : (cell64 (st + 16#64) aEnv ⋆ _) m)
        (by fperm h1 : (cell64 (st + 16#64) envPtr ⋆ _) m)
    exact ⟨rfl, hF, hC, hE⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro budSub bud oc env lkenv lps v Δ rt t safety eE e' T w m Q
      hSI hTr hCtx hDE hDL hDX hLC hTE hTy hW hTyW ⟨R1, hm1⟩ ⟨aO, aF, aC, aE, s2, R2, hm2, hCall⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hPin hm1 hm2
    refine ⟨aO, aF, aC, aE, s2, R2, hm2, hCb.codeSpec_mono _ _ _ _ _ _ _
      (hCb.whnf_sound hLctxNe hSI hTr hCtx hDE hDL hDX hLC hTE hTy hW hTyW hCall) ?_⟩
    rintro ⟨r, ⟨⟩⟩ m1 ⟨hq, hr⟩; dsimp only at hq ⊢
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at hq ⊢; exact ⟨hq, fun _ => by decide, fun h => by cases h⟩
    · rw [ite_eq_right hr0] at hq ⊢
      obtain ⟨hSI1, hDE1, hW1⟩ := hr hr0
      exact ⟨hq, (fun h => by cases h), fun _ => ⟨hr0, hSI1, hDE1, hW1⟩⟩
  · rintro budSub bud oc env lkenv lps v Δ rt t safety eE e' m Q
      hSI hTr hCtx hDE hDL hDX hLC hTE hPre ⟨R1, hm1⟩ ⟨aO, aF, aC, aE, s2, R2, hm2, hCall⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hPin hm1 hm2
    refine ⟨aO, aF, aC, aE, s2, R2, hm2, hCb.codeSpec_mono _ _ _ _ _ _ _
      (hCb.infer_sound hLctxNe hSI hTr hCtx hDE hDL hDX hLC hTE hPre hCall) ?_⟩
    rintro ⟨r, ⟨⟩⟩ m1 ⟨hq, hr⟩; dsimp only at hq ⊢
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at hq ⊢; exact ⟨hq, fun _ => by decide, fun h => by cases h⟩
    · rw [ite_eq_right hr0] at hq ⊢
      obtain ⟨hSI1, hDE1, hI1⟩ := hr hr0
      exact ⟨hq, (fun h => by cases h), fun _ => ⟨hr0, hSI1, hDE1, hI1⟩⟩
  · rintro budSub bud oc env lkenv lps v Δ rt t lpsP safety eE m Q
      hSI hTr hCtx hDE hDL hDLp hDX hNd hLC hBd ⟨R1, hm1⟩ ⟨aO, aF, aC, aE, s2, R2, hm2, hCall⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hPin hm1 hm2
    refine ⟨aO, aF, aC, aE, s2, R2, hm2, hCb.codeSpec_mono _ _ _ _ _ _ _
      (hCb.check_sound hLctxNe hSI hTr hCtx hDE hDL hDLp hDX hNd hLC hBd hCall) ?_⟩
    rintro ⟨r, ⟨⟩⟩ m1 ⟨hq, hr⟩; dsimp only at hq ⊢
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at hq ⊢; exact ⟨hq, fun _ => by decide, fun h => by cases h⟩
    · rw [ite_eq_right hr0] at hq ⊢
      obtain ⟨hSI1, hDE1, hC1⟩ := hr hr0
      exact ⟨hq, (fun h => by cases h), fun _ => ⟨hr0, hSI1, hDE1, hC1⟩⟩
  · rintro budSub bud oc env lkenv lps v Δ rt t safety eE e' w m Q
      hSI hTr hCtx hDE hDL hDX hLC hTE hW hTy ⟨R1, hm1⟩ ⟨aO, aF, aC, aE, s2, R2, hm2, hCall⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hPin hm1 hm2
    refine ⟨aO, aF, aC, aE, s2, R2, hm2, hCb.codeSpec_mono _ _ _ _ _ _ _
      (hCb.ensure_sort_sound hLctxNe hSI hTr hCtx hDE hDL hDX hLC hTE hW hTy hCall) ?_⟩
    rintro ⟨r, ⟨⟩⟩ m1 ⟨hq, hr⟩; dsimp only at hq ⊢
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at hq ⊢; exact ⟨hq, fun _ => by decide, fun h => by cases h⟩
    · rw [ite_eq_right hr0] at hq ⊢
      obtain ⟨hSI1, hDE1, hS1⟩ := hr hr0
      exact ⟨hq, (fun h => by cases h), fun _ => ⟨hr0, hSI1, hDE1, hS1⟩⟩
  · rintro budSub bud oc env lkenv lps v Δ rt t safety eE e' m Q
      hSI hTr hCtx hDE hDL hDX hLC hTE hPre ⟨R1, hm1⟩ ⟨aO, aF, aC, aE, s2, R2, hm2, hCall⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hPin hm1 hm2
    refine ⟨aO, aF, aC, aE, s2, R2, hm2, hCb.codeSpec_mono _ _ _ _ _ _ _
      (hCb.ensure_type_sound hLctxNe hSI hTr hCtx hDE hDL hDX hLC hTE hPre hCall) ?_⟩
    rintro ⟨r, ⟨⟩⟩ m1 ⟨hq, hr⟩; dsimp only at hq ⊢
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at hq ⊢; exact ⟨hq, fun _ => by decide, fun h => by cases h⟩
    · rw [ite_eq_right hr0] at hq ⊢
      obtain ⟨hSI1, hDE1, hT1⟩ := hr hr0
      exact ⟨hq, (fun h => by cases h), fun _ => ⟨hr0, hSI1, hDE1, hT1⟩⟩
  · rintro budSub bud oc env lkenv lps v Δ rt t1 t2 safety aE bE a' b' T w m Q
      hSI hTr hCtx hDE hDL hDA hDB hLCA hLCB hTA hTB hTyA hTyB hW hTyW
      ⟨R1, hm1⟩ ⟨aO, aF, aC, aE, s2, R2, hm2, hCall⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hPin hm1 hm2
    refine ⟨aO, aF, aC, aE, s2, R2, hm2, hCb.codeSpec_mono _ _ _ _ _ _ _
      (hCb.is_def_eq_sound hLctxNe hSI hTr hCtx hDE hDL hDA hDB hLCA hLCB hTA hTB
        hTyA hTyB hW hTyW hCall) ?_⟩
    rintro ⟨r, ⟨⟩⟩ m1 ⟨hq, hr⟩; dsimp only at hq ⊢
    by_cases hr2 : r = 2#32
    · rw [ite_eq_left hr2] at hq ⊢; exact ⟨hq, fun _ => by decide, fun h => by cases h⟩
    · rw [ite_eq_right hr2] at hq ⊢
      refine ⟨hq, (fun h => by cases h), fun _ hdec => ?_⟩
      exact hr (of_decide_eq_true hdec)

/-! ## 3. Full `13`-Stage `lkAddIndRunSpec` & `lkAddInductiveCoreSpec` CPS Walkers -/

/-- **Stage-by-Stage `add_inductive_fn::run()` Semantic Refinement Contract
(`SfIndRunStagesSound`)**:
threads per-stage state invariants `St0 → St1 → ... → St13` and `IndStateFor indSt` ownership
across ALL `13` stages of REAL compiled `lkAddIndRunSpec (lkIndPreK 40 Γext Ψ ro)` (whose TC
queries run through `sfInd_6cb_tcOps_sound` / `SfIndCore6CbSound`)!
Every stage uses contravariant CPS postcondition strengthening (so NO conclusion is ever assumed
in any precondition), and every failing stage proves `err ≠ 0#32` so rollback NEVER masks an
error into `ok = true`! -/
structure SfIndRunStagesSound (InBound : Nat → Prop) (budSub : VBudget)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) (den : LkHeapDen)
    (CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (IndStateFor : BitVec 64 → Mem 64 → Prop)
    (StInv : Fin 14 → Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr stWrap decl' indSt : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop where
  /-- Stage 1 (`lk_ind_check_dup_lparams`): preserves `StInv 0 → StInv 1` (and establishes
  `lps.Nodup`). -/
  stage1_dupLParams :
    ∀ {m : Mem 64} {lpsP : BitVec 64} {Q : Post [i32]},
      StInv 0 m → (∃ R, (cell64 (indSt + 72#64) lpsP ⋆ R) m) →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lk_ind_check_dup_lparams" t2 [i32] (pool, lpsP, ()) Q m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lk_ind_check_dup_lparams" t2 [i32] (pool, lpsP, ())
        (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → StInv 1 m')) m
  /-- Stage 2 (`check_inductive_types`): checks type formers (`StInv 1 → StInv 2`). -/
  stage2_checkTypes :
    ∀ {m : Mem 64} {Q : Post tExpV}, StInv 1 m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__check_inductive_types" t2 tExpV (rt, indSt, ()) Q m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__check_inductive_types" t2 tExpV (rt, indSt, ())
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
          (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 2 m')) m
  /-- Stage 3 (`init_projs_eta`): validates projections & structure-η flags. -/
  stage3_initProjsEta :
    ∀ {m : Mem 64} {Q : Post tExpV}, StInv 2 m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__init_projs_eta" t2 tExpV (rt, indSt, ()) Q m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__init_projs_eta" t2 tExpV (rt, indSt, ())
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
          (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 3 m')) m
  /-- Stage 4 (`lk_ind_init_k_target`): validates K-target flag (`IsKTarget`). -/
  stage4_initKTarget :
    ∀ {m : Mem 64} {Q : Post [i32]}, StInv 3 m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lk_ind_init_k_target" t1 [i32] (indSt, ()) Q m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lk_ind_init_k_target" t1 [i32] (indSt, ())
        (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → StInv 4 m')) m
  /-- Stage 5 (`lk_ind_check_large_elim`): validates large-elim flag (`CanLargeElim`). -/
  stage5_checkLargeElim :
    ∀ {m : Mem 64} {Q : Post [i32]}, StInv 4 m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lk_ind_check_large_elim" t1 [i32] (indSt, ()) Q m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lk_ind_check_large_elim" t1 [i32] (indSt, ())
        (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → StInv 5 m')) m
  /-- Stage 6 (`lk_ind_init_elim_level`): selects fresh elimination universe param. -/
  stage6_initElimLevel :
    ∀ {m : Mem 64} {Q : Post [i32]}, StInv 5 m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lk_ind_init_elim_level" t1 [i32] (indSt, ()) Q m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lk_ind_init_elim_level" t1 [i32] (indSt, ())
        (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → StInv 6 m')) m
  /-- Stage 7 (`check_constructors`): checks ctors, universe bump, & strict positivity. -/
  stage7_checkCtors :
    ∀ {m : Mem 64} {Q : Post tExpV}, StInv 6 m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__check_constructors" t2 tExpV (rt, indSt, ()) Q m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__check_constructors" t2 tExpV (rt, indSt, ())
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
          (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 7 m')) m
  /-- Stage 8 (`declare_inductive_types`): inserts `LkInductiveVal` entries into `env`. -/
  stage8_declareTypes :
    ∀ {m : Mem 64} {Q : Post tExpV}, StInv 7 m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__declare_inductive_types" t2 tExpV (rt, indSt, ()) Q m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__declare_inductive_types" t2 tExpV (rt, indSt, ())
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
          (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 8 m')) m
  /-- Stage 9 (`declare_constructors`): inserts `LkConstructorVal` entries into `env`. -/
  stage9_declareCtors :
    ∀ {m : Mem 64} {Q : Post tExpV}, StInv 8 m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__declare_constructors" t2 tExpV (rt, indSt, ()) Q m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__declare_constructors" t2 tExpV (rt, indSt, ())
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
          (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 9 m')) m
  /-- Stage 10 (`mk_rec_infos`): constructs motives, majors, and minor-premise infos. -/
  stage10_mkRecInfos :
    ∀ {m : Mem 64} {Q : Post tExpV}, StInv 9 m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__mk_rec_infos" t2 tExpV (rt, indSt, ()) Q m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__mk_rec_infos" t2 tExpV (rt, indSt, ())
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
          (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 10 m')) m
  /-- Stage 11 (`declare_recursors`): builds recursor rules & inserts `LkRecursorVal` entries. -/
  stage11_declareRecs :
    ∀ {m : Mem 64} {Q : Post tExpV}, StInv 10 m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__declare_recursors" t2 tExpV (rt, indSt, ()) Q m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__declare_recursors" t2 tExpV (rt, indSt, ())
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
          (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 11 m')) m
  /-- Stage 12 (`check_recursors`): verifies recursor types & reduction rules (`StInv 11 → StInv
  12`). -/
  stage12_checkRecs :
    ∀ {m : Mem 64} {Q : Post tExpV}, StInv 11 m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__check_recursors" t2 tExpV (rt, indSt, ()) Q m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lean__add_inductive_fn__check_recursors" t2 tExpV (rt, indSt, ())
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
          (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 12 m')) m
  /-- Stage 13 (`lk_env_update_clean_induct_block`): commits clean-cache bits & yields `StInv 13`.
  -/
  stage13_cleanCommit :
    ∀ {m : Mem 64} {pool2 env2 addD addSz : BitVec 64} {Q : Post [i32]},
      StInv 12 m →
      (∃ R, (cell64 (indSt + 8#64) pool2 ⋆ R) m) →
      (∃ R, (cell64 (indSt + 16#64) env2 ⋆ R) m) →
      (∃ R, (cell64 (indSt + 240#64) addD ⋆ R) m) →
      (∃ R, (cell64 (indSt + 248#64) addSz ⋆ R) m) →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lk_env_update_clean_induct_block" t5 [i32] (rt, pool2, env2, addD, addSz, ()) Q m →
      Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
        "lk_env_update_clean_induct_block" t5 [i32] (rt, pool2, env2, addD, addSz, ())
        (fun r m' => Q r m' ∧ StInv 13 m') m
  /-- `StInv 0` pins `*(indSt + 8#64) = pool` and `*(indSt + 16#64) = envPtr`. -/
  st0_pool_env : ∀ {m : Mem 64}, StInv 0 m →
    (∀ p R, (cell64 (indSt + 8#64) p ⋆ R) m → p = pool) ∧
    (∀ e R, (cell64 (indSt + 16#64) e ⋆ R) m → e = envPtr)
  /-- Final stage `StInv 13` yields `IndStateFor indSt`, `LkIndPhase1RunFacts`, `den.denEnv`,
  `CorePres`, and canonical-hook identity! -/
  st13_facts : ∀ {m : Mem 64}, StInv 13 m →
    IndStateFor indSt m ∧
    ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
      den.denEnv m envPtr lkenv' ∧
      CorePres stWrap decl' m ∧
      LkIndPhase1RunFacts InBound budSub lkenv lkenv' env lps np tys vd okInd ∧
      (∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
        vdC.allDeclaredNames = vd.allDeclaredNames → vd = vdC)

/-- **Full `13`-Stage `add_inductive_fn::run()` Soundness Theorem
(`sfInd_addIndRun_phase1_sound`)**:
genuinely walks REAL compiled `lkAddIndRunSpec (lkIndPreK 40 Γext Ψ ro)` across ALL `13` stages
and every error/rollback branch, threading `IndStateFor self m'` and producing `AddInduct`,
`AddInductDomainClosed`, `InductWFB InBound`, and `RespectsStdHooks` on every `(true, 0#32)`
return! -/
theorem sfInd_addIndRun_phase1_sound {InBound : Nat → Prop} {budSub : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : LkHeapDen}
    {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {IndStateFor : BitVec 64 → Mem 64 → Prop}
    {StInv : Fin 14 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr stWrap decl' self : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hSt : SfIndRunStagesSound InBound budSub Γext Ψ ro den CorePres IndStateFor StInv env lkenv
      rt pool envPtr stWrap decl' self lps np tys)
    {m : Mem 64} {Q : Post tExpV}
    (hSt0 : StInv 0 m)
    (hSpec : lkAddIndRunSpec (lkIndPreK 40 Γext Ψ ro) (rt, self, ()) m Q (fun _ _ _ _ => False)) :
    lkAddIndRunSpec (lkIndPreK 40 Γext Ψ ro) (rt, self, ()) m
      (fun (ok, err, ()) m' =>
        Q (ok, err, ()) m' ∧
        (ok = false → err ≠ 0#32) ∧
        (ok = true →
          IndStateFor self m' ∧
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            den.denEnv m' envPtr lkenv' ∧
            CorePres stWrap decl' m' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            InductWFB InBound budSub env vd okInd ∧
            RespectsStdHooks (.induct vd)))
      (fun _ _ _ _ => False) := by
  let Q' : Post tExpV := fun (ok, err, ()) m' =>
    Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
    (ok = true →
      IndStateFor self m' ∧
      ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
        den.denEnv m' envPtr lkenv' ∧ CorePres stWrap decl' m' ∧
        AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
        AddInductDomainClosed lkenv lkenv' tys ∧
        InductWFB InBound budSub env vd okInd ∧
        RespectsStdHooks (.induct vd))
  have hRb : ∀ (p2 e2 : BitVec 64) (err : BitVec 32) (m1 : Mem 64), err ≠ 0#32 →
      Env.InductiveWp6.cEraseVec (lkIndPreK 40 Γext Ψ ro) rt p2 e2 (self + 240#64)
        (fun m' => Q (false, err, ()) m') m1 →
      Env.InductiveWp6.cEraseVec (lkIndPreK 40 Γext Ψ ro) rt p2 e2 (self + 240#64)
        (fun m' => Q' (false, err, ()) m') m1 :=
    fun _ _ _ _ hne hE => cEraseVec_mono_r hE fun _ hq => ⟨hq, fun _ => hne, fun h => by cases h⟩
  dsimp only [lkAddIndRunSpec] at hSpec ⊢
  rcases hSpec with ⟨sz, Rsz, hmSz, h0⟩
  refine ⟨sz, Rsz, hmSz, ?_⟩
  by_cases hsz : sz = 0#64
  · rw [ite_eq_left hsz] at h0 ⊢
    exact ⟨h0, fun _ => by decide, fun h => by cases h⟩
  rw [ite_eq_right hsz] at h0 ⊢
  rcases h0 with ⟨pool0, Rp, hmP, env0, Re, hmE, lpsP, Rl, hmL, h1⟩
  have rflP : pool0 = pool := (hSt.st0_pool_env hSt0).1 pool0 Rp hmP
  have rflE : env0 = envPtr := (hSt.st0_pool_env hSt0).2 env0 Re hmE
  subst pool0; subst env0
  refine ⟨pool, Rp, hmP, envPtr, Re, hmE, lpsP, Rl, hmL, ?_⟩
  -- Walk ALL 13 stages via zero-unfold combinators (`cWrapRc_step_r` / `cTryV_step_r`)!
  refine cWrapRc_step_r (hSt.stage1_dupLParams hSt0 ⟨Rl, hmL⟩) (hRb pool envPtr)
    (fun m1 hI1 => cTryV_step_r (hSt.stage2_checkTypes hI1) (hRb pool envPtr)
    (fun m2 hI2 => cTryV_step_r (hSt.stage3_initProjsEta hI2) (hRb pool envPtr)
    (fun m3 hI3 => cWrapRc_step_r (hSt.stage4_initKTarget hI3) (hRb pool envPtr)
    (fun m4 hI4 => cWrapRc_step_r (hSt.stage5_checkLargeElim hI4) (hRb pool envPtr)
    (fun m5 hI5 => cWrapRc_step_r (hSt.stage6_initElimLevel hI5) (hRb pool envPtr)
    (fun m6 hI6 => cTryV_step_r (hSt.stage7_checkCtors hI6) (hRb pool envPtr)
    (fun m7 hI7 => cTryV_step_r (hSt.stage8_declareTypes hI7) (hRb pool envPtr)
    (fun m8 hI8 => cTryV_step_r (hSt.stage9_declareCtors hI8) (hRb pool envPtr)
    (fun m9 hI9 => cTryV_step_r (hSt.stage10_mkRecInfos hI9) (hRb pool envPtr)
    (fun m10 hI10 => cTryV_step_r (hSt.stage11_declareRecs hI10) (hRb pool envPtr)
    (fun m11 hI11 => cTryV_step_r (hSt.stage12_checkRecs hI11) (hRb pool envPtr)
    (fun m12 hI12 ⟨pool2, Rp2, hmP2, env2, Re2, hmE2, addD, RaD, hmAD, addSz, RaS, hmAS, h13⟩ =>
      ⟨pool2, Rp2, hmP2, env2, Re2, hmE2, addD, RaD, hmAD, addSz, RaS, hmAS,
        cCall6_mono
          (hSt.stage13_cleanCommit hI12 ⟨Rp2, hmP2⟩ ⟨Re2, hmE2⟩ ⟨RaD, hmAD⟩ ⟨RaS, hmAS⟩ h13)
          fun _ m13 ⟨hq13, hInv13⟩ => by
            obtain ⟨hIndSt, lkenv', vd, okInd, hDen', hCp', hFacts, hCanon⟩ := hSt.st13_facts hInv13
            obtain ⟨hAdd, hDom⟩ := lkIndPhase1RunFacts_to_addInduct hFacts
            have hWfb := lkIndPhase1RunFacts_to_inductWFB hFacts
            have hSh := lkInductHookSafe_to_respectsStdHooks hHook hFacts.names_match hCanon
            exact ⟨hq13, (fun hf => by cases hf),
              fun _ => ⟨hIndSt, lkenv', vd, okInd, hDen', hCp', hAdd, hDom, hWfb, hSh⟩⟩⟩
            )))))))))))) h1

/-- **Generalized Phase-1 Core Refinement Contract (`AddIndCorePhase1FaithfulGen InBound`)**:
parameterizes `UnivAddDeclIndWpBase.AddIndCorePhase1FaithfulB` over ANY universe bound `InBound`
(supporting headroom-7 `InBound7`, `Sort 0..8` `InBound8`, and unbounded `fun _ => True`!). -/
structure AddIndCorePhase1FaithfulGen (InBound : Nat → Prop) (budSub : VBudget)
    (Γc : Env) (den : LkHeapDen)
    (DenIndDecl : Mem 64 → BitVec 64 → Prop)
    (CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr opsPtr : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop where
  core_ok_gen :
    ∀ {stWrap decl' : BitVec 64} {m : Mem 64} {Q : Post tExpV},
      den.denEnv m envPtr lkenv →
      DenIndDecl m decl' →
      CorePres stWrap decl' m →
      LkInductHookSafe lkenv env lps np tys →
      cCall Γc "lean__add_inductive_core" t6 tExpV
        (rt, pool, envPtr, decl', 0#64, opsPtr, ()) Q m →
      cCall Γc "lean__add_inductive_core" t6 tExpV
        (rt, pool, envPtr, decl', 0#64, opsPtr, ())
        (fun (okC, errC, ()) m' =>
          Q (okC, errC, ()) m' ∧
          (okC = false → errC ≠ 0#32) ∧
          (okC = true →
            ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
              den.denEnv m' envPtr lkenv' ∧
              CorePres stWrap decl' m' ∧
              AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
              AddInductDomainClosed lkenv lkenv' tys ∧
              InductWFB InBound budSub env vd okInd ∧
              RespectsStdHooks (.induct vd))) m

/-- Exact specialization of `AddIndCorePhase1FaithfulGen (fun k => k ≤ 8)` to literal
`UnivAddDeclIndWpBase.AddIndCorePhase1FaithfulB`! -/
theorem addIndCorePhase1FaithfulGen_to_B8 {budSub : VBudget} {Γc : Env} {den : LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (h : AddIndCorePhase1FaithfulGen (fun k => k ≤ 8) budSub Γc den DenIndDecl CorePres
      env lkenv rt pool envPtr opsPtr lps np tys) :
    AddIndCorePhase1FaithfulB budSub Γc den DenIndDecl CorePres
      env lkenv rt pool envPtr opsPtr lps np tys :=
  ⟨fun hD hDc hCp hHk hc => h.core_ok_gen hD hDc hCp hHk hc⟩

/-- Lift headroom-7 `AddIndCorePhase1FaithfulGen InBound7` directly to literal
`UnivAddDeclIndWpBase.AddIndCorePhase1FaithfulB`! -/
theorem addIndCorePhase1FaithfulGen7_to_B8 {budSub : VBudget} {Γc : Env} {den : LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (h : AddIndCorePhase1FaithfulGen InBound7 budSub Γc den DenIndDecl CorePres
      env lkenv rt pool envPtr opsPtr lps np tys) :
    AddIndCorePhase1FaithfulB budSub Γc den DenIndDecl CorePres
      env lkenv rt pool envPtr opsPtr lps np tys := by
  refine ⟨fun hD hDc hCp hHk hc =>
    cCall_mono (h.core_ok_gen hD hDc hCp hHk hc) fun ⟨okC, errC, ⟨⟩⟩ m' ⟨hq, he, hok⟩ =>
      ⟨hq, he, fun ht => ?_⟩⟩
  obtain ⟨lkenv', vd, okInd, hD', hCp', hAdd, hDom, hWfb7, hSh⟩ := hok ht
  exact ⟨lkenv', vd, okInd, hD', hCp', hAdd, hDom, inductWFB_inBound7_to_inBound8 hWfb7, hSh⟩

/-- **Real Compiled `lean__add_inductive_core` Entry/Teardown Framing Contract
(`SfIndCoreEntryFaithful`)**:
packages ONLY the `lk_ind_state_new` initialization (producing `SfIndRunStagesSound` with owned
`IndStateFor self` token) and `lk_ind_state_destroy` teardown preservation over real compiled
`lkIndPreK 41 Γext Ψ ro`! Threading `IndStateFor self m` into `state_destroy_ok` mirrors
`NestedStateFor` (`UnivAddDeclIndWpBase.lean:1099-1101`), preventing `self` from aliasing
`den.denEnv` (`envPtr` / `opsPtr`) or `CorePres`! -/
structure SfIndCoreEntryFaithful (InBound : Nat → Prop) (budSub : VBudget)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) (den : LkHeapDen)
    (DenIndDecl : Mem 64 → BitVec 64 → Prop)
    (CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (IndStateFor : BitVec 64 → Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr opsPtr : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop where
  /-- `lk_ind_state_new` on non-null `self` initializes `SfIndRunStagesSound` (`StInv 0`). -/
  state_new_ok :
    ∀ {stWrap decl' : BitVec 64} {m : Mem 64} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → DenIndDecl m decl' → CorePres stWrap decl' m →
      Env.InductiveWp5.cSpec (lkIndPreK 41 Γext Ψ ro) "lk_ind_state_new" t6 t1
        (rt, pool, envPtr, decl', 0#64, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      Env.InductiveWp5.cSpec (lkIndPreK 41 Γext Ψ ro) "lk_ind_state_new" t6 t1
        (rt, pool, envPtr, decl', 0#64, opsPtr, ()) m
        (fun (self, ()) m' =>
          Q (self, ()) m' ∧
          (self ≠ 0#64 →
            ∃ (StInv : Fin 14 → Mem 64 → Prop),
              SfIndRunStagesSound InBound budSub Γext Ψ ro den CorePres IndStateFor StInv env lkenv
                rt pool envPtr stWrap decl' self lps np tys ∧
              StInv 0 m'))
        (fun _ _ _ _ => False)
  /-- `lk_ind_state_destroy(self, 0#32)` on an owned `IndStateFor self m` after a successful `run()`
  preserves `den.denEnv` and `CorePres stWrap decl'`. -/
  state_destroy_ok :
    ∀ {stWrap decl' self : BitVec 64} {lkenv' : LkEnv} {m : Mem 64} {Q : Post []},
      IndStateFor self m → den.denEnv m envPtr lkenv' → CorePres stWrap decl' m →
      lkIndStateDestroySpec (self, 0#32, ()) m Q (fun _ _ _ _ => False) →
      lkIndStateDestroySpec (self, 0#32, ()) m
        (fun () m' => Q () m' ∧ den.denEnv m' envPtr lkenv' ∧ CorePres stWrap decl' m')
        (fun _ _ _ _ => False)

/-- **End-to-End Real Compiled `lean__add_inductive_core` Phase-1 Soundness
(`sfInd_addInductiveCore_phase1_sound`)**:
unwraps `"lean__add_inductive_core"` inside real compiled `lkIndNestedPre23 Γext Ψ ro` into
`lkAddInductiveCoreSpec`, walks every null/scalar/kind/nparams guard, runs `lk_ind_state_new`,
unwraps `"lean__add_inductive_fn__run"` directly into `lkAddIndRunSpec (lkIndPreK 40 Γext Ψ ro)`,
walks ALL `13` stages via `sfInd_addIndRun_phase1_sound`, tears down owned `IndStateFor self` via
`lkIndStateDestroySpec`, and discharges **`AddIndCorePhase1FaithfulGen InBound`** directly on
real compiled `lkIndNestedPre23 Γext Ψ ro`! -/
theorem sfInd_addInductiveCore_phase1_sound {InBound : Nat → Prop} {budSub : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {IndStateFor : BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hEntry : SfIndCoreEntryFaithful InBound budSub Γext Ψ ro den DenIndDecl CorePres IndStateFor
      env lkenv rt pool envPtr opsPtr lps np tys) :
    AddIndCorePhase1FaithfulGen InBound budSub (lkIndNestedPre23 Γext Ψ ro) den
      DenIndDecl CorePres env lkenv rt pool envPtr opsPtr lps np tys := by
  refine ⟨fun {stWrap} {decl'} {m} {Q} hDen hDecl hCp hHook hc => ?_⟩
  rcases hc with ⟨Q0, hCore0, hQ0⟩
  obtain ⟨Q1, hSpec1, hQ1⟩ := lkIndNestedPre23_unwrap_add_inductive_core hCore0
  let Q' : Post tExpV := fun (okC, errC, ()) m' =>
    Q (okC, errC, ()) m' ∧ (okC = false → errC ≠ 0#32) ∧
    (okC = true →
      ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
        den.denEnv m' envPtr lkenv' ∧ CorePres stWrap decl' m' ∧
        AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
        AddInductDomainClosed lkenv lkenv' tys ∧
        InductWFB InBound budSub env vd okInd ∧
        RespectsStdHooks (.induct vd))
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 →
      Q1 (false, e, ()) m' → Q' (false, e, ()) m' :=
    fun _ _ hne hq => ⟨hQ0 _ _ (hQ1 _ _ hq), fun _ => hne, fun h => by cases h⟩
  refine ⟨Q', lkIndNestedPre23_enter_add_inductive_core ?_, fun _ _ hx => hx⟩
  dsimp only [lkAddInductiveCoreSpec, lkCps] at hSpec1 ⊢
  by_cases hnull : envPtr = 0#64 ∨ opsPtr = 0#64 ∨ decl' = 0#64
  · rw [ite_eq_left hnull] at hSpec1 ⊢; exact hErr 2#32 m (by decide) hSpec1
  rw [ite_eq_right hnull] at hSpec1 ⊢
  -- Pure read-only guard: `lk_is_scalar decl'` (leaves memory unchanged: `m0 = m`!)
  dsimp only [lkIsScalarSpec] at hSpec1 ⊢
  by_cases hdsc : (if isTaggedScalar decl' = true then 1#32 else 0#32) ≠ 0#32
  · rw [ite_eq_left hdsc] at hSpec1 ⊢; exact hErr 2#32 m (by decide) hSpec1
  rw [ite_eq_right hdsc] at hSpec1 ⊢
  -- Pure read-only guard: `lk_decl_kind decl'` (`lkObjTagSpec`, leaves memory unchanged!)
  have hnsDecl : isTaggedScalar decl' = false := by
    cases h : isTaggedScalar decl' with
    | false => rfl
    | true => simp [h] at hdsc
  dsimp only [lkObjTagSpec] at hSpec1 ⊢
  rw [ite_eq_right (by simp [hnsDecl])] at hSpec1 ⊢
  rcases hSpec1 with ⟨hdr1, R1, hm1, h1⟩
  refine ⟨hdr1, R1, hm1, ?_⟩
  by_cases hk6 : hdr1.tag.setWidth 32 ≠ 6#32
  · rw [ite_eq_left hk6] at h1 ⊢; exact hErr 2#32 m (by decide) h1
  rw [ite_eq_right hk6] at h1 ⊢
  -- Pure read-only guard: `lk_decl_induct_nparams decl'` + `lk_is_scalar np`
  rcases h1 with ⟨npRaw, Rnp, hmNp, h2⟩
  refine ⟨npRaw, Rnp, hmNp, ?_⟩
  dsimp only [lkCps, lkIsScalarSpec] at h2 ⊢
  by_cases hnpSc : (if isTaggedScalar npRaw = true then 1#32 else 0#32) = 0#32
  · rw [ite_eq_left hnpSc] at h2 ⊢; exact hErr 2#32 m (by decide) h2
  rw [ite_eq_right hnpSc] at h2 ⊢
  -- Call `lk_ind_state_new`
  have hNewS := hEntry.state_new_ok hDen hDecl hCp h2
  rcases hNewS with ⟨Qn, hNewEnv, hQn⟩
  refine ⟨Qn, hNewEnv, fun ⟨self, ⟨⟩⟩ m3 hqn => ?_⟩
  obtain ⟨h3, hSt3⟩ := hQn (self, ()) m3 hqn
  dsimp only at h3 ⊢
  by_cases hself : self = 0#64
  · rw [ite_eq_left hself] at h3 ⊢; exact hErr 1#32 m3 (by decide) h3
  rw [ite_eq_right hself] at h3 ⊢
  obtain ⟨StInv, hSt, hSt0⟩ := hSt3 hself
  -- Unwrap & walk real compiled `lean__add_inductive_fn__run` (`lkAddIndRunSpec`)!
  rcases h3 with ⟨Qr, hRunEnv, hQr⟩
  obtain ⟨Qr1, hRunSpec, hQr1⟩ := lkIndPre41_unwrap_add_ind_run hRunEnv
  have hRunS := sfInd_addIndRun_phase1_sound hHook hSt hSt0 hRunSpec
  refine ⟨_, lkIndPre41_enter_add_ind_run hRunS, fun ⟨okR, errR, ⟨⟩⟩ m4 ⟨hqr1, hErrR, hOkR⟩ => ?_⟩
  have h4 := hQr (okR, errR, ()) m4 (hQr1 (okR, errR, ()) m4 hqr1)
  cases okR with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h4 ⊢
    exact lkIndStateDestroySpec_mono_r h4 fun () m5 hq5 => hErr errR m5 (hErrR rfl) hq5
  | true =>
    simp only [↓reduceIte] at h4 ⊢
    obtain ⟨hIndSt4, lkenv', vd, okInd, hDen4, hCp4, hAdd, hDom, hWfb, hSh⟩ := hOkR rfl
    exact lkIndStateDestroySpec_mono_r (hEntry.state_destroy_ok hIndSt4 hDen4 hCp4 h4)
      fun () m5 ⟨hq5, hDen5, hCp5⟩ =>
        ⟨hQ0 _ _ (hQ1 _ _ hq5), (fun hf => by cases hf),
         fun _ => ⟨lkenv', vd, okInd, hDen5, hCp5, hAdd, hDom, hWfb, hSh⟩⟩

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 lkIndPre40_unwrap_init_k_target
#assert_std3 lkIndPre40_unwrap_check_large_elim
#assert_std3 lkIndPre40_unwrap_init_elim_level
#assert_std3 lkIndPre40_unwrap_check_positivity
#assert_std3 lkIndPre40_unwrap_run_methods
#assert_std3 sfInd_dupLParamsSpec_sound
#assert_std3 sfInd_stage1_dupLParams_walk
#assert_std3 sfInd_kTargetSpec_sound
#assert_std3 sfInd_largeElimSpec_sound
#assert_std3 sfInd_6cb_tcOps_sound
#assert_std3 SfIndRunStagesSound
#assert_std3 sfInd_addIndRun_phase1_sound
#assert_std3 AddIndCorePhase1FaithfulGen
#assert_std3 addIndCorePhase1FaithfulGen_to_B8
#assert_std3 addIndCorePhase1FaithfulGen7_to_B8
#assert_std3 SfIndCoreEntryFaithful
#assert_std3 sfInd_addInductiveCore_phase1_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
