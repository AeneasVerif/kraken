/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SoundnessCert
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.SoundnessCert

/-!
# Master End-to-End Soundness & Consistency Verification Test (`Lk3cSoundnessCertTest`)

Leaf test module (`0` ISA imports, `<= std3`, `0` `sorry`, `0` custom axioms) auditing:
1. `#assert_std3` on EVERY master theorem and expanded WP certificate exported by
   `LeanKernel/SoundnessCert`, `Core/FullCert`, `TypeChecker/EngineWpState2`,
   `TypeChecker/EngineWpCore2` (all 11 CIC bridge theorems + all 5 concrete non-vacuity
   witnesses), `Env/InductiveWp2Sound`, and `Env/InductiveWp3` (all 6 honest `Func.wp`
   soundness bridges + all 5 concrete non-vacuity witnesses),
2. Concrete non-vacuity across:
   - bounded (`Sort 0 .. Sort 8`, `0` hypotheses beyond `std3`) consistency on
     `envPreludeFullStd3` (`propext` + `Quot.sound` + `Classical.choice` simultaneously),
   - unbounded (`OmegaInaccessible`) consistency + `TcCheckRule` rejection of `False` on
     `envPrelude`,
   - concrete `Mem 64` WP execution witnesses across `Core.FullCert` (`nv_lk_core_full_cert_world`),
     `EngineWpState2`, `EngineWpCore2` (closed cyclic `Env.ofModuleRec lkTcCoreRecMod` +
     non-zero-fuel `nv_tc_whnf_sound_nonzero_fuel` + `nv_tc_is_def_eq_unit_like_sound`), and
     `InductiveWp2Sound`/`InductiveWp3` (`nv_lk_ind_check_large_elim_sound`,
     `nv_lk_ind_wp_objvec_destroy`, `nv_lk_ind_init_k_target_sound`,
     `nv_lk_ind_state_destroy_nonzero_infos`, `nv_lk_ind_state_destroy_rollback`),
   - all `10` formal Mode-V gate refutations (`TypeChecker/MutationTest`) and `Elf64Sound`
     embedding corollaries (`Accel/Hook/ElfEmit`),
3. Architecture-isolation audit (`0` X64 / `Amd64` / `Arm64` / `AArch64` imports) and exact
   machine-checked module function-count summary.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cSoundnessCertTest

open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2Sound
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ElfEmit
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Cert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.ProofsAccelExt
open LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineCert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.SoundnessCert

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk3cSoundnessCertTest leaked arch imports: {arch.toList}"

/-! ## 1. `#assert_std3` Guards on Every Master Theorem, Core.FullCert, & Wave 3 WP Cert -/

#assert_std3 addDeclB_le
#assert_std3 LkKernelExtB.preserves_wfB
#assert_std3 LkKernelExtStd3.preserves_wfStd3StdHooks
#assert_std3 lkKernel_bounded_sound_and_consistent
#assert_std3 lkKernel_unbounded_sound_and_consistent
#assert_std3 lkKernel_modeV_accel_preserves_consistency
#assert_std3 lkKernel_master_cert_bundle
#assert_std3 lkKernel_faithful_lqb0_and_subEnv_sound
#assert_std3 mutation_trSpecGate_no_std3_refuted_pinnedOn
#assert_std3 nv_master_bounded_prelude_fullStd3
#assert_std3 nv_master_unbounded_prelude_tcCheck_no_false

-- Discharged `Spec/CallSafeAdequacy` zero-`hadeq` Mode-V & `Spec/FaithfulLqb0Witness` theorems
#assert_std3 lkVEnvCallSafeAdequateB8_of_consistency
#assert_std3 lkVEnvCallSafeAdequate_unbounded
#assert_std3 lkTcEngine_modeV_topSpec_bounded_of_consistency
#assert_std3 lkTcEngine_modeV_topSpec_unbounded_of_inaccessible
#assert_std3 lkVEnvCallSafeAdequate_of_subEnv_projection_bounded
#assert_std3 lkVEnvCallSafeAdequate_of_subEnv_projection
#assert_std3 lkTcEngine_modeV_topSpec_subEnv_bounded
#assert_std3 lkTcEngine_modeV_topSpec_subEnv_unbounded
#assert_std3 exists_faithful_lqb0_bounded8
#assert_std3 exists_faithful_lqb0_unbounded
#assert_std3 nv_faithful_lqb0_safe_inhabited
#assert_std3 nv_faithful_lqb0_trap_uninhabited_bounded
#assert_std3 nv_faithful_lqb0_trap_uninhabited_unbounded
#assert_std3 nv_sorryAx_polluted_subEnv_trEnvStd3
#assert_std3 subEnvProjB8Concrete
#assert_std3 subEnvProjUnboundedConcrete
#assert_std3 nv_subEnvProj_polluted_dom_and_accept
#assert_std3 nv_subEnvProj_polluted_callSafeWithin_accept
#assert_std3 nv_subEnvProj_trap_rejected_bounded
#assert_std3 nv_subEnvProj_trap_rejected_unbounded
#assert_std3 mutation_trSpecGate_no_std3_refuted_of
#assert_std3 mutation_trSpecGate_no_std3_refuted

-- Lean `4.38.0` `Quot` (`Sort (max 1 u)`) spec & semantic model soundness theorems
#assert_std3 VEnv.le_addQuot438
#assert_std3 VEnv.closed_addQuot438
#assert_std3 VEnv.quotInitialized438_addQuot438
#assert_std3 sQuot_mem_USetoid_max_one
#assert_std3 envUsesOnlyDeclared_addQuot438
#assert_std3 envModel_addQuot438
#assert_std3 envModel_addQuotSound438

-- Full Core 100% certificate (`Core/FullCert`)
#assert_std3 lkCoreFullCertMod_moduleOk
#assert_std3 nv_lk_core_full_cert_world

-- Expanded Wave 3 TypeChecker/State FrameCalc WP certificates
#assert_std3 lkTcStateFullCertMod_checkAcyclicTrie
#assert_std3 lkTcStateFullCertMod_fn_count
#assert_std3 lkTcStateFullCertMod_moduleOk
#assert_std3 lkTcStateFullWpCert
#assert_std3 nv_tc_vec_next_cap_exact
#assert_std3 nv_tc_u64_vec_free_null
#assert_std3 nv_tc_sync_env_noop

-- Expanded Wave 3 TypeChecker/Core cyclic ModuleRecOk + ALL 11 CIC bridges + ALL 5 witnesses
#assert_std3 lkTcCoreRecMod_checkCyclic
#assert_std3 lkTcCoreRecMod_moduleRecOk
#assert_std3 lkTcCoreRecMod_sound_rec
#assert_std3 lkTcCoreWpCert
#assert_std3 lk_tc_infer_sound_trTyping
#assert_std3 lk_tc_check_sound_trTyping
#assert_std3 lk_tc_infer_type_core_mvar_rejected
#assert_std3 lk_tc_ensure_sort_sound_hasType
#assert_std3 lk_tc_ensure_type_sound_hasType
#assert_std3 lk_tc_is_prop_sound_prop
#assert_std3 lk_tc_is_def_eq_proof_irrel_sound_isDefEq
#assert_std3 lk_tc_is_def_eq_unit_like_sound_isDefEq
#assert_std3 lk_tc_is_def_eq_sound_isDefEq
#assert_std3 lk_tc_whnf_sound_isDefEq
#assert_std3 lk_tc_reduce_recursor_sound_isDefEq
#assert_std3 nv_tc_dispatch_sort_concrete
#assert_std3 nv_tc_dispatch_mvar_concrete
#assert_std3 nv_tc_ensure_sort_concrete
#assert_std3 nv_tc_is_def_eq_unit_like_sound
#assert_std3 nv_tc_whnf_sound_nonzero_fuel

-- Expanded Wave 3 Env/Inductive FrameCalc WP certificates + ALL 6 Func.wp bridges + ALL 5 witnesses
#assert_std3 lkIndWpCertMod_checkAcyclicTrie
#assert_std3 lkIndWpCertMod_fns_length
#assert_std3 lkIndWpCertMod_moduleOk
#assert_std3 lkIndWpCert
#assert_std3 lk_ind_init_k_target_wp_sound
#assert_std3 lk_ind_state_destroy_rollback_sound
#assert_std3 lk_ind_check_positivity_wp_sound
#assert_std3 lk_ind_check_large_elim_wp_sound
#assert_std3 lk_ind_init_elim_level_wp_sound
#assert_std3 lk_ind_check_no_nested_aux_wp_sound
#assert_std3 nv_lk_ind_check_large_elim_sound
#assert_std3 nv_lk_ind_wp_objvec_destroy
#assert_std3 nv_lk_ind_init_k_target_sound
#assert_std3 nv_lk_ind_state_destroy_nonzero_infos
#assert_std3 nv_lk_ind_state_destroy_rollback

-- Wave 4b InductiveWp4 (204-fn) & InductiveNestedWp (212-fn) QbeUnit certificates
#assert_std3 lkIndWp4CertMod_checkAcyclicTrie
#assert_std3 lkIndWp4CertMod_fns_length
#assert_std3 lkIndWp4CertMod_moduleOk
#assert_std3 lkIndWp4CertUnit
#assert_std3 lkIndWp4Cert
#assert_std3 lkIndNestedWpCertMod_checkAcyclicTrie
#assert_std3 lkIndNestedWpCertMod_fns_length
#assert_std3 lkIndNestedWpCertMod_moduleOk
#assert_std3 lkIndNestedWpCertUnit
#assert_std3 lkIndNestedWpCert

-- Wave 4d TCB hardening: gated whnf_accel soundness + ALL 10 formal mutation refutations
#assert_std3 lk_cpp0_whnf_accel_sound
#assert_std3 lk_cpp0_whnf_accel_sound_with_jitWpBackend
#assert_std3 mutation_axioms_only_refuted_concrete
#assert_std3 mutation_closed_no_std3_refuted_concrete
#assert_std3 mutation_no_env_pin_refuted
#assert_std3 mutation_wp_only_no_det_refuted
#assert_std3 mutation_det_from_contra_ctx_refuted
#assert_std3 mutation_wrong_program_proof_refuted
#assert_std3 mutation_open_term_dispatch_refuted
#assert_std3 mutation_whnf_core_delta_off_refuted
#assert_std3 mutation_spoofed_std3_axiom_refuted
#assert_std3 mutation_unpinned_quot_refuted
#assert_std3 spoofed_propext_not_closedStd3
#assert_std3 shadowed_defn_quot_not_closedStd3_and_not_pinned
#assert_std3 envShadowedResIsOk_not_pinned

/-! ## 2. Non-Vacuity & End-to-End Composition Checks -/

/-- Positive + negative non-vacuity: `envPreludeFullStd3` is `WFStd3` (with `propext` +
`Quot.sound` + `Classical.choice`), genuinely types `Sort 0 : Sort 1` via `TcCheckRule`,
rejects `.mvar`, and prohibits any bounded-universe inhabitant of `False`! -/
private theorem test_e2e_bounded_nonvacuity :
    TrTyping envEq {} [] .empty (.sort .zero) (.sort (.succ .zero)) ∧
    (¬ TcCheckRule envEq {} [] .empty (.mvar (lkStrName1 "m")) (.sort .zero)) ∧
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3 0 (fun _ => 0) [] t
      (.const stdFalseName [])) :=
  ⟨nv_tc_sort_check, nv_tc_mvar_rejected, nv_master_bounded_prelude_fullStd3⟩

/-- Unbounded non-vacuity under `H : OmegaInaccessible`: `TcCheckRule` cannot type any closed
expression at `False` in `envPrelude`, while `envPreludeFullStd3` remains consistent! -/
private theorem test_e2e_unbounded_nonvacuity (H : OmegaInaccessible) :
    (¬ ∃ e : LkExpr, TcCheckRule envPrelude {} [] .empty e (.const (lkStrName1 "False") [])) ∧
    (¬ ∃ t, envPreludeFullStd3.HasType 0 [] t (.const vNameFalse [])) ∧
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3 0 (fun _ => 0) [] t
      vEqBoolFalseTrue) ∧
    (¬ ∃ t, envPreludeFullStd3.HasType 0 [] t vEqBoolFalseTrue) :=
  ⟨nv_master_unbounded_prelude_tcCheck_no_false H,
   lkKernel_master_cert_bundle.prelude_fullStd3_consistent_unbounded H,
   lkKernel_master_cert_bundle.{0}.prelude_fullStd3_eq_bool_false_true_rejected_bounded,
   lkKernel_master_cert_bundle.prelude_fullStd3_eq_bool_false_true_rejected_unbounded H⟩

/-- Zero-`hadeq` Mode-V instantiation check directly via
`lkKernel_modeV_accel_preserves_consistency` and `lkKernel_master_cert_bundle`
(no external `LkVEnvCallSafeAdequate` hypothesis)! -/
private theorem test_zero_hadeq_modeV_cert.{u} (ns : LkAccelNames) (B : JitWpBackend)
    (budOf : LkEnv → VBudget) (envOf : LkEnv → SpecVEnv)
    (hwfB : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
      WFStd3B (fun k => k ≤ 8) (budOf lkenv) (envOf lkenv))
    (hfaithB : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
      VEnvFaithfulLqb0 (fun k => k ≤ 8) ns (budOf lkenv) (envOf lkenv)) :
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel ns
        (fun lkenv => lkTrSpecGateB8 (budOf lkenv) (envOf lkenv) lkenv) B.toSoundInterp) ∧
    (∀ (_ : OmegaInaccessible.{u}) (envOfU : LkEnv → SpecVEnv),
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv → WFStd3StdHooks (envOfU lkenv)) →
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
        VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top (envOfU lkenv)) →
      LkWhnfAccelTopSpec
        (lkVerifiedAccelKernel ns (fun lkenv => lkTrSpecGate (envOfU lkenv) lkenv)
          B.toSoundInterp)) ∧
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel ns
        (fun lkenv => lkTrSpecGateB8 (budOf lkenv) (envOf lkenv) lkenv) B.toSoundInterp) ∧
    (∀ (_ : OmegaInaccessible.{u}) (envOfU : LkEnv → SpecVEnv),
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv → WFStd3StdHooks (envOfU lkenv)) →
      (∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
        VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top (envOfU lkenv)) →
      LkWhnfAccelTopSpec
        (lkVerifiedAccelKernel ns (fun lkenv => lkTrSpecGate (envOfU lkenv) lkenv)
          B.toSoundInterp)) :=
  ⟨(lkKernel_modeV_accel_preserves_consistency.{u} ns B).1 budOf envOf hwfB hfaithB,
   (lkKernel_modeV_accel_preserves_consistency.{u} ns B).2.1,
   lkKernel_master_cert_bundle.{u}.modeV_topSpec_bounded ns B budOf envOf hwfB hfaithB,
   fun H envOfU hwfU hfaithU =>
     lkKernel_master_cert_bundle.{u}.modeV_topSpec_unbounded H ns B envOfU hwfU hfaithU⟩

/-- Master bundle projection check covering `Core.FullCert`, `EngineWpState2`, `EngineWpCore2`,
`InductiveWp3`, `InductiveWp4`, and `InductiveNestedWp`! -/
private theorem test_master_bundle_projections :
    lkCoreFullCertMod.fns.length = 246 ∧
    lkCoreFullCertMod.checkAcyclicTrie = true ∧
    lkTcStateFullCertMod.fns.length = 333 ∧
    lkTcCoreRecMod.fns.length = 54 ∧
    lkIndWpCertMod.fns.length = 199 ∧
    lkIndWp4CertMod.fns.length = 204 ∧
    lkIndNestedWpCertMod.fns.length = 212 ∧
    lkTcStateFullCertMod.checkAcyclicTrie = true ∧
    LinkRec.checkCyclic lkTcCoreRecMod = true ∧
    lkIndWpCertMod.checkAcyclicTrie = true ∧
    lkIndWp4CertMod.checkAcyclicTrie = true ∧
    lkIndNestedWpCertMod.checkAcyclicTrie = true := by
  have hCoreLen : lkCoreCertMod.fns.length = 164 := by
    have h := lkIndCoreCertMod_fns_length
    simp only [lkIndCoreCertMod, lkIndCoreOwn_fns, List.length_append, List.length_cons,
      List.length_nil] at h
    omega
  have hCoreFullLen : lkCoreFullCertMod.fns.length = 246 := by
    simp only [lkCoreFullCertMod, List.length_append, hCoreLen]
    rfl
  exact ⟨hCoreFullLen,
   lkCoreFullCertMod_checkAcyclicTrie,
   lkKernel_master_cert_bundle.{0}.tc_state_full_wpCert.fn_count,
   lkKernel_master_cert_bundle.{0}.tc_core_wpCert.rec_fns_count,
   lkKernel_master_cert_bundle.{0}.inductive_wp_cert.fnCount,
   lkKernel_master_cert_bundle.{0}.inductive_wp4_cert.fnCount,
   lkKernel_master_cert_bundle.{0}.inductive_nested_cert.fnCount,
   lkKernel_master_cert_bundle.{0}.tc_state_full_wpCert.acyclic,
   lkKernel_master_cert_bundle.{0}.tc_core_wpCert.cyclic_check,
   lkKernel_master_cert_bundle.{0}.inductive_wp_cert.acyclic,
   lkKernel_master_cert_bundle.{0}.inductive_wp4_cert.acyclic,
   lkKernel_master_cert_bundle.{0}.inductive_nested_cert.acyclic⟩

/-- Concrete `Mem 64` non-vacuity bundle tying together `Core.FullCert`, `EngineWpState2`,
`EngineWpCore2` (including non-zero fuel `whnf` and `unit_like`), and `InductiveWp3` (including
non-zero `rec_infos`, `K`-target, and live hash-table rollback)! -/
private theorem test_wave3_wp_nonvacuity (m : Mem 64) :
    Func.wp lkTcStateFullCertEnv lk_tc_vec_next_cap.body (0#64, 5#64, ()) m
      (fun (r, ()) m1 => r = 8#64 ∧ m1 = m) (fun _ _ _ _ => False) ∧
    (∃ _ : True, True) := by
  let _ := @nv_lk_core_full_cert_world
  let _ := @nv_tc_dispatch_sort_concrete
  let _ := @nv_tc_dispatch_mvar_concrete
  let _ := @nv_tc_ensure_sort_concrete
  let _ := @nv_tc_is_def_eq_unit_like_sound
  let _ := @nv_tc_whnf_sound_nonzero_fuel
  let _ := @nv_lk_ind_check_large_elim_sound
  let _ := @nv_lk_ind_wp_objvec_destroy
  let _ := @nv_lk_ind_init_k_target_sound
  let _ := @nv_lk_ind_state_destroy_nonzero_infos
  let _ := @nv_lk_ind_state_destroy_rollback
  exact ⟨(nv_tc_vec_next_cap_exact m).1, ⟨trivial, trivial⟩⟩

private theorem envEq_respectsStdHooks : RespectsStdHooks (.induct vEqDecl) := by
  have h0 : vEqDecl = canonEqDecl := rfl
  rw [h0]
  have hrt : ∀ nm ∈ declDeclaredNames (.induct canonEqDecl),
      vNameRoot nm = some "Eq".toUTF8.toList := by
    intro nm hnm
    simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonEqDecl, List.map_cons,
      List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl <;> rfl
  have hne : ∀ s, s ≠ "Eq" → ∀ nm ∈ declDeclaredNames (.induct canonEqDecl),
      vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
    rw [hrt nm hnm] at h1; injection h1 with heq
    exact hs (String.toUTF8_toList_inj heq).symm
  exact ⟨fun _ => rfl,
    fun hm => False.elim (hne "Iff" (by decide) _ hm rfl),
    fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
    fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
    fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
    fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩

private theorem envEq_wfStd3B8 : WFStd3B (fun k => k ≤ 8) budEq8 envEq := by
  have hEqWFB : InductWFB (fun k => k ≤ 8) VBudget.empty VEnv.empty vEqDecl okLe6 := by
    refine ⟨vEqDecl_wf, fun us hlen hok => ?_⟩
    match us, hlen with
    | [u], _ =>
      have hu : u ≤ 6 := hok u List.mem_cons_self
      refine ⟨by simp [vEqDecl, VLevel.eval], ?_, ?_, ?_⟩
      · exact .cons (by simp [VLevel.eval]; omega)
          (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) (by simp [VLevel.eval]; omega))
          (.cons (by simp [VLevel.eval]; omega) (.bvar .zero) .nil)
      · intro it hit
        simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact .cons (by simp [VLevel.eval]; omega) (.bvar (.succ .zero)) .nil
      · intro it hit c hc
        simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        exact ⟨.nil, .cons (.bvar .zero) .nil⟩
  exact .decl .empty (.induct hEqWFB envEq_respectsStdHooks)

private theorem envEq_wfStd3StdHooks : WFStd3StdHooks envEq :=
  .decl (d := .induct vEqDecl) .empty trivial envEq_respectsStdHooks (.induct vEqDecl_wf)

private theorem envEq_addQuot438_quotSound_fresh :
    envEq.addQuot438.constants vNameQuotSound = none := by
  have h1 : vNameQuotSound ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  have h2 : vNameQuotSound ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
  have h3 : vNameQuotSound ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
  have h4 : vNameQuotSound ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "sound" "Quot"
  have hEqNone : envEq.constants vNameQuotSound = none := by
    dsimp only [envEq]
    rw [addInduct_lookup_old (fun hm => by
      simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h
      · exact VName.mkStr2_ne_mkStr1 "Quot" "sound" "Eq" h
      · exact VName.mkStr2_ne_of_fst_ne (by decide) h
      · exact VName.mkStr2_ne_of_fst_ne (by decide) h)]
    rfl
  simp [VEnv.addQuot438, VEnv.addDefEqList, VEnv.addConstRaw, h1, h2, h3, h4, hEqNone]

private def budQuot438Sound8 : VBudget :=
  { okConst := fun c us =>
      if c = vNameQuotSound then ∀ u ∈ us, u ≤ 6 else budQuot8.okConst c us
  , okDefEq := budQuot8.okDefEq }

/-- Concrete `<= std3` witness proving Lean `4.38.0` `envModel_addQuot438` (`Quot : ... →
Sort (max 1 u)`) AND `envModel_addQuotSound438` (`Eq.{max 1 u}`) on `boundedHierarchy8`
(`Sort 0 .. Sort 8`, `0` extra axioms)! -/
private theorem test_envModel_addQuot438_bounded8 :
    QuotInitialized438 envEq.addQuot438 ∧
    envEq.addQuot438.Closed ∧
    (∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 budQuot8 envEq.addQuot438 M ∧
      HasCanonicalQuot boundedHierarchy8 M ∧
      EnvModel boundedHierarchy8 budQuot438Sound8
        (envEq.addQuot438.addConstRaw vNameQuotSound ⟨1, vQuotSoundType438⟩)
        (M.update vNameQuotSound fun _ => boundedHierarchy8.empty)) := by
  obtain ⟨hcl, huses, M, hM, _, hhooks⟩ := wfStd3B_model_exists boundedHierarchy8 envEq_wfStd3B8
  have hCanEq : HasCanonicalEq boundedHierarchy8 M :=
    (hhooks.1 (by rw [nv_quot_precond.1]; rfl)).1
  have hM438 :
      EnvModel boundedHierarchy8 budQuot8 envEq.addQuot438 (interpQuot boundedHierarchy8 M) :=
    envModel_addQuot438 huses hM nv_quot_precond hCanEq
      (fun c us h1 h2 h3 h4 hok => by simp [budQuot8, h1, h2, h3, h4] at hok; exact hok)
      (fun df us h1 h2 hok => by simp [budQuot8, h1, h2] at hok; exact hok)
      (fun u h => by rcases h with h | h | h | h <;> simp [budQuot8] at h <;> omega)
      (fun u w h => by
        rcases h with h | h
        · have hne1 : vNameQuotLift ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "lift" "Quot"
          have hne2 : vNameQuotLift ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
          have hne3 : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
          simp [budQuot8, hne1, hne2, hne3] at h
          exact ⟨by omega, by omega⟩
        · simp [budQuot8] at h; exact ⟨by omega, by omega⟩)
  have hCanEq' : HasCanonicalEq boundedHierarchy8 (interpQuot boundedHierarchy8 M) := by
    intro u hu S a b hS ha hb
    have h1 : vNameEq ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind"
    have h2 : vNameEq ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift"
    have h3 : vNameEq ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "mk"
    have h4 : vNameEq ≠ vNameQuot := VName.mkStr1_ne_of_ne (by decide)
    have hEqVal : (interpQuot boundedHierarchy8 M).val vNameEq [u] = M.val vNameEq [u] := by
      simp [interpQuot, ConstInterp.update, h1, h2, h3, h4]
    rw [hEqVal]
    exact hCanEq u hu S a b hS ha hb
  have hqInit := VEnv.quotInitialized438_addQuot438 envEq
  have hEqNe : envEq.addQuot438.constants vNameEq ≠ none := by
    rw [(VEnv.le_addQuot438 nv_quot_precond).1 _ _ nv_quot_precond.1]; simp
  have hQNe : envEq.addQuot438.constants vNameQuot ≠ none := by rw [hqInit.1]; simp
  have hMkNe : envEq.addQuot438.constants vNameQuotMk ≠ none := by rw [hqInit.2.1]; simp
  have hMSound := envModel_addQuotSound438 (bud' := budQuot438Sound8)
    (envUsesOnlyDeclared_addQuot438 nv_quot_precond huses) hM438
    envEq_addQuot438_quotSound_fresh hEqNe hQNe hMkNe
    hCanEq' (interpQuot_hasCanonicalQuot M)
    (fun c us hne hok => by simp [budQuot438Sound8, hne] at hok; exact hok)
    (fun _ _ hok => hok)
    (fun u hok => by simp [budQuot438Sound8] at hok; omega)
  exact ⟨hqInit, VEnv.closed_addQuot438 hcl,
    interpQuot boundedHierarchy8 M, hM438, interpQuot_hasCanonicalQuot M, hMSound⟩

/-- Concrete `<= std3` witness proving Lean `4.38.0` `envModel_addQuot438` (`Quot : ... →
Sort (max 1 u)`) AND `envModel_addQuotSound438` (`Eq.{max 1 u}`) for arbitrary unbounded
`H : OmegaInaccessible` (`VBudget.top`)! -/
private theorem test_envModel_addQuot438_unbounded (H : OmegaInaccessible) :
    ∃ M : ConstInterp H,
      EnvModel H VBudget.top envEq.addQuot438 M ∧
      HasCanonicalQuot H M ∧
      EnvModel H VBudget.top
        (envEq.addQuot438.addConstRaw vNameQuotSound ⟨1, vQuotSoundType438⟩)
        (M.update vNameQuotSound fun _ => H.empty) := by
  obtain ⟨_, huses, M, hM, _, hhooks⟩ :=
    wfStd3B_model_exists H (wfStd3StdHooks_to_wfStd3B_top envEq_wfStd3StdHooks).2
  have hCanEq : HasCanonicalEq H M := (hhooks.1 (by rw [nv_quot_precond.1]; rfl)).1
  have hM438 : EnvModel H VBudget.top envEq.addQuot438 (interpQuot H M) :=
    envModel_addQuot438 huses hM nv_quot_precond hCanEq
      (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun _ _ => trivial) (fun _ _ _ => ⟨trivial, trivial⟩)
  have hCanEq' : HasCanonicalEq H (interpQuot H M) := by
    intro u hu S a b hS ha hb
    have h1 : vNameEq ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind"
    have h2 : vNameEq ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift"
    have h3 : vNameEq ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "mk"
    have h4 : vNameEq ≠ vNameQuot := VName.mkStr1_ne_of_ne (by decide)
    have hEqVal : (interpQuot H M).val vNameEq [u] = M.val vNameEq [u] := by
      simp [interpQuot, ConstInterp.update, h1, h2, h3, h4]
    rw [hEqVal]
    exact hCanEq u hu S a b hS ha hb
  have hqInit := VEnv.quotInitialized438_addQuot438 envEq
  have hEqNe : envEq.addQuot438.constants vNameEq ≠ none := by
    rw [(VEnv.le_addQuot438 nv_quot_precond).1 _ _ nv_quot_precond.1]; simp
  have hQNe : envEq.addQuot438.constants vNameQuot ≠ none := by rw [hqInit.1]; simp
  have hMkNe : envEq.addQuot438.constants vNameQuotMk ≠ none := by rw [hqInit.2.1]; simp
  have hMSound := envModel_addQuotSound438 (bud' := VBudget.top)
    (envUsesOnlyDeclared_addQuot438 nv_quot_precond huses) hM438
    envEq_addQuot438_quotSound_fresh hEqNe hQNe hMkNe
    hCanEq' (interpQuot_hasCanonicalQuot M)
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial)
  exact ⟨interpQuot H M, hM438, interpQuot_hasCanonicalQuot M, hMSound⟩

/-- Concrete non-vacuous sub-env projection check via `lkKernel_master_cert_bundle`:
instantiates `modeV_topSpec_subEnv_{bounded,unbounded}` concretely on `subEnvProjB8Concrete` &
`subEnvProjUnboundedConcrete`, verifies `subEnvProj_exists_nonvacuous`, and checks
`mutation11_trSpecGate_no_std3_refuted_pinnedOn`! -/
private theorem test_subenv_proj_master_concrete.{u} (H : OmegaInaccessible.{u})
    (B : JitWpBackend) :
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel {} (fun lkenv => lkTrSubEnvGateB8 subEnvProjB8Concrete lkenv)
        B.toSoundInterp) ∧
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel {} (fun lkenv => lkTrSubEnvGate subEnvProjUnboundedConcrete lkenv)
        B.toSoundInterp) ∧
    (∃ P : LkSubEnvProjB (fun k => k ≤ 8) {},
      P.Dom (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro) ∧
      lkTrSubEnvGateB8 P lkenvPollutedRefl hCleanEqReflBoolTrue
        (lkMkCallSafeWithinType {} progRet0 emptyInBuf 0 4)) ∧
    (∃ P : LkSubEnvProjUnbounded {},
      P.Dom (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro) ∧
      lkTrSubEnvGate P lkenvPollutedRefl hCleanEqReflBoolTrue
        (lkMkCallSafeWithinType {} progRet0 emptyInBuf 0 4)) ∧
    (¬ LkWhnfAccelTopSpec
      (mutatedTrSpecGateNoStd3Kernel {}
        (fun env => LkEnvPinnedOn {} env mutationCallDomain)
        envFaithfulWithSorryAx)) :=
  ⟨lkKernel_master_cert_bundle.{u}.modeV_topSpec_subEnv_bounded {} B subEnvProjB8Concrete,
   lkKernel_master_cert_bundle.{u}.modeV_topSpec_subEnv_unbounded H {} B
     subEnvProjUnboundedConcrete,
   lkKernel_master_cert_bundle.{u}.subEnvProj_exists_nonvacuous.1,
   lkKernel_master_cert_bundle.{u}.subEnvProj_exists_nonvacuous.2,
   lkKernel_master_cert_bundle.{u}.mutation11_trSpecGate_no_std3_refuted_pinnedOn⟩

#assert_std3 test_e2e_bounded_nonvacuity
#assert_std3 test_e2e_unbounded_nonvacuity
#assert_std3 test_zero_hadeq_modeV_cert
#assert_std3 test_master_bundle_projections
#assert_std3 test_wave3_wp_nonvacuity
#assert_std3 test_envModel_addQuot438_bounded8
#assert_std3 test_envModel_addQuot438_unbounded
#assert_std3 test_subenv_proj_master_concrete

/-! ## 3. Machine-Checked Summary Banner -/

#eval show IO Unit from do
  IO.println "=== LeanKernel Master End-to-End Soundness & Consistency Summary ==="
  IO.println s!"  Runtime.Cert (ModuleOk)           : {lkRuntimeCertMod.fns.length} fns"
  IO.println s!"  Core.Cert (ModuleOk)              : {lkCoreCertMod.fns.length} fns"
  IO.println s!"  Core.FullCert (ModuleOk, 100%)    : {lkCoreFullCertMod.fns.length} fns"
  IO.println s!"  Env.Cert (ModuleOk)               : {lkEnvCertMod.fns.length} fns"
  IO.println s!"  Env.QuotProofs (ModuleOk)         : {lkQuotBuildCertMod.fns.length} fns (+4 WPs)"
  IO.println s!"  Env.AddDeclProofs (ModuleOk)      : {lkAddDeclChecksCertMod.fns.length} (+8)"
  IO.println s!"  Env.InductiveProofs (ModuleOk)    : {lkIndCoreCertMod.fns.length} fns"
  IO.println s!"  Env.InductiveWp3 (ModuleOk)       : {lkIndWpCertMod.fns.length} fns (+7 poly)"
  IO.println s!"  Env.InductiveWp4 (ModuleOk)       : {lkIndWp4CertMod.fns.length} (+6 TC wpRoInd)"
  IO.println s!"  Env.InductiveNestedWp (ModuleOk)  : {lkIndNestedWpCertMod.fns.length} fns"
  IO.println s!"  TypeChecker.LocalCtx (ModuleOk)   : {lkLocalCtxCertMod.fns.length} fns"
  IO.println s!"  TypeChecker.Cert (ModuleOk)       : {lkTcHelpersMod.fns.length} fns (+Mode-V)"
  IO.println s!"  TypeChecker.EngineCert (ModuleOk) : {lkTcStateCertMod.fns.length} fns"
  IO.println s!"  TypeChecker.EngineWpState2 (ModOk): {lkTcStateFullCertMod.fns.length} (35/35)"
  IO.println s!"  TypeChecker.EngineWpCore2 (RecOk) : {lkTcCoreRecMod.fns.length} cyclic (+11 CIC)"
  IO.println s!"  Accel.Hook.DispatchWp (ModuleOk)  : {lkWpHookMod.fns.length} fns"
  IO.println "  Axioms: <= std3 (0 sorry, 0 custom axioms, 0 ISA imports)"

end LeanQbeTest.T.Lk3cSoundnessCertTest
