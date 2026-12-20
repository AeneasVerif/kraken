/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Real Compiled `lk_env_add_inductive` → `AddIndFaithfulB` & Full `.inductDecl` Snap
(`SingleFile/UnivAddIndSnapWpTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-E5 `hTc-C` Part-3 master snap:

1. **Unconditional Unwrapping & Structural Guard Discharge of Compiled `lk_env_add_inductive`:**
   - `lkAddDeclIndFullEnv_unwrap_add_inductive`: unwraps `lkAddDeclIndFullEnv Γext Ψ ro
     "lk_env_add_inductive"` unconditionally into `lkEnvAddInductiveSpec
     (lkLeanEnvAddInductiveSpec Γ23)` inside `lkIndNestedAllEnv (lkFullLayer1Env Γext Ψ ro) Ψ ro`!
   - `lkAddDeclIndFullEnv_add_inductive_mono`: direct `SpecMono` on compiled
     `lk_env_add_inductive`.
   - `lkAddDeclIndFullEnv_phase1_guards_discharge`: unconditionally discharges all `4` initial
     structural guards of `lean__env_add_inductive` (`env/ops/decl ≠ 0`, `lk_is_scalar`,
     `lk_decl_kind = 6`, `lk_decl_induct_nparams` scalar) directly from `lkFullBase0Env` +
     `lkIndSteps`, landing straight at `lean__precheck_decl` → `lk_nested_state_new` →
     `lean__elim_nested_inductive_fn__run` → `lean__add_inductive_core`!
2. **`6/6` Compiled Callback Bundle (`SfInd6CbSoundOps`) + Sharp Minimal Phase-1 Bridge:**
   - `SfInd6CbSoundOps`: bundles all `6` compiled `lk_sf_ind_*` callback contracts matching
     `SfIndOpsRoMatch ro pW pI pC pS pT pD`, directly inhabited by `UnivAddIndSnapWpOps`'s
     `sfIndSnap_ind_{whnf,infer,check,ensure_sort,ensure_type,is_def_eq}_of_compiled`.
   - `SfIndPhase1CompiledBridge`: sharp minimal Phase-1 inductive bridge (`0` `→ False` smuggling)
     discharging **`AddIndFaithfulB`** (`addIndFaithfulB_of_compiled_env_add_inductive`) and
     **`IndNestedSpecRefinesB`** (`indNestedSpecRefinesB_of_compiled`)!
3. **Master `.inductDecl` Half Snap & Freeing-Safe Provider / Loop Step:**
   - **`sfAddIndSnap_induct_half_of_compiled`**: simultaneously discharges
     **`LkIndHeapExtFaithful`** (populated-cache freeing-safe, ZERO `SfTcStateFrameOk`!),
     **`AddIndFaithfulB`** (over framed `sfOpsLkHeapDenFramedH` + `SfIndScratchFrameH`), AND
     compiled **`lk_env_add_decl.body`** `DeclAddOutcomeCastB`!
   - **`SfAddDeclStepProviderCastBExt`** + **`sfAddDeclStepProviderCastBExt_of_induct_ext`**:
     freeing-safe step-provider interface over `LkLiveHeapExtCore rt H`, instantiated for
     `.inductDecl` (`1/7`) directly from populated-cache freeing-safe
     `addDeclPayloadCastB_of_induct_phase1_ext` + `addIndFaithfulB_of_compiled_env_add_inductive`
     (combinable with `SF-3a` for the `6` non-inductive decl kinds).
   - **`lkSfCheckDeclHooksSpec_castB_sound_bounded_ext`** + **`SfLoopStepSoundCastBStepExt`** +
     **`sfLoopStepSoundCastBStepExt_of_checkDeclHooks_ext`**: freeing-safe single-decl loop step
     over `SfLiveEnvCore (lkConcreteHeapDenExt rt)` with ZERO `SfTcStateFrameOk`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Quot
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2 (cSpec cCall cCall0 cCall1 envFold)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4 (lkLeanEnvAddInductiveSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDest
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpOps
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndSnapWpTop leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)
local notation "tExpV" => ([Ty.bool, i32] : List Ty)

/-! ## 1. Unwrapping Compiled `lk_env_add_inductive` & Unconditional Structural Guards -/

private theorem ofTable_notin_t {tbl : List SpecEntry} {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (hni : f ∉ tbl.map (·.name)) (h : Env.ofTable tbl f as bs xs m Q X) : False := by
  induction tbl with
  | nil => exact h
  | cons e es ih =>
    rcases h with ⟨⟨h1, _, _⟩, _⟩ | ⟨_, h2⟩
    · exact hni (by simp [h1])
    · exact ih (fun hm => hni (List.mem_cons_of_mem _ hm)) h2

private theorem not_mem_of_sigs_any_false {tbl : List SpecEntry} {fns : List Fn} {nm : Sym}
    (hsigs : tbl.map SpecEntry.sig = fns.map Fn.sig)
    (hany : (fns.any fun f => f.name == nm) = false) :
    nm ∉ tbl.map (·.name) := by
  have hmap : tbl.map (·.name) = fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) hsigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  rw [hmap]; intro hmem
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
  have ht : (fns.any fun g => g.name == f.name) = true := List.any_eq_true.mpr ⟨f, hf, by simp⟩
  rw [ht] at hany; cases hany

private theorem ofTable_elim_of_nodup {e : SpecEntry} {xs : Tup Val e.as} {m : Mem 64}
    {Q : Post e.rs} {X : XPost} :
    ∀ {tbl : List SpecEntry},
      (tbl.map (·.name)).Nodup → e ∈ tbl →
      Env.ofTable tbl e.name e.as e.rs xs m Q X → e.eff xs m Q X
  | [], _, hmem, _ => by cases hmem
  | a :: as, hnd, hmem, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rcases h with ⟨_, hc⟩ | ⟨hne, _⟩
      · exact hc
      · exact False.elim (hne ⟨rfl, rfl, rfl⟩)
    · rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h2⟩
      · exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem hmem'))
      · exact ofTable_elim_of_nodup hnd.2 hmem' h2

private theorem nodup_of_mod_sigs {M : LeanQbe.T.Module} {tbl : List SpecEntry}
    (hac : M.checkAcyclicTrie = true) (hsigs : tbl.map SpecEntry.sig = M.fns.map Fn.sig) :
    (tbl.map (·.name)).Nodup :=
  nodup_of_checkAcyclicTrie hac
    (by have h := congrArg (List.map Prod.fst) hsigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem lkFullBase0_notin_all6 {Γext : Env} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h1 : (lkCoreFullCertMod.fns.any fun f => f.name == nm) = false)
    (h2 : (lkStd3CleanFlagsCertMod.fns.any fun f => f.name == nm) = false)
    (h3 : (lkLocalCtxValidateCertMod.fns.any fun f => f.name == nm) = false)
    (h4 : (lkQuotBuildCertMod.fns.any fun f => f.name == nm) = false)
    (h5 : (lkAddDeclChecksCertMod.fns.any fun f => f.name == nm) = false)
    (h6 : (lkIndWp4CertMod.fns.any fun f => f.name == nm) = false)
    (hIn : nm ∈ lkAddDeclIndFullFns.map Fn.name)
    (hb : lkFullBase0Env Γext nm as bs xs m Q X) : False := by
  rcases hb with hC | hF | hL | hQ | hA | hW | ⟨hni, _⟩
  · exact ofTable_notin_t (not_mem_of_sigs_any_false lkCoreFullCertSpecs_sigs h1) hC
  · exact ofTable_notin_t (not_mem_of_sigs_any_false lkStd3CleanFlagsCertSpecs_sigs h2) hF
  · exact ofTable_notin_t (not_mem_of_sigs_any_false lkLocalCtxValidateCertSpecs_sigs h3) hL
  · exact ofTable_notin_t (not_mem_of_sigs_any_false lkQuotBuildCertSpecs_sigs h4) hQ
  · exact ofTable_notin_t (not_mem_of_sigs_any_false lkAddDeclChecksCertSpecs_sigs h5) hA
  · exact ofTable_notin_t (not_mem_of_sigs_any_false lkIndWp4CertSpecs_sigs h6) hW
  · exact hni hIn

private theorem lkFullLayer1_not_add_inductive {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {xs : Tup Val t5} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkFullLayer1Env Γext Ψ ro "lk_env_add_inductive" t5 [i32] xs m Q X) : False := by
  have hIn : "lk_env_add_inductive" ∈ lkAddDeclIndFullFns.map Fn.name :=
    List.mem_map_of_mem (lkIndNested_fns_sub_lkAddDeclIndFullMod lk_env_add_inductive
      (by simp [lkIndNested_fns, lkIndNestedEntrySrc_fns]))
  have hBaseFalse : ∀ Q0 X0,
      lkFullBase0Env Γext "lk_env_add_inductive" t5 [i32] xs m Q0 X0 → False := fun _ _ hb =>
    lkFullBase0_notin_all6 (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
      (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) hIn hb
  rcases h with hb | hI
  · exact hBaseFalse Q X hb
  · dsimp only [lkIndFullEnv] at hI
    have hniI : "lk_env_add_inductive" ∉ (lkIndSteps (Ψ ro)).map (·.fn.name) := by
      have hEq : (lkIndSteps (Ψ ro)).map (·.fn.name) = lkIndOwnNames := by
        change (lkIndSteps (Ψ ro)).map (Fn.name ∘ InductiveWp5.EnvStep.fn) = _
        rw [← List.map_map]; rfl
      rw [hEq]; decide
    rw [InductiveWp5.envFold_notin _ _ "lk_env_add_inductive" t5 [i32] hniI] at hI
    dsimp only [lkIndBaseEnv] at hI
    rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hI
    rcases hI with ⟨Q1, hb, _⟩; exact hBaseFalse Q1 _ hb

private theorem mem_coreCert_isScalar :
    ⟨"lk_is_scalar", ty1, [i32], lkIsScalarSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl))))

private theorem mem_envCert_isScalar :
    ⟨"lk_is_scalar", ty1, [i32], lkIsScalarSpec, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 2) rfl)))))

private theorem mem_envCert_declKind :
    ⟨"lk_decl_kind", ty1, [i32], lkObjTagSpec, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 110) rfl))))

private theorem mem_envCert_nparams :
    ⟨"lk_decl_induct_nparams", ty1, ty1, lkFieldGetSpec 1, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 113) rfl))))

private theorem lkNestedSteps23_unwrap_isScalar {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {o : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
      ((lkIndNestedAllSteps (Ψ ro)).take 23) "lk_is_scalar" ty1 [i32] (o, ()) m Q
      (fun _ _ _ _ => False)) :
    Q (if isTaggedScalar o then 1#32 else 0#32, ()) m := by
  have hni23 : "lk_is_scalar" ∉ ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [InductiveNestedWp2.envFold_notin _ _ "lk_is_scalar" ty1 [i32] hni23] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  have hB0 : ∃ Q2 : Post [i32],
      lkFullBase0Env Γext "lk_is_scalar" ty1 [i32] (o, ()) m Q2 (fun _ _ _ _ => False) ∧
      ∀ r m', Q2 r m' → Q1 r m' := by
    rcases hL1 with hb | hI
    · exact ⟨Q1, hb, fun _ _ hx => hx⟩
    · dsimp only [lkIndFullEnv] at hI
      have hniI : "lk_is_scalar" ∉ (lkIndSteps (Ψ ro)).map (·.fn.name) := by
        have hEq : (lkIndSteps (Ψ ro)).map (·.fn.name) = lkIndOwnNames := by
          change (lkIndSteps (Ψ ro)).map (Fn.name ∘ InductiveWp5.EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq]; decide
      rw [InductiveWp5.envFold_notin _ _ "lk_is_scalar" ty1 [i32] hniI] at hI
      dsimp only [lkIndBaseEnv] at hI
      rw [ite_eq_right (by decide)] at hI
      have hInW4 : "lk_is_scalar" ∈ lkIndWp4CertMod.fns.map Fn.name := by
        have h : (lkIndWp4CertMod.fns.any fun f => f.name == "lk_is_scalar") = true := by
          t_kernel_rfl
        obtain ⟨f, hf, hfn⟩ := List.any_eq_true.mp h
        exact List.mem_map.mpr ⟨f, hf, beq_iff_eq.mp hfn⟩
      rw [ite_eq_left hInW4] at hI
      rcases hI with ⟨Q2, X2, hW4, hQ2, hX2⟩
      have hX2f : X2 = fun _ _ _ _ => False := by
        funext s a r m'; exact propext ⟨hX2 s a r m', False.elim⟩
      subst hX2f
      exact ⟨Q2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hW4))))), hQ2⟩
  obtain ⟨Q2, hb, hQ2⟩ := hB0
  have hRes : Q2 (if isTaggedScalar o then 1#32 else 0#32, ()) m := by
    rcases hb with hC | hF | hL | hQ | hA | hW | ⟨hni, _⟩
    · exact ofTable_elim_of_nodup
        (nodup_of_mod_sigs lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs)
        (by dsimp only [lkCoreFullCertSpecs]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ mem_coreCert_isScalar)))) hC
    · dsimp only [lkStd3CleanFlagsCertEnv] at hF
      exact ofTable_elim_of_nodup (e := ⟨"lk_is_scalar", ty1, [i32], lkIsScalarSpec, false⟩)
        (nodup_of_mod_sigs lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
        (by dsimp only [lkStd3CleanFlagsCertSpecs]
            exact List.mem_append_left _ mem_envCert_isScalar)
        hF
    · exact ofTable_elim_of_nodup
        (nodup_of_mod_sigs lkLocalCtxValidateCertMod_checkAcyclicTrie
          lkLocalCtxValidateCertSpecs_sigs)
        (by dsimp only [lkLocalCtxValidateCertSpecs, lkLocalCtxCertSpecs]
            exact List.mem_append_left _ (List.mem_append_left _ mem_coreCert_isScalar)) hL
    · exact ofTable_elim_of_nodup
        (nodup_of_mod_sigs lkQuotBuildCertMod_checkAcyclicTrie lkQuotBuildCertSpecs_sigs)
        (by dsimp only [lkQuotBuildCertSpecs]
            exact List.mem_append_left _ (List.mem_append_left _ mem_coreCert_isScalar)) hQ
    · exact ofTable_elim_of_nodup
        (nodup_of_mod_sigs lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
        (by dsimp only [lkAddDeclChecksCertSpecs]
            exact List.mem_append_left _ (List.mem_append_left _ mem_envCert_isScalar)) hA
    · exact ofTable_elim_of_nodup
        (nodup_of_mod_sigs lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs)
        (by dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ mem_coreCert_isScalar)))) hW
    · exfalso
      have hIsIn : (lkAddDeclIndFullFns.any fun f => f.name == "lk_is_scalar") = true := by
        t_kernel_rfl
      obtain ⟨f, hf, hfn⟩ := List.any_eq_true.mp hIsIn
      exact hni (List.mem_map.mpr ⟨f, hf, beq_iff_eq.mp hfn⟩)
  exact hQ1 _ _ (hQ2 _ _ hRes)

private theorem lkNestedSteps23_unwrap_declKind {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {d : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
      ((lkIndNestedAllSteps (Ψ ro)).take 23) "lk_decl_kind" ty1 [i32] (d, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32], lkObjTagSpec (d, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hni23 : "lk_decl_kind" ∉ ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [InductiveNestedWp2.envFold_notin _ _ "lk_decl_kind" ty1 [i32] hni23] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  rcases hL1 with hb | hI
  · refine ⟨Q1, ?_, hQ1⟩
    rcases hb with hC | hF | hL | hQ | hA | hW | ⟨hni, _⟩
    · exact False.elim (ofTable_notin_t (not_mem_of_sigs_any_false lkCoreFullCertSpecs_sigs
        (by t_kernel_rfl)) hC)
    · dsimp only [lkStd3CleanFlagsCertEnv] at hF
      exact ofTable_elim_of_nodup (e := ⟨"lk_decl_kind", ty1, [i32], lkObjTagSpec, false⟩)
        (nodup_of_mod_sigs lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
        (by dsimp only [lkStd3CleanFlagsCertSpecs]
            exact List.mem_append_left _ mem_envCert_declKind)
        hF
    · exact False.elim (ofTable_notin_t (not_mem_of_sigs_any_false lkLocalCtxValidateCertSpecs_sigs
        (by t_kernel_rfl)) hL)
    · exact False.elim (ofTable_notin_t (not_mem_of_sigs_any_false lkQuotBuildCertSpecs_sigs
        (by t_kernel_rfl)) hQ)
    · exact ofTable_elim_of_nodup
        (nodup_of_mod_sigs lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
        (by dsimp only [lkAddDeclChecksCertSpecs]
            exact List.mem_append_left _ (List.mem_append_left _ mem_envCert_declKind)) hA
    · exact False.elim (ofTable_notin_t (not_mem_of_sigs_any_false lkIndWp4CertSpecs_sigs
        (by t_kernel_rfl)) hW)
    · exfalso
      have h : (lkAddDeclIndFullFns.any fun f => f.name == "lk_decl_kind") = true := by
        t_kernel_rfl
      obtain ⟨f, hf, hfn⟩ := List.any_eq_true.mp h
      exact hni (List.mem_map.mpr ⟨f, hf, beq_iff_eq.mp hfn⟩)
  · dsimp only [lkIndFullEnv] at hI
    have hsp : lkIndSteps (Ψ ro) = ⟨lk_decl_kind, fun _ => lkObjTagSpec⟩ ::
        (lkIndSteps (Ψ ro)).tail := rfl
    have hniT : "lk_decl_kind" ∉ (lkIndSteps (Ψ ro)).tail.map (·.fn.name) := by
      have hEq : (lkIndSteps (Ψ ro)).tail.map (·.fn.name) = lkIndOwnNames.tail := by
        change (lkIndSteps (Ψ ro)).tail.map (Fn.name ∘ InductiveWp5.EnvStep.fn) = _
        rw [← List.map_map]; rfl
      rw [hEq]; decide
    rw [hsp] at hI
    change InductiveWp5.envFold
      (InductiveWp5.envBind (lkIndBaseEnv (lkFullBase0Env Γext)) "lk_decl_kind" ty1 [i32]
        lkObjTagSpec) (lkIndSteps (Ψ ro)).tail "lk_decl_kind" ty1 [i32] (d, ()) m Q1
      (fun _ _ _ _ => False) at hI
    rw [InductiveWp5.envFold_notin _ _ "lk_decl_kind" ty1 [i32] hniT] at hI
    dsimp only [InductiveWp5.envBind] at hI; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hI
    rcases hI with ⟨Q2, hTag, hQ2⟩
    exact ⟨Q2, hTag, fun r m' hq => hQ1 r m' (hQ2 r m' hq)⟩

private theorem lkNestedSteps23_unwrap_nparams {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {d : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
      ((lkIndNestedAllSteps (Ψ ro)).take 23) "lk_decl_induct_nparams" ty1 ty1 (d, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkFieldGetSpec 1 (d, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hni23 : "lk_decl_induct_nparams" ∉
      ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [InductiveNestedWp2.envFold_notin _ _ "lk_decl_induct_nparams" ty1 ty1 hni23] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  rcases hL1 with hb | hI
  · refine ⟨Q1, ?_, hQ1⟩
    rcases hb with hC | hF | hL | hQ | hA | hW | ⟨hni, _⟩
    · exact False.elim (ofTable_notin_t (not_mem_of_sigs_any_false lkCoreFullCertSpecs_sigs
        (by t_kernel_rfl)) hC)
    · dsimp only [lkStd3CleanFlagsCertEnv] at hF
      exact ofTable_elim_of_nodup
        (e := ⟨"lk_decl_induct_nparams", ty1, ty1, lkFieldGetSpec 1, false⟩)
        (nodup_of_mod_sigs lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
        (by dsimp only [lkStd3CleanFlagsCertSpecs]
            exact List.mem_append_left _ mem_envCert_nparams)
        hF
    · exact False.elim (ofTable_notin_t (not_mem_of_sigs_any_false lkLocalCtxValidateCertSpecs_sigs
        (by t_kernel_rfl)) hL)
    · exact False.elim (ofTable_notin_t (not_mem_of_sigs_any_false lkQuotBuildCertSpecs_sigs
        (by t_kernel_rfl)) hQ)
    · exact ofTable_elim_of_nodup
        (nodup_of_mod_sigs lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
        (by dsimp only [lkAddDeclChecksCertSpecs]
            exact List.mem_append_left _ (List.mem_append_left _ mem_envCert_nparams)) hA
    · exact False.elim (ofTable_notin_t (not_mem_of_sigs_any_false lkIndWp4CertSpecs_sigs
        (by t_kernel_rfl)) hW)
    · exfalso
      have h : (lkAddDeclIndFullFns.any fun f => f.name == "lk_decl_induct_nparams") = true := by
        t_kernel_rfl
      obtain ⟨f, hf, hfn⟩ := List.any_eq_true.mp h
      exact hni (List.mem_map.mpr ⟨f, hf, beq_iff_eq.mp hfn⟩)
  · dsimp only [lkIndFullEnv] at hI
    have hsp : lkIndSteps (Ψ ro) =
        [⟨lk_decl_kind, fun _ => lkObjTagSpec⟩,
         ⟨lk_decl_induct_nparams, fun _ => lkFieldGetSpec 1⟩] ++
        (lkIndSteps (Ψ ro)).drop 2 := rfl
    have hniD2 : "lk_decl_induct_nparams" ∉ ((lkIndSteps (Ψ ro)).drop 2).map (·.fn.name) := by
      have hEq : ((lkIndSteps (Ψ ro)).drop 2).map (·.fn.name) = lkIndOwnNames.drop 2 := by
        change ((lkIndSteps (Ψ ro)).drop 2).map (Fn.name ∘ InductiveWp5.EnvStep.fn) = _
        rw [← List.map_map]; rfl
      rw [hEq]; decide
    rw [hsp] at hI
    change InductiveWp5.envFold
      (InductiveWp5.envBind
        (InductiveWp5.envBind (lkIndBaseEnv (lkFullBase0Env Γext)) "lk_decl_kind" ty1 [i32]
          lkObjTagSpec)
        "lk_decl_induct_nparams" ty1 ty1 (lkFieldGetSpec 1))
      ((lkIndSteps (Ψ ro)).drop 2) "lk_decl_induct_nparams" ty1 ty1 (d, ()) m Q1
      (fun _ _ _ _ => False) at hI
    rw [InductiveWp5.envFold_notin _ _ "lk_decl_induct_nparams" ty1 ty1 hniD2] at hI
    dsimp only [InductiveWp5.envBind] at hI; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hI
    rcases hI with ⟨Q2, hFg, hQ2⟩
    exact ⟨Q2, hFg, fun r m' hq => hQ1 r m' (hQ2 r m' hq)⟩

private theorem lkAddDeclIndFullEnv_mono_add_inductive {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {xs : Tup Val t5} {m : Mem 64} {Q1 Q2 : Post [i32]}
    (h : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive" t5 [i32] xs m Q1
      (fun _ _ _ _ => False))
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive" t5 [i32] xs m Q2
      (fun _ _ _ _ => False) := by
  let Γb := lkFullLayer3Base Γext Ψ ro
  let ss := lkQuotAddDeclCoreSteps Γb (Ψ ro)
  have hni31 : "lk_env_add_inductive" ∉ ss.map (·.fn.name) := by
    have hEq : ss.map (·.fn.name) = (lkQuotCore_fns ++ lkAddDeclCore_fns).map Fn.name := rfl
    rw [hEq]; decide
  change envFold Γb ss "lk_env_add_inductive" t5 [i32] xs m Q1 _ at h
  change envFold Γb ss "lk_env_add_inductive" t5 [i32] xs m Q2 _
  rw [InductiveNestedWp2.envFold_notin _ _ "lk_env_add_inductive" t5 [i32] hni31] at h ⊢
  rcases h with ⟨Q0, X0, hL2, hQ0, hX0⟩
  exact ⟨Q0, X0, hL2, fun r m' hq => himp r m' (hQ0 r m' hq), hX0⟩

private theorem lkAddDeclIndFullEnv_enter_add_inductive {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt pool envPtr declPtr opsPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkEnvAddInductiveSpec
      (lkLeanEnvAddInductiveSpec
        (envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
          ((lkIndNestedAllSteps (Ψ ro)).take 23)))
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive" t5 [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False) := by
  let Γb := lkFullLayer3Base Γext Ψ ro
  let ss := lkQuotAddDeclCoreSteps Γb (Ψ ro)
  have hni31 : "lk_env_add_inductive" ∉ ss.map (·.fn.name) := by
    have hEq : ss.map (·.fn.name) = (lkQuotCore_fns ++ lkAddDeclCore_fns).map Fn.name := rfl
    rw [hEq]; decide
  change envFold Γb ss "lk_env_add_inductive" t5 [i32] _ m Q _
  rw [InductiveNestedWp2.envFold_notin _ _ "lk_env_add_inductive" t5 [i32] hni31]
  refine ⟨Q, fun _ _ _ _ => False, Or.inr ?_, fun _ _ hq => hq, fun _ _ _ _ hx => hx⟩
  dsimp only [lkIndNestedAllEnv]
  let ns := lkIndNestedAllSteps (Ψ ro)
  have hsp24 : ns = ns.take 24 ++ [⟨lk_env_add_inductive, fun Γc =>
      lkEnvAddInductiveSpec (cSpec Γc "lean__env_add_inductive" t5 tExpV)⟩] := rfl
  change envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro)) ns
    "lk_env_add_inductive" t5 [i32] _ m Q _
  rw [hsp24]
  refine envFold_bind_at (by decide) ?_
  dsimp only [lkEnvAddInductiveSpec, lkCps] at h ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at h ⊢; exact h
  · rw [ite_eq_right hrt] at h ⊢
    refine ⟨fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m', ?_, fun _ _ hq => hq⟩
    have hsp23 : ns.take 24 = ns.take 23 ++
        [⟨lean__env_add_inductive, lkLeanEnvAddInductiveSpec⟩] := rfl
    rw [hsp23]
    exact envFold_bind_at (by decide) h

private theorem lkNestedSteps23_has_isScalar {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} :
    (envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
      ((lkIndNestedAllSteps (Ψ ro)).take 23)).Has "lk_is_scalar" lkIsScalarSpec := by
  intro xs m Q X hs
  have hni23 : "lk_is_scalar" ∉ ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [InductiveNestedWp2.envFold_notin _ _ "lk_is_scalar" ty1 [i32] hni23]
  refine ⟨Q, ⟨by decide, Or.inl (Or.inl ?_)⟩, fun _ _ hq => hq⟩
  have hsat : lkCoreFullCertEnv.Sat lkCoreFullCertSpecs :=
    Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkCoreFullCertMod_checkAcyclicTrie
      (by have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
          simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))
  have hmem : ⟨"lk_is_scalar", ty1, [i32], lkIsScalarSpec, false⟩ ∈ lkCoreFullCertSpecs := by
    dsimp only [lkCoreFullCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ mem_coreCert_isScalar)))
  exact Env.Sat.has_of_noExit_false hsat hmem rfl xs m Q _ hs

private theorem lkNestedSteps23_has_declKind {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} :
    (envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
      ((lkIndNestedAllSteps (Ψ ro)).take 23)).Has "lk_decl_kind" lkObjTagSpec := by
  intro xs m Q X hs
  have hni23 : "lk_decl_kind" ∉ ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [InductiveNestedWp2.envFold_notin _ _ "lk_decl_kind" ty1 [i32] hni23]
  refine ⟨Q, ⟨by decide, Or.inr ?_⟩, fun _ _ hq => hq⟩
  dsimp only [lkIndFullEnv]
  have hsp : lkIndSteps (Ψ ro) = ⟨lk_decl_kind, fun _ => lkObjTagSpec⟩ ::
      (lkIndSteps (Ψ ro)).tail := rfl
  have hniT : "lk_decl_kind" ∉ (lkIndSteps (Ψ ro)).tail.map (·.fn.name) := by
    have hEq : (lkIndSteps (Ψ ro)).tail.map (·.fn.name) = lkIndOwnNames.tail := by
      change (lkIndSteps (Ψ ro)).tail.map (Fn.name ∘ InductiveWp5.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [hsp]
  change InductiveWp5.envFold
    (InductiveWp5.envBind (lkIndBaseEnv (lkFullBase0Env Γext)) "lk_decl_kind" ty1 [i32]
      lkObjTagSpec) (lkIndSteps (Ψ ro)).tail "lk_decl_kind" ty1 [i32] xs m Q (fun _ _ _ _ => False)
  rw [InductiveWp5.envFold_notin _ _ "lk_decl_kind" ty1 [i32] hniT]
  dsimp only [InductiveWp5.envBind]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  exact ⟨Q, hs, fun _ _ hq => hq⟩

private theorem lkNestedSteps23_has_nparams {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} :
    (envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
      ((lkIndNestedAllSteps (Ψ ro)).take 23)).Has "lk_decl_induct_nparams" (lkFieldGetSpec 1) := by
  intro xs m Q X hs
  have hni23 : "lk_decl_induct_nparams" ∉
      ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [InductiveNestedWp2.envFold_notin _ _ "lk_decl_induct_nparams" ty1 ty1 hni23]
  refine ⟨Q, ⟨by decide, Or.inr ?_⟩, fun _ _ hq => hq⟩
  dsimp only [lkIndFullEnv]
  have hsp : lkIndSteps (Ψ ro) =
      [⟨lk_decl_kind, fun _ => lkObjTagSpec⟩,
       ⟨lk_decl_induct_nparams, fun _ => lkFieldGetSpec 1⟩] ++
      (lkIndSteps (Ψ ro)).drop 2 := rfl
  have hniD2 : "lk_decl_induct_nparams" ∉ ((lkIndSteps (Ψ ro)).drop 2).map (·.fn.name) := by
    have hEq : ((lkIndSteps (Ψ ro)).drop 2).map (·.fn.name) = lkIndOwnNames.drop 2 := by
      change ((lkIndSteps (Ψ ro)).drop 2).map (Fn.name ∘ InductiveWp5.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [hsp]
  change InductiveWp5.envFold
    (InductiveWp5.envBind
      (InductiveWp5.envBind (lkIndBaseEnv (lkFullBase0Env Γext)) "lk_decl_kind" ty1 [i32]
        lkObjTagSpec)
      "lk_decl_induct_nparams" ty1 ty1 (lkFieldGetSpec 1))
    ((lkIndSteps (Ψ ro)).drop 2) "lk_decl_induct_nparams" ty1 ty1 xs m Q (fun _ _ _ _ => False)
  rw [InductiveWp5.envFold_notin _ _ "lk_decl_induct_nparams" ty1 ty1 hniD2]
  dsimp only [InductiveWp5.envBind]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  exact ⟨Q, hs, fun _ _ hq => hq⟩

public section

/-- Canonical `lk_env_add_inductive` `Spec` extracted directly from `lkAddDeclIndFullEnv`. -/
@[expose] def lkAddDeclIndFull_addIndSpec (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (ro : RoState) : Spec t5 [i32] :=
  cSpec (lkAddDeclIndFullEnv Γext Ψ ro) "lk_env_add_inductive" t5 [i32]

/-- Direct `SpecMono` for compiled `lk_env_add_inductive` inside `lkAddDeclIndFullEnv`. -/
theorem lkAddDeclIndFull_addIndSpec_mono (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (ro : RoState) : SpecMono (lkAddDeclIndFull_addIndSpec Γext Ψ ro) := by
  intro xs m Q1 Q2 _ _ h himp
  dsimp only [lkAddDeclIndFull_addIndSpec, cSpec, InductiveNestedWp2.cCall] at h ⊢
  rcases h with ⟨P, hcall, hk⟩
  exact ⟨P, hcall, fun r m' hp => himp r m' (hk r m' hp)⟩

/-- **Unconditional Unwrapping of Compiled `lk_env_add_inductive` in `lkAddDeclIndFullEnv`**:
For ANY `Γext`, `Ψ`, `ro`, unwraps `lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"` directly
to `lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γ23)`! -/
theorem lkAddDeclIndFullEnv_unwrap_add_inductive {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt pool envPtr declPtr opsPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive" t5 [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    let Γ23 := envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
      ((lkIndNestedAllSteps (Ψ ro)).take 23)
    (rt = 0#64 ∧ Q (2#32, ()) m) ∨
    (rt ≠ 0#64 ∧
      ∃ Q2 : Post tExpV,
        lkLeanEnvAddInductiveSpec Γ23 (rt, pool, envPtr, declPtr, opsPtr, ()) m Q2
          (fun _ _ _ _ => False) ∧
        ∀ ok err m', Q2 (ok, err, ()) m' → Q (if ok then 0#32 else err, ()) m') := by
  let Γb := lkFullLayer3Base Γext Ψ ro
  let ss := lkQuotAddDeclCoreSteps Γb (Ψ ro)
  have hni31 : "lk_env_add_inductive" ∉ ss.map (·.fn.name) := by
    have hEq : ss.map (·.fn.name) = (lkQuotCore_fns ++ lkAddDeclCore_fns).map Fn.name := rfl
    rw [hEq]; decide
  change envFold Γb ss "lk_env_add_inductive" t5 [i32] _ m Q _ at hPre
  rw [InductiveNestedWp2.envFold_notin _ _ "lk_env_add_inductive" t5 [i32] hni31] at hPre
  rcases hPre with ⟨Q0, X0, hL2, hQ0, hX0⟩
  have hX0f : X0 = fun _ _ _ _ => False := by
    funext s a r m'; exact propext ⟨hX0 s a r m', False.elim⟩
  subst hX0f
  rcases hL2 with hL1 | hN
  · exact False.elim (lkFullLayer1_not_add_inductive hL1)
  · dsimp only [lkIndNestedAllEnv] at hN
    let ns := lkIndNestedAllSteps (Ψ ro)
    have hsp24 : ns = ns.take 24 ++ [⟨lk_env_add_inductive, fun Γc =>
        lkEnvAddInductiveSpec (cSpec Γc "lean__env_add_inductive" t5 tExpV)⟩] := rfl
    change envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro)) ns
      "lk_env_add_inductive" t5 [i32] _ m Q0 _ at hN
    rw [hsp24] at hN
    obtain ⟨Q1, hEnv, hQ1⟩ := envFold_extract_at (by decide) hN
    dsimp only [lkEnvAddInductiveSpec, lkCps, cSpec, InductiveNestedWp2.cCall] at hEnv
    by_cases hrt : rt = 0#64
    · rw [ite_eq_left hrt] at hEnv
      exact Or.inl ⟨hrt, hQ0 _ _ (hQ1 _ _ hEnv)⟩
    · rw [ite_eq_right hrt] at hEnv
      rcases hEnv with ⟨Q2, hLean, hQ2⟩
      have hsp23 : ns.take 24 = ns.take 23 ++
          [⟨lean__env_add_inductive, lkLeanEnvAddInductiveSpec⟩] := rfl
      rw [hsp23] at hLean
      obtain ⟨Q3, hCore, hQ3⟩ := envFold_extract_at (by decide) hLean
      exact Or.inr ⟨hrt, Q3, hCore, fun ok err m' hq3 =>
        hQ0 _ _ (hQ1 _ _ (hQ2 (ok, err, ()) m' (hQ3 (ok, err, ()) m' hq3)))⟩

/-- Post-structural-guard CPS chain of compiled `lean__env_add_inductive` in `lkAddDeclIndFullEnv`
(`lean__precheck_decl` → `lk_nested_state_new` → `lean__elim_nested_inductive_fn__run` →
`lean__add_inductive_core`). -/
@[expose] def lkPhase1PostGuardsSpec (Γ23 : Env) (rt pool envPtr declPtr opsPtr : BitVec 64)
    (m : Mem 64) (Q2 : Post tExpV) : Prop :=
  cCall Γ23 "lean__precheck_decl" [i64, i64, i64] tExpV (rt, pool, declPtr, ())
    (fun (okPre, errPre, ()) m4 =>
      if okPre = false then Q2 (false, errPre, ()) m4
      else
        cCall1 Γ23 "lk_nested_state_new" t5 i64 (rt, pool, envPtr, declPtr, opsPtr, ())
          (fun st m5 =>
            if st = 0#64 then Q2 (false, 1#32, ()) m5
            else
              cCall Γ23 "lean__elim_nested_inductive_fn__run" [i64, i64] [Ty.bool, i64, i32]
                (rt, st, ()) (fun (okR, decl', errR, ()) m6 =>
                  if okR = false then
                    cCall0 Γ23 "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
                      (fun m7 => Q2 (false, errR, ()) m7) m6
                  else
                    InductiveNestedWp2.mRd64 (st + 184#64) (fun nnested m7 =>
                      if nnested = 0#64 then
                        cCall Γ23 "lean__add_inductive_core"
                          [i64, i64, i64, i64, i64, i64] tExpV
                          (rt, pool, envPtr, decl', 0#64, opsPtr, ())
                          (fun (okC, errC, ()) m8 =>
                            InductiveNestedWp2.cDec Γ23 rt decl'
                              (cCall0 Γ23 "lk_nested_state_destroy" [i64, i32]
                                (st, 0#32, ()) (fun m9 =>
                                  if okC = false then Q2 (false, errC, ()) m9
                                  else Q2 (true, 0#32, ()) m9)) m8) m7
                      else
                        cCall1 Γ23 "lk_env_clone_for_nested" [i64, i64, i64] i64
                          (rt, pool, envPtr, ()) (fun auxEnv m8 =>
                            if auxEnv = 0#64 then
                              InductiveNestedWp2.cDec Γ23 rt decl'
                                (cCall0 Γ23 "lk_nested_state_destroy" [i64, i32]
                                  (st, 0#32, ()) (fun m9 => Q2 (false, 1#32, ()) m9)) m8
                            else
                              cCall Γ23 "lean__add_inductive_core"
                                [i64, i64, i64, i64, i64, i64] tExpV
                                (rt, pool, auxEnv, decl', nnested, opsPtr, ())
                                (fun (okC, errC, ()) m9 =>
                                  if okC = false then
                                    cCall0 Γ23 "lk_nested_env_delete" [i64, i64]
                                      (rt, auxEnv, ())
                                      (InductiveNestedWp2.cDec Γ23 rt decl'
                                        (cCall0 Γ23 "lk_nested_state_destroy" [i64, i32]
                                          (st, 0#32, ()) (fun m10 =>
                                            Q2 (false, errC, ()) m10))) m9
                                  else
                                    cCall Γ23
                                      ("lean__elim_nested_inductive_result__" ++
                                       "mk_aux_rec_name_map")
                                      [i64, i64, i64, i64] tExpV
                                      (rt, st, auxEnv, declPtr, ())
                                      (fun (okM, errM, ()) m10 =>
                                        if okM = false then
                                          InductiveNestedWp4.mEnvRollback Γ23 rt pool envPtr
                                            st auxEnv decl' true (false, errM, ()) Q2 m10
                                        else
                                          cCall Γ23 "lean__orig_all_names_list"
                                            [i64, i64] [Ty.bool, i64, i32] (rt, declPtr, ())
                                            (fun (okA, allNms, errA, ()) m11 =>
                                              if okA = false then
                                                InductiveNestedWp4.mEnvRollback Γ23 rt pool
                                                  envPtr st auxEnv decl' true
                                                  (false, errA, ()) Q2 m11
                                              else
                                                cCall1 Γ23 "lk_decl_induct_types" ty1 i64
                                                  (declPtr, ()) (fun ts0 m12 =>
                                                    ∃ fuel1 : Nat,
                                                      InductiveNestedWp4.lkEnvAddIndPass1Loop
                                                        Γ23 rt pool envPtr declPtr st auxEnv
                                                        decl' allNms Q2 fuel1 ts0 m12) m11)
                                            m10) m9) m8) m7) m6) m5) m4) m

/-- **Unconditional Structural Guard Discharge for Phase-1 `lk_env_add_inductive`**:
Starting from `lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"`, unconditionally discharges:
1. `rt / envPtr / opsPtr / declPtr = 0#64` null guards (all return `2#32`),
2. `lk_is_scalar(declPtr)` (returns `2#32` on scalars),
3. `lk_decl_kind(declPtr)` (reads `hdr.tag = 6#8` from `SfIndDeclAt`),
4. `lk_decl_induct_nparams(declPtr)` + `lk_is_scalar(npp)`,
landing directly at `lkPhase1PostGuardsSpec` with ZERO hypotheses on `Γext`! -/
theorem lkAddDeclIndFullEnv_phase1_guards_discharge {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {m : Mem 64} {Q : Post [i32]}
    (hDeclAt : SfIndDeclAt rt lps np tys m declPtr)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive" t5 [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    let Γ23 := envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
      ((lkIndNestedAllSteps (Ψ ro)).take 23)
    (rt = 0#64 ∨ envPtr = 0#64 ∨ opsPtr = 0#64 ∨ declPtr = 0#64) ∧ Q (2#32, ()) m ∨
    (rt ≠ 0#64 ∧ envPtr ≠ 0#64 ∧ opsPtr ≠ 0#64 ∧ declPtr ≠ 0#64 ∧
      isTaggedScalar declPtr = false ∧
      ∃ (Q2 : Post tExpV),
        (∀ ok err m', Q2 (ok, err, ()) m' → Q (if ok then 0#32 else err, ()) m') ∧
        ((∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop) (npp : BitVec 64) (Rnp : Mem 64 → Prop),
            hdr.tag = 6#8 ∧ (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ Rh) m ∧
            (cell64 (declPtr + 16#64) npp ⋆ Rnp) m ∧ isTaggedScalar npp = false ∧
            Q2 (false, 2#32, ()) m) ∨
         lkPhase1PostGuardsSpec Γ23 rt pool envPtr declPtr opsPtr m Q2)) := by
  intro Γ23
  rcases lkAddDeclIndFullEnv_unwrap_add_inductive hPre with ⟨hrt, hQ2⟩ | ⟨hrt, Q2, hLean, hQ2⟩
  · exact Or.inl ⟨Or.inl hrt, hQ2⟩
  dsimp only [lkLeanEnvAddInductiveSpec] at hLean
  by_cases hbad : envPtr = 0#64 ∨ opsPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left hbad] at hLean
    exact Or.inl ⟨Or.inr hbad, hQ2 false 2#32 m hLean⟩
  rw [ite_eq_right hbad] at hLean
  obtain ⟨henv, hops, hdecl⟩ : envPtr ≠ 0#64 ∧ opsPtr ≠ 0#64 ∧ declPtr ≠ 0#64 :=
    ⟨fun h => hbad (Or.inl h), fun h => hbad (Or.inr (Or.inl h)),
     fun h => hbad (Or.inr (Or.inr h))⟩
  obtain ⟨H, hinv, hLiveD⟩ := hDeclAt
  obtain ⟨_, hns, htag, ⟨lp, npp, tp, _, ⟨Rnp0, hNpAt⟩, _, _, _, _⟩, _⟩ :=
    liveDeclIn_induct_layout hinv hLiveD
  rcases hLean with ⟨P1, hScCall, hP1⟩
  have hSc := hP1 _ _ (lkNestedSteps23_unwrap_isScalar hScCall)
  simp only [hns, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at hSc
  rcases hSc with ⟨P2, hDkCall, hP2⟩
  obtain ⟨Qdk, hTagSpec, hQdk⟩ := lkNestedSteps23_unwrap_declKind hDkCall
  dsimp only [lkObjTagSpec] at hTagSpec
  rw [hns] at hTagSpec; simp only [Bool.false_eq_true, ↓reduceIte] at hTagSpec
  rcases hTagSpec with ⟨hdr, Rh, hmHdr, hqHdr⟩
  have hTagVal : hdr.tag = 6#8 := htag hdr Rh hmHdr
  have hDkVal : hdr.tag.setWidth 32 = 6#32 := by rw [hTagVal]; rfl
  have hAfterDk := hP2 (hdr.tag.setWidth 32, ()) m (hQdk _ _ hqHdr)
  rw [hDkVal] at hAfterDk
  simp only [not_true_eq_false, ↓reduceIte] at hAfterDk
  rcases hAfterDk with ⟨P3, hNpCall, hP3⟩
  obtain ⟨Qnp, hFgSpec, hQnp⟩ := lkNestedSteps23_unwrap_nparams hNpCall
  dsimp only [lkFieldGetSpec] at hFgSpec
  rcases hFgSpec with ⟨npVal, Rnp, hmNp, hqNp⟩
  have hNpEq : npVal = npp := by
    have h16 : declPtr + BitVec.ofNat 64 (8 + 8 * 1) = declPtr + 16#64 := rfl
    rw [h16] at hmNp
    exact sfCell64_agree hmNp hNpAt
  subst npVal
  have hAfterNp := hP3 (npp, ()) m (hQnp _ _ hqNp)
  rcases hAfterNp with ⟨P4, hNpScCall, hP4⟩
  have hNpSc := hP4 _ _ (lkNestedSteps23_unwrap_isScalar hNpScCall)
  refine Or.inr ⟨hrt, henv, hops, hdecl, hns, Q2, hQ2, ?_⟩
  by_cases hScNp : isTaggedScalar npp = true
  · rw [hScNp] at hNpSc; simp only [↓reduceIte] at hNpSc
    exact Or.inr hNpSc
  · have hf : isTaggedScalar npp = false := Bool.eq_false_iff.mpr hScNp
    rw [hf] at hNpSc; simp only [Bool.false_eq_true, ↓reduceIte] at hNpSc
    exact Or.inl ⟨hdr, Rh, npp, Rnp0, hTagVal, hmHdr, hNpAt, hf, hNpSc⟩

/-! ## 2. `6/6` Compiled Callbacks (`SfInd6CbSoundOps`) & Phase-1 Bridge → `AddIndFaithfulB` -/

/-- **Compiled `6/6` `LkIndTcOps` Callback Contract Bundle (`SfInd6CbSoundOps`)**:
Collects the `6` compiled callback addresses matching `SfIndOpsRoMatch ro pW pI pC pS pT pD` and
their exact soundness contracts in `Ψ ro` (directly inhabited by `UnivAddIndSnapWpOps`'s `6/6`
compiled theorems `sfIndSnap_ind_{whnf,infer,check,ensure_sort,ensure_type,is_def_eq}_of_compiled`
whenever `Ψ ro` conforms to `sfIndCbEnv ro (Ψ ro) Γalg`!). -/
structure SfInd6CbSoundOps (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (Γalg : Env) (pW pI pC pS pT pD : BitVec 64) : Prop where
  roMatch : SfIndOpsRoMatch ro pW pI pC pS pT pD
  whnf_conforms : ∀ xs m Q,
    sfIndCbEnv ro (Ψ ro) Γalg "lk_sf_ind_whnf" [i64, i64, i64, i32, i64] [i64] xs m Q
      (fun _ _ _ _ => False) →
    Ψ ro pW [i64, i64, i64, i32, i64] [i64] xs m Q (fun _ _ _ _ => False)
  infer_conforms : ∀ xs m Q,
    sfIndCbEnv ro (Ψ ro) Γalg "lk_sf_ind_infer" [i64, i64, i64, i32, i64] [i64] xs m Q
      (fun _ _ _ _ => False) →
    Ψ ro pI [i64, i64, i64, i32, i64] [i64] xs m Q (fun _ _ _ _ => False)
  check_conforms : ∀ xs m Q,
    sfIndCbEnv ro (Ψ ro) Γalg "lk_sf_ind_check" [i64, i64, i64, i32, i64, i64] [i64] xs m Q
      (fun _ _ _ _ => False) →
    Ψ ro pC [i64, i64, i64, i32, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)
  ensureSort_conforms : ∀ xs m Q,
    sfIndCbEnv ro (Ψ ro) Γalg "lk_sf_ind_ensure_sort" [i64, i64, i64, i32, i64] [i64] xs m Q
      (fun _ _ _ _ => False) →
    Ψ ro pS [i64, i64, i64, i32, i64] [i64] xs m Q (fun _ _ _ _ => False)
  ensureType_conforms : ∀ xs m Q,
    sfIndCbEnv ro (Ψ ro) Γalg "lk_sf_ind_ensure_type" [i64, i64, i64, i32, i64] [i64] xs m Q
      (fun _ _ _ _ => False) →
    Ψ ro pT [i64, i64, i64, i32, i64] [i64] xs m Q (fun _ _ _ _ => False)
  isDefEq_conforms : ∀ xs m Q,
    sfIndCbEnv ro (Ψ ro) Γalg "lk_sf_ind_is_def_eq" [i64, i64, i64, i32, i64, i64] [i32] xs m Q
      (fun _ _ _ _ => False) →
    Ψ ro pD [i64, i64, i64, i32, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)

/-- Direct construction of `SfInd6CbSoundOps` from `CodeSpec.Conforms ro (sfIndCbEnv ...)`! -/
theorem sfInd6CbSoundOps_of_conforms {Ψ : RoState → CodeSpecEnv} {ro : RoState} {Γalg : Env}
    {pW pI pC pS pT pD : BitVec 64}
    (hRo : SfIndOpsRoMatch ro pW pI pC pS pT pD)
    (hcs : CodeSpec.Conforms ro (sfIndCbEnv ro (Ψ ro) Γalg) (Ψ ro)) :
    SfInd6CbSoundOps Ψ ro Γalg pW pI pC pS pT pD where
  roMatch := hRo
  whnf_conforms := fun xs m Q h => hcs "lk_sf_ind_whnf" pW hRo.1 _ _ xs m Q _ h
  infer_conforms := fun xs m Q h => hcs "lk_sf_ind_infer" pI hRo.2.1 _ _ xs m Q _ h
  check_conforms := fun xs m Q h => hcs "lk_sf_ind_check" pC hRo.2.2.1 _ _ xs m Q _ h
  ensureSort_conforms := fun xs m Q h =>
    hcs "lk_sf_ind_ensure_sort" pS hRo.2.2.2.1 _ _ xs m Q _ h
  ensureType_conforms := fun xs m Q h =>
    hcs "lk_sf_ind_ensure_type" pT hRo.2.2.2.2.1 _ _ xs m Q _ h
  isDefEq_conforms := fun xs m Q h =>
    hcs "lk_sf_ind_is_def_eq" pD hRo.2.2.2.2.2 _ _ xs m Q _ h

/-- **Sharp Minimal Phase-1 Inductive Validator Bridge (`SfIndPhase1CompiledBridge`)**:
Takes the post-structural-guard `lkPhase1PostGuardsSpec` CPS chain inside `lkAddDeclIndFullEnv`
(with all `4` structural guards ALREADY discharged by `lkAddDeclIndFullEnv_phase1_guards_discharge`
and all `6` `LkIndTcOps` callbacks conforming via `SfInd6CbSoundOps`!), and strengthens `rc = 0#32`
to `(lkenv', vd, okInd)` with `den.denEnv`, `AddInduct`, `AddInductDomainClosed`, `InductWFB (≤ 8)`,
and `RespectsStdHooks`! ZERO `→ False` smuggling! -/
structure SfIndPhase1CompiledBridge (bud : VBudget) (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (ro : RoState) (Γalg : Env) (den : Env.InductiveCicBridge.LkHeapDen)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr declPtr opsPtr : BitVec 64)
    (pW pI pC pS pT pD : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop where
  cbs : SfInd6CbSoundOps Ψ ro Γalg pW pI pC pS pT pD
  core_phase1_sound :
    SfInd6CbSoundOps Ψ ro Γalg pW pI pC pS pT pD →
    ∀ {m : Mem 64} {Q2 : Post tExpV},
      let Γ23 := envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
        ((lkIndNestedAllSteps (Ψ ro)).take 23)
      rt ≠ 0#64 → envPtr ≠ 0#64 → opsPtr ≠ 0#64 → declPtr ≠ 0#64 →
      isTaggedScalar declPtr = false →
      den.denEnv m envPtr lkenv →
      SfIndDeclAt rt lps np tys m declPtr →
      lkInductPhase1NonNested tys = true →
      LkInductHookSafe lkenv env lps np tys →
      lkPhase1PostGuardsSpec Γ23 rt pool envPtr declPtr opsPtr m Q2 →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive" t5 [i32]
        (rt, pool, envPtr, declPtr, opsPtr, ()) m
        (fun (rc, ()) m' =>
          (∃ ok err, rc = (if ok then 0#32 else err) ∧ Q2 (ok, err, ()) m') ∧
          (rc = 0#32 →
            ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
              den.denEnv m' envPtr lkenv' ∧
              AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
              AddInductDomainClosed lkenv lkenv' tys ∧
              InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
              RespectsStdHooks (.induct vd)))
        (fun _ _ _ _ => False)

/-- **Direct Discharge of `AddIndFaithfulB` from Real Compiled `lk_env_add_inductive`**:
Instantiates literal `UnivAddDeclIndWpBase.AddIndFaithfulB` for
`S_addInd := lkAddDeclIndFull_addIndSpec Γext Ψ ro` directly from
`lkAddDeclIndFullEnv_phase1_guards_discharge` + `SfIndPhase1CompiledBridge`! -/
theorem addIndFaithfulB_of_compiled_env_add_inductive {bud : VBudget} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {Γalg : Env}
    {den : Env.InductiveCicBridge.LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr pW pI pC pS pT pD : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hBr : SfIndPhase1CompiledBridge bud Γext Ψ ro Γalg den env lkenv rt pool envPtr declPtr opsPtr
      pW pI pC pS pT pD lps np tys) :
    AddIndFaithfulB bud (lkAddDeclIndFull_addIndSpec Γext Ψ ro) den (SfIndDeclAt rt lps np tys)
      env lkenv rt pool envPtr declPtr opsPtr lps np tys where
  ind_step_b := by
    intro m Q hDen hDeclAt hNonNest hHook hPre
    dsimp only [lkAddDeclIndFull_addIndSpec, cSpec, InductiveNestedWp2.cCall] at hPre ⊢
    rcases hPre with ⟨P0, hCall0, hP0⟩
    have hGuard := lkAddDeclIndFullEnv_phase1_guards_discharge hDeclAt hCall0
    rcases hGuard with ⟨hNull, hQ2⟩ | ⟨hrt, henv, hops, hdecl, hns, Q2, hQ2imp, hCoreOrOv⟩
    · refine ⟨fun (rc, ()) m' => rc = 2#32 ∧ m' = m, ?_, fun ⟨rc, ⟨⟩⟩ m' ⟨hrc, hmEq⟩ => by
        subst rc; subst m'; exact ⟨hP0 _ _ hQ2, fun h0 => absurd h0 (by decide)⟩⟩
      refine lkAddDeclIndFullEnv_enter_add_inductive ?_
      dsimp only [lkEnvAddInductiveSpec, lkCps]
      by_cases hrt : rt = 0#64
      · rw [ite_eq_left hrt]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hrt]; dsimp only [lkLeanEnvAddInductiveSpec]
        rw [ite_eq_left (hNull.resolve_left hrt)]; exact ⟨rfl, rfl⟩
    · rcases hCoreOrOv with ⟨hdr, Rh, npp, Rnp, hTag6, hmHdr, hmNp, hNpNs, hQ2err⟩ | hCore
      · refine ⟨fun (rc, ()) m' => rc = 2#32 ∧ m' = m, ?_, fun ⟨rc, ⟨⟩⟩ m' ⟨hrc, hmEq⟩ => by
          subst rc; subst m'
          exact ⟨hP0 _ _ (hQ2imp false 2#32 m hQ2err), fun h0 => absurd h0 (by decide)⟩⟩
        refine lkAddDeclIndFullEnv_enter_add_inductive ?_
        dsimp only [lkEnvAddInductiveSpec, lkCps]; rw [ite_eq_right hrt]
        dsimp only [lkLeanEnvAddInductiveSpec]
        rw [ite_eq_right (fun h => by rcases h with rfl | rfl | rfl <;> contradiction)]
        refine ⟨fun (r, ()) m1 => r = 0#32 ∧ m1 = m,
          lkNestedSteps23_has_isScalar (declPtr, ()) m _ _ (by simp [lkIsScalarSpec, hns]),
          fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => by
            subst r; subst m1; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
            refine ⟨fun (dk, ()) m2 => dk = 6#32 ∧ m2 = m,
              lkNestedSteps23_has_declKind (declPtr, ()) m _ _ (by
                dsimp only [lkObjTagSpec]; rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact ⟨hdr, Rh, hmHdr, by simp [hTag6]⟩),
              fun ⟨dk, ⟨⟩⟩ m2 ⟨hdk, hm2⟩ => by
                subst dk; subst m2; simp only [not_true_eq_false, ↓reduceIte]
                refine ⟨fun (npv, ()) m3 => npv = npp ∧ m3 = m,
                  lkNestedSteps23_has_nparams (declPtr, ()) m _ _ (by
                    dsimp only [lkFieldGetSpec]
                    have h16 : declPtr + BitVec.ofNat 64 (8 + 8 * 1) = declPtr + 16#64 := rfl
                    rw [h16]; exact ⟨npp, Rnp, hmNp, rfl, rfl⟩),
                  fun ⟨npv, ⟨⟩⟩ m3 ⟨hnpv, hm3⟩ => by
                    subst npv; subst m3
                    refine ⟨fun (sc, ()) m4 => sc = 0#32 ∧ m4 = m,
                      lkNestedSteps23_has_isScalar (npp, ()) m _ _
                        (by simp [lkIsScalarSpec, hNpNs]),
                      fun ⟨sc, ⟨⟩⟩ m4 ⟨hsc, hm4⟩ => by
                        subst sc; subst m4; exact ⟨rfl, rfl⟩⟩⟩⟩⟩
      · have hRes := hBr.core_phase1_sound hBr.cbs hrt henv hops hdecl hns hDen hDeclAt hNonNest
          hHook hCore
        exact ⟨_, hRes, fun ⟨rc, ⟨⟩⟩ m' ⟨⟨ok, err, hrc, hq2⟩, hok⟩ =>
          ⟨hP0 _ _ (hrc ▸ hQ2imp ok err m' hq2), hok⟩⟩

/-- **Direct Discharge of `Env.InductiveCicBridge.IndNestedSpecRefinesB`**:
Plugs `addIndFaithfulB_of_compiled_env_add_inductive` directly into `IndNestedSpecRefinesB`
(and hence `Env.InductiveCicBridge.lk_env_add_inductive_cic_sound_bounded`)! -/
theorem indNestedSpecRefinesB_of_compiled {bud : VBudget} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {Γalg : Env}
    {den : Env.InductiveCicBridge.LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr pW pI pC pS pT pD : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hDeclAt : ∀ m, den.denEnv m envPtr lkenv → SfIndDeclAt rt lps np tys m declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hBr : SfIndPhase1CompiledBridge bud Γext Ψ ro Γalg den env lkenv rt pool envPtr declPtr opsPtr
      pW pI pC pS pT pD lps np tys) :
    IndNestedSpecRefinesB bud Γext Ψ ro den env lkenv rt pool envPtr declPtr opsPtr lps np tys where
  nested_step_b := by
    intro m Q hDen hPre
    have hF := addIndFaithfulB_of_compiled_env_add_inductive hBr
    have hStep := hF.ind_step_b hDen (hDeclAt m hDen) hNonNest hHook ⟨Q, hPre, fun _ _ h => h⟩
    dsimp only [lkAddDeclIndFull_addIndSpec, cSpec, InductiveNestedWp2.cCall] at hStep
    rcases hStep with ⟨P1, hCall1, hP1⟩
    exact lkAddDeclIndFullEnv_mono_add_inductive hCall1 fun ⟨rc, ⟨⟩⟩ m' hp => by
      obtain ⟨hq, hok⟩ := hP1 (rc, ()) m' hp
      exact ⟨hq, fun hrc => Or.inl (hok hrc)⟩

/-! ## 3. Master `.inductDecl` Snap & Freeing-Safe `7/7`-Decl Provider / Loop Step -/

/-- **Master `.inductDecl` Half Snap Theorem (`sfAddIndSnap_induct_half_of_compiled`)**:
Simultaneously returns all `3` `.inductDecl` contracts from compiled C0 (populated-cache
freeing-safe, ZERO `SfTcStateFrameOk`!):
1. **`LkIndHeapExtFaithful`** via `sfMHeapExtFrameOk_real` + populated-cache freeing
   `sfTcStateExtFrameOk_real` (`sfTcStateLiveMemH`, `sfTcStateLivePrivOwn rt`) + real compiled
   `lk_sf_ad_add_inductive`,
2. **`AddIndFaithfulB`** via real compiled `lk_env_add_inductive` in `lkAddDeclIndFullEnv` +
   `6/6` compiled `lk_sf_ind_*` callbacks over framed `sfOpsLkHeapDenFramedH` +
   `SfIndScratchFrameH`, AND
3. Compiled **`lk_env_add_decl.body`** `DeclAddOutcomeCastB` (via
   `addDeclPayloadCastB_of_induct_phase1_ext` inside
   `lk_env_add_decl_induct_phase1_ext_sound_bounded`)! -/
theorem sfAddIndSnap_induct_half_of_compiled {rt : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {H H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.inductDecl lps np tys isU))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.inductDecl lps np tys isU))
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
      (sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lps)
      addrs (Ψ ro) lkenv envPtr)
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU))
    (hdecl0 : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hPsiAddInd : ∀ {m0 : Mem 64} {Q0 : Post [i32]},
      Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m0 Q0 (fun _ _ _ _ => False) ↔
      lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
          (lkAddDeclIndFull_addIndSpec Γext Ψ ro))
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m0 Q0 (fun _ _ _ _ => False))
    (hBridge : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      SfIndPhase1CompiledBridge budSub Γext Ψ ro Γalg
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
            opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
          env lkenv lps)
        env lkenv rt pool envPtr declPtr opsRaw pW pI pC pS pT pD lps np tys)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    LkIndHeapExtFaithful rt Ψ ro addrs
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec sfTcStateDestroyGenSpec
      (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
      sfScratchPad (sfScratchOwn rt) sfTcStateLiveMemH (sfTcStateLivePrivOwn rt)
      pool envPtr declPtr opsPtr ∧
    (∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB budSub (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
            opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys) ∧
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
              (SfScratchOwned (sfScratchOwn rt) kept) m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc (.inductDecl lps np tys isU)
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  have hHeap := lkIndHeapExtFaithful_of_compiled (lkAddDeclIndFull_addIndSpec_mono Γext Ψ ro)
    hPsiAddInd
  have hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB budSub (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
            opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys :=
    fun stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo =>
      addIndFaithfulB_of_compiled_env_add_inductive
        (hBridge stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo)
  exact ⟨hHeap, hIndF,
    lk_env_add_decl_induct_phase1_ext_sound_bounded hΨm hcs hKeptIn htr hal hpol hLvlB htc
      hinv hEnv hdecl hdecl0 hRootDecl hNonNest hHook hHeap hIndF hPre⟩

/-- **Freeing-Safe `7/7`-Decl Step Provider (`SfAddDeclStepProviderCastBExt`, ZERO
`SfTcStateFrameOk`!)**: freeing-safe counterpart of `SfAddDeclStepProviderCastB` over
`LkLiveHeapExtCore rt H0` (owning `lkDelStackMem` inside the core!). -/
@[expose] def SfAddDeclStepProviderCastBExt (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop) (decl : LkDecl) : Prop :=
  ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H0 : LkHeapMap)
    (st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI : BitVec 64)
    (Roots : BitVec 64 → Prop) (RoFrame F0 : Mem 64 → Prop)
    (kept : List (BitVec 64 × BitVec 64)) (m3 : Mem 64),
    SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
    SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H0 m3 →
    SfSupportedDecl decl →
    SfPhase1DeclPolicy env lkenv decl →
    LiveDeclIn H0 declPtr decl →
    Roots declPtr →
    SfScratchOwned ScratchOwn kept m3 →
    let ExtFrame := SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw
      opsRaw RoFrame
    (∀ bp ∈ kept, bp.2 = opsRaw ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE) →
    (LkLiveHeapExtCore rt H0 ⋆
     lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
     lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0) m3 →
    ∃ (den : Env.InductiveCicBridge.LkHeapDen) (addrs : LkTcCallbackAddrs),
      addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
      den.denEnv m3 envPtr lkenv ∧
      (∀ lkenv' m', den.denEnv m' envPtr lkenv' →
        ∃ (H' : LkHeapMap) (F' : Mem 64 → Prop),
          LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
          SfScratchOwned ScratchOwn kept m' ∧
          (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
            region opsRaw 56 ⋆ ExtFrame ⋆ F') m') ∧
      AddDeclStepFaithfulCastB budSub bud oc Γext Ψ ro den addrs env lkenv rt pool envPtr
        declPtr opsRaw decl m3

/-- **Freeing-Safe `.inductDecl` (`1/7`) Step Provider
(`sfAddDeclStepProviderCastBExt_of_induct_ext`)**: instantiates `SfAddDeclStepProviderCastBExt`
for `.inductDecl` directly from populated-cache freeing-safe
`addDeclPayloadCastB_of_induct_phase1_ext` backed by `LkIndHeapExtFaithful`
(`sfMHeapExtFrameOk_real` + populated-cache freeing `sfTcStateExtFrameOk_real` over
`sfTcStateLiveMemH` / `sfTcStateLivePrivOwn`) and compiled `AddIndFaithfulB`
(`addIndFaithfulB_of_compiled_env_add_inductive`), parametric over any outer `StInitMem` (so it
pairs directly with an `SF-3a` non-inductive provider for the remaining `6/7` decl kinds)! -/
theorem sfAddDeclStepProviderCastBExt_of_induct_ext
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {lpsI : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    (hTcAndInd : ∀ (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
      SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
      ∃ addrs : LkTcCallbackAddrs,
        addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
        addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
        ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv : LkEnv) (env : Spec.VEnv) (H0 : LkHeapMap)
          (opsRaw declPtr : BitVec 64) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
          (kept : List (BitVec 64 × BitVec 64)),
          WFStd3CastB (fun k => k ≤ 8) budSub bud env oc →
          TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
          EnvFreshAligned lkenv env →
          let denInd := sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
            ExtFrame (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lpsI
          (∃ okVal, LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal
              (.inductDecl lpsI np tys isU) ∧
            TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal denInd addrs (Ψ ro) lkenv envPtr) ∧
          (∀ {m0 : Mem 64} {Q0 : Post [i32]},
            Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
              (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
              (fun _ _ _ _ => False) ↔
            lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
              (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
                (lkAddDeclIndFull_addIndSpec Γext Ψ ro))
              (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
              (fun _ _ _ _ => False)) ∧
          ∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
            SfIndOpsRoMatch ro pW pI pC pS pT pD →
            SfIndPhase1CompiledBridge budSub Γext Ψ ro Γalg
              (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
                (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw'
                  ctxRaw' opsRaw' pW pI pC pS pT pD H ⋆ ExtFrame)
                (fun H mx => sfTcStateLivePrivOwn rt H stRaw' mx ∧
                  SfScratchOwned (sfScratchOwn rt)
                    ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept) mx)
                env lkenv lpsI)
              env lkenv rt pool envPtr declPtr opsRaw' pW pI pC pS pT pD lpsI np tys) :
    SfAddDeclStepProviderCastBExt Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
      (sfScratchOwn rt) (.inductDecl lpsI np tys isU) := by
  intro budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
    Roots RoFrame F0 kept m3 hRo hInv _ hPol hDecl hRoot hOwn3 ExtFrame hKeptIn hm3
  obtain ⟨addrs, h0, h1, h2, h3, h4, h5, hRest⟩ := hTcAndInd pChk pES pIP pDE pAI ctxRaw hRo
  obtain ⟨hTcInd, hPsiEq, hBridge⟩ :=
    hRest budSub bud oc lkenv env H0 opsRaw declPtr Roots ExtFrame kept hInv.1 hInv.2.1 hInv.2.2.1
  have hOps3 : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) m3 envPtr lkenv := by
    have t : ((LkLiveHeapExtCore rt H0 ⋆
        lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆
        lkEnvLiveMem H0 envPtr lkenv) ⋆ (ExtFrame ⋆ F0)) m3 := by
      rw [h0, h1, h2, h3, h4, h5]; fperm hm3
    have t' := sep_mono
      (P' := sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsRaw H0 envPtr lkenv)
      (fun _ hc => ⟨0#32, 0#32, hc⟩) t
    exact ⟨H0, F0, LkHeapLeOn.refl _ H0, hOwn3, by fperm t'⟩
  have hHeap :=
    lkIndHeapExtFaithful_of_compiled (lkAddDeclIndFull_addIndSpec_mono Γext Ψ ro) hPsiEq
  have hIndF : ∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB budSub (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw' ctxRaw'
            opsRaw' pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw' mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept) mx)
          env lkenv lpsI)
        (SfIndDeclAt rt lpsI np tys)
        env lkenv rt pool envPtr declPtr opsRaw' lpsI np tys :=
    fun stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD hRoI =>
      addIndFaithfulB_of_compiled_env_add_inductive
        (hBridge stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD hRoI)
  have hisU : isU = false := hPol.1
  have hPayCast := addDeclPayloadCastB_of_induct_phase1_ext (Γext := Γext) hΨm hKeptIn
    hInv.2.2.2.2.1 hOps3 hDecl (fun _ => hisU ▸ hDecl) hRoot hPol.2.1 hPol.2.2 hHeap hIndF
  refine ⟨sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots ExtFrame
    (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lpsI,
    addrs, h0, h1, h2, h3, h4, h5, hOps3, ?_, hTcInd, hPayCast⟩
  intro lkenv' m' hDen'
  obtain ⟨H', F', hLe', hOwn', _, _, hCore'⟩ := sfOpsDenEnvFramed_to_liveEnvCore hDen'
  exact ⟨H', F', hLe', hOwn', hCore'⟩

/-- **Freeing-Safe Single-Decl Driver Step (`lkSfCheckDeclHooksSpec_castB_sound_bounded_ext`, ZERO
`SfTcStateFrameOk`!)**: walks `lkSfCheckDeclHooksSpec` over `SfLiveEnvCore
(lkConcreteHeapDenExt rt)` using `sfMHeapExtFrameOk_real` + `SfAddDeclStepProviderCastBExt`,
automatically discharging `hKeptIn` for `(56#64, opsRaw) :: (40#64, ctxRaw) :: kept`! -/
theorem lkSfCheckDeclHooksSpec_castB_sound_bounded_ext
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {rt pool st envPtr declPtr hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {RoFrame F0 : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mR, RoFrame mR → bp.2 ∈ mR)
    (hInv : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H0 m)
    (hSup : SfSupportedDecl decl)
    (hPol : SfPhase1DeclPolicy env lkenv decl)
    (hDecl : LiveDeclIn H0 declPtr decl)
    (hRootDecl : Roots declPtr)
    (hOwn0 : SfScratchOwned (sfScratchOwn rt) kept m)
    (hMem : (SfLiveEnvCore (lkConcreteHeapDenExt rt) H0 envPtr lkenv ⋆
      StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0) m)
    (hProv : SfAddDeclStepProviderCastBExt Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
      (sfScratchOwn rt) decl)
    (hPre : lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullEntrySpec Γext Ψ ro) (rt, pool, st, declPtr, 1#32, hooks, ()) m Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullBodySpec Γext Ψ ro) (rt, pool, st, declPtr, 1#32, hooks, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
            SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
            (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
             StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F') m' ∧
            SfScratchOwned (sfScratchOwn rt) kept m' ∧
            LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
            env.LE env' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  have hMh := sfMHeapExtFrameOk_real rt
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
        SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
        (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
         StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F') m' ∧
        SfScratchOwned (sfScratchOwn rt) kept m' ∧
        LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
        env.LE env' ∧
        DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc')
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' → Q' (e, ()) m' :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckDeclHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ st = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢
  rcases hPre with ⟨envP, upEnv, R0, hm0, hbr⟩
  refine ⟨envP, upEnv, R0, hm0, ?_⟩
  have hEqEnv : envP = envPtr := by
    have hStM : (StInitMem st rt pool envPtr ⋆
        (SfLiveEnvCore (lkConcreteHeapDenExt rt) H0 envPtr lkenv ⋆ RoFrame ⋆ F0)) m := by
      fperm hMem
    obtain ⟨mS, mR, hu, hd, hS, _⟩ := sep_iff.mp hStM
    obtain ⟨Rs, hRs⟩ := hStHdr hS
    have h16 : (cell64 (st + 16#64) envPtr ⋆
        (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ Rs ⋆ Eq mR)) m := by
      have t : ((cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆ Rs) ⋆
        Eq mR) m := sep_iff.mpr ⟨mS, mR, hu, hd, hRs, rfl⟩
      fperm t
    exact sfCell64_agree (by rw [sep_assoc] at hm0; exact hm0) h16
  subst envP
  by_cases hbad : envPtr = 0#64 ∨ declPtr = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left hbad] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hbad] at hbr ⊢
  have hmCore0 : (LkLiveHeapExtCore rt H0 ⋆
      (lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0)) m := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDenExt, lkConcreteHeapDen] at hMem; fperm hMem
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hmCore0 hOwn0 hbr)
    fun ⟨ctxRaw, ⟨⟩⟩ m1 ⟨h1, hCx1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hcx] at h1 ⊢
  obtain ⟨hm1a, hOwnCx1, hOwnK1, hNeCx⟩ := hCx1 hcx
  have hOwn1 : SfScratchOwned (sfScratchOwn rt) ((40#64, ctxRaw) :: kept) m1 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem
    · exact hOwnCx1
    · exact hOwnK1 bp hmem
  have hm1 : (LkLiveHeapExtCore rt H0 ⋆
      (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
       lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0)) m1 := by
    fperm hm1a
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hm1 hOwn1 h1)
    fun ⟨opsRaw, ⟨⟩⟩ m2 ⟨h2, hOp2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hop] at h2 ⊢
  obtain ⟨hm2All, hOwnOp2, hOwnK2, hNeOp⟩ := hOp2 hop
  let kept2 : List (BitVec 64 × BitVec 64) := (56#64, opsRaw) :: (40#64, ctxRaw) :: kept
  have hOwn2 : SfScratchOwned (sfScratchOwn rt) kept2 m2 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem
    · exact hOwnOp2
    · exact hOwnK2 bp hmem
  rcases h2 with ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Rm, hA, hB, hC, hD, hE, hm2, hk3⟩
  obtain ⟨mBlk2, mRm2, hu2, hd2, hBlk2, hRm2⟩ := sep_iff.mp hm2
  have hm2Eq : (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Eq mRm2) m2 :=
    sep_iff.mpr ⟨mBlk2, mRm2, hu2, hd2, hBlk2, rfl⟩
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Eq mRm2, hA, hB, hC, hD, hE, hm2Eq, fun m3 hm3 => ?_⟩
  have hm3Rm : (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Rm) m3 :=
    sep_mono_r (fun _ h => h ▸ hRm2) hm3
  have hDom23 : ∀ ma, (region ctxRaw 40 ⋆ region opsRaw 56) ma →
      ∀ k, k ∈ ma ↔ (∃ i < 40, k = ctxRaw + BitVec.ofNat 64 i) ∨
        (∃ i < 56, k = opsRaw + BitVec.ofNat 64 i) :=
    fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h
  have hDom23b : ∀ mb, (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
        lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) mb →
      ∀ k, k ∈ mb ↔ (∃ i < 40, k = ctxRaw + BitVec.ofNat 64 i) ∨
        (∃ i < 56, k = opsRaw + BitVec.ofNat 64 i) :=
    fun _ h => sep_dom_iff (fun _ hc => region_mem_iff (lkSfCtxMem_to_region hc))
      (fun _ ho => region_mem_iff (lkAddDeclTcOpsMem_to_region ho)) h
  obtain ⟨hP3, hOwn3⟩ := sep_sameDom_replace_extCoreLocal
    (P := lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆
      sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F0)
    (sfScratchOwned_extLocal hMh.own_local kept2)
    hDom23 hDom23b (by fperm hm2All) hm2Eq hm3 hOwn2
  let ExtFrame := SfDeclStepExtFrame StInitMem sfScratchPad rt pool envPtr st hooks ctxRaw
    opsRaw RoFrame
  have hExt3 : (LkLiveHeapExtCore rt H0 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0) m3 := by
    have t1 : (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
        (LkLiveHeapExtCore rt H0 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
         lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆
         sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F0)) m3 := by fperm hP3
    have t2 := sep_mono
      (P' := fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
        lkSfCtxMem ctxRaw st hooks mR fu lE pC m)
      (fun _ hc => ⟨0#64, 0#64, 0#32, 0#32, hc⟩) t1
    dsimp only [ExtFrame, SfDeclStepExtFrame]; fperm t2
  have hKeptIn2 : ∀ bp ∈ kept2, bp.2 = opsRaw ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE := by
    intro bp hbp
    simp only [kept2, List.mem_cons] at hbp
    rcases hbp with rfl | rfl | hmem
    · exact Or.inl rfl
    · refine Or.inr fun mE hE => sep_mem_of_left (by
        dsimp only [ExtFrame, SfDeclStepExtFrame] at hE
        fperm hE : ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
          lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
          (StInitMem st rt pool envPtr ⋆ sfScratchPad 40#64 ctxRaw ⋆
           sfScratchPad 56#64 opsRaw ⋆ RoFrame)) mE)
        fun _ ⟨_, _, _, _, hc⟩ => region_mem_base (by decide) (lkSfCtxMem_to_region hc)
    · rcases hKeptSt bp hmem with hStEq | hRoIn
      · refine Or.inr fun mE hE => by
          rw [hStEq]
          exact sep_mem_of_left (by
            dsimp only [ExtFrame, SfDeclStepExtFrame] at hE
            fperm hE : (StInitMem st rt pool envPtr ⋆
              ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
                lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
               sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame)) mE)
            fun _ hS =>
              let ⟨Rs, hRs⟩ := hStHdr hS
              sep_mem_of_left (by fperm hRs : (cell64 st rt ⋆
                (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆ Rs)) _)
                (fun _ => cell64_mem_base)
      · exact Or.inr fun mE hE => sep_mem_of_left (by
          dsimp only [ExtFrame, SfDeclStepExtFrame] at hE
          fperm hE : (RoFrame ⋆
            (StInitMem st rt pool envPtr ⋆
             (fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
               lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
             sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw)) mE) hRoIn
  have hLive3 : SfLiveEnvMem (lkConcreteHeapDen rt) H0 envPtr lkenv m3 := by
    obtain ⟨Fds, hStd⟩ := sfLiveEnvCore_ext_to_std (P :=
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ ExtFrame ⋆ F0)
      (by dsimp only [SfLiveEnvCore, lkConcreteHeapDenExt, lkConcreteHeapDen]; fperm hExt3)
    exact ⟨(lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ ExtFrame ⋆ F0) ⋆ Fds,
      by dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hStd ⊢; fperm hStd⟩
  have hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H0 m3 :=
    ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, sfLiveEnvMem_to_heapInv hLive3, hLive3⟩
  have hRoM : SfAdOpsRoMatch ro pChk pES pIP pDE pAI := ⟨hA, hB, hC, hD, hE⟩
  obtain ⟨den, addrs, h0a, h1a, h2a, h3a, h4a, h5a, hDen3, hDenOut, hStepF⟩ :=
    hProv budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
      Roots RoFrame F0 kept2 m3 hRoM hInv3 hSup hPol hDecl hRootDecl hOwn3 hKeptIn2 hExt3
  have hWpAd := addDeclStep_castB_sound hΨm hcs hInv3.2.1 hInv3.2.2.1 hPol.1 hStepF hDen3
    (hk3 m3 hm3Rm)
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m3 hWpAd
  rintro ⟨rc, ⟨⟩⟩ m4 ⟨h4, hOut4⟩
  by_cases hrc : rc = 0#32
  · subst hrc
    obtain ⟨budSub', bud', lkenv', env', oc', hDen4, hOutC⟩ := hOut4 rfl
    obtain ⟨H4, F4, hLe4, hOwn4, hAll4⟩ := hDenOut lkenv' m4 hDen4
    have hOwnOp4 : sfScratchOwn rt 56#64 opsRaw m4 := hOwn4 (56#64, opsRaw) List.mem_cons_self
    have hOwnK4 : SfScratchOwned (sfScratchOwn rt) ((40#64, ctxRaw) :: kept) m4 :=
      fun bp hbp => hOwn4 bp (List.mem_cons_of_mem _ hbp)
    have hm4Op : (LkLiveHeapExtCore rt H4 ⋆ region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
        (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆ lkEnvLiveMem H4 envPtr lkenv' ⋆
         StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m4 := by
      dsimp only [SfLiveEnvCore, lkConcreteHeapDenExt, lkConcreteHeapDen, ExtFrame,
        SfDeclStepExtFrame] at hAll4
      have t1 : ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
            lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
          (LkLiveHeapExtCore rt H4 ⋆ region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
           sfScratchPad 40#64 ctxRaw ⋆ lkEnvLiveMem H4 envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m4 := by fperm hAll4
      have t2 := sep_mono (P' := region ctxRaw 40)
        (fun _ ⟨_, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1
      fperm t2
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 56#64) (by decide) hop hm4Op hOwnOp4 hOwnK4
        (fun bp hbp => (hNeOp bp hbp).symm) h4)
      fun () m5 ⟨h5, hm5, hOwn5⟩ => ?_
    have hOwnCx5 : sfScratchOwn rt 40#64 ctxRaw m5 := hOwn5 (40#64, ctxRaw) List.mem_cons_self
    have hOwnK5 : SfScratchOwned (sfScratchOwn rt) kept m5 :=
      fun bp hbp => hOwn5 bp (List.mem_cons_of_mem _ hbp)
    have hm5Cx : (LkLiveHeapExtCore rt H4 ⋆ region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
        (lkEnvLiveMem H4 envPtr lkenv' ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m5 := by
      fperm hm5
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 40#64) (by decide) hcx hm5Cx hOwnCx5 hOwnK5
        (fun bp hbp => (hNeCx bp hbp).symm) h5)
      fun () m6 ⟨h6, hm6, hOwn6⟩ => ?_
    have hCore6 : (SfLiveEnvCore (lkConcreteHeapDenExt rt) H4 envPtr lkenv' ⋆
        StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4) m6 := by
      dsimp only [SfLiveEnvCore, lkConcreteHeapDenExt, lkConcreteHeapDen]; fperm hm6
    have hLive6 : SfLiveEnvMem (lkConcreteHeapDen rt) H4 envPtr lkenv' m6 := by
      obtain ⟨Fds, hStd⟩ := sfLiveEnvCore_ext_to_std
        (P := StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4) (by fperm hCore6)
      exact ⟨(StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4) ⋆ Fds, by
        dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hStd ⊢; fperm hStd⟩
    have hLeEmpty : Spec.VEnv.empty.LE env' :=
      ⟨fun n ci h => hOutC.2.2.2.1.1 n ci (hInv.2.2.2.1.1 n ci h),
       fun df h => hOutC.2.2.2.1.2 df (hInv.2.2.2.1.2 df h)⟩
    have hInv6 : SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H4 m6 :=
      ⟨hOutC.1, hOutC.2.1, hOutC.2.2.1, hLeEmpty, sfLiveEnvMem_to_heapInv hLive6, hLive6⟩
    exact ⟨h6, fun _ => ⟨budSub', bud', oc', lkenv', env', H4, F4, hInv6, hCore6, hOwn6,
      hLe4, hOutC.2.2.2.1, hOutC⟩⟩
  · refine hMh.free_mono _ _ _ _ _ _ h4 fun () _ h5 =>
      hMh.free_mono _ _ _ _ _ _ h5 fun () m6 h6 => hErr rc m6 hrc h6

/-- Freeing-safe `SfLiveEnvCore (lkConcreteHeapDenExt rt)` loop-step soundness predicate
(exact `LkLiveHeapExtCore` sibling of `UnivPolicyEnforceWpAll.SfLoopStepSoundCastBStep`, ZERO
`SfTcStateFrameOk`!). -/
@[expose] def SfLoopStepSoundCastBStepExt (CanonAxOk : LkAxiomVal → Prop)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (KeepFrame KeepMeta : Mem 64 → Prop)
    (S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool st envPtr declsPtr hooks : BitVec 64) : Prop :=
  ∀ (idx : Nat) (p : BitVec 64) (ps : List (BitVec 64)) (d : LkDecl) (ds : List LkDecl)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap)
    (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
    SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H m →
    SfSupportedDecl d →
    SfDeclPolicyOn CanonAxOk env lkenv d →
    SfDeclsLiveIn (p :: ps) (d :: ds) H →
    KeepMeta m →
    (SfLiveEnvCore (lkConcreteHeapDenExt rt) H envPtr lkenv ⋆
     StInitMem st rt pool envPtr ⋆
     SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
     KeepFrame ⋆ F_used) m →
    lkCps S_declIn (rt, pool, st, p, 1#32, hooks, ()) Q m →
    lkCps S_declOut (rt, pool, st, p, 1#32, hooks, ()) (fun (rc, ()) m' =>
      Q (rc, ()) m' ∧
      (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_used' : Mem 64 → Prop),
          SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
          KeepMeta m' ∧
          env.LE env' ∧
          DeclAddOutcomeCastB budSub bud lkenv env oc d budSub' bud' lkenv' env' oc' ∧
          SfDeclsLiveIn ps ds H' ∧
          (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆
           SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
           KeepFrame ⋆ F_used') m')) m

/-- Directly instantiates `SfLoopStepSoundCastBStepExt` from
`lkSfCheckDeclHooksSpec_castB_sound_bounded_ext` (ZERO `SfTcStateFrameOk`!). -/
theorem sfLoopStepSoundCastBStepExt_of_checkDeclHooks_ext {CanonAxOk : LkAxiomVal → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {KeepFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mK, KeepFrame mK → bp.2 ∈ mK)
    (hProv : ∀ d, SfSupportedDecl d →
      SfAddDeclStepProviderCastBExt Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
        (sfScratchOwn rt) d) :
    SfLoopStepSoundCastBStepExt CanonAxOk StInitMem KeepFrame
      (SfScratchOwned (sfScratchOwn rt) kept)
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec Γext Ψ ro))
      rt pool st envPtr declsPtr hooks := by
  intro idx p ps d ds budSub bud oc lkenv env H F_used m Q hInv hSup hPol hLive hOwn hMem hPre
  let Roots : BitVec 64 → Prop := fun q => q ∈ p :: ps
  have hStep := lkSfCheckDeclHooksSpec_castB_sound_bounded_ext hΨm hcs hStHdr
    (RoFrame := SfDeclsArrayMem declsPtr idx (p :: ps) ⋆ KeepFrame) (F0 := F_used) (Roots := Roots)
    (fun bp hbp => by
      rcases hKeptSt bp hbp with hSt | hK
      · exact Or.inl hSt
      · exact Or.inr fun mR hR => sep_mem_of_left (by fperm hR :
          (KeepFrame ⋆ SfDeclsArrayMem declsPtr idx (p :: ps)) mR) hK)
    hInv hSup (sfDeclPolicyOn_to_phase1 hPol) (sfDeclsLiveIn_head hLive) List.mem_cons_self
    hOwn (by fperm hMem) (hProv d hSup) hPre
  refine lkSfCheckDeclHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (lkAddDeclFullBodySpec_mono Γext Ψ ro) _ _ _ _ _ _ hStep
    fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩ => ⟨hq, fun hrc => ?_⟩
  obtain ⟨budSub', bud', oc', lkenv', env', H', F', hInv', hMem', hOwn', hLe, hEnvLe, hOut⟩ :=
    hok hrc
  have hLiveTail : SfDeclsLiveIn ps ds H' :=
    sfDeclsLiveIn_tail_mono_on hLive hLe
  have hArrSplit : (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
      StInitMem st rt pool envPtr ⋆ SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
      KeepFrame ⋆ (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F')) m' := by
    have t1 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
        (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
         StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F')) m' := by fperm hMem'
    have t2 := sep_mono
      (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
        SfDeclsArrayMem declsPtr (idx + 1) ps)
      (fun _ hA => sfDeclsArrayMem_cons_split hA) t1
    fperm t2
  exact ⟨budSub', bud', oc', lkenv', env', H', cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F',
    hInv', hOwn', hEnvLe, hOut, hLiveTail, hArrSplit⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkAddDeclIndFull_addIndSpec
#assert_std3 lkAddDeclIndFull_addIndSpec_mono
#assert_std3 lkAddDeclIndFullEnv_unwrap_add_inductive
#assert_std3 lkPhase1PostGuardsSpec
#assert_std3 lkAddDeclIndFullEnv_phase1_guards_discharge
#assert_std3 SfInd6CbSoundOps
#assert_std3 sfInd6CbSoundOps_of_conforms
#assert_std3 SfIndPhase1CompiledBridge
#assert_std3 addIndFaithfulB_of_compiled_env_add_inductive
#assert_std3 indNestedSpecRefinesB_of_compiled
#assert_std3 sfAddIndSnap_induct_half_of_compiled
#assert_std3 SfAddDeclStepProviderCastBExt
#assert_std3 sfAddDeclStepProviderCastBExt_of_induct_ext
#assert_std3 lkSfCheckDeclHooksSpec_castB_sound_bounded_ext
#assert_std3 SfLoopStepSoundCastBStepExt
#assert_std3 sfLoopStepSoundCastBStepExt_of_checkDeclHooks_ext

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
