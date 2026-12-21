/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Late Inductive Loop Semantics Base (`SingleFile/UnivIndLoopsSemLateBase`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
foundational shard for discharging the `ok = true` heap-denotation semantic invariants of late
inductive commit stages `8`, `9`, `10`, `11`, and `12` (`declare_inductive_types`,
`declare_constructors`, `mk_rec_infos`, `declare_recursors`, `check_recursors`):

1. **Exact `lkIndPreK` Unwrap & Enter Lemmas for `lkEnvCertSpecs` & `lkIndWp4CertSpecs`**:
   - Generic `lkIndPreK_unwrap_envCert_late` / `lkIndPreK_enter_envCert_late` extracting any
     `lkEnvCertSpecs` entry directly from `lkIndPreK k Γext Ψ ro` (`k ≤ 39`, arbitrary `Γext`,
     `Ψ`, `ro`),
   - Direct unwrappers for `lk_env_add_const` (at `k = 15`), `lk_env_contains` (`k ∈ {30, 33, 38}`),
     `lk_cval_mk`, `lk_induct_val_mk`, `lk_induct_val_finish`, `lk_ctor_val_mk`,
     `lk_ctor_val_set_unsafe`, `lk_rec_val_mk`, `lk_rec_val_finish`, `lk_rec_rule_mk`,
     `lk_cinfo_mk_induct`, `lk_cinfo_mk_ctor`, `lk_cinfo_mk_rec`, plus `lkIndWp4CertSpecs` helpers
     (`lk_ind_all_names_list`, `lk_ind_vec_to_list`, `lk_ind_objvec_push_borrowed`,
     `lk_ind_get_rec_lparams`, `lk_ind_get_rec_levels`).
2. **Pure `LkEnv` Incremental-Extension & Domain-Closure Algebra**:
   - `LkEnvExtends`, `lkEnvExtends_refl`, `lkEnvExtends_trans`, `lkEnv_addConst_facts`,
   - `LkIndAddedDomain`, `lkIndAddedDomain_refl`, `lkIndAddedDomain_addConst`,
     `lkIndAddedDomain_to_domainClosed` (deriving `AddInductDomainClosed` directly from sequential
     Stage 8/9/11 `LkEnv.addConst` additions!).
3. **Compiled `lk_ind_objvec_push_*` & `add_const_tracked` Semantic Step Theorems**:
   - `lkIndObjVecPushOwned_ok_step`, `lkIndObjVecPushBorrowed_ok_step`,
   - `sfInd_addConstTracked_sem_step`: walks compiled `lean__add_inductive_fn__add_const_tracked`
     at `lkIndPreK k` (`k ∈ {30, 33, 38}`), unwrapping `lk_env_add_const` (`lkEnvInsertCoreSpec`
     with `allowOw = 0#32`) and `lk_ind_objvec_push_borrowed` (`self + 240/248`).
4. **Structured Late-Stage Heap-Denotation State Predicates (Stages `7`–`12`)**:
   - `lkIndStage8Flags`, `lkIndStage11RecFlags`, `LkIndStage7Core`, `LkIndStage8Entry`,
     `LkIndStage9Entry`, `LkIndStage10RecLayout`, `LkIndStage11Entry`, `LkIndTrackedNamesState`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
  (lkCps lkCps_mono SpecMono lkQuotBuildCertSpecs lkQuotDeclDepsSpecs
   lkQuotBuildCertMod_checkAcyclicTrie lkQuotBuildCertSpecs_sigs
   lkIncSpec_mono lkDecCoreSpec_mono trExprS_mono_env)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase (lkInductDeclaredNames)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndLoopsSemLateBase leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty4" => ([i64, i64, i64, i64] : List Ty)
local notation "ty5" => ([i64, i64, i64, i64, i64] : List Ty)
local notation "ty6" => ([i64, i64, i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)

private theorem not_mem_of_any_false_s8 {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} (h : (xs.any fun x => x == a) = false) : a ∉ xs := by
  intro hm
  have h1 : (xs.any fun x => x == a) = true := List.any_eq_true.mpr ⟨a, hm, by simp⟩
  rw [h] at h1; cases h1

private theorem list_not_mem_fn_of_any_false_s8 {fs : List Fn} {nm : Sym}
    (h : (fs.any fun g => g.name == nm) = false) : nm ∉ fs.map Fn.name := by
  intro hm; rcases List.mem_map.mp hm with ⟨g, hg, hgn⟩
  have h1 : (fs.any fun g => g.name == nm) = true :=
    List.any_eq_true.mpr ⟨g, hg, by simp [hgn]⟩
  rw [h] at h1; cases h1

private theorem list_mem_fn_of_any_true_s8 {fs : List Fn} {nm : Sym}
    (h : (fs.any fun g => g.name == nm) = true) : nm ∈ fs.map Fn.name := by
  rcases List.any_eq_true.mp h with ⟨g, hg, hgn⟩
  exact List.mem_map.mpr ⟨g, hg, by simpa using hgn⟩

private theorem ofTable_notin_s8 {specs : List SpecEntry} {f : Sym} {as bs xs m Q X}
    (hni : (specs.any fun s => s.name == f) = false)
    (h : Env.ofTable specs f as bs xs m Q X) : False := by
  induction specs with
  | nil => exact h
  | cons s rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hni
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h2⟩
    · exact hni.1 heq
    · exact ih hni.2 h2

private theorem ofTable_extract_s8 {specs : List SpecEntry} (hnd : (specs.map SpecEntry.name).Nodup)
    {e : SpecEntry} (hm : e ∈ specs) {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : Env.ofTable specs e.name e.as e.rs xs m Q X) : e.eff xs m Q X := by
  induction specs with
  | nil => cases hm
  | cons s rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hrest
    · rcases h with ⟨_, hc⟩ | ⟨hne, _⟩
      · exact hc
      · exact False.elim (hne ⟨rfl, rfl, rfl⟩)
    · rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h2⟩
      · exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem hrest))
      · exact ih hnd.2 hrest h2

private theorem ofTable_enter_s8 {specs : List SpecEntry} (hnd : (specs.map SpecEntry.name).Nodup)
    {e : SpecEntry} (hm : e ∈ specs) {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : e.eff xs m Q X) : Env.ofTable specs e.name e.as e.rs xs m Q X := by
  induction specs with
  | nil => cases hm
  | cons s rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩
    · exact Or.inr ⟨fun ⟨heq, _, _⟩ => hnd.1 (heq ▸ List.mem_map_of_mem hrest), ih hnd.2 hrest⟩

private theorem nodup_of_sigs_s8 {M : LeanQbe.T.Module} {specs : List SpecEntry}
    (hAc : M.checkAcyclicTrie = true) (hsig : specs.map SpecEntry.sig = M.fns.map Fn.sig) :
    (specs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie hAc
    (by have h := congrArg (List.map Prod.fst) hsig
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem lkIndSteps_take_names_s8 (Ψ : CodeSpecEnv) (t : Nat) :
    ((lkIndSteps Ψ).take t).map (·.fn.name) =
      ((lkIndDecl6_fns ++ lkIndRem37_fns).take t).map Fn.name := by
  have hall : (lkIndSteps Ψ).map (·.fn.name) = (lkIndDecl6_fns ++ lkIndRem37_fns).map Fn.name := by
    change (lkIndSteps Ψ).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
    rw [← List.map_map]; rfl
  rw [List.map_take, hall, ← List.map_take]

private theorem lkEnvTable_mem_envCert_s8 {e : SpecEntry} (h : e ∈ lkEnvTableFullSpecs) :
    e ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem lkEnvDecl_mem_envCert_s8 {e : SpecEntry} (h : e ∈ lkEnvDeclFullSpecs) :
    e ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h)))

private theorem lkIndWp3_mem_w4_s8 {e : SpecEntry} (h : e ∈ lkIndWpOwnSpecs) :
    e ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem lkIndObjVecPushOwnedSpec_mono_s8 : SpecMono lkIndObjVecPushOwnedSpec := by
  rintro ⟨rt, v, o, ⟨⟩⟩ m Q1 Q2 _ _ ⟨data, sz, cap, R, hm, hbr⟩ himp
  refine ⟨data, sz, cap, R, hm, ?_⟩
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc] at hbr ⊢
    dsimp only at hbr ⊢
    let ncap := if cap = 0#64 then 8#64 else cap <<< (1 : BitVec 64)
    by_cases hov : ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true
    · rw [ite_eq_left hov] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ hq => himp _ _ hq
    · rw [ite_eq_right hov] at hbr ⊢
      have hA : ∀ (raw : BitVec 64) (m1 : Mem 64),
          (if raw = 0#64 then lkCps lkDecCoreSpec (rt, o, ()) (fun _ m2 => Q1 (0#32, ()) m2) m1
           else ∃ (old : BitVec 64) (R1 : Mem 64 → Prop),
             (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m1 ∧
             ∀ m2, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆
               cell64 (raw + sz * 8#64) o ⋆ R1) m2 → Q1 (1#32, ()) m2) →
          (if raw = 0#64 then lkCps lkDecCoreSpec (rt, o, ()) (fun _ m2 => Q2 (0#32, ()) m2) m1
           else ∃ (old : BitVec 64) (R1 : Mem 64 → Prop),
             (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m1 ∧
             ∀ m2, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆
               cell64 (raw + sz * 8#64) o ⋆ R1) m2 → Q2 (1#32, ()) m2) := by
        intro raw m1 ha
        by_cases hr0 : raw = 0#64
        · rw [ite_eq_left hr0] at ha ⊢
          exact lkCps_mono lkDecCoreSpec_mono ha fun _ _ hq => himp _ _ hq
        · rw [ite_eq_right hr0] at ha ⊢
          rcases ha with ⟨old, R1, hm1, hk⟩
          exact ⟨old, R1, hm1, fun m2 hm2 => himp _ _ (hk m2 hm2)⟩
      by_cases hd0 : data = 0#64
      · rw [ite_eq_left hd0] at hbr ⊢
        exact lkCps_mono c0MheapMallocSpec_mono hbr fun ⟨raw, ⟨⟩⟩ m1 ha => hA raw m1 ha
      · rw [ite_eq_right hd0] at hbr ⊢
        exact lkCps_mono c0MheapReallocSpec_mono hbr fun ⟨raw, ⟨⟩⟩ m1 ha => hA raw m1 ha
  · rw [ite_eq_right hsc] at hbr ⊢
    rcases hbr with ⟨old, R1, hm1, hk⟩
    exact ⟨old, R1, hm1, fun m1 hm2 => himp _ _ (hk m1 hm2)⟩

private theorem lkIndObjVecPushBorrowedSpec_mono_s8 : SpecMono lkIndObjVecPushBorrowedSpec :=
  fun _ _ _ _ _ _ h himp =>
    lkCps_mono lkIncSpec_mono h fun () _ h2 =>
      lkCps_mono lkIndObjVecPushOwnedSpec_mono_s8 h2 himp

private theorem lkIndObjVecMem_sz_agree_s8 {v d1 s1 c1 d2 s2 c2 : BitVec 64}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (lkIndObjVecMem v d1 s1 c1 ⋆ R1) m)
    (h2 : (lkIndObjVecMem v d2 s2 c2 ⋆ R2) m) :
    d1 = d2 ∧ s1 = s2 ∧ c1 = c2 := by
  dsimp only [lkIndObjVecMem] at h1 h2
  refine ⟨sfLoopCell64_agree (R1 := cell64 (v + 8#64) s1 ⋆ cell64 (v + 16#64) c1 ⋆ R1)
            (R2 := cell64 (v + 8#64) s2 ⋆ cell64 (v + 16#64) c2 ⋆ R2)
            (by fperm h1) (by fperm h2),
          sfLoopCell64_agree (R1 := cell64 v d1 ⋆ cell64 (v + 16#64) c1 ⋆ R1)
            (R2 := cell64 v d2 ⋆ cell64 (v + 16#64) c2 ⋆ R2)
            (by fperm h1) (by fperm h2),
          sfLoopCell64_agree (R1 := cell64 v d1 ⋆ cell64 (v + 8#64) s1 ⋆ R1)
            (R2 := cell64 v d2 ⋆ cell64 (v + 8#64) s2 ⋆ R2)
            (by fperm h1) (by fperm h2)⟩

public section

/-! ## 1. Exact `lkIndPreK` Unwrap & Enter Lemmas (`lkEnvCertSpecs` & `lkIndWp4CertSpecs`) -/

/-- Generic unwrap of any `lkEnvCertSpecs` entry (`lkEnvTableFullSpecs`, `lkEnvDeclFullSpecs`, etc.)
from `lkIndPreK k Γext Ψ ro` when `e.name` is strictly outside `take k`, `lkIndOwnNames`,
`lkIndWp4CertMod`, and the non-`EnvCert` base tables (`Core`, `LocalCtx`, `Quot`). -/
theorem lkIndPreK_unwrap_envCert_late {k : Nat} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {e : SpecEntry}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hniW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = false)
    (hniCore : (lkCoreFullCertSpecs.any fun s => s.name == e.name) = false)
    (hniLctx : (lkLocalCtxValidateCertSpecs.any fun s => s.name == e.name) = false)
    (hQuot : (lkQuotBuildCertSpecs.any fun s => s.name == e.name) = false ∨
      e ∈ lkQuotBuildCertSpecs)
    (hniW4S : (lkIndWp4CertSpecs.any fun s => s.name == e.name) = false)
    (hInFull : (lkAddDeclIndFullFns.any fun g => g.name == e.name) = true)
    (hInEnv : e ∈ lkEnvCertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs}
    (h : lkIndPreK k Γext Ψ ro e.name e.as e.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post e.rs, e.eff xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  have hniK' : e.name ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_s8]; exact list_not_mem_fn_of_any_false_s8 hniK
  dsimp only [lkIndPreK] at h
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniK'] at h
  dsimp only [lkIndBaseEnv] at h
  rw [ite_eq_right (not_mem_of_any_false_s8 hniOwn),
    ite_eq_right (list_not_mem_fn_of_any_false_s8 hniW4)] at h
  rcases h with ⟨Q1, hB0, hQ1⟩
  rcases hB0 with hc | he | hl | hq | ha | hi | ⟨hniF, _⟩
  · exact False.elim (ofTable_notin_s8 hniCore hc)
  · refine ⟨Q1, ofTable_extract_s8
      (nodup_of_sigs_s8 lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
      (List.mem_append_left _ hInEnv) he, hQ1⟩
  · exact False.elim (ofTable_notin_s8 hniLctx hl)
  · rcases hQuot with hniQ | hInQ
    · exact False.elim (ofTable_notin_s8 hniQ hq)
    · refine ⟨Q1, ofTable_extract_s8
        (nodup_of_sigs_s8 lkQuotBuildCertMod_checkAcyclicTrie lkQuotBuildCertSpecs_sigs)
        hInQ hq, hQ1⟩
  · refine ⟨Q1, ofTable_extract_s8
      (nodup_of_sigs_s8 lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
      (List.mem_append_left _ (List.mem_append_left _ hInEnv)) ha, hQ1⟩
  · exact False.elim (ofTable_notin_s8 hniW4S hi)
  · exact False.elim (hniF (list_mem_fn_of_any_true_s8 hInFull))

/-- Generic enter of any `lkEnvCertSpecs` entry into `lkIndPreK k Γext Ψ ro` via
`lkStd3CleanFlagsCertEnv`. -/
theorem lkIndPreK_enter_envCert_late {k : Nat} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {e : SpecEntry}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hniW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = false)
    (hInEnv : e ∈ lkEnvCertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : e.eff xs m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro e.name e.as e.rs xs m Q X := by
  have hniK' : e.name ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_s8]; exact list_not_mem_fn_of_any_false_s8 hniK
  dsimp only [lkIndPreK]
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniK']
  dsimp only [lkIndBaseEnv]
  rw [ite_eq_right (not_mem_of_any_false_s8 hniOwn),
    ite_eq_right (list_not_mem_fn_of_any_false_s8 hniW4)]
  refine ⟨Q, Or.inr (Or.inl ?_), fun _ _ hq => hq⟩
  exact ofTable_enter_s8
    (nodup_of_sigs_s8 lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
    (List.mem_append_left _ hInEnv) h

/-- Exact unwrap of `"lk_env_add_const"` at `lkIndPreK 15` (used inside `add_const_tracked`) to
`lkEnvInsertCoreSpec (rt, pool, env, ci, 0#32, ())`. -/
theorem lkIndPre15_unwrap_env_add_const {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool env ci : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkIndPreK 15 Γext Ψ ro "lk_env_add_const" ty4 [i32]
      (rt, pool, env, ci, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32],
      lkEnvInsertCoreSpec (rt, pool, env, ci, 0#32, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_envCert_late
    (e := ⟨"lk_env_add_const", ty4, [i32],
      fun (rt, pool, env, ci, ()) m Q X => lkEnvInsertCoreSpec (rt, pool, env, ci, 0#32, ()) m Q X,
      false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by t_kernel_rfl) (Or.inl (by t_kernel_rfl)) (by t_kernel_rfl) (by t_kernel_rfl)
    (lkEnvTable_mem_envCert_s8 (List.mem_of_getElem? (i := 20) rfl)) h

/-- Exact enter of `"lk_env_add_const"` into `lkIndPreK 15`. -/
theorem lkIndPre15_enter_env_add_const {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool env ci : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkEnvInsertCoreSpec (rt, pool, env, ci, 0#32, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 15 Γext Ψ ro "lk_env_add_const" ty4 [i32] (rt, pool, env, ci, ()) m Q X :=
  lkIndPreK_enter_envCert_late
    (e := ⟨"lk_env_add_const", ty4, [i32],
      fun (rt, pool, env, ci, ()) m Q X => lkEnvInsertCoreSpec (rt, pool, env, ci, 0#32, ()) m Q X,
      false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (lkEnvTable_mem_envCert_s8 (List.mem_of_getElem? (i := 20) rfl)) h

/-- Exact unwrap of `"lk_env_contains"` at `lkIndPreK k` (`k ∈ {30, 33, 38}`). -/
theorem lkIndPreK_unwrap_env_contains {k : Nat} (hk : k = 30 ∨ k = 33 ∨ k = 38)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {pool env nm : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkIndPreK k Γext Ψ ro "lk_env_contains" ty3 [i32]
      (pool, env, nm, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32], lkEnvContainsSpec (pool, env, nm, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rcases hk with rfl | rfl | rfl <;>
    exact lkIndPreK_unwrap_envCert_late
      (e := ⟨"lk_env_contains", ty3, [i32], lkEnvContainsSpec, false⟩)
      (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
      (by t_kernel_rfl) (Or.inl (by t_kernel_rfl)) (by t_kernel_rfl) (by t_kernel_rfl)
      (lkEnvTable_mem_envCert_s8 (List.mem_of_getElem? (i := 11) rfl)) h

/-- Exact unwrap of `"lk_cval_mk"` at `lkIndPreK k` (`k ∈ {30, 33, 38}`). -/
theorem lkIndPreK_unwrap_cval_mk {k : Nat} (hk : k = 30 ∨ k = 33 ∨ k = 38)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt nm lps ty : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK k Γext Ψ ro "lk_cval_mk" ty4 ty1
      (rt, nm, lps, ty, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkCvalMkSpec (rt, nm, lps, ty, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rcases hk with rfl | rfl | rfl <;>
    exact lkIndPreK_unwrap_envCert_late
      (e := ⟨"lk_cval_mk", ty4, ty1, lkCvalMkSpec, false⟩)
      (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
      (by t_kernel_rfl)
      (Or.inr (List.mem_append_left _ (List.mem_append_right _
        (List.mem_of_getElem? (i := 0) rfl))))
      (by t_kernel_rfl) (by t_kernel_rfl)
      (lkEnvDecl_mem_envCert_s8 (List.mem_of_getElem? (i := 9) rfl)) h

/-- Exact unwrap of `"lk_induct_val_mk"` at `lkIndPreK 30`. -/
theorem lkIndPre30_unwrap_induct_val_mk {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt cv np ni all ctors : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 30 Γext Ψ ro "lk_induct_val_mk" ty6 ty1
      (rt, cv, np, ni, all, ctors, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1,
      lkInductValMkSpec (rt, cv, np, ni, all, ctors, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_envCert_late
    (e := ⟨"lk_induct_val_mk", ty6, ty1, lkInductValMkSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by t_kernel_rfl) (Or.inl (by t_kernel_rfl)) (by t_kernel_rfl) (by t_kernel_rfl)
    (lkEnvDecl_mem_envCert_s8 (List.mem_of_getElem? (i := 29) rfl)) h

/-- Exact unwrap of `"lk_induct_val_finish"` at `lkIndPreK 30`. -/
theorem lkIndPre30_unwrap_induct_val_finish {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt o nn : BitVec 64} {fl : BitVec 32} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 30 Γext Ψ ro "lk_induct_val_finish" [i64, i64, i64, i32] ty1
      (rt, o, nn, fl, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1,
      lkInductValFinishSpec (rt, o, nn, fl, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_envCert_late
    (e := ⟨"lk_induct_val_finish", [i64, i64, i64, i32], ty1, lkInductValFinishSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by t_kernel_rfl) (Or.inl (by t_kernel_rfl)) (by t_kernel_rfl) (by t_kernel_rfl)
    (lkEnvDecl_mem_envCert_s8 (List.mem_of_getElem? (i := 30) rfl)) h

/-- Exact unwrap of `"lk_ctor_val_mk"` at `lkIndPreK 33`. -/
theorem lkIndPre33_unwrap_ctor_val_mk {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt cv ind cidx np nf : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 33 Γext Ψ ro "lk_ctor_val_mk" ty6 ty1
      (rt, cv, ind, cidx, np, nf, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1,
      lkCtorValMkSpec (rt, cv, ind, cidx, np, nf, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_envCert_late
    (e := ⟨"lk_ctor_val_mk", ty6, ty1, lkCtorValMkSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by t_kernel_rfl) (Or.inl (by t_kernel_rfl)) (by t_kernel_rfl) (by t_kernel_rfl)
    (lkEnvDecl_mem_envCert_s8 (List.mem_of_getElem? (i := 43) rfl)) h

/-- Exact unwrap of `"lk_ctor_val_set_unsafe"` at `lkIndPreK 33`. -/
theorem lkIndPre33_unwrap_ctor_val_set_unsafe {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {o : BitVec 64} {isu : BitVec 32} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 33 Γext Ψ ro "lk_ctor_val_set_unsafe" [i64, i32] ty1
      (o, isu, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1,
      lkCtorValSetUnsafeSpec (o, isu, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_envCert_late
    (e := ⟨"lk_ctor_val_set_unsafe", [i64, i32], ty1, lkCtorValSetUnsafeSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by t_kernel_rfl) (Or.inl (by t_kernel_rfl)) (by t_kernel_rfl) (by t_kernel_rfl)
    (lkEnvDecl_mem_envCert_s8 (List.mem_of_getElem? (i := 44) rfl)) h

/-- Exact unwrap of `"lk_rec_val_mk"` at `lkIndPreK 38`. -/
theorem lkIndPre38_unwrap_rec_val_mk {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt cv all np ni nm : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 38 Γext Ψ ro "lk_rec_val_mk" ty6 ty1
      (rt, cv, all, np, ni, nm, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1,
      lkRecValMkSpec (rt, cv, all, np, ni, nm, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_envCert_late
    (e := ⟨"lk_rec_val_mk", ty6, ty1, lkRecValMkSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by t_kernel_rfl) (Or.inl (by t_kernel_rfl)) (by t_kernel_rfl) (by t_kernel_rfl)
    (lkEnvDecl_mem_envCert_s8 (List.mem_of_getElem? (i := 54) rfl)) h

/-- Exact unwrap of `"lk_rec_val_finish"` at `lkIndPreK 38`. -/
theorem lkIndPre38_unwrap_rec_val_finish {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt o nmin rules : BitVec 64} {fl : BitVec 32} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 38 Γext Ψ ro "lk_rec_val_finish" [i64, i64, i64, i64, i32] ty1
      (rt, o, nmin, rules, fl, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1,
      lkRecValFinishSpec (rt, o, nmin, rules, fl, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_envCert_late
    (e := ⟨"lk_rec_val_finish", [i64, i64, i64, i64, i32], ty1, lkRecValFinishSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by t_kernel_rfl) (Or.inl (by t_kernel_rfl)) (by t_kernel_rfl) (by t_kernel_rfl)
    (lkEnvDecl_mem_envCert_s8 (List.mem_of_getElem? (i := 55) rfl)) h

/-- Exact unwrap of `"lk_cinfo_mk_induct"` at `lkIndPreK 30`. -/
theorem lkIndPre30_unwrap_cinfo_mk_induct {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt v : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 30 Γext Ψ ro "lk_cinfo_mk_induct" ty2 ty1
      (rt, v, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkWrap1Spec 5 (rt, v, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_envCert_late
    (e := ⟨"lk_cinfo_mk_induct", ty2, ty1, lkWrap1Spec 5, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by t_kernel_rfl) (Or.inl (by t_kernel_rfl)) (by t_kernel_rfl) (by t_kernel_rfl)
    (lkEnvDecl_mem_envCert_s8 (List.mem_of_getElem? (i := 74) rfl)) h

/-- Exact unwrap of `"lk_cinfo_mk_ctor"` at `lkIndPreK 33`. -/
theorem lkIndPre33_unwrap_cinfo_mk_ctor {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt v : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 33 Γext Ψ ro "lk_cinfo_mk_ctor" ty2 ty1
      (rt, v, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkWrap1Spec 6 (rt, v, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_envCert_late
    (e := ⟨"lk_cinfo_mk_ctor", ty2, ty1, lkWrap1Spec 6, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by t_kernel_rfl) (Or.inl (by t_kernel_rfl)) (by t_kernel_rfl) (by t_kernel_rfl)
    (lkEnvDecl_mem_envCert_s8 (List.mem_of_getElem? (i := 75) rfl)) h

/-- Exact unwrap of `"lk_cinfo_mk_rec"` at `lkIndPreK 38`. -/
theorem lkIndPre38_unwrap_cinfo_mk_rec {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt v : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 38 Γext Ψ ro "lk_cinfo_mk_rec" ty2 ty1
      (rt, v, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkWrap1Spec 7 (rt, v, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_envCert_late
    (e := ⟨"lk_cinfo_mk_rec", ty2, ty1, lkWrap1Spec 7, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by t_kernel_rfl) (Or.inl (by t_kernel_rfl)) (by t_kernel_rfl) (by t_kernel_rfl)
    (lkEnvDecl_mem_envCert_s8 (List.mem_of_getElem? (i := 76) rfl)) h

/-- Exact unwrap of `"lk_ind_all_names_list"` at `lkIndPreK k` (`k ∈ {30, 38}`). -/
theorem lkIndPreK_unwrap_all_names_list {k : Nat} (hk : k = 30 ∨ k = 38)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK k Γext Ψ ro "lk_ind_all_names_list" ty1 ty1
      (st, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkIndAllNamesListSpec (st, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rcases hk with rfl | rfl <;>
    exact lkIndPreK_unwrap_w4_loops
      (e := ⟨"lk_ind_all_names_list", ty1, ty1, lkIndAllNamesListSpec, false⟩)
      (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
      (lkIndWp3_mem_w4_s8 (List.mem_of_getElem? (i := 19) rfl)) h

/-- Exact unwrap of `"lk_ind_vec_to_list"` at `lkIndPreK k` (`k ∈ {30, 38}`). -/
theorem lkIndPreK_unwrap_vec_to_list {k : Nat} (hk : k = 30 ∨ k = 38)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt items len : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK k Γext Ψ ro "lk_ind_vec_to_list" ty3 ty1
      (rt, items, len, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkIndVecToListSpec (rt, items, len, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rcases hk with rfl | rfl <;>
    exact lkIndPreK_unwrap_w4_loops
      (e := ⟨"lk_ind_vec_to_list", ty3, ty1, lkIndVecToListSpec, false⟩)
      (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
      (lkIndWp3_mem_w4_s8 (List.mem_of_getElem? (i := 3) rfl)) h

/-- Exact unwrap of `"lk_ind_get_rec_lparams"` at `lkIndPreK k` (`k ∈ {38, 39}`). -/
theorem lkIndPreK_unwrap_get_rec_lparams {k : Nat} (hk : k = 38 ∨ k = 39)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {self : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK k Γext Ψ ro "lk_ind_get_rec_lparams" ty1 ty1
      (self, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkIndGetRecLParamsSpec (self, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rcases hk with rfl | rfl <;>
    exact lkIndPreK_unwrap_w4_loops
      (e := ⟨"lk_ind_get_rec_lparams", ty1, ty1, lkIndGetRecLParamsSpec, false⟩)
      (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
      (lkIndWp3_mem_w4_s8 (List.mem_of_getElem? (i := 17) rfl)) h

/-- Exact unwrap of `"lk_ind_get_rec_levels"` at `lkIndPreK k` (`k ∈ {38, 39}`). -/
theorem lkIndPreK_unwrap_get_rec_levels {k : Nat} (hk : k = 38 ∨ k = 39)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {self : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK k Γext Ψ ro "lk_ind_get_rec_levels" ty1 ty1
      (self, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkIndGetRecLevelsSpec (self, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rcases hk with rfl | rfl <;>
    exact lkIndPreK_unwrap_w4_loops
      (e := ⟨"lk_ind_get_rec_levels", ty1, ty1, lkIndGetRecLevelsSpec, false⟩)
      (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
      (lkIndWp3_mem_w4_s8 (List.mem_of_getElem? (i := 16) rfl)) h

/-! ## 2. Pure `LkEnv` Incremental-Extension & Domain-Closure Algebra -/

/-- Monotone extension relation on `LkEnv` preserving `quotInit`, `trustLevel`, and all existing
constant definitions. -/
@[expose] def LkEnvExtends (e0 e1 : LkEnv) : Prop :=
  e1.quotInit = e0.quotInit ∧ e1.trustLevel = e0.trustLevel ∧
  ∀ nm ci, e0.find? nm = some ci → e1.find? nm = some ci

/-- Reflexivity of `LkEnvExtends`. -/
theorem lkEnvExtends_refl (e : LkEnv) : LkEnvExtends e e :=
  ⟨rfl, rfl, fun _ _ h => h⟩

/-- Transitivity of `LkEnvExtends`. -/
theorem lkEnvExtends_trans {e0 e1 e2 : LkEnv}
    (h01 : LkEnvExtends e0 e1) (h12 : LkEnvExtends e1 e2) : LkEnvExtends e0 e2 :=
  ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, fun nm ci h => h12.2.2 nm ci (h01.2.2 nm ci h)⟩

/-- Exact semantics of a successful `LkEnv.addConst` step: freshness, lookup of the newly added
constant, preservation of all other names, and `LkEnvExtends`. -/
theorem lkEnv_addConst_facts {e0 e1 : LkEnv} {ci : LkConstInfo}
    (h : e0.addConst ci = some e1) :
    e0.find? ci.name = none ∧
    LkEnvExtends e0 e1 ∧
    e1.find? ci.name = some ci ∧
    (∀ nm, nm ≠ ci.name → e1.find? nm = e0.find? nm) := by
  dsimp only [LkEnv.addConst, LkEnv.contains] at h
  cases hf : e0.find? ci.name with
  | some _ => simp only [hf, Option.isSome_some, ↓reduceIte, reduceCtorEq] at h
  | none =>
    simp only [hf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨rfl, ⟨rfl, rfl, ?_⟩, ?_, ?_⟩
    · intro nm c0 h0
      have hne : nm ≠ ci.name := fun heq => by rw [heq, hf] at h0; cases h0
      have hbeq : (ci.name == nm) = false := beq_false_of_ne (Ne.symm hne)
      simpa [LkEnv.find?, List.find?, hbeq] using h0
    · simp [LkEnv.find?, List.find?]
    · intro nm hne
      have hbeq : (ci.name == nm) = false := beq_false_of_ne (Ne.symm hne)
      simp [LkEnv.find?, List.find?, hbeq]

/-- Tracked incremental `LkEnv` extension recording the exact list of `(name, cinfo)` pairs added
since `e0`. -/
@[expose] def LkIndAddedDomain (e0 e1 : LkEnv) (added : List (LkName × LkConstInfo)) : Prop :=
  LkEnvExtends e0 e1 ∧
  (∀ nm ci, e1.find? nm = some ci → e0.find? nm = some ci ∨ (nm, ci) ∈ added) ∧
  (∀ p ∈ added, e1.find? p.1 = some p.2 ∧ p.2.name = p.1)

/-- Reflexivity of `LkIndAddedDomain` with `added = []`. -/
theorem lkIndAddedDomain_refl (e : LkEnv) : LkIndAddedDomain e e [] :=
  ⟨lkEnvExtends_refl e, fun _ _ h => Or.inl h, fun _ hm => False.elim (List.not_mem_nil hm)⟩

/-- Advancing `LkIndAddedDomain` across a single successful `LkEnv.addConst ci = some e2`. -/
theorem lkIndAddedDomain_addConst {e0 e1 e2 : LkEnv} {added : List (LkName × LkConstInfo)}
    {ci : LkConstInfo} (hd : LkIndAddedDomain e0 e1 added) (hadd : e1.addConst ci = some e2) :
    LkIndAddedDomain e0 e2 (added ++ [(ci.name, ci)]) := by
  obtain ⟨_, hext12, hself, hother⟩ := lkEnv_addConst_facts hadd
  refine ⟨lkEnvExtends_trans hd.1 hext12, ?_, ?_⟩
  · intro nm c h2
    by_cases heq : nm = ci.name
    · subst heq; rw [hself] at h2; cases h2
      exact Or.inr (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    · rw [hother nm heq] at h2
      rcases hd.2.1 nm c h2 with h0 | hmem
      · exact Or.inl h0
      · exact Or.inr (List.mem_append_left _ hmem)
  · intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨hf1, hnm1⟩ := hd.2.2 p h1
      exact ⟨hext12.2.2 p.1 p.2 hf1, hnm1⟩
    · rcases List.mem_singleton.mp h2 with rfl
      exact ⟨hself, rfl⟩

/-- Derives `AddInductDomainClosed e0 e1 tys` directly from `LkIndAddedDomain e0 e1 added` when
every tracked entry belongs to the inductive types, constructors, or recursors of `tys`. -/
theorem lkIndAddedDomain_to_domainClosed {e0 e1 : LkEnv} {added : List (LkName × LkConstInfo)}
    {tys : List LkInductiveType}
    (hd : LkIndAddedDomain e0 e1 added)
    (hCls : ∀ p ∈ added,
      ∃ (d : Nat) (lkIt : LkInductiveType),
        tys[d]? = some lkIt ∧
        ((p.1 = lkIt.name ∧ ∃ iv, p.2 = .inductInfo iv) ∨
         (∃ (cidx : Nat) (lkC : LkConstructor),
           lkIt.ctors[cidx]? = some lkC ∧ p.1 = lkC.name ∧ ∃ cv, p.2 = .ctorInfo cv) ∨
         (p.1 = vNameToLkName (lkNameToVName lkIt.name).mkRec ∧ ∃ rv, p.2 = .recInfo rv))) :
    AddInductDomainClosed e0 e1 tys := by
  intro nm ci hfind
  rcases hd.2.1 nm ci hfind with hold | hmem
  · exact Or.inl hold
  · exact Or.inr (hCls (nm, ci) hmem)

/-! ## 3. Compiled `lk_ind_objvec_push_*` & `add_const_tracked` Semantic Step Theorems -/

/-- Exact `rc ≠ 0#32` post-state step of `lkIndObjVecPushOwnedSpec`: pins `sz` from pre-state
`lkIndObjVecMem v data sz cap` and proves `rc = 1#32` with `sz + 1#64` and `cell64 (d' + sz * 8) o`
in the post-state! -/
theorem lkIndObjVecPushOwned_ok_step {rt v o data sz cap : BitVec 64}
    {Rp : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hPre : (lkIndObjVecMem v data sz cap ⋆ Rp) m)
    (h : lkIndObjVecPushOwnedSpec (rt, v, o, ()) m Q (fun _ _ _ _ => False)) :
    lkIndObjVecPushOwnedSpec (rt, v, o, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        (rc ≠ 0#32 → rc = 1#32 ∧
          ∃ data' cap' R1,
            (lkIndObjVecMem v data' (sz + 1#64) cap' ⋆ cell64 (data' + sz * 8#64) o ⋆ R1) m'))
      (fun _ _ _ _ => False) := by
  rcases h with ⟨d0, s0, c0, R0, hm0, hbr⟩
  obtain ⟨rfl, rfl, rfl⟩ := lkIndObjVecMem_sz_agree_s8 hPre hm0
  refine ⟨data, sz, cap, R0, hm0, ?_⟩
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc] at hbr ⊢
    dsimp only at hbr ⊢
    let ncap := if cap = 0#64 then 8#64 else cap <<< (1 : BitVec 64)
    by_cases hov : ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true
    · rw [ite_eq_left hov] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ hq =>
        ⟨hq, fun hne => absurd rfl hne⟩
    · rw [ite_eq_right hov] at hbr ⊢
      have hA : ∀ (raw : BitVec 64) (m1 : Mem 64),
          (if raw = 0#64 then lkCps lkDecCoreSpec (rt, o, ()) (fun _ m2 => Q (0#32, ()) m2) m1
           else ∃ (old : BitVec 64) (R1 : Mem 64 → Prop),
             (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m1 ∧
             ∀ m2, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆
               cell64 (raw + sz * 8#64) o ⋆ R1) m2 → Q (1#32, ()) m2) →
          (if raw = 0#64 then
            lkCps lkDecCoreSpec (rt, o, ())
              (fun _ m2 => Q (0#32, ()) m2 ∧
                (0#32 ≠ 0#32 → 0#32 = 1#32 ∧ ∃ data' cap' R1,
                  (lkIndObjVecMem v data' (sz + 1#64) cap' ⋆
                    cell64 (data' + sz * 8#64) o ⋆ R1) m2)) m1
           else ∃ (old : BitVec 64) (R1 : Mem 64 → Prop),
             (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m1 ∧
             ∀ m2, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆
               cell64 (raw + sz * 8#64) o ⋆ R1) m2 →
               Q (1#32, ()) m2 ∧
               (1#32 ≠ 0#32 → 1#32 = 1#32 ∧ ∃ data' cap' R1,
                 (lkIndObjVecMem v data' (sz + 1#64) cap' ⋆
                   cell64 (data' + sz * 8#64) o ⋆ R1) m2)) := by
        intro raw m1 ha
        by_cases hr0 : raw = 0#64
        · rw [ite_eq_left hr0] at ha ⊢
          exact lkCps_mono lkDecCoreSpec_mono ha fun _ _ hq => ⟨hq, fun hne => absurd rfl hne⟩
        · rw [ite_eq_right hr0] at ha ⊢
          rcases ha with ⟨old, R1, hm1, hk⟩
          exact ⟨old, R1, hm1, fun m2 hm2 => ⟨hk m2 hm2, fun _ => ⟨rfl, raw, ncap, R1, hm2⟩⟩⟩
      by_cases hd0 : data = 0#64
      · rw [ite_eq_left hd0] at hbr ⊢
        exact lkCps_mono c0MheapMallocSpec_mono hbr fun ⟨raw, ⟨⟩⟩ m1 ha => hA raw m1 ha
      · rw [ite_eq_right hd0] at hbr ⊢
        exact lkCps_mono c0MheapReallocSpec_mono hbr fun ⟨raw, ⟨⟩⟩ m1 ha => hA raw m1 ha
  · rw [ite_eq_right hsc] at hbr ⊢
    rcases hbr with ⟨old, R1, hm1, hk⟩
    exact ⟨old, R1, hm1, fun m1 hm2 => ⟨hk m1 hm2, fun _ => ⟨rfl, data, cap, R1, hm2⟩⟩⟩

/-- Exact `rc ≠ 0#32` post-state step of `lkIndObjVecPushBorrowedSpec` threading any `lkIncSpec`
preservation hook for `lkIndObjVecMem v data sz cap`. -/
theorem lkIndObjVecPushBorrowed_ok_step {rt v o data sz cap : BitVec 64}
    {m : Mem 64} {Q : Post [i32]}
    (hIncPres : ∀ K : Post [],
      lkCps lkIncSpec (o, ()) K m →
      lkCps lkIncSpec (o, ()) (fun () m1 => K () m1 ∧
        ∃ Rp, (lkIndObjVecMem v data sz cap ⋆ Rp) m1) m)
    (h : lkIndObjVecPushBorrowedSpec (rt, v, o, ()) m Q (fun _ _ _ _ => False)) :
    lkIndObjVecPushBorrowedSpec (rt, v, o, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        (rc ≠ 0#32 → rc = 1#32 ∧
          ∃ data' cap' R1,
            (lkIndObjVecMem v data' (sz + 1#64) cap' ⋆ cell64 (data' + sz * 8#64) o ⋆ R1) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkIndObjVecPushBorrowedSpec] at h ⊢
  refine lkCps_mono lkIncSpec_mono (hIncPres _ h) fun () m1 ⟨hPush, Rp, hVec⟩ => ?_
  exact lkIndObjVecPushOwned_ok_step hVec hPush

/-- **Compiled `add_const_tracked` Semantic Step (`sfInd_addConstTracked_sem_step`)**:
walks real compiled `lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__add_const_tracked"`
(`k ∈ {30, 33, 38}`), unwrapping `lkAddIndAddConstTrackedSpec` AND `lk_env_add_const` at
`lkIndPreK 15` (`lkEnvInsertCoreSpec` with `allowOw = 0#32`) AND `lkIndObjVecPushBorrowedSpec`!
Given a caller `hIns` strengthening `lkEnvInsertCoreSpec` and `hPush` threading semantic state
across `lkIndObjVecPushBorrowedSpec`, proves BOTH `ok = false → err ≠ 0#32` AND on `ok = true`:
`err = 0#32`, `lkenv.addConst ci = some lkenv'`, `PostEnv lkenv' m'`, AND the tracked-names vector
`self + 240#64` strictly grows `sz ↦ sz + 1#64` storing `nm` at slot `sz`! -/
theorem sfInd_addConstTracked_sem_step {k : Nat} (hk : k = 30 ∨ k = 33 ∨ k = 38)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self ciPtr nmPtr pool envPtr sz : BitVec 64}
    {lkenv : LkEnv} {ciVal : LkConstInfo}
    {PostMid PostEnd : LkEnv → Mem 64 → Prop} {m : Mem 64} {Q : Post tyExpV}
    (hPinPool : ∃ Rp, (cell64 (self + 8#64) pool ⋆ Rp) m)
    (hPinEnv : ∃ Re, (cell64 (self + 16#64) envPtr ⋆ Re) m)
    (hIns : ∀ K : Post [i32],
      lkEnvInsertCoreSpec (rt, pool, envPtr, ciPtr, 0#32, ()) m K (fun _ _ _ _ => False) →
      lkEnvInsertCoreSpec (rt, pool, envPtr, ciPtr, 0#32, ()) m
        (fun (rc, ()) m1 => K (rc, ()) m1 ∧
          (rc = 0#32 → ∃ lkenv', PostMid lkenv' m1 ∧ lkenv.addConst ciVal = some lkenv'))
        (fun _ _ _ _ => False))
    (hPush : ∀ {lkenv' m1} {K : Post [i32]},
      PostMid lkenv' m1 →
      lkIndObjVecPushBorrowedSpec (rt, self + 240#64, nmPtr, ()) m1 K (fun _ _ _ _ => False) →
      lkIndObjVecPushBorrowedSpec (rt, self + 240#64, nmPtr, ()) m1
        (fun (ok, ()) m2 => K (ok, ()) m2 ∧
          (ok ≠ 0#32 → PostEnd lkenv' m2 ∧
            ∃ data' cap' R1,
              (lkIndObjVecMem (self + 240#64) data' (sz + 1#64) cap' ⋆
                cell64 (data' + sz * 8#64) nmPtr ⋆ R1) m2))
        (fun _ _ _ _ => False))
    (hCall : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV
      (rt, self, ciPtr, nmPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV
      (rt, self, ciPtr, nmPtr, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
        (ok = false → err ≠ 0#32) ∧
        (ok = true → err = 0#32 ∧ ∃ lkenv' data' cap' R1,
          lkenv.addConst ciVal = some lkenv' ∧ PostEnd lkenv' m' ∧
          (lkIndObjVecMem (self + 240#64) data' (sz + 1#64) cap' ⋆
            cell64 (data' + sz * 8#64) nmPtr ⋆ R1) m'))
      (fun _ _ _ _ => False) := by
  obtain ⟨Q1, hSpec, hQ1⟩ := lkIndPreK_unwrap_add_const_tracked hk hCall
  refine lkIndPreK_enter_add_const_tracked hk ?_
  rcases hSpec with ⟨pool0, env0, R0, hm0, hAddCall⟩
  rcases hPinPool with ⟨Rp, hmP⟩
  rcases hPinEnv with ⟨Re, hmE⟩
  have hpEq : pool0 = pool := sfLoopCell64_agree (by fperm hm0) hmP
  have heEq : env0 = envPtr := sfLoopCell64_agree (by fperm hm0) hmE
  subst hpEq; subst heEq
  refine ⟨pool0, env0, R0, hm0, ?_⟩
  dsimp only [lkCps, Env.InductiveWp5.cSpec, Env.InductiveWp5.cCall] at hAddCall ⊢
  rcases hAddCall with ⟨K0, hAddRaw, hK0⟩
  obtain ⟨K1, hInsRaw, hK1⟩ := lkIndPre15_unwrap_env_add_const hAddRaw
  refine ⟨_, lkIndPre15_enter_env_add_const (hIns K1 hInsRaw), ?_⟩
  rintro ⟨rc, ⟨⟩⟩ m1 ⟨hk1, hrc0⟩
  have h1 := hK0 (rc, ()) m1 (hK1 (rc, ()) m1 hk1)
  by_cases hrc2 : rc = 2#32
  · rw [ite_eq_left hrc2] at h1 ⊢
    exact ⟨hQ1 _ _ h1, fun _ => by decide, fun hf => by cases hf⟩
  · rw [ite_eq_right hrc2] at h1 ⊢
    by_cases hrcNe : rc ≠ 0#32
    · rw [ite_eq_left hrcNe] at h1 ⊢
      exact ⟨hQ1 _ _ h1, fun _ => by decide, fun hf => by cases hf⟩
    · rw [ite_eq_right hrcNe] at h1 ⊢
      have hrcEq : rc = 0#32 := Classical.not_not.mp hrcNe
      obtain ⟨lkenv', hMid, hAddEq⟩ := hrc0 hrcEq
      refine lkCps_mono lkIndObjVecPushBorrowedSpec_mono_s8 (hPush hMid h1)
        fun ⟨okP, ⟨⟩⟩ m2 ⟨h2, hokP⟩ => ?_
      by_cases hok0 : okP = 0#32
      · rw [ite_eq_left hok0] at h2 ⊢
        rcases h2 with ⟨p2, e2, R2, hm2, hEr⟩
        exact ⟨p2, e2, R2, hm2, lkCps_mono lkEnvEraseCoreSpec_mono hEr fun _ _ hq =>
          ⟨hQ1 _ _ hq, fun _ => by decide, fun hf => by cases hf⟩⟩
      · rw [ite_eq_right hok0] at h2 ⊢
        obtain ⟨hEnd, d', c', R1, hVec⟩ := hokP hok0
        exact ⟨hQ1 _ _ h2, (fun hf => by cases hf),
          fun _ => ⟨rfl, lkenv', d', c', R1, hAddEq, hEnd, hVec⟩⟩

/-! ## 4. Structured Late-Stage Heap-Denotation State Predicates (Stages `7`–`12`) -/

/-- Exact `LkIndState` flag-pack helper matching `lkDeclIndTypesAfterFlags` +
`lkDeclIndAfterCtors` (`InductiveWp5`). -/
@[expose] def lkIndStage8Flags (recBit isU imp kt le : BitVec 32) (hp he : BitVec 8) : BitVec 32 :=
  let bf : BitVec 32 :=
    recBit ||| ((isU &&& 1#32) <<< (1 : Nat)) ||| ((imp &&& 1#32) <<< (2 : Nat)) |||
      ((kt &&& 1#32) <<< (3 : Nat)) ||| ((le &&& 1#32) <<< (6 : Nat))
  bf ||| ((hp.setWidth 32 &&& 1#32) <<< (4 : Nat)) ||| ((he.setWidth 32 &&& 1#32) <<< (5 : Nat))

/-- Exact `LkRecursorVal` 2-bit flag-pack helper matching `lkAddIndDeclRecsSpec`
(`InductiveWp6:759`). -/
@[expose] def lkIndStage11RecFlags (kt iu : BitVec 32) : BitVec 32 :=
  (kt &&& 1#32) ||| ((iu &&& 1#32) <<< (1#32 : BitVec 32))

/-- Stage-7 pure Phase-1 declarative facts established by Stages `0`–`7` (input to Stages `8`–`12`
and carried straight into `LkIndPhase1RunFacts InBound7`). -/
structure LkIndStage7Core (InBound : Nat → Prop) (budSub : VBudget)
    (lkenv : LkEnv) (env : Spec.VEnv) (lps : List LkName) (np : Nat)
    (tys : List LkInductiveType) (vd : VInductDecl) (okInd : List Nat → Prop) : Prop where
  nonempty : vd.types ≠ []
  lps_nodup : lps.Nodup
  uvars_eq : vd.uvars = lps.length
  nparams_eq : vd.numParams = np
  types_len : vd.types.length = tys.length
  level_wf : vd.level.WF vd.uvars
  names_nodup : vd.allDeclaredNames.Nodup
  names_fresh : ∀ nm ∈ vd.allDeclaredNames, env.constants nm = none
  names_match : vd.allDeclaredNames = lkInductDeclaredNames tys
  params_wf : VTelescopeWF env vd.uvars [] vd.params
  indices_wf : ∀ it ∈ vd.types, VTelescopeWF env vd.uvars vd.params.reverse it.indices
  largeElim_iff : vd.largeElim = true ↔ vd.CanLargeElim
  isK_iff : vd.isK = true ↔ vd.IsKTarget
  ctors_wf : ∀ it ∈ vd.types, ∀ c ∈ it.ctors,
    VCtorFieldsWF vd (vd.addIndTypes env) 0 vd.params.reverse c.fields c.fieldSorts ∧
    (∀ idx ∈ c.indices, vd.hasIndOcc idx = false) ∧
    VIndexArgsWF (vd.addIndTypes env) vd.uvars vd.numParams c.fields.length
      (c.fields.reverse ++ vd.params.reverse) [] c.indices it.indices
  ok_valid : ∀ us, us.length = vd.uvars → okInd us →
    let v := fun i => us.getD i 0
    let budInd := addIndTypesBudget budSub vd okInd
    InBound (vd.level.eval v) ∧
    VTelescopeWFB InBound budSub env vd.uvars v [] vd.params ∧
    (∀ it ∈ vd.types, VTelescopeWFB InBound budSub env vd.uvars v vd.params.reverse it.indices) ∧
    (∀ it ∈ vd.types, ∀ c ∈ it.ctors,
      VCtorFieldsWFB InBound budInd vd (vd.addIndTypes env) v 0 vd.params.reverse
        c.fields c.fieldSorts ∧
      VIndexArgsWFB InBound budInd (vd.addIndTypes env) vd.uvars vd.numParams c.fields.length
        v (c.fields.reverse ++ vd.params.reverse) [] c.indices it.indices)
  type_shapes : ∀ (d : Nat) (lkIt : LkInductiveType) (vIt : VInductType),
    tys[d]? = some lkIt → vd.types[d]? = some vIt →
    lkNameToVName lkIt.name = vIt.name ∧
    lkIt.ctors.length = vIt.ctors.length ∧
    (∃ ty' u,
      TrExprS env lkenv lps .empty lkIt.type ty' ∧
      env.IsDefEq vd.uvars [] ty' (vd.indTypeExpr vIt) (.sort u)) ∧
    (∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      lkNameToVName lkC.name = vC.name ∧
      ∃ cty' u,
        TrExprS (vd.addIndTypes env) lkenv lps .empty lkC.type cty' ∧
        (vd.addIndTypes env).IsDefEq vd.uvars [] cty' (vd.ctorTypeExpr vIt vC) (.sort u))

/-- Per-inductive Stage 8 `.inductInfo` denotation obligation. -/
@[expose] def LkIndStage8Entry (lkenvCur : LkEnv) (lps : List LkName) (np : Nat)
    (tys : List LkInductiveType) (vd : VInductDecl)
    (lkIt : LkInductiveType) (vIt : VInductType) : Prop :=
  ∃ iv : LkInductiveVal,
    lkenvCur.find? lkIt.name = some (.inductInfo iv) ∧
    iv.toConstantVal.name = lkIt.name ∧
    iv.toConstantVal.levelParams = lps ∧
    iv.toConstantVal.type = lkIt.type ∧
    iv.numParams = np ∧
    iv.numIndices = vIt.indices.length ∧
    iv.all = tys.map LkInductiveType.name ∧
    iv.ctors = lkIt.ctors.map LkConstructor.name ∧
    iv.numNested = 0 ∧
    iv.isRec = vd.isRec ∧
    iv.isUnsafe = false ∧
    iv.isReflexive = vd.isReflexive

/-- Per-constructor Stage 9 `.ctorInfo` denotation obligation for `(d, ci)`. -/
@[expose] def LkIndStage9Entry (lkenvCur : LkEnv) (lps : List LkName) (np : Nat)
    (lkIt : LkInductiveType) (lkC : LkConstructor) (vC : VInductCtor) (ci : Nat) : Prop :=
  ∃ cv : LkConstructorVal,
    lkenvCur.find? lkC.name = some (.ctorInfo cv) ∧
    cv.toConstantVal.name = lkC.name ∧
    cv.toConstantVal.levelParams = lps ∧
    cv.toConstantVal.type = lkC.type ∧
    cv.induct = lkIt.name ∧
    cv.cidx = ci ∧
    cv.numParams = np ∧
    cv.numFields = vC.fields.length ∧
    cv.isUnsafe = false

/-- Stage 10 `LkIndRecInfoVal` array-layout semantic state in memory (`self + 152/160`). -/
@[expose] def LkIndStage10RecLayout (self : BitVec 64) (vd : VInductDecl) (m : Mem 64) : Prop :=
  ∃ (recPtr : BitVec 64) (infos : List LkIndRecInfoVal)
    (minorLists : List (List (BitVec 64))) (R : Mem 64 → Prop),
    infos.length = vd.types.length ∧
    minorLists.length = vd.types.length ∧
    vd.types.length * 64 < 2 ^ 64 ∧
    (cell64 (self + 152#64) recPtr ⋆
      cell64 (self + 160#64) (BitVec.ofNat 64 vd.types.length) ⋆
      lkIndRecInfoArray recPtr infos ⋆ R) m ∧
    (∀ (d : Nat) (vIt : VInductType),
      vd.types[d]? = some vIt →
      let info := infos.getD d ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
      info.idxSz.toNat = vIt.indices.length ∧
      info.minSz.toNat = vIt.ctors.length ∧
      (minorLists.getD d []).length = info.minSz.toNat ∧
      info.minSz.toNat * 8 < 2 ^ 64 ∧
      ∃ Rd, (lkU64Array info.minData (minorLists.getD d []) ⋆ Rd) m)

/-- Per-inductive Stage 11 `.recInfo` denotation obligation for index `d < tys.length`. -/
@[expose] def LkIndStage11Entry (lkenvCur : LkEnv) (env : Spec.VEnv) (np : Nat)
    (tys : List LkInductiveType) (vd : VInductDecl)
    (d : Nat) (lkIt : LkInductiveType) (vIt : VInductType) : Prop :=
  ∃ rv : LkRecursorVal,
    lkenvCur.find? (vNameToLkName vIt.name.mkRec) = some (.recInfo rv) ∧
    rv.all = tys.map LkInductiveType.name ∧
    rv.numParams = np ∧
    rv.numIndices = vIt.indices.length ∧
    rv.numMotives = vd.types.length ∧
    rv.numMinors = vd.allCtors.length ∧
    rv.k = vd.isK ∧
    rv.isUnsafe = false ∧
    rv.rules.length = vIt.ctors.length ∧
    (∀ (ci : Nat) (lkRule : LkRecursorRule) (lkC : LkConstructor) (vC : VInductCtor),
      rv.rules[ci]? = some lkRule →
      lkIt.ctors[ci]? = some lkC →
      vIt.ctors[ci]? = some vC →
      let vRule := vd.mkRecRule (vd.minorIdxOf d ci) vC
      lkRule.ctor = lkC.name ∧
      lkRule.nfields = vRule.nfields ∧
      ∃ (rhs' rhsTy : VExpr),
        TrExprS (vd.addInduct env) lkenvCur rv.toConstantVal.levelParams .empty lkRule.rhs rhs' ∧
        (vd.addInduct env).IsDefEq vd.recUvars [] rhs' vRule.rhs rhsTy)

/-- Monotonicity of `LkIndStage8Entry` across `LkEnvExtends`. -/
theorem lkIndStage8Entry_mono {e1 e2 : LkEnv} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl}
    {lkIt : LkInductiveType} {vIt : VInductType}
    (hext : LkEnvExtends e1 e2)
    (h : LkIndStage8Entry e1 lps np tys vd lkIt vIt) :
    LkIndStage8Entry e2 lps np tys vd lkIt vIt := by
  rcases h with ⟨iv, hf, hrest⟩
  exact ⟨iv, hext.2.2 _ _ hf, hrest⟩

/-- Monotonicity of `LkIndStage9Entry` across `LkEnvExtends`. -/
theorem lkIndStage9Entry_mono {e1 e2 : LkEnv} {lps : List LkName} {np : Nat}
    {lkIt : LkInductiveType} {lkC : LkConstructor} {vC : VInductCtor} {ci : Nat}
    (hext : LkEnvExtends e1 e2)
    (h : LkIndStage9Entry e1 lps np lkIt lkC vC ci) :
    LkIndStage9Entry e2 lps np lkIt lkC vC ci := by
  rcases h with ⟨cv, hf, hrest⟩
  exact ⟨cv, hext.2.2 _ _ hf, hrest⟩

/-- Monotonicity of `LkIndStage11Entry` across `LkEnvExtends`. -/
theorem lkIndStage11Entry_mono {e1 e2 : LkEnv} {env : Spec.VEnv} {np : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {d : Nat}
    {lkIt : LkInductiveType} {vIt : VInductType}
    (hext : LkEnvExtends e1 e2)
    (h : LkIndStage11Entry e1 env np tys vd d lkIt vIt) :
    LkIndStage11Entry e2 env np tys vd d lkIt vIt := by
  rcases h with ⟨rv, hf, h1, h2, h3, h4, h5, h6, h7, h8, hrules⟩
  refine ⟨rv, hext.2.2 _ _ hf, h1, h2, h3, h4, h5, h6, h7, h8, fun ci lkR lkC vC hR hC hVC => ?_⟩
  obtain ⟨hc, hnf, rhs', rhsTy, htr, hdeq⟩ := hrules ci lkR lkC vC hR hC hVC
  exact ⟨hc, hnf, rhs', rhsTy,
    trExprS_mono_env (VEnv.le_refl _) (fun n c h => hext.2.2 n c h) htr, hdeq⟩

/-- Exact tracked added-names objvec state at `self + 240/248/256` linking Stages 8/9/11
`add_const_tracked` to Stage 13 (`lk_env_update_clean_induct_block`). -/
@[expose] def LkIndTrackedNamesState (self : BitVec 64) (n : Nat) (m : Mem 64) : Prop :=
  ∃ (addD addCap : BitVec 64) (nms : List (BitVec 64)) (R : Mem 64 → Prop),
    nms.length = n ∧ n * 8 < 2 ^ 64 ∧
    (lkIndObjVecMem (self + 240#64) addD (BitVec.ofNat 64 n) addCap ⋆
      (if addD ≠ 0#64 ∧ n ≠ 0 then lkU64Array addD nms else emp) ⋆ R) m

end

/-! ## 5. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 lkIndPreK_unwrap_envCert_late
#assert_std3 lkIndPreK_enter_envCert_late
#assert_std3 lkIndPre15_unwrap_env_add_const
#assert_std3 lkIndPre15_enter_env_add_const
#assert_std3 lkIndPreK_unwrap_env_contains
#assert_std3 lkIndPreK_unwrap_cval_mk
#assert_std3 lkIndPre30_unwrap_induct_val_mk
#assert_std3 lkIndPre30_unwrap_induct_val_finish
#assert_std3 lkIndPre33_unwrap_ctor_val_mk
#assert_std3 lkIndPre33_unwrap_ctor_val_set_unsafe
#assert_std3 lkIndPre38_unwrap_rec_val_mk
#assert_std3 lkIndPre38_unwrap_rec_val_finish
#assert_std3 lkIndPre30_unwrap_cinfo_mk_induct
#assert_std3 lkIndPre33_unwrap_cinfo_mk_ctor
#assert_std3 lkIndPre38_unwrap_cinfo_mk_rec
#assert_std3 lkIndPreK_unwrap_all_names_list
#assert_std3 lkIndPreK_unwrap_vec_to_list
#assert_std3 lkIndPreK_unwrap_get_rec_lparams
#assert_std3 lkIndPreK_unwrap_get_rec_levels
#assert_std3 LkEnvExtends
#assert_std3 lkEnvExtends_refl
#assert_std3 lkEnvExtends_trans
#assert_std3 lkEnv_addConst_facts
#assert_std3 LkIndAddedDomain
#assert_std3 lkIndAddedDomain_refl
#assert_std3 lkIndAddedDomain_addConst
#assert_std3 lkIndAddedDomain_to_domainClosed
#assert_std3 lkIndObjVecPushOwned_ok_step
#assert_std3 lkIndObjVecPushBorrowed_ok_step
#assert_std3 sfInd_addConstTracked_sem_step
#assert_std3 lkIndStage8Flags
#assert_std3 lkIndStage11RecFlags
#assert_std3 LkIndStage7Core
#assert_std3 LkIndStage8Entry
#assert_std3 LkIndStage9Entry
#assert_std3 LkIndStage10RecLayout
#assert_std3 LkIndStage11Entry
#assert_std3 lkIndStage8Entry_mono
#assert_std3 lkIndStage9Entry_mono
#assert_std3 lkIndStage11Entry_mono
#assert_std3 LkIndTrackedNamesState

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateBase
