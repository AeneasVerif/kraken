/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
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
# Wave-E6 Inductive-Core Entry7 Base: Unwrap/Enter Lemmas & `sfOpsLkHeapDenFramedH` Framing
(`SingleFile/UnivAddIndCoreEntry7Base`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
foundational shard for discharging `LkIndPhase1NestedWrapFaithful` and
`SfIndCoreEntryFaithful InBound7` directly on real compiled `Env/Inductive*` and
`Env/InductiveNested*` C0 functions over `sfOpsLkHeapDenFramedH`:

1. **Exact Prefix Environments & Fast Unwrap/Enter Lemmas (`t_kernel_rfl`):**
   - `lkIndNestedPreK`: `k`-step prefix of `lkIndNestedAllSteps` (`k = 23` is `lkIndNestedPre23`).
   - Exact unwrap & enter lemmas on `lkIndNestedPre23 Γext Ψ ro` for ALL `8` callees of
     `LkIndPhase1NestedWrapFaithful` (`lk_is_scalar`, `lk_decl_kind`, `lk_decl_induct_nparams`,
     `lean__precheck_decl`, `lk_nested_state_new`, `lean__elim_nested_inductive_fn__run`, `lk_dec`,
     `lk_nested_state_destroy`), valid for arbitrary `(Γext, Ψ, ro)`!
   - Exact enter lemmas on `lkIndPreK 41` (`lk_ind_state_new`) and `lkIndPreK 40` (all `13` stages
     of `SfIndRunStagesSound`: `dupLParams`, `checkTypes`, `initProjsEta`, `initKTarget`,
     `checkLargeElim`, `initElimLevel`, `checkCtors`, `declareTypes`, `declareCtors`, `mkRecInfos`,
     `declareRecs`, `checkRecs`, `cleanCommit`), plus `c0_mheap_malloc` / `lk_dec` helpers!
2. **`LkLiveHeapExtCore` & `sfOpsLkHeapDenFramedH` Spatial Framing Primitives**:
   - Direct `LkIndPhase1NestedWrapFaithful` read-only field discharges
     (`lkIndNestedPre23_is_scalar_pres`, `lkIndNestedPre23_decl_kind_pres`,
     `lkIndNestedPre23_decl_nparams_pres`).
   - `lkDecCoreSpec_scalar_pres`, `lkIndObjVecDestroySpec_empty_pres`,
     `lkLctxDestroySpec_empty_pres`, `sfLiveExtCore_malloc_scratch`,
     `sfLiveExtCore_free_scratch`, and `sfIndDeclAt_of_extCore_liveDecl`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base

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
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
  (lkNestedStateNewSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp3 (lkNestedRunSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndCoreEntry7Base leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty5" => ([i64, i64, i64, i64, i64] : List Ty)
local notation "ty6" => ([i64, i64, i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpE" => ([Ty.bool, i64, i32] : List Ty)

/-! ## Private Fast Table & `envFold` Extraction Helpers -/

private theorem list_not_mem_of_any_false_e7 {fs : List Fn} {nm : Sym}
    (h : (fs.any fun g => g.name == nm) = false) : nm ∉ fs.map Fn.name := by
  intro hm; obtain ⟨g, hg, hEq⟩ := List.mem_map.mp hm
  have ht : (fs.any fun x => x.name == nm) = true :=
    List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hEq⟩
  rw [ht] at h; cases h

private theorem list_mem_of_any_true_e7 {fs : List Fn} {nm : Sym}
    (h : (fs.any fun g => g.name == nm) = true) : nm ∈ fs.map Fn.name := by
  obtain ⟨g, hg, hEq⟩ := List.any_eq_true.mp h
  exact List.mem_map.mpr ⟨g, hg, beq_iff_eq.mp hEq⟩

private theorem sym_not_mem_of_any_false_e7 {ns : List Sym} {nm : Sym}
    (h : (ns.any fun x => x == nm) = false) : nm ∉ ns := by
  intro hm
  have ht : (ns.any fun x => x == nm) = true := List.any_eq_true.mpr ⟨nm, hm, beq_self_eq_true _⟩
  rw [ht] at h; cases h

private theorem ofTable_mem_names_e7 :
    ∀ (tbl : List SpecEntry) {f as bs xs m Q X},
      Env.ofTable tbl f as bs xs m Q X → f ∈ tbl.map SpecEntry.name
  | [], _, _, _, _, _, _, _, h => False.elim h
  | _ :: es, _, _, _, _, _, _, _, h => by
    dsimp only [Env.ofTable] at h
    rcases h with ⟨heq, _⟩ | ⟨_, h'⟩
    · rw [← heq.1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ofTable_mem_names_e7 es h')

private theorem not_in_ofTable_e7 {M : LeanQbe.T.Module} {specs : List SpecEntry}
    (hsigs : specs.map SpecEntry.sig = M.fns.map Fn.sig) {nm : Sym}
    (hni : (M.fns.any fun g => g.name == nm) = false) {as bs xs m Q X}
    (h : Env.ofTable specs nm as bs xs m Q X) : False := by
  have hm := ofTable_mem_names_e7 specs h
  have hnames : specs.map SpecEntry.name = M.fns.map Fn.name := by
    have h' := congrArg (List.map Prod.fst) hsigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h'
  rw [hnames] at hm
  exact list_not_mem_of_any_false_e7 hni hm

private theorem ofTable_extract_e7 {tbl : List SpecEntry} {e : SpecEntry}
    {xs : Tup Val e.as} {m0 : Mem 64} {Q0 : Post e.rs} {X0 : XPost}
    (hnd : (tbl.map (·.name)).Nodup) (hm : e ∈ tbl)
    (ht : Env.ofTable tbl e.name e.as e.rs xs m0 Q0 X0) : e.eff xs m0 Q0 X0 := by
  induction tbl with
  | nil => cases hm
  | cons _ _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hm'
    · rcases ht with ⟨_, hc⟩ | ⟨hne, _⟩; exact hc; exact False.elim (hne ⟨rfl, rfl, rfl⟩)
    · rcases ht with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h2⟩
      · exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem hm'))
      · exact ih hnd.2 hm' h2

private theorem ofTable_enter_e7 {tbl : List SpecEntry} {e : SpecEntry}
    {xs : Tup Val e.as} {m0 : Mem 64} {Q0 : Post e.rs} {X0 : XPost}
    (hnd : (tbl.map (·.name)).Nodup) (hm : e ∈ tbl)
    (h : e.eff xs m0 Q0 X0) : Env.ofTable tbl e.name e.as e.rs xs m0 Q0 X0 := by
  induction tbl with
  | nil => cases hm
  | cons _ _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩
    · exact Or.inr ⟨fun ⟨heq, _, _⟩ => hnd.1 (heq ▸ List.mem_map_of_mem hm'), ih hnd.2 hm'⟩

private theorem nodup_of_sigs_e7 {M : LeanQbe.T.Module} {tbl : List SpecEntry}
    (hac : M.checkAcyclicTrie = true) (hsigs : tbl.map SpecEntry.sig = M.fns.map Fn.sig) :
    (tbl.map (·.name)).Nodup :=
  nodup_of_checkAcyclicTrie hac
    (by have h := congrArg (List.map Prod.fst) hsigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem envFoldI_append_cons_e7 (Γ₀ : Env) (pre : List Env.InductiveWp5.EnvStep)
    (s : Env.InductiveWp5.EnvStep) (post : List Env.InductiveWp5.EnvStep) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) =
      Env.InductiveWp5.envFold
        (Env.InductiveWp5.envBind (Env.InductiveWp5.envFold Γ₀ pre)
          s.fn.name s.fn.as s.fn.rs (s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre)))
        post := by
  induction pre generalizing Γ₀ with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem envFold_extract_i_e7 {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep} (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X) :
    ∃ Q' : Post s.fn.rs,
      s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rw [envFoldI_append_cons_e7,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni] at h
  dsimp only [Env.InductiveWp5.envBind] at h
  simp only [and_self, ↓reduceDIte] at h
  exact h

private theorem envFold_enter_i_e7 {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep} (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q (fun _ _ _ _ => False)) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X := by
  rw [envFoldI_append_cons_e7,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni]
  dsimp only [Env.InductiveWp5.envBind]
  simp only [and_self, ↓reduceDIte]
  exact ⟨Q, h, fun _ _ hx => hx⟩

private theorem envFoldN_append_cons_e7 (Γ₀ : Env) (pre : List Env.InductiveNestedWp2.EnvStep)
    (s : Env.InductiveNestedWp2.EnvStep) (post : List Env.InductiveNestedWp2.EnvStep) :
    Env.InductiveNestedWp2.envFold Γ₀ (pre ++ s :: post) =
      Env.InductiveNestedWp2.envFold
        (Env.InductiveNestedWp2.envBind (Env.InductiveNestedWp2.envFold Γ₀ pre)
          s.fn.name s.fn.as s.fn.rs (s.mkSpec (Env.InductiveNestedWp2.envFold Γ₀ pre)))
        post := by
  induction pre generalizing Γ₀ with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem envFold_extract_n_e7 {Γ₀ : Env} {pre post : List Env.InductiveNestedWp2.EnvStep}
    {s : Env.InductiveNestedWp2.EnvStep} (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : Env.InductiveNestedWp2.envFold Γ₀ (pre ++ s :: post)
      s.fn.name s.fn.as s.fn.rs xs m Q X) :
    ∃ Q' : Post s.fn.rs,
      s.mkSpec (Env.InductiveNestedWp2.envFold Γ₀ pre) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rw [envFoldN_append_cons_e7,
    Env.InductiveNestedWp2.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni] at h
  dsimp only [Env.InductiveNestedWp2.envBind] at h
  simp only [and_self, ↓reduceDIte] at h
  exact h

private theorem envFold_enter_n_e7 {Γ₀ : Env} {pre post : List Env.InductiveNestedWp2.EnvStep}
    {s : Env.InductiveNestedWp2.EnvStep} (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : s.mkSpec (Env.InductiveNestedWp2.envFold Γ₀ pre) xs m Q (fun _ _ _ _ => False)) :
    Env.InductiveNestedWp2.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X := by
  rw [envFoldN_append_cons_e7,
    Env.InductiveNestedWp2.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni]
  dsimp only [Env.InductiveNestedWp2.envBind]
  simp only [and_self, ↓reduceDIte]
  exact ⟨Q, h, fun _ _ hx => hx⟩

private theorem lkIndNestedAllSteps_all_names_e7 (Ψ : CodeSpecEnv) :
    (lkIndNestedAllSteps Ψ).map (·.fn.name) = lkIndNested_fns.map Fn.name := by
  change (lkIndNestedAllSteps Ψ).map (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
  rw [← List.map_map]; rfl

private theorem lkIndNestedAllSteps_drop_take_names_e7 (Ψ : CodeSpecEnv) (d t : Nat) :
    (((lkIndNestedAllSteps Ψ).take t).drop d).map (·.fn.name) =
      ((lkIndNested_fns.take t).drop d).map Fn.name := by
  rw [List.map_drop, List.map_take, lkIndNestedAllSteps_all_names_e7, ← List.map_take,
    ← List.map_drop]

private theorem lkIndNestedAllSteps_take_names_e7 (Ψ : CodeSpecEnv) (t : Nat) :
    ((lkIndNestedAllSteps Ψ).take t).map (·.fn.name) = (lkIndNested_fns.take t).map Fn.name := by
  simpa using lkIndNestedAllSteps_drop_take_names_e7 Ψ 0 t

private theorem lkIndSteps_all_names_e7 (Ψ : CodeSpecEnv) :
    (lkIndSteps Ψ).map (·.fn.name) = (lkIndDecl6_fns ++ lkIndRem37_fns).map Fn.name := by
  change (lkIndSteps Ψ).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
  rw [← List.map_map]; rfl

private theorem lkIndSteps_all_names_own_e7 (Ψ : CodeSpecEnv) :
    (lkIndSteps Ψ).map (·.fn.name) = lkIndOwnNames := by
  change (lkIndSteps Ψ).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
  rw [← List.map_map]; rfl

private theorem lkIndSteps_drop_take_names_e7 (Ψ : CodeSpecEnv) (d t : Nat) :
    (((lkIndSteps Ψ).take t).drop d).map (·.fn.name) =
      (((lkIndDecl6_fns ++ lkIndRem37_fns).take t).drop d).map Fn.name := by
  rw [List.map_drop, List.map_take, lkIndSteps_all_names_e7, ← List.map_take, ← List.map_drop]

private theorem lkIndSteps_take_names_e7 (Ψ : CodeSpecEnv) (t : Nat) :
    ((lkIndSteps Ψ).take t).map (·.fn.name) =
      ((lkIndDecl6_fns ++ lkIndRem37_fns).take t).map Fn.name := by
  simpa using lkIndSteps_drop_take_names_e7 Ψ 0 t

private theorem mem_coreFull_of_coreCert_e7 {e : SpecEntry} (h : e ∈ lkCoreCertSpecs) :
    e ∈ lkCoreFullCertSpecs := by
  dsimp only [lkCoreFullCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

private theorem mem_indWp4_of_coreCert_e7 {e : SpecEntry} (h : e ∈ lkCoreCertSpecs) :
    e ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

private theorem mem_coreCert_isScalar_e7 :
    ⟨"lk_is_scalar", ty1, [i32], lkIsScalarSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl))))

private theorem mem_coreCert_dec_e7 :
    ⟨"lk_dec", ty2, [i32], lkDecCoreSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 11) rfl))))

private theorem mem_coreCert_malloc_e7 :
    ⟨"c0_mheap_malloc", ty2, ty1, c0MheapMallocSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ ?_)))
  dsimp only [multiHeapSpecs]
  exact List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl)

private theorem mem_indWp4_dupLParams_e7 :
    ⟨"lk_ind_check_dup_lparams", ty2, [i32], lkIndCheckDupLParamsSpec, false⟩ ∈
      lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 4) rfl))))

private theorem mem_indWp4_initKTarget_e7 :
    ⟨"lk_ind_init_k_target", ty1, [i32], lkIndInitKTargetSpec, false⟩ ∈
      lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_of_getElem? (i := 20) rfl))

private theorem mem_indWp4_checkLargeElim_e7 :
    ⟨"lk_ind_check_large_elim", ty1, [i32], lkIndCheckLargeElimSpec, false⟩ ∈
      lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_of_getElem? (i := 21) rfl))

private theorem mem_envCert_isScalar_e7 :
    ⟨"lk_is_scalar", ty1, [i32], lkIsScalarSpec, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 2) rfl)))))

private theorem mem_envCert_dec_e7 :
    ⟨"lk_dec", ty2, [i32], lkDecCoreSpec, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 11) rfl)))))

private theorem mem_envCert_declKind_e7 :
    ⟨"lk_decl_kind", ty1, [i32], lkObjTagSpec, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 110) rfl))))

private theorem mem_envCert_nparams_e7 :
    ⟨"lk_decl_induct_nparams", ty1, ty1, lkFieldGetSpec 1, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 113) rfl))))

private theorem fullBase0_extract_core_and_env {Γext : Env} {e : SpecEntry}
    (hCore : e ∈ lkCoreCertSpecs) (hEnv : e ∈ lkEnvCertSpecs)
    (hInFull : (lkAddDeclIndFullFns.any fun g => g.name == e.name) = true)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : lkFullBase0Env Γext e.name e.as e.rs xs m Q X) : e.eff xs m Q X := by
  rcases h with hC | hF | hL | hQ | hA | hW | ⟨hni, _⟩
  · exact ofTable_extract_e7
      (nodup_of_sigs_e7 lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs)
      (mem_coreFull_of_coreCert_e7 hCore) hC
  · exact ofTable_extract_e7
      (nodup_of_sigs_e7 lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
      (by dsimp only [lkStd3CleanFlagsCertSpecs]; exact List.mem_append_left _ hEnv) hF
  · exact ofTable_extract_e7
      (nodup_of_sigs_e7 lkLocalCtxValidateCertMod_checkAcyclicTrie lkLocalCtxValidateCertSpecs_sigs)
      (by dsimp only [lkLocalCtxValidateCertSpecs, lkLocalCtxCertSpecs]
          exact List.mem_append_left _ (List.mem_append_left _ hCore)) hL
  · exact ofTable_extract_e7
      (nodup_of_sigs_e7 lkQuotBuildCertMod_checkAcyclicTrie lkQuotBuildCertSpecs_sigs)
      (by dsimp only [lkQuotBuildCertSpecs]
          exact List.mem_append_left _ (List.mem_append_left _ hCore)) hQ
  · exact ofTable_extract_e7
      (nodup_of_sigs_e7 lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
      (by dsimp only [lkAddDeclChecksCertSpecs]
          exact List.mem_append_left _ (List.mem_append_left _ hEnv)) hA
  · exact ofTable_extract_e7
      (nodup_of_sigs_e7 lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs)
      (mem_indWp4_of_coreCert_e7 hCore) hW
  · exact False.elim (hni (list_mem_of_any_true_e7 hInFull))

private theorem lkIndNestedPreK_unwrap_core {k : Nat} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {e : SpecEntry}
    (hniK : ((lkIndNested_fns.take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hInW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = true)
    (hCore : e ∈ lkCoreCertSpecs) (hEnv : e ∈ lkEnvCertSpecs)
    (hInFull : (lkAddDeclIndFullFns.any fun g => g.name == e.name) = true)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : Env.InductiveNestedWp2.envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
      ((lkIndNestedAllSteps (Ψ ro)).take k) e.name e.as e.rs xs m Q X) :
    ∃ Q' : Post e.rs, e.eff xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  have hniK' : e.name ∉ ((lkIndNestedAllSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndNestedAllSteps_take_names_e7]; exact list_not_mem_of_any_false_e7 hniK
  rw [Env.InductiveNestedWp2.envFold_notin _ _ e.name e.as e.rs hniK'] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  rcases hL1 with hb | hI
  · exact ⟨Q1, fullBase0_extract_core_and_env hCore hEnv hInFull hb, hQ1⟩
  · dsimp only [lkIndFullEnv] at hI
    have hniOwnP : e.name ∉ lkIndOwnNames := sym_not_mem_of_any_false_e7 hniOwn
    have hniI : e.name ∉ (lkIndSteps (Ψ ro)).map (·.fn.name) := by
      rw [lkIndSteps_all_names_own_e7]; exact hniOwnP
    rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniI] at hI
    dsimp only [lkIndBaseEnv] at hI
    rw [ite_eq_right hniOwnP, ite_eq_left (list_mem_of_any_true_e7 hInW4)] at hI
    rcases hI with ⟨Q2, X2, hw4, hQ2, hX2⟩
    have hX2f : X2 = fun _ _ _ _ => False := by
      funext s a r m'; exact propext ⟨hX2 s a r m', False.elim⟩
    subst hX2f
    exact ⟨Q2, ofTable_extract_e7
      (nodup_of_sigs_e7 lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs)
      (mem_indWp4_of_coreCert_e7 hCore) hw4,
      fun r m' hq => hQ1 r m' (hQ2 r m' hq)⟩

private theorem lkIndNestedPreK_enter_core {k : Nat} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {e : SpecEntry}
    (hniK : ((lkIndNested_fns.take k).any fun g => g.name == e.name) = false)
    (hniNested : (lkIndNested_fns.any fun g => g.name == e.name) = false)
    (hCore : e ∈ lkCoreFullCertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : e.eff xs m Q (fun _ _ _ _ => False)) :
    Env.InductiveNestedWp2.envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
      ((lkIndNestedAllSteps (Ψ ro)).take k) e.name e.as e.rs xs m Q X := by
  have hniK' : e.name ∉ ((lkIndNestedAllSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndNestedAllSteps_take_names_e7]; exact list_not_mem_of_any_false_e7 hniK
  rw [Env.InductiveNestedWp2.envFold_notin _ _ e.name e.as e.rs hniK']
  exact ⟨Q, ⟨list_not_mem_of_any_false_e7 hniNested,
    Or.inl (Or.inl (ofTable_enter_e7
      (nodup_of_sigs_e7 lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs) hCore h))⟩,
    fun _ _ hx => hx⟩

private theorem lkIndPreK_enter_w4 {k : Nat} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {e : SpecEntry}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hInW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = true)
    (hW4 : e ∈ lkIndWp4CertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : e.eff xs m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro e.name e.as e.rs xs m Q X := by
  have hniK' : e.name ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_e7]; exact list_not_mem_of_any_false_e7 hniK
  dsimp only [lkIndPreK]
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniK']
  dsimp only [lkIndBaseEnv]
  rw [ite_eq_right (sym_not_mem_of_any_false_e7 hniOwn),
    ite_eq_left (list_mem_of_any_true_e7 hInW4)]
  exact ⟨Q, fun _ _ _ _ => False,
    ofTable_enter_e7 (nodup_of_sigs_e7 lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs)
      hW4 h,
    fun _ _ hx => hx, fun _ _ _ _ hx => False.elim hx⟩

private theorem lkIndPreK_unwrap_w4 {k : Nat} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {e : SpecEntry}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hInW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = true)
    (hW4 : e ∈ lkIndWp4CertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs}
    (h : lkIndPreK k Γext Ψ ro e.name e.as e.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post e.rs, e.eff xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  have hniK' : e.name ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_e7]; exact list_not_mem_of_any_false_e7 hniK
  dsimp only [lkIndPreK] at h
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniK'] at h
  dsimp only [lkIndBaseEnv] at h
  rw [ite_eq_right (sym_not_mem_of_any_false_e7 hniOwn),
    ite_eq_left (list_mem_of_any_true_e7 hInW4)] at h
  rcases h with ⟨Q1, X1, hw4, hQ1, hX1⟩
  have hX1f : X1 = fun _ _ _ _ => False := by
    funext s a r m'; exact propext ⟨hX1 s a r m', False.elim⟩
  subst hX1f
  exact ⟨Q1, ofTable_extract_e7
    (nodup_of_sigs_e7 lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs) hW4 hw4, hQ1⟩

public section

/-! ## 1. `lkIndNestedPreK` & Exact Unwrap/Enter Lemmas on `lkIndNestedPre23` -/

/-- Exact `k`-step prefix of `lkIndNestedAllEnv` (`k = 23` is `lkIndNestedPre23`). -/
@[expose] def lkIndNestedPreK (k : Nat) (Γext : Env)
    (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  Env.InductiveNestedWp2.envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
    ((lkIndNestedAllSteps (Ψ ro)).take k)

theorem lkIndNestedPre23_eq_preK (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    lkIndNestedPre23 Γext Ψ ro = lkIndNestedPreK 23 Γext Ψ ro := rfl

/-- Unwrap `"lk_is_scalar"` in `lkIndNestedPre23 Γext Ψ ro` to `lkIsScalarSpec`. -/
theorem lkIndNestedPre23_unwrap_isScalar {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {x : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndNestedPre23 Γext Ψ ro "lk_is_scalar" ty1 [i32] (x, ()) m Q X) :
    Q (if isTaggedScalar x then 1#32 else 0#32, ()) m := by
  obtain ⟨Q', hs, hQ'⟩ := lkIndNestedPreK_unwrap_core (k := 23) (e := ⟨"lk_is_scalar", ty1, [i32],
    lkIsScalarSpec, false⟩) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    mem_coreCert_isScalar_e7 mem_envCert_isScalar_e7 (by t_kernel_rfl) h
  exact hQ' _ _ hs

/-- Enter `"lk_is_scalar"` in `lkIndNestedPre23 Γext Ψ ro` from `lkIsScalarSpec`. -/
theorem lkIndNestedPre23_enter_isScalar {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {x : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : Q (if isTaggedScalar x then 1#32 else 0#32, ()) m) :
    lkIndNestedPre23 Γext Ψ ro "lk_is_scalar" ty1 [i32] (x, ()) m Q X :=
  lkIndNestedPreK_enter_core (k := 23) (e := ⟨"lk_is_scalar", ty1, [i32], lkIsScalarSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (mem_coreFull_of_coreCert_e7 mem_coreCert_isScalar_e7) h

/-- Unwrap `"lk_dec"` in `lkIndNestedPre23 Γext Ψ ro` to `lkDecCoreSpec`. -/
theorem lkIndNestedPre23_unwrap_dec {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt o : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndNestedPre23 Γext Ψ ro "lk_dec" ty2 [i32] (rt, o, ()) m Q X) :
    ∃ Q' : Post [i32], lkDecCoreSpec (rt, o, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndNestedPreK_unwrap_core (k := 23) (e := ⟨"lk_dec", ty2, [i32], lkDecCoreSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    mem_coreCert_dec_e7 mem_envCert_dec_e7 (by t_kernel_rfl) h

/-- Enter `"lk_dec"` in `lkIndNestedPre23 Γext Ψ ro` from `lkDecCoreSpec`. -/
theorem lkIndNestedPre23_enter_dec {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt o : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkDecCoreSpec (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPre23 Γext Ψ ro "lk_dec" ty2 [i32] (rt, o, ()) m Q X :=
  lkIndNestedPreK_enter_core (k := 23) (e := ⟨"lk_dec", ty2, [i32], lkDecCoreSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (mem_coreFull_of_coreCert_e7 mem_coreCert_dec_e7) h

/-- Unwrap `"lk_decl_kind"` in `lkIndNestedPre23 Γext Ψ ro` to `lkObjTagSpec`. -/
theorem lkIndNestedPre23_unwrap_declKind {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndNestedPre23 Γext Ψ ro "lk_decl_kind" ty1 [i32] (d, ()) m Q X) :
    ∃ Q' : Post [i32], lkObjTagSpec (d, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hni23 : "lk_decl_kind" ∉ ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    rw [lkIndNestedAllSteps_take_names_e7]; exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)
  dsimp only [lkIndNestedPre23] at h
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_decl_kind" ty1 [i32] hni23] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  rcases hL1 with hb | hI
  · rcases hb with hc | hs | hl | hq | ha | hw | ⟨hni, _⟩
    · exact False.elim (not_in_ofTable_e7 lkCoreFullCertSpecs_sigs (by t_kernel_rfl) hc)
    · exact ⟨Q1, ofTable_extract_e7 (e := ⟨"lk_decl_kind", ty1, [i32], lkObjTagSpec, false⟩)
        (nodup_of_sigs_e7 lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
        (by dsimp only [lkStd3CleanFlagsCertSpecs]
            exact List.mem_append_left _ mem_envCert_declKind_e7)
        hs, hQ1⟩
    · exact False.elim (not_in_ofTable_e7
        TypeChecker.LocalCtxProofs.lkLocalCtxValidateCertSpecs_sigs (by t_kernel_rfl) hl)
    · exact False.elim (not_in_ofTable_e7 lkQuotBuildCertSpecs_sigs (by t_kernel_rfl) hq)
    · exact ⟨Q1, ofTable_extract_e7 (e := ⟨"lk_decl_kind", ty1, [i32], lkObjTagSpec, false⟩)
        (nodup_of_sigs_e7 lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
        (by dsimp only [lkAddDeclChecksCertSpecs]
            exact List.mem_append_left _ (List.mem_append_left _ mem_envCert_declKind_e7))
        ha, hQ1⟩
    · exact False.elim (not_in_ofTable_e7 lkIndWp4CertSpecs_sigs (by t_kernel_rfl) hw)
    · exact False.elim (hni (list_mem_of_any_true_e7 (by t_kernel_rfl)))
  · dsimp only [lkIndFullEnv] at hI
    have hsp : lkIndSteps (Ψ ro) =
        [] ++ ⟨lk_decl_kind, fun _ => lkObjTagSpec⟩ :: (lkIndSteps (Ψ ro)).drop 1 := rfl
    rw [hsp] at hI
    have hniD1 : "lk_decl_kind" ∉ ((lkIndSteps (Ψ ro)).drop 1).map (·.fn.name) := by
      rw [List.map_drop, lkIndSteps_all_names_own_e7]
      exact sym_not_mem_of_any_false_e7 (by t_kernel_rfl)
    obtain ⟨Q2, hs, hQ2⟩ := envFold_extract_i_e7 hniD1 hI
    exact ⟨Q2, hs, fun r m' hq => hQ1 r m' (hQ2 r m' hq)⟩

/-- Enter `"lk_decl_kind"` in `lkIndNestedPre23 Γext Ψ ro` from `lkObjTagSpec`. -/
theorem lkIndNestedPre23_enter_declKind {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkObjTagSpec (d, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPre23 Γext Ψ ro "lk_decl_kind" ty1 [i32] (d, ()) m Q X := by
  have hni23 : "lk_decl_kind" ∉ ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    rw [lkIndNestedAllSteps_take_names_e7]; exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)
  dsimp only [lkIndNestedPre23]
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_decl_kind" ty1 [i32] hni23]
  refine ⟨Q, ⟨list_not_mem_of_any_false_e7 (by t_kernel_rfl), Or.inr ?_⟩, fun _ _ hx => hx⟩
  dsimp only [lkIndFullEnv]
  have hsp : lkIndSteps (Ψ ro) =
      [] ++ ⟨lk_decl_kind, fun _ => lkObjTagSpec⟩ :: (lkIndSteps (Ψ ro)).drop 1 := rfl
  rw [hsp]
  have hniD1 : "lk_decl_kind" ∉ ((lkIndSteps (Ψ ro)).drop 1).map (·.fn.name) := by
    rw [List.map_drop, lkIndSteps_all_names_own_e7]
    exact sym_not_mem_of_any_false_e7 (by t_kernel_rfl)
  exact envFold_enter_i_e7 hniD1 h

/-- Unwrap `"lk_decl_induct_nparams"` in `lkIndNestedPre23 Γext Ψ ro` to `lkFieldGetSpec 1`. -/
theorem lkIndNestedPre23_unwrap_nparams {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkIndNestedPre23 Γext Ψ ro "lk_decl_induct_nparams" ty1 ty1 (d, ()) m Q X) :
    ∃ Q' : Post ty1, lkFieldGetSpec 1 (d, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hni23 : "lk_decl_induct_nparams" ∉
      ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    rw [lkIndNestedAllSteps_take_names_e7]; exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)
  dsimp only [lkIndNestedPre23] at h
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_decl_induct_nparams" ty1 ty1 hni23] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  rcases hL1 with hb | hI
  · rcases hb with hc | hs | hl | hq | ha | hw | ⟨hni, _⟩
    · exact False.elim (not_in_ofTable_e7 lkCoreFullCertSpecs_sigs (by t_kernel_rfl) hc)
    · exact ⟨Q1, ofTable_extract_e7
        (e := ⟨"lk_decl_induct_nparams", ty1, ty1, lkFieldGetSpec 1, false⟩)
        (nodup_of_sigs_e7 lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
        (by dsimp only [lkStd3CleanFlagsCertSpecs]
            exact List.mem_append_left _ mem_envCert_nparams_e7)
        hs, hQ1⟩
    · exact False.elim (not_in_ofTable_e7
        TypeChecker.LocalCtxProofs.lkLocalCtxValidateCertSpecs_sigs (by t_kernel_rfl) hl)
    · exact False.elim (not_in_ofTable_e7 lkQuotBuildCertSpecs_sigs (by t_kernel_rfl) hq)
    · exact ⟨Q1, ofTable_extract_e7
        (e := ⟨"lk_decl_induct_nparams", ty1, ty1, lkFieldGetSpec 1, false⟩)
        (nodup_of_sigs_e7 lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
        (by dsimp only [lkAddDeclChecksCertSpecs]
            exact List.mem_append_left _ (List.mem_append_left _ mem_envCert_nparams_e7))
        ha, hQ1⟩
    · exact False.elim (not_in_ofTable_e7 lkIndWp4CertSpecs_sigs (by t_kernel_rfl) hw)
    · exact False.elim (hni (list_mem_of_any_true_e7 (by t_kernel_rfl)))
  · dsimp only [lkIndFullEnv] at hI
    have hsp : lkIndSteps (Ψ ro) =
        (lkIndSteps (Ψ ro)).take 1 ++
        ⟨lk_decl_induct_nparams, fun _ => lkFieldGetSpec 1⟩ :: (lkIndSteps (Ψ ro)).drop 2 := rfl
    rw [hsp] at hI
    have hniD2 : "lk_decl_induct_nparams" ∉ ((lkIndSteps (Ψ ro)).drop 2).map (·.fn.name) := by
      rw [List.map_drop, lkIndSteps_all_names_own_e7]
      exact sym_not_mem_of_any_false_e7 (by t_kernel_rfl)
    obtain ⟨Q2, hs, hQ2⟩ := envFold_extract_i_e7 hniD2 hI
    exact ⟨Q2, hs, fun r m' hq => hQ1 r m' (hQ2 r m' hq)⟩

/-- Enter `"lk_decl_induct_nparams"` in `lkIndNestedPre23 Γext Ψ ro` from `lkFieldGetSpec 1`. -/
theorem lkIndNestedPre23_enter_nparams {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkFieldGetSpec 1 (d, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPre23 Γext Ψ ro "lk_decl_induct_nparams" ty1 ty1 (d, ()) m Q X := by
  have hni23 : "lk_decl_induct_nparams" ∉
      ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    rw [lkIndNestedAllSteps_take_names_e7]; exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)
  dsimp only [lkIndNestedPre23]
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_decl_induct_nparams" ty1 ty1 hni23]
  refine ⟨Q, ⟨list_not_mem_of_any_false_e7 (by t_kernel_rfl), Or.inr ?_⟩, fun _ _ hx => hx⟩
  dsimp only [lkIndFullEnv]
  have hsp : lkIndSteps (Ψ ro) =
      (lkIndSteps (Ψ ro)).take 1 ++
      ⟨lk_decl_induct_nparams, fun _ => lkFieldGetSpec 1⟩ :: (lkIndSteps (Ψ ro)).drop 2 := rfl
  rw [hsp]
  have hniD2 : "lk_decl_induct_nparams" ∉ ((lkIndSteps (Ψ ro)).drop 2).map (·.fn.name) := by
    rw [List.map_drop, lkIndSteps_all_names_own_e7]
    exact sym_not_mem_of_any_false_e7 (by t_kernel_rfl)
  exact envFold_enter_i_e7 hniD2 h

/-- Unwrap `"lean__precheck_decl"` in `lkIndNestedPre23 Γext Ψ ro` directly to
`lkPrecheckDeclSpec` over `lkIndPreK 8`. -/
theorem lkIndNestedPre23_unwrap_precheck {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool declPtr : BitVec 64} {m : Mem 64} {Q : Post tyExpV} {X : XPost}
    (h : lkIndNestedPre23 Γext Ψ ro "lean__precheck_decl" ty3 tyExpV
      (rt, pool, declPtr, ()) m Q X) :
    ∃ Q' : Post tyExpV,
      lkPrecheckDeclSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lk_expr_check_structural" ty2 [i32])
        (Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lk_ind_check_no_nested_aux" ty3 [i32])
        (Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lean__check_uniform_ind_occs" ty3 tyExpV)
        (rt, pool, declPtr, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hni23 : "lean__precheck_decl" ∉ ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    rw [lkIndNestedAllSteps_take_names_e7]; exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)
  dsimp only [lkIndNestedPre23] at h
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lean__precheck_decl" ty3 tyExpV hni23] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  rcases hL1 with hb | hI
  · rcases hb with hc | hs | hl | hq | ha | hw | ⟨hni, _⟩
    · exact False.elim (not_in_ofTable_e7 lkCoreFullCertSpecs_sigs (by t_kernel_rfl) hc)
    · exact False.elim (not_in_ofTable_e7
        Env.Std3CleanCacheWp.lkStd3CleanFlagsCertSpecs_sigs (by t_kernel_rfl) hs)
    · exact False.elim (not_in_ofTable_e7
        TypeChecker.LocalCtxProofs.lkLocalCtxValidateCertSpecs_sigs (by t_kernel_rfl) hl)
    · exact False.elim (not_in_ofTable_e7 lkQuotBuildCertSpecs_sigs (by t_kernel_rfl) hq)
    · exact False.elim (not_in_ofTable_e7 lkAddDeclChecksCertSpecs_sigs (by t_kernel_rfl) ha)
    · exact False.elim (not_in_ofTable_e7 lkIndWp4CertSpecs_sigs (by t_kernel_rfl) hw)
    · exact False.elim (hni (list_mem_of_any_true_e7 (by t_kernel_rfl)))
  · dsimp only [lkIndFullEnv] at hI
    have hsp : lkIndSteps (Ψ ro) =
        (lkIndSteps (Ψ ro)).take 8 ++
        ⟨lean__precheck_decl, fun Γ =>
          lkPrecheckDeclSpec (Env.InductiveWp5.cSpec Γ "lk_expr_check_structural" ty2 [i32])
            (Env.InductiveWp5.cSpec Γ "lk_ind_check_no_nested_aux" ty3 [i32])
            (Env.InductiveWp5.cSpec Γ "lean__check_uniform_ind_occs" ty3 tyExpV)⟩ ::
        (lkIndSteps (Ψ ro)).drop 9 := rfl
    rw [hsp] at hI
    have hniD9 : "lean__precheck_decl" ∉ ((lkIndSteps (Ψ ro)).drop 9).map (·.fn.name) := by
      rw [List.map_drop, lkIndSteps_all_names_own_e7]
      exact sym_not_mem_of_any_false_e7 (by t_kernel_rfl)
    obtain ⟨Q2, hs, hQ2⟩ := envFold_extract_i_e7 hniD9 hI
    exact ⟨Q2, hs, fun r m' hq => hQ1 r m' (hQ2 r m' hq)⟩

/-- Enter `"lean__precheck_decl"` in `lkIndNestedPre23 Γext Ψ ro` from `lkPrecheckDeclSpec`. -/
theorem lkIndNestedPre23_enter_precheck {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool declPtr : BitVec 64} {m : Mem 64} {Q : Post tyExpV} {X : XPost}
    (h : lkPrecheckDeclSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lk_expr_check_structural" ty2 [i32])
      (Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lk_ind_check_no_nested_aux" ty3 [i32])
      (Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lean__check_uniform_ind_occs" ty3 tyExpV)
      (rt, pool, declPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPre23 Γext Ψ ro "lean__precheck_decl" ty3 tyExpV
      (rt, pool, declPtr, ()) m Q X := by
  have hni23 : "lean__precheck_decl" ∉ ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    rw [lkIndNestedAllSteps_take_names_e7]; exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)
  dsimp only [lkIndNestedPre23]
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lean__precheck_decl" ty3 tyExpV hni23]
  refine ⟨Q, ⟨list_not_mem_of_any_false_e7 (by t_kernel_rfl), Or.inr ?_⟩, fun _ _ hx => hx⟩
  dsimp only [lkIndFullEnv]
  have hsp : lkIndSteps (Ψ ro) =
      (lkIndSteps (Ψ ro)).take 8 ++
      ⟨lean__precheck_decl, fun Γ =>
        lkPrecheckDeclSpec (Env.InductiveWp5.cSpec Γ "lk_expr_check_structural" ty2 [i32])
          (Env.InductiveWp5.cSpec Γ "lk_ind_check_no_nested_aux" ty3 [i32])
          (Env.InductiveWp5.cSpec Γ "lean__check_uniform_ind_occs" ty3 tyExpV)⟩ ::
      (lkIndSteps (Ψ ro)).drop 9 := rfl
  rw [hsp]
  have hniD9 : "lean__precheck_decl" ∉ ((lkIndSteps (Ψ ro)).drop 9).map (·.fn.name) := by
    rw [List.map_drop, lkIndSteps_all_names_own_e7]
    exact sym_not_mem_of_any_false_e7 (by t_kernel_rfl)
  exact envFold_enter_i_e7 hniD9 h

/-- Unwrap `"lk_nested_state_destroy"` (step 0) in `lkIndNestedPre23 Γext Ψ ro`. -/
theorem lkIndNestedPre23_unwrap_nestedStateDestroy {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {xs : Tup Val [i64, i32]} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : lkIndNestedPre23 Γext Ψ ro "lk_nested_state_destroy" [i64, i32] [] xs m Q X) :
    ∃ Q' : Post [], lkNestedStateDestroySpec xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 23 =
      [] ++ ⟨lk_nested_state_destroy, fun _ => lkNestedStateDestroySpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 23).drop 1 := rfl
  dsimp only [lkIndNestedPre23] at h; rw [hsp] at h
  exact envFold_extract_n_e7
    (by rw [lkIndNestedAllSteps_drop_take_names_e7]
        exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h

/-- Enter `"lk_nested_state_destroy"` (step 0) in `lkIndNestedPre23 Γext Ψ ro`. -/
theorem lkIndNestedPre23_enter_nestedStateDestroy {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {xs : Tup Val [i64, i32]} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : lkNestedStateDestroySpec xs m Q (fun _ _ _ _ => False)) :
    lkIndNestedPre23 Γext Ψ ro "lk_nested_state_destroy" [i64, i32] [] xs m Q X := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 23 =
      [] ++ ⟨lk_nested_state_destroy, fun _ => lkNestedStateDestroySpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 23).drop 1 := rfl
  dsimp only [lkIndNestedPre23]; rw [hsp]
  exact envFold_enter_n_e7
    (by rw [lkIndNestedAllSteps_drop_take_names_e7]
        exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h

/-- Unwrap `"lk_nested_state_new"` (step 1) in `lkIndNestedPre23 Γext Ψ ro`. -/
theorem lkIndNestedPre23_unwrap_nestedStateNew {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {xs : Tup Val ty5} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkIndNestedPre23 Γext Ψ ro "lk_nested_state_new" ty5 ty1 xs m Q X) :
    ∃ Q' : Post ty1,
      lkNestedStateNewSpec (lkIndNestedPreK 1 Γext Ψ ro) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 23 =
      (lkIndNestedAllSteps (Ψ ro)).take 1 ++
      ⟨lk_nested_state_new, lkNestedStateNewSpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 23).drop 2 := rfl
  dsimp only [lkIndNestedPre23] at h; rw [hsp] at h
  exact envFold_extract_n_e7
    (by rw [lkIndNestedAllSteps_drop_take_names_e7]
        exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h

/-- Enter `"lk_nested_state_new"` (step 1) in `lkIndNestedPre23 Γext Ψ ro`. -/
theorem lkIndNestedPre23_enter_nestedStateNew {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {xs : Tup Val ty5} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkNestedStateNewSpec (lkIndNestedPreK 1 Γext Ψ ro) xs m Q (fun _ _ _ _ => False)) :
    lkIndNestedPre23 Γext Ψ ro "lk_nested_state_new" ty5 ty1 xs m Q X := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 23 =
      (lkIndNestedAllSteps (Ψ ro)).take 1 ++
      ⟨lk_nested_state_new, lkNestedStateNewSpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 23).drop 2 := rfl
  dsimp only [lkIndNestedPre23]; rw [hsp]
  exact envFold_enter_n_e7
    (by rw [lkIndNestedAllSteps_drop_take_names_e7]
        exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h

/-- Unwrap `"lean__elim_nested_inductive_fn__run"` (step 11) in `lkIndNestedPre23 Γext Ψ ro`. -/
theorem lkIndNestedPre23_unwrap_nestedRun {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {xs : Tup Val ty2} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkIndNestedPre23 Γext Ψ ro "lean__elim_nested_inductive_fn__run" ty2 tyExpE xs m Q X) :
    ∃ Q' : Post tyExpE,
      lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ ro) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 23 =
      (lkIndNestedAllSteps (Ψ ro)).take 11 ++
      ⟨lean__elim_nested_inductive_fn__run, lkNestedRunSpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 23).drop 12 := rfl
  dsimp only [lkIndNestedPre23] at h; rw [hsp] at h
  exact envFold_extract_n_e7
    (by rw [lkIndNestedAllSteps_drop_take_names_e7]
        exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h

/-- Enter `"lean__elim_nested_inductive_fn__run"` (step 11) in `lkIndNestedPre23 Γext Ψ ro`. -/
theorem lkIndNestedPre23_enter_nestedRun {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {xs : Tup Val ty2} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ ro) xs m Q (fun _ _ _ _ => False)) :
    lkIndNestedPre23 Γext Ψ ro "lean__elim_nested_inductive_fn__run" ty2 tyExpE xs m Q X := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 23 =
      (lkIndNestedAllSteps (Ψ ro)).take 11 ++
      ⟨lean__elim_nested_inductive_fn__run, lkNestedRunSpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 23).drop 12 := rfl
  dsimp only [lkIndNestedPre23]; rw [hsp]
  exact envFold_enter_n_e7
    (by rw [lkIndNestedAllSteps_drop_take_names_e7]
        exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h

/-! ## 2. Exact Enter/Unwrap Lemmas on `lkIndPreK 41`, `40`, `13` -/

/-- Enter `"lk_ind_state_new"` (step 13) into `lkIndPreK 41`. -/
theorem lkIndPre41_enter_state_new {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : Tup Val ty6} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro) xs m Q (fun _ _ _ _ => False)) :
    lkIndPreK 41 Γext Ψ ro "lk_ind_state_new" ty6 ty1 xs m Q X := by
  have hsp : (lkIndSteps (Ψ ro)).take 41 =
      (lkIndSteps (Ψ ro)).take 13 ++
      ⟨lk_ind_state_new, lkIndStateNewSpec⟩ :: ((lkIndSteps (Ψ ro)).take 41).drop 14 := rfl
  dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_e7
    (by rw [lkIndSteps_drop_take_names_e7]; exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h

/-- Unwrap `"c0_mheap_malloc"` from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_malloc {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt sz : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 13 Γext Ψ ro "c0_mheap_malloc" ty2 ty1 (rt, sz, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, c0MheapMallocSpec (rt, sz, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4 (k := 13) (e := ⟨"c0_mheap_malloc", ty2, ty1, c0MheapMallocSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (mem_indWp4_of_coreCert_e7 mem_coreCert_malloc_e7) h

/-- Enter `"c0_mheap_malloc"` into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_malloc {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt sz : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : c0MheapMallocSpec (rt, sz, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "c0_mheap_malloc" ty2 ty1 (rt, sz, ()) m Q X :=
  lkIndPreK_enter_w4 (k := 13) (e := ⟨"c0_mheap_malloc", ty2, ty1, c0MheapMallocSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (mem_indWp4_of_coreCert_e7 mem_coreCert_malloc_e7) h

/-- Enter `"lk_ind_check_dup_lparams"` into `lkIndPreK 40`. -/
theorem lkIndPre40_enter_check_dup_lparams {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {pool lpsPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndCheckDupLParamsSpec (pool, lpsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 40 Γext Ψ ro "lk_ind_check_dup_lparams" ty2 [i32] (pool, lpsPtr, ()) m Q X :=
  lkIndPreK_enter_w4 (k := 40)
    (e := ⟨"lk_ind_check_dup_lparams", ty2, [i32], lkIndCheckDupLParamsSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_dupLParams_e7 h

/-- Enter `"lk_ind_init_k_target"` into `lkIndPreK 40`. -/
theorem lkIndPre40_enter_init_k_target {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndInitKTargetSpec (st, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 40 Γext Ψ ro "lk_ind_init_k_target" ty1 [i32] (st, ()) m Q X :=
  lkIndPreK_enter_w4 (k := 40)
    (e := ⟨"lk_ind_init_k_target", ty1, [i32], lkIndInitKTargetSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_initKTarget_e7 h

/-- Enter `"lk_ind_check_large_elim"` into `lkIndPreK 40`. -/
theorem lkIndPre40_enter_check_large_elim {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndCheckLargeElimSpec (st, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 40 Γext Ψ ro "lk_ind_check_large_elim" ty1 [i32] (st, ()) m Q X :=
  lkIndPreK_enter_w4 (k := 40)
    (e := ⟨"lk_ind_check_large_elim", ty1, [i32], lkIndCheckLargeElimSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_checkLargeElim_e7 h

/-- Enter `"lk_ind_init_elim_level"` (step 34) into `lkIndPreK 40`. -/
theorem lkIndPre40_enter_init_elim_level {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndInitElimLevelSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" ty1 ty1)
      (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after" ty3 ty1)
      (st, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 40 Γext Ψ ro "lk_ind_init_elim_level" ty1 [i32] (st, ()) m Q X := by
  have hsp : (lkIndSteps (Ψ ro)).take 40 =
      (lkIndSteps (Ψ ro)).take 34 ++
      ⟨lk_ind_init_elim_level, fun Γ =>
        lkIndInitElimLevelSpec (Env.InductiveWp5.cSpec Γ "lk_ind_mk_u_name" ty1 ty1)
          (Env.InductiveWp5.cSpec Γ "lk_name_append_index_after" ty3 ty1)⟩ ::
      ((lkIndSteps (Ψ ro)).take 40).drop 35 := rfl
  dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_e7
    (by rw [lkIndSteps_drop_take_names_e7]; exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h

/-- Enter `"lk_env_update_clean_induct_block"` (in `Γext`) into `lkIndPreK 40`. -/
theorem lkIndPre40_enter_update_clean_block {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt pool envPtr addD addSz : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {X : XPost}
    (h : Γext "lk_env_update_clean_induct_block" ty5 [i32]
      (rt, pool, envPtr, addD, addSz, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 40 Γext Ψ ro "lk_env_update_clean_induct_block" ty5 [i32]
      (rt, pool, envPtr, addD, addSz, ()) m Q X := by
  have hni40 : "lk_env_update_clean_induct_block" ∉
      ((lkIndSteps (Ψ ro)).take 40).map (·.fn.name) := by
    rw [lkIndSteps_take_names_e7]; exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)
  dsimp only [lkIndPreK]
  rw [Env.InductiveWp5.envFold_notin _ _ "lk_env_update_clean_induct_block" ty5 [i32] hni40]
  dsimp only [lkIndBaseEnv]
  rw [ite_eq_right (sym_not_mem_of_any_false_e7 (by t_kernel_rfl)),
    ite_eq_right (list_not_mem_of_any_false_e7 (by t_kernel_rfl))]
  refine ⟨Q, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨list_not_mem_of_any_false_e7 (by t_kernel_rfl), h⟩))))), fun _ _ hx => hx⟩

/-- Exact enter lemmas for all `8` `lean__add_inductive_fn__*` methods in `lkIndPreK 40`. -/
theorem lkIndPre40_enter_run_methods {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} :
    (∀ {rt st m Q X}, lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro) (rt, st, ()) m Q
      (fun _ _ _ _ => False) →
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__check_inductive_types" ty2 tyExpV
        (rt, st, ()) m Q X) ∧
    (∀ {rt st m Q X}, lkAddIndInitProjsEtaSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
        ty2 [.bool, .bool, i32]) (rt, st, ()) m Q (fun _ _ _ _ => False) →
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__init_projs_eta" ty2 tyExpV
        (rt, st, ()) m Q X) ∧
    (∀ {rt st m Q X}, lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro) (rt, st, ()) m Q
      (fun _ _ _ _ => False) →
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__check_constructors" ty2 tyExpV
        (rt, st, ()) m Q X) ∧
    (∀ {rt st m Q X}, lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro) (rt, st, ()) m Q
      (fun _ _ _ _ => False) →
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__declare_inductive_types" ty2 tyExpV
        (rt, st, ()) m Q X) ∧
    (∀ {rt st m Q X}, lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro) (rt, st, ()) m Q
      (fun _ _ _ _ => False) →
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__declare_constructors" ty2 tyExpV
        (rt, st, ()) m Q X) ∧
    (∀ {rt st m Q X}, lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro) (rt, st, ()) m Q
      (fun _ _ _ _ => False) →
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__mk_rec_infos" ty2 tyExpV
        (rt, st, ()) m Q X) ∧
    (∀ {rt st m Q X}, lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, st, ()) m Q
      (fun _ _ _ _ => False) →
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__declare_recursors" ty2 tyExpV
        (rt, st, ()) m Q X) ∧
    (∀ {rt st m Q X}, lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, st, ()) m Q
      (fun _ _ _ _ => False) →
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__check_recursors" ty2 tyExpV
        (rt, st, ()) m Q X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 28 ++
        ⟨lean__add_inductive_fn__check_inductive_types, lkAddIndCheckTypesSpec⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 29 := rfl
    dsimp only [lkIndPreK]; rw [hsp]
    exact envFold_enter_i_e7
      (by rw [lkIndSteps_drop_take_names_e7]
          exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 35 ++
        ⟨lean__add_inductive_fn__init_projs_eta, fun Γ =>
          lkAddIndInitProjsEtaSpec (Env.InductiveWp5.cSpec Γ "lean__add_inductive_fn__is_rec"
            ty2 [.bool, .bool, i32])⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 36 := rfl
    dsimp only [lkIndPreK]; rw [hsp]
    exact envFold_enter_i_e7
      (by rw [lkIndSteps_drop_take_names_e7]
          exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 32 ++
        ⟨lean__add_inductive_fn__check_constructors, lkAddIndChkCtorsSpec⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 33 := rfl
    dsimp only [lkIndPreK]; rw [hsp]
    exact envFold_enter_i_e7
      (by rw [lkIndSteps_drop_take_names_e7]
          exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 30 ++
        ⟨lean__add_inductive_fn__declare_inductive_types, lkAddIndDeclareTypesSpec⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 31 := rfl
    dsimp only [lkIndPreK]; rw [hsp]
    exact envFold_enter_i_e7
      (by rw [lkIndSteps_drop_take_names_e7]
          exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 33 ++
        ⟨lean__add_inductive_fn__declare_constructors, lkAddIndDeclareCtorsSpec⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 34 := rfl
    dsimp only [lkIndPreK]; rw [hsp]
    exact envFold_enter_i_e7
      (by rw [lkIndSteps_drop_take_names_e7]
          exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 36 ++
        ⟨lean__add_inductive_fn__mk_rec_infos, lkAddIndMkRecInfosSpec⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 37 := rfl
    dsimp only [lkIndPreK]; rw [hsp]
    exact envFold_enter_i_e7
      (by rw [lkIndSteps_drop_take_names_e7]
          exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 38 ++
        ⟨lean__add_inductive_fn__declare_recursors, lkAddIndDeclRecsSpec⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 39 := rfl
    dsimp only [lkIndPreK]; rw [hsp]
    exact envFold_enter_i_e7
      (by rw [lkIndSteps_drop_take_names_e7]
          exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h
  · intro rt st m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 39 ++
        ⟨lean__add_inductive_fn__check_recursors, lkAddIndChkRecsSpec⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 40 := rfl
    dsimp only [lkIndPreK]; rw [hsp]
    exact envFold_enter_i_e7
      (by rw [lkIndSteps_drop_take_names_e7]
          exact list_not_mem_of_any_false_e7 (by t_kernel_rfl)) h

/-! ## 3. Spatial Framing & Read-Only Preservation Primitives over `sfOpsLkHeapDenFramedH` -/

/-- Any `LkLiveHeapExtCore rt H ⋆ F` containing a `LiveDeclIn H p (.inductDecl lps np tys false)`
immediately yields `SfIndDeclAt rt lps np tys m p`. -/
theorem sfIndDeclAt_of_extCore_liveDecl {rt p : BitVec 64} {H : LkHeapMap}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hCore : (LkLiveHeapExtCore rt H ⋆ F) m)
    (hDecl : LiveDeclIn H p (.inductDecl lps np tys false)) :
    SfIndDeclAt rt lps np tys m p :=
  ⟨H, lkLiveHeapExtCore_to_inv hCore, hDecl⟩

/-- Read-only `lk_is_scalar` preservation on `lkIndNestedPre23 Γext Ψ ro` (0 extra hyps). -/
theorem lkIndNestedPre23_is_scalar_pres {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {envPtr declPtr x : BitVec 64} {lkenv : LkEnv} {m : Mem 64} {K : BitVec 32 → Mem 64 → Prop}
    (hDen : den.denEnv m envPtr lkenv) (hDecl : DenIndDecl m declPtr)
    (hCall : Env.InductiveNestedWp2.cCall1 (lkIndNestedPre23 Γext Ψ ro) "lk_is_scalar"
      ty1 i32 (x, ()) K m) :
    Env.InductiveNestedWp2.cCall1 (lkIndNestedPre23 Γext Ψ ro) "lk_is_scalar"
      ty1 i32 (x, ()) (fun r m' => K r m' ∧ den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr)
      m := by
  rcases hCall with ⟨Q0, hc, hQ0⟩
  have hRes := hQ0 _ _ (lkIndNestedPre23_unwrap_isScalar hc)
  exact ⟨fun (r, ()) m' => r = (if isTaggedScalar x then 1#32 else 0#32) ∧ m' = m,
    lkIndNestedPre23_enter_isScalar ⟨rfl, rfl⟩,
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst r; subst m'; exact ⟨hRes, hDen, hDecl⟩⟩

/-- Read-only `lk_decl_kind` preservation on `lkIndNestedPre23 Γext Ψ ro` (0 extra hyps). -/
theorem lkIndNestedPre23_decl_kind_pres {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {envPtr declPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64} {K : BitVec 32 → Mem 64 → Prop}
    (hDen : den.denEnv m envPtr lkenv) (hDecl : DenIndDecl m declPtr)
    (hCall : Env.InductiveNestedWp2.cCall1 (lkIndNestedPre23 Γext Ψ ro) "lk_decl_kind"
      ty1 i32 (declPtr, ()) K m) :
    Env.InductiveNestedWp2.cCall1 (lkIndNestedPre23 Γext Ψ ro) "lk_decl_kind"
      ty1 i32 (declPtr, ())
      (fun r m' => K r m' ∧ den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr) m := by
  rcases hCall with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hTag, hQ1⟩ := lkIndNestedPre23_unwrap_declKind hc
  refine ⟨fun (r, ()) m' => Q1 (r, ()) m' ∧ m' = m, lkIndNestedPre23_enter_declKind ?_,
    fun ⟨r, ⟨⟩⟩ m' ⟨hq1, hm'⟩ => by subst m'; exact ⟨hQ0 _ _ (hQ1 _ _ hq1), hDen, hDecl⟩⟩
  dsimp only [lkObjTagSpec] at hTag ⊢
  by_cases hsc : isTaggedScalar declPtr = true
  · rw [ite_eq_left hsc] at hTag ⊢; exact ⟨hTag, rfl⟩
  · rw [ite_eq_right hsc] at hTag ⊢
    rcases hTag with ⟨hdr, R, hmH, hq1⟩; exact ⟨hdr, R, hmH, hq1, rfl⟩

/-- Read-only `lk_decl_induct_nparams` preservation on `lkIndNestedPre23 Γext Ψ ro` (0 hyps). -/
theorem lkIndNestedPre23_decl_nparams_pres {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {envPtr declPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64} {K : BitVec 64 → Mem 64 → Prop}
    (hDen : den.denEnv m envPtr lkenv) (hDecl : DenIndDecl m declPtr)
    (hCall : Env.InductiveNestedWp2.cCall1 (lkIndNestedPre23 Γext Ψ ro) "lk_decl_induct_nparams"
      ty1 i64 (declPtr, ()) K m) :
    Env.InductiveNestedWp2.cCall1 (lkIndNestedPre23 Γext Ψ ro) "lk_decl_induct_nparams"
      ty1 i64 (declPtr, ())
      (fun r m' => K r m' ∧ den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr) m := by
  rcases hCall with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hFg, hQ1⟩ := lkIndNestedPre23_unwrap_nparams hc
  refine ⟨fun (r, ()) m' => Q1 (r, ()) m' ∧ m' = m, lkIndNestedPre23_enter_nparams ?_,
    fun ⟨r, ⟨⟩⟩ m' ⟨hq1, hm'⟩ => by subst m'; exact ⟨hQ0 _ _ (hQ1 _ _ hq1), hDen, hDecl⟩⟩
  dsimp only [lkFieldGetSpec] at hFg ⊢
  rcases hFg with ⟨v, R, hmV, hq1⟩; exact ⟨v, R, hmV, hq1, rfl⟩

/-- `lkDecCoreSpec` on `0#64` or any tagged scalar (`1#64`, etc.) is a pure no-op. -/
theorem lkDecCoreSpec_scalar_pres {rt o : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} (hSc : o = 0#64 ∨ isTaggedScalar o = true) (hP : P m)
    (hDec : lkDecCoreSpec (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    lkDecCoreSpec (rt, o, ()) m (fun r m' => Q r m' ∧ P m' ∧ m' = m)
      (fun _ _ _ _ => False) := by
  have hNoneOfInv : ∀ {H_heap : LkHeapMap} {H_persist : LkPersistMap} {F : Mem 64 → Prop},
      (LkTwoZoneInv rt H_heap H_persist ⋆ F) m → H_heap o = none := by
    intro H_heap H_persist F hInv
    cases hEq : H_heap o with
    | none => rfl
    | some eo =>
      obtain ⟨_, _, _, _, ⟨_, hZoneP⟩, _⟩ := sep_iff.mp hInv
      obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hObjWf, _⟩, _⟩ :=
        sep_iff.mp hZoneP
      have hw := hObjWf o eo (Or.inl hEq)
      rcases hSc with rfl | hsc
      · exact absurd rfl hw.1
      · rw [hw.2.1] at hsc; cases hsc
  have hDecAt : ∀ {H_heap : LkHeapMap}, H_heap o = none → H_heap.decSharedAt o = H_heap := by
    intro H_heap hNone
    dsimp only [LkHeapMap.decSharedAt]; rw [hNone]
  have hQ : Q (0#32, ()) m := by
    rcases hDec with hFull | hNf
    · rcases hFull with hD | hU
      · rcases hD with ⟨H_heap, H_persist, F, hInv, hbr⟩
        have hNone := hNoneOfInv hInv
        rcases hbr with ⟨_, _, hq⟩ | ⟨_, hk⟩ | ⟨eo, _, _, hSome, _⟩
        · exact hq
        · rw [hDecAt hNone] at hk; exact hk m (fun _ hx => hx) hInv
        · rw [hNone] at hSome; cases hSome
      · rcases hU with ⟨H_heap, H_persist, F, hInv, hbr⟩
        have hNone := hNoneOfInv hInv
        rcases hbr with ⟨_, _, hq⟩ | ⟨_, hk⟩ | ⟨eo, _, _, hSome, _⟩
        · exact hq
        · rw [hDecAt hNone] at hk; exact hk m hInv
        · rw [hNone] at hSome; cases hSome
    · dsimp only [lkDecNonFreeSpec] at hNf; rw [ite_eq_left hSc] at hNf; exact hNf
  refine Or.inr ?_
  dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_left hSc]
  exact ⟨hQ, hP, rfl⟩

/-- `lkIndObjVecDestroySpec` on an empty (`data = 0#64`) `LkIndObjVec` preserves any disjoint
frame `P` (writing `0, 0, 0` in place inside the 24-byte header). -/
theorem lkIndObjVecDestroySpec_empty_pres {rt v sz cap : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hvNe : v ≠ 0#64) (hMem : (lkIndObjVecMem v 0#64 sz cap ⋆ P) m)
    (hDest : lkIndObjVecDestroySpec (rt, v, ()) m Q (fun _ _ _ _ => False)) :
    lkIndObjVecDestroySpec (rt, v, ()) m
      (fun () m' => Q () m' ∧ (lkIndObjVecMem v 0#64 0#64 0#64 ⋆ P) m')
      (fun _ _ _ _ => False) := by
  dsimp only [lkIndObjVecDestroySpec] at hDest ⊢
  rw [ite_eq_right hvNe] at hDest ⊢
  rcases hDest with ⟨data, sz0, cap0, hbr⟩
  have hData0 : data = 0#64 := by
    by_cases hd : data = 0#64
    · exact hd
    · rw [ite_eq_right hd] at hbr
      rcases hbr with ⟨xs, ac, _, _, _, hch⟩
      have hKeep : ∃ Rk, (lkIndObjVecMem v data sz0 cap0 ⋆ Rk) m := by
        cases xs with
        | nil => rcases hch.1 with ⟨Rk, hmK⟩; exact ⟨_, by fperm hmK⟩
        | cons _ _ => rcases hch.1 with ⟨Rk, hmK⟩; exact ⟨_, by fperm hmK⟩
      rcases hKeep with ⟨Rk, hmK⟩
      exact False.elim (hd (sfCell64_agree
        (by unfold lkIndObjVecMem at hmK; fperm hmK)
        (by unfold lkIndObjVecMem at hMem; fperm hMem)))
  subst hData0
  rw [ite_eq_left rfl] at hbr
  rcases hbr with ⟨R0, hm0, hk0⟩
  have hSzEq : sz0 = sz := sfCell64_agree
    (by unfold lkIndObjVecMem at hm0; fperm hm0)
    (by unfold lkIndObjVecMem at hMem; fperm hMem)
  have hCapEq : cap0 = cap := sfCell64_agree
    (by unfold lkIndObjVecMem at hm0; fperm hm0)
    (by unfold lkIndObjVecMem at hMem; fperm hMem)
  subst sz0; subst cap0
  have hfd : HasFixedDom (lkIndObjVecMem v 0#64 sz cap)
      (fun k => ((∃ i < 8, k = v + BitVec.ofNat 64 i) ∨
        (∃ i < 8, k = v + 8#64 + BitVec.ofNat 64 i)) ∨
        (∃ i < 8, k = v + 16#64 + BitVec.ofNat 64 i)) :=
    hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_cell64 v 0#64)
      (hasFixedDom_cell64 (v + 8#64) sz)) (hasFixedDom_cell64 (v + 16#64) cap)
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hMem
  obtain ⟨mR0, hmR0, hR0m⟩ := sep_tighten_r hm0
  have hmEq : mP = mR0 := sep_fixedDom_cancel hfd hfd hmP hmR0
  refine ⟨0#64, sz, cap, ?_⟩
  rw [ite_eq_left rfl]
  exact ⟨Eq mP, hmP, fun m1 hm1 =>
    ⟨hk0 m1 (sep_mono_r (fun _ h => h ▸ (hmEq ▸ hR0m)) hm1),
     sep_mono_r (fun _ h => h ▸ hPmP) hm1⟩⟩

/-- `lkLctxDestroySpec` on an empty (`head = 1#64`) `LkLocalCtx` preserves disjoint `P`. -/
theorem lkLctxDestroySpec_empty_pres {rt lctx numIdx pool : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hMem : (lkLocalCtxMem lctx 1#64 numIdx pool ⋆ P) m)
    (hDest : lkLctxDestroySpec (rt, lctx, ()) m Q (fun _ _ _ _ => False)) :
    lkLctxDestroySpec (rt, lctx, ()) m
      (fun () m' => Q () m' ∧ (lkLocalCtxMem lctx 1#64 0#64 pool ⋆ P) m')
      (fun _ _ _ _ => False) := by
  dsimp only [lkLctxDestroySpec] at hDest ⊢
  rcases hDest with ⟨hd0, ni0, p0, R0, hm0, hk0⟩
  have hHd : hd0 = 1#64 := sfCell64_agree
    (by unfold lkLocalCtxMem at hm0; fperm hm0)
    (by unfold lkLocalCtxMem at hMem; fperm hMem)
  have hNi : ni0 = numIdx := sfCell64_agree
    (by unfold lkLocalCtxMem at hm0; fperm hm0)
    (by unfold lkLocalCtxMem at hMem; fperm hMem)
  have hPl : p0 = pool := sfCell64_agree
    (by unfold lkLocalCtxMem at hm0; fperm hm0)
    (by unfold lkLocalCtxMem at hMem; fperm hMem)
  subst hd0; subst ni0; subst p0
  have hfd : HasFixedDom (lkLocalCtxMem lctx 1#64 numIdx pool)
      (fun k => ((∃ i < 8, k = lctx + BitVec.ofNat 64 i) ∨
        (∃ i < 8, k = lctx + 8#64 + BitVec.ofNat 64 i)) ∨
        (∃ i < 8, k = lctx + 16#64 + BitVec.ofNat 64 i)) :=
    hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_cell64 lctx 1#64)
      (hasFixedDom_cell64 (lctx + 8#64) numIdx)) (hasFixedDom_cell64 (lctx + 16#64) pool)
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hMem
  obtain ⟨mR0, hmR0, hR0m⟩ := sep_tighten_r hm0
  have hmEq : mP = mR0 := sep_fixedDom_cancel hfd hfd hmP hmR0
  refine ⟨1#64, numIdx, pool, Eq mP, hmP, fun m1 hm1 => ?_⟩
  have hDec := lkDecCoreSpec_scalar_pres (Or.inr rfl)
    (sep_mono_r (fun _ h => h ▸ hPmP) hm1)
    (hk0 m1 (sep_mono_r (fun _ h => h ▸ (hmEq ▸ hR0m)) hm1))
  exact lkDecCoreSpec_mono _ _ _ _ _ _ hDec fun _ m' ⟨hq, hp, _⟩ => ⟨hq, hp⟩

/-- `c0MheapMallocSpec` scratch allocation framing over `LkLiveHeapExtCore rt H ⋆ P`, preserving
`SfScratchOwned (sfScratchOwn rt) kept` (delegating directly to `sfMHeapExtFrameOk_real`). -/
theorem sfLiveExtCore_malloc_scratch {rt sz : BitVec 64} {H : LkHeapMap}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post ty1}
    (hszPos : 0 < sz.toNat)
    (hCore : (LkLiveHeapExtCore rt H ⋆ P) m)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hMal : c0MheapMallocSpec (rt, sz, ()) m Q (fun _ _ _ _ => False)) :
    c0MheapMallocSpec (rt, sz, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 →
          (LkLiveHeapExtCore rt H ⋆ region p sz.toNat ⋆ sfScratchPad sz p ⋆ P) m' ∧
          sfScratchOwn rt sz p m' ∧
          SfScratchOwned (sfScratchOwn rt) kept m' ∧
          ∀ bp ∈ kept, p ≠ bp.2))
      (fun _ _ _ _ => False) :=
  (sfMHeapExtFrameOk_real rt).mal_pres hszPos hCore hOwn hMal

/-- `c0MheapFreeSpec` scratch free framing over `LkLiveHeapExtCore rt H ⋆ region p sz.toNat ⋆
sfScratchPad sz p ⋆ P`, preserving `SfScratchOwned (sfScratchOwn rt) kept`. -/
theorem sfLiveExtCore_free_scratch {rt sz p : BitVec 64} {H : LkHeapMap}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post []}
    (hszPos : 0 < sz.toNat) (hpNe : p ≠ 0#64)
    (hCore : (LkLiveHeapExtCore rt H ⋆ region p sz.toNat ⋆ sfScratchPad sz p ⋆ P) m)
    (hOwnP : sfScratchOwn rt sz p m)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hNeKept : ∀ bp ∈ kept, bp.2 ≠ p)
    (hFree : c0MheapFreeSpec (rt, p, ()) m Q (fun _ _ _ _ => False)) :
    c0MheapFreeSpec (rt, p, ()) m
      (fun () m' => Q () m' ∧ (LkLiveHeapExtCore rt H ⋆ P) m' ∧
        SfScratchOwned (sfScratchOwn rt) kept m')
      (fun _ _ _ _ => False) :=
  (sfMHeapExtFrameOk_real rt).free_pres hszPos hpNe hCore hOwnP hOwn hNeKept hFree

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 lkIndNestedPreK
#assert_std3 lkIndNestedPre23_eq_preK
#assert_std3 lkIndNestedPre23_unwrap_isScalar
#assert_std3 lkIndNestedPre23_enter_isScalar
#assert_std3 lkIndNestedPre23_unwrap_dec
#assert_std3 lkIndNestedPre23_enter_dec
#assert_std3 lkIndNestedPre23_unwrap_declKind
#assert_std3 lkIndNestedPre23_enter_declKind
#assert_std3 lkIndNestedPre23_unwrap_nparams
#assert_std3 lkIndNestedPre23_enter_nparams
#assert_std3 lkIndNestedPre23_unwrap_precheck
#assert_std3 lkIndNestedPre23_enter_precheck
#assert_std3 lkIndNestedPre23_unwrap_nestedStateDestroy
#assert_std3 lkIndNestedPre23_enter_nestedStateDestroy
#assert_std3 lkIndNestedPre23_unwrap_nestedStateNew
#assert_std3 lkIndNestedPre23_enter_nestedStateNew
#assert_std3 lkIndNestedPre23_unwrap_nestedRun
#assert_std3 lkIndNestedPre23_enter_nestedRun
#assert_std3 lkIndPre41_enter_state_new
#assert_std3 lkIndPre13_unwrap_malloc
#assert_std3 lkIndPre13_enter_malloc
#assert_std3 lkIndPre40_enter_check_dup_lparams
#assert_std3 lkIndPre40_enter_init_k_target
#assert_std3 lkIndPre40_enter_check_large_elim
#assert_std3 lkIndPre40_enter_init_elim_level
#assert_std3 lkIndPre40_enter_update_clean_block
#assert_std3 lkIndPre40_enter_run_methods
#assert_std3 sfIndDeclAt_of_extCore_liveDecl
#assert_std3 lkIndNestedPre23_is_scalar_pres
#assert_std3 lkIndNestedPre23_decl_kind_pres
#assert_std3 lkIndNestedPre23_decl_nparams_pres
#assert_std3 lkDecCoreSpec_scalar_pres
#assert_std3 lkIndObjVecDestroySpec_empty_pres
#assert_std3 lkLctxDestroySpec_empty_pres
#assert_std3 sfLiveExtCore_malloc_scratch
#assert_std3 sfLiveExtCore_free_scratch
