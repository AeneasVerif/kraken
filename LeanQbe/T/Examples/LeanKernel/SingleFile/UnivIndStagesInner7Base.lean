/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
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
# Wave-E6 Inductive Inner Stages Base (`SingleFile/UnivIndStagesInner7Base`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
foundational shard for discharging `SfIndCoreStagesInner7` (`UnivAddIndCoreEntry7Stages`):

1. Exact unwrap/enter lemmas on `lkIndPreK 13` for all `lk_ind_state_new` callees
   (`lk_decl_induct_nparams`, `lk_decl_induct_types`, `lk_unbox`, `lk_dec`, `lk_list_head`,
   `lk_list_tail`, `lk_ind_objvec_init`, `lk_ind_objvec_push_borrowed`, `lk_ind_mk_ind_fresh_name`,
   `lk_ind_state_destroy`, `lk_lctx_init`, `lk_ngen_init`, `lk_decl_induct_lparams`,
   `lk_decl_is_unsafe_induct`) and on `lkIndPreK 34` for `lk_ind_init_elim_level` callees
   (`lk_ind_mk_u_name`, `lk_name_append_index_after`), valid for arbitrary `(Γext, Ψ, ro)`!
2. Exact inverse `288`-byte split `sfRegion288_to_indStateInit` converting a fresh
   `region st 288` from `c0_mheap_malloc` into exact `LkIndState` cells and sub-regions
   (`lk_lctx_init`, `4 × lk_ind_objvec_init`).
3. Pure spatial framing lemmas for `mWr64`, `mWr32`, `mRd64`, `mRd32`, `lkIndObjVecInitSpec`,
   and `lkLctxInitSpec`. -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgNameHyg (lkNameAppendIndexAfterSpec)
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
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndStagesInner7Base leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)

/-! ## Private `Env.ofTable` / `lkIndPreK` Infrastructure -/

private theorem list_not_mem_any_false_s7.{u} {α : Type u} {xs : List α} {p : α → Bool}
    (h : xs.any p = false) {x : α} (hx : x ∈ xs) : p x = false := by
  induction xs with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hx with rfl | ht
    · exact h.1
    · exact ih h.2 ht

private theorem fn_not_mem_any_false_s7 {fns : List Fn} {nm : Sym}
    (h : (fns.any fun g => g.name == nm) = false) : nm ∉ fns.map Fn.name := by
  intro hm
  rcases List.mem_map.mp hm with ⟨g, hg, hgn⟩
  have h1 := list_not_mem_any_false_s7 h hg
  rw [hgn, beq_self_eq_true] at h1
  cases h1

private theorem fn_mem_any_true_s7 {fns : List Fn} {nm : Sym}
    (h : (fns.any fun g => g.name == nm) = true) : nm ∈ fns.map Fn.name := by
  rcases List.any_eq_true.mp h with ⟨g, hg, hgn⟩
  exact List.mem_map.mpr ⟨g, hg, beq_iff_eq.mp hgn⟩

private theorem sym_not_mem_any_false_s7 {ns : List Sym} {nm : Sym}
    (h : (ns.any fun n => n == nm) = false) : nm ∉ ns := by
  intro hm
  have h1 := list_not_mem_any_false_s7 h hm
  rw [beq_self_eq_true] at h1
  cases h1

private theorem ofTable_mem_names_s7 (specs : List SpecEntry) {nm as bs xs m Q X}
    (h : Env.ofTable specs nm as bs xs m Q X) : nm ∈ specs.map SpecEntry.name := by
  induction specs with
  | nil => cases h
  | cons e rest ih =>
    rcases h with ⟨⟨rfl, _, _⟩, _⟩ | ⟨_, h2⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h2)

private theorem ofTable_notin_mod_s7 {M : LeanQbe.T.Module} {specs : List SpecEntry}
    (hsigs : specs.map SpecEntry.sig = M.fns.map Fn.sig) {nm : Sym}
    (hni : (M.fns.any fun g => g.name == nm) = false) {as bs xs m Q X}
    (h : Env.ofTable specs nm as bs xs m Q X) : False := by
  have hm := ofTable_mem_names_s7 specs h
  have hnames : specs.map SpecEntry.name = M.fns.map Fn.name := by
    have h' := congrArg (List.map Prod.fst) hsigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h'
  rw [hnames] at hm
  exact fn_not_mem_any_false_s7 hni hm

private theorem ofTable_extract_s7 {tbl : List SpecEntry} {e : SpecEntry}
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

private theorem ofTable_enter_s7 {tbl : List SpecEntry} {e : SpecEntry}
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

private theorem nodup_of_sigs_s7 {M : LeanQbe.T.Module} {tbl : List SpecEntry}
    (hac : M.checkAcyclicTrie = true) (hsigs : tbl.map SpecEntry.sig = M.fns.map Fn.sig) :
    (tbl.map (·.name)).Nodup :=
  nodup_of_checkAcyclicTrie hac
    (by have h := congrArg (List.map Prod.fst) hsigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem envFoldI_append_cons_s7 (Γ₀ : Env) (pre : List Env.InductiveWp5.EnvStep)
    (s : Env.InductiveWp5.EnvStep) (post : List Env.InductiveWp5.EnvStep) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) =
      Env.InductiveWp5.envFold
        (Env.InductiveWp5.envBind (Env.InductiveWp5.envFold Γ₀ pre)
          s.fn.name s.fn.as s.fn.rs (s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre)))
        post := by
  induction pre generalizing Γ₀ with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem envFold_extract_i_s7 {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep} (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X) :
    ∃ Q' : Post s.fn.rs,
      s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rw [envFoldI_append_cons_s7,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni] at h
  dsimp only [Env.InductiveWp5.envBind] at h
  simp only [and_self, ↓reduceDIte] at h
  exact h

private theorem envFold_enter_i_s7 {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep} (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q (fun _ _ _ _ => False)) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X := by
  rw [envFoldI_append_cons_s7,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni]
  dsimp only [Env.InductiveWp5.envBind]
  simp only [and_self, ↓reduceDIte]
  exact ⟨Q, h, fun _ _ hx => hx⟩

private theorem lkIndSteps_all_names_s7 (Ψ : CodeSpecEnv) :
    (lkIndSteps Ψ).map (·.fn.name) = (lkIndDecl6_fns ++ lkIndRem37_fns).map Fn.name := by
  change (lkIndSteps Ψ).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
  rw [← List.map_map]; rfl

private theorem lkIndSteps_drop_take_names_s7 (Ψ : CodeSpecEnv) (d t : Nat) :
    (((lkIndSteps Ψ).take t).drop d).map (·.fn.name) =
      (((lkIndDecl6_fns ++ lkIndRem37_fns).take t).drop d).map Fn.name := by
  rw [List.map_drop, List.map_take, lkIndSteps_all_names_s7, ← List.map_take, ← List.map_drop]

private theorem lkIndSteps_take_names_s7 (Ψ : CodeSpecEnv) (t : Nat) :
    ((lkIndSteps Ψ).take t).map (·.fn.name) =
      ((lkIndDecl6_fns ++ lkIndRem37_fns).take t).map Fn.name := by
  simpa using lkIndSteps_drop_take_names_s7 Ψ 0 t

private theorem lkIndPreK_unwrap_w4_s7 {k : Nat} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {e : SpecEntry}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hInW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = true)
    (hW4 : e ∈ lkIndWp4CertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs}
    (h : lkIndPreK k Γext Ψ ro e.name e.as e.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post e.rs, e.eff xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  have hniK' : e.name ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_s7]; exact fn_not_mem_any_false_s7 hniK
  dsimp only [lkIndPreK] at h
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniK'] at h
  dsimp only [lkIndBaseEnv] at h
  rw [ite_eq_right (sym_not_mem_any_false_s7 hniOwn),
    ite_eq_left (fn_mem_any_true_s7 hInW4)] at h
  rcases h with ⟨Q1, X1, hw4, hQ1, hX1⟩
  have hX1f : X1 = fun _ _ _ _ => False := by
    funext s a r m'; exact propext ⟨hX1 s a r m', False.elim⟩
  subst hX1f
  exact ⟨Q1, ofTable_extract_s7
    (nodup_of_sigs_s7 lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs) hW4 hw4, hQ1⟩

private theorem lkIndPreK_enter_w4_s7 {k : Nat} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {e : SpecEntry}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hInW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = true)
    (hW4 : e ∈ lkIndWp4CertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : e.eff xs m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro e.name e.as e.rs xs m Q X := by
  have hniK' : e.name ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_s7]; exact fn_not_mem_any_false_s7 hniK
  dsimp only [lkIndPreK]
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniK']
  dsimp only [lkIndBaseEnv]
  rw [ite_eq_right (sym_not_mem_any_false_s7 hniOwn),
    ite_eq_left (fn_mem_any_true_s7 hInW4)]
  exact ⟨Q, fun _ _ _ _ => False,
    ofTable_enter_s7 (nodup_of_sigs_s7 lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs)
      hW4 h,
    fun _ _ hx => hx, fun _ _ _ _ hx => False.elim hx⟩

private theorem lkIndPreK_unwrap_base0_s7 {k : Nat} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {e : SpecEntry}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hniW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = false)
    (hExt : ∀ {xs m Q X}, lkFullBase0Env Γext e.name e.as e.rs xs m Q X → e.eff xs m Q X)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs}
    (h : lkIndPreK k Γext Ψ ro e.name e.as e.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post e.rs, e.eff xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  have hniK' : e.name ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_s7]; exact fn_not_mem_any_false_s7 hniK
  dsimp only [lkIndPreK] at h
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniK'] at h
  dsimp only [lkIndBaseEnv] at h
  rw [ite_eq_right (sym_not_mem_any_false_s7 hniOwn),
    ite_eq_right (fn_not_mem_any_false_s7 hniW4)] at h
  rcases h with ⟨Q1, hb, hQ1⟩
  exact ⟨Q1, hExt hb, hQ1⟩

private theorem lkIndPreK_enter_base0_s7 {k : Nat} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {e : SpecEntry}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hniW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = false)
    (hEnt : ∀ {xs m Q}, e.eff xs m Q (fun _ _ _ _ => False) →
      lkFullBase0Env Γext e.name e.as e.rs xs m Q (fun _ _ _ _ => False))
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : e.eff xs m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro e.name e.as e.rs xs m Q X := by
  have hniK' : e.name ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_s7]; exact fn_not_mem_any_false_s7 hniK
  dsimp only [lkIndPreK]
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniK']
  dsimp only [lkIndBaseEnv]
  rw [ite_eq_right (sym_not_mem_any_false_s7 hniOwn),
    ite_eq_right (fn_not_mem_any_false_s7 hniW4)]
  exact ⟨Q, hEnt h, fun _ _ hx => hx⟩

private theorem mem_indWp4_of_coreCert_s7 {e : SpecEntry} (h : e ∈ lkCoreCertSpecs) :
    e ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

private theorem mem_indWp4_unbox_s7 :
    ⟨"lk_unbox", ty1, ty1, lkUnboxSpec, false⟩ ∈ lkIndWp4CertSpecs := by
  refine mem_indWp4_of_coreCert_s7 ?_
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 2) rfl))))

private theorem mem_indWp4_dec_s7 :
    ⟨"lk_dec", ty2, [i32], lkDecCoreSpec, false⟩ ∈ lkIndWp4CertSpecs := by
  refine mem_indWp4_of_coreCert_s7 ?_
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 11) rfl))))

private theorem mem_indWp4_listHead_s7 :
    ⟨"lk_list_head", ty1, ty1, lkListHeadSpec, false⟩ ∈ lkIndWp4CertSpecs := by
  refine mem_indWp4_of_coreCert_s7 ?_
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_of_getElem? (i := 7) rfl)))

private theorem mem_indWp4_listTail_s7 :
    ⟨"lk_list_tail", ty1, ty1, lkListTailSpec, false⟩ ∈ lkIndWp4CertSpecs := by
  refine mem_indWp4_of_coreCert_s7 ?_
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_of_getElem? (i := 8) rfl)))

private theorem mem_indWp4_objvecInit_s7 :
    ⟨"lk_ind_objvec_init", ty1, [], lkIndObjVecInitSpec, false⟩ ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 0) rfl))))

private theorem mem_indWp4_objvecPushB_s7 :
    ⟨"lk_ind_objvec_push_borrowed", ty3, [i32], lkIndObjVecPushBorrowedSpec, false⟩ ∈
      lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 2) rfl))

private theorem mem_indWp4_mkIndFresh_s7 :
    ⟨"lk_ind_mk_ind_fresh_name", ty1, ty1, lkIndMkAsciiNameSpec lkIndFreshBytes, false⟩ ∈
      lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 5) rfl))

private theorem mem_indWp4_mkUName_s7 :
    ⟨"lk_ind_mk_u_name", ty1, ty1, lkIndMkAsciiNameSpec lkUBytes, false⟩ ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 7) rfl))

private theorem mem_indWp4_stateDestroy_s7 :
    ⟨"lk_ind_state_destroy", [i64, i32], [], lkIndStateDestroySpec, false⟩ ∈
      lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 22) rfl))

private theorem mem_lctxVal_lctxInit_s7 :
    ⟨"lk_lctx_init", ty2, [], lkLctxInitSpec, false⟩ ∈ lkLocalCtxValidateCertSpecs := by
  dsimp only [lkLocalCtxValidateCertSpecs, lkLocalCtxCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 14) rfl))

private theorem mem_lctxVal_ngenInit_s7 :
    ⟨"lk_ngen_init", ty2, [], lkNgenInitSpec, false⟩ ∈ lkLocalCtxValidateCertSpecs := by
  dsimp only [lkLocalCtxValidateCertSpecs, lkLocalCtxCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 0) rfl))

private theorem mem_envCert_lparams_s7 :
    ⟨"lk_decl_induct_lparams", ty1, ty1, lkFieldGetSpec 0, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 112) rfl))))

private theorem mem_envCert_isUnsafeInd_s7 :
    ⟨"lk_decl_is_unsafe_induct", ty1, [i32], lkDeclIsUnsafeInductSpec, false⟩ ∈
      lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 109) rfl))))

private theorem mem_coreFull_appendIdx_s7 :
    ⟨"lk_name_append_index_after", ty3, ty1, lkNameAppendIndexAfterSpec, false⟩ ∈
      lkCoreFullCertSpecs := by
  dsimp only [lkCoreFullCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_of_getElem? (i := 15) rfl)))

private theorem fullBase0_extract_lctxOnly_s7 {Γext : Env} {e : SpecEntry}
    (hLctx : e ∈ lkLocalCtxValidateCertSpecs)
    (hniC : (lkCoreFullCertMod.fns.any fun g => g.name == e.name) = false)
    (hniF : (lkStd3CleanFlagsCertMod.fns.any fun g => g.name == e.name) = false)
    (hniQ : (lkQuotBuildCertMod.fns.any fun g => g.name == e.name) = false)
    (hniA : (lkAddDeclChecksCertMod.fns.any fun g => g.name == e.name) = false)
    (hniW : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = false)
    (hInFull : (lkAddDeclIndFullFns.any fun g => g.name == e.name) = true)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : lkFullBase0Env Γext e.name e.as e.rs xs m Q X) : e.eff xs m Q X := by
  rcases h with hC | hF | hL | hQ | hA | hW | ⟨hni, _⟩
  · exact False.elim (ofTable_notin_mod_s7 lkCoreFullCertSpecs_sigs hniC hC)
  · exact False.elim (ofTable_notin_mod_s7 lkStd3CleanFlagsCertSpecs_sigs hniF hF)
  · exact ofTable_extract_s7
      (nodup_of_sigs_s7 lkLocalCtxValidateCertMod_checkAcyclicTrie lkLocalCtxValidateCertSpecs_sigs)
      hLctx hL
  · exact False.elim (ofTable_notin_mod_s7 lkQuotBuildCertSpecs_sigs hniQ hQ)
  · exact False.elim (ofTable_notin_mod_s7 lkAddDeclChecksCertSpecs_sigs hniA hA)
  · exact False.elim (ofTable_notin_mod_s7 lkIndWp4CertSpecs_sigs hniW hW)
  · exact False.elim (hni (fn_mem_any_true_s7 hInFull))

private theorem fullBase0_extract_envOnly_s7 {Γext : Env} {e : SpecEntry}
    (hEnv : e ∈ lkEnvCertSpecs)
    (hniC : (lkCoreFullCertMod.fns.any fun g => g.name == e.name) = false)
    (hniL : (lkLocalCtxValidateCertMod.fns.any fun g => g.name == e.name) = false)
    (hniQ : (lkQuotBuildCertMod.fns.any fun g => g.name == e.name) = false)
    (hniW : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = false)
    (hInFull : (lkAddDeclIndFullFns.any fun g => g.name == e.name) = true)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : lkFullBase0Env Γext e.name e.as e.rs xs m Q X) : e.eff xs m Q X := by
  rcases h with hC | hF | hL | hQ | hA | hW | ⟨hni, _⟩
  · exact False.elim (ofTable_notin_mod_s7 lkCoreFullCertSpecs_sigs hniC hC)
  · exact ofTable_extract_s7
      (nodup_of_sigs_s7 lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
      (by dsimp only [lkStd3CleanFlagsCertSpecs]; exact List.mem_append_left _ hEnv) hF
  · exact False.elim (ofTable_notin_mod_s7 lkLocalCtxValidateCertSpecs_sigs hniL hL)
  · exact False.elim (ofTable_notin_mod_s7 lkQuotBuildCertSpecs_sigs hniQ hQ)
  · exact ofTable_extract_s7
      (nodup_of_sigs_s7 lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
      (by dsimp only [lkAddDeclChecksCertSpecs]
          exact List.mem_append_left _ (List.mem_append_left _ hEnv)) hA
  · exact False.elim (ofTable_notin_mod_s7 lkIndWp4CertSpecs_sigs hniW hW)
  · exact False.elim (hni (fn_mem_any_true_s7 hInFull))

private theorem fullBase0_extract_coreFullOnly_s7 {Γext : Env} {e : SpecEntry}
    (hCF : e ∈ lkCoreFullCertSpecs)
    (hniF : (lkStd3CleanFlagsCertMod.fns.any fun g => g.name == e.name) = false)
    (hniL : (lkLocalCtxValidateCertMod.fns.any fun g => g.name == e.name) = false)
    (hniQ : (lkQuotBuildCertMod.fns.any fun g => g.name == e.name) = false)
    (hniA : (lkAddDeclChecksCertMod.fns.any fun g => g.name == e.name) = false)
    (hniW : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = false)
    (hInFull : (lkAddDeclIndFullFns.any fun g => g.name == e.name) = true)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : lkFullBase0Env Γext e.name e.as e.rs xs m Q X) : e.eff xs m Q X := by
  rcases h with hC | hF | hL | hQ | hA | hW | ⟨hni, _⟩
  · exact ofTable_extract_s7
      (nodup_of_sigs_s7 lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs) hCF hC
  · exact False.elim (ofTable_notin_mod_s7 lkStd3CleanFlagsCertSpecs_sigs hniF hF)
  · exact False.elim (ofTable_notin_mod_s7 lkLocalCtxValidateCertSpecs_sigs hniL hL)
  · exact False.elim (ofTable_notin_mod_s7 lkQuotBuildCertSpecs_sigs hniQ hQ)
  · exact False.elim (ofTable_notin_mod_s7 lkAddDeclChecksCertSpecs_sigs hniA hA)
  · exact False.elim (ofTable_notin_mod_s7 lkIndWp4CertSpecs_sigs hniW hW)
  · exact False.elim (hni (fn_mem_any_true_s7 hInFull))

public section

/-! ## 1. Exact Unwrap/Enter Lemmas on `lkIndPreK 13` (`lk_ind_state_new` Callees) -/

/-- Unwrap `"lk_decl_induct_nparams"` (step `1`) from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_nparams {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 13 Γext Ψ ro "lk_decl_induct_nparams" ty1 ty1 (d, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkFieldGetSpec 1 (d, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsplit : (lkIndSteps (Ψ ro)).take 13 =
      ((lkIndSteps (Ψ ro)).take 1) ++
      ⟨lk_decl_induct_nparams, fun _ => lkFieldGetSpec 1⟩ ::
      (((lkIndSteps (Ψ ro)).take 13).drop 2) := rfl
  have hni : "lk_decl_induct_nparams" ∉
      (((lkIndSteps (Ψ ro)).take 13).drop 2).map (·.fn.name) := by
    rw [lkIndSteps_drop_take_names_s7]; exact fn_not_mem_any_false_s7 (by t_kernel_rfl)
  dsimp only [lkIndPreK] at h; rw [hsplit] at h
  exact envFold_extract_i_s7 hni h

/-- Enter `"lk_decl_induct_nparams"` (step `1`) into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_nparams {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkFieldGetSpec 1 (d, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "lk_decl_induct_nparams" ty1 ty1 (d, ()) m Q X := by
  have hsplit : (lkIndSteps (Ψ ro)).take 13 =
      ((lkIndSteps (Ψ ro)).take 1) ++
      ⟨lk_decl_induct_nparams, fun _ => lkFieldGetSpec 1⟩ ::
      (((lkIndSteps (Ψ ro)).take 13).drop 2) := rfl
  have hni : "lk_decl_induct_nparams" ∉
      (((lkIndSteps (Ψ ro)).take 13).drop 2).map (·.fn.name) := by
    rw [lkIndSteps_drop_take_names_s7]; exact fn_not_mem_any_false_s7 (by t_kernel_rfl)
  dsimp only [lkIndPreK]; rw [hsplit]
  exact envFold_enter_i_s7 hni h

/-- Unwrap `"lk_decl_induct_types"` (step `2`) from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_types {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 13 Γext Ψ ro "lk_decl_induct_types" ty1 ty1 (d, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkFieldGetSpec 2 (d, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsplit : (lkIndSteps (Ψ ro)).take 13 =
      ((lkIndSteps (Ψ ro)).take 2) ++
      ⟨lk_decl_induct_types, fun _ => lkFieldGetSpec 2⟩ ::
      (((lkIndSteps (Ψ ro)).take 13).drop 3) := rfl
  have hni : "lk_decl_induct_types" ∉
      (((lkIndSteps (Ψ ro)).take 13).drop 3).map (·.fn.name) := by
    rw [lkIndSteps_drop_take_names_s7]; exact fn_not_mem_any_false_s7 (by t_kernel_rfl)
  dsimp only [lkIndPreK] at h; rw [hsplit] at h
  exact envFold_extract_i_s7 hni h

/-- Enter `"lk_decl_induct_types"` (step `2`) into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_types {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkFieldGetSpec 2 (d, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "lk_decl_induct_types" ty1 ty1 (d, ()) m Q X := by
  have hsplit : (lkIndSteps (Ψ ro)).take 13 =
      ((lkIndSteps (Ψ ro)).take 2) ++
      ⟨lk_decl_induct_types, fun _ => lkFieldGetSpec 2⟩ ::
      (((lkIndSteps (Ψ ro)).take 13).drop 3) := rfl
  have hni : "lk_decl_induct_types" ∉
      (((lkIndSteps (Ψ ro)).take 13).drop 3).map (·.fn.name) := by
    rw [lkIndSteps_drop_take_names_s7]; exact fn_not_mem_any_false_s7 (by t_kernel_rfl)
  dsimp only [lkIndPreK]; rw [hsplit]
  exact envFold_enter_i_s7 hni h

/-- Unwrap `"lk_unbox"` from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_unbox {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {x : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 13 Γext Ψ ro "lk_unbox" ty1 ty1 (x, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkUnboxSpec (x, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4_s7 (e := ⟨"lk_unbox", ty1, ty1, lkUnboxSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_unbox_s7 h

/-- Enter `"lk_unbox"` into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_unbox {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {x : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkUnboxSpec (x, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "lk_unbox" ty1 ty1 (x, ()) m Q X :=
  lkIndPreK_enter_w4_s7 (e := ⟨"lk_unbox", ty1, ty1, lkUnboxSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_unbox_s7 h

/-- Unwrap `"lk_dec"` from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_dec {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt o : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkIndPreK 13 Γext Ψ ro "lk_dec" ty2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32], lkDecCoreSpec (rt, o, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4_s7 (e := ⟨"lk_dec", ty2, [i32], lkDecCoreSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_dec_s7 h

/-- Enter `"lk_dec"` into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_dec {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt o : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkDecCoreSpec (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "lk_dec" ty2 [i32] (rt, o, ()) m Q X :=
  lkIndPreK_enter_w4_s7 (e := ⟨"lk_dec", ty2, [i32], lkDecCoreSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_dec_s7 h

/-- Unwrap `"lk_list_head"` from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_listHead {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 13 Γext Ψ ro "lk_list_head" ty1 ty1 (xs, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkListHeadSpec (xs, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4_s7 (e := ⟨"lk_list_head", ty1, ty1, lkListHeadSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_listHead_s7 h

/-- Enter `"lk_list_head"` into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_listHead {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkListHeadSpec (xs, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "lk_list_head" ty1 ty1 (xs, ()) m Q X :=
  lkIndPreK_enter_w4_s7 (e := ⟨"lk_list_head", ty1, ty1, lkListHeadSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_listHead_s7 h

/-- Unwrap `"lk_list_tail"` from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_listTail {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 13 Γext Ψ ro "lk_list_tail" ty1 ty1 (xs, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkListTailSpec (xs, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4_s7 (e := ⟨"lk_list_tail", ty1, ty1, lkListTailSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_listTail_s7 h

/-- Enter `"lk_list_tail"` into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_listTail {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkListTailSpec (xs, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "lk_list_tail" ty1 ty1 (xs, ()) m Q X :=
  lkIndPreK_enter_w4_s7 (e := ⟨"lk_list_tail", ty1, ty1, lkListTailSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_listTail_s7 h

/-- Unwrap `"lk_ind_objvec_init"` from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_objvecInit {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {v : BitVec 64} {m : Mem 64} {Q : Post []}
    (h : lkIndPreK 13 Γext Ψ ro "lk_ind_objvec_init" ty1 [] (v, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post [], lkIndObjVecInitSpec (v, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4_s7 (e := ⟨"lk_ind_objvec_init", ty1, [], lkIndObjVecInitSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_objvecInit_s7 h

/-- Enter `"lk_ind_objvec_init"` into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_objvecInit {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {v : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : lkIndObjVecInitSpec (v, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "lk_ind_objvec_init" ty1 [] (v, ()) m Q X :=
  lkIndPreK_enter_w4_s7 (e := ⟨"lk_ind_objvec_init", ty1, [], lkIndObjVecInitSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_objvecInit_s7 h

/-- Unwrap `"lk_ind_objvec_push_borrowed"` from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_objvecPushBorrowed {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt v o : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkIndPreK 13 Γext Ψ ro "lk_ind_objvec_push_borrowed" ty3 [i32] (rt, v, o, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32], lkIndObjVecPushBorrowedSpec (rt, v, o, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4_s7
    (e := ⟨"lk_ind_objvec_push_borrowed", ty3, [i32], lkIndObjVecPushBorrowedSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_objvecPushB_s7 h

/-- Enter `"lk_ind_objvec_push_borrowed"` into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_objvecPushBorrowed {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt v o : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndObjVecPushBorrowedSpec (rt, v, o, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "lk_ind_objvec_push_borrowed" ty3 [i32] (rt, v, o, ()) m Q X :=
  lkIndPreK_enter_w4_s7
    (e := ⟨"lk_ind_objvec_push_borrowed", ty3, [i32], lkIndObjVecPushBorrowedSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_objvecPushB_s7 h

/-- Unwrap `"lk_ind_mk_ind_fresh_name"` from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_mkIndFreshName {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 13 Γext Ψ ro "lk_ind_mk_ind_fresh_name" ty1 ty1 (rt, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkIndMkAsciiNameSpec lkIndFreshBytes (rt, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4_s7
    (e := ⟨"lk_ind_mk_ind_fresh_name", ty1, ty1, lkIndMkAsciiNameSpec lkIndFreshBytes, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_mkIndFresh_s7 h

/-- Enter `"lk_ind_mk_ind_fresh_name"` into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_mkIndFreshName {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkIndMkAsciiNameSpec lkIndFreshBytes (rt, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "lk_ind_mk_ind_fresh_name" ty1 ty1 (rt, ()) m Q X :=
  lkIndPreK_enter_w4_s7
    (e := ⟨"lk_ind_mk_ind_fresh_name", ty1, ty1, lkIndMkAsciiNameSpec lkIndFreshBytes, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_mkIndFresh_s7 h

/-- Unwrap `"lk_ind_state_destroy"` from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_stateDestroy {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {st : BitVec 64} {rb : BitVec 32} {m : Mem 64} {Q : Post []}
    (h : lkIndPreK 13 Γext Ψ ro "lk_ind_state_destroy" [i64, i32] [] (st, rb, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [], lkIndStateDestroySpec (st, rb, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4_s7
    (e := ⟨"lk_ind_state_destroy", [i64, i32], [], lkIndStateDestroySpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_stateDestroy_s7 h

/-- Enter `"lk_ind_state_destroy"` into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_stateDestroy {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {st : BitVec 64} {rb : BitVec 32} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : lkIndStateDestroySpec (st, rb, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "lk_ind_state_destroy" [i64, i32] [] (st, rb, ()) m Q X :=
  lkIndPreK_enter_w4_s7
    (e := ⟨"lk_ind_state_destroy", [i64, i32], [], lkIndStateDestroySpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_stateDestroy_s7 h

/-- Unwrap `"lk_lctx_init"` from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_lctxInit {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {lctx pool : BitVec 64} {m : Mem 64} {Q : Post []}
    (h : lkIndPreK 13 Γext Ψ ro "lk_lctx_init" ty2 [] (lctx, pool, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [], lkLctxInitSpec (lctx, pool, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_base0_s7 (e := ⟨"lk_lctx_init", ty2, [], lkLctxInitSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (fun hb => fullBase0_extract_lctxOnly_s7 mem_lctxVal_lctxInit_s7
      (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
      (by t_kernel_rfl) (by t_kernel_rfl) hb) h

/-- Enter `"lk_lctx_init"` into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_lctxInit {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {lctx pool : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : lkLctxInitSpec (lctx, pool, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "lk_lctx_init" ty2 [] (lctx, pool, ()) m Q X :=
  lkIndPreK_enter_base0_s7 (e := ⟨"lk_lctx_init", ty2, [], lkLctxInitSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (fun hs => Or.inr (Or.inr (Or.inl (ofTable_enter_s7
      (nodup_of_sigs_s7 lkLocalCtxValidateCertMod_checkAcyclicTrie lkLocalCtxValidateCertSpecs_sigs)
      mem_lctxVal_lctxInit_s7 hs)))) h

/-- Unwrap `"lk_ngen_init"` from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_ngenInit {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {ng pfx : BitVec 64} {m : Mem 64} {Q : Post []}
    (h : lkIndPreK 13 Γext Ψ ro "lk_ngen_init" ty2 [] (ng, pfx, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [], lkNgenInitSpec (ng, pfx, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_base0_s7 (e := ⟨"lk_ngen_init", ty2, [], lkNgenInitSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (fun hb => fullBase0_extract_lctxOnly_s7 mem_lctxVal_ngenInit_s7
      (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
      (by t_kernel_rfl) (by t_kernel_rfl) hb) h

/-- Enter `"lk_ngen_init"` into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_ngenInit {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {ng pfx : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : lkNgenInitSpec (ng, pfx, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "lk_ngen_init" ty2 [] (ng, pfx, ()) m Q X :=
  lkIndPreK_enter_base0_s7 (e := ⟨"lk_ngen_init", ty2, [], lkNgenInitSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (fun hs => Or.inr (Or.inr (Or.inl (ofTable_enter_s7
      (nodup_of_sigs_s7 lkLocalCtxValidateCertMod_checkAcyclicTrie lkLocalCtxValidateCertSpecs_sigs)
      mem_lctxVal_ngenInit_s7 hs)))) h

/-- Unwrap `"lk_decl_induct_lparams"` from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_lparams {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {d : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 13 Γext Ψ ro "lk_decl_induct_lparams" ty1 ty1 (d, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkFieldGetSpec 0 (d, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_base0_s7 (e := ⟨"lk_decl_induct_lparams", ty1, ty1, lkFieldGetSpec 0, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (fun hb => fullBase0_extract_envOnly_s7 mem_envCert_lparams_s7
      (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
      (by t_kernel_rfl) hb) h

/-- Enter `"lk_decl_induct_lparams"` into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_lparams {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {d : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkFieldGetSpec 0 (d, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "lk_decl_induct_lparams" ty1 ty1 (d, ()) m Q X :=
  lkIndPreK_enter_base0_s7 (e := ⟨"lk_decl_induct_lparams", ty1, ty1, lkFieldGetSpec 0, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (fun hs => Or.inr (Or.inl (ofTable_enter_s7
      (nodup_of_sigs_s7 lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
      (by dsimp only [lkStd3CleanFlagsCertSpecs]
          exact List.mem_append_left _ mem_envCert_lparams_s7)
      hs))) h

/-- Unwrap `"lk_decl_is_unsafe_induct"` from `lkIndPreK 13`. -/
theorem lkIndPre13_unwrap_isUnsafeInduct {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {d : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkIndPreK 13 Γext Ψ ro "lk_decl_is_unsafe_induct" ty1 [i32] (d, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32], lkDeclIsUnsafeInductSpec (d, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_base0_s7
    (e := ⟨"lk_decl_is_unsafe_induct", ty1, [i32], lkDeclIsUnsafeInductSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (fun hb => fullBase0_extract_envOnly_s7 mem_envCert_isUnsafeInd_s7
      (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
      (by t_kernel_rfl) hb) h

/-- Enter `"lk_decl_is_unsafe_induct"` into `lkIndPreK 13`. -/
theorem lkIndPre13_enter_isUnsafeInduct {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {d : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkDeclIsUnsafeInductSpec (d, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 13 Γext Ψ ro "lk_decl_is_unsafe_induct" ty1 [i32] (d, ()) m Q X :=
  lkIndPreK_enter_base0_s7
    (e := ⟨"lk_decl_is_unsafe_induct", ty1, [i32], lkDeclIsUnsafeInductSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (fun hs => Or.inr (Or.inl (ofTable_enter_s7
      (nodup_of_sigs_s7 lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
      (by dsimp only [lkStd3CleanFlagsCertSpecs]
          exact List.mem_append_left _ mem_envCert_isUnsafeInd_s7)
      hs))) h

/-! ## 2. Exact Unwrap/Enter Lemmas on `lkIndPreK 34` (`lk_ind_init_elim_level` Callees) -/

/-- Unwrap `"lk_ind_mk_u_name"` from `lkIndPreK 34`. -/
theorem lkIndPre34_unwrap_mkUName {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 34 Γext Ψ ro "lk_ind_mk_u_name" ty1 ty1 (rt, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkIndMkAsciiNameSpec lkUBytes (rt, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4_s7
    (e := ⟨"lk_ind_mk_u_name", ty1, ty1, lkIndMkAsciiNameSpec lkUBytes, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_mkUName_s7 h

/-- Enter `"lk_ind_mk_u_name"` into `lkIndPreK 34`. -/
theorem lkIndPre34_enter_mkUName {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkIndMkAsciiNameSpec lkUBytes (rt, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 34 Γext Ψ ro "lk_ind_mk_u_name" ty1 ty1 (rt, ()) m Q X :=
  lkIndPreK_enter_w4_s7
    (e := ⟨"lk_ind_mk_u_name", ty1, ty1, lkIndMkAsciiNameSpec lkUBytes, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) mem_indWp4_mkUName_s7 h

/-- Unwrap `"lk_name_append_index_after"` from `lkIndPreK 34`. -/
theorem lkIndPre34_unwrap_appendIdxAfter {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt nm idx : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 34 Γext Ψ ro "lk_name_append_index_after" ty3 ty1 (rt, nm, idx, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkNameAppendIndexAfterSpec (rt, nm, idx, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_base0_s7
    (e := ⟨"lk_name_append_index_after", ty3, ty1, lkNameAppendIndexAfterSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (fun hb => fullBase0_extract_coreFullOnly_s7 mem_coreFull_appendIdx_s7
      (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
      (by t_kernel_rfl) (by t_kernel_rfl) hb) h

/-- Enter `"lk_name_append_index_after"` into `lkIndPreK 34`. -/
theorem lkIndPre34_enter_appendIdxAfter {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt nm idx : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkNameAppendIndexAfterSpec (rt, nm, idx, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 34 Γext Ψ ro "lk_name_append_index_after" ty3 ty1 (rt, nm, idx, ()) m Q X :=
  lkIndPreK_enter_base0_s7
    (e := ⟨"lk_name_append_index_after", ty3, ty1, lkNameAppendIndexAfterSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (fun hs => Or.inl (ofTable_enter_s7
      (nodup_of_sigs_s7 lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs)
      mem_coreFull_appendIdx_s7 hs)) h

/-! ## 3. Exact `288`-Byte `region` → `LkIndState` Split & Pure Cell Framing -/

private theorem reg_split_s7 {a : BitVec 64} {n1 n2 n : Nat} (hsum : n1 + n2 = n)
    (hfit : n ≤ 2 ^ 64) {m : Mem 64} (h : region a n m) :
    (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) m := by
  have heq := region_merge_eq (a := a) (n1 := n1) (n2 := n2) (n := n) hsum hfit
  rw [heq]; exact h

private theorem reg8_to_cell64_s7 {a : BitVec 64} {m : Mem 64} (h : region a 8 m) :
    ∃ v : BitVec 64, cell64 a v m :=
  region_to_cell_bits (b := 8) h

private theorem reg4_to_cell32_s7 {a : BitVec 64} {m : Mem 64} (h : region a 4 m) :
    ∃ v : BitVec 32, cell (t := i32) a v m :=
  region_to_cell_bits (b := 4) h

/-- Exact inverse of `sfIndState288_to_region`: splits any `region st 288` into the exact
initial `cell64` / `cell (t := i32)` / `region 24` slots needed by `lk_ind_state_new`
(`st + 48` left as `region (st + 48) 24` for `lk_lctx_init` and `st + 168/192/216/240` left as
`region ... 24` for `4 × lk_ind_objvec_init`). -/
theorem sfRegion288_to_indStateInit {st : BitVec 64} {m : Mem 64} (h : region st 288 m) :
    ∃ (v0 v8 v16 v24 v32 v40 v72 v80 : BitVec 64) (v88 v92 : BitVec 32)
      (v96 v104 v112 : BitVec 64) (v120 v124 : BitVec 32)
      (v128 v136 v144 v152 v160 : BitVec 64) (v264 v268 : BitVec 32) (v272 v280 : BitVec 64),
      (cell64 st v0 ⋆ cell64 (st + 8#64) v8 ⋆ cell64 (st + 16#64) v16 ⋆ cell64 (st + 24#64) v24 ⋆
       cell64 (st + 32#64) v32 ⋆ cell64 (st + 40#64) v40 ⋆ region (st + 48#64) 24 ⋆
       cell64 (st + 72#64) v72 ⋆ cell64 (st + 80#64) v80 ⋆
       cell (t := i32) (st + 88#64) v88 ⋆ cell (t := i32) (st + 92#64) v92 ⋆
       cell64 (st + 96#64) v96 ⋆ cell64 (st + 104#64) v104 ⋆ cell64 (st + 112#64) v112 ⋆
       cell (t := i32) (st + 120#64) v120 ⋆ cell (t := i32) (st + 124#64) v124 ⋆
       cell64 (st + 128#64) v128 ⋆ cell64 (st + 136#64) v136 ⋆ cell64 (st + 144#64) v144 ⋆
       cell64 (st + 152#64) v152 ⋆ cell64 (st + 160#64) v160 ⋆
       region (st + 168#64) 24 ⋆ region (st + 192#64) 24 ⋆
       region (st + 216#64) 24 ⋆ region (st + 240#64) 24 ⋆
       cell (t := i32) (st + 264#64) v264 ⋆ cell (t := i32) (st + 268#64) v268 ⋆
       cell64 (st + 272#64) v272 ⋆ cell64 (st + 280#64) v280) m := by
  have sp8 : ∀ {off rem : Nat} {P : Mem 64 → Prop} {mx : Mem 64}, rem + 8 ≤ 2 ^ 64 →
      (P ⋆ region (st + BitVec.ofNat 64 off) (8 + rem)) mx →
      ∃ v, (P ⋆ cell64 (st + BitVec.ofNat 64 off) v ⋆
        region (st + BitVec.ofNat 64 (off + 8)) rem) mx := by
    intro off rem P mx hfit hm
    have h1 := sep_mono_r (fun _ hr => reg_split_s7 (n1 := 8) (n2 := rem) rfl (by omega) hr) hm
    have hadd : st + BitVec.ofNat 64 off + 8#64 = st + BitVec.ofNat 64 (off + 8) := by bv_omega
    rw [hadd] at h1
    rcases sep_iff.mp h1 with ⟨mP, mR, hu, hd, hP, hR⟩
    rcases sep_iff.mp hR with ⟨mC, mT, hu2, hd2, hC, hT⟩
    obtain ⟨v, hv⟩ := reg8_to_cell64_s7 hC
    exact ⟨v, by
      have t := sep_iff.mpr ⟨mP, mR, hu, hd, hP, sep_iff.mpr ⟨mC, mT, hu2, hd2, hv, hT⟩⟩
      fperm t⟩
  have sp4 : ∀ {off rem : Nat} {P : Mem 64 → Prop} {mx : Mem 64}, rem + 4 ≤ 2 ^ 64 →
      (P ⋆ region (st + BitVec.ofNat 64 off) (4 + rem)) mx →
      ∃ v : BitVec 32, (P ⋆ cell (t := i32) (st + BitVec.ofNat 64 off) v ⋆
        region (st + BitVec.ofNat 64 (off + 4)) rem) mx := by
    intro off rem P mx hfit hm
    have h1 := sep_mono_r (fun _ hr => reg_split_s7 (n1 := 4) (n2 := rem) rfl (by omega) hr) hm
    have hadd : st + BitVec.ofNat 64 off + 4#64 = st + BitVec.ofNat 64 (off + 4) := by bv_omega
    rw [hadd] at h1
    rcases sep_iff.mp h1 with ⟨mP, mR, hu, hd, hP, hR⟩
    rcases sep_iff.mp hR with ⟨mC, mT, hu2, hd2, hC, hT⟩
    obtain ⟨v, hv⟩ := reg4_to_cell32_s7 hC
    exact ⟨v, by
      have t := sep_iff.mpr ⟨mP, mR, hu, hd, hP, sep_iff.mpr ⟨mC, mT, hu2, hd2, hv, hT⟩⟩
      fperm t⟩
  have sp24 : ∀ {off rem : Nat} {P : Mem 64 → Prop} {mx : Mem 64}, rem + 24 ≤ 2 ^ 64 →
      (P ⋆ region (st + BitVec.ofNat 64 off) (24 + rem)) mx →
      (P ⋆ region (st + BitVec.ofNat 64 off) 24 ⋆
        region (st + BitVec.ofNat 64 (off + 24)) rem) mx := by
    intro off rem P mx hfit hm
    have h1 := sep_mono_r (fun _ hr => reg_split_s7 (n1 := 24) (n2 := rem) rfl (by omega) hr) hm
    have hadd : st + BitVec.ofNat 64 off + 24#64 = st + BitVec.ofNat 64 (off + 24) := by bv_omega
    rw [hadd] at h1
    rw [sep_assoc]
    exact h1
  have h0 : (emp ⋆ region (st + BitVec.ofNat 64 0) 288) m := by
    rw [sep_comm, sep_emp]; simpa using h
  obtain ⟨v0, h1⟩ := sp8 (off := 0) (rem := 280) (by decide) h0
  obtain ⟨v8, h2⟩ := sp8 (off := 8) (rem := 272) (by decide) h1
  obtain ⟨v16, h3⟩ := sp8 (off := 16) (rem := 264) (by decide) h2
  obtain ⟨v24, h4⟩ := sp8 (off := 24) (rem := 256) (by decide) h3
  obtain ⟨v32, h5⟩ := sp8 (off := 32) (rem := 248) (by decide) h4
  obtain ⟨v40, h6⟩ := sp8 (off := 40) (rem := 240) (by decide) h5
  have h7 := sp24 (off := 48) (rem := 216) (by decide) h6
  obtain ⟨v72, h8⟩ := sp8 (off := 72) (rem := 208) (by decide) h7
  obtain ⟨v80, h9⟩ := sp8 (off := 80) (rem := 200) (by decide) h8
  obtain ⟨v88, h10⟩ := sp4 (off := 88) (rem := 196) (by decide) h9
  obtain ⟨v92, h11⟩ := sp4 (off := 92) (rem := 192) (by decide) h10
  obtain ⟨v96, h12⟩ := sp8 (off := 96) (rem := 184) (by decide) h11
  obtain ⟨v104, h13⟩ := sp8 (off := 104) (rem := 176) (by decide) h12
  obtain ⟨v112, h14⟩ := sp8 (off := 112) (rem := 168) (by decide) h13
  obtain ⟨v120, h15⟩ := sp4 (off := 120) (rem := 164) (by decide) h14
  obtain ⟨v124, h16⟩ := sp4 (off := 124) (rem := 160) (by decide) h15
  obtain ⟨v128, h17⟩ := sp8 (off := 128) (rem := 152) (by decide) h16
  obtain ⟨v136, h18⟩ := sp8 (off := 136) (rem := 144) (by decide) h17
  obtain ⟨v144, h19⟩ := sp8 (off := 144) (rem := 136) (by decide) h18
  obtain ⟨v152, h20⟩ := sp8 (off := 152) (rem := 128) (by decide) h19
  obtain ⟨v160, h21⟩ := sp8 (off := 160) (rem := 120) (by decide) h20
  have h22 := sp24 (off := 168) (rem := 96) (by decide) h21
  have h23 := sp24 (off := 192) (rem := 72) (by decide) h22
  have h24 := sp24 (off := 216) (rem := 48) (by decide) h23
  have h25 := sp24 (off := 240) (rem := 24) (by decide) h24
  obtain ⟨v264, h26⟩ := sp4 (off := 264) (rem := 20) (by decide) h25
  obtain ⟨v268, h27⟩ := sp4 (off := 268) (rem := 16) (by decide) h26
  obtain ⟨v272, h28⟩ := sp8 (off := 272) (rem := 8) (by decide) h27
  obtain ⟨v280, h29⟩ := sp8 (off := 280) (rem := 0) (by decide) h28
  refine ⟨v0, v8, v16, v24, v32, v40, v72, v80, v88, v92, v96, v104, v112, v120, v124,
    v128, v136, v144, v152, v160, v264, v268, v272, v280, ?_⟩
  have h29' : (emp ⋆ cell64 (st + 0#64) v0 ⋆ cell64 (st + 8#64) v8 ⋆
      cell64 (st + 16#64) v16 ⋆ cell64 (st + 24#64) v24 ⋆
      cell64 (st + 32#64) v32 ⋆ cell64 (st + 40#64) v40 ⋆ region (st + 48#64) 24 ⋆
      cell64 (st + 72#64) v72 ⋆ cell64 (st + 80#64) v80 ⋆
      cell (t := i32) (st + 88#64) v88 ⋆ cell (t := i32) (st + 92#64) v92 ⋆
      cell64 (st + 96#64) v96 ⋆ cell64 (st + 104#64) v104 ⋆ cell64 (st + 112#64) v112 ⋆
      cell (t := i32) (st + 120#64) v120 ⋆ cell (t := i32) (st + 124#64) v124 ⋆
      cell64 (st + 128#64) v128 ⋆ cell64 (st + 136#64) v136 ⋆ cell64 (st + 144#64) v144 ⋆
      cell64 (st + 152#64) v152 ⋆ cell64 (st + 160#64) v160 ⋆
      region (st + 168#64) 24 ⋆ region (st + 192#64) 24 ⋆
      region (st + 216#64) 24 ⋆ region (st + 240#64) 24 ⋆
      cell (t := i32) (st + 264#64) v264 ⋆ cell (t := i32) (st + 268#64) v268 ⋆
      cell64 (st + 272#64) v272 ⋆ cell64 (st + 280#64) v280 ⋆ region (st + 288#64) 0) m := by
    fperm h29
  rw [region_zero, sep_emp, sep_comm emp, sep_emp, BitVec.add_zero] at h29'
  exact h29'

/-- Pure `mWr64` framing over `(cell64 addr old ⋆ P) m`: updates `cell64 addr old` to `val`
while preserving disjoint `P` verbatim. -/
theorem sfIndMWr64_pres {addr old val : BitVec 64} {P K : Mem 64 → Prop} {m : Mem 64}
    (hMem : (cell64 addr old ⋆ P) m) (hWr : mWr64 addr val K m) :
    mWr64 addr val (fun m' => K m' ∧ (cell64 addr val ⋆ P) m') m := by
  rcases hWr with ⟨old0, R0, hm0, hk0⟩
  have hEq : old0 = old := sfCell64_agree hm0 hMem
  subst old0
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hMem
  obtain ⟨mR0, hmR0, hR0m⟩ := sep_tighten_r hm0
  have hmEq : mP = mR0 :=
    sep_fixedDom_cancel (hasFixedDom_cell64 addr old) (hasFixedDom_cell64 addr old) hmP hmR0
  refine ⟨old, Eq mP, hmP, fun m' hm' =>
    ⟨hk0 m' (sep_mono_r (fun _ h => h ▸ (hmEq ▸ hR0m)) hm'),
     sep_mono_r (fun _ h => h ▸ hPmP) hm'⟩⟩

/-- Pure `mWr32` framing over `(cell (t := i32) addr old ⋆ P) m`: updates the 32-bit cell to
`val` while preserving disjoint `P` verbatim. -/
theorem sfIndMWr32_pres {addr : BitVec 64} {old val : BitVec 32} {P K : Mem 64 → Prop} {m : Mem 64}
    (hMem : (cell (t := i32) addr old ⋆ P) m) (hWr : mWr32 addr val K m) :
    mWr32 addr val (fun m' => K m' ∧ (cell (t := i32) addr val ⋆ P) m') m := by
  rcases hWr with ⟨old0, R0, hm0, hk0⟩
  have hEq : old0 = old := sfCell32_agree hm0 hMem
  subst old0
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hMem
  obtain ⟨mR0, hmR0, hR0m⟩ := sep_tighten_r hm0
  have hmEq : mP = mR0 :=
    sep_fixedDom_cancel (hasFixedDom_cell (t := i32) addr old)
      (hasFixedDom_cell (t := i32) addr old) hmP hmR0
  refine ⟨old, Eq mP, hmP, fun m' hm' =>
    ⟨hk0 m' (sep_mono_r (fun _ h => h ▸ (hmEq ▸ hR0m)) hm'),
     sep_mono_r (fun _ h => h ▸ hPmP) hm'⟩⟩

/-- Pure `mRd64` pin: reads the exact value stored in `(cell64 addr v ⋆ P) m`. -/
theorem sfIndMRd64_pres {addr v : BitVec 64} {P : Mem 64 → Prop} {K : BitVec 64 → Mem 64 → Prop}
    {m : Mem 64} (hMem : (cell64 addr v ⋆ P) m) (hRd : mRd64 addr K m) :
    mRd64 addr (fun x m' => K x m' ∧ x = v ∧ m' = m) m := by
  rcases hRd with ⟨x, R0, hm0, hk⟩
  have hx : x = v := sfCell64_agree hm0 hMem
  subst x
  exact ⟨v, R0, hm0, hk, rfl, rfl⟩

/-- Pure `mRd32` pin: reads the exact 32-bit value stored in `(cell (t := i32) addr v ⋆ P) m`. -/
theorem sfIndMRd32_pres {addr : BitVec 64} {v : BitVec 32} {P : Mem 64 → Prop}
    {K : BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (hMem : (cell (t := i32) addr v ⋆ P) m) (hRd : mRd32 addr K m) :
    mRd32 addr (fun x m' => K x m' ∧ x = v ∧ m' = m) m := by
  rcases hRd with ⟨x, R0, hm0, hk⟩
  have hx : x = v := sfCell32_agree hm0 hMem
  subst x
  exact ⟨v, R0, hm0, hk, rfl, rfl⟩

/-- `lkIndObjVecInitSpec` framing over `(region v 24 ⋆ P) m`: initializes `lkIndObjVecMem v 0 0 0`
while preserving disjoint `P` verbatim. -/
theorem sfIndObjVecInit_pres {v : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hMem : (region v 24 ⋆ P) m)
    (hInit : lkIndObjVecInitSpec (v, ()) m Q (fun _ _ _ _ => False)) :
    lkIndObjVecInitSpec (v, ()) m
      (fun () m' => Q () m' ∧ (lkIndObjVecMem v 0#64 0#64 0#64 ⋆ P) m')
      (fun _ _ _ _ => False) := by
  rcases hInit with ⟨R0, hm0, hk0⟩
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hMem
  obtain ⟨mR0, hmR0, hR0m⟩ := sep_tighten_r hm0
  have hmEq : mP = mR0 :=
    sep_fixedDom_cancel (hasFixedDom_region v 24) (hasFixedDom_region v 24) hmP hmR0
  refine ⟨Eq mP, hmP, fun m' hm' =>
    ⟨hk0 m' (sep_mono_r (fun _ h => h ▸ (hmEq ▸ hR0m)) hm'),
     sep_mono_r (fun _ h => h ▸ hPmP) hm'⟩⟩

/-- `lkLctxInitSpec` framing over `(region lctx 24 ⋆ P) m`: initializes
`lkLocalCtxMem lctx 1#64 0#64 pool` while preserving disjoint `P` verbatim. -/
theorem sfIndLctxInit_pres {lctx pool : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hMem : (region lctx 24 ⋆ P) m)
    (hInit : lkLctxInitSpec (lctx, pool, ()) m Q (fun _ _ _ _ => False)) :
    lkLctxInitSpec (lctx, pool, ()) m
      (fun () m' => Q () m' ∧ (lkLocalCtxMem lctx 1#64 0#64 pool ⋆ P) m')
      (fun _ _ _ _ => False) := by
  rcases hInit with ⟨R0, hm0, hk0⟩
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hMem
  obtain ⟨mR0, hmR0, hR0m⟩ := sep_tighten_r hm0
  have hmEq : mP = mR0 :=
    sep_fixedDom_cancel (hasFixedDom_region lctx 24) (hasFixedDom_region lctx 24) hmP hmR0
  refine ⟨Eq mP, hmP, fun m' hm' =>
    ⟨hk0 m' (sep_mono_r (fun _ h => h ▸ (hmEq ▸ hR0m)) hm'),
     sep_mono_r (fun _ h => h ▸ hPmP) hm'⟩⟩

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 lkIndPre13_unwrap_nparams
#assert_std3 lkIndPre13_enter_nparams
#assert_std3 lkIndPre13_unwrap_types
#assert_std3 lkIndPre13_enter_types
#assert_std3 lkIndPre13_unwrap_unbox
#assert_std3 lkIndPre13_enter_unbox
#assert_std3 lkIndPre13_unwrap_dec
#assert_std3 lkIndPre13_enter_dec
#assert_std3 lkIndPre13_unwrap_listHead
#assert_std3 lkIndPre13_enter_listHead
#assert_std3 lkIndPre13_unwrap_listTail
#assert_std3 lkIndPre13_enter_listTail
#assert_std3 lkIndPre13_unwrap_objvecInit
#assert_std3 lkIndPre13_enter_objvecInit
#assert_std3 lkIndPre13_unwrap_objvecPushBorrowed
#assert_std3 lkIndPre13_enter_objvecPushBorrowed
#assert_std3 lkIndPre13_unwrap_mkIndFreshName
#assert_std3 lkIndPre13_enter_mkIndFreshName
#assert_std3 lkIndPre13_unwrap_stateDestroy
#assert_std3 lkIndPre13_enter_stateDestroy
#assert_std3 lkIndPre13_unwrap_lctxInit
#assert_std3 lkIndPre13_enter_lctxInit
#assert_std3 lkIndPre13_unwrap_ngenInit
#assert_std3 lkIndPre13_enter_ngenInit
#assert_std3 lkIndPre13_unwrap_lparams
#assert_std3 lkIndPre13_enter_lparams
#assert_std3 lkIndPre13_unwrap_isUnsafeInduct
#assert_std3 lkIndPre13_enter_isUnsafeInduct
#assert_std3 lkIndPre34_unwrap_mkUName
#assert_std3 lkIndPre34_enter_mkUName
#assert_std3 lkIndPre34_unwrap_appendIdxAfter
#assert_std3 lkIndPre34_enter_appendIdxAfter
#assert_std3 sfRegion288_to_indStateInit
#assert_std3 sfIndMWr64_pres
#assert_std3 sfIndMWr32_pres
#assert_std3 sfIndMRd64_pres
#assert_std3 sfIndMRd32_pres
#assert_std3 sfIndObjVecInit_pres
#assert_std3 sfIndLctxInit_pres

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base
