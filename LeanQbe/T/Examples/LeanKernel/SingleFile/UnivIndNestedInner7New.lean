/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7State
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
# Wave-E6 Nested Inner-7 New: `lkIndNestedPreK 1` & Direct `lk_nested_state_new` Walker
(`SingleFile/UnivIndNestedInner7New`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
direct compiled discharge of Field 2 (`lk_nested_state_new`) through clean `320`-byte struct
initialization on `lkIndNestedPreK 1 Γext Ψ ro`:

1. **Exact Prefix Unwrap/Enter Lemmas on `lkIndNestedPreK 1`**:
   - `"lk_nested_state_destroy"`, `"lk_decl_induct_nparams"`, `"lk_is_scalar"`,
     `"c0_mheap_malloc"`, `"lk_lctx_init"`, `"lk_decl_induct_lparams"`, `"lk_unbox"`,
     `"lk_decl_is_unsafe_induct"`, and `"lk_ind_objvec_init"`.
2. **Direct Compiled `lk_nested_state_new` Walker (`lkNestedStateNewSpec_walk_clean320`)**:
   - Walks ALL of real compiled `lkNestedStateNewSpec` on `lkIndNestedPreK 1`: `nparams`,
     `is_scalar` (`0#32 → 0#64`), `c0_mheap_malloc(rt, 320)` (`0#64` OOM exit via
     `sfLiveExtCore_malloc_scratch`), `sfRegion320_to_nestedState`, all `14` header writes,
     `lk_lctx_init`, `lk_decl_induct_lparams`, `lk_unbox`, `lk_decl_is_unsafe_induct`, and all
     `8× lk_ind_objvec_init`, producing exact `lkNestedState320Mem st ... (0,0,0)^8`,
     `sfScratchPad 320#64 st`, `sfScratchOwn rt 320#64 st`, and `den.denEnv m' envPtr lkenv`!
   - Also provides `sfNestedStateOwned_at_clean320` directly bridging the clean `320`-B state into
     `MR 99`'s `sfNestedStateOwned_of_clean320`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7New

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4 LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
  (lkNestedStateNewSpec lkNestedStateNewAfterSafety lkNestedStateNewLoop)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7State
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndNestedInner7New leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers: Table Extraction & `lkIndNestedPreK 1` Generic Unwrappers -/

private theorem list_not_mem_n {fs : List Fn} {nm : Sym}
    (h : (fs.any fun f => f.name == nm) = false) : nm ∉ fs.map Fn.name := by
  intro hm; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  have ht : (fs.any fun g => g.name == f.name) = true := List.any_eq_true.mpr ⟨f, hf, by simp⟩
  rw [ht] at h; cases h

private theorem list_mem_n {fs : List Fn} {nm : Sym}
    (h : (fs.any fun f => f.name == nm) = true) : nm ∈ fs.map Fn.name := by
  obtain ⟨f, hf, hfeq⟩ := List.any_eq_true.mp h
  exact List.mem_map.mpr ⟨f, hf, by simpa using hfeq⟩

private theorem sym_not_mem_n {ns : List Sym} {nm : Sym}
    (h : (ns.any fun n => n == nm) = false) : nm ∉ ns := by
  intro hm
  have ht : (ns.any fun n => n == nm) = true := List.any_eq_true.mpr ⟨nm, hm, by simp⟩
  rw [ht] at h; cases h

private theorem nodup_of_sigs_n {m : LeanQbe.T.Module} {tbl : List SpecEntry}
    (hA : m.checkAcyclicTrie = true) (hS : tbl.map SpecEntry.sig = m.fns.map Fn.sig) :
    (tbl.map (·.name)).Nodup :=
  nodup_of_checkAcyclicTrie hA
    (by have h := congrArg (List.map Prod.fst) hS
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem ofTable_extract_n :
    ∀ {tbl : List SpecEntry} {e : SpecEntry},
      (tbl.map (·.name)).Nodup → e ∈ tbl →
      ∀ {xs m Q X}, Env.ofTable tbl e.name e.as e.rs xs m Q X → e.eff xs m Q X
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | _ :: _, e, hnd, hm, _, _, _, _, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hrest
    · rcases h with ⟨⟨_, h1, h2⟩, heff⟩ | ⟨hne, _⟩
      · cases h1; cases h2; exact heff
      · exact False.elim (hne ⟨rfl, rfl, rfl⟩)
    · rcases h with ⟨⟨hnm, _, _⟩, _⟩ | ⟨_, hr⟩
      · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem hrest))
      · exact ofTable_extract_n hnd.2 hrest hr

private theorem ofTable_enter_n :
    ∀ {tbl : List SpecEntry} {e : SpecEntry},
      (tbl.map (·.name)).Nodup → e ∈ tbl →
      ∀ {xs m Q X}, e.eff xs m Q X → Env.ofTable tbl e.name e.as e.rs xs m Q X
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | _ :: _, e, hnd, hm, _, _, _, _, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩
    · refine Or.inr ⟨fun ⟨heq, _, _⟩ => hnd.1 (heq ▸ List.mem_map_of_mem hrest),
        ofTable_enter_n hnd.2 hrest h⟩

private theorem ofTable_notin_n :
    ∀ {tbl : List SpecEntry} {nm : Sym} {as bs : List Ty} {xs : Tup Val as}
      {m : Mem 64} {Q : Post bs} {X : XPost},
      nm ∉ tbl.map (·.name) → Env.ofTable tbl nm as bs xs m Q X → False
  | [], _, _, _, _, _, _, _, _, h => h
  | _ :: _, _, _, _, _, _, _, _, hni, h => by
    rw [List.map_cons, List.mem_cons, not_or] at hni
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hr⟩
    · exact hni.1 heq.symm
    · exact ofTable_notin_n hni.2 hr

private theorem not_mem_of_sigs_n {m : LeanQbe.T.Module} {tbl : List SpecEntry} {nm : Sym}
    (hS : tbl.map SpecEntry.sig = m.fns.map Fn.sig)
    (hni : (m.fns.any fun f => f.name == nm) = false) : nm ∉ tbl.map (·.name) := by
  have heq : tbl.map (·.name) = m.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) hS
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  rw [heq]; exact list_not_mem_n hni

private theorem lkNestedPre1_unwrap_any_n {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {e : SpecEntry}
    (hni1 : ((lkIndNested_fns.take 1).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hInFull : (lkAddDeclIndFullFns.any fun g => g.name == e.name) = true)
    (hC : (lkCoreFullCertMod.fns.any fun g => g.name == e.name) = false ∨ e ∈ lkCoreFullCertSpecs)
    (hF : (lkStd3CleanFlagsCertMod.fns.any fun g => g.name == e.name) = false ∨
      e ∈ lkStd3CleanFlagsCertSpecs)
    (hL : (lkLocalCtxValidateCertMod.fns.any fun g => g.name == e.name) = false ∨
      e ∈ lkLocalCtxValidateCertSpecs)
    (hQ : (lkQuotBuildCertMod.fns.any fun g => g.name == e.name) = false ∨
      e ∈ lkQuotBuildCertSpecs)
    (hA : (lkAddDeclChecksCertMod.fns.any fun g => g.name == e.name) = false ∨
      e ∈ lkAddDeclChecksCertSpecs)
    (hW : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = false ∨ e ∈ lkIndWp4CertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs}
    (h : lkIndNestedPreK 1 Γext Ψ ro e.name e.as e.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post e.rs, e.eff xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  have hni1' : e.name ∉ ((lkIndNestedAllSteps (Ψ ro)).take 1).map (·.fn.name) := by
    rw [lkIndNestedAllSteps_take_names_i7]; exact list_not_mem_n hni1
  have hBase0 : ∀ {Q1 : Post e.rs} {X1 : XPost},
      lkFullBase0Env Γext e.name e.as e.rs xs m Q1 X1 → e.eff xs m Q1 X1 := by
    intro Q1 X1 hb
    rcases hb with hbC | hbF | hbL | hbQ | hbA | hbW | ⟨hni, _⟩
    · rcases hC with h0 | hm
      · exact False.elim (ofTable_notin_n (not_mem_of_sigs_n lkCoreFullCertSpecs_sigs h0) hbC)
      · exact ofTable_extract_n
          (nodup_of_sigs_n lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs) hm hbC
    · rcases hF with h0 | hm
      · exact False.elim
          (ofTable_notin_n (not_mem_of_sigs_n lkStd3CleanFlagsCertSpecs_sigs h0) hbF)
      · exact ofTable_extract_n
          (nodup_of_sigs_n lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
          hm hbF
    · rcases hL with h0 | hm
      · exact False.elim
          (ofTable_notin_n (not_mem_of_sigs_n lkLocalCtxValidateCertSpecs_sigs h0) hbL)
      · exact ofTable_extract_n
          (nodup_of_sigs_n lkLocalCtxValidateCertMod_checkAcyclicTrie
            lkLocalCtxValidateCertSpecs_sigs) hm hbL
    · rcases hQ with h0 | hm
      · exact False.elim (ofTable_notin_n (not_mem_of_sigs_n lkQuotBuildCertSpecs_sigs h0) hbQ)
      · exact ofTable_extract_n
          (nodup_of_sigs_n lkQuotBuildCertMod_checkAcyclicTrie lkQuotBuildCertSpecs_sigs) hm hbQ
    · rcases hA with h0 | hm
      · exact False.elim
          (ofTable_notin_n (not_mem_of_sigs_n lkAddDeclChecksCertSpecs_sigs h0) hbA)
      · exact ofTable_extract_n
          (nodup_of_sigs_n lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
          hm hbA
    · rcases hW with h0 | hm
      · exact False.elim (ofTable_notin_n (not_mem_of_sigs_n lkIndWp4CertSpecs_sigs h0) hbW)
      · exact ofTable_extract_n
          (nodup_of_sigs_n lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs) hm hbW
    · exact False.elim (hni (list_mem_n hInFull))
  dsimp only [lkIndNestedPreK] at h
  rw [Env.InductiveNestedWp2.envFold_notin _ _ e.name e.as e.rs hni1'] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  rcases hL1 with hb | hI
  · exact ⟨Q1, hBase0 hb, hQ1⟩
  · dsimp only [lkIndFullEnv] at hI
    have hniOwnP : e.name ∉ lkIndOwnNames := sym_not_mem_n hniOwn
    have hniI : e.name ∉ (lkIndSteps (Ψ ro)).map (·.fn.name) := by
      change e.name ∉ (lkIndSteps (Ψ ro)).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn)
      rw [← List.map_map]; exact hniOwnP
    rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniI] at hI
    dsimp only [lkIndBaseEnv] at hI
    rw [ite_eq_right hniOwnP] at hI
    split at hI
    · rcases hI with ⟨Q2, X2, hw, hQ2, hX2⟩
      have hX2f : X2 = fun _ _ _ _ => False := by
        funext s a r m'; exact propext ⟨hX2 s a r m', False.elim⟩
      subst hX2f
      rcases hW with h0 | hm
      · exact False.elim (ofTable_notin_n (not_mem_of_sigs_n lkIndWp4CertSpecs_sigs h0) hw)
      · exact ⟨Q2, ofTable_extract_n
          (nodup_of_sigs_n lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs) hm hw,
          fun r m' h2 => hQ1 r m' (hQ2 r m' h2)⟩
    · rcases hI with ⟨Q2, hb, hQ2⟩
      exact ⟨Q2, hBase0 hb, fun r m' h2 => hQ1 r m' (hQ2 r m' h2)⟩

private theorem lkNestedPre1_enter_base0_n {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {nm : Sym} {as bs : List Ty}
    (hni1 : ((lkIndNested_fns.take 1).any fun g => g.name == nm) = false)
    (hniN : (lkIndNested_fns.any fun g => g.name == nm) = false)
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : lkFullBase0Env Γext nm as bs xs m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 1 Γext Ψ ro nm as bs xs m Q X := by
  have hni1' : nm ∉ ((lkIndNestedAllSteps (Ψ ro)).take 1).map (·.fn.name) := by
    rw [lkIndNestedAllSteps_take_names_i7]; exact list_not_mem_n hni1
  dsimp only [lkIndNestedPreK]
  rw [Env.InductiveNestedWp2.envFold_notin _ _ nm as bs hni1']
  exact ⟨Q, ⟨list_not_mem_n hniN, Or.inl h⟩, fun _ _ hx => hx⟩

private theorem mem_coreCert_unbox_n :
    ⟨"lk_unbox", ty1, ty1, lkUnboxSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 2) rfl))))

private theorem mem_coreCert_isScalar_n :
    ⟨"lk_is_scalar", ty1, [i32], lkIsScalarSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl))))

private theorem mem_coreCert_malloc_n :
    ⟨"c0_mheap_malloc", ty2, ty1, c0MheapMallocSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ ?_)))
  dsimp only [multiHeapSpecs]
  exact List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl)

private theorem mem_coreFull_of_coreCert_n {e : SpecEntry} (h : e ∈ lkCoreCertSpecs) :
    e ∈ lkCoreFullCertSpecs := by
  dsimp only [lkCoreFullCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

private theorem mem_indWp4_of_coreCert_n {e : SpecEntry} (h : e ∈ lkCoreCertSpecs) :
    e ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

private theorem mem_lctxVal_of_coreCert_n {e : SpecEntry} (h : e ∈ lkCoreCertSpecs) :
    e ∈ lkLocalCtxValidateCertSpecs := by
  dsimp only [lkLocalCtxValidateCertSpecs, lkLocalCtxCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ h)

private theorem mem_quotBuild_of_coreCert_n {e : SpecEntry} (h : e ∈ lkCoreCertSpecs) :
    e ∈ lkQuotBuildCertSpecs := by
  dsimp only [lkQuotBuildCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ h)

private theorem mem_std3_of_envCert_n {e : SpecEntry} (h : e ∈ lkEnvCertSpecs) :
    e ∈ lkStd3CleanFlagsCertSpecs := by
  dsimp only [lkStd3CleanFlagsCertSpecs]; exact List.mem_append_left _ h

private theorem mem_addChk_of_envCert_n {e : SpecEntry} (h : e ∈ lkEnvCertSpecs) :
    e ∈ lkAddDeclChecksCertSpecs := by
  dsimp only [lkAddDeclChecksCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ h)

private theorem mem_envCert_isScalar_n :
    ⟨"lk_is_scalar", ty1, [i32], lkIsScalarSpec, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 2) rfl)))))

private theorem mem_envCert_unbox_n :
    ⟨"lk_unbox", ty1, ty1, lkUnboxSpec, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 1) rfl)))))

private theorem mem_envCert_malloc_n :
    ⟨"c0_mheap_malloc", ty2, ty1, c0MheapMallocSpec, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ ?_))))
  dsimp only [multiHeapSpecs]
  exact List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl)

private theorem mem_envCert_isUnsafe_n :
    ⟨"lk_decl_is_unsafe_induct", ty1, [i32], lkDeclIsUnsafeInductSpec, false⟩ ∈
      lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 109) rfl))))

private theorem mem_envCert_lparams_n :
    ⟨"lk_decl_induct_lparams", ty1, ty1, lkFieldGetSpec 0, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 112) rfl))))

private theorem mem_envCert_nparams_n :
    ⟨"lk_decl_induct_nparams", ty1, ty1, lkFieldGetSpec 1, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 113) rfl))))

private theorem mem_lctxVal_lctxInit_n :
    ⟨"lk_lctx_init", ty2, [], lkLctxInitSpec, false⟩ ∈ lkLocalCtxValidateCertSpecs := by
  dsimp only [lkLocalCtxValidateCertSpecs, lkLocalCtxCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 14) rfl))

private theorem mem_indWp4_objvecInit_n :
    ⟨"lk_ind_objvec_init", ty1, [], lkIndObjVecInitSpec, false⟩ ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 0) rfl))))

private theorem mWr64_pres_frame_n {a v v0 : BitVec 64} {F : Mem 64 → Prop}
    {m : Mem 64} {k : Mem 64 → Prop}
    (hF : (cell64 a v0 ⋆ F) m) (hw : Env.InductiveNestedWp2.mWr64 a v k m) :
    Env.InductiveNestedWp2.mWr64 a v (fun m' => k m' ∧ (cell64 a v ⋆ F) m') m := by
  rcases hw with ⟨old, R, hm, hk⟩
  obtain ⟨m1, mR1, hu1, hd1, h1, hR1⟩ := sep_iff.mp hm
  obtain ⟨m2, mF2, hu2, hd2, h2, hF2⟩ := sep_iff.mp hF
  have hEq : mR1 = mF2 := sep_same_dom_compl_eq_i7
    (region_mem_iff (cell_to_region (b := 8) h1))
    (region_mem_iff (cell_to_region (b := 8) h2)) hu1 hd1 hu2 hd2
  exact ⟨v0, Eq mF2, sep_iff.mpr ⟨m2, mF2, hu2, hd2, h2, rfl⟩, fun m' hm' =>
    ⟨hk m' (sep_mono_r (fun _ h => h ▸ (hEq ▸ hR1)) hm'),
      sep_mono_r (fun _ h => h ▸ hF2) hm'⟩⟩

private theorem mWr32_pres_frame_n {a : BitVec 64} {v v0 : BitVec 32} {F : Mem 64 → Prop}
    {m : Mem 64} {k : Mem 64 → Prop}
    (hF : (cell (t := i32) a v0 ⋆ F) m) (hw : Env.InductiveNestedWp2.mWr32 a v k m) :
    Env.InductiveNestedWp2.mWr32 a v (fun m' => k m' ∧ (cell (t := i32) a v ⋆ F) m') m := by
  rcases hw with ⟨old, R, hm, hk⟩
  obtain ⟨m1, mR1, hu1, hd1, h1, hR1⟩ := sep_iff.mp hm
  obtain ⟨m2, mF2, hu2, hd2, h2, hF2⟩ := sep_iff.mp hF
  have hEq : mR1 = mF2 := sep_same_dom_compl_eq_i7
    (region_mem_iff (cell_to_region (b := 4) h1))
    (region_mem_iff (cell_to_region (b := 4) h2)) hu1 hd1 hu2 hd2
  exact ⟨v0, Eq mF2, sep_iff.mpr ⟨m2, mF2, hu2, hd2, h2, rfl⟩, fun m' hm' =>
    ⟨hk m' (sep_mono_r (fun _ h => h ▸ (hEq ▸ hR1)) hm'),
      sep_mono_r (fun _ h => h ▸ hF2) hm'⟩⟩

public section

/-! ## 1. Exact Prefix Unwrap/Enter Lemmas on `lkIndNestedPreK 1` -/

/-- Unwrap `"lk_nested_state_destroy"` in `lkIndNestedPreK 1 Γext Ψ ro` to
`lkNestedStateDestroySpec`. -/
theorem lkIndNestedPre1_unwrap_destroy {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st : BitVec 64} {rb : BitVec 32} {m : Mem 64} {Q : Post []}
    (h : lkIndNestedPreK 1 Γext Ψ ro "lk_nested_state_destroy" [i64, i32] [] (st, rb, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [], lkNestedStateDestroySpec (st, rb, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 1 =
      [] ++ ⟨lk_nested_state_destroy, fun _ => lkNestedStateDestroySpec⟩ :: [] := rfl
  dsimp only [lkIndNestedPreK] at h; rw [hsp] at h
  exact envFold_extract_n_i7 (by simp) h

/-- Enter `"lk_nested_state_destroy"` in `lkIndNestedPreK 1 Γext Ψ ro` from
`lkNestedStateDestroySpec`. -/
theorem lkIndNestedPre1_enter_destroy {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st : BitVec 64} {rb : BitVec 32} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : lkNestedStateDestroySpec (st, rb, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 1 Γext Ψ ro "lk_nested_state_destroy" [i64, i32] [] (st, rb, ()) m Q X := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 1 =
      [] ++ ⟨lk_nested_state_destroy, fun _ => lkNestedStateDestroySpec⟩ :: [] := rfl
  dsimp only [lkIndNestedPreK]; rw [hsp]
  exact envFold_enter_n_i7 (by simp) h

/-- Unwrap `"lk_decl_induct_nparams"` in `lkIndNestedPreK 1 Γext Ψ ro` to `lkFieldGetSpec 1`. -/
theorem lkIndNestedPre1_unwrap_nparams {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndNestedPreK 1 Γext Ψ ro "lk_decl_induct_nparams" ty1 ty1 (d, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkFieldGetSpec 1 (d, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hni1 : "lk_decl_induct_nparams" ∉ ((lkIndNestedAllSteps (Ψ ro)).take 1).map (·.fn.name) := by
    rw [lkIndNestedAllSteps_take_names_i7]; exact list_not_mem_n (by t_kernel_rfl)
  dsimp only [lkIndNestedPreK] at h
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_decl_induct_nparams" ty1 ty1 hni1] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  rcases hL1 with hb | hI
  · rcases hb with hC | hF | hL | hQ | hA | hW | ⟨hni, _⟩
    · exact False.elim (ofTable_notin_n
        (not_mem_of_sigs_n lkCoreFullCertSpecs_sigs (by t_kernel_rfl)) hC)
    · exact ⟨Q1, ofTable_extract_n
        (nodup_of_sigs_n lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
        (mem_std3_of_envCert_n mem_envCert_nparams_n) hF, hQ1⟩
    · exact False.elim (ofTable_notin_n
        (not_mem_of_sigs_n lkLocalCtxValidateCertSpecs_sigs (by t_kernel_rfl)) hL)
    · exact False.elim (ofTable_notin_n
        (not_mem_of_sigs_n lkQuotBuildCertSpecs_sigs (by t_kernel_rfl)) hQ)
    · exact ⟨Q1, ofTable_extract_n
        (nodup_of_sigs_n lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
        (mem_addChk_of_envCert_n mem_envCert_nparams_n) hA, hQ1⟩
    · exact False.elim (ofTable_notin_n
        (not_mem_of_sigs_n lkIndWp4CertSpecs_sigs (by t_kernel_rfl)) hW)
    · exact False.elim (hni (list_mem_n (by t_kernel_rfl)))
  · dsimp only [lkIndFullEnv] at hI
    have hsp : lkIndSteps (Ψ ro) =
        (lkIndSteps (Ψ ro)).take 1 ++
        ⟨lk_decl_induct_nparams, fun _ => lkFieldGetSpec 1⟩ ::
        (lkIndSteps (Ψ ro)).drop 2 := rfl
    rw [hsp] at hI
    have hniP : "lk_decl_induct_nparams" ∉ ((lkIndSteps (Ψ ro)).drop 2).map (·.fn.name) := by
      have hEq : ((lkIndSteps (Ψ ro)).drop 2).map (·.fn.name) =
          ((lkIndDecl6_fns ++ lkIndRem37_fns).drop 2).map Fn.name := by
        change ((lkIndSteps (Ψ ro)).drop 2).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
        rw [List.map_drop, ← List.map_map]; rfl
      rw [hEq]; exact list_not_mem_n (by t_kernel_rfl)
    obtain ⟨Q2, h2, hQ2⟩ := envFold_extract_i_i7 hniP hI
    exact ⟨Q2, h2, fun r m' hx => hQ1 r m' (hQ2 r m' hx)⟩

/-- Enter `"lk_decl_induct_nparams"` in `lkIndNestedPreK 1 Γext Ψ ro` from `lkFieldGetSpec 1`. -/
theorem lkIndNestedPre1_enter_nparams {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkFieldGetSpec 1 (d, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 1 Γext Ψ ro "lk_decl_induct_nparams" ty1 ty1 (d, ()) m Q X :=
  lkNestedPre1_enter_base0_n (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inr (Or.inl (ofTable_enter_n
      (nodup_of_sigs_n lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
      (mem_std3_of_envCert_n mem_envCert_nparams_n) h)))

/-- Unwrap `"lk_is_scalar"` in `lkIndNestedPreK 1 Γext Ψ ro` to `lkIsScalarSpec`. -/
theorem lkIndNestedPre1_unwrap_isScalar {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {x : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkIndNestedPreK 1 Γext Ψ ro "lk_is_scalar" ty1 [i32] (x, ()) m Q
      (fun _ _ _ _ => False)) :
    Q (if isTaggedScalar x then 1#32 else 0#32, ()) m := by
  obtain ⟨Q', hs, hQ'⟩ := lkNestedPre1_unwrap_any_n
    (e := ⟨"lk_is_scalar", ty1, [i32], lkIsScalarSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inr (mem_coreFull_of_coreCert_n mem_coreCert_isScalar_n))
    (Or.inr (mem_std3_of_envCert_n mem_envCert_isScalar_n))
    (Or.inr (mem_lctxVal_of_coreCert_n mem_coreCert_isScalar_n))
    (Or.inr (mem_quotBuild_of_coreCert_n mem_coreCert_isScalar_n))
    (Or.inr (mem_addChk_of_envCert_n mem_envCert_isScalar_n))
    (Or.inr (mem_indWp4_of_coreCert_n mem_coreCert_isScalar_n)) h
  exact hQ' _ _ hs

/-- Enter `"lk_is_scalar"` in `lkIndNestedPreK 1 Γext Ψ ro` from `lkIsScalarSpec`. -/
theorem lkIndNestedPre1_enter_isScalar {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {x : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : Q (if isTaggedScalar x then 1#32 else 0#32, ()) m) :
    lkIndNestedPreK 1 Γext Ψ ro "lk_is_scalar" ty1 [i32] (x, ()) m Q X :=
  lkNestedPre1_enter_base0_n (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inl (ofTable_enter_n
      (nodup_of_sigs_n lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs)
      (mem_coreFull_of_coreCert_n mem_coreCert_isScalar_n) h))

/-- Unwrap `"c0_mheap_malloc"` in `lkIndNestedPreK 1 Γext Ψ ro` to `c0MheapMallocSpec`. -/
theorem lkIndNestedPre1_unwrap_malloc {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt sz : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndNestedPreK 1 Γext Ψ ro "c0_mheap_malloc" ty2 ty1 (rt, sz, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, c0MheapMallocSpec (rt, sz, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkNestedPre1_unwrap_any_n (e := ⟨"c0_mheap_malloc", ty2, ty1, c0MheapMallocSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inr (mem_coreFull_of_coreCert_n mem_coreCert_malloc_n))
    (Or.inr (mem_std3_of_envCert_n mem_envCert_malloc_n))
    (Or.inr (mem_lctxVal_of_coreCert_n mem_coreCert_malloc_n))
    (Or.inr (mem_quotBuild_of_coreCert_n mem_coreCert_malloc_n))
    (Or.inr (mem_addChk_of_envCert_n mem_envCert_malloc_n))
    (Or.inr (mem_indWp4_of_coreCert_n mem_coreCert_malloc_n)) h

/-- Enter `"c0_mheap_malloc"` in `lkIndNestedPreK 1 Γext Ψ ro` from `c0MheapMallocSpec`. -/
theorem lkIndNestedPre1_enter_malloc {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt sz : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : c0MheapMallocSpec (rt, sz, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 1 Γext Ψ ro "c0_mheap_malloc" ty2 ty1 (rt, sz, ()) m Q X :=
  lkNestedPre1_enter_base0_n (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inl (ofTable_enter_n
      (nodup_of_sigs_n lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs)
      (mem_coreFull_of_coreCert_n mem_coreCert_malloc_n) h))

/-- Unwrap `"lk_lctx_init"` in `lkIndNestedPreK 1 Γext Ψ ro` to `lkLctxInitSpec`. -/
theorem lkIndNestedPre1_unwrap_lctxInit {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {lc pool : BitVec 64} {m : Mem 64} {Q : Post []}
    (h : lkIndNestedPreK 1 Γext Ψ ro "lk_lctx_init" ty2 [] (lc, pool, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [], lkLctxInitSpec (lc, pool, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkNestedPre1_unwrap_any_n (e := ⟨"lk_lctx_init", ty2, [], lkLctxInitSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl))
    (Or.inr mem_lctxVal_lctxInit_n) (Or.inl (by t_kernel_rfl))
    (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl)) h

/-- Enter `"lk_lctx_init"` in `lkIndNestedPreK 1 Γext Ψ ro` from `lkLctxInitSpec`. -/
theorem lkIndNestedPre1_enter_lctxInit {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {lc pool : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : lkLctxInitSpec (lc, pool, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 1 Γext Ψ ro "lk_lctx_init" ty2 [] (lc, pool, ()) m Q X :=
  lkNestedPre1_enter_base0_n (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inr (Or.inr (Or.inl (ofTable_enter_n
      (nodup_of_sigs_n lkLocalCtxValidateCertMod_checkAcyclicTrie lkLocalCtxValidateCertSpecs_sigs)
      mem_lctxVal_lctxInit_n h))))

/-- Unwrap `"lk_decl_induct_lparams"` in `lkIndNestedPreK 1 Γext Ψ ro` to `lkFieldGetSpec 0`. -/
theorem lkIndNestedPre1_unwrap_lparams {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndNestedPreK 1 Γext Ψ ro "lk_decl_induct_lparams" ty1 ty1 (d, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkFieldGetSpec 0 (d, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkNestedPre1_unwrap_any_n (e := ⟨"lk_decl_induct_lparams", ty1, ty1, lkFieldGetSpec 0, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inl (by t_kernel_rfl)) (Or.inr (mem_std3_of_envCert_n mem_envCert_lparams_n))
    (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl))
    (Or.inr (mem_addChk_of_envCert_n mem_envCert_lparams_n)) (Or.inl (by t_kernel_rfl)) h

/-- Enter `"lk_decl_induct_lparams"` in `lkIndNestedPreK 1 Γext Ψ ro` from `lkFieldGetSpec 0`. -/
theorem lkIndNestedPre1_enter_lparams {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkFieldGetSpec 0 (d, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 1 Γext Ψ ro "lk_decl_induct_lparams" ty1 ty1 (d, ()) m Q X :=
  lkNestedPre1_enter_base0_n (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inr (Or.inl (ofTable_enter_n
      (nodup_of_sigs_n lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
      (mem_std3_of_envCert_n mem_envCert_lparams_n) h)))

/-- Unwrap `"lk_unbox"` in `lkIndNestedPreK 1 Γext Ψ ro` to `lkUnboxSpec`. -/
theorem lkIndNestedPre1_unwrap_unbox {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {x : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndNestedPreK 1 Γext Ψ ro "lk_unbox" ty1 ty1 (x, ()) m Q (fun _ _ _ _ => False)) :
    Q (lkUnbox x, ()) m := by
  obtain ⟨Q', hs, hQ'⟩ := lkNestedPre1_unwrap_any_n
    (e := ⟨"lk_unbox", ty1, ty1, lkUnboxSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inr (mem_coreFull_of_coreCert_n mem_coreCert_unbox_n))
    (Or.inr (mem_std3_of_envCert_n mem_envCert_unbox_n))
    (Or.inr (mem_lctxVal_of_coreCert_n mem_coreCert_unbox_n))
    (Or.inr (mem_quotBuild_of_coreCert_n mem_coreCert_unbox_n))
    (Or.inr (mem_addChk_of_envCert_n mem_envCert_unbox_n))
    (Or.inr (mem_indWp4_of_coreCert_n mem_coreCert_unbox_n)) h
  exact hQ' _ _ hs

/-- Enter `"lk_unbox"` in `lkIndNestedPreK 1 Γext Ψ ro` from `lkUnboxSpec`. -/
theorem lkIndNestedPre1_enter_unbox {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {x : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : Q (lkUnbox x, ()) m) :
    lkIndNestedPreK 1 Γext Ψ ro "lk_unbox" ty1 ty1 (x, ()) m Q X :=
  lkNestedPre1_enter_base0_n (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inl (ofTable_enter_n
      (nodup_of_sigs_n lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs)
      (mem_coreFull_of_coreCert_n mem_coreCert_unbox_n) h))

/-- Unwrap `"lk_decl_is_unsafe_induct"` in `lkIndNestedPreK 1 Γext Ψ ro` to
`lkDeclIsUnsafeInductSpec`. -/
theorem lkIndNestedPre1_unwrap_isUnsafe {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkIndNestedPreK 1 Γext Ψ ro "lk_decl_is_unsafe_induct" ty1 [i32] (d, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32], lkDeclIsUnsafeInductSpec (d, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkNestedPre1_unwrap_any_n
    (e := ⟨"lk_decl_is_unsafe_induct", ty1, [i32], lkDeclIsUnsafeInductSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inl (by t_kernel_rfl)) (Or.inr (mem_std3_of_envCert_n mem_envCert_isUnsafe_n))
    (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl))
    (Or.inr (mem_addChk_of_envCert_n mem_envCert_isUnsafe_n)) (Or.inl (by t_kernel_rfl)) h

/-- Enter `"lk_decl_is_unsafe_induct"` in `lkIndNestedPreK 1 Γext Ψ ro` from
`lkDeclIsUnsafeInductSpec`. -/
theorem lkIndNestedPre1_enter_isUnsafe {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkDeclIsUnsafeInductSpec (d, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 1 Γext Ψ ro "lk_decl_is_unsafe_induct" ty1 [i32] (d, ()) m Q X :=
  lkNestedPre1_enter_base0_n (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inr (Or.inl (ofTable_enter_n
      (nodup_of_sigs_n lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
      (mem_std3_of_envCert_n mem_envCert_isUnsafe_n) h)))

/-- Unwrap `"lk_ind_objvec_init"` in `lkIndNestedPreK 1 Γext Ψ ro` to `lkIndObjVecInitSpec`. -/
theorem lkIndNestedPre1_unwrap_objvecInit {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {v : BitVec 64} {m : Mem 64} {Q : Post []}
    (h : lkIndNestedPreK 1 Γext Ψ ro "lk_ind_objvec_init" ty1 [] (v, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [], lkIndObjVecInitSpec (v, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkNestedPre1_unwrap_any_n (e := ⟨"lk_ind_objvec_init", ty1, [], lkIndObjVecInitSpec, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl))
    (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl))
    (Or.inl (by t_kernel_rfl)) (Or.inr mem_indWp4_objvecInit_n) h

/-- Enter `"lk_ind_objvec_init"` in `lkIndNestedPreK 1 Γext Ψ ro` from `lkIndObjVecInitSpec`. -/
theorem lkIndNestedPre1_enter_objvecInit {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {v : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : lkIndObjVecInitSpec (v, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 1 Γext Ψ ro "lk_ind_objvec_init" ty1 [] (v, ()) m Q X :=
  lkNestedPre1_enter_base0_n (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ofTable_enter_n
      (nodup_of_sigs_n lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs)
      mem_indWp4_objvecInit_n h)))))))

end

private theorem lkLctxInit_pres_frame_n {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {lc pool : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64} {k : Mem 64 → Prop}
    (hF : (region lc 24 ⋆ F) m)
    (hCall : Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro) "lk_lctx_init"
      ty2 (lc, pool, ()) k m) :
    Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro) "lk_lctx_init"
      ty2 (lc, pool, ()) (fun m' => k m' ∧ (lkLocalCtxMem lc 1#64 0#64 pool ⋆ F) m') m := by
  rcases hCall with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, ⟨R, hm, hk⟩, hQ1⟩ := lkIndNestedPre1_unwrap_lctxInit hc
  obtain ⟨m1, mR1, hu1, hd1, h1, hR1⟩ := sep_iff.mp hm
  obtain ⟨m2, mF2, hu2, hd2, h2, hF2⟩ := sep_iff.mp hF
  have hEq : mR1 = mF2 := sep_same_dom_compl_eq_i7
    (region_mem_iff h1) (region_mem_iff h2) hu1 hd1 hu2 hd2
  refine ⟨fun () m' => Q1 () m' ∧ (lkLocalCtxMem lc 1#64 0#64 pool ⋆ F) m',
    lkIndNestedPre1_enter_lctxInit ⟨Eq mF2, sep_iff.mpr ⟨m2, mF2, hu2, hd2, h2, rfl⟩,
      fun m' hm' => ⟨hk m' (sep_mono_r (fun _ h => h ▸ (hEq ▸ hR1)) hm'),
        sep_mono_r (fun _ h => h ▸ hF2) hm'⟩⟩,
    fun () m' ⟨hq1, hf'⟩ => ⟨hQ0 () m' (hQ1 () m' hq1), hf'⟩⟩

private theorem lkObjVecInit_pres_frame_n {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64} {k : Mem 64 → Prop}
    (hF : (region v 24 ⋆ F) m)
    (hCall : Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro) "lk_ind_objvec_init"
      ty1 (v, ()) k m) :
    Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro) "lk_ind_objvec_init"
      ty1 (v, ()) (fun m' => k m' ∧ (lkIndObjVecMem v 0#64 0#64 0#64 ⋆ F) m') m := by
  rcases hCall with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, ⟨R, hm, hk⟩, hQ1⟩ := lkIndNestedPre1_unwrap_objvecInit hc
  obtain ⟨m1, mR1, hu1, hd1, h1, hR1⟩ := sep_iff.mp hm
  obtain ⟨m2, mF2, hu2, hd2, h2, hF2⟩ := sep_iff.mp hF
  have hEq : mR1 = mF2 := sep_same_dom_compl_eq_i7
    (region_mem_iff h1) (region_mem_iff h2) hu1 hd1 hu2 hd2
  refine ⟨fun () m' => Q1 () m' ∧ (lkIndObjVecMem v 0#64 0#64 0#64 ⋆ F) m',
    lkIndNestedPre1_enter_objvecInit ⟨Eq mF2, sep_iff.mpr ⟨m2, mF2, hu2, hd2, h2, rfl⟩,
      fun m' hm' => ⟨hk m' (sep_mono_r (fun _ h => h ▸ (hEq ▸ hR1)) hm'),
        sep_mono_r (fun _ h => h ▸ hF2) hm'⟩⟩,
    fun () m' ⟨hq1, hf'⟩ => ⟨hQ0 () m' (hQ1 () m' hq1), hf'⟩⟩

public section

/-! ## 2. Clean `320`-B `LkNestedState` Post-Init Ownership & `lk_nested_state_new` Walker -/

/-- Direct `MR 99` `sfNestedStateOwned_of_clean320` specialization for a clean `320`-byte
`LkNestedState` whenever `den.denEnv m envPtr ·` is deterministic at `lkenv`. -/
theorem sfNestedStateOwned_at_clean320 {rt pool envPtr opsPtr st : BitVec 64}
    {den : Env.InductiveCicBridge.LkHeapDen}
    {addrs : LkTcCallbackAddrs} {H0 H : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrameH : LkHeapMap → Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {KeepExtra : LkHeapMap → Mem 64 → Prop} {F : Mem 64 → Prop}
    {lps np : BitVec 64} {isU saf : BitVec 32} {lkenv : LkEnv} {m : Mem 64}
    (hstNe : st ≠ 0#64)
    (hNoWrap : st + 128#64 ≠ 0#64 ∧ st + 152#64 ≠ 0#64 ∧ st + 176#64 ≠ 0#64 ∧
      st + 200#64 ≠ 0#64 ∧ st + 224#64 ≠ 0#64 ∧ st + 248#64 ≠ 0#64 ∧
      st + 272#64 ≠ 0#64 ∧ st + 296#64 ≠ 0#64)
    (hNeKept : ∀ bp ∈ kept, bp.2 ≠ st)
    (hDenEq : den.denEnv = sfOpsDenEnvFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
      ExtFrameH (fun H mx => KeepExtra H mx ∧ SfScratchOwned (sfScratchOwn rt) kept mx))
    (hKeepPres : ∀ H m1 m2, KeepExtra H m1 →
      (∃ R1, (LkLiveHeapExtCore rt H ⋆ R1) m1) → (∃ R2, (LkLiveHeapExtCore rt H ⋆ R2) m2) →
      KeepExtra H m2)
    (hDet : ∀ lkenv', den.denEnv m envPtr lkenv' → lkenv' = lkenv)
    (hLe : LkHeapLeOn (HeapReach H0 Roots) H0 H)
    (hKEx : KeepExtra H m) (hOwnK : SfScratchOwned (sfScratchOwn rt) kept m)
    (hOwnSt : sfScratchOwn rt 320#64 st m)
    (hMem : (LkLiveHeapExtCore rt H ⋆
      lkNestedState320Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lps np isU saf 1#64
        1#64 1#64 0#64 (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
        (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
        (0#64, 0#64, 0#64) ⋆ sfScratchPad 320#64 st ⋆
      (fun mx => ∃ eb pd,
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
          (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv ⋆ ExtFrameH H ⋆ F) mx)) m) :
    SfNestedStateOwned den rt envPtr st m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hNoWrap
  exact sfNestedStateOwned_of_clean320 hstNe h1 h2 h3 h4 h5 h6 h7 h8 (Or.inr rfl) (Or.inr rfl)
    hNeKept hDenEq hKeepPres
    (fun lkenv' hDen' => by
      have hEq := hDet lkenv' hDen'; subst hEq
      exact ⟨H, F, hLe, hKEx, hOwnK, hOwnSt, hMem⟩)
    ⟨_, by dsimp only [lkNestedState320Mem, lkNestedStateHdr128Mem] at hMem; fperm hMem⟩

/-- Post-`8× objvec_init` clean `320`-B state predicate produced by
`lkNestedStateNewSpec_walk_clean320` right before `lk_ind_mk_nested_fresh_name`. -/
@[expose] def SfClean320StateAt {rt : BitVec 64} (addrs : LkTcCallbackAddrs) (H0 : LkHeapMap)
    (Roots : BitVec 64 → Prop) (ExtFrameH : LkHeapMap → Mem 64 → Prop)
    (kept : List (BitVec 64 × BitVec 64)) (KeepExtra : LkHeapMap → Mem 64 → Prop)
    (pool envPtr opsPtr st lps np : BitVec 64) (isU saf : BitVec 32)
    (lkenv : LkEnv) (m1 : Mem 64) : Prop :=
  st ≠ 0#64 ∧ st.toNat + 320 < 2 ^ 64 ∧ (∀ bp ∈ kept, bp.2 ≠ st) ∧
  ∃ (H : LkHeapMap) (F : Mem 64 → Prop),
    LkHeapLeOn (HeapReach H0 Roots) H0 H ∧ KeepExtra H m1 ∧
    SfScratchOwned (sfScratchOwn rt) kept m1 ∧ sfScratchOwn rt 320#64 st m1 ∧
    (LkLiveHeapExtCore rt H ⋆
      lkNestedState320Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lps np isU saf 1#64
        1#64 1#64 0#64 (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
        (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
        (0#64, 0#64, 0#64) ⋆ sfScratchPad 320#64 st ⋆
      (fun mx => ∃ eb pd,
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
          (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv ⋆ ExtFrameH H ⋆ F) mx)) m1

/-- **Direct Compiled `lk_nested_state_new` Clean-320 Walker
(`lkNestedStateNewSpec_walk_clean320`)**:
walks ALL of real compiled `lkNestedStateNewSpec` on `lkIndNestedPreK 1 Γext Ψ ro`:
`lk_decl_induct_nparams`, `lk_is_scalar` (`0#32 → 0#64`), `c0_mheap_malloc(rt, 320)` (`0#64` OOM
exit via `sfLiveExtCore_malloc_scratch`), `sfRegion320_to_nestedState`, all `14` header writes,
`lk_lctx_init`, `lk_decl_induct_lparams`, `lk_unbox`, `lk_decl_is_unsafe_induct`, and all
`8× lk_ind_objvec_init`, producing `den.denEnv m1 envPtr lkenv` AND exact `SfClean320StateAt`! -/
theorem lkNestedStateNewSpec_walk_clean320 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen}
    {addrs : LkTcCallbackAddrs} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrameH : LkHeapMap → Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {KeepExtra : LkHeapMap → Mem 64 → Prop}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64} {Q : Post ty1}
    (hDenEq : den.denEnv = sfOpsDenEnvFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
      ExtFrameH (fun H mx => KeepExtra H mx ∧ SfScratchOwned (sfScratchOwn rt) kept mx))
    (hKeepPres : ∀ H m1 m2, KeepExtra H m1 →
      (∃ R1, (LkLiveHeapExtCore rt H ⋆ R1) m1) → (∃ R2, (LkLiveHeapExtCore rt H ⋆ R2) m2) →
      KeepExtra H m2)
    (hPostPfx : ∀ {st lps np : BitVec 64} {isU saf : BitVec 32} {m1 : Mem 64} {Q0 : Post ty1},
      den.denEnv m1 envPtr lkenv →
      SfClean320StateAt (rt := rt) addrs H0 Roots ExtFrameH kept KeepExtra pool envPtr opsPtr
        st lps np isU saf lkenv m1 →
      Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro) "lk_ind_mk_nested_fresh_name"
        ty1 i64 (rt, ())
        (fun pfx m2 =>
          if pfx = 0#64 then
            Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro) "lk_nested_state_destroy"
              [i64, i32] (st, 0#32, ()) (fun m3 => Q0 (0#64, ()) m3) m2
          else
            Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro) "lk_ngen_init" ty2
              (st + 32#64, pfx, ())
              (Env.InductiveNestedWp2.cDec (lkIndNestedPreK 1 Γext Ψ ro) rt pfx
              (Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro) "lk_ind_mk_nested_name"
                ty1 i64 (rt, ()) (fun gn m3 =>
                  if gn = 0#64 then
                    Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro)
                      "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
                      (fun m4 => Q0 (0#64, ()) m4) m3
                  else
                    Env.InductiveNestedWp2.mWr64 (st + 104#64) gn
                    (Env.InductiveNestedWp2.mRd64 (st + 72#64) (fun lps1 =>
                    Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro)
                      "lk_level_lparams_to_levels" ty2 i64 (rt, lps1, ()) (fun lvls m4 =>
                        if lvls = 0#64 then
                          Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro)
                            "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
                            (fun m5 => Q0 (0#64, ()) m5) m4
                        else
                          Env.InductiveNestedWp2.mWr64 (st + 96#64) lvls
                          (Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro)
                            "lk_decl_induct_types" ty1 i64 (declPtr, ()) (fun ts0 m5 =>
                              ∃ fuel : Nat, lkNestedStateNewLoop (lkIndNestedPreK 1 Γext Ψ ro)
                                rt st Q0 fuel ts0 m5)) m4))) m3))) m2) m1 →
      Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro) "lk_ind_mk_nested_fresh_name"
        ty1 i64 (rt, ())
        (fun pfx m2 =>
          if pfx = 0#64 then
            Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro) "lk_nested_state_destroy"
              [i64, i32] (st, 0#32, ())
              (fun m3 => Q0 (0#64, ()) m3 ∧
                (0#64 ≠ 0#64 → den.denEnv m3 envPtr lkenv ∧
                  SfNestedStateOwned den rt envPtr 0#64 m3)) m2
          else
            Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro) "lk_ngen_init" ty2
              (st + 32#64, pfx, ())
              (Env.InductiveNestedWp2.cDec (lkIndNestedPreK 1 Γext Ψ ro) rt pfx
              (Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro) "lk_ind_mk_nested_name"
                ty1 i64 (rt, ()) (fun gn m3 =>
                  if gn = 0#64 then
                    Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro)
                      "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
                      (fun m4 => Q0 (0#64, ()) m4 ∧
                        (0#64 ≠ 0#64 → den.denEnv m4 envPtr lkenv ∧
                          SfNestedStateOwned den rt envPtr 0#64 m4)) m3
                  else
                    Env.InductiveNestedWp2.mWr64 (st + 104#64) gn
                    (Env.InductiveNestedWp2.mRd64 (st + 72#64) (fun lps1 =>
                    Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro)
                      "lk_level_lparams_to_levels" ty2 i64 (rt, lps1, ()) (fun lvls m4 =>
                        if lvls = 0#64 then
                          Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro)
                            "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
                            (fun m5 => Q0 (0#64, ()) m5 ∧
                              (0#64 ≠ 0#64 → den.denEnv m5 envPtr lkenv ∧
                                SfNestedStateOwned den rt envPtr 0#64 m5)) m4
                        else
                          Env.InductiveNestedWp2.mWr64 (st + 96#64) lvls
                          (Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro)
                            "lk_decl_induct_types" ty1 i64 (declPtr, ()) (fun ts0 m5 =>
                              ∃ fuel : Nat, lkNestedStateNewLoop (lkIndNestedPreK 1 Γext Ψ ro)
                                rt st
                                (fun (r, ()) mr => Q0 (r, ()) mr ∧
                                  (r ≠ 0#64 → den.denEnv mr envPtr lkenv ∧
                                    SfNestedStateOwned den rt envPtr r mr))
                                fuel ts0 m5)) m4))) m3))) m2) m1)
    (hDen : den.denEnv m envPtr lkenv)
    (hSpec : lkNestedStateNewSpec (lkIndNestedPreK 1 Γext Ψ ro)
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkNestedStateNewSpec (lkIndNestedPreK 1 Γext Ψ ro)
      (rt, pool, envPtr, declPtr, opsPtr, ()) m
      (fun (st, ()) m' => Q (st, ()) m' ∧
        (st ≠ 0#64 → den.denEnv m' envPtr lkenv ∧ SfNestedStateOwned den rt envPtr st m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkNestedStateNewSpec] at hSpec ⊢
  -- Step 1: `lk_decl_induct_nparams` (read-only)
  rcases hSpec with ⟨Q1, hc1, hQ1⟩
  obtain ⟨Q1', ⟨npObj, Rnp, hmNp, hq1'⟩, hQ1'⟩ := lkIndNestedPre1_unwrap_nparams hc1
  have hScCall := hQ1 (npObj, ()) m (hQ1' (npObj, ()) m hq1')
  refine ⟨fun r m' => r = (npObj, ()) ∧ m' = m,
    lkIndNestedPre1_enter_nparams ⟨npObj, Rnp, hmNp, ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨x1, ⟨⟩⟩ m1' ⟨hx1, hm1'⟩; cases hx1; subst m1'
  -- Step 2: `lk_is_scalar` (read-only)
  rcases hScCall with ⟨Q2, hc2, hQ2⟩
  have hBrSc := hQ2 _ _ (lkIndNestedPre1_unwrap_isScalar hc2)
  refine ⟨fun r m' => r = (if isTaggedScalar npObj then 1#32 else 0#32, ()) ∧ m' = m,
    lkIndNestedPre1_enter_isScalar ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨x2, ⟨⟩⟩ m2' ⟨hx2, hm2'⟩; cases hx2; subst m2'
  dsimp only at hBrSc ⊢
  by_cases hsc : (if isTaggedScalar npObj then (1#32 : BitVec 32) else 0#32) = 0#32
  · rw [ite_eq_left hsc] at hBrSc ⊢; exact ⟨hBrSc, fun h0 => absurd rfl h0⟩
  · rw [ite_eq_right hsc] at hBrSc ⊢
    -- Step 3: `c0_mheap_malloc(rt, 320)` via `sfLiveExtCore_malloc_scratch`!
    rcases hBrSc with ⟨Q3, hc3, hQ3⟩
    obtain ⟨Q3', hMal, hQ3'⟩ := lkIndNestedPre1_unwrap_malloc hc3
    have hDen0 := hDen; rw [hDenEq] at hDen0
    rcases hDen0 with ⟨H, F, hLe, ⟨hKEx, hOwnK⟩, hEnv0⟩
    obtain ⟨mCore, mRest0, hu0, hd0, ⟨eb, pd, hOpsCore⟩, hEF⟩ := sep_iff.mp
      (by fperm hEnv0 : (sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H envPtr lkenv ⋆
        (ExtFrameH H ⋆ F)) m)
    let OpsEnv : Mem 64 → Prop := fun mx => ∃ eb pd,
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
        (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv ⋆ ExtFrameH H ⋆ F) mx
    have hCore0 : (LkLiveHeapExtCore rt H ⋆ OpsEnv) m := by
      have h1 : (LkLiveHeapExtCore rt H ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
           (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv ⋆ ExtFrameH H ⋆ F)) m := by
        dsimp only [lkConcreteHeapDenExt] at hOpsCore ⊢
        have t := sep_iff.mpr ⟨mCore, mRest0, hu0, hd0, hOpsCore, hEF⟩; fperm t
      exact sep_mono_r (fun _ ho => ⟨eb, pd, ho⟩) h1
    have hMal' := sfLiveExtCore_malloc_scratch (sz := 320#64) (by decide) hCore0 hOwnK hMal
    have hMalFit : c0MheapMallocSpec (rt, 320#64, ()) m
        (fun (st, ()) m1 =>
          (Q3' (st, ()) m1 ∧ (st ≠ 0#64 →
            (LkLiveHeapExtCore rt H ⋆ region st 320 ⋆ sfScratchPad 320#64 st ⋆ OpsEnv) m1 ∧
            sfScratchOwn rt 320#64 st m1 ∧ SfScratchOwned (sfScratchOwn rt) kept m1 ∧
            ∀ bp ∈ kept, st ≠ bp.2)) ∧
          (st ≠ 0#64 → st.toNat + 320 < 2 ^ 64)) (fun _ _ _ _ => False) := by
      rcases hMal' with ⟨rg, lv, Rm, hm, hk⟩
      refine ⟨rg, lv, Rm, hm, fun st m1 hp => ⟨hk st m1 hp, fun hne => ?_⟩⟩
      rcases hp with ⟨rfl, _, _⟩ | ⟨_, c, _, _, _, h320, _, _, _, hfit, _, _⟩
      · exact absurd rfl hne
      · have h320' : 320 ≤ c := h320; omega
    refine ⟨_, lkIndNestedPre1_enter_malloc hMalFit, ?_⟩
    rintro ⟨st, ⟨⟩⟩ m1 ⟨⟨hq3', hMalOk⟩, hStFit⟩
    have hInit := hQ3 (st, ()) m1 (hQ3' (st, ()) m1 hq3')
    dsimp only at hInit ⊢
    by_cases hst0 : st = 0#64
    · rw [ite_eq_left hst0] at hInit ⊢; exact ⟨hInit, fun hne => absurd rfl hne⟩
    · rw [ite_eq_right hst0] at hInit ⊢
      obtain ⟨hMem1, hOwnSt1, hOwnK1, hNeKept1⟩ := hMalOk hst0
      have hStFits := hStFit hst0
      obtain ⟨mCore1, mRest1, huC1, hdC1, hCoreM1, hRest1⟩ := sep_iff.mp
        (by fperm hMem1 : (LkLiveHeapExtCore rt H ⋆
          (region st 320 ⋆ sfScratchPad 320#64 st ⋆ OpsEnv)) m1)
      let BaseF : Mem 64 → Prop := Eq mCore1 ⋆ sfScratchPad 320#64 st ⋆ OpsEnv
      have hReg320 : (region st 320 ⋆ BaseF) m1 := by
        have t := sep_iff.mpr ⟨mCore1, mRest1, huC1, hdC1, rfl, hRest1⟩; fperm t
      have hSplit1 : ∃ (v0 v8 v16 v24 v32 v40 v72 v80 v96 v104 v112 v120 : BitVec 64)
          (v88 v92 : BitVec 32),
          (cell64 st v0 ⋆ cell64 (st + 8#64) v8 ⋆ cell64 (st + 16#64) v16 ⋆
           cell64 (st + 24#64) v24 ⋆ cell64 (st + 32#64) v32 ⋆ cell64 (st + 40#64) v40 ⋆
           region (st + 48#64) 24 ⋆ cell64 (st + 72#64) v72 ⋆ cell64 (st + 80#64) v80 ⋆
           cell (t := i32) (st + 88#64) v88 ⋆ cell (t := i32) (st + 92#64) v92 ⋆
           cell64 (st + 96#64) v96 ⋆ cell64 (st + 104#64) v104 ⋆ cell64 (st + 112#64) v112 ⋆
           cell64 (st + 120#64) v120 ⋆
           region (st + 128#64) 24 ⋆ region (st + 152#64) 24 ⋆ region (st + 176#64) 24 ⋆
           region (st + 200#64) 24 ⋆ region (st + 224#64) 24 ⋆ region (st + 248#64) 24 ⋆
           region (st + 272#64) 24 ⋆ region (st + 296#64) 24 ⋆ BaseF) m1 := by
        obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hReg320
        obtain ⟨v0, v8, v16, v24, v32, v40, v72, v80, v96, v104, v112, v120, v88, v92, hS⟩ :=
          sfRegion320_to_nestedState hA
        exact ⟨v0, v8, v16, v24, v32, v40, v72, v80, v96, v104, v112, v120, v88, v92,
          by have t := sep_iff.mpr ⟨mA, mB, hu, hd, hS, hB⟩; fperm t⟩
      rcases hSplit1 with ⟨v0, v8, v16, v24, v32, v40, v72, v80, v96, v104, v112, v120, v88, v92,
        hF1⟩
      let Tail8 : Mem 64 → Prop :=
        cell64 (st + 72#64) v72 ⋆ cell64 (st + 80#64) v80 ⋆
        cell (t := i32) (st + 88#64) v88 ⋆ cell (t := i32) (st + 92#64) v92 ⋆
        cell64 (st + 96#64) v96 ⋆ cell64 (st + 104#64) v104 ⋆ cell64 (st + 112#64) v112 ⋆
        cell64 (st + 120#64) v120 ⋆
        region (st + 128#64) 24 ⋆ region (st + 152#64) 24 ⋆ region (st + 176#64) 24 ⋆
        region (st + 200#64) 24 ⋆ region (st + 224#64) 24 ⋆ region (st + 248#64) 24 ⋆
        region (st + 272#64) 24 ⋆ region (st + 296#64) 24 ⋆ BaseF
      have hW0 := mWr64_pres_frame_n (by dsimp only [Tail8]; fperm hF1 :
        (cell64 st v0 ⋆ (cell64 (st + 8#64) v8 ⋆ cell64 (st + 16#64) v16 ⋆
          cell64 (st + 24#64) v24 ⋆ cell64 (st + 32#64) v32 ⋆ cell64 (st + 40#64) v40 ⋆
          region (st + 48#64) 24 ⋆ Tail8)) m1) hInit
      rcases hW0 with ⟨old0, R0, hm0, hk0⟩; refine ⟨old0, R0, hm0, fun m2 hm2 => ?_⟩
      obtain ⟨h2, hF2⟩ := hk0 m2 hm2
      have hW1 := mWr64_pres_frame_n (by fperm hF2 : (cell64 (st + 8#64) v8 ⋆ _) m2) h2
      rcases hW1 with ⟨old1, R1, hm1, hk1⟩; refine ⟨old1, R1, hm1, fun m3 hm3 => ?_⟩
      obtain ⟨h3, hF3⟩ := hk1 m3 hm3
      have hW2 := mWr64_pres_frame_n (by fperm hF3 : (cell64 (st + 16#64) v16 ⋆ _) m3) h3
      rcases hW2 with ⟨old2, R2, hm2', hk2⟩; refine ⟨old2, R2, hm2', fun m4 hm4 => ?_⟩
      obtain ⟨h4, hF4⟩ := hk2 m4 hm4
      have hW3 := mWr64_pres_frame_n (by fperm hF4 : (cell64 (st + 24#64) v24 ⋆ _) m4) h4
      rcases hW3 with ⟨old3, R3, hm3', hk3⟩; refine ⟨old3, R3, hm3', fun m5 hm5 => ?_⟩
      obtain ⟨h5, hF5⟩ := hk3 m5 hm5
      have hW4 := mWr64_pres_frame_n (by fperm hF5 : (cell64 (st + 32#64) v32 ⋆ _) m5) h5
      rcases hW4 with ⟨old4, R4, hm4', hk4⟩; refine ⟨old4, R4, hm4', fun m6 hm6 => ?_⟩
      obtain ⟨h6, hF6⟩ := hk4 m6 hm6
      have hW5 := mWr64_pres_frame_n (by fperm hF6 : (cell64 (st + 40#64) v40 ⋆ _) m6) h6
      rcases hW5 with ⟨old5, R5, hm5', hk5⟩; refine ⟨old5, R5, hm5', fun m7 hm7 => ?_⟩
      obtain ⟨h7, hF7⟩ := hk5 m7 hm7
      have hLc := lkLctxInit_pres_frame_n (by fperm hF7 : (region (st + 48#64) 24 ⋆ _) m7) h7
      rcases hLc with ⟨Qlc, hlc, hQlc⟩; refine ⟨Qlc, hlc, fun () m8 hqlc => ?_⟩
      obtain ⟨h8, hF8⟩ := hQlc () m8 hqlc
      rcases h8 with ⟨Qlps, hlps, hQlps⟩
      obtain ⟨Qlps', ⟨lps, Rlps, hmLps, hqlps'⟩, hQlps'⟩ := lkIndNestedPre1_unwrap_lparams hlps
      have h8b := hQlps (lps, ()) m8 (hQlps' (lps, ()) m8 hqlps')
      refine ⟨fun r m' => r = (lps, ()) ∧ m' = m8,
        lkIndNestedPre1_enter_lparams ⟨lps, Rlps, hmLps, ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨xl, ⟨⟩⟩ ml' ⟨hxl, hml'⟩; cases hxl; subst ml'
      let Pre72 : Mem 64 → Prop :=
        cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆
        cell64 (st + 24#64) opsPtr ⋆ cell64 (st + 32#64) 1#64 ⋆ cell64 (st + 40#64) 0#64 ⋆
        lkLocalCtxMem (st + 48#64) 1#64 0#64 pool
      let VecsRaw : Mem 64 → Prop :=
        region (st + 128#64) 24 ⋆ region (st + 152#64) 24 ⋆ region (st + 176#64) 24 ⋆
        region (st + 200#64) 24 ⋆ region (st + 224#64) 24 ⋆ region (st + 248#64) 24 ⋆
        region (st + 272#64) 24 ⋆ region (st + 296#64) 24 ⋆ BaseF
      have hW72 := mWr64_pres_frame_n (by dsimp only [Pre72, VecsRaw, Tail8] at hF8 ⊢; fperm hF8 :
        (cell64 (st + 72#64) v72 ⋆ (Pre72 ⋆ cell64 (st + 80#64) v80 ⋆
          cell (t := i32) (st + 88#64) v88 ⋆ cell (t := i32) (st + 92#64) v92 ⋆
          cell64 (st + 96#64) v96 ⋆ cell64 (st + 104#64) v104 ⋆
          cell64 (st + 112#64) v112 ⋆ cell64 (st + 120#64) v120 ⋆ VecsRaw)) m8) h8b
      rcases hW72 with ⟨o72, R72, hm72, hk72⟩; refine ⟨o72, R72, hm72, fun m9 hm9 => ?_⟩
      obtain ⟨h9, hF9⟩ := hk72 m9 hm9
      rcases h9 with ⟨Qub, hub, hQub⟩
      have h9b := hQub _ _ (lkIndNestedPre1_unwrap_unbox hub)
      refine ⟨fun r m' => r = (lkUnbox npObj, ()) ∧ m' = m9,
        lkIndNestedPre1_enter_unbox ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨xu, ⟨⟩⟩ mu' ⟨hxu, hmu'⟩; cases hxu; subst mu'
      have hW80 := mWr64_pres_frame_n (by fperm hF9 : (cell64 (st + 80#64) v80 ⋆ _) m9) h9b
      rcases hW80 with ⟨o80, R80, hm80, hk80⟩; refine ⟨o80, R80, hm80, fun m10 hm10 => ?_⟩
      obtain ⟨h10, hF10⟩ := hk80 m10 hm10
      rcases h10 with ⟨Qiu, hiu, hQiu⟩
      obtain ⟨Qiu', hIuSpec, hQiu'⟩ := lkIndNestedPre1_unwrap_isUnsafe hiu
      have hIuPres : lkDeclIsUnsafeInductSpec (declPtr, ()) m10
          (fun r m' => Qiu' r m' ∧ m' = m10) (fun _ _ _ _ => False) := by
        rcases hIuSpec with ⟨hns, hdr, Rh, hmh, hbr⟩
        refine ⟨hns, hdr, Rh, hmh, ?_⟩
        by_cases ht : hdr.tag = 6#8
        · rw [ite_eq_left ht] at hbr ⊢
          rcases hbr with ⟨b, Rb, hmb, hq⟩; exact ⟨b, Rb, hmb, hq, rfl⟩
        · rw [ite_eq_right ht] at hbr ⊢; exact ⟨hbr, rfl⟩
      refine ⟨fun r m' => Qiu' r m' ∧ m' = m10, lkIndNestedPre1_enter_isUnsafe hIuPres, ?_⟩
      rintro ⟨iuRaw, ⟨⟩⟩ miu ⟨hqiu', hmiu⟩; subst miu
      let isU : BitVec 32 := if iuRaw ≠ 0#32 then 1#32 else 0#32
      have h10b := hQiu (iuRaw, ()) m10 (hQiu' (iuRaw, ()) m10 hqiu')
      have hW88 := mWr32_pres_frame_n
        (by fperm hF10 : (cell (t := i32) (st + 88#64) v88 ⋆ _) m10) h10b
      rcases hW88 with ⟨o88, R88, hm88, hk88⟩; refine ⟨o88, R88, hm88, fun m11 hm11 => ?_⟩
      obtain ⟨h11, hF11⟩ := hk88 m11 hm11
      rcases h11 with ⟨uVal, Ru, hmRu, hAfterSaf⟩
      refine ⟨uVal, Ru, hmRu, ?_⟩
      dsimp only [lkNestedStateNewAfterSafety] at hAfterSaf ⊢
      let saf : BitVec 32 := if uVal ≠ 0#32 then 0#32 else 1#32
      have hW92 := mWr32_pres_frame_n
        (by fperm hF11 : (cell (t := i32) (st + 92#64) v92 ⋆ _) m11) hAfterSaf
      rcases hW92 with ⟨o92, R92, hm92, hk92⟩; refine ⟨o92, R92, hm92, fun m12 hm12 => ?_⟩
      obtain ⟨h12, hF12⟩ := hk92 m12 hm12
      have hW96 := mWr64_pres_frame_n (by fperm hF12 : (cell64 (st + 96#64) v96 ⋆ _) m12) h12
      rcases hW96 with ⟨o96, R96, hm96, hk96⟩; refine ⟨o96, R96, hm96, fun m13 hm13 => ?_⟩
      obtain ⟨h13, hF13⟩ := hk96 m13 hm13
      have hW104 := mWr64_pres_frame_n (by fperm hF13 : (cell64 (st + 104#64) v104 ⋆ _) m13) h13
      rcases hW104 with ⟨o104, R104, hm104, hk104⟩; refine ⟨o104, R104, hm104, fun m14 hm14 => ?_⟩
      obtain ⟨h14, hF14⟩ := hk104 m14 hm14
      have hW112 := mWr64_pres_frame_n (by fperm hF14 : (cell64 (st + 112#64) v112 ⋆ _) m14) h14
      rcases hW112 with ⟨o112, R112, hm112, hk112⟩; refine ⟨o112, R112, hm112, fun m15 hm15 => ?_⟩
      obtain ⟨h15, hF15⟩ := hk112 m15 hm15
      have hW120 := mWr64_pres_frame_n (by fperm hF15 : (cell64 (st + 120#64) v120 ⋆ _) m15) h15
      rcases hW120 with ⟨o120, R120, hm120, hk120⟩; refine ⟨o120, R120, hm120, fun m16 hm16 => ?_⟩
      obtain ⟨h16, hF16⟩ := hk120 m16 hm16
      let Hdr128 : Mem 64 → Prop := lkNestedStateHdr128Mem st rt pool envPtr opsPtr 1#64 0#64
        1#64 0#64 lps (lkUnbox npObj) isU saf 1#64 1#64 1#64 0#64
      have hF16H : (region (st + 128#64) 24 ⋆ (region (st + 152#64) 24 ⋆ region (st + 176#64) 24 ⋆
          region (st + 200#64) 24 ⋆ region (st + 224#64) 24 ⋆ region (st + 248#64) 24 ⋆
          region (st + 272#64) 24 ⋆ region (st + 296#64) 24 ⋆ Hdr128 ⋆ BaseF)) m16 := by
        dsimp only [Hdr128, lkNestedStateHdr128Mem, lkNameGenMem, Pre72, VecsRaw] at hF16 ⊢
        have e40 : st + 32#64 + 8#64 = st + 40#64 := by bv_omega
        rw [e40]; fperm hF16
      have hV0 := lkObjVecInit_pres_frame_n hF16H h16
      rcases hV0 with ⟨Qv0, hv0, hQv0⟩; refine ⟨Qv0, hv0, fun () m17 hqv0 => ?_⟩
      obtain ⟨h17, hF17⟩ := hQv0 () m17 hqv0
      have hV1 := lkObjVecInit_pres_frame_n (by fperm hF17 : (region (st + 152#64) 24 ⋆ _) m17) h17
      rcases hV1 with ⟨Qv1, hv1, hQv1⟩; refine ⟨Qv1, hv1, fun () m18 hqv1 => ?_⟩
      obtain ⟨h18, hF18⟩ := hQv1 () m18 hqv1
      have hV2 := lkObjVecInit_pres_frame_n (by fperm hF18 : (region (st + 176#64) 24 ⋆ _) m18) h18
      rcases hV2 with ⟨Qv2, hv2, hQv2⟩; refine ⟨Qv2, hv2, fun () m19 hqv2 => ?_⟩
      obtain ⟨h19, hF19⟩ := hQv2 () m19 hqv2
      have hV3 := lkObjVecInit_pres_frame_n (by fperm hF19 : (region (st + 200#64) 24 ⋆ _) m19) h19
      rcases hV3 with ⟨Qv3, hv3, hQv3⟩; refine ⟨Qv3, hv3, fun () m20 hqv3 => ?_⟩
      obtain ⟨h20, hF20⟩ := hQv3 () m20 hqv3
      have hV4 := lkObjVecInit_pres_frame_n (by fperm hF20 : (region (st + 224#64) 24 ⋆ _) m20) h20
      rcases hV4 with ⟨Qv4, hv4, hQv4⟩; refine ⟨Qv4, hv4, fun () m21 hqv4 => ?_⟩
      obtain ⟨h21, hF21⟩ := hQv4 () m21 hqv4
      have hV5 := lkObjVecInit_pres_frame_n (by fperm hF21 : (region (st + 248#64) 24 ⋆ _) m21) h21
      rcases hV5 with ⟨Qv5, hv5, hQv5⟩; refine ⟨Qv5, hv5, fun () m22 hqv5 => ?_⟩
      obtain ⟨h22, hF22⟩ := hQv5 () m22 hqv5
      have hV6 := lkObjVecInit_pres_frame_n (by fperm hF22 : (region (st + 272#64) 24 ⋆ _) m22) h22
      rcases hV6 with ⟨Qv6, hv6, hQv6⟩; refine ⟨Qv6, hv6, fun () m23 hqv6 => ?_⟩
      obtain ⟨h23, hF23⟩ := hQv6 () m23 hqv6
      have hV7 := lkObjVecInit_pres_frame_n (by fperm hF23 : (region (st + 296#64) 24 ⋆ _) m23) h23
      rcases hV7 with ⟨Qv7, hv7, hQv7⟩; refine ⟨Qv7, hv7, fun () m24 hqv7 => ?_⟩
      obtain ⟨h24, hF24⟩ := hQv7 () m24 hqv7
      have hMem24 : (LkLiveHeapExtCore rt H ⋆
          lkNestedState320Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lps (lkUnbox npObj)
            isU saf 1#64 1#64 1#64 0#64 (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
            (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
            (0#64, 0#64, 0#64) ⋆ sfScratchPad 320#64 st ⋆ OpsEnv) m24 := by
        have hEq24 : (Eq mCore1 ⋆
            (lkNestedState320Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lps (lkUnbox npObj)
              isU saf 1#64 1#64 1#64 0#64 (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
              (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
              (0#64, 0#64, 0#64) ⋆ sfScratchPad 320#64 st ⋆ OpsEnv)) m24 := by
          dsimp only [lkNestedState320Mem, lkNestedStateVecs192Mem, Hdr128, BaseF] at hF24 ⊢
          fperm hF24
        have t := sep_mono (P := Eq mCore1) (P' := LkLiveHeapExtCore rt H)
          (fun _ heq => heq ▸ hCoreM1) hEq24
        fperm t
      have hEqCore1 : (Eq mCore1 ⋆ (region st 320 ⋆ sfScratchPad 320#64 st ⋆ OpsEnv)) m1 := by
        dsimp only [BaseF] at hReg320; fperm hReg320
      have hEqCore24 : (Eq mCore1 ⋆
          (lkNestedState320Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lps (lkUnbox npObj)
            isU saf 1#64 1#64 1#64 0#64 (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
            (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
            (0#64, 0#64, 0#64) ⋆ sfScratchPad 320#64 st ⋆ OpsEnv)) m24 := by
        dsimp only [lkNestedState320Mem, lkNestedStateVecs192Mem, Hdr128, BaseF] at hF24 ⊢
        fperm hF24
      have hLocK : SfHeapExtCoreLocal rt (SfScratchOwned (sfScratchOwn rt) kept) :=
        sfScratchOwned_extLocal
          (fun sz p => sfHeapExtCoreLocal_of_coreLocal (sfScratchOwn_local rt sz p)) kept
      have hLocSt : SfHeapExtCoreLocal rt (sfScratchOwn rt 320#64 st) :=
        sfHeapExtCoreLocal_of_coreLocal (sfScratchOwn_local rt 320#64 st)
      have hOwnK24 : SfScratchOwned (sfScratchOwn rt) kept m24 :=
        hLocK hCoreM1 hEqCore1 hEqCore24 hOwnK1
      have hOwnSt24 : sfScratchOwn rt 320#64 st m24 :=
        hLocSt hCoreM1 hEqCore1 hEqCore24 hOwnSt1
      have hKEx24 : KeepExtra H m24 :=
        hKeepPres H m m24 hKEx ⟨OpsEnv, hCore0⟩ ⟨_, by fperm hMem24⟩
      have hDen24 : den.denEnv m24 envPtr lkenv := by
        rw [hDenEq]
        obtain ⟨mC24, mO24, hu24, hd24, hC24, hO24⟩ := sep_iff.mp
          (by fperm hMem24 : (LkLiveHeapExtCore rt H ⋆
            (OpsEnv ⋆ (lkNestedState320Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lps
              (lkUnbox npObj) isU saf 1#64 1#64 1#64 0#64 (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
              (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
              (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) ⋆ sfScratchPad 320#64 st))) m24)
        obtain ⟨mOp, mStPad, huO, hdO, ⟨eb2, pd2, hOp2⟩, hStPad⟩ := sep_iff.mp hO24
        have hPack : (sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H envPtr lkenv ⋆
            ExtFrameH H ⋆ (F ⋆ (lkNestedState320Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64
              lps (lkUnbox npObj) isU saf 1#64 1#64 1#64 0#64 (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
              (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
              (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) ⋆ sfScratchPad 320#64 st))) m24 := by
          have hAll : ((LkLiveHeapExtCore rt H ⋆
              lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb2 pd2 ⋆
              (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv) ⋆
              (ExtFrameH H ⋆ F ⋆ (lkNestedState320Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64
                lps (lkUnbox npObj) isU saf 1#64 1#64 1#64 0#64 (0#64, 0#64, 0#64)
                (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
                (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) ⋆
                sfScratchPad 320#64 st))) m24 := by
            have t := sep_iff.mpr ⟨mC24, mO24, hu24, hd24, hC24,
              sep_iff.mpr ⟨mOp, mStPad, huO, hdO, hOp2, hStPad⟩⟩; fperm t
          have t2 := sep_mono
            (P' := sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H envPtr lkenv)
            (fun _ hc => ⟨eb2, pd2, hc⟩) hAll
          fperm t2
        exact ⟨H, _, hLe, ⟨hKEx24, hOwnK24⟩, hPack⟩
      exact hPostPfx hDen24
        ⟨hst0, hStFits, fun bp hb => (hNeKept1 bp hb).symm, H, F, hLe, hKEx24, hOwnK24, hOwnSt24,
          hMem24⟩ h24

end

#assert_std3 lkIndNestedPre1_unwrap_destroy
#assert_std3 lkIndNestedPre1_enter_destroy
#assert_std3 lkIndNestedPre1_unwrap_nparams
#assert_std3 lkIndNestedPre1_enter_nparams
#assert_std3 lkIndNestedPre1_unwrap_isScalar
#assert_std3 lkIndNestedPre1_enter_isScalar
#assert_std3 lkIndNestedPre1_unwrap_malloc
#assert_std3 lkIndNestedPre1_enter_malloc
#assert_std3 lkIndNestedPre1_unwrap_lctxInit
#assert_std3 lkIndNestedPre1_enter_lctxInit
#assert_std3 lkIndNestedPre1_unwrap_lparams
#assert_std3 lkIndNestedPre1_enter_lparams
#assert_std3 lkIndNestedPre1_unwrap_unbox
#assert_std3 lkIndNestedPre1_enter_unbox
#assert_std3 lkIndNestedPre1_unwrap_isUnsafe
#assert_std3 lkIndNestedPre1_enter_isUnsafe
#assert_std3 lkIndNestedPre1_unwrap_objvecInit
#assert_std3 lkIndNestedPre1_enter_objvecInit
#assert_std3 sfNestedStateOwned_at_clean320
#assert_std3 SfClean320StateAt
#assert_std3 lkNestedStateNewSpec_walk_clean320

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7New
