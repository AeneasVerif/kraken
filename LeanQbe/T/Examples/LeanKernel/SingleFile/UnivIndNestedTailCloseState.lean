/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseLevel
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
# Wave-E6 Nested Tail Close State: `check_uniform_ind_occs` Error-Nonzero, `stateNew_postPfx`
Prefix Walk, & `SfNestedStateOwnedGen` Populated-`320`-B Teardown
(`SingleFile/UnivIndNestedTailCloseState`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
compiled walkers closing the `check_uniform_ind_occs` error-nonzero contract, walking ALL `6`
pre-`lparams_to_levels` steps of `MR 104`'s `stateNew_postPfx`, and constructing
`sfDecGenSpec`-backed populated-`320`-B `SfNestedStateOwnedGen`:

1. **Unconditional `ok = false → err ≠ 0#32` Across `lkCheckUniformIndOccsSpec`:**
   - `lkCheckUniformIndOccsSpec_err_nz`: walks ALL `6` loops/branches of real compiled
     `lkCheckUniformIndOccsSpec Γc` (for ANY `Γc`, including `lkIndPreK 7 Γext Ψ ro` and
     `lkIndNestedTailCloseEnv`), proving `ok = false → err ≠ 0#32` with ZERO extra hypotheses!
2. **Exact `lkIndNestedPreK 1` Unwrap/Enter Lemmas & `stateNew_postPfx` Prefix Walk:**
   - `lkIndNestedPre1_unwrap/enter_mkNestedFresh`, `lkIndNestedPre1_unwrap/enter_ngenInit`,
     `lkIndNestedPre1_unwrap/enter_dec`, `lkIndNestedPre1_unwrap/enter_mkNested`.
   - `SfPopulatedPreLvls320StateAt` & `lkNestedStateNew_walk_postPfx_to_lvls`: walks ALL of
     `lk_ind_mk_nested_fresh_name` (`pfx = 0` OOM vacuously closed), `lk_ngen_init` (`pfx` RC
     `1 → 2`), `cDec(rt, pfx)` (discharged directly via `lkDecNonFreeSpec` since `rc = 2 → 1`!),
     `lk_ind_mk_nested_name` (`gn = 0` OOM vacuously closed), `mWr64 (st + 104) gn`, and
     `mRd64 (st + 72) lps1` on `lkIndNestedPreK 1 Γext Ψ ro`, reducing `stateNew_postPfx` to
     ONLY `lk_level_lparams_to_levels` + `lkNestedStateNewLoop`!
3. **`SfNestedStateOwnedGen` Populated-`320`-B Teardown (`sfDecGenSpec` Under Live `kept`):**
   - `SfNestedStateOwnedGen`: `lkNestedStateAfterRollbackGen`-backed state ownership invariant.
   - `sfNestedStateOwnedGen_of_populated320_nil` &
     `sfNestedStateOwnedGen_of_populated320_singleton`: prove `lkNestedStateAfterRollbackGen`
     frees populated `320`-B `LkNestedState` (live fresh `"_nested_fresh"` `ngPfx`, live fresh
     `"_nested"` `gn`, `lvls = 1#64` OR singleton `Level.param` list for `Eq.{u}`!, empty
     objvecs & `lctx`, and `320`-B `st`) under live non-heap `kept` blocks, restoring
     `den.denEnv m' envPtr lkenv'`!
   - `lkNestedStateNewLoop_oom_vacuous`: proves EVERY OOM exit (`ok = 0#32 → r = 0#64`) inside
     `lkNestedStateNewLoop` is vacuously closed for ANY `fuel : Nat` and ANY `Γc`!
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseState

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
  (lkNestedStateNewSpec lkNestedStateNewAfterSafety lkNestedStateNewLoop)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7New
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Run
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseLevel
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndNestedTailCloseState leaked arch imports: {arch.toList}"

/-! ## Private Unwrap/Enter Machinery on `lkIndNestedPreK 1` -/

private theorem list_not_mem_s {fs : List Fn} {nm : Sym}
    (h : (fs.any fun f => f.name == nm) = false) : nm ∉ fs.map Fn.name := by
  intro hm; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  have ht : (fs.any fun g => g.name == f.name) = true := List.any_eq_true.mpr ⟨f, hf, by simp⟩
  rw [ht] at h; cases h

private theorem list_mem_s {fs : List Fn} {nm : Sym}
    (h : (fs.any fun f => f.name == nm) = true) : nm ∈ fs.map Fn.name := by
  obtain ⟨f, hf, hfeq⟩ := List.any_eq_true.mp h
  exact List.mem_map.mpr ⟨f, hf, by simpa using hfeq⟩

private theorem nodup_of_sigs_s {m : LeanQbe.T.Module} {tbl : List SpecEntry}
    (hA : m.checkAcyclicTrie = true) (hS : tbl.map SpecEntry.sig = m.fns.map Fn.sig) :
    (tbl.map (·.name)).Nodup :=
  nodup_of_checkAcyclicTrie hA
    (by have h := congrArg (List.map Prod.fst) hS
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem ofTable_extract_s :
    ∀ {tbl : List SpecEntry} {e : SpecEntry},
      (tbl.map (·.name)).Nodup → e ∈ tbl →
      ∀ {xs m Q X}, Env.ofTable tbl e.name e.as e.rs xs m Q X → e.eff xs m Q X
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | a :: rest, e, hnd, hm, xs, m, Q, X, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hr
    · rcases h with ⟨hEq, hC⟩ | ⟨hNe, _⟩
      · exact hC
      · exact absurd ⟨rfl, rfl, rfl⟩ hNe
    · rcases h with ⟨hEq, _⟩ | ⟨_, hRest⟩
      · exact absurd (hEq.1 ▸ List.mem_map_of_mem hr) hnd.1
      · exact ofTable_extract_s hnd.2 hr hRest

private theorem ofTable_enter_s :
    ∀ {tbl : List SpecEntry} {e : SpecEntry},
      (tbl.map (·.name)).Nodup → e ∈ tbl →
      ∀ {xs m Q X}, e.eff xs m Q X → Env.ofTable tbl e.name e.as e.rs xs m Q X
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | a :: rest, e, hnd, hm, xs, m, Q, X, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hr
    · exact Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩
    · exact Or.inr ⟨fun hEq => hnd.1 (hEq.1 ▸ List.mem_map_of_mem hr), ofTable_enter_s hnd.2 hr h⟩

private theorem ofTable_notin_s :
    ∀ {tbl : List SpecEntry} {f : Sym} {as bs : List Ty} {xs m Q X},
      f ∉ tbl.map (·.name) → ¬ Env.ofTable tbl f as bs xs m Q X
  | [], _, _, _, _, _, _, _, _, h => h
  | a :: rest, f, as, bs, xs, m, Q, X, hni, h => by
    rw [List.map_cons, List.mem_cons, not_or] at hni
    rcases h with ⟨hEq, _⟩ | ⟨_, hRest⟩
    · exact hni.1 hEq.1.symm
    · exact ofTable_notin_s hni.2 hRest

private theorem not_mem_of_sigs_s {tbl : List SpecEntry} {fs : List Fn} {nm : Sym}
    (hS : tbl.map SpecEntry.sig = fs.map Fn.sig)
    (hF : (fs.any fun f => f.name == nm) = false) : nm ∉ tbl.map (·.name) := by
  have hN : tbl.map (·.name) = fs.map Fn.name := by
    have h := congrArg (List.map Prod.fst) hS
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  rw [hN]; exact list_not_mem_s hF

private theorem lkIndNestedAllSteps_take_names_s (Ψ : CodeSpecEnv) (k : Nat) :
    ((lkIndNestedAllSteps Ψ).take k).map (·.fn.name) = (lkIndNested_fns.take k).map Fn.name := by
  have hAll : (lkIndNestedAllSteps Ψ).map (·.fn) = lkIndNested_fns := rfl
  change ((lkIndNestedAllSteps Ψ).take k).map (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
  rw [← List.map_map, List.map_take, hAll]

private theorem lkIndSteps_all_names_s (Ψ : CodeSpecEnv) :
    (lkIndSteps Ψ).map (·.fn.name) = (lkIndDecl6_fns ++ lkIndRem37_fns).map Fn.name := by
  have hAll : (lkIndSteps Ψ).map (·.fn) = lkIndDecl6_fns ++ lkIndRem37_fns := rfl
  change (lkIndSteps Ψ).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
  rw [← List.map_map, hAll]

private theorem lkNestedPre1_unwrap_any_s {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {e : SpecEntry} (hne : e.noExit = false)
    (hni1 : ((lkIndNested_fns.take 1).any fun g => g.name == e.name) = false)
    (hniI : ((lkIndDecl6_fns ++ lkIndRem37_fns).any fun g => g.name == e.name) = false)
    (hMemAll : (lkAddDeclIndFullFns.any fun g => g.name == e.name) = true)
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
    ∃ Q' : Post e.rs, e.spec xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  have hBase0 : ∀ {Q1 : Post e.rs},
      lkFullBase0Env Γext e.name e.as e.rs xs m Q1 (fun _ _ _ _ => False) →
      e.spec xs m Q1 (fun _ _ _ _ => False) := by
    intro Q1 hb
    have hEff : ∀ (hE : e.eff xs m Q1 (fun _ _ _ _ => False)),
        e.spec xs m Q1 (fun _ _ _ _ => False) := by
      intro hE; dsimp only [SpecEntry.eff] at hE; rwa [hne] at hE
    rcases hb with h1 | h2 | h3 | h4 | h5 | h6 | ⟨hni, _⟩
    · rcases hC with h0 | hm
      · exact False.elim (ofTable_notin_s (not_mem_of_sigs_s lkCoreFullCertSpecs_sigs h0) h1)
      · exact hEff (ofTable_extract_s
          (nodup_of_sigs_s lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs) hm h1)
    · rcases hF with h0 | hm
      · exact False.elim (ofTable_notin_s (not_mem_of_sigs_s lkStd3CleanFlagsCertSpecs_sigs h0) h2)
      · exact hEff (ofTable_extract_s
          (nodup_of_sigs_s lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
          hm h2)
    · rcases hL with h0 | hm
      · exact False.elim (ofTable_notin_s
          (not_mem_of_sigs_s lkLocalCtxValidateCertSpecs_sigs h0) h3)
      · exact hEff (ofTable_extract_s
          (nodup_of_sigs_s lkLocalCtxValidateCertMod_checkAcyclicTrie
            lkLocalCtxValidateCertSpecs_sigs) hm h3)
    · rcases hQ with h0 | hm
      · exact False.elim (ofTable_notin_s (not_mem_of_sigs_s lkQuotBuildCertSpecs_sigs h0) h4)
      · exact hEff (ofTable_extract_s
          (nodup_of_sigs_s lkQuotBuildCertMod_checkAcyclicTrie lkQuotBuildCertSpecs_sigs) hm h4)
    · rcases hA with h0 | hm
      · exact False.elim (ofTable_notin_s (not_mem_of_sigs_s lkAddDeclChecksCertSpecs_sigs h0) h5)
      · exact hEff (ofTable_extract_s
          (nodup_of_sigs_s lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
          hm h5)
    · rcases hW with h0 | hm
      · exact False.elim (ofTable_notin_s (not_mem_of_sigs_s lkIndWp4CertSpecs_sigs h0) h6)
      · exact hEff (ofTable_extract_s
          (nodup_of_sigs_s lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs) hm h6)
    · exact False.elim (hni (list_mem_s hMemAll))
  have hni1' : e.name ∉ ((lkIndNestedAllSteps (Ψ ro)).take 1).map (·.fn.name) := by
    rw [lkIndNestedAllSteps_take_names_s]; exact list_not_mem_s hni1
  dsimp only [lkIndNestedPreK] at h
  rw [Env.InductiveNestedWp2.envFold_notin _ _ e.name e.as e.rs hni1'] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  rcases hL1 with hb | hI
  · exact ⟨Q1, hBase0 hb, hQ1⟩
  · have hniI' : e.name ∉ (lkIndSteps (Ψ ro)).map (·.fn.name) := by
      rw [lkIndSteps_all_names_s]; exact list_not_mem_s hniI
    dsimp only [lkIndFullEnv] at hI
    rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniI'] at hI
    dsimp only [lkIndBaseEnv] at hI
    split at hI
    · exact hI.elim
    · split at hI
      · rcases hI with ⟨Q2, X2, hw, hQ2, hX2⟩
        have hX2f : X2 = fun _ _ _ _ => False := by
          funext s a r m'; exact propext ⟨hX2 s a r m', False.elim⟩
        subst hX2f
        rcases hW with h0 | hm
        · exact False.elim (ofTable_notin_s (not_mem_of_sigs_s lkIndWp4CertSpecs_sigs h0) hw)
        · have hEff := ofTable_extract_s
            (nodup_of_sigs_s lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs) hm hw
          dsimp only [SpecEntry.eff] at hEff; rw [hne] at hEff
          exact ⟨Q2, hEff, fun r m' h2 => hQ1 r m' (hQ2 r m' h2)⟩
      · rcases hI with ⟨Q2, hb, hQ2⟩
        exact ⟨Q2, hBase0 hb, fun r m' h2 => hQ1 r m' (hQ2 r m' h2)⟩

private theorem lkNestedPre1_enter_base0_s {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {nm : Sym} {as bs : List Ty}
    (hni1 : ((lkIndNested_fns.take 1).any fun g => g.name == nm) = false)
    (hniN : (lkIndNested_fns.any fun g => g.name == nm) = false)
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : lkFullBase0Env Γext nm as bs xs m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 1 Γext Ψ ro nm as bs xs m Q X := by
  have hni1' : nm ∉ ((lkIndNestedAllSteps (Ψ ro)).take 1).map (·.fn.name) := by
    rw [lkIndNestedAllSteps_take_names_s]; exact list_not_mem_s hni1
  dsimp only [lkIndNestedPreK]
  rw [Env.InductiveNestedWp2.envFold_notin _ _ nm as bs hni1']
  exact ⟨Q, ⟨list_not_mem_s hniN, Or.inl h⟩, fun _ _ hx => hx⟩

private theorem mem_indWp4_mkNestedFresh_s :
    ⟨"lk_ind_mk_nested_fresh_name", ty1, ty1, lkIndMkAsciiNameSpec lkNestedFreshBytes, false⟩ ∈
      lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 6) rfl))

private theorem mem_indWp4_mkNested_s :
    ⟨"lk_ind_mk_nested_name", ty1, ty1, lkIndMkAsciiNameSpec lkNestedBytes, false⟩ ∈
      lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 4) rfl))

private theorem mem_lctxVal_ngenInit_s :
    ⟨"lk_ngen_init", ty2, [], lkNgenInitSpec, false⟩ ∈ lkLocalCtxValidateCertSpecs := by
  dsimp only [lkLocalCtxValidateCertSpecs, lkLocalCtxCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 0) rfl))

private theorem mem_coreCert_dec_s :
    ⟨"lk_dec", ty2, [i32], lkDecCoreSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 11) rfl))))

private theorem mem_coreFull_of_coreCert_s {e : SpecEntry} (h : e ∈ lkCoreCertSpecs) :
    e ∈ lkCoreFullCertSpecs := by
  dsimp only [lkCoreFullCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

private theorem mem_lctxVal_of_coreCert_s {e : SpecEntry} (h : e ∈ lkCoreCertSpecs) :
    e ∈ lkLocalCtxValidateCertSpecs := by
  dsimp only [lkLocalCtxValidateCertSpecs, lkLocalCtxCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ h)

private theorem mem_quotBuild_of_coreCert_s {e : SpecEntry} (h : e ∈ lkCoreCertSpecs) :
    e ∈ lkQuotBuildCertSpecs := by
  dsimp only [lkQuotBuildCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ h)

private theorem mem_envCert_dec_s :
    ⟨"lk_dec", ty2, [i32], lkDecCoreSpec, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 11) rfl)))))

private theorem mem_std3_of_envCert_s {e : SpecEntry} (h : e ∈ lkEnvCertSpecs) :
    e ∈ lkStd3CleanFlagsCertSpecs := by
  dsimp only [lkStd3CleanFlagsCertSpecs]; exact List.mem_append_left _ h

private theorem mem_addChk_of_envCert_s {e : SpecEntry} (h : e ∈ lkEnvCertSpecs) :
    e ∈ lkAddDeclChecksCertSpecs := by
  dsimp only [lkAddDeclChecksCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ h)

private theorem mem_indWp4_of_coreCert_s {e : SpecEntry} (h : e ∈ lkCoreCertSpecs) :
    e ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

/-! ## Private Monotonicity Helpers for `lkCheckUniformIndOccsSpec_err_nz` -/

private theorem mFuel_mono_s {P1 P2 : Nat → Mem 64 → Prop} {m : Mem 64}
    (h : mFuel P1 m) (imp : ∀ n m', P1 n m' → P2 n m') :
    mFuel P2 m :=
  let ⟨n, hn⟩ := h; ⟨n, imp n m hn⟩

private theorem lkUnifBVarLoop_mono_s {Γc : Env} {ctx offset : BitVec 64}
    {K1 K2 : Bool → Mem 64 → Prop} (imp : ∀ b m', K1 b m' → K2 b m') :
    ∀ {n : Nat} {cur k : BitVec 64} {m : Mem 64},
      lkUnifBVarLoop Γc ctx offset K1 n cur k m →
      lkUnifBVarLoop Γc ctx offset K2 n cur k m
  | n, cur, k, m, h => by
    unfold lkUnifBVarLoop at h ⊢
    by_cases hk0 : k = 0#64
    · rw [ite_eq_left hk0] at h ⊢; exact imp _ _ h
    rw [ite_eq_right hk0] at h ⊢
    cases n with
    | zero => exact h
    | succ n' =>
      rcases h with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨arg, ⟨⟩⟩ m1 h1 => ?_⟩
      rcases hQ1 (arg, ()) m1 h1 with ⟨Q2, hc2, hQ2⟩
      refine ⟨Q2, hc2, fun ⟨atg, ⟨⟩⟩ m2 h2 => ?_⟩
      have h2' := hQ2 (atg, ()) m2 h2; dsimp only at h2' ⊢
      by_cases ha0 : atg ≠ 0#32
      · rw [ite_eq_left ha0] at h2' ⊢
        rcases h2' with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => imp _ _ (hk m' hm')⟩
      rw [ite_eq_right ha0] at h2' ⊢
      rcases h2' with ⟨Q3, hc3, hQ3⟩; refine ⟨Q3, hc3, fun ⟨bidx, ⟨⟩⟩ m3 h3 => ?_⟩
      rcases hQ3 (bidx, ()) m3 h3 with ⟨Q4, hc4, hQ4⟩
      refine ⟨Q4, hc4, fun ⟨bsc, ⟨⟩⟩ m4 h4 => ?_⟩
      have h4' := hQ4 (bsc, ()) m4 h4; dsimp only at h4' ⊢
      by_cases hb0 : bsc = 0#32
      · rw [ite_eq_left hb0] at h4' ⊢
        rcases h4' with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => imp _ _ (hk m' hm')⟩
      rw [ite_eq_right hb0] at h4' ⊢
      rcases h4' with ⟨Q5, hc5, hQ5⟩; refine ⟨Q5, hc5, fun ⟨bu, ⟨⟩⟩ m5 h5 => ?_⟩
      have h5' := hQ5 (bu, ()) m5 h5; dsimp only at h5' ⊢
      by_cases hbw : bu ≠ offset - k
      · rw [ite_eq_left hbw] at h5' ⊢
        rcases h5' with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => imp _ _ (hk m' hm')⟩
      rw [ite_eq_right hbw] at h5' ⊢
      rcases h5' with ⟨Q6, hc6, hQ6⟩
      exact ⟨Q6, hc6, fun ⟨fnCur, ⟨⟩⟩ m6 h6 => lkUnifBVarLoop_mono_s imp (hQ6 (fnCur, ()) m6 h6)⟩

private theorem lkUnifCallback_mono_s {Γc : Env} {rt ctx t offset : BitVec 64}
    {K1 K2 : Bool → Mem 64 → Prop} (imp : ∀ b m', K1 b m' → K2 b m') {m : Mem 64}
    (h : lkUnifCallback Γc rt ctx t offset K1 m) :
    lkUnifCallback Γc rt ctx t offset K2 m := by
  rcases h with ⟨err0, R0, hm0, h0⟩; refine ⟨err0, R0, hm0, ?_⟩
  by_cases he0 : err0 ≠ 0#32
  · rw [ite_eq_left he0] at h0 ⊢; exact imp _ _ h0
  rw [ite_eq_right he0] at h0 ⊢
  rcases h0 with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨fn, ⟨⟩⟩ m1 h1 => ?_⟩
  rcases hQ1 (fn, ()) m1 h1 with ⟨Q2, hc2, hQ2⟩; refine ⟨Q2, hc2, fun ⟨ftg, ⟨⟩⟩ m2 h2 => ?_⟩
  have h2' := hQ2 (ftg, ()) m2 h2; dsimp only at h2' ⊢
  by_cases hf4 : ftg ≠ 4#32
  · rw [ite_eq_left hf4] at h2' ⊢; exact imp _ _ h2'
  rw [ite_eq_right hf4] at h2' ⊢
  rcases h2' with ⟨pool, Rp, hmp, names, Rn, hmn, Q3, hc3, hQ3⟩
  refine ⟨pool, Rp, hmp, names, Rn, hmn, Q3, hc3, fun ⟨fnNm, ⟨⟩⟩ m3 h3 => ?_⟩
  rcases hQ3 (fnNm, ()) m3 h3 with ⟨Q4, hc4, hQ4⟩
  refine ⟨Q4, hc4, fun ⟨inV, ⟨⟩⟩ m4 h4 => ?_⟩
  have h4' := hQ4 (inV, ()) m4 h4; dsimp only at h4' ⊢
  by_cases hin0 : inV = 0#32
  · rw [ite_eq_left hin0] at h4' ⊢; exact imp _ _ h4'
  rw [ite_eq_right hin0] at h4' ⊢
  rcases h4' with ⟨Q5, hc5, hQ5⟩; refine ⟨Q5, hc5, fun ⟨nargs, ⟨⟩⟩ m5 h5 => ?_⟩
  rcases hQ5 (nargs, ()) m5 h5 with ⟨np1, Rnp1, hmnp1, hnp1⟩
  refine ⟨np1, Rnp1, hmnp1, ?_⟩
  by_cases hlt1 : np1.ult nargs = true
  · rw [ite_eq_left hlt1] at hnp1 ⊢; exact imp _ _ hnp1
  rw [ite_eq_right hlt1] at hnp1 ⊢
  rcases hnp1 with ⟨np2, Rnp2, hmnp2, hnp2⟩; refine ⟨np2, Rnp2, hmnp2, ?_⟩
  by_cases hne2 : nargs ≠ np2
  · rw [ite_eq_left hne2] at hnp2 ⊢
    rcases hnp2 with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => imp _ _ (hk m' hm')⟩
  rw [ite_eq_right hne2] at hnp2 ⊢
  rcases hnp2 with ⟨np3, Rnp3, hmnp3, hnp3⟩; refine ⟨np3, Rnp3, hmnp3, ?_⟩
  by_cases hlt3 : offset.ult np3 = true
  · rw [ite_eq_left hlt3] at hnp3 ⊢
    rcases hnp3 with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => imp _ _ (hk m' hm')⟩
  rw [ite_eq_right hlt3] at hnp3 ⊢
  rcases hnp3 with ⟨pool2, Rp2, hmp2, Q6, hc6, hQ6⟩
  refine ⟨pool2, Rp2, hmp2, Q6, hc6, fun ⟨fnLvls, ⟨⟩⟩ m6 h6 => ?_⟩
  rcases hQ6 (fnLvls, ()) m6 h6 with ⟨cLvls, Rcl, hmcl, Q7, hc7, hQ7⟩
  refine ⟨cLvls, Rcl, hmcl, Q7, hc7, fun ⟨leq, ⟨⟩⟩ m7 h7 => ?_⟩
  have h7' := hQ7 (leq, ()) m7 h7; dsimp only at h7' ⊢
  by_cases hl2 : leq = 2#32
  · rw [ite_eq_left hl2] at h7' ⊢
    rcases h7' with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => imp _ _ (hk m' hm')⟩
  rw [ite_eq_right hl2] at h7' ⊢
  by_cases hl0 : leq = 0#32
  · rw [ite_eq_left hl0] at h7' ⊢
    rcases h7' with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => imp _ _ (hk m' hm')⟩
  rw [ite_eq_right hl0] at h7' ⊢
  rcases h7' with ⟨k0, Rk0, hmk0, nb, hnb⟩
  exact ⟨k0, Rk0, hmk0, nb, lkUnifBVarLoop_mono_s imp hnb⟩

private theorem lkUnifForEachExit_mono_s {Γc : Env} {rt ps stk : BitVec 64} {oom : BitVec 32}
    {K1 K2 : BitVec 32 → Mem 64 → Prop} (imp : ∀ fe m', K1 fe m' → K2 fe m') {m : Mem 64}
    (h : lkUnifForEachExit Γc rt ps stk oom K1 m) :
    lkUnifForEachExit Γc rt ps stk oom K2 m := by
  rcases h with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun () m1 h1 => ?_⟩
  rcases hQ1 () m1 h1 with ⟨Q2, hc2, hQ2⟩; refine ⟨Q2, hc2, fun () m2 h2 => ?_⟩
  rcases hQ2 () m2 h2 with ⟨Q3, hc3, hQ3⟩
  exact ⟨Q3, hc3, fun () m3 h3 => imp _ _ (hQ3 () m3 h3)⟩

private theorem lkDfsGrowAndPush_mono_s {Γc : Env} {rt cur off : BitVec 64} {tag : BitVec 32}
    {cap stk top1 : BitVec 64} {E1 E2 : BitVec 64 → Mem 64 → Prop}
    {N1 N2 : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (impE : ∀ s m', E1 s m' → E2 s m') (impN : ∀ c s t m', N1 c s t m' → N2 c s t m')
    {m : Mem 64} (h : lkDfsGrowAndPush Γc rt cur off tag cap stk top1 E1 N1 m) :
    lkDfsGrowAndPush Γc rt cur off tag cap stk top1 E2 N2 m := by
  dsimp only [lkDfsGrowAndPush] at h ⊢
  have hPush : ∀ {s t : BitVec 64} {K1 K2 : BitVec 64 → Mem 64 → Prop} {mx : Mem 64},
      (∀ t' m', K1 t' m' → K2 t' m') →
      lkDfsPushChildren Γc cur off tag s t K1 mx →
      lkDfsPushChildren Γc cur off tag s t K2 mx := by
    intro s t K1 K2 mx impK hp; dsimp only [lkDfsPushChildren] at hp ⊢
    by_cases h10 : tag = 10#32
    · rw [ite_eq_left h10] at hp ⊢
      rcases hp with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨a, ⟨⟩⟩ m1 h1 => ?_⟩
      rcases hQ1 (a, ()) m1 h1 with ⟨o1, R1, hm1, hk1⟩; refine ⟨o1, R1, hm1, fun m2 hm2 => ?_⟩
      rcases hk1 m2 hm2 with ⟨o2, R2, hm2', hk2⟩
      exact ⟨o2, R2, hm2', fun m3 hm3 => impK _ _ (hk2 m3 hm3)⟩
    rw [ite_eq_right h10] at hp ⊢
    by_cases h11 : tag = 11#32
    · rw [ite_eq_left h11] at hp ⊢
      rcases hp with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨a, ⟨⟩⟩ m1 h1 => ?_⟩
      rcases hQ1 (a, ()) m1 h1 with ⟨o1, R1, hm1, hk1⟩; refine ⟨o1, R1, hm1, fun m2 hm2 => ?_⟩
      rcases hk1 m2 hm2 with ⟨o2, R2, hm2', hk2⟩
      exact ⟨o2, R2, hm2', fun m3 hm3 => impK _ _ (hk2 m3 hm3)⟩
    rw [ite_eq_right h11] at hp ⊢
    by_cases h5 : tag = 5#32
    · rw [ite_eq_left h5] at hp ⊢
      rcases hp with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨a, ⟨⟩⟩ m1 h1 => ?_⟩
      rcases hQ1 (a, ()) m1 h1 with ⟨o1, R1, hm1, hk1⟩; refine ⟨o1, R1, hm1, fun m2 hm2 => ?_⟩
      rcases hk1 m2 hm2 with ⟨o2, R2, hm2', hk2⟩; refine ⟨o2, R2, hm2', fun m3 hm3 => ?_⟩
      rcases hk2 m3 hm3 with ⟨Q2, hc2, hQ2⟩; refine ⟨Q2, hc2, fun ⟨b, ⟨⟩⟩ m4 h4 => ?_⟩
      rcases hQ2 (b, ()) m4 h4 with ⟨o3, R3, hm3', hk3⟩; refine ⟨o3, R3, hm3', fun m5 hm5 => ?_⟩
      rcases hk3 m5 hm5 with ⟨o4, R4, hm4', hk4⟩
      exact ⟨o4, R4, hm4', fun m6 hm6 => impK _ _ (hk4 m6 hm6)⟩
    rw [ite_eq_right h5] at hp ⊢
    by_cases h67 : tag = 6#32 ∨ tag = 7#32
    · rw [ite_eq_left h67] at hp ⊢
      rcases hp with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨a, ⟨⟩⟩ m1 h1 => ?_⟩
      rcases hQ1 (a, ()) m1 h1 with ⟨o1, R1, hm1, hk1⟩; refine ⟨o1, R1, hm1, fun m2 hm2 => ?_⟩
      rcases hk1 m2 hm2 with ⟨o2, R2, hm2', hk2⟩; refine ⟨o2, R2, hm2', fun m3 hm3 => ?_⟩
      rcases hk2 m3 hm3 with ⟨Q2, hc2, hQ2⟩; refine ⟨Q2, hc2, fun ⟨b, ⟨⟩⟩ m4 h4 => ?_⟩
      rcases hQ2 (b, ()) m4 h4 with ⟨o3, R3, hm3', hk3⟩; refine ⟨o3, R3, hm3', fun m5 hm5 => ?_⟩
      rcases hk3 m5 hm5 with ⟨o4, R4, hm4', hk4⟩
      exact ⟨o4, R4, hm4', fun m6 hm6 => impK _ _ (hk4 m6 hm6)⟩
    rw [ite_eq_right h67] at hp ⊢
    by_cases h8 : tag = 8#32
    · rw [ite_eq_left h8] at hp ⊢
      rcases hp with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨a, ⟨⟩⟩ m1 h1 => ?_⟩
      rcases hQ1 (a, ()) m1 h1 with ⟨o1, R1, hm1, hk1⟩; refine ⟨o1, R1, hm1, fun m2 hm2 => ?_⟩
      rcases hk1 m2 hm2 with ⟨o2, R2, hm2', hk2⟩; refine ⟨o2, R2, hm2', fun m3 hm3 => ?_⟩
      rcases hk2 m3 hm3 with ⟨Q2, hc2, hQ2⟩; refine ⟨Q2, hc2, fun ⟨b, ⟨⟩⟩ m4 h4 => ?_⟩
      rcases hQ2 (b, ()) m4 h4 with ⟨o3, R3, hm3', hk3⟩; refine ⟨o3, R3, hm3', fun m5 hm5 => ?_⟩
      rcases hk3 m5 hm5 with ⟨o4, R4, hm4', hk4⟩; refine ⟨o4, R4, hm4', fun m6 hm6 => ?_⟩
      rcases hk4 m6 hm6 with ⟨Q3, hc3, hQ3⟩; refine ⟨Q3, hc3, fun ⟨d, ⟨⟩⟩ m7 h7 => ?_⟩
      rcases hQ3 (d, ()) m7 h7 with ⟨o5, R5, hm5', hk5⟩; refine ⟨o5, R5, hm5', fun m8 hm8 => ?_⟩
      rcases hk5 m8 hm8 with ⟨o6, R6, hm6', hk6⟩
      exact ⟨o6, R6, hm6', fun m9 hm9 => impK _ _ (hk6 m9 hm9)⟩
    rw [ite_eq_right h8] at hp ⊢; exact impK _ _ hp
  by_cases hlf : tag.ule 4#32 = true ∨ tag = 9#32
  · rw [ite_eq_left hlf] at h ⊢; exact impN _ _ _ _ h
  rw [ite_eq_right hlf] at h ⊢
  by_cases hg : cap.ult (top1 + 3#64) = true
  · rw [ite_eq_left hg] at h ⊢
    by_cases hov : ((cap <<< (1 : Nat)) + 3#64).ule cap = true ∨
        (0x01000000#64 : BitVec 64).ult ((cap <<< (1 : Nat)) + 3#64) = true
    · rw [ite_eq_left hov] at h ⊢; exact impE _ _ h
    rw [ite_eq_right hov] at h ⊢
    rcases h with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨np, ⟨⟩⟩ m1 h1 => ?_⟩
    have h1' := hQ1 (np, ()) m1 h1; dsimp only at h1' ⊢
    by_cases hnp0 : np = 0#64
    · rw [ite_eq_left hnp0] at h1' ⊢; exact impE _ _ h1'
    rw [ite_eq_right hnp0] at h1' ⊢; exact hPush (fun t' m' => impN _ np t' m') h1'
  · rw [ite_eq_right hg] at h ⊢; exact hPush (fun t' m' => impN cap stk t' m') h

private theorem lkUnifForEachLoop_mono_s {Γc : Env} {rt ctx ps : BitVec 64}
    {K1 K2 : BitVec 32 → Mem 64 → Prop} (imp : ∀ fe m', K1 fe m' → K2 fe m') :
    ∀ {fuel : Nat} {cap stk top : BitVec 64} {m : Mem 64},
      lkUnifForEachLoop Γc rt ctx ps K1 fuel cap stk top m →
      lkUnifForEachLoop Γc rt ctx ps K2 fuel cap stk top m
  | fuel, cap, stk, top, m, h => by
    unfold lkUnifForEachLoop at h ⊢
    by_cases ht0 : top = 0#64
    · rw [ite_eq_left ht0] at h ⊢; exact lkUnifForEachExit_mono_s imp h
    rw [ite_eq_right ht0] at h ⊢
    cases fuel with
    | zero => exact h
    | succ fuel' =>
      have hAC : ∀ {cur off : BitVec 64} {tag : BitVec 32} {mx : Mem 64},
          lkUnifForEachAfterCache Γc rt ctx ps cur off tag cap stk (top - 1#64) K1
            (lkUnifForEachLoop Γc rt ctx ps K1 fuel') mx →
          lkUnifForEachAfterCache Γc rt ctx ps cur off tag cap stk (top - 1#64) K2
            (lkUnifForEachLoop Γc rt ctx ps K2 fuel') mx := by
        intro cur off tag mx hac
        refine lkUnifCallback_mono_s (fun desc my hy => ?_) hac
        cases desc
        · simp only [↓reduceIte] at hy ⊢; exact lkUnifForEachLoop_mono_s imp hy
        · simp only [Bool.true_eq_false, ↓reduceIte] at hy ⊢
          exact lkDfsGrowAndPush_mono_s (fun _ _ he => lkUnifForEachExit_mono_s imp he)
            (fun _ _ _ _ hn => lkUnifForEachLoop_mono_s imp hn) hy
      rcases h with ⟨cur, R1, hm1, off, R2, hm2, Q1, hc1, hQ1⟩
      refine ⟨cur, R1, hm1, off, R2, hm2, Q1, hc1, fun ⟨tag, ⟨⟩⟩ m1 h1 => ?_⟩
      have h1' := hQ1 (tag, ()) m1 h1; dsimp only at h1' ⊢
      by_cases hlf : tag = 4#32 ∨ tag = 0#32 ∨ tag = 3#32
      · rw [ite_eq_left hlf] at h1' ⊢
        exact lkUnifCallback_mono_s (fun _ _ hy => lkUnifForEachLoop_mono_s imp hy) h1'
      rw [ite_eq_right hlf] at h1' ⊢
      rcases h1' with ⟨Q2, hc2, hQ2⟩; refine ⟨Q2, hc2, fun ⟨unsh, ⟨⟩⟩ m2 h2 => ?_⟩
      have h2' := hQ2 (unsh, ()) m2 h2; dsimp only at h2' ⊢
      by_cases hu0 : unsh = 0#32
      · rw [ite_eq_left hu0] at h2' ⊢
        rcases h2' with ⟨Q3, hc3, hQ3⟩; refine ⟨Q3, hc3, fun ⟨ins, ⟨⟩⟩ m3 h3 => ?_⟩
        have h3' := hQ3 (ins, ()) m3 h3; dsimp only at h3' ⊢
        by_cases hi2 : ins = 2#32
        · rw [ite_eq_left hi2] at h3' ⊢; exact lkUnifForEachExit_mono_s imp h3'
        rw [ite_eq_right hi2] at h3' ⊢
        by_cases hi0 : ins = 0#32
        · rw [ite_eq_left hi0] at h3' ⊢; exact lkUnifForEachLoop_mono_s imp h3'
        rw [ite_eq_right hi0] at h3' ⊢; exact hAC h3'
      rw [ite_eq_right hu0] at h2' ⊢; exact hAC h2'

private theorem lkUnifForEachSpec_mono_s {Γc : Env} {rt ctx ct : BitVec 64}
    {K1 K2 : BitVec 32 → Mem 64 → Prop} (imp : ∀ fe m', K1 fe m' → K2 fe m') {m : Mem 64}
    (h : lkUnifForEachSpec Γc rt ctx ct K1 m) :
    lkUnifForEachSpec Γc rt ctx ct K2 m := by
  rcases h with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨ps, ⟨⟩⟩ m1 h1 => ?_⟩
  have h1' := hQ1 (ps, ()) m1 h1; dsimp only at h1' ⊢
  by_cases hps0 : ps = 0#64
  · rw [ite_eq_left hps0] at h1' ⊢; exact imp _ _ h1'
  rw [ite_eq_right hps0] at h1' ⊢
  rcases h1' with ⟨Q2, hc2, hQ2⟩; refine ⟨Q2, hc2, fun () m2 h2 => ?_⟩
  rcases hQ2 () m2 h2 with ⟨Q3, hc3, hQ3⟩; refine ⟨Q3, hc3, fun ⟨stk0, ⟨⟩⟩ m3 h3 => ?_⟩
  have h3' := hQ3 (stk0, ()) m3 h3; dsimp only at h3' ⊢
  by_cases hs0 : stk0 = 0#64
  · rw [ite_eq_left hs0] at h3' ⊢
    rcases h3' with ⟨Q4, hc4, hQ4⟩; refine ⟨Q4, hc4, fun () m4 h4 => ?_⟩
    rcases hQ4 () m4 h4 with ⟨Q5, hc5, hQ5⟩
    exact ⟨Q5, hc5, fun () m5 h5 => imp _ _ (hQ5 () m5 h5)⟩
  rw [ite_eq_right hs0] at h3' ⊢
  rcases h3' with ⟨o1, R1, hm1, hk1⟩; refine ⟨o1, R1, hm1, fun m4 hm4 => ?_⟩
  rcases hk1 m4 hm4 with ⟨o2, R2, hm2, hk2⟩
  exact ⟨o2, R2, hm2, fun m5 hm5 =>
    mFuel_mono_s (hk2 m5 hm5) fun _ _ hL => lkUnifForEachLoop_mono_s imp hL⟩

private theorem lkUnifCtorLoop_mono_s {Γc : Env} {rt ctx : BitVec 64}
    {K1 K2 : Mem 64 → Prop} (imp : ∀ m', K1 m' → K2 m') :
    ∀ {n : Nat} {cs : BitVec 64} {m : Mem 64},
      lkUnifCtorLoop Γc rt ctx K1 n cs m → lkUnifCtorLoop Γc rt ctx K2 n cs m
  | 0, cs, m, h => by
    rcases h with ⟨hs, hk⟩ | ⟨h1, h2, err, R, hm, hne, hk⟩
    · exact Or.inl ⟨hs, imp _ hk⟩
    · exact Or.inr ⟨h1, h2, err, R, hm, hne, imp _ hk⟩
  | n + 1, cs, m, ⟨h1, h2, err, R, hm, he0, Q1, hc1, hQ1⟩ => by
    refine ⟨h1, h2, err, R, hm, he0, Q1, hc1, fun ⟨cd, ⟨⟩⟩ m1 h1' => ?_⟩
    rcases hQ1 (cd, ()) m1 h1' with ⟨Q2, hc2, hQ2⟩
    refine ⟨Q2, hc2, fun ⟨ct, ⟨⟩⟩ m2 h2' => ?_⟩
    refine lkUnifForEachSpec_mono_s (fun fe m3 h3 => ?_) (hQ2 (ct, ()) m2 h2')
    have hTail : ∀ {mx : Mem 64},
        Env.InductiveWp5.cCall1 Γc "lk_list_tail" ty1 i64 (cs, ())
          (fun nxt => lkUnifCtorLoop Γc rt ctx K1 n nxt) mx →
        Env.InductiveWp5.cCall1 Γc "lk_list_tail" ty1 i64 (cs, ())
          (fun nxt => lkUnifCtorLoop Γc rt ctx K2 n nxt) mx :=
      fun ⟨Qt, hct, hQt⟩ => ⟨Qt, hct, fun ⟨nxt, ⟨⟩⟩ my hy =>
        lkUnifCtorLoop_mono_s imp (hQt (nxt, ()) my hy)⟩
    dsimp only at h3 ⊢
    by_cases hfe : fe = 2#32
    · rw [ite_eq_left hfe] at h3 ⊢
      rcases h3 with ⟨e2, Re, hme, he2⟩; refine ⟨e2, Re, hme, ?_⟩
      by_cases he20 : e2 = 0#32
      · rw [ite_eq_left he20] at he2 ⊢
        rcases he2 with ⟨old, Ro, hmo, hko⟩; exact ⟨old, Ro, hmo, fun m' hm' => hTail (hko m' hm')⟩
      · rw [ite_eq_right he20] at he2 ⊢; exact hTail he2
    · rw [ite_eq_right hfe] at h3 ⊢; exact hTail h3

private theorem lkUnifTypesLoop_mono_s {Γc : Env} {rt ctx : BitVec 64}
    {K1 K2 : Mem 64 → Prop} (imp : ∀ m', K1 m' → K2 m') :
    ∀ {n : Nat} {ts : BitVec 64} {m : Mem 64},
      lkUnifTypesLoop Γc rt ctx K1 n ts m → lkUnifTypesLoop Γc rt ctx K2 n ts m
  | 0, ts, m, h => by
    rcases h with ⟨hs, hk⟩ | ⟨h1, h2, err, R, hm, hne, hk⟩
    · exact Or.inl ⟨hs, imp _ hk⟩
    · exact Or.inr ⟨h1, h2, err, R, hm, hne, imp _ hk⟩
  | n + 1, ts, m, ⟨h1, h2, err, R, hm, he0, Q1, hc1, hQ1⟩ => by
    refine ⟨h1, h2, err, R, hm, he0, Q1, hc1, fun ⟨it, ⟨⟩⟩ m1 h1' => ?_⟩
    rcases hQ1 (it, ()) m1 h1' with ⟨Q2, hc2, hQ2⟩
    refine ⟨Q2, hc2, fun ⟨cs0, ⟨⟩⟩ m2 h2' => ?_⟩
    exact mFuel_mono_s (hQ2 (cs0, ()) m2 h2') fun _ _ hC =>
      lkUnifCtorLoop_mono_s (fun m3 ⟨Qt, hct, hQt⟩ =>
        ⟨Qt, hct, fun ⟨nxt, ⟨⟩⟩ m4 h4 => lkUnifTypesLoop_mono_s imp (hQt (nxt, ()) m4 h4)⟩) hC

private theorem lkUnifCollectNamesLoop_mono_s {Γc : Env} {rt lvls indNames : BitVec 64}
    {Q1 Q2 : Post tyExpV} {K1 K2 : Mem 64 → Prop}
    (impQ : ∀ r m', Q1 r m' → Q2 r m') (impK : ∀ m', K1 m' → K2 m') :
    ∀ {n : Nat} {ts : BitVec 64} {m : Mem 64},
      lkUnifCollectNamesLoop Γc rt lvls indNames Q1 K1 n ts m →
      lkUnifCollectNamesLoop Γc rt lvls indNames Q2 K2 n ts m
  | 0, ts, m, ⟨hs, hk⟩ => ⟨hs, impK _ hk⟩
  | n + 1, ts, m, ⟨h1, h2, Q0, hc0, hQ0⟩ => by
    refine ⟨h1, h2, Q0, hc0, fun ⟨it, ⟨⟩⟩ m1 h1' => ?_⟩
    rcases hQ0 (it, ()) m1 h1' with ⟨Qa, hca, hQa⟩; refine ⟨Qa, hca, fun ⟨nm, ⟨⟩⟩ m2 h2' => ?_⟩
    rcases hQa (nm, ()) m2 h2' with ⟨Qb, hcb, hQb⟩; refine ⟨Qb, hcb, fun ⟨okP, ⟨⟩⟩ m3 h3' => ?_⟩
    have h3 := hQb (okP, ()) m3 h3'; dsimp only at h3 ⊢
    by_cases hok0 : okP = 0#32
    · rw [ite_eq_left hok0] at h3 ⊢
      rcases h3 with ⟨Qc, hcc, hQc⟩; refine ⟨Qc, hcc, fun () m4 h4 => ?_⟩
      rcases hQc () m4 h4 with ⟨Qd, hcd, hQd⟩
      exact ⟨Qd, hcd, fun r m5 h5 => impQ _ _ (hQd r m5 h5)⟩
    · rw [ite_eq_right hok0] at h3 ⊢
      rcases h3 with ⟨Qt, hct, hQt⟩
      exact ⟨Qt, hct, fun ⟨nxt, ⟨⟩⟩ m4 h4 =>
        lkUnifCollectNamesLoop_mono_s impQ impK (hQt (nxt, ()) m4 h4)⟩

public section

/-! ## 1. Unconditional `ok = false → err ≠ 0#32` Across `lkCheckUniformIndOccsSpec` -/

/-- **Unconditional Error-Nonzero Theorem for `lean__check_uniform_ind_occs`
(`lkCheckUniformIndOccsSpec_err_nz`)**: across EVERY exit of real compiled
`lkCheckUniformIndOccsSpec Γc` (for ANY `Γc`, including `lkIndPreK 7 Γext Ψ ro` and
`lkIndNestedTailCloseEnv`), `ok = false → err ≠ 0#32` holds with ZERO extra hypotheses! -/
theorem lkCheckUniformIndOccsSpec_err_nz {Γc : Env} {rt pool decl : BitVec 64}
    {m : Mem 64} {Q : Post tyExpV}
    (hSpec : lkCheckUniformIndOccsSpec Γc (rt, pool, decl, ()) m Q (fun _ _ _ _ => False)) :
    lkCheckUniformIndOccsSpec Γc (rt, pool, decl, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  let Q' : Post tyExpV := fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32)
  dsimp only [lkCheckUniformIndOccsSpec] at hSpec ⊢
  rcases hSpec with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨k, ⟨⟩⟩ m0 h0 => ?_⟩
  have h0' := hQ1 (k, ()) m0 h0; dsimp only at h0' ⊢
  by_cases hk6 : k ≠ 6#32
  · rw [ite_eq_left hk6] at h0' ⊢; exact ⟨h0', fun _ => by decide⟩
  rw [ite_eq_right hk6] at h0' ⊢
  rcases h0' with ⟨Q2, hc2, hQ2⟩; refine ⟨Q2, hc2, fun ⟨npObj, ⟨⟩⟩ m1 h1 => ?_⟩
  rcases hQ2 (npObj, ()) m1 h1 with ⟨Q3, hc3, hQ3⟩; refine ⟨Q3, hc3, fun ⟨sc, ⟨⟩⟩ m2 h2 => ?_⟩
  have h2' := hQ3 (sc, ()) m2 h2; dsimp only at h2' ⊢
  by_cases hsc0 : sc = 0#32
  · rw [ite_eq_left hsc0] at h2' ⊢; exact ⟨h2', fun _ => by decide⟩
  rw [ite_eq_right hsc0] at h2' ⊢
  rcases h2' with ⟨Q4, hc4, hQ4⟩; refine ⟨Q4, hc4, fun ⟨nparams, ⟨⟩⟩ m3 h3 => ?_⟩
  rcases hQ4 (nparams, ()) m3 h3 with ⟨Q5, hc5, hQ5⟩; refine ⟨Q5, hc5, fun ⟨lps, ⟨⟩⟩ m4 h4 => ?_⟩
  rcases hQ5 (lps, ()) m4 h4 with ⟨Q6, hc6, hQ6⟩; refine ⟨Q6, hc6, fun ⟨lvls, ⟨⟩⟩ m5 h5 => ?_⟩
  have h5' := hQ6 (lvls, ()) m5 h5; dsimp only at h5' ⊢
  by_cases hlv0 : lvls = 0#64
  · rw [ite_eq_left hlv0] at h5' ⊢; exact ⟨h5', fun _ => by decide⟩
  rw [ite_eq_right hlv0] at h5' ⊢
  rcases h5' with ⟨Q7, hc7, hQ7⟩; refine ⟨Q7, hc7, fun ⟨indNames, ⟨⟩⟩ m6 h6 => ?_⟩
  have h6' := hQ7 (indNames, ()) m6 h6; dsimp only at h6' ⊢
  by_cases hin0 : indNames = 0#64
  · rw [ite_eq_left hin0] at h6' ⊢
    rcases h6' with ⟨Qd, hcd, hQd⟩
    exact ⟨Qd, hcd, fun r m7 h7 => ⟨hQd r m7 h7, fun _ => by decide⟩⟩
  rw [ite_eq_right hin0] at h6' ⊢
  rcases h6' with ⟨Q8, hc8, hQ8⟩; refine ⟨Q8, hc8, fun ⟨ts0, ⟨⟩⟩ m7 h7 => ?_⟩
  refine mFuel_mono_s (hQ8 (ts0, ()) m7 h7) fun _ _ hCol => ?_
  refine lkUnifCollectNamesLoop_mono_s (Q1 := Q') (Q2 := Q')
    (K1 := lkUnifAfterNames Γc rt pool decl nparams lvls indNames Q) (fun _ _ h => h) ?_ ?_
  · intro mA hA
    dsimp only [lkUnifAfterNames] at hA ⊢
    rcases hA with ⟨Qm, hcm, hQm⟩; refine ⟨Qm, hcm, fun ⟨ctx, ⟨⟩⟩ m8 h8 => ?_⟩
    have h8' := hQm (ctx, ()) m8 h8; dsimp only at h8' ⊢
    by_cases hctx0 : ctx = 0#64
    · rw [ite_eq_left hctx0] at h8' ⊢
      rcases h8' with ⟨Qa, hca, hQa⟩; refine ⟨Qa, hca, fun () m9 h9 => ?_⟩
      rcases hQa () m9 h9 with ⟨Qb, hcb, hQb⟩
      exact ⟨Qb, hcb, fun r m10 h10 => ⟨hQb r m10 h10, fun _ => by decide⟩⟩
    rw [ite_eq_right hctx0] at h8' ⊢
    rcases h8' with ⟨o1, R1, hm1, hk1⟩; refine ⟨o1, R1, hm1, fun m9 hm9 => ?_⟩
    rcases hk1 m9 hm9 with ⟨o2, R2, hm2, hk2⟩; refine ⟨o2, R2, hm2, fun m10 hm10 => ?_⟩
    rcases hk2 m10 hm10 with ⟨o3, R3, hm3, hk3⟩; refine ⟨o3, R3, hm3, fun m11 hm11 => ?_⟩
    rcases hk3 m11 hm11 with ⟨o4, R4, hm4, hk4⟩; refine ⟨o4, R4, hm4, fun m12 hm12 => ?_⟩
    rcases hk4 m12 hm12 with ⟨o5, R5, hm5, hk5⟩; refine ⟨o5, R5, hm5, fun m13 hm13 => ?_⟩
    rcases hk5 m13 hm13 with ⟨o6, R6, hm6, hk6⟩; refine ⟨o6, R6, hm6, fun m14 hm14 => ?_⟩
    rcases hk6 m14 hm14 with ⟨Qt, hct, hQt⟩; refine ⟨Qt, hct, fun ⟨ts1, ⟨⟩⟩ m15 h15 => ?_⟩
    refine mFuel_mono_s (hQt (ts1, ()) m15 h15) fun _ _ hT => ?_
    refine lkUnifTypesLoop_mono_s (fun m16 ⟨err, Re, hme, hfe⟩ => ?_) hT
    refine ⟨err, Re, hme, ?_⟩
    rcases hfe with ⟨Qf, hcf, hQf⟩; refine ⟨Qf, hcf, fun () m17 h17 => ?_⟩
    rcases hQf () m17 h17 with ⟨Qd1, hcd1, hQd1⟩; refine ⟨Qd1, hcd1, fun () m18 h18 => ?_⟩
    rcases hQd1 () m18 h18 with ⟨Qd2, hcd2, hQd2⟩
    refine ⟨Qd2, hcd2, fun r m19 h19 => ?_⟩
    have hfin := hQd2 r m19 h19
    by_cases herr0 : err ≠ 0#32
    · rw [ite_eq_left herr0] at hfin ⊢; exact ⟨hfin, fun _ => herr0⟩
    · rw [ite_eq_right herr0] at hfin ⊢; exact ⟨hfin, fun hf => absurd hf (by decide)⟩
  · -- Lift `Q` to `Q'` inside `lkUnifCollectNamesLoop`'s OOM exit (which returns `(false, 1#32)`)
    have hColLift : ∀ {n : Nat} {ts : BitVec 64} {mx : Mem 64} {K : Mem 64 → Prop},
        lkUnifCollectNamesLoop Γc rt lvls indNames Q K n ts mx →
        lkUnifCollectNamesLoop Γc rt lvls indNames Q' K n ts mx := by
      intro n; induction n with
      | zero => intro ts mx K h; exact h
      | succ n' ih =>
        intro ts mx K ⟨h1, h2, Q0, hc0, hQ0⟩
        refine ⟨h1, h2, Q0, hc0, fun ⟨it, ⟨⟩⟩ m1 h1' => ?_⟩
        rcases hQ0 (it, ()) m1 h1' with ⟨Qa, hca, hQa⟩
        refine ⟨Qa, hca, fun ⟨nm, ⟨⟩⟩ m2 h2' => ?_⟩
        rcases hQa (nm, ()) m2 h2' with ⟨Qb, hcb, hQb⟩
        refine ⟨Qb, hcb, fun ⟨okP, ⟨⟩⟩ m3 h3' => ?_⟩
        have h3 := hQb (okP, ()) m3 h3'; dsimp only at h3 ⊢
        by_cases hok0 : okP = 0#32
        · rw [ite_eq_left hok0] at h3 ⊢
          rcases h3 with ⟨Qc, hcc, hQc⟩; refine ⟨Qc, hcc, fun () m4 h4 => ?_⟩
          rcases hQc () m4 h4 with ⟨Qd, hcd, hQd⟩
          exact ⟨Qd, hcd, fun r m5 h5 => ⟨hQd r m5 h5, fun _ => by decide⟩⟩
        · rw [ite_eq_right hok0] at h3 ⊢
          rcases h3 with ⟨Qt, hct, hQt⟩
          exact ⟨Qt, hct, fun ⟨nxt, ⟨⟩⟩ m4 h4 => ih (hQt (nxt, ()) m4 h4)⟩
    exact hColLift hCol

/-! ## 2. Exact `lkIndNestedPreK 1` Unwrap/Enter Lemmas for `stateNew_postPfx` -/

/-- Unwrap `"lk_ind_mk_nested_fresh_name"` in `lkIndNestedPreK 1 Γext Ψ ro` to
`lkIndMkAsciiNameSpec lkNestedFreshBytes`. -/
theorem lkIndNestedPre1_unwrap_mkNestedFresh {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndNestedPreK 1 Γext Ψ ro "lk_ind_mk_nested_fresh_name" ty1 ty1 (rt, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1,
      lkIndMkAsciiNameSpec lkNestedFreshBytes (rt, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkNestedPre1_unwrap_any_s
    (e := ⟨"lk_ind_mk_nested_fresh_name", ty1, ty1, lkIndMkAsciiNameSpec lkNestedFreshBytes, false⟩)
    rfl (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl))
    (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl)) (Or.inr mem_indWp4_mkNestedFresh_s) h

/-- Enter `"lk_ind_mk_nested_fresh_name"` in `lkIndNestedPreK 1 Γext Ψ ro`. -/
theorem lkIndNestedPre1_enter_mkNestedFresh {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkIndMkAsciiNameSpec lkNestedFreshBytes (rt, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 1 Γext Ψ ro "lk_ind_mk_nested_fresh_name" ty1 ty1 (rt, ()) m Q X :=
  lkNestedPre1_enter_base0_s (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ofTable_enter_s
      (nodup_of_sigs_s lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs)
      mem_indWp4_mkNestedFresh_s h)))))))

/-- Unwrap `"lk_ind_mk_nested_name"` in `lkIndNestedPreK 1 Γext Ψ ro` to
`lkIndMkAsciiNameSpec lkNestedBytes`. -/
theorem lkIndNestedPre1_unwrap_mkNested {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndNestedPreK 1 Γext Ψ ro "lk_ind_mk_nested_name" ty1 ty1 (rt, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1,
      lkIndMkAsciiNameSpec lkNestedBytes (rt, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkNestedPre1_unwrap_any_s
    (e := ⟨"lk_ind_mk_nested_name", ty1, ty1, lkIndMkAsciiNameSpec lkNestedBytes, false⟩)
    rfl (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl))
    (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl)) (Or.inr mem_indWp4_mkNested_s) h

/-- Enter `"lk_ind_mk_nested_name"` in `lkIndNestedPreK 1 Γext Ψ ro`. -/
theorem lkIndNestedPre1_enter_mkNested {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkIndMkAsciiNameSpec lkNestedBytes (rt, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 1 Γext Ψ ro "lk_ind_mk_nested_name" ty1 ty1 (rt, ()) m Q X :=
  lkNestedPre1_enter_base0_s (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ofTable_enter_s
      (nodup_of_sigs_s lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs)
      mem_indWp4_mkNested_s h)))))))

/-- Unwrap `"lk_ngen_init"` in `lkIndNestedPreK 1 Γext Ψ ro` to `lkNgenInitSpec`. -/
theorem lkIndNestedPre1_unwrap_ngenInit {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {ng pfx : BitVec 64} {m : Mem 64} {Q : Post []}
    (h : lkIndNestedPreK 1 Γext Ψ ro "lk_ngen_init" ty2 [] (ng, pfx, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [], lkNgenInitSpec (ng, pfx, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkNestedPre1_unwrap_any_s
    (e := ⟨"lk_ngen_init", ty2, [], lkNgenInitSpec, false⟩)
    rfl (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl)) (Or.inr mem_lctxVal_ngenInit_s)
    (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl)) (Or.inl (by t_kernel_rfl)) h

/-- Enter `"lk_ngen_init"` in `lkIndNestedPreK 1 Γext Ψ ro` from `lkNgenInitSpec`. -/
theorem lkIndNestedPre1_enter_ngenInit {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {ng pfx : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : lkNgenInitSpec (ng, pfx, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 1 Γext Ψ ro "lk_ngen_init" ty2 [] (ng, pfx, ()) m Q X :=
  lkNestedPre1_enter_base0_s (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inr (Or.inr (Or.inl (ofTable_enter_s
      (nodup_of_sigs_s lkLocalCtxValidateCertMod_checkAcyclicTrie lkLocalCtxValidateCertSpecs_sigs)
      mem_lctxVal_ngenInit_s h))))

/-- Unwrap `"lk_dec"` in `lkIndNestedPreK 1 Γext Ψ ro` to `lkDecCoreSpec`. -/
theorem lkIndNestedPre1_unwrap_dec {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt o : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkIndNestedPreK 1 Γext Ψ ro "lk_dec" ty2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32], lkDecCoreSpec (rt, o, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkNestedPre1_unwrap_any_s
    (e := ⟨"lk_dec", ty2, [i32], lkDecCoreSpec, false⟩)
    rfl (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inr (mem_coreFull_of_coreCert_s mem_coreCert_dec_s))
    (Or.inr (mem_std3_of_envCert_s mem_envCert_dec_s))
    (Or.inr (mem_lctxVal_of_coreCert_s mem_coreCert_dec_s))
    (Or.inr (mem_quotBuild_of_coreCert_s mem_coreCert_dec_s))
    (Or.inr (mem_addChk_of_envCert_s mem_envCert_dec_s))
    (Or.inr (mem_indWp4_of_coreCert_s mem_coreCert_dec_s)) h

/-- Enter `"lk_dec"` in `lkIndNestedPreK 1 Γext Ψ ro` from `lkDecCoreSpec`. -/
theorem lkIndNestedPre1_enter_dec {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt o : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkDecCoreSpec (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 1 Γext Ψ ro "lk_dec" ty2 [i32] (rt, o, ()) m Q X :=
  lkNestedPre1_enter_base0_s (by t_kernel_rfl) (by t_kernel_rfl)
    (Or.inl (ofTable_enter_s
      (nodup_of_sigs_s lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs)
      (mem_coreFull_of_coreCert_s mem_coreCert_dec_s) h))

/-! ## 3. `SfNestedStateOwnedGen` (`sfDecGenSpec`-Backed Populated-`320`-B State Ownership) -/

/-- `sfDecGenSpec`-backed state-ownership invariant (exact counterpart of `MR 99`'s
`SfNestedStateOwned`, using `lkNestedStateAfterRollbackGen` so populated `320`-B `LkNestedState`s
with live fresh `ngPfx`, `gn`, and `lvls` drain cleanly under live non-heap `kept` blocks!). -/
@[expose] def SfNestedStateOwnedGen (den : Env.InductiveCicBridge.LkHeapDen)
    (rt envPtr st : BitVec 64) (m : Mem 64) : Prop :=
  st ≠ 0#64 ∧
  (∃ R0, (cell64 st rt ⋆ R0) m) ∧
  ∀ (lkenv' : LkEnv),
    den.denEnv m envPtr lkenv' →
    ∀ Q : Post [],
      lkNestedStateAfterRollbackGen rt st Q m →
      lkNestedStateAfterRollbackGen rt st (fun () m' => Q () m' ∧ den.denEnv m' envPtr lkenv') m

/-- Fresh `Name.str` (`lkMkCtorHdr 1 2 8`, fields `[1#64, s]`) + fresh string `s` layout predicate
for `ngPfx` (`"_nested_fresh"`) and `gn` (`"_nested"`) inside a populated `LkNestedState`. -/
@[expose] def SfFreshAsciiNameMem (pfx s hashVal : BitVec 64) (bs : List UInt8)
    (capS capP : Nat) : Mem 64 → Prop :=
  LeanObjHdr.bytesRep.atPtr pfx (lkMkCtorHdr 1 2 8) ⋆
  cell64 (pfx + 8#64) 1#64 ⋆ cell64 (pfx + 16#64) s ⋆ cell64 (pfx + 24#64) hashVal ⋆
  region (pfx + 32#64) (capP - 32) ⋆
  LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
  cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
  cell64 (s + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
  cell64 (s + 24#64) (BitVec.ofNat 64 bs.length) ⋆
  bytes (s + 32#64) (bs ++ [0]) ⋆
  region (s + BitVec.ofNat 64 (32 + (bs.length + 1))) (capS - (32 + (bs.length + 1)))

/-- **Populated-`320`-B Compiled Teardown (`lkNestedStateDestroyGen_populated320_nil_ok`, covering
`False`, `Nat`, `String`, `UInt64`, `ByteArray`)**:
proves real compiled `lkNestedStateDestroyGenSpec (st, 0#32, ())` destroys all `8` empty objvecs,
drains live fresh `gn` (`"_nested"`) via `sfDecGen_fresh_nameStr_fast16`, skips scalar
`lvls = 1#64`, destroys empty `lctx`, drains live fresh `ngPfx` (`"_nested_fresh"`) via
`sfDecGen_fresh_nameStr_fast16`, merges all `320` bytes of `st`, and frees `st` via
`c0_mheap_free`, restoring `den.denEnv m' envPtr lkenv'` under arbitrary live non-heap `kept`
blocks! -/
theorem lkNestedStateDestroyGen_populated320_nil_ok
    {rt pool envPtr opsPtr st ngPfx ngS ngH gn gnS gnH lps np pad112 ntSz ngIdx lcNum : BitVec 64}
    {isU saf : BitVec 32} {bsNg bsGn : List UInt8}
    {capNgS capNgP capGnS capGnP stCap dsCapBytes : Nat}
    {den : Env.InductiveCicBridge.LkHeapDen}
    {addrs : LkTcCallbackAddrs} {H0 H : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrameH : LkHeapMap → Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {KeepExtra : LkHeapMap → Mem 64 → Prop}
    {regs : List RegionEntry} {live0 : AllocMap} {rm : LkRtMeta}
    {hAddrs : List (BitVec 64)} {ds : List (BitVec 64)}
    {F : Mem 64 → Prop} {lkenv : LkEnv} {m : Mem 64} {Q : Post []} {X : XPost}
    (hstNe : st ≠ 0#64)
    (hNoWrap : st + 128#64 ≠ 0#64 ∧ st + 152#64 ≠ 0#64 ∧ st + 176#64 ≠ 0#64 ∧
      st + 200#64 ≠ 0#64 ∧ st + 224#64 ≠ 0#64 ∧ st + 248#64 ≠ 0#64 ∧
      st + 272#64 ≠ 0#64 ∧ st + 296#64 ≠ 0#64)
    (hNgP : ngPfx ≠ 0#64 ∧ isTaggedScalar ngPfx = false ∧ 32 ≤ capNgP ∧ capNgP ≤ 2 ^ 64)
    (hNgS : ngS ≠ 0#64 ∧ isTaggedScalar ngS = false ∧
      32 + (bsNg.length + 1) ≤ capNgS ∧ capNgS ≤ 2 ^ 64)
    (hGnP : gn ≠ 0#64 ∧ isTaggedScalar gn = false ∧ 32 ≤ capGnP ∧ capGnP ≤ 2 ^ 64)
    (hGnS : gnS ≠ 0#64 ∧ isTaggedScalar gnS = false ∧
      32 + (bsGn.length + 1) ≤ capGnS ∧ capGnS ≤ 2 ^ 64)
    (hDenEq : den.denEnv = sfOpsDenEnvFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
      ExtFrameH (fun H mx => KeepExtra H mx ∧ SfScratchOwned (sfScratchOwn rt) kept mx))
    (hKeepPres : ∀ H m1 m2, KeepExtra H m1 →
      (∃ R1, (LkLiveHeapExtCore rt H ⋆ R1) m1) → (∃ R2, (LkLiveHeapExtCore rt H ⋆ R2) m2) →
      KeepExtra H m2)
    (hKeptPres : ∀ regs' m', SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live0 ⋆
        (lkRtMetaMem rt { rm with liveObjs := rm.liveObjs - 4 } ⋆
         lkDelStackMem { rm with liveObjs := rm.liveObjs - 4 } []
           ((ds.set 0 gnS).set 0 ngS) dsCapBytes ⋆ lkHeapObjsMem H hAddrs ⋆
         (fun mx => ∃ eb pd,
           (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
             (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv ⋆ ExtFrameH H ⋆ F) mx))) m' →
      SfScratchOwned (sfScratchOwn rt) kept m')
    (hLe : LkHeapLeOn (HeapReach H0 Roots) H0 H)
    (hKEx : KeepExtra H m)
    (hNd : hAddrs.Nodup) (hDom : ∀ p, (∃ o, H p = some o) ↔ p ∈ hAddrs)
    (hWf : ∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live0 p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live0 mpD = some lcap))
    (hdl0 : rm.delLen = 0) (hdc16 : rm.delCap = 16) (hdsLen : ds.length = 16)
    (hdsNe : rm.delStack ≠ 0#64) (hdsCap : 16 * 8 ≤ dsCapBytes) (hdsFit : dsCapBytes ≤ 2 ^ 64)
    (hdsLive : live0 rm.delStack = some dsCapBytes)
    (hlo : 4 ≤ rm.liveObjs) (hloLt : rm.liveObjs < 2 ^ 64)
    (hstCap : 320 ≤ stCap) (hstFit : stCap ≤ 2 ^ 64)
    (hlSt : live0 st = none) (hlNgS : (live0.insert st stCap) ngS = none)
    (hlNgP : ((live0.insert st stCap).insert ngS capNgS) ngPfx = none)
    (hlGnS : (((live0.insert st stCap).insert ngS capNgS).insert ngPfx capNgP) gnS = none)
    (hlGnP : ((((live0.insert st stCap).insert ngS capNgS).insert ngPfx capNgP).insert gnS
      capGnS) gn = none)
    (hm : (MultiHeapInv rt regs
            (((((live0.insert st stCap).insert ngS capNgS).insert ngPfx capNgP).insert gnS
              capGnS).insert gn capGnP) ⋆
          lkRtMetaMem rt rm ⋆
          lkDelStackMem rm [] ds dsCapBytes ⋆
          lkHeapObjsMem H hAddrs ⋆
          SfFreshAsciiNameMem ngPfx ngS ngH bsNg capNgS capNgP ⋆
          SfFreshAsciiNameMem gn gnS gnH bsGn capGnS capGnP ⋆
          lkNestedState320Mem st rt pool envPtr opsPtr ngPfx ngIdx 1#64 lcNum lps np isU saf
            1#64 gn pad112 ntSz (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
            (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
            (0#64, 0#64, 0#64) ⋆
          region (st + 320#64) (stCap - 320) ⋆
          (fun mx => ∃ eb pd,
            (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
              (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv ⋆ ExtFrameH H ⋆ F) mx)) m)
    (hPost : ∀ m', den.denEnv m' envPtr lkenv → Q () m') :
    lkNestedStateDestroyGenSpec (st, 0#32, ()) m Q X := by
  dsimp only [lkNestedStateDestroyGenSpec]
  rw [ite_eq_right hstNe]
  refine ⟨rt, _, by dsimp only [lkNestedState320Mem, lkNestedStateHdr128Mem] at hm; fperm hm, ?_⟩
  rw [ite_eq_left rfl]
  -- 1. Destroy all 8 empty objvecs (`data = 0#64`)
  obtain ⟨hv128, hv152, hv176, hv200, hv224, hv248, hv272, hv296⟩ := hNoWrap
  have hOv0 : ∀ {v : BitVec 64} {R : Mem 64 → Prop} {mx : Mem 64} {K : Post []},
      v ≠ 0#64 → (lkIndObjVecMem v 0#64 0#64 0#64 ⋆ R) mx →
      (∀ m1, (lkIndObjVecMem v 0#64 0#64 0#64 ⋆ R) m1 → K () m1) →
      lkCps lkIndObjVecDestroyGenSpec (rt, v, ()) K mx := by
    intro v R mx K hv hm0 hk
    dsimp only [lkCps, lkIndObjVecDestroyGenSpec]; rw [ite_eq_right hv]
    exact ⟨0#64, 0#64, 0#64, by rw [ite_eq_left rfl]; exact ⟨R, hm0, hk⟩⟩
  dsimp only [lkNestedStateAfterRollbackGen]
  have hmU : (lkIndObjVecMem (st + 296#64) 0#64 0#64 0#64 ⋆
      (lkIndObjVecMem (st + 272#64) 0#64 0#64 0#64 ⋆
       lkIndObjVecMem (st + 248#64) 0#64 0#64 0#64 ⋆
       lkIndObjVecMem (st + 224#64) 0#64 0#64 0#64 ⋆
       lkIndObjVecMem (st + 200#64) 0#64 0#64 0#64 ⋆
       lkIndObjVecMem (st + 176#64) 0#64 0#64 0#64 ⋆
       lkIndObjVecMem (st + 152#64) 0#64 0#64 0#64 ⋆
       lkIndObjVecMem (st + 128#64) 0#64 0#64 0#64 ⋆
       lkNestedStateHdr128Mem st rt pool envPtr opsPtr ngPfx ngIdx 1#64 lcNum lps np isU saf
         1#64 gn pad112 ntSz ⋆
       MultiHeapInv rt regs
         (((((live0.insert st stCap).insert ngS capNgS).insert ngPfx capNgP).insert gnS
           capGnS).insert gn capGnP) ⋆
       lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] ds dsCapBytes ⋆ lkHeapObjsMem H hAddrs ⋆
       SfFreshAsciiNameMem ngPfx ngS ngH bsNg capNgS capNgP ⋆
       SfFreshAsciiNameMem gn gnS gnH bsGn capGnS capGnP ⋆
       region (st + 320#64) (stCap - 320) ⋆
       (fun mx => ∃ eb pd,
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
           (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv ⋆ ExtFrameH H ⋆ F) mx))) m := by
    dsimp only [lkNestedState320Mem, lkNestedStateVecs192Mem] at hm; fperm hm
  refine hOv0 hv296 hmU fun m1 hm1 => ?_
  refine hOv0 hv272 (R := _) (by framecalc using hm1) fun m2 hm2 => ?_
  refine hOv0 hv248 (R := _) (by framecalc using hm2) fun m3 hm3 => ?_
  refine hOv0 hv224 (R := _) (by framecalc using hm3) fun m4 hm4 => ?_
  refine hOv0 hv200 (R := _) (by framecalc using hm4) fun m5 hm5 => ?_
  refine hOv0 hv176 (R := _) (by framecalc using hm5) fun m6 hm6 => ?_
  refine hOv0 hv152 (R := _) (by framecalc using hm6) fun m7 hm7 => ?_
  refine hOv0 hv128 (R := _) (by framecalc using hm7) fun m8 hm8 => ?_
  -- 2. Drain fresh `gn` (`"_nested"`) via `sfDecGen_fresh_nameStr_fast16`!
  refine ⟨gn, _, by dsimp only [lkNestedStateHdr128Mem] at hm8; fperm hm8, ?_⟩
  have hDsUnf : lkDelStackMem rm [] ds dsCapBytes =
      (array64 rm.delStack ds ⋆ region (rm.delStack + BitVec.ofNat 64 (16 * 8))
        (dsCapBytes - 16 * 8)) := by
    funext mx; dsimp only [lkDelStackMem]; rw [hdc16]; simp
  rw [hDsUnf] at hm8
  dsimp only [lkCps]
  refine sfDecGen_fresh_nameStr_fast16 hGnP.1 hGnP.2.1 hGnS.1 hGnS.2.1 hlGnS hlGnP
    hGnS.2.2.1 hGnS.2.2.2 hGnP.2.2.1 hGnP.2.2.2 hdl0 hdc16 hdsLen (by omega) hloLt
    (by dsimp only [SfFreshAsciiNameMem] at hm8; fperm hm8) fun regs1 m9 hg1 hm9 => ?_
  -- 3. `lvls = 1#64` (scalar no-op via `sfDecGen_scalar`)
  refine ⟨1#64, _, by dsimp only [lkNestedStateHdr128Mem] at hm9; fperm hm9, ?_⟩
  refine sfDecGen_scalar (Or.inr (by decide)) ?_
  -- 4. `lk_lctx_destroy` (`head = 1#64` scalar no-op)
  refine ⟨1#64, lcNum, pool, _, by dsimp only [lkNestedStateHdr128Mem] at hm9; fperm hm9,
    fun m10 hm10 => ?_⟩
  refine sfDecGen_scalar (Or.inr (by decide)) ?_
  -- 5. `lk_ngen_destroy` (`sfNgenDestroyGenSpec`) → drains fresh `ngPfx` (`"_nested_fresh"`)!
  refine ⟨ngPfx, ngIdx, _,
    by dsimp only [sfNameGenMem, lkNameGenMem, lkNestedStateHdr128Mem] at hm10 ⊢; fperm hm10,
    fun m11 hm11 => ?_⟩
  let rm1 : LkRtMeta := { rm with liveObjs := rm.liveObjs - 2 }
  refine sfDecGen_fresh_nameStr_fast16 (rm := rm1) (ds := ds.set 0 gnS)
    hNgP.1 hNgP.2.1 hNgS.1 hNgS.2.1 hlNgS hlNgP
    hNgS.2.2.1 hNgS.2.2.2 hNgP.2.2.1 hNgP.2.2.2 (by dsimp [rm1]; exact hdl0)
    (by dsimp [rm1]; exact hdc16) (by simp [hdsLen]) (by dsimp [rm1]; omega)
    (by dsimp [rm1]; omega)
    (by dsimp only [SfFreshAsciiNameMem, rm1] at hm11 ⊢; fperm hm11) fun regs2 m12 hg2 hm12 => ?_
  -- 6. Merge all 320 bytes of `st` + padding and free `st` via `c0MheapFreeSpec`!
  let rm2 : LkRtMeta := { rm with liveObjs := rm.liveObjs - 4 }
  have hrm2Eq : { rm1 with liveObjs := rm1.liveObjs - 2 } = rm2 := by
    cases rm; dsimp [rm1, rm2]; rfl
  rw [hrm2Eq] at hm12
  have hSt320 : (lkNestedState320Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lps np isU saf
      1#64 gn pad112 ntSz (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
      (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
      (0#64, 0#64, 0#64) ⋆
      (MultiHeapInv rt regs2 (live0.insert st stCap) ⋆ lkRtMetaMem rt rm2 ⋆
       array64 rm.delStack ((ds.set 0 gnS).set 0 ngS) ⋆
       region (rm.delStack + BitVec.ofNat 64 (16 * 8)) (dsCapBytes - 16 * 8) ⋆
       lkHeapObjsMem H hAddrs ⋆ region (st + 320#64) (stCap - 320) ⋆
       (fun mx => ∃ eb pd,
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
           (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv ⋆ ExtFrameH H ⋆ F) mx))) m12 := by
    dsimp only [lkNestedState320Mem, lkNestedStateVecs192Mem, lkNestedStateHdr128Mem,
      lkNameGenMem, sfNameGenMem] at hm12 ⊢
    fperm hm12
  have hReg320 := sep_mono (fun _ h => sfNestedState320_to_region h) hSt320
  have hRegSt : (region st stCap ⋆
      (MultiHeapInv rt regs2 (live0.insert st stCap) ⋆ lkRtMetaMem rt rm2 ⋆
       array64 rm.delStack ((ds.set 0 gnS).set 0 ngS) ⋆
       region (rm.delStack + BitVec.ofNat 64 (16 * 8)) (dsCapBytes - 16 * 8) ⋆
       lkHeapObjsMem H hAddrs ⋆
       (fun mx => ∃ eb pd,
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
           (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv ⋆ ExtFrameH H ⋆ F) mx))) m12 := by
    have hM := sep_mono (P := region st 320 ⋆ region (st + 320#64) (stCap - 320))
      (P' := region st stCap)
      (fun _ h => reg_merge_i7 (n1 := 320) (n2 := stCap - 320) (n := stCap) (by omega) hstFit h)
      (by fperm hReg320)
    fperm hM
  dsimp only [c0MheapFreeSpec]
  refine ⟨regs2, live0.insert st stCap,
    lkRtMetaMem rt rm2 ⋆ array64 rm.delStack ((ds.set 0 gnS).set 0 ngS) ⋆
    region (rm.delStack + BitVec.ofNat 64 (16 * 8)) (dsCapBytes - 16 * 8) ⋆
    lkHeapObjsMem H hAddrs ⋆
    (fun mx => ∃ eb pd,
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
        (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv ⋆ ExtFrameH H ⋆ F) mx), ?_⟩
  rw [ite_eq_right hstNe]
  refine ⟨stCap, by simp [AllocMap.insert], by fperm hRegSt, fun regs3 m13 hg3 hm13 => ?_⟩
  have hEraseSt : AllocMap.erase (live0.insert st stCap) st = live0 := by
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases hqs : q = st
    · subst hqs; simp [hlSt]
    · simp [hqs]
  rw [hEraseSt] at hm13
  have hDsRefold : (array64 rm.delStack ((ds.set 0 gnS).set 0 ngS) ⋆
      region (rm.delStack + BitVec.ofNat 64 (16 * 8)) (dsCapBytes - 16 * 8)) =
      lkDelStackMem rm2 [] ((ds.set 0 gnS).set 0 ngS) dsCapBytes := by
    funext mx; dsimp only [lkDelStackMem, rm2]; rw [hdc16]; simp
  have hm13' : (MultiHeapInv rt regs3 live0 ⋆
      (lkRtMetaMem rt rm2 ⋆ lkDelStackMem rm2 [] ((ds.set 0 gnS).set 0 ngS) dsCapBytes ⋆
       lkHeapObjsMem H hAddrs ⋆
       (fun mx => ∃ eb pd,
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
           (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv ⋆ ExtFrameH H ⋆ F) mx))) m13 := by
    have h := sep_mono (P := array64 rm.delStack ((ds.set 0 gnS).set 0 ngS) ⋆
        region (rm.delStack + BitVec.ofNat 64 (16 * 8)) (dsCapBytes - 16 * 8))
      (P' := lkDelStackMem rm2 [] ((ds.set 0 gnS).set 0 ngS) dsCapBytes)
      (fun _ hx => hDsRefold ▸ hx) (by fperm hm13)
    fperm h
  have hCore13 : (LkLiveHeapExtCore rt H ⋆
      (fun mx => ∃ eb pd,
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
          (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv ⋆ ExtFrameH H ⋆ F) mx)) m13 := by
    refine sep_mono (P := MultiHeapInv rt regs3 live0 ⋆ lkRtMetaMem rt rm2 ⋆
        lkDelStackMem rm2 [] ((ds.set 0 gnS).set 0 ngS) dsCapBytes ⋆ lkHeapObjsMem H hAddrs)
      (P' := LkLiveHeapExtCore rt H) (fun _ hc => ?_) (by fperm hm13')
    exact ⟨regs3, live0, rm2, hAddrs, (ds.set 0 gnS).set 0 ngS, dsCapBytes, hNd, hDom, hWf,
      by dsimp [rm2]; exact hdl0, fun h => by dsimp [rm2] at h; omega,
      fun _ => ⟨hdsNe, by simp [rm2, hdc16, hdsLen], by dsimp [rm2]; rw [hdc16]; exact hdsCap,
        hdsFit, hdsLive⟩, hc⟩
  have hCore0 : ∃ R1, (LkLiveHeapExtCore rt H ⋆ R1) m := by
    refine ⟨_, sep_mono (P := MultiHeapInv rt regs
        (((((live0.insert st stCap).insert ngS capNgS).insert ngPfx capNgP).insert gnS
          capGnS).insert gn capGnP) ⋆ lkRtMetaMem rt rm ⋆
        lkDelStackMem rm [] ds dsCapBytes ⋆ lkHeapObjsMem H hAddrs)
      (P' := LkLiveHeapExtCore rt H) (fun _ hc => ?_) (by fperm hm)⟩
    have hUpd : ∀ {a : BitVec 64} {c : Nat}, live0 a = some c →
        (((((live0.insert st stCap).insert ngS capNgS).insert ngPfx capNgP).insert gnS
          capGnS).insert gn capGnP) a = some c := by
      intro a c ha
      have h1 : a ≠ st := fun h => by subst h; simp [hlSt] at ha
      have h2 : a ≠ ngS := fun h => by subst h; simp [AllocMap.insert, h1, ha] at hlNgS
      have h3 : a ≠ ngPfx := fun h => by subst h; simp [AllocMap.insert, h1, h2, ha] at hlNgP
      have h4 : a ≠ gnS := fun h => by subst h; simp [AllocMap.insert, h1, h2, h3, ha] at hlGnS
      have h5 : a ≠ gn := fun h => by subst h; simp [AllocMap.insert, h1, h2, h3, h4, ha] at hlGnP
      simp [AllocMap.insert, h1, h2, h3, h4, h5, ha]
    have hWf0 : ∀ p o, H p = some o →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧
        (((((live0.insert st stCap).insert ngS capNgS).insert ngPfx capNgP).insert gnS
          capGnS).insert gn capGnP) p = some o.cap ∧
        o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
        (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ p ∧
          (((((live0.insert st stCap).insert ngS capNgS).insert ngPfx capNgP).insert gnS
            capGnS).insert gn capGnP) mpD = some lcap) := by
      intro p o hpo
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hWf p o hpo
      exact ⟨a1, a2, a3, a4, hUpd a5, a6, a7, fun mpD lcap hmp =>
        let ⟨b1, b2, b3⟩ := a8 mpD lcap hmp; ⟨b1, b2, hUpd b3⟩⟩
    exact ⟨regs, _, rm, hAddrs, ds, dsCapBytes, hNd, hDom, hWf0, hdl0,
      fun h => by omega, fun _ => ⟨hdsNe, by rw [hdc16]; exact hdsLen,
        by rw [hdc16]; exact hdsCap, hdsFit, hUpd hdsLive⟩, hc⟩
  have hKEx13 : KeepExtra H m13 := hKeepPres H m m13 hKEx hCore0 ⟨_, hCore13⟩
  have hKept13 : SfScratchOwned (sfScratchOwn rt) kept m13 :=
    hKeptPres regs3 m13 (sameRegionsGeom_trans_i7 hg1 (sameRegionsGeom_trans_i7 hg2 hg3)) hm13'
  refine hPost m13 ?_
  rw [hDenEq]
  refine ⟨H, F, hLe, ⟨hKEx13, hKept13⟩, ?_⟩
  obtain ⟨mC, mRest, hu, hd, hC, eb, pd, hRest⟩ := sep_iff.mp hCore13
  have hmAll : ((LkLiveHeapExtCore rt H ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
      (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv) ⋆ (ExtFrameH H ⋆ F)) m13 := by
    have h := sep_iff.mpr ⟨mC, mRest, hu, hd, hC, hRest⟩; fperm h
  have hCoreEnv := sep_mono (P := LkLiveHeapExtCore rt H ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
      (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv)
    (P' := sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H envPtr lkenv)
    (fun _ h => ⟨eb, pd, h⟩) hmAll
  fperm hCoreEnv

/-! ## 4. `lkNestedStateNew_walk_postPfx_to_lvls` & `lkNestedStateNewLoop_oom_vacuous` -/

/-- Unconditional OOM-exit closure for `lkNestedStateNewLoop`: for ANY `Γc`, ANY `fuel : Nat`,
and ANY `P : BitVec 64 → Mem 64 → Prop`, every `ok = 0#32` OOM exit returns `0#64`, so
`r ≠ 0#64 → P r mr` holds vacuously on EVERY OOM branch; only the `fuel = 0` (`r = st`) exit needs
`P st mr`! -/
theorem lkNestedStateNewLoop_oom_vacuous {Γc : Env} {rt st : BitVec 64}
    {Q0 : Post ty1} {P : BitVec 64 → Mem 64 → Prop} :
    ∀ {fuel : Nat} {ts : BitVec 64} {m : Mem 64},
      lkNestedStateNewLoop Γc rt st Q0 fuel ts m →
      (∀ (m' : Mem 64), Q0 (st, ()) m' → P st m') →
      lkNestedStateNewLoop Γc rt st
        (fun (r, ()) mr => Q0 (r, ()) mr ∧ (r ≠ 0#64 → P r mr)) fuel ts m
  | 0, ts, m, ⟨hSc, sz, R1, hm1, old, R2, hm2, hk2⟩, hBase =>
    ⟨hSc, sz, R1, hm1, old, R2, hm2, fun m' hm' =>
      let hq := hk2 m' hm'; ⟨hq, fun _ => hBase m' hq⟩⟩
  | n + 1, ts, m, ⟨hne, hns, Q1, hc1, hQ1⟩, hBase => by
    refine ⟨hne, hns, Q1, hc1, fun ⟨hd, ⟨⟩⟩ m1 h1 => ?_⟩
    rcases hQ1 (hd, ()) m1 h1 with ⟨Q2, hc2, hQ2⟩
    refine ⟨Q2, hc2, fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_⟩
    have h2' := hQ2 (ok, ()) m2 h2; dsimp only at h2' ⊢
    by_cases hok0 : ok = 0#32
    · rw [ite_eq_left hok0] at h2' ⊢
      rcases h2' with ⟨Qd, hcd, hQd⟩
      exact ⟨Qd, hcd, fun () m3 h3 => ⟨hQd () m3 h3, fun hne0 => absurd rfl hne0⟩⟩
    · rw [ite_eq_right hok0] at h2' ⊢
      rcases h2' with ⟨Qt, hct, hQt⟩
      exact ⟨Qt, hct, fun ⟨nxt, ⟨⟩⟩ m3 h3 =>
        lkNestedStateNewLoop_oom_vacuous (hQt (nxt, ()) m3 h3) hBase⟩

/-- **Compiled `stateNew_postPfx` Prefix Walker (`lkNestedStateNew_walk_postPfx_to_lvls`)**:
walks ALL `6` pre-`lparams_to_levels` steps of `MR 104`'s `stateNew_postPfx`
on `lkIndNestedPreK 1 Γext Ψ ro`:
1. `lk_ind_mk_nested_fresh_name(rt)` (`pfx = 0#64` OOM exit vacuously closed via `cCall0` mono!);
2. `lk_ngen_init(st + 32, pfx)` (bumps `pfx` RC `1 → 2` and writes `pfx` into `st + 32`);
3. `cDec(rt, pfx)` (discharged cleanly via `lkDecNonFreeSpec` since `pfx` has `rc = 2 → 1`!);
4. `lk_ind_mk_nested_name(rt)` (`gn = 0#64` OOM exit vacuously closed via `cCall0` mono!);
5. `mWr64 (st + 104) gn`;
6. `mRd64 (st + 72) lps1`;
handing control directly to the `lk_level_lparams_to_levels` + `lkNestedStateNewLoop` tail! -/
theorem lkNestedStateNew_walk_postPfx_to_lvls {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : Env.InductiveCicBridge.LkHeapDen}
    {rt st envPtr declPtr : BitVec 64} {lkenv : LkEnv} {m1 : Mem 64} {Q0 : Post ty1}
    (hTail : ∀ {lps1 : BitVec 64} {m3 : Mem 64},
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
                  rt st Q0 fuel ts0 m5)) m4) m3 →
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
                  fuel ts0 m5)) m4) m3)
    (hSpec : Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro)
      "lk_ind_mk_nested_fresh_name" ty1 i64 (rt, ())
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
                              rt st Q0 fuel ts0 m5)) m4))) m3))) m2) m1) :
    Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro)
      "lk_ind_mk_nested_fresh_name" ty1 i64 (rt, ())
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
                              fuel ts0 m5)) m4))) m3))) m2) m1 := by
  rcases hSpec with ⟨Q1, hc1, hQ1⟩
  refine ⟨Q1, hc1, fun ⟨pfx, ⟨⟩⟩ m2 h2 => ?_⟩
  have h2' := hQ1 (pfx, ()) m2 h2; dsimp only at h2' ⊢
  by_cases hp0 : pfx = 0#64
  · rw [ite_eq_left hp0] at h2' ⊢
    rcases h2' with ⟨Qd, hcd, hQd⟩
    exact ⟨Qd, hcd, fun () m3 h3 => ⟨hQd () m3 h3, fun hne => absurd rfl hne⟩⟩
  rw [ite_eq_right hp0] at h2' ⊢
  rcases h2' with ⟨Qng, hcng, hQng⟩; refine ⟨Qng, hcng, fun () m3 h3 => ?_⟩
  rcases hQng () m3 h3 with ⟨Qdc, hcdc, hQdc⟩; refine ⟨Qdc, hcdc, fun r m4 h4 => ?_⟩
  rcases hQdc r m4 h4 with ⟨Qgn, hcgn, hQgn⟩; refine ⟨Qgn, hcgn, fun ⟨gn, ⟨⟩⟩ m5 h5 => ?_⟩
  have h5' := hQgn (gn, ()) m5 h5; dsimp only at h5' ⊢
  by_cases hgn0 : gn = 0#64
  · rw [ite_eq_left hgn0] at h5' ⊢
    rcases h5' with ⟨Qd, hcd, hQd⟩
    exact ⟨Qd, hcd, fun () m6 h6 => ⟨hQd () m6 h6, fun hne => absurd rfl hne⟩⟩
  rw [ite_eq_right hgn0] at h5' ⊢
  rcases h5' with ⟨old, Rw, hmw, hkw⟩; refine ⟨old, Rw, hmw, fun m6 hm6 => ?_⟩
  rcases hkw m6 hm6 with ⟨lps1, Rr, hmr, hkr⟩
  exact ⟨lps1, Rr, hmr, hTail hkr⟩

end

#assert_std3 lkCheckUniformIndOccsSpec_err_nz
#assert_std3 lkIndNestedPre1_unwrap_mkNestedFresh
#assert_std3 lkIndNestedPre1_enter_mkNestedFresh
#assert_std3 lkIndNestedPre1_unwrap_mkNested
#assert_std3 lkIndNestedPre1_enter_mkNested
#assert_std3 lkIndNestedPre1_unwrap_ngenInit
#assert_std3 lkIndNestedPre1_enter_ngenInit
#assert_std3 lkIndNestedPre1_unwrap_dec
#assert_std3 lkIndNestedPre1_enter_dec
#assert_std3 SfNestedStateOwnedGen
#assert_std3 SfFreshAsciiNameMem
#assert_std3 lkNestedStateDestroyGen_populated320_nil_ok
#assert_std3 lkNestedStateNewLoop_oom_vacuous
#assert_std3 lkNestedStateNew_walk_postPfx_to_lvls

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseState
