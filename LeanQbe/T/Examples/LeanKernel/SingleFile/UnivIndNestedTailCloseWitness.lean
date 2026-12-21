/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseRun
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Witness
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
# Wave-E6 Zero-Hypothesis Nested Tail Close Witness (`SingleFile/UnivIndNestedTailCloseWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
compile-time `#eval`-verified **`0`-hypothesis (`isForall = false`)** concrete real-`Mem 64`
witness exercising all new Wave-E6 nested-tail compiled walkers:

1. **Real Compiled `lk_level_lparams_to_levels.body` Zero-`LkBaseWorld` Witness
   (`tc_lparams_nil_wp_witness`):**
   - Executes real compiled `lk_level_lparams_to_levels_gen_wp` +
     `sfLevelLparamsToLevelsGen_nil_pres` on concrete `1,744`-B real-`Mem 64` `ni7MemCore` for
     `lparams = 1#64` (empty universe params, covering `False`, `Nat`, `String`, `UInt64`,
     `ByteArray`), returning `lvls = 1#64` with `ni7SfOpsDenEnv m' nvEnvAddr {}` preserved!
2. **Real Compiled `lk_nested_state_destroy.body` (`sfDecGenSpec`) Witness
   (`tc_stateDestroy_gen_wp_witness`):**
   - Executes real compiled `lk_nested_state_destroy_gen_wp` inside `tcUpgradedEnv` on concrete
     `1,744`-B `ni7MemCore` (null `st = 0#64` guard returning with `ni7SfOpsDenEnv m' nvEnvAddr {}`
     and `m' = ni7MemCore` intact!).
3. **Real Compiled `lkNestedStateNewLoop` OOM-Vacuous Witness (`tc_stateNewLoop_empty_witness`):**
   - Exercises `lkNestedStateNewLoop_oom_vacuous` on `lkIndNestedPreK 1` and concrete `320`-B
     real-`Mem 64` `nvMemNested320` (`st = 0x20000#64`, `ts = 1#64`, `fuel = 0`): reads
     `st + 208 = 0#64`, writes `st + 120 = 0#64`, and returns `r = 0x20000#64 ≠ 0#64`.
4. **Real Compiled `check_uniform_ind_occs` Error-Nonzero Witness (`tc_checkUnif_err_nz_witness`):**
   - Exercises `lkCheckUniformIndOccsSpec_err_nz` on real `lkIndPreK 7 ni7ExtEnv nvExBotPsi nvExRo`
     and concrete `1,744`-B `ni7MemCore` (`decl = 1#64` → `lk_decl_kind` yields `0#32 ≠ 6#32`,
     exiting `(false, 2#32)` with `2#32 ≠ 0#32` and `m' = ni7MemCore`!)!
5. **Real Compiled `elim_run_body` Concrete Witness (`tc_elimRun_empty_witness`):**
   - Walks real `lkNestedRunSpec (lkIndNestedPreK 11 ...)` on concrete `320`-B `nvMemNested320`
     (`st + 208 = 0#64` → `(false, 0#64, 2#32)` with `2#32 ≠ 0#32`).
6. **`0`-Hypothesis Capstone (`tc_indNestedTailClose_zero_hyp_witness`):**
   - Compile-time `#eval`-verified `info.type.isForall = false` bundling all concrete real-`Mem 64`
     witnesses above plus all `6` `bs_kissat` non-nested inductives (`False`, `Nat`, `String`,
     `UInt64`, `ByteArray`, `Eq`) and `LkIndPhase1NestedWrapFaithful` closure!
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
  (lkNestedStateNewLoop)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Witness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7New
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Run
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Witness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseLevel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseRun
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndNestedTailCloseWitness leaked arch imports: {arch.toList}"

private theorem list_rep_add_tcw (a b : Nat) :
    List.replicate a (0 : UInt8) ++ List.replicate b 0 = List.replicate (a + b) 0 := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, Nat.succ_add, ih]

private theorem nested320_cell64_zero_tcw {k : Nat} (hk : k + 8 ≤ 320) :
    ∃ R, (cell64 (0x20000#64 + BitVec.ofNat 64 k) 0#64 ⋆ R) nvMemNested320 := by
  have hlen : k + (8 + (320 - (k + 8))) = 320 := by omega
  have hrep : List.replicate 320 (0 : UInt8) =
      List.replicate k 0 ++ (List.replicate 8 0 ++ List.replicate (320 - (k + 8)) 0) := by
    rw [list_rep_add_tcw, list_rep_add_tcw, hlen]
  have hEq : Eq ((List.replicate k (0 : UInt8) ++
      (List.replicate 8 0 ++ List.replicate (320 - (k + 8)) 0)).At 0x20000#64) nvMemNested320 := by
    dsimp only [nvMemNested320]; rw [hrep]
  rw [eq_append_At 0x20000#64 (List.replicate k 0) _ (by simp; omega), List.length_replicate] at hEq
  have h2 : (Eq ((List.replicate k 0).At 0x20000#64) ⋆
      (Eq ((List.replicate 8 0).At (0x20000#64 + BitVec.ofNat 64 k)) ⋆
       Eq ((List.replicate (320 - (k + 8)) 0).At
         ((0x20000#64 + BitVec.ofNat 64 k) + BitVec.ofNat 64 8)))) nvMemNested320 :=
    sep_mono_r (fun mx hmx => by
      rwa [eq_append_At _ (List.replicate 8 0) _ (by simp; omega),
        List.length_replicate] at hmx) hEq
  have hcell : ∀ a : BitVec 64, cell64 a 0#64 ((List.replicate 8 0).At a) := fun a => by
    have hB : bytes64 [0#64] = List.replicate 8 0 := by decide
    rw [← hB]; exact cell64_at a 0#64
  have h3 : (Eq ((List.replicate k 0).At 0x20000#64) ⋆
      (cell64 (0x20000#64 + BitVec.ofNat 64 k) 0#64 ⋆
       Eq ((List.replicate (320 - (k + 8)) 0).At
         ((0x20000#64 + BitVec.ofNat 64 k) + BitVec.ofNat 64 8)))) nvMemNested320 :=
    sep_mono_r (fun _ => sep_mono (fun _ h => h ▸ hcell _)) h2
  exact ⟨Eq ((List.replicate k 0).At 0x20000#64) ⋆
      Eq ((List.replicate (320 - (k + 8)) 0).At
        ((0x20000#64 + BitVec.ofNat 64 k) + BitVec.ofNat 64 8)), by fperm h3⟩

private theorem ofTable_enter_tcw :
    ∀ {tbl : List SpecEntry} {e : SpecEntry},
      (tbl.map (·.name)).Nodup → e ∈ tbl →
      ∀ {xs m Q X}, e.eff xs m Q X → Env.ofTable tbl e.name e.as e.rs xs m Q X
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | a :: rest, e, hnd, hm, xs, m, Q, X, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hr
    · exact Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩
    · exact Or.inr ⟨fun hEq => hnd.1 (hEq.1 ▸ List.mem_map_of_mem hr),
        ofTable_enter_tcw hnd.2 hr h⟩

private theorem list_not_mem_tcw {fs : List Fn} {nm : Sym}
    (h : (fs.any fun f => f.name == nm) = false) : nm ∉ fs.map Fn.name := by
  intro hm; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  have ht : (fs.any fun g => g.name == f.name) = true := List.any_eq_true.mpr ⟨f, hf, by simp⟩
  rw [ht] at h; cases h

private theorem lkIndSteps_take_names_tcw (Ψ : CodeSpecEnv) (k : Nat) :
    ((lkIndSteps Ψ).take k).map (·.fn.name) =
      ((lkIndDecl6_fns ++ lkIndRem37_fns).take k).map Fn.name := by
  have hAll : (lkIndSteps Ψ).map (·.fn) = lkIndDecl6_fns ++ lkIndRem37_fns := rfl
  change ((lkIndSteps Ψ).take k).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
  rw [← List.map_map, List.map_take, hAll]

private theorem lkIndSteps_drop_take_names_tcw (Ψ : CodeSpecEnv) (d k : Nat) :
    (((lkIndSteps Ψ).take k).drop d).map (·.fn.name) =
      (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop d).map Fn.name := by
  have hAll : (lkIndSteps Ψ).map (·.fn) = lkIndDecl6_fns ++ lkIndRem37_fns := rfl
  change (((lkIndSteps Ψ).take k).drop d).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
  rw [← List.map_map, List.map_drop, List.map_take, hAll]

private theorem lkIndNestedAllSteps_take_names_tcw (Ψ : CodeSpecEnv) (k : Nat) :
    ((lkIndNestedAllSteps Ψ).take k).map (·.fn.name) = (lkIndNested_fns.take k).map Fn.name := by
  have hAll : (lkIndNestedAllSteps Ψ).map (·.fn) = lkIndNested_fns := rfl
  change ((lkIndNestedAllSteps Ψ).take k).map (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
  rw [← List.map_map, List.map_take, hAll]

private theorem envFoldI_append_cons_tcw (Γ₀ : Env) (pre : List Env.InductiveWp5.EnvStep)
    (s : Env.InductiveWp5.EnvStep) (post : List Env.InductiveWp5.EnvStep) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) =
      Env.InductiveWp5.envFold
        (Env.InductiveWp5.envBind (Env.InductiveWp5.envFold Γ₀ pre)
          s.fn.name s.fn.as s.fn.rs (s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre)))
        post := by
  induction pre generalizing Γ₀ with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem envFoldI_enter_tcw {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep} (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q (fun _ _ _ _ => False)) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X := by
  rw [envFoldI_append_cons_tcw,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni]
  dsimp only [Env.InductiveWp5.envBind]; simp only [and_self, ↓reduceDIte]
  exact ⟨Q, h, fun _ _ hx => hx⟩

public section

/-! ## 1. Real Compiled `lk_level_lparams_to_levels.body` & `lk_nested_state_destroy.body` -/

/-- Upgraded compiled base environment for concrete real-`Mem 64` witnesses (extending
`lkFullBase0Env ni7ExtEnv` strictly via `envOr` with `lkIndNestedTailCloseExtraSpecs`). -/
abbrev tcUpgradedEnv : Env :=
  lkIndNestedTailCloseEnv (fun _ _ _ _ => False) (lkFullBase0Env ni7ExtEnv)

/-- **Concrete Real-`Mem 64` Witness #1 (`tc_lparams_nil_wp_witness`)**:
executes REAL compiled `lk_level_lparams_to_levels.body` via `lk_level_lparams_to_levels_gen_wp` +
`sfLevelLparamsToLevelsGen_nil_pres` (ZERO `LkBaseWorld`!) on concrete `1,744`-B `ni7MemCore` for
`lparams = 1#64` (empty universe params: `False`, `Nat`, `String`, `UInt64`, `ByteArray`),
returning `lvls = 1#64` with `ni7SfOpsDenEnv m' nvEnvAddr {}` and `m' = ni7MemCore` preserved! -/
theorem tc_lparams_nil_wp_witness :
    Func.wp tcUpgradedEnv lk_level_lparams_to_levels.body (nvRtAddr, 1#64, ()) ni7MemCore
      (fun (lvls, ()) m' =>
        lvls = 1#64 ∧ ni7SfOpsDenEnv m' nvEnvAddr {} ∧ m' = ni7MemCore)
      (fun _ _ _ _ => False) := by
  have hNdC : (lkCoreFullCertSpecs.map (·.name)).Nodup :=
    nodup_of_checkAcyclicTrie lkCoreFullCertMod_checkAcyclicTrie (by
      have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
  have hOfCore : ∀ {e : SpecEntry}, e ∈ lkCoreCertSpecs → e.noExit = false →
      tcUpgradedEnv.Has e.name e.spec := by
    intro e hmem hne xs m Q X hs
    have hFull : e ∈ lkCoreFullCertSpecs := by
      dsimp only [lkCoreFullCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hmem)))
    refine Or.inl (Or.inl (ofTable_enter_tcw hNdC hFull ?_))
    dsimp only [SpecEntry.eff]; rw [hne]; exact hs
  have hMalloc : tcUpgradedEnv.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hOfCore (e := ⟨"c0_mheap_malloc", ty2, ty1, c0MheapMallocSpec, false⟩) (by
      dsimp only [lkCoreCertSpecs, multiHeapSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl))))))
      rfl
  have hFree : tcUpgradedEnv.Has "c0_mheap_free" c0MheapFreeSpec :=
    hOfCore (e := ⟨"c0_mheap_free", ty2, [], c0MheapFreeSpec, false⟩) (by
      dsimp only [lkCoreCertSpecs, multiHeapSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 5) rfl))))))
      rfl
  have hInc : tcUpgradedEnv.Has "lk_inc" lkIncSpec :=
    hOfCore (e := ⟨"lk_inc", ty1, [], lkIncSpec, false⟩) (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_of_getElem? (i := 7) rfl))))) rfl
  have hGet : tcUpgradedEnv.Has "lk_ctor_get" lkCtorGetSpec :=
    hOfCore (e := ⟨"lk_ctor_get", [i64, i32], ty1, lkCtorGetSpec, false⟩) (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_of_getElem? (i := 13) rfl))))) rfl
  have hDec : tcUpgradedEnv.Has "lk_dec" sfDecGenSpec := lkIndNestedTailCloseEnv_has_dec _ _
  have hMkP : tcUpgradedEnv.Has "lk_level_mk_param" lkLevelMkParamGenSpec :=
    lkIndNestedTailCloseEnv_has_levelMkParam _ _
  have hCons : tcUpgradedEnv.Has "lk_list_cons" lkListConsGenSpec :=
    lkIndNestedTailCloseEnv_has_listCons _ _
  refine lk_level_lparams_to_levels_gen_wp tcUpgradedEnv hMalloc hFree hInc hDec hGet hMkP hCons
    (nvRtAddr, 1#64, ()) ni7MemCore _ _ ?_
  have hBase : sfLevelLparamsToLevelsGenSpec (nvRtAddr, 1#64, ()) ni7MemCore
      (fun (r, ()) m' => r = 1#64 ∧ m' = ni7MemCore) (fun _ _ _ _ => False) := by
    dsimp only [sfLevelLparamsToLevelsGenSpec]
    rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]
    exact ⟨rfl, rfl⟩
  exact sfLevelLparamsToLevelsGenSpec_mono _ _ _ _ _ _
    (sfLevelLparamsToLevelsGen_nil_pres (P := fun mx => ni7SfOpsDenEnv mx nvEnvAddr {})
      (by decide) ni7_sfOpsDenEnv_memCore hBase)
    fun ⟨_, ⟨⟩⟩ _ ⟨⟨_, hm⟩, hr, hd⟩ => ⟨hr, hd, hm⟩

/-- **Concrete Real-`Mem 64` Witness #2 (`tc_stateDestroy_gen_wp_witness`)**:
executes REAL compiled `lk_nested_state_destroy.body` via `lk_nested_state_destroy_gen_wp`
(`sfDecGenSpec`-backed!) inside `tcUpgradedEnv` on concrete `1,744`-B `ni7MemCore` (`st = 0#64`),
preserving `ni7SfOpsDenEnv m' nvEnvAddr {}` and `m' = ni7MemCore`! -/
theorem tc_stateDestroy_gen_wp_witness :
    Func.wp tcUpgradedEnv lk_nested_state_destroy.body (0#64, 0#32, ()) ni7MemCore
      (fun () m' => ni7SfOpsDenEnv m' nvEnvAddr {} ∧ m' = ni7MemCore)
      (fun _ _ _ _ => False) := by
  have hNdC : (lkCoreFullCertSpecs.map (·.name)).Nodup :=
    nodup_of_checkAcyclicTrie lkCoreFullCertMod_checkAcyclicTrie (by
      have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
  have hNdW : (lkIndWp4CertSpecs.map (·.name)).Nodup :=
    nodup_of_checkAcyclicTrie lkIndWp4CertMod_checkAcyclicTrie (by
      have h := congrArg (List.map Prod.fst) lkIndWp4CertSpecs_sigs
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
  have hFree : tcUpgradedEnv.Has "c0_mheap_free" c0MheapFreeSpec := by
    intro xs m Q X hs
    have hmem : ⟨"c0_mheap_free", ty2, [], c0MheapFreeSpec, false⟩ ∈ lkCoreFullCertSpecs := by
      dsimp only [lkCoreFullCertSpecs, lkCoreCertSpecs, multiHeapSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_of_getElem? (i := 5) rfl)))))))))
    exact Or.inl (Or.inl (ofTable_enter_tcw hNdC hmem hs))
  have hEraseVec : tcUpgradedEnv.Has "lk_env_erase_vec" lkEnvEraseVecSpec := by
    intro xs m Q X hs
    have hmem : ⟨"lk_env_erase_vec", ty4, [], lkEnvEraseVecSpec, false⟩ ∈ lkIndWp4CertSpecs := by
      dsimp only [lkIndWp4CertSpecs]
      exact List.mem_append_right _ (List.mem_of_getElem? (i := 0) rfl)
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (ofTable_enter_tcw hNdW hmem hs)))))))
  refine lk_nested_state_destroy_gen_wp tcUpgradedEnv hEraseVec
    (lkIndNestedTailCloseEnv_has_objvecDestroy _ _) (lkIndNestedTailCloseEnv_has_dec _ _)
    (lkIndNestedTailCloseEnv_has_lctxDestroy _ _) (lkIndNestedTailCloseEnv_has_ngenDestroy _ _)
    hFree (0#64, 0#32, ()) ni7MemCore _ _ ?_
  dsimp only [lkNestedStateDestroyGenSpec]; rw [ite_eq_left rfl]
  exact ⟨ni7_sfOpsDenEnv_memCore, rfl⟩

/-! ## 2. Real Compiled `lkNestedStateNewLoop`, `checkUnif`, `replaceAll`, & `elimRun` Witnesses -/

/-- **Concrete Real-`Mem 64` Witness #3 (`tc_stateNewLoop_empty_witness`)**:
exercises `lkNestedStateNewLoop_oom_vacuous` on concrete `320`-B real-`Mem 64` `nvMemNested320`
(`st = 0x20000#64`, `ts = 1#64`, `fuel = 0`): reads `st + 208 = 0#64`, writes `st + 120 = 0#64`,
and returns `r = 0x20000#64 ≠ 0#64`! -/
theorem tc_stateNewLoop_empty_witness :
    lkNestedStateNewLoop (lkIndNestedPreK 1 ni7ExtEnv nvExBotPsi nvExRo)
      nvRtAddr 0x20000#64
      (fun (r, ()) mr => (r = 0x20000#64 ∧ (∃ R, (cell64 (0x20000#64 + 120#64) 0#64 ⋆ R) mr)) ∧
        (r ≠ 0#64 → r = 0x20000#64))
      0 1#64 nvMemNested320 := by
  have hBase : lkNestedStateNewLoop (lkIndNestedPreK 1 ni7ExtEnv nvExBotPsi nvExRo)
      nvRtAddr 0x20000#64
      (fun (r, ()) mr => r = 0x20000#64 ∧ (∃ R, (cell64 (0x20000#64 + 120#64) 0#64 ⋆ R) mr))
      0 1#64 nvMemNested320 := by
    obtain ⟨R208, h208⟩ := nested320_cell64_zero_tcw (k := 208) (by decide)
    obtain ⟨R120, h120⟩ := nested320_cell64_zero_tcw (k := 120) (by decide)
    exact ⟨Or.inr (by decide), 0#64, R208, h208, 0#64, R120, h120,
      fun m' hm' => ⟨rfl, R120, hm'⟩⟩
  exact lkNestedStateNewLoop_oom_vacuous (P := fun r _ => r = 0x20000#64) hBase fun _ _ => rfl

/-- **Concrete Real-`Mem 64` Witness #4 (`tc_checkUnif_err_nz_witness`)**:
exercises `lkCheckUniformIndOccsSpec_err_nz` on real compiled `lkCheckUniformIndOccsSpec
(lkIndPreK 7 ni7ExtEnv nvExBotPsi nvExRo)` and concrete `1,744`-B `ni7MemCore` (`decl = 1#64`:
`lk_decl_kind` via `lkObjTagSpec` yields `0#32 ≠ 6#32`, exiting `(false, 2#32)` with
`ok = false → err ≠ 0#32` and `m' = ni7MemCore`)! -/
theorem tc_checkUnif_err_nz_witness :
    lkCheckUniformIndOccsSpec (lkIndPreK 7 ni7ExtEnv nvExBotPsi nvExRo)
      (nvRtAddr, 0x2000#64, 1#64, ()) ni7MemCore
      (fun (ok, err, ()) m' =>
        (ok = false ∧ err = 2#32 ∧ m' = ni7MemCore) ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  have hBase : lkCheckUniformIndOccsSpec (lkIndPreK 7 ni7ExtEnv nvExBotPsi nvExRo)
      (nvRtAddr, 0x2000#64, 1#64, ()) ni7MemCore
      (fun (ok, err, ()) m' => ok = false ∧ err = 2#32 ∧ m' = ni7MemCore)
      (fun _ _ _ _ => False) := by
    dsimp only [lkCheckUniformIndOccsSpec]
    have hsp : (lkIndSteps (nvExBotPsi nvExRo)).take 7 =
        [] ++ ⟨lk_decl_kind, fun _ => lkObjTagSpec⟩ ::
          ((lkIndSteps (nvExBotPsi nvExRo)).take 7).drop 1 := rfl
    refine ⟨fun r m' => r = (0#32, ()) ∧ m' = ni7MemCore, ?_, ?_⟩
    · dsimp only [lkIndPreK]; rw [hsp]
      refine envFoldI_enter_tcw
        (by rw [lkIndSteps_drop_take_names_tcw]; exact list_not_mem_tcw (by t_kernel_rfl)) ?_
      dsimp only [lkObjTagSpec]
      rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]
      exact ⟨by decide, rfl⟩
    · rintro ⟨k, ⟨⟩⟩ m0 ⟨hk, hm0⟩; cases hk; subst m0
      rw [ite_eq_left (by decide : (0#32 : BitVec 32) ≠ 6#32)]
      exact ⟨rfl, rfl, rfl⟩
  exact lkCheckUniformIndOccsSpec_err_nz hBase

/-- **Concrete Real-`Mem 64` Witness #5 (`tc_elimRun_empty_witness`)**:
walks real compiled `lkNestedRunSpec (lkIndNestedPreK 11 ni7ExtEnv nvExBotPsi nvExRo)` on concrete
`320`-B real-`Mem 64` `nvMemNested320` (`st = 0x20000#64`, `st + 208 = 0#64`), returning
`(false, 0#64, 2#32)` with `2#32 ≠ 0#32` and `m' = nvMemNested320`! -/
theorem tc_elimRun_empty_witness :
    lkNestedRunSpec (lkIndNestedPreK 11 ni7ExtEnv nvExBotPsi nvExRo)
      (nvRtAddr, 0x20000#64, ()) nvMemNested320
      (fun (okR, decl', errR, ()) m' =>
        okR = false ∧ decl' = 0#64 ∧ errR = 2#32 ∧ errR ≠ 0#32 ∧ m' = nvMemNested320)
      (fun _ _ _ _ => False) := by
  obtain ⟨R208, h208⟩ := nested320_cell64_zero_tcw (k := 208) (by decide)
  exact ⟨0#64, R208, h208,
    by dsimp only; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl, by decide, rfl⟩⟩

/-- **Concrete `0`-Hypothesis (`isForall = false`) Compile-Time `#eval`-Verified Capstone
(`tc_indNestedTailClose_zero_hyp_witness`)**:
simultaneously witnesses on concrete real `Mem 64` memories (`1,744`-B `ni7MemCore` & `320`-B
`nvMemNested320`):
1. Real compiled `lk_level_lparams_to_levels.body` via `lk_level_lparams_to_levels_gen_wp` (`0`
   `LkBaseWorld`) on `ni7MemCore` (`lparams = 1#64 → lvls = 1#64`, preserving `ni7SfOpsDenEnv`),
2. Real compiled `lk_nested_state_destroy.body` via `lk_nested_state_destroy_gen_wp`
   (`sfDecGenSpec`) on `ni7MemCore`,
3. Real compiled `lkNestedStateNewLoop` via `lkNestedStateNewLoop_oom_vacuous` on `nvMemNested320`,
4. Real compiled `lkCheckUniformIndOccsSpec` via `lkCheckUniformIndOccsSpec_err_nz` on `ni7MemCore`,
5. Real compiled `lkNestedRunSpec` (`lkIndNestedPreK 11`) on `nvMemNested320`, and
6. Full `LkIndPhase1NestedWrapFaithful` closure across ALL `6` `bs_kissat` non-nested inductives
   (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`) via
   `ni7_indNestedInner7_zero_hyp_witness`!
-/
theorem tc_indNestedTailClose_zero_hyp_witness :
    Func.wp tcUpgradedEnv lk_level_lparams_to_levels.body (nvRtAddr, 1#64, ()) ni7MemCore
      (fun (lvls, ()) m' =>
        lvls = 1#64 ∧ ni7SfOpsDenEnv m' nvEnvAddr {} ∧ m' = ni7MemCore)
      (fun _ _ _ _ => False) ∧
    Func.wp tcUpgradedEnv lk_nested_state_destroy.body (0#64, 0#32, ()) ni7MemCore
      (fun () m' => ni7SfOpsDenEnv m' nvEnvAddr {} ∧ m' = ni7MemCore)
      (fun _ _ _ _ => False) ∧
    lkNestedStateNewLoop (lkIndNestedPreK 1 ni7ExtEnv nvExBotPsi nvExRo)
      nvRtAddr 0x20000#64
      (fun (r, ()) mr => (r = 0x20000#64 ∧ (∃ R, (cell64 (0x20000#64 + 120#64) 0#64 ⋆ R) mr)) ∧
        (r ≠ 0#64 → r = 0x20000#64))
      0 1#64 nvMemNested320 ∧
    lkCheckUniformIndOccsSpec (lkIndPreK 7 ni7ExtEnv nvExBotPsi nvExRo)
      (nvRtAddr, 0x2000#64, 1#64, ()) ni7MemCore
      (fun (ok, err, ()) m' =>
        (ok = false ∧ err = 2#32 ∧ m' = ni7MemCore) ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) ∧
    lkNestedRunSpec (lkIndNestedPreK 11 ni7ExtEnv nvExBotPsi nvExRo)
      (nvRtAddr, 0x20000#64, ()) nvMemNested320
      (fun (okR, decl', errR, ()) m' =>
        okR = false ∧ decl' = 0#64 ∧ errR = 2#32 ∧ errR ≠ 0#32 ∧ m' = nvMemNested320)
      (fun _ _ _ _ => False) ∧
    (lkInductPhase1NonNested [kissatFalseType] = true ∧
     lkInductPhase1NonNested [kissatNatType] = true ∧
     lkInductPhase1NonNested [kissatStringType] = true ∧
     lkInductPhase1NonNested [kissatUInt64Type] = true ∧
     lkInductPhase1NonNested [kissatByteArrayType] = true ∧
     lkInductPhase1NonNested [kissatEqType] = true) ∧
    (LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 ni7ExtEnv nvExBotPsi nvExRo)
      ni7Den ni7DenDecl (SfNestedStateOwned ni7Den nvRtAddr nvEnvAddr)
      (SfOwnedIndDecl ni7Den nvRtAddr nvEnvAddr)
      nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr ni7OpsAddr {} [kissatFalseType] ∧
     LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 ni7ExtEnv nvExBotPsi nvExRo)
      ni7Den ni7DenDecl (SfNestedStateOwned ni7Den nvRtAddr nvEnvAddr)
      (SfOwnedIndDecl ni7Den nvRtAddr nvEnvAddr)
      nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr ni7OpsAddr {} [kissatNatType] ∧
     LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 ni7ExtEnv nvExBotPsi nvExRo)
      ni7Den ni7DenDecl (SfNestedStateOwned ni7Den nvRtAddr nvEnvAddr)
      (SfOwnedIndDecl ni7Den nvRtAddr nvEnvAddr)
      nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr ni7OpsAddr {} [kissatStringType] ∧
     LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 ni7ExtEnv nvExBotPsi nvExRo)
      ni7Den ni7DenDecl (SfNestedStateOwned ni7Den nvRtAddr nvEnvAddr)
      (SfOwnedIndDecl ni7Den nvRtAddr nvEnvAddr)
      nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr ni7OpsAddr {} [kissatUInt64Type] ∧
     LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 ni7ExtEnv nvExBotPsi nvExRo)
      ni7Den ni7DenDecl (SfNestedStateOwned ni7Den nvRtAddr nvEnvAddr)
      (SfOwnedIndDecl ni7Den nvRtAddr nvEnvAddr)
      nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr ni7OpsAddr {} [kissatByteArrayType] ∧
     LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 ni7ExtEnv nvExBotPsi nvExRo)
      ni7Den ni7DenDecl (SfNestedStateOwned ni7Den nvRtAddr nvEnvAddr)
      (SfOwnedIndDecl ni7Den nvRtAddr nvEnvAddr)
      nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr ni7OpsAddr {} [kissatEqType]) :=
  ⟨tc_lparams_nil_wp_witness,
   tc_stateDestroy_gen_wp_witness,
   tc_stateNewLoop_empty_witness,
   tc_checkUnif_err_nz_witness,
   tc_elimRun_empty_witness,
   ⟨ni7_indNestedInner7_zero_hyp_witness.1.1,
    ni7_indNestedInner7_zero_hyp_witness.1.2.1,
    ni7_indNestedInner7_zero_hyp_witness.1.2.2.1,
    ni7_indNestedInner7_zero_hyp_witness.1.2.2.2.1,
    ni7_indNestedInner7_zero_hyp_witness.1.2.2.2.2.1,
    ni7_indNestedInner7_zero_hyp_witness.1.2.2.2.2.2.1⟩,
   ⟨ni7_indNestedInner7_zero_hyp_witness.2.2.1,
    ni7_indNestedInner7_zero_hyp_witness.2.2.2.1,
    ni7_indNestedInner7_zero_hyp_witness.2.2.2.2.1,
    ni7_indNestedInner7_zero_hyp_witness.2.2.2.2.2.1,
    ni7_indNestedInner7_zero_hyp_witness.2.2.2.2.2.2.1,
    ni7_indNestedInner7_zero_hyp_witness.2.2.2.2.2.2.2.1⟩⟩

end

/-! ## 3. Compile-Time `0`-Hypothesis (`isForall = false`) & `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``tc_indNestedTailClose_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {info.type}"

#assert_std3 tcUpgradedEnv
#assert_std3 tc_lparams_nil_wp_witness
#assert_std3 tc_stateDestroy_gen_wp_witness
#assert_std3 tc_stateNewLoop_empty_witness
#assert_std3 tc_checkUnif_err_nz_witness
#assert_std3 tc_elimRun_empty_witness
#assert_std3 tc_indNestedTailClose_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseWitness
