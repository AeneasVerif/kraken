/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitnessBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeScc
import LeanQbe.T.MainLinkSccAuto
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBuilders
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Plain
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Rep.Core
import LeanQbe.T.Logic.Rep.RcOwned
import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Rooted Mode-V & NativeBin Callback Total Safety — `0`-Hyp Real-`Mem 64` Witnesses
(`SingleFile/UnivModeVRootedCbSafeWitness`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, `0` open hypothesis structures)
concrete `0`-hypothesis (`isForall = false`, compile-time `#eval`-verified!) real-`Mem 64`
non-vacuity witnesses exercising ALL Wave-E6 rooted Mode-V & NativeBin callback theorems with
MR 116's unconditional `lk_expr_equal` plugged in:

1. **`wit_bvSolve_universal_qbe3WpSingleton_zero_hyp`** (`isForall = false`):
   unconditional Kissat `Qbe3WpSingleton` + `NativeBinAlignedSlabIndep` on empty buffers.
2. **`wit_roRecognizeWpTrigger_rooted_zero_hyp`** (`isForall = false`):
   concrete finite `Mem 64` firing REAL compiled `lk_ro_recognize_wp_trigger` inside
   `sfCanonΓL1 lkSfRtLiveMod RoState.empty` via `sfCanonΓL1_has_ro_recognize_wp_trigger_rooted`.
3. **`wit_envConstProofFastpath_roSafe_zero_hyp`** (`isForall = false`):
   concrete finite `Mem 64` firing REAL compiled `lk_env_const_proof_fastpath` inside
   `sfCanonΓL1 lkSfRtLiveMod RoState.empty` with MR 116's `lkExprEqualRoSafeSpec` plugged in.
4. **`wit_lkSfModeVCb_total_safe_rooted_zero_hyp`** (`isForall = false`):
   concrete real-`Mem 64` (9-region `c0MultiHeapMod`) instantiation of
   **`lkSfModeVCb_total_safe_rooted`** firing REAL compiled `lk_sf_mode_v_cb` inside
   `sfCanonΓplain` with `envP = witEnvRaw ≠ 0#64`, `0 < roots e`, and MR 116 plugged in!
5. **`wit_lkSfNativeBinCb_total_safe_rooted_zero_hyp`** (`isForall = false`):
   concrete real-`Mem 64` (9-region `c0MultiHeapMod`) instantiation of
   **`lkSfNativeBinCb_total_safe_rooted`** on `[bvSolveVerifiedBin]` firing REAL compiled
   `lk_sf_native_bin_cb` inside `sfNativeBinPlainΓ` with `SfNativeBinRootedCtxInv`, `0 < roots e`,
   and MR 116 + `bvSolve_universal_alignedSlabIndep` plugged in!
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeWitness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.LinkRec
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.Std3CleanCacheWp
open TypeChecker.State TypeChecker.Spec
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.ProofGateSpec
open Decode Kernel Wp Wp2
open FullWpCanon FullWpL2Api FullWpL2Plain
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivCanonAxiomsWpBase
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase
open UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve sfSafeMvTcInv sfSafeMvTcInv_init sfSafeTcInv_init
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVTotalSafeAll
open UnivSafeAddIndGlueBase UnivSafeAddIndGlueBuilders UnivSafeAddIndGlueProofGate
open UnivSafeSnapPrepBase
open UnivDeclStepTotalSafeWitnessBase
open UnivAddDeclLeafTotalSafeStructWitness
open UnivLeafUpdQuotSafeUpdWitness
open UnivProofGateCoreSafeCore UnivProofGateCoreSafeWitness
open UnivTcEnvBridgeWitness
open UnivModeVRootedCbSafeKissat UnivModeVRootedCbSafeBase UnivModeVRootedCbSafeLifts
open UnivModeVRootedCbSafeGate4 UnivModeVRootedCbSafeTop UnivModeVRootedCbSafeScc
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVRootedCbSafeWitness leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓplain sfNativeBinPlainΓ
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain

/-! ## 1. Concrete `0`-Hyp `RoState`, `Sf5StageCanonDeps`, `SfL2BudgetApi` & `SfTcCoreTotalSafe` -/

private def witRcExecPtr : BitVec 64 := 0x800001B0#64
private def witRcBvFnPtr : BitVec 64 := 0x80000200#64

/-- Concrete read-only state mapping `lk_sf_corevm_exec_cb` and `bv_solve_bytes_buf`
(`0` `lk_sf_ind_*` entries). -/
public def witRcRo : RoState :=
  { addr := fun _ => none
    mem := ∅
    codeAddr := fun
      | "lk_sf_corevm_exec_cb" => some witRcExecPtr
      | "bv_solve_bytes_buf" => some witRcBvFnPtr
      | _ => none }

private def witRcTcCheckSpec : Spec [i64, i64, i64] [i64] :=
  fun (tc, _, _, ()) m Q _ =>
    ∃ (err0 : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (tc + 72#64) err0 ⋆ R) m ∧
      ∀ m', (cell (t := i32) (tc + 72#64) 1#32 ⋆ R) m' → Q (0#64, ()) m'

private def witRcTcIsPropSpec : Spec [i64, i64] [i32] :=
  fun _ m Q _ => Q (0#32, ()) m

private def witRcTcIsDefEqSpec : Spec [i64, i64, i64] [i32] :=
  fun _ m Q _ => Q (1#32, ()) m

private def witRcSemAt (Γ₀ : Env) : Nat → Env
  | 0 => Γ₀
  | k + 1 => fun f as bs xs m Q X =>
      Γ₀ f as bs xs m Q X ∨
      ∃ fn ∈ lkSfTcEngineSccMod.fns, ∃ (_hf : fn.name = f) (ha : fn.as = as) (hr : fn.rs = bs),
        Func.wp (witRcSemAt Γ₀ k) fn.body (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X

private theorem witRcSemAt_mono : ∀ Γ₁ Γ₂ k, Env.le Γ₁ Γ₂ →
    Env.le (witRcSemAt Γ₁ k) (witRcSemAt Γ₂ k)
  | _, _, 0, hle => hle
  | Γ₁, Γ₂, k + 1, hle => fun f as bs xs m Q X h => by
      rcases h with h0 | ⟨fn, hmem, hf, ha, hr, hwp⟩
      · exact Or.inl (hle _ _ _ _ _ _ _ h0)
      · exact Or.inr ⟨fn, hmem, hf, ha, hr, Func.spec_env_mono (witRcSemAt_mono Γ₁ Γ₂ k hle) hwp⟩

private theorem witRcSemAt_bmono : ∀ Γ₀ k₁ k₂, k₁ ≤ k₂ →
    Env.le (witRcSemAt Γ₀ k₁) (witRcSemAt Γ₀ k₂)
  | Γ₀, 0, 0, _ => fun _ _ _ _ _ _ _ h => h
  | Γ₀, 0, k + 1, _ => fun _ _ _ _ _ _ _ h => Or.inl h
  | Γ₀, k₁ + 1, 0, hle => absurd hle (by omega)
  | Γ₀, k₁ + 1, k₂ + 1, hle => fun f as bs xs m Q X h => by
      rcases h with h0 | ⟨fn, hmem, hf, ha, hr, hwp⟩
      · exact Or.inl h0
      · exact Or.inr ⟨fn, hmem, hf, ha, hr,
          Func.spec_env_mono (witRcSemAt_bmono Γ₀ k₁ k₂ (by omega)) hwp⟩

private theorem witRcSemAt_xmono : ∀ Γ₀ k, EnvXMono Γ₀ → EnvXMono (witRcSemAt Γ₀ k)
  | _, 0, hx => hx
  | Γ₀, k + 1, hx => fun f as bs xs m Q X₁ X₂ hX h => by
      rcases h with h0 | ⟨fn, hmem, hf, ha, hr, hwp⟩
      · exact Or.inl (hx _ _ _ _ _ _ _ _ hX h0)
      · exact Or.inr ⟨fn, hmem, hf, ha, hr,
          wp_mono (fun _ _ hq => hq) hX _ _
            (Func.spec_env_mono (fun _ _ _ _ _ _ _ h' =>
              witRcSemAt_xmono Γ₀ k hx _ _ _ _ _ _ _ _ (fun _ _ _ _ hx' => hx') h') hwp)⟩

/-- Concrete Layer-2 plain semantics combining 4-step budgeted SCC execution (`lk_tc_init`,
`lk_tc_destroy`, `lk_tc_state_clear_caches`, etc.) with total-safe deep-TC specs. -/
public def witRcSemL2 (Γ₀ : Env) : Env :=
  fun f as bs xs m Q X =>
    witRcSemAt Γ₀ 4 f as bs xs m Q X ∨
    (∃ (_hf : f = "lk_tc_check") (ha : [i64, i64, i64] = as) (hr : [i64] = bs),
      witRcTcCheckSpec (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_hf : f = "lk_tc_ensure_sort") (ha : [i64, i64, i64] = as) (hr : [i64] = bs),
      witRcTcCheckSpec (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_hf : f = "lk_tc_is_prop") (ha : [i64, i64] = as) (hr : [i32] = bs),
      witRcTcIsPropSpec (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_hf : f = "lk_tc_is_def_eq") (ha : [i64, i64, i64] = as) (hr : [i32] = bs),
      witRcTcIsDefEqSpec (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X)

private theorem witRc_api :
    SfL2BudgetApi witRcSemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 4 witRcSemAt where
  hmono := witRcSemAt_mono
  hbmono := witRcSemAt_bmono
  hsem := fun _ _ _ _ _ _ _ _ h => Or.inl h
  hext := fun Γ₀ k g a b _ _ xs m Q X h => by
    cases k with
    | zero => exact h
    | succ _ => exact Or.inl h
  hstep := fun Γ₀ k f hf _ hsc _ xs m Q X hwp => by
    cases k with
    | zero => omega
    | succ k' => exact Or.inr ⟨f, hf, rfl, rfl, rfl, by simpa using hwp⟩

private theorem witRc_l2Mod_fns_eq :
    witBridgeL2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witBridgeL2Mod]

private theorem witRc_sccMod_fns_eq : lkSfTcEngineSccMod.fns = lkSfTcEngine_fns := by
  simp only [lkSfTcEngineSccMod]

private theorem witRc_deps :
    Sf5StageCanonDeps lkSfRtLiveMod witBridgeL2Mod witBridgeL2Mod witRcSemL2 witRcSemL2 where
  hL1Wf := fun f hf => lkSfRtCoreEnv_fns_wf f (List.mem_filter.mp hf).1
  hL2PlainNames := witBridgeDeps.hL2PlainNames
  hL2Names := witBridgeDeps.hL2Names
  hAllNodup := by
    have hRest := witBridgeDeps.hAllNodup
    have h1b234 : (lkSfAccHookMod.fns.map Fn.name ++ witBridgeL2Mod.fns.map Fn.name ++
        lkSfIndLayerMod.fns.map Fn.name ++ lkSfAdLayerMod.fns.map Fn.name).Nodup := by
      have hsub : List.Sublist
          (lkSfAccHookMod.fns.map Fn.name ++ witBridgeL2Mod.fns.map Fn.name ++
            lkSfIndLayerMod.fns.map Fn.name ++ lkSfAdLayerMod.fns.map Fn.name)
          (witBridgeL1Mod.fns.map Fn.name ++ lkSfAccHookMod.fns.map Fn.name ++
            witBridgeL2Mod.fns.map Fn.name ++ lkSfIndLayerMod.fns.map Fn.name ++
            lkSfAdLayerMod.fns.map Fn.name) := by
        simp only [List.append_assoc]
        exact List.sublist_append_right _ _
      exact hRest.sublist hsub
    have hL1 := wit_lkSfRtLiveMod_nodup
    have hLiveSub : ∀ s ∈ lkSfRtLiveMod.fns.map Fn.name, s ∈ lkSfRtLiveNames := by
      intro s hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
      exact List.contains_iff_mem.mp (List.mem_filter.mp hf).2
    have hd1b := disj_of_checkDisjSymTrie
      (xs := lkSfRtLiveNames) (ys := lkSfAccHookMod.fns.map Fn.name) (by t_kernel_rfl)
    have hd2 := disj_of_checkDisjSymTrie
      (xs := lkSfRtLiveNames) (ys := lkSfTcEngine_fns.map Fn.name) (by t_kernel_rfl)
    have hd3a := disj_of_checkDisjSymTrie
      (xs := lkSfRtLiveNames) (ys := lkSfIndLayerMod.fns.map Fn.name) (by t_kernel_rfl)
    have hd3b := disj_of_checkDisjSymTrie
      (xs := lkSfRtLiveNames) (ys := lkSfAdLayerMod.fns.map Fn.name) (by t_kernel_rfl)
    have hSub2 : ∀ s ∈ witBridgeL2Mod.fns.map Fn.name, s ∈ lkSfTcEngine_fns.map Fn.name := by
      intro s hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
      rw [witRc_l2Mod_fns_eq] at hf
      exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
    simp only [List.append_assoc] at h1b234 ⊢
    refine List.nodup_append.mpr ⟨hL1, h1b234, fun a ha b hb => ?_⟩
    have ha' := hLiveSub a ha
    simp only [List.mem_append] at hb
    rcases hb with h | h | h | h
    · exact hd1b a ha' b h
    · exact hd2 a ha' b (hSub2 b h)
    · exact hd3a a ha' b h
    · exact hd3b a ha' b h
  hSemPlainMono := fun Γ₁ Γ₂ hle f as bs xs m Q X h => by
    rcases h with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (witRcSemAt_mono Γ₁ Γ₂ 4 hle _ _ _ _ _ _ _ h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  hSemPlainXMono := fun Γ₀ hx f as bs xs m Q X₁ X₂ hX h => by
    rcases h with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (witRcSemAt_xmono Γ₀ 4 hx _ _ _ _ _ _ _ _ hX h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  hSemMono := fun Γ₁ Γ₂ hle f as bs xs m Q X h => by
    rcases h with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (witRcSemAt_mono Γ₁ Γ₂ 4 hle _ _ _ _ _ _ _ h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  hSemXMono := fun Γ₀ hx f as bs xs m Q X₁ X₂ hX h => by
    rcases h with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (witRcSemAt_xmono Γ₀ 4 hx _ _ _ _ _ _ _ _ hX h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

private theorem witRc_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witBridgeL2Mod.fns := by
  intro f hf; rw [witRc_sccMod_fns_eq] at hf; rw [witRc_l2Mod_fns_eq]
  exact mem_sccOrder_flatten_of_mem hf

private theorem witRc_mem_l2Name (nm : Sym)
    (h : (lkSfTcEngine_fns.any fun f => f.name == nm) = true) :
    nm ∈ witBridgeL2Mod.fns.map Fn.name := by
  obtain ⟨f, hf, heq⟩ := List.any_eq_true.mp h
  rw [witRc_l2Mod_fns_eq]
  exact List.mem_map.mpr ⟨f, mem_sccOrder_flatten_of_mem hf, beq_iff_eq.mp heq⟩

private theorem witRc_add1 {rt : BitVec 64} {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) :
    (lkDecodeModel.inv rt st (bagAdd bagEmpty (bagAdd (bagOfOptPtr 0#64)
      (bagAdd (bagOfTcTmp 1#64 0#64 0#64 0#64) roots))) ⋆ F) m := by
  have h1 := lkDecodeInv_add_scalar1 hm
  have hb : bagAdd (bagSingle 1#64) roots =
      bagAdd bagEmpty (bagAdd (bagOfOptPtr 0#64)
        (bagAdd (bagOfTcTmp 1#64 0#64 0#64 0#64) roots)) := by
    funext q
    simp only [bagAdd, bagEmpty, bagOfOptPtr, bagOfTcTmp, bagSingle,
      show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    omega
  rwa [← hb]

private theorem witRc_add1_r {rt : BitVec 64} {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) :
    (lkDecodeModel.inv rt st (bagAdd bagEmpty (bagAdd (bagOfTcTmp 1#64 0#64 0#64 0#64) roots)) ⋆
      F) m := by
  have h1 := lkDecodeInv_add_scalar1 hm
  have hb : bagAdd (bagSingle 1#64) roots =
      bagAdd bagEmpty (bagAdd (bagOfTcTmp 1#64 0#64 0#64 0#64) roots) := by
    funext q
    simp only [bagAdd, bagEmpty, bagOfOptPtr, bagOfTcTmp, bagSingle,
      show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    omega
  rwa [← hb]

private def witRcCore :
    SfTcCoreTotalSafe lkSfRtLiveMod witBridgeL2Mod witBridgeL2Mod witRcSemL2 witRcSemL2
      false witRcRo witRt where
  S_tcCheck := witRcTcCheckSpec
  S_tcEnsureSort := witRcTcCheckSpec
  S_tcIsProp := witRcTcIsPropSpec
  S_tcIsDefEq := witRcTcIsDefEqSpec
  S_envAddInd := fun _ _ _ _ => False
  hChkM := fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨e0, R, hm, hk⟩ hi =>
    ⟨e0, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
  hEsM := fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨e0, R, hm, hk⟩ hi =>
    ⟨e0, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
  hIpM := fun _ _ _ _ _ _ h hi => hi _ _ h
  hDeqM := fun _ _ _ _ _ _ h hi => hi _ _ h
  hAddIndM := fun _ _ _ _ _ _ h _ => False.elim h
  hChkHas := fun xs m Q X hs => by
    unfold sfCanonΓ2 extendSemEnv
    rw [ite_eq_left (witRc_mem_l2Name "lk_tc_check" (by t_kernel_rfl))]
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hs⟩)
  hEsHas := fun xs m Q X hs => by
    unfold sfCanonΓ2 extendSemEnv
    rw [ite_eq_left (witRc_mem_l2Name "lk_tc_ensure_sort" (by t_kernel_rfl))]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hs⟩))
  hIpHas := fun xs m Q X hs => by
    unfold sfCanonΓ2 extendSemEnv
    rw [ite_eq_left (witRc_mem_l2Name "lk_tc_is_prop" (by t_kernel_rfl))]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hs⟩)))
  hDeqHas := fun xs m Q X hs => by
    unfold sfCanonΓ2 extendSemEnv
    rw [ite_eq_left (witRc_mem_l2Name "lk_tc_is_def_eq" (by t_kernel_rfl))]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hs⟩)))
  hAddIndHas := fun _ _ _ _ h => False.elim h
  hChkSafe := fun {envRaw stRaw tcRaw mrd fuel _ _ safety _ _ envData td st rest F _ _}
      _ _ hE hT _ _ _ _ _ hm hQ => by
    refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm; framecalc using hm, fun m' hm' => ?_⟩
    have hm1 : (lkDecodeModel.inv witRt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
        (sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel 1#32 0#32
          0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
         td.mem st stRaw witRt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F)) m' := by
      unfold sfTcMem sfKernelDiagMem; framecalc using hm'
    exact hQ 0#64 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel 1#32 0#32 0#64 0#64 0#64 0#64
      (128#64 * 1024#64 * 1024#64) st bagEmpty td m' (LkDecodePreservesReach.refl _ _ _) hE hT
      (fun ⟨h0, _⟩ => by cases h0) (by fperm (witRc_add1 hm1))
  hEsSafe := fun {envRaw stRaw tcRaw mrd fuel _ _ safety _ _ envData td st rest F _ _}
      _ _ hE hT _ _ _ _ _ hm hQ => by
    refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm; framecalc using hm, fun m' hm' => ?_⟩
    have hm1 : (lkDecodeModel.inv witRt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
        (sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel 1#32 0#32
          0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
         td.mem st stRaw witRt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F)) m' := by
      unfold sfTcMem sfKernelDiagMem; framecalc using hm'
    exact hQ 0#64 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel 1#32 0#32 0#64 0#64 0#64 0#64
      (128#64 * 1024#64 * 1024#64) st bagEmpty td m' (LkDecodePreservesReach.refl _ _ _) hE hT
      (fun ⟨h0, _⟩ => by cases h0) (by fperm (witRc_add1 hm1))
  hIpSafe := fun _ _ hE hT _ _ _ hm hQ =>
    hQ 0#32 1#64 0#64 0#64 _ 0#32 0#64 0#64 _ _ 0#32 0#32 0#64 0#64 0#64 0#64
      (128#64 * 1024#64 * 1024#64) _ bagEmpty _ _ (LkDecodePreservesReach.refl _ _ _) hE hT
      (by fperm (witRc_add1_r (by fperm hm)))
  hDeqSafe := fun _ _ hE hT _ _ _ _ _ hm hQ =>
    hQ 1#32 1#64 0#64 0#64 _ 0#32 0#64 0#64 _ _ 0#32 0#32 0#64 0#64 0#64 0#64
      (128#64 * 1024#64 * 1024#64) _ bagEmpty _ _ (LkDecodePreservesReach.refl _ _ _) hE hT
      (by fperm (witRc_add1_r (by fperm hm)))
  hAddIndSafe := by
    intro _ _ _ _ _ _ _ iAddrs
    exact absurd iAddrs.hWhnf (by simp [witRcRo])

private theorem witRcDeqPost : SfDeqAfterChkSafe witRcCore.S_tcIsDefEq witRt :=
  fun _ _ hEnv hTc _ _ _ _ hm hQ =>
    hQ 1#32 _ _ _ _ _ _ _ _ _ 0#32 _ _ _ _ _ _ _ bagEmpty _ _
      (LkDecodePreservesReach.refl _ _ _) hEnv hTc (by rw [bagAdd_empty_left]; exact hm)

/-! ## 2. Concrete Real-`Mem 64` 9-Region Heap Inhabitation for Rooted Callbacks -/

private def witRcSortObj : LkHeapObj :=
  ⟨⟨2#32, 24#16, 1#8, 3#8⟩, 32, .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)⟩
private def witRcCvalObj (pSort : BitVec 64) : LkHeapObj :=
  ⟨⟨1#32, 32#16, 3#8, 0#8⟩, 32, .ctor [1#64, 1#64, pSort] []⟩
private def witRcAxValObj (pCval : BitVec 64) : LkHeapObj :=
  ⟨⟨1#32, 17#16, 1#8, 0#8⟩, 32, .ctor [pCval] [0]⟩
private def witRcAxDeclObj (pAxVal : BitVec 64) : LkHeapObj :=
  ⟨⟨1#32, 16#16, 1#8, 0#8⟩, 16, .ctor [pAxVal] []⟩

private def witRcAxCi : LkConstInfo := .axInfo ⟨⟨.anonymous, [], .sort .zero⟩, false⟩

private def witRcMvBlob : UnivModeVBlob :=
  { rslWpName := none, evalWpName := none, resOkHead := none,
    prodMkHead := some (.sort .zero), csWithinHead := none, csHead := none,
    pins := [⟨.anonymous, witRcAxCi, 0⟩] }

private theorem witRc_mvMeta : SfModeVBlobSafeMeta witRcMvBlob :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
   (fun e he => by
     dsimp only [witRcMvBlob] at he; injection he with h; subst h; decide)⟩

private theorem witRc_whnfCtx_bytes (wctx envP : BitVec 64) :
    ∃ mW : Mem 64,
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#32 0#32 0#32 0#32 0#64 0#64 mW ∧
      region wctx 96 mW := by
  let b1 := bytes64 [envP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
  let b2 := bytesOf (t := i32) [0#32, 0#32, 0#32, 0#32]
  let b3 := bytes64 [0#64, 0#64]
  have hb1 : b1.length = 64 := by simp [b1, bytes64_length]
  have hb2 : b2.length = 16 := by simp [b2, bytesOf, Ty.bytes, Ty.size]
  have hb3 : b3.length = 16 := by simp [b3, bytes64_length]
  have h1 : (cell64 wctx envP ⋆ cell64 (wctx + 8#64) 0#64 ⋆ cell64 (wctx + 16#64) 0#64 ⋆
      cell64 (wctx + 24#64) 0#64 ⋆ cell64 (wctx + 32#64) 0#64 ⋆ cell64 (wctx + 40#64) 0#64 ⋆
      cell64 (wctx + 48#64) 0#64 ⋆ cell64 (wctx + 56#64) 0#64) (b1.At wctx) := by
    have h := array64_bytes wctx [envP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
  have h2 : (cell (t := i32) (wctx + 64#64) 0#32 ⋆ cell (t := i32) (wctx + 68#64) 0#32 ⋆
      cell (t := i32) (wctx + 72#64) 0#32 ⋆ cell (t := i32) (wctx + 76#64) 0#32)
      (b2.At (wctx + 64#64)) := by
    have h := array_bytes (t := i32) (wctx + 64#64) [0#32, 0#32, 0#32, 0#32]
      (by simp [Ty.bytes, Ty.size])
    rw [array_cons, array_cons, array_cons, array_cons, array_nil, sep_emp] at h
    change (cell (t := i32) (wctx + 64#64) 0#32 ⋆ (cell (t := i32) (wctx + 64#64 + 4#64) 0#32 ⋆
      (cell (t := i32) (wctx + 64#64 + 4#64 + 4#64) 0#32 ⋆
       cell (t := i32) (wctx + 64#64 + 4#64 + 4#64 + 4#64) 0#32))) _ at h
    rw [show wctx + 64#64 + 4#64 = wctx + 68#64 by rw [BitVec.add_assoc]; rfl,
      show wctx + 68#64 + 4#64 = wctx + 72#64 by rw [BitVec.add_assoc]; rfl,
      show wctx + 72#64 + 4#64 = wctx + 76#64 by rw [BitVec.add_assoc]; rfl] at h
    fperm h
  have h3 : (cell64 (wctx + 80#64) 0#64 ⋆ cell64 (wctx + 88#64) 0#64) (b3.At (wctx + 80#64)) := by
    have h := array64_bytes (wctx + 80#64) [0#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
  have hSp12 := Mem.At_append_sep b1 b2 wctx (by omega)
  have hSpAll := Mem.At_append_sep (b1 ++ b2) b3 wctx (by simp [hb1, hb2, hb3])
  rw [hb1] at hSp12; rw [show (b1 ++ b2).length = 80 by simp [hb1, hb2]] at hSpAll
  have hComb : (bytes wctx b1 ⋆ bytes (wctx + 64#64) b2 ⋆ bytes (wctx + 80#64) b3)
      (((b1 ++ b2) ++ b3).At wctx) := by
    have h0 : bytes wctx ((b1 ++ b2) ++ b3) (((b1 ++ b2) ++ b3).At wctx) := rfl
    unfold bytes at h0 ⊢; rwa [hSpAll, hSp12] at h0
  have s1 := sep_mono (P := bytes wctx b1) (fun _ hx => hx ▸ h1) (by fperm hComb)
  have s2 := sep_mono (P := bytes (wctx + 64#64) b2) (fun _ hx => hx ▸ h2) (by fperm s1)
  have s3 := sep_mono (P := bytes (wctx + 80#64) b3) (fun _ hx => hx ▸ h3) (by fperm s2)
  refine ⟨((b1 ++ b2) ++ b3).At wctx, ?_, ⟨(b1 ++ b2) ++ b3, by simp [hb1, hb2, hb3], rfl⟩⟩
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; fperm s3

private theorem witRc_trig_bytes (trig : BitVec 64) :
    ∃ mT : Mem 64,
      lkSfWpTriggerMem trig 0#32 0#32 0#64 0#64 0#64 0#64 0#64 mT ∧ region trig 48 mT := by
  let b1 := bytesOf (t := i32) [0#32, 0#32]
  let b2 := bytes64 [0#64, 0#64, 0#64, 0#64, 0#64]
  have hb1 : b1.length = 8 := by simp [b1, bytesOf, Ty.bytes, Ty.size]
  have hb2 : b2.length = 40 := by simp [b2, bytes64_length]
  have h1 : (cell (t := i32) trig 0#32 ⋆ cell (t := i32) (trig + 4#64) 0#32) (b1.At trig) := by
    have h := array_bytes (t := i32) trig [0#32, 0#32] (by simp [Ty.bytes, Ty.size])
    rw [array_cons, array_cons, array_nil, sep_emp] at h
    exact h
  have h2 : (cell64 (trig + 8#64) 0#64 ⋆ cell64 (trig + 16#64) 0#64 ⋆
      cell64 (trig + 24#64) 0#64 ⋆ cell64 (trig + 32#64) 0#64 ⋆
      cell64 (trig + 40#64) 0#64) (b2.At (trig + 8#64)) := by
    have h := array64_bytes (trig + 8#64) [0#64, 0#64, 0#64, 0#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
  have hSp := Mem.At_append_sep b1 b2 trig (by omega)
  rw [hb1] at hSp
  have hComb : (bytes trig b1 ⋆ bytes (trig + 8#64) b2) ((b1 ++ b2).At trig) := by
    have h0 : bytes trig (b1 ++ b2) ((b1 ++ b2).At trig) := rfl
    unfold bytes at h0 ⊢; rwa [hSp] at h0
  have s1 := sep_mono (P := bytes trig b1) (fun _ hx => hx ▸ h1) (by fperm hComb)
  have s2 := sep_mono (P := bytes (trig + 8#64) b2) (fun _ hx => hx ▸ h2) (by fperm s1)
  refine ⟨(b1 ++ b2).At trig, ?_, ⟨b1 ++ b2, by simp [hb1, hb2], rfl⟩⟩
  unfold lkSfWpTriggerMem; fperm s2

private theorem witRc_hookCfg_bytes (p rsl ev pins np : BitVec 64) :
    ∃ mC : Mem 64, lkSfHookCfgMem p rsl ev pins np mC ∧ region p 32 mC := by
  let ws := [rsl, ev, pins, np]
  have h := array64_bytes p ws (by simp [ws])
  simp only [ws, array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
  exact ⟨(bytes64 ws).At p, by unfold lkSfHookCfgMem; fperm h,
    ⟨bytes64 ws, by simp [bytes64_length, ws], rfl⟩⟩

private theorem witRc_modeVCtx_bytes (p blk hkCfg trig roH pm cw cs pExec : BitVec 64) :
    ∃ mC : Mem 64,
      lkSfModeVCtxMem p blk hkCfg trig roH pm cw cs pExec 0#64 0#64 0#64 0#64 0#64 mC ∧
      region p 104 mC := by
  let ws := [blk, hkCfg, trig, roH, pm, cw, cs, pExec, 0#64, 0#64, 0#64, 0#64, 0#64]
  have h := array64_bytes p ws (by simp [ws])
  simp only [ws, array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
  exact ⟨(bytes64 ws).At p, by unfold lkSfModeVCtxMem; fperm h,
    ⟨bytes64 ws, by simp [bytes64_length, ws], rfl⟩⟩

private theorem witRc_nbCtx_bytes
    (p blk pins np tbl nEnt trBuf singH sbaH zbaH u64H : BitVec 64) :
    ∃ mC : Mem 64,
      lkSfNativeBinCtxMem p blk pins np tbl nEnt trBuf singH sbaH zbaH u64H 0#64 0#64 0#64 mC ∧
      region p 104 mC := by
  let ws := [blk, pins, np, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, 0#64, 0#64, 0#64]
  have h := array64_bytes p ws (by simp [ws])
  simp only [ws, array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
  exact ⟨(bytes64 ws).At p, by unfold lkSfNativeBinCtxMem; fperm h,
    ⟨bytes64 ws, by simp [bytes64_length, ws], rfl⟩⟩

private theorem witRc_nbTbl1_bytes (tbl trigPtr : BitVec 64) :
    ∃ mT : Mem 64,
      SfNativeBinTableMem witRcRo [bvSolveVerifiedBin] tbl mT ∧ region tbl 40 mT := by
  let ent : NativeBinEntryVal :=
    ⟨trigPtr, 0#64, witRcBvFnPtr, BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap, 0#64⟩
  let ws := [ent.trigPtr, ent.trigLen, ent.fnPtr, ent.maxWork, ent.outLen]
  have h := array64_bytes tbl ws (by simp [ws])
  simp only [ws, array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
  have hEnt : lkSfNativeBinEntryMem tbl ent ((bytes64 ws).At tbl) := by
    unfold lkSfNativeBinEntryMem; fperm h
  refine ⟨(bytes64 ws).At tbl, ⟨by decide, [(ent, [])], rfl, fun i hi _ => ?_, ?_⟩,
    ⟨bytes64 ws, by simp [bytes64_length, ws], rfl⟩⟩
  · have hi0 : i = 0 := by simp at hi; exact hi
    subst hi0; exact ⟨rfl, rfl, rfl, rfl, by simp [ent]⟩
  · have hEmp : (bytes trigPtr [] : Mem 64 → Prop) = emp := by
      unfold bytes; exact (eq_nil_At trigPtr).symm
    simp only [List.map, lkSfNativeBinTableMem, SfNativeBinTrigsMem, sep_emp]
    rw [hEmp, sep_emp]; exact hEnt

private theorem witRc_pin1_bytes (p nm ci : BitVec 64) :
    ∃ mP : Mem 64,
      univPinArrayMem p [(nm, ci, 0#32, 0#32, 0#64)] mP ∧ region p 32 mP := by
  let b1 := bytes64 [nm, ci]
  let b2 := bytesOf (t := i32) [0#32, 0#32]
  let b3 := bytes64 [0#64]
  have hb1 : b1.length = 16 := by simp [b1, bytes64_length]
  have hb2 : b2.length = 8 := by simp [b2, bytesOf, Ty.bytes, Ty.size]
  have hb3 : b3.length = 8 := by simp [b3, bytes64_length]
  have h1 : (cell64 p nm ⋆ cell64 (p + 8#64) ci) (b1.At p) := by
    have h := array64_bytes p [nm, ci] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
  have h2 : (cell (t := i32) (p + 16#64) 0#32 ⋆ cell (t := i32) (p + 20#64) 0#32)
      (b2.At (p + 16#64)) := by
    have h := array_bytes (t := i32) (p + 16#64) [0#32, 0#32] (by simp [Ty.bytes, Ty.size])
    rw [array_cons, array_cons, array_nil, sep_emp] at h
    change (cell (t := i32) (p + 16#64) 0#32 ⋆ cell (t := i32) (p + 16#64 + 4#64) 0#32) _ at h
    rw [show p + 16#64 + 4#64 = p + 20#64 by rw [BitVec.add_assoc]; rfl] at h; exact h
  have h3 : cell64 (p + 24#64) 0#64 (b3.At (p + 24#64)) := by
    have h := array64_bytes (p + 24#64) [0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp] at h; exact h
  have hSp12 := Mem.At_append_sep b1 b2 p (by omega)
  have hSpAll := Mem.At_append_sep (b1 ++ b2) b3 p (by simp [hb1, hb2, hb3])
  rw [hb1] at hSp12; rw [show (b1 ++ b2).length = 24 by simp [hb1, hb2]] at hSpAll
  have hComb : (bytes p b1 ⋆ bytes (p + 16#64) b2 ⋆ bytes (p + 24#64) b3)
      (((b1 ++ b2) ++ b3).At p) := by
    have h0 : bytes p ((b1 ++ b2) ++ b3) (((b1 ++ b2) ++ b3).At p) := rfl
    unfold bytes at h0 ⊢; rwa [hSpAll, hSp12] at h0
  have s1 := sep_mono (P := bytes p b1) (fun _ hx => hx ▸ h1) (by fperm hComb)
  have s2 := sep_mono (P := bytes (p + 16#64) b2) (fun _ hx => hx ▸ h2) (by fperm s1)
  have s3 := sep_mono (P := bytes (p + 24#64) b3) (fun _ hx => hx ▸ h3) (by fperm s2)
  refine ⟨((b1 ++ b2) ++ b3).At p, ?_, ⟨(b1 ++ b2) ++ b3, by simp [hb1, hb2, hb3], rfl⟩⟩
  simp only [univPinArrayMem, univPinEntryMem, sep_emp]; framecalc using s3

private theorem witRc_empty_env_mem_eq (st : DecodeSt) (envRaw : BitVec 64) :
    LkDecodeEnvData.empty.mem st envRaw =
      lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 := by
  funext m; apply propext
  unfold LkDecodeEnvData.mem LkDecodeEnvData.empty
  simp only [↓reduceIte, true_and]

private theorem witRc_region_split {a : BitVec 64} {n1 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : n1 + n2 ≤ 2 ^ 64) (hm : (region a (n1 + n2) ⋆ R) m) :
    (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆ R) m := by
  rw [region_split hfit] at hm; framecalc using hm

private theorem witRc_mvTcInv_init (st : DecodeSt) (blk : BitVec 64) (hblk : blk ≠ 0#64) :
    UnivSafeAddIndGlueBase.sfSafeMvTcInv st blk 0#64 (LkDecodeTcStateData.init 1#64 0#64) :=
  ⟨hblk, by decide, ⟨.anonymous, by decide, rfl⟩, fun _ => rfl,
   UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty st,
   UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty st,
   UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty st,
   UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty st,
   UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty st,
   UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_empty st,
   UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_empty st⟩

private theorem witRc_build_zone
    {pDs pMut pSort pCval pAxVal pAxDecl pSlots : BitVec 64}
    {regs : List RegionEntry} {dsRest : List (BitVec 64)}
    (hDs0 : pDs ≠ 0#64) (hdsLen : dsRest.length = 16)
    (hSort0 : pSort ≠ 0#64) (hSortAl : pSort.toNat % 16 = 0)
    (hSortNs : isTaggedScalar pSort = false)
    (hCv0 : pCval ≠ 0#64) (hCvAl : pCval.toNat % 16 = 0) (hCvNs : isTaggedScalar pCval = false)
    (hAv0 : pAxVal ≠ 0#64) (hAvAl : pAxVal.toNat % 16 = 0) (hAvNs : isTaggedScalar pAxVal = false)
    (hAd0 : pAxDecl ≠ 0#64) (hAdAl : pAxDecl.toNat % 16 = 0)
    (hAdNs : isTaggedScalar pAxDecl = false)
    (hnd7 : [pDs, pMut, pSort, pCval, pAxVal, pAxDecl, pSlots].Nodup) :
    let H : LkHeapMap := fun q =>
      if q = pSort then some witRcSortObj
      else if q = pCval then some (witRcCvalObj pSort)
      else if q = pAxVal then some (witRcAxValObj pCval)
      else if q = pAxDecl then some (witRcAxDeclObj pAxVal)
      else none
    let raw : RawMap := (AllocMap.empty.insert pMut 16).insert pSlots 512
    let live : AllocMap :=
      ((((((AllocMap.empty.insert pDs 128).insert pMut 16).insert pSort 32).insert pCval 32).insert
        pAxVal 32).insert pAxDecl 16).insert pSlots 512
    let rm : LkRtMeta := ⟨pDs, 0, 16, 4, 0, 0⟩
    let addrs : List (BitVec 64) := [pSort, pCval, pAxVal, pAxDecl]
    ∃ w : LkDecodeZoneData witRt H LkHeapMap.empty [] raw 0 AllocMap.empty,
      w.regs = regs ∧ w.live = live ∧ w.rm = rm ∧ w.addrs = addrs ∧ w.dsRest = dsRest ∧
      w.dsCapBytes = 128 := by
  intro H raw live rm addrs
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd7
  have ⟨⟨hDsM, hDsS, hDsC, hDsAv, hDsAd, hDsSl⟩, ⟨hMS, hMC, hMAv, hMAd, hMSl⟩,
    ⟨hSC, hSAv, hSAd, hSSl⟩, ⟨hCAv, hCAd, hCSl⟩, ⟨hAvAd, hAvSl⟩, hAdSl⟩ := hnd7
  have hAddrsNd : addrs.Nodup := by
    simp only [addrs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hSC, hSAv, hSAd⟩, ⟨hCAv, hCAd⟩, hAvAd⟩
  have hLiveLook : live pDs = some 128 ∧ live pMut = some 16 ∧ live pSort = some 32 ∧
      live pCval = some 32 ∧ live pAxVal = some 32 ∧ live pAxDecl = some 16 ∧
      live pSlots = some 512 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [live, AllocMap.insert, hDsM, hDsS, hDsC, hDsAv, hDsAd, hDsSl]
    · simp [live, AllocMap.insert, hMS, hMC, hMAv, hMAd, hMSl]
    · simp [live, AllocMap.insert, hSC, hSAv, hSAd, hSSl]
    · simp [live, AllocMap.insert, hCAv, hCAd, hCSl]
    · simp [live, AllocMap.insert, hAvAd, hAvSl]
    · simp [live, AllocMap.insert, hAdSl]
    · simp only [live, AllocMap.insert, ↓reduceIte]
  refine ⟨
    { regs := regs, live := live, rm := rm, addrs := addrs, dsRest := dsRest, dsCapBytes := 128
      nd := hAddrsNd, qnd := List.nodup_nil
      disjHQ := fun _ => Or.inr rfl
      domH := fun p => by
        dsimp only [H, addrs]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases h1 : p = pSort; · subst h1; simp
        by_cases h2 : p = pCval; · subst h2; simp [h1]
        by_cases h3 : p = pAxVal; · subst h3; simp [h1, h2]
        by_cases h4 : p = pAxDecl; · subst h4; simp [h1, h2, h3]
        simp [h1, h2, h3, h4]
      domQ := fun _ => by simp [LkHeapMap.empty]
      delLen := rfl, delLe := by dsimp [rm]; decide, liveObjs := rfl
      cap0 := fun h => by cases h
      capPos := fun _ => ⟨hDs0, hLiveLook.1, by dsimp [rm]; decide, by decide,
        by simp [hdsLen, rm]⟩
      rawInLive := fun p c hp => by
        dsimp only [raw, AllocMap.insert, AllocMap.empty] at hp
        split at hp
        · rename_i heq; subst heq; cases hp; exact hLiveLook.2.2.2.2.2.2
        · split at hp
          · rename_i heq; subst heq; cases hp; exact hLiveLook.2.1
          · cases hp
      popInLive := fun _ _ h => by cases h
      rawDisj := fun p c hp => by
        dsimp only [raw, AllocMap.insert, AllocMap.empty] at hp
        split at hp
        · rename_i heq; subst heq
          refine ⟨by dsimp only [H]; simp [Ne.symm hSSl, Ne.symm hCSl, Ne.symm hAvSl,
              Ne.symm hAdSl],
            rfl, fun _ => Ne.symm hDsSl, fun q o lc hq => by
              rcases hq with hq | hq
              · dsimp only [H] at hq
                repeat (split at hq; · (cases hq; intro h; cases h))
                cases hq
              · cases hq⟩
        · split at hp
          · rename_i heq; subst heq
            refine ⟨by dsimp only [H]; simp [hMS, hMC, hMAv, hMAd],
              rfl, fun _ => Ne.symm hDsM, fun q o lc hq => by
                rcases hq with hq | hq
                · dsimp only [H] at hq
                  repeat (split at hq; · (cases hq; intro h; cases h))
                  cases hq
                · cases hq⟩
          · cases hp
      rawDisjPop := fun _ _ _ => rfl
      objWf := fun p o ho => by
        rcases ho with ho | ho
        · dsimp only [H] at ho
          split at ho
          · rename_i h; subst h; cases ho
            dsimp only [witRcSortObj]
            refine ⟨hSort0, hSortNs, hSortAl, by decide, hLiveLook.2.2.1,
              ⟨by decide, by decide, by decide, by decide, by decide⟩,
              fun _ _ hp => by cases hp; exact ⟨by decide, by decide⟩,
              fun _ _ hp => by cases hp⟩
          split at ho
          · rename_i h; subst h; cases ho
            dsimp only [witRcCvalObj]
            refine ⟨hCv0, hCvNs, hCvAl, by decide, hLiveLook.2.2.2.1,
              ⟨by decide, by simp, by simp; decide, by simp, by decide⟩,
              fun _ _ hp => by cases hp; exact ⟨by simp, by dsimp; decide⟩,
              fun _ _ hp => by cases hp⟩
          split at ho
          · rename_i h; subst h; cases ho
            dsimp only [witRcAxValObj]
            refine ⟨hAv0, hAvNs, hAvAl, by decide, hLiveLook.2.2.2.2.1,
              ⟨by decide, by simp, by simp; decide, by simp, by decide⟩,
              fun _ _ hp => by cases hp; exact ⟨by simp, by dsimp; decide⟩,
              fun _ _ hp => by cases hp⟩
          split at ho
          · rename_i h; subst h; cases ho
            dsimp only [witRcAxDeclObj]
            refine ⟨hAd0, hAdNs, hAdAl, by decide, hLiveLook.2.2.2.2.2.1,
              ⟨by decide, by simp, by simp; decide, by simp, by decide⟩,
              fun _ _ hp => by cases hp; exact ⟨by simp, by dsimp; decide⟩,
              fun _ _ hp => by cases hp⟩
          cases ho
        · cases ho
      mpzWf := fun _ _ _ _ _ _ _ ho hpay => by
        rcases ho with ho | ho
        · dsimp only [H] at ho
          repeat (split at ho; · (cases ho; cases hpay))
          cases ho
        · cases ho
      liveDom := fun p => by
        dsimp only [live, addrs, rm, raw, AllocMap.insert, AllocMap.empty]
        simp only [List.mem_cons, List.not_mem_nil, or_false, show (0 : Nat) < 16 by decide,
          true_and]
        constructor
        · rintro ⟨c, hc⟩
          by_cases h7 : p = pSlots; · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨512, by simp [h7]⟩)))
          simp only [h7, ↓reduceIte] at hc
          by_cases h6 : p = pAxDecl; · exact Or.inl (Or.inr (Or.inr (Or.inr h6)))
          simp only [h6, ↓reduceIte] at hc
          by_cases h5 : p = pAxVal; · exact Or.inl (Or.inr (Or.inr (Or.inl h5)))
          simp only [h5, ↓reduceIte] at hc
          by_cases h4 : p = pCval; · exact Or.inl (Or.inr (Or.inl h4))
          simp only [h4, ↓reduceIte] at hc
          by_cases h3 : p = pSort; · exact Or.inl (Or.inl h3)
          simp only [h3, ↓reduceIte] at hc
          by_cases h2 : p = pMut
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨16, by simp [h2, hMSl]⟩)))
          simp only [h2, ↓reduceIte] at hc
          by_cases h1 : p = pDs; · exact Or.inr (Or.inr (Or.inl h1))
          simp only [h1, ↓reduceIte] at hc; cases hc
        · rintro (hA | hQ | hDs | ⟨c, hc⟩ | ⟨_, hp⟩ | ⟨q, o, _, hq, hmpz⟩)
          · rcases hA with rfl | rfl | rfl | rfl
            · exact ⟨32, hLiveLook.2.2.1⟩
            · exact ⟨32, hLiveLook.2.2.2.1⟩
            · exact ⟨32, hLiveLook.2.2.2.2.1⟩
            · exact ⟨16, hLiveLook.2.2.2.2.2.1⟩
          · cases hQ
          · subst hDs; exact ⟨128, hLiveLook.1⟩
          · split at hc
            · rename_i heq; subst heq; exact ⟨512, hLiveLook.2.2.2.2.2.2⟩
            · split at hc
              · rename_i heq; subst heq; exact ⟨16, hLiveLook.2.1⟩
              · cases hc
          · cases hp
          · rcases hq with hq | hq
            · dsimp only [H] at hq
              repeat (split at hq; · (cases hq; cases hmpz))
              cases hq
            · cases hq },
    rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem witRc_base_state :
    ∃ (pSort pAxDecl pMut pSlots : BitVec 64) (st : DecodeSt) (m : Mem 64),
      let roots := bagAdd (bagSingle pSort) (bagAdd (bagSingle pAxDecl) (bagSingle 1#64))
      let td := LkDecodeTcStateData.init 1#64 0#64
      pSort ≠ 0#64 ∧ isTaggedScalar pSort = false ∧ (pSort &&& 1#64) = 0#64 ∧
      pAxDecl ≠ 0#64 ∧ pMut ≠ 0#64 ∧ pSlots ≠ 0#64 ∧
      pSlots.toNat + 512 < 2 ^ 64 ∧ pSlots.toNat < 0x200000 ∧
      lkDecodeModel.den st pSort (.expr (.sort .zero)) ∧
      lkDecodeModel.denCinfo st pAxDecl witRcAxCi ∧
      ModeVBlobDen lkDecodeModel st 0#64 0#64 0#64 pSort 0#64 0#64
        [(1#64, pAxDecl, 0#32, 0#32, 0#64)] witRcMvBlob ∧
      SfModeVRootsIn 0#64 0#64 0#64 pSort 0#64 0#64 [(1#64, pAxDecl, 0#32, 0#32, 0#64)] roots ∧
      (∃ R : Mem 64 → Prop, (LeanObjHdr.bytesRep.atPtr pSort witRcSortObj.hdr ⋆ R) m) ∧
      (lkDecodeModel.inv witRt st (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots)) ⋆
       LkDecodeEnvData.empty.mem st witEnvRaw ⋆
       region witStRaw 216 ⋆ region pMut 16 ⋆ region pSlots 512) m := by
  obtain ⟨pDs, pMut, pSort, pCval, pAxVal, pAxDecl, pSlots, regs, m0,
    hDs0, _, _, _, hMut0, _, _, _,
    hSort0, hSortAl, hSortNs, _, hCv0, hCvAl, hCvNs, _,
    hAv0, hAvAl, hAvNs, _, hAd0, hAdAl, hAdNs, _,
    hSl0, _, hSlNw, hSlLt, hnd7, _, _, hm0⟩ := wit_base_9reg_heap
  have hnd7' := hnd7
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd7'
  have ⟨_, _, ⟨hSC, hSAv, hSAd, _⟩, ⟨hCAv, hCAd, _⟩, ⟨hAvAd, _⟩, _⟩ := hnd7'
  let H : LkHeapMap := fun q =>
    if q = pSort then some witRcSortObj
    else if q = pCval then some (witRcCvalObj pSort)
    else if q = pAxVal then some (witRcAxValObj pCval)
    else if q = pAxDecl then some (witRcAxDeclObj pAxVal)
    else none
  let raw : RawMap := (AllocMap.empty.insert pMut 16).insert pSlots 512
  let st : DecodeSt := (H, raw)
  let live : AllocMap :=
    ((((((AllocMap.empty.insert pDs 128).insert pMut 16).insert pSort 32).insert pCval 32).insert
      pAxVal 32).insert pAxDecl 16).insert pSlots 512
  let rm : LkRtMeta := ⟨pDs, 0, 16, 4, 0, 0⟩
  let addrs : List (BitVec 64) := [pSort, pCval, pAxVal, pAxDecl]
  obtain ⟨mRm, hmRm, hRegRm⟩ := rtMeta_mem_bytes_w witRt rm
  obtain ⟨m1, hm1⟩ := region_replace_w (by fperm hm0) mRm hmRm hRegRm
  obtain ⟨mE, hmE, hRegE⟩ :=
    envStruct_mem_bytes_w witEnvRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64
  obtain ⟨m2, hm2⟩ := region_replace_w (by fperm hm1) mE hmE hRegE
  obtain ⟨mSort, hmSort, hRegSort⟩ := ctorObj_mem_bytes_w (p := pSort) (hdr := witRcSortObj.hdr)
    (cap := 32) (objs := [1#64]) (sc := scalarToBytes i64 (LkExpr.sort .zero).data)
    (by decide) (by decide)
  obtain ⟨m3, hm3⟩ := region_replace_w (by fperm hm2) mSort hmSort hRegSort
  obtain ⟨mCv, hmCv, hRegCv⟩ := ctorObj_mem_bytes_w (p := pCval) (hdr := (witRcCvalObj pSort).hdr)
    (cap := 32) (objs := [1#64, 1#64, pSort]) (sc := []) (by simp) (by decide)
  obtain ⟨m4, hm4⟩ := region_replace_w (by fperm hm3) mCv hmCv hRegCv
  obtain ⟨mAv, hmAv, hRegAv⟩ := ctorObj_mem_bytes_w (p := pAxVal)
    (hdr := (witRcAxValObj pCval).hdr) (cap := 32) (objs := [pCval]) (sc := [0])
    (by simp) (by decide)
  obtain ⟨m5, hm5⟩ := region_replace_w (by fperm hm4) mAv hmAv hRegAv
  obtain ⟨mAd, hmAd, hRegAd⟩ := ctorObj_mem_bytes_w (p := pAxDecl)
    (hdr := (witRcAxDeclObj pAxVal).hdr) (cap := 16) (objs := [pAxVal]) (sc := [])
    (by simp) (by decide)
  obtain ⟨m6, hm6⟩ := region_replace_w (by fperm hm5) mAd hmAd hRegAd
  obtain ⟨mDs, mRest6, hu6, hd6, hDsReg, hRest6⟩ := sep_iff.mp (by fperm hm6 :
    (region pDs 128 ⋆
      (MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt rm ⋆
       witRcSortObj.atPtr pSort ⋆ (witRcCvalObj pSort).atPtr pCval ⋆
       (witRcAxValObj pCval).atPtr pAxVal ⋆ (witRcAxDeclObj pAxVal).atPtr pAxDecl ⋆
       lkEnvFullMem witEnvRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
       region witStRaw 216 ⋆ region pMut 16 ⋆ region pSlots 512)) m6)
  obtain ⟨dsRest, hdsLen, hdsArr⟩ := region_to_array64 16 (by decide) hDsReg
  have hDelMem : lkDelStackMem rm [] dsRest 128 mDs := by
    unfold lkDelStackMem; rw [ite_eq_right (by decide : (16 : Nat) ≠ 0)]
    simp only [List.nil_append]
    rw [show (128 - 16 * 8 : Nat) = 0 from rfl, region_zero, sep_emp]; exact hdsArr
  have hm7 := sep_iff.mpr ⟨mDs, mRest6, hu6, hd6, hDelMem, hRest6⟩
  have hHSort : H pSort = some witRcSortObj := by simp [H]
  have hHCv : H pCval = some (witRcCvalObj pSort) := by simp [H, Ne.symm hSC]
  have hHAv : H pAxVal = some (witRcAxValObj pCval) := by simp [H, Ne.symm hSAv, Ne.symm hCAv]
  have hHAd : H pAxDecl = some (witRcAxDeclObj pAxVal) := by
    simp [H, Ne.symm hSAd, Ne.symm hCAd, Ne.symm hAvAd]
  have hObjsEq : lkHeapObjsMem H addrs =
      (witRcSortObj.atPtr pSort ⋆ (witRcCvalObj pSort).atPtr pCval ⋆
       (witRcAxValObj pCval).atPtr pAxVal ⋆ (witRcAxDeclObj pAxVal).atPtr pAxDecl) := by
    dsimp only [addrs, lkHeapObjsMem]
    rw [hHSort, hHCv, hHAv, hHAd, sep_emp]
    funext mx; apply propext; exact ⟨fun h => by fperm h, fun h => by fperm h⟩
  obtain ⟨w, hwRegs, hwLive, hwRm, hwAddrs, hwDsRest, hwDsCap⟩ :=
    witRc_build_zone (regs := regs) hDs0 hdsLen hSort0 hSortAl hSortNs
      hCv0 hCvAl hCvNs hAv0 hAvAl hAvNs hAd0 hAdAl hAdNs hnd7
  let roots := bagAdd (bagSingle pSort) (bagAdd (bagSingle pAxDecl) (bagSingle 1#64))
  let td := LkDecodeTcStateData.init 1#64 0#64
  have hDenSort : LiveExprIn st.1 pSort (.sort .zero) :=
    ⟨1#64, ⟨hSort0, hSortNs, Or.inl ⟨witRcSortObj, hHSort, rfl, rfl, rfl⟩⟩, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hDenCval : (LkConstantVal.mk .anonymous [] (.sort .zero)).Realizes
      st.1 LkPersistMap.empty pCval :=
    ⟨1#64, 1#64, pSort, ⟨hCv0, hCvNs, Or.inl ⟨witRcCvalObj pSort, hHCv, rfl, rfl, rfl⟩⟩,
      rfl, rfl, hDenSort⟩
  have hDenAxVal : (LkAxiomVal.mk ⟨.anonymous, [], .sort .zero⟩ false).Realizes
      st.1 LkPersistMap.empty pAxVal :=
    ⟨pCval, ⟨hAv0, hAvNs, Or.inl ⟨witRcAxValObj pCval, hHAv, rfl, rfl, rfl⟩⟩, hDenCval⟩
  have hDenAxCi : LiveCInfoIn st.1 pAxDecl witRcAxCi :=
    ⟨pAxVal, ⟨hAd0, hAdNs, Or.inl ⟨witRcAxDeclObj pAxVal, hHAd, rfl, rfl, rfl⟩⟩, hDenAxVal⟩
  have hNoDang : LkDecodeNoDangling st.1 := by
    intro p o hp c hc; dsimp only [st, H] at hp
    split at hp
    · cases hp; simp [witRcSortObj, LkObjPayload.children] at hc; subst hc
      exact Or.inr (Or.inl (by decide))
    split at hp
    · cases hp; simp [witRcCvalObj, LkObjPayload.children] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨witRcSortObj, hHSort⟩)
    split at hp
    · cases hp; simp [witRcAxValObj, LkObjPayload.children] at hc; subst hc
      exact Or.inr (Or.inr ⟨witRcCvalObj pSort, hHCv⟩)
    split at hp
    · cases hp; simp [witRcAxDeclObj, LkObjPayload.children] at hc; subst hc
      exact Or.inr (Or.inr ⟨witRcAxValObj pCval, hHAv⟩)
    cases hp
  have hTdBag : td.bag = bagSingle 1#64 := LkDecodeTcStateData.init_bag _ _
  have h1Ne : pSort ≠ 1#64 ∧ pCval ≠ 1#64 ∧ pAxVal ≠ 1#64 ∧ pAxDecl ≠ 1#64 :=
    ⟨fun h => by rw [h] at hSortNs; simp [isTaggedScalar] at hSortNs,
     fun h => by rw [h] at hCvNs; simp [isTaggedScalar] at hCvNs,
     fun h => by rw [h] at hAvNs; simp [isTaggedScalar] at hAvNs,
     fun h => by rw [h] at hAdNs; simp [isTaggedScalar] at hAdNs⟩
  have hEmptyBag : LkDecodeEnvData.empty.bag = bagEmpty := rfl
  have hLiveRoots : ∀ q, 0 < bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots) q →
      LkDecodeLiveAt st.1 q := by
    intro q hq
    rw [hEmptyBag, bagAdd_empty_left, hTdBag] at hq
    dsimp only [roots, bagAdd, bagSingle] at hq
    by_cases h1 : q = 1#64; · subst h1; exact Or.inr (Or.inl (by decide))
    by_cases hs : q = pSort; · subst hs; exact Or.inr (Or.inr ⟨witRcSortObj, hHSort⟩)
    by_cases ha : q = pAxDecl; · subst ha; exact Or.inr (Or.inr ⟨witRcAxDeclObj pAxVal, hHAd⟩)
    simp [h1, hs, ha] at hq
  have hRcCons : LkDecodeRcCons st.1 addrs
      (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots)) := by
    intro p o hp
    have hIn : ∀ q, internalRefsAux st.1 q addrs =
        (if q = pSort then 1 else 0) + (if q = pCval then 1 else 0) +
        (if q = pAxVal then 1 else 0) + (if q = 1#64 then 3 else 0) := by
      intro q
      simp only [internalRefsAux, addrs, st, hHSort, hHCv, hHAv, hHAd,
        witRcSortObj, witRcCvalObj, witRcAxValObj, witRcAxDeclObj, LkObjPayload.children, countPtr]
      have hf : ∀ a : BitVec 64, (if a = q then (1 : Nat) else 0) = if q == a then 1 else 0 :=
        fun a => by by_cases h : a = q <;> simp [h, Ne.symm]
      have hg : ∀ a : BitVec 64, (if q = a then (1 : Nat) else 0) = if q == a then 1 else 0 :=
        fun a => by by_cases h : q = a <;> simp [h]
      have h3 : (if q = 1#64 then (3 : Nat) else 0) = if q == 1#64 then 3 else 0 := by
        by_cases h : q = 1#64 <;> simp [h]
      simp only [hf, hg, h3]
      cases (q == 1#64) <;> cases (q == pSort) <;> cases (q == pCval) <;> cases (q == pAxVal) <;>
        decide
    rw [hEmptyBag, bagAdd_empty_left, hTdBag]
    dsimp only [st, H] at hp
    split at hp
    · rename_i h; rw [h]; cases hp
      rw [hIn pSort]; dsimp only [roots, bagAdd, bagSingle, witRcSortObj]
      simp [h1Ne.1, hSC, hSAv, hSAd]
    split at hp
    · rename_i h; rw [h]; cases hp
      rw [hIn pCval]; dsimp only [roots, bagAdd, bagSingle, witRcCvalObj]
      simp [h1Ne.2.1, Ne.symm hSC, hCAv, hCAd]
    split at hp
    · rename_i h; rw [h]; cases hp
      rw [hIn pAxVal]; dsimp only [roots, bagAdd, bagSingle, witRcAxValObj]
      simp [h1Ne.2.2.1, Ne.symm hSAv, Ne.symm hCAv, hAvAd]
    split at hp
    · rename_i h; rw [h]; cases hp
      rw [hIn pAxDecl]; dsimp only [roots, bagAdd, bagSingle, witRcAxDeclObj]
      simp [h1Ne.2.2.2, Ne.symm hSAd, Ne.symm hCAd, Ne.symm hAvAd]
    cases hp
  have hInvEq : (w.mem ⋆
      (LkDecodeEnvData.empty.mem st witEnvRaw ⋆
       region witStRaw 216 ⋆ region pMut 16 ⋆ region pSlots 512)) m6 := by
    have hwMem : w.mem = (MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt rm ⋆
        lkDelStackMem rm [] dsRest 128 ⋆ lkHeapObjsMem H addrs ⋆
        lkHeapObjsMem LkHeapMap.empty []) := by
      unfold LkDecodeZoneData.mem; rw [hwRegs, hwLive, hwRm, hwAddrs, hwDsRest, hwDsCap]
    rw [hwMem, hObjsEq, witRc_empty_env_mem_eq]
    simp only [lkHeapObjsMem, sep_emp]
    framecalc using hm7
  have hInv : (lkDecodeModel.inv witRt st
      (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots)) ⋆
      LkDecodeEnvData.empty.mem st witEnvRaw ⋆
      region witStRaw 216 ⋆ region pMut 16 ⋆ region pSlots 512) m6 := by
    have h1 : (lkDecodeModel.inv witRt st
        (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots)) ⋆
        (LkDecodeEnvData.empty.mem st witEnvRaw ⋆
         region witStRaw 216 ⋆ region pMut 16 ⋆ region pSlots 512)) m6 :=
      sep_mono (P := w.mem)
        (P' := lkDecodeModel.inv witRt st (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots)))
        (fun _ hmW => ⟨w, hLiveRoots, hNoDang, fun p o hp => hwAddrs ▸ hRcCons p o hp, hmW⟩) hInvEq
    framecalc using h1
  have hBlob : ModeVBlobDen lkDecodeModel st 0#64 0#64 0#64 pSort 0#64 0#64
      [(1#64, pAxDecl, 0#32, 0#32, 0#64)] witRcMvBlob := by
    refine ⟨rfl, rfl, rfl, ⟨hSort0, ⟨hSort0, hDenSort⟩⟩, rfl, rfl, rfl, fun i hi1 hi2 => ?_⟩
    have hi0 : i = 0 := by simp at hi1; exact hi1
    subst hi0
    have h1Ne0 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    exact ⟨h1Ne0, hAd0, rfl, rfl, ⟨h1Ne0, rfl⟩, ⟨hAd0, hDenAxCi⟩, rfl⟩
  have hMvR : SfModeVRootsIn 0#64 0#64 0#64 pSort 0#64 0#64
      [(1#64, pAxDecl, 0#32, 0#32, 0#64)] roots := by
    intro q hq
    have h1Ne0 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    dsimp only [sfModeVRootsBag, List.map, bagOfOpt, bagOfPins, bagAdd, bagEmpty, bagSingle, roots]
      at hq ⊢
    rw [ite_eq_left rfl, ite_eq_right hSort0, ite_eq_right h1Ne0, ite_eq_right hAd0] at hq
    dsimp only [bagEmpty, bagSingle] at hq
    omega
  have hSortEv : (pSort &&& 1#64) = 0#64 := by
    unfold isTaggedScalar at hSortNs
    simp only [bne_eq_false_iff_eq] at hSortNs; exact hSortNs
  have hSortHdr : ∃ R : Mem 64 → Prop,
      (LeanObjHdr.bytesRep.atPtr pSort witRcSortObj.hdr ⋆ R) m6 := by
    have h0 : ∃ R0 : Mem 64 → Prop, (witRcSortObj.atPtr pSort ⋆ R0) m6 :=
      ⟨_, by framecalc using hm7⟩
    obtain ⟨R0, h0'⟩ := h0
    unfold LkHeapObj.atPtr at h0'; exact ⟨_, by framecalc using h0'⟩
  exact ⟨pSort, pAxDecl, pMut, pSlots, st, m6, hSort0, hSortNs, hSortEv, hAd0, hMut0, hSl0,
    hSlNw, hSlLt, ⟨hSort0, hDenSort⟩, ⟨hAd0, hDenAxCi⟩, hBlob, hMvR, hSortHdr, hInv⟩

public section

/-! ## 3. Headline `0`-Hyp (`isForall = false`) Concrete Real-`Mem 64` Witnesses -/

/-- **Witness 1 (`0` Hypotheses, `isForall = false`):**
unconditional Kissat `Qbe3WpSingleton` + `NativeBinAlignedSlabIndep` on concrete buffers
`(ByteArray.empty, ByteArray.empty, 4096)` via `bvSolve_universal_qbe3WpSingleton` and
`bvSolve_universal_alignedSlabIndep_uncond`! -/
theorem wit_bvSolve_universal_qbe3WpSingleton_zero_hyp :
    Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      ByteArray.empty ByteArray.empty (zeroByteArray 4096) ∧
    ∃ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 4096 rc :=
  have hfit : ByteArray.empty.size + ByteArray.empty.size + 4096 ≤ qbe3MaxBytes := by
    rw [ByteArray.size_empty]; decide
  ⟨bvSolve_universal_qbe3WpSingleton ByteArray.empty ByteArray.empty 4096 hfit,
   bvSolve_universal_alignedSlabIndep_uncond ByteArray.empty ByteArray.empty 4096 hfit⟩

/-- **Witness 2 (`0` Hypotheses, `isForall = false`):**
concrete real-`Mem 64` (`c0MultiHeapMod`) firing REAL compiled `lk_ro_recognize_wp_trigger` inside
`sfCanonΓL1 lkSfRtLiveMod RoState.empty` via `sfCanonΓL1_has_ro_recognize_wp_trigger_rooted` +
`lkRoRecognizeWpTrigger_mObj_rooted_total_safe` on live `e = pSort` (`0 < roots pSort`)! -/
theorem wit_roRecognizeWpTrigger_rooted_zero_hyp :
    ∃ (e trig : BitVec 64) (m : Mem 64),
      e ≠ 0#64 ∧ trig ≠ 0#64 ∧
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty) "lk_ro_recognize_wp_trigger"
        [i64, i64, i64, i64] [i32] (e, 0#64, 0#64, trig, ()) m
        (fun r m' => ∃ t0 t2 t3 t4 t5 t6 F,
          (lkSfWpTriggerMem trig t0 0#32 t2 t3 t4 t5 t6 ⋆ F) m' ∧
          (r.1 = 0#32 → t2 ≠ 0#64))
        (fun _ _ _ _ => False) := by
  obtain ⟨pSort, pAxDecl, pMut, pSlots, st, m0, hSort0, _, _, _, _, _, _, _, hDenSort, _, _, _, _,
    hm0⟩ := witRc_base_state
  let roots := bagAdd (bagSingle pSort) (bagAdd (bagSingle pAxDecl) (bagSingle 1#64))
  let td := LkDecodeTcStateData.init 1#64 0#64
  let Fbase : Mem 64 → Prop :=
    lkDecodeModel.inv witRt st (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots)) ⋆
    LkDecodeEnvData.empty.mem st witEnvRaw ⋆ region pMut 16 ⋆ region pSlots 512
  have hsp : (region witStRaw 48 ⋆ region (witStRaw + 48#64) 168 ⋆ Fbase) m0 := by
    have hs := region_split (a := witStRaw) (n1 := 48) (n2 := 168) (by decide)
    have h0 : (region witStRaw (48 + 168) ⋆ Fbase) m0 := by dsimp only [Fbase]; framecalc using hm0
    rw [hs] at h0; framecalc using h0
  obtain ⟨mTr, hmTr, hRegTr⟩ := witRc_trig_bytes witStRaw
  obtain ⟨m1, hm1⟩ := region_replace_w (m := m0) (F := region (witStRaw + 48#64) 168 ⋆ Fbase)
    (by framecalc using hsp) mTr hmTr hRegTr
  have hRoM : ∃ (mObj : Mem 64) (R : Mem 64 → Prop),
      LkDecodeObjsRo st.1 mObj ∧
      (Eq mObj ⋆ lkSfWpTriggerMem witStRaw 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆ R) m1 := by
    obtain ⟨_, mObj, hRo, _, _, _, hEq, _⟩ := lkDecodeInv_split_mObj (by
      dsimp only [Fbase] at hm1; framecalc using hm1 :
        (lkDecodeModel.inv witRt st (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots)) ⋆
          (lkSfWpTriggerMem witStRaw 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
           region (witStRaw + 48#64) 168 ⋆ LkDecodeEnvData.empty.mem st witEnvRaw ⋆
           region pMut 16 ⋆ region pSlots 512)) m1)
    exact ⟨mObj, _, hRo, by framecalc using hEq⟩
  obtain ⟨mObj, R, hRo, hmObj⟩ := hRoM
  have hR : HeapReach st.1 (fun q => 0 < roots q) pSort :=
    TwoZoneReach.root (bagAdd_pos_left (bagSingle_pos pSort))
  have hDep : roExprNamesDepthOk (lkExprToRo (.sort .zero)) := fun _ hnm => by
    simp [lkExprToRo, roExprConsts] at hnm
  refine ⟨pSort, witStRaw, m1, hSort0, by decide,
    sfCanonΓL1_has_ro_recognize_wp_trigger_rooted RoState.empty wit_lkSfRtLiveMod_nodup
      (pSort, 0#64, 0#64, witStRaw, ()) m1 _ _ ?_⟩
  refine lkRoRecognizeWpTrigger_mObj_rooted_total_safe (rslNm := .anonymous) (evNm := .anonymous)
    (by decide) hRo hDenSort hR hDep (Or.inl rfl) (Or.inl rfl) hmObj
    fun rc t0' t2' t3' t4' t5' t6' m' hrc hm' => ?_
  refine ⟨t0', t2', t3', t4', t5', t6', Eq mObj ⋆ R, by framecalc using hm', fun h0 => ?_⟩
  obtain ⟨_, _, _, hN2, _, _, _, _, _, _, _, _, _⟩ := hrc h0
  exact liveNatIn_ne_zero hN2 fun q o ho => by
    rcases hRo with ⟨_, _, _, owf, _, _⟩; exact (owf q o ho).1

/-- **Witness 3 (`0` Hypotheses, `isForall = false`):**
concrete real-`Mem 64` (`c0MultiHeapMod`) firing REAL compiled `lk_env_const_proof_fastpath` inside
`sfCanonΓL1 lkSfRtLiveMod RoState.empty` via `sfCanonΓL1_has_env_const_proof_fastpath_roSafe` with
MR 116's unconditional `lkExprEqualRoSafeSpec` ALREADY plugged in (`0` `lk_expr_equal` hyp!)! -/
theorem wit_envConstProofFastpath_roSafe_zero_hyp :
    ∃ (e : BitVec 64) (m : Mem 64),
      e ≠ 0#64 ∧
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty) "lk_env_const_proof_fastpath"
        [i64, i64, i64, i64, i64] [i32] (witRt, 0#64, witEnvRaw, e, e, ()) m
        (fun r m' => r.1 = 0#32 ∧ m' = m)
        (fun _ _ _ _ => False) := by
  obtain ⟨pSort, pAxDecl, pMut, pSlots, st, m0, hSort0, hSortNs, hSortEv, _, _, _, _, _, _, _, _, _,
    ⟨Rhdr, hSortHdr⟩, hm0⟩ := witRc_base_state
  refine ⟨pSort, m0, hSort0,
    sfCanonΓL1_has_env_const_proof_fastpath_roSafe RoState.empty wit_lkSfRtLiveMod_nodup
      (witRt, 0#64, witEnvRaw, pSort, pSort, ()) m0 _ _ ?_⟩
  dsimp only [lkEnvConstProofFastpathSpec, scCps, lkEnvCleanValidSpec]
  rw [ite_eq_right (by decide : witEnvRaw ≠ 0#64)]
  have hmE : (lkEnvFullMem witEnvRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
      (lkDecodeModel.inv witRt st
          (bagAdd LkDecodeEnvData.empty.bag
            (bagAdd (LkDecodeTcStateData.init 1#64 0#64).bag
              (bagAdd (bagSingle pSort) (bagAdd (bagSingle pAxDecl) (bagSingle 1#64))))) ⋆
       region witStRaw 216 ⋆ region pMut 16 ⋆ region pSlots 512)) m0 := by
    rw [witRc_empty_env_mem_eq] at hm0; framecalc using hm0
  refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hmE; framecalc using hmE, ?_⟩
  rw [ite_eq_right (by decide : ¬((0#64 : BitVec 64) ≠ 0#64))]
  refine ⟨256#32, _, by unfold lkEnvFullMem lkEnvStructMem at hmE; framecalc using hmE, ?_⟩
  rw [ite_eq_left (by decide : (256#32 &&& 0x100#32 : BitVec 32) ≠ 0#32)]
  rw [ite_eq_right (by
    intro h; rcases h with h | h | h | h | h
    · exact absurd h (by decide)
    · exact hSort0 h
    · exact h hSortEv
    · exact hSort0 h
    · exact h hSortEv)]
  dsimp only [lkObjTagSpec]
  rw [hSortNs, ite_eq_right (by decide)]
  refine ⟨witRcSortObj.hdr, Rhdr, hSortHdr, ?_⟩
  rw [ite_eq_left (by decide : witRcSortObj.hdr.tag.setWidth 32 ≠ 4#32)]
  exact ⟨rfl, rfl⟩

/-- **Witness 4 (`0` Hypotheses, `isForall = false`):**
concrete real-`Mem 64` (9-region `c0MultiHeapMod`) instantiation of `lkSfModeVCb_total_safe_rooted`
firing REAL compiled `lk_sf_mode_v_cb` inside `sfCanonΓplain` with `envP = witEnvRaw ≠ 0#64`,
`0 < roots e`, `SfModeVRootsIn`, `UnivSafeAddIndGlueBase.sfSafeMvTcInv`, and MR 116's unconditional
`lk_expr_equal` plugged in (`0` `lk_expr_equal` hyp, `0` rooting hyp!)! -/
theorem wit_lkSfModeVCb_total_safe_rooted_zero_hyp :
    ∃ (wctx e mctx : BitVec 64) (m : Mem 64),
      wctx ≠ 0#64 ∧ e ≠ 0#64 ∧ mctx ≠ 0#64 ∧
      (sfCanonΓplain lkSfRtLiveMod witBridgeL2Mod witRcSemL2 witRcRo)
        "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64] (witRt, wctx, e, mctx, ()) m
        (fun r m' => ∃ (werr' : BitVec 32) (st' : DecodeSt) (envData' : LkDecodeEnvData)
            (F' : Mem 64 → Prop),
          UnivDeclStepTotalSafeBase.sfSafeEnvInv st' witEnvRaw envData' ∧
          (r.1 = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' r.1 (.expr outE) ∧
            isTaggedScalar r.1 = false ∧ lkDataIsGround outE.data = true) ∧
          (werr' ≠ 0#32 → r.1 = 0#64) ∧
          (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64
            0#64 werr' 0#32 0#32 0#32 0#64 0#64 ⋆ envData'.mem st' witEnvRaw ⋆ F') m')
        (fun _ _ _ _ => False) := by
  obtain ⟨pSort, pAxDecl, pMut, pSlots, st, m0, hSort0, _, _, _, _, hSl0, hSlNw, _, hDenSort, _,
    hBlob, hMvR, _, hm0⟩ := witRc_base_state
  let td := LkDecodeTcStateData.init 1#64 0#64
  let roots := bagAdd (bagSingle pSort) (bagAdd (bagSingle pAxDecl) (bagSingle 1#64))
  -- Split `region witStRaw 216` into `wctx` (96 B) + `pins` (32 B) + leftover (88 B):
  let Fbase : Mem 64 → Prop :=
    lkDecodeModel.inv witRt st (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots)) ⋆
    LkDecodeEnvData.empty.mem st witEnvRaw ⋆ region pMut 16 ⋆ region pSlots 512
  have hStSp0 := witRc_region_split (a := witStRaw) (n1 := 96) (n2 := 120) (R := Fbase) (m := m0)
    (by decide) (by dsimp only [Fbase]; framecalc using hm0)
  have hStSp := witRc_region_split (a := witStRaw + 96#64) (n1 := 32) (n2 := 88)
    (R := region witStRaw 96 ⋆ Fbase) (m := m0) (by decide) (by framecalc using hStSp0)
  rw [show witStRaw + 96#64 + 32#64 = witStRaw + 128#64 by decide] at hStSp
  obtain ⟨mW, hmW, hRegW⟩ := witRc_whnfCtx_bytes witStRaw witEnvRaw
  obtain ⟨m1, hm1⟩ := region_replace_w (m := m0)
    (F := region (witStRaw + 96#64) 32 ⋆ region (witStRaw + 128#64) 88 ⋆ Fbase)
    (by framecalc using hStSp) mW hmW hRegW
  obtain ⟨mP, hmP, hRegP⟩ := witRc_pin1_bytes (witStRaw + 96#64) 1#64 pAxDecl
  obtain ⟨m2, hm2⟩ := region_replace_w (m := m1)
    (F := TypeChecker.LiveAccelWp.lkWhnfCtxMem witStRaw witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#32 0#32 0#32 0#32 0#64 0#64 ⋆ region (witStRaw + 128#64) 88 ⋆ Fbase)
    (by framecalc using hm1) mP hmP hRegP
  -- Split `region pSlots 512` into `mvTc` (216) + `hkCfg` (32) + `trig` (48) + `mctx` (104) + 112:
  let Fsl : Mem 64 → Prop :=
    lkDecodeModel.inv witRt st (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots)) ⋆
    LkDecodeEnvData.empty.mem st witEnvRaw ⋆ region pMut 16 ⋆
    TypeChecker.LiveAccelWp.lkWhnfCtxMem witStRaw witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#32 0#32 0#32 0#32 0#64 0#64 ⋆
    univPinArrayMem (witStRaw + 96#64) [(1#64, pAxDecl, 0#32, 0#32, 0#64)] ⋆
    region (witStRaw + 128#64) 88
  have hSlSp0 := witRc_region_split (a := pSlots) (n1 := 216) (n2 := 296) (R := Fsl) (m := m2)
    (by omega) (by dsimp only [Fbase, Fsl] at hm2 ⊢; framecalc using hm2)
  have hSlSp1 := witRc_region_split (a := pSlots + 216#64) (n1 := 32) (n2 := 264)
    (R := region pSlots 216 ⋆ Fsl) (m := m2) (by omega) (by framecalc using hSlSp0)
  rw [show pSlots + 216#64 + 32#64 = pSlots + 248#64 by rw [BitVec.add_assoc]; rfl] at hSlSp1
  have hSlSp2 := witRc_region_split (a := pSlots + 248#64) (n1 := 48) (n2 := 216)
    (R := region pSlots 216 ⋆ region (pSlots + 216#64) 32 ⋆ Fsl) (m := m2) (by omega)
    (by framecalc using hSlSp1)
  rw [show pSlots + 248#64 + 48#64 = pSlots + 296#64 by rw [BitVec.add_assoc]; rfl] at hSlSp2
  have hSlSp := witRc_region_split (a := pSlots + 296#64) (n1 := 104) (n2 := 112)
    (R := region pSlots 216 ⋆ region (pSlots + 216#64) 32 ⋆ region (pSlots + 248#64) 48 ⋆ Fsl)
    (m := m2) (by omega) (by framecalc using hSlSp2)
  rw [show pSlots + 296#64 + 104#64 = pSlots + 400#64 by rw [BitVec.add_assoc]; rfl] at hSlSp
  obtain ⟨mTc, hmTc, hRegTc⟩ := tcInit_mem_bytes_w st pSlots witRt 0#64 1#64 0#64
  obtain ⟨m3, hm3⟩ := region_replace_w (m := m2) (by framecalc using hSlSp) mTc hmTc hRegTc
  obtain ⟨mCfg, hmCfg, hRegCfg⟩ :=
    witRc_hookCfg_bytes (pSlots + 216#64) 0#64 0#64 (witStRaw + 96#64) 1#64
  obtain ⟨m4, hm4⟩ := region_replace_w (m := m3) (by framecalc using hm3) mCfg hmCfg hRegCfg
  obtain ⟨mTr, hmTr, hRegTr⟩ := witRc_trig_bytes (pSlots + 248#64)
  obtain ⟨m5, hm5⟩ := region_replace_w (m := m4) (by framecalc using hm4) mTr hmTr hRegTr
  obtain ⟨mCtx, hmCtx, hRegCtx⟩ := witRc_modeVCtx_bytes (pSlots + 296#64) pSlots
    (pSlots + 216#64) (pSlots + 248#64) 0#64 pSort 0#64 0#64 witRcExecPtr
  obtain ⟨m6, hm6⟩ := region_replace_w (m := m5) (by framecalc using hm5) mCtx hmCtx hRegCtx
  have hmctxNe : pSlots + 296#64 ≠ 0#64 := by
    intro h
    have h1 : (pSlots + 296#64).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_add, show (296#64 : BitVec 64).toNat = 296 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h1
    omega
  have hBody : (lkDecodeModel.inv witRt st
        (bagAdd (if witEnvRaw = 0#64 then bagEmpty else LkDecodeEnvData.empty.bag)
          (bagAdd td.bag roots)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem witStRaw witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#32 0#32 0#32 0#32 0#64 0#64 ⋆
      (if witEnvRaw = 0#64 then emp else LkDecodeEnvData.empty.mem st witEnvRaw) ⋆
      lkDecodeModeVBlkBodyInv UnivSafeAddIndGlueBase.sfSafeMvTcInv witRt pSlots 0#64 0#64 0#64
        pSort 0#64 0#64 (witStRaw + 96#64) 1#64 witRcExecPtr
        [(1#64, pAxDecl, 0#32, 0#32, 0#64)] witRcMvBlob st td.bag ⋆
      (region (witStRaw + 128#64) 88 ⋆ region pMut 16 ⋆ region (pSlots + 400#64) 112)) m6 := by
    rw [ite_eq_right (by decide : witEnvRaw ≠ 0#64), ite_eq_right (by decide : witEnvRaw ≠ 0#64)]
    have hMid : ((td.mem st pSlots witRt 0#64 0#64 ⋆
        lkDecodeModeVBlkBodyMidMem pSlots 0#64 0#64 0#64 pSort 0#64 0#64
          (witStRaw + 96#64) 1#64 witRcExecPtr ⋆
        univPinArrayMem (witStRaw + 96#64) [(1#64, pAxDecl, 0#32, 0#32, 0#64)]) ⋆
        (lkDecodeModel.inv witRt st (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots)) ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem witStRaw witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64
           0#64 0#32 0#32 0#32 0#32 0#64 0#64 ⋆
         LkDecodeEnvData.empty.mem st witEnvRaw ⋆
         (region (witStRaw + 128#64) 88 ⋆ region pMut 16 ⋆ region (pSlots + 400#64) 112))) m6 := by
      have hMid0 : ((lkSfHookCfgMem (pSlots + 216#64) 0#64 0#64 (witStRaw + 96#64) 1#64 ⋆
          lkSfWpTriggerMem (pSlots + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
          lkSfModeVCtxMem (pSlots + 296#64) pSlots (pSlots + 216#64) (pSlots + 248#64)
            0#64 pSort 0#64 0#64 witRcExecPtr 0#64 0#64 0#64 0#64 0#64) ⋆
          (td.mem st pSlots witRt 0#64 0#64 ⋆
           univPinArrayMem (witStRaw + 96#64) [(1#64, pAxDecl, 0#32, 0#32, 0#64)] ⋆
           lkDecodeModel.inv witRt st (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem witStRaw witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64
             0#64 0#32 0#32 0#32 0#32 0#64 0#64 ⋆
           LkDecodeEnvData.empty.mem st witEnvRaw ⋆
           (region (witStRaw + 128#64) 88 ⋆ region pMut 16 ⋆
            region (pSlots + 400#64) 112))) m6 := by
        framecalc using hm6
      have hMid1 := sep_mono (P := lkSfHookCfgMem _ _ _ _ _ ⋆ lkSfWpTriggerMem _ _ _ _ _ _ _ _ ⋆
          lkSfModeVCtxMem _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        (P' := lkDecodeModeVBlkBodyMidMem pSlots 0#64 0#64 0#64 pSort 0#64 0#64
          (witStRaw + 96#64) 1#64 witRcExecPtr)
        (fun _ hx => ⟨0#32, 0#32, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, hx⟩)
        hMid0
      framecalc using hMid1
    have hB1 := sep_mono
      (P := td.mem st pSlots witRt 0#64 0#64 ⋆
        lkDecodeModeVBlkBodyMidMem pSlots 0#64 0#64 0#64 pSort 0#64 0#64
          (witStRaw + 96#64) 1#64 witRcExecPtr ⋆
        univPinArrayMem (witStRaw + 96#64) [(1#64, pAxDecl, 0#32, 0#32, 0#64)])
      (P' := lkDecodeModeVBlkBodyInv UnivSafeAddIndGlueBase.sfSafeMvTcInv witRt pSlots 0#64 0#64
        0#64 pSort 0#64 0#64 (witStRaw + 96#64) 1#64 witRcExecPtr
        [(1#64, pAxDecl, 0#32, 0#32, 0#64)] witRcMvBlob st td.bag)
      (fun _ hx => ⟨by decide, by decide, by decide, rfl, hBlob, td, 0#64, rfl,
        witRc_mvTcInv_init st pSlots hSl0, hx⟩) hMid
    framecalc using hB1
  have hEnvS : witEnvRaw ≠ 0#64 →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st witEnvRaw LkDecodeEnvData.empty ∧
      sfEnvDepthOk st LkDecodeEnvData.empty :=
    fun hne => ⟨UnivDeclStepTotalSafeBase.sfSafeEnvInv_empty st witEnvRaw hne,
      fun h => absurd rfl h⟩
  refine ⟨witStRaw, pSort, pSlots + 296#64, m6, by decide, hSort0, hmctxNe, ?_⟩
  refine lkSfModeVCb_total_safe_rooted witRc_deps witRc_api witRc_l2Sub witRcRo
    (fun _ _ _ _ _ _ _ h => h) wit_lkSfRtLiveMod_nodup (by decide) (by decide)
    witRcCore witRcDeqPost rfl witRc_mvMeta hMvR
    (fun _ _ _ _ _ =>
      ⟨.sort .zero, hDenSort, fun _ hnm => by simp [lkExprToRo, roExprConsts] at hnm⟩)
    (bagAdd_pos_left (bagSingle_pos pSort)) hEnvS hBody
    (fun rawR werr' envData' st' ex' hBag' m' _ hEnv' hRes hWerr hm' => ?_)
  rw [ite_eq_right (by decide : witEnvRaw ≠ 0#64),
    ite_eq_right (by decide : witEnvRaw ≠ 0#64)] at hm'
  exact ⟨werr', st', envData', _, (hEnv' (by decide)).1, hRes, hWerr,
    by framecalc using hm'⟩

/-- **Witness 5 (`0` Hypotheses, `isForall = false`):**
concrete real-`Mem 64` (9-region `c0MultiHeapMod`) instantiation of
`lkSfNativeBinCb_total_safe_rooted`
on `[bvSolveVerifiedBin]` firing REAL compiled `lk_sf_native_bin_cb` inside `sfNativeBinPlainΓ`
with `SfNativeBinRootedCtxInv`, `envP = witEnvRaw ≠ 0#64`, `0 < roots e`, MR 116's unconditional
`lk_expr_equal`, AND `bvSolve_universal_qbe3WpSingleton` + `bvSolve_universal_alignedSlabIndep`
ALREADY plugged in (`0` `lk_expr_equal` hyp, `0` `Qbe3WpSingleton` hyp, `0` rooting hyp!)! -/
theorem wit_lkSfNativeBinCb_total_safe_rooted_zero_hyp :
    ∃ (wctx e cbCtx : BitVec 64) (m : Mem 64),
      wctx ≠ 0#64 ∧ e ≠ 0#64 ∧ cbCtx ≠ 0#64 ∧
      (sfNativeBinPlainΓ lkSfRtLiveMod witBridgeL2Mod witRcSemL2 witRcRo [bvSolveVerifiedBin])
        "lk_sf_native_bin_cb" [i64, i64, i64, i64] [i64] (witRt, wctx, e, cbCtx, ()) m
        (fun r m' => ∃ (werr' : BitVec 32) (st' : DecodeSt) (envData' : LkDecodeEnvData)
            (F' : Mem 64 → Prop),
          UnivDeclStepTotalSafeBase.sfSafeEnvInv st' witEnvRaw envData' ∧
          (r.1 = 0#64 ∨ ∃ (outE : LkExpr) (rc : UInt64) (b0 b1 : ByteArray) (workCap : Nat),
            NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc ∧
            lkDecodeModel.den st' r.1 (.expr outE) ∧
            isTaggedScalar r.1 = false ∧ lkDataIsGround outE.data = true) ∧
          (werr' ≠ 0#32 → r.1 = 0#64) ∧
          (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64
            0#64 werr' 0#32 0#32 0#32 0#64 0#64 ⋆ envData'.mem st' witEnvRaw ⋆ F') m')
        (fun _ _ _ _ => False) := by
  obtain ⟨pSort, pAxDecl, pMut, pSlots, st, m0, hSort0, _, _, _, hMut0, hSl0, hSlNw, _, hDenSort, _,
    hBlob, hMvR, _, hm0⟩ := witRc_base_state
  let td := LkDecodeTcStateData.init 1#64 0#64
  let roots := bagAdd (bagSingle pSort) (bagAdd (bagSingle pAxDecl) (bagSingle 1#64))
  -- Populate `witStRaw` (216 B) with `mvTc`:
  obtain ⟨mTc, hmTc, hRegTc⟩ := tcInit_mem_bytes_w st witStRaw witRt 0#64 1#64 0#64
  obtain ⟨m1, hm1⟩ := region_replace_w (m := m0) (by framecalc using hm0) mTc hmTc hRegTc
  -- Split `region pMut 16` into `singH` (8 B) + leftover (8 B):
  let Fmut : Mem 64 → Prop :=
    td.mem st witStRaw witRt 0#64 0#64 ⋆
    lkDecodeModel.inv witRt st (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots)) ⋆
    LkDecodeEnvData.empty.mem st witEnvRaw ⋆ region pSlots 512
  have hMutSp := witRc_region_split (a := pMut) (n1 := 8) (n2 := 8) (R := Fmut) (m := m1)
    (by decide) (by dsimp only [Fmut]; framecalc using hm1)
  have hShArr : array64 pMut [pSort] ((bytes64 [pSort]).At pMut) :=
    array64_bytes pMut [pSort] (by simp)
  have hShReg : region pMut 8 ((bytes64 [pSort]).At pMut) :=
    ⟨bytes64 [pSort], by simp [bytes64_length], rfl⟩
  obtain ⟨m2, hm2⟩ := region_replace_w (m := m1)
    (F := region (pMut + 8#64) 8 ⋆ Fmut) (by framecalc using hMutSp) _ hShArr hShReg
  -- Split `region pSlots 512` into `cbCtx` (104) + `trBuf` (64) + `wctx` (96) + `pins` (32) +
  -- `tbl` (40) + leftover (176):
  let Fsl : Mem 64 → Prop :=
    td.mem st witStRaw witRt 0#64 0#64 ⋆
    lkDecodeModel.inv witRt st (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots)) ⋆
    LkDecodeEnvData.empty.mem st witEnvRaw ⋆ array64 pMut [pSort] ⋆ region (pMut + 8#64) 8
  have hSlSp0 := witRc_region_split (a := pSlots) (n1 := 104) (n2 := 408) (R := Fsl) (m := m2)
    (by omega) (by dsimp only [Fmut, Fsl] at hm2 ⊢; framecalc using hm2)
  have hSlSp1 := witRc_region_split (a := pSlots + 104#64) (n1 := 64) (n2 := 344)
    (R := region pSlots 104 ⋆ Fsl) (m := m2) (by omega) (by framecalc using hSlSp0)
  rw [show pSlots + 104#64 + 64#64 = pSlots + 168#64 by rw [BitVec.add_assoc]; rfl] at hSlSp1
  have hSlSp2 := witRc_region_split (a := pSlots + 168#64) (n1 := 96) (n2 := 248)
    (R := region pSlots 104 ⋆ region (pSlots + 104#64) 64 ⋆ Fsl) (m := m2) (by omega)
    (by framecalc using hSlSp1)
  rw [show pSlots + 168#64 + 96#64 = pSlots + 264#64 by rw [BitVec.add_assoc]; rfl] at hSlSp2
  have hSlSp3 := witRc_region_split (a := pSlots + 264#64) (n1 := 32) (n2 := 216)
    (R := region pSlots 104 ⋆ region (pSlots + 104#64) 64 ⋆ region (pSlots + 168#64) 96 ⋆ Fsl)
    (m := m2) (by omega) (by framecalc using hSlSp2)
  rw [show pSlots + 264#64 + 32#64 = pSlots + 296#64 by rw [BitVec.add_assoc]; rfl] at hSlSp3
  have hSlSp := witRc_region_split (a := pSlots + 296#64) (n1 := 40) (n2 := 176)
    (R := region pSlots 104 ⋆ region (pSlots + 104#64) 64 ⋆ region (pSlots + 168#64) 96 ⋆
      region (pSlots + 264#64) 32 ⋆ Fsl) (m := m2) (by omega) (by framecalc using hSlSp3)
  rw [show pSlots + 296#64 + 40#64 = pSlots + 336#64 by rw [BitVec.add_assoc]; rfl] at hSlSp
  obtain ⟨mCtx, hmCtx, hRegCtx⟩ := witRc_nbCtx_bytes pSlots witStRaw (pSlots + 264#64) 1#64
    (pSlots + 296#64) (BitVec.ofNat 64 [bvSolveVerifiedBin].length) (pSlots + 104#64) pMut
    pSort pSort pSort
  obtain ⟨m3, hm3⟩ := region_replace_w (m := m2) (by framecalc using hSlSp) mCtx hmCtx hRegCtx
  let trW : List (BitVec 64) := [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
  have hTrArr : array64 (pSlots + 104#64) trW ((bytes64 trW).At (pSlots + 104#64)) :=
    array64_bytes (pSlots + 104#64) trW (by simp [trW])
  have hTrReg : region (pSlots + 104#64) 64 ((bytes64 trW).At (pSlots + 104#64)) :=
    ⟨bytes64 trW, by simp [bytes64_length, trW], rfl⟩
  obtain ⟨m4, hm4⟩ := region_replace_w (m := m3) (by framecalc using hm3) _ hTrArr hTrReg
  obtain ⟨mW, hmW, hRegW⟩ := witRc_whnfCtx_bytes (pSlots + 168#64) witEnvRaw
  obtain ⟨m5, hm5⟩ := region_replace_w (m := m4) (by framecalc using hm4) mW hmW hRegW
  obtain ⟨mP, hmP, hRegP⟩ := witRc_pin1_bytes (pSlots + 264#64) 1#64 pAxDecl
  obtain ⟨m6, hm6⟩ := region_replace_w (m := m5) (by framecalc using hm5) mP hmP hRegP
  obtain ⟨mTbl, hmTbl, hRegTbl⟩ := witRc_nbTbl1_bytes (pSlots + 296#64) (pSlots + 336#64)
  obtain ⟨m7, hm7⟩ := region_replace_w (m := m6) (by framecalc using hm6) mTbl hmTbl hRegTbl
  have hOffNe : ∀ k : Nat, 0 < k → k ≤ 512 → pSlots + BitVec.ofNat 64 k ≠ 0#64 := by
    intro k hk1 hk2 h
    have h1 : (pSlots + BitVec.ofNat 64 k).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h1
    omega
  have hGndSort : lkDataIsGround (LkExpr.sort .zero).data = true :=
    witRc_mvMeta.2.2.2 (.sort .zero) rfl
  have hSortRoot : 0 < roots pSort := bagAdd_pos_left (bagSingle_pos pSort)
  have hCtxInv : (lkDecodeModel.inv witRt st
        (bagAdd (if witEnvRaw = 0#64 then bagEmpty else LkDecodeEnvData.empty.bag)
          (bagAdd td.bag roots)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem (pSlots + 168#64) witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#32 0#32 0#32 0#32 0#64 0#64 ⋆
      (if witEnvRaw = 0#64 then emp else LkDecodeEnvData.empty.mem st witEnvRaw) ⋆
      SfNativeBinRootedCtxInv witRcRo [bvSolveVerifiedBin] witRt pSlots witStRaw
        (pSlots + 264#64) 1#64 (pSlots + 296#64) (pSlots + 104#64) pMut pSort pSort pSort
        [(1#64, pAxDecl, 0#32, 0#32, 0#64)] witRcMvBlob 0#64 0#64 0#64 pSort 0#64 0#64
        roots st td.bag ⋆
      (region (pMut + 8#64) 8 ⋆ region (pSlots + 336#64) 176)) m7 := by
    rw [ite_eq_right (by decide : witEnvRaw ≠ 0#64), ite_eq_right (by decide : witEnvRaw ≠ 0#64)]
    have hFlat : ((td.mem st witStRaw witRt 0#64 0#64 ⋆
        lkSfNativeBinCtxMem pSlots witStRaw (pSlots + 264#64) 1#64 (pSlots + 296#64)
          (BitVec.ofNat 64 [bvSolveVerifiedBin].length) (pSlots + 104#64) pMut
          pSort pSort pSort 0#64 0#64 0#64 ⋆
        SfNativeBinTableMem witRcRo [bvSolveVerifiedBin] (pSlots + 296#64) ⋆
        array64 (pSlots + 104#64) trW ⋆ array64 pMut [pSort] ⋆
        univPinArrayMem (pSlots + 264#64) [(1#64, pAxDecl, 0#32, 0#32, 0#64)]) ⋆
        (lkDecodeModel.inv witRt st (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag roots)) ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem (pSlots + 168#64) witEnvRaw
           0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#32 0#64 0#64 ⋆
         LkDecodeEnvData.empty.mem st witEnvRaw ⋆
         (region (pMut + 8#64) 8 ⋆ region (pSlots + 336#64) 176))) m7 := by
      framecalc using hm7
    have hPacked := sep_mono
      (P := td.mem st witStRaw witRt 0#64 0#64 ⋆
        lkSfNativeBinCtxMem pSlots witStRaw (pSlots + 264#64) 1#64 (pSlots + 296#64)
          (BitVec.ofNat 64 [bvSolveVerifiedBin].length) (pSlots + 104#64) pMut
          pSort pSort pSort 0#64 0#64 0#64 ⋆
        SfNativeBinTableMem witRcRo [bvSolveVerifiedBin] (pSlots + 296#64) ⋆
        array64 (pSlots + 104#64) trW ⋆ array64 pMut [pSort] ⋆
        univPinArrayMem (pSlots + 264#64) [(1#64, pAxDecl, 0#32, 0#32, 0#64)])
      (P' := SfNativeBinRootedCtxInv witRcRo [bvSolveVerifiedBin] witRt pSlots witStRaw
        (pSlots + 264#64) 1#64 (pSlots + 296#64) (pSlots + 104#64) pMut pSort pSort pSort
        [(1#64, pAxDecl, 0#32, 0#32, 0#64)] witRcMvBlob 0#64 0#64 0#64 pSort 0#64 0#64
        roots st td.bag)
      (fun _ hx => ⟨by decide, hOffNe 264 (by decide) (by decide), by decide, by decide, rfl,
        hOffNe 296 (by decide) (by decide), by decide, by decide,
        hOffNe 104 (by decide) (by decide), hMut0,
        hSort0, hSort0, hSort0, hBlob,
        ⟨.sort .zero, hDenSort, hGndSort⟩, ⟨.sort .zero, hDenSort⟩, hSortRoot,
        ⟨.sort .zero, hDenSort⟩, hSortRoot,
        td, 0#64, 0#64, 0#64, 0#64, trW, [pSort], rfl,
        witRc_mvTcInv_init st witStRaw (by decide), rfl, rfl,
        fun i hi _ => by
          have hi0 : i = 0 := by simp at hi; exact hi
          subst hi0; exact ⟨⟨.sort .zero, hDenSort⟩, hSortRoot⟩, hx⟩) hFlat
    framecalc using hPacked
  have hEnvS : witEnvRaw ≠ 0#64 →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st witEnvRaw LkDecodeEnvData.empty ∧
      sfEnvDepthOk st LkDecodeEnvData.empty :=
    fun hne => ⟨UnivDeclStepTotalSafeBase.sfSafeEnvInv_empty st witEnvRaw hne,
      fun h => absurd rfl h⟩
  refine ⟨pSlots + 168#64, pSort, pSlots, m7, hOffNe 168 (by decide) (by decide), hSort0, hSl0, ?_⟩
  refine lkSfNativeBinCb_total_safe_rooted witRc_deps witRc_api witRc_l2Sub witRcRo
    (fun _ _ _ _ _ _ _ h => h) wit_lkSfRtLiveMod_nodup (by decide) (by decide)
    witRcCore witRcDeqPost hMvR hSortRoot
    (fun _ _ _ _ _ =>
      ⟨.sort .zero, hDenSort, fun _ hnm => by simp [lkExprToRo, roExprConsts] at hnm⟩)
    hSortRoot hEnvS hCtxInv
    (fun rawR werr' envData' st' _ _ m' _ hEnv' hRes hWerr hm' => ?_)
  rw [ite_eq_right (by decide : witEnvRaw ≠ 0#64),
    ite_eq_right (by decide : witEnvRaw ≠ 0#64)] at hm'
  exact ⟨werr', st', envData', _, (hEnv' (by decide)).1, hRes, hWerr,
    by framecalc using hm'⟩

end

/-! ## 4. Compile-Time `isForall = false` (`0`-Hyp) & `100%` `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``wit_bvSolve_universal_qbe3WpSingleton_zero_hyp,
             ``wit_roRecognizeWpTrigger_rooted_zero_hyp,
             ``wit_envConstProofFastpath_roSafe_zero_hyp,
             ``wit_lkSfModeVCb_total_safe_rooted_zero_hyp,
             ``wit_lkSfNativeBinCb_total_safe_rooted_zero_hyp] do
    let some ci := env.find? nm | throwError "missing witness {nm}"
    if ci.type.isForall then
      throwError "witness {nm} is NOT 0-hyp (isForall = true): {ci.type}"

#assert_std3 witRcRo
#assert_std3 witRcSemL2
#assert_std3 wit_bvSolve_universal_qbe3WpSingleton_zero_hyp
#assert_std3 wit_roRecognizeWpTrigger_rooted_zero_hyp
#assert_std3 wit_envConstProofFastpath_roSafe_zero_hyp
#assert_std3 wit_lkSfModeVCb_total_safe_rooted_zero_hyp
#assert_std3 wit_lkSfNativeBinCb_total_safe_rooted_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeWitness
