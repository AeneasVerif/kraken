/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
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
# Wave-E6 Real Compiled `730`-Fn `6`-Callback Layer, Populated Caches, & Non-Null `&m_s.lctx`
(`SingleFile/UnivAddIndCoreSoundCb`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) real compiled C0 callback
layer closing the exact `Env/Inductive.lean:1270-1310` TC-callback boundary:

1. **Zero-Shadowing `730`-Fn Real Compiled `6`-Callback Environment (`sfIndCbFullEnv`):**
   - Extends `sfMasterTcCbMod` (`725` unique real compiled C0 fns) with the remaining `5` real
     compiled `lk_sf_ind_*` adapters (`sfIndExtra5Fns := [lk_sf_ind_whnf, lk_sf_ind_infer,
     lk_sf_ind_check, lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type]`, literally `∈ lkSfFullMod.fns`,
     `t_kernel_rfl` disjoint from `sfMasterTcCbMod.fns`, ZERO `Env.override` shadowing, `0` mocks).
   - Proves `sfIndCbClosedEnv_sound` (`730/730` real compiled `Func.wpRoInd`) and
     `sfIndCbClosedEnv_has_all6_ind_callbacks` (ALL `6/6` `sfIndCbFns` satisfy their exact
     `SingleFile/Wp.lean` specs!).
2. **Populated-Cache Clearing (`e.state = 1#32` / `1#64` in `ind_st`) over `LkTwoZoneExtInv`:**
   - `sfInd_exprMapClearLoop_populated` / `sfInd_exprMapClear_populated` &
     `sfInd_exprPsetClearLoop_populated` / `sfInd_exprPsetClear_populated`: walk real
     `lkExprMapClearLoop` / `lkExprPsetClearLoop` over arbitrary populated cache arrays (`s.st =
     1#32` / `s.st = 1#64`), dropping cached keys/values via real `lkDecCoreSpec` and zeroing every
     slot to `empty`.
   - `sfInd_tcStateClearCaches_populated_twoZoneExt`: walks real `lkTcStateClearCachesSpec` across
     ALL `5` `LkExprMap`s (`st+40..136`) and BOTH `LkExprPset`s (`st+160..184`) with populated
     entries!
   - `sfInd_sync_ctx_env_populated_twoZoneExt`: handles BOTH matching-version fast path AND
     version-mismatch / env-change cache clearing (required after
     `declare_inductive_types_as_axioms` and `declare_*` bump `env->version`!).
3. **Non-Null `&m_s.lctx` (`lctx ≠ 0#64`) Real Compiled `lk_sf_alloc_tc` & `lk_sf_free_tc`:**
   - `sfInd_alloc_tc_nonnull_lctx_twoZoneExt`: runs real `lk_sf_alloc_tc` with populated caches AND
     `lctx ≠ 0#64`, calling real `lk_inc(lctx->head)` (both scalar `1#64` and live heap `lh`!) and
     copying `(lh, ln, lp)` into `tc->lctx`.
   - `sfInd_free_tc_nonnull_lctx_twoZoneExt`: runs real `lk_sf_free_tc` with non-null `tc->lctx`
     (decrementing `lh` back via real `lk_dec` without freeing `&m_s.lctx`!) + `SfDiagDropSafe`.
4. **Minimal Isolated `6`-Callback Soundness Contract (`SfIndCore6CbSound`):**
   - Explicitly isolates ONLY the minimal CPS contract required from the `6` `LkIndTcOps` callbacks
     (`whnf`, `infer`, `check`, `ensure_sort`, `ensure_type`, `is_def_eq`) in `Ψ ro` over mutating
     `(budSub, bud, oc, env, lkenv, lps, v)` with `TrEnvCastB`, `CtxWfCastB`, `TcInferPreCastB` /
     `LkExprLevelsBound`, populated-cache-safe `ind_st`, and non-null `&m_s.lctx` (`lctx ≠ 0#64`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundCb

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
  (lkZoneCore_unpack lkZoneCore_update_hdr)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf (lk_tc_whnf lk_tc_ensure_type)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer (lk_tc_infer)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
  (EnvSub cWrapExpE cCall_mono mTcEnsureErr)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2 (lkTcCoreRecFns lkTcCoreStepEnv)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkLiveObjAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (envOr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndCoreSoundCb leaked arch imports: {arch.toList}"

local macro "mlistC" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-! ## 1. Zero-Shadowing `730`-Fn Real Compiled `6`-Callback Environment (`sfIndCbFullEnv`) -/

private theorem sfIndExtra5Fns_disj_master_bool :
    (([lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check,
       lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type] : List Fn).all fun f =>
      !(sfMasterTcCbMod.fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem foldFnEnv_mem_sound_c {ro : RoState} {Ψ : CodeSpecEnv} :
    ∀ {fns : List Fn} {Γ₀ : Env} {dom : List Sym},
      EnvXFree Γ₀ → EnvDomSub Γ₀ dom →
      (fns.map Fn.name).Nodup → (∀ nm ∈ fns.map Fn.name, nm ∉ dom) →
      ∀ nm as bs xs m Q X,
        nm ∈ fns.map Fn.name →
        foldFnEnv ro Ψ Γ₀ fns nm as bs xs m Q X →
        ∃ f ∈ fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (foldFnEnv ro Ψ Γ₀ fns) Ψ f.body (has ▸ xs) m
            (fun r m' => Q (hrs ▸ r) m') X
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _ => nomatch hmem
  | f0 :: fs, Γ₀, dom, hx, hdom, hnd, hdisj, nm, as, bs, xs, m, Q, X, hmem, hF => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnot0 : f0.name ∉ dom := hdisj f0.name List.mem_cons_self
    have hdisjFs : ∀ x ∈ fs.map Fn.name, x ∉ f0.name :: dom := fun x hxM hm => by
      rcases List.mem_cons.mp hm with rfl | hd
      · exact hnd.1 hxM
      · exact hdisj x (List.mem_cons_of_mem _ hxM) hd
    by_cases hnm : nm = f0.name
    · subst hnm
      rw [foldFnEnv, foldFnEnv_eq_of_not_mem hnd.1] at hF
      dsimp only [extendFnEnv] at hF
      rw [ite_eq_left rfl] at hF
      rcases hF with ⟨ha, hr, hwp⟩
      subst ha; subst hr
      have hle1 : Env.le Γ₀ (extendFnEnv ro Ψ Γ₀ f0) :=
        extendFnEnv_le_of_not_mem hx hdom hnot0
      have hle2 : Env.le (extendFnEnv ro Ψ Γ₀ f0)
          (foldFnEnv ro Ψ (extendFnEnv ro Ψ Γ₀ f0) fs) :=
        foldFnEnv_le (extendFnEnv_xFree ro Ψ Γ₀ f0) (envDomSub_extendFn hdom) hnd.2 hdisjFs
      refine ⟨f0, List.mem_cons_self, rfl, rfl, rfl,
        wpRoInd_conseq (RoState.CodeExtends.refl ro)
          (fun g a b y m' P' E' hg => hle2 g a b y m' P' E' (hle1 g a b y m' P' E' hg))
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq)
          (fun _ _ _ _ hf => False.elim hf) _ m hwp⟩
    · simp only [List.map_cons, List.mem_cons] at hmem
      have hmemFs : nm ∈ fs.map Fn.name := hmem.resolve_left (fun h => hnm h)
      obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
        foldFnEnv_mem_sound_c (extendFnEnv_xFree ro Ψ Γ₀ f0) (envDomSub_extendFn hdom)
          hnd.2 hdisjFs nm as bs xs m Q X hmemFs hF
      exact ⟨f, List.mem_cons_of_mem _ hf, hfn, has, hrs, hwp⟩

private theorem lkTypeCheckerMem_to_region120_c {tc st lh ln lp : BitVec 64}
    {ds er : BitVec 32} {lps rd mrd fl : BitVec 64} {err pad : BitVec 32}
    {d1 d2 dn hooks nms : BitVec 64} {m : Mem 64}
    (hm : lkTypeCheckerMem tc st lh ln lp ds er lps rd mrd fl err pad d1 d2 dn hooks nms m) :
    region tc 120 m := by
  unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem at hm
  have e16 : tc + 8#64 + 8#64 = tc + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : tc + 8#64 + 16#64 = tc + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e76 : tc + 72#64 + 4#64 = tc + 76#64 := by rw [BitVec.add_assoc]; rfl
  have e80 : tc + 72#64 + 8#64 = tc + 80#64 := by rw [BitVec.add_assoc]; rfl
  have e88 : tc + 72#64 + 16#64 = tc + 88#64 := by rw [BitVec.add_assoc]; rfl
  have e96 : tc + 72#64 + 24#64 = tc + 96#64 := by rw [BitVec.add_assoc]; rfl
  rw [e16, e24, e76, e80, e88, e96] at hm
  have h8 : ∀ (a v : BitVec 64) {R : Mem 64 → Prop} {m0 : Mem 64},
      (cell64 a v ⋆ R) m0 → (region a 8 ⋆ R) m0 :=
    fun _ _ _ _ h => sep_mono (fun _ => cell_to_region) h
  have h4 : ∀ (a : BitVec 64) (v : BitVec 32) {R : Mem 64 → Prop} {m0 : Mem 64},
      (cell (t := i32) a v ⋆ R) m0 → (region a 4 ⋆ R) m0 :=
    fun _ _ _ _ h => sep_mono (fun _ => cell_to_region) h
  have hmg : ∀ {a b : BitVec 64} {n1 n2 n : Nat} {R : Mem 64 → Prop} {m0 : Mem 64},
      b = a + BitVec.ofNat 64 n1 → n1 + n2 = n → n ≤ 2 ^ 64 →
      (region a n1 ⋆ region b n2 ⋆ R) m0 → (region a n ⋆ R) m0 := by
    intro a b n1 n2 n R m0 hb hs hl h
    subst hb
    have h' : ((region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) ⋆ R) m0 := by fperm h
    rw [region_merge_eq hs hl] at h'; exact h'
  have r0 := h8 tc st (by fperm hm)
  have r1 := h8 (tc + 8#64) lh (by fperm r0)
  have r2 := h8 (tc + 16#64) ln (by fperm r1)
  have r3 := h8 (tc + 24#64) lp (by fperm r2)
  have r4 := h4 (tc + 32#64) ds (by fperm r3)
  have r5 := h4 (tc + 36#64) er (by fperm r4)
  have r6 := h8 (tc + 40#64) lps (by fperm r5)
  have r7 := h8 (tc + 48#64) rd (by fperm r6)
  have r8 := h8 (tc + 56#64) mrd (by fperm r7)
  have r9 := h8 (tc + 64#64) fl (by fperm r8)
  have r10 := h4 (tc + 72#64) err (by fperm r9)
  have r11 := h4 (tc + 76#64) pad (by fperm r10)
  have r12 := h8 (tc + 80#64) d1 (by fperm r11)
  have r13 := h8 (tc + 88#64) d2 (by fperm r12)
  have r14 := h8 (tc + 96#64) dn (by fperm r13)
  have r15 := h8 (tc + 104#64) hooks (by fperm r14)
  have r16 := h8 (tc + 112#64) nms (by fperm r15)
  have m0 : (region tc 8 ⋆ region (tc + 8#64) 8 ⋆ region (tc + 16#64) 8 ⋆
      region (tc + 24#64) 8 ⋆ region (tc + 32#64) 4 ⋆ region (tc + 36#64) 4 ⋆
      region (tc + 40#64) 8 ⋆ region (tc + 48#64) 8 ⋆ region (tc + 56#64) 8 ⋆
      region (tc + 64#64) 8 ⋆ region (tc + 72#64) 4 ⋆ region (tc + 76#64) 4 ⋆
      region (tc + 80#64) 8 ⋆ region (tc + 88#64) 8 ⋆ region (tc + 96#64) 8 ⋆
      region (tc + 104#64) 8 ⋆ region (tc + 112#64) 8 ⋆ emp) m := by rw [sep_emp]; fperm r16
  have m1 := hmg rfl (n1 := 8) (n2 := 8) (n := 16) (by decide) (by decide) (by fperm m0)
  have m2 := hmg rfl (n1 := 16) (n2 := 8) (n := 24) (by decide) (by decide) (by fperm m1)
  have m3 := hmg rfl (n1 := 24) (n2 := 8) (n := 32) (by decide) (by decide) (by fperm m2)
  have m4 := hmg rfl (n1 := 32) (n2 := 4) (n := 36) (by decide) (by decide) (by fperm m3)
  have m5 := hmg rfl (n1 := 36) (n2 := 4) (n := 40) (by decide) (by decide) (by fperm m4)
  have m6 := hmg rfl (n1 := 40) (n2 := 8) (n := 48) (by decide) (by decide) (by fperm m5)
  have m7 := hmg rfl (n1 := 48) (n2 := 8) (n := 56) (by decide) (by decide) (by fperm m6)
  have m8 := hmg rfl (n1 := 56) (n2 := 8) (n := 64) (by decide) (by decide) (by fperm m7)
  have m9 := hmg rfl (n1 := 64) (n2 := 8) (n := 72) (by decide) (by decide) (by fperm m8)
  have m10 := hmg rfl (n1 := 72) (n2 := 4) (n := 76) (by decide) (by decide) (by fperm m9)
  have m11 := hmg rfl (n1 := 76) (n2 := 4) (n := 80) (by decide) (by decide) (by fperm m10)
  have m12 := hmg rfl (n1 := 80) (n2 := 8) (n := 88) (by decide) (by decide) (by fperm m11)
  have m13 := hmg rfl (n1 := 88) (n2 := 8) (n := 96) (by decide) (by decide) (by fperm m12)
  have m14 := hmg rfl (n1 := 96) (n2 := 8) (n := 104) (by decide) (by decide) (by fperm m13)
  have m15 := hmg rfl (n1 := 104) (n2 := 8) (n := 112) (by decide) (by decide) (by fperm m14)
  have m16 := hmg rfl (n1 := 112) (n2 := 8) (n := 120) (by decide) (by decide) (by fperm m15)
  exact (sep_emp (region tc 120)) ▸ m16

public section

/-- The `5` remaining real compiled C0 inductive-TC callbacks in `SingleFile/Kernel.lean`
(`lk_sf_ind_is_def_eq` is already in `sfCbWrapperFns ⊆ sfMasterTcCbMod.fns`). -/
@[expose] def sfIndExtra5Fns : List Fn :=
  [ lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check
  , lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type ]

theorem sfIndExtra5Fns_length : sfIndExtra5Fns.length = 5 := rfl

theorem sfIndExtra5Fns_nodup : (sfIndExtra5Fns.map Fn.name).Nodup := by decide

/-- Literal `lkSfFullMod.fns` membership of all `5` remaining inductive TC callbacks (`0` mocks). -/
theorem sfIndExtra5Fns_sub_lkSfFullMod :
    ∀ f ∈ sfIndExtra5Fns, f ∈ lkSfFullMod.fns := by
  intro f hf
  have hInd : ∀ g ∈ lkSfIndHelperSrc_fns, g ∈ lkSfFullMod.fns := fun g hg => by
    dsimp only [lkSfFullMod, lkSfIndLayer_fns]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg))))
  simp only [sfIndExtra5Fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact hInd _ (by dsimp only [lkSfIndHelperSrc_fns]; mlistC)

/-- Kernel-checked (`t_kernel_rfl`) zero-shadowing disjointness of `sfIndExtra5Fns` from the
entire `725`-fn `sfMasterTcCbMod.fns`! -/
theorem sfIndExtra5Fns_disjoint_master :
    ∀ f ∈ sfIndExtra5Fns, f.name ∉ sfMasterTcCbMod.fns.map Fn.name := by
  intro f hf hmem
  have ha := List.all_eq_true.mp sfIndExtra5Fns_disj_master_bool f hf
  obtain ⟨g, hg, hEq⟩ := List.mem_map.mp hmem
  have hany : (sfMasterTcCbMod.fns.any fun x => x.name == f.name) = true :=
    List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hEq⟩
  rw [hany] at ha; cases ha

/-- Unified zero-shadowing **`730`-unique-fn** real compiled C0 module combining `sfMasterTcCbMod`
(`725` fns) + `sfIndExtra5Fns` (`5` fns) — covering ALL `6/6` `sfIndCbFns` (`lk_sf_ind_*`)! -/
@[expose] def sfIndCbFullMod : LeanQbe.T.Module :=
  { fns := sfMasterTcCbMod.fns ++ sfIndExtra5Fns, externs := [], exits := [] }

theorem sfIndCbFullMod_fns_length :
    sfIndCbFullMod.fns.length = sfMasterTcCbMod.fns.length + 5 := by
  simp only [sfIndCbFullMod, List.length_append, sfIndExtra5Fns_length]

/-- All `6/6` `sfIndCbFns` belong literally to `sfIndCbFullMod.fns` AND `lkSfFullMod.fns`. -/
theorem sfIndCbFns_sub_both_mods :
    (∀ f ∈ sfIndCbFns, f ∈ sfIndCbFullMod.fns) ∧
    (∀ f ∈ sfIndCbFns, f ∈ lkSfFullMod.fns) := by
  constructor <;> intro f hf <;>
    simp only [sfIndCbFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.mem_append_right _ (by dsimp only [sfIndExtra5Fns]; mlistC)
    · exact List.mem_append_right _ (by dsimp only [sfIndExtra5Fns]; mlistC)
    · exact List.mem_append_right _ (by dsimp only [sfIndExtra5Fns]; mlistC)
    · exact List.mem_append_right _ (by dsimp only [sfIndExtra5Fns]; mlistC)
    · exact List.mem_append_right _ (by dsimp only [sfIndExtra5Fns]; mlistC)
    · exact List.mem_append_left _ (by dsimp only [sfMasterTcCbMod, sfCbWrapperFns]; mlistC)
  · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sfIndExtra5Fns_sub_lkSfFullMod _ (by dsimp only [sfIndExtra5Fns]; mlistC)
    · exact sfIndExtra5Fns_sub_lkSfFullMod _ (by dsimp only [sfIndExtra5Fns]; mlistC)
    · exact sfIndExtra5Fns_sub_lkSfFullMod _ (by dsimp only [sfIndExtra5Fns]; mlistC)
    · exact sfIndExtra5Fns_sub_lkSfFullMod _ (by dsimp only [sfIndExtra5Fns]; mlistC)
    · exact sfIndExtra5Fns_sub_lkSfFullMod _ (by dsimp only [sfIndExtra5Fns]; mlistC)
    · exact sfCbWrapperFns_sub_lkSfFullMod _ (by dsimp only [sfCbWrapperFns]; mlistC)

/-- Exit-free projection of `sfMasterTcCbEnv ro Ψ Γrem` (`EnvXFree` by definition, `0` mocks!). -/
@[expose] def sfIndCbBaseEnv (ro : RoState) (Ψ : CodeSpecEnv) (Γrem : Env) : Env :=
  fun f as bs xs m Q _ => sfMasterTcCbEnv ro Ψ Γrem f as bs xs m Q (fun _ _ _ _ => False)

/-- **Zero-Shadowing `730`-Fn Real Compiled `6`-Callback Execution Environment**:
folds `sfIndExtra5Fns` over `sfIndCbBaseEnv ro Ψ Γrem` with ZERO `Env.override` shadowing! -/
@[expose] def sfIndCbFullEnv (ro : RoState) (Ψ : CodeSpecEnv) (Γrem : Env) : Env :=
  foldFnEnv ro Ψ (sfIndCbBaseEnv ro Ψ Γrem) sfIndExtra5Fns

/-- Closed zero-mock `730`-fn environment (`Γrem := sfMasterBotRemEnv`, `0` mocks!). -/
@[expose] def sfIndCbClosedEnv (ro : RoState) (Ψ : CodeSpecEnv) : Env :=
  sfIndCbFullEnv ro Ψ sfMasterBotRemEnv

theorem sfIndCbBaseEnv_xFree (ro : RoState) (Ψ : CodeSpecEnv) (Γrem : Env) :
    EnvXFree (sfIndCbBaseEnv ro Ψ Γrem) :=
  fun _ _ _ _ _ _ _ _ h => h

theorem sfIndCbBaseEnv_sub_indCbFull (ro : RoState) (Ψ : CodeSpecEnv) (Γrem : Env)
    (hDom : EnvDomSub (sfIndCbBaseEnv ro Ψ Γrem) (sfMasterTcCbMod.fns.map Fn.name)) :
    EnvSub (sfIndCbBaseEnv ro Ψ Γrem) (sfIndCbFullEnv ro Ψ Γrem) := by
  intro f as bs xs m Q X h
  have hle := foldFnEnv_le (ro := ro) (Ψ := Ψ) (sfIndCbBaseEnv_xFree ro Ψ Γrem) hDom
    sfIndExtra5Fns_nodup (fun nm hnm => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hnm
      exact sfIndExtra5Fns_disjoint_master g hg)
  exact hle f as bs xs m Q X h

private theorem sfInd_has_of_fullEnv_wp {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    {pre suf : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hx0 : EnvXFree Γ₀) (hnot : f.name ∉ suf.map Fn.name)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro (foldFnEnv ro Ψ Γ₀ pre) Ψ f.body xs m Q (fun _ _ _ _ => False))
    (hxf : ∀ xs m Q X, S xs m Q X → S xs m Q (fun _ _ _ _ => False)) :
    (foldFnEnv ro Ψ Γ₀ (pre ++ f :: suf)).Has f.name S := by
  intro xs m Q X hs
  rw [foldFnEnv_append ro Ψ hx0 pre (f :: suf), foldFnEnv_cons, foldFnEnv_eq_of_not_mem hnot]
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, hwp xs m Q (hxf xs m Q X hs)⟩

private theorem sfInd_lift_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    {fns : List Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (hnot : g ∉ fns.map Fn.name) (h : Γ₀.Has g S)
    (hxf : ∀ xs m Q X, S xs m Q X → S xs m Q (fun _ _ _ _ => False)) :
    (foldFnEnv ro Ψ Γ₀ fns).Has g S := by
  intro xs m Q X hs
  rw [foldFnEnv_eq_of_not_mem hnot]
  exact h xs m Q (fun _ _ _ _ => False) (hxf xs m Q X hs)

private theorem cWrapExpE_mono_c {Γc : Env} {fn : Sym} {as : List Ty} {tc : BitVec 64}
    {mkArgs : BitVec 64 → Tup Val as} {m : Mem 64} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : cWrapExpE Γc fn as tc mkArgs m Q1 X1) (hi : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpE Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R0, hm0, rt, R1, hm1, hc⟩
  refine ⟨st, R0, hm0, rt, R1, hm1, cCall_mono hc fun ⟨ok, v, err, ⟨⟩⟩ m1 h1 => ?_⟩
  cases ok
  · simp only [↓reduceIte] at h1 ⊢
    rcases h1 with ⟨ce, Re, hme, hbr⟩
    refine ⟨ce, Re, hme, ?_⟩
    by_cases hce : ce = 0#32 ∧ err ≠ 0#32
    · rw [ite_eq_left hce] at hbr ⊢; exact cCall_mono hbr fun _ m2 hq => hi _ m2 hq
    · rw [ite_eq_right hce] at hbr ⊢; exact hi _ m1 hbr
  · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    exact cCall_mono h1 fun _ m2 hq => hi _ m2 hq

private theorem sfAsmCallSpec_core_wrapE_mono_c (Ψ : CodeSpecEnv) (Γalg : Env) {fn : Fn}
    (hcore : fn ∈ lkTcCoreRecFns)
    (hspec : ∀ Γc xs m Q X,
      lkTcCoreStepEnv Γc fn.name fn.as fn.rs xs m Q X →
      ∀ Q2 X2, (∀ r m', Q r m' → Q2 r m') →
      lkTcCoreStepEnv Γc fn.name fn.as fn.rs xs m Q2 X2) :
    SpecMono (sfAsmCallSpec Ψ Γalg fn.name fn.as fn.rs) := by
  intro xs m Q1 Q2 _ _ h himp
  have hfn : fn ∈ lkTcFullRecMod.fns := lkTcFullRecMod_mem_core hcore
  rcases (Env.override_pos (List.mem_map_of_mem hfn)).mp h with ⟨hsig, k, hk⟩ | ⟨hsig, _⟩
  · cases k with
    | zero => exact False.elim hk
    | succ k' =>
      refine sfAssemblyRec_envSub_full Ψ Γalg fn.name fn.as fn.rs xs m Q2 _
        (Or.inl ⟨hsig, k' + 1, ?_⟩)
      exact lkTcFullRecEnv_core_intro hcore
        (hspec _ xs m Q1 _ ((lkTcFullStepEnv_core hcore).mp hk) Q2 _ himp)
  · exfalso
    have hdisj :=
      (List.nodup_append.mp (lkTcFullRecMod_moduleRecOk (sfAssemblyExtEnv Ψ Γalg)).nodup).2.2
    obtain ⟨ex, hex, heq⟩ := List.mem_map.mp hsig
    exact hdisj fn.name (List.mem_map_of_mem hfn) ex.name (List.mem_map_of_mem hex)
      (congrArg Prod.fst heq).symm

private theorem sfAsmCallSpec_whnf_mono_c (Ψ : CodeSpecEnv) (Γalg : Env) :
    SpecMono (sfAsmCallSpec Ψ Γalg "lk_tc_whnf" [i64, i64] [i64]) :=
  sfAsmCallSpec_core_wrapE_mono_c Ψ Γalg (fn := lk_tc_whnf)
    (by dsimp only [lkTcCoreRecFns]; mlistC)
    (fun _ _ _ _ X1 h _ X2 hi => cWrapExpE_mono_c (X1 := X1) (X2 := X2) h hi)

private theorem sfAsmCallSpec_infer_mono_c (Ψ : CodeSpecEnv) (Γalg : Env) :
    SpecMono (sfAsmCallSpec Ψ Γalg "lk_tc_infer" [i64, i64] [i64]) :=
  sfAsmCallSpec_core_wrapE_mono_c Ψ Γalg (fn := lk_tc_infer)
    (by dsimp only [lkTcCoreRecFns]; mlistC)
    (fun _ _ _ _ X1 h _ X2 hi => cWrapExpE_mono_c (X1 := X1) (X2 := X2) h hi)

private theorem sfAsmCallSpec_ensureType_mono_c (Ψ : CodeSpecEnv) (Γalg : Env) :
    SpecMono (sfAsmCallSpec Ψ Γalg "lk_tc_ensure_type" [i64, i64] [i64]) :=
  sfAsmCallSpec_core_wrapE_mono_c Ψ Γalg (fn := lk_tc_ensure_type)
    (by dsimp only [lkTcCoreRecFns]; mlistC)
    (fun _ _ _ _ X1 h _ X2 hi => cWrapExpE_mono_c (X1 := X1) (X2 := X2) h hi)

private theorem wpRoInd_env_lift_xFalse_c {ro : RoState} {Γ1 Γ2 : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty}
    (hle : ∀ f as bs xs m0 P,
      Γ1 f as bs xs m0 P (fun _ _ _ _ => False) →
      Γ2 f as bs xs m0 P (fun _ _ _ _ => False))
    (e : Expr Val Cont rs) :
    ∀ {Q : Post rs} {X : XPost}, (∀ g cs ys m', X g cs ys m' → False) →
      ∀ m, wpRoInd ro Γ1 Ψ Q X e m → wpRoInd ro Γ2 Ψ Q X e m := by
  induction e using Expr.induct with
  | let_ op k ih =>
    intro Q X hX m h; dsimp only [wpRoInd] at h ⊢
    exact Op.wp_mono (fun r => ih r hX m) h
  | roAddr sym k ih =>
    intro Q X hX m ⟨p, hp, h⟩; exact ⟨p, hp, ih p hX m h⟩
  | fnAddr sym k ih =>
    intro Q X hX m ⟨p, hp, h⟩; exact ⟨p, hp, ih p hX m h⟩
  | load t a k ih =>
    intro Q X hX m ⟨v, hv, h⟩; exact ⟨v, hv, ih v hX m h⟩
  | store v a k ih =>
    intro Q X hX m ⟨hok, h⟩; exact ⟨hok, ih hX _ h⟩
  | call f args k ih =>
    intro Q X hX m ⟨P, E, hG, hP, hE⟩
    have hEq : E = fun _ _ _ _ => False :=
      funext fun g => funext fun cs => funext fun ys => funext fun m' =>
        propext ⟨fun he => hX g cs ys m' (hE g cs ys m' he), False.elim⟩
    subst hEq
    exact ⟨P, fun _ _ _ _ => False, hle _ _ _ _ m P hG, fun r m' hr => ih r hX m' (hP r m' hr), hE⟩
  | callTable tbl idx args k ih =>
    intro Q X hX m ⟨f, hf, P, E, hG, hP, hE⟩
    have hEq : E = fun _ _ _ _ => False :=
      funext fun g => funext fun cs => funext fun ys => funext fun m' =>
        propext ⟨fun he => hX g cs ys m' (hE g cs ys m' he), False.elim⟩
    subst hEq
    exact ⟨f, hf, P, fun _ _ _ _ => False, hle _ _ _ _ m P hG,
      fun r m' hr => ih r hX m' (hP r m' hr), hE⟩
  | callInd fn args k ih =>
    intro Q X hX m ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hG, fun r m' hr => ih r hX m' (hP r m' hr), hE⟩
  | stackalloc size align body k ihb ihk =>
    intro Q X hX m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
    have hXsep : ∀ g cs ys m_out, (X g cs ys ⋆ region p size) m_out → False :=
      fun g cs ys _ hm' => let ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm'; hX g cs ys _ h1
    have hdone0 : ∀ res m_out,
        (∃ m', (Eq m' ⋆ region p size) m_out ∧ wpRoInd ro Γ1 Ψ Q X (k res) m') → done res m_out :=
      fun res m_out ⟨m', hm', hk⟩ => hdone res m_out ⟨m', hm', ihk res hX m' hk⟩
    exact ihb p done hXsep m_all (h p bs hal hlen hdisj m_all hm done hdone0)
  | jnz c t e iht ihe =>
    intro Q X hX m h; exact ⟨fun hc => iht hX m (h.1 hc), fun hc => ihe hX m (h.2 hc)⟩
  | jump _ _ => intro _ _ _ _ h; exact h
  | ret _ => intro _ _ _ _ h; exact h
  | exit _ _ => intro _ _ _ _ h; exact h
  | hlt => intro _ _ _ _ h; exact h
  | group bodies k ihb ihk =>
    intro Q X hX m h Js hc
    refine ihk Js hX m (h Js ?_)
    rw [closedRoInd_iff] at hc ⊢
    exact fun i xs m' hb => hc i xs m' (ihb Js i xs hX m' hb)

private theorem sfInd_has_asm_in_base (ro : RoState) (Ψ : CodeSpecEnv)
    {nm : Sym} {as bs : List Ty} (hni : nm ∉ sfCbWrapperFns.map Fn.name) :
    (sfIndCbBaseEnv ro Ψ sfMasterBotRemEnv).Has nm
      (sfAsmCallSpec Ψ (envOr (sfAlgAllCompiledEnv Ψ) sfMasterBotRemEnv) nm as bs) := by
  intro xs m Q _ hs
  refine sfCbFullEnv_alg_sub_master ro Ψ sfMasterBotRemEnv nm as bs xs m Q _ ?_
  exact sfCbFullEnv_lift_assembly ro Ψ _ hni hs

/-- **Closed `730`-Fn Zero-Mock Soundness (`sfIndCbClosedEnv_sound`)**:
every call satisfied by `sfIndCbClosedEnv ro Ψ` (`Γrem := sfMasterBotRemEnv`, `0` mocks,
`0` shadowing!) executes a real compiled `f ∈ sfIndCbFullMod.fns` (`730` unique C0 fns)! -/
theorem sfIndCbClosedEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfIndCbClosedEnv ro Ψ nm as bs xs m Q X →
      ∃ f ∈ sfIndCbFullMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfIndCbClosedEnv ro Ψ) Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X := by
  have hX0 := sfIndCbBaseEnv_xFree ro Ψ sfMasterBotRemEnv
  have hDom0 : EnvDomSub (sfIndCbBaseEnv ro Ψ sfMasterBotRemEnv)
      (sfMasterTcCbMod.fns.map Fn.name) := fun nm as bs xs m Q _ h => by
    obtain ⟨f, hf, hfn, _, _, _⟩ := sfMasterTcCbEnv_sound ro Ψ hΨM nm as bs xs m Q _ h
    exact hfn ▸ List.mem_map_of_mem hf
  have hDisj : ∀ nm ∈ sfIndExtra5Fns.map Fn.name, nm ∉ sfMasterTcCbMod.fns.map Fn.name := by
    intro nm hnm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hnm
    exact sfIndExtra5Fns_disjoint_master f hf
  intro nm as bs xs m Q X h
  by_cases hIn5 : nm ∈ sfIndExtra5Fns.map Fn.name
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      foldFnEnv_mem_sound_c hX0 hDom0 sfIndExtra5Fns_nodup hDisj nm as bs xs m Q X hIn5 h
    exact ⟨f, List.mem_append_right _ hf, hfn, has, hrs, hwp⟩
  · dsimp only [sfIndCbClosedEnv, sfIndCbFullEnv] at h
    rw [foldFnEnv_eq_of_not_mem hIn5] at h
    obtain ⟨f, hf, hfn, has, hrs, hwp⟩ := sfMasterTcCbEnv_sound ro Ψ hΨM nm as bs xs m Q _ h
    have hSub := sfIndCbBaseEnv_sub_indCbFull ro Ψ sfMasterBotRemEnv hDom0
    have hwpLift : Func.wpRoInd ro (sfIndCbClosedEnv ro Ψ) Ψ f.body (has ▸ xs) m
        (fun r m' => Q (hrs ▸ r) m') (fun _ _ _ _ => False) :=
      wpRoInd_env_lift_xFalse_c (Γ1 := sfMasterTcCbClosedEnv ro Ψ)
        (fun g a b y m0 P hg => hSub g a b y m0 P (fun _ _ _ _ => False) hg)
        (f.body Val Cont (has ▸ xs)) (fun _ _ _ _ hf => False.elim hf) m hwp
    exact ⟨f, List.mem_append_left _ hf, hfn, has, hrs,
      wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ hg => hg)
        (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq)
        (fun _ _ _ _ hf => False.elim hf) _ m hwpLift⟩

/-- Direct `.Has` extraction of ALL **`6/6`** real compiled C0 `lk_sf_ind_*` callbacks inside
`sfIndCbClosedEnv ro Ψ` (`0` mocks, `0` shadowing!). -/
theorem sfIndCbClosedEnv_has_all6_ind_callbacks (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    let Γ := sfIndCbClosedEnv ro Ψ
    let Γalg := envOr (sfAlgAllCompiledEnv Ψ) sfMasterBotRemEnv
    Γ.Has "lk_sf_ind_whnf"
      (lkSfIndUnarySpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_whnf" [i64, i64] [i64]) sfCbFreeTcSpec) ∧
    Γ.Has "lk_sf_ind_infer"
      (lkSfIndUnarySpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_infer" [i64, i64] [i64]) sfCbFreeTcSpec) ∧
    Γ.Has "lk_sf_ind_check"
      (lkSfIndCheckSpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_check" [i64, i64, i64] [i64]) sfCbFreeTcSpec) ∧
    Γ.Has "lk_sf_ind_ensure_sort"
      (lkSfIndEnsureSortSpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_ensure_sort" [i64, i64, i64] [i64]) sfCbFreeTcSpec) ∧
    Γ.Has "lk_sf_ind_ensure_type"
      (lkSfIndUnarySpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_ensure_type" [i64, i64] [i64]) sfCbFreeTcSpec) ∧
    Γ.Has "lk_sf_ind_is_def_eq"
      (lkSfIndIsDefEqSpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_is_def_eq" [i64, i64, i64] [i32]) sfCbFreeTcSpec) := by
  intro Γ Γalg
  have hX0 := sfIndCbBaseEnv_xFree ro Ψ sfMasterBotRemEnv
  have hDom0 : EnvDomSub (sfIndCbBaseEnv ro Ψ sfMasterBotRemEnv)
      (sfMasterTcCbMod.fns.map Fn.name) := fun nm as bs xs m Q _ h => by
    obtain ⟨f, hf, hfn, _, _, _⟩ := sfMasterTcCbEnv_sound ro Ψ hΨM nm as bs xs m Q _ h
    exact hfn ▸ List.mem_map_of_mem hf
  have hSub0 : EnvSub (sfIndCbBaseEnv ro Ψ sfMasterBotRemEnv) Γ :=
    sfIndCbBaseEnv_sub_indCbFull ro Ψ sfMasterBotRemEnv hDom0
  have h9 := sfMasterTcCbEnv_has_all9_wrappers ro Ψ sfMasterBotRemEnv
  have hMap0 : (sfIndCbBaseEnv ro Ψ sfMasterBotRemEnv).Has "lk_sf_tc_err_to_ad_err"
      lkSfTcErrToAdErrSpec := fun xs m Q _ hs => h9.1 xs m Q _ hs
  have hAl0 : (sfIndCbBaseEnv ro Ψ sfMasterBotRemEnv).Has "lk_sf_alloc_tc"
      sfCbAllocTcSpec := fun xs m Q _ hs => h9.2.2.1 xs m Q _ hs
  have hFr0 : (sfIndCbBaseEnv ro Ψ sfMasterBotRemEnv).Has "lk_sf_free_tc"
      sfCbFreeTcSpec := fun xs m Q _ hs => h9.2.2.2.1 xs m Q _ hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Γ sfIndCbClosedEnv sfIndCbFullEnv sfIndExtra5Fns
    change (foldFnEnv ro Ψ _ ([] ++ lk_sf_ind_whnf :: _)).Has _ _
    refine sfInd_has_of_fullEnv_wp hX0 (by decide) (fun xs m Q hs =>
      FullWpCanon.func_wp_to_wpRoInd
        (lk_sf_ind_whnf_wp _ sfCbAllocTcSpec_mono
          (sfAsmCallSpec_whnf_mono_c Ψ Γalg) sfCbFreeTcSpec_mono
          hAl0 (sfInd_has_asm_in_base ro Ψ (by decide)) hMap0 hFr0 xs m Q _ hs))
      (fun _ _ _ _ h => h)
  · unfold Γ sfIndCbClosedEnv sfIndCbFullEnv sfIndExtra5Fns
    change (foldFnEnv ro Ψ _ ([lk_sf_ind_whnf] ++ lk_sf_ind_infer :: _)).Has _ _
    refine sfInd_has_of_fullEnv_wp hX0 (by decide) (fun xs m Q hs =>
      FullWpCanon.func_wp_to_wpRoInd
        (lk_sf_ind_infer_wp _ sfCbAllocTcSpec_mono
          (sfAsmCallSpec_infer_mono_c Ψ Γalg) sfCbFreeTcSpec_mono
          (sfInd_lift_prev (by decide) hAl0 (fun _ _ _ _ h => h))
          (sfInd_lift_prev (by decide) (sfInd_has_asm_in_base ro Ψ (by decide))
            (fun _ _ _ _ h => h))
          (sfInd_lift_prev (by decide) hMap0 (fun _ _ _ _ h => h))
          (sfInd_lift_prev (by decide) hFr0 (fun _ _ _ _ h => h)) xs m Q _ hs))
      (fun _ _ _ _ h => h)
  · unfold Γ sfIndCbClosedEnv sfIndCbFullEnv sfIndExtra5Fns
    change (foldFnEnv ro Ψ _ ([lk_sf_ind_whnf, lk_sf_ind_infer] ++ lk_sf_ind_check :: _)).Has _ _
    refine sfInd_has_of_fullEnv_wp hX0 (by decide) (fun xs m Q hs =>
      FullWpCanon.func_wp_to_wpRoInd
        (lk_sf_ind_check_wp _ sfCbAllocTcSpec_mono
          (sfAsmCallSpec_check_mono Ψ Γalg) sfCbFreeTcSpec_mono
          (sfInd_lift_prev (by decide) hAl0 (fun _ _ _ _ h => h))
          (sfInd_lift_prev (by decide) (sfInd_has_asm_in_base ro Ψ (by decide))
            (fun _ _ _ _ h => h))
          (sfInd_lift_prev (by decide) hMap0 (fun _ _ _ _ h => h))
          (sfInd_lift_prev (by decide) hFr0 (fun _ _ _ _ h => h)) xs m Q _ hs))
      (fun _ _ _ _ h => h)
  · unfold Γ sfIndCbClosedEnv sfIndCbFullEnv sfIndExtra5Fns
    change (foldFnEnv ro Ψ _
      ([lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check] ++ lk_sf_ind_ensure_sort :: _)).Has _ _
    refine sfInd_has_of_fullEnv_wp hX0 (by decide) (fun xs m Q hs =>
      FullWpCanon.func_wp_to_wpRoInd
        (lk_sf_ind_ensure_sort_wp _ sfCbAllocTcSpec_mono
          (sfAsmCallSpec_ensureSort_mono Ψ Γalg) sfCbFreeTcSpec_mono
          (sfInd_lift_prev (by decide) hAl0 (fun _ _ _ _ h => h))
          (sfInd_lift_prev (by decide) (sfInd_has_asm_in_base ro Ψ (by decide))
            (fun _ _ _ _ h => h))
          (sfInd_lift_prev (by decide) hMap0 (fun _ _ _ _ h => h))
          (sfInd_lift_prev (by decide) hFr0 (fun _ _ _ _ h => h)) xs m Q _ hs))
      (fun _ _ _ _ h => h)
  · unfold Γ sfIndCbClosedEnv sfIndCbFullEnv sfIndExtra5Fns
    change (foldFnEnv ro Ψ _
      ([lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort] ++
       lk_sf_ind_ensure_type :: [])).Has _ _
    refine sfInd_has_of_fullEnv_wp hX0 (by decide) (fun xs m Q hs =>
      FullWpCanon.func_wp_to_wpRoInd
        (lk_sf_ind_ensure_type_wp _ sfCbAllocTcSpec_mono
          (sfAsmCallSpec_ensureType_mono_c Ψ Γalg) sfCbFreeTcSpec_mono
          (sfInd_lift_prev (by decide) hAl0 (fun _ _ _ _ h => h))
          (sfInd_lift_prev (by decide) (sfInd_has_asm_in_base ro Ψ (by decide))
            (fun _ _ _ _ h => h))
          (sfInd_lift_prev (by decide) hMap0 (fun _ _ _ _ h => h))
          (sfInd_lift_prev (by decide) hFr0 (fun _ _ _ _ h => h)) xs m Q _ hs))
      (fun _ _ _ _ h => h)
  · intro xs m Q X hs
    exact hSub0 _ _ _ xs m Q X (h9.2.2.2.2.1 xs m Q _ hs)

/-! ## 2. Populated-Cache Clearing (`e.state = 1#32` / `1#64` in `ind_st`) over `LkTwoZoneExtInv` -/

/-- Exact drop-safety witness for one cached pointer (`0`, scalar, or non-last-ref heap object):
drops the cache's refcount cleanly via real `lkDecCoreSpec` while preserving `H ⊆_heap H'`. -/
@[expose] def SfCachePtrDropSafe (H H' : LkHeapMap) (p : BitVec 64) : Prop :=
  ((p = 0#64 ∨ isTaggedScalar p = true) ∧ H' = H) ∨
  ∃ (o : LkHeapObj), H p = some o ∧ lkRcIsLastRef o.hdr.rc = false ∧
    H' = H.insert p { o with hdr := lkDecRc1 o.hdr }

theorem sfCachePtrDropSafe_le {H H' : LkHeapMap} {p : BitVec 64}
    (h : SfCachePtrDropSafe H H' p) : H ⊆_heap H' := by
  rcases h with ⟨_, hEq⟩ | ⟨o, ho, _, rfl⟩
  · exact hEq ▸ LkHeapLe.refl H
  · intro q obj _ hq
    by_cases hqp : q = p
    · subst q; rw [ho] at hq; injection hq with hq; subst hq
      refine ⟨{ o with hdr := lkDecRc1 o.hdr }, by simp [LkHeapMap.insert], rfl, ?_, ?_, ?_⟩ <;>
      · unfold lkDecRc1; split
        · rfl
        · split <;> rfl
    · exact ⟨obj, by simp [LkHeapMap.insert, hqp, hq], rfl, rfl, rfl, rfl⟩

/-- Single real `lkDecCoreSpec` step for any `SfCachePtrDropSafe H H' p` directly over
`LkTwoZoneExtInv`! -/
theorem sfInd_dec_cachePtr_twoZoneExt {rt p : BitVec 64} {H H' : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hSafe : SfCachePtrDropSafe H H' p)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ rc m', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (rc, ()) m') :
    lkDecCoreSpec (rt, p, ()) m Q X := by
  rcases hSafe with ⟨hsk, rfl⟩ | ⟨obj, ho, hNotLast, rfl⟩
  · right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left hsk]; exact hQ 0#32 m hm
  · rcases sep_pure_l.mp hm with ⟨_, hmC⟩
    obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hmC :
      (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
    have hWf := w.objWf p obj (Or.inl ho)
    have hp0 : p ≠ 0#64 := hWf.1
    have hsc : isTaggedScalar p = false := hWf.2.1
    have hrc0 : obj.hdr.rc ≠ 0#32 := hWf.2.2.2.1
    right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_right (by simp [hp0, hsc])]
    have hDecProps : (lkDecRc1 obj.hdr).rc ≠ 0#32 ∧ (lkDecRc1 obj.hdr).tag = obj.hdr.tag ∧
        (lkDecRc1 obj.hdr).other = obj.hdr.other := by
      unfold lkDecRc1; split
      · refine ⟨fun he => ?_, rfl, rfl⟩
        have hnat := congrArg BitVec.toNat he
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hnat; omega
      · split
        · refine ⟨fun he => ?_, rfl, rfl⟩
          have hnat := congrArg BitVec.toNat he
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
          have : 0 < lkRcStickyDrop.toNat := by decide
          have : (0xFFFFFFFF : Nat) < 2 ^ 32 := by decide
          omega
        · exact ⟨hrc0, rfl, rfl⟩
    obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr (hdr' := lkDecRc1 obj.hdr) ho
      hDecProps.1 hDecProps.2.1 hDecProps.2.2 (by fperm hmC :
        (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
          (LkPersistMem LkPersistMap.empty ⋆ F)) m)
    refine ⟨obj.hdr, G, hNotLast, hmG, fun m1 hm1 => ?_⟩
    have hm1C := hRe m1 hm1
    exact hQ 0#32 m1 (sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hm1C⟩)

/-- Spatial array of `LkExprMapSlot` entries starting at `base + i * 24` (`24` B per slot). -/
@[expose] def lkExprMapSlotsMem (es : BitVec 64) (i : Nat) : List LkExprMapSlot → Mem 64 → Prop
  | [] => emp
  | s :: ss => s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ lkExprMapSlotsMem es (i + 1) ss

/-- Spatial array of `LkExprPsetSlot` entries starting at `base + i * 32` (`32` B per slot). -/
@[expose] def lkExprPsetSlotsMem (es : BitVec 64) (i : Nat) : List LkExprPsetSlot → Mem 64 → Prop
  | [] => emp
  | s :: ss => s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ lkExprPsetSlotsMem es (i + 1) ss

/-- Inductive populated-cache drop chain over a list of `LkExprMapSlot`s: for every slot with
**`s.st = 1#32` (populated!)**, drops `s.key` then `s.val` via `SfCachePtrDropSafe`; skips
non-populated slots (`s.st ≠ 1#32`). -/
inductive SfExprMapClearSafe : LkHeapMap → LkHeapMap → List LkExprMapSlot → Prop where
  | nil (H : LkHeapMap) : SfExprMapClearSafe H H []
  | consEmpty {H H' : LkHeapMap} {s : LkExprMapSlot} {ss : List LkExprMapSlot} :
      s.st ≠ 1#32 → SfExprMapClearSafe H H' ss → SfExprMapClearSafe H H' (s :: ss)
  | consPop {H H1 H2 H' : LkHeapMap} {s : LkExprMapSlot} {ss : List LkExprMapSlot} :
      s.st = 1#32 → SfCachePtrDropSafe H H1 s.key → SfCachePtrDropSafe H1 H2 s.val →
      SfExprMapClearSafe H2 H' ss → SfExprMapClearSafe H H' (s :: ss)

/-- Inductive populated-cache drop chain over a list of `LkExprPsetSlot`s: for every slot with
**`s.st = 1#64` (populated!)**, drops `s.a` then `s.b` via `SfCachePtrDropSafe`; skips
non-populated slots (`s.st ≠ 1#64`). -/
inductive SfExprPsetClearSafe : LkHeapMap → LkHeapMap → List LkExprPsetSlot → Prop where
  | nil (H : LkHeapMap) : SfExprPsetClearSafe H H []
  | consEmpty {H H' : LkHeapMap} {s : LkExprPsetSlot} {ss : List LkExprPsetSlot} :
      s.st ≠ 1#64 → SfExprPsetClearSafe H H' ss → SfExprPsetClearSafe H H' (s :: ss)
  | consPop {H H1 H2 H' : LkHeapMap} {s : LkExprPsetSlot} {ss : List LkExprPsetSlot} :
      s.st = 1#64 → SfCachePtrDropSafe H H1 s.a → SfCachePtrDropSafe H1 H2 s.b →
      SfExprPsetClearSafe H2 H' ss → SfExprPsetClearSafe H H' (s :: ss)

/-- Post-clear slot array: every populated slot (`s.st = 1#32`) is overwritten by
`LkExprMapSlot.empty`; non-populated slots are untouched (matching `lkExprMapClearLoop`!). -/
@[expose] def clearMapSlots : List LkExprMapSlot → List LkExprMapSlot
  | [] => []
  | s :: ss => (if s.st = 1#32 then LkExprMapSlot.empty else s) :: clearMapSlots ss

/-- Post-clear pset slot array: every populated slot (`s.st = 1#64`) is overwritten by
`LkExprPsetSlot.empty`; non-populated slots are untouched (matching `lkExprPsetClearLoop`!). -/
@[expose] def clearPsetSlots : List LkExprPsetSlot → List LkExprPsetSlot
  | [] => []
  | s :: ss => (if s.st = 1#64 then LkExprPsetSlot.empty else s) :: clearPsetSlots ss

theorem clearMapSlots_length (ss : List LkExprMapSlot) : (clearMapSlots ss).length = ss.length := by
  induction ss with | nil => rfl | cons _ _ ih => simp [clearMapSlots, ih]

theorem clearPsetSlots_length (ss : List LkExprPsetSlot) :
    (clearPsetSlots ss).length = ss.length := by
  induction ss with | nil => rfl | cons _ _ ih => simp [clearPsetSlots, ih]

theorem clearMapSlots_none_pop (ss : List LkExprMapSlot) :
    ∀ s ∈ clearMapSlots ss, s.st ≠ 1#32 := by
  induction ss with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
    intro s hm; simp only [clearMapSlots, List.mem_cons] at hm
    rcases hm with rfl | hrest
    · by_cases h1 : a.st = 1#32
      · rw [ite_eq_left h1]; decide
      · rw [ite_eq_right h1]; exact h1
    · exact ih s hrest

theorem clearPsetSlots_none_pop (ss : List LkExprPsetSlot) :
    ∀ s ∈ clearPsetSlots ss, s.st ≠ 1#64 := by
  induction ss with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
    intro s hm; simp only [clearPsetSlots, List.mem_cons] at hm
    rcases hm with rfl | hrest
    · by_cases h1 : a.st = 1#64
      · rw [ite_eq_left h1]; decide
      · rw [ite_eq_right h1]; exact h1
    · exact ih s hrest

theorem sfExprMapClearSafe_le {H H' : LkHeapMap} {ss : List LkExprMapSlot}
    (h : SfExprMapClearSafe H H' ss) : H ⊆_heap H' := by
  induction h with
  | nil _ => exact LkHeapLe.refl _
  | consEmpty _ _ ih => exact ih
  | consPop _ h1 h2 _ ih =>
    exact (sfCachePtrDropSafe_le h1).trans ((sfCachePtrDropSafe_le h2).trans ih)

theorem sfExprPsetClearSafe_le {H H' : LkHeapMap} {ss : List LkExprPsetSlot}
    (h : SfExprPsetClearSafe H H' ss) : H ⊆_heap H' := by
  induction h with
  | nil _ => exact LkHeapLe.refl _
  | consEmpty _ _ ih => exact ih
  | consPop _ h1 h2 _ ih =>
    exact (sfCachePtrDropSafe_le h1).trans ((sfCachePtrDropSafe_le h2).trans ih)

/-- **Populated `LkExprMap` Clear Loop (`sfInd_exprMapClearLoop_populated`)**:
walks real `lkExprMapClearLoop` across ANY `slots : List LkExprMapSlot` containing populated
entries (`s.st = 1#32`), executing real `lkDecCoreSpec` on `(s.key, s.val)` and overwriting every
populated slot with `LkExprMapSlot.empty`! -/
theorem sfInd_exprMapClearLoop_populated {rt es : BitVec 64} {ext : AllocMap} :
    ∀ (i : Nat) {H H' : LkHeapMap} (slots : List LkExprMapSlot) {F : Mem 64 → Prop} {m : Mem 64}
      {k : Mem 64 → Prop},
      SfExprMapClearSafe H H' slots →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ lkExprMapSlotsMem es i slots ⋆ F) m →
      (∀ m', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
          lkExprMapSlotsMem es i (clearMapSlots slots) ⋆ F) m' → k m') →
      lkExprMapClearLoop rt es i slots k m := by
  intro i H H' slots F m k hSafe
  induction hSafe generalizing i F m k with
  | nil H0 =>
    intro hm hk; dsimp only [lkExprMapClearLoop, clearMapSlots, lkExprMapSlotsMem] at hm hk ⊢
    exact hk m hm
  | @consEmpty H0 H1 s ss hne _ ih =>
    intro hm hk
    dsimp only [lkExprMapClearLoop, lkExprMapSlotsMem, clearMapSlots] at hm hk ⊢
    rw [ite_eq_right hne] at hk ⊢
    refine ⟨⟨LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ lkExprMapSlotsMem es (i + 1) ss ⋆ F,
      by fperm hm⟩, ?_⟩
    exact ih (i + 1) (F := s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ F) (by fperm hm)
      fun m' hm' => hk m' (by fperm hm')
  | @consPop H0 H1 H2 H3 s ss heq hK hV _ ih =>
    intro hm hk
    dsimp only [lkExprMapClearLoop, lkExprMapSlotsMem, clearMapSlots] at hm hk ⊢
    rw [ite_eq_left heq] at hk ⊢
    refine ⟨⟨LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ lkExprMapSlotsMem es (i + 1) ss ⋆ F,
      by fperm hm⟩, ?_⟩
    refine sfInd_dec_cachePtr_twoZoneExt hK
      (F := s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ lkExprMapSlotsMem es (i + 1) ss ⋆ F)
      (by fperm hm) fun _ m1 hm1 => ?_
    refine ⟨⟨LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ lkExprMapSlotsMem es (i + 1) ss ⋆ F,
      by fperm hm1⟩, ?_⟩
    refine sfInd_dec_cachePtr_twoZoneExt hV
      (F := s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ lkExprMapSlotsMem es (i + 1) ss ⋆ F)
      hm1 fun _ m2 hm2 => ?_
    refine ⟨LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ lkExprMapSlotsMem es (i + 1) ss ⋆ F,
      by fperm hm2, fun m3 hm3 => ?_⟩
    exact ih (i + 1)
      (F := LkExprMapSlot.empty.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ F)
      (by fperm hm3) fun m4 hm4 => hk m4 (by fperm hm4)

/-- **Populated `LkExprPset` Clear Loop (`sfInd_exprPsetClearLoop_populated`)**:
walks real `lkExprPsetClearLoop` across ANY `slots : List LkExprPsetSlot` containing populated
entries (`s.st = 1#64`), executing real `lkDecCoreSpec` on `(s.a, s.b)` and overwriting every
populated slot with `LkExprPsetSlot.empty`! -/
theorem sfInd_exprPsetClearLoop_populated {rt es : BitVec 64} {ext : AllocMap} :
    ∀ (i : Nat) {H H' : LkHeapMap} (slots : List LkExprPsetSlot) {F : Mem 64 → Prop} {m : Mem 64}
      {k : Mem 64 → Prop},
      SfExprPsetClearSafe H H' slots →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ lkExprPsetSlotsMem es i slots ⋆ F) m →
      (∀ m', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
          lkExprPsetSlotsMem es i (clearPsetSlots slots) ⋆ F) m' → k m') →
      lkExprPsetClearLoop rt es i slots k m := by
  intro i H H' slots F m k hSafe
  induction hSafe generalizing i F m k with
  | nil H0 =>
    intro hm hk; dsimp only [lkExprPsetClearLoop, clearPsetSlots, lkExprPsetSlotsMem] at hm hk ⊢
    exact hk m hm
  | @consEmpty H0 H1 s ss hne _ ih =>
    intro hm hk
    dsimp only [lkExprPsetClearLoop, lkExprPsetSlotsMem, clearPsetSlots] at hm hk ⊢
    rw [ite_eq_right hne] at hk ⊢
    refine ⟨⟨LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ lkExprPsetSlotsMem es (i + 1) ss ⋆ F,
      by fperm hm⟩, ?_⟩
    exact ih (i + 1) (F := s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ F) (by fperm hm)
      fun m' hm' => hk m' (by fperm hm')
  | @consPop H0 H1 H2 H3 s ss heq hA hB _ ih =>
    intro hm hk
    dsimp only [lkExprPsetClearLoop, lkExprPsetSlotsMem, clearPsetSlots] at hm hk ⊢
    rw [ite_eq_left heq] at hk ⊢
    refine ⟨⟨LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ lkExprPsetSlotsMem es (i + 1) ss ⋆ F,
      by fperm hm⟩, ?_⟩
    refine sfInd_dec_cachePtr_twoZoneExt hA
      (F := s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ lkExprPsetSlotsMem es (i + 1) ss ⋆ F)
      (by fperm hm) fun _ m1 hm1 => ?_
    refine ⟨⟨LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ lkExprPsetSlotsMem es (i + 1) ss ⋆ F,
      by fperm hm1⟩, ?_⟩
    refine sfInd_dec_cachePtr_twoZoneExt hB
      (F := s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ lkExprPsetSlotsMem es (i + 1) ss ⋆ F)
      hm1 fun _ m2 hm2 => ?_
    refine ⟨LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ lkExprPsetSlotsMem es (i + 1) ss ⋆ F,
      by fperm hm2, fun m3 hm3 => ?_⟩
    exact ih (i + 1)
      (F := LkExprPsetSlot.empty.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ F)
      (by fperm hm3) fun m4 hm4 => hk m4 (by fperm hm4)

/-- State of one `LkExprMap` inside `LkTcState`: either unallocated (`es = 0#64`) or backed by an
allocated slot array `slots` (allowing arbitrarily many populated `s.st = 1#32` entries!). -/
structure SfIndMapState where
  es    : BitVec 64
  cap   : BitVec 64
  len   : BitVec 64
  slots : List LkExprMapSlot

@[expose] def SfIndMapState.wf (c : SfIndMapState) : Prop :=
  c.es ≠ 0#64 → c.slots.length = c.cap.toNat ∧ c.cap.toNat * 24 < 2 ^ 64

@[expose] def SfIndMapState.mem (mp : BitVec 64) (c : SfIndMapState) : Mem 64 → Prop :=
  lkExprMapMem mp c.es c.cap c.len ⋆
    if c.es = 0#64 then emp else lkExprMapSlotsMem c.es 0 c.slots

@[expose] def SfIndMapState.cleared (c : SfIndMapState) : SfIndMapState :=
  { c with len := 0#64, slots := if c.es = 0#64 then c.slots else clearMapSlots c.slots }

@[expose] def SfIndMapState.clearSafe (H H' : LkHeapMap) (c : SfIndMapState) : Prop :=
  if c.es = 0#64 then H' = H else SfExprMapClearSafe H H' c.slots

theorem sfInd_exprMapClear_populated {rt mp : BitVec 64} {c : SfIndMapState}
    {H H' : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hwf : c.wf) (hSafe : c.clearSafe H H')
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ c.mem mp ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ c.cleared.mem mp ⋆ F) m' →
      Q () m') :
    lkExprMapClearSpec (rt, mp, ()) m Q X := by
  dsimp only [lkExprMapClearSpec, SfIndMapState.mem, SfIndMapState.cleared,
    SfIndMapState.clearSafe] at hSafe hm hQ ⊢
  by_cases hes : c.es = 0#64
  · rw [ite_eq_left hes] at hSafe hm hQ
    rw [hSafe] at hQ
    refine ⟨c.es, c.cap, c.len, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F,
      by rw [sep_emp] at hm; fperm hm, ?_⟩
    rw [ite_eq_left hes]
    intro m1 hm1; exact hQ m1 (by rw [sep_emp]; fperm hm1)
  · rw [ite_eq_right hes] at hSafe hm hQ
    obtain ⟨hlen, hfit⟩ := hwf hes
    refine ⟨c.es, c.cap, c.len,
      LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ lkExprMapSlotsMem c.es 0 c.slots ⋆ F,
      by fperm hm, ?_⟩
    rw [ite_eq_right hes]
    refine ⟨c.slots, hlen, hfit, ?_⟩
    refine sfInd_exprMapClearLoop_populated 0 c.slots hSafe
      (F := lkExprMapMem mp c.es c.cap c.len ⋆ F) (by fperm hm) fun m1 hm1 => ?_
    refine ⟨c.len, LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      lkExprMapSlotsMem c.es 0 (clearMapSlots c.slots) ⋆ cell64 mp c.es ⋆
      cell64 (mp + 8#64) c.cap ⋆ F, by unfold lkExprMapMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    exact hQ m2 (by rw [ite_eq_right hes]; unfold lkExprMapMem; fperm hm2)

/-- State of one `LkExprPairSet` inside `LkTcState` (allowing populated `s.st = 1#64` entries!). -/
structure SfIndPsetState where
  es    : BitVec 64
  cap   : BitVec 64
  len   : BitVec 64
  slots : List LkExprPsetSlot

@[expose] def SfIndPsetState.wf (c : SfIndPsetState) : Prop :=
  c.es ≠ 0#64 → c.slots.length = c.cap.toNat ∧ c.cap.toNat * 32 < 2 ^ 64

@[expose] def SfIndPsetState.mem (sp : BitVec 64) (c : SfIndPsetState) : Mem 64 → Prop :=
  lkExprPsetMem sp c.es c.cap c.len ⋆
    if c.es = 0#64 then emp else lkExprPsetSlotsMem c.es 0 c.slots

@[expose] def SfIndPsetState.cleared (c : SfIndPsetState) : SfIndPsetState :=
  { c with len := 0#64, slots := if c.es = 0#64 then c.slots else clearPsetSlots c.slots }

@[expose] def SfIndPsetState.clearSafe (H H' : LkHeapMap) (c : SfIndPsetState) : Prop :=
  if c.es = 0#64 then H' = H else SfExprPsetClearSafe H H' c.slots

theorem sfInd_exprPsetClear_populated {rt sp : BitVec 64} {c : SfIndPsetState}
    {H H' : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hwf : c.wf) (hSafe : c.clearSafe H H')
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ c.mem sp ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ c.cleared.mem sp ⋆ F) m' →
      Q () m') :
    lkExprPsetClearSpec (rt, sp, ()) m Q X := by
  dsimp only [lkExprPsetClearSpec, SfIndPsetState.mem, SfIndPsetState.cleared,
    SfIndPsetState.clearSafe] at hSafe hm hQ ⊢
  by_cases hes : c.es = 0#64
  · rw [ite_eq_left hes] at hSafe hm hQ
    rw [hSafe] at hQ
    refine ⟨c.es, c.cap, c.len, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F,
      by rw [sep_emp] at hm; fperm hm, ?_⟩
    rw [ite_eq_left hes]
    intro m1 hm1; exact hQ m1 (by rw [sep_emp]; fperm hm1)
  · rw [ite_eq_right hes] at hSafe hm hQ
    obtain ⟨hlen, hfit⟩ := hwf hes
    refine ⟨c.es, c.cap, c.len,
      LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ lkExprPsetSlotsMem c.es 0 c.slots ⋆ F,
      by fperm hm, ?_⟩
    rw [ite_eq_right hes]
    refine ⟨c.slots, hlen, hfit, ?_⟩
    refine sfInd_exprPsetClearLoop_populated 0 c.slots hSafe
      (F := lkExprPsetMem sp c.es c.cap c.len ⋆ F) (by fperm hm) fun m1 hm1 => ?_
    refine ⟨c.len, LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      lkExprPsetSlotsMem c.es 0 (clearPsetSlots c.slots) ⋆ cell64 sp c.es ⋆
      cell64 (sp + 8#64) c.cap ⋆ F, by unfold lkExprPsetMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    exact hQ m2 (by rw [ite_eq_right hes]; unfold lkExprPsetMem; fperm hm2)

/-- Complete `7`-cache state of `ind_st : LkTcState` (`5` `LkExprMap`s at `+40,+64,+88,+112,+136`
+ `2` `LkExprPairSet`s at `+160,+184`), supporting arbitrarily populated `e.state = 1#32` / `1#64`
entries! -/
structure SfIndTcCaches7 where
  m0 : SfIndMapState
  m1 : SfIndMapState
  m2 : SfIndMapState
  m3 : SfIndMapState
  m4 : SfIndMapState
  p0 : SfIndPsetState
  p1 : SfIndPsetState

@[expose] def SfIndTcCaches7.wf (cs : SfIndTcCaches7) : Prop :=
  cs.m0.wf ∧ cs.m1.wf ∧ cs.m2.wf ∧ cs.m3.wf ∧ cs.m4.wf ∧ cs.p0.wf ∧ cs.p1.wf

@[expose] def SfIndTcCaches7.mem (st : BitVec 64) (cs : SfIndTcCaches7) : Mem 64 → Prop :=
  cs.m0.mem (st + 40#64) ⋆ cs.m1.mem (st + 64#64) ⋆ cs.m2.mem (st + 88#64) ⋆
  cs.m3.mem (st + 112#64) ⋆ cs.m4.mem (st + 136#64) ⋆
  cs.p0.mem (st + 160#64) ⋆ cs.p1.mem (st + 184#64)

@[expose] def SfIndTcCaches7.cleared (cs : SfIndTcCaches7) : SfIndTcCaches7 :=
  ⟨cs.m0.cleared, cs.m1.cleared, cs.m2.cleared, cs.m3.cleared, cs.m4.cleared,
   cs.p0.cleared, cs.p1.cleared⟩

@[expose] def SfIndTcCaches7.clearSafe (H H' : LkHeapMap) (cs : SfIndTcCaches7) : Prop :=
  ∃ H1 H2 H3 H4 H5 H6,
    cs.m0.clearSafe H H1 ∧ cs.m1.clearSafe H1 H2 ∧ cs.m2.clearSafe H2 H3 ∧
    cs.m3.clearSafe H3 H4 ∧ cs.m4.clearSafe H4 H5 ∧
    cs.p0.clearSafe H5 H6 ∧ cs.p1.clearSafe H6 H'

theorem sfIndTcCaches7_clearSafe_le {H H' : LkHeapMap} {cs : SfIndTcCaches7}
    (h : cs.clearSafe H H') : H ⊆_heap H' := by
  rcases h with ⟨H1, H2, H3, H4, H5, H6, h0, h1, h2, h3, h4, h5, h6⟩
  have lM : ∀ {Ha Hb} {c : SfIndMapState}, c.clearSafe Ha Hb → Ha ⊆_heap Hb := fun hc => by
    dsimp only [SfIndMapState.clearSafe] at hc
    split at hc
    · subst hc; exact LkHeapLe.refl _
    · exact sfExprMapClearSafe_le hc
  have lP : ∀ {Ha Hb} {c : SfIndPsetState}, c.clearSafe Ha Hb → Ha ⊆_heap Hb := fun hc => by
    dsimp only [SfIndPsetState.clearSafe] at hc
    split at hc
    · subst hc; exact LkHeapLe.refl _
    · exact sfExprPsetClearSafe_le hc
  exact (lM h0).trans ((lM h1).trans ((lM h2).trans ((lM h3).trans
    ((lM h4).trans ((lP h5).trans (lP h6))))))

/-- **Real Compiled `lk_tc_state_clear_caches` with Populated Caches (`e.state = 1#32` / `1#64`)**:
walks `lkTcStateClearCachesSpec` across all `7` caches of `ind_st` directly over
`LkTwoZoneExtInv`! -/
theorem sfInd_tcStateClearCaches_populated_twoZoneExt {rt st : BitVec 64} {cs : SfIndTcCaches7}
    {H H' : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hwf : cs.wf) (hSafe : cs.clearSafe H H')
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆ cs.mem st ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cs.cleared.mem st ⋆ F) m' → Q () m') :
    lkTcStateClearCachesSpec (st, ()) m Q X := by
  rcases hwf with ⟨w0, w1, w2, w3, w4, w5, w6⟩
  rcases hSafe with ⟨H1, H2, H3, H4, H5, H6, s0, s1, s2, s3, s4, s5, s6⟩
  dsimp only [lkTcStateClearCachesSpec, lkCps]
  refine ⟨rt, _, by fperm hm, ?_⟩
  unfold SfIndTcCaches7.mem at hm
  refine sfInd_exprMapClear_populated w0 s0 (by fperm hm) fun m1 hm1 => ?_
  refine sfInd_exprMapClear_populated w1 s1 (by fperm hm1) fun m2 hm2 => ?_
  refine sfInd_exprMapClear_populated w2 s2 (by fperm hm2) fun m3 hm3 => ?_
  refine sfInd_exprMapClear_populated w3 s3 (by fperm hm3) fun m4 hm4 => ?_
  refine sfInd_exprMapClear_populated w4 s4 (by fperm hm4) fun m5 hm5 => ?_
  refine sfInd_exprPsetClear_populated w5 s5 (by fperm hm5) fun m6 hm6 => ?_
  refine sfInd_exprPsetClear_populated w6 s6 (by fperm hm6) fun m7 hm7 => ?_
  exact hQ m7 (by unfold SfIndTcCaches7.mem SfIndTcCaches7.cleared; fperm hm7)

/-- **Real Compiled `lk_sf_sync_ctx_env` Supporting Populated Caches (`e.state = 1#32` / `1#64`)
AND Mutated `env->version` / Changed `env`**:
handles BOTH fast-path version match (`H' = H, cs' = cs`) AND version-mismatch / env-change
populated-cache clearing (`H' = H_clr, cs' = cs.cleared`, updating `st->env` & `st->env_ver`)! -/
theorem sfInd_sync_ctx_env_populated_twoZoneExt {rt st curEnv curVer envP envVer : BitVec 64}
    {cs : SfIndTcCaches7} {H H_clr : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (henv : envP ≠ 0#64) (hwf : cs.wf) (hSafe : cs.clearSafe H H_clr)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      cell64 (st + 16#64) curEnv ⋆ cell64 (st + 208#64) curVer ⋆
      cell64 (envP + 40#64) envVer ⋆ cs.mem st ⋆ F) m)
    (hQ : ∀ (H' : LkHeapMap) (cs' : SfIndTcCaches7) (m' : Mem 64),
      H ⊆_heap H' →
      ((H' = H ∧ cs' = cs) ∨ (H' = H_clr ∧ cs' = cs.cleared)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 16#64) envP ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        cell64 (envP + 40#64) envVer ⋆ cs'.mem st ⋆ F) m' →
      Q () m') :
    lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec (st, envP, ()) m Q X := by
  dsimp only [lkSfSyncCtxEnvSpec, lkCps]
  refine ⟨curEnv, curVer, envVer, _, by rw [ite_eq_right henv]; fperm hm, ?_⟩
  have hmix : lkSfMixEnvVer envP envVer = lkTcEnvVerTag envP envVer := rfl
  by_cases hne : curEnv ≠ envP
  · rw [ite_eq_left hne]
    refine sfInd_tcStateClearCaches_populated_twoZoneExt hwf hSafe (by fperm hm) fun m1 hm1 => ?_
    refine ⟨curEnv, curVer, _, by fperm hm1, fun m2 hm2 => ?_⟩
    rw [hmix] at hm2
    exact hQ H_clr cs.cleared m2 (sfIndTcCaches7_clearSafe_le hSafe) (Or.inr ⟨rfl, rfl⟩)
      (by fperm hm2)
  · rw [ite_eq_right hne]
    have hEqE : curEnv = envP := Classical.not_not.mp hne; subst hEqE
    by_cases hv : curVer ≠ lkSfMixEnvVer curEnv envVer
    · rw [ite_eq_left hv]
      refine sfInd_tcStateClearCaches_populated_twoZoneExt hwf hSafe (by fperm hm) fun m1 hm1 => ?_
      refine ⟨curVer, _, by fperm hm1, fun m2 hm2 => ?_⟩
      rw [hmix] at hm2
      exact hQ H_clr cs.cleared m2 (sfIndTcCaches7_clearSafe_le hSafe) (Or.inr ⟨rfl, rfl⟩)
        (by fperm hm2)
    · rw [ite_eq_right hv]
      have hEqV : curVer = lkTcEnvVerTag curEnv envVer := by
        rw [← hmix]; exact Classical.not_not.mp hv
      subst hEqV
      exact hQ H cs m (LkHeapLe.refl H) (Or.inl ⟨rfl, rfl⟩) (by fperm hm)

/-! ## 3. Non-Null `&m_s.lctx` (`lctx ≠ 0#64`) `lk_sf_alloc_tc` & `lk_sf_free_tc` -/

/-- **Real Compiled `lk_sf_alloc_tc` with Populated Caches (`e.state = 1#32` / `1#64`) AND
Non-Null `&m_s.lctx` (`lctx ≠ 0#64`, matching `Env/Inductive.lean:1271-1307`)**:
runs `lk_sf_sync_ctx_env` (clearing populated caches on version mismatch!), allocates 120-B `tc`,
runs `lk_tc_init`, executes REAL `lk_inc(lctx->head)` (`H'.incAtN lh 1`), and populates `tc->lctx`
with `(lh, ln, lp)`! -/
theorem sfInd_alloc_tc_nonnull_lctx_twoZoneExt
    {rt pool st curEnv curVer envP envVer ctx hooks mrd fuel lctx lh ln lp : BitVec 64}
    {le pad safety : BitVec 32} {cs : SfIndTcCaches7} {H H_clr : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64) (hlctx : lctx ≠ 0#64)
    (hwf : cs.wf) (hSafe : cs.clearSafe H H_clr)
    (hLhLive : LkLiveObjAt H lh ∧ LkLiveObjAt H_clr lh)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) curEnv ⋆
      cell64 (st + 208#64) curVer ⋆ cell64 (envP + 40#64) envVer ⋆
      cs.mem st ⋆ lkLocalCtxMem lctx lh ln lp ⋆ F) m)
    (hQ : ∀ (tc : BitVec 64) (H1 : LkHeapMap) (cs1 : SfIndTcCaches7) (m' : Mem 64),
      H ⊆_heap H1 →
      ((H1 = H ∧ cs1 = cs) ∨ (H1 = H_clr ∧ cs1 = cs.cleared)) →
      ((tc = 0#64 ∧
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
          lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
          cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ cell64 (envP + 40#64) envVer ⋆
          cs1.mem st ⋆ lkLocalCtxMem lctx lh ln lp ⋆ F) m') ∨
       (∃ cap, tc ≠ 0#64 ∧ tc.toNat % 16 = 0 ∧ 120 ≤ cap ∧ cap = allocCap 120 ∧
         16 ≤ cap ∧ cap % 16 = 0 ∧ tc.toNat + cap < 2 ^ 64 ∧ ext tc = none ∧ H1 tc = none ∧
         (LkTwoZoneExtInv rt (H1.incAtN lh 1) LkPersistMap.empty (ext.insert tc cap) ⋆
          lkTypeCheckerMem tc st lh ln lp safety 0#32 0#64 0#64
            (if mrd = 0#64 then 4096#64 else mrd)
            (if fuel = 0#64 then 100000000#64 else fuel)
            0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
          region (tc + 120#64) (cap - 120) ⋆
          lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
          cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ cell64 (envP + 40#64) envVer ⋆
          cs1.mem st ⋆ lkLocalCtxMem lctx lh ln lp ⋆ F) m')) →
      Q (tc, ()) m') :
    sfCbAllocTcSpec (ctx, envP, lctx, safety, ()) m Q X := by
  dsimp only [sfCbAllocTcSpec, lkSfAllocTcSpec, lkCps]
  rw [ite_eq_right hctx]
  refine ⟨st, _, by unfold lkSfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right hst]
  refine sfInd_sync_ctx_env_populated_twoZoneExt henv hwf hSafe (by fperm hm)
    fun H1 cs1 m1 hLe1 hCase1 hm1 => ?_
  refine ⟨rt, _, by fperm hm1, ?_⟩
  refine lkTwoZoneExt_malloc_buf (sz := 120#64)
    (F := lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envP ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      cell64 (envP + 40#64) envVer ⋆ cs1.mem st ⋆ lkLocalCtxMem lctx lh ln lp ⋆ F)
    (by fperm hm1) fun tc m2 hres => ?_
  rcases hres with ⟨rfl, hm2⟩ | ⟨cap, htc0, htcAl, h120, hcapEq, h16, hcapAl, hfit, hExtN, hHN, hm2⟩
  · rw [ite_eq_left rfl]; exact hQ 0#64 H1 cs1 m2 hLe1 hCase1 (Or.inl ⟨rfl, by fperm hm2⟩)
  · rw [ite_eq_right htc0]
    refine ⟨hooks, mrd, fuel, _, by unfold lkSfCtxMem at hm2; fperm hm2, ?_⟩
    dsimp only [lkTcInitSpec]
    have h120n : 120 ≤ cap := by simpa using h120
    have hsum : 120 + (cap - 120) = cap := by omega
    have hle64 : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hsp := region_split_r hsum hle64 (by fperm hm2 : (region tc cap ⋆ _) m2)
    refine ⟨pool, _, by fperm hsp, fun m3 hm3 => ?_⟩
    rw [ite_eq_right hlctx]
    refine ⟨lh, _, by unfold lkLocalCtxMem at hm3; fperm hm3, ?_⟩
    have hLh1 : LkLiveObjAt H1 lh := by
      rcases hCase1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hLhLive.1
      · exact hLhLive.2
    refine lkTwoZoneExt_inc_step (by fperm hm3) hLh1 fun m4 hm4 => ?_
    have e16 : tc + 8#64 + 8#64 = tc + 16#64 := by rw [BitVec.add_assoc]; rfl
    have e24 : tc + 8#64 + 16#64 = tc + 24#64 := by rw [BitVec.add_assoc]; rfl
    let R4 : Mem 64 → Prop :=
      LkTwoZoneExtInv rt (H1.incAtN lh 1) LkPersistMap.empty (ext.insert tc cap) ⋆
      cell64 tc st ⋆ cell (t := i32) (tc + 32#64) safety ⋆ cell (t := i32) (tc + 36#64) 0#32 ⋆
      cell64 (tc + 40#64) 0#64 ⋆ cell64 (tc + 48#64) 0#64 ⋆
      cell64 (tc + 56#64) (if mrd = 0#64 then 4096#64 else mrd) ⋆
      cell64 (tc + 64#64) (if fuel = 0#64 then 100000000#64 else fuel) ⋆
      lkKernelDiagMem (tc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) 134217728#64 ⋆
      region (tc + 120#64) (cap - 120) ⋆
      lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ cell64 (envP + 40#64) envVer ⋆
      cs1.mem st ⋆ F
    refine ⟨lh, ln, lp, 1#64, 0#64, pool, R4,
      by unfold lkTypeCheckerMem lkLocalCtxMem at hm4; rw [e16, e24] at hm4; dsimp only [R4];
         fperm hm4,
      fun m5 hm5 => ?_⟩
    exact hQ tc H1 cs1 m5 hLe1 hCase1 (Or.inr ⟨cap, htc0, htcAl, h120n, hcapEq, h16, hcapAl, hfit,
      hExtN, hHN, by unfold lkTypeCheckerMem lkLocalCtxMem; rw [e16, e24]; dsimp only [R4] at hm5;
                     fperm hm5⟩)

/-- **Real Compiled `lk_sf_free_tc` with Non-Null `tc->lctx` (`lh` scalar OR non-last-ref heap
object from `lk_inc(lctx->head)`) + `SfDiagDropSafe`**:
drops `(d1, d2, dn)` cleanly, decrements `tc->lctx.head` via real `lkDecCoreSpec` (leaving the
caller's `&m_s.lctx` intact!), and reclaims `tc` back into `LkTwoZoneExtInv`! -/
theorem sfInd_free_tc_nonnull_lctx_twoZoneExt
    {rt st tc lh ln lp : BitVec 64} {ds er : BitVec 32}
    {lps rd mrd fl : BitVec 64} {err pad : BitVec 32} {d1 d2 dn hooks nms : BitVec 64}
    {cap : Nat} {H H_diag H_final : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (htc : tc ≠ 0#64) (h120 : 120 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hext : ext tc = some cap)
    (hExtFr : LkExtFramed (ext.erase tc) (cell64 st rt ⋆ F))
    (hSafeD1 : SfCachePtrDropSafe H H_diag d1 ∨ (d1 = 0#64 ∧ H_diag = H))
    (hd2 : d2 = 0#64 ∨ isTaggedScalar d2 = true) (hdn : dn = 0#64 ∨ isTaggedScalar dn = true)
    (hSafeLh : SfCachePtrDropSafe H_diag H_final lh)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkTypeCheckerMem tc st lh ln lp ds er lps rd mrd fl err pad d1 d2 dn hooks nms ⋆
      region (tc + 120#64) (cap - 120) ⋆ cell64 st rt ⋆ F) m)
    (hQ : ∀ m', H ⊆_heap H_final →
      (LkTwoZoneExtInv rt H_final LkPersistMap.empty (ext.erase tc) ⋆ cell64 st rt ⋆ F) m' →
      Q () m') :
    sfCbFreeTcSpec (tc, ()) m Q X := by
  dsimp only [sfCbFreeTcSpec, lkSfFreeTcSpec, lkCps]
  rw [ite_eq_right htc]
  refine ⟨st, rt, _, by unfold lkTypeCheckerMem at hm; fperm hm, ?_⟩
  dsimp only [lkTcDestroySpec, lkTcClearErrSpec]
  refine ⟨st, rt, err, pad, d1, d2, dn, _, by unfold lkTypeCheckerMem at hm; fperm hm,
    fun m1 hm1 => ?_⟩
  have hLeD1 : H ⊆_heap H_diag := by
    rcases hSafeD1 with h | ⟨_, rfl⟩
    · exact sfCachePtrDropSafe_le h
    · exact LkHeapLe.refl _
  let Rest : Mem 64 → Prop :=
    cell64 tc st ⋆ cell64 st rt ⋆ lkLocalCtxMem (tc + 8#64) lh ln lp ⋆
    cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
    cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) mrd ⋆
    cell64 (tc + 64#64) fl ⋆ lkKernelDiagMem (tc + 72#64) 0#32 pad 0#64 0#64 0#64 ⋆
    cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) nms ⋆
    region (tc + 120#64) (cap - 120) ⋆ F
  let KAfter (m4 : Mem 64) : Prop :=
    ∃ (st' rt' : BitVec 64) (R1 : Mem 64 → Prop),
      (cell64 tc st' ⋆ cell64 st' rt' ⋆ R1) m4 ∧
      lkLctxDestroySpec (rt', tc + 8#64, ()) m4
        (fun () m5 =>
          ∃ (lp0 hk0 : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 (tc + 40#64) lp0 ⋆ cell64 (tc + 104#64) hk0 ⋆ R2) m5 ∧
            ∀ m6, (cell64 (tc + 40#64) 0#64 ⋆ cell64 (tc + 104#64) 0#64 ⋆ R2) m6 →
              c0MheapFreeSpec (rt, tc, ()) m6 Q (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)
  have hAfterD : ∀ m4, (LkTwoZoneExtInv rt H_diag LkPersistMap.empty ext ⋆ Rest) m4 →
      KAfter m4 := by
    intro m4 hm4; dsimp only [Rest] at hm4
    refine ⟨st, rt, _, by fperm hm4, ?_⟩
    dsimp only [lkLctxDestroySpec]
    refine ⟨lh, ln, lp, _, by fperm hm4, fun m5 hm5 => ?_⟩
    refine sfInd_dec_cachePtr_twoZoneExt hSafeLh (by fperm hm5) fun _ m6 hm6 => ?_
    refine ⟨lps, hooks, _, by fperm hm6, fun m7 hm7 => ?_⟩
    have htc7 : (lkTypeCheckerMem tc st 1#64 0#64 lp ds er 0#64 rd mrd fl 0#32 pad
        0#64 0#64 0#64 0#64 nms ⋆
        (LkTwoZoneExtInv rt H_final LkPersistMap.empty ext ⋆ region (tc + 120#64) (cap - 120) ⋆
         cell64 st rt ⋆ F)) m7 := by unfold lkTypeCheckerMem; fperm hm7
    have hreg120 := sep_mono (fun _ => lkTypeCheckerMem_to_region120_c) htc7
    have hregCap : (region tc cap ⋆
        (LkTwoZoneExtInv rt H_final LkPersistMap.empty ext ⋆ cell64 st rt ⋆ F)) m7 := by
      have h0 : ((region tc 120 ⋆ region (tc + 120#64) (cap - 120)) ⋆
          (LkTwoZoneExtInv rt H_final LkPersistMap.empty ext ⋆ cell64 st rt ⋆ F)) m7 := by
        fperm hreg120
      rw [region_merge_eq (by omega : 120 + (cap - 120) = cap) hfit] at h0; exact h0
    exact lkTwoZoneExt_free_buf htc (by omega) hext hExtFr (by fperm hregCap) fun m8 hm8 =>
      hQ m8 (hLeD1.trans (sfCachePtrDropSafe_le hSafeLh)) (by fperm hm8)
  let KDn (m3 : Mem 64) : Prop :=
    if dn ≠ 0#64 then lkCps lkDecCoreSpec (rt, dn, ()) (fun _ m4 => KAfter m4) m3
    else KAfter m3
  have hStepDn : ∀ m3, (LkTwoZoneExtInv rt H_diag LkPersistMap.empty ext ⋆ Rest) m3 → KDn m3 := by
    intro m3 hm3; dsimp only [KDn]
    by_cases hdn0 : dn ≠ 0#64
    · rw [ite_eq_left hdn0]
      exact sfInd_dec_cachePtr_twoZoneExt (Or.inl ⟨hdn, rfl⟩) hm3 fun _ m4 hm4 => hAfterD m4 hm4
    · rw [ite_eq_right hdn0]; exact hAfterD m3 hm3
  let KD2 (m2 : Mem 64) : Prop :=
    if d2 ≠ 0#64 then lkCps lkDecCoreSpec (rt, d2, ()) (fun _ m3 => KDn m3) m2
    else KDn m2
  have hStepD2 : ∀ m2, (LkTwoZoneExtInv rt H_diag LkPersistMap.empty ext ⋆ Rest) m2 → KD2 m2 := by
    intro m2 hm2; dsimp only [KD2]
    by_cases hd20 : d2 ≠ 0#64
    · rw [ite_eq_left hd20]
      exact sfInd_dec_cachePtr_twoZoneExt (Or.inl ⟨hd2, rfl⟩) hm2 fun _ m3 hm3 => hStepDn m3 hm3
    · rw [ite_eq_right hd20]; exact hStepDn m2 hm2
  by_cases hd10 : d1 ≠ 0#64
  · rw [ite_eq_left hd10]
    rcases hSafeD1 with hS1 | ⟨hd1Eq, _⟩
    · exact sfInd_dec_cachePtr_twoZoneExt hS1 (by dsimp only [Rest]; fperm hm1)
        fun _ m2 hm2 => hStepD2 m2 hm2
    · exact absurd hd1Eq hd10
  · rw [ite_eq_right hd10]
    have hd1Eq : d1 = 0#64 := Classical.not_not.mp hd10
    have hEqH : H_diag = H := by
      rcases hSafeD1 with (⟨_, h⟩ | ⟨o, ho, _, _⟩) | ⟨_, h⟩
      · exact h
      · have hWf := lkTwoZoneExt_heapWf (by fperm hm1 :
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m1) d1 o ho
        exact absurd hd1Eq hWf.1
      · exact h
    subst hEqH
    exact hStepD2 m1 (by dsimp only [Rest]; fperm hm1)

/-! ## 4. Minimal Isolated `6`-Callback TC Soundness Contract (`SfIndCore6CbSound`) -/

/-- Bounded 19-rule local-context well-formedness (`CtxWfCastB`): every entry in `Γ` has a valid
sort `Sort u` inside `InBound (u.eval v)`. -/
inductive CtxWfCastB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat) :
    List VExpr → Prop where
  | nil : CtxWfCastB InBound bud env oc U v []
  | cons {Γ : List VExpr} {A : VExpr} {u : VLevel} :
      CtxWfCastB InBound bud env oc U v Γ →
      InBound (u.eval v) →
      HasTypeCastB InBound bud env oc U v Γ A (.sort u) →
      CtxWfCastB InBound bud env oc U v (A :: Γ)

/-- **Minimal Isolated `6`-Callback TC Soundness Contract (`SfIndCore6CbSound`)**:
explicitly isolates ONLY the minimal soundness properties needed from the `6` `LkIndTcOps`
callbacks (`whnf`, `infer`, `check`, `ensure_sort`, `ensure_type`, `is_def_eq`) invoked via
`Ψ ro` by `Env/Inductive.lean:1270-1310`:
- Supports **mutating environments** `(budSub, bud, oc, env_cur, lkenv_cur)` across inductive
  phases (`env₀ → env_ax → env₀ → env_ind → env_ctors → env_recs`) bound by `TrEnvCastB`,
- Binds `(lps, v)` + `CtxWfCastB` + `InBoundWf InBound` + `lkExprLC` + `TcInferPreCastB` /
  `LkExprLevelsBound` on EVERY callback (zero unconstrained `{lps}` / `{v}` / `{bud}`!),
- Supports **non-null `&m_s.lctx` (`lctxPtr ≠ 0#64`)** realizing arbitrary `Δ : VLCtx`,
- Supports **populated caches (`e.state = 1#32` / `1#64` in `ind_st`)**,
- Contravariant CPS postcondition strengthening (ZERO conclusions assumed in preconditions)! -/
structure SfIndCore6CbSound (InBound : Nat → Prop) (Ψ : CodeSpecEnv) (den : LkHeapDen)
    (tcCtx pW pI pC pS pT pD envPtr : BitVec 64)
    (StateInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      Spec.VEnv → LkEnv → List LkName → (Nat → Nat) → BitVec 64 → VLCtx → Mem 64 → Prop) :
    Prop where
  inBound_wf : InBoundWf InBound
  codeSpec_mono : CodeSpecMono Ψ
  /-- Callback 1 (`ops->whnf_fn`): non-null result `r` realizes `e2'` with `IsDefEqCastB`. -/
  whnf_sound :
    ∀ {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
      {Δ : VLCtx} {lctxPtr ePtr : BitVec 64} {safety : BitVec 32} {eE : LkExpr}
      {e' T : VExpr} {w : VLevel} {m : Mem 64} {Q : Post [i64]},
      lctxPtr ≠ 0#64 → StateInv budSub bud oc env lkenv lps v lctxPtr Δ m →
      TrEnvCastB InBound budSub bud env oc lkenv →
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      den.denEnv m envPtr lkenv → den.denLctx m lctxPtr Δ → den.denExpr m ePtr eE →
      lkExprLC eE → TrExprS env lkenv lps Δ eE e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' T →
      InBound (w.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx T (.sort w) →
      Ψ pW [i64, i64, i64, i32, i64] [i64] (tcCtx, envPtr, lctxPtr, safety, ePtr, ()) m Q
        (fun _ _ _ _ => False) →
      Ψ pW [i64, i64, i64, i32, i64] [i64] (tcCtx, envPtr, lctxPtr, safety, ePtr, ()) m
        (fun (r, ()) m1 =>
          Q (r, ()) m1 ∧
          (r ≠ 0#64 → StateInv budSub bud oc env lkenv lps v lctxPtr Δ m1 ∧
            den.denEnv m1 envPtr lkenv ∧
            ∃ (e2E : LkExpr) (e2' : VExpr),
              den.denExpr m1 r e2E ∧ TrExprS env lkenv lps Δ e2E e2' ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' e2' T))
        (fun _ _ _ _ => False)
  /-- Callback 2 (`ops->infer_fn`): non-null result `r` realizes `ty'` with `HasTypeCastB`. -/
  infer_sound :
    ∀ {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
      {Δ : VLCtx} {lctxPtr ePtr : BitVec 64} {safety : BitVec 32} {eE : LkExpr} {e' : VExpr}
      {m : Mem 64} {Q : Post [i64]},
      lctxPtr ≠ 0#64 → StateInv budSub bud oc env lkenv lps v lctxPtr Δ m →
      TrEnvCastB InBound budSub bud env oc lkenv →
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      den.denEnv m envPtr lkenv → den.denLctx m lctxPtr Δ → den.denExpr m ePtr eE →
      lkExprLC eE → TrExprS env lkenv lps Δ eE e' →
      TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
      Ψ pI [i64, i64, i64, i32, i64] [i64] (tcCtx, envPtr, lctxPtr, safety, ePtr, ()) m Q
        (fun _ _ _ _ => False) →
      Ψ pI [i64, i64, i64, i32, i64] [i64] (tcCtx, envPtr, lctxPtr, safety, ePtr, ()) m
        (fun (r, ()) m1 =>
          Q (r, ()) m1 ∧
          (r ≠ 0#64 → StateInv budSub bud oc env lkenv lps v lctxPtr Δ m1 ∧
            den.denEnv m1 envPtr lkenv ∧
            ∃ (tyE : LkExpr) (ty' : VExpr) (u : VLevel),
              den.denExpr m1 r tyE ∧ TrExprS env lkenv lps Δ tyE ty' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' ∧
              InBound (u.eval v) ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort u)))
        (fun _ _ _ _ => False)
  /-- Callback 3 (`ops->check_fn`): non-null result `r` realizes `ty'` with `HasTypeCastB` and
  closedness under `lps`. -/
  check_sound :
    ∀ {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
      {Δ : VLCtx} {lctxPtr ePtr lpsPtr : BitVec 64} {safety : BitVec 32} {eE : LkExpr}
      {m : Mem 64} {Q : Post [i64]},
      lctxPtr ≠ 0#64 → StateInv budSub bud oc env lkenv lps v lctxPtr Δ m →
      TrEnvCastB InBound budSub bud env oc lkenv →
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      den.denEnv m envPtr lkenv → den.denLctx m lctxPtr Δ →
      den.denLps m lpsPtr lps → den.denExpr m ePtr eE → lps.Nodup →
      lkExprLC eE → LkExprLevelsBound InBound bud env lps v eE →
      Ψ pC [i64, i64, i64, i32, i64, i64] [i64]
        (tcCtx, envPtr, lctxPtr, safety, ePtr, lpsPtr, ()) m Q (fun _ _ _ _ => False) →
      Ψ pC [i64, i64, i64, i32, i64, i64] [i64]
        (tcCtx, envPtr, lctxPtr, safety, ePtr, lpsPtr, ()) m
        (fun (r, ()) m1 =>
          Q (r, ()) m1 ∧
          (r ≠ 0#64 → StateInv budSub bud oc env lkenv lps v lctxPtr Δ m1 ∧
            den.denEnv m1 envPtr lkenv ∧
            ∃ (e' : VExpr) (tyE : LkExpr) (ty' : VExpr) (u : VLevel),
              TrExprS env lkenv lps Δ eE e' ∧
              den.denExpr m1 r tyE ∧ TrExprS env lkenv lps Δ tyE ty' ∧
              e'.WF lps.length Δ.entries.length ∧ ty'.WF lps.length Δ.entries.length ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' ∧
              InBound (u.eval v) ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort u)))
        (fun _ _ _ _ => False)
  /-- Callback 4 (`ops->ensure_sort_fn`): non-null result `r` realizes `.sort u` defeq to `e'`. -/
  ensure_sort_sound :
    ∀ {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
      {Δ : VLCtx} {lctxPtr ePtr : BitVec 64} {safety : BitVec 32} {eE : LkExpr} {e' : VExpr}
      {w : VLevel} {m : Mem 64} {Q : Post [i64]},
      lctxPtr ≠ 0#64 → StateInv budSub bud oc env lkenv lps v lctxPtr Δ m →
      TrEnvCastB InBound budSub bud env oc lkenv →
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      den.denEnv m envPtr lkenv → den.denLctx m lctxPtr Δ → den.denExpr m ePtr eE →
      lkExprLC eE → TrExprS env lkenv lps Δ eE e' →
      InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      Ψ pS [i64, i64, i64, i32, i64] [i64] (tcCtx, envPtr, lctxPtr, safety, ePtr, ()) m Q
        (fun _ _ _ _ => False) →
      Ψ pS [i64, i64, i64, i32, i64] [i64] (tcCtx, envPtr, lctxPtr, safety, ePtr, ()) m
        (fun (r, ()) m1 =>
          Q (r, ()) m1 ∧
          (r ≠ 0#64 → StateInv budSub bud oc env lkenv lps v lctxPtr Δ m1 ∧
            den.denEnv m1 envPtr lkenv ∧
            ∃ (uE : LkLevel) (u : VLevel),
              den.denExpr m1 r (.sort uE) ∧ lkLevelToVLevel lps uE = some u ∧
              u.WF lps.length ∧ InBound (u.eval v) ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u) (.sort w)))
        (fun _ _ _ _ => False)
  /-- Callback 5 (`ops->ensure_type_fn`): non-null result `r` realizes `.sort u` typing `e'`. -/
  ensure_type_sound :
    ∀ {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
      {Δ : VLCtx} {lctxPtr ePtr : BitVec 64} {safety : BitVec 32} {eE : LkExpr} {e' : VExpr}
      {m : Mem 64} {Q : Post [i64]},
      lctxPtr ≠ 0#64 → StateInv budSub bud oc env lkenv lps v lctxPtr Δ m →
      TrEnvCastB InBound budSub bud env oc lkenv →
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      den.denEnv m envPtr lkenv → den.denLctx m lctxPtr Δ → den.denExpr m ePtr eE →
      lkExprLC eE → TrExprS env lkenv lps Δ eE e' →
      TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
      Ψ pT [i64, i64, i64, i32, i64] [i64] (tcCtx, envPtr, lctxPtr, safety, ePtr, ()) m Q
        (fun _ _ _ _ => False) →
      Ψ pT [i64, i64, i64, i32, i64] [i64] (tcCtx, envPtr, lctxPtr, safety, ePtr, ()) m
        (fun (r, ()) m1 =>
          Q (r, ()) m1 ∧
          (r ≠ 0#64 → StateInv budSub bud oc env lkenv lps v lctxPtr Δ m1 ∧
            den.denEnv m1 envPtr lkenv ∧
            ∃ (uE : LkLevel) (u : VLevel),
              den.denExpr m1 r (.sort uE) ∧ lkLevelToVLevel lps uE = some u ∧
              u.WF lps.length ∧ InBound (u.eval v) ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u)))
        (fun _ _ _ _ => False)
  /-- Callback 6 (`ops->is_def_eq_fn`): `r = 1#32` proves `IsDefEqCastB a' b' T`. -/
  is_def_eq_sound :
    ∀ {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
      {Δ : VLCtx} {lctxPtr aPtr bPtr : BitVec 64} {safety : BitVec 32}
      {aE bE : LkExpr} {a' b' T : VExpr} {w : VLevel} {m : Mem 64} {Q : Post [i32]},
      lctxPtr ≠ 0#64 → StateInv budSub bud oc env lkenv lps v lctxPtr Δ m →
      TrEnvCastB InBound budSub bud env oc lkenv →
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      den.denEnv m envPtr lkenv → den.denLctx m lctxPtr Δ →
      den.denExpr m aPtr aE → den.denExpr m bPtr bE →
      lkExprLC aE → lkExprLC bE →
      TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' T →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' T →
      InBound (w.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx T (.sort w) →
      Ψ pD [i64, i64, i64, i32, i64, i64] [i32]
        (tcCtx, envPtr, lctxPtr, safety, aPtr, bPtr, ()) m Q (fun _ _ _ _ => False) →
      Ψ pD [i64, i64, i64, i32, i64, i64] [i32]
        (tcCtx, envPtr, lctxPtr, safety, aPtr, bPtr, ()) m
        (fun (r, ()) m1 =>
          Q (r, ()) m1 ∧
          (r = 1#32 → StateInv budSub bud oc env lkenv lps v lctxPtr Δ m1 ∧
            den.denEnv m1 envPtr lkenv ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' T))
        (fun _ _ _ _ => False)

end

/-! ## 5. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 sfIndExtra5Fns
#assert_std3 sfIndExtra5Fns_length
#assert_std3 sfIndExtra5Fns_nodup
#assert_std3 sfIndExtra5Fns_sub_lkSfFullMod
#assert_std3 sfIndExtra5Fns_disjoint_master
#assert_std3 sfIndCbFullMod
#assert_std3 sfIndCbFullMod_fns_length
#assert_std3 sfIndCbFns_sub_both_mods
#assert_std3 sfIndCbBaseEnv
#assert_std3 sfIndCbFullEnv
#assert_std3 sfIndCbClosedEnv
#assert_std3 sfIndCbBaseEnv_xFree
#assert_std3 sfIndCbBaseEnv_sub_indCbFull
#assert_std3 sfIndCbClosedEnv_sound
#assert_std3 sfIndCbClosedEnv_has_all6_ind_callbacks
#assert_std3 SfCachePtrDropSafe
#assert_std3 sfCachePtrDropSafe_le
#assert_std3 sfInd_dec_cachePtr_twoZoneExt
#assert_std3 lkExprMapSlotsMem
#assert_std3 lkExprPsetSlotsMem
#assert_std3 SfExprMapClearSafe
#assert_std3 SfExprPsetClearSafe
#assert_std3 clearMapSlots
#assert_std3 clearPsetSlots
#assert_std3 clearMapSlots_length
#assert_std3 clearPsetSlots_length
#assert_std3 clearMapSlots_none_pop
#assert_std3 clearPsetSlots_none_pop
#assert_std3 sfExprMapClearSafe_le
#assert_std3 sfExprPsetClearSafe_le
#assert_std3 sfInd_exprMapClearLoop_populated
#assert_std3 sfInd_exprPsetClearLoop_populated
#assert_std3 SfIndMapState
#assert_std3 SfIndMapState.wf
#assert_std3 SfIndMapState.mem
#assert_std3 SfIndMapState.cleared
#assert_std3 SfIndMapState.clearSafe
#assert_std3 sfInd_exprMapClear_populated
#assert_std3 SfIndPsetState
#assert_std3 SfIndPsetState.wf
#assert_std3 SfIndPsetState.mem
#assert_std3 SfIndPsetState.cleared
#assert_std3 SfIndPsetState.clearSafe
#assert_std3 sfInd_exprPsetClear_populated
#assert_std3 SfIndTcCaches7
#assert_std3 SfIndTcCaches7.wf
#assert_std3 SfIndTcCaches7.mem
#assert_std3 SfIndTcCaches7.cleared
#assert_std3 SfIndTcCaches7.clearSafe
#assert_std3 sfIndTcCaches7_clearSafe_le
#assert_std3 sfInd_tcStateClearCaches_populated_twoZoneExt
#assert_std3 sfInd_sync_ctx_env_populated_twoZoneExt
#assert_std3 sfInd_alloc_tc_nonnull_lctx_twoZoneExt
#assert_std3 sfInd_free_tc_nonnull_lctx_twoZoneExt
#assert_std3 CtxWfCastB
#assert_std3 SfIndCore6CbSound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundCb
