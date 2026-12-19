/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Real Compiled C0 Callback Wrapper Environment & Heap/RC Primitives (`UnivCbBridgeWpBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on all public declarations, `0` `sorry`) Wave-E3 foundation connecting
the REAL compiled C0 callback wrappers in `SingleFile/Kernel.lean` directly to `SF-E1`'s unified
zero-shadowing `438 + 804`-fn TypeChecker (`sfAssemblyFullEnv Ψ Γalg` + `SfAssemblyInvH`):

1. **Literal `lkSfFullMod.fns` & `lkSfFullSwarMod.fns` Membership & Zero Shadowing:**
   - `sfCbWrapperFns` (`9` real compiled C0 wrapper `Fn`s: `lk_sf_tc_err_to_ad_err`,
     `lk_sf_sync_ctx_env`, `lk_sf_alloc_tc`, `lk_sf_free_tc`, `lk_sf_ind_is_def_eq`,
     `lk_sf_ad_check`, `lk_sf_ad_ensure_sort`, `lk_sf_ad_is_prop`, `lk_sf_ad_is_def_eq`),
   - Literal membership in `lkSfFullMod.fns` & `lkSfFullSwarMod.fns`, pairwise distinct names,
     and `t_kernel_rfl` disjointness from `lkTcFullRecMod.fns`, `sfAssemblyCoreMod.fns`, and
     `lkTcStateLiveCertMod.fns` (`0` mocks, `0` `Env.override` shadowing!).
2. **Zero-Shadowing Callback Environment `sfCbFullEnv ro Ψ Γalg`:**
   - Folds `sfCbWrapperFns` over `sfAssemblyFullEnv Ψ Γalg` via `FullWpCanon.foldFnEnv`, lifting
     ALL `102`-fn `lkTcFullRecMod` and `804 + 336`-fn `sfAssemblyCompiledEnv` callees cleanly and
     discharging real compiled `Func.wpRoInd` WPs for all `9` wrapper bodies directly from
     `SingleFile/Wp.lean`!
3. **Real Compiled `lk_tc_ensure_sort`, Null-`lparams` `lk_tc_check`, & Dynamic `tc` Alloc/Free:**
   - `sfUnified_lk_tc_ensure_sort_sound`: bridges `lk_tc_ensure_sort` (`lk_sf_ad_ensure_sort`'s
     actual callee!) to `lean__tc_ensure_sort_core` inside `sfAssemblyFullEnv Ψ Γalg`,
   - `SfAssemblyInvLp0` & `sfCb_lk_tc_check_from_lp0_sound`: runs REAL compiled `lk_tc_check`
     directly from `tc + 40#64 = 0#64` (exact post-`lk_tc_init` state!), entering literal
     `SfAssemblyInvH` via `ScopedLparams` inside `lean__tc_check`,
   - `sfCb_alloc_tc_twoZoneExt`, `sfCb_free_tc_twoZoneExt`, & `sfCb_free_tc_twoZoneExt_diag`:
     exact `LkTwoZoneExtInv` dynamic `120`-byte `LkTypeChecker` allocation (`lk_sf_alloc_tc`) and
     teardown (`lk_sf_free_tc`)!
4. **`OwnedDropChain` ↔ `LkRcInv` Bridge:**
   - `ownedDropChain_cons_scalar`, `ownedDropChain_cons_nonLast`, `ownedDropChain_cons_leaf`,
     `ownedDropChain_singleton_leaf`, and `ownedDropChain_of_lkRcInv_bg` cleanly tracking newly
     returned `raw :: os` in `SF-3a`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
  (lkZoneCore_unpack lkZoneCore_pack lkZoneCore_update_hdr LkZoneCoreData)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
  (lkExprMapBufFoot lkExprMapEntriesMem LkExprMapEntryVal
   lkExprPsetBufFoot lkExprPsetEntriesMem LkExprPairEntryVal)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs (lkEnvRuntimeSpecs)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
  (kBudget kBudget_pos kBudget_sub1_rank)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase (sep_cell64_replace)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (LkRcInv lkInDeg)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCore2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicClose
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivCbBridgeWpBase leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)

local macro "mlistB" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem lkTypeCheckerMem_to_region120_b {tc st lh ln lp : BitVec 64}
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
    fun _ _ _ _ h => sep_mono (fun _ => cell64_to_region) h
  have h4 : ∀ (a : BitVec 64) (v : BitVec 32) {R : Mem 64 → Prop} {m0 : Mem 64},
      (cell (t := i32) a v ⋆ R) m0 → (region a 4 ⋆ R) m0 :=
    fun _ _ _ _ h => sep_mono (fun _ => cell_to_region) h
  have hmg : ∀ {a : BitVec 64} {n1 n2 n : Nat} {R : Mem 64 → Prop} {m0 : Mem 64},
      n1 + n2 = n → n ≤ 2 ^ 64 →
      (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆ R) m0 → (region a n ⋆ R) m0 := by
    intro a n1 n2 n R m0 hs hl h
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
      region (tc + 104#64) 8 ⋆ region (tc + 112#64) 8 ⋆ emp) m := by
    rw [sep_emp]; fperm r16
  have m1 := hmg (a := tc) (n1 := 8) (n2 := 8) (n := 16) rfl (by decide) (by fperm m0)
  have m2 := hmg (a := tc) (n1 := 16) (n2 := 8) (n := 24) rfl (by decide) (by fperm m1)
  have m3 := hmg (a := tc) (n1 := 24) (n2 := 8) (n := 32) rfl (by decide) (by fperm m2)
  have m4 := hmg (a := tc) (n1 := 32) (n2 := 4) (n := 36) rfl (by decide) (by fperm m3)
  have m5 := hmg (a := tc) (n1 := 36) (n2 := 4) (n := 40) rfl (by decide) (by fperm m4)
  have m6 := hmg (a := tc) (n1 := 40) (n2 := 8) (n := 48) rfl (by decide) (by fperm m5)
  have m7 := hmg (a := tc) (n1 := 48) (n2 := 8) (n := 56) rfl (by decide) (by fperm m6)
  have m8 := hmg (a := tc) (n1 := 56) (n2 := 8) (n := 64) rfl (by decide) (by fperm m7)
  have m9 := hmg (a := tc) (n1 := 64) (n2 := 8) (n := 72) rfl (by decide) (by fperm m8)
  have m10 := hmg (a := tc) (n1 := 72) (n2 := 4) (n := 76) rfl (by decide) (by fperm m9)
  have m11 := hmg (a := tc) (n1 := 76) (n2 := 4) (n := 80) rfl (by decide) (by fperm m10)
  have m12 := hmg (a := tc) (n1 := 80) (n2 := 8) (n := 88) rfl (by decide) (by fperm m11)
  have m13 := hmg (a := tc) (n1 := 88) (n2 := 8) (n := 96) rfl (by decide) (by fperm m12)
  have m14 := hmg (a := tc) (n1 := 96) (n2 := 8) (n := 104) rfl (by decide) (by fperm m13)
  have m15 := hmg (a := tc) (n1 := 104) (n2 := 8) (n := 112) rfl (by decide) (by fperm m14)
  have m16 := hmg (a := tc) (n1 := 112) (n2 := 8) (n := 120) rfl (by decide) (by fperm m15)
  exact (sep_emp (region tc 120)) ▸ m16

private theorem lkTcInitSpec_mono_b : SpecMono lkTcInitSpec := by
  rintro ⟨tc, st, saf, mrd, fl, hk, ⟨⟩⟩ m Q1 Q2 _ _ ⟨pool, R, hm, hk1⟩ himp
  exact ⟨pool, R, hm, fun m1 hm1 => himp _ _ (hk1 m1 hm1)⟩

private theorem lkTcClearErrSpec_mono_b : SpecMono lkTcClearErrSpec := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rt, err, pad, e1, e2, nm, R, hm, hk⟩ himp
  refine ⟨st, rt, err, pad, e1, e2, nm, R, hm, fun m1 hm1 => ?_⟩
  have h1 := hk m1 hm1
  by_cases he1 : e1 ≠ 0#64
  · rw [ite_eq_left he1] at h1 ⊢
    refine lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ m2 h2 => ?_
    by_cases he2 : e2 ≠ 0#64
    · rw [ite_eq_left he2] at h2 ⊢
      refine lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ m3 h3 => ?_
      by_cases hnm : nm ≠ 0#64
      · rw [ite_eq_left hnm] at h3 ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ h3 fun _ m4 h4 => himp _ _ h4
      · rw [ite_eq_right hnm] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right he2] at h2 ⊢
      by_cases hnm : nm ≠ 0#64
      · rw [ite_eq_left hnm] at h2 ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ m3 h3 => himp _ _ h3
      · rw [ite_eq_right hnm] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right he1] at h1 ⊢
    by_cases he2 : e2 ≠ 0#64
    · rw [ite_eq_left he2] at h1 ⊢
      refine lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ m2 h2 => ?_
      by_cases hnm : nm ≠ 0#64
      · rw [ite_eq_left hnm] at h2 ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ m3 h3 => himp _ _ h3
      · rw [ite_eq_right hnm] at h2 ⊢; exact himp _ _ h2
    · rw [ite_eq_right he2] at h1 ⊢
      by_cases hnm : nm ≠ 0#64
      · rw [ite_eq_left hnm] at h1 ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ m2 h2 => himp _ _ h2
      · rw [ite_eq_right hnm] at h1 ⊢; exact himp _ _ h1

private theorem lkLctxDestroySpec_mono_b : SpecMono lkLctxDestroySpec := by
  rintro ⟨rt, lctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hd, ni, pool, R, hm, hk⟩ himp
  exact ⟨hd, ni, pool, R, hm, fun m1 hm1 =>
    lkDecCoreSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ m2 hq => himp _ _ hq⟩

private theorem lkTcDestroySpec_mono_b : SpecMono lkTcDestroySpec := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkTcDestroySpec] at h ⊢
  exact lkTcClearErrSpec_mono_b _ _ _ _ _ _ h fun () m1 ⟨st, rt, R1, hm1, hd⟩ =>
    ⟨st, rt, R1, hm1, lkLctxDestroySpec_mono_b _ _ _ _ _ _ hd fun () m2 ⟨lp, hk, R2, hm2, hk2⟩ =>
      ⟨lp, hk, R2, hm2, fun m3 hm3 => himp _ _ (hk2 m3 hm3)⟩⟩

private theorem lkExprMapClearLoop_mono_b {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (hi : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprMapSlot} {m : Mem 64},
      lkExprMapClearLoop rt es i ss k1 m → lkExprMapClearLoop rt es i ss k2 m
  | _, [], _, h => hi _ h
  | _, s :: _, _, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#32
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecCoreSpec_mono hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprMapClearLoop_mono_b hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprMapClearLoop_mono_b hi hbr

private theorem lkExprMapClearSpec_mono_b : SpecMono lkExprMapClearSpec := by
  rintro ⟨rt, mp, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, R, hm, hbr⟩ himp
  refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact fun m1 hm1 => himp _ _ (hbr m1 hm1)
  · rw [ite_eq_right hes] at hbr ⊢
    rcases hbr with ⟨slots, hsl, hfit, hlp⟩
    exact ⟨slots, hsl, hfit, lkExprMapClearLoop_mono_b
      (fun m1 ⟨oldL, R1, hm1, hk1⟩ => ⟨oldL, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩) hlp⟩

private theorem lkExprPsetClearLoop_mono_b {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (hi : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprPsetSlot} {m : Mem 64},
      lkExprPsetClearLoop rt es i ss k1 m → lkExprPsetClearLoop rt es i ss k2 m
  | _, [], _, h => hi _ h
  | _, s :: _, _, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#64
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecCoreSpec_mono hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprPsetClearLoop_mono_b hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprPsetClearLoop_mono_b hi hbr

private theorem lkExprPsetClearSpec_mono_b : SpecMono lkExprPsetClearSpec := by
  rintro ⟨rt, sp, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, R, hm, hbr⟩ himp
  refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact fun m1 hm1 => himp _ _ (hbr m1 hm1)
  · rw [ite_eq_right hes] at hbr ⊢
    rcases hbr with ⟨slots, hsl, hfit, hlp⟩
    exact ⟨slots, hsl, hfit, lkExprPsetClearLoop_mono_b
      (fun m1 ⟨oldL, R1, hm1, hk1⟩ => ⟨oldL, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩) hlp⟩

private theorem lkTcStateClearCachesSpec_mono_b : SpecMono lkTcStateClearCachesSpec := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, R, hm, hc⟩ himp
  refine ⟨rt, R, hm, lkCps_mono lkExprMapClearSpec_mono_b hc fun () _ h =>
    lkCps_mono lkExprMapClearSpec_mono_b h fun () _ h =>
    lkCps_mono lkExprMapClearSpec_mono_b h fun () _ h =>
    lkCps_mono lkExprMapClearSpec_mono_b h fun () _ h =>
    lkCps_mono lkExprMapClearSpec_mono_b h fun () _ h =>
    lkCps_mono lkExprPsetClearSpec_mono_b h fun () _ h =>
    lkCps_mono lkExprPsetClearSpec_mono_b h himp⟩

private theorem c0MheapMallocSpec_mono_b : SpecMono c0MheapMallocSpec := by
  rintro ⟨rt, sz, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hm, hk⟩ himp
  exact ⟨regs, live, R, hm, fun p m' hres => himp _ _ (hk p m' hres)⟩

private theorem c0MheapFreeSpec_mono_b : SpecMono c0MheapFreeSpec := by
  rintro ⟨rt, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hbr⟩ himp
  refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => himp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp] at hbr ⊢
    rcases hbr with ⟨cap, hlv, hm, hk⟩
    exact ⟨cap, hlv, hm, fun regs' m' hg hm' => himp _ _ (hk regs' m' hg hm')⟩

private theorem cWrapExpE_mono_b {Γc : Env} {fn : Sym} {as : List Ty} {tc : BitVec 64}
    {mkArgs : BitVec 64 → Tup Val as} {m : Mem 64} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : cWrapExpE Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpE Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, ⟨P, hcall, hk⟩⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hstep := hk (ok, v, err, ()) m1 hp
  dsimp only at hstep ⊢
  cases ok
  · simp only [↓reduceIte] at hstep ⊢
    rcases hstep with ⟨cur, R3, h3, hbr⟩
    refine ⟨cur, R3, h3, ?_⟩; dsimp only at hbr ⊢
    by_cases hc : cur = 0#32 ∧ err ≠ 0#32
    · rw [ite_eq_left hc] at hbr ⊢
      rcases hbr with ⟨P2, hc2, hk2⟩
      exact ⟨P2, hc2, fun r m2 hp2 => himp _ _ (hk2 r m2 hp2)⟩
    · rw [ite_eq_right hc] at hbr ⊢; exact himp _ _ hbr
  · simp only [Bool.true_eq_false, ↓reduceIte] at hstep ⊢
    rcases hstep with ⟨P2, hc2, hk2⟩
    exact ⟨P2, hc2, fun r m2 hp2 => himp _ _ (hk2 r m2 hp2)⟩

private theorem cWrapExpB_mono_b {Γc : Env} {fn : Sym} {as : List Ty} {tc : BitVec 64}
    {mkArgs : BitVec 64 → Tup Val as} {m : Mem 64} {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : cWrapExpB Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpB Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, ⟨P, hcall, hk⟩⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hstep := hk (ok, v, err, ()) m1 hp
  dsimp only at hstep ⊢
  cases ok
  · simp only [↓reduceIte] at hstep ⊢
    rcases hstep with ⟨cur, R3, h3, hbr⟩
    refine ⟨cur, R3, h3, ?_⟩; dsimp only at hbr ⊢
    by_cases hc : cur = 0#32 ∧ err ≠ 0#32
    · rw [ite_eq_left hc] at hbr ⊢
      rcases hbr with ⟨P2, hc2, hk2⟩
      exact ⟨P2, hc2, fun r m2 hp2 => himp _ _ (hk2 r m2 hp2)⟩
    · rw [ite_eq_right hc] at hbr ⊢; exact himp _ _ hbr
  · simp only [Bool.true_eq_false, ↓reduceIte] at hstep ⊢; exact himp _ _ hstep

private theorem sfCb_has_of_fullEnv_wp {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    {pre suf : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hx0 : EnvXFree Γ₀)
    (hnot : f.name ∉ suf.map Fn.name)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro (foldFnEnv ro Ψ Γ₀ pre) Ψ f.body xs m Q (fun _ _ _ _ => False))
    (hxf : ∀ xs m Q X, S xs m Q X → S xs m Q (fun _ _ _ _ => False)) :
    (foldFnEnv ro Ψ Γ₀ (pre ++ f :: suf)).Has f.name S := by
  intro xs m Q X hs
  rw [foldFnEnv_append ro Ψ hx0 pre (f :: suf), foldFnEnv_cons, foldFnEnv_eq_of_not_mem hnot]
  dsimp only [extendFnEnv]
  rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, hwp xs m Q (hxf xs m Q X hs)⟩

private theorem sfCb_lift_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    {fns : List Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (hnot : g ∉ fns.map Fn.name)
    (h : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Γ₀ g as bs xs m Q (fun _ _ _ _ => False))
    (hxf : ∀ xs m Q X, S xs m Q X → S xs m Q (fun _ _ _ _ => False)) :
    (foldFnEnv ro Ψ Γ₀ fns).Has g S := fun xs m Q X hs => by
  rw [foldFnEnv_eq_of_not_mem hnot]
  exact h xs m Q (hxf xs m Q X hs)

private theorem sfCbWrapperFns_disj_fullRec_bool :
    (([lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc,
       lk_sf_ind_is_def_eq, lk_sf_ad_check, lk_sf_ad_ensure_sort, lk_sf_ad_is_prop,
       lk_sf_ad_is_def_eq] : List Fn).all fun f =>
      !(lkTcFullRecMod.fns.any fun g => g.name == f.name)) = true := by t_kernel_rfl

private theorem sfCbWrapperFns_disj_coreMod_bool :
    (([lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc,
       lk_sf_ind_is_def_eq, lk_sf_ad_check, lk_sf_ad_ensure_sort, lk_sf_ad_is_prop,
       lk_sf_ad_is_def_eq] : List Fn).all fun f =>
      !(sfAssemblyCoreMod.fns.any fun g => g.name == f.name)) = true := by t_kernel_rfl

private theorem sfCbWrapperFns_disj_liveCert_bool :
    (([lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc,
       lk_sf_ind_is_def_eq, lk_sf_ad_check, lk_sf_ad_ensure_sort, lk_sf_ad_is_prop,
       lk_sf_ad_is_def_eq] : List Fn).all fun f =>
      !(lkTcStateLiveCertMod.fns.any fun g => g.name == f.name)) = true := by t_kernel_rfl

private theorem sfCbWrapperFns_names_in_slice_bool :
    (([lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc,
       lk_sf_ind_is_def_eq, lk_sf_ad_check, lk_sf_ad_ensure_sort, lk_sf_ad_is_prop,
       lk_sf_ad_is_def_eq] : List Fn).all fun f =>
      (lkSfIndHelperSrc_fns ++ lkSfAdCbSrc_fns).any fun g => g.name == f.name) = true := by
  t_kernel_rfl

private theorem swap_cell64_exists {a v0 v1 : BitVec 64} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hm0 : (cell64 a v0 ⋆ R) m0) :
    ∃ mR m1, (cell64 a v0 ⋆ Eq mR) m0 ∧ R mR ∧ (cell64 a v1 ⋆ Eq mR) m1 ∧
      (cell64 a v1 ⋆ R) m1 := by
  obtain ⟨mc0, mR, hu0, hd0, hc0, hR⟩ := sep_iff.mp hm0
  have hc0Eq : mc0 = (scalarToBytes i64 v0).At a := hc0.symm
  have hd1 : ((scalarToBytes i64 v1).At a).inter mR = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro q; rw [getElem?_empty]
    cases hq : (((scalarToBytes i64 v1).At a).inter mR)[q]? with
    | none => rfl
    | some _ =>
      have hmi : q ∈ ((scalarToBytes i64 v1).At a).inter mR :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hq]; rfl)
      rw [inter_eq, mem_inter_iff] at hmi
      have hq0 : q ∈ mc0 := by
        rw [hc0Eq, mem_At_iff, scalarToBytes_length i64 v0]
        rw [mem_At_iff, scalarToBytes_length i64 v1] at hmi; exact hmi.1
      have hbad : q ∈ mc0.inter mR := by rw [inter_eq, mem_inter_iff]; exact ⟨hq0, hmi.2⟩
      rw [hd0] at hbad; exact absurd hbad (by simp)
  let m1 : Mem 64 := ((scalarToBytes i64 v1).At a).union mR
  exact ⟨mR, m1, sep_iff.mpr ⟨mc0, mR, hu0, hd0, hc0, rfl⟩, hR,
    sep_iff.mpr ⟨(scalarToBytes i64 v1).At a, mR, rfl, hd1, rfl, rfl⟩,
    sep_iff.mpr ⟨(scalarToBytes i64 v1).At a, mR, rfl, hd1, rfl, hR⟩⟩

private theorem lkInDeg_decSharedAt_b {H : LkHeapMap} {x : BitVec 64} {obj : LkHeapObj}
    (hx : H x = some obj) :
    ∀ (addrs : List (BitVec 64)) (p : BitVec 64),
      lkInDeg (H.insert x { obj with hdr := lkDecRc1 obj.hdr }) addrs p = lkInDeg H addrs p
  | [], _ => rfl
  | q :: qs, p => by
    dsimp only [lkInDeg]
    rw [lkInDeg_decSharedAt_b hx qs p]
    by_cases hqx : q = x
    · subst hqx; simp [LkHeapMap.insert, hx]
    · simp [LkHeapMap.insert, hqx]

private theorem lkRcInv_dec_nonLast_b {H : LkHeapMap} {R_bg : BitVec 64 → Nat}
    {x : BitVec 64} {rest : List (BitVec 64)} {obj : LkHeapObj}
    (hx : H x = some obj)
    (hrc : LkRcInv H (fun p => R_bg p + (x :: rest).count p))
    (hnl : lkRcIsLastRef obj.hdr.rc = false) :
    LkRcInv (H.insert x { obj with hdr := lkDecRc1 obj.hdr }) (fun p => R_bg p + rest.count p) := by
  obtain ⟨addrs, hnd, hdom, hacc⟩ := hrc
  let H' := H.insert x { obj with hdr := lkDecRc1 obj.hdr }
  refine ⟨addrs, hnd, fun p => ?_, fun p o hp => ?_⟩
  · rw [← hdom p]; constructor
    · rintro ⟨o', ho'⟩
      by_cases hpx : p = x
      · subst hpx; exact ⟨obj, hx⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at ho'; exact ⟨o', ho'⟩
    · rintro ⟨o', ho'⟩
      by_cases hpx : p = x
      · subst p; exact ⟨{ obj with hdr := lkDecRc1 obj.hdr }, by simp [LkHeapMap.insert]⟩
      · exact ⟨o', by simp [LkHeapMap.insert, hpx, ho']⟩
  · rw [lkInDeg_decSharedAt_b hx addrs p]
    by_cases hpx : p = x
    · subst p; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      have hcnt : (x :: rest).count x = rest.count x + 1 := by simp
      rcases hacc x obj hx with hst | ⟨hge, hpos, hlt⟩
      · left; dsimp only [lkDecRc1]
        have hnot1 : ¬ (1 < obj.hdr.rc.toNat ∧ obj.hdr.rc.toNat < 2 ^ 31) := by
          rw [hst]; decide
        have hnot2 :
            ¬ (lkRcStickyDrop.toNat < obj.hdr.rc.toNat ∧ obj.hdr.rc.toNat < 4294967295) := by
          rw [hst]; decide
        rw [ite_eq_right hnot1, ite_eq_right hnot2]; exact hst
      · right
        have hrcNe1 : obj.hdr.rc ≠ 1#32 := fun h1 => by
          simp [lkRcIsLastRef, h1] at hnl
        have hrcGe2 : 2 ≤ obj.hdr.rc.toNat := by
          have h1 : obj.hdr.rc.toNat ≠ 1 := fun h1 => hrcNe1 (BitVec.eq_of_toNat_eq h1)
          omega
        have hdec : (lkDecRc1 obj.hdr).rc = obj.hdr.rc - 1#32 := by
          dsimp only [lkDecRc1]; rw [ite_eq_left ⟨by omega, hlt⟩]
        have hdecNat : (lkDecRc1 obj.hdr).rc.toNat = obj.hdr.rc.toNat - 1 := by
          rw [hdec, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
            show (1#32 : BitVec 32).toNat = 1 from rfl]
        dsimp only at hge ⊢; rw [hcnt] at hge
        exact ⟨by omega, by omega, by omega⟩
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp
      have hcnt : (x :: rest).count p = rest.count p := by
        simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpx)]
      have ha := hacc p o hp; dsimp only at ha ⊢; rw [hcnt] at ha; exact ha

public section

/-! ## 1. Real Compiled Wrapper List, `lkSfFullMod.fns` Membership, & Zero Shadowing -/

/-- Exact ordered list of all `9` real compiled C0 callback wrapper `Fn`s from
`SingleFile/Kernel.lean`: `4` shared helpers (`lk_sf_tc_err_to_ad_err`, `lk_sf_sync_ctx_env`,
`lk_sf_alloc_tc`, `lk_sf_free_tc`), `1` `SF-3b` inductive callback (`lk_sf_ind_is_def_eq`), and
all `4` `LkAddDeclTcOps` callbacks (`lk_sf_ad_check`, `lk_sf_ad_ensure_sort`, `lk_sf_ad_is_prop`,
`lk_sf_ad_is_def_eq`). -/
@[expose] def sfCbWrapperFns : List Fn :=
  [ lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc
  , lk_sf_ind_is_def_eq
  , lk_sf_ad_check, lk_sf_ad_ensure_sort, lk_sf_ad_is_prop, lk_sf_ad_is_def_eq ]

/-- Every wrapper `Fn` in `sfCbWrapperFns` belongs literally to `lkSfFullMod.fns` (`0` mocks!). -/
theorem sfCbWrapperFns_sub_lkSfFullMod :
    ∀ f ∈ sfCbWrapperFns, f ∈ lkSfFullMod.fns := by
  intro f hf
  simp only [sfCbWrapperFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  have hInd : ∀ g ∈ lkSfIndHelperSrc_fns, g ∈ lkSfFullMod.fns := fun g hg => by
    dsimp only [lkSfFullMod, lkSfIndLayer_fns]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg))))
  have hAd : ∀ g ∈ lkSfAdCbSrc_fns, g ∈ lkSfFullMod.fns := fun g hg => by
    dsimp only [lkSfFullMod, lkSfAdLayer_fns]
    exact List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg)))
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hInd _ (by dsimp only [lkSfIndHelperSrc_fns]; mlistB)
  · exact hInd _ (by dsimp only [lkSfIndHelperSrc_fns]; mlistB)
  · exact hInd _ (by dsimp only [lkSfIndHelperSrc_fns]; mlistB)
  · exact hInd _ (by dsimp only [lkSfIndHelperSrc_fns]; mlistB)
  · exact hInd _ (by dsimp only [lkSfIndHelperSrc_fns]; mlistB)
  · exact hAd _ (by dsimp only [lkSfAdCbSrc_fns]; mlistB)
  · exact hAd _ (by dsimp only [lkSfAdCbSrc_fns]; mlistB)
  · exact hAd _ (by dsimp only [lkSfAdCbSrc_fns]; mlistB)
  · exact hAd _ (by dsimp only [lkSfAdCbSrc_fns]; mlistB)

/-- Every wrapper `Fn` in `sfCbWrapperFns` belongs literally to `lkSfFullSwarMod.fns`
(`0` mocks!). -/
theorem sfCbWrapperFns_sub_lkSfFullSwarMod :
    ∀ f ∈ sfCbWrapperFns, f ∈ lkSfFullSwarMod.fns := by
  intro f hf
  simp only [sfCbWrapperFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  have hInd : ∀ g ∈ lkSfIndHelperSrc_fns, g ∈ lkSfFullSwarMod.fns := fun g hg => by
    dsimp only [lkSfFullSwarMod, lkSfIndLayer_fns]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg))))
  have hAd : ∀ g ∈ lkSfAdCbSrc_fns, g ∈ lkSfFullSwarMod.fns := fun g hg => by
    dsimp only [lkSfFullSwarMod, lkSfAdLayer_fns]
    exact List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg)))
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hInd _ (by dsimp only [lkSfIndHelperSrc_fns]; mlistB)
  · exact hInd _ (by dsimp only [lkSfIndHelperSrc_fns]; mlistB)
  · exact hInd _ (by dsimp only [lkSfIndHelperSrc_fns]; mlistB)
  · exact hInd _ (by dsimp only [lkSfIndHelperSrc_fns]; mlistB)
  · exact hInd _ (by dsimp only [lkSfIndHelperSrc_fns]; mlistB)
  · exact hAd _ (by dsimp only [lkSfAdCbSrc_fns]; mlistB)
  · exact hAd _ (by dsimp only [lkSfAdCbSrc_fns]; mlistB)
  · exact hAd _ (by dsimp only [lkSfAdCbSrc_fns]; mlistB)
  · exact hAd _ (by dsimp only [lkSfAdCbSrc_fns]; mlistB)

/-- Kernel-checked (`t_kernel_rfl` on `lkSfIndHelperSrc_fns ++ lkSfAdCbSrc_fns` + structural slice)
name membership of all `9` wrappers in both `lkSfFullMod` and `lkSfFullSwarMod`. -/
theorem sfCbWrapperFns_names_in_fullMods :
    (∀ f ∈ sfCbWrapperFns, f.name ∈ (lkSfIndHelperSrc_fns ++ lkSfAdCbSrc_fns).map Fn.name) ∧
    (∀ f ∈ sfCbWrapperFns, f.name ∈ lkSfFullMod.fns.map Fn.name) ∧
    (∀ f ∈ sfCbWrapperFns, f.name ∈ lkSfFullSwarMod.fns.map Fn.name) := by
  refine ⟨fun f hf => ?_, fun f hf => List.mem_map_of_mem (sfCbWrapperFns_sub_lkSfFullMod f hf),
    fun f hf => List.mem_map_of_mem (sfCbWrapperFns_sub_lkSfFullSwarMod f hf)⟩
  have h := List.all_eq_true.mp sfCbWrapperFns_names_in_slice_bool f hf
  obtain ⟨g, hg, hgn⟩ := List.any_eq_true.mp h
  exact List.mem_map.mpr ⟨g, hg, beq_iff_eq.mp hgn⟩

theorem sfCbWrapperFns_nodup : (sfCbWrapperFns.map Fn.name).Nodup := by decide

/-- Zero-shadowing disjointness (`t_kernel_rfl`): none of the `9` wrappers collides with any
function in `lkTcFullRecMod` (`102` fns), `sfAssemblyCoreMod` (`804` fns), or
`lkTcStateLiveCertMod` (`336` fns). -/
theorem sfCbWrapperFns_zero_shadowing :
    (∀ f ∈ sfCbWrapperFns, f.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
    (∀ f ∈ sfCbWrapperFns, f.name ∉ sfAssemblyCoreMod.fns.map Fn.name) ∧
    (∀ f ∈ sfCbWrapperFns, f.name ∉ lkTcStateLiveCertMod.fns.map Fn.name) := by
  refine ⟨fun f hf hmem => ?_, fun f hf hmem => ?_, fun f hf hmem => ?_⟩
  · have h := List.all_eq_true.mp sfCbWrapperFns_disj_fullRec_bool f hf
    obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hmem
    have ha : (lkTcFullRecMod.fns.any fun g => g.name == f.name) = true :=
      List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hgn⟩
    rw [ha] at h; cases h
  · have h := List.all_eq_true.mp sfCbWrapperFns_disj_coreMod_bool f hf
    obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hmem
    have ha : (sfAssemblyCoreMod.fns.any fun g => g.name == f.name) = true :=
      List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hgn⟩
    rw [ha] at h; cases h
  · have h := List.all_eq_true.mp sfCbWrapperFns_disj_liveCert_bool f hf
    obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hmem
    have ha : (lkTcStateLiveCertMod.fns.any fun g => g.name == f.name) = true :=
      List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hgn⟩
    rw [ha] at h; cases h

/-! ## 2. Zero-Shadowing Callback Environment `sfCbFullEnv ro Ψ Γalg` & All `9` Wrapper WPs -/

/-- `XPost := False`-normalized base environment over `sfAssemblyFullEnv Ψ Γalg` (`EnvXFree`). -/
@[expose] def sfCbBaseEnv (Ψ : CodeSpecEnv) (Γalg : Env) : Env :=
  fun g as bs xs m P _ => sfAssemblyFullEnv Ψ Γalg g as bs xs m P (fun _ _ _ _ => False)

private theorem sfCbBaseEnv_xFree (Ψ : CodeSpecEnv) (Γalg : Env) :
    EnvXFree (sfCbBaseEnv Ψ Γalg) :=
  fun _ _ _ _ _ _ _ _ h => h

/-- Zero-shadowing unified callback environment folding ALL `9` real compiled C0 wrappers in
`sfCbWrapperFns ⊆ lkSfFullMod.fns` over `SF-E1`'s `438 + 804`-fn `sfAssemblyFullEnv Ψ Γalg`! -/
@[expose] def sfCbFullEnv (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env) : Env :=
  foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) sfCbWrapperFns

theorem sfCbFullEnv_xFree (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env) :
    EnvXFree (sfCbFullEnv ro Ψ Γalg) :=
  foldFnEnv_xFree ro Ψ (sfCbBaseEnv Ψ Γalg) sfCbWrapperFns

/-- Lift any `XPost := False` call in `sfAssemblyFullEnv Ψ Γalg` for a non-wrapper symbol
unconditionally into `sfCbFullEnv ro Ψ Γalg`. -/
theorem sfCbFullEnv_lift_assembly (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env)
    {g : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (hnot : g ∉ sfCbWrapperFns.map Fn.name)
    (h : sfAssemblyFullEnv Ψ Γalg g as bs xs m Q (fun _ _ _ _ => False)) :
    sfCbFullEnv ro Ψ Γalg g as bs xs m Q X := by
  unfold sfCbFullEnv; rw [foldFnEnv_eq_of_not_mem hnot]; exact h

/-- Lift any `lkTcFullRecEnv` derivation of `fn ∈ lkTcFullRecMod.fns` into `sfAssemblyFullEnv`. -/
theorem sfAssemblyFullEnv_of_fullRec (Ψ : CodeSpecEnv) (Γalg : Env)
    {k : Nat} {fn : Fn} (hfn : fn ∈ lkTcFullRecMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : lkTcFullRecEnv (sfAssemblyExtEnv Ψ Γalg) k fn.name fn.as fn.rs xs m Q X) :
    sfAssemblyFullEnv Ψ Γalg fn.name fn.as fn.rs xs m Q X :=
  sfAssemblyRec_envSub_full Ψ Γalg fn.name fn.as fn.rs xs m Q X
    (Or.inl ⟨List.mem_map_of_mem hfn, k, h⟩)

/-- Lift any `lkTcStateFullCertSpecs` entry directly into `sfAssemblyFullEnv Ψ Γalg` (`0`
shadowing, since `lkTcStateLiveCertMod` is disjoint from `lkTcFullRecMod`!). -/
theorem sfAssemblyFullEnv_has_liveCert (Ψ : CodeSpecEnv) (Γalg : Env)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ lkTcStateFullCertSpecs)
    (hnot : nm ∉ lkTcFullRecMod.fns.map Fn.name) :
    (sfAssemblyFullEnv Ψ Γalg).Has nm S := by
  intro xs m Q X hs
  exact (Env.override_neg hnot).mpr (lkTcStateFullCert_lift_ext hmem xs m Q X hs)

/-- `sfAssemblyFullEnv Ψ Γalg` satisfies `lkTcStateClearCachesSpec`, `c0MheapMallocSpec`,
`c0MheapFreeSpec`, `lkTcInitSpec`, `lkTcDestroySpec`, and `lkIncSpec` directly from compiled
`lkTcStateLiveCertMod` (`0` mocks!). -/
theorem sfAssemblyFullEnv_has_cb_callees (Ψ : CodeSpecEnv) (Γalg : Env) :
    (sfAssemblyFullEnv Ψ Γalg).Has "lk_tc_state_clear_caches" lkTcStateClearCachesSpec ∧
    (sfAssemblyFullEnv Ψ Γalg).Has "c0_mheap_malloc" c0MheapMallocSpec ∧
    (sfAssemblyFullEnv Ψ Γalg).Has "c0_mheap_free" c0MheapFreeSpec ∧
    (sfAssemblyFullEnv Ψ Γalg).Has "lk_tc_init" lkTcInitSpec ∧
    (sfAssemblyFullEnv Ψ Γalg).Has "lk_tc_destroy" lkTcDestroySpec ∧
    (sfAssemblyFullEnv Ψ Γalg).Has "lk_inc" lkIncSpec := by
  have hnot : ∀ nm : Sym,
      (lkTcFullRecMod.fns.any fun g => g.name == nm) = false →
      nm ∉ lkTcFullRecMod.fns.map Fn.name := fun nm hf hmem => by
    obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hmem
    have ha : (lkTcFullRecMod.fns.any fun g => g.name == nm) = true :=
      List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hgn⟩
    rw [ha] at hf; cases hf
  have hSt : ∀ {nm as bs} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkTcStateClosedSpecs →
      ⟨nm, as, bs, S, false⟩ ∈ lkTcStateFullCertSpecs := fun h =>
    List.mem_append_right _ h
  have hRt : ∀ {nm as bs} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs →
      ⟨nm, as, bs, S, false⟩ ∈ lkTcStateFullCertSpecs := fun h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ h))))))))
  have hMh : ∀ {nm as bs} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ multiHeapSpecs →
      ⟨nm, as, bs, S, false⟩ ∈ lkTcStateFullCertSpecs := fun h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ h))))))))
  refine ⟨sfAssemblyFullEnv_has_liveCert Ψ Γalg
      (hSt (by dsimp only [lkTcStateClosedSpecs]; mlistB)) (hnot _ (by t_kernel_rfl)),
    sfAssemblyFullEnv_has_liveCert Ψ Γalg
      (hMh (by dsimp only [multiHeapSpecs]; mlistB)) (hnot _ (by t_kernel_rfl)),
    sfAssemblyFullEnv_has_liveCert Ψ Γalg
      (hMh (by dsimp only [multiHeapSpecs]; mlistB)) (hnot _ (by t_kernel_rfl)),
    sfAssemblyFullEnv_has_liveCert Ψ Γalg
      (hSt (by dsimp only [lkTcStateClosedSpecs]; mlistB)) (hnot _ (by t_kernel_rfl)),
    sfAssemblyFullEnv_has_liveCert Ψ Γalg
      (hSt (by dsimp only [lkTcStateClosedSpecs]; mlistB)) (hnot _ (by t_kernel_rfl)),
    sfAssemblyFullEnv_has_liveCert Ψ Γalg
      (hRt (by dsimp only [lkEnvRuntimeSpecs]; mlistB)) (hnot _ (by t_kernel_rfl))⟩

/-- Real compiled `lk_sf_tc_err_to_ad_err` in `sfCbFullEnv ro Ψ Γalg`. -/
theorem sfCbFullEnv_has_tc_err_to_ad_err (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env) :
    (sfCbFullEnv ro Ψ Γalg).Has "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := by
  unfold sfCbFullEnv sfCbWrapperFns
  change (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) ([] ++ lk_sf_tc_err_to_ad_err :: _)).Has
    "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec
  refine sfCb_has_of_fullEnv_wp (sfCbBaseEnv_xFree Ψ Γalg) (by decide)
    (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd (lk_sf_tc_err_to_ad_err_wp _ xs m Q _ hs))
    (fun _ _ _ _ h => h)

/-- Real compiled `lk_sf_sync_ctx_env` in `sfCbFullEnv ro Ψ Γalg`. -/
theorem sfCbFullEnv_has_sync_ctx_env (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env) :
    (sfCbFullEnv ro Ψ Γalg).Has "lk_sf_sync_ctx_env"
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) := by
  have hClr0 := (sfAssemblyFullEnv_has_cb_callees Ψ Γalg).1
  have hClr : (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) [lk_sf_tc_err_to_ad_err]).Has
      "lk_tc_state_clear_caches" lkTcStateClearCachesSpec :=
    sfCb_lift_prev (by decide) (fun xs m Q hs => hClr0 xs m Q _ hs) (fun _ _ _ _ h => h)
  unfold sfCbFullEnv sfCbWrapperFns
  change (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg)
    ([lk_sf_tc_err_to_ad_err] ++ lk_sf_sync_ctx_env :: _)).Has
    "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec)
  refine sfCb_has_of_fullEnv_wp (sfCbBaseEnv_xFree Ψ Γalg) (by decide)
    (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
      (lk_sf_sync_ctx_env_wp _ lkTcStateClearCachesSpec_mono_b hClr xs m Q _ hs))
    (fun _ _ _ _ h => h)

/-- Canonical `lk_sf_alloc_tc` spec over real compiled callees. -/
abbrev sfCbAllocTcSpec : Spec [i64, i64, i64, i32] [i64] :=
  lkSfAllocTcSpec (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) c0MheapMallocSpec lkTcInitSpec

/-- Canonical `lk_sf_free_tc` spec over real compiled callees. -/
abbrev sfCbFreeTcSpec : Spec [i64] [] :=
  lkSfFreeTcSpec lkTcDestroySpec c0MheapFreeSpec

theorem sfCbAllocTcSpec_mono : SpecMono sfCbAllocTcSpec :=
  lkSfAllocTcSpec_mono (lkSfSyncCtxEnvSpec_mono lkTcStateClearCachesSpec_mono_b)
    c0MheapMallocSpec_mono_b lkTcInitSpec_mono_b

theorem sfCbFreeTcSpec_mono : SpecMono sfCbFreeTcSpec :=
  lkSfFreeTcSpec_mono lkTcDestroySpec_mono_b c0MheapFreeSpec_mono_b

/-- Real compiled `lk_sf_alloc_tc` in `sfCbFullEnv ro Ψ Γalg`. -/
theorem sfCbFullEnv_has_alloc_tc (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env) :
    (sfCbFullEnv ro Ψ Γalg).Has "lk_sf_alloc_tc" sfCbAllocTcSpec := by
  let pre := [lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env]
  have hC := sfAssemblyFullEnv_has_cb_callees Ψ Γalg
  have hClr : (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) [lk_sf_tc_err_to_ad_err]).Has
      "lk_tc_state_clear_caches" lkTcStateClearCachesSpec :=
    sfCb_lift_prev (by decide) (fun xs m Q hs => hC.1 xs m Q _ hs) (fun _ _ _ _ h => h)
  have hSync : (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) pre).Has "lk_sf_sync_ctx_env"
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) := by
    change (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg)
      ([lk_sf_tc_err_to_ad_err] ++ lk_sf_sync_ctx_env :: [])).Has
      "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec)
    exact sfCb_has_of_fullEnv_wp (sfCbBaseEnv_xFree Ψ Γalg) (by decide)
      (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
        (lk_sf_sync_ctx_env_wp _ lkTcStateClearCachesSpec_mono_b hClr xs m Q _ hs))
      (fun _ _ _ _ h => h)
  have hMal : (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) pre).Has
      "c0_mheap_malloc" c0MheapMallocSpec :=
    sfCb_lift_prev (by decide) (fun xs m Q hs => hC.2.1 xs m Q _ hs) (fun _ _ _ _ h => h)
  have hInit : (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) pre).Has
      "lk_tc_init" lkTcInitSpec :=
    sfCb_lift_prev (by decide) (fun xs m Q hs => hC.2.2.2.1 xs m Q _ hs) (fun _ _ _ _ h => h)
  have hInc : (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) pre).Has
      "lk_inc" lkIncSpec :=
    sfCb_lift_prev (by decide) (fun xs m Q hs => hC.2.2.2.2.2 xs m Q _ hs) (fun _ _ _ _ h => h)
  unfold sfCbFullEnv sfCbWrapperFns
  change (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) (pre ++ lk_sf_alloc_tc :: _)).Has
    "lk_sf_alloc_tc" _
  refine sfCb_has_of_fullEnv_wp (sfCbBaseEnv_xFree Ψ Γalg) (by decide)
    (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
      (lk_sf_alloc_tc_wp _ (lkSfSyncCtxEnvSpec_mono lkTcStateClearCachesSpec_mono_b)
        c0MheapMallocSpec_mono_b lkTcInitSpec_mono_b hSync hMal hInit hInc xs m Q _ hs))
    (fun _ _ _ _ h => h)

/-- Real compiled `lk_sf_free_tc` in `sfCbFullEnv ro Ψ Γalg`. -/
theorem sfCbFullEnv_has_free_tc (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env) :
    (sfCbFullEnv ro Ψ Γalg).Has "lk_sf_free_tc" sfCbFreeTcSpec := by
  let pre := [lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc]
  have hC := sfAssemblyFullEnv_has_cb_callees Ψ Γalg
  have hDest : (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) pre).Has
      "lk_tc_destroy" lkTcDestroySpec :=
    sfCb_lift_prev (by decide) (fun xs m Q hs => hC.2.2.2.2.1 xs m Q _ hs) (fun _ _ _ _ h => h)
  have hFree : (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) pre).Has
      "c0_mheap_free" c0MheapFreeSpec :=
    sfCb_lift_prev (by decide) (fun xs m Q hs => hC.2.2.1 xs m Q _ hs) (fun _ _ _ _ h => h)
  unfold sfCbFullEnv sfCbWrapperFns
  change (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) (pre ++ lk_sf_free_tc :: _)).Has
    "lk_sf_free_tc" _
  refine sfCb_has_of_fullEnv_wp (sfCbBaseEnv_xFree Ψ Γalg) (by decide)
    (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
      (lk_sf_free_tc_wp _ lkTcDestroySpec_mono_b c0MheapFreeSpec_mono_b hDest hFree xs m Q _ hs))
    (fun _ _ _ _ h => h)

/-- Exact compiled `sfAssemblyFullEnv` call contract (`XPost := False`). -/
@[expose] def sfAsmCallSpec (Ψ : CodeSpecEnv) (Γalg : Env) (nm : Sym) (as bs : List Ty) :
    Spec as bs :=
  fun xs m Q _ => sfAssemblyFullEnv Ψ Γalg nm as bs xs m Q (fun _ _ _ _ => False)

private theorem sfAsmCallSpec_core_wrapE_mono (Ψ : CodeSpecEnv) (Γalg : Env) {fn : Fn}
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

theorem sfAsmCallSpec_check_mono (Ψ : CodeSpecEnv) (Γalg : Env) :
    SpecMono (sfAsmCallSpec Ψ Γalg "lk_tc_check" t3 t1) :=
  sfAsmCallSpec_core_wrapE_mono Ψ Γalg (fn := lk_tc_check)
    (by dsimp only [lkTcCoreRecFns]; mlistB)
    (fun _ _ _ _ X1 h _ X2 hi => cWrapExpE_mono_b (X1 := X1) (X2 := X2) h hi)

theorem sfAsmCallSpec_ensureSort_mono (Ψ : CodeSpecEnv) (Γalg : Env) :
    SpecMono (sfAsmCallSpec Ψ Γalg "lk_tc_ensure_sort" t3 t1) :=
  sfAsmCallSpec_core_wrapE_mono Ψ Γalg (fn := lk_tc_ensure_sort)
    (by dsimp only [lkTcCoreRecFns]; mlistB)
    (fun _ _ _ _ X1 h _ X2 hi => cWrapExpE_mono_b (X1 := X1) (X2 := X2) h hi)

theorem sfAsmCallSpec_isProp_mono (Ψ : CodeSpecEnv) (Γalg : Env) :
    SpecMono (sfAsmCallSpec Ψ Γalg "lk_tc_is_prop" t2 [i32]) :=
  sfAsmCallSpec_core_wrapE_mono Ψ Γalg (fn := lk_tc_is_prop)
    (by dsimp only [lkTcCoreRecFns]; mlistB)
    (fun _ _ _ _ X1 h _ X2 hi => cWrapExpB_mono_b (X1 := X1) (X2 := X2) h hi)

theorem sfAsmCallSpec_isDefEq_mono (Ψ : CodeSpecEnv) (Γalg : Env) :
    SpecMono (sfAsmCallSpec Ψ Γalg "lk_tc_is_def_eq" t3 [i32]) :=
  sfAsmCallSpec_core_wrapE_mono Ψ Γalg (fn := lk_tc_is_def_eq)
    (by dsimp only [lkTcCoreRecFns]; mlistB)
    (fun _ _ _ _ X1 h _ X2 hi => cWrapExpB_mono_b (X1 := X1) (X2 := X2) h hi)

/-- Direct `Func.wpRoInd` spec for ALL `5` real compiled callback wrappers (`lk_sf_ind_is_def_eq`,
`lk_sf_ad_check`, `lk_sf_ad_ensure_sort`, `lk_sf_ad_is_prop`, `lk_sf_ad_is_def_eq`) in
zero-shadowing
`sfCbFullEnv ro Ψ Γalg`! -/
theorem sfCbFullEnv_has_all_5_callbacks (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env) :
    (sfCbFullEnv ro Ψ Γalg).Has "lk_sf_ind_is_def_eq"
      (lkSfIndIsDefEqSpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_is_def_eq" t3 [i32]) sfCbFreeTcSpec) ∧
    (sfCbFullEnv ro Ψ Γalg).Has "lk_sf_ad_check"
      (lkSfAdExprCbSpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_check" t3 t1) sfCbFreeTcSpec 13#32) ∧
    (sfCbFullEnv ro Ψ Γalg).Has "lk_sf_ad_ensure_sort"
      (lkSfAdExprCbSpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_ensure_sort" t3 t1) sfCbFreeTcSpec 7#32) ∧
    (sfCbFullEnv ro Ψ Γalg).Has "lk_sf_ad_is_prop"
      (lkSfAdIsPropSpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_is_prop" t2 [i32]) sfCbFreeTcSpec) ∧
    (sfCbFullEnv ro Ψ Γalg).Has "lk_sf_ad_is_def_eq"
      (lkSfAdIsDefEqSpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_is_def_eq" t3 [i32]) sfCbFreeTcSpec) := by
  have hC := sfAssemblyFullEnv_has_cb_callees Ψ Γalg
  have hxf := sfCbBaseEnv_xFree Ψ Γalg
  have hPreHelpers : ∀ (tail : List Fn),
      "lk_sf_tc_err_to_ad_err" ∉ tail.map Fn.name →
      "lk_sf_alloc_tc" ∉ tail.map Fn.name →
      "lk_sf_free_tc" ∉ tail.map Fn.name →
      let pre := [lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc] ++ tail
      (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) pre).Has
        "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec ∧
      (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) pre).Has
        "lk_sf_alloc_tc" sfCbAllocTcSpec ∧
      (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) pre).Has
        "lk_sf_free_tc" sfCbFreeTcSpec := by
    intro tail hnErr hnAl hnFr
    have hMap : (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg)
        ([] ++ lk_sf_tc_err_to_ad_err ::
          ([lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc] ++ tail))).Has
        "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec :=
      sfCb_has_of_fullEnv_wp hxf
        (by
          intro hmem
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          rcases hmem with (h | h | h) | h
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact hnErr h)
        (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd (lk_sf_tc_err_to_ad_err_wp _ xs m Q _ hs))
        (fun _ _ _ _ h => h)
    have hClr : (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) [lk_sf_tc_err_to_ad_err]).Has
        "lk_tc_state_clear_caches" lkTcStateClearCachesSpec :=
      sfCb_lift_prev (by decide) (fun xs m Q hs => hC.1 xs m Q _ hs) (fun _ _ _ _ h => h)
    have hSync : (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg)
        [lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env]).Has "lk_sf_sync_ctx_env"
        (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) := by
      change (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg)
        ([lk_sf_tc_err_to_ad_err] ++ lk_sf_sync_ctx_env :: [])).Has _ _
      exact sfCb_has_of_fullEnv_wp hxf (by decide)
        (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
          (lk_sf_sync_ctx_env_wp _ lkTcStateClearCachesSpec_mono_b hClr xs m Q _ hs))
        (fun _ _ _ _ h => h)
    have hAl : (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg)
        ([lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env] ++ lk_sf_alloc_tc ::
          (lk_sf_free_tc :: tail))).Has "lk_sf_alloc_tc" sfCbAllocTcSpec :=
      sfCb_has_of_fullEnv_wp hxf
        (by
          intro hmem
          simp only [List.map_cons, List.mem_cons] at hmem
          rcases hmem with h | h
          · exact absurd h (by decide)
          · exact hnAl h)
        (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
          (lk_sf_alloc_tc_wp _ (lkSfSyncCtxEnvSpec_mono lkTcStateClearCachesSpec_mono_b)
            c0MheapMallocSpec_mono_b lkTcInitSpec_mono_b hSync
            (sfCb_lift_prev (by decide) (fun xs m Q hs => hC.2.1 xs m Q _ hs) (fun _ _ _ _ h => h))
            (sfCb_lift_prev (by decide) (fun xs m Q hs => hC.2.2.2.1 xs m Q _ hs)
              (fun _ _ _ _ h => h))
            (sfCb_lift_prev (by decide) (fun xs m Q hs => hC.2.2.2.2.2 xs m Q _ hs)
              (fun _ _ _ _ h => h))
            xs m Q _ hs))
        (fun _ _ _ _ h => h)
    have hFr : (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg)
        ([lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc] ++ lk_sf_free_tc :: tail)).Has
        "lk_sf_free_tc" sfCbFreeTcSpec :=
      sfCb_has_of_fullEnv_wp hxf hnFr
        (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
          (lk_sf_free_tc_wp _ lkTcDestroySpec_mono_b c0MheapFreeSpec_mono_b
            (sfCb_lift_prev (fns := [lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc])
              (by decide) (fun xs m Q hs => hC.2.2.2.2.1 xs m Q _ hs) (fun _ _ _ _ h => h))
            (sfCb_lift_prev (fns := [lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc])
              (by decide) (fun xs m Q hs => hC.2.2.1 xs m Q _ hs) (fun _ _ _ _ h => h))
            xs m Q _ hs))
        (fun _ _ _ _ h => h)
    exact ⟨by simpa using hMap, by simpa using hAl, by simpa using hFr⟩
  have h1 := hPreHelpers [] (by decide) (by decide) (by decide)
  have h2 := hPreHelpers [lk_sf_ind_is_def_eq] (by decide) (by decide) (by decide)
  have h3 := hPreHelpers [lk_sf_ind_is_def_eq, lk_sf_ad_check] (by decide) (by decide) (by decide)
  have h4 := hPreHelpers [lk_sf_ind_is_def_eq, lk_sf_ad_check, lk_sf_ad_ensure_sort]
    (by decide) (by decide) (by decide)
  have h5 := hPreHelpers [lk_sf_ind_is_def_eq, lk_sf_ad_check, lk_sf_ad_ensure_sort,
    lk_sf_ad_is_prop] (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold sfCbFullEnv sfCbWrapperFns
    change (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg)
      (([lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc] ++ []) ++
       lk_sf_ind_is_def_eq :: _)).Has _ _
    exact sfCb_has_of_fullEnv_wp hxf (by decide)
      (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
        (lk_sf_ind_is_def_eq_wp _ sfCbAllocTcSpec_mono
          (sfAsmCallSpec_isDefEq_mono Ψ Γalg) sfCbFreeTcSpec_mono
          h1.2.1 (sfCb_lift_prev (by decide) (fun _ _ _ h => h) (fun _ _ _ _ h => h))
          h1.1 h1.2.2 xs m Q _ hs))
      (fun _ _ _ _ h => h)
  · unfold sfCbFullEnv sfCbWrapperFns
    change (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg)
      (([lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc] ++
        [lk_sf_ind_is_def_eq]) ++ lk_sf_ad_check :: _)).Has _ _
    exact sfCb_has_of_fullEnv_wp hxf (by decide)
      (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
        (lk_sf_ad_check_wp _ sfCbAllocTcSpec_mono
          (sfAsmCallSpec_check_mono Ψ Γalg) sfCbFreeTcSpec_mono
          h2.2.1 (sfCb_lift_prev (by decide) (fun _ _ _ h => h) (fun _ _ _ _ h => h))
          h2.1 h2.2.2 xs m Q _ hs))
      (fun _ _ _ _ h => h)
  · unfold sfCbFullEnv sfCbWrapperFns
    change (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg)
      (([lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc] ++
        [lk_sf_ind_is_def_eq, lk_sf_ad_check]) ++ lk_sf_ad_ensure_sort :: _)).Has _ _
    exact sfCb_has_of_fullEnv_wp hxf (by decide)
      (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
        (lk_sf_ad_ensure_sort_wp _ sfCbAllocTcSpec_mono
          (sfAsmCallSpec_ensureSort_mono Ψ Γalg) sfCbFreeTcSpec_mono
          h3.2.1 (sfCb_lift_prev (by decide) (fun _ _ _ h => h) (fun _ _ _ _ h => h))
          h3.1 h3.2.2 xs m Q _ hs))
      (fun _ _ _ _ h => h)
  · unfold sfCbFullEnv sfCbWrapperFns
    change (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg)
      (([lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc] ++
        [lk_sf_ind_is_def_eq, lk_sf_ad_check, lk_sf_ad_ensure_sort]) ++
       lk_sf_ad_is_prop :: _)).Has _ _
    exact sfCb_has_of_fullEnv_wp hxf (by decide)
      (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
        (lk_sf_ad_is_prop_wp _ sfCbAllocTcSpec_mono
          (sfAsmCallSpec_isProp_mono Ψ Γalg) sfCbFreeTcSpec_mono
          h4.2.1 (sfCb_lift_prev (by decide) (fun _ _ _ h => h) (fun _ _ _ _ h => h))
          h4.1 h4.2.2 xs m Q _ hs))
      (fun _ _ _ _ h => h)
  · unfold sfCbFullEnv sfCbWrapperFns
    change (foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg)
      (([lk_sf_tc_err_to_ad_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc] ++
        [lk_sf_ind_is_def_eq, lk_sf_ad_check, lk_sf_ad_ensure_sort, lk_sf_ad_is_prop]) ++
       lk_sf_ad_is_def_eq :: [])).Has _ _
    exact sfCb_has_of_fullEnv_wp hxf (by decide)
      (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
        (lk_sf_ad_is_def_eq_wp _ sfCbAllocTcSpec_mono
          (sfAsmCallSpec_isDefEq_mono Ψ Γalg) sfCbFreeTcSpec_mono
          h5.2.1 (sfCb_lift_prev (by decide) (fun _ _ _ h => h) (fun _ _ _ _ h => h))
          h5.1 h5.2.2 xs m Q _ hs))
      (fun _ _ _ _ h => h)

/-! ## 3. Real Compiled `lk_tc_ensure_sort`, `SfAssemblyInvLp0`, & Dynamic `tc` Alloc/Free -/

/-- Exact post-`lk_tc_init` / post-`lk_tc_check` counterpart of `SfAssemblyInvH` where
`tc->lparams == 0#64` (`cell64 (cfg.base.tc + 40#64) 0#64` in memory, while replacing that single
cell with some `lp : BitVec 64` recovers literal `SfAssemblyInvH cfg Ψ H Fr Δ lps k`). -/
@[expose] def SfAssemblyInvLp0 {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  ∃ (lp : BitVec 64) (R : Mem 64 → Prop),
    (cell64 (cfg.base.tc + 40#64) 0#64 ⋆ R) m ∧
    (∀ m1, (cell64 (cfg.base.tc + 40#64) lp ⋆ R) m1 → SfAssemblyInvH cfg Ψ H Fr Δ lps k m1)

/-- Compiled `lk_tc_ensure_sort` (`lk_sf_ad_ensure_sort`'s actual callee!) soundness inside
`sfAssemblyFullEnv Ψ Γalg`, delegating in 1 step through `lean__tc_ensure_sort` to
`lean__tc_ensure_sort_core` from `lkTcFullCicH_ind`! -/
theorem sfUnified_lk_tc_ensure_sort_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    (B : SfAssemblyWaveEBundle cfg Ψ Γalg)
    {H S Fr k Δ lps e s x' e' w m X} (hv : okV lps)
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hSs : s = 0#64 ∨ S s)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e') (hBw : InBound (w.eval v))
    (hx : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w)) :
    sfAssemblyFullEnv Ψ Γalg "lk_tc_ensure_sort" t3 t1 (cfg.base.tc, e, s, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X := by
  obtain ⟨hcic, hdeep, hdefeq⟩ := B.to_lower_triad
  have hmem : lk_tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistB
  have hmemL : lean__tc_ensure_sort ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistB)
  have hmemC : lean__tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistB)
  have hfull := lkTcFullCicH_ind B.hMeta.castMeta hcic hdeep hdefeq k
  have hCore : lkTcFullRecEnv (sfAssemblyExtEnv Ψ Γalg) (kBudget cfg.base.M k 3 0)
      "lean__tc_ensure_sort_core" t4 tExpE (cfg.base.rt, cfg.base.tc, e, s, ()) m
      (fun (ok, r, _, ()) m' => ∃ H', BorrowStepH S H H' ∧
        SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u')))
      (fun _ _ _ _ => False) :=
    hfull.ensureSortCore_ok (Nat.le_refl k) hv hm hfp hSe hSs hd hBw heT
      fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', fun hok =>
        let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := hr hok
        ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩
  have hWrap : lkTcFullRecEnv (sfAssemblyExtEnv Ψ Γalg) (kBudget cfg.base.M k 4 0)
      "lean__tc_ensure_sort" t4 tExpE (cfg.base.rt, cfg.base.tc, e, s, ()) m
      (fun (ok, r, _, ()) m' => ∃ H', BorrowStepH S H H' ∧
        SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u')))
      (fun _ _ _ _ => False) := by
    have hpos := kBudget_pos cfg.base.M k 4 0
    rw [show kBudget cfg.base.M k 4 0 = (kBudget cfg.base.M k 4 0 - 1) + 1 by omega]
    refine lkTcFullRecEnv_core_intro
      (fn := lean__tc_ensure_sort) (by dsimp only [lkTcCoreRecFns]; mlistB) ?_
    dsimp only [lkTcCoreStepEnv, leanTcEnsureSortSpec]
    exact cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le cfg.base.M)) hmemC hCore
  have hTop : lkTcFullRecEnv (sfAssemblyExtEnv Ψ Γalg) (kBudget cfg.base.M k 5 0)
      "lk_tc_ensure_sort" t3 t1 (cfg.base.tc, e, s, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X := by
    have hpos := kBudget_pos cfg.base.M k 5 0
    rw [show kBudget cfg.base.M k 5 0 = (kBudget cfg.base.M k 5 0 - 1) + 1 by omega]
    refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort) hmem ?_
    dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec]
    exact cWrapExpE_mono_b (X1 := fun _ _ _ _ => False) (X2 := X)
      (fullWrapExpEH hcic (kBudget_sub1_rank (by omega) (Nat.zero_le cfg.base.M))
        lean__tc_ensure_sort hmemL _ rfl hm hfp (fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩) hWrap)
      (fun _ _ h => h)
  exact sfAssemblyFullEnv_of_fullRec Ψ Γalg (lkTcFullRecMod_mem_core hmem) hTop

/-- **Null-`lparams` `lk_tc_check` Soundness (`sfCb_lk_tc_check_from_lp0_sound`)**:
Directly executes REAL compiled `lk_tc_check` inside `sfAssemblyFullEnv Ψ Γalg` starting from
`SfAssemblyInvLp0` (`*(tc + 40#64) = 0#64`, exact post-`lk_tc_init` state!):
`lean__tc_check`'s `ScopedLparams` immediately writes `*(tc + 40#64) := lp` (`LiveLpsIn H lp lps`),
entering literal `SfAssemblyInvH`, runs `(lkTcFullCicH_ind ...).cut.inferTypeCore_plain`, and
restores `*(tc + 40#64) := 0#64` cleanly on BOTH success (`ok = true`, `lk_dec(rt, 1#64)`) and
failure (`ok = false`, `mTcEnsureErr` with `0#64` error payloads)! -/
theorem sfCb_lk_tc_check_from_lp0_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    (B : SfAssemblyWaveEBundle cfg Ψ Γalg)
    {H S Fr k Δ lps e lp eE m X} (hv : okV lps)
    (hm : SfAssemblyInvLp0 cfg Ψ H Fr Δ lps k m)
    (hfp : LiveFootprint H S) (hSe : S e) (hd : LiveExprIn H e eE) (hdlp : LiveLpsIn H lp lps)
    (hLvlB : LkExprLevelsBound InBound bud env lps v eE) :
    sfAssemblyFullEnv Ψ Γalg "lk_tc_check" t3 t1 (cfg.base.tc, e, lp, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvLp0 cfg Ψ H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X := by
  obtain ⟨hcic, hdeep, hdefeq⟩ := B.to_lower_triad
  have hmem : lk_tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistB
  have hmemL : lean__tc_check ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistB)
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistB)
  have hfull := lkTcFullCicH_ind B.hMeta.castMeta hcic hdeep hdefeq k
  obtain ⟨lp0, R0, hm0, hR0Inv⟩ := hm
  obtain ⟨mR0, m_lp0, hm0Eq, _, hmlp0Eq, hmlp0⟩ := swap_cell64_exists (v1 := lp0) hm0
  have hInv0 := hR0Inv m_lp0 hmlp0
  have hSwapToLp : ∀ m1, (cell64 (cfg.base.tc + 40#64) lp ⋆ Eq mR0) m1 →
      SfAssemblyInvH cfg Ψ H Fr Δ lps k m1 := fun m1 hm1 => by
    obtain ⟨prevLp, Rp, hprev, _, hupd, _⟩ :=
      hcic.inv_lparams H Fr Δ lps lps lp k m_lp0 hInv0 hdlp rfl
    have hpeq : prevLp = lp0 :=
      Option.some.inj ((loadVal_cell64 hprev).symm.trans (loadVal_cell64 hmlp0Eq))
    subst hpeq
    have hrep := sep_cell64_replace (by fperm hprev) hmlp0Eq hm1
    exact hupd m1 (by fperm hrep)
  have hPtrs0 : (∃ R1, (cell64 cfg.base.tc cfg.base.st ⋆ R1) m) ∧
      (∃ R2, (cell64 cfg.base.st cfg.base.rt ⋆ R2) m) := by
    rcases hInv0 with ⟨_, _, ⟨dyn0, cs0, _, ngPfx0, ngIdx0, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, hmem0⟩, _, _⟩
    have h0 : (cell64 (cfg.base.tc + 40#64) dyn0.lpP ⋆
        (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
         LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
           (allocMapUnion cs0.bufLive Fr.tcFr.allocs) ⋆
         lkLocalCtxMem (cfg.base.tc + 8#64) dyn0.head dyn0.numIdx cfg.base.pool ⋆
         cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
         cell (t := i32) (cfg.base.tc + 36#64) dyn0.er ⋆
         cell64 (cfg.base.tc + 48#64) dyn0.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn0.maxRecD ⋆
         cell64 (cfg.base.tc + 64#64) dyn0.fl ⋆
         lkKernelDiagMem (cfg.base.tc + 72#64) dyn0.err dyn0.pad dyn0.d1 dyn0.d2 dyn0.dn ⋆
         cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
         cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
         cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
         lkNameGenMem (cfg.base.st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem cfg.base.st ⋆
         cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
         lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
         SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem)) m_lp0 := by
      unfold lkTypeCheckerMem at hmem0; fperm hmem0
    have hpeq : dyn0.lpP = lp0 :=
      Option.some.inj ((loadVal_cell64 h0).symm.trans (loadVal_cell64 hmlp0Eq))
    subst hpeq
    have hmRep := sep_cell64_replace (by fperm h0) hmlp0Eq hm0Eq
    exact ⟨⟨_, by fperm hmRep⟩, ⟨_, by fperm hmRep⟩⟩
  have hLeanChk : lkTcFullRecEnv (sfAssemblyExtEnv Ψ Γalg) (kBudget cfg.base.M k 1 0)
      "lean__tc_check" t4 tExpE (cfg.base.rt, cfg.base.tc, e, lp, ()) m
      (fun (ok, r, _, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvLp0 cfg Ψ H' Fr Δ lps k m' ∧
        (ok = true → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r))
      (fun _ _ _ _ => False) := by
    have hpos := kBudget_pos cfg.base.M k 1 0
    rw [show kBudget cfg.base.M k 1 0 = (kBudget cfg.base.M k 1 0 - 1) + 1 by omega]
    refine lkTcFullRecEnv_core_intro
      (fn := lean__tc_check) (by dsimp only [lkTcCoreRecFns]; mlistB) ?_
    dsimp only [lkTcCoreStepEnv, leanTcCheckSpec, mUpd64, mWr64]
    refine ⟨0#64, Eq mR0, hm0Eq, fun m1 hm1s => ?_⟩
    have hInv1 := hSwapToLp m1 hm1s
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le cfg.base.M)) hmemC
      (hfull.cut.inferTypeCore_plain (Nat.le_refl k) hv hInv1 hfp hSe hd (fun hc => by cases hc)
        ⟨fun _ => hLvlB, fun hc => by cases hc⟩ fun ok r err H2 m2 hbr2 hm2 hok => ?_)
    rcases hm2 with ⟨fv2, R2, hu2, hw2, hp2⟩
    rcases hu2 with ⟨dyn2, cs2, Rpin2, ngPfx2, ngIdx2, pfxNm2, a1, a2, a3, a4, a5, a6, a7, a8, a9,
      a10, afl, a11, a12, a13, a14, a15, a16, a17, hmem2⟩
    let R2_noLp : Mem 64 → Prop :=
      LkTwoZoneExtInv cfg.base.rt H2 LkPersistMap.empty (allocMapUnion cs2.bufLive Fr.tcFr.allocs) ⋆
      cell64 cfg.base.tc cfg.base.st ⋆
      lkLocalCtxMem (cfg.base.tc + 8#64) dyn2.head dyn2.numIdx cfg.base.pool ⋆
      cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
      cell (t := i32) (cfg.base.tc + 36#64) dyn2.er ⋆
      cell64 (cfg.base.tc + 48#64) dyn2.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn2.maxRecD ⋆
      cell64 (cfg.base.tc + 64#64) dyn2.fl ⋆
      lkKernelDiagMem (cfg.base.tc + 72#64) dyn2.err dyn2.pad dyn2.d1 dyn2.d2 dyn2.dn ⋆
      cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx2 ngIdx2 ⋆ cs2.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H2 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
    refine ⟨dyn2.lpP, R2_noLp,
      by unfold lkTypeCheckerMem at hmem2; dsimp only [R2_noLp]; fperm hmem2,
      fun m3 hm3 => ⟨H2, hbr2, ⟨dyn2.lpP, R2_noLp, hm3, fun m1' hm1' =>
        ⟨fv2, R2, ⟨dyn2, cs2, Rpin2, ngPfx2, ngIdx2, pfxNm2, a1, a2, a3, a4, a5, a6, a7, a8, a9,
          a10, afl, a11, a12, a13, a14, a15, a16, a17,
          by unfold lkTypeCheckerMem; dsimp only [R2_noLp] at hm1'; fperm hm1'⟩,
         hw2, fun h hh => by
          obtain ⟨Rh, hRh⟩ := hp2 h hh
          have hEq : h = dyn2.head :=
            Option.some.inj ((loadVal_cell64 hRh).symm.trans
              (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem2; fperm hmem2)))
          rw [hEq]; dsimp only [R2_noLp] at hm1'; unfold lkLocalCtxMem at hm1'
          exact ⟨_, by fperm hm1'⟩⟩⟩, hok⟩⟩
  have hTop : lkTcFullRecEnv (sfAssemblyExtEnv Ψ Γalg) (kBudget cfg.base.M k 2 0)
      "lk_tc_check" t3 t1 (cfg.base.tc, e, lp, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvLp0 cfg Ψ H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X := by
    have hpos := kBudget_pos cfg.base.M k 2 0
    rw [show kBudget cfg.base.M k 2 0 = (kBudget cfg.base.M k 2 0 - 1) + 1 by omega]
    refine lkTcFullRecEnv_core_intro (fn := lk_tc_check) hmem ?_
    dsimp only [lkTcCoreStepEnv, lkTcCheckSpec, cWrapExpE, mTcRt]
    obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩⟩ := hPtrs0
    have hlt12 : kBudget cfg.base.M k 1 0 ≤ kBudget cfg.base.M k 2 0 - 1 :=
      kBudget_sub1_rank (by omega) (Nat.zero_le cfg.base.M)
    refine ⟨cfg.base.st, R1, h1, cfg.base.rt, R2, h2,
      cCall_fullRec_fn hlt12 hmemL hLeanChk |> fun hcc => ?_⟩
    rcases hcc with ⟨P, hcall, hk⟩
    refine ⟨P, hcall, fun ⟨ok, vR, err, ⟨⟩⟩ m1 hp => ?_⟩
    obtain ⟨H1, hbr1, hm1Lp0, hok⟩ := hk (ok, vR, err, ()) m1 hp
    dsimp only
    cases ok
    · simp only [↓reduceIte]
      obtain ⟨lp1, R1p, hm10, hR1Inv⟩ := hm1Lp0
      obtain ⟨mR1, m1_lp, hm10Eq, _, hm1lpEq, hm1lp⟩ := swap_cell64_exists (v1 := lp1) hm10
      rcases hR1Inv m1_lp hm1lp with ⟨fv1, R1b, hu1, hw1, hp1⟩
      rcases hu1 with ⟨dyn1, cs1, Rpin1, ngPfx1, ngIdx1, pfxNm1, a1, a2, a3, a4, a5, a6, a7, a8, a9,
        a10, afl, a11, a12, a13, a14, a15, a16, a17, hmem1⟩
      have hlpEq1 : dyn1.lpP = lp1 :=
        Option.some.inj ((loadVal_cell64
          (by unfold lkTypeCheckerMem at hmem1; fperm hmem1)).symm.trans
          (loadVal_cell64 hm1lpEq))
      subst hlpEq1
      let R1_noLp : Mem 64 → Prop :=
        LkTwoZoneExtInv cfg.base.rt H1 LkPersistMap.empty
          (allocMapUnion cs1.bufLive Fr.tcFr.allocs) ⋆
        cell64 cfg.base.tc cfg.base.st ⋆
        lkLocalCtxMem (cfg.base.tc + 8#64) dyn1.head dyn1.numIdx cfg.base.pool ⋆
        cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
        cell (t := i32) (cfg.base.tc + 36#64) dyn1.er ⋆
        cell64 (cfg.base.tc + 48#64) dyn1.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn1.maxRecD ⋆
        cell64 (cfg.base.tc + 64#64) dyn1.fl ⋆
        lkKernelDiagMem (cfg.base.tc + 72#64) dyn1.err dyn1.pad dyn1.d1 dyn1.d2 dyn1.dn ⋆
        cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
        cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx1 ngIdx1 ⋆ cs1.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        lkEnvLiveMemVerCov H1 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
        SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
      have hm1_0 : (cell64 (cfg.base.tc + 40#64) 0#64 ⋆ R1_noLp) m1 := by
        have h0 := sep_cell64_replace (P := R1_noLp)
          (by unfold lkTypeCheckerMem at hmem1; dsimp only [R1_noLp]; fperm hmem1) hm1lpEq hm10Eq
        fperm h0
      refine ⟨dyn1.err, _,
        by dsimp only [R1_noLp] at hm1_0; unfold lkKernelDiagMem at hm1_0; fperm hm1_0, ?_⟩
      dsimp only
      by_cases herr0 : dyn1.err = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left herr0]
        have hSetErr : (sfAssemblyExtEnv Ψ Γalg).Has "lk_tc_set_err" lkTcSetErrSpec :=
          lkTcStateFullCert_lift_ext (List.mem_append_right _
            (by dsimp only [lkTcStateClosedSpecs]; mlistB))
        have hExSet : Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [] ∈
            lkTcFullRecMod.externs := by
          dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistB
        refine cCall_fullRec_ext hExSet (hSetErr _ _ _ _ ?_)
        dsimp only [lkTcSetErrSpec]
        refine ⟨dyn1.err, dyn1.pad, dyn1.d1, dyn1.d2, dyn1.dn, _,
          by dsimp only [R1_noLp] at hm1_0; fperm hm1_0, ?_⟩
        rw [ite_eq_right (by simp [herr0.1])]
        intro m2 hm2
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        let R2_noLp : Mem 64 → Prop :=
          LkTwoZoneExtInv cfg.base.rt H1 LkPersistMap.empty
            (allocMapUnion cs1.bufLive Fr.tcFr.allocs) ⋆
          cell64 cfg.base.tc cfg.base.st ⋆
          lkLocalCtxMem (cfg.base.tc + 8#64) dyn1.head dyn1.numIdx cfg.base.pool ⋆
          cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
          cell (t := i32) (cfg.base.tc + 36#64) dyn1.er ⋆
          cell64 (cfg.base.tc + 48#64) dyn1.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn1.maxRecD ⋆
          cell64 (cfg.base.tc + 64#64) dyn1.fl ⋆
          lkKernelDiagMem (cfg.base.tc + 72#64) err dyn1.pad dyn1.d1 dyn1.d2 dyn1.dn ⋆
          cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
          cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
          cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
          cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
          lkNameGenMem (cfg.base.st + 24#64) ngPfx1 ngIdx1 ⋆ cs1.mem cfg.base.st ⋆
          cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
          lkEnvLiveMemVerCov H1 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
          SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
        refine ⟨H1, hbr1, ⟨dyn1.lpP, R2_noLp, by dsimp only [R2_noLp]; fperm hm2, fun m2' hm2' =>
          ⟨fv1, R1b, ⟨{ dyn1 with err := err }, cs1, Rpin1, ngPfx1, ngIdx1, pfxNm1, a1, a2, a3, a4,
            a5, a6, a7, a8, a9, a10, afl, a11, a12, a13, a14, a15, a16, a17,
            by unfold lkTypeCheckerMem; dsimp only [R2_noLp] at hm2'; fperm hm2'⟩,
           hw1, fun h hh => by
            obtain ⟨Rh, hRh⟩ := hp1 h hh
            have hEq : h = dyn1.head :=
              Option.some.inj ((loadVal_cell64 hRh).symm.trans
                (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem1; fperm hmem1)))
            rw [hEq]; dsimp only [R2_noLp] at hm2'; unfold lkLocalCtxMem at hm2'
            exact ⟨_, by fperm hm2'⟩⟩⟩, fun hc => hc.elim⟩
      · rw [ite_eq_right herr0]
        exact ⟨H1, hbr1, ⟨dyn1.lpP, R1p, hm10, hR1Inv⟩, fun hc => absurd rfl hc⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hDec : (sfAssemblyExtEnv Ψ Γalg).Has "lk_dec" lkDecCoreSpec :=
        lkTcStateFullCert_lift_ext (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (by dsimp only [lkEnvRuntimeSpecs]; mlistB))))))))))
      have hExDec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by
        dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistB
      refine cCall_fullRec_ext hExDec (hDec _ _ _ _ ?_)
      right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
      exact ⟨H1, hbr1, hm1Lp0, fun _ => hok rfl⟩
  exact sfAssemblyFullEnv_of_fullRec Ψ Γalg (lkTcFullRecMod_mem_core hmem) hTop

/-- Dynamic `120`-byte `LkTypeChecker` allocation via real compiled `lk_sf_alloc_tc` (null `lctx`,
same synced `env_ver`) directly over `LkTwoZoneExtInv`: allocates `tc ≠ 0#64` in `A.insert tc cap`
and initializes `lkTypeCheckerMem` with `lparams = 0#64`, `head = 1#64`, `diag = 0`! -/
theorem sfCb_alloc_tc_twoZoneExt {rt pool st envP envVer ctx hooks mrd fuel : BitVec 64}
    {le pad : BitVec 32} {safety : BitVec 32} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F) m)
    (hQ : ∀ tc m',
      ((tc = 0#64 ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
          cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F) m') ∨
       (∃ cap, tc ≠ 0#64 ∧ tc.toNat % 16 = 0 ∧ 120 ≤ cap ∧ cap = allocCap 120 ∧
         16 ≤ cap ∧ cap % 16 = 0 ∧ tc.toNat + cap < 2 ^ 64 ∧ ext tc = none ∧ H tc = none ∧
         (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert tc cap) ⋆
          lkTypeCheckerMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64
            (if mrd = 0#64 then 4096#64 else mrd)
            (if fuel = 0#64 then 100000000#64 else fuel)
            0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
          region (tc + 120#64) (cap - 120) ⋆
          lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
          cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (envP + 40#64) envVer ⋆
          cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F) m')) →
      Q (tc, ()) m') :
    sfCbAllocTcSpec (ctx, envP, 0#64, safety, ()) m Q X := by
  dsimp only [sfCbAllocTcSpec, lkSfAllocTcSpec, lkCps]
  rw [ite_eq_right hctx]
  refine ⟨st, _, by unfold lkSfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right hst]
  dsimp only [lkSfSyncCtxEnvSpec]
  refine ⟨envP, lkTcEnvVerTag envP envVer, envVer, _,
    by rw [ite_eq_right henv]; fperm hm, ?_⟩
  have hmix : lkSfMixEnvVer envP envVer = lkTcEnvVerTag envP envVer := by
    unfold lkSfMixEnvVer lkTcEnvVerTag; rfl
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hmix]
  refine ⟨rt, _, by fperm hm, ?_⟩
  refine lkTwoZoneExt_malloc_buf (sz := 120#64)
    (F := lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envP ⋆ cell64 (envP + 40#64) envVer ⋆
      cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F)
    (by fperm hm) fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, htcAl, h120, hcapEq, h16, hcapAl, hfit, hExtN, hHN, hm1⟩
  · rw [ite_eq_left rfl]; exact hQ 0#64 m1 (Or.inl ⟨rfl, by fperm hm1⟩)
  · rw [ite_eq_right htc0]
    refine ⟨hooks, mrd, fuel, _, by unfold lkSfCtxMem at hm1; fperm hm1, ?_⟩
    dsimp only [lkTcInitSpec]
    have h120n : 120 ≤ cap := by simpa using h120
    have hsum : 120 + (cap - 120) = cap := by omega
    have hle64 : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hsp := region_split_r hsum hle64 (by fperm hm1 : (region tc cap ⋆ _) m1)
    refine ⟨pool, _, by fperm hsp, fun m2 hm2 => ?_⟩
    exact hQ tc m2 (Or.inr ⟨cap, htc0, htcAl, h120n, hcapEq, h16, hcapAl, hfit, hExtN, hHN,
      by fperm hm2⟩)

/-- Dynamic `120`-byte `LkTypeChecker` teardown via real compiled `lk_sf_free_tc` directly over
`LkTwoZoneExtInv` (zero diag payload + empty `head = 1#64`): runs `lk_tc_destroy` + `c0_mheap_free`,
reclaiming `tc` and erasing `tc` from `ext`! -/
theorem sfCb_free_tc_twoZoneExt {rt pool st tc ln : BitVec 64} {ds er : BitVec 32}
    {lps rd mrd fl : BitVec 64} {err pad : BitVec 32} {hooks nms : BitVec 64}
    {cap : Nat} {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (htc : tc ≠ 0#64) (h120 : 120 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hext : ext tc = some cap)
    (hExtFr : LkExtFramed (ext.erase tc) (cell64 st rt ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkTypeCheckerMem tc st 1#64 ln pool ds er lps rd mrd fl err pad 0#64 0#64 0#64 hooks nms ⋆
      region (tc + 120#64) (cap - 120) ⋆ cell64 st rt ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.erase tc) ⋆ cell64 st rt ⋆ F) m' →
      Q () m') :
    sfCbFreeTcSpec (tc, ()) m Q X := by
  dsimp only [sfCbFreeTcSpec, lkSfFreeTcSpec, lkCps]
  rw [ite_eq_right htc]
  refine ⟨st, rt, _, by unfold lkTypeCheckerMem at hm; fperm hm, ?_⟩
  dsimp only [lkTcDestroySpec, lkTcClearErrSpec]
  refine ⟨st, rt, err, pad, 0#64, 0#64, 0#64, _, by unfold lkTypeCheckerMem at hm; fperm hm,
    fun m1 hm1 => ?_⟩
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  refine ⟨st, rt, _, by fperm hm1, ?_⟩
  dsimp only [lkLctxDestroySpec]
  refine ⟨1#64, ln, pool, _, by fperm hm1, fun m2 hm2 => ?_⟩
  right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
  refine ⟨lps, hooks, _, by fperm hm2, fun m3 hm3 => ?_⟩
  have htc3 : (lkTypeCheckerMem tc st 1#64 0#64 pool ds er 0#64 rd mrd fl 0#32 pad
      0#64 0#64 0#64 0#64 nms ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region (tc + 120#64) (cap - 120) ⋆
       cell64 st rt ⋆ F)) m3 := by unfold lkTypeCheckerMem; fperm hm3
  have hreg120 := sep_mono (fun _ => lkTypeCheckerMem_to_region120_b) htc3
  have hregCap : (region tc cap ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆ F)) m3 := by
    have h0 : ((region tc 120 ⋆ region (tc + 120#64) (cap - 120)) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆ F)) m3 := by fperm hreg120
    rw [region_merge_eq (by omega : 120 + (cap - 120) = cap) hfit] at h0; exact h0
  exact lkTwoZoneExt_free_buf htc (by omega) hext hExtFr (by fperm hregCap) fun m4 hm4 =>
    hQ m4 (by fperm hm4)

/-- General `lk_sf_free_tc` teardown when `diag = (d1, d2, dn)` holds null or tagged-scalar
handles. -/
theorem sfCb_free_tc_twoZoneExt_diag {rt pool st tc ln : BitVec 64} {ds er : BitVec 32}
    {lps rd mrd fl : BitVec 64} {err pad : BitVec 32} {d1 d2 dn hooks nms : BitVec 64}
    {cap : Nat} {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (htc : tc ≠ 0#64) (h120 : 120 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hext : ext tc = some cap)
    (hExtFr : LkExtFramed (ext.erase tc) (cell64 st rt ⋆ F))
    (hd1 : d1 = 0#64 ∨ isTaggedScalar d1 = true)
    (hd2 : d2 = 0#64 ∨ isTaggedScalar d2 = true)
    (hdn : dn = 0#64 ∨ isTaggedScalar dn = true)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkTypeCheckerMem tc st 1#64 ln pool ds er lps rd mrd fl err pad d1 d2 dn hooks nms ⋆
      region (tc + 120#64) (cap - 120) ⋆ cell64 st rt ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.erase tc) ⋆ cell64 st rt ⋆ F) m' →
      Q () m') :
    sfCbFreeTcSpec (tc, ()) m Q X := by
  dsimp only [sfCbFreeTcSpec, lkSfFreeTcSpec, lkCps]
  rw [ite_eq_right htc]
  refine ⟨st, rt, _, by unfold lkTypeCheckerMem at hm; fperm hm, ?_⟩
  dsimp only [lkTcDestroySpec, lkTcClearErrSpec]
  refine ⟨st, rt, err, pad, d1, d2, dn, _, by unfold lkTypeCheckerMem at hm; fperm hm,
    fun m1 hm1 => ?_⟩
  have hAfter :
      ∃ (st' rt' : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 tc st' ⋆ cell64 st' rt' ⋆ R1) m1 ∧
        lkLctxDestroySpec (rt', tc + 8#64, ()) m1
          (fun () m2 =>
            ∃ (lp hk : BitVec 64) (R2 : Mem 64 → Prop),
              (cell64 (tc + 40#64) lp ⋆ cell64 (tc + 104#64) hk ⋆ R2) m2 ∧
              ∀ m3, (cell64 (tc + 40#64) 0#64 ⋆ cell64 (tc + 104#64) 0#64 ⋆ R2) m3 →
                c0MheapFreeSpec (rt, tc, ()) m3 Q (fun _ _ _ _ => False))
          (fun _ _ _ _ => False) := by
    refine ⟨st, rt, _, by fperm hm1, ?_⟩
    dsimp only [lkLctxDestroySpec]
    refine ⟨1#64, ln, pool, _, by fperm hm1, fun m2 hm2 => ?_⟩
    right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
    refine ⟨lps, hooks, _, by fperm hm2, fun m3 hm3 => ?_⟩
    have htc3 : (lkTypeCheckerMem tc st 1#64 0#64 pool ds er 0#64 rd mrd fl 0#32 pad
        0#64 0#64 0#64 0#64 nms ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region (tc + 120#64) (cap - 120) ⋆
         cell64 st rt ⋆ F)) m3 := by unfold lkTypeCheckerMem; fperm hm3
    have hreg120 := sep_mono (fun _ => lkTypeCheckerMem_to_region120_b) htc3
    have hregCap : (region tc cap ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆ F)) m3 := by
      have h0 : ((region tc 120 ⋆ region (tc + 120#64) (cap - 120)) ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆ F)) m3 := by fperm hreg120
      rw [region_merge_eq (by omega : 120 + (cap - 120) = cap) hfit] at h0; exact h0
    exact lkTwoZoneExt_free_buf htc (by omega) hext hExtFr (by fperm hregCap) fun m4 hm4 =>
      hQ m4 (by fperm hm4)
  have hDecTriv : ∀ {x : BitVec 64} {P : Post [i32]},
      (x = 0#64 ∨ isTaggedScalar x = true) → P (0#32, ()) m1 →
      lkDecCoreSpec (rt, x, ()) m1 P (fun _ _ _ _ => False) := fun hx hp => by
    right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left hx]; exact hp
  by_cases h1 : d1 ≠ 0#64
  · rw [ite_eq_left h1]; refine hDecTriv hd1 ?_
    by_cases h2 : d2 ≠ 0#64
    · rw [ite_eq_left h2]; refine hDecTriv hd2 ?_
      by_cases h3 : dn ≠ 0#64
      · rw [ite_eq_left h3]; exact hDecTriv hdn hAfter
      · rw [ite_eq_right h3]; exact hAfter
    · rw [ite_eq_right h2]
      by_cases h3 : dn ≠ 0#64
      · rw [ite_eq_left h3]; exact hDecTriv hdn hAfter
      · rw [ite_eq_right h3]; exact hAfter
  · rw [ite_eq_right h1]
    by_cases h2 : d2 ≠ 0#64
    · rw [ite_eq_left h2]; refine hDecTriv hd2 ?_
      by_cases h3 : dn ≠ 0#64
      · rw [ite_eq_left h3]; exact hDecTriv hdn hAfter
      · rw [ite_eq_right h3]; exact hAfter
    · rw [ite_eq_right h2]
      by_cases h3 : dn ≠ 0#64
      · rw [ite_eq_left h3]; exact hDecTriv hdn hAfter
      · rw [ite_eq_right h3]; exact hAfter

/-! ## 4. `OwnedDropChain` ↔ `LkRcInv` Bridge Lemmas -/

theorem ownedDropChain_cons_scalar {Prot : BitVec 64 → Prop} {H : LkHeapMap} {x : BitVec 64}
    {os : List (BitVec 64)} (hsc : isTaggedScalar x = true) (hrest : OwnedDropChain Prot H os) :
    OwnedDropChain Prot H (x :: os) :=
  .scalar (Or.inr hsc) hrest

theorem ownedDropChain_cons_nonLast {Prot : BitVec 64 → Prop} {H : LkHeapMap} {x : BitVec 64}
    {obj : LkHeapObj} {os : List (BitVec 64)} (hx : H x = some obj)
    (hnl : lkRcIsLastRef obj.hdr.rc = false)
    (hrest : OwnedDropChain Prot (H.insert x { obj with hdr := lkDecRc1 obj.hdr }) os) :
    OwnedDropChain Prot H (x :: os) :=
  .nonLast hx hnl hrest

/-- Singleton scalar-child leaf drop step into `OwnedDropChain`: an unprotected `rc = 1` object
whose children are all tagged scalars (e.g., freshly allocated `LkExpr.sort .zero`!) frees cleanly
via `OwnedDropChain.freeTemp`! -/
theorem ownedDropChain_cons_leaf {Prot : BitVec 64 → Prop} {H : LkHeapMap} {x : BitVec 64}
    {obj : LkHeapObj} {os : List (BitVec 64)} (hx : H x = some obj)
    (hlast : lkRcIsLastRef obj.hdr.rc = true) (hnot : ¬ Prot x)
    (hsc : ∀ c ∈ obj.pay.children, isTaggedScalar c = true)
    (hrest : ∀ H', TempDagPost H H' (fun p => p = x) (fun _ => False) →
      OwnedDropChain Prot H' os) :
    OwnedDropChain Prot H (x :: os) :=
  .freeTemp (D := fun p => p = x) (B := fun _ => False) (parent := fun _ => 0#64)
    hx hlast rfl (fun p hp => by subst hp; exact ⟨obj, hx⟩) (fun p hp => by subst hp; exact hnot)
    { disj := fun _ _ hB => hB
      closed := fun p o hp ho c hc _ hns => by
        subst hp; rw [hx] at ho; cases ho; rw [hsc c hc] at hns; cases hns
      b_not_last := fun _ hB => hB.elim
      b_unique_parent := fun _ _ _ hB _ _ _ => hB.elim
      b_count_le_one := fun _ _ hB _ => hB.elim }
    hrest

theorem ownedDropChain_singleton_leaf {Prot : BitVec 64 → Prop} {H : LkHeapMap} {x : BitVec 64}
    {obj : LkHeapObj} (hx : H x = some obj) (hlast : lkRcIsLastRef obj.hdr.rc = true)
    (hnot : ¬ Prot x) (hsc : ∀ c ∈ obj.pay.children, isTaggedScalar c = true) :
    OwnedDropChain Prot H [x] :=
  ownedDropChain_cons_leaf hx hlast hnot hsc (fun _ _ => .nil)

/-- **Master `LkRcInv` → `OwnedDropChain` Bridge (`ownedDropChain_of_lkRcInv_bg`)**:
Any handle list `os` accounted for in `LkRcInv H (fun p => R_bg p + os.count p)` where every
handle in `os` is either null, a tagged scalar, or backed by a positive background root
(`0 < R_bg x`) or stuck/shared refcount (`lkRcIsLastRef obj.hdr.rc = false`), unconditionally
satisfies `SF-3a`'s `OwnedDropChain Prot H os`! -/
theorem ownedDropChain_of_lkRcInv_bg {Prot : BitVec 64 → Prop} {R_bg : BitVec 64 → Nat} :
    ∀ {H : LkHeapMap} {os : List (BitVec 64)},
      LkHeapWf H →
      LkRcInv H (fun p => R_bg p + os.count p) →
      (∀ x ∈ os, x = 0#64 ∨ isTaggedScalar x = true ∨
        ∃ obj, H x = some obj ∧ 0 < R_bg x) →
      OwnedDropChain Prot H os
  | _, [], _, _, _ => .nil
  | H, x :: rest, hwf, hrc, hall => by
    have hx := hall x List.mem_cons_self
    rcases hx with rfl | hsc | ⟨obj, hHx, hbg⟩
    · refine .scalar (Or.inl rfl) (ownedDropChain_of_lkRcInv_bg hwf ?_
        (fun y hy => hall y (List.mem_cons_of_mem _ hy)))
      obtain ⟨addrs, hnd, hdom, hacc⟩ := hrc
      refine ⟨addrs, hnd, hdom, fun p o hp => ?_⟩
      have hpx : p ≠ 0#64 := (hwf p o hp).1
      have hcnt : (0#64 :: rest).count p = rest.count p := by
        simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpx)]
      have ha := hacc p o hp; dsimp only at ha ⊢; rw [hcnt] at ha; exact ha
    · refine .scalar (Or.inr hsc) (ownedDropChain_of_lkRcInv_bg hwf ?_
        (fun y hy => hall y (List.mem_cons_of_mem x hy)))
      obtain ⟨addrs, hnd, hdom, hacc⟩ := hrc
      refine ⟨addrs, hnd, hdom, fun p o hp => ?_⟩
      have hpx : p ≠ x := fun h => by subst h; rw [(hwf p o hp).2] at hsc; cases hsc
      have hcnt : (x :: rest).count p = rest.count p := by
        simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpx)]
      have ha := hacc p o hp; dsimp only at ha ⊢; rw [hcnt] at ha; exact ha
    · have hnl : lkRcIsLastRef obj.hdr.rc = false := by
        obtain ⟨addrs, _, _, hacc⟩ := hrc
        rcases hacc x obj hHx with hst | ⟨hge, _, hlt⟩
        · rw [hst]; decide
        · have hcnt : (x :: rest).count x = rest.count x + 1 := by simp
          dsimp only at hge; rw [hcnt] at hge
          have hge2 : 2 ≤ obj.hdr.rc.toNat := by omega
          have hne1 : obj.hdr.rc ≠ 1#32 := fun h1 => by rw [h1] at hge2; simp at hge2
          have hneMt : obj.hdr.rc ≠ lkRcLastMt := fun hm => by
            rw [hm] at hlt; exact absurd hlt (by decide)
          simp [lkRcIsLastRef, hne1, hneMt]
      let H' := H.insert x { obj with hdr := lkDecRc1 obj.hdr }
      have hwf' : LkHeapWf H' := fun q oq hq => by
        by_cases hqx : q = x
        · subst q; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; exact hwf x obj hHx
        · simp only [H', LkHeapMap.insert, hqx, ↓reduceIte] at hq; exact hwf q oq hq
      refine .nonLast hHx hnl (ownedDropChain_of_lkRcInv_bg hwf'
        (lkRcInv_dec_nonLast_b hHx hrc hnl) fun y hy => ?_)
      rcases hall y (List.mem_cons_of_mem x hy) with rfl | hys | ⟨oy, hHy, hybg⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hys)
      · by_cases hyx : y = x
        · subst hyx; rw [hHx] at hHy; cases hHy
          exact Or.inr (Or.inr ⟨{ obj with hdr := lkDecRc1 obj.hdr },
            by simp [LkHeapMap.insert], hybg⟩)
        · exact Or.inr (Or.inr ⟨oy, by simp [LkHeapMap.insert, hyx, hHy], hybg⟩)

/-! ## 5. Low-Level Zone/Framing/Drop/Error-Teardown Helpers (`0` Mocks) -/

theorem sfCb_extFramed_buf3 {pMapBuf pIoBuf pPsetBuf wM wI wP : BitVec 64} {F : Mem 64 → Prop} :
    LkExtFramed (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128)
      (cell64 pMapBuf wM ⋆ cell64 pIoBuf wI ⋆ cell64 pPsetBuf wP ⋆ F) := by
  intro q c hq mF hmF
  have hMemC : ∀ a v (R : Mem 64 → Prop), (cell64 a v ⋆ R) mF → a ∈ mF := fun a v R h => by
    obtain ⟨m1, m2, rfl, _, h1, _⟩ := sep_iff.mp h
    rw [← h1, union_eq, mem_union_iff]
    exact Or.inl ((mem_At_iff _ _ _).mpr ⟨0, by rw [Int.toBytes_length]; omega, by simp⟩)
  by_cases h1 : q = pPsetBuf
  · subst q; exact hMemC pPsetBuf wP _ (by fperm hmF)
  · by_cases h2 : q = pIoBuf
    · subst q; exact hMemC pIoBuf wI _ (by fperm hmF)
    · by_cases h3 : q = pMapBuf
      · subst q; exact hMemC pMapBuf wM _ (by fperm hmF)
      · simp [AllocMap.insert, AllocMap.empty, h1, h2, h3] at hq

theorem sfCb_extFramed_of_bufFoot3 {pMapBuf pIoBuf pPsetBuf : BitVec 64}
    {esM esI : List LkExprMapEntryVal} {esP : List LkExprPairEntryVal} {F : Mem 64 → Prop}
    (hM0 : pMapBuf ≠ 0#64) (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    (hlM : esM.length = 4) (hlI : esI.length = 4) (hlP : esP.length = 4) :
    LkExtFramed (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128)
      (lkExprMapBufFoot pMapBuf 4#64 esM 96 ⋆ lkExprMapBufFoot pIoBuf 4#64 esI 96 ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 esP 128 ⋆ F) := by
  intro q c hq mF hmF
  cases esM with
  | nil => cases hlM
  | cons eM _ =>
    cases esI with
    | nil => cases hlI
    | cons eI _ =>
      cases esP with
      | nil => cases hlP
      | cons eP _ =>
        apply sfCb_extFramed_buf3 (wM := eM.key) (wI := eI.key) (wP := eP.a) (F := _) q c hq mF
        unfold lkExprMapBufFoot lkExprPsetBufFoot at hmF
        rw [ite_eq_right hM0, ite_eq_right hI0, ite_eq_right hQ0] at hmF
        unfold lkExprMapEntriesMem lkExprPsetEntriesMem LkExprMapEntryVal.atPtr
          LkExprPairEntryVal.atPtr at hmF
        fperm hmF

theorem sfCb_lkDecRc1_toNat {h : LeanObjHdr} (hge : 2 ≤ h.rc.toNat) (hlt : h.rc.toNat < 100) :
    (lkDecRc1 h).rc.toNat = h.rc.toNat - 1 := by
  have hdec : (lkDecRc1 h).rc = h.rc - 1#32 := by
    unfold lkDecRc1; rw [ite_eq_left ⟨by omega, by omega⟩]
  rw [hdec, BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; change 1 ≤ h.rc.toNat; omega)]
  rfl

theorem sfCb_inc_dec_rc_id {h : LeanObjHdr} (hpos : 0 < h.rc.toNat)
    (hlt : h.rc.toNat < 100) :
    lkRcIsLastRef (lkIncRcN h 1).rc = false ∧ lkDecRc1 (lkIncRcN h 1) = h := by
  have h1 : (lkIncRcN h 1) = { h with rc := BitVec.ofNat 32 (h.rc.toNat + 1) } := by
    unfold lkIncRcN
    have h0 : ¬ (1 = 0 ∨ h.rc = 0#32) := by
      rintro (h' | h')
      · omega
      · rw [h'] at hpos; simp at hpos
    rw [ite_eq_right h0, ite_eq_left (by omega), ite_eq_left (by omega)]
  have hrcN : (lkIncRcN h 1).rc.toNat = h.rc.toNat + 1 := by
    rw [h1]; dsimp only; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_⟩
  · unfold lkRcIsLastRef
    rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
    exact ⟨fun e => by have := congrArg BitVec.toNat e; change _ = 1 at this; omega,
           fun e => by have := congrArg BitVec.toNat e; change _ = 0xFFFFFFFF at this; omega⟩
  · unfold lkDecRc1; rw [ite_eq_left ⟨by omega, by omega⟩, h1]
    cases h with | mk rc cs oth tg =>
    dsimp only at hpos hlt
    congr 1; apply BitVec.eq_of_toNat_eq
    have h2 : (BitVec.ofNat 32 (rc.toNat + 1)).toNat = rc.toNat + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; rw [h2]; change 1 ≤ _; omega), h2]
    change rc.toNat + 1 - 1 = rc.toNat; omega

theorem sfCb_ownedDropChain_rc_mono {S1 S2 : BitVec 64 → Prop}
    {os : List (BitVec 64)} {H1 H2 : LkHeapMap}
    (hS1All : ∀ q o, H1 q = some o → S1 q)
    (hPos1 : ∀ q o, H1 q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100)
    (hRc : ∀ q o1, H1 q = some o1 →
      ∃ o2, H2 q = some o2 ∧ o1.hdr.rc.toNat ≤ o2.hdr.rc.toNat ∧ o2.hdr.rc.toNat < 100)
    (h : OwnedDropChain S1 H1 os) : OwnedDropChain S2 H2 os := by
  induction h generalizing H2 with
  | nil => exact .nil
  | scalar hsc _ ih => exact .scalar hsc (ih hS1All hPos1 hRc)
  | @nonLast Ha o obj rest ho hnl _ ih =>
    obtain ⟨hpos, hlt1⟩ := hPos1 o obj ho
    obtain ⟨o2, ho2, hle, hlt2⟩ := hRc o obj ho
    have hnot1 : obj.hdr.rc.toNat ≠ 1 := fun h1 => by
      have : obj.hdr.rc = 1#32 := BitVec.eq_of_toNat_eq h1
      simp [lkRcIsLastRef, this] at hnl
    have hge1 : 2 ≤ obj.hdr.rc.toNat := by omega
    have hge2 : 2 ≤ o2.hdr.rc.toNat := by omega
    have hd1 := sfCb_lkDecRc1_toNat hge1 hlt1
    have hd2 := sfCb_lkDecRc1_toNat hge2 hlt2
    exact .nonLast ho2 (by
        unfold lkRcIsLastRef
        rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
        exact ⟨fun h => by
            have := congrArg BitVec.toNat h; change o2.hdr.rc.toNat = 1 at this; omega,
               fun h => by
                 have := congrArg BitVec.toNat h
                 change o2.hdr.rc.toNat = 0xFFFFFFFF at this; omega⟩)
      (ih (fun q o' hq => by
          by_cases hqo : q = o
          · subst q; exact hS1All o obj ho
          · simp [LkHeapMap.insert, hqo] at hq; exact hS1All q o' hq)
        (fun q o' hq => by
          by_cases hqo : q = o
          · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
            subst hq; dsimp only; omega
          · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hq; exact hPos1 q o' hq)
        (fun q o1' hq => by
          by_cases hqo : q = o
          · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
            subst hq; exact ⟨{ o2 with hdr := lkDecRc1 o2.hdr }, by simp [LkHeapMap.insert],
              by dsimp only; omega, by dsimp only; omega⟩
          · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hq
            obtain ⟨o2', ho2', hle', hlt'⟩ := hRc q o1' hq
            exact ⟨o2', by simp [LkHeapMap.insert, hqo, ho2'], hle', hlt'⟩))
  | freeTemp ho _ hDo _ hDisj _ _ _ =>
    exact False.elim (hDisj _ hDo (hS1All _ _ ho))

theorem sfCb_erase_ins_eq (ext : AllocMap) {tc : BitVec 64} {cap : Nat}
    (hnone : ext tc = none) : (ext.insert tc cap).erase tc = ext := by
  funext q; by_cases hq : q = tc
  · subst hq; simp [AllocMap.erase, hnone]
  · simp [AllocMap.erase, AllocMap.insert, hq]

theorem sfCb_has_dec_one (Ψ : CodeSpecEnv) (Γalg : Env) {rt : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} (hQ : Q (0#32, ()) m) :
    sfAssemblyExtEnv Ψ Γalg "lk_dec" [i64, i64] [i32] (rt, 1#64, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfAssemblyCore_lift_ext (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt
  left; right; dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_left (Or.inr (by decide))]; exact hQ

theorem sfCb_has_inc_one (Ψ : CodeSpecEnv) (Γalg : Env) {m : Mem 64}
    {Q : Post []} (hQ : Q () m) :
    sfAssemblyExtEnv Ψ Γalg "lk_inc" [i64] [] (1#64, ()) m Q (fun _ _ _ _ => False) := by
  apply sfAssemblyCore_lift_ext (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.inc_has
  dsimp only [lkIncSpec]; rw [ite_eq_left (Or.inr (by decide))]; exact hQ

theorem sfCb_inc_heapObjs_step {p : BitVec 64} {H : LkHeapMap} {addrs : List (BitVec 64)}
    {o : LkHeapObj} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ x, H q = some x) ↔ q ∈ addrs)
    (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false) (ho : H p = some o)
    (hm : (lkHeapObjsMem H addrs ⋆ R) m)
    (hQ : ∀ m', (lkHeapObjsMem (H.incAtN p 1) addrs ⋆ R) m' → Q () m') :
    lkIncSpec (p, ()) m Q (fun _ _ _ _ => False) := by
  have hSplit : ∀ (xs : List (BitVec 64)) (mO : Mem 64), xs.Nodup → p ∈ xs →
      lkHeapObjsMem H xs mO →
      ∃ R1, (o.atPtr p ⋆ R1) mO ∧
        ∀ (o' : LkHeapObj) mO', (o'.atPtr p ⋆ R1) mO' → lkHeapObjsMem (H.insert p o') xs mO' := by
    intro xs; induction xs with
    | nil => intro _ _ h; cases h
    | cons a rest ih =>
      intro mO hndX hmA hO; dsimp only [lkHeapObjsMem] at hO
      rcases List.nodup_cons.mp hndX with ⟨hnot, hndR⟩
      rcases List.mem_cons.mp hmA with rfl | hrest
      · rw [ho] at hO
        refine ⟨lkHeapObjsMem H rest, hO, fun o' mO' hm' => ?_⟩
        dsimp only [lkHeapObjsMem]; simp only [LkHeapMap.insert, ↓reduceIte]
        have hRestEq : ∀ (rs : List (BitVec 64)), p ∉ rs →
            lkHeapObjsMem (H.insert p o') rs = lkHeapObjsMem H rs := by
          intro rs; induction rs with
          | nil => intro _; rfl
          | cons b bs ihb =>
            intro hnr
            have hne : b ≠ p := fun h => hnr (h ▸ List.mem_cons_self)
            dsimp only [lkHeapObjsMem]; simp only [LkHeapMap.insert, hne, ↓reduceIte]
            rw [ihb (fun h => hnr (List.mem_cons_of_mem _ h))]
        rw [hRestEq rest hnot]; exact hm'
      · have hap : a ≠ p := fun h => hnot (h ▸ hrest)
        obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hO
        obtain ⟨R1, hR1, hRec⟩ := ih m2 hndR hrest h2
        have h0 : (Eq m1 ⋆ (o.atPtr p ⋆ R1)) mO := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR1⟩
        refine ⟨Eq m1 ⋆ R1, by fperm h0, fun o' mO' hm' => ?_⟩
        dsimp only [lkHeapObjsMem]; simp only [LkHeapMap.insert, hap, ↓reduceIte]
        have h0' : (Eq m1 ⋆ (o'.atPtr p ⋆ R1)) mO' := by fperm hm'
        obtain ⟨_, m2', hu', hd', rfl, h2'⟩ := sep_iff.mp h0'
        exact sep_iff.mpr ⟨m1, m2', hu', hd', h1, hRec o' m2' h2'⟩
  dsimp only [lkIncSpec]
  have hnotSc : ¬ (p = 0#64 ∨ isTaggedScalar p = true) := fun h =>
    h.elim hp0 (fun h1 => by rw [hpns] at h1; cases h1)
  rw [ite_eq_right hnotSc]
  obtain ⟨mO, mR, hu, hd, hO, hR⟩ := sep_iff.mp hm
  obtain ⟨Ro, hRo, hRec⟩ := hSplit addrs mO hnd ((hdom p).mp ⟨o, ho⟩) hO
  have hm1 : (o.atPtr p ⋆ (Ro ⋆ R)) m := by
    have h0 : ((o.atPtr p ⋆ Ro) ⋆ R) m := sep_iff.mpr ⟨mO, mR, hu, hd, hRo, hR⟩; fperm h0
  unfold LkHeapObj.atPtr at hm1
  refine ⟨o.hdr, _, by fperm hm1, fun m' hm' => ?_⟩
  have hIncEq : H.incAtN p 1 = H.insert p { o with hdr := lkIncRcN o.hdr 1 } := by
    unfold LkHeapMap.incAtN; rw [ho]
  have h0' : ((({ o with hdr := lkIncRcN o.hdr 1 } : LkHeapObj).atPtr p ⋆ Ro) ⋆ R) m' := by
    unfold LkHeapObj.atPtr; fperm hm'
  exact hQ m' (by
    rw [hIncEq]
    exact sep_mono (fun mO' hmO' => hRec { o with hdr := lkIncRcN o.hdr 1 } mO' hmO') h0')

theorem sfCb_twoZoneExt_extract_obj {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {o : LkHeapObj} {F : Mem 64 → Prop} {m : Mem 64}
    (ho : H p = some o) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ R, (o.atPtr p ⋆ R) m := by
  rcases sep_pure_l.mp hm with ⟨_, h1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm h1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  have hmem : p ∈ w.addrs := (w.domH p).mp ⟨o, ho⟩
  have hEx : ∀ (xs : List (BitVec 64)) (mO : Mem 64), p ∈ xs → lkHeapObjsMem H xs mO →
      ∃ R1, (o.atPtr p ⋆ R1) mO := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons a rest ih =>
      intro mO hmA hO; dsimp only [lkHeapObjsMem] at hO
      rcases List.mem_cons.mp hmA with rfl | hrest
      · rw [ho] at hO; exact ⟨_, hO⟩
      · obtain ⟨m1, m2, hu, hd, _, h2⟩ := sep_iff.mp hO
        obtain ⟨R1, hR1⟩ := ih m2 hrest h2
        have h0 : (Eq m1 ⋆ (o.atPtr p ⋆ R1)) mO := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR1⟩
        exact ⟨Eq m1 ⋆ R1, by fperm h0⟩
  obtain ⟨mO, mF, hu, hd, hO, _⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW :
    (lkHeapObjsMem H w.addrs ⋆ _) m)
  obtain ⟨R1, hR1⟩ := hEx w.addrs mO hmem hO
  have h0 : ((o.atPtr p ⋆ R1) ⋆ Eq mF) m := sep_iff.mpr ⟨mO, mF, hu, hd, hR1, rfl⟩
  exact ⟨R1 ⋆ Eq mF, by fperm h0⟩

theorem sfCb_twoZoneExt_alloc_ctor1_u64 {rt p : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {tag : Nat} {u d : BitVec 64} {cap : Nat}
    {regs regs' : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {R : Mem 64 → Prop}
    (hTagLe : tag ≤ lkMaxCtorTag) (h24 : 24 ≤ cap) (hCapLt : cap ≤ 2 ^ 64)
    (hIns : ∀ p cap regs' m' (hdr : LeanObjHdr) (pay : LkObjPayload),
      SameRegionsGeom regs regs' → p ≠ 0#64 → p.toNat % 16 = 0 → isTaggedScalar p = false →
      hdr.rc ≠ 0#32 → live p = none → pay.Wf hdr cap → pay.mpzBuf? = none →
      (MultiHeapInv rt regs' (live.insert p cap) ⋆
       lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
       LeanObjHdr.bytesRep.atPtr p hdr ⋆ pay.atPtr p cap ⋆ R) m' →
      H p = none ∧ (LkTwoZoneExtInv rt (H.insert p ⟨hdr, cap, pay⟩) LkPersistMap.empty ext ⋆ F) m')
    (hgeom : SameRegionsGeom regs regs') (hp0 : p ≠ 0#64) (hpal : p.toNat % 16 = 0)
    (hpns : isTaggedScalar p = false) (hliveN : live p = none)
    (hm' : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 1 8) ⋆
      cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24) ⋆ R) m) :
    let eo : LkHeapObj := ⟨lkMkCtorHdr tag 1 8, cap, .ctor [u] (scalarToBytes i64 d)⟩
    H p = none ∧ LkObjCsSzWf eo ∧
    (LkTwoZoneExtInv rt (H.insert p eo) LkPersistMap.empty ext ⋆ F) m := by
  let eo : LkHeapObj := ⟨lkMkCtorHdr tag 1 8, cap, .ctor [u] (scalarToBytes i64 d)⟩
  have hsc8 : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 d
  have hpayWf : eo.pay.Wf eo.hdr cap := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [eo, lkMkCtorHdr, BitVec.toNat_ofNat]
      have : lkMaxCtorTag < 2 ^ 8 := by decide
      rw [Nat.mod_eq_of_lt (by omega)]; exact hTagLe
    · simp only [eo, lkMkCtorHdr, List.length_cons, List.length_nil, BitVec.toNat_ofNat]
    · change 1 ≤ lkMaxCtorNumObjs; decide
    · simp only [List.length_cons, List.length_nil, hsc8]; omega
    · exact hCapLt
  have hcsWf : LkObjCsSzWf eo := fun os sc hpy => by
    injection hpy with h1 h2; subst h1; subst h2
    refine ⟨?_, ?_⟩
    · simp only [eo, lkMkCtorHdr, List.length_cons, List.length_nil, hsc8, BitVec.toNat_ofNat]
      decide
    · simp only [eo, lkMkCtorHdr, BitVec.toNat_ofNat]; exact h24
  have hpayAt : ∀ mP,
      (cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) mP →
      eo.pay.atPtr p cap mP := fun mP hP => by
    unfold LkObjPayload.atPtr; dsimp only [eo]
    simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hsc8,
      show 8 + 1 * 8 = 16 from rfl, show 8 + 1 * 8 + 8 = 24 from rfl]
    change (cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) mP at hP
    exact hP
  have hrcNe : eo.hdr.rc ≠ 0#32 := by simp [eo, lkMkCtorHdr]
  have hmPay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R) m := by
    have h1 : ((cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) ⋆
        (MultiHeapInv rt regs' (live.insert p cap) ⋆
         lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
         LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ R)) m := by dsimp only [eo]; fperm hm'
    have h2 := sep_mono hpayAt h1
    fperm h2
  obtain ⟨hNone, hExt⟩ := hIns p cap regs' m eo.hdr eo.pay hgeom hp0 hpal hpns hrcNe hliveN
    hpayWf rfl hmPay
  exact ⟨hNone, hcsWf, hExt⟩

theorem sfCb_drop_leaf1_oom {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {o : LkHeapObj} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hFr : LkExtFramed ext F) (ho : H p = some o) (hrc : lkRcIsLastRef o.hdr.rc = true)
    (hch : o.pay.children = [1#64])
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt (H.erase p) LkPersistMap.empty ext ⋆ F) m' → Q (1#32, ()) m') :
    lkDecExtCoreSpec (rt, p, ()) m Q (fun _ _ _ _ => False) := by
  right; refine ⟨H, LkPersistMap.empty, ext, F, hFr, hm,
    Or.inr (Or.inr ⟨o, 0, fun H' => H' = H.erase p,
      ho, hrc, ?_, fun H' m' hEq hm' => hQ m' (hEq ▸ hm')⟩)⟩
  unfold LkWorklistDropOomSafe LkDecChildrenOomPost LkDecChildOomPost
  rw [hch]; simp only [LkDecChildrenOomPost, show (1#64 : BitVec 64) = 0#64 ∨
    isTaggedScalar 1#64 = true from Or.inr (by decide), ↓reduceIte]
  exact ⟨trivial, trivial, trivial⟩

theorem sfCb_drop_sort1_oom {rt tOk su : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {oT oS : LkHeapObj} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hFr : LkExtFramed ext F) (ht : H tOk = some oT) (hs : H su = some oS) (hne : su ≠ tOk)
    (hsu0 : su ≠ 0#64) (hsuNs : isTaggedScalar su = false)
    (hrcT : lkRcIsLastRef oT.hdr.rc = true) (hrcS : lkRcIsLastRef oS.hdr.rc = true)
    (hchT : oT.pay.children = [su]) (hchS : oS.pay.children = [1#64])
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ H' m',
      (H' = (H.erase tOk).erase su ∨
       H' = (H.erase tOk).insert su { oS with hdr := { oS.hdr with rc := lkRcStuckSt } }) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (1#32, ()) m') :
    lkDecExtCoreSpec (rt, tOk, ()) m Q (fun _ _ _ _ => False) := by
  let PostH : LkHeapMap → Prop := fun H' =>
    H' = (H.erase tOk).erase su ∨
    H' = (H.erase tOk).insert su { oS with hdr := { oS.hdr with rc := lkRcStuckSt } }
  right; refine ⟨H, LkPersistMap.empty, ext, F, hFr, hm, Or.inr (Or.inr ⟨oT, 1, PostH,
    ht, hrcT, ?_, fun H' m' hP hm' => hQ H' m' hP hm'⟩)⟩
  unfold LkWorklistDropOomSafe LkDecChildrenOomPost LkDecChildOomPost
  rw [hchT]; simp only [LkDecChildrenOomPost]
  have hnotSc : ¬ (su = 0#64 ∨ isTaggedScalar su = true) := fun h =>
    h.elim hsu0 (fun h1 => by rw [hsuNs] at h1; cases h1)
  rw [ite_eq_right hnotSc]
  have hEsu : (H.erase tOk) su = some oS := by simp [LkHeapMap.erase, hne, hs]
  dsimp only [LkPersistMap.empty]; rw [hEsu]; dsimp only; rw [ite_eq_left hrcS]
  refine ⟨Or.inr ⟨[], su, oS, rfl, by simp [LkHeapMap.insert], ?_⟩,
    Or.inl ⟨trivial, trivial, Or.inr rfl⟩⟩
  unfold LkWorklistDropOomSafe LkDecChildrenOomPost LkDecChildOomPost
  rw [hchS]; simp only [LkDecChildrenOomPost, show (1#64 : BitVec 64) = 0#64 ∨
    isTaggedScalar 1#64 = true from Or.inr (by decide), ↓reduceIte]
  refine ⟨trivial, ?_, Or.inl rfl⟩
  funext q; by_cases hq : q = su
  · subst hq; simp [LkHeapMap.erase, LkHeapMap.empty]
  · simp [LkHeapMap.erase, LkHeapMap.insert, LkHeapMap.empty, hq]

theorem sfCb_tc_set_err_oom {Ψ Γalg} {k : Nat} {tc : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : BitVec 32 → Mem 64 → Prop}
    (hm : (lkKernelDiagMem (tc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆ R) m)
    (hQ : ∀ m1, (lkKernelDiagMem (tc + 72#64) 15#32 0#32 0#64 0#64 0#64 ⋆ R) m1 → Q 15#32 m1) :
    mTcFailOom (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) k) tc Q m := by
  have hExSetErr : Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [] ∈
      lkTcFullRecMod.externs := by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistB
  dsimp only [mTcFailOom, mTcFail, cErr, mRd32]
  refine cCall_fullRec_ext hExSetErr ?_
  apply sfAssemblyCore_lift_ext (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hSetErr
  dsimp only [lkTcSetErrSpec]
  refine ⟨0#32, 0#32, 0#64, 0#64, 0#64, R, hm, ?_⟩
  rw [ite_eq_right (fun h => h rfl)]
  intro m1 hm1; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  refine ⟨15#32, _, by unfold lkKernelDiagMem at hm1; fperm hm1, ?_⟩
  dsimp only; rw [ite_eq_left (by decide)]; exact hQ m1 hm1

theorem sfCb_free_tc_with_dn {rt pool st tc ln : BitVec 64} {ds er : BitVec 32}
    {lps rd mrd fl : BitVec 64} {err pad : BitVec 32} {dn hooks nms : BitVec 64}
    {cap : Nat} {H H0 : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (htc : tc ≠ 0#64) (h120 : 120 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hext : ext tc = some cap)
    (hExtFr : LkExtFramed (ext.erase tc) (cell64 st rt ⋆ F))
    (hdn : ((dn = 0#64 ∨ isTaggedScalar dn = true) ∧ H = H0) ∨
      (∃ oU, H0 dn = some oU ∧ H = H0.incAtN dn 1 ∧ 0 < oU.hdr.rc.toNat ∧ oU.hdr.rc.toNat < 100))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkTypeCheckerMem tc st 1#64 ln pool ds er lps rd mrd fl err pad 0#64 0#64 dn hooks nms ⋆
      region (tc + 120#64) (cap - 120) ⋆ cell64 st rt ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext.erase tc) ⋆ cell64 st rt ⋆ F) m' →
      Q () m') :
    sfCbFreeTcSpec (tc, ()) m Q X := by
  rcases hdn with ⟨hds, rfl⟩ | ⟨oU, hU, rfl, hpos, hlt⟩
  · exact sfCb_free_tc_twoZoneExt_diag htc h120 hfit hext hExtFr (Or.inl rfl) (Or.inl rfl) hds hm hQ
  · dsimp only [sfCbFreeTcSpec, lkSfFreeTcSpec, lkCps]
    rw [ite_eq_right htc]
    refine ⟨st, rt, _, by unfold lkTypeCheckerMem at hm; fperm hm, ?_⟩
    dsimp only [lkTcDestroySpec, lkTcClearErrSpec]
    refine ⟨st, rt, err, pad, 0#64, 0#64, dn, _, by unfold lkTypeCheckerMem at hm; fperm hm,
      fun m1 hm1 => ?_⟩
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have hAfter : ∀ m2, (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
        cell64 tc st ⋆ cell64 st rt ⋆ lkLocalCtxMem (tc + 8#64) 1#64 ln pool ⋆
        cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
        cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) mrd ⋆
        cell64 (tc + 64#64) fl ⋆ lkKernelDiagMem (tc + 72#64) 0#32 pad 0#64 0#64 0#64 ⋆
        cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) nms ⋆
        region (tc + 120#64) (cap - 120) ⋆ F) m2 →
        ∃ (st' rt' : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 tc st' ⋆ cell64 st' rt' ⋆ R1) m2 ∧
          lkLctxDestroySpec (rt', tc + 8#64, ()) m2
            (fun () m3 =>
              ∃ (lp hk : BitVec 64) (R2 : Mem 64 → Prop),
                (cell64 (tc + 40#64) lp ⋆ cell64 (tc + 104#64) hk ⋆ R2) m3 ∧
                ∀ m4, (cell64 (tc + 40#64) 0#64 ⋆ cell64 (tc + 104#64) 0#64 ⋆ R2) m4 →
                  c0MheapFreeSpec (rt, tc, ()) m4 Q (fun _ _ _ _ => False))
            (fun _ _ _ _ => False) := fun m2 hm2 => by
      refine ⟨st, rt, _, by fperm hm2, ?_⟩
      dsimp only [lkLctxDestroySpec]
      refine ⟨1#64, ln, pool, _, by fperm hm2, fun m3 hm3 => ?_⟩
      right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
      refine ⟨lps, hooks, _, by fperm hm3, fun m4 hm4 => ?_⟩
      have htc4 : (lkTypeCheckerMem tc st 1#64 0#64 pool ds er 0#64 rd mrd fl 0#32 pad
          0#64 0#64 0#64 0#64 nms ⋆
          (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ region (tc + 120#64) (cap - 120) ⋆
           cell64 st rt ⋆ F)) m4 := by unfold lkTypeCheckerMem; fperm hm4
      have hreg120 := sep_mono (fun _ => lkTypeCheckerMem_to_region120_b) htc4
      have hregCap : (region tc cap ⋆
          (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 st rt ⋆ F)) m4 := by
        have h0 : ((region tc 120 ⋆ region (tc + 120#64) (cap - 120)) ⋆
            (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 st rt ⋆ F)) m4 := by
          fperm hreg120
        rw [region_merge_eq (by omega : 120 + (cap - 120) = cap) hfit] at h0; exact h0
      exact lkTwoZoneExt_free_buf htc (by omega) hext hExtFr (by fperm hregCap) fun m5 hm5 =>
        hQ m5 (by fperm hm5)
    by_cases hdn0 : dn = 0#64
    · rw [ite_eq_right (fun h => h hdn0)]
      rcases sep_pure_l.mp (by fperm hm1 :
          (LkTwoZoneExtInv rt (H0.incAtN dn 1) LkPersistMap.empty ext ⋆ _) m1)
        with ⟨_, hmC⟩
      obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hmC :
        (LkZoneCoreInv rt (H0.incAtN dn 1) [] LkHeapMap.empty 0 ext 0 ⋆ _) m1)
      have h0 := (w.objWf dn { oU with hdr := lkIncRcN oU.hdr 1 }
        (Or.inl (by simp [LkHeapMap.incAtN, hU, LkHeapMap.insert]))).1
      exact False.elim (h0 hdn0)
    · rw [ite_eq_left hdn0]; right; dsimp only [lkDecNonFreeSpec]
      have hsc : isTaggedScalar dn = false := by
        rcases sep_pure_l.mp (by fperm hm1 :
            (LkTwoZoneExtInv rt (H0.incAtN dn 1) LkPersistMap.empty ext ⋆ _) m1)
          with ⟨_, hmC⟩
        obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hmC :
          (LkZoneCoreInv rt (H0.incAtN dn 1) [] LkHeapMap.empty 0 ext 0 ⋆ _) m1)
        exact (w.objWf dn { oU with hdr := lkIncRcN oU.hdr 1 }
          (Or.inl (by simp [LkHeapMap.incAtN, hU, LkHeapMap.insert]))).2.1
      rw [ite_eq_right (by simp [hdn0, hsc])]
      obtain ⟨hNotLast, hDecId⟩ := sfCb_inc_dec_rc_id hpos hlt
      rcases sep_pure_l.mp (by fperm hm1 :
          (LkTwoZoneExtInv rt (H0.incAtN dn 1) LkPersistMap.empty ext ⋆ _) m1)
        with ⟨_, hmC⟩
      have hIncU : (H0.incAtN dn 1) dn = some { oU with hdr := lkIncRcN oU.hdr 1 } := by
        simp [LkHeapMap.incAtN, hU, LkHeapMap.insert]
      have hTagOth : oU.hdr.tag = (lkIncRcN oU.hdr 1).tag ∧
          oU.hdr.other = (lkIncRcN oU.hdr 1).other := by
        unfold lkIncRcN; split
        · exact ⟨rfl, rfl⟩
        · split
          · split <;> exact ⟨rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl⟩
      obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr (hdr' := oU.hdr) hIncU
        (fun e => by rw [e] at hpos; simp at hpos) hTagOth.1 hTagOth.2
        (by fperm hmC : (LkZoneCoreInv rt (H0.incAtN dn 1) [] LkHeapMap.empty 0 ext 0 ⋆
          (LkPersistMem LkPersistMap.empty ⋆
           cell64 tc st ⋆ cell64 st rt ⋆ lkLocalCtxMem (tc + 8#64) 1#64 ln pool ⋆
           cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
           cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) mrd ⋆
           cell64 (tc + 64#64) fl ⋆ lkKernelDiagMem (tc + 72#64) 0#32 pad 0#64 0#64 0#64 ⋆
           cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) nms ⋆
           region (tc + 120#64) (cap - 120) ⋆ F)) m1)
      refine ⟨lkIncRcN oU.hdr 1, G, hNotLast, hmG, fun m2 hm2 => ?_⟩
      rw [hDecId] at hm2
      have hInsEq : (H0.incAtN dn 1).insert dn { oU with hdr := oU.hdr } = H0 := by
        funext q; by_cases hqd : q = dn
        · subst q; simp [LkHeapMap.insert, hU]
        · simp [LkHeapMap.insert, LkHeapMap.incAtN, hU, hqd]
      have hm2C := hRe m2 hm2; rw [hInsEq] at hm2C
      exact hAfter m2 (by
        have h2 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ _) m2 :=
          sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hm2C⟩
        fperm h2)

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfCbWrapperFns
#assert_std3 sfCbWrapperFns_sub_lkSfFullMod
#assert_std3 sfCbWrapperFns_sub_lkSfFullSwarMod
#assert_std3 sfCbWrapperFns_names_in_fullMods
#assert_std3 sfCbWrapperFns_nodup
#assert_std3 sfCbWrapperFns_zero_shadowing
#assert_std3 sfCbBaseEnv
#assert_std3 sfCbFullEnv
#assert_std3 sfCbFullEnv_xFree
#assert_std3 sfCbFullEnv_lift_assembly
#assert_std3 sfAssemblyFullEnv_of_fullRec
#assert_std3 sfAssemblyFullEnv_has_liveCert
#assert_std3 sfAssemblyFullEnv_has_cb_callees
#assert_std3 sfCbFullEnv_has_tc_err_to_ad_err
#assert_std3 sfCbFullEnv_has_sync_ctx_env
#assert_std3 sfCbAllocTcSpec
#assert_std3 sfCbFreeTcSpec
#assert_std3 sfCbAllocTcSpec_mono
#assert_std3 sfCbFreeTcSpec_mono
#assert_std3 sfCbFullEnv_has_alloc_tc
#assert_std3 sfCbFullEnv_has_free_tc
#assert_std3 sfAsmCallSpec
#assert_std3 sfAsmCallSpec_check_mono
#assert_std3 sfAsmCallSpec_ensureSort_mono
#assert_std3 sfAsmCallSpec_isProp_mono
#assert_std3 sfAsmCallSpec_isDefEq_mono
#assert_std3 sfCbFullEnv_has_all_5_callbacks
#assert_std3 SfAssemblyInvLp0
#assert_std3 sfUnified_lk_tc_ensure_sort_sound
#assert_std3 sfCb_lk_tc_check_from_lp0_sound
#assert_std3 sfCb_alloc_tc_twoZoneExt
#assert_std3 sfCb_free_tc_twoZoneExt
#assert_std3 sfCb_free_tc_twoZoneExt_diag
#assert_std3 ownedDropChain_cons_scalar
#assert_std3 ownedDropChain_cons_nonLast
#assert_std3 ownedDropChain_cons_leaf
#assert_std3 ownedDropChain_singleton_leaf
#assert_std3 ownedDropChain_of_lkRcInv_bg
#assert_std3 sfCb_extFramed_buf3
#assert_std3 sfCb_extFramed_of_bufFoot3
#assert_std3 sfCb_lkDecRc1_toNat
#assert_std3 sfCb_inc_dec_rc_id
#assert_std3 sfCb_ownedDropChain_rc_mono
#assert_std3 sfCb_erase_ins_eq
#assert_std3 sfCb_has_dec_one
#assert_std3 sfCb_has_inc_one
#assert_std3 sfCb_inc_heapObjs_step
#assert_std3 sfCb_twoZoneExt_extract_obj
#assert_std3 sfCb_twoZoneExt_alloc_ctor1_u64
#assert_std3 sfCb_drop_leaf1_oom
#assert_std3 sfCb_drop_sort1_oom
#assert_std3 sfCb_tc_set_err_oom
#assert_std3 sfCb_free_tc_with_dn

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
