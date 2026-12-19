/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalMain
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Real-Compiled Level Equivalence Foundation (`SingleFile/UnivAlgLevelWpBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) foundation eliminating the last
`LkBaseWorld` obstruction (`lkBaseWorld_allocating_twoZone_obstruction`) for universe-level
normalization and equivalence on `LkTwoZoneExtInv` + exact `LkRcInv`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base (lkLevelMemDet_of_nat_det)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (liveCtor_objTag liveCtor_ctorGet)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt LiveLevelsIn liveLevelsIn_mono_on)
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLevelWpBase leaked arch imports: {arch.toList}"

/-! ## 1. Exact `lkSfFullMod.fns` Membership Proofs (`t_kernel_rfl`, Zero Mocks) -/

private theorem mem_lkSfFullMod_of_l1 {f : Fn} (hpool : f ∈ lkSfRtCoreEnv_fns)
    (hlive : lkSfRtLiveNames.contains f.name = true) : f ∈ lkSfFullMod.fns := by
  dsimp only [lkSfFullMod, lkSfRtLive_fns]
  refine List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hpool, hlive⟩))))

private theorem mem_lkSfRtCoreEnv_of_level {f : Fn} (hf : f ∈ lkLevelMod.fns) :
    f ∈ lkSfRtCoreEnv_fns := by
  simp only [lkSfRtCoreEnv_fns, lkCoreFullMod, Core.ExprEq.lkExprEqMod,
    Core.Expr.lkExprMod, List.mem_append, hf, true_or]

private theorem mem_lkLevelMod_core {f : Fn} (hf : f ∈ lkLevelCore_fns) :
    f ∈ lkLevelMod.fns := by
  simp only [lkLevelMod, lkLevel_fns, List.mem_append, hf, true_or, or_true]

private theorem mem_lkLevelMod_alg {f : Fn} (hf : f ∈ lkLevelAlg_fns) :
    f ∈ lkLevelMod.fns := by
  simp only [lkLevelMod, lkLevel_fns, List.mem_append, hf, true_or, or_true]

private theorem mem_lkLevelMod_normGeq {f : Fn} (hf : f ∈ lkLevelNormGeq_fns) :
    f ∈ lkLevelMod.fns := by
  simp only [lkLevelMod, lkLevel_fns, List.mem_append, hf, or_true]

private theorem mem_lkSfFullMod_of_tcState {f : Fn} (hf : f ∈ lkTcState_fns)
    (hne1 : (f.name != "lk_tc_set_err") = true)
    (hne2 : (f.name == "lk_tc_unfold_definition") = false) :
    f ∈ lkSfFullMod.fns := by
  dsimp only [lkSfFullMod, lkSfTcEngine_fns]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, ?_, by simp [hne2]⟩)
  refine List.mem_filter.mpr ⟨?_, hne1⟩
  dsimp only [lkTcEngineOwn_fns]; simp only [List.mem_append]; left; left; left; left; exact hf

public section

theorem lk_level_mk_succ_mem_lkSfFullMod : lk_level_mk_succ ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_level (mem_lkLevelMod_core
    (by simp [lkLevelCore_fns]))) (by t_kernel_rfl)

theorem lk_level_mk_max_raw_mem_lkSfFullMod : lk_level_mk_max_raw ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_level (mem_lkLevelMod_core
    (by simp [lkLevelCore_fns]))) (by t_kernel_rfl)

theorem lk_level_mk_imax_raw_mem_lkSfFullMod : lk_level_mk_imax_raw ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_level (mem_lkLevelMod_core
    (by simp [lkLevelCore_fns]))) (by t_kernel_rfl)

theorem lk_level_get_level_offset_mem_lkSfFullMod :
    lk_level_get_level_offset ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_level (mem_lkLevelMod_core
    (by simp [lkLevelCore_fns]))) (by t_kernel_rfl)

theorem lk_level_add_offset_mem_lkSfFullMod : lk_level_add_offset ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_level (mem_lkLevelMod_core
    (by simp [lkLevelCore_fns]))) (by t_kernel_rfl)

theorem lk_level_mk_imax_aux_mem_lkSfFullMod : lk_level_mk_imax_aux ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_level (mem_lkLevelMod_alg
    (by simp [lkLevelAlg_fns]))) (by t_kernel_rfl)

theorem lk_level_finish_max_mem_lkSfFullMod : lk_level_finish_max ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_level (mem_lkLevelMod_alg
    (by simp [lkLevelAlg_fns]))) (by t_kernel_rfl)

theorem lk_level_normalize_mem_lkSfFullMod : lk_level_normalize ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_level (mem_lkLevelMod_normGeq
    (by simp [lkLevelNormGeq_fns]))) (by t_kernel_rfl)

theorem lk_level_is_geq_core_mem_lkSfFullMod : lk_level_is_geq_core ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_level (mem_lkLevelMod_normGeq
    (by simp [lkLevelNormGeq_fns]))) (by t_kernel_rfl)

theorem lk_level_is_geq_mem_lkSfFullMod : lk_level_is_geq ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_level (mem_lkLevelMod_normGeq
    (by simp [lkLevelNormGeq_fns]))) (by t_kernel_rfl)

theorem lk_level_is_equivalent_mem_lkSfFullMod : lk_level_is_equivalent ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_level (mem_lkLevelMod_normGeq
    (by simp [lkLevelNormGeq_fns]))) (by t_kernel_rfl)

theorem lk_tc_level_list_equiv_mem_lkSfFullMod : lk_tc_level_list_equiv ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_tcState (by simp [lkTcState_fns, lkTcStateSrc_fns])
    (by t_kernel_rfl) (by t_kernel_rfl)

/-- Conjunction verifying ALL `12` real compiled C0 level-normalization / equivalence `Fn`s belong
kernel-identically to `lkSfFullMod.fns` (`0` mocks, `0` `Env.override`). -/
theorem lk_alg_level_all_mem_lkSfFullMod :
    lk_level_mk_succ ∈ lkSfFullMod.fns ∧
    lk_level_mk_max_raw ∈ lkSfFullMod.fns ∧
    lk_level_mk_imax_raw ∈ lkSfFullMod.fns ∧
    lk_level_get_level_offset ∈ lkSfFullMod.fns ∧
    lk_level_add_offset ∈ lkSfFullMod.fns ∧
    lk_level_mk_imax_aux ∈ lkSfFullMod.fns ∧
    lk_level_finish_max ∈ lkSfFullMod.fns ∧
    lk_level_normalize ∈ lkSfFullMod.fns ∧
    lk_level_is_geq_core ∈ lkSfFullMod.fns ∧
    lk_level_is_geq ∈ lkSfFullMod.fns ∧
    lk_level_is_equivalent ∈ lkSfFullMod.fns ∧
    lk_tc_level_list_equiv ∈ lkSfFullMod.fns :=
  ⟨lk_level_mk_succ_mem_lkSfFullMod, lk_level_mk_max_raw_mem_lkSfFullMod,
   lk_level_mk_imax_raw_mem_lkSfFullMod, lk_level_get_level_offset_mem_lkSfFullMod,
   lk_level_add_offset_mem_lkSfFullMod, lk_level_mk_imax_aux_mem_lkSfFullMod,
   lk_level_finish_max_mem_lkSfFullMod, lk_level_normalize_mem_lkSfFullMod,
   lk_level_is_geq_core_mem_lkSfFullMod, lk_level_is_geq_mem_lkSfFullMod,
   lk_level_is_equivalent_mem_lkSfFullMod, lk_tc_level_list_equiv_mem_lkSfFullMod⟩

/-! ## 2. Free `structDepth < 2^60` & `getOffset < 2^60` + Size Algebra -/

private theorem liveCtor_heap_some_b {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ o, H p = some o ∧ o.hdr.tag.toNat = tag ∧ o.hdr.other.toNat = objs.length ∧
      o.pay = .ctor objs sc := by
  rcases h with ⟨h1, h2, hbr⟩
  rcases hbr with ⟨o, ho, ht, hot, hpy⟩ | ⟨_, hp, _⟩
  · exact ⟨h1, h2, o, ho, ht, hot, hpy⟩
  · cases hp

/-- Every allocated object in `H` is non-null, non-scalar, and 16-byte aligned (holds
automatically for every `LkTwoZoneExtInv` heap!). -/
@[expose] def LkHeapAlign16 (H : LkHeapMap) : Prop :=
  ∀ p o, H p = some o → p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0

theorem LkHeapAlign16.to_heapWf {H : LkHeapMap} (h : LkHeapAlign16 H) : LkHeapWf H :=
  fun p o hp => let ⟨h1, h2, _⟩ := h p o hp; ⟨h1, h2⟩

theorem lkTwoZoneExt_align16 {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) : LkHeapAlign16 H := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  intro p o hp
  have hw := w.objWf p o (Or.inl hp)
  exact ⟨hw.1, hw.2.1, hw.2.2.1⟩

private theorem list_nodup_len_le_nat :
    ∀ (N : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, xs, hnd, hlt => by
    by_cases hmem : N ∈ xs
    · have hnd' : (xs.erase N).Nodup := hnd.erase N
      have hlen : (xs.erase N).length = xs.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < xs.length := List.length_pos_of_mem hmem
      have hneN : N ∉ xs.erase N := hnd.not_mem_erase
      have hlt' : ∀ x ∈ xs.erase N, x < N := fun x hx => by
        have hne : x ≠ N := fun heq => hneN (heq ▸ hx)
        have := hlt x (List.mem_of_mem_erase hx); omega
      have ih := list_nodup_len_le_nat N (xs.erase N) hnd' hlt'
      omega
    · have hlt' : ∀ x ∈ xs, x < N := fun x hx => by
        have hne : x ≠ N := fun heq => hmem (heq ▸ hx)
        have := hlt x hx; omega
      exact Nat.le_trans (list_nodup_len_le_nat N xs hnd hlt') (Nat.le_succ N)

private theorem liveLevelIn_depth_cons {H : LkHeapMap} (hal : LkHeapAlign16 H)
    {p : BitVec 64} {u sub : LkLevel} {o : LkHeapObj} {xs : List Nat}
    (ho : H p = some o) (hu : LiveLevelIn H p u) (hdepth : u.structDepth = sub.structDepth + 1)
    (hlen : xs.length = sub.structDepth) (hnd : xs.Nodup)
    (hlt : ∀ n ∈ xs, 0 < n ∧ n < 2 ^ 60)
    (hreal : ∀ n ∈ xs, ∃ v, 0 < v.structDepth ∧ v.structDepth ≤ sub.structDepth ∧
      LiveLevelIn H (BitVec.ofNat 64 (16 * n)) v) :
    ∃ xs' : List Nat, xs'.length = u.structDepth ∧ xs'.Nodup ∧
      (∀ n ∈ xs', 0 < n ∧ n < 2 ^ 60) ∧
      (∀ n ∈ xs', ∃ v, 0 < v.structDepth ∧ v.structDepth ≤ u.structDepth ∧
        LiveLevelIn H (BitVec.ofNat 64 (16 * n)) v) := by
  obtain ⟨hp0, _, hmod⟩ := hal p o ho
  have hpDivPos : 0 < p.toNat / 16 := by
    have hpPos : 0 < p.toNat := by
      cases h0 : p.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq h0) hp0
      | succ _ => omega
    omega
  have hpDivLt : p.toNat / 16 < 2 ^ 60 := by have := p.isLt; omega
  have hmul : BitVec.ofNat 64 (16 * (p.toNat / 16)) = p := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.isLt; omega)]; omega
  have hpNotIn : p.toNat / 16 ∉ xs := fun hmem => by
    obtain ⟨v, _, hvle, hvR⟩ := hreal _ hmem
    rw [hmul] at hvR
    have heq := liveLevelIn_func hal.to_heapWf hvR hu
    rw [heq, hdepth] at hvle; omega
  refine ⟨p.toNat / 16 :: xs, by simp [hdepth, hlen], List.nodup_cons.mpr ⟨hpNotIn, hnd⟩,
    fun n hn => (List.mem_cons.mp hn).elim (fun h => h ▸ ⟨hpDivPos, hpDivLt⟩) (hlt n),
    fun n hn => ?_⟩
  rcases List.mem_cons.mp hn with rfl | hn'
  · exact ⟨u, by omega, Nat.le_refl _, by rw [hmul]; exact hu⟩
  · obtain ⟨v, hv0, hvle, hvR⟩ := hreal n hn'
    exact ⟨v, hv0, by omega, hvR⟩

private theorem liveLevelIn_depth_chain {H : LkHeapMap} (hal : LkHeapAlign16 H) :
    ∀ (u : LkLevel) (p : BitVec 64), LiveLevelIn H p u →
      ∃ xs : List Nat, xs.length = u.structDepth ∧ xs.Nodup ∧
        (∀ n ∈ xs, 0 < n ∧ n < 2 ^ 60) ∧
        (∀ n ∈ xs, ∃ v, 0 < v.structDepth ∧ v.structDepth ≤ u.structDepth ∧
          LiveLevelIn H (BitVec.ofNat 64 (16 * n)) v)
  | .zero, _, _ => ⟨[], rfl, List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | .param _, _, _ => ⟨[], rfl, List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | .mvar _, _, _ => ⟨[], rfl, List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | .succ u', p, hp => by
    rcases hp with ⟨up, hc, hup⟩
    obtain ⟨_, _, o, ho, _, _, _⟩ := liveCtor_heap_some_b hc
    obtain ⟨xs, hlen, hnd, hlt, hreal⟩ := liveLevelIn_depth_chain hal u' up hup
    exact liveLevelIn_depth_cons hal ho ⟨up, hc, hup⟩ rfl hlen hnd hlt hreal
  | .max a b, p, hp => by
    rcases hp with ⟨ap, bp, hc, ha, hb⟩
    obtain ⟨_, _, o, ho, _, _, _⟩ := liveCtor_heap_some_b hc
    by_cases hge : b.structDepth ≤ a.structDepth
    · obtain ⟨xs, hlen, hnd, hlt, hreal⟩ := liveLevelIn_depth_chain hal a ap ha
      exact liveLevelIn_depth_cons hal ho ⟨ap, bp, hc, ha, hb⟩
        (by simp [LkLevel.structDepth, hge]) hlen hnd hlt hreal
    · obtain ⟨xs, hlen, hnd, hlt, hreal⟩ := liveLevelIn_depth_chain hal b bp hb
      exact liveLevelIn_depth_cons hal ho ⟨ap, bp, hc, ha, hb⟩
        (by simp [LkLevel.structDepth, Nat.max_def]; omega) hlen hnd hlt hreal
  | .imax a b, p, hp => by
    rcases hp with ⟨ap, bp, hc, ha, hb⟩
    obtain ⟨_, _, o, ho, _, _, _⟩ := liveCtor_heap_some_b hc
    by_cases hge : b.structDepth ≤ a.structDepth
    · obtain ⟨xs, hlen, hnd, hlt, hreal⟩ := liveLevelIn_depth_chain hal a ap ha
      exact liveLevelIn_depth_cons hal ho ⟨ap, bp, hc, ha, hb⟩
        (by simp [LkLevel.structDepth, hge]) hlen hnd hlt hreal
    · obtain ⟨xs, hlen, hnd, hlt, hreal⟩ := liveLevelIn_depth_chain hal b bp hb
      exact liveLevelIn_depth_cons hal ho ⟨ap, bp, hc, ha, hb⟩
        (by simp [LkLevel.structDepth, Nat.max_def]; omega) hlen hnd hlt hreal

/-- **Free Structural Depth Bound (`< 2^60`)**: ANY `LiveLevelIn H p u` on a 16-byte-aligned heap
automatically has `u.structDepth < 2^60` (ZERO `lkLevelSize < 2^60` precondition!). -/
theorem liveLevelIn_structDepth_lt_2_60 {H : LkHeapMap} (hal : LkHeapAlign16 H)
    {p : BitVec 64} {u : LkLevel} (hu : LiveLevelIn H p u) : u.structDepth < 2 ^ 60 := by
  obtain ⟨xs, hlen, hnd, hlt, _⟩ := liveLevelIn_depth_chain hal u p hu
  have h0not : 0 ∉ xs := fun h => by have := (hlt 0 h).1; omega
  have hle := list_nodup_len_le_nat (2 ^ 60) (0 :: xs) (List.nodup_cons.mpr ⟨h0not, hnd⟩)
    (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ by decide) (fun h => (hlt x h).2))
  simp only [List.length_cons, hlen] at hle; omega

theorem liveLevelIn_getOffset_lt_2_60 {H : LkHeapMap} (hal : LkHeapAlign16 H)
    {p : BitVec 64} {u : LkLevel} (hu : LiveLevelIn H p u) : u.getOffset < 2 ^ 60 :=
  Nat.lt_of_le_of_lt (Core.ProofsCoreAlgLevel6Base.lkLevel_getOffset_le_structDepth u)
    (liveLevelIn_structDepth_lt_2_60 hal hu)

theorem lkLevelSize_addOffset (u : LkLevel) (k : Nat) :
    lkLevelSize (u.addOffset k) = lkLevelSize u + k := by
  induction k with
  | zero => simp [LkLevel.addOffset]
  | succ k ih => simp [LkLevel.addOffset, lkLevelSize, ih]; omega

/-! ## 3. Multiset Helpers & Exact Temporary-Handle RC Framework (`LkTempState`) -/

@[expose] def rcAdd (A B : BitVec 64 → Nat) : BitVec 64 → Nat :=
  fun p => A p + B p

@[expose] def rcList (xs : List (BitVec 64)) : BitVec 64 → Nat :=
  fun p => xs.count p

theorem rcAdd_zero_right (A : BitVec 64 → Nat) : rcAdd A (fun _ => 0) = A := by
  funext p; simp [rcAdd]

theorem rcAdd_zero_left (A : BitVec 64 → Nat) : rcAdd (fun _ => 0) A = A := by
  funext p; simp [rcAdd]

theorem rcAdd_comm (A B : BitVec 64 → Nat) : rcAdd A B = rcAdd B A := by
  funext p; simp [rcAdd, Nat.add_comm]

theorem rcAdd_assoc (A B C : BitVec 64 → Nat) : rcAdd (rcAdd A B) C = rcAdd A (rcAdd B C) := by
  funext p; simp [rcAdd, Nat.add_assoc]

theorem rcAdd_rcAdd1_right (A B : BitVec 64 → Nat) (x : BitVec 64) :
    rcAdd A (rcAdd1 B x) = rcAdd1 (rcAdd A B) x := by
  funext p; dsimp only [rcAdd, rcAdd1]; omega

theorem rcAdd_rcAdd1_left (A B : BitVec 64 → Nat) (x : BitVec 64) :
    rcAdd (rcAdd1 A x) B = rcAdd1 (rcAdd A B) x := by
  funext p; dsimp only [rcAdd, rcAdd1]; omega

theorem rcList_nil : rcList [] = (fun _ => 0) := by
  funext p; simp [rcList]

theorem rcList_cons (x : BitVec 64) (xs : List (BitVec 64)) :
    rcList (x :: xs) = rcAdd1 (rcList xs) x := by
  funext p; dsimp only [rcList, rcAdd1]
  by_cases h : p = x
  · subst h; simp [List.count_cons_self]
  · simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm h), h]

theorem rcList_append (xs ys : List (BitVec 64)) :
    rcList (xs ++ ys) = rcAdd (rcList xs) (rcList ys) := by
  funext p; simp [rcList, rcAdd, List.count_append]

theorem rcList_perm {xs ys : List (BitVec 64)} (h : xs.Perm ys) : rcList xs = rcList ys := by
  funext p; exact h.count_eq p

/-- Base heap + exact-`LkRcInv` bundle needed by all level normalization/equivalence operations
(NO `LkBaseWorld`, NO `lkLevelSize < 2^60`!). -/
@[expose] def LkAlgLevelHeapInv (H : LkHeapMap) (R : BitVec 64 → Nat) : Prop :=
  LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapMpzWf H ∧ LkHeapMpzBoundWf H ∧
  (∀ p o, H p = some o → LkObjCsSzWf o) ∧
  LkRcInv H R ∧ (∀ p, rcSupp R p → LkLiveObjAtH H p)

/-- Incoming child-edge count into `q` strictly from newly allocated temporary objects (`H0 x =
none`)
listed in `addrs`. -/
@[expose] def lkInDegNew (H0 H : LkHeapMap) : List (BitVec 64) → BitVec 64 → Nat
  | [], _ => 0
  | p :: ps, q =>
    (if (H0 p).isNone then
      match H p with | some o => o.pay.children.count q | none => 0
     else 0) + lkInDegNew H0 H ps q

/-- Every temporary object allocated during level normalization is a valid `LkLevel` constructor
(`succ`, `max`, or `imax` with `sc.length = 8`), satisfying `LkObjCsSzWf`. -/
@[expose] def LkTempLvlObj (o : LkHeapObj) : Prop :=
  LkObjCsSzWf o ∧
  ((o.hdr.tag = 1#8 ∧ ∃ u sc, o.pay = .ctor [u] sc ∧ sc.length = 8) ∨
   ((o.hdr.tag = 2#8 ∨ o.hdr.tag = 3#8) ∧ ∃ u v sc, o.pay = .ctor [u, v] sc ∧ sc.length = 8))

/-- Protected footprint across temporary level operations: EVERY original object in `H0` plus
everything reachable in `H` from currently owned temporary handles `T`. -/
@[expose] def LkProtected (H0 H : LkHeapMap) (T : BitVec 64 → Nat) (p : BitVec 64) : Prop :=
  LkLiveObjAtH H0 p ∨ HeapReach H (rcSupp T) p

/-- Exact temporary-allocation state invariant `LkTempState H0 R0 H T`. -/
@[expose] def LkTempState (H0 : LkHeapMap) (R0 : BitVec 64 → Nat)
    (H : LkHeapMap) (T : BitVec 64 → Nat) : Prop :=
  LkAlgLevelHeapInv H0 R0 ∧
  LkHeapWf H ∧ LkHeapNoDanglingH H ∧
  (∀ p, rcSupp T p → LkLiveObjAtH H p) ∧
  (∀ p o, H0 p = none → H p = some o → LkTempLvlObj o) ∧
  ∃ addrs : List (BitVec 64),
    addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
    (∀ p o0, H0 p = some o0 →
      ∃ o, H p = some o ∧
        o.pay = o0.pay ∧ o.cap = o0.cap ∧ o.hdr.tag = o0.hdr.tag ∧
        o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz ∧
        (o.hdr.rc = lkRcStuckSt ∨
          (o0.hdr.rc ≠ lkRcStuckSt ∧
            o0.hdr.rc.toNat + lkInDegNew H0 H addrs p + T p ≤ o.hdr.rc.toNat ∧
            o.hdr.rc.toNat < 2 ^ 31))) ∧
    (∀ p o, H0 p = none → H p = some o →
      o.hdr.rc = lkRcStuckSt ∨
        (lkInDegNew H0 H addrs p + T p ≤ o.hdr.rc.toNat ∧
          0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 2 ^ 31))

private theorem lkHeapWf_insert_fresh_b {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hwf : LkHeapWf H) (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false) :
    LkHeapWf (H.insert p eo) := fun q o hq => by
  by_cases hqp : q = p
  · subst hqp; exact ⟨hp0, hpns⟩
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q o hq

private theorem lkHeapNoDanglingH_insert_fresh_b {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hnd : LkHeapNoDanglingH H) (hfresh : H p = none)
    (hch : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c) :
    LkHeapNoDanglingH (H.insert p eo) := by
  have hle := lkHeapLe_of_alloc (obj := eo) hfresh
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  intro q o hq c hc; by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
    exact hup c (hch c hc)
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hup c (hnd q o hq c hc)

private theorem lkIncRcN_st_props_b (hdr : LeanObjHdr) :
    (hdr.rc = lkRcStuckSt → lkIncRcN hdr 1 = hdr) ∧
    (1 ≤ hdr.rc.toNat → hdr.rc.toNat < 2 ^ 31 →
      ((lkIncRcN hdr 1).rc = lkRcStuckSt ∨
       ((lkIncRcN hdr 1).rc.toNat = hdr.rc.toNat + 1 ∧ (lkIncRcN hdr 1).rc.toNat < 2 ^ 31)) ∧
      (lkIncRcN hdr 1).tag = hdr.tag ∧ (lkIncRcN hdr 1).other = hdr.other ∧
      (lkIncRcN hdr 1).csSz = hdr.csSz) := by
  constructor
  · intro hst; unfold lkIncRcN; rw [hst]
    have h1 : ¬ ((1 : Nat) = 0 ∨ lkRcStuckSt = 0#32) := by decide
    have h2 : ¬ (lkRcStuckSt.toNat < 2147483648) := by decide
    have h3 : lkRcStuckSt.toNat ≤ lkRcSticky.toNat := by decide
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  · intro h1 hlt
    have hne0 : hdr.rc ≠ 0#32 := fun h => by rw [h] at h1; simp at h1
    have hcond : ¬ ((1 : Nat) = 0 ∨ hdr.rc = 0#32) := fun h => h.elim (by omega) hne0
    have hlt' : hdr.rc.toNat < 2147483648 := hlt
    unfold lkIncRcN; rw [ite_eq_right hcond, ite_eq_left hlt']
    by_cases hlt1 : hdr.rc.toNat + 1 < 2147483648
    · rw [ite_eq_left hlt1]
      refine ⟨Or.inr ⟨?_, ?_⟩, rfl, rfl, rfl⟩ <;> (simp only [BitVec.toNat_ofNat]; omega)
    · rw [ite_eq_right hlt1]; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩

private theorem lkDecRc1_st_props_b (hdr : LeanObjHdr) :
    (hdr.rc = lkRcStuckSt → lkDecRc1 hdr = hdr ∧ lkRcIsLastRef hdr.rc = false) ∧
    (1 ≤ hdr.rc.toNat → hdr.rc.toNat < 2 ^ 31 →
      (lkRcIsLastRef hdr.rc = true ↔ hdr.rc.toNat = 1) ∧
      (lkRcIsLastRef hdr.rc = false →
        (lkDecRc1 hdr).rc.toNat = hdr.rc.toNat - 1 ∧
        1 ≤ (lkDecRc1 hdr).rc.toNat ∧ (lkDecRc1 hdr).rc.toNat < 2 ^ 31 ∧
        (lkDecRc1 hdr).tag = hdr.tag ∧ (lkDecRc1 hdr).other = hdr.other ∧
        (lkDecRc1 hdr).csSz = hdr.csSz)) := by
  constructor
  · intro hst; refine ⟨?_, by rw [hst]; decide⟩
    unfold lkDecRc1; rw [hst]
    have h1 : ¬ (1 < lkRcStuckSt.toNat ∧ lkRcStuckSt.toNat < 2 ^ 31) := by decide
    have h2 : ¬ (lkRcStickyDrop.toNat < lkRcStuckSt.toNat ∧ lkRcStuckSt.toNat < 0xFFFFFFFF) := by
      decide
    rw [ite_eq_right h1, ite_eq_right h2]
  · intro h1 hlt
    have hlast : lkRcIsLastRef hdr.rc = true ↔ hdr.rc.toNat = 1 := by
      unfold lkRcIsLastRef lkRcLastMt; simp only [Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro (h | h)
        · rw [h]; rfl
        · rw [h] at hlt; exfalso; revert hlt; decide
      · intro heq; left; exact BitVec.eq_of_toNat_eq heq
    refine ⟨hlast, fun hnf => ?_⟩
    have hne1 : hdr.rc.toNat ≠ 1 := fun h => by rw [hlast.mpr h] at hnf; cases hnf
    have hcond : 1 < hdr.rc.toNat ∧ hdr.rc.toNat < 2 ^ 31 := ⟨by omega, hlt⟩
    unfold lkDecRc1; rw [ite_eq_left hcond]
    have hsub : (hdr.rc - 1#32).toNat = hdr.rc.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
        show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact ⟨hsub, by dsimp only; rw [hsub]; omega, by dsimp only; rw [hsub]; omega, rfl, rfl, rfl⟩

private theorem lkInDegNew_zero_same (H0 : LkHeapMap) (addrs : List (BitVec 64)) (q : BitVec 64) :
    lkInDegNew H0 H0 addrs q = 0 := by
  induction addrs with
  | nil => rfl
  | cons p ps ih =>
    simp only [lkInDegNew, ih, Nat.add_zero]
    cases h : H0 p <;> simp

private theorem lkInDegNew_congr {H0 H1 H2 : LkHeapMap} {addrs : List (BitVec 64)} {q : BitVec 64}
    (h : ∀ p ∈ addrs, H0 p = none →
      (match H1 p with | some o => o.pay.children.count q | none => 0) =
      (match H2 p with | some o => o.pay.children.count q | none => 0)) :
    lkInDegNew H0 H1 addrs q = lkInDegNew H0 H2 addrs q := by
  induction addrs with
  | nil => rfl
  | cons p ps ih =>
    simp only [lkInDegNew]
    have htl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases h0 : H0 p with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte, htl]
      rw [h p List.mem_cons_self h0]
    | some _ => simp [htl]

private theorem lkInDegNew_erase {H0 H : LkHeapMap} {addrs : List (BitVec 64)} {p q : BitVec 64}
    (hnd : addrs.Nodup) (hmem : p ∈ addrs) :
    lkInDegNew H0 H addrs q =
      (if (H0 p).isNone then match H p with | some o => o.pay.children.count q | none => 0 else 0) +
      lkInDegNew H0 H (addrs.erase p) q := by
  induction addrs with
  | nil => cases hmem
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨_, hnd'⟩
    by_cases hxp : x = p
    · subst hxp; simp [lkInDegNew, List.erase_cons_head]
    · have hmem' : p ∈ xs := (List.mem_cons.mp hmem).elim (fun h => absurd h.symm hxp) id
      simp only [List.erase_cons, beq_eq_false_iff_ne.mpr hxp, Bool.false_eq_true, ↓reduceIte,
        lkInDegNew]
      rw [ih hnd' hmem']; omega

private theorem lkInDegNew_eq_zero_forall {H0 H : LkHeapMap} {addrs : List (BitVec 64)}
    {q : BitVec 64} (h : lkInDegNew H0 H addrs q = 0) :
    ∀ p ∈ addrs, H0 p = none → ∀ o, H p = some o → q ∉ o.pay.children := by
  induction addrs with
  | nil => intro _ hp; cases hp
  | cons x xs ih =>
    simp only [lkInDegNew] at h
    intro p hp h0p o ho
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp only [h0p, Option.isNone_none, ↓reduceIte, ho] at h
      exact List.count_eq_zero.mp (by omega)
    · exact ih (by omega) p hp' h0p o ho

private theorem lkInDeg_split_old_new {H0 H : LkHeapMap} {addrs0 addrs : List (BitVec 64)}
    {q : BitVec 64} (hnd0 : addrs0.Nodup) (hnd : addrs.Nodup)
    (hdom0 : ∀ p, (∃ o, H0 p = some o) ↔ p ∈ addrs0)
    (hdom : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrs)
    (hsub : ∀ p o0, H0 p = some o0 → ∃ o, H p = some o ∧ o.pay = o0.pay) :
    lkInDeg H addrs q = lkInDeg H0 addrs0 q + lkInDegNew H0 H addrs q := by
  have haux : ∀ (l : List (BitVec 64)),
      lkInDeg H l q = lkInDeg H0 (l.filter (fun p => (H0 p).isSome)) q + lkInDegNew H0 H l q := by
    intro l; induction l with
    | nil => rfl
    | cons p ps ih =>
      simp only [lkInDeg, lkInDegNew, List.filter_cons]
      cases h0 : H0 p with
      | none =>
        simp only [Option.isSome_none, Option.isNone_none, Bool.false_eq_true, ↓reduceIte, ih]
        cases H p <;> (dsimp only; omega)
      | some o0 =>
        obtain ⟨o, hHp, hpay⟩ := hsub p o0 h0
        simp only [Option.isSome_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          hHp, hpay, lkInDeg, h0, ih]
        omega
  rw [haux addrs]
  have hperm : (addrs.filter (fun p => (H0 p).isSome)).Perm addrs0 := by
    refine (List.perm_ext_iff_of_nodup (hnd.filter _) hnd0).mpr fun p => ?_
    simp only [List.mem_filter, ← hdom, ← hdom0, Option.isSome_iff_exists]
    constructor
    · rintro ⟨_, o0, h0⟩; exact ⟨o0, h0⟩
    · rintro ⟨o0, h0⟩; obtain ⟨o, hHp, _⟩ := hsub p o0 h0; exact ⟨⟨o, hHp⟩, o0, h0⟩
  have hfoldPerm : ∀ {l1 l2 : List (BitVec 64)}, l1.Perm l2 →
    lkInDeg H0 l1 q = lkInDeg H0 l2 q := by
    intro l1 l2 hp; induction hp with
    | nil => rfl
    | cons _ _ ih => simp [lkInDeg, ih]
    | swap _ _ _ => simp only [lkInDeg]; omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  rw [hfoldPerm hperm]

theorem lkTempState_init {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    (hInv : LkAlgLevelHeapInv H0 R0) :
    LkTempState H0 R0 H0 (fun _ => 0) := by
  obtain ⟨hwf, hnd, hmpz, hmpzB, hcs, ⟨addrs, hndA, hdomA, hacc⟩, hRlive⟩ := hInv
  refine ⟨⟨hwf, hnd, hmpz, hmpzB, hcs, ⟨addrs, hndA, hdomA, hacc⟩, hRlive⟩,
    hwf, hnd, (fun _ h => by simp [rcSupp] at h),
    (fun p o h0 h1 => by rw [h0] at h1; cases h1), addrs, hndA, hdomA, (fun p o0 hp => ?_),
    (fun p o h0 h1 => by rw [h0] at h1; cases h1)⟩
  refine ⟨o0, hp, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rcases hacc p o0 hp with hst | ⟨_, hpos, hlt⟩
  · exact Or.inl hst
  · right; rw [lkInDegNew_zero_same]; dsimp only
    refine ⟨fun h => by rw [h] at hlt; exfalso; revert hlt; decide, by omega, hlt⟩

theorem lkTempState_heapExt_H0 {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempState H0 R0 H T) :
    LkHeapExt H0 H := by
  obtain ⟨_, _, _, _, _, addrs, _, _, hOld, _⟩ := hs
  refine ⟨fun p o0 _ hp0 => ?_, fun p o0 o n hp0 hp hrc => ?_⟩
  · obtain ⟨o, hp, hpay, _, htag, hoth, hcs, _⟩ := hOld p o0 hp0
    exact ⟨o, hp, hpay, htag, hoth, hcs⟩
  · obtain ⟨o', hp', _, _, _, _, _, hrc'⟩ := hOld p o0 hp0
    rw [hp'] at hp; cases hp
    rcases hrc' with hst | ⟨hneSt, hle, hlt⟩
    · exact Or.inr hst
    · rcases hrc with ⟨hgt, _⟩ | hst0
      · exact Or.inl ⟨by omega, hlt⟩
      · exact absurd hst0 hneSt

private theorem twoZoneEdge_to_child {H : LkHeapMap} {p q : BitVec 64}
    (he : TwoZoneEdge H LkPersistMap.empty p q) :
    ∃ o, H p = some o ∧ q ∈ o.pay.children := by
  rcases he with ⟨_, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
  · obtain ⟨_, _, o, ho, _, _, hpy⟩ := liveCtor_heap_some_b hc
    exact ⟨o, ho, by rw [hpy]; exact hmem⟩
  · rcases ha with ⟨_, _, hbr⟩
    rcases hbr with ⟨o, _, ho, _, hpy⟩ | ⟨_, _, _, hp, _⟩
    · exact ⟨o, ho, by rw [hpy]; exact hmem⟩
    · cases hp

theorem lkTempState_rev_H0 {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempState H0 R0 H T) :
    LkHeapLeOn (LkLiveObjAtH H0) H H0 ∧ HeapClosed H (LkLiveObjAtH H0) := by
  obtain ⟨⟨_, hnd0, _⟩, hwf, _, _, _, _, _, _, hOld, _⟩ := hs
  refine ⟨fun p o hp0 hp => ?_, fun p c hp0 hedge => ?_⟩
  · rcases hp0 with rfl | hsc | ⟨o0, ho0⟩
    · exact False.elim ((hwf 0#64 o hp).1 rfl)
    · exact False.elim (by rw [(hwf p o hp).2] at hsc; cases hsc)
    · obtain ⟨o', hp', hpay, _, htag, hoth, hcs, _⟩ := hOld p o0 ho0
      rw [hp'] at hp; cases hp
      exact ⟨o0, ho0, hpay.symm, htag.symm, hoth.symm, hcs.symm⟩
  · obtain ⟨o, hp, hc⟩ := twoZoneEdge_to_child hedge
    rcases hp0 with rfl | hsc | ⟨o0, ho0⟩
    · exact False.elim ((hwf 0#64 o hp).1 rfl)
    · exact False.elim (by rw [(hwf p o hp).2] at hsc; cases hsc)
    · obtain ⟨o', hp', hpay, _⟩ := hOld p o0 ho0
      rw [hp'] at hp; cases hp; rw [hpay] at hc
      exact hnd0 p o0 ho0 c hc

theorem lkProtected_closed {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempState H0 R0 H T) :
    HeapClosed H (LkProtected H0 H T) := fun p c hp hedge =>
  hp.elim (fun h0 => Or.inl ((lkTempState_rev_H0 hs).2 p c h0 hedge))
    (fun hR => Or.inr (TwoZoneReach.step hR hedge))

theorem lkProtected_of_H0 {H0 H : LkHeapMap} {T : BitVec 64 → Nat} {p : BitVec 64}
    (h : LkLiveObjAtH H0 p) : LkProtected H0 H T p := Or.inl h

theorem lkProtected_of_T {H0 H : LkHeapMap} {T : BitVec 64 → Nat} {p : BitVec 64}
    (h : rcSupp T p) : LkProtected H0 H T p := Or.inr (TwoZoneReach.root h)

theorem lkProtected_mono_T {H0 H : LkHeapMap} {T1 T2 : BitVec 64 → Nat}
    (hle : ∀ p, T1 p ≤ T2 p) {p : BitVec 64} (hp : LkProtected H0 H T1 p) :
    LkProtected H0 H T2 p :=
  hp.elim Or.inl fun hr => Or.inr (heapReach_mono_root (fun q hq => by
    unfold rcSupp at hq ⊢; have := hle q; omega) p hr)

theorem lkProtected_live {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempState H0 R0 H T)
    {p : BitVec 64} (hp : LkProtected H0 H T p) : LkLiveObjAtH H p := by
  have hext := lkTempState_heapExt_H0 hs
  rcases hp with h0 | hR
  · rcases h0 with rfl | hsc | ⟨o0, ho0⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · obtain ⟨o, ho, _⟩ := hext.1 p o0 trivial ho0; exact Or.inr (Or.inr ⟨o, ho⟩)
  · exact (liveFootprint_reach hs.2.2.1 hs.2.2.2.1).1 p hR

theorem lkHeapLeOn_protected_trans {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H1 H2 H3 : LkHeapMap} {T : BitVec 64 → Nat}
    (hs1 : LkTempState H0 R0 H1 T)
    (h12 : LkHeapLeOn (LkProtected H0 H1 T) H1 H2)
    (h23 : LkHeapLeOn (LkProtected H0 H2 T) H2 H3) :
    LkHeapLeOn (LkProtected H0 H1 T) H1 H3 := by
  have hsub : ∀ p, LkProtected H0 H1 T p → LkProtected H0 H2 T p := fun p hp =>
    hp.elim Or.inl fun hR => by
      have hfp1 : LiveFootprint H1 (HeapReach H1 (rcSupp T)) :=
        liveFootprint_reach hs1.2.2.1 hs1.2.2.2.1
      have hleR : LkHeapLeOn (HeapReach H1 (rcSupp T)) H1 H2 :=
        LkHeapLeOn.anti (fun _ h => Or.inr h) h12
      exact Or.inr (heapReach_of_heapLeOn hfp1 hleR (fun _ hr => TwoZoneReach.root hr) p hR)
  exact LkHeapLeOn.trans h12 (LkHeapLeOn.anti hsub h23)

theorem liveLevelIn_mono_protected {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H H' : LkHeapMap} {T : BitVec 64 → Nat}
    (hs : LkTempState H0 R0 H T) (hle : LkHeapLeOn (LkProtected H0 H T) H H')
    {p : BitVec 64} {u : LkLevel} (hP : LkProtected H0 H T p) (hu : LiveLevelIn H p u) :
    LiveLevelIn H' p u :=
  liveLevelIn_mono_on hle (lkProtected_closed hs) hP hu

theorem lkTempState_to_rcInv {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempState H0 R0 H T) :
    LkRcInv H (rcAdd R0 T) ∧ (∀ p, rcSupp (rcAdd R0 T) p → LkLiveObjAtH H p) := by
  obtain ⟨⟨_, hnd0, _, _, _, ⟨addrs0, hndA0, hdomA0, hacc0⟩, hRlive0⟩,
    hwf, _, hTlive, _, addrs, hndA, hdomA, hOld, hNew⟩ := hs
  have hsub : ∀ p o0, H0 p = some o0 → ∃ o, H p = some o ∧ o.pay = o0.pay := fun p o0 hp0 =>
    let ⟨o, hp, hpay, _⟩ := hOld p o0 hp0; ⟨o, hp, hpay⟩
  have hLive : ∀ p, rcSupp (rcAdd R0 T) p → LkLiveObjAtH H p := fun p hp => by
    unfold rcSupp rcAdd at hp
    by_cases hR : 0 < R0 p
    · rcases hRlive0 p hR with rfl | hsc | ⟨o0, ho0⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨o, ho, _⟩ := hOld p o0 ho0; exact Or.inr (Or.inr ⟨o, ho⟩)
    · exact hTlive p (by unfold rcSupp; omega)
  refine ⟨⟨addrs, hndA, hdomA, fun p o hp => ?_⟩, hLive⟩
  rw [lkInDeg_split_old_new hndA0 hndA hdomA0 hdomA hsub]
  cases h0 : H0 p with
  | some o0 =>
    obtain ⟨o', hp', _, _, _, _, _, hrc'⟩ := hOld p o0 h0
    rw [hp'] at hp; cases hp
    rcases hrc' with hsk | ⟨hneSt, hle, hlt⟩
    · exact Or.inl hsk
    · rcases hacc0 p o0 h0 with hst0 | ⟨hle0, hpos0, _⟩
      · exact absurd hst0 hneSt
      · right; unfold rcAdd; exact ⟨by omega, by omega, hlt⟩
  | none =>
    have hR0 : R0 p = 0 := by
      cases h : R0 p with
      | zero => rfl
      | succ _ =>
        rcases hRlive0 p (by unfold rcSupp; omega) with rfl | hsc | ⟨o0, ho0⟩
        · exact False.elim ((hwf 0#64 o hp).1 rfl)
        · exact False.elim (by rw [(hwf p o hp).2] at hsc; cases hsc)
        · rw [h0] at ho0; cases ho0
    have hIn0 : lkInDeg H0 addrs0 p = 0 := by
      have aux : ∀ l : List (BitVec 64), lkInDeg H0 l p = 0 := fun l => by
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [lkInDeg, ih, Nat.add_zero]
          cases hx : H0 x with
          | none => rfl
          | some ox =>
            have hnot : p ∉ ox.pay.children := fun hm => by
              rcases hnd0 x ox hx p hm with rfl | hsc | ⟨o0, ho0⟩
              · exact (hwf 0#64 o hp).1 rfl
              · rw [(hwf p o hp).2] at hsc; cases hsc
              · rw [h0] at ho0; cases ho0
            exact List.count_eq_zero.mpr hnot
      exact aux addrs0
    rcases hNew p o h0 hp with hst | ⟨hle, hpos, hlt⟩
    · exact Or.inl hst
    · right; unfold rcAdd; rw [hIn0, hR0]; exact ⟨by omega, hpos, hlt⟩

theorem lkTempState_to_algInv {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} (hs : LkTempState H0 R0 H (fun _ => 0)) :
    LkAlgLevelHeapInv H R0 ∧ LkHeapExt H0 H := by
  have hext := lkTempState_heapExt_H0 hs
  obtain ⟨hrc, hRlive⟩ := lkTempState_to_rcInv hs
  rw [rcAdd_zero_right] at hrc hRlive
  obtain ⟨⟨_, _, hmpz0, hmpzB0, hcs0, _, _⟩, hwf, hnd, _, hLvl, _, _, _, hOld, _⟩ := hs
  have hmpz : LkHeapMpzWf H := fun p o a s d ls c hp hpay => by
    cases h0 : H0 p with
    | some o0 =>
      obtain ⟨o', hp', hpay', _, _, _, _, _⟩ := hOld p o0 h0
      rw [hp'] at hp; cases hp; rw [hpay'] at hpay
      exact hmpz0 p o0 a s d ls c h0 hpay
    | none =>
      rcases (hLvl p o h0 hp).2 with ⟨_, _, _, hc, _⟩ | ⟨_, _, _, _, hc, _⟩ <;>
        (rw [hc] at hpay; cases hpay)
  have hmpzB : LkHeapMpzBoundWf H := fun p o a s d ls c hp hpay => by
    cases h0 : H0 p with
    | some o0 =>
      obtain ⟨o', hp', hpay', _, _, _, _, _⟩ := hOld p o0 h0
      rw [hp'] at hp; cases hp; rw [hpay'] at hpay
      exact hmpzB0 p o0 a s d ls c h0 hpay
    | none =>
      rcases (hLvl p o h0 hp).2 with ⟨_, _, _, hc, _⟩ | ⟨_, _, _, _, hc, _⟩ <;>
        (rw [hc] at hpay; cases hpay)
  have hcs : ∀ p o, H p = some o → LkObjCsSzWf o := fun p o hp => by
    cases h0 : H0 p with
    | some o0 =>
      obtain ⟨o', hp', hpay', hcap', _, _, hcs', _⟩ := hOld p o0 h0
      rw [hp'] at hp; cases hp
      intro objs sc hpy; rw [hpay'] at hpy; rw [hcs', hcap']
      exact hcs0 p o0 h0 objs sc hpy
    | none => exact (hLvl p o h0 hp).1
  exact ⟨⟨hwf, hnd, hmpz, hmpzB, hcs, hrc, hRlive⟩, hext⟩

private theorem lkTempLvlObj_ctor_shape {H0 H : LkHeapMap} {R0 T}
    (hs : LkTempState H0 R0 H T) {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    (∃ o0, H0 p = some o0) ∨
    (tag = 1 ∧ objs.length = 1 ∧ sc.length = 8) ∨
    ((tag = 2 ∨ tag = 3) ∧ objs.length = 2 ∧ sc.length = 8) := by
  obtain ⟨_, _, _, _, hLvl, _⟩ := hs
  obtain ⟨_, _, o, ho, htg, _, hpy⟩ := liveCtor_heap_some_b hc
  cases h0 : H0 p with
  | some o0 => exact Or.inl ⟨o0, rfl⟩
  | none =>
    right
    rcases (hLvl p o h0 ho).2 with ⟨ht1, u, sc', hpy', hsl⟩ | ⟨ht23, u, v, sc', hpy', hsl⟩
    · rw [hpy] at hpy'; cases hpy'
      left; exact ⟨by rw [← htg, ht1]; decide, rfl, hsl⟩
    · rw [hpy] at hpy'; cases hpy'
      right; refine ⟨?_, rfl, hsl⟩
      rcases ht23 with h2 | h3
      · left; rw [← htg, h2]; decide
      · right; rw [← htg, h3]; decide

theorem lkTempState_liveExpr_back {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempState H0 R0 H T)
    {p : BitVec 64} {e : LkExpr} (he : LiveExprIn H p e) :
    LiveExprIn H0 p e ∨ ∃ nm, e = .fvar nm := by
  obtain ⟨hRev, hCl⟩ := lkTempState_rev_H0 hs
  have hofH0 : (∃ o0, H0 p = some o0) → LiveExprIn H0 p e := fun hp0 =>
    liveExprIn_mono_on hRev hCl (Or.inr (Or.inr hp0)) he
  cases e with
  | fvar nm => exact Or.inr ⟨nm, rfl⟩
  | bvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩
    rcases lkTempLvlObj_ctor_shape hs hc with h | ⟨ht, _, _⟩ | ⟨_, hlen, _⟩
    · exact Or.inl (hofH0 h)
    · simp at ht
    · simp at hlen
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    rcases lkTempLvlObj_ctor_shape hs hc with h | ⟨_, hlen, _⟩ | ⟨ht, _, _⟩
    · exact Or.inl (hofH0 h)
    · simp at hlen
    · simp at ht
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    rcases lkTempLvlObj_ctor_shape hs hc with h | ⟨_, hlen, _⟩ | ⟨_, hlen, _⟩
    · exact Or.inl (hofH0 h)
    · simp at hlen
    · simp at hlen
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩
    rcases lkTempLvlObj_ctor_shape hs hc with h | ⟨_, hlen, _⟩ | ⟨_, hlen, _⟩
    · exact Or.inl (hofH0 h)
    · simp at hlen
    · simp at hlen

theorem lkTempState_to_heapTcWf {M : Nat} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (htc0 : LkHeapTcWf M H0)
    (hs : LkTempState H0 R0 H T) : LkHeapTcWf M H := by
  have hs0 := hs
  obtain ⟨_, _, hnd, _, hLvl, _, _, _, hOld, _⟩ := hs
  have hmpzB : LkHeapMpzBounded H := fun p o a s d ls c hp hpay => by
    cases h0 : H0 p with
    | some o0 =>
      obtain ⟨o', hp', hpay', _, _, _, _, _⟩ := hOld p o0 h0
      rw [hp'] at hp; cases hp; rw [hpay'] at hpay
      exact htc0.1 p o0 a s d ls c h0 hpay
    | none =>
      rcases (hLvl p o h0 hp).2 with ⟨_, _, _, hc, _⟩ | ⟨_, _, _, _, hc, _⟩ <;>
        (rw [hc] at hpay; cases hpay)
  refine ⟨hmpzB, hnd, fun p e he => ?_⟩
  rcases lkTempState_liveExpr_back hs0 he with he0 | ⟨_, rfl⟩
  · exact htc0.2.2 p e he0
  · exact ⟨Nat.zero_le _, trivial⟩

theorem lkTempState_liveCInfo_back {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempState H0 R0 H T)
    {p : BitVec 64} {ci : LkConstInfo} (hci : LiveCInfoIn H p ci) :
    LiveCInfoIn H0 p ci := by
  obtain ⟨hRev, hCl⟩ := lkTempState_rev_H0 hs
  have hH0 : ∃ o0, H0 p = some o0 := by
    cases ci <;> (
      rcases hci with ⟨_, hc, _⟩
      rcases lkTempLvlObj_ctor_shape hs hc with h | ⟨_, _, hsl⟩ | ⟨_, _, hsl⟩
      · exact h
      · simp at hsl
      · simp at hsl)
  exact liveCInfoIn_mono_on hRev hCl (Or.inr (Or.inr hH0)) hci

theorem lkTempState_liveLevels_back {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempState H0 R0 H T)
    {p : BitVec 64} {ls : List LkLevel} (hls : LiveLevelsIn H p ls) :
    LiveLevelsIn H0 p ls := by
  obtain ⟨hRev, hCl⟩ := lkTempState_rev_H0 hs
  cases ls with
  | nil => exact hls
  | cons _ _ =>
    rcases hls with ⟨_, _, hc, _, _⟩
    have hH0 : ∃ o0, H0 p = some o0 := by
      rcases lkTempLvlObj_ctor_shape hs hc with h | ⟨_, _, hsl⟩ | ⟨_, _, hsl⟩
      · exact h
      · simp at hsl
      · simp at hsl
    exact liveLevelsIn_mono_on hRev hCl (Or.inr (Or.inr hH0)) ⟨_, _, hc, ‹_›, ‹_›⟩

theorem lkTempState_inc {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} {x : BitVec 64}
    (hs : LkTempState H0 R0 H T) (hx : LkLiveObjAtH H x) :
    LkTempState H0 R0 (H.incAtN x 1) (rcAdd1 T x) ∧ H ⊆_heap (H.incAtN x 1) := by
  have hle : H ⊆_heap (H.incAtN x 1) := lkHeapLe_of_incAtN H x 1
  obtain ⟨hInv0, hwf, hnd, hTlive, hLvl, addrs, hndA, hdomA, hOld, hNew⟩ := hs
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN x 1) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hin : ∀ p, lkInDegNew H0 (H.incAtN x 1) addrs p = lkInDegNew H0 H addrs p := fun p =>
    lkInDegNew_congr fun q _ _ => by
      unfold LkHeapMap.incAtN; cases hHx : H x with
      | none => rfl
      | some ox => by_cases hqx : q = x <;> simp [LkHeapMap.insert, hqx, hHx]
  refine ⟨⟨hInv0, ?_, ?_, ?_, ?_, addrs, hndA, ?_, ?_, ?_⟩, hle⟩
  · intro p o hp; unfold LkHeapMap.incAtN at hp
    cases hHx : H x with
    | none => rw [hHx] at hp; exact hwf p o hp
    | some ox =>
      rw [hHx] at hp; by_cases hpx : p = x
      · subst hpx; exact hwf p ox hHx
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact hwf p o hp
  · intro p o hp c hc; unfold LkHeapMap.incAtN at hp
    cases hHx : H x with
    | none => rw [hHx] at hp; exact hup c (hnd p o hp c hc)
    | some ox =>
      rw [hHx] at hp; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
        subst hp; exact hup c (hnd p ox hHx c hc)
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact hup c (hnd p o hp c hc)
  · intro p hp; by_cases hpx : p = x
    · subst hpx; exact hup p hx
    · exact hup p (hTlive p (by dsimp only [rcSupp, rcAdd1] at hp ⊢; simp [hpx] at hp; exact hp))
  · intro p o h0p hp; unfold LkHeapMap.incAtN at hp
    cases hHx : H x with
    | none => rw [hHx] at hp; exact hLvl p o h0p hp
    | some ox =>
      rw [hHx] at hp; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        have hlv := hLvl p ox h0p hHx; have hst := lkIncRcN_st_props_b ox.hdr
        have hfl : (lkIncRcN ox.hdr 1).tag = ox.hdr.tag ∧
            (lkIncRcN ox.hdr 1).csSz = ox.hdr.csSz := by
          rcases hNew p ox h0p hHx with hsk | ⟨_, hpos, hlt⟩
          · rw [hst.1 hsk]; exact ⟨rfl, rfl⟩
          · have hp2 := hst.2 hpos hlt; exact ⟨hp2.2.1, hp2.2.2.2⟩
        exact ⟨fun objs sc hpy => by rw [hfl.2]; exact hlv.1 objs sc hpy,
          by rw [hfl.1]; exact hlv.2⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact hLvl p o h0p hp
  · intro p; rw [← hdomA p]; unfold LkHeapMap.incAtN
    cases hHx : H x with
    | none => rfl
    | some ox => by_cases hpx : p = x <;> simp [LkHeapMap.insert, hpx, hHx]
  · intro p o0 hp0; rw [hin p]
    obtain ⟨o, hp, hpay, hcap, htag, hoth, hcs, hrc⟩ := hOld p o0 hp0
    unfold LkHeapMap.incAtN; cases hHx : H x with
    | none =>
      have hpx : p ≠ x := fun h => by rw [h, hHx] at hp; cases hp
      refine ⟨o, hp, hpay, hcap, htag, hoth, hcs,
        hrc.imp id fun ⟨hne, hle1, hlt1⟩ => ⟨hne, by unfold rcAdd1; simp [hpx]; exact hle1, hlt1⟩⟩
    | some ox =>
      by_cases hpx : p = x
      · subst hpx; rw [hp] at hHx; cases hHx
        have hst := lkIncRcN_st_props_b o.hdr
        rcases hrc with hsk | ⟨hne, hle1, hlt1⟩
        · refine ⟨{ o with hdr := lkIncRcN o.hdr 1 }, by simp [LkHeapMap.insert], hpay, hcap,
            by rw [hst.1 hsk]; exact htag, by rw [hst.1 hsk]; exact hoth,
            by rw [hst.1 hsk]; exact hcs, Or.inl (by rw [hst.1 hsk]; exact hsk)⟩
        · have hpos0 : 0 < o0.hdr.rc.toNat := by
            obtain ⟨_, _, _, _, _, ⟨_, _, _, hacc0⟩, _⟩ := hInv0
            rcases hacc0 p o0 hp0 with hsk0 | ⟨_, hp0', _⟩
            · exact absurd hsk0 hne
            · exact hp0'
          have hp2 := hst.2 (by omega) hlt1
          refine ⟨{ o with hdr := lkIncRcN o.hdr 1 }, by simp [LkHeapMap.insert], hpay, hcap,
            by rw [hp2.2.1]; exact htag, by rw [hp2.2.2.1]; exact hoth,
            by rw [hp2.2.2.2]; exact hcs, ?_⟩
          rcases hp2.1 with hsk' | ⟨heq', hlt'⟩
          · exact Or.inl hsk'
          · right; dsimp only [rcAdd1]; simp; exact ⟨hne, by omega, hlt'⟩
      · refine ⟨o, by simp [LkHeapMap.insert, hpx, hp], hpay, hcap, htag, hoth, hcs,
          hrc.imp id fun ⟨hne, hle1, hlt1⟩ => ⟨hne,
            by dsimp only [rcAdd1]; simp [hpx]; exact hle1, hlt1⟩⟩
  · intro p o h0p hp; rw [hin p]; unfold LkHeapMap.incAtN at hp
    cases hHx : H x with
    | none =>
      rw [hHx] at hp; dsimp only at hp
      have hpx : p ≠ x := fun h => by rw [h, hHx] at hp; cases hp
      exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ =>
        ⟨by unfold rcAdd1; simp [hpx]; exact hle1, hpos1, hlt1⟩
    | some ox =>
      rw [hHx] at hp; dsimp only at hp; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        have hst := lkIncRcN_st_props_b ox.hdr
        rcases hNew p ox h0p hHx with hsk | ⟨hle1, hpos1, hlt1⟩
        · exact Or.inl (by rw [hst.1 hsk]; exact hsk)
        · have hp2 := hst.2 hpos1 hlt1
          rcases hp2.1 with hsk' | ⟨heq', hlt'⟩
          · exact Or.inl hsk'
          · right; unfold rcAdd1; simp; exact ⟨by omega, by omega, hlt'⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp
        exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ =>
          ⟨by unfold rcAdd1; simp [hpx]; exact hle1, hpos1, hlt1⟩

theorem lkTempState_alloc_steal {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T_rest : BitVec 64 → Nat} {p : BitVec 64} {eo : LkHeapObj}
    (hs : LkTempState H0 R0 H (rcAdd T_rest (rcList eo.pay.children)))
    (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false) (hfresh : H p = none)
    (hrc1 : eo.hdr.rc = 1#32) (hlvl : LkTempLvlObj eo) :
    LkTempState H0 R0 (H.insert p eo) (rcAdd1 T_rest p) ∧ H ⊆_heap (H.insert p eo) := by
  have hle : H ⊆_heap (H.insert p eo) := lkHeapLe_of_alloc hfresh
  obtain ⟨hInv0, hwf, hnd, hTlive, hLvl, addrs, hndA, hdomA, hOld, hNew⟩ := hs
  have hH0p : H0 p = none := by
    cases h0 : H0 p with
    | none => rfl
    | some o0 => obtain ⟨o, ho, _⟩ := hOld p o0 h0; rw [hfresh] at ho; cases ho
  have hpNotA : p ∉ addrs := fun h => by
    obtain ⟨o, ho⟩ := (hdomA p).mpr h; rw [hfresh] at ho; cases ho
  have hTrestP : T_rest p = 0 := by
    cases h : T_rest p with
    | zero => rfl
    | succ _ =>
      rcases hTlive p (by unfold rcSupp rcAdd; omega) with rfl | hsc | ⟨o, ho⟩
      · exact False.elim (hp0 rfl)
      · rw [hpns] at hsc; cases hsc
      · rw [hfresh] at ho; cases ho
  have hChLive : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c := fun c hc =>
    hTlive c (by
      dsimp only [rcSupp, rcAdd, rcList]
      have hpos : 0 < eo.pay.children.count c := by simpa [List.count_pos_iff] using hc
      omega)
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hinNew : ∀ q, lkInDegNew H0 (H.insert p eo) (p :: addrs) q =
      eo.pay.children.count q + lkInDegNew H0 H addrs q := fun q => by
    simp only [lkInDegNew, hH0p, Option.isNone_none, ↓reduceIte, LkHeapMap.insert]
    congr 1; refine lkInDegNew_congr fun x hx _ => ?_
    have hxp : x ≠ p := fun heq => hpNotA (heq ▸ hx)
    simp [LkHeapMap.insert, hxp]
  refine ⟨⟨hInv0, lkHeapWf_insert_fresh_b hwf hp0 hpns,
    lkHeapNoDanglingH_insert_fresh_b hnd hfresh hChLive, ?_, ?_,
    p :: addrs, List.nodup_cons.mpr ⟨hpNotA, hndA⟩, ?_, ?_, ?_⟩, hle⟩
  · intro q hq; unfold rcSupp rcAdd1 at hq
    by_cases hqp : q = p
    · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
    · rw [ite_eq_right hqp, Nat.add_zero] at hq
      exact hup q (hTlive q (by unfold rcSupp rcAdd; omega))
  · intro q o h0q hq; by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact hlvl
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hLvl q o h0q hq
  · intro q; by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.insert]
    · simp [LkHeapMap.insert, hqp, hdomA q]
  · intro q o0 hq0
    have hqp : q ≠ p := fun heq => by rw [heq, hH0p] at hq0; cases hq0
    obtain ⟨o, ho, hpay, hcap, htag, hoth, hcs, hrc⟩ := hOld q o0 hq0
    refine ⟨o, by simp [LkHeapMap.insert, hqp, ho], hpay, hcap, htag, hoth, hcs, ?_⟩
    rw [hinNew q]
    exact hrc.imp id fun ⟨hne, hle1, hlt1⟩ => by
      dsimp only [rcAdd, rcList] at hle1; dsimp only [rcAdd1]; simp [hqp]
      exact ⟨hne, by omega, hlt1⟩
  · intro q o h0q hq; rw [hinNew q]; by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      have hpNotCh : q ∉ eo.pay.children := fun hm => by
        rcases hChLive q hm with rfl | hsc | ⟨op, hop⟩
        · exact hp0 rfl
        · rw [hpns] at hsc; cases hsc
        · rw [hfresh] at hop; cases hop
      have hin0 : lkInDegNew H0 H addrs q = 0 := by
        have aux : ∀ l : List (BitVec 64), lkInDegNew H0 H l q = 0 := fun l => by
          induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [lkInDegNew, ih, Nat.add_zero]
            cases hx0 : H0 x with
            | some _ => simp
            | none =>
              simp only [Option.isNone_none, ↓reduceIte]
              cases hx : H x with
              | none => rfl
              | some ox =>
                have hnot : q ∉ ox.pay.children := fun hm => by
                  rcases hnd x ox hx q hm with rfl | hsc | ⟨op, hop⟩
                  · exact hp0 rfl
                  · rw [hpns] at hsc; cases hsc
                  · rw [hfresh] at hop; cases hop
                exact List.count_eq_zero.mpr hnot
        exact aux addrs
      right; dsimp only [rcAdd1]; rw [List.count_eq_zero.mpr hpNotCh, hin0, hTrestP, hrc1]
      simp
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      exact (hNew q o h0q hq).imp id fun ⟨hle1, hpos1, hlt1⟩ => by
        dsimp only [rcAdd, rcList] at hle1; dsimp only [rcAdd1]; simp [hqp]
        exact ⟨by omega, hpos1, hlt1⟩

private def LkTempWorklistOk (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (budget : Nat)
    (H_init H_curr : LkHeapMap) (Q : List (BitVec 64)) (H_queued : LkHeapMap)
    (pending : List (BitVec 64)) (T_rest : BitVec 64 → Nat) : Prop :=
  LkAlgLevelHeapInv H0 R0 ∧
  LkHeapWf H_curr ∧ LkHeapNoDanglingH H_curr ∧
  (∀ p, rcSupp T_rest p → LkLiveObjAtH H_curr p) ∧
  (∀ p o, H0 p = none → H_curr p = some o → LkTempLvlObj o) ∧
  LkHeapLeOn (LkProtected H0 H_init T_rest) H_init H_curr ∧
  (∀ p, LkProtected H0 H_init T_rest p → LkProtected H0 H_curr T_rest p) ∧
  Q.Nodup ∧ (∀ p, (∃ o, H_queued p = some o) ↔ p ∈ Q) ∧
  (∀ p, H_curr p = none ∨ H_queued p = none) ∧
  (∀ p o, H_queued p = some o → H0 p = none ∧ ∀ c ∈ o.pay.children, LkLiveObjAtH H_curr c) ∧
  (∀ c ∈ pending, LkLiveObjAtH H_curr c) ∧
  ∃ addrs : List (BitVec 64),
    addrs.Nodup ∧ (∀ p, (∃ o, H_curr p = some o) ↔ p ∈ addrs) ∧
    (addrs.filter (fun p => (H0 p).isNone)).length + Q.length ≤ budget ∧
    (∀ p o0, H0 p = some o0 →
      ∃ o, H_curr p = some o ∧
        o.pay = o0.pay ∧ o.cap = o0.cap ∧ o.hdr.tag = o0.hdr.tag ∧
        o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz ∧
        (o.hdr.rc = lkRcStuckSt ∨
          (o0.hdr.rc ≠ lkRcStuckSt ∧
            o0.hdr.rc.toNat + lkInDegNew H0 H_curr addrs p +
              lkInDegNew H0 H_queued Q p + pending.count p + T_rest p ≤ o.hdr.rc.toNat ∧
            o.hdr.rc.toNat < 2 ^ 31))) ∧
    (∀ p o, H0 p = none → H_curr p = some o →
      o.hdr.rc = lkRcStuckSt ∨
        (lkInDegNew H0 H_curr addrs p + lkInDegNew H0 H_queued Q p +
          pending.count p + T_rest p ≤ o.hdr.rc.toNat ∧
          0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 2 ^ 31))

private theorem lkTempWorklist_to_state {H0 R0 budget H_init H_curr T_rest}
    (hwl : LkTempWorklistOk H0 R0 budget H_init H_curr [] LkHeapMap.empty [] T_rest) :
    LkTempState H0 R0 H_curr T_rest ∧ LkHeapLeOn (LkProtected H0 H_init T_rest) H_init H_curr := by
  obtain ⟨h0, hwf, hnd, hTl, hLvl, hleP, _, _, _, _, _, _, addrs, hndA, hdomA, _, hOld, hNew⟩ := hwl
  refine ⟨⟨h0, hwf, hnd, hTl, hLvl, addrs, hndA, hdomA, fun p o0 hp0 => ?_, fun p o h0p hp => ?_⟩,
    hleP⟩
  · obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld p o0 hp0
    refine ⟨o, hp, a1, a2, a3, a4, a5, hrc.imp id fun ⟨hne, hle, hlt⟩ => ?_⟩
    simp [lkInDegNew] at hle; exact ⟨hne, hle, hlt⟩
  · exact (hNew p o h0p hp).imp id fun ⟨hle, hpos, hlt⟩ => by
      simp [lkInDegNew] at hle; exact ⟨hle, hpos, hlt⟩

private theorem list_filter_erase_len_b {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} (p : α → Bool) (hnd : xs.Nodup) (hmem : a ∈ xs) (hp : p a = true) :
    ((xs.erase a).filter p).length + 1 = (xs.filter p).length := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨_, hnd'⟩
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head, hp]
    · have hmem' : a ∈ xs := (List.mem_cons.mp hmem).elim (fun h => absurd h.symm hxa) id
      simp only [List.erase_cons, beq_eq_false_iff_ne.mpr hxa, Bool.false_eq_true, ↓reduceIte,
        List.filter_cons]
      cases p x <;> simp [ih hnd' hmem']

/-- Shared in-place header-update helper for `LkTempWorklistOk` (covers both non-free `lkDecRc1`
and OOM sticky-freeze `lkRcStuckSt`). -/
private theorem lkTempWorklist_upd_hdr {H0 R0 budget H_init H_curr Q H_queued c cs T_rest}
    {oc : LkHeapObj} {hdr' : LeanObjHdr}
    (hwl : LkTempWorklistOk H0 R0 budget H_init H_curr Q H_queued (c :: cs) T_rest)
    (hHc : H_curr c = some oc)
    (hfl : hdr'.tag = oc.hdr.tag ∧ hdr'.other = oc.hdr.other ∧ hdr'.csSz = oc.hdr.csSz)
    (hOldC : ∀ o0, H0 c = some o0 →
      (oc.hdr.rc = lkRcStuckSt ∨
        (o0.hdr.rc ≠ lkRcStuckSt ∧
          ∀ k, o0.hdr.rc.toNat + k + 1 ≤ oc.hdr.rc.toNat → oc.hdr.rc.toNat < 2 ^ 31 →
            hdr'.rc = lkRcStuckSt ∨ (o0.hdr.rc.toNat + k ≤ hdr'.rc.toNat ∧
              hdr'.rc.toNat < 2 ^ 31))) ∧
      (oc.hdr.rc = lkRcStuckSt → hdr'.rc = lkRcStuckSt))
    (hNewC : H0 c = none →
      (oc.hdr.rc = lkRcStuckSt → hdr'.rc = lkRcStuckSt) ∧
      (∀ k, k + 1 ≤ oc.hdr.rc.toNat → oc.hdr.rc.toNat < 2 ^ 31 →
        hdr'.rc = lkRcStuckSt ∨ (k ≤ hdr'.rc.toNat ∧ 0 < hdr'.rc.toNat ∧ hdr'.rc.toNat < 2 ^ 31))) :
    LkTempWorklistOk H0 R0 budget H_init (H_curr.insert c { oc with hdr := hdr' }) Q H_queued
      cs T_rest := by
  obtain ⟨hInv0, hwf, hnd, hTl, hLvl, hleP, hSubP, hqnd, hdomQ, hdisj, hQwf, hPend,
    addrs, hndA, hdomA, hBud, hOld, hNew⟩ := hwl
  let oc' : LkHeapObj := { oc with hdr := hdr' }
  have hleC : H_curr ⊆_heap (H_curr.insert c oc') := fun p o _ hp => by
    by_cases hpc : p = c
    · subst hpc; rw [hHc] at hp; cases hp
      exact ⟨oc', by simp [LkHeapMap.insert], rfl, hfl.1, hfl.2.1, hfl.2.2⟩
    · exact ⟨o, by simp [LkHeapMap.insert, hpc, hp], rfl, rfl, rfl, rfl⟩
  have hup : ∀ q, LkLiveObjAtH H_curr q → LkLiveObjAtH (H_curr.insert c oc') q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hleC q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hinEq : ∀ q, lkInDegNew H0 (H_curr.insert c oc') addrs q = lkInDegNew H0 H_curr addrs q :=
    fun q => lkInDegNew_congr fun x _ _ => by by_cases hxc : x = c <;> simp [LkHeapMap.insert,
      hxc, hHc, oc']
  have hSubP' : ∀ p, LkProtected H0 H_init T_rest p →
      LkProtected H0 (H_curr.insert c oc') T_rest p := fun p hp =>
    (hSubP p hp).elim Or.inl fun hR =>
      Or.inr (heapReach_of_heapLeOn (liveFootprint_reach hnd hTl) hleC.to_on
        (fun _ hr => TwoZoneReach.root hr) p hR)
  refine ⟨hInv0, ?_, ?_, fun p hp => hup p (hTl p hp), ?_,
    LkHeapLeOn.trans hleP hleC.to_on, hSubP', hqnd, hdomQ, ?_,
    fun p o hp => ⟨(hQwf p o hp).1, fun ch hch => hup ch ((hQwf p o hp).2 ch hch)⟩,
    fun x hx => hup x (hPend x (List.mem_cons_of_mem _ hx)), addrs, hndA, ?_, hBud, ?_, ?_⟩
  · intro p o hp; by_cases hpc : p = c
    · subst hpc; exact hwf p oc hHc
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hwf p o hp
  · intro p o hp ch hch; by_cases hpc : p = c
    · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      exact hup ch (hnd p oc hHc ch hch)
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hup ch (hnd p o hp ch hch)
  · intro p o h0p hp; by_cases hpc : p = c
    · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      have hlv := hLvl p oc h0p hHc
      exact ⟨fun objs sc hpy => by dsimp only [oc']; rw [hfl.2.2]; exact hlv.1 objs sc hpy,
        by dsimp only [oc']; rw [hfl.1]; exact hlv.2⟩
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hLvl p o h0p hp
  · intro p; by_cases hpc : p = c
    · subst hpc; exact (hdisj p).elim (fun h => by rw [h] at hHc; cases hHc) Or.inr
    · simpa [LkHeapMap.insert, hpc] using hdisj p
  · intro p; rw [← hdomA p]; by_cases hpc : p = c <;> simp [LkHeapMap.insert, hpc, hHc]
  · intro p o0 hp0; rw [hinEq p]
    obtain ⟨o, hp, hpay, hcap, htag, hoth, hcs, hrc⟩ := hOld p o0 hp0
    by_cases hpc : p = c
    · subst hpc; rw [hHc] at hp; cases hp
      refine ⟨oc', by simp [LkHeapMap.insert, oc'], hpay, hcap,
        by dsimp only [oc']; rw [hfl.1]; exact htag,
        by dsimp only [oc']; rw [hfl.2.1]; exact hoth,
        by dsimp only [oc']; rw [hfl.2.2]; exact hcs, ?_⟩
      obtain ⟨hO1, hO2⟩ := hOldC o0 hp0
      rcases hrc with hsk | ⟨hne, hle1, hlt1⟩
      · exact Or.inl (hO2 hsk)
      · rcases hO1 with hsk | ⟨_, hstep⟩
        · exact Or.inl (hO2 hsk)
        · simp only [List.count_cons_self] at hle1
          exact (hstep (lkInDegNew H0 H_curr addrs p + lkInDegNew H0 H_queued Q p +
            cs.count p + T_rest p) (by omega) hlt1).imp id fun ⟨hl, hu⟩ =>
            ⟨hne, by dsimp only [oc']; omega, hu⟩
    · refine ⟨o, by simp [LkHeapMap.insert, hpc, hp], hpay, hcap, htag, hoth, hcs,
        hrc.imp id fun ⟨hne, hle1, hlt1⟩ => by
          simp only [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpc)] at hle1
          exact ⟨hne, hle1, hlt1⟩⟩
  · intro p o h0p hp; rw [hinEq p]; by_cases hpc : p = c
    · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      obtain ⟨hN1, hN2⟩ := hNewC h0p
      rcases hNew p oc h0p hHc with hsk | ⟨hle1, _, hlt1⟩
      · exact Or.inl (hN1 hsk)
      · simp only [List.count_cons_self] at hle1
        exact hN2 (lkInDegNew H0 H_curr addrs p + lkInDegNew H0 H_queued Q p +
          cs.count p + T_rest p) (by omega) hlt1
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp
      exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ => by
        simp only [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpc)] at hle1
        exact ⟨hle1, hpos1, hlt1⟩

private theorem lkTempWorklist_child_step {H0 R0 budget H_init H_curr Q H_queued c cs T_rest}
    {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hwl : LkTempWorklistOk H0 R0 budget H_init H_curr Q H_queued (c :: cs) T_rest)
    (hCont : ∀ H1 Q1 Hq1, LkTempWorklistOk H0 R0 budget H_init H1 Q1 Hq1 cs T_rest → P H1 Q1 Hq1) :
    LkDecChildOomPost H_curr H_queued LkPersistMap.empty Q c P := by
  obtain ⟨hInv0, hwf, hnd, hTl, hLvl, hleP, hSubP, hqnd, hdomQ, hdisj, hQwf, hPend,
    addrs, hndA, hdomA, hBud, hOld, hNew⟩ := hwl
  have hwl0 : LkTempWorklistOk H0 R0 budget H_init H_curr Q H_queued (c :: cs) T_rest :=
    ⟨hInv0, hwf, hnd, hTl, hLvl, hleP, hSubP, hqnd, hdomQ, hdisj, hQwf, hPend,
      addrs, hndA, hdomA, hBud, hOld, hNew⟩
  rcases hPend c List.mem_cons_self with rfl | hsc | ⟨oc, hHc⟩
  · unfold LkDecChildOomPost; rw [ite_eq_left (Or.inl rfl)]
    refine hCont H_curr Q H_queued ⟨hInv0, hwf, hnd, hTl, hLvl, hleP, hSubP, hqnd, hdomQ, hdisj,
      hQwf, fun x hx => hPend x (List.mem_cons_of_mem _ hx), addrs, hndA, hdomA, hBud,
      fun p o0 hp0 => ?_, fun p o h0p hp => ?_⟩
    · obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld p o0 hp0
      have hp0' := (hwf p o hp).1
      exact ⟨o, hp, a1, a2, a3, a4, a5, hrc.imp id fun ⟨hne, hle, hlt⟩ => by
        simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hp0')] at hle
        exact ⟨hne, hle, hlt⟩⟩
    · exact (hNew p o h0p hp).imp id fun ⟨hle, hpos, hlt⟩ => by
        have hp0' := (hwf p o hp).1
        simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hp0')] at hle
        exact ⟨hle, hpos, hlt⟩
  · unfold LkDecChildOomPost; rw [ite_eq_left (Or.inr hsc)]
    refine hCont H_curr Q H_queued ⟨hInv0, hwf, hnd, hTl, hLvl, hleP, hSubP, hqnd, hdomQ, hdisj,
      hQwf, fun x hx => hPend x (List.mem_cons_of_mem _ hx), addrs, hndA, hdomA, hBud,
      fun p o0 hp0 => ?_, fun p o h0p hp => ?_⟩
    · obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld p o0 hp0
      have hpc : p ≠ c := fun h => by subst h; rw [(hwf p o hp).2] at hsc; cases hsc
      exact ⟨o, hp, a1, a2, a3, a4, a5, hrc.imp id fun ⟨hne, hle, hlt⟩ => by
        simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpc)] at hle; exact ⟨hne, hle, hlt⟩⟩
    · exact (hNew p o h0p hp).imp id fun ⟨hle, hpos, hlt⟩ => by
        have hpc : p ≠ c := fun h => by subst h; rw [(hwf p o hp).2] at hsc; cases hsc
        simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpc)] at hle; exact ⟨hle, hpos, hlt⟩
  · have hc0 : c ≠ 0#64 := (hwf c oc hHc).1
    have hcns : isTaggedScalar c = false := (hwf c oc hHc).2
    have hnskip : ¬ (c = 0#64 ∨ isTaggedScalar c = true) := fun h =>
      h.elim hc0 (fun hs => by rw [hcns] at hs; cases hs)
    unfold LkDecChildOomPost
    rw [ite_eq_right hnskip, show LkPersistMap.empty c = none from rfl, hHc]
    dsimp only
    have hstC := lkDecRc1_st_props_b oc.hdr
    by_cases hlast : lkRcIsLastRef oc.hdr.rc = true
    · rw [ite_eq_left hlast]
      have hH0c : H0 c = none := by
        cases h0c : H0 c with
        | none => rfl
        | some oc0 =>
          obtain ⟨o', ho', _, _, _, _, _, hrc'⟩ := hOld c oc0 h0c
          rw [ho'] at hHc; cases hHc
          rcases hrc' with hsk | ⟨hne, hle1, hlt1⟩
          · rw [(hstC.1 hsk).2] at hlast; cases hlast
          · have hpos0 : 0 < oc0.hdr.rc.toNat := by
              obtain ⟨_, _, _, _, _, ⟨_, _, _, hacc0⟩, _⟩ := hInv0
              rcases hacc0 c oc0 h0c with hsk0 | ⟨_, hp0', _⟩
              · exact absurd hsk0 hne
              · exact hp0'
            have hrc1 := (hstC.2 (by omega) hlt1).1.mp hlast
            simp only [List.count_cons_self] at hle1; omega
      have hZero : lkInDegNew H0 H_curr addrs c = 0 ∧ lkInDegNew H0 H_queued Q c = 0 ∧
          cs.count c = 0 ∧ T_rest c = 0 := by
        rcases hNew c oc hH0c hHc with hsk | ⟨hle1, hpos1, hlt1⟩
        · rw [(hstC.1 hsk).2] at hlast; cases hlast
        · have hrc1 := (hstC.2 hpos1 hlt1).1.mp hlast
          simp only [List.count_cons_self] at hle1
          exact ⟨by omega, by omega, by omega, by omega⟩
      have hcNotCs : c ∉ cs := List.count_eq_zero.mp hZero.2.2.1
      have hcNotQ : c ∉ Q := fun h => by
        obtain ⟨oq, hoq⟩ := (hdomQ c).mpr h
        exact (hdisj c).elim (fun h1 => by rw [h1] at hHc; cases hHc)
          (fun h2 => by rw [h2] at hoq; cases hoq)
      have hcNotChCurr : ∀ q o, H_curr q = some o → c ∉ o.pay.children := fun q o hq => by
        cases h0q : H0 q with
        | some o0 =>
          obtain ⟨o', ho', hpay', _⟩ := hOld q o0 h0q; rw [ho'] at hq; cases hq; rw [hpay']
          intro hm
          rcases hInv0.2.1 q o0 h0q c hm with rfl | hsc | ⟨oc0, hoc0⟩
          · exact hc0 rfl
          · rw [hcns] at hsc; cases hsc
          · rw [hH0c] at hoc0; cases hoc0
        | none => exact lkInDegNew_eq_zero_forall hZero.1 q ((hdomA q).mp ⟨o, hq⟩) h0q o hq
      have hcNotChQ : ∀ q o, H_queued q = some o → c ∉ o.pay.children := fun q o hq =>
        lkInDegNew_eq_zero_forall hZero.2.1 q ((hdomQ q).mp ⟨o, hq⟩) (hQwf q o hq).1 o hq
      have hNotProt : ¬ LkProtected H0 H_curr T_rest c := by
        intro hp; rcases hp with h0 | hR
        · rcases h0 with rfl | hsc | ⟨oc0, hoc0⟩
          · exact hc0 rfl
          · rw [hcns] at hsc; cases hsc
          · rw [hH0c] at hoc0; cases hoc0
        · cases hR with
          | root hr => unfold rcSupp at hr; omega
          | step _ hedge =>
            obtain ⟨o', ho', hch⟩ := twoZoneEdge_to_child hedge
            exact hcNotChCurr _ o' ho' hch
      have hliveErase : ∀ q, q ≠ c → LkLiveObjAtH H_curr q → LkLiveObjAtH (H_curr.erase c) q :=
        fun q hqc hq => hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          Or.inr (Or.inr ⟨oq, by simp [LkHeapMap.erase, hqc, hoq]⟩)
      have hleErase : LkHeapLeOn (LkProtected H0 H_curr T_rest) H_curr (H_curr.erase c) :=
        fun q o hqP hq => by
          have hqc : q ≠ c := fun h => hNotProt (h ▸ hqP)
          exact ⟨o, by simp [LkHeapMap.erase, hqc, hq], rfl, rfl, rfl, rfl⟩
      have hSubErase : ∀ p, LkProtected H0 H_init T_rest p →
          LkProtected H0 (H_curr.erase c) T_rest p := fun p hp =>
        (hSubP p hp).elim Or.inl fun hR =>
          Or.inr (heapReach_of_heapLeOn (liveFootprint_reach hnd hTl)
            (LkHeapLeOn.anti (fun _ h => Or.inr h) hleErase)
            (fun _ hr => TwoZoneReach.root hr) p hR)
      constructor
      · have hcMemA : c ∈ addrs := (hdomA c).mp ⟨oc, hHc⟩
        have hQnd' : (Q ++ [c]).Nodup :=
          List.nodup_append.mpr ⟨hqnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
            fun a ha b hb heq => hcNotQ (by simp at hb; subst hb; rwa [← heq])⟩
        have hinQ' : ∀ p, lkInDegNew H0 (H_queued.insert c oc) (Q ++ [c]) p =
            lkInDegNew H0 H_queued Q p + oc.pay.children.count p := fun p => by
          have haux : ∀ l : List (BitVec 64), c ∉ l →
              lkInDegNew H0 (H_queued.insert c oc) (l ++ [c]) p =
                lkInDegNew H0 H_queued l p + oc.pay.children.count p := fun l hnl => by
            induction l with
            | nil => simp [lkInDegNew, hH0c, LkHeapMap.insert]
            | cons x xs ih =>
              have hxc : x ≠ c := fun h => hnl (h ▸ List.mem_cons_self)
              have hnl' : c ∉ xs := fun h => hnl (List.mem_cons_of_mem _ h)
              simp only [List.cons_append, lkInDegNew, ih hnl', LkHeapMap.insert, hxc, ↓reduceIte]
              omega
          exact haux Q hcNotQ
        have hinCurr' : ∀ p, lkInDegNew H0 H_curr addrs p =
            oc.pay.children.count p + lkInDegNew H0 (H_curr.erase c) (addrs.erase c) p :=
              fun p => by
          rw [lkInDegNew_erase hndA hcMemA]
          simp only [hH0c, Option.isNone_none, ↓reduceIte, hHc]
          congr 1; refine lkInDegNew_congr fun x hx _ => ?_
          have hxc : x ≠ c := fun h => hndA.not_mem_erase (h ▸ hx)
          simp [LkHeapMap.erase, hxc]
        have hBud' : ((addrs.erase c).filter (fun p => (H0 p).isNone)).length +
            (Q ++ [c]).length ≤ budget := by
          have hfl := list_filter_erase_len_b (fun p => (H0 p).isNone) hndA hcMemA (by simp [hH0c])
          simp only [List.length_append, List.length_singleton]; omega
        refine hCont (H_curr.erase c) (Q ++ [c]) (H_queued.insert c oc)
          ⟨hInv0, ?_, ?_, ?_, ?_,
            LkHeapLeOn.trans hleP (LkHeapLeOn.anti hSubP hleErase), hSubErase,
            hQnd', ?_, ?_, ?_, ?_, addrs.erase c, hndA.erase c, ?_, hBud', ?_, ?_⟩
        · intro p o hp; by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hp; exact hwf p o hp
        · intro p o hp ch hch; by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hp
            exact hliveErase ch (fun h => hcNotChCurr p o hp (h ▸ hch)) (hnd p o hp ch hch)
        · intro p hp
          exact hliveErase p (fun h => by subst h; unfold rcSupp at hp; omega) (hTl p hp)
        · intro p o h0p hp; by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hp; exact hLvl p o h0p hp
        · intro p; by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.insert]
          · simp [LkHeapMap.insert, hpc, hdomQ p]
        · intro p; by_cases hpc : p = c
          · subst hpc; left; simp [LkHeapMap.erase]
          · simpa [LkHeapMap.erase, LkHeapMap.insert, hpc] using hdisj p
        · intro p o hp; by_cases hpc : p = c
          · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
            exact ⟨hH0c, fun ch hch =>
              hliveErase ch (fun h => hcNotChCurr p oc hHc (h ▸ hch)) (hnd p oc hHc ch hch)⟩
          · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp
            exact ⟨(hQwf p o hp).1, fun ch hch =>
              hliveErase ch (fun h => hcNotChQ p o hp (h ▸ hch)) ((hQwf p o hp).2 ch hch)⟩
        · intro x hx
          exact hliveErase x (fun h => hcNotCs (h ▸ hx)) (hPend x (List.mem_cons_of_mem _ hx))
        · intro p; by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.erase, hndA.not_mem_erase]
          · rw [List.mem_erase_of_ne hpc, ← hdomA p]; simp [LkHeapMap.erase, hpc]
        · intro p o0 hp0
          have hpc : p ≠ c := fun h => by rw [h, hH0c] at hp0; cases hp0
          obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld p o0 hp0
          refine ⟨o, by simp [LkHeapMap.erase, hpc, hp], a1, a2, a3, a4, a5, ?_⟩
          rw [hinQ' p]; have hcS := hinCurr' p
          exact hrc.imp id fun ⟨hne, hle1, hlt1⟩ => by
            simp only [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpc)] at hle1
            exact ⟨hne, by omega, hlt1⟩
        · intro p o h0p hp; by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hp
            rw [hinQ' p]; have hcS := hinCurr' p
            exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ => by
              simp only [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpc)] at hle1
              exact ⟨by omega, hpos1, hlt1⟩
      · exact hCont (H_curr.insert c { oc with hdr := { oc.hdr with rc :=
        lkRcStuckSt } }) Q H_queued
          (lkTempWorklist_upd_hdr hwl0 hHc ⟨rfl, rfl, rfl⟩
            (fun o0 h0 => by rw [hH0c] at h0; cases h0)
            (fun _ => ⟨fun _ => rfl, fun _ _ _ => Or.inl rfl⟩))
    · have hnf : lkRcIsLastRef oc.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      rw [ite_eq_right hlast]
      have hdecEq : H_curr.decSharedAt c = H_curr.insert c { oc with hdr := lkDecRc1 oc.hdr } := by
        unfold LkHeapMap.decSharedAt; rw [hHc]
      rw [hdecEq]
      have hflC : (lkDecRc1 oc.hdr).tag = oc.hdr.tag ∧ (lkDecRc1 oc.hdr).other = oc.hdr.other ∧
          (lkDecRc1 oc.hdr).csSz = oc.hdr.csSz := by
        cases h0c : H0 c with
        | some oc0 =>
          obtain ⟨o', ho', _, _, _, _, _, hrc'⟩ := hOld c oc0 h0c; rw [ho'] at hHc; cases hHc
          rcases hrc' with hsk | ⟨hne, hle1, hlt1⟩
          · rw [(hstC.1 hsk).1]; exact ⟨rfl, rfl, rfl⟩
          · have hpos0 : 0 < oc0.hdr.rc.toNat := by
              obtain ⟨_, _, _, _, _, ⟨_, _, _, hacc0⟩, _⟩ := hInv0
              rcases hacc0 c oc0 h0c with hsk0 | ⟨_, hp0', _⟩
              · exact absurd hsk0 hne
              · exact hp0'
            have hd := (hstC.2 (by omega) hlt1).2 hnf
            exact ⟨hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩
        | none =>
          rcases hNew c oc h0c hHc with hsk | ⟨_, hpos1, hlt1⟩
          · rw [(hstC.1 hsk).1]; exact ⟨rfl, rfl, rfl⟩
          · have hd := (hstC.2 hpos1 hlt1).2 hnf
            exact ⟨hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩
      refine hCont _ Q H_queued (lkTempWorklist_upd_hdr hwl0 hHc hflC (fun o0 h0 => ?_) fun _ => ?_)
      · refine ⟨?_, fun hsk => by rw [(hstC.1 hsk).1]; exact hsk⟩
        obtain ⟨o', ho', _, _, _, _, _, hrc'⟩ := hOld c o0 h0; rw [ho'] at hHc; cases hHc
        rcases hrc' with hsk | ⟨hne, _, _⟩
        · exact Or.inl hsk
        · right; refine ⟨hne, fun k hle1 hlt1 => ?_⟩
          have hpos0 : 0 < o0.hdr.rc.toNat := by
            obtain ⟨_, _, _, _, _, ⟨_, _, _, hacc0⟩, _⟩ := hInv0
            rcases hacc0 c o0 h0 with hsk0 | ⟨_, hp0', _⟩
            · exact absurd hsk0 hne
            · exact hp0'
          have hd := (hstC.2 (by omega) hlt1).2 hnf
          exact Or.inr ⟨by rw [hd.1]; omega, hd.2.2.1⟩
      · exact ⟨fun hsk => by rw [(hstC.1 hsk).1]; exact hsk, fun k hle1 hlt1 =>
          let hd := (hstC.2 (by omega) hlt1).2 hnf
          Or.inr ⟨by rw [hd.1]; omega, hd.2.1, hd.2.2.1⟩⟩

private theorem lkTempWorklist_children_step {H0 R0 budget H_init}
    {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop} :
    ∀ (cs : List (BitVec 64)) (H_curr : LkHeapMap) (Q : List (BitVec 64)) (H_queued : LkHeapMap)
      (T_rest : BitVec 64 → Nat),
      LkTempWorklistOk H0 R0 budget H_init H_curr Q H_queued cs T_rest →
      (∀ H1 Q1 Hq1, LkTempWorklistOk H0 R0 budget H_init H1 Q1 Hq1 [] T_rest → P H1 Q1 Hq1) →
      LkDecChildrenOomPost LkPersistMap.empty H_curr Q H_queued cs P
  | [], H_curr, Q, H_queued, _, hwl, hCont => hCont H_curr Q H_queued hwl
  | _ :: cs, _, _, _, T_rest, hwl, hCont =>
    lkTempWorklist_child_step hwl fun H1 Q1 Hq1 hwl1 =>
      lkTempWorklist_children_step cs H1 Q1 Hq1 T_rest hwl1 hCont

private theorem lkInDegNew_snoc {H0 Hq : LkHeapMap} {Q' : List (BitVec 64)} {nxt q : BitVec 64}
    {onxt : LkHeapObj} (hnxtNot : nxt ∉ Q') (h0n : H0 nxt = none) (hqn : Hq nxt = some onxt) :
    lkInDegNew H0 Hq (Q' ++ [nxt]) q =
      lkInDegNew H0 (Hq.erase nxt) Q' q + onxt.pay.children.count q := by
  induction Q' with
  | nil => simp [lkInDegNew, h0n, hqn]
  | cons x xs ih =>
    have hxn : x ≠ nxt := fun h => hnxtNot (h ▸ List.mem_cons_self)
    have hnot' : nxt ∉ xs := fun h => hnxtNot (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, lkInDegNew, ih hnot', LkHeapMap.erase, hxn, ↓reduceIte]
    omega

private theorem lkTempWorklist_drop_ok {H0 R0 H_init T_rest} :
    ∀ (steps : Nat) (cur : BitVec 64) (o_cur : LkHeapObj)
      (H_curr : LkHeapMap) (Q : List (BitVec 64)) (H_queued : LkHeapMap),
      LkTempWorklistOk H0 R0 steps H_init H_curr Q H_queued o_cur.pay.children T_rest →
      LkWorklistDropOomSafe LkPersistMap.empty
        (fun H' => LkTempState H0 R0 H' T_rest ∧
          LkHeapLeOn (LkProtected H0 H_init T_rest) H_init H')
        steps cur o_cur H_curr Q H_queued
  | 0, _, o_cur, H_curr, Q, H_queued, hwl => by
    refine lkTempWorklist_children_step o_cur.pay.children H_curr Q H_queued T_rest hwl
      fun H1 Q1 Hq1 hwl1 => ?_
    have hwl1' := hwl1
    obtain ⟨_, _, _, _, _, _, _, _, hdomQ1, _, _, _, _, _, _, hBud1, _, _⟩ := hwl1
    have hQ1Nil : Q1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hQ1Nil
    have hHq1 : Hq1 = LkHeapMap.empty := by
      funext p; cases h : Hq1 p with
      | none => rfl
      | some o => exact False.elim (by simpa using (hdomQ1 p).mp ⟨o, h⟩)
    subst hHq1; exact ⟨rfl, rfl, lkTempWorklist_to_state hwl1'⟩
  | k + 1, _, o_cur, H_curr, Q, H_queued, hwl => by
    refine lkTempWorklist_children_step o_cur.pay.children H_curr Q H_queued T_rest hwl
      fun H1 Q1 Hq1 hwl1 => ?_
    cases hQ1 : Q1.reverse with
    | nil =>
      have hnil : Q1 = [] := List.reverse_eq_nil_iff.mp hQ1
      subst hnil
      have hwl1' := hwl1
      obtain ⟨_, _, _, _, _, _, _, _, hdomQ1, _, _, _, _, _, _, _, _, _⟩ := hwl1
      have hHq1 : Hq1 = LkHeapMap.empty := by
        funext p; cases h : Hq1 p with
        | none => rfl
        | some o => exact False.elim (by simpa using (hdomQ1 p).mp ⟨o, h⟩)
      subst hHq1; exact Or.inl ⟨rfl, rfl, lkTempWorklist_to_state hwl1'⟩
    | cons nxt rrest =>
      have hQ1Eq : Q1 = rrest.reverse ++ [nxt] := by
        have := congrArg List.reverse hQ1; simpa using this
      subst hQ1Eq
      obtain ⟨hInv0, hwf1, hnd1, hTl1, hLvl1, hleP1, hSubP1, hqnd1, hdomQ1, hdisj1, hQwf1, _,
        addrs1, hndA1, hdomA1, hBud1, hOld1, hNew1⟩ := hwl1
      obtain ⟨o_nxt, ho_nxt⟩ := (hdomQ1 nxt).mpr (by simp)
      obtain ⟨hndR, _, hdisjR⟩ := List.nodup_append.mp hqnd1
      have hnxtNot : nxt ∉ rrest.reverse := fun hm => hdisjR nxt hm nxt List.mem_cons_self rfl
      have h0n : H0 nxt = none := (hQwf1 nxt o_nxt ho_nxt).1
      refine Or.inr ⟨rrest.reverse, nxt, o_nxt, rfl, ho_nxt,
        lkTempWorklist_drop_ok k nxt o_nxt H1 rrest.reverse (Hq1.erase nxt) ?_⟩
      refine ⟨hInv0, hwf1, hnd1, hTl1, hLvl1, hleP1, hSubP1, hndR, ?_, ?_, ?_,
        (hQwf1 nxt o_nxt ho_nxt).2, addrs1, hndA1, hdomA1, ?_, ?_, ?_⟩
      · intro p; by_cases hpn : p = nxt
        · subst hpn; simp [LkHeapMap.erase, hnxtNot]
        · have := hdomQ1 p; simp [LkHeapMap.erase, hpn] at this ⊢; exact this
      · intro p; by_cases hpn : p = nxt
        · subst hpn; right; simp [LkHeapMap.erase]
        · simpa [LkHeapMap.erase, hpn] using hdisj1 p
      · intro p o hp; by_cases hpn : p = nxt
        · subst hpn; simp [LkHeapMap.erase] at hp
        · simp only [LkHeapMap.erase, hpn, ↓reduceIte] at hp; exact hQwf1 p o hp
      · simp only [List.length_append, List.length_singleton] at hBud1; omega
      · intro p o0 hp0
        obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld1 p o0 hp0
        refine ⟨o, hp, a1, a2, a3, a4, a5, hrc.imp id fun ⟨hne, hle1, hlt1⟩ => ?_⟩
        rw [lkInDegNew_snoc hnxtNot h0n ho_nxt] at hle1; simp only [List.count_nil] at hle1
        exact ⟨hne, by omega, hlt1⟩
      · intro p o h0p hp
        refine (hNew1 p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ => ?_
        rw [lkInDegNew_snoc hnxtNot h0n ho_nxt] at hle1; simp only [List.count_nil] at hle1
        exact ⟨by omega, hpos1, hlt1⟩

/-- **Unconditional OOM-Safe Temporary-Handle `lk_dec` (`lkTempState_dec`):**
drops ANY handle `x` owned in `rcAdd1 T_rest x` using `lkDecExtUncondSpec` (ZERO `LkHasDelCap`,
ZERO `HeapReach` on borrowed inputs!). -/
theorem lkTempState_dec {rt x : BitVec 64} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T_rest : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hs : LkTempState H0 R0 H (rcAdd1 T_rest x))
    (hExtFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkTempState H0 R0 H' T_rest →
      LkHeapLeOn (LkProtected H0 H T_rest) H H' →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, x, ()) m Q X := by
  obtain ⟨hInv0, hwf, hnd, hTlive, hLvl, addrs, hndA, hdomA, hOld, hNew⟩ := hs
  have hTrestLive : ∀ p, rcSupp T_rest p → LkLiveObjAtH H p := fun p hp =>
    hTlive p (rcSupp_sub_add1 T_rest x p hp)
  rcases hTlive x (rcAdd1_self_pos T_rest x) with rfl | hsc | ⟨ox, hHx⟩
  · have hnone : H 0#64 = none := by
      cases h : H 0#64 with | none => rfl | some o => exact False.elim ((hwf 0#64 o h).1 rfl)
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inl rfl) fun m' hm' => ?_
    have hdec : H.decSharedAt 0#64 = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
    rw [hdec] at hm'
    refine hQ 0#32 H m' ⟨hInv0, hwf, hnd, hTrestLive, hLvl, addrs, hndA, hdomA,
      fun p o0 hp0 => ?_, fun p o h0p hp => ?_⟩ (LkHeapLeOn.refl _ H) hm'
    · obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld p o0 hp0
      have hp0' := (hwf p o hp).1
      exact ⟨o, hp, a1, a2, a3, a4, a5, hrc.imp id fun ⟨hne, hle1, hlt1⟩ => by
        unfold rcAdd1 at hle1; simp [hp0'] at hle1; exact ⟨hne, hle1, hlt1⟩⟩
    · exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ => by
        have hp0' := (hwf p o hp).1; unfold rcAdd1 at hle1; simp [hp0'] at hle1
        exact ⟨hle1, hpos1, hlt1⟩
  · have hnone : H x = none := by
      cases h : H x with | none => rfl | some o => rw [(hwf x o h).2] at hsc; cases hsc
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inr (Or.inl hsc)) fun m' hm' => ?_
    have hdec : H.decSharedAt x = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
    rw [hdec] at hm'
    refine hQ 0#32 H m' ⟨hInv0, hwf, hnd, hTrestLive, hLvl, addrs, hndA, hdomA,
      fun p o0 hp0 => ?_, fun p o h0p hp => ?_⟩ (LkHeapLeOn.refl _ H) hm'
    · obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld p o0 hp0
      have hpx : p ≠ x := fun h => by subst h; rw [(hwf p o hp).2] at hsc; cases hsc
      exact ⟨o, hp, a1, a2, a3, a4, a5, hrc.imp id fun ⟨hne, hle1, hlt1⟩ => by
        unfold rcAdd1 at hle1; simp [hpx] at hle1; exact ⟨hne, hle1, hlt1⟩⟩
    · exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ => by
        have hpx : p ≠ x := fun h => by subst h; rw [(hwf p o hp).2] at hsc; cases hsc
        unfold rcAdd1 at hle1; simp [hpx] at hle1; exact ⟨hle1, hpos1, hlt1⟩
  · have hstX := lkDecRc1_st_props_b ox.hdr
    have hx0 := (hwf x ox hHx).1; have hxns := (hwf x ox hHx).2
    by_cases hlast : lkRcIsLastRef ox.hdr.rc = true
    · have hH0x : H0 x = none := by
        cases h0x : H0 x with
        | none => rfl
        | some ox0 =>
          obtain ⟨o', ho', _, _, _, _, _, hrc'⟩ := hOld x ox0 h0x; rw [ho'] at hHx; cases hHx
          rcases hrc' with hsk | ⟨hne, hle1, hlt1⟩
          · rw [(hstX.1 hsk).2] at hlast; cases hlast
          · have hpos0 : 0 < ox0.hdr.rc.toNat := by
              obtain ⟨_, _, _, _, _, ⟨_, _, _, hacc0⟩, _⟩ := hInv0
              rcases hacc0 x ox0 h0x with hsk0 | ⟨_, hp0', _⟩
              · exact absurd hsk0 hne
              · exact hp0'
            have hrc1 := (hstX.2 (by omega) hlt1).1.mp hlast
            unfold rcAdd1 at hle1; simp at hle1; omega
      have hZero : lkInDegNew H0 H addrs x = 0 ∧ T_rest x = 0 := by
        rcases hNew x ox hH0x hHx with hsk | ⟨hle1, hpos1, hlt1⟩
        · rw [(hstX.1 hsk).2] at hlast; cases hlast
        · have hrc1 := (hstX.2 hpos1 hlt1).1.mp hlast
          unfold rcAdd1 at hle1; simp at hle1; exact ⟨by omega, by omega⟩
      have hxNotCh : ∀ q o, H q = some o → x ∉ o.pay.children := fun q o hq => by
        cases h0q : H0 q with
        | some o0 =>
          obtain ⟨o', ho', hpay', _⟩ := hOld q o0 h0q; rw [ho'] at hq; cases hq; rw [hpay']
          intro hm
          rcases hInv0.2.1 q o0 h0q x hm with rfl | hsc | ⟨ox0, hox0⟩
          · exact hx0 rfl
          · rw [hxns] at hsc; cases hsc
          · rw [hH0x] at hox0; cases hox0
        | none => exact lkInDegNew_eq_zero_forall hZero.1 q ((hdomA q).mp ⟨o, hq⟩) h0q o hq
      have hNotProt : ¬ LkProtected H0 H T_rest x := by
        intro hp; rcases hp with h0 | hR
        · rcases h0 with rfl | hsc | ⟨ox0, hox0⟩
          · exact hx0 rfl
          · rw [hxns] at hsc; cases hsc
          · rw [hH0x] at hox0; cases hox0
        · cases hR with
          | root hr => unfold rcSupp at hr; omega
          | step _ hedge =>
            obtain ⟨o', ho', hch⟩ := twoZoneEdge_to_child hedge
            exact hxNotCh _ o' ho' hch
      have hliveErase : ∀ q, q ≠ x → LkLiveObjAtH H q → LkLiveObjAtH (H.erase x) q :=
        fun q hqx hq => hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          Or.inr (Or.inr ⟨oq, by simp [LkHeapMap.erase, hqx, hoq]⟩)
      have hleErase : LkHeapLeOn (LkProtected H0 H T_rest) H (H.erase x) := fun q o hqP hq => by
        have hqx : q ≠ x := fun h => hNotProt (h ▸ hqP)
        exact ⟨o, by simp [LkHeapMap.erase, hqx, hq], rfl, rfl, rfl, rfl⟩
      have hSubErase : ∀ p, LkProtected H0 H T_rest p → LkProtected H0 (H.erase x) T_rest p :=
        fun p hp => hp.elim Or.inl fun hR =>
          Or.inr (heapReach_of_heapLeOn (liveFootprint_reach hnd hTrestLive)
            (LkHeapLeOn.anti (fun _ h => Or.inr h) hleErase)
            (fun _ hr => TwoZoneReach.root hr) p hR)
      have hxMemA : x ∈ addrs := (hdomA x).mp ⟨ox, hHx⟩
      have hinSplit : ∀ p, lkInDegNew H0 H addrs p =
          ox.pay.children.count p + lkInDegNew H0 (H.erase x) (addrs.erase x) p := fun p => by
        rw [lkInDegNew_erase hndA hxMemA]
        simp only [hH0x, Option.isNone_none, ↓reduceIte, hHx]
        congr 1; refine lkInDegNew_congr fun q hq _ => ?_
        have hqx : q ≠ x := fun h => hndA.not_mem_erase (h ▸ hq)
        simp [LkHeapMap.erase, hqx]
      let steps := ((addrs.erase x).filter (fun p => (H0 p).isNone)).length
      have hwl0 : LkTempWorklistOk H0 R0 steps H (H.erase x) [] LkHeapMap.empty ox.pay.children
          T_rest := by
        refine ⟨hInv0, ?_, ?_, ?_, ?_, hleErase, hSubErase, List.nodup_nil,
          (fun p => by simp [LkHeapMap.empty]), (fun _ => Or.inr rfl), (fun _ _ h => by cases h),
          (fun c hc => hliveErase c (fun h => hxNotCh x ox hHx (h ▸ hc)) (hnd x ox hHx c hc)),
          addrs.erase x, hndA.erase x, ?_, (by simp [steps]), ?_, ?_⟩
        · intro p o hp; by_cases hpx : p = x
          · subst hpx; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpx, ↓reduceIte] at hp; exact hwf p o hp
        · intro p o hp c hc; by_cases hpx : p = x
          · subst hpx; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpx, ↓reduceIte] at hp
            exact hliveErase c (fun h => hxNotCh p o hp (h ▸ hc)) (hnd p o hp c hc)
        · intro p hp
          exact hliveErase p (fun h => by subst h; unfold rcSupp at hp; omega) (hTrestLive p hp)
        · intro p o h0p hp; by_cases hpx : p = x
          · subst hpx; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpx, ↓reduceIte] at hp; exact hLvl p o h0p hp
        · intro p; by_cases hpx : p = x
          · subst hpx; simp [LkHeapMap.erase, hndA.not_mem_erase]
          · rw [List.mem_erase_of_ne hpx, ← hdomA p]; simp [LkHeapMap.erase, hpx]
        · intro p o0 hp0
          have hpx : p ≠ x := fun h => by rw [h, hH0x] at hp0; cases hp0
          obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld p o0 hp0
          refine ⟨o, by simp [LkHeapMap.erase, hpx, hp], a1, a2, a3, a4, a5, ?_⟩
          have hs' := hinSplit p
          exact hrc.imp id fun ⟨hne, hle1, hlt1⟩ => by
            unfold rcAdd1 at hle1; simp only [hpx, ↓reduceIte, Nat.add_zero] at hle1
            simp only [lkInDegNew]; exact ⟨hne, by omega, hlt1⟩
        · intro p o h0p hp; by_cases hpx : p = x
          · subst hpx; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpx, ↓reduceIte] at hp
            have hs' := hinSplit p
            exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ => by
              unfold rcAdd1 at hle1; simp only [hpx, ↓reduceIte, Nat.add_zero] at hle1
              simp only [lkInDegNew]; exact ⟨by omega, hpos1, hlt1⟩
      exact lkTwoZoneExt_dec_free_step hExtFr hm hHx hlast
        (lkTempWorklist_drop_ok steps x ox (H.erase x) [] LkHeapMap.empty hwl0)
        fun H' m' ⟨hs', hle'⟩ hm' => hQ 1#32 H' m' hs' hle' hm'
    · have hnf : lkRcIsLastRef ox.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      have hdecEq : H.decSharedAt x = H.insert x { ox with hdr := lkDecRc1 ox.hdr } := by
        unfold LkHeapMap.decSharedAt; rw [hHx]
      have hleX : H ⊆_heap (H.decSharedAt x) := lkHeapLe_of_decSharedAt H x
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt x) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleX q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have hflX : (lkDecRc1 ox.hdr).tag = ox.hdr.tag ∧ (lkDecRc1 ox.hdr).other = ox.hdr.other ∧
          (lkDecRc1 ox.hdr).csSz = ox.hdr.csSz := by
        cases h0x : H0 x with
        | some ox0 =>
          obtain ⟨o', ho', _, _, _, _, _, hrc'⟩ := hOld x ox0 h0x; rw [ho'] at hHx; cases hHx
          rcases hrc' with hsk | ⟨hne, hle1, hlt1⟩
          · rw [(hstX.1 hsk).1]; exact ⟨rfl, rfl, rfl⟩
          · have hpos0 : 0 < ox0.hdr.rc.toNat := by
              obtain ⟨_, _, _, _, _, ⟨_, _, _, hacc0⟩, _⟩ := hInv0
              rcases hacc0 x ox0 h0x with hsk0 | ⟨_, hp0', _⟩
              · exact absurd hsk0 hne
              · exact hp0'
            have hd := (hstX.2 (by omega) hlt1).2 hnf
            exact ⟨hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩
        | none =>
          rcases hNew x ox h0x hHx with hsk | ⟨_, hpos1, hlt1⟩
          · rw [(hstX.1 hsk).1]; exact ⟨rfl, rfl, rfl⟩
          · have hd := (hstX.2 hpos1 hlt1).2 hnf
            exact ⟨hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩
      have hinEq : ∀ q, lkInDegNew H0 (H.decSharedAt x) addrs q = lkInDegNew H0 H addrs q :=
        fun q => lkInDegNew_congr fun y _ _ => by
          rw [hdecEq]; by_cases hyx : y = x <;> simp [LkHeapMap.insert, hyx, hHx]
      refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inr (Or.inr ⟨ox, hHx, hnf⟩)) fun m' hm' =>
        hQ 0#32 (H.decSharedAt x) m' ?_ hleX.to_on hm'
      refine ⟨hInv0, ?_, ?_, fun p hp => hup p (hTrestLive p hp), ?_, addrs, hndA, ?_, ?_, ?_⟩
      · intro p o hp; rw [hdecEq] at hp; by_cases hpx : p = x
        · subst hpx; exact ⟨hx0, hxns⟩
        · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact hwf p o hp
      · intro p o hp c hc; rw [hdecEq] at hp; by_cases hpx : p = x
        · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
          exact hup c (hnd p ox hHx c hc)
        · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact hup c (hnd p o hp c hc)
      · intro p o h0p hp; rw [hdecEq] at hp; by_cases hpx : p = x
        · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
          have hlv := hLvl p ox h0p hHx
          exact ⟨fun objs sc hpy => by rw [hflX.2.2]; exact hlv.1 objs sc hpy,
            by rw [hflX.1]; exact hlv.2⟩
        · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact hLvl p o h0p hp
      · intro p; rw [hdecEq, ← hdomA p]; by_cases hpx : p = x <;> simp [LkHeapMap.insert, hpx, hHx]
      · intro p o0 hp0; rw [hinEq p]
        obtain ⟨o, hp, hpay, hcap, htag, hoth, hcs, hrc⟩ := hOld p o0 hp0
        rw [hdecEq]; by_cases hpx : p = x
        · subst hpx; rw [hHx] at hp; cases hp
          refine ⟨{ ox with hdr := lkDecRc1 ox.hdr }, by simp [LkHeapMap.insert], hpay, hcap,
            by rw [hflX.1]; exact htag, by rw [hflX.2.1]; exact hoth,
            by rw [hflX.2.2]; exact hcs, ?_⟩
          rcases hrc with hsk | ⟨hne, hle1, hlt1⟩
          · exact Or.inl (by rw [(hstX.1 hsk).1]; exact hsk)
          · have hpos0 : 0 < o0.hdr.rc.toNat := by
              obtain ⟨_, _, _, _, _, ⟨_, _, _, hacc0⟩, _⟩ := hInv0
              rcases hacc0 p o0 hp0 with hsk0 | ⟨_, hp0', _⟩
              · exact absurd hsk0 hne
              · exact hp0'
            have hd := (hstX.2 (by omega) hlt1).2 hnf
            unfold rcAdd1 at hle1; simp at hle1
            exact Or.inr ⟨hne, by rw [hd.1]; omega, hd.2.2.1⟩
        · refine ⟨o, by simp [LkHeapMap.insert, hpx, hp], hpay, hcap, htag, hoth, hcs,
            hrc.imp id fun ⟨hne, hle1, hlt1⟩ => by
              unfold rcAdd1 at hle1; simp [hpx] at hle1; exact ⟨hne, hle1, hlt1⟩⟩
      · intro p o h0p hp; rw [hinEq p]; rw [hdecEq] at hp; by_cases hpx : p = x
        · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
          rcases hNew p ox h0p hHx with hsk | ⟨hle1, hpos1, hlt1⟩
          · exact Or.inl (by rw [(hstX.1 hsk).1]; exact hsk)
          · have hd := (hstX.2 hpos1 hlt1).2 hnf
            unfold rcAdd1 at hle1; simp at hle1
            exact Or.inr ⟨by rw [hd.1]; omega, hd.2.1, hd.2.2.1⟩
        · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp
          exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ => by
            unfold rcAdd1 at hle1; simp [hpx] at hle1; exact ⟨hle1, hpos1, hlt1⟩

/-! ## 4. Read-Only `LkTwoZoneExtInv` Bridges & `lk_level_get_level_offset` Live WP -/

theorem lkTwoZoneExt_split_ro {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (addrs : List (BitVec 64)) (mR : Mem 64),
      addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
      (∀ p o, H p = some o → o.pay.Wf o.hdr o.cap) ∧
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkHeapObjsMem H addrs ⋆ (fun _ => True)) mR ∧
      (∀ regs' m', SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m') := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  obtain ⟨mMH, mR, hu, hd, hMH, hRest⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW :
      (MultiHeapInv rt w.regs w.live ⋆
        (lkHeapObjsMem H w.addrs ⋆ (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest
          w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
            F))) m)
  refine ⟨w.regs, w.live, w.addrs, mR, w.nd, w.domH,
    fun p o hp => (w.objWf p o (Or.inl hp)).2.2.2.2.2.1,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hMH, rfl⟩,
    sep_mono2 (fun _ h => h) (fun _ _ => trivial) mR hRest,
    fun regs' m' _ hm' => ?_⟩
  obtain ⟨mMH', mR', hu', hd', hMH', hmR'⟩ := sep_iff.mp hm'
  subst hmR'
  let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0 := { w with regs := regs' }
  have hmW' : (w'.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m' := by
    have h0 := sep_iff.mpr ⟨mMH', mR, hu', hd', hMH', hRest⟩
    dsimp only [LkZoneCoreData.mem, w']; fperm h0
  have hcore := lkZoneCore_pack w' hmW'
  exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore⟩

theorem lkTempState_objWf_csSz {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempState H0 R0 H T) :
    ∀ p o, H p = some o → LkObjCsSzWf o := by
  obtain ⟨⟨_, _, _, _, hcs0, _, _⟩, _, _, _, hLvl, _, _, _, hOld, _⟩ := hs
  intro p o hp; cases h0 : H0 p with
  | some o0 =>
    obtain ⟨o', hp', hpay', hcap', _, _, hcs', _⟩ := hOld p o0 h0
    rw [hp'] at hp; cases hp
    intro objs sc hpy; rw [hpay'] at hpy; rw [hcs', hcap']; exact hcs0 p o0 h0 objs sc hpy
  | none => exact (hLvl p o h0 hp).1

theorem lkTempState_mpzBound {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempState H0 R0 H T) :
    LkHeapMpzBounded H := by
  obtain ⟨⟨_, _, _, hmpzB0, _, _, _⟩, _, _, _, hLvl, _, _, _, hOld, _⟩ := hs
  intro p o a s d ls c hp hpay; cases h0 : H0 p with
  | some o0 =>
    obtain ⟨o', hp', hpay', _, _, _, _, _⟩ := hOld p o0 h0
    rw [hp'] at hp; cases hp; rw [hpay'] at hpay; exact hmpzB0 p o0 a s d ls c h0 hpay
  | none =>
    rcases (hLvl p o h0 hp).2 with ⟨_, _, _, hc, _⟩ | ⟨_, _, _, _, hc, _⟩ <;>
      (rw [hc] at hpay; cases hpay)

theorem lkTwoZoneExt_level_tag {rt p : BitVec 64} {H : LkHeapMap} {u : LkLevel}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (hu : LiveLevelIn H p u)
    (hQ : Q (lkLevelTag u, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  have hLH := lkTwoZoneExt_to_liveHeapInv hm hcs
  cases u with
  | zero => subst hu; dsimp only [lkObjTagSpec, lkLevelTag]; rw [ite_eq_left (by decide)]; exact hQ
  | succ _ =>
    rcases hu with ⟨_, hc, _⟩
    exact lkObjTagSpec_xfree _ _ _ _ _ (liveCtor_objTag hLH hc (by decide) hQ)
  | max _ _ =>
    rcases hu with ⟨_, _, hc, _, _⟩
    exact lkObjTagSpec_xfree _ _ _ _ _ (liveCtor_objTag hLH hc (by decide) hQ)
  | imax _ _ =>
    rcases hu with ⟨_, _, hc, _, _⟩
    exact lkObjTagSpec_xfree _ _ _ _ _ (liveCtor_objTag hLH hc (by decide) hQ)
  | param _ =>
    rcases hu with ⟨_, hc, _⟩
    exact lkObjTagSpec_xfree _ _ _ _ _ (liveCtor_objTag hLH hc (by decide) hQ)
  | mvar _ =>
    rcases hu with ⟨_, hc, _⟩
    exact lkObjTagSpec_xfree _ _ _ _ _ (liveCtor_objTag hLH hc (by decide) hQ)

theorem lkTwoZoneExt_level_is_already_norm_cheap {rt p : BitVec 64} {H : LkHeapMap} {u : LkLevel}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (hu : LiveLevelIn H p u)
    (hQ : Q (if lkLevelIsAlreadyNormCheap u then 1#32 else 0#32, ()) m) :
    lkLevelIsAlreadyNormCheapSpec (p, ()) m Q X := by
  obtain ⟨addrs, _, _, hdom, hwfO, hObjs⟩ := lkTwoZoneExt_objs_mem hm
  exact ⟨LiveNatIn H, u, lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs hu, hQ⟩

theorem lkTwoZoneExt_level_get_offset {rt p : BitVec 64} {H : LkHeapMap} {u : LkLevel}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (hu : LiveLevelIn H p u)
    (hQ : Q (BitVec.ofNat 64 u.getOffset, ()) m) :
    lkLevelGetOffsetSpec (p, ()) m Q X := by
  have hoff : u.getOffset < 2 ^ 64 :=
    Nat.lt_trans (liveLevelIn_getOffset_lt_2_60 (lkTwoZoneExt_align16 hm) hu) (by decide)
  obtain ⟨addrs, _, _, hdom, hwfO, hObjs⟩ := lkTwoZoneExt_objs_mem hm
  exact ⟨LiveNatIn H, u, hoff, lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs hu, hQ⟩

theorem lkTwoZoneExt_level_eq {rt pool a b : BitVec 64} {H : LkHeapMap} {ua ub : LkLevel}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hmpzB : LkHeapMpzBounded H)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (ha : LiveLevelIn H a ua) (hb : LiveLevelIn H b ub)
    (hQ : ∀ res m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
      (res = (if ua == ub then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkLevelEqSpec (rt, pool, a, b, ()) m Q X := by
  have hwfH := (lkTwoZoneExt_align16 hm).to_heapWf
  obtain ⟨regs, live, addrs, mR, hnd, hdom, hwfO, hLift, hObjs, hRep⟩ := lkTwoZoneExt_split_ro hm
  have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hmpzB hObjs
  exact ⟨LiveNatIn H, ua, ub, regs, live, mR, hLift, hNC, lkLevelMemDet_of_nat_det hNC.2,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs ha,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs hb,
    fun res regs' m' hgeom hm' hres => hQ res m' (hRep regs' m' hgeom hm') hres⟩

theorem lkTwoZoneExt_level_is_never_zero {rt p : BitVec 64} {H : LkHeapMap} {u : LkLevel}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (hu : LiveLevelIn H p u)
    (hQ : ∀ res m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
      (res = (if u.isNeverZero then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkLevelIsNeverZeroSpec (rt, p, ()) m Q X := by
  obtain ⟨regs, live, addrs, mR, _, hdom, hwfO, hLift, hObjs, hRep⟩ := lkTwoZoneExt_split_ro hm
  exact ⟨LiveNatIn H, u, regs, live, mR, hLift,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs hu,
    fun res regs' m' hgeom hm' hres => hQ res m' (hRep regs' m' hgeom hm') hres⟩

theorem lkTwoZoneExt_level_norm_lt {rt pool a b : BitVec 64} {H : LkHeapMap} {ua ub : LkLevel}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hmpzB : LkHeapMpzBounded H)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (ha : LiveLevelIn H a ua) (hb : LiveLevelIn H b ub)
    (hQ : ∀ res m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
      (res = (if lkLevelNormLtLex ua ub then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkLevelNormLtSpec (rt, pool, a, b, ()) m Q X := by
  have hwfH := (lkTwoZoneExt_align16 hm).to_heapWf
  obtain ⟨regs, live, addrs, mR, hnd, hdom, hwfO, hLift, hObjs, hRep⟩ := lkTwoZoneExt_split_ro hm
  have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hmpzB hObjs
  exact ⟨LiveNatIn H, ua, ub, regs, live, mR, hLift, hNC, lkNameMemDet_of_nat_det hNC.2,
    lkLevelMemDet_of_nat_det hNC.2,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs ha,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs hb,
    fun res regs' m' hgeom hm' hres => hQ res m' (hRep regs' m' hgeom hm') hres⟩

theorem lkTwoZoneExt_name_eq {rt pool a b : BitVec 64} {H : LkHeapMap} {na nb : LkName}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hmpzB : LkHeapMpzBounded H)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (ha : LiveNameIn H a na) (hb : LiveNameIn H b nb)
    (hQ : Q (if na == nb then 1#32 else 0#32, ()) m) :
    lkNameEqSpec (pool, a, b, ()) m Q X := by
  have hwfH := (lkTwoZoneExt_align16 hm).to_heapWf
  obtain ⟨addrs, _, hnd, hdom, hwfO, hObjs⟩ := lkTwoZoneExt_objs_mem hm
  have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hmpzB hObjs
  exact ⟨LiveNatIn H, na, nb, hNC, lkNameMemDet_of_nat_det hNC.2,
    lkHeapObjsMem_to_nameMemAt hdom hwfO hObjs ha,
    lkHeapObjsMem_to_nameMemAt hdom hwfO hObjs hb, hQ⟩

/-- Live-heap WP specification for `lk_level_get_level_offset(u)` preserving BOTH `LiveLevelIn H`
AND arbitrary `HeapClosed H S` membership (ZERO `lkLevelMemAt` inversion needed!). -/
@[expose] def lkLevelGetLevelOffsetLiveSpec : Spec [i64] [i64] :=
  fun (u, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (lu : LkLevel),
      LkLiveHeapInv rt H m ∧ LiveLevelIn H u lu ∧
      ∀ p, LiveLevelIn H p lu.getLevelOffset →
        (∀ S, HeapClosed H S → S u → S p) → Q (p, ()) m

theorem lk_level_get_level_offset_live_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkLevelGetLevelOffsetLiveSpec xs m Q X →
      Func.wp Γ lk_level_get_level_offset.body xs m Q X := by
  dsimp [lk_level_get_level_offset]
  rintro ⟨u0, ⟨⟩⟩ m Q X ⟨rt, H, lu0, hLH, hu0, hQ0⟩
  unfold Func.wp lk_level_get_level_offset_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkLevel)
    (fun s => (s.1, ())) (fun s => s.2.getOffset)
    (fun s => LiveLevelIn H s.1 s.2 ∧ s.2.getLevelOffset = lu0.getLevelOffset ∧
      ∀ S, HeapClosed H S → S u0 → S s.1)
    (fun _ => Eq m) emp
    (fun _L hL => hL (u0, lu0) m ⟨hu0, rfl, fun _ _ h => h⟩ (by rw [sep_emp]))
    fun _L ⟨cur, lu⟩ m1 ⟨hlu, hlo, hcl⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hlu hlo hcl ⊢
  cases lu with
  | zero =>
    have hEq : cur = 1#64 := hlu; subst hEq; clear ih
    have hQ : Q (1#64, ()) m := hQ0 1#64 (hlo ▸ rfl) hcl
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    sym => fsteps; tactic => exact hQ
  | succ u' =>
    rcases hlu with ⟨up, hct, hu'⟩
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hct.2.1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lkObjTagSpec_xfree _ _ _ _ _ (liveCtor_objTag hLH hct (by decide) ?_)
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine lkCtorGetSpec_xfree _ _ _ _ _
          (liveCtor_ctorGet hLH hct (i := 0) (v := up) (by simp) (by decide) rfl ?_)
        exact ih (up, u') m (by simp [LkLevel.getOffset])
          ⟨hu', hlo, fun S hS hSu0 => hS cur up (hcl S hS hSu0) (Or.inl ⟨1, [up], _, hct, by simp⟩)⟩
          (by rw [sep_emp])
  | max _ _ =>
    have hluFull := hlu; rcases hlu with ⟨_, _, hct, _, _⟩
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hct.2.1; clear ih
    have hQ : Q (cur, ()) m := hQ0 cur (hlo ▸ hluFull) hcl
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lkObjTagSpec_xfree _ _ _ _ _ (liveCtor_objTag hLH hct (by decide) ?_)
      sym => fsteps; tactic => exact hQ
  | imax _ _ =>
    have hluFull := hlu; rcases hlu with ⟨_, _, hct, _, _⟩
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hct.2.1; clear ih
    have hQ : Q (cur, ()) m := hQ0 cur (hlo ▸ hluFull) hcl
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lkObjTagSpec_xfree _ _ _ _ _ (liveCtor_objTag hLH hct (by decide) ?_)
      sym => fsteps; tactic => exact hQ
  | param _ =>
    have hluFull := hlu; rcases hlu with ⟨_, hct, _⟩
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hct.2.1; clear ih
    have hQ : Q (cur, ()) m := hQ0 cur (hlo ▸ hluFull) hcl
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lkObjTagSpec_xfree _ _ _ _ _ (liveCtor_objTag hLH hct (by decide) ?_)
      sym => fsteps; tactic => exact hQ
  | mvar _ =>
    have hluFull := hlu; rcases hlu with ⟨_, hct, _⟩
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hct.2.1; clear ih
    have hQ : Q (cur, ()) m := hQ0 cur (hlo ▸ hluFull) hcl
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lkObjTagSpec_xfree _ _ _ _ _ (liveCtor_objTag hLH hct (by decide) ?_)
      sym => fsteps; tactic => exact hQ

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lk_level_mk_succ_mem_lkSfFullMod
#assert_std3 lk_level_mk_max_raw_mem_lkSfFullMod
#assert_std3 lk_level_mk_imax_raw_mem_lkSfFullMod
#assert_std3 lk_level_get_level_offset_mem_lkSfFullMod
#assert_std3 lk_level_add_offset_mem_lkSfFullMod
#assert_std3 lk_level_mk_imax_aux_mem_lkSfFullMod
#assert_std3 lk_level_finish_max_mem_lkSfFullMod
#assert_std3 lk_level_normalize_mem_lkSfFullMod
#assert_std3 lk_level_is_geq_core_mem_lkSfFullMod
#assert_std3 lk_level_is_geq_mem_lkSfFullMod
#assert_std3 lk_level_is_equivalent_mem_lkSfFullMod
#assert_std3 lk_tc_level_list_equiv_mem_lkSfFullMod
#assert_std3 lk_alg_level_all_mem_lkSfFullMod
#assert_std3 LkHeapAlign16
#assert_std3 LkHeapAlign16.to_heapWf
#assert_std3 lkTwoZoneExt_align16
#assert_std3 liveLevelIn_structDepth_lt_2_60
#assert_std3 liveLevelIn_getOffset_lt_2_60
#assert_std3 lkLevelSize_addOffset
#assert_std3 rcAdd
#assert_std3 rcList
#assert_std3 rcAdd_zero_right
#assert_std3 rcAdd_zero_left
#assert_std3 rcAdd_comm
#assert_std3 rcAdd_assoc
#assert_std3 rcAdd_rcAdd1_right
#assert_std3 rcAdd_rcAdd1_left
#assert_std3 rcList_nil
#assert_std3 rcList_cons
#assert_std3 rcList_append
#assert_std3 rcList_perm
#assert_std3 LkAlgLevelHeapInv
#assert_std3 lkInDegNew
#assert_std3 LkTempLvlObj
#assert_std3 LkProtected
#assert_std3 LkTempState
#assert_std3 lkTempState_init
#assert_std3 lkTempState_heapExt_H0
#assert_std3 lkTempState_rev_H0
#assert_std3 lkProtected_closed
#assert_std3 lkProtected_of_H0
#assert_std3 lkProtected_of_T
#assert_std3 lkProtected_mono_T
#assert_std3 lkProtected_live
#assert_std3 lkHeapLeOn_protected_trans
#assert_std3 liveLevelIn_mono_protected
#assert_std3 lkTempState_to_rcInv
#assert_std3 lkTempState_to_algInv
#assert_std3 lkTempState_liveExpr_back
#assert_std3 lkTempState_to_heapTcWf
#assert_std3 lkTempState_liveCInfo_back
#assert_std3 lkTempState_liveLevels_back
#assert_std3 lkTempState_inc
#assert_std3 lkTempState_alloc_steal
#assert_std3 lkTempState_dec
#assert_std3 lkTwoZoneExt_split_ro
#assert_std3 lkTempState_objWf_csSz
#assert_std3 lkTempState_mpzBound
#assert_std3 lkTwoZoneExt_level_tag
#assert_std3 lkTwoZoneExt_level_is_already_norm_cheap
#assert_std3 lkTwoZoneExt_level_get_offset
#assert_std3 lkTwoZoneExt_level_eq
#assert_std3 lkTwoZoneExt_level_is_never_zero
#assert_std3 lkTwoZoneExt_level_norm_lt
#assert_std3 lkTwoZoneExt_name_eq
#assert_std3 lkLevelGetLevelOffsetLiveSpec
#assert_std3 lk_level_get_level_offset_live_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
