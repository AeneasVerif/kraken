/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeEqv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeExpr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgExprPset
import LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — Exact-RC `lk_expr_infer_implicit`
(`SingleFile/UnivV2CapstoneWireInd2AlgExpr`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Upgrades legacy `LkBaseWorld` `lk_expr_infer_implicit` to an exact-RC `v2HeapInv` +
`LkTwoZoneExtInv` WP directly in `sfCanonΓL1 lkSfRtLiveMod ro` (ZERO `LkExprMemDet`, ZERO
`LkNoNonMissingSyntaxMData`, ZERO `mpAlloc < 2^31`!):
- `v2ExprBiEq` & `v2ExprInferImplicitBiEqSpec`: exact binder-info-only equivalence relation
  tracking that `lk_expr_infer_implicit` preserves expression structure modulo binder info;
- `sfCanonΓL1_has_v2_expr_infer_implicit_biEq` (`lk_expr_infer_implicit` →
  `v2ExprInferImplicitBiEqSpec`);
- `sfCanonΓL1_has_v2_expr_infer_implicit` (`lk_expr_infer_implicit` → `v2ExprInferImplicitSpec`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgExpr

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.HashMap Runtime.Spec
open Runtime.ProofsLeanObj Runtime.ProofsContainers Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Level Core.Expr Core.ExprEq Core.Replace Core.Instantiate
open Core.Abstract
open Core.ProofsTwoZone Core.ProofsExpr Core.ProofsExprCtors Core.ProofsCoreAlgImplicit
open Kernel FullWpBadHdr FullWpCanon FullWpL1Env FullWpL1Env2
open UnivHeapDen hiding LkHeapDen
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivDeclStepTotalSafeDec (lkHeapLeOn_reach_trans)
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivTcCicRuntimeWpCore (LkHeapTcWf)
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_to_liveHeapInv
  lkTwoZoneExt_unpack_mh lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicEnvWpLvlChk (lkTwoZoneExt_realloc_buf)
open UnivTcTotalTermAlgExt1
open UnivLeafQuotSafeBase UnivLeafQuotSafeEqv UnivLeafQuotSafeExpr UnivProofGateCoreSafeBase
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivAlgExprWpBase
  hiding lkExprMkBinderExtSpec lkExprMkBinderExtSpec_mono
open UnivAlgLctxWpBase
open UnivMpzBoundLeBase UnivMpzBoundLeCoreOps UnivMpzBoundLeNats UnivMpzBoundLePart1Cache
open UnivMpzBoundLeCtors UnivAlgExprWpCtors
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2CapstoneWireInd2AlgExprPset
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireInd2AlgExpr leaked arch imports: {arch.toList}"

/-! ## 0. Private Sublist & Leaf Lifts into `sfCanonΓL1` -/

private theorem ae_sub_filt {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs = ys.filter p) : List.Sublist xs ys := by
  rw [h]; exact List.filter_sublist

private theorem ae_core_sub_rtCoreEnv {fs : List Fn}
    (h : List.Sublist fs lkCoreFullMod.fns) : List.Sublist fs lkSfRtCoreEnv_fns := by
  have h1 : List.Sublist lkCoreFullMod.fns lkSfRtCoreEnv_fns := by
    dsimp only [lkSfRtCoreEnv_fns]
    exact (List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _))))))))))))
  exact h.trans h1

private theorem ae_parts_sub_core {m o nm ex hm rep inst : List Fn}
    (hM : List.Sublist m c0MultiHeapMod.fns) (hO : List.Sublist o lkObj_fns)
    (hN : List.Sublist nm lkName_fns) (hE : List.Sublist ex lkExpr_fns)
    (hH : List.Sublist hm lkHashMap_fns) (hR : List.Sublist rep lkReplace_fns)
    (hI : List.Sublist inst lkInstantiate_fns) :
    List.Sublist (m ++ o ++ nm ++ ex ++ hm ++ rep ++ inst) lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
  have h1 := ((hM.trans (List.sublist_append_left _ lkMpzLimbPrims)).append hO).trans
    (List.sublist_append_left _ lkMpz_fns)
  have h2 := ((h1.append hN).trans (List.sublist_append_left _ lkLevel_fns)).append hE
  have h3 := ((h2.append hH).trans (List.sublist_append_left _ lkExprEq_fns)).append hR
  exact (h3.append hI).trans (List.sublist_append_left _ lkAbstract_fns)

private theorem ae_has_dec_extCore (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec :=
  fun x m Q X h => sfCanonΓL1_has_dec_ext_or_decode ro hnd x m Q X (Or.inl h)

private theorem ae_bytes_append (a : BitVec 64) (xs ys : List UInt8)
    (h : xs.length + ys.length ≤ 2 ^ 64) :
    bytes a (xs ++ ys) = (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) := by
  unfold bytes; exact Mem.At_append_sep xs ys a h

private theorem ae_has_expr_loose_bvar_range (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec := by
  have hO : List.Sublist [lk_expr_data] lkObj_fns :=
    ae_sub_filt (fun f => f.name == "lk_expr_data") rfl
  have hE : List.Sublist [lk_expr_loose_bvar_range] lkExpr_fns :=
    ae_sub_filt (fun f => f.name == "lk_expr_loose_bvar_range") rfl
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_expr_data]) (f := lk_expr_loose_bvar_range)
    (ae_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil] using
        ae_parts_sub_core (List.nil_sublist _) hO (List.nil_sublist _) hE
          (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)))
    (by t_kernel_rfl) lk_expr_loose_bvar_range_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_expr_loose_bvar_range_wp _ (FullWpL1Env.sfCanonΓL1_has_expr_data ro hnd) xs m Q _ hs

private theorem ae_has_is_likely_unshared (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec := by
  have hR : List.Sublist [lk_is_likely_unshared] lkReplace_fns :=
    ae_sub_filt (fun f => f.name == "lk_is_likely_unshared") rfl
  exact sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_is_likely_unshared)
    (ae_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil] using
        ae_parts_sub_core (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _) (List.nil_sublist _) hR (List.nil_sublist _)))
    (by t_kernel_rfl) lk_is_likely_unshared_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_is_likely_unshared_wp _ xs m Q _ hs

private theorem ae_has_expr_has_loose_bvar_heap (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_has_loose_bvar" lkExprHasLooseBVarHeapSpec := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    ae_sub_filt (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" ||
      f.name == "c0_mheap_realloc") rfl
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    ae_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hE : List.Sublist [lk_expr_loose_bvar_range] lkExpr_fns :=
    ae_sub_filt (fun f => f.name == "lk_expr_loose_bvar_range") rfl
  have hH : List.Sublist [lk_pset_init, lk_pset_destroy, lk_pset_insert] lkHashMap_fns :=
    ae_sub_filt (fun f => f.name == "lk_pset_init" || f.name == "lk_pset_destroy" ||
      f.name == "lk_pset_insert") rfl
  have hR : List.Sublist [lk_is_likely_unshared] lkReplace_fns :=
    ae_sub_filt (fun f => f.name == "lk_is_likely_unshared") rfl
  have hI : List.Sublist [lk_expr_has_loose_bvar] lkInstantiate_fns :=
    ae_sub_filt (fun f => f.name == "lk_expr_has_loose_bvar") rfl
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_expr_loose_bvar_range, lk_pset_init, lk_pset_destroy, lk_pset_insert,
      lk_is_likely_unshared]) (f := lk_expr_has_loose_bvar)
    (ae_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] using
        ae_parts_sub_core hM hO (List.nil_sublist _) hE hH hR hI))
    (by t_kernel_rfl) lk_expr_has_loose_bvar_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_expr_has_loose_bvar_heap_wp _ (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd)
        (FullWpL1Env2.sfCanonΓL1_has_mheap_realloc ro hnd)
        (FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
        (ae_has_expr_loose_bvar_range ro hnd) (ae_has_is_likely_unshared ro hnd)
        (sfCanonΓL1_has_pset_init ro hnd) (sfCanonΓL1_has_pset_insert_strong ro hnd)
        (sfCanonΓL1_has_pset_destroy ro hnd) xs m Q _ hs

private theorem ae_has_expr_mk_lam_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_lam" (lkExprMkBinderExtSpec 6 29#32) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8,
      lk_ctor_set_uint64, lk_expr_data] lkObj_fns :=
    ae_sub_filt (fun f => f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint8" ||
      f.name == "lk_ctor_set_uint64" || f.name == "lk_expr_data") rfl
  have hN : List.Sublist [lk_mix_hash32] lkName_fns :=
    ae_sub_filt (fun f => f.name == "lk_mix_hash32") rfl
  have hE : List.Sublist [lk_expr_mk_data, lk_expr_mk_lam] lkExpr_fns :=
    ae_sub_filt (fun f => f.name == "lk_expr_mk_data" || f.name == "lk_expr_mk_lam") rfl
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8, lk_ctor_set_uint64,
      lk_expr_data, lk_mix_hash32, lk_expr_mk_data]) (f := lk_expr_mk_lam)
    (ae_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] using
        ae_parts_sub_core (List.nil_sublist _) hO hN hE (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _)))
    (by t_kernel_rfl) lk_expr_mk_lam_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      UnivAlgLctxWpBase.lk_expr_mk_lam_ext_wp _ (ae_has_dec_extCore ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set_u64 ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_expr_data ro hnd) (sfCanonΓL1_has_mix_hash32_q ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_expr_mk_data ro hnd) xs m Q _ hs

private theorem ae_has_expr_mk_forall_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_forall" (lkExprMkBinderExtSpec 7 31#32) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8,
      lk_ctor_set_uint64, lk_expr_data] lkObj_fns :=
    ae_sub_filt (fun f => f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint8" ||
      f.name == "lk_ctor_set_uint64" || f.name == "lk_expr_data") rfl
  have hN : List.Sublist [lk_mix_hash32] lkName_fns :=
    ae_sub_filt (fun f => f.name == "lk_mix_hash32") rfl
  have hE : List.Sublist [lk_expr_mk_data, lk_expr_mk_forall] lkExpr_fns :=
    ae_sub_filt (fun f => f.name == "lk_expr_mk_data" || f.name == "lk_expr_mk_forall") rfl
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8, lk_ctor_set_uint64,
      lk_expr_data, lk_mix_hash32, lk_expr_mk_data]) (f := lk_expr_mk_forall)
    (ae_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] using
        ae_parts_sub_core (List.nil_sublist _) hO hN hE (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _)))
    (by t_kernel_rfl) lk_expr_mk_forall_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      UnivAlgLctxWpBase.lk_expr_mk_forall_ext_wp _ (ae_has_dec_extCore ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set_u64 ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_expr_data ro hnd) (sfCanonΓL1_has_mix_hash32_q ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_expr_mk_data ro hnd) xs m Q _ hs

/-! ## 1. Read-Only `LkLiveHeapInv` Helpers + `lk_has_loose_bvars_in_domain` Heap WP -/

private theorem ae_reach_mono_roots {H : LkHeapMap} {R1 R2 : BitVec 64 → Prop}
    (hsub : ∀ p, R1 p → R2 p) {q : BitVec 64} (hq : HeapReach H R1 q) : HeapReach H R2 q := by
  induction hq with
  | root hr => exact TwoZoneReach.root (hsub _ hr)
  | step _ he ih => exact TwoZoneReach.step ih he

private theorem ae_reach_mono_rcAdd1 {H : LkHeapMap} {R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : HeapReach H (rcSupp R) q) : HeapReach H (rcSupp (rcAdd1 R x)) q :=
  ae_reach_mono_roots (fun p hp => by simp only [rcSupp, rcAdd1] at hp ⊢; split <;> omega) h

private theorem ae_heapReach_mono_on {H H' : LkHeapMap} {R : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H R) H H') {q : BitVec 64} (hq : HeapReach H R q) :
    HeapReach H' R q := by
  induction hq with
  | root hr => exact TwoZoneReach.root hr
  | @step x y hx he ih =>
    refine TwoZoneReach.step ih ?_
    rcases he with ⟨t, os, sc, hc, hm⟩ |
      ⟨es, ⟨hx0, hxns, ⟨ox, ac, hox, hsz, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hm⟩
    · exact Or.inl ⟨t, os, sc, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hx hc, hm⟩
    · obtain ⟨ox', hox', hpay', htag', _, _⟩ := hle x ox hx hox
      exact Or.inr ⟨es, ⟨hx0, hxns, Or.inl ⟨ox', ac, hox', by rw [htag']; exact hsz,
        hpay'.trans hpay⟩⟩, hm⟩
    · cases hpe

private theorem ae_liveName_liveObj {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hpe

private theorem ae_liveExpr_liveObj {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : LkLiveObjAtH H p := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases h with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hpe
  | const _ _ | app _ _ | mdata _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hpe
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases h with ⟨_, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hpe
  | letE _ _ _ _ _ =>
    rcases h with ⟨_, _, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hpe

private theorem ae_lkHeapObjsMem_split_at {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj},
      addrs.Nodup → p ∈ addrs → H p = some o →
      ∃ Rem : Mem 64 → Prop, ∀ m, lkHeapObjsMem H addrs m → (LkHeapObj.atPtr p o ⋆ Rem) m
  | [], _, _, _, hp, _ => absurd hp (by simp)
  | a :: tl, p, o, hnd, hp, ho => by
    rcases List.nodup_cons.mp hnd with ⟨_, hndTl⟩
    by_cases hap : a = p
    · subst hap
      refine ⟨lkHeapObjsMem H tl, fun m hm => ?_⟩
      dsimp only [lkHeapObjsMem] at hm; rw [ho] at hm; exact hm
    · have hpTl : p ∈ tl := by
        simp only [List.mem_cons] at hp; exact hp.resolve_left (Ne.symm hap)
      obtain ⟨Rem, hRem⟩ := ae_lkHeapObjsMem_split_at hndTl hpTl ho
      let Pa : Mem 64 → Prop :=
        match H a with | some oa => LkHeapObj.atPtr a oa | none => fun _ => False
      refine ⟨Pa ⋆ Rem, fun m hm => ?_⟩
      dsimp only [lkHeapObjsMem] at hm
      have h1 : (Pa ⋆ (LkHeapObj.atPtr p o ⋆ Rem)) m := sep_mono_r hRem hm
      fperm h1

private theorem ae_objs_ctor_sep {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop}
    {mR m : Mem 64} {p : BitVec 64} {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    {G : Mem 64 → Prop}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hmR : (lkHeapObjsMem H addrs ⋆ F) mR) (hm : (G ⋆ Eq mR) m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p t objs sc) :
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag.toNat = t ∧ hdr.other.toNat = objs.length ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ array64 (p + 8#64) objs ⋆
        bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆ R) m := by
  rcases hc with ⟨_, _, ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hpe, _⟩⟩
  · obtain ⟨Rem, hRem⟩ := ae_lkHeapObjsMem_split_at hnd ((hdom p).mp ⟨o, ho⟩) ho
    have hmO : (LkHeapObj.atPtr p o ⋆ (Rem ⋆ F)) mR := by
      have h0 := sep_mono hRem hmR; fperm h0
    have hmFull : (G ⋆ (LkHeapObj.atPtr p o ⋆ (Rem ⋆ F))) m :=
      sep_mono_r (Q' := LkHeapObj.atPtr p o ⋆ (Rem ⋆ F)) (fun _ hx => by rw [← hx]; exact hmO) hm
    dsimp only [LkHeapObj.atPtr] at hmFull; rw [hpay] at hmFull
    dsimp only [LkObjPayload.atPtr] at hmFull
    exact ⟨o.hdr, _, htag, hoth, by fperm hmFull⟩
  · cases hpe

private theorem ae_liveExpr_to_natsBound {H : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64}
    {e : LkExpr} (hInv : v2HeapInv H R) (hpR : HeapReach H (rcSupp R) p) (he : LiveExprIn H p e) :
    LkExprNatsBound e := by
  have hSub := v2HeapInv_strictSub hInv
  exact liveExprIn_to_natsBound hSub.2.1
    (liveExprIn_mono_on (fun q o hr ho => ⟨o, hSub.2.2.2 q o hr ho, rfl, rfl, rfl, rfl⟩)
      (fun _ _ hx he0 => TwoZoneReach.step hx he0) hpR he)

private theorem ae_region_to_psetHdr {p : BitVec 64} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h24 : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ F) m) :
    ∃ a b c : BitVec 64,
      (lkPsetHdrMem p a b c ⋆ region (p + 24#64) (cap - 24) ⋆ F) m := by
  have hsp := FullWpBadHdr.sf_region_split (a := p) (n₁ := 24) (n₂ := cap - 24) (m := m) (R := F)
    (by omega) (by rw [show 24 + (cap - 24) = cap by omega]; exact hm)
  obtain ⟨ws, hwsLen, hm1⟩ := FullWpL1Check.sf_region_split_u64s (n := 3) (base := p) (m := m)
    (R := region (p + 24#64) (cap - 24) ⋆ F) (by decide) (by fperm hsp)
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hwsLen
  rw [array64_cons, array64_cons, array64_cons, array64_nil] at hm1
  refine ⟨a, b, c, ?_⟩
  unfold lkPsetHdrMem
  have h8 : (8 : BitVec 64) = 8#64 := rfl
  have h16 : p + 8 + 8 = p + 16#64 := by bv_omega
  rw [h16, h8] at hm1; fperm hm1

private def v2HasLooseBVarsInDomainSpec : Spec [i64, i64, i64, i32] [i32] :=
  fun (rt, bp, _vidx, _strict, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : BitVec 64 → Nat) (bE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧ LiveExprIn H bp bE ∧ HeapReach H (rcSupp R) bp ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (res : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (res, ()) m'

private theorem ae_has_has_loose_bvars_in_domain_v2 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_has_loose_bvars_in_domain"
      v2HasLooseBVarsInDomainSpec := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    ae_sub_filt (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" ||
      f.name == "c0_mheap_realloc") (by t_kernel_rfl)
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    ae_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") (by t_kernel_rfl)
  have hE : List.Sublist [lk_expr_binder_info] lkExpr_fns :=
    ae_sub_filt (fun f => f.name == "lk_expr_binder_info") (by t_kernel_rfl)
  have hH : List.Sublist [lk_pset_init, lk_pset_destroy, lk_pset_insert] lkHashMap_fns :=
    ae_sub_filt (fun f => f.name == "lk_pset_init" || f.name == "lk_pset_destroy" ||
      f.name == "lk_pset_insert") (by t_kernel_rfl)
  have hI : List.Sublist [lk_expr_has_loose_bvar, lk_has_loose_bvars_in_domain]
      lkInstantiate_fns :=
    ae_sub_filt (fun f => f.name == "lk_expr_has_loose_bvar" ||
      f.name == "lk_has_loose_bvars_in_domain") (by t_kernel_rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_expr_binder_info, lk_pset_init, lk_pset_destroy, lk_pset_insert, lk_expr_has_loose_bvar])
    (f := lk_has_loose_bvars_in_domain)
    (ae_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] using
        ae_parts_sub_core hM hO (List.nil_sublist _) hE hH (List.nil_sublist _) hI))
    (by t_kernel_rfl) lk_has_loose_bvars_in_domain_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun ⟨rt, bp0, vidx0, strict, ⟨⟩⟩ m0 Q hs => ?_
  rcases hs with ⟨H, ext, R, b0, F, hInv, _, hb0, hb0R, hm0, hQ⟩
  have hb0Nb : LkExprNatsBound b0 := ae_liveExpr_to_natsBound hInv hb0R hb0
  have hB0 := liveExprIn_natsBound_mpzOnReach hInv.1.1 hInv.1.2.2.2.2.1 hb0
    (hInv.1.2.2.1 bp0 b0 hb0).2 hb0Nb
  let H_e := lkHeapReachPart H (Eq bp0)
  have hSubE : LkHeapStrictSub H_e H (Eq bp0) := lkHeapReachPart_strictSub hB0
  have hpayWfFull : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
    obtain ⟨_, _, _, _, _, _, _, hwfO, _, _, _⟩ := lkAlgRc_split_multiHeap hm0
    exact hwfO
  let H_x := lkExprSubHeap H_e
  have hSubX : ∀ p o, H_x p = some o → H p = some o := fun p o hp =>
    hSubE.1 p o (lkExprSubHeap_sub p o hp)
  have hmpzX : LkHeapMpzBoundWf H_x := lkExprSubHeap_mpzBound hSubE.2.1
  obtain ⟨regs0, live0, addrsH, mR, Fsub, hndH, hdomH, hwfH, hpayWf, hmMH0, hmR, _, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hInv.1.1 hSubX hmpzX hm0
  have hb0X : LiveExprIn H_x bp0 b0 :=
    lkExprSubHeap_liveExpr (liveExprIn_mono_on
      (fun q o hr ho => ⟨o, hSubE.2.2.2 q o hr ho, rfl, rfl, rfl, rfl⟩)
      (fun _ _ hx he => TwoZoneReach.step hx he) (TwoZoneReach.root rfl) hb0)
  have htcX : LkHeapTcWf 0 H_x :=
    lkExprSubHeap_tcWf hSubE hInv.1.1 hInv.1.2.1 hpayWfFull hInv.1.2.2.1
  have hQ0 : ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom regs0 regs' → (MultiHeapInv rt regs' live0 ⋆ emp ⋆ Eq mR) m' →
      (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) → Q (res, ()) m' :=
    fun res regs' m' _ hm' hres =>
      hQ res m' hres (hRep regs' m' (by fperm hm'))
  have hMalloc := FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd
  have hRealloc := FullWpL1Env2.sfCanonΓL1_has_mheap_realloc ro hnd
  have hFree := FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  have hBI := sfCanonΓL1_has_expr_binder_info ro hnd
  have hHasBVar := ae_has_expr_has_loose_bvar_heap ro hnd
  have hPsetInit := sfCanonΓL1_has_pset_init ro hnd
  have hPsetIns := sfCanonΓL1_has_pset_insert_strong ro hnd
  have hPsetDest := sfCanonΓL1_has_pset_destroy ro hnd
  dsimp [lk_has_loose_bvars_in_domain]; unfold Func.wp lk_has_loose_bvars_in_domain_body
  apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
  refine ⟨regs0, live0, emp ⋆ Eq mR, by rw [emp_sep]; exact hmMH0, ?_⟩
  rintro psRaw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, psCap, hgeom1, hps0, _, hpsGe, hpsLt, _, _, _,
    hlivePS, hm1⟩)
  · have hq := hQ0 2#32 regs0 m1 (SameRegionsGeom.refl regs0) (by fperm hm1) (Or.inr (Or.inr rfl))
    clear hQ0 hQ; sym => fsteps
  have hps24 : 24 ≤ psCap := by simpa using hpsGe
  obtain ⟨eInit, cInit, lInit, hm1p⟩ := ae_region_to_psetHdr hps24 (by omega) (by fperm hm1)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hPsetInit; dsimp only [vals, Arg.val, lkPsetInitSpec]
  refine ⟨eInit, cInit, lInit, region (psRaw + 24#64) (psCap - 24) ⋆
    MultiHeapInv rt regs1 (AllocMap.insert live0 psRaw psCap) ⋆ emp ⋆ Eq mR,
    by fperm hm1p, fun m2 hm2 => ?_⟩
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
  refine ⟨regs1, AllocMap.insert live0 psRaw psCap, lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆
    region (psRaw + 24#64) (psCap - 24) ⋆ emp ⋆ Eq mR, by fperm hm2, ?_⟩
  rintro raw m3 (⟨rfl, _, hm3⟩ | ⟨regs2, stkCap0, hgeom2, hstk0, _, hstkGe, _, _, _, hstkFit,
    hliveStk1, hm3⟩)
  · sym => fsteps_nogrp; ftactic =>
    exact aePsetBuf_oom_cleanup hFree hPsetDest hgeom1 hps0 hlivePS hps24 (by omega)
      (by fperm hm3) (fun r m' hg hm' => hQ0 2#32 r m' hg (by fperm hm') (Or.inr (Or.inr rfl)))
  have hstk256 : 256 ≤ stkCap0 := by
    simpa [show ((16 : BitVec 64) <<< (4 : BitVec 64)).toNat = 256 by decide] using hstkGe
  obtain ⟨hnePS, hliveStk0, hpb0Wf, bs0, v0, v1, hbs0Len, hsp0a⟩ :=
    aePsetBuf_stk_init_prep hps24 (by omega) (by omega) hstkFit hliveStk1 (by fperm hm3)
  let pb0 : AePsetBuf := (0#64, 0#64, 0#64, [], 0); clear hm3
  c0_hsteps_nogrp; refine wp_store_cell64 (by
    fperm hsp0a : (cell64 (raw + 0#64) v0 ⋆ (cell64 (raw + 8#64) v1 ⋆
      bytes raw (bytes64 (aePairWords ([] : AePairWork))) ⋆
      bytes (raw + 16#64) (bs0.drop 16) ⋆
      MultiHeapInv rt regs2 (aePLive live0 psRaw psCap raw stkCap0 pb0) ⋆
      aePsetMem psRaw psCap pb0 ⋆ Eq mR)) m3) fun m4 hm4 => ?_
  c0_hsteps_nogrp; refine wp_store_cell64 (by
    fperm hm4 : (cell64 (raw + 8#64) v1 ⋆ (cell64 (raw + 0#64) bp0 ⋆
      bytes raw (bytes64 (aePairWords ([] : AePairWork))) ⋆
      bytes (raw + 16#64) (bs0.drop 16) ⋆
      MultiHeapInv rt regs2 (aePLive live0 psRaw psCap raw stkCap0 pb0) ⋆
      aePsetMem psRaw psCap pb0 ⋆ Eq mR)) m4) fun m5 hm5 => ?_
  c0_hsteps_nogrp; have hm5'' : aePsetStkMem rt psRaw raw regs2 live0 psCap stkCap0 pb0
      (aePairBs [(bp0, vidx0, b0)] (bs0.drop 16)) mR m5 := by
    unfold aePsetStkMem
    rw [show [(bp0, vidx0, b0)] = [] ++ [(bp0, vidx0, b0)] from rfl, aePairBuf_eq raw bp0 vidx0 b0
      [] (bs0.drop 16) (by simp [List.length_drop]; omega)]
    dsimp only [Arg.val] at hm5
    fperm hm5
  clear hm0 hmMH0 hm1 hm1p hm2 hm4 hm5 hsp0a
  refine wp_while_record_break (β := AePsetBrkSt) (α := AePsetLoopSt)
    (fun b => (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, ()))
    (fun b => SameRegionsGeom regs0 b.2.2.2.2.2.1 ∧ b.2.1 ≠ 0#64 ∧ b.2.1 ≠ psRaw ∧
      live0 b.2.1 = none ∧ b.2.2.2.2.2.2.2.2.length = b.2.2.2.2.2.2.1 ∧
      aePsetWf psRaw psCap live0 b.2.1 b.2.2.2.2.2.2.2.1 ∧
      (b.2.2.2.1 = 0#32 ∨ b.2.2.2.1 = 1#32))
    (fun ⟨_, stk, _, _, _, regs, stkCap, pb, bs⟩ =>
      aePsetStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR)
    (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => aeForallPow3Sum s.2.2.2.2.2.2.1)
    (fun ⟨cap, stk, top, regs, stkCap, pb, st, tail⟩ =>
      aePsetStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail ∧
      ∀ x ∈ st, LiveExprIn H_x x.1 x.2.2)
    (fun ⟨_, stk, _, regs, stkCap, pb, st, tail⟩ =>
      aePsetStkMem rt psRaw stk regs live0 psCap stkCap pb (aePairBs st tail) mR) emp ?_ ?_ ?_
  · rintro _B b mB ⟨hgeB, hstkB, hneB, hlvB, hblB, hpbB, hf01⟩ hmB
    rw [sep_emp] at hmB; dsimp only at hmB; simp only [Blocks.get]
    exact aePsetBuf_brk_wp hFree hPsetDest hps0 hlivePS hps24 (by omega)
      hgeB hstkB hneB hlvB hblB hpbB hf01 hmB
      (fun res regs' m' hg hm' hres => hQ0 res regs' m' hg (by fperm hm') hres)
  · rintro _B _L ⟨cap, stk, top, regs, stkCap, pb, st, tail⟩ mL hBrk ih ⟨hwf, hstLive⟩ hmL
    rw [sep_emp] at hmL; dsimp only at hmL; simp only [Blocks.get]
    by_cases htopZ : top = 0#64
    · subst htopZ
      have hnil : st = [] := List.eq_nil_of_length_eq_zero hwf.2.2.2.2.2.1
      subst hnil
      have hB0 := hBrk
        (cap, stk, 0#64, 0#32, 0#32, regs, stkCap, pb, aePairBs ([] : AePairWork) tail)
        mL ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, aePsetStkWf_bsLen hwf, hwf.2.2.2.2.1,
          Or.inl rfl⟩ (by rw [sep_emp]; exact hmL)
      clear ih hBrk; c0_hsteps; exact hB0
    have hugt : (0#64 : BitVec 64).ult top = true := by
      have hp : 0 < top.toNat := Nat.pos_of_ne_zero fun h => htopZ (BitVec.eq_of_toNat_eq h)
      simp [BitVec.ult, hp]
    obtain ⟨stInit, curP, cv, cur, rfl, htopSub, haddr0, haddr1, hwf1, hpop, hmL_norm⟩ :=
      aePsetBuf_pop_step htopZ hwf hmL
    let tail1 := Int.toBytes 8 curP.toInt ++ Int.toBytes 8 cv.toInt ++ tail
    have hcurL : LiveExprIn H_x curP cur := hstLive (curP, cv, cur) (by simp)
    have hstInitL : ∀ x ∈ stInit, LiveExprIn H_x x.1 x.2.2 :=
      fun x hx => hstLive x (List.mem_append_left _ hx)
    have hmeasDrop : aeForallPow3Sum stInit < aeForallPow3Sum (stInit ++ [(curP, cv, cur)]) := by
      rw [aeForallPow3Sum_append]; simp only [aeForallPow3Sum]
      have : 0 < 3 ^ lkForallDepth cur := Nat.pow_pos (by decide); omega
    have mkBrk : ∀ {regs' pb' m'} (found' oom' : BitVec 32),
        aePsetStkWf regs0 regs' live0 psRaw cap stk (top - 1#64) psCap stkCap pb' stInit tail1 →
        (found' = 0#32 ∨ found' = 1#32) →
        aePsetStkMem rt psRaw stk regs' live0 psCap stkCap pb' (aePairBs stInit tail1) mR m' →
        _B (cap, stk, top - 1#64, found', oom', ()) m' :=
      fun {regs' pb' m'} found' oom' hw hf01 hm' =>
        hBrk (cap, stk, top - 1#64, found', oom', regs', stkCap, pb', aePairBs stInit tail1) m'
          ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, aePsetStkWf_bsLen hw, hw.2.2.2.2.1, hf01⟩
          (by rw [sep_emp]; exact hm')
    clear hmL; c0_hsteps_nogrp
    have haddr0' : stk + (top - 1) <<< 1 * 8 = stk + BitVec.ofNat 64 (16 * stInit.length) := haddr0
    have haddr1' :
        stk + ((top - 1) <<< 1 + 1) * 8 = stk + BitVec.ofNat 64 (16 * stInit.length + 8) :=
      haddr1
    refine wp_load_cell64 (by dsimp only [Arg.val]; rw [haddr0']; fperm hpop) ?_
    c0_hsteps_nogrp
    refine wp_load_cell64 (by dsimp only [Arg.val]; rw [haddr1']; fperm hpop) ?_
    clear hpop
    apply wp_call_of_spec; apply hPsetIns; dsimp only [vals, Arg.val]
    refine aePsetBuf_insert_step hwf1.2.2.2.2.1 (R := bytes stk (aePairBs stInit tail1) ⋆ Eq mR)
      (by unfold aePsetStkMem at hmL_norm; fperm hmL_norm)
      fun r regs1 pb1 m1 hgeom1 hpb1Wf hm1 hres => ?_
    have hwf01 := aePsetStkWf_upd hwf1 (SameRegionsGeom.trans hwf1.1 hgeom1) hpb1Wf
    rcases hres with rfl | rfl | rfl
    · have hB := mkBrk 0#32 1#32 hwf01 (Or.inl rfl) (by unfold aePsetStkMem; fperm hm1)
      clear ih hBrk; c0_hsteps; exact hB
    · have hih := ih (cap, stk, top - 1#64, regs1, stkCap, pb1, stInit, tail1) m1 hmeasDrop
        ⟨hwf01, hstInitL⟩ (by rw [sep_emp]; unfold aePsetStkMem; fperm hm1)
      clear ih hBrk; c0_hsteps; exact hih
    have hm1_norm : aePsetStkMem rt psRaw stk regs1 live0 psCap stkCap pb1 (aePairBs stInit tail1)
        mR m1 := by unfold aePsetStkMem; fperm hm1
    have hm1_R : ((MultiHeapInv rt regs1 (aePLive live0 psRaw psCap stk stkCap pb1) ⋆
        bytes stk (aePairBs stInit tail1) ⋆ aePsetMem psRaw psCap pb1) ⋆ Eq mR) m1 := by
      unfold aePsetStkMem at hm1_norm; fperm hm1_norm
    clear hmL_norm hm1
    c0_hsteps_nogrp
    refine wp_join_state (ts := [i64, i64, i64, i32, i32])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × List RegionEntry × Nat × AePairWork × List UInt8)
      (fun s => (s.1, s.2.1, s.2.2.1, 0#32, 0#32, ()))
      (fun ⟨cap', stk', top', regs', stkCap', st', tail'⟩ m' =>
        aeForallPow3Sum st' < aeForallPow3Sum (stInit ++ [(curP, cv, cur)]) ∧
        aePsetStkWf regs0 regs' live0 psRaw cap' stk' top' psCap stkCap' pb1 st' tail' ∧
        (∀ x ∈ st', LiveExprIn H_x x.1 x.2.2) ∧
        aePsetStkMem rt psRaw stk' regs' live0 psCap stkCap' pb1 (aePairBs st' tail') mR m')
      (fun _ ⟨c', s', t', r', sc', st', tl'⟩ m' ⟨hm, hwf', hxm, hmem'⟩ =>
        ih (c', s', t', r', sc', pb1, st', tl') m' hm ⟨hwf', hxm⟩ (by rw [sep_emp]; exact hmem'))
      (fun _ hJ2 => ?_)
    by_cases hIsForall : ∃ nm dom body bi, cur = .forallE nm dom body bi
    · rcases hIsForall with ⟨nm, dom, body, bi, rfl⟩
      rcases hcurL with ⟨nmP, domP, bodyP, hcF, _, hdomL, hbodyL⟩
      obtain ⟨hdrF, _, htF, hothF, hmF⟩ := ae_objs_ctor_sep hndH hdomH hmR hm1_R hcF
      rw [array64_cons, array64_cons, array64_cons, array64_nil] at hmF
      have ht7 : hdrF.tag.setWidth 32 = 7#32 := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, htF]; rfl)
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_right (by simp [hcF.2.1])]; refine ⟨hdrF, _, by fperm hmF, ?_⟩; rw [ht7]
      c0_hsteps_nogrp
      · apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨domP, _, (by
          rw [show curP + 8#64 + (BitVec.setWidth 64 (1 : BitVec 32) <<< 3) = curP + 8#64 + 8 by
            bv_omega]
          fperm hmF), ?_⟩
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨bodyP, _, (by
          rw [show curP + 8#64 + (BitVec.setWidth 64 (2 : BitVec 32) <<< 3) = curP + 8#64 + 8 + 8 by
            bv_omega]
          fperm hmF), ?_⟩
        obtain ⟨mMH1, mR1, hu1, hd1, hMH1, hR1⟩ := sep_iff.mp
          (by unfold aePsetStkMem at hm1_norm; fperm hm1_norm :
            (MultiHeapInv rt regs1 (aePLive live0 psRaw psCap stk stkCap pb1) ⋆
             (bytes stk (aePairBs stInit tail1) ⋆ aePsetMem psRaw psCap pb1 ⋆ Eq mR)) m1)
        apply wp_call_of_spec; apply hHasBVar
        dsimp only [vals, Arg.val, lkExprHasLooseBVarHeapSpec]
        refine ⟨0, H_x, addrsH,
          Fsub ⋆ bytes stk (aePairBs stInit tail1) ⋆ aePsetMem psRaw psCap pb1,
          dom, regs1, aePLive live0 psRaw psCap stk stkCap pb1, mR1,
          hndH, hdomH, hwfH, hpayWf, htcX,
          sep_iff.mpr ⟨mMH1, mR1, hu1, hd1, hMH1, rfl⟩,
          (by have h0 := sep_mono_r (fun _ hx => hx ▸ hmR)
                (by fperm hR1 : ((bytes stk (aePairBs stInit tail1) ⋆ aePsetMem psRaw psCap pb1) ⋆
                  Eq mR) mR1); fperm h0),
          hdomL, fun h regs2 m2 hgeom2 hm2 _ => ?_⟩
        have hwf02 := aePsetStkWf_upd hwf01 (SameRegionsGeom.trans hwf01.1 hgeom2) hwf01.2.2.2.2.1
        have hm2_norm : aePsetStkMem rt psRaw stk regs2 live0 psCap stkCap pb1
            (aePairBs stInit tail1)
            mR m2 := by
          unfold aePsetStkMem; have h0 := sep_mono_r (fun _ hx => hx ▸ hR1) hm2; fperm h0
        have hm2_R : ((MultiHeapInv rt regs2 (aePLive live0 psRaw psCap stk stkCap pb1) ⋆
            bytes stk (aePairBs stInit tail1) ⋆ aePsetMem psRaw psCap pb1) ⋆ Eq mR) m2 := by
          unfold aePsetStkMem at hm2_norm; fperm hm2_norm
        by_cases hh2 : h = 2#32
        · subst hh2
          have hB := mkBrk 0#32 1#32 hwf02 (Or.inl rfl) hm2_norm
          clear ih hBrk hJ2; c0_hsteps; exact hB
        · c0_hsteps_nogrp
          refine wp_join_state (ts := [i32, i32]) (α := BitVec 32) (fun pz => (0#32, pz, ()))
            (fun _ m' => m' = m2)
            (fun _ pz m' hmeq => ?_) (fun _ hJ3 => ?_)
          · subst hmeq
            refine wp_join_state (ts := [i64, i64, i32])
              (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × List UInt8)
              (fun s => (s.1, s.2.1, 0#32, ()))
              (fun ⟨cap', stk', regs3, stkCap', tail'⟩ m3 =>
                aePsetStkWf regs0 regs3 live0 psRaw cap' stk' (top - 1#64) psCap stkCap' pb1 stInit
                  tail' ∧ (top - 1#64).toNat + 2 ≤ cap'.toNat ∧
                aePsetStkMem rt psRaw stk' regs3 live0 psCap stkCap' pb1 (aePairBs stInit tail')
                  mR m3) ?_ ?_
            · rintro _ ⟨cap', stk', regs3, stkCap', tail'⟩ m3 ⟨hwf3, htop2, hm3⟩
              dsimp only [Blocks.get]; have hcapLe3 := hwf3.2.2.2.2.2.2.2.2.1
              have hstkCapLe3 := hwf3.2.2.2.2.2.2.2.2.2.1
              have htotLen3 := hwf3.2.2.2.2.2.2.2.2.2.2.1
              have hfit3 := hwf3.2.2.2.2.2.2.2.2.2.2.2
              have htop1 : (top - 1#64 + 1#64).toNat = stInit.length + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, htopSub,
                  Nat.mod_eq_of_lt (by omega)]
              have htop2' : (top - 1#64 + 1#64 + 1#64).toNat = stInit.length + 2 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, htop1,
                  Nat.mod_eq_of_lt (by omega)]
              let G3 := MultiHeapInv rt regs3 (aePLive live0 psRaw psCap stk' stkCap' pb1) ⋆
                aePsetMem psRaw psCap pb1 ⋆ Eq mR
              have hm3G : (bytes stk' (aePairBs stInit tail') ⋆ G3) m3 := by
                unfold aePsetStkMem at hm3; dsimp only [G3]; fperm hm3
              have htl32 : 32 ≤ tail'.length := by omega
              refine aePairBufPush1StepAdd (pb := cv) (x := body) htopSub.symm
                (by omega) (by omega) (by omega) hm3G fun m4 hm4 => ?_
              have hpowPos : 0 < 3 ^ lkForallDepth body := Nat.pow_pos (by decide)
              have hpow3 : 3 ^ lkForallDepth (.forallE nm dom body bi) =
                  3 ^ lkForallDepth body * 3 := by simp [lkForallDepth, Nat.pow_succ]
              refine wp_join_state1 (t := i64) (α := BitVec 64 × AePairWork × List UInt8)
                (fun s => s.1)
                (fun ⟨top', st', tail''⟩ m' =>
                  aeForallPow3Sum st' < aeForallPow3Sum (stInit ++ [(curP, cv,
                    .forallE nm dom body bi)]) ∧
                  aePsetStkWf regs0 regs3 live0 psRaw cap' stk' top' psCap stkCap' pb1 st' tail'' ∧
                  (∀ x ∈ st', LiveExprIn H_x x.1 x.2.2) ∧
                  aePsetStkMem rt psRaw stk' regs3 live0 psCap stkCap' pb1 (aePairBs st' tail'')
                    mR m')
                (fun _ ⟨t', st', tl''⟩ m' h => hJ2 (cap', stk', t', regs3, stkCap', st', tl'') m' h)
                (fun _ hJp => ?_)
              by_cases hpz0 : pz = 0#32
              · subst hpz0
                have hgo := hJp (top - 1#64 + 1#64, stInit ++ [(bodyP, cv + 1#64, body)],
                  tail'.drop 16) m4
                  ⟨by rw [aeForallPow3Sum_append, aeForallPow3Sum_append]
                      simp only [aeForallPow3Sum, hpow3]; omega,
                   ⟨hwf3.1, hwf3.2.1, hwf3.2.2.1, hwf3.2.2.2.1, hwf3.2.2.2.2.1, by simp [htop1],
                    by rw [htop1]; omega, hwf3.2.2.2.2.2.2.2.1, hcapLe3, hstkCapLe3,
                    by simp [List.length_drop]; omega, hfit3⟩,
                   fun x hx => (List.mem_append.mp hx).elim (hstInitL x)
                     (fun hR => by simp at hR; subst hR; exact hbodyL),
                   by unfold aePsetStkMem; dsimp only [G3] at hm4; fperm hm4⟩
                clear hJp; c0_hsteps; exact hgo
              · c0_hsteps_nogrp
                exact aePairBufPush1Step (top := top - 1#64 + 1#64) (pbArg := Arg.imm 0)
                  (x := body) (by simp [htop1]) (by rw [htop1]; omega)
                  (by rw [List.length_drop]; omega)
                  (by simp [List.length_drop]; omega) hm4
                  fun m5 hm5 => hJp (top - 1#64 + 1#64 + 1#64,
                    stInit ++ [(bodyP, cv + 1#64, body), (bodyP, 0#64, body)],
                    (tail'.drop 16).drop 16) m5
                    ⟨by rw [aeForallPow3Sum_append, aeForallPow3Sum_append]
                        simp only [aeForallPow3Sum, hpow3]; omega,
                     ⟨hwf3.1, hwf3.2.1, hwf3.2.2.1, hwf3.2.2.2.1, hwf3.2.2.2.2.1,
                      by simp [htop2'], by rw [htop2']; omega, hwf3.2.2.2.2.2.2.2.1, hcapLe3,
                      hstkCapLe3, by simp [List.length_drop]; omega, hfit3⟩,
                     fun x hx => (List.mem_append.mp hx).elim (hstInitL x) (fun hR => by
                       simp at hR; rcases hR with rfl | rfl <;> exact hbodyL),
                     by unfold aePsetStkMem; dsimp only [G3, Arg.val] at hm5
                        rw [List.append_assoc] at hm5; fperm hm5⟩
            · intro _ hJre
              exact aePsetPairRealloc2 hRealloc hwf02 hm2_norm
                (fun _ hmB => mkBrk 0#32 1#32 hwf02 (Or.inl rfl) hmB)
                (fun cap' stk' regs3 stkCap' tail' m3 hwf3 htop2 hm3 =>
                  hJre (cap', stk', regs3, stkCap', tail') m3 ⟨hwf3, htop2, hm3⟩)
          · by_cases hh0 : h = 0#32
            · subst hh0
              have hgo := hJ3 0#32 m2 rfl
              clear hJ3; c0_hsteps; exact hgo
            · obtain ⟨hdrF2, _, htF2, hothF2, hmF2⟩ :=
                ae_objs_ctor_sep hndH hdomH hmR hm2_R hcF
              have hbiOff : curP + BitVec.ofNat 64 (8 + [nmP, domP, bodyP].length * 8) =
                  curP + 32#64 := by change curP + 32#64 = curP + 32#64; rfl
              rw [hbiOff, ae_bytes_append _ _ _ (by simp [scalarToBytes]; decide)] at hmF2
              have hbiCell : bytes (curP + 32#64 + BitVec.ofNat 64 (scalarToBytes i64
                  (LkExpr.forallE nm dom body bi).data).length) [bi.toU8.toNat.toUInt8] =
                  cell (t := i8) (curP + 40#64) bi.toU8 := by
                have h40 : curP + 32#64 + BitVec.ofNat 64
                    (scalarToBytes i64 (LkExpr.forallE nm dom body bi).data).length =
                    curP + 40#64 := by
                  change curP + 32#64 + 8#64 = curP + 40#64; bv_omega
                rw [h40]; unfold bytes cell; dsimp only [Ty.bytes, Ty.size, toBits, scalarToBytes]
                congr 1; congr 1; cases bi <;> decide
              rw [hbiCell] at hmF2
              c0_hsteps_nogrp
              obtain ⟨R_bi2, hmF2_bi⟩ : ∃ R, (LeanObjHdr.bytesRep.atPtr curP hdrF2 ⋆
                  cell (t := i8) (curP + 40#64) bi.toU8 ⋆ R) m2 := ⟨_, by fperm hmF2⟩
              apply wp_call_of_spec; apply hBI; dsimp only [vals, Arg.val, lkExprBinderInfoSpec]
              refine ⟨hcF.2.1, hdrF2, R_bi2, ?_⟩
              rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq (by rw [htF2]; rfl)))]
              refine ⟨bi.toU8, hmF2_bi, ?_⟩
              by_cases hbi0 : bi.toU8.setWidth 32 = 0#32
              · rw [hbi0]
                have hB := mkBrk 1#32 0#32 hwf02 (Or.inr rfl) hm2_norm
                clear ih hBrk hJ2 hJ3; c0_hsteps; exact hB
              · have hgo := hJ3 1#32 m2 rfl
                clear hJ3; c0_hsteps; exact hgo
    · have hNot7 : ∃ (hdr : LeanObjHdr) (Rc : Mem 64 → Prop),
          isTaggedScalar curP = false ∧ hdr.tag.setWidth 32 ≠ 7#32 ∧
          (LeanObjHdr.bytesRep.atPtr curP hdr ⋆ Rc) m1 := by
        cases cur with
        | forallE nm d b bi => exact absurd ⟨nm, d, b, bi, rfl⟩ hIsForall
        | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
          rcases hcurL with ⟨_, hc, _⟩
          obtain ⟨hdr, Rc, ht, _, hmC⟩ := ae_objs_ctor_sep hndH hdomH hmR hm1_R hc
          exact ⟨hdr, _, hc.2.1, fun h => by
            have := congrArg BitVec.toNat h; rw [BitVec.toNat_setWidth, ht] at this; simp at this,
            by fperm hmC⟩
        | const _ _ | app _ _ | mdata _ _ =>
          rcases hcurL with ⟨_, _, hc, _⟩
          obtain ⟨hdr, Rc, ht, _, hmC⟩ := ae_objs_ctor_sep hndH hdomH hmR hm1_R hc
          exact ⟨hdr, _, hc.2.1, fun h => by
            have := congrArg BitVec.toNat h; rw [BitVec.toNat_setWidth, ht] at this; simp at this,
            by fperm hmC⟩
        | lam _ _ _ _ | proj _ _ _ =>
          rcases hcurL with ⟨_, _, _, hc, _⟩
          obtain ⟨hdr, Rc, ht, _, hmC⟩ := ae_objs_ctor_sep hndH hdomH hmR hm1_R hc
          exact ⟨hdr, _, hc.2.1, fun h => by
            have := congrArg BitVec.toNat h; rw [BitVec.toNat_setWidth, ht] at this; simp at this,
            by fperm hmC⟩
        | letE _ _ _ _ _ =>
          rcases hcurL with ⟨_, _, _, _, hc, _⟩
          obtain ⟨hdr, Rc, ht, _, hmC⟩ := ae_objs_ctor_sep hndH hdomH hmR hm1_R hc
          exact ⟨hdr, _, hc.2.1, fun h => by
            have := congrArg BitVec.toNat h; rw [BitVec.toNat_setWidth, ht] at this; simp at this,
            by fperm hmC⟩
      obtain ⟨hdrE, RcE, hnsE, hne7, hmHE⟩ := hNot7
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_right (by simp [hnsE])]; refine ⟨hdrE, RcE, hmHE, ?_⟩
      c0_hsteps_nogrp
      rintro ⟨_Jexit2, ⟨⟩⟩ ⟨hJexit2, _⟩; dsimp only [Blocks.get] at hJexit2
      by_cases hst0 : strict = 0#32
      · subst hst0; c0_hsteps_nogrp
        obtain ⟨mMH1, mR1, hu1, hd1, hMH1, hR1⟩ := sep_iff.mp
          (by unfold aePsetStkMem at hm1_norm; fperm hm1_norm :
            (MultiHeapInv rt regs1 (aePLive live0 psRaw psCap stk stkCap pb1) ⋆
             (bytes stk (aePairBs stInit tail1) ⋆ aePsetMem psRaw psCap pb1 ⋆ Eq mR)) m1)
        apply wp_call_of_spec; apply hHasBVar
        dsimp only [vals, Arg.val, lkExprHasLooseBVarHeapSpec]
        refine ⟨0, H_x, addrsH,
          Fsub ⋆ bytes stk (aePairBs stInit tail1) ⋆ aePsetMem psRaw psCap pb1,
          cur, regs1, aePLive live0 psRaw psCap stk stkCap pb1, mR1,
          hndH, hdomH, hwfH, hpayWf, htcX,
          sep_iff.mpr ⟨mMH1, mR1, hu1, hd1, hMH1, rfl⟩,
          (by have h0 := sep_mono_r (fun _ hx => hx ▸ hmR)
                (by fperm hR1 : ((bytes stk (aePairBs stInit tail1) ⋆ aePsetMem psRaw psCap pb1) ⋆
                  Eq mR) mR1); fperm h0),
          hcurL, fun h regs2 m2 hgeom2 hm2 _ => ?_⟩
        have hwf02 := aePsetStkWf_upd hwf01 (SameRegionsGeom.trans hwf01.1 hgeom2) hwf01.2.2.2.2.1
        have hm2_norm : aePsetStkMem rt psRaw stk regs2 live0 psCap stkCap pb1
            (aePairBs stInit tail1) mR m2 := by
          unfold aePsetStkMem; have h0 := sep_mono_r (fun _ hx => hx ▸ hR1) hm2; fperm h0
        by_cases hh2 : h = 2#32
        · subst hh2
          have hB := mkBrk 0#32 1#32 hwf02 (Or.inl rfl) hm2_norm
          clear ih hBrk hJ2 hJexit2; c0_hsteps; exact hB
        · by_cases hh0 : h = 0#32
          · subst hh0
            have hgo := hJexit2 (0#32, 0#32, ()) m2 (by
              have hg := hJ2 (cap, stk, top - 1#64, regs2, stkCap, stInit, tail1) m2
                ⟨hmeasDrop, hwf02, hstInitL, hm2_norm⟩
              clear ih hBrk hJ2 hJexit2; c0_hsteps; exact hg)
            clear ih hBrk hJ2 hJexit2; c0_hsteps; exact hgo
          · have hB := mkBrk 1#32 0#32 hwf02 (Or.inr rfl) hm2_norm
            clear ih hBrk hJ2 hJexit2; c0_hsteps; exact hB
      · have hgo := hJexit2 (0#32, 0#32, ()) m1 (by
          have hg := hJ2 (cap, stk, top - 1#64, regs1, stkCap, stInit, tail1) m1
            ⟨hmeasDrop, hwf01, hstInitL, hm1_norm⟩
          clear ih hBrk hJ2 hJexit2; c0_hsteps; exact hg)
        clear ih hBrk hJ2 hJexit2; c0_hsteps; exact hgo
  · intro _ _ _ hL; dsimp only [wp]
    exact hL (16#64, raw, 1#64, regs2, stkCap0, pb0, [(bp0, vidx0, b0)], bs0.drop 16) m5
      ⟨⟨SameRegionsGeom.trans hgeom1 hgeom2, hstk0, hnePS, hliveStk0, hpb0Wf, rfl,
        by decide, by decide, by decide, by change 16 * 16 ≤ stkCap0; omega,
        by change 16 * 1 + (bs0.drop 16).length = stkCap0; rw [List.length_drop, hbs0Len]; omega,
        hstkFit⟩,
       fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hb0X⟩
      (by rw [sep_emp]; exact hm5'')

/-! ## 2. Exact-RC `lk_expr_update_binding_bi`, `lk_expr_infer_implicit_n`,
& `lk_expr_infer_implicit` -/

private theorem ae_bytes64_len (ws : List (BitVec 64)) : (bytes64 ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    have h1 : bytes64 (w :: tl) = Int.toBytes 8 w.toInt ++ bytes64 tl := rfl
    rw [h1, List.length_append, Int.toBytes_length, ih, List.length_cons]; omega

private theorem ae_bytes64_append (a b : List (BitVec 64)) :
    bytes64 (a ++ b) = bytes64 a ++ bytes64 b := by
  induction a with
  | nil => rfl
  | cons w tl ih =>
    have h1 : bytes64 (w :: (tl ++ b)) = Int.toBytes 8 w.toInt ++ bytes64 (tl ++ b) := rfl
    have h2 : bytes64 (w :: tl) = Int.toBytes 8 w.toInt ++ bytes64 tl := rfl
    rw [List.cons_append, h1, h2, ih, List.append_assoc]

private theorem ae_extFramed_insert_buf {ext : AllocMap} {p : BitVec 64} {cap : Nat}
    {F : Mem 64 → Prop} {bs : List UInt8}
    (hp0 : p ≠ 0#64) (hcapPos : 0 < cap) (hlen : bs.length = cap) (hFr : LkExtFramed ext F) :
    LkExtFramed (AllocMap.insert ext p cap) (bytes p bs ⋆ F) := by
  intro q c hqc m hm
  obtain ⟨mB, mF, hu, _, hB, hF⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]
  by_cases hqp : q = p
  · subst hqp; left
    unfold bytes at hB; rw [← hB, mem_At_iff]; exact ⟨0, by omega, by simp⟩
  · right; rw [AllocMap.insert_ne _ hqp] at hqc; exact hFr q c hqc mF hF

private theorem ae_u64buf_push_prep {stk top : BitVec 64} {ws : List (BitVec 64)}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (htop : ws.length = top.toNat) (htopLt : top.toNat < 2 ^ 60) (ht8 : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 ws ++ tail) ⋆ F) m) :
    ∃ old : BitVec 64,
      (cell64 (stk + top * 8#64) old ⋆
       bytes stk (bytes64 ws) ⋆
       bytes (stk + top * 8#64 + 8#64) (tail.drop 8) ⋆ F) m ∧
      ∀ v m',
        (cell64 (stk + top * 8#64) v ⋆
         bytes stk (bytes64 ws) ⋆
         bytes (stk + top * 8#64 + 8#64) (tail.drop 8) ⋆ F) m' →
        (bytes stk (bytes64 (ws ++ [v]) ++ tail.drop 8) ⋆ F) m' := by
  have hsh : stk + BitVec.ofNat 64 (bytes64 ws).length = stk + top * 8#64 := by
    rw [ae_bytes64_len, htop]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have htl : tail = tail.take 8 ++ tail.drop 8 := (List.take_append_drop 8 tail).symm
  have hlen8 : (tail.take 8).length = 8 := by rw [List.length_take]; omega
  rw [htl, ae_bytes_append _ _ _ (by
      rw [ae_bytes64_len, List.length_append, hlen8, List.length_drop]; omega),
    ae_bytes_append _ _ _ (by rw [hlen8, List.length_drop]; omega), hsh, hlen8] at hm
  have hsh8 : stk + top * 8#64 + BitVec.ofNat 64 8 = stk + top * 8#64 + 8#64 := rfl
  rw [hsh8] at hm
  obtain ⟨old, hcell⟩ : ∃ old : BitVec 64, bytes (stk + top * 8#64) (tail.take 8) =
      cell64 (stk + top * 8#64) old := by
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (tail.take 8)), ?_⟩
    change bytes (stk + top * 8#64) (tail.take 8) =
      bytes (stk + top * 8#64) (Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (tail.take 8))).toInt)
    have hEq := Int.toBytes_ofBytes_all (tail.take 8); rw [hlen8] at hEq
    rw [toBytes_ofInt_eq, hEq]
  rw [hcell] at hm
  refine ⟨old, by fperm hm, fun v m' hm' => ?_⟩
  have hcellV : cell64 (stk + top * 8#64) v = bytes (stk + top * 8#64) (bytes64 [v]) := by
    change bytes (stk + top * 8#64) (Int.toBytes 8 v.toInt) =
      bytes (stk + top * 8#64) (Int.toBytes 8 v.toInt ++ [])
    rw [List.append_nil]
  rw [hcellV] at hm'
  have hfit1 : (bytes64 ws).length + (bytes64 [v] ++ tail.drop 8).length ≤ 2 ^ 64 := by
    rw [ae_bytes64_len, List.length_append, ae_bytes64_len, List.length_drop]; simp; omega
  have hfit2 : (bytes64 [v]).length + (tail.drop 8).length ≤ 2 ^ 64 := by
    rw [ae_bytes64_len, List.length_drop]; simp; omega
  rw [ae_bytes64_append, List.append_assoc, ae_bytes_append _ _ _ hfit1,
    ae_bytes_append _ _ _ hfit2, hsh, ae_bytes64_len, (show [v].length = 1 from rfl),
    (show 8 * 1 = 8 from rfl), hsh8]
  fperm hm'

private theorem ae_u64buf_pop_prep {stk top : BitVec 64} {ws : List (BitVec 64)} {x : BitVec 64}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (htop : ws.length = (top - 1#64).toNat) (htopLt : (top - 1#64).toNat < 2 ^ 60)
    (hfit : 8 * (ws.length + 1) + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 (ws ++ [x]) ++ tail) ⋆ F) m) :
    (cell64 (stk + (top - 1#64) * 8#64) x ⋆
     bytes stk (bytes64 ws) ⋆
     bytes (stk + (top - 1#64) * 8#64 + 8#64) tail ⋆ F) m ∧
    (bytes stk (bytes64 ws ++ (Int.toBytes 8 x.toInt ++ tail)) ⋆ F) m := by
  have hsh : stk + BitVec.ofNat 64 (bytes64 ws).length = stk + (top - 1#64) * 8#64 := by
    rw [ae_bytes64_len, htop]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hsh8 : stk + (top - 1#64) * 8#64 + BitVec.ofNat 64 8 =
      stk + (top - 1#64) * 8#64 + 8#64 := rfl
  have h1 : (bytes stk (bytes64 ws ++ (Int.toBytes 8 x.toInt ++ tail)) ⋆ F) m := by
    have hcat : bytes64 (ws ++ [x]) ++ tail = bytes64 ws ++ (Int.toBytes 8 x.toInt ++ tail) := by
      rw [ae_bytes64_append, List.append_assoc]
      have hx1 : bytes64 [x] = Int.toBytes 8 x.toInt := by
        change Int.toBytes 8 x.toInt ++ [] = _; rw [List.append_nil]
      rw [hx1]
    rwa [hcat] at hm
  refine ⟨?_, h1⟩
  rw [ae_bytes_append _ _ _ (by rw [ae_bytes64_len, List.length_append, Int.toBytes_length]; omega),
    ae_bytes_append _ _ _ (by rw [Int.toBytes_length]; omega), hsh, Int.toBytes_length, hsh8] at h1
  have hc : bytes (stk + (top - 1#64) * 8#64) (Int.toBytes 8 x.toInt) =
      cell64 (stk + (top - 1#64) * 8#64) x := rfl
  rw [hc] at h1; fperm h1

private theorem ae_list_snoc {α : Type} : ∀ {xs : List α}, xs ≠ [] → ∃ ys y, xs = ys ++ [y]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: tl, _ =>
    let ⟨ys, z, hz⟩ := ae_list_snoc (xs := y :: tl) (by simp)
    ⟨x :: ys, z, by simp [hz]⟩

private theorem ae_liveExpr_dataAt {rt p : BitVec 64} {H : LkHeapMap} {e : LkExpr} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p e) :
    ∃ hdr : LeanObjHdr, lkExprObjDataAt p hdr e.data m := by
  have go : ∀ {t : Nat} {objs : List (BitVec 64)} {tail : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p t objs (scalarToBytes i64 e.data ++ tail) →
      ∃ hdr : LeanObjHdr, lkExprObjDataAt p hdr e.data m := by
    intro t objs tail hc
    obtain ⟨hdr, F, _, hoth, hlen, hmC⟩ := liveCtor_sep hinv hc
    rw [ae_bytes_append _ _ _ (by simp at hlen; omega)] at hmC
    have hsh : p + BitVec.ofNat 64 (8 + objs.length * 8) =
        p + 8#64 + (hdr.other.setWidth 64 <<< 3) := by
      have hothBv : (hdr.other.setWidth 64 : BitVec 64).toNat = objs.length := by
        rw [BitVec.toNat_setWidth, hoth, Nat.mod_eq_of_lt (by have := hdr.other.isLt; omega)]
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft, hothBv,
        show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.shiftLeft_eq,
        show (2 ^ 3 : Nat) = 8 from rfl]
      have : objs.length < 256 := by rw [← hoth]; exact hdr.other.isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [hsh] at hmC
    have hc64 : bytes (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) (scalarToBytes i64 e.data) =
        cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) e.data := rfl
    rw [hc64] at hmC
    exact ⟨hdr, _, by fperm hmC⟩
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact go (tail := []) (by simpa using hc)
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact go (tail := []) (by simpa using hc)
  | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact go hc
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact go (tail := []) (by simpa using hc)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact go hc

private theorem ae_v2_of_algLe_expr {H H' : LkHeapMap} {R : BitVec 64 → Nat} {r : BitVec 64}
    {rE : LkExpr}
    (hInv : v2HeapInv H R) (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H')
    (hSt' : LkAlgHeapInvLe 0 H' (if r = 0#64 then R else rcAdd1 R r))
    (hr : r ≠ 0#64 → LiveExprIn H' r rE ∧ LkExprNatsBound rE) :
    v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) := by
  have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hInv.1.2.1 hInv.1.2.2.2.2.2.2.2 hInv.2
      (fun _ h => h) hle hSt'.2.2.2.2.1
  by_cases hr0 : r = 0#64
  · rw [ite_eq_left hr0] at hSt' ⊢; exact ⟨hSt', hBbase⟩
  · rw [ite_eq_right hr0] at hSt' ⊢
    obtain ⟨hrL, hrNb⟩ := hr hr0
    exact ⟨hSt', lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
      (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hrL (hSt'.2.2.1 r rE hrL).2 hrNb)⟩

private theorem ae_expr_mk_forall_v2 {rt nmP tyP bdP : BitVec 64} {bi : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {R : BitVec 64 → Nat} {nm : LkName} {tyE bdE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hInv : v2HeapInv H (rcAdd1 (rcAdd1 (rcAdd1 R nmP) tyP) bdP))
    (hFr : LkExtFramed ext F)
    (hnm : LiveNameIn H nmP nm) (hty : LiveExprIn H tyP tyE) (hbd : LiveExprIn H bdP bdE)
    (hnmNb : LkNameNatsBound nm) (htyNb : LkExprNatsBound tyE) (hbdNb : LkExprNatsBound bdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
      (r ≠ 0#64 → ∃ biV, LiveExprIn H' r (.forallE nm tyE bdE biV) ∧
        LkExprNatsBound (.forallE nm tyE bdE biV)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkExprMkBinderExtSpec 7 31#32 (rt, nmP, tyP, bdP, bi, ()) m Q X := by
  let biV : LkBinderInfo :=
    match (bi &&& 3#32).toNat with
    | 0 => .default | 1 => .implicit | 2 => .strictImplicit | _ => .instImplicit
  have hbiEq : (bi &&& 3#32) = biV.toU8.setWidth 32 := by
    have hlt4 : (bi &&& 3#32).toNat < 4 := by
      rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    dsimp only [biV]
    have hcases : (bi &&& 3#32) = 0#32 ∨ (bi &&& 3#32) = 1#32 ∨
        (bi &&& 3#32) = 2#32 ∨ (bi &&& 3#32) = 3#32 := by
      rcases (by omega : (bi &&& 3#32).toNat = 0 ∨ (bi &&& 3#32).toNat = 1 ∨
          (bi &&& 3#32).toNat = 2 ∨ (bi &&& 3#32).toNat = 3) with h | h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
      · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
    rcases hcases with h | h | h | h <;> rw [h] <;> decide
  have hInvR : v2HeapInv H R :=
    v2HeapInv_weaken (fun q => by unfold rcAdd1; split <;> split <;> split <;> omega) hInv
  have hStep := lkAlgLe_expr_mk_binder true (biE := biV) (Q := Q) (X := X)
    hFr lkPinBase_empty (lkHeapPin_empty _) (fun _ => Nat.zero_le _) hInv.1 hnm hty hbd hm
    fun r H' m' _ hle _ hSt' hm' hr =>
      hQ r H' m' hle
        (ae_v2_of_algLe_expr hInvR hle hSt' fun hr0 =>
          ⟨(hr hr0).2, ⟨hnmNb, htyNb, hbdNb⟩⟩)
        (fun hr0 => ⟨biV, (hr hr0).2, ⟨hnmNb, htyNb, hbdNb⟩⟩) hm'
  have hbiAnd : (biV.toU8.setWidth 32 &&& 3#32) = (bi &&& 3#32) := by
    rw [hbiEq]
    cases biV <;> decide
  rcases hStep with ⟨tH, bH, td, bd, regs, live, rm, R0, hT, hB, hm0, hOom, hOk⟩
  refine ⟨tH, bH, td, bd, regs, live, rm, R0, hT, hB, hm0, hOom, fun p m' hres => ?_⟩
  rcases hres with ⟨regs', cap, h1, h2, h3, h4, h5, h6, h7, hm'⟩
  exact hOk p m' ⟨regs', cap, h1, h2, h3, h4, h5, h6, h7, by rw [hbiAnd]; exact hm'⟩

public section

/-- Structural equivalence up to `LkBinderInfo` on leading `.forallE` binders (matching real
compiled `lk_expr_infer_implicit`). -/
@[expose] def v2ExprBiEq : LkExpr → LkExpr → Prop
  | .forallE u1 d1 b1 _, .forallE u2 d2 b2 _ => u1 = u2 ∧ d1 = d2 ∧ v2ExprBiEq b1 b2
  | e1, e2 => e1 = e2

/-- Value-tracking exact-RC spec of `lk_expr_infer_implicit(rt, e, strict)` proving
`v2ExprBiEq eE rE` directly on compiled C0! -/
@[expose] def v2ExprInferImplicitBiEqSpec : Spec [i64, i64, i32] [i64] :=
  fun (rt, e, _, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : BitVec 64 → Nat) (eE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveExprIn H e eE ∧ HeapReach H (rcSupp R) e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ExprBiEq eE rE) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

end

private theorem ae_biEq_refl : ∀ e : LkExpr, v2ExprBiEq e e
  | .forallE _ _ b _ => ⟨rfl, rfl, ae_biEq_refl b⟩
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _ _
  | .letE _ _ _ _ _ | .lit _ | .mdata _ _ | .proj _ _ _ => rfl

private def aeSpineOk :
    List (BitVec 64 × LkName × LkExpr × LkExpr × LkBinderInfo) → LkExpr → Prop
  | [], _ => True
  | (_, _, _, bd, _) :: rest, curE =>
    bd = rest.foldr (fun y acc => .forallE y.2.1 y.2.2.1 acc y.2.2.2.2) curE ∧
    aeSpineOk rest curE

private theorem ae_spineOk_snoc {st : List (BitVec 64 × LkName × LkExpr × LkExpr × LkBinderInfo)}
    {p : BitVec 64} {nm : LkName} {dom bd : LkExpr} {bi : LkBinderInfo}
    (h : aeSpineOk st (.forallE nm dom bd bi)) :
    aeSpineOk (st ++ [(p, nm, dom, bd, bi)]) bd := by
  induction st with
  | nil => exact ⟨rfl, trivial⟩
  | cons x rest ih =>
    rcases x with ⟨px, nmx, domx, bdx, bix⟩
    refine ⟨?_, ih h.2⟩
    have h1 := h.1
    change bdx = List.foldr (fun y acc => .forallE y.2.1 y.2.2.1 acc y.2.2.2.2) bd
      (rest ++ [(p, nm, dom, bd, bi)])
    rw [List.foldr_append]; exact h1

private theorem ae_spineOk_unsnoc
    {st : List (BitVec 64 × LkName × LkExpr × LkExpr × LkBinderInfo)}
    {p : BitVec 64} {nm : LkName} {dom bd : LkExpr} {bi : LkBinderInfo} {tailE : LkExpr}
    (h : aeSpineOk (st ++ [(p, nm, dom, bd, bi)]) tailE) :
    bd = tailE ∧ aeSpineOk st (.forallE nm dom tailE bi) := by
  induction st with
  | nil => exact ⟨h.1, trivial⟩
  | cons x rest ih =>
    rcases x with ⟨px, nmx, domx, bdx, bix⟩
    have ⟨hbd, hrest⟩ := ih h.2
    refine ⟨hbd, ?_, hrest⟩
    have h1 : bdx = List.foldr (fun y acc => .forallE y.2.1 y.2.2.1 acc y.2.2.2.2) tailE
        (rest ++ [(p, nm, dom, bd, bi)]) := h.1
    rw [List.foldr_append] at h1
    exact h1

private def v2ExprInferImplicitNBiEqSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (rt, e, _, _, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : BitVec 64 → Nat) (eE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveExprIn H e eE ∧ HeapReach H (rcSupp R) e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ExprBiEq eE rE) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

private def v2ExprUpdateBindingBiSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, orig, nty, nbody, _bi, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : BitVec 64 → Nat) (nm : LkName)
      (dom0 bd0 ntyE nbdE : LkExpr) (bi0 : LkBinderInfo) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 (rcAdd1 R nty) nbody) ∧ LkExtFramed ext F ∧
      LiveExprIn H orig (.forallE nm dom0 bd0 bi0) ∧ HeapReach H (rcSupp R) orig ∧
      LiveExprIn H nty ntyE ∧ LiveExprIn H nbody nbdE ∧
      dom0 = ntyE ∧ v2ExprBiEq bd0 nbdE ∧
      LkExprNatsBound ntyE ∧ LkExprNatsBound nbdE ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ LkExprNatsBound rE ∧
          v2ExprBiEq (.forallE nm dom0 bd0 bi0) rE) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

private theorem ae_has_expr_update_binding_bi (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_update_binding_bi" v2ExprUpdateBindingBiSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_inc, lk_dec, lk_ctor_get] lkObj_fns :=
    ae_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_inc" ||
      f.name == "lk_dec" || f.name == "lk_ctor_get") rfl
  have hE : List.Sublist [lk_expr_binder_info, lk_expr_mk_lam, lk_expr_mk_forall] lkExpr_fns :=
    ae_sub_filt (fun f => f.name == "lk_expr_binder_info" || f.name == "lk_expr_mk_lam" ||
      f.name == "lk_expr_mk_forall") rfl
  have hR : List.Sublist [lk_expr_update_binding_bi] lkReplace_fns :=
    ae_sub_filt (fun f => f.name == "lk_expr_update_binding_bi") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_inc, lk_dec, lk_ctor_get, lk_expr_binder_info, lk_expr_mk_lam,
      lk_expr_mk_forall]) (f := lk_expr_update_binding_bi)
    (ae_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] using
        ae_parts_sub_core (List.nil_sublist _) hO (List.nil_sublist _) hE (List.nil_sublist _) hR
          (List.nil_sublist _)))
    (by t_kernel_rfl) lk_expr_update_binding_bi_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun ⟨rt, orig, nty, nbody, bi, ⟨⟩⟩ m Q hs => ?_
  rcases hs with ⟨H, ext, R, nm, dom0, bd0, ntyE, nbdE, bi0, F,
    hInv, hFr, horig, horigR, hnty, hnbd, hdomEqE, hbdBiEq, hntyNb, hnbdNb, hm, hQ⟩
  dsimp [lk_expr_update_binding_bi]; unfold Func.wp lk_expr_update_binding_bi_body
  have hinvL : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  rcases id horig with ⟨nmP, domP, bdP, hcO, hnmP, _, _⟩
  obtain ⟨hdrO, _, htO, hothO, _, hmO⟩ := liveCtor_sep hinvL hcO
  rw [array64_cons, array64_cons, array64_cons, array64_nil] at hmO
  have hInvR : v2HeapInv H R :=
    v2HeapInv_weaken (fun q => by unfold rcAdd1; split <;> split <;> omega) hInv
  have horigNb : LkExprNatsBound (.forallE nm dom0 bd0 bi0) :=
    ae_liveExpr_to_natsBound hInvR horigR horig
  have hnmNb : LkNameNatsBound nm := horigNb.1
  have hnmR : HeapReach H (rcSupp (rcAdd1 (rcAdd1 R nty) nbody)) nmP :=
    ae_reach_mono_rcAdd1 (ae_reach_mono_rcAdd1
      (TwoZoneReach.step horigR (Or.inl ⟨7, [nmP, domP, bdP], _, hcO, List.mem_cons_self⟩)))
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jslow, ⟨⟩⟩ ⟨hJslow, _⟩; dsimp only [Blocks.get] at hJslow
    have hSlow : _Jslow () m := by
      refine hJslow () m ?_
      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
      dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨nmP, _, (by
        rw [show orig + 8#64 + (BitVec.setWidth 64 (0 : BitVec 32) <<< 3) = orig + 8#64 by bv_omega]
        fperm hmO), ?_⟩
      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd; dsimp only [vals, Arg.val]
      refine v2HeapInv_inc hInv (ae_liveName_liveObj hnmP) (Or.inr (Or.inr hnmR)) hm
        fun m1 hle1 hInv1 hm1 => ?_
      have hinv1 : LkLiveHeapInv rt (LkHeapMap.incAtN H nmP 1) m1 :=
        lkTwoZoneExt_to_liveHeapInv hm1 hInv1.1.2.2.2.2.2.1
      obtain ⟨hdrO1, _, htO1, _, _, hmO1⟩ :=
        liveCtor_sep hinv1 (lkTwoZoneCtor_mono hle1.to_lkHeapMono hcO)
      have ht7 : hdrO1.tag.setWidth 32 = 7#32 := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, htO1]; rfl)
      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
      dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hcO.2.1])]
      refine ⟨hdrO1, _, by fperm hmO1, ?_⟩; rw [ht7]
      have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R nty) nbody) nmP =
          rcAdd1 (rcAdd1 (rcAdd1 R nmP) nty) nbody := by
        funext q; unfold rcAdd1; split <;> split <;> split <;> omega
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply ae_has_expr_mk_forall_ext ro hnd; dsimp only [vals, Arg.val]
        exact ae_expr_mk_forall_v2 (hSwap ▸ hInv1) hFr (liveNameIn_mono hle1 hnmP)
          (liveExprIn_mono hle1 hnty) (liveExprIn_mono hle1 hnbd) hnmNb hntyNb hnbdNb hm1
          fun r H2 m2 hle2 hInv2 hr hm2 =>
            hQ r H2 m2 (lkHeapLeOn_reach_trans (LkHeapLeOn.anti (fun _ _ => trivial) hle1) hle2)
              hInv2 (fun hr0 => by
                obtain ⟨biV, hrL, hrNb⟩ := hr hr0
                exact ⟨.forallE nm ntyE nbdE biV, hrL, hrNb, rfl, hdomEqE, hbdBiEq⟩) hm2
    clear hJslow
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val, lkCtorGetSpec]
    refine ⟨domP, _, (by
      rw [show orig + 8#64 + (BitVec.setWidth 64 (1 : BitVec 32) <<< 3) = orig + 8#64 + 8 by
        bv_omega]
      fperm hmO), ?_⟩
    by_cases hdomEq : nty = domP
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
        dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨bdP, _, (by
          rw [show orig + 8#64 + (BitVec.setWidth 64 (2 : BitVec 32) <<< 3) =
            orig + 8#64 + 8 + 8 by bv_omega]
          fperm hmO), ?_⟩
        by_cases hbdEq : nbody = bdP
        · have hbiCell : bytes (orig + BitVec.ofNat 64 (8 + [nmP, domP, bdP].length * 8))
              (scalarToBytes i64 (LkExpr.forallE nm dom0 bd0 bi0).data ++
                [bi0.toU8.toNat.toUInt8]) =
              (cell64 (orig + 32#64) (LkExpr.forallE nm dom0 bd0 bi0).data ⋆
               cell (t := i8) (orig + 40#64) bi0.toU8) := by
            rw [show orig + BitVec.ofNat 64 (8 + [nmP, domP, bdP].length * 8) = orig + 32#64 by
              change orig + 32#64 = orig + 32#64; rfl,
              ae_bytes_append _ _ _ (by simp [scalarToBytes]; decide)]
            have h40 : orig + 32#64 + BitVec.ofNat 64
                (scalarToBytes i64 (LkExpr.forallE nm dom0 bd0 bi0).data).length =
                orig + 40#64 := by
              change orig + 32#64 + 8#64 = orig + 40#64; bv_omega
            rw [h40]; congr 1
            unfold bytes cell; dsimp only [Ty.bytes, Ty.size, toBits, scalarToBytes]
            congr 1; congr 1; cases bi0 <;> decide
          rw [hbiCell] at hmO
          sym => fsteps_nogrp; ftactic =>
            obtain ⟨R_bi, hmO_bi⟩ : ∃ R, (LeanObjHdr.bytesRep.atPtr orig hdrO ⋆
                cell (t := i8) (orig + 40#64) bi0.toU8 ⋆ R) m := ⟨_, by fperm hmO⟩
            apply wp_call_of_spec; apply sfCanonΓL1_has_expr_binder_info ro hnd
            dsimp only [vals, Arg.val, lkExprBinderInfoSpec]
            refine ⟨hcO.2.1, hdrO, R_bi, ?_⟩
            rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq (by rw [htO]; rfl)))]
            refine ⟨bi0.toU8, hmO_bi, ?_⟩
            by_cases hbiEq : (bi &&& 3#32) = bi0.toU8.setWidth 32
            · sym => fsteps_nogrp; ftactic =>
                have hSwapD : rcAdd1 (rcAdd1 R nty) nbody = rcAdd1 (rcAdd1 R nbody) nty := by
                  funext q; unfold rcAdd1; split <;> split <;> omega
                apply wp_call_of_spec; apply ae_has_dec_extCore ro hnd; dsimp only [vals, Arg.val]
                refine v2HeapInv_dec hFr (hSwapD ▸ hInv) hm fun _ H1 m1 hle1 _ hInv1 hm1 => ?_
                apply wp_call_of_spec; apply ae_has_dec_extCore ro hnd; dsimp only [vals, Arg.val]
                refine v2HeapInv_dec hFr hInv1 hm1 fun _ H2 m2 hle2 _ hInv2 hm2 => ?_
                have hle02 := lkHeapLeOn_reach_trans
                  (hle1.anti fun _ hr => ae_reach_mono_rcAdd1 hr) hle2
                have horig2 : LiveExprIn H2 orig (.forallE nm dom0 bd0 bi0) :=
                  liveExprIn_mono_on hle02 (fun _ _ hx he => TwoZoneReach.step hx he) horigR horig
                have horigR2 : HeapReach H2 (rcSupp R) orig := ae_heapReach_mono_on hle02 horigR
                apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd
                dsimp only [vals, Arg.val]
                refine v2HeapInv_inc hInv2 (ae_liveExpr_liveObj horig2)
                  (Or.inr (Or.inr horigR2)) hm2
                  fun m3 hle3 hInv3 hm3 => ?_
                have hq := hQ orig (LkHeapMap.incAtN H2 orig 1) m3
                  (lkHeapLeOn_reach_trans hle02 hle3.to_on)
                  (by rw [ite_eq_right hcO.1]; exact hInv3)
                  (fun _ => ⟨_, liveExprIn_mono hle3 horig2, horigNb, ae_biEq_refl _⟩) hm3
                clear hQ; sym => fsteps
            · sym => fsteps
        · sym => fsteps
    · sym => fsteps

private theorem ae_grow_u64_expr_stack {rt pis cap : BitVec 64} {rawCap : Nat} {H : LkHeapMap}
    {ext : AllocMap} {st : List (BitVec 64 × LkName × LkExpr × LkExpr × LkBinderInfo)}
    {tail : List UInt8} {F : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hpis0 : pis ≠ 0#64) (hnoneS : ext pis = none) (hcapGe : 16 ≤ cap.toNat)
    (hcapLe : cap.toNat ≤ 0x01000000) (hrcGe : 8 * cap.toNat ≤ rawCap) (h16S : 16 ≤ rawCap)
    (hstLen : st.length = cap.toNat) (htotS : 8 * st.length + tail.length = rawCap)
    (hlim : ¬ (0x01000000 < (cap <<< 1).toNat ∨ (cap <<< 1).toNat ≤ cap.toNat))
    (hm2 : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext pis rawCap) ⋆
      bytes pis (bytes64 (st.map Prod.fst) ++ tail) ⋆ F) m2)
    (hOom : ∀ m3, (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext pis rawCap) ⋆
      bytes pis (bytes64 (st.map Prod.fst) ++ tail) ⋆ F) m3 → Q (0#64, ()) m3)
    (hOk : ∀ np newCap tail' m3,
      np ≠ 0#64 → ext np = none → 16 ≤ (cap <<< 1).toNat → (cap <<< 1).toNat ≤ 0x01000000 →
      8 * (cap <<< 1).toNat ≤ newCap → 16 ≤ newCap → newCap % 16 = 0 →
      np.toNat + newCap < 2 ^ 64 → cap.toNat < (cap <<< 1).toNat →
      8 * st.length + tail'.length = newCap →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext np newCap) ⋆
        bytes np (bytes64 (st.map Prod.fst) ++ tail') ⋆ F) m3 → Q (np, ()) m3) :
    c0MheapReallocSpec (rt, pis, (cap <<< 1) <<< 3, ()) m2 Q X := by
  have hlim1 : (cap <<< 1).toNat ≤ 0x01000000 := Nat.le_of_not_lt fun h => hlim (Or.inl h)
  have hlim2 : cap.toNat < (cap <<< 1).toNat := Nat.lt_of_not_le fun h => hlim (Or.inr h)
  have hncapTn : (cap <<< 1).toNat = 2 * cap.toNat := by
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  have hnszTn : ((cap <<< 1) <<< 3).toNat = 16 * cap.toNat := by
    rw [BitVec.toNat_shiftLeft, hncapTn]; simp [Nat.shiftLeft_eq]; omega
  have hnsz0 : (cap <<< 1) <<< 3 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hnszTn] at this; simp at this; omega
  refine lkTwoZoneExt_realloc_buf hpis0 hnsz0 (by omega)
    (by rw [List.length_append, ae_bytes64_len, List.length_map]; exact htotS) hnoneS hm2
    fun np m3 hres3 => ?_
  rcases hres3 with ⟨rfl, hm3⟩ |
      ⟨newCap, bs', hnp0, hnszLe, h16N, h16dN, hfitN, hnoneN, hbs'Len, htake, hm3⟩
  · exact hOom m3 hm3
  · have hminGe : 8 * st.length ≤ min rawCap ((cap <<< 1) <<< 3).toNat := by
      rw [Nat.le_min]; exact ⟨by omega, by rw [hnszTn]; omega⟩
    have hbs'Eq : bs' = bytes64 (st.map Prod.fst) ++ bs'.drop (8 * st.length) := by
      have h1 := congrArg (List.take (8 * st.length)) htake
      have hlenB : (bytes64 (st.map Prod.fst)).length = 8 * st.length := by
        rw [ae_bytes64_len, List.length_map]
      rw [List.take_take, Nat.min_eq_left hminGe, List.take_take, Nat.min_eq_left hminGe,
        List.take_append_of_le_length (by rw [hlenB]; exact Nat.le_refl _)] at h1
      rw [← hlenB, List.take_length] at h1
      rw [hlenB] at h1
      conv => lhs; rw [← List.take_append_drop (8 * st.length) bs', h1]
    rw [hbs'Eq] at hm3
    exact hOk np newCap (bs'.drop (8 * st.length)) m3 hnp0 hnoneN (by omega) (by omega)
      (by rw [hncapTn]; rw [hnszTn] at hnszLe; omega) h16N h16dN hfitN (by omega)
      (by rw [List.length_drop, hbs'Len]; omega) hm3

private theorem ae_tag_is_forall_iff {rt eP : BitVec 64} {H : LkHeapMap} {eX : LkExpr}
    {m' : Mem 64} (hinv' : LkLiveHeapInv rt H m') (he' : LiveExprIn H eP eX) :
    ∃ (hdr : LeanObjHdr) (Re : Mem 64 → Prop),
      isTaggedScalar eP = false ∧ (LeanObjHdr.bytesRep.atPtr eP hdr ⋆ Re) m' ∧
      (hdr.tag.setWidth 32 = 7#32 ↔ ∃ nm d b bi, eX = .forallE nm d b bi) := by
  cases eX with
  | forallE nm d b bi =>
    rcases he' with ⟨_, _, _, hc, _, _, _⟩
    obtain ⟨hdr, _, ht, _, _, hmC⟩ := liveCtor_sep hinv' hc
    exact ⟨hdr, _, hc.2.1, by fperm hmC, by
      have ht7 : hdr.tag.setWidth 32 = 7#32 := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, ht]; rfl)
      exact ⟨fun _ => ⟨nm, d, b, bi, rfl⟩, fun _ => ht7⟩⟩
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he' with ⟨_, hc, _⟩
    obtain ⟨hdr, _, ht, _, _, hmC⟩ := liveCtor_sep hinv' hc
    exact ⟨hdr, _, hc.2.1, by fperm hmC,
      ⟨fun h => by
        have := congrArg BitVec.toNat h; rw [BitVec.toNat_setWidth, ht] at this; simp at this,
       fun ⟨_, _, _, _, h⟩ => by cases h⟩⟩
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he' with ⟨_, _, hc, _⟩
    obtain ⟨hdr, _, ht, _, _, hmC⟩ := liveCtor_sep hinv' hc
    exact ⟨hdr, _, hc.2.1, by fperm hmC,
      ⟨fun h => by
        have := congrArg BitVec.toNat h; rw [BitVec.toNat_setWidth, ht] at this; simp at this,
       fun ⟨_, _, _, _, h⟩ => by cases h⟩⟩
  | lam _ _ _ _ | proj _ _ _ =>
    rcases he' with ⟨_, _, _, hc, _⟩
    obtain ⟨hdr, _, ht, _, _, hmC⟩ := liveCtor_sep hinv' hc
    exact ⟨hdr, _, hc.2.1, by fperm hmC,
      ⟨fun h => by
        have := congrArg BitVec.toNat h; rw [BitVec.toNat_setWidth, ht] at this; simp at this,
       fun ⟨_, _, _, _, h⟩ => by cases h⟩⟩
  | letE _ _ _ _ _ =>
    rcases he' with ⟨_, _, _, _, hc, _⟩
    obtain ⟨hdr, _, ht, _, _, hmC⟩ := liveCtor_sep hinv' hc
    exact ⟨hdr, _, hc.2.1, by fperm hmC,
      ⟨fun h => by
        have := congrArg BitVec.toNat h; rw [BitVec.toNat_setWidth, ht] at this; simp at this,
       fun ⟨_, _, _, _, h⟩ => by cases h⟩⟩

private theorem ae_region_to_bytes {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ F) m) : ∃ bs : List UInt8, bs.length = n ∧ (bytes p bs ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨bs, hlen, hbs⟩, h2⟩ := sep_iff.mp hm
  exact ⟨bs, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hbs.symm, h2⟩⟩

private theorem ae_free_u64_buf {rt pisF : BitVec 64} {rawCapF : Nat} {H' : LkHeapMap}
    {ext : AllocMap} {bsF : List UInt8} {F : Mem 64 → Prop} {m' : Mem 64}
    {K : Post []} {X : XPost}
    (hpisF : pisF ≠ 0#64) (h16F : 16 ≤ rawCapF) (hnoneF : ext pisF = none)
    (hFr : LkExtFramed ext F) (hbl : bsF.length = rawCapF)
    (hm' : (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext pisF rawCapF) ⋆
      bytes pisF bsF ⋆ F) m')
    (hK : ∀ m'', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m'' → K () m'') :
    c0MheapFreeSpec (rt, pisF, ()) m' K X := by
  have hEr : AllocMap.erase (AllocMap.insert ext pisF rawCapF) pisF = ext := by
    funext q; by_cases hq : q = pisF
    · subst hq; rw [AllocMap.erase_self, hnoneF]
    · rw [AllocMap.erase_ne _ hq, AllocMap.insert_ne _ hq]
  refine lkTwoZoneExt_free_buf (cap := rawCapF) hpisF (by omega) (AllocMap.insert_self _ _ _)
    (by rw [hEr]; exact hFr) ?_ (fun m'' hm'' => hK m'' (by rw [hEr] at hm''; exact hm''))
  have h1 : ((LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext pisF rawCapF) ⋆ F) ⋆
      bytes pisF bsF) m' := by fperm hm'
  have h2 := sep_mono_r (Q' := region pisF rawCapF) (fun _ hb => hbl ▸ bytes_to_region hb) h1
  fperm h2

private theorem ae_liveExpr_ne0 {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : p ≠ 0#64 := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hc.1
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hc.1
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hc.1
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact hc.1

private def v2ExprInferImplicitNSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (rt, e, _numParams, _strict, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : BitVec 64 → Nat) (eE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveExprIn H e eE ∧ HeapReach H (rcSupp R) e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

private theorem ae_forall_biCell (p : BitVec 64) (nmP domP bdP : BitVec 64)
    (nm : LkName) (dom bd : LkExpr) (bi : LkBinderInfo) :
    bytes (p + BitVec.ofNat 64 (8 + [nmP, domP, bdP].length * 8))
      (scalarToBytes i64 (LkExpr.forallE nm dom bd bi).data ++ [bi.toU8.toNat.toUInt8]) =
    (cell64 (p + 32#64) (LkExpr.forallE nm dom bd bi).data ⋆
     cell (t := i8) (p + 40#64) bi.toU8) := by
  rw [show p + BitVec.ofNat 64 (8 + [nmP, domP, bdP].length * 8) =
    p + 32#64 by change p + 32#64 = p + 32#64; rfl,
    ae_bytes_append _ _ _ (by simp [scalarToBytes]; decide)]
  have h40 : p + 32#64 + BitVec.ofNat 64
      (scalarToBytes i64 (LkExpr.forallE nm dom bd bi).data).length = p + 40#64 := by
    change p + 32#64 + 8#64 = p + 40#64; bv_omega
  rw [h40]; congr 1
  unfold bytes cell; dsimp only [Ty.bytes, Ty.size, toBits, scalarToBytes]
  congr 1; congr 1; cases bi <;> decide

private theorem ae_infer_implicit_n_sub :
    List.Sublist ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_inc, lk_dec,
      lk_ctor_get, lk_expr_binder_info, lk_expr_update_binding_bi,
      lk_has_loose_bvars_in_domain] ++ [lk_expr_infer_implicit_n]) lkSfRtCoreEnv_fns := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    ae_sub_filt (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" ||
      f.name == "c0_mheap_realloc") (by t_kernel_rfl)
  have hO : List.Sublist [lk_obj_tag, lk_inc, lk_dec, lk_ctor_get] lkObj_fns :=
    ae_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_inc" ||
      f.name == "lk_dec" || f.name == "lk_ctor_get") rfl
  have hE : List.Sublist [lk_expr_binder_info] lkExpr_fns :=
    ae_sub_filt (fun f => f.name == "lk_expr_binder_info") rfl
  have hR : List.Sublist [lk_expr_update_binding_bi] lkReplace_fns :=
    ae_sub_filt (fun f => f.name == "lk_expr_update_binding_bi") rfl
  have hI : List.Sublist [lk_has_loose_bvars_in_domain, lk_expr_infer_implicit_n]
      lkInstantiate_fns :=
    ae_sub_filt (fun f => f.name == "lk_has_loose_bvars_in_domain" ||
      f.name == "lk_expr_infer_implicit_n") rfl
  exact ae_core_sub_rtCoreEnv (by
    simpa only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] using
      ae_parts_sub_core hM hO (List.nil_sublist _) hE (List.nil_sublist _) hR hI)

private theorem ae_has_expr_infer_implicit_n (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_infer_implicit_n" v2ExprInferImplicitNBiEqSpec := by
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_inc, lk_dec,
      lk_ctor_get, lk_expr_binder_info, lk_expr_update_binding_bi, lk_has_loose_bvars_in_domain])
    (f := lk_expr_infer_implicit_n) ae_infer_implicit_n_sub
    (by t_kernel_rfl) lk_expr_infer_implicit_n_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun ⟨rt, e0, numParams, strict, ⟨⟩⟩ m0 Q hs => ?_
  rcases hs with ⟨H, ext, R, eE0, F, hInv, hFr, he0, he0R, hm0, hQ⟩
  dsimp [lk_expr_infer_implicit_n]; unfold Func.wp lk_expr_infer_implicit_n_body
  have hinv0 : LkLiveHeapInv rt H m0 := lkTwoZoneExt_to_liveHeapInv hm0 hInv.1.2.2.2.2.2.1
  have hRetE : wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
      (.call "lk_inc" (as := [i64]) (bs := []) (.var e0, ()) fun _ => .ret (.var e0, ())) m0 := by
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd; dsimp only [vals, Arg.val]
    refine v2HeapInv_inc hInv (ae_liveExpr_liveObj he0) (Or.inr (Or.inr he0R)) hm0
      fun m1 hle1 hInv1 hm1 => ?_
    have hq := hQ e0 (LkHeapMap.incAtN H e0 1) m1 hle1.to_on
      (by rw [ite_eq_right (ae_liveExpr_ne0 he0)]; exact hInv1)
      (fun _ => ⟨eE0, liveExprIn_mono hle1 he0, ae_biEq_refl eE0⟩) hm1
    clear hQ; sym => fsteps
  rintro ⟨_JretE, ⟨⟩⟩ ⟨hJretE, _⟩; dsimp only [Blocks.get] at hJretE
  have hRetEJ : _JretE () m0 := hJretE () m0 hRetE
  clear hJretE hRetE
  by_cases hnp0 : numParams = 0#64
  · subst hnp0; sym => fsteps
  · obtain ⟨hdr0, Re0, hns0, hmH0, hiff0⟩ := ae_tag_is_forall_iff hinv0 he0
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
      dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns0])]
      refine ⟨hdr0, Re0, hmH0, ?_⟩
      by_cases ht0 : hdr0.tag.setWidth 32 ≠ 7#32
      · sym => fsteps
      · have ht0Eq : hdr0.tag.setWidth 32 = 7#32 := Classical.not_not.mp ht0
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd
          dsimp only [vals, Arg.val]
          refine lkTwoZoneExt_malloc_buf hm0 fun raw0 m1 hres1 => ?_
          rcases hres1 with ⟨rfl, hm1⟩ |
              ⟨rawCap0, hraw0, _, h128, _, h16, h16d, hfit0, hnone0, _, hm1⟩
          · have hq := hQ 0#64 H m1 (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hInv)
              (fun h => absurd rfl h) hm1
            clear hQ; sym => fsteps
          · obtain ⟨bs0, hbs0Len, hm1b⟩ :=
              ae_region_to_bytes (by fperm hm1 : (region raw0 rawCap0 ⋆ _) m1)
            have hm1b : (LkTwoZoneExtInv rt H LkPersistMap.empty
                (AllocMap.insert ext raw0 rawCap0) ⋆ bytes raw0 bs0 ⋆ F) m1 := by fperm hm1b
            have h128' : 128 ≤ rawCap0 := by simpa using h128
            sym => fsteps_nogrp; ftactic =>
              -- Loop 1: collect forallE spine into `pis` buffer
              refine wp_while_record (ts := [i64, i64, i64, i64])
                (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Nat × LkExpr ×
                  List (BitVec 64 × LkName × LkExpr × LkExpr × LkBinderInfo) × List UInt8)
                (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
                (fun s => lkForallDepth s.2.2.2.2.2.1)
                (fun s =>
                  s.2.1 ≠ 0#64 ∧ ext s.2.1 = none ∧ 16 ≤ s.1.toNat ∧ s.1.toNat ≤ 0x01000000 ∧
                  8 * s.1.toNat ≤ s.2.2.2.2.1 ∧ 16 ≤ s.2.2.2.2.1 ∧ s.2.2.2.2.1 % 16 = 0 ∧
                  s.2.1.toNat + s.2.2.2.2.1 < 2 ^ 64 ∧
                  s.2.2.2.2.2.2.1.length = s.2.2.1.toNat ∧ s.2.2.1.toNat ≤ s.1.toNat ∧
                  8 * s.2.2.2.2.2.2.1.length + s.2.2.2.2.2.2.2.length = s.2.2.2.2.1 ∧
                  LiveExprIn H s.2.2.2.1 s.2.2.2.2.2.1 ∧ HeapReach H (rcSupp R) s.2.2.2.1 ∧
                  eE0 = s.2.2.2.2.2.2.1.foldr
                    (fun x acc => .forallE x.2.1 x.2.2.1 acc x.2.2.2.2) s.2.2.2.2.2.1 ∧
                  aeSpineOk s.2.2.2.2.2.2.1 s.2.2.2.2.2.1 ∧
                  ∀ x ∈ s.2.2.2.2.2.2.1,
                    LiveExprIn H x.1 (.forallE x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∧
                    HeapReach H (rcSupp R) x.1)
                (fun s =>
                  LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext s.2.1 s.2.2.2.2.1) ⋆
                    bytes s.2.1 (bytes64 (s.2.2.2.2.2.2.1.map Prod.fst) ++ s.2.2.2.2.2.2.2) ⋆ F) emp
                (fun _ hL1 => hL1 (16#64, raw0, 0#64, e0, rawCap0, eE0, [], bs0) m1
                  ⟨hraw0, hnone0, by dsimp only; decide, by dsimp only; decide,
                    by dsimp only; change 8 * 16 ≤ rawCap0; omega, by omega, h16d, hfit0,
                    rfl, by dsimp only; decide, by simpa using hbs0Len, he0, he0R, rfl, trivial,
                    (fun _ h => by cases h)⟩
                  (by rw [sep_emp]; simpa [bytes64] using hm1b))
                fun _ ⟨cap, pis, cnt, cur, rawCap, curE, st, tail⟩ m2
                  ⟨hpis0, hnoneS, hcapGe, hcapLe, hrcGe, h16S, h16dS, hfitS,
                    hstLen, hcntLe, htotS, hcurL, hcurR, hFold1, hSpine1, hstOk⟩ hm2 ih1 => ?_
              rw [sep_emp] at hm2; dsimp only [Blocks.get] at *
              rintro ⟨_Jexit, ⟨⟩⟩ ⟨hJexit, _⟩; dsimp only [Blocks.get] at hJexit
              have hExitLoop1 : _Jexit () m2 := by
                refine hJexit () m2 ?_
                have hcurNb : LkExprNatsBound curE := ae_liveExpr_to_natsBound hInv hcurR hcurL
                apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd
                dsimp only [vals, Arg.val]
                refine v2HeapInv_inc hInv (ae_liveExpr_liveObj hcurL) (Or.inr (Or.inr hcurR))
                  (by fperm hm2 : (LkTwoZoneExtInv rt H LkPersistMap.empty
                    (AllocMap.insert ext pis rawCap) ⋆
                    (bytes pis (bytes64 (st.map Prod.fst) ++ tail) ⋆ F)) m2)
                  fun m3 hleInc hInv3 hm3 => ?_
                have hm3 : (LkTwoZoneExtInv rt (LkHeapMap.incAtN H cur 1) LkPersistMap.empty
                    (AllocMap.insert ext pis rawCap) ⋆
                    bytes pis (bytes64 (st.map Prod.fst) ++ tail) ⋆ F) m3 := by fperm hm3
                refine wp_while_record (ts := [i64, i64])
                  (α := BitVec 64 × BitVec 64 × LkHeapMap × LkExpr × LkExpr ×
                    List (BitVec 64 × LkName × LkExpr × LkExpr × LkBinderInfo) × List UInt8)
                  (fun s => (s.1, s.2.1, ())) (fun s => s.1.toNat)
                  (fun s =>
                    s.2.2.2.2.2.1.length = s.1.toNat ∧ s.1.toNat ≤ cap.toNat ∧
                    8 * s.2.2.2.2.2.1.length + s.2.2.2.2.2.2.length = rawCap ∧
                    LkHeapLeOn (HeapReach H (rcSupp R)) H s.2.2.1 ∧
                    v2HeapInv s.2.2.1 (rcAdd1 R s.2.1) ∧
                    LiveExprIn s.2.2.1 s.2.1 s.2.2.2.1 ∧ LkExprNatsBound s.2.2.2.1 ∧
                    eE0 = s.2.2.2.2.2.1.foldr
                      (fun x acc => .forallE x.2.1 x.2.2.1 acc x.2.2.2.2) s.2.2.2.2.1 ∧
                    aeSpineOk s.2.2.2.2.2.1 s.2.2.2.2.1 ∧
                    v2ExprBiEq s.2.2.2.2.1 s.2.2.2.1 ∧
                    ∀ x ∈ s.2.2.2.2.2.1,
                      LiveExprIn H x.1 (.forallE x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∧
                      HeapReach H (rcSupp R) x.1)
                  (fun s =>
                    LkTwoZoneExtInv rt s.2.2.1 LkPersistMap.empty
                      (AllocMap.insert ext pis rawCap) ⋆
                      bytes pis (bytes64 (s.2.2.2.2.2.1.map Prod.fst) ++ s.2.2.2.2.2.2) ⋆ F) emp
                  (fun _ hL2 => hL2 (cnt, cur, LkHeapMap.incAtN H cur 1, curE, curE, st, tail) m3
                    ⟨hstLen, hcntLe, htotS, hleInc.to_on, hInv3, liveExprIn_mono hleInc hcurL,
                      hcurNb, hFold1, hSpine1, ae_biEq_refl curE, hstOk⟩
                    (by rw [sep_emp]; exact hm3))
                  fun _ ⟨rem, acc, Hk, accE, tailE, stkL, tlL⟩ m4
                    ⟨hlenK, hremLe, htotK, hleHk, hInvk, haccL, haccNb, hFoldK, hSpineK,
                      hBiK, hstOkK⟩ hm4 ih2 => ?_
                rw [sep_emp] at hm4
                dsimp only [Blocks.get] at hlenK hremLe htotK hleHk hInvk haccL haccNb hFoldK ⊢
                dsimp only [Blocks.get] at hSpineK hBiK hstOkK
                by_cases hrem0 : rem = 0#64
                · subst hrem0
                  have hnil : stkL = [] := List.eq_nil_of_length_eq_zero hlenK
                  subst hnil; have hacc0 : acc ≠ 0#64 := ae_liveExpr_ne0 haccL
                  have hTailEq : eE0 = tailE := hFoldK
                  clear ih2; sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                    dsimp only [vals, Arg.val]
                    refine ae_free_u64_buf hpis0 h16S hnoneS hFr
                      (by simpa [bytes64] using htotK) hm4 fun m5 hm5 => ?_
                    have hq := hQ acc Hk m5 hleHk (by rw [ite_eq_right hacc0]; exact hInvk)
                      (fun _ => ⟨accE, haccL, hTailEq ▸ hBiK⟩) hm5
                    clear hQ; sym => fsteps
                · have hremPos : 0 < rem.toNat :=
                    Nat.pos_of_ne_zero fun h => hrem0 (BitVec.eq_of_toNat_eq h)
                  have hult : (0#64 : BitVec 64).ult rem = true := by simp [BitVec.ult, hremPos]
                  have hremSub : (rem - 1#64).toNat = rem.toNat - 1 := by
                    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega)),
                      show (1#64 : BitVec 64).toNat = 1 from rfl]
                  have hneL : stkL ≠ [] := fun h => by rw [h] at hlenK; simp at hlenK; omega
                  obtain ⟨stkInit, ⟨origP, oNm, oDom, oBd, oBi⟩, rfl⟩ := ae_list_snoc hneL
                  have hinitLen : stkInit.length = (rem - 1#64).toNat := by simp at hlenK; omega
                  have ⟨hoH, hoRH⟩ := hstOkK (origP, oNm, oDom, oBd, oBi) (by simp)
                  have hoK : LiveExprIn Hk origP (.forallE oNm oDom oBd oBi) :=
                    liveExprIn_mono_on hleHk (fun _ _ hx he => TwoZoneReach.step hx he) hoRH hoH
                  have hoRK : HeapReach Hk (rcSupp (rcAdd1 R acc)) origP :=
                    ae_reach_mono_rcAdd1 (ae_heapReach_mono_on hleHk hoRH)
                  have htotK' : 8 * (stkInit.length + 1) + tlL.length = rawCap := by
                    simpa [List.length_append, List.length_singleton] using htotK
                  obtain ⟨hm4Pop, hm4Rest⟩ := ae_u64buf_pop_prep (stk := pis) (top := rem)
                    (ws := stkInit.map Prod.fst) (x := origP) (tail := tlL)
                    (by rw [List.length_map]; exact hinitLen)
                    (by rw [hremSub]; omega)
                    (by rw [List.length_map]; omega)
                    (by simpa [List.map_append] using (by fperm hm4 :
                      (bytes pis (bytes64 ((stkInit ++ [(origP, oNm, oDom, oBd, oBi)]).map
                        Prod.fst) ++ tlL) ⋆
                        (LkTwoZoneExtInv rt Hk LkPersistMap.empty
                          (AllocMap.insert ext pis rawCap) ⋆ F)) m4))
                  let Fbuf := bytes pis (bytes64 (stkInit.map Prod.fst) ++
                    (Int.toBytes 8 origP.toInt ++ tlL)) ⋆ F
                  have hFr1 : LkExtFramed (AllocMap.insert ext pis rawCap) Fbuf :=
                    ae_extFramed_insert_buf hpis0 (by omega)
                      (by rw [List.length_append, ae_bytes64_len, List.length_map,
                            List.length_append, Int.toBytes_length]; simp at htotK; omega) hFr
                  have hm4Pack : (LkTwoZoneExtInv rt Hk LkPersistMap.empty
                      (AllocMap.insert ext pis rawCap) ⋆ Fbuf) m4 := by
                    dsimp only [Fbuf]; fperm hm4Rest
                  have hinvK : LkLiveHeapInv rt Hk m4 :=
                    lkTwoZoneExt_to_liveHeapInv hm4Pack hInvk.1.2.2.2.2.2.1
                  rcases id hoK with ⟨oNmP, oDomP, oBdP, hcOrig, _, hDomL, _⟩
                  obtain ⟨hdrO, _, htO, hothO, _, hmOrig⟩ := liveCtor_sep hinvK hcOrig
                  rw [array64_cons, array64_cons, array64_cons, array64_nil] at hmOrig
                  rw [ae_forall_biCell] at hmOrig
                  have hDomR : HeapReach Hk (rcSupp (rcAdd1 R acc)) oDomP :=
                    TwoZoneReach.step hoRK (Or.inl ⟨7, [oNmP, oDomP, oBdP], _, hcOrig,
                      List.mem_cons_of_mem _ List.mem_cons_self⟩)
                  have hDomNb : LkExprNatsBound oDom := (ae_liveExpr_to_natsBound hInv hoRH hoH).2.1
                  c0_hsteps_nogrp
                  refine wp_load_cell64 (by dsimp only [Arg.val]; fperm hm4Pop) (by
                    obtain ⟨R_bi, hmOrig_bi⟩ : ∃ R, (LeanObjHdr.bytesRep.atPtr origP hdrO ⋆
                        cell (t := i8) (origP + 40#64) oBi.toU8 ⋆ R) m4 := ⟨_, by fperm hmOrig⟩
                    apply wp_call_of_spec; apply sfCanonΓL1_has_expr_binder_info ro hnd
                    dsimp only [vals, Arg.val, lkExprBinderInfoSpec]
                    refine ⟨hcOrig.2.1, hdrO, R_bi, ?_⟩
                    rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq (by rw [htO]; rfl)))]
                    refine ⟨oBi.toU8, hmOrig_bi, ?_⟩
                    refine wp_join_state1 (t := i32) (α := BitVec 32) id
                      (fun _ m5 => (LkTwoZoneExtInv rt Hk LkPersistMap.empty
                        (AllocMap.insert ext pis rawCap) ⋆ Fbuf) m5) ?_ ?_
                    · rintro _Jbi nbi m5 hm5
                      have hinv5 : LkLiveHeapInv rt Hk m5 :=
                        lkTwoZoneExt_to_liveHeapInv hm5 hInvk.1.2.2.2.2.2.1
                      obtain ⟨_, _, _, _, _, hmOrig5⟩ := liveCtor_sep hinv5 hcOrig
                      rw [array64_cons, array64_cons, array64_cons, array64_nil] at hmOrig5
                      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
                      dsimp only [vals, Arg.val, lkCtorGetSpec]
                      refine ⟨oDomP, _, (by
                        rw [show origP + 8#64 + (BitVec.setWidth 64 (1 : BitVec 32) <<< 3) =
                          origP + 8#64 + 8 by bv_omega]
                        fperm hmOrig5), ?_⟩
                      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd
                      dsimp only [vals, Arg.val]
                      refine v2HeapInv_inc hInvk (ae_liveExpr_liveObj hDomL) (Or.inr (Or.inr hDomR))
                        hm5 fun m6 hleInc2 hInv6 hm6 => ?_
                      have hSwap6 : rcAdd1 (rcAdd1 R acc) oDomP = rcAdd1 (rcAdd1 R oDomP) acc := by
                        funext q; unfold rcAdd1; split <;> split <;> omega
                      have ⟨hOBdEq, hSpineNext⟩ := ae_spineOk_unsnoc hSpineK
                      have hFoldNext : eE0 = stkInit.foldr
                          (fun x acc => .forallE x.2.1 x.2.2.1 acc x.2.2.2.2)
                          (.forallE oNm oDom tailE oBi) := by
                        simp only [List.foldr_append, List.foldr_cons, List.foldr_nil] at hFoldK
                        exact hFoldK
                      apply wp_call_of_spec; apply ae_has_expr_update_binding_bi ro hnd
                      dsimp only [vals, Arg.val]
                      refine ⟨LkHeapMap.incAtN Hk oDomP 1, AllocMap.insert ext pis rawCap, R,
                        oNm, oDom, oBd, oDom, accE, oBi, Fbuf, hSwap6 ▸ hInv6, hFr1,
                        liveExprIn_mono hleInc2 hoK,
                        ae_heapReach_mono_on (lkHeapLeOn_reach_trans hleHk hleInc2.to_on) hoRH,
                        liveExprIn_mono hleInc2 hDomL, liveExprIn_mono hleInc2 haccL, rfl,
                        hOBdEq ▸ hBiK, hDomNb,
                        haccNb, hm6, fun acc' H7 m7 hle7 hInv7 hacc' hm7 => ?_⟩
                      have hle07 := lkHeapLeOn_reach_trans hleHk
                        (lkHeapLeOn_reach_trans hleInc2.to_on hle7)
                      by_cases hacc0 : acc' = 0#64
                      · subst hacc0; rw [ite_eq_left rfl] at hInv7
                        clear ih2; sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                          dsimp only [vals, Arg.val]
                          refine ae_free_u64_buf (rawCapF := rawCap)
                            (bsF := bytes64 (stkInit.map Prod.fst) ++
                              (Int.toBytes 8 origP.toInt ++ tlL)) hpis0 h16S hnoneS hFr
                            (by rw [List.length_append, ae_bytes64_len, List.length_map,
                              List.length_append, Int.toBytes_length]; omega)
                            (by dsimp only [Fbuf] at hm7; fperm hm7) fun m8 hm8 => ?_
                          have hq := hQ 0#64 H7 m8 hle07 (by rw [ite_eq_left rfl]; exact hInv7)
                            (fun h => absurd rfl h) hm8
                          clear hQ; sym => fsteps
                      · rw [ite_eq_right hacc0] at hInv7
                        obtain ⟨accE', haccL', haccNb', hBiNext⟩ := hacc' hacc0
                        have htotNext : 8 * stkInit.length +
                            (Int.toBytes 8 origP.toInt ++ tlL).length = rawCap := by
                          rw [List.length_append, Int.toBytes_length]; omega
                        sym => fsteps_nogrp; ftactic =>
                          exact ih2 (rem - 1#64, acc', H7, accE', .forallE oNm oDom tailE oBi,
                            stkInit, Int.toBytes 8 origP.toInt ++ tlL) m7 (by dsimp only; omega)
                            ⟨hinitLen, by dsimp only; rw [hremSub]; omega, htotNext, hle07, hInv7,
                              haccL', haccNb', hFoldNext, hSpineNext, hOBdEq ▸ hBiNext,
                              fun x hx => hstOkK x (List.mem_append_left _ hx)⟩
                            (by rw [sep_emp]; dsimp only [Fbuf] at hm7; fperm hm7)
                    · intro _ hJbi
                      by_cases hbi0 : oBi.toU8.setWidth 32 = 0#32
                      · rw [hbi0]; sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply ae_has_has_loose_bvars_in_domain_v2 ro hnd
                          dsimp only [vals, Arg.val]
                          refine ⟨Hk, AllocMap.insert ext pis rawCap, rcAdd1 R acc, accE, Fbuf,
                            hInvk, hFr1, haccL,
                            TwoZoneReach.root (by unfold rcSupp rcAdd1; simp), hm4Pack,
                            fun indom m5 _ hm5 => ?_⟩
                          by_cases hin2 : indom = 2#32
                          · subst hin2; clear ih2 hJbi; sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply ae_has_dec_extCore ro hnd
                              dsimp only [vals, Arg.val]
                              refine v2HeapInv_dec hFr1 hInvk hm5 fun _ H6 m6 hle6 _ hInv6 hm6 => ?_
                              have hle06 := lkHeapLeOn_reach_trans hleHk hle6
                              apply wp_call_of_spec
                              apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                              dsimp only [vals, Arg.val]
                              refine ae_free_u64_buf (rawCapF := rawCap)
                                (bsF := bytes64 (stkInit.map Prod.fst) ++
                                  (Int.toBytes 8 origP.toInt ++ tlL)) hpis0 h16S hnoneS hFr
                                (by rw [List.length_append, ae_bytes64_len, List.length_map,
                                  List.length_append, Int.toBytes_length]; omega)
                                (by dsimp only [Fbuf] at hm6; fperm hm6) fun m7 hm7 => ?_
                              have hq := hQ 0#64 H6 m7 hle06 (by rw [ite_eq_left rfl]; exact hInv6)
                                (fun h => absurd rfl h) hm7
                              clear hQ; sym => fsteps
                          · by_cases hin0 : indom = 0#32
                            · subst hin0
                              have hgo := hJbi 0#32 m5 hm5
                              clear hJbi; sym => fsteps
                            · have hgo := hJbi 1#32 m5 hm5
                              clear hJbi; sym => fsteps
                      · have hgo := hJbi (oBi.toU8.setWidth 32) m4 hm4Pack
                        clear hJbi; sym => fsteps)
              clear hJexit
              -- Check loop 1 condition: `cnt < numParams && lk_obj_tag(cur) == 7`
              by_cases hlt : cnt.toNat < numParams.toNat
              · have hult : cnt.ult numParams = true := by simp [BitVec.ult, hlt]
                have hinv2 : LkLiveHeapInv rt H m2 :=
                  lkTwoZoneExt_to_liveHeapInv (by fperm hm2 :
                    (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext pis rawCap) ⋆
                      (bytes pis (bytes64 (st.map Prod.fst) ++ tail) ⋆ F)) m2)
                    hInv.1.2.2.2.2.2.1
                obtain ⟨hdrC, ReC, hnsC, hmHC, hiffC⟩ := ae_tag_is_forall_iff hinv2 hcurL
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
                  dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hnsC])]
                  refine ⟨hdrC, ReC, hmHC, ?_⟩
                  by_cases ht7 : hdrC.tag.setWidth 32 = 7#32
                  · obtain ⟨nmC, domC, bdC, biC, hcurEq⟩ := hiffC.mp ht7
                    subst hcurEq
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_join_state (ts := [i64, i64])
                        (α := BitVec 64 × BitVec 64 × Nat × List UInt8)
                        (fun s => (s.1, s.2.1, ()))
                        (fun ⟨cap1, pis1, rawCap1, tail1⟩ m3 =>
                          pis1 ≠ 0#64 ∧ ext pis1 = none ∧ 16 ≤ cap1.toNat ∧
                          cap1.toNat ≤ 0x01000000 ∧
                          8 * cap1.toNat ≤ rawCap1 ∧ 16 ≤ rawCap1 ∧ rawCap1 % 16 = 0 ∧
                          pis1.toNat + rawCap1 < 2 ^ 64 ∧ cnt.toNat < cap1.toNat ∧
                          8 * st.length + tail1.length = rawCap1 ∧
                          (LkTwoZoneExtInv rt H LkPersistMap.empty
                            (AllocMap.insert ext pis1 rawCap1) ⋆
                            bytes pis1 (bytes64 (st.map Prod.fst) ++ tail1) ⋆ F) m3) ?_ ?_
                      · rintro _ ⟨cap1, pis1, rawCap1, tail1⟩ m3
                          ⟨hpis1, hnone1, hcapGe1, hcapLe1, hrcGe1, h161, h16d1, hfit1,
                            hcntLt1, htot1, hm3⟩
                        dsimp only [Blocks.get]
                        have hcnt1 : (cnt + 1#64).toNat = cnt.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        obtain ⟨_, hm3P, hRepP⟩ := ae_u64buf_push_prep (stk := pis1) (top := cnt)
                          (ws := st.map Prod.fst) (tail := tail1)
                          (by rw [List.length_map]; exact hstLen) (by omega)
                          (by have := hcntLt1; have := hrcGe1; have := htot1; have := hstLen; omega)
                          (by rw [List.length_map]; have := htot1; have := hfit1; omega)
                          (by fperm hm3)
                        c0_hsteps_nogrp
                        refine wp_store_cell64 (by dsimp only [Arg.val]; fperm hm3P)
                          fun m4 hm4 => ?_
                        c0_hsteps_nogrp; dsimp only [Arg.val] at hm4
                        have hm4b := hRepP cur m4 (by fperm hm4)
                        have hm4Pack : (LkTwoZoneExtInv rt H LkPersistMap.empty
                            (AllocMap.insert ext pis1 rawCap1) ⋆
                            bytes pis1 (bytes64
                              ((st ++ [(cur, nmC, domC, bdC, biC)]).map Prod.fst) ++
                              tail1.drop 8) ⋆ F) m4 := by
                          simpa [List.map_append] using (by fperm hm4b :
                            (LkTwoZoneExtInv rt H LkPersistMap.empty
                              (AllocMap.insert ext pis1 rawCap1) ⋆
                              bytes pis1 (bytes64 (st.map Prod.fst ++ [cur]) ++
                                tail1.drop 8) ⋆ F) m4)
                        have hinv4 : LkLiveHeapInv rt H m4 :=
                          lkTwoZoneExt_to_liveHeapInv (by fperm hm4Pack :
                            (LkTwoZoneExtInv rt H LkPersistMap.empty
                              (AllocMap.insert ext pis1 rawCap1) ⋆
                              (bytes pis1 (bytes64
                                ((st ++ [(cur, nmC, domC, bdC, biC)]).map Prod.fst) ++
                                tail1.drop 8) ⋆ F)) m4)
                            hInv.1.2.2.2.2.2.1
                        rcases id hcurL with ⟨nmP, domP, bdP, hcCur, _, _, hbdL⟩
                        obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv4 hcCur
                        rw [array64_cons, array64_cons, array64_cons, array64_nil] at hmC
                        have hbdR : HeapReach H (rcSupp R) bdP :=
                          TwoZoneReach.step hcurR (Or.inl ⟨7, [nmP, domP, bdP], _, hcCur,
                            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
                        have h2off : cur + 8#64 + ((2 : BitVec 32).setWidth 64 <<< 3) =
                            cur + 8#64 + 8 + 8 := by bv_omega
                        apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
                        dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨bdP, _, by rw [h2off]; fperm hmC, ?_⟩
                        exact ih1 (cap1, pis1, cnt + 1#64, bdP, rawCap1, bdC,
                          st ++ [(cur, nmC, domC, bdC, biC)], tail1.drop 8) m4
                          (by simp [lkForallDepth])
                          ⟨hpis1, hnone1, hcapGe1, hcapLe1, hrcGe1, h161, h16d1, hfit1,
                            by dsimp only; simp [hstLen, hcnt1], by dsimp only; rw [hcnt1]; omega,
                            (by dsimp only; simp [List.length_drop]; omega),
                            hbdL, hbdR,
                            by dsimp only; simp only [List.foldr_append, List.foldr_cons,
                              List.foldr_nil]; exact hFold1,
                            ae_spineOk_snoc hSpine1,
                            fun x hx => (List.mem_append.mp hx).elim (hstOk x)
                              (fun h => by simp at h; subst h; exact ⟨hcurL, hcurR⟩)⟩
                          (by rw [sep_emp]; exact hm4Pack)
                      · intro _ hJpush
                        by_cases hfull : cap = cnt
                        · subst hfull
                          c0_hsteps_nogrp
                          rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩; dsimp only [Blocks.get] at hJoom
                          have hOom : _Joom () m2 := hJoom () m2 (by
                            apply wp_call_of_spec
                            apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                            dsimp only [vals, Arg.val]
                            refine ae_free_u64_buf hpis0 h16S hnoneS hFr
                              (by rw [List.length_append, ae_bytes64_len, List.length_map]
                                  exact htotS)
                              hm2 fun mOut hmOut => ?_
                            have hq := hQ 0#64 H mOut (LkHeapLeOn.refl _ H)
                              (by rw [ite_eq_left rfl]; exact hInv) (fun h => absurd rfl h) hmOut
                            clear hQ; sym => fsteps)
                          clear hJoom
                          by_cases hlim :
                              0x01000000 < (cap <<< 1).toNat ∨ (cap <<< 1).toNat ≤ cap.toNat
                          · clear ih1 hExitLoop1 hJpush
                            rcases hlim with h1 | h2
                            · have hgt : (0x01000000#64 : BitVec 64).ult (cap <<< 1) = true := by
                                unfold BitVec.ult; exact decide_eq_true h1
                              sym => fsteps
                            · have hle : (cap <<< 1).ule cap = true := by
                                unfold BitVec.ule; exact decide_eq_true h2
                              sym => fsteps
                          · sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec
                              apply FullWpL1Env2.sfCanonΓL1_has_mheap_realloc ro hnd
                              dsimp only [vals, Arg.val]
                              exact ae_grow_u64_expr_stack hpis0 hnoneS hcapGe hcapLe hrcGe h16S
                                hstLen htotS hlim hm2
                                (fun m3 hm3 => by
                                  clear ih1 hExitLoop1 hJpush hOom; sym => fsteps_nogrp; ftactic =>
                                    apply wp_call_of_spec
                                    apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                                    dsimp only [vals, Arg.val]
                                    refine ae_free_u64_buf hpis0 h16S hnoneS hFr
                                      (by rw [List.length_append, ae_bytes64_len, List.length_map]
                                          exact htotS)
                                      hm3 fun mOut hmOut => ?_
                                    have hq := hQ 0#64 H mOut (LkHeapLeOn.refl _ H)
                                      (by rw [ite_eq_left rfl]; exact hInv)
                                      (fun h => absurd rfl h) hmOut
                                    clear hQ; sym => fsteps)
                                (fun np newCap tail' m3 hnp0 hnoneN hg1 hl1 hr1 h16N h16dN hfitN
                                    hltN htotN hm3 => by
                                  have hgo := hJpush (cap <<< 1, np, newCap, tail') m3
                                    ⟨hnp0, hnoneN, hg1, hl1, hr1, h16N, h16dN, hfitN,
                                      hltN, htotN, hm3⟩
                                  clear hJpush; sym => fsteps)
                        · have hcntLt : cnt.toNat < cap.toNat :=
                            Nat.lt_of_le_of_ne hcntLe fun h => hfull (BitVec.eq_of_toNat_eq h.symm)
                          have hgo := hJpush (cap, pis, rawCap, tail) m2
                            ⟨hpis0, hnoneS, hcapGe, hcapLe, hrcGe, h16S, h16dS, hfitS,
                              hcntLt, htotS, hm2⟩
                          clear hJpush; sym => fsteps
                  · clear ih1; sym => fsteps
              · have hult : cnt.ult numParams = false := by
                  unfold BitVec.ult; exact decide_eq_false hlt
                clear ih1; sym => fsteps

public section

/-! ## 3. Public `sfCanonΓL1` Discharge of `lk_expr_infer_implicit` -/

/-- Direct `sfCanonΓL1` exact-RC value-tracking discharge of `lk_expr_infer_implicit`
(`v2ExprInferImplicitBiEqSpec`), preserving exact `v2ExprBiEq eE rE`! -/
theorem sfCanonΓL1_has_v2_expr_infer_implicit_biEq (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_infer_implicit" v2ExprInferImplicitBiEqSpec := by
  have hI : List.Sublist [lk_expr_infer_implicit_n, lk_expr_infer_implicit] lkInstantiate_fns :=
    ae_sub_filt (fun f => f.name == "lk_expr_infer_implicit_n" ||
      f.name == "lk_expr_infer_implicit") (by t_kernel_rfl)
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_expr_infer_implicit_n])
    (f := lk_expr_infer_implicit)
    (ae_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil, List.cons_append] using
        ae_parts_sub_core (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hI))
    (by t_kernel_rfl) lk_expr_infer_implicit_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun ⟨rt, e, strict, ⟨⟩⟩ m Q hs => ?_
  dsimp [lk_expr_infer_implicit]; unfold Func.wp lk_expr_infer_implicit_body
  apply wp_call_of_spec; apply ae_has_expr_infer_implicit_n ro hnd
  dsimp only [vals, Arg.val]; exact hs

/-- Direct `sfCanonΓL1` exact-RC discharge of `lk_expr_infer_implicit`
(`v2ExprInferImplicitSpec`). -/
theorem sfCanonΓL1_has_v2_expr_infer_implicit (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_infer_implicit" v2ExprInferImplicitSpec := by
  rintro ⟨rt, e, strict, ⟨⟩⟩ m Q X ⟨H, ext, R, eE, F, hInv, hFr, he, heR, hm, hQ⟩
  exact sfCanonΓL1_has_v2_expr_infer_implicit_biEq ro hnd (rt, e, strict, ()) m Q X
    ⟨H, ext, R, eE, F, hInv, hFr, he, heR, hm, fun r H' m' hle hInv' hr hm' =>
      hQ r H' m' hle hInv' (fun hr0 => let ⟨rE, hrL, _⟩ := hr hr0; ⟨rE, hrL⟩) hm'⟩

end

#assert_std3 v2ExprBiEq
#assert_std3 v2ExprInferImplicitBiEqSpec
#assert_std3 sfCanonΓL1_has_v2_expr_infer_implicit_biEq
#assert_std3 sfCanonΓL1_has_v2_expr_infer_implicit

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgExpr
