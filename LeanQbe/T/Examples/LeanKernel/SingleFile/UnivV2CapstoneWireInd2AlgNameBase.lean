/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Builders
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanAx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgNameHyg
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
# V2 Capstone Wiring — Exact-RC Name Helpers (`SingleFile/UnivV2CapstoneWireInd2AlgNameBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Upgrades the `3` legacy `LkBaseWorld` Name algorithms to exact-RC `v2HeapInv` + `LkTwoZoneExtInv`
WPs directly in `sfCanonΓL1 lkSfRtLiveMod ro`:
1. `sfCanonΓL1_has_v2_name_append_after` (`lk_name_append_after` → `v2NameAppendAfterSpec`),
2. `sfCanonΓL1_has_v2_name_append_index_after` (`lk_name_append_index_after` →
   `v2NameAppendIdxAfterSpec`),
3. `sfCanonΓL1_has_v2_name_replace_prefix` (`lk_name_replace_prefix` → `v2NameReplacePfxSpec`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgNameBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Runtime.ProofsLeanObjDec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Abstract Core.ProofsTwoZone
open Core.ProofsCoreAlgName2 Core.ProofsCoreAlgNameHyg
open Kernel FullWpBadHdr FullWpCanon FullWpL1Env FullWpL1Env2
open UnivHeapDen hiding LkHeapDen
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivDeclStepTotalSafeDec (lkHeapLeOn_reach_trans)
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpCtors (lkNameMkStrExtSpec)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_to_liveHeapInv
  lkTwoZoneExt_unpack_mh lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicEnvWpLvlChk (lkTwoZoneExt_realloc_buf)
open UnivAlgExprWpBase (rcAddList)
open UnivArenaSnapWpCleanAx (sfNameEqLiveRoSpec sfCanonΓL1_has_name_eq_liveRo)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2CapstoneWireInd2Builders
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
    throwError "SingleFile.UnivV2CapstoneWireInd2AlgNameBase leaked arch imports: {arch.toList}"

/-! ## 0. Private Sublist, Read-Only, & Memory Helpers -/

/-- List sublist witness from `List.filter`. -/
public theorem an_sub_filt {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs = ys.filter p) : List.Sublist xs ys := by
  rw [h]; exact List.filter_sublist

/-- Lifts a sublist of `lkCoreFullMod.fns` into `lkSfRtCoreEnv_fns`. -/
public theorem an_core_sub_rtCoreEnv {fs : List Fn}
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

/-- Assembles multiheap/obj/name function sublists inside `lkCoreFullMod.fns`. -/
public theorem an_name_sub_core {m o nm : List Fn}
    (hM : List.Sublist m c0MultiHeapMod.fns) (hO : List.Sublist o lkObj_fns)
    (hN : List.Sublist nm lkName_fns) :
    List.Sublist (m ++ o ++ nm) lkCoreFullMod.fns := by
  have h := FullWpL1Check.lkCore_sub_of_parts hM hO hN (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  simpa only [List.append_nil] using h

private theorem an_has_dec_extCore (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec :=
  fun x m Q X h => sfCanonΓL1_has_dec_ext_or_decode ro hnd x m Q X (Or.inl h)

private theorem an_has_alloc_string (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_alloc_string" lkAllocStringSpec := by
  have hM : List.Sublist [c0_mheap_malloc] c0MultiHeapMod.fns :=
    an_sub_filt (fun f => f.name == "c0_mheap_malloc") (by t_kernel_rfl)
  have hO : List.Sublist [lk_alloc_string] lkObj_fns :=
    an_sub_filt (fun f => f.name == "lk_alloc_string") (by t_kernel_rfl)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_malloc]) (f := lk_alloc_string)
    (an_core_sub_rtCoreEnv (by
      simpa only [List.append_nil] using an_name_sub_core hM hO (List.nil_sublist _)))
    (by t_kernel_rfl) lk_alloc_string_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_alloc_string_wp _ (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd) xs m Q _ hs

private theorem an_has_string_len (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_string_len" lkStringLenSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_string_len)
    (an_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil] using
        an_name_sub_core (List.nil_sublist _)
          (an_sub_filt (fun f => f.name == "lk_string_len") (by t_kernel_rfl))
          (List.nil_sublist _)))
    (by t_kernel_rfl) lk_string_len_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_string_len_wp _ xs m Q _ hs)

private theorem an_has_string_append (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_string_append" lkStringAppendSpec := by
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_alloc_string, lk_string_size, lk_string_len])
    (f := lk_string_append)
    (an_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil] using
        an_name_sub_core (List.nil_sublist _)
          (an_sub_filt (fun f => f.name == "lk_alloc_string" || f.name == "lk_string_size" ||
            f.name == "lk_string_len") (by t_kernel_rfl))
          (an_sub_filt (fun f => f.name == "lk_string_append") (by t_kernel_rfl))))
    (by t_kernel_rfl) lk_string_append_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_string_append_wp _ (FullWpL1Env.sfCanonΓL1_has_string_size ro hnd)
        (an_has_string_len ro hnd) (an_has_alloc_string ro hnd) xs m Q _ hs)

private theorem an_has_str_is_hyg (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_str_is_hyg" lkStrIsHygSpec := by
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_string_size, lk_string_byte_at])
    (f := lk_str_is_hyg)
    (an_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil] using
        an_name_sub_core (List.nil_sublist _)
          (an_sub_filt (fun f => f.name == "lk_string_size" || f.name == "lk_string_byte_at")
            (by t_kernel_rfl))
          (an_sub_filt (fun f => f.name == "lk_str_is_hyg") (by t_kernel_rfl))))
    (by t_kernel_rfl) lk_str_is_hyg_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_str_is_hyg_wp _ (FullWpL1Env.sfCanonΓL1_has_string_size ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_string_byte_at ro hnd) xs m Q _ hs)

private theorem an_has_str_is_macro_at (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_str_is_macro_at" lkStrIsMacroAtSpec := by
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_string_size, lk_string_byte_at])
    (f := lk_str_is_macro_at)
    (an_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil] using
        an_name_sub_core (List.nil_sublist _)
          (an_sub_filt (fun f => f.name == "lk_string_size" || f.name == "lk_string_byte_at")
            (by t_kernel_rfl))
          (an_sub_filt (fun f => f.name == "lk_str_is_macro_at") (by t_kernel_rfl))))
    (by t_kernel_rfl) lk_str_is_macro_at_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_str_is_macro_at_wp _ (FullWpL1Env.sfCanonΓL1_has_string_size ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_string_byte_at ro hnd) xs m Q _ hs)

private theorem an_has_name_has_macro_scopes (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_has_macro_scopes" lkNameHasMacroScopesSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    an_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") (by t_kernel_rfl)
  have hN : List.Sublist [lk_str_is_hyg, lk_name_has_macro_scopes] lkName_fns :=
    an_sub_filt (fun f => f.name == "lk_str_is_hyg" || f.name == "lk_name_has_macro_scopes")
      (by t_kernel_rfl)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get, lk_str_is_hyg])
    (f := lk_name_has_macro_scopes)
    (an_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil, List.cons_append] using
        an_name_sub_core (List.nil_sublist _) hO hN))
    (by t_kernel_rfl) lk_name_has_macro_scopes_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_name_has_macro_scopes_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (an_has_str_is_hyg ro hnd) xs m Q _ hs)

private theorem an_has_name_find_macro_at (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_find_macro_at" lkNameFindMacroAtSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    an_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") (by t_kernel_rfl)
  have hN : List.Sublist [lk_str_is_macro_at, lk_name_find_macro_at] lkName_fns :=
    an_sub_filt (fun f => f.name == "lk_str_is_macro_at" || f.name == "lk_name_find_macro_at")
      (by t_kernel_rfl)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get, lk_str_is_macro_at])
    (f := lk_name_find_macro_at)
    (an_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil, List.cons_append] using
        an_name_sub_core (List.nil_sublist _) hO hN))
    (by t_kernel_rfl) lk_name_find_macro_at_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_name_find_macro_at_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (an_has_str_is_macro_at ro hnd) xs m Q _ hs)

private theorem an_reach_mono_roots {H : LkHeapMap} {R1 R2 : BitVec 64 → Prop}
    (hsub : ∀ p, R1 p → R2 p) {q : BitVec 64} (hq : HeapReach H R1 q) : HeapReach H R2 q := by
  induction hq with
  | root hr => exact TwoZoneReach.root (hsub _ hr)
  | step _ he ih => exact TwoZoneReach.step ih he

private theorem an_bytes_append (a : BitVec 64) (xs ys : List UInt8)
    (h : xs.length + ys.length ≤ 2 ^ 64) :
    bytes a (xs ++ ys) = (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) := by
  unfold bytes; exact Mem.At_append_sep xs ys a h

/-- Monotonicity of `HeapReach` when adding one root via `rcAdd1`. -/
public theorem an_reach_mono_rcAdd1 {H : LkHeapMap} {R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : HeapReach H (rcSupp R) q) : HeapReach H (rcSupp (rcAdd1 R x)) q :=
  an_reach_mono_roots (fun p hp => by simp only [rcSupp, rcAdd1] at hp ⊢; split <;> omega) h

/-- Preservation of `HeapReach` along `LkHeapLeOn`. -/
public theorem an_heapReach_mono_on {H H' : LkHeapMap} {R : BitVec 64 → Prop}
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

/-- Extracts `LkLiveObjAtH` from `LiveNameIn`. -/
public theorem an_liveName_liveObj {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hpe

private theorem an_liveStr_liveObj {H : LkHeapMap} {p : BitVec 64} {bs : List UInt8}
    (h : LiveStrIn H p bs) : LkLiveObjAtH H p := by
  rcases h with ⟨_, _, _, ⟨o, _, _, _, ho, _⟩ | ⟨_, _, _, _, hpe, _⟩⟩
  · exact Or.inr (Or.inr ⟨o, ho⟩)
  · cases hpe

private theorem an_not_expr_of_string {H : LkHeapMap} {p : BitVec 64} {hdr : LeanObjHdr}
    {cap sz c u : Nat} {bs : List UInt8} :
    ∀ e : LkExpr, ¬LiveExprIn (LkHeapMap.insert H p ⟨hdr, cap, .string sz c u bs⟩) p e := by
  intro e he
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
    · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
    · cases hpe
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
    · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
    · cases hpe
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
    · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
    · cases hpe
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
    · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
    · cases hpe

private theorem an_lkBox_and1 (x : BitVec 64) : (lkBox x &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k; cases k <;> simp [lkBox]

private theorem an_liveNat_liveObj {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (h : LiveNatIn H p n) : LkLiveObjAtH H p := by
  rcases h with (⟨_, rfl⟩ | ⟨_, eo, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hpe, _⟩
  · exact Or.inr (Or.inl (by unfold isTaggedScalar; rw [an_lkBox_and1]; decide))
  · exact Or.inr (Or.inr ⟨eo, ho⟩)
  · cases hpe

private theorem an_lkHeapObjsMem_insert_not_mem {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj} :
    ∀ {addrs : List (BitVec 64)}, p ∉ addrs →
      lkHeapObjsMem (LkHeapMap.insert H p eo) addrs = lkHeapObjsMem H addrs
  | [], _ => rfl
  | a :: tl, hnot => by
    simp only [List.mem_cons, not_or] at hnot; dsimp only [lkHeapObjsMem, LkHeapMap.insert]
    rw [ite_eq_right (Ne.symm hnot.1), an_lkHeapObjsMem_insert_not_mem hnot.2]

private theorem an_lkHeapObjsMem_split_at {H : LkHeapMap} :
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
      obtain ⟨Rem, hRem⟩ := an_lkHeapObjsMem_split_at hndTl hpTl ho
      let Pa : Mem 64 → Prop :=
        match H a with | some oa => LkHeapObj.atPtr a oa | none => fun _ => False
      refine ⟨Pa ⋆ Rem, fun m hm => ?_⟩; dsimp only [lkHeapObjsMem] at hm
      have h1 : (Pa ⋆ (LkHeapObj.atPtr p o ⋆ Rem)) m := sep_mono_r hRem hm; fperm h1

private theorem an_liveStr_fullAt_in_mR {H : LkHeapMap} {addrs : List (BitVec 64)}
    {s : BitVec 64} {bs : List UInt8} {F : Mem 64 → Prop} {mR : Mem 64}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hmR : (lkHeapObjsMem H addrs ⋆ F) mR) (hs : LiveStrIn H s bs) :
    ∃ ulen : BitVec 64, lkStringFullAt s bs ulen mR := by
  rcases hs with ⟨_, _, hlt, ⟨o, sz, cap, ulen, ho, _, hpay, hsz⟩ | ⟨_, _, _, _, hpe, _⟩⟩
  · obtain ⟨Rem, hRem⟩ := an_lkHeapObjsMem_split_at hnd ((hdom s).mp ⟨o, ho⟩) ho
    have hmS : (LkHeapObj.atPtr s o ⋆ (Rem ⋆ F)) mR := by
      have h0 := sep_mono hRem hmR; fperm h0
    dsimp only [LkHeapObj.atPtr] at hmS; rw [hpay] at hmS; dsimp only [LkObjPayload.atPtr] at hmS
    have hbytes : bytes (s + 32#64) (bs ++ [0]) =
        (bytes (s + 32#64) bs ⋆ bytes (s + 32#64 + BitVec.ofNat 64 bs.length) [0]) :=
      an_bytes_append (s + 32#64) bs [0] (by simp; omega)
    rw [hsz, hbytes] at hmS; exact ⟨BitVec.ofNat 64 ulen, by omega, _, by fperm hmS⟩
  · cases hpe

private theorem an_stringAppend_v2 {rt a b : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : BitVec 64 → Nat} {bsA bsB : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hInv : v2HeapInv H R) (ha : LiveStrIn H a bsA) (hb : LiveStrIn H b bsB)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', H ⊆_heap H' →
      v2HeapInv H' (if p = 0#64 then R else rcAdd1 R p) →
      (p ≠ 0#64 → LiveStrIn H' p (bsA ++ bsB)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (p, ()) m') :
    lkStringAppendSpec (rt, a, b, ()) m Q X := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  let Rrest : Mem 64 → Prop :=
    lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F
  have hmU : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm) ⋆ Rrest) m := by
    dsimp only [LkZoneCoreData.mem] at hmW; dsimp only [Rrest]; fperm hmW
  obtain ⟨mMH, mR, hu, hd, hMH, hR⟩ := sep_iff.mp hmU
  obtain ⟨uA, hFA⟩ := an_liveStr_fullAt_in_mR w.nd w.domH (by dsimp only [Rrest] at hR; fperm hR) ha
  obtain ⟨uB, hFB⟩ := an_liveStr_fullAt_in_mR w.nd w.domH (by dsimp only [Rrest] at hR; fperm hR) hb
  dsimp only [lkStringAppendSpec]
  refine ⟨bsA, bsB, uA, uB, w.regs, w.live, w.rm, mR, ?_, hFA, hFB, ?_⟩
  · have h0 := sep_iff.mpr ⟨mMH, mR, hu, hd, hMH, rfl⟩; fperm h0
  by_cases hov : 0x0FFFFFFF < bsA.length ∨ 0x0FFFFFFF - bsA.length < bsB.length
  · rw [ite_eq_left hov]; exact hQ 0#64 H m (LkHeapLe.refl H) (by rw [ite_eq_left rfl]; exact hInv)
      (fun h => absurd rfl h) hm
  · rw [ite_eq_right hov]
    intro p m' hres
    rcases hres with ⟨rfl, _, hm'⟩ |
        ⟨regs', cap, _, hp0, hpAl, hpNs, htotLe, hcapEq, _, _, hpFit, hnone, hm'⟩
    · have hm'R : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆ Rrest) m' := by
        have h0 := sep_mono_r (Q' := Rrest) (fun _ hx => by rw [← hx]; exact hR) (by fperm hm' :
          ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm) ⋆ Eq mR) m')
        fperm h0
      have hcore := lkZoneCore_pack w (F := LkPersistMem LkPersistMap.empty ⋆ F)
        (by dsimp only [LkZoneCoreData.mem, Rrest] at hm'R ⊢; fperm hm'R)
      exact hQ 0#64 H m' (LkHeapLe.refl H) (by rw [ite_eq_left rfl]; exact hInv)
        (fun h => absurd rfl h) (sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore⟩)
    · let sz := bsA.length + bsB.length + 1
      let eo : LkHeapObj :=
        { hdr := lkMkStringHdr, cap := cap,
          pay := .string sz sz (uA + uB).toNat ((bsA ++ bsB) ++ [0]) }
      have hHpNone : H p = none := by
        cases h : H p with
        | none => rfl
        | some o => rw [(w.objWf p o (Or.inl h)).2.2.2.2.1] at hnone; cases hnone
      have hpNotA : p ∉ w.addrs := fun h => by
        obtain ⟨_, ho⟩ := (w.domH p).mpr h; rw [hHpNone] at ho; cases ho
      have hwfS : eo.pay.Wf eo.hdr eo.cap := by
        dsimp only [eo, LkObjPayload.Wf, lkMkStringHdr, lkTagString]
        refine ⟨rfl, by omega, by omega, by simp [sz]; omega, by omega, by omega⟩
      have hcsS : LkObjCsSzWf eo := fun _ _ hp => by cases hp
      have hlt64 : w.addrs.length + 1 < 2 ^ 64 := by
        have hnodup_le : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n := by
          intro n; induction n with
          | zero =>
            intro l _ hlt; cases l with
            | nil => exact Nat.le_refl 0
            | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
          | succ n ih =>
            intro l hnd hlt
            by_cases hm : n ∈ l
            · have hlen := ih (l.erase n) (hnd.erase _) fun x hx => by
                have hne : x ≠ n := fun h => by
                  subst h; exact List.Nodup.not_mem_erase hnd hx
                have hxm := List.mem_of_mem_erase hx
                have := hlt x hxm; omega
              rw [List.length_erase_of_mem hm] at hlen; omega
            · have hlen := ih l hnd fun x hx => by
                have hne : x ≠ n := fun h => hm (h ▸ hx)
                have := hlt x hx; omega
              omega
        have hmap_nd : (w.addrs.map BitVec.toNat).Nodup := by
          have aux : ∀ l : List (BitVec 64), l.Nodup → (l.map BitVec.toNat).Nodup := fun l => by
            induction l with
            | nil => intro _; exact List.nodup_nil
            | cons x xs ih =>
              intro hnd; rcases List.nodup_cons.mp hnd with ⟨hx, hnd'⟩
              refine List.nodup_cons.mpr ⟨fun h => ?_, ih hnd'⟩
              obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h
              exact hx (BitVec.eq_of_toNat_eq hxy.symm ▸ hy)
          exact aux w.addrs w.nd
        have h0_not : 0 ∉ w.addrs.map BitVec.toNat := by
          intro h; obtain ⟨q, hq, hq0⟩ := List.mem_map.mp h
          obtain ⟨oq, hoq⟩ := (w.domH q).mpr hq
          exact (w.objWf q oq (Or.inl hoq)).1 (BitVec.eq_of_toNat_eq hq0)
        have h1_not : 1 ∉ w.addrs.map BitVec.toNat := by
          intro h; obtain ⟨q, hq, hq1⟩ := List.mem_map.mp h
          obtain ⟨oq, hoq⟩ := (w.domH q).mpr hq
          have hqEq : q = 1#64 := BitVec.eq_of_toNat_eq hq1
          have hsc := (w.objWf q oq (Or.inl hoq)).2.1
          rw [hqEq] at hsc; exact absurd hsc (by decide)
        have hnd2 : (0 :: 1 :: w.addrs.map BitVec.toNat).Nodup :=
          List.nodup_cons.mpr ⟨by simp [h0_not], List.nodup_cons.mpr ⟨h1_not, hmap_nd⟩⟩
        have hle2 := hnodup_le (2 ^ 64) (0 :: 1 :: w.addrs.map BitVec.toNat) hnd2 (fun x hx => by
          simp only [List.mem_cons, List.mem_map] at hx
          rcases hx with rfl | rfl | ⟨q, _, rfl⟩
          · decide
          · decide
          · exact q.isLt)
        simp at hle2; omega
      have hrmEq : (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat = (p :: w.addrs).length + 0 := by
        rw [w.liveObjs]; simp only [List.length_nil, Nat.add_zero, List.length_cons]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
      let w' : LkZoneCoreData rt (LkHeapMap.insert H p eo) [] LkHeapMap.empty 0 ext 0 :=
        { w with
          regs := regs', live := AllocMap.insert w.live p cap, rm := rm', addrs := p :: w.addrs,
          nd := List.nodup_cons.mpr ⟨hpNotA, w.nd⟩, disjHQ := fun _ => Or.inr rfl,
          domH := fun q => by
            by_cases hqp : q = p
            · subst hqp; simp [LkHeapMap.insert]
            · simp [LkHeapMap.insert, hqp, w.domH q],
          liveObjs := by dsimp only [rm']; rw [hrmEq]; simp,
          capPos := fun hpos =>
            let ⟨h1, h2, h3, h4, h5⟩ := w.capPos hpos
            ⟨h1, by
              have hne : w.rm.delStack ≠ p := fun h => by rw [h, hnone] at h2; cases h2
              rw [AllocMap.insert_ne _ hne]; exact h2, h3, h4, h5⟩,
          extra := fun q c hqc => by
            have hql := w.extra q c hqc
            have hne : q ≠ p := fun h => by rw [h, hnone] at hql; cases hql
            rw [AllocMap.insert_ne _ hne]; exact hql,
          objWf := fun q o hqo => by
            rcases hqo with h1 | h2
            · by_cases hqp : q = p
              · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1
                subst h1; exact ⟨hp0, hpNs, hpAl, by dsimp only [eo, lkMkStringHdr]; decide,
                  AllocMap.insert_self _ _ _, hwfS, fun _ _ hm => by cases hm⟩
              · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at h1
                have hw := w.objWf q o (Or.inl h1)
                refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
                  by rw [AllocMap.insert_ne _ hqp]; exact hw.2.2.2.2.1, hw.2.2.2.2.2.1,
                  fun d l hdl => ?_⟩
                have ⟨a, b, hl⟩ := hw.2.2.2.2.2.2 d l hdl
                have hdne : d ≠ p := fun h => by rw [h, hnone] at hl; cases hl
                exact ⟨a, b, by rw [AllocMap.insert_ne _ hdne]; exact hl⟩
            · exact False.elim (by cases h2),
          liveDom := fun q => by
            by_cases hqp : q = p
            · subst hqp; simp [AllocMap.insert_self]
            · rw [AllocMap.insert_ne _ hqp, w.liveDom q]
              simp only [List.mem_cons, hqp, false_or, List.not_mem_nil]
              constructor
              · rintro (h1 | h3 | h4 | ⟨r, o, lc, hro, hmb⟩)
                · exact Or.inl h1
                · exact Or.inr (Or.inl h3)
                · exact Or.inr (Or.inr (Or.inl h4))
                · rcases hro with h1 | h2
                  · have hrne : r ≠ p := fun h => by rw [h, hHpNone] at h1; cases h1
                    exact Or.inr (Or.inr (Or.inr
                      ⟨r, o, lc, Or.inl (by simp [LkHeapMap.insert, hrne, h1]), hmb⟩))
                  · cases h2
              · rintro (h1 | h3 | h4 | ⟨r, o, lc, hro, hmb⟩)
                · exact Or.inl h1
                · exact Or.inr (Or.inl h3)
                · exact Or.inr (Or.inr (Or.inl h4))
                · rcases hro with h1 | h2
                  · by_cases hrp : r = p
                    · subst hrp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1
                      subst h1; dsimp only [eo] at hmb; cases hmb
                    · simp only [LkHeapMap.insert, hrp, ↓reduceIte] at h1
                      exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl h1, hmb⟩))
                  · cases h2 }
      have hm'R : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LkHeapObj.atPtr p eo ⋆ Rrest) m' := by
        have h0 := sep_mono_r (Q' := Rrest) (fun _ hx => by rw [← hx]; exact hR) (by fperm hm' :
          ((MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
            LkHeapObj.atPtr p eo) ⋆ Eq mR) m')
        fperm h0
      have hmTZ' :
          (LkTwoZoneExtInv rt (LkHeapMap.insert H p eo) LkPersistMap.empty ext ⋆ F) m' := by
        have hcore := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆ F) (by
          dsimp only [LkZoneCoreData.mem, w', Rrest, lkHeapObjsMem] at hm'R ⊢
          rw [lkHeapMap_insert_self, an_lkHeapObjsMem_insert_not_mem hpNotA]
          fperm [lkDelStackMem] hm'R)
        exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore⟩
      have ⟨hle1, hInv1⟩ := v2HeapInv_insert_fresh_steal (R := R) (cs := [])
        (by simpa [rcAddList] using hInv) hp0 hpNs hHpNone rfl rfl (fun _ _ _ _ _ h => by cases h)
        hcsS (fun _ h => by cases h) (fun e he => False.elim (an_not_expr_of_string e he))
      have hpStr : LiveStrIn (LkHeapMap.insert H p eo) p (bsA ++ bsB) :=
        ⟨hp0, hpNs, by simp; omega,
          Or.inl ⟨eo, sz, sz, (uA + uB).toNat, lkHeapMap_insert_self H p eo,
          by dsimp only [eo, lkMkStringHdr]; decide, rfl, by simp [sz]⟩⟩
      exact hQ p (LkHeapMap.insert H p eo) m' hle1 (by rw [ite_eq_right hp0]; exact hInv1)
        (fun _ => hpStr) hmTZ'

private def an_readOps_of_liveHeap {rt : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) : LkNameReadOps m where
  RealN nm p := LiveNameIn H p nm ∧ (nm = .anonymous ∨ HeapReach H (rcSupp R) p)
  RealS bs p := LiveStrIn H p bs
  name_anon_ok := ⟨rfl, Or.inl rfl⟩
  name_ne_zero := by
    intro nm p ⟨hn, _⟩; cases nm with
    | anonymous => rw [LiveNameIn, LkName.Realizes] at hn; subst hn; decide
    | str _ _ | num _ _ => rcases hn with ⟨_, _, hc, _⟩; exact hc.1
  name_anon_iff := by
    intro nm p ⟨hn, _⟩; cases nm with
    | anonymous =>
      rw [LiveNameIn, LkName.Realizes] at hn; subst hn
      exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => by decide⟩⟩
    | str _ _ | num _ _ =>
      rcases hn with ⟨_, _, hc, _⟩
      exact ⟨⟨fun h => absurd h (by intro h'; subst h'; exact absurd hc.2.1 (by decide)),
        fun h => by cases h⟩, ⟨fun h => absurd hc.2.1 (by rw [h]; decide), fun h => by cases h⟩⟩
  name_tag_ok := by
    intro nm p Q X ⟨hn, _⟩ hQ; dsimp only [lkObjTagSpec]; cases nm with
    | anonymous =>
      rw [LiveNameIn, LkName.Realizes] at hn; subst hn; rw [ite_eq_left (by decide)]; exact hQ
    | str _ _ =>
      rcases hn with ⟨_, _, hc, _, _⟩; obtain ⟨hdr, _, ht, _, _, hmC⟩ := liveCtor_sep hinv hc
      rw [ite_eq_right (by simp [hc.2.1])]; exact ⟨hdr, _, by fperm hmC, by
        rw [show hdr.tag.setWidth 32 = 1#32 from
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, ht]; rfl)]
        exact hQ⟩
    | num _ _ =>
      rcases hn with ⟨_, _, hc, _, _⟩; obtain ⟨hdr, _, ht, _, _, hmC⟩ := liveCtor_sep hinv hc
      rw [ite_eq_right (by simp [hc.2.1])]; exact ⟨hdr, _, by fperm hmC, by
        rw [show hdr.tag.setWidth 32 = 2#32 from
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, ht]; rfl)]
        exact hQ⟩
  name_str_pre_ok := by
    intro pre bs p Q X ⟨⟨pp, sp, hc, hpp, _⟩, hpR⟩ hQ
    obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil] at hmC
    have hppR : HeapReach H (rcSupp R) pp :=
      TwoZoneReach.step (hpR.resolve_left (by intro h; cases h))
        (Or.inl ⟨1, [pp, sp], scalarToBytes i64 (LkName.str pre bs).hash, hc, List.mem_cons_self⟩)
    exact ⟨pp, _, (by simp; fperm hmC), hQ pp ⟨hpp, Or.inr hppR⟩⟩
  name_str_val_ok := by
    intro pre bs p Q X ⟨⟨pp, sp, hc, _, hsp⟩, _⟩ hQ
    obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil] at hmC
    exact ⟨sp, _, (by
      rw [(show p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 + 8 by bv_omega)]
      fperm hmC), hQ sp hsp⟩
  name_num_pre_ok := by
    intro pre k p Q X ⟨⟨pp, np, hc, hpp, _⟩, hpR⟩ hQ
    obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil] at hmC
    have hppR : HeapReach H (rcSupp R) pp :=
      TwoZoneReach.step (hpR.resolve_left (by intro h; cases h))
        (Or.inl ⟨2, [pp, np], scalarToBytes i64 (LkName.num pre k).hash, hc, List.mem_cons_self⟩)
    exact ⟨pp, _, (by simp; fperm hmC), hQ pp ⟨hpp, Or.inr hppR⟩⟩
  str_is_hyg_ok := by
    intro bs p Q X hs hQ
    rcases hs with ⟨_, _, hlt, ⟨o, sz, cap, ulen, ho, htag, hpay, hsz⟩ | ⟨_, _, _, _, hpe, _⟩⟩
    · obtain ⟨F, hmS⟩ := lkLiveHeapInv_obj_sep hinv ho
      dsimp only [LkHeapObj.atPtr] at hmS; rw [hpay] at hmS; dsimp only [LkObjPayload.atPtr] at hmS
      have hbytes : bytes (p + 32#64) (bs ++ [0]) =
          (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) :=
        an_bytes_append (p + 32#64) bs [0] (by simp; omega)
      rw [hsz, hbytes] at hmS; exact ⟨bs, ⟨by omega, _, by fperm hmS⟩, hQ⟩
    · cases hpe
  str_is_macro_at_ok := by
    intro bs p Q X hs hQ
    rcases hs with ⟨_, _, hlt, ⟨o, sz, cap, ulen, ho, htag, hpay, hsz⟩ | ⟨_, _, _, _, hpe, _⟩⟩
    · obtain ⟨F, hmS⟩ := lkLiveHeapInv_obj_sep hinv ho
      dsimp only [LkHeapObj.atPtr] at hmS; rw [hpay] at hmS; dsimp only [LkObjPayload.atPtr] at hmS
      have hbytes : bytes (p + 32#64) (bs ++ [0]) =
          (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) :=
        an_bytes_append (p + 32#64) bs [0] (by simp; omega)
      rw [hsz, hbytes] at hmS; exact ⟨bs, ⟨by omega, _, by fperm hmS⟩, hQ⟩
    · cases hpe

/-! ## 1. Growable `u64` Scratch-Stack Helpers + Shared Name-Stack Rebuilder -/

/-- Byte length of `bytes64 ws` equals `8 * ws.length`. -/
public theorem an_bytes64_len (ws : List (BitVec 64)) : (bytes64 ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    have h1 : bytes64 (w :: tl) = Int.toBytes 8 w.toInt ++ bytes64 tl := rfl
    rw [h1, List.length_append, Int.toBytes_length, ih, List.length_cons]; omega

private theorem an_bytes64_append (a b : List (BitVec 64)) :
    bytes64 (a ++ b) = bytes64 a ++ bytes64 b := by
  induction a with
  | nil => rfl
  | cons w tl ih =>
    have h1 : bytes64 (w :: (tl ++ b)) = Int.toBytes 8 w.toInt ++ bytes64 (tl ++ b) := rfl
    have h2 : bytes64 (w :: tl) = Int.toBytes 8 w.toInt ++ bytes64 tl := rfl
    rw [List.cons_append, h1, h2, ih, List.append_assoc]

private theorem an_extFramed_insert_buf {ext : AllocMap} {p : BitVec 64} {cap : Nat}
    {F : Mem 64 → Prop} {bs : List UInt8}
    (hp0 : p ≠ 0#64) (hcapPos : 0 < cap) (hlen : bs.length = cap) (hFr : LkExtFramed ext F) :
    LkExtFramed (AllocMap.insert ext p cap) (bytes p bs ⋆ F) := by
  intro q c hqc m hm
  obtain ⟨mB, mF, hu, _, hB, hF⟩ := sep_iff.mp hm; rw [← hu, union_eq, mem_union_iff]
  by_cases hqp : q = p
  · subst hqp; left; rw [bytes] at hB; rw [← hB, mem_At_iff]; exact ⟨0, by omega, by simp⟩
  · right; rw [AllocMap.insert_ne _ hqp] at hqc; exact hFr q c hqc mF hF

/-- Splits the next 8-byte push slot in a growable `u64` stack buffer. -/
public theorem an_u64buf_push_prep {stk top : BitVec 64} {ws : List (BitVec 64)}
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
    rw [an_bytes64_len, htop]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have htl : tail = tail.take 8 ++ tail.drop 8 := (List.take_append_drop 8 tail).symm
  have hlen8 : (tail.take 8).length = 8 := by rw [List.length_take]; omega
  rw [htl, an_bytes_append _ _ _ (by
      rw [an_bytes64_len, List.length_append, hlen8, List.length_drop]; omega),
    an_bytes_append _ _ _ (by rw [hlen8, List.length_drop]; omega), hsh, hlen8] at hm
  have hsh8 : stk + top * 8#64 + BitVec.ofNat 64 8 = stk + top * 8#64 + 8#64 := rfl; rw [hsh8] at hm
  obtain ⟨old, hcell⟩ : ∃ old : BitVec 64, bytes (stk + top * 8#64) (tail.take 8) =
      cell64 (stk + top * 8#64) old := by
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (tail.take 8)), ?_⟩
    change bytes (stk + top * 8#64) (tail.take 8) =
      bytes (stk + top * 8#64) (Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (tail.take 8))).toInt)
    have hEq := Int.toBytes_ofBytes_all (tail.take 8); rw [hlen8] at hEq; rw [toBytes_ofInt_eq, hEq]
  rw [hcell] at hm; refine ⟨old, by fperm hm, fun v m' hm' => ?_⟩
  have hcellV : cell64 (stk + top * 8#64) v = bytes (stk + top * 8#64) (bytes64 [v]) := by
    change bytes (stk + top * 8#64) (Int.toBytes 8 v.toInt) =
      bytes (stk + top * 8#64) (Int.toBytes 8 v.toInt ++ [])
    rw [List.append_nil]
  rw [hcellV] at hm'
  have hfit1 : (bytes64 ws).length + (bytes64 [v] ++ tail.drop 8).length ≤ 2 ^ 64 := by
    rw [an_bytes64_len, List.length_append, an_bytes64_len, List.length_drop]; simp; omega
  have hfit2 : (bytes64 [v]).length + (tail.drop 8).length ≤ 2 ^ 64 := by
    rw [an_bytes64_len, List.length_drop]; simp; omega
  rw [an_bytes64_append, List.append_assoc, an_bytes_append _ _ _ hfit1,
    an_bytes_append _ _ _ hfit2, hsh, an_bytes64_len, (show [v].length = 1 from rfl),
    (show 8 * 1 = 8 from rfl), hsh8]
  fperm hm'

/-- Splits the top 8-byte pop slot in a growable `u64` stack buffer. -/
public theorem an_u64buf_pop_prep {stk top : BitVec 64} {ws : List (BitVec 64)} {x : BitVec 64}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (htop : ws.length = (top - 1#64).toNat) (htopLt : (top - 1#64).toNat < 2 ^ 60)
    (hfit : 8 * (ws.length + 1) + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 (ws ++ [x]) ++ tail) ⋆ F) m) :
    (cell64 (stk + (top - 1#64) * 8#64) x ⋆
     bytes stk (bytes64 ws) ⋆
     bytes (stk + (top - 1#64) * 8#64 + 8#64) tail ⋆ F) m ∧
    (bytes stk (bytes64 ws ++ (Int.toBytes 8 x.toInt ++ tail)) ⋆ F) m := by
  have hsh : stk + BitVec.ofNat 64 (bytes64 ws).length = stk + (top - 1#64) * 8#64 := by
    rw [an_bytes64_len, htop]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hsh8 : stk + (top - 1#64) * 8#64 + BitVec.ofNat 64 8 =
      stk + (top - 1#64) * 8#64 + 8#64 := rfl
  have h1 : (bytes stk (bytes64 ws ++ (Int.toBytes 8 x.toInt ++ tail)) ⋆ F) m := by
    have hcat : bytes64 (ws ++ [x]) ++ tail = bytes64 ws ++ (Int.toBytes 8 x.toInt ++ tail) := by
      rw [an_bytes64_append, List.append_assoc]
      have hx1 : bytes64 [x] = Int.toBytes 8 x.toInt := by
        change Int.toBytes 8 x.toInt ++ [] = _; rw [List.append_nil]
      rw [hx1]
    rwa [hcat] at hm
  refine ⟨?_, h1⟩
  rw [an_bytes_append _ _ _ (by rw [an_bytes64_len, List.length_append, Int.toBytes_length]; omega),
    an_bytes_append _ _ _ (by rw [Int.toBytes_length]; omega), hsh, Int.toBytes_length, hsh8] at h1
  have hc : bytes (stk + (top - 1#64) * 8#64) (Int.toBytes 8 x.toInt) =
      cell64 (stk + (top - 1#64) * 8#64) x := rfl
  rw [hc] at h1; fperm h1

/-- Splits a non-empty list into init and last element. -/
public theorem an_list_snoc {α : Type} : ∀ {xs : List α}, xs ≠ [] → ∃ ys y, xs = ys ++ [y]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: tl, _ =>
    let ⟨ys, z, hz⟩ := an_list_snoc (xs := y :: tl) (by simp)
    ⟨x :: ys, z, by simp [hz]⟩

private def lkNamePushStackPure : List LkName → LkName → LkName
  | [], acc => acc
  | .str _ bs :: tl, acc => lkNamePushStackPure tl (.str acc bs)
  | .num _ k :: tl, acc => lkNamePushStackPure tl (.num acc k)
  | .anonymous :: tl, acc => lkNamePushStackPure tl acc

private theorem an_reattach_macroSuffix_step (cur : LkName) (acc : LkName) :
    acc.appendCore (lkNameMacroSuffix cur) =
      match cur with
      | .anonymous => acc
      | .str pre bs =>
        if bs == lkMacroAtBytes then .str acc bs
        else .str (acc.appendCore (lkNameMacroSuffix pre)) bs
      | .num pre k => .num (acc.appendCore (lkNameMacroSuffix pre)) k := by
  cases cur with
  | anonymous => rfl
  | str pre bs =>
    conv => lhs; unfold lkNameMacroSuffix
    cases hb : (bs == lkMacroAtBytes) <;> simp [hb, LkName.appendCore]
  | num pre k => simp [lkNameMacroSuffix, LkName.appendCore]

private def an_nameDepth : LkName → Nat
  | .anonymous => 0 | .str p _ => an_nameDepth p + 1 | .num p _ => an_nameDepth p + 1

private theorem an_byte_eq_cell8 (a : BitVec 64) (b : UInt8) :
    bytes a [b] = cell (t := i8) a b.toBitVec := by
  unfold bytes cell; dsimp only [Ty.bytes, Ty.size, toBits, scalarToBytes]
  congr 1; congr 1
  have hdec : ∀ bv : BitVec 8, [UInt8.ofBitVec bv] =
      Int.toBytes 1 (BitVec.setWidth 8 bv).toInt := by decide
  exact hdec b.toBitVec

/-- Converts a raw memory `region` into concrete `bytes`. -/
public theorem an_region_to_bytes {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ F) m) : ∃ bs : List UInt8, bs.length = n ∧ (bytes p bs ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨bs, hlen, hbs⟩, h2⟩ := sep_iff.mp hm
  exact ⟨bs, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hbs.symm, h2⟩⟩

/-- Shared Loop-2 `free(stk)` helper over `LkTwoZoneExtInv`. -/
public theorem an_free_buf_step {rt stkF : BitVec 64} {rawCapF : Nat} {H' : LkHeapMap}
    {ext : AllocMap} {bsF : List UInt8} {F : Mem 64 → Prop} {m' : Mem 64}
    {K0 : Post []} {X : XPost}
    (hstk0 : stkF ≠ 0#64) (h16F : 16 ≤ rawCapF) (hnoneF : ext stkF = none)
    (hFr : LkExtFramed ext F) (hbl : bsF.length = rawCapF)
    (hm' : (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext stkF rawCapF) ⋆
      bytes stkF bsF ⋆ F) m')
    (hK : ∀ m'', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m'' → K0 () m'') :
    c0MheapFreeSpec (rt, stkF, ()) m' K0 X := by
  have hEr : AllocMap.erase (AllocMap.insert ext stkF rawCapF) stkF = ext := by
    funext q; by_cases hq : q = stkF
    · subst hq; rw [AllocMap.erase_self, hnoneF]
    · rw [AllocMap.erase_ne _ hq, AllocMap.insert_ne _ hq]
  refine lkTwoZoneExt_free_buf (cap := rawCapF) hstk0 (by omega) (AllocMap.insert_self _ _ _)
    (by rw [hEr]; exact hFr) ?_ (fun m'' hm'' => hK m'' (by rw [hEr] at hm''; exact hm''))
  have h1 : ((LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext stkF rawCapF) ⋆ F) ⋆
      bytes stkF bsF) m' := by fperm hm'
  have h2 := sep_mono_r (Q' := region stkF rawCapF) (fun _ hb => hbl ▸ bytes_to_region hb) h1
  fperm h2

/-- Shared `c0_mheap_realloc` growth step for a `u64` name scratch stack. -/
public theorem an_grow_u64_stack {rt stk cap : BitVec 64} {rawCap : Nat} {H : LkHeapMap}
    {ext : AllocMap} {st : List (BitVec 64 × LkName)} {tail : List UInt8}
    {F : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hstk0 : stk ≠ 0#64) (hnoneS : ext stk = none) (hcapGe : 16 ≤ cap.toNat)
    (hcapLe : cap.toNat ≤ 0x01000000) (hrcGe : 8 * cap.toNat ≤ rawCap) (h16S : 16 ≤ rawCap)
    (hstLen : st.length = cap.toNat) (htotS : 8 * st.length + tail.length = rawCap)
    (hlim : ¬ (0x01000000 < (cap <<< 1).toNat ∨ (cap <<< 1).toNat ≤ cap.toNat))
    (hm2 : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext stk rawCap) ⋆
      bytes stk (bytes64 (st.map Prod.fst) ++ tail) ⋆ F) m2)
    (hOom : ∀ m3, (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext stk rawCap) ⋆
      bytes stk (bytes64 (st.map Prod.fst) ++ tail) ⋆ F) m3 → Q (0#64, ()) m3)
    (hOk : ∀ np newCap tail' m3,
      np ≠ 0#64 → ext np = none → 16 ≤ (cap <<< 1).toNat → (cap <<< 1).toNat ≤ 0x01000000 →
      8 * (cap <<< 1).toNat ≤ newCap → 16 ≤ newCap → newCap % 16 = 0 →
      np.toNat + newCap < 2 ^ 64 → cap.toNat < (cap <<< 1).toNat →
      8 * st.length + tail'.length = newCap →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext np newCap) ⋆
        bytes np (bytes64 (st.map Prod.fst) ++ tail') ⋆ F) m3 → Q (np, ()) m3) :
    c0MheapReallocSpec (rt, stk, (cap <<< 1) <<< 3, ()) m2 Q X := by
  have hlim1 : (cap <<< 1).toNat ≤ 0x01000000 := Nat.le_of_not_lt fun h => hlim (Or.inl h)
  have hlim2 : cap.toNat < (cap <<< 1).toNat := Nat.lt_of_not_le fun h => hlim (Or.inr h)
  have hncapTn : (cap <<< 1).toNat = 2 * cap.toNat := by
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  have hnszTn : ((cap <<< 1) <<< 3).toNat = 16 * cap.toNat := by
    rw [BitVec.toNat_shiftLeft, hncapTn]; simp [Nat.shiftLeft_eq]; omega
  have hnsz0 : (cap <<< 1) <<< 3 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hnszTn] at this; simp at this; omega
  refine lkTwoZoneExt_realloc_buf hstk0 hnsz0 (by omega)
    (by rw [List.length_append, an_bytes64_len, List.length_map]; exact htotS) hnoneS
    hm2 fun np m3 hres3 => ?_
  rcases hres3 with ⟨rfl, hm3⟩ |
      ⟨newCap, bs', hnp0, hnszLe, h16N, h16dN, hfitN, hnoneN, hbs'Len, htake, hm3⟩
  · exact hOom m3 hm3
  · have hminGe : 8 * st.length ≤ min rawCap ((cap <<< 1) <<< 3).toNat := by
      rw [Nat.le_min]; exact ⟨by omega, by rw [hnszTn]; omega⟩
    have hbs'Eq : bs' = bytes64 (st.map Prod.fst) ++ bs'.drop (8 * st.length) := by
      have h1 := congrArg (List.take (8 * st.length)) htake
      have hlenB : (bytes64 (st.map Prod.fst)).length = 8 * st.length := by
        rw [an_bytes64_len, List.length_map]
      rw [List.take_take, Nat.min_eq_left hminGe, List.take_take, Nat.min_eq_left hminGe,
        List.take_append_of_le_length (by rw [hlenB]; exact Nat.le_refl _)] at h1
      rw [← hlenB, List.take_length] at h1; rw [hlenB] at h1
      conv => lhs; rw [← List.take_append_drop (8 * st.length) bs', h1]
    rw [hbs'Eq] at hm3
    exact hOk np newCap (bs'.drop (8 * st.length)) m3 hnp0 hnoneN (by omega) (by omega)
      (by rw [hncapTn]; rw [hnszTn] at hnszLe; omega) h16N h16dN hfitN (by omega)
      (by rw [List.length_drop, hbs'Len]; omega) hm3

/-! ## 2. Exact-RC `lk_name_append_after_core`, `lk_name_reattach_macro_scopes`,
`lk_name_finish_hyg`, & `lk_name_append_after` -/

private def v2NameAppendAfterCoreSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, n, suf, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : BitVec 64 → Nat) (nm : LkName) (bs : List UInt8)
      (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H n nm ∧ (nm = .anonymous ∨ HeapReach H (rcSupp R) n) ∧
      LiveStrIn H suf bs ∧ HeapReach H (rcSupp R) suf ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LiveNameIn H' r (nm.appendAfterCore bs)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

private theorem an_has_name_append_after_core (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_append_after_core" v2NameAppendAfterCoreSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_inc, lk_ctor_get] lkObj_fns :=
    an_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_inc" ||
      f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_mk_str, lk_string_append, lk_name_append_after_core]
      lkName_fns :=
    an_sub_filt (fun f => f.name == "lk_name_mk_str" || f.name == "lk_string_append" ||
      f.name == "lk_name_append_after_core") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_inc, lk_ctor_get, lk_name_mk_str, lk_string_append])
    (f := lk_name_append_after_core)
    (an_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil, List.cons_append] using
        an_name_sub_core (List.nil_sublist _) hO hN))
    (by t_kernel_rfl) lk_name_append_after_core_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun ⟨rt, n, suf, ⟨⟩⟩ m Q hs => ?_
  rcases hs with ⟨H, ext, R, nm, bs, F, hInv, hFr, hnm, hnmR, hsuf, hsufR, hm, hQ⟩
  dsimp [lk_name_append_after_core]; unfold Func.wp lk_name_append_after_core_body
  have hinvL : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jfb, ⟨⟩⟩ ⟨hJfb, _⟩; dsimp only [Blocks.get] at hJfb
    have mkFb : nm.appendAfterCore bs = .str nm bs → _Jfb () m := fun hNotStr => hJfb () m (by
      have hnmInc : n = 0#64 ∨ isTaggedScalar n = true ∨ HeapReach H (rcSupp R) n := by
        rcases hnmR with rfl | hr
        · rw [LiveNameIn, LkName.Realizes] at hnm; subst hnm; exact Or.inr (Or.inl (by decide))
        · exact Or.inr (Or.inr hr)
      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd; dsimp only [vals, Arg.val]
      refine v2HeapInv_inc hInv (an_liveName_liveObj hnm) hnmInc hm
        fun m1 hle1 hInv1 hm1 => ?_
      have hsuf1 := liveStrIn_mono hle1 hsuf
      have hsufR1 := an_heapReach_mono_on hle1.to_on (an_reach_mono_rcAdd1 (x := n) hsufR)
      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd; dsimp only [vals, Arg.val]
      refine v2HeapInv_inc hInv1 (an_liveStr_liveObj hsuf1) (Or.inr (Or.inr hsufR1)) hm1
        fun m2 hle2 hInv2 hm2 => ?_
      apply wp_call_of_spec; apply UnivArenaDriverWpBase.sfCanonΓL1_has_name_mk_str_ext ro hnd
      dsimp only [vals, Arg.val]
      refine v2HeapInv_name_mk_str_step hFr hInv2 (liveNameIn_mono (hle1.trans hle2) hnm)
        (liveStrIn_mono hle2 hsuf1) hm2 fun r H3 m3 hres3 => ?_
      rcases hres3 with ⟨rfl, hle3, hInv3, hm3⟩ | ⟨hr0, hle3, _, hInv3, hrNm, hm3⟩
      · exact hQ 0#64 H3 m3 (lkHeapLeOn_reach_trans (hle1.trans hle2).to_on hle3)
          (by rw [ite_eq_left rfl]; exact hInv3) (fun h => absurd rfl h) hm3
      · exact hQ r H3 m3 ((hle1.trans hle2).trans hle3).to_on
          (by rw [ite_eq_right hr0]; exact hInv3) (fun _ => by rwa [hNotStr]) hm3)
    clear hJfb
    cases nm with
    | anonymous =>
      rw [LiveNameIn, LkName.Realizes] at hnm; subst hnm
      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
      have hfb := mkFb rfl; clear mkFb; sym => fsteps
    | num pre k =>
      rcases hnm with ⟨pp, np, hcNm, _, _⟩
      have hand := (isTaggedScalar_false_iff_and1_eq n).mp hcNm.2.1
      obtain ⟨hdr, _, ht, _, _, hmC⟩ := liveCtor_sep hinvL hcNm
      have ht2 : hdr.tag.setWidth 32 = 2#32 := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, ht]; rfl)
      have hfb := mkFb rfl; clear mkFb; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
        dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hcNm.2.1])]
        refine ⟨hdr, _, by fperm hmC, ?_⟩; rw [ht2]; sym => fsteps
    | str pre sBs =>
      clear mkFb
      rcases hnm with ⟨preP, sP, hcNm, hpre, hsP⟩
      have hand := (isTaggedScalar_false_iff_and1_eq n).mp hcNm.2.1
      obtain ⟨hdr, _, ht, _, _, hmC⟩ := liveCtor_sep hinvL hcNm
      have ht1 : hdr.tag.setWidth 32 = 1#32 := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, ht]; rfl)
      rw [array64_cons, array64_cons, array64_nil] at hmC
      have hpreR : HeapReach H (rcSupp R) preP :=
        TwoZoneReach.step (hnmR.resolve_left (by intro h; cases h))
          (Or.inl ⟨1, [preP, sP], scalarToBytes i64 (LkName.str pre sBs).hash,
            hcNm, List.mem_cons_self⟩)
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
        dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hcNm.2.1])]
        refine ⟨hdr, _, by fperm hmC, ?_⟩; rw [ht1]; sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
          dsimp only [vals, Arg.val, lkCtorGetSpec]; refine ⟨preP, _, (by simp; fperm hmC), ?_⟩
          apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
          dsimp only [vals, Arg.val, lkCtorGetSpec]; refine ⟨sP, _, (by
            rw [(show n + 8#64 + BitVec.setWidth 64 (1 : BitVec 32) <<< 3 =
              n + 8#64 + 8 by bv_omega)]
            fperm hmC), ?_⟩
          apply wp_call_of_spec; apply an_has_string_append ro hnd; dsimp only [vals, Arg.val]
          refine an_stringAppend_v2 hInv hsP hsuf hm fun ns H1 m1 hle1 hInv1 hnsStr hm1 => ?_
          by_cases hns0 : ns = 0#64
          · subst hns0; rw [ite_eq_left rfl] at hInv1
            have hq := hQ 0#64 H1 m1 hle1.to_on (by rw [ite_eq_left rfl]; exact hInv1)
              (fun h => absurd rfl h) hm1
            clear hQ; sym => fsteps
          · rw [ite_eq_right hns0] at hInv1
            have hpre1 := liveNameIn_mono hle1 hpre
            have hpreR1 := an_heapReach_mono_on hle1.to_on (an_reach_mono_rcAdd1 (x := ns) hpreR)
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd
              dsimp only [vals, Arg.val]
              refine v2HeapInv_inc hInv1 (an_liveName_liveObj hpre1) (Or.inr (Or.inr hpreR1)) hm1
                fun m2 hle2 hInv2 hm2 => ?_
              have hSwap : rcAdd1 (rcAdd1 R ns) preP = rcAdd1 (rcAdd1 R preP) ns := by
                funext q; unfold rcAdd1; split <;> split <;> omega
              apply wp_call_of_spec
              apply UnivArenaDriverWpBase.sfCanonΓL1_has_name_mk_str_ext ro hnd
              dsimp only [vals, Arg.val]
              refine v2HeapInv_name_mk_str_step hFr (hSwap ▸ hInv2) (liveNameIn_mono hle2 hpre1)
                (liveStrIn_mono hle2 (hnsStr hns0)) hm2 fun r H3 m3 hres3 => ?_
              rcases hres3 with ⟨rfl, hle3, hInv3, hm3⟩ | ⟨hr0, hle3, _, hInv3, hrNm, hm3⟩
              · exact hQ 0#64 H3 m3 (lkHeapLeOn_reach_trans (LkHeapLeOn.anti (fun _ _ => trivial)
                  (hle1.trans hle2)) hle3)
                  (by rw [ite_eq_left rfl]; exact hInv3) (fun h => absurd rfl h) hm3
              · exact hQ r H3 m3 (LkHeapLeOn.anti (fun _ _ => trivial)
                  ((hle1.trans hle2).trans hle3))
                  (by rw [ite_eq_right hr0]; exact hInv3) (fun _ => hrNm) hm3

private def v2NameReattachSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nb, orig, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : BitVec 64 → Nat) (nbN origN : LkName)
      (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H nb nbN ∧ HeapReach H (rcSupp R) nb ∧
      LiveNameIn H orig origN ∧ HeapReach H (rcSupp R) orig ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LiveNameIn H' r (nbN.appendCore (lkNameMacroSuffix origN))) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- Helper discharging Loop 2 of `lk_name_reattach_macro_scopes` & `lk_name_replace_prefix`
for a popped `.str` `node`. -/
public theorem an_loop2_pop_str {rt stkF acc ndP : BitVec 64} {rawCapF : Nat}
    {H Hk : LkHeapMap} {ext : AllocMap} {R : BitVec 64 → Nat}
    {accN ndPre : LkName} {ndBs : List UInt8}
    {stkInit : List (BitVec 64 × LkName)} {tlL : List UInt8} {F : Mem 64 → Prop} {m3 : Mem 64}
    (hstk0 : stkF ≠ 0#64) (h16F : 16 ≤ rawCapF)
    (htotK : 8 * (stkInit.length + 1) + tlL.length = rawCapF)
    (hleHk : LkHeapLeOn (HeapReach H (rcSupp R)) H Hk)
    (hInvk : v2HeapInv Hk (rcAdd1 R acc)) (hFr : LkExtFramed ext F)
    (haccNm : LiveNameIn Hk acc accN)
    (hndK : LiveNameIn Hk ndP (.str ndPre ndBs))
    (hndRK : HeapReach Hk (rcSupp (rcAdd1 R acc)) ndP)
    (hm3Pack : (LkTwoZoneExtInv rt Hk LkPersistMap.empty (AllocMap.insert ext stkF rawCapF) ⋆
      (bytes stkF (bytes64 (stkInit.map Prod.fst) ++ (Int.toBytes 8 ndP.toInt ++ tlL)) ⋆ F)) m3) :
    ∃ (partP : BitVec 64) (Rp : Mem 64 → Prop),
      (cell64 (ndP + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3)) partP ⋆ Rp) m3 ∧
      ∀ {K : Post []} {X : XPost},
        (∀ m4, (LkTwoZoneExtInv rt (LkHeapMap.incAtN Hk partP 1) LkPersistMap.empty
            (AllocMap.insert ext stkF rawCapF) ⋆
            (bytes stkF (bytes64 (stkInit.map Prod.fst) ++
              (Int.toBytes 8 ndP.toInt ++ tlL)) ⋆ F)) m4 →
          (∃ hdr4 R4, isTaggedScalar ndP = false ∧ hdr4.tag.setWidth 32 = 1#32 ∧
            (LeanObjHdr.bytesRep.atPtr ndP hdr4 ⋆ R4) m4) →
          (∀ {K2 : Post [i64]} {X2 : XPost},
            (∀ nxt H5 m5,
              ((nxt = 0#64 ∧ LkHeapLeOn (HeapReach H (rcSupp R)) H H5 ∧ v2HeapInv H5 R ∧
                (LkTwoZoneExtInv rt H5 LkPersistMap.empty (AllocMap.insert ext stkF rawCapF) ⋆
                  bytes stkF (bytes64 (stkInit.map Prod.fst) ++
                    (Int.toBytes 8 ndP.toInt ++ tlL)) ⋆ F) m5) ∨
               (nxt ≠ 0#64 ∧ LkHeapLeOn (HeapReach H (rcSupp R)) H H5 ∧
                v2HeapInv H5 (rcAdd1 R nxt) ∧ LiveNameIn H5 nxt (.str accN ndBs) ∧
                (LkTwoZoneExtInv rt H5 LkPersistMap.empty (AllocMap.insert ext stkF rawCapF) ⋆
                  bytes stkF (bytes64 (stkInit.map Prod.fst) ++
                    (Int.toBytes 8 ndP.toInt ++ tlL)) ⋆ F) m5)) → K2 (nxt, ()) m5) →
            lkNameMkStrExtSpec (rt, acc, partP, ()) m4 K2 X2) → K () m4) →
        lkIncSpec (partP, ()) m3 K X := by
  have hinvK : LkLiveHeapInv rt Hk m3 :=
    lkTwoZoneExt_to_liveHeapInv hm3Pack hInvk.1.2.2.2.2.2.1
  rcases hndK with ⟨ndPreP, partP, hcNd, _, hpartS⟩
  obtain ⟨_, _, _, _, _, hmNd⟩ := liveCtor_sep hinvK hcNd
  rw [array64_cons, array64_cons, array64_nil] at hmNd
  have hpartR : HeapReach Hk (rcSupp (rcAdd1 R acc)) partP :=
    TwoZoneReach.step hndRK (Or.inl ⟨1, [ndPreP, partP],
      scalarToBytes i64 (LkName.str ndPre ndBs).hash, hcNd,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hFr1 : LkExtFramed (AllocMap.insert ext stkF rawCapF)
      (bytes stkF (bytes64 (stkInit.map Prod.fst) ++ (Int.toBytes 8 ndP.toInt ++ tlL)) ⋆ F) :=
    an_extFramed_insert_buf hstk0 (by omega)
      (by rw [List.length_append, an_bytes64_len, List.length_map,
            List.length_append, Int.toBytes_length]; omega) hFr
  refine ⟨partP, _, (by rw [show ndP + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) =
    ndP + 8#64 + 8 by bv_omega]; fperm hmNd), fun hK => ?_⟩
  refine v2HeapInv_inc hInvk (an_liveStr_liveObj hpartS) (Or.inr (Or.inr hpartR)) hm3Pack
    fun m4 hleInc2 hInv4 hm4 => ?_
  have hinv4 : LkLiveHeapInv rt (LkHeapMap.incAtN Hk partP 1) m4 :=
    lkTwoZoneExt_to_liveHeapInv hm4 hInv4.1.2.2.2.2.2.1
  obtain ⟨hdrNd4, _, htNd4, _, _, hmNd4⟩ :=
    liveCtor_sep hinv4 (lkTwoZoneCtor_mono hleInc2.to_lkHeapMono hcNd)
  refine hK m4 hm4 ⟨hdrNd4, _, hcNd.2.1, BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, htNd4]; rfl), by fperm hmNd4⟩ fun hK2 => ?_
  refine v2HeapInv_name_mk_str_step hFr1 hInv4 (liveNameIn_mono hleInc2 haccNm)
    (liveStrIn_mono hleInc2 hpartS) hm4 fun nxt H5 m5 hres5 => ?_
  rcases hres5 with ⟨rfl, hle5, hInv5, hm5⟩ | ⟨hnxt0, hle5, _, hInv5, hnxtNm, hm5⟩
  · exact hK2 0#64 H5 m5 (Or.inl ⟨rfl, lkHeapLeOn_reach_trans hleHk
      (lkHeapLeOn_reach_trans hleInc2.to_on hle5), hInv5, by fperm hm5⟩)
  · exact hK2 nxt H5 m5 (Or.inr ⟨hnxt0, lkHeapLeOn_reach_trans hleHk (hleInc2.trans hle5).to_on,
      hInv5, hnxtNm, by fperm hm5⟩)

/-- Loop-2 rebuild helper for popping a `.num` node off the name stack. -/
public theorem an_loop2_pop_num {rt stkF acc ndP : BitVec 64} {rawCapF : Nat}
    {H Hk : LkHeapMap} {ext : AllocMap} {R : BitVec 64 → Nat} {accN ndPre : LkName} {ndK : Nat}
    {stkInit : List (BitVec 64 × LkName)} {tlL : List UInt8} {F : Mem 64 → Prop} {m3 : Mem 64}
    (hstk0 : stkF ≠ 0#64) (h16F : 16 ≤ rawCapF)
    (htotK : 8 * (stkInit.length + 1) + tlL.length = rawCapF)
    (hleHk : LkHeapLeOn (HeapReach H (rcSupp R)) H Hk)
    (hInvk : v2HeapInv Hk (rcAdd1 R acc)) (hFr : LkExtFramed ext F)
    (haccNm : LiveNameIn Hk acc accN)
    (hndK : LiveNameIn Hk ndP (.num ndPre ndK))
    (hndRK : HeapReach Hk (rcSupp (rcAdd1 R acc)) ndP)
    (hm3Pack : (LkTwoZoneExtInv rt Hk LkPersistMap.empty (AllocMap.insert ext stkF rawCapF) ⋆
      (bytes stkF (bytes64 (stkInit.map Prod.fst) ++ (Int.toBytes 8 ndP.toInt ++ tlL)) ⋆ F)) m3) :
    ∃ (partP : BitVec 64) (Rp : Mem 64 → Prop),
      (cell64 (ndP + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3)) partP ⋆ Rp) m3 ∧
      ∀ {K : Post []} {X : XPost},
        (∀ m4, (LkTwoZoneExtInv rt (LkHeapMap.incAtN Hk partP 1) LkPersistMap.empty
            (AllocMap.insert ext stkF rawCapF) ⋆
            (bytes stkF (bytes64 (stkInit.map Prod.fst) ++
              (Int.toBytes 8 ndP.toInt ++ tlL)) ⋆ F)) m4 →
          (∃ hdr4 R4, isTaggedScalar ndP = false ∧ hdr4.tag.setWidth 32 = 2#32 ∧
            (LeanObjHdr.bytesRep.atPtr ndP hdr4 ⋆ R4) m4) →
          (∀ {K2 : Post [i64]} {X2 : XPost},
            (∀ nxt H5 m5,
              ((nxt = 0#64 ∧ LkHeapLeOn (HeapReach H (rcSupp R)) H H5 ∧ v2HeapInv H5 R ∧
                (LkTwoZoneExtInv rt H5 LkPersistMap.empty (AllocMap.insert ext stkF rawCapF) ⋆
                  bytes stkF (bytes64 (stkInit.map Prod.fst) ++
                    (Int.toBytes 8 ndP.toInt ++ tlL)) ⋆ F) m5) ∨
               (nxt ≠ 0#64 ∧ LkHeapLeOn (HeapReach H (rcSupp R)) H H5 ∧
                v2HeapInv H5 (rcAdd1 R nxt) ∧ LiveNameIn H5 nxt (.num accN ndK) ∧
                (LkTwoZoneExtInv rt H5 LkPersistMap.empty (AllocMap.insert ext stkF rawCapF) ⋆
                  bytes stkF (bytes64 (stkInit.map Prod.fst) ++
                    (Int.toBytes 8 ndP.toInt ++ tlL)) ⋆ F) m5)) → K2 (nxt, ()) m5) →
            v2NameMkNumSpec (rt, acc, partP, ()) m4 K2 X2) → K () m4) →
        lkIncSpec (partP, ()) m3 K X := by
  have hinvK : LkLiveHeapInv rt Hk m3 :=
    lkTwoZoneExt_to_liveHeapInv hm3Pack hInvk.1.2.2.2.2.2.1
  rcases hndK with ⟨ndPreP, partP, hcNd, _, hpartN⟩
  obtain ⟨_, _, _, _, _, hmNd⟩ := liveCtor_sep hinvK hcNd
  rw [array64_cons, array64_cons, array64_nil] at hmNd
  have hpartR : HeapReach Hk (rcSupp (rcAdd1 R acc)) partP :=
    TwoZoneReach.step hndRK (Or.inl ⟨2, [ndPreP, partP],
      scalarToBytes i64 (LkName.num ndPre ndK).hash, hcNd,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hFr1 : LkExtFramed (AllocMap.insert ext stkF rawCapF)
      (bytes stkF (bytes64 (stkInit.map Prod.fst) ++ (Int.toBytes 8 ndP.toInt ++ tlL)) ⋆ F) :=
    an_extFramed_insert_buf hstk0 (by omega)
      (by rw [List.length_append, an_bytes64_len, List.length_map,
            List.length_append, Int.toBytes_length]; omega) hFr
  refine ⟨partP, _, (by rw [show ndP + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) =
    ndP + 8#64 + 8 by bv_omega]; fperm hmNd), fun hK => ?_⟩
  refine v2HeapInv_inc hInvk (an_liveNat_liveObj hpartN) (Or.inr (Or.inr hpartR)) hm3Pack
    fun m4 hleInc2 hInv4 hm4 => ?_
  have hinv4 : LkLiveHeapInv rt (LkHeapMap.incAtN Hk partP 1) m4 :=
    lkTwoZoneExt_to_liveHeapInv hm4 hInv4.1.2.2.2.2.2.1
  obtain ⟨hdrNd4, _, htNd4, _, _, hmNd4⟩ :=
    liveCtor_sep hinv4 (lkTwoZoneCtor_mono hleInc2.to_lkHeapMono hcNd)
  refine hK m4 hm4 ⟨hdrNd4, _, hcNd.2.1, BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, htNd4]; rfl), by fperm hmNd4⟩ fun hK2 => ?_
  refine ⟨LkHeapMap.incAtN Hk partP 1, AllocMap.insert ext stkF rawCapF, R, accN, ndK,
    bytes stkF (bytes64 (stkInit.map Prod.fst) ++ (Int.toBytes 8 ndP.toInt ++ tlL)) ⋆ F,
    hInv4, hFr1, liveNameIn_mono hleInc2 haccNm, liveNatIn_mono hleInc2 hpartN, hm4,
    fun nxt H5 m5 hle5 hInv5 hnxtNm hm5 => ?_⟩
  have hle05 := lkHeapLeOn_reach_trans hleHk (lkHeapLeOn_reach_trans hleInc2.to_on hle5)
  by_cases hnxt0 : nxt = 0#64
  · subst hnxt0; rw [ite_eq_left rfl] at hInv5
    exact hK2 0#64 H5 m5 (Or.inl ⟨rfl, hle05, hInv5, by fperm hm5⟩)
  · rw [ite_eq_right hnxt0] at hInv5
    exact hK2 nxt H5 m5 (Or.inr ⟨hnxt0, hle05, hInv5, hnxtNm hnxt0, by fperm hm5⟩)

private theorem an_has_name_reattach_macro_scopes (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_reattach_macro_scopes" v2NameReattachSpec := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    an_sub_filt (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" ||
      f.name == "c0_mheap_realloc") (by t_kernel_rfl)
  have hO : List.Sublist [lk_obj_tag, lk_inc, lk_ctor_get] lkObj_fns :=
    an_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_inc" ||
      f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_mk_str, lk_name_mk_num, lk_str_is_macro_at,
      lk_name_reattach_macro_scopes] lkName_fns :=
    an_sub_filt (fun f => f.name == "lk_name_mk_str" || f.name == "lk_name_mk_num" ||
      f.name == "lk_str_is_macro_at" || f.name == "lk_name_reattach_macro_scopes") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_inc, lk_ctor_get,
      lk_name_mk_str, lk_name_mk_num, lk_str_is_macro_at])
    (f := lk_name_reattach_macro_scopes)
    (an_core_sub_rtCoreEnv (by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        an_name_sub_core hM hO hN))
    (by t_kernel_rfl) lk_name_reattach_macro_scopes_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun ⟨rt, newBase, orig, ⟨⟩⟩ m0 Q hs => ?_
  rcases hs with ⟨H, ext, R, nbN, origN, F, hInv, hFr, hnb, hnbR, horig, horigR, hm0, hQ⟩
  dsimp [lk_name_reattach_macro_scopes]; unfold Func.wp lk_name_reattach_macro_scopes_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd
    dsimp only [vals, Arg.val]; refine lkTwoZoneExt_malloc_buf hm0 fun raw0 m1 hres1 => ?_
    rcases hres1 with ⟨rfl, hm1⟩ | ⟨rawCap0, hraw0, _, h128, _, h16, h16d, hfit0, hnone0, _, hm1⟩
    · have hq := hQ 0#64 H m1 (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hInv)
        (fun h => absurd rfl h) hm1
      clear hQ; sym => fsteps
    · obtain ⟨bs0, hbs0Len, hm1b⟩ :=
        an_region_to_bytes (by fperm hm1 : (region raw0 rawCap0 ⋆ _) m1)
      have hm1b : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw0 rawCap0) ⋆
          bytes raw0 bs0 ⋆ F) m1 := by fperm hm1b
      have h128' : 128 ≤ rawCap0 := by simpa using h128
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩; dsimp only [Blocks.get] at hJbrk
        have hAfter1 : ∀ (capF stkF topF curF : BitVec 64) (oomF : BitVec 32) (rawCapF : Nat)
            (stF : List (BitVec 64 × LkName)) (tailF : List UInt8) (mF : Mem 64),
            stkF ≠ 0#64 → ext stkF = none → 16 ≤ capF.toNat → capF.toNat ≤ 0x01000000 →
            8 * capF.toNat ≤ rawCapF → 16 ≤ rawCapF → rawCapF % 16 = 0 →
            stkF.toNat + rawCapF < 2 ^ 64 →
            stF.length = topF.toNat → topF.toNat ≤ capF.toNat →
            8 * stF.length + tailF.length = rawCapF →
            (∀ x ∈ stF, LiveNameIn H x.1 x.2 ∧ HeapReach H (rcSupp R) x.1 ∧ x.2 ≠ .anonymous) →
            (oomF = 0#32 → lkNamePushStackPure (stF.reverse.map Prod.snd) nbN =
              nbN.appendCore (lkNameMacroSuffix origN)) →
            (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext stkF rawCapF) ⋆
              bytes stkF (bytes64 (stF.map Prod.fst) ++ tailF) ⋆ F) mF →
            _Jbrk (capF, stkF, topF, curF, oomF, ()) mF := by
          intro capF stkF topF curF oomF rawCapF stF tailF mF hstk0 hnoneF hcapGe hcapLe hrcGe h16F
            h16dF hfitF hstLen htopLe htotF hstOk hPure hmF
          refine hJbrk _ _ ?_
          by_cases hoom : oomF ≠ 0#32
          · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
              dsimp only [vals, Arg.val]; refine an_free_buf_step hstk0 h16F hnoneF hFr
                (by rw [List.length_append, an_bytes64_len, List.length_map]; exact htotF)
                hmF fun mOut hmOut => ?_
              have hq := hQ 0#64 H mOut (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hInv)
                (fun h => absurd rfl h) hmOut
              clear hQ; sym => fsteps
          · have hoom0 : oomF = 0#32 := Classical.not_not.mp hoom; subst hoom0
            have hPure0 := hPure rfl; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd
              dsimp only [vals, Arg.val]
              refine v2HeapInv_inc hInv (an_liveName_liveObj hnb) (Or.inr (Or.inr hnbR))
                (by fperm hmF : (LkTwoZoneExtInv rt H LkPersistMap.empty
                  (AllocMap.insert ext stkF rawCapF) ⋆
                  (bytes stkF (bytes64 (stF.map Prod.fst) ++ tailF) ⋆ F)) mF)
                fun m2 hleInc hInv2 hm2 => ?_
              have hm2 : (LkTwoZoneExtInv rt (LkHeapMap.incAtN H newBase 1) LkPersistMap.empty
                  (AllocMap.insert ext stkF rawCapF) ⋆
                  bytes stkF (bytes64 (stF.map Prod.fst) ++ tailF) ⋆ F) m2 := by fperm hm2
              refine wp_while_record (ts := [i64, i64])
                (α := BitVec 64 × BitVec 64 × LkHeapMap × LkName × List (BitVec 64 × LkName) ×
                  List UInt8)
                (fun s => (s.1, s.2.1, ())) (fun s => s.1.toNat)
                (fun s =>
                  s.2.2.2.2.1.length = s.1.toNat ∧ s.1.toNat ≤ capF.toNat ∧
                  8 * s.2.2.2.2.1.length + s.2.2.2.2.2.length = rawCapF ∧
                  LkHeapLeOn (HeapReach H (rcSupp R)) H s.2.2.1 ∧
                  v2HeapInv s.2.2.1 (rcAdd1 R s.2.1) ∧ LiveNameIn s.2.2.1 s.2.1 s.2.2.2.1 ∧
                  lkNamePushStackPure (s.2.2.2.2.1.reverse.map Prod.snd) s.2.2.2.1 =
                    nbN.appendCore (lkNameMacroSuffix origN) ∧
                  ∀ x ∈ s.2.2.2.2.1, LiveNameIn H x.1 x.2 ∧ HeapReach H (rcSupp R) x.1 ∧
                    x.2 ≠ .anonymous)
                (fun s =>
                  LkTwoZoneExtInv rt s.2.2.1 LkPersistMap.empty (AllocMap.insert ext stkF rawCapF) ⋆
                    bytes stkF (bytes64 (s.2.2.2.2.1.map Prod.fst) ++ s.2.2.2.2.2) ⋆ F) emp
                (fun _ hL2 => hL2 (topF, newBase, LkHeapMap.incAtN H newBase 1, nbN, stF, tailF) m2
                  ⟨hstLen, htopLe, htotF, hleInc.to_on, hInv2, liveNameIn_mono hleInc hnb,
                    hPure0, hstOk⟩ (by rw [sep_emp]; exact hm2))
                fun _ ⟨rem, acc, Hk, accN, stkL, tlL⟩ m3
                  ⟨hlenK, hremLe, htotK, hleHk, hInvk, haccNm, hPureK, hstOkK⟩ hm3 ih2 => ?_
              rw [sep_emp] at hm3
              dsimp only [Blocks.get] at hlenK hremLe htotK hleHk hInvk haccNm hPureK hstOkK ⊢
              by_cases hrem0 : rem = 0#64
              · subst hrem0
                have hnil : stkL = [] := List.eq_nil_of_length_eq_zero hlenK; subst hnil
                have hAccEq : accN = nbN.appendCore (lkNameMacroSuffix origN) := by
                  simpa [lkNamePushStackPure] using hPureK
                have hacc0 : acc ≠ 0#64 := by
                  cases accN with
                  | anonymous => rw [haccNm]; decide
                  | str _ _ | num _ _ => rcases haccNm with ⟨_, _, hc, _⟩; exact hc.1
                clear ih2; sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                  dsimp only [vals, Arg.val]
                  refine an_free_buf_step hstk0 h16F hnoneF hFr (by simpa [bytes64] using htotK) hm3
                    fun m4 hm4 => ?_
                  have hq := hQ acc Hk m4 hleHk (by rw [ite_eq_right hacc0]; exact hInvk)
                    (fun _ => hAccEq ▸ haccNm) hm4
                  clear hQ; sym => fsteps
              · have hremPos : 0 < rem.toNat :=
                  Nat.pos_of_ne_zero fun h => hrem0 (BitVec.eq_of_toNat_eq h)
                have hult : (0#64 : BitVec 64).ult rem = true := by simp [BitVec.ult, hremPos]
                have hremSub : (rem - 1#64).toNat = rem.toNat - 1 := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega)),
                    show (1#64 : BitVec 64).toNat = 1 from rfl]
                have hneL : stkL ≠ [] := fun h => by rw [h] at hlenK; simp at hlenK; omega
                obtain ⟨stkInit, ⟨ndP, ndN⟩, rfl⟩ := an_list_snoc hneL
                have hinitLen : stkInit.length = (rem - 1#64).toNat := by simp at hlenK; omega
                have htotK' : 8 * (stkInit.length + 1) + tlL.length = rawCapF := by
                  simpa using htotK
                have ⟨hndH, hndRH, hndNeA⟩ := hstOkK (ndP, ndN) (by simp)
                have hndK : LiveNameIn Hk ndP ndN :=
                  liveNameIn_mono_on hleHk (fun _ _ hx he => TwoZoneReach.step hx he) hndRH hndH
                have hndRK : HeapReach Hk (rcSupp (rcAdd1 R acc)) ndP :=
                  an_reach_mono_rcAdd1 (an_heapReach_mono_on hleHk hndRH)
                obtain ⟨hm3Pop, hm3Rest⟩ := an_u64buf_pop_prep (stk := stkF) (top := rem)
                  (ws := stkInit.map Prod.fst) (x := ndP) (tail := tlL)
                  (by rw [List.length_map]; exact hinitLen) (by omega)
                  (by rw [List.length_map]; have := htotK'; have := hfitF; omega)
                  (by simpa [List.map_append] using (by fperm hm3 :
                    (bytes stkF (bytes64 ((stkInit ++ [(ndP, ndN)]).map Prod.fst) ++ tlL) ⋆
                      (LkTwoZoneExtInv rt Hk LkPersistMap.empty (AllocMap.insert ext stkF rawCapF) ⋆
                        F)) m3))
                have hm3Pack : (LkTwoZoneExtInv rt Hk LkPersistMap.empty
                    (AllocMap.insert ext stkF rawCapF) ⋆
                    (bytes stkF (bytes64 (stkInit.map Prod.fst) ++
                      (Int.toBytes 8 ndP.toInt ++ tlL)) ⋆ F)) m3 := by fperm hm3Rest
                have hPureStep :
                    (match ndN with
                     | .str _ bs =>
                       lkNamePushStackPure (stkInit.reverse.map Prod.snd) (.str accN bs)
                     | .num _ k => lkNamePushStackPure (stkInit.reverse.map Prod.snd) (.num accN k)
                     | .anonymous => accN) = nbN.appendCore (lkNameMacroSuffix origN) := by
                  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
                    List.map_cons] at hPureK
                  cases ndN with
                  | anonymous => exact absurd rfl hndNeA
                  | str _ _ | num _ _ => exact hPureK
                c0_hsteps_nogrp
                refine wp_load_cell64 (by dsimp only [Arg.val]; fperm hm3Pop) ?_
                cases ndN with
                  | anonymous => exact absurd rfl hndNeA
                  | str ndPre ndBs =>
                    obtain ⟨partP, Rp, hmPart, hIncStr⟩ :=
                      an_loop2_pop_str hstk0 h16F htotK' hleHk hInvk hFr haccNm hndK hndRK hm3Pack
                    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
                    dsimp only [vals, Arg.val, lkCtorGetSpec]; refine ⟨partP, Rp, hmPart, ?_⟩
                    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd
                    dsimp only [vals, Arg.val]
                    refine hIncStr fun m4 _ ⟨hdr4, R4, hns4, ht4, hm4H⟩ hMk => ?_
                    rintro ⟨_Jnxt, ⟨⟩⟩ ⟨hJnxt, _⟩; dsimp only [Blocks.get] at hJnxt
                    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
                    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns4])]
                    refine ⟨hdr4, R4, hm4H, ?_⟩; rw [ht4]; sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec
                      apply UnivArenaDriverWpBase.sfCanonΓL1_has_name_mk_str_ext ro hnd
                      dsimp only [vals, Arg.val]; refine hMk fun nxt H5 m5 hres5 => ?_
                      refine hJnxt (nxt, ()) m5 ?_
                      rcases hres5 with ⟨rfl, hle05, hInv5, hm5⟩ |
                          ⟨hnxt0, hle05, hInv5, hnxtNm, hm5⟩
                      · clear hPureStep ih2 hJnxt; sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                          dsimp only [vals, Arg.val]; refine an_free_buf_step hstk0 h16F hnoneF hFr
                            (by rw [List.length_append, an_bytes64_len, List.length_map,
                              List.length_append, Int.toBytes_length]; omega) hm5 fun m6 hm6 => ?_
                          have hq := hQ 0#64 H5 m6 hle05 (by rw [ite_eq_left rfl]; exact hInv5)
                            (fun h => absurd rfl h) hm6
                          clear hQ; sym => fsteps
                      · clear hJnxt; sym => fsteps_nogrp; ftactic =>
                          exact ih2 (rem - 1#64, nxt, H5, .str accN ndBs, stkInit,
                            Int.toBytes 8 ndP.toInt ++ tlL) m5 (by dsimp only; omega)
                            ⟨hinitLen, by dsimp only; rw [hremSub]; omega,
                              (by dsimp only; rw [List.length_append, Int.toBytes_length]; omega),
                              hle05, hInv5, hnxtNm, hPureStep,
                              fun x hx => hstOkK x (List.mem_append_left _ hx)⟩
                            (by rw [sep_emp]; exact hm5)
                  | num ndPre ndK =>
                    obtain ⟨partP, Rp, hmPart, hIncNum⟩ :=
                      an_loop2_pop_num hstk0 h16F htotK' hleHk hInvk hFr haccNm hndK hndRK hm3Pack
                    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
                    dsimp only [vals, Arg.val, lkCtorGetSpec]; refine ⟨partP, Rp, hmPart, ?_⟩
                    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd
                    dsimp only [vals, Arg.val]
                    refine hIncNum fun m4 _ ⟨hdr4, R4, hns4, ht4, hm4H⟩ hMk => ?_
                    rintro ⟨_Jnxt, ⟨⟩⟩ ⟨hJnxt, _⟩; dsimp only [Blocks.get] at hJnxt
                    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
                    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns4])]
                    refine ⟨hdr4, R4, hm4H, ?_⟩; rw [ht4]; sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply sfCanonΓL1_has_v2_name_mk_num ro hnd
                      dsimp only [vals, Arg.val]; refine hMk fun nxt H5 m5 hres5 => ?_
                      refine hJnxt (nxt, ()) m5 ?_
                      rcases hres5 with ⟨rfl, hle05, hInv5, hm5⟩ |
                          ⟨hnxt0, hle05, hInv5, hnxtNm, hm5⟩
                      · clear hPureStep ih2 hJnxt; sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                          dsimp only [vals, Arg.val]; refine an_free_buf_step hstk0 h16F hnoneF hFr
                            (by rw [List.length_append, an_bytes64_len, List.length_map,
                              List.length_append, Int.toBytes_length]; omega) hm5 fun m6 hm6 => ?_
                          have hq := hQ 0#64 H5 m6 hle05 (by rw [ite_eq_left rfl]; exact hInv5)
                            (fun h => absurd rfl h) hm6
                          clear hQ; sym => fsteps
                      · clear hJnxt; sym => fsteps_nogrp; ftactic =>
                          exact ih2 (rem - 1#64, nxt, H5, .num accN ndK, stkInit,
                            Int.toBytes 8 ndP.toInt ++ tlL) m5 (by dsimp only; omega)
                            ⟨hinitLen, by dsimp only; rw [hremSub]; omega,
                              (by dsimp only; rw [List.length_append, Int.toBytes_length]; omega),
                              hle05, hInv5, hnxtNm, hPureStep,
                              fun x hx => hstOkK x (List.mem_append_left _ hx)⟩
                            (by rw [sep_emp]; exact hm5)
        -- Loop 1: push nodes from `orig` onto growable stack until `cur == LK_NAME_ANON` or `_@`
        refine wp_while_record (ts := [i64, i64, i64, i64])
          (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Nat × LkName ×
            List (BitVec 64 × LkName) × List UInt8)
          (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ())) (fun s => an_nameDepth s.2.2.2.2.2.1)
          (fun s =>
            s.2.1 ≠ 0#64 ∧ ext s.2.1 = none ∧ 16 ≤ s.1.toNat ∧ s.1.toNat ≤ 0x01000000 ∧
            8 * s.1.toNat ≤ s.2.2.2.2.1 ∧ 16 ≤ s.2.2.2.2.1 ∧ s.2.2.2.2.1 % 16 = 0 ∧
            s.2.1.toNat + s.2.2.2.2.1 < 2 ^ 64 ∧
            s.2.2.2.2.2.2.1.length = s.2.2.1.toNat ∧ s.2.2.1.toNat ≤ s.1.toNat ∧
            8 * s.2.2.2.2.2.2.1.length + s.2.2.2.2.2.2.2.length = s.2.2.2.2.1 ∧
            LiveNameIn H s.2.2.2.1 s.2.2.2.2.2.1 ∧ HeapReach H (rcSupp R) s.2.2.2.1 ∧
            (∀ x ∈ s.2.2.2.2.2.2.1, LiveNameIn H x.1 x.2 ∧ HeapReach H (rcSupp R) x.1 ∧
              x.2 ≠ .anonymous) ∧
            lkNamePushStackPure (s.2.2.2.2.2.2.1.reverse.map Prod.snd)
              (nbN.appendCore (lkNameMacroSuffix s.2.2.2.2.2.1)) =
              nbN.appendCore (lkNameMacroSuffix origN))
          (fun s =>
            LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext s.2.1 s.2.2.2.2.1) ⋆
              bytes s.2.1 (bytes64 (s.2.2.2.2.2.2.1.map Prod.fst) ++ s.2.2.2.2.2.2.2) ⋆ F) emp
          (fun _ hL1 => hL1 (16#64, raw0, 0#64, orig, rawCap0, origN, [], bs0) m1
            ⟨hraw0, hnone0, by dsimp only; decide, by dsimp only; decide,
              by dsimp only; change 8 * 16 ≤ rawCap0; omega, by omega, h16d, hfit0,
              rfl, by dsimp only; decide, by simpa using hbs0Len, horig, horigR,
              (fun _ h => by cases h), rfl⟩
            (by rw [sep_emp]; simpa [bytes64] using hm1b))
          fun _ ⟨cap, stk, top, cur, rawCap, curN, st, tail⟩ m2
            ⟨hstk0, hnoneS, hcapGe, hcapLe, hrcGe, h16S, h16dS, hfitS,
              hstLen, htopLe, htotS, hcurNm, hcurR, hstOk, hPure1⟩ hm2 ih1 => ?_
        rw [sep_emp] at hm2; dsimp only [Blocks.get] at *
        by_cases hcurA : curN = .anonymous
        · subst hcurA; rw [LiveNameIn, LkName.Realizes] at hcurNm; subst hcurNm
          have hExit := hAfter1 cap stk top 1#64 0#32 rawCap st tail m2 hstk0 hnoneS
            hcapGe hcapLe hrcGe
            h16S h16dS hfitS hstLen htopLe htotS hstOk
            (fun _ => by simpa [lkNameMacroSuffix, LkName.appendCore] using hPure1) hm2
          clear ih1 hAfter1 hJbrk; sym => fsteps
        · have hcurNe1 : cur ≠ 1#64 := by
            cases curN with
            | anonymous => exact absurd rfl hcurA
            | str _ _ | num _ _ =>
              rcases hcurNm with ⟨_, _, hc, _⟩; intro h; subst h; exact absurd hc.2.1 (by decide)
          have htopLt60 : top.toNat < 2 ^ 60 := by omega
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state (ts := [i64, i64, i32])
              (α := BitVec 64 × BitVec 64 × Nat × List UInt8)
              (fun s => (s.1, s.2.1, 0#32, ()))
              (fun ⟨cap1, stk1, rawCap1, tail1⟩ m3 =>
                stk1 ≠ 0#64 ∧ ext stk1 = none ∧ 16 ≤ cap1.toNat ∧ cap1.toNat ≤ 0x01000000 ∧
                8 * cap1.toNat ≤ rawCap1 ∧ 16 ≤ rawCap1 ∧ rawCap1 % 16 = 0 ∧
                stk1.toNat + rawCap1 < 2 ^ 64 ∧ top.toNat < cap1.toNat ∧
                8 * st.length + tail1.length = rawCap1 ∧
                (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext stk1 rawCap1) ⋆
                  bytes stk1 (bytes64 (st.map Prod.fst) ++ tail1) ⋆ F) m3) ?_ ?_
            · rintro _ ⟨cap1, stk1, rawCap1, tail1⟩ m3
                ⟨hstk1, hnone1, hcapGe1, hcapLe1, hrcGe1, h161, h16d1, hfit1, htopLt1, htot1, hm3⟩
              dsimp only [Blocks.get]; have htop1 : (top + 1#64).toNat = top.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              obtain ⟨_, hm3P, hRepP⟩ := an_u64buf_push_prep (stk := stk1) (top := top)
                (ws := st.map Prod.fst) (tail := tail1)
                (by rw [List.length_map]; exact hstLen) htopLt60
                (by have := htopLt1; have := hrcGe1; have := htot1; have := hstLen; omega)
                (by rw [List.length_map]; have := htot1; have := hfit1; omega) (by fperm hm3)
              c0_hsteps_nogrp
              refine wp_store_cell64 (by dsimp only [Arg.val]; fperm hm3P) fun m4 hm4 => ?_
              c0_hsteps_nogrp; dsimp only [Arg.val] at hm4
              have hm4b := hRepP cur m4 (by fperm hm4)
              have hm4Pack : (LkTwoZoneExtInv rt H LkPersistMap.empty
                  (AllocMap.insert ext stk1 rawCap1) ⋆
                  bytes stk1 (bytes64 ((st ++ [(cur, curN)]).map Prod.fst) ++
                    tail1.drop 8) ⋆ F) m4 := by
                simpa [List.map_append] using (by fperm hm4b :
                  (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext stk1 rawCap1) ⋆
                    bytes stk1 (bytes64 (st.map Prod.fst ++ [cur]) ++ tail1.drop 8) ⋆ F) m4)
              have hinv4 : LkLiveHeapInv rt H m4 :=
                lkTwoZoneExt_to_liveHeapInv (by fperm hm4Pack :
                  (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext stk1 rawCap1) ⋆
                    (bytes stk1 (bytes64 ((st ++ [(cur, curN)]).map Prod.fst) ++
                      tail1.drop 8) ⋆ F)) m4)
                  hInv.1.2.2.2.2.2.1
              have hstOk' : ∀ x ∈ st ++ [(cur, curN)], LiveNameIn H x.1 x.2 ∧
                  HeapReach H (rcSupp R) x.1 ∧ x.2 ≠ .anonymous := by
                intro x hx; rcases List.mem_append.mp hx with h1 | h2
                · exact hstOk x h1
                · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hcurNm, hcurR, hcurA⟩
              rintro ⟨_Jcont, ⟨⟩⟩ ⟨hJcont, _⟩; dsimp only [Blocks.get] at hJcont
              cases curN with
              | anonymous => exact absurd rfl hcurA
              | str preN sBs =>
                 rcases hcurNm with ⟨preP, sP, hcCur, hpreNm, hsP⟩
                 obtain ⟨hdrC, _, htC, _, _, hmC⟩ := liveCtor_sep hinv4 hcCur
                 rw [array64_cons, array64_cons, array64_nil] at hmC
                 have ht1 : hdrC.tag.setWidth 32 = 1#32 := BitVec.eq_of_toNat_eq (by
                   rw [BitVec.toNat_setWidth, htC]; rfl)
                 have hpreR : HeapReach H (rcSupp R) preP :=
                   TwoZoneReach.step hcurR (Or.inl ⟨1, [preP, sP],
                     scalarToBytes i64 (LkName.str preN sBs).hash, hcCur, List.mem_cons_self⟩)
                 apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
                 dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hcCur.2.1])]
                 refine ⟨hdrC, _, by fperm hmC, ?_⟩; rw [ht1]; sym => fsteps_nogrp; ftactic =>
                   apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
                   dsimp only [vals, Arg.val, lkCtorGetSpec]
                   refine ⟨sP, _, (by rw [(show cur + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) =
                     cur + 8#64 + 8 by bv_omega)]; fperm hmC), ?_⟩
                   apply wp_call_of_spec; apply an_has_str_is_macro_at ro hnd
                   dsimp only [vals, Arg.val]
                   refine (an_readOps_of_liveHeap (R := R) hinv4).str_is_macro_at_ok hsP ?_
                   by_cases hat : (sBs == lkMacroAtBytes) = true
                   · rw [ite_eq_left hat]
                     have hPureAt : lkNamePushStackPure
                         ((st ++ [(cur, LkName.str preN sBs)]).reverse.map Prod.snd) nbN =
                         nbN.appendCore (lkNameMacroSuffix origN) := by
                       rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
                         List.map_cons]
                       dsimp only [lkNamePushStackPure]
                       rw [an_reattach_macroSuffix_step] at hPure1
                       simp only [hat, ↓reduceIte] at hPure1
                       exact hPure1
                     have hBr := hAfter1 cap1 stk1 (top + 1#64) cur 0#32 rawCap1
                       (st ++ [(cur, .str preN sBs)]) (tail1.drop 8) m4 hstk1 hnone1 hcapGe1
                       hcapLe1 hrcGe1 h161 h16d1 hfit1 (by simp [hstLen, htop1])
                       (by rw [htop1]; omega) (by simp [List.length_drop]; omega)
                       hstOk' (fun _ => hPureAt) hm4Pack
                     clear ih1 hAfter1 hJbrk hJcont; sym => fsteps
                   · rw [ite_eq_right hat]
                     have hatF : (sBs == lkMacroAtBytes) = false := Bool.eq_false_iff.mpr hat
                     have hPureNext : lkNamePushStackPure
                         ((st ++ [(cur, LkName.str preN sBs)]).reverse.map Prod.snd)
                         (nbN.appendCore (lkNameMacroSuffix preN)) =
                         nbN.appendCore (lkNameMacroSuffix origN) := by
                       rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
                         List.map_cons]
                       dsimp only [lkNamePushStackPure]; rw [an_reattach_macroSuffix_step] at hPure1
                       simp only [hatF, Bool.false_eq_true, ↓reduceIte] at hPure1; exact hPure1
                     have hGo : _Jcont () m4 := hJcont () m4 (by
                       apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
                       dsimp only [vals, Arg.val, lkCtorGetSpec]
                       refine ⟨preP, _, (by simp; fperm hmC), ?_⟩
                       exact ih1 (cap1, stk1, top + 1#64, preP, rawCap1, preN,
                         st ++ [(cur, .str preN sBs)], tail1.drop 8) m4 (by simp [an_nameDepth])
                         ⟨hstk1, hnone1, hcapGe1, hcapLe1, hrcGe1, h161, h16d1, hfit1,
                           by dsimp only; simp [hstLen, htop1], by dsimp only; rw [htop1]; omega,
                           (by dsimp only; simp [List.length_drop]; omega),
                           hpreNm, hpreR, hstOk', hPureNext⟩
                         (by rw [sep_emp]; exact hm4Pack))
                     clear ih1 hAfter1 hJbrk hJcont; sym => fsteps
              | num preN kN =>
                 rcases hcurNm with ⟨preP, nP, hcCur, hpreNm, _⟩
                 obtain ⟨hdrC, _, htC, _, _, hmC⟩ := liveCtor_sep hinv4 hcCur
                 rw [array64_cons, array64_cons, array64_nil] at hmC
                 have ht2 : hdrC.tag.setWidth 32 = 2#32 := BitVec.eq_of_toNat_eq (by
                   rw [BitVec.toNat_setWidth, htC]; rfl)
                 have hpreR : HeapReach H (rcSupp R) preP :=
                   TwoZoneReach.step hcurR (Or.inl ⟨2, [preP, nP],
                     scalarToBytes i64 (LkName.num preN kN).hash, hcCur, List.mem_cons_self⟩)
                 have hPureNext : lkNamePushStackPure
                     ((st ++ [(cur, LkName.num preN kN)]).reverse.map Prod.snd)
                     (nbN.appendCore (lkNameMacroSuffix preN)) =
                     nbN.appendCore (lkNameMacroSuffix origN) := by
                   rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
                     List.map_cons]
                   dsimp only [lkNamePushStackPure]
                   rw [an_reattach_macroSuffix_step] at hPure1; exact hPure1
                 apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
                 dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hcCur.2.1])]
                 refine ⟨hdrC, _, by fperm hmC, ?_⟩; rw [ht2]
                 have hGo : _Jcont () m4 := hJcont () m4 (by
                   apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
                   dsimp only [vals, Arg.val, lkCtorGetSpec]
                   refine ⟨preP, _, (by simp; fperm hmC), ?_⟩
                   exact ih1 (cap1, stk1, top + 1#64, preP, rawCap1, preN,
                     st ++ [(cur, .num preN kN)], tail1.drop 8) m4 (by simp [an_nameDepth])
                     ⟨hstk1, hnone1, hcapGe1, hcapLe1, hrcGe1, h161, h16d1, hfit1,
                       by dsimp only; simp [hstLen, htop1], by dsimp only; rw [htop1]; omega,
                       (by dsimp only; simp [List.length_drop]; omega),
                       hpreNm, hpreR, hstOk', hPureNext⟩
                     (by rw [sep_emp]; exact hm4Pack))
                 clear ih1 hAfter1 hJbrk hJcont; sym => fsteps
            · intro _ hJpush
              by_cases hfull : cap = top
              · subst hfull
                by_cases hlim : 0x01000000 < (cap <<< 1).toNat ∨ (cap <<< 1).toNat ≤ cap.toNat
                · have hBr := hAfter1 cap stk cap cur 1#32 rawCap st tail m2 hstk0 hnoneS hcapGe
                    hcapLe hrcGe h16S h16dS hfitS hstLen htopLe htotS hstOk
                    (fun h => by cases h) hm2
                  clear ih1 hAfter1 hJbrk hJpush
                  rcases hlim with h1 | h2
                  · have hgt : (0x01000000#64 : BitVec 64).ult (cap <<< 1) = true := by
                      unfold BitVec.ult; exact decide_eq_true h1
                    sym => fsteps
                  · have hle : (cap <<< 1).ule cap = true := by
                      unfold BitVec.ule; exact decide_eq_true h2
                    sym => fsteps
                · sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply FullWpL1Env2.sfCanonΓL1_has_mheap_realloc ro hnd
                    dsimp only [vals, Arg.val]
                    exact an_grow_u64_stack hstk0 hnoneS hcapGe hcapLe hrcGe h16S
                      hstLen htotS hlim hm2
                      (fun m3 hm3 => by
                        have hBr := hAfter1 cap stk cap cur 1#32 rawCap st tail m3 hstk0
                          hnoneS hcapGe hcapLe hrcGe h16S h16dS hfitS hstLen htopLe htotS hstOk
                          (fun h => by cases h) hm3
                        clear ih1 hAfter1 hJbrk hJpush; sym => fsteps)
                      (fun np newCap tail' m3 hnp0 hnoneN hg1 hl1 hr1 h16N h16dN hfitN
                          hltN htotN hm3 => by
                        have hgo := hJpush (cap <<< 1, np, newCap, tail') m3
                          ⟨hnp0, hnoneN, hg1, hl1, hr1, h16N, h16dN, hfitN, hltN, htotN, hm3⟩
                        clear hJpush; sym => fsteps)
              · have htopLt : top.toNat < cap.toNat :=
                  Nat.lt_of_le_of_ne htopLe fun h => hfull (BitVec.eq_of_toNat_eq h.symm)
                have hgo := hJpush (cap, stk, rawCap, tail) m2
                  ⟨hstk0, hnoneS, hcapGe, hcapLe, hrcGe, h16S, h16dS, hfitS, htopLt, htotS, hm2⟩
                clear hJpush; sym => fsteps


private def v2NameFinishHygSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, orig, atNode, nb, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : BitVec 64 → Nat) (origN nbN : LkName)
      (F : Mem 64 → Prop),
      v2HeapInv H (if nb = 0#64 then R else rcAdd1 R nb) ∧ LkExtFramed ext F ∧
      LiveNameIn H orig origN ∧ HeapReach H (rcSupp R) orig ∧
      (nb ≠ 0#64 → LiveNameIn H nb nbN) ∧
      (atNode = 0#64 ↔ lkNameFindMacroAt origN = none) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LiveNameIn H' r (lkHygFinishPure origN nbN)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

private theorem an_has_name_finish_hyg (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_finish_hyg" v2NameFinishHygSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_dec] lkObj_fns :=
    an_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_dec") rfl
  have hN : List.Sublist [lk_name_reattach_macro_scopes, lk_name_finish_hyg] lkName_fns :=
    an_sub_filt (fun f => f.name == "lk_name_reattach_macro_scopes" ||
      f.name == "lk_name_finish_hyg") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_dec, lk_name_reattach_macro_scopes]) (f := lk_name_finish_hyg)
    (an_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil, List.cons_append] using
        an_name_sub_core (List.nil_sublist _) hO hN))
    (by t_kernel_rfl) lk_name_finish_hyg_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun ⟨rt, orig, atNode, nb, ⟨⟩⟩ m Q hs => ?_
  rcases hs with ⟨H, ext, R, origN, nbN, F, hInv, hFr, horig, horigR, hnb, hatIff, hm, hQ⟩
  dsimp [lk_name_finish_hyg]; unfold Func.wp lk_name_finish_hyg_body
  by_cases hnb0 : nb = 0#64
  · subst hnb0; rw [ite_eq_left rfl] at hInv
    have hq := hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hInv)
      (fun h => absurd rfl h) hm
    clear hQ; sym => fsteps
  · rw [ite_eq_right hnb0] at hInv
    by_cases hat0 : atNode = 0#64
    · subst hat0
      have hNone := hatIff.mp rfl
      have hPure : lkHygFinishPure origN nbN = nbN := by unfold lkHygFinishPure; rw [hNone]
      have hq := hQ nb H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_right hnb0]; exact hInv)
        (fun _ => hPure.symm ▸ hnb hnb0) hm
      clear hQ; sym => fsteps
    · have hSome : lkNameFindMacroAt origN ≠ none := fun h => hat0 (hatIff.mpr h)
      have hinvL : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
        dsimp only [vals, Arg.val]
        refine (an_readOps_of_liveHeap (R := rcAdd1 R nb) hinvL).name_tag_ok
          ⟨horig, Or.inr (an_reach_mono_rcAdd1 horigR)⟩ ?_
        cases origN with
        | anonymous =>
          dsimp only [lkNameTag]
          have hq := hQ nb H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_right hnb0]; exact hInv)
            (fun _ => hnb hnb0) hm
          clear hQ; sym => fsteps
        | str pre bs =>
          have hPure : lkHygFinishPure (.str pre bs) nbN = nbN := by
            unfold lkHygFinishPure; cases lkNameFindMacroAt (.str pre bs) <;> rfl
          dsimp only [lkNameTag]
          have hq := hQ nb H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_right hnb0]; exact hInv)
            (fun _ => hPure.symm ▸ hnb hnb0) hm
          clear hQ; sym => fsteps
        | num pre k =>
          dsimp only [lkNameTag]
          have hPure : lkHygFinishPure (.num pre k) nbN =
              nbN.appendCore (lkNameMacroSuffix (.num pre k)) := by
            unfold lkHygFinishPure
            cases hf : lkNameFindMacroAt (.num pre k) with
            | none => exact absurd hf hSome
            | some _ => rfl
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply an_has_name_reattach_macro_scopes ro hnd
            dsimp only [vals, Arg.val]
            refine ⟨H, ext, rcAdd1 R nb, nbN, .num pre k, F, hInv, hFr, hnb hnb0,
              TwoZoneReach.root (by unfold rcSupp rcAdd1; simp),
              horig, an_reach_mono_rcAdd1 horigR, hm,
              fun res H1 m1 hle1 hInv1 hresNm hm1 => ?_⟩
            by_cases hres0 : res = 0#64
            · subst hres0; rw [ite_eq_left rfl] at hInv1
              apply wp_call_of_spec; apply an_has_dec_extCore ro hnd; dsimp only [vals, Arg.val]
              refine v2HeapInv_dec hFr hInv1 hm1 fun _ H2 m2 hle2 _ hInv2 hm2 => ?_
              have hle02 := lkHeapLeOn_reach_trans
                (hle1.anti fun _ hr => an_reach_mono_rcAdd1 hr) hle2
              have hq := hQ 0#64 H2 m2 hle02 (by rw [ite_eq_left rfl]; exact hInv2)
                (fun h => absurd rfl h) hm2
              clear hQ; sym => fsteps
            · rw [ite_eq_right hres0] at hInv1
              have hSwap : rcAdd1 (rcAdd1 R nb) res = rcAdd1 (rcAdd1 R res) nb := by
                funext q; unfold rcAdd1; split <;> split <;> omega
              apply wp_call_of_spec; apply an_has_dec_extCore ro hnd; dsimp only [vals, Arg.val]
              refine v2HeapInv_dec hFr (hSwap ▸ hInv1) hm1 fun _ H2 m2 hle2 _ hInv2 hm2 => ?_
              have hle02 := lkHeapLeOn_reach_trans
                (hle1.anti fun _ hr => an_reach_mono_rcAdd1 hr)
                (hle2.anti fun _ hr => an_reach_mono_rcAdd1 hr)
              have hres2 : LiveNameIn H2 res (lkHygFinishPure (.num pre k) nbN) :=
                hPure ▸ liveNameIn_mono_on hle2 (fun _ _ hx he => TwoZoneReach.step hx he)
                  (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)) (hresNm hres0)
              have hq := hQ res H2 m2 hle02 (by rw [ite_eq_right hres0]; exact hInv2)
                (fun _ => hres2) hm2
              clear hQ; sym => fsteps

/-! ## 3. Pure Decimal-Digit Helpers for `lk_name_append_index_after` -/

private theorem an_natDecBytes_pos (n : Nat) : 0 < (lkNatDecBytes n).length := by
  unfold lkNatDecBytes; split <;> simp

private theorem an_natDecBytes_div10 {n : Nat} (h : 0 < n / 10) :
    (lkNatDecBytes n).length = (lkNatDecBytes (n / 10)).length + 1 := by
  have hge : ¬ n < 10 := by omega
  conv => lhs; unfold lkNatDecBytes
  rw [ite_eq_right hge]; simp

private theorem an_natDecBytes_le20 {n : Nat} (h : n < 2 ^ 64) :
    (lkNatDecBytes n).length ≤ 20 := by
  have aux : ∀ k m, m < 10 ^ (k + 1) → (lkNatDecBytes m).length ≤ k + 1 := by
    intro k; induction k with
    | zero =>
      intro m hm
      unfold lkNatDecBytes; rw [ite_eq_left (by omega : m < 10)]; simp
    | succ k ih =>
      intro m hm
      by_cases h10 : m < 10
      · unfold lkNatDecBytes; rw [ite_eq_left h10]; simp
      · rw [an_natDecBytes_div10 (by omega)]
        have := ih (m / 10) (by rw [Nat.pow_succ] at hm; omega)
        omega
  exact aux 19 n (by omega)

private def an_natDecSuffix : Nat → Nat → List UInt8
  | _, 0 => []
  | v, k + 1 => an_natDecSuffix (v / 10) k ++ [UInt8.ofNat (48 + v % 10)]

private theorem an_natDecSuffix_eq_bytes : ∀ n,
    an_natDecSuffix n (lkNatDecBytes n).length = lkNatDecBytes n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h10 : n < 10
    · unfold lkNatDecBytes; rw [ite_eq_left h10]
      simp [an_natDecSuffix, Nat.mod_eq_of_lt h10]
    · rw [an_natDecBytes_div10 (by omega)]; dsimp only [an_natDecSuffix]
      rw [ih (n / 10) (by omega)]
      conv => rhs; unfold lkNatDecBytes
      rw [ite_eq_right h10]

private theorem an_region_split_byte {a : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpos : 0 < n) (hfit : n < 2 ^ 64) (hm : (region a n ⋆ F) m) :
    ∃ b : BitVec 8, (cell (t := i8) a b ⋆ region (a + 1#64) (n - 1) ⋆ F) m := by
  rw [region_split_at (a := 1) (b := n) hpos (Nat.le_of_lt hfit)] at hm
  obtain ⟨bs, hbsLen, hm1⟩ := an_region_to_bytes (by fperm hm :
    (region a 1 ⋆ (region (a + BitVec.ofNat 64 1) (n - 1) ⋆ F)) m)
  cases bs with
  | nil => simp at hbsLen
  | cons b tl =>
    cases tl with
    | cons _ _ => simp at hbsLen
    | nil => exact ⟨b.toBitVec, by rw [an_byte_eq_cell8] at hm1; fperm hm1⟩

private theorem an_region_split_last {a : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpos : 0 < n) (hfit : n < 2 ^ 64) (hm : (region a n ⋆ F) m) :
    ∃ b : BitVec 8,
      (cell (t := i8) (a + BitVec.ofNat 64 (n - 1)) b ⋆ region a (n - 1) ⋆ F) m := by
  rw [region_split_at (a := n - 1) (b := n) (by omega) (Nat.le_of_lt hfit)] at hm
  rw [show n - (n - 1) = 1 by omega] at hm
  obtain ⟨bs, hbsLen, hm1⟩ := an_region_to_bytes (by fperm hm :
    (region (a + BitVec.ofNat 64 (n - 1)) 1 ⋆ (region a (n - 1) ⋆ F)) m)
  cases bs with
  | nil => simp at hbsLen
  | cons b tl =>
    cases tl with
    | cons _ _ => simp at hbsLen
    | nil => exact ⟨b.toBitVec, by rw [an_byte_eq_cell8] at hm1; fperm hm1⟩

public section

/-! ## 4. Public `sfCanonΓL1` Discharges (`lk_name_append_after`, `lk_name_append_index_after`,
`lk_name_replace_prefix`) -/

/-- Direct `sfCanonΓL1` exact-RC discharge of `lk_name_append_after` (`v2NameAppendAfterSpec`). -/
theorem sfCanonΓL1_has_v2_name_append_after (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_append_after" v2NameAppendAfterSpec := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns :=
    an_sub_filt (fun f => f.name == "lk_ctor_get") (by t_kernel_rfl)
  have hN : List.Sublist [lk_name_has_macro_scopes, lk_name_find_macro_at, lk_name_finish_hyg,
      lk_name_append_after_core, lk_name_append_after] lkName_fns :=
    an_sub_filt (fun f => f.name == "lk_name_has_macro_scopes" ||
      f.name == "lk_name_find_macro_at" || f.name == "lk_name_finish_hyg" ||
      f.name == "lk_name_append_after_core" || f.name == "lk_name_append_after") (by t_kernel_rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_ctor_get, lk_name_has_macro_scopes, lk_name_find_macro_at, lk_name_finish_hyg,
      lk_name_append_after_core]) (f := lk_name_append_after)
    (an_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil, List.cons_append] using
        an_name_sub_core (List.nil_sublist _) hO hN))
    (by t_kernel_rfl) lk_name_append_after_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun ⟨rt, n, suf, ⟨⟩⟩ m Q hs => ?_
  rcases hs with ⟨H, ext, R, nm, bs, F, hInv, hFr, hnm, hnmR, hsuf, hsufR, hm, hQ⟩
  dsimp [lk_name_append_after]; unfold Func.wp lk_name_append_after_body
  have hinvL : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  apply wp_call_of_spec; apply an_has_name_has_macro_scopes ro hnd
  dsimp only [vals, Arg.val, lkNameHasMacroScopesSpec]
  refine ⟨an_readOps_of_liveHeap (R := R) hinvL, nm, ⟨hnm, Or.inr hnmR⟩, ?_⟩
  by_cases hh : nm.hasMacroScopes = true
  · rw [ite_eq_left hh]; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply an_has_name_find_macro_at ro hnd
      dsimp only [vals, Arg.val, lkNameFindMacroAtSpec]
      refine ⟨an_readOps_of_liveHeap (R := R) hinvL, nm, ⟨hnm, Or.inr hnmR⟩, fun atNode hat => ?_⟩
      refine wp_join_state1 (α := BitVec 64 × LkName) (t := i64) Prod.fst
        (fun s m1 => m = m1 ∧ LiveNameIn H s.1 s.2 ∧
          (s.2 = .anonymous ∨ HeapReach H (rcSupp R) s.1) ∧
          (atNode = 0#64 ↔ lkNameFindMacroAt nm = none) ∧
          (match lkNameFindMacroAt nm with
           | none => s.2 = .anonymous
           | some (.str base _) => s.2 = base
           | some _ => False)) ?_ ?_
      · rintro _J ⟨baseP, baseN⟩ _ ⟨rfl, hbaseNm, hbaseR, hatIff, hbaseEq⟩
        dsimp only [Blocks.get]; apply wp_call_of_spec; apply an_has_name_append_after_core ro hnd
        dsimp only [vals, Arg.val]
        refine ⟨H, ext, R, baseN, bs, F, hInv, hFr, hbaseNm, hbaseR, hsuf, hsufR, hm,
          fun nbP H1 m1 hle1 hInv1 hnbNm hm1 => ?_⟩
        have hnm1 : LiveNameIn H1 n nm :=
          liveNameIn_mono_on hle1 (fun _ _ hx he => TwoZoneReach.step hx he) hnmR hnm
        have hnmR1 : HeapReach H1 (rcSupp R) n := an_heapReach_mono_on hle1 hnmR
        apply wp_call_of_spec; apply an_has_name_finish_hyg ro hnd; dsimp only [vals, Arg.val]
        refine ⟨H1, ext, R, nm, baseN.appendAfterCore bs, F, hInv1, hFr, hnm1, hnmR1, hnbNm,
          hatIff, hm1, fun r H2 m2 hle2 hInv2 hrNm hm2 => ?_⟩
        have happEq : nm.appendAfter bs = lkHygFinishPure nm (baseN.appendAfterCore bs) := by
          unfold LkName.appendAfter; rw [lkName_modifyBase_char]
          simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          unfold lkHygFinishPure
          cases hf : lkNameFindMacroAt nm with
          | none => rw [hf] at hbaseEq; subst hbaseEq; rfl
          | some mAt =>
            obtain ⟨base, rfl⟩ := lkNameFindMacroAt_some_str hf
            rw [hf] at hbaseEq; subst hbaseEq; cases nm <;> rfl
        exact hQ r H2 m2 (lkHeapLeOn_reach_trans hle1 hle2) hInv2
          (fun hr0 => by rw [happEq]; exact hrNm hr0) hm2
      · intro _ hJ
        cases hf : lkNameFindMacroAt nm with
        | none =>
          rw [hf] at hat; subst hat
          have hJ' := hJ (1#64, .anonymous) m
            ⟨rfl, rfl, Or.inl rfl, by simp [hf], by simp [hf]⟩
          sym => fsteps; tactic => exact hJ'
        | some mAt =>
          rw [hf] at hat; obtain ⟨hat0, hatNm, hatR⟩ := hat
          obtain ⟨base, rfl⟩ := lkNameFindMacroAt_some_str hf
          rcases hatNm with ⟨baseP, sp, hcAt, hbaseNm, _⟩
          obtain ⟨_, _, _, _, _, hmAt⟩ := liveCtor_sep hinvL hcAt
          rw [array64_cons, array64_cons, array64_nil] at hmAt
          have hbaseR : HeapReach H (rcSupp R) baseP :=
            TwoZoneReach.step (hatR.resolve_left (by intro h; cases h))
              (Or.inl ⟨1, [baseP, sp], scalarToBytes i64 (LkName.str base lkMacroAtBytes).hash,
                hcAt, List.mem_cons_self⟩)
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
            dsimp only [vals, Arg.val, lkCtorGetSpec]; refine ⟨baseP, _, (by simp; fperm hmAt), ?_⟩
            exact hJ (baseP, base) m
              ⟨rfl, hbaseNm, Or.inr hbaseR,
                ⟨fun h => absurd h hat0, fun h => by rw [hf] at h; cases h⟩,
                by simp [hf]⟩
  · have hhf : nm.hasMacroScopes = false := Bool.eq_false_iff.mpr hh; rw [ite_eq_right hh]
    have happEq : nm.appendAfter bs = nm.appendAfterCore bs := by
      unfold LkName.appendAfter LkName.modifyBase; simp [hhf]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply an_has_name_append_after_core ro hnd; dsimp only [vals, Arg.val]
      exact ⟨H, ext, R, nm, bs, F, hInv, hFr, hnm, Or.inr hnmR, hsuf, hsufR, hm,
        fun r H1 m1 hle1 hInv1 hrNm hm1 =>
          hQ r H1 m1 hle1 hInv1 (fun hr0 => by rw [happEq]; exact hrNm hr0) hm1⟩

/-- Direct `sfCanonΓL1` exact-RC discharge of `lk_name_append_index_after`
(`v2NameAppendIdxAfterSpec`). -/
theorem sfCanonΓL1_has_v2_name_append_index_after (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_string] lkObj_fns :=
    an_sub_filt (fun f => f.name == "lk_dec" || f.name == "lk_alloc_string") (by t_kernel_rfl)
  have hN : List.Sublist [lk_name_append_after, lk_name_append_index_after] lkName_fns :=
    an_sub_filt (fun f => f.name == "lk_name_append_after" ||
      f.name == "lk_name_append_index_after") (by t_kernel_rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_string, lk_name_append_after])
    (f := lk_name_append_index_after)
    (an_core_sub_rtCoreEnv (by
      simpa only [List.nil_append, List.append_nil, List.cons_append] using
        an_name_sub_core (List.nil_sublist _) hO hN))
    (by t_kernel_rfl) lk_name_append_index_after_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun ⟨rt, n, idx, ⟨⟩⟩ m Q hs => ?_
  rcases hs with ⟨H, ext, R, nm, F, hInv, hFr, hnm, hnmR, hm, hQ⟩
  dsimp [lk_name_append_index_after]; unfold Func.wp lk_name_append_index_after_body
  let dNat := (lkNatDecBytes idx.toNat).length
  have hdPos := an_natDecBytes_pos idx.toNat
  have hdLe := an_natDecBytes_le20 idx.isLt
  have hdiv0 : (idx / 10#64).toNat = idx.toNat / 10 := by rw [BitVec.toNat_udiv]; rfl
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2, ())) (fun s => s.2.toNat)
      (fun s => (s.2.toNat = 0 → s.1.toNat = dNat) ∧
        (0 < s.2.toNat → s.1.toNat + (lkNatDecBytes s.2.toNat).length = dNat)) (fun _ => Eq m) emp
      (fun _ hL1 => hL1 (1#64, idx / 10#64) m
        ⟨fun h0 => by
           rw [hdiv0] at h0; dsimp [dNat]; unfold lkNatDecBytes
           rw [ite_eq_left (by omega : idx.toNat < 10)]; rfl,
         fun hp => by
           rw [hdiv0] at hp ⊢; have := an_natDecBytes_div10 hp
           dsimp [dNat]; change 1 + _ = _; omega⟩
        (by rw [sep_emp]))
      fun _ ⟨d, t⟩ m1 ⟨ht0, htp⟩ hm1 ih1 => ?_
    rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at ht0 htp ⊢
    by_cases htpos : 0 < t.toNat
    · have hult : (0#64 : BitVec 64).ult t = true := by simp [BitVec.ult, htpos]
      have hdt := htp htpos
      have hd1 : (d + 1#64).toNat = d.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have htdiv : (t / 10#64).toNat = t.toNat / 10 := by rw [BitVec.toNat_udiv]; rfl
      have hih := ih1 (d + 1#64, t / 10#64) m (by dsimp only; rw [htdiv]; omega)
        ⟨fun h0 => by
           rw [htdiv] at h0; have hlen1 : (lkNatDecBytes t.toNat).length = 1 := by
             unfold lkNatDecBytes; rw [ite_eq_left (by omega)]; rfl
           rw [hd1]; omega,
         fun hp => by rw [htdiv] at hp ⊢; have := an_natDecBytes_div10 hp; rw [hd1]; omega⟩
        (by rw [sep_emp])
      clear ih1; sym => fsteps
    · have hult : (0#64 : BitVec 64).ult t = false := by
        unfold BitVec.ult; exact decide_eq_false htpos
      have hdEq : d = BitVec.ofNat 64 dNat := BitVec.eq_of_toNat_eq
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ht0 (by omega)])
      clear ih1; subst hdEq
      have hdTn : (BitVec.ofNat 64 dNat).toNat = dNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hszTn : (BitVec.ofNat 64 dNat + 2#64).toNat = dNat + 2 := by
        rw [BitVec.toNat_add, hdTn, show (2#64 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hlenTn : (BitVec.ofNat 64 dNat + 1#64).toNat = dNat + 1 := by
        rw [BitVec.toNat_add, hdTn, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_alloc_string_region ro hnd
        dsimp only [vals, Arg.val, Env.ProofsDeclCtors.lkAllocStringRegionSpec]
        have hszTn' : (BitVec.ofNat 64 dNat + 2).toNat = dNat + 2 := hszTn
        rw [ite_eq_right (by
          intro h; rcases h with h | h | h
          · have h0 := congrArg BitVec.toNat h; rw [hszTn'] at h0; simp at h0
          · omega
          · rw [hszTn'] at h; omega)]
        refine ⟨regs, live, rm, R0, hmU, fun suf m1 hres => ?_⟩
        rcases hres with ⟨rfl, _, hm1⟩ |
            ⟨regs1, cap1, hgeom, hsuf0, hsufAl, hsufNs, hcapGe, hcapEq, _, hsufNone, hm1⟩
        · have hm1TZ := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
          have hq := hQ 0#64 H m1 (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hInv)
            (fun h => absurd rfl h) hm1TZ
          clear hIns hKeep hQ; sym => fsteps
        · rw [hszTn', show dNat + 2 - 1 = dNat + 1 by omega] at hm1
          have hcapGe' : 32 + (dNat + 2) ≤ cap1 := by rw [hszTn'] at hcapGe; exact hcapGe
          have hcapLt : cap1 ≤ 2 ^ 64 := by
            have halloc : ∀ k : Fin 65, allocCap k.val ≤ 2048 := by decide
            rw [hcapEq, hszTn']; exact Nat.le_trans (halloc ⟨32 + (dNat + 2), by omega⟩) (by decide)
          let Fst : Mem 64 → Prop :=
            MultiHeapInv rt regs1 (AllocMap.insert live suf cap1) ⋆
            lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
            LeanObjHdr.bytesRep.atPtr suf lkMkStringHdr ⋆
            cell64 (suf + 8#64) (BitVec.ofNat 64 dNat + 2#64) ⋆
            cell64 (suf + 16#64) (BitVec.ofNat 64 dNat + 2#64) ⋆
            cell64 (suf + 24#64) (BitVec.ofNat 64 dNat + 1#64) ⋆
            cell (t := i8) (suf + 32#64 + (BitVec.ofNat 64 dNat + 2#64) - 1#64) 0#8 ⋆
            region (suf + 32#64 + (BitVec.ofNat 64 dNat + 2#64)) (cap1 - (32 + (dNat + 2))) ⋆ R0
          obtain ⟨b0, hm1b⟩ := an_region_split_byte (by omega) (by omega)
            (by dsimp only [Fst]; framecalc using hm1 : (region (suf + 32#64) (dNat + 1) ⋆ Fst) m1)
          rw [show dNat + 1 - 1 = dNat by omega,
            show suf + 32#64 + 1#64 = suf + 33#64 by bv_omega] at hm1b
          clear hm1; c0_hsteps_nogrp
          have hst1 : (cell (t := i8) (suf + 32#64) b0 ⋆ (region (suf + 33#64) dNat ⋆ Fst)) m1 := by
            fperm hm1b
          have hst2 :
              (cell (t := i8) (suf + 32 + 0) b0 ⋆ (region (suf + 33#64) dNat ⋆ Fst)) m1 := by
            rw [show (suf + 32 + 0 : BitVec 64) = suf + 32#64 by bv_omega]; exact hst1
          apply FC.Head.head_wp_store rfl rfl (store_cell (t := i8) 95#8 (by decide) hst2)
          intro m2 hm2
          let Fdig : Mem 64 → Prop := cell (t := i8) (suf + 32#64) 95#8 ⋆ Fst
          have hm2d : (region (suf + 33#64) dNat ⋆ Fdig) m2 := by
            dsimp only [Fdig] at hm2 ⊢
            rw [show (suf + 32 + 0 : BitVec 64) = suf + 32#64 by bv_omega] at hm2; fperm hm2
          refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List UInt8)
            (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat)
            (fun s => s.2.1.toNat ≤ dNat ∧ s.2.2.length = dNat - s.2.1.toNat ∧
              an_natDecSuffix s.1.toNat s.2.1.toNat ++ s.2.2 = lkNatDecBytes idx.toNat)
            (fun s => region (suf + 33#64) s.2.1.toNat ⋆ bytes (suf + 33#64 + s.2.1) s.2.2) Fdig
            (fun _ hL2 => hL2 (idx, BitVec.ofNat 64 dNat, []) m2
              ⟨by rw [hdTn]; exact Nat.le_refl _, by rw [hdTn]; simp,
                by rw [hdTn]; simp [dNat, an_natDecSuffix_eq_bytes]⟩
              (by rw [hdTn, bytes_nil, sep_emp]; exact hm2d))
            fun _ ⟨v, pos, written⟩ m3 ⟨hposLe, hwLen, hsufEq⟩ hm3 ih2 => ?_
          dsimp only [Blocks.get] at hposLe hwLen hsufEq hm3 ⊢
          by_cases hposP : 0 < pos.toNat
          · have hultP : (0#64 : BitVec 64).ult pos = true := by simp [BitVec.ult, hposP]
            have hposSub : (pos - 1#64).toNat = pos.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega)),
                show (1#64 : BitVec 64).toNat = 1 from rfl]
            have hvdiv : (v / 10#64).toNat = v.toNat / 10 := by rw [BitVec.toNat_udiv]; rfl
            obtain ⟨bOld, hm3'⟩ := an_region_split_last hposP (by omega)
              (by fperm hm3 : (region (suf + 33#64) pos.toNat ⋆
                (bytes (suf + 33#64 + pos) written ⋆ Fdig)) m3)
            have haddr : suf + 32#64 + pos = suf + 33#64 + BitVec.ofNat 64 (pos.toNat - 1) := by
              rw [show BitVec.ofNat 64 (pos.toNat - 1) = pos - 1#64 from BitVec.eq_of_toNat_eq
                (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hposSub])]; bv_omega
            have hcellM : (cell (t := i8) (suf + 32#64 + pos) bOld ⋆
                (region (suf + 33#64) (pos.toNat - 1) ⋆
                 bytes (suf + 33#64 + pos) written ⋆ Fdig)) m3 := by rw [haddr]; fperm hm3'
            let dig : UInt8 := UInt8.ofNat (48 + v.toNat % 10)
            have hdigBv : ((48#64 + v % 10#64).setWidth 8) = dig.toBitVec := by
              apply BitVec.eq_of_toNat_eq
              have hrem : (v % 10#64).toNat = v.toNat % 10 := by rw [BitVec.toNat_umod]; rfl
              have hlt10 : v.toNat % 10 < 10 := Nat.mod_lt _ (by decide)
              have hdigNat : dig.toBitVec.toNat = 48 + v.toNat % 10 := by
                change (48 + v.toNat % 10) % 256 = 48 + v.toNat % 10; omega
              rw [BitVec.toNat_setWidth, BitVec.toNat_add, hrem,
                show (48#64 : BitVec 64).toNat = 48 from rfl, hdigNat,
                Nat.mod_eq_of_lt (by omega : 48 + v.toNat % 10 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 48 + v.toNat % 10 < 256)]
            apply FC.Head.head_wp_cmp_ugt rfl rfl
            refine ⟨fun _ => ?_, fun hf => absurd (hultP.symm.trans hf) (by decide)⟩
            apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_urem rfl rfl (by decide)
            apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_trunc rfl (by decide)
            apply FC.Head.head_wp_store rfl rfl
              (store_cell (t := i8) ((48#64 + v % 10#64).setWidth 8) (by decide) hcellM)
            intro m4 hm4
            apply FC.Head.head_wp_udiv rfl rfl (by decide); apply FC.Head.head_wp_sub rfl rfl
            refine ih2 (v / 10#64, pos - 1#64, dig :: written) m4
              (by dsimp only; rw [hposSub]; omega)
              ⟨by rw [hposSub]; omega, (by simp [hwLen, hposSub]; omega), ?_⟩ ?_
            · dsimp only; have hpEq : pos.toNat = (pos.toNat - 1) + 1 := by omega
              rw [hvdiv, hposSub]
              have hstep : an_natDecSuffix v.toNat pos.toNat =
                  an_natDecSuffix (v.toNat / 10) (pos.toNat - 1) ++ [dig] := by
                conv => lhs; rw [hpEq]
                rfl
              rw [hstep, List.append_assoc, List.singleton_append] at hsufEq; exact hsufEq
            · rw [hdigBv] at hm4
              have hcellB : cell (t := i8) (suf + 32#64 + pos) dig.toBitVec =
                  bytes (suf + 33#64 + (pos - 1#64)) [dig] := by
                rw [show suf + 32#64 + pos = suf + 33#64 + (pos - 1#64) by bv_omega]
                exact (an_byte_eq_cell8 _ dig).symm
              rw [hcellB] at hm4
              have hcat : bytes (suf + 33#64 + (pos - 1#64)) (dig :: written) =
                  (bytes (suf + 33#64 + (pos - 1#64)) [dig] ⋆
                    bytes (suf + 33#64 + pos) written) := by
                have h1 := an_bytes_append (suf + 33#64 + (pos - 1#64)) [dig] written
                  (by simp only [List.length_singleton, hwLen]; dsimp only [dNat]
                      have := hdLe; omega)
                rw [List.singleton_append] at h1
                rw [show suf + 33#64 + (pos - 1#64) + BitVec.ofNat 64 [dig].length =
                  suf + 33#64 + pos by change suf + 33#64 + (pos - 1#64) + 1#64 = _; bv_omega] at h1
                exact h1
              rw [hposSub, hcat]; fperm hm4
          · have hpos0 : pos = 0#64 := BitVec.eq_of_toNat_eq (by change pos.toNat = 0; omega)
            subst hpos0; have hultP : (0#64 : BitVec 64).ult 0#64 = false := rfl
            have hwrEq : written = lkNatDecBytes idx.toNat := by
              simpa [an_natDecSuffix] using hsufEq
            subst hwrEq; clear ih2
            let fullBs : List UInt8 := (95 : UInt8) :: lkNatDecBytes idx.toNat
            let eoS : LkHeapObj :=
              { hdr := lkMkStringHdr, cap := cap1,
                pay := .string (dNat + 2) (dNat + 2) (dNat + 1) (fullBs ++ [0]) }
            have hwfS : eoS.pay.Wf eoS.hdr eoS.cap := by
              dsimp only [eoS, LkObjPayload.Wf, lkMkStringHdr, lkTagString]
              exact ⟨rfl, by omega, by omega, by simp [fullBs, dNat], by omega, hcapLt⟩
            have hcsS : LkObjCsSzWf eoS := fun _ _ hp => by cases hp
            have hstrBytes : bytes (suf + 32#64) (fullBs ++ [0]) =
                (cell (t := i8) (suf + 32#64) 95#8 ⋆
                 bytes (suf + 33#64) (lkNatDecBytes idx.toNat) ⋆
                 cell (t := i8) (suf + 32#64 + (BitVec.ofNat 64 dNat + 2#64) - 1#64) 0#8) := by
              have hsplit : fullBs ++ [0] =
                  [(95 : UInt8)] ++ (lkNatDecBytes idx.toNat ++ [0]) := rfl
              rw [hsplit, an_bytes_append _ _ _ (by simp; omega),
                an_bytes_append _ _ _ (by simp; omega), an_byte_eq_cell8, an_byte_eq_cell8,
                show suf + 32#64 + BitVec.ofNat 64 [(95 : UInt8)].length = suf + 33#64 by
                  change suf + 32#64 + 1#64 = _; bv_omega,
                show suf + 33#64 + BitVec.ofNat 64 (lkNatDecBytes idx.toNat).length =
                  suf + 32#64 + (BitVec.ofNat 64 dNat + 2#64) - 1#64 by
                  change suf + 33#64 + BitVec.ofNat 64 dNat = _; bv_omega]
              ac_rfl
            have hm3Pay : (MultiHeapInv rt regs1 (AllocMap.insert live suf cap1) ⋆
                lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
                LeanObjHdr.bytesRep.atPtr suf eoS.hdr ⋆ eoS.pay.atPtr suf cap1 ⋆ R0) m3 := by
              dsimp only [eoS, LkObjPayload.atPtr, Fdig, Fst] at hm3 ⊢
              rw [show (0#64 : BitVec 64).toNat = 0 from rfl, region_zero, BitVec.add_zero] at hm3
              rw [show BitVec.ofNat 64 (dNat + 2) = BitVec.ofNat 64 dNat + 2#64 by
                    apply BitVec.eq_of_toNat_eq; rw [hszTn, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega)],
                  show BitVec.ofNat 64 (dNat + 1) = BitVec.ofNat 64 dNat + 1#64 by
                    apply BitVec.eq_of_toNat_eq; rw [hlenTn, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega)]]
              rw [show suf + 32#64 + (BitVec.ofNat 64 dNat + 2#64) =
                    suf + BitVec.ofNat 64 (32 + (dNat + 2)) by
                    rw [show BitVec.ofNat 64 (32 + (dNat + 2)) =
                      32#64 + (BitVec.ofNat 64 dNat + 2#64) by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_add, hszTn, BitVec.toNat_ofNat,
                        show (32#64 : BitVec 64).toNat = 32 from rfl,
                        Nat.mod_eq_of_lt (by omega)]]
                    bv_omega] at hm3
              rw [hstrBytes]; framecalc using hm3
            obtain ⟨hsufHnone, hm3TZ⟩ := hIns suf cap1 regs1 m3 eoS.hdr eoS.pay hgeom hsuf0 hsufAl
              hsufNs (by dsimp only [eoS, lkMkStringHdr]; decide) hsufNone hwfS rfl hm3Pay
            have ⟨hle1, hInv1⟩ := v2HeapInv_insert_fresh_steal (R := R) (cs := [])
              (by simpa [rcAddList] using hInv) hsuf0 hsufNs hsufHnone rfl rfl
              (fun _ _ _ _ _ h => by cases h) hcsS (fun _ h => by cases h)
              (fun e he => False.elim (an_not_expr_of_string e he))
            have hsufStr : LiveStrIn (LkHeapMap.insert H suf eoS) suf fullBs :=
              ⟨hsuf0, hsufNs, (by simp [fullBs]; omega),
                Or.inl ⟨eoS, dNat + 2, dNat + 2, dNat + 1, lkHeapMap_insert_self H suf eoS,
                  by dsimp only [eoS, lkMkStringHdr]; decide, rfl, by simp [fullBs, dNat]⟩⟩
            have hle1On : LkHeapLeOn (HeapReach H (rcSupp (rcAdd1 R suf))) H
                (LkHeapMap.insert H suf eoS) :=
              LkHeapLeOn.anti (fun _ _ => trivial) hle1
            have hle1OnR : LkHeapLeOn (HeapReach H (rcSupp R)) H (LkHeapMap.insert H suf eoS) :=
              LkHeapLeOn.anti (fun _ _ => trivial) hle1
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply sfCanonΓL1_has_v2_name_append_after ro hnd
              dsimp only [vals, Arg.val]
              refine ⟨LkHeapMap.insert H suf eoS, ext, rcAdd1 R suf, nm, fullBs, F,
                hInv1, hFr, liveNameIn_mono hle1 hnm,
                an_heapReach_mono_on hle1On (an_reach_mono_rcAdd1 hnmR),
                hsufStr, TwoZoneReach.root (by unfold rcSupp rcAdd1; simp), hm3TZ,
                fun res H2 m4 hle2 hInv2 hresNm hm4 => ?_⟩
              by_cases hres0 : res = 0#64
              · subst hres0; rw [ite_eq_left rfl] at hInv2
                apply wp_call_of_spec; apply an_has_dec_extCore ro hnd; dsimp only [vals, Arg.val]
                refine v2HeapInv_dec hFr hInv2 hm4 fun _ H3 m5 hle3 _ hInv3 hm5 => ?_
                have hle03 := lkHeapLeOn_reach_trans hle1OnR
                  (lkHeapLeOn_reach_trans (hle2.anti fun _ hr => an_reach_mono_rcAdd1 hr) hle3)
                have hq := hQ 0#64 H3 m5 hle03 (by rw [ite_eq_left rfl]; exact hInv3)
                  (fun h => absurd rfl h) hm5
                clear hQ; sym => fsteps
              · rw [ite_eq_right hres0] at hInv2
                have hSwap : rcAdd1 (rcAdd1 R suf) res = rcAdd1 (rcAdd1 R res) suf := by
                  funext q; unfold rcAdd1; split <;> split <;> omega
                apply wp_call_of_spec; apply an_has_dec_extCore ro hnd; dsimp only [vals, Arg.val]
                refine v2HeapInv_dec hFr (hSwap ▸ hInv2) hm4 fun _ H3 m5 hle3 _ hInv3 hm5 => ?_
                have hle03 := lkHeapLeOn_reach_trans hle1OnR
                  (lkHeapLeOn_reach_trans (hle2.anti fun _ hr => an_reach_mono_rcAdd1 hr)
                    (hle3.anti fun _ hr => an_reach_mono_rcAdd1 hr))
                have hres3 : LiveNameIn H3 res (nm.appendAfter fullBs) :=
                  liveNameIn_mono_on hle3 (fun _ _ hx he => TwoZoneReach.step hx he)
                    (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)) (hresNm hres0)
                have hq := hQ res H3 m5 hle03 (by rw [ite_eq_right hres0]; exact hInv3)
                  (fun _ => hres3) hm5
                clear hQ; sym => fsteps


end

#assert_std3 an_bytes64_len
#assert_std3 an_core_sub_rtCoreEnv
#assert_std3 an_free_buf_step
#assert_std3 an_grow_u64_stack
#assert_std3 an_heapReach_mono_on
#assert_std3 an_list_snoc
#assert_std3 an_liveName_liveObj
#assert_std3 an_loop2_pop_num
#assert_std3 an_loop2_pop_str
#assert_std3 an_name_sub_core
#assert_std3 an_reach_mono_rcAdd1
#assert_std3 an_region_to_bytes
#assert_std3 an_sub_filt
#assert_std3 an_u64buf_pop_prep
#assert_std3 an_u64buf_push_prep
#assert_std3 sfCanonΓL1_has_v2_name_append_after
#assert_std3 sfCanonΓL1_has_v2_name_append_index_after

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgNameBase
