/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_vector_sift
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_vector_radix_sort
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors_impl
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch_slow
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch_impl
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_pop_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_unwatch_large
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_remove_binary_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_delete_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_prioritize_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_sort_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_ternary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_unwatch_large
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_flush_large
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Spec.Watch` `XFree` Witnesses and Framed Callee Bridges (`Proofs.Watch.Deps`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Provides:
1. All `17` `*_xfree` proofs.
2. Framed `deleteBinaryArrs` wrapper for `kissat_remove_binary_watch` via `fcarve` for
   `kissat_delete_binary`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-! ## 1. `Spec.XFree` Proofs -/

public theorem vectorSiftSpec_xfree : Spec.XFree vectorSiftSpec := by xfree
public theorem vectorRadixSortSpec_xfree : Spec.XFree vectorRadixSortSpec := by xfree
public theorem defragVectorsImplSpec_xfree : Spec.XFree defragVectorsImplSpec := by xfree
public theorem pushWatchSlowSpec_xfree : Spec.XFree pushWatchSlowSpec := by xfree
public theorem pushWatchImplSpec_xfree : Spec.XFree pushWatchImplSpec := by xfree
public theorem defragVectorsSpec_xfree : Spec.XFree defragVectorsSpec := by xfree
public theorem pushWatchSpec_xfree : Spec.XFree pushWatchSpec := by xfree
public theorem popWatchSpec_xfree : Spec.XFree popWatchSpec := by xfree
public theorem unwatchLargeSpec_xfree : Spec.XFree unwatchLargeSpec := by xfree
public theorem hasBinarySpec_xfree : Spec.XFree hasBinarySpec := by xfree
public theorem removeBinaryWatchSpec_xfree : Spec.XFree removeBinaryWatchSpec := by xfree
public theorem deleteBinarySpec_xfree : Spec.XFree deleteBinarySpec := by xfree
public theorem prioritizeBinariesSpec_xfree : Spec.XFree prioritizeBinariesSpec := by xfree
public theorem sortBinaryWatchesSpec_xfree : Spec.XFree sortBinaryWatchesSpec := by xfree
public theorem hasTernarySpec_xfree : Spec.XFree hasTernarySpec := by xfree
public theorem factorUnwatchLargeSpec_xfree : Spec.XFree factorUnwatchLargeSpec := by xfree
public theorem factorFlushLargeSpec_xfree : Spec.XFree factorFlushLargeSpec := by xfree

/-! ## 2. Framed `deleteBinaryArrs` Wrapper for `kissat_remove_binary_watch` -/

/-- Framed `deleteBinaryArrs` (`[.flags, .watch_vec, .watch_stk]`) contract for
`kissat_remove_binary_watch(h, lit, other)` called from `kissat_delete_binary`. -/
@[expose] public def removeBinaryWatchDelBinSpec : Spec [i64, i32, i32] [] :=
  fun (hp, lit, _other, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h deleteBinaryArrs vs ∧
      (lit.toNat < 2 * h.cur_vars.toNat →
        watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ h.wlen.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h deleteBinaryArrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
        let h' := h.set_wusable wu'
        let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
        ArrLensOk h' deleteBinaryArrs vs' →
        (WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
          WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk') →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
            vs.watch_vec vs.watch_stk →
          ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar
            wvec' wstk') →
        (Eq (h'.At hp) ⋆ ArrSet h' deleteBinaryArrs vs' ⋆ R) m' →
        Q () m'

public theorem removeBinaryWatchSpec_to_delBin :
    removeBinaryWatchDelBinSpec.Le removeBinaryWatchSpec := by
  rintro ⟨hp, lit, other, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hbd, hm, hQ⟩
  refine ⟨h, vs, arrAtom h .flags vs ⋆ R, hb,
    wt_arrLensOk_mono watchBaseArrs_subset_deleteBinaryArrs hlen, hbd, ?_, ?_⟩
  · simpa only [deleteBinaryArrs, watchBaseArrs, ArrSet.cons, sep_assoc,
      sep_comm (arrAtom h .flags vs)] using hm
  · intro wvec' wstk' wu' m'
    dsimp only
    intro hlen' _ _ _ _ _ hlay_fn hmode_fn _ hm'
    have h_cfg : h.CfgEq (h.set_wusable wu') := rfl
    have hlen_c := wt_arrLensOk_congr_hdr h_cfg hlen
    have hlen_full : ArrLensOk (h.set_wusable wu') deleteBinaryArrs
        ((vs.set .watch_vec wvec').set .watch_stk wstk') :=
      wt_arrLensOk_set
        (wt_arrLensOk_set hlen_c (hlen' .watch_vec (by decide)))
        (hlen' .watch_stk (by decide))
    refine hQ wvec' wstk' wu' m' hlen_full hlay_fn hmode_fn ?_
    have hm_rest : (Eq ((h.set_wusable wu').At hp) ⋆
        ArrSet (h.set_wusable wu') watchBaseArrs
          ((vs.set .watch_vec wvec').set .watch_stk wstk') ⋆
        arrAtom (h.set_wusable wu') .flags
          ((vs.set .watch_vec wvec').set .watch_stk wstk') ⋆ R) m' := by
      have hat := arrAtom_congr_hdr h_cfg .flags vs
      have hval1 : arrAtom (h.set_wusable wu') .flags (vs.set .watch_vec wvec') =
          arrAtom (h.set_wusable wu') .flags vs :=
        arrAtom_congr_vals (ArrVals.get_set_ne vs (a := .watch_vec) (b := .flags) (by decide) wvec')
      have hval2 : arrAtom (h.set_wusable wu') .flags
            ((vs.set .watch_vec wvec').set .watch_stk wstk') =
          arrAtom (h.set_wusable wu') .flags (vs.set .watch_vec wvec') :=
        arrAtom_congr_vals
          (ArrVals.get_set_ne (vs.set .watch_vec wvec') (a := .watch_stk) (b := .flags)
            (by decide) wstk')
      simpa only [hval2, hval1, hat, sep_assoc] using hm'
    simpa only [deleteBinaryArrs, watchBaseArrs, ArrSet.cons, sep_assoc,
      sep_comm (arrAtom (h.set_wusable wu') .flags
        ((vs.set .watch_vec wvec').set .watch_stk wstk'))] using hm_rest

end LeanQbe.T.Examples.Kissat.Proofs.Watch
