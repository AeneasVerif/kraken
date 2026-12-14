/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.Base
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_analyze_literal
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_analyze_reason
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_binary_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_deduce_first_uip_clause
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_large_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_on_the_fly_subsume
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_reset_analyzed
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_record_glue_used
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas

/-!
# Small-Footprint Upstream `Watch` Callee Specs for `Proofs.Deduce` (`Proofs.Deduce.Deps`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Defines small-footprint `ArrSet` contracts for the `3` `Watch` callees of `Src.Deduce`
(`kissat_defrag_vectors`, `kissat_push_watch`, `kissat_unwatch_large`) whose canonical `Spec.Watch`
module has not yet landed.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce

/-! ## 1. `Watch` Sub-Footprints (`defragArrs`, `unwatchArrs`) -/

/-- Exact `3`-array footprint of `kissat_defrag_vectors` and `kissat_push_watch`. -/
@[expose] public def defragArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .wsort]

/-- Exact `2`-array footprint of `kissat_unwatch_large`. -/
@[expose] public def unwatchArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk]

public theorem defragArrs_nodup : defragArrs.Nodup := by decide
public theorem unwatchArrs_nodup : unwatchArrs.Nodup := by decide
public theorem defragArrs_sub_otfsBin : defragArrs ⊆ otfsBinArrs := by decide
public theorem defragArrs_sub_otfsLarge : defragArrs ⊆ otfsLargeArrs := by decide
public theorem unwatchArrs_sub_otfsBin : unwatchArrs ⊆ otfsBinArrs := by decide
public theorem unwatchArrs_sub_otfsLarge : unwatchArrs ⊆ otfsLargeArrs := by decide

/-! ## 2. Small-Footprint `Watch` Callee Contracts -/

/-- Small-footprint `3`-array contract for `kissat_defrag_vectors(h)`. -/
@[expose] public def defragVectorsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      vs.watch_vec.length = 4 * h.max_vars.toNat ∧
      vs.watch_stk.length = h.wcap.toNat ∧
      vs.wsort.length = 2 * h.max_vars.toNat ∧
      WatchStackLayout h vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h defragArrs vs ⋆ R) m ∧
      ∀ (wlen' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable 0#64
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        wlen'.toNat ≤ h.wcap.toNat → (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        wvec'.length = 4 * h.max_vars.toNat →
        wstk'.length = h.wcap.toNat →
        wsort'.length = 2 * h.max_vars.toNat →
        WatchStackLayout h' wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat,
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defragArrs vs' ⋆ R) m' → Q () m'

public theorem defragVectorsSpec_xfree : Spec.XFree defragVectorsSpec := by xfree

/-- Shared watch-push postcondition predicate for `kissat_push_watch`. -/
@[expose] public def PushWatchPost (h : FullHdr) (wvec wstk : List (BitVec 32))
    (lit w0 w1 cnt : BitVec 32) (ok : Bool) (wlen' : BitVec 64)
    (wvec' wstk' wsort' : List (BitVec 32)) : Prop :=
  let h' := h.set_wlen wlen'
  wlen'.toNat ≤ h.wcap.toNat ∧
  wvec'.length = 4 * h.max_vars.toNat ∧
  wstk'.length = h.wcap.toNat ∧
  wsort'.length = 2 * h.max_vars.toNat ∧
  WatchStackLayout h' wvec' wstk' ∧
  (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
    watchSize wvec' l = watchSize wvec l ∧
    ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?) ∧
  (ok = true →
    lit.toNat < 2 * h.cur_vars.toNat ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2) ∧
    watchSize wvec' lit.toNat = watchSize wvec lit.toNat + cnt.toNat ∧
    (∀ k < watchSize wvec lit.toNat,
      wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) ∧
    wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? = some w0 ∧
    (cnt.toNat = 2 →
      wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat + 1]? = some w1)) ∧
  (ok = false →
    lit.toNat < 2 * h.cur_vars.toNat →
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat ∧
      ∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?)

/-- Small-footprint `3`-array contract for `kissat_push_watch(h, lit, w0, w1, cnt)`. -/
@[expose] public def pushWatchSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      vs.watch_vec.length = 4 * h.max_vars.toNat ∧
      vs.watch_stk.length = h.wcap.toNat ∧
      vs.wsort.length = 2 * h.max_vars.toNat ∧
      WatchStackLayout h vs.watch_vec vs.watch_stk ∧
      (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ ArrSet h defragArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (wlen' wusable' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32))
        (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable wusable'
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        PushWatchPost h vs.watch_vec vs.watch_stk lit w0 w1 cnt ok wlen' wvec' wstk' wsort' →
        (Eq (h'.At hp) ⋆ ArrSet h' defragArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

public theorem pushWatchSpec_xfree : Spec.XFree pushWatchSpec := by xfree

/-- Small-footprint `2`-array contract for `kissat_unwatch_large(h, lit, cref)`. -/
@[expose] public def unwatchLargeSpec : Spec [i64, i32, i32] [] :=
  fun (hp, _lit, _cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      vs.watch_vec.length = 4 * h.max_vars.toNat ∧
      vs.watch_stk.length = h.wcap.toNat ∧
      WatchStackLayout h vs.watch_vec vs.watch_stk ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h unwatchArrs vs ⋆ R) m ∧
      ∀ (wusable' : BitVec 64) (wvec' wstk' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_wusable wusable'
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk' }
        wvec'.length = 4 * h.max_vars.toNat →
        wstk'.length = h.wcap.toNat →
        WatchStackLayout h' wvec' wstk' →
        (∀ (F_cur : List (List Nat)) (ar : List (BitVec 32)),
          SparseWatchSlicesInv F_cur h ar vs.watch_vec vs.watch_stk →
          SparseWatchSlicesInv F_cur h' ar wvec' wstk') →
        (h.dense_mode = 0#64 →
          ∀ (F_cur : List (List Nat)) (ar : List (BitVec 32)),
            h.arena_len.toNat < 2 ^ 30 →
            SparseWatchSlicesInv F_cur h ar vs.watch_vec vs.watch_stk →
            ∀ l < 2 * h.cur_vars.toNat,
              (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l)
                  (watchSize wvec' l)).Sublist
                (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
                  (watchSize vs.watch_vec l))) →
        (_lit.toNat < 2 * h.cur_vars.toNat → (_cref &&& 0xC0000000#32) = 0#32 →
          h.dense_mode = 0#64 →
          ∀ (F_cur : List (List Nat)) (ar : List (BitVec 32)),
            h.arena_len.toNat < 2 ^ 30 →
            SparseWatchSlicesInv F_cur h ar vs.watch_vec vs.watch_stk →
            ((Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec _lit.toNat)
              (watchSize vs.watch_vec _lit.toNat)).map (·.2.toNat)).Nodup →
            ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' _lit.toNat)
              (watchSize wvec' _lit.toNat), pr.2 ≠ _cref) →
        (Eq (h'.At hp) ⋆ ArrSet h' unwatchArrs vs' ⋆ R) m' → Q () m'

public theorem unwatchLargeSpec_xfree : Spec.XFree unwatchLargeSpec := by xfree

/-- Combined `Watch` dependency table for `Proofs.Deduce`. -/
@[expose] public def watchDeps : List SpecEntry :=
  [ ⟨"kissat_defrag_vectors", [i64], [], defragVectorsSpec, true⟩
  , ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩
  , ⟨"kissat_unwatch_large", [i64, i32, i32], [], unwatchLargeSpec, true⟩ ]

public theorem has_kissat_defrag_vectors {Γ : Env} (h : Γ.Sat watchDeps) :
    Γ.Has "kissat_defrag_vectors" defragVectorsSpec :=
  Env.Sat.has h List.mem_cons_self defragVectorsSpec_xfree

public theorem has_kissat_push_watch {Γ : Env} (h : Γ.Sat watchDeps) :
    Γ.Has "kissat_push_watch" pushWatchSpec :=
  Env.Sat.has h (.tail _ List.mem_cons_self) pushWatchSpec_xfree

public theorem has_kissat_unwatch_large {Γ : Env} (h : Γ.Sat watchDeps) :
    Γ.Has "kissat_unwatch_large" unwatchLargeSpec :=
  Env.Sat.has h (.tail _ (.tail _ List.mem_cons_self)) unwatchLargeSpec_xfree

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
