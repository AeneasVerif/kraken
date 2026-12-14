/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Watch Vector, Occurrence Stack & Radix/Heap Sort Invariants (`Spec.Watch.Base`)

Pure array-footprint tag lists (`Spec.ArrSet`), Option D header frame updaters (`FullHdr.set_*`),
small-footprint bounds structures, `WsortMaxHeap` / `SortedRange`, factor-local 1-word watch
invariants (`FactorWatchSliceOk`, `FactorWatchesInv`, `BinFlushSliceOk`, `BinFlushWatchesInv`),
and read-only level-0 `values` soundness (`WatchLevel0ValsSound`) shared by the `17` per-function
specifications under `Spec/Watch/*.lean`.

Zero `Spec` function contracts, zero theorems, zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## 1. Exact Watch Array Footprint Lists (`Spec.ArrSet`) -/

/-- Exact `2`-array footprint of `kissat_pop_watch`, `kissat_unwatch_large`, `kissat_has_binary`,
`kissat_remove_binary_watch`, `kissat_sort_binary_watches`, and `kissat_factor_unwatch_large`. -/
@[expose] def watchBaseArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk]

/-- Exact `3`-array footprint of `kissat_defrag_vectors*`, `kissat_push_watch*`, and
`kissat_factor_flush_large`. -/
@[expose] def watchPushArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .wsort]

/-- Exact `3`-array footprint of `kissat_delete_binary`. -/
@[expose] def deleteBinaryArrs : List ArrayFieldTag :=
  [.flags, .watch_vec, .watch_stk]

/-- Exact `3`-array footprint of `kissat_prioritize_binaries`. -/
@[expose] def prioBinArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .scratch_buf]

/-- Exact `4`-array footprint of `kissat_has_ternary`. -/
@[expose] def hasTernaryArrs : List ArrayFieldTag :=
  [.values, .watch_vec, .arena, .watch_stk]

/-! ## 2. Option D Header Updaters (`Preserve FullHdr.cfg`) -/

/-- Exact `FullHdr` update of `kissat_defrag_vectors` and `kissat_defrag_vectors_impl`. -/
@[expose] noncomputable def defragHdr (h : FullHdr) (wlen' : BitVec 64) : FullHdr :=
  (h.set_wlen wlen').set_wusable 0#64

/-- Exact `FullHdr` update of `kissat_push_watch`, `kissat_push_watch_impl`, and
`kissat_push_watch_slow`. -/
@[expose] noncomputable def pushWatchHdr (h : FullHdr) (wlen' wu' : BitVec 64) : FullHdr :=
  (h.set_wlen wlen').set_wusable wu'

/-- Exact `FullHdr` update of `kissat_delete_binary`. -/
@[expose] noncomputable def deleteBinaryHdr (h : FullHdr) (wu' nb' : BitVec 64) : FullHdr :=
  (h.set_wusable wu').set_num_binary nb'

/-- Exact `FullHdr` update of `kissat_factor_flush_large`. -/
@[expose] noncomputable def factorFlushHdr (h : FullHdr) (wlen' wu' : BitVec 64) : FullHdr :=
  (h.set_wlen wlen').set_wusable wu'

/-! ## 3. Small-Footprint Capacity & Bounds Structures -/

/-- Minimal watch-stack header capacity bounds shared across `Watch` specs. -/
structure WatchHdrBounds (h : FullHdr) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat

/-- Additional arena bounds for `kissat_has_ternary`. -/
structure WatchArenaBounds (h : FullHdr) : Prop where
  hdr : WatchHdrBounds h
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat

/-- Additional scratch-buffer capacity bound for `kissat_prioritize_binaries`. -/
structure WatchPrioBounds (h : FullHdr) : Prop where
  hdr : WatchHdrBounds h
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound

/-! ## 4. Pure Sort, Factor Watch, and Level-0 Value Predicates -/

/-- Natural-number entry in a `u32` literal/watch workspace slice. -/
@[expose] def wsVal (ws : List (BitVec 32)) (i : Nat) : Nat :=
  (ws[i]?.getD 0#32).toNat

/-- Non-decreasing `key (ws[i])` over `[lo, hi)`. -/
@[expose] def SortedRange (key : Nat → Nat) (ws : List (BitVec 32)) (lo hi : Nat) : Prop :=
  ∀ i j, lo ≤ i → i ≤ j → j < hi → key (wsVal ws i) ≤ key (wsVal ws j)

/-- Max-heap property on `ws[lo ..< n)` keyed by `watchOff wvec`. -/
@[expose] def WsortMaxHeap (wvec ws : List (BitVec 32)) (lo n : Nat) : Prop :=
  ∀ i, lo ≤ i → i < n →
    let p := watchOff wvec (wsVal ws i)
    (2 * i + 1 < n → watchOff wvec (wsVal ws (2 * i + 1)) ≤ p) ∧
    (2 * i + 2 < n → watchOff wvec (wsVal ws (2 * i + 2)) ≤ p)

/-- Read-only level-0 soundness projection for `values` (`kissat_has_ternary`). -/
structure WatchLevel0ValsSound (F_cur : List (List Nat)) (cur_vars : Nat)
    (vals : List (BitVec 8)) : Prop where
  domain : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8
  false_sound : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 0xFF#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])

/-- Factor-local 1-word occurrence slice (`OPT-B9a`): binary watch (`w0 &&& 0x80000000 ≠ 0`) or
1-word arena clause ref (`(w0 &&& 0x80000000) = 0`, `w0.toNat < 0x80000000`,
`w0.toNat ∈ arenaClauseRefs ar alen`). -/
inductive FactorWatchSliceOk (F_cur : List (List Nat)) (cur_vars alen : Nat)
    (ar wstk : List (BitVec 32)) (lit : Nat) : Nat → Nat → Prop where
  | empty {p} : FactorWatchSliceOk F_cur cur_vars alen ar wstk lit p 0
  | bin {p rem w0} :
      wstk[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cur_vars →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) →
      FactorWatchSliceOk F_cur cur_vars alen ar wstk lit (p + 1) rem →
      FactorWatchSliceOk F_cur cur_vars alen ar wstk lit p (rem + 1)
  | occ {p rem cref} :
      wstk[p]? = some cref →
      (cref &&& 0x80000000#32) = 0#32 → cref.toNat < 0x80000000 →
      cref.toNat ∈ arenaClauseRefs ar alen →
      FactorWatchSliceOk F_cur cur_vars alen ar wstk lit (p + 1) rem →
      FactorWatchSliceOk F_cur cur_vars alen ar wstk lit p (rem + 1)

/-- Factor-local 1-word dense watch invariant (`OPT-B9a`). -/
structure FactorWatchesInv (F_cur : List (List Nat)) (cur_vars alen wlen : Nat)
    (ar wvec wstk : List (BitVec 32)) : Prop where
  layout : WatchStackLayout cur_vars wlen wvec wstk
  slices : ∀ l < 2 * cur_vars,
    FactorWatchSliceOk F_cur cur_vars alen ar wstk l (watchOff wvec l) (watchSize wvec l)

/-- Weak slice invariant for `kissat_factor_flush_large` entry: every word with `0x80000000`
set is a valid binary watch, while large/1-word non-binary words carry `(w0 &&& 0x80000000) = 0`. -/
inductive BinFlushSliceOk (F_cur : List (List Nat)) (cur_vars : Nat)
    (wstk : List (BitVec 32)) (lit : Nat) : Nat → Nat → Prop where
  | empty {p} : BinFlushSliceOk F_cur cur_vars wstk lit p 0
  | bin {p rem w0} :
      wstk[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cur_vars →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) →
      BinFlushSliceOk F_cur cur_vars wstk lit (p + 1) rem →
      BinFlushSliceOk F_cur cur_vars wstk lit p (rem + 1)
  | nonbin {p rem w0} :
      wstk[p]? = some w0 → (w0 &&& 0x80000000#32) = 0#32 →
      BinFlushSliceOk F_cur cur_vars wstk lit (p + 1) rem →
      BinFlushSliceOk F_cur cur_vars wstk lit p (rem + 1)

/-- Watch stack invariant required upon entry to `kissat_factor_flush_large`. -/
structure BinFlushWatchesInv (F_cur : List (List Nat)) (cur_vars wlen : Nat)
    (wvec wstk : List (BitVec 32)) : Prop where
  layout : WatchStackLayout cur_vars wlen wvec wstk
  slices : ∀ l < 2 * cur_vars,
    BinFlushSliceOk F_cur cur_vars wstk l (watchOff wvec l) (watchSize wvec l)

/-- Shared body of `Spec.Watch.pushWatchSpec` and `Spec.PropSearch.propagateWatchOverflowSpec`. -/
abbrev PushWatchBody (hp : BitVec 64) (lit w0 w1 cnt : BitVec 32)
    (m : Mem 64) (Q : Tup Val [.bool] → Mem 64 → Prop) : Prop :=
  ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
    WatchHdrBounds h ∧
    ArrLensOk h watchPushArrs vs ∧
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
    (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
    (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
    (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆ R) m ∧
    ∀ (ok : Bool) (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64)
      (m' : Mem 64),
      let h' := pushWatchHdr h wlen' wu'
      let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      WatchHdrBounds h' →
      ArrLensOk h' watchPushArrs vs' →
      WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
        watchSize wvec' l = watchSize vs.watch_vec l ∧
        ∀ k < watchSize vs.watch_vec l,
          wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
      (ok = true →
        lit.toNat < 2 * h.cur_vars.toNat ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2) ∧
        watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat + cnt.toNat ∧
        (∀ k < watchSize vs.watch_vec lit.toNat,
          wstk'[watchOff wvec' lit.toNat + k]? =
            vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
        wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat]? = some w0 ∧
        (cnt.toNat = 2 →
          wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat + 1]? =
            some w1)) →
      (ok = false →
        (lit.toNat < 2 * h.cur_vars.toNat →
          watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat ∧
          ∀ k < watchSize vs.watch_vec lit.toNat,
            wstk'[watchOff wvec' lit.toNat + k]? =
              vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
        (2 * h.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨
          (wvec' = vs.watch_vec ∧ wstk' = vs.watch_stk ∧ wlen' = h.wlen ∧
            wu' = h.wusable ∧ wsort' = vs.wsort) ∨ wu' = 0#64)) →
      (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' →
      Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Watch
