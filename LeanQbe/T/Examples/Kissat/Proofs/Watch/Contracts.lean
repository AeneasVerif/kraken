/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lib.ArrContract
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch_impl
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch_slow
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_pop_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors_impl
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_ternary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_unwatch_large
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_delete_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_remove_binary_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_prioritize_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_sort_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_unwatch_large
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_flush_large
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas

/-!
# Widened `ArrContract` Definitions for `Kissat.Spec.Watch` (`Proofs.Watch.Contracts`)

Provides `ArrContract` representations, canonical `toSpec.Le` bridges, and widened
`onFootprint` theorems for all `15` `FullHdr`/`ArrSet`-based watch specifications (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-! ## 2. Push, Pop & Defragment Contracts -/

/-- Canonical `ArrContract` for `kissat_push_watch(h, lit, w0, w1, cnt)` (`3` arrays). -/
@[expose] public def pushWatchC : ArrContract [i64, i32, i32, i32, i32] [.bool] Unit where
  hp   := fun (hp, _, _, _, _, ()) => hp
  arrs := watchPushArrs
  pre  := fun (_, _, w0, w1, cnt, ()) _ h vs =>
    WatchHdrBounds h ∧
    ArrLensOk h watchPushArrs vs ∧
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
    (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
    (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
  post := fun (_, lit, w0, w1, cnt, ()) _ h vs (ok, ()) h' vs' =>
    h.CfgEq h' ∧
    (∃ wlen' wu', h' = pushWatchHdr h wlen' wu') ∧
    WatchHdrBounds h' ∧
    ArrLensOk h' watchPushArrs vs' ∧
    WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk ∧
    (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize vs'.watch_vec l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        vs'.watch_stk[watchOff vs'.watch_vec l + k]? =
          vs.watch_stk[watchOff vs.watch_vec l + k]?) ∧
    (ok = true →
      lit.toNat < 2 * h.cur_vars.toNat ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2) ∧
      watchSize vs'.watch_vec lit.toNat = watchSize vs.watch_vec lit.toNat + cnt.toNat ∧
      (∀ k < watchSize vs.watch_vec lit.toNat,
        vs'.watch_stk[watchOff vs'.watch_vec lit.toNat + k]? =
          vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
      vs'.watch_stk[watchOff vs'.watch_vec lit.toNat +
        watchSize vs.watch_vec lit.toNat]? = some w0 ∧
      (cnt.toNat = 2 →
        vs'.watch_stk[watchOff vs'.watch_vec lit.toNat +
          watchSize vs.watch_vec lit.toNat + 1]? = some w1)) ∧
    (ok = false →
      (lit.toNat < 2 * h.cur_vars.toNat →
        watchSize vs'.watch_vec lit.toNat = watchSize vs.watch_vec lit.toNat ∧
        ∀ k < watchSize vs.watch_vec lit.toNat,
          vs'.watch_stk[watchOff vs'.watch_vec lit.toNat + k]? =
            vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
      (2 * h.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨
        (vs'.watch_vec = vs.watch_vec ∧ vs'.watch_stk = vs.watch_stk ∧
          h'.wlen = h.wlen ∧ h'.wusable = h.wusable ∧ vs'.wsort = vs.wsort) ∨
        h'.wusable = 0#64))

public theorem pushWatchC_le : pushWatchC.toSpec.Le pushWatchSpec := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X
    ⟨⟨⟩, h, vs, R, ⟨hb, hlen, hsl, hw0, hw1⟩, hm, _, hPost⟩
  dsimp [pushWatchC] at hm hPost
  refine ⟨h, vs, R, hb, hlen, hsl, hw0, hw1, hm, ?_⟩
  intro ok wvec' wstk' wsort' wlen' wu' m' h' vs' hb' hlen' hsl' hoth hok hno hm'
  exact hPost (ok, ()) h' vs' m'
    ⟨rfl, ⟨wlen', wu', rfl⟩, hb', hlen', hsl', hoth, hok, hno⟩ hm'

arr_contract_bundle! pushWatchC for pushWatchSpec

/-- Canonical `ArrContract` for `kissat_push_watch_impl(h, lit, w0, w1, cnt)`. -/
@[expose] public def pushWatchImplC : ArrContract [i64, i32, i32, i32, i32] [.bool] Unit :=
  pushWatchC

public theorem pushWatchImplC_le : pushWatchImplC.toSpec.Le pushWatchImplSpec :=
  pushWatchC_le

arr_contract_bundle! pushWatchImplC for pushWatchImplSpec

/-- Canonical `ArrContract` for `kissat_push_watch_slow(h, lit, w0, w1, cnt)`. -/
@[expose] public def pushWatchSlowC : ArrContract [i64, i32, i32, i32, i32] [.bool] Unit :=
  pushWatchC

public theorem pushWatchSlowC_le : pushWatchSlowC.toSpec.Le pushWatchSlowSpec :=
  pushWatchC_le

arr_contract_bundle! pushWatchSlowC for pushWatchSlowSpec

/-- Canonical `ArrContract` for `kissat_pop_watch(h, lit, cnt)` (`2` arrays). -/
@[expose] public def popWatchC : ArrContract [i64, i32, i32] [] Unit where
  hp   := fun (hp, _, _, ()) => hp
  arrs := watchBaseArrs
  pre  := fun (_, lit, cnt, ()) _ h vs =>
    WatchHdrBounds h ∧
    ArrLensOk h watchBaseArrs vs ∧
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
    lit.toNat < 2 * h.cur_vars.toNat ∧
    0 < cnt.toNat ∧
    cnt.toNat ≤ watchSize vs.watch_vec lit.toNat
  post := fun (_, lit, cnt, ()) _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ wu', h' = h.set_wusable wu') ∧
    ArrLensOk h' watchBaseArrs vs' ∧
    WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk ∧
    (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchOff vs'.watch_vec l = watchOff vs.watch_vec l ∧
      watchSize vs'.watch_vec l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        vs'.watch_stk[watchOff vs'.watch_vec l + k]? =
          vs.watch_stk[watchOff vs.watch_vec l + k]?) ∧
    watchOff vs'.watch_vec lit.toNat = watchOff vs.watch_vec lit.toNat ∧
    watchSize vs'.watch_vec lit.toNat = watchSize vs.watch_vec lit.toNat - cnt.toNat ∧
    (∀ k < watchSize vs.watch_vec lit.toNat - cnt.toNat,
      vs'.watch_stk[watchOff vs'.watch_vec lit.toNat + k]? =
        vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?)

public theorem popWatchC_le : popWatchC.toSpec.Le popWatchSpec := by
  rintro ⟨hp, lit, cnt, ⟨⟩⟩ m Q X
    ⟨⟨⟩, h, vs, R, ⟨hb, hlen, hsl, hlit, hpos, hle⟩, hm, _, hPost⟩
  dsimp [popWatchC] at hm hPost
  refine ⟨h, vs, R, hb, hlen, hsl, hlit, hpos, hle, hm, ?_⟩
  intro wvec' wstk' wu' m' h' vs' hlen' hsl' hoth hoff hsz hslice hm'
  exact hPost () h' vs' m' ⟨rfl, ⟨wu', rfl⟩, hlen', hsl', hoth, hoff, hsz, hslice⟩ hm'

arr_contract_bundle! popWatchC for popWatchSpec

/-- Canonical `ArrContract` for `kissat_defrag_vectors(h)` (`3` arrays). -/
@[expose] public def defragVectorsC : ArrContract [i64] [] Unit where
  hp   := fun (hp, ()) => hp
  arrs := watchPushArrs
  pre  := fun _ _ h vs =>
    WatchHdrBounds h ∧
    ArrLensOk h watchPushArrs vs ∧
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk
  post := fun _ _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ wlen', h' = defragHdr h wlen') ∧
    WatchHdrBounds h' ∧
    ArrLensOk h' watchPushArrs vs' ∧
    WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk ∧
    (1 ≤ h.wlen.toNat → 1 ≤ h'.wlen.toNat) ∧
    (∀ l < 2 * h.cur_vars.toNat,
      watchSize vs'.watch_vec l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        vs'.watch_stk[watchOff vs'.watch_vec l + k]? =
          vs.watch_stk[watchOff vs.watch_vec l + k]?)

public theorem defragVectorsC_le : defragVectorsC.toSpec.Le defragVectorsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, ⟨hb, hlen, hsl⟩, hm, _, hPost⟩
  dsimp [defragVectorsC] at hm hPost
  refine ⟨h, vs, R, hb, hlen, hsl, hm, ?_⟩
  intro wvec' wstk' wsort' wlen' m' h' vs' hb' hlen' hsl' hpos hpres hm'
  exact hPost () h' vs' m' ⟨rfl, ⟨wlen', rfl⟩, hb', hlen', hsl', hpos, hpres⟩ hm'

arr_contract_bundle! defragVectorsC for defragVectorsSpec

/-- Canonical `ArrContract` for `kissat_defrag_vectors_impl(h)`. -/
@[expose] public def defragVectorsImplC : ArrContract [i64] [] Unit := defragVectorsC

public theorem defragVectorsImplC_le : defragVectorsImplC.toSpec.Le defragVectorsImplSpec :=
  defragVectorsC_le

arr_contract_bundle! defragVectorsImplC for defragVectorsImplSpec

/-! ## 3. Read-Only Query Contracts (`has_binary`, `has_ternary`) -/

/-- Canonical `ArrContract` for `kissat_has_binary(h, a, b)` (`2` arrays, read-only). -/
@[expose] public def hasBinaryC :
    ArrContract [i64, i32, i32] [.bool] (List (List Nat) × Nat × List (BitVec 32)) where
  hp   := fun (hp, _, _, ()) => hp
  arrs := watchBaseArrs
  pre  := fun _ (F_cur, alen, ar) h vs =>
    WatchHdrBounds h ∧
    ArrLensOk h watchBaseArrs vs ∧
    ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
      vs.watch_vec vs.watch_stk
  noop := fun (_, a, b, ()) (F_cur, _, _) h _ (ok, ()) =>
    ok = true →
      a.toNat < 2 * h.cur_vars.toNat ∧
      b.toNat < 2 * h.cur_vars.toNat ∧
      a ≠ b ∧
      a ≠ b ^^^ 1#32 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])
  post := fun _ _ h _ _ h' _ => h.CfgEq h' ∧ False

public theorem hasBinaryC_le : hasBinaryC.toSpec.Le hasBinarySpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨⟨F_cur, alen, ar⟩, h, vs, R, ⟨hb, hlen, hmw⟩, hm, hNoop, _⟩
  dsimp [hasBinaryC] at hm hNoop
  refine ⟨h, F_cur, alen, ar, vs, R, hb, hlen, hmw, hm, ?_⟩
  intro ok hok
  exact hNoop (ok, ()) hok

arr_contract_bundle! hasBinaryC for hasBinarySpec

/-- Canonical `ArrContract` for `kissat_has_ternary(h, a, b, c)` (`4` arrays, read-only). -/
@[expose] public def hasTernaryC :
    ArrContract [i64, i32, i32, i32] [.bool] (List (List Nat)) where
  hp   := fun (hp, _, _, _, ()) => hp
  arrs := hasTernaryArrs
  pre  := fun (_, a, _, _, ()) F_cur h vs =>
    WatchArenaBounds h ∧
    ArrLensOk h hasTernaryArrs vs ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
    ArenaVarsNodup h.arena_len.toNat vs.arena ∧
    ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk ∧
    WatchLevel0ValsSound F_cur h.cur_vars.toNat vs.values ∧
    a.toNat < 2 * h.cur_vars.toNat
  noop := fun (_, a, b, cl, ()) F_cur _ _ (ok, ()) =>
    ok = true → a ≠ b → a ≠ cl → b ≠ cl →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat, cl.toNat])
  post := fun _ _ h _ _ h' _ => h.CfgEq h' ∧ False

public theorem hasTernaryC_le : hasTernaryC.toSpec.Le hasTernarySpec := by
  rintro ⟨hp, a, b, cl, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, ⟨hb, hlen, hac, hnd, hmw, hvals, ha⟩, hm, hNoop, _⟩
  dsimp [hasTernaryC] at hm hNoop
  refine ⟨h, F_cur, vs, R, hb, hlen, hac, hnd, hmw, hvals, ha, hm, ?_⟩
  intro ok hok
  exact hNoop (ok, ()) hok

arr_contract_bundle! hasTernaryC for hasTernarySpec

/-! ## 4. Deletion, Removal, Reordering & Factor Contracts -/

/-- Canonical `ArrContract` for `kissat_unwatch_large(h, lit, cref)` (`2` arrays). -/
@[expose] public def unwatchLargeC : ArrContract [i64, i32, i32] [] Unit where
  hp   := fun (hp, _, _, ()) => hp
  arrs := watchBaseArrs
  pre  := fun _ _ h vs =>
    WatchHdrBounds h ∧
    ArrLensOk h watchBaseArrs vs ∧
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk
  post := fun (_, lit, cref, ()) _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ wu', h' = h.set_wusable wu') ∧
    ArrLensOk h' watchBaseArrs vs' ∧
    WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk ∧
    (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk →
      ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar
        vs'.watch_vec vs'.watch_stk) ∧
    (h.dense_mode = 0#64 →
      ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
        alen < 2 ^ 30 →
        WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
        ∀ l < 2 * h.cur_vars.toNat,
          (Spec.Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
            (watchSize vs'.watch_vec l)).Sublist
            (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
              (watchSize vs.watch_vec l))) ∧
    (lit.toNat < 2 * h.cur_vars.toNat → (cref &&& 0xC0000000#32) = 0#32 →
      h.dense_mode = 0#64 →
      ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
        alen < 2 ^ 30 →
        WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
        ((Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
          (watchSize vs.watch_vec lit.toNat)).map (·.2.toNat)).Nodup →
        ∀ pr ∈ Spec.Arena.arenaWatchLargePairs vs'.watch_stk
          (watchOff vs'.watch_vec lit.toNat) (watchSize vs'.watch_vec lit.toNat),
          pr.2 ≠ cref)

public theorem unwatchLargeC_le : unwatchLargeC.toSpec.Le unwatchLargeSpec := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, ⟨hb, hlen, hsl⟩, hm, _, hPost⟩
  dsimp [unwatchLargeC] at hm hPost
  refine ⟨h, vs, R, hb, hlen, hsl, hm, ?_⟩
  intro wvec' wstk' wu' m' h' vs' hlen' hsl' hmw hsub hrm hm'
  exact hPost () h' vs' m' ⟨rfl, ⟨wu', rfl⟩, hlen', hsl', hmw, hsub, hrm⟩ hm'

arr_contract_bundle! unwatchLargeC for unwatchLargeSpec

/-- Canonical `ArrContract` for `kissat_delete_binary(h, a, b)` (`3` arrays). -/
@[expose] public def deleteBinaryC : ArrContract [i64, i32, i32] [] Unit where
  hp   := fun (hp, _, _, ()) => hp
  arrs := deleteBinaryArrs
  pre  := fun (_, a, b, ()) _ h vs =>
    WatchHdrBounds h ∧
    ArrLensOk h deleteBinaryArrs vs ∧
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
    a.toNat < 2 * h.max_vars.toNat ∧
    b.toNat < 2 * h.max_vars.toNat
  post := fun _ _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ wu' nb', h' = deleteBinaryHdr h wu' nb') ∧
    ArrLensOk h' deleteBinaryArrs vs' ∧
    WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk ∧
    (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk →
      ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar
        vs'.watch_vec vs'.watch_stk)

public theorem deleteBinaryC_le : deleteBinaryC.toSpec.Le deleteBinarySpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, ⟨hb, hlen, hsl, ha, hbv⟩, hm, _, hPost⟩
  dsimp [deleteBinaryC] at hm hPost
  refine ⟨h, vs, R, hb, hlen, hsl, ha, hbv, hm, ?_⟩
  intro flags' wvec' wstk' wu' nb' m' h' vs' hlen' hsl' hmw hm'
  exact hPost () h' vs' m' ⟨rfl, ⟨wu', nb', rfl⟩, hlen', hsl', hmw⟩ hm'

arr_contract_bundle! deleteBinaryC for deleteBinarySpec

/-- Canonical `ArrContract` for `kissat_remove_binary_watch(h, lit, other)` (`2` arrays). -/
@[expose] public def removeBinaryWatchC : ArrContract [i64, i32, i32] [] Unit where
  hp   := fun (hp, _, _, ()) => hp
  arrs := watchBaseArrs
  pre  := fun (_, lit, _, ()) _ h vs =>
    WatchHdrBounds h ∧
    ArrLensOk h watchBaseArrs vs ∧
    (lit.toNat < 2 * h.cur_vars.toNat →
      watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ h.wlen.toNat)
  post := fun (_, lit, _, ()) _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ wu', h' = h.set_wusable wu') ∧
    ArrLensOk h' watchBaseArrs vs' ∧
    (lit.toNat < 2 * h.cur_vars.toNat →
      watchOff vs'.watch_vec lit.toNat = watchOff vs.watch_vec lit.toNat ∧
      watchSize vs'.watch_vec lit.toNat ≤ watchSize vs.watch_vec lit.toNat) ∧
    (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchOff vs'.watch_vec l = watchOff vs.watch_vec l ∧
      watchSize vs'.watch_vec l = watchSize vs.watch_vec l) ∧
    (∀ idx < h.wcap.toNat,
      (lit.toNat < 2 * h.cur_vars.toNat →
        idx < watchOff vs.watch_vec lit.toNat ∨
        watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ idx) →
      vs'.watch_stk[idx]? = vs.watch_stk[idx]?) ∧
    (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
        (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
      WatchSliceOk F_cur h'.cur_vars.toNat alen ar vs'.watch_stk lit.toNat
        (watchOff vs'.watch_vec lit.toNat) (watchSize vs'.watch_vec lit.toNat)) ∧
    (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      DenseWatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
        (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
      DenseWatchSliceOk F_cur h'.cur_vars.toNat alen ar vs'.watch_stk lit.toNat
        (watchOff vs'.watch_vec lit.toNat) (watchSize vs'.watch_vec lit.toNat)) ∧
    (WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
      WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk) ∧
    (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk →
      ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar
        vs'.watch_vec vs'.watch_stk) ∧
    (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
        (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
      (Spec.Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec lit.toNat)
        (watchSize vs'.watch_vec lit.toNat)).Sublist
        (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
          (watchSize vs.watch_vec lit.toNat)))

public theorem removeBinaryWatchC_le :
    removeBinaryWatchC.toSpec.Le removeBinaryWatchSpec := by
  rintro ⟨hp, lit, other, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, ⟨hb, hlen, hbd⟩, hm, _, hPost⟩
  dsimp [removeBinaryWatchC] at hm hPost
  refine ⟨h, vs, R, hb, hlen, hbd, hm, ?_⟩
  intro wvec' wstk' wu' m' h' vs' hlen' hlit hoth hout hws hdws hsl hmw hsub hm'
  exact hPost () h' vs' m'
    ⟨rfl, ⟨wu', rfl⟩, hlen', hlit, hoth, hout, hws, hdws, hsl, hmw, hsub⟩ hm'

arr_contract_bundle! removeBinaryWatchC for removeBinaryWatchSpec

/-- Canonical `ArrContract` for `kissat_prioritize_binaries(h)` (`3` arrays). -/
@[expose] public def prioritizeBinariesC :
    ArrContract [i64] [.bool] (List (List Nat) × Nat × List (BitVec 32)) where
  hp   := fun (hp, ()) => hp
  arrs := prioBinArrs
  pre  := fun _ (F_cur, alen, ar) h vs =>
    WatchPrioBounds h ∧
    ArrLensOk h prioBinArrs vs ∧
    h.dense_mode = 0#64 ∧
    WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk
  post := fun _ (F_cur, alen, ar) h vs _ h' vs' =>
    h.CfgEq h' ∧
    h' = h ∧
    vs'.watch_vec = vs.watch_vec ∧
    ArrLensOk h prioBinArrs vs' ∧
    WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs'.watch_stk ∧
    (∀ l < 2 * h.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs'.watch_stk
        (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) =
      Spec.Arena.arenaWatchLargePairs vs.watch_stk
        (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))

public theorem prioritizeBinariesC_le :
    prioritizeBinariesC.toSpec.Le prioritizeBinariesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨F_cur, alen, ar⟩, h, vs, R, ⟨hb, hlen, hdm, hw⟩, hm, _, hPost⟩
  dsimp [prioritizeBinariesC] at hm hPost
  refine ⟨h, F_cur, alen, ar, vs, R, hb, hlen, hdm, hw, hm, ?_⟩
  intro ok wstk' scr' m' vs' hlen' hw' hlp hm'
  exact hPost (ok, ()) h vs' m' ⟨rfl, rfl, rfl, hlen', hw', hlp⟩ hm'

arr_contract_bundle! prioritizeBinariesC for prioritizeBinariesSpec

/-- Canonical `ArrContract` for `kissat_sort_binary_watches(h)` (`2` arrays). -/
@[expose] public def sortBinaryWatchesC : ArrContract [i64] [] Unit where
  hp   := fun (hp, ()) => hp
  arrs := watchBaseArrs
  pre  := fun _ _ h vs =>
    WatchHdrBounds h ∧
    ArrLensOk h watchBaseArrs vs ∧
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk
  post := fun _ _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    h' = h ∧
    vs'.watch_stk.length = h.wcap.toNat ∧
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs'.watch_stk ∧
    (∀ l < 2 * h.cur_vars.toNat,
      let off := watchOff vs.watch_vec l
      let sz := watchSize vs.watch_vec l
      ∃ bn ≤ sz,
        (∀ j < bn,
          (vs.watch_stk[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
          ∃ k < bn, vs'.watch_stk[off + j]? = vs.watch_stk[off + k]?) ∧
        (∀ j, bn ≤ j → j < sz → vs'.watch_stk[off + j]? = vs.watch_stk[off + j]?))

public theorem sortBinaryWatchesC_le :
    sortBinaryWatchesC.toSpec.Le sortBinaryWatchesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, ⟨hb, hlen, hsl⟩, hm, _, hPost⟩
  dsimp [sortBinaryWatchesC] at hm hPost
  refine ⟨h, vs, R, hb, hlen, hsl, hm, ?_⟩
  intro wstk' m' vs' hlen' hsl' hperm hm'
  exact hPost () h vs' m' ⟨rfl, rfl, hlen', hsl', hperm⟩ hm'

arr_contract_bundle! sortBinaryWatchesC for sortBinaryWatchesSpec

/-- Canonical `ArrContract` for `kissat_factor_unwatch_large(h, lit, cref)` (`2` arrays). -/
@[expose] public def factorUnwatchLargeC : ArrContract [i64, i32, i32] [] Unit where
  hp   := fun (hp, _, _, ()) => hp
  arrs := watchBaseArrs
  pre  := fun _ _ h vs =>
    WatchHdrBounds h ∧
    ArrLensOk h watchBaseArrs vs ∧
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk
  post := fun (_, lit, _, ()) _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ wu', h' = h.set_wusable wu') ∧
    ArrLensOk h' watchBaseArrs vs' ∧
    WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk ∧
    (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchOff vs'.watch_vec l = watchOff vs.watch_vec l ∧
      watchSize vs'.watch_vec l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        vs'.watch_stk[watchOff vs'.watch_vec l + k]? =
          vs.watch_stk[watchOff vs.watch_vec l + k]?) ∧
    (lit.toNat < 2 * h.cur_vars.toNat →
      watchOff vs'.watch_vec lit.toNat = watchOff vs.watch_vec lit.toNat ∧
      watchSize vs'.watch_vec lit.toNat ≤ watchSize vs.watch_vec lit.toNat ∧
      ∀ k < watchSize vs'.watch_vec lit.toNat,
        ∃ j < watchSize vs.watch_vec lit.toNat,
          vs'.watch_stk[watchOff vs'.watch_vec lit.toNat + k]? =
            vs.watch_stk[watchOff vs.watch_vec lit.toNat + j]?) ∧
    (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      FactorWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar
        vs.watch_vec vs.watch_stk →
      FactorWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat ar
        vs'.watch_vec vs'.watch_stk)

public theorem factorUnwatchLargeC_le :
    factorUnwatchLargeC.toSpec.Le factorUnwatchLargeSpec := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, ⟨hb, hlen, hsl⟩, hm, _, hPost⟩
  dsimp [factorUnwatchLargeC] at hm hPost
  refine ⟨h, vs, R, hb, hlen, hsl, hm, ?_⟩
  intro wvec' wstk' wu' m' h' vs' hlen' hsl' hoth hlit hfw hm'
  exact hPost () h' vs' m' ⟨rfl, ⟨wu', rfl⟩, hlen', hsl', hoth, hlit, hfw⟩ hm'

arr_contract_bundle! factorUnwatchLargeC for factorUnwatchLargeSpec

/-- Canonical `ArrContract` for `kissat_factor_flush_large(h)` (`3` arrays). -/
@[expose] public def factorFlushLargeC : ArrContract [i64] [] Unit where
  hp   := fun (hp, ()) => hp
  arrs := watchPushArrs
  pre  := fun _ _ h vs =>
    WatchHdrBounds h ∧
    ArrLensOk h watchPushArrs vs ∧
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk
  post := fun _ _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ wlen' wu', h' = factorFlushHdr h wlen' wu') ∧
    WatchHdrBounds h' ∧
    ArrLensOk h' watchPushArrs vs' ∧
    WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk ∧
    (∀ l < 2 * h'.cur_vars.toNat, ∀ k < watchSize vs'.watch_vec l,
      ∃ w0, vs'.watch_stk[watchOff vs'.watch_vec l + k]? = some w0 ∧
        (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
        ∃ k0 < watchSize vs.watch_vec l,
          vs.watch_stk[watchOff vs.watch_vec l + k0]? = some w0)

public theorem factorFlushLargeC_le :
    factorFlushLargeC.toSpec.Le factorFlushLargeSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, ⟨hb, hlen, hsl⟩, hm, _, hPost⟩
  dsimp [factorFlushLargeC] at hm hPost
  refine ⟨h, vs, R, hb, hlen, hsl, hm, ?_⟩
  intro wvec' wstk' wsort' wlen' wu' m' h' vs' hb' hlen' hsl' hbin hm'
  exact hPost () h' vs' m' ⟨rfl, ⟨wlen', wu', rfl⟩, hb', hlen', hsl', hbin⟩ hm'

arr_contract_bundle! factorFlushLargeC for factorFlushLargeSpec

end LeanQbe.T.Examples.Kissat.Proofs.Watch
