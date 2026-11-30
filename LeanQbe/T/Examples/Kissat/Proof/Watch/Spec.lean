/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts3
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Kissat Flat `Watch` Canonical `Spec` Table (`Proof.Watch.Spec`)

Canonical UNSAT-only `Spec` contracts (`1` per function in `Src.Watch.fns`, `17` rows), `XFree`
witnesses (`by xfree`), `SpecEntry` membership/env projections, and literal `sigs := rfl` alignment
against `Src.Watch.fns`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Watch.Spec

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Proof.Spec

/-! ## 1. Auxiliary Watch-Sort Predicates & Missing Canonical `Spec` Definitions -/

/-- Read `i`-th `u32` entry of `ws` as `Nat`, defaulting to `0`. -/
@[expose] def wsVal (ws : List (BitVec 32)) (i : Nat) : Nat :=
  (ws[i]?.getD 0#32).toNat

/-- Non-decreasing `key (wsVal ws i)` across indices `[lo ..< hi)`. -/
@[expose] def SortedRange (key : Nat → Nat) (ws : List (BitVec 32)) (lo hi : Nat) : Prop :=
  ∀ i j, lo ≤ i → i ≤ j → j < hi → key (wsVal ws i) ≤ key (wsVal ws j)

/-- Watch-vector offset `wvec[2 * l]` as `Nat` (for `kissat_vector_radix_sort`). -/
@[expose] def fullWvecOff (wvec : List (BitVec 32)) (l : Nat) : Nat :=
  (wvec[2 * l]?.getD 0#32).toNat

/-- Canonical contract for `kissat_vector_radix_sort` (in-place 256-bucket LSB radix sort on
`ws[0 ..< n)` keyed by `fullWvecOff wvec`). -/
@[expose] def fullWstackRadixSortSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (wvec_ptr, ws_ptr, tmp_ptr, cnt_ptr, n, max_off, ()) m Q _ =>
    ∃ (wvec ws tmp cnt : List (BitVec 32)) (R : Mem 64 → Prop),
      n.toNat ≤ ws.length ∧ n.toNat ≤ tmp.length ∧ 256 ≤ cnt.length ∧
      n.toNat < 2 ^ 31 ∧ max_off.toNat < 2 ^ 32 ∧
      (∀ j < n.toNat,
        2 * wsVal ws j + 1 < wvec.length ∧ fullWvecOff wvec (wsVal ws j) ≤ max_off.toNat) ∧
      (array (t := i32) wvec_ptr wvec ⋆ array (t := i32) ws_ptr ws ⋆
        array (t := i32) tmp_ptr tmp ⋆ array (t := i32) cnt_ptr cnt ⋆ R) m ∧
      ∀ ws' tmp' cnt' m',
        ws'.length = ws.length → tmp'.length = tmp.length → cnt'.length = cnt.length →
        (ws'.take n.toNat).Perm (ws.take n.toNat) →
        SortedRange (fullWvecOff wvec) ws' 0 n.toNat →
        (∀ i, n.toNat ≤ i → ws'[i]? = ws[i]?) →
        (array (t := i32) wvec_ptr wvec ⋆ array (t := i32) ws_ptr ws' ⋆
          array (t := i32) tmp_ptr tmp' ⋆ array (t := i32) cnt_ptr cnt' ⋆ R) m' → Q () m'

/-- Canonical contract for `kissat_pop_watch`: drops the trailing `cnt` watch words from `lit`'s
slice, filling them with `0xFFFFFFFF#32` and keeping all other watch slices verbatim. -/
@[expose] def fullWatchPopC0Spec : Spec [i64, i32, i32] [] :=
  fun (h, lit, cnt, ()) m Q _ =>
    ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧ WatchStackLayout s.core ∧
      lit.toNat < 2 * s.core.cur_vars ∧
      0 < cnt.toNat ∧ cnt.toNat ≤ fullWatchSize s lit.toNat ∧
      (FullMem c s ⋆ R) m ∧
      ∀ wvec' wstk' wusable' m',
        let s' : FullState :=
          { s with core :=
            { s.core with wvec := wvec', wstk := wstk', wusable := wusable' } }
        s'.LengthsOk c → WatchStackLayout s'.core →
        (∀ l < 2 * s.core.cur_vars, l ≠ lit.toNat →
          fullWatchOff s' l = fullWatchOff s l ∧
          fullWatchSize s' l = fullWatchSize s l ∧
          ∀ k < fullWatchSize s l,
            s'.core.wstk[fullWatchOff s' l + k]? = s.core.wstk[fullWatchOff s l + k]?) →
        fullWatchOff s' lit.toNat = fullWatchOff s lit.toNat →
        fullWatchSize s' lit.toNat = fullWatchSize s lit.toNat - cnt.toNat →
        (∀ k < fullWatchSize s lit.toNat - cnt.toNat,
          s'.core.wstk[fullWatchOff s' lit.toNat + k]? =
            s.core.wstk[fullWatchOff s lit.toNat + k]?) →
        (FullMem c s' ⋆ R) m' → Q () m'

/-- Step-13 canonical contract for `kissat_delete_binary`: removes both sides `(a, b)` and `(b, a)`,
updates elimination/factor `flags` bits, and decrements `num_binary`. -/
@[expose] def fullDeleteBinarySpec : Spec [i64, i32, i32] [] :=
  fun (h, a, b, ()) m Q _ =>
    ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧ WatchStackLayout s.core ∧
      a.toNat < 2 * c.max_vars ∧ b.toNat < 2 * c.max_vars ∧ (FullMem c s ⋆ R) m ∧
      ∀ flags' wvec' wstk' wu' nb' m',
        let s' : FullState :=
          { s with core := { s.core with flags := flags', wvec := wvec', wstk := wstk',
                                         wusable := wu', num_binary := nb' } }
        s'.LengthsOk c → WatchStackLayout s'.core →
        (∀ F_cur, ModeWatchesInv F_cur s.core → ModeWatchesInv F_cur s'.core) →
        (FullMem c s' ⋆ R) m' → Q () m'

/-- Canonical contract for `kissat_prioritize_binaries`: partitions every literal's sparse watch
slice in place using `scratch_buf`, preserving `FullSparseInvW` and all non-watch core fields. -/
@[expose] def fullPrioritizeBinariesM6Spec : Spec [i64] [.bool] :=
  fun (h, ()) m Q _ =>
    ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
      h = c.hdr ∧ FullSparseInvW c F0 F_cur s ∧ (FullMem c s ⋆ R) m ∧
      ∀ (ok : Bool) wstk' scr' m',
        let s' : FullState :=
          { s with
            core := { s.core with wstk := wstk' }
            scratch := { s.scratch with scratch_buf := scr' } }
        FullSparseInvW c F0 F_cur s' → (FullMem c s' ⋆ R) m' → Q (ok, ()) m'

/-- Canonical Step-13 contract for `kissat_sort_binary_watches`: preserves `FullSparseInvW`,
`WatchesInv`, and all core fields other than `wstk`. -/
@[expose] def fullSortBinWatchesSpec : Spec [i64] [] :=
  fun (h, ()) m Q _ =>
    ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
      h = c.hdr ∧ FullSparseInvW c F0 F_cur s ∧ (FullMem c s ⋆ R) m ∧
      ∀ (wstk' : List (BitVec 32)) (m' : Mem 64),
        let s' : FullState := { s with core := { s.core with wstk := wstk' } }
        wstk'.length = c.wcap →
        FullSparseInvW c F0 F_cur s' →
        WatchesInv F_cur s'.core →
        (FullMem c s' ⋆ R) m' → Q () m'

/-- Word-wise flushable watch slice (`OPT-B9a`): every word in `[p .. p + rem)` is either a
valid 1-word binary watch (`bit 31 = 1`) or has `bit 31 = 0` (covering both 2-word
`DenseWatchSliceOk` and 1-word `FactorWatchSliceOk`). -/
inductive BinFlushSliceOk (F_cur : List (List Nat)) (k : FullCoreState) (lit : Nat) :
    Nat → Nat → Prop where
  | empty {p} : BinFlushSliceOk F_cur k lit p 0
  | bin {p rem w0} :
      k.wstk[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * k.cur_vars →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) →
      BinFlushSliceOk F_cur k lit (p + 1) rem → BinFlushSliceOk F_cur k lit p (rem + 1)
  | nonbin {p rem w0} :
      k.wstk[p]? = some w0 → (w0 &&& 0x80000000#32) = 0#32 →
      BinFlushSliceOk F_cur k lit (p + 1) rem → BinFlushSliceOk F_cur k lit p (rem + 1)

theorem BinFlushSliceOk.mono {F F' : List (List Nat)} {k k' : FullCoreState} {lit p rem : Nat}
    (hF : (cnfOfClauses F').Entails (cnfOfClauses F)) (hvars : k.cur_vars ≤ k'.cur_vars)
    (hwstk : ∀ idx, p ≤ idx → idx < p + rem → k'.wstk[idx]? = k.wstk[idx]?)
    (h : BinFlushSliceOk F k lit p rem) : BinFlushSliceOk F' k' lit p rem := by
  induction h with
  | empty => exact .empty
  | @bin p rem w0 hp hflag hne hlt hent _ ih =>
    exact .bin (by rw [hwstk p (by omega) (by omega), hp]) hflag hne (by omega)
      (CNF.entails_clause_trans hF hent) (ih fun idx hi1 hi2 => hwstk idx (by omega) (by omega))
  | @nonbin p rem w0 hp hflag _ ih =>
    exact .nonbin (by rw [hwstk p (by omega) (by omega), hp]) hflag
      (ih fun idx hi1 hi2 => hwstk idx (by omega) (by omega))

private theorem bv32_and_bin_zero_of_lt {x : BitVec 32} (hlt : x.toNat < 0x80000000) :
    (x &&& 0x80000000#32) = 0#32 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases h31 : i = 31
  · subst h31
    have hf : x[31] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
      simp [show x.toNat / 2 ^ 31 = 0 by omega]
    simp [hf]
  · have hmask : (0x80000000#32 : BitVec 32)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 31) i = false
      rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm h31)
    simp [hmask]

theorem denseWatchSliceOk_toBinFlush {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : DenseWatchSliceOk F_cur k lit p rem) :
    BinFlushSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | @bin p rem w0 hp hflag hne hlt hent _ ih => exact .bin hp hflag hne hlt hent ih
  | @occ p rem w0 cref hp hp1 hflag _ hlt _ _ ih =>
    have hcflag : (cref &&& 0x80000000#32) = 0#32 := bv32_and_bin_zero_of_lt hlt
    exact .nonbin hp hflag (.nonbin hp1 hcflag ih)

theorem factorWatchSliceOk_toBinFlush {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : FactorWatchSliceOk F_cur k lit p rem) :
    BinFlushSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | @bin p rem w0 hp hflag hne hlt hent _ ih => exact .bin hp hflag hne hlt hent ih
  | @occ p rem cref hp hflag _ _ _ ih => exact .nonbin hp hflag ih

/-- Watch-stack invariant where every entry in `0 ..< 2 * k.cur_vars` is either a valid binary
watch (`bit 31 = 1`) or has `bit 31 = 0`. -/
structure BinFlushWatchesInv (F_cur : List (List Nat)) (k : FullCoreState) : Prop where
  layout : WatchStackLayout k
  slices : ∀ l < 2 * k.cur_vars,
    BinFlushSliceOk F_cur k l (fullWatchOffCore k l) (fullWatchSizeCore k l)

theorem denseWatchesInv_toBinFlush {F_cur : List (List Nat)} {k : FullCoreState}
    (h : DenseWatchesInv F_cur k) : BinFlushWatchesInv F_cur k :=
  ⟨h.layout, fun l hl => denseWatchSliceOk_toBinFlush (h.slices l hl)⟩

theorem factorWatchesInv_toBinFlush {F_cur : List (List Nat)} {k : FullCoreState}
    (h : FactorWatchesInv F_cur k) : BinFlushWatchesInv F_cur k :=
  ⟨h.layout, fun l hl => factorWatchSliceOk_toBinFlush (h.slices l hl)⟩

/-- Canonical contract for `kissat_factor_unwatch_large`: removes 1-word watch `cref` from `lit`'s
slice, preserving `WatchStackLayout` and `FactorWatchesInv`. -/
@[expose] def fullFactorUnwatchSpec : Spec [i64, i32, i32] [] :=
  fun (h, lit, _cref, ()) m Q _ =>
    ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧ WatchStackLayout s.core ∧ (FullMem c s ⋆ R) m ∧
      ∀ wvec' wstk' wu' m',
        let s' : FullState :=
          { s with core := { s.core with wvec := wvec', wstk := wstk', wusable := wu' } }
        s'.LengthsOk c → WatchStackLayout s'.core →
        (∀ l < 2 * s.core.cur_vars, l ≠ lit.toNat →
          fullWatchOff s' l = fullWatchOff s l ∧
          fullWatchSize s' l = fullWatchSize s l ∧
          ∀ k < fullWatchSize s l,
            s'.core.wstk[fullWatchOff s' l + k]? = s.core.wstk[fullWatchOff s l + k]?) →
        (lit.toNat < 2 * s.core.cur_vars →
          fullWatchOff s' lit.toNat = fullWatchOff s lit.toNat ∧
          fullWatchSize s' lit.toNat ≤ fullWatchSize s lit.toNat ∧
          ∀ k < fullWatchSize s' lit.toNat,
            ∃ j < fullWatchSize s lit.toNat,
              s'.core.wstk[fullWatchOff s' lit.toNat + k]? =
                s.core.wstk[fullWatchOff s lit.toNat + j]?) →
        (∀ F_cur, FactorWatchesInv F_cur s.core → FactorWatchesInv F_cur s'.core) →
        (FullMem c s' ⋆ R) m' → Q () m'

/-- Canonical contract for `kissat_factor_flush_large`: strips all `(w & PW_BIN_FLAG) = 0` words
in 1-word stride across `0 ..< 2 * cur_vars` and optionally defrags, producing binary-only
`DenseWatchesInv` and `FactorWatchesInv`. -/
@[expose] def fullFactorFlushLargeSpec : Spec [i64] [] :=
  fun (h, ()) m Q _ =>
    ∃ (c : FullCfg) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧ BinFlushWatchesInv F_cur s.core ∧ (FullMem c s ⋆ R) m ∧
      ∀ wvec' wstk' wlen' wu' wsort' m',
        let s' : FullState :=
          { s with
            core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
            scratch := { s.scratch with wsort := wsort' } }
        s'.LengthsOk c →
        DenseWatchesInv F_cur s'.core →
        FactorWatchesInv F_cur s'.core →
        (FullMem c s' ⋆ R) m' → Q () m'

/-! ## 2. Canonical `SpecEntry` Rows & Table (`specs : List SpecEntry`) -/

@[expose] def e_kissat_vector_sift : SpecEntry :=
  ⟨"kissat_vector_sift", [i64, i64, i64, i64], [], Proof.Spec.fullWsortSiftSpec, true⟩

@[expose] def e_kissat_vector_radix_sort : SpecEntry :=
  ⟨"kissat_vector_radix_sort", [i64, i64, i64, i64, i64, i64], [], fullWstackRadixSortSpec, true⟩

@[expose] def e_kissat_defrag_vectors_impl : SpecEntry :=
  ⟨"kissat_defrag_vectors_impl", [i64], [], Proof.Spec.fullWstackDefragSpec, true⟩

@[expose] def e_kissat_push_watch_slow : SpecEntry :=
  ⟨"kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool],
    Proof.Spec.fullWatchPushSpec, true⟩

@[expose] def e_kissat_push_watch_impl : SpecEntry :=
  ⟨"kissat_push_watch_impl", [i64, i32, i32, i32, i32], [.bool], Proof.Spec.fullWatchPushSpec, true⟩

@[expose] def e_kissat_defrag_vectors : SpecEntry :=
  ⟨"kissat_defrag_vectors", [i64], [], Proof.Spec.fullWstackDefragSpec, true⟩

@[expose] def e_kissat_push_watch : SpecEntry :=
  ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], Proof.Spec.fullWatchPushSpec, true⟩

@[expose] def e_kissat_pop_watch : SpecEntry :=
  ⟨"kissat_pop_watch", [i64, i32, i32], [], fullWatchPopC0Spec, true⟩

@[expose] def e_kissat_unwatch_large : SpecEntry :=
  ⟨"kissat_unwatch_large", [i64, i32, i32], [], Proof.Spec.fullUnwatchLargeSpec, true⟩

@[expose] def e_kissat_has_binary : SpecEntry :=
  ⟨"kissat_has_binary", [i64, i32, i32], [.bool], Proof.Spec.fullHasBinSpec, true⟩

@[expose] def e_kissat_remove_binary_watch : SpecEntry :=
  ⟨"kissat_remove_binary_watch", [i64, i32, i32], [], Proof.Spec.fullDeleteBinSideSpec, true⟩

@[expose] def e_kissat_delete_binary : SpecEntry :=
  ⟨"kissat_delete_binary", [i64, i32, i32], [], fullDeleteBinarySpec, true⟩

@[expose] def e_kissat_prioritize_binaries : SpecEntry :=
  ⟨"kissat_prioritize_binaries", [i64], [.bool], fullPrioritizeBinariesM6Spec, true⟩

@[expose] def e_kissat_sort_binary_watches : SpecEntry :=
  ⟨"kissat_sort_binary_watches", [i64], [], fullSortBinWatchesSpec, true⟩

@[expose] def e_kissat_has_ternary : SpecEntry :=
  ⟨"kissat_has_ternary", [i64, i32, i32, i32], [.bool], Proof.Spec.fullHasTernarySpec, true⟩

@[expose] def e_kissat_factor_unwatch_large : SpecEntry :=
  ⟨"kissat_factor_unwatch_large", [i64, i32, i32], [], fullFactorUnwatchSpec, true⟩

@[expose] def e_kissat_factor_flush_large : SpecEntry :=
  ⟨"kissat_factor_flush_large", [i64], [], fullFactorFlushLargeSpec, true⟩

/-- Canonical `17`-row contract table matching `Src.Watch.fns` 1:1. -/
@[expose] def specs : List SpecEntry :=
  [ e_kissat_vector_sift
  , e_kissat_vector_radix_sort
  , e_kissat_defrag_vectors_impl
  , e_kissat_push_watch_slow
  , e_kissat_push_watch_impl
  , e_kissat_defrag_vectors
  , e_kissat_push_watch
  , e_kissat_pop_watch
  , e_kissat_unwatch_large
  , e_kissat_has_binary
  , e_kissat_remove_binary_watch
  , e_kissat_delete_binary
  , e_kissat_prioritize_binaries
  , e_kissat_sort_binary_watches
  , e_kissat_has_ternary
  , e_kissat_factor_unwatch_large
  , e_kissat_factor_flush_large ]

theorem specs_sigs : specs.map SpecEntry.sig = Watch.fns.map Fn.sig := rfl

theorem specs_names_nodup : (specs.map SpecEntry.name).Nodup := by
  decide

/-! ## 3. `Spec.XFree` Proofs & `Env.Sat.has` Projections -/

theorem fullWsortSiftSpec_xfree : Spec.XFree Proof.Spec.fullWsortSiftSpec := by xfree
theorem fullWstackRadixSortSpec_xfree : Spec.XFree fullWstackRadixSortSpec := by xfree
theorem fullWstackDefragSpec_xfree : Spec.XFree Proof.Spec.fullWstackDefragSpec := by xfree
theorem fullWatchPushSpec_xfree : Spec.XFree Proof.Spec.fullWatchPushSpec := by xfree
theorem fullWatchPopC0Spec_xfree : Spec.XFree fullWatchPopC0Spec := by xfree
theorem fullUnwatchLargeSpec_xfree : Spec.XFree Proof.Spec.fullUnwatchLargeSpec := by xfree
theorem fullHasBinSpec_xfree : Spec.XFree Proof.Spec.fullHasBinSpec := by xfree
theorem fullDeleteBinSideSpec_xfree : Spec.XFree Proof.Spec.fullDeleteBinSideSpec := by xfree
theorem fullDeleteBinarySpec_xfree : Spec.XFree fullDeleteBinarySpec := by xfree
theorem fullPrioritizeBinariesM6Spec_xfree : Spec.XFree fullPrioritizeBinariesM6Spec := by xfree
theorem fullSortBinWatchesSpec_xfree : Spec.XFree fullSortBinWatchesSpec := by xfree
theorem fullHasTernarySpec_xfree : Spec.XFree Proof.Spec.fullHasTernarySpec := by xfree
theorem fullFactorUnwatchSpec_xfree : Spec.XFree fullFactorUnwatchSpec := by xfree
theorem fullFactorFlushLargeSpec_xfree : Spec.XFree fullFactorFlushLargeSpec := by xfree

theorem mem_kissat_vector_sift : e_kissat_vector_sift ∈ specs := by simp [specs]
theorem mem_kissat_vector_radix_sort : e_kissat_vector_radix_sort ∈ specs := by simp [specs]
theorem mem_kissat_defrag_vectors_impl : e_kissat_defrag_vectors_impl ∈ specs := by simp [specs]
theorem mem_kissat_push_watch_slow : e_kissat_push_watch_slow ∈ specs := by simp [specs]
theorem mem_kissat_push_watch_impl : e_kissat_push_watch_impl ∈ specs := by simp [specs]
theorem mem_kissat_defrag_vectors : e_kissat_defrag_vectors ∈ specs := by simp [specs]
theorem mem_kissat_push_watch : e_kissat_push_watch ∈ specs := by simp [specs]
theorem mem_kissat_pop_watch : e_kissat_pop_watch ∈ specs := by simp [specs]
theorem mem_kissat_unwatch_large : e_kissat_unwatch_large ∈ specs := by simp [specs]
theorem mem_kissat_has_binary : e_kissat_has_binary ∈ specs := by simp [specs]
theorem mem_kissat_remove_binary_watch : e_kissat_remove_binary_watch ∈ specs := by simp [specs]
theorem mem_kissat_delete_binary : e_kissat_delete_binary ∈ specs := by simp [specs]
theorem mem_kissat_prioritize_binaries : e_kissat_prioritize_binaries ∈ specs := by simp [specs]
theorem mem_kissat_sort_binary_watches : e_kissat_sort_binary_watches ∈ specs := by simp [specs]
theorem mem_kissat_has_ternary : e_kissat_has_ternary ∈ specs := by simp [specs]
theorem mem_kissat_factor_unwatch_large : e_kissat_factor_unwatch_large ∈ specs := by simp [specs]
theorem mem_kissat_factor_flush_large : e_kissat_factor_flush_large ∈ specs := by simp [specs]

theorem has_kissat_vector_sift {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vector_sift" Proof.Spec.fullWsortSiftSpec :=
  h.has mem_kissat_vector_sift fullWsortSiftSpec_xfree

theorem has_kissat_vector_radix_sort {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vector_radix_sort" fullWstackRadixSortSpec :=
  h.has mem_kissat_vector_radix_sort fullWstackRadixSortSpec_xfree

theorem has_kissat_defrag_vectors_impl {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_defrag_vectors_impl" Proof.Spec.fullWstackDefragSpec :=
  h.has mem_kissat_defrag_vectors_impl fullWstackDefragSpec_xfree

theorem has_kissat_push_watch_slow {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_push_watch_slow" Proof.Spec.fullWatchPushSpec :=
  h.has mem_kissat_push_watch_slow fullWatchPushSpec_xfree

theorem has_kissat_push_watch_impl {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_push_watch_impl" Proof.Spec.fullWatchPushSpec :=
  h.has mem_kissat_push_watch_impl fullWatchPushSpec_xfree

theorem has_kissat_defrag_vectors {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_defrag_vectors" Proof.Spec.fullWstackDefragSpec :=
  h.has mem_kissat_defrag_vectors fullWstackDefragSpec_xfree

theorem has_kissat_push_watch {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_push_watch" Proof.Spec.fullWatchPushSpec :=
  h.has mem_kissat_push_watch fullWatchPushSpec_xfree

theorem has_kissat_pop_watch {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_pop_watch" fullWatchPopC0Spec :=
  h.has mem_kissat_pop_watch fullWatchPopC0Spec_xfree

theorem has_kissat_unwatch_large {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_unwatch_large" Proof.Spec.fullUnwatchLargeSpec :=
  h.has mem_kissat_unwatch_large fullUnwatchLargeSpec_xfree

theorem has_kissat_has_binary {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_has_binary" Proof.Spec.fullHasBinSpec :=
  h.has mem_kissat_has_binary fullHasBinSpec_xfree

theorem has_kissat_remove_binary_watch {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_remove_binary_watch" Proof.Spec.fullDeleteBinSideSpec :=
  h.has mem_kissat_remove_binary_watch fullDeleteBinSideSpec_xfree

theorem has_kissat_delete_binary {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_delete_binary" fullDeleteBinarySpec :=
  h.has mem_kissat_delete_binary fullDeleteBinarySpec_xfree

theorem has_kissat_prioritize_binaries {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_prioritize_binaries" fullPrioritizeBinariesM6Spec :=
  h.has mem_kissat_prioritize_binaries fullPrioritizeBinariesM6Spec_xfree

theorem has_kissat_sort_binary_watches {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sort_binary_watches" fullSortBinWatchesSpec :=
  h.has mem_kissat_sort_binary_watches fullSortBinWatchesSpec_xfree

theorem has_kissat_has_ternary {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_has_ternary" Proof.Spec.fullHasTernarySpec :=
  h.has mem_kissat_has_ternary fullHasTernarySpec_xfree

theorem has_kissat_factor_unwatch_large {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_factor_unwatch_large" fullFactorUnwatchSpec :=
  h.has mem_kissat_factor_unwatch_large fullFactorUnwatchSpec_xfree

theorem has_kissat_factor_flush_large {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_factor_flush_large" fullFactorFlushLargeSpec :=
  h.has mem_kissat_factor_flush_large fullFactorFlushLargeSpec_xfree

end LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
