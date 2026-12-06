/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_analyzed
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_tick_reluctant
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Infrastructure for Shard 1 Leaf Adapters (`Proofs.Full.Adapters1Base`)

Pure bounds, `Reduce`/`Dense` invariant equivalences, `BtPre`/`BacktrackTrailXfer` bridges,
watch/assign cores, and header-frame helpers used by `Proofs.Full.Adapters1`.
R9-compliant (`0` hub imports, `0` `Proof.*`, `0` `FullMem`, `0` `public section`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Full

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-! ## 1. Shared Bounds, Separation & Array-Length Helpers -/

public theorem dimacsBound_val : dimacsBound = 2 ^ 28 := rfl
private theorem toBytes_ui8 (x : UInt8) :
    Int.toBytes i8.bytes ((toBits i8 x.toBitVec).setWidth (8 * i8.bytes)).toInt = [x] := by
  revert x; decide
private theorem at_singleton_eq_cell8 (a : BitVec 64) (x : UInt8) :
    Eq ([x].At (w := 64) a) = cell (t := i8) a x.toBitVec := by unfold cell; rw [toBytes_ui8 x]
private theorem take_one_eq {α : Type} (xs : List α) (h : 0 < xs.length) :
    xs.take 1 = [xs[0]'h] := by cases xs with | nil => contradiction | cons _ _ => rfl

private theorem cell8_self_disjoint_false {a : BitVec 64} {b0 b1 : BitVec 8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i8) a b0 ⋆ cell (t := i8) a b1 ⋆ R) m) : False := by
  rw [sep_assoc] at h
  have h01 : b0 = b1 := Option.some.inj ((loadVal_cell (t := i8) (by decide) h).symm.trans
    (loadVal_cell (t := i8) (by decide) (sep_cast h (by ac_rfl) :
      (cell (t := i8) a b1 ⋆ (cell (t := i8) a b0 ⋆ R)) m)))
  obtain ⟨_, hs⟩ := store_cell (t := i8) (b0 + 1#8) (by decide) h
  have hs' : (cell (t := i8) a b1 ⋆ (cell (t := i8) a (b0 + 1#8) ⋆ R))
      (storeMem m i8 a (b0 + 1#8)) := sep_cast hs (by ac_rfl)
  have heq : b0 + 1#8 = b1 := Option.some.inj
    ((loadVal_cell (t := i8) (by decide) hs).symm.trans (loadVal_cell (t := i8) (by decide) hs'))
  subst h01; have := congrArg BitVec.toNat heq; have hb := b0.isLt
  rw [BitVec.toNat_add, show (1#8 : BitVec 8).toNat = 1 from rfl] at this; omega

private theorem cell64_self_disjoint_false {a v0 v1 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell64 a v0 ⋆ cell64 a v1 ⋆ R) m) : False := by
  rw [sep_assoc] at h; obtain ⟨_, h0⟩ := store_cell64 0#64 h
  have h1 : (cell64 a v1 ⋆ (cell64 a 0#64 ⋆ R)) (storeMem m i64 a 0#64) := sep_cast h0 (by ac_rfl)
  obtain ⟨_, h2⟩ := store_cell64 1#64 h
  have h3 : (cell64 a v1 ⋆ (cell64 a 1#64 ⋆ R)) (storeMem m i64 a 1#64) := sep_cast h2 (by ac_rfl)
  exact absurd ((Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h0))).symm.trans
    (Option.some.inj ((loadVal_cell64 h3).symm.trans (loadVal_cell64 h2)))) (by decide)

private theorem cell64_eq_bytes_take_cell8 {a v : BitVec 64} {d : Nat} (hd : d < 8) :
    ∃ (b : BitVec 8) (R0 : Mem 64 → Prop),
      cell64 a v = (cell (t := i8) (a + BitVec.ofNat 64 d) b ⋆ R0) := by
  let bs := Int.toBytes 8 v.toInt; have hbl : bs.length = 8 := Int.toBytes_length 8 v.toInt
  have hsp1 := Mem.At_append_sep (bs.take d) (bs.drop d) a (by simp [hbl]; omega)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at hsp1
  have hdl : (bs.drop d).length = 8 - d := by simp [hbl]
  have hsp2 := Mem.At_append_sep ((bs.drop d).take 1) ((bs.drop d).drop 1)
    (a + BitVec.ofNat 64 d) (by simp [hdl]; omega)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at hsp2
  have h1 : (bs.drop d).take 1 = [bs[d]'(by omega)] := by
    rw [take_one_eq (bs.drop d) (by simp [hdl]; omega)]; simp [List.getElem_drop]
  refine ⟨bs[d].toBitVec, Eq ((bs.take d).At a) ⋆
    Eq (((bs.drop d).drop 1).At (a + BitVec.ofNat 64 d + 1#64)), ?_⟩
  funext m; apply propext; have hc : cell64 a v = Eq (bs.At a) := rfl
  rw [hc, hsp1, hsp2, h1, at_singleton_eq_cell8]
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem hdr_at_cell8 {h : FullHdr} {hp : BitVec 64} :
    ∃ (b : BitVec 8) (R0 : Mem 64 → Prop), Eq (h.At hp) = (cell (t := i8) hp b ⋆ R0) := by
  let bs := h.toBytes; have hlen : bs.length = 1152 := Spec.FullHdr.toBytes_length h
  have hpos : 0 < bs.length := by rw [hlen]; decide
  have hsp := Mem.At_append_sep (bs.take 1) (bs.drop 1) hp (by simp [hlen])
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hpos] at hsp
  refine ⟨bs[0].toBitVec, Eq ((bs.drop 1).At (hp + 1#64)), ?_⟩
  change Eq (bs.At hp) = _; rw [hsp, take_one_eq bs hpos, at_singleton_eq_cell8 hp (bs[0]'hpos)]

public theorem array64_length_lt_pow61_of_hdr {h : FullHdr} {hp a : BitVec 64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 a xs ⋆ R) m) : xs.length < 2 ^ 61 := by
  have hle : xs.length ≤ 2 ^ 61 := by
    by_cases h1 : xs.length ≤ 2 ^ 61; · exact h1
    exfalso; have h2 : (array64 a xs ⋆ (Eq (h.At hp) ⋆ R)) m := sep_cast hm (by ac_rfl)
    rw [array64_focus a xs (i := 0) (by omega)] at h2
    simp only [List.take_zero, array64_nil, emp_sep, Nat.mul_zero, Nat.zero_add,
      BitVec.add_zero] at h2
    have hd : 2 ^ 61 - 1 < (xs.drop 1).length := by simp; omega
    rw [sep_assoc, array64_focus (a + 8) (xs.drop 1) (i := 2 ^ 61 - 1) hd, ← sep_assoc] at h2
    rw [show (a + 8) + BitVec.ofNat 64 (8 * (2 ^ 61 - 1)) = a by grind] at h2
    exact cell64_self_disjoint_false (show (cell64 a xs[0] ⋆
      cell64 a ((xs.drop 1)[2 ^ 61 - 1]'hd) ⋆ (Eq (h.At hp) ⋆
        array64 (a + 8) ((xs.drop 1).take (2 ^ 61 - 1)) ⋆
        array64 (a + 8) ((xs.drop 1).drop (2 ^ 61 - 1 + 1)) ⋆ R)) m by framecalc)
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · exfalso; let off := (hp - a).toNat; let i := off / 8; let d := off % 8
    have hi : i < xs.length := heq ▸ Nat.div_lt_of_lt_mul (hp - a).isLt
    have hd : d < 8 := Nat.mod_lt _ (by decide)
    have h2 : (Eq (h.At hp) ⋆ array64 a xs ⋆ R) m := hm; rw [array64_focus a xs hi] at h2
    obtain ⟨b0, R0, hhdr⟩ := hdr_at_cell8 (h := h) (hp := hp)
    obtain ⟨b1, R1, hcell⟩ :=
      cell64_eq_bytes_take_cell8 (a := a + BitVec.ofNat 64 (8 * i)) (v := xs[i]) hd
    have haddr : a + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 d = hp := by
      apply BitVec.eq_of_toNat_eq; have hdiv : 8 * i + d = off := Nat.div_add_mod off 8
      have hpow : (a + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 d).toNat =
          (a.toNat + off) % 2 ^ 64 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hpow, show off = (hp - a).toNat from rfl, BitVec.toNat_sub]
      by_cases hle' : a.toNat ≤ hp.toNat <;> omega
    rw [haddr] at hcell; rw [hhdr, hcell] at h2
    exact cell8_self_disjoint_false (show (cell (t := i8) hp b0 ⋆ cell (t := i8) hp b1 ⋆
      (R0 ⋆ R1 ⋆ array64 a (xs.take i) ⋆
        array64 (a + BitVec.ofNat 64 (8 * i) + 8) (xs.drop (i + 1)) ⋆ R)) m by framecalc)
  · exact hlt

/-! ## 2. `Reduce` / `Deduce` ↔ `Dense` Pure Invariant Equivalences -/

private theorem arenaHdr_reduce_eq (ar : List (BitVec 32)) (p : Nat) :
    Spec.Reduce.arenaHdr ar p = Spec.Dense.arenaHdr ar p := rfl
private theorem arenaClauseGarb_reduce_eq (ar : List (BitVec 32)) (p : Nat) :
    Spec.Reduce.arenaClauseGarb ar p = Spec.Dense.arenaClauseGarb ar p := rfl
private theorem arenaClauseSize_reduce_eq (ar : List (BitVec 32)) (p : Nat) :
    Spec.Reduce.arenaClauseSize ar p = Spec.Dense.arenaClauseSize ar p := rfl
public theorem arenaClauseLits_reduce_eq (ar : List (BitVec 32)) (p : Nat) :
    Spec.Reduce.arenaClauseLits ar p = Spec.Dense.arenaClauseLits ar p := by
  unfold Spec.Reduce.arenaClauseLits Spec.Dense.arenaClauseLits; rw [arenaClauseSize_reduce_eq]
private theorem arenaScanRefs_reduce_eq (ar : List (BitVec 32)) (alen pos fuel : Nat) :
    Spec.Reduce.arenaScanRefs ar alen pos fuel = Spec.Dense.arenaScanRefs ar alen pos fuel := by
  induction fuel generalizing pos with
  | zero => simp [Spec.Reduce.arenaScanRefs, Spec.Dense.arenaScanRefs]
  | succ _ ih => unfold Spec.Reduce.arenaScanRefs Spec.Dense.arenaScanRefs; simp only [ih]
public theorem arenaClauseRefs_reduce_eq (h : FullHdr) (ar : List (BitVec 32)) :
    Spec.Reduce.arenaClauseRefs h ar = Spec.Dense.arenaClauseRefs ar h.arena_len.toNat :=
  arenaScanRefs_reduce_eq ar h.arena_len.toNat 0 h.arena_len.toNat
public theorem arenaClausesInv_reduce_to_dense {F_cur : List (List Nat)} {h : FullHdr}
    {ar : List (BitVec 32)} (ha : Spec.Reduce.ArenaClausesInv F_cur h ar) :
    Spec.Dense.ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar := by
  rcases ha with ⟨h1, h2, h3, h4, h5⟩
  simp only [arenaClauseRefs_reduce_eq, arenaClauseSize_reduce_eq, arenaHdr_reduce_eq,
    arenaClauseGarb_reduce_eq, arenaClauseLits_reduce_eq] at h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩
public theorem arenaClausesInv_dense_to_reduce {F_cur : List (List Nat)} {h : FullHdr}
    {ar : List (BitVec 32)}
    (ha : Spec.Dense.ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar) :
    Spec.Reduce.ArenaClausesInv F_cur h ar := by
  rcases ha with ⟨h1, h2, h3, h4, h5⟩
  simp only [← arenaClauseRefs_reduce_eq, ← arenaClauseSize_reduce_eq, ← arenaHdr_reduce_eq,
    ← arenaClauseGarb_reduce_eq, ← arenaClauseLits_reduce_eq] at h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩
public theorem arenaVarsNodup_reduce_to_dense {h : FullHdr} {ar : List (BitVec 32)}
    (ha : Spec.Reduce.ArenaVarsNodup h ar) : Spec.Dense.ArenaVarsNodup h.arena_len.toNat ar := by
  simpa [Spec.Reduce.ArenaVarsNodup, Spec.Dense.ArenaVarsNodup, arenaClauseRefs_reduce_eq,
    arenaClauseGarb_reduce_eq, arenaClauseLits_reduce_eq] using ha
public theorem arenaVarsNodup_dense_to_reduce {h : FullHdr} {ar : List (BitVec 32)}
    (ha : Spec.Dense.ArenaVarsNodup h.arena_len.toNat ar) : Spec.Reduce.ArenaVarsNodup h ar := by
  simpa [Spec.Reduce.ArenaVarsNodup, Spec.Dense.ArenaVarsNodup, arenaClauseRefs_reduce_eq,
    arenaClauseGarb_reduce_eq, arenaClauseLits_reduce_eq] using ha
private theorem sparseWatchSliceOk_to_dense {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : Spec.Reduce.SparseWatchSliceOk F_cur h ar wstk lit p rem) :
    Spec.Dense.WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk lit p rem := by
  induction hs with
  | empty => exact .empty
  | bin h0 h1 h2 h3 h4 _ ih => exact .bin h0 h1 h2 h3 h4 ih
  | large h0 h1 h2 h3 h4 _ ih =>
    rw [arenaClauseRefs_reduce_eq] at h4; exact .large h0 h1 h2 h3 h4 ih
private theorem watchSliceOk_to_sparse {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : Spec.Dense.WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk lit p rem) :
    Spec.Reduce.SparseWatchSliceOk F_cur h ar wstk lit p rem := by
  induction hs with
  | empty => exact .empty
  | bin h0 h1 h2 h3 h4 _ ih => exact .bin h0 h1 h2 h3 h4 ih
  | large h0 h1 h2 h3 h4 _ ih =>
    rw [← arenaClauseRefs_reduce_eq] at h4; exact .large h0 h1 h2 h3 h4 ih
public theorem sparseWatchesInv_to_dense {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk : List (BitVec 32)} (hw : Spec.Reduce.SparseWatchesInv F_cur h ar wvec wstk) :
    Spec.Dense.WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk :=
  ⟨⟨hw.bounds, hw.pos_off, hw.disjoint, hw.no_sentinel⟩,
    fun l hl => sparseWatchSliceOk_to_dense (hw.slices l hl)⟩
public theorem sparseWatchSlicesInv_to_dense {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk : List (BitVec 32)}
    (hw : Spec.Reduce.SparseWatchSlicesInv F_cur h ar wvec wstk) :
    Spec.Dense.WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk :=
  ⟨⟨hw.bounds, hw.pos_off, hw.disjoint, hw.no_sentinel⟩,
    fun l hl => sparseWatchSliceOk_to_dense (hw.slices l hl)⟩
public theorem watchesInv_to_sparseSlices {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk : List (BitVec 32)} (hw : Spec.Dense.WatchesInv F_cur h.cur_vars.toNat
      h.arena_len.toNat h.wlen.toNat ar wvec wstk) :
    Spec.Reduce.SparseWatchSlicesInv F_cur h ar wvec wstk :=
  ⟨hw.layout.bounds, hw.layout.pos_off, hw.layout.disjoint, hw.layout.no_sentinel,
    fun l hl => watchSliceOk_to_sparse (hw.slices l hl)⟩
public theorem watchesInv_to_sparse {F_cur : List (List Nat)} {h : FullHdr} {ar wvec wstk :
    List (BitVec 32)} (hw : Spec.Dense.WatchesInv F_cur h.cur_vars.toNat
      h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hsrch : Spec.Arena.arenaLargeSrchOk (Spec.Dense.arenaClauseRefs ar h.arena_len.toNat) ar)
    (hlp : ∀ l < 2 * h.cur_vars.toNat, Spec.Arena.arenaWatchLargePairsOk
      (Spec.Dense.arenaClauseRefs ar h.arena_len.toNat) ar h.oom h.cur_vars.toNat l
      (Spec.Arena.arenaWatchLargePairs wstk (Spec.Dense.watchOff wvec l)
        (Spec.Dense.watchSize wvec l))) :
    Spec.Reduce.SparseWatchesInv F_cur h ar wvec wstk :=
  ⟨hw.layout.bounds, hw.layout.pos_off, hw.layout.disjoint, hw.layout.no_sentinel,
    fun l hl => watchSliceOk_to_sparse (hw.slices l hl),
    fun r hr => hsrch r ((arenaClauseRefs_reduce_eq h ar).symm ▸ hr),
    fun l hl => by
      have h0 := hlp l hl
      rwa [← arenaClauseRefs_reduce_eq] at h0⟩

/-! ## 3. Shared `Backtrack` Trail-Filter & `Nodup` Helpers -/

private theorem nodup_map_div2_of_pw {xs : List (BitVec 32)} {n : Nat} (hn : n ≤ xs.length)
    (hpw : ∀ i j, i < n → j < n →
      (xs[i]?.getD 0#32).toNat / 2 = (xs[j]?.getD 0#32).toNat / 2 → i = j) :
    ((xs.take n).map fun l : BitVec 32 => l.toNat / 2).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j _ hj hij heq
  simp only [List.length_map, List.length_take, Nat.min_eq_left hn] at hj
  have hi_n := Nat.lt_trans hij hj; simp only [List.getElem_map, List.getElem_take] at heq
  exact absurd (hpw i j hi_n hj (by
    simpa [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi_n hn),
      List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj hn)] using heq)) (Nat.ne_of_lt hij)

private theorem pw_of_nodup_map_div2 {xs : List (BitVec 32)} {n : Nat} (hn : n ≤ xs.length)
    (hnd : ((xs.take n).map fun l : BitVec 32 => l.toNat / 2).Nodup) :
    ∀ i j, i < n → j < n →
      (xs[i]?.getD 0#32).toNat / 2 = (xs[j]?.getD 0#32).toNat / 2 → i = j := by
  have hpw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hnd)
  have chk : ∀ {a b}, a < n → b < n → a < b →
      (xs[a]?.getD 0#32).toNat / 2 = (xs[b]?.getD 0#32).toNat / 2 → False :=
    fun {a b} ha hb hab hdv =>
    have hne := hpw a b (by simp [hn]; omega) (by simp [hn]; omega) hab
    by simp only [List.getElem_map, List.getElem_take] at hne
       exact hne (by have := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le ha hn)
                     have := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hb hn); simp_all)
  intro i j hi hj hdv; rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · exact absurd hdv (chk hi hj hij)
  · rfl
  · exact absurd hdv.symm (chk hj hi hji)

private theorem list_filter_idx_map {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {idx : Nat}, idx < (xs.filter p).length →
      ∃ j < xs.length, (xs.filter p)[idx]? = xs[j]? ∧ (∀ x, xs[j]? = some x → p x = true) ∧
        (∀ m < j, ∀ y, xs[m]? = some y → p y = true → ∃ k < idx, (xs.filter p)[k]? = some y)
  | [], _, h => by simp at h
  | x :: xs, idx, h => by
    by_cases hp : p x
    · simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons] at h ⊢
      cases idx with
      | zero => exact ⟨0, Nat.zero_lt_succ _, by simp, fun _ he => by cases he; exact hp,
          fun _ _ => by omega⟩
      | succ idx' =>
        obtain ⟨j, hj, heq, hpx, hprev⟩ := list_filter_idx_map p xs (idx := idx') (by omega)
        refine ⟨j + 1, Nat.succ_lt_succ hj, by simpa using heq, hpx, fun m hm y hy hpy => ?_⟩
        cases m with
        | zero => cases hy; exact ⟨0, Nat.zero_lt_succ _, by simp⟩
        | succ m' => obtain ⟨k, hk, hfk⟩ := hprev m' (by omega) y hy hpy
                     exact ⟨k + 1, Nat.succ_lt_succ hk, by simpa using hfk⟩
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨j, hj, heq, hpx, hprev⟩ := list_filter_idx_map p xs (idx := idx) h
      refine ⟨j + 1, Nat.succ_lt_succ hj, by simpa using heq, hpx, fun m hm y hy hpy => ?_⟩
      cases m with
      | zero => cases hy; exact absurd hpy hp
      | succ m' => exact hprev m' (by omega) y hy hpy

private theorem list_filter_strictMono {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {i1 i2 j1 j2 : Nat},
      i1 < i2 → i2 < (xs.filter p).length → j1 < xs.length → j2 < xs.length →
      (xs.filter p)[i1]? = xs[j1]? → (xs.filter p)[i2]? = xs[j2]? → xs.Nodup → j1 < j2
  | [], _, _, _, _, _, h2, _, _, _, _, _ => by simp at h2
  | x :: xs, i1, i2, j1, j2, h12, h2, hj1, hj2, hq1, hq2, hnd => by
    have ⟨hnx, hnd_xs⟩ := List.nodup_cons.mp hnd
    have nif : ∀ {k}, (xs.filter p)[k]? = some x → False := fun h =>
      absurd (List.mem_filter.mp (List.mem_iff_getElem?.mpr ⟨_, h⟩)).1 hnx
    by_cases hp : p x
    · simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons] at h2 hq1 hq2
      cases j1 with
      | zero => cases j2 with
        | succ _ => exact Nat.zero_lt_succ _
        | zero => cases i1 with
          | succ _ => exact absurd (by simpa using hq1) nif
          | zero => cases i2 with | zero => omega | succ _ => exact absurd (by simpa using hq2) nif
      | succ j1' => cases i1 with
        | zero => simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at hq1
                  exact absurd (List.mem_iff_getElem?.mpr ⟨j1', hq1.symm⟩) hnx
        | succ _ => cases i2 with
          | zero => omega
          | succ _ => cases j2 with
            | zero => exact absurd (by simpa using hq2) nif
            | succ _ => exact Nat.succ_lt_succ (list_filter_strictMono p xs (by omega) (by omega)
                (by simp at hj1; omega) (by simp at hj2; omega) hq1 hq2 hnd_xs)
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte] at h2 hq1 hq2
      cases j1 with
      | zero => exact absurd (by simpa using hq1) nif
      | succ _ => cases j2 with
        | zero => exact absurd (by simpa using hq2) nif
        | succ _ => exact Nat.succ_lt_succ (list_filter_strictMono p xs h12 h2
            (by simp at hj1; omega) (by simp at hj2; omega) hq1 hq2 hnd_xs)

private theorem list_filter_mem_idx {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {j : Nat} {x : α}, j < xs.length → xs[j]? = some x → p x = true →
      ∃ i < (xs.filter p).length, (xs.filter p)[i]? = some x
  | [], _, _, hj, _, _ => by simp at hj
  | y :: xs, j, x, hj, hx, hpx => by
    by_cases hp : p y
    · simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons]
      cases j with
      | zero => cases hx; exact ⟨0, Nat.zero_lt_succ _, by simp⟩
      | succ _ => obtain ⟨i, hi, hei⟩ := list_filter_mem_idx p xs (by simp at hj; omega) hx hpx
                  exact ⟨i + 1, Nat.succ_lt_succ hi, by simpa using hei⟩
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      cases j with
      | zero => cases hx; exact absurd hpx hp
      | succ _ => exact list_filter_mem_idx p xs (by simp at hj; omega) hx hpx

/-! ## 4. Shared `Watch`, `Assign` & `Backtrack` Trail Helpers -/

public abbrev btStdArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail,
   .phases_target, .phases_best, .heap, .pos, .q_stamp, .score]
public abbrev assignStdArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .phases]
public abbrev assignDeactStdArrs : List ArrayFieldTag :=
  assignStdArrs ++ [.q_prev, .q_next, .q_stamp, .heap, .pos, .score]

public theorem watchPushArrs_mem_iff (h : FullHdr) (vs : ArrVals) (hp : BitVec 64) :
    (Eq (h.At hp) ⋆ ArrSet h Spec.Watch.watchPushArrs vs) =
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort) := by
  funext m; apply propext
  simp only [Spec.Watch.watchPushArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]
public theorem watchBaseArrs_mem_iff (h : FullHdr) (vs : ArrVals) (hp : BitVec 64) :
    (Eq (h.At hp) ⋆ ArrSet h Spec.Watch.watchBaseArrs vs) = (Eq (h.At hp) ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk) := by
  funext m; apply propext
  simp only [Spec.Watch.watchBaseArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]
public theorem watchLayout_of_reduce {h : FullHdr} {wvec wstk : List (BitVec 32)}
    (hl : Spec.Deduce.WatchStackLayout h wvec wstk) :
    Spec.Dense.WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk :=
  ⟨hl.bounds, hl.pos_off, hl.disjoint, hl.no_sentinel⟩
public theorem watchLayout_to_reduce {h : FullHdr} {wvec wstk : List (BitVec 32)}
    (hl : Spec.Dense.WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk) :
    Spec.Deduce.WatchStackLayout h wvec wstk := ⟨hl.bounds, hl.pos_off, hl.disjoint, hl.no_sentinel⟩
public theorem assignArrs_mem_iff (p : BitVec 64) (h : FullHdr) (vs : ArrVals) :
    (Eq (h.At p) ⋆ ArrSet h assignStdArrs vs) = Spec.Backtrack.AssignMem p h vs.values
      vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos := by
  funext m; apply propext
  simp only [Spec.Backtrack.AssignMem, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩
public theorem assignDeactArrs_mem_iff (p : BitVec 64) (h : FullHdr) (vs : ArrVals)
    {as : List ArrayFieldTag} (hp : as.Perm assignDeactStdArrs) :
    (Eq (h.At p) ⋆ ArrSet h as vs) =
      (Spec.Backtrack.AssignMem p h vs.values vs.phases vs.flags vs.level vs.reason vs.trail
        vs.trail_pos ⋆ Spec.Backtrack.AssignDeactExtraMem h vs.q_prev vs.q_next vs.q_stamp
        vs.heap vs.pos vs.score) := by
  rw [ArrSet.perm hp, show assignDeactStdArrs = [.values, .flags, .level, .reason, .trail,
    .trail_pos, .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score] from rfl]
  funext m; apply propext
  simp only [Spec.Backtrack.AssignMem, Spec.Backtrack.AssignDeactExtraMem, ArrSet, ArrSet.sepL,
    List.map, arrAtom, sep_emp, sep_assoc]
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩
public theorem backtrackArrs_mem_iff (p : BitVec 64) (h : FullHdr) (vs : ArrVals)
    {as : List ArrayFieldTag} (hp : as.Perm btStdArrs) :
    (Eq (h.At p) ⋆ ArrSet h as vs) = Spec.Backtrack.BacktrackMem p h vs.values vs.phases_target
      vs.phases_best vs.flags vs.level vs.reason vs.trail vs.trail_pos vs.q_stamp
      vs.frame_trail vs.heap vs.pos vs.score := by
  rw [ArrSet.perm hp]; funext m; apply propext
  simp only [Spec.Backtrack.BacktrackMem, ArrSet, ArrSet.sepL, List.map, arrAtom,
    sep_emp, sep_assoc]
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

private theorem inj_lt_le : ∀ (t m : Nat) (f : Nat → Nat),
    (∀ x, x < t → f x < m) → (∀ x y, x < t → y < t → f x = f y → x = y) → t ≤ m
  | 0, _, _, _, _ => Nat.zero_le _
  | s + 1, 0, f, hlt, _ => absurd (hlt 0 (Nat.zero_lt_succ s)) (Nat.not_lt_zero _)
  | s + 1, m' + 1, f, hlt, hinj => by
    let g := fun x => if f x = m' then f s else f x
    refine Nat.succ_le_succ (inj_lt_le s m' g (fun x hx => by
      dsimp [g]; split <;> rename_i hfx
      · have hneq : f s ≠ m' := fun hfs => by
          have := hinj x s (by omega) (Nat.lt_succ_self s) (hfx.trans hfs.symm); omega
        have := hlt s (Nat.lt_succ_self s); omega
      · have := hlt x (by omega); omega)
      (fun x y hx hy hxy => by
        dsimp [g] at hxy; by_cases hfx : f x = m' <;> by_cases hfy : f y = m'
        · exact hinj x y (by omega) (by omega) (hfx.trans hfy.symm)
        · simp only [hfx, hfy, ↓reduceIte] at hxy
          have := hinj s y (Nat.lt_succ_self s) (by omega) hxy; omega
        · simp only [hfx, hfy, ↓reduceIte] at hxy
          have := hinj x s (by omega) (Nat.lt_succ_self s) hxy; omega
        · simp only [hfx, hfy, ↓reduceIte] at hxy; exact hinj x y (by omega) (by omega) hxy))

private theorem nodup_of_map {α β : Type} (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → xs.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    exact ⟨fun hx => hnd.1 (List.mem_map_of_mem hx), nodup_of_map f hnd.2⟩
private theorem nodup_take_of_map_div2 {xs : List (BitVec 32)} {n : Nat}
    (hnd : ((xs.take n).map fun l : BitVec 32 => l.toNat / 2).Nodup) : (xs.take n).Nodup :=
  nodup_of_map (fun l : BitVec 32 => l.toNat / 2) hnd

public structure BtPre (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) : Prop where
  trail_lits_lt : ∀ i, i < h.trail_end.toNat → (vs.trail[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat
  trail_vars_nodup : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
    (vs.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 → i = j
  vals_domain : ∀ l, l < 2 * h.cur_vars.toNat →
    vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨ vs.values[l]?.getD 0#8 = 255#8
  vals_neg_iff : ∀ l, l < 2 * h.cur_vars.toNat → (vs.values[l]?.getD 0#8 = 255#8 ↔
    vs.values[l ^^^ 1]?.getD 0#8 = 1#8)
  trail_vals_true : ∀ i, i < h.trail_end.toNat →
    vs.values[(vs.trail[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8
  vals_pos_on_trail : ∀ l, l < 2 * h.cur_vars.toNat → vs.values[l]?.getD 0#8 = 1#8 →
    0 < (vs.level[l / 2]?.getD 0#32).toNat →
    ∃ i, i < h.trail_end.toNat ∧ (vs.trail[i]?.getD 0#32).toNat = l
  vals_lvl_le : ∀ l, l < 2 * h.cur_vars.toNat → vs.values[l]?.getD 0#8 = 1#8 →
    (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat
  dec_earliest : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
    0 < (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
      vs.reason[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 4294967295#32 = 4294967295#32 → j ≤ i
  levels_inhabited : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat → ∃ i, i < h.trail_end.toNat ∧
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = L
  vals_level0_sound : ∀ l, l < 2 * h.cur_vars.toNat → vs.values[l]?.getD 0#8 = 1#8 →
    (vs.level[l / 2]?.getD 0#32).toNat = 0 →
    (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [l])
  trail_pos_inv : ∀ i, i < h.trail_end.toNat →
    (vs.trail_pos[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i
  vals_level0_rsn_none : ∀ l, l < 2 * h.cur_vars.toNat → vs.values[l]?.getD 0#8 = 1#8 →
    (vs.level[l / 2]?.getD 0#32).toNat = 0 →
    vs.reason[l / 2]?.getD 4294967295#32 = 4294967295#32
  frame_trail_lt : ∀ L, L ≤ h.cur_level.toNat →
    (if L = 0 then 0 else (vs.frame_trail[L]?.getD 0#32).toNat) ≤ h.trail_end.toNat
  frame_trail_mono : ∀ L1 L2, L1 ≤ L2 → L2 ≤ h.cur_level.toNat →
    (if L1 = 0 then 0 else (vs.frame_trail[L1]?.getD 0#32).toNat) ≤
    (if L2 = 0 then 0 else (vs.frame_trail[L2]?.getD 0#32).toNat)
  frame_trail_before_lt : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat → ∀ i,
    i < (vs.frame_trail[L]?.getD 0#32).toNat →
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < L

public theorem BtPre.toTrailInv {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (p : BtPre F_cur h vs) (htrl_len : h.trail_end.toNat ≤ vs.trail.length) :
    Spec.Backtrack.BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail :=
  ⟨p.trail_lits_lt, nodup_map_div2_of_pw htrl_len p.trail_vars_nodup, p.vals_domain,
    p.vals_neg_iff, p.trail_vals_true, p.vals_pos_on_trail, p.vals_lvl_le, p.trail_pos_inv,
    p.frame_trail_lt, p.frame_trail_mono, p.frame_trail_before_lt⟩

public theorem BtPre.of_core {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (c : Spec.Dense.CoreWitnessInv F0 F_cur h vs) : BtPre F_cur h vs :=
  ⟨c.trail_lits_lt, c.trail_vars_nodup, c.vals_domain, c.vals_neg_iff, c.trail_vals_true,
    c.vals_pos_on_trail, c.vals_lvl_le, c.dec_earliest, c.levels_inhabited, c.vals_level0_sound,
    c.trail_pos_inv, c.vals_level0_rsn_none, c.frame_trail_lt, c.frame_trail_mono,
    c.frame_trail_before_lt⟩

public theorem BtPre.of_otfs {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (c : Spec.Learn.LearnOtfsCoreInvW F0 F_cur h vs) : BtPre F_cur h vs :=
  ⟨c.trail_lits_lt, c.trail_vars_nodup, c.vals_domain, c.vals_neg_iff, c.trail_vals_true,
    c.vals_pos_on_trail, c.vals_lvl_le, c.dec_earliest, c.levels_inhabited, c.vals_level0_sound,
    c.trail_pos_inv, c.vals_level0_rsn_none, c.frame_trail_lt, c.frame_trail_mono,
    c.frame_trail_before_lt⟩

public theorem BtPre.of_failedLit {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (c : Spec.Analyze.FailedLitOtfsCoreInvW F0 F_cur h vs) : BtPre F_cur h vs :=
  ⟨c.trail_lits_lt, c.trail_vars_nodup, c.vals_domain, c.vals_neg_iff, c.trail_vals_true,
    c.vals_pos_on_trail, c.vals_lvl_le, c.dec_earliest, c.levels_inhabited, c.vals_level0_sound,
    c.trail_pos_inv, c.vals_level0_rsn_none, c.frame_trail_lt, c.frame_trail_mono,
    c.frame_trail_before_lt⟩

public noncomputable abbrev btHdr := Spec.Backtrack.backtrackHdrSet
public abbrev btVs (vs : ArrVals) (vals' ptgt' pbst' : List (BitVec 8))
    (lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)) : ArrVals :=
  { vs with
    values := vals', phases_target := ptgt', phases_best := pbst', level := lvl',
    reason := rsns', trail := trl', trail_pos := tpos', heap := hp', pos := ps' }

public theorem backtrackHdrSet_fields (h : FullHdr) (ta ba hl un qsi qss te prop cl : BitVec 64) :
    let h' := btHdr h ta ba hl un qsi qss te prop cl
    h'.max_vars = h.max_vars ∧ h'.cur_vars = h.cur_vars ∧ h'.arena_len = h.arena_len ∧
    h'.wlen = h.wlen ∧ h'.dense_mode = h.dense_mode ∧ h'.inconsistent = h.inconsistent ∧
    h'.trail_end = te ∧ h'.cur_level = cl ∧ h'.propagated = prop ∧
    h'.fuel = h.fuel ∧ h'.probing = h.probing ∧ h'.extend_len = h.extend_len ∧
    h'.tmp_len = h.tmp_len ∧ h'.min_clr_len = h.min_clr_len ∧ h.CfgEq h' := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public structure BacktrackTrailXfer (F_cur : List (List Nat)) (h h' : FullHdr)
    (vs vs' : ArrVals) : Prop where
  cur_level_le : h'.cur_level.toNat ≤ h'.trail_end.toNat
  pre : BtPre F_cur h' vs'
  idx_map : ∀ {idx : Nat}, idx < h'.trail_end.toNat →
    ∃ j < h.trail_end.toNat, (vs'.trail[idx]?.getD 0#32).toNat = (vs.trail[j]?.getD 0#32).toNat ∧
      (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ h'.cur_level.toNat ∧
      ∀ m < j, (vs.level[(vs.trail[m]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
        h'.cur_level.toNat →
        ∃ k < idx, (vs'.trail[k]?.getD 0#32).toNat = (vs.trail[m]?.getD 0#32).toNat

public theorem backtrackRaw_trail_xfer {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {target_lvl hl' unass' qsi' qss' te' prop' : BitVec 64}
    {ta' ba' : BitVec 64} {ptgt' pbst' vals8' : List (BitVec 8)}
    {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (h_te_le : h.trail_end.toNat ≤ vs.trail.length) (htgt : target_lvl.toNat < h.cur_level.toNat)
    (h_inv : Spec.Backtrack.BacktrackTrailInv h
      vs.values vs.level vs.trail vs.trail_pos vs.frame_trail)
    (hpre : BtPre F_cur h vs)
    (hraw : Spec.Backtrack.BacktrackRawPost h vs.values vs.level vs.reason vs.trail vs.trail_pos
      vs.frame_trail vs.heap vs.pos target_lvl hl' unass' qsi' qss' te' prop' vals8' lvl' rsns'
      trl' tpos' hp' ps') :
    BacktrackTrailXfer F_cur h (btHdr h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl) vs
      (btVs vs vals8' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps') := by
  have hraw0 := hraw
  rcases hraw0 with ⟨_, _, _, htl, _, _, _, htele, _, _, _, _, _, _, hpost⟩
  obtain ⟨hinv', hte_eq, htrl_eq, hvals_eq, hlvl_kept, hrsn_kept⟩ := hpost h_inv
  obtain ⟨_, hcv_b, _, _, _, _, hte_b, hcl_b, _⟩ :=
    backtrackHdrSet_fields h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
  let hr := Spec.Backtrack.backtrackRawHdrSet h hl' unass' qsi' qss' te' prop' target_lvl
  have hhr_te : hr.trail_end = te' := rfl; have hhr_cv : hr.cur_vars = h.cur_vars := rfl
  have hhr_cl : hr.cur_level = target_lvl := rfl
  have hnd_r := hinv'.trail_vars_nodup; rw [hhr_te] at hnd_r
  let pred := fun l : BitVec 32 =>
    decide ((vs.level[l.toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat)
  have hkept := Proofs.Backtrack.btKeptList_eq_filter h_inv htgt h_te_le
  have hte_flt : te'.toNat = ((vs.trail.take h.trail_end.toNat).filter pred).length := by
    simpa [pred, hkept] using hte_eq
  have hnodup' := pw_of_nodup_map_div2 (by omega) hnd_r
  have htake_nd := nodup_take_of_map_div2 h_inv.trail_vars_nodup
  have h_idx_full : ∀ {idx : Nat}, idx < te'.toNat → ∃ j < h.trail_end.toNat,
      ((vs.trail.take h.trail_end.toNat).filter pred)[idx]? =
        (vs.trail.take h.trail_end.toNat)[j]? ∧
      (trl'[idx]?.getD 0#32).toNat = (vs.trail[j]?.getD 0#32).toNat ∧
      (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat ∧
      ∀ m < j, (vs.level[(vs.trail[m]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
        target_lvl.toNat →
        ∃ k < idx, (trl'[k]?.getD 0#32).toNat = (vs.trail[m]?.getD 0#32).toNat := by
    intro idx hidx; obtain ⟨j, hj_len, heq_f, hpx, hprev⟩ :=
      list_filter_idx_map pred (vs.trail.take h.trail_end.toNat) (hte_flt ▸ hidx)
    have hj_te : j < h.trail_end.toNat := by simp [List.length_take] at hj_len; omega
    have hj_trl : j < vs.trail.length := by omega
    have hx_s : (vs.trail.take h.trail_end.toNat)[j]? = some vs.trail[j] := by
      simp [hj_te, hj_trl]
    have htrl'_eq := htrl_eq idx hidx; rw [hkept] at htrl'_eq
    have heq_f' :
        ((vs.trail.take h.trail_end.toNat).filter pred)[idx]?.getD 0#32 = vs.trail[j] := by
      rw [heq_f, hx_s]; rfl
    have hle_j : (vs.level[vs.trail[j].toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat := by
      have h := hpx _ hx_s; dsimp [pred] at h
      simpa [List.getElem?_eq_getElem hj_trl] using of_decide_eq_true h
    refine ⟨j, hj_te, heq_f,
      by rw [htrl'_eq, congrArg BitVec.toNat heq_f', List.getElem?_eq_getElem hj_trl]; rfl,
      by simpa [List.getElem?_eq_getElem hj_trl] using hle_j, fun m hm hmle => ?_⟩
    have hm_trl : m < vs.trail.length := by omega
    have hy_s : (vs.trail.take h.trail_end.toNat)[m]? = some vs.trail[m] := by
      simp [hm_trl, show m < h.trail_end.toNat by omega]
    obtain ⟨k, hk, hfk⟩ := hprev m hm _ hy_s
      (decide_eq_true (by simpa [List.getElem?_eq_getElem hm_trl] using hmle))
    have htrl'_k := htrl_eq k (hte_flt ▸ Nat.lt_trans hk (by omega)); rw [hkept] at htrl'_k
    have hfk' : ((vs.trail.take h.trail_end.toNat).filter pred)[k]?.getD 0#32 = vs.trail[m] := by
      rw [hfk]; rfl
    exact ⟨k, hk, by
      rw [htrl'_k, congrArg BitVec.toNat hfk', List.getElem?_eq_getElem hm_trl]; rfl⟩
  have h_inhab' : ∀ L, 1 ≤ L → L ≤ target_lvl.toNat →
      ∃ i, i < te'.toNat ∧ (lvl'[(trl'[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = L := by
    intro L h1L hLtgt; obtain ⟨j, hj, hlvj⟩ := hpre.levels_inhabited L h1L (by omega)
    have hj_trl : j < vs.trail.length := by omega
    simp only [List.getElem?_eq_getElem hj_trl, Option.getD_some] at hlvj
    have hpx : pred vs.trail[j] = true := decide_eq_true (by omega)
    obtain ⟨i, hi_f, hei⟩ := list_filter_mem_idx pred (vs.trail.take h.trail_end.toNat) (j := j)
      (by rw [List.length_take, Nat.min_eq_left h_te_le]; exact hj)
      (by simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_eq_getElem hj_trl])
      hpx
    have hi : i < te'.toNat := hte_flt ▸ hi_f
    have htrl'_i := htrl_eq i hi; rw [hkept] at htrl'_i
    have hei' : ((vs.trail.take h.trail_end.toNat).filter pred)[i]?.getD 0#32 = vs.trail[j] := by
      rw [hei]; rfl
    have hlv_eq := hlvl_kept j hj; dsimp at hlv_eq
    rw [List.getElem?_eq_getElem hj_trl, Option.getD_some] at hlv_eq
    simp only [show (vs.level[vs.trail[j].toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat from by
      omega, ↓reduceIte] at hlv_eq
    exact ⟨i, hi, by
      rw [htrl'_i, congrArg BitVec.toNat hei', congrArg BitVec.toNat hlv_eq]; exact hlvj⟩
  have h_cl_le : target_lvl.toNat ≤ te'.toNat := by
    let f : Nat → Nat := fun k => if hk : k < target_lvl.toNat
      then Classical.choose (h_inhab' (k + 1) (by omega) (by omega)) else 0
    have hf : ∀ k (hk : k < target_lvl.toNat), f k < te'.toNat ∧
        (lvl'[(trl'[f k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = k + 1 := fun k hk => by
      dsimp [f]; simp only [hk, ↓reduceDIte]
      exact Classical.choose_spec (h_inhab' (k + 1) (by omega) (by omega))
    exact inj_lt_le target_lvl.toNat te'.toNat f (fun k hk => (hf k hk).1)
      fun k1 k2 hk1 hk2 hfeq => by
        have := (hf k1 hk1).2; rw [hfeq, (hf k2 hk2).2] at this; omega
  refine ⟨hte_b ▸ hcl_b ▸ h_cl_le,
    ⟨hte_b ▸ hcv_b ▸ hhr_te ▸ hhr_cv ▸ hinv'.trail_lits_lt, hte_b ▸ hnodup',
      hcv_b ▸ hhr_cv ▸ hinv'.vals_domain, hcv_b ▸ hhr_cv ▸ hinv'.vals_neg_iff,
      hte_b ▸ hhr_te ▸ hinv'.trail_vals_true,
      hte_b ▸ hcv_b ▸ hhr_te ▸ hhr_cv ▸ hinv'.vals_pos_on_trail,
      hcv_b ▸ hcl_b ▸ hhr_cv ▸ hhr_cl ▸ hinv'.vals_lvl_le,
      ?_, hcl_b ▸ hte_b ▸ h_inhab', ?_,
      hte_b ▸ hhr_te ▸ hinv'.trail_pos_inv, ?_,
      hcl_b ▸ hte_b ▸ hhr_te ▸ hhr_cl ▸ hinv'.frame_trail_lt,
      hcl_b ▸ hhr_cl ▸ hinv'.frame_trail_mono, hcl_b ▸ hhr_cl ▸ hinv'.frame_trail_before_lt⟩,
    fun {idx} hidx => by
      obtain ⟨j, hj, _, h1, h2, h3⟩ := h_idx_full (hte_b ▸ hidx)
      exact ⟨j, hj, h1, hcl_b ▸ h2, fun m hm hmle => h3 m hm (hcl_b ▸ hmle)⟩⟩
  · rw [hte_b]; dsimp only [btVs]; intro i j hi hj hlv_eq hpos_rsn
    obtain ⟨ji, hji_te, heq_i, htri_eq, hli_le, _⟩ := h_idx_full hi
    obtain ⟨jj, hjj_te, heq_j, htrj_eq, hlj_le, _⟩ := h_idx_full hj
    rw [htri_eq, htrj_eq] at hlv_eq; rw [htrj_eq] at hpos_rsn
    have hlvi_eq := hlvl_kept ji hji_te; have hlvj_eq := hlvl_kept jj hjj_te
    have hrsj_eq := hrsn_kept jj hjj_te; dsimp at hlvi_eq hlvj_eq hrsj_eq
    simp only [hli_le, ↓reduceIte] at hlvi_eq; simp only [hlj_le, ↓reduceIte] at hlvj_eq hrsj_eq
    have hlvi_nat := congrArg BitVec.toNat hlvi_eq; have hlvj_nat := congrArg BitVec.toNat hlvj_eq
    have hjj_le_ji := hpre.dec_earliest ji jj hji_te hjj_te
      (by rw [← hlvi_nat, ← hlvj_nat]; exact hlv_eq)
      ⟨by rw [← hlvj_nat]; exact hpos_rsn.1, by rw [← hrsj_eq]; exact hpos_rsn.2⟩
    if hji : j ≤ i then exact hji else
      exfalso
      have := list_filter_strictMono pred (vs.trail.take h.trail_end.toNat) (Nat.lt_of_not_le hji)
        (by omega) (by simp [List.length_take]; omega) (by simp [List.length_take]; omega)
        heq_i heq_j htake_nd
      omega
  · rw [hcv_b]; dsimp only [btVs]; intro l hl hv1 hl0
    have hve := hvals_eq l hl
    have hle_t : (vs.level[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat := by
      by_cases hgt : (vs.level[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat
      · exact hgt
      · simp only [hgt, ↓reduceIte] at hve; rw [hve] at hv1; cases hv1
    simp only [hle_t, ↓reduceIte] at hve
    have hlv := hraw.2.2.2.2.2.2.2.2.2.2.2.2.1 (l / 2) (by omega) hle_t
    exact hpre.vals_level0_sound l hl (hv1.symm.trans hve).symm
      ((congrArg BitVec.toNat hlv).symm.trans hl0)
  · rw [hcv_b]; dsimp only [btVs]; intro l hl hv1 hl0
    have hve := hvals_eq l hl
    have hle_t : (vs.level[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat := by
      by_cases hgt : (vs.level[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat
      · exact hgt
      · simp only [hgt, ↓reduceIte] at hve; rw [hve] at hv1; cases hv1
    simp only [hle_t, ↓reduceIte] at hve
    have hlv := hraw.2.2.2.2.2.2.2.2.2.2.2.2.1 (l / 2) (by omega) hle_t
    have hrs := hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (l / 2) (by omega) hle_t
    rw [hrs]
    exact hpre.vals_level0_rsn_none l hl (hv1.symm.trans hve).symm
      ((congrArg BitVec.toNat hlv).symm.trans hl0)

/-! ## 4b. Shared Header, Array-Length, `Assign`, `Watch`, and `Backtrack` Helpers -/

public theorem clause_backtrackHdr_eq (h : FullHdr)
    (te' prop' cl' unass' ta' ba' hl' qsi' qss' : BitVec 64) :
    Proofs.Clause.backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss' =
      btHdr h ta' ba' hl' unass' qsi' qss' te' prop' cl' := by cases h; rfl
public theorem clause_backtrackHdr_self (h : FullHdr) :
    Proofs.Clause.backtrackHdr h h.trail_end h.propagated h.cur_level h.unassigned
      h.target_assigned h.best_assigned h.heap_len h.q_search_idx h.q_search_stamp = h := by
  cases h; rfl
public theorem clause_assignLvlHdr_eq (h : FullHdr)
    (unass' qsi' qss' qf' ql' hl' : BitVec 64) :
    Proofs.Clause.assignLvlHdr h unass' (h.unflushed + 1#64) qsi' qss' qf' ql' hl' =
      Spec.Backtrack.assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl' := by
  cases h; rfl
public theorem learn_assignLvlHdr_eq (h : FullHdr) (lit : BitVec 32) (fl : List (BitVec 32))
    (alvl : BitVec 32) (unass' : BitVec 64)
    (hun : unass' = if fl[lit.toNat / 2]?.getD 0#32 &&& 1#32 ≠ 0#32 ∧ 0 < h.unassigned.toNat
        then h.unassigned - 1#64 else h.unassigned) :
    Proofs.Learn.assignLvlHdr h alvl unass' = Spec.Backtrack.assignHdrSet h lit fl alvl := by
  subst hun; cases h; rfl
public theorem learn_backtrackHdr_self (h : FullHdr) :
    Proofs.Learn.backtrackHdr h h.trail_end h.propagated h.cur_level h.unassigned
      h.target_assigned h.best_assigned h.heap_len h.q_search_idx h.q_search_stamp = h := by
  cases h; rfl
public theorem learn_backtrackHdr_eq (h : FullHdr)
    (te prop cl unass ta ba hl qsi qss : BitVec 64) :
    Proofs.Learn.backtrackHdr h te prop cl unass ta ba hl qsi qss =
      btHdr h ta ba hl unass qsi qss te prop cl := by cases h; rfl

public theorem arenaClausesInv_of_hdr_eq {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar : List (BitVec 32)} (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (ha : Spec.Reduce.ArenaClausesInv F_cur h ar) : Spec.Reduce.ArenaClausesInv F_cur h' ar :=
  arenaClausesInv_dense_to_reduce (hcv ▸ hal ▸ arenaClausesInv_reduce_to_dense ha)
public theorem arenaVarsNodup_of_hdr_eq {h h' : FullHdr} {ar : List (BitVec 32)}
    (hal : h'.arena_len = h.arena_len) (hnd : Spec.Reduce.ArenaVarsNodup h ar) :
    Spec.Reduce.ArenaVarsNodup h' ar :=
  arenaVarsNodup_dense_to_reduce (hal ▸ arenaVarsNodup_reduce_to_dense hnd)
public theorem sparseWatchesInv_of_hdr_eq {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar wvec wstk : List (BitVec 32)} (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hwl : h'.wlen = h.wlen) (hoom : h'.oom = h.oom)
    (hw : Spec.Reduce.SparseWatchesInv F_cur h ar wvec wstk) :
    Spec.Reduce.SparseWatchesInv F_cur h' ar wvec wstk :=
  watchesInv_to_sparse (hcv ▸ hal ▸ hwl ▸ sparseWatchesInv_to_dense hw)
    (fun r hr => hw.srch_ok r (by rw [arenaClauseRefs_reduce_eq, ← hal]; exact hr))
    (fun l hl => by
      have h0 := hw.large_pairs_ok l (hcv ▸ hl)
      rwa [arenaClauseRefs_reduce_eq, ← hal, ← hcv, ← hoom] at h0)

private theorem backtrackVs_unowned_eq (vs : ArrVals) (vals' ptgt' pbst' : List (BitVec 8))
    (lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)) (a : ArrayFieldTag) (ha : ¬ a ∈ btStdArrs) :
    (btVs vs vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps').get a = vs.get a := by
  cases a <;> first | rfl | exact absurd (by decide) ha

public theorem backtrackArrLens_build {h' : FullHdr} {vs' : ArrVals} {as : List ArrayFieldTag}
    (hsub : ∀ a ∈ as, a ∈ btStdArrs)
    (h1 : vs'.values.length = 2 * h'.max_vars.toNat) (h2 : vs'.flags.length = h'.max_vars.toNat)
    (h3 : vs'.level.length = h'.max_vars.toNat) (h4 : vs'.reason.length = h'.max_vars.toNat)
    (h5 : vs'.trail.length = h'.max_vars.toNat) (h6 : vs'.trail_pos.length = h'.max_vars.toNat)
    (h7 : vs'.frame_trail.length = h'.max_vars.toNat + 1)
    (h8 : vs'.phases_target.length = h'.max_vars.toNat)
    (h9 : vs'.phases_best.length = h'.max_vars.toNat)
    (h10 : vs'.heap.length = h'.max_vars.toNat) (h11 : vs'.pos.length = h'.max_vars.toNat)
    (h12 : vs'.q_stamp.length = h'.max_vars.toNat) (h13 : vs'.score.length = h'.max_vars.toNat) :
    Spec.Dense.ArrLensOk h' as vs' := by
  intro a ha; rcases (by decide : ∀ x, x ∈ btStdArrs → x = .values ∨ x = .flags ∨ x = .level ∨
    x = .reason ∨ x = .trail ∨ x = .trail_pos ∨ x = .frame_trail ∨ x = .phases_target ∨
    x = .phases_best ∨ x = .heap ∨ x = .pos ∨ x = .q_stamp ∨ x = .score) a (hsub a ha) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

public theorem backtrackOk_of_dense {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {tgt : BitVec 64} (hperm : as.Perm btStdArrs) (hlen : Spec.Dense.ArrLensOk h as vs)
    (hmv : h.max_vars.toNat < 2 * dimacsBound) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hte : h.trail_end.toNat ≤ h.cur_vars.toNat) (hcl : h.cur_level.toNat ≤ h.trail_end.toNat) :
    Spec.Backtrack.BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags
      vs.level vs.reason vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos
      vs.score tgt := by
  have g := fun a ha => hlen a (hperm.symm.mem_iff.mp ha)
  exact ⟨hcv, by rw [dimacsBound_val] at hmv; omega, hte,
    fun hlt => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt hcl) (Nat.le_trans hte hcv),
    (g .values (by decide)) ▸ Nat.mul_le_mul_left 2 hcv, (g .phases_target (by decide)) ▸ hcv,
    (g .phases_best (by decide)) ▸ hcv, (g .flags (by decide)) ▸ hcv, (g .level (by decide)) ▸ hcv,
    (g .reason (by decide)) ▸ hcv, (g .trail (by decide)) ▸ hcv, (g .trail_pos (by decide)) ▸ hcv,
    (g .q_stamp (by decide)) ▸ hcv, Nat.le_of_eq (g .frame_trail (by decide)).symm,
    (g .heap (by decide)) ▸ hcv, (g .pos (by decide)) ▸ hcv, (g .score (by decide)) ▸ hcv⟩

public theorem div2_xor_one (n : Nat) : (n ^^^ 1) / 2 = n / 2 := by
  rw [← Nat.shiftRight_eq_div_pow n 1, ← Nat.shiftRight_eq_div_pow (n ^^^ 1) 1]
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
  have h1 : Nat.testBit 1 (1 + i) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
  simp [h1]

public theorem assignArrLens_of_dense {h : FullHdr} {arrs : List ArrayFieldTag} {vs : ArrVals}
    (hlen : Spec.Dense.ArrLensOk h arrs vs) (hsub : ∀ a, a ∈ assignStdArrs → a ∈ arrs) :
    vs.values.length = 2 * h.max_vars.toNat ∧ vs.phases.length = h.max_vars.toNat ∧
    vs.flags.length = h.max_vars.toNat ∧ vs.level.length = h.max_vars.toNat ∧
    vs.reason.length = h.max_vars.toNat ∧ vs.trail.length = h.max_vars.toNat ∧
    vs.trail_pos.length = h.max_vars.toNat :=
  ⟨hlen .values (hsub _ (by decide)), hlen .phases (hsub _ (by decide)),
    hlen .flags (hsub _ (by decide)), hlen .level (hsub _ (by decide)),
    hlen .reason (hsub _ (by decide)), hlen .trail (hsub _ (by decide)),
    hlen .trail_pos (hsub _ (by decide))⟩

public abbrev assignVs (h : FullHdr) (vs : ArrVals) (lit rsn alvl : BitVec 32) : ArrVals :=
  let v := lit.toNat / 2
  { vs with
    values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 255#8,
    phases := if h.probing = 0#64
      then vs.phases.set v (if lit &&& 1#32 ≠ 0#32 then 255#8 else 1#8) else vs.phases,
    flags := if alvl = 0#32 then vs.flags.set v (vs.flags[v]?.getD 0#32 &&& ~~~1#32) else vs.flags,
    level := vs.level.set v alvl,
    reason := vs.reason.set v (if alvl = 0#32 then 4294967295#32 else rsn),
    trail := vs.trail.set h.trail_end.toNat lit,
    trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat) }

public theorem assignAtLevel_core {hp : BitVec 64} {lit rsn alvl : BitVec 32}
    {m : Mem 64} {Q : Tup Val [] → Mem 64 → Prop} {X : XPost} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {arrs : List ArrayFieldTag} (hperm : arrs.Perm assignStdArrs)
    (hal : alvl ≠ 0#32)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmv : h.max_vars.toNat < 2 * dimacsBound)
    (hval_l : 2 * h.cur_vars.toNat ≤ vs.values.length) (hph_l : h.cur_vars.toNat ≤ vs.phases.length)
    (hfl_l : h.cur_vars.toNat ≤ vs.flags.length) (hlv_l : h.cur_vars.toNat ≤ vs.level.length)
    (hrs_l : h.cur_vars.toNat ≤ vs.reason.length) (htp_l : h.cur_vars.toNat ≤ vs.trail_pos.length)
    (htr_l : h.max_vars.toNat ≤ vs.trail.length) (hlit : lit.toNat / 2 < h.cur_vars.toNat)
    (hte : h.trail_end.toNat < h.max_vars.toNat) (h0 : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hm : (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m)
    (hcont : ∀ m', let h' := Spec.Backtrack.assignHdrSet h lit vs.flags alvl
      (Eq (h'.At hp) ⋆ ArrSet h' arrs (assignVs h vs lit rsn alvl) ⋆ R) m' → Q () m') :
    Spec.Backtrack.assignAtLevelSpec (hp, lit, rsn, alvl, ()) m Q X := by
  have hmv' : h.max_vars.toNat < 2 ^ 31 := by rw [dimacsBound_val] at hmv; omega
  have hnot : ¬ (h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8) :=
    not_or.mpr ⟨Nat.not_le.mpr hlit, not_or.mpr ⟨Nat.not_le.mpr hte, fun hc => hc h0⟩⟩
  refine ⟨h, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos, R,
    ⟨hcv, hmv', hval_l, hph_l, hfl_l, hlv_l, hrs_l, htp_l, htr_l⟩, ?_⟩
  simp only [hnot, hal, ne_eq, not_false_eq_true, or_true, ↓reduceIte]
  refine ⟨by rw [← assignArrs_mem_iff hp h vs, ← ArrSet.perm hperm]; exact hm, fun m' hm' => ?_⟩
  dsimp [Spec.Backtrack.assignPostMem] at hm'
  let h' := Spec.Backtrack.assignHdrSet h lit vs.flags alvl; let vs' := assignVs h vs lit rsn alvl
  change (Spec.Backtrack.AssignMem hp h' vs'.values vs'.phases vs'.flags vs'.level
    vs'.reason vs'.trail vs'.trail_pos ⋆ R) m' at hm'
  rw [← assignArrs_mem_iff hp h' vs', ← ArrSet.perm hperm] at hm'; exact hcont m' hm'

public theorem assignAtLevel_lvl0_core {hp : BitVec 64} {lit rsn alvl : BitVec 32}
    {m : Mem 64} {Q : Tup Val [] → Mem 64 → Prop} {X : XPost} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {arrs : List ArrayFieldTag} (hperm : arrs.Perm assignDeactStdArrs)
    (hal : alvl = 0#32)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmv : h.max_vars.toNat < 2 * dimacsBound)
    (hval_l : 2 * h.cur_vars.toNat ≤ vs.values.length) (hph_l : h.cur_vars.toNat ≤ vs.phases.length)
    (hfl_l : h.cur_vars.toNat ≤ vs.flags.length) (hlv_l : h.cur_vars.toNat ≤ vs.level.length)
    (hrs_l : h.cur_vars.toNat ≤ vs.reason.length) (htp_l : h.cur_vars.toNat ≤ vs.trail_pos.length)
    (htr_l : h.max_vars.toNat ≤ vs.trail.length)
    (hqp_l : h.cur_vars.toNat ≤ vs.q_prev.length) (hqn_l : h.cur_vars.toNat ≤ vs.q_next.length)
    (hqs_l : h.cur_vars.toNat ≤ vs.q_stamp.length) (hhp_l : h.cur_vars.toNat ≤ vs.heap.length)
    (hps_l : h.cur_vars.toNat ≤ vs.pos.length) (hsc_l : h.cur_vars.toNat ≤ vs.score.length)
    (hlit : lit.toNat / 2 < h.cur_vars.toNat)
    (hte : h.trail_end.toNat < h.max_vars.toNat) (h0 : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hm : (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m)
    (hcont : ∀ unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m',
      let h' := Spec.Backtrack.assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl'
      let vs' : ArrVals :=
        { vs with
          values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
          phases := if h.probing = 0#64
            then vs.phases.set (lit.toNat / 2) (if lit &&& 1#32 ≠ 0#32 then 255#8 else 1#8)
            else vs.phases
          flags := fl', level := vs.level.set (lit.toNat / 2) 0#32
          reason := vs.reason.set (lit.toNat / 2) 4294967295#32
          trail := vs.trail.set h.trail_end.toNat lit
          trail_pos := vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
          q_prev := qp', q_next := qn', heap := hp', pos := ps' }
      fl'.length = vs.flags.length → qp'.length = vs.q_prev.length →
      qn'.length = vs.q_next.length → hp'.length = vs.heap.length → ps'.length = vs.pos.length →
      (Eq (h'.At hp) ⋆ ArrSet h' arrs vs' ⋆ R) m' → Q () m') :
    Spec.Backtrack.assignAtLevelSpec (hp, lit, rsn, alvl, ()) m Q X := by
  have hmv' : h.max_vars.toNat < 2 ^ 31 := by rw [dimacsBound_val] at hmv; omega
  have hnot : ¬ (h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ alvl ≠ 0#32) :=
    not_or.mpr ⟨Nat.not_le.mpr hlit, not_or.mpr ⟨Nat.not_le.mpr hte,
      not_or.mpr ⟨fun hc => hc h0, fun hc => hc hal⟩⟩⟩
  refine ⟨h, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos, R,
    ⟨hcv, hmv', hval_l, hph_l, hfl_l, hlv_l, hrs_l, htp_l, htr_l⟩, ?_⟩
  simp only [hnot, ↓reduceIte]
  refine ⟨vs.q_prev, vs.q_next, vs.q_stamp, vs.heap, vs.pos, vs.score,
    ⟨hqp_l, hqn_l, hqs_l, hhp_l, hps_l, hsc_l⟩, ?_, ?_⟩
  · have hm0 : ((Eq (h.At hp) ⋆ ArrSet h arrs vs) ⋆ R) m := by
      simpa only [sep_assoc] using hm
    rw [assignDeactArrs_mem_iff hp h vs hperm] at hm0
    simpa only [sep_assoc] using hm0
  · intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m' hfl' hqp' hqn' hhp' hps' hm'
    dsimp only [Spec.Backtrack.assignPostLvl0Mem] at hm'
    let h' := Spec.Backtrack.assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl'
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        phases := if h.probing = 0#64
          then vs.phases.set (lit.toNat / 2) (if lit &&& 1#32 ≠ 0#32 then 255#8 else 1#8)
          else vs.phases
        flags := fl', level := vs.level.set (lit.toNat / 2) 0#32
        reason := vs.reason.set (lit.toNat / 2) 4294967295#32
        trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
        q_prev := qp', q_next := qn', heap := hp', pos := ps' }
    have hm'' : ((Spec.Backtrack.AssignMem hp h' vs'.values vs'.phases vs'.flags vs'.level
        vs'.reason vs'.trail vs'.trail_pos ⋆ Spec.Backtrack.AssignDeactExtraMem h' vs'.q_prev
        vs'.q_next vs'.q_stamp vs'.heap vs'.pos vs'.score) ⋆ R) m' := by
      simpa only [h', vs', sep_assoc, show (0xFF#8 : BitVec 8) = 255#8 from rfl,
        show (0xFFFFFFFF#32 : BitVec 32) = 4294967295#32 from rfl] using hm'
    rw [← assignDeactArrs_mem_iff hp h' vs' hperm] at hm''
    have hm''' : (Eq (h'.At hp) ⋆ ArrSet h' arrs vs' ⋆ R) m' := by
      simpa only [sep_assoc] using hm''
    exact hcont unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m'
      hfl' hqp' hqn' hhp' hps' hm'''

public abbrev WatchSliceEq (wvec wstk wvec' wstk' : List (BitVec 32)) (l : Nat) : Prop :=
  Spec.Dense.watchSize wvec' l = Spec.Dense.watchSize wvec l ∧
  ∀ k, k < Spec.Dense.watchSize wvec l →
    wstk'[Spec.Dense.watchOff wvec' l + k]? = wstk[Spec.Dense.watchOff wvec l + k]?

private theorem watchPushArrs_congr {h' : FullHdr} {vs : ArrVals} {arrs : List ArrayFieldTag}
    (harr : arrs = Spec.Watch.watchPushArrs) (wvec' wstk' wsort' : List (BitVec 32)) :
    ArrSet h' arrs (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') =
    ArrSet h' arrs { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } :=
  ArrSet.congr_vals (h := h') (as := arrs) fun a ha => by
    subst harr; rcases (by decide : ∀ x, x ∈ Spec.Watch.watchPushArrs →
      x = .watch_vec ∨ x = .watch_stk ∨ x = .wsort) a ha with rfl | rfl | rfl <;> rfl

public theorem pushWatch_core {hp : BitVec 64} {lit w0 w1 cnt : BitVec 32}
    {m : Mem 64} {Q : Tup Val [Ty.bool] → Mem 64 → Prop} {X : XPost} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {arrs : List ArrayFieldTag} (harr : arrs = Spec.Watch.watchPushArrs)
    (hmv : h.max_vars.toNat < 2 * dimacsBound) (hwc : h.wcap.toNat < 2 * dimacsBound)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hwl : h.wlen.toNat ≤ h.wcap.toNat)
    (hwv : vs.watch_vec.length = 4 * h.max_vars.toNat) (hws : vs.watch_stk.length = h.wcap.toNat)
    (hwo : vs.wsort.length = 2 * h.max_vars.toNat)
    (hlay : Spec.Dense.WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hc1 : cnt.toNat = 1 → w0 ≠ 4294967295#32)
    (hc2 : cnt.toNat = 2 → w0 ≠ 4294967295#32 ∧ w1 ≠ 4294967295#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m)
    (hcont : ∀ ok wvec' wstk' wsort' wlen' wu' m',
      let h' := Spec.Watch.pushWatchHdr h wlen' wu'
      let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
      wlen'.toNat ≤ h.wcap.toNat → wvec'.length = 4 * h.max_vars.toNat →
      wstk'.length = h.wcap.toNat → wsort'.length = 2 * h.max_vars.toNat →
      Spec.Dense.WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (∀ l, l < 2 * h.cur_vars.toNat → l ≠ lit.toNat →
        WatchSliceEq vs.watch_vec vs.watch_stk wvec' wstk' l) →
      (ok = true → lit.toNat < 2 * h.cur_vars.toNat ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2) ∧
        Spec.Dense.watchSize wvec' lit.toNat =
          Spec.Dense.watchSize vs.watch_vec lit.toNat + cnt.toNat ∧
        (∀ k, k < Spec.Dense.watchSize vs.watch_vec lit.toNat →
          wstk'[Spec.Dense.watchOff wvec' lit.toNat + k]? =
            vs.watch_stk[Spec.Dense.watchOff vs.watch_vec lit.toNat + k]?) ∧
        wstk'[Spec.Dense.watchOff wvec' lit.toNat +
          Spec.Dense.watchSize vs.watch_vec lit.toNat]? = some w0 ∧
        (cnt.toNat = 2 → wstk'[Spec.Dense.watchOff wvec' lit.toNat +
          Spec.Dense.watchSize vs.watch_vec lit.toNat + 1]? = some w1)) →
      (ok = false → lit.toNat < 2 * h.cur_vars.toNat →
        WatchSliceEq vs.watch_vec vs.watch_stk wvec' wstk' lit.toNat) →
      (Eq (h'.At hp) ⋆ ArrSet h' arrs vs' ⋆ R) m' → Q (ok, ()) m') :
    Spec.Watch.pushWatchSpec (hp, lit, w0, w1, cnt, ()) m Q X := by
  refine ⟨h, vs, R, ⟨hmv, hwc, hcv, hwl⟩,
    (by intro a ha; cases a <;>
      first | exact hwv | exact hws | exact hwo | exact absurd ha (by decide)),
    hlay, hc1, hc2, harr ▸ hm, ?_⟩
  intro ok wvec' wstk' wsort' wlen' wu' m' h' vs' hwb' hlen' hlay' hoth hok1 hok0 hmem'
  dsimp only [h', vs'] at hwb' hlen' hlay' hmem'
  rw [← harr, watchPushArrs_congr harr] at hmem'
  exact hcont ok wvec' wstk' wsort' wlen' wu' m' hwb'.wlen_le (hlen' .watch_vec (by decide))
    (hlen' .watch_stk (by decide)) (hlen' .wsort (by decide)) hlay' hoth hok1
    (fun hf hl => (hok0 hf).1 hl) hmem'

public theorem defrag_core {hp : BitVec 64} {m : Mem 64} {Q : Tup Val [] → Mem 64 → Prop}
    {X : XPost} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {arrs : List ArrayFieldTag}
    (harr : arrs = Spec.Watch.watchPushArrs)
    (hmv : h.max_vars.toNat < 2 * dimacsBound) (hwc : h.wcap.toNat < 2 * dimacsBound)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hwl : h.wlen.toNat ≤ h.wcap.toNat)
    (hwv : vs.watch_vec.length = 4 * h.max_vars.toNat) (hws : vs.watch_stk.length = h.wcap.toNat)
    (hwo : vs.wsort.length = 2 * h.max_vars.toNat)
    (hlay : Spec.Dense.WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hm : (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m)
    (hcont : ∀ wlen' wvec' wstk' wsort' m',
      let h' := Spec.Watch.defragHdr h wlen'
      let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
      wlen'.toNat ≤ h.wcap.toNat → (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
      wvec'.length = 4 * h.max_vars.toNat → wstk'.length = h.wcap.toNat →
      wsort'.length = 2 * h.max_vars.toNat →
      Spec.Dense.WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (∀ l, l < 2 * h.cur_vars.toNat → WatchSliceEq vs.watch_vec vs.watch_stk wvec' wstk' l) →
      (Eq (h'.At hp) ⋆ ArrSet h' arrs vs' ⋆ R) m' → Q () m') :
    Spec.Watch.defragVectorsSpec (hp, ()) m Q X := by
  refine ⟨h, vs, R, ⟨hmv, hwc, hcv, hwl⟩,
    (by intro a ha; cases a <;>
      first | exact hwv | exact hws | exact hwo | exact absurd ha (by decide)),
    hlay, harr ▸ hm, ?_⟩
  intro wvec' wstk' wsort' wlen' m' h' vs' hwb' hlen' hlay' hw1 hpres hmem'
  dsimp only [h', vs'] at hwb' hlen' hlay' hmem'
  rw [← harr, watchPushArrs_congr harr] at hmem'
  exact hcont wlen' wvec' wstk' wsort' m' hwb'.wlen_le hw1 (hlen' .watch_vec (by decide))
    (hlen' .watch_stk (by decide)) (hlen' .wsort (by decide)) hlay' hpres hmem'

public abbrev ReduceRsnInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (below : Bool) : Prop :=
  ∀ idx, idx < h.trail_end.toNat →
    let p := (vs.trail[idx]?.getD 0#32).toNat; let rsn := vs.reason[p / 2]?.getD 4294967295#32
    (if below then (vs.level[p / 2]?.getD 0#32).toNat < h.cur_level.toNat else True) →
    rsn ≠ 4294967295#32 →
    if rsn &&& 2147483648#32 ≠ 0#32 then
      let ot := (rsn &&& 2147483647#32).toNat
      ot < 2 * h.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ m, m < idx ∧ (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat)
    else rsn.toNat ∈ Spec.Reduce.arenaClauseRefs h vs.arena ∧
      Spec.Reduce.arenaClauseGarb vs.arena rsn.toNat = false ∧
      ∀ q, q ∈ Spec.Reduce.arenaClauseLits vs.arena rsn.toNat →
        q = p ∨
        ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
        ∃ m, m < idx ∧
          (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
          (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat

public abbrev ReduceRsnMem (h : FullHdr) (vs : ArrVals) (below : Bool) : Prop :=
  ∀ idx, idx < h.trail_end.toNat →
    let p := (vs.trail[idx]?.getD 0#32).toNat; let rsn := vs.reason[p / 2]?.getD 4294967295#32
    (if below then (vs.level[p / 2]?.getD 0#32).toNat < h.cur_level.toNat else True) →
    rsn ≠ 4294967295#32 → rsn &&& 2147483648#32 = 0#32 →
    p ∈ Spec.Reduce.arenaClauseLits vs.arena rsn.toNat

public theorem backtrack_reduce_reasons_xfer {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {target_lvl ta' ba' hl' unass' qsi' qss' te' prop' : BitVec 64}
    {ptgt' pbst' vals8' : List (BitVec 8)} {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hx : BacktrackTrailXfer F_cur h
      (btHdr h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl) vs
      (btVs vs vals8' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps'))
    (hraw : Spec.Backtrack.BacktrackRawPost h vs.values vs.level vs.reason vs.trail vs.trail_pos
      vs.frame_trail vs.heap vs.pos target_lvl hl' unass' qsi' qss' te' prop' vals8' lvl' rsns'
      trl' tpos' hp' ps')
    (hinv : Spec.Backtrack.BacktrackTrailInv h
      vs.values vs.level vs.trail vs.trail_pos vs.frame_trail)
    (hlt : target_lvl.toNat < h.cur_level.toNat)
    (harena : Spec.Reduce.ArenaClausesInv F_cur h vs.arena)
    (hri : ReduceRsnInv F_cur h vs true) (hrm : ReduceRsnMem h vs true) :
    let h' := btHdr h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
    let vs' := btVs vs vals8' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps'
    ReduceRsnInv F_cur h' vs' false ∧ ReduceRsnMem h' vs' false := by
  let h' := btHdr h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
  let vs' := btVs vs vals8' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps'
  obtain ⟨_, hcv, hal, _, _, _, _, hcl, _⟩ :=
    backtrackHdrSet_fields h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h_lv_kept, _, hpost⟩ := hraw
  obtain ⟨_, _, _, hvals_eq, hlvl_trl, hrsn_trl⟩ := hpost hinv
  have htr_eq : ∀ {j : Nat}, j < h.trail_end.toNat →
      (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ h'.cur_level.toNat →
      vs'.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32 =
        vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32 ∧
      vs'.reason[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 4294967295#32 =
        vs.reason[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 4294967295#32 := fun {j} hj hle => by
    have hl := hlvl_trl j hj; have hr := hrsn_trl j hj
    dsimp at hl hr; simp only [show _ ≤ target_lvl.toNat from hcl ▸ hle, ↓reduceIte] at hl hr
    exact ⟨hl, hr⟩
  have xfer_lvl0_false : ∀ {q : Nat}, q < 2 * h.cur_vars.toNat →
      (vs.level[q / 2]?.getD 0#32).toNat = 0 → vs.values[q]?.getD 0#8 = 0xFF#8 →
      (vs'.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs'.values[q]?.getD 0#8 = 0xFF#8 :=
    fun {q} hq hql hqv => by
      have hql' := h_lv_kept (q / 2) (Nat.div_lt_of_lt_mul hq) (by rw [hql]; exact Nat.zero_le _)
      have hqv' := hvals_eq q hq
      simp only [hql, Nat.zero_le, ↓reduceIte] at hqv'
      exact ⟨by dsimp [vs']; rw [hql', hql], by dsimp [vs']; rw [hqv', hqv]⟩
  have hrefs : Spec.Reduce.arenaClauseRefs h' vs'.arena =
      Spec.Reduce.arenaClauseRefs h vs.arena := by
    rw [show vs'.arena = vs.arena from rfl, arenaClauseRefs_reduce_eq,
      arenaClauseRefs_reduce_eq, hal]
  refine ⟨fun idx hidx _ hne => ?_, fun idx hidx _ hne hbit => ?_⟩
  · obtain ⟨j, hj, hp_eq, hle_j, hprev⟩ := hx.idx_map hidx; obtain ⟨hlvj, hrsj⟩ := htr_eq hj hle_j
    have hrs_eq : vs'.reason[(vs'.trail[idx]?.getD 0#32).toNat / 2]?.getD 4294967295#32 =
        vs.reason[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 4294967295#32 := hp_eq ▸ hrsj
    have hold := hri j hj (hcl ▸ hle_j |> fun h => Nat.lt_of_le_of_lt h hlt) (hrs_eq ▸ hne)
    dsimp only at hold ⊢; rw [← hrs_eq, ← hp_eq] at hold
    have xfer_ant : ∀ m, m < j →
        (vs.level[(vs.trail[m]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
          (vs.level[(vs'.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
        ∃ k < idx, (vs'.trail[k]?.getD 0#32).toNat = (vs.trail[m]?.getD 0#32).toNat ∧
          (vs'.level[(vs.trail[m]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
            (vs'.level[(vs'.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
      intro m hm hmle; have hle_m' := Nat.le_trans hmle (hp_eq ▸ hle_j)
      have hml := h_lv_kept ((vs.trail[m]?.getD 0#32).toNat / 2)
        (Nat.div_lt_of_lt_mul (hinv.trail_lits_lt m (Nat.lt_trans hm hj))) (hcl ▸ hle_m')
      obtain ⟨k, hk, htk⟩ := hprev m hm hle_m'
      exact ⟨k, hk, htk, by rw [hp_eq, hlvj]; dsimp [vs']; rw [hml, ← hp_eq]; exact hmle⟩
    split
    · rename_i hb; split at hold
      · rcases hold with ⟨hot, hent, ⟨hotl, hotv⟩ | ⟨m, hm, htm, hmlv⟩⟩
        · exact ⟨hcv ▸ hot, hent, Or.inl (xfer_lvl0_false hot hotl hotv)⟩
        · obtain ⟨k, hk, htk, hklv⟩ := xfer_ant m hm (by simpa [div2_xor_one, htm] using hmlv)
          exact
            ⟨hcv ▸ hot, hent,
            Or.inr ⟨k, hk, htk.trans htm, by simpa [div2_xor_one, htm] using hklv⟩⟩
      · exact absurd hb (by assumption)
    · rename_i hb; split at hold
      · exact absurd (by assumption) hb
      · rcases hold with ⟨href, hgarb, hqs⟩; refine ⟨hrefs ▸ href, hgarb, fun q hq => ?_⟩
        rcases hqs q hq with rfl | ⟨hql, hqv⟩ | ⟨m, hm, htm, hmlv⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (xfer_lvl0_false (harena.lits_lt _ href hgarb q hq) hql hqv))
        · obtain ⟨k, hk, htk, hklv⟩ := xfer_ant m hm (by simpa [div2_xor_one, htm] using hmlv)
          exact Or.inr (Or.inr ⟨k, hk, htk.trans htm, by simpa [div2_xor_one, htm] using hklv⟩)
  · obtain ⟨j, hj, hp_eq, hle_j, _⟩ := hx.idx_map hidx; obtain ⟨_, hrsj⟩ := htr_eq hj hle_j
    have hrs_eq : vs'.reason[(vs'.trail[idx]?.getD 0#32).toNat / 2]?.getD 4294967295#32 =
        vs.reason[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 4294967295#32 := hp_eq ▸ hrsj
    dsimp only at *; rw [hp_eq, hrsj]
    exact hrm j hj (hcl ▸ hle_j |> fun h => Nat.lt_of_le_of_lt h hlt) (hrs_eq ▸ hne) (hrs_eq ▸ hbit)

public theorem bt_else_core {F_cur : List (List Nat)} {hp tgt : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {as : List ArrayFieldTag} {R : Mem 64 → Prop} {Q : Prop}
    {ta' ba' hl' unass' qsi' qss' te' prop' : BitVec 64} {vals' ptgt' pbst' : List (BitVec 8)}
    {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)} {m' : Mem 64}
    (hperm : as.Perm btStdArrs) (hlen : Spec.Dense.ArrLensOk h as vs)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hte : h.trail_end.toNat ≤ h.cur_vars.toNat)
    (htgt : tgt.toNat < h.cur_level.toNat) (hpre : BtPre F_cur h vs)
    (hptl : ptgt'.length = vs.phases_target.length) (hpbl : pbst'.length = vs.phases_best.length)
    (hraw : Spec.Backtrack.BacktrackRawPost h vs.values vs.level vs.reason vs.trail vs.trail_pos
      vs.frame_trail vs.heap vs.pos tgt hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl'
      tpos' hp' ps')
    (hm' : (Spec.Backtrack.BacktrackMem hp (btHdr h ta' ba' hl' unass' qsi' qss' te' prop' tgt)
      vals' ptgt' pbst' vs.flags lvl' rsns' trl' tpos' vs.q_stamp vs.frame_trail hp' ps'
      vs.score ⋆ R)
      m')
    (hcont :
      let h' := btHdr h ta' ba' hl' unass' qsi' qss' te' prop' tgt
      let vs' := btVs vs vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps'
      Spec.Backtrack.BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail →
      BacktrackTrailXfer F_cur h h' vs vs' → Spec.Dense.ArrLensOk h' as vs' →
      (∀ a, ¬ a ∈ as → vs'.get a = vs.get a) →
      te'.toNat ≤ h.trail_end.toNat → prop'.toNat ≤ te'.toNat →
      (∀ l, l < 2 * h.cur_vars.toNat → vs'.values[l]?.getD 0#8 =
        if (vs.level[l / 2]?.getD 0#32).toNat ≤ tgt.toNat
          then vs.values[l]?.getD 0#8 else 0#8) →
      (∀ i, i < h.trail_end.toNat → let v := (vs.trail[i]?.getD 0#32).toNat / 2
        vs'.level[v]?.getD 0#32 = if (vs.level[v]?.getD 0#32).toNat ≤ tgt.toNat
          then vs.level[v]?.getD 0#32 else 0#32) →
      (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' → Q) : Q := by
  let h' := btHdr h ta' ba' hl' unass' qsi' qss' te' prop' tgt
  let vs' := btVs vs vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps'
  obtain ⟨hmv2, _⟩ := backtrackHdrSet_fields h ta' ba' hl' unass' qsi' qss' te' prop' tgt
  have gl : ∀ a, a ∈ btStdArrs → (vs.get a).length = Spec.Dense.expectedArrLen h a :=
    fun a ha => hlen a (hperm.symm.mem_iff.mp ha)
  have hte_tr : h.trail_end.toNat ≤ vs.trail.length :=
    (gl .trail (by decide)).symm ▸ Nat.le_trans hte hcv
  have hinv := hpre.toTrailInv hte_tr
  have hx := backtrackRaw_trail_xfer (ta' := ta') (ba' := ba') (ptgt' := ptgt') (pbst' := pbst')
    hte_tr htgt hinv hpre hraw
  rcases hraw with ⟨hvl, hll, hrl, htl, htpl, hhpl, hpsl, htele, hprople, _, _, _, _, _, hpost⟩
  obtain ⟨_, _, _, hvals_eq, hlvl_eq, _⟩ := hpost hinv
  have hlen' : Spec.Dense.ArrLensOk h' as vs' :=
    backtrackArrLens_build (fun _ ha => hperm.mem_iff.mp ha)
    (hmv2.symm ▸ hvl.trans (gl .values (by decide))) (hmv2.symm ▸ gl .flags (by decide))
    (hmv2.symm ▸ hll.trans (gl .level (by decide))) (hmv2.symm ▸ hrl.trans (gl .reason (by decide)))
    (hmv2.symm ▸ htl.trans (gl .trail (by decide)))
    (hmv2.symm ▸ htpl.trans (gl .trail_pos (by decide)))
    (hmv2.symm ▸ gl .frame_trail (by decide))
    (hmv2.symm ▸ hptl.trans (gl .phases_target (by decide)))
    (hmv2.symm ▸ hpbl.trans (gl .phases_best (by decide)))
    (hmv2.symm ▸ hhpl.trans (gl .heap (by decide)))
    (hmv2.symm ▸ hpsl.trans (gl .pos (by decide))) (hmv2.symm ▸ gl .q_stamp (by decide))
    (hmv2.symm ▸ gl .score (by decide))
  have hm'' : (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' := by
    rw [backtrackArrs_mem_iff hp h' vs' hperm]; exact hm'
  exact hcont hinv hx hlen' (fun a ha => backtrackVs_unowned_eq vs vals' ptgt' pbst' lvl' rsns'
    trl' tpos' hp' ps' a (fun hm => ha (hperm.mem_iff.mpr hm)))
    htele hprople hvals_eq hlvl_eq hm''


/-! ## 4d. Shared `Analyze` / `Decide` / `Restart` Helpers -/

public abbrev toBumpArrs (vs : ArrVals) : Spec.Bump.BumpArrs :=
  ⟨vs.values, vs.mark, vs.flags, vs.level, vs.reason, vs.tmp_lits, vs.repr, vs.arena, vs.heap,
    vs.pos, vs.q_prev, vs.q_next, vs.q_stamp, vs.wsort, vs.work_stk1, vs.score, vs.scratch_buf⟩

public theorem bumpCore_to_analyze {h h' : FullHdr}
    (hb : Spec.Bump.bumpCoreHdrExceptMcl h' = Spec.Bump.bumpCoreHdrExceptMcl h) :
    Spec.Analyze.coreHdrExceptMcl h' = Spec.Analyze.coreHdrExceptMcl h :=
  congrArg (fun c : Spec.Bump.BumpCoreHdrExceptMcl => Spec.Analyze.CoreHdrExceptMcl.mk c.d_cur
    c.d_val c.cur_vars c.unassigned c.arena_len c.wlen c.wusable c.arena_garbage c.first_reducible
    c.num_irred c.num_redundant c.num_binary c.unflushed c.probing c.trail_end c.propagated
    c.cur_level c.fuel c.confl_ref c.confl_type c.confl_lit0 c.confl_lit1 c.tmp_cnt c.tmp_len
    c.min_clr_full c.oom c.dense_mode c.inconsistent) hb

public theorem restoreBumpMem_eq_bumpMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    Spec.Analyze.RestoreBumpMem hp h ext vs = Spec.Bump.BumpMem hp h ext (toBumpArrs vs) := by
  funext m; apply propext
  simp only [Spec.Analyze.RestoreBumpMem, Spec.Bump.BumpMem, Spec.Analyze.restoreBumpArrays,
    ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

private theorem set_rel_wait_frame (h : FullHdr) (w : BitVec 64) :
    Spec.Analyze.RestoreBumpHdrFrame h (h.set_rel_wait w) ∧
    (h.set_rel_wait w).min_clr_len = h.min_clr_len := by cases h; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
private theorem set_rel_all_frame (h : FullHdr) (t w u v : BitVec 64) :
    let h' := (((h.set_rel_trigger t).set_rel_wait w).set_rel_u u).set_rel_v v
    Spec.Analyze.RestoreBumpHdrFrame h h' ∧ h'.min_clr_len = h.min_clr_len := by
  cases h; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
public theorem tickReluctantHdr_frame (h : FullHdr) :
    Spec.Analyze.RestoreBumpHdrFrame h (Spec.Limits.tickReluctantHdr h) ∧
    (Spec.Limits.tickReluctantHdr h).min_clr_len = h.min_clr_len := by
  dsimp only [Spec.Limits.tickReluctantHdr]
  by_cases h1 : h.stable = 0#64 ∨ h.rel_period = 0#64 ∨ h.rel_trigger ≠ 0#64
  · simp only [h1, ↓reduceIte]; exact ⟨⟨rfl, rfl, rfl⟩, trivial⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 0#64 < (if 0#64 < h.rel_wait then h.rel_wait - 1#64 else h.rel_wait)
    · simp only [h2, ↓reduceIte]; exact set_rel_wait_frame h _
    · simp only [h2, ↓reduceIte]; exact set_rel_all_frame h _ _ _ _
public theorem updateSmoothHdr_frame (h : FullHdr) (fb fe sb se : BitVec 64) :
    let h' :=
      (((h.set_ema_fast_biased fb).set_ema_fast_exp fe).set_ema_slow_biased sb).set_ema_slow_exp se
    Spec.Analyze.RestoreBumpHdrFrame h h' ∧ h'.min_clr_len = h.min_clr_len := by
  cases h; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
public theorem tierLimitsHdr_frame (h : FullHdr) (t1' t2' : BitVec 64) :
    let h' := (h.set_tier1 t1').set_tier2 t2'
    Spec.Analyze.RestoreBumpHdrFrame h h' ∧ h'.min_clr_len = h.min_clr_len := by
  cases h; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
public theorem analyze_assignHdr_eq (h : FullHdr) (lit : BitVec 32) (fl : List (BitVec 32))
    (unass' : BitVec 64) (hun : unass' = if fl[lit.toNat / 2]?.getD 0#32 &&& 1#32 ≠ 0#32 ∧
        0 < h.unassigned.toNat then h.unassigned - 1#64 else h.unassigned) :
    { h with
      trail_end := h.trail_end + 1#64, unflushed := h.unflushed + 1#64,
      unassigned := unass' } = Spec.Backtrack.assignHdrSet h lit fl 0#32 := by
  subst hun; cases h; rfl
public theorem decide_assignHdr_eq (h : FullHdr) (lit : BitVec 32) (fl : List (BitVec 32))
    (alvl : BitVec 32) (hal : alvl ≠ 0#32) (unass' : BitVec 64)
    (hun : unass' = if fl[lit.toNat / 2]?.getD 0#32 &&& 1#32 ≠ 0#32 ∧ 0 < h.unassigned.toNat
        then h.unassigned - 1#64 else h.unassigned) :
    (h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass' =
      Spec.Backtrack.assignHdrSet h lit fl alvl := by
  subst hun; dsimp only [Spec.Backtrack.assignHdrSet]; simp only [hal, ↓reduceIte]; cases h; rfl

public abbrev DenseRsnInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) : Prop :=
  ∀ idx, idx < h.trail_end.toNat →
    let p := (vs.trail[idx]?.getD 0#32).toNat; let rsn := vs.reason[p / 2]?.getD 4294967295#32
    rsn ≠ 4294967295#32 →
    if rsn &&& 2147483648#32 ≠ 0#32 then
      let ot := (rsn &&& 2147483647#32).toNat
      ot < 2 * h.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ m, m < idx ∧ (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat)
    else rsn.toNat ∈ Spec.Dense.arenaClauseRefs vs.arena h.arena_len.toNat ∧
      Spec.Dense.arenaClauseGarb vs.arena rsn.toNat = false ∧
      ∀ q, q ∈ Spec.Dense.arenaClauseLits vs.arena rsn.toNat →
        q = p ∨
        ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
        ∃ m, m < idx ∧
          (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
          (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat

public abbrev DenseRsnMem (h : FullHdr) (vs : ArrVals) : Prop :=
  ∀ idx, idx < h.trail_end.toNat →
    let p := (vs.trail[idx]?.getD 0#32).toNat; let rsn := vs.reason[p / 2]?.getD 4294967295#32
    rsn ≠ 4294967295#32 → rsn &&& 2147483648#32 = 0#32 →
    p ∈ Spec.Dense.arenaClauseLits vs.arena rsn.toNat

public theorem backtrack_dense_reasons_xfer {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {target_lvl ta' ba' hl' unass' qsi' qss' te' prop' : BitVec 64}
    {ptgt' pbst' vals8' : List (BitVec 8)} {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hx : BacktrackTrailXfer F_cur h
      (btHdr h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl) vs
      (btVs vs vals8' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps'))
    (hraw : Spec.Backtrack.BacktrackRawPost h vs.values vs.level vs.reason vs.trail vs.trail_pos
      vs.frame_trail vs.heap vs.pos target_lvl hl' unass' qsi' qss' te' prop' vals8' lvl' rsns'
      trl' tpos' hp' ps')
    (hinv : Spec.Backtrack.BacktrackTrailInv h
      vs.values vs.level vs.trail vs.trail_pos vs.frame_trail)
    (hlt : target_lvl.toNat < h.cur_level.toNat)
    (harena : Spec.Dense.ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hri : DenseRsnInv F_cur h vs) (hrm : DenseRsnMem h vs) :
    let h' := btHdr h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
    let vs' := btVs vs vals8' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps'
    DenseRsnInv F_cur h' vs' ∧ DenseRsnMem h' vs' := by
  have hres := backtrack_reduce_reasons_xfer hx hraw hinv hlt
    (arenaClausesInv_dense_to_reduce harena)
    (fun idx hidx _ hne => by
      simpa [arenaClauseRefs_reduce_eq, arenaClauseGarb_reduce_eq, arenaClauseLits_reduce_eq] using
        hri idx hidx hne)
    (fun idx hidx _ hne hbit => by rw [arenaClauseLits_reduce_eq]; exact hrm idx hidx hne hbit)
  exact ⟨fun idx hidx hne => by
      simpa [arenaClauseRefs_reduce_eq, arenaClauseGarb_reduce_eq, arenaClauseLits_reduce_eq] using
        hres.1 idx hidx trivial hne,
    fun idx hidx hne hbit => by
      rw [← arenaClauseLits_reduce_eq]; exact hres.2 idx hidx trivial hne hbit⟩

public theorem otfs_backtrack_to_reduceCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals} {target_lvl ta' ba' hl' unass' qsi' qss' te' prop' : BitVec 64}
    (hw : Spec.Learn.LearnOtfsCoreInvW F0 F_cur h vs)
    (hll : Spec.Reduce.LastLearnedWf h vs.arena vs.last_learned)
    (hte_len : h.trail_end.toNat ≤ vs.trail.length)
    (hlt : target_lvl.toNat < h.cur_level.toNat)
    (har : vs'.arena = vs.arena) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk) (hftr : vs'.frame_trail = vs.frame_trail)
    (hllr : vs'.last_learned = vs.last_learned)
    (hbt : Spec.Backtrack.BacktrackRawPost h vs.values vs.level vs.reason vs.trail vs.trail_pos
      vs.frame_trail vs.heap vs.pos target_lvl hl' unass' qsi' qss' te' prop' vs'.values
      vs'.level vs'.reason vs'.trail vs'.trail_pos vs'.heap vs'.pos) :
    Spec.Reduce.ReduceSparseCoreInvW F0 F_cur
      (Spec.Backtrack.backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl) vs' := by
  let p0 := BtPre.of_otfs hw
  have hinv := p0.toTrailInv hte_len
  have hx := backtrackRaw_trail_xfer (ta' := ta') (ba' := ba')
    (ptgt' := vs'.phases_target) (pbst' := vs'.phases_best) hte_len hlt hinv p0 hbt
  obtain ⟨_, hcv', hal', hwl', hdm', hinc', _, _, _⟩ :=
    backtrackHdrSet_fields h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
  have ⟨hri', hrm'⟩ := backtrack_reduce_reasons_xfer hx hbt hinv hlt
    hw.arena hw.reason_inv_below hw.reason_lit_mem_below
  let h' := btHdr h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
  have hoom' : h'.oom = h.oom := by cases h; rfl
  let p := hx.pre
  have hrefs : Spec.Reduce.arenaClauseRefs h' vs'.arena =
      Spec.Reduce.arenaClauseRefs h vs.arena := by
    rw [har, arenaClauseRefs_reduce_eq, arenaClauseRefs_reduce_eq, hal']
  exact
    { ext_sound := hcv' ▸ hw.ext_sound
      inconsistent_sound := hinc' ▸ hw.inconsistent_sound
      dense_zero := hdm' ▸ hw.dense_zero
      arena := har.symm ▸ arenaClausesInv_of_hdr_eq hcv' hal' hw.arena
      arena_nodup := har.symm ▸ arenaVarsNodup_of_hdr_eq hal' hw.arena_nodup
      watches := har.symm ▸ hwv.symm ▸ hws.symm ▸
        sparseWatchesInv_of_hdr_eq hcv' hal' hwl' hoom' hw.watches
      last_learned := fun i hi => by rw [hllr, hrefs]; exact hll i hi
      cur_level_le := hx.cur_level_le
      trail_lits_lt := p.trail_lits_lt
      trail_vars_nodup := p.trail_vars_nodup
      vals_domain := p.vals_domain
      vals_neg_iff := p.vals_neg_iff
      trail_vals_true := p.trail_vals_true
      vals_pos_on_trail := p.vals_pos_on_trail
      vals_lvl_le := p.vals_lvl_le
      dec_earliest := p.dec_earliest
      levels_inhabited := p.levels_inhabited
      vals_level0_sound := p.vals_level0_sound
      trail_pos_inv := p.trail_pos_inv
      vals_level0_rsn_none := p.vals_level0_rsn_none
      frame_trail_lt := hftr.symm ▸ p.frame_trail_lt
      frame_trail_mono := hftr.symm ▸ p.frame_trail_mono
      frame_trail_before_lt := hftr.symm ▸ p.frame_trail_before_lt
      reason_inv := fun idx hidx hne => by
        have h0 := hri' idx hidx trivial hne
        dsimp only [btVs] at h0
        rwa [← har] at h0
      reason_lit_mem := fun idx hidx hne hmask => by
        have h0 := hrm' idx hidx trivial hne hmask
        dsimp only [btVs] at h0
        rwa [← har] at h0 }

end LeanQbe.T.Examples.Kissat.Proofs.Full
