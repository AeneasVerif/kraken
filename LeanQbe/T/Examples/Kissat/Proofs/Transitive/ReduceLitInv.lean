/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch

/-!
# Outer, Compaction, and BFS Invariants for `kissat_transitive_reduce_literal`
(`Proofs.Transitive.ReduceLitInv`)

Provides `TransOuterBase`, `TransOuterInv`, `TransCompactInv`, and `TransUnrollInv` over
`FullHdr`, `ArrVals`, `DenseHdrBounds`, `ArrLensOk h transLitArrs vs`, and `CoreWitnessInv`
(`0` `Proof.*` imports, `0` `Src.*` imports, `0` module-wide `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open Std Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Transitive

/-! ## 0. Pure Kernel Micro-Lemmas -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

private theorem mem_lit_vals : .values ∈ transLitArrs := by decide
private theorem mem_lit_trl : .trail ∈ transLitArrs := by decide

private theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] {t e : α} (h : c) :
    (if c then t else e) = t := ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] {t e : α} (h : ¬c) :
    (if c then t else e) = e := ite_eq_right_iff.mpr fun hp => absurd hp h

private theorem step_trans' {h₁ h₂ h₃ : FullHdr}
    (h12 : TransLitHdrStep h₁ h₂) (h23 : TransLitHdrStep h₂ h₃) : TransLitHdrStep h₁ h₃ := by
  rw [TransLitHdrStep] at h12 h23 ⊢; rw [h23, h12]; rfl

private theorem get_set_nonact {vs vs0 : ArrVals} {b : ArrayFieldTag} {xs : List (Val b.elemTy)}
    (hb : b ∈ transLitActiveArrs)
    (hprev : ∀ a, a ∉ transLitActiveArrs → vs a = vs0 a) :
    ∀ a, a ∉ transLitActiveArrs → (vs.set b xs) a = vs0 a :=
  fun a ha => (ArrVals.get_set_ne vs (fun e => ha (by rw [e]; exact hb)) xs).trans (hprev a ha)

private theorem sub_split {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    (b - a) + (c - b) = c - a :=
  Nat.add_left_cancel (n := a) (by
    rw [← Nat.add_assoc, Nat.add_sub_of_le h1, Nat.add_sub_of_le h2,
      Nat.add_sub_of_le (Nat.le_trans h1 h2)])

private theorem sub_eq_sub_succ_add1 {a b : Nat} (h : a < b) : b - a = (b - (a + 1)) + 1 := by
  rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]

private theorem add_idx_lt {a b i : Nat} (h : i < b - a) : a + i < b :=
  Nat.add_comm i a ▸ Nat.add_lt_of_lt_sub h

private theorem add_idx_ne {a b i : Nat} (h : i < b - a) : b ≠ a + i :=
  Nat.ne_of_gt (add_idx_lt h)

private theorem ne_add_of_lt {a b j : Nat} (h : a < b) : b + j ≠ a :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))

private theorem ne_of_lt_or_ge {a b i x : Nat} (h1 : a ≤ i) (h2 : i < b)
    (ho : x < a ∨ b ≤ x) : i ≠ x :=
  ho.elim (fun hx => Nat.ne_of_gt (Nat.lt_of_lt_of_le hx h1))
    (fun hx => Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 hx))

private theorem two_mul_lt_pow32_of_db {n mv : Nat} (hn : n < 2 * mv)
    (hmv : mv < 2 * dimacsBound) : n < 2 ^ 32 :=
  Nat.lt_trans hn (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv Nat.zero_lt_two) (d_true rfl))

private theorem wvec_shrink_bound {o1 s1 o2 s2 w : Nat}
    (ho : o2 = o1) (hs : s2 ≤ s1) (hb : o1 + s1 ≤ w) : o2 + s2 ≤ w :=
  ho ▸ Nat.le_trans (Nat.add_le_add_left hs o1) hb

private theorem wvec_shrink_disj {o1 s1 o2 s2 o1' s1' o2' s2' : Nat}
    (ho1 : o1' = o1) (hs1 : s1' ≤ s1) (ho2 : o2' = o2) (hs2 : s2' ≤ s2)
    (hd : o1 + s1 ≤ o2 ∨ o2 + s2 ≤ o1) : o1' + s1' ≤ o2' ∨ o2' + s2' ≤ o1' :=
  ho1 ▸ ho2 ▸ hd.imp (fun h => Nat.le_trans (Nat.add_le_add_left hs1 o1) h)
    (fun h => Nat.le_trans (Nat.add_le_add_left hs2 o2) h)

private theorem getD32_toNat_of_some {xs : List (BitVec 32)} {i : Nat} {v : BitVec 32}
    (h : xs[i]? = some v) : (xs[i]?.getD 0#32).toNat = v.toNat := by
  rw [h]; rfl

private theorem getElem?_set2_ne_of_lt {α : Type} {xs : List α} {a b l n : Nat} {x y : α}
    (ha : a < n) (hb : b < n) (hl : n ≤ l) : ((xs.set a x).set b y)[l]? = xs[l]? :=
  (List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hl))).trans
    (List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hl)))

private theorem getD_set2_first {α : Type} {xs : List α} {a b : Nat} {x y d : α}
    (hne : b ≠ a) (ha : a < xs.length) : ((xs.set a x).set b y)[a]?.getD d = x := by
  rw [List.getElem?_set_ne hne, List.getElem?_set_self ha]; rfl

private theorem getD_set2_second {α : Type} {xs : List α} {a b : Nat} {x y d : α}
    (hb : b < xs.length) : ((xs.set a x).set b y)[b]?.getD d = y := by
  rw [List.getElem?_set_self (List.length_set.symm ▸ hb)]; rfl

private theorem vals_pres_set2 {vals vals0 : List (BitVec 8)} {a b n : Nat} {x y : BitVec 8}
    (ha0 : vals0[a]?.getD 0#8 = 0#8) (hb0 : vals0[b]?.getD 0#8 = 0#8)
    (hprev : ∀ l < n, vals0[l]?.getD 0#8 ≠ 0#8 → vals[l]?.getD 0#8 = vals0[l]?.getD 0#8) :
    ∀ l < n, vals0[l]?.getD 0#8 ≠ 0#8 →
      ((vals.set a x).set b y)[l]?.getD 0#8 = vals0[l]?.getD 0#8 :=
  fun l hl hnz =>
    (getD_set2_ne (fun e => hnz (by rw [e]; exact ha0))
      (fun e => hnz (by rw [e]; exact hb0))).trans (hprev l hl hnz)

private theorem denseHdrBounds_set_te_add1 {h : FullHdr} (hb : DenseHdrBounds h)
    (hlt : h.trail_end.toNat < h.cur_vars.toNat) :
    (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 ∧
    DenseHdrBounds (h.set_trail_end (h.trail_end + 1#64)) := by
  have hte1 : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 :=
    tr_bv64_add1 (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hlt hb.cur_vars_le))
      (Nat.lt_trans (Nat.succ_lt_succ hb.max_vars_lt) (d_true rfl)))
  exact ⟨hte1,
    { hb with
      trail_end_le := hte1.symm ▸ Nat.succ_le_of_lt hlt
      propagated_le := hte1.symm ▸ Nat.le_succ_of_le hb.propagated_le }⟩

private theorem arrLensOk_set_vals_trl {h : FullHdr} {vs : ArrVals}
    {vals' : List (BitVec 8)} {trl' : List (BitVec 32)} {te' : BitVec 64}
    (hl : ArrLensOk h transLitArrs vs)
    (hv : vals'.length = vs.values.length) (ht : trl'.length = vs.trail.length) :
    ArrLensOk (h.set_trail_end te') transLitArrs
      ((vs.set .values vals').set .trail trl') :=
  arrLensOk_congr_hdr rfl (arrLensOk_set (arrLensOk_set hl hv) ht)

private theorem watchSlice_ne_sentinel {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceOk F_cur cv alen ar wstk lit p rem) :
    ∀ idx < rem, wstk[p + idx]? ≠ some 0xFFFFFFFF#32 := by
  induction h with
  | empty => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
  | @bin p rem w0 hp hf hn hl he _ ih =>
    intro idx hi; cases idx with
    | zero => rw [Nat.add_zero, hp]; exact fun h => hn (Option.some.inj h)
    | succ j => rw [Nat.add_succ, ← Nat.succ_add]; exact ih j (Nat.lt_of_succ_lt_succ hi)
  | @large p rem w0 cr hp hp1 hf hl hr _ ih =>
    intro idx hi; cases idx with
    | zero => intro heq; exact tr_tomb_bin_flag (Option.some.inj (hp.symm.trans heq) ▸ hf)
    | succ j =>
      cases j with
      | zero => intro heq; exact absurd (Option.some.inj (hp1.symm.trans heq) ▸ hl) (d_true rfl)
      | succ k =>
        rw [show p + (k + 2) = (p + 2) + k by rw [Nat.add_assoc, Nat.add_comm k 2, ← Nat.add_assoc]]
        exact ih k (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))

/-! ## 1. Outer Scan & Compaction Base Invariant (`TransOuterBase`) -/

/-- Shared outer state & watch-layout invariant of `kissat_transitive_reduce_literal` across scan
and compaction. -/
public structure TransOuterBase (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (src off end_v : Nat) (h : FullHdr) (vs : ArrVals) : Prop where
  hdr_step : TransLitHdrStep h0 h
  bounds : DenseHdrBounds h
  lens : ArrLensOk h transLitArrs vs
  nonactive_eq : ∀ a, a ∉ transLitActiveArrs → vs a = vs0 a
  values_eq : vs.values = vs0.values
  trail_pref : ∀ i < h0.trail_end.toNat, vs.trail[i]? = vs0.trail[i]?
  off_le_end : off ≤ end_v
  src_off : watchOff vs.watch_vec src = off
  src_sz : watchSize vs.watch_vec src = end_v - off
  end_le_wlen : end_v ≤ h.wlen.toNat
  off_pos : 1 ≤ off
  other_bounds : ∀ l < 2 * h.cur_vars.toNat, l ≠ src →
    watchOff vs.watch_vec l + watchSize vs.watch_vec l ≤ h.wlen.toNat
  other_pos_off : ∀ l < 2 * h.cur_vars.toNat, l ≠ src →
    0 < watchSize vs.watch_vec l → 1 ≤ watchOff vs.watch_vec l
  disjoint_all : ∀ l1 l2, l1 < 2 * h.cur_vars.toNat → l2 < 2 * h.cur_vars.toNat → l1 ≠ l2 →
    0 < watchSize vs.watch_vec l1 → 0 < watchSize vs.watch_vec l2 →
    watchOff vs.watch_vec l1 + watchSize vs.watch_vec l1 ≤ watchOff vs.watch_vec l2 ∨
    watchOff vs.watch_vec l2 + watchSize vs.watch_vec l2 ≤ watchOff vs.watch_vec l1
  other_no_sent : ∀ l < 2 * h.cur_vars.toNat, l ≠ src → ∀ idx < watchSize vs.watch_vec l,
    vs.watch_stk[watchOff vs.watch_vec l + idx]? ≠ some 0xFFFFFFFF#32
  other_slices : ∀ l < 2 * h.cur_vars.toNat, l ≠ src →
    WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk l
      (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)
  other_watch_ok : h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat, l ≠ src →
    Spec.Arena.arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
      h.oom h.cur_vars.toNat l
      (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))

public theorem TransOuterBase.arena_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) : vs.arena = vs0.arena :=
  hb.nonactive_eq .arena (by decide)

public theorem TransOuterBase.cur_vars_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) : h.cur_vars = h0.cur_vars := by
  rw [hb.hdr_step]; rfl

public theorem TransOuterBase.arena_len_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) : h.arena_len = h0.arena_len := by
  rw [hb.hdr_step]; rfl

public theorem TransOuterBase.wlen_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) : h.wlen = h0.wlen := by
  rw [hb.hdr_step]; rfl

public theorem TransOuterBase.trail_end_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) : h.trail_end = h0.trail_end := by
  rw [hb.hdr_step]; rfl

public theorem TransOuterBase.wstk_len {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) :
    vs.watch_stk.length = h.wcap.toNat :=
  hb.lens .watch_stk (by decide)

private theorem TransOuterBase.lt_wstk_len {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v i : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) (hi : i < end_v) :
    i < vs.watch_stk.length :=
  hb.wstk_len.symm ▸ Nat.lt_of_lt_of_le hi (Nat.le_trans hb.end_le_wlen hb.bounds.wlen_le)

public theorem TransOuterBase.frame_wstk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) (hsrc_lt : src < 2 * h.cur_vars.toNat)
    {wstk' : List (BitVec 32)} {wu' tc' : BitVec 64}
    (hlen : wstk'.length = vs.watch_stk.length)
    (hout : ∀ idx, (idx < off ∨ end_v ≤ idx) → wstk'[idx]? = vs.watch_stk[idx]?) :
    TransOuterBase F0 F_cur h0 vs0 src off end_v
      ((h.set_wusable wu').set_trans_cnt tc') (vs.set .watch_stk wstk') := by
  let h' := (h.set_wusable wu').set_trans_cnt tc'
  have hdisj : ∀ l < 2 * h.cur_vars.toNat, l ≠ src → ∀ idx < watchSize vs.watch_vec l,
      watchOff vs.watch_vec l + idx < off ∨ end_v ≤ watchOff vs.watch_vec l + idx := by
    intro l hl hls idx hidx
    by_cases hoff_eq : off = end_v
    · subst hoff_eq; exact Nat.lt_or_ge _ _
    · have hsrc_pos : 0 < watchSize vs.watch_vec src :=
        hb.src_sz.symm ▸ Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hb.off_le_end hoff_eq)
      rcases hb.disjoint_all src l hsrc_lt hl hls.symm hsrc_pos
          (Nat.lt_of_le_of_lt (Nat.zero_le idx) hidx) with ha | hb2
      · rw [hb.src_off, hb.src_sz, Nat.add_sub_of_le hb.off_le_end] at ha
        exact Or.inr (Nat.le_trans ha (Nat.le_add_right _ _))
      · rw [hb.src_off] at hb2
        exact Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx _) hb2)
  exact
    { hdr_step := step_trans' hb.hdr_step rfl
      bounds := denseHdrBounds_congr_watch hb.bounds rfl rfl rfl rfl rfl rfl
      lens := arrLensOk_congr_hdr rfl (arrLensOk_set hb.lens hlen)
      nonactive_eq :=
        get_set_nonact (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hb.nonactive_eq
      values_eq := hb.values_eq
      trail_pref := hb.trail_pref
      off_le_end := hb.off_le_end
      src_off := hb.src_off
      src_sz := hb.src_sz
      end_le_wlen := hb.end_le_wlen
      off_pos := hb.off_pos
      other_bounds := hb.other_bounds
      other_pos_off := hb.other_pos_off
      disjoint_all := hb.disjoint_all
      other_no_sent := fun l hl hls idx hi => by
        change wstk'[watchOff vs.watch_vec l + idx]? ≠ some 0xFFFFFFFF#32
        rw [hout _ (hdisj l hl hls idx hi)]
        exact hb.other_no_sent l hl hls idx hi
      other_slices := fun l hl hls => watchSlice_relocate_same (Nat.le_refl _) (fun _ hr => hr)
        (fun idx hi => hout _ (hdisj l hl hls idx hi)) (hb.other_slices l hl hls)
      other_watch_ok := fun hdm l hl hls => by
        change Spec.Arena.arenaWatchLargePairsOk (arenaClauseRefs vs.arena h'.arena_len.toNat)
          vs.arena h'.oom h'.cur_vars.toNat l
          (arenaWatchLargePairs wstk' (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))
        rw [Proofs.Dense.arenaWatchLargePairs_congr_slice
          fun idx hi => hout _ (hdisj l hl hls idx hi)]
        exact hb.other_watch_ok hdm l hl hls }

private theorem TransOuterBase.frame_wstk_same {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs)
    (hsrc_lt : src < 2 * h.cur_vars.toNat) {wstk' : List (BitVec 32)}
    (hlen : wstk'.length = vs.watch_stk.length)
    (hout : ∀ idx, (idx < off ∨ end_v ≤ idx) → wstk'[idx]? = vs.watch_stk[idx]?) :
    TransOuterBase F0 F_cur h0 vs0 src off end_v h (vs.set .watch_stk wstk') :=
  hb.frame_wstk hsrc_lt (wu' := h.wusable) (tc' := h.trans_cnt) hlen hout

private theorem TransOuterBase.src_watch_ok_of_pairs {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hwat0 : DenseWatchLargeOk h0 vs0) (hdm0 : h0.dense_mode = 0#64)
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs)
    (hsrc : src < 2 * h0.cur_vars.toNat)
    (hpairs : arenaWatchLargePairs vs.watch_stk off (end_v - off) =
      arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec src)
        (watchSize vs0.watch_vec src)) :
    h.dense_mode = 0#64 →
    Spec.Arena.arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
      h.oom h.cur_vars.toNat src
      (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec src)
        (watchSize vs.watch_vec src)) := fun _ => by
  have hoom : h.oom = h0.oom := by rw [hb.hdr_step]; rfl
  rw [hb.src_off, hb.src_sz, hpairs, hb.cur_vars_eq, hb.arena_len_eq, hb.arena_eq, hoom]
  exact hwat0 hdm0 src hsrc

public theorem TransOuterBase.toWitness_of_src_clean {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hdm0 : h0.dense_mode = 0#64) (hcl0 : h0.cur_level = 0#64)
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs)
    (hclean : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk src
      (watchOff vs.watch_vec src) (watchSize vs.watch_vec src))
    (hwat_src : h.dense_mode = 0#64 →
      Spec.Arena.arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
        h.oom h.cur_vars.toNat src
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec src)
          (watchSize vs.watch_vec src))) :
    CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs := by
  have hw0l := hw0.toLevel0 hcl0
  have hcv := hb.cur_vars_eq; have hal := hb.arena_len_eq
  have hte := hb.trail_end_eq; have har := hb.arena_eq; have hvals := hb.values_eq
  have hcl : h.cur_level = 0#64 := by rw [hb.hdr_step]; exact hcl0
  have hdm : h.dense_mode = 0#64 := by rw [hb.hdr_step]; exact hdm0
  have hinc : h.inconsistent = h0.inconsistent := by rw [hb.hdr_step]; rfl
  have hlvl : vs.level = vs0.level := hb.nonactive_eq .level (by decide)
  have hrsn : vs.reason = vs0.reason := hb.nonactive_eq .reason (by decide)
  have htp : vs.trail_pos = vs0.trail_pos := hb.nonactive_eq .trail_pos (by decide)
  have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk :=
    { bounds := fun l hl => by
        by_cases hls : l = src
        · subst hls; rw [hb.src_off, hb.src_sz, Nat.add_sub_of_le hb.off_le_end]
          exact hb.end_le_wlen
        · exact hb.other_bounds l hl hls
      pos_off := fun l hl hp =>
        if hls : l = src then by subst hls; rw [hb.src_off]; exact hb.off_pos
        else hb.other_pos_off l hl hls hp
      disjoint := hb.disjoint_all
      no_sentinel := fun l hl =>
        if hls : l = src then hls ▸ watchSlice_ne_sentinel hclean else hb.other_no_sent l hl hls }
  have hwat : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec vs.watch_stk := by
    unfold ModeWatchesInv; rw [ite_pos' hdm]
    exact ⟨hlay, fun l hl => if hls : l = src then hls ▸ hclean else hb.other_slices l hl hls⟩
  have htrl_d : ∀ i < h.trail_end.toNat,
      (vs.trail[i]?.getD 0#32).toNat = (vs0.trail[i]?.getD 0#32).toNat :=
    fun i hi => by rw [hb.trail_pref i (hte ▸ hi)]
  refine ⟨Level0WitnessInv.toCore0
    { cur_level_zero := hcl
      ext_sound := hcv.symm ▸ hw0l.ext_sound
      inconsistent_sound := fun hi => hw0l.inconsistent_sound (hinc ▸ hi)
      arena := har.symm ▸ hal.symm ▸ hcv.symm ▸ hw0l.arena
      watches := hwat
      trail_lits_lt := fun i hi => by
        rw [hcv, htrl_d i hi]; exact hw0l.trail_lits_lt i (hte ▸ hi)
      trail_vars_nodup := fun i j hi hj he => by
        rw [htrl_d i hi, htrl_d j hj] at he
        exact hw0l.trail_vars_nodup i j (hte ▸ hi) (hte ▸ hj) he
      vals_domain := fun l hl => hvals.symm ▸ hw0l.vals_domain l (hcv ▸ hl)
      vals_neg_iff := fun l hl => hvals.symm ▸ hw0l.vals_neg_iff l (hcv ▸ hl)
      trail_vals_true := fun i hi => by
        rw [htrl_d i hi, hvals]; exact hw0l.trail_vals_true i (hte ▸ hi)
      vals_lvl_zero := fun l hl hv => hlvl.symm ▸ hw0l.vals_lvl_zero l (hcv ▸ hl) (hvals ▸ hv)
      vals_level0_sound := fun l hl hv => hw0l.vals_level0_sound l (hcv ▸ hl) (hvals ▸ hv)
      trail_pos_inv := fun i hi => by
        rw [htp, htrl_d i hi]; exact hw0l.trail_pos_inv i (hte ▸ hi)
      vals_level0_rsn_none := fun l hl hv =>
        hrsn.symm ▸ hw0l.vals_level0_rsn_none l (hcv ▸ hl) (hvals ▸ hv)
      srch_ok := har.symm ▸ hal.symm ▸ hw0l.srch_ok },
    fun hdm' l hl =>
      if hls : l = src then hls ▸ hwat_src hdm' else hb.other_watch_ok hdm' l hl hls⟩

/-! ## 2. Outer Scan Loop Invariant (`TransOuterInv`) -/

/-- Outer scan invariant over `src`'s watch list `[off ..< p) ++ [p ..< end_v)`. -/
public structure TransOuterInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (src off p end_v reduced : Nat)
    (h : FullHdr) (vs : ArrVals) : Prop where
  base : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs
  off_le_p : off ≤ p
  p_le_end : p ≤ end_v
  red_le : reduced ≤ p - off
  src_pref : TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
    src off (p - off) reduced
  src_rem : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
    src p (end_v - p)
  src_pairs_eq : arenaWatchLargePairs vs.watch_stk off (end_v - off) =
    arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec src) (watchSize vs0.watch_vec src)

private theorem arenaWatchLargePairs_set_tomb {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {src off p end_v reduced : Nat} {w0 : BitVec 32}
    (hp : off ≤ p) (hpe : p < end_v)
    (hpref : TombWatchSliceOk F_cur cv al ar wstk src off (p - off) reduced)
    (hget : wstk[p]? = some w0) (hfl : (w0 &&& 0x80000000#32) ≠ 0#32) :
    arenaWatchLargePairs (wstk.set p 0xFFFFFFFF#32) off (end_v - off) =
      arenaWatchLargePairs wstk off (end_v - off) := by
  let wstk' := wstk.set p 0xFFFFFFFF#32
  have hset_ne : ∀ idx, idx ≠ p → wstk'[idx]? = wstk[idx]? :=
    fun idx hne => List.getElem?_set_ne hne.symm
  have h2 : off + (p - off) = p := Nat.add_sub_of_le hp
  have hpref' : TombWatchSliceOk F_cur cv al ar wstk' src off (p - off) reduced :=
    TombWatchSliceOk.mono (Nat.le_refl _) (fun _ hr => hr)
      (fun idx _ hi => hset_ne idx (Nat.ne_of_lt (h2 ▸ hi))) hpref
  rw [← sub_split hp (Nat.le_of_lt hpe), arenaWatchLargePairs_append_tomb hpref',
    arenaWatchLargePairs_append_tomb hpref, h2]
  have h_pref_eq : arenaWatchLargePairs wstk' off (p - off) =
      arenaWatchLargePairs wstk off (p - off) :=
    Proofs.Dense.arenaWatchLargePairs_congr_slice fun j hj => hset_ne (off + j) (add_idx_ne hj).symm
  have h_tail_eq : arenaWatchLargePairs wstk' p (end_v - p) =
      arenaWatchLargePairs wstk p (end_v - p) := by
    rw [sub_eq_sub_succ_add1 hpe, tr_arenaWatchLargePairs_succ, tr_arenaWatchLargePairs_succ,
      hget, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1,
      Option.getD_some, Option.getD_some, ite_neg' hfl, ite_neg' tr_tomb_bin_flag]
    exact Proofs.Dense.arenaWatchLargePairs_congr_slice fun j _ =>
      hset_ne (p + 1 + j) (ne_add_of_lt (Nat.lt_succ_self p))
  rw [h_pref_eq, h_tail_eq]

public theorem TransOuterInv.src_full_tomb {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v reduced : Nat}
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h vs) :
    TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      src off (end_v - off) reduced := by
  have hcomb := hi.src_pref.append
    (by rw [Nat.add_sub_of_le hi.off_le_p]; exact TombWatchSliceOk.of_watchSlice hi.src_rem)
  rwa [sub_split hi.off_le_p hi.p_le_end, Nat.add_zero] at hcomb

public theorem TransOuterInv.init {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} (hb0 : DenseHdrBounds h0)
    (hl0 : ArrLensOk h0 transLitArrs vs0) (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hwat0 : DenseWatchLargeOk h0 vs0)
    (hdm : h0.dense_mode = 0#64) {src : Nat} (hsrc : src < 2 * h0.cur_vars.toNat)
    (hpos : 0 < watchSize vs0.watch_vec src) :
    let off := watchOff vs0.watch_vec src
    TransOuterInv F0 F_cur h0 vs0 src off off (off + watchSize vs0.watch_vec src) 0 h0 vs0 := by
  have hwm := hw0.watches
  unfold ModeWatchesInv at hwm; rw [ite_pos' hdm] at hwm
  exact
    { base :=
        { hdr_step := rfl, bounds := hb0, lens := hl0, nonactive_eq := fun _ _ => rfl
          values_eq := rfl, trail_pref := fun _ _ => rfl, off_le_end := Nat.le_add_right _ _
          src_off := rfl, src_sz := (Nat.add_sub_cancel_left _ _).symm
          end_le_wlen := hwm.layout.bounds src hsrc
          off_pos := hwm.layout.pos_off src hsrc hpos
          other_bounds := fun l hl _ => hwm.layout.bounds l hl
          other_pos_off := fun l hl _ hp => hwm.layout.pos_off l hl hp
          disjoint_all := hwm.layout.disjoint
          other_no_sent := fun l hl _ => hwm.layout.no_sentinel l hl
          other_slices := fun l hl _ => hwm.slices l hl
          other_watch_ok := fun hdm' l hl _ => hwat0 hdm' l hl }
      off_le_p := Nat.le_refl _, p_le_end := Nat.le_add_right _ _, red_le := Nat.zero_le _
      src_pref := by rw [Nat.sub_self]; exact .empty
      src_rem := (Nat.add_sub_cancel_left _ _).symm ▸ hwm.slices src hsrc
      src_pairs_eq := by rw [Nat.add_sub_cancel_left] }

public theorem TransOuterInv.skip_bin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v reduced : Nat} {w0 : BitVec 32}
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h vs)
    (hp : p < end_v) (hget : vs.watch_stk[p]? = some w0)
    (hflag : (w0 &&& 0x80000000#32) ≠ 0#32) :
    w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [src, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
    TransOuterInv F0 F_cur h0 vs0 src off (p + 1) end_v reduced h vs := by
  obtain ⟨hne, hlt, hent, htail⟩ := watchSlice_inv_bin hi.src_rem (Nat.sub_pos_of_lt hp) hget hflag
  have h1 : TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      src p 1 0 := .bin hget hflag hne hlt hent .empty
  have hpref := hi.src_pref.append (Nat.add_sub_of_le hi.off_le_p ▸ h1)
  rw [← Nat.sub_add_comm hi.off_le_p, Nat.add_zero] at hpref
  exact ⟨hne, hlt, hent,
    { hi with
      off_le_p := Nat.le_succ_of_le hi.off_le_p, p_le_end := Nat.succ_le_of_lt hp
      red_le := Nat.le_trans hi.red_le (Nat.sub_le_sub_right (Nat.le_succ p) off)
      src_pref := hpref, src_rem := Nat.sub_sub end_v p 1 ▸ htail }⟩

public theorem TransOuterInv.skip_large {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v reduced : Nat} {w0 : BitVec 32}
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h vs)
    (hp : p < end_v) (hget : vs.watch_stk[p]? = some w0)
    (hflag : (w0 &&& 0x80000000#32) = 0#32) :
    p + 2 ≤ end_v ∧ TransOuterInv F0 F_cur h0 vs0 src off (p + 2) end_v reduced h vs := by
  obtain ⟨hle, cr, h1, hcr, href, htail⟩ :=
    watchSlice_inv_large hi.src_rem (Nat.sub_pos_of_lt hp) hget hflag
  have hp2 : p + 2 ≤ end_v := Nat.add_comm 2 p ▸ Nat.add_le_of_le_sub (Nat.le_of_lt hp) hle
  have hs : TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      src p 2 0 := .large hget h1 hflag hcr href .empty
  have hpref := hi.src_pref.append (Nat.add_sub_of_le hi.off_le_p ▸ hs)
  rw [← Nat.sub_add_comm hi.off_le_p, Nat.add_zero] at hpref
  exact ⟨hp2,
    { hi with
      off_le_p := Nat.le_trans hi.off_le_p (Nat.le_add_right p 2), p_le_end := hp2
      red_le := Nat.le_trans hi.red_le (Nat.sub_le_sub_right (Nat.le_add_right p 2) off)
      src_pref := hpref, src_rem := Nat.sub_sub end_v p 2 ▸ htail }⟩

public theorem TransOuterInv.with_flags {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v reduced : Nat}
    {fl' : List (BitVec 32)}
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h vs)
    (hfl : fl'.length = vs.flags.length) :
    TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h (vs.set .flags fl') :=
  { hi with
    base :=
      { hi.base with
        lens := arrLensOk_set hi.base.lens hfl
        nonactive_eq := get_set_nonact (.tail _ (.head _)) hi.base.nonactive_eq } }

public theorem TransOuterInv.with_ant_sz {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v reduced : Nat} (as' : BitVec 64)
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h vs) :
    TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced (h.set_ant_sz as') vs :=
  { hi with
    base :=
      { hi.base with
        hdr_step := step_trans' hi.base.hdr_step rfl
        bounds := denseHdrBounds_congr_watch hi.base.bounds rfl rfl rfl rfl rfl rfl
        lens := arrLensOk_congr_hdr rfl hi.base.lens } }

public theorem TransOuterInv.mark_tomb {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v reduced : Nat} {w0 : BitVec 32}
    {wu' tc' : BitVec 64}
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h vs)
    (hp : p < end_v) (hsrc_lt : src < 2 * h.cur_vars.toNat)
    (hget : vs.watch_stk[p]? = some w0) (hflag : (w0 &&& 0x80000000#32) ≠ 0#32) :
    TransOuterInv F0 F_cur h0 vs0 src off (p + 1) end_v (reduced + 1)
      ((h.set_wusable wu').set_trans_cnt tc')
      (vs.set .watch_stk (vs.watch_stk.set p 0xFFFFFFFF#32)) := by
  obtain ⟨_, _, _, htail⟩ := watchSlice_inv_bin hi.src_rem (Nat.sub_pos_of_lt hp) hget hflag
  have hp_len : p < vs.watch_stk.length := hi.base.lt_wstk_len hp
  let wstk' := vs.watch_stk.set p 0xFFFFFFFF#32
  have hset_ne : ∀ idx, idx ≠ p → wstk'[idx]? = vs.watch_stk[idx]? :=
    fun idx hne => List.getElem?_set_ne hne.symm
  have hop : off + (p - off) = p := Nat.add_sub_of_le hi.off_le_p
  have hpref := (TombWatchSliceOk.mono (Nat.le_refl _) (fun _ hr => hr)
    (fun idx _ hi2 => hset_ne idx (Nat.ne_of_lt (hop ▸ hi2))) hi.src_pref).append
    (by rw [hop]; exact .tomb (List.getElem?_set_self hp_len) .empty)
  rw [← Nat.sub_add_comm hi.off_le_p] at hpref
  exact
    { base := hi.base.frame_wstk hsrc_lt List.length_set
        (fun idx ho => hset_ne idx (ne_of_lt_or_ge hi.off_le_p hp ho).symm)
      off_le_p := Nat.le_succ_of_le hi.off_le_p
      p_le_end := Nat.succ_le_of_lt hp
      red_le := (Nat.sub_add_comm hi.off_le_p).symm ▸ Nat.succ_le_succ hi.red_le
      src_pref := hpref
      src_rem := watchSlice_relocate_same (Nat.le_refl _) (fun _ hr => hr)
        (fun idx _ => hset_ne (p + 1 + idx) (ne_add_of_lt (Nat.lt_succ_self p)))
        (Nat.sub_sub end_v p 1 ▸ htail)
      src_pairs_eq :=
        (arenaWatchLargePairs_set_tomb hi.off_le_p hp hi.src_pref hget hflag).trans
          hi.src_pairs_eq }

public theorem TransOuterInv.del_side_and_tomb {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v reduced dst : Nat}
    {w0 : BitVec 32} {wvec' wstk' : List (BitVec 32)} {wu' tc' : BitVec 64}
    (hto : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h vs)
    (hp_lt : p < end_v) (hp_wc : p < h.wcap.toNat)
    (hs_lt : src < 2 * h.cur_vars.toNat) (hd_lt : dst < 2 * h.cur_vars.toNat) (hd_ne : dst ≠ src)
    (hget : vs.watch_stk[p]? = some w0) (hfl : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hl' : ArrLensOk (h.set_wusable wu') transLitArrs
      ((vs.set .watch_vec wvec').set .watch_stk wstk'))
    (hws : watchOff wvec' dst = watchOff vs.watch_vec dst ∧
      watchSize wvec' dst ≤ watchSize vs.watch_vec dst)
    (hows : ∀ l < 2 * h.cur_vars.toNat, l ≠ dst →
      watchOff wvec' l = watchOff vs.watch_vec l ∧
      watchSize wvec' l = watchSize vs.watch_vec l)
    (hout : ∀ i < h.wcap.toNat, (i < watchOff vs.watch_vec dst ∨
      watchOff vs.watch_vec dst + watchSize vs.watch_vec dst ≤ i) →
      wstk'[i]? = vs.watch_stk[i]?)
    (hsl : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk dst
        (watchOff vs.watch_vec dst) (watchSize vs.watch_vec dst) →
      WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk' dst
        (watchOff wvec' dst) (watchSize wvec' dst))
    (hsub_l : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk dst
        (watchOff vs.watch_vec dst) (watchSize vs.watch_vec dst) →
      (arenaWatchLargePairs wstk' (watchOff wvec' dst) (watchSize wvec' dst)).Sublist
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec dst)
          (watchSize vs.watch_vec dst))) :
    TransOuterInv F0 F_cur h0 vs0 src off (p + 1) end_v (reduced + 1)
      ((h.set_wusable wu').set_trans_cnt tc')
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .watch_stk
        (wstk'.set p 0xFFFFFFFF#32)) := by
  let _ := hp_wc
  have hb := hto.base
  let h1 := h.set_wusable wu'
  let vs1 := (vs.set .watch_vec wvec').set .watch_stk wstk'
  have hws_all : ∀ l < 2 * h.cur_vars.toNat,
      watchOff wvec' l = watchOff vs.watch_vec l ∧
      watchSize wvec' l ≤ watchSize vs.watch_vec l := fun l hl => by
    by_cases hld : l = dst
    · exact hld ▸ hws
    · exact ⟨(hows l hl hld).1, (hows l hl hld).2 ▸ Nat.le_refl _⟩
  have hout_range : ∀ a b, b ≤ h.wlen.toNat → (watchSize vs.watch_vec dst = 0 ∨
      b ≤ watchOff vs.watch_vec dst ∨
      watchOff vs.watch_vec dst + watchSize vs.watch_vec dst ≤ a) →
      ∀ idx, a ≤ idx → idx < b → wstk'[idx]? = vs.watch_stk[idx]? := by
    intro a b hb2 hdis idx ha1 ha2
    apply hout idx (Nat.lt_of_lt_of_le ha2 (Nat.le_trans hb2 hb.bounds.wlen_le))
    rcases hdis with h0 | hlt | hgt
    · rw [h0, Nat.add_zero]; exact Nat.lt_or_ge _ _
    · exact Or.inl (Nat.lt_of_lt_of_le ha2 hlt)
    · exact Or.inr (Nat.le_trans hgt ha1)
  have hsrc_ws := hows src hs_lt hd_ne.symm
  have hsrc_wstk : ∀ idx, off ≤ idx → idx < end_v → wstk'[idx]? = vs.watch_stk[idx]? :=
    hout_range off end_v hb.end_le_wlen (by
      by_cases hdz : watchSize vs.watch_vec dst = 0
      · exact Or.inl hdz
      · have hds := hb.disjoint_all src dst hs_lt hd_lt hd_ne.symm
          (hb.src_sz.symm ▸ Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt hto.off_le_p hp_lt))
          (Nat.pos_of_ne_zero hdz)
        rw [hb.src_off, hb.src_sz, Nat.add_sub_of_le hb.off_le_end] at hds
        exact Or.inr hds)
  have hl_eq : ∀ l < 2 * h.cur_vars.toNat, l ≠ src → l ≠ dst →
      ∀ idx < watchSize vs.watch_vec l,
        wstk'[watchOff vs.watch_vec l + idx]? = vs.watch_stk[watchOff vs.watch_vec l + idx]? :=
    fun l hl hls hld idx hi =>
      hout_range (watchOff vs.watch_vec l)
        (watchOff vs.watch_vec l + watchSize vs.watch_vec l) (hb.other_bounds l hl hls)
        (if hdz : watchSize vs.watch_vec dst = 0 then Or.inl hdz
         else Or.inr (hb.disjoint_all l dst hl hd_lt hld
           (Nat.lt_of_le_of_lt (Nat.zero_le idx) hi) (Nat.pos_of_ne_zero hdz)))
        _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)
  have hother_sl : ∀ l < 2 * h.cur_vars.toNat, l ≠ src →
      WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk' l
        (watchOff wvec' l) (watchSize wvec' l) := fun l hl hls => by
    by_cases hld : l = dst
    · exact hld ▸ hsl (hb.other_slices dst hd_lt hd_ne)
    · have hlws := hows l hl hld; rw [hlws.1, hlws.2]
      exact watchSlice_relocate_same (Nat.le_refl _) (fun _ hr => hr) (hl_eq l hl hls hld)
        (hb.other_slices l hl hls)
  have hto1 : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h1 vs1 :=
    { base :=
        { hdr_step := step_trans' hb.hdr_step rfl
          bounds := denseHdrBounds_congr_watch hb.bounds rfl rfl rfl rfl rfl rfl
          lens := hl'
          nonactive_eq := get_set_nonact (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
            (get_set_nonact (.tail _ (.tail _ (.tail _ (.head _)))) hb.nonactive_eq)
          values_eq := hb.values_eq, trail_pref := hb.trail_pref, off_le_end := hb.off_le_end
          src_off := hsrc_ws.1.trans hb.src_off, src_sz := hsrc_ws.2.trans hb.src_sz
          end_le_wlen := hb.end_le_wlen, off_pos := hb.off_pos
          other_bounds := fun l hl hls =>
            wvec_shrink_bound (hws_all l hl).1 (hws_all l hl).2 (hb.other_bounds l hl hls)
          other_pos_off := fun l hl hls hp =>
            (hws_all l hl).1.symm ▸
              hb.other_pos_off l hl hls (Nat.lt_of_lt_of_le hp (hws_all l hl).2)
          disjoint_all := fun l1 l2 h1l h2l hne hp1 hp2 =>
            wvec_shrink_disj (hws_all l1 h1l).1 (hws_all l1 h1l).2
              (hws_all l2 h2l).1 (hws_all l2 h2l).2
              (hb.disjoint_all l1 l2 h1l h2l hne
                (Nat.lt_of_lt_of_le hp1 (hws_all l1 h1l).2)
                (Nat.lt_of_lt_of_le hp2 (hws_all l2 h2l).2))
          other_no_sent := fun l hl hls => watchSlice_ne_sentinel (hother_sl l hl hls)
          other_slices := hother_sl
          other_watch_ok := fun hdm l hl hls => by
            have h1 := hb.other_watch_ok hdm l hl hls
            by_cases hld : l = dst
            · subst hld
              have hs_sub := hsub_l (hb.other_slices l hl hls)
              exact ⟨(hs_sub.map _).nodup h1.1, fun pr hmem => h1.2 pr (hs_sub.mem hmem)⟩
            · have hlws := hows l hl hld
              change Spec.Arena.arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat)
                vs.arena h.oom h.cur_vars.toNat l
                (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))
              rw [hlws.1, hlws.2]
              rw [Proofs.Dense.arenaWatchLargePairs_congr_slice (hl_eq l hl hls hld)]
              exact h1 }
      off_le_p := hto.off_le_p, p_le_end := hto.p_le_end, red_le := hto.red_le
      src_pref := TombWatchSliceOk.mono (Nat.le_refl _) (fun _ hr => hr)
        (fun idx ha hi => hsrc_wstk idx ha
          (Nat.lt_of_lt_of_le (Nat.add_sub_of_le hto.off_le_p ▸ hi) hto.p_le_end))
        hto.src_pref
      src_rem := watchSlice_relocate_same (Nat.le_refl _) (fun _ hr => hr)
        (fun idx hi => hsrc_wstk (p + idx) (Nat.le_trans hto.off_le_p (Nat.le_add_right _ _))
          (add_idx_lt hi))
        hto.src_rem
      src_pairs_eq := by
        change arenaWatchLargePairs wstk' off (end_v - off) = _
        rw [Proofs.Dense.arenaWatchLargePairs_congr_slice
          fun idx hi => hsrc_wstk (off + idx) (Nat.le_add_right _ _) (add_idx_lt hi)]
        exact hto.src_pairs_eq }
  exact hto1.mark_tomb (wu' := wu') (tc' := tc') hp_lt hs_lt
    ((hsrc_wstk p hto.off_le_p hp_lt).trans hget) hfl

public theorem TransOuterInv.of_reduced0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hwat0 : DenseWatchLargeOk h0 vs0)
    (hdm0 : h0.dense_mode = 0#64) (hcl0 : h0.cur_level = 0#64)
    (hsrc : src < 2 * h0.cur_vars.toNat)
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p end_v 0 h vs) :
    CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs :=
  hi.base.toWitness_of_src_clean hw0 hdm0 hcl0
    (by rw [hi.base.src_off, hi.base.src_sz]; exact hi.src_full_tomb.to_watchSlice)
    (hi.base.src_watch_ok_of_pairs hwat0 hdm0 hsrc hi.src_pairs_eq)

/-! ## 3. Compaction Loop Invariant (`TransCompactInv`) -/

/-- Compaction loop invariant: `src` watch list `[off ..< q)` compacted from `[p ..< end_v)`. -/
public structure TransCompactInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (src off q p end_v reduced : Nat)
    (h : FullHdr) (vs : ArrVals) : Prop where
  base : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs
  q_range : off ≤ q ∧ q ≤ p ∧ p ≤ end_v
  red_le : p - q ≤ reduced
  comp_pref : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
    src off (q - off)
  comp_rem : TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
    src p (end_v - p) (reduced - (p - q))
  pairs_eq : arenaWatchLargePairs vs.watch_stk off (q - off) ++
      arenaWatchLargePairs vs.watch_stk p (end_v - p) =
    arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec src) (watchSize vs0.watch_vec src)

public theorem TransCompactInv.init {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p_old end_v reduced : Nat}
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p_old end_v reduced h vs) :
    TransCompactInv F0 F_cur h0 vs0 src off off off end_v reduced h vs :=
  { base := hi.base
    q_range := ⟨Nat.le_refl _, Nat.le_refl _, hi.base.off_le_end⟩
    red_le := Nat.sub_self off ▸ Nat.zero_le _
    comp_pref := Nat.sub_self off ▸ .empty
    comp_rem := by rw [Nat.sub_self, Nat.sub_zero]; exact hi.src_full_tomb
    pairs_eq := by rw [Nat.sub_self]; exact hi.src_pairs_eq }

public theorem TransCompactInv.step_tomb {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off q p end_v reduced : Nat} {w0 : BitVec 32}
    (hc : TransCompactInv F0 F_cur h0 vs0 src off q p end_v reduced h vs)
    (hp : p < end_v) (hget : vs.watch_stk[p]? = some w0) (htomb : w0 = 0xFFFFFFFF#32) :
    TransCompactInv F0 F_cur h0 vs0 src off q (p + 1) end_v reduced h vs := by
  have hstep := hc.comp_rem.inv_step (Nat.sub_pos_of_lt hp) hget
  subst htomb
  rw [ite_neg' tr_tomb_bin_flag, ite_pos' rfl] at hstep
  have hqr := hc.q_range; obtain ⟨hpos, htail⟩ := hstep
  have hred : reduced - (p - q) - 1 = reduced - (p + 1 - q) := by
    rw [Nat.sub_sub, ← Nat.sub_add_comm hqr.2.1]
  exact
    { hc with
      q_range := ⟨hqr.1, Nat.le_succ_of_le hqr.2.1, Nat.succ_le_of_lt hp⟩
      red_le := (Nat.sub_add_comm hqr.2.1).symm ▸ Nat.succ_le_of_lt (Nat.lt_of_sub_pos hpos)
      comp_rem := Nat.sub_sub end_v p 1 ▸ hred ▸ htail
      pairs_eq := by
        have h_eq : arenaWatchLargePairs vs.watch_stk p (end_v - p) =
            arenaWatchLargePairs vs.watch_stk (p + 1) (end_v - (p + 1)) := by
          rw [sub_eq_sub_succ_add1 hp, tr_arenaWatchLargePairs_succ, hget, Option.getD_some,
            ite_neg' tr_tomb_bin_flag]
        rw [← h_eq]; exact hc.pairs_eq }

public theorem TransCompactInv.step_bin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off q p end_v reduced : Nat} {w0 : BitVec 32}
    (hc : TransCompactInv F0 F_cur h0 vs0 src off q p end_v reduced h vs)
    (hp : p < end_v) (hsrc_lt : src < 2 * h.cur_vars.toNat)
    (hget : vs.watch_stk[p]? = some w0) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hflag : (w0 &&& 0x80000000#32) ≠ 0#32) :
    TransCompactInv F0 F_cur h0 vs0 src off (q + 1) (p + 1) end_v reduced h
      (vs.set .watch_stk (vs.watch_stk.set q w0)) := by
  have hstep := hc.comp_rem.inv_step (Nat.sub_pos_of_lt hp) hget
  rw [ite_neg' hflag, ite_neg' hne] at hstep
  obtain ⟨hlt, hent, htail⟩ := hstep
  have hqr := hc.q_range
  have hq_lt_end : q < end_v := Nat.lt_of_le_of_lt hqr.2.1 hp
  have hqlen : q < vs.watch_stk.length := hc.base.lt_wstk_len hq_lt_end
  let wstk' := vs.watch_stk.set q w0
  have hset_ne : ∀ idx, idx ≠ q → wstk'[idx]? = vs.watch_stk[idx]? :=
    fun idx hi => List.getElem?_set_ne hi.symm
  have hpref_old := watchSlice_relocate_same (p' := off) (Nat.le_refl _) (fun _ hr => hr)
    (fun idx hi => hset_ne (off + idx) (add_idx_ne hi).symm) hc.comp_pref
  have hpref := watchSlice_append hpref_old
    (by rw [Nat.add_sub_of_le hqr.1]
        exact .bin (List.getElem?_set_self hqlen) hflag hne hlt hent .empty)
  rw [← Nat.sub_add_comm hqr.1] at hpref
  exact
    { base := hc.base.frame_wstk_same hsrc_lt List.length_set
        (fun idx ho => hset_ne idx (ne_of_lt_or_ge hqr.1 hq_lt_end ho).symm)
      q_range := ⟨Nat.le_succ_of_le hqr.1, Nat.succ_le_succ hqr.2.1, Nat.succ_le_of_lt hp⟩
      red_le := (Nat.add_sub_add_right p 1 q).symm ▸ hc.red_le
      comp_pref := hpref
      comp_rem := by
        rw [Nat.add_sub_add_right]
        exact TombWatchSliceOk.mono (Nat.le_refl _) (fun _ hr => hr)
          (fun idx ha _ => hset_ne idx
            (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hqr.2.1) ha)))
          (Nat.sub_sub end_v p 1 ▸ htail)
      pairs_eq := by
        have h1 : arenaWatchLargePairs wstk' off (q + 1 - off) =
            arenaWatchLargePairs vs.watch_stk off (q - off) := by
          rw [Nat.sub_add_comm hqr.1, arenaWatchLargePairs_append_watch hpref_old,
            Nat.add_sub_of_le hqr.1, Proofs.Dense.arenaWatchLargePairs_congr_slice
              fun idx hi => hset_ne (off + idx) (add_idx_ne hi).symm]
          have hb1 : arenaWatchLargePairs wstk' q 1 = [] := by
            rw [tr_arenaWatchLargePairs_succ, List.getElem?_set_self hqlen, Option.getD_some,
              ite_neg' hflag]; rfl
          rw [hb1, List.append_nil]
        have h2 : arenaWatchLargePairs wstk' (p + 1) (end_v - (p + 1)) =
            arenaWatchLargePairs vs.watch_stk p (end_v - p) := by
          rw [sub_eq_sub_succ_add1 hp, tr_arenaWatchLargePairs_succ, hget, Option.getD_some,
            ite_neg' hflag]
          exact Proofs.Dense.arenaWatchLargePairs_congr_slice fun idx _ =>
            hset_ne (p + 1 + idx) (ne_add_of_lt (Nat.lt_succ_of_le hqr.2.1))
        change arenaWatchLargePairs wstk' off (q + 1 - off) ++
          arenaWatchLargePairs wstk' (p + 1) (end_v - (p + 1)) = _
        rw [h1, h2]; exact hc.pairs_eq }

public theorem TransCompactInv.step_large {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off q p end_v reduced : Nat} {w0 : BitVec 32}
    (hc : TransCompactInv F0 F_cur h0 vs0 src off q p end_v reduced h vs)
    (hp : p < end_v) (hsrc_lt : src < 2 * h.cur_vars.toNat)
    (hget : vs.watch_stk[p]? = some w0) (hflag : (w0 &&& 0x80000000#32) = 0#32) :
    p + 1 < end_v ∧ ∃ w1 : BitVec 32, vs.watch_stk[p + 1]? = some w1 ∧
      let wstk' := (vs.watch_stk.set q w0).set (q + 1) w1
      TransCompactInv F0 F_cur h0 vs0 src off (q + 2) (p + 2) end_v reduced h
        (vs.set .watch_stk wstk') := by
  have hstep := hc.comp_rem.inv_step (Nat.sub_pos_of_lt hp) hget
  rw [ite_pos' hflag] at hstep
  obtain ⟨hle, cr, hcr_get, hcr_lt, hcr_ref, htail⟩ := hstep
  have hqr := hc.q_range
  have hp2 : p + 2 ≤ end_v := Nat.add_comm 2 p ▸ Nat.add_le_of_le_sub (Nat.le_of_lt hp) hle
  have hp1 : p + 1 < end_v := Nat.lt_of_succ_le hp2
  refine ⟨hp1, cr, hcr_get, ?_⟩
  have hq_lt_end : q < end_v := Nat.lt_of_le_of_lt hqr.2.1 hp
  have hq1_lt_end : q + 1 < end_v := Nat.lt_of_le_of_lt (Nat.succ_le_succ hqr.2.1) hp1
  have hqlen : q < vs.watch_stk.length := hc.base.lt_wstk_len hq_lt_end
  have hq1len : q + 1 < (vs.watch_stk.set q w0).length :=
    List.length_set.symm ▸ hc.base.lt_wstk_len hq1_lt_end
  let wstk' := (vs.watch_stk.set q w0).set (q + 1) cr
  have hset_ne : ∀ idx, idx ≠ q → idx ≠ q + 1 → wstk'[idx]? = vs.watch_stk[idx]? :=
    fun idx h0n h1n => (List.getElem?_set_ne h1n.symm).trans (List.getElem?_set_ne h0n.symm)
  have hget_q : wstk'[q]? = some w0 :=
    (List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self q))).trans (List.getElem?_set_self hqlen)
  have hpref_old := watchSlice_relocate_same (p' := off) (Nat.le_refl _) (fun _ hr => hr)
    (fun idx hi => hset_ne (off + idx) (add_idx_ne hi).symm
      (Nat.ne_of_lt (Nat.lt_succ_of_lt (add_idx_lt hi)))) hc.comp_pref
  have hpref := watchSlice_append hpref_old
    (by rw [Nat.add_sub_of_le hqr.1]
        exact .large hget_q (List.getElem?_set_self hq1len) hflag hcr_lt hcr_ref .empty)
  rw [← Nat.sub_add_comm hqr.1] at hpref
  have hq_lt_p2 : q < p + 2 := Nat.lt_of_le_of_lt hqr.2.1 (Nat.lt_add_of_pos_right Nat.zero_lt_two)
  have hq1_lt_p2 : q + 1 < p + 2 := Nat.lt_succ_of_le (Nat.succ_le_succ hqr.2.1)
  exact
    { base := hc.base.frame_wstk_same hsrc_lt (by rw [List.length_set, List.length_set])
        (fun idx ho => hset_ne idx (ne_of_lt_or_ge hqr.1 hq_lt_end ho).symm
          (ne_of_lt_or_ge (Nat.le_succ_of_le hqr.1) hq1_lt_end ho).symm)
      q_range := ⟨Nat.le_trans hqr.1 (Nat.le_add_right q 2), Nat.add_le_add_right hqr.2.1 2, hp2⟩
      red_le := (Nat.add_sub_add_right p 2 q).symm ▸ hc.red_le
      comp_pref := hpref
      comp_rem := by
        rw [Nat.add_sub_add_right]
        exact TombWatchSliceOk.mono (Nat.le_refl _) (fun _ hr => hr)
          (fun idx ha _ => hset_ne idx (Nat.ne_of_gt (Nat.lt_of_lt_of_le hq_lt_p2 ha))
            (Nat.ne_of_gt (Nat.lt_of_lt_of_le hq1_lt_p2 ha)))
          (Nat.sub_sub end_v p 2 ▸ htail)
      pairs_eq := by
        have h1 : arenaWatchLargePairs wstk' off (q + 2 - off) =
            arenaWatchLargePairs vs.watch_stk off (q - off) ++ [(w0, cr)] := by
          rw [Nat.sub_add_comm hqr.1,
            Proofs.Dense.arenaWatchLargePairs_append_pair hpref_old
              (by rw [Nat.add_sub_of_le hqr.1]; exact hget_q)
              (by rw [Nat.add_sub_of_le hqr.1]; exact List.getElem?_set_self hq1len) hflag,
            Proofs.Dense.arenaWatchLargePairs_congr_slice
              fun idx hi => hset_ne (off + idx) (add_idx_ne hi).symm
                (Nat.ne_of_lt (Nat.lt_succ_of_lt (add_idx_lt hi)))]
        have h2 : arenaWatchLargePairs vs.watch_stk p (end_v - p) =
            (w0, cr) :: arenaWatchLargePairs wstk' (p + 2) (end_v - (p + 2)) := by
          rw [(sub_eq_sub_succ_add1 hp).trans (congrArg (· + 1) (sub_eq_sub_succ_add1 hp1)),
            tr_arenaWatchLargePairs_succ, hget, hcr_get, Option.getD_some,
            Option.getD_some, ite_pos' hflag]
          exact congrArg ((w0, cr) :: ·) (Proofs.Dense.arenaWatchLargePairs_congr_slice
            fun idx _ => hset_ne (p + 2 + idx) (ne_add_of_lt hq_lt_p2)
              (ne_add_of_lt hq1_lt_p2)).symm
        change arenaWatchLargePairs wstk' off (q + 2 - off) ++
          arenaWatchLargePairs wstk' (p + 2) (end_v - (p + 2)) = _
        rw [h1, ← hc.pairs_eq, h2, List.append_assoc, List.cons_append, List.nil_append] }

public theorem TransCompactInv.at_end {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off q end_v reduced : Nat}
    (hc : TransCompactInv F0 F_cur h0 vs0 src off q end_v end_v reduced h vs) :
    q = end_v - reduced ∧ off ≤ end_v - reduced ∧ end_v - reduced ≤ end_v ∧
    WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      src off (end_v - off - reduced) ∧
    arenaWatchLargePairs vs.watch_stk off (end_v - off - reduced) =
      arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec src)
        (watchSize vs0.watch_vec src) := by
  have hqr := hc.q_range
  have hz : reduced - (end_v - q) = 0 := (Nat.sub_self end_v ▸ hc.comp_rem).eq_zero_of_rem0
  have heq : end_v - q = reduced := Nat.le_antisymm hc.red_le (Nat.sub_eq_zero_iff_le.mp hz)
  have hq : q = end_v - reduced := by rw [← heq, Nat.sub_sub_self hqr.2.1]
  have hp := hc.comp_pref; have hpeq := hc.pairs_eq
  rw [Nat.sub_self] at hpeq
  change arenaWatchLargePairs vs.watch_stk off (q - off) ++ [] = _ at hpeq
  rw [List.append_nil, hq, Nat.sub_right_comm] at hpeq
  rw [hq, Nat.sub_right_comm] at hp
  exact ⟨hq, hq ▸ hqr.1, Nat.sub_le end_v reduced, hp, hpeq⟩

public theorem TransOuterBase.sentinel_fill_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off q_start q end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs)
    (hsrc_lt : src < 2 * h.cur_vars.toNat) (hq : off ≤ q_start ∧ q_start ≤ q ∧ q < end_v)
    (hsl : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      src off (q_start - off)) :
    let vs' := vs.set .watch_stk (vs.watch_stk.set q 0xFFFFFFFF#32)
    TransOuterBase F0 F_cur h0 vs0 src off end_v h vs' ∧
    WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena vs'.watch_stk
      src off (q_start - off) ∧
    arenaWatchLargePairs vs'.watch_stk off (q_start - off) =
      arenaWatchLargePairs vs.watch_stk off (q_start - off) := by
  intro vs'
  have hne_pref : ∀ idx < q_start - off, q ≠ off + idx :=
    fun idx hi => Nat.ne_of_gt (Nat.lt_of_lt_of_le (add_idx_lt hi) hq.2.1)
  exact ⟨hb.frame_wstk_same hsrc_lt List.length_set
      (fun idx ho => List.getElem?_set_ne (ne_of_lt_or_ge (Nat.le_trans hq.1 hq.2.1) hq.2.2 ho)),
    watchSlice_relocate_same (p' := off) (Nat.le_refl _) (fun _ hr => hr)
      (fun idx hi => List.getElem?_set_ne (hne_pref idx hi)) hsl,
    Proofs.Dense.arenaWatchLargePairs_congr_slice fun idx hi =>
      List.getElem?_set_ne (hne_pref idx hi)⟩

public theorem TransOuterBase.of_compact_done {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v reduced : Nat}
    {wu' nb' : BitVec 64}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hwat0 : DenseWatchLargeOk h0 vs0)
    (hdm0 : h0.dense_mode = 0#64) (hcl0 : h0.cur_level = 0#64)
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs)
    (hsrc_lt : src < 2 * h.cur_vars.toNat) (hred : reduced ≤ end_v - off)
    (hsl : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      src off (end_v - off - reduced))
    (hpairs : arenaWatchLargePairs vs.watch_stk off (end_v - off - reduced) =
      arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec src)
        (watchSize vs0.watch_vec src)) :
    let new_sz := BitVec.ofNat 32 ((end_v - off) - reduced)
    let h' := (h.set_wusable wu').set_num_binary nb'
    let vs' := vs.set .watch_vec (vs.watch_vec.set (2 * src + 1) new_sz)
    TransLitHdrStep h0 h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' transLitArrs vs' ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ DenseWatchLargeOk h' vs' := by
  intro new_sz h' vs'
  have hnw : new_sz.toNat = end_v - off - reduced := by
    dsimp only [new_sz]; rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _)
      (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hb.end_le_wlen hb.bounds.wlen_le)))
      hb.bounds.wcap_lt) (d_true rfl))
  have hwv_len : 2 * src + 1 < vs.watch_vec.length :=
    (hb.lens .watch_vec (by decide)).symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hsrc_lt))
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hb.bounds.cur_vars_le))
  have hwv_even : ∀ l < 2 * h.cur_vars.toNat,
      watchOff vs'.watch_vec l = watchOff vs.watch_vec l := fun l _ =>
    congrArg (fun o : Option (BitVec 32) => (o.getD 0#32).toNat) (List.getElem?_set_ne fun he => by
      have hm := congrArg (· % 2) he; rw [Nat.mul_add_mod, Nat.mul_mod_right] at hm; cases hm)
  have hwv_odd_ne : ∀ l < 2 * h.cur_vars.toNat, l ≠ src →
      watchSize vs'.watch_vec l = watchSize vs.watch_vec l := fun l _ hls =>
    congrArg (fun o : Option (BitVec 32) => (o.getD 0#32).toNat) (List.getElem?_set_ne fun he =>
      hls.symm (Nat.mul_left_cancel Nat.zero_lt_two (Nat.succ.inj he)))
  have hsrc_off' : watchOff vs'.watch_vec src = off := (hwv_even src hsrc_lt).trans hb.src_off
  have hsrc_sz' : watchSize vs'.watch_vec src = end_v - off - reduced := by
    unfold watchSize
    change ((vs.watch_vec.set (2 * src + 1) new_sz)[2 * src + 1]?.getD 0#32).toNat = _
    rw [List.getElem?_set_self hwv_len, Option.getD_some, hnw]
  have hsl' : WatchSliceOk F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena vs'.watch_stk
      src (watchOff vs'.watch_vec src) (watchSize vs'.watch_vec src) := by
    rw [hsrc_off', hsrc_sz']
    exact watchSlice_relocate_same (Nat.le_refl _) (fun _ hr => hr) (fun _ _ => rfl) hsl
  have hws : ∀ l < 2 * h.cur_vars.toNat,
      watchOff vs'.watch_vec l = watchOff vs.watch_vec l ∧
      watchSize vs'.watch_vec l ≤ watchSize vs.watch_vec l := fun l hl => by
    by_cases hls : l = src
    · subst hls; rw [hsrc_off', hsrc_sz', hb.src_off, hb.src_sz]; exact ⟨rfl, Nat.sub_le _ _⟩
    · exact ⟨hwv_even l hl, (hwv_odd_ne l hl hls) ▸ Nat.le_refl _⟩
  have hst' : TransLitHdrStep h0 h' := step_trans' hb.hdr_step rfl
  have hbnds' : DenseHdrBounds h' := denseHdrBounds_congr_watch hb.bounds rfl rfl rfl rfl rfl rfl
  have hlens' : ArrLensOk h' transLitArrs vs' :=
    arrLensOk_congr_hdr rfl (arrLensOk_set hb.lens List.length_set)
  have hb' : TransOuterBase F0 F_cur h0 vs0 src off (end_v - reduced) h' vs' :=
    { hdr_step := hst', bounds := hbnds', lens := hlens'
      nonactive_eq := get_set_nonact (.tail _ (.tail _ (.tail _ (.head _)))) hb.nonactive_eq
      values_eq := hb.values_eq, trail_pref := hb.trail_pref
      off_le_end := Nat.le_sub_of_add_le
        (Nat.add_comm reduced off ▸ Nat.add_le_of_le_sub hb.off_le_end hred)
      src_off := hsrc_off', src_sz := hsrc_sz'.trans (Nat.sub_right_comm end_v off reduced)
      end_le_wlen := Nat.le_trans (Nat.sub_le end_v reduced) hb.end_le_wlen, off_pos := hb.off_pos
      other_bounds := fun l hl hls =>
        wvec_shrink_bound (hws l hl).1 (hws l hl).2 (hb.other_bounds l hl hls)
      other_pos_off := fun l hl hls hp =>
        (hws l hl).1.symm ▸ hb.other_pos_off l hl hls (Nat.lt_of_lt_of_le hp (hws l hl).2)
      disjoint_all := fun l1 l2 h1l h2l hne hp1 hp2 =>
        wvec_shrink_disj (hws l1 h1l).1 (hws l1 h1l).2 (hws l2 h2l).1 (hws l2 h2l).2
          (hb.disjoint_all l1 l2 h1l h2l hne
            (Nat.lt_of_lt_of_le hp1 (hws l1 h1l).2) (Nat.lt_of_lt_of_le hp2 (hws l2 h2l).2))
      other_no_sent := fun l hl hls => by
        rw [hwv_even l hl, hwv_odd_ne l hl hls]; exact hb.other_no_sent l hl hls
      other_slices := fun l hl hls => by
        rw [hwv_even l hl, hwv_odd_ne l hl hls]
        exact watchSlice_relocate_same (Nat.le_refl _) (fun _ hr => hr)
          (fun _ _ => rfl) (hb.other_slices l hl hls)
      other_watch_ok := fun hdm l hl hls => by
        rw [hwv_even l hl, hwv_odd_ne l hl hls]; exact hb.other_watch_ok hdm l hl hls }
  exact ⟨hst', hbnds', hlens', hb'.toWitness_of_src_clean hw0 hdm0 hcl0 hsl'
    (hb'.src_watch_ok_of_pairs hwat0 hdm0 (hb.cur_vars_eq ▸ hsrc_lt)
      (by change arenaWatchLargePairs vs.watch_stk off (end_v - reduced - off) = _
          rw [Nat.sub_right_comm]; exact hpairs))⟩

/-! ## 4. BFS & Rollback Invariant (`TransUnrollInv`) -/

/-- Unroll/BFS invariant for `kissat_transitive_reduce_literal`. -/
public structure TransUnrollInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (h_pre : FullHdr) (vs_pre : ArrVals)
    (src saved : Nat) (h : FullHdr) (vs : ArrVals) : Prop where
  hdr_eq : h = h_pre.set_trail_end h.trail_end
  bounds : DenseHdrBounds h
  lens : ArrLensOk h transLitArrs vs
  arrs_eq : ∀ a, a ≠ .values → a ≠ .trail → vs a = vs_pre a
  saved_eq : saved = h_pre.trail_end.toNat
  saved_le_te : saved ≤ h.trail_end.toNat
  trl_pres : ∀ i < saved, vs.trail[i]? = vs_pre.trail[i]?
  vals_pres : ∀ l < 2 * h_pre.cur_vars.toNat,
    vs_pre.values[l]?.getD 0#8 ≠ 0#8 → vs.values[l]?.getD 0#8 = vs_pre.values[l]?.getD 0#8
  vals_hi_pres : ∀ l, 2 * h_pre.cur_vars.toNat ≤ l → vs.values[l]? = vs_pre.values[l]?
  bfs_trl_inv : ∀ i, saved ≤ i → i < h.trail_end.toNat →
    ∃ l : BitVec 32, vs.trail[i]? = some l ∧ l.toNat < 2 * h_pre.cur_vars.toNat ∧
      vs_pre.values[l.toNat]?.getD 0#8 = 0#8 ∧ vs.values[l.toNat]?.getD 0#8 = 1#8 ∧
      vs.values[l.toNat ^^^ 1]?.getD 0#8 = 0xFF#8 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [src, l.toNat])
  bfs_vars_nodup : ∀ i j, saved ≤ i → i < j → j < h.trail_end.toNat →
    (vs.trail[i]?.getD 0#32).toNat / 2 ≠ (vs.trail[j]?.getD 0#32).toNat / 2
  vals_only_trl : ∀ l < 2 * h_pre.cur_vars.toNat,
    vs_pre.values[l]?.getD 0#8 = 0#8 → vs.values[l]?.getD 0#8 ≠ 0#8 →
    ∃ i, saved ≤ i ∧ i < h.trail_end.toNat ∧
      ((vs.trail[i]?.getD 0#32).toNat = l ∨ (vs.trail[i]?.getD 0#32).toNat ^^^ 1 = l)

private theorem TransUnrollInv.bfs_var_ne_of_zero {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved ot i : Nat}
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hzero : vs.values[ot]?.getD 0#8 = 0#8) (hi1 : saved ≤ i) (hi2 : i < h.trail_end.toNat) :
    (vs.trail[i]?.getD 0#32).toNat / 2 ≠ ot / 2 := by
  intro heq; obtain ⟨lit, hget, _, _, hv1, hvff, _⟩ := hu.bfs_trl_inv i hi1 hi2
  rw [getD32_toNat_of_some hget] at heq
  rcases (litVar_eq_iff _ _).mp heq with hl | hl
  · rw [hl, hzero] at hv1; cases hv1
  · change lit.toNat = ot ^^^ 1 at hl
    rw [show lit.toNat ^^^ 1 = ot by rw [hl]; exact litNeg_litNeg ot, hzero] at hvff; cases hvff

public theorem TransUnrollInv.vals_domain {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved l : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hpre_vals : vs_pre.values = vs0.values)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hl : l < 2 * h_pre.cur_vars.toNat) :
    vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
    vs.values[l]?.getD 0#8 = 0xFF#8 := by
  by_cases h0v : vs_pre.values[l]?.getD 0#8 = 0#8
  · by_cases hcur : vs.values[l]?.getD 0#8 = 0#8; · exact Or.inl hcur
    obtain ⟨i, hi1, hi2, he⟩ := hu.vals_only_trl l hl h0v hcur
    obtain ⟨lit, hget, _, _, hv1, hvff, _⟩ := hu.bfs_trl_inv i hi1 hi2
    rw [getD32_toNat_of_some hget] at he
    rcases he with rfl | rfl <;> first | exact Or.inr (Or.inl hv1) | exact Or.inr (Or.inr hvff)
  · rw [hu.vals_pres l hl h0v, hpre_vals]; exact hw0.vals_domain l (hpre_cv ▸ hl)

public theorem TransUnrollInv.trail_end_lt_of_unassigned {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved ot : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hpre_vals : vs_pre.values = vs0.values)
    (hpre_te : h_pre.trail_end = h0.trail_end)
    (hpre_trl : ∀ i < h0.trail_end.toNat, vs_pre.trail[i]? = vs0.trail[i]?)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hot : ot < 2 * h_pre.cur_vars.toNat) (hzero : vs.values[ot]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h_pre.cur_vars.toNat := by
  have hs_te : saved = h0.trail_end.toNat := by rw [hu.saved_eq, hpre_te]
  have htr : ∀ i < saved, (vs.trail[i]?.getD 0#32).toNat = (vs0.trail[i]?.getD 0#32).toNat :=
    fun i hi => by rw [hu.trl_pres i hi, hpre_trl i (hs_te ▸ hi)]
  have hcross : ∀ a b, a < saved → saved ≤ b → b < h.trail_end.toNat →
      (vs.trail[a]?.getD 0#32).toNat / 2 ≠ (vs.trail[b]?.getD 0#32).toNat / 2 := by
    intro a b ha hb1 hb2 hij
    obtain ⟨lit, hget, hlt, hpre0, _, _, _⟩ := hu.bfs_trl_inv b hb1 hb2
    have hta := hw0.trail_vals_true a (hs_te ▸ ha)
    rw [htr a ha, getD32_toNat_of_some hget] at hij
    rcases (litVar_eq_iff _ _).mp hij.symm with heq | heq
    · rw [← heq, ← hpre_vals, hpre0] at hta; cases hta
    · have hf := (hw0.vals_neg_iff _ (hpre_cv ▸ hlt)).mpr
        (by rw [show lit.toNat ^^^ 1 = (vs0.trail[a]?.getD 0#32).toNat by
          rw [heq]; exact litNeg_litNeg _]; exact hta)
      rw [← hpre_vals, hpre0] at hf; cases hf
  refine inj_lt_of_missing (fun i => (vs.trail[i]?.getD 0#32).toNat / 2) ?_ ?_
    (Nat.div_lt_of_lt_mul hot) ?_
  · intro i j hi hj hij
    by_cases his : i < saved <;> by_cases hjs : j < saved
    · rw [htr i his, htr j hjs] at hij
      exact hw0.trail_vars_nodup i j (hs_te ▸ his) (hs_te ▸ hjs) hij
    · exact False.elim (hcross i j his (Nat.le_of_not_lt hjs) hj hij)
    · exact False.elim (hcross j i hjs (Nat.le_of_not_lt his) hi hij.symm)
    · rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (hu.bfs_vars_nodup i j (Nat.le_of_not_lt his) hlt hj hij)
      · rfl
      · exact False.elim (hu.bfs_vars_nodup j i (Nat.le_of_not_lt hjs) hgt hi hij.symm)
  · intro i hi
    by_cases his : i < saved
    · rw [htr i his, hpre_cv]; exact Nat.div_lt_of_lt_mul (hw0.trail_lits_lt i (hs_te ▸ his))
    · obtain ⟨_, hget, hlt, _⟩ := hu.bfs_trl_inv i (Nat.le_of_not_lt his) hi
      rw [getD32_toNat_of_some hget]; exact Nat.div_lt_of_lt_mul hlt
  · intro i hi hij
    by_cases his : i < saved
    · have hpre_nz : vs_pre.values[ot]?.getD 0#8 ≠ 0#8 := by
        rw [hpre_vals]; intro hz; rw [htr i his] at hij
        have hta := hw0.trail_vals_true i (hs_te ▸ his)
        rcases (litVar_eq_iff _ _).mp hij with heq | heq
        · rw [heq, hz] at hta; cases hta
        · change (vs0.trail[i]?.getD 0#32).toNat = ot ^^^ 1 at heq
          have hneg := (hw0.vals_neg_iff ot (hpre_cv ▸ hot)).mpr (by rw [← heq]; exact hta)
          rw [hz] at hneg; cases hneg
      rw [hu.vals_pres ot hot hpre_nz] at hzero; exact hpre_nz hzero
    · exact hu.bfs_var_ne_of_zero hzero (Nat.le_of_not_lt his) hi hij

private theorem pre_xor_zero {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre : FullHdr} {vs0 vs_pre : ArrVals} {l : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hpv : vs_pre.values = vs0.values) (hpcv : h_pre.cur_vars = h0.cur_vars)
    (hl : l < 2 * h_pre.cur_vars.toNat) (h0v : vs_pre.values[l]?.getD 0#8 = 0#8) :
    vs_pre.values[l ^^^ 1]?.getD 0#8 = 0#8 := by
  rw [hpv] at h0v ⊢
  rcases hw0.vals_domain (l ^^^ 1) (hpcv ▸ xor1_lt_two_mul hl) with h0 | h1 | hff
  · exact h0
  · have hneg := (hw0.vals_neg_iff l (hpcv ▸ hl)).mpr h1; rw [h0v] at hneg; cases hneg
  · have hneg := (hw0.vals_neg_iff (l ^^^ 1) (hpcv ▸ xor1_lt_two_mul hl)).mp hff
    change vs0.values[(l ^^^ 1) ^^^ 1]?.getD 0#8 = 1#8 at hneg
    rw [show (l ^^^ 1) ^^^ 1 = l from litNeg_litNeg l, h0v] at hneg; cases hneg

public theorem TransUnrollInv.init {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre : FullHdr} {vs0 vs_pre : ArrVals} {src : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hb_pre : DenseHdrBounds h_pre)
    (hl_pre : ArrLensOk h_pre transLitArrs vs_pre)
    (hpre_vals : vs_pre.values = vs0.values) (hpre_te : h_pre.trail_end = h0.trail_end)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars)
    (hsrc_lt : src < 2 * h_pre.cur_vars.toNat) (hsrc0 : vs_pre.values[src]?.getD 0#8 = 0#8) :
    let saved := h_pre.trail_end.toNat; let not_src := src ^^^ 1
    let vals2 := (vs_pre.values.set not_src 1#8).set src 0xFF#8
    let trl1 := vs_pre.trail.set saved (BitVec.ofNat 32 not_src)
    let h' := h_pre.set_trail_end (h_pre.trail_end + 1#64)
    let vs' := (vs_pre.set .values vals2).set .trail trl1
    saved < h_pre.cur_vars.toNat ∧
    TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h' vs' ∧
    saved < h'.trail_end.toNat := by
  intro saved not_src vals2 trl1 h' vs'
  have hte_lt : saved < h_pre.cur_vars.toNat := by
    rw [show saved = h_pre.trail_end.toNat from rfl, hpre_te, hpre_cv]
    exact coreWitnessInv_trail_end_lt_of_unassigned hw0 (hpre_cv ▸ hsrc_lt) (hpre_vals ▸ hsrc0)
  have hnot_lt : not_src < 2 * h_pre.cur_vars.toNat := xor1_lt_two_mul hsrc_lt
  have hnot0 := pre_xor_zero hw0 hpre_vals hpre_cv hsrc_lt hsrc0
  have hmx := hb_pre.cur_vars_le
  have hsrc_vlen : src < vs_pre.values.length :=
    (hl_pre .values mem_lit_vals).symm ▸ Nat.lt_of_lt_of_le hsrc_lt (Nat.mul_le_mul_left 2 hmx)
  have hnot_vlen : not_src < vs_pre.values.length :=
    (hl_pre .values mem_lit_vals).symm ▸ Nat.lt_of_lt_of_le hnot_lt (Nat.mul_le_mul_left 2 hmx)
  have hsvd_tlen : saved < vs_pre.trail.length :=
    (hl_pre .trail mem_lit_trl).symm ▸ Nat.lt_of_lt_of_le hte_lt hmx
  have hbv_not : (BitVec.ofNat 32 not_src).toNat = not_src :=
    tr_bv32_ofNat_eq (two_mul_lt_pow32_of_db
      (Nat.lt_of_lt_of_le hnot_lt (Nat.mul_le_mul_left 2 hmx)) hb_pre.max_vars_lt)
  obtain ⟨hte1, hb'⟩ := denseHdrBounds_set_te_add1 hb_pre hte_lt
  refine ⟨hte_lt,
    { hdr_eq := rfl, bounds := hb'
      lens := arrLensOk_set_vals_trl hl_pre (by rw [List.length_set, List.length_set])
        List.length_set
      arrs_eq := fun a hv ht => by
        rw [ArrVals.get_set_ne _ ht trl1, ArrVals.get_set_ne vs_pre hv vals2]
      saved_eq := rfl, saved_le_te := hte1.symm ▸ Nat.le_succ saved
      trl_pres := fun i hi => List.getElem?_set_ne (Nat.ne_of_gt hi)
      vals_pres := vals_pres_set2 hnot0 hsrc0 fun _ _ _ => rfl
      vals_hi_pres := fun _ hl => getElem?_set2_ne_of_lt hnot_lt hsrc_lt hl
      bfs_trl_inv := fun i hi1 hi2 => by
        have hi2' : i < saved + 1 := hte1 ▸ hi2
        have hi : i = saved := Nat.le_antisymm (Nat.lt_succ_iff.mp hi2') hi1
        subst hi
        refine ⟨BitVec.ofNat 32 not_src, List.getElem?_set_self hsvd_tlen,
          hbv_not.symm ▸ hnot_lt, hbv_not.symm ▸ hnot0,
          hbv_not.symm ▸ getD_set2_first (litNeg_ne_self src).symm hnot_vlen, ?_,
          hbv_not.symm ▸ entails_pair_taut src⟩
        rw [hbv_not, show (src ^^^ 1) ^^^ 1 = src from litNeg_litNeg src]
        exact getD_set2_second hsrc_vlen
      bfs_vars_nodup := fun _ _ hi1 hij hj2 =>
        have hj2' : _ < saved + 1 := hte1 ▸ hj2
        absurd (Nat.lt_of_le_of_lt hi1 hij) (Nat.not_lt_of_ge (Nat.lt_succ_iff.mp hj2'))
      vals_only_trl := fun l _ hpre0 hcur => by
        have hmem : l = not_src ∨ l = src := Classical.byContradiction fun hc =>
          hcur ((getD_set2_ne (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h))).trans hpre0)
        have hg : (trl1[saved]?.getD 0#32).toNat = not_src :=
          (getD32_toNat_of_some (List.getElem?_set_self hsvd_tlen)).trans hbv_not
        refine ⟨saved, Nat.le_refl _, hte1.symm ▸ Nat.lt_succ_self saved, ?_⟩
        change (trl1[saved]?.getD 0#32).toNat = l ∨ (trl1[saved]?.getD 0#32).toNat ^^^ 1 = l
        rw [hg]
        exact hmem.elim (fun h1 => Or.inl h1.symm)
          fun h1 => Or.inr (by rw [h1]; exact litNeg_litNeg src) },
    hte1.symm ▸ Nat.lt_succ_self saved⟩

public theorem TransUnrollInv.push {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved ot : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hpre_vals : vs_pre.values = vs0.values)
    (hpre_te : h_pre.trail_end = h0.trail_end)
    (hpre_trl : ∀ i < h0.trail_end.toNat, vs_pre.trail[i]? = vs0.trail[i]?)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hot : ot < 2 * h_pre.cur_vars.toNat) (hzero : vs.values[ot]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [src, ot])) :
    let te := h.trail_end.toNat; let vals2 := (vs.values.set ot 1#8).set (ot ^^^ 1) 0xFF#8
    let trl1 := vs.trail.set te (BitVec.ofNat 32 ot)
    let h' := h.set_trail_end (h.trail_end + 1#64)
    let vs' := (vs.set .values vals2).set .trail trl1
    te < h_pre.cur_vars.toNat ∧
    TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h' vs' := by
  intro te vals2 trl1 h' vs'
  have hte_lt := hu.trail_end_lt_of_unassigned hw0 hpre_vals hpre_te hpre_trl hpre_cv hot hzero
  have hnot_lt : ot ^^^ 1 < 2 * h_pre.cur_vars.toNat := xor1_lt_two_mul hot
  have hpre_ot0 : vs_pre.values[ot]?.getD 0#8 = 0#8 := Classical.byContradiction fun hnz => by
    rw [hu.vals_pres ot hot hnz] at hzero; exact hnz hzero
  have hpre_not0 := pre_xor_zero hw0 hpre_vals hpre_cv hot hpre_ot0
  have hcv_eq : h.cur_vars = h_pre.cur_vars := by rw [hu.hdr_eq]; rfl
  have hmv_eq : h.max_vars = h_pre.max_vars := by rw [hu.hdr_eq]; rfl
  have hmx : h_pre.cur_vars.toNat ≤ h_pre.max_vars.toNat := hcv_eq ▸ hmv_eq ▸ hu.bounds.cur_vars_le
  have hv_len : vs.values.length = 2 * h_pre.max_vars.toNat := hmv_eq ▸ hu.lens .values mem_lit_vals
  have htrl_len : vs.trail.length = h_pre.max_vars.toNat := hmv_eq ▸ hu.lens .trail mem_lit_trl
  have hot_vlen : ot < vs.values.length :=
    hv_len.symm ▸ Nat.lt_of_lt_of_le hot (Nat.mul_le_mul_left 2 hmx)
  have hnot_vlen : ot ^^^ 1 < vs.values.length :=
    hv_len.symm ▸ Nat.lt_of_lt_of_le hnot_lt (Nat.mul_le_mul_left 2 hmx)
  have hte_tlen : te < vs.trail.length := htrl_len.symm ▸ Nat.lt_of_lt_of_le hte_lt hmx
  have hbv_ot : (BitVec.ofNat 32 ot).toNat = ot :=
    tr_bv32_ofNat_eq (two_mul_lt_pow32_of_db
      (Nat.lt_of_lt_of_le hot (Nat.mul_le_mul_left 2 hmx)) (hmv_eq ▸ hu.bounds.max_vars_lt))
  obtain ⟨hte1, hb'⟩ := denseHdrBounds_set_te_add1 hu.bounds (hcv_eq.symm ▸ hte_lt)
  have htrl_te : (trl1[te]?.getD 0#32).toNat = ot :=
    (getD32_toNat_of_some (List.getElem?_set_self hte_tlen)).trans hbv_ot
  refine ⟨hte_lt,
    { hdr_eq := by dsimp only [h']; rw [hu.hdr_eq]; rfl
      bounds := hb'
      lens := arrLensOk_set_vals_trl hu.lens (by rw [List.length_set, List.length_set])
        List.length_set
      arrs_eq := fun a hv ht => by
        rw [ArrVals.get_set_ne _ ht trl1, ArrVals.get_set_ne vs hv vals2]; exact hu.arrs_eq a hv ht
      saved_eq := hu.saved_eq, saved_le_te := hte1.symm ▸ Nat.le_succ_of_le hu.saved_le_te
      trl_pres := fun i hi =>
        (List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hu.saved_le_te))).trans
          (hu.trl_pres i hi)
      vals_pres := vals_pres_set2 hpre_ot0 hpre_not0 hu.vals_pres
      vals_hi_pres := fun l hl =>
        (getElem?_set2_ne_of_lt hot hnot_lt hl).trans (hu.vals_hi_pres l hl)
      bfs_trl_inv := fun i hi1 hi2 => by
        by_cases hit : i = te
        · subst hit
          exact ⟨BitVec.ofNat 32 ot, List.getElem?_set_self hte_tlen,
            hbv_ot.symm ▸ hot, hbv_ot.symm ▸ hpre_ot0,
            hbv_ot.symm ▸ getD_set2_first (litNeg_ne_self ot) hot_vlen,
            hbv_ot.symm ▸ getD_set2_second hnot_vlen, hbv_ot.symm ▸ hent⟩
        · have hi2_lt : i < te + 1 := hte1 ▸ hi2
          have hi2' : i < te := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi2_lt) hit
          obtain ⟨lit, hget, hlt, hp0, hv1, hvff, he⟩ := hu.bfs_trl_inv i hi1 hi2'
          obtain ⟨hne1, hne2, hne3, hne4⟩ :=
            var_ne_xor_pair (getD32_toNat_of_some hget ▸ hu.bfs_var_ne_of_zero hzero hi1 hi2')
          exact ⟨lit, (List.getElem?_set_ne (Ne.symm hit)).trans hget, hlt, hp0,
            (getD_set2_ne hne1 hne2).trans hv1, (getD_set2_ne hne3 hne4).trans hvff, he⟩
      bfs_vars_nodup := fun i j hi1 hij hj2 => by
        have hj2' : j < te + 1 := hte1 ▸ hj2
        have hj_le : j ≤ te := Nat.lt_succ_iff.mp hj2'
        have hg1 : (trl1[i]?.getD 0#32).toNat = (vs.trail[i]?.getD 0#32).toNat := by
          rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hij hj_le))]
        change (trl1[i]?.getD 0#32).toNat / 2 ≠ (trl1[j]?.getD 0#32).toNat / 2
        by_cases hje : j = te
        · subst hje; rw [hg1, htrl_te]; exact hu.bfs_var_ne_of_zero hzero hi1 hij
        · have hg2 : (trl1[j]?.getD 0#32).toNat = (vs.trail[j]?.getD 0#32).toNat := by
            rw [List.getElem?_set_ne (Ne.symm hje)]
          rw [hg1, hg2]; exact hu.bfs_vars_nodup i j hi1 hij (Nat.lt_of_le_of_ne hj_le hje)
      vals_only_trl := fun l hl hpre0 hcur => by
        by_cases hmem : l = ot ∨ l = ot ^^^ 1
        · refine ⟨te, hu.saved_le_te, hte1.symm ▸ Nat.lt_succ_self te, ?_⟩
          change (trl1[te]?.getD 0#32).toNat = l ∨ (trl1[te]?.getD 0#32).toNat ^^^ 1 = l
          rw [htrl_te]; exact Or.imp Eq.symm Eq.symm hmem
        · have hcur' : vs.values[l]?.getD 0#8 ≠ 0#8 :=
            (getD_set2_ne (fun h => hmem (Or.inl h)) (fun h => hmem (Or.inr h))).symm ▸ hcur
          obtain ⟨i, hi1, hi2, hw⟩ := hu.vals_only_trl l hl hpre0 hcur'
          have hg : (trl1[i]?.getD 0#32).toNat = (vs.trail[i]?.getD 0#32).toNat := by
            rw [List.getElem?_set_ne (Nat.ne_of_gt hi2)]
          refine ⟨i, hi1, hte1.symm ▸ Nat.lt_succ_of_lt hi2, ?_⟩
          change (trl1[i]?.getD 0#32).toNat = l ∨ (trl1[i]?.getD 0#32).toNat ^^^ 1 = l
          rwa [hg] }⟩

public theorem TransUnrollInv.entails_src_of_falsified {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved ot : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hcl0 : h0.cur_level = 0#64)
    (hpre_vals : vs_pre.values = vs0.values)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hot : ot < 2 * h_pre.cur_vars.toNat) (hfals : vs.values[ot]?.getD 0#8 = 0xFF#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [src, ot])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [src]) := by
  by_cases hp0 : vs_pre.values[ot]?.getD 0#8 = 0#8
  · obtain ⟨i, hi1, hi2, hmem⟩ := hu.vals_only_trl ot hot hp0 (fun h => by rw [hfals] at h; cases h)
    obtain ⟨lit, hget, _, _, hv1, _, hent_lit⟩ := hu.bfs_trl_inv i hi1 hi2
    rw [getD32_toNat_of_some hget] at hmem
    rcases hmem with rfl | hneg
    · rw [hfals] at hv1; cases hv1
    · rw [show lit.toNat = ot ^^^ 1 by rw [← hneg]; exact (litNeg_litNeg _).symm] at hent_lit
      exact entails_pair_collapse hent hent_lit
  · have hpre_ff : vs0.values[ot]?.getD 0#8 = 0xFF#8 := by
      rw [← hpre_vals, ← hu.vals_pres ot hot hp0, hfals]
    have hnot_lt := xor1_lt_two_mul hot
    have hpre_t : vs0.values[ot ^^^ 1]?.getD 0#8 = 1#8 :=
      (hw0.vals_neg_iff ot (hpre_cv ▸ hot)).mp hpre_ff
    have hcl_nat : h0.cur_level.toNat = 0 := by rw [hcl0]; rfl
    have hl0 : (vs0.level[(ot ^^^ 1) / 2]?.getD 0#32).toNat = 0 :=
      Nat.le_zero.mp (hcl_nat ▸ hw0.vals_lvl_le (ot ^^^ 1) (hpre_cv ▸ hnot_lt) hpre_t)
    exact entails_unit_resolve_pair hent
      (hw0.vals_level0_sound (ot ^^^ 1) (hpre_cv ▸ hnot_lt) hpre_t hl0)

public theorem TransUnrollInv.unroll_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hpre_vals : vs_pre.values = vs0.values)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars) (hb_pre : DenseHdrBounds h_pre)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hgt : saved < h.trail_end.toNat) :
    let te' := h.trail_end.toNat - 1
    ∃ ul : BitVec 32, vs.trail[te']? = some ul ∧ ul.toNat < 2 * h_pre.cur_vars.toNat ∧
      let vals2 := (vs.values.set ul.toNat 0#8).set (ul.toNat ^^^ 1) 0#8
      let h' := h.set_trail_end (h.trail_end - 1#64)
      let vs' := vs.set .values vals2
      TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h' vs' := by
  intro te'
  have hsvd_le : saved ≤ te' := Nat.le_sub_one_of_lt hgt
  have hte'_lt : te' < h.trail_end.toNat :=
    Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le saved) hgt) Nat.zero_lt_one
  obtain ⟨ul, hget, hult, hp0, _, _, _⟩ := hu.bfs_trl_inv te' hsvd_le hte'_lt
  refine ⟨ul, hget, hult, ?_⟩
  intro vals2 h' vs'
  have hnot_lt : ul.toNat ^^^ 1 < 2 * h_pre.cur_vars.toNat := xor1_lt_two_mul hult
  have hpre_not0 := pre_xor_zero hw0 hpre_vals hpre_cv hult hp0
  have hcv_eq : h.cur_vars = h_pre.cur_vars := by rw [hu.hdr_eq]; rfl
  have hmv_eq : h.max_vars = h_pre.max_vars := by rw [hu.hdr_eq]; rfl
  have hmx : h_pre.cur_vars.toNat ≤ h_pre.max_vars.toNat := hcv_eq ▸ hmv_eq ▸ hu.bounds.cur_vars_le
  have hv_len : vs.values.length = 2 * h_pre.max_vars.toNat := hmv_eq ▸ hu.lens .values mem_lit_vals
  have hul_vlen : ul.toNat < vs.values.length :=
    hv_len.symm ▸ Nat.lt_of_lt_of_le hult (Nat.mul_le_mul_left 2 hmx)
  have hnot_vlen : ul.toNat ^^^ 1 < vs.values.length :=
    hv_len.symm ▸ Nat.lt_of_lt_of_le hnot_lt (Nat.mul_le_mul_left 2 hmx)
  have hte_sub : (h.trail_end - 1#64).toNat = te' :=
    tr_bv64_sub1 fun hz => Nat.not_lt_zero saved (by rw [hz] at hgt; exact hgt)
  have hmiss : ∀ i, saved ≤ i → i < te' →
      (vs.trail[i]?.getD 0#32).toNat / 2 ≠ ul.toNat / 2 := fun i hi1 hi2 =>
    getD32_toNat_of_some hget ▸ hu.bfs_vars_nodup i te' hi1 hi2 hte'_lt
  have hpr : h.propagated = h_pre.propagated := by rw [hu.hdr_eq]; rfl
  exact
    { hdr_eq := by dsimp only [h']; rw [hu.hdr_eq]; rfl
      bounds :=
        { hu.bounds with
          trail_end_le := hte_sub.symm ▸ Nat.le_trans (Nat.sub_le _ 1) hu.bounds.trail_end_le
          propagated_le := hte_sub.symm ▸ hpr.symm ▸
            Nat.le_trans (hu.saved_eq ▸ hb_pre.propagated_le) hsvd_le }
      lens := arrLensOk_congr_hdr rfl
        (arrLensOk_set hu.lens (by
          change vals2.length = vs.values.length; rw [List.length_set, List.length_set]))
      arrs_eq := fun a hv ht => by rw [ArrVals.get_set_ne vs hv vals2]; exact hu.arrs_eq a hv ht
      saved_eq := hu.saved_eq, saved_le_te := hte_sub.symm ▸ hsvd_le, trl_pres := hu.trl_pres
      vals_pres := vals_pres_set2 hp0 hpre_not0 hu.vals_pres
      vals_hi_pres := fun l hl =>
        (getElem?_set2_ne_of_lt hult hnot_lt hl).trans (hu.vals_hi_pres l hl)
      bfs_trl_inv := fun i hi1 hi2 => by
        have hi2' : i < te' := hte_sub ▸ hi2
        obtain ⟨lit, hgl, hll, hpl, hv1, hvff, he⟩ :=
          hu.bfs_trl_inv i hi1 (Nat.lt_trans hi2' hte'_lt)
        obtain ⟨hne1, hne2, hne3, hne4⟩ :=
          var_ne_xor_pair (getD32_toNat_of_some hgl ▸ hmiss i hi1 hi2')
        exact ⟨lit, hgl, hll, hpl,
          (getD_set2_ne hne1 hne2).trans hv1, (getD_set2_ne hne3 hne4).trans hvff, he⟩
      bfs_vars_nodup := fun i j hi1 hij hj2 =>
        hu.bfs_vars_nodup i j hi1 hij (Nat.lt_trans (hte_sub ▸ hj2) hte'_lt)
      vals_only_trl := fun l hl hpre0 hcur => by
        have hmem : l ≠ ul.toNat ∧ l ≠ ul.toNat ^^^ 1 :=
          ⟨fun he => hcur (he.symm ▸ getD_set2_first (litNeg_ne_self ul.toNat) hul_vlen),
           fun he => hcur (he.symm ▸ getD_set2_second hnot_vlen)⟩
        have hcur' : vs.values[l]?.getD 0#8 ≠ 0#8 := (getD_set2_ne hmem.1 hmem.2).symm ▸ hcur
        obtain ⟨i, hi1, hi2, hw⟩ := hu.vals_only_trl l hl hpre0 hcur'
        have hne : i ≠ te' := fun he => by
          rw [he, getD32_toNat_of_some hget] at hw
          exact hw.elim (fun e => hmem.1 e.symm) (fun e => hmem.2 e.symm)
        exact ⟨i, hi1, hte_sub.symm ▸ Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hi2) hne, hw⟩ }

public theorem TransUnrollInv.done {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src off p end_v reduced saved : Nat}
    (ho : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h_pre vs_pre)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hte : h.trail_end = h_pre.trail_end) :
    TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h_pre
      (vs_pre.set .trail vs.trail) := by
  let _ := hte
  have hmv : h.max_vars = h_pre.max_vars := by rw [hu.hdr_eq]; rfl
  have h1 : vs.trail.length = h_pre.max_vars.toNat := hmv ▸ hu.lens .trail mem_lit_trl
  have htrl_len : vs.trail.length = vs_pre.trail.length :=
    h1.trans (ho.base.lens .trail mem_lit_trl).symm
  exact
    { ho with
      base :=
        { ho.base with
          lens := arrLensOk_set ho.base.lens htrl_len
          nonactive_eq := get_set_nonact (.tail _ (.tail _ (.head _))) ho.base.nonactive_eq
          trail_pref := fun i hi => by
            change vs.trail[i]? = vs0.trail[i]?
            rw [hu.trl_pres i (by rw [hu.saved_eq, ho.base.trail_end_eq]; exact hi)]
            exact ho.base.trail_pref i hi } }

public theorem TransUnrollInv.watch_slice {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src off p end_v reduced saved nl : Nat}
    (ho : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h_pre vs_pre)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hnl : nl < 2 * h.cur_vars.toNat) :
    watchOff vs.watch_vec nl + watchSize vs.watch_vec nl ≤ h.wlen.toNat ∧ ∃ nt,
      TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk nl
        (watchOff vs.watch_vec nl) (watchSize vs.watch_vec nl) nt := by
  have hcv : h.cur_vars = h_pre.cur_vars := by rw [hu.hdr_eq]; rfl
  have hal : h.arena_len = h_pre.arena_len := by rw [hu.hdr_eq]; rfl
  have hwl : h.wlen = h_pre.wlen := by rw [hu.hdr_eq]; rfl
  have har : vs.arena = vs_pre.arena := hu.arrs_eq .arena (fun h => nomatch h) (fun h => nomatch h)
  have hwv : vs.watch_vec = vs_pre.watch_vec :=
    hu.arrs_eq .watch_vec (fun h => nomatch h) (fun h => nomatch h)
  have hws : vs.watch_stk = vs_pre.watch_stk :=
    hu.arrs_eq .watch_stk (fun h => nomatch h) (fun h => nomatch h)
  rw [hcv, hal, hwl, har, hwv, hws]
  by_cases hns : nl = src
  · subst hns; rw [ho.base.src_off, ho.base.src_sz, Nat.add_sub_of_le ho.base.off_le_end]
    exact ⟨ho.base.end_le_wlen, reduced, ho.src_full_tomb⟩
  · exact ⟨ho.base.other_bounds nl (hcv ▸ hnl) hns,
      0, TombWatchSliceOk.of_watchSlice (ho.base.other_slices nl (hcv ▸ hnl) hns)⟩

/-! ## 5. FrameCalc Memory Footprint & `TransLitHdrStep` Helpers -/

/-- Unrolled `transLitArrs` memory predicate with active arrays exposed for FrameCalc stepping. -/
public abbrev LitMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R_ctx R : Std.ExtHashMap (BitVec 64) UInt8 → Prop) :
    Std.ExtHashMap (BitVec 64) UInt8 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
    array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆ ArrSet h transLitRestArrs vs ⋆ R_ctx ⋆ R

public theorem litMem_eq_arrSet (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R_ctx R : Std.ExtHashMap (BitVec 64) UInt8 → Prop) :
    LitMem hp h vs R_ctx R = (Eq (h.At hp) ⋆ ArrSet h transLitArrs vs ⋆ R_ctx ⋆ R) := by
  rw [arrSet_transLit_split]
  simp only [LitMem, Std.ExtHashMap.sep_assoc]

public theorem transLitHdrStep_trans {h₁ h₂ h₃ : FullHdr}
    (h12 : TransLitHdrStep h₁ h₂) (h23 : TransLitHdrStep h₂ h₃) : TransLitHdrStep h₁ h₃ :=
  step_trans' h12 h23

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
