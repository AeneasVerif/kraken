/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.BcpWatchHelpers
import LeanQbe.T.Logic.C0Step
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1

/-!
# Kissat BCP Split-Watch & Delayed-Flush Layout Helpers (`Proof.PropSearch.BcpFlushHelpers`)

Canonical non-legacy helper layer for `SplitWatchesInv`, `DelayedWatchesOk`, and watch-stack
append/flush layout lemmas (`0` legacy imports, `0` `@[expose]` on theorems/lemmas):
1. `SplitWatchesInv.*` compaction, write, push, and framing lemmas.
2. `DelayedWatchesOk` congruence & push lemmas.
3. Delayed-watch flush layout lemmas (`fidFlushDisk`, `fid_repl_empty_layout`,
   `m7_repl_empty_layout`, `s15_append_{end,sentinel}_layout`, `s15_flush_step_*`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.PropSearch

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec

/-! ## 1. `SplitWatchesInv` Compaction, Write & Push Lemmas -/

theorem SplitWatchesInv.end_lt_wcap {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} {not_lit off q p end_v : Nat}
    (hlen : k.LengthsOk c) (h : SplitWatchesInv F_cur k not_lit off q p end_v)
    (hn : not_lit < 2 * k.cur_vars) :
    end_v ≤ k.wlen ∧ k.wlen ≤ c.wcap := by
  have hb := h.layout.bounds not_lit hn
  rw [h.off_eq, h.sz_eq] at hb; exact ⟨by omega, hlen.wlen_le⟩

theorem SplitWatchesInv.rem_ne_sentinel {F_cur : List (List Nat)} {k : FullCoreState}
    {not_lit off q p end_v : Nat} (h : SplitWatchesInv F_cur k not_lit off q p end_v)
    (hp : p < end_v) : k.wstk[p]? ≠ some 0xFFFFFFFF#32 := by
  simpa using h.rem_slice.ne_sentinel 0 (by omega)

theorem SplitWatchesInv.advance_rem {F_cur : List (List Nat)} {k : FullCoreState}
    {not_lit off q p p' end_v : Nat} (h : SplitWatchesInv F_cur k not_lit off q p end_v)
    (hp : p ≤ p') (hp' : p' ≤ end_v)
    (hrem : WatchSliceOk F_cur k not_lit p' (end_v - p')) :
    SplitWatchesInv F_cur k not_lit off q p' end_v :=
  ⟨h.layout, h.off_eq, h.sz_eq, h.sz_pos, h.q_ge, Nat.le_trans h.q_le_p hp, hp',
    h.other_slices, h.kept_slice, hrem⟩

theorem SplitWatchesInv.write_bin {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} {not_lit off q p end_v : Nat} {w0 : BitVec 32}
    (h : SplitWatchesInv F_cur k not_lit off q p end_v)
    (hcv : k.cur_vars ≤ c.max_vars) (hnot : not_lit < 2 * k.cur_vars)
    (hq_le : q + 1 ≤ p) (hq_lt : q < k.wstk.length)
    (hflag : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * k.cur_vars)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [not_lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    SplitWatchesInv F_cur { k with wstk := k.wstk.set q w0 } not_lit off (q + 1) p end_v := by
  have hb := h.layout.bounds not_lit hnot; rw [h.off_eq, h.sz_eq] at hb
  have hmaxv := c.hmaxv; unfold dimacsBound at hmaxv
  have hq_ge := h.q_ge; have hp_le := h.p_le_end
  have hne : w0 ≠ 0xFFFFFFFF#32 := binWatchWord_ne_sentinel (by omega)
  let k' : FullCoreState := { k with wstk := k.wstk.set q w0 }
  have hdisj : ∀ l < 2 * k.cur_vars, l ≠ not_lit → ∀ idx < fullWatchSizeCore k l,
      fullWatchOffCore k l + idx ≠ q := fun l hl hne_l idx hidx => by
    have hpos : 0 < fullWatchSizeCore k l := by omega
    rcases h.layout.disjoint l not_lit hl hnot hne_l hpos (by rw [h.sz_eq]; exact h.sz_pos) with
      h1 | h2
    · rw [h.off_eq] at h1; omega
    · rw [h.off_eq, h.sz_eq] at h2; omega
  have hother' : ∀ l < 2 * k'.cur_vars, l ≠ not_lit →
      WatchSliceOk F_cur k' l (fullWatchOffCore k' l) (fullWatchSizeCore k' l) := fun l hl hne_l =>
    WatchSliceOk.mono (k := k) (by rw [CNF.entails_def]; exact fun _ p => p) (Nat.le_refl _)
      (fun _ hr => hr) (fun idx hlo hhi => by
        change fullWatchOffCore k l ≤ idx at hlo
        change idx < fullWatchOffCore k l + fullWatchSizeCore k l at hhi
        have hd := hdisj l hl hne_l (idx - fullWatchOffCore k l) (by omega)
        rw [show fullWatchOffCore k l + (idx - fullWatchOffCore k l) = idx by omega] at hd
        exact List.getElem?_set_ne (Ne.symm hd))
      (h.other_slices l hl hne_l)
  have hkept' : WatchSliceOk F_cur k' not_lit off (q + 1 - off) := by
    rw [show q + 1 - off = (q - off) + 1 by omega]
    exact watchSlice_append_bin (k := k) (p := off) (Nat.le_refl _) (fun _ hr => hr)
      (fun idx hi => List.getElem?_set_ne (by omega))
      h.kept_slice
      (by have : off + (q - off) = q := by omega
          rw [this]; exact List.getElem?_set_self hq_lt)
      hflag hne hlt hent
  have hrem' : WatchSliceOk F_cur k' not_lit p (end_v - p) :=
    WatchSliceOk.mono (k := k) (by rw [CNF.entails_def]; exact fun _ p => p) (Nat.le_refl _)
      (fun _ hr => hr) (fun idx hlo _ => List.getElem?_set_ne (by omega)) h.rem_slice
  have hns' : ∀ l < 2 * k'.cur_vars, ∀ idx < fullWatchSizeCore k' l,
      k'.wstk[fullWatchOffCore k' l + idx]? ≠ some 0xFFFFFFFF#32 := by
    intro l hl idx hidx; by_cases hl_eq : l = not_lit
    · subst hl_eq
      change (k.wstk.set q w0)[fullWatchOffCore k l + idx]? ≠ some 0xFFFFFFFF#32
      rw [h.off_eq]; by_cases hij : off + idx = q
      · rw [hij, List.getElem?_set_self hq_lt]; exact fun heq => hne (Option.some.inj heq)
      · rw [List.getElem?_set_ne (Ne.symm hij), ← h.off_eq]
        exact h.layout.no_sentinel l hl idx hidx
    · exact (hother' l hl hl_eq).ne_sentinel idx hidx
  exact ⟨⟨fun l hl => h.layout.bounds l hl, fun l hl hp => h.layout.pos_off l hl hp,
    fun l1 l2 h1 h2 hne' hp1 hp2 => h.layout.disjoint l1 l2 h1 h2 hne' hp1 hp2, hns'⟩,
    h.off_eq, h.sz_eq, h.sz_pos, by omega, hq_le, hp_le, hother', hkept', hrem'⟩

theorem SplitWatchesInv.write_large {F_cur : List (List Nat)} {k : FullCoreState}
    {not_lit off q p end_v : Nat} {w0 cref : BitVec 32}
    (h : SplitWatchesInv F_cur k not_lit off q p end_v)
    (hnot : not_lit < 2 * k.cur_vars) (hq_le : q + 2 ≤ p) (hq_lt : q + 1 < k.wstk.length)
    (hflag : (w0 &&& 0x80000000#32) = 0#32) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ fullArenaClauseRefsCore k) :
    SplitWatchesInv F_cur { k with wstk := (k.wstk.set q w0).set (q + 1) cref }
      not_lit off (q + 2) p end_v := by
  have hb := h.layout.bounds not_lit hnot; rw [h.off_eq, h.sz_eq] at hb
  have hq_ge := h.q_ge; have hp_le := h.p_le_end
  let k' : FullCoreState := { k with wstk := (k.wstk.set q w0).set (q + 1) cref }
  have hdisj : ∀ l < 2 * k.cur_vars, l ≠ not_lit → ∀ idx < fullWatchSizeCore k l,
      fullWatchOffCore k l + idx ≠ q ∧ fullWatchOffCore k l + idx ≠ q + 1 :=
    fun l hl hne idx hidx => by
    have hpos : 0 < fullWatchSizeCore k l := by omega
    rcases h.layout.disjoint l not_lit hl hnot hne hpos (by rw [h.sz_eq]; exact h.sz_pos) with
      h1 | h2
    · rw [h.off_eq] at h1; omega
    · rw [h.off_eq, h.sz_eq] at h2; omega
  have hother' : ∀ l < 2 * k'.cur_vars, l ≠ not_lit →
      WatchSliceOk F_cur k' l (fullWatchOffCore k' l) (fullWatchSizeCore k' l) := fun l hl hne =>
    WatchSliceOk.mono (k := k) (by rw [CNF.entails_def]; exact fun _ p => p) (Nat.le_refl _)
      (fun _ hr => hr) (fun idx hlo hhi => by
        change fullWatchOffCore k l ≤ idx at hlo
        change idx < fullWatchOffCore k l + fullWatchSizeCore k l at hhi
        obtain ⟨hn0, hn1⟩ := hdisj l hl hne (idx - fullWatchOffCore k l) (by omega)
        rw [show fullWatchOffCore k l + (idx - fullWatchOffCore k l) = idx by omega] at hn0 hn1
        change k'.wstk[idx]? = k.wstk[idx]?
        rw [List.getElem?_set_ne (Ne.symm hn1), List.getElem?_set_ne (Ne.symm hn0)])
      (h.other_slices l hl hne)
  have hkept' : WatchSliceOk F_cur k' not_lit off (q + 2 - off) := by
    rw [show q + 2 - off = (q - off) + 2 by omega]
    exact watchSlice_append_large (k := k) (p := off) (Nat.le_refl _) (fun _ hr => hr)
      (fun idx hi => by
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
      h.kept_slice
      (by have h0 : off + (q - off) = q := by omega
          rw [h0, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)])
      (by have h1 : off + (q - off) + 1 = q + 1 := by omega
          rw [h1, List.getElem?_set_self (by rw [List.length_set]; exact hq_lt)])
      hflag hlt href
  have hrem' : WatchSliceOk F_cur k' not_lit p (end_v - p) :=
    WatchSliceOk.mono (k := k) (by rw [CNF.entails_def]; exact fun _ p => p) (Nat.le_refl _)
      (fun _ hr => hr) (fun idx hlo _ => by
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
      h.rem_slice
  have hw0_ne : w0 ≠ 0xFFFFFFFF#32 := fun heq => by subst heq; revert hflag; decide
  have hcr_ne : cref ≠ 0xFFFFFFFF#32 := fun heq => by subst heq; revert hlt; decide
  have hns' : ∀ l < 2 * k'.cur_vars, ∀ idx < fullWatchSizeCore k' l,
      k'.wstk[fullWatchOffCore k' l + idx]? ≠ some 0xFFFFFFFF#32 := by
    intro l hl idx hidx; by_cases hl_eq : l = not_lit
    · subst hl_eq
      change ((k.wstk.set q w0).set (q + 1) cref)[fullWatchOffCore k l + idx]? ≠
        some 0xFFFFFFFF#32
      rw [h.off_eq]; by_cases hij1 : off + idx = q + 1
      · rw [hij1, List.getElem?_set_self (by rw [List.length_set]; exact hq_lt)]
        exact fun heq => hcr_ne (Option.some.inj heq)
      · rw [List.getElem?_set_ne (Ne.symm hij1)]; by_cases hij0 : off + idx = q
        · rw [hij0, List.getElem?_set_self (by omega)]
          exact fun heq => hw0_ne (Option.some.inj heq)
        · rw [List.getElem?_set_ne (Ne.symm hij0), ← h.off_eq]
          exact h.layout.no_sentinel l hl idx hidx
    · exact (hother' l hl hl_eq).ne_sentinel idx hidx
  exact ⟨⟨fun l hl => h.layout.bounds l hl, fun l hl hp => h.layout.pos_off l hl hp,
    fun l1 l2 h1 h2 hne' hp1 hp2 => h.layout.disjoint l1 l2 h1 h2 hne' hp1 hp2, hns'⟩,
    h.off_eq, h.sz_eq, h.sz_pos, by omega, hq_le, hp_le, hother', hkept', hrem'⟩

theorem SplitWatchesInv.push_nonskip {F_cur : List (List Nat)} {k k' : FullCoreState}
    {not_lit off q p end_v lit w0 cref : Nat} (hcv : k'.cur_vars = k.cur_vars)
    (hareq : ∀ r ∈ fullArenaClauseRefsCore k, r ∈ fullArenaClauseRefsCore k')
    (hlit : lit < 2 * k.cur_vars) (hlit_ne : lit ≠ not_lit)
    (h : SplitWatchesInv F_cur k not_lit off q p end_v) (hnot : not_lit < 2 * k.cur_vars)
    (hlay' : WatchStackLayout k')
    (hother : ∀ l < 2 * k.cur_vars, l ≠ lit →
      fullWatchSizeCore k' l = fullWatchSizeCore k l ∧
      ∀ idx < fullWatchSizeCore k l,
        k'.wstk[fullWatchOffCore k' l + idx]? = k.wstk[fullWatchOffCore k l + idx]?)
    (hlit_ok : fullWatchSizeCore k' lit = fullWatchSizeCore k lit + 2 ∧
      (∀ idx < fullWatchSizeCore k lit,
        k'.wstk[fullWatchOffCore k' lit + idx]? = k.wstk[fullWatchOffCore k lit + idx]?) ∧
      k'.wstk[fullWatchOffCore k' lit + fullWatchSizeCore k lit]? = some (BitVec.ofNat 32 w0) ∧
      k'.wstk[fullWatchOffCore k' lit + fullWatchSizeCore k lit + 1]? = some (BitVec.ofNat 32 cref))
    (hw0_flag : (BitVec.ofNat 32 w0 &&& 0x80000000#32) = 0#32)
    (hcr_lt : cref < 0x80000000) (hcr_ref : cref ∈ fullArenaClauseRefsCore k') :
    let off' := fullWatchOffCore k' not_lit
    SplitWatchesInv F_cur k' not_lit off' (off' + (q - off)) (off' + (p - off))
      (off' + (end_v - off)) := by
  intro off'
  have ⟨hsz_not, hnot_copy⟩ := hother not_lit hnot hlit_ne.symm
  have hcr_32 : cref < 2 ^ 32 := Nat.lt_trans hcr_lt (by decide)
  have hq_ge := h.q_ge; have hq_le := h.q_le_p; have hp_le := h.p_le_end
  have hnot_copy' : ∀ idx < end_v - off, k'.wstk[off' + idx]? = k.wstk[off + idx]? :=
    fun idx hi => by
    have := hnot_copy idx (by rw [h.sz_eq]; exact hi); rwa [h.off_eq] at this
  refine ⟨hlay', rfl, ?_, by simpa [Nat.add_sub_cancel_left] using h.sz_pos, by omega, by omega,
    by omega, ?_, ?_, ?_⟩
  · rw [hsz_not, h.sz_eq]; omega
  · intro l hl' hne_l; have hl : l < 2 * k.cur_vars := hcv ▸ hl'
    by_cases hll : l = lit
    · subst hll
      have ho_lit := h.other_slices l hl hlit_ne
      rw [hlit_ok.1]
      refine watchSlice_append_large (hcv ▸ Nat.le_refl _) hareq hlit_ok.2.1 ho_lit
        hlit_ok.2.2.1 hlit_ok.2.2.2 hw0_flag (by rwa [bv32_ofNat_toNat_lt hcr_32])
        (by rwa [bv32_ofNat_toNat_lt hcr_32])
    · have ⟨hsz_l, hcp_l⟩ := hother l hl hll
      rw [hsz_l]
      exact watchSlice_relocate (by rw [CNF.entails_def]; exact fun _ p => p)
        (hcv ▸ Nat.le_refl _) hareq (fun idx hidx => hcp_l idx hidx) (h.other_slices l hl hne_l)
  · rw [Nat.add_sub_cancel_left]
    exact watchSlice_relocate (by rw [CNF.entails_def]; exact fun _ p => p)
      (hcv ▸ Nat.le_refl _) hareq (fun idx hi => hnot_copy' idx (by omega)) h.kept_slice
  · rw [show off' + (end_v - off) - (off' + (p - off)) = end_v - p by omega]
    exact watchSlice_relocate (by rw [CNF.entails_def]; exact fun _ p => p)
      (hcv ▸ Nat.le_refl _) hareq
      (fun idx hi => by
        simpa [Nat.add_assoc, show p - off + idx = idx + (p - off) by omega,
          show p + idx = off + (idx + (p - off)) by omega] using
          hnot_copy' (idx + (p - off)) (by omega))
      h.rem_slice

theorem SplitWatchesInv.of_init {F_cur : List (List Nat)} {k : FullCoreState}
    {not_lit : Nat} (hw : WatchesInv F_cur k) (hnot : not_lit < 2 * k.cur_vars)
    (hpos : 0 < fullWatchSizeCore k not_lit) :
    let off := fullWatchOffCore k not_lit
    let end_v := off + fullWatchSizeCore k not_lit
    SplitWatchesInv F_cur k not_lit off off off end_v :=
  ⟨hw.layout, rfl, by simp, by simpa using hpos, le_refl _, le_refl _, by omega,
   fun l hl _ => hw.slices l hl, by simp; exact .empty, by simp; exact hw.slices not_lit hnot⟩

theorem SplitWatchesInv.finish_compact {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} {not_lit off q end_v : Nat}
    (h : SplitWatchesInv F_cur k not_lit off q end_v end_v) (hc : c.wcap < 2 ^ 32)
    (hlen : k.LengthsOk c) (hnot : not_lit < 2 * k.cur_vars) :
    WatchesInv F_cur
      { k with wvec := k.wvec.set (2 * not_lit + 1) (BitVec.ofNat 32 (q - off)) } := by
  have hb := h.layout.bounds not_lit hnot
  have hwlen := hlen.wlen_le
  have hcv := hlen.cur_vars_le
  have hq_le := h.q_le_p; have hq_ge := h.q_ge; have hp_le := h.p_le_end; have hsz := h.sz_eq
  rw [h.off_eq, hsz] at hb
  have hq32 : q - off < 2 ^ 32 := by omega
  have hwlen_vec : k.wvec.length = 4 * c.max_vars := hlen.wvec_len
  let k' : FullCoreState :=
    { k with wvec := k.wvec.set (2 * not_lit + 1) (BitVec.ofNat 32 (q - off)) }
  have hoff_k' : ∀ l, fullWatchOffCore k' l = fullWatchOffCore k l := fun l => by
    unfold fullWatchOffCore; dsimp only [k']; rw [List.getElem?_set_ne (by omega)]
  have hsz_not' : fullWatchSizeCore k' not_lit = q - off := by
    unfold fullWatchSizeCore; dsimp only [k']
    rw [List.getElem?_set_self (by rw [hwlen_vec]; omega), Option.getD_some,
      bv32_ofNat_toNat_lt hq32]
  have hsz_other' : ∀ l, l ≠ not_lit → fullWatchSizeCore k' l = fullWatchSizeCore k l :=
    fun l hn => by
    unfold fullWatchSizeCore; dsimp only [k']; rw [List.getElem?_set_ne (by omega)]
  refine WatchesInv.of_slices (fun l hl => ?_) (fun l hl hp => ?_)
    (fun l1 l2 h1 h2 hne hp1 hp2 => ?_) (fun l hl => ?_)
  · dsimp only at hl
    change fullWatchOffCore k' l + fullWatchSizeCore k' l ≤ k'.wlen
    rw [hoff_k' l]; by_cases hln : l = not_lit
    · subst hln; rw [hsz_not', h.off_eq]; change off + (q - off) ≤ k.wlen; omega
    · rw [hsz_other' l hln]; exact h.layout.bounds l hl
  · dsimp only at hl
    change 0 < fullWatchSizeCore k' l at hp
    change 1 ≤ fullWatchOffCore k' l
    rw [hoff_k' l]; by_cases hln : l = not_lit
    · subst hln; exact h.layout.pos_off l hl (by rw [hsz]; exact h.sz_pos)
    · rw [hsz_other' l hln] at hp; exact h.layout.pos_off l hl hp
  · dsimp only at h1 h2
    change 0 < fullWatchSizeCore k' l1 at hp1; change 0 < fullWatchSizeCore k' l2 at hp2
    change fullWatchOffCore k' l1 + fullWatchSizeCore k' l1 ≤ fullWatchOffCore k' l2 ∨
      fullWatchOffCore k' l2 + fullWatchSizeCore k' l2 ≤ fullWatchOffCore k' l1
    rw [hoff_k' l1, hoff_k' l2]
    by_cases hn1 : l1 = not_lit
    · subst hn1; rw [h.off_eq, hsz_not']; rw [hsz_other' l2 hne.symm] at hp2 ⊢
      rcases h.layout.disjoint l1 l2 h1 h2 hne (by rw [hsz]; exact h.sz_pos) hp2 with ha | hb'
      · left; rw [h.off_eq, hsz] at ha; omega
      · right; rw [h.off_eq] at hb'; exact hb'
    · by_cases hn2 : l2 = not_lit
      · subst hn2; rw [h.off_eq, hsz_not']; rw [hsz_other' l1 hn1] at hp1 ⊢
        rcases h.layout.disjoint l1 l2 h1 h2 hne hp1 (by rw [hsz]; exact h.sz_pos) with ha | hb'
        · left; rw [h.off_eq] at ha; exact ha
        · right; rw [h.off_eq, hsz] at hb'; omega
      · rw [hsz_other' l1 hn1] at hp1 ⊢; rw [hsz_other' l2 hn2] at hp2 ⊢
        exact h.layout.disjoint l1 l2 h1 h2 hne hp1 hp2
  · dsimp only at hl
    change WatchSliceOk F_cur k' l (fullWatchOffCore k' l) (fullWatchSizeCore k' l)
    rw [hoff_k' l]; by_cases hln : l = not_lit
    · subst hln; rw [hsz_not', h.off_eq]
      exact WatchSliceOk.mono (k := k) (by rw [CNF.entails_def]; exact fun _ p => p)
        (Nat.le_refl _) (fun _ r => r) (fun _ _ _ => rfl) h.kept_slice
    · rw [hsz_other' l hln]
      exact WatchSliceOk.mono (k := k) (by rw [CNF.entails_def]; exact fun _ p => p)
        (Nat.le_refl _) (fun _ r => r) (fun _ _ _ => rfl) (h.other_slices l hl hln)

theorem SplitWatchesInv.with_nonwatch {F_cur : List (List Nat)} {k k' : FullCoreState}
    {not_lit off q p end_v : Nat} (h : SplitWatchesInv F_cur k not_lit off q p end_v)
    (hcv : k'.cur_vars = k.cur_vars) (hw : k'.wvec = k.wvec) (hs : k'.wstk = k.wstk)
    (hl : k'.wlen = k.wlen)
    (ha : ∀ r ∈ fullArenaClauseRefsCore k, r ∈ fullArenaClauseRefsCore k') :
    SplitWatchesInv F_cur k' not_lit off q p end_v :=
  ⟨h.layout.with_wstk hcv hw hs hl,
   by unfold fullWatchOffCore; rw [hw]; exact h.off_eq,
   by unfold fullWatchSizeCore; rw [hw]; exact h.sz_eq,
   h.sz_pos, h.q_ge, h.q_le_p, h.p_le_end,
   fun l hl' hne => by
     simpa [fullWatchOffCore, fullWatchSizeCore, hw] using
       (h.other_slices l (hcv ▸ hl') hne).mono (by rw [CNF.entails_def]; exact fun _ p => p)
         (by omega) ha fun _ _ _ => by simp [hs],
   h.kept_slice.mono (by rw [CNF.entails_def]; exact fun _ p => p) (by omega) ha
     fun _ _ _ => by simp [hs],
   h.rem_slice.mono (by rw [CNF.entails_def]; exact fun _ p => p) (by omega) ha
     fun _ _ _ => by simp [hs]⟩

/-! ## 2. `DelayedWatchesOk` & Delayed-Flush Layout Helpers -/

theorem delayedWatchesOk_congr {k k' : FullCoreState} {del : List (BitVec 32)} {dlen skip_lit : Nat}
    (h : DelayedWatchesOk k del dlen skip_lit) (hcv : k'.cur_vars = k.cur_vars)
    (haref : ∀ r ∈ fullArenaClauseRefsCore k, r ∈ fullArenaClauseRefsCore k') :
    DelayedWatchesOk k' del dlen skip_lit := fun j hj => by
  obtain ⟨hr, hne, hf, hc, hmem⟩ := h j hj
  exact ⟨hcv ▸ hr, hne, hf, hc, haref _ hmem⟩

theorem delayedWatchesOk_push {k : FullCoreState} {del : List (BitVec 32)}
    {dlen skip_lit : Nat} {repl w0 cref : BitVec 32}
    (h : DelayedWatchesOk k del dlen skip_lit) (hdl : 3 * dlen + 2 < del.length)
    (hrepl : repl.toNat < 2 * k.cur_vars) (hne : repl.toNat ≠ skip_lit)
    (hflag : (w0 &&& 0x80000000#32) = 0#32) (hcr : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ fullArenaClauseRefsCore k) :
    DelayedWatchesOk k
      (((del.set (3 * dlen) repl).set (3 * dlen + 1) w0).set (3 * dlen + 2) cref)
      (dlen + 1) skip_lit := by
  intro j hj
  by_cases heq : j = dlen
  · subst heq
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega), Option.getD_some,
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [List.length_set]; omega),
      Option.getD_some, List.getElem?_set_self (by simp; omega), Option.getD_some]
    exact ⟨hrepl, hne, hflag, hcr, href⟩
  · have hlt : j < dlen := by omega
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
    exact h j hlt

theorem fid_watches_congr {F_cur : List (List Nat)} {k k' : FullCoreState}
    (h : WatchesInv F_cur k) (hcv : k'.cur_vars = k.cur_vars)
    (hwv : k'.wvec = k.wvec) (hws : k'.wstk = k.wstk) (hwl : k'.wlen = k.wlen)
    (ha : ∀ r ∈ fullArenaClauseRefsCore k, r ∈ fullArenaClauseRefsCore k') :
    WatchesInv F_cur k' :=
  watchesInv_with_wstk h hcv hwv hws hwl ha

@[expose] def fidFlushDisk (wl_d : Nat) (wu_d : BitVec 64) (st : FullState) : FullState :=
  { st with core := { st.core with wlen := wl_d, wusable := wu_d } }

theorem fid_repl_empty_layout {c : FullCfg} {k : FullCoreState}
    (hlay : WatchStackLayout k) (hlen : k.LengthsOk c) {lit w0 cref : BitVec 32}
    (hlit : lit.toNat < 2 * k.cur_vars) (hw_pos : 1 ≤ k.wlen)
    (hrsz0 : fullWatchSizeCore k lit.toNat = 0) (hfit2 : k.wlen + 2 ≤ c.wcap)
    (hw0_f : (w0 &&& 0x80000000#32) = 0#32) (hcr_lt : cref.toNat < 0x80000000) :
    let wend := k.wlen
    let k' : FullCoreState :=
      { k with
        wstk := (k.wstk.set wend w0).set (wend + 1) cref
        wvec := (k.wvec.set (2 * lit.toNat) (BitVec.ofNat 32 wend)).set
          (2 * lit.toNat + 1) 2#32
        wlen := wend + 2 }
    k'.LengthsOk c ∧ WatchStackLayout k' ∧
    (∀ l, l ≠ lit.toNat → fullWatchOffCore k' l = fullWatchOffCore k l) ∧
    (∀ l < 2 * k.cur_vars, l ≠ lit.toNat →
      fullWatchSizeCore k' l = fullWatchSizeCore k l ∧
      ∀ j < fullWatchSizeCore k l,
        k'.wstk[fullWatchOffCore k' l + j]? = k.wstk[fullWatchOffCore k l + j]?) ∧
    fullWatchSizeCore k' lit.toNat = fullWatchSizeCore k lit.toNat + 2 ∧
    (∀ j < fullWatchSizeCore k lit.toNat,
      k'.wstk[fullWatchOffCore k' lit.toNat + j]? =
        k.wstk[fullWatchOffCore k lit.toNat + j]?) ∧
    k'.wstk[fullWatchOffCore k' lit.toNat + fullWatchSizeCore k lit.toNat]? = some w0 ∧
    k'.wstk[fullWatchOffCore k' lit.toNat + fullWatchSizeCore k lit.toNat + 1]? = some cref := by
  intro wend k'
  have hwc := c.hwcap; have hmaxv := c.hmaxv; unfold dimacsBound at hwc hmaxv
  have hcv := hlen.cur_vars_le; have hwv := hlen.wvec_len; have hws := hlen.wstk_len_arr
  have hwend_32 : wend < 2 ^ 32 := by dsimp [wend]; omega
  have h2l_lt : 2 * lit.toNat < k.wvec.length := by rw [hwv]; omega
  have h2l1_lt : 2 * lit.toNat + 1 < k.wvec.length := by rw [hwv]; omega
  have hw0_lt : wend < k.wstk.length := by rw [hws]; dsimp [wend]; omega
  have hw1_lt : wend + 1 < k.wstk.length := by rw [hws]; dsimp [wend]; omega
  have hoff_lit : fullWatchOffCore k' lit.toNat = wend := by
    unfold fullWatchOffCore; dsimp [k']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self h2l_lt, Option.getD_some,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwend_32]
  have hsz_lit : fullWatchSizeCore k' lit.toNat = 2 := by
    unfold fullWatchSizeCore; dsimp [k']
    rw [List.getElem?_set_self (by rw [List.length_set]; exact h2l1_lt), Option.getD_some]; rfl
  have hoff_ne : ∀ l, l ≠ lit.toNat → fullWatchOffCore k' l = fullWatchOffCore k l := by
    intro l hne; unfold fullWatchOffCore; dsimp [k']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hsz_ne : ∀ l, l ≠ lit.toNat → fullWatchSizeCore k' l = fullWatchSizeCore k l := by
    intro l hne; unfold fullWatchSizeCore; dsimp [k']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hwstk_ne : ∀ j < wend, k'.wstk[j]? = k.wstk[j]? := by
    intro j hj; dsimp [k']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hlen' : k'.LengthsOk c :=
    { hlen with wstk_len_arr := by simp [k', hws], wvec_len := by simp [k', hwv], wlen_le := hfit2 }
  have hlay' : WatchStackLayout k' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl; by_cases hll : l = lit.toNat
      · subst hll; rw [hoff_lit, hsz_lit]; dsimp [k']; omega
      · rw [hoff_ne l hll, hsz_ne l hll]
        exact Nat.le_trans (hlay.bounds l hl) (by dsimp [k']; omega)
    · intro l hl hpos; by_cases hll : l = lit.toNat
      · subst hll; rw [hoff_lit]; exact hw_pos
      · rw [hoff_ne l hll]; rw [hsz_ne l hll] at hpos; exact hlay.pos_off l hl hpos
    · intro l1 l2 h1 h2 hne hp1 hp2
      by_cases hl1 : l1 = lit.toNat
      · subst hl1; rw [hsz_ne l2 hne.symm] at hp2 ⊢; rw [hoff_lit, hoff_ne l2 hne.symm]
        exact Or.inr (hlay.bounds l2 h2)
      · by_cases hl2 : l2 = lit.toNat
        · subst hl2; rw [hsz_ne l1 hl1] at hp1 ⊢; rw [hoff_ne l1 hl1, hoff_lit]
          exact Or.inl (hlay.bounds l1 h1)
        · rw [hsz_ne l1 hl1] at hp1 ⊢; rw [hsz_ne l2 hl2] at hp2 ⊢
          rw [hoff_ne l1 hl1, hoff_ne l2 hl2]; exact hlay.disjoint l1 l2 h1 h2 hne hp1 hp2
    · intro l hl idx hidx; by_cases hll : l = lit.toNat
      · subst hll; rw [hsz_lit] at hidx; rw [hoff_lit]
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_of_lt_of_eq hidx rfl) with h0 | rfl
        · have hi0 : idx = 0 := by omega
          subst hi0; dsimp [k']
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hw0_lt]
          intro heq; rw [Option.some.inj heq] at hw0_f; exact absurd hw0_f (by decide)
        · dsimp [k']; rw [List.getElem?_set_self (by rw [List.length_set]; exact hw1_lt)]
          intro heq; have h := Option.some.inj heq; rw [h] at hcr_lt; revert hcr_lt; decide
      · rw [hsz_ne l hll] at hidx; rw [hoff_ne l hll]
        have hb := hlay.bounds l hl
        rw [hwstk_ne (fullWatchOffCore k l + idx) (by omega)]; exact hlay.no_sentinel l hl idx hidx
  refine ⟨hlen', hlay', hoff_ne, fun l hl hne => ⟨hsz_ne l hne, fun j hj => ?_⟩,
    by rw [hsz_lit, hrsz0], fun j hj => by omega, ?_, ?_⟩
  · have hb := hlay.bounds l hl; rw [hoff_ne l hne]; exact hwstk_ne _ (by omega)
  · rw [hrsz0, hoff_lit, Nat.add_zero]; dsimp [k']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hw0_lt]
  · rw [hrsz0, hoff_lit, Nat.add_zero]; dsimp [k']
    rw [List.getElem?_set_self (by rw [List.length_set]; exact hw1_lt)]

theorem m7_repl_empty_layout {c : FullCfg} {k : FullCoreState}
    (hlay : WatchStackLayout k) (hlen : k.LengthsOk c) {not_lit : Nat} {lit w0 cref : BitVec 32}
    (hlit : lit.toNat < 2 * k.cur_vars) (hnot : not_lit < 2 * k.cur_vars)
    (hnot_sz : 0 < fullWatchSizeCore k not_lit) (hrsz0 : fullWatchSizeCore k lit.toNat = 0)
    (hfit2 : k.wlen + 2 ≤ c.wcap)
    (hw0_f : (w0 &&& 0x80000000#32) = 0#32) (hcr_lt : cref.toNat < 0x80000000) :
    let wend := k.wlen
    let k' : FullCoreState :=
      { k with
        wstk := (k.wstk.set wend w0).set (wend + 1) cref
        wvec := (k.wvec.set (2 * lit.toNat) (BitVec.ofNat 32 wend)).set
          (2 * lit.toNat + 1) 2#32
        wlen := wend + 2 }
    k'.LengthsOk c ∧ WatchStackLayout k' ∧
    (∀ l, l ≠ lit.toNat → fullWatchOffCore k' l = fullWatchOffCore k l) ∧
    (∀ l < 2 * k.cur_vars, l ≠ lit.toNat →
      fullWatchSizeCore k' l = fullWatchSizeCore k l ∧
      ∀ j < fullWatchSizeCore k l,
        k'.wstk[fullWatchOffCore k' l + j]? = k.wstk[fullWatchOffCore k l + j]?) ∧
    fullWatchSizeCore k' lit.toNat = fullWatchSizeCore k lit.toNat + 2 ∧
    (∀ j < fullWatchSizeCore k lit.toNat,
      k'.wstk[fullWatchOffCore k' lit.toNat + j]? =
        k.wstk[fullWatchOffCore k lit.toNat + j]?) ∧
    k'.wstk[fullWatchOffCore k' lit.toNat + fullWatchSizeCore k lit.toNat]? = some w0 ∧
    k'.wstk[fullWatchOffCore k' lit.toNat + fullWatchSizeCore k lit.toNat + 1]? = some cref :=
  fid_repl_empty_layout hlay hlen hlit
    (by have := hlay.pos_off not_lit hnot hnot_sz; have := hlay.bounds not_lit hnot; omega)
    hrsz0 hfit2 hw0_f hcr_lt

theorem s15_append_end_layout {c : FullCfg} {k : FullCoreState}
    (hlay : WatchStackLayout k) (hlen : k.LengthsOk c) {lit w0 cref : BitVec 32}
    (hlit : lit.toNat < 2 * k.cur_vars) (hrsz_pos : 0 < fullWatchSizeCore k lit.toNat)
    (heq_end : fullWatchOffCore k lit.toNat + fullWatchSizeCore k lit.toNat = k.wlen)
    (hfit2 : k.wlen + 2 ≤ c.wcap)
    (hw0_f : (w0 &&& 0x80000000#32) = 0#32) (hcr_lt : cref.toNat < 0x80000000) :
    let wend := k.wlen
    let k' : FullCoreState :=
      { k with
        wstk := (k.wstk.set wend w0).set (wend + 1) cref
        wvec := k.wvec.set (2 * lit.toNat + 1) (BitVec.ofNat 32 (fullWatchSizeCore k lit.toNat + 2))
        wlen := wend + 2 }
    k'.LengthsOk c ∧ WatchStackLayout k' ∧
    (∀ l, l ≠ lit.toNat → fullWatchOffCore k' l = fullWatchOffCore k l) ∧
    (∀ l < 2 * k.cur_vars, l ≠ lit.toNat →
      fullWatchSizeCore k' l = fullWatchSizeCore k l ∧
      ∀ j < fullWatchSizeCore k l,
        k'.wstk[fullWatchOffCore k' l + j]? = k.wstk[fullWatchOffCore k l + j]?) ∧
    fullWatchSizeCore k' lit.toNat = fullWatchSizeCore k lit.toNat + 2 ∧
    (∀ j < fullWatchSizeCore k lit.toNat,
      k'.wstk[fullWatchOffCore k' lit.toNat + j]? =
        k.wstk[fullWatchOffCore k lit.toNat + j]?) ∧
    k'.wstk[fullWatchOffCore k' lit.toNat + fullWatchSizeCore k lit.toNat]? = some w0 ∧
    k'.wstk[fullWatchOffCore k' lit.toNat + fullWatchSizeCore k lit.toNat + 1]? = some cref := by
  intro wend k'
  have hwc := c.hwcap; have hmaxv := c.hmaxv; unfold dimacsBound at hwc hmaxv
  have hcv := hlen.cur_vars_le; have hwv := hlen.wvec_len; have hws := hlen.wstk_len_arr
  have hsz2_32 : fullWatchSizeCore k lit.toNat + 2 < 2 ^ 32 := by omega
  have h2l1_lt : 2 * lit.toNat + 1 < k.wvec.length := by rw [hwv]; omega
  have hw0_lt : wend < k.wstk.length := by rw [hws]; dsimp [wend]; omega
  have hw1_lt : wend + 1 < k.wstk.length := by rw [hws]; dsimp [wend]; omega
  have hoff_all : ∀ l, fullWatchOffCore k' l = fullWatchOffCore k l := fun l => by
    unfold fullWatchOffCore; dsimp [k']; rw [List.getElem?_set_ne (by omega)]
  have hsz_lit : fullWatchSizeCore k' lit.toNat = fullWatchSizeCore k lit.toNat + 2 := by
    unfold fullWatchSizeCore; dsimp [k']
    rw [List.getElem?_set_self h2l1_lt, Option.getD_some, bv32_ofNat_toNat_lt hsz2_32]; rfl
  have hsz_ne : ∀ l, l ≠ lit.toNat → fullWatchSizeCore k' l = fullWatchSizeCore k l := by
    intro l hne; unfold fullWatchSizeCore; dsimp [k']; rw [List.getElem?_set_ne (by omega)]
  have hwstk_ne : ∀ j < wend, k'.wstk[j]? = k.wstk[j]? := fun j hj => by
    dsimp [k']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hlen' : k'.LengthsOk c :=
    { hlen with wstk_len_arr := by simp [k', hws], wvec_len := by simp [k', hwv], wlen_le := hfit2 }
  have hlay' : WatchStackLayout k' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl; rw [hoff_all l]; by_cases hll : l = lit.toNat
      · subst hll; rw [hsz_lit]; dsimp [k']; omega
      · rw [hsz_ne l hll]; exact Nat.le_trans (hlay.bounds l hl) (by dsimp [k']; omega)
    · intro l hl hpos; rw [hoff_all l]; by_cases hll : l = lit.toNat
      · subst hll; exact hlay.pos_off lit.toNat hl hrsz_pos
      · rw [hsz_ne l hll] at hpos; exact hlay.pos_off l hl hpos
    · intro l1 l2 h1 h2 hne hp1 hp2
      rw [hoff_all l1, hoff_all l2]
      by_cases hl1 : l1 = lit.toNat
      · subst hl1; rw [hsz_lit]; rw [hsz_ne l2 hne.symm] at hp2 ⊢
        rcases hlay.disjoint lit.toNat l2 h1 h2 hne hrsz_pos hp2 with h | h
        · have hb2 := hlay.bounds l2 h2; rw [heq_end] at h; exfalso; omega
        · right; exact h
      · by_cases hl2 : l2 = lit.toNat
        · subst hl2; rw [hsz_lit]; rw [hsz_ne l1 hl1] at hp1 ⊢
          rcases hlay.disjoint l1 lit.toNat h1 h2 hne hp1 hrsz_pos with h | h
          · left; exact h
          · have hb1 := hlay.bounds l1 h1; rw [heq_end] at h; exfalso; omega
        · rw [hsz_ne l1 hl1] at hp1 ⊢; rw [hsz_ne l2 hl2] at hp2 ⊢
          exact hlay.disjoint l1 l2 h1 h2 hne hp1 hp2
    · intro l hl idx hidx; rw [hoff_all l]; by_cases hll : l = lit.toNat
      · subst hll; rw [hsz_lit] at hidx
        by_cases hlt : idx < fullWatchSizeCore k lit.toNat
        · rw [hwstk_ne _ (by omega)]; exact hlay.no_sentinel lit.toNat hl idx hlt
        · have hidx_eq : idx = fullWatchSizeCore k lit.toNat ∨
              idx = fullWatchSizeCore k lit.toNat + 1 := by omega
          rcases hidx_eq with rfl | rfl
          · have : fullWatchOffCore k lit.toNat + fullWatchSizeCore k lit.toNat = wend := heq_end
            rw [this]; dsimp [k']
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hw0_lt]
            intro heq; rw [Option.some.inj heq] at hw0_f; exact absurd hw0_f (by decide)
          · have : fullWatchOffCore k lit.toNat + (fullWatchSizeCore k lit.toNat + 1) =
                wend + 1 := by omega
            rw [this]; dsimp [k']
            rw [List.getElem?_set_self (by rw [List.length_set]; exact hw1_lt)]
            intro heq; have h := Option.some.inj heq; rw [h] at hcr_lt; revert hcr_lt; decide
      · rw [hsz_ne l hll] at hidx; have hb := hlay.bounds l hl
        rw [hwstk_ne _ (by omega)]; exact hlay.no_sentinel l hl idx hidx
  refine ⟨hlen', hlay', fun l _ => hoff_all l,
    fun l hl hne => ⟨hsz_ne l hne, fun j hj => by
      have hb := hlay.bounds l hl; rw [hoff_all l]; exact hwstk_ne _ (by omega)⟩,
    hsz_lit, fun j hj => by rw [hoff_all lit.toNat]; exact hwstk_ne _ (by omega), ?_, ?_⟩
  · rw [hoff_all lit.toNat, heq_end]; dsimp [k']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hw0_lt]
  · rw [hoff_all lit.toNat, show fullWatchOffCore k lit.toNat + fullWatchSizeCore k lit.toNat + 1 =
      wend + 1 by omega]
    dsimp [k']; rw [List.getElem?_set_self (by rw [List.length_set]; exact hw1_lt)]

theorem s15_append_sentinel_layout {c : FullCfg} {k : FullCoreState}
    (hlay : WatchStackLayout k) (hlen : k.LengthsOk c) {lit w0 cref : BitVec 32}
    (hlit : lit.toNat < 2 * k.cur_vars) (hrsz_pos : 0 < fullWatchSizeCore k lit.toNat)
    (hsent : k.wstk[fullWatchOffCore k lit.toNat + fullWatchSizeCore k lit.toNat]? =
      some 0xFFFFFFFF#32)
    (hnext : k.wstk[fullWatchOffCore k lit.toNat + fullWatchSizeCore k lit.toNat + 1]? =
      some 0xFFFFFFFF#32)
    (hnext_lt : fullWatchOffCore k lit.toNat + fullWatchSizeCore k lit.toNat + 1 < k.wlen)
    (hw0_f : (w0 &&& 0x80000000#32) = 0#32) (hcr_lt : cref.toNat < 0x80000000) :
    let roff := fullWatchOffCore k lit.toNat
    let rsz := fullWatchSizeCore k lit.toNat
    let k' : FullCoreState :=
      { k with
        wstk := (k.wstk.set (roff + rsz) w0).set (roff + rsz + 1) cref
        wvec := k.wvec.set (2 * lit.toNat + 1) (BitVec.ofNat 32 (rsz + 2)) }
    k'.LengthsOk c ∧ WatchStackLayout k' ∧
    (∀ l, l ≠ lit.toNat → fullWatchOffCore k' l = fullWatchOffCore k l) ∧
    (∀ l < 2 * k.cur_vars, l ≠ lit.toNat →
      fullWatchSizeCore k' l = fullWatchSizeCore k l ∧
      ∀ j < fullWatchSizeCore k l,
        k'.wstk[fullWatchOffCore k' l + j]? = k.wstk[fullWatchOffCore k l + j]?) ∧
    fullWatchSizeCore k' lit.toNat = fullWatchSizeCore k lit.toNat + 2 ∧
    (∀ j < fullWatchSizeCore k lit.toNat,
      k'.wstk[fullWatchOffCore k' lit.toNat + j]? =
        k.wstk[fullWatchOffCore k lit.toNat + j]?) ∧
    k'.wstk[fullWatchOffCore k' lit.toNat + fullWatchSizeCore k lit.toNat]? = some w0 ∧
    k'.wstk[fullWatchOffCore k' lit.toNat + fullWatchSizeCore k lit.toNat + 1]? = some cref := by
  intro roff rsz k'
  have hwc := c.hwcap; have hmaxv := c.hmaxv; unfold dimacsBound at hwc hmaxv
  have hcv := hlen.cur_vars_le; have hwv := hlen.wvec_len; have hws := hlen.wstk_len_arr
  have hwlen_le := hlen.wlen_le
  have hsz2_32 : rsz + 2 < 2 ^ 32 := by omega
  have h2l1_lt : 2 * lit.toNat + 1 < k.wvec.length := by rw [hwv]; omega
  have hw0_lt : roff + rsz < k.wstk.length := by rw [hws]; omega
  have hw1_lt : roff + rsz + 1 < k.wstk.length := by rw [hws]; omega
  have hoff_all : ∀ l, fullWatchOffCore k' l = fullWatchOffCore k l := fun l => by
    unfold fullWatchOffCore; dsimp [k']; rw [List.getElem?_set_ne (by omega)]
  have hsz_lit : fullWatchSizeCore k' lit.toNat = rsz + 2 := by
    unfold fullWatchSizeCore; dsimp [k']
    rw [List.getElem?_set_self h2l1_lt, Option.getD_some, bv32_ofNat_toNat_lt hsz2_32]
  have hsz_ne : ∀ l, l ≠ lit.toNat → fullWatchSizeCore k' l = fullWatchSizeCore k l := by
    intro l hne; unfold fullWatchSizeCore; dsimp [k']; rw [List.getElem?_set_ne (by omega)]
  have hdisj_other : ∀ l < 2 * k.cur_vars, l ≠ lit.toNat → ∀ idx < fullWatchSizeCore k l,
      fullWatchOffCore k l + idx ≠ roff + rsz ∧ fullWatchOffCore k l + idx ≠ roff + rsz + 1 := by
    intro l hl hne idx hidx
    rcases Nat.eq_zero_or_pos (fullWatchSizeCore k l) with hz | hpos
    · omega
    · rcases hlay.disjoint l lit.toNat hl hlit hne hpos hrsz_pos with h1 | h2
      · constructor <;> omega
      · have hns0 := hlay.no_sentinel l hl idx hidx
        have hlt1 : fullWatchOffCore k l + idx ≠ roff + rsz := fun heq => by
          rw [heq] at hns0; exact hns0 hsent
        have hlt2 : fullWatchOffCore k l + idx ≠ roff + rsz + 1 := fun heq => by
          rw [heq] at hns0; exact hns0 hnext
        exact ⟨hlt1, hlt2⟩
  have hother_ub : ∀ l < 2 * k.cur_vars, l ≠ lit.toNat → 0 < fullWatchSizeCore k l →
      roff + (rsz + 2) ≤ fullWatchOffCore k l ∨
        fullWatchOffCore k l + fullWatchSizeCore k l ≤ roff := by
    intro l hl hne hpos
    rcases hlay.disjoint lit.toNat l hlit hl hne.symm hrsz_pos hpos with h1 | h2
    · by_cases hlt : roff + (rsz + 2) ≤ fullWatchOffCore k l
      · exact Or.inl hlt
      · exfalso; have hlt' : fullWatchOffCore k l < roff + rsz + 2 := Nat.lt_of_not_le hlt
        have hidx_eq : fullWatchOffCore k l = roff + rsz ∨
            fullWatchOffCore k l = roff + rsz + 1 := by omega
        have hns0 := hlay.no_sentinel l hl 0 hpos
        rcases hidx_eq with heq | heq <;> rw [Nat.add_zero, heq] at hns0
        · exact hns0 hsent
        · exact hns0 hnext
    · right; exact h2
  have hwstk_other : ∀ l < 2 * k.cur_vars, l ≠ lit.toNat → ∀ j < fullWatchSizeCore k l,
      k'.wstk[fullWatchOffCore k' l + j]? = k.wstk[fullWatchOffCore k l + j]? := by
    intro l hl hne j hj; obtain ⟨hn0, hn1⟩ := hdisj_other l hl hne j hj
    rw [hoff_all l]; dsimp [k']
    rw [List.getElem?_set_ne (Ne.symm hn1), List.getElem?_set_ne (Ne.symm hn0)]
  have hwstk_lit_old : ∀ j < rsz, k'.wstk[roff + j]? = k.wstk[roff + j]? := fun j hj => by
    dsimp [k']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hlen' : k'.LengthsOk c :=
    { hlen with wstk_len_arr := by simp [k', hws], wvec_len := by simp [k', hwv] }
  have hlay' : WatchStackLayout k' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl; rw [hoff_all l]; by_cases hll : l = lit.toNat
      · subst hll; rw [hsz_lit]; dsimp [k']; omega
      · rw [hsz_ne l hll]; exact hlay.bounds l hl
    · intro l hl hpos; rw [hoff_all l]; by_cases hll : l = lit.toNat
      · subst hll; exact hlay.pos_off lit.toNat hl hrsz_pos
      · rw [hsz_ne l hll] at hpos; exact hlay.pos_off l hl hpos
    · intro l1 l2 h1 h2 hne hp1 hp2; rw [hoff_all l1, hoff_all l2]
      by_cases hl1 : l1 = lit.toNat
      · subst hl1; rw [hsz_lit]; rw [hsz_ne l2 hne.symm] at hp2 ⊢
        exact hother_ub l2 h2 hne.symm hp2
      · by_cases hl2 : l2 = lit.toNat
        · subst hl2; rw [hsz_lit]; rw [hsz_ne l1 hl1] at hp1 ⊢
          exact (hother_ub l1 h1 hl1 hp1).symm
        · rw [hsz_ne l1 hl1] at hp1 ⊢; rw [hsz_ne l2 hl2] at hp2 ⊢
          exact hlay.disjoint l1 l2 h1 h2 hne hp1 hp2
    · intro l hl idx hidx; by_cases hll : l = lit.toNat
      · subst hll; rw [hoff_all lit.toNat]; rw [hsz_lit] at hidx
        by_cases hlt : idx < rsz
        · rw [hwstk_lit_old idx hlt]; exact hlay.no_sentinel lit.toNat hl idx hlt
        · have hidx_eq : idx = rsz ∨ idx = rsz + 1 := by omega
          rcases hidx_eq with rfl | rfl
          · dsimp [k']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hw0_lt]
            intro heq; rw [Option.some.inj heq] at hw0_f; exact absurd hw0_f (by decide)
          · dsimp [k']
            rw [show fullWatchOffCore k lit.toNat + (rsz + 1) = roff + rsz + 1 by
                dsimp [roff]; omega,
              List.getElem?_set_self (by rw [List.length_set]; exact hw1_lt)]
            intro heq; have h := Option.some.inj heq; rw [h] at hcr_lt; revert hcr_lt; decide
      · rw [hsz_ne l hll] at hidx; rw [hwstk_other l hl hll idx hidx]
        exact hlay.no_sentinel l hl idx hidx
  refine ⟨hlen', hlay', fun l _ => hoff_all l,
    fun l hl hne => ⟨hsz_ne l hne, hwstk_other l hl hne⟩, hsz_lit,
    fun j hj => by rw [hoff_all lit.toNat]; exact hwstk_lit_old j hj, ?_, ?_⟩
  · rw [hoff_all lit.toNat]; dsimp [k']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hw0_lt]
  · rw [hoff_all lit.toNat]; dsimp [k']
    rw [List.getElem?_set_self (by rw [List.length_set]; exact hw1_lt)]

theorem s15_flush_step_preserves {_c : FullCfg} {F_cur : List (List Nat)}
    {k k' : FullCoreState} {skip_lit : Nat} {w0 cref : BitVec 32} {lit : Nat}
    (hcv : k'.cur_vars = k.cur_vars)
    (haref : ∀ r ∈ fullArenaClauseRefsCore k, r ∈ fullArenaClauseRefsCore k')
    (hlit : lit < 2 * k.cur_vars) (hlit_ne : lit ≠ skip_lit)
    (hw0_flag : (w0 &&& 0x80000000#32) = 0#32) (hcr_lt : cref.toNat < 0x80000000)
    (hcr_ref : cref.toNat ∈ fullArenaClauseRefsCore k')
    (hoff_ne : ∀ l, l ≠ lit → fullWatchOffCore k' l = fullWatchOffCore k l)
    (hother : ∀ l < 2 * k.cur_vars, l ≠ lit →
      fullWatchSizeCore k' l = fullWatchSizeCore k l ∧
      ∀ idx < fullWatchSizeCore k l,
        k'.wstk[fullWatchOffCore k' l + idx]? = k.wstk[fullWatchOffCore k l + idx]?)
    (hlit_ok : fullWatchSizeCore k' lit = fullWatchSizeCore k lit + 2 ∧
      (∀ idx < fullWatchSizeCore k lit,
        k'.wstk[fullWatchOffCore k' lit + idx]? = k.wstk[fullWatchOffCore k lit + idx]?) ∧
      k'.wstk[fullWatchOffCore k' lit + fullWatchSizeCore k lit]? = some w0 ∧
      k'.wstk[fullWatchOffCore k' lit + fullWatchSizeCore k lit + 1]? = some cref)
    (hlay' : WatchStackLayout k') :
    (WatchesInv F_cur k → WatchesInv F_cur k') ∧
    (skip_lit < 2 * k.cur_vars → ∀ off q p end_v, SplitWatchesInv F_cur k skip_lit off q p end_v →
      let off' := fullWatchOffCore k' skip_lit
      SplitWatchesInv F_cur k' skip_lit off'
        (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) := by
  constructor
  · intro hw; refine ⟨hlay', fun l hl' => ?_⟩; have hl : l < 2 * k.cur_vars := hcv ▸ hl'
    by_cases hll : l = lit
    · rw [hll, hlit_ok.1]
      exact watchSlice_append_large (k := k) (p := fullWatchOffCore k lit)
        (hcv ▸ Nat.le_refl _) haref hlit_ok.2.1 (hll ▸ hw.slices l hl)
        hlit_ok.2.2.1 hlit_ok.2.2.2 hw0_flag hcr_lt hcr_ref
    · have ⟨hsz, hcp⟩ := hother l hl hll; rw [hoff_ne l hll, hsz]
      exact WatchSliceOk.mono (k := k) (by rw [CNF.entails_def]; exact fun _ p => p)
        (hcv ▸ Nat.le_refl _) haref (fun idx hlo hhi => by
          change fullWatchOffCore k l ≤ idx at hlo
          change idx < fullWatchOffCore k l + fullWatchSizeCore k l at hhi
          have := hcp (idx - fullWatchOffCore k l) (by omega)
          rwa [hoff_ne l hll,
            show fullWatchOffCore k l + (idx - fullWatchOffCore k l) = idx by omega] at this)
        (hw.slices l hl)
  · intro hskip off q p end_v hsw
    have hoff_eq : fullWatchOffCore k' skip_lit = off := by
      rw [hoff_ne skip_lit hlit_ne.symm, hsw.off_eq]
    have hsw' := SplitWatchesInv.push_nonskip (w0 := w0.toNat) (cref := cref.toNat)
      hcv haref hlit hlit_ne hsw hskip hlay' hother
      ⟨hlit_ok.1, hlit_ok.2.1,
        by simpa [bv32_ofNat_toNat_lt w0.isLt] using hlit_ok.2.2.1,
        by simpa [bv32_ofNat_toNat_lt cref.isLt] using hlit_ok.2.2.2⟩
      (by simpa [bv32_ofNat_toNat_lt w0.isLt] using hw0_flag)
      hcr_lt hcr_ref
    simpa only [hoff_eq] using hsw'

theorem s15_flush_step_false_preserves {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} {skip_lit : Nat}
    (hlen : k.LengthsOk c) (hlay : WatchStackLayout k) (_hs_len : k.wstk.length = c.wcap)
    {repl : BitVec 32} (_hrepl : repl.toNat < 2 * k.cur_vars)
    {w0 cref : BitVec 32} (hwstk' : List (BitVec 32))
    (hws_len' : hwstk'.length = c.wcap)
    (hhold : ∀ l < 2 * k.cur_vars, l ≠ repl.toNat → ∀ idx < fullWatchSizeCore k l,
      hwstk'[fullWatchOffCore k l + idx]? = k.wstk[fullWatchOffCore k l + idx]?)
    (hhold_r : ∀ idx < fullWatchSizeCore k repl.toNat,
      hwstk'[fullWatchOffCore k repl.toNat + idx]? = k.wstk[fullWatchOffCore k repl.toNat + idx]?)
    (_hset0 : hwstk'[fullWatchOffCore k repl.toNat + fullWatchSizeCore k repl.toNat]? = some w0)
    (_hset1 : hwstk'[fullWatchOffCore k repl.toNat + fullWatchSizeCore k repl.toNat + 1]? =
      some cref) :
    let k' : FullCoreState := { k with wstk := hwstk' }
    k'.LengthsOk c ∧ WatchStackLayout k' ∧
    (WatchesInv F_cur k → WatchesInv F_cur k') ∧
    (skip_lit < 2 * k.cur_vars → ∀ off q p end_v, SplitWatchesInv F_cur k skip_lit off q p end_v →
      let off' := fullWatchOffCore k' skip_lit
      SplitWatchesInv F_cur k' skip_lit off'
        (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) := by
  intro k'
  have hlen' : k'.LengthsOk c := { hlen with wstk_len_arr := hws_len' }
  have hns : ∀ l < 2 * k.cur_vars, ∀ idx < fullWatchSizeCore k l,
      hwstk'[fullWatchOffCore k l + idx]? ≠ some 0xFFFFFFFF#32 := fun l hl idx hidx => by
    by_cases hlr : l = repl.toNat
    · subst hlr; rw [hhold_r idx hidx]; exact hlay.no_sentinel repl.toNat hl idx hidx
    · rw [hhold l hl hlr idx hidx]; exact hlay.no_sentinel l hl idx hidx
  have hlay' : WatchStackLayout k' :=
    ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, hns⟩
  have hw_mem : ∀ l < 2 * k.cur_vars, ∀ idx,
      fullWatchOffCore k l ≤ idx → idx < fullWatchOffCore k l + fullWatchSizeCore k l →
      hwstk'[idx]? = k.wstk[idx]? := fun l hl idx hlo hhi => by
    have heq : fullWatchOffCore k l + (idx - fullWatchOffCore k l) = idx := by omega
    by_cases hlr : l = repl.toNat
    · subst hlr
      have := hhold_r (idx - fullWatchOffCore k repl.toNat) (by omega); rwa [heq] at this
    · have := hhold l hl hlr (idx - fullWatchOffCore k l) (by omega); rwa [heq] at this
  refine ⟨hlen', hlay', ?_, ?_⟩
  · intro hw; refine ⟨hlay', fun l hl => WatchSliceOk.mono (k := k)
      (by rw [CNF.entails_def]; exact fun _ p => p) (Nat.le_refl _) (fun _ r => r)
      (fun idx hlo hhi => hw_mem l hl idx hlo hhi) (hw.slices l hl)⟩
  · intro hskip off q p end_v hsw
    have hoff_eq : fullWatchOffCore k' skip_lit = off := hsw.off_eq
    have hq_ge := hsw.q_ge; have hq_le := hsw.q_le_p; have hp_le := hsw.p_le_end
    simpa only [hoff_eq, Nat.sub_self, Nat.add_sub_cancel' hq_ge,
      Nat.add_sub_cancel' (Nat.le_trans hq_ge hq_le),
      Nat.add_sub_cancel' (Nat.le_trans hq_ge (Nat.le_trans hq_le hp_le))] using
      SplitWatchesInv.mk hlay' hsw.off_eq hsw.sz_eq hsw.sz_pos hq_ge hq_le hp_le
        (fun l hl hne => WatchSliceOk.mono (k := k)
          (by rw [CNF.entails_def]; exact fun _ p => p) (Nat.le_refl _) (fun _ r => r)
          (fun idx hlo hhi => hw_mem l hl idx hlo hhi) (hsw.other_slices l hl hne))
        (WatchSliceOk.mono (k := k) (by rw [CNF.entails_def]; exact fun _ p => p) (Nat.le_refl _)
          (fun _ r => r) (fun idx hlo hhi =>
          hw_mem skip_lit hskip idx (by rw [hsw.off_eq]; exact hlo)
            (by rw [hsw.off_eq, hsw.sz_eq]; omega)) hsw.kept_slice)
        (WatchSliceOk.mono (k := k) (by rw [CNF.entails_def]; exact fun _ p => p) (Nat.le_refl _)
          (fun _ r => r) (fun idx hlo hhi =>
          hw_mem skip_lit hskip idx (by rw [hsw.off_eq]; omega)
            (by rw [hsw.off_eq, hsw.sz_eq]; omega)) hsw.rem_slice)

theorem SplitWatchesInv.finish_compact_wlp {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} {not_lit off q end_v : Nat}
    (h : SplitWatchesInv F_cur k not_lit off q end_v end_v) (hc : c.wcap < 2 ^ 32)
    (hlen : k.LengthsOk c) (hnot : not_lit < 2 * k.cur_vars)
    (hkept_wlp : WatchLargePairsOk { k with oom := 0#64 } not_lit
      (watchLargePairs k.wstk off (q - off)))
    (hother_wlp : ∀ l < 2 * k.cur_vars, l ≠ not_lit →
      WatchLargePairsOk { k with oom := 0#64 } l
        (watchLargePairs k.wstk (fullWatchOffCore k l) (fullWatchSizeCore k l))) :
    let k' : FullCoreState :=
      { k with wvec := k.wvec.set (2 * not_lit + 1) (BitVec.ofNat 32 (q - off)) }
    ∀ l < 2 * k'.cur_vars,
      WatchLargePairsOk { k' with oom := 0#64 } l
        (watchLargePairs k'.wstk (fullWatchOffCore k' l) (fullWatchSizeCore k' l)) := by
  intro k' l hl
  change l < 2 * k.cur_vars at hl
  have hb := h.layout.bounds not_lit hnot
  have hwlen := hlen.wlen_le; have hcv := hlen.cur_vars_le
  have hq_le := h.q_le_p; have hq_ge := h.q_ge; have hp_le := h.p_le_end; have hsz := h.sz_eq
  rw [h.off_eq, hsz] at hb
  have hq32 : q - off < 2 ^ 32 := by omega
  have hwlen_vec : k.wvec.length = 4 * c.max_vars := hlen.wvec_len
  have hoff_eq : fullWatchOffCore k' l = fullWatchOffCore k l := by
    unfold fullWatchOffCore; dsimp only [k']; rw [List.getElem?_set_ne (by omega)]
  by_cases hln : l = not_lit
  · subst hln
    have hsz' : fullWatchSizeCore k' l = q - off := by
      unfold fullWatchSizeCore; dsimp only [k']
      rw [List.getElem?_set_self (by rw [hwlen_vec]; omega), Option.getD_some,
        bv32_ofNat_toNat_lt hq32]
    rw [hoff_eq, hsz', h.off_eq]
    exact watchLargePairsOk_congr hkept_wlp rfl (fun _ r => r) (fun _ _ => rfl) fun pr hmem hng =>
      (hkept_wlp.2 pr hmem).2.2 rfl hng
  · have hsz' : fullWatchSizeCore k' l = fullWatchSizeCore k l := by
      unfold fullWatchSizeCore; dsimp only [k']; rw [List.getElem?_set_ne (by omega)]
    rw [hoff_eq, hsz']
    exact watchLargePairsOk_congr (hother_wlp l hl hln) rfl (fun _ r => r) (fun _ _ => rfl)
      fun pr hmem hng => ((hother_wlp l hl hln).2 pr hmem).2.2 rfl hng

theorem delayedWatchesPairsOk_congr {k k' : FullCoreState} {del : List (BitVec 32)}
    {idx dlen skip_lit : Nat} (h : DelayedWatchesPairsOk k del idx dlen skip_lit)
    (hcv : k'.cur_vars = k.cur_vars)
    (hgb : ∀ r, fullArenaClauseGarbCore k' r = fullArenaClauseGarbCore k r)
    (har : ∀ r : Nat, k'.arena[r]? = k.arena[r]?)
    (hws : k'.wstk = k.wstk) (hwv : k'.wvec = k.wvec) :
    DelayedWatchesPairsOk k' del idx dlen skip_lit := by
  refine ⟨h.1, fun j hj1 hj2 => ?_⟩
  obtain ⟨hw0, hne, hnot, hslot⟩ := h.2 j hj1 hj2
  have hoff : fullWatchOffCore k' (del[3 * j]?.getD 0#32).toNat =
      fullWatchOffCore k (del[3 * j]?.getD 0#32).toNat := by
    unfold fullWatchOffCore; rw [hwv]
  have hsz : fullWatchSizeCore k' (del[3 * j]?.getD 0#32).toNat =
      fullWatchSizeCore k (del[3 * j]?.getD 0#32).toNat := by
    unfold fullWatchSizeCore; rw [hwv]
  refine ⟨hcv ▸ hw0, hne, by rw [hws, hoff, hsz]; exact hnot, fun hng => ?_⟩
  rw [har ((del[3 * j + 2]?.getD 0#32).toNat + 3), har ((del[3 * j + 2]?.getD 0#32).toNat + 4)]
  exact hslot ((hgb _).symm.trans hng)

theorem delayedWatchesPairsOk_push {k : FullCoreState} {del : List (BitVec 32)}
    {dlen skip_lit : Nat} {repl w0 cref : BitVec 32}
    (h : DelayedWatchesPairsOk k del 0 dlen skip_lit) (hdl : 3 * dlen + 2 < del.length)
    (hw0_lt : w0.toNat < 2 * k.cur_vars) (hne : repl.toNat ≠ skip_lit)
    (hnot_wlp : cref.toNat ∉ (watchLargePairs k.wstk (fullWatchOffCore k repl.toNat)
      (fullWatchSizeCore k repl.toNat)).map (·.2.toNat))
    (hnot_del : ∀ j < dlen, (del[3 * j + 2]?.getD 0#32).toNat ≠ cref.toNat)
    (hslot : fullArenaClauseGarbCore k cref.toNat = false →
      (k.arena[cref.toNat + 3]?.getD 0#32).toNat = repl.toNat ∨
      (k.arena[cref.toNat + 4]?.getD 0#32).toNat = repl.toNat) :
    DelayedWatchesPairsOk k
      (((del.set (3 * dlen) repl).set (3 * dlen + 1) w0).set (3 * dlen + 2) cref)
      0 (dlen + 1) skip_lit := by
  let del' := ((del.set (3 * dlen) repl).set (3 * dlen + 1) w0).set (3 * dlen + 2) cref
  have hg_old : ∀ j < dlen, del'[3 * j]? = del[3 * j]? ∧ del'[3 * j + 1]? = del[3 * j + 1]? ∧
      del'[3 * j + 2]? = del[3 * j + 2]? := fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only [del'] <;>
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
  have hg_new : del'[3 * dlen]? = some repl ∧ del'[3 * dlen + 1]? = some w0 ∧
      del'[3 * dlen + 2]? = some cref := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only [del']
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by omega)]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [List.length_set]; omega)]
    · rw [List.getElem?_set_self (by simp; omega)]
  refine ⟨?_, fun j _ hj => ?_⟩
  · simp only [Nat.sub_zero, Nat.zero_add, List.range_succ, List.map_append, List.map_singleton]
    have hmap_eq : ((List.range dlen).map fun m => (del'[3 * m + 2]?.getD 0#32).toNat) =
        ((List.range dlen).map fun m => (del[3 * m + 2]?.getD 0#32).toNat) := by
      refine List.map_congr_left fun m hm => ?_
      rw [List.mem_range] at hm; rw [(hg_old m hm).2.2]
    rw [hmap_eq, hg_new.2.2, Option.getD_some]
    refine List.nodup_append.mpr ⟨by simpa using h.1, by simp, fun _ h1 _ h2 heq => ?_⟩
    simp only [List.mem_singleton] at h2; subst h2
    obtain ⟨m, hm, hm_eq⟩ := List.mem_map.mp h1
    rw [List.mem_range] at hm; exact hnot_del m hm (hm_eq.trans heq)
  · by_cases heq : j = dlen
    · subst heq
      rw [hg_new.1, hg_new.2.1, hg_new.2.2, Option.getD_some, Option.getD_some, Option.getD_some]
      exact ⟨hw0_lt, hne, hnot_wlp, hslot⟩
    · have hlt : j < dlen := by omega
      obtain ⟨h0, h1, h2⟩ := hg_old j hlt
      rw [h0, h1, h2]; exact h.2 j (Nat.zero_le _) hlt

theorem s15_flush_step_wlp_true {F_cur : List (List Nat)} {k k' : FullCoreState}
    {del : List (BitVec 32)} {idx dlen skip_lit : Nat} {lit w0 cref : BitVec 32}
    (hcv : k'.cur_vars = k.cur_vars) (har : k'.arena = k.arena) (hal : k'.arena_len = k.arena_len)
    (hidx_lt : idx < dlen)
    (hlit_get : (del[3 * idx]?.getD 0#32) = lit)
    (hw0_get : (del[3 * idx + 1]?.getD 0#32) = w0)
    (hcr_get : (del[3 * idx + 2]?.getD 0#32) = cref)
    (hlit : lit.toNat < 2 * k.cur_vars) (hlit_ne : lit.toNat ≠ skip_lit)
    (hw0_flag : (w0 &&& 0x80000000#32) = 0#32)
    (hcr_ref : cref.toNat ∈ fullArenaClauseRefsCore k')
    (hother : ∀ l < 2 * k.cur_vars, l ≠ lit.toNat →
      fullWatchSizeCore k' l = fullWatchSizeCore k l ∧
      ∀ j < fullWatchSizeCore k l,
        k'.wstk[fullWatchOffCore k' l + j]? = k.wstk[fullWatchOffCore k l + j]?)
    (hlit_ok : fullWatchSizeCore k' lit.toNat = fullWatchSizeCore k lit.toNat + 2 ∧
      (∀ j < fullWatchSizeCore k lit.toNat,
        k'.wstk[fullWatchOffCore k' lit.toNat + j]? = k.wstk[fullWatchOffCore k lit.toNat + j]?) ∧
      k'.wstk[fullWatchOffCore k' lit.toNat + fullWatchSizeCore k lit.toNat]? = some w0 ∧
      k'.wstk[fullWatchOffCore k' lit.toNat + fullWatchSizeCore k lit.toNat + 1]? = some cref)
    (hws_cur : ∀ l < 2 * k.cur_vars, l ≠ skip_lit →
      WatchSliceOk F_cur k l (fullWatchOffCore k l) (fullWatchSizeCore k l))
    (hdel_cur : DelayedWatchesOk k del dlen skip_lit)
    (hdp_cur : DelayedWatchesPairsOk k del idx dlen skip_lit)
    (hwlp_cur : ∀ l < 2 * k.cur_vars, l ≠ skip_lit →
      WatchLargePairsOk { k with oom := 0#64 } l
        (watchLargePairs k.wstk (fullWatchOffCore k l) (fullWatchSizeCore k l))) :
    DelayedWatchesPairsOk k' del (idx + 1) dlen skip_lit ∧
    (∀ l < 2 * k'.cur_vars, l ≠ skip_lit →
      WatchLargePairsOk { k' with oom := 0#64 } l
        (watchLargePairs k'.wstk (fullWatchOffCore k' l) (fullWatchSizeCore k' l))) ∧
    (skip_lit < 2 * k.cur_vars →
      fullWatchSizeCore k' skip_lit = fullWatchSizeCore k skip_lit ∧
      ∀ j < fullWatchSizeCore k skip_lit,
        k'.wstk[fullWatchOffCore k' skip_lit + j]? = k.wstk[fullWatchOffCore k skip_lit + j]?) := by
  have href_k : ∀ r, r ∈ fullArenaClauseRefsCore k → r ∈ fullArenaClauseRefsCore k' := by
    unfold fullArenaClauseRefsCore; rw [har, hal]; exact fun _ h => h
  have hgb_eq : ∀ r, fullArenaClauseGarbCore k' r = fullArenaClauseGarbCore k r := fun r => by
    unfold fullArenaClauseGarbCore fullArenaHdrCore; rw [har]
  have hlit_wlp : ∀ l < 2 * k.cur_vars, l ≠ skip_lit →
      watchLargePairs k'.wstk (fullWatchOffCore k' l) (fullWatchSizeCore k' l) =
      if l = lit.toNat then
        watchLargePairs k.wstk (fullWatchOffCore k lit.toNat) (fullWatchSizeCore k lit.toNat) ++
          [(w0, cref)]
      else watchLargePairs k.wstk (fullWatchOffCore k l) (fullWatchSizeCore k l) := by
    intro l hl hne_sk
    by_cases hll : l = lit.toNat
    · rw [ite_eq_left hll, hll, hlit_ok.1]
      have hpre_w : WatchSliceOk F_cur k' lit.toNat (fullWatchOffCore k' lit.toNat)
          (fullWatchSizeCore k lit.toNat) :=
        watchSlice_relocate (by rw [CNF.entails_def]; exact fun _ p => p)
          (hcv ▸ Nat.le_refl _) href_k hlit_ok.2.1 (hws_cur lit.toNat hlit hlit_ne)
      rw [watchLargePairs_append_pair hpre_w hlit_ok.2.2.1 hlit_ok.2.2.2 hw0_flag]
      congr 1; exact watchLargePairs_congr fun j hj => hlit_ok.2.1 j hj
    · rw [ite_eq_right hll]
      have ⟨hsz, hpre⟩ := hother l hl hll
      rw [hsz]
      exact watchLargePairs_congr fun j hj => hpre j hj
  obtain ⟨hnd_range, hdel_all⟩ := hdp_cur
  obtain ⟨hw0_lt, _, hcr_notin, hslot⟩ := hdel_all idx (Nat.le_refl _) hidx_lt
  rw [hw0_get] at hw0_lt; rw [hlit_get, hcr_get] at hcr_notin; rw [hlit_get, hcr_get] at hslot
  have hcr_ne_next : ∀ j, idx + 1 ≤ j → j < dlen →
      (del[3 * j + 2]?.getD 0#32).toNat ≠ cref.toNat := fun j hj1 hj2 heq => by
    have hnd' : ((List.range (dlen - idx)).map fun m =>
        (del[3 * (idx + m) + 2]?.getD 0#32).toNat).Nodup := hnd_range
    rw [show dlen - idx = (dlen - (idx + 1)) + 1 by omega, List.range_succ_eq_map,
      List.map_cons, List.map_map, Nat.add_zero, List.nodup_cons] at hnd'
    apply hnd'.1
    simp only [Nat.add_zero, hcr_get]
    refine List.mem_map.mpr ⟨j - (idx + 1), List.mem_range.mpr (by omega), ?_⟩
    change (del[3 * (idx + Nat.succ (j - (idx + 1))) + 2]?.getD 0#32).toNat = _
    rw [show idx + Nat.succ (j - (idx + 1)) = j by omega]; exact heq
  refine ⟨⟨?_, fun j hj1 hj2 => ?_⟩, fun l hl' hne_sk => ?_,
      fun hsk => hother skip_lit hsk hlit_ne.symm⟩
  · have hnd' := hnd_range
    rw [show dlen - idx = (dlen - (idx + 1)) + 1 by omega, List.range_succ_eq_map,
      List.map_cons, List.map_map, List.nodup_cons] at hnd'
    have hmap_eq : ((List.range (dlen - (idx + 1))).map fun m =>
          (del[3 * (idx + 1 + m) + 2]?.getD 0#32).toNat) =
        ((List.range (dlen - (idx + 1))).map
          ((fun m => (del[3 * (idx + m) + 2]?.getD 0#32).toNat) ∘ Nat.succ)) := by
      refine List.map_congr_left fun m _ => ?_
      change (del[3 * (idx + 1 + m) + 2]?.getD 0#32).toNat =
        (del[3 * (idx + Nat.succ m) + 2]?.getD 0#32).toNat
      rw [show idx + 1 + m = idx + Nat.succ m by omega]
    rw [hmap_eq]; exact hnd'.2
  · obtain ⟨hw0_j, hne_j, hnot_j, hslot_j⟩ := hdel_all j (by omega) hj2
    have hrepl_lt_j := (hdel_cur j hj2).1
    refine ⟨hcv ▸ hw0_j, hne_j, ?_, fun hng => by
      simpa only [har] using hslot_j ((hgb_eq _).symm.trans hng)⟩
    rw [hlit_wlp _ (hcv ▸ hrepl_lt_j) hne_j]
    split
    · rename_i hlj; rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
      rintro (hm | heq)
      · exact hnot_j (hlj ▸ hm)
      · exact hcr_ne_next j hj1 hj2 heq
    · exact hnot_j
  · have hl : l < 2 * k.cur_vars := hcv ▸ hl'
    rw [hlit_wlp l hl hne_sk]
    split
    · rename_i hll; subst hll
      have hprev := watchLargePairsOk_congr (hwlp_cur lit.toNat hlit hlit_ne) hcv href_k
        (fun r _ => hgb_eq r) fun pr hmem hng => by
          simpa only [har] using ((hwlp_cur lit.toNat hlit hlit_ne).2 pr hmem).2.2 rfl hng
      exact watchLargePairsOk_append_pair hprev (hcv ▸ hw0_lt) hcr_ref hcr_notin fun hng => by
        simpa only [har] using hslot ((hgb_eq _).symm.trans hng)
    · exact watchLargePairsOk_congr (hwlp_cur l hl hne_sk) hcv href_k
        (fun r _ => hgb_eq r) fun pr hmem hng => by
          simpa only [har] using ((hwlp_cur l hl hne_sk).2 pr hmem).2.2 rfl hng

theorem s15_flush_step_wlp_false {k k' : FullCoreState}
    {skip_lit : Nat} (hcv : k'.cur_vars = k.cur_vars)
    (har : k'.arena = k.arena) (hal : k'.arena_len = k.arena_len)
    (hslice_eq : ∀ l < 2 * k.cur_vars,
      fullWatchSizeCore k' l = fullWatchSizeCore k l ∧
      ∀ j < fullWatchSizeCore k l,
        k'.wstk[fullWatchOffCore k' l + j]? = k.wstk[fullWatchOffCore k l + j]?)
    (hwlp_cur : ∀ l < 2 * k.cur_vars, l ≠ skip_lit →
      WatchLargePairsOk { k with oom := 0#64 } l
        (watchLargePairs k.wstk (fullWatchOffCore k l) (fullWatchSizeCore k l))) :
    (∀ l < 2 * k'.cur_vars, l ≠ skip_lit →
      WatchLargePairsOk { k' with oom := 0#64 } l
        (watchLargePairs k'.wstk (fullWatchOffCore k' l) (fullWatchSizeCore k' l))) ∧
    (skip_lit < 2 * k.cur_vars →
      fullWatchSizeCore k' skip_lit = fullWatchSizeCore k skip_lit ∧
      ∀ j < fullWatchSizeCore k skip_lit,
        k'.wstk[fullWatchOffCore k' skip_lit + j]? = k.wstk[fullWatchOffCore k skip_lit + j]?) := by
  have href_k : ∀ r, r ∈ fullArenaClauseRefsCore k → r ∈ fullArenaClauseRefsCore k' := by
    unfold fullArenaClauseRefsCore; rw [har, hal]; exact fun _ h => h
  have hgb_eq : ∀ r, fullArenaClauseGarbCore k' r = fullArenaClauseGarbCore k r := fun r => by
    unfold fullArenaClauseGarbCore fullArenaHdrCore; rw [har]
  refine ⟨fun l hl' hne => ?_, fun hsk => hslice_eq skip_lit hsk⟩
  have hl : l < 2 * k.cur_vars := hcv ▸ hl'
  have ⟨hsz, hpre⟩ := hslice_eq l hl
  have hwp : watchLargePairs k'.wstk (fullWatchOffCore k' l) (fullWatchSizeCore k' l) =
      watchLargePairs k.wstk (fullWatchOffCore k l) (fullWatchSizeCore k l) := by
    rw [hsz]; exact watchLargePairs_congr fun j hj => hpre j hj
  rw [hwp]
  exact watchLargePairsOk_congr (hwlp_cur l hl hne) hcv href_k (fun r _ => hgb_eq r)
    fun pr hmem hng => by
      simpa only [har] using ((hwlp_cur l hl hne).2 pr hmem).2.2 rfl hng

structure FlushWlpInv (F_cur : List (List Nat)) (st0 st : FullState)
    (idx0 idx dlen skip_lit : Nat) : Prop where
  wlp : DelayedWatchesPairsOk st0.core st0.scratch.delayed idx0 dlen skip_lit →
    (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
      WatchSliceOk F_cur st0.core l (fullWatchOffCore st0.core l)
        (fullWatchSizeCore st0.core l)) →
    (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
      WatchLargePairsOk { st0.core with oom := 0#64 } l
        (watchLargePairs st0.core.wstk (fullWatchOffCore st0.core l)
          (fullWatchSizeCore st0.core l))) →
    DelayedWatchesPairsOk st.core st.scratch.delayed idx dlen skip_lit ∧
    (∀ l < 2 * st.core.cur_vars, l ≠ skip_lit →
      WatchSliceOk F_cur st.core l (fullWatchOffCore st.core l)
        (fullWatchSizeCore st.core l)) ∧
    (∀ l < 2 * st.core.cur_vars, l ≠ skip_lit →
      WatchLargePairsOk { st.core with oom := 0#64 } l
        (watchLargePairs st.core.wstk (fullWatchOffCore st.core l)
          (fullWatchSizeCore st.core l)))
  skip : skip_lit < 2 * st0.core.cur_vars →
    fullWatchSizeCore st.core skip_lit = fullWatchSizeCore st0.core skip_lit ∧
    ∀ j < fullWatchSizeCore st0.core skip_lit,
      st.core.wstk[fullWatchOffCore st.core skip_lit + j]? =
        st0.core.wstk[fullWatchOffCore st0.core skip_lit + j]?

theorem FlushWlpInv.refl {F_cur : List (List Nat)} {st0 : FullState}
    {idx0 dlen skip_lit : Nat} : FlushWlpInv F_cur st0 st0 idx0 idx0 dlen skip_lit :=
  ⟨fun hdp hws hwlp => ⟨hdp, hws, hwlp⟩, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩

theorem FlushWlpInv.skip_trans {st0 st st' : FullState} {skip_lit : Nat}
    (h1 : skip_lit < 2 * st0.core.cur_vars →
      fullWatchSizeCore st.core skip_lit = fullWatchSizeCore st0.core skip_lit ∧
      ∀ j < fullWatchSizeCore st0.core skip_lit,
        st.core.wstk[fullWatchOffCore st.core skip_lit + j]? =
          st0.core.wstk[fullWatchOffCore st0.core skip_lit + j]?)
    (h2 : skip_lit < 2 * st.core.cur_vars →
      fullWatchSizeCore st'.core skip_lit = fullWatchSizeCore st.core skip_lit ∧
      ∀ j < fullWatchSizeCore st.core skip_lit,
        st'.core.wstk[fullWatchOffCore st'.core skip_lit + j]? =
          st.core.wstk[fullWatchOffCore st.core skip_lit + j]?)
    (hcv : st.core.cur_vars = st0.core.cur_vars) :
    skip_lit < 2 * st0.core.cur_vars →
      fullWatchSizeCore st'.core skip_lit = fullWatchSizeCore st0.core skip_lit ∧
      ∀ j < fullWatchSizeCore st0.core skip_lit,
        st'.core.wstk[fullWatchOffCore st'.core skip_lit + j]? =
          st0.core.wstk[fullWatchOffCore st0.core skip_lit + j]? := fun hsk => by
  have a := h1 hsk
  have b := h2 (hcv ▸ hsk)
  exact ⟨b.1.trans a.1, fun j hj => (b.2 j (a.1 ▸ hj)).trans (a.2 j hj)⟩

theorem FlushWlpInv.step_true {F_cur : List (List Nat)} {st0 st st' : FullState}
    {idx0 idx dlen skip_lit : Nat} {lit w0 cref : BitVec 32}
    (hfl : FlushWlpInv F_cur st0 st idx0 idx dlen skip_lit)
    (hcv0 : st.core.cur_vars = st0.core.cur_vars)
    (hk' : st'.core.cur_vars = st.core.cur_vars)
    (har : st'.core.arena = st.core.arena) (hal : st'.core.arena_len = st.core.arena_len)
    (hdel_eq : st'.scratch.delayed = st.scratch.delayed)
    (hidx_lt : idx < dlen)
    (hlit_get : (st.scratch.delayed[3 * idx]?.getD 0#32) = lit)
    (hw0_get : (st.scratch.delayed[3 * idx + 1]?.getD 0#32) = w0)
    (hcr_get : (st.scratch.delayed[3 * idx + 2]?.getD 0#32) = cref)
    (hlit : lit.toNat < 2 * st.core.cur_vars) (hne : lit.toNat ≠ skip_lit)
    (hw0_f : (w0 &&& 0x80000000#32) = 0#32) (hcr_lt : cref.toNat < 0x80000000)
    (hcr_ref : cref.toNat ∈ fullArenaClauseRefsCore st'.core)
    (hpres_o : ∀ l < 2 * st.core.cur_vars, l ≠ lit.toNat →
      fullWatchSizeCore st'.core l = fullWatchSizeCore st.core l ∧
      ∀ j < fullWatchSizeCore st.core l,
        st'.core.wstk[fullWatchOffCore st'.core l + j]? =
          st.core.wstk[fullWatchOffCore st.core l + j]?)
    (hpush : fullWatchSizeCore st'.core lit.toNat = fullWatchSizeCore st.core lit.toNat + 2 ∧
      (∀ j < fullWatchSizeCore st.core lit.toNat,
        st'.core.wstk[fullWatchOffCore st'.core lit.toNat + j]? =
          st.core.wstk[fullWatchOffCore st.core lit.toNat + j]?) ∧
      st'.core.wstk[fullWatchOffCore st'.core lit.toNat + fullWatchSizeCore st.core lit.toNat]? =
        some w0 ∧
      st'.core.wstk[fullWatchOffCore st'.core lit.toNat + fullWatchSizeCore st.core lit.toNat + 1]?
        =
        some cref)
    (hdel_cur : DelayedWatchesOk st.core st.scratch.delayed dlen skip_lit) :
    FlushWlpInv F_cur st0 st' idx0 (idx + 1) dlen skip_lit := by
  have hrefs : ∀ r, r ∈ fullArenaClauseRefsCore st.core → r ∈ fullArenaClauseRefsCore st'.core := by
    unfold fullArenaClauseRefsCore; rw [har, hal]; exact fun _ h => h
  have hF : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ hx => hx
  refine ⟨fun hdp0 hws0 hwlp0 => ?_, FlushWlpInv.skip_trans hfl.skip
    (fun hsk => hpres_o skip_lit hsk hne.symm) hcv0⟩
  obtain ⟨hdp, hws, hwlp⟩ := hfl.wlp hdp0 hws0 hwlp0
  obtain ⟨hdp', hwlp', _⟩ := s15_flush_step_wlp_true hk' har hal hidx_lt hlit_get hw0_get hcr_get
    hlit hne hw0_f hcr_ref hpres_o hpush hws hdel_cur hdp hwlp
  refine ⟨hdel_eq ▸ hdp', fun l hl hne_sk => ?_, hwlp'⟩
  have hl0 : l < 2 * st.core.cur_vars := hk' ▸ hl
  by_cases hlr : l = lit.toNat
  · subst hlr; rw [hpush.1]
    exact watchSlice_append_large (by omega) hrefs hpush.2.1 (hws lit.toNat hl0 hne)
      hpush.2.2.1 hpush.2.2.2 hw0_f hcr_lt hcr_ref
  · obtain ⟨hsz, hpre⟩ := hpres_o l hl0 hlr
    rw [hsz]; exact watchSlice_relocate hF (by omega) hrefs hpre (hws l hl0 hne_sk)

theorem FlushWlpInv.finish_false {F_cur : List (List Nat)} {st0 st st' : FullState}
    {idx0 idx dlen skip_lit : Nat}
    (hfl : FlushWlpInv F_cur st0 st idx0 idx dlen skip_lit)
    (hcv0 : st.core.cur_vars = st0.core.cur_vars)
    (hk' : st'.core.cur_vars = st.core.cur_vars)
    (har : st'.core.arena = st.core.arena) (hal : st'.core.arena_len = st.core.arena_len)
    (hslice_eq : ∀ l < 2 * st.core.cur_vars,
      fullWatchSizeCore st'.core l = fullWatchSizeCore st.core l ∧
      ∀ j < fullWatchSizeCore st.core l,
        st'.core.wstk[fullWatchOffCore st'.core l + j]? =
          st.core.wstk[fullWatchOffCore st.core l + j]?) :
    (DelayedWatchesPairsOk st0.core st0.scratch.delayed idx0 dlen skip_lit →
      (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
        WatchSliceOk F_cur st0.core l (fullWatchOffCore st0.core l)
          (fullWatchSizeCore st0.core l)) →
      (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
        WatchLargePairsOk { st0.core with oom := 0#64 } l
          (watchLargePairs st0.core.wstk (fullWatchOffCore st0.core l)
            (fullWatchSizeCore st0.core l))) →
      ∀ l < 2 * st'.core.cur_vars, l ≠ skip_lit →
        WatchLargePairsOk { st'.core with oom := 0#64 } l
          (watchLargePairs st'.core.wstk (fullWatchOffCore st'.core l)
            (fullWatchSizeCore st'.core l))) ∧
    (skip_lit < 2 * st0.core.cur_vars →
      fullWatchSizeCore st'.core skip_lit = fullWatchSizeCore st0.core skip_lit ∧
      ∀ j < fullWatchSizeCore st0.core skip_lit,
        st'.core.wstk[fullWatchOffCore st'.core skip_lit + j]? =
          st0.core.wstk[fullWatchOffCore st0.core skip_lit + j]?) :=
  ⟨fun hdp0 hws0 hwlp0 =>
    (s15_flush_step_wlp_false hk' har hal hslice_eq (hfl.wlp hdp0 hws0 hwlp0).2.2).1,
   FlushWlpInv.skip_trans hfl.skip (fun hsk => hslice_eq skip_lit hsk) hcv0⟩

theorem FlushWlpInv.comp_slow {F_cur : List (List Nat)} {st0 st st' : FullState}
    {idx0 idx dlen skip_lit : Nat}
    (hfl : FlushWlpInv F_cur st0 st idx0 idx dlen skip_lit)
    (hcv0 : st.core.cur_vars = st0.core.cur_vars)
    (hwlp_p : DelayedWatchesPairsOk st.core st.scratch.delayed idx dlen skip_lit →
      (∀ l < 2 * st.core.cur_vars, l ≠ skip_lit →
        WatchSliceOk F_cur st.core l (fullWatchOffCore st.core l) (fullWatchSizeCore st.core l)) →
      (∀ l < 2 * st.core.cur_vars, l ≠ skip_lit →
        WatchLargePairsOk { st.core with oom := 0#64 } l
          (watchLargePairs st.core.wstk (fullWatchOffCore st.core l)
            (fullWatchSizeCore st.core l))) →
      ∀ l < 2 * st'.core.cur_vars, l ≠ skip_lit →
        WatchLargePairsOk { st'.core with oom := 0#64 } l
          (watchLargePairs st'.core.wstk (fullWatchOffCore st'.core l)
            (fullWatchSizeCore st'.core l)))
    (hskip_p : skip_lit < 2 * st.core.cur_vars →
      fullWatchSizeCore st'.core skip_lit = fullWatchSizeCore st.core skip_lit ∧
      ∀ j < fullWatchSizeCore st.core skip_lit,
        st'.core.wstk[fullWatchOffCore st'.core skip_lit + j]? =
          st.core.wstk[fullWatchOffCore st.core skip_lit + j]?) :
    (DelayedWatchesPairsOk st0.core st0.scratch.delayed idx0 dlen skip_lit →
      (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
        WatchSliceOk F_cur st0.core l (fullWatchOffCore st0.core l)
          (fullWatchSizeCore st0.core l)) →
      (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
        WatchLargePairsOk { st0.core with oom := 0#64 } l
          (watchLargePairs st0.core.wstk (fullWatchOffCore st0.core l)
            (fullWatchSizeCore st0.core l))) →
      ∀ l < 2 * st'.core.cur_vars, l ≠ skip_lit →
        WatchLargePairsOk { st'.core with oom := 0#64 } l
          (watchLargePairs st'.core.wstk (fullWatchOffCore st'.core l)
            (fullWatchSizeCore st'.core l))) ∧
    (skip_lit < 2 * st0.core.cur_vars →
      fullWatchSizeCore st'.core skip_lit = fullWatchSizeCore st0.core skip_lit ∧
      ∀ j < fullWatchSizeCore st0.core skip_lit,
        st'.core.wstk[fullWatchOffCore st'.core skip_lit + j]? =
          st0.core.wstk[fullWatchOffCore st0.core skip_lit + j]?) :=
  ⟨fun hdp0 hws0 hwlp0 =>
    let ⟨hdp, hws, hwlp⟩ := hfl.wlp hdp0 hws0 hwlp0
    hwlp_p hdp hws hwlp,
   FlushWlpInv.skip_trans hfl.skip hskip_p hcv0⟩

theorem FlushWlpInv.finish {F_cur : List (List Nat)} {st0 st : FullState}
    {idx0 idx dlen skip_lit : Nat}
    (hfl : FlushWlpInv F_cur st0 st idx0 idx dlen skip_lit) :
    (DelayedWatchesPairsOk st0.core st0.scratch.delayed idx0 dlen skip_lit →
      (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
        WatchSliceOk F_cur st0.core l (fullWatchOffCore st0.core l)
          (fullWatchSizeCore st0.core l)) →
      (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
        WatchLargePairsOk { st0.core with oom := 0#64 } l
          (watchLargePairs st0.core.wstk (fullWatchOffCore st0.core l)
            (fullWatchSizeCore st0.core l))) →
      ∀ l < 2 * st.core.cur_vars, l ≠ skip_lit →
        WatchLargePairsOk { st.core with oom := 0#64 } l
          (watchLargePairs st.core.wstk (fullWatchOffCore st.core l)
            (fullWatchSizeCore st.core l))) ∧
    (skip_lit < 2 * st0.core.cur_vars →
      fullWatchSizeCore st.core skip_lit = fullWatchSizeCore st0.core skip_lit ∧
      ∀ j < fullWatchSizeCore st0.core skip_lit,
        st.core.wstk[fullWatchOffCore st.core skip_lit + j]? =
          st0.core.wstk[fullWatchOffCore st0.core skip_lit + j]?) :=
  ⟨fun hdp0 hws0 hwlp0 => (hfl.wlp hdp0 hws0 hwlp0).2.2, hfl.skip⟩

theorem p0_bv64_ofNat {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem p0_getElem_idx {α : Type} {xs : List α} {i j : Nat}
    (hij : i = j) (hi : i < xs.length) (hj : j < xs.length) : xs[i]'hi = xs[j]'hj := by
  subst hij; rfl

@[expose] def p0FlushDisk (wl_d : Nat) (wu_d : BitVec 64) (st : FullState) : FullState :=
  { st with core := { st.core with wlen := wl_d, wusable := wu_d } }

theorem p0_flush_true_preserves {F_cur : List (List Nat)} {k k' : FullCoreState}
    {skip_lit : Nat} {lit w0 cref : BitVec 32}
    (hk' : k'.cur_vars = k.cur_vars)
    (hrefs : ∀ r, r ∈ fullArenaClauseRefsCore k → r ∈ fullArenaClauseRefsCore k')
    (hlay' : WatchStackLayout k') (hlit : lit.toNat < 2 * k.cur_vars) (hne : lit.toNat ≠ skip_lit)
    (hw0_f : (w0 &&& 0x80000000#32) = 0#32) (hcr_lt : cref.toNat < 0x80000000)
    (hcr_ref : cref.toNat ∈ fullArenaClauseRefsCore k')
    (hpres_o : ∀ l < 2 * k.cur_vars, l ≠ lit.toNat →
      fullWatchSizeCore k' l = fullWatchSizeCore k l ∧
      ∀ idx < fullWatchSizeCore k l,
        k'.wstk[fullWatchOffCore k' l + idx]? = k.wstk[fullWatchOffCore k l + idx]?)
    (hpush : fullWatchSizeCore k' lit.toNat = fullWatchSizeCore k lit.toNat + 2 ∧
      (∀ idx < fullWatchSizeCore k lit.toNat,
        k'.wstk[fullWatchOffCore k' lit.toNat + idx]? =
          k.wstk[fullWatchOffCore k lit.toNat + idx]?) ∧
      k'.wstk[fullWatchOffCore k' lit.toNat + fullWatchSizeCore k lit.toNat]? = some w0 ∧
      k'.wstk[fullWatchOffCore k' lit.toNat + fullWatchSizeCore k lit.toNat + 1]? = some cref) :
    (WatchesInv F_cur k → WatchesInv F_cur k') ∧
    (skip_lit < 2 * k.cur_vars →
      ∀ off q p end_v, SplitWatchesInv F_cur k skip_lit off q p end_v →
        let off' := fullWatchOffCore k' skip_lit
        SplitWatchesInv F_cur k' skip_lit off'
          (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) := by
  have hF : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ hx => hx
  refine ⟨fun hw => WatchesInv.mk hlay' fun l hl => ?_, fun hsk off q p end_v hsw => ?_⟩
  · have hl0 : l < 2 * k.cur_vars := hk' ▸ hl
    by_cases hlr : l = lit.toNat
    · subst hlr; rw [hpush.1]
      exact watchSlice_append_large (k := k) (k' := k') (by omega) hrefs hpush.2.1
        (hw.slices lit.toNat hl0) hpush.2.2.1 hpush.2.2.2 hw0_f hcr_lt hcr_ref
    · obtain ⟨hsz, hpre⟩ := hpres_o l hl0 hlr
      rw [hsz]
      exact watchSlice_relocate (k := k) (k' := k') hF (by omega) hrefs hpre (hw.slices l hl0)
  · have hpush' : fullWatchSizeCore k' lit.toNat = fullWatchSizeCore k lit.toNat + 2 ∧
        (∀ idx < fullWatchSizeCore k lit.toNat,
          k'.wstk[fullWatchOffCore k' lit.toNat + idx]? =
            k.wstk[fullWatchOffCore k lit.toNat + idx]?) ∧
        k'.wstk[fullWatchOffCore k' lit.toNat + fullWatchSizeCore k lit.toNat]? =
          some (BitVec.ofNat 32 w0.toNat) ∧
        k'.wstk[fullWatchOffCore k' lit.toNat + fullWatchSizeCore k lit.toNat + 1]? =
          some (BitVec.ofNat 32 cref.toNat) := by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hpush
    have hw0_f' : (BitVec.ofNat 32 w0.toNat &&& 0x80000000#32) = 0#32 := by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hw0_f
    exact SplitWatchesInv.push_nonskip (k := k) (k' := k') (lit := lit.toNat) (w0 := w0.toNat)
      (cref := cref.toNat) hk' hrefs hlit hne hsw hsk hlay' hpres_o hpush' hw0_f' hcr_lt hcr_ref

theorem p0_flush_false_preserves {F_cur : List (List Nat)} {k k' : FullCoreState}
    {skip_lit : Nat} {lit : BitVec 32}
    (hk' : k'.cur_vars = k.cur_vars)
    (hrefs : ∀ r, r ∈ fullArenaClauseRefsCore k → r ∈ fullArenaClauseRefsCore k')
    (hlay' : WatchStackLayout k')
    (hpres_o : ∀ l < 2 * k.cur_vars, l ≠ lit.toNat →
      fullWatchSizeCore k' l = fullWatchSizeCore k l ∧
      ∀ idx < fullWatchSizeCore k l,
        k'.wstk[fullWatchOffCore k' l + idx]? = k.wstk[fullWatchOffCore k l + idx]?)
    (hpres_r : lit.toNat < 2 * k.cur_vars →
      fullWatchSizeCore k' lit.toNat = fullWatchSizeCore k lit.toNat ∧
      ∀ idx < fullWatchSizeCore k lit.toNat,
        k'.wstk[fullWatchOffCore k' lit.toNat + idx]? =
          k.wstk[fullWatchOffCore k lit.toNat + idx]?) :
    (WatchesInv F_cur k → WatchesInv F_cur k') ∧
    (skip_lit < 2 * k.cur_vars →
      ∀ off q p end_v, SplitWatchesInv F_cur k skip_lit off q p end_v →
        let off' := fullWatchOffCore k' skip_lit
        SplitWatchesInv F_cur k' skip_lit off'
          (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) := by
  have hF : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ hx => hx
  have hslice_eq : ∀ l < 2 * k.cur_vars,
      fullWatchSizeCore k' l = fullWatchSizeCore k l ∧
      ∀ idx < fullWatchSizeCore k l,
        k'.wstk[fullWatchOffCore k' l + idx]? = k.wstk[fullWatchOffCore k l + idx]? := fun l hl =>
    if h : l = lit.toNat then h ▸ hpres_r (h ▸ hl) else hpres_o l hl h
  refine ⟨fun hw => WatchesInv.mk hlay' fun l hl => ?_, fun hsk off q p end_v hsw => ?_⟩
  · have hl0 : l < 2 * k.cur_vars := hk' ▸ hl
    obtain ⟨hsz, hpre⟩ := hslice_eq l hl0
    rw [hsz]
    exact watchSlice_relocate (k := k) (k' := k') hF (by omega) hrefs hpre (hw.slices l hl0)
  · intro off'
    obtain ⟨hsz_sk, hpre_sk⟩ := hslice_eq skip_lit hsk
    rw [hsw.off_eq, hsw.sz_eq] at hpre_sk
    have hq_ge := hsw.q_ge; have hq_le := hsw.q_le_p; have hp_le := hsw.p_le_end
    refine
      { layout := hlay', off_eq := rfl
        sz_eq := by rw [hsz_sk, hsw.sz_eq]; omega
        sz_pos := by have := hsw.sz_pos; omega
        q_ge := by omega, q_le_p := by omega, p_le_end := by omega
        other_slices := fun l hl hln => by
          have hl0 : l < 2 * k.cur_vars := hk' ▸ hl
          obtain ⟨hsz_l, hpre_l⟩ := hslice_eq l hl0; rw [hsz_l]
          exact watchSlice_relocate (k := k) (k' := k') hF (by omega) hrefs hpre_l
            (hsw.other_slices l hl0 hln)
        kept_slice := by
          rw [show off' + (q - off) - off' = q - off by omega]
          exact watchSlice_relocate (k := k) (k' := k') hF (by omega) hrefs
            (fun j hj => hpre_sk j (by omega)) hsw.kept_slice
        rem_slice := by
          rw [show off' + (end_v - off) - (off' + (p - off)) = end_v - p by omega]
          refine watchSlice_relocate (k := k) (k' := k') hF (by omega) hrefs (fun j hj => ?_)
            hsw.rem_slice
          have hj' := hpre_sk ((p - off) + j) (by omega)
          rwa [show off' + (p - off + j) = off' + (p - off) + j by omega,
            show off + (p - off + j) = p + j by omega] at hj' }

theorem p0_slow_del_get {c : FullCfg} {st0 st : FullState}
    {j_v : BitVec 64} {idx dlen skip_lit : Nat}
    (_hdel_len : st.scratch.delayed.length = 3 * c.delayed_cap)
    (hj_eq : j_v.toNat = 3 * idx) (h3i_lt : 3 * idx + 2 < st.scratch.delayed.length)
    (hj1 : (j_v + 1#64).toNat = 3 * idx + 1) (hj2 : (j_v + 2#64).toNat = 3 * idx + 2)
    (hcv_eq : st.core.cur_vars = st0.core.cur_vars)
    (hdel_eq : st.scratch.delayed = st0.scratch.delayed)
    (href_eq : fullArenaClauseRefsCore st.core = fullArenaClauseRefsCore st0.core)
    (hdel0 : DelayedWatchesOk st0.core st0.scratch.delayed dlen skip_lit) :
    (st.scratch.delayed[3 * idx]?.getD 0#32) = st.scratch.delayed[j_v.toNat]'(by omega) ∧
    (st.scratch.delayed[3 * idx + 1]?.getD 0#32) =
      st.scratch.delayed[(j_v + 1#64).toNat]'(by omega) ∧
    (st.scratch.delayed[3 * idx + 2]?.getD 0#32) =
      st.scratch.delayed[(j_v + 2#64).toNat]'(by omega) ∧
    DelayedWatchesOk st.core st.scratch.delayed dlen skip_lit := by
  refine ⟨?_, ?_, ?_, fun k hk => by simpa only [hcv_eq, hdel_eq, href_eq] using hdel0 k hk⟩
  · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1; exact hj_eq.symm
  · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1; exact hj1.symm
  · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1; exact hj2.symm

theorem p0_slow_case1_fin {c : FullCfg} {F_cur : List (List Nat)}
    {st0 st : FullState} {skip_lit : Nat}
    {rw_v ow_v cr_v : BitVec 32} {wu_n : BitVec 64}
    {sz0 wend0 : Nat}
    (hsz0 : sz0 = fullWatchSizeCore st.core rw_v.toNat)
    (hwend0 : wend0 = fullWatchOffCore st.core rw_v.toNat + sz0)
    (hlay : WatchStackLayout st.core) (hlen : st.LengthsOk c)
    (hrw_lt : rw_v.toNat < 2 * st.core.cur_vars)
    (hrsz_pos : 0 < fullWatchSizeCore st.core rw_v.toNat)
    (hend2_le : fullWatchOffCore st.core rw_v.toNat +
      fullWatchSizeCore st.core rw_v.toNat + 2 ≤ st.core.wlen)
    (hsent0 : st.core.wstk[fullWatchOffCore st.core rw_v.toNat +
      fullWatchSizeCore st.core rw_v.toNat]? = some 0xFFFFFFFF#32)
    (hsent1 : st.core.wstk[fullWatchOffCore st.core rw_v.toNat +
      fullWatchSizeCore st.core rw_v.toNat + 1]? = some 0xFFFFFFFF#32)
    (how_f : (ow_v &&& 0x80000000#32) = 0#32) (hcr_lt_st : cr_v.toNat < 0x80000000)
    (hcr_ref_st : cr_v.toNat ∈ fullArenaClauseRefsCore st.core)
    (hrw_ne : rw_v.toNat ≠ skip_lit) (hcv_eq : st.core.cur_vars = st0.core.cur_vars)
    (hcore_eq : st.core =
      { st0.core with
          wvec := st.core.wvec, wstk := st.core.wstk,
          wlen := st.core.wlen, wusable := st.core.wusable })
    (hsc_eq : st.scratch = { st0.scratch with wsort := st.scratch.wsort })
    (hwat_pres : WatchesInv F_cur st0.core → WatchesInv F_cur st.core)
    (hsw_pres : skip_lit < 2 * st0.core.cur_vars →
      ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
        let off' := fullWatchOffCore st.core skip_lit
        SplitWatchesInv F_cur st.core skip_lit off'
          (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) :
    let st_n : FullState :=
      { st with
          core :=
            { st.core with
                wstk := (st.core.wstk.set wend0 ow_v).set (wend0 + 1) cr_v
                wvec := st.core.wvec.set (2 * rw_v.toNat + 1) (BitVec.ofNat 32 (sz0 + 2))
                wusable := wu_n } }
    st_n.core =
      { st0.core with
          wvec := st_n.core.wvec, wstk := st_n.core.wstk,
          wlen := st_n.core.wlen, wusable := st_n.core.wusable } ∧
    st_n.scratch = { st0.scratch with wsort := st_n.scratch.wsort } ∧
    st_n.LengthsOk c ∧ WatchStackLayout st_n.core ∧
    (WatchesInv F_cur st0.core → WatchesInv F_cur st_n.core) ∧
    (skip_lit < 2 * st0.core.cur_vars →
      ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
        let off' := fullWatchOffCore st_n.core skip_lit
        SplitWatchesInv F_cur st_n.core skip_lit off'
          (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) ∧
    (∀ {idx0 idx dlen : Nat}, idx < dlen →
      (st.scratch.delayed[3 * idx]?.getD 0#32) = rw_v →
      (st.scratch.delayed[3 * idx + 1]?.getD 0#32) = ow_v →
      (st.scratch.delayed[3 * idx + 2]?.getD 0#32) = cr_v →
      DelayedWatchesOk st.core st.scratch.delayed dlen skip_lit →
      FlushWlpInv F_cur st0 st idx0 idx dlen skip_lit →
      FlushWlpInv F_cur st0 st_n idx0 (idx + 1) dlen skip_lit) := by
  subst hsz0 hwend0
  obtain ⟨hlen_k0, hlay_k0, h_off_ne, hpres_o, hsz_k, hpre_k, hw0_k, hw1_k⟩ :=
    s15_append_sentinel_layout hlay hlen.core_ok hrw_lt hrsz_pos
      hsent0 hsent1 (by omega) how_f hcr_lt_st
  let st_n : FullState :=
    { st with core := { st.core with
        wstk := (st.core.wstk.set (fullWatchOffCore st.core rw_v.toNat +
          fullWatchSizeCore st.core rw_v.toNat) ow_v).set
          (fullWatchOffCore st.core rw_v.toNat + fullWatchSizeCore st.core rw_v.toNat + 1) cr_v
        wvec := st.core.wvec.set (2 * rw_v.toNat + 1)
          (BitVec.ofNat 32 (fullWatchSizeCore st.core rw_v.toNat + 2))
        wusable := wu_n } }
  have hlen_k : st_n.core.LengthsOk c :=
    ⟨hlen_k0.vals_len, hlen_k0.lit_mark_len, hlen_k0.mrk_len, hlen_k0.flags_len,
     hlen_k0.lvl_len, hlen_k0.rsns_len, hlen_k0.trl_len, hlen_k0.trail_pos_len,
     hlen_k0.tmp_len_arr, hlen_k0.min_clr_len_arr, hlen_k0.frame_trail_len,
     hlen_k0.frame_dec_len, hlen_k0.wvec_len, hlen_k0.repr_len, hlen_k0.min_stk_len,
     hlen_k0.arena_len_arr, hlen_k0.wstk_len_arr, hlen_k0.cur_vars_ge, hlen_k0.cur_vars_le,
     hlen_k0.arena_len_le, hlen_k0.wlen_le, hlen_k0.trail_end_le, hlen_k0.propagated_le,
     hlen_k0.tmp_len_le, hlen_k0.min_clr_len_le⟩
  have hlay_k : WatchStackLayout st_n.core :=
    ⟨hlay_k0.bounds, hlay_k0.pos_off, hlay_k0.disjoint, hlay_k0.no_sentinel⟩
  have hstep := s15_flush_step_preserves (_c := c) (F_cur := F_cur) (k := st.core)
    (k' := st_n.core) (lit := rw_v.toNat) (w0 := ow_v) (cref := cr_v)
    (skip_lit := skip_lit) rfl (fun _ h => h) hrw_lt hrw_ne how_f hcr_lt_st hcr_ref_st
    h_off_ne hpres_o ⟨hsz_k, hpre_k, hw0_k, hw1_k⟩ hlay_k
  refine ⟨by dsimp [st_n]; rw [hcore_eq], hsc_eq,
    ⟨hlen_k, hlen.scratch_ok⟩, hlay_k, fun hw0 => hstep.1 (hwat_pres hw0), ?_, ?_⟩
  · intro hsk off q p end_v hsw0
    have hsw1 := hsw_pres hsk off q p end_v hsw0
    have hsw2 := hstep.2 (hcv_eq ▸ hsk)
      (fullWatchOffCore st.core skip_lit)
      (fullWatchOffCore st.core skip_lit + (q - off))
      (fullWatchOffCore st.core skip_lit + (p - off))
      (fullWatchOffCore st.core skip_lit + (end_v - off)) hsw1
    simpa only [Nat.add_sub_cancel_left] using hsw2
  · intro _ _ _ hix hg0 hg1 hg2 hdk hfl
    exact hfl.step_true hcv_eq rfl rfl rfl rfl hix hg0 hg1 hg2 hrw_lt hrw_ne how_f hcr_lt_st
      hcr_ref_st hpres_o ⟨hsz_k, hpre_k, hw0_k, hw1_k⟩ hdk

theorem p0_slow_case2a_fin {c : FullCfg} {F_cur : List (List Nat)}
    {st0 st : FullState} {skip_lit : Nat}
    {rw_v ow_v cr_v : BitVec 32}
    (hlay : WatchStackLayout st.core) (hlen : st.LengthsOk c)
    (hrw_lt : rw_v.toNat < 2 * st.core.cur_vars) (hw_pos : 1 ≤ st.core.wlen)
    (hrsz0 : fullWatchSizeCore st.core rw_v.toNat = 0)
    (hfit2 : st.core.wlen + 2 ≤ c.wcap) (how_f : (ow_v &&& 0x80000000#32) = 0#32)
    (hcr_lt_st : cr_v.toNat < 0x80000000)
    (hcr_ref_st : cr_v.toNat ∈ fullArenaClauseRefsCore st.core)
    (hrw_ne : rw_v.toNat ≠ skip_lit) (hcv_eq : st.core.cur_vars = st0.core.cur_vars)
    (hcore_eq : st.core =
      { st0.core with
          wvec := st.core.wvec, wstk := st.core.wstk,
          wlen := st.core.wlen, wusable := st.core.wusable })
    (hsc_eq : st.scratch = { st0.scratch with wsort := st.scratch.wsort })
    (hwat_pres : WatchesInv F_cur st0.core → WatchesInv F_cur st.core)
    (hsw_pres : skip_lit < 2 * st0.core.cur_vars →
      ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
        let off' := fullWatchOffCore st.core skip_lit
        SplitWatchesInv F_cur st.core skip_lit off'
          (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) :
    let st_n : FullState :=
      { st with
          core :=
            { st.core with
                wstk := (st.core.wstk.set st.core.wlen ow_v).set (st.core.wlen + 1) cr_v
                wvec := (st.core.wvec.set (2 * rw_v.toNat)
                  (BitVec.ofNat 32 st.core.wlen)).set (2 * rw_v.toNat + 1) 2#32
                wlen := st.core.wlen + 2 } }
    st_n.core =
      { st0.core with
          wvec := st_n.core.wvec, wstk := st_n.core.wstk,
          wlen := st_n.core.wlen, wusable := st_n.core.wusable } ∧
    st_n.scratch = { st0.scratch with wsort := st_n.scratch.wsort } ∧
    st_n.LengthsOk c ∧ WatchStackLayout st_n.core ∧
    (WatchesInv F_cur st0.core → WatchesInv F_cur st_n.core) ∧
    (skip_lit < 2 * st0.core.cur_vars →
      ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
        let off' := fullWatchOffCore st_n.core skip_lit
        SplitWatchesInv F_cur st_n.core skip_lit off'
          (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) ∧
    (∀ {idx0 idx dlen : Nat}, idx < dlen →
      (st.scratch.delayed[3 * idx]?.getD 0#32) = rw_v →
      (st.scratch.delayed[3 * idx + 1]?.getD 0#32) = ow_v →
      (st.scratch.delayed[3 * idx + 2]?.getD 0#32) = cr_v →
      DelayedWatchesOk st.core st.scratch.delayed dlen skip_lit →
      FlushWlpInv F_cur st0 st idx0 idx dlen skip_lit →
      FlushWlpInv F_cur st0 st_n idx0 (idx + 1) dlen skip_lit) := by
  obtain ⟨hlen_k, hlay_k, h_off_ne, hpres_o, hsz_k, hpre_k, hw0_k, hw1_k⟩ :=
    fid_repl_empty_layout hlay hlen.core_ok hrw_lt hw_pos hrsz0 hfit2 how_f hcr_lt_st
  let st_n : FullState :=
    { st with
        core :=
          { st.core with
              wstk := (st.core.wstk.set st.core.wlen ow_v).set (st.core.wlen + 1) cr_v
              wvec := (st.core.wvec.set (2 * rw_v.toNat)
                (BitVec.ofNat 32 st.core.wlen)).set (2 * rw_v.toNat + 1) 2#32
              wlen := st.core.wlen + 2 } }
  have hstep := s15_flush_step_preserves (_c := c) (F_cur := F_cur) (k := st.core)
    (k' := st_n.core) (lit := rw_v.toNat) (w0 := ow_v) (cref := cr_v) (skip_lit := skip_lit)
    rfl (fun _ h => h) hrw_lt hrw_ne how_f hcr_lt_st hcr_ref_st h_off_ne hpres_o
    ⟨hsz_k, hpre_k, hw0_k, hw1_k⟩ hlay_k
  refine ⟨by dsimp [st_n]; rw [hcore_eq], hsc_eq,
    ⟨hlen_k, hlen.scratch_ok⟩, hlay_k, fun hw0 => hstep.1 (hwat_pres hw0), ?_, ?_⟩
  · intro hsk off q p end_v hsw0
    have hsw1 := hsw_pres hsk off q p end_v hsw0
    have hsw2 := hstep.2 (hcv_eq ▸ hsk)
      (fullWatchOffCore st.core skip_lit)
      (fullWatchOffCore st.core skip_lit + (q - off))
      (fullWatchOffCore st.core skip_lit + (p - off))
      (fullWatchOffCore st.core skip_lit + (end_v - off)) hsw1
    simpa only [Nat.add_sub_cancel_left] using hsw2
  · intro _ _ _ hix hg0 hg1 hg2 hdk hfl
    exact hfl.step_true hcv_eq rfl rfl rfl rfl hix hg0 hg1 hg2 hrw_lt hrw_ne how_f hcr_lt_st
      hcr_ref_st hpres_o ⟨hsz_k, hpre_k, hw0_k, hw1_k⟩ hdk

theorem p0_slow_case2b_fin {c : FullCfg} {F_cur : List (List Nat)}
    {st0 st : FullState} {skip_lit : Nat}
    {rw_v ow_v cr_v : BitVec 32} {sz0 : Nat}
    (hsz0 : sz0 = fullWatchSizeCore st.core rw_v.toNat)
    (hlay : WatchStackLayout st.core) (hlen : st.LengthsOk c)
    (hrw_lt : rw_v.toNat < 2 * st.core.cur_vars)
    (hrsz_pos : 0 < fullWatchSizeCore st.core rw_v.toNat)
    (hend_wlen : fullWatchOffCore st.core rw_v.toNat + sz0 = st.core.wlen)
    (hfit2 : st.core.wlen + 2 ≤ c.wcap) (how_f : (ow_v &&& 0x80000000#32) = 0#32)
    (hcr_lt_st : cr_v.toNat < 0x80000000)
    (hcr_ref_st : cr_v.toNat ∈ fullArenaClauseRefsCore st.core)
    (hrw_ne : rw_v.toNat ≠ skip_lit) (hcv_eq : st.core.cur_vars = st0.core.cur_vars)
    (hcore_eq : st.core =
      { st0.core with
          wvec := st.core.wvec, wstk := st.core.wstk,
          wlen := st.core.wlen, wusable := st.core.wusable })
    (hsc_eq : st.scratch = { st0.scratch with wsort := st.scratch.wsort })
    (hwat_pres : WatchesInv F_cur st0.core → WatchesInv F_cur st.core)
    (hsw_pres : skip_lit < 2 * st0.core.cur_vars →
      ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
        let off' := fullWatchOffCore st.core skip_lit
        SplitWatchesInv F_cur st.core skip_lit off'
          (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) :
    let st_n : FullState :=
      { st with
          core :=
            { st.core with
                wstk := (st.core.wstk.set st.core.wlen ow_v).set (st.core.wlen + 1) cr_v
                wvec := st.core.wvec.set (2 * rw_v.toNat + 1) (BitVec.ofNat 32 (sz0 + 2))
                wlen := st.core.wlen + 2 } }
    st_n.core =
      { st0.core with
          wvec := st_n.core.wvec, wstk := st_n.core.wstk,
          wlen := st_n.core.wlen, wusable := st_n.core.wusable } ∧
    st_n.scratch = { st0.scratch with wsort := st_n.scratch.wsort } ∧
    st_n.LengthsOk c ∧ WatchStackLayout st_n.core ∧
    (WatchesInv F_cur st0.core → WatchesInv F_cur st_n.core) ∧
    (skip_lit < 2 * st0.core.cur_vars →
      ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
        let off' := fullWatchOffCore st_n.core skip_lit
        SplitWatchesInv F_cur st_n.core skip_lit off'
          (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) ∧
    (∀ {idx0 idx dlen : Nat}, idx < dlen →
      (st.scratch.delayed[3 * idx]?.getD 0#32) = rw_v →
      (st.scratch.delayed[3 * idx + 1]?.getD 0#32) = ow_v →
      (st.scratch.delayed[3 * idx + 2]?.getD 0#32) = cr_v →
      DelayedWatchesOk st.core st.scratch.delayed dlen skip_lit →
      FlushWlpInv F_cur st0 st idx0 idx dlen skip_lit →
      FlushWlpInv F_cur st0 st_n idx0 (idx + 1) dlen skip_lit) := by
  subst hsz0
  obtain ⟨hlen_k, hlay_k, h_off_ne, hpres_o, hsz_k, hpre_k, hw0_k, hw1_k⟩ :=
    s15_append_end_layout hlay hlen.core_ok hrw_lt hrsz_pos hend_wlen hfit2 how_f hcr_lt_st
  let st_n : FullState :=
    { st with
        core :=
          { st.core with
              wstk := (st.core.wstk.set st.core.wlen ow_v).set (st.core.wlen + 1) cr_v
              wvec := st.core.wvec.set (2 * rw_v.toNat + 1)
                (BitVec.ofNat 32 (fullWatchSizeCore st.core rw_v.toNat + 2))
              wlen := st.core.wlen + 2 } }
  have hstep := s15_flush_step_preserves (_c := c) (F_cur := F_cur) (k := st.core)
    (k' := st_n.core) (lit := rw_v.toNat) (w0 := ow_v) (cref := cr_v) (skip_lit := skip_lit)
    rfl (fun _ h => h) hrw_lt hrw_ne how_f hcr_lt_st hcr_ref_st
    (by simpa only [st_n, hend_wlen] using h_off_ne)
    (by simpa only [st_n, hend_wlen] using hpres_o)
    ⟨by simpa only [st_n, hend_wlen] using hsz_k,
     by simpa only [st_n, hend_wlen] using hpre_k,
     by simpa only [st_n, hend_wlen] using hw0_k,
     by simpa only [st_n, hend_wlen] using hw1_k⟩
    (by simpa only [st_n, hend_wlen] using hlay_k)
  refine ⟨by dsimp [st_n]; rw [hcore_eq], hsc_eq,
    ⟨by simpa only [st_n, hend_wlen] using hlen_k, hlen.scratch_ok⟩,
    by simpa only [st_n, hend_wlen] using hlay_k, fun hw0 => hstep.1 (hwat_pres hw0), ?_, ?_⟩
  · intro hsk off q p end_v hsw0
    have hsw1 := hsw_pres hsk off q p end_v hsw0
    have hsw2 := hstep.2 (hcv_eq ▸ hsk)
      (fullWatchOffCore st.core skip_lit)
      (fullWatchOffCore st.core skip_lit + (q - off))
      (fullWatchOffCore st.core skip_lit + (p - off))
      (fullWatchOffCore st.core skip_lit + (end_v - off)) hsw1
    simpa only [Nat.add_sub_cancel_left] using hsw2
  · intro _ _ _ hix hg0 hg1 hg2 hdk hfl
    exact hfl.step_true hcv_eq rfl rfl rfl rfl hix hg0 hg1 hg2 hrw_lt hrw_ne how_f hcr_lt_st
      hcr_ref_st (by simpa only [st_n, hend_wlen] using hpres_o)
      ⟨by simpa only [st_n, hend_wlen] using hsz_k,
       by simpa only [st_n, hend_wlen] using hpre_k,
       by simpa only [st_n, hend_wlen] using hw0_k,
       by simpa only [st_n, hend_wlen] using hw1_k⟩ hdk

theorem p0_slow_delayed_entry {c : FullCfg} {st0 st : FullState}
    {j_v : BitVec 64} {idx dlen skip_lit : Nat}
    (hdelc : c.delayed_cap < dimacsBound)
    (hdel_len : st.scratch.delayed.length = 3 * c.delayed_cap)
    (hj_eq : j_v.toNat = 3 * idx) (hidx_lt : idx < dlen) (hdlen_le : dlen ≤ c.delayed_cap)
    (hdel_eq : st.scratch.delayed = st0.scratch.delayed)
    (hcv_eq : st.core.cur_vars = st0.core.cur_vars)
    (href_eq : fullArenaClauseRefsCore st.core = fullArenaClauseRefsCore st0.core)
    (hdel0 : DelayedWatchesOk st0.core st0.scratch.delayed dlen skip_lit) :
    let rw_v := st.scratch.delayed[j_v.toNat]'(by omega)
    let ow_v := st.scratch.delayed[(j_v + 1#64).toNat]'(by
      have := hdelc; unfold dimacsBound at this
      rw [BitVec.toNat_add, hj_eq, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega)
    let cr_v := st.scratch.delayed[(j_v + 2#64).toNat]'(by
      have := hdelc; unfold dimacsBound at this
      rw [BitVec.toNat_add, hj_eq, show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega)
    3 * idx + 2 < st.scratch.delayed.length ∧
    (j_v + 1#64).toNat = 3 * idx + 1 ∧
    (j_v + 2#64).toNat = 3 * idx + 2 ∧
    (j_v + 3#64).toNat = 3 * (idx + 1) ∧
    rw_v.toNat < 2 * st.core.cur_vars ∧
    rw_v.toNat ≠ skip_lit ∧
    (ow_v &&& 0x80000000#32) = 0#32 ∧
    cr_v.toNat < 0x80000000 ∧
    cr_v.toNat ∈ fullArenaClauseRefsCore st.core ∧
    ow_v ≠ 0xFFFFFFFF#32 ∧
    cr_v ≠ 0xFFFFFFFF#32 ∧
    (rw_v.setWidth 64 <<< (1 : Nat)).toNat = 2 * rw_v.toNat ∧
    ((rw_v.setWidth 64 <<< (1 : Nat)) + 1#64).toNat = 2 * rw_v.toNat + 1 := by
  have hdelc' := hdelc; unfold dimacsBound at hdelc'
  have h3i_lt : 3 * idx + 2 < st.scratch.delayed.length := by omega
  have hj1_nat : (j_v + 1#64).toNat = 3 * idx + 1 := by
    rw [BitVec.toNat_add, hj_eq]; change (3 * idx + 1) % 2 ^ 64 = 3 * idx + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hj2_nat : (j_v + 2#64).toNat = 3 * idx + 2 := by
    rw [BitVec.toNat_add, hj_eq]; change (3 * idx + 2) % 2 ^ 64 = 3 * idx + 2
    exact Nat.mod_eq_of_lt (by omega)
  have hj3_nat : (j_v + 3#64).toNat = 3 * (idx + 1) := by
    rw [BitVec.toNat_add, hj_eq]; change (3 * idx + 3) % 2 ^ 64 = 3 * (idx + 1)
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨hrlit_lt, hrlit_ne, hrw0_f, hrcr_lt, hrcr_ref⟩ := hdel0 idx hidx_lt
  let rw_v := st.scratch.delayed[j_v.toNat]'(by omega)
  let ow_v := st.scratch.delayed[(j_v + 1#64).toNat]'(by rw [hj1_nat]; omega)
  let cr_v := st.scratch.delayed[(j_v + 2#64).toNat]'(by rw [hj2_nat]; omega)
  have hrlit_get : rw_v = st0.scratch.delayed[3 * idx]?.getD 0#32 := by
    dsimp only [rw_v]; rw [← hdel_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [hj_eq]
  have hrw0_get : ow_v = st0.scratch.delayed[3 * idx + 1]?.getD 0#32 := by
    dsimp only [ow_v]; rw [← hdel_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [hj1_nat]
  have hrcr_get : cr_v = st0.scratch.delayed[3 * idx + 2]?.getD 0#32 := by
    dsimp only [cr_v]; rw [← hdel_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [hj2_nat]
  have hrw_lt : rw_v.toNat < 2 * st.core.cur_vars := by
    rw [hrlit_get, hcv_eq]; exact hrlit_lt
  have hrw_ne : rw_v.toNat ≠ skip_lit := by rw [hrlit_get]; exact hrlit_ne
  have how_f : (ow_v &&& 0x80000000#32) = 0#32 := by rw [hrw0_get]; exact hrw0_f
  have hcr_lt_st : cr_v.toNat < 0x80000000 := by rw [hrcr_get]; exact hrcr_lt
  have hcr_ref_st : cr_v.toNat ∈ fullArenaClauseRefsCore st.core := by
    rw [hrcr_get, href_eq]; exact hrcr_ref
  have how_ne : ow_v ≠ 0xFFFFFFFF#32 := fun heq => by
    rw [heq] at how_f; exact absurd how_f (by decide)
  have hcr_ne : cr_v ≠ 0xFFFFFFFF#32 := fun heq => by
    rw [heq] at hcr_lt_st; revert hcr_lt_st; decide
  have hrw64_nat : (rw_v.setWidth 64 <<< (1 : Nat)).toNat = 2 * rw_v.toNat := by
    rw [BitVec.toNat_shiftLeft, zext_toNat _ (by decide)]; simp [Nat.shiftLeft_eq]; omega
  have hrw64p1_nat :
      ((rw_v.setWidth 64 <<< (1 : Nat)) + 1#64).toNat = 2 * rw_v.toNat + 1 := by
    rw [BitVec.toNat_add, hrw64_nat]; change (2 * rw_v.toNat + 1) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨h3i_lt, hj1_nat, hj2_nat, hj3_nat, hrw_lt, hrw_ne, how_f, hcr_lt_st, hcr_ref_st,
    how_ne, hcr_ne, hrw64_nat, hrw64p1_nat⟩

theorem p0_slow_push_fin {c : FullCfg} {F_cur : List (List Nat)}
    {st0 st : FullState} {R : Mem 64 → Prop} {skip_lit : Nat} {rw_v ow_v cr_v : BitVec 32}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : Nat} {wu' : BitVec 64} {mp : Mem 64}
    (hcore_eq : st.core =
      { st0.core with wvec := st.core.wvec, wstk := st.core.wstk,
                      wlen := st.core.wlen, wusable := st.core.wusable })
    (hsc_eq : st.scratch = { st0.scratch with wsort := st.scratch.wsort })
    (hwat_pres : WatchesInv F_cur st0.core → WatchesInv F_cur st.core)
    (hsw_pres : skip_lit < 2 * st0.core.cur_vars →
      ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
        let off' := fullWatchOffCore st.core skip_lit
        SplitWatchesInv F_cur st.core skip_lit off'
          (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off)))
    (hlen_p : ({ st with
        core := { st.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        scratch := { st.scratch with wsort := wsort' } } : FullState).LengthsOk c)
    (hlay_p : WatchStackLayout { st.core with
        wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' })
    (hmp : (FullMem c { st with
        core := { st.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        scratch := { st.scratch with wsort := wsort' } } ⋆ R) mp) :
    let st_p : FullState :=
      { st0 with
        core := { st0.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        scratch := { st0.scratch with wsort := wsort' } }
    st_p.core = { st0.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } ∧
    st_p.scratch = { st0.scratch with wsort := wsort' } ∧
    st_p.LengthsOk c ∧ WatchStackLayout st_p.core ∧
    (FullMem c st_p ⋆ R) mp ∧
    (∀ (_hrw_lt : rw_v.toNat < 2 * st.core.cur_vars) (_hrw_ne : rw_v.toNat ≠ skip_lit)
       (_how_f : (ow_v &&& 0x80000000#32) = 0#32) (_hcr_lt_st : cr_v.toNat < 0x80000000)
       (_hcr_ref_st : cr_v.toNat ∈ fullArenaClauseRefsCore st.core)
       (_hpres_o : ∀ l < 2 * st.core.cur_vars, l ≠ rw_v.toNat →
         fullWatchSize st_p l = fullWatchSize st l ∧
         ∀ idx < fullWatchSize st l,
           wstk'[fullWatchOff st_p l + idx]? = st.core.wstk[fullWatchOff st l + idx]?)
       (_hsz_p : fullWatchSize st_p rw_v.toNat = fullWatchSize st rw_v.toNat + 2)
       (_hpre_p : ∀ idx < fullWatchSize st rw_v.toNat,
         wstk'[fullWatchOff st_p rw_v.toNat + idx]? =
           st.core.wstk[fullWatchOff st rw_v.toNat + idx]?)
       (_hw0_p : wstk'[fullWatchOff st_p rw_v.toNat + fullWatchSize st rw_v.toNat]? = some ow_v)
       (_hw1_p : wstk'[fullWatchOff st_p rw_v.toNat + fullWatchSize st rw_v.toNat + 1]? =
         some cr_v),
       (WatchesInv F_cur st0.core → WatchesInv F_cur st_p.core) ∧
       (skip_lit < 2 * st0.core.cur_vars →
         ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
           let off' := fullWatchOffCore st_p.core skip_lit
           SplitWatchesInv F_cur st_p.core skip_lit off'
             (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) ∧
       (∀ {idx0 idx dlen : Nat}, idx < dlen →
         (st.scratch.delayed[3 * idx]?.getD 0#32) = rw_v →
         (st.scratch.delayed[3 * idx + 1]?.getD 0#32) = ow_v →
         (st.scratch.delayed[3 * idx + 2]?.getD 0#32) = cr_v →
         DelayedWatchesOk st.core st.scratch.delayed dlen skip_lit →
         FlushWlpInv F_cur st0 st idx0 idx dlen skip_lit →
         FlushWlpInv F_cur st0 st_p idx0 (idx + 1) dlen skip_lit)) := by
  have hst_eq : st = { st0 with core := st.core, scratch := st.scratch } := by
    cases st; rfl
  have hst_p_eq :
      ({ st with
          core := { st.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
          scratch := { st.scratch with wsort := wsort' } } : FullState) =
      { st0 with
        core := { st0.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        scratch := { st0.scratch with wsort := wsort' } } := by
    rw [hst_eq, hcore_eq, hsc_eq]
  have hcore_eq_p :
      ({ st.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } :
        FullCoreState) =
      { st0.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } := by
    rw [hcore_eq]
  rw [hst_p_eq] at hlen_p hmp
  rw [hcore_eq_p] at hlay_p
  refine ⟨rfl, rfl, hlen_p, hlay_p, hmp, ?_⟩
  intro hrw_lt hrw_ne how_f hcr_lt_st hcr_ref_st hpres_o hsz_p hpre_p hw0_p hw1_p
  have hcv_eq : st.core.cur_vars = st0.core.cur_vars := by rw [hcore_eq]
  have href_eq : fullArenaClauseRefsCore { st0.core with
      wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } =
      fullArenaClauseRefsCore st.core := by
    unfold fullArenaClauseRefsCore; rw [hcore_eq]
  have hstep := p0_flush_true_preserves (F_cur := F_cur) (k := st.core)
    (k' := { st0.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' })
    (skip_lit := skip_lit) (lit := rw_v) (w0 := ow_v) (cref := cr_v)
    (by rw [hcore_eq]) (fun r hr => by rw [href_eq]; exact hr)
    hlay_p hrw_lt hrw_ne how_f hcr_lt_st (by rw [href_eq]; exact hcr_ref_st)
    (by simpa [hcore_eq_p, fullWatchSize, fullWatchOff] using hpres_o)
    ⟨by simpa [hcore_eq_p, fullWatchSize] using hsz_p,
     by simpa [hcore_eq_p, fullWatchSize, fullWatchOff] using hpre_p,
     by simpa [hcore_eq_p, fullWatchSize, fullWatchOff] using hw0_p,
     by simpa [hcore_eq_p, fullWatchSize, fullWatchOff] using hw1_p⟩
  refine ⟨fun hw0 => hstep.1 (hwat_pres hw0), ?_, ?_⟩
  · intro hsk off q p end_v hsw0
    have hsw1 := hsw_pres hsk off q p end_v hsw0
    have hsw2 := hstep.2 (hcv_eq ▸ hsk)
      (fullWatchOffCore st.core skip_lit)
      (fullWatchOffCore st.core skip_lit + (q - off))
      (fullWatchOffCore st.core skip_lit + (p - off))
      (fullWatchOffCore st.core skip_lit + (end_v - off)) hsw1
    simpa only [Nat.add_sub_cancel_left] using hsw2
  · intro _ _ _ hix hg0 hg1 hg2 hdk hfl
    exact hfl.step_true hcv_eq (by rw [hcore_eq]) (by rw [hcore_eq]) (by rw [hcore_eq])
      (by rw [hsc_eq]) hix hg0 hg1 hg2 hrw_lt hrw_ne how_f hcr_lt_st
      (by rw [href_eq]; exact hcr_ref_st)
      (by simpa [hcore_eq_p, fullWatchSize, fullWatchOff] using hpres_o)
      ⟨by simpa [hcore_eq_p, fullWatchSize] using hsz_p,
       by simpa [hcore_eq_p, fullWatchSize, fullWatchOff] using hpre_p,
       by simpa [hcore_eq_p, fullWatchSize, fullWatchOff] using hw0_p,
       by simpa [hcore_eq_p, fullWatchSize, fullWatchOff] using hw1_p⟩ hdk

end LeanQbe.T.Examples.Kissat.Proof.PropSearch
