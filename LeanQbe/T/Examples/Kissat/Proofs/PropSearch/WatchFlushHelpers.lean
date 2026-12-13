/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc

/-!
# Shared Split-Watch & Delayed-Flush Invariant Helpers (`Proofs.PropSearch.WatchFlushHelpers`)

Pure mathematical lemmas for `SplitWatchesInv`, `DelayedWatchesOk`, `DelayedWatchesPairsOk`,
watch compaction/sentinel-fill, in-place watch append (sentinel reuse and stack-end append),
`pushWatchSpec` transitions, and `FlushWlpInv` / `FlushWatchesPost`.

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. `SplitWatchesInv` Compaction, Relocation, Shrink & Framing -/

public theorem SplitWatchesInv.of_init {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)} {not_lit : Nat}
    (hw : WatchesInv F_cur cv al wl ar wvec wstk) (hn : not_lit < 2 * cv)
    (hpos : 0 < watchSize wvec not_lit) :
    let off := watchOff wvec not_lit
    SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off off off
      (off + watchSize wvec not_lit) := by
  intro off
  refine ⟨hw.layout, rfl, (Nat.add_sub_cancel_left _ _).symm, ?_,
    Nat.le_refl _, Nat.le_refl _, Nat.le_add_right _ _, fun l hl _ => hw.slices l hl,
    by rw [Nat.sub_self]; exact .empty, by rw [Nat.add_sub_cancel_left]; exact hw.slices not_lit hn⟩
  rwa [Nat.add_sub_cancel_left]

public theorem SplitWatchesInv.end_le_wlen {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)} {not_lit off q p end_v : Nat}
    (h : SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off q p end_v)
    (hn : not_lit < 2 * cv) :
    end_v ≤ wl := by
  have hb := h.layout.bounds not_lit hn
  rw [h.off_eq, h.sz_eq] at hb
  omega

public theorem SplitWatchesInv.rem_ne_sentinel {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)} {not_lit off q p end_v : Nat}
    (h : SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off q p end_v) (hp : p < end_v) :
    wstk[p]? ≠ some 0xFFFFFFFF#32 := by
  simpa using watchSliceOk_ne_sentinel h.rem_slice 0 (by omega)

public theorem SplitWatchesInv.advance_rem {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)} {not_lit off q p p' end_v : Nat}
    (h : SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off q p end_v)
    (hp : p ≤ p') (hp' : p' ≤ end_v)
    (hrem : WatchSliceOk F_cur cv al ar wstk not_lit p' (end_v - p')) :
    SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off q p' end_v where
  layout := h.layout
  off_eq := h.off_eq
  sz_eq := h.sz_eq
  sz_pos := h.sz_pos
  q_ge := h.q_ge
  q_le_p := Nat.le_trans h.q_le_p hp
  p_le_end := hp'
  other_slices := h.other_slices
  kept_slice := h.kept_slice
  rem_slice := hrem

public theorem SplitWatchesInv.congr_ar {F_cur F_cur' : List (List Nat)} {cv al wl : Nat}
    {ar ar' wvec wstk : List (BitVec 32)} {not_lit off q p end_v : Nat}
    (hF : (cnfOfClauses F_cur').Entails (cnfOfClauses F_cur))
    (href : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al)
    (h : SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off q p end_v) :
    SplitWatchesInv F_cur' cv al wl ar' wvec wstk not_lit off q p end_v where
  layout := h.layout
  off_eq := h.off_eq
  sz_eq := h.sz_eq
  sz_pos := h.sz_pos
  q_ge := h.q_ge
  q_le_p := h.q_le_p
  p_le_end := h.p_le_end
  other_slices := fun l hl hne =>
    watchSliceOk_mono hF (Nat.le_refl _) href (fun _ _ => rfl) (h.other_slices l hl hne)
  kept_slice := watchSliceOk_mono hF (Nat.le_refl _) href (fun _ _ => rfl) h.kept_slice
  rem_slice := watchSliceOk_mono hF (Nat.le_refl _) href (fun _ _ => rfl) h.rem_slice

private theorem watchSliceOk_append_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 : BitVec 32}
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0) (hf : (w0 &&& pwBinFlag) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hlt : (w0 &&& pwLitMask).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& pwLitMask).toNat])) :
    WatchSliceOk F_cur cv al ar wstk' lit p' (rem + 1) := by
  induction h generalizing p' with
  | empty =>
    exact .bin (by simpa using hw0) hf hne hlt hent .empty
  | @bin p rem w hp hf2 hn hl he _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf2 hn hl he
      (ih (p' := p' + 1)
        (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0))
  | @large p rem w cr hp1 hp2 hf2 hlt2 hcr2 _ ih =>
    refine .large (by simpa using (hw 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp2) hf2 hlt2 hcr2
      (ih (p' := p' + 2)
        (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0))

public theorem SplitWatchesInv.write_bin {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)} {not_lit off q p end_v : Nat} {w0 : BitVec 32}
    (h : SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off q p end_v)
    (hnot : not_lit < 2 * cv) (hq_le : q + 1 ≤ p) (hq_lt : q < wstk.length)
    (hf : (w0 &&& pwBinFlag) ≠ 0#32) (hlt : (w0 &&& pwLitMask).toNat < 2 * cv)
    (hne : w0 ≠ 0xFFFFFFFF#32)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [not_lit, (w0 &&& pwLitMask).toNat])) :
    SplitWatchesInv F_cur cv al wl ar wvec (wstk.set q w0) not_lit off (q + 1) p end_v := by
  have hdisj : ∀ l < 2 * cv, l ≠ not_lit → ∀ idx < watchSize wvec l,
      watchOff wvec l + idx ≠ q := fun l hl hne_l idx hidx => by
    rcases h.layout.disjoint l not_lit hl hnot hne_l (by omega)
        (by rw [h.sz_eq]; exact h.sz_pos) with
      h1 | h2
    · rw [h.off_eq] at h1; have := h.q_ge; omega
    · rw [h.off_eq, h.sz_eq] at h2; have := h.p_le_end; omega
  have hkept : WatchSliceOk F_cur cv al ar (wstk.set q w0) not_lit off (q + 1 - off) := by
    have hq1 : q + 1 - off = (q - off) + 1 := by have := h.q_ge; omega
    rw [hq1]
    exact watchSliceOk_append_bin
      (fun j hj => List.getElem?_set_ne (by have := h.q_ge; omega))
      h.kept_slice
      (by have : off + (q - off) = q := by have := h.q_ge; omega
          rw [this, List.getElem?_set_self hq_lt])
      hf hne hlt hent
  have hrem : WatchSliceOk F_cur cv al ar (wstk.set q w0) not_lit p (end_v - p) :=
    Dense.watchSliceOk_relocate (fun j hj => List.getElem?_set_ne (by omega)) h.rem_slice
  refine ⟨⟨h.layout.bounds, h.layout.pos_off, h.layout.disjoint, fun l hl k hk => ?_⟩,
    h.off_eq, h.sz_eq, h.sz_pos, by have := h.q_ge; omega, hq_le, h.p_le_end, ?_, hkept, hrem⟩
  · by_cases hq_eq : watchOff wvec l + k = q
    · have hl_eq : l = not_lit := by
        by_cases hln : l = not_lit
        · exact hln
        · exact False.elim (hdisj l hl hln k hk hq_eq)
      subst l
      rw [hq_eq, List.getElem?_set_self hq_lt]
      simpa using hne
    · rw [List.getElem?_set_ne (Ne.symm hq_eq)]; exact h.layout.no_sentinel l hl k hk
  · intro l hl hne_l
    exact Dense.watchSliceOk_relocate
      (fun k hk => List.getElem?_set_ne (Ne.symm (hdisj l hl hne_l k hk)))
      (h.other_slices l hl hne_l)

public theorem SplitWatchesInv.write_large {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)} {not_lit off q p end_v : Nat} {w0 cref : BitVec 32}
    (h : SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off q p end_v)
    (hnot : not_lit < 2 * cv) (hq_le : q + 2 ≤ p) (hq_lt : q + 1 < wstk.length)
    (hf : (w0 &&& pwBinFlag) = 0#32) (hcr_lt : cref.toNat < 0x80000000)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs ar al) :
    SplitWatchesInv F_cur cv al wl ar wvec ((wstk.set q w0).set (q + 1) cref)
      not_lit off (q + 2) p end_v := by
  have hne_w0 : w0 ≠ 0xFFFFFFFF#32 := bv32_ne_sentinel_of_flag0 hf
  have hne_cr : cref ≠ 0xFFFFFFFF#32 := by
    intro hc; subst hc; revert hcr_lt; decide
  have hdisj : ∀ l < 2 * cv, l ≠ not_lit → ∀ idx < watchSize wvec l,
      watchOff wvec l + idx ≠ q ∧ watchOff wvec l + idx ≠ q + 1 := fun l hl hne_l idx hidx => by
    rcases h.layout.disjoint l not_lit hl hnot hne_l (by omega)
        (by rw [h.sz_eq]; exact h.sz_pos) with
      h1 | h2
    · rw [h.off_eq] at h1; have := h.q_ge; exact ⟨by omega, by omega⟩
    · rw [h.off_eq, h.sz_eq] at h2; have := h.p_le_end; exact ⟨by omega, by omega⟩
  let wstk' := (wstk.set q w0).set (q + 1) cref
  have hkept : WatchSliceOk F_cur cv al ar wstk' not_lit off (q + 2 - off) := by
    have hq2 : q + 2 - off = (q - off) + 2 := by have := h.q_ge; omega
    rw [hq2]
    exact watchSliceOk_append_large
      (fun j hj => by
        dsimp only [wstk']
        rw [List.getElem?_set_ne (by have := h.q_ge; omega),
          List.getElem?_set_ne (by have := h.q_ge; omega)])
      h.kept_slice
      (by have : off + (q - off) = q := by have := h.q_ge; omega
          rw [this]; dsimp only [wstk']
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)])
      (by have : off + (q - off) + 1 = q + 1 := by have := h.q_ge; omega
          rw [this]; dsimp only [wstk']
          rw [List.getElem?_set_self (by simp; omega)])
      hf hcr_lt hcr_ref
  have hrem : WatchSliceOk F_cur cv al ar wstk' not_lit p (end_v - p) :=
    Dense.watchSliceOk_relocate (fun j hj => by
      dsimp only [wstk']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]) h.rem_slice
  refine ⟨⟨h.layout.bounds, h.layout.pos_off, h.layout.disjoint, fun l hl k hk => ?_⟩,
    h.off_eq, h.sz_eq, h.sz_pos, by have := h.q_ge; omega, hq_le, h.p_le_end, ?_, hkept, hrem⟩
  · by_cases h1 : watchOff wvec l + k = q + 1
    · rw [h1, List.getElem?_set_self (by simp; omega)]; simpa using hne_cr
    · by_cases h0 : watchOff wvec l + k = q
      · rw [h0, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
        simpa using hne_w0
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact h.layout.no_sentinel l hl k hk
  · intro l hl hne_l
    exact Dense.watchSliceOk_relocate (fun k hk => by
      have hd := hdisj l hl hne_l k hk
      rw [List.getElem?_set_ne (Ne.symm hd.2), List.getElem?_set_ne (Ne.symm hd.1)])
        (h.other_slices l hl hne_l)

/-- Finishing compaction on `not_lit`'s watch slice `[off .. end_v)`:
preserves `WatchesInv` and shrinks `not_lit`'s slice to `[off .. q)`. -/
public theorem SplitWatchesInv.finish_compact {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk wstk' : List (BitVec 32)} {not_lit off q end_v : Nat}
    (h : SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off q end_v end_v)
    (hnot : not_lit < 2 * cv) (h2n1 : 2 * not_lit + 1 < wvec.length)
    (hsz32 : q - off < 2 ^ 32)
    (hout : ∀ idx, idx < q ∨ end_v ≤ idx → wstk'[idx]? = wstk[idx]?) :
    let wvec' := wvec.set (2 * not_lit + 1) (BitVec.ofNat 32 (q - off))
    WatchStackLayout cv wl wvec' wstk' ∧
    WatchesInv F_cur cv al wl ar wvec' wstk' := by
  intro wvec'
  have hns_q : ∀ idx < q - off, wstk'[watchOff wvec not_lit + idx]? ≠ some 0xFFFFFFFF#32 := by
    intro idx hidx
    rw [h.off_eq, hout (off + idx) (Or.inl (by omega))]
    have hlt_w : idx < watchSize wvec not_lit := by rw [h.sz_eq]; have := h.q_le_p; omega
    have := h.layout.no_sentinel not_lit hnot idx hlt_w
    simpa [h.off_eq] using this
  have hout_slice : ∀ idx, idx < watchOff wvec not_lit ∨
      watchOff wvec not_lit + watchSize wvec not_lit ≤ idx → wstk'[idx]? = wstk[idx]? := by
    intro idx hbd
    rw [h.off_eq, h.sz_eq] at hbd
    rcases hbd with h1 | h2
    · exact hout idx (Or.inl (by have := h.q_ge; omega))
    · exact hout idx (Or.inr (by have := h.p_le_end; omega))
  have hlay' : WatchStackLayout cv wl wvec' wstk' :=
    watchStackLayout_shrink_slice h.layout hnot h2n1 (by rw [h.sz_eq]; have := h.q_le_p; omega)
      hsz32 hout_slice hns_q
  refine ⟨hlay', ⟨hlay', fun l hl => ?_⟩⟩
  by_cases hln : l = not_lit
  · subst l
    rw [watchOff_set_size_self, watchSize_set_size_self h2n1, bv32_ofNat_toNat hsz32, h.off_eq]
    exact Dense.watchSliceOk_relocate
      (fun j hj => hout (off + j) (Or.inl (by omega))) h.kept_slice
  · rw [watchOff_set_size_other hln, watchSize_set_size_other hln]
    exact Dense.watchSliceOk_relocate (fun j hj => by
      have hdisj : watchOff wvec l + j < off ∨ end_v ≤ watchOff wvec l + j := by
        rcases h.layout.disjoint l not_lit hl hnot hln (by omega)
            (by rw [h.sz_eq]; exact h.sz_pos) with h1 | h2
        · left; rw [h.off_eq] at h1; omega
        · right; rw [h.off_eq, h.sz_eq] at h2; have := h.p_le_end; omega
      rcases hdisj with h1 | h2
      · exact hout _ (Or.inl (by have := h.q_ge; omega))
      · exact hout _ (Or.inr h2)) (h.other_slices l hl hln)

/-! ## 2. `arenaWatchLargePairsOk` & Push / Append / Flush Lemmas -/

public theorem arenaWatchLargePairsOk_congr_ar {refs1 refs2 : List Nat}
    {ar1 ar2 : List (BitVec 32)} {oom : BitVec 64} {cv l : Nat}
    {ps1 ps2 : List (BitVec 32 × BitVec 32)}
    (href : refs1 = refs2) (hps : ps1 = ps2)
    (hgarb : ∀ pr ∈ ps1,
      ((ar2[pr.2.toNat]?.getD 0#32 &&& phGarb) != 0#32) =
        ((ar1[pr.2.toNat]?.getD 0#32 &&& phGarb) != 0#32))
    (hlits : ∀ pr ∈ ps1,
      ((ar1[pr.2.toNat]?.getD 0#32 &&& phGarb) != 0#32) = false →
      (ar2[pr.2.toNat + 3]? = ar1[pr.2.toNat + 3]? ∧
       ar2[pr.2.toNat + 4]? = ar1[pr.2.toNat + 4]?) ∨
      ((ar2[pr.2.toNat + 3]?.getD 0#32).toNat = l ∨
       (ar2[pr.2.toNat + 4]?.getD 0#32).toNat = l))
    (h : arenaWatchLargePairsOk refs1 ar1 oom cv l ps1) :
    arenaWatchLargePairsOk refs2 ar2 oom cv l ps2 := by
  subst href hps
  refine ⟨h.1, fun pr hpr => ?_⟩
  have hpr0 := h.2 pr hpr
  refine ⟨hpr0.1, hpr0.2.1, fun hoom hng2 => ?_⟩
  have hng1 : ((ar1[pr.2.toNat]?.getD 0#32 &&& phGarb) != 0#32) = false := by
    rw [← hgarb pr hpr]; exact hng2
  rcases hlits pr hpr hng1 with ⟨h3, h4⟩ | hok
  · rw [h3, h4]; exact hpr0.2.2 hoom hng1
  · exact hok

/-- Appending `(w0, cref)` onto `rw`'s watch slice preserves `arenaWatchLargePairsOk`
provided `cref` is not already paired on `rw` and satisfies the slot invariants. -/
public theorem arenaWatchLargePairsOk_append_pair {refs : List Nat} {ar : List (BitVec 32)}
    {cv lit : Nat} {ps : List (BitVec 32 × BitVec 32)} {w0 cref : BitVec 32}
    (hok : arenaWatchLargePairsOk refs ar 0#64 cv lit ps)
    (hw0 : w0.toNat < 2 * cv) (hcr_ref : cref.toNat ∈ refs)
    (hnd : cref.toNat ∉ ps.map (·.2.toNat))
    (hslot : ((ar[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      (ar[cref.toNat + 3]?.getD 0#32).toNat = lit ∨
      (ar[cref.toNat + 4]?.getD 0#32).toNat = lit) :
    arenaWatchLargePairsOk refs ar 0#64 cv lit (ps ++ [(w0, cref)]) := by
  refine ⟨?_, fun pr hpr => ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append,
      List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
      true_and]
    exact ⟨hok.1, fun a ha b hb heq => by
      simp only [List.mem_singleton] at hb; subst heq hb; exact hnd ha⟩
  · rw [List.mem_append, List.mem_singleton] at hpr
    rcases hpr with hmem | rfl
    · exact hok.2 pr hmem
    · exact ⟨hw0, hcr_ref, fun _ hg => hslot hg⟩

/-- Transition helper from a `pushWatchSpec`-shaped postcondition (`hlay'`, `hother`, `hok_t`,
`hok_f`) to `WatchesInv` and `SplitWatchesInv` preservation. -/
public theorem pushWatch_preserves_watches {F_cur : List (List Nat)} {cv al wl wl' : Nat}
    {ar wvec wvec' wstk wstk' : List (BitVec 32)} {rw : Nat} {ow cr : BitVec 32} {ok : Bool}
    {skip_lit : Nat}
    (hlay' : WatchStackLayout cv wl' wvec' wstk')
    (hrw : rw < 2 * cv) (how_f : (ow &&& pwBinFlag) = 0#32)
    (hcr_lt : cr.toNat < 0x80000000) (hcr_ref : cr.toNat ∈ arenaClauseRefs ar al)
    (hother : ∀ l < 2 * cv, l ≠ rw →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hok_t : ok = true →
      watchSize wvec' rw = watchSize wvec rw + 2 ∧
      (∀ k < watchSize wvec rw, wstk'[watchOff wvec' rw + k]? = wstk[watchOff wvec rw + k]?) ∧
      wstk'[watchOff wvec' rw + watchSize wvec rw]? = some ow ∧
      wstk'[watchOff wvec' rw + watchSize wvec rw + 1]? = some cr)
    (hok_f : ok = false →
      watchSize wvec' rw = watchSize wvec rw ∧
      ∀ k < watchSize wvec rw, wstk'[watchOff wvec' rw + k]? = wstk[watchOff wvec rw + k]?) :
    (WatchesInv F_cur cv al wl ar wvec wstk →
      WatchesInv F_cur cv al wl' ar wvec' wstk') ∧
    (rw ≠ skip_lit → skip_lit < 2 * cv →
      ∀ off q p end_v,
        SplitWatchesInv F_cur cv al wl ar wvec wstk skip_lit off q p end_v →
        let off' := watchOff wvec' skip_lit
        SplitWatchesInv F_cur cv al wl' ar wvec' wstk' skip_lit off'
          (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) := by
  refine ⟨fun hw => ⟨hlay', fun l hl => ?_⟩, fun hrw_ne hsk off q p end_v hsw => ?_⟩
  · by_cases hlrw : l = rw
    · subst l
      cases hok : ok
      · obtain ⟨hsz, hpre⟩ := hok_f hok
        rw [hsz]; exact Dense.watchSliceOk_relocate hpre (hw.slices rw hrw)
      · obtain ⟨hsz, hpre, hw0, hw1⟩ := hok_t hok
        rw [hsz]; exact watchSliceOk_append_large hpre (hw.slices rw hrw) hw0 hw1 how_f hcr_lt
          hcr_ref
    · obtain ⟨hsz, hpre⟩ := hother l hl hlrw
      rw [hsz]; exact Dense.watchSliceOk_relocate hpre (hw.slices l hl)
  · intro off'
    have hother_sk := hother skip_lit hsk hrw_ne.symm
    have hq_ge := hsw.q_ge
    have hq_le := hsw.q_le_p
    have hp_le := hsw.p_le_end
    have hsz_sk := hsw.sz_eq
    have hsz_pos := hsw.sz_pos
    have hq_sub : q - off ≤ watchSize wvec skip_lit := by rw [hsz_sk]; omega
    have hp_sub : p - off ≤ watchSize wvec skip_lit := by rw [hsz_sk]; omega
    refine ⟨hlay', rfl, ?_, ?_, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [hother_sk.1, hsz_sk]; omega
    · rw [show off' + (end_v - off) - off' = end_v - off by omega]; exact hsz_pos
    · intro l hl hne_l
      by_cases hlrw : l = rw
      · subst l
        cases hok : ok
        · obtain ⟨hsz, hpre⟩ := hok_f hok
          rw [hsz]; exact Dense.watchSliceOk_relocate hpre (hsw.other_slices rw hrw hne_l)
        · obtain ⟨hsz, hpre, hw0, hw1⟩ := hok_t hok
          rw [hsz]; exact watchSliceOk_append_large hpre (hsw.other_slices rw hrw hne_l)
            hw0 hw1 how_f hcr_lt hcr_ref
      · obtain ⟨hsz, hpre⟩ := hother l hl hlrw
        rw [hsz]; exact Dense.watchSliceOk_relocate hpre (hsw.other_slices l hl hne_l)
    · rw [show off' + (q - off) - off' = q - off by omega]
      exact Dense.watchSliceOk_relocate (fun j hj => by
        rw [← hsw.off_eq]; exact hother_sk.2 j (by omega)) hsw.kept_slice
    · rw [show off' + (end_v - off) - (off' + (p - off)) = end_v - p by omega]
      exact Dense.watchSliceOk_relocate (fun j hj => by
        rw [show off' + (p - off) + j = off' + ((p - off) + j) by omega,
          show p + j = watchOff wvec skip_lit + ((p - off) + j) by rw [hsw.off_eq]; omega]
        exact hother_sk.2 ((p - off) + j) (by rw [hsz_sk]; omega)) hsw.rem_slice

/-- Transition helper for `arenaWatchLargePairs` & `arenaWatchLargePairsOk` under a watch-push
step (`DelayedWatchesPairsOk` maintained across `idx + 1 .. dlen`). -/
public theorem pushWatch_preserves_delayedPairs {F_cur : List (List Nat)} {cv al : Nat}
    {ar wvec wvec' wstk wstk' del : List (BitVec 32)}
    {rw : Nat} {ow cr : BitVec 32} {ok : Bool} {idx dlen skip_lit : Nat}
    (hdok : DelayedWatchesOk cv al ar del dlen skip_lit)
    (hrw : rw < 2 * cv) (how : ow.toNat < 2 * cv) (how_f : (ow &&& pwBinFlag) = 0#32)
    (hcr_lt : cr.toNat < 0x80000000) (hcr_ref : cr.toNat ∈ arenaClauseRefs ar al)
    (hidx_lt : idx < dlen)
    (hdel_rw : (del[3 * idx]?.getD 0#32).toNat = rw)
    (hdel_cr : (del[3 * idx + 2]?.getD 0#32).toNat = cr.toNat)
    (hother : ∀ l < 2 * cv, l ≠ rw →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hok_t : ok = true →
      watchSize wvec' rw = watchSize wvec rw + 2 ∧
      (∀ k < watchSize wvec rw, wstk'[watchOff wvec' rw + k]? = wstk[watchOff wvec rw + k]?) ∧
      wstk'[watchOff wvec' rw + watchSize wvec rw]? = some ow ∧
      wstk'[watchOff wvec' rw + watchSize wvec rw + 1]? = some cr)
    (hok_f : ok = false →
      watchSize wvec' rw = watchSize wvec rw ∧
      ∀ k < watchSize wvec rw, wstk'[watchOff wvec' rw + k]? = wstk[watchOff wvec rw + k]?)
    (hdp : DelayedWatchesPairsOk cv al ar wvec wstk del idx dlen skip_lit)
    (hsl : ∀ l < 2 * cv, l ≠ skip_lit →
      WatchSliceOk F_cur cv al ar wstk l (watchOff wvec l) (watchSize wvec l))
    (hwlp : ∀ l < 2 * cv, l ≠ skip_lit →
      arenaWatchLargePairsOk (arenaClauseRefs ar al) ar 0#64 cv l
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) :
    DelayedWatchesPairsOk cv al ar wvec' wstk' del (idx + 1) dlen skip_lit ∧
    (∀ l < 2 * cv, l ≠ skip_lit →
      arenaWatchLargePairsOk (arenaClauseRefs ar al) ar 0#64 cv l
        (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))) := by
  let _ := hcr_lt
  have hslot_idx := hdp.2 idx (Nat.le_refl _) hidx_lt
  rw [hdel_rw, hdel_cr] at hslot_idx
  obtain ⟨_, hrw_ne_sk, hcr_not_rw, hcr_slot⟩ := hslot_idx
  have hwlp' : ∀ l < 2 * cv, l ≠ skip_lit →
      arenaWatchLargePairsOk (arenaClauseRefs ar al) ar 0#64 cv l
        (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l)) := by
    intro l hl hne_sk
    by_cases hlrw : l = rw
    · subst l
      cases hok : ok
      · obtain ⟨hsz, hpre⟩ := hok_f hok
        rw [hsz, arenaWatchLargePairs_congr hpre]
        exact hwlp rw hrw hrw_ne_sk
      · obtain ⟨hsz, hpre, hw0, hw1⟩ := hok_t hok
        rw [hsz]
        have heq_pre : arenaWatchLargePairs wstk' (watchOff wvec' rw) (watchSize wvec rw) =
            arenaWatchLargePairs wstk (watchOff wvec rw) (watchSize wvec rw) :=
          arenaWatchLargePairs_congr hpre
        have hs_rw' : WatchSliceOk F_cur cv al ar wstk' rw
            (watchOff wvec' rw) (watchSize wvec rw) :=
          Dense.watchSliceOk_relocate hpre (hsl rw hrw hrw_ne_sk)
        rw [arenaWatchLargePairs_append_pair hs_rw' hw0 hw1 how_f, heq_pre]
        exact arenaWatchLargePairsOk_append_pair (hwlp rw hrw hrw_ne_sk) how hcr_ref hcr_not_rw
          hcr_slot
    · obtain ⟨hsz, hpre⟩ := hother l hl hlrw
      rw [hsz, arenaWatchLargePairs_congr hpre]
      exact hwlp l hl hne_sk
  refine ⟨⟨?_, ?_⟩, hwlp'⟩
  · have hrange : List.range (dlen - idx) = 0 :: (List.range (dlen - (idx + 1))).map (· + 1) := by
      have : dlen - idx = (dlen - (idx + 1)) + 1 := by omega
      rw [this, List.range_succ_eq_map]
    have hnd := hdp.1
    rw [hrange, List.map_cons, List.map_map, List.nodup_cons] at hnd
    have hmap_eq : ((List.range (dlen - (idx + 1))).map fun m =>
        (del[3 * (idx + 1 + m) + 2]?.getD 0#32).toNat) =
        ((List.range (dlen - (idx + 1))).map fun m =>
          ((fun x => (del[3 * (idx + x) + 2]?.getD 0#32).toNat) ∘ (· + 1)) m) := by
      apply List.map_congr_left
      intro m _
      simp only [Function.comp_apply]
      rw [show idx + 1 + m = idx + (m + 1) by omega]
    rw [hmap_eq]
    exact hnd.2
  · intro j hj hjd
    have hj_step := hdp.2 j (by omega) hjd
    refine ⟨hj_step.1, hj_step.2.1, ?_, hj_step.2.2.2⟩
    let replj := (del[3 * j]?.getD 0#32).toNat
    let crj := (del[3 * j + 2]?.getD 0#32).toNat
    have hcr_ne : crj ≠ cr.toNat := by
      have hnd := hdp.1
      have hm1 : cr.toNat = ((List.range (dlen - idx)).map fun m =>
          (del[3 * (idx + m) + 2]?.getD 0#32).toNat)[0]'(by simp; omega) := by
        simp [hdel_cr]
      have hm2 : crj = ((List.range (dlen - idx)).map fun m =>
          (del[3 * (idx + m) + 2]?.getD 0#32).toNat)[j - idx]'(by simp; omega) := by
        simp [crj, show idx + (j - idx) = j by omega]
      intro heq
      have hpw := List.pairwise_iff_getElem.mp hnd
      exact hpw 0 (j - idx) (by simp; omega) (by simp; omega) (by omega)
        (hm1.symm.trans (heq.symm.trans hm2))
    change crj ∉ (arenaWatchLargePairs wstk' (watchOff wvec' replj)
        (watchSize wvec' replj)).map (·.2.toNat)
    by_cases hjrw : replj = rw
    · cases hok : ok
      · obtain ⟨hsz, hpre⟩ := hok_f hok
        rw [hjrw, hsz, arenaWatchLargePairs_congr hpre]
        simpa [crj, ← hjrw] using hj_step.2.2.1
      · obtain ⟨hsz, hpre, hw0, hw1⟩ := hok_t hok
        have hs_rw' : WatchSliceOk F_cur cv al ar wstk' rw
            (watchOff wvec' rw) (watchSize wvec rw) :=
          Dense.watchSliceOk_relocate hpre (hsl rw hrw hrw_ne_sk)
        rw [hjrw, hsz, arenaWatchLargePairs_append_pair hs_rw' hw0 hw1 how_f,
          arenaWatchLargePairs_congr hpre]
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_singleton, not_or]
        exact ⟨by simpa [crj, ← hjrw] using hj_step.2.2.1, hcr_ne⟩
    · have hj_lt : replj < 2 * cv := (hdok j hjd).1
      obtain ⟨hsz, hpre⟩ := hother replj hj_lt hjrw
      rw [hsz, arenaWatchLargePairs_congr hpre]
      exact hj_step.2.2.1

/-- In-place watch append reusing two adjacent `0xFFFFFFFF` sentinel slots after `rw`'s slice. -/
public theorem watchAppend_sentinel_ok {cv wl rw : Nat} {wvec wstk : List (BitVec 32)}
    {ow cr : BitVec 32}
    (hlay : WatchStackLayout cv wl wvec wstk) (hrw : rw < 2 * cv)
    (h2rw1 : 2 * rw + 1 < wvec.length) (hsz_pos : 0 < watchSize wvec rw)
    (hsz2_lt : watchSize wvec rw + 2 < 2 ^ 32)
    (hend2_le : watchOff wvec rw + watchSize wvec rw + 2 ≤ wl)
    (hw_s0 : wstk[watchOff wvec rw + watchSize wvec rw]? = some 0xFFFFFFFF#32)
    (hw_s1 : wstk[watchOff wvec rw + watchSize wvec rw + 1]? = some 0xFFFFFFFF#32)
    (hw_lt : watchOff wvec rw + watchSize wvec rw + 1 < wstk.length)
    (how_ne : ow ≠ 0xFFFFFFFF#32) (hcr_ne : cr ≠ 0xFFFFFFFF#32) :
    let off := watchOff wvec rw
    let sz := watchSize wvec rw
    let wvec' := wvec.set (2 * rw + 1) (BitVec.ofNat 32 (sz + 2))
    let wstk' := (wstk.set (off + sz) ow).set (off + sz + 1) cr
    WatchStackLayout cv wl wvec' wstk' ∧
    (∀ l < 2 * cv, l ≠ rw →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?) ∧
    watchSize wvec' rw = sz + 2 ∧
    (∀ k < sz, wstk'[watchOff wvec' rw + k]? = wstk[off + k]?) ∧
    wstk'[watchOff wvec' rw + sz]? = some ow ∧
    wstk'[watchOff wvec' rw + sz + 1]? = some cr := by
  intro off sz wvec' wstk'
  have hoff_eq : ∀ j, watchOff wvec' j = watchOff wvec j := fun j => by
    by_cases hj : j = rw
    · subst hj; exact watchOff_set_size_self _
    · exact watchOff_set_size_other hj _
  have hsz_rw : watchSize wvec' rw = sz + 2 := by
    rw [watchSize_set_size_self h2rw1, bv32_ofNat_toNat hsz2_lt]
  have hdisj_slot : ∀ j < 2 * cv, ∀ k < watchSize wvec j,
      watchOff wvec j + k ≠ off + sz ∧ watchOff wvec j + k ≠ off + sz + 1 := by
    intro j hj k hk
    have hns := hlay.no_sentinel j hj k hk
    refine ⟨fun h => hns (by rw [h]; exact hw_s0), fun h => hns (by rw [h]; exact hw_s1)⟩
  have hlay' : WatchStackLayout cv wl wvec' wstk' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl; rw [hoff_eq l]
      by_cases hlrw : l = rw
      · subst l; rw [hsz_rw]; exact hend2_le
      · rw [watchSize_set_size_other hlrw]; exact hlay.bounds l hl
    · intro l hl hp; rw [hoff_eq l]
      by_cases hlrw : l = rw
      · subst l; exact hlay.pos_off rw hrw hsz_pos
      · rw [watchSize_set_size_other hlrw] at hp; exact hlay.pos_off l hl hp
    · intro l1 l2 hl1 hl2 hne hp1 hp2; rw [hoff_eq l1, hoff_eq l2]
      by_cases h1 : l1 = rw
      · subst l1
        have hsz2 : 0 < watchSize wvec l2 := by
          rwa [watchSize_set_size_other (Ne.symm hne)] at hp2
        rw [hsz_rw, watchSize_set_size_other (Ne.symm hne)]
        rcases hlay.disjoint rw l2 hl1 hl2 hne hsz_pos hsz2 with hd | hd
        · left
          have hne0 : watchOff wvec l2 ≠ off + sz := by
            have := (hdisj_slot l2 hl2 0 hsz2).1; simpa using this
          have hne1 : watchOff wvec l2 ≠ off + sz + 1 := by
            have := (hdisj_slot l2 hl2 0 hsz2).2; simpa using this
          change off + sz ≤ watchOff wvec l2 at hd
          omega
        · right; exact hd
      · by_cases h2 : l2 = rw
        · subst l2
          have hsz1 : 0 < watchSize wvec l1 := by rwa [watchSize_set_size_other h1] at hp1
          rw [watchSize_set_size_other h1, hsz_rw]
          rcases hlay.disjoint l1 rw hl1 hl2 hne hsz1 hsz_pos with hd | hd
          · left; exact hd
          · right
            have hne0 : watchOff wvec l1 ≠ off + sz := by
              have := (hdisj_slot l1 hl1 0 hsz1).1; simpa using this
            have hne1 : watchOff wvec l1 ≠ off + sz + 1 := by
              have := (hdisj_slot l1 hl1 0 hsz1).2; simpa using this
            change off + sz ≤ watchOff wvec l1 at hd
            omega
        · rw [watchSize_set_size_other h1, watchSize_set_size_other h2]
          rw [watchSize_set_size_other h1] at hp1
          rw [watchSize_set_size_other h2] at hp2
          exact hlay.disjoint l1 l2 hl1 hl2 hne hp1 hp2
    · intro l hl k hk; rw [hoff_eq l]
      by_cases hlrw : l = rw
      · subst l; rw [hsz_rw] at hk
        by_cases hk0 : k < sz
        · have hd := hdisj_slot rw hrw k hk0
          dsimp only [wstk']
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
          exact hlay.no_sentinel rw hrw k hk0
        · by_cases hkeq : k = sz
          · subst k; dsimp only [wstk']
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
            simpa using how_ne
          · have hk1 : k = sz + 1 := by omega
            subst k; dsimp only [wstk']
            rw [show off + (sz + 1) = off + sz + 1 by omega,
              List.getElem?_set_self (by simp; omega)]
            simpa using hcr_ne
      · rw [watchSize_set_size_other hlrw] at hk
        have hd := hdisj_slot l hl k hk
        dsimp only [wstk']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact hlay.no_sentinel l hl k hk
  refine ⟨hlay', fun l hl hne => ⟨watchSize_set_size_other hne _, fun k hk => ?_⟩,
    hsz_rw, fun k hk => ?_, ?_, ?_⟩
  · rw [hoff_eq l]
    have hd := hdisj_slot l hl k hk
    dsimp only [wstk']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  · rw [hoff_eq rw]
    have hd := hdisj_slot rw hrw k hk
    dsimp only [wstk']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  · rw [hoff_eq rw]; dsimp only [wstk']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  · rw [hoff_eq rw]; dsimp only [wstk']
    rw [List.getElem?_set_self (by simp; omega)]

/-- In-place watch append at the end of `watch_stk` (`off + sz = wlen` and `wlen + 2 ≤ wcap`). -/
public theorem watchAppend_end_ok {cv wl rw : Nat} {wvec wstk : List (BitVec 32)}
    {ow cr : BitVec 32}
    (hlay : WatchStackLayout cv wl wvec wstk) (hrw : rw < 2 * cv)
    (h2rw1 : 2 * rw + 1 < wvec.length) (hsz_pos : 0 < watchSize wvec rw)
    (hsz2_lt : watchSize wvec rw + 2 < 2 ^ 32)
    (hend_eq : watchOff wvec rw + watchSize wvec rw = wl)
    (hwl2_le : wl + 2 ≤ wstk.length)
    (how_ne : ow ≠ 0xFFFFFFFF#32) (hcr_ne : cr ≠ 0xFFFFFFFF#32) :
    let off := watchOff wvec rw
    let sz := watchSize wvec rw
    let wvec' := wvec.set (2 * rw + 1) (BitVec.ofNat 32 (sz + 2))
    let wstk' := (wstk.set wl ow).set (wl + 1) cr
    WatchStackLayout cv (wl + 2) wvec' wstk' ∧
    (∀ l < 2 * cv, l ≠ rw →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?) ∧
    watchSize wvec' rw = sz + 2 ∧
    (∀ k < sz, wstk'[watchOff wvec' rw + k]? = wstk[off + k]?) ∧
    wstk'[watchOff wvec' rw + sz]? = some ow ∧
    wstk'[watchOff wvec' rw + sz + 1]? = some cr := by
  intro off sz wvec' wstk'
  have hoff_eq : ∀ j, watchOff wvec' j = watchOff wvec j := fun j => by
    by_cases hj : j = rw
    · subst hj; exact watchOff_set_size_self _
    · exact watchOff_set_size_other hj _
  have hsz_rw : watchSize wvec' rw = sz + 2 := by
    rw [watchSize_set_size_self h2rw1, bv32_ofNat_toNat hsz2_lt]
  have hdisj_wl : ∀ j < 2 * cv, ∀ k < watchSize wvec j, watchOff wvec j + k < wl :=
      fun j hj k hk => by
    have hb := hlay.bounds j hj; omega
  have hlay' : WatchStackLayout cv (wl + 2) wvec' wstk' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl; rw [hoff_eq l]
      by_cases hlrw : l = rw
      · subst l; rw [hsz_rw]; omega
      · rw [watchSize_set_size_other hlrw]; exact Nat.le_trans (hlay.bounds l hl) (by omega)
    · intro l hl hp; rw [hoff_eq l]
      by_cases hlrw : l = rw
      · subst l; exact hlay.pos_off rw hrw hsz_pos
      · rw [watchSize_set_size_other hlrw] at hp; exact hlay.pos_off l hl hp
    · intro l1 l2 hl1 hl2 hne hp1 hp2; rw [hoff_eq l1, hoff_eq l2]
      by_cases h1 : l1 = rw
      · subst l1
        have hsz2 : 0 < watchSize wvec l2 := by
          rwa [watchSize_set_size_other (Ne.symm hne)] at hp2
        rw [hsz_rw, watchSize_set_size_other (Ne.symm hne)]
        rcases hlay.disjoint rw l2 hl1 hl2 hne hsz_pos hsz2 with hd | hd
        · have := hlay.bounds l2 hl2
          change watchOff wvec rw + sz ≤ watchOff wvec l2 at hd
          omega
        · right; exact hd
      · by_cases h2 : l2 = rw
        · subst l2
          have hsz1 : 0 < watchSize wvec l1 := by rwa [watchSize_set_size_other h1] at hp1
          rw [watchSize_set_size_other h1, hsz_rw]
          rcases hlay.disjoint l1 rw hl1 hl2 hne hsz1 hsz_pos with hd | hd
          · left; exact hd
          · have := hlay.bounds l1 hl1
            change watchOff wvec rw + sz ≤ watchOff wvec l1 at hd
            omega
        · rw [watchSize_set_size_other h1, watchSize_set_size_other h2]
          rw [watchSize_set_size_other h1] at hp1
          rw [watchSize_set_size_other h2] at hp2
          exact hlay.disjoint l1 l2 hl1 hl2 hne hp1 hp2
    · intro l hl k hk; rw [hoff_eq l]
      by_cases hlrw : l = rw
      · subst l; rw [hsz_rw] at hk
        by_cases hk0 : k < sz
        · have hb := hdisj_wl rw hrw k hk0
          dsimp only [wstk']
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
          exact hlay.no_sentinel rw hrw k hk0
        · by_cases hkeq : k = sz
          · subst k; dsimp only [wstk']; rw [hend_eq]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
            simpa using how_ne
          · have hk1 : k = sz + 1 := by omega
            subst k; dsimp only [wstk']
            rw [show off + (sz + 1) = wl + 1 by omega, List.getElem?_set_self (by simp; omega)]
            simpa using hcr_ne
      · rw [watchSize_set_size_other hlrw] at hk
        have hb := hdisj_wl l hl k hk
        dsimp only [wstk']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact hlay.no_sentinel l hl k hk
  refine ⟨hlay', fun l hl hne => ⟨watchSize_set_size_other hne _, fun k hk => ?_⟩,
    hsz_rw, fun k hk => ?_, ?_, ?_⟩
  · rw [hoff_eq l]
    have hb := hdisj_wl l hl k hk
    dsimp only [wstk']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  · rw [hoff_eq rw]
    have hb := hdisj_wl rw hrw k hk
    dsimp only [wstk']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  · rw [hoff_eq rw, hend_eq]; dsimp only [wstk']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  · rw [hoff_eq rw, show off + sz + 1 = wl + 1 by omega]; dsimp only [wstk']
    rw [List.getElem?_set_self (by simp; omega)]

/-- Loop invariant package for `kissat_flush_delayed_{slow,watches}`: relates current
`h`, `vs` (`watch_vec`, `watch_stk`, `wsort`, `wlen`, `wusable`) to initial `h0`, `vs0` across
delayed entries `idx0 .. idx .. dlen`. -/
public structure FlushLoopInv (F_cur : List (List Nat)) (h0 h : FullHdr)
    (vs0 vs : ArrVals) (idx0 idx dlen skip_lit : Nat) : Prop where
  cfg : h0.CfgEq h
  bounds : PropSearchHdrBounds h
  lens : ArrLensOk h delayedFlushArrs vs
  unowned : vs.arena = vs0.arena ∧ vs.delayed = vs0.delayed
  layout : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk
  watches_pres :
    WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk →
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk
  split_pres : skip_lit < 2 * h0.cur_vars.toNat →
    ∀ off q p end_v,
      SplitWatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
        vs0.arena vs0.watch_vec vs0.watch_stk skip_lit off q p end_v →
      let off' := watchOff vs.watch_vec skip_lit
      SplitWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk skip_lit off'
        (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))
  other_slices_pres :
    (∀ l < 2 * h0.cur_vars.toNat, l ≠ skip_lit →
      WatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.watch_stk
        l (watchOff vs0.watch_vec l) (watchSize vs0.watch_vec l)) →
    ∀ l < 2 * h.cur_vars.toNat, l ≠ skip_lit →
      WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        l (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)
  pairs_pres :
    DelayedWatchesPairsOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.watch_vec
      vs0.watch_stk vs0.delayed idx0 dlen skip_lit →
    (∀ l < 2 * h0.cur_vars.toNat, l ≠ skip_lit →
      WatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.watch_stk
        l (watchOff vs0.watch_vec l) (watchSize vs0.watch_vec l)) →
    (∀ l < 2 * h0.cur_vars.toNat, l ≠ skip_lit →
      arenaWatchLargePairsOk (arenaClauseRefs vs0.arena h0.arena_len.toNat) vs0.arena 0#64
        h0.cur_vars.toNat l
        (arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l)
          (watchSize vs0.watch_vec l))) →
    DelayedWatchesPairsOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_vec
      vs.watch_stk vs.delayed idx dlen skip_lit ∧
    ∀ l < 2 * h.cur_vars.toNat, l ≠ skip_lit →
      arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena 0#64
        h.cur_vars.toNat l
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
          (watchSize vs.watch_vec l))
  skip_pres : skip_lit < 2 * h0.cur_vars.toNat →
    watchSize vs.watch_vec skip_lit = watchSize vs0.watch_vec skip_lit ∧
    ∀ k < watchSize vs0.watch_vec skip_lit,
      vs.watch_stk[watchOff vs.watch_vec skip_lit + k]? =
        vs0.watch_stk[watchOff vs0.watch_vec skip_lit + k]?

public theorem FlushLoopInv.refl (F_cur : List (List Nat)) {h : FullHdr} {vs : ArrVals}
    (hb : PropSearchHdrBounds h) (hl : ArrLensOk h delayedFlushArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (idx0 dlen skip_lit : Nat) :
    FlushLoopInv F_cur h h vs vs idx0 idx0 dlen skip_lit where
  cfg := rfl
  bounds := hb
  lens := hl
  unowned := ⟨rfl, rfl⟩
  layout := hlay
  watches_pres := id
  split_pres := fun _ off q p end_v hsw => by
    dsimp only
    rw [hsw.off_eq, Nat.add_sub_of_le hsw.q_ge,
      Nat.add_sub_of_le (Nat.le_trans hsw.q_ge hsw.q_le_p),
      Nat.add_sub_of_le (Nat.le_trans (Nat.le_trans hsw.q_ge hsw.q_le_p) hsw.p_le_end)]
    exact hsw
  other_slices_pres := id
  pairs_pres := fun hdp _ hwlp => ⟨hdp, hwlp⟩
  skip_pres := fun _ => ⟨rfl, fun _ _ => rfl⟩

public theorem FlushLoopInv.step {F_cur : List (List Nat)} {h0 h h' : FullHdr}
    {vs0 vs vs' : ArrVals} {idx0 idx dlen skip_lit : Nat}
    {rw : Nat} {ow cr : BitVec 32} {ok : Bool}
    (hfl : FlushLoopInv F_cur h0 h vs0 vs idx0 idx dlen skip_lit)
    (hdok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
      skip_lit)
    (hcv_eq : h.cur_vars = h0.cur_vars) (hal_eq : h.arena_len = h0.arena_len)
    (hcv' : h'.cur_vars = h.cur_vars) (hal' : h'.arena_len = h.arena_len)
    (hcfg' : h.CfgEq h') (hb' : PropSearchHdrBounds h')
    (hl' : ArrLensOk h' delayedFlushArrs vs')
    (hun' : vs'.arena = vs.arena ∧ vs'.delayed = vs.delayed)
    (hlay' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk)
    (hidx_lt : idx < dlen)
    (hdel_rw : (vs.delayed[3 * idx]?.getD 0#32).toNat = rw)
    (hdel_ow : vs.delayed[3 * idx + 1]? = some ow)
    (hdel_cr : vs.delayed[3 * idx + 2]? = some cr)
    (how_lt : ow.toNat < 2 * h.cur_vars.toNat)
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ rw →
      watchSize vs'.watch_vec l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        vs'.watch_stk[watchOff vs'.watch_vec l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hok_t : ok = true →
      watchSize vs'.watch_vec rw = watchSize vs.watch_vec rw + 2 ∧
      (∀ k < watchSize vs.watch_vec rw,
        vs'.watch_stk[watchOff vs'.watch_vec rw + k]? =
          vs.watch_stk[watchOff vs.watch_vec rw + k]?) ∧
      vs'.watch_stk[watchOff vs'.watch_vec rw + watchSize vs.watch_vec rw]? = some ow ∧
      vs'.watch_stk[watchOff vs'.watch_vec rw + watchSize vs.watch_vec rw + 1]? = some cr)
    (hok_f : ok = false →
      watchSize vs'.watch_vec rw = watchSize vs.watch_vec rw ∧
      ∀ k < watchSize vs.watch_vec rw,
        vs'.watch_stk[watchOff vs'.watch_vec rw + k]? =
          vs.watch_stk[watchOff vs.watch_vec rw + k]?) :
    FlushLoopInv F_cur h0 h' vs0 vs' idx0 (idx + 1) dlen skip_lit := by
  have hdok_h : DelayedWatchesOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.delayed dlen
      skip_lit := by
    rwa [hcv_eq, hal_eq, hfl.unowned.1, hfl.unowned.2]
  have ⟨hrw_lt, hrw_ne, how_f, hcr_lt, hcr_ref⟩ := hdok_h idx hidx_lt
  rw [hdel_rw] at hrw_lt hrw_ne
  have how_f' : (ow &&& pwBinFlag) = 0#32 := by
    have : vs.delayed[3 * idx + 1]?.getD 0#32 = ow := by rw [hdel_ow]; rfl
    rwa [this] at how_f
  have hcr_lt' : cr.toNat < 0x80000000 := by
    have : vs.delayed[3 * idx + 2]?.getD 0#32 = cr := by rw [hdel_cr]; rfl
    rwa [this] at hcr_lt
  have hcr_ref' : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
    have : vs.delayed[3 * idx + 2]?.getD 0#32 = cr := by rw [hdel_cr]; rfl
    rwa [this] at hcr_ref
  have hdel_cr' : (vs.delayed[3 * idx + 2]?.getD 0#32).toNat = cr.toNat := by
    rw [hdel_cr]; rfl
  have hpw := pushWatch_preserves_watches (F_cur := F_cur) (wl := h.wlen.toNat)
    (wl' := h'.wlen.toNat) (skip_lit := skip_lit) (hcv'.symm ▸ hlay') hrw_lt how_f' hcr_lt'
    hcr_ref' hother hok_t hok_f
  refine ⟨hfl.cfg.trans hcfg', hb', hl', ⟨hun'.1.trans hfl.unowned.1, hun'.2.trans hfl.unowned.2⟩,
    hlay', fun hw0 => ?_, fun hsk off q p end_v hsw0 => ?_, fun hsl0 l hl hne => ?_,
    fun hdp hsl0 hwlp0 => ?_, fun hsk => ?_⟩
  · have hw1 := hfl.watches_pres hw0
    have hw2 := hpw.1 hw1
    rwa [hcv', hal', hun'.1]
  · have hsk_h : skip_lit < 2 * h.cur_vars.toNat := by rwa [hcv_eq]
    have hsw1 := hfl.split_pres hsk off q p end_v hsw0
    have hsw2 := hpw.2 hrw_ne hsk_h (watchOff vs.watch_vec skip_lit)
      (watchOff vs.watch_vec skip_lit + (q - off))
      (watchOff vs.watch_vec skip_lit + (p - off))
      (watchOff vs.watch_vec skip_lit + (end_v - off)) hsw1
    simp only [Nat.add_sub_cancel_left] at hsw2
    rwa [hcv', hal', hun'.1]
  · rw [hcv', hal', hun'.1]
    have hl_h : l < 2 * h.cur_vars.toNat := by rwa [← hcv']
    have hsl1 := hfl.other_slices_pres hsl0
    by_cases hlrw : l = rw
    · subst l
      cases hok : ok
      · obtain ⟨hsz, hpre⟩ := hok_f hok
        rw [hsz]; exact Dense.watchSliceOk_relocate hpre (hsl1 rw hrw_lt hrw_ne)
      · obtain ⟨hsz, hpre, hw0, hw1⟩ := hok_t hok
        rw [hsz]; exact watchSliceOk_append_large hpre (hsl1 rw hrw_lt hrw_ne)
          hw0 hw1 how_f' hcr_lt' hcr_ref'
    · obtain ⟨hsz, hpre⟩ := hother l hl_h hlrw
      rw [hsz]; exact Dense.watchSliceOk_relocate hpre (hsl1 l hl_h hne)
  · obtain ⟨hdp1, hwlp1⟩ := hfl.pairs_pres hdp hsl0 hwlp0
    have hsl1 := hfl.other_slices_pres hsl0
    have hp := pushWatch_preserves_delayedPairs hdok_h hrw_lt how_lt how_f' hcr_lt' hcr_ref'
      hidx_lt hdel_rw hdel_cr' hother hok_t hok_f hdp1 hsl1 hwlp1
    rw [hcv', hal', hun'.1, hun'.2]
    exact hp
  · have hsk_h : skip_lit < 2 * h.cur_vars.toNat := by rwa [hcv_eq]
    have ⟨hs1, hk1⟩ := hfl.skip_pres hsk
    have ⟨hs2, hk2⟩ := hother skip_lit hsk_h hrw_ne.symm
    exact ⟨hs2.trans hs1, fun k hk => (hk2 k (by rwa [hs1])).trans (hk1 k hk)⟩

public theorem FlushLoopInv.toPost {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {idx0 idx dlen skip_lit : Nat}
    (hfl : FlushLoopInv F_cur h0 h vs0 vs idx0 idx dlen skip_lit) :
    FlushWatchesPost F_cur h0 h vs0 vs idx0 dlen skip_lit where
  bounds := hfl.bounds
  lens := hfl.lens
  layout := hfl.layout
  watches_pres := hfl.watches_pres
  split_pres := hfl.split_pres
  pairs_pres := fun hdp hsl hwlp => (hfl.pairs_pres hdp hsl hwlp).2
  skip_pres := hfl.skip_pres

/-- Pushing a valid delayed watch triple `(rw, ow, cr)` at slot `3 * dlen` preserves
`DelayedWatchesOk` for `dlen + 1`. -/
public theorem delayedWatchesOk_push {cv al dlen skip_lit : Nat}
    {ar del : List (BitVec 32)} {rw ow cr : BitVec 32}
    (hdel : DelayedWatchesOk cv al ar del dlen skip_lit)
    (hlen : 3 * dlen + 2 < del.length)
    (hrw_lt : rw.toNat < 2 * cv) (hrw_ne : rw.toNat ≠ skip_lit)
    (how_f : (ow &&& pwBinFlag) = 0#32)
    (hcr_lt : cr.toNat < 0x80000000) (hcr_ref : cr.toNat ∈ arenaClauseRefs ar al) :
    let del' := ((del.set (3 * dlen) rw).set (3 * dlen + 1) ow).set (3 * dlen + 2) cr
    DelayedWatchesOk cv al ar del' (dlen + 1) skip_lit := by
  intro del' _j hj
  by_cases hjd : _j = dlen
  · subst hjd
    have h0 : del'[3 * _j]?.getD 0#32 = rw := by
      dsimp only [del']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by omega), Option.getD_some]
    have h1 : del'[3 * _j + 1]?.getD 0#32 = ow := by
      dsimp only [del']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega),
        Option.getD_some]
    have h2 : del'[3 * _j + 2]?.getD 0#32 = cr := by
      dsimp only [del']
      rw [List.getElem?_set_self (by simp; omega), Option.getD_some]
    rw [h0, h1, h2]
    exact ⟨hrw_lt, hrw_ne, how_f, hcr_lt, hcr_ref⟩
  · have hj_lt : _j < dlen := by omega
    have h0 : del'[3 * _j]? = del[3 * _j]? := by
      dsimp only [del']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
    have h1 : del'[3 * _j + 1]? = del[3 * _j + 1]? := by
      dsimp only [del']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
    have h2 : del'[3 * _j + 2]? = del[3 * _j + 2]? := by
      dsimp only [del']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
    have hprev := hdel _j hj_lt
    simpa only [h0, h1, h2] using hprev

/-- Empty delayed list trivially satisfies `DelayedWatchesOk` and `DelayedWatchesPairsOk`. -/
public theorem delayedWatchesOk_zero (cv al skip_lit : Nat) (ar del : List (BitVec 32)) :
    DelayedWatchesOk cv al ar del 0 skip_lit := fun _j hj => absurd hj (Nat.not_lt_zero _)

public theorem delayedWatchesPairsOk_zero (cv al skip_lit : Nat)
    (ar wvec wstk del : List (BitVec 32)) :
    DelayedWatchesPairsOk cv al ar wvec wstk del 0 0 skip_lit :=
  ⟨by simp, fun j hj h0 => absurd (Nat.lt_of_le_of_lt hj h0) (Nat.lt_irrefl _)⟩

/-- Pushing a fresh delayed triple `(rw, ow, cr)` at `3 * dlen` preserves `DelayedWatchesPairsOk 0
(dlen + 1)`. -/
public theorem delayedWatchesPairsOk_push {cv al dlen skip_lit : Nat}
    {ar wvec wstk del : List (BitVec 32)} {rw ow cr : BitVec 32}
    (hdp : DelayedWatchesPairsOk cv al ar wvec wstk del 0 dlen skip_lit)
    (hlen : 3 * dlen + 2 < del.length)
    (how_lt : ow.toNat < 2 * cv) (hrw_ne : rw.toNat ≠ skip_lit)
    (hcr_not_del : ∀ j < dlen, (del[3 * j + 2]?.getD 0#32).toNat ≠ cr.toNat)
    (hcr_not_rw :
      cr.toNat ∉ (arenaWatchLargePairs wstk (watchOff wvec rw.toNat)
        (watchSize wvec rw.toNat)).map (·.2.toNat))
    (hslot : arenaClauseGarb ar cr.toNat = false →
      (ar[cr.toNat + 3]?.getD 0#32).toNat = rw.toNat ∨
      (ar[cr.toNat + 4]?.getD 0#32).toNat = rw.toNat) :
    let del' := ((del.set (3 * dlen) rw).set (3 * dlen + 1) ow).set (3 * dlen + 2) cr
    DelayedWatchesPairsOk cv al ar wvec wstk del' 0 (dlen + 1) skip_lit := by
  intro del'
  have hget2_lt : ∀ j < dlen, del'[3 * j + 2]? = del[3 * j + 2]? := fun j hj => by
    dsimp only [del']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  have hget2_eq : del'[3 * dlen + 2]?.getD 0#32 = cr := by
    dsimp only [del']
    rw [List.getElem?_set_self (by simp; omega), Option.getD_some]
  refine ⟨?_, ?_⟩
  · simp only [Nat.sub_zero, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
      and_self, true_and]
    have hmap_eq : ((List.range dlen).map fun m => (del'[3 * (0 + m) + 2]?.getD 0#32).toNat) =
        ((List.range dlen).map fun m => (del[3 * (0 + m) + 2]?.getD 0#32).toNat) := by
      apply List.map_congr_left
      intro m hm
      rw [List.mem_range] at hm
      simp only [Nat.zero_add, hget2_lt m hm]
    have hnd0 := hdp.1
    simp only [Nat.sub_zero] at hnd0
    refine ⟨by rw [hmap_eq]; exact hnd0, fun a ha b hb heq => ?_⟩
    simp only [List.mem_map, List.mem_range, List.mem_singleton] at ha hb
    rcases ha with ⟨m, hm, rfl⟩
    simp only [Nat.zero_add, hget2_eq] at hb
    rw [Nat.zero_add, hget2_lt m hm, hb] at heq
    exact hcr_not_del m hm heq
  · intro j _ hj
    by_cases hjd : j = dlen
    · subst hjd
      have h0 : (del'[3 * j]?.getD 0#32).toNat = rw.toNat := by
        dsimp only [del']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by omega), Option.getD_some]
      have h1 : (del'[3 * j + 1]?.getD 0#32).toNat = ow.toNat := by
        dsimp only [del']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega),
          Option.getD_some]
      have h2 : (del'[3 * j + 2]?.getD 0#32).toNat = cr.toNat := by rw [hget2_eq]
      rw [h0, h1, h2]
      exact ⟨how_lt, hrw_ne, hcr_not_rw, hslot⟩
    · have hj_lt : j < dlen := by omega
      have h0 : del'[3 * j]? = del[3 * j]? := by
        dsimp only [del']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]
      have h1 : del'[3 * j + 1]? = del[3 * j + 1]? := by
        dsimp only [del']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]
      have h2 := hget2_lt j hj_lt
      have hp := hdp.2 j (Nat.zero_le _) hj_lt
      simpa only [h0, h1, h2] using hp

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
