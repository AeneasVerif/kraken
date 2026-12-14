/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Helper Lemmas & Sub-Loop Proofs for `kissat_dense_flush_units`
(`Proofs.Dense.DenseUnitsHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Proofs.Common

public abbrev DfuRest : List ArrayFieldTag :=
  [.level, .reason, .trail_pos, .phases, .q_prev, .q_next, .q_stamp, .heap, .pos,
   .score, .frame_trail, .phases_target, .phases_best]

public theorem arrSet_carve_denseUnit_dfu (h : FullHdr) (vs : ArrVals) :
    ArrSet h denseUnitArrs vs =
      (array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.values vs.values ⋆
        ArrSet h DfuRest vs) := by
  have h1 := ArrSet.carve (h := h) (as := denseUnitArrs) (vs := vs)
    [.trail, .watch_vec, .watch_stk, .arena, .flags, .values] (by decide)
    denseUnitArrs_nodup (by decide)
  have hfilt : denseUnitArrs.filter
      (· ∉ [.trail, .watch_vec, .watch_stk, .arena, .flags, .values]) = DfuRest := by
    decide
  rw [hfilt] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem dfu_idx_mul4 (p : BitVec 64) (hp : p.toNat < 2 ^ 61) :
    (p * 4#64).toNat / 4 = p.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

public theorem dfu_idx_add_mul4 (p : BitVec 64) (k : Nat) (hp : p.toNat + k < 2 ^ 61) :
    ((p + BitVec.ofNat 64 k) * 4#64).toNat / 4 = p.toNat + k := by
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

public theorem dfu_idx_add3_zext_mul4 (p : BitVec 64) (i : BitVec 32)
    (hp : p.toNat + 3 + i.toNat < 2 ^ 61) :
    ((p + 3#64 + i.setWidth 64) * 4#64).toNat / 4 = p.toNat + 3 + i.toNat := by
  have hi := bv32_setWidth64_toNat i
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, hi,
    show (3#64 : BitVec 64).toNat = 3 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

public theorem dfu_binOnly_to_dense {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {p n : Nat}, BinOnlyWatchSliceOk F_cur cv wstk lit p n →
      DenseWatchSliceOk F_cur cv alen ar wstk lit p n
  | _, _, .empty => .empty
  | _, _, .bin hp hfl hns hlt hent hs => .bin hp hfl hns hlt hent (dfu_binOnly_to_dense hs)

public theorem dfu_binOnly_congr {F_cur : List (List Nat)} {cv : Nat}
    {wstk wstk' : List (BitVec 32)} {lit : Nat} :
    ∀ {p n : Nat},
      (∀ k < n, wstk'[p + k]? = wstk[p + k]?) →
      BinOnlyWatchSliceOk F_cur cv wstk lit p n →
      BinOnlyWatchSliceOk F_cur cv wstk' lit p n
  | _, _, _, .empty => .empty
  | p, n + 1, heq, .bin hp hfl hns hlt hent hs =>
      .bin (by have h0 := heq 0 (Nat.zero_lt_succ n); simp only [Nat.add_zero] at h0; rwa [h0])
        hfl hns hlt hent
        (dfu_binOnly_congr (fun k hk => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using heq (k + 1) (by omega)) hs)

public theorem dfu_denseSlice_congr_wstk {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit : Nat} :
    ∀ {p n : Nat},
      (∀ k < n, wstk'[p + k]? = wstk[p + k]?) →
      DenseWatchSliceOk F_cur cv al ar wstk lit p n →
      DenseWatchSliceOk F_cur cv al ar wstk' lit p n
  | _, _, _, .empty => .empty
  | p, n + 1, heq, .bin hp hfl hns hlt hent hs =>
      .bin (by have h0 := heq 0 (Nat.zero_lt_succ n); simp only [Nat.add_zero] at h0; rwa [h0])
        hfl hns hlt hent
        (dfu_denseSlice_congr_wstk (fun k hk => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using heq (k + 1) (by omega)) hs)
  | p, n + 2, heq, .occ hp0 hp1 hfl hsz hlt href hs =>
      .occ (by have h0 := heq 0 (by omega); simp only [Nat.add_zero] at h0; rwa [h0])
        (by have h1 := heq 1 (by omega); rwa [h1])
        hfl hsz hlt href
        (dfu_denseSlice_congr_wstk (fun k hk => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using heq (k + 2) (by omega)) hs)

public theorem dfu_binOnly_snoc {F_cur : List (List Nat)} {cv : Nat}
    {wstk : List (BitVec 32)} {lit p : Nat} {w0 : BitVec 32} :
    ∀ {n : Nat},
      BinOnlyWatchSliceOk F_cur cv wstk lit p n →
      wstk[p + n]? = some w0 →
      (w0 &&& 0x80000000#32) ≠ 0#32 →
      w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) →
      BinOnlyWatchSliceOk F_cur cv wstk lit p (n + 1)
  | 0, .empty, hp, hfl, hns, hlt, hent =>
      .bin (by simpa using hp) hfl hns hlt hent .empty
  | n + 1, .bin hp0 hfl0 hns0 hlt0 hent0 hs, hp, hfl, hns, hlt, hent =>
      .bin hp0 hfl0 hns0 hlt0 hent0
        (dfu_binOnly_snoc hs (by simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hp)
          hfl hns hlt hent)

public theorem dfu_binOnly_no_sentinel {F_cur : List (List Nat)} {cv : Nat}
    {wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {p n : Nat},
      BinOnlyWatchSliceOk F_cur cv wstk lit p n →
      ∀ idx < n, wstk[p + idx]? ≠ some 0xFFFFFFFF#32
  | _, _, .bin hp _ hns _ _ _, 0, _ => by simp only [Nat.add_zero]; rw [hp]; simpa using hns
  | _, _, .bin _ _ _ _ _ hs, idx + 1, hlt => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        dfu_binOnly_no_sentinel hs idx (by omega)

public theorem dfu_zero_step_pres {wstk wstk0 : List (BitVec 32)} {off z q end64 : Nat}
    (hoff : off ≤ q) (hz : q ≤ z) (hz_lt : z < end64) (_hbd : z < wstk.length)
    (hbin : ∀ idx < q - off, wstk[off + idx]? ≠ some 0xFFFFFFFF#32)
    (hout : ∀ i, (i < off ∨ end64 ≤ i) → wstk[i]? = wstk0[i]?) :
    let wstk' := wstk.set z 0xFFFFFFFF#32
    (∀ idx < q - off, wstk'[off + idx]? = wstk[off + idx]?) ∧
    (∀ idx < q - off, wstk'[off + idx]? ≠ some 0xFFFFFFFF#32) ∧
    (∀ i, (i < off ∨ end64 ≤ i) → wstk'[i]? = wstk0[i]?) := by
  intro wstk'
  have h1 : ∀ idx < q - off, wstk'[off + idx]? = wstk[off + idx]? := fun idx hidx => by
    have hne : z ≠ off + idx := by omega
    dsimp only [wstk']; rw [List.getElem?_set_ne hne]
  refine ⟨h1, fun idx hidx => by rw [h1 idx hidx]; exact hbin idx hidx, fun i hi => ?_⟩
  have hne : z ≠ i := by omega
  dsimp only [wstk']; rw [List.getElem?_set_ne hne]; exact hout i hi

public theorem dfu_post_zero_watches {F_cur : List (List Nat)} {cv alen wlen mx : Nat}
    {ar wvec wstk0 wstk : List (BitVec 32)} {unit off q end64 : Nat}
    (hwv_len : wvec.length = 4 * mx) (hcv_le : cv ≤ mx) (hu_lt : unit < 2 * cv)
    (hoff_eq : off = watchOff wvec unit) (hend_eq : end64 = off + watchSize wvec unit)
    (hoff_lt : off < end64) (hq_ge : off ≤ q) (hq_le : q ≤ end64)
    (hdw0 : DenseWatchesInv F_cur cv alen wlen ar wvec wstk0)
    (hbin : BinOnlyWatchSliceOk F_cur cv wstk unit off (q - off))
    (hout : ∀ i, (i < off ∨ end64 ≤ i) → wstk[i]? = wstk0[i]?) :
    let wvec' := wvec.set (2 * unit + 1) (BitVec.ofNat 32 (q - off))
    DenseWatchesInv F_cur cv alen wlen ar wvec' wstk := by
  intro wvec'
  have hu21 : 2 * unit + 1 < wvec.length := by omega
  have hws_u32 : watchSize wvec unit < 2 ^ 32 := BitVec.isLt _
  have hoff_pres : ∀ l < 2 * cv, watchOff wvec' l = watchOff wvec l := fun l _ => by
    unfold watchOff
    have hne : 2 * unit + 1 ≠ 2 * l := by omega
    dsimp only [wvec']; rw [List.getElem?_set_ne hne]
  have hsz_ne : ∀ l < 2 * cv, l ≠ unit → watchSize wvec' l = watchSize wvec l := fun l _ hne => by
    unfold watchSize
    have hne' : 2 * unit + 1 ≠ 2 * l + 1 := by omega
    dsimp only [wvec']; rw [List.getElem?_set_ne hne']
  have hsz_u : watchSize wvec' unit = q - off := by
    unfold watchSize
    dsimp only [wvec']; rw [List.getElem?_set_self hu21, Option.getD_some]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlay' : WatchStackLayout cv wlen wvec' wstk := by
    refine ⟨fun l hl => ?_, fun l hl hpos => ?_, fun l1 l2 hl1 hl2 hne hp1 hp2 => ?_,
      fun l hl idx hidx => ?_⟩
    · rw [hoff_pres l hl]
      by_cases hlu : l = unit
      · rw [hlu, hsz_u]; have := hdw0.layout.bounds unit hu_lt; omega
      · rw [hsz_ne l hl hlu]; exact hdw0.layout.bounds l hl
    · rw [hoff_pres l hl]
      by_cases hlu : l = unit
      · rw [hlu]; exact hdw0.layout.pos_off unit hu_lt (by omega)
      · rw [hsz_ne l hl hlu] at hpos; exact hdw0.layout.pos_off l hl hpos
    · rw [hoff_pres l1 hl1, hoff_pres l2 hl2]
      by_cases h1 : l1 = unit
      · rw [h1, hsz_u] at hp1 ⊢
        rw [h1] at hne
        rw [hsz_ne l2 hl2 hne.symm] at hp2 ⊢
        rcases hdw0.layout.disjoint unit l2 hu_lt hl2 hne (by omega) hp2 with hd | hd
        · left; omega
        · right; omega
      · rw [hsz_ne l1 hl1 h1] at hp1 ⊢
        by_cases h2 : l2 = unit
        · rw [h2, hsz_u] at hp2 ⊢
          rw [h2] at hne
          rcases hdw0.layout.disjoint l1 unit hl1 hu_lt hne hp1 (by omega) with hd | hd
          · left; omega
          · right; omega
        · rw [hsz_ne l2 hl2 h2] at hp2 ⊢
          exact hdw0.layout.disjoint l1 l2 hl1 hl2 hne hp1 hp2
    · rw [hoff_pres l hl]
      by_cases hlu : l = unit
      · rw [hlu, hsz_u] at hidx
        rw [hlu, ← hoff_eq]
        exact dfu_binOnly_no_sentinel hbin idx hidx
      · rw [hsz_ne l hl hlu] at hidx
        have hdisj := hdw0.layout.disjoint l unit hl hu_lt hlu (by omega) (by omega)
        have heq_l : wstk[watchOff wvec l + idx]? = wstk0[watchOff wvec l + idx]? := by
          refine hout _ ?_
          rcases hdisj with h1 | h2
          · left; omega
          · right; omega
        rw [heq_l]; exact hdw0.layout.no_sentinel l hl idx hidx
  refine ⟨hlay', fun l hl => ?_⟩
  rw [hoff_pres l hl]
  by_cases hlu : l = unit
  · rw [hlu, hsz_u, ← hoff_eq]; exact dfu_binOnly_to_dense hbin
  · rw [hsz_ne l hl hlu]
    have hdisj := hdw0.layout.disjoint l unit hl hu_lt hlu
    by_cases hsz0 : watchSize wvec l = 0
    · rw [hsz0]; exact .empty
    · have hdis := hdisj (by omega) (by omega)
      refine denseSlice_congr rfl rfl (dfu_denseSlice_congr_wstk (fun k hk => ?_)
        (hdw0.slices l hl))
      refine hout (watchOff wvec l + k) ?_
      rcases hdis with h1 | h2
      · left; omega
      · right; omega

public theorem dfu_denseSlice_mono_arena {F_cur : List (List Nat)} {cv cv' al al' : Nat}
    {ar ar' wstk : List (BitVec 32)} {lit p rem : Nat}
    (hcv : cv = cv') (hrefs : ∀ r, r ∈ arenaClauseRefs ar al → r ∈ arenaClauseRefs ar' al')
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    DenseWatchSliceOk F_cur cv' al' ar' wstk lit p rem := by
  subst hcv
  induction h with
  | empty => exact .empty
  | bin hp hf hn hl he _ ih => exact .bin hp hf hn hl he ih
  | occ hp1 hp2 hf hge hlt hcr _ ih => exact .occ hp1 hp2 hf hge hlt (hrefs _ hcr) ih

public theorem dfu_denseWatches_mono_arena {F_cur : List (List Nat)} {cv alen alen' wlen : Nat}
    {ar ar' wvec wstk : List (BitVec 32)}
    (hrefs : arenaClauseRefs ar' alen' = arenaClauseRefs ar alen)
    (hdw : DenseWatchesInv F_cur cv alen wlen ar wvec wstk) :
    DenseWatchesInv F_cur cv alen' wlen ar' wvec wstk :=
  ⟨hdw.layout, fun l hl =>
    dfu_denseSlice_mono_arena rfl (fun _r hr => hrefs ▸ hr) (hdw.slices l hl)⟩

public theorem dfu_no_zero_watches {F_cur : List (List Nat)} {cv alen wlen : Nat}
    {ar wvec wstk0 wstk : List (BitVec 32)} {unit off end64 : Nat}
    (hu_lt : unit < 2 * cv) (hoff_eq : off = watchOff wvec unit)
    (hend_eq : end64 = off + watchSize wvec unit) (hoff_lt : off < end64)
    (hdw0 : DenseWatchesInv F_cur cv alen wlen ar wvec wstk0)
    (hbin : BinOnlyWatchSliceOk F_cur cv wstk unit off (end64 - off))
    (hout : ∀ i, (i < off ∨ end64 ≤ i) → wstk[i]? = wstk0[i]?) :
    DenseWatchesInv F_cur cv alen wlen ar wvec wstk := by
  have hlay' : WatchStackLayout cv wlen wvec wstk := by
    refine ⟨hdw0.layout.bounds, hdw0.layout.pos_off, hdw0.layout.disjoint, fun l hl idx hidx => ?_⟩
    by_cases hlu : l = unit
    · rw [hlu, ← hoff_eq]
      rw [hlu] at hidx
      exact dfu_binOnly_no_sentinel hbin idx (by omega)
    · have hdisj := hdw0.layout.disjoint l unit hl hu_lt hlu (by omega) (by omega)
      have heq_l : wstk[watchOff wvec l + idx]? = wstk0[watchOff wvec l + idx]? := by
        refine hout _ ?_
        rcases hdisj with h1 | h2
        · left; omega
        · right; omega
      rw [heq_l]; exact hdw0.layout.no_sentinel l hl idx hidx
  refine ⟨hlay', fun l hl => ?_⟩
  by_cases hlu : l = unit
  · rw [hlu, ← hoff_eq, show watchSize wvec unit = end64 - off by omega]
    exact dfu_binOnly_to_dense hbin
  · have hdisj := hdw0.layout.disjoint l unit hl hu_lt hlu
    by_cases hsz0 : watchSize wvec l = 0
    · rw [hsz0]; exact .empty
    · have hdis := hdisj (by omega) (by omega)
      refine denseSlice_congr rfl rfl (dfu_denseSlice_congr_wstk (fun k hk => ?_)
        (hdw0.slices l hl))
      refine hout (watchOff wvec l + k) ?_
      rcases hdis with h1 | h2
      · left; omega
      · right; omega

public theorem dfu_hdrFrame_decClauseCountHdr (h : FullHdr) (hdr : BitVec 32) :
    DenseHdrFrame h (decClauseCountHdr h hdr) := by
  unfold decClauseCountHdr
  by_cases h1 : (hdr &&& 0x00080000#32) ≠ 0#32
  · simp [h1, DenseHdrFrame.refl]
  · by_cases h2 : (hdr &&& 0x00400000#32) ≠ 0#32
    · by_cases h3 : 0#64 < h.num_redundant
      · simp [h1, h2, h3, FullHdr.set_num_redundant]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp [h1, h2, h3, DenseHdrFrame.refl]
    · by_cases h3 : 0#64 < h.num_irred
      · simp [h1, h2, h3, FullHdr.set_num_irred]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp [h1, h2, h3, DenseHdrFrame.refl]

public theorem dfu_dec_clause_count_pres {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h hL : FullHdr} {vs vsL : ArrVals} {R : Mem 64 → Prop}
    {hdr0 : BitVec 32} {mD : Mem 64} {wstk0 : List (BitVec 32)}
    (hfrL : DenseFlushFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL denseUnitArrs vsL)
    (hwL : CoreWitnessInv F0 F_cur hL { vsL with watch_stk := wstk0 })
    (hmD : (Eq ((decClauseCountHdr hL hdr0).At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.flags vsL.flags ⋆
      array (t := i8) h.values vsL.values ⋆ ArrSet h DfuRest vsL ⋆ R) mD) :
    let hD := decClauseCountHdr hL hdr0
    DenseFlushFrame h hD vs vsL ∧ DenseHdrBounds hD ∧ ArrLensOk hD denseUnitArrs vsL ∧
    CoreWitnessInv F0 F_cur hD { vsL with watch_stk := wstk0 } ∧ hD.arena_len = hL.arena_len ∧
    hD.trail_end = hL.trail_end ∧ hD.cur_level = hL.cur_level ∧
    (Eq (hD.At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.flags vsL.flags ⋆
      array (t := i8) h.values vsL.values ⋆ ArrSet h DfuRest vsL ⋆ R) mD := by
  intro hD
  have hhd := dfu_hdrFrame_decClauseCountHdr hL hdr0
  have hred : ∀ x, DenseFlushFrame h (hL.set_num_redundant x) vs vsL ∧
      DenseHdrBounds (hL.set_num_redundant x) ∧
      CoreWitnessInv F0 F_cur (hL.set_num_redundant x) { vsL with watch_stk := wstk0 } ∧
      (hL.set_num_redundant x).arena_len = hL.arena_len ∧
      (hL.set_num_redundant x).trail_end = hL.trail_end ∧
      (hL.set_num_redundant x).cur_level = hL.cur_level := fun x =>
    ⟨⟨hfrL.hdr.trans (by simp [FullHdr.set_num_redundant]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩),
      hfrL.arena_len, hfrL.first_reducible, hfrL.wlen, hfrL.fuel, hfrL.dense_mode,
      hfrL.arena_refs⟩,
      { hbL with }, { hwL with cur_level_le := hwL.cur_level_le }, rfl, rfl, rfl⟩
  have hirr : ∀ x, DenseFlushFrame h (hL.set_num_irred x) vs vsL ∧
      DenseHdrBounds (hL.set_num_irred x) ∧
      CoreWitnessInv F0 F_cur (hL.set_num_irred x) { vsL with watch_stk := wstk0 } ∧
      (hL.set_num_irred x).arena_len = hL.arena_len ∧
      (hL.set_num_irred x).trail_end = hL.trail_end ∧
      (hL.set_num_irred x).cur_level = hL.cur_level := fun x =>
    ⟨⟨hfrL.hdr.trans (by simp [FullHdr.set_num_irred]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩),
      hfrL.arena_len, hfrL.first_reducible, hfrL.wlen, hfrL.fuel, hfrL.dense_mode,
      hfrL.arena_refs⟩,
      { hbL with }, { hwL with cur_level_le := hwL.cur_level_le }, rfl, rfl, rfl⟩
  have ⟨hfrD, hbD, hwD, halD, hteD, hclD⟩ :
      DenseFlushFrame h hD vs vsL ∧ DenseHdrBounds hD ∧
      CoreWitnessInv F0 F_cur hD { vsL with watch_stk := wstk0 } ∧ hD.arena_len = hL.arena_len ∧
      hD.trail_end = hL.trail_end ∧ hD.cur_level = hL.cur_level := by
    dsimp only [hD, decClauseCountHdr]
    repeat' split
    all_goals first | exact ⟨hfrL, hbL, hwL, rfl, rfl, rfl⟩ | exact hred _ | exact hirr _
  have hlenD : ArrLensOk hD denseUnitArrs vsL := fun a ha => by
    rw [expectedArrLen_congr_hdr (h := hL) (h' := hD) hhd.cfg]
    exact hlenL a ha
  exact ⟨hfrD, hbD, hlenD, hwD, halD, hteD, hclD, hmD⟩

public theorem dfu_mark_garb_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h hL : FullHdr} {vs vsL : ArrVals} {R : Mem 64 → Prop}
    {cr : BitVec 32} {ag' : BitVec 64} {m1 : Mem 64} {Goal : Mem 64 → Prop}
    {wstk0 : List (BitVec 32)}
    (hfrL : DenseFlushFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL denseUnitArrs vsL)
    (hwL : CoreWitnessInv F0 F_cur hL { vsL with watch_stk := wstk0 })
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena) (hl0L : hL.cur_level = 0#64)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hcr_ar : cr.toNat < vsL.arena.length)
    (hm1 : (Eq ((hL.set_arena_garbage ag').At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena
        (vsL.arena.set cr.toNat (vsL.arena[cr.toNat]'hcr_ar ||| 0x00080000#32)) ⋆
      array (t := i32) h.flags vsL.flags ⋆ array (t := i8) h.values vsL.values ⋆
      ArrSet h DfuRest vsL ⋆ R) m1)
    (hQ : ∀ h1 vs1,
      DenseFlushFrame h h1 vs vs1 → DenseHdrBounds h1 → ArrLensOk h1 denseUnitArrs vs1 →
      CoreWitnessInv F0 F_cur h1 { vs1 with watch_stk := wstk0 } →
      ArenaVarsNodup h1.arena_len.toNat vs1.arena →
      h1.trail_end = hL.trail_end → h1.cur_level = hL.cur_level →
      vs1.trail = vsL.trail → vs1.watch_vec = vsL.watch_vec → vs1.watch_stk = vsL.watch_stk →
      arenaClauseRefs vs1.arena h1.arena_len.toNat =
        arenaClauseRefs vsL.arena hL.arena_len.toNat →
      (Eq (h1.At hp) ⋆ array (t := i32) h.trail vs1.trail ⋆
        array (t := i32) h.watch_vec vs1.watch_vec ⋆ array (t := i32) h.watch_stk vs1.watch_stk ⋆
        array (t := i32) h.arena vs1.arena ⋆ array (t := i32) h.flags vs1.flags ⋆
        array (t := i8) h.values vs1.values ⋆ ArrSet h DfuRest vs1 ⋆ R) m1 → Goal m1) :
    Goal m1 := by
  have har_len : vsL.arena.length = hL.arena_cap.toNat := hlenL .arena (by decide)
  have halen : hL.arena_len.toNat ≤ vsL.arena.length := by have := hbL.arena_len_le; omega
  obtain ⟨hrefs, hw1, hnd1, _, _⟩ :=
    coreWitnessInv_markGarb_level0 (vs := { vsL with watch_stk := wstk0 })
      halen hwL hl0L hcr_mem ag' hL.num_irred
  have hhdr : arenaHdr vsL.arena cr.toNat = vsL.arena[cr.toNat]'hcr_ar := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_ar, Option.getD_some]
  let h1 := hL.set_arena_garbage ag'
  let ar1 := vsL.arena.set cr.toNat (arenaHdr vsL.arena cr.toNat ||| 0x00080000#32)
  let vs1 := { vsL with arena := ar1 }
  have hw1' : CoreWitnessInv F0 F_cur h1 { vs1 with watch_stk := wstk0 } :=
    { hw1 with cur_level_le := hw1.cur_level_le }
  have hfr1 : DenseFlushFrame h h1 vs vs1 :=
    ⟨{ hfrL.hdr with cfg := hfrL.hdr.cfg }, hfrL.arena_len, hfrL.first_reducible, hfrL.wlen,
      hfrL.fuel, hfrL.dense_mode, hrefs.trans hfrL.arena_refs⟩
  have hlen1 : ArrLensOk h1 denseUnitArrs vs1 := fun a ha => by
    cases a with
    | arena =>
      change (vsL.arena.set _ _).length = hL.arena_cap.toNat
      rw [List.length_set]; exact har_len
    | _ => exact hlenL _ ha
  have hrest : ArrSet h DfuRest vs1 = ArrSet h DfuRest vsL :=
    ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  refine hQ h1 vs1 hfr1 { hbL with } hlen1 hw1' (hnd1 hndL) rfl rfl rfl rfl rfl hrefs ?_
  rw [hrest]
  simpa only [hhdr, h1, vs1, ar1] using hm1

public noncomputable abbrev dfuMarkElimAst (_hp flPtr arenaPtr valsPtr cvPtr : BitVec 64)
    (unit32 cr sz : BitVec 32) (Jdone : Cont []) : Expr Val Cont [.bool] :=
  Expr.group
    (fun (Js_2 : Tup Cont [[i32]]) =>
      Blocks.cons
        (fun (p_57 : Tup Val [i32]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
              args := (Arg.var p_57.fst, Arg.var sz, ()) } fun p_58 =>
          Expr.jnz (Arg.var p_58.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) }
              fun p_59 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_59.fst, Arg.imm 3, ()) } fun p_60 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_57.fst, ()) }
              fun p_61 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_60.fst, Arg.var p_61.fst, ()) } fun p_62 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_62.fst, Arg.imm 4, ()) } fun p_63 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p_63.fst, ()) } fun p_64 =>
            Expr.load i32 (Arg.var p_64.fst) fun ld_16 =>
            Expr.group
              (fun (_Js : Tup Cont [[]]) =>
                Blocks.cons
                  (fun (_ : Tup Val []) =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p_57.fst, Arg.imm 1, ()) } fun p =>
                    Expr.jump Js_2.fst (Arg.var p.fst, ()))
                  Blocks.nil)
              fun (Js : Tup Cont [[]]) =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                args := (Arg.var ld_16, Arg.var unit32, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.lshr i32,
                  args := (Arg.var ld_16, Arg.imm 1, ()) } fun p =>
              Expr.group
                (fun (_Js3 : Tup Cont [[]]) =>
                  Blocks.cons (fun (_ : Tup Val []) => Expr.jump Js.fst ()) Blocks.nil)
                fun (Js_in : Tup Cont [[]]) =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                fun p_65 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                  args := (Arg.var p_65.fst, Arg.var cvPtr, ()) } fun p_66 =>
              Expr.jnz (Arg.var p_66.fst)
                (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                  fun p_67 =>
                Expr.let_
                  { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_68 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.shl i64,
                    args := (Arg.var p_67.fst, Arg.var p_68.fst, ()) } fun p_69 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var valsPtr, Arg.var p_69.fst, ()) } fun p_70 =>
                Expr.load i8 (Arg.var p_70.fst) fun ld =>
                Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                  fun p_71 =>
                Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) }
                  fun p_72 =>
                Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_71.fst, ()) }
                  fun p_73 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                    args := (Arg.var p_72.fst, Arg.var p_73.fst, ()) } fun p_74 =>
                Expr.jnz (Arg.var p_74.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                    fun p_75 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_75.fst, Arg.imm 4, ()) } fun p_76 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var flPtr, Arg.var p_76.fst, ()) } fun p_77 =>
                  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                    fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var flPtr, Arg.var p.fst, ()) } fun p =>
                  Expr.load i32 (Arg.var p.fst) fun ld =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.or i32,
                      args := (Arg.var ld, Arg.imm 16, ()) } fun p =>
                  Expr.store (Arg.var p.fst) (Arg.var p_77.fst) (Expr.jump Js_in.fst ()))
                  (Expr.jump Js_in.fst ()))
                (Expr.jump Js_in.fst ()))
              (Expr.jump Js.fst ()))
            (Expr.jump Jdone ()))
        Blocks.nil)
    fun (Js_2 : Tup Cont [[i32]]) => Expr.jump Js_2.fst (Arg.imm 0, ())

public theorem dfu_mark_elim_wp (Γ : Env) (Q : Post [.bool]) (X : XPost) (hp : BitVec 64)
    (h hD : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs vsL : ArrVals)
    (R : Mem 64 → Prop) (unit32 cr sz : BitVec 32) (Jdone : Cont []) (mD : Mem 64)
    {wstk0 : List (BitVec 32)}
    (hfrD : DenseFlushFrame h hD vs vsL) (hbD : DenseHdrBounds hD)
    (hlenD : ArrLensOk hD denseUnitArrs vsL)
    (hwD : CoreWitnessInv F0 F_cur hD { vsL with watch_stk := wstk0 })
    (hndD : ArenaVarsNodup hD.arena_len.toNat vsL.arena) (_hl0D : hD.cur_level = 0#64)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vsL.arena hD.arena_len.toNat)
    (hng : arenaClauseGarb vsL.arena cr.toNat = false)
    (hsz_eq : sz.toNat = arenaClauseSize vsL.arena cr.toNat)
    (hmD : (Eq (hD.At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.flags vsL.flags ⋆
      array (t := i8) h.values vsL.values ⋆ ArrSet h DfuRest vsL ⋆ R) mD)
    (hDone : ∀ (vs1 : ArrVals) (m1 : Mem 64),
      vs1.trail = vsL.trail → vs1.watch_vec = vsL.watch_vec →
      vs1.watch_stk = vsL.watch_stk → vs1.arena = vsL.arena →
      DenseFlushFrame h hD vs vs1 → ArrLensOk hD denseUnitArrs vs1 →
      CoreWitnessInv F0 F_cur hD { vs1 with watch_stk := wstk0 } →
      ArenaVarsNodup hD.arena_len.toNat vs1.arena →
      (Eq (hD.At hp) ⋆ array (t := i32) h.trail vs1.trail ⋆
        array (t := i32) h.watch_vec vs1.watch_vec ⋆ array (t := i32) h.watch_stk vs1.watch_stk ⋆
        array (t := i32) h.arena vs1.arena ⋆ array (t := i32) h.flags vs1.flags ⋆
        array (t := i8) h.values vs1.values ⋆ ArrSet h DfuRest vs1 ⋆ R) m1 →
      Jdone () m1) :
    wp Γ Q X (dfuMarkElimAst hp hD.flags h.arena h.values hD.cur_vars unit32 cr sz Jdone) mD := by
  have hmvD := hbD.max_vars_lt; have hacD := hbD.arena_cap_lt
  have hcvD := hbD.cur_vars_le; have halD := hbD.arena_len_le
  unfold dimacsBound at hmvD hacD
  have har_len : vsL.arena.length = hD.arena_cap.toNat := hlenD .arena (by decide)
  have hvals_len : vsL.values.length = 2 * hD.max_vars.toNat := hlenD .values (by decide)
  have hfl_len : vsL.flags.length = hD.max_vars.toNat := hlenD .flags (by decide)
  have hcr_wf := hwD.arena.refs_wf cr.toNat hcr_mem
  dsimp only at hcr_wf
  have hbd_cr : cr.toNat + 3 + sz.toNat ≤ vsL.arena.length := by rw [hsz_eq]; omega
  have hfl_ptr : hD.flags = h.flags := congrArg FullHdrCfg.flags hfrD.hdr.cfg
  let Inv : (BitVec 32 × ArrVals) → Mem 64 → Prop := fun (mi, vsS) ml =>
    mi.toNat ≤ sz.toNat ∧
    vsS.trail = vsL.trail ∧ vsS.watch_vec = vsL.watch_vec ∧
    vsS.watch_stk = vsL.watch_stk ∧ vsS.arena = vsL.arena ∧ vsS.values = vsL.values ∧
    ArrSet h DfuRest vsS = ArrSet h DfuRest vsL ∧
    vsS.flags.length = hD.max_vars.toNat ∧
    ArrLensOk hD denseUnitArrs vsS ∧
    CoreWitnessInv F0 F_cur hD { vsS with watch_stk := wstk0 } ∧
    (Eq (hD.At hp) ⋆ array (t := i32) h.trail vsS.trail ⋆
      array (t := i32) h.watch_vec vsS.watch_vec ⋆ array (t := i32) h.watch_stk vsS.watch_stk ⋆
      array (t := i32) h.arena vsS.arena ⋆ array (t := i32) hD.flags vsS.flags ⋆
      array (t := i8) h.values vsS.values ⋆ ArrSet h DfuRest vsS ⋆ R) ml
  unfold dfuMarkElimAst
  refine wp_while_state1 (α := BitVec 32 × ArrVals) (t := i32) (fun st => st.1)
    (fun st => sz.toNat - st.1.toNat) Inv ?_ ?_
  · intro _ hIn
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hIn (0#32, vsL) mD ⟨Nat.zero_le _, rfl, rfl, rfl, rfl, rfl, rfl, hfl_len, hlenD,
          hwD, by rw [hfl_ptr]; exact hmD⟩
  · rintro _ ⟨mi, vsS⟩ ml ⟨hmi_le, htr_eq, hwv_eq, hws_eq, har_eq, hvs_eq, hrest_eq, hflS_len,
      hlenS, hwS, hmS⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hmi_lt : mi.toNat < sz.toNat := by assumption
          have hmi_ar : cr.toNat + 3 + mi.toNat < vsS.arena.length := by rw [har_eq]; omega
          have hcr_n : (cr.setWidth 64).toNat = cr.toNat := bv32_setWidth64_toNat cr
          have hidx_k := dfu_idx_add3_zext_mul4 (cr.setWidth 64) mi (by rw [hcr_n]; omega)
          have hmi_inc : (mi + 1#32).toNat = mi.toNat + 1 := by
            have := sz.isLt; bv_omega
          have hlt_dec : sz.toNat - (mi + 1#32).toNat < sz.toNat - mi.toNat := by
            rw [hmi_inc]; omega
          refine wp_join_group (ts := []) (fun _ mN => ∃ vsN, Inv (mi + 1#32, vsN) mN) ?_ ?_
          · rintro _ ⟨⟩ mN ⟨vsN, hinvN⟩
            rw [Blocks.get_here]
            exact hLoop (mi + 1#32, vsN) mN hlt_dec hinvN
          · intro _ hNext
            let ml32 := vsS.arena[((cr.setWidth 64 + 3#64 + mi.setWidth 64) * 4#64).toNat / 4]'
              (by rw [hidx_k, hcr_n]; exact hmi_ar)
            let mv := ml32 >>> 1#32
            have hmv_n : (mv.setWidth 64).toNat = mv.toNat := bv32_setWidth64_toNat mv
            have hidx_raw : (cr.toNat + 3 + mi.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                cr.toNat + 3 + mi.toNat := by
              rw [Nat.mod_eq_of_lt (by omega), show (4 : Nat) % 2 ^ 64 = 4 from rfl,
                Nat.mod_eq_of_lt (by omega)]
              omega
            have hml_eq : ml32 = vsL.arena[cr.toNat + 3 + mi.toNat]'(by
                rw [← har_eq]; exact hmi_ar) := by
              simp only [ml32, hidx_k, hcr_n, har_eq]
            have hml_raw :
                vsS.arena[(cr.toNat + 3 + mi.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'
                  (by rw [hidx_raw]; exact hmi_ar) = ml32 := by
              rw [hml_eq]; congr 1
            have hmv_lt : mv.toNat < hD.cur_vars.toNat := by
              have hmi_arL : cr.toNat + 3 + mi.toNat < vsL.arena.length := by
                rw [← har_eq]; exact hmi_ar
              have hm_lit := (arenaClauseLits_mem_iff (by rw [← hsz_eq]; exact hbd_cr)).mpr
                ⟨mi.toNat, by rw [← hsz_eq]; exact hmi_lt, by
                  rw [List.getElem?_eq_getElem hmi_arL, Option.getD_some]⟩
              have hl_lt := hwD.arena.lits_lt cr.toNat hcr_mem hng _ hm_lit
              rw [← hml_eq] at hl_lt
              have hsh : mv.toNat = ml32.toNat / 2 := by
                rw [show mv = ml32 >>> (1#32 : BitVec 32).toNat from rfl,
                  BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                rfl
              omega
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hshl_mv :
                      ((mv.setWidth 64) <<<
                        (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat).toNat =
                      2 * mv.toNat := by
                    have h1 : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat = 1 := by decide
                    rw [h1, BitVec.toNat_shiftLeft, hmv_n, Nat.shiftLeft_eq, Nat.pow_one,
                      Nat.mod_eq_of_lt (by omega)]
                    omega
                  have hmv2_bd : 2 * mv.toNat < vsS.values.length := by
                    rw [hvs_eq, hvals_len]; omega
                  have hmv_fl : mv.toNat < vsS.flags.length := by rw [hflS_len]; omega
                  have hidx_fl := dfu_idx_mul4 (mv.setWidth 64) (by omega)
                  refine wp_join_group (ts := []) (fun _ mJ => ∃ vsN, Inv (mi + 1#32, vsN) mJ)
                    ?_ ?_
                  · rintro _ ⟨⟩ mJ ⟨vsN, hinvN⟩
                    rw [Blocks.get_here]
                    exact hNext () mJ ⟨vsN, hinvN⟩
                  · intro _ hInner
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i m1 pk1 hpk1 _ hm1
                          let vsN := { vsS with flags := pk1 }
                          have hfl'_len : pk1.length = hD.max_vars.toNat := by
                            rw [hpk1, List.length_set, hflS_len]
                          have hlenN : ArrLensOk hD denseUnitArrs vsN := fun a ha => by
                            cases a with
                            | flags => exact hfl'_len
                            | _ => exact hlenS _ ha
                          have hwN : CoreWitnessInv F0 F_cur hD { vsN with watch_stk := wstk0 } :=
                            { hwS with cur_level_le := hwS.cur_level_le }
                          have hrestN : ArrSet h DfuRest vsN = ArrSet h DfuRest vsS :=
                            ArrSet.congr_vals fun a ha => by
                              cases a <;> first | rfl | exact absurd ha (by decide)
                          refine ⟨vsN, by omega, htr_eq, hwv_eq, hws_eq, har_eq, hvs_eq,
                            hrestN.trans hrest_eq, hfl'_len, hlenN, hwN, ?_⟩
                          rw [hrestN]; dsimp only [vsN]; framecalc
                      · ftactic =>
                          exact ⟨vsS, by omega, htr_eq, hwv_eq, hws_eq, har_eq, hvs_eq,
                            hrest_eq, hflS_len, hlenS, hwS, hmS⟩
              · ftactic =>
                  exact ⟨vsS, by omega, htr_eq, hwv_eq, hws_eq, har_eq, hvs_eq,
                    hrest_eq, hflS_len, hlenS, hwS, hmS⟩
      · ftactic =>
          have hfrS : DenseFlushFrame h hD vs vsS :=
            ⟨hfrD.hdr, hfrD.arena_len, hfrD.first_reducible, hfrD.wlen, hfrD.fuel,
              hfrD.dense_mode, by rw [har_eq]; exact hfrD.arena_refs⟩
          rw [hfl_ptr] at hmS
          exact hDone vsS ml htr_eq hwv_eq hws_eq har_eq hfrS hlenS hwS
            (by rw [har_eq]; exact hndD) hmS

public noncomputable abbrev dfuMarkGarbBodyAst (hp arenaPtr : BitVec 64) (cr hdr0 sz : BitVec 32)
    (Jdone : Cont []) : Expr Val Cont [.bool] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) } fun p_58 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_58.fst, Arg.imm 4, ()) }
    fun p_59 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.var p_59.fst, ()) }
    fun p_60 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var hdr0, Arg.imm 524288, ()) }
    fun p_61 =>
  Expr.store (Arg.var p_61.fst) (Arg.var p_60.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 472, ()) }
      fun p_62 =>
    Expr.load i64 (Arg.var p_62.fst) fun ld =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 3, ()) }
      fun p_63 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var sz, ()) } fun p_64 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var p_63.fst, Arg.var p_64.fst, ()) }
      fun p_65 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 472, ()) }
      fun p_66 =>
    Expr.store (Arg.var p_65.fst) (Arg.var p_66.fst) (Expr.jump Jdone ()))

public theorem dfu_mark_garb_sat_wp (Γ : Env) (Q : Post [.bool]) (X : XPost) (hp : BitVec 64)
    (h hD : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs vsL : ArrVals)
    (R : Mem 64 → Prop) (unit32 cr hdr0 sz : BitVec 32) (Jexit : Cont []) (mD : Mem 64)
    {wstk0 : List (BitVec 32)}
    (hfrD : DenseFlushFrame h hD vs vsL) (hbD : DenseHdrBounds hD)
    (hlenD : ArrLensOk hD denseUnitArrs vsL)
    (hwD : CoreWitnessInv F0 F_cur hD { vsL with watch_stk := wstk0 })
    (hndD : ArenaVarsNodup hD.arena_len.toNat vsL.arena) (hl0D : hD.cur_level = 0#64)
    (hcr_ar : cr.toNat < vsL.arena.length)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vsL.arena hD.arena_len.toNat)
    (hng : arenaClauseGarb vsL.arena cr.toNat = false)
    (hsz_eq : sz.toNat = arenaClauseSize vsL.arena cr.toNat)
    (hhdr0 : hdr0 = vsL.arena[cr.toNat]'hcr_ar)
    (hmD : (Eq (hD.At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.flags vsL.flags ⋆
      array (t := i8) h.values vsL.values ⋆ ArrSet h DfuRest vsL ⋆ R) mD)
    (hExit : ∀ h1 vs1 m1,
      DenseFlushFrame h h1 vs vs1 → DenseHdrBounds h1 → ArrLensOk h1 denseUnitArrs vs1 →
      CoreWitnessInv F0 F_cur h1 { vs1 with watch_stk := wstk0 } →
      ArenaVarsNodup h1.arena_len.toNat vs1.arena →
      h1.trail_end = hD.trail_end → h1.cur_level = hD.cur_level →
      vs1.trail = vsL.trail → vs1.watch_vec = vsL.watch_vec → vs1.watch_stk = vsL.watch_stk →
      arenaClauseRefs vs1.arena h1.arena_len.toNat =
        arenaClauseRefs vsL.arena hD.arena_len.toNat →
      (Eq (h1.At hp) ⋆ array (t := i32) h.trail vs1.trail ⋆
        array (t := i32) h.watch_vec vs1.watch_vec ⋆ array (t := i32) h.watch_stk vs1.watch_stk ⋆
        array (t := i32) h.arena vs1.arena ⋆ array (t := i32) h.flags vs1.flags ⋆
        array (t := i8) h.values vs1.values ⋆ ArrSet h DfuRest vs1 ⋆ R) m1 →
      Jexit () m1) :
    wp Γ Q X (Expr.group
      (fun (_ : Tup Cont [[]]) =>
        Blocks.cons (fun (_ : Tup Val []) => dfuMarkGarbBodyAst hp h.arena cr hdr0 sz Jexit)
          Blocks.nil)
      fun (Js : Tup Cont [[]]) =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var hdr0, Arg.imm 4194304, ()) }
        fun p_55 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
          args := (Arg.var p_55.fst, Arg.imm 0, ()) } fun p_56 =>
      Expr.jnz (Arg.var p_56.fst)
        (dfuMarkElimAst hp hD.flags h.arena h.values hD.cur_vars unit32 cr sz Js.fst)
        (Expr.jump Js.fst ())) mD := by
  have hacD := hbD.arena_cap_lt; unfold dimacsBound at hacD
  have harD_len : vsL.arena.length = hD.arena_cap.toNat := hlenD .arena (by decide)
  have hcr_n : (cr.setWidth 64).toNat = cr.toNat := bv32_setWidth64_toNat cr
  have hidx_cr := dfu_idx_mul4 (cr.setWidth 64) (by omega)
  refine wp_join_group (ts := []) (fun _ mE => ∃ vsE,
    vsE.trail = vsL.trail ∧ vsE.watch_vec = vsL.watch_vec ∧
    vsE.watch_stk = vsL.watch_stk ∧ vsE.arena = vsL.arena ∧
    DenseFlushFrame h hD vs vsE ∧ ArrLensOk hD denseUnitArrs vsE ∧
    CoreWitnessInv F0 F_cur hD { vsE with watch_stk := wstk0 } ∧
    ArenaVarsNodup hD.arena_len.toNat vsE.arena ∧
    (Eq (hD.At hp) ⋆ array (t := i32) h.trail vsE.trail ⋆
      array (t := i32) h.watch_vec vsE.watch_vec ⋆ array (t := i32) h.watch_stk vsE.watch_stk ⋆
      array (t := i32) h.arena vsE.arena ⋆ array (t := i32) h.flags vsE.flags ⋆
      array (t := i8) h.values vsE.values ⋆ ArrSet h DfuRest vsE ⋆ R) mE) ?_ ?_
  · rintro _ ⟨⟩ mE ⟨vsE, htrE, hwvE, hwsE, harE, hfrE, hlenE, hwE, hndE, hmE⟩
    rw [Blocks.get_here]
    unfold dfuMarkGarbBodyAst
    sym =>
      fsteps_nogrp
      ftactic =>
        refine dfu_mark_garb_step (hp := hp) (R := R) hfrE hbD hlenE hwE hndE hl0D
          (by rw [harE]; exact hcr_mem) (by rw [harE]; exact hcr_ar)
          (ag' := hD.arena_garbage + 3#64 + sz.setWidth 64) ?_ ?_
        · simp only [harE]; framecalc
        · intro h1 vs1 hfr1 hb1 hlen1 hw1 hnd1 hte1 hcl1 htr1 hwv1 hws1 hrefs1 hm1
          exact hExit h1 vs1 _ hfr1 hb1 hlen1 hw1 hnd1 hte1 hcl1 (htr1.trans htrE)
            (hwv1.trans hwvE) (hws1.trans hwsE) (by rw [harE] at hrefs1; exact hrefs1) hm1
  · intro Js hJs
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact dfu_mark_elim_wp Γ Q X hp h hD F0 F_cur vs vsL R unit32 cr sz Js mD hfrD hbD
            hlenD hwD hndD hl0D hcr_mem hng hsz_eq hmD
            (fun vs1 m1 htr1 hwv1 hws1 har1 hfr1 hlen1 hw1 hnd1 hm1 =>
              hJs () m1 ⟨vs1, htr1, hwv1, hws1, har1, hfr1, hlen1, hw1, hnd1, hm1⟩)
      · ftactic =>
          exact ⟨vsL, rfl, rfl, rfl, rfl, hfrD, hlenD, hwD, hndD, hmD⟩

end LeanQbe.T.Examples.Kissat.Proofs.Dense
