/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_prioritize_binaries
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Src.Watch
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# FrameCalc WP Soundness Proof for `kissat_prioritize_binaries`
(`Proofs.Watch.kissat_prioritize_binaries`)

Verifies `Src.Watch.kissat_prioritize_binaries_body` against
`Spec.Watch.prioritizeBinariesSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

private abbrev PrioMem (hp : BitVec 64) (h : FullHdr)
    (wvec wstk scr : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.scratch_buf scr ⋆ R

fc_unfold PrioMem

private theorem prioMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h prioBinArrs vs ⋆ R) m) :
    PrioMem hp h vs.watch_vec vs.watch_stk vs.scratch_buf R m := by
  simpa only [PrioMem, prioBinArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
    sep_assoc] using hm

private theorem prioMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wstk' scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PrioMem hp h vs.watch_vec wstk' scr' R m) :
    (Eq (h.At hp) ⋆ ArrSet h prioBinArrs
      ((vs.set .watch_stk wstk').set .scratch_buf scr') ⋆ R) m := by
  have harr : ArrSet h prioBinArrs ((vs.set .watch_stk wstk').set .scratch_buf scr') =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.scratch_buf scr')) := by
    simp only [prioBinArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp]
  rw [harr]
  simpa only [PrioMem, sep_assoc] using hm

private theorem watchSliceOk_append {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p n1 n2 : Nat}
    (h1 : WatchSliceOk F_cur cv al ar wstk lit p n1)
    (h2 : WatchSliceOk F_cur cv al ar wstk lit (p + n1) n2) :
    WatchSliceOk F_cur cv al ar wstk lit p (n1 + n2) := by
  induction h1 with
  | empty => simpa using h2
  | @bin p rem w0 hp hflag hne hlt hent _ ih =>
    have h2' : WatchSliceOk F_cur cv al ar wstk lit (p + 1 + rem) n2 := by
      simpa [Nat.add_assoc, Nat.add_comm 1 rem] using h2
    simpa [Nat.add_assoc, Nat.add_comm 1 n2] using
      WatchSliceOk.bin hp hflag hne hlt hent (ih h2')
  | @large p rem w0 cref hp hp1 hflag hlt href _ ih =>
    have h2' : WatchSliceOk F_cur cv al ar wstk lit (p + 2 + rem) n2 := by
      simpa [Nat.add_assoc, Nat.add_comm 2 rem] using h2
    simpa [Nat.add_assoc, Nat.add_comm 2 n2] using
      WatchSliceOk.large hp hp1 hflag hlt href (ih h2')

private theorem watchSliceOk_snoc_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p n : Nat} {w0 : BitVec 32}
    (h1 : WatchSliceOk F_cur cv al ar wstk lit p n)
    (hp : wstk[p + n]? = some w0) (hflag : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    WatchSliceOk F_cur cv al ar wstk lit p (n + 1) :=
  watchSliceOk_append h1 (WatchSliceOk.bin hp hflag hne hlt hent .empty)

private theorem watchSliceOk_mono {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p rem : Nat}
    (hw : ∀ k < rem, wstk'[p + k]? = wstk[p + k]?)
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk' lit p rem :=
  watchSliceOk_relocate hw h

private def LargeWatchBufOk (al : Nat) (ar scr : List (BitVec 32)) (ln : Nat) : Prop :=
  ln % 2 = 0 ∧
  ∀ i, 2 * i + 1 < ln →
    ∃ w0 cr, scr[2 * i]? = some w0 ∧ scr[2 * i + 1]? = some cr ∧
      (w0 &&& 0x80000000#32) = 0#32 ∧ cr.toNat < 0x80000000 ∧
      cr.toNat ∈ arenaClauseRefs ar al

private theorem largeWatchBuf_to_slice {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk scr : List (BitVec 32)} {lit q ln : Nat}
    (hbuf : LargeWatchBufOk al ar scr ln) (hcopy : ∀ j < ln, wstk[q + j]? = scr[j]?) :
    WatchSliceOk F_cur cv al ar wstk lit q ln := by
  suffices h : ∀ m q0 off, off + 2 * m = ln →
      (∀ j < 2 * m, wstk[q0 + j]? = scr[off + j]?) →
      (∀ i, off ≤ 2 * i → 2 * i + 1 < ln →
        ∃ w0 cr, scr[2 * i]? = some w0 ∧ scr[2 * i + 1]? = some cr ∧
          (w0 &&& 0x80000000#32) = 0#32 ∧ cr.toNat < 0x80000000 ∧
          cr.toNat ∈ arenaClauseRefs ar al) →
      off % 2 = 0 → WatchSliceOk F_cur cv al ar wstk lit q0 (2 * m) by
    have hln : ln = 2 * (ln / 2) := by have := hbuf.1; omega
    rw [hln]
    exact h (ln / 2) q 0 (by omega) (fun j hj => by simpa using hcopy j (by omega))
      (fun i _ hi => hbuf.2 i hi) rfl
  intro m; induction m with
  | zero => intro _ _ _ _ _ _; exact .empty
  | succ m ih =>
    intro q0 off hoff hcp hall heven
    have hi : 2 * (off / 2) = off := by omega
    obtain ⟨w0, cr, hw0, hcr, hfl, hlt, href⟩ := hall (off / 2) (by omega) (by omega)
    rw [hi] at hw0 hcr
    have hq0 : wstk[q0]? = some w0 := by
      have := hcp 0 (by omega); simpa [hw0] using this
    have hq1 : wstk[q0 + 1]? = some cr := by
      have := hcp 1 (by omega); simpa [hcr] using this
    have htail := ih (q0 + 2) (off + 2) (by omega)
      (fun j hj => by
        have := hcp (j + 2) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 2 j] using this)
      (fun i hi1 hi2 => hall i (by omega) hi2) (by omega)
    simpa [Nat.mul_succ] using WatchSliceOk.large hq0 hq1 hfl hlt href htail

private theorem prio_largeBuf_snoc {al : Nat} {ar scr : List (BitVec 32)} {ln : Nat}
    {w0 cr : BitVec 32} (hbuf : LargeWatchBufOk al ar scr ln) (hln_lt : ln + 1 < scr.length)
    (hfl : (w0 &&& 0x80000000#32) = 0#32) (hlt : cr.toNat < 0x80000000)
    (href : cr.toNat ∈ arenaClauseRefs ar al) :
    LargeWatchBufOk al ar ((scr.set ln w0).set (ln + 1) cr) (ln + 2) := by
  refine ⟨by have := hbuf.1; omega, fun i hi => ?_⟩
  by_cases hie : 2 * i = ln
  · refine ⟨w0, cr, ?_, ?_, hfl, hlt, href⟩
    · rw [hie, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
    · rw [hie, List.getElem?_set_self (by simp; omega)]
  · have hlt2 : 2 * i + 1 < ln := by have := hbuf.1; omega
    obtain ⟨w', cr', hw', hcr', hfl', hlt', href'⟩ := hbuf.2 i hlt2
    refine ⟨w', cr', ?_, ?_, hfl', hlt', href'⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hw'
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hcr'

private theorem prio_replace_slice_watches {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)}
    (hwat : WatchesInv F_cur cv al wl ar wvec wstk) {l : Nat} (hl : l < 2 * cv)
    {wstk' : List (BitVec 32)}
    (hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk'[idx]? = wstk[idx]?)
    (hslice : WatchSliceOk F_cur cv al ar wstk' l (watchOff wvec l) (watchSize wvec l)) :
    WatchesInv F_cur cv al wl ar wvec wstk' := by
  have hlay := hwat.layout
  have hlay' : WatchStackLayout cv wl wvec wstk' :=
    { bounds := hlay.bounds
      pos_off := hlay.pos_off
      disjoint := hlay.disjoint
      no_sentinel := fun l2 hl2 k hk => by
        by_cases heq : l2 = l
        · subst heq; exact watchSliceOk_ne_sentinel hslice k hk
        · by_cases hsz0 : watchSize wvec l = 0
          · rw [hout (watchOff wvec l2 + k) (by omega)]
            exact hlay.no_sentinel l2 hl2 k hk
          · by_cases hsz2 : watchSize wvec l2 = 0
            · omega
            · have hd := hlay.disjoint l2 l hl2 hl heq (Nat.pos_of_ne_zero hsz2)
                (Nat.pos_of_ne_zero hsz0)
              rw [hout (watchOff wvec l2 + k) (by
                rcases hd with h1 | h2
                · exact Or.inl (by omega)
                · exact Or.inr (by omega))]
              exact hlay.no_sentinel l2 hl2 k hk }
  refine ⟨hlay', fun l2 hl2 => ?_⟩
  by_cases heq : l2 = l
  · subst heq; exact hslice
  · by_cases hsz2 : watchSize wvec l2 = 0
    · rw [hsz2]; exact .empty
    · by_cases hsz0 : watchSize wvec l = 0
      · exact watchSliceOk_mono (fun k _ => hout (watchOff wvec l2 + k) (by omega))
          (hwat.slices l2 hl2)
      · have hd := hlay.disjoint l2 l hl2 hl heq (Nat.pos_of_ne_zero hsz2)
          (Nat.pos_of_ne_zero hsz0)
        exact watchSliceOk_mono (fun k hk =>
          hout (watchOff wvec l2 + k) (by
            rcases hd with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr (by omega))) (hwat.slices l2 hl2)

private theorem prio_replace_slice_largePairs {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk_l wstk_k : List (BitVec 32)}
    (hwat : WatchesInv F_cur cv al wl ar wvec wstk_l) {l : Nat} (hl : l < 2 * cv)
    (hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk_k[idx]? = wstk_l[idx]?)
    (hlarge : Spec.Arena.arenaWatchLargePairs wstk_k (watchOff wvec l) (watchSize wvec l) =
      Spec.Arena.arenaWatchLargePairs wstk_l (watchOff wvec l) (watchSize wvec l)) :
    ∀ l2 < 2 * cv,
      Spec.Arena.arenaWatchLargePairs wstk_k (watchOff wvec l2) (watchSize wvec l2) =
        Spec.Arena.arenaWatchLargePairs wstk_l (watchOff wvec l2) (watchSize wvec l2) := by
  intro l2 hl2
  by_cases heq : l2 = l
  · subst heq; exact hlarge
  · by_cases hsz2 : watchSize wvec l2 = 0
    · rw [hsz2]; rfl
    · by_cases hsz0 : watchSize wvec l = 0
      · exact arenaWatchLargePairs_congr_slice fun k _ => hout (watchOff wvec l2 + k) (by omega)
      · have hd := hwat.layout.disjoint l2 l hl2 hl heq (Nat.pos_of_ne_zero hsz2)
          (Nat.pos_of_ne_zero hsz0)
        exact arenaWatchLargePairs_congr_slice fun k hk =>
          hout (watchOff wvec l2 + k) (by
            rcases hd with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr (by omega))

private def PrioPartInv (F_cur : List (List Nat)) (cv al wc scap : Nat)
    (ar wstk_l : List (BitVec 32)) (l off sz : Nat)
    (st : Nat × Nat × Nat × List (BitVec 32) × List (BitVec 32)) : Prop :=
  let (p, q, ln, wstk_p, scr_p) := st
  off ≤ q ∧ q ≤ p ∧ p ≤ off + sz ∧ (q - off) + ln = p - off ∧
  wstk_p.length = wc ∧ scr_p.length = scap ∧
  (∀ idx, idx < off ∨ p ≤ idx → wstk_p[idx]? = wstk_l[idx]?) ∧
  WatchSliceOk F_cur cv al ar wstk_p l off (q - off) ∧
  WatchSliceOk F_cur cv al ar wstk_p l p (off + sz - p) ∧
  LargeWatchBufOk al ar scr_p ln ∧
  Spec.Arena.arenaWatchLargePairs wstk_p off (q - off) = [] ∧
  Spec.Arena.arenaWatchLargePairs wstk_l off sz =
    Spec.Arena.arenaWatchLargePairs scr_p 0 ln ++
      Spec.Arena.arenaWatchLargePairs wstk_p p (off + sz - p)

private theorem prio_part_step_bin {F_cur : List (List Nat)} {cv al wc scap : Nat}
    {ar wstk_l : List (BitVec 32)} {l off sz p q ln : Nat}
    {wstk_p scr_p : List (BitVec 32)}
    (hinv : PrioPartInv F_cur cv al wc scap ar wstk_l l off sz (p, q, ln, wstk_p, scr_p))
    (hlt : p < off + sz) (hw_lt : p < wstk_p.length)
    (hbin : (wstk_p[p]'hw_lt &&& 0x80000000#32) ≠ 0#32) :
    PrioPartInv F_cur cv al wc scap ar wstk_l l off sz
      (p + 1, q + 1, ln, wstk_p.set q (wstk_p[p]'hw_lt), scr_p) := by
  rcases hinv with
    ⟨hq_ge, hq_le, hp_le, hsum, hwpl, hspl, hout, hbin_p, hrem_p, hbuf_p, hbin_nil, hsplit⟩
  have hw0_at : wstk_p[p]? = some (wstk_p[p]'hw_lt) := List.getElem?_eq_getElem hw_lt
  generalize hrem_eq : off + sz - p = rem_n at hrem_p
  cases hrem_p with
  | empty => omega
  | @large _ _ w0' _ hw0' _ hfl' _ _ _ =>
    exact absurd (Option.some.inj (hw0_at.symm.trans hw0') ▸ hfl') hbin
  | @bin _ rem1 w0' hw0' _ hne_ff hlt_ot hent_ot htail =>
    have hw0_eq : wstk_p[p]'hw_lt = w0' := Option.some.inj (hw0_at.symm.trans hw0')
    let wstk_n := wstk_p.set q (wstk_p[p]'hw_lt)
    have hq_lt : q < wstk_p.length := by omega
    have hpref : WatchSliceOk F_cur cv al ar wstk_n l off (q - off) :=
      watchSliceOk_mono (fun k hk => List.getElem?_set_ne (by omega)) hbin_p
    have hsn := watchSliceOk_snoc_bin hpref (by
      rw [show off + (q - off) = q by omega]
      dsimp only [wstk_n]
      rw [List.getElem?_set_self hq_lt, hw0_eq])
      (hw0_eq ▸ hbin) hne_ff hlt_ot hent_ot
    have heq_r : rem1 = off + sz - (p + 1) := by omega
    refine ⟨by omega, by omega, by omega, by omega, by simp [hwpl], hspl,
      fun idx hidx => ?_, by simpa [show q - off + 1 = q + 1 - off by omega] using hsn,
      by rw [← heq_r]; exact watchSliceOk_mono (fun _ _ => List.getElem?_set_ne (by omega)) htail,
      hbuf_p, ?_, ?_⟩
    · rw [List.getElem?_set_ne (by rcases hidx with h1 | h2 <;> omega)]
      exact hout idx (by rcases hidx with h1 | h2; exact Or.inl h1; exact Or.inr (by omega))
    · have hnil1 : Spec.Arena.arenaWatchLargePairs wstk_n off (q - off) = [] := by
        rw [arenaWatchLargePairs_congr_slice (w2 := wstk_p)
          (fun k hk => List.getElem?_set_ne (by omega)), hbin_nil]
      rw [show q + 1 - off = (q - off) + 1 by omega, arenaWatchLargePairs_append_slice 1 hpref,
        hnil1, List.nil_append, show (1 : Nat) = 0 + 1 by rfl, arenaWatchLargePairs_succ,
        show off + (q - off) = q by omega]
      have hq_get : wstk_n[q]? = some w0' := by
        dsimp only [wstk_n]; rw [List.getElem?_set_self hq_lt, hw0_eq]
      simp [hq_get, Spec.Arena.arenaWatchLargePairs, hw0_eq ▸ hbin]
    · have hrem_eq' : off + sz - p = rem1 + 1 := hrem_eq
      have hp_pairs : Spec.Arena.arenaWatchLargePairs wstk_p p (off + sz - p) =
          Spec.Arena.arenaWatchLargePairs wstk_n (p + 1) (off + sz - (p + 1)) := by
        rw [hrem_eq', arenaWatchLargePairs_succ, hw0', Option.getD_some,
          ite_eq_right (hw0_eq ▸ hbin), ← heq_r]
        exact arenaWatchLargePairs_congr_slice fun j _ =>
          (List.getElem?_set_ne (by omega)).symm
      rw [hsplit, hp_pairs]

private theorem prio_part_step_large {F_cur : List (List Nat)} {cv al wc scap : Nat}
    {ar wstk_l : List (BitVec 32)} {l off sz p q ln : Nat}
    {wstk_p scr_p : List (BitVec 32)}
    (hinv : PrioPartInv F_cur cv al wc scap ar wstk_l l off sz (p, q, ln, wstk_p, scr_p))
    (hend : off + sz ≤ wc) (hlt : p < off + sz) (hsz_le : sz ≤ scap)
    (hlg : (wstk_p[p]'(by have := hinv.2.2.2.2.1; omega) &&& 0x80000000#32) = 0#32) :
    ∃ (hp1_w : p + 1 < wstk_p.length),
      p + 1 < off + sz ∧ ln + 1 < scr_p.length ∧
      PrioPartInv F_cur cv al wc scap ar wstk_l l off sz
        (p + 2, q, ln + 2, wstk_p,
          (scr_p.set ln (wstk_p[p]'(by have := hinv.2.2.2.2.1; omega))).set (ln + 1)
            (wstk_p[p + 1]'hp1_w)) := by
  rcases hinv with
    ⟨hq_ge, hq_le, hp_le, hsum, hwpl, hspl, hout, hbin_p, hrem_p, hbuf_p, hbin_nil, hsplit⟩
  have hw_lt : p < wstk_p.length := by omega
  have hw0_at : wstk_p[p]? = some (wstk_p[p]'hw_lt) := List.getElem?_eq_getElem hw_lt
  have hrem_p' : ∃ rem_n, off + sz - p = rem_n ∧ WatchSliceOk F_cur cv al ar wstk_p l p rem_n :=
    ⟨off + sz - p, rfl, hrem_p⟩
  obtain ⟨rem_n, hrem_eq, hrem_p''⟩ := hrem_p'
  cases hrem_p'' with
  | empty => omega
  | @bin _ _ w0' hw0' hfl' =>
    exact absurd (Option.some.inj (hw0_at.symm.trans hw0') ▸ hlg) hfl'
  | @large _ rem2 w0' cr' hw0' hcr' _ hlt_cr href_cr htail =>
    have hp1_lt : p + 1 < off + sz := by omega
    have hp1_w : p + 1 < wstk_p.length := by omega
    have hln_le : ln + 2 ≤ sz := by omega
    have hln1_scr : ln + 1 < scr_p.length := by omega
    have hw0_eq : wstk_p[p]'hw_lt = w0' := Option.some.inj (hw0_at.symm.trans hw0')
    have hcr_eq : wstk_p[p + 1]'hp1_w = cr' := by
      change wstk_p[p + 1]? = some cr' at hcr'
      rw [List.getElem?_eq_getElem hp1_w] at hcr'; exact Option.some.inj hcr'
    let scr_n := (scr_p.set ln (wstk_p[p]'hw_lt)).set (ln + 1) (wstk_p[p + 1]'hp1_w)
    refine ⟨hp1_w, hp1_lt, hln1_scr, hq_ge, by omega, by omega, by omega, hwpl, by simp [hspl],
      fun idx hidx => hout idx
        (by rcases hidx with h1 | h2; exact Or.inl h1; exact Or.inr (by omega)),
      hbin_p, ?_, prio_largeBuf_snoc hbuf_p hln1_scr (hw0_eq ▸ hlg) (hcr_eq ▸ hlt_cr)
        (hcr_eq ▸ href_cr), hbin_nil, ?_⟩
    · have heq_r : rem2 = off + sz - (p + 2) := by omega
      rw [← heq_r]; exact htail
    · have hbuf_sl : WatchSliceOk F_cur cv al ar scr_n l 0 ln :=
        largeWatchBuf_to_slice hbuf_p fun j hj => by
          dsimp only [scr_n]
          rw [Nat.zero_add, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      have hscr_pre : Spec.Arena.arenaWatchLargePairs scr_n 0 ln =
          Spec.Arena.arenaWatchLargePairs scr_p 0 ln :=
        arenaWatchLargePairs_congr_slice fun j hj => by
          dsimp only [scr_n]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      have hscr_n : Spec.Arena.arenaWatchLargePairs scr_n 0 (ln + 2) =
          Spec.Arena.arenaWatchLargePairs scr_p 0 ln ++ [(w0', cr')] := by
        rw [arenaWatchLargePairs_append_slice 2 hbuf_sl, hscr_pre, Nat.zero_add,
          show (2 : Nat) = (0 + 1) + 1 by rfl, arenaWatchLargePairs_succ]
        have hs0 : scr_n[ln]? = some w0' := by
          dsimp only [scr_n]; rw [List.getElem?_set_ne (by omega),
            List.getElem?_set_self (by omega), hw0_eq]
        have hs1 : scr_n[ln + 1]? = some cr' := by
          dsimp only [scr_n]; rw [List.getElem?_set_self (by simp [hspl]; omega), hcr_eq]
        simp [hs0, hs1, hw0_eq ▸ hlg, Spec.Arena.arenaWatchLargePairs]
      have hrem_p_eq : Spec.Arena.arenaWatchLargePairs wstk_p p (off + sz - p) =
          (w0', cr') :: Spec.Arena.arenaWatchLargePairs wstk_p (p + 2) (off + sz - (p + 2)) := by
        rw [hrem_eq, show rem2 + 2 = (rem2 + 1) + 1 by omega, arenaWatchLargePairs_succ]
        simp [hw0', hcr', hw0_eq ▸ hlg, show rem2 = off + sz - (p + 2) by omega]
      rw [hscr_n, List.append_assoc, List.singleton_append, ← hrem_p_eq]
      exact hsplit

private theorem prio_part_large_bad {F_cur : List (List Nat)} {cv al wc scap : Nat}
    {ar wstk_l : List (BitVec 32)} {l off sz p q ln : Nat}
    {wstk_p scr_p : List (BitVec 32)}
    (hinv : PrioPartInv F_cur cv al wc scap ar wstk_l l off sz (p, q, ln, wstk_p, scr_p))
    (hend : off + sz ≤ wc) (hlt : p < off + sz)
    (hlg : (wstk_p[p]'(by have := hinv.2.2.2.2.1; omega) &&& 0x80000000#32) = 0#32)
    (hge : off + sz ≤ p + 1) : False := by
  rcases hinv with ⟨_, _, _, _, hwpl, _, _, _, hrem_p, _, _, _⟩
  have hw_lt : p < wstk_p.length := by omega
  have hw0_at : wstk_p[p]? = some (wstk_p[p]'hw_lt) := List.getElem?_eq_getElem hw_lt
  obtain ⟨rem_n, _, hrem_p''⟩ := (⟨off + sz - p, rfl, hrem_p⟩ :
    ∃ rem_n, off + sz - p = rem_n ∧ WatchSliceOk F_cur cv al ar wstk_p l p rem_n)
  cases hrem_p'' with
  | empty => omega
  | @bin _ _ w0' hw0' hfl' => exact absurd (Option.some.inj (hw0_at.symm.trans hw0') ▸ hlg) hfl'
  | @large => omega

private theorem prio_copy_post {F_cur : List (List Nat)} {cv al wl wc scap : Nat}
    {ar wvec wstk_l wstk_p wstk_k scr_p : List (BitVec 32)} {l off sz q ln : Nat}
    (hl : l < 2 * cv) (hwat : WatchesInv F_cur cv al wl ar wvec wstk_l)
    (hoff : off = watchOff wvec l) (hsz : sz = watchSize wvec l)
    (hinv_end : PrioPartInv F_cur cv al wc scap ar wstk_l l off sz
      (off + sz, q, ln, wstk_p, scr_p))
    (hout_k : ∀ idx, idx < off ∨ off + sz ≤ idx → wstk_k[idx]? = wstk_l[idx]?)
    (hpref_k : ∀ idx, off ≤ idx → idx < q → wstk_k[idx]? = wstk_p[idx]?)
    (hcp_k : ∀ j < ln, wstk_k[q + j]? = scr_p[j]?) :
    WatchesInv F_cur cv al wl ar wvec wstk_k ∧
    ∀ l2 < 2 * cv,
      Spec.Arena.arenaWatchLargePairs wstk_k (watchOff wvec l2) (watchSize wvec l2) =
        Spec.Arena.arenaWatchLargePairs wstk_l (watchOff wvec l2) (watchSize wvec l2) := by
  rcases hinv_end with ⟨hq_ge, hq_le, _, hsum, _, _, _, hbin_p, _, hbuf_p, hbin_nil, hsplit⟩
  have hq_add : off + (q - off) = q := by omega
  have hsz_add : (q - off) + ln = sz := by omega
  have hbin_k : WatchSliceOk F_cur cv al ar wstk_k l off (q - off) :=
    watchSliceOk_mono (fun j hj => hpref_k (off + j) (by omega) (by omega)) hbin_p
  have hlg_k : WatchSliceOk F_cur cv al ar wstk_k l q ln :=
    largeWatchBuf_to_slice hbuf_p (fun j hj => hcp_k j hj)
  have hwa := watchSliceOk_append hbin_k (by rwa [hq_add])
  rw [hsz_add, hoff, hsz] at hwa
  have hlarge_l : Spec.Arena.arenaWatchLargePairs wstk_k (watchOff wvec l) (watchSize wvec l) =
      Spec.Arena.arenaWatchLargePairs wstk_l (watchOff wvec l) (watchSize wvec l) := by
    rw [← hoff, ← hsz]
    rw [show Spec.Arena.arenaWatchLargePairs wstk_k off sz =
        Spec.Arena.arenaWatchLargePairs wstk_k off ((q - off) + ln) by rw [hsz_add]]
    rw [arenaWatchLargePairs_append_slice ln hbin_k, hq_add]
    have h1 : Spec.Arena.arenaWatchLargePairs wstk_k off (q - off) = [] := by
      rw [arenaWatchLargePairs_congr_slice (w2 := wstk_p)
        (fun j hj => hpref_k (off + j) (by omega) (by omega)), hbin_nil]
    have h2 : Spec.Arena.arenaWatchLargePairs wstk_k q ln =
        Spec.Arena.arenaWatchLargePairs scr_p 0 ln :=
      arenaWatchLargePairs_congr_slice fun j hj => by simpa using hcp_k j hj
    rw [Nat.sub_self] at hsplit
    simpa [h1, h2, Spec.Arena.arenaWatchLargePairs] using hsplit.symm
  exact ⟨prio_replace_slice_watches hwat hl
      (fun idx hidx => hout_k idx (by rw [← hoff, ← hsz] at hidx; exact hidx)) hwa,
    prio_replace_slice_largePairs hwat hl
      (fun idx hidx => hout_k idx (by rw [← hoff, ← hsz] at hidx; exact hidx)) hlarge_l⟩

/-- FrameCalc WP soundness proof for `kissat_prioritize_binaries` against
`Spec.Watch.prioritizeBinariesSpec`. -/
public theorem kissat_prioritize_binaries_wp (Γ : Env) :
    ∀ a m Q X, prioritizeBinariesSpec a m Q X →
      Func.wp Γ kissat_prioritize_binaries_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, alen, ar, vs, R, hb, hlen, hdm, hwat, hm0, hQ⟩
  have hmem0 := prioMem_of_arrSet hm0
  clear hm0
  have hmx := hb.hdr.max_vars_lt; have hwc := hb.hdr.wcap_lt; have hsc := hb.scratch_cap_lt
  unfold dimacsBound at hmx hwc hsc
  have hcv := hb.hdr.cur_vars_le; have hwle := hb.hdr.wlen_le
  have hwv := hlen .watch_vec (by decide)
  have hwl := hlen .watch_stk (by decide)
  have hscl := hlen .scratch_buf (by decide)
  change vs.watch_vec.length = 4 * h.max_vars.toNat at hwv
  change vs.watch_stk.length = h.wcap.toNat at hwl
  change vs.scratch_buf.length = h.scratch_cap.toNat at hscl
  dsimp only [Func.wp, kissat_prioritize_binaries_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_while_state (ts := [.bool, i64])
          (α := Bool × Nat × List (BitVec 32) × List (BitVec 32))
          (fun st => (st.1, BitVec.ofNat 64 st.2.1, ()))
          (fun st => 2 * h.cur_vars.toNat - st.2.1)
          (fun (ok_l, l, wstk_l, scr_l) ml =>
            PrioMem hp h vs.watch_vec wstk_l scr_l R ml ∧
            l ≤ 2 * h.cur_vars.toNat ∧ wstk_l.length = h.wcap.toNat ∧
            scr_l.length = h.scratch_cap.toNat ∧
            WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec wstk_l ∧
            ∀ l2 < 2 * h.cur_vars.toNat,
              Spec.Arena.arenaWatchLargePairs wstk_l (watchOff vs.watch_vec l2)
                (watchSize vs.watch_vec l2) =
                Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l2)
                  (watchSize vs.watch_vec l2)) ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic =>
              exact hJ (true, 0, vs.watch_stk, vs.scratch_buf) m0
                ⟨hmem0, Nat.zero_le _, hwl, hscl, hwat, fun _ _ => rfl⟩
        · intro J ⟨ok_l, l, wstk_l, scr_l⟩ ml ⟨hml, hl_le, hwll, hspl, hwat_l, hlg_l⟩ ih
          rw [Blocks.get_here]
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hl_lt : l < 2 * h.cur_vars.toNat := by assumption
                have hwv0 : 2 * l < vs.watch_vec.length := by omega
                have hwv1 : 2 * l + 1 < vs.watch_vec.length := by omega
                have hbd := hwat_l.layout.bounds l hl_lt
                let off := watchOff vs.watch_vec l
                let sz := watchSize vs.watch_vec l
                have hoff_eq : off = vs.watch_vec[2 * l].toNat := by
                  unfold off watchOff; rw [List.getElem?_eq_getElem hwv0, Option.getD_some]
                have hsz_eq : sz = vs.watch_vec[2 * l + 1].toNat := by
                  unfold sz watchSize; rw [List.getElem?_eq_getElem hwv1, Option.getD_some]
                have hbd_le : off + sz ≤ h.wlen.toNat := hbd
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_join_state1 (t := .bool)
                        (α := Bool × List (BitVec 32) × List (BitVec 32))
                        (fun st => st.1)
                        (fun (all_p, wstk_n, scr_n) mn =>
                          PrioMem hp h vs.watch_vec wstk_n scr_n R mn ∧
                          wstk_n.length = h.wcap.toNat ∧ scr_n.length = h.scratch_cap.toNat ∧
                          WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar
                            vs.watch_vec wstk_n ∧
                          ∀ l2 < 2 * h.cur_vars.toNat,
                            Spec.Arena.arenaWatchLargePairs wstk_n (watchOff vs.watch_vec l2)
                              (watchSize vs.watch_vec l2) =
                              Spec.Arena.arenaWatchLargePairs wstk_l (watchOff vs.watch_vec l2)
                                (watchSize vs.watch_vec l2)) ?_ ?_
                      · intro _ ⟨all_p, wstk_n, scr_n⟩ mn ⟨hmn, hwln, hspn, hwat_n, hlg_n⟩
                        rw [Blocks.get_here]
                        dsimp only
                        sym =>
                          fsteps
                          ftactic =>
                            rw [show BitVec.ofNat 64 l + 1 = BitVec.ofNat 64 (l + 1) from
                              (BitVec.ofNat_add _ _).symm]
                            exact ih (all_p, l + 1, wstk_n, scr_n) mn (by dsimp only; omega)
                              ⟨hmn, by omega, hwln, hspn, hwat_n,
                                fun l2 hl2 => (hlg_n l2 hl2).trans (hlg_l l2 hl2)⟩
                      · intro Js hJs
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hsz_gt1 : 1 < sz := by rw [hsz_eq]; exact ‹1 < _›
                              refine wp_join_state1 (t := .bool)
                                (α := Bool × List (BitVec 32) × List (BitVec 32))
                                (fun st => st.1)
                                (fun (all_p, wstk_n, scr_n) mn =>
                                  PrioMem hp h vs.watch_vec wstk_n scr_n R mn ∧
                                  wstk_n.length = h.wcap.toNat ∧
                                  scr_n.length = h.scratch_cap.toNat ∧
                                  WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar
                                    vs.watch_vec wstk_n ∧
                                  ∀ l2 < 2 * h.cur_vars.toNat,
                                    Spec.Arena.arenaWatchLargePairs wstk_n
                                      (watchOff vs.watch_vec l2) (watchSize vs.watch_vec l2) =
                                      Spec.Arena.arenaWatchLargePairs wstk_l
                                        (watchOff vs.watch_vec l2) (watchSize vs.watch_vec l2))
                                ?_ ?_
                              · intro _ ⟨all_p, wstk_n, scr_n⟩ mn ⟨hmn, hwln, hspn, hwat_n, hlg_n⟩
                                rw [Blocks.get_here]
                                dsimp only
                                sym =>
                                  fsteps
                                  ftactic =>
                                    exact hJs (all_p, wstk_n, scr_n) mn
                                      ⟨hmn, hwln, hspn, hwat_n, hlg_n⟩
                              · intro Js1 hJs1
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hJs1 (false, wstk_l, scr_l) ml
                                        ⟨hml, hwll, hspl, hwat_l, fun _ _ => rfl⟩
                                  · ftactic =>
                                      have hsz_cap : sz ≤ h.scratch_cap.toNat := by
                                        rw [hsz_eq]; omega
                                      refine wp_while_state (ts := [i64, i64, i64])
                                        (α := Nat × Nat × Nat × List (BitVec 32) × List (BitVec 32))
                                        (fun st => (BitVec.ofNat 64 st.1,
                                          BitVec.ofNat 64 st.2.1, BitVec.ofNat 64 st.2.2.1, ()))
                                        (fun st => off + sz - st.1)
                                        (fun (p, q, ln, wstk_p, scr_p) mp =>
                                          PrioMem hp h vs.watch_vec wstk_p scr_p R mp ∧
                                          PrioPartInv F_cur h.cur_vars.toNat alen h.wcap.toNat
                                            h.scratch_cap.toNat ar wstk_l l off sz
                                            (p, q, ln, wstk_p, scr_p)) ?_ ?_
                                      · intro Jp hJp
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            have hoff_bv : BitVec.setWidth 64
                                                vs.watch_vec[2 * l] = BitVec.ofNat 64 off := by
                                              apply BitVec.eq_of_toNat_eq
                                              rw [wt_bv32_setWidth64, wt_bv64_ofNat (by omega),
                                                ← hoff_eq]
                                            rw [hoff_bv]
                                            refine hJp (off, off, 0, wstk_l, scr_l) ml ⟨hml,
                                              Nat.le_refl _, Nat.le_refl _, by omega, by simp,
                                              hwll, hspl, fun _ _ => rfl,
                                              by rw [Nat.sub_self]; exact .empty,
                                              by rw [show off + sz - off = sz by omega]
                                                 exact hwat_l.slices l hl_lt,
                                              ⟨rfl, fun _ hi => by omega⟩,
                                              by rw [Nat.sub_self]; rfl,
                                              by simp [show off + sz - off = sz by omega]
                                                 exact rfl⟩
                                      · intro Jp ⟨p, q, ln, wstk_p, scr_p⟩ mp ⟨hmp, hinv_p⟩ ihp
                                        rw [Blocks.get_here]
                                        dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hwpl := hinv_p.2.2.2.2.1
                                              have hspl_p := hinv_p.2.2.2.2.2.1
                                              have hq_ge := hinv_p.1
                                              have hq_le := hinv_p.2.1
                                              have hp_le := hinv_p.2.2.1
                                              have hsum := hinv_p.2.2.2.1
                                              have hc_lt := ‹p % 2 ^ 64 < _ + _›
                                              have hp_lt : p < off + sz := by
                                                rw [hoff_eq, hsz_eq]
                                                rw [Nat.mod_eq_of_lt
                                                  (by omega : p < 2 ^ 64)] at hc_lt
                                                exact hc_lt
                                              have hp_w : p < wstk_p.length := by omega
                                              have hq_w : q < wstk_p.length := by omega
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    refine wp_join_state (ts := [i64, i64, i64])
                                                      (α := Nat × Nat × Nat × List (BitVec 32) ×
                                                        List (BitVec 32))
                                                      (fun st => (BitVec.ofNat 64 st.1,
                                                        BitVec.ofNat 64 st.2.1,
                                                        BitVec.ofNat 64 st.2.2.1, ()))
                                                      (fun st ma =>
                                                        p < st.1 ∧
                                                        PrioMem hp h vs.watch_vec st.2.2.2.1
                                                          st.2.2.2.2 R ma ∧
                                                        PrioPartInv F_cur h.cur_vars.toNat alen
                                                          h.wcap.toNat h.scratch_cap.toNat ar
                                                          wstk_l l off sz st) ?_ ?_
                                                    · intro _ ⟨pa, qa, lna, wstk_a, scr_a⟩ ma
                                                        ⟨hgt, hma, hinva⟩
                                                      rw [Blocks.get_here]
                                                      dsimp only
                                                      sym =>
                                                        fsteps
                                                        ftactic =>
                                                          exact ihp (pa, qa, lna, wstk_a, scr_a)
                                                            ma (by dsimp only; omega) ⟨hma, hinva⟩
                                                    · intro Ja hJa
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            have hbin : (wstk_p[p]'hp_w &&&
                                                                0x80000000#32) ≠ 0#32 :=
                                                              ‹_ ≠ 0#32›
                                                            have hm_next :=
                                                              ‹(Eq (h.toBytes.At hp) ⋆ _) _›
                                                            have hpk_eq :=
                                                              ‹_ = wstk_p.set q wstk_p[p]›
                                                            rw [hpk_eq] at hm_next
                                                            rw [show BitVec.ofNat 64 p + 1 =
                                                              BitVec.ofNat 64 (p + 1) from
                                                              (BitVec.ofNat_add _ _).symm,
                                                              show BitVec.ofNat 64 q + 1 =
                                                                BitVec.ofNat 64 (q + 1) from
                                                                (BitVec.ofNat_add _ _).symm]
                                                            exact hJa (p + 1, q + 1, ln,
                                                              wstk_p.set q (wstk_p[p]'hp_w), scr_p)
                                                              _ ⟨by omega,
                                                                by simpa only [PrioMem, sep_assoc]
                                                                  using hm_next,
                                                                prio_part_step_bin hinv_p hp_lt
                                                                  hp_w hbin⟩
                                                        · ftactic =>
                                                            have hlg : (wstk_p[p]'hp_w &&&
                                                                0x80000000#32) = 0#32 :=
                                                              ‹_ = 0#32›
                                                            refine wp_join_state (ts := [i64, i64])
                                                              (α := Nat × Nat × List (BitVec 32))
                                                              (fun st => (BitVec.ofNat 64 st.1,
                                                                BitVec.ofNat 64 st.2.1, ()))
                                                              (fun st mb =>
                                                                p < st.1 ∧
                                                                PrioMem hp h vs.watch_vec wstk_p
                                                                  st.2.2 R mb ∧
                                                                PrioPartInv F_cur h.cur_vars.toNat
                                                                  alen h.wcap.toNat
                                                                  h.scratch_cap.toNat ar wstk_l l
                                                                  off sz (st.1, q, st.2.1, wstk_p,
                                                                    st.2.2)) ?_ ?_
                                                            · intro _ ⟨pb, lnb, scr_b⟩ mb
                                                                ⟨hgt, hmb, hinvb⟩
                                                              rw [Blocks.get_here]
                                                              dsimp only
                                                              sym =>
                                                                fsteps
                                                                ftactic =>
                                                                  exact hJa (pb, q, lnb, wstk_p,
                                                                    scr_b) mb ⟨hgt, hmb, hinvb⟩
                                                            · intro Jb hJb
                                                              sym =>
                                                                fsteps_nogrp
                                                                · ftactic =>
                                                                    have hstep :=
                                                                      prio_part_step_large hinv_p
                                                                        (by omega) hp_lt hsz_cap hlg
                                                                    have hp1_w := hstep.1
                                                                    have hp1_lt := hstep.2.1
                                                                    have hln1_scr := hstep.2.2.1
                                                                    have hln0_scr :
                                                                        ln < scr_p.length :=
                                                                      by omega
                                                                    sym =>
                                                                      fsteps
                                                                      ftactic =>
                                                                        have hm_next :=
                                                                          ‹(Eq (h.toBytes.At hp) ⋆
                                                                            _) _›
                                                                        have hpk1 :=
                                                                          ‹_ = scr_p.set ln
                                                                            wstk_p[p]›
                                                                        have hpk2 :=
                                                                          ‹_ = List.set _ (ln + 1)
                                                                            wstk_p[p + 1]›
                                                                        rw [hpk2, hpk1] at hm_next
                                                                        rw [show BitVec.ofNat 64 p
                                                                          + 1 + 1 = BitVec.ofNat 64
                                                                          (p + 2) from
                                                                            BitVec.eq_of_toNat_eq
                                                                              (by bv_alg)]
                                                                        rw [show BitVec.ofNat 64 ln
                                                                          + 2 = BitVec.ofNat 64
                                                                          (ln + 2) from
                                                                          (BitVec.ofNat_add _
                                                                            _).symm]
                                                                        exact hJb (p + 2, ln + 2,
                                                                          (scr_p.set ln
                                                                            (wstk_p[p]'hp_w)).set
                                                                            (ln + 1)
                                                                            (wstk_p[p + 1]'hp1_w))
                                                                          _ ⟨by omega,
                                                                            by simpa only [PrioMem,
                                                                              sep_assoc]
                                                                              using hm_next,
                                                                            hstep.2.2.2⟩
                                                                · ftactic =>
                                                                    have hge : off + sz ≤ p + 1 :=
                                                                      by
                                                                        have hnot :=
                                                                          ‹vs.watch_vec[2 * l].toNat
                                                                            + vs.watch_vec[2 * l +
                                                                              1].toNat ≤ _›
                                                                        rw [← hoff_eq, ← hsz_eq]
                                                                          at hnot
                                                                        have h1 :
                                                                            (p % 2 ^ 64 + 1) %
                                                                              2 ^ 64 = p + 1 := by
                                                                          rw [Nat.mod_eq_of_lt
                                                                            (by omega),
                                                                            Nat.mod_eq_of_lt
                                                                            (by omega)]
                                                                        omega
                                                                    exact False.elim
                                                                      (prio_part_large_bad hinv_p
                                                                        (by omega) hp_lt hlg hge)
                                          · ftactic =>
                                              have hnot :=
                                                ‹vs.watch_vec[2 * l].toNat +
                                                  vs.watch_vec[2 * l + 1].toNat ≤ p % 2 ^ 64›
                                              have hp_le := hinv_p.2.2.1
                                              have hp_eq : p = off + sz := by
                                                rw [← hoff_eq, ← hsz_eq,
                                                  Nat.mod_eq_of_lt (by omega : p < 2 ^ 64)] at hnot
                                                omega
                                              subst hp_eq
                                              have hq_ge := hinv_p.1
                                              have hq_le := hinv_p.2.1
                                              have hsum := hinv_p.2.2.2.1
                                              have hwpl := hinv_p.2.2.2.2.1
                                              have hspl_p := hinv_p.2.2.2.2.2.1
                                              have hout_p := hinv_p.2.2.2.2.2.2.1
                                              refine wp_while_state1 (t := i64)
                                                (α := Nat × List (BitVec 32))
                                                (fun st => BitVec.ofNat 64 st.1)
                                                (fun st => ln - st.1)
                                                (fun (k, wstk_k) mk =>
                                                  PrioMem hp h vs.watch_vec wstk_k scr_p R mk ∧
                                                  k ≤ ln ∧ wstk_k.length = h.wcap.toNat ∧
                                                  (∀ idx, idx < off ∨ off + sz ≤ idx →
                                                    wstk_k[idx]? = wstk_l[idx]?) ∧
                                                  (∀ idx, off ≤ idx → idx < q →
                                                    wstk_k[idx]? = wstk_p[idx]?) ∧
                                                  (∀ j < k, wstk_k[q + j]? = scr_p[j]?)) ?_ ?_
                                              · intro Jk hJk
                                                sym =>
                                                  fsteps
                                                  ftactic =>
                                                    exact hJk (0, wstk_p) mp ⟨hmp, Nat.zero_le _,
                                                      hwpl, hout_p, fun _ _ _ => rfl,
                                                      fun _ hj => by omega⟩
                                              · intro Jk ⟨k, wstk_k⟩ mk
                                                  ⟨hmk, hk_le, hwkl, hout_k, hpref_k, hcp_k⟩ ihk
                                                rw [Blocks.get_here]
                                                dsimp only
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hkc := ‹k % 2 ^ 64 < ln % 2 ^ 64›
                                                      have hk_lt : k < ln := by
                                                        rw [Nat.mod_eq_of_lt
                                                          (by omega : k < 2 ^ 64),
                                                          Nat.mod_eq_of_lt (by omega : ln < 2 ^ 64)]
                                                          at hkc
                                                        exact hkc
                                                      have hk_scr : k < scr_p.length := by omega
                                                      have hqk_w : q + k < wstk_k.length := by omega
                                                      have hm_next :=
                                                        ‹(Eq (h.toBytes.At hp) ⋆ _) _›
                                                      have hpk_eq :=
                                                        ‹_ = wstk_k.set (q + k) scr_p[k]›
                                                      rw [hpk_eq] at hm_next
                                                      rw [show BitVec.ofNat 64 k + 1 =
                                                        BitVec.ofNat 64 (k + 1) from
                                                        (BitVec.ofNat_add _ _).symm]
                                                      refine ihk (k + 1,
                                                        wstk_k.set (q + k) (scr_p[k]'hk_scr)) _
                                                        (by dsimp only; omega)
                                                        ⟨by simpa only [PrioMem, sep_assoc]
                                                          using hm_next, by omega, by simp [hwkl],
                                                          fun idx hidx => by
                                                            rw [List.getElem?_set_ne (by
                                                              rcases hidx with h1 | h2 <;> omega)]
                                                            exact hout_k idx hidx,
                                                          fun idx hi1 hi2 => by
                                                            rw [List.getElem?_set_ne (by omega)]
                                                            exact hpref_k idx hi1 hi2,
                                                          fun j hj => by
                                                            by_cases hje : j = k
                                                            · subst hje
                                                              rw [List.getElem?_set_self hqk_w,
                                                                List.getElem?_eq_getElem hk_scr]
                                                            · rw [List.getElem?_set_ne (by omega)]
                                                              exact hcp_k j (by omega)⟩
                                                  · ftactic =>
                                                      have hkc := ‹¬ k % 2 ^ 64 < ln % 2 ^ 64›
                                                      have hk_eq : k = ln := by
                                                        rw [Nat.mod_eq_of_lt
                                                          (by omega : k < 2 ^ 64),
                                                          Nat.mod_eq_of_lt (by omega : ln < 2 ^ 64)]
                                                          at hkc
                                                        omega
                                                      subst hk_eq
                                                      have hcp := prio_copy_post hl_lt hwat_l rfl
                                                        rfl hinv_p hout_k hpref_k hcp_k
                                                      exact hJs1 (ok_l, wstk_k, scr_p) mk
                                                        ⟨hmk, hwkl, hspl_p, hcp.1, hcp.2⟩
                          · ftactic =>
                              exact hJs (ok_l, wstk_l, scr_l) ml
                                ⟨hml, hwll, hspl, hwat_l, fun _ _ => rfl⟩
            · ftactic =>
                have hl_eq : l = 2 * h.cur_vars.toNat := by omega
                subst hl_eq
                have hlen' : ArrLensOk h prioBinArrs
                    ((vs.set .watch_stk wstk_l).set .scratch_buf scr_l) := by
                  have hwv_len : vs.watch_vec.length = expectedArrLen h .watch_vec := hwv
                  have hwl_len : wstk_l.length = expectedArrLen h .watch_stk := hwll
                  have hsc_len : scr_l.length = expectedArrLen h .scratch_buf := hspl
                  exact wt_arrLensOk_set (wt_arrLensOk_set hlen hwl_len) hsc_len
                exact hQ ok_l wstk_l scr_l ml hlen' hwat_l hlg_l (prioMem_to_arrSet hml)

end LeanQbe.T.Examples.Kissat.Proofs.Watch
