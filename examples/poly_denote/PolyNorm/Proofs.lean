module

public import PolyNorm.Program
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `PolyNorm.Proofs`: the C0 normalizer satisfies its contracts
-/

set_option autoImplicit false
set_option framecalc.check true

namespace PolyNorm

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 PolyDenote
open scoped LeanQbe.T.FC

/-! ## Word indices

`fsteps` leaves the index of the word `p[2 * j]` or `p[2 * j + 1]` as the byte offset divided by
8, in one of two spellings. These lemmas turn a load into `getD` at `2 * j` or `2 * j + 1`. -/

private theorem idx_even (j : Nat) (h : j < 2 ^ 60) :
    2 % 2 ^ 64 * j % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * j := by
  omega

private theorem idx_odd (j : Nat) (h : j < 2 ^ 60) :
    (2 % 2 ^ 64 * j + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * j + 1 := by
  omega

private theorem idxB_even (j : BitVec 64) (h : j.toNat < 2 ^ 60) :
    (2#64 * j * 8#64).toNat / 8 = 2 * j.toNat := by
  bv_omega

private theorem idxB_odd (j : BitVec 64) (h : j.toNat < 2 ^ 60) :
    ((2#64 * j + 1#64) * 8#64).toNat / 8 = 2 * j.toNat + 1 := by
  bv_omega

private theorem getElem_eq_getD {α : Type} (ws : List α) (d : α) {e i : Nat}
    (h : e < ws.length) (he : e = i) : ws[e] = ws.getD i d := by
  subst he; simp [List.getD_eq_getElem?_getD, h]

private theorem getElem_getD0 (l : List (BitVec 64)) (i : Nat) (h : i < l.length) :
    l[i] = l.getD i 0#64 :=
  getElem_eq_getD l _ h rfl

/-- `poly_find` satisfies `findSpec`. -/
public theorem poly_find_wp (Γ : Env) :
    ∀ xs m Q X, findSpec xs m Q X → Func.wp Γ poly_find_body xs m Q X := by
  rintro ⟨tab, m, mon, ⟨⟩⟩ mem Q X ⟨ws, R, hm, hlen, hfit, hQ⟩
  unfold Func.wp poly_find_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) ml => ml = mem ∧ j.toNat ≤ m.toNat)
        (fun (j, ()) _ => m.toNat - j.toNat) (fun J hJ => ?_) (fun J (j, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _⟩
      · rcases hi with ⟨rfl, hle⟩
        sym =>
          fsteps
          · tactic => exact hle
          · tactic =>
              intro hlt
              exact (getElem_eq_getD ws 0#64 _ (idx_even _ (by omega))).symm.trans hc
          · tactic => bv_omega
          · tactic => exact ⟨rfl, by bv_omega⟩
          · tactic => exact Nat.le_refl _
          · tactic => intro h; exact absurd h (Nat.lt_irrefl _)

/-- `poly_accum` satisfies `accumSpec`. -/
public theorem poly_accum_wp (Γ : Env) (hFind : Γ.Has "poly_find" findSpec) :
    ∀ xs m Q X, accumSpec xs m Q X → Func.wp Γ poly_accum_body xs m Q X := by
  rintro ⟨inp, n, tab, m, neg, ⟨⟩⟩ mem Q X ⟨xs, ws, R, hm, hxl, hcap, hfit, hneg, hQ⟩
  obtain ⟨A, hAl, rfl⟩ := exists_flat xs n.toNat hxl
  obtain ⟨T, hTl, hT⟩ := exists_flat (ws.take (2 * m.toNat)) m.toNat
    (by rw [List.length_take]; omega)
  have htake : ws.take (2 * m.toNat) = flat T := hT.symm
  unfold Func.wp poly_accum_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (m', i, ()) ml => ∃ (ws' : List (BitVec 64)) (T' : List Rec),
          ws'.length = ws.length ∧ i.toNat ≤ n.toNat ∧ T'.length = m'.toNat ∧
          m'.toNat ≤ m.toNat + i.toNat ∧ ws'.take (2 * m'.toNat) = flat T' ∧
          (∀ q, (toLC T').coeff q =
            (toLC T).coeff q + sgn neg * (toLC (A.take i.toNat)).coeff q) ∧
          (array64 inp (flat A) ⋆ array64 tab ws' ⋆ R) ml)
        (fun (_, i, ()) _ => n.toNat - i.toNat) (fun J hJ => ?_)
        (fun J (m', i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨ws, T, rfl, Nat.zero_le _, hTl, Nat.le_add_right _ _, htake,
              fun q => by simp [toLC, LC.coeff], hm⟩
      · rcases hi with ⟨ws', T', hwl, hin, hTl', hmle, htake', hco, hml⟩
        have hfl : (flat A).length = 2 * n.toNat := by rw [flat_length, hAl]
        sym =>
          fsteps
          · tactic => exact hQ _ ws' ml hwl hml (fun h => absurd rfl h)
          · fcall hFind
            fsteps
            · tactic => exact hQ _ ws' ml hwl hml (fun h => absurd rfl h)
            · tactic => bv_omega
            · tactic =>
                rename_i hlt hmin j hjle hjm hjlt mm pk hpkeq hpk hmem
                have hi60 : i.toNat < 2 ^ 60 := by omega
                have hj60 : j.toNat < 2 ^ 60 := by omega
                have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                simp only [idx_odd _ hi60, idx_odd _ hj60, idxB_even _ hi60, idxB_odd _ hi60,
                  idxB_odd _ hj60, getElem_getD0, flat_getD_even, flat_getD_odd]
                  at hmin hjm hc hpkeq
                obtain ⟨T'', hl'', htk'', hco''⟩ := accum_step_set hneg (by omega) hjlt hTl'
                  htake' hco (hjm hjlt) hmin (msb_false_of_shr63 _ hc)
                refine ⟨pk, T'', by omega, by omega, hl'', by omega, ?_, ?_, by framecalc⟩
                · rw [hpkeq]; exact htk''
                · rw [hi1]; exact hco''
            · tactic => bv_omega
            · tactic =>
                rename_i hlt hmin j hjle hjm mm1 pk1 hpk1eq hpk1 hmem1 mm pk hpkeq hpk hmem
                have hi60 : i.toNat < 2 ^ 60 := by omega
                have hm60 : m'.toNat < 2 ^ 60 := by omega
                have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                have hm1 : (m' + 1).toNat = m'.toNat + 1 := by bv_omega
                simp only [idx_odd _ hi60, idxB_even _ hi60, idxB_odd _ hi60, idxB_even _ hm60,
                  idxB_odd _ hm60, getElem_getD0, flat_getD_even, flat_getD_odd]
                  at hmin hpk1eq hpkeq
                obtain ⟨T'', hl'', htk'', hco''⟩ := accum_step_push (m' := m'.toNat) hneg
                  (show i.toNat < A.length by omega) hTl' htake' hco hmin (by omega)
                refine ⟨pk, T'', by omega, by omega, by omega, by omega, ?_, ?_, by framecalc⟩
                · rw [hm1, hpkeq, hpk1eq]; exact htk''
                · rw [hi1]; exact hco''
          · tactic =>
              exact hQ m' ws' ml hwl hml fun _ => ⟨by omega, fun q => by
                rw [recsW_of_take htake', recsW_of_take htake, recsW_flat A _ hAl, hco q,
                  List.take_of_length_le (by omega)]⟩

/-- `poly_compact` satisfies `compactSpec`. -/
public theorem poly_compact_wp (Γ : Env) :
    ∀ xs m Q X, compactSpec xs m Q X → Func.wp Γ poly_compact_body xs m Q X := by
  rintro ⟨tab, m, out, ⟨⟩⟩ mem Q X ⟨ws, os, R, hm, hwl, hcap, hfit, hfito, hQ⟩
  obtain ⟨T, hTl, hT⟩ := exists_flat (ws.take (2 * m.toNat)) m.toNat
    (by rw [List.length_take]; omega)
  have htake : ws.take (2 * m.toNat) = flat T := hT.symm
  unfold Func.wp poly_compact_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (w, j, ()) ml => ∃ (os' : List (BitVec 64)) (O : List Rec),
          os'.length = os.length ∧ j.toNat ≤ m.toNat ∧ O.length = w.toNat ∧
          w.toNat ≤ j.toNat ∧ os'.take (2 * w.toNat) = flat O ∧
          (∀ q, (toLC O).coeff q = (toLC (T.take j.toNat)).coeff q) ∧
          (array64 tab ws ⋆ array64 out os' ⋆ R) ml)
        (fun (_, j, ()) _ => m.toNat - j.toNat) (fun J hJ => ?_)
        (fun J (w, j, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨os, [], rfl, Nat.zero_le _, rfl, Nat.le_refl _, rfl, fun _ => rfl, hm⟩
      · rcases hi with ⟨os', O, hol, hjm, hOl, hwj, hotake, hco, hml⟩
        sym =>
          fsteps
          · tactic => bv_omega
          · tactic =>
              rename_i hjlt mm1 pk1 hpk1eq hpk1 hmem1 mm pk hpkeq hpk hmem
              have hj60 : j.toNat < 2 ^ 60 := by omega
              have hw60 : w.toNat < 2 ^ 60 := by omega
              have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
              have hw1 : (w + 1).toNat = w.toNat + 1 := by bv_omega
              simp only [idxB_even _ hj60, idxB_odd _ hj60, idxB_even _ hw60, idxB_odd _ hw60,
                getElem_getD0] at hpk1eq hpkeq
              obtain ⟨O', hl', htk', hco'⟩ := compact_step_copy (m := m.toNat) hjlt hTl htake
                hOl hotake hco (by omega)
              refine ⟨pk, O', by omega, by omega, by omega, by omega, ?_, ?_, by framecalc⟩
              · rw [hw1, hpkeq, hpk1eq]; exact htk'
              · rw [hj1]; exact hco'
          · tactic => bv_omega
          · tactic =>
              rename_i hjlt
              have hj60 : j.toNat < 2 ^ 60 := by omega
              have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
              simp only [idx_odd _ hj60, getElem_getD0] at hc
              refine ⟨os', O, hol, by omega, hOl, by omega, hotake, ?_, hml⟩
              rw [hj1]
              exact compact_step_skip (m := m.toNat) hjlt hTl htake hc hco
          · tactic =>
              exact hQ w os' ml hol hml (by omega) fun q => by
                rw [recsW_of_take hotake, recsW_of_take htake, hco q,
                  List.take_of_length_le (by omega)]

/-- `poly_norm_words` satisfies `normWordsSpec`. -/
public theorem poly_norm_words_wp (Γ : Env) (hAccum : Γ.Has "poly_accum" accumSpec)
    (hCompact : Γ.Has "poly_compact" compactSpec) :
    ∀ xs m Q X, normWordsSpec xs m Q X → Func.wp Γ poly_norm_words_body xs m Q X := by
  rintro ⟨a, na, b, nb, tab, tcap, out, ocap, ⟨⟩⟩ mem Q X
    ⟨xs, ys, ts, os, R, hm, hxl, hyl, htl, hol, hna, hnb, htc, hoc, hQ⟩
  unfold Func.wp poly_norm_words_body
  sym =>
    fsteps
    · tactic => exact hQ _ ts os mem rfl rfl hm (fun h => absurd rfl h)
    · tactic => exact hQ _ ts os mem rfl rfl hm (fun h => absurd rfl h)
    · fcall hAccum
      rename_i r1 ts1 mem1 hts1 hr1
      fsteps
      · tactic => exact hQ _ ts1 os mem1 hts1 rfl (by framecalc) (fun h => absurd rfl h)
      · ftactic => have hr1' := hr1 hc
        fcall hAccum
        rename_i r2 ts2 mem2 hts2 hr2
        fsteps
        · tactic =>
            exact hQ _ ts2 os mem2 (hts2.trans hts1) rfl (by framecalc) (fun h => absurd rfl h)
        · ftactic => have hr2' := hr2 hc
          fcall hCompact
          rename_i w os' mem3 hos' hw hco
          fsteps
          tactic =>
            have hr1' := hr1 (by assumption)
            have hr2' := hr2 (by assumption)
            refine hQ w ts2 os' mem3 (hts2.trans hts1) hos' (by framecalc) fun _ => ⟨?_, ?_⟩
            · have h1 : r1.toNat ≤ na.toNat := by simpa using hr1'.1
              have := hr2'.1
              omega
            · intro q
              rw [hco q, hr2'.2 q, hr1'.2 q]
              simp [sgn, recsW, unflat, toLC, LC.coeff]
              omega

/-- `poly_norm` satisfies `normSpec`. -/
public theorem poly_norm_wp (Γ : Env) (hWords : Γ.Has "poly_norm_words" normWordsSpec) :
    ∀ xs m Q X, normSpec xs m Q X → Func.wp Γ poly_norm_body xs m Q X := by
  rintro ⟨a, alen, b, blen, work, worklen, ⟨⟩⟩ mem Q X
    ⟨ab, bb, wb, R, hm, hal, hbl, hwl, hab, hbb, hwb, hQ⟩
  -- The work buffer is two halves: the output, then the table.
  rw [bytes_split_at work wb (wb.length / 2) (by omega) (by omega)] at hm
  have herr : Q (18446744073709551615#64, ()) mem :=
    hQ _ (wb.take (wb.length / 2))
      (bytes a ab ⋆ bytes b bb ⋆
        bytes (work + BitVec.ofNat 64 (wb.length / 2)) (wb.drop (wb.length / 2)) ⋆ R) mem
      (by rw [List.length_take]; omega) (by framecalc) (fun h => absurd rfl h)
  have key : alen &&& 15 = 0 → blen &&& 15 = 0 → worklen &&& 31 = 0 →
      ∃ xs ys ts os : List (BitVec 64),
        (array64 a xs ⋆ array64 b ys ⋆
          array64 (work + 2 * (worklen >>> (5 : BitVec 64)) * 8) ts ⋆ array64 work os ⋆ R) mem ∧
        bytes64 xs = ab ∧ bytes64 ys = bb ∧ os.length = wb.length / 16 ∧
        xs.length = 2 * (alen >>> (4 : BitVec 64)).toNat ∧
        ys.length = 2 * (blen >>> (4 : BitVec 64)).toNat ∧
        ts.length = 2 * (worklen >>> (5 : BitVec 64)).toNat ∧
        os.length = 2 * (worklen >>> (5 : BitVec 64)).toNat ∧
        (alen >>> (4 : BitVec 64)).toNat < 2 ^ 58 ∧ (blen >>> (4 : BitVec 64)).toNat < 2 ^ 58 ∧
        (worklen >>> (5 : BitVec 64)).toNat < 2 ^ 59 := by
    intro ha hb hw
    have ha16 := toNat_mod16_of_and15 _ ha
    have hb16 := toNat_mod16_of_and15 _ hb
    have hw32 := toNat_mod32_of_and31 _ hw
    have hc5 := toNat_shr5 worklen
    obtain ⟨xs, hxs, hxb⟩ := exists_words (ab.length / 8) ab (by omega)
    obtain ⟨ys, hys, hyb⟩ := exists_words (bb.length / 8) bb (by omega)
    obtain ⟨os, hos, hob⟩ := exists_words (wb.length / 16) (wb.take (wb.length / 2))
      (by rw [List.length_take]; omega)
    obtain ⟨ts, hts, htb⟩ := exists_words (wb.length / 16) (wb.drop (wb.length / 2))
      (by rw [List.length_drop]; omega)
    have hptr : work + BitVec.ofNat 64 (wb.length / 2) =
        work + 2 * (worklen >>> (5 : BitVec 64)) * 8 := by
      congr 1
      generalize worklen >>> (5 : BitVec 64) = c at hc5
      bv_omega
    refine ⟨xs, ys, ts, os, ?_, hxb, hyb, hos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [array64_eq_bytes a xs (by omega), array64_eq_bytes b ys (by omega),
        array64_eq_bytes _ ts (by omega), array64_eq_bytes work os (by omega),
        hxb, hyb, htb, hob, ← hptr]
      framecalc
    all_goals (first | (rw [toNat_shr4]; omega) | omega)
  unfold Func.wp poly_norm_body
  sym =>
    fsteps
    · tactic => exact herr
    · tactic => exact herr
    · tactic => exact herr
    · ftactic =>
        obtain ⟨xs, ys, ts, os, hm', hxb, hyb, hosl, e1, e2, e3, e4, b1, b2, b3⟩ :=
          key ‹_› ‹_› hc
      fcall hWords using
        ‹(array64 a _ ⋆ array64 b _ ⋆ array64 _ _ ⋆ array64 work _ ⋆ R) mem›
      fsteps
      tactic =>
        rename_i r ts' os' mem' hts' hos' hr
        have hna : (alen >>> (4 : BitVec 64)).toNat = ab.length / 16 := by rw [toNat_shr4, hal]
        have hnb : (blen >>> (4 : BitVec 64)).toNat = bb.length / 16 := by rw [toNat_shr4, hbl]
        have hxl : ab.length = 8 * xs.length := by rw [← hxb, bytes64_length]
        have hyl : bb.length = 8 * ys.length := by rw [← hyb, bytes64_length]
        have hw32 := toNat_mod32_of_and31 _ hc
        have hm2 := hm
        rw [array64_eq_bytes work os' (by omega)] at hm2
        refine hQ r (bytes64 os')
          (array64 a xs ⋆ array64 b ys ⋆
            array64 (work + 2 * (worklen >>> (5 : BitVec 64)) * 8) ts' ⋆ R) mem'
          (by rw [bytes64_length, hos']; omega) (by framecalc) fun hne => ?_
        obtain ⟨hle, hpe⟩ := hr hne
        have h1 : lcB ab (ab.length / 16) =
            toLC (recsW xs (alen >>> (4 : BitVec 64)).toNat) := by
          rw [← hna, ← hxb]; exact lcB_bytes64 xs _ (by omega)
        have h2 : lcB bb (bb.length / 16) =
            toLC (recsW ys (blen >>> (4 : BitVec 64)).toNat) := by
          rw [← hnb, ← hyb]; exact lcB_bytes64 ys _ (by omega)
        refine ⟨by rw [bytes64_length]; omega, ?_⟩
        rw [lcB_bytes64 os' _ (by omega), h1, h2]
        exact hpe

end PolyNorm
