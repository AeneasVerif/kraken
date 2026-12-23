/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCombineProofs
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.CommRing.IntCheckProofs`: Profile B Diff, Cert & Top-Level Checker WP Proofs

Coalesces Profile B's workspace/contradiction helpers and checker WP proofs (`<= std3`):
* `crp_int_eval_diff_wp`
* `crp_int_check_cert_eq_wp` & `crp_int_check_cert_unsat_wp`
* `crp_int_check_words_wp` & `crp_int_check_wp`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.Examples.GrindCheckers.Common

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## 0. Linear-Size Combinators (`Exists`/`And`/`sep`) -/

private theorem ex14_elim {α : Type} {C : Prop}
    {P : α → α → α → α → α → α → α → α → α → α → α → α → α → (Mem 64 → Prop) → Prop}
    (h : ∃ a b c d e f g i j k l n o R, P a b c d e f g i j k l n o R)
    (cont : ∀ a b c d e f g i j k l n o R, P a b c d e f g i j k l n o R → C) : C :=
  h.elim fun a h => h.elim fun b h => h.elim fun c h => h.elim fun d h => h.elim fun e h =>
  h.elim fun f h => h.elim fun g h => h.elim fun i h => h.elim fun j h => h.elim fun k h =>
  h.elim fun l h => h.elim fun n h => h.elim fun o h => h.elim fun R hp =>
    cont a b c d e f g i j k l n o R hp

private theorem and7_elim {A1 A2 A3 A4 A5 A6 A7 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7) (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2

private theorem and8_elim {A1 A2 A3 A4 A5 A6 A7 A8 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

private theorem and11_elim {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2

private theorem and15_elim {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14 ∧ A15)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → A15 → G) :
    G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem sep_work_init_swap {W T P C R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((W ⋆ T) ⋆ (P ⋆ C ⋆ R)) m) : (W ⋆ P ⋆ (T ⋆ C ⋆ R)) m :=
  sep3_1 (sep3_2_back (sep4_2 (sep3_1_back hm)))

/-! ## 1. Workspace Slice, Init, Rejoin & Char-0 Contradiction Helpers -/

private theorem int_unit_of_wwords {wwords : BitVec 64} {wlen : Nat}
    (hwsL : wlen = wwords.toNat) (hw3072 : 3072 ≤ wlen) :
    let unit := (wwords - 2048#64) >>> (4 : Nat)
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat ≤ wlen := by
  have hle : (2048#64 : BitVec 64) ≤ wwords :=
    BitVec.le_def.mpr (hwsL ▸ Nat.le_trans (by decide : (2048#64 : BitVec 64).toNat ≤ 3072) hw3072)
  have hu : ((wwords - 2048#64) >>> (4 : Nat)).toNat = (wlen - 2048) / 16 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le hle, ← hwsL, Nat.shiftRight_eq_div_pow]
    rfl
  exact ⟨hu.symm ▸ Nat.div_le_div_right (c := 16)
      (Nat.le_sub_of_add_le' (show 2048 + 1024 ≤ wlen from hw3072)),
    hu.symm ▸ Nat.le_trans (Nat.add_le_add_left (Nat.mul_div_le (wlen - 2048) 16) 2048)
      (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_trans (by decide : 2048 ≤ 3072) hw3072)))⟩

private theorem u_off_le {a b n u : Nat} (hab : a ≤ b) (hfit : 2048 + b * u ≤ n) :
    2048 + a * u ≤ n :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right u hab) 2048) hfit

private theorem u_step1 (c u : Nat) : 2048 + c * u + u = 2048 + (c + 1) * u := by
  rw [Nat.add_assoc, ← Nat.succ_mul]

private theorem u_step4 (u : Nat) : 2048 + 9 * u + 4 * u = 2048 + 13 * u := by
  rw [Nat.add_assoc, ← Nat.add_mul]

private theorem array64_snoc_eq {w : BitVec 64} {P : Mem 64 → Prop} {a b : List (BitVec 64)}
    {n : Nat} (ha : P = array64 w a) (hl : a.length = n) :
    (P ⋆ array64 (w + BitVec.ofNat 64 (8 * n)) b) = array64 w (a ++ b) := by
  rw [ha, array64_append, hl]

private theorem array64_join12_eq (w : BitVec 64) {u : Nat}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 : List (BitVec 64)}
    (h0 : l0.length = 2048) (h1 : l1.length = 3 * u) (h2 : l2.length = u) (h3 : l3.length = u)
    (h4 : l4.length = u) (h5 : l5.length = u) (h6 : l6.length = u) (h7 : l7.length = u)
    (h8 : l8.length = 4 * u) (h9 : l9.length = u) (h10 : l10.length = u) (h11 : l11.length = u) :
    ((array64 w l0 ⋆ array64 (w + BitVec.ofNat 64 (8 * 2048)) l1 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 3 * u))) l2 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 4 * u))) l3 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 5 * u))) l4 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 6 * u))) l5 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 7 * u))) l6 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 8 * u))) l7 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 9 * u))) l8 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 13 * u))) l9 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 14 * u))) l10 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 15 * u))) l11) ⋆
     array64 (w + BitVec.ofNat 64 (8 * (2048 + 16 * u))) l12) =
    array64 w (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 ++ l12) ∧
    (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 ++ l12).length =
      2048 + 16 * u + l12.length := by
  let s1 := l0 ++ l1; let s2 := s1 ++ l2; let s3 := s2 ++ l3; let s4 := s3 ++ l4
  let s5 := s4 ++ l5; let s6 := s5 ++ l6; let s7 := s6 ++ l7; let s8 := s7 ++ l8
  let s9 := s8 ++ l9; let s10 := s9 ++ l10; let s11 := s10 ++ l11
  have e1 : s1.length = 2048 + 3 * u := by rw [List.length_append, h0, h1]
  have e2 : s2.length = 2048 + 4 * u := by rw [List.length_append, e1, h2, u_step1 3]
  have e3 : s3.length = 2048 + 5 * u := by rw [List.length_append, e2, h3, u_step1 4]
  have e4 : s4.length = 2048 + 6 * u := by rw [List.length_append, e3, h4, u_step1 5]
  have e5 : s5.length = 2048 + 7 * u := by rw [List.length_append, e4, h5, u_step1 6]
  have e6 : s6.length = 2048 + 8 * u := by rw [List.length_append, e5, h6, u_step1 7]
  have e7 : s7.length = 2048 + 9 * u := by rw [List.length_append, e6, h7, u_step1 8]
  have e8 : s8.length = 2048 + 13 * u := by rw [List.length_append, e7, h8, u_step4]
  have e9 : s9.length = 2048 + 14 * u := by rw [List.length_append, e8, h9, u_step1 13]
  have e10 : s10.length = 2048 + 15 * u := by rw [List.length_append, e9, h10, u_step1 14]
  have e11 : s11.length = 2048 + 16 * u := by rw [List.length_append, e10, h11, u_step1 15]
  exact ⟨array64_snoc_eq (b := l12) (array64_snoc_eq (b := l11) (array64_snoc_eq (b := l10)
    (array64_snoc_eq (b := l9) (array64_snoc_eq (b := l8) (array64_snoc_eq (b := l7)
      (array64_snoc_eq (b := l6) (array64_snoc_eq (b := l5) (array64_snoc_eq (b := l4)
        (array64_snoc_eq (b := l3) (array64_snoc_eq (b := l2)
          (array64_snoc_eq (P := array64 w l0) (b := l1) rfl h0) e1) e2) e3) e4) e5) e6)
      e7) e8) e9) e10) e11, by rw [List.length_append, e11]⟩

private theorem list_slice12_eq {α : Type} (l : List α) (u : Nat) :
    l.take 2048 ++ (l.drop 2048).take (3 * u) ++ (l.drop (2048 + 3 * u)).take u ++
    (l.drop (2048 + 4 * u)).take u ++ (l.drop (2048 + 5 * u)).take u ++
    (l.drop (2048 + 6 * u)).take u ++ (l.drop (2048 + 7 * u)).take u ++
    (l.drop (2048 + 8 * u)).take u ++ (l.drop (2048 + 9 * u)).take (4 * u) ++
    (l.drop (2048 + 13 * u)).take u ++ (l.drop (2048 + 14 * u)).take u ++
    (l.drop (2048 + 15 * u)).take u ++ l.drop (2048 + 16 * u) = l := by
  rw [← List.take_add, ← List.take_add, u_step1 3, ← List.take_add, u_step1 4,
    ← List.take_add, u_step1 5, ← List.take_add, u_step1 6, ← List.take_add, u_step1 7,
    ← List.take_add, u_step1 8, ← List.take_add, u_step4, ← List.take_add, u_step1 13,
    ← List.take_add, u_step1 14, ← List.take_add, u_step1 15, List.take_append_drop]

private theorem set_getD_ne {l : List (BitVec 64)} {i j : Nat} {v w : BitVec 64}
    (hne : i ≠ j) (h : l.getD j 0#64 = w) : (l.set i v).getD j 0#64 = w :=
  (bv64_getD_set_ne l i j v hne).trans h

private theorem init_state_wf {hdr pool tmon tcoef bnPool : List (BitVec 64)} {u : Nat}
    (hu64 : 64 ≤ u) (hg0 : hdr.getD 0 0#64 = 1#64) (hg1 : hdr.getD 1 0#64 = 0#64)
    (hg2 : hdr.getD 2 0#64 = 0#64) (hg3 : hdr.getD 3 0#64 = 0#64)
    (hg4 : hdr.getD 4 0#64 = 0#64) (hg7 : hdr.getD 7 0#64 = 1#64)
    (hp0 : pool.getD 0 0#64 = 0#64) :
    IntStateWf u hdr pool tmon tcoef bnPool ∧ IntIdealSound hdr pool tmon tcoef bnPool :=
  ⟨⟨by rw [hg0]; decide, by rw [hg0]; exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 3 hu64),
    hp0, by rw [hg7]; decide,
    by rw [hg7]; exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 4 hu64),
    by rw [hg1]; exact Nat.zero_le _, by rw [hg2]; decide,
    by rw [hg3]; decide, by rw [hg4]; decide,
    fun _ h => by rw [hg1] at h; exact absurd h (Nat.not_lt_zero _),
    fun _ h => by rw [hg2] at h; exact absurd h (Nat.not_lt_zero _),
    fun _ h => by rw [hg3] at h; exact absurd h (Nat.not_lt_zero _),
    fun _ h => by rw [hg4] at h; exact absurd h (Nat.not_lt_zero _)⟩,
   fun _ _ => ⟨fun _ h => by rw [hg2] at h; exact absurd h (Nat.not_lt_zero _),
     fun _ h => by rw [hg4] at h; exact absurd h (Nat.not_lt_zero _)⟩⟩

private theorem int_work_init_split {work : BitVec 64} {ws : List (BitVec 64)} {unit : Nat}
    {P C R : Mem 64 → Prop} {m : Mem 64} {G : Prop}
    (hu64 : 64 ≤ unit) (hfit : 2048 + 16 * unit ≤ ws.length) (hws58 : ws.length < 2 ^ 58)
    (hm : (array64 work ((((((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set
      4 0#64).set 7 1#64).set 2048 0#64).set (2048 + 9 * unit) 0#64) ⋆ (P ⋆ C ⋆ R)) m)
    (k : ∀ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut tail : List (BitVec 64)),
      tail.length = ws.length - (2048 + 16 * unit) →
      (IntWorkMem work unit hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆ P ⋆
        (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * unit))) tail ⋆ C ⋆ R)) m →
      IntStateWf unit hdr pool tmon tcoef bnPool → IntIdealSound hdr pool tmon tcoef bnPool →
      hdr.getD 2 0#64 = 0#64 → hdr.getD 3 0#64 = 0#64 → hdr.getD 4 0#64 = 0#64 → G) : G := by
  let pk8 := (((((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set
    4 0#64).set 7 1#64).set 2048 0#64).set (2048 + 9 * unit) 0#64
  have hpkL : pk8.length = ws.length :=
    len_set (len_set (len_set (len_set (len_set (len_set (len_set (len_set rfl)))))))
  have hfit' : 2048 + 16 * unit ≤ pk8.length := hpkL.symm ▸ hfit
  have h2048 : 2048 ≤ pk8.length := Nat.le_trans (Nat.le_add_right 2048 _) hfit'
  let hdr := pk8.take 2048; let pool := (pk8.drop 2048).take (3 * unit)
  let sl := fun c => (pk8.drop (2048 + c * unit)).take unit
  let bnPool := (pk8.drop (2048 + 9 * unit)).take (4 * unit)
  let tail := pk8.drop (2048 + 16 * unit)
  have huL : ∀ {c}, c + 1 ≤ 16 → (sl c).length = unit := fun hc =>
    Common.take_drop_len (u_step1 _ unit ▸ u_off_le hc hfit')
  have hhL : hdr.length = 2048 := List.length_take_of_le h2048
  have hpL : pool.length = 3 * unit := Common.take_drop_len (u_off_le (by decide : 3 ≤ 16) hfit')
  have hbpL : bnPool.length = 4 * unit :=
    Common.take_drop_len (u_step4 unit ▸ u_off_le (by decide : 13 ≤ 16) hfit')
  have hjoin := (array64_join12_eq work hhL hpL (huL (c := 3) (by decide))
    (huL (c := 4) (by decide)) (huL (c := 5) (by decide)) (huL (c := 6) (by decide))
    (huL (c := 7) (by decide)) (huL (c := 8) (by decide)) hbpL (huL (c := 13) (by decide))
    (huL (c := 14) (by decide)) (huL (c := 15) (by decide)) (l12 := tail)).1
  rw [← hjoin.trans (congrArg (array64 work) (list_slice12_eq pk8 unit))] at hm
  rcases sep_iff.mp hm with ⟨mw, mr, hdw, huw, hmw, hmr⟩
  rcases sep_iff.mp hmw with ⟨m1, m2, hd1, hu1, hsep, htail⟩
  have hwm : (IntWorkMem work unit hdr pool (sl 3) (sl 4) (sl 5) (sl 6) (sl 7) (sl 8) bnPool
      (sl 13) (sl 14) (sl 15) ⋆ P ⋆
      (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * unit))) tail ⋆ C ⋆ R)) m :=
    sep_work_init_swap (sep_iff.mpr ⟨mw, mr, hdw, huw, sep_iff.mpr ⟨m1, m2, hd1, hu1,
      ⟨hhL, hpL, huL (by decide), huL (by decide), huL (by decide), huL (by decide),
       huL (by decide), huL (by decide), hbpL, huL (by decide), huL (by decide), huL (by decide),
       hu64, Nat.lt_of_le_of_lt hfit hws58, hsep⟩, htail⟩, hmr⟩)
  have hget : ∀ i < 2048, hdr.getD i 0#64 = pk8.getD i 0#64 := fun i hi => by
    rw [← bv64_getElem_getD0 _ (hhL.symm ▸ hi) rfl, List.getElem_take,
      bv64_getElem_getD0 pk8 (Nat.lt_of_lt_of_le hi h2048) rfl]
  have h2048lt : 2048 < ws.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
    (Nat.lt_of_lt_of_le (by decide : 0 < 16 * 64) (Nat.mul_le_mul_left 16 hu64))) hfit
  have hlt : ∀ {i}, i < 2048 → i < ws.length := fun hi => Nat.lt_trans hi h2048lt
  have n := @set_getD_ne; have s := bv64_getD_set_self
  have g0 : hdr.getD 0 0#64 = 1#64 := (hget 0 (by decide)).trans (n (add_ne_of_lt (by decide))
    (n (by decide) (n (by decide) (n (by decide) (n (by decide) (n (by decide) (n (by decide)
      (s _ _ _ (hlt (by decide))))))))))
  have g1 : hdr.getD 1 0#64 = 0#64 := (hget 1 (by decide)).trans (n (add_ne_of_lt (by decide))
    (n (by decide) (n (by decide) (n (by decide) (n (by decide) (n (by decide)
      (s _ _ _ (set_lt (hlt (by decide))))))))))
  have g2 : hdr.getD 2 0#64 = 0#64 := (hget 2 (by decide)).trans (n (add_ne_of_lt (by decide))
    (n (by decide) (n (by decide) (n (by decide) (n (by decide)
      (s _ _ _ (set_lt (set_lt (hlt (by decide))))))))))
  have g3 : hdr.getD 3 0#64 = 0#64 := (hget 3 (by decide)).trans (n (add_ne_of_lt (by decide))
    (n (by decide) (n (by decide) (n (by decide)
      (s _ _ _ (set_lt (set_lt (set_lt (hlt (by decide))))))))))
  have g4 : hdr.getD 4 0#64 = 0#64 := (hget 4 (by decide)).trans (n (add_ne_of_lt (by decide))
    (n (by decide) (n (by decide)
      (s _ _ _ (set_lt (set_lt (set_lt (set_lt (hlt (by decide))))))))))
  have g7 : hdr.getD 7 0#64 = 1#64 := (hget 7 (by decide)).trans (n (add_ne_of_lt (by decide))
    (n (by decide) (s _ _ _ (set_lt (set_lt (set_lt (set_lt (set_lt (hlt (by decide))))))))))
  have hp0 : pool.getD 0 0#64 = 0#64 := by
    have h0lt : 0 < pool.length :=
      hpL.symm ▸ Nat.lt_of_lt_of_le (by decide : 0 < 3 * 64) (Nat.mul_le_mul_left 3 hu64)
    rw [← bv64_getElem_getD0 _ h0lt rfl, List.getElem_take, List.getElem_drop,
      bv64_getElem_getD0 pk8 (hpkL.symm ▸ h2048lt) (Nat.add_zero 2048)]
    exact n (Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide : 0 < 9 * 64)
      (Nat.mul_le_mul_left 9 hu64))))
      (s _ _ _ (set_lt (set_lt (set_lt (set_lt (set_lt (set_lt h2048lt)))))))
  have hst := init_state_wf (tmon := sl 3) (tcoef := sl 4) (bnPool := bnPool)
    hu64 g0 g1 g2 g3 g4 g7 hp0
  exact k hdr pool (sl 3) (sl 4) (sl 5) (sl 6) (sl 7) (sl 8) bnPool (sl 13) (sl 14) (sl 15) tail
    (by rw [List.length_drop, hpkL]) hwm hst.1 hst.2 g2 g3 g4

private theorem int_work_rejoin {work : BitVec 64} {unit wlen : Nat}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut tail : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (htailL : tail.length = wlen - (2048 + 16 * unit)) (hfit : 2048 + 16 * unit ≤ wlen)
    (hm : (IntWorkMem work unit hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
      (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * unit))) tail ⋆ R)) m) :
    ∃ ws' : List (BitVec 64), ws'.length = wlen ∧ (array64 work ws' ⋆ R) m := by
  rcases sep_iff.mp (sep2_1_back hm) with ⟨m1, m2, hd, hu, hm1, hmR⟩
  rcases sep_iff.mp hm1 with ⟨m1a, m1b, hd1, hu1, hwm, htail⟩
  refine and15_elim hwm fun hhL hpL htmL htcL htmpML htmpCL hixL hix2L hbpL haL hbL hoL _ _ hsep =>
    ?_
  have hj := array64_join12_eq work hhL hpL htmL htcL htmpML htmpCL hixL hix2L hbpL haL hbL hoL
    (l12 := tail)
  exact ⟨_, hj.2.trans (htailL.symm ▸ Nat.add_sub_of_le hfit),
    sep_iff.mpr ⟨m1, m2, hd, hu, hj.1 ▸ sep_iff.mpr ⟨m1a, m1b, hd1, hu1, hsep, htail⟩, hmR⟩⟩

private theorem int_cert_unsat_contradiction {unit : Nat}
    {hdr pool tmon tcoef bnPool : List (BitVec 64)}
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool)
    (hsp : hdr.getD 2 0#64 = 1#64) (hid : hdr.getD 192 0#64 = 1#64)
    (hlen : hdr.getD 128 0#64 = 1#64)
    (hp0 : pool.getD (tmon.getD (hdr.getD 64 0#64).toNat 0#64).toNat 0#64 = 0#64)
    (hc0Ne : tcoef.getD (hdr.getD 64 0#64).toNat 0#64 ≠ 1#64) :
    ∀ {α : Type} [CommRing α] [IsCharP α 0] (ctx : Context α),
      (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) → False := by
  have hb0Lt : (hdr.getD 64 0#64).toNat < (hdr.getD 1 0#64).toNat := by
    have h1 := (hwf.2.2.2.2.2.2.2.2.2.2.1 0 (by rw [hsp]; decide)).1
    rw [Nat.add_zero, Nat.add_zero, hlen] at h1; exact h1
  have hb0U : (hdr.getD 64 0#64).toNat < unit := Nat.lt_of_lt_of_le hb0Lt hwf.2.2.2.2.2.1
  have hnz := coefVal_ne_zero_of_valid (hwf.2.2.2.2.2.2.2.2.2.1 _ hb0Lt).2 hc0Ne
  intro α _ _ ctx hhyps
  have hcert0 : intStkDen ctx hdr pool tmon tcoef bnPool 0 = 0 :=
    (hideal ctx hhyps).1 0 (by rw [hsp]; decide) hid
  unfold intStkDen at hcert0
  rw [Nat.add_zero, Nat.add_zero, hlen, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (1 : Nat) = 0 + 1 from rfl,
    polySlice_succ _ _ _ _ (htmL.symm ▸ hb0U) (htcL.symm ▸ hb0U),
    polySlice_zero, List.nil_append] at hcert0
  dsimp only [polyDenB] at hcert0
  rw [AddCommMonoid.add_zero,
    bv64_getElem_getD0 tmon (htmL.symm ▸ hb0U) (Nat.add_zero _),
    bv64_getElem_getD0 tcoef (htcL.symm ▸ hb0U) (Nat.add_zero _),
    monWordsDen_unit ctx pool _ hp0, Ring.zsmul_eq_intCast_mul, Semiring.mul_one] at hcert0
  have hmod := (IsCharP.intCast_eq_zero_iff 0
    (coefVal bnPool (tcoef.getD (hdr.getD 64 0#64).toNat 0#64))).mp hcert0
  rw [Int.ofNat_zero, Int.emod_zero] at hmod
  exact hnz hmod

/-! ## 2. `crp_int_eval_diff_wp` & Certificate Checker WP Proofs -/

private theorem wp_chk_hdr_eq {Γ : Env} {Q : Post [i64]} {X : XPost} {work v : BitVec 64}
    {hdr : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} (i : Nat) (hi : i < hdr.length)
    (hm : (array64 work hdr ⋆ R) m) (hfail : Q (0#64, ()) m) {e : Expr Val Cont [i64]}
    (he : hdr.getD i 0#64 = v → wp Γ Q X e m) :
    wp Γ Q X (.let_ (op2 (.mul i64) (.imm (BitVec.ofNat 64 i)) (.imm 8#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var work) (.var p1.1)) fun p2 => .load i64 (.var p2.1) fun ld =>
      .let_ (op2 (.cmp .ne i64 .bool rfl) (.var ld) (.imm v)) fun c =>
      .jnz (.var c.1) (.ret (.imm 0#64, ())) e) m :=
  wp_mul_add (wp_load_array64 (i := i) (addr_mul8_imm work i) hi hm
    (wp_jnz_ne (fun _ => hfail) fun h => he (by rw [← bv64_getElem_getD0 hdr hi rfl]; exact h)))

private theorem wp_load_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base idx : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : idx.toNat < xs.length) (hm : (array64 base xs ⋆ R) m)
    {k : BitVec 64 → Expr Val Cont rs} (hk : wp Γ Q X (k (xs[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ (op2 (.mul i64) (.var idx) (.imm 8#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var base) (.var p1.1)) fun p2 => .load i64 (.var p2.1) k) m :=
  wp_mul_add (wp_load_array64 (addr_mul8_var base idx) hi hm hk)

private theorem wp_store_imm_lit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {work : BitVec 64} (i : Nat) (v : BitVec 64) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i < xs.length) (hm : (array64 work xs ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (array64 work (xs.set i v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (op2 (.mul i64) (.imm (BitVec.ofNat 64 i)) (.imm 8#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var work) (.var p1.1)) fun p2 =>
      .store (t := i64) (.imm v) (.var p2.1) k) m :=
  wp_mul_add (wp_store_array64 (addr_mul8_imm work i) hi hm hk)

/-- `crp_int_eval_diff` satisfies `intEvalDiffSpec`. -/
public theorem crp_int_eval_diff_wp (Γ : Env)
    (hEval : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec)
    (hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec) :
    ∀ xs m Q X, intEvalDiffSpec xs m Q X → Func.wp Γ crp_int_eval_diff_body xs m Q X :=
  fun xs mem Q X hspec =>
    ex14_elim hspec fun hdr0 pool0 tmon0 tcoef0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0 bnB0 bnO0 ps R hs =>
    and7_elim hs fun hm hpsL hps58 hsp0 hwf0 hideal0 hQ =>
    func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_eval_diff_body crp_int_eval_diff_body
      xs mem Q X rfl
      (intRpnKit.eval_diff_wp (fun s => Γ (bv64ToIntSym s)) (int_has_evalRpn hEval)
        (int_has_opAddSub hAdd) xs mem Q X
        ⟨hdr0, ⟨pool0, tmon0, tcoef0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0⟩, ps, R,
          hm, hpsL, hps58, hsp0, hwf0, (intRpnKit_ideal_iff _ _).mpr hideal0,
          fun r hdr' st' m' hm' hpost =>
            hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef st'.ix st'.ix2 st'.bnPool
              st'.bnA st'.bnB st'.bnOut m' hm' fun hr => let h := hpost hr
              ⟨h.1, (intRpnKit_ideal_iff _ _).mp h.2.1, h.2.2.1, h.2.2.2.1,
                fun {α : Type} [inst : CommRing α] ctx => h.2.2.2.2 ⟨α, inst⟩ ctx⟩⟩)

/-- `crp_int_check_cert_eq` satisfies `intCheckCertEqSpec`. -/
public theorem crp_int_check_cert_eq_wp (Γ : Env)
    (hRpn : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec)
    (hAddSub : Γ.Has "crp_int_op_addsub" intOpAddSubSpec) :
    ∀ xs m Q X, intCheckCertEqSpec xs m Q X → Func.wp Γ crp_int_check_cert_eq_body xs m Q X :=
  fun xs mem Q X hspec =>
    ex14_elim hspec fun hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0 bnB0 bnO0 cs R hs =>
    and7_elim hs fun hm hcsL hcs58 hsp0 hwf0 hideal0 hQ =>
    func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_check_cert_eq_body crp_int_check_cert_eq_body
      xs mem Q X rfl
      (intRpnKit.check_cert_eq_wp (fun s => Γ (bv64ToIntSym s)) (int_has_evalRpn hRpn)
        (int_has_opAddSub hAddSub) xs mem Q X
        ⟨hdr0, ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0⟩, cs, R,
          hm, hcsL, hcs58, hsp0, hwf0, (intRpnKit_ideal_iff _ _).mpr hideal0,
          fun r hdr' st' m' hm' hpost =>
            hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef st'.ix st'.ix2 st'.bnPool
              st'.bnA st'.bnB st'.bnOut m' hm'
              fun hr {α : Type} [inst : CommRing α] ctx hhyps => hpost hr ⟨α, inst⟩ ctx hhyps⟩)

/-- `crp_int_check_cert_unsat` satisfies `intCheckCertUnsatSpec`. -/
public theorem crp_int_check_cert_unsat_wp (Γ : Env)
    (hRpn : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec) :
    ∀ xs m Q X, intCheckCertUnsatSpec xs m Q X →
      Func.wp Γ crp_int_check_cert_unsat_body xs m Q X := by
  rintro ⟨(cert : BitVec 64), (cwords : BitVec 64), (work : BitVec 64), (unit : BitVec 64), ⟨⟩⟩
    mem Q X hspec
  refine ex14_elim hspec fun hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0 bnB0 bnO0 cs R hs =>
    and7_elim hs fun hm hcsL hcs58 _ hwf0 hideal0 hQ =>
    and8_elim (intWorkMem_split_hptc (Common.sep2_1 hm)) fun _ hp0L htm0L htc0L hbp0L _ _ _ => ?_
  dsimp only [Func.wp, crp_int_check_cert_unsat_body, op1, op2]
  refine call_step_vs hRpn (work, unit, cert, cwords, 1#64, ())
    ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0, cs, R, hm,
     Nat.le_of_eq hcsL.symm, Nat.lt_trans hcs58 (by decide), hwf0, hideal0,
     fun rC hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m1 hm1 hevalC => ?_⟩
  dsimp only
  have hfail : Q (0#64, ()) m1 :=
    hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m1 hm1
      (fun h => absurd h (by decide))
  refine wp_jnz_eq (fun _ => hfail) fun hrcNe => ?_
  obtain ⟨hwf1, hideal1, hext1, _⟩ := hevalC hrcNe
  refine and8_elim (intWorkMem_split_hptc (Common.sep2_1 hm1))
    fun hh1L hp1L htm1L htc1L hbp1L _ _ hrest => hrest.elim fun _ hr => ?_
  have hsep1 := hr.1
  refine wp_chk_hdr_eq 2 (hh1L ▸ by decide) (sep4_1 hsep1) hfail fun hsp1 => ?_
  refine wp_chk_hdr_eq 192 (hh1L ▸ by decide) (sep4_1 hsep1) hfail fun hid1 => ?_
  refine wp_chk_hdr_eq 128 (hh1L ▸ by decide) (sep4_1 hsep1) hfail fun hlen1 => ?_
  refine wp_load_imm 64 (hh1L ▸ by decide) (sep4_1 hsep1)
    (wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add ?_))))
  have h64 : 64 < hdr1.length := hh1L ▸ by decide
  have hb0Eq : hdr1[64]'h64 = hdr1.getD 64 0#64 := bv64_getElem_getD0 hdr1 h64 rfl
  have hb0LtT : (hdr1.getD 64 0#64).toNat < (hdr1.getD 1 0#64).toNat := by
    have h1 := (hwf1.2.2.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
    rw [Nat.add_zero, Nat.add_zero, hlen1] at h1; exact h1
  have hb0Lt := Nat.lt_of_lt_of_le hb0LtT hwf1.2.2.2.2.2.1
  have hb0LtM : (hdr1[64]'h64).toNat < tm1.length := by rw [hb0Eq, htm1L]; exact hb0Lt
  have hb0LtC : (hdr1[64]'h64).toNat < tc1.length := by rw [hb0Eq, htc1L]; exact hb0Lt
  refine wp_load_var hb0LtM (sep4_3 hsep1) (wp_load_var hb0LtC (sep4_4 hsep1) ?_)
  have hm0Eq : tm1[(hdr1[64]'h64).toNat]'hb0LtM = tm1.getD (hdr1.getD 64 0#64).toNat 0#64 := by
    rw [bv64_getElem_getD0 tm1 hb0LtM rfl, hb0Eq]
  have hm0Lt : (tm1[(hdr1[64]'h64).toNat]'hb0LtM).toNat < pool1.length := by
    rw [hm0Eq]; have hmV := (hwf1.2.2.2.2.2.2.2.2.2.1 (hdr1.getD 64 0#64).toNat hb0LtT).1
    exact Nat.lt_of_lt_of_le hmV.1 hmV.2.1
  refine wp_load_var hm0Lt (sep4_2 hsep1)
    (wp_jnz_ne (fun _ => hfail) fun hcP0 => wp_jnz_ne (fun hcC0 => ?_) (fun _ => hfail))
  have hp0Eq : pool1.getD (tm1.getD (hdr1.getD 64 0#64).toNat 0#64).toNat 0#64 = 0#64 := by
    rw [← hm0Eq, ← bv64_getElem_getD0 pool1 hm0Lt rfl]; exact hcP0
  have hc0Ne : tc1.getD (hdr1.getD 64 0#64).toNat 0#64 ≠ 1#64 := by
    rw [← hb0Eq, ← bv64_getElem_getD0 tc1 hb0LtC rfl]; exact hcC0
  refine hQ 1#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m1 hm1
    fun _ α _ _ ctx hhyps0 =>
      int_cert_unsat_contradiction htm1L htc1L hwf1 hideal1 hsp1 hid1 hlen1 hp0Eq hc0Ne ctx
        fun h hh => by
          rw [hext1.2.2.2.2.2.2.2.1] at hh
          rw [intExtends_hypDen hwf0 hp0L hp1L htm0L htm1L htc0L htc1L hbp0L hbp1L
            hext1 hwf1 hh ctx]
          exact hhyps0 h hh

/-! ## 3. `crp_int_check_words_wp` & `crp_int_check_wp` -/

private theorem int_has_loadHyps {Γ : Env} (h : Γ.Has "crp_int_load_hyps" intLoadHypsSpec) :
    Γ.Has "crp_int_load_hyps" intRpnKit.loadHypsSpec :=
  fun xs m Q X hs => hs.elim fun hdr hs => hs.elim fun st hs => hs.elim fun ps hs =>
    hs.elim fun R hs => and11_elim hs fun hm h1 h2 h3 h4 h5 h6 h7 hwf hideal hQ =>
    h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
      st.bnPool, st.bnA, st.bnB, st.bnOut, ps, R, hm, h1, h2, h3, h4, h5, h6, h7, hwf,
      (intRpnKit_ideal_iff hdr st).mp hideal,
      fun pos hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
        hQ pos hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm'
          fun hpos => let h := hp hpos
          ⟨h.1, h.2.1, (intRpnKit_ideal_iff _ _).mpr h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
            h.2.2.2.2.2.1, fun ⟨α, inst⟩ ctx => @h.2.2.2.2.2.2 α inst ctx⟩⟩

private theorem int_has_evalDiff {Γ : Env} (h : Γ.Has "crp_int_eval_diff" intEvalDiffSpec) :
    Γ.Has "crp_int_eval_diff" intRpnKit.evalDiffSpec :=
  fun xs m Q X hs => hs.elim fun hdr hs => hs.elim fun st hs => hs.elim fun ps hs =>
    hs.elim fun R hs => and7_elim hs fun hm h1 h2 h3 hwf hideal hQ =>
    h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
      st.bnPool, st.bnA, st.bnB, st.bnOut, ps, R, hm, h1, h2, h3, hwf,
      (intRpnKit_ideal_iff hdr st).mp hideal,
      fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
        hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm'
          fun hr => let h := hp hr
          ⟨h.1, (intRpnKit_ideal_iff _ _).mpr h.2.1, h.2.2.1, h.2.2.2.1,
            fun ⟨α, inst⟩ ctx => @h.2.2.2.2 α inst ctx⟩⟩

private theorem int_has_checkCertEq {Γ : Env}
    (h : Γ.Has "crp_int_check_cert_eq" intCheckCertEqSpec) :
    Γ.Has "crp_int_check_cert_eq" intRpnKit.checkCertEqSpec :=
  fun xs m Q X hs => hs.elim fun hdr hs => hs.elim fun st hs => hs.elim fun cs hs =>
    hs.elim fun R hs => and7_elim hs fun hm h1 h2 h3 hwf hideal hQ =>
    h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
      st.bnPool, st.bnA, st.bnB, st.bnOut, cs, R, hm, h1, h2, h3, hwf,
      (intRpnKit_ideal_iff hdr st).mp hideal,
      fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
        hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm'
          fun hr ⟨α, inst⟩ ctx => @hp hr α inst ctx⟩

private theorem int_has_checkCertUnsat {Γ : Env}
    (h : Γ.Has "crp_int_check_cert_unsat" intCheckCertUnsatSpec) :
    Γ.Has "crp_int_check_cert_unsat"
      (intRpnKit.checkCertUnsatSpec fun hdr st =>
        ∀ {α : Type} [CommRing α] [IsCharP α 0] (ctx : Context α),
          (∀ j < (hdr.getD 3 0#64).toNat,
            intHypDen ctx hdr st.pool st.tmon st.tcoef st.bnPool j = 0) → False) :=
  fun xs m Q X hs => hs.elim fun hdr hs => hs.elim fun st hs => hs.elim fun cs hs =>
    hs.elim fun R hs => and7_elim hs fun hm h1 h2 h3 hwf hideal hQ =>
    h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
      st.bnPool, st.bnA, st.bnB, st.bnOut, cs, R, hm, h1, h2, h3, hwf,
      (intRpnKit_ideal_iff hdr st).mp hideal,
      fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
        hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' hp⟩

private theorem int_addr_bnPool_init {work u : BitVec 64} {wlen : Nat}
    (h9lt : 2048 + 9 * u.toNat < wlen) (hws58 : wlen < 2 ^ 58) :
    work + (2048#64 + 9#64 * u) * 8#64 = work + BitVec.ofNat 64 (8 * (2048 + 9 * u.toNat)) := by
  have hlt64 : 2048 + 9 * u.toNat < 2 ^ 64 := Nat.lt_trans h9lt (Nat.lt_trans hws58 (by decide))
  refine Common.addr_mul8 work _ _ ?_
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (2048#64 : BitVec 64).toNat = 2048 from rfl,
    show (9#64 : BitVec 64).toNat = 9 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ 2048) hlt64), Nat.mod_eq_of_lt hlt64]

public theorem crp_int_check_words_wp (Γ : Env)
    (hHyps : Γ.Has "crp_int_load_hyps" intLoadHypsSpec)
    (hDiff : Γ.Has "crp_int_eval_diff" intEvalDiffSpec)
    (hCertEq : Γ.Has "crp_int_check_cert_eq" intCheckCertEqSpec)
    (hCertUnsat : Γ.Has "crp_int_check_cert_unsat" intCheckCertUnsatSpec) :
    ∀ xs m Q X, intCheckWordsSpec xs m Q X → Func.wp Γ crp_int_check_words_body xs m Q X := by
  rintro ⟨(prob : BitVec 64), (pwords : BitVec 64), (cert : BitVec 64), (cwords : BitVec 64),
      (work : BitVec 64), (wwords : BitVec 64), ⟨⟩⟩ mem Q X hspec
  refine hspec.elim fun ps h => h.elim fun cs h => h.elim fun ws h => h.elim fun R hs =>
    and8_elim hs fun hm hpsL hcsL hwsL hps58 hcs58 hws58 hQ => ?_
  have hfail0 : Q (0#64, ()) mem := hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
  dsimp only [Func.wp, crp_int_check_words_body, op1, op2]
  refine wp_jnz_ult (fun _ => hfail0) fun hcP => wp_jnz_ult (fun _ => hfail0) fun hcW => ?_
  have hp2 : 2 ≤ ps.length := hpsL.symm ▸ hcP; have hw3072 : 3072 ≤ ws.length := hwsL.symm ▸ hcW
  let u := (wwords - 2048#64) >>> (4 : Nat)
  have hunit := int_unit_of_wwords hwsL hw3072
  have hp0lt := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp2
  have hp1lt := Nat.lt_of_lt_of_le (by decide : 1 < 2) hp2
  have h2048lt := Nat.lt_of_lt_of_le (by decide : 2048 < 3072) hw3072
  have hlt : ∀ {i}, i < 2048 → i < ws.length := fun hi => Nat.lt_trans hi h2048lt
  have h9lt : 2048 + 9 * u.toNat < ws.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (by decide : 9 ≤ 15)) (Nat.mul_lt_mul_of_pos_right (by decide)
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hunit.1))) 2048) hunit.2
  refine wp_step_sub_i64 (wp_step_lshr_i64 (wp_load_imm 0 hp0lt (sep3_1 hm)
    (wp_step_and_i64 (wp_jnz_ne (fun _ => hfail0) fun _ =>
      wp_step_lshr_i64 (wp_load_imm 1 hp1lt (sep3_1 hm) (wp_step_and_i64
        (wp_store_imm_lit 0 1#64 (hlt (by decide)) (sep3_3 hm) fun _ h1 =>
        wp_store_imm_lit 1 0#64 (set_lt (hlt (by decide))) h1 fun _ h2 =>
        wp_store_imm_lit 2 0#64 (set_lt (set_lt (hlt (by decide)))) h2 fun _ h3 =>
        wp_store_imm_lit 3 0#64 (set_lt (set_lt (set_lt (hlt (by decide))))) h3 fun _ h4 =>
        wp_store_imm_lit 4 0#64 (set_lt (set_lt (set_lt (set_lt (hlt (by decide)))))) h4 fun _ h5 =>
        wp_store_imm_lit 7 1#64 (set_lt (set_lt (set_lt (set_lt (set_lt (hlt (by decide))))))) h5
          fun _ h6 =>
        wp_store_imm_lit 2048 0#64 (set_lt (set_lt (set_lt (set_lt (set_lt (set_lt h2048lt)))))) h6
          fun _ h7 => wp_step_mul_i64 (wp_step_add_i64 (wp_mul_add (wp_store_array64
            (int_addr_bnPool_init h9lt hws58)
            (set_lt (set_lt (set_lt (set_lt (set_lt (set_lt (set_lt h9lt))))))) h7
            fun m8 hm8 => ?_))))))))))
  dsimp only [Arg.val] at hm8 ⊢
  rw [bv64_getElem_getD0 ps hp0lt rfl, bv64_getElem_getD0 ps hp1lt rfl]
  have hfail1 : Q (0#64, ()) m8 :=
    hQ 0#64 _ m8 (len_set (len_set (len_set (len_set (len_set (len_set (len_set (len_set rfl))))))))
      (sep3_3_back hm8) (fun h => absurd h (by decide))
  refine int_work_init_split hunit.1 hunit.2 hws58 hm8
    fun hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0 bnB0 bnO0 tail
      htailL hwm0 hwf0 hideal0 hsp0 hnh0 hns0 => ?_
  have hideal0' : intRpnKit.IdealSound hdr0
      ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0⟩ :=
    (intRpnKit_ideal_iff _ _).mpr hideal0
  have hrej : ∀ hdr' st' R' m',
      (intRpnKit.WorkMem work u.toNat hdr' st' ⋆
        (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * u.toNat))) tail ⋆ R')) m' →
      ∃ ws', ws'.length = ws.length ∧ (array64 work ws' ⋆ R') m' :=
    fun _ _ _ _ hm' => int_work_rejoin htailL hunit.2 hm'
  refine wp_jnz_eq (fun hm0 => wp_jnz_ne (fun _ => hfail1) fun hn2 =>
      intRpnKit.check_words_mode0_wp (IntProbValid ps) "crp_int_eval_diff" Γ
        (int_has_evalDiff hDiff) prob pwords cert work u ps cs ws.length hdr0 _ _ R m8 Q X
        hpsL hps58 hsp0 hwf0 hideal0' hwm0 hrej (fun h => ⟨hp2, Or.inl ⟨congrArg BitVec.toNat hm0,
          congrArg BitVec.toNat hn2, fun {α : Type} [inst : CommRing α] ctx => h ⟨α, inst⟩ ctx⟩⟩)
        hQ)
    fun _ => wp_jnz_eq (fun hm1 => wp_jnz_ult (fun _ => hfail1) fun hge2 =>
      wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail1) fun hle256 =>
        have hmEq : ((ps.getD 1 0#64 &&& 0xFFFFFFFF#64) - 2#64).toNat =
            (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat - 2 :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge2)
        intRpnKit.check_words_mode1_wp (IntProbValid ps) "crp_int_load_hyps" "crp_int_eval_diff"
          "crp_int_check_cert_eq" Γ (int_has_loadHyps hHyps) (int_has_evalDiff hDiff)
          (int_has_checkCertEq hCertEq) prob pwords cert cwords work u
          ((ps.getD 1 0#64 &&& 0xFFFFFFFF#64) - 2#64) ps cs ws.length hdr0 _ _ R m8 Q X hpsL hps58
          hp2 hcsL hcs58 hle256 hsp0 hnh0 hns0 hwf0 hideal0' hwm0 hrej
          (fun h => ⟨hp2, Or.inr (Or.inl ⟨congrArg BitVec.toNat hm1, hge2,
            fun {α : Type} [inst : CommRing α] ctx hhyps => by
              have h' := h ⟨α, inst⟩ ctx (by rw [hmEq]; exact hhyps)
              rw [hmEq] at h'; exact h'⟩)⟩) hQ))
    fun _ => wp_jnz_eq (fun hm2 => wp_jnz_ugt (fun _ => hfail1) fun hle256 =>
      intRpnKit.check_words_mode2_wp (IntProbValid ps) _ "crp_int_load_hyps"
        "crp_int_check_cert_unsat" Γ (int_has_loadHyps hHyps) (int_has_checkCertUnsat hCertUnsat)
        prob pwords cert cwords work u (ps.getD 1 0#64 &&& 0xFFFFFFFF#64) ps cs ws.length hdr0 _ _
        R m8 Q X hpsL hps58 hp2 hcsL hcs58 hle256 hsp0 hnh0 hns0 hwf0 hideal0' hwm0 hrej
        (fun _ _ hnhH hhypsDen hunsat => ⟨hp2, Or.inr (Or.inr ⟨congrArg BitVec.toNat hm2,
          fun {α : Type} [inst : CommRing α] [IsCharP α 0] ctx hhypsIn =>
            hunsat ctx fun h hh => hhypsDen ⟨α, inst⟩ ctx hhypsIn h (hnhH ▸ hh)⟩)⟩) hQ)
      (fun _ => hfail1)

/-- `crp_int_check` satisfies `intCheckSpec`. -/
public theorem crp_int_check_wp (Γ : Env)
    (hWords : Γ.Has "crp_int_check_words" intCheckWordsSpec) :
    ∀ xs m Q X, intCheckSpec xs m Q X → Func.wp Γ crp_int_check_body xs m Q X :=
  fun xs m Q X hspec =>
    func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_check_body crp_int_check_body xs m Q X rfl
      (crp_check_kit_wp IntProbValid (fun s => Γ (bv64ToIntSym s)) hWords xs m Q X hspec)

end LeanQbe.T.Examples.GrindCheckers.CommRing
