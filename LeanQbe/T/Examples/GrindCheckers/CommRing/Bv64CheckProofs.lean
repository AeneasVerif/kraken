/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64EvalProofs
import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnEvalStepKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.FlatLemmas

/-!
# `GrindCheckers.CommRing.Bv64CheckProofs`: Profile A Top-Level Checker WP & `ModuleOk`

Proves (`<= std3`):
* `crp_bv64_check_wp`.
* `crpBv64Env` and `crpBv64_moduleOk : ModuleOk crpBv64Env crpBv64Module`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 0. Linear-Size Combinators (`Exists`/`And`/`List.mem`/`sep`) -/

private theorem ex10_elim {α : Type} {C : Prop}
    {P : α → α → α → α → α → α → α → α → α → (Mem 64 → Prop) → Prop}
    (h : ∃ a b c d e f g i j R, P a b c d e f g i j R)
    (k : ∀ a b c d e f g i j R, P a b c d e f g i j R → C) : C :=
  h.elim fun a h => h.elim fun b h => h.elim fun c h => h.elim fun d h => h.elim fun e h =>
  h.elim fun f h => h.elim fun g h => h.elim fun i h => h.elim fun j h =>
  h.elim fun R hp => k a b c d e f g i j R hp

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

private theorem forall_cons {P : Fn → Prop} {a : Fn} {l : List Fn}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := fun _ hx =>
  (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hl _)

private theorem forall_5 {x a1 a2 a3 a4 a5 : Fn} (hx : x ∈ [a1, a2, a3, a4, a5]) (P : Fn → Prop)
    (h1 : P a1) (h2 : P a2) (h3 : P a3) (h4 : P a4) (h5 : P a5) : P x :=
  forall_cons h1 (forall_cons h2 (forall_cons h3 (forall_cons h4
    (fun _ h => List.mem_singleton.mp h ▸ h5)))) x hx

private theorem forall_17 {x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : Fn}
    (hx : x ∈ [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17])
    (P : Fn → Prop) (h1 : P a1) (h2 : P a2) (h3 : P a3) (h4 : P a4) (h5 : P a5) (h6 : P a6)
    (h7 : P a7) (h8 : P a8) (h9 : P a9) (h10 : P a10) (h11 : P a11) (h12 : P a12) (h13 : P a13)
    (h14 : P a14) (h15 : P a15) (h16 : P a16) (h17 : P a17) : P x :=
  forall_cons h1 (forall_cons h2 (forall_cons h3 (forall_cons h4 (forall_cons h5
    (forall_cons h6 (forall_cons h7 (forall_cons h8 (forall_cons h9 (forall_cons h10
    (forall_cons h11 (forall_cons h12 (forall_cons h13 (forall_cons h14 (forall_cons h15
    (forall_cons h16 (fun _ h => List.mem_singleton.mp h ▸ h17)))))))))))))))) x hx

private theorem sep8_split4 {A B C D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ R))))) m := by
  rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc] at h; exact h

private theorem sep_work_init_swap {W T P C R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((W ⋆ T) ⋆ (P ⋆ C ⋆ R)) m) : (W ⋆ P ⋆ (T ⋆ C ⋆ R)) m := by
  rw [sep_assoc W T, sep_assoc P C R, ← sep_assoc T P, sep_comm T P, sep_assoc P T,
    ← sep_assoc T C R, ← sep_assoc W P] at hm; exact hm

/-! ## 1. Workspace Slice / Rejoin / Init Helpers -/

private theorem u_off_le {a b n u : Nat} (hab : a ≤ b) (hfit : 2048 + b * u ≤ n) :
    2048 + a * u ≤ n :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right u hab) 2048) hfit

private theorem u_step1 (c u : Nat) : 2048 + c * u + u = 2048 + (c + 1) * u := by
  rw [Nat.add_assoc, ← Nat.succ_mul]

private theorem array64_snoc_eq {w : BitVec 64} {P : Mem 64 → Prop} {a b : List (BitVec 64)}
    {n : Nat} (ha : P = array64 w a) (hl : a.length = n) :
    (P ⋆ array64 (w + BitVec.ofNat 64 (8 * n)) b) = array64 w (a ++ b) := by
  rw [ha, array64_append, hl]

private theorem array64_join8_eq (w : BitVec 64) {u : Nat}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 : List (BitVec 64)}
    (h0 : l0.length = 2048) (h1 : l1.length = 2 * u) (h2 : l2.length = u) (h3 : l3.length = u)
    (h4 : l4.length = u) (h5 : l5.length = u) (h6 : l6.length = u) (h7 : l7.length = u) :
    ((array64 w l0 ⋆ array64 (w + BitVec.ofNat 64 (8 * 2048)) l1 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 2 * u))) l2 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 3 * u))) l3 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 4 * u))) l4 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 5 * u))) l5 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 6 * u))) l6 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (2048 + 7 * u))) l7) ⋆
     array64 (w + BitVec.ofNat 64 (8 * (2048 + 8 * u))) l8) =
    array64 w (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8) ∧
    (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8).length = 2048 + 8 * u + l8.length := by
  let s1 := l0 ++ l1; let s2 := s1 ++ l2; let s3 := s2 ++ l3; let s4 := s3 ++ l4
  let s5 := s4 ++ l5; let s6 := s5 ++ l6; let s7 := s6 ++ l7
  have e1 : s1.length = 2048 + 2 * u := by rw [List.length_append, h0, h1]
  have e2 : s2.length = 2048 + 3 * u := by rw [List.length_append, e1, h2, u_step1 2]
  have e3 : s3.length = 2048 + 4 * u := by rw [List.length_append, e2, h3, u_step1 3]
  have e4 : s4.length = 2048 + 5 * u := by rw [List.length_append, e3, h4, u_step1 4]
  have e5 : s5.length = 2048 + 6 * u := by rw [List.length_append, e4, h5, u_step1 5]
  have e6 : s6.length = 2048 + 7 * u := by rw [List.length_append, e5, h6, u_step1 6]
  have e7 : s7.length = 2048 + 8 * u := by rw [List.length_append, e6, h7, u_step1 7]
  exact ⟨array64_snoc_eq (b := l8) (array64_snoc_eq (b := l7) (array64_snoc_eq (b := l6)
    (array64_snoc_eq (b := l5) (array64_snoc_eq (b := l4) (array64_snoc_eq (b := l3)
      (array64_snoc_eq (b := l2) (array64_snoc_eq (P := array64 w l0) (b := l1) rfl h0)
        e1) e2) e3) e4) e5) e6) e7, by rw [List.length_append, e7]⟩

private theorem set_getD_ne {l : List (BitVec 64)} {i j : Nat} {v w : BitVec 64}
    (hne : i ≠ j) (h : l.getD j 0#64 = w) : (l.set i v).getD j 0#64 = w :=
  (bv64_getD_set_ne l i j v hne).trans h

private theorem bv64_init_state_wf {hdr pool tmon tcoef : List (BitVec 64)} {u : Nat}
    (hu64 : 64 ≤ u) (hg0 : hdr.getD 0 0#64 = 1#64) (hg1 : hdr.getD 1 0#64 = 0#64)
    (hg2 : hdr.getD 2 0#64 = 0#64) (hg3 : hdr.getD 3 0#64 = 0#64)
    (hg4 : hdr.getD 4 0#64 = 0#64) (hp0 : pool.getD 0 0#64 = 0#64) :
    Bv64StateWf u hdr pool tmon tcoef ∧ Bv64IdealSound hdr pool tmon tcoef :=
  ⟨⟨by rw [hg0]; decide, by rw [hg0]; exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 2 hu64),
    hp0, by rw [hg1]; exact Nat.zero_le _, by rw [hg2]; exact Nat.zero_le _,
    by rw [hg3]; exact Nat.zero_le _, by rw [hg4]; exact Nat.zero_le _,
    fun _ h => by rw [hg1] at h; exact absurd h (Nat.not_lt_zero _),
    fun _ h => by rw [hg2] at h; exact absurd h (Nat.not_lt_zero _),
    fun _ h => by rw [hg3] at h; exact absurd h (Nat.not_lt_zero _),
    fun _ h => by rw [hg4] at h; exact absurd h (Nat.not_lt_zero _)⟩,
   fun _ _ => ⟨fun _ h => by rw [hg2] at h; exact absurd h (Nat.not_lt_zero _),
     fun _ h => by rw [hg4] at h; exact absurd h (Nat.not_lt_zero _)⟩⟩

private theorem list_slice8_eq {α : Type} (l : List α) (u : Nat) :
    l.take 2048 ++ (l.drop 2048).take (2 * u) ++ (l.drop (2048 + 2 * u)).take u ++
    (l.drop (2048 + 3 * u)).take u ++ (l.drop (2048 + 4 * u)).take u ++
    (l.drop (2048 + 5 * u)).take u ++ (l.drop (2048 + 6 * u)).take u ++
    (l.drop (2048 + 7 * u)).take u ++ l.drop (2048 + 8 * u) = l := by
  rw [← List.take_add, ← List.take_add, u_step1 2, ← List.take_add, u_step1 3,
    ← List.take_add, u_step1 4, ← List.take_add, u_step1 5, ← List.take_add, u_step1 6,
    ← List.take_add, u_step1 7, List.take_append_drop]

private theorem bv64_work_init_split {work : BitVec 64} {ws : List (BitVec 64)} {unit : Nat}
    {P C R : Mem 64 → Prop} {m : Mem 64} {G : Prop}
    (hu64 : 64 ≤ unit) (hfit : 2048 + 8 * unit ≤ ws.length) (hws58 : ws.length < 2 ^ 58)
    (hm : (array64 work ((((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set 4 0#64).set
      2048 0#64) ⋆ (P ⋆ C ⋆ R)) m)
    (k : ∀ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 tail : List (BitVec 64)),
      tail.length = ws.length - (2048 + 8 * unit) →
      (Bv64WorkMem work unit hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ P ⋆
        (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) tail ⋆ C ⋆ R)) m →
      Bv64StateWf unit hdr pool tmon tcoef → Bv64IdealSound hdr pool tmon tcoef →
      hdr.getD 2 0#64 = 0#64 → hdr.getD 3 0#64 = 0#64 → hdr.getD 4 0#64 = 0#64 → G) : G := by
  let pk6 := (((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set 4 0#64).set 2048 0#64
  have hpkL : pk6.length = ws.length :=
    len_set (len_set (len_set (len_set (len_set (len_set rfl)))))
  have hfit' : 2048 + 8 * unit ≤ pk6.length := hpkL.symm ▸ hfit
  have h2048 : 2048 ≤ pk6.length := Nat.le_trans (Nat.le_add_right 2048 _) hfit'
  let hdr := pk6.take 2048; let pool := (pk6.drop 2048).take (2 * unit)
  let sl := fun c => (pk6.drop (2048 + c * unit)).take unit
  let tail := pk6.drop (2048 + 8 * unit)
  have huL : ∀ {c}, c + 1 ≤ 8 → (sl c).length = unit := fun hc =>
    Common.take_drop_len (u_step1 _ unit ▸ u_off_le hc hfit')
  have hhL : hdr.length = 2048 := List.length_take_of_le h2048
  have hpL : pool.length = 2 * unit := Common.take_drop_len (u_off_le (by decide : 2 ≤ 8) hfit')
  have hjoin := (array64_join8_eq work hhL hpL (huL (c := 2) (by decide))
    (huL (c := 3) (by decide)) (huL (c := 4) (by decide)) (huL (c := 5) (by decide))
    (huL (c := 6) (by decide)) (huL (c := 7) (by decide)) (l8 := tail)).1
  rw [← hjoin.trans (congrArg (array64 work) (list_slice8_eq pk6 unit))] at hm
  rcases sep_iff.mp hm with ⟨mw, mr, hdw, huw, hmw, hmr⟩
  rcases sep_iff.mp hmw with ⟨m1, m2, hd1, hu1, hsep, htail⟩
  have hwm : (Bv64WorkMem work unit hdr pool (sl 2) (sl 3) (sl 4) (sl 5) (sl 6) (sl 7) ⋆ P ⋆
      (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) tail ⋆ C ⋆ R)) m :=
    sep_work_init_swap (sep_iff.mpr ⟨mw, mr, hdw, huw, sep_iff.mpr ⟨m1, m2, hd1, hu1,
      ⟨hhL, hpL, huL (by decide), huL (by decide), huL (by decide), huL (by decide),
       huL (by decide), huL (by decide), hu64, Nat.lt_of_le_of_lt hfit hws58, hsep⟩,
      htail⟩, hmr⟩)
  have hget : ∀ i < 2048, hdr.getD i 0#64 = pk6.getD i 0#64 := fun i hi => by
    rw [← bv64_getElem_getD0 _ (hhL.symm ▸ hi) rfl, List.getElem_take,
      bv64_getElem_getD0 pk6 (Nat.lt_of_lt_of_le hi h2048) rfl]
  have h2048lt : 2048 < ws.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
    (Nat.lt_of_lt_of_le (by decide : 0 < 8 * 64) (Nat.mul_le_mul_left 8 hu64))) hfit
  have hlt : ∀ {i}, i < 2048 → i < ws.length := fun hi => Nat.lt_trans hi h2048lt
  have n := @set_getD_ne; have s := bv64_getD_set_self
  have g0 : hdr.getD 0 0#64 = 1#64 := (hget 0 (by decide)).trans (n (by decide) (n (by decide)
    (n (by decide) (n (by decide) (n (by decide) (s _ _ _ (hlt (by decide))))))))
  have g1 : hdr.getD 1 0#64 = 0#64 := (hget 1 (by decide)).trans (n (by decide) (n (by decide)
    (n (by decide) (n (by decide) (s _ _ _ (set_lt (hlt (by decide))))))))
  have g2 : hdr.getD 2 0#64 = 0#64 := (hget 2 (by decide)).trans (n (by decide) (n (by decide)
    (n (by decide) (s _ _ _ (set_lt (set_lt (hlt (by decide))))))))
  have g3 : hdr.getD 3 0#64 = 0#64 := (hget 3 (by decide)).trans (n (by decide) (n (by decide)
    (s _ _ _ (set_lt (set_lt (set_lt (hlt (by decide))))))))
  have g4 : hdr.getD 4 0#64 = 0#64 := (hget 4 (by decide)).trans (n (by decide)
    (s _ _ _ (set_lt (set_lt (set_lt (set_lt (hlt (by decide))))))))
  have hp0 : pool.getD 0 0#64 = 0#64 := by
    have h0lt : 0 < pool.length :=
      hpL.symm ▸ Nat.lt_of_lt_of_le (by decide : 0 < 2 * 64) (Nat.mul_le_mul_left 2 hu64)
    rw [← bv64_getElem_getD0 _ h0lt rfl, List.getElem_take, List.getElem_drop,
      bv64_getElem_getD0 pk6 (hpkL.symm ▸ h2048lt) (Nat.add_zero 2048)]
    exact s _ _ _ (set_lt (set_lt (set_lt (set_lt (set_lt h2048lt)))))
  have hst := bv64_init_state_wf (tmon := sl 2) (tcoef := sl 3) hu64 g0 g1 g2 g3 g4 hp0
  exact k hdr pool (sl 2) (sl 3) (sl 4) (sl 5) (sl 6) (sl 7) tail (by rw [List.length_drop, hpkL])
    hwm hst.1 hst.2 g2 g3 g4

private theorem bv64_work_rejoin {work : BitVec 64} {unit wlen : Nat}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 tail : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (htailL : tail.length = wlen - (2048 + 8 * unit)) (hfit : 2048 + 8 * unit ≤ wlen)
    (hm : (Bv64WorkMem work unit hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆
      (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) tail ⋆ R)) m) :
    ∃ ws' : List (BitVec 64), ws'.length = wlen ∧ (array64 work ws' ⋆ R) m := by
  rw [← sep_assoc] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hd, hu, hm1, hmR⟩
  rcases sep_iff.mp hm1 with ⟨m1a, m1b, hd1, hu1, hwm, htail⟩
  refine and11_elim hwm fun hhL hpL htmL htcL htmpML htmpCL hixL hix2L _ _ hsep => ?_
  have hj := array64_join8_eq work hhL hpL htmL htcL htmpML htmpCL hixL hix2L (l8 := tail)
  exact ⟨_, hj.2.trans (htailL.symm ▸ Nat.add_sub_of_le hfit),
    sep_iff.mpr ⟨m1, m2, hd, hu, hj.1 ▸ sep_iff.mpr ⟨m1a, m1b, hd1, hu1, hsep, htail⟩, hmR⟩⟩

private theorem bv64_unit_of_wwords {wwords : BitVec 64} {wlen : Nat}
    (hwsL : wlen = wwords.toNat) (hw2560 : 2560 ≤ wlen) :
    let unit := (wwords - 2048#64) >>> (3 : Nat)
    64 ≤ unit.toNat ∧ 2048 + 8 * unit.toNat ≤ wlen := by
  have hle : (2048#64 : BitVec 64) ≤ wwords :=
    BitVec.le_def.mpr (hwsL ▸ Nat.le_trans (by decide : (2048#64 : BitVec 64).toNat ≤ 2560) hw2560)
  have hu : ((wwords - 2048#64) >>> (3 : Nat)).toNat = (wlen - 2048) / 8 := by
    rw [Common.toNat_shr3_nat, BitVec.toNat_sub_of_le hle, ← hwsL]; rfl
  exact ⟨hu.symm ▸ Nat.div_le_div_right (c := 8)
      (Nat.le_sub_of_add_le' (show 2048 + 512 ≤ wlen from hw2560)),
    hu.symm ▸ Nat.le_trans (Nat.add_le_add_left (Nat.mul_div_le (wlen - 2048) 8) 2048)
      (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_trans (by decide : 2048 ≤ 2560) hw2560)))⟩

/-! ## 2. Helper WP Proofs (`eval_diff`, `check_cert_eq`, `check_cert_unsat`) -/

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

private theorem crp_bv64_eval_diff_wp (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec)
    (hAdd : Γ.Has "crp_bv64_op_addsub" bv64OpAddSubSpec) :
    ∀ xs m Q X, bv64EvalDiffSpec xs m Q X → Func.wp Γ crp_bv64_eval_diff_body xs m Q X :=
  fun xs mem Q X hspec =>
    ex10_elim hspec fun hdr0 pool0 tmon0 tcoef0 tmpM0 tmpC0 ix0 ix20 ps R hs =>
    and7_elim hs fun hm hpsL hps58 hsp0 hwf0 hideal0 hQ =>
    bv64RpnKit.eval_diff_wp Γ (bv64_has_evalRpn hEval) (bv64_has_opAddSub hAdd) xs mem Q X
      ⟨hdr0, ⟨pool0, tmon0, tcoef0, tmpM0, tmpC0, ix0, ix20⟩, ps, R, hm, hpsL, hps58, hsp0, hwf0,
        (bv64RpnKit_ideal_iff _ _).mpr hideal0,
        fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
          st'.ix st'.ix2 m' hm' fun hr => let h := hpost hr
          ⟨h.1, (bv64RpnKit_ideal_iff _ _).mp h.2.1, h.2.2.1, h.2.2.2.1,
            fun ctx => h.2.2.2.2 ⟨⟩ ctx⟩⟩

private theorem bv64WorkMem_hptc_elim {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {C : Prop} (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m)
    (k : hdr.length = 2048 → pool.length = 2 * unit.toNat → tmon.length = unit.toNat →
      tcoef.length = unit.toNat → ∀ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (bv64PtrPool work) pool ⋆ array64 (bv64PtrTmon work unit) tmon ⋆
        array64 (bv64PtrTcoef work unit) tcoef ⋆ Rrest) m → C) : C :=
  and11_elim (bv64WorkMem_to_sep hm) fun h1 h2 h3 h4 _ _ _ _ _ _ hsep =>
    k h1 h2 h3 h4 _ (sep8_split4 hsep)

private theorem crp_bv64_check_cert_eq_wp (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec)
    (hAdd : Γ.Has "crp_bv64_op_addsub" bv64OpAddSubSpec) :
    ∀ xs m Q X, bv64CheckCertEqSpec xs m Q X → Func.wp Γ crp_bv64_check_cert_eq_body xs m Q X :=
  fun xs mem Q X hspec =>
    ex10_elim hspec fun hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 cs R hs =>
    and7_elim hs fun hm hcsL hcs58 hsp0 hwf0 hideal0 hQ =>
    bv64RpnKit.check_cert_eq_wp Γ (bv64_has_evalRpn hEval) (bv64_has_opAddSub hAdd) xs mem Q X
      ⟨hdr0, ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20⟩, cs, R, hm, hcsL, hcs58, hsp0, hwf0,
        (bv64RpnKit_ideal_iff _ _).mpr hideal0,
        fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
          st'.ix st'.ix2 m' hm' fun hr ctx hhyps => hpost hr ⟨⟩ ctx hhyps⟩

private theorem bv64_cert_unsat_contradiction {unit : Nat} {hdr1 pool1 tm1 tc1 : List (BitVec 64)}
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (hwf1 : Bv64StateWf unit hdr1 pool1 tm1 tc1) (hideal1 : Bv64IdealSound hdr1 pool1 tm1 tc1)
    (hsp1 : hdr1.getD 2 0#64 = 1#64) (hid1 : hdr1.getD 192 0#64 = 1#64)
    (hlen1 : hdr1.getD 128 0#64 = 1#64)
    (hp0Eq : pool1.getD (tm1.getD (hdr1.getD 64 0#64).toNat 0#64).toNat 0#64 = 0#64)
    (hc0Ne : tc1.getD (hdr1.getD 64 0#64).toNat 0#64 ≠ 0#64) (ctx : Context (BitVec 64))
    (hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat, bv64HypDen ctx hdr1 pool1 tm1 tc1 h = 0#64) :
    False := by
  have hb0Lt : (hdr1.getD 64 0#64).toNat < unit := by
    have h1 := (hwf1.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
    rw [Nat.add_zero, Nat.add_zero, hlen1] at h1; exact Nat.lt_of_lt_of_le h1 hwf1.2.2.2.1
  have hcert0 : bv64StkDen ctx hdr1 pool1 tm1 tc1 0 = 0#64 :=
    (hideal1 ctx hhyps1).1 0 (by rw [hsp1]; decide) hid1
  unfold bv64StkDen at hcert0
  rw [Nat.add_zero, Nat.add_zero, hlen1, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (1 : Nat) = 0 + 1 from rfl,
    polySlice_succ _ _ _ _ (htm1L.symm ▸ hb0Lt) (htc1L.symm ▸ hb0Lt),
    polySlice_zero, List.nil_append] at hcert0
  dsimp only [polyDenA] at hcert0
  rw [BitVec.add_zero, bv64_getElem_getD0 tm1 (htm1L.symm ▸ hb0Lt) (Nat.add_zero _),
    bv64_getElem_getD0 tc1 (htc1L.symm ▸ hb0Lt) (Nat.add_zero _),
    monWordsDen_unit ctx pool1 _ hp0Eq, Semiring.mul_one] at hcert0
  exact hc0Ne hcert0

private theorem crp_bv64_check_cert_unsat_wp (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec) :
    ∀ xs m Q X, bv64CheckCertUnsatSpec xs m Q X →
      Func.wp Γ crp_bv64_check_cert_unsat_body xs m Q X := by
  rintro ⟨(cert : BitVec 64), (cwords : BitVec 64), (work : BitVec 64), (unit : BitVec 64), ⟨⟩⟩
    mem Q X hspec
  refine ex10_elim hspec fun hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 cs R hs =>
    and7_elim hs fun hm hcsL hcs58 _ hwf0 hideal0 hQ =>
    bv64WorkMem_hptc_elim (Common.sep2_1 hm) fun _ hp0L htm0L htc0L _ _ => ?_
  dsimp only [Func.wp, crp_bv64_check_cert_unsat_body, op1, op2]
  refine call_step_vs hEval (work, unit, cert, cwords, 1#64, ())
    ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, cs, R, hm,
     Nat.le_of_eq hcsL.symm, Nat.lt_trans hcs58 (by decide), hwf0, hideal0,
     fun rC hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b m1 hm1 hevalC => ?_⟩
  dsimp only
  have hfail : Q (0#64, ()) m1 :=
    hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b m1 hm1 (fun h => absurd h (by decide))
  refine wp_jnz_eq (fun _ => hfail) fun hrcNe => ?_
  let he := hevalC hrcNe; let hwf1 := he.1; let hideal1 := he.2.1; let hext1 := he.2.2.1
  refine bv64WorkMem_hptc_elim (Common.sep2_1 hm1) fun hh1L hp1L htm1L htc1L _ hsep1 => ?_
  refine wp_chk_hdr_eq 2 (hh1L ▸ by decide) (sep4_1 hsep1) hfail fun hsp1 => ?_
  refine wp_chk_hdr_eq 192 (hh1L ▸ by decide) (sep4_1 hsep1) hfail fun hid1 => ?_
  refine wp_chk_hdr_eq 128 (hh1L ▸ by decide) (sep4_1 hsep1) hfail fun hlen1 => ?_
  refine wp_load_imm 64 (hh1L ▸ by decide) (sep4_1 hsep1)
    (wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add ?_))))
  have h64 : 64 < hdr1.length := hh1L ▸ by decide
  have hb0Eq : hdr1[64]'h64 = hdr1.getD 64 0#64 := bv64_getElem_getD0 hdr1 h64 rfl
  have hb0LtT : (hdr1.getD 64 0#64).toNat < (hdr1.getD 1 0#64).toNat := by
    have h1 := (hwf1.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
    rw [Nat.add_zero, Nat.add_zero, hlen1] at h1; exact h1
  have hb0Lt := Nat.lt_of_lt_of_le hb0LtT hwf1.2.2.2.1
  have hb0LtM : (hdr1[64]'h64).toNat < tm1.length := by rw [hb0Eq, htm1L]; exact hb0Lt
  have hb0LtC : (hdr1[64]'h64).toNat < tc1.length := by rw [hb0Eq, htc1L]; exact hb0Lt
  refine wp_load_var hb0LtM (sep4_3 hsep1) (wp_load_var hb0LtC (sep4_4 hsep1) ?_)
  have hm0Eq : tm1[(hdr1[64]'h64).toNat]'hb0LtM = tm1.getD (hdr1.getD 64 0#64).toNat 0#64 := by
    rw [bv64_getElem_getD0 tm1 hb0LtM rfl, hb0Eq]
  have hm0Lt : (tm1[(hdr1[64]'h64).toNat]'hb0LtM).toNat < pool1.length := by
    rw [hm0Eq]; have hmV := hwf1.2.2.2.2.2.2.2.1 (hdr1.getD 64 0#64).toNat hb0LtT
    exact Nat.lt_of_lt_of_le hmV.1 hmV.2.1
  refine wp_load_var hm0Lt (sep4_2 hsep1)
    (wp_jnz_ne (fun _ => hfail) fun hcP0 => wp_jnz_ne (fun hcC0 => ?_) (fun _ => hfail))
  have hp0Eq : pool1.getD (tm1.getD (hdr1.getD 64 0#64).toNat 0#64).toNat 0#64 = 0#64 := by
    rw [← hm0Eq, ← bv64_getElem_getD0 pool1 hm0Lt rfl]; exact hcP0
  have hc0Ne : tc1.getD (hdr1.getD 64 0#64).toNat 0#64 ≠ 0#64 := by
    rw [← hb0Eq, ← bv64_getElem_getD0 tc1 hb0LtC rfl]; exact hcC0
  refine hQ 1#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b m1 hm1 fun _ ctx hhyps0 =>
    bv64_cert_unsat_contradiction htm1L htc1L hwf1 hideal1 hsp1 hid1 hlen1 hp0Eq hc0Ne ctx
      fun h hh => by
        rw [hext1.2.2.2.2.2.1] at hh
        rw [bv64Extends_hypDen hwf0 hp0L hp1L htm0L htm1L htc0L htc1L hext1 hwf1 hh ctx]
        exact hhyps0 h hh

/-! ## 3. Top-Level `crp_bv64_check_words` & `crp_bv64_check` WP Proofs -/

private theorem wp_store_imm_lit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {work : BitVec 64} (i : Nat) (v : BitVec 64) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i < xs.length) (hm : (array64 work xs ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (array64 work (xs.set i v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (op2 (.mul i64) (.imm (BitVec.ofNat 64 i)) (.imm 8#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var work) (.var p1.1)) fun p2 =>
      .store (t := i64) (.imm v) (.var p2.1) k) m :=
  wp_mul_add (wp_store_array64 (addr_mul8_imm work i) hi hm hk)

private theorem wp_chk_words_prologue {Γ : Env} {Q : Post [i64]} {X : XPost}
    {prob pwords work wwords : BitVec 64} {ps ws : List (BitVec 64)} {C R : Mem 64 → Prop}
    {m : Mem 64} (hpsL : ps.length = pwords.toNat) (hwsL : ws.length = wwords.toNat)
    (hm : (array64 prob ps ⋆ C ⋆ array64 work ws ⋆ R) m) (hfail0 : Q (0#64, ()) m)
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ m6, 2 ≤ ps.length → 2560 ≤ ws.length →
      (array64 work ((((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set 4 0#64).set
        2048 0#64) ⋆ (array64 prob ps ⋆ C ⋆ R)) m6 →
      wp Γ Q X (k ((wwords - 2048#64) >>> (3 : Nat), ())
        (ps.getD 0 0#64 >>> (32 : Nat), ()) (ps.getD 1 0#64 &&& 0xFFFFFFFF#64, ())) m6) :
    wp Γ Q X (.let_ (op2 (.cmp .ult i64 .bool rfl) (.var pwords) (.imm 2#64)) fun c0 =>
      .jnz (.var c0.1) (.ret (.imm 0#64, ())) (.let_ (op2 (.cmp .ult i64 .bool rfl) (.var wwords)
        (.imm 2560#64)) fun c1 => .jnz (.var c1.1) (.ret (.imm 0#64, ()))
      (.let_ (op2 (.sub i64) (.var wwords) (.imm 2048#64)) fun u0 =>
      .let_ (op2 (.lshr i64) (.var u0.1) (.imm 3#64)) fun u1 =>
      .let_ (op2 (.mul i64) (.imm 0#64) (.imm 8#64)) fun a0 => .let_ (op2 (.add i64) (.var prob)
        (.var a0.1)) fun a1 => .load i64 (.var a1.1) fun w0 =>
      .let_ (op2 (.and i64) (.var w0) (.imm 0xFFFFFFFF#64)) fun m0 =>
      .let_ (op2 (.cmp .ne i64 .bool rfl) (.var m0.1) (.imm 0x31505243#64)) fun c2 =>
      .jnz (.var c2.1) (.ret (.imm 0#64, ()))
      (.let_ (op2 (.lshr i64) (.var w0) (.imm 32#64)) fun mode =>
      .let_ (op2 (.mul i64) (.imm 1#64) (.imm 8#64)) fun b0 => .let_ (op2 (.add i64) (.var prob)
        (.var b0.1)) fun b1 => .load i64 (.var b1.1) fun w1 =>
      .let_ (op2 (.and i64) (.var w1) (.imm 0xFFFFFFFF#64)) fun ne =>
      .let_ (op2 (.mul i64) (.imm 0#64) (.imm 8#64)) fun p0 => .let_ (op2 (.add i64) (.var work)
        (.var p0.1)) fun q0 => .store (t := i64) (.imm 1#64) (.var q0.1)
      (.let_ (op2 (.mul i64) (.imm 1#64) (.imm 8#64)) fun p1 => .let_ (op2 (.add i64) (.var work)
        (.var p1.1)) fun q1 => .store (t := i64) (.imm 0#64) (.var q1.1)
      (.let_ (op2 (.mul i64) (.imm 2#64) (.imm 8#64)) fun p2 => .let_ (op2 (.add i64) (.var work)
        (.var p2.1)) fun q2 => .store (t := i64) (.imm 0#64) (.var q2.1)
      (.let_ (op2 (.mul i64) (.imm 3#64) (.imm 8#64)) fun p3 => .let_ (op2 (.add i64) (.var work)
        (.var p3.1)) fun q3 => .store (t := i64) (.imm 0#64) (.var q3.1)
      (.let_ (op2 (.mul i64) (.imm 4#64) (.imm 8#64)) fun p4 => .let_ (op2 (.add i64) (.var work)
        (.var p4.1)) fun q4 => .store (t := i64) (.imm 0#64) (.var q4.1)
      (.let_ (op2 (.mul i64) (.imm 2048#64) (.imm 8#64)) fun p5 => .let_ (op2 (.add i64) (.var work)
        (.var p5.1)) fun q5 =>
        .store (t := i64) (.imm 0#64) (.var q5.1) (k u1 mode ne)))))))))) m := by
  refine wp_jnz_ult (fun _ => hfail0) fun hcP => wp_jnz_ult (fun _ => hfail0) fun hcW => ?_
  have hp2 : 2 ≤ ps.length := hpsL.symm ▸ hcP; have hw2560 : 2560 ≤ ws.length := hwsL.symm ▸ hcW
  have hp0lt := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp2
  have hp1lt := Nat.lt_of_lt_of_le (by decide : 1 < 2) hp2
  have h2048 := Nat.lt_of_lt_of_le (by decide : 2048 < 2560) hw2560
  have hlt : ∀ {i}, i < 2048 → i < ws.length := fun hi => Nat.lt_trans hi h2048
  refine wp_step_sub_i64 (kit_wp_step_lshr3_i64 (wp_load_imm 0 hp0lt (sep3_1 hm)
    (wp_step_and_i64 (wp_jnz_ne (fun _ => hfail0) fun _ =>
      wp_step_lshr_i64 (wp_load_imm 1 hp1lt (sep3_1 hm) (wp_step_and_i64
        (wp_store_imm_lit 0 1#64 (hlt (by decide)) (sep3_3 hm) fun _ h1 =>
        wp_store_imm_lit 1 0#64 (set_lt (hlt (by decide))) h1 fun _ h2 =>
        wp_store_imm_lit 2 0#64 (set_lt (set_lt (hlt (by decide)))) h2 fun _ h3 =>
        wp_store_imm_lit 3 0#64 (set_lt (set_lt (set_lt (hlt (by decide))))) h3 fun _ h4 =>
        wp_store_imm_lit 4 0#64 (set_lt (set_lt (set_lt (set_lt (hlt (by decide)))))) h4 fun _ h5 =>
        wp_store_imm_lit 2048 0#64 (set_lt (set_lt (set_lt (set_lt (set_lt h2048))))) h5
          fun m6 hm6 => ?_)))))))
  rw [bv64_getElem_getD0 ps hp0lt rfl, bv64_getElem_getD0 ps hp1lt rfl]; exact hk m6 hp2 hw2560 hm6

private theorem crp_bv64_check_words_wp (Γ : Env)
    (hHyps : Γ.Has "crp_bv64_load_hyps" bv64LoadHypsSpec)
    (hDiff : Γ.Has "crp_bv64_eval_diff" bv64EvalDiffSpec)
    (hCertEq : Γ.Has "crp_bv64_check_cert_eq" bv64CheckCertEqSpec)
    (hCertUnsat : Γ.Has "crp_bv64_check_cert_unsat" bv64CheckCertUnsatSpec) :
    ∀ xs m Q X, bv64CheckWordsSpec xs m Q X → Func.wp Γ crp_bv64_check_words_body xs m Q X := by
  rintro ⟨(prob : BitVec 64), (pwords : BitVec 64), (cert : BitVec 64), (cwords : BitVec 64),
    (work : BitVec 64), (wwords : BitVec 64), ⟨⟩⟩ mem Q X hspec
  refine hspec.elim fun ps h => h.elim fun cs h => h.elim fun ws h => h.elim fun R hs =>
    and8_elim hs fun hm hpsL hcsL hwsL hps58 hcs58 hws58 hQ => ?_
  have hfail0 : Q (0#64, ()) mem := hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
  dsimp only [Func.wp, crp_bv64_check_words_body, op1, op2]
  refine wp_chk_words_prologue hpsL hwsL hm hfail0 fun m6 hp2 hw2560 hm6 => ?_
  let u := (wwords - 2048#64) >>> (3 : Nat)
  have hunit := bv64_unit_of_wwords hwsL hw2560
  have hfail1 : Q (0#64, ()) m6 :=
    hQ 0#64 _ m6 (len_set (len_set (len_set (len_set (len_set (len_set rfl))))))
      (sep3_3_back hm6) (fun h => absurd h (by decide))
  refine bv64_work_init_split hunit.1 hunit.2 hws58 hm6
    fun hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 tail htailL hwm0 hwf0 hideal0 hsp0 hnh0 hns0 => ?_
  have hideal0' : bv64RpnKit.IdealSound hdr0 ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20⟩ :=
    (bv64RpnKit_ideal_iff _ _).mpr hideal0
  have hrej : ∀ hdr' st' R' m',
      (bv64RpnKit.WorkMem work u.toNat hdr' st' ⋆
        (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * u.toNat))) tail ⋆ R')) m' →
      ∃ ws', ws'.length = ws.length ∧ (array64 work ws' ⋆ R') m' :=
    fun _ _ _ _ hm' => bv64_work_rejoin htailL hunit.2 hm'
  refine wp_jnz_eq (fun hm0 => wp_jnz_ne (fun _ => hfail1) fun hn2 =>
      bv64RpnKit.check_words_mode0_wp (Bv64ProbValid ps) "crp_bv64_eval_diff" Γ
        (bv64_has_evalDiff hDiff) prob pwords cert work u ps cs ws.length hdr0 _ _ R m6 Q X
        hpsL hps58 hsp0 hwf0 hideal0' hwm0 hrej (fun h => ⟨hp2, Or.inl ⟨congrArg BitVec.toNat hm0,
          congrArg BitVec.toNat hn2, fun ctx => h ⟨⟩ ctx⟩⟩) hQ)
    fun _ => wp_jnz_eq (fun hm1 => wp_jnz_ult (fun _ => hfail1) fun hge2 =>
      wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail1) fun hle256 =>
        have hmEq := BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge2)
        bv64RpnKit.check_words_mode1_wp (Bv64ProbValid ps) "crp_bv64_load_hyps" "crp_bv64_eval_diff"
          "crp_bv64_check_cert_eq" Γ (bv64_has_loadHyps hHyps) (bv64_has_evalDiff hDiff)
          (bv64_has_checkCertEq hCertEq) prob pwords cert cwords work u
          ((ps.getD 1 0#64 &&& 0xFFFFFFFF#64) - 2#64) ps cs ws.length hdr0 _ _ R m6 Q X hpsL hps58
          hp2 hcsL hcs58 hle256 hsp0 hnh0 hns0 hwf0 hideal0' hwm0 hrej
          (fun h => ⟨hp2, Or.inr (Or.inl ⟨congrArg BitVec.toNat hm1, hge2, fun ctx hhyps =>
            hmEq ▸ h ⟨⟩ ctx (hmEq.symm ▸ hhyps)⟩)⟩) hQ))
    fun _ => wp_jnz_eq (fun hm2 => wp_jnz_ugt (fun _ => hfail1) fun hle256 =>
      bv64RpnKit.check_words_mode2_wp (Bv64ProbValid ps) _ "crp_bv64_load_hyps"
        "crp_bv64_check_cert_unsat" Γ (bv64_has_loadHyps hHyps) (bv64_has_checkCertUnsat hCertUnsat)
        prob pwords cert cwords work u (ps.getD 1 0#64 &&& 0xFFFFFFFF#64) ps cs ws.length hdr0 _ _
        R m6 Q X hpsL hps58 hp2 hcsL hcs58 hle256 hsp0 hnh0 hns0 hwf0 hideal0' hwm0 hrej
        (fun _ _ hnhH hhypsDen hunsat => ⟨hp2, Or.inr (Or.inr ⟨congrArg BitVec.toNat hm2,
          fun ctx hhypsIn => hunsat ctx fun h hh => hhypsDen ⟨⟩ ctx hhypsIn h (hnhH ▸ hh)⟩)⟩) hQ)
      (fun _ => hfail1)

/-- `crp_bv64_check` satisfies `bv64CheckSpec`. -/
public theorem crp_bv64_check_wp (Γ : Env)
    (hWords : Γ.Has "crp_bv64_check_words" bv64CheckWordsSpec) :
    ∀ xs m Q X, bv64CheckSpec xs m Q X → Func.wp Γ crp_bv64_check_body xs m Q X :=
  crp_check_kit_wp Bv64ProbValid Γ hWords

/-! ## 4. Profile A Environment & `crpBv64_moduleOk` -/

/-- Contract environment for all functions in `crpBv64Module`. -/
@[expose] public def crpBv64Env : Env
  | "crp_min", [.bits 64, .bits 64], [.bits 64] => minSpec
  | "crp_mon_cmp", [.bits 64, .bits 64, .bits 64], [.bits 64] => monCmpSpec
  | "crp_mon_mul", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => monMulSpec
  | "crp_merge_pass", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] =>
    mergePassSpec
  | "crp_sort_ix", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] => sortIxSpec
  | "crp_bv64_copy_terms", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] =>
    bv64CopyTermsSpec
  | "crp_bv64_scan_group", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64ScanGroupSpec
  | "crp_bv64_combine", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bv64CombineSpec
  | "crp_bv64_op_neg", [.bits 64, .bits 64], [.bits 64] => bv64OpNegSpec
  | "crp_bv64_op_addsub", [.bits 64, .bits 64, .bits 64], [.bits 64] => bv64OpAddSubSpec
  | "crp_bv64_mul_row", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64MulRowSpec
  | "crp_bv64_mul_slices", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => bv64MulSlicesSpec
  | "crp_bv64_pow_step", [.bits 64, .bits 64, .bits 64], [.bits 64] => bv64PowStepSpec
  | "crp_bv64_op_pow", [.bits 64, .bits 64, .bits 64], [.bits 64] => bv64OpPowSpec
  | "crp_bv64_eval_step", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bv64EvalStepSpec
  | "crp_bv64_eval_rpn", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64EvalRpnSpec
  | "crp_bv64_load_hyps", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64LoadHypsSpec
  | "crp_bv64_eval_diff", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64EvalDiffSpec
  | "crp_bv64_check_cert_eq", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64CheckCertEqSpec
  | "crp_bv64_check_cert_unsat", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64CheckCertUnsatSpec
  | "crp_bv64_check_words", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => bv64CheckWordsSpec
  | "crp_bv64_check", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64CheckSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem crpBv64_acyclic : crpBv64Module.checkAcyclic = true := by t_kernel_rfl

/-- Every function in `crpBv64Module` is well-formed and satisfies its FrameCalc contract. -/
public theorem crpBv64_moduleOk : ModuleOk crpBv64Env crpBv64Module := by
  refine Module.moduleOk_of_checkAcyclic crpBv64_acyclic ?_ ?_
  · dsimp only [crpBv64Module, crpBv64Fns]
    refine List.forall_mem_append.mpr ⟨fun _ h => ?_, fun _ h => ?_⟩
    · dsimp only [crpMon_fns] at h
      exact forall_5 h (fun f => f.body.Wf)
        crp_min_wf crp_mon_cmp_wf crp_mon_mul_wf crp_merge_pass_wf crp_sort_ix_wf
    · dsimp only [crpBv64Core_fns] at h
      exact forall_17 h (fun f => f.body.Wf) crp_bv64_copy_terms_wf crp_bv64_scan_group_wf
        crp_bv64_combine_wf crp_bv64_op_neg_wf crp_bv64_op_addsub_wf crp_bv64_mul_row_wf
        crp_bv64_mul_slices_wf crp_bv64_pow_step_wf crp_bv64_op_pow_wf crp_bv64_eval_step_wf
        crp_bv64_eval_rpn_wf crp_bv64_load_hyps_wf crp_bv64_eval_diff_wf
        crp_bv64_check_cert_eq_wf crp_bv64_check_cert_unsat_wf crp_bv64_check_words_wf
        crp_bv64_check_wf
  · let hId : ∀ {as bs : List Ty} {S : Spec as bs}, ∀ xs m Q X, S xs m Q X → S xs m Q X :=
      fun _ _ _ _ h => h
    let Pwp : Fn → Prop := fun f => ∀ xs m Q X,
      crpBv64Env f.name f.as f.rs xs m Q X → Func.wp crpBv64Env f.body xs m Q X
    dsimp only [crpBv64Module, crpBv64Fns]
    refine List.forall_mem_append.mpr ⟨fun _ h => ?_, fun _ h => ?_⟩
    · dsimp only [crpMon_fns] at h
      exact forall_5 h Pwp (crp_min_wp crpBv64Env) (crp_mon_cmp_wp crpBv64Env)
        (crp_mon_mul_wp crpBv64Env) (crp_merge_pass_wp crpBv64Env hId hId)
        (crp_sort_ix_wp crpBv64Env hId)
    · dsimp only [crpBv64Core_fns] at h
      exact forall_17 h Pwp (crp_bv64_copy_terms_wp crpBv64Env)
        (crp_bv64_scan_group_wp crpBv64Env hId) (crp_bv64_combine_wp crpBv64Env hId hId hId)
        (crp_bv64_op_neg_wp crpBv64Env) (crp_bv64_op_addsub_wp crpBv64Env hId)
        (crp_bv64_mul_row_wp crpBv64Env hId) (crp_bv64_mul_slices_wp crpBv64Env hId hId)
        (crp_bv64_pow_step_wp crpBv64Env hId) (crp_bv64_op_pow_wp crpBv64Env hId)
        (crp_bv64_eval_step_wp crpBv64Env hId hId hId hId) (crp_bv64_eval_rpn_wp crpBv64Env hId)
        (crp_bv64_load_hyps_wp crpBv64Env hId) (crp_bv64_eval_diff_wp crpBv64Env hId hId)
        (crp_bv64_check_cert_eq_wp crpBv64Env hId hId)
        (crp_bv64_check_cert_unsat_wp crpBv64Env hId)
        (crp_bv64_check_words_wp crpBv64Env hId hId hId hId) (crp_bv64_check_wp crpBv64Env hId)

end LeanQbe.T.Examples.GrindCheckers.CommRing
