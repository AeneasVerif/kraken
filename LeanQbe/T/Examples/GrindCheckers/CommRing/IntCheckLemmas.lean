/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCombineProofs

/-!
# `GrindCheckers.CommRing.IntCheckLemmas`: Profile B Top-Level Checker Pure & Memory Helpers

Pure algebraic, state-transition, workspace split/rejoin, and characteristic-0 contradiction
lemmas (`<= std3`, `0` sorry) used by Profile B's top-level checker WP proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## 1. Algebraic & Workspace Slice, Init & Rejoin Helpers -/

public theorem int_unit_of_wwords {wwords : BitVec 64} {wlen : Nat}
    (hwsL : wlen = wwords.toNat) (hw3072 : 3072 ≤ wlen) (hws58 : wlen < 2 ^ 58) :
    let unit := (wwords - 2048#64) >>> (4 : Nat)
    unit.toNat = (wlen - 2048) / 16 ∧ 64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat ≤ wlen := by
  have _ := hws58
  have hle : (2048#64 : BitVec 64) ≤ wwords :=
    BitVec.le_def.mpr
      (hwsL ▸ Nat.le_trans (by decide : (2048#64 : BitVec 64).toNat ≤ 3072) hw3072)
  have hu : ((wwords - 2048#64) >>> (4 : Nat)).toNat = (wlen - 2048) / 16 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le hle, ← hwsL, Nat.shiftRight_eq_div_pow]
    rfl
  have h64 : 64 ≤ (wlen - 2048) / 16 := by omega
  have hfit : 2048 + 16 * ((wlen - 2048) / 16) ≤ wlen := by omega
  exact ⟨hu, hu.symm ▸ h64, hu.symm ▸ hfit⟩

private theorem carve_drop_step {w : BitVec 64} {xs : List (BitVec 64)} {a k b : Nat}
    {Pre R : Mem 64 → Prop} {m : Mem 64}
    (hab : a + k = b) (hb : b ≤ xs.length)
    (hm : (Pre ⋆ (array64 (w + BitVec.ofNat 64 (8 * a)) (xs.drop a) ⋆ R)) m) :
    ((Pre ⋆ array64 (w + BitVec.ofNat 64 (8 * a)) ((xs.drop a).take k)) ⋆
      (array64 (w + BitVec.ofNat 64 (8 * b)) (xs.drop b) ⋆ R)) m := by
  have hk : k ≤ (xs.drop a).length := by rw [List.length_drop]; omega
  have hsp := Common.array64_split_add w (xs.drop a) a k hk
  rw [List.drop_drop, hab] at hsp
  rw [hsp] at hm
  exact sep_cast hm (by ac_rfl)

private theorem u_off_le {a b n u : Nat} (hab : a ≤ b) (hfit : 2048 + b * u ≤ n) :
    2048 + a * u ≤ n :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right u hab) 2048) hfit

private theorem u_step1 (c d u : Nat) (h : c + 1 = d) :
    (2048 + c * u) + u = 2048 + d * u := by
  rw [← h, Nat.succ_mul, Nat.add_assoc]

private theorem u_step4 (u : Nat) : (2048 + 9 * u) + 4 * u = 2048 + 13 * u := by omega

private theorem take_drop_len {xs : List (BitVec 64)} {a k b : Nat}
    (hab : a + k = b) (hb : b ≤ xs.length) :
    ((xs.drop a).take k).length = k := by
  rw [List.length_take, List.length_drop]; omega

private theorem array64_carve12 {work : BitVec 64} (xs : List (BitVec 64)) {u : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hu64 : 64 ≤ u) (hfit : 2048 + 16 * u ≤ xs.length) (h58 : xs.length < 2 ^ 58)
    (hm : (array64 work xs ⋆ R) m) :
    (IntWorkMem work u (xs.take 2048) ((xs.drop 2048).take (3 * u))
      ((xs.drop (2048 + 3 * u)).take u) ((xs.drop (2048 + 4 * u)).take u)
      ((xs.drop (2048 + 5 * u)).take u) ((xs.drop (2048 + 6 * u)).take u)
      ((xs.drop (2048 + 7 * u)).take u) ((xs.drop (2048 + 8 * u)).take u)
      ((xs.drop (2048 + 9 * u)).take (4 * u)) ((xs.drop (2048 + 13 * u)).take u)
      ((xs.drop (2048 + 14 * u)).take u) ((xs.drop (2048 + 15 * u)).take u) ⋆
      (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * u)))
        (xs.drop (2048 + 16 * u)) ⋆ R)) m := by
  have h2048 : 2048 ≤ xs.length := Nat.le_trans (Nat.le_add_right 2048 _) hfit
  have h8 : 8 * xs.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h58 (by decide)) (by decide))
  rw [array64_split work xs 2048 h2048 h8] at hm
  have s0 : (array64 work (xs.take 2048) ⋆
      (array64 (work + BitVec.ofNat 64 (8 * 2048)) (xs.drop 2048) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have s1 := carve_drop_step rfl (u_off_le (by decide : 3 ≤ 16) hfit) s0
  have s2 := carve_drop_step (u_step1 3 4 u rfl) (u_off_le (by decide : 4 ≤ 16) hfit) s1
  have s3 := carve_drop_step (u_step1 4 5 u rfl) (u_off_le (by decide : 5 ≤ 16) hfit) s2
  have s4 := carve_drop_step (u_step1 5 6 u rfl) (u_off_le (by decide : 6 ≤ 16) hfit) s3
  have s5 := carve_drop_step (u_step1 6 7 u rfl) (u_off_le (by decide : 7 ≤ 16) hfit) s4
  have s6 := carve_drop_step (u_step1 7 8 u rfl) (u_off_le (by decide : 8 ≤ 16) hfit) s5
  have s7 := carve_drop_step (u_step1 8 9 u rfl) (u_off_le (by decide : 9 ≤ 16) hfit) s6
  have s8 := carve_drop_step (u_step4 u) (u_off_le (by decide : 13 ≤ 16) hfit) s7
  have s9 := carve_drop_step (u_step1 13 14 u rfl) (u_off_le (by decide : 14 ≤ 16) hfit) s8
  have s10 := carve_drop_step (u_step1 14 15 u rfl) (u_off_le (by decide : 15 ≤ 16) hfit) s9
  have s11 := carve_drop_step (u_step1 15 16 u rfl) hfit s10
  rcases sep_iff.mp s11 with ⟨m1, m2, hdisj, hunion, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hdisj, hunion,
    ⟨List.length_take_of_le h2048,
     take_drop_len rfl (u_off_le (by decide : 3 ≤ 16) hfit),
     take_drop_len (u_step1 3 4 u rfl) (u_off_le (by decide : 4 ≤ 16) hfit),
     take_drop_len (u_step1 4 5 u rfl) (u_off_le (by decide : 5 ≤ 16) hfit),
     take_drop_len (u_step1 5 6 u rfl) (u_off_le (by decide : 6 ≤ 16) hfit),
     take_drop_len (u_step1 6 7 u rfl) (u_off_le (by decide : 7 ≤ 16) hfit),
     take_drop_len (u_step1 7 8 u rfl) (u_off_le (by decide : 8 ≤ 16) hfit),
     take_drop_len (u_step1 8 9 u rfl) (u_off_le (by decide : 9 ≤ 16) hfit),
     take_drop_len (u_step4 u) (u_off_le (by decide : 13 ≤ 16) hfit),
     take_drop_len (u_step1 13 14 u rfl) (u_off_le (by decide : 14 ≤ 16) hfit),
     take_drop_len (u_step1 14 15 u rfl) (u_off_le (by decide : 15 ≤ 16) hfit),
     take_drop_len (u_step1 15 16 u rfl) hfit,
     hu64, Nat.lt_of_le_of_lt hfit h58, hm1⟩, hm2⟩

private theorem hdr_take2048_getD (xs : List (BitVec 64)) {k : Nat}
    (h2048 : 2048 ≤ xs.length) (hk : k < 2048) :
    (xs.take 2048).getD k 0#64 = xs.getD k 0#64 := by
  rw [← bv64_getElem_getD0 (xs.take 2048) (by rw [List.length_take_of_le h2048]; exact hk) rfl,
    List.getElem_take, bv64_getElem_getD0 xs (Nat.lt_of_lt_of_le hk h2048) rfl]

private theorem init_state_wf {hdr pool : List (BitVec 64)}
    (tmon tcoef bnPool : List (BitVec 64)) {u : Nat}
    (hu64 : 64 ≤ u)
    (hg0 : hdr.getD 0 0#64 = 1#64) (hg1 : hdr.getD 1 0#64 = 0#64)
    (hg2 : hdr.getD 2 0#64 = 0#64) (hg3 : hdr.getD 3 0#64 = 0#64)
    (hg4 : hdr.getD 4 0#64 = 0#64) (hg7 : hdr.getD 7 0#64 = 1#64)
    (hp0 : pool.getD 0 0#64 = 0#64) :
    IntStateWf u hdr pool tmon tcoef bnPool ∧
    IntIdealSound hdr pool tmon tcoef bnPool := by
  have h1le3u : 1 ≤ 3 * u := Nat.le_trans (by decide : 1 ≤ 3 * 64) (Nat.mul_le_mul_left 3 hu64)
  have h1le4u : 1 ≤ 4 * u := Nat.le_trans (by decide : 1 ≤ 4 * 64) (Nat.mul_le_mul_left 4 hu64)
  refine ⟨⟨by rw [hg0]; decide, by rw [hg0]; exact h1le3u, hp0,
    by rw [hg7]; decide, by rw [hg7]; exact h1le4u,
    by rw [hg1]; exact Nat.zero_le _, by rw [hg2]; decide,
    by rw [hg3]; decide, by rw [hg4]; decide,
    fun k hk => by rw [hg1] at hk; exact absurd hk (Nat.not_lt_zero _),
    fun s hs => by rw [hg2] at hs; exact absurd hs (Nat.not_lt_zero _),
    fun h hh => by rw [hg3] at hh; exact absurd hh (Nat.not_lt_zero _),
    fun t ht => by rw [hg4] at ht; exact absurd ht (Nat.not_lt_zero _)⟩,
    fun _ _ => ⟨fun s hs => by rw [hg2] at hs; exact absurd hs (Nat.not_lt_zero _),
      fun t ht => by rw [hg4] at ht; exact absurd ht (Nat.not_lt_zero _)⟩⟩

public theorem int_work_init_split {work : BitVec 64} {ws pk8 : List (BitVec 64)} {unit : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hu64 : 64 ≤ unit) (hfit : 2048 + 16 * unit ≤ ws.length) (hws58 : ws.length < 2 ^ 58)
    (hpk8 : pk8 = (((((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set 4 0#64).set
      7 1#64).set 2048 0#64).set (2048 + 9 * unit) 0#64)
    (hm : (array64 work pk8 ⋆ R) m) :
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut tail : List (BitVec 64)),
      tail.length = ws.length - (2048 + 16 * unit) ∧
      (IntWorkMem work unit hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * unit))) tail ⋆ R)) m ∧
      IntStateWf unit hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      hdr.getD 2 0#64 = 0#64 ∧ hdr.getD 3 0#64 = 0#64 ∧ hdr.getD 4 0#64 = 0#64 := by
  have hpkL : pk8.length = ws.length := by
    rw [hpk8]; simp only [List.length_set]
  have hfit' : 2048 + 16 * unit ≤ pk8.length := hpkL.symm ▸ hfit
  have h2048 : 2048 ≤ pk8.length := Nat.le_trans (Nat.le_add_right 2048 _) hfit'
  have hwm := array64_carve12 pk8 hu64 hfit' (hpkL.symm ▸ hws58) hm
  have hne := bv64_getD_set_ne
  have hsf := bv64_getD_set_self
  have hne9 : ∀ k < 2048, 2048 + 9 * unit ≠ k := fun k hk =>
    Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_add_right 2048 (9 * unit)))
  have hwsGt : ∀ k < 2048, k < ws.length := fun k hk =>
    hpkL ▸ Nat.lt_of_lt_of_le hk h2048
  have hlenS : ∀ (l : List (BitVec 64)) i v k, k < l.length → k < (l.set i v).length :=
    fun l i v _ hk => by rw [List.length_set]; exact hk
  have hg0 : (pk8.take 2048).getD 0 0#64 = 1#64 := by
    rw [hdr_take2048_getD pk8 h2048 (by decide), hpk8,
      hne _ _ _ _ (hne9 0 (by decide)), hne _ _ _ _ (by decide),
      hne _ _ _ _ (by decide), hne _ _ _ _ (by decide), hne _ _ _ _ (by decide),
      hne _ _ _ _ (by decide), hne _ _ _ _ (by decide), hsf _ _ _ (hwsGt 0 (by decide))]
  have hg1 : (pk8.take 2048).getD 1 0#64 = 0#64 := by
    rw [hdr_take2048_getD pk8 h2048 (by decide), hpk8,
      hne _ _ _ _ (hne9 1 (by decide)), hne _ _ _ _ (by decide),
      hne _ _ _ _ (by decide), hne _ _ _ _ (by decide), hne _ _ _ _ (by decide),
      hne _ _ _ _ (by decide), hsf _ _ _ (hlenS _ _ _ _ (hwsGt 1 (by decide)))]
  have hg2 : (pk8.take 2048).getD 2 0#64 = 0#64 := by
    rw [hdr_take2048_getD pk8 h2048 (by decide), hpk8,
      hne _ _ _ _ (hne9 2 (by decide)), hne _ _ _ _ (by decide),
      hne _ _ _ _ (by decide), hne _ _ _ _ (by decide), hne _ _ _ _ (by decide),
      hsf _ _ _ (hlenS _ _ _ _ (hlenS _ _ _ _ (hwsGt 2 (by decide))))]
  have hg3 : (pk8.take 2048).getD 3 0#64 = 0#64 := by
    rw [hdr_take2048_getD pk8 h2048 (by decide), hpk8,
      hne _ _ _ _ (hne9 3 (by decide)), hne _ _ _ _ (by decide),
      hne _ _ _ _ (by decide), hne _ _ _ _ (by decide),
      hsf _ _ _ (hlenS _ _ _ _ (hlenS _ _ _ _ (hlenS _ _ _ _ (hwsGt 3 (by decide)))))]
  have hg4 : (pk8.take 2048).getD 4 0#64 = 0#64 := by
    rw [hdr_take2048_getD pk8 h2048 (by decide), hpk8,
      hne _ _ _ _ (hne9 4 (by decide)), hne _ _ _ _ (by decide), hne _ _ _ _ (by decide),
      hsf _ _ _ (hlenS _ _ _ _ (hlenS _ _ _ _ (hlenS _ _ _ _ (hlenS _ _ _ _
        (hwsGt 4 (by decide))))))]
  have hg7 : (pk8.take 2048).getD 7 0#64 = 1#64 := by
    rw [hdr_take2048_getD pk8 h2048 (by decide), hpk8,
      hne _ _ _ _ (hne9 7 (by decide)), hne _ _ _ _ (by decide),
      hsf _ _ _ (hlenS _ _ _ _ (hlenS _ _ _ _ (hlenS _ _ _ _ (hlenS _ _ _ _ (hlenS _ _ _ _
        (hwsGt 7 (by decide)))))))]
  have hp0 : ((pk8.drop 2048).take (3 * unit)).getD 0 0#64 = 0#64 := by
    have h0lt : 0 < ((pk8.drop 2048).take (3 * unit)).length := by
      rw [take_drop_len rfl (u_off_le (by decide : 3 ≤ 16) hfit')]
      exact Nat.lt_of_lt_of_le (by decide : 0 < 3 * 64) (Nat.mul_le_mul_left 3 hu64)
    have h2048lt : 2048 < pk8.length :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (Nat.lt_of_lt_of_le (by decide : 0 < 16 * 64) (Nat.mul_le_mul_left 16 hu64))) hfit'
    rw [← bv64_getElem_getD0 _ h0lt rfl, List.getElem_take, List.getElem_drop,
      bv64_getElem_getD0 pk8 h2048lt (Nat.add_zero 2048), hpk8,
      hne _ _ _ _ (Nat.ne_of_gt (Nat.lt_add_of_pos_right
        (Nat.lt_of_lt_of_le (by decide : 0 < 9 * 64) (Nat.mul_le_mul_left 9 hu64)))),
      hsf _ _ _ (by simp only [List.length_set]; exact hpkL ▸ h2048lt)]
  have hst := init_state_wf ((pk8.drop (2048 + 3 * unit)).take unit)
    ((pk8.drop (2048 + 4 * unit)).take unit) ((pk8.drop (2048 + 9 * unit)).take (4 * unit))
    hu64 hg0 hg1 hg2 hg3 hg4 hg7 hp0
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    by rw [List.length_drop, hpkL], hwm, hst.1, hst.2, hg2, hg3, hg4⟩

private theorem uncarve_ex {w : BitVec 64} {xs : List (BitVec 64)} {a k b sL : Nat}
    {Pre R : Mem 64 → Prop} {m : Mem 64}
    (hx : xs.length = k) (hab : a + k = b)
    (hex : ∃ s : List (BitVec 64), s.length = sL ∧
      ((Pre ⋆ array64 (w + BitVec.ofNat 64 (8 * a)) xs) ⋆
        (array64 (w + BitVec.ofNat 64 (8 * b)) s ⋆ R)) m) :
    ∃ s' : List (BitVec 64), s'.length = k + sL ∧
      (Pre ⋆ (array64 (w + BitVec.ofNat 64 (8 * a)) s' ⋆ R)) m := by
  rcases hex with ⟨s, hsL, hm⟩
  have h1 : (Pre ⋆ ((array64 (w + BitVec.ofNat 64 (8 * a)) xs ⋆
      array64 (w + BitVec.ofNat 64 (8 * b)) s) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hap := Common.array64_split_add w (xs ++ s) a k
    (by rw [List.length_append, hx]; exact Nat.le_add_right _ _)
  rw [List.take_append_of_le_length (hx ▸ Nat.le_refl _),
    List.take_of_length_le (Nat.le_of_eq hx),
    List.drop_append_of_le_length (hx ▸ Nat.le_refl _),
    List.drop_eq_nil_of_le (Nat.le_of_eq hx), List.nil_append, hab] at hap
  rw [← hap] at h1
  exact ⟨xs ++ s, by rw [List.length_append, hx, hsL], h1⟩

private theorem uncarve_top {w : BitVec 64} {hdr : List (BitVec 64)} {sL : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hhL : hdr.length = 2048) (h8 : 8 * (2048 + sL) < 2 ^ 64)
    (hex : ∃ s : List (BitVec 64), s.length = sL ∧
      (array64 w hdr ⋆ (array64 (w + BitVec.ofNat 64 (8 * 2048)) s ⋆ R)) m) :
    ∃ ws' : List (BitVec 64), ws'.length = 2048 + sL ∧ (array64 w ws' ⋆ R) m := by
  rcases hex with ⟨s, hsL, hm⟩
  have h1 : ((array64 w hdr ⋆ array64 (w + BitVec.ofNat 64 (8 * 2048)) s) ⋆ R) m :=
    sep_cast hm (by ac_rfl)
  have hlen : (hdr ++ s).length = 2048 + sL := by rw [List.length_append, hhL, hsL]
  have hap := array64_split w (hdr ++ s) 2048 (hlen ▸ Nat.le_add_right 2048 sL)
    (hlen ▸ Nat.le_of_lt h8)
  rw [List.take_append_of_le_length (hhL ▸ Nat.le_refl _),
    List.take_of_length_le (Nat.le_of_eq hhL),
    List.drop_append_of_le_length (hhL ▸ Nat.le_refl _),
    List.drop_eq_nil_of_le (Nat.le_of_eq hhL), List.nil_append] at hap
  rw [← hap] at h1
  exact ⟨hdr ++ s, hlen, h1⟩

public theorem int_work_rejoin {work : BitVec 64} {unit wlen : Nat}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut tail : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (htailL : tail.length = wlen - (2048 + 16 * unit)) (hfit : 2048 + 16 * unit ≤ wlen)
    (hw58 : wlen < 2 ^ 58)
    (hm : (IntWorkMem work unit hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
      (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * unit))) tail ⋆ R)) m) :
    ∃ ws' : List (BitVec 64), ws'.length = wlen ∧ (array64 work ws' ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hdisj, hunion, hwm, hm2⟩
  have h1 := uncarve_ex hwm.2.2.2.2.2.2.2.2.2.2.2.1 (u_step1 15 16 unit rfl)
    ⟨tail, htailL, sep_iff.mpr ⟨m1, m2, hdisj, hunion, hwm.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hm2⟩⟩
  have h2 := uncarve_ex hwm.2.2.2.2.2.2.2.2.2.2.1 (u_step1 14 15 unit rfl) h1
  have h3 := uncarve_ex hwm.2.2.2.2.2.2.2.2.2.1 (u_step1 13 14 unit rfl) h2
  have h4 := uncarve_ex hwm.2.2.2.2.2.2.2.2.1 (u_step4 unit) h3
  have h5 := uncarve_ex hwm.2.2.2.2.2.2.2.1 (u_step1 8 9 unit rfl) h4
  have h6 := uncarve_ex hwm.2.2.2.2.2.2.1 (u_step1 7 8 unit rfl) h5
  have h7 := uncarve_ex hwm.2.2.2.2.2.1 (u_step1 6 7 unit rfl) h6
  have h8 := uncarve_ex hwm.2.2.2.2.1 (u_step1 5 6 unit rfl) h7
  have h9 := uncarve_ex hwm.2.2.2.1 (u_step1 4 5 unit rfl) h8
  have h10 := uncarve_ex hwm.2.2.1 (u_step1 3 4 unit rfl) h9
  have h11 := uncarve_ex hwm.2.1 rfl h10
  have htot : 2048 + (3 * unit + (unit + (unit + (unit + (unit + (unit + (unit +
      (4 * unit + (unit + (unit + (unit + (wlen - (2048 + 16 * unit))))))))))))) = wlen := by omega
  have h8w : 8 * wlen < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hw58 (by decide)) (by decide)
  rcases uncarve_top hwm.1 (htot.symm ▸ h8w) h11 with ⟨ws', hws'L, hmF⟩
  exact ⟨ws', hws'L.trans htot, hmF⟩

private theorem sep13_to_hptc {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m) :
    (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ (A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_of_hptc {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ (A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R)) m) :
    (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m :=
  sep_cast h (by ac_rfl)

public theorem intWorkMem_split_hptc_ro {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 3 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧ bnPool.length = 4 * unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (intPtrPool work) pool ⋆
       array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆ Rrest) m ∧
      ∀ m', (array64 work hdr ⋆ array64 (intPtrPool work) pool ⋆
          array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' := by
  have hs := intWorkMem_to_sep hm
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _,
    sep13_to_hptc hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun _ hm' => intWorkMem_of_sep hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
      hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1
      hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.1
      hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (sep13_of_hptc hm')⟩

/-! ## 2. Characteristic-0 Refutation Contradiction -/

public theorem int_cert_unsat_contradiction {unit : Nat}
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
    rw [Nat.add_zero, Nat.add_zero, hlen] at h1
    exact h1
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
  exact hnz (by simpa only [Int.ofNat_zero, Int.emod_zero] using hmod)

end LeanQbe.T.Examples.GrindCheckers.CommRing
