/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCombineProofs
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe

/-!
# `GrindCheckers.CommRing.IntCheckProofs`: Profile B Diff, Cert & Top-Level Checker WP Proofs

Coalesces Profile B's workspace/contradiction helpers and checker WP proofs (`<= std3`, `0` sorry):
* `crp_int_eval_diff_wp`
* `crp_int_check_cert_eq_wp` & `crp_int_check_cert_unsat_wp`
* `crp_int_check_words_wp` & `crp_int_check_wp`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

local fc_recipe! chk_load_hdr_ne (idx hne) := "
  refine wp_mul_add (wp_load_array64 (i := $idx) (addr_mul8_imm work $idx) (hh1L ▸ by decide)
    (sep4_1 hsep1) ?_)
  refine wp_jnz_ne (fun _ => hfail) fun $hne => ?_
"

local fc_recipe! chk_store_init (idx hlt hmem m hm) := "
  refine wp_mul_add (wp_store_array64 (addr_mul8_imm work $idx) $hlt $hmem fun $m $hm => ?_)
"

/-! ## 1. Workspace Slice, Init, Rejoin & Char-0 Contradiction Helpers -/

private theorem int_unit_of_wwords {wwords : BitVec 64} {wlen : Nat}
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
  fperm hm

private theorem u_off_le {a b n u : Nat} (hab : a ≤ b) (hfit : 2048 + b * u ≤ n) :
    2048 + a * u ≤ n :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right u hab) 2048) hfit

private theorem u_step1 (c d u : Nat) (h : c + 1 = d) :
    (2048 + c * u) + u = 2048 + d * u := by
  rw [← h, Nat.succ_mul, Nat.add_assoc]

private theorem u_step4 (u : Nat) : (2048 + 9 * u) + 4 * u = 2048 + 13 * u := by omega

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
    (by fperm hm)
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
     Common.take_drop_len (u_off_le (by decide : 3 ≤ 16) hfit),
     Common.take_drop_len (u_step1 3 4 u rfl ▸ u_off_le (by decide : 4 ≤ 16) hfit),
     Common.take_drop_len (u_step1 4 5 u rfl ▸ u_off_le (by decide : 5 ≤ 16) hfit),
     Common.take_drop_len (u_step1 5 6 u rfl ▸ u_off_le (by decide : 6 ≤ 16) hfit),
     Common.take_drop_len (u_step1 6 7 u rfl ▸ u_off_le (by decide : 7 ≤ 16) hfit),
     Common.take_drop_len (u_step1 7 8 u rfl ▸ u_off_le (by decide : 8 ≤ 16) hfit),
     Common.take_drop_len (u_step1 8 9 u rfl ▸ u_off_le (by decide : 9 ≤ 16) hfit),
     Common.take_drop_len (u_step4 u ▸ u_off_le (by decide : 13 ≤ 16) hfit),
     Common.take_drop_len (u_step1 13 14 u rfl ▸ u_off_le (by decide : 14 ≤ 16) hfit),
     Common.take_drop_len (u_step1 14 15 u rfl ▸ u_off_le (by decide : 15 ≤ 16) hfit),
     Common.take_drop_len (u_step1 15 16 u rfl ▸ hfit),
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

private theorem int_work_init_split {work : BitVec 64} {ws pk8 : List (BitVec 64)} {unit : Nat}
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
      rw [Common.take_drop_len (u_off_le (by decide : 3 ≤ 16) hfit')]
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
      array64 (w + BitVec.ofNat 64 (8 * b)) s) ⋆ R)) m := (by fperm hm)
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
    (by fperm hm)
  have hlen : (hdr ++ s).length = 2048 + sL := by rw [List.length_append, hhL, hsL]
  have hap := array64_split w (hdr ++ s) 2048 (hlen ▸ Nat.le_add_right 2048 sL)
    (hlen ▸ Nat.le_of_lt h8)
  rw [List.take_append_of_le_length (hhL ▸ Nat.le_refl _),
    List.take_of_length_le (Nat.le_of_eq hhL),
    List.drop_append_of_le_length (hhL ▸ Nat.le_refl _),
    List.drop_eq_nil_of_le (Nat.le_of_eq hhL), List.nil_append] at hap
  rw [← hap] at h1
  exact ⟨hdr ++ s, hlen, h1⟩

private theorem int_work_rejoin {work : BitVec 64} {unit wlen : Nat}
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

/-! ## 2. `crp_int_eval_diff_wp` & Certificate Checker WP Proofs -/

/-- `crp_int_eval_diff` satisfies `intEvalDiffSpec`. -/
public theorem crp_int_eval_diff_wp (Γ : Env)
    (hEval : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec)
    (hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec) :
    ∀ xs m Q X, intEvalDiffSpec xs m Q X → Func.wp Γ crp_int_eval_diff_body xs m Q X := by
  rintro ⟨prob, pwords, work, unit, pos, ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr0, pool0, tmon0, tcoef0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0,
    ps, R, hs⟩
  rcases hs with ⟨hm, hpsL, hps58, hsp0, hwf0, hideal0, hQ⟩
  refine func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_eval_diff_body crp_int_eval_diff_body
    (prob, pwords, work, unit, pos, ()) mem Q X rfl ?_
  refine intRpnKit.eval_diff_wp (fun s => Γ (bv64ToIntSym s)) (int_has_evalRpn hEval)
    (int_has_opAddSub hAdd) (prob, pwords, work, unit, pos, ()) mem Q X
    ⟨hdr0, ⟨pool0, tmon0, tcoef0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0⟩, ps, R,
      hm, hpsL, hps58, hsp0, hwf0, (intRpnKit_ideal_iff _ _).mpr hideal0,
      fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon
          st'.tmpCoef st'.ix st'.ix2 st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2, hden⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mp hideal', hext', h2,
    fun {α : Type} [inst : CommRing α] ctx => hden ⟨α, inst⟩ ctx⟩

/-- `crp_int_check_cert_eq` satisfies `intCheckCertEqSpec`. -/
public theorem crp_int_check_cert_eq_wp (Γ : Env)
    (hRpn : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec)
    (hAddSub : Γ.Has "crp_int_op_addsub" intOpAddSubSpec) :
    ∀ xs m Q X, intCheckCertEqSpec xs m Q X → Func.wp Γ crp_int_check_cert_eq_body xs m Q X := by
  rintro ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0,
    cs, R, hs⟩
  rcases hs with ⟨hm, hcsL, hcs58, hsp0, hwf0, hideal0, hQ⟩
  refine func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_check_cert_eq_body
    crp_int_check_cert_eq_body (cert, cwords, work, unit, ()) mem Q X rfl ?_
  exact intRpnKit.check_cert_eq_wp (fun s => Γ (bv64ToIntSym s)) (int_has_evalRpn hRpn)
    (int_has_opAddSub hAddSub) (cert, cwords, work, unit, ()) mem Q X
    ⟨hdr0, ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0⟩, cs, R,
      hm, hcsL, hcs58, hsp0, hwf0, (intRpnKit_ideal_iff _ _).mpr hideal0,
      fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon
          st'.tmpCoef st'.ix st'.ix2 st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm'
          fun hr {α : Type} [inst : CommRing α] ctx hhyps => hpost hr ⟨α, inst⟩ ctx hhyps⟩

/-- `crp_int_check_cert_unsat` satisfies `intCheckCertUnsatSpec`. -/
public theorem crp_int_check_cert_unsat_wp (Γ : Env)
    (hRpn : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec) :
    ∀ xs m Q X, intCheckCertUnsatSpec xs m Q X →
      Func.wp Γ crp_int_check_cert_unsat_body xs m Q X := by
  rintro ⟨(cert : BitVec 64), (cwords : BitVec 64), (work : BitVec 64), (unit : BitVec 64), ⟨⟩⟩
    mem Q X hspec
  rcases hspec with ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0,
    cs, R, hs⟩
  rcases hs with ⟨hm, hcsL, hcs58, _, hwf0, hideal0, hQ⟩
  have hmA : (IntWorkMem work unit.toNat hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20
      bp0 bnA0 bnB0 bnO0 ⋆ (array64 cert cs ⋆ R)) mem := (by fperm hm)
  have hs0 := intWorkMem_to_sep hmA
  have hp0L : pool0.length = 3 * unit.toNat := hs0.2.1
  have htm0L : tm0.length = unit.toNat := hs0.2.2.1
  have htc0L : tc0.length = unit.toNat := hs0.2.2.2.1
  have hbp0L : bp0.length = 4 * unit.toNat := hs0.2.2.2.2.2.2.2.2.1
  clear hs0 hmA
  unfold Func.wp crp_int_check_cert_unsat_body
  dsimp only [op1, op2]
  refine call_step hRpn ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0,
    cs, R, hm, Nat.le_of_eq hcsL.symm, Nat.lt_trans hcs58 (by decide), hwf0, hideal0, ?_⟩
  intro rC hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m1 hm1 hevalC
  dsimp only [vals, Tup.map, Arg.val] at hm1 hevalC ⊢
  have hfail : Q (0#64, ()) m1 :=
    hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m1 hm1
      (fun h => absurd h (by decide))
  refine wp_jnz_eq (fun _ => hfail) fun hrcNe => ?_
  obtain ⟨hwf1, hideal1, hext1, _⟩ := hevalC hrcNe
  have hm1A : (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b
      bp1 bnA1 bnB1 bnO1 ⋆ (array64 cert cs ⋆ R)) m1 := (by fperm hm1)
  have hsp1 := intWorkMem_split_hptc hm1A
  have hh1L := hsp1.1; have hp1L := hsp1.2.1
  have htm1L := hsp1.2.2.1; have htc1L := hsp1.2.2.2.1; have hbp1L := hsp1.2.2.2.2.1
  rcases hsp1.2.2.2.2.2.2.2 with ⟨R1, hsep1, _⟩
  clear hevalC hsp1 hm1A
  frecipe chk_load_hdr_ne 2 hcSp
  frecipe chk_load_hdr_ne 192 hcId
  frecipe chk_load_hdr_ne 128 hcLen
  refine wp_mul_add (wp_load_array64 (i := 64) (addr_mul8_imm work 64) (hh1L ▸ by decide)
    (sep4_1 hsep1) ?_)
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add ?_)))
  have hsp1 : hdr1.getD 2 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr1 (hh1L ▸ by decide) rfl]; exact hcSp
  have hid1 : hdr1.getD 192 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr1 (hh1L ▸ by decide) rfl]; exact hcId
  have hlen1 : hdr1.getD 128 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr1 (hh1L ▸ by decide) rfl]; exact hcLen
  have hb0Eq : hdr1[64]'(hh1L ▸ by decide) = hdr1.getD 64 0#64 :=
    bv64_getElem_getD0 hdr1 (hh1L ▸ by decide) rfl
  have hb0Lt : (hdr1.getD 64 0#64).toNat < unit.toNat := by
    have h1 := (hwf1.2.2.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
    rw [Nat.add_zero, Nat.add_zero, hlen1] at h1
    exact Nat.lt_of_lt_of_le h1 hwf1.2.2.2.2.2.1
  have hb0LtM : (hdr1[64]'(hh1L ▸ by decide)).toNat < tm1.length := by
    rw [hb0Eq, htm1L]; exact hb0Lt
  have hb0LtC : (hdr1[64]'(hh1L ▸ by decide)).toNat < tc1.length := by
    rw [hb0Eq, htc1L]; exact hb0Lt
  refine wp_mul_add (wp_load_array64 (addr_mul8_var (intPtrTmon work unit) _)
    hb0LtM (sep4_3 hsep1) ?_)
  refine wp_mul_add (wp_load_array64 (addr_mul8_var (intPtrTcoef work unit) _)
    hb0LtC (sep4_4 hsep1) ?_)
  have hm0Eq : tm1[(hdr1[64]'(hh1L ▸ by decide)).toNat]'hb0LtM =
      tm1.getD (hdr1.getD 64 0#64).toNat 0#64 := by
    rw [bv64_getElem_getD0 tm1 hb0LtM rfl, hb0Eq]
  have hm0Lt : (tm1[(hdr1[64]'(hh1L ▸ by decide)).toNat]'hb0LtM).toNat < pool1.length := by
    rw [hm0Eq]
    have hmV := (hwf1.2.2.2.2.2.2.2.2.2.1 (hdr1.getD 64 0#64).toNat
      (by
        have h1 := (hwf1.2.2.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
        rw [Nat.add_zero, Nat.add_zero, hlen1] at h1; exact h1)).1
    have h1 := hmV.2.1; have h2 := hmV.2.2; omega
  refine wp_mul_add (wp_load_array64 (addr_mul8_var (intPtrPool work) _) hm0Lt (sep4_2 hsep1) ?_)
  refine wp_jnz_ne (fun _ => hfail) fun hcP0 => ?_
  refine wp_jnz_ne (fun hcC0 => ?_) (fun _ => hfail)
  have hp0Eq : pool1.getD (tm1.getD (hdr1.getD 64 0#64).toNat 0#64).toNat 0#64 = 0#64 := by
    rw [← hm0Eq, ← bv64_getElem_getD0 pool1 hm0Lt rfl]; exact hcP0
  have hc0Ne : tc1.getD (hdr1.getD 64 0#64).toNat 0#64 ≠ 1#64 := by
    rw [← hb0Eq, ← bv64_getElem_getD0 tc1 hb0LtC rfl]; exact hcC0
  refine hQ 1#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m1 hm1
    fun _ α _ _ ctx hhyps0 =>
      int_cert_unsat_contradiction htm1L htc1L hwf1 hideal1 hsp1 hid1 hlen1
        hp0Eq hc0Ne ctx fun h hh => ?_
  rw [hext1.2.2.2.2.2.2.2.1] at hh
  rw [intExtends_hypDen hwf0 hp0L hp1L htm0L htm1L htc0L htc1L hbp0L hbp1L
    hext1 hwf1 hh ctx]
  exact hhyps0 h hh

/-! ## 3. `crp_int_check_words_wp` & `crp_int_check_wp` -/

private theorem int_has_loadHyps {Γ : Env} (h : Γ.Has "crp_int_load_hyps" intLoadHypsSpec) :
    Γ.Has "crp_int_load_hyps" intRpnKit.loadHypsSpec := by
  intro xs m Q X hs
  rcases hs with ⟨hdr, st, ps, R, hs⟩
  rcases hs with ⟨hm, h1, h2, h3, h4, h5, h6, h7, hwf, hideal, hQ⟩
  refine h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, ps, R, hm, h1, h2, h3, h4, h5, h6, h7, hwf,
    (intRpnKit_ideal_iff hdr st).mp hideal,
    fun pos hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
      hQ pos hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm'
        fun hpos => ?_⟩
  obtain ⟨a, hwf', hideal', b, c, d, e⟩ := hp hpos
  exact ⟨a, hwf', (intRpnKit_ideal_iff _ _).mpr hideal', b, c, d,
    fun ⟨α, inst⟩ ctx => @e α inst ctx⟩

private theorem int_has_evalDiff {Γ : Env} (h : Γ.Has "crp_int_eval_diff" intEvalDiffSpec) :
    Γ.Has "crp_int_eval_diff" intRpnKit.evalDiffSpec := by
  intro xs m Q X hs
  rcases hs with ⟨hdr, st, ps, R, hs⟩
  rcases hs with ⟨hm, h1, h2, h3, hwf, hideal, hQ⟩
  refine h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, ps, R, hm, h1, h2, h3, hwf,
    (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2', hden⟩ := hp hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', h2',
    fun ⟨α, inst⟩ ctx => @hden α inst ctx⟩

private theorem int_has_checkCertEq {Γ : Env}
    (h : Γ.Has "crp_int_check_cert_eq" intCheckCertEqSpec) :
    Γ.Has "crp_int_check_cert_eq" intRpnKit.checkCertEqSpec := by
  intro xs m Q X hs
  rcases hs with ⟨hdr, st, cs, R, hs⟩
  rcases hs with ⟨hm, h1, h2, h3, hwf, hideal, hQ⟩
  exact h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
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
            intHypDen ctx hdr st.pool st.tmon st.tcoef st.bnPool j = 0) → False) := by
  intro xs m Q X hs
  rcases hs with ⟨hdr, st, cs, R, hs⟩
  rcases hs with ⟨hm, h1, h2, h3, hwf, hideal, hQ⟩
  exact h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, cs, R, hm, h1, h2, h3, hwf,
    (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' hp⟩

public theorem crp_int_check_words_wp (Γ : Env)
    (hHyps : Γ.Has "crp_int_load_hyps" intLoadHypsSpec)
    (hDiff : Γ.Has "crp_int_eval_diff" intEvalDiffSpec)
    (hCertEq : Γ.Has "crp_int_check_cert_eq" intCheckCertEqSpec)
    (hCertUnsat : Γ.Has "crp_int_check_cert_unsat" intCheckCertUnsatSpec) :
    ∀ xs m Q X, intCheckWordsSpec xs m Q X → Func.wp Γ crp_int_check_words_body xs m Q X := by
  rintro ⟨(prob : BitVec 64), (pwords : BitVec 64), (cert : BitVec 64), (cwords : BitVec 64),
      (work : BitVec 64), (wwords : BitVec 64), ⟨⟩⟩ mem Q X hs
  rcases hs with ⟨ps, cs, ws, R, hm, hpsL, hcsL, hwsL, hps58, hcs58, hws58, hQ⟩
  have hfail0 : Q (0#64, ()) mem := hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
  unfold Func.wp crp_int_check_words_body
  dsimp only [op1, op2]
  refine wp_jnz_ult (fun _ => hfail0) fun hcP => ?_
  refine wp_jnz_ult (fun _ => hfail0) fun hcW => ?_
  have hp2 : 2 ≤ ps.length := hpsL.symm ▸ hcP
  have hw3072 : 3072 ≤ ws.length := hwsL.symm ▸ hcW
  obtain ⟨_, hu64, hfitW⟩ := int_unit_of_wwords hwsL hw3072 hws58
  have hp0lt : 0 < ps.length := Nat.lt_of_lt_of_le (by decide) hp2
  have hp1lt : 1 < ps.length := Nat.lt_of_lt_of_le (by decide) hp2
  refine wp_step_sub_i64 (wp_step_lshr_i64 (wp_mul_add
    (wp_load_array64 (i := 0) (addr_mul8_imm prob 0) hp0lt (sep3_1 hm) ?_)))
  refine wp_step_and_i64 (wp_jnz_ne (fun _ => hfail0) fun _ => ?_)
  refine wp_step_lshr_i64 (wp_mul_add
    (wp_load_array64 (i := 1) (addr_mul8_imm prob 1) hp1lt (sep3_1 hm) ?_))
  refine wp_step_and_i64 ?_
  have h2048lt : 2048 < ws.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
      (Nat.lt_of_lt_of_le (by decide : 0 < 16 * 64) (Nat.mul_le_mul_left 16 hu64))) hfitW
  have h9lt : 2048 + 9 * ((wwords - 2048#64) >>> (4 : Nat)).toNat < ws.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 9 ≤ 15))
        (Nat.mul_lt_mul_of_pos_right (by decide : 15 < 16)
          (Nat.lt_of_lt_of_le (by decide : 0 < 64) hu64))) 2048) hfitW
  have ha9 : work + (2048 + 9 * ((wwords - 2048) >>> 4)) * 8 =
      work + BitVec.ofNat 64
        (8 * (2048 + 9 * ((wwords - 2048#64) >>> (4 : Nat)).toNat)) := by
    have hlt64 : 2048 + 9 * ((wwords - 2048#64) >>> (4 : Nat)).toNat < 2 ^ 64 :=
      Nat.lt_trans h9lt (Nat.lt_trans hws58 (by decide))
    have hadd : ((2048 : BitVec 64) + 9 * ((wwords - 2048) >>> 4)).toNat =
        2048 + 9 * ((wwords - 2048#64) >>> (4 : Nat)).toNat := by
      change ((2048#64 : BitVec 64) + 9#64 * ((wwords - 2048#64) >>> (4 : Nat))).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_mul,
        show (2048#64 : BitVec 64).toNat = 2048 from rfl,
        show (9#64 : BitVec 64).toNat = 9 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ 2048) hlt64),
        Nat.mod_eq_of_lt hlt64]
    exact Common.addr_mul8 work _ _ hadd
  have hlt : ∀ {k}, k < 2048 → k < ws.length := fun hk => Nat.lt_trans hk h2048lt
  frecipe chk_store_init 0 (hlt (by decide)) (sep3_3 hm) m1 hm1
  frecipe chk_store_init 1 (set_lt (hlt (by decide))) hm1 m2 hm2
  frecipe chk_store_init 2 (set_lt (set_lt (hlt (by decide)))) hm2 m3 hm3
  frecipe chk_store_init 3 (set_lt (set_lt (set_lt (hlt (by decide))))) hm3 m4 hm4
  frecipe chk_store_init 4 (set_lt (set_lt (set_lt (set_lt (hlt (by decide)))))) hm4 m5 hm5
  frecipe chk_store_init 7 (set_lt (set_lt (set_lt (set_lt (set_lt (hlt (by decide))))))) hm5 m6 hm6
  frecipe chk_store_init 2048 (set_lt (set_lt (set_lt (set_lt (set_lt (set_lt h2048lt))))))
    hm6 m7 hm7
  refine wp_step_mul_i64 (wp_step_add_i64 (wp_mul_add (wp_store_array64 ha9
    (set_lt (set_lt (set_lt (set_lt (set_lt (set_lt (set_lt h9lt)))))))
    hm7 fun m8 hm8 => ?_)))
  dsimp only [Arg.val] at hm8
  have hpk8L : ((((((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set
      4 0#64).set 7 1#64).set 2048 0#64).set
      (2048 + 9 * ((wwords - 2048#64) >>> (4 : Nat)).toNat) 0#64).length = ws.length := by
    repeat rw [List.length_set]
  have hfail1 : Q (0#64, ()) m8 :=
    hQ 0#64 _ m8 hpk8L (sep3_3_back hm8) (fun h => absurd h (by decide))
  obtain ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0, tail,
    htailL, hwm0, hwf0, hideal0, hsp0, hnh0, hns0⟩ :=
    int_work_init_split hu64 hfitW hws58 rfl hm8
  have hwm0' : (intRpnKit.WorkMem work ((wwords - 2048#64) >>> (4 : Nat)).toNat hdr0
      ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0⟩ ⋆ array64 prob ps ⋆
      (array64 (work + BitVec.ofNat 64
        (8 * (2048 + 16 * ((wwords - 2048#64) >>> (4 : Nat)).toNat)))
        tail ⋆ array64 cert cs ⋆ R)) m8 := (by fperm hwm0)
  have hideal0' : intRpnKit.IdealSound hdr0
      ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0⟩ :=
    (intRpnKit_ideal_iff _ _).mpr hideal0
  have hw0Eq : ps[0]'hp0lt = ps.getD 0 0#64 := bv64_getElem_getD0 ps hp0lt rfl
  have hw1Eq : ps[1]'hp1lt = ps.getD 1 0#64 := bv64_getElem_getD0 ps hp1lt rfl
  refine wp_jnz_eq (fun hcMode0 => ?_) fun _ => ?_
  · -- Mode 0 (`RING_EQ`)
    refine wp_jnz_ne (fun _ => hfail1) fun hcN2 => ?_
    dsimp only [Arg.val] at hcMode0 hcN2
    have hmode0 : (ps.getD 0 0#64 >>> 32).toNat = 0 := by
      rw [← hw0Eq]; change (ps[0]'hp0lt >>> (32 : Nat)).toNat = 0
      have hc' : ps[0]'hp0lt >>> (32 : Nat) = 0#64 := hcMode0
      rw [hc']; rfl
    have hn2 : (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = 2 := by
      have hc' : ps[1]'hp1lt &&& 0xFFFFFFFF#64 = 2#64 := hcN2
      rw [← hw1Eq, hc']; rfl
    exact intRpnKit.check_words_mode0_wp (IntProbValid ps) "crp_int_eval_diff" Γ
      (int_has_evalDiff hDiff) prob pwords cert work ((wwords - 2048#64) >>> (4 : Nat))
      ps cs ws.length hdr0 _ _ R m8 Q X hpsL hps58 hsp0 hwf0 hideal0' hwm0'
      (fun _ _ _ _ hm' => int_work_rejoin htailL hfitW hws58 hm')
      (fun h => ⟨hp2, Or.inl ⟨hmode0, hn2,
        fun {α : Type} [inst : CommRing α] ctx => h ⟨α, inst⟩ ctx⟩⟩) hQ
  · refine wp_jnz_eq (fun hcMode1 => ?_) fun _ => ?_
    · -- Mode 1 (`IDEAL_EQ`)
      refine wp_jnz_ult (fun _ => hfail1) fun hcGe2 => ?_
      refine wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail1) fun hcLe256 => ?_)
      dsimp only [Arg.val] at hcMode1 hcGe2 hcLe256
      have hmode1 : (ps.getD 0 0#64 >>> 32).toNat = 1 := by
        rw [← hw0Eq]; change (ps[0]'hp0lt >>> (32 : Nat)).toNat = 1
        have hc' : ps[0]'hp0lt >>> (32 : Nat) = 1#64 := hcMode1
        rw [hc']; rfl
      have hn2 : 2 ≤ (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat := by
        rw [← hw1Eq]; exact hcGe2
      have hmEq : ((ps[1]'hp1lt &&& 4294967295#64) - 2#64).toNat =
          (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat - 2 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [← hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl] at hn2
          exact hn2)), show (2#64 : BitVec 64).toNat = 2 from rfl, hw1Eq]
      exact intRpnKit.check_words_mode1_wp (IntProbValid ps)
        "crp_int_load_hyps" "crp_int_eval_diff" "crp_int_check_cert_eq" Γ
        (int_has_loadHyps hHyps) (int_has_evalDiff hDiff) (int_has_checkCertEq hCertEq)
        prob pwords cert cwords work ((wwords - 2048#64) >>> (4 : Nat))
        ((ps[1]'hp1lt &&& 4294967295#64) - 2#64) ps cs ws.length hdr0 _ _ R m8 Q X
        hpsL hps58 hp2 hcsL hcs58 hcLe256 hsp0 hnh0 hns0 hwf0 hideal0' hwm0'
        (fun _ _ _ _ hm' => int_work_rejoin htailL hfitW hws58 hm')
        (fun h => ⟨hp2, Or.inr (Or.inl ⟨hmode1, hn2,
          fun {α : Type} [inst : CommRing α] ctx hhyps => by
            simpa [denoteGoalLhsK, denoteGoalRhsK, hmEq] using
              h ⟨α, inst⟩ ctx (by simpa [hmEq] using hhyps)⟩)⟩) hQ
    · refine wp_jnz_eq (fun hcMode2 => ?_) (fun _ => hfail1)
      -- Mode 2 (`IDEAL_UNSAT`)
      refine wp_jnz_ugt (fun _ => hfail1) fun hcLe256 => ?_
      dsimp only [Arg.val] at hcMode2 hcLe256
      have hmode2 : (ps.getD 0 0#64 >>> 32).toNat = 2 := by
        rw [← hw0Eq]; change (ps[0]'hp0lt >>> (32 : Nat)).toNat = 2
        have hc' : ps[0]'hp0lt >>> (32 : Nat) = 2#64 := hcMode2
        rw [hc']; rfl
      exact intRpnKit.check_words_mode2_wp (IntProbValid ps) _
        "crp_int_load_hyps" "crp_int_check_cert_unsat" Γ
        (int_has_loadHyps hHyps) (int_has_checkCertUnsat hCertUnsat)
        prob pwords cert cwords work ((wwords - 2048#64) >>> (4 : Nat))
        (ps[1]'hp1lt &&& 4294967295#64) ps cs ws.length hdr0 _ _ R m8 Q X
        hpsL hps58 hp2 hcsL hcs58 hcLe256 hsp0 hnh0 hns0 hwf0 hideal0' hwm0'
        (fun _ _ _ _ hm' => int_work_rejoin htailL hfitW hws58 hm')
        (fun hdrH _ hnhH hhypsDen hunsat =>
          ⟨hp2, Or.inr (Or.inr ⟨hmode2,
            fun {α : Type} [inst : CommRing α] [IsCharP α 0] ctx hhypsIn =>
              hunsat ctx fun h hh => by
                rw [hnhH] at hh
                exact hhypsDen ⟨α, inst⟩ ctx (by
                  simpa [hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl]
                    using hhypsIn) h hh⟩)⟩) hQ

/-- `crp_int_check` satisfies `intCheckSpec`. -/
public theorem crp_int_check_wp (Γ : Env)
    (hWords : Γ.Has "crp_int_check_words" intCheckWordsSpec) :
    ∀ xs m Q X, intCheckSpec xs m Q X → Func.wp Γ crp_int_check_body xs m Q X :=
  fun xs m Q X hspec =>
    func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_check_body crp_int_check_body xs m Q X rfl
      (crp_check_kit_wp IntProbValid (fun s => Γ (bv64ToIntSym s)) hWords xs m Q X hspec)

end LeanQbe.T.Examples.GrindCheckers.CommRing
