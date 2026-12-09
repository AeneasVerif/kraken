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

/-! ## 1. Algebraic & List-Set Helpers -/

public theorem int_eq_of_sub_eq_zero {α : Type} [CommRing α] {a b : α} (h : a - b = 0) : a = b := by
  rw [← AddCommGroup.sub_add_cancel (a := a) (b := b), h, AddCommMonoid.zero_add]

public theorem int_hdr_set_noop (l : List (BitVec 64)) (k : Nat) (hk : k < l.length) :
    l.set k (l.getD k 0#64) = l :=
  hdr_set_noop l k hk

public theorem int_pk4_full {hdr1 hdr0 : List (BitVec 64)} (hh1L : hdr1.length = 2048) :
    (((hdr1.set 65 (hdr0.getD 64 0#64)).set 129 (hdr0.getD 128 0#64)).set 193 0#64).set 2 2#64 =
    ((((((hdr1.set 65 (hdr0.getD 64 0#64)).set 129 (hdr0.getD 128 0#64)).set 193 0#64).set
      64 (hdr1.getD 64 0#64)).set 128 (hdr1.getD 128 0#64)).set 192
          (hdr1.getD 192 0#64)).set 2 2#64 := by
  let base := ((hdr1.set 65 (hdr0.getD 64 0#64)).set 129 (hdr0.getD 128 0#64)).set 193 0#64
  have hnoop : ∀ k, k < 2048 → k ≠ 65 → k ≠ 129 → k ≠ 193 → base.set k (hdr1.getD k 0#64) = base :=
    fun k hk h1 h2 h3 => by
      have hg : base.getD k 0#64 = hdr1.getD k 0#64 := by
        dsimp only [base]
        rw [bv64_getD_set_ne _ _ _ _ (Ne.symm h3), bv64_getD_set_ne _ _ _ _ (Ne.symm h2),
          bv64_getD_set_ne _ _ _ _ (Ne.symm h1)]
      rw [← hg, hdr_set_noop base k (by simp [base, hh1L]; exact hk)]
  change base.set 2 2#64 = (((base.set 64 _).set 128 _).set 192 _).set 2 2#64
  rw [hnoop 64 (by decide) (by decide) (by decide) (by decide),
    hnoop 128 (by decide) (by decide) (by decide) (by decide),
    hnoop 192 (by decide) (by decide) (by decide) (by decide)]

public theorem int_pk8_full {ws : List (BitVec 64)} {unit : BitVec 64}
    (hu58 : 2048 + 16 * unit.toNat < 2 ^ 58) :
    (((((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set 4 0#64).set 7 1#64).set
      2048 0#64).set (((2048#64 + 9#64 * unit) * 8#64).toNat / 8) 0#64 =
    (((((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set 4 0#64).set 7 1#64).set
      2048 0#64).set (2048 + 9 * unit.toNat) 0#64 := by
  have h1 : (9#64 * unit).toNat = 9 * unit.toNat := by
    rw [BitVec.toNat_mul, show (9#64 : BitVec 64).toNat = 9 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h2 : (2048#64 + 9#64 * unit).toNat = 2048 + 9 * unit.toNat := by
    rw [BitVec.toNat_add, show (2048#64 : BitVec 64).toNat = 2048 from rfl, h1,
      Nat.mod_eq_of_lt (by omega)]
  rw [bv64_mul8_div8 _ (by omega), h2]

/-! ## 2. Workspace Slice, Init & Rejoin Helpers -/

public theorem int_array64_split_add (p : BitVec 64) (ws : List (BitVec 64)) (a k : Nat)
    (hk : k ≤ ws.length) (h : 8 * (a + ws.length) < 2 ^ 64) :
    array64 (p + BitVec.ofNat 64 (8 * a)) ws =
      (array64 (p + BitVec.ofNat 64 (8 * a)) (ws.take k) ⋆
       array64 (p + BitVec.ofNat 64 (8 * (a + k))) (ws.drop k)) := by
  have h1 := array64_split (p + BitVec.ofNat 64 (8 * a)) ws k hk (by omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add] at h1

public theorem int_unit_of_wwords {wwords : BitVec 64} {wlen : Nat}
    (hwsL : wlen = wwords.toNat) (hw3072 : 3072 ≤ wlen) (hws58 : wlen < 2 ^ 58) :
    let unit := (wwords - 2048#64) >>> (4 : Nat)
    unit.toNat = (wlen - 2048) / 16 ∧ 64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat ≤ wlen := by
  intro unit
  have hu : unit.toNat = (wlen - 2048) / 16 := by
    dsimp only [unit]; rw [BitVec.toNat_ushiftRight,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [show (2048#64 : BitVec 64).toNat =
          2048 from rfl]; omega)),
      show (2048#64 : BitVec 64).toNat = 2048 from rfl, Nat.shiftRight_eq_div_pow]; omega
  exact ⟨hu, by omega, by omega⟩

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
  have hpkL : pk8.length = ws.length := by rw [hpk8]; simp
  have hsp : ∀ a k, a + k ≤ pk8.length →
      array64 (work + BitVec.ofNat 64 (8 * a)) (pk8.drop a) =
        (array64 (work + BitVec.ofNat 64 (8 * a)) ((pk8.drop a).take k) ⋆
         array64 (work + BitVec.ofNat 64 (8 * (a + k))) (pk8.drop (a + k))) := fun a k hak => by
    have h := int_array64_split_add work (pk8.drop a) a k (by simp; omega) (by simp; omega)
    rwa [List.drop_drop] at h
  let hdr := pk8.take 2048; let pool := (pk8.drop 2048).take (3 * unit)
  let tmon := (pk8.drop (2048 + 3 * unit)).take unit; let tcoef :=
      (pk8.drop (2048 + 4 * unit)).take unit
  let tmpMon := (pk8.drop (2048 + 5 * unit)).take unit; let tmpCoef :=
      (pk8.drop (2048 + 6 * unit)).take unit
  let ix := (pk8.drop (2048 + 7 * unit)).take unit; let ix2 :=
      (pk8.drop (2048 + 8 * unit)).take unit
  let bnPool := (pk8.drop (2048 + 9 * unit)).take (4 * unit);
      let bnA := (pk8.drop (2048 + 13 * unit)).take unit
  let bnB := (pk8.drop (2048 + 14 * unit)).take unit; let bnOut :=
      (pk8.drop (2048 + 15 * unit)).take unit
  let tail := pk8.drop (2048 + 16 * unit)
  have hm1 : ((array64 work hdr ⋆ array64 (work + BitVec.ofNat 64 (8 * 2048)) pool ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 3 * unit))) tmon ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 4 * unit))) tcoef ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 5 * unit))) tmpMon ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 6 * unit))) tmpCoef ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 7 * unit))) ix ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) ix2 ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 9 * unit))) bnPool ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 13 * unit))) bnA ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 14 * unit))) bnB ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 15 * unit))) bnOut) ⋆
      (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * unit))) tail ⋆ R)) m := by
    rw [array64_split work pk8 2048 (by omega) (by omega), hsp 2048 (3 * unit) (by omega),
      hsp (2048 + 3 * unit) unit (by omega), show 2048 + 3 * unit + unit = 2048 + 4 * unit by omega,
      hsp (2048 + 4 * unit) unit (by omega), show 2048 + 4 * unit + unit = 2048 + 5 * unit by omega,
      hsp (2048 + 5 * unit) unit (by omega), show 2048 + 5 * unit + unit = 2048 + 6 * unit by omega,
      hsp (2048 + 6 * unit) unit (by omega), show 2048 + 6 * unit + unit = 2048 + 7 * unit by omega,
      hsp (2048 + 7 * unit) unit (by omega), show 2048 + 7 * unit + unit = 2048 + 8 * unit by omega,
      hsp (2048 + 8 * unit) unit (by omega), show 2048 + 8 * unit + unit = 2048 + 9 * unit by omega,
      hsp (2048 + 9 * unit) (4 * unit) (by omega), show 2048 + 9 * unit + 4 * unit =
          2048 + 13 * unit by omega,
      hsp (2048 + 13 * unit) unit (by omega), show 2048 + 13 * unit + unit =
          2048 + 14 * unit by omega,
      hsp (2048 + 14 * unit) unit (by omega), show 2048 + 14 * unit + unit =
          2048 + 15 * unit by omega,
      hsp (2048 + 15 * unit) unit (by omega), show 2048 + 15 * unit + unit =
          2048 + 16 * unit by omega] at hm
    simp only [Std.ExtHashMap.sep_assoc] at hm ⊢; exact hm
  have hwm : (IntWorkMem work unit hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
      (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * unit))) tail ⋆ R)) m := by
    rcases sep_iff.mp hm1 with ⟨m1, m2, hdisj, hunion, hm1', hm2'⟩
    exact sep_iff.mpr ⟨m1, m2, hdisj, hunion,
      ⟨by simp [hdr]; omega, by simp [pool]; omega, by simp [tmon]; omega, by simp [tcoef]; omega,
       by simp [tmpMon]; omega, by simp [tmpCoef]; omega, by simp [ix]; omega, by simp [ix2]; omega,
       by simp [bnPool]; omega, by simp [bnA]; omega, by simp [bnB]; omega, by simp [bnOut]; omega,
       hu64, by omega, hm1'⟩, hm2'⟩
  have hhdrGet : ∀ k < 2048, hdr.getD k 0#64 = pk8.getD k 0#64 := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hdr]; omega),
      List.getElem?_eq_getElem (by omega : k < pk8.length), Option.getD_some, Option.getD_some]
    simp [hdr]
  have hne := bv64_getD_set_ne; have hsf := bv64_getD_set_self
  have hne9 : ∀ k < 2048, 2048 + 9 * unit ≠ k := fun k hk =>
    Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_add_right 2048 (9 * unit)))
  have hg0 : hdr.getD 0 0#64 = 1#64 := by
    rw [hhdrGet 0 (by decide), hpk8, hne _ _ _ _ (hne9 0 (by decide)),
      hne _ _ _ _ (by decide), hne _ _ _ _ (by decide), hne _ _ _ _ (by decide),
      hne _ _ _ _ (by decide), hne _ _ _ _ (by decide), hne _ _ _ _ (by decide),
      hsf _ _ _ (by omega)]
  have hg1 : hdr.getD 1 0#64 = 0#64 := by
    rw [hhdrGet 1 (by decide), hpk8, hne _ _ _ _ (hne9 1 (by decide)),
      hne _ _ _ _ (by decide), hne _ _ _ _ (by decide), hne _ _ _ _ (by decide),
      hne _ _ _ _ (by decide), hne _ _ _ _ (by decide), hsf _ _ _ (by simp; omega)]
  have hg2 : hdr.getD 2 0#64 = 0#64 := by
    rw [hhdrGet 2 (by decide), hpk8, hne _ _ _ _ (hne9 2 (by decide)),
      hne _ _ _ _ (by decide), hne _ _ _ _ (by decide), hne _ _ _ _ (by decide),
      hne _ _ _ _ (by decide), hsf _ _ _ (by simp; omega)]
  have hg3 : hdr.getD 3 0#64 = 0#64 := by
    rw [hhdrGet 3 (by decide), hpk8, hne _ _ _ _ (hne9 3 (by decide)),
      hne _ _ _ _ (by decide), hne _ _ _ _ (by decide), hne _ _ _ _ (by decide),
      hsf _ _ _ (by simp; omega)]
  have hg4 : hdr.getD 4 0#64 = 0#64 := by
    rw [hhdrGet 4 (by decide), hpk8, hne _ _ _ _ (hne9 4 (by decide)),
      hne _ _ _ _ (by decide), hne _ _ _ _ (by decide), hsf _ _ _ (by simp; omega)]
  have hg7 : hdr.getD 7 0#64 = 1#64 := by
    rw [hhdrGet 7 (by decide), hpk8, hne _ _ _ _ (hne9 7 (by decide)),
      hne _ _ _ _ (by decide), hsf _ _ _ (by simp; omega)]
  have hp0 : pool.getD 0 0#64 = 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [pool]; omega),
      Option.getD_some]
    simp only [pool, List.getElem_take, List.getElem_drop, Nat.add_zero]
    rw [bv64_getElem_getD0 pk8 (by omega) rfl, hpk8, hne _ _ _ _ (by omega),
      hsf _ _ _ (by simp; omega)]
  refine ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut, tail,
    by simp [tail, hpkL], hwm,
    ⟨by rw [hg0]; decide, by rw [hg0]; simp; omega, hp0, by rw [hg7]; decide, by
        rw [hg7]; simp;
        omega,
     by rw [hg1]; simp, by rw [hg2]; decide, by rw [hg3]; decide, by rw [hg4]; decide,
     fun k hk => by rw [hg1] at hk; simp at hk, fun s hs => by rw [hg2] at hs; simp at hs,
     fun h hh => by rw [hg3] at hh; simp at hh, fun t ht => by rw [hg4] at ht; simp at ht⟩,
    fun _ _ => ⟨fun s hs => by rw [hg2] at hs; simp at hs,
      fun t ht => by rw [hg4] at ht; simp at ht⟩, hg2, hg3, hg4⟩

public theorem int_work_rejoin {work : BitVec 64} {unit wlen : Nat}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut tail : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (htailL : tail.length = wlen - (2048 + 16 * unit)) (hfit : 2048 + 16 * unit ≤ wlen)
    (hw58 : wlen < 2 ^ 58)
    (hm : (IntWorkMem work unit hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
      (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * unit))) tail ⋆ R)) m) :
    ∃ ws' : List (BitVec 64), ws'.length = wlen ∧ (array64 work ws' ⋆ R) m := by
  have _ := hw58
  rcases sep_iff.mp hm with ⟨m1, m2, hdisj, hunion, hwm, hm2⟩
  rcases hwm with ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hbpL, hbaL, hbbL, hboL,
    _, _, hsep⟩
  let ws' := hdr ++ pool ++ tmon ++ tcoef ++ tmpMon ++ tmpCoef ++ ix ++ ix2 ++
    bnPool ++ bnA ++ bnB ++ bnOut ++ tail
  have hlen : ws'.length = wlen := by
    simp [ws', hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hbpL, hbaL, hbbL, hboL, htailL]
    omega
  have hsplit : array64 work ws' =
      (array64 work hdr ⋆ array64 (work + BitVec.ofNat 64 (8 * 2048)) pool ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 3 * unit))) tmon ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 4 * unit))) tcoef ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 5 * unit))) tmpMon ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 6 * unit))) tmpCoef ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 7 * unit))) ix ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) ix2 ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 9 * unit))) bnPool ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 13 * unit))) bnA ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 14 * unit))) bnB ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 15 * unit))) bnOut ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * unit))) tail) := by
    dsimp only [ws']
    repeat rw [array64_append]
    simp only [List.length_append, hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L,
      hbpL, hbaL, hbbL, hboL]
    have e4 : 2048 + 3 * unit + unit = 2048 + 4 * unit := by omega
    have e5 : 2048 + 4 * unit + unit = 2048 + 5 * unit := by omega
    have e6 : 2048 + 5 * unit + unit = 2048 + 6 * unit := by omega
    have e7 : 2048 + 6 * unit + unit = 2048 + 7 * unit := by omega
    have e8 : 2048 + 7 * unit + unit = 2048 + 8 * unit := by omega
    have e9 : 2048 + 8 * unit + unit = 2048 + 9 * unit := by omega
    have e13 : 2048 + 9 * unit + 4 * unit = 2048 + 13 * unit := by omega
    have e14 : 2048 + 13 * unit + unit = 2048 + 14 * unit := by omega
    have e15 : 2048 + 14 * unit + unit = 2048 + 15 * unit := by omega
    have e16 : 2048 + 15 * unit + unit = 2048 + 16 * unit := by omega
    rw [e4, e5, e6, e7, e8, e9, e13, e14, e15, e16]
  refine ⟨ws', hlen, ?_⟩
  rw [hsplit]
  have htot := sep_iff.mpr ⟨m1, m2, hdisj, hunion, hsep, hm2⟩
  simpa only [Std.ExtHashMap.sep_assoc] using htot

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
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩ := intWorkMem_to_sep hm
  let tailP : Mem 64 → Prop :=
    array64 (intPtrTmpMon work unit) tmpMon ⋆ array64 (intPtrTmpCoef work unit) tmpCoef ⋆
    array64 (intPtrIx work unit) ix ⋆ array64 (intPtrIx2 work unit) ix2 ⋆
    array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA ⋆
    array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆ R
  refine ⟨h1, h2, h3, h4, h9, h13, h14, tailP, ?_, fun m' hm' => ?_⟩
  · simp only [tailP, sep_assoc] at hsep ⊢; exact hsep
  · refine intWorkMem_of_sep h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ?_
    simp only [tailP, sep_assoc] at hm' ⊢; exact hm'

/-! ## 3. Pure Stack-Setup, Extension & Certificate Finish Helpers -/

public theorem int_reset_sp0 {unit : Nat} {hdr pool tmon tcoef bnPool : List (BitVec 64)}
    (hhL : hdr.length = 2048) (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool) :
    let hdr' := hdr.set 2 0#64
    IntStateWf unit hdr' pool tmon tcoef bnPool ∧ IntIdealSound hdr' pool tmon tcoef bnPool ∧
    hdr'.getD 2 0#64 = 0#64 ∧ hdr'.getD 3 0#64 = hdr.getD 3 0#64 ∧ hdr'.getD 4 0#64 =
        hdr.getD 4 0#64 ∧
    (∀ h < (hdr.getD 3 0#64).toNat, ∀ {α : Type} [CommRing α] (ctx : Context α),
      intHypDen ctx hdr' pool tmon tcoef bnPool h = intHypDen ctx hdr pool tmon tcoef bnPool h) :=
          by
  intro hdr'
  have hg2 : hdr'.getD 2 0#64 = 0#64 := bv64_getD_set_self _ _ _ (by rw [hhL]; decide)
  have hgOth : ∀ u, u ≠ 2 → hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u hu =>
    bv64_getD_set_ne _ _ _ _ (Ne.symm hu)
  have hge3 : ∀ u, 3 ≤ u → hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u hu =>
    hgOth u (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hu))
  have hg0 := hgOth 0 (by decide); have hg1 := hgOth 1 (by decide)
  have hg3 := hge3 3 (Nat.le_refl 3); have hg4 := hge3 4 (by decide); have hg7 := hge3 7 (by decide)
  have hwf' : IntStateWf unit hdr' pool tmon tcoef bnPool :=
    ⟨by rw [hg0]; exact hwf.1, by rw [hg0]; exact hwf.2.1, hwf.2.2.1,
     by rw [hg7]; exact hwf.2.2.2.1, by rw [hg7]; exact hwf.2.2.2.2.1,
     by rw [hg1]; exact hwf.2.2.2.2.2.1, by rw [hg2]; decide,
     by rw [hg3]; exact hwf.2.2.2.2.2.2.2.1,
     by rw [hg4]; exact hwf.2.2.2.2.2.2.2.2.1,
     fun k hk => by rw [hg0, hg7]; rw [hg1] at hk; exact hwf.2.2.2.2.2.2.2.2.2.1 k hk,
     fun s hs => by rw [hg2] at hs; simp at hs,
     fun h hh => by
       rw [hg3] at hh
       rw [hge3 (256 + h) (Nat.le_trans (by decide) (Nat.le_add_right 256 h)),
         hge3 (512 + h) (Nat.le_trans (by decide) (Nat.le_add_right 512 h)), hg1]
       exact hwf.2.2.2.2.2.2.2.2.2.2.2.1 h hh,
     fun t ht => by
       rw [hg4] at ht
       rw [hge3 (768 + t) (Nat.le_trans (by decide) (Nat.le_add_right 768 t)),
         hge3 (1280 + t) (Nat.le_trans (by decide) (Nat.le_add_right 1280 t)), hg1]
       exact hwf.2.2.2.2.2.2.2.2.2.2.2.2 t ht⟩
  have hhyp : ∀ h < (hdr.getD 3 0#64).toNat, ∀ {α : Type} [CommRing α] (ctx : Context α),
      intHypDen ctx hdr' pool tmon tcoef bnPool h = intHypDen ctx hdr pool tmon tcoef bnPool h :=
    fun h _ _ _ ctx => by
      unfold intHypDen
      rw [hge3 (256 + h) (Nat.le_trans (by decide) (Nat.le_add_right 256 h)),
        hge3 (512 + h) (Nat.le_trans (by decide) (Nat.le_add_right 512 h))]
  have hideal' : IntIdealSound hdr' pool tmon tcoef bnPool := fun ctx hhyps => by
    have h0 : ∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0 :=
      fun h hh => by rw [← hhyp h hh ctx]; exact hhyps h (by rw [hg3]; exact hh)
    refine ⟨fun s hs => by rw [hg2] at hs; simp at hs, fun t ht => ?_⟩
    rw [hg4] at ht; unfold intStepDen
    rw [hge3 (768 + t) (Nat.le_trans (by decide) (Nat.le_add_right 768 t)),
      hge3 (1280 + t) (Nat.le_trans (by decide) (Nat.le_add_right 1280 t))]
    exact (hideal ctx h0).2 t ht
  exact ⟨hwf', hideal', hg2, hg3, hg4, hhyp⟩

private theorem int_sub2_getD_ne (hdr : List (BitVec 64)) (b0 len0 b1 len1 id0 id1 : BitVec 64)
    (u : Nat) (h2 : u ≠ 2) (h64 : u ≠ 64) (h65 : u ≠ 65) (h128 : u ≠ 128) (h129 : u ≠ 129)
    (h192 : u ≠ 192) (h193 : u ≠ 193) :
    (((((((hdr.set 65 b1).set 129 len1).set 193 id1).set 64 b0).set 128 len0).set
      192 id0).set 2 2#64).getD u 0#64 = hdr.getD u 0#64 := by
  rw [bv64_getD_set_ne _ _ _ _ (Ne.symm h2), bv64_getD_set_ne _ _ _ _ (Ne.symm h192),
    bv64_getD_set_ne _ _ _ _ (Ne.symm h128), bv64_getD_set_ne _ _ _ _ (Ne.symm h64),
    bv64_getD_set_ne _ _ _ _ (Ne.symm h193), bv64_getD_set_ne _ _ _ _ (Ne.symm h129),
    bv64_getD_set_ne _ _ _ _ (Ne.symm h65)]

public theorem int_setup_sub2 {unit : Nat} {hdr pool tmon tcoef bnPool : List (BitVec 64)}
    {b0 len0 b1 len1 id0 id1 : BitVec 64}
    (hhL : hdr.length = 2048) (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool)
    (hb0 : b0.toNat + len0.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hb1 : b1.toNat + len1.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hi0 : id0 = 0#64 ∨ id0 = 1#64) (hi1 : id1 = 0#64 ∨ id1 = 1#64)
    (hs0 : ∀ {α : Type} [CommRing α] (ctx : Context α),
      (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) →
      id0 = 1#64 → polyDenB ctx pool bnPool (polySlice tmon tcoef b0.toNat len0.toNat) = 0)
    (hs1 : ∀ {α : Type} [CommRing α] (ctx : Context α),
      (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) →
      id1 = 1#64 → polyDenB ctx pool bnPool (polySlice tmon tcoef b1.toNat len1.toNat) = 0) :
    let hdr' := ((((((hdr.set 65 b1).set 129 len1).set 193 id1).set 64 b0).set 128 len0).set
      192 id0).set 2 2#64
    IntStateWf unit hdr' pool tmon tcoef bnPool ∧ IntIdealSound hdr' pool tmon tcoef bnPool ∧
    hdr'.getD 2 0#64 = 2#64 ∧ hdr'.getD 3 0#64 = hdr.getD 3 0#64 ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx hdr' pool tmon tcoef bnPool 0 =
        polyDenB ctx pool bnPool (polySlice tmon tcoef b0.toNat len0.toNat)) ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx hdr' pool tmon tcoef bnPool 1 =
        polyDenB ctx pool bnPool (polySlice tmon tcoef b1.toNat len1.toNat)) := by
  intro hdr'
  obtain ⟨hcore, hg1, hg2, hg7, hg64, hg128, hg192, hg65, hg129, hg193⟩ :=
    hdr_set7_sub2_slots (hdr1 := hdr) (v1 := b1) (v2 := len1) (v3 := id1) (v4 := b0)
      (v5 := len0) (v6 := id0) hhL
  obtain ⟨hg0, hg3, hg4, hhypEq, hstepEq⟩ := hcore
  have hwf' : IntStateWf unit hdr' pool tmon tcoef bnPool :=
    ⟨by rw [hg0]; exact hwf.1, by rw [hg0]; exact hwf.2.1, hwf.2.2.1,
     by rw [hg7]; exact hwf.2.2.2.1, by rw [hg7]; exact hwf.2.2.2.2.1,
     by rw [hg1]; exact hwf.2.2.2.2.2.1, by rw [hg2]; decide,
     by rw [hg3]; exact hwf.2.2.2.2.2.2.2.1, by rw [hg4]; exact hwf.2.2.2.2.2.2.2.2.1,
     fun k hk => by rw [hg0, hg7]; rw [hg1] at hk; exact hwf.2.2.2.2.2.2.2.2.2.1 k hk,
     fun s hs => by
       rw [hg2] at hs; rw [hg1]
       rcases (show s = 0 ∨ s = 1 by simp at hs; omega) with rfl | rfl
       · rw [Nat.add_zero, Nat.add_zero, Nat.add_zero, hg64, hg128, hg192]; exact ⟨hb0, hi0⟩
       · rw [show 64 + 1 = 65 from rfl, show 128 + 1 = 129 from rfl, show 192 + 1 = 193 from rfl,
           hg65, hg129, hg193]; exact ⟨hb1, hi1⟩,
     fun h hh => by
       rw [hg3] at hh; rw [(hhypEq h).1, (hhypEq h).2, hg1]
       exact hwf.2.2.2.2.2.2.2.2.2.2.2.1 h hh,
     fun t ht => by
       rw [hg4] at ht; rw [(hstepEq t).1, (hstepEq t).2, hg1]
       exact hwf.2.2.2.2.2.2.2.2.2.2.2.2 t ht⟩
  have hideal' : IntIdealSound hdr' pool tmon tcoef bnPool := fun ctx hhyps => by
    have h0 : ∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0 :=
      fun h hh => by
        have h1 := hhyps h (by rw [hg3]; exact hh)
        unfold intHypDen at h1 ⊢; rwa [(hhypEq h).1, (hhypEq h).2] at h1
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2] at hs
      rcases (show s = 0 ∨ s = 1 by simp at hs; omega) with rfl | rfl
      · unfold intStkDen; simp only [Nat.add_zero] at hid ⊢
        rw [hg192] at hid; rw [hg64, hg128]; exact hs0 ctx h0 hid
      · unfold intStkDen; rw [show 192 + 1 = 193 from rfl, hg193] at hid
        rw [show 64 + 1 = 65 from rfl, show 128 + 1 = 129 from rfl, hg65, hg129]
        exact hs1 ctx h0 hid
    · rw [hg4] at ht; unfold intStepDen
      rw [(hstepEq t).1, (hstepEq t).2]; exact (hideal ctx h0).2 t ht
  exact ⟨hwf', hideal', hg2, hg3,
    fun ctx => by unfold intStkDen; simp only [Nat.add_zero]; rw [hg64, hg128],
    fun ctx => by
      unfold intStkDen; rw [show 64 + 1 = 65 from rfl, show 128 + 1 = 129 from rfl,
        hg65, hg129]⟩

private theorem int_extends_hdr_eq {h0 p0 tm0 tc0 bp0 h1 h1' p1 tm1 tc1 bp1 : List (BitVec 64)}
    (e1 : IntExtends h0 p0 tm0 tc0 bp0 h1 p1 tm1 tc1 bp1)
    (hg : ∀ u, u = 0 ∨ u = 1 ∨ u = 3 ∨ u = 4 ∨ u = 7 ∨ 256 ≤ u →
      h1'.getD u 0#64 = h1.getD u 0#64) :
    IntExtends h0 p0 tm0 tc0 bp0 h1' p1 tm1 tc1 bp1 :=
  ⟨by rw [hg 0 (by decide)]; exact e1.1, by rw [hg 1 (by decide)]; exact e1.2.1,
   by rw [hg 7 (by decide)]; exact e1.2.2.1, e1.2.2.2.1, e1.2.2.2.2.1, e1.2.2.2.2.2.1,
   e1.2.2.2.2.2.2.1, by rw [hg 3 (by decide)]; exact e1.2.2.2.2.2.2.2.1,
   by rw [hg 4 (by decide)]; exact e1.2.2.2.2.2.2.2.2.1,
   fun h hh => by
     rw [hg (256 + h) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.le_add_right 256 h)))))),
       hg (512 + h) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
         (Nat.le_trans (by decide) (Nat.le_add_right 512 h)))))))]
     exact e1.2.2.2.2.2.2.2.2.2.1 h hh,
   fun t ht => by
     rw [hg (768 + t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
         (Nat.le_trans (by decide) (Nat.le_add_right 768 t))))))),
       hg (1280 + t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
         (Nat.le_trans (by decide) (Nat.le_add_right 1280 t)))))))]
     exact e1.2.2.2.2.2.2.2.2.2.2 t ht⟩

public theorem int_extends_set2 {h0 p0 tm0 tc0 bp0 h1 p1 tm1 tc1 bp1 : List (BitVec 64)}
    (e1 : IntExtends h0 p0 tm0 tc0 bp0 h1 p1 tm1 tc1 bp1) (v : BitVec 64) :
    IntExtends h0 p0 tm0 tc0 bp0 (h1.set 2 v) p1 tm1 tc1 bp1 :=
  int_extends_hdr_eq e1 fun u hu => bv64_getD_set_ne _ _ _ _ (by omega)

public theorem int_extends_sub2 {h0 p0 tm0 tc0 bp0 h1 p1 tm1 tc1 bp1 : List (BitVec 64)}
    {b0 len0 b1 len1 id0 id1 : BitVec 64}
    (e1 : IntExtends h0 p0 tm0 tc0 bp0 h1 p1 tm1 tc1 bp1) :
    IntExtends h0 p0 tm0 tc0 bp0
      (((((((h1.set 65 b1).set 129 len1).set 193 id1).set 64 b0).set 128 len0).set
        192 id0).set 2 2#64) p1 tm1 tc1 bp1 :=
  int_extends_hdr_eq e1 fun u hu =>
    int_sub2_getD_ne h1 b0 len0 b1 len1 id0 id1 u
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

public theorem int_cert_eq_finish {unit : Nat}
    {hdr0 pool0 tm0 tc0 bp0 pkR hdr1 pool1 tm1 tc1 bp1 pk4 hdr2 tm2 tc2 bp2 : List (BitVec 64)}
    (hp0L : pool0.length = 3 * unit) (hp1L : pool1.length = 3 * unit)
    (htm0L : tm0.length = unit) (htm1L : tm1.length = unit)
    (htc0L : tc0.length = unit) (htc1L : tc1.length = unit)
    (hbp0L : bp0.length = 4 * unit) (hbp1L : bp1.length = 4 * unit)
    (hwf0 : IntStateWf unit hdr0 pool0 tm0 tc0 bp0) (hwfR : IntStateWf unit pkR pool0 tm0 tc0 bp0)
    (hwf1 : IntStateWf unit hdr1 pool1 tm1 tc1 bp1) (hideal1 : IntIdealSound hdr1 pool1 tm1 tc1 bp1)
    (hext1 : IntExtends pkR pool0 tm0 tc0 bp0 hdr1 pool1 tm1 tc1 bp1) (hpkR' : pkR =
        hdr0.set 2 0#64)
    (hsp0 : hdr0.getD 2 0#64 = 1#64) (hnhR : pkR.getD 3 0#64 = hdr0.getD 3 0#64)
    (hhypR : ∀ h < (hdr0.getD 3 0#64).toNat, ∀ {α : Type} [CommRing α] (ctx : Context α),
      intHypDen ctx pkR pool0 tm0 tc0 bp0 h = intHypDen ctx hdr0 pool0 tm0 tc0 bp0 h)
    (hsp1 : hdr1.getD 2 0#64 = 1#64) (hid1 : hdr1.getD 192 0#64 = 1#64)
    (hspS : pk4.getD 2 0#64 = 2#64) (hlen0 : hdr2.getD 128 0#64 = 0#64)
    (hstkS0 : ∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx pk4 pool1 tm1 tc1 bp1 0 =
        polyDenB ctx pool1 bp1 (polySlice tm1 tc1 (hdr1.getD 64 0#64).toNat
            (hdr1.getD 128 0#64).toNat))
    (hstkS1 : ∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx pk4 pool1 tm1 tc1 bp1 1 =
        polyDenB ctx pool1 bp1 (polySlice tm1 tc1 (hdr0.getD 64 0#64).toNat
            (hdr0.getD 128 0#64).toNat))
    (hsubFDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx hdr2 pool1 tm2 tc2 bp2 ((pk4.getD 2 0#64).toNat - 2) =
        if (1 : Val i64) ≠ 0#64 then
          intStkDen ctx pk4 pool1 tm1 tc1 bp1 ((pk4.getD 2 0#64).toNat - 2) -
            intStkDen ctx pk4 pool1 tm1 tc1 bp1 ((pk4.getD 2 0#64).toNat - 1)
        else
          intStkDen ctx pk4 pool1 tm1 tc1 bp1 ((pk4.getD 2 0#64).toNat - 2) +
            intStkDen ctx pk4 pool1 tm1 tc1 bp1 ((pk4.getD 2 0#64).toNat - 1)) :
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      (∀ h < (hdr0.getD 3 0#64).toNat, intHypDen ctx hdr0 pool0 tm0 tc0 bp0 h = 0) →
      intStkDen ctx hdr0 pool0 tm0 tc0 bp0 0 = 0 := by
  intro α _ ctx hhyps0
  have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat, intHypDen ctx hdr1 pool1 tm1 tc1 bp1 h = 0 := by
    intro h hh; rw [hext1.2.2.2.2.2.2.2.1, hnhR] at hh
    rw [intExtends_hypDen hwfR hp0L hp1L htm0L htm1L htc0L htc1L hbp0L hbp1L hext1 hwf1
      (by rw [hnhR]; exact hh) ctx, hhypR h hh ctx]; exact hhyps0 h hh
  have hcert0 : intStkDen ctx hdr1 pool1 tm1 tc1 bp1 0 = 0 :=
      (hideal1 ctx hhyps1).1 0 (by rw [hsp1]; decide) hid1
  have hdf := hsubFDen ctx; rw [hspS] at hdf
  simp only [show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.sub_self,
      show 2 - 1 = 1 from rfl] at hdf
  have hdf' : intStkDen ctx hdr2 pool1 tm2 tc2 bp2 0 =
      intStkDen ctx pk4 pool1 tm1 tc1 bp1 0 - intStkDen ctx pk4 pool1 tm1 tc1 bp1 1 := by
    split at hdf
    · exact hdf
    · rename_i hne; exact absurd (by decide) hne
  have hz2 : intStkDen ctx hdr2 pool1 tm2 tc2 bp2 0 = 0 := by
    unfold intStkDen; simp only [Nat.add_zero, hlen0, show (0#64 : BitVec 64).toNat = 0 from rfl,
        polySlice_zero, polyDenB]
  rw [hz2, hstkS0 ctx, hstkS1 ctx] at hdf'
  have hc0' : polyDenB ctx pool1 bp1 (polySlice tm1 tc1 (hdr1.getD 64 0#64).toNat
      (hdr1.getD 128 0#64).toNat) = 0 := hcert0
  rw [hc0'] at hdf'
  have hg0 : polyDenB ctx pool1 bp1 (polySlice tm1 tc1 (hdr0.getD 64 0#64).toNat
      (hdr0.getD 128 0#64).toNat) = 0 :=
    (int_eq_of_sub_eq_zero hdf'.symm).symm
  rwa [intExtends_polyDenB hwfR hp0L hp1L htm0L htm1L htc0L htc1L hbp0L hbp1L hext1 hwf1
    (by rw [hpkR', bv64_getD_set_ne _ _ _ _ (by omega)]
        simpa only [Nat.add_zero] using (hwf0.2.2.2.2.2.2.2.2.2.2.1 0 (by
            rw [hsp0];
            decide)).1) ctx] at hg0

public theorem int_cert_unsat_contradiction {unit : Nat} {hdr pool tmon tcoef bnPool : List
    (BitVec 64)}
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool) (hideal : IntIdealSound hdr pool tmon tcoef
        bnPool)
    (hsp : hdr.getD 2 0#64 = 1#64) (hid : hdr.getD 192 0#64 = 1#64) (hlen : hdr.getD 128 0#64 =
        1#64)
    (hp0 : pool.getD (tmon.getD (hdr.getD 64 0#64).toNat 0#64).toNat 0#64 = 0#64)
    (hc0Ne : tcoef.getD (hdr.getD 64 0#64).toNat 0#64 ≠ 1#64) :
    ∀ {α : Type} [CommRing α] [IsCharP α 0] (ctx : Context α),
      (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) → False := by
  have hb0Lt : (hdr.getD 64 0#64).toNat < (hdr.getD 1 0#64).toNat := by
    have h1 := (hwf.2.2.2.2.2.2.2.2.2.2.1 0 (by rw [hsp]; decide)).1
    simp only [Nat.add_zero, hlen, show (1#64 : BitVec 64).toNat = 1 from rfl] at h1; omega
  have httLe : (hdr.getD 1 0#64).toNat ≤ unit := hwf.2.2.2.2.2.1
  have hnz := coefVal_ne_zero_of_valid (hwf.2.2.2.2.2.2.2.2.2.1 _ hb0Lt).2 hc0Ne
  intro α _ _ ctx hhyps
  have hcert0 : intStkDen ctx hdr pool tmon tcoef bnPool 0 = 0 :=
      (hideal ctx hhyps).1 0 (by rw [hsp]; decide) hid
  unfold intStkDen at hcert0
  simp only [Nat.add_zero, hlen, show (1#64 : BitVec 64).toNat = 1 from rfl] at hcert0
  rw [show (1 : Nat) = 0 + 1 from rfl, polySlice_succ _ _ _ _ (by omega) (by omega), polySlice_zero,
      List.nil_append] at hcert0
  simp only [polyDenB, AddCommMonoid.add_zero] at hcert0
  rw [bv64_getElem_getD0 tmon (by omega) rfl, bv64_getElem_getD0 tcoef (by omega) rfl,
    monWordsDen_unit ctx pool _ hp0, Ring.zsmul_eq_intCast_mul, Semiring.mul_one] at hcert0
  have hmod := (IsCharP.intCast_eq_zero_iff 0 (coefVal bnPool (tcoef.getD
      (hdr.getD 64 0#64).toNat 0#64))).mp hcert0
  exact hnz (by simpa only [Int.ofNat_zero, Int.emod_zero] using hmod)

end LeanQbe.T.Examples.GrindCheckers.CommRing
