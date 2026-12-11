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

public theorem int_eq_of_sub_eq_zero {α : Type} [CommRing α] {a b : α} (h : a - b = 0) : a = b :=
  crp_eq_of_sub_eq_zero h

public theorem int_array64_split_add (p : BitVec 64) (ws : List (BitVec 64)) (a k : Nat)
    (hk : k ≤ ws.length) (_h : 8 * (a + ws.length) < 2 ^ 64) :
    array64 (p + BitVec.ofNat 64 (8 * a)) ws =
      (array64 (p + BitVec.ofNat 64 (8 * a)) (ws.take k) ⋆
       array64 (p + BitVec.ofNat 64 (8 * (a + k))) (ws.drop k)) :=
  Common.array64_split_add p ws a k hk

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

/-! ## 3. Characteristic-0 Refutation Contradiction -/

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
