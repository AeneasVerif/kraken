/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyAlg
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyXgcdBase
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Data.Rat.Lemmas

/-!
# FrameCalc WP Proofs for FLINT `fmpq_poly_xgcd`

Verifies `fmpq_poly_xgcd` (`21` in `Flint/Src/FmpqPoly.lean`) against `fmpqPolyXgcdCapSpec`
(optional outputs `g, s, t`, exact zero-realloc bounds via `FmpqPolyMath.qPolyXgcd_step`, and
exact Bézout + monic GCD postcondition via `qPolyXgcd_finish`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

/-! ## 0. Zero-Solver Arithmetic, Logic, & Bundled-Frame Helpers -/

private theorem xgcd_lt64_of_lt58 {n : Nat} (h : n < 2 ^ 58) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem xgcd_ofNat_lt58 {n : Nat} (h : n < 2 ^ 58) : (BitVec.ofNat 64 n).toNat = n :=
  fk_ofNat64 (xgcd_lt64_of_lt58 h)

private theorem xgcd_len_lt58 {csLen hsLen tailLen alloc : Nat}
    (hlen : hsLen = csLen) (hal : hsLen + tailLen = alloc) (hlt : alloc < 2 ^ 58) :
    csLen < 2 ^ 58 :=
  Nat.lt_of_le_of_lt (hlen ▸ hal ▸ Nat.le_add_right hsLen tailLen) hlt

private theorem xgcd_add1_lt58 {n : Nat} (h : n < 2 ^ 58) :
    (BitVec.ofNat 64 n + 1).toNat = n + 1 := by
  have h1 : n + 1 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right h 1) (by decide)
  rw [BitVec.toNat_add, xgcd_ofNat_lt58 h, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt h1]

private theorem xgcd_cap_toNat {la lb : Nat} (ha : la < 2 ^ 58) (hb : lb < 2 ^ 58) :
    (BitVec.ofNat 64 la + BitVec.ofNat 64 lb + 2).toNat = la + lb + 2 := by
  have hab : la + lb < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add ha hb) (by decide)
  have hab2 : la + lb + 2 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add ha hb) 2) (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_add, xgcd_ofNat_lt58 ha, xgcd_ofNat_lt58 hb,
    show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt hab2]

private theorem xgcd_cap_lt60 {la lb : Nat} (ha : la < 2 ^ 58) (hb : lb < 2 ^ 58) :
    la + lb + 2 < 2 ^ 60 :=
  Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add ha hb) 2) (by decide)

private theorem xgcd_one_le_cap (la lb : Nat) : 1 ≤ la + lb + 2 :=
  Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 (la + lb))

private theorem xgcd_le_cap_left (la lb : Nat) : la ≤ la + lb + 2 :=
  Nat.le_trans (Nat.le_add_right la lb) (Nat.le_add_right _ 2)

private theorem xgcd_le_cap_right (la lb : Nat) : lb ≤ la + lb + 2 :=
  Nat.le_trans (Nat.le_add_left lb la) (Nat.le_add_right _ 2)

private theorem xgcd_add1_le_cap_left (la lb : Nat) : la + 1 ≤ la + lb + 2 :=
  Nat.add_le_add (Nat.le_add_right la lb) (by decide)

private theorem xgcd_add1_le_cap_right (la lb : Nat) : lb + 1 ≤ la + lb + 2 :=
  Nat.add_le_add (Nat.le_add_left lb la) (by decide)

private theorem xgcd_one_div_ne_zero {x : Rat} (hx : x ≠ 0) : (1 : Rat) / x ≠ 0 := by
  intro h
  have h1 : ((1 : Rat) / x) * x = 0 := by rw [h, Rat.zero_mul]
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel x hx] at h1
  exact (by decide : (1 : Rat) ≠ 0) h1

private theorem xgcd_rat_div_inv {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    b / a = (1 : Rat) / (a / b) := by
  have hab : a / b ≠ 0 := by
    intro h
    have h1 : (a / b) * b = 0 := by rw [h, Rat.zero_mul]
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one] at h1
    exact ha h1
  have hL : (b / a) * (a / b) = 1 := by
    rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, ← Rat.mul_assoc a⁻¹,
      Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_comm, Rat.inv_mul_cancel b hb]
  have hR : (a / b) * ((1 : Rat) / (a / b)) = 1 := by
    rw [show (1 : Rat) / (a / b) = (a / b)⁻¹ by rw [Rat.div_def, Rat.one_mul],
      Rat.mul_comm, Rat.inv_mul_cancel (a / b) hab]
  calc b / a = (b / a) * 1 := (Rat.mul_one _).symm
    _ = (b / a) * ((a / b) * ((1 : Rat) / (a / b))) := by rw [hR]
    _ = ((b / a) * (a / b)) * ((1 : Rat) / (a / b)) := (Rat.mul_assoc _ _ _).symm
    _ = (1 : Rat) / (a / b) := by rw [hL, Rat.one_mul]

private theorem xgcd_divrem_q_fit {a b cap : Nat} (hb : 0 < b) (ha : a ≤ cap) :
    (if a < b then 0 else a - b + 1) ≤ cap := by
  by_cases h : a < b
  · simp only [h, ↓reduceIte]; exact Nat.zero_le _
  · simp only [h, ↓reduceIte]
    have hba : b ≤ a := Nat.le_of_not_lt h
    have h1 : a - b + 1 ≤ a := by
      have hs : a - b + 1 ≤ a - b + b := Nat.add_le_add_left hb (a - b)
      rwa [Nat.sub_add_cancel hba] at hs
    exact Nat.le_trans h1 ha

private theorem xgcd_divrem_r_fit {a b cap : Nat} (ha : a ≤ cap) (hb : b ≤ cap) :
    (if a < b then a else b - 1) ≤ cap := by
  by_cases h : a < b
  · simp only [h, ↓reduceIte]; exact ha
  · simp only [h, ↓reduceIte]; exact Nat.le_trans (Nat.sub_le b 1) hb

private theorem xgcd_mul_need_le {A B : FmpqPoly} {cap : Nat}
    (hA : qPolyIsNormal A) (hB : qPolyIsNormal B) (hle : (qPolyMul A B).length ≤ cap) :
    (if A = [] ∨ B = [] then 0 else A.length + B.length - 1) ≤ cap := by
  by_cases h0 : A = [] ∨ B = []
  · simp only [h0, ↓reduceIte]; exact Nat.zero_le _
  · simp only [h0, ↓reduceIte]
    rw [← qPolyMul_length_eq hA hB (fun h => h0 (Or.inl h)) (fun h => h0 (Or.inr h))]
    exact hle

private theorem xgcd_deg_le {P R : FmpqPoly} {k : Nat}
    (h : P = [] ∨ P.length + R.length ≤ k) : P.length ≤ k := by
  rcases h with rfl | hle
  · exact Nat.zero_le _
  · exact Nat.le_trans (Nat.le_add_right P.length R.length) hle

private theorem xgcd_eq_nil_of_bv0 {cs : FmpzPoly} {P : FmpqPoly}
    (hPl : P.length = cs.length) (hcs : cs.length < 2 ^ 58)
    (h0 : BitVec.ofNat 64 cs.length = 0#64) : P = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [hPl, ← xgcd_ofNat_lt58 hcs]
  exact bv64_eq_zero_toNat h0

private theorem xgcd_ne_nil_of_bvNz {cs : FmpzPoly} {P : FmpqPoly}
    (hPl : P.length = cs.length) (hNz : BitVec.ofNat 64 cs.length ≠ 0#64) : P ≠ [] :=
  fun h => hNz (by rw [h] at hPl; exact congrArg (BitVec.ofNat 64) hPl.symm)

private theorem xgcd_or_iff_false_step {A B C D E F : Prop}
    (h1 : (A ∨ B) ↔ C) (h2 : D ↔ B ∨ E) (h3 : F ↔ C ∨ E) :
    ((A ∨ False) ∨ D) ↔ F := by
  constructor
  · rintro ((ha | hf) | hd)
    · exact h3.mpr (Or.inl (h1.mp (Or.inl ha)))
    · exact False.elim hf
    · rcases h2.mp hd with hb | he
      · exact h3.mpr (Or.inl (h1.mp (Or.inr hb)))
      · exact h3.mpr (Or.inr he)
  · intro hf
    rcases h3.mp hf with hc | he
    · rcases h1.mpr hc with ha | hb
      · exact Or.inl (Or.inl ha)
      · exact Or.inr (h2.mpr (Or.inl hb))
    · exact Or.inr (h2.mpr (Or.inr he))

private theorem xgcd_or_iff_some_step {A B C D E F G : Prop}
    (h1 : (A ∨ B) ↔ C) (hret : E ↔ B) (hdk : D ↔ F) (hd : G ↔ C ∨ D) :
    ((A ∨ F) ∨ E) ↔ G := by
  constructor
  · rintro ((ha | hf) | he)
    · exact hd.mpr (Or.inl (h1.mp (Or.inl ha)))
    · exact hd.mpr (Or.inr (hdk.mpr hf))
    · exact hd.mpr (Or.inl (h1.mp (Or.inr (hret.mp he))))
  · intro hg
    rcases hd.mp hg with hc | hdv
    · rcases h1.mpr hc with ha | hb
      · exact Or.inl (Or.inl ha)
      · exact Or.inr (hret.mpr hb)
    · exact Or.inl (Or.inr (hdk.mp hdv))

private theorem xgcd_or3_reassoc {a b c d : Prop} :
    ((a ∨ b) ∨ c) ∨ d ↔ (a ∨ (b ∨ c)) ∨ d :=
  ⟨fun h => match h with
    | Or.inl (Or.inl (Or.inl x)) => Or.inl (Or.inl x)
    | Or.inl (Or.inl (Or.inr x)) => Or.inl (Or.inr (Or.inl x))
    | Or.inl (Or.inr x) => Or.inl (Or.inr (Or.inr x))
    | Or.inr x => Or.inr x,
   fun h => match h with
    | Or.inl (Or.inl x) => Or.inl (Or.inl (Or.inl x))
    | Or.inl (Or.inr (Or.inl x)) => Or.inl (Or.inl (Or.inr x))
    | Or.inl (Or.inr (Or.inr x)) => Or.inl (Or.inr x)
    | Or.inr x => Or.inr x⟩

private theorem xgcd_cov11_reassoc {r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp ret : Prop} :
    (((((False ∨ (r0 ∨ r1 ∨ r2)) ∨ (s0 ∨ s1 ∨ s2)) ∨ (t0 ∨ t1 ∨ t2)) ∨ (q ∨ tmp)) ∨ ret) ↔
    (((r0 ∨ r1 ∨ r2) ∨ (s0 ∨ s1 ∨ s2) ∨ (t0 ∨ t1 ∨ t2) ∨ (q ∨ tmp)) ∨ ret) := by
  constructor
  · rintro (((((hf | hr) | hs) | ht) | hqt) | hret)
    · exact False.elim hf
    · exact Or.inl (Or.inl hr)
    · exact Or.inl (Or.inr (Or.inl hs))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ht)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr hqt)))
    · exact Or.inr hret
  · rintro ((hr | hs | ht | hqt) | hret)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hs)))
    · exact Or.inl (Or.inl (Or.inr ht))
    · exact Or.inl (Or.inr hqt)
    · exact Or.inr hret

private theorem xgcd_cov_post_reassoc {r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp ret : Prop} :
    (((r0 ∨ r1 ∨ r2) ∨ (s0 ∨ s1 ∨ s2) ∨ (t0 ∨ t1 ∨ t2) ∨ (q ∨ tmp)) ∨ ret) ↔
    ((r0 ∨ s0 ∨ t0 ∨ ((r1 ∨ r2) ∨ (s1 ∨ s2) ∨ (t1 ∨ t2) ∨ (q ∨ tmp))) ∨ ret) := by
  constructor
  · rintro (((hr0 | hr12) | (hs0 | hs12) | (ht0 | ht12) | hqt) | hret)
    · exact Or.inl (Or.inl hr0)
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hr12))))
    · exact Or.inl (Or.inr (Or.inl hs0))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs12)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ht0)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht12))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hqt))))))
    · exact Or.inr hret
  · rintro ((hr0 | hs0 | ht0 | (hr12 | hs12 | ht12 | hqt)) | hret)
    · exact Or.inl (Or.inl (Or.inl hr0))
    · exact Or.inl (Or.inr (Or.inl (Or.inl hs0)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl ht0))))
    · exact Or.inl (Or.inl (Or.inr hr12))
    · exact Or.inl (Or.inr (Or.inl (Or.inr hs12)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr ht12))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr hqt)))
    · exact Or.inr hret

/-! ## 1. Bundled Spatial Predicates & Micro-Transitions -/

private def XgcdStaticTail (st : PoolState) (a b : Val i64) (A B : FmpqPoly)
    (allocA allocB : Nat) (dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R

private def XgcdOptSlots (g s t : Val i64) (allocG allocS allocT : Nat)
    (dG dS dT : BitVec 64 → Prop) : Mem 64 → Prop :=
  FmpqPolyOptSlotCap g allocG dG ⋆ FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT

private def XgcdFrameRest (arFit : ArenaState) (g s t a b : Val i64) (st : PoolState)
    (A B : FmpqPoly) (allocG allocS allocT allocA allocB : Nat)
    (dG dS dT dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  MemDom arFit.retired ⋆ XgcdOptSlots g s t allocG allocS allocT dG dS dT ⋆
    XgcdStaticTail st a b A B allocA allocB dA dB R

private def XgcdTripleSlots (p0 p1 p2 : Val i64) (cap : Nat)
    (d0 d1 d2 : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpqPolySlotCap p0 cap) d0 ⋆ WithDom (FmpqPolySlotCap p1 cap) d1 ⋆
    WithDom (FmpqPolySlotCap p2 cap) d2

private def XgcdTripleAt (st : PoolState) (p0 p1 p2 : Val i64) (P0 P1 : FmpqPoly) (cap : Nat)
    (d0 d1 d2 : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpqPolyAtCap st p0 P0 cap) d0 ⋆ WithDom (FmpqPolyAtCap st p1 P1 cap) d1 ⋆
    WithDom (FmpqPolySlotCap p2 cap) d2

private def XgcdTriplePre (st : PoolState) (p0 p1 p2 : Val i64) (P1 P2 : FmpqPoly) (cap : Nat)
    (d0 d1 d2 : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpqPolySlotCap p0 cap) d0 ⋆ WithDom (FmpqPolyAtCap st p1 P1 cap) d1 ⋆
    WithDom (FmpqPolyAtCap st p2 P2 cap) d2

private def XgcdPairSlots (q tmp : Val i64) (cap : Nat)
    (dQ dTmp : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpqPolySlotCap q cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp

private theorem xgcd_tripleAt_mono {st st' : PoolState} {p0 p1 p2 : Val i64} {P0 P1 : FmpqPoly}
    {cap : Nat} {d0 d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (XgcdTripleAt st p0 p1 p2 P0 P1 cap d0 d1 d2 ⋆ R) m) :
    (XgcdTripleAt st' p0 p1 p2 P0 P1 cap d0 d1 d2 ⋆ R) m := by
  unfold XgcdTripleAt at hm ⊢
  have h1 := qp_xgcd_atCap_mono hExt (fperm% hm : (WithDom (FmpqPolyAtCap st p0 P0 cap) d0 ⋆ _) m)
  have h2 := qp_xgcd_atCap_mono hExt (fperm% h1 : (WithDom (FmpqPolyAtCap st p1 P1 cap) d1 ⋆ _) m)
  fperm h2

private theorem xgcd_triplePre_mono {st st' : PoolState} {p0 p1 p2 : Val i64} {P1 P2 : FmpqPoly}
    {cap : Nat} {d0 d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (XgcdTriplePre st p0 p1 p2 P1 P2 cap d0 d1 d2 ⋆ R) m) :
    (XgcdTriplePre st' p0 p1 p2 P1 P2 cap d0 d1 d2 ⋆ R) m := by
  unfold XgcdTriplePre at hm ⊢
  have h1 := qp_xgcd_atCap_mono hExt (fperm% hm : (WithDom (FmpqPolyAtCap st p1 P1 cap) d1 ⋆ _) m)
  have h2 := qp_xgcd_atCap_mono hExt (fperm% h1 : (WithDom (FmpqPolyAtCap st p2 P2 cap) d2 ⋆ _) m)
  fperm h2

private theorem xgcd_tripleAt_to_slots {st : PoolState} {p0 p1 p2 : Val i64} {P0 P1 : FmpqPoly}
    {cap : Nat} {d0 d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (XgcdTripleAt st p0 p1 p2 P0 P1 cap d0 d1 d2 ⋆ R) m) :
    (XgcdTripleSlots p0 p1 p2 cap d0 d1 d2 ⋆ R) m := by
  unfold XgcdTripleAt at hm; unfold XgcdTripleSlots
  have h1 := qp_xgcd_atCap_to_slot (fperm% hm : (WithDom (FmpqPolyAtCap st p0 P0 cap) d0 ⋆ _) m)
  have h2 := qp_xgcd_atCap_to_slot (fperm% h1 : (WithDom (FmpqPolyAtCap st p1 P1 cap) d1 ⋆ _) m)
  fperm h2

private theorem xgcd_triplePre_to_slots {st : PoolState} {p0 p1 p2 : Val i64} {P1 P2 : FmpqPoly}
    {cap : Nat} {d0 d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (XgcdTriplePre st p0 p1 p2 P1 P2 cap d0 d1 d2 ⋆ R) m) :
    (XgcdTripleSlots p0 p1 p2 cap d0 d1 d2 ⋆ R) m := by
  unfold XgcdTriplePre at hm; unfold XgcdTripleSlots
  have h1 := qp_xgcd_atCap_to_slot (fperm% hm : (WithDom (FmpqPolyAtCap st p1 P1 cap) d1 ⋆ _) m)
  have h2 := qp_xgcd_atCap_to_slot (fperm% h1 : (WithDom (FmpqPolyAtCap st p2 P2 cap) d2 ⋆ _) m)
  fperm h2

private theorem xgcd_tripleSlots_to_memDom {p0 p1 p2 : Val i64} {cap : Nat}
    {d0 d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (XgcdTripleSlots p0 p1 p2 cap d0 d1 d2 ⋆ R) m) :
    (MemDom (fun k => d0 k ∨ d1 k ∨ d2 k) ⋆ R) m := by
  unfold XgcdTripleSlots at hm
  have h0 := withDom_toMemDom (fperm% hm : (WithDom (FmpqPolySlotCap p0 cap) d0 ⋆ _) m)
  have h1 := withDom_toMemDom (fperm% h0 : (WithDom (FmpqPolySlotCap p1 cap) d1 ⋆ _) m)
  have h2 := withDom_toMemDom (fperm% h1 : (WithDom (FmpqPolySlotCap p2 cap) d2 ⋆ _) m)
  have m1 := memDom_merge (fperm% h2 : (MemDom d1 ⋆ MemDom d2 ⋆ _) m)
  have m2 := memDom_merge (fperm% m1 : (MemDom d0 ⋆ MemDom (fun k => d1 k ∨ d2 k) ⋆ _) m)
  fperm m2

private theorem xgcd_pairSlots_to_memDom {q tmp : Val i64} {cap : Nat}
    {dQ dTmp : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (XgcdPairSlots q tmp cap dQ dTmp ⋆ R) m) :
    (MemDom (fun k => dQ k ∨ dTmp k) ⋆ R) m := by
  unfold XgcdPairSlots at hm
  have h0 := withDom_toMemDom (fperm% hm : (WithDom (FmpqPolySlotCap q cap) dQ ⋆ _) m)
  have h1 := withDom_toMemDom (fperm% h0 : (WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆ _) m)
  have m1 := memDom_merge (fperm% h1 : (MemDom dQ ⋆ MemDom dTmp ⋆ _) m)
  fperm m1

private theorem xgcd_tripleAt_split_tail {st : PoolState} {p0 p1 p2 : Val i64} {P0 P1 : FmpqPoly}
    {cap : Nat} {d0 d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (XgcdTripleAt st p0 p1 p2 P0 P1 cap d0 d1 d2 ⋆ R) m) :
    (WithDom (FmpqPolyAtCap st p0 P0 cap) d0 ⋆ MemDom (fun k => d1 k ∨ d2 k) ⋆ R) m := by
  unfold XgcdTripleAt at hm
  have h1 := qp_xgcd_atCap_to_slot (fperm% hm : (WithDom (FmpqPolyAtCap st p1 P1 cap) d1 ⋆ _) m)
  have h2 := withDom_toMemDom (fperm% h1 : (WithDom (FmpqPolySlotCap p1 cap) d1 ⋆ _) m)
  have h3 := withDom_toMemDom (fperm% h2 : (WithDom (FmpqPolySlotCap p2 cap) d2 ⋆ _) m)
  have m1 := memDom_merge (fperm% h3 : (MemDom d1 ⋆ MemDom d2 ⋆ _) m)
  fperm m1

private theorem xgcd_merge4_memDom {d1 d2 d3 d4 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MemDom d1 ⋆ MemDom d2 ⋆ MemDom d3 ⋆ MemDom d4 ⋆ R) m) :
    (MemDom (fun k => d1 k ∨ d2 k ∨ d3 k ∨ d4 k) ⋆ R) m := by
  have m1 := memDom_merge (fperm% hm : (MemDom d3 ⋆ MemDom d4 ⋆ _) m)
  have m2 := memDom_merge (fperm% m1 : (MemDom d2 ⋆ MemDom (fun k => d3 k ∨ d4 k) ⋆ _) m)
  have m3 := memDom_merge
    (fperm% m2 : (MemDom d1 ⋆ MemDom (fun k => d2 k ∨ d3 k ∨ d4 k) ⋆ _) m)
  fperm m3

private theorem xgcd_release_fail11 {ctx pool arena g s t a b
    r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp : Val i64}
    {st stF : PoolState} {arFit arT : ArenaState} {A B : FmpqPoly}
    {allocG allocS allocT allocA allocB cap : Nat}
    {dG dS dT dA dB dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 dQ dTmp : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mF : Mem 64}
    (hExtF : st.Extends stF) (harT : arT.Wf) (hExtFT : arFit.clearRetired.Extends arT)
    (hcov : ∀ k, (((dR0 k ∨ dR1 k ∨ dR2 k) ∨ (dS0 k ∨ dS1 k ∨ dS2 k) ∨
        (dT0 k ∨ dT1 k ∨ dT2 k) ∨ (dQ k ∨ dTmp k)) ∨ arT.retired k) ↔
      inRange (arFit.bufPtr + BitVec.ofNat 64 arFit.top) (arT.top - arFit.top) k)
    (hmF : (FlintPolyCtxPtrs ctx pool arena stF arT ⋆
      XgcdTripleSlots r0 r1 r2 cap dR0 dR1 dR2 ⋆ XgcdTripleSlots s0 s1 s2 cap dS0 dS1 dS2 ⋆
      XgcdTripleSlots t0 t1 t2 cap dT0 dT1 dT2 ⋆ XgcdPairSlots q tmp cap dQ dTmp ⋆
      XgcdFrameRest arFit g s t a b st A B allocG allocS allocT allocA allocB dG dS dT dA dB R)
      mF) :
    storeOk mF i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena stF arFit ⋆
      FmpqPolyOptSlotCap g allocG dG ⋆ FmpqPolyOptSlotCap s allocS dS ⋆
      FmpqPolyOptSlotCap t allocT dT ⋆
      WithDom (FmpqPolyAtCap stF a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap stF b B allocB) dB ⋆ R)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)) := by
  have h1 := xgcd_tripleSlots_to_memDom
    (fperm% hmF : (XgcdTripleSlots r0 r1 r2 cap dR0 dR1 dR2 ⋆ _) mF)
  have h2 := xgcd_tripleSlots_to_memDom
    (fperm% h1 : (XgcdTripleSlots s0 s1 s2 cap dS0 dS1 dS2 ⋆ _) mF)
  have h3 := xgcd_tripleSlots_to_memDom
    (fperm% h2 : (XgcdTripleSlots t0 t1 t2 cap dT0 dT1 dT2 ⋆ _) mF)
  have h4 := xgcd_pairSlots_to_memDom
    (fperm% h3 : (XgcdPairSlots q tmp cap dQ dTmp ⋆ _) mF)
  have hD := xgcd_merge4_memDom (fperm% h4 :
    (MemDom (fun k => dR0 k ∨ dR1 k ∨ dR2 k) ⋆ MemDom (fun k => dS0 k ∨ dS1 k ∨ dS2 k) ⋆
     MemDom (fun k => dT0 k ∨ dT1 k ∨ dT2 k) ⋆ MemDom (fun k => dQ k ∨ dTmp k) ⋆ _) mF)
  have hU := qp_ctxPtrs_unpack (fperm% hD : (FlintPolyCtxPtrs ctx pool arena stF arT ⋆ _) mF)
  unfold XgcdFrameRest XgcdOptSlots XgcdStaticTail at hU
  obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := arFit) (arF := arT) (m := mF) harT
    hExtFT.1 hExtFT.2.1 hExtFT.2.2.1 hcov (fperm% hU)
  have hA' := qp_xgcd_atCap_mono hExtF (fperm% hmRel :
    (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
  have hB' := qp_xgcd_atCap_mono hExtF (fperm% hA' :
    (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
  have hC := qp_ctxPtrs_pack (fperm% hB' :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
     FlintArenaAt arena arFit ⋆ _)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
  exact ⟨hstT, fperm% hC⟩

private theorem qp_xgcd_set_den_to_lc {st : PoolState} {p : BitVec 64} {R0 : FmpqPoly}
    {alloc : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hR0ne : R0 ≠ []) (hm : (WithDom (FmpqPolyAtCap st p R0 alloc) dP ⋆ R) m) :
    ∃ (cs : FmpzPoly) (den : Nat) (cPtr lcNumH lcDenH : BitVec 64),
      0 < den ∧ zPolyIsNormal cs ∧ cs ≠ [] ∧ R0 = qPolyOfZPoly cs den ∧
      cs.getD (cs.length - 1) 0 ≠ 0 ∧
      BigInt.Denotes st lcNumH (cs.getD (cs.length - 1) 0) ∧
      BigInt.Denotes st lcDenH (den : Int) ∧
      ((den : Int) : Rat) / (cs.getD (cs.length - 1) 0 : Rat) = (1 : Rat) / qPolyLead R0 ∧
      qPolyNormalise (cs.map fun c : Int => (c : Rat) / (cs.getD (cs.length - 1) 0 : Rat)) =
        qPolyMakeMonic R0 ∧
      loadVal m i64 p = some cPtr ∧
      loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 cs.length) ∧
      loadVal m i64 (cPtr + (BitVec.ofNat 64 cs.length - 1) * 8#64) = some lcNumH ∧
      loadVal m i64 (p + 8#64) = some lcDenH ∧
      storeOk m i64 (p + 8#64) ∧
      (WithDom (FmpqPolyRawAtCap st p cs (cs.getD (cs.length - 1) 0) alloc) dP ⋆ R)
        (storeMem m i64 (p + 8#64) lcNumH) := by
  obtain ⟨cs, den, cPtr, hd, hs, tail, hdp, hn, _, _, hP, _, hlen, hal, hlt, hdenL, hdd,
    hdP, hflat⟩ := fmpqPolyAtCap_withDom_unpack hm
  have hcsNe : cs ≠ [] := fun h => hR0ne (by rw [hP, h]; rfl)
  have hcsPos : 1 ≤ cs.length := by
    cases cs with | nil => exact absurd rfl hcsNe | cons _ _ => exact Nat.succ_pos _
  have hcsLt58 : cs.length < 2 ^ 58 := xgcd_len_lt58 hlen hal hlt
  have hlenNat : (BitVec.ofNat 64 cs.length).toNat = cs.length := xgcd_ofNat_lt58 hcsLt58
  have hm1Nat : (BitVec.ofNat 64 cs.length - 1).toNat = cs.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlenNat]; exact hcsPos), hlenNat]; rfl
  have hm1LtCs : cs.length - 1 < cs.length := Nat.sub_lt hcsPos (by decide)
  have hm1LtHs : cs.length - 1 < hs.length := hlen.symm ▸ hm1LtCs
  have hm1Lt : (BitVec.ofNat 64 cs.length - 1).toNat < (hs ++ tail).length := by
    rw [hm1Nat, List.length_append]
    exact Nat.lt_of_lt_of_le hm1LtHs (Nat.le_add_right hs.length tail.length)
  let lcNumH := (hs ++ tail)[(BitVec.ofNat 64 cs.length - 1).toNat]'hm1Lt
  have hlcDen : BigInt.Denotes st lcNumH (cs.getD (cs.length - 1) 0) := by
    dsimp only [lcNumH]
    rw [List.getElem_append_left (hm1Nat.symm ▸ hm1LtHs), list_getD_lt hm1LtCs]
    have h1 := BigIntListDenotes.getElem hdenL (cs.length - 1) hm1LtHs hm1LtCs
    have h2 : hs[(BitVec.ofNat 64 cs.length - 1).toNat]'(hm1Nat.symm ▸ hm1LtHs) =
        hs[cs.length - 1]'hm1LtHs := by congr 1
    rw [h2]; exact h1
  have hlcNz : cs.getD (cs.length - 1) 0 ≠ 0 := zPolyIsNormal_last_ne_zero hn hcsNe
  have hinvEq : ((den : Int) : Rat) / (cs.getD (cs.length - 1) 0 : Rat) =
      (1 : Rat) / qPolyLead R0 := by
    have hR0n : qPolyIsNormal R0 := by rw [hP]; exact qPolyOfZPoly_isNormal cs den
    have hlast : qPolyLead R0 = R0.getD (R0.length - 1) 0 := by
      unfold qPolyLead; rw [← hR0n]; exact polyLastD_eq_getD R0 0 hR0ne
    rw [hlast, hP, qPolyOfZPoly_length hn hdp, qPolyOfZPoly_getD]
    have hdaR : ((den : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.ne_of_gt hdp)
    have hlcR : (cs.getD (cs.length - 1) 0 : Rat) ≠ 0 := rat_intCast_ne_zero hlcNz
    rw [rat_intCast_natCast]
    exact xgcd_rat_div_inv hlcR hdaR
  have hmonic :
      qPolyNormalise (cs.map fun c : Int => (c : Rat) / (cs.getD (cs.length - 1) 0 : Rat)) =
      qPolyMakeMonic R0 := by
    rw [hP]; exact (fmpq_poly_make_monic_raw hdp hn hcsNe).2
  obtain ⟨hstD, hm1⟩ := store_cell64 lcNumH
    (fperm% hflat : (cell64 (p + 8#64) hd ⋆ _) m)
  have hraw := fmpqPolyRawAtCap_withDom_pack (st := st) (p := p) (cPtr := cPtr) (hd := lcNumH)
    (cs := cs) (den := cs.getD (cs.length - 1) 0) (hs := hs) (tail := tail) (alloc := alloc)
    (D := dP) (R := R) (m := storeMem m i64 (p + 8#64) lcNumH)
    hlcNz hlen hal hlt hdenL hlcDen hdP (fperm% hm1)
  exact ⟨cs, den, cPtr, lcNumH, hd, hdp, hn, hcsNe, hP, hlcNz, hlcDen, hdd, hinvEq, hmonic,
    loadVal_cell64 (fperm% hflat), loadVal_cell64 (fperm% hflat),
    qp_array64_load_idx hm1Lt (fperm% hflat),
    loadVal_cell64 (fperm% hflat), hstD, hraw⟩

private def AllocChainState (ar0 arK : ArenaState) (Pacc : Mem 64 → Prop)
    (dAcc : BitVec 64 → Prop) : Prop :=
  arK.Wf ∧ ar0.clearRetired.Extends arK ∧
  (∀ k, (dAcc k ∨ arK.retired k) ↔
    inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) k) ∧
  (∀ {R' : Mem 64 → Prop} {m' : Mem 64}, (Pacc ⋆ R') m' → (MemDom dAcc ⋆ R') m')

private theorem xgcd_alloc_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    {arena capBv : Val i64} {ar0 arK : ArenaState} {cap : Nat}
    {Pacc R : Mem 64 → Prop} {dAcc : BitVec 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hcapEq : capBv.toNat = cap) (hcapPos : 1 ≤ cap) (hcapLt : cap < 2 ^ 60)
    (hS : AllocChainState ar0 arK Pacc dAcc)
    (hm : (FlintArenaAt arena arK ⋆ (Pacc ⋆ R)) m)
    (hk : ∀ (p : Val i64) (arN : ArenaState) (dP : BitVec 64 → Prop) (m' : Mem 64),
      AllocChainState ar0 arN (FmpqPolyOptSlotCap p cap dP ⋆ Pacc) (fun x => dAcc x ∨ dP x) →
      (FlintArenaAt arena arN ⋆ ((FmpqPolyOptSlotCap p cap dP ⋆ Pacc) ⋆ R)) m' →
      wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
      (Arg.var arena, Arg.var capBv, ()) k) m := by
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨arK, Pacc ⋆ R, hS.1, hcapEq.symm ▸ hcapPos, hcapEq.symm ▸ hcapLt, hm, ?_⟩
  dsimp only; intro p arN mN harN hExtKN hRes
  have hExt0N := ArenaState.Extends.trans hS.2.1 hExtKN
  rcases hRes with ⟨rfl, hConsN, hmN⟩ | ⟨hpEq, hpNe, hEqN, hmN⟩
  · refine hk 0#64 arN (fun _ => False) mN ⟨harN, hExt0N, fun x => ?_, fun hm' => ?_⟩ ?_
    · have h1 := hS.2.2.1 x
      have h2 : arN.retired x ↔ arK.retired x ∨ arK.Delta arN x := by
        simpa [ArenaState.Conserves] using hConsN x
      have hd := ArenaState.Delta.trans hS.2.1 hExtKN harN x
      change inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arN.top - ar0.top) x ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) x ∨ arK.Delta arN x at hd
      exact xgcd_or_iff_false_step h1 h2 hd
    · unfold FmpqPolyOptSlotCap at hm'; simp only [↓reduceIte] at hm'
      rw [memDom_congr (fun x => Iff.of_eq (or_false (dAcc x)))]
      exact hS.2.2.2 (fperm% hm')
    · unfold FmpqPolyOptSlotCap; simp only [↓reduceIte]; fperm hmN
  · rw [hcapEq] at hEqN hmN
    refine hk p arN (inRange p (32 + 8 * cap)) mN ⟨harN, hExt0N, fun x => ?_, fun hm' => ?_⟩ ?_
    · have h1 := hS.2.2.1 x
      have hd := ArenaState.Delta.trans hS.2.1 hExtKN harN x
      change inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arN.top - ar0.top) x ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) x ∨ arK.Delta arN x at hd
      have hret : arN.retired x ↔ arK.retired x := by rw [hEqN]; rfl
      have hdk : arK.Delta arN x ↔ inRange p (32 + 8 * cap) x := by
        rw [hEqN, hpEq]; simp [ArenaState.Delta, ArenaState.bump]
      exact xgcd_or_iff_some_step h1 hret hdk hd
    · rw [qp_xgcd_optSlot_some hpNe] at hm'
      have h1 := withDom_toMemDom
        (fperm% hm' : (WithDom (FmpqPolySlotCap p cap) (inRange p (32 + 8 * cap)) ⋆ _) _)
      have h2 := hS.2.2.2 (fperm% h1 : (Pacc ⋆ _) _)
      have h3 := memDom_merge
        (fperm% h2 : (MemDom dAcc ⋆ MemDom (inRange p (32 + 8 * cap)) ⋆ _) _)
      fperm h3
    · rw [qp_xgcd_optSlot_some hpNe]; fperm hmN

private def XgcdOptTriple (p0 p1 p2 : Val i64) (cap : Nat)
    (d0 d1 d2 : BitVec 64 → Prop) : Mem 64 → Prop :=
  FmpqPolyOptSlotCap p0 cap d0 ⋆ FmpqPolyOptSlotCap p1 cap d1 ⋆ FmpqPolyOptSlotCap p2 cap d2

private def XgcdOptPair (p0 p1 : Val i64) (cap : Nat)
    (d0 d1 : BitVec 64 → Prop) : Mem 64 → Prop :=
  FmpqPolyOptSlotCap p0 cap d0 ⋆ FmpqPolyOptSlotCap p1 cap d1

private theorem xgcd_or4_iff {a b c d : Prop} : (((a ∨ b) ∨ c) ∨ d) ↔ (a ∨ (b ∨ c ∨ d)) := by
  constructor
  · rintro (((ha | hb) | hc) | hd)
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hd))
  · rintro (ha | hb | hc | hd)
    · exact Or.inl (Or.inl (Or.inl ha))
    · exact Or.inl (Or.inl (Or.inr hb))
    · exact Or.inl (Or.inr hc)
    · exact Or.inr hd

private theorem xgcd_alloc_triple_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    {arena capBv : Val i64} {ar0 arK : ArenaState} {cap : Nat}
    {Pacc R : Mem 64 → Prop} {dAcc : BitVec 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hcapEq : capBv.toNat = cap) (hcapPos : 1 ≤ cap) (hcapLt : cap < 2 ^ 60)
    (hS : AllocChainState ar0 arK Pacc dAcc)
    (hm : (FlintArenaAt arena arK ⋆ (Pacc ⋆ R)) m)
    (hk : ∀ (p0 p1 p2 : Val i64) (arN : ArenaState) (d0 d1 d2 : BitVec 64 → Prop) (m' : Mem 64),
      AllocChainState ar0 arN (XgcdOptTriple p0 p1 p2 cap d0 d1 d2 ⋆ Pacc)
        (fun x => dAcc x ∨ (d0 x ∨ d1 x ∨ d2 x)) →
      (FlintArenaAt arena arN ⋆ ((XgcdOptTriple p0 p1 p2 cap d0 d1 d2 ⋆ Pacc) ⋆ R)) m' →
      wp Γ Q X (k (p0, ()) (p1, ()) (p2, ())) m') :
    wp Γ Q X (
      Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
        (Arg.var arena, Arg.var capBv, ()) fun r0 =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
        (Arg.var arena, Arg.var capBv, ()) fun r1 =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
        (Arg.var arena, Arg.var capBv, ()) fun r2 =>
      k r0 r1 r2) m := by
  refine xgcd_alloc_step_wp hTemp hcapEq hcapPos hcapLt hS hm fun p0 a1 d0 m1 hS1 hm1 => ?_
  refine xgcd_alloc_step_wp hTemp hcapEq hcapPos hcapLt hS1 hm1 fun p1 a2 d1 m2 hS2 hm2 => ?_
  refine xgcd_alloc_step_wp hTemp hcapEq hcapPos hcapLt hS2 hm2 fun p2 a3 d2 m3 hS3 hm3 => ?_
  have hcov3 : ∀ x, ((dAcc x ∨ (d0 x ∨ d1 x ∨ d2 x)) ∨ a3.retired x) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (a3.top - ar0.top) x := fun x =>
    (or_congr_left xgcd_or4_iff.symm).trans (hS3.2.2.1 x)
  have htoDom3 : ∀ {R' : Mem 64 → Prop} {m' : Mem 64},
      ((XgcdOptTriple p0 p1 p2 cap d0 d1 d2 ⋆ Pacc) ⋆ R') m' →
      (MemDom (fun x => dAcc x ∨ (d0 x ∨ d1 x ∨ d2 x)) ⋆ R') m' := by
    intro R' m' hm'
    unfold XgcdOptTriple at hm'
    have h1 := hS3.2.2.2 (fperm% hm' :
      ((FmpqPolyOptSlotCap p2 cap d2 ⋆ (FmpqPolyOptSlotCap p1 cap d1 ⋆
        (FmpqPolyOptSlotCap p0 cap d0 ⋆ Pacc))) ⋆ R') m')
    rw [memDom_congr (D2 := fun x => dAcc x ∨ (d0 x ∨ d1 x ∨ d2 x)) (fun _ => xgcd_or4_iff)] at h1
    exact h1
  refine hk p0 p1 p2 a3 d0 d1 d2 m3 ⟨hS3.1, hS3.2.1, hcov3, htoDom3⟩ ?_
  unfold XgcdOptTriple; fperm hm3

private theorem xgcd_alloc_pair_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    {arena capBv : Val i64} {ar0 arK : ArenaState} {cap : Nat}
    {Pacc R : Mem 64 → Prop} {dAcc : BitVec 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hcapEq : capBv.toNat = cap) (hcapPos : 1 ≤ cap) (hcapLt : cap < 2 ^ 60)
    (hS : AllocChainState ar0 arK Pacc dAcc)
    (hm : (FlintArenaAt arena arK ⋆ (Pacc ⋆ R)) m)
    (hk : ∀ (p0 p1 : Val i64) (arN : ArenaState) (d0 d1 : BitVec 64 → Prop) (m' : Mem 64),
      AllocChainState ar0 arN (XgcdOptPair p0 p1 cap d0 d1 ⋆ Pacc)
        (fun x => dAcc x ∨ (d0 x ∨ d1 x)) →
      (FlintArenaAt arena arN ⋆ ((XgcdOptPair p0 p1 cap d0 d1 ⋆ Pacc) ⋆ R)) m' →
      wp Γ Q X (k (p0, ()) (p1, ())) m') :
    wp Γ Q X (
      Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
        (Arg.var arena, Arg.var capBv, ()) fun r0 =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
        (Arg.var arena, Arg.var capBv, ()) fun r1 =>
      k r0 r1) m := by
  refine xgcd_alloc_step_wp hTemp hcapEq hcapPos hcapLt hS hm fun p0 a1 d0 m1 hS1 hm1 => ?_
  refine xgcd_alloc_step_wp hTemp hcapEq hcapPos hcapLt hS1 hm1 fun p1 a2 d1 m2 hS2 hm2 => ?_
  have hcov2 : ∀ x, ((dAcc x ∨ (d0 x ∨ d1 x)) ∨ a2.retired x) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (a2.top - ar0.top) x := fun x =>
    (xgcd_or3_reassoc.symm).trans (hS2.2.2.1 x)
  have htoDom2 : ∀ {R' : Mem 64 → Prop} {m' : Mem 64},
      ((XgcdOptPair p0 p1 cap d0 d1 ⋆ Pacc) ⋆ R') m' →
      (MemDom (fun x => dAcc x ∨ (d0 x ∨ d1 x)) ⋆ R') m' := by
    intro R' m' hm'
    unfold XgcdOptPair at hm'
    have h1 := hS2.2.2.2 (fperm% hm' :
      ((FmpqPolyOptSlotCap p1 cap d1 ⋆ (FmpqPolyOptSlotCap p0 cap d0 ⋆ Pacc)) ⋆ R') m')
    rw [memDom_congr (D2 := fun x => dAcc x ∨ (d0 x ∨ d1 x)) (fun _ => or_assoc)] at h1
    exact h1
  refine hk p0 p1 a2 d0 d1 m2 ⟨hS2.1, hS2.2.1, hcov2, htoDom2⟩ ?_
  unfold XgcdOptPair; fperm hm2

private theorem xgcd_optTriple_nz {p0 p1 p2 : Val i64} {cap : Nat}
    {d0 d1 d2 : BitVec 64 → Prop} (h0 : p0 ≠ 0#64) (h1 : p1 ≠ 0#64) (h2 : p2 ≠ 0#64) :
    XgcdOptTriple p0 p1 p2 cap d0 d1 d2 = XgcdTripleSlots p0 p1 p2 cap d0 d1 d2 := by
  unfold XgcdOptTriple XgcdTripleSlots
  rw [qp_xgcd_optSlot_some h0, qp_xgcd_optSlot_some h1, qp_xgcd_optSlot_some h2]

private theorem xgcd_optPair_nz {p0 p1 : Val i64} {cap : Nat}
    {d0 d1 : BitVec 64 → Prop} (h0 : p0 ≠ 0#64) (h1 : p1 ≠ 0#64) :
    XgcdOptPair p0 p1 cap d0 d1 = XgcdPairSlots p0 p1 cap d0 d1 := by
  unfold XgcdOptPair XgcdPairSlots
  rw [qp_xgcd_optSlot_some h0, qp_xgcd_optSlot_some h1]

/-! ## 2. Modular `xgcd` Post-Loop & Shift WP Theorems -/

private theorem xgcd_post_commit_first_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {arena dst src : Val i64} {st : PoolState} {arT : ArenaState}
    {P : FmpqPoly} {allocD cap : Nat} {dD dSrc : BitVec 64 → Prop}
    {Rbg : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hwf : st.Wf) (harT : arT.Wf) (hFit : dst ≠ 0#64 → P.length ≤ allocD)
    (hm : (FlintArenaAt arena arT ⋆ FmpqPolyOptSlotCap dst allocD dD ⋆
      WithDom (FmpqPolyAtCap st src P cap) dSrc ⋆ Rbg) m)
    (hk : ∀ (ok : BitVec 64) (m' : Mem 64), (ok = 0#64 ∨ ok = 1#64) →
      (FlintArenaAt arena arT ⋆
       (if ok = 1#64 then FmpqPolyOptAtCap st dst P allocD dD
        else FmpqPolyOptSlotCap dst allocD dD) ⋆
       WithDom (FmpqPolyAtCap st src P cap) dSrc ⋆ Rbg) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (
      Expr.group (sig := [[i64]]) (fun _ => Blocks.cons k Blocks.nil) fun J1 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var dst, Arg.imm 0, ()))
        fun pg0 =>
      Expr.jnz (Arg.var pg0.fst)
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
          (Arg.var arena, Arg.var dst, Arg.var src, ()) fun psg =>
         Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
           (Arg.var psg.fst, Arg.imm 0, ())) fun pzg =>
         Expr.jnz (Arg.var pzg.fst) (Expr.jump J1.fst (Arg.imm 0, ()))
           (Expr.jump J1.fst (Arg.imm 1, ())))
        (Expr.jump J1.fst (Arg.imm 1, ()))) m := by
  refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun ok m' =>
    (ok = 0#64 ∨ ok = 1#64) ∧
    (FlintArenaAt arena arT ⋆
     (if ok = 1#64 then FmpqPolyOptAtCap st dst P allocD dD
      else FmpqPolyOptSlotCap dst allocD dD) ⋆
     WithDom (FmpqPolyAtCap st src P cap) dSrc ⋆ Rbg) m')
    (fun _ ok m' h => hk ok m' h.1 h.2) (fun J1 hJ1 => ?_)
  fbranch hdNz hd0
  · have hdNe : dst ≠ 0#64 := hdNz
    rw [qp_xgcd_optSlot_some hdNe] at hm
    have hne : dst ≠ src := qp_xgcd_slot_at_ne (m := m) (fperm% hm)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, arT, P, allocD, cap, dD, dSrc, Rbg, hwf, harT, ?_, ?_⟩
    · unfold FmpqPolyUnaryCapPre; simp only [hne, ↓reduceIte]; fperm hm
    dsimp only; intro _ _ _ _ mS _ _ _ _ hNoR
    obtain ⟨h1, h2, h3⟩ := hNoR (hFit hdNe); rw [h1, h2, h3]
    constructor
    · intro _ hmS; fguard
      unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hmS; simp only [hne, ↓reduceIte] at hmS
      refine hJ1 1#64 mS ⟨Or.inr rfl, ?_⟩
      simp only [↓reduceIte]; rw [qp_xgcd_optAt_some hdNe]; fperm hmS
    · intro _ hmS; fguard
      unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hmS; simp only [hne, ↓reduceIte] at hmS
      refine hJ1 0#64 mS ⟨Or.inl rfl, ?_⟩
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
      rw [qp_xgcd_optSlot_some hdNe]; fperm hmS
  · subst hd0; refine hJ1 1#64 m ⟨Or.inr rfl, ?_⟩
    simp only [↓reduceIte]; rw [← qp_xgcd_opt_null (p := 0) (st := st) (P := P) rfl]; fperm hm

private theorem xgcd_post_commit_next_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {arena ok dst src : Val i64} {st : PoolState} {arT : ArenaState}
    {P : FmpqPoly} {allocD cap : Nat} {dD dSrc : BitVec 64 → Prop}
    {Pprev : BitVec 64 → Mem 64 → Prop} {Rbg : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hwf : st.Wf) (harT : arT.Wf) (hok : ok = 0#64 ∨ ok = 1#64)
    (hFit : dst ≠ 0#64 → P.length ≤ allocD)
    (hDown : ∀ {R' : Mem 64 → Prop} {m' : Mem 64},
      (Pprev 1#64 ⋆ R') m' → (Pprev 0#64 ⋆ R') m')
    (hm : (FlintArenaAt arena arT ⋆ Pprev ok ⋆ FmpqPolyOptSlotCap dst allocD dD ⋆
      WithDom (FmpqPolyAtCap st src P cap) dSrc ⋆ Rbg) m)
    (hk : ∀ (ok' : BitVec 64) (m' : Mem 64), (ok' = 0#64 ∨ ok' = 1#64) →
      (FlintArenaAt arena arT ⋆
       (Pprev ok' ⋆ (if ok' = 1#64 then FmpqPolyOptAtCap st dst P allocD dD
                     else FmpqPolyOptSlotCap dst allocD dD)) ⋆
       WithDom (FmpqPolyAtCap st src P cap) dSrc ⋆ Rbg) m' →
      wp Γ Q X (k (ok', ())) m') :
    wp Γ Q X (
      Expr.group (sig := [[i64]]) (fun _ => Blocks.cons k Blocks.nil) fun J =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var ok, Arg.imm 0, ()))
        fun pok =>
      Expr.jnz (Arg.var pok.fst)
        (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var dst, Arg.imm 0, ()))
            fun pd =>
         Expr.jnz (Arg.var pd.fst)
           (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
             (Arg.var arena, Arg.var dst, Arg.var src, ()) fun ps =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
              (Arg.var ps.fst, Arg.imm 0, ())) fun pz =>
            Expr.jnz (Arg.var pz.fst) (Expr.jump J.fst (Arg.imm 0, ()))
              (Expr.jump J.fst (Arg.var ok, ())))
           (Expr.jump J.fst (Arg.var ok, ())))
        (Expr.jump J.fst (Arg.var ok, ()))) m := by
  refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun ok' m' =>
    (ok' = 0#64 ∨ ok' = 1#64) ∧
    (FlintArenaAt arena arT ⋆
     (Pprev ok' ⋆ (if ok' = 1#64 then FmpqPolyOptAtCap st dst P allocD dD
                   else FmpqPolyOptSlotCap dst allocD dD)) ⋆
     WithDom (FmpqPolyAtCap st src P cap) dSrc ⋆ Rbg) m')
    (fun _ ok' m' h => hk ok' m' h.1 h.2) (fun J hJ => ?_)
  fbranch hokNz hokZ
  · have hokEq : ok = 1#64 := hok.resolve_left hokNz
    subst hokEq
    fbranch hdNz hd0
    · have hdNe : dst ≠ 0#64 := hdNz
      rw [qp_xgcd_optSlot_some hdNe] at hm
      have hne : dst ≠ src := qp_xgcd_slot_at_ne (m := m) (fperm% hm)
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, arT, P, allocD, cap, dD, dSrc, Pprev 1#64 ⋆ Rbg, hwf, harT, ?_, ?_⟩
      · unfold FmpqPolyUnaryCapPre; simp only [hne, ↓reduceIte]; fperm hm
      dsimp only; intro _ _ _ _ mS _ _ _ _ hNoR
      obtain ⟨h1, h2, h3⟩ := hNoR (hFit hdNe); rw [h1, h2, h3]
      constructor
      · intro _ hmS; fguard
        unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hmS; simp only [hne, ↓reduceIte] at hmS
        refine hJ 1#64 mS ⟨Or.inr rfl, ?_⟩
        simp only [↓reduceIte]; rw [qp_xgcd_optAt_some hdNe]; fperm hmS
      · intro _ hmS; fguard
        unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hmS; simp only [hne, ↓reduceIte] at hmS
        have hd' := hDown (fperm% hmS : (Pprev 1#64 ⋆ _) mS)
        refine hJ 0#64 mS ⟨Or.inl rfl, ?_⟩
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        rw [qp_xgcd_optSlot_some hdNe]; fperm hd'
    · subst hd0; refine hJ 1#64 m ⟨Or.inr rfl, ?_⟩
      simp only [↓reduceIte]; rw [← qp_xgcd_opt_null (p := 0) (st := st) (P := P) rfl]; fperm hm
  · subst hokZ
    refine hJ 0#64 m ⟨Or.inl rfl, ?_⟩
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; fperm hm

private abbrev xgcdPostLoopExpr (pool arena savedTop g s t r0 s0 t0 : Val i64) :
    Expr Val Cont [i64] :=
  Expr.load i64 (Arg.var r0) fun cR0 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var r0, Arg.imm 16, ())) fun pl =>
  Expr.load i64 (Arg.var pl.fst) fun lenR0 =>
  Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var lenR0, Arg.imm 1, ())) fun pm1 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pm1.fst, Arg.imm 8, ())) fun po =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cR0, Arg.var po.fst, ())) fun pa =>
  Expr.load i64 (Arg.var pa.fst) fun lcNum =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var r0, Arg.imm 8, ())) fun pd1 =>
  Expr.load i64 (Arg.var pd1.fst) fun lcDen =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var r0, Arg.imm 8, ())) fun pd2 =>
  Expr.store (Arg.var lcNum) (Arg.var pd2.fst)
    (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
        Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.imm 0, ()))) Blocks.nil)
      fun Jf =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_canonicalise"
        (Arg.var pool, Arg.var r0, ()) fun pr1 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pr1.fst, Arg.imm 0, ()))
        fun pz1 =>
      Expr.jnz (Arg.var pz1.fst) (Expr.jump Jf.fst ())
        (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_scale_frac"
          (Arg.var pool, Arg.var s0, Arg.var lcDen, Arg.var lcNum, ()) fun pr2 =>
         Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pr2.fst, Arg.imm 0, ()))
           fun pz2 =>
         Expr.jnz (Arg.var pz2.fst) (Expr.jump Jf.fst ())
           (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_scale_frac"
             (Arg.var pool, Arg.var t0, Arg.var lcDen, Arg.var lcNum, ()) fun pr3 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pr3.fst, Arg.imm 0, ()))
              fun pz3 =>
            Expr.jnz (Arg.var pz3.fst) (Expr.jump Jf.fst ())
              (Expr.group (sig := [[i64]])
                (fun _ => Blocks.cons (fun pk1 =>
                  Expr.group (sig := [[i64]])
                    (fun _ => Blocks.cons (fun pk2 =>
                      Expr.group (sig := [[i64]])
                        (fun _ => Blocks.cons (fun pk3 =>
                          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ()))
                            fun pt =>
                          Expr.store (Arg.var savedTop) (Arg.var pt.fst)
                            (Expr.ret (Arg.var pk3.fst, ())))
                          Blocks.nil)
                        fun J3 =>
                        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                            (Arg.var pk2.fst, Arg.imm 0, ()))
                          fun pok2 =>
                        Expr.jnz (Arg.var pok2.fst)
                          (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                              (Arg.var t, Arg.imm 0, ()))
                            fun pt0 =>
                           Expr.jnz (Arg.var pt0.fst)
                             (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
                               (Arg.var arena, Arg.var t, Arg.var t0, ()) fun pst =>
                              Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                (Arg.var pst.fst, Arg.imm 0, ())) fun pzt =>
                              Expr.jnz (Arg.var pzt.fst) (Expr.jump J3.fst (Arg.imm 0, ()))
                                (Expr.jump J3.fst (Arg.var pk2.fst, ())))
                             (Expr.jump J3.fst (Arg.var pk2.fst, ())))
                          (Expr.jump J3.fst (Arg.var pk2.fst, ()))) Blocks.nil)
                    fun J2 =>
                    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                        (Arg.var pk1.fst, Arg.imm 0, ()))
                      fun pok1 =>
                    Expr.jnz (Arg.var pok1.fst)
                      (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                          (Arg.var s, Arg.imm 0, ()))
                        fun ps0 =>
                       Expr.jnz (Arg.var ps0.fst)
                         (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
                           (Arg.var arena, Arg.var s, Arg.var s0, ()) fun pss =>
                          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                            (Arg.var pss.fst, Arg.imm 0, ())) fun pzs =>
                          Expr.jnz (Arg.var pzs.fst) (Expr.jump J2.fst (Arg.imm 0, ()))
                            (Expr.jump J2.fst (Arg.var pk1.fst, ())))
                         (Expr.jump J2.fst (Arg.var pk1.fst, ())))
                      (Expr.jump J2.fst (Arg.var pk1.fst, ()))) Blocks.nil)
                fun J1 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var g, Arg.imm 0, ()))
                  fun pg0 =>
                Expr.jnz (Arg.var pg0.fst)
                  (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
                    (Arg.var arena, Arg.var g, Arg.var r0, ()) fun psg =>
                   Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                     (Arg.var psg.fst, Arg.imm 0, ())) fun pzg =>
                   Expr.jnz (Arg.var pzg.fst) (Expr.jump J1.fst (Arg.imm 0, ()))
                     (Expr.jump J1.fst (Arg.imm 1, ())))
                  (Expr.jump J1.fst (Arg.imm 1, ()))))))

private def XgcdPostCore (ctx pool arena g s t a b : Val i64) (st : PoolState)
    (arFit arT : ArenaState) (A B : FmpqPoly) (allocG allocS allocT allocA allocB : Nat)
    (dG dS dT dA dB dRest : BitVec 64 → Prop) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena arT ⋆
    MemDom arFit.retired ⋆ MemDom dRest ⋆ XgcdOptSlots g s t allocG allocS allocT dG dS dT ⋆
    XgcdStaticTail st a b A B allocA allocB dA dB R

private def XgcdPostBg (ctx pool arena a b : Val i64) (st stC : PoolState)
    (arFit : ArenaState) (A B : FmpqPoly) (allocA allocB : Nat)
    (dA dB dRest : BitVec 64 → Prop) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stC ⋆
    MemDom arFit.retired ⋆ MemDom dRest ⋆ XgcdStaticTail st a b A B allocA allocB dA dB R

private theorem xgcd_post_release {ctx pool arena a b r0 s0 t0 : Val i64}
    {st stF : PoolState} {arFit arT : ArenaState} {A B : FmpqPoly}
    {allocA allocB cap : Nat} {dA dB dR0 dS0 dT0 dRest : BitVec 64 → Prop}
    {Pout R : Mem 64 → Prop} {mF : Mem 64}
    (hExtF : st.Extends stF) (harT : arT.Wf) (hExtFT : arFit.clearRetired.Extends arT)
    (hcov : ∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) ∨ arT.retired k) ↔
      inRange (arFit.bufPtr + BitVec.ofNat 64 arFit.top) (arT.top - arFit.top) k)
    (hmF : (FlintArenaAt arena arT ⋆ Pout ⋆
      XgcdTripleSlots r0 s0 t0 cap dR0 dS0 dT0 ⋆
      XgcdPostBg ctx pool arena a b st stF arFit A B allocA allocB dA dB dRest R) mF) :
    storeOk mF i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena stF arFit ⋆ Pout ⋆
      WithDom (FmpqPolyAtCap stF a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap stF b B allocB) dB ⋆ R)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)) := by
  unfold XgcdTripleSlots XgcdPostBg XgcdStaticTail at hmF
  have h0 := withDom_toMemDom (fperm% hmF : (WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ _) mF)
  have h1 := withDom_toMemDom (fperm% h0 : (WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆ _) mF)
  have h2 := withDom_toMemDom (fperm% h1 : (WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ _) mF)
  have hD := xgcd_merge4_memDom
    (fperm% h2 : (MemDom dR0 ⋆ MemDom dS0 ⋆ MemDom dT0 ⋆ MemDom dRest ⋆ _) mF)
  obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := arFit) (arF := arT)
    (dDead := fun k => dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) (m := mF) harT
    hExtFT.1 hExtFT.2.1 hExtFT.2.2.1 hcov (fperm% hD)
  have hA' := qp_xgcd_atCap_mono hExtF (fperm% hmRel :
    (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
  have hB' := qp_xgcd_atCap_mono hExtF (fperm% hA' :
    (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
  have hC := qp_ctxPtrs_pack (fperm% hB' :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
     FlintArenaAt arena arFit ⋆ _)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
  exact ⟨hstT, fperm% hC⟩

private theorem xgcd_post_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {ctx pool arena g s t a b r0 s0 t0 : Val i64}
    {st stL : PoolState} {arFit arT : ArenaState} {A B R0 S0 T0 : FmpqPoly}
    {allocG allocS allocT allocA allocB cap : Nat}
    {dG dS dT dA dB dR0 dS0 dT0 dRest : BitVec 64 → Prop} {R : Mem 64 → Prop} {ml : Mem 64}
    (hwfL : stL.Wf) (hExt0L : st.Extends stL) (harT : arT.Wf)
    (hExtFT : arFit.clearRetired.Extends arT)
    (hcov : ∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) ∨ arT.retired k) ↔
      inRange (arFit.bufPtr + BitVec.ofNat 64 arFit.top) (arT.top - arFit.top) k)
    (hA : qPolyIsNormal A) (hB : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hR0 : qPolyIsNormal R0) (hR0ne : R0 ≠ [])
    (hS0 : qPolyIsNormal S0) (hT0 : qPolyIsNormal T0)
    (hbez : qPolyAdd (qPolyMul S0 A) (qPolyMul T0 B) = R0)
    (hcd : ∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔ qPolyDivides d R0)
    (hS0le : S0.length ≤ B.length + 1) (hT0le : T0.length ≤ A.length + 1)
    (hFitG : g ≠ 0#64 → min A.length B.length ≤ allocG)
    (hFitS : s ≠ 0#64 → B.length + 1 ≤ allocS)
    (hFitT : t ≠ 0#64 → A.length + 1 ≤ allocT)
    (hml : (FlintPolyCtxPtrs ctx pool arena stL arT ⋆ MemDom dRest ⋆
      WithDom (FmpqPolyAtCap stL r0 R0 cap) dR0 ⋆
      WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆
      WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆
      XgcdFrameRest arFit g s t a b st A B allocG allocS allocT allocA allocB dG dS dT dA dB R) ml)
    (hDone : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (FlintPolyCtxPtrs ctx pool arena st' arFit ⋆ FmpqPolyOptAtCap st' g G allocG dG ⋆
         FmpqPolyOptAtCap st' s S allocS dS ⋆ FmpqPolyOptAtCap st' t T allocT dT ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' arFit ⋆ FmpqPolyOptSlotCap g allocG dG ⋆
         FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X (xgcdPostLoopExpr pool arena (BitVec.ofNat 64 arFit.top) g s t r0 s0 t0) ml := by
  obtain ⟨cs0, den0, cR0, lcNumH, lcDenH, _, _, _, _, _, hlcDen, hdd0, hinvEq, hmonic,
    hldC, hldL, hldLc, hldD, hstD, hraw0⟩ :=
    qp_xgcd_set_den_to_lc hR0ne
      (fperm% hml : (WithDom (FmpqPolyAtCap stL r0 R0 cap) dR0 ⋆ _) ml)
  obtain ⟨hxgcdSpec, hGlenLe⟩ := qPolyXgcd_finish hA hB hAne hBne hR0 hR0ne hbez hcd
  let G := qPolyMakeMonic R0
  let S := qPolyScale ((1 : Rat) / qPolyLead R0) S0
  let T := qPolyScale ((1 : Rat) / qPolyLead R0) T0
  have hinvNz : (1 : Rat) / qPolyLead R0 ≠ 0 := xgcd_one_div_ne_zero (qPolyLead_ne_zero hR0 hR0ne)
  have hGlen : G.length ≤ min A.length B.length := hGlenLe
  have hSlen : S.length ≤ B.length + 1 := by
    rw [show S.length = S0.length from qp_xgcd_scale_len hS0 hinvNz]; exact hS0le
  have hTlen : T.length ≤ A.length + 1 := by
    rw [show T.length = T0.length from qp_xgcd_scale_len hT0 hinvNz]; exact hT0le
  dsimp only [xgcdPostLoopExpr]
  fsteps_straight; refine wp_ld hldC ?_; fsteps_straight; refine wp_ld hldL ?_
  fsteps_straight; refine wp_ld hldLc ?_; fsteps_straight; refine wp_ld hldD ?_
  refine wp_store_off hstD ?_
  refine wp_join_state0 (α := Unit) (fun _ mf =>
    ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (FlintArenaAt arena arT ⋆ XgcdOptSlots g s t allocG allocS allocT dG dS dT ⋆
       XgcdTripleSlots r0 s0 t0 cap dR0 dS0 dT0 ⋆
       XgcdPostBg ctx pool arena a b st stF arFit A B allocA allocB dA dB dRest R) mf)
    (fun _ _ mf h => by
      rcases h with ⟨stF, hwfF, hExtF, hmf⟩
      obtain ⟨hstT, hmRel⟩ := xgcd_post_release hExtF harT hExtFT hcov hmf
      unfold XgcdOptSlots at hmRel
      exact wp_store_off hstT (by
        fsteps_straight
        exact (hDone 0#64 stF _ (Or.inl rfl) hwfF hExtF).2 rfl (fperm% hmRel)))
    (fun Jf hJf => ?_)
  have hrawU := qp_ctxPtrs_unpack (fperm% hraw0 :
    (FlintPolyCtxPtrs ctx pool arena stL arT ⋆ _) (storeMem ml i64 (r0 + 8#64) lcNumH))
  have hrawB : (BiPool.At pool stL ⋆
      WithDom (FmpqPolyRawAtCap stL r0 cs0 (cs0.getD (cs0.length - 1) 0) cap) dR0 ⋆
      WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆
      WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆
      XgcdPostCore ctx pool arena g s t a b st arFit arT A B allocG allocS allocT allocA allocB
        dG dS dT dA dB dRest R)
      (storeMem ml i64 (r0 + 8#64) lcNumH) := by
    unfold XgcdFrameRest at hrawU; unfold XgcdPostCore; fperm hrawU
  refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
  refine ⟨stL, cs0, cs0.getD (cs0.length - 1) 0, cap, dR0, _, hwfL, fperm% hrawB, ?_⟩
  dsimp only; intro _ st1 m1 _ hwf1 hExtL1
  have hExt01 := PoolState.Extends.trans hExt0L hExtL1
  constructor
  · intro _ hm1; fguard
    rw [hmonic] at hm1
    have hm1S := qp_xgcd_atCap_mono hExtL1
      (fperm% hm1 : (WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ _) m1)
    refine wp_call_spec hScale ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, S0, (den0 : Int), cs0.getD (cs0.length - 1) 0, cap, dS0, _, hwf1,
      BigInt.Denotes.mono hExtL1 hdd0, BigInt.Denotes.mono hExtL1 hlcDen, fperm% hm1S, ?_⟩
    dsimp only; intro _ st2 m2 _ hwf2 hExt12
    have hExt02 := PoolState.Extends.trans hExt01 hExt12
    have hExtL2 := PoolState.Extends.trans hExtL1 hExt12
    constructor
    · intro _ _ hm2; fguard
      rw [hinvEq] at hm2
      have hm2T := qp_xgcd_atCap_mono hExtL2
        (fperm% hm2 : (WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ _) m2)
      refine wp_call_spec hScale ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, T0, (den0 : Int), cs0.getD (cs0.length - 1) 0, cap, dT0, _, hwf2,
        BigInt.Denotes.mono hExtL2 hdd0, BigInt.Denotes.mono hExtL2 hlcDen, fperm% hm2T, ?_⟩
      dsimp only; intro _ st3 m3 _ hwf3 hExt23
      have hExt03 := PoolState.Extends.trans hExt02 hExt23
      constructor
      · intro _ _ hm3; fguard
        rw [hinvEq] at hm3
        have hm3R0 := qp_xgcd_atCap_mono (PoolState.Extends.trans hExt12 hExt23)
          (fperm% hm3 : (WithDom (FmpqPolyAtCap st1 r0 G cap) dR0 ⋆ _) m3)
        have hm3S0 := qp_xgcd_atCap_mono hExt23
          (fperm% hm3R0 : (WithDom (FmpqPolyAtCap st2 s0 S cap) dS0 ⋆ _) m3)
        have hm3Bg : (FlintArenaAt arena arT ⋆
            FmpqPolyOptSlotCap g allocG dG ⋆ FmpqPolyOptSlotCap s allocS dS ⋆
            FmpqPolyOptSlotCap t allocT dT ⋆
            WithDom (FmpqPolyAtCap st3 r0 G cap) dR0 ⋆ WithDom (FmpqPolyAtCap st3 s0 S cap) dS0 ⋆
            WithDom (FmpqPolyAtCap st3 t0 T cap) dT0 ⋆
            XgcdPostBg ctx pool arena a b st st3 arFit A B allocA allocB dA dB dRest R) m3 := by
          unfold XgcdPostCore XgcdOptSlots at hm3S0; unfold XgcdPostBg; fperm hm3S0
        refine xgcd_post_commit_first_wp hSet hwf3 harT
          (fun hg => Nat.le_trans hGlen (hFitG hg))
          (fperm% hm3Bg) fun ok1 mG hok1 hmG => ?_
        fsteps_straight
        refine xgcd_post_commit_next_wp hSet hwf3 harT hok1
          (fun hs => Nat.le_trans hSlen (hFitS hs))
          (Pprev := fun ok => if ok = 1#64 then FmpqPolyOptAtCap st3 g G allocG dG
                              else FmpqPolyOptSlotCap g allocG dG)
          (fun hm' => by
            simp only [↓reduceIte] at hm'
            simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
            exact qp_xgcd_optAt_to_slot hm')
          (fperm% hmG) fun ok2 mS hok2 hmS => ?_
        fsteps_straight
        refine xgcd_post_commit_next_wp hSet hwf3 harT hok2
          (fun ht => Nat.le_trans hTlen (hFitT ht))
          (Pprev := fun ok =>
            (if ok = 1#64 then FmpqPolyOptAtCap st3 g G allocG dG
             else FmpqPolyOptSlotCap g allocG dG) ⋆
            (if ok = 1#64 then FmpqPolyOptAtCap st3 s S allocS dS
             else FmpqPolyOptSlotCap s allocS dS))
          (fun hm' => by
            simp only [↓reduceIte] at hm'
            simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
            have h1 := qp_xgcd_optAt_to_slot
              (fperm% hm' : (FmpqPolyOptAtCap st3 g G allocG dG ⋆ _) _)
            have h2 := qp_xgcd_optAt_to_slot
              (fperm% h1 : (FmpqPolyOptAtCap st3 s S allocS dS ⋆ _) _)
            fperm h2)
          (fperm% hmS) fun ok3 mT hok3 hmT => ?_
        have h1 := qp_xgcd_atCap_to_slot
          (fperm% hmT : (WithDom (FmpqPolyAtCap st3 r0 G cap) dR0 ⋆ _) mT)
        have h2 := qp_xgcd_atCap_to_slot
          (fperm% h1 : (WithDom (FmpqPolyAtCap st3 s0 S cap) dS0 ⋆ _) mT)
        have h3 := qp_xgcd_atCap_to_slot
          (fperm% h2 : (WithDom (FmpqPolyAtCap st3 t0 T cap) dT0 ⋆ _) mT)
        have hTslots : (FlintArenaAt arena arT ⋆
            (((if ok3 = 1#64 then FmpqPolyOptAtCap st3 g G allocG dG
               else FmpqPolyOptSlotCap g allocG dG) ⋆
              (if ok3 = 1#64 then FmpqPolyOptAtCap st3 s S allocS dS
               else FmpqPolyOptSlotCap s allocS dS)) ⋆
             (if ok3 = 1#64 then FmpqPolyOptAtCap st3 t T allocT dT
              else FmpqPolyOptSlotCap t allocT dT)) ⋆
            XgcdTripleSlots r0 s0 t0 cap dR0 dS0 dT0 ⋆
            XgcdPostBg ctx pool arena a b st st3 arFit A B allocA allocB dA dB dRest R) mT := by
          unfold XgcdTripleSlots; fperm h3
        obtain ⟨hstT, hmRel⟩ := xgcd_post_release hExt03 harT hExtFT hcov hTslots
        refine wp_store_off hstT ?_; fsteps_straight
        rcases hok3 with rfl | rfl
        · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmRel
          exact (hDone 0#64 st3 _ (Or.inl rfl) hwf3 hExt03).2 rfl (fperm% hmRel)
        · simp only [↓reduceIte] at hmRel
          exact (hDone 1#64 st3 _ (Or.inr rfl) hwf3 hExt03).1 rfl G S T hxgcdSpec (fperm% hmRel)
      · intro _ hm3; fguard
        have h1 := qp_xgcd_atCap_to_slot
          (fperm% hm3 : (WithDom (FmpqPolyAtCap st1 r0 G cap) dR0 ⋆ _) m3)
        have h2 := qp_xgcd_atCap_to_slot
          (fperm% h1 : (WithDom (FmpqPolyAtCap st2 s0 S cap) dS0 ⋆ _) m3)
        refine hJf () m3 ⟨st3, hwf3, hExt03, ?_⟩
        unfold XgcdPostCore at h2; unfold XgcdTripleSlots XgcdPostBg; fperm h2
    · intro _ hm2; fguard
      have h1 := qp_xgcd_atCap_to_slot
        (fperm% hm2 : (WithDom (FmpqPolyAtCap st1 r0 G cap) dR0 ⋆ _) m2)
      have h2 := qp_xgcd_atCap_to_slot
        (fperm% h1 : (WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ _) m2)
      refine hJf () m2 ⟨st2, hwf2, hExt02, ?_⟩
      unfold XgcdPostCore at h2; unfold XgcdTripleSlots XgcdPostBg; fperm h2
  · intro _ hm1; fguard
    have h1 := qp_xgcd_atCap_to_slot
      (fperm% hm1 : (WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ _) m1)
    have h2 := qp_xgcd_atCap_to_slot
      (fperm% h1 : (WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ _) m1)
    refine hJf () m1 ⟨st1, hwf1, hExt01, ?_⟩
    unfold XgcdPostCore at h2; unfold XgcdTripleSlots XgcdPostBg; fperm h2

private theorem xgcd_set_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {arena dst src : Val i64} {Jf : Cont []} {st : PoolState} {arT : ArenaState}
    {P : FmpqPoly} {allocD allocS : Nat} {dDst dSrc : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont [i64]}
    (hwf : st.Wf) (harT : arT.Wf) (hPle : P.length ≤ allocD)
    (hm : (FlintArenaAt arena arT ⋆ WithDom (FmpqPolySlotCap dst allocD) dDst ⋆
      WithDom (FmpqPolyAtCap st src P allocS) dSrc ⋆ R) m)
    (hOk : ∀ m', (FlintArenaAt arena arT ⋆ WithDom (FmpqPolyAtCap st dst P allocD) dDst ⋆
      WithDom (FmpqPolyAtCap st src P allocS) dSrc ⋆ R) m' → wp Γ Q X k m')
    (hFail : ∀ m', (FlintArenaAt arena arT ⋆ WithDom (FmpqPolySlotCap dst allocD) dDst ⋆
      WithDom (FmpqPolyAtCap st src P allocS) dSrc ⋆ R) m' → Jf () m') :
    wp Γ Q X (
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
        (Arg.var arena, Arg.var dst, Arg.var src, ()) fun pa =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pa.fst, Arg.imm 0, ()))
        fun pza =>
      Expr.jnz (Arg.var pza.fst) (Expr.jump Jf ()) k) m := by
  have hne : dst ≠ src := qp_xgcd_slot_at_ne (m := m) (fperm% hm)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, arT, P, allocD, allocS, dDst, dSrc, R, hwf, harT, ?_, ?_⟩
  · unfold FmpqPolyUnaryCapPre; simp only [hne, ↓reduceIte]; fperm hm
  dsimp only; intro _ _ _ _ m' _ _ _ _ hNoR
  obtain ⟨h1, h2, h3⟩ := hNoR hPle; rw [h1, h2, h3]
  constructor
  · intro _ hm'; fguard
    unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
    exact hOk m' (fperm% hm')
  · intro _ hm'; fguard
    unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
    exact hFail m' (fperm% hm')

private theorem xgcd_shift_triple_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {arena p0 p1 p2 : Val i64} {Jf : Cont []} {st : PoolState} {arT : ArenaState}
    {P1 P2 : FmpqPoly} {cap : Nat} {d0 d1 d2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont [i64]}
    (hwf : st.Wf) (harT : arT.Wf) (hP1le : P1.length ≤ cap) (hP2le : P2.length ≤ cap)
    (hm : (FlintArenaAt arena arT ⋆ XgcdTriplePre st p0 p1 p2 P1 P2 cap d0 d1 d2 ⋆ R) m)
    (hOk : ∀ m', (FlintArenaAt arena arT ⋆ XgcdTripleAt st p0 p1 p2 P1 P2 cap d0 d1 d2 ⋆ R) m' →
      wp Γ Q X k m')
    (hFail : ∀ m', (FlintArenaAt arena arT ⋆ XgcdTripleSlots p0 p1 p2 cap d0 d1 d2 ⋆ R) m' →
      Jf () m') :
    wp Γ Q X (
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
        (Arg.var arena, Arg.var p0, Arg.var p1, ()) fun pa1 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pa1.fst, Arg.imm 0, ()))
        fun pza1 =>
      Expr.jnz (Arg.var pza1.fst) (Expr.jump Jf ())
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
          (Arg.var arena, Arg.var p1, Arg.var p2, ()) fun pa2 =>
         Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pa2.fst, Arg.imm 0, ()))
           fun pza2 =>
         Expr.jnz (Arg.var pza2.fst) (Expr.jump Jf ()) k)) m := by
  unfold XgcdTriplePre at hm
  refine xgcd_set_step_wp hSet hwf harT hP1le (fperm% hm) (fun m1 hm1 => ?_) (fun m1 hm1 => ?_)
  · have h1 := qp_xgcd_atCap_to_slot
      (fperm% hm1 : (WithDom (FmpqPolyAtCap st p1 P1 cap) d1 ⋆ _) m1)
    refine xgcd_set_step_wp hSet hwf harT hP2le (fperm% h1) (fun m2 hm2 => ?_) (fun m2 hm2 => ?_)
    · have h2 := qp_xgcd_atCap_to_slot
        (fperm% hm2 : (WithDom (FmpqPolyAtCap st p2 P2 cap) d2 ⋆ _) m2)
      refine hOk m2 ?_; unfold XgcdTripleAt; fperm h2
    · have h2 := qp_xgcd_atCap_to_slot
        (fperm% hm2 : (WithDom (FmpqPolyAtCap st p0 P1 cap) d0 ⋆ _) m2)
      have h3 := qp_xgcd_atCap_to_slot
        (fperm% h2 : (WithDom (FmpqPolyAtCap st p2 P2 cap) d2 ⋆ _) m2)
      refine hFail m2 ?_; unfold XgcdTripleSlots; fperm h3
  · have h1 := qp_xgcd_atCap_to_slot
      (fperm% hm1 : (WithDom (FmpqPolyAtCap st p1 P1 cap) d1 ⋆ _) m1)
    have h2 := qp_xgcd_atCap_to_slot
      (fperm% h1 : (WithDom (FmpqPolyAtCap st p2 P2 cap) d2 ⋆ _) m1)
    refine hFail m1 ?_; unfold XgcdTripleSlots; fperm h2

private abbrev xgcdShiftExpr (arena savedTop loopTop r0 r1 r2 s0 s1 s2 t0 t1 t2 : Val i64)
    (Jnext : Cont []) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
      Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.imm 0, ()))) Blocks.nil)
    fun Jf2 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
      (Arg.var arena, Arg.var r0, Arg.var r1, ()) fun pa1 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pa1.fst, Arg.imm 0, ()))
      fun pza1 =>
    Expr.jnz (Arg.var pza1.fst) (Expr.jump Jf2.fst ())
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
        (Arg.var arena, Arg.var r1, Arg.var r2, ()) fun pa2 =>
       Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pa2.fst, Arg.imm 0, ()))
         fun pza2 =>
       Expr.jnz (Arg.var pza2.fst) (Expr.jump Jf2.fst ())
         (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
           (Arg.var arena, Arg.var s0, Arg.var s1, ()) fun pa3 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pa3.fst, Arg.imm 0, ()))
            fun pza3 =>
          Expr.jnz (Arg.var pza3.fst) (Expr.jump Jf2.fst ())
            (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
              (Arg.var arena, Arg.var s1, Arg.var s2, ()) fun pa4 =>
             Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                 (Arg.var pa4.fst, Arg.imm 0, ())) fun pza4 =>
             Expr.jnz (Arg.var pza4.fst) (Expr.jump Jf2.fst ())
               (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
                 (Arg.var arena, Arg.var t0, Arg.var t1, ()) fun pa5 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                    (Arg.var pa5.fst, Arg.imm 0, ())) fun pza5 =>
                Expr.jnz (Arg.var pza5.fst) (Expr.jump Jf2.fst ())
                  (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
                    (Arg.var arena, Arg.var t1, Arg.var t2, ()) fun pa6 =>
                   Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                       (Arg.var pa6.fst, Arg.imm 0, ())) fun pza6 =>
                   Expr.jnz (Arg.var pza6.fst) (Expr.jump Jf2.fst ())
                     (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
                      Expr.store (Arg.var loopTop) (Arg.var pt.fst) (Expr.jump Jnext ())))))))

private theorem xgcd_shift_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {arena savedTop r0 r1 r2 s0 s1 s2 t0 t1 t2 : Val i64} {Jnext : Cont []}
    {st4 : PoolState} {arT : ArenaState} {R1 R2 S1 S2 T1 T2 : FmpqPoly} {cap : Nat}
    {dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 : BitVec 64 → Prop} {Rbg : Mem 64 → Prop} {m4 : Mem 64}
    (hwf4 : st4.Wf) (harT : arT.Wf)
    (hR1le : R1.length ≤ cap) (hR2le : R2.length ≤ cap)
    (hS1le : S1.length ≤ cap) (hS2le : S2.length ≤ cap)
    (hT1le : T1.length ≤ cap) (hT2le : T2.length ≤ cap)
    (hm4 : (FlintArenaAt arena arT ⋆
      XgcdTriplePre st4 r0 r1 r2 R1 R2 cap dR0 dR1 dR2 ⋆
      XgcdTriplePre st4 s0 s1 s2 S1 S2 cap dS0 dS1 dS2 ⋆
      XgcdTriplePre st4 t0 t1 t2 T1 T2 cap dT0 dT1 dT2 ⋆ Rbg) m4)
    (hNext : ∀ {m' : Mem 64},
      (FlintArenaAt arena arT ⋆
       XgcdTripleAt st4 r0 r1 r2 R1 R2 cap dR0 dR1 dR2 ⋆
       XgcdTripleAt st4 s0 s1 s2 S1 S2 cap dS0 dS1 dS2 ⋆
       XgcdTripleAt st4 t0 t1 t2 T1 T2 cap dT0 dT1 dT2 ⋆ Rbg) m' → Jnext () m')
    (hFail : ∀ {mf : Mem 64},
      (FlintArenaAt arena arT ⋆
       XgcdTripleSlots r0 r1 r2 cap dR0 dR1 dR2 ⋆
       XgcdTripleSlots s0 s1 s2 cap dS0 dS1 dS2 ⋆
       XgcdTripleSlots t0 t1 t2 cap dT0 dT1 dT2 ⋆ Rbg) mf →
      storeOk mf i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mf i64 (arena + 8#64) savedTop)) :
    wp Γ Q X
      (xgcdShiftExpr arena savedTop (BitVec.ofNat 64 arT.top)
        r0 r1 r2 s0 s1 s2 t0 t1 t2 Jnext) m4 := by
  dsimp only [xgcdShiftExpr]
  refine wp_join_state0 (α := Unit) (fun _ mf =>
    (FlintArenaAt arena arT ⋆
     XgcdTripleSlots r0 r1 r2 cap dR0 dR1 dR2 ⋆
     XgcdTripleSlots s0 s1 s2 cap dS0 dS1 dS2 ⋆
     XgcdTripleSlots t0 t1 t2 cap dT0 dT1 dT2 ⋆ Rbg) mf)
    (fun _ _ mf hmf => by
      obtain ⟨h1, h2⟩ := hFail hmf; exact wp_store_off h1 (by fsteps_straight; exact h2))
    (fun Jf2 hJf2 => ?_)
  refine xgcd_shift_triple_wp hSet hwf4 harT hR1le hR2le (fperm% hm4)
    (fun m6 hm6 => ?_) (fun mf hmf => ?_)
  · refine xgcd_shift_triple_wp hSet hwf4 harT hS1le hS2le (fperm% hm6)
      (fun m8 hm8 => ?_) (fun mf hmf => ?_)
    · refine xgcd_shift_triple_wp hSet hwf4 harT hT1le hT2le (fperm% hm8)
        (fun m10 hm10 => ?_) (fun mf hmf => ?_)
      · obtain ⟨hstL, hm11⟩ := store_cell64 (BitVec.ofNat 64 arT.top)
          (by unfold FlintArenaAt at hm10; fperm hm10 :
            (cell64 (arena + 8#64) (BitVec.ofNat 64 arT.top) ⋆ _) m10)
        have hm11Ar : (FlintArenaAt arena arT ⋆
            XgcdTripleAt st4 r0 r1 r2 R1 R2 cap dR0 dR1 dR2 ⋆
            XgcdTripleAt st4 s0 s1 s2 S1 S2 cap dS0 dS1 dS2 ⋆
            XgcdTripleAt st4 t0 t1 t2 T1 T2 cap dT0 dT1 dT2 ⋆ Rbg)
            (storeMem m10 i64 (arena + 8#64) (BitVec.ofNat 64 arT.top)) := by
          unfold FlintArenaAt; fperm hm11
        exact wp_store_off hstL (by fsteps_straight; exact hNext hm11Ar)
      · have h1 := xgcd_tripleAt_to_slots
          (fperm% hmf : (XgcdTripleAt st4 r0 r1 r2 R1 R2 cap dR0 dR1 dR2 ⋆ _) mf)
        have h2 := xgcd_tripleAt_to_slots
          (fperm% h1 : (XgcdTripleAt st4 s0 s1 s2 S1 S2 cap dS0 dS1 dS2 ⋆ _) mf)
        exact hJf2 () mf (fperm% h2)
    · have h1 := xgcd_tripleAt_to_slots
        (fperm% hmf : (XgcdTripleAt st4 r0 r1 r2 R1 R2 cap dR0 dR1 dR2 ⋆ _) mf)
      have h2 := xgcd_triplePre_to_slots
        (fperm% h1 : (XgcdTriplePre st4 t0 t1 t2 T1 T2 cap dT0 dT1 dT2 ⋆ _) mf)
      exact hJf2 () mf (fperm% h2)
  · have h1 := xgcd_triplePre_to_slots
      (fperm% hmf : (XgcdTriplePre st4 s0 s1 s2 S1 S2 cap dS0 dS1 dS2 ⋆ _) mf)
    have h2 := xgcd_triplePre_to_slots
      (fperm% h1 : (XgcdTriplePre st4 t0 t1 t2 T1 T2 cap dT0 dT1 dT2 ⋆ _) mf)
    exact hJf2 () mf (fperm% h2)

/-! ## 3. Euclidean Main Loop (`xgcdLoopExpr`, `XgcdLoopInv`, `xgcd_loop_wp`) -/

private theorem xgcd_mul_sub_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    {ctx pool arena q tmp p0 p1 p2 : Val i64} {Jf1 : Cont []}
    {st : PoolState} {arT : ArenaState} {Qp P0 P1 : FmpqPoly} {cap : Nat}
    {dQ dTmp d0 d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hwf : st.Wf) (harT : arT.Wf)
    (hQn : qPolyIsNormal Qp) (hP1n : qPolyIsNormal P1)
    (hP0le : P0.length ≤ cap) (hMulLe : (qPolyMul Qp P1).length ≤ cap)
    (hm : (FlintPolyCtxPtrs ctx pool arena st arT ⋆
      WithDom (FmpqPolyAtCap st q Qp cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
      XgcdTripleAt st p0 p1 p2 P0 P1 cap d0 d1 d2 ⋆ R) m)
    (hOk : ∀ (st2 : PoolState) (m2 : Mem 64), st2.Wf → st.Extends st2 →
      (FlintPolyCtxPtrs ctx pool arena st2 arT ⋆
       WithDom (FmpqPolyAtCap st2 q Qp cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
       XgcdTriplePre st2 p0 p1 p2 P1 (qPolySub P0 (qPolyMul Qp P1)) cap d0 d1 d2 ⋆ R) m2 →
      wp Γ Q X k m2)
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF arT ⋆
       XgcdPairSlots q tmp cap dQ dTmp ⋆ XgcdTripleSlots p0 p1 p2 cap d0 d1 d2 ⋆ R) mF →
      Jf1 () mF) :
    wp Γ Q X (
      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_mul"
        (Arg.var ctx, Arg.var tmp, Arg.var q, Arg.var p1, ()) fun pm =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pm.fst, Arg.imm 0, ()))
        fun pz1 =>
      Expr.jnz (Arg.var pz1.fst) (Expr.jump Jf1 ())
        (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_sub"
          (Arg.var ctx, Arg.var p2, Arg.var p0, Arg.var tmp, ()) fun ps =>
         Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var ps.fst, Arg.imm 0, ()))
           fun pz2 =>
         Expr.jnz (Arg.var pz2.fst) (Expr.jump Jf1 ()) k)) m := by
  unfold XgcdTripleAt at hm
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, st, arT, Qp, P1, cap, cap, cap, dTmp, dQ, d1, _, hwf, harT, fperm% hm, ?_⟩
  dsimp only; intro _ st1 _ _ _ m1 _ hwf1 hExt01 _ _ _ hNoR1
  obtain ⟨h1, h2, h3⟩ := hNoR1 (xgcd_mul_need_le hQn hP1n hMulLe); rw [h1, h2, h3]
  constructor
  · intro _ hm1; fguard
    have hm1P0 := qp_xgcd_atCap_mono hExt01
      (fperm% hm1 : (WithDom (FmpqPolyAtCap st p0 P0 cap) d0 ⋆ _) m1)
    refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, st1, arT, P0, qPolyMul Qp P1, cap, cap, cap, d2, d0, dTmp, _,
      hwf1, harT, fperm% hm1P0, ?_⟩
    dsimp only; intro _ st2 _ _ _ m2 _ hwf2 hExt12 _ _ _ hNoR2
    have hExt02 := PoolState.Extends.trans hExt01 hExt12
    obtain ⟨h1, h2, h3⟩ := hNoR2 (Nat.max_le.mpr ⟨hP0le, hMulLe⟩); rw [h1, h2, h3]
    constructor
    · intro _ hm2; fguard
      have hQ2 := qp_xgcd_atCap_mono hExt12
        (fperm% hm2 : (WithDom (FmpqPolyAtCap st1 q Qp cap) dQ ⋆ _) m2)
      have hP12 := qp_xgcd_atCap_mono hExt12
        (fperm% hQ2 : (WithDom (FmpqPolyAtCap st1 p1 P1 cap) d1 ⋆ _) m2)
      have hP0s := qp_xgcd_atCap_to_slot
        (fperm% hP12 : (WithDom (FmpqPolyAtCap st2 p0 P0 cap) d0 ⋆ _) m2)
      have hTs := qp_xgcd_atCap_to_slot
        (fperm% hP0s : (WithDom (FmpqPolyAtCap st2 tmp (qPolyMul Qp P1) cap) dTmp ⋆ _) m2)
      refine hOk st2 m2 hwf2 hExt02 ?_
      unfold XgcdTriplePre; fperm hTs
    · intro _ hm2; fguard
      have h1 := qp_xgcd_atCap_to_slot
        (fperm% hm2 : (WithDom (FmpqPolyAtCap st1 q Qp cap) dQ ⋆ _) m2)
      have h2 := qp_xgcd_atCap_to_slot
        (fperm% h1 : (WithDom (FmpqPolyAtCap st1 p1 P1 cap) d1 ⋆ _) m2)
      have h3 := qp_xgcd_atCap_to_slot
        (fperm% h2 : (WithDom (FmpqPolyAtCap st2 p0 P0 cap) d0 ⋆ _) m2)
      have h4 := qp_xgcd_atCap_to_slot
        (fperm% h3 : (WithDom (FmpqPolyAtCap st2 tmp (qPolyMul Qp P1) cap) dTmp ⋆ _) m2)
      refine hFail st2 m2 hwf2 hExt02 ?_
      unfold XgcdPairSlots XgcdTripleSlots; fperm h4
  · intro _ hm1; fguard
    have h1 := qp_xgcd_atCap_to_slot
      (fperm% hm1 : (WithDom (FmpqPolyAtCap st1 q Qp cap) dQ ⋆ _) m1)
    have h2 := qp_xgcd_atCap_to_slot
      (fperm% h1 : (WithDom (FmpqPolyAtCap st1 p1 P1 cap) d1 ⋆ _) m1)
    have h3 := qp_xgcd_atCap_to_slot
      (fperm% h2 : (WithDom (FmpqPolyAtCap st p0 P0 cap) d0 ⋆ _) m1)
    refine hFail st1 m1 hwf1 hExt01 ?_
    unfold XgcdPairSlots XgcdTripleSlots; fperm h3

private abbrev xgcdLoopExpr (ctx pool arena savedTop loopTop g s t
    r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp : Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun Js => Blocks.cons (fun _ =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var r1, Arg.imm 16, ())) fun pl =>
      Expr.load i64 (Arg.var pl.fst) fun len1 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var len1, Arg.imm 0, ()))
        fun pg =>
      Expr.jnz (Arg.var pg.fst)
        (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_divrem"
          (Arg.var ctx, Arg.var q, Arg.var r2, Arg.var r0, Arg.var r1, ()) fun pd =>
         Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pd.fst, Arg.imm 0, ()))
           fun pzd =>
         Expr.jnz (Arg.var pzd.fst)
           (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
            Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.imm 0, ())))
           (Expr.group (sig := [[]])
             (fun _ => Blocks.cons (fun _ =>
               Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
               Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.imm 0, ())))
               Blocks.nil)
             fun Jf1 =>
             Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_mul"
               (Arg.var ctx, Arg.var tmp, Arg.var q, Arg.var s1, ()) fun pm1 =>
             Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                 (Arg.var pm1.fst, Arg.imm 0, ())) fun pz1 =>
             Expr.jnz (Arg.var pz1.fst) (Expr.jump Jf1.fst ())
               (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_sub"
                 (Arg.var ctx, Arg.var s2, Arg.var s0, Arg.var tmp, ()) fun ps1 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                    (Arg.var ps1.fst, Arg.imm 0, ())) fun pz2 =>
                Expr.jnz (Arg.var pz2.fst) (Expr.jump Jf1.fst ())
                  (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_mul"
                    (Arg.var ctx, Arg.var tmp, Arg.var q, Arg.var t1, ()) fun pm2 =>
                   Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                       (Arg.var pm2.fst, Arg.imm 0, ())) fun pz3 =>
                   Expr.jnz (Arg.var pz3.fst) (Expr.jump Jf1.fst ())
                     (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_sub"
                       (Arg.var ctx, Arg.var t2, Arg.var t0, Arg.var tmp, ()) fun ps2 =>
                      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                          (Arg.var ps2.fst, Arg.imm 0, ())) fun pz4 =>
                      Expr.jnz (Arg.var pz4.fst) (Expr.jump Jf1.fst ())
                        (xgcdShiftExpr arena savedTop loopTop
                          r0 r1 r2 s0 s1 s2 t0 t1 t2 Js.fst))))))
        (xgcdPostLoopExpr pool arena savedTop g s t r0 s0 t0)) Blocks.nil)
    fun Js => Expr.jump Js.fst ()

private def XgcdLoopFacts (st0 stL : PoolState) (A B R0 R1 S0 S1 T0 T1 : FmpqPoly)
    (cap mu : Nat) : Prop :=
  (stL.Wf ∧ st0.Extends stL ∧ R1.length = mu ∧
   qPolyIsNormal R0 ∧ qPolyIsNormal R1 ∧ R0 ≠ []) ∧
  (qPolyIsNormal S0 ∧ qPolyIsNormal S1 ∧ qPolyIsNormal T0 ∧ qPolyIsNormal T1 ∧
   R0.length ≤ cap ∧ R1.length ≤ cap) ∧
  ((S0 = [] ∨ S0.length + R1.length ≤ B.length + 1) ∧
   (S1 = [] ∨ S1.length + R0.length ≤ B.length + 1) ∧
   (T0 = [] ∨ T0.length + R1.length ≤ A.length + 1) ∧
   (T1 = [] ∨ T1.length + R0.length ≤ A.length + 1) ∧
   qPolyAdd (qPolyMul S0 A) (qPolyMul T0 B) = R0 ∧
   qPolyAdd (qPolyMul S1 A) (qPolyMul T1 B) = R1 ∧
   (∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔
     (qPolyDivides d R0 ∧ qPolyDivides d R1)))

private def XgcdLoopInv (ctx pool arena g s t a b
    r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp : Val i64)
    (st0 : PoolState) (arFit arT : ArenaState) (A B : FmpqPoly)
    (allocG allocS allocT allocA allocB cap : Nat)
    (dG dS dT dA dB dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 dQ dTmp : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (mu : Nat) (m : Mem 64) : Prop :=
  ∃ (stL : PoolState) (R0 R1 S0 S1 T0 T1 : FmpqPoly),
    XgcdLoopFacts st0 stL A B R0 R1 S0 S1 T0 T1 cap mu ∧
    (FlintPolyCtxPtrs ctx pool arena stL arT ⋆
     XgcdTripleAt stL r0 r1 r2 R0 R1 cap dR0 dR1 dR2 ⋆
     XgcdTripleAt stL s0 s1 s2 S0 S1 cap dS0 dS1 dS2 ⋆
     XgcdTripleAt stL t0 t1 t2 T0 T1 cap dT0 dT1 dT2 ⋆
     XgcdPairSlots q tmp cap dQ dTmp ⋆
     XgcdFrameRest arFit g s t a b st0 A B allocG allocS allocT allocA allocB dG dS dT dA dB R) m

private theorem xgcd_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec)
    {ctx pool arena g s t a b r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp : Val i64}
    {st : PoolState} {arFit arT : ArenaState} {A B : FmpqPoly}
    {allocG allocS allocT allocA allocB cap : Nat}
    {dG dS dT dA dB dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 dQ dTmp : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m0 : Mem 64} {mu0 : Nat}
    (harT : arT.Wf) (hExtFT : arFit.clearRetired.Extends arT)
    (hA : qPolyIsNormal A) (hB : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hcapDef : cap = A.length + B.length + 2)
    (hqNe : q ≠ 0#64) (hr2Ne : r2 ≠ 0#64)
    (hFitG : g ≠ 0#64 → min A.length B.length ≤ allocG)
    (hFitS : s ≠ 0#64 → B.length + 1 ≤ allocS)
    (hFitT : t ≠ 0#64 → A.length + 1 ≤ allocT)
    (hcov : ∀ k, (((dR0 k ∨ dR1 k ∨ dR2 k) ∨ (dS0 k ∨ dS1 k ∨ dS2 k) ∨
        (dT0 k ∨ dT1 k ∨ dT2 k) ∨ (dQ k ∨ dTmp k)) ∨ arT.retired k) ↔
      inRange (arFit.bufPtr + BitVec.ofNat 64 arFit.top) (arT.top - arFit.top) k)
    (hm0 : XgcdLoopInv ctx pool arena g s t a b r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp
      st arFit arT A B allocG allocS allocT allocA allocB cap
      dG dS dT dA dB dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 dQ dTmp R mu0 m0)
    (hDone : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (FlintPolyCtxPtrs ctx pool arena st' arFit ⋆ FmpqPolyOptAtCap st' g G allocG dG ⋆
         FmpqPolyOptAtCap st' s S allocS dS ⋆ FmpqPolyOptAtCap st' t T allocT dT ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' arFit ⋆ FmpqPolyOptSlotCap g allocG dG ⋆
         FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X (xgcdLoopExpr ctx pool arena (BitVec.ofNat 64 arFit.top) (BitVec.ofNat 64 arT.top)
      g s t r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp) m0 := by
  have hBcap : B.length + 1 ≤ cap := hcapDef ▸ xgcd_add1_le_cap_right A.length B.length
  have hAcap : A.length + 1 ≤ cap := hcapDef ▸ xgcd_add1_le_cap_left A.length B.length
  have hFail11 : ∀ {stF : PoolState} {mF : Mem 64}, stF.Wf → st.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF arT ⋆
       XgcdTripleSlots r0 r1 r2 cap dR0 dR1 dR2 ⋆ XgcdTripleSlots s0 s1 s2 cap dS0 dS1 dS2 ⋆
       XgcdTripleSlots t0 t1 t2 cap dT0 dT1 dT2 ⋆ XgcdPairSlots q tmp cap dQ dTmp ⋆
       XgcdFrameRest arFit g s t a b st A B allocG allocS allocT allocA allocB dG dS dT dA dB R)
      mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)) := by
    intro stF mF hwfF hExtF hmF
    obtain ⟨hstT, hC⟩ := xgcd_release_fail11 hExtF harT hExtFT hcov hmF
    exact ⟨hstT, (hDone 0#64 stF _ (Or.inl rfl) hwfF hExtF).2 rfl hC⟩
  dsimp only [xgcdLoopExpr]
  refine wp_loop_group (ts := []) (Inv := fun mu _ ml =>
    XgcdLoopInv ctx pool arena g s t a b r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp
      st arFit arT A B allocG allocS allocT allocA allocB cap
      dG dS dT dA dB dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 dQ dTmp R mu ml) ?_ ?_
  · intro _J mu _ ml ih hInv
    rcases hInv with ⟨stL, R0, R1, S0, S1, T0, T1, hF, hml⟩
    rcases hF with ⟨⟨hwfL, hExt0L, hmu, hR0n, hR1n, hR0ne⟩,
      ⟨hS0n, hS1n, hT0n, hT1n, hR0le, hR1le⟩,
      ⟨hS0d, hS1d, hT0d, hT1d, hbez0, hbez1, hcdL⟩⟩
    obtain ⟨cs1, _, _, _, _, _, _, _, _, _, _, hPl1, hlen1, hal1, hlt1, _, _, _, hflat1⟩ :=
      fmpqPolyAtCap_withDom_unpack (by
        unfold XgcdTripleAt at hml
        exact (fperm% hml : (WithDom (FmpqPolyAtCap stL r1 R1 cap) dR1 ⋆ _) ml))
    have hldL1 : loadVal ml i64 (r1 + 16#64) = some (BitVec.ofNat 64 cs1.length) :=
      loadVal_cell64 (fperm% hflat1)
    have hl1Nat : (BitVec.ofNat 64 cs1.length).toNat = R1.length := by
      rw [xgcd_ofNat_lt58 (xgcd_len_lt58 hlen1 hal1 hlt1), hPl1]
    fsteps_straight; refine wp_ld hldL1 ?_
    fbranch hr1Pos hr1Zero
    · have hR1pos : 0 < R1.length := hl1Nat ▸ hr1Pos
      have hR1ne : R1 ≠ [] := fun h => Nat.ne_of_gt hR1pos (by rw [h]; rfl)
      have hmDiv : (FlintPolyCtxPtrs ctx pool arena stL arT ⋆
          FmpqPolyOptSlotCap q cap dQ ⋆ FmpqPolyOptSlotCap r2 cap dR2 ⋆
          WithDom (FmpqPolyAtCap stL r0 R0 cap) dR0 ⋆
          WithDom (FmpqPolyAtCap stL r1 R1 cap) dR1 ⋆
          (WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
           XgcdTripleAt stL s0 s1 s2 S0 S1 cap dS0 dS1 dS2 ⋆
           XgcdTripleAt stL t0 t1 t2 T0 T1 cap dT0 dT1 dT2 ⋆
           XgcdFrameRest arFit g s t a b st A B allocG allocS allocT allocA allocB
             dG dS dT dA dB R)) ml := by
        change (FlintPolyCtxPtrs ctx pool arena stL arT ⋆
          (WithDom (FmpqPolyAtCap stL r0 R0 cap) dR0 ⋆
           WithDom (FmpqPolyAtCap stL r1 R1 cap) dR1 ⋆
           WithDom (FmpqPolySlotCap r2 cap) dR2) ⋆
          XgcdTripleAt stL s0 s1 s2 S0 S1 cap dS0 dS1 dS2 ⋆
          XgcdTripleAt stL t0 t1 t2 T0 T1 cap dT0 dT1 dT2 ⋆
          (WithDom (FmpqPolySlotCap q cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp) ⋆
          XgcdFrameRest arFit g s t a b st A B allocG allocS allocT allocA allocB
            dG dS dT dA dB R) ml at hml
        rw [qp_xgcd_optSlot_some hqNe, qp_xgcd_optSlot_some hr2Ne]; fperm hml
      refine wp_call_spec hDivrem ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, stL, arT, R0, R1, cap, cap, cap, cap, dQ, dR2, dR0, dR1, _,
        hwfL, harT, hmDiv, ?_⟩
      dsimp only; intro _ stD _ _ _ _ _ mD _ hwfD hExtLD _ _ _ hNoRD
      have hExt0D := PoolState.Extends.trans hExt0L hExtLD
      obtain ⟨h1, h2, h3, h4, h5⟩ := hNoRD
        (Or.inr (xgcd_divrem_q_fit hR1pos hR0le))
        (Or.inr (xgcd_divrem_r_fit hR0le hR1le))
      rw [h1, h2, h3, h4, h5]
      constructor
      · intro _ Qp R2 hdiv hmD; fguard
        rw [qp_xgcd_optAt_some hqNe, qp_xgcd_optAt_some hr2Ne] at hmD
        have hstep := qPolyXgcd_step hA hB hAne hBne hR0n hR1n hR1ne hS0n hS1n
          hT0n hT1n hdiv hbez0 hbez1 hcdL hS0d hS1d hT0d hT1d
        rcases hstep with ⟨hbez2, hcd2, hS1N, hS2N, hT1N, hT2N, hqs1Le, hqt1Le⟩
        have hR2n : qPolyIsNormal R2 := hdiv.2.2.1
        have hR2lt : R2.length < R1.length := by
          rcases hdiv.2.2.2.1 with rfl | h
          · exact hR1pos
          · rw [← hR1n] at h; exact h
        have hR2le : R2.length ≤ cap := Nat.le_trans (Nat.le_of_lt hR2lt) hR1le
        have hS0le : S0.length ≤ cap := Nat.le_trans (xgcd_deg_le hS0d) hBcap
        have hS1le : S1.length ≤ cap := Nat.le_trans (xgcd_deg_le hS1d) hBcap
        have hT0le : T0.length ≤ cap := Nat.le_trans (xgcd_deg_le hT0d) hAcap
        have hT1le : T1.length ≤ cap := Nat.le_trans (xgcd_deg_le hT1d) hAcap
        have hS2le : (qPolySub S0 (qPolyMul Qp S1)).length ≤ cap :=
          Nat.le_trans (xgcd_deg_le hS2N) hBcap
        have hT2le : (qPolySub T0 (qPolyMul Qp T1)).length ≤ cap :=
          Nat.le_trans (xgcd_deg_le hT2N) hAcap
        have hqs1Cap : (qPolyMul Qp S1).length ≤ cap := Nat.le_trans hqs1Le hBcap
        have hqt1Cap : (qPolyMul Qp T1).length ≤ cap := Nat.le_trans hqt1Le hAcap
        refine wp_join_state0 (α := Unit) (fun _ mf =>
          ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
            (FlintPolyCtxPtrs ctx pool arena stF arT ⋆
             XgcdTripleSlots r0 r1 r2 cap dR0 dR1 dR2 ⋆
             XgcdTripleSlots s0 s1 s2 cap dS0 dS1 dS2 ⋆
             XgcdTripleSlots t0 t1 t2 cap dT0 dT1 dT2 ⋆
             XgcdPairSlots q tmp cap dQ dTmp ⋆
             XgcdFrameRest arFit g s t a b st A B allocG allocS allocT allocA allocB
               dG dS dT dA dB R) mf)
          (fun _ _ mf h => by
            rcases h with ⟨stF, hwfF, hExtF, hmf⟩
            obtain ⟨hstT, hret⟩ := hFail11 hwfF hExtF hmf
            exact wp_store_off hstT (by fsteps_straight; exact hret))
          (fun Jf1 hJf1 => ?_)
        have hmDS := xgcd_tripleAt_mono hExtLD
          (fperm% hmD : (XgcdTripleAt stL s0 s1 s2 S0 S1 cap dS0 dS1 dS2 ⋆ _) mD)
        have hmDT := xgcd_tripleAt_mono hExtLD
          (fperm% hmDS : (XgcdTripleAt stL t0 t1 t2 T0 T1 cap dT0 dT1 dT2 ⋆ _) mD)
        have hmDR0 := qp_xgcd_atCap_to_slot
          (fperm% hmDT : (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆ _) mD)
        have hmDPre : (FlintPolyCtxPtrs ctx pool arena stD arT ⋆
            WithDom (FmpqPolyAtCap stD q Qp cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
            XgcdTripleAt stD s0 s1 s2 S0 S1 cap dS0 dS1 dS2 ⋆
            (XgcdTriplePre stD r0 r1 r2 R1 R2 cap dR0 dR1 dR2 ⋆
             XgcdTripleAt stD t0 t1 t2 T0 T1 cap dT0 dT1 dT2 ⋆
             XgcdFrameRest arFit g s t a b st A B allocG allocS allocT allocA allocB
               dG dS dT dA dB R)) mD := by
          unfold XgcdTriplePre; fperm hmDR0
        refine xgcd_mul_sub_wp hMul hSub hwfD harT hdiv.2.1 hS1n hS0le hqs1Cap hmDPre
          (fun st2 m2 hwf2 hExtD2 hm2 => ?_) (fun stF mF hwfF hExtDF hmF => ?_)
        · have hExt02 := PoolState.Extends.trans hExt0D hExtD2
          have hm2T := xgcd_tripleAt_mono hExtD2
            (fperm% hm2 : (XgcdTripleAt stD t0 t1 t2 T0 T1 cap dT0 dT1 dT2 ⋆ _) m2)
          refine xgcd_mul_sub_wp hMul hSub hwf2 harT hdiv.2.1 hT1n hT0le hqt1Cap
            (fperm% hm2T) (fun st4 m4 hwf4 hExt24 hm4 => ?_) (fun stF mF hwfF hExt2F hmF => ?_)
          · have hExt04 := PoolState.Extends.trans hExt02 hExt24
            have hExtD4 := PoolState.Extends.trans hExtD2 hExt24
            have h4R := xgcd_triplePre_mono hExtD4
              (fperm% hm4 : (XgcdTriplePre stD r0 r1 r2 R1 R2 cap dR0 dR1 dR2 ⋆ _) m4)
            have h4S := xgcd_triplePre_mono hExt24 (fperm% h4R :
              (XgcdTriplePre st2 s0 s1 s2 S1 (qPolySub S0 (qPolyMul Qp S1)) cap
                dS0 dS1 dS2 ⋆ _) m4)
            have h4Q := qp_xgcd_atCap_to_slot
              (fperm% h4S : (WithDom (FmpqPolyAtCap st4 q Qp cap) dQ ⋆ _) m4)
            have h4U := qp_ctxPtrs_unpack
              (fperm% h4Q : (FlintPolyCtxPtrs ctx pool arena st4 arT ⋆ _) m4)
            let Rsh := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
              XgcdPairSlots q tmp cap dQ dTmp ⋆
              XgcdFrameRest arFit g s t a b st A B allocG allocS allocT allocA allocB
                dG dS dT dA dB R
            have hm4Sh : (FlintArenaAt arena arT ⋆
                XgcdTriplePre st4 r0 r1 r2 R1 R2 cap dR0 dR1 dR2 ⋆
                XgcdTriplePre st4 s0 s1 s2 S1 (qPolySub S0 (qPolyMul Qp S1)) cap
                  dS0 dS1 dS2 ⋆
                XgcdTriplePre st4 t0 t1 t2 T1 (qPolySub T0 (qPolyMul Qp T1)) cap
                  dT0 dT1 dT2 ⋆ Rsh) m4 := by
              dsimp only [Rsh]; unfold XgcdPairSlots; fperm h4U
            exact xgcd_shift_wp hSet hwf4 harT hR1le hR2le hS1le hS2le hT1le hT2le hm4Sh
              (fun {m'} hm' => by
                dsimp only [Rsh] at hm'
                have hC := qp_ctxPtrs_pack (fperm% hm' :
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
                   FlintArenaAt arena arT ⋆ _) m')
                exact ih R2.length () m' (hmu ▸ hR2lt)
                  ⟨st4, R1, R2, S1, qPolySub S0 (qPolyMul Qp S1),
                   T1, qPolySub T0 (qPolyMul Qp T1),
                   ⟨⟨hwf4, hExt04, rfl, hR1n, hR2n, hR1ne⟩,
                    ⟨hS1n, qPolyIsNormal_sub _ _, hT1n, qPolyIsNormal_sub _ _, hR1le, hR2le⟩,
                    ⟨hS1N, hS2N, hT1N, hT2N, hbez1, hbez2, hcd2⟩⟩,
                   fperm% hC⟩)
              (fun {mf} hmf => by
                dsimp only [Rsh] at hmf
                have hC := qp_ctxPtrs_pack (fperm% hmf :
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
                   FlintArenaAt arena arT ⋆ _) mf)
                exact hFail11 hwf4 hExt04 (fperm% hC))
          · have h1 := xgcd_triplePre_to_slots
              (fperm% hmF : (XgcdTriplePre stD r0 r1 r2 R1 R2 cap dR0 dR1 dR2 ⋆ _) mF)
            have h2 := xgcd_triplePre_to_slots (fperm% h1 :
              (XgcdTriplePre st2 s0 s1 s2 S1 (qPolySub S0 (qPolyMul Qp S1)) cap
                dS0 dS1 dS2 ⋆ _) mF)
            exact hJf1 () mF ⟨stF, hwfF, PoolState.Extends.trans hExt02 hExt2F, fperm% h2⟩
        · have h1 := xgcd_triplePre_to_slots
            (fperm% hmF : (XgcdTriplePre stD r0 r1 r2 R1 R2 cap dR0 dR1 dR2 ⋆ _) mF)
          have h2 := xgcd_tripleAt_to_slots
            (fperm% h1 : (XgcdTripleAt stD t0 t1 t2 T0 T1 cap dT0 dT1 dT2 ⋆ _) mF)
          exact hJf1 () mF ⟨stF, hwfF, PoolState.Extends.trans hExt0D hExtDF, fperm% h2⟩
      · intro _ hmD; fguard
        rw [qp_xgcd_optSlot_some hqNe, qp_xgcd_optSlot_some hr2Ne] at hmD
        have hR0s := qp_xgcd_atCap_to_slot
          (fperm% hmD : (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆ _) mD)
        have hR1s := qp_xgcd_atCap_to_slot
          (fperm% hR0s : (WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆ _) mD)
        have hSs := xgcd_tripleAt_to_slots
          (fperm% hR1s : (XgcdTripleAt stL s0 s1 s2 S0 S1 cap dS0 dS1 dS2 ⋆ _) mD)
        have hTs := xgcd_tripleAt_to_slots
          (fperm% hSs : (XgcdTripleAt stL t0 t1 t2 T0 T1 cap dT0 dT1 dT2 ⋆ _) mD)
        have hAll : (FlintPolyCtxPtrs ctx pool arena stD arT ⋆
            XgcdTripleSlots r0 r1 r2 cap dR0 dR1 dR2 ⋆
            XgcdTripleSlots s0 s1 s2 cap dS0 dS1 dS2 ⋆
            XgcdTripleSlots t0 t1 t2 cap dT0 dT1 dT2 ⋆
            XgcdPairSlots q tmp cap dQ dTmp ⋆
            XgcdFrameRest arFit g s t a b st A B allocG allocS allocT allocA allocB
              dG dS dT dA dB R) mD := by
          change (FlintPolyCtxPtrs ctx pool arena stD arT ⋆
            (WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
             WithDom (FmpqPolySlotCap r2 cap) dR2) ⋆
            XgcdTripleSlots s0 s1 s2 cap dS0 dS1 dS2 ⋆
            XgcdTripleSlots t0 t1 t2 cap dT0 dT1 dT2 ⋆
            (WithDom (FmpqPolySlotCap q cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp) ⋆
            XgcdFrameRest arFit g s t a b st A B allocG allocS allocT allocA allocB
              dG dS dT dA dB R) mD
          fperm hTs
        exact hFail11 hwfD hExt0D hAll
    · have hR10 : R1 = [] :=
        List.eq_nil_of_length_eq_zero (hl1Nat ▸ Nat.le_zero.mp hr1Zero)
      have hR := xgcd_tripleAt_split_tail
        (fperm% hml : (XgcdTripleAt stL r0 r1 r2 R0 R1 cap dR0 dR1 dR2 ⋆ _) ml)
      have hS := xgcd_tripleAt_split_tail
        (fperm% hR : (XgcdTripleAt stL s0 s1 s2 S0 S1 cap dS0 dS1 dS2 ⋆ _) ml)
      have hT := xgcd_tripleAt_split_tail
        (fperm% hS : (XgcdTripleAt stL t0 t1 t2 T0 T1 cap dT0 dT1 dT2 ⋆ _) ml)
      have hQT := xgcd_pairSlots_to_memDom
        (fperm% hT : (XgcdPairSlots q tmp cap dQ dTmp ⋆ _) ml)
      have hRest := xgcd_merge4_memDom (fperm% hQT :
        (MemDom (fun k => dR1 k ∨ dR2 k) ⋆ MemDom (fun k => dS1 k ∨ dS2 k) ⋆
         MemDom (fun k => dT1 k ∨ dT2 k) ⋆ MemDom (fun k => dQ k ∨ dTmp k) ⋆ _) ml)
      exact xgcd_post_loop_wp hCan hScale hSet (ml := ml) hwfL hExt0L harT hExtFT
        (fun k => xgcd_cov_post_reassoc.symm.trans (hcov k))
        hA hB hAne hBne hR0n hR0ne hS0n hT0n hbez0
        (fun d => (hcdL d).trans
          (by rw [hR10]; exact ⟨fun h => h.1, fun h => ⟨h, qPolyDivides_zero d⟩⟩))
        (xgcd_deg_le hS0d) (xgcd_deg_le hT0d) hFitG hFitS hFitT (fperm% hRest) hDone
  · intro Jw hJw; fsteps_straight; exact hJw mu0 () m0 hm0

/-! ## 4. Temp-Init & 11-Temp Allocation Phase -/

private theorem xgcd_one_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    {arena dst : Val i64} {Jf : Cont []} {st : PoolState} {arT : ArenaState}
    {cap : Nat} {dDst : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hwf : st.Wf) (harT : arT.Wf) (hCap : 1 ≤ cap)
    (hm : (FlintArenaAt arena arT ⋆ WithDom (FmpqPolySlotCap dst cap) dDst ⋆ R) m)
    (hOk : ∀ m', (FlintArenaAt arena arT ⋆ WithDom (FmpqPolyAtCap st dst qPolyOne cap) dDst ⋆ R)
      m' → wp Γ Q X k m')
    (hFail : ∀ m', (FlintArenaAt arena arT ⋆ WithDom (FmpqPolySlotCap dst cap) dDst ⋆ R) m' →
      Jf () m') :
    wp Γ Q X (
      Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_one"
        (Arg.var arena, Arg.var dst, ()) fun pi =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pi.fst, Arg.imm 0, ()))
        fun pzi =>
      Expr.jnz (Arg.var pzi.fst) (Expr.jump Jf ()) k) m := by
  refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, arT, cap, dDst, R, hwf, harT, hm, ?_⟩
  dsimp only; intro _ _ _ _ m' _ _ _ _ hNoR
  obtain ⟨h1, h2, h3⟩ := hNoR hCap; rw [h1, h2, h3]
  constructor
  · intro _ hm'; fguard; exact hOk m' hm'
  · intro _ hm'; fguard; exact hFail m' hm'

private abbrev xgcdInitLoopExpr (ctx pool arena savedTop g s t a b
    r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP : Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
      Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.imm 0, ()))) Blocks.nil)
    fun Jif =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
      (Arg.var arena, Arg.var r0, Arg.var a, ()) fun pi1 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pi1.fst, Arg.imm 0, ()))
      fun pzi1 =>
    Expr.jnz (Arg.var pzi1.fst) (Expr.jump Jif.fst ())
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
        (Arg.var arena, Arg.var r1, Arg.var b, ()) fun pi2 =>
       Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pi2.fst, Arg.imm 0, ()))
         fun pzi2 =>
       Expr.jnz (Arg.var pzi2.fst) (Expr.jump Jif.fst ())
         (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_one"
           (Arg.var arena, Arg.var s0, ()) fun pi3 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pi3.fst, Arg.imm 0, ()))
            fun pzi3 =>
          Expr.jnz (Arg.var pzi3.fst) (Expr.jump Jif.fst ())
            (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_one"
              (Arg.var arena, Arg.var t1, ()) fun pi4 =>
             Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                 (Arg.var pi4.fst, Arg.imm 0, ())) fun pzi4 =>
             Expr.jnz (Arg.var pzi4.fst) (Expr.jump Jif.fst ())
               (Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero"
                 (Arg.var s1, ()) fun _ =>
                Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero"
                  (Arg.var t0, ()) fun _ =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun plt =>
                Expr.load i64 (Arg.var plt.fst) fun loopTop =>
                xgcdLoopExpr ctx pool arena savedTop loopTop g s t
                  r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP))))

private theorem xgcd_init_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec)
    {ctx pool arena g s t a b r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP : Val i64}
    {st : PoolState} {ar3 a11 : ArenaState} {A B : FmpqPoly}
    {allocG1 allocS2 allocT3 allocA allocB cap : Nat}
    {dG1 dS2 dT3 dA dB dR0 dR1 dR2 dS0 dS1 dS2t dT0 dT1 dT2 dQ dTmp : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m11 : Mem 64}
    (hwf : st.Wf) (ha11 : a11.Wf) (hE11 : ar3.clearRetired.Extends a11)
    (hAnorm : qPolyIsNormal A) (hBnorm : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hcap : cap = A.length + B.length + 2) (hqn' : qP ≠ 0#64) (hr2n' : r2 ≠ 0#64)
    (hFitG1 : g ≠ 0#64 → min A.length B.length ≤ allocG1)
    (hFitS2 : s ≠ 0#64 → B.length + 1 ≤ allocS2)
    (hFitT3 : t ≠ 0#64 → A.length + 1 ≤ allocT3)
    (hcovAll : ∀ k, (((dR0 k ∨ dR1 k ∨ dR2 k) ∨ (dS0 k ∨ dS1 k ∨ dS2t k) ∨
        (dT0 k ∨ dT1 k ∨ dT2 k) ∨ (dQ k ∨ dTmp k)) ∨ a11.retired k) ↔
      inRange (ar3.bufPtr + BitVec.ofNat 64 ar3.top) (a11.top - ar3.top) k)
    (hm11 : (FlintPolyCtxPtrs ctx pool arena st a11 ⋆
      XgcdTripleSlots r0 r1 r2 cap dR0 dR1 dR2 ⋆
      XgcdTripleSlots s0 s1 s2 cap dS0 dS1 dS2t ⋆
      XgcdTripleSlots t0 t1 t2 cap dT0 dT1 dT2 ⋆
      XgcdPairSlots qP tmpP cap dQ dTmp ⋆
      XgcdFrameRest ar3 g s t a b st A B allocG1 allocS2 allocT3 allocA allocB
        dG1 dS2 dT3 dA dB R) m11)
    (hQBridge : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (FlintPolyCtxPtrs ctx pool arena st' ar3 ⋆ FmpqPolyOptAtCap st' g G allocG1 dG1 ⋆
         FmpqPolyOptAtCap st' s S allocS2 dS2 ⋆ FmpqPolyOptAtCap st' t T allocT3 dT3 ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar3 ⋆ FmpqPolyOptSlotCap g allocG1 dG1 ⋆
         FmpqPolyOptSlotCap s allocS2 dS2 ⋆ FmpqPolyOptSlotCap t allocT3 dT3 ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X (xgcdInitLoopExpr ctx pool arena (BitVec.ofNat 64 ar3.top) g s t a b
      r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP) m11 := by
  have hAle : A.length ≤ cap := hcap ▸ xgcd_le_cap_left A.length B.length
  have hBle : B.length ≤ cap := hcap ▸ xgcd_le_cap_right A.length B.length
  have h1le : 1 ≤ cap := hcap ▸ xgcd_one_le_cap A.length B.length
  dsimp only [xgcdInitLoopExpr]
  refine wp_join_state0 (α := Unit) (fun _ mf =>
    (FlintPolyCtxPtrs ctx pool arena st a11 ⋆
     XgcdTripleSlots r0 r1 r2 cap dR0 dR1 dR2 ⋆
     XgcdTripleSlots s0 s1 s2 cap dS0 dS1 dS2t ⋆
     XgcdTripleSlots t0 t1 t2 cap dT0 dT1 dT2 ⋆
     XgcdPairSlots qP tmpP cap dQ dTmp ⋆
     XgcdFrameRest ar3 g s t a b st A B allocG1 allocS2 allocT3 allocA allocB
       dG1 dS2 dT3 dA dB R) mf)
    (fun _ _ mf hmf => by
      obtain ⟨hstT, hC⟩ := xgcd_release_fail11 (PoolState.Extends.refl st) ha11 hE11 hcovAll hmf
      exact wp_store_off hstT (by
        fsteps_straight
        exact (hQBridge 0#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hC))
    (fun Jif hJif => ?_)
  have hU := qp_ctxPtrs_unpack (fperm% hm11 : (FlintPolyCtxPtrs ctx pool arena st a11 ⋆ _) m11)
  unfold XgcdFrameRest XgcdStaticTail at hU
  let Rbg0 := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
    MemDom ar3.retired ⋆ XgcdOptSlots g s t allocG1 allocS2 allocT3 dG1 dS2 dT3 ⋆
    XgcdPairSlots qP tmpP cap dQ dTmp ⋆ R
  have hmU : (FlintArenaAt arena a11 ⋆
      WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
      WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
      WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆ WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆
      WithDom (FmpqPolySlotCap s2 cap) dS2t ⋆
      WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
      WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
      WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ Rbg0) m11 := by
    dsimp only [Rbg0]; unfold XgcdTripleSlots at hU; fperm hU
  have hRepackFail : ∀ {mf : Mem 64},
      (FlintArenaAt arena a11 ⋆
       WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
       WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
       WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆ WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆
       WithDom (FmpqPolySlotCap s2 cap) dS2t ⋆
       WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
       WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ Rbg0) mf → Jif () mf := by
    intro mf hmf
    dsimp only [Rbg0] at hmf
    have hC := qp_ctxPtrs_pack (fperm% hmf :
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
       FlintArenaAt arena a11 ⋆ _) mf)
    refine hJif () mf ?_
    unfold XgcdTripleSlots XgcdFrameRest XgcdStaticTail; fperm hC
  refine xgcd_set_step_wp hSet hwf ha11 hAle (fperm% hmU)
    (fun mI1 hmI1 => ?_) (fun mf hmf => hRepackFail (fperm% hmf))
  refine xgcd_set_step_wp hSet hwf ha11 hBle (fperm% hmI1)
    (fun mI2 hmI2 => ?_) (fun mf hmf => by
      have h1 := qp_xgcd_atCap_to_slot
        (fperm% hmf : (WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ _) mf)
      exact hRepackFail (fperm% h1))
  refine xgcd_one_step_wp hOne hwf ha11 h1le (fperm% hmI2)
    (fun mI3 hmI3 => ?_) (fun mf hmf => by
      have h1 := qp_xgcd_atCap_to_slot
        (fperm% hmf : (WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ _) mf)
      have h2 := qp_xgcd_atCap_to_slot
        (fperm% h1 : (WithDom (FmpqPolyAtCap st r1 B cap) dR1 ⋆ _) mf)
      exact hRepackFail (fperm% h2))
  refine xgcd_one_step_wp hOne hwf ha11 h1le (fperm% hmI3)
    (fun mI4 hmI4 => ?_) (fun mf hmf => by
      have h1 := qp_xgcd_atCap_to_slot
        (fperm% hmf : (WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ _) mf)
      have h2 := qp_xgcd_atCap_to_slot
        (fperm% h1 : (WithDom (FmpqPolyAtCap st r1 B cap) dR1 ⋆ _) mf)
      have h3 := qp_xgcd_atCap_to_slot
        (fperm% h2 : (WithDom (FmpqPolyAtCap st s0 qPolyOne cap) dS0 ⋆ _) mf)
      exact hRepackFail (fperm% h3))
  refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, cap, dS1, _, hwf, fperm% hmI4, ?_⟩
  dsimp only; intro mI5 hmI5
  refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, cap, dT0, _, hwf, fperm% hmI5, ?_⟩
  dsimp only; intro mI6 hmI6
  have hldLtop : loadVal mI6 i64 (arena + 8#64) = some (BitVec.ofNat 64 a11.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hmI6; fperm hmI6)
  dsimp only [Rbg0] at hmI6
  have hC6 := qp_ctxPtrs_pack (fperm% hmI6 :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
     FlintArenaAt arena a11 ⋆ _) mI6)
  unfold qPolyZero at hC6
  obtain ⟨hI1, hI2, hI3, hI4⟩ := qp_xgcd_init_inv hAnorm hBnorm
  fsteps_straight; refine wp_ld hldLtop ?_
  refine xgcd_loop_wp hDivrem hMul hSub hSet hCan hScale
    (cap := cap) (m0 := mI6) (mu0 := B.length)
    ha11 hE11 hAnorm hBnorm hAne hBne hcap hqn' hr2n'
    hFitG1 hFitS2 hFitT3 hcovAll
    ⟨st, A, B, qPolyOne, [], [], qPolyOne,
     ⟨⟨hwf, PoolState.Extends.refl st, rfl, hAnorm, hBnorm, hAne⟩,
      ⟨rfl, qPolyIsNormal_nil, qPolyIsNormal_nil, rfl, hAle, hBle⟩,
      ⟨hI3, Or.inl rfl, Or.inl rfl, hI4, hI1, hI2, fun _ => Iff.rfl⟩⟩,
     ?_⟩ hQBridge
  unfold XgcdTripleAt XgcdFrameRest XgcdStaticTail; fperm hC6

private abbrev xgcdTempsAndLoopExpr (ctx pool arena g s t a b la lb : Val i64) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var la, Arg.var lb, ())) fun p11 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p11.fst, Arg.imm 2, ())) fun p12 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p13 =>
  Expr.load i64 (Arg.var p13.fst) fun savedTop =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun r0 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun r1 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun r2 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun s0 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun s1 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun s2 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun t0 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun t1 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun t2 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun qP =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun tmpP =>
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
      Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.imm 0, ()))) Blocks.nil)
    fun Jaf =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r0.fst, Arg.imm 0, ()))
      fun c0 =>
    Expr.jnz (Arg.var c0.fst) (Expr.jump Jaf.fst ())
      (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r1.fst, Arg.imm 0, ()))
         fun c1 =>
       Expr.jnz (Arg.var c1.fst) (Expr.jump Jaf.fst ())
         (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r2.fst, Arg.imm 0, ()))
            fun c2 =>
          Expr.jnz (Arg.var c2.fst) (Expr.jump Jaf.fst ())
            (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                (Arg.var s0.fst, Arg.imm 0, ())) fun c3 =>
             Expr.jnz (Arg.var c3.fst) (Expr.jump Jaf.fst ())
               (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                   (Arg.var s1.fst, Arg.imm 0, ())) fun c4 =>
                Expr.jnz (Arg.var c4.fst) (Expr.jump Jaf.fst ())
                  (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                      (Arg.var s2.fst, Arg.imm 0, ())) fun c5 =>
                   Expr.jnz (Arg.var c5.fst) (Expr.jump Jaf.fst ())
                     (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                         (Arg.var t0.fst, Arg.imm 0, ())) fun c6 =>
                      Expr.jnz (Arg.var c6.fst) (Expr.jump Jaf.fst ())
                        (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                            (Arg.var t1.fst, Arg.imm 0, ())) fun c7 =>
                         Expr.jnz (Arg.var c7.fst) (Expr.jump Jaf.fst ())
                           (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                               (Arg.var t2.fst, Arg.imm 0, ())) fun c8 =>
                            Expr.jnz (Arg.var c8.fst) (Expr.jump Jaf.fst ())
                              (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                  (Arg.var qP.fst, Arg.imm 0, ())) fun c9 =>
                               Expr.jnz (Arg.var c9.fst) (Expr.jump Jaf.fst ())
                                 (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                     (Arg.var tmpP.fst, Arg.imm 0, ())) fun c10 =>
                                  Expr.jnz (Arg.var c10.fst) (Expr.jump Jaf.fst ())
                                    (xgcdInitLoopExpr ctx pool arena savedTop g s t a b
                                      r0.fst r1.fst r2.fst s0.fst s1.fst s2.fst
                                      t0.fst t1.fst t2.fst qP.fst tmpP.fst)))))))))))

private theorem xgcd_temps_and_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec)
    {ctx pool arena g s t a b : Val i64} {st : PoolState} {ar3 : ArenaState}
    {A B : FmpqPoly} {allocG1 allocS2 allocT3 allocA allocB : Nat}
    {dG1 dS2 dT3 dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {mf3 : Mem 64}
    (hwf : st.Wf) (har3 : ar3.Wf)
    (hAnorm : qPolyIsNormal A) (hBnorm : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hltA : A.length < 2 ^ 58) (hltB : B.length < 2 ^ 58)
    (hFitG1 : g ≠ 0#64 → min A.length B.length ≤ allocG1)
    (hFitS2 : s ≠ 0#64 → B.length + 1 ≤ allocS2)
    (hFitT3 : t ≠ 0#64 → A.length + 1 ≤ allocT3)
    (hmf3 : (FlintPolyCtxPtrs ctx pool arena st ar3 ⋆ FmpqPolyOptSlotCap g allocG1 dG1 ⋆
      FmpqPolyOptSlotCap s allocS2 dS2 ⋆ FmpqPolyOptSlotCap t allocT3 dT3 ⋆
      WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mf3)
    (hQBridge : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (FlintPolyCtxPtrs ctx pool arena st' ar3 ⋆ FmpqPolyOptAtCap st' g G allocG1 dG1 ⋆
         FmpqPolyOptAtCap st' s S allocS2 dS2 ⋆ FmpqPolyOptAtCap st' t T allocT3 dT3 ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar3 ⋆ FmpqPolyOptSlotCap g allocG1 dG1 ⋆
         FmpqPolyOptSlotCap s allocS2 dS2 ⋆ FmpqPolyOptSlotCap t allocT3 dT3 ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X (xgcdTempsAndLoopExpr ctx pool arena g s t a b
      (BitVec.ofNat 64 A.length) (BitVec.ofNat 64 B.length)) mf3 := by
  let cap := A.length + B.length + 2
  have hcapNat : (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat = cap :=
    xgcd_cap_toNat hltA hltB
  have hcapPos : 1 ≤ cap := xgcd_one_le_cap A.length B.length
  have hcapLt60 : cap < 2 ^ 60 := xgcd_cap_lt60 hltA hltB
  have hmf3U := qp_ctxPtrs_unpack
    (fperm% hmf3 : (FlintPolyCtxPtrs ctx pool arena st ar3 ⋆ _) mf3)
  have hldTop : loadVal mf3 i64 (arena + 8#64) = some (BitVec.ofNat 64 ar3.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hmf3U; fperm hmf3U)
  dsimp only [xgcdTempsAndLoopExpr]
  fsteps_straight; refine wp_ld hldTop ?_; dsimp only
  have hEnter := arena_enter_frame (fperm% hmf3U : (FlintArenaAt arena ar3 ⋆ _) mf3)
  let Rf := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
    XgcdFrameRest ar3 g s t a b st A B allocG1 allocS2 allocT3 allocA allocB dG1 dS2 dT3 dA dB R
  have hE0 : (FlintArenaAt arena ar3.clearRetired ⋆ (emp ⋆ Rf)) mf3 := by
    dsimp only [Rf]; unfold XgcdFrameRest XgcdOptSlots XgcdStaticTail; fperm hEnter
  have hS0 : AllocChainState ar3 ar3.clearRetired emp (fun _ => False) :=
    ⟨ArenaState.Wf.clearRetired har3, ArenaState.Extends.refl _,
     fun k => by simp [ArenaState.clearRetired, inRange],
     fun h => by rw [memDom_empty]; exact h⟩
  refine xgcd_alloc_triple_wp hTemp hcapNat hcapPos hcapLt60 hS0 hE0
    fun r0 r1 r2 a3 dR0 dR1 dR2 m3 hS3 hm3 => ?_
  refine xgcd_alloc_triple_wp hTemp hcapNat hcapPos hcapLt60 hS3 hm3
    fun s0 s1 s2 a6 dS0 dS1 dS2t m6 hS6 hm6 => ?_
  refine xgcd_alloc_triple_wp hTemp hcapNat hcapPos hcapLt60 hS6 hm6
    fun t0 t1 t2 a9 dT0 dT1 dT2 m9 hS9 hm9 => ?_
  refine xgcd_alloc_pair_wp hTemp hcapNat hcapPos hcapLt60 hS9 hm9
    fun qP tmpP a11 dQ dTmp m11 hS11 hm11 => ?_
  refine wp_join_state0 (α := Unit) (fun _ mf => mf = m11)
    (fun _ _ mf hmf => by
      subst hmf
      have hmD := hS11.2.2.2 (m' := mf) (fperm% hm11)
      dsimp only [Rf] at hmD; unfold XgcdFrameRest XgcdOptSlots XgcdStaticTail at hmD
      obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar3) (arF := a11) (m := mf)
        hS11.1 hS11.2.1.1 hS11.2.1.2.1 hS11.2.1.2.2.1 hS11.2.2.1 (fperm% hmD)
      have hC := qp_ctxPtrs_pack (fperm% hmRel :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         FlintArenaAt arena ar3 ⋆ _)
          (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar3.top)))
      refine wp_store_off hstT ?_; fsteps_straight
      exact (hQBridge 0#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl (fperm% hC))
    (fun Jaf hJaf => ?_)
  fsteps_straight
  fbranch hr0z hr0n; · exact hJaf () m11 rfl
  fbranch hr1z hr1n; · exact hJaf () m11 rfl
  fbranch hr2z hr2n; · exact hJaf () m11 rfl
  fbranch hs0z hs0n; · exact hJaf () m11 rfl
  fbranch hs1z hs1n; · exact hJaf () m11 rfl
  fbranch hs2z hs2n; · exact hJaf () m11 rfl
  fbranch ht0z ht0n; · exact hJaf () m11 rfl
  fbranch ht1z ht1n; · exact hJaf () m11 rfl
  fbranch ht2z ht2n; · exact hJaf () m11 rfl
  fbranch hqz hqn; · exact hJaf () m11 rfl
  fbranch htmpz htmpn; · exact hJaf () m11 rfl
  rw [xgcd_optTriple_nz hr0n hr1n hr2n, xgcd_optTriple_nz hs0n hs1n hs2n,
    xgcd_optTriple_nz ht0n ht1n ht2n, xgcd_optPair_nz hqn htmpn] at hm11
  dsimp only [Rf] at hm11
  have hC11 := qp_ctxPtrs_pack (fperm% hm11 :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
     FlintArenaAt arena a11 ⋆ _) m11)
  have hcovAll : ∀ k, (((dR0 k ∨ dR1 k ∨ dR2 k) ∨ (dS0 k ∨ dS1 k ∨ dS2t k) ∨
      (dT0 k ∨ dT1 k ∨ dT2 k) ∨ (dQ k ∨ dTmp k)) ∨ a11.retired k) ↔
      inRange (ar3.bufPtr + BitVec.ofNat 64 ar3.top) (a11.top - ar3.top) k :=
    fun k => xgcd_cov11_reassoc.symm.trans (hS11.2.2.1 k)
  exact xgcd_init_loop_wp hZero hOne hSet hCan hDivrem hMul hSub hScale (cap := cap) (m11 := m11)
    hwf hS11.1 hS11.2.1 hAnorm hBnorm hAne hBne rfl hqn hr2n
    hFitG1 hFitS2 hFitT3 hcovAll (fperm% hC11) hQBridge

/-! ## 5. Top-Level Optional Zero / Fit Helpers & Main `fmpq_poly_xgcd_cap_wp` -/

private theorem xgcd_opt_zero_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    {p : Val i64} {st : PoolState} {alloc : Nat} {dP : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont [i64]}
    (hwf : st.Wf) (hm : (FmpqPolyOptSlotCap p alloc dP ⋆ R) m)
    (hk : ∀ m', (FmpqPolyOptAtCap st p [] alloc dP ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.group (sig := [[]]) (fun _ => Blocks.cons k Blocks.nil) fun J =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var p, Arg.imm 0, ())) fun pp =>
      Expr.jnz (Arg.var pp.fst)
        (Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero" (Arg.var p, ()) fun _ =>
          Expr.jump J.fst ())
        (Expr.jump J.fst ())) m := by
  refine wp_join_state0 (α := Unit) (fun _ m' => (FmpqPolyOptAtCap st p [] alloc dP ⋆ R) m')
    (fun _ _ m' hm' => hk m' hm') (fun J hJ => ?_)
  fbranch hpNz hp0
  · have hpNe : p ≠ 0#64 := hpNz
    rw [qp_xgcd_optSlot_some hpNe] at hm
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, alloc, dP, R, hwf, hm, ?_⟩
    dsimp only; intro m' hm'
    change (WithDom (FmpqPolyAtCap st p [] alloc) dP ⋆ R) m' at hm'
    rw [← qp_xgcd_optAt_some hpNe] at hm'
    exact hJ () m' hm'
  · subst hp0
    rw [qp_xgcd_opt_null (p := 0) (st := st) (P := []) rfl] at hm
    exact hJ () m hm

private theorem xgcd_fit_call_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    {ctx pool arena p need : Val i64} {J : Cont []}
    {st : PoolState} {ar : ArenaState} {alloc needNat : Nat}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hpNe : p ≠ 0#64) (hneed : need.toNat = needNat)
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyOptSlotCap p alloc dP ⋆ R) m)
    (hOk : ∀ (ar' : ArenaState) (alloc' : Nat) (dP' : BitVec 64 → Prop) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' dP dP' →
      needNat ≤ alloc' →
      (needNat ≤ alloc → ar' = ar ∧ dP' = dP ∧ alloc' = alloc) →
      (FlintPolyCtxPtrs ctx pool arena st ar' ⋆ FmpqPolyOptSlotCap p alloc' dP' ⋆ R) m' →
      J () m')
    (hFail : ∀ m',
      (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyOptSlotCap p alloc dP ⋆ R) m' →
      Q (0#64, ()) m') :
    wp Γ Q X (
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_fit_length"
        (Arg.var arena, Arg.var p, Arg.var need, ()) fun pf =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pf.fst, Arg.imm 0, ()))
        fun pz =>
      Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm 0, ())) (Expr.jump J ())) m := by
  rw [qp_xgcd_optSlot_some hpNe] at hm
  have hU := qp_ctxPtrs_unpack (fperm% hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  obtain ⟨c0, hd0, n0, ws0, hn0, hwsL, hlt0, hd0', hflat0⟩ :=
    fmpqPolySlotCap_withDom_unpack (fperm% hU : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ _) m)
  subst hwsL
  have hbuf := fmpqPolyBufAt_withDom_pack (p := p) (cPtr := c0) (hd := hd0) (n := n0)
    (ws := ws0) (D := dP) hn0 hlt0 hd0' hflat0
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, n0, hd0, ws0, dP, _, har, fperm% hbuf, ?_⟩
  dsimp only; intro _ ar' ws' dP' m' _ har' hExt' hCons' hNoR'
  constructor
  · intro _ _ hge _ hm'; fguard
    rw [hneed] at hge
    have hslot := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
      (fperm% hm' : (WithDom (FmpqPolyBufAt p n0 hd0 ws') dP' ⋆ _) m')
    have hC := qp_ctxPtrs_pack (fperm% hslot :
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
       FlintArenaAt arena ar' ⋆ _) m')
    refine hOk ar' ws'.length dP' m' har' hExt' hCons' hge
      (fun hle => by
        obtain ⟨h1, h2, h3⟩ := hNoR' (hneed.symm ▸ hle)
        exact ⟨h1, h2, congrArg List.length h3⟩) ?_
    rw [qp_xgcd_optSlot_some hpNe]; fperm hC
  · intro _ _ _ hm'; fguard
    have hslot := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
      (fperm% hm' : (WithDom (FmpqPolyBufAt p n0 hd0 ws0) dP ⋆ _) m')
    have hC := qp_ctxPtrs_pack (fperm% hslot :
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
       FlintArenaAt arena ar ⋆ _) m')
    refine hFail m' ?_
    rw [qp_xgcd_optSlot_some hpNe]; fperm hC

private theorem xgcd_opt_fit_join_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    {ctx pool arena p need : Val i64} {st : PoolState} {ar : ArenaState}
    {alloc needNat : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i64]}
    (har : ar.Wf) (hneed : need.toNat = needNat)
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyOptSlotCap p alloc dP ⋆ R) m)
    (hk : ∀ (ar' : ArenaState) (alloc' : Nat) (dP' : BitVec 64 → Prop) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' → (p ≠ 0#64 → ar.Conserves ar' dP dP') →
      (p = 0#64 → ar' = ar ∧ dP' = dP ∧ alloc' = alloc) →
      (p ≠ 0#64 → needNat ≤ alloc') →
      ((p = 0#64 ∨ needNat ≤ alloc) → ar' = ar ∧ dP' = dP ∧ alloc' = alloc) →
      (FlintPolyCtxPtrs ctx pool arena st ar' ⋆ FmpqPolyOptSlotCap p alloc' dP' ⋆ R) m' →
      wp Γ Q X (k ()) m')
    (hFail : ∀ m',
      (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyOptSlotCap p alloc dP ⋆ R) m' →
      Q (0#64, ()) m') :
    wp Γ Q X (
      Expr.group (sig := [[]]) (fun _ => Blocks.cons k Blocks.nil) fun J =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var p, Arg.imm 0, ())) fun pp =>
      Expr.jnz (Arg.var pp.fst)
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_fit_length"
          (Arg.var arena, Arg.var p, Arg.var need, ()) fun pf =>
         Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pf.fst, Arg.imm 0, ()))
           fun pz =>
         Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm 0, ())) (Expr.jump J.fst ()))
        (Expr.jump J.fst ())) m := by
  refine wp_join_state0 (α := Unit) (fun _ m' =>
    ∃ (ar' : ArenaState) (alloc' : Nat) (dP' : BitVec 64 → Prop),
      ar'.Wf ∧ ar.Extends ar' ∧ (p ≠ 0#64 → ar.Conserves ar' dP dP') ∧
      (p = 0#64 → ar' = ar ∧ dP' = dP ∧ alloc' = alloc) ∧
      (p ≠ 0#64 → needNat ≤ alloc') ∧
      ((p = 0#64 ∨ needNat ≤ alloc) → ar' = ar ∧ dP' = dP ∧ alloc' = alloc) ∧
      (FlintPolyCtxPtrs ctx pool arena st ar' ⋆ FmpqPolyOptSlotCap p alloc' dP' ⋆ R) m')
    (fun _ _ m' h => by
      rcases h with ⟨ar', alloc', dP', har', hExt', hC', hZ', hGe', hNoR', hm'⟩
      exact hk ar' alloc' dP' m' har' hExt' hC' hZ' hGe' hNoR' hm')
    (fun J hJ => ?_)
  fbranch hpNz hp0
  · exact xgcd_fit_call_wp hFit har hpNz hneed hm
      (fun ar' alloc' dP' m' har' hExt' hCons' hge hNoR' hm' =>
        hJ () m' ⟨ar', alloc', dP', har', hExt', fun _ => hCons', fun h => absurd h hpNz,
          fun _ => hge, fun h => hNoR' (h.resolve_left hpNz), hm'⟩)
      hFail
  · subst hp0
    exact hJ () m ⟨ar, alloc, dP, har, ArenaState.Extends.refl ar, fun h => absurd rfl h,
      fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h, fun _ => ⟨rfl, rfl, rfl⟩, hm⟩

private theorem xgcd_opt_fit_add1_join_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    {ctx pool arena p lenBv : Val i64} {st : PoolState} {ar : ArenaState}
    {alloc lenNat : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i64]}
    (har : ar.Wf) (hneed : (lenBv + 1).toNat = lenNat + 1)
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyOptSlotCap p alloc dP ⋆ R) m)
    (hk : ∀ (ar' : ArenaState) (alloc' : Nat) (dP' : BitVec 64 → Prop) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' → (p ≠ 0#64 → ar.Conserves ar' dP dP') →
      (p = 0#64 → ar' = ar ∧ dP' = dP ∧ alloc' = alloc) →
      (p ≠ 0#64 → lenNat + 1 ≤ alloc') →
      ((p = 0#64 ∨ lenNat + 1 ≤ alloc) → ar' = ar ∧ dP' = dP ∧ alloc' = alloc) →
      (FlintPolyCtxPtrs ctx pool arena st ar' ⋆ FmpqPolyOptSlotCap p alloc' dP' ⋆ R) m' →
      wp Γ Q X (k ()) m')
    (hFail : ∀ m',
      (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyOptSlotCap p alloc dP ⋆ R) m' →
      Q (0#64, ()) m') :
    wp Γ Q X (
      Expr.group (sig := [[]]) (fun _ => Blocks.cons k Blocks.nil) fun J =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var p, Arg.imm 0, ())) fun pp =>
      Expr.jnz (Arg.var pp.fst)
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var lenBv, Arg.imm 1, ())) fun pn =>
         Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_fit_length"
           (Arg.var arena, Arg.var p, Arg.var pn.fst, ()) fun pf =>
         Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pf.fst, Arg.imm 0, ()))
           fun pz =>
         Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm 0, ())) (Expr.jump J.fst ()))
        (Expr.jump J.fst ())) m := by
  refine wp_join_state0 (α := Unit) (fun _ m' =>
    ∃ (ar' : ArenaState) (alloc' : Nat) (dP' : BitVec 64 → Prop),
      ar'.Wf ∧ ar.Extends ar' ∧ (p ≠ 0#64 → ar.Conserves ar' dP dP') ∧
      (p = 0#64 → ar' = ar ∧ dP' = dP ∧ alloc' = alloc) ∧
      (p ≠ 0#64 → lenNat + 1 ≤ alloc') ∧
      ((p = 0#64 ∨ lenNat + 1 ≤ alloc) → ar' = ar ∧ dP' = dP ∧ alloc' = alloc) ∧
      (FlintPolyCtxPtrs ctx pool arena st ar' ⋆ FmpqPolyOptSlotCap p alloc' dP' ⋆ R) m')
    (fun _ _ m' h => by
      rcases h with ⟨ar', alloc', dP', har', hExt', hC', hZ', hGe', hNoR', hm'⟩
      exact hk ar' alloc' dP' m' har' hExt' hC' hZ' hGe' hNoR' hm')
    (fun J hJ => ?_)
  fbranch hpNz hp0
  · fsteps_straight
    exact xgcd_fit_call_wp hFit har hpNz hneed hm
      (fun ar' alloc' dP' m' har' hExt' hCons' hge hNoR' hm' =>
        hJ () m' ⟨ar', alloc', dP', har', hExt', fun _ => hCons', fun h => absurd h hpNz,
          fun _ => hge, fun h => hNoR' (h.resolve_left hpNz), hm'⟩)
      hFail
  · subst hp0
    exact hJ () m ⟨ar, alloc, dP, har, ArenaState.Extends.refl ar, fun h => absurd rfl h,
      fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h, fun _ => ⟨rfl, rfl, rfl⟩, hm⟩

public section

/-- `fmpq_poly_xgcd(ctx, g, s, t, a, b) -> {0, 1}` (`fmpqPolyXgcdCapSpec`). -/
theorem fmpq_poly_xgcd_cap_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hMonic : Γ.Has "fmpq_poly_make_monic" fmpqPolyMakeMonicSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec) :
    ∀ xs m Q X, fmpqPolyXgcdCapSpec xs m Q X → Func.wp Γ fmpq_poly_xgcd.body xs m Q X := by
  rintro ⟨ctx, g, s, t, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocG, allocS, allocT, allocA, allocB, dG, dS, dT, dA, dB, R,
     hwf, harWf, hm, hQ⟩
  obtain ⟨csA, _, _, _, _, _, _, _, _, _, hPA, hPlA, hlenA, halA, hltA, _, _, _, hflatA⟩ :=
    fmpqPolyAtCap_withDom_unpack
      (fperm% hm : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m)
  obtain ⟨csB, _, _, _, _, _, _, _, _, _, hPB, hPlB, hlenB, halB, hltB, _, _, _, hflatB⟩ :=
    fmpqPolyAtCap_withDom_unpack
      (fperm% hm : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m)
  have hctxFlat :=
    qp_ctxPtrs_unpack (fperm% hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hAnorm : qPolyIsNormal A := by rw [hPA]; exact qPolyOfZPoly_isNormal _ _
  have hBnorm : qPolyIsNormal B := by rw [hPB]; exact qPolyOfZPoly_isNormal _ _
  have hcsALt58 : csA.length < 2 ^ 58 := xgcd_len_lt58 hlenA halA hltA
  have hcsBLt58 : csB.length < 2 ^ 58 := xgcd_len_lt58 hlenB halB hltB
  have hlaNat : (BitVec.ofNat 64 csA.length).toNat = csA.length := xgcd_ofNat_lt58 hcsALt58
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := xgcd_ofNat_lt58 hcsBLt58
  dsimp only [Func.wp, fmpq_poly_xgcd, fmpq_poly_xgcd_body]
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hctxFlat)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hctxFlat)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflatA)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflatB)) ?_
  refine wp_join_state0 (α := Unit) (fun _ m0 => m0 = m ∧ (A ≠ [] ∨ B ≠ []))
    (fun _ _ m0 h0 => ?_) (fun J0 hJ0 => ?_)
  · rcases h0 with ⟨rfl, hneAB⟩; fsteps_straight
    fbranch hlb0 hlbNz
    · have hB0 : B = [] := xgcd_eq_nil_of_bv0 hPlB hcsBLt58 hlb0
      subst hB0
      have hAne : A ≠ [] := hneAB.resolve_right (fun h => h rfl)
      rw [← hPlA]
      exact xgcd_base_b0_wp hZero hMonic hFit hCan (m := m0) hwf harWf hAne hm
        (fun rc st' ar' aG' aS' aT' dG' dS' dT' m' hrc hwf' hExt har' hAExt hCons hNoR =>
          hQ rc st' ar' aG' aS' aT' dG' dS' dT' m' hrc hwf' hExt har' hAExt hCons
            (fun hg hs ht => by
              simp only [hAne, ↓reduceIte] at hg hs ht
              exact hNoR hg hs ht))
    have hBne : B ≠ [] := xgcd_ne_nil_of_bvNz hPlB hlbNz
    fbranch hla0 hlaNz
    · have hA0 : A = [] := xgcd_eq_nil_of_bv0 hPlA hcsALt58 hla0
      subst hA0
      rw [← hPlB]
      exact xgcd_base_a0_wp hZero hMonic hFit hCan (m := m0) hwf harWf hBne hm
        (fun rc st' ar' aG' aS' aT' dG' dS' dT' m' hrc hwf' hExt har' hAExt hCons hNoR =>
          hQ rc st' ar' aG' aS' aT' dG' dS' dT' m' hrc hwf' hExt har' hAExt hCons
            (fun hg hs ht => by
              simp only [hBne, ↓reduceIte] at hg hs ht
              exact hNoR hg hs ht))
    have hAne : A ≠ [] := xgcd_ne_nil_of_bvNz hPlA hlaNz
    obtain ⟨minl, hminDef⟩ : ∃ x : Nat, x = min csA.length csB.length := ⟨_, rfl⟩
    refine wp_join_state1 (α := BitVec 64) (fun x => x)
      (fun minBv m1 => m1 = m0 ∧ minBv.toNat = minl)
      (fun _ minBv m1 h1 => ?_) (fun Jmn hJmn => ?_)
    · rcases h1 with ⟨rfl, hminEq⟩; fsteps_straight
      have hmG0 : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyOptSlotCap g allocG dG ⋆
          (FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
           XgcdStaticTail st a b A B allocA allocB dA dB R)) m1 := by
        unfold XgcdStaticTail; fperm hm
      refine xgcd_opt_fit_join_wp hFit harWf hminEq hmG0
        (fun ar1 allocG1 dG1 mf1 har1 hExt1 hC1' hZ1 hFitG1 hNoR1 hmf1 => ?_)
        (fun mf1 hmf1 => by
          unfold XgcdStaticTail at hmf1
          exact (hQ 0#64 st ar allocG allocS allocT dG dS dT mf1 (Or.inl rfl) hwf
            (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
            (ArenaState.Conserves.refl ar _)
            (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)).2 rfl (fperm% hmf1))
      have hCons1 : ar.Conserves ar1 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
          (fun k => optDom g dG1 k ∨ optDom s dS k ∨ optDom t dT k) := by
        by_cases hg0 : g = 0#64
        · obtain ⟨rfl, rfl, _⟩ := hZ1 hg0; exact ArenaState.Conserves.refl ar1 _
        · exact qp_xgcd_conserves_1 (s := s) (t := t) (dS := dS) (dT := dT) hg0 (hC1' hg0)
      fsteps_straight
      refine xgcd_opt_fit_add1_join_wp hFit har1 (xgcd_add1_lt58 hcsBLt58)
        (fperm% hmf1 : (FlintPolyCtxPtrs ctx pool arena st ar1 ⋆
          FmpqPolyOptSlotCap s allocS dS ⋆ _) mf1)
        (fun ar2 allocS2 dS2 mf2 har2 hExt12 hC12' hZ2 hFitS2 hNoR12 hmf2 => ?_)
        (fun mf2 hmf2 => by
          unfold XgcdStaticTail at hmf2
          exact (hQ 0#64 st ar1 allocG1 allocS allocT dG1 dS dT mf2 (Or.inl rfl) hwf
            (PoolState.Extends.refl st) har1 hExt1 hCons1 (fun hg _ _ => by
              simp only [hAne, hBne, ↓reduceIte] at hg
              obtain ⟨h1, h2, h3⟩ := hNoR1 (by rw [hminDef, ← hPlA, ← hPlB]; exact hg)
              exact ⟨h1, h2, rfl, rfl, h3, rfl, rfl⟩)).2 rfl (fperm% hmf2))
      have hExt2 := ArenaState.Extends.trans hExt1 hExt12
      have hCons2 : ar.Conserves ar2 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
          (fun k => optDom g dG1 k ∨ optDom s dS2 k ∨ optDom t dT k) := by
        by_cases hs0 : s = 0#64
        · obtain ⟨rfl, rfl, _⟩ := hZ2 hs0; exact hCons1
        · exact qp_xgcd_conserves_2 hs0 hExt1 hExt12 har2 hCons1 (hC12' hs0)
      fsteps_straight
      refine xgcd_opt_fit_add1_join_wp hFit har2 (xgcd_add1_lt58 hcsALt58)
        (fperm% hmf2 : (FlintPolyCtxPtrs ctx pool arena st ar2 ⋆
          FmpqPolyOptSlotCap t allocT dT ⋆ _) mf2)
        (fun ar3 allocT3 dT3 mf3 har3 hExt23 hC23' hZ3 hFitT3 hNoR23 hmf3 => ?_)
        (fun mf3 hmf3 => by
          unfold XgcdStaticTail at hmf3
          exact (hQ 0#64 st ar2 allocG1 allocS2 allocT dG1 dS2 dT mf3 (Or.inl rfl) hwf
            (PoolState.Extends.refl st) har2 hExt2 hCons2 (fun hg hs _ => by
              simp only [hAne, hBne, ↓reduceIte] at hg hs
              obtain ⟨h1, h2, h3⟩ := hNoR1 (by rw [hminDef, ← hPlA, ← hPlB]; exact hg)
              obtain ⟨h4, h5, h6⟩ := hNoR12 (by rw [← hPlB]; exact hs)
              exact ⟨h4.trans h1, h2, h5, rfl, h3, h6, rfl⟩)).2 rfl (fperm% hmf3))
      have hExt3 := ArenaState.Extends.trans hExt2 hExt23
      have hCons3 : ar.Conserves ar3 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
          (fun k => optDom g dG1 k ∨ optDom s dS2 k ∨ optDom t dT3 k) := by
        by_cases ht0 : t = 0#64
        · obtain ⟨rfl, rfl, _⟩ := hZ3 ht0; exact hCons2
        · exact qp_xgcd_conserves_3 ht0 hExt2 hExt23 har3 hCons2 (hC23' ht0)
      rw [← hPlA, ← hPlB]
      unfold XgcdStaticTail at hmf3
      exact xgcd_temps_and_loop_wp hZero hOne hSet hCan hTemp hDivrem hMul hSub hScale
        (mf3 := mf3) hwf har3 hAnorm hBnorm hAne hBne
        (hPlA ▸ hcsALt58) (hPlB ▸ hcsBLt58)
        (fun hg => by rw [hPlA, hPlB, ← hminDef]; exact hFitG1 hg)
        (fun hs => by rw [hPlB]; exact hFitS2 hs)
        (fun ht => by rw [hPlA]; exact hFitT3 ht) (fperm% hmf3)
        (fun rc st' m' hrc hwf' hExt' =>
          hQ rc st' ar3 allocG1 allocS2 allocT3 dG1 dS2 dT3 m'
            hrc hwf' hExt' har3 hExt3 hCons3
            (fun hg hs ht => by
              simp only [hAne, hBne, ↓reduceIte] at hg hs ht
              obtain ⟨h1, h2, h3⟩ := hNoR1 (by rw [hminDef, ← hPlA, ← hPlB]; exact hg)
              obtain ⟨h4, h5, h6⟩ := hNoR12 (by rw [← hPlB]; exact hs)
              obtain ⟨h7, h8, h9⟩ := hNoR23 (by rw [← hPlA]; exact ht)
              exact ⟨h7.trans (h4.trans h1), h2, h5, h8, h3, h6, h9⟩))
    · fbranch hlt hge
      · rw [hlaNat, hlbNat] at hlt
        exact hJmn _ m0 ⟨rfl, by
          dsimp only [Arg.val]; rw [hlaNat, hminDef, Nat.min_eq_left (Nat.le_of_lt hlt)]⟩
      · rw [hlaNat, hlbNat] at hge
        exact hJmn _ m0 ⟨rfl, by dsimp only [Arg.val]; rw [hlbNat, hminDef, Nat.min_eq_right hge]⟩
  · fbranch hla0 hlaNz
    · fbranch hlb0 hlbNz
      · have hA0 : A = [] := xgcd_eq_nil_of_bv0 hPlA hcsALt58 hla0
        have hB0 : B = [] := xgcd_eq_nil_of_bv0 hPlB hcsBLt58 hlb0
        subst hA0; subst hB0
        refine xgcd_opt_zero_wp hZero (p := g) hwf (fperm% hm) fun m1 hm1 => ?_
        fsteps_straight
        refine xgcd_opt_zero_wp hZero (p := s) hwf (fperm% hm1) fun m2 hm2 => ?_
        fsteps_straight
        refine xgcd_opt_zero_wp hZero (p := t) hwf (fperm% hm2) fun m3 hm3 => ?_
        fsteps_straight
        exact (hQ 1#64 st ar allocG allocS allocT dG dS dT m3 (Or.inr rfl) hwf
          (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
          (ArenaState.Conserves.refl ar _)
          (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)).1
          rfl [] [] [] qp_xgcd_base_zz (fperm% hm3)
      · exact hJ0 () m ⟨rfl, Or.inr (xgcd_ne_nil_of_bvNz hPlB hlbNz)⟩
    · exact hJ0 () m ⟨rfl, Or.inl (xgcd_ne_nil_of_bvNz hPlA hlaNz)⟩

end

end LeanQbe.T.Examples.Flint.Proofs
