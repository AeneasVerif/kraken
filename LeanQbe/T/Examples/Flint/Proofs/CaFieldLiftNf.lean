/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Flint.Proofs.CaFieldLiftBody
import LeanQbe.T.Examples.Flint.Proofs.CaFieldRescale

/-!
# `NF → MPOLY` Lift Branch (`Flint/Proofs/CaFieldLiftNf.lean`)

Helper lemmas and `ca_lift_to_field_wp_nf` factored out of `CaFieldLift.lean`.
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
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps


public section

private theorem evalQPolyC_qPolyNormalise_lift (P : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyNormalise P) z = evalQPolyC P z := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    simp only [qPolyNormalise, evalQPolyC]
    cases hr : qPolyNormalise cs with
    | nil =>
      rw [hr] at ih
      by_cases hc : c = 0
      · subst hc; simp only [↓reduceIte, evalQPolyC, CReal.ofRat_zero, ← ih]
        change (0 : CComplex) = 0 + z * 0; grind
      · simp only [hc, ↓reduceIte, evalQPolyC, ← ih]
    | cons r rs =>
      rw [hr] at ih; simp only [evalQPolyC, ← ih]

private theorem ca_lift_evalZPoly_div_den (csP : FmpzPoly) (den : Nat) (hden : 0 < den)
    (z : CComplex) :
    caComplexDiv (evalZPolyC csP z) (CReal.ofRat (den : Rat), 0) =
      evalQPolyC (qPolyOfZPoly csP den) z := by
  have hden0 : (den : Rat) ≠ 0 := by
    intro h; have h1 := congrArg Rat.num h
    have hnum0 : (0 : Rat).num = 0 := rfl
    rw [Rat.num_natCast, hnum0] at h1; omega
  have hinv : caComplexInv (CReal.ofRat (den : Rat), 0) = (CReal.ofRat ((den : Rat)⁻¹), 0) := by
    unfold caComplexInv
    have hsq : CReal.ofRat (den : Rat) * CReal.ofRat (den : Rat) + 0 * 0 =
        CReal.ofRat ((den : Rat) * (den : Rat)) := by rw [CReal.ofRat_mul]; grind
    apply CComplex.ext
    · change CReal.ofRat (den : Rat) *
        (CReal.ofRat (den : Rat) * CReal.ofRat (den : Rat) + 0 * 0)⁻¹ =
        CReal.ofRat (den : Rat)⁻¹
      rw [hsq, ← CReal.ofRat_inv, ← CReal.ofRat_mul]
      congr 1
      have h1 : ((den : Rat) * (den : Rat)) * ((den : Rat)⁻¹ * (den : Rat)⁻¹) = 1 := by
        rw [Rat.mul_assoc, ← Rat.mul_assoc (den : Rat) (den : Rat)⁻¹,
            Rat.mul_inv_cancel _ hden0, Rat.one_mul, Rat.mul_inv_cancel _ hden0]
      have hsq0 : (den : Rat) * (den : Rat) ≠ 0 := fun h0 => by
        rcases Rat.mul_eq_zero.mp h0 with h' | h' <;> exact absurd h' hden0
      have h2 : ((den : Rat) * (den : Rat))⁻¹ = (den : Rat)⁻¹ * (den : Rat)⁻¹ := by
        have := congrArg (((den : Rat) * (den : Rat))⁻¹ * ·) h1
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hsq0, Rat.one_mul, Rat.mul_one] at this
        exact this.symm
      rw [Rat.mul_comm, h2, Rat.mul_assoc, Rat.inv_mul_cancel _ hden0, Rat.mul_one]
    · change (-0 : CReal) * _ = 0; grind
  unfold qPolyOfZPoly; rw [evalQPolyC_qPolyNormalise_lift]
  unfold caComplexDiv; rw [hinv]
  induction csP with
  | nil =>
    simp only [evalZPolyC, List.map_nil, evalQPolyC]
    change (0 : CComplex) * _ = 0; grind
  | cons c rest ih =>
    simp only [evalZPolyC, List.map_cons, evalQPolyC]
    have hc : (CReal.ofRat ((c : Rat) / (den : Rat)), (0 : CReal)) =
        CComplex.ofRat (c : Rat) * CComplex.ofRat (den : Rat)⁻¹ := by
      rw [Rat.div_def]; exact CComplex.ofRat_mul _ _
    rw [hc, ← ih]
    change (CComplex.ofRat (c : Rat) + z * evalZPolyC rest z) * CComplex.ofRat (den : Rat)⁻¹ =
      CComplex.ofRat (c : Rat) * CComplex.ofRat (den : Rat)⁻¹ +
        z * (evalZPolyC rest z * CComplex.ofRat (den : Rat)⁻¹)
    grind

private theorem ca_lift_region24_to_cells3 {p : BitVec 64} {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ FR) m) :
    ∃ w0 w8 w16 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w8 ⋆ cell64 (p + 16#64) w16 ⋆ FR) m := by
  have h1 := sep_mono (P := region p 24) (P' := fun m0 => ∃ xs : List (BitVec 64),
      xs.length = 3 ∧ array64 p xs m0)
    (fun _ h => region_to_array64C 3 p (by decide) h) hm
  obtain ⟨ma, mb, rfl, hd, ⟨xs, hxs, hArr⟩, hb⟩ := sep_iff.mp h1
  rcases xs with _ | ⟨w0, _ | ⟨w8, _ | ⟨w16, _ | _⟩⟩⟩ <;> simp at hxs
  simp only [array64] at hArr
  have h0 := sep_iff.mpr ⟨ma, mb, rfl, hd, hArr, hb⟩
  exact ⟨w0, w8, w16, by framecalc using h0⟩

private theorem ca_lift_cells3_to_region24 {p w0 w8 w16 : BitVec 64} {FR : Mem 64 → Prop}
  {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w8 ⋆ cell64 (p + 16#64) w16 ⋆ FR) m) :
    (region p 24 ⋆ FR) m := by
  have h0 := sep_mono (P := cell64 p w0) (P' := region p 8) (fun _ => cell64_to_region8)
    (by framecalc using hm : (cell64 p w0 ⋆ _) m)
  have h1 :=
    sep_mono (P := cell64 (p + 8#64) w8) (P' := region (p + 8#64) 8) (fun _ => cell64_to_region8)
    (by framecalc using h0 : (cell64 (p + 8#64) w8 ⋆ _) m)
  have h2 :=
    sep_mono (P := cell64 (p + 16#64) w16) (P' := region (p + 16#64) 8) (fun _ => cell64_to_region8)
    (by framecalc using h1 : (cell64 (p + 16#64) w16 ⋆ _) m)
  have m1 := sep_mono (P := region p 8 ⋆ region (p + 8#64) 8) (P' := region p 16)
    (fun _ h => region_merge_lift (a := p) (n1 := 8) (n2 := 8) (by omega) h)
    (by framecalc using h2 : ((region p 8 ⋆ region (p + 8#64) 8) ⋆ _) m)
  have m2 := sep_mono (P := region p 16 ⋆ region (p + 16#64) 8) (P' := region p 24)
    (fun _ h => region_merge_lift (a := p) (n1 := 16) (n2 := 8) (by omega) h)
    (by framecalc using m1 : ((region p 16 ⋆ region (p + 16#64) 8) ⋆ _) m)
  framecalc using m2

private theorem zPolyContent_dvd_mem : ∀ (cs : FmpzPoly) (c : Int),
  c ∈ cs → zPolyContent cs ∣ c.natAbs
  | [], _, hc => by cases hc
  | a :: as, c, hc => by
    unfold zPolyContent at *
    have haux : ∀ (xs : List Int) (g : Nat),
        (xs.foldl (fun acc x => Nat.gcd acc x.natAbs) g ∣ g) ∧
        (∀ x ∈ xs, xs.foldl (fun acc y => Nat.gcd acc y.natAbs) g ∣ x.natAbs) := by
      intro xs; induction xs with
      | nil => intro g; exact ⟨Nat.dvd_refl _, fun _ h => by cases h⟩
      | cons y ys ihy =>
        intro g; simp only [List.foldl_cons]
        obtain ⟨hd1, hd2⟩ := ihy (Nat.gcd g y.natAbs)
        refine ⟨Nat.dvd_trans hd1 (Nat.gcd_dvd_left _ _), fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hm
        · exact Nat.dvd_trans hd1 (Nat.gcd_dvd_right _ _)
        · exact hd2 x hm
    exact (haux (a :: as) 0).2 c hc

private theorem dvd_zPolyContent : ∀ (cs : FmpzPoly) (d : Nat),
    (∀ c ∈ cs, d ∣ c.natAbs) → d ∣ zPolyContent cs := by
  intro cs d hall
  have haux : ∀ (xs : List Int) (g : Nat), d ∣ g → (∀ x ∈ xs, d ∣ x.natAbs) →
      d ∣ xs.foldl (fun acc y => Nat.gcd acc y.natAbs) g := by
    intro xs; induction xs with
    | nil => intro g hg _; exact hg
    | cons y ys ihy =>
      intro g hg hxs; simp only [List.foldl_cons]
      exact ihy _ (Nat.dvd_gcd hg (hxs y List.mem_cons_self))
        (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
  exact haux cs 0 (Nat.dvd_zero d) hall

private theorem qPolyOfZPoly_unique {cs1 cs2 : FmpzPoly} {den1 den2 : Nat}
    (hd1 : 0 < den1) (hd2 : 0 < den2) (hn1 : zPolyIsNormal cs1) (hn2 : zPolyIsNormal cs2)
    (he1 : cs1 = [] → den1 = 1) (he2 : cs2 = [] → den2 = 1)
    (hg1 : cs1 ≠ [] → Nat.gcd (zPolyContent cs1) den1 = 1)
    (hg2 : cs2 ≠ [] → Nat.gcd (zPolyContent cs2) den2 = 1)
    (heq : qPolyOfZPoly cs1 den1 = qPolyOfZPoly cs2 den2) :
    cs1 = cs2 ∧ den1 = den2 := by
  have hnorm : ∀ (xs : FmpzPoly) (d : Nat), 0 < d → zPolyIsNormal xs →
      qPolyOfZPoly xs d = xs.map (fun (c : Int) => (c : Rat) / (d : Rat)) := by
    intro xs d hd hn; unfold qPolyOfZPoly
    induction xs with
    | nil => rfl
    | cons c rest ih =>
      have hzn : zPolyNormalise (c :: rest) = c :: rest := hn.symm
      simp only [zPolyNormalise] at hzn
      cases hr : zPolyNormalise rest with
      | nil =>
        rw [hr] at hzn
        by_cases hc0 : c = 0
        · simp [hc0] at hzn
        · simp only [hc0, ↓reduceIte, List.cons.injEq, true_and] at hzn
          subst hzn
          have hdiv : (c : Rat) / (d : Rat) ≠ 0 := by
            intro h0
            have hd0 : (d : Rat) ≠ 0 := by
              intro h; have h1 := congrArg Rat.num h
              have hnum0 : (0 : Rat).num = 0 := rfl
              rw [Rat.num_natCast, hnum0] at h1; omega
            have h1 := congrArg (· * (d : Rat)) h0
            rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hd0, Rat.mul_one, Rat.zero_mul]
              at h1
            have h2 := congrArg Rat.num h1
            have hnum0 : (0 : Rat).num = 0 := rfl
            rw [Rat.num_intCast, hnum0] at h2; exact hc0 h2
          simp [qPolyNormalise, hdiv]
      | cons r0 rs =>
        rw [hr] at hzn; simp only [List.cons.injEq, true_and] at hzn
        have hih := ih (hr.trans hzn).symm
        simp only [List.map_cons, qPolyNormalise, hih]; rw [← hzn]; rfl
  rw [hnorm cs1 den1 hd1 hn1, hnorm cs2 den2 hd2 hn2] at heq
  have hlen : cs1.length = cs2.length := by
    have := congrArg List.length heq; simpa using this
  cases cs1 with
  | nil =>
    cases cs2 with
    | nil => exact ⟨rfl, by rw [he1 rfl, he2 rfl]⟩
    | cons _ _ => simp at hlen
  | cons a1 as1 =>
    have hne1 : a1 :: as1 ≠ [] := by simp
    have hne2 : cs2 ≠ [] := fun h => by subst h; simp at hlen
    have hmulEq : ∀ (i : Nat) (hi1 : i < (a1 :: as1).length) (hi2 : i < cs2.length),
        (a1 :: as1)[i]'hi1 * (den2 : Int) = cs2[i]'hi2 * (den1 : Int) := by
      intro i hi1 hi2
      have hget := congrArg (fun l => l[i]?) heq
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
        Option.map_some, Option.some.injEq] at hget
      have hd1ne : (den1 : Rat) ≠ 0 := by
        intro h; have h1 := congrArg Rat.num h
        have hnum0 : (0 : Rat).num = 0 := rfl
        rw [Rat.num_natCast, hnum0] at h1; omega
      have hd2ne : (den2 : Rat) ≠ 0 := by
        intro h; have h1 := congrArg Rat.num h
        have hnum0 : (0 : Rat).num = 0 := rfl
        rw [Rat.num_natCast, hnum0] at h1; omega
      have h1 := congrArg (fun r => r * (den1 : Rat) * (den2 : Rat)) hget
      have hL : (((a1 :: as1)[i]'hi1 : Rat) / (den1 : Rat)) * (den1 : Rat) * (den2 : Rat) =
          (((a1 :: as1)[i]'hi1 * (den2 : Int) : Int) : Rat) := by
        rw [Rat.div_def, Rat.mul_assoc ((a1 :: as1)[i]'hi1 : Rat), Rat.inv_mul_cancel _ hd1ne,
          Rat.mul_one,
            Rat.intCast_mul, Rat.intCast_natCast]
      have hR : ((cs2[i]'hi2 : Rat) / (den2 : Rat)) * (den1 : Rat) * (den2 : Rat) =
          ((cs2[i]'hi2 * (den1 : Int) : Int) : Rat) := by
        rw [Rat.mul_assoc, Rat.mul_comm (den1 : Rat) (den2 : Rat), ← Rat.mul_assoc,
            Rat.div_def, Rat.mul_assoc (cs2[i]'hi2 : Rat), Rat.inv_mul_cancel _ hd2ne, Rat.mul_one,
            Rat.intCast_mul, Rat.intCast_natCast]
      rw [hL, hR] at h1
      have h2 := congrArg Rat.num h1
      simp only [Rat.num_intCast] at h2; exact h2
    have hdvd12 : den1 ∣ den2 := by
      have hall : ∀ c ∈ (a1 :: as1), den1 ∣ c.natAbs * den2 := by
        intro c hc
        obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hc
        have hm := hmulEq i hi1 (by omega)
        have hna := congrArg Int.natAbs hm
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at hna
        exact ⟨(cs2[i]'(by omega)).natAbs, by rw [hna, Nat.mul_comm]⟩
      have hmulC : ∀ (xs : List Int), (∀ c ∈ xs, den1 ∣ c.natAbs * den2) →
          den1 ∣ zPolyContent xs * den2 := by
        intro xs hxs
        have haux : ∀ (ys : List Int) (g : Nat), den1 ∣ g * den2 →
            (∀ y ∈ ys, den1 ∣ y.natAbs * den2) →
            den1 ∣ ys.foldl (fun acc y => Nat.gcd acc y.natAbs) g * den2 := by
          intro ys; induction ys with
          | nil => intro g hg _; exact hg
          | cons y ys' ihy =>
            intro g hg hys; simp only [List.foldl_cons]
            apply ihy
            · rw [← Nat.gcd_mul_right]; exact Nat.dvd_gcd hg (hys y List.mem_cons_self)
            · intro x hx; exact hys x (List.mem_cons_of_mem _ hx)
        exact haux xs 0 (by simp) hxs
      have hdvd := hmulC (a1 :: as1) hall
      exact
        (Nat.Coprime.dvd_of_dvd_mul_left (by rw [Nat.Coprime, Nat.gcd_comm]; exact hg1 hne1) hdvd)
    have hdvd21 : den2 ∣ den1 := by
      have hall : ∀ c ∈ cs2, den2 ∣ c.natAbs * den1 := by
        intro c hc
        obtain ⟨i, hi2, rfl⟩ := List.getElem_of_mem hc
        have hm := hmulEq i (by omega) hi2
        have hna := congrArg Int.natAbs hm
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at hna
        exact ⟨((a1 :: as1)[i]'(by omega)).natAbs, by rw [← hna, Nat.mul_comm]⟩
      have hmulC : ∀ (xs : List Int), (∀ c ∈ xs, den2 ∣ c.natAbs * den1) →
          den2 ∣ zPolyContent xs * den1 := by
        intro xs hxs
        have haux : ∀ (ys : List Int) (g : Nat), den2 ∣ g * den1 →
            (∀ y ∈ ys, den2 ∣ y.natAbs * den1) →
            den2 ∣ ys.foldl (fun acc y => Nat.gcd acc y.natAbs) g * den1 := by
          intro ys; induction ys with
          | nil => intro g hg _; exact hg
          | cons y ys' ihy =>
            intro g hg hys; simp only [List.foldl_cons]
            apply ihy
            · rw [← Nat.gcd_mul_right]; exact Nat.dvd_gcd hg (hys y List.mem_cons_self)
            · intro x hx; exact hys x (List.mem_cons_of_mem _ hx)
        exact haux xs 0 (by simp) hxs
      have hdvd := hmulC cs2 hall
      exact
        (Nat.Coprime.dvd_of_dvd_mul_left (by rw [Nat.Coprime, Nat.gcd_comm]; exact hg2 hne2) hdvd)
    have hdenEq : den1 = den2 := Nat.dvd_antisymm hdvd12 hdvd21
    refine ⟨List.ext_getElem hlen fun i hi1 hi2 => ?_, hdenEq⟩
    have hm := hmulEq i hi1 hi2
    rw [hdenEq] at hm
    exact Int.eq_of_mul_eq_mul_right (by omega : (den2 : Int) ≠ 0) hm

private theorem fmpqPolyAt_to_fmpzPoly_mem {st : PoolState} {zp xPtr cP hd : BitVec 64}
    {csP : FmpzPoly} {hs tail : List (BitVec 64)}
    {mZp mP mRest : Mem 64}
    (hZNorm : zPolyIsNormal csP) (hHs : hs.length = csP.length)
      (hCap : hs.length + tail.length < 2 ^ 58)
    (hDenL : BigIntListDenotes st hs csP)
    (hZp : (cell64 zp cP ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csP.length) ⋆
      cell64 (zp + 16#64) (BitVec.ofNat 64 (hs.length + tail.length))) mZp)
    (hP : (cell64 (xPtr + 32#64) cP ⋆ cell64 (xPtr + 32#64 + 8#64) hd ⋆
      cell64 (xPtr + 32#64 + 16#64) (BitVec.ofNat 64 csP.length) ⋆
      cell64 (xPtr + 32#64 + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
      array64 cP (hs ++ tail)) mP)
    (hSub : memSub mP mRest) (hDisj : mZp.inter mRest = ∅) :
    FmpzPolyReads st (mZp.union mRest) zp csP := by
  obtain ⟨mArr, mHdr, rfl, hdArr, hArr, _⟩ := sep_iff.mp
    (by framecalc using hP : (array64 cP (hs ++ tail) ⋆ _) mP)
  have hSubArr : memSub mArr mRest := fun k v hk => hSub k v (memSub_union_left hdArr k v hk)
  have hdZpArr : mZp.inter mArr = ∅ := by
    rw [inter_eq]; ext k; simp only [getElem?_inter, getElem?_empty]
    by_cases hk : k ∈ mArr
    · simp only [hk, ↓reduceIte]
      have hkR : k ∈ mRest := by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hk)
        exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hSubArr k v hv]; rfl)
      have hnone : mZp[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmZ =>
        (eq_empty_iff_forall_not_mem.mp hDisj k) (by rw [inter_eq, mem_inter_iff]; exact ⟨hmZ, hkR⟩)
      rw [hnone]
    · simp only [hk, ↓reduceIte]
  refine ⟨cP, hs, hs.length + tail.length, hZNorm, hHs, by omega, hCap, hDenL,
    loadVal_of_memSub (memSub_union_left hDisj) (loadVal_cell64 (by framecalc using hZp)),
    loadVal_of_memSub (memSub_union_left hDisj) (loadVal_cell64 (by framecalc using hZp)),
    loadVal_of_memSub (memSub_union_left hDisj) (loadVal_cell64 (by framecalc using hZp)),
    fun i hi => ?_⟩
  have hldArr : loadVal mArr i64 (cP + BitVec.ofNat 64 (8 * i)) = some (hs[i]'hi) := by
    have h1 := loadVal_array64 (a := cP) (xs := hs ++ tail) (i := i) (by simp; omega)
      (by framecalc using hArr : (array64 cP (hs ++ tail) ⋆ emp) mArr)
    rwa [List.getElem_append_left hi] at h1
  exact loadVal_of_memSub memSub_union_right (loadVal_of_memSub hSubArr hldArr)

private theorem ca_lift_nf_build_poly_readable {L : CaCtxLayout}
  {ctx resPtr xPtr' dstFi zp cPP : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} {P : FmpqPoly}
    {csP : FmpzPoly} {denP : Nat} {hsP tailP : List (BitVec 64)}
    {R1 : Mem 64 → Prop} {mCtxR m5 : Mem 64} {dN : BitVec 64 → Prop}
    (hDenPPos : 0 < denP) (hZNormP : zPolyIsNormal csP) (hNilP : csP = [] → denP = 1)
    (hGcdP : csP ≠ [] → Nat.gcd (zPolyContent csP) denP = 1) (hEqP : P = qPolyOfZPoly csP denP)
    (hSubCR5 : memSub mCtxR m5)
    (hldXc0 : loadVal mCtxR i64 (xPtr' + 32#64) = some cPP)
    (hldXa0 : loadVal mCtxR i64 (xPtr' + 56#64) =
      some (BitVec.ofNat 64 (hsP.length + tailP.length)))
    (hNumSlot : (WithDom (FmpzMpolyInitSlot (resPtr + 64#64)) dN ⋆
      (CaCtxCoreAt L ctx st ar cs 0 0 ⋆
       cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
       BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
       cell64 (resPtr + 104#64) 0#64 ⋆ cell64 (resPtr + 112#64) 0#64 ⋆
       cell64 (resPtr + 120#64) 0#64 ⋆ cell64 (resPtr + 128#64) 0#64 ⋆
       cell64 (resPtr + 136#64) 0#64 ⋆
       cell64 zp cPP ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csP.length) ⋆
       cell64 (zp + 16#64) (BitVec.ofNat 64 (hsP.length + tailP.length)) ⋆
       (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR))) m5) :
    ((CaCtxCoreAt L ctx st ar cs 0 0 ⋆
      WithDom (FmpzMpolyInitSlot (resPtr + 64#64)) dN) ⋆
      (fun mR' => CaPolyReadable L st cs mR' zp csP ∧
        (cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
         BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
         cell64 (resPtr + 104#64) 0#64 ⋆ cell64 (resPtr + 112#64) 0#64 ⋆
         cell64 (resPtr + 120#64) 0#64 ⋆ cell64 (resPtr + 128#64) 0#64 ⋆
         cell64 (resPtr + 136#64) 0#64 ⋆
         cell64 zp cPP ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csP.length) ⋆
         cell64 (zp + 16#64) (BitVec.ofNat 64 (hsP.length + tailP.length)) ⋆
         (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR)) mR')) m5 := by
  obtain ⟨mAB, mR', hEq5, hd5, hAB, hR'⟩ := sep_iff.mp
    (by framecalc using hNumSlot :
      ((CaCtxCoreAt L ctx st ar cs 0 0 ⋆
        WithDom (FmpzMpolyInitSlot (resPtr + 64#64)) dN) ⋆
       (cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
        BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
        cell64 (resPtr + 104#64) 0#64 ⋆ cell64 (resPtr + 112#64) 0#64 ⋆
        cell64 (resPtr + 120#64) 0#64 ⋆ cell64 (resPtr + 128#64) 0#64 ⋆
        cell64 (resPtr + 136#64) 0#64 ⋆
        cell64 zp cPP ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csP.length) ⋆
        cell64 (zp + 16#64) (BitVec.ofNat 64 (hsP.length + tailP.length)) ⋆
        (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR))) m5)
  refine sep_iff.mpr ⟨mAB, mR', hEq5, hd5, hAB, ?_, hR'⟩
  obtain ⟨mZp, mRest', hEqZp, hdZp, hZp, hRest'⟩ := sep_iff.mp
    (by framecalc using hR' :
      ((cell64 zp cPP ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csP.length) ⋆
        cell64 (zp + 16#64) (BitVec.ofNat 64 (hsP.length + tailP.length))) ⋆
       (cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
        BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
        cell64 (resPtr + 104#64) 0#64 ⋆ cell64 (resPtr + 112#64) 0#64 ⋆
        cell64 (resPtr + 120#64) 0#64 ⋆ cell64 (resPtr + 128#64) 0#64 ⋆
        cell64 (resPtr + 136#64) 0#64 ⋆
        (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR))) mR')
  obtain ⟨mOth, mR, rfl, hdOth, _, hRd, _⟩ := sep_iff.mp
    (by framecalc using hRest' :
      ((cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
        BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
        cell64 (resPtr + 104#64) 0#64 ⋆ cell64 (resPtr + 112#64) 0#64 ⋆
        cell64 (resPtr + 120#64) 0#64 ⋆ cell64 (resPtr + 128#64) 0#64 ⋆
        cell64 (resPtr + 136#64) 0#64) ⋆
       (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR)) mRest')
  rcases hRd with hReads | ⟨ai, hlt, hp, ha⟩ | ⟨_, _, _, _, _, _, _, _, hEq, _⟩
  · obtain ⟨_, _, _, mSub1, hSub1, cs1, den1, hD1, hZN1, hNil1, hGcd1, hEq1, cP1, hd1, hs1, tail1,
      _, hHs1, hCap1, hDenL1, _, hC1⟩ := hReads
    obtain ⟨hCsEq, _⟩ :=
      qPolyOfZPoly_unique hD1 hDenPPos hZN1 hZNormP hNil1 hNilP hGcd1 hGcdP (hEq1.symm.trans hEqP)
    subst hCsEq
    have hSub15 : memSub mSub1 m5 := fun k v hk => by
      rw [← hEq5]; exact memSub_union_right k v (by
        rw [← hEqZp]; exact memSub_union_right k v (memSub_union_right k v (hSub1 k v hk)))
    have hcPEq : cP1 = cPP := by
      have h1 :=
        loadVal_of_memSub hSub15
          (loadVal_cell64 (by framecalc using hC1 : (cell64 (xPtr' + 32#64) cP1 ⋆ _) mSub1))
      have h2 := loadVal_of_memSub hSubCR5 hldXc0
      exact Option.some.inj (h1.symm.trans h2)
    have hCapEq : BitVec.ofNat 64 (hs1.length + tail1.length) =
      BitVec.ofNat 64 (hsP.length + tailP.length) := by
      have h1 : loadVal m5 i64 (xPtr' + 56#64) =
        some (BitVec.ofNat 64 (hs1.length + tail1.length)) := by
        rw [show xPtr' + 56#64 = xPtr' + 32#64 + 24#64 by rw [BitVec.add_assoc]; rfl]
        exact loadVal_of_memSub hSub15
          (loadVal_cell64 (by framecalc using hC1 : (cell64 (xPtr' + 32#64 + 24#64) _ ⋆ _) mSub1))
      have h2 := loadVal_of_memSub hSubCR5 hldXa0
      exact Option.some.inj (h1.symm.trans h2)
    subst hcPEq; rw [← hCapEq] at hZp; rw [← hEqZp]
    exact Or.inl (fmpqPolyAt_to_fmpzPoly_mem hZN1 hHs1 hCap1 hDenL1 hZp hC1
      (fun k v hk => memSub_union_right k v (hSub1 k v hk)) hdZp)
  · obtain ⟨mCtx, mW, rfl, hdCtxW, hCtx, _⟩ := sep_iff.mp hAB
    rw [caCtxCoreAt_00_eq_full] at hCtx
    have hCtxE : (CaCtxFullAt L ctx st ar cs ⋆ emp) mCtx := by rw [sep_emp]; exact hCtx
    obtain ⟨_, huCtx⟩ := caCtxFullAt_unpack hCtxE
    obtain ⟨hSubSnap, hArgAt⟩ := caArgArrayAt_extract_snap (i := ai) hlt
      (by framecalc using huCtx : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mCtx)
    have hArgEq : cs.args[ai]'hlt = .nf fi P :=
      Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans ha)
    rw [hArgEq, ← hp] at hArgAt
    have hArgE : (CaFullAt st xPtr' (.nf fi P) ⋆ emp) (cs.argSnap ai) := by
      rw [sep_emp]; exact hArgAt
    obtain ⟨_, _, _, mSub1, hSub1, cs1, den1, hD1, hZN1, hNil1, hGcd1, hEq1, cP1, hd1, hs1, tail1,
      _, hHs1, hCap1, hDenL1, _, hC1⟩ := caFullAt_to_caReads hArgE
    obtain ⟨hCsEq, _⟩ :=
      qPolyOfZPoly_unique hD1 hDenPPos hZN1 hZNormP hNil1 hNilP hGcd1 hGcdP (hEq1.symm.trans hEqP)
    subst hCsEq
    have hdSnapR' : (cs.argSnap ai).inter mR' = ∅ := by
      rw [inter_eq]; ext k; simp only [getElem?_inter, getElem?_empty]
      by_cases hk : k ∈ mR'
      · simp only [hk, ↓reduceIte]
        have hnone : (cs.argSnap ai)[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmS => by
          obtain ⟨v, hv⟩ :=
            Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmS)
          have hkAB : k ∈ mCtx.union mW := by
            rw [union_eq, mem_union_iff]
            exact Or.inl (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hSubSnap k v hv]; rfl))
          exact (eq_empty_iff_forall_not_mem.mp hd5 k)
            (by rw [inter_eq, mem_inter_iff]; exact ⟨hkAB, hk⟩)
        rw [hnone]
      · simp only [hk, ↓reduceIte]
    have hSubSnap5 : memSub (cs.argSnap ai) m5 := fun k v hk => by
      rw [← hEq5]; exact memSub_union_left hd5 k v (memSub_union_left hdCtxW k v (hSubSnap k v hk))
    have hSub15 : memSub mSub1 m5 := fun k v hk => hSubSnap5 k v (hSub1 k v hk)
    have hcPEq : cP1 = cPP := by
      have h1 :=
        loadVal_of_memSub hSub15
          (loadVal_cell64 (by framecalc using hC1 : (cell64 (xPtr' + 32#64) cP1 ⋆ _) mSub1))
      have h2 := loadVal_of_memSub hSubCR5 hldXc0
      exact Option.some.inj (h1.symm.trans h2)
    have hCapEq : BitVec.ofNat 64 (hs1.length + tail1.length) =
      BitVec.ofNat 64 (hsP.length + tailP.length) := by
      have h1 : loadVal m5 i64 (xPtr' + 56#64) =
        some (BitVec.ofNat 64 (hs1.length + tail1.length)) := by
        rw [show xPtr' + 56#64 = xPtr' + 32#64 + 24#64 by rw [BitVec.add_assoc]; rfl]
        exact loadVal_of_memSub hSub15
          (loadVal_cell64 (by framecalc using hC1 : (cell64 (xPtr' + 32#64 + 24#64) _ ⋆ _) mSub1))
      have h2 := loadVal_of_memSub hSubCR5 hldXa0
      exact Option.some.inj (h1.symm.trans h2)
    subst hcPEq; rw [← hCapEq] at hZp
    have hdZpSnap : mZp.inter ((cs.argSnap ai).union (mOth.union mR)) = ∅ := by
      rw [inter_eq]; ext k; simp only [getElem?_inter, getElem?_empty]
      by_cases hk : k ∈ (cs.argSnap ai).union (mOth.union mR)
      · simp only [hk, ↓reduceIte]
        rw [union_eq, mem_union_iff] at hk
        have hnone : mZp[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmZ => by
          rcases hk with hS | hOR
          · exact (eq_empty_iff_forall_not_mem.mp hdSnapR' k) (by
              rw [inter_eq, mem_inter_iff]; exact ⟨hS, by
                rw [← hEqZp, union_eq, mem_union_iff]; exact Or.inl hmZ⟩)
          · exact (eq_empty_iff_forall_not_mem.mp hdZp k)
              (by rw [inter_eq, mem_inter_iff]; exact ⟨hmZ, hOR⟩)
        rw [hnone]
      · simp only [hk, ↓reduceIte]
    have hFmpz := fmpqPolyAt_to_fmpzPoly_mem hZN1 hHs1 hCap1 hDenL1 hZp hC1
      (fun k v hk => memSub_union_left (by
        rw [inter_eq]; ext j; simp only [getElem?_inter, getElem?_empty]
        by_cases hj : j ∈ mOth.union mR
        · simp only [hj, ↓reduceIte]
          have hnone : (cs.argSnap ai)[j]? = none := Std.ExtHashMap.getElem?_eq_none fun hS =>
            (eq_empty_iff_forall_not_mem.mp hdSnapR' j) (by
              rw [inter_eq, mem_inter_iff]; exact ⟨hS, by
                rw [← hEqZp, union_eq, mem_union_iff]; exact Or.inr hj⟩)
          rw [hnone]
        · simp only [hj, ↓reduceIte]) k v (hSub1 k v hk)) hdZpSnap
    have hEqUnion : mZp.union ((cs.argSnap ai).union (mOth.union mR)) = (cs.argSnap ai).union mR' :=
      by
      rw [← hEqZp]; ext k; simp only [union_eq, getElem?_union]
      have hcontra : (cs.argSnap ai)[k]? ≠ none →
        (mZp[k]? ≠ none ∨ mOth[k]? ≠ none ∨ mR[k]? ≠ none) → False := by
        intro hs hdis
        apply (eq_empty_iff_forall_not_mem.mp hdSnapR' k)
        rw [inter_eq, mem_inter_iff]
        refine ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_ne_none.mpr hs), ?_⟩
        rw [← hEqZp, union_eq, mem_union_iff]
        rcases hdis with h1 | h2 | h3
        · exact Or.inl
            (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_ne_none.mpr h1))
        · right; rw [union_eq, mem_union_iff]
          exact Or.inl
            (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_ne_none.mpr h2))
        · right; rw [union_eq, mem_union_iff]
          exact Or.inr
            (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_ne_none.mpr h3))
      cases hz : mZp[k]? <;> cases hs : (cs.argSnap ai)[k]? <;>
        cases hO : mOth[k]? <;> cases hR : mR[k]? <;> simp [Option.or]
      all_goals exact (hcontra (by simp [hs]) (by simp [hz, hO, hR])).elim
    rw [hEqUnion] at hFmpz
    exact Or.inr (Or.inr ⟨ai, fi, P, hlt, ha, hdSnapR', hFmpz⟩)
  · cases hEq

private theorem ca_lift_nf_init_to_slot {st : PoolState} {resPtr dstFi : BitVec 64}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
      BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
      cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
      cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
      cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
      cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
      cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64 ⋆ FR) m) :
    (CaFullSlot resPtr ⋆ FR) m := by
  have hR16 := sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0) (P' := region (resPtr + 16#64) 16)
    (fun _ => bigRatAtRat_to_region16)
      (by framecalc using hm : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m)
  have hR32 := sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64)) (P' := region (resPtr + 32#64) 32)
    (fun _ => fmpqPolyEmptySlot_to_region32)
      (by framecalc using hR16 : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) m)
  have hR40a := mpolyCells5_to_region40 (p := resPtr + 64#64) (m := m) (by framecalc using hR32)
  have hR40b := mpolyCells5_to_region40 (p := resPtr + 104#64) (m := m) (by framecalc using hR40a)
  exact caFullSlot_of_cells_144 (m := m) (by framecalc using hR40b)

private theorem ca_lift_nf_fromZ_fail_slot {st : PoolState} {resPtr dstFi : BitVec 64}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
      BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
      FmpzMpolySlot (resPtr + 64#64) ⋆
      cell64 (resPtr + 104#64) 0#64 ⋆ cell64 (resPtr + 112#64) 0#64 ⋆
      cell64 (resPtr + 120#64) 0#64 ⋆ cell64 (resPtr + 128#64) 0#64 ⋆
      cell64 (resPtr + 136#64) 0#64 ⋆ FR) m) :
    (CaFullSlot resPtr ⋆ FR) m := by
  have hR16 := sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0) (P' := region (resPtr + 16#64) 16)
    (fun _ => bigRatAtRat_to_region16)
      (by framecalc using hm : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m)
  have hR32 := sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64)) (P' := region (resPtr + 32#64) 32)
    (fun _ => fmpqPolyEmptySlot_to_region32)
      (by framecalc using hR16 : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) m)
  have hR40 := mpolyCells5_to_region40 (p := resPtr + 104#64) (m := m) (by framecalc using hR32)
  obtain ⟨mS, mRS, hEqS, hdS, hSlS, hRS⟩ := sep_iff.mp
    (by framecalc using hR40 : (FmpzMpolySlot (resPtr + 64#64) ⋆ _) m)
  obtain ⟨DS, hDS⟩ := fmpzMpolySlot_to_reg_dom hSlS
  have hms := sep_iff.mpr ⟨mS, mRS, hEqS, hdS, hDS, hRS⟩
  have hSl := caFullSlot_of_cells_144 (m := m) (by framecalc using hms)
  obtain ⟨mC, mRC, hEqC, hdC, ⟨DC, hC⟩, hRC⟩ := sep_iff.mp hSl
  have hmc := sep_iff.mpr ⟨mC, mRC, hEqC, hdC, hC, hRC⟩
  have hDm := sep_mono (P := MemDom DS ⋆ MemDom DC) (P' := MemDom (fun k => DS k ∨ DC k))
    (fun _ h => memDom_sep_merge h) (by framecalc using hmc : ((MemDom DS ⋆ MemDom DC) ⋆ _) m)
  have hsp : ((CaHdrSlot resPtr ⋆ MemDom (fun k => DS k ∨ DC k)) ⋆ FR) m := by framecalc using hDm
  obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
  exact sep_iff.mpr ⟨ma, mb, hEq, hd, ⟨_, ha⟩, hb⟩

private theorem ca_lift_nf_store3_sub {zp cPP wLen wAlloc : BitVec 64}
    {mCtxR mZRes m4 : Mem 64} {FR : Mem 64 → Prop}
    (hEq4 : mCtxR.union mZRes = m4) (hd4 : mCtxR.inter mZRes = ∅)
    (hZRes : (region zp 24 ⋆ FR) mZRes) :
    storeOk m4 i64 zp ∧
      storeOk (storeMem m4 i64 zp cPP) i64 (zp + 8#64) ∧
      storeOk (storeMem (storeMem m4 i64 zp cPP) i64 (zp + 8#64) wLen) i64 (zp + 16#64) ∧
      memSub mCtxR m4 ∧
      memSub mCtxR (storeMem m4 i64 zp cPP) ∧
      memSub mCtxR (storeMem (storeMem m4 i64 zp cPP) i64 (zp + 8#64) wLen) ∧
      memSub mCtxR
        (storeMem (storeMem (storeMem m4 i64 zp cPP) i64 (zp + 8#64) wLen) i64
          (zp + 16#64) wAlloc) ∧
      (Eq mCtxR ⋆ cell64 zp cPP ⋆ cell64 (zp + 8#64) wLen ⋆ cell64 (zp + 16#64) wAlloc ⋆ FR)
        (storeMem (storeMem (storeMem m4 i64 zp cPP) i64 (zp + 8#64) wLen) i64
          (zp + 16#64) wAlloc) := by
  obtain ⟨w0, w8, w16, hZRes3⟩ := ca_lift_region24_to_cells3 (m := mZRes) hZRes
  have hm4e : (Eq mCtxR ⋆ cell64 zp w0 ⋆ cell64 (zp + 8#64) w8 ⋆ cell64 (zp + 16#64) w16 ⋆ FR) m4 :=
    by
    have h0 := sep_iff.mpr ⟨mCtxR, mZRes, hEq4, hd4, rfl, hZRes3⟩; framecalc using h0
  obtain ⟨ok0, h1⟩ := store_cell64 (m := m4) cPP (by framecalc using hm4e : (cell64 zp w0 ⋆ _) m4)
  obtain ⟨ok1, h2⟩ := store_cell64 (m := storeMem m4 i64 zp cPP) wLen
    (by framecalc using h1 : (cell64 (zp + 8#64) w8 ⋆ _) (storeMem m4 i64 zp cPP))
  obtain ⟨ok2, h3⟩ :=
    store_cell64 (m := storeMem (storeMem m4 i64 zp cPP) i64 (zp + 8#64) wLen) wAlloc
    (by framecalc using h2 : (cell64 (zp + 16#64) w16 ⋆ _) _)
  have hSubOf : ∀ {m' : Mem 64} {P : Mem 64 → Prop}, (Eq mCtxR ⋆ P) m' → memSub mCtxR m' := by
    intro m' P h; obtain ⟨ma, mb, hEq, hd, rfl, _⟩ := sep_iff.mp h
    rw [← hEq]; exact memSub_union_left hd
  exact ⟨ok0, ok1, ok2,
    by rw [← hEq4]; exact memSub_union_left hd4,
    hSubOf (by framecalc using h1),
    hSubOf (by framecalc using h2),
    hSubOf (by framecalc using h3),
    by framecalc using h3⟩

private theorem ca_lift_nf_canon_fail_slot {st : PoolState} {resPtr dstFi : BitVec 64}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyQSlot (resPtr + 64#64) ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
      BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆ FR) m) :
    (CaFullSlot resPtr ⋆ FR) m := by
  unfold FmpzMpolyQSlot at hm
  rw [show resPtr + 64#64 + 40#64 = resPtr + 104#64 by rw [BitVec.add_assoc]; rfl] at hm
  have hR16 := sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0) (P' := region (resPtr + 16#64) 16)
    (fun _ => bigRatAtRat_to_region16)
      (by framecalc using hm : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m)
  have hR32 := sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64)) (P' := region (resPtr + 32#64) 32)
    (fun _ => fmpqPolyEmptySlot_to_region32)
      (by framecalc using hR16 : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) m)
  exact caFullSlot_of_mpoly_slots_lift (m := m) (by framecalc using hR32)



private theorem ca_lift_nf_canon_ok_den {cs : CaCtxState}
    {fi pos eIdx denP den8 D : Nat} {dstFi : BitVec 64} {P minp : FmpqPoly}
    {esD : List Nat} {idD : List FmpzMpoly} {ivD : Bool} {scD : Int} {vpD : FmpzPoly}
    {csP : FmpzPoly} {num1 num2 den2 : FmpzMpoly} {Xc : FmpzMpolyQ}
    (hsf : cs.fields[fi]? = some (.nf eIdx minp))
    (hdf : cs.fields[dstFi.toNat]? = some (.mpoly esD idD ivD scD vpD))
    (hsfWf : (CaFieldEntry.nf eIdx minp).Wf cs.exts)
    (hdfWf : (CaFieldEntry.mpoly esD idD ivD scD vpD).Wf cs.exts)
    (hPosExt : esD[pos]? = some eIdx) (hPosNat : (BitVec.ofNat 64 pos).toNat = pos)
    (hDenPPos : 0 < denP) (hDen8Pos : 0 < den8) (hDenEq : den8 = denP)
    (hEqP : P = qPolyOfZPoly csP denP)
    (hN1Eval : ∀ v, evalMpolyC num1 v = evalZPolyC csP (v (BitVec.ofNat 64 pos).toNat))
    (hRescEv : ∀ α : Nat → CComplex,
      evalMpolyC num2 (fun j => CComplex.cMul (CReal.ofRat (scD : Rat), 0) (α j)) =
        CComplex.cMul (caComplexPow (CReal.ofRat (scD : Rat), 0) D)
          (evalMpolyC num1 (fun j => CComplex.cMul (CReal.ofRat (1 : Rat), 0) (α j))) ∧
      evalMpolyC den2 (fun j => CComplex.cMul (CReal.ofRat (scD : Rat), 0) (α j)) =
        CComplex.cMul (caComplexPow (CReal.ofRat (scD : Rat), 0) D)
          (evalMpolyC ⟨esD.length, [⟨(den8 : Int), List.replicate esD.length 0⟩]⟩
            (fun j => CComplex.cMul (CReal.ofRat (1 : Rat), 0) (α j))))
    (hCDiv : ∀ e, evalMpolyC den2 e ≠ (0, 0) →
      evalMpolyC Xc.den e ≠ (0, 0) ∧
      caComplexDiv (evalMpolyC Xc.num e) (evalMpolyC Xc.den e) =
        caComplexDiv (evalMpolyC num2 e) (evalMpolyC den2 e)) :
    (∀ z : CComplex, caDen cs.toRef (.nf fi P) = some z →
      caDen cs.toRef (.mpolyQ dstFi.toNat Xc.num Xc.den) = some z ∧
      caElemFieldIdx (.mpolyQ dstFi.toNat Xc.num Xc.den) = dstFi.toNat) ∧
    (CaIsPole cs (.nf fi P) → CaIsPole cs (.mpolyQ dstFi.toNat Xc.num Xc.den)) := by
  let α : Nat → CComplex := fun j =>
    match esD[j]? with
    | some e => match cs.exts[e]? with | some ent => ent.kind.denote | none => (0, 0)
    | none => (0, 0)
  let envD := ((CaFieldEntry.mpoly esD idD ivD scD vpD).toRef cs.exts).env
  have hEnvDEq : envD = fun j => CComplex.cMul (CReal.ofRat (scD : Rat), 0) (α j) :=
    caFieldEntry_mpoly_env_eq_scale hdfWf
  have hScDPos : 0 < scD := caFieldEntry_mpoly_scale_pos hdfWf
  let g : CComplex := caComplexPow (CReal.ofRat (scD : Rat), 0) D
  have hgNe : g ≠ (0, 0) := caComplexPow_int_pos_ne_zero hScDPos D
  have hαPos : α pos = ((CaFieldEntry.nf eIdx minp).toRef cs.exts).env 0 := by
    obtain ⟨_, _, ent, hExtSome, _⟩ := hsfWf.2
    dsimp only [α, CaFieldEntry.toRef, CaFieldRef.env]
    simp only [hPosExt, hExtSome]; rfl
  obtain ⟨hN2Eq, hD2Eq⟩ := hRescEv α
  rw [← hEnvDEq] at hN2Eq hD2Eq
  let denD : FmpzMpoly := ⟨esD.length, [⟨(den8 : Int), List.replicate esD.length 0⟩]⟩
  have hDenDEval :
      evalMpolyC denD (fun j => CComplex.cMul (CReal.ofRat (1 : Rat), 0) (α j)) =
      (CReal.ofRat (den8 : Rat), 0) := by
    have h := mpoly_const_eval esD.length (den8 : Int)
      (fun j => CComplex.cMul (CReal.ofRat (1 : Rat), 0) (α j))
    rwa [Rat.intCast_natCast] at h
  have hDen8Ne : (CReal.ofRat (den8 : Rat), (0 : CReal)) ≠ (0, 0) := by
    intro h0
    have h1 : (den8 : Rat) = 0 :=
      CReal.ofRat_inj.mp (by rw [CReal.ofRat_zero]; exact congrArg Prod.fst h0)
    have h2 := congrArg Rat.num h1
    have hnum0 : (0 : Rat).num = 0 := rfl
    rw [Rat.num_natCast, hnum0] at h2; omega
  have hDen2Ne : evalMpolyC den2 envD ≠ (0, 0) := by
    rw [hD2Eq, hDenDEval]
    intro h0
    rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
    · exact hgNe h1
    · exact hDen8Ne h2
  have hNum1Eval :
      evalMpolyC num1 (fun j => CComplex.cMul (CReal.ofRat (1 : Rat), 0) (α j)) =
      evalZPolyC csP (((CaFieldEntry.nf eIdx minp).toRef cs.exts).env 0) := by
    have h := hN1Eval (fun j => CComplex.cMul (CReal.ofRat (1 : Rat), 0) (α j))
    rw [hPosNat, CReal.ofRat_one, one_cMul_pair, hαPos] at h
    exact h
  refine ⟨fun z hz => ?_, fun h => by simp [CaIsPole] at h⟩
  unfold caDen CaCtxState.toRef at hz ⊢
  simp only [List.getElem?_map, hsf, hdf, Option.map_some] at hz ⊢
  obtain ⟨hcdNe, hEqDiv⟩ := hCDiv envD hDen2Ne
  have hcdNe' : evalMpolyC Xc.den ((CaFieldEntry.mpoly esD idD ivD scD vpD).toRef cs.exts).env ≠
    (0, 0) := hcdNe
  simp only [hcdNe', ↓reduceIte]
  have h1 : evalMpolyC Xc.num envD =
    evalMpolyC Xc.num ((CaFieldEntry.mpoly esD idD ivD scD vpD).toRef cs.exts).env := rfl
  have h2 : evalMpolyC Xc.den envD =
    evalMpolyC Xc.den ((CaFieldEntry.mpoly esD idD ivD scD vpD).toRef cs.exts).env := rfl
  rw [← h1, ← h2, hEqDiv, hN2Eq, hD2Eq, hNum1Eval, hDenDEval]
  rw [CComplex.cMul_comm g, CComplex.cMul_comm g, cComplex_cDiv_cancel_right hDen8Ne hgNe,
      hDenEq, ca_lift_evalZPoly_div_den csP denP hDenPPos, ← hEqP]
  exact ⟨hz, rfl⟩

private theorem ca_lift_nf_rescale_fail_retire {L : CaCtxLayout} {ctx resPtr dstFi : BitVec 64}
    {st st1 : PoolState} {ar5 : ArenaState} {cs : CaCtxState}
    {FP : PoolState → Mem 64 → Prop} {R1 R : Mem 64 → Prop} {mR : Mem 64}
    (hExt : st.Extends st1) (har5 : ar5.Wf)
    (hMonoP : ∀ s1 s2 ml, s1.Extends s2 → FP s1 ml → FP s2 ml)
    (hReP : ∀ st' F' m', (BiPool.At L.poolPtr st' ⋆ FP st' ⋆ F') m' →
      (CaCtxFullAt L ctx st' ar5 cs ⋆ F') m')
    (hRet : ∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
      ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
      ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m')
    (hmR : (BiPool.At L.poolPtr st1 ⋆ FmpzMpolySlot (resPtr + 64#64) ⋆
      FmpzMpolySlot (resPtr + 64#64 + 40#64) ⋆ FP st ⋆ cell64 resPtr dstFi ⋆
      cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st (resPtr + 16#64) 0 ⋆
      FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1) mR) :
    ∃ ar6, ar6.Wf ∧ ar5.Extends ar6 ∧ (CaCtxFullAt L ctx st1 ar6 cs ⋆ CaFullSlot resPtr ⋆ R) mR :=
      by
  have hF1 := sep_mono (P := FP st) (P' := FP st1) (fun _ h => hMonoP st st1 _ hExt h)
    (by framecalc using hmR : (FP st ⋆ _) mR)
  have hmC := hReP st1 (FmpzMpolySlot (resPtr + 64#64) ⋆ FmpzMpolySlot (resPtr + 64#64 + 40#64) ⋆
    cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st (resPtr + 16#64) 0 ⋆
    FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1) mR (by framecalc using hF1)
  rw [show resPtr + 64#64 + 40#64 = resPtr + 104#64 by rw [BitVec.add_assoc]; rfl] at hmC
  have hR16 := sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0) (P' := region (resPtr + 16#64) 16)
    (fun _ => bigRatAtRat_to_region16)
    (by framecalc using hmC : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) mR)
  have hR32 := sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64)) (P' := region (resPtr + 32#64) 32)
    (fun _ => fmpqPolyEmptySlot_to_region32)
    (by framecalc using hR16 : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) mR)
  have hSl := caFullSlot_of_mpoly_slots_lift (m := mR) (by framecalc using hR32)
  exact ca_lift_retire_hdr (m := mR) har5 hRet (by framecalc using hSl)

private theorem ca_lift_nf_zp_prep {L : CaCtxLayout} {ctx resPtr xPtr' dstFi zp : BitVec 64}
    {st : PoolState} {ar1 : ArenaState} {cs : CaCtxState} {fi : Nat} {P : FmpqPoly}
    {FA R1 : Mem 64 → Prop} {m4 : Mem 64}
    (hReA : ∀ ar' F' m', (FlintArenaAt L.arenaPtr ar' ⋆ FA ⋆ F') m' →
      (CaCtxFullAt L ctx st ar' cs ⋆ F') m')
    (hm4 : (FlintArenaAt L.arenaPtr (ar1.bump 24) ⋆ region zp 24 ⋆ FA ⋆
      cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
      BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
      cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
      cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
      cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
      cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
      cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64 ⋆
      (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR)) m4) :
    ∃ (csP : FmpzPoly) (denP : Nat) (cPP : BitVec 64) (hsP tailP : List (BitVec 64))
      (dN0 : BitVec 64 → Prop),
      0 < denP ∧ zPolyIsNormal csP ∧ (csP = [] → denP = 1) ∧
      (csP ≠ [] → (zPolyContent csP).gcd denP = 1) ∧ P = qPolyOfZPoly csP denP ∧
      loadVal m4 i64 (xPtr' + 32#64) = some cPP ∧ storeOk m4 i64 zp ∧
      loadVal (storeMem m4 i64 zp cPP) i64 (xPtr' + 48#64) = some (BitVec.ofNat 64 csP.length) ∧
      storeOk (storeMem m4 i64 zp cPP) i64 (zp + 8#64) ∧
      loadVal (storeMem (storeMem m4 i64 zp cPP) i64 (zp + 8#64) (BitVec.ofNat 64 csP.length))
        i64 (xPtr' + 56#64) = some (BitVec.ofNat 64 (hsP.length + tailP.length)) ∧
      storeOk (storeMem (storeMem m4 i64 zp cPP) i64 (zp + 8#64) (BitVec.ofNat 64 csP.length))
        i64 (zp + 16#64) ∧
      ((CaCtxCoreAt L ctx st (ar1.bump 24) cs 0 0 ⋆
        WithDom (FmpzMpolyInitSlot (resPtr + 64#64)) dN0) ⋆
        (fun mR' => CaPolyReadable L st cs mR' zp csP ∧
          (cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
           BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
           cell64 (resPtr + 104#64) 0#64 ⋆ cell64 (resPtr + 112#64) 0#64 ⋆
           cell64 (resPtr + 120#64) 0#64 ⋆ cell64 (resPtr + 128#64) 0#64 ⋆
           cell64 (resPtr + 136#64) 0#64 ⋆
           cell64 zp cPP ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csP.length) ⋆
           cell64 (zp + 16#64) (BitVec.ofNat 64 (hsP.length + tailP.length)) ⋆
           (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR)) mR'))
        (storeMem (storeMem (storeMem m4 i64 zp cPP) i64 (zp + 8#64) (BitVec.ofNat 64 csP.length))
          i64 (zp + 16#64) (BitVec.ofNat 64 (hsP.length + tailP.length))) := by
  have hm4C :=
    hReA (ar1.bump 24) (region zp 24 ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
    BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
    cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
    cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
    cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
    cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
    cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64 ⋆
    (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR)) m4 (by framecalc using hm4)
  obtain ⟨mCtxR, mZRes, hEq4, hd4, hCtxR, hZRes⟩ := sep_iff.mp
    (by framecalc using hm4C :
      ((CaCtxFullAt L ctx st (ar1.bump 24) cs ⋆
        (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR)) ⋆
       (region zp 24 ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
        BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
        cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
        cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
        cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
        cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
        cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64)) m4)
  have hRdCR : CaReads st mCtxR xPtr' (.nf fi P) := caReadable_to_caReads_full hCtxR
  obtain ⟨_, _, _, mSubP, hSubP, csP, denP, hDenPPos, hZNormP, hNilP, hGcdP, hEqP,
    cPP, hdP, hsP, tailP, hDenPNz, hHsP, hCapP, hDenLP, hDenHP, hPCells⟩ := hRdCR
  have hldXc0 : loadVal mCtxR i64 (xPtr' + 32#64) = some cPP :=
    loadVal_of_memSub hSubP
      (loadVal_cell64 (by framecalc using hPCells : (cell64 (xPtr' + 32#64) cPP ⋆ _) mSubP))
  have hldXl0 : loadVal mCtxR i64 (xPtr' + 48#64) = some (BitVec.ofNat 64 csP.length) := by
    rw [show xPtr' + 48#64 = xPtr' + 32#64 + 16#64 by rw [BitVec.add_assoc]; rfl]
    exact loadVal_of_memSub hSubP
      (loadVal_cell64 (by framecalc using hPCells : (cell64 (xPtr' + 32#64 + 16#64) _ ⋆ _) mSubP))
  have hldXa0 : loadVal mCtxR i64 (xPtr' + 56#64) =
    some (BitVec.ofNat 64 (hsP.length + tailP.length)) := by
    rw [show xPtr' + 56#64 = xPtr' + 32#64 + 24#64 by rw [BitVec.add_assoc]; rfl]
    exact loadVal_of_memSub hSubP
      (loadVal_cell64 (by framecalc using hPCells : (cell64 (xPtr' + 32#64 + 24#64) _ ⋆ _) mSubP))
  obtain ⟨okZ0m, okZ1m, okZ2m, hSubCR4, hSubCR5a, hSubCR5b, hSubCR5, hm5e⟩ :=
    ca_lift_nf_store3_sub (cPP := cPP) (wLen := BitVec.ofNat 64 csP.length)
      (wAlloc := BitVec.ofNat 64 (hsP.length + tailP.length)) hEq4 hd4
      (by framecalc using hZRes : (region zp 24 ⋆ _) mZRes)
  let m5 :=
    storeMem (storeMem (storeMem m4 i64 zp cPP) i64 (zp + 8#64) (BitVec.ofNat 64 csP.length))
    i64 (zp + 16#64) (BitVec.ofNat 64 (hsP.length + tailP.length))
  have hm5e' : (Eq mCtxR ⋆
      (cell64 zp cPP ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csP.length) ⋆
       cell64 (zp + 16#64) (BitVec.ofNat 64 (hsP.length + tailP.length)) ⋆
       cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
       BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
       cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
       cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
       cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
       cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
       cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64)) m5 := by
    dsimp only [m5]; framecalc using hm5e
  have hm5c := sep_mono (P := Eq mCtxR)
    (P' :=
      CaCtxFullAt L ctx st (ar1.bump 24) cs ⋆
        (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR))
    (fun _ h => by subst h; exact hCtxR) hm5e'
  have hr40 := mpolyCells5_to_region40 (p := resPtr + 64#64) (m := m5) (by framecalc using hm5c)
  rw [← caCtxCoreAt_00_eq_full] at hr40
  obtain ⟨mN0, mRN0, hEqN0, hdN0, hN0Reg, hRN0⟩ := sep_iff.mp
    (by framecalc using hr40 : (region (resPtr + 64#64) 40 ⋆ _) m5)
  have hNumSlot : (WithDom (FmpzMpolyInitSlot (resPtr + 64#64)) (fun k => k ∈ mN0) ⋆
      (CaCtxCoreAt L ctx st (ar1.bump 24) cs 0 0 ⋆
       cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
       BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
       cell64 (resPtr + 104#64) 0#64 ⋆ cell64 (resPtr + 112#64) 0#64 ⋆
       cell64 (resPtr + 120#64) 0#64 ⋆ cell64 (resPtr + 128#64) 0#64 ⋆
       cell64 (resPtr + 136#64) 0#64 ⋆
       cell64 zp cPP ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csP.length) ⋆
       cell64 (zp + 16#64) (BitVec.ofNat 64 (hsP.length + tailP.length)) ⋆
       (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR))) m5 := by
    have h0 : (WithDom (FmpzMpolyInitSlot (resPtr + 64#64)) (fun k => k ∈ mN0) ⋆ _) m5 :=
      sep_iff.mpr ⟨mN0, mRN0, hEqN0, hdN0, ⟨Or.inr hN0Reg, fun _ => Iff.rfl⟩, hRN0⟩
    framecalc using h0
  have hPreFromZ := ca_lift_nf_build_poly_readable hDenPPos hZNormP hNilP hGcdP hEqP
    hSubCR5 hldXc0 hldXa0 hNumSlot
  exact ⟨csP, denP, cPP, hsP, tailP, fun k => k ∈ mN0, hDenPPos, hZNormP, hNilP, hGcdP, hEqP,
    loadVal_of_memSub hSubCR4 hldXc0, okZ0m, loadVal_of_memSub hSubCR5a hldXl0, okZ1m,
    loadVal_of_memSub hSubCR5b hldXa0, okZ2m, hPreFromZ⟩

private theorem ca_lift_nf_field_loads {L : CaCtxLayout} {ctx dstFi : BitVec 64}
    {st : PoolState} {ar1 : ArenaState} {cs : CaCtxState} {fi eIdx : Nat} {minp : FmpqPoly}
    {esD : List Nat} {idD : List FmpzMpoly} {ivD : Bool} {scD : Int} {vpD : FmpzPoly}
    {F : Mem 64 → Prop} {m3 : Mem 64}
    (hfiLt : fi < cs.fields.length) (hdstLt : dstFi.toNat < cs.fields.length)
    (hfiElem : cs.fields[fi]'hfiLt = .nf eIdx minp)
    (hdstElem : cs.fields[dstFi.toNat]'hdstLt = .mpoly esD idD ivD scD vpD)
    (hSfAddr : L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 = L.fieldsPtr + BitVec.ofNat 64 (96 * fi))
    (hDfAddr : L.fieldsPtr + dstFi * 96#64 = L.fieldsPtr + BitVec.ofNat 64 (96 * dstFi.toNat))
    (hm3 : (CaCtxFullAt L ctx st ar1 cs ⋆ F) m3) :
    loadVal m3 i64 (L.fieldsPtr + dstFi * 96#64 + 8#64) = some (BitVec.ofNat 64 esD.length) ∧
    (∃ sfExtP, loadVal m3 i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 16#64) = some sfExtP ∧
      loadVal m3 i64 (sfExtP + 0 * 8) = some (BitVec.ofNat 64 eIdx)) ∧
    CaFieldReads st m3 (L.fieldsPtr + dstFi * 96#64) (.mpoly esD idD ivD scD vpD) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm3
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx hdstLt
      (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m3)
    rw [hdstElem] at hsp; rw [hDfAddr]
    exact caFieldFullAt_load_len (m := m3) (by framecalc using hsp)
  · obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx hfiLt
      (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m3)
    rw [hfiElem] at hsp
    obtain ⟨extP, hldE, _, hldIdx⟩ := caFieldFullAt_load_extIdx (m := m3) (by framecalc using hsp)
    exact ⟨extP, by rw [hSfAddr]; exact hldE,
      by simpa [CaFieldEntry.extIdxs] using hldIdx 0 (by simp [CaFieldEntry.extIdxs])⟩
  · obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx hdstLt
      (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m3)
    rw [hdstElem] at hsp; rw [hDfAddr]
    obtain ⟨mF, _, hEqF, hdF, hF, _⟩ := sep_iff.mp
      (by framecalc using hsp : (CaFieldFullAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * dstFi.toNat))
        (.mpoly esD idD ivD scD vpD) ⋆ _) m3)
    exact ⟨mF, by rw [← hEqF]; exact memSub_union_left hdF, hF⟩

private theorem ca_lift_nf_canon_ok_pack {L : CaCtxLayout} {ctx resPtr dstFi : BitVec 64}
    {st st2 : PoolState} {ar6 : ArenaState} {cs : CaCtxState} {Xc : FmpzMpolyQ}
    {FP : PoolState → Mem 64 → Prop} {R1 R : Mem 64 → Prop} {m9 : Mem 64}
    (hdstBv : BitVec.ofNat 64 dstFi.toNat = dstFi)
    (hExt : st.Extends st2) (har6 : ar6.Wf)
    (hMonoP : ∀ s1 s2 ml, s1.Extends s2 → FP s1 ml → FP s2 ml)
    (hReP : ∀ st' ar' F' m',
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st' ar' ⋆ FP st' ⋆ F') m' →
      (CaCtxFullAt L ctx st' ar' cs ⋆ F') m')
    (hRet : ∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
      ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
      ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m')
    (hm9 : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar6 ⋆
      FmpzMpolyQAt st2 (resPtr + 64#64) Xc ⋆ FP st ⋆ cell64 resPtr dstFi ⋆
      cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st (resPtr + 16#64) 0 ⋆
      FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1) m9) :
    ∃ ar7, ar7.Wf ∧ ar6.Extends ar7 ∧ mpolyQIsCanonical Xc ∧
      mpolyExpsU32 Xc.num.terms ∧ mpolyExpsU32 Xc.den.terms ∧
      (CaCtxFullAt L ctx st2 ar7 cs ⋆ CaFullAt st2 resPtr (.mpolyQ dstFi.toNat Xc.num Xc.den) ⋆ R)
        m9 := by
  have hF2 := sep_mono (P := FP st) (P' := FP st2)
    (fun _ h => hMonoP st st2 _ hExt h) (by framecalc using hm9 : (FP st ⋆ _) m9)
  have hm9C := hReP st2 ar6 (FmpzMpolyQAt st2 (resPtr + 64#64) Xc ⋆ cell64 resPtr dstFi ⋆
    cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st (resPtr + 16#64) 0 ⋆
    FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1) m9 (by framecalc using hF2)
  have hSlQ := sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0)
    (P' := BigRat.Slot (resPtr + 16#64)) (fun _ => bigRatAtRat_to_slot)
    (by framecalc using hm9C : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m9)
  have hR32 := sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64))
    (P' := region (resPtr + 32#64) 32) (fun _ => fmpqPolyEmptySlot_to_region32)
    (by framecalc using hSlQ : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) m9)
  obtain ⟨_, _, _, _, ⟨hXcCan, hMQAt⟩, _⟩ := sep_iff.mp
    (by framecalc using hm9C : (FmpzMpolyQAt st2 (resPtr + 64#64) Xc ⋆ _) m9)
  have hXcNumU : mpolyExpsU32 Xc.num.terms := by
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hU, _, _, _, _, _⟩, _⟩ := sep_iff.mp hMQAt; exact hU
  have hXcDenU : mpolyExpsU32 Xc.den.terms := by
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, hU, _, _, _, _, _⟩⟩ := sep_iff.mp hMQAt; exact hU
  have hFull : (CaCtxFullAt L ctx st2 ar6 cs ⋆
      CaFullAt st2 resPtr (.mpolyQ dstFi.toNat Xc.num Xc.den) ⋆ R1) m9 := by
    dsimp only [CaFullAt]; rw [hdstBv]; framecalc using hR32
  obtain ⟨ar7, har7, hE67, hm9'⟩ := hRet st2 ar6
    (CaFullAt st2 resPtr (.mpolyQ dstFi.toNat Xc.num Xc.den)) m9 har6 hFull
  exact ⟨ar7, har7, hE67, hXcCan, hXcNumU, hXcDenU, by framecalc using hm9'⟩

private theorem ca_lift_nf_den_fit_fail {L : CaCtxLayout} {ctx resPtr xPtr' dstFi : BitVec 64}
    {st : PoolState} {ar5 : ArenaState} {cs : CaCtxState} {fi : Nat} {P : FmpqPoly}
    {num1 : FmpzMpoly} {esD : List Nat} {dD' : BitVec 64 → Prop} {FA7 R1 R : Mem 64 → Prop}
    {m8 : Mem 64}
    (har5 : ar5.Wf) (hN1v : num1.nvars = esD.length) (hEsDLt24 : esD.length < 2 ^ 24)
    (hReA7 : ∀ ar' F' m', (FlintArenaAt L.arenaPtr ar' ⋆ FA7 ⋆ F') m' →
      (CaCtxFullAt L ctx st ar' cs ⋆ F') m')
    (hRet : ∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
      ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
      ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m')
    (hm8 : (FlintArenaAt L.arenaPtr ar5 ⋆ WithDom (FmpzMpolySlot (resPtr + 104#64)) dD' ⋆ FA7 ⋆
      cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st (resPtr + 16#64) 0 ⋆
      FmpqPolyEmptySlot (resPtr + 32#64) ⋆ FmpzMpolyAt st (resPtr + 64#64) num1 ⋆
      (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR)) m8) :
    ∃ ar6, ar6.Wf ∧ ar5.Extends ar6 ∧ (CaCtxFullAt L ctx st ar6 cs ⋆ CaFullSlot resPtr ⋆ R) m8 := by
  obtain ⟨mD1, mRD1, hEqD1, hdD1, ⟨hDSl, _⟩, hRD1⟩ := sep_iff.mp
    (by framecalc using hm8 : (WithDom (FmpzMpolySlot (resPtr + 104#64)) dD' ⋆ _) m8)
  have hm8u := sep_iff.mpr ⟨mD1, mRD1, hEqD1, hdD1, hDSl, hRD1⟩
  have hm8C := hReA7 ar5 (cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
    BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
    FmpzMpolyAt st (resPtr + 64#64) num1 ⋆ FmpzMpolySlot (resPtr + 104#64) ⋆
    (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR)) m8 (by framecalc using hm8u)
  have hm8d := sep_mono (P := fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR) (P' := R1)
    (fun _ hx => hx.2)
      (by framecalc using hm8C :
        ((fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR) ⋆ _) m8)
  have hNSl := sep_mono (P := FmpzMpolyAt st (resPtr + 64#64) num1)
    (P' := FmpzMpolySlot (resPtr + 64#64)) (fun _ h => fmpzMpolyAt_to_slot_lift h (by omega))
    (by framecalc using hm8d : (FmpzMpolyAt st (resPtr + 64#64) num1 ⋆ _) m8)
  have hR16 := sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0) (P' := region (resPtr + 16#64) 16)
    (fun _ => bigRatAtRat_to_region16)
      (by framecalc using hNSl : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m8)
  have hR32 := sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64)) (P' := region (resPtr + 32#64) 32)
    (fun _ => fmpqPolyEmptySlot_to_region32)
      (by framecalc using hR16 : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) m8)
  have hSl := caFullSlot_of_mpoly_slots_lift (m := m8) (by framecalc using hR32)
  exact ca_lift_retire_hdr (m := m8) har5 hRet (by framecalc using hSl)

private theorem ca_lift_nf_canon_fail_retire {L : CaCtxLayout} {ctx resPtr dstFi : BitVec 64}
    {st st2 : PoolState} {ar6 : ArenaState} {cs : CaCtxState}
    {FP : PoolState → Mem 64 → Prop} {R1 R : Mem 64 → Prop} {m9 : Mem 64}
    (hExt : st.Extends st2) (har6 : ar6.Wf)
    (hMonoP : ∀ s1 s2 ml, s1.Extends s2 → FP s1 ml → FP s2 ml)
    (hReP : ∀ st' ar' F' m',
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st' ar' ⋆ FP st' ⋆ F') m' →
      (CaCtxFullAt L ctx st' ar' cs ⋆ F') m')
    (hRet : ∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
      ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
      ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m')
    (hm9 : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar6 ⋆
      FmpzMpolyQSlot (resPtr + 64#64) ⋆ FP st ⋆ cell64 resPtr dstFi ⋆
      cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st (resPtr + 16#64) 0 ⋆
      FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1) m9) :
    ∃ ar7, ar7.Wf ∧ ar6.Extends ar7 ∧ (CaCtxFullAt L ctx st2 ar7 cs ⋆ CaFullSlot resPtr ⋆ R) m9 :=
      by
  have hF2 := sep_mono (P := FP st) (P' := FP st2) (fun _ h => hMonoP st st2 _ hExt h)
    (by framecalc using hm9 : (FP st ⋆ _) m9)
  have hm9C := hReP st2 ar6 (FmpzMpolyQSlot (resPtr + 64#64) ⋆ cell64 resPtr dstFi ⋆
    cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st (resPtr + 16#64) 0 ⋆
    FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1) m9 (by framecalc using hF2)
  have hSl := ca_lift_nf_canon_fail_slot (st := st) (m := m9) (by framecalc using hm9C)
  exact ca_lift_retire_hdr (m := m9) har6 hRet (by framecalc using hSl)

private theorem ca_lift_nf_rescale_setup {L : CaCtxLayout}
    {ctx resPtr dstFi cDP eDP hd8 : BitVec 64}
    {st : PoolState} {ar5 : ArenaState} {cs : CaCtxState} {den8 alD : Nat}
    {esD : List Nat} {idD : List FmpzMpoly} {ivD : Bool} {scD : Int} {vpD : FmpzPoly}
    {num1 : FmpzMpoly} {cTD : List (BitVec 64)} {esD'' : List (BitVec 32)}
    {R1 : Mem 64 → Prop} {mv : Mem 64}
    (hdstLt : dstFi.toNat < cs.fields.length)
    (hdstElem : cs.fields[dstFi.toNat]'hdstLt = .mpoly esD idD ivD scD vpD)
    (hDfAddr : L.fieldsPtr + dstFi * 96#64 = L.fieldsPtr + BitVec.ofNat 64 (96 * dstFi.toNat))
    (hDen8Pos : 0 < den8) (hAlD1' : 1 ≤ alD) (hAlDLt : alD < 2 ^ 56)
    (hCsD : 1 + cTD.length = alD) (hLD : esD''.length = alD * esD.length)
    (hZD : ∀ k (hk : k < esD.length),
      esD''[k]'(by have := Nat.le_mul_of_pos_left esD.length hAlD1'; omega) = 0#32)
    (hDenH8 : BigInt.Denotes st hd8 (den8 : Int))
    (hmv : (CaCtxFullAt L ctx st ar5 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
      BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
      FmpzMpolyAt st (resPtr + 64#64) num1 ⋆ cell64 (resPtr + 104#64) cDP ⋆
      cell64 (resPtr + 112#64) eDP ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
      cell64 (resPtr + 128#64) (BitVec.ofNat 64 alD) ⋆
      cell64 (resPtr + 136#64) (BitVec.ofNat 64 esD.length) ⋆
      cell64 cDP hd8 ⋆ array64 (cDP + 8#64) cTD ⋆ array (t := i32) eDP esD'' ⋆ R1) mv) :
    let m1 := storeMem mv i64 (resPtr + 120#64) 1#64
    let denD : FmpzMpoly := ⟨esD.length, [⟨(den8 : Int), List.replicate esD.length 0⟩]⟩
    storeOk mv i64 (resPtr + 120#64) ∧
    loadVal m1 i64 ctx = some L.polyPtr ∧
    loadVal m1 i64 L.polyPtr = some L.poolPtr ∧
    ∃ (hScD : BitVec 64) (FP0 : PoolState → Mem 64 → Prop),
      BigInt.Denotes st hScD scD ∧
      loadVal m1 i64 (L.fieldsPtr + dstFi * 96#64 + 88#64) = some hScD ∧
      (BiPool.At L.poolPtr st ⋆ FmpzMpolyAt st (resPtr + 64#64) num1 ⋆
        FmpzMpolyAt st (resPtr + 104#64) denD ⋆ FP0 st ⋆ cell64 resPtr dstFi ⋆
        cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st (resPtr + 16#64) 0 ⋆
        FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1) m1 ∧
      (∀ s1 s2 ml, s1.Extends s2 → FP0 s1 ml → FP0 s2 ml) ∧
      (∀ st' F' m', (BiPool.At L.poolPtr st' ⋆ FP0 st' ⋆ F') m' →
        (CaCtxFullAt L ctx st' ar5 cs ⋆ F') m') := by
  dsimp only
  obtain ⟨okLD, hmv1⟩ := store_cell64 (m := mv) 1#64
    (by framecalc using hmv : (cell64 (resPtr + 120#64) 0#64 ⋆ _) mv)
  let denD : FmpzMpoly := ⟨esD.length, [⟨(den8 : Int), List.replicate esD.length 0⟩]⟩
  have hDenAt : (FmpzMpolyAt st (resPtr + 104#64) denD ⋆
      (CaCtxFullAt L ctx st ar5 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
       BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
       FmpzMpolyAt st (resPtr + 64#64) num1 ⋆ R1))
      (storeMem mv i64 (resPtr + 120#64) 1#64) :=
    ca_lift_const_mpoly_pack (cT := cTD) (by omega) hAlD1' (by omega)
      hCsD hLD hZD hDenH8 (by framecalc using hmv1)
  have hScDLoad : ∃ hScD : BitVec 64, BigInt.Denotes st hScD scD ∧
      loadVal (storeMem mv i64 (resPtr + 120#64) 1#64) i64
        (L.fieldsPtr + dstFi * 96#64 + 88#64) = some hScD := by
    obtain ⟨_, hu⟩ := caCtxFullAt_unpack (m := storeMem mv i64 (resPtr + 120#64) 1#64)
      (by framecalc using hDenAt : (CaCtxFullAt L ctx st ar5 cs ⋆ _) _)
    obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx
      (m := storeMem mv i64 (resPtr + 120#64) 1#64) hdstLt
      (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) _)
    rw [hdstElem] at hsp; rw [hDfAddr]
    exact caFieldFullAt_load_vietaScale (by framecalc using hsp)
  obtain ⟨hScD, hScDDen, hldScD⟩ := hScDLoad
  obtain ⟨FP0, hSpPool, hMonoPool, hRePool⟩ := caCtxFullAt_split_pool
    (by framecalc using hDenAt : (CaCtxFullAt L ctx st ar5 cs ⋆ _)
      (storeMem mv i64 (resPtr + 120#64) 1#64))
  exact ⟨okLD, caCtxFullAt_load_poly (m := storeMem mv i64 (resPtr + 120#64) 1#64)
    (by framecalc using hDenAt),
    caCtxFullAt_load_pool (m := storeMem mv i64 (resPtr + 120#64) 1#64)
    (by framecalc using hDenAt),
    hScD, FP0, hScDDen, hldScD, by framecalc using hSpPool, hMonoPool, hRePool⟩

private theorem ca_lift_nf_rescale_ok_to_raw {L : CaCtxLayout} {ctx resPtr dstFi : BitVec 64}
    {st st1 : PoolState} {ar5 : ArenaState} {cs : CaCtxState} {num2 den2 : FmpzMpoly}
    {FP0 : PoolState → Mem 64 → Prop} {R1 : Mem 64 → Prop} {mR : Mem 64}
    (hExt : st.Extends st1) (hNvEq : num2.nvars = den2.nvars) (hD2Ne : den2.terms ≠ [])
    (hMonoPool : ∀ s1 s2 ml, s1.Extends s2 → FP0 s1 ml → FP0 s2 ml)
    (hRePool : ∀ st' F' m', (BiPool.At L.poolPtr st' ⋆ FP0 st' ⋆ F') m' →
      (CaCtxFullAt L ctx st' ar5 cs ⋆ F') m')
    (hmR : (BiPool.At L.poolPtr st1 ⋆ FmpzMpolyAt st1 (resPtr + 64#64) num2 ⋆
      FmpzMpolyAt st1 (resPtr + 64#64 + 40#64) den2 ⋆ FP0 st ⋆ cell64 resPtr dstFi ⋆
      cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st (resPtr + 16#64) 0 ⋆
      FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1) mR) :
    loadVal mR i64 ctx = some L.polyPtr ∧
    ∃ FP : PoolState → Mem 64 → Prop,
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st1 ar5 ⋆
        FmpzMpolyQRawAt st1 (resPtr + 64#64) ⟨num2, den2⟩ ⋆ FP st1 ⋆ cell64 resPtr dstFi ⋆
        cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆
        FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1) mR ∧
      (∀ s1 s2 ml, s1.Extends s2 → FP s1 ml → FP s2 ml) ∧
      (∀ st' ar' F' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st' ar' ⋆ FP st' ⋆ F') m' →
        (CaCtxFullAt L ctx st' ar' cs ⋆ F') m') := by
  have hF1 := sep_mono (P := FP0 st) (P' := FP0 st1) (fun _ h => hMonoPool st st1 _ hExt h)
    (by framecalc using hmR : (FP0 st ⋆ _) mR)
  have hmRC0 := hRePool st1 (FmpzMpolyAt st1 (resPtr + 64#64) num2 ⋆
    FmpzMpolyAt st1 (resPtr + 64#64 + 40#64) den2 ⋆ cell64 resPtr dstFi ⋆
    cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st (resPtr + 16#64) 0 ⋆
    FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1) mR (by framecalc using hF1)
  rw [show resPtr + 64#64 + 40#64 = resPtr + 104#64 by rw [BitVec.add_assoc]; rfl] at hmRC0
  have hmRC := sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0)
    (P' := BigRat.AtRat st1 (resPtr + 16#64) 0) (fun _ h => BigRat.AtRat.mono hExt h)
    (by framecalc using hmRC0 : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) mR)
  obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_poly
    (by framecalc using hmRC : (CaCtxFullAt L ctx st1 ar5 cs ⋆ _) mR)
  have hRaw := ca_lift_mpoly_raw_q (m := mR) (num1 := num2) (den1 := den2) hNvEq hD2Ne
    (by framecalc using hSpP)
  exact ⟨caCtxFullAt_load_poly (m := mR) (by framecalc using hmRC),
    FP, by framecalc using hRaw, hMonoP, hReP⟩

private theorem ca_lift_nf_fromZ_fail_retire {L : CaCtxLayout}
    {ctx resPtr xPtr' dstFi zp cPP wLen wAlloc : BitVec 64}
    {st : PoolState} {ar3 : ArenaState} {cs : CaCtxState} {fi : Nat} {P : FmpqPoly}
    {dN' : BitVec 64 → Prop} {R1 R : Mem 64 → Prop} {m6 : Mem 64}
    (har3 : ar3.Wf)
    (hRet : ∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
      ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
      ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m')
    (hm6 : (CaCtxCoreAt L ctx st ar3 cs 0 0 ⋆ WithDom (FmpzMpolySlot (resPtr + 64#64)) dN' ⋆
      cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st (resPtr + 16#64) 0 ⋆
      FmpqPolyEmptySlot (resPtr + 32#64) ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
      cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
      cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64 ⋆
      cell64 zp cPP ⋆ cell64 (zp + 8#64) wLen ⋆ cell64 (zp + 16#64) wAlloc ⋆
      (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR)) m6) :
    ∃ ar5, ar5.Wf ∧ ar3.Extends ar5 ∧ (CaCtxFullAt L ctx st ar5 cs ⋆ CaFullSlot resPtr ⋆ R) m6 := by
  obtain ⟨mN1, mRN1, hEqN1, hdN1, ⟨hNSl, _⟩, hRN1⟩ := sep_iff.mp
    (by framecalc using hm6 : (WithDom (FmpzMpolySlot (resPtr + 64#64)) dN' ⋆ _) m6)
  have hm6u := sep_iff.mpr ⟨mN1, mRN1, hEqN1, hdN1, hNSl, hRN1⟩
  rw [caCtxCoreAt_00_eq_full] at hm6u
  have hm6z := ca_lift_cells3_to_region24 (p := zp) (m := m6) (by framecalc using hm6u)
  obtain ⟨ar4, har4, hE34, hm6r⟩ :=
    caCtxFullAt_retire_region (n := 24) (m := m6) har3 (by omega) (by framecalc using hm6z)
  have hm6d := sep_mono (P := fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR) (P' := R1)
    (fun _ hx => hx.2) (by framecalc using hm6r :
      ((fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR) ⋆ _) m6)
  have hSlF := ca_lift_nf_fromZ_fail_slot (st := st) (m := m6) (by framecalc using hm6d)
  obtain ⟨ar5, har5, hE45, hm6'⟩ := ca_lift_retire_hdr (m := m6) har4 hRet (by framecalc using hSlF)
  exact ⟨ar5, har5, ArenaState.Extends.trans hE34 hE45, hm6'⟩


theorem ca_lift_to_field_wp_nf (Γ : Env)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hVarPos : Γ.Has "ca_field_var_pos" caFieldVarPosFullSpec)
    (hFromZPoly : Γ.Has "ca_mpoly_from_fmpz_poly_var" caMpolyFromFmpzPolyVarFullSpec)
    (hMFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hRescale : Γ.Has "ca_mpoly_q_rescale" caMpolyQRescaleFullSpec)
    (hMqCanon : Γ.Has "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr dstFi : BitVec 64} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {fi : Nat} {P : FmpqPoly} {df : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hst : st.Wf) (har : ar.Wf) (hxWf : CaElemWf cs (.nf fi P))
    (hdf : cs.fields[dstFi.toNat]? = some df) (hNeFi : BitVec.ofNat 64 fi ≠ dstFi)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr (.nf fi P) R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (x' : CaElemRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → (rc = 1#64 → CaElemWf cs x' →
        ((∀ tag, CaElemRef.nf fi P ≠ .special tag) →
          (∀ tag, x' ≠ .special tag) ∧ caElemFieldIdx x' = dstFi.toNat) →
        (caFieldScale cs (caElemFieldIdx (.nf fi P)) = 1 → df.scale = 1 →
          caFieldScale cs (caElemFieldIdx x') = 1) →
        (∀ z : CComplex, caDen cs.toRef (.nf fi P) = some z →
          caDen cs.toRef x' = some z ∧ caElemFieldIdx x' = dstFi.toNat) →
        (CaIsPole cs (.nf fi P) → CaIsPole cs x') →
        (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullAt st' resPtr x' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ ca_lift_to_field.body (ctx, resPtr, xPtr, dstFi, ()) m Q X := by
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  obtain ⟨hfiLt, ⟨eIdx, minp, hsf⟩, hPNorm⟩ := hxWf
  have hfiElem : cs.fields[fi]'hfiLt = .nf eIdx minp :=
    Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hsf)
  have hsfWf := hctxWf.2.2.2.2.2.2.1 _ (List.getElem_mem hfiLt)
  rw [hfiElem] at hsfWf
  have hfiLt24 : fi < 2 ^ 24 := by have := hctxWf.2.2.1; have := hctxWf.1.2.2.2.2.2.2.1; omega
  have hdstLt : dstFi.toNat < cs.fields.length := by
    cases h : decide (dstFi.toNat < cs.fields.length)
    · rw [List.getElem?_eq_none (by simp at h; omega)] at hdf; cases hdf
    · simpa using h
  have hdstElem : cs.fields[dstFi.toNat]'hdstLt = df :=
    Option.some.inj ((List.getElem?_eq_getElem hdstLt).symm.trans hdf)
  have hdstLt24 : dstFi.toNat < 2 ^ 24 := by
    have := hctxWf.2.2.1; have := hctxWf.1.2.2.2.2.2.2.1; omega
  have hdstBv : BitVec.ofNat 64 dstFi.toNat = dstFi := by apply BitVec.eq_of_toNat_eq; simp
  have hSfAddr : L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 = L.fieldsPtr +
    BitVec.ofNat 64 (96 * fi) := by
    rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hDfAddr : L.fieldsPtr + dstFi * 96#64 = L.fieldsPtr + BitVec.ofNat 64 (96 * dstFi.toNat) :=
    by
    congr 1
    rw [← hdstBv, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_mul,
      Nat.mul_comm]
    simp [hdstBv]
  have hRd0 := caUnaryPre_caReads hm
  have hldSp0 : loadVal m i64 (xPtr + 8#64) = some 0#64 := caLift_reads_load_special hRd0
  have hldFi0 : loadVal m i64 xPtr = some (BitVec.ofNat 64 fi) :=
    caReads_load_field_idx (fun _ h => by cases h) hRd0
  have hldPoly0 := caCtxFullAt_load_poly (m := m) (by framecalc using hm)
  have hldArena0 := caCtxFullAt_load_arena (m := m) (by framecalc using hm)
  dsimp only [Func.wp, ca_lift_to_field, ca_lift_to_field_body]
  wp_unfold
  refine ⟨0#64, hldSp0, ?_⟩
  fbranch hbadSp _hSp; · exact absurd hbadSp (by decide)
  refine ⟨BitVec.ofNat 64 fi, hldFi0, ?_⟩
  fbranch hbadFi _hFi; · exact absurd hbadFi hNeFi
  refine ⟨L.polyPtr, hldPoly0, L.arenaPtr, hldArena0, ?_⟩
  refine wp_join_group
    (fun (xPtr', ()) m1 =>
      ∃ (ar1 : ArenaState) (R1 : Mem 64 → Prop),
        ar1.Wf ∧ ar.Extends ar1 ∧
        (CaCtxFullAt L ctx st ar1 cs ⋆ CaHdrSlot resPtr ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR)) m1 ∧
        (∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
          ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
          ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m'))
    (fun _ (xPtr', ()) m1 ⟨ar1, R1, har1, hE1, hm1, hRet⟩ => ?_)
    (fun _ hJoin => ?_)
  · -- After `if (res == x)`
    have hldFields1 := caCtxFullAt_load_fields (m := m1) (by framecalc using hm1)
    have hRd1 : CaReads st m1 xPtr' (.nf fi P) := caReadable_in_sep hm1
    have hldFi1 : loadVal m1 i64 xPtr' = some (BitVec.ofNat 64 fi) :=
      caReads_load_field_idx (fun _ h => by cases h) hRd1
    wp_unfold
    refine ⟨L.fieldsPtr, hldFields1, BitVec.ofNat 64 fi, hldFi1, L.fieldsPtr, hldFields1, ?_⟩
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆
      (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR),
      hst, by framecalc using hm1, fun m2 hm2 => ?_⟩
    unfold CaInitAt at hm2
    obtain ⟨okFi, hm3⟩ := store_cell64 (m := m2) dstFi
      (by framecalc using hm2 : (cell64 resPtr 0#64 ⋆ _) m2)
    have hldSfKind : loadVal (storeMem m2 i64 resPtr dstFi) i64
      (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) =
        some 1#64 := by
      have h :=
        caCtxFullAt_load_field_kind (m := storeMem m2 i64 resPtr dstFi) hfiLt
          (by framecalc using hm3)
      rw [hfiElem] at h; simpa [hSfAddr, caFieldKindBv] using h
    have hldDfKind : loadVal (storeMem m2 i64 resPtr dstFi) i64 (L.fieldsPtr + dstFi * 96#64) =
        some (caFieldKindBv df) := by
      have h :=
        caCtxFullAt_load_field_kind (m := storeMem m2 i64 resPtr dstFi) hdstLt
          (by framecalc using hm3)
      rw [hdstElem] at h; simpa [hDfAddr] using h
    have hDropR1 : ∀ (st' : PoolState) (A : Mem 64 → Prop) (m' : Mem 64),
        (A ⋆ (fun mR => CaReadable L st' cs mR xPtr' (.nf fi P) ∧ R1 mR)) m' → (A ⋆ R1) m' := by
      intro st' A m' h
      have h' := sep_mono (P := fun mR => CaReadable L st' cs mR xPtr' (.nf fi P) ∧ R1 mR)
        (P' := R1) (fun _ hx => hx.2)
        (by framecalc using h :
          ((fun mR => CaReadable L st' cs mR xPtr' (.nf fi P) ∧ R1 mR) ⋆ A) m')
      framecalc using h'
    wp_unfold
    refine ⟨okFi, 1#64, hldSfKind, fun h => absurd h (by decide), fun _ => ?_⟩
    refine wp_join_group (fun _ m' => m' = storeMem m2 i64 resPtr dstFi)
      (fun _ _ m' hEq => by
        subst hEq; wp_unfold
        refine ⟨1#64, hldSfKind, fun h => absurd h (by decide), fun _ => ?_⟩
        have hm3d := hDropR1 st _ (storeMem m2 i64 resPtr dstFi) (by framecalc using hm3)
        have hSl :=
          ca_lift_nf_init_to_slot (st := st) (m := storeMem m2 i64 resPtr dstFi)
            (by framecalc using hm3d)
        obtain ⟨ar2, har2, hE12, hm3'⟩ :=
          ca_lift_retire_hdr (m := storeMem m2 i64 resPtr dstFi) har1 hRet (by framecalc using hSl)
        exact (hQ 0#64 st ar2 (.rat 0) _ (Or.inl rfl)
          ⟨hst, PoolState.Extends.refl st, har2, ArenaState.Extends.trans hE1 hE12⟩).2 rfl
          (by framecalc using hm3'))
      (fun _ hSkipNf => ?_)
    wp_unfold
    refine ⟨1#64, hldSfKind, fun _ => ?_, fun h => absurd rfl h⟩
    refine ⟨caFieldKindBv df, hldDfKind, ?_⟩
    cases df with
    | qq =>
      dsimp only [caFieldKindBv]
      exact ⟨fun h => absurd h (by decide), fun _ => hSkipNf () _ rfl⟩
    | nf _ _ =>
      dsimp only [caFieldKindBv]
      exact ⟨fun h => absurd h (by decide), fun _ => hSkipNf () _ rfl⟩
    | mpoly esD idD ivD scD vpD =>
      dsimp only [caFieldKindBv]
      refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      have hdfWf := hctxWf.2.2.2.2.2.2.1 _ (List.getElem_mem hdstLt)
      rw [hdstElem] at hdfWf
      have ⟨_, hEsDBnd, hEsDLt24, _, _, _, _, _⟩ := hdfWf
      obtain ⟨hldNv, ⟨sfExtP, hldSfExtP, hldSfExt0⟩, hDfReads⟩ :=
        ca_lift_nf_field_loads (m3 := storeMem m2 i64 resPtr dstFi) hfiLt hdstLt hfiElem hdstElem
          hSfAddr hDfAddr (by framecalc using hm3)
      refine ⟨BitVec.ofNat 64 esD.length, hldNv, sfExtP, hldSfExtP, BitVec.ofNat 64 eIdx,
        hldSfExt0, ?_⟩
      -- Call `ca_field_var_pos(df, sf->ext_idxs[0])`
      refine wp_call_spec hVarPos ?_; dsimp only [vals, Arg.val]
      refine ⟨st, .mpoly esD idD ivD scD vpD, hst, fun i hi => by
        have h1 := hEsDBnd i hi
        have := hctxWf.2.1; have := hctxWf.1.2.2.2.2.1; omega, hDfReads,
        fun pos hPosLe hPosLt hPosEq => ?_⟩
      have hPosNat : (BitVec.ofNat 64 pos).toNat = pos := by
        dsimp only [CaFieldEntry.extIdxs] at hPosLe
        have hlt64 : pos < 2 ^ 64 := by omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      have hNvNat : (BitVec.ofNat 64 esD.length).toNat = esD.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      wp_unfold; fbranch hPosGe hPosLtBv
      · -- pos >= nv -> return 0!
        have hm3d := hDropR1 st _ (storeMem m2 i64 resPtr dstFi) (by framecalc using hm3)
        have hSl :=
          ca_lift_nf_init_to_slot (st := st) (m := storeMem m2 i64 resPtr dstFi)
            (by framecalc using hm3d)
        obtain ⟨ar2, har2, hE12, hm3'⟩ :=
          ca_lift_retire_hdr (m := storeMem m2 i64 resPtr dstFi) har1 hRet (by framecalc using hSl)
        exact (hQ 0#64 st ar2 (.rat 0) _ (Or.inl rfl)
          ⟨hst, PoolState.Extends.refl st, har2, ArenaState.Extends.trans hE1 hE12⟩).2 rfl
          (by framecalc using hm3')
      · -- pos < nv! Allocate `zp` (24 bytes) from `arena`!
        have hPosLtNat : pos < esD.length := by rw [hPosNat, hNvNat] at hPosLtBv; exact hPosLtBv
        have hPosExt : esD[pos]? = some eIdx := by
          have h1 := hPosLt hPosLtNat
          have heLt : eIdx < 2 ^ 64 := by
            obtain ⟨_, _, _, hExtSome, _⟩ := hsfWf.2
            have heLtE : eIdx < cs.exts.length := by
              cases h : decide (eIdx < cs.exts.length)
              · rw [List.getElem?_eq_none (by simp at h; omega)] at hExtSome; cases hExtSome
              · simpa using h
            have := hctxWf.2.1; have := hctxWf.1.2.2.2.2.1; omega
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt heLt] at h1
        obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena
          (by framecalc using hm3 : (CaCtxFullAt L ctx st ar1 cs ⋆ _)
            (storeMem m2 i64 resPtr dstFi))
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨ar1, FA ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
          BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
          cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
          cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
          cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
          cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
          cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64 ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR),
          har1, by framecalc using hSpA, fun zp m4 hRes => ?_⟩
        rcases hRes with ⟨hNull, hm4⟩ | ⟨_, hNonNull, _, har2, hE12, hm4⟩
        · -- zp == NULL -> return 0!
          have hm4C := hReA ar1 _ m4 (by framecalc using hm4)
          have hm4d := hDropR1 st _ m4 (by framecalc using hm4C)
          have hSl := ca_lift_nf_init_to_slot (st := st) (m := m4) (by framecalc using hm4d)
          obtain ⟨ar2, har2, hE12, hm4'⟩ :=
            ca_lift_retire_hdr (m := m4) har1 hRet (by framecalc using hSl)
          wp_unfold; fbranch _h0 hbad0
          · exact (hQ 0#64 st ar2 (.rat 0) m4 (Or.inl rfl)
              ⟨hst, PoolState.Extends.refl st, har2, ArenaState.Extends.trans hE1 hE12⟩).2 rfl
              (by framecalc using hm4')
          · exact absurd hNull hbad0
        -- zp != NULL! Fill zp->{coeffs, length, alloc} from x->nf, then call
        -- ca_mpoly_from_fmpz_poly_var!
        ·
          have hal24 :
            ((if BitVec.toNat (24 : BitVec 64) = 0 then 8 else BitVec.toNat (24 : BitVec 64)) + 7) /
              8 * 8 = 24 := by decide
          rw [hal24] at har2 hE12 hm4
          obtain ⟨csP, denP, cPP, hsP, tailP, dN0, hDenPPos, hZNormP, hNilP, hGcdP, hEqP,
            hldXc4, okZ0m, hldXl5a, okZ1m, hldXa5b, okZ2m, hPreFromZ⟩ :=
            ca_lift_nf_zp_prep (m4 := m4) (FA := FA) (resPtr := resPtr) (xPtr' := xPtr')
              (zp := zp) (fi := fi) (P := P) (R1 := R1) hReA (by framecalc using hm4)
          wp_unfold; fbranch hbad0 _hNz; · exact absurd hbad0 hNonNull
          refine ⟨cPP, hldXc4, okZ0m, BitVec.ofNat 64 csP.length, hldXl5a, okZ1m,
            BitVec.ofNat 64 (hsP.length + tailP.length), hldXa5b, okZ2m, ?_⟩
          refine wp_call_spec hFromZPoly ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st, ar1.bump 24, cs, 0, csP, dN0,
            cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
            BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
            cell64 (resPtr + 104#64) 0#64 ⋆ cell64 (resPtr + 112#64) 0#64 ⋆
            cell64 (resPtr + 120#64) 0#64 ⋆ cell64 (resPtr + 128#64) 0#64 ⋆
            cell64 (resPtr + 136#64) 0#64 ⋆
            cell64 zp cPP ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csP.length) ⋆
            cell64 (zp + 16#64) (BitVec.ofNat 64 (hsP.length + tailP.length)) ⋆
            (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR),
            hst, har2, by omega, by omega, hPreFromZ,
            fun rc1 ar3 dN' num1 m6 _ har3 hE23 _ =>
              ⟨fun _ hN1v hN1Eval _ hm6 => ?_, fun _ hm6 => ?_⟩⟩
          -- `ca_mpoly_from_fmpz_poly_var` succeeded! Retire `zp` (24 bytes), set `res->mq.den.nvars
          -- = nv`,
          ·
            -- `fit_length(&res->mq.den, 1)`, write `coeffs[0] = x->nf.den`, zero `exps[0..nv-1]`,
            -- `length = 1`, `canonicalise`!
            obtain ⟨mN1, mRN1, hEqN1, hdN1, ⟨hNum1At, _⟩, hRN1⟩ := sep_iff.mp
              (by framecalc using hm6 : (WithDom (FmpzMpolyAt st (resPtr + 64#64) num1) dN' ⋆ _) m6)
            have hm6u := sep_iff.mpr ⟨mN1, mRN1, hEqN1, hdN1, hNum1At, hRN1⟩
            rw [caCtxCoreAt_00_eq_full] at hm6u
            have hm6z := ca_lift_cells3_to_region24 (p := zp) (m := m6) (by framecalc using hm6u)
            obtain ⟨ar4, har4, hE34, hm6r⟩ :=
              caCtxFullAt_retire_region (n := 24) (m := m6) har3 (by omega)
              (by framecalc using hm6z)
            obtain ⟨okNvD, hm7⟩ := store_cell64 (m := m6) (BitVec.ofNat 64 esD.length)
              (by framecalc using hm6r : (cell64 (resPtr + 136#64) 0#64 ⋆ _) m6)
            obtain ⟨FA7, hSpA7, hReA7⟩ := caCtxFullAt_split_arena
              (by framecalc using hm7 : (CaCtxFullAt L ctx st ar4 cs ⋆ _)
                (storeMem m6 i64 (resPtr + 136#64) (BitVec.ofNat 64 esD.length)))
            obtain ⟨dD0, hDenInit⟩ := ca_lift_mpoly_init_withDom (p := resPtr + 104#64)
              (nv := esD.length)
              (m := storeMem m6 i64 (resPtr + 136#64) (BitVec.ofNat 64 esD.length))
              (by framecalc using hSpA7)
            wp_unfold; fbranch hbad0 _hNz; · exact absurd hbad0 (by decide)
            refine ⟨okNvD, ?_⟩
            refine wp_call_spec hMFit ?_; dsimp only [vals, Arg.val]
            refine ⟨ar4, esD.length, dD0,
              FA7 ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
              BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
              FmpzMpolyAt st (resPtr + 64#64) num1 ⋆
              (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR),
              har4, hEsDLt24, by framecalc using hDenInit,
              fun rc2 ar5 dD' cDP eDP alD csD esD' m8 _ har5 hE45 _ =>
                ⟨fun _ hAlD1 hAlDLt hCsD hEsD hm8 => ?_, fun _ hm8 => ?_⟩⟩
            · -- fit_length(&res->mq.den, 1) succeeded!
              obtain ⟨mD1, mRD1, hEqD1, hdD1, ⟨hDCells, _⟩, hRD1⟩ := sep_iff.mp
                (by framecalc using hm8 : (WithDom _ dD' ⋆ _) m8)
              have hm8u := sep_iff.mpr ⟨mD1, mRD1, hEqD1, hdD1, hDCells, hRD1⟩
              have hm8C := hReA7 ar5 (cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
                BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
                FmpzMpolyAt st (resPtr + 64#64) num1 ⋆
                cell64 (resPtr + 104#64) cDP ⋆ cell64 (resPtr + 112#64) eDP ⋆
                cell64 (resPtr + 120#64) 0#64 ⋆ cell64 (resPtr + 128#64) (BitVec.ofNat 64 alD) ⋆
                cell64 (resPtr + 136#64) (BitVec.ofNat 64 esD.length) ⋆
                array64 cDP csD ⋆ array (t := i32) eDP esD' ⋆
                (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR)) m8
                  (by framecalc using hm8u)
              wp_unfold; fbranch hbad0 _hNz; · exact absurd hbad0 (by decide)
              have hAlD1' : 1 ≤ alD := by simpa using hAlD1
              rcases csD with _ | ⟨wD0, cTD⟩; · simp at hCsD; omega
              simp only [array64] at hm8C
              -- Read `x->nf.den` from `CaReadable` in `hm8C`!
              have hRd8 : CaReads st m8 xPtr' (.nf fi P) :=
                caReadable_in_sep (by framecalc using hm8C :
                  (CaCtxFullAt L ctx st ar5 cs ⋆ _ ⋆
                    (fun mR => CaReadable L st cs mR xPtr' (.nf fi P) ∧ R1 mR)) m8)
              obtain ⟨_, _, _, mSub8, hSub8, cs8, den8, hDen8Pos, hZNorm8, hNil8, hGcd8, hEq8,
                _, hd8, _, _, _, _, _, _, hDenH8, hC8⟩ := hRd8
              have hldXd8 : loadVal m8 i64 (xPtr' + 40#64) = some hd8 := by
                rw [show xPtr' + 40#64 = xPtr' + 32#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
                exact loadVal_of_memSub hSub8 (loadVal_cell64 (by framecalc using hC8))
              have hDenEq : den8 = denP :=
                (qPolyOfZPoly_unique hDen8Pos hDenPPos hZNorm8 hZNormP hNil8 hNilP hGcd8 hGcdP
                  (hEq8.symm.trans hEqP)).2
              have hldCDP : loadVal m8 i64 (resPtr + 104#64) = some cDP :=
                loadVal_cell64 (by framecalc using hm8C)
              obtain ⟨okCD, hm9⟩ :=
                store_cell64 (m := m8) hd8 (by framecalc using hm8C : (cell64 cDP wD0 ⋆ _) m8)
              have hm9d := hDropR1 st _ (storeMem m8 i64 cDP hd8) (by framecalc using hm9)
              have hC0D : cDP + (0 : BitVec 64) * 8 = cDP := by simp
              refine ⟨cDP, hldCDP, hd8, hldXd8, by simpa [hC0D] using okCD, ?_⟩
              rw [hC0D]
              -- Loop `while (v < nv)` zeroing `res->mq.den.exps[v]`
              refine wp_loop_vars1 (t1 := i64) (μ := fun (vv : BitVec 64) => esD.length - vv.toNat)
                (Inv := fun (vv : BitVec 64) mv =>
                  ∃ (hvLe : vv.toNat ≤ esD.length) (esD'' : List (BitVec 32))
                    (hLD : esD''.length = alD * esD.length),
                    (∀ k (hk : k < vv.toNat), esD''[k]'(by
                      have : esD.length ≤ alD * esD.length :=
                        Nat.le_mul_of_pos_left _ (by omega); omega) = 0#32) ∧
                    (CaCtxFullAt L ctx st ar5 cs ⋆ cell64 resPtr dstFi ⋆
                      cell64 (resPtr + 8#64) 0#64 ⋆
                     BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
                     FmpzMpolyAt st (resPtr + 64#64) num1 ⋆
                     cell64 (resPtr + 104#64) cDP ⋆ cell64 (resPtr + 112#64) eDP ⋆
                     cell64 (resPtr + 120#64) 0#64 ⋆
                       cell64 (resPtr + 128#64) (BitVec.ofNat 64 alD) ⋆
                     cell64 (resPtr + 136#64) (BitVec.ofNat 64 esD.length) ⋆
                     cell64 cDP hd8 ⋆ array64 (cDP + 8#64) cTD ⋆ array (t := i32) eDP esD'' ⋆
                       R1) mv)
                (fun J vv mv hBack ⟨hvLe, esD'', hLD, hZD, hmv⟩ => by
                  wp_unfold; fbranch hvlt hvge
                  · rw [hNvNat] at hvlt
                    have hv1 : (vv + 1#64).toNat = vv.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                    have hvvBv : BitVec.ofNat 64 vv.toNat = vv :=
                      by apply BitVec.eq_of_toNat_eq; simp
                    have hEDLt : vv.toNat < esD''.length := by
                      have : esD.length ≤ alD * esD.length :=
                        Nat.le_mul_of_pos_left _ (by omega); omega
                    have hldED : loadVal mv i64 (resPtr + 112#64) = some eDP :=
                      loadVal_cell64 (by framecalc using hmv)
                    obtain ⟨okED, hmv1⟩ := ca_lift_zero_u32_loop_step (m := mv) hEDLt
                      (by framecalc using hmv : (array (t := i32) eDP esD'' ⋆ _) mv)
                    rw [hvvBv] at okED hmv1
                    refine ⟨eDP, hldED, okED, ?_⟩
                    exact hBack (vv + 1#64) _
                      (by rw [hv1]; exact Nat.sub_lt_sub_left hvlt (Nat.lt_succ_self _))
                      ⟨by rw [hv1]; exact hvlt, esD''.set vv.toNat 0#32, by simp [hLD],
                       fun k hk => by
                         by_cases hkv : k = vv.toNat
                         · subst hkv; simp [List.getElem_set_self]
                         · rw [List.getElem_set_ne (Ne.symm hkv)]
                           exact hZD k (by
                             rw [hv1] at hk
                             exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkv),
                       by framecalc using hmv1⟩
                  · rw [hNvNat] at hvge
                    have hE15 : ar.Extends ar5 :=
                      ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE12
                        (ArenaState.Extends.trans hE23 (ArenaState.Extends.trans hE34 hE45)))
                    let denD : FmpzMpoly :=
                      ⟨esD.length, [⟨(den8 : Int), List.replicate esD.length 0⟩]⟩
                    obtain ⟨okLD, hldPolyV, hldPoolV, hScD, FP0, hScDDen, hldScD, hSpPool,
                      hMonoPool, hRePool⟩ := ca_lift_nf_rescale_setup hdstLt hdstElem hDfAddr
                        hDen8Pos hAlD1' (by omega) (by simp at hCsD; omega) hLD
                        (fun k hk => hZD k (by omega)) hDenH8 hmv
                    refine ⟨okLD, L.polyPtr, hldPolyV, L.poolPtr, hldPoolV, hScD, hldScD, ?_⟩
                    refine wp_call_spec hRescale ?_; dsimp only [vals, Arg.val]
                    refine ⟨st, num1, denD, 1, scD,
                      FP0 st ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
                      BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1,
                      hst, by omega, by dsimp only [denD]; omega, by simp [denD],
                      by decide, caFieldEntry_mpoly_scale_pos hdfWf,
                      BigInt.Denotes.one st, hScDDen, by framecalc using hSpPool,
                      fun rcR st1 num2 den2 D mR _ hStepR =>
                        ⟨fun _ hN2v hD2v hD2Ne hRescEv hmR => ?_, fun _ hmR => ?_⟩⟩
                    · -- Rescale succeeded! Repack CaCtxFullAt and call canonicalise!
                      wp_unfold; fbranch hbadR _hNzR; · exact absurd hbadR (by decide)
                      obtain ⟨hldPolyR, FP, hRaw, hMonoP, hReP⟩ :=
                        ca_lift_nf_rescale_ok_to_raw (mR := mR) hStepR.2 (hN2v.trans hD2v.symm)
                          hD2Ne hMonoPool hRePool (by framecalc using hmR)
                      refine ⟨L.polyPtr, hldPolyR, ?_⟩
                      refine wp_call_spec hMqCanon ?_; dsimp only [vals, Arg.val]
                      refine ⟨L.poolPtr, L.arenaPtr, st1, ar5, ⟨num2, den2⟩,
                        FP st1 ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
                        BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
                        R1, hStepR.1, har5, by framecalc using hRaw,
                        fun rcC st2 ar6 Xc m9 _ hStep2 =>
                          ⟨fun _ hCNv hCDv hCDiv _ hm9 => ?_, fun _ hm9 => ?_⟩⟩
                      · obtain ⟨ar7, har7, hE67, hXcCan, hXcNumU, hXcDenU, hm9'⟩ :=
                          ca_lift_nf_canon_ok_pack (m9 := m9) (FP := FP) hdstBv hStep2.2.1
                            hStep2.2.2.1 hMonoP hReP hRet (by framecalc using hm9)
                        have ⟨hDenOk, hPoleOk⟩ := ca_lift_nf_canon_ok_den hsf hdf hsfWf hdfWf
                          hPosExt hPosNat hDenPPos hDen8Pos hDenEq hEqP hN1Eval hRescEv hCDiv
                        exact (hQ 1#64 st2 ar7 (.mpolyQ dstFi.toNat Xc.num Xc.den) m9 (Or.inr rfl)
                          ⟨hStep2.1, PoolState.Extends.trans hStepR.2 hStep2.2.1, har7,
                           ArenaState.Extends.trans hE15
                             (ArenaState.Extends.trans hStep2.2.2.2 hE67)⟩).1 rfl
                          ⟨esD, idD, ivD, scD, vpD, hdf, by dsimp only at hCNv; omega,
                           by dsimp only at hCDv; omega, hXcCan, hXcNumU, hXcDenU⟩
                          (fun _ => ⟨(fun _ h => by cases h), rfl⟩)
                          (fun _ hSc => by simp [caFieldScale, caElemFieldIdx, hdf, hSc])
                          hDenOk hPoleOk (by framecalc using hm9')
                      · obtain ⟨ar7, har7, hE67, hm9'⟩ := ca_lift_nf_canon_fail_retire (m9 := m9)
                          (FP := FP) hStep2.2.1 hStep2.2.2.1 hMonoP hReP hRet
                          (by framecalc using hm9)
                        exact (hQ 0#64 st2 ar7 (.rat 0) m9 (Or.inl rfl)
                          ⟨hStep2.1, PoolState.Extends.trans hStepR.2 hStep2.2.1, har7,
                           ArenaState.Extends.trans hE15
                             (ArenaState.Extends.trans hStep2.2.2.2 hE67)⟩).2 rfl hm9'
                    · wp_unfold; fbranch _h0R hbad0R
                      · obtain ⟨ar6, har6, hE56, hmR'⟩ := ca_lift_nf_rescale_fail_retire (mR := mR)
                          (FP := FP0) hStepR.2 har5 hMonoPool hRePool hRet (by framecalc using hmR)
                        exact (hQ 0#64 st1 ar6 (.rat 0) mR (Or.inl rfl)
                          ⟨hStepR.1, hStepR.2, har6, ArenaState.Extends.trans hE15 hE56⟩).2 rfl hmR'
                      · exact absurd rfl hbad0R)
                (fun J hJ => by wp_unfold; exact hJ 0#64 _ ⟨Nat.zero_le _, esD', hEsD,
                  fun _ h => absurd h (Nat.not_lt_zero _), by framecalc using hm9d⟩)
            · -- fit_length(&res->mq.den, 1) failed!
              obtain ⟨ar6, har6, hE56, hm8'⟩ := ca_lift_nf_den_fit_fail (m8 := m8) (FA7 := FA7)
                (resPtr := resPtr) (xPtr' := xPtr') (fi := fi) (P := P) (num1 := num1)
                har5 (by omega) hEsDLt24 hReA7 hRet (by framecalc using hm8)
              wp_unfold; fbranch _h0 hbad0
              · exact (hQ 0#64 st ar6 (.rat 0) m8 (Or.inl rfl)
                  ⟨hst, PoolState.Extends.refl st, har6,
                   ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE12
                     (ArenaState.Extends.trans hE23 (ArenaState.Extends.trans hE34
                       (ArenaState.Extends.trans hE45 hE56))))⟩).2 rfl
                  (by framecalc using hm8')
              · exact absurd rfl hbad0
          · -- `ca_mpoly_from_fmpz_poly_var` failed! Retire `zp` (24 bytes) & return 0!
            obtain ⟨ar5, har5, hE35, hm6'⟩ := ca_lift_nf_fromZ_fail_retire (m6 := m6)
              (resPtr := resPtr) (xPtr' := xPtr') (zp := zp) (fi := fi) (P := P) har3 hRet
              (by framecalc using hm6)
            wp_unfold; fbranch _h0 hbad0
            · exact (hQ 0#64 st ar5 (.rat 0) m6 (Or.inl rfl)
                ⟨hst, PoolState.Extends.refl st, har5,
                 ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE12
                   (ArenaState.Extends.trans hE23 hE35))⟩).2 rfl hm6'
            · exact absurd rfl hbad0
  · exact ca_lift_exec_alias_wp (x := .nf fi P) hCopy hAlloc hInit hst har
      ⟨hfiLt, ⟨eIdx, minp, hsf⟩, hPNorm⟩ hm
      (fun ar' m' har' hE hm' => (hQ 0#64 st ar' (.rat 0) m' (Or.inl rfl)
        ⟨hst, PoolState.Extends.refl st, har', hE⟩).2 rfl hm') hJoin

end

end LeanQbe.T.Examples.Flint.Proofs
