/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.CaFull
import LeanQbe.T.Examples.Flint.Proofs.CaMath
import Init.Omega

/-!
# Kronecker Substitution & Non-Vanishing Helpers (`Flint/Proofs/CaFieldMpolyHelpers.lean`)

Pure algebra helpers factored out of `CaFieldMpoly.lean` to keep every file `< 2,500` LOC.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Ref

public section

theorem caFieldMpoly_nodup_getElem_inj {α : Type _} {l : List α} (hnd : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  have hp := List.pairwise_iff_getElem.mp hnd
  by_cases hlt : i < j
  · exact absurd heq (hp i j hi hj hlt)
  · by_cases hgt : j < i
    · exact absurd heq.symm (hp j i hj hi hgt)
    · omega

private def kroneckerCode (D : Nat) : List Nat → Nat
  | [] => 0
  | e :: es => e * D ^ es.length + kroneckerCode D es

private theorem kroneckerCode_lt {D : Nat} (hD : 0 < D) :
    ∀ es : List Nat, (∀ e ∈ es, e < D) → kroneckerCode D es < D ^ es.length
  | [], _ => by simp [kroneckerCode]
  | e :: es, h => by
    have he : e < D := h e List.mem_cons_self
    have ih := kroneckerCode_lt hD es (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hpow : D ^ (e :: es).length = D * D ^ es.length := by
      simp [Nat.pow_succ, Nat.mul_comm]
    dsimp only [kroneckerCode]; rw [hpow]
    have h1 : (e + 1) * D ^ es.length ≤ D * D ^ es.length := Nat.mul_le_mul_right _ he
    rw [Nat.add_mul, Nat.one_mul] at h1; omega

private theorem kroneckerCode_lt_of_expCmp {D : Nat} (hD : 0 < D) :
    ∀ a b : List Nat, a.length = b.length → (∀ e ∈ a, e < D) → (∀ e ∈ b, e < D) →
      mpolyExpCmp a b = .gt → kroneckerCode D b < kroneckerCode D a
  | [], [], _, _, _, h => by simp [mpolyExpCmp] at h
  | x :: xs, y :: ys, hlen, ha, hb, h => by
    have hlen' : xs.length = ys.length := by simpa using hlen
    have hx : x < D := ha x List.mem_cons_self
    have hy : y < D := hb y List.mem_cons_self
    have hxs : ∀ e ∈ xs, e < D := fun e he => ha e (List.mem_cons_of_mem _ he)
    have hys : ∀ e ∈ ys, e < D := fun e he => hb e (List.mem_cons_of_mem _ he)
    dsimp only [kroneckerCode]; rw [hlen']
    unfold mpolyExpCmp at h
    split at h
    · cases h
    · split at h
      · have hlt := kroneckerCode_lt hD ys hys
        rename_i _ hgt
        have hstep : (y + 1) * D ^ ys.length ≤ x * D ^ ys.length := Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul] at hstep; omega
      · have hxy : x = y := by omega
        have ih := kroneckerCode_lt_of_expCmp hD xs ys hlen' hxs hys h
        rw [hxy]; omega

private theorem caComplexPow_ofRat_nat (n : Nat) (e : Nat) :
    caComplexPow (CReal.ofRat (n : Rat), 0) e = (CReal.ofRat ((n ^ e : Nat) : Rat), 0) := by
  induction e with
  | zero => simp [caComplexPow, CReal.ofRat_one]
  | succ k ih =>
    simp only [caComplexPow, ih, CComplex.cMul, CReal.mul_zero, CReal.zero_mul, CReal.sub_zero,
      CReal.add_zero, ← CReal.ofRat_mul, Nat.pow_succ, Rat.natCast_mul]

private theorem evalMonomialCAux_kronecker (B D : Nat) :
    ∀ (nv idx : Nat) (es : List Nat), idx + es.length = nv →
      evalMonomialCAux (fun k => (CReal.ofRat ((B ^ D ^ (nv - 1 - k) : Nat) : Rat), 0)) idx es =
        (CReal.ofRat ((B ^ kroneckerCode D es : Nat) : Rat), 0)
  | _, _, [], _ => by simp [evalMonomialCAux, kroneckerCode, CReal.ofRat_one]
  | nv, idx, e :: es, hlen => by
    have hsub : nv - 1 - idx = es.length := by simp at hlen; omega
    have ih := evalMonomialCAux_kronecker B D nv (idx + 1) es (by simp at hlen; omega)
    simp only [evalMonomialCAux, ih, hsub, caComplexPow_ofRat_nat, CComplex.cMul, CReal.mul_zero,
      CReal.zero_mul, CReal.sub_zero, CReal.add_zero, ← CReal.ofRat_mul, kroneckerCode,
      ← Nat.pow_mul, Nat.mul_comm (D ^ es.length) e]
    rw [← Rat.natCast_mul, ← Nat.pow_add]

private theorem evalMpolyC_foldl_kronecker (B D nv : Nat) (ts : List MpolyTerm)
    (hLen : ∀ t ∈ ts, t.exp.length = nv) (acc : Int) :
    ts.foldl (fun a t => CComplex.cAdd a (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
      (evalMonomialCAux (fun k => (CReal.ofRat ((B ^ D ^ (nv - 1 - k) : Nat) : Rat), 0))
        0 t.exp))) (CReal.ofRat (acc : Rat), 0) =
    (CReal.ofRat ((ts.foldl (fun a t => a + t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int))
      acc : Int) : Rat), 0) := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t rest ih =>
    have ht := hLen t List.mem_cons_self
    have hm := evalMonomialCAux_kronecker B D nv 0 t.exp (by omega)
    rw [List.foldl_cons, List.foldl_cons]
    have hstep : CComplex.cAdd (CReal.ofRat (acc : Rat), 0)
        (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (evalMonomialCAux (fun k => (CReal.ofRat ((B ^ D ^ (nv - 1 - k) : Nat) : Rat), 0))
            0 t.exp)) =
        (CReal.ofRat ((acc + t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int) : Int) : Rat),
          0) := by
      rw [hm]
      simp only [CComplex.cMul, CComplex.cAdd, CReal.mul_zero, CReal.zero_mul, CReal.sub_zero,
        CReal.add_zero, ← CReal.ofRat_mul, ← CReal.ofRat_add]
      congr 2; simp [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast]
    rw [hstep]
    exact ih (fun u hu => hLen u (List.mem_cons_of_mem _ hu)) _

private theorem kronecker_tail_bound {B D K : Nat} (hB : 1 ≤ B) (ts : List MpolyTerm)
    (hLt : ∀ t ∈ ts, kroneckerCode D t.exp < K) (acc : Int) :
    (ts.foldl (fun a t => a + t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int)) acc).natAbs ≤
      acc.natAbs + (ts.foldl (fun s t => s + t.coeff.natAbs) 0) * B ^ (K - 1) := by
  induction ts generalizing acc with
  | nil => simp
  | cons t rest ih =>
    have h1 := ih (fun u hu => hLt u (List.mem_cons_of_mem _ hu))
      (acc + t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int))
    have htk : kroneckerCode D t.exp ≤ K - 1 := by
      have := hLt t List.mem_cons_self; omega
    have hpow : B ^ kroneckerCode D t.exp ≤ B ^ (K - 1) := Nat.pow_le_pow_right hB htk
    have habs : (acc + t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int)).natAbs ≤
        acc.natAbs + t.coeff.natAbs * B ^ (K - 1) := by
      have htri := Int.natAbs_add_le acc (t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int))
      rw [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have := Nat.mul_le_mul_left t.coeff.natAbs hpow; omega
    have hfold : ∀ (l : List MpolyTerm) (s : Nat),
        l.foldl (fun a u => a + u.coeff.natAbs) s =
          s + l.foldl (fun a u => a + u.coeff.natAbs) 0 := by
      intro l; induction l with
      | nil => intro s; simp
      | cons x xs ihx =>
        intro s; simp only [List.foldl_cons, Nat.zero_add]
        rw [ihx (s + x.coeff.natAbs), ihx x.coeff.natAbs]; omega
    simp only [List.foldl_cons, Nat.zero_add]
    rw [hfold rest t.coeff.natAbs, Nat.add_mul]; omega

private theorem kroneckerCode_sorted_tail_lt {D nv : Nat} (hD : 0 < D) :
    ∀ (t0 : MpolyTerm) (ts : List MpolyTerm), mpolyTermsSorted (t0 :: ts) →
      (∀ t ∈ t0 :: ts, t.exp.length = nv ∧ ∀ e ∈ t.exp, e < D) →
      ∀ t ∈ ts, kroneckerCode D t.exp < kroneckerCode D t0.exp
  | _, [], _, _, _, h => by cases h
  | t0, t1 :: rest, hs, hall, t, ht => by
    have h0 := hall t0 List.mem_cons_self
    have h1 := hall t1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hlt01 : kroneckerCode D t1.exp < kroneckerCode D t0.exp :=
      kroneckerCode_lt_of_expCmp hD t0.exp t1.exp (h0.1.trans h1.1.symm) h0.2 h1.2 hs.1
    simp only [List.mem_cons] at ht
    rcases ht with rfl | hrest
    · exact hlt01
    · have ih := kroneckerCode_sorted_tail_lt hD t1 rest hs.2
        (fun u hu => hall u (List.mem_cons_of_mem _ hu)) t hrest
      omega

theorem caFieldMpoly_evalMpolyC_ne_zero_of_canonical {P : FmpzMpoly}
    (hCan : mpolyIsCanonical P) (hne : P.terms ≠ []) :
    ∃ v : Nat → CComplex, evalMpolyC P v ≠ (0, 0) := by
  cases hts : P.terms with
  | nil => exact absurd hts hne
  | cons t0 rest =>
    let D := 1 + (t0 :: rest).foldl (fun m t => max m (t.exp.foldl max 0)) 0
    have hDpos : 0 < D := by omega
    have hfoldMax : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
      intro l; induction l with
      | nil => intro a; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
      | cons x xs ih =>
        intro a; have ⟨h1, h2⟩ := ih (max a x)
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hxs
        · exact Nat.le_trans (Nat.le_max_right _ _) h1
        · exact h2 y hxs
    have htermsMax : ∀ (l : List MpolyTerm) (a : Nat),
        a ≤ l.foldl (fun m t => max m (t.exp.foldl max 0)) a ∧
        ∀ t ∈ l, ∀ e ∈ t.exp, e ≤ l.foldl (fun m t => max m (t.exp.foldl max 0)) a := by
      intro l; induction l with
      | nil => intro a; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
      | cons x xs ih =>
        intro a; have ⟨h1, h2⟩ := ih (max a (x.exp.foldl max 0))
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun t ht e he => ?_⟩
        rcases List.mem_cons.mp ht with rfl | hxs
        · exact Nat.le_trans ((hfoldMax t.exp 0).2 e he) (Nat.le_trans (Nat.le_max_right _ _) h1)
        · exact h2 t hxs e he
    have hAllLt : ∀ t ∈ (t0 :: rest), ∀ e ∈ t.exp, e < D := fun t ht e he => by
      have := (htermsMax (t0 :: rest) 0).2 t ht e he; omega
    let S := rest.foldl (fun s t => s + t.coeff.natAbs) 0
    let B := S + 1
    have hB1 : 1 ≤ B := by omega
    let v : Nat → CComplex :=
      fun k => (CReal.ofRat ((B ^ D ^ (P.nvars - 1 - k) : Nat) : Rat), 0)
    refine ⟨v, fun hev => ?_⟩
    have hev' := evalMpolyC_foldl_kronecker B D P.nvars P.terms
      (fun t ht => (hCan.1 t ht).2) 0
    change evalMpolyC P v = _ at hev'
    rw [hev] at hev'
    have hrat0 : ((P.terms.foldl
        (fun a t => a + t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int))
        0 : Int) : Rat) = 0 := by
      have hEq : CReal.ofRat ((P.terms.foldl
          (fun a t => a + t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int)) 0 : Int) : Rat) =
          CReal.ofRat 0 := congrArg Prod.fst hev'.symm
      have hle1 := (CReal.ofRat_le_iff _ 0).mp (by rw [hEq]; exact CReal.le_refl _)
      have hle2 := (CReal.ofRat_le_iff 0 ((P.terms.foldl
          (fun a t => a + t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int)) 0 : Int) : Rat)).mp
        (by rw [hEq]; exact CReal.le_refl _)
      exact Rat.le_antisymm hle1 hle2
    have hint0 : P.terms.foldl
        (fun a t => a + t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int)) 0 = 0 := by
      have := congrArg Rat.num hrat0; simpa using this
    rw [hts, List.foldl_cons, Int.zero_add] at hint0
    have hLeadNz : t0.coeff ≠ 0 := (hCan.1 t0 (hts ▸ List.mem_cons_self)).1
    have hLeadPos : 1 ≤ t0.coeff.natAbs := Int.natAbs_pos.mpr hLeadNz
    have hSort : mpolyTermsSorted (t0 :: rest) := hts ▸ hCan.2
    have hTailLt : ∀ t ∈ rest, kroneckerCode D t.exp < kroneckerCode D t0.exp :=
      kroneckerCode_sorted_tail_lt hDpos t0 rest hSort
        (fun t ht => ⟨(hCan.1 t (hts ▸ ht)).2, hAllLt t ht⟩)
    have hAddShift : ∀ (l : List MpolyTerm) (a : Int),
        l.foldl (fun x t => x + t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int)) a =
          a + l.foldl (fun x t => x + t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int)) 0 := by
      intro l; induction l with
      | nil => intro a; simp
      | cons x xs ih =>
        intro a; rw [List.foldl_cons, List.foldl_cons, Int.zero_add]
        rw [ih (a + x.coeff * ((B ^ kroneckerCode D x.exp : Nat) : Int)),
            ih (x.coeff * ((B ^ kroneckerCode D x.exp : Nat) : Int))]; omega
    rw [hAddShift] at hint0
    have hAbsEq : (t0.coeff * ((B ^ kroneckerCode D t0.exp : Nat) : Int)).natAbs =
        (rest.foldl (fun x t => x + t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int))
          0).natAbs := by
      have : t0.coeff * ((B ^ kroneckerCode D t0.exp : Nat) : Int) =
          -(rest.foldl (fun x t => x + t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int)) 0) :=
        by omega
      rw [this, Int.natAbs_neg]
    have hBnd := kronecker_tail_bound (B := B) (D := D) (K := kroneckerCode D t0.exp) hB1 rest
      hTailLt 0
    simp only [Int.natAbs_zero, Nat.zero_add] at hBnd
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hAbsEq
    cases hK0 : kroneckerCode D t0.exp with
    | zero =>
      cases rest with
      | nil =>
        simp [hK0] at hAbsEq; omega
      | cons t1 _ =>
        have := hTailLt t1 List.mem_cons_self; omega
    | succ k' =>
      have hPowSplit : B ^ (k' + 1) = B * B ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hK0, Nat.add_sub_cancel] at hBnd
      rw [hK0, hPowSplit] at hAbsEq
      have hGe1 : B * B ^ k' ≤ t0.coeff.natAbs * (B * B ^ k') :=
        Nat.le_mul_of_pos_left _ hLeadPos
      have hPowPos : 0 < B ^ k' := Nat.pow_pos (by omega : 0 < B)
      have hStrict : S * B ^ k' < B * B ^ k' :=
        Nat.mul_lt_mul_of_pos_right (by omega : S < B) hPowPos
      change (rest.foldl (fun a t => a + t.coeff * ((B ^ kroneckerCode D t.exp : Nat) : Int))
        0).natAbs ≤ S * B ^ k' at hBnd
      omega

end

end LeanQbe.T.Examples.Flint.Proofs
