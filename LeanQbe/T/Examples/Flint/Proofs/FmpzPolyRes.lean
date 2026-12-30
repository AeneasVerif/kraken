/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyResMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMulInf
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyDiv
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyGcd
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyGcdMainHelpers
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Join
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Proof for FLINT `fmpz_poly_resultant` (`Flint/Proofs/FmpzPolyRes.lean`)

`Γ`-parametric WP soundness (`<= std3`, `0` `sorry`) for function `31` (`fmpz_poly_resultant`,
Cohen Algorithm 3.3.7 subresultant PRS resultant) via `subresultant_step_inv` and
`qRes_eq_zPolyResultant` from `FmpzPolyResMath.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

/-! ## 0. Zero-Bloat Local Arithmetic, Separation, & Direct WP Helpers -/

private theorem res_lt64_of_58 {n : Nat} (h : n < 2 ^ 58) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem res_lt64_of_le_58 {n m : Nat} (hle : n ≤ m) (hm : m < 2 ^ 58) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt hle (res_lt64_of_58 hm)

private theorem res_bv64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem res_bv64_sub1_toNat {x : BitVec 64} (h1 : 1 ≤ x.toNat) :
    (x - 1).toNat = x.toNat - 1 := by
  have hle : (1 : BitVec 64).toNat ≤ x.toNat := h1
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]; rfl

private theorem res_bv64_ofNat_sub1_toNat {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n - 1).toNat = n - 1 := by
  have h := res_bv64_ofNat_toNat hlt
  have hle : (1 : BitVec 64).toNat ≤ (BitVec.ofNat 64 n).toNat := by rw [h]; exact h1
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), h]; rfl

private theorem res_bv64_sub_deg_toNat {u v : Nat} (h1 : 1 ≤ v) (hvu : v ≤ u) (hu : u < 2 ^ 64) :
    ((BitVec.ofNat 64 u - 1) - (BitVec.ofNat 64 v - 1)).toNat = u - v := by
  have hdu := res_bv64_ofNat_sub1_toNat (Nat.le_trans h1 hvu) hu
  have hdv := res_bv64_ofNat_sub1_toNat h1 (Nat.lt_of_le_of_lt hvu hu)
  have hle : (BitVec.ofNat 64 v - 1).toNat ≤ (BitVec.ofNat 64 u - 1).toNat := by
    rw [hdu, hdv]; exact Nat.sub_le_sub_right hvu 1
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), hdu, hdv]
  exact Nat.sub_sub_sub_cancel_right h1

private theorem res_mod2_eq_zero_of_ne_one {n : Nat} (h : n % 2 ≠ 1) : n % 2 = 0 := by
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  cases h2 : n % 2 with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => exact absurd h2 h
    | succ m =>
      rw [h2] at hlt
      exact absurd (Nat.le_of_lt_succ (Nat.le_of_lt_succ hlt)) (Nat.not_succ_le_zero m)

private theorem res_mod2_eq_one_of_ne_zero {n : Nat} (h : n % 2 ≠ 0) : n % 2 = 1 := by
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  cases h2 : n % 2 with
  | zero => exact absurd h2 h
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      rw [h2] at hlt
      exact absurd (Nat.le_of_lt_succ (Nat.le_of_lt_succ hlt)) (Nat.not_succ_le_zero m)

private theorem res_eq0_of_le1_ne1 {n : Nat} (hle : n ≤ 1) (hne : n ≠ 1) : n = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => exact absurd rfl hne
    | succ m => exact absurd (Nat.le_of_succ_le_succ hle) (Nat.not_succ_le_zero m)

private theorem res_ge2_of_pos_ne1 {n : Nat} (hpos : 1 ≤ n) (hne : n ≠ 1) : 2 ≤ n := by
  cases n with
  | zero => exact absurd hpos (by decide)
  | succ k =>
    cases k with
    | zero => exact absurd rfl hne
    | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))

private theorem res_eq1_of_pos_le1 {n : Nat} (hpos : 1 ≤ n) (hle : n ≤ 1) : n = 1 :=
  Nat.le_antisymm hle hpos

private theorem res_int_natCast_ne_zero {n : Nat} (h : 0 < n) : (n : Int) ≠ 0 :=
  Int.natCast_ne_zero.mpr (Nat.ne_of_gt h)

private theorem res_ne_nil_of_pos {α : Type} {xs : List α} (h : 1 ≤ xs.length) : xs ≠ [] := by
  intro he; rw [he] at h; exact absurd h (Nat.not_succ_le_zero 0)

private theorem res_ne_nil_of_ge2 {α : Type} {xs : List α} (h : 2 ≤ xs.length) : xs ≠ [] :=
  res_ne_nil_of_pos (Nat.le_trans (by decide : 1 ≤ 2) h)

private theorem res_pos_of_ne_nil {α : Type} {xs : List α} (h : xs ≠ []) : 1 ≤ xs.length := by
  cases xs with
  | nil => exact absurd rfl h
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

private theorem res_lt_of_eq_len {i n m : Nat} (hi : i < n) (he : m = n) : i < m :=
  he ▸ hi

private theorem res_sub1_lt_of_pos {n : Nat} (h : 1 ≤ n) : n - 1 < n :=
  Nat.sub_lt h Nat.zero_lt_one

private theorem res_sub1_sub1 (n : Nat) : n - 1 - 1 = n - 2 :=
  Nat.sub_sub n 1 1

private theorem res_wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem res_wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem res_wd_mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly} {al : Nat}
    {d : BitVec 64 → Prop} (h : st.Extends st') {m : Mem 64}
    (hm : WithDom (FmpzPolyAtCap st p P al) d m) : WithDom (FmpzPolyAtCap st' p P al) d m :=
  ⟨FmpzPolyAtCap.mono h hm.1, hm.2⟩

private theorem res_wd_to_slot {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {al : Nat}
    {d : BitVec 64 → Prop} {m : Mem 64}
    (hm : WithDom (FmpzPolyAtCap st p P al) d m) : WithDom (FmpzPolySlotCap p al) d m :=
  ⟨fmpzPolyAtCap_to_slotCap hm.1, hm.2⟩

private theorem polyIntPow_ratCast (z : Int) (k : Nat) :
    (polyIntPow z k : Rat) = (z : Rat) ^ k := by
  rw [polyIntPow_eq_pow]; induction k with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, Rat.intCast_mul, ih, Rat.pow_succ]

private theorem rat_pow_ne_zero' {a : Rat} (ha : a ≠ 0) (k : Nat) : a ^ k ≠ 0 := by
  induction k with
  | zero => rw [Rat.pow_zero]; decide
  | succ n ih => rw [Rat.pow_succ]; exact fun h => (Rat.mul_eq_zero.mp h).elim ih ha

private theorem rat_one_pow (k : Nat) : (1 : Rat) ^ k = 1 := by
  induction k with
  | zero => rfl
  | succ n ih => rw [Rat.pow_succ, ih, Rat.one_mul]

private theorem res_rat_div_one (x : Rat) : x / 1 = x := by
  have h1 : (1 : Rat) * 1⁻¹ = 1 := Rat.mul_inv_cancel 1 (by decide)
  rw [Rat.one_mul] at h1
  rw [Rat.div_def, h1, Rat.mul_one]

private theorem res_rat_zero_div (d : Rat) : (0 : Rat) / d = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

private theorem res_rat_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one]

private theorem res_parity_mul_sgn (a b : Nat) (negSign : BitVec 64)
    (hns : negSign = 0#64 ∨ negSign = 1#64) :
    let ns' := if (a % 2 = 1 ∧ b % 2 = 1) then negSign ^^^ 1#64 else negSign
    (if ns' = 0#64 then (1 : Rat) else -1) =
      (if (a * b) % 2 = 0 then (if negSign = 0#64 then (1 : Rat) else -1)
       else -(if negSign = 0#64 then (1 : Rat) else -1)) := by
  dsimp only
  rw [Nat.mul_mod]
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1
  · rcases hns with rfl | rfl <;> simp only [ha, hb, and_self, ↓reduceIte] <;> decide
  · have hb0 := res_mod2_eq_zero_of_ne_one hb
    rcases hns with rfl | rfl <;> simp only [ha, hb0, show (0 : Nat) ≠ 1 by decide, and_false,
      ↓reduceIte] <;> decide
  · have ha0 := res_mod2_eq_zero_of_ne_one ha
    rcases hns with rfl | rfl <;> simp only [hb, ha0, show (0 : Nat) ≠ 1 by decide, false_and,
      ↓reduceIte] <;> decide
  · have ha0 := res_mod2_eq_zero_of_ne_one ha
    have hb0 := res_mod2_eq_zero_of_ne_one hb
    rcases hns with rfl | rfl <;> simp only [ha0, hb0, show (0 : Nat) ≠ 1 by decide, false_and,
      ↓reduceIte] <;> decide

private theorem zPolyScale_len_eq {c : Int} {P Q : FmpzPoly} (hc : c ≠ 0)
    (hQn : zPolyIsNormal Q) (hPne : P ≠ []) (hSc : zPolyScale c Q = P) : Q.length = P.length := by
  have hQne : Q ≠ [] := fun h => by
    rw [h] at hSc; simp [zPolyScale, zPolyNormalise] at hSc; exact hPne hSc
  have hml := zPolyMul_lead_length (zPolyIsNormal_of_last_ne_zero (p := [c]) (Or.inr (by simpa)))
    hQn (by simp) hQne
  rw [← zPolyScale_eq_mul_const, hSc] at hml
  have h1 : P.length = 1 + Q.length - 1 := by simpa only [List.length_singleton] using hml.1
  rw [Nat.add_comm, Nat.add_sub_cancel] at h1; exact h1.symm

public section

/-! ## 1. Pure Resultant Base-Case & Exit Algebraic Helpers -/

theorem zPolyResultant_zero_left (B : FmpzPoly) : zPolyResultant [] B = 0 := by
  have h := qRes_eq_zPolyResultant [] B
  unfold qRes at h; simp at h; exact Rat.intCast_inj.mp h.symm

theorem zPolyResultant_zero_right (A : FmpzPoly) : zPolyResultant A [] = 0 := by
  have h := qRes_eq_zPolyResultant A []
  unfold qRes at h; simp only [zPolyNormalise] at h
  generalize zPolyNormalise A = aN at h
  cases aN with
  | nil => exact Rat.intCast_inj.mp h.symm
  | cons _ _ => exact Rat.intCast_inj.mp h.symm

theorem zPolyResultant_const_left {a0 : Int} {B : FmpzPoly} (ha0 : a0 ≠ 0)
    (hBnorm : zPolyIsNormal B) (hBne : B ≠ []) :
    zPolyResultant [a0] B = polyIntPow a0 (B.length - 1) := by
  have h := qRes_eq_zPolyResultant [a0] B
  have hnormA : zPolyNormalise [a0] = [a0] := by simp [zPolyNormalise, ha0]
  unfold qRes at h; rw [hnormA, ← hBnorm] at h
  cases hB : B with
  | nil => exact absurd hB hBne
  | cons b0 tl =>
    cases tl with
    | nil =>
      simp only [hB, List.length_singleton, Nat.sub_self, polyIntPow] at h ⊢
      exact Rat.intCast_inj.mp (by simpa using h.symm)
    | cons b1 rest =>
      simp only [hB, List.length_cons, Nat.add_sub_cancel] at h ⊢
      exact Rat.intCast_inj.mp (by rw [← h, polyIntPow_ratCast])

theorem zPolyResultant_const_right {A : FmpzPoly} {b0 : Int} (hb0 : b0 ≠ 0)
    (hAnorm : zPolyIsNormal A) (hAne : A ≠ []) :
    zPolyResultant A [b0] = polyIntPow b0 (A.length - 1) := by
  have h := qRes_eq_zPolyResultant A [b0]
  have hnormB : zPolyIsNormal [b0] := by simp [zPolyIsNormal, zPolyNormalise, hb0]
  have hsw := qRes_swap hAnorm hnormB
  have hdeg0 : (A.length - 1) * ([b0].length - 1) = 0 := by simp
  rw [hdeg0] at hsw; simp only [Nat.zero_mod, ↓reduceIte, Rat.one_mul] at hsw
  have h1 := zPolyResultant_const_left hb0 hAnorm hAne
  have h2 := qRes_eq_zPolyResultant [b0] A
  exact Rat.intCast_inj.mp (by rw [← h, ← hsw, h2, h1])

theorem qRes_eq_zero_of_pseudoRem_zero {u v : FmpzPoly}
    (hu : zPolyIsNormal u) (hv : zPolyIsNormal v) (hv2 : 2 ≤ v.length) (huv : v.length ≤ u.length)
    (hpr : zPolyPseudoRemSpec [] u v) : qRes u v = 0 := by
  obtain ⟨_, _, _, q, hq⟩ := hpr
  rw [← hu, ← hv] at hq
  have hlbNz : zPolyLead v ≠ 0 := zPolyLead_ne_zero (by rw [← hv]; exact res_ne_nil_of_ge2 hv2)
  have hcNz : polyIntPow (zPolyLead v) (if u.length < v.length then 0 else u.length - v.length + 1)
      ≠ 0 := by rw [polyIntPow_eq_pow]; exact Int.pow_ne_zero hlbNz
  exact (qRes_pseudoRem (r := []) hcNz hu hv rfl hv2 huv (Or.inl rfl) hq).1 rfl

theorem zPolyResultant_init_rel {A B U0 V0 : FmpzPoly} {ca cb : Int} {negSign : BitVec 64}
    (hAnorm : zPolyIsNormal A) (hBnorm : zPolyIsNormal B)
    (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length) (hcaNz : ca ≠ 0) (hcbNz : cb ≠ 0)
    (hU0norm : zPolyIsNormal U0) (hV0norm : zPolyIsNormal V0)
    (hCase : (B.length ≤ A.length ∧ negSign = 0#64 ∧ zPolyScale ca U0 = A ∧ zPolyScale cb V0 = B) ∨
      (A.length < B.length ∧
       negSign = (if (A.length - 1) % 2 = 1 ∧ (B.length - 1) % 2 = 1 then 1#64 else 0#64) ∧
       zPolyScale cb U0 = B ∧ zPolyScale ca V0 = A)) :
    let tZ := polyIntPow ca (B.length - 1) * polyIntPow cb (A.length - 1)
    let sgn0 : Rat := if negSign = 0#64 then 1 else -1
    tZ ≠ 0 ∧ (zPolyResultant A B : Rat) = (tZ : Rat) * (sgn0 * qRes U0 V0) := by
  have hAne : A ≠ [] := res_ne_nil_of_ge2 hA2
  have hBne : B ≠ [] := res_ne_nil_of_ge2 hB2
  have htNz : polyIntPow ca (B.length - 1) * polyIntPow cb (A.length - 1) ≠ 0 := by
    rw [polyIntPow_eq_pow, polyIntPow_eq_pow]
    exact Int.mul_ne_zero (Int.pow_ne_zero hcaNz) (Int.pow_ne_zero hcbNz)
  refine ⟨htNz, ?_⟩
  rw [← qRes_eq_zPolyResultant, Rat.intCast_mul, polyIntPow_ratCast, polyIntPow_ratCast]
  rcases hCase with ⟨_, rfl, hscA, hscB⟩ | ⟨_, rfl, hscB, hscA⟩
  · have hUlen := zPolyScale_len_eq hcaNz hU0norm hAne hscA
    have hVlen := zPolyScale_len_eq hcbNz hV0norm hBne hscB
    have hU0ne : U0 ≠ [] := res_ne_nil_of_ge2 (hUlen.symm ▸ hA2)
    have hV0ne : V0 ≠ [] := res_ne_nil_of_ge2 (hVlen.symm ▸ hB2)
    simp only [↓reduceIte, Rat.one_mul]
    rw [← hscA, ← hscB,
      qRes_scale_left hcaNz hU0norm (by rw [hscB]; exact hBnorm) hU0ne (by rw [hscB]; exact hBne),
      qRes_scale_right hcbNz hU0norm hV0norm hU0ne hV0ne, hscA, hscB, hUlen, ← Rat.mul_assoc]
  · have hUlen := zPolyScale_len_eq hcbNz hU0norm hBne hscB
    have hVlen := zPolyScale_len_eq hcaNz hV0norm hAne hscA
    have hU0ne : U0 ≠ [] := res_ne_nil_of_ge2 (hUlen.symm ▸ hB2)
    have hV0ne : V0 ≠ [] := res_ne_nil_of_ge2 (hVlen.symm ▸ hA2)
    have hsw := qRes_swap hBnorm hAnorm
    have hpar : (if ((B.length - 1) * (A.length - 1)) % 2 = 0 then (1 : Rat) else -1) =
        (if (if (A.length - 1) % 2 = 1 ∧ (B.length - 1) % 2 = 1 then 1#64 else 0#64) = 0#64
          then (1 : Rat) else -1) := by
      have hp := res_parity_mul_sgn (A.length - 1) (B.length - 1) 0#64 (Or.inl rfl)
      simp only [↓reduceIte, show (0#64 : BitVec 64) ^^^ 1#64 = 1#64 from rfl] at hp
      rw [Nat.mul_comm (B.length - 1) (A.length - 1), ← hp]
    rw [hsw, hpar, ← hscB, ← hscA,
      qRes_scale_left hcbNz hU0norm (by rw [hscA]; exact hAnorm) hU0ne (by rw [hscA]; exact hAne),
      qRes_scale_right hcaNz hU0norm hV0norm hU0ne hV0ne, hscA, hscB, hUlen]
    generalize (if (if (A.length - 1) % 2 = 1 ∧ (B.length - 1) % 2 = 1 then 1#64 else 0#64) =
      0#64 then (1 : Rat) else -1) = s
    rw [← Rat.mul_assoc ((cb : Rat) ^ (A.length - 1)),
      Rat.mul_comm ((cb : Rat) ^ (A.length - 1)),
      ← Rat.mul_assoc s, Rat.mul_comm s, Rat.mul_assoc]

theorem zPolyResultant_final_eq {A B UL : FmpzPoly} {c0 hZ rvZ tZ : Int}
    {sgn0 sgn : Rat} {resZ : Int}
    (hULnorm : zPolyIsNormal UL) (hUL2 : 2 ≤ UL.length) (hc0Nz : c0 ≠ 0) (hhNz : hZ ≠ 0)
    (hInit : (zPolyResultant A B : Rat) =
      (tZ : Rat) * (sgn0 * qRes UL [c0] / (hZ : Rat) ^ (UL.length - 2)))
    (hInvEq : sgn0 = sgn)
    (hDiv : rvZ * polyIntPow hZ (UL.length - 2) = polyIntPow c0 (UL.length - 1))
    (hRes : (resZ : Rat) = sgn * ((rvZ * tZ : Int) : Rat)) :
    resZ = zPolyResultant A B := by
  have hqResC : qRes UL [c0] = (c0 : Rat) ^ (UL.length - 1) := by
    have h1 := zPolyResultant_const_right hc0Nz hULnorm (res_ne_nil_of_ge2 hUL2)
    rw [qRes_eq_zPolyResultant, h1, polyIntPow_ratCast]
  have hdenNz : (hZ : Rat) ^ (UL.length - 2) ≠ 0 :=
    rat_pow_ne_zero' (fun h0 => hhNz (Rat.intCast_inj.mp h0)) _
  have hd := congrArg (fun z : Int => (z : Rat)) hDiv
  rw [Rat.intCast_mul, polyIntPow_ratCast, polyIntPow_ratCast] at hd
  apply Rat.intCast_inj.mp
  rw [hRes, Rat.intCast_mul, hInit, hInvEq, hqResC, ← hd]
  have hcancel : sgn * ((rvZ : Rat) * (hZ : Rat) ^ (UL.length - 2)) / (hZ : Rat) ^ (UL.length - 2) =
      sgn * (rvZ : Rat) := by
    rw [← Rat.mul_assoc, res_rat_mul_div_cancel hdenNz]
  rw [hcancel, Rat.mul_comm (tZ : Rat), Rat.mul_assoc]

end

/-! ## 2. Private Modular AST Builders, C0 Slices, & WP Phase Helpers -/

private c0_subexpr! resDegGe2Sub from fmpz_poly_resultant_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF]

private c0_subexpr_slice! resHeadSlice from fmpz_poly_resultant_body at []
  cut [kGe2 at [to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF]]

private c0_subexpr! resAllocSub from resDegGe2Sub at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0]

private c0_subexpr_slice! resContentSlice from resDegGe2Sub at []
  cut [kAlloc at [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
                  to_group 1, body 0]]

private def resDivPairExpr
    (ctx arena uP vP src1 src2 c1 c2 savedTop negSign : BitVec 64)
    (jUV : Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
    .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ()))) .nil) fun jFail =>
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_scalar_divexact_fmpz"
    (Arg.var ctx, Arg.var uP, Arg.var src1, Arg.var c1, ()) fun r1 =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
  .jnz (Arg.var b1.1) (.jump jFail.1 ())
    (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_scalar_divexact_fmpz"
       (Arg.var ctx, Arg.var vP, Arg.var src2, Arg.var c2, ()) fun r2 =>
     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
             args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
     .jnz (Arg.var b2.1) (.jump jFail.1 ()) (.jump jUV (Arg.var negSign, ())))

private noncomputable def resPowDivExactExpr
    (pool arena remP base1 base2 exp1 savedTop : BitVec 64)
    (onOk : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_pow_bi"
    (Arg.var pool, Arg.var base1, Arg.var exp1, ()) fun pNum =>
  .let_ { sig := [i64, i64], code := OpCode.sub i64,
          args := (Arg.var exp1, Arg.imm 1, ()) } fun pEm1 =>
  .call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_pow_bi"
    (Arg.var pool, Arg.var base2, Arg.var pEm1.1, ()) fun pDen =>
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
    .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ()))) .nil) fun jF1 =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var pNum.1, Arg.imm 0, ()) } fun b1 =>
  .jnz (Arg.var b1.1) (.jump jF1.1 ())
    (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
             args := (Arg.var pDen.1, Arg.imm 0, ()) } fun b2 =>
     .jnz (Arg.var b2.1) (.jump jF1.1 ())
       (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
          (Arg.var pool, Arg.var pNum.1, Arg.var pDen.1, Arg.var remP, ()) fun pQ =>
        .group (sig := [[]]) (fun _ => .cons (fun _ =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
          .store (Arg.var (t := i64) savedTop) (Arg.var pa.1)
            (.ret (Arg.imm 0, ()))) .nil) fun jF2 =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var pQ.1, Arg.imm 0, ()) } fun b3 =>
        .jnz (Arg.var b3.1) (.jump jF2.1 ())
          (.load i64 (Arg.var remP) fun ldRem =>
           .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var ldRem, Arg.imm 1, ()) } fun b4 =>
           .jnz (Arg.var b4.1) (.jump jF2.1 ()) (onOk pQ))))

private noncomputable def resUpdateHExpr
    (pool arena remP dVal gNew hOld nsNew savedTop loopTop : BitVec 64)
    (jLoop : Cont [i64, i64, i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun _ => .cons (fun pH =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var arena, Arg.imm 8, ()) } fun pa2 =>
    .store (Arg.var (t := i64) loopTop) (Arg.var pa2.1)
      (.jump jLoop (Arg.var nsNew, Arg.var gNew, Arg.var pH.1, ()))) .nil) fun jH =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var dVal, Arg.imm 1, ()) } fun bD1 =>
  .jnz (Arg.var bD1.1) (.jump jH.1 (Arg.var gNew, ()))
    (.group (sig := [[i64]]) (fun _ => .cons (fun pH2 =>
       .jump jH.1 (Arg.var pH2.1, ())) .nil) fun jH2 =>
     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
             args := (Arg.var dVal, Arg.imm 1, ()) } fun bDgt1 =>
     .jnz (Arg.var bDgt1.1)
       (resPowDivExactExpr pool arena remP gNew hOld dVal savedTop
         (fun pQ => .jump jH2.1 (Arg.var pQ.1, ())))
       (.jump jH2.1 (Arg.var hOld, ())))

private noncomputable def resLoopExitExpr
    (pool arena uP vP remP tH negSign hH savedTop : BitVec 64) :
    Expr Val Cont [i64] :=
  .let_ { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var uP, Arg.imm 8, ()) } fun puE =>
  .load i64 (Arg.var puE.1) fun ldUe =>
  .let_ { sig := [i64, i64], code := OpCode.sub i64,
          args := (Arg.var ldUe, Arg.imm 1, ()) } fun pDegUe =>
  .load i64 (Arg.var vP) fun ldVc =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.imm 0, Arg.imm 8, ()) } fun q0 =>
  .let_ { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var ldVc, Arg.var q0.1, ()) } fun q1 =>
  .load i64 (Arg.var q1.1) fun ldV0 =>
  resPowDivExactExpr pool arena remP ldV0 hH pDegUe.1 savedTop fun pRv =>
  .call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
    (Arg.var pool, Arg.var pRv.1, Arg.var tH, ()) fun pRv2 =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var pRv2.1, Arg.imm 0, ()) } fun bRv0 =>
  .jnz (Arg.var bRv0.1)
    (.let_ { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
     .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
    (.group (sig := [[i64]]) (fun _ => .cons (fun pFin =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
       .store (Arg.var (t := i64) savedTop) (Arg.var pa.1)
         (.ret (Arg.var pFin.1, ()))) .nil) fun jRet =>
     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
             args := (Arg.var negSign, Arg.imm 0, ()) } fun bNs =>
     .jnz (Arg.var bNs.1)
       (.call (as := [i64, i64]) (bs := [i64]) "bi_neg"
          (Arg.var pool, Arg.var pRv2.1, ()) fun pNeg =>
        .jump jRet.1 (Arg.var pNeg.1, ()))
       (.jump jRet.1 (Arg.var pRv2.1, ())))

private noncomputable def resPrsStepNzExpr
    (ctx pool arena uP vP rP remP dVal gH hH nsNew savedTop loopTop : BitVec 64)
    (jLoop : Cont [i64, i64, i64]) : Expr Val Cont [i64] :=
  .call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_set"
    (Arg.var arena, Arg.var uP, Arg.var vP, ()) fun rSet =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var rSet.1, Arg.imm 0, ()) } fun bS0 =>
  .jnz (Arg.var bS0.1)
    (.let_ { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
     .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
    (.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_pow_bi"
       (Arg.var pool, Arg.var hH, Arg.var dVal, ()) fun pHd =>
     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
             args := (Arg.var pHd.1, Arg.imm 0, ()) } fun bHd0 =>
     .jnz (Arg.var bHd0.1)
       (.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
        .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
       (.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
          (Arg.var pool, Arg.var gH, Arg.var pHd.1, ()) fun pDiv =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var pDiv.1, Arg.imm 0, ()) } fun bDv0 =>
        .jnz (Arg.var bDv0.1)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
           .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
          (.call (as := [i64, i64, i64, i64]) (bs := [i64])
             "fmpz_poly_scalar_divexact_fmpz"
             (Arg.var ctx, Arg.var vP, Arg.var rP, Arg.var pDiv.1, ()) fun rSd =>
           .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var rSd.1, Arg.imm 0, ()) } fun bSd0 =>
           .jnz (Arg.var bSd0.1)
             (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
              .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
             (.load i64 (Arg.var uP) fun ldUc =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var uP, Arg.imm 8, ()) } fun pu2 =>
              .load i64 (Arg.var pu2.1) fun ldUl =>
              .let_ { sig := [i64, i64], code := OpCode.sub i64,
                      args := (Arg.var ldUl, Arg.imm 1, ()) } fun puM1 =>
              .let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var puM1.1, Arg.imm 8, ()) } fun puO =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var ldUc, Arg.var puO.1, ()) } fun puA =>
              .load i64 (Arg.var puA.1) fun ldG =>
              resUpdateHExpr pool arena remP dVal ldG hH nsNew savedTop loopTop jLoop))))

private noncomputable def resPrsStepExpr
    (ctx pool arena uP vP rP remP dVal gH hH nsNew savedTop loopTop : BitVec 64)
    (jLoop : Cont [i64, i64, i64]) : Expr Val Cont [i64] :=
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_pseudo_rem"
    (Arg.var ctx, Arg.var rP, Arg.var uP, Arg.var vP, ()) fun rPrem =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var rPrem.1, Arg.imm 0, ()) } fun bP0 =>
  .jnz (Arg.var bP0.1)
    (.let_ { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
     .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
    (.let_ { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var rP, Arg.imm 8, ()) } fun pr1 =>
     .load i64 (Arg.var pr1.1) fun ldR =>
     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
             args := (Arg.var ldR, Arg.imm 0, ()) } fun bR0 =>
     .jnz (Arg.var bR0.1)
       (.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
        .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 1, ())))
       (resPrsStepNzExpr ctx pool arena uP vP rP remP dVal gH hH nsNew savedTop loopTop jLoop))

private noncomputable def resPrsLoopExpr (ctx pool arena uP vP rP remP tH savedTop loopTop
    negSign0 : BitVec 64) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64, i64]]) (fun jLoop => .cons (fun ps =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var vP, Arg.imm 8, ()) } fun pv1 =>
    .load i64 (Arg.var pv1.1) fun ldV1 =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
            args := (Arg.var ldV1, Arg.imm 1, ()) } fun bGt1 =>
    .jnz (Arg.var bGt1.1)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var uP, Arg.imm 8, ()) } fun pu1 =>
       .load i64 (Arg.var pu1.1) fun ldU1 =>
       .let_ { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var ldU1, Arg.imm 1, ()) } fun pDegU =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var vP, Arg.imm 8, ()) } fun pv2 =>
       .load i64 (Arg.var pv2.1) fun ldV2 =>
       .let_ { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var ldV2, Arg.imm 1, ()) } fun pDegV =>
       .let_ { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var pDegU.1, Arg.var pDegV.1, ()) } fun pD =>
       .group (sig := [[i64]]) (fun _ => .cons (fun pNs =>
         resPrsStepExpr ctx pool arena uP vP rP remP pD.1 ps.2.1 ps.2.2.1 pNs.1
           savedTop loopTop jLoop.1) .nil) fun jNs =>
       .let_ { sig := [i64, i64], code := OpCode.and i64,
               args := (Arg.var pDegU.1, Arg.imm 1, ()) } fun bU =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
               args := (Arg.var bU.1, Arg.imm 0, ()) } fun bUnz =>
       .jnz (Arg.var bUnz.1)
         (.let_ { sig := [i64, i64], code := OpCode.and i64,
                  args := (Arg.var pDegV.1, Arg.imm 1, ()) } fun bV =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (Arg.var bV.1, Arg.imm 0, ()) } fun bVnz =>
          .jnz (Arg.var bVnz.1)
            (.let_ { sig := [i64, i64], code := OpCode.xor i64,
                     args := (Arg.var ps.1, Arg.imm 1, ()) } fun pX =>
             .jump jNs.1 (Arg.var pX.1, ()))
            (.jump jNs.1 (Arg.var ps.1, ())))
         (.jump jNs.1 (Arg.var ps.1, ())))
      (resLoopExitExpr pool arena uP vP remP tH ps.1 ps.2.2.1 savedTop)) .nil) fun jLoop =>
  .jump jLoop.1 (Arg.var negSign0, Arg.imm 3, Arg.imm 3, ())

private theorem res_div_pair_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSdiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzCapSpec)
    {ctx pool arena uP vP rP remP src1 src2 c1 c2 negSign remV0 : BitVec 64}
    {st0 : PoolState} {ar0 arF : ArenaState} {P1 P2 : FmpzPoly} {c1Z c2Z : Int}
    {maxN al1 al2 : Nat} {dU dV dR d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64}
    {jUV : Cont [i64]}
    (hwf0 : st0.Wf) (hInvF : ArenaFrameInv ar0 arF (fun k => dU k ∨ dV k ∨ dR k ∨ inRange remP 8 k))
    (hP1le : P1.length ≤ maxN) (hP2le : P2.length ≤ maxN)
    (hc1Den : BigInt.Denotes st0 c1 c1Z) (hc2Den : BigInt.Denotes st0 c2 c2Z)
    (hm0 : (FlintPolyCtxPtrs ctx pool arena st0 arF ⋆
      WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
      WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV0 ⋆ MemDom ar0.retired ⋆
      WithDom (FmpzPolyAtCap st0 src1 P1 al1) d1 ⋆
      WithDom (FmpzPolyAtCap st0 src2 P2 al2) d2 ⋆ R) m0)
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF ar0 ⋆
       WithDom (FmpzPolyAtCap stF src1 P1 al1) d1 ⋆
       WithDom (FmpzPolyAtCap stF src2 P2 al2) d2 ⋆ R) mF → Q (0#64, ()) mF)
    (hOk : ∀ (stF : PoolState) (U0 V0 : FmpzPoly) (mF : Mem 64), stF.Wf → st0.Extends stF →
      zPolyIsNormal U0 → zPolyIsNormal V0 → zPolyScale c1Z U0 = P1 → zPolyScale c2Z V0 = P2 →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
       WithDom (FmpzPolyAtCap stF uP U0 maxN) dU ⋆ WithDom (FmpzPolyAtCap stF vP V0 maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV0 ⋆ MemDom ar0.retired ⋆
       WithDom (FmpzPolyAtCap stF src1 P1 al1) d1 ⋆
       WithDom (FmpzPolyAtCap stF src2 P2 al2) d2 ⋆ R) mF → jUV (negSign, ()) mF) :
    wp Γ Q X (resDivPairExpr ctx arena uP vP src1 src2 c1 c2 (BitVec.ofNat 64 ar0.top)
      negSign jUV) m0 := by
  unfold resDivPairExpr
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st0.Extends stF ∧
    (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
     WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
     WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV0 ⋆ MemDom ar0.retired ⋆
     WithDom (FmpzPolyAtCap stF src1 P1 al1) d1 ⋆
     WithDom (FmpzPolyAtCap stF src2 P2 al2) d2 ⋆ R) mF) ?_ ?_
  · rintro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]
    obtain ⟨hstTop, hmRel⟩ := arena_release_3polys_cell (m := mF) hInvF (fperm% hmF)
    exact wp_ret_store_off_and ⟨hstTop, hFail stF _ hwfF hExtF (fperm% hmRel)⟩
  · intro jFail hjFail
    have hneU1 : uP ≠ src1 := fmpzPolySlotCap_atCap_ne (m := m0) (fperm% hm0)
    refine wp_call_spec hSdiv ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, st0, arF, P1, c1Z, maxN, al1, dU, d1, _, hwf0, hInvF.1, hc1Den,
      by unfold FmpzPolyUnaryCapPre; simp only [hneU1, ↓reduceIte]; fperm hm0, ?_⟩
    dsimp only; intro rc1 st1 ar1' al1' d1' m1 _ hwf1 hExt01 _ _ _ hNoRe1
    obtain ⟨hare, hde, hale⟩ := hNoRe1 hP1le; subst ar1' d1' al1'
    constructor; rotate_left 1
    · intro hrc hmF; subst hrc; fsteps_straight; refine res_wp_jnz_t rfl ?_; fsteps_straight
      simp only [FmpzPolyUnaryCapFail, FmpzPolyUnaryCapRest, hneU1, ↓reduceIte] at hmF
      fsep_apply [res_wd_mono hExt01] at hmF
      exact hjFail m1 ⟨st1, hwf1, hExt01, fperm% hmF⟩
    · intro hrc _ hSc1 hm1; subst hrc; fsteps_straight; refine res_wp_jnz_f rfl ?_
      simp only [FmpzPolyUnaryCapPost, FmpzPolyUnaryCapRest, hneU1, ↓reduceIte] at hm1
      fsep_apply [res_wd_mono hExt01] at hm1
      have hneV2 : vP ≠ src2 := fmpzPolySlotCap_atCap_ne (m := m1) (fperm% hm1)
      refine wp_call_spec hSdiv ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st1, arF, P2, c2Z, maxN, al2, dV, d2, _, hwf1, hInvF.1,
        BigInt.Denotes.mono hExt01 hc2Den,
        by unfold FmpzPolyUnaryCapPre; simp only [hneV2, ↓reduceIte]; fperm hm1, ?_⟩
      dsimp only; intro rc2 st2 ar2' al2' d2' m2 _ hwf2 hExt12 _ _ _ hNoRe2
      obtain ⟨hare, hde, hale⟩ := hNoRe2 hP2le; subst ar2' d2' al2'
      have hExt02 := PoolState.Extends.trans hExt01 hExt12
      constructor; rotate_left 1
      · intro hrc2 hmF; subst hrc2; fsteps_straight; refine res_wp_jnz_t rfl ?_; fsteps_straight
        simp only [FmpzPolyUnaryCapFail, FmpzPolyUnaryCapRest, hneV2, ↓reduceIte] at hmF
        fsep_apply [res_wd_mono (p := src1) hExt12, res_wd_to_slot (p := uP)] at hmF
        exact hjFail m2 ⟨st2, hwf2, hExt02, fperm% hmF⟩
      · intro hrc2 _ hSc2 hm2; subst hrc2; fsteps_straight; refine res_wp_jnz_f rfl ?_
        fsteps_straight
        simp only [FmpzPolyUnaryCapPost, FmpzPolyUnaryCapRest, hneV2, ↓reduceIte] at hm2
        fsep_apply! [res_wd_mono hExt12] at hm2
        exact hOk st2 _ _ m2 hwf2 hExt02 (zPolyIsNormal_normalise _) (zPolyIsNormal_normalise _)
          hSc1 hSc2 (fperm% hm2)

private theorem res_pow_div_exact_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    {pool arena remP base1 base2 exp1 savedTop remV0 : BitVec 64}
    {st0 : PoolState} {z1 z2 : Int} {P : PoolState → Mem 64 → Prop} {m0 : Mem 64}
    {onOk : Tup Val [i64] → Expr Val Cont [i64]}
    (hwf0 : st0.Wf) (hremNe : remP ≠ 0#64) (hePos : 1 ≤ exp1.toNat)
    (hd1 : BigInt.Denotes st0 base1 z1) (hd2 : BigInt.Denotes st0 base2 z2)
    (hPmono : ∀ {s1 s2 m}, s1.Extends s2 → P s1 m → P s2 m)
    (hm0 : (BiPool.At pool st0 ⋆ cell64 remP remV0 ⋆ P st0) m0)
    (hFail : ∀ (stF : PoolState) (remF : BitVec 64) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (BiPool.At pool stF ⋆ cell64 remP remF ⋆ P stF) mF →
      storeOk mF i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mF i64 (arena + 8#64) savedTop))
    (hOk : ∀ (qH remF : BitVec 64) (qZ : Int) (stF : PoolState) (mF : Mem 64),
      stF.Wf → st0.Extends stF → BigInt.Denotes stF qH qZ →
      qZ * polyIntPow z2 (exp1.toNat - 1) = polyIntPow z1 exp1.toNat →
      (BiPool.At pool stF ⋆ cell64 remP remF ⋆ P stF) mF → wp Γ Q X (onOk (qH, ())) mF) :
    wp Γ Q X (resPowDivExactExpr pool arena remP base1 base2 exp1 savedTop onOk) m0 := by
  have hem1 : (exp1 - 1).toNat = exp1.toNat - 1 := res_bv64_sub1_toNat hePos
  unfold resPowDivExactExpr
  refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, z1, _, hwf0, hd1, fperm% hm0, ?_⟩
  dsimp only; intro numH st1 m1 hwf1 hExt01 hnumRes hm1
  have hm1P := sep_mono (P' := P st1) (fun _ => hPmono hExt01)
    (fperm% hm1 : (P st0 ⋆ _) m1)
  fsteps_straight
  refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, z2, _, hwf1, BigInt.Denotes.mono hExt01 hd2, fperm% hm1P, ?_⟩
  dsimp only; intro denH st2 m2 hwf2 hExt12 hdenRes hm2
  have hExt02 := PoolState.Extends.trans hExt01 hExt12
  have hm2P := sep_mono (P' := P st2) (fun _ => hPmono hExt12)
    (fperm% hm2 : (P st1 ⋆ _) m2)
  refine wp_join0 (fun mF => (BiPool.At pool st2 ⋆ cell64 remP remV0 ⋆ P st2) mF) ?_ ?_
  · rintro _ mF hmF; dsimp only [Blocks.get_here]
    exact wp_ret_store_off_and (hFail st2 remV0 mF hwf2 hExt02 hmF)
  · intro jF1 hjF1
    fbranch hn0 hnNz; · exact hjF1 m2 (fperm% hm2P)
    fbranch hd0 hdNz; · exact hjF1 m2 (fperm% hm2P)
    have hnumDen : BigInt.Denotes st2 numH (polyIntPow z1 exp1.toNat) :=
      BigInt.Denotes.mono hExt12 (hnumRes.resolve_left hnNz)
    have hdenDen : BigInt.Denotes st2 denH (polyIntPow z2 (exp1.toNat - 1)) := by
      have := hdenRes.resolve_left hdNz; rwa [hem1] at this
    have hm2Opt : (BiPool.At pool st2 ⋆ optCell64 remP remV0 ⋆ P st2) m2 := by
      unfold optCell64; simp only [hremNe, ↓reduceIte]; fperm hm2P
    refine wp_call_spec hDivOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, polyIntPow z1 exp1.toNat, polyIntPow z2 (exp1.toNat - 1), remV0, P st2,
      hwf2, hnumDen, hdenDen, hm2Opt, ?_⟩
    dsimp only; intro qH remF st3 m3 hwf3 hExt23 hdivRes hm3
    have hExt03 := PoolState.Extends.trans hExt02 hExt23
    unfold optCell64 at hm3; simp only [hremNe, ↓reduceIte] at hm3
    have hm3P := sep_mono (P' := P st3) (fun _ => hPmono hExt23)
      (fperm% hm3 : (P st2 ⋆ _) m3)
    refine wp_join0 (fun mF => (BiPool.At pool st3 ⋆ cell64 remP remF ⋆ P st3) mF) ?_ ?_
    · rintro _ mF hmF; dsimp only [Blocks.get_here]
      exact wp_ret_store_off_and (hFail st3 remF mF hwf3 hExt03 hmF)
    · intro jF2 hjF2
      fbranch hq0 hqNz; · exact hjF2 m3 (fperm% hm3P)
      have hldRem : loadVal m3 i64 remP = some remF := loadVal_cell64 (fperm% hm3P)
      fsteps_straight; refine wp_ld hldRem ?_; fsteps_straight
      fbranch hremBad hrem1; · exact hjF2 m3 (fperm% hm3P)
      obtain ⟨_, hqDen, hremImpl⟩ := hdivRes.resolve_left hqNz
      obtain ⟨_, hremDen⟩ := hremImpl hremNe
      have hremZero : (polyIntPow z1 exp1.toNat) % (polyIntPow z2 (exp1.toNat - 1)) = 0 := by
        rw [show remF = 1#64 from hrem1] at hremDen
        exact BigInt.Denotes.eq_unique hremDen (BigInt.Denotes.zero st3)
      have hMulEq : (polyIntPow z1 exp1.toNat).ediv (polyIntPow z2 (exp1.toNat - 1)) *
          polyIntPow z2 (exp1.toNat - 1) = polyIntPow z1 exp1.toNat := by
        have hdm := Int.mul_ediv_add_emod (polyIntPow z1 exp1.toNat)
          (polyIntPow z2 (exp1.toNat - 1))
        rw [hremZero, Int.add_zero, Int.mul_comm] at hdm; exact hdm
      exact hOk qH remF _ st3 m3 hwf3 hExt03 hqDen hMulEq (fperm% hm3P)

private theorem res_update_h_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    {ctx pool arena uP vP rP remP dVal gNew hOld nsNew remV : BitVec 64}
    {stD : PoolState} {ar0 arF : ArenaState} {A B UL VL RL VL' : FmpzPoly}
    {gZ hZ divZ tZ : Int} {maxN : Nat}
    {dU dV dR : BitVec 64 → Prop} {F : PoolState → Mem 64 → Prop} {mD : Mem 64}
    {jLoop : Cont [i64, i64, i64]}
    (hwfD : stD.Wf) (hremNe : remP ≠ 0#64)
    (hFmono : ∀ {s1 s2 m}, s1.Extends s2 → F s1 m → F s2 m)
    (hULnorm : zPolyIsNormal UL) (hVLnorm : zPolyIsNormal VL) (hVL'norm : zPolyIsNormal VL')
    (hVL2 : 2 ≤ VL.length) (hVLUL : VL.length ≤ UL.length) (hRLne : RL ≠ [])
    (hRLlt : RL.length < VL.length) (hgNz : gZ ≠ 0) (hhNz : hZ ≠ 0)
    (hdivEq : divZ = gZ * polyIntPow hZ (UL.length - VL.length)) (hScR : zPolyScale divZ VL' = RL)
    (hPremSpec : zPolyPseudoRemSpec RL UL VL) (hdNat : dVal.toNat = UL.length - VL.length)
    (hdG' : BigInt.Denotes stD gNew (zPolyLead VL)) (hdH : BigInt.Denotes stD hOld hZ)
    (sgnOld sgnNew : Rat)
    (hsgnEq : sgnNew = (if ((UL.length - 1) * (VL.length - 1)) % 2 = 0 then sgnOld else -sgnOld))
    (hInvRes : (zPolyResultant A B : Rat) = (tZ : Rat) *
      (sgnOld * qRes UL VL / ((gZ : Rat) ^ (VL.length - 1) * (hZ : Rat) ^ (UL.length - 2))))
    (hmD : (FlintPolyCtxPtrs ctx pool arena stD arF ⋆
      WithDom (FmpzPolyAtCap stD uP VL maxN) dU ⋆ WithDom (FmpzPolyAtCap stD vP VL' maxN) dV ⋆
      WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV ⋆ F stD) mD)
    (hFail : ∀ (stF : PoolState) (remF : BitVec 64) (mF : Mem 64), stF.Wf → stD.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
       WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remF ⋆ F stF) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar0.top)))
    (hNext : ∀ (hNew remH : BitVec 64) (hZ' : Int) (stH : PoolState) (mH : Mem 64),
      stH.Wf → stD.Extends stH → zPolyLead VL ≠ 0 → hZ' ≠ 0 →
      BigInt.Denotes stH gNew (zPolyLead VL) → BigInt.Denotes stH hNew hZ' →
      (zPolyResultant A B : Rat) = (tZ : Rat) *
        (sgnNew * qRes VL VL' / ((zPolyLead VL : Rat) ^ (VL'.length - 1) *
          (hZ' : Rat) ^ (VL.length - 2))) →
      (FlintPolyCtxPtrs ctx pool arena stH arF ⋆
       WithDom (FmpzPolyAtCap stH uP VL maxN) dU ⋆ WithDom (FmpzPolyAtCap stH vP VL' maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remH ⋆ F stH) mH →
      jLoop (nsNew, gNew, hNew, ()) mH) :
    wp Γ Q X (resUpdateHExpr pool arena remP dVal gNew hOld nsNew (BitVec.ofNat 64 ar0.top)
      (BitVec.ofNat 64 arF.top) jLoop) mD := by
  let InvH : BitVec 64 → Mem 64 → Prop := fun hNew mH =>
    ∃ (stH : PoolState) (hZ' : Int) (remH : BitVec 64),
      stH.Wf ∧ stD.Extends stH ∧ BigInt.Denotes stH hNew hZ' ∧
      BigInt.Denotes stH gNew (zPolyLead VL) ∧
      ((UL.length - VL.length = 0 ∧ (hZ' : Rat) = (hZ : Rat)) ∨
       (1 ≤ UL.length - VL.length ∧
        (hZ' : Rat) * (hZ : Rat) ^ (UL.length - VL.length - 1) =
          (zPolyLead VL : Rat) ^ (UL.length - VL.length))) ∧
      (FlintPolyCtxPtrs ctx pool arena stH arF ⋆
       WithDom (FmpzPolyAtCap stH uP VL maxN) dU ⋆ WithDom (FmpzPolyAtCap stH vP VL' maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remH ⋆ F stH) mH
  unfold resUpdateHExpr
  refine wp_join_vars1 (t1 := i64) InvH ?_ ?_
  · rintro _ hNew mH ⟨stH, hZ', remH, hwfH, hExtDH, hdh', hdg', hh'Rel, hmH⟩
    dsimp only [Blocks.get_here]
    have hStep := subresultant_step_inv (sgn := sgnOld) hULnorm hVLnorm hPremSpec.2.1 hVL'norm
      hVL2 hVLUL hRLne hRLlt (fun h0 => hgNz (Rat.intCast_inj.mp h0))
      (fun h0 => hhNz (Rat.intCast_inj.mp h0))
      ⟨divZ, by rw [hdivEq, Rat.intCast_mul, polyIntPow_ratCast], hScR⟩ hPremSpec hh'Rel
    rcases hStep with ⟨hg'R, hh'R, hStepEq⟩
    have hctxH := flintPolyCtxPtrs_unpack (m := mH) (fperm% hmH)
    obtain ⟨hstLoop, hmH1⟩ := store_cell64 (BitVec.ofNat 64 arF.top)
      (fperm% [FlintArenaAt] hctxH :
        (cell64 (arena + 8#64) (BitVec.ofNat 64 arF.top) ⋆ _) mH)
    have hctxH1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
      (st := stH) (ar := arF) (m := storeMem mH i64 (arena + 8#64) (BitVec.ofNat 64 arF.top))
      (by unfold FlintArenaAt; fperm hmH1)
    rw [res_sub1_sub1 UL.length, res_sub1_sub1 VL.length] at hStepEq
    fsteps_straight; refine wp_st hstLoop ?_; fsteps_straight
    exact hNext hNew remH hZ' stH _ hwfH hExtDH (fun h0 => hg'R (by rw [h0]; rfl))
      (fun h0 => hh'R (by rw [h0]; rfl)) hdg' hdh'
      (by rw [hInvRes, ← hStepEq, ← hsgnEq]) (fperm% hctxH1)
  · intro jH hjH; fbranch hd1 hdNe1
    · have hdEq1 : UL.length - VL.length = 1 := by
        have := congrArg BitVec.toNat hd1; rw [hdNat] at this; exact this
      exact hjH gNew mD ⟨stD, zPolyLead VL, remV, hwfD, PoolState.Extends.refl stD, hdG', hdG',
        Or.inr ⟨hdEq1 ▸ Nat.le_refl 1, by rw [hdEq1]; simp⟩, hmD⟩
    · refine wp_join_vars1 (t1 := i64) InvH ?_ ?_
      · rintro _ hNew mH hInvH; dsimp only [Blocks.get_here]; exact hjH hNew mH hInvH
      · intro jH2 hjH2; fbranch hdGt1 hd0
        · have hdGe2 : 2 ≤ UL.length - VL.length := by
            rw [hdNat, show (1 : BitVec 64).toNat = 1 from rfl] at hdGt1; exact hdGt1
          have hdGe1 : 1 ≤ UL.length - VL.length := Nat.le_trans (by decide : 1 ≤ 2) hdGe2
          have hctxD := flintPolyCtxPtrs_unpack (m := mD) (fperm% hmD)
          let PD : PoolState → Mem 64 → Prop := fun stP =>
            cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena arF ⋆
            WithDom (FmpzPolyAtCap stP uP VL maxN) dU ⋆
            WithDom (FmpzPolyAtCap stP vP VL' maxN) dV ⋆
            WithDom (FmpzPolySlotCap rP maxN) dR ⋆ F stP
          refine res_pow_div_exact_wp (P := PD) hPow hDivOom hwfD hremNe (hdNat ▸ hdGe1)
            hdG' hdH
            (fun {s1 s2 m} hE hm => by
              dsimp only [PD] at hm ⊢
              have h1 := withDom_mono_pred (P' := FmpzPolyAtCap s2 uP VL maxN)
                (fun _ h => FmpzPolyAtCap.mono hE h)
                (fperm% hm : (WithDom (FmpzPolyAtCap s1 uP VL maxN) dU ⋆ _) m)
              have h2 := withDom_mono_pred (P' := FmpzPolyAtCap s2 vP VL' maxN)
                (fun _ h => FmpzPolyAtCap.mono hE h)
                (fperm% h1 : (WithDom (FmpzPolyAtCap s1 vP VL' maxN) dV ⋆ _) m)
              have h3 := sep_mono (P' := F s2) (fun _ => hFmono hE)
                (fperm% h2 : (F s1 ⋆ _) m)
              fperm h3)
            (by dsimp only [PD]; fperm hctxD)
            (fun stF remF mF hwfF hExtDF hmF => by
              dsimp only [PD] at hmF
              have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                (arenaPtr := arena) (st := stF) (ar := arF) (m := mF) (fperm% hmF)
              fsep_apply [res_wd_to_slot (p := uP), res_wd_to_slot (p := vP)] at hctxF
              exact hFail stF remF mF hwfF hExtDF (fperm% hctxF))
            ?_
          intro qH remF qZ stF mF hwfF hExtDF hqDen hMulEq hmF
          dsimp only [PD] at hmF
          have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
            (st := stF) (ar := arF) (m := mF) (fperm% hmF)
          exact hjH2 qH mF ⟨stF, qZ, remF, hwfF, hExtDF, hqDen, BigInt.Denotes.mono hExtDF hdG',
            Or.inr ⟨hdGe1, by
              rw [hdNat] at hMulEq
              have hc := congrArg (fun z : Int => (z : Rat)) hMulEq
              rwa [Rat.intCast_mul, polyIntPow_ratCast, polyIntPow_ratCast] at hc⟩,
            fperm% hctxF⟩
        · have hdEq0 : UL.length - VL.length = 0 := by
            have hne1 : UL.length - VL.length ≠ 1 := fun h => hdNe1
              (BitVec.eq_of_toNat_eq (by rw [hdNat]; exact h))
            rw [hdNat, show (1 : BitVec 64).toNat = 1 from rfl] at hd0
            exact res_eq0_of_le1_ne1 hd0 hne1
          exact hjH2 hOld mD ⟨stD, hZ, remV, hwfD, PoolState.Extends.refl stD, hdH, hdG',
            Or.inl ⟨hdEq0, rfl⟩, hmD⟩

private theorem res_loop_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    {ctx pool arena uP vP rP remP tH negSign hH remV : BitVec 64}
    {stL : PoolState} {ar0 arF : ArenaState} {A B UL VL : FmpzPoly} {gZ hZ tZ : Int}
    {maxN : Nat} {dU dV dR : BitVec 64 → Prop} {F : PoolState → Mem 64 → Prop}
    {mL : Mem 64}
    (hwfL : stL.Wf) (hremNe : remP ≠ 0#64)
    (hFmono : ∀ {s1 s2 m}, s1.Extends s2 → F s1 m → F s2 m)
    (hnsL01 : negSign = 0#64 ∨ negSign = 1#64) (hULnorm : zPolyIsNormal UL)
    (hVLnorm : zPolyIsNormal VL) (hVL1 : VL.length = 1) (hUL2 : 2 ≤ UL.length)
    (hULmax : UL.length ≤ maxN) (hmaxLt : maxN < 2 ^ 58) (hhNz : hZ ≠ 0)
    (hdh : BigInt.Denotes stL hH hZ) (htDen : BigInt.Denotes stL tH tZ)
    (hInvRes : (zPolyResultant A B : Rat) = (tZ : Rat) *
      ((if negSign = 0#64 then (1 : Rat) else -1) * qRes UL VL /
        ((gZ : Rat) ^ (VL.length - 1) * (hZ : Rat) ^ (UL.length - 2))))
    (hmL : (FlintPolyCtxPtrs ctx pool arena stL arF ⋆
      WithDom (FmpzPolyAtCap stL uP UL maxN) dU ⋆ WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆
      WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV ⋆ F stL) mL)
    (hRelRet : ∀ (ret : BitVec 64) (stF : PoolState) (remF : BitVec 64) (mF : Mem 64),
      stF.Wf → stL.Extends stF → (ret = biOom ∨ BigInt.Denotes stF ret (zPolyResultant A B)) →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
       WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remF ⋆ F stF) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (ret, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar0.top))) :
    wp Γ Q X (resLoopExitExpr pool arena uP vP remP tH negSign hH
      (BitVec.ofNat 64 ar0.top)) mL := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLUL, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
    (fperm% hmL : (WithDom (FmpzPolyAtCap stL uP UL maxN) dU ⋆ _) mL))
  obtain ⟨cVL, hsVL, _, _, hlenVL, _, _, hdenVL, hldCVL, _, _, hallVL⟩ := fmpzPolyAtCap_reads
    (withDom_elim (fperm% hmL : (WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆ _) mL))
  have hULpos : 1 ≤ UL.length := Nat.le_trans (by decide : 1 ≤ 2) hUL2
  have hdegU : (BitVec.ofNat 64 UL.length - 1).toNat = UL.length - 1 :=
    res_bv64_ofNat_sub1_toNat hULpos (res_lt64_of_le_58 hULmax hmaxLt)
  cases hVLc : VL with
  | nil => simp [hVLc] at hVL1
  | cons c0 tlV =>
    cases tlV with
    | cons _ _ => simp [hVLc] at hVL1
    | nil =>
      have h0ltV : 0 < VL.length := hVL1 ▸ Nat.zero_lt_one
      have h0ltHs : 0 < hsVL.length := hlenVL ▸ h0ltV
      have hc0Nz : c0 ≠ 0 := by
        have := zPolyIsNormal_last_ne_zero hVLnorm (by simp [hVLc]); simpa [hVLc] using this
      have hldV0 : loadVal mL i64 (cVL + 0 * 8) = some (hsVL[0]'h0ltHs) := by
        rw [show (0 : BitVec 64) * 8 = 0#64 * 8#64 from rfl, Ext.bv64_ptr_add_mul8]
        exact hallVL 0 h0ltHs
      have hdV0 : BigInt.Denotes stL (hsVL[0]'h0ltHs) c0 := by
        simpa [hVLc] using BigIntListDenotes.getElem hdenVL 0 h0ltHs h0ltV
      have hctxL := flintPolyCtxPtrs_unpack (m := mL) (fperm% hmL)
      unfold resLoopExitExpr
      fsteps_straight; refine wp_ld hldLUL ?_; fsteps_straight
      refine wp_ld hldCVL ?_; fsteps_straight; refine wp_ld hldV0 ?_; fsteps_straight
      let PF : PoolState → Mem 64 → Prop := fun stP =>
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena arF ⋆
        WithDom (FmpzPolyAtCap stP uP UL maxN) dU ⋆ WithDom (FmpzPolyAtCap stP vP [c0] maxN) dV ⋆
        WithDom (FmpzPolySlotCap rP maxN) dR ⋆ F stP
      have hdegGe1 : 1 ≤ (BitVec.ofNat 64 UL.length - 1).toNat := by
        rw [hdegU]; exact Nat.le_sub_of_add_le hUL2
      refine res_pow_div_exact_wp (P := PF) hPow hDivOom hwfL hremNe hdegGe1
        hdV0 hdh
        (fun {s1 s2 m} hE hm => by
          dsimp only [PF] at hm ⊢
          fsep_apply! [res_wd_mono hE] at hm
          have hF := sep_mono (P' := F s2) (fun _ => hFmono hE) (fperm% hm : (F s1 ⋆ _) m)
          fperm hF)
        (by dsimp only [PF]; rw [hVLc] at hctxL; fperm hctxL)
        (fun stF remF mF hwfF hExtLF hmF => by
          dsimp only [PF] at hmF
          fsep_apply [res_wd_to_slot (p := uP), res_wd_to_slot (p := vP)] at hmF
          have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
            (st := stF) (ar := arF) (m := mF) (fperm% hmF)
          exact hRelRet 0#64 stF remF mF hwfF hExtLF (Or.inl rfl) (fperm% hctxF))
        ?_
      intro rvH remF3 rvZ stF3 mF3 hwfF3 hExtLF3 hrvDen hDivExact hmF3
      dsimp only [PF] at hmF3; rw [hdegU] at hDivExact
      refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
      refine ⟨stF3, rvZ, tZ, _, hwfF3, hrvDen, BigInt.Denotes.mono hExtLF3 htDen,
        fperm% hmF3, ?_⟩
      dsimp only; intro rv2 stF4 mF4 hwfF4 hExt34 hrv2Res hmF4
      have hExtLF4 := PoolState.Extends.trans hExtLF3 hExt34
      fsep_apply [res_wd_to_slot (p := uP), res_wd_to_slot (p := vP)] at hmF4
      have hmF4' := sep_mono (P' := F stF4) (fun _ => hFmono hExt34)
        (fperm% hmF4 : (F stF3 ⋆ _) mF4)
      fbranch hrv20 hrv2Nz
      · have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
          (st := stF4) (ar := arF) (m := mF4) (fperm% hmF4')
        exact wp_ret_store_off_and (hRelRet 0#64 stF4 remF3 mF4 hwfF4 hExtLF4 (Or.inl rfl)
          (fperm% hctxF))
      · have hrv2Den : BigInt.Denotes stF4 rv2 (rvZ * tZ) := hrv2Res.resolve_left hrv2Nz
        refine wp_join_vars1 (t1 := i64) (fun rvFin mFin =>
          ∃ stFin : PoolState, stFin.Wf ∧ stL.Extends stFin ∧
            (rvFin = biOom ∨ BigInt.Denotes stFin rvFin (zPolyResultant A B)) ∧
            (FlintPolyCtxPtrs ctx pool arena stFin arF ⋆
             WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
             WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remF3 ⋆ F stFin) mFin) ?_ ?_
        · rintro _ rvFin mFin ⟨stFin, hwfFin, hExtLFin, hfinRes, hmFin⟩
          dsimp only [Blocks.get_here]
          exact wp_ret_store_off_and (hRelRet rvFin stFin remF3 mFin hwfFin hExtLFin hfinRes hmFin)
        · intro jRet hjRet; fbranch hnsNz hns0
          · have hns1 : negSign = 1#64 := hnsL01.resolve_left hnsNz
            refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
            refine ⟨stF4, rvZ * tZ, _, hwfF4, hrv2Den, fperm% hmF4', ?_⟩
            dsimp only; intro rv3 stF5 mF5 hwfF5 hExt45 hrv3Res hmF5
            have hmF5' := sep_mono (P' := F stF5) (fun _ => hFmono hExt45)
              (fperm% hmF5 : (F stF4 ⋆ _) mF5)
            have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
              (arenaPtr := arena) (st := stF5) (ar := arF) (m := mF5) (fperm% hmF5')
            have hresEq : -(rvZ * tZ) = zPolyResultant A B := by
              refine zPolyResultant_final_eq (sgn0 := -1) (sgn := -1) hULnorm hUL2 hc0Nz hhNz ?_
                rfl (by simpa only [res_sub1_sub1] using hDivExact)
                (by rw [Rat.intCast_neg, Rat.neg_mul, Rat.one_mul])
              rw [hVLc, hns1] at hInvRes; simpa [Rat.pow_zero, Rat.one_mul] using hInvRes
            exact hjRet rv3 mF5 ⟨stF5, hwfF5, PoolState.Extends.trans hExtLF4 hExt45,
              hrv3Res.imp_right (fun hd => hresEq ▸ hd), fperm% hctxF⟩
          · have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
              (arenaPtr := arena) (st := stF4) (ar := arF) (m := mF4) (fperm% hmF4')
            have hresEq : rvZ * tZ = zPolyResultant A B := by
              refine zPolyResultant_final_eq (sgn0 := 1) (sgn := 1) hULnorm hUL2 hc0Nz hhNz ?_ rfl
                (by simpa only [res_sub1_sub1] using hDivExact) (by rw [Rat.one_mul])
              rw [hVLc, hns0] at hInvRes; simpa [Rat.pow_zero, Rat.one_mul] using hInvRes
            exact hjRet rv2 mF4 ⟨stF4, hwfF4, hExtLF4, Or.inr (hresEq ▸ hrv2Den),
              fperm% hctxF⟩

private theorem res_prs_step_nz_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hSdiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    {ctx pool arena uP vP rP remP dVal gH hH ns' remV : BitVec 64}
    {stR : PoolState} {ar0 arF : ArenaState} {A B UL VL RL : FmpzPoly} {gZ hZ tZ : Int}
    {maxN : Nat} {dU dV dR : BitVec 64 → Prop} {F : PoolState → Mem 64 → Prop} {mR : Mem 64}
    {jLoop : Cont [i64, i64, i64]}
    (hwfR : stR.Wf) (hremNe : remP ≠ 0#64) (harF : arF.Wf)
    (hFmono : ∀ {s1 s2 m}, s1.Extends s2 → F s1 m → F s2 m)
    (hneRV : rP ≠ vP) (hneUV : uP ≠ vP)
    (hULnorm : zPolyIsNormal UL) (hVLnorm : zPolyIsNormal VL)
    (hVL2 : 2 ≤ VL.length) (hVLUL : VL.length ≤ UL.length) (hULmax : UL.length ≤ maxN)
    (hmaxLt : maxN < 2 ^ 58) (hRLne : RL ≠ []) (hRLlt : RL.length < VL.length)
    (hgNz : gZ ≠ 0) (hhNz : hZ ≠ 0)
    (hdg : BigInt.Denotes stR gH gZ) (hdh : BigInt.Denotes stR hH hZ)
    (hPremSpec : zPolyPseudoRemSpec RL UL VL) (hdNat : dVal.toNat = UL.length - VL.length)
    (sgnOld sgnNew : Rat)
    (hsgnEq : sgnNew = (if ((UL.length - 1) * (VL.length - 1)) % 2 = 0 then sgnOld else -sgnOld))
    (hInvRes : (zPolyResultant A B : Rat) = (tZ : Rat) *
      (sgnOld * qRes UL VL / ((gZ : Rat) ^ (VL.length - 1) * (hZ : Rat) ^ (UL.length - 2))))
    (hmR : (FlintPolyCtxPtrs ctx pool arena stR arF ⋆
      WithDom (FmpzPolyAtCap stR uP UL maxN) dU ⋆ WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆
      WithDom (FmpzPolyAtCap stR rP RL maxN) dR ⋆ cell64 remP remV ⋆ F stR) mR)
    (hFail : ∀ (stF : PoolState) (remF : BitVec 64) (mF : Mem 64), stF.Wf → stR.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
       WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remF ⋆ F stF) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar0.top)))
    (hNext : ∀ (gNew hNew remH : BitVec 64) (VL' : FmpzPoly) (hZ' : Int) (stH : PoolState)
      (mH : Mem 64), stH.Wf → stR.Extends stH → zPolyIsNormal VL' →
      1 ≤ VL'.length → VL'.length < VL.length → zPolyLead VL ≠ 0 → hZ' ≠ 0 →
      BigInt.Denotes stH gNew (zPolyLead VL) → BigInt.Denotes stH hNew hZ' →
      (zPolyResultant A B : Rat) = (tZ : Rat) *
        (sgnNew * qRes VL VL' / ((zPolyLead VL : Rat) ^ (VL'.length - 1) *
          (hZ' : Rat) ^ (VL.length - 2))) →
      (FlintPolyCtxPtrs ctx pool arena stH arF ⋆
       WithDom (FmpzPolyAtCap stH uP VL maxN) dU ⋆ WithDom (FmpzPolyAtCap stH vP VL' maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remH ⋆ F stH) mH →
      jLoop (ns', gNew, hNew, ()) mH) :
    wp Γ Q X (resPrsStepNzExpr ctx pool arena uP vP rP remP dVal gH hH ns'
      (BitVec.ofNat 64 ar0.top) (BitVec.ofNat 64 arF.top) jLoop) mR := by
  have hVLmax : VL.length ≤ maxN := Nat.le_trans hVLUL hULmax
  have hRLmax : RL.length ≤ maxN := Nat.le_trans (Nat.le_of_lt hRLlt) hVLmax
  have hVLpos : 1 ≤ VL.length := Nat.le_trans (by decide : 1 ≤ 2) hVL2
  have hdegV : (BitVec.ofNat 64 VL.length - 1).toNat = VL.length - 1 :=
    res_bv64_ofNat_sub1_toNat hVLpos (res_lt64_of_le_58 hVLmax hmaxLt)
  have hctxR := flintPolyCtxPtrs_unpack (m := mR) (fperm% hmR)
  fsep_apply [res_wd_to_slot (p := uP)] at hctxR
  unfold resPrsStepNzExpr
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨stR, arF, VL, maxN, maxN, dU, dV, _, hwfR, harF,
    by unfold FmpzPolyUnaryCapPre; simp only [hneUV, ↓reduceIte]; fperm hctxR, ?_⟩
  dsimp only; intro rcS arS alS dS mS _ _ _ _ hNoReS
  obtain ⟨hare, hde, hale⟩ := hNoReS hVLmax; subst arS dS alS
  constructor; rotate_left 1
  · intro hrc hmF; subst hrc; fsteps_straight; refine res_wp_jnz_t rfl ?_
    simp only [FmpzPolyUnaryCapFail, FmpzPolyUnaryCapRest, hneUV, ↓reduceIte] at hmF
    fsep_apply [res_wd_to_slot (p := vP), res_wd_to_slot (p := rP)] at hmF
    have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
      (arenaPtr := arena) (st := stR) (ar := arF) (m := mS) (fperm% hmF)
    exact wp_ret_store_off_and (hFail stR remV mS hwfR (PoolState.Extends.refl stR) (fperm% hctxF))
  · intro hrc hmS; subst hrc; fsteps_straight; refine res_wp_jnz_f rfl ?_
    simp only [FmpzPolyUnaryCapPost, FmpzPolyUnaryCapRest, hneUV, ↓reduceIte] at hmS
    refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
    refine ⟨stR, hZ, _, hwfR, hdh, fperm% hmS, ?_⟩
    dsimp only; intro hdH stP1 mP1 hwfP1 hExtRP1 hhdRes hmP1
    fsep_apply! [res_wd_mono hExtRP1] at hmP1
    have hmP1' := sep_mono (P' := F stP1) (fun _ => hFmono hExtRP1) (fperm% hmP1 : (F stR ⋆ _) mP1)
    fbranch hhd0 hhdNz
    · fsep_apply [res_wd_to_slot (p := uP), res_wd_to_slot (p := vP),
        res_wd_to_slot (p := rP)] at hmP1'
      have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
        (arenaPtr := arena) (st := stP1) (ar := arF) (m := mP1) (fperm% hmP1')
      exact wp_ret_store_off_and (hFail stP1 remV mP1 hwfP1 hExtRP1 (fperm% hctxF))
    · have hhdDen : BigInt.Denotes stP1 hdH (polyIntPow hZ (UL.length - VL.length)) := by
        have := hhdRes.resolve_left hhdNz; rwa [hdNat] at this
      refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
      refine ⟨stP1, gZ, polyIntPow hZ (UL.length - VL.length), _, hwfP1,
        BigInt.Denotes.mono hExtRP1 hdg, hhdDen, fperm% hmP1', ?_⟩
      dsimp only; intro divH stP2 mP2 hwfP2 hExt12 hdivRes hmP2
      have hExtRP2 := PoolState.Extends.trans hExtRP1 hExt12
      fsep_apply [res_wd_to_slot (p := vP)] at hmP2
      fsep_apply! [res_wd_mono hExt12] at hmP2
      have hmP2' := sep_mono (P' := F stP2) (fun _ => hFmono hExt12)
        (fperm% hmP2 : (F stP1 ⋆ _) mP2)
      have hctxP2 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
        (arenaPtr := arena) (st := stP2) (ar := arF) (m := mP2) (fperm% hmP2')
      fbranch hdv0 hdvNz
      · fsep_apply [res_wd_to_slot (p := uP), res_wd_to_slot (p := rP)] at hctxP2
        exact wp_ret_store_off_and (hFail stP2 remV mP2 hwfP2 hExtRP2 (fperm% hctxP2))
      · let divZ := gZ * polyIntPow hZ (UL.length - VL.length)
        have hdivNz : divZ ≠ 0 := Int.mul_ne_zero hgNz
          (by rw [polyIntPow_eq_pow]; exact Int.pow_ne_zero hhNz)
        have hdivDen : BigInt.Denotes stP2 divH divZ := hdivRes.resolve_left hdvNz
        refine wp_call_spec hSdiv ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, arena, stP2, arF, RL, divZ, maxN, maxN, dV, dR, _, hwfP2, harF,
          hdivDen, by unfold FmpzPolyUnaryCapPre; simp only [hneRV.symm, ↓reduceIte]
                      fperm hctxP2, ?_⟩
        dsimp only; intro rcD stD arD alD dRD mD _ hwfD hExt2D _ _ _ hNoReD
        obtain ⟨hare, hde, hale⟩ := hNoReD hRLmax; subst arD dRD alD
        have hExtRD := PoolState.Extends.trans hExtRP2 hExt2D
        constructor; rotate_left 1
        · intro hrcD hmF; subst hrcD; fsteps_straight; refine res_wp_jnz_t rfl ?_
          simp only [FmpzPolyUnaryCapFail, FmpzPolyUnaryCapRest, hneRV.symm, ↓reduceIte] at hmF
          fsep_apply [res_wd_to_slot (p := uP), res_wd_to_slot (p := rP)] at hmF
          have hmF' := sep_mono (P' := F stD) (fun _ => hFmono hExt2D)
            (fperm% hmF : (F stP2 ⋆ _) mD)
          exact wp_ret_store_off_and (hFail stD remV mD hwfD hExtRD (fperm% hmF'))
        · intro hrcD _ hScR hmD; subst hrcD; fsteps_straight; refine res_wp_jnz_f rfl ?_
          simp only [FmpzPolyUnaryCapPost, FmpzPolyUnaryCapRest, hneRV.symm, ↓reduceIte] at hmD
          let VL' := zPolyNormalise (RL.map fun x => x.ediv divZ)
          have hVL'len : VL'.length = RL.length :=
            zPolyScale_len_eq hdivNz (zPolyIsNormal_normalise _) hRLne hScR
          have hVL'pos : 1 ≤ VL'.length := hVL'len.symm ▸ res_pos_of_ne_nil hRLne
          fsep_apply [res_wd_to_slot (p := rP), res_wd_mono (p := uP) hExt2D] at hmD
          have hmD' := sep_mono (P' := F stD) (fun _ => hFmono hExt2D)
            (fperm% hmD : (F stP2 ⋆ _) mD)
          obtain ⟨cUD, hsUD, _, _, hlenUD, _, _, hdenUD, hldCUD, hldLUD, _, hallUD⟩ :=
            fmpzPolyAtCap_reads (withDom_elim (fperm% hmD' :
              (WithDom (FmpzPolyAtCap stD uP VL maxN) dU ⋆ _) mD))
          have hm1ltV : VL.length - 1 < VL.length := res_sub1_lt_of_pos hVLpos
          have hm1ltHs : VL.length - 1 < hsUD.length := hlenUD ▸ hm1ltV
          have hldG' : loadVal mD i64 (cUD + (BitVec.ofNat 64 VL.length - 1) * 8) =
              some (hsUD[VL.length - 1]'hm1ltHs) := by
            rw [show (8 : BitVec 64) = 8#64 from rfl, Ext.bv64_ptr_add_mul8, hdegV]
            exact hallUD (VL.length - 1) hm1ltHs
          have hdG' : BigInt.Denotes stD (hsUD[VL.length - 1]'hm1ltHs) (zPolyLead VL) := by
            rw [zPolyLead_eq_getD hVLnorm (res_ne_nil_of_ge2 hVL2), list_getD_lt hm1ltV]
            exact BigIntListDenotes.getElem hdenUD (VL.length - 1) hm1ltHs hm1ltV
          fsteps_straight; refine wp_ld hldCUD ?_; fsteps_straight
          refine wp_ld hldLUD ?_; fsteps_straight; refine wp_ld hldG' ?_; fsteps_straight
          exact res_update_h_wp (F := F) hPow hDivOom hwfD hremNe hFmono hULnorm hVLnorm
            (zPolyIsNormal_normalise _) hVL2 hVLUL hRLne hRLlt hgNz hhNz rfl hScR
            hPremSpec hdNat hdG' (BigInt.Denotes.mono hExtRD hdh)
            sgnOld sgnNew hsgnEq hInvRes (fperm% hmD')
            (fun stF remF mF hwfF hExtDF hmF =>
              hFail stF remF mF hwfF (PoolState.Extends.trans hExtRD hExtDF) hmF)
            (fun hNew remH hZ' stH mH hwfH hExtDH hg'Nz hh'Nz hdg' hdh' hInv' hmH =>
              hNext (hsUD[VL.length - 1]'hm1ltHs) hNew remH VL' hZ' stH mH hwfH
                (PoolState.Extends.trans hExtRD hExtDH) (zPolyIsNormal_normalise _)
                hVL'pos (hVL'len ▸ hRLlt) hg'Nz hh'Nz hdg' hdh' hInv' hmH)

private theorem res_prs_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hSdiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzCapSpec)
    (hPrem : Γ.Has "fmpz_poly_pseudo_rem" fmpzPolyPseudoRemCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    {ctx pool arena uP vP rP remP dVal gH hH ns' remV : BitVec 64}
    {stL : PoolState} {ar0 arF : ArenaState} {A B UL VL : FmpzPoly} {gZ hZ tZ : Int}
    {maxN : Nat} {dU dV dR : BitVec 64 → Prop} {F : PoolState → Mem 64 → Prop} {mL : Mem 64}
    {jLoop : Cont [i64, i64, i64]}
    (hwfL : stL.Wf) (hremNe : remP ≠ 0#64) (harF : arF.Wf)
    (hFmono : ∀ {s1 s2 m}, s1.Extends s2 → F s1 m → F s2 m)
    (hULnorm : zPolyIsNormal UL) (hVLnorm : zPolyIsNormal VL)
    (hVL2 : 2 ≤ VL.length) (hVLUL : VL.length ≤ UL.length) (hULmax : UL.length ≤ maxN)
    (hmaxLt : maxN < 2 ^ 58) (hgNz : gZ ≠ 0) (hhNz : hZ ≠ 0)
    (hdg : BigInt.Denotes stL gH gZ) (hdh : BigInt.Denotes stL hH hZ)
    (hdNat : dVal.toNat = UL.length - VL.length)
    (sgnOld sgnNew : Rat)
    (hsgnEq : sgnNew = (if ((UL.length - 1) * (VL.length - 1)) % 2 = 0 then sgnOld else -sgnOld))
    (hInvRes : (zPolyResultant A B : Rat) = (tZ : Rat) *
      (sgnOld * qRes UL VL / ((gZ : Rat) ^ (VL.length - 1) * (hZ : Rat) ^ (UL.length - 2))))
    (hmL : (FlintPolyCtxPtrs ctx pool arena stL arF ⋆
      WithDom (FmpzPolyAtCap stL uP UL maxN) dU ⋆ WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆
      WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV ⋆ F stL) mL)
    (hRelRet : ∀ (ret : BitVec 64) (stF : PoolState) (remF : BitVec 64) (mF : Mem 64),
      stF.Wf → stL.Extends stF → (ret = biOom ∨ BigInt.Denotes stF ret (zPolyResultant A B)) →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
       WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remF ⋆ F stF) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (ret, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar0.top)))
    (hNext : ∀ (gNew hNew remH : BitVec 64) (VL' : FmpzPoly) (hZ' : Int) (stH : PoolState)
      (mH : Mem 64), stH.Wf → stL.Extends stH → zPolyIsNormal VL' →
      1 ≤ VL'.length → VL'.length < VL.length → zPolyLead VL ≠ 0 → hZ' ≠ 0 →
      BigInt.Denotes stH gNew (zPolyLead VL) → BigInt.Denotes stH hNew hZ' →
      (zPolyResultant A B : Rat) = (tZ : Rat) *
        (sgnNew * qRes VL VL' / ((zPolyLead VL : Rat) ^ (VL'.length - 1) *
          (hZ' : Rat) ^ (VL.length - 2))) →
      (FlintPolyCtxPtrs ctx pool arena stH arF ⋆
       WithDom (FmpzPolyAtCap stH uP VL maxN) dU ⋆ WithDom (FmpzPolyAtCap stH vP VL' maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remH ⋆ F stH) mH →
      jLoop (ns', gNew, hNew, ()) mH) :
    wp Γ Q X (resPrsStepExpr ctx pool arena uP vP rP remP dVal gH hH ns'
      (BitVec.ofNat 64 ar0.top) (BitVec.ofNat 64 arF.top) jLoop) mL := by
  have hneRU : rP ≠ uP := fmpzPolySlotCap_atCap_ne (m := mL) (fperm% hmL)
  have hneRV : rP ≠ vP := fmpzPolySlotCap_atCap_ne (m := mL) (fperm% hmL)
  have hneUV : uP ≠ vP := fmpzPolyAtCap_atCap_ne (m := mL) (fperm% hmL)
  unfold resPrsStepExpr
  refine wp_call_spec hPrem ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, stL, arF, UL, VL, maxN, maxN, maxN, dR, dU, dV, _, hwfL, harF,
    by unfold FmpzPolyBinCapPre; simp only [hneRU, hneRV, hneUV, ↓reduceIte]; fperm hmL, ?_⟩
  dsimp only; intro rcR stR arR alR dRR mR _ hwfR hExtLR _ _ _ hNoReR
  obtain ⟨hare, hde, hale⟩ := hNoReR (Nat.le_trans (Nat.min_le_left _ _) hULmax); subst arR dRR alR
  constructor; rotate_left 1
  · intro hrcR hmF; subst hrcR; fsteps_straight; refine res_wp_jnz_t rfl ?_
    simp only [FmpzPolyBinCapFail, FmpzPolyBinCapRest, hneRU, hneRV, hneUV, ↓reduceIte] at hmF
    fsep_apply [res_wd_to_slot (p := uP), res_wd_to_slot (p := vP)] at hmF
    have hmF' := sep_mono (P' := F stR) (fun _ => hFmono hExtLR) (fperm% hmF : (F stL ⋆ _) mR)
    exact wp_ret_store_off_and (hRelRet 0#64 stR remV mR hwfR hExtLR (Or.inl rfl) (fperm% hmF'))
  · intro hrcR RL hPremSpec hmR; subst hrcR; fsteps_straight; refine res_wp_jnz_f rfl ?_
    simp only [FmpzPolyBinCapPost, FmpzPolyBinCapRest, hneRU, hneRV, hneUV, ↓reduceIte] at hmR
    have hmR' := sep_mono (P' := F stR) (fun _ => hFmono hExtLR) (fperm% hmR : (F stL ⋆ _) mR)
    obtain ⟨_, _, _, _, _, _, _, _, _, hldLRL, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
      (fperm% hmR' : (WithDom (FmpzPolyAtCap stR rP RL maxN) dR ⋆ _) mR))
    have hRLle : RL.length ≤ maxN := by
      rcases hPremSpec.2.2.1 with h0 | hlt
      · rw [h0]; exact Nat.zero_le maxN
      · rw [← hVLnorm] at hlt
        exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_trans hVLUL hULmax)
    fsteps_straight; refine wp_ld hldLRL ?_; fsteps_straight
    fbranch hRL0 hRLnz
    · have hRLeq : RL = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hRL0
        rwa [res_bv64_ofNat_toNat (res_lt64_of_le_58 hRLle hmaxLt)] at this)
      rw [hRLeq] at hPremSpec
      have hq0 := qRes_eq_zero_of_pseudoRem_zero hULnorm hVLnorm hVL2 hVLUL hPremSpec
      have hRes0 : zPolyResultant A B = 0 := by
        apply Rat.intCast_inj.mp
        rw [hInvRes, hq0, Rat.mul_zero, res_rat_zero_div, Rat.mul_zero]; rfl
      fsep_apply [res_wd_to_slot (p := uP), res_wd_to_slot (p := vP),
        res_wd_to_slot (p := rP)] at hmR'
      exact wp_ret_store_off_and (hRelRet 1#64 stR remV mR hwfR hExtLR
        (Or.inr (by rw [hRes0]; exact BigInt.Denotes.zero stR)) (fperm% hmR'))
    · have hRLne : RL ≠ [] := fun h => hRLnz (by rw [h]; rfl)
      have hRLlt : RL.length < VL.length := by
        have := hPremSpec.2.2.1.resolve_left hRLne; rwa [← hVLnorm] at this
      exact res_prs_step_nz_wp (F := F) hPow hMulOom hSdiv hSet hDivOom hwfR hremNe harF hFmono
        hneRV hneUV hULnorm hVLnorm hVL2 hVLUL hULmax hmaxLt hRLne hRLlt hgNz hhNz
        (BigInt.Denotes.mono hExtLR hdg) (BigInt.Denotes.mono hExtLR hdh) hPremSpec hdNat
        sgnOld sgnNew hsgnEq hInvRes (fperm% hmR')
        (fun stF remF mF hwfF hExtRF hmF =>
          hRelRet 0#64 stF remF mF hwfF (PoolState.Extends.trans hExtLR hExtRF) (Or.inl rfl) hmF)
        (fun gNew hNew remH VL' hZ' stH mH hwfH hExtRH hVL'n hVL'p hVL'lt hg' hh' hdg' hdh' hI
          hmH =>
          hNext gNew hNew remH VL' hZ' stH mH hwfH (PoolState.Extends.trans hExtLR hExtRH)
            hVL'n hVL'p hVL'lt hg' hh' hdg' hdh' hI hmH)

private theorem res_prs_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hSdiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzCapSpec)
    (hPrem : Γ.Has "fmpz_poly_pseudo_rem" fmpzPolyPseudoRemCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    {ctx pool arena a b uP vP rP remP tH negSign0 remV0 : BitVec 64}
    {st0 : PoolState} {ar0 arF : ArenaState} {A B U0 V0 : FmpzPoly} {tZ : Int}
    {allocA allocB maxN : Nat} {dA dB dU dV dR : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m0 : Mem 64}
    (hwf0 : st0.Wf) (hremNe : remP ≠ 0#64)
    (hInvF : ArenaFrameInv ar0 arF (fun k => dU k ∨ dV k ∨ dR k ∨ inRange remP 8 k))
    (hns01 : negSign0 = 0#64 ∨ negSign0 = 1#64) (hU0norm : zPolyIsNormal U0)
    (hV0norm : zPolyIsNormal V0) (hV02 : 2 ≤ V0.length) (hV0U0 : V0.length ≤ U0.length)
    (hU0max : U0.length ≤ maxN) (hmaxLt : maxN < 2 ^ 58) (htDen : BigInt.Denotes st0 tH tZ)
    (hResInit : (zPolyResultant A B : Rat) =
      (tZ : Rat) * ((if negSign0 = 0#64 then (1 : Rat) else -1) * qRes U0 V0))
    (hm0 : (FlintPolyCtxPtrs ctx pool arena st0 arF ⋆
      WithDom (FmpzPolyAtCap st0 uP U0 maxN) dU ⋆ WithDom (FmpzPolyAtCap st0 vP V0 maxN) dV ⋆
      WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV0 ⋆ MemDom ar0.retired ⋆
      WithDom (FmpzPolyAtCap st0 a A allocA) dA ⋆ WithDom (FmpzPolyAtCap st0 b B allocB) dB ⋆ R) m0)
    (hDone : ∀ (ret : BitVec 64) (stF : PoolState) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (ret = biOom ∨ BigInt.Denotes stF ret (zPolyResultant A B)) →
      (FlintPolyCtxAt ctx stF ar0 ⋆ WithDom (FmpzPolyAtCap stF a A allocA) dA ⋆
       WithDom (FmpzPolyAtCap stF b B allocB) dB ⋆ R) mF → Q (ret, ()) mF) :
    wp Γ Q X (resPrsLoopExpr ctx pool arena uP vP rP remP tH (BitVec.ofNat 64 ar0.top)
      (BitVec.ofNat 64 arF.top) negSign0) m0 := by
  let F : PoolState → Mem 64 → Prop := fun stP =>
    MemDom ar0.retired ⋆ WithDom (FmpzPolyAtCap stP a A allocA) dA ⋆
    WithDom (FmpzPolyAtCap stP b B allocB) dB ⋆ R
  have hFmono : ∀ {s1 s2 m}, s1.Extends s2 → F s1 m → F s2 m := by
    intro s1 s2 m hE hm; dsimp only [F] at hm ⊢
    fsep_apply! [res_wd_mono hE] at hm; fperm hm
  have hRelRet : ∀ (ret : BitVec 64) (stF : PoolState) (remV : BitVec 64) (mF : Mem 64),
      stF.Wf → st0.Extends stF → (ret = biOom ∨ BigInt.Denotes stF ret (zPolyResultant A B)) →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
       WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV ⋆ F stF) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (ret, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar0.top)) := by
    intro ret stF remV mF hwfF hExtF hret hmF
    dsimp only [F] at hmF
    obtain ⟨hstTop, hmRel⟩ := arena_release_3polys_cell (m := mF) hInvF (fperm% hmF)
    exact ⟨hstTop, hDone ret stF _ hwfF hExtF hret
      (by have hAt := flintPolyCtxPtrs_to_at hmRel; fperm hAt)⟩
  unfold resPrsLoopExpr
  refine wp_loop_group (fun k xs mL =>
    ∃ (stL : PoolState) (UL VL : FmpzPoly) (gZ hZ : Int) (remV : BitVec 64),
      VL.length = k ∧ stL.Wf ∧ st0.Extends stL ∧
      (xs.1 = 0#64 ∨ xs.1 = 1#64) ∧ zPolyIsNormal UL ∧ zPolyIsNormal VL ∧
      1 ≤ VL.length ∧ 2 ≤ UL.length ∧ VL.length ≤ UL.length ∧ UL.length ≤ maxN ∧
      gZ ≠ 0 ∧ hZ ≠ 0 ∧ BigInt.Denotes stL xs.2.1 gZ ∧ BigInt.Denotes stL xs.2.2.1 hZ ∧
      (zPolyResultant A B : Rat) = (tZ : Rat) *
        ((if xs.1 = 0#64 then (1 : Rat) else -1) * qRes UL VL /
          ((gZ : Rat) ^ (VL.length - 1) * (hZ : Rat) ^ (UL.length - 2))) ∧
      (FlintPolyCtxPtrs ctx pool arena stL arF ⋆
       WithDom (FmpzPolyAtCap stL uP UL maxN) dU ⋆ WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV ⋆ F stL) mL) ?_ ?_
  · rintro _ k ⟨negSign, gH, hH, ⟨⟩⟩ mL hBack ⟨stL, UL, VL, gZ, hZ, remV, hkV, hwfL, hExt0L,
      hnsL01, hULnorm, hVLnorm, hVLpos, hUL2, hVLUL, hULmax, hgNz, hhNz, hdg, hdh, hInvRes, hmL⟩
    dsimp only [Blocks.get_here]
    obtain ⟨_, _, _, _, _, _, _, _, _, hldLUL, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
      (fperm% hmL : (WithDom (FmpzPolyAtCap stL uP UL maxN) dU ⋆ _) mL))
    obtain ⟨_, _, _, _, _, _, _, _, _, hldLVL, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
      (fperm% hmL : (WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆ _) mL))
    have hULlt64 : UL.length < 2 ^ 64 := res_lt64_of_le_58 hULmax hmaxLt
    have hVLlt64 : VL.length < 2 ^ 64 := Nat.lt_of_le_of_lt hVLUL hULlt64
    have hVLNat : (BitVec.ofNat 64 VL.length).toNat = VL.length := res_bv64_ofNat_toNat hVLlt64
    have hdegU : (BitVec.ofNat 64 UL.length - 1).toNat = UL.length - 1 :=
      res_bv64_ofNat_sub1_toNat (Nat.le_trans (by decide : 1 ≤ 2) hUL2) hULlt64
    fsteps_straight; refine wp_ld hldLVL ?_; fsteps_straight
    fbranch hVgt1 hVle1
    · have hVL2 : 2 ≤ VL.length := by
        rw [hVLNat, show (1 : BitVec 64).toNat = 1 from rfl] at hVgt1; exact hVgt1
      have hdegV : (BitVec.ofNat 64 VL.length - 1).toNat = VL.length - 1 :=
        res_bv64_ofNat_sub1_toNat hVLpos hVLlt64
      have hdNat : ((BitVec.ofNat 64 UL.length - 1) -
          (BitVec.ofNat 64 VL.length - 1)).toNat = UL.length - VL.length :=
        res_bv64_sub_deg_toNat hVLpos hVLUL hULlt64
      let ns' := if ((UL.length - 1) % 2 = 1 ∧ (VL.length - 1) % 2 = 1)
        then negSign ^^^ 1#64 else negSign
      have hns'01 : ns' = 0#64 ∨ ns' = 1#64 := by
        dsimp only [ns']; split
        · rcases hnsL01 with rfl | rfl <;> decide
        · exact hnsL01
      have hsgn'Eq := res_parity_mul_sgn (UL.length - 1) (VL.length - 1) negSign hnsL01
      fsteps_straight; refine wp_ld hldLUL ?_; fsteps_straight; refine wp_ld hldLVL ?_
      fsteps_straight
      refine wp_join_vars1 (t1 := i64) (fun ns2 m2 => ns2 = ns' ∧ m2 = mL) ?_ ?_
      · rintro _ ns2 m2 ⟨hns2e, hm2e⟩; subst ns2 m2; dsimp only [Blocks.get_here]
        exact res_prs_step_wp (F := F) hPow hMulOom hSdiv hPrem hSet hDivOom hwfL hremNe hInvF.1
          hFmono
          hULnorm hVLnorm hVL2 hVLUL hULmax hmaxLt hgNz hhNz hdg hdh hdNat
          (if negSign = 0#64 then 1 else -1) (if ns' = 0#64 then 1 else -1) hsgn'Eq hInvRes hmL
          (fun ret stF remF mF hwfF hExtLF hret hmF =>
            hRelRet ret stF remF mF hwfF (PoolState.Extends.trans hExt0L hExtLF) hret hmF)
          (fun gNew hNew remH VL' hZ' stH mH hwfH hExtLH hVL'n hVL'p hVL'lt hg' hh' hdg' hdh' hI
            hmH => hBack VL'.length (ns', gNew, hNew, ()) mH (hkV ▸ hVL'lt)
            ⟨stH, VL, VL', zPolyLead VL, hZ', remH, rfl, hwfH,
              PoolState.Extends.trans hExt0L hExtLH, hns'01, hVLnorm, hVL'n, hVL'p, hVL2,
              Nat.le_of_lt hVL'lt, Nat.le_trans hVLUL hULmax, hg', hh', hdg', hdh', hI, hmH⟩)
      · intro jNs hjNs
        have hbitU : ((BitVec.ofNat 64 UL.length - 1) &&& 1).toNat = (UL.length - 1) % 2 := by
          rw [BitVec.toNat_and, hdegU, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.and_one_is_mod]
        have hbitV : ((BitVec.ofNat 64 VL.length - 1) &&& 1).toNat = (VL.length - 1) % 2 := by
          rw [BitVec.toNat_and, hdegV, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.and_one_is_mod]
        fbranch hUodd hUeven
        · have hoU : (UL.length - 1) % 2 = 1 := res_mod2_eq_one_of_ne_zero fun h =>
            hUodd (BitVec.eq_of_toNat_eq (by rw [hbitU]; exact h))
          fbranch hVodd hVeven
          · have hoV : (VL.length - 1) % 2 = 1 := res_mod2_eq_one_of_ne_zero fun h =>
              hVodd (BitVec.eq_of_toNat_eq (by rw [hbitV]; exact h))
            exact hjNs (negSign ^^^ 1#64) mL
              ⟨by simp only [ns', hoU, hoV, and_self, ↓reduceIte], rfl⟩
          · have heV : (VL.length - 1) % 2 = 0 := by
              have := congrArg BitVec.toNat hVeven; rwa [hbitV] at this
            exact hjNs negSign mL ⟨by simp only [ns', heV, show (0 : Nat) ≠ 1 by decide, and_false,
              ↓reduceIte], rfl⟩
        · have heU : (UL.length - 1) % 2 = 0 := by
            have := congrArg BitVec.toNat hUeven; rwa [hbitU] at this
          exact hjNs negSign mL ⟨by simp only [ns', heU, show (0 : Nat) ≠ 1 by decide, false_and,
            ↓reduceIte], rfl⟩
    · have hVL1 : VL.length = 1 := by
        rw [hVLNat, show (1 : BitVec 64).toNat = 1 from rfl] at hVle1
        exact res_eq1_of_pos_le1 hVLpos hVle1
      exact res_loop_exit_wp (F := F) hPow hMulOom hDivOom hNegOom hwfL hremNe hFmono hnsL01
        hULnorm hVLnorm
        hVL1 hUL2 hULmax hmaxLt hhNz hdh (BigInt.Denotes.mono hExt0L htDen) hInvRes hmL
        (fun ret stF remF mF hwfF hExtLF hret hmF =>
          hRelRet ret stF remF mF hwfF (PoolState.Extends.trans hExt0L hExtLF) hret hmF)
  · intro jL hjL; fsteps_straight
    refine hjL V0.length (negSign0, 3#64, 3#64, ()) m0 ⟨st0, U0, V0, 1, 1, remV0, rfl, hwf0,
      PoolState.Extends.refl st0, hns01, hU0norm, hV0norm,
      Nat.le_trans (by decide : 1 ≤ 2) hV02, Nat.le_trans hV02 hV0U0, hV0U0, hU0max,
      by decide, by decide, BigInt.Denotes.one st0, BigInt.Denotes.one st0, ?_,
      by dsimp only [F]; fperm hm0⟩
    dsimp only
    rw [show ((1 : Int) : Rat) = 1 from rfl, rat_one_pow, rat_one_pow, Rat.mul_one, res_rat_div_one]
    exact hResInit

private theorem res_alloc_and_run_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hSdiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzCapSpec)
    (hPrem : Γ.Has "fmpz_poly_pseudo_rem" fmpzPolyPseudoRemCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    {ctx pool arena a b ca cb tH : BitVec 64}
    {st st5 : PoolState} {ar : ArenaState} {A B : FmpzPoly} {allocA allocB : Nat}
    {dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hwf5 : st5.Wf) (hExt05 : st.Extends st5) (harWf : ar.Wf)
    (hnormA : zPolyIsNormal A) (hnormB : zPolyIsNormal B)
    (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length)
    (hAlt58 : A.length < 2 ^ 58) (hBlt58 : B.length < 2 ^ 58)
    (hcaPos : 0 < zPolyContent A) (hcbPos : 0 < zPolyContent B)
    (hcaDen : BigInt.Denotes st5 ca (zPolyContent A : Int))
    (hcbDen : BigInt.Denotes st5 cb (zPolyContent B : Int))
    (htDen : BigInt.Denotes st5 tH
      (polyIntPow (zPolyContent A : Int) (B.length - 1) *
       polyIntPow (zPolyContent B : Int) (A.length - 1)))
    (hm5 : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆
      FlintArenaAt arena ar ⋆ WithDom (FmpzPolyAtCap st5 a A allocA) dA ⋆
      WithDom (FmpzPolyAtCap st5 b B allocB) dB ⋆ R) m5)
    (hFinish : ∀ res st' m', st'.Wf → st.Extends st' →
      (res = biOom ∨ BigInt.Denotes st' res (zPolyResultant A B)) →
      (FlintPolyCtxAt ctx st' ar ⋆ WithDom (FmpzPolyAtCap st' a A allocA) dA ⋆
       WithDom (FmpzPolyAtCap st' b B allocB) dB ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (resAllocSub ctx a b pool arena ca cb tH (BitVec.ofNat 64 (max A.length B.length)))
      m5 := by
  let maxN := max A.length B.length
  let tZ := polyIntPow (zPolyContent A : Int) (B.length - 1) *
    polyIntPow (zPolyContent B : Int) (A.length - 1)
  have hAne : A ≠ [] := res_ne_nil_of_ge2 hA2
  have hBne : B ≠ [] := res_ne_nil_of_ge2 hB2
  have hApos : 1 ≤ A.length := Nat.le_trans (by decide : 1 ≤ 2) hA2
  have hBpos : 1 ≤ B.length := Nat.le_trans (by decide : 1 ≤ 2) hB2
  have hmaxLt58 : maxN < 2 ^ 58 := Nat.max_lt.mpr ⟨hAlt58, hBlt58⟩
  have hmaxPos : 0 < maxN := Nat.lt_of_lt_of_le hApos (Nat.le_max_left _ _)
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length :=
    res_bv64_ofNat_toNat (res_lt64_of_58 hAlt58)
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length :=
    res_bv64_ofNat_toNat (res_lt64_of_58 hBlt58)
  have hAsub : (BitVec.ofNat 64 A.length - 1).toNat = A.length - 1 :=
    res_bv64_ofNat_sub1_toNat hApos (res_lt64_of_58 hAlt58)
  have hBsub : (BitVec.ofNat 64 B.length - 1).toNat = B.length - 1 :=
    res_bv64_ofNat_sub1_toNat hBpos (res_lt64_of_58 hBlt58)
  have hcaNz : (zPolyContent A : Int) ≠ 0 := res_int_natCast_ne_zero hcaPos
  have hcbNz : (zPolyContent B : Int) ≠ 0 := res_int_natCast_ne_zero hcbPos
  have hldTop5 : loadVal m5 i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (fperm% [FlintArenaAt] hm5)
  unfold resAllocSub
  fsteps_straight; refine wp_ld hldTop5 ?_; fsteps_straight
  refine alloc7_poly_scratch_wp (maxN := maxN) hAlloc harWf hmaxPos hmaxLt58
    (fperm% hm5) (fun mF hmF => by
      have hctxF := flintPolyCtx_repack (ctxPtr := ctx) (st := st5) (ar := ar) (m := mF)
        (fperm% hmF)
      exact hFinish 0#64 st5 mF hwf5 hExt05 (Or.inl rfl) (fperm% hctxF))
    ?_
  intro uP vP rP ubP vbP rbP remP arF m7 dU dV dR hremNe hInvF hm7
  obtain ⟨mInit, hmInitE, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hmInit⟩ :=
    init3_poly_hdrs_m (uP := uP) (vP := vP) (rP := rP) (ubP := ubP) (vbP := vbP)
      (rbP := rbP) (maxN := maxN) (m0 := m7) hmaxLt58 (fperm% hm7)
  rcases sep_iff.mp (fperm% hmInit : (region remP 8 ⋆ _) mInit) with
    ⟨mr1, mr2, hur, hdr, hreg, hmr2⟩
  obtain ⟨remV0, hcellRem⟩ := region_to_cell64 hreg
  have hmInitC : (FlintPolyCtxPtrs ctx pool arena st5 arF ⋆
      WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
      WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV0 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st5 a A allocA) dA ⋆
      WithDom (FmpzPolyAtCap st5 b B allocB) dB ⋆ R) mInit := by
    have hc := sep_iff.mpr ⟨mr1, mr2, hur, hdr, hcellRem, hmr2⟩
    have hP := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
      (arenaPtr := arena) (st := st5) (ar := arF) (m := mInit) (fperm% hc)
    fperm hP
  fsteps_straight; refine wp_st hs1 ?_; fsteps_straight; refine wp_st_imm hs2 ?_
  fsteps_straight; refine wp_st hs3 ?_; fsteps_straight; refine wp_st hs4 ?_
  fsteps_straight; refine wp_st_imm hs5 ?_; fsteps_straight; refine wp_st hs6 ?_
  fsteps_straight; refine wp_st hs7 ?_; fsteps_straight; refine wp_st_imm hs8 ?_
  fsteps_straight; refine wp_st hs9 ?_; fsteps_straight
  rw [← hmInitE]
  refine wp_join_vars1 (t1 := i64) (fun negSign0 mUV =>
    ∃ (stUV : PoolState) (U0 V0 : FmpzPoly),
      stUV.Wf ∧ st.Extends stUV ∧ st5.Extends stUV ∧
      (negSign0 = 0#64 ∨ negSign0 = 1#64) ∧ zPolyIsNormal U0 ∧ zPolyIsNormal V0 ∧
      2 ≤ V0.length ∧ V0.length ≤ U0.length ∧ U0.length ≤ maxN ∧
      (zPolyResultant A B : Rat) =
        (tZ : Rat) * ((if negSign0 = 0#64 then (1 : Rat) else -1) * qRes U0 V0) ∧
      (FlintPolyCtxPtrs ctx pool arena stUV arF ⋆
       WithDom (FmpzPolyAtCap stUV uP U0 maxN) dU ⋆
       WithDom (FmpzPolyAtCap stUV vP V0 maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV0 ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap stUV a A allocA) dA ⋆
       WithDom (FmpzPolyAtCap stUV b B allocB) dB ⋆ R) mUV) ?_ ?_
  · rintro _ negSign0 mUV ⟨stUV, U0, V0, hwfUV, hExt0UV, hExt5UV, hns01, hU0norm,
      hV0norm, hV02, hV0U0, hU0max, hResInit, hmUV⟩
    dsimp only [Blocks.get_here]
    have hldLT : loadVal mUV i64 (arena + 8#64) = some (BitVec.ofNat 64 arF.top) := by
      have hcp := flintPolyCtxPtrs_unpack (m := mUV) (fperm% hmUV)
      unfold FlintArenaAt at hcp; exact loadVal_cell64 (fperm% hcp)
    fsteps_straight; refine wp_ld hldLT ?_; fsteps_straight
    exact res_prs_loop_wp hPow hMulOom hSdiv hPrem hSet hDivOom hNegOom hwfUV hremNe
      hInvF hns01 hU0norm hV0norm hV02 hV0U0 hU0max hmaxLt58
      (BigInt.Denotes.mono hExt5UV htDen) hResInit hmUV
      (fun ret stF mF hwfF hExtUF hret hmF =>
        hFinish ret stF mF hwfF (PoolState.Extends.trans hExt0UV hExtUF) hret hmF)
  · intro jUV hjUV
    obtain ⟨_, _, _, _, _, _, _, _, _, hldLAi, _, _⟩ := fmpzPolyAtCap_reads
      (withDom_elim (fperm% hmInitC : (WithDom (FmpzPolyAtCap st5 a A allocA) dA ⋆ _) mInit))
    obtain ⟨_, _, _, _, _, _, _, _, _, hldLBi, _, _⟩ := fmpzPolyAtCap_reads
      (withDom_elim (fperm% hmInitC : (WithDom (FmpzPolyAtCap st5 b B allocB) dB ⋆ _) mInit))
    fsteps_straight; refine wp_ld hldLAi ?_; fsteps_straight
    refine wp_ld hldLBi ?_; fsteps_straight
    fbranch hgeAB hltAB
    · rw [hANat, hBNat] at hgeAB
      refine res_div_pair_wp hSdiv hwf5 hInvF (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        hcaDen hcbDen hmInitC
        (fun stF mF hwfF hExt5F hmF => hFinish 0#64 stF mF hwfF
          (PoolState.Extends.trans hExt05 hExt5F) (Or.inl rfl)
          (by have hAt := flintPolyCtxPtrs_to_at (m := mF) (fperm% hmF); fperm hAt))
        ?_
      intro stF U0 V0 mF hwfF hExt5F hU0n hV0n hScA hScB hmF
      have hU0len := zPolyScale_len_eq hcaNz hU0n hAne hScA
      have hV0len := zPolyScale_len_eq hcbNz hV0n hBne hScB
      have ⟨_, hRel0⟩ := zPolyResultant_init_rel hnormA hnormB hA2 hB2 hcaNz hcbNz
        hU0n hV0n (Or.inl ⟨hgeAB, rfl, hScA, hScB⟩)
      exact hjUV 0#64 mF ⟨stF, U0, V0, hwfF, PoolState.Extends.trans hExt05 hExt5F,
        hExt5F, Or.inl rfl, hU0n, hV0n, hV0len.symm ▸ hB2,
        hV0len.symm ▸ hU0len.symm ▸ hgeAB, hU0len.symm ▸ Nat.le_max_left _ _, hRel0, hmF⟩
    · rw [hANat, hBNat] at hltAB
      let nsSw := if (A.length - 1) % 2 = 1 ∧ (B.length - 1) % 2 = 1 then 1#64 else 0#64
      refine wp_join_vars1 (t1 := i64) (fun ns mSw => ns = nsSw ∧ mSw = mInit) ?_ ?_
      · rintro _ ns mSw ⟨hnse, hmSwe⟩; subst ns mSw; dsimp only [Blocks.get_here]
        refine res_div_pair_wp (P1 := B) (P2 := A) (maxN := maxN)
          hSdiv hwf5 hInvF (Nat.le_max_right _ _) (Nat.le_max_left _ _)
          hcbDen hcaDen (fperm% hmInitC)
          (fun stF mF hwfF hExt5F hmF => hFinish 0#64 stF mF hwfF
            (PoolState.Extends.trans hExt05 hExt5F) (Or.inl rfl)
            (by have hAt := flintPolyCtxPtrs_to_at (m := mF) (fperm% hmF); fperm hAt))
          ?_
        intro stF U0 V0 mF hwfF hExt5F hU0n hV0n hScB hScA hmF
        have hU0len := zPolyScale_len_eq hcbNz hU0n hBne hScB
        have hV0len := zPolyScale_len_eq hcaNz hV0n hAne hScA
        have ⟨_, hRel0⟩ := zPolyResultant_init_rel hnormA hnormB hA2 hB2 hcaNz hcbNz
          hU0n hV0n (Or.inr ⟨hltAB, rfl, hScB, hScA⟩)
        have hns01 : nsSw = 0#64 ∨ nsSw = 1#64 := by dsimp only [nsSw]; split <;> simp
        exact hjUV nsSw mF ⟨stF, U0, V0, hwfF, PoolState.Extends.trans hExt05 hExt5F,
          hExt5F, hns01, hU0n, hV0n, hV0len.symm ▸ hA2,
          hV0len.symm ▸ hU0len.symm ▸ Nat.le_of_lt hltAB,
          hU0len.symm ▸ Nat.le_max_right _ _, hRel0, fperm% hmF⟩
      · intro jSw hjSw
        have hbitA : ((BitVec.ofNat 64 A.length - 1) &&& 1).toNat = (A.length - 1) % 2 := by
          rw [BitVec.toNat_and, hAsub, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
        have hbitB : ((BitVec.ofNat 64 B.length - 1) &&& 1).toNat = (B.length - 1) % 2 := by
          rw [BitVec.toNat_and, hBsub, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
        fsteps_straight; refine wp_ld hldLAi ?_; fsteps_straight
        fbranch hAodd hAeven
        · have hoA : (A.length - 1) % 2 = 1 := res_mod2_eq_one_of_ne_zero fun h =>
            hAodd (BitVec.eq_of_toNat_eq (by rw [hbitA]; exact h))
          fsteps_straight; refine wp_ld hldLBi ?_; fsteps_straight
          fbranch hBodd hBeven
          · have hoB : (B.length - 1) % 2 = 1 := res_mod2_eq_one_of_ne_zero fun h =>
              hBodd (BitVec.eq_of_toNat_eq (by rw [hbitB]; exact h))
            exact hjSw 1#64 mInit ⟨by simp only [nsSw, hoA, hoB, and_self, ↓reduceIte], rfl⟩
          · have heB : (B.length - 1) % 2 = 0 := by
              have := congrArg BitVec.toNat hBeven; rwa [hbitB] at this
            exact hjSw 0#64 mInit ⟨by simp only [nsSw, heB, show (0 : Nat) ≠ 1 by decide,
              and_false, ↓reduceIte], rfl⟩
        · have heA : (A.length - 1) % 2 = 0 := by
            have := congrArg BitVec.toNat hAeven; rwa [hbitA] at this
          exact hjSw 0#64 mInit ⟨by simp only [nsSw, heA, show (0 : Nat) ≠ 1 by decide,
            false_and, ↓reduceIte], rfl⟩

private theorem res_deg_ge2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hCont : Γ.Has "fmpz_poly_content" fmpzPolyContentCapSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hSdiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzCapSpec)
    (hPrem : Γ.Has "fmpz_poly_pseudo_rem" fmpzPolyPseudoRemCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    {ctx pool arena a b : BitVec 64}
    {st : PoolState} {ar : ArenaState} {A B : FmpzPoly} {allocA allocB : Nat}
    {dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (harWf : ar.Wf)
    (hnormA : zPolyIsNormal A) (hnormB : zPolyIsNormal B)
    (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length)
    (hAlt58 : A.length < 2 ^ 58) (hBlt58 : B.length < 2 ^ 58)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ WithDom (FmpzPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ R) m)
    (hFinish : ∀ res st' m', st'.Wf → st.Extends st' →
      (res = biOom ∨ BigInt.Denotes st' res (zPolyResultant A B)) →
      (FlintPolyCtxAt ctx st' ar ⋆ WithDom (FmpzPolyAtCap st' a A allocA) dA ⋆
       WithDom (FmpzPolyAtCap st' b B allocB) dB ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (resDegGe2Sub ctx a b pool arena) m := by
  have hAlt64 : A.length < 2 ^ 64 := res_lt64_of_58 hAlt58
  have hBlt64 : B.length < 2 ^ 64 := res_lt64_of_58 hBlt58
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := res_bv64_ofNat_toNat hAlt64
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length := res_bv64_ofNat_toNat hBlt64
  have hAsub : (BitVec.ofNat 64 A.length - 1).toNat = A.length - 1 :=
    res_bv64_ofNat_sub1_toNat (Nat.le_trans (by decide : 1 ≤ 2) hA2) hAlt64
  have hBsub : (BitVec.ofNat 64 B.length - 1).toNat = B.length - 1 :=
    res_bv64_ofNat_sub1_toNat (Nat.le_trans (by decide : 1 ≤ 2) hB2) hBlt64
  have hcaPos : 0 < zPolyContent A :=
    zPolyContent_pos (by rw [← hnormA]; exact res_ne_nil_of_ge2 hA2)
  have hcbPos : 0 < zPolyContent B :=
    zPolyContent_pos (by rw [← hnormB]; exact res_ne_nil_of_ge2 hB2)
  change wp Γ Q X (resContentSlice a b pool
    (fun ca cb tH maxBv => resAllocSub ctx a b pool arena ca cb tH maxBv)) m
  unfold resContentSlice
  refine wp_call_spec hCont ?_; dsimp only [vals, Arg.val]
  refine ⟨st, A, allocA, dA, _, hwf, fperm% hm, ?_⟩
  dsimp only; intro ca st1 m1 hwf1 hExt1 hcaRes hm1
  fsep_apply [res_wd_mono (p := b) hExt1] at hm1
  refine wp_call_spec hCont ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, B, allocB, dB, _, hwf1, fperm% hm1, ?_⟩
  dsimp only; intro cb st2 m2 hwf2 hExt12 hcbRes hm2
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  fsep_apply [res_wd_mono (p := a) hExt12] at hm2
  fbranch hca0 hcaNz
  · have hctx2 := flintPolyCtx_repack (ctxPtr := ctx) (st := st2) (ar := ar) (m := m2) (fperm% hm2)
    exact hFinish 0#64 st2 m2 hwf2 hExt02 (Or.inl rfl) (fperm% hctx2)
  fbranch hcb0 hcbNz
  · have hctx2 := flintPolyCtx_repack (ctxPtr := ctx) (st := st2) (ar := ar) (m := m2) (fperm% hm2)
    exact hFinish 0#64 st2 m2 hwf2 hExt02 (Or.inl rfl) (fperm% hctx2)
  have hcaDen : BigInt.Denotes st2 ca (zPolyContent A : Int) :=
    BigInt.Denotes.mono hExt12 (hcaRes.resolve_left hcaNz)
  have hcbDen : BigInt.Denotes st2 cb (zPolyContent B : Int) := hcbRes.resolve_left hcbNz
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLB2, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
    (fperm% hm2 : (WithDom (FmpzPolyAtCap st2 b B allocB) dB ⋆ _) m2))
  fsteps_straight; refine wp_ld hldLB2 ?_; fsteps_straight
  refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, (zPolyContent A : Int), _, hwf2, hcaDen, fperm% hm2, ?_⟩
  dsimp only; intro t1 st3 m3 hwf3 hExt23 ht1Res hm3
  have hExt03 := PoolState.Extends.trans hExt02 hExt23
  fsep_apply! [res_wd_mono hExt23] at hm3
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLA3, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
    (fperm% hm3 : (WithDom (FmpzPolyAtCap st3 a A allocA) dA ⋆ _) m3))
  fsteps_straight; refine wp_ld hldLA3 ?_; fsteps_straight
  refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, (zPolyContent B : Int), _, hwf3, BigInt.Denotes.mono hExt23 hcbDen,
    fperm% hm3, ?_⟩
  dsimp only; intro t2 st4 m4 hwf4 hExt34 ht2Res hm4
  have hExt04 := PoolState.Extends.trans hExt03 hExt34
  fsep_apply! [res_wd_mono hExt34] at hm4
  fbranch ht10 ht1Nz
  · have hctx4 := flintPolyCtx_repack (ctxPtr := ctx) (st := st4) (ar := ar) (m := m4) (fperm% hm4)
    exact hFinish 0#64 st4 m4 hwf4 hExt04 (Or.inl rfl) (fperm% hctx4)
  fbranch ht20 ht2Nz
  · have hctx4 := flintPolyCtx_repack (ctxPtr := ctx) (st := st4) (ar := ar) (m := m4) (fperm% hm4)
    exact hFinish 0#64 st4 m4 hwf4 hExt04 (Or.inl rfl) (fperm% hctx4)
  have ht1Den : BigInt.Denotes st4 t1 (polyIntPow (zPolyContent A : Int) (B.length - 1)) := by
    have := ht1Res.resolve_left ht1Nz; rw [hBsub] at this; exact BigInt.Denotes.mono hExt34 this
  have ht2Den : BigInt.Denotes st4 t2 (polyIntPow (zPolyContent B : Int) (A.length - 1)) := by
    have := ht2Res.resolve_left ht2Nz; rwa [hAsub] at this
  refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st4, _, _, _, hwf4, ht1Den, ht2Den, fperm% hm4, ?_⟩
  dsimp only; intro tH st5 m5 hwf5 hExt45 htRes hm5
  have hExt05 := PoolState.Extends.trans hExt04 hExt45
  have hExt25 := PoolState.Extends.trans hExt23 (PoolState.Extends.trans hExt34 hExt45)
  fsep_apply! [res_wd_mono hExt45] at hm5
  fbranch htH0 htHNz
  · have hctx5 := flintPolyCtx_repack (ctxPtr := ctx) (st := st5) (ar := ar) (m := m5) (fperm% hm5)
    exact hFinish 0#64 st5 m5 hwf5 hExt05 (Or.inl rfl) (fperm% hctx5)
  have htDen := htRes.resolve_left htHNz
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLA5, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
    (fperm% hm5 : (WithDom (FmpzPolyAtCap st5 a A allocA) dA ⋆ _) m5))
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLB5, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
    (fperm% hm5 : (WithDom (FmpzPolyAtCap st5 b B allocB) dB ⋆ _) m5))
  refine wp_join_vars1 (t1 := i64)
    (fun maxBv mM => maxBv = BitVec.ofNat 64 (max A.length B.length) ∧ mM = m5) ?_ ?_
  · rintro _ maxBv mM ⟨hmaxE, hmMe⟩; subst maxBv mM; dsimp only [Blocks.get_here]
    exact res_alloc_and_run_wp hPow hMulOom hAlloc hSdiv hPrem hSet hDivOom hNegOom
      hwf5 hExt05 harWf hnormA hnormB hA2 hB2 hAlt58 hBlt58 hcaPos hcbPos
      (BigInt.Denotes.mono hExt25 hcaDen) (BigInt.Denotes.mono hExt25 hcbDen) htDen
      (fperm% hm5) hFinish
  · intro jMax hjMax
    fsteps_straight; refine wp_ld hldLA5 ?_; fsteps_straight
    refine wp_ld hldLB5 ?_; fsteps_straight
    fbranch hgt hle
    · rw [hANat, hBNat] at hgt
      fsteps_straight; refine wp_ld hldLA5 ?_; fsteps_straight
      exact hjMax (BitVec.ofNat 64 A.length) m5
        ⟨congrArg (BitVec.ofNat 64) (Nat.max_eq_left (Nat.le_of_lt hgt)).symm, rfl⟩
    · rw [hANat, hBNat] at hle
      fsteps_straight; refine wp_ld hldLB5 ?_; fsteps_straight
      exact hjMax (BitVec.ofNat 64 B.length) m5
        ⟨congrArg (BitVec.ofNat 64) (Nat.max_eq_right hle).symm, rfl⟩

public section

/-! ## 3. `fmpz_poly_resultant` (`31`) -/

/-- `fmpz_poly_resultant(ctx, a, b) -> h`: exact Cohen Alg. 3.3.7 subresultant PRS resultant
(reclaims all scratch via `arena->top = saved_top`, preserving `ar' = ar`). -/
theorem fmpz_poly_resultant_wp (Γ : Env)
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hCont : Γ.Has "fmpz_poly_content" fmpzPolyContentCapSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hSdiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzCapSpec)
    (hPrem : Γ.Has "fmpz_poly_pseudo_rem" fmpzPolyPseudoRemCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec) :
    ∀ xs m Q X, fmpzPolyResultantSpec xs m Q X →
      Func.wp Γ fmpz_poly_resultant.body xs m Q X := by
  rintro ⟨ctx, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, R, hwf, harWf, hm, hQ⟩
  obtain ⟨pool, arena, hctx⟩ := flintPolyCtx_unpack (m := m) (fperm% hm)
  rcases sep_iff.mp (fperm% hctx : (FmpzPolyAt st a A ⋆ _) m) with
    ⟨ma, mra, hua, hda, hAat, hmra⟩
  obtain ⟨allocA, hAcap⟩ := fmpzPolyAt_to_atCap hAat
  obtain ⟨dA, hAdom⟩ := withDom_intro (sep_iff.mpr ⟨ma, mra, hua, hda, hAcap, hmra⟩)
  rcases sep_iff.mp (fperm% hAdom : (FmpzPolyAt st b B ⋆ _) m) with
    ⟨mb, mrb, hub, hdb, hBat, hmrb⟩
  obtain ⟨allocB, hBcap⟩ := fmpzPolyAt_to_atCap hBat
  obtain ⟨dB, hBdom⟩ := withDom_intro (sep_iff.mpr ⟨mb, mrb, hub, hdb, hBcap, hmrb⟩)
  have hFinish : ∀ res st' m', st'.Wf → st.Extends st' →
      (res = biOom ∨ BigInt.Denotes st' res (zPolyResultant A B)) →
      (FlintPolyCtxAt ctx st' ar ⋆ WithDom (FmpzPolyAtCap st' a A allocA) dA ⋆
       WithDom (FmpzPolyAtCap st' b B allocB) dB ⋆ R) m' → Q (res, ()) m' := by
    intro res st' m' hwf' hExt hres hm'
    have h1' := sep_mono (P' := FmpzPolyAt st' a A) (fun _ h => fmpzPolyAtCap_to_at h)
      (withDom_elim (fperm% hm' : (WithDom (FmpzPolyAtCap st' a A allocA) dA ⋆ _) m'))
    have h2' := sep_mono (P' := FmpzPolyAt st' b B) (fun _ h => fmpzPolyAtCap_to_at h)
      (withDom_elim (fperm% h1' : (WithDom (FmpzPolyAtCap st' b B allocB) dB ⋆ _) m'))
    exact hQ res st' ar m' hwf' hExt harWf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar _) hres (fperm% h2')
  obtain ⟨cA0, hsA0, _, hnormA, hlenA0, hAle0, hltA0, hdenA0, hldCA0, hldLA0, _, hallA0⟩ :=
    fmpzPolyAtCap_reads (withDom_elim (fperm% hBdom :
      (WithDom (FmpzPolyAtCap st a A allocA) dA ⋆ _) m))
  obtain ⟨cB0, hsB0, _, hnormB, hlenB0, hBle0, hltB0, hdenB0, hldCB0, hldLB0, _, hallB0⟩ :=
    fmpzPolyAtCap_reads (withDom_elim (fperm% hBdom :
      (WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ _) m))
  have hAlt64 : A.length < 2 ^ 64 := res_lt64_of_le_58 hAle0 hltA0
  have hBlt64 : B.length < 2 ^ 64 := res_lt64_of_le_58 hBle0 hltB0
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := res_bv64_ofNat_toNat hAlt64
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length := res_bv64_ofNat_toNat hBlt64
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (fperm% hBdom)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hBdom)
  change wp Γ Q X (resHeadSlice ctx a b (fun pool' arena' => resDegGe2Sub ctx a b pool' arena')) m
  unfold resHeadSlice
  fsteps_straight; refine wp_ld hldPool ?_; fsteps_straight; refine wp_ld hldAr ?_
  fsteps_straight; refine wp_ld hldLA0 ?_; fsteps_straight
  fbranch hA0 hAnz
  · have hAeq : A = [] := List.eq_nil_of_length_eq_zero
      (by have := congrArg BitVec.toNat hA0; rwa [hANat] at this)
    exact hQ 1#64 st ar m hwf (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar _)
      (Or.inr (by rw [hAeq, zPolyResultant_zero_left]; exact BigInt.Denotes.zero st)) hm
  · have hAne : A ≠ [] := fun h => hAnz (by rw [h]; rfl)
    have hApos : 1 ≤ A.length := res_pos_of_ne_nil hAne
    fsteps_straight; refine wp_ld hldLB0 ?_; fsteps_straight
    fbranch hB0 hBnz
    · have hBeq : B = [] := List.eq_nil_of_length_eq_zero
        (by have := congrArg BitVec.toNat hB0; rwa [hBNat] at this)
      exact hQ 1#64 st ar m hwf (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
        (ArenaState.Conserves.refl ar _)
        (Or.inr (by rw [hBeq, zPolyResultant_zero_right]; exact BigInt.Denotes.zero st)) hm
    · have hBne : B ≠ [] := fun h => hBnz (by rw [h]; rfl)
      have hBpos : 1 ≤ B.length := res_pos_of_ne_nil hBne
      have hBsub : (BitVec.ofNat 64 B.length - 1).toNat = B.length - 1 :=
        res_bv64_ofNat_sub1_toNat hBpos hBlt64
      have hAsub : (BitVec.ofNat 64 A.length - 1).toNat = A.length - 1 :=
        res_bv64_ofNat_sub1_toNat hApos hAlt64
      refine wp_join0 (fun m0 => m0 = m ∧ (A.length ≠ 1 ∨ B.length ≠ 1)) ?_ ?_
      · rintro _ m0 ⟨hm0e, hNotBoth1⟩; subst m0; dsimp only [Blocks.get_here]
        fsteps_straight; refine wp_ld hldLA0 ?_; fsteps_straight
        fbranch hA1 hAge2
        · have hAL1 : A.length = 1 := by have := congrArg BitVec.toNat hA1; rwa [hANat] at this
          have h0ltA : 0 < A.length := hAL1 ▸ Nat.zero_lt_one
          have h0ltHsA : 0 < hsA0.length := hlenA0 ▸ h0ltA
          have hldA0 : loadVal m i64 (cA0 + 0#64 * 8#64) = some (hsA0[0]'h0ltHsA) := by
            rw [Ext.bv64_ptr_add_mul8]; exact hallA0 0 h0ltHsA
          have hAeq1 : A = [A[0]'h0ltA] := by
            cases A with | nil => simp at hAL1 | cons a0 tlA =>
              cases tlA with | cons _ _ => simp at hAL1 | nil => rfl
          have hresA1 : zPolyResultant A B = polyIntPow (A[0]'h0ltA) (B.length - 1) := by
            have ha0 : A[0]'h0ltA ≠ 0 := by
              have := zPolyIsNormal_last_ne_zero hnormA hAne
              rw [hAeq1] at this; simpa using this
            have h1 := zPolyResultant_const_left ha0 hnormB hBne
            rwa [← hAeq1] at h1
          fsteps_straight; refine wp_ld hldCA0 ?_; fsteps_straight; refine wp_ld hldA0 ?_
          fsteps_straight; refine wp_ld hldLB0 ?_; fsteps_straight
          refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
          refine ⟨st, A[0]'h0ltA, _, hwf,
            BigIntListDenotes.getElem hdenA0 0 h0ltHsA h0ltA, fperm% hBdom, ?_⟩
          dsimp only; intro res st1 m1 hwf1 hExt1 hres hm1; fsteps_straight
          fsep_apply! [res_wd_mono hExt1] at hm1
          have hctx1 := flintPolyCtx_repack (ctxPtr := ctx) (st := st1) (ar := ar) (m := m1)
            (fperm% hm1)
          rw [hBsub, ← hresA1] at hres
          exact hFinish res st1 m1 hwf1 hExt1 hres (fperm% hctx1)
        · have hA2 : 2 ≤ A.length := res_ge2_of_pos_ne1 hApos fun h => hAge2 (by rw [h]; rfl)
          fsteps_straight; refine wp_ld hldLB0 ?_; fsteps_straight
          fbranch hB1 hBge2
          · have hBL1 : B.length = 1 := by have := congrArg BitVec.toNat hB1; rwa [hBNat] at this
            have h0ltB : 0 < B.length := hBL1 ▸ Nat.zero_lt_one
            have h0ltHsB : 0 < hsB0.length := hlenB0 ▸ h0ltB
            have hldB0 : loadVal m i64 (cB0 + 0#64 * 8#64) = some (hsB0[0]'h0ltHsB) := by
              rw [Ext.bv64_ptr_add_mul8]; exact hallB0 0 h0ltHsB
            have hBeq1 : B = [B[0]'h0ltB] := by
              cases B with | nil => simp at hBL1 | cons b0 tlB =>
                cases tlB with | cons _ _ => simp at hBL1 | nil => rfl
            have hresB1 : zPolyResultant A B = polyIntPow (B[0]'h0ltB) (A.length - 1) := by
              have hb0 : B[0]'h0ltB ≠ 0 := by
                have := zPolyIsNormal_last_ne_zero hnormB hBne
                rw [hBeq1] at this; simpa using this
              have h1 := zPolyResultant_const_right hb0 hnormA hAne
              rwa [← hBeq1] at h1
            fsteps_straight; refine wp_ld hldCB0 ?_; fsteps_straight; refine wp_ld hldB0 ?_
            fsteps_straight; refine wp_ld hldLA0 ?_; fsteps_straight
            refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
            refine ⟨st, B[0]'h0ltB, _, hwf,
              BigIntListDenotes.getElem hdenB0 0 h0ltHsB h0ltB, fperm% hBdom, ?_⟩
            dsimp only; intro res st1 m1 hwf1 hExt1 hres hm1; fsteps_straight
            fsep_apply! [res_wd_mono hExt1] at hm1
            have hctx1 := flintPolyCtx_repack (ctxPtr := ctx) (st := st1) (ar := ar) (m := m1)
              (fperm% hm1)
            rw [hAsub, ← hresB1] at hres
            exact hFinish res st1 m1 hwf1 hExt1 hres (fperm% hctx1)
          · have hB2 : 2 ≤ B.length := res_ge2_of_pos_ne1 hBpos fun h => hBge2 (by rw [h]; rfl)
            exact res_deg_ge2_wp (allocA := allocA) (allocB := allocB) (dA := dA) (dB := dB)
              hPow hCont hMulOom hAlloc hSdiv hPrem hSet hDivOom hNegOom
              hwf harWf hnormA hnormB hA2 hB2 (Nat.lt_of_le_of_lt hAle0 hltA0)
              (Nat.lt_of_le_of_lt hBle0 hltB0) (fperm% hBdom) hFinish
      · intro jNB1 hjNB1
        fsteps_straight; refine wp_ld hldLA0 ?_; fsteps_straight
        fbranch hA1 hAn1
        · have hAL1 : A.length = 1 := by have := congrArg BitVec.toNat hA1; rwa [hANat] at this
          fsteps_straight; refine wp_ld hldLB0 ?_; fsteps_straight
          fbranch hB1 hBn1
          · have hBL1 : B.length = 1 := by have := congrArg BitVec.toNat hB1; rwa [hBNat] at this
            have hres1 : zPolyResultant A B = 1 := by
              cases hA : A with
              | nil => simp [hA] at hAL1
              | cons a0 tlA =>
                cases tlA with
                | cons _ _ => simp [hA] at hAL1
                | nil =>
                  have ha0 : a0 ≠ 0 := by
                    have := zPolyIsNormal_last_ne_zero hnormA hAne; simpa [hA] using this
                  rw [zPolyResultant_const_left ha0 hnormB hBne, hBL1]; rfl
            exact hQ 3#64 st ar m hwf (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
              (ArenaState.Conserves.refl ar _)
              (Or.inr (by rw [hres1]; exact BigInt.Denotes.one st)) hm
          · exact hjNB1 m ⟨rfl, Or.inr fun h => hBn1 (by rw [h]; rfl)⟩
        · exact hjNB1 m ⟨rfl, Or.inl fun h => hAn1 (by rw [h]; rfl)⟩

end

end LeanQbe.T.Examples.Flint.Proofs
