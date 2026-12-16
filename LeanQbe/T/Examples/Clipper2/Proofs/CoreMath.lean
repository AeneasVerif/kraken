/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.CoreMath: Machine-checked correctness proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.Core` (128-bit multiplication, cross-product/collinearity,
  `SegmentsIntersect`, `GetLineIntersectPt`/`roundRat`/`roundEvenRat`, `Area`, `Bounds`,
  `ScalePaths`, `NearCollinear`, and `TrimCollinear`). `PointInPolygon` lives in `CorePipMath`.
  Pure Lean 4 (`Init` only), zero `sorry`s, zero extra axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Shared Zero-Bloat `Nat` / `Int` / `Rat` Helpers -/

private theorem nat_mul_pow32_or_eq_add (u v : Nat) (hv : v < 2^32) :
    (u * 2^32) ||| v = u * 2^32 + v := by
  rw [Nat.mul_comm u (2^32), ← Nat.two_pow_add_eq_or_of_lt hv u]
private theorem mul32_bounds {x y z w : Nat}
    (hx : x < 2^32) (hy : y < 2^32) (hz : z < 2^32) (hw : w < 2^32) :
    x * y < 2^64 ∧ x * y + z < 2^64 ∧ (x * y + z) / 2^32 < 2^32 ∧ x * y + z + w < 2^64 := by
  have hxy := Nat.mul_le_mul (Nat.le_sub_one_of_lt hx) (Nat.le_sub_one_of_lt hy)
  have hxyz := Nat.add_le_add hxy (Nat.le_sub_one_of_lt hz)
  have hxyzw := Nat.add_le_add hxyz (Nat.le_sub_one_of_lt hw)
  have hlt1 : x * y + z < 2^32 * 2^32 := Nat.lt_of_le_of_lt hxyz (by decide)
  exact ⟨Nat.lt_of_le_of_lt hxy (by decide), hlt1, Nat.div_lt_of_lt_mul hlt1,
    Nat.lt_of_le_of_lt hxyzw (by decide)⟩
private theorem u64_mul_add_exact {u v w : UInt64}
    (hu : u.toNat < 2^32) (hv : v.toNat < 2^32) (hw : w.toNat < 2^32) :
    (u * v + w).toNat = u.toNat * v.toNat + w.toNat ∧
    (u.toNat * v.toNat + w.toNat) / 2^32 < 2^32 := by
  have ⟨h1, h2, h3, _⟩ := mul32_bounds hu hv hw (by decide : 0 < 2^32)
  refine ⟨?_, h3⟩; rw [UInt64.toNat_add, UInt64.toNat_mul]
  change (u.toNat * v.toNat % 2^64 + w.toNat) % 2^64 = _
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
private theorem mul64_schoolbook (a1 a0 b1 b0 B : Nat) :
    let p0 := a0 * b0; let m1 := a1 * b0 + p0 / B; let m2 := a0 * b1 + m1 % B
    (a1 * b1 + m1 / B + m2 / B) * (B * B) + ((m2 % B) * B + p0 % B) =
      (a1 * B + a0) * (b1 * B + b0) := by
  intro p0 m1 m2
  have hdm : ∀ x : Nat, (x / B) * B + x % B = x := fun x => by
    rw [Nat.mul_comm (x / B) B, Nat.div_add_mod x B]
  have h1 : (a1 * b1 + m1 / B + m2 / B) * (B * B) + ((m2 % B) * B + p0 % B) =
      a1 * b1 * (B * B) + ((m1 / B) * B + ((m2 / B) * B + m2 % B)) * B + p0 % B := by
    simp only [Nat.add_mul]; ac_rfl
  have h2 : (m1 / B) * B + ((m2 / B) * B + m2 % B) = a0 * b1 + a1 * b0 + p0 / B := by
    rw [hdm m2]; dsimp only [m2, m1]
    have hc : (m1 / B) * B + (a0 * b1 + m1 % B) = a0 * b1 + ((m1 / B) * B + m1 % B) := by ac_rfl
    rw [hc, hdm m1]; dsimp only [m1]; ac_rfl
  have h3 : a1 * b1 * (B * B) + (a0 * b1 + a1 * b0 + p0 / B) * B + p0 % B =
      a1 * b1 * (B * B) + (a0 * b1 + a1 * b0) * B + ((p0 / B) * B + p0 % B) := by
    simp only [Nat.add_mul]; ac_rfl
  rw [h1, h2, h3, hdm p0]; dsimp only [p0]; simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
private theorem prev_idx_mod {n k : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (k + n - 1) % n = k - 1 := by
  have heq : k + n - 1 = n + (k - 1) := by rw [Nat.add_comm k n, ← Nat.add_sub_assoc hk n]
  rw [heq, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hk (by decide)) hkn)
private theorem uint128_eq_iff (u v : UInt128Struct) :
    (u == v) = true ↔ u.hi.toNat * 2^64 + u.lo.toNat = v.hi.toNat * 2^64 + v.lo.toNat := by
  have hu : u.lo.toNat < 2^64 := u.lo.toNat_lt_size
  have hv : v.lo.toNat < 2^64 := v.lo.toNat_lt_size
  refine ⟨fun h => by rw [beq_iff_eq.mp h], fun h => ?_⟩; have hdiv := congrArg (· / 2^64) h
  rw [Nat.add_comm _ u.lo.toNat, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hu,
    Nat.zero_add, Nat.add_comm _ v.lo.toNat, Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt hv, Nat.zero_add] at hdiv
  have hmod := congrArg (· % 2^64) h
  rw [Nat.add_comm _ u.lo.toNat, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu,
    Nat.add_comm _ v.lo.toNat, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv] at hmod
  have hhi := UInt64.toNat_inj.mp hdiv; have hlo := UInt64.toNat_inj.mp hmod
  rcases u with ⟨_, _⟩; rcases v with ⟨_, _⟩
  dsimp only at hhi hlo; subst hhi; subst hlo; exact beq_self_eq_true _
private theorem absUInt64_toNat {x : Int} (hx : x.natAbs < 2^64) :
    (absUInt64 x).toNat = x.natAbs := by
  unfold absUInt64; rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hx
private theorem i_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  rw [← Int.sub_add_cancel a b, h, Int.zero_add]
private theorem i_neg_eq_zero {x : Int} (h : -x = 0) : x = 0 := by rw [← Int.neg_neg x, h]; rfl
private theorem i_natAbs_le_of_bounds {x : Int} {B : Nat}
    (hlo : -(B : Int) ≤ x) (hhi : x ≤ (B : Int)) : x.natAbs ≤ B := by
  by_cases hx : 0 ≤ x
  · exact Int.ofNat_le.mp (Int.natAbs_of_nonneg hx ▸ hhi)
  · have h1 : -x ≤ (B : Int) := by have := Int.neg_le_neg hlo; rwa [Int.neg_neg] at this
    exact Int.ofNat_le.mp (Int.ofNat_natAbs_of_nonpos (Int.le_of_lt (Int.not_le.mp hx)) ▸ h1)
private theorem i_bounds_of_natAbs_le {x : Int} {B : Nat} (h : x.natAbs ≤ B) :
    -(B : Int) ≤ x ∧ x ≤ (B : Int) := by
  have hB : (x.natAbs : Int) ≤ (B : Int) := Int.ofNat_le.mpr h
  by_cases hx : 0 ≤ x
  · rw [Int.natAbs_of_nonneg hx] at hB
    exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg B)) hx, hB⟩
  · have hle := Int.le_of_lt (Int.not_le.mp hx); rw [Int.ofNat_natAbs_of_nonpos hle] at hB
    have hlo : -(B : Int) ≤ x := by have := Int.neg_le_neg hB; rwa [Int.neg_neg] at this
    exact ⟨hlo, Int.le_trans hle (Int.natCast_nonneg B)⟩
private theorem i_min_max_comm (a b : Int) : min a b = min b a ∧ max a b = max b a := by
  change (if a ≤ b then a else b) = (if b ≤ a then b else a) ∧
    (if a ≤ b then b else a) = (if b ≤ a then a else b)
  rcases Int.lt_trichotomy a b with h | rfl | h
  · rw [ite_eq_left (Int.le_of_lt h), ite_eq_right (Int.not_le.mpr h),
        ite_eq_left (Int.le_of_lt h), ite_eq_right (Int.not_le.mpr h)]; exact ⟨rfl, rfl⟩
  · rw [ite_self]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (Int.not_le.mpr h), ite_eq_left (Int.le_of_lt h),
        ite_eq_right (Int.not_le.mpr h), ite_eq_left (Int.le_of_lt h)]; exact ⟨rfl, rfl⟩
private theorem i_min_max_add_sub (a b : Int) :
    min a b = a + min 0 (b - a) ∧ max a b = a + max 0 (b - a) := by
  change (if a ≤ b then a else b) = a + (if 0 ≤ b - a then 0 else b - a) ∧
    (if a ≤ b then b else a) = a + (if 0 ≤ b - a then b - a else 0)
  by_cases h : a ≤ b
  · simp only [ite_eq_left h, ite_eq_left (Int.sub_nonneg.mpr h), Int.add_zero]
    rw [Int.add_comm, Int.sub_add_cancel]; exact ⟨trivial, rfl⟩
  · simp only [ite_eq_right h, ite_eq_right (Int.not_le.mpr (i_sub_neg (Int.not_le.mp h))),
      Int.add_zero]
    rw [Int.add_comm a, Int.sub_add_cancel]; exact ⟨rfl, trivial⟩
private theorem triSign_pos {x : Int} (h : 0 < x) : triSign x = 1 := ite_eq_left h
private theorem triSign_of_neg {x : Int} (h : x < 0) : triSign x = -1 := by
  unfold triSign; rw [ite_eq_right (Int.not_lt.mpr (Int.le_of_lt h)), ite_eq_left h]
private theorem triSign_zero : triSign 0 = 0 := rfl
private theorem triSign_mul (a b : Int) : triSign a * triSign b = triSign (a * b) := by
  rcases Int.lt_trichotomy a 0 with ha | rfl | ha <;>
  rcases Int.lt_trichotomy b 0 with hb | rfl | hb
  · rw [triSign_of_neg ha, triSign_of_neg hb, triSign_pos (Int.mul_pos_of_neg_of_neg ha hb)]; rfl
  · rw [Int.mul_zero, triSign_zero, Int.mul_zero]
  · rw [triSign_of_neg ha, triSign_pos hb, triSign_of_neg (Int.mul_neg_of_neg_of_pos ha hb)]; rfl
  · rw [Int.zero_mul, triSign_zero, Int.zero_mul]
  · rw [Int.zero_mul, triSign_zero]; rfl
  · rw [Int.zero_mul, triSign_zero, Int.zero_mul]
  · rw [triSign_pos ha, triSign_of_neg hb, triSign_of_neg (Int.mul_neg_of_pos_of_neg ha hb)]; rfl
  · rw [Int.mul_zero, triSign_zero, Int.mul_zero]
  · rw [triSign_pos ha, triSign_pos hb, triSign_pos (Int.mul_pos ha hb)]; rfl
private theorem validCoord_diff_bounds {u v : Int} (hu : ValidCoord u) (hv : ValidCoord v) :
    -(2^62 - 2 : Int) ≤ u - v ∧ u - v ≤ 2^62 - 2 := by
  have ⟨ulo, uhi⟩ := validCoord_bounds hu; have ⟨vlo, hvhi⟩ := validCoord_bounds hv
  exact ⟨Int.le_trans (by decide) (Int.sub_le_sub ulo hvhi),
         Int.le_trans (Int.sub_le_sub uhi vlo) (by decide)⟩
private theorem validCoord_diff_bound {u v : Int} (hu : ValidCoord u) (hv : ValidCoord v) :
    (u - v).natAbs < 2^64 := by
  have ⟨hlo, hhi⟩ := validCoord_diff_bounds hu hv
  exact Nat.lt_of_le_of_lt (i_natAbs_le_of_bounds (B := 2^62 - 2)
    (Int.le_trans (by decide) hlo) (Int.le_trans hhi (by decide))) (by decide)
private theorem u128_lex_cmp (ab cd : UInt128Struct) (s : Int) :
    (if ab.hi == cd.hi then
       if ab.lo == cd.lo then (0 : Int)
       else let r : Int := if ab.lo > cd.lo then 1 else -1; if s > 0 then r else -r
     else let r : Int := if ab.hi > cd.hi then 1 else -1; if s > 0 then r else -r) =
    let n1 := ab.hi.toNat * 2^64 + ab.lo.toNat; let n2 := cd.hi.toNat * 2^64 + cd.lo.toNat
    if n1 = n2 then 0
    else let r : Int := if n1 > n2 then 1 else -1; if s > 0 then r else -r := by
  dsimp only; have hlo1 : ab.lo.toNat < 2^64 := ab.lo.toNat_lt_size
  have hlo2 : cd.lo.toNat < 2^64 := cd.lo.toNat_lt_size
  have hmul_lt : ∀ {u1 u0 v1 v0 : Nat}, u1 < v1 → u0 < 2^64 →
      u1 * 2^64 + u0 < v1 * 2^64 + v0 := fun {u1 _ _ _} hlt hu0 => by
    have h1 : (u1 + 1) * 2^64 ≤ _ := Nat.mul_le_mul_right (2^64) hlt
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu0 _) (Nat.le_trans h1 (Nat.le_add_right _ _))
  by_cases hhi : ab.hi = cd.hi
  · rw [ite_eq_left (beq_iff_eq.mpr hhi), congrArg UInt64.toNat hhi]
    by_cases hlo : ab.lo = cd.lo
    · rw [ite_eq_left (beq_iff_eq.mpr hlo), hlo, ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hlo (beq_iff_eq.mp h))]
      have hloN : ab.lo.toNat ≠ cd.lo.toNat := fun h => hlo (UInt64.toNat_inj.mp h)
      rw [ite_eq_right (fun h => hloN (Nat.add_left_cancel h))]
      by_cases hgt : ab.lo > cd.lo
      · rw [ite_eq_left hgt, ite_eq_left (Nat.add_lt_add_left (UInt64.lt_iff_toNat_lt.mp hgt) _)]
      · rw [ite_eq_right hgt, ite_eq_right (fun h =>
          hgt (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_add_lt_add_left h)))]
  · rw [ite_eq_right (fun h => hhi (beq_iff_eq.mp h))]
    have hhiN : ab.hi.toNat ≠ cd.hi.toNat := fun h => hhi (UInt64.toNat_inj.mp h)
    by_cases hgt : ab.hi > cd.hi
    · have hbig := hmul_lt (v0 := ab.lo.toNat) (UInt64.lt_iff_toNat_lt.mp hgt) hlo2
      rw [ite_eq_left hgt, ite_eq_right (Nat.ne_of_gt hbig), ite_eq_left hbig]
    · have hleN := Nat.not_lt.mp (fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h))
      have hbig := hmul_lt (v0 := cd.lo.toNat) (Nat.lt_of_le_of_ne hleN hhiN) hlo1
      rw [ite_eq_right hgt, ite_eq_right (Nat.ne_of_lt hbig),
        ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt hbig))]
private theorem pos_sign_natAbs_eq {p1 p2 : Int} (h1 : 0 < p1) (h2 : 0 < p2) :
    (if p1.natAbs = p2.natAbs then (0 : Int)
     else if p1.natAbs > p2.natAbs then 1 else -1) = triSign (p1 - p2) := by
  have e1 := Int.natAbs_of_nonneg (Int.le_of_lt h1)
  have e2 := Int.natAbs_of_nonneg (Int.le_of_lt h2)
  rcases Nat.lt_trichotomy p1.natAbs p2.natAbs with hna | hna | hna
  · rw [ite_eq_right (Nat.ne_of_lt hna), ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt hna)),
      triSign_of_neg (i_sub_neg (e1 ▸ e2 ▸ Int.ofNat_lt.mpr hna))]
  · have heq : p1 = p2 := by rw [← e1, ← e2, hna]
    rw [ite_eq_left hna, heq, Int.sub_self, triSign_zero]
  · rw [ite_eq_right (Nat.ne_of_gt hna), ite_eq_left hna,
      triSign_pos (Int.sub_pos.mpr (e1 ▸ e2 ▸ Int.ofNat_lt.mpr hna))]
private theorem fallback_sign_natAbs_eq (p1 p2 : Int) :
    (if triSign p1 == triSign p2 then
       if p1.natAbs = p2.natAbs then (0 : Int)
       else let r : Int := if p1.natAbs > p2.natAbs then 1 else -1; if triSign p1 > 0 then r else -r
     else if triSign p1 > triSign p2 then 1 else -1) = triSign (p1 - p2) := by
  rcases Int.lt_trichotomy p1 0 with h1 | rfl | h1 <;>
  rcases Int.lt_trichotomy p2 0 with h2 | rfl | h2
  · rw [triSign_of_neg h1, triSign_of_neg h2]
    have hp := pos_sign_natAbs_eq (Int.neg_pos_of_neg h1) (Int.neg_pos_of_neg h2)
    rw [Int.natAbs_neg, Int.natAbs_neg] at hp
    have hsub : -p1 - -p2 = -(p1 - p2) := by
      rw [Int.sub_eq_add_neg, Int.neg_neg, Int.neg_sub, Int.add_comm, ← Int.sub_eq_add_neg]
    rw [hsub, triSign_neg] at hp; have hneg := congrArg (- ·) hp; rw [Int.neg_neg] at hneg
    rw [ite_eq_left (beq_self_eq_true (-1 : Int))]; dsimp only
    by_cases he : p1.natAbs = p2.natAbs
    · rw [ite_eq_left he] at hneg ⊢; exact hneg
    · rw [ite_eq_right he] at hneg ⊢; rw [ite_eq_right (by decide : ¬((-1 : Int) > 0))]; exact hneg
  · rw [triSign_of_neg h1, triSign_zero, Int.sub_zero, triSign_of_neg h1]; rfl
  · rw [triSign_of_neg h1, triSign_pos h2, triSign_of_neg (i_sub_neg (Int.lt_trans h1 h2))]; rfl
  · rw [triSign_zero, triSign_of_neg h2, Int.zero_sub, triSign_pos (Int.neg_pos_of_neg h2)]; rfl
  · rfl
  · rw [triSign_zero, triSign_pos h2, Int.zero_sub, triSign_of_neg (Int.neg_neg_of_pos h2)]; rfl
  · rw [triSign_pos h1, triSign_of_neg h2, triSign_pos (Int.sub_pos.mpr (Int.lt_trans h2 h1))]; rfl
  · rw [triSign_pos h1, triSign_zero, Int.sub_zero, triSign_pos h1]; rfl
  · rw [triSign_pos h1, triSign_pos h2, ite_eq_left (beq_self_eq_true (1 : Int))]; dsimp only
    by_cases he : p1.natAbs = p2.natAbs
    · rw [ite_eq_left he, ← pos_sign_natAbs_eq h1 h2, ite_eq_left he]
    · rw [ite_eq_right he, ite_eq_left (by decide : (1 : Int) > 0),
        ← pos_sign_natAbs_eq h1 h2, ite_eq_right he]
private theorem int_eq_of_sign_natAbs {x y : Int}
    (hs : triSign x = triSign y) (hn : x.natAbs = y.natAbs) : x = y := by
  have h := fallback_sign_natAbs_eq x y; rw [ite_eq_left (beq_iff_eq.mpr hs), ite_eq_left hn] at h
  exact i_eq_of_sub_eq_zero (triSign_eq_zero h.symm)

/-! ### Bilinear Cross-Product & Cramer Helpers -/

private theorem i_bilinear_cancel (ux uy vx vy : Int) :
    ux * (vy - uy) - uy * (vx - ux) = ux * vy - uy * vx := by
  rw [Int.mul_sub, Int.mul_sub, Int.mul_comm uy ux, i_sub_sub_cancel]
private theorem cross2_eq_det (p1 p2 p3 : Point64) :
    cross2 p1 p2 p3 = (p2.x - p1.x) * (p3.y - p1.y) - (p2.y - p1.y) * (p3.x - p1.x) := by
  unfold cross2; rw [← i_sub_sub_cancel p3.y p2.y p1.y, ← i_sub_sub_cancel p3.x p2.x p1.x]
  exact i_bilinear_cancel _ _ _ _
private theorem cross2_sub_eq_det (a b c d : Point64) :
    cross2 a b c - cross2 a b d = (b.y - a.y) * (d.x - c.x) - (d.y - c.y) * (b.x - a.x) := by
  rw [cross2_eq_det a b c, cross2_eq_det a b d]
  have hd : ∀ u1 u2 x1 y1 x2 y2 : Int, (u1 * y1 - u2 * x1) - (u1 * y2 - u2 * x2) =
      u2 * (x2 - x1) - (y2 - y1) * u1 := fun u1 u2 x1 y1 x2 y2 => by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_comm y2 u1, Int.mul_comm y1 u1]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]; ac_rfl
  rw [hd, i_sub_sub_cancel, i_sub_sub_cancel]
private theorem cramer_x (a b c d : Point64) :
    let dx1 := b.x - a.x; let dy1 := b.y - a.y; let dx2 := d.x - c.x; let dy2 := d.y - c.y
    a.x * (dy1 * dx2 - dy2 * dx1) + (-cross2 c d a) * dx1 =
      c.x * (dy1 * dx2 - dy2 * dx1) + (cross2 a b c) * dx2 := by
  dsimp only
  rw [cross2_eq_det c d a, cross2_eq_det a b c, ← Int.neg_sub c.y a.y, ← Int.neg_sub c.x a.x]
  have hcx : c.x = a.x + (c.x - a.x) := by rw [Int.add_comm, Int.sub_add_cancel]
  conv => rhs; arg 1; arg 1; rw [hcx]
  rw [Int.add_mul, Int.add_assoc]; congr 1
  generalize c.x - a.x = rx; generalize c.y - a.y = ry; generalize b.x - a.x = dx1
  generalize b.y - a.y = dy1; generalize d.x - c.x = dx2; generalize d.y - c.y = dy2
  rw [Int.mul_neg, Int.mul_neg, Int.neg_sub, Int.sub_neg, Int.add_comm, ← Int.sub_eq_add_neg,
    Int.sub_mul, Int.mul_sub, Int.sub_mul,
    show rx * (dy1 * dx2) = (dy1 * rx) * dx2 by ac_rfl, Int.add_comm (_ - _), i_sub_add_sub,
    show (dx1 * ry) * dx2 = (dx2 * ry) * dx1 by ac_rfl,
    show rx * (dy2 * dx1) = (dy2 * rx) * dx1 by ac_rfl]
private theorem cramer_y (a b c d : Point64) :
    let dx1 := b.x - a.x; let dy1 := b.y - a.y; let dx2 := d.x - c.x; let dy2 := d.y - c.y
    a.y * (dy1 * dx2 - dy2 * dx1) + (-cross2 c d a) * dy1 =
      c.y * (dy1 * dx2 - dy2 * dx1) + (cross2 a b c) * dy2 := by
  let sw : Point64 → Point64 := fun p => ⟨p.y, p.x, 0⟩
  have hneg := congrArg (- ·) (cramer_x (sw a) (sw b) (sw c) (sw d)); dsimp only [sw] at hneg ⊢
  have hcr : ∀ p q r : Point64, cross2 (sw p) (sw q) (sw r) = -cross2 p q r := fun p q r => by
    unfold cross2; dsimp only [sw]; rw [Int.neg_sub]
  rw [hcr c d a, hcr a b c, Int.neg_neg, show (b.x - a.x) * (d.y - c.y) -
      (d.x - c.x) * (b.y - a.y) = -((b.y - a.y) * (d.x - c.x) - (d.y - c.y) * (b.x - a.x)) by
    rw [Int.neg_sub, Int.mul_comm (b.x - a.x), Int.mul_comm (d.x - c.x)]] at hneg
  simp only [Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg] at hneg
  rw [Int.neg_mul]; exact hneg
private theorem cramer_int_unique {a b c d : Point64} {n1 n2 : Int}
    (hdet : (b.y - a.y) * (d.x - c.x) - (d.y - c.y) * (b.x - a.x) ≠ 0)
    (hx : a.x * ((b.y - a.y) * (d.x - c.x) - (d.y - c.y) * (b.x - a.x)) + n1 * (b.x - a.x) =
          c.x * ((b.y - a.y) * (d.x - c.x) - (d.y - c.y) * (b.x - a.x)) + n2 * (d.x - c.x))
    (hy : a.y * ((b.y - a.y) * (d.x - c.x) - (d.y - c.y) * (b.x - a.x)) + n1 * (b.y - a.y) =
          c.y * ((b.y - a.y) * (d.x - c.x) - (d.y - c.y) * (b.x - a.x)) + n2 * (d.y - c.y)) :
    n1 = -cross2 c d a ∧ n2 = cross2 a b c := by
  let dx1 := b.x - a.x; let dy1 := b.y - a.y; let dx2 := d.x - c.x; let dy2 := d.y - c.y
  let det := dy1 * dx2 - dy2 * dx1; let m1 := -cross2 c d a; let m2 := cross2 a b c
  have hl : ∀ x y z : Int, (x + y) - (x + z) = y - z := fun x y z => by
    rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_left_comm y (-x) (-z),
      ← Int.add_assoc x (-x), Int.add_right_neg, Int.zero_add, ← Int.sub_eq_add_neg]
  have hex : (n1 - m1) * dx1 = (n2 - m2) * dx2 := by
    have hd : (a.x * det + n1 * dx1) - (a.x * det + m1 * dx1) =
              (c.x * det + n2 * dx2) - (c.x * det + m2 * dx2) := by rw [hx, cramer_x a b c d]
    rwa [hl, hl, ← Int.sub_mul, ← Int.sub_mul] at hd
  have hey : (n1 - m1) * dy1 = (n2 - m2) * dy2 := by
    have hd : (a.y * det + n1 * dy1) - (a.y * det + m1 * dy1) =
              (c.y * det + n2 * dy2) - (c.y * det + m2 * dy2) := by rw [hy, cramer_y a b c d]
    rwa [hl, hl, ← Int.sub_mul, ← Int.sub_mul] at hd
  have hu : (n1 - m1) * det = 0 := by
    dsimp only [det]; rw [Int.mul_sub, ← Int.mul_assoc (n1 - m1) dy1 dx2, hey,
      ← Int.mul_assoc (n1 - m1) dy2 dx1, Int.mul_right_comm (n1 - m1) dy2 dx1, hex,
      Int.mul_right_comm (n2 - m2) dx2 dy2, Int.sub_self]
  have hv : (n2 - m2) * det = 0 := by
    dsimp only [det]; rw [Int.mul_sub, ← Int.mul_assoc (n2 - m2) dy1 dx2,
      Int.mul_right_comm (n2 - m2) dy1 dx2, ← hex, ← Int.mul_assoc (n2 - m2) dy2 dx1, ← hey,
      Int.mul_right_comm (n1 - m1) dx1 dy1, Int.sub_self]
  exact ⟨i_eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hu).resolve_right hdet),
         i_eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hv).resolve_right hdet)⟩
private theorem triSign_range_iff (u v : Int) :
    ((triSign u ≠ 0 ∨ triSign v ≠ 0) ∧ triSign u * triSign v ≤ 0) ↔
      ((u - v > 0 ∧ 0 ≤ u ∧ u ≤ u - v) ∨ (u - v < 0 ∧ u - v ≤ u ∧ u ≤ 0)) := by
  have hsub_lt : ∀ {x y : Int}, 0 < y → x - y < x := fun {x y} hy => by
    have := Int.add_lt_add_left (Int.neg_neg_of_pos hy) x
    rwa [Int.add_zero, ← Int.sub_eq_add_neg] at this
  have hsub_gt : ∀ {x y : Int}, y < 0 → x < x - y := fun {x y} hy => by
    rw [Int.sub_eq_add_neg]; exact Int.lt_add_of_pos_right x (Int.neg_pos_of_neg hy)
  rcases Int.lt_trichotomy u 0 with hu | rfl | hu <;>
  rcases Int.lt_trichotomy v 0 with hv | rfl | hv
  · rw [triSign_of_neg hu, triSign_of_neg hv]
    exact ⟨fun ⟨_, h⟩ => absurd h (by decide), fun h => h.elim
      (fun ⟨_, a, _⟩ => absurd a (Int.not_le.mpr hu))
      (fun ⟨_, hle, _⟩ => absurd hle (Int.not_le.mpr (hsub_gt hv)))⟩
  · rw [triSign_of_neg hu, triSign_zero, Int.mul_zero, Int.sub_zero]
    exact ⟨fun _ => Or.inr ⟨hu, Int.le_refl _, Int.le_of_lt hu⟩,
      fun _ => ⟨Or.inl (by decide), Int.le_refl _⟩⟩
  · rw [triSign_of_neg hu, triSign_pos hv]
    exact ⟨fun _ => Or.inr ⟨Int.lt_trans (hsub_lt hv) hu, Int.le_of_lt (hsub_lt hv),
      Int.le_of_lt hu⟩, fun _ => ⟨Or.inl (by decide), by decide⟩⟩
  · rw [triSign_zero, triSign_of_neg hv, Int.zero_mul, Int.zero_sub]
    exact ⟨fun _ => Or.inl ⟨Int.neg_pos_of_neg hv, Int.le_refl _,
      Int.le_of_lt (Int.neg_pos_of_neg hv)⟩, fun _ => ⟨Or.inr (by decide), Int.le_refl _⟩⟩
  · rw [triSign_zero, Int.zero_mul, Int.sub_self]
    exact ⟨fun ⟨h, _⟩ => h.elim (absurd rfl) (absurd rfl), fun h => h.elim
      (fun ⟨a, _, _⟩ => absurd a (by decide)) (fun ⟨a, _, _⟩ => absurd a (by decide))⟩
  · rw [triSign_zero, triSign_pos hv, Int.zero_mul, Int.zero_sub]
    exact ⟨fun _ => Or.inr ⟨Int.neg_neg_of_pos hv, Int.le_of_lt (Int.neg_neg_of_pos hv),
      Int.le_refl _⟩, fun _ => ⟨Or.inr (by decide), Int.le_refl _⟩⟩
  · rw [triSign_pos hu, triSign_of_neg hv]
    exact ⟨fun _ => Or.inl ⟨Int.lt_trans hu (hsub_gt hv), Int.le_of_lt hu,
      Int.le_of_lt (hsub_gt hv)⟩, fun _ => ⟨Or.inl (by decide), by decide⟩⟩
  · rw [triSign_pos hu, triSign_zero, Int.mul_zero, Int.sub_zero]
    exact ⟨fun _ => Or.inl ⟨hu, Int.le_of_lt hu, Int.le_refl _⟩,
      fun _ => ⟨Or.inl (by decide), Int.le_refl _⟩⟩
  · rw [triSign_pos hu, triSign_pos hv]
    exact ⟨fun ⟨_, h⟩ => absurd h (by decide), fun h => h.elim
      (fun ⟨_, _, hle⟩ => absurd hle (Int.not_le.mpr (hsub_lt hv)))
      (fun ⟨_, _, hu0⟩ => absurd hu0 (Int.not_le.mpr hu))⟩
private theorem triSign_strict_iff (u v : Int) :
    (triSign u * triSign v < 0) ↔
      ((u - v > 0 ∧ 0 < u ∧ u < u - v) ∨ (u - v < 0 ∧ u - v < u ∧ u < 0)) := by
  have hu_ne : ∀ h : u = u - v, v = 0 := fun h => by
    have h1 := congrArg (· + v) h; rw [Int.sub_add_cancel] at h1
    have h2 := congrArg (· - u) h1; rwa [Int.sub_self, Int.add_comm, Int.add_sub_cancel] at h2
  constructor
  · intro hlt
    have htu : triSign u ≠ 0 := fun h0 => by
      rw [h0, Int.zero_mul] at hlt; exact absurd hlt (by decide)
    have htv : triSign v ≠ 0 := fun h0 => by
      rw [h0, Int.mul_zero] at hlt; exact absurd hlt (by decide)
    have hu0 : u ≠ 0 := fun h0 => htu (by rw [h0]; rfl)
    have hv0 : u ≠ u - v := fun h => htv (by rw [hu_ne h]; rfl)
    rcases (triSign_range_iff u v).mp ⟨Or.inl htu, Int.le_of_lt hlt⟩ with
      ⟨hp, h1, h2⟩ | ⟨hn, h1, h2⟩
    · exact Or.inl ⟨hp, i_lt_of_le_ne h1 hu0.symm, i_lt_of_le_ne h2 hv0⟩
    · exact Or.inr ⟨hn, i_lt_of_le_ne h1 (Ne.symm hv0), i_lt_of_le_ne h2 hu0⟩
  · intro hr
    have ⟨_, hle⟩ := (triSign_range_iff u v).mpr (hr.elim
      (fun ⟨a, b, c⟩ => Or.inl ⟨a, Int.le_of_lt b, Int.le_of_lt c⟩)
      (fun ⟨a, b, c⟩ => Or.inr ⟨a, Int.le_of_lt b, Int.le_of_lt c⟩))
    have hu0 : u ≠ 0 := hr.elim (fun ⟨_, b, _⟩ => Int.ne_of_gt b) (fun ⟨_, _, c⟩ => Int.ne_of_lt c)
    have hv0 : v ≠ 0 := fun h0 => by
      subst h0; exact hr.elim (fun ⟨_, _, c⟩ => Int.lt_irrefl u (by rwa [Int.sub_zero] at c))
        (fun ⟨_, b, _⟩ => Int.lt_irrefl u (by rwa [Int.sub_zero] at b))
    exact i_lt_of_le_ne hle
      (Int.mul_ne_zero (fun h => hu0 (triSign_eq_zero h)) (fun h => hv0 (triSign_eq_zero h)))
private theorem det_sign_combine {d : Int} {A1 A2 B1 B2 C1 C2 D1 D2 : Prop} :
    (d ≠ 0 ∧ ((d > 0 ∧ A1 ∧ A2 ∧ C1 ∧ C2) ∨ (d < 0 ∧ B1 ∧ B2 ∧ D1 ∧ D2))) ↔
    (((d > 0 ∧ A1 ∧ A2) ∨ (d < 0 ∧ B1 ∧ B2)) ∧ ((d > 0 ∧ C1 ∧ C2) ∨ (d < 0 ∧ D1 ∧ D2))) := by
  constructor
  · rintro ⟨_, ⟨hp, a1, a2, c1, c2⟩ | ⟨hn, b1, b2, d1, d2⟩⟩
    · exact ⟨Or.inl ⟨hp, a1, a2⟩, Or.inl ⟨hp, c1, c2⟩⟩
    · exact ⟨Or.inr ⟨hn, b1, b2⟩, Or.inr ⟨hn, d1, d2⟩⟩
  · rintro ⟨⟨hp, a1, a2⟩ | ⟨hn, b1, b2⟩, ⟨hp2, c1, c2⟩ | ⟨hn2, d1, d2⟩⟩
    · exact ⟨Int.ne_of_gt hp, Or.inl ⟨hp, a1, a2, c1, c2⟩⟩
    · exact absurd (Int.lt_trans hn2 hp) (Int.lt_irrefl _)
    · exact absurd (Int.lt_trans hn hp2) (Int.lt_irrefl _)
    · exact ⟨Int.ne_of_lt hn, Or.inr ⟨hn, b1, b2, d1, d2⟩⟩

/-! ### Shared `Rat` Rounding & Line-Intersection Helpers -/

private theorem rat_0_div : (0 : Rat) = ((0 : Int) : Rat) / ((1 : Int) : Rat) := by
  rw [Rat.div_def, show ((0 : Int) : Rat) = 0 from rfl, Rat.zero_mul]
private theorem rat_neg_div_int (a b : Int) :
    -((a : Rat) / (b : Rat)) = ((-a : Int) : Rat) / (b : Rat) := by
  rw [Rat.div_def, Rat.div_def, Rat.intCast_neg, Rat.neg_mul]
private theorem rat_half_bounds_zero : -((1 : Rat) / 2) ≤ 0 ∧ (0 : Rat) ≤ (1 : Rat) / 2 :=
  ⟨by change -(((1 : Int) : Rat) / ((2 : Int) : Rat)) ≤ 0
      rw [rat_neg_div_int, rat_0_div]; exact rat_div_le_div (by decide) (by decide) (by decide),
   by rw [rat_0_div]; exact rat_div_le_div (by decide) (by decide) (by decide)⟩
private theorem rat_widen_half_to_three_half {r : Rat}
    (h1 : -((1 : Rat) / 2) ≤ r) (h2 : r ≤ (1 : Rat) / 2) :
    -((3 : Rat) / 2) ≤ r ∧ r ≤ (3 : Rat) / 2 := by
  have hlo : -((3 : Rat) / 2) ≤ -((1 : Rat) / 2) := by
    change -(((3 : Int) : Rat) / ((2 : Int) : Rat)) ≤ -(((1 : Int) : Rat) / ((2 : Int) : Rat))
    rw [rat_neg_div_int, rat_neg_div_int]; exact rat_div_le_div (by decide) (by decide) (by decide)
  exact ⟨Rat.le_trans hlo h1, Rat.le_trans h2 (rat_div_le_div (by decide) (by decide) (by decide))⟩
private theorem rat_div_le_div_iff {a b c d : Int} (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) ↔ a * d ≤ c * b := by
  refine ⟨fun h => ?_, rat_div_le_div hb hd⟩
  have hb0 := rat_ne_zero_of_pos (Rat.intCast_pos.mpr hb)
  have hd0 := rat_ne_zero_of_pos (Rat.intCast_pos.mpr hd)
  have h1 := rat_mul_le_mul_of_nonneg_right h (Rat.intCast_nonneg.mpr (Int.le_of_lt hb))
  rw [Rat.div_mul_cancel hb0] at h1
  have h2 := rat_mul_le_mul_of_nonneg_right h1 (Rat.intCast_nonneg.mpr (Int.le_of_lt hd))
  rw [Rat.mul_assoc, Rat.mul_comm (b : Rat) (d : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel hd0,
    ← Rat.intCast_mul, ← Rat.intCast_mul] at h2
  exact (rat_le_iff_int _ _).mp h2
private theorem rat_neg_add_self (c : Rat) : -c + c = 0 := by
  rw [Rat.add_comm, ← Rat.sub_eq_add_neg, Rat.sub_self]
private theorem rat_sub_eq_add_sub (a b c : Rat) : (a + b) - (a + c) = b - c := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, Rat.add_left_comm b (-a) (-c),
    ← Rat.add_assoc a (-a), Rat.add_comm a (-a), rat_neg_add_self, Rat.zero_add,
    ← Rat.sub_eq_add_neg]
private theorem rat_sub_add_sub (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.add_assoc (-b) b (-c),
    rat_neg_add_self, Rat.zero_add, ← Rat.sub_eq_add_neg]
private theorem rat_add_div_int (k a d : Int) (hd : (d : Rat) ≠ 0) :
    (k : Rat) + (a : Rat) / (d : Rat) = ((k * d + a : Int) : Rat) / (d : Rat) := by
  rw [Rat.intCast_add, Rat.intCast_mul, Rat.div_def, Rat.div_def, Rat.add_mul,
    Rat.mul_assoc, Rat.mul_inv_cancel _ hd, Rat.mul_one]
private theorem rat_sub_div_int (k a d : Int) (hd : (d : Rat) ≠ 0) :
    (k : Rat) - (a : Rat) / (d : Rat) = ((k * d - a : Int) : Rat) / (d : Rat) := by
  rw [Rat.sub_eq_add_neg, rat_neg_div_int, rat_add_div_int k (-a) d hd, ← Int.sub_eq_add_neg]
private theorem int_sub_rat_err_le_half_iff (q : Rat) (k : Int) :
    (-((1 : Rat) / 2) ≤ (k : Rat) - q ∧ (k : Rat) - q ≤ (1 : Rat) / 2) ↔
      (2 * q.num - (q.den : Int) ≤ 2 * (q.den : Int) * k ∧
       2 * (q.den : Int) * k ≤ 2 * q.num + (q.den : Int)) := by
  have hd_pos : (0 : Int) < (q.den : Int) := Int.natCast_pos.mpr q.den_pos
  have hd0 := rat_ne_zero_of_pos (Rat.intCast_pos.mpr hd_pos)
  have hq : q = (q.num : Rat) / ((q.den : Int) : Rat) := by
    have hm := Rat.mkRat_self q; rw [Rat.mkRat_eq_div, ← Rat.intCast_natCast] at hm; exact hm.symm
  have hdiff :
      (k : Rat) - q = ((k * (q.den : Int) - q.num : Int) : Rat) / ((q.den : Int) : Rat) := by
    conv => lhs; arg 2; rw [hq]
    exact rat_sub_div_int k q.num (q.den : Int) hd0
  rw [hdiff]
  change (-(((1 : Int) : Rat) / ((2 : Int) : Rat)) ≤ _ ∧
    _ ≤ ((1 : Int) : Rat) / ((2 : Int) : Rat)) ↔ _
  rw [rat_neg_div_int, rat_div_le_div_iff (by decide) hd_pos,
    rat_div_le_div_iff hd_pos (by decide)]
  have he1 : (k * (q.den : Int) - q.num) * 2 = 2 * (q.den : Int) * k - 2 * q.num := by
    rw [Int.sub_mul, Int.mul_comm _ 2, Int.mul_comm q.num 2]; congr 1; ac_rfl
  rw [he1, show (-1 : Int) * (q.den : Int) = -(q.den : Int) by rw [Int.neg_mul, Int.one_mul],
    Int.one_mul]
  apply and_congr <;> constructor <;> intro h
  · have h' := Int.add_le_add_right h (2 * q.num)
    rwa [Int.sub_add_cancel, Int.add_comm, ← Int.sub_eq_add_neg] at h'
  · have h' := Int.add_le_add_right h (-(2 * q.num))
    rwa [@Int.sub_eq_add_neg (2 * q.num) (q.den : Int), Int.add_comm (2 * q.num), Int.add_assoc,
      Int.add_right_neg, Int.add_zero, ← Int.sub_eq_add_neg] at h'
  · have h' := Int.add_le_add_left h (2 * q.num)
    rwa [Int.add_comm (2 * q.num) (_ - _), Int.sub_add_cancel] at h'
  · have h' := Int.sub_le_sub_right h (2 * q.num)
    rwa [Int.add_comm (2 * q.num), Int.add_sub_cancel] at h'
private theorem int_mono_bounds_of_err_le_half {lo hi r : Int} {q : Rat}
    (herr : -((1 : Rat) / 2) ≤ (r : Rat) - q ∧ (r : Rat) - q ≤ (1 : Rat) / 2)
    (hlo : (lo : Rat) ≤ q) (hhi : q ≤ (hi : Rat)) : lo ≤ r ∧ r ≤ hi := by
  have hr1 : (r : Rat) = (r : Rat) / ((1 : Int) : Rat) := by
    have h := rat_add_div_int r 0 1 (by decide)
    rw [rat_0_div.symm, Rat.add_zero, Int.mul_one, Int.add_zero] at h; exact h
  have hcancel : q + ((r : Rat) - q) = (r : Rat) := by
    rw [Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc, rat_neg_add_self, Rat.add_zero]
  have h1 := rat_add_le_add hlo herr.1
  rw [← Rat.sub_eq_add_neg, hcancel,
    show (1 : Rat) / 2 = ((1 : Int) : Rat) / ((2 : Int) : Rat) from rfl,
    rat_sub_div_int lo 1 2 (by decide), Int.mul_comm lo 2, hr1,
    rat_div_le_div_iff (by decide) (by decide), Int.mul_one, Int.mul_comm r 2] at h1
  have h2 := rat_add_le_add hhi herr.2
  rw [hcancel, show (1 : Rat) / 2 = ((1 : Int) : Rat) / ((2 : Int) : Rat) from rfl,
    rat_add_div_int hi 1 2 (by decide), Int.mul_comm hi 2, hr1,
    rat_div_le_div_iff (by decide) (by decide), Int.mul_one, Int.mul_comm r 2] at h2
  have h2ge : (0 : Int) ≤ 2 := by decide
  refine ⟨Classical.byContradiction fun h => ?_, Classical.byContradiction fun h => ?_⟩
  · have hm := Int.mul_le_mul_of_nonneg_left (Int.lt_iff_add_one_le.mp (Int.not_le.mp h)) h2ge
    rw [Int.mul_add, Int.mul_one] at hm
    have h1' := Int.add_le_add_right h1 1; rw [Int.sub_add_cancel] at h1'
    exact absurd (Int.le_of_add_le_add_left (Int.le_trans hm h1')) (by decide)
  · have hm := Int.mul_le_mul_of_nonneg_left (Int.lt_iff_add_one_le.mp (Int.not_le.mp h)) h2ge
    rw [Int.mul_add, Int.mul_one] at hm
    exact absurd (Int.le_of_add_le_add_left (Int.le_trans hm h2)) (by decide)
private theorem rat_clamp0_err (a d : Int) : (a : Rat) - ((a : Rat) + 0 * (d : Rat)) = 0 := by
  rw [Rat.zero_mul, Rat.add_zero, Rat.sub_self]
private theorem rat_clamp1_err (a b : Int) :
    (b : Rat) - ((a : Rat) + 1 * ((b - a : Int) : Rat)) = 0 := by
  rw [Rat.one_mul, ← Rat.intCast_add, Int.add_comm, Int.sub_add_cancel, Rat.sub_self]
private theorem line_interp_box {t : Rat} (ht0 : (0 : Rat) ≤ t) (ht1 : t ≤ (1 : Rat)) (a b : Int) :
    ((min a b : Int) : Rat) ≤ (a : Rat) + t * ((b - a : Int) : Rat) ∧
    (a : Rat) + t * ((b - a : Int) : Rat) ≤ ((max a b : Int) : Rat) := by
  have h1t : (0 : Rat) ≤ 1 - t := (Rat.le_iff_sub_nonneg t 1).mp ht1
  have hcomb : (a : Rat) + t * ((b - a : Int) : Rat) = (1 - t) * (a : Rat) + t * (b : Rat) := by
    rw [Rat.intCast_sub, Rat.sub_eq_add_neg (b : Rat), Rat.mul_add, Rat.mul_neg,
      Rat.sub_eq_add_neg 1 t, Rat.add_mul, Rat.one_mul, Rat.neg_mul, ← Rat.add_assoc,
      Rat.add_assoc (a : Rat) (t * (b : Rat)), Rat.add_comm (t * (b : Rat)) (-(t * (a : Rat))),
      ← Rat.add_assoc]
  have hunit : ∀ m : Rat, (1 - t) * m + t * m = m := fun m => by
    rw [← Rat.add_mul, Rat.sub_eq_add_neg, Rat.add_assoc, rat_neg_add_self,
      Rat.add_zero, Rat.one_mul]
  rw [hcomb]; refine ⟨?_, ?_⟩
  · have h := rat_add_le_add (rat_mul_le_mul_of_nonneg_left (rat_intCast_le (i_min_le_l a b)) h1t)
      (rat_mul_le_mul_of_nonneg_left (rat_intCast_le (i_min_le_r a b)) ht0)
    rwa [hunit] at h
  · have h := rat_add_le_add (rat_mul_le_mul_of_nonneg_left (rat_intCast_le (i_le_max_l a b)) h1t)
      (rat_mul_le_mul_of_nonneg_left (rat_intCast_le (i_le_max_r a b)) ht0)
    rwa [hunit] at h
private theorem rat_mul_div_mul_cancel (A B C : Rat) (hB : B ≠ 0) (hC : C ≠ 0) :
    ((A * C) / (C * B)) * B = A := by
  have hCB : C * B ≠ 0 := fun h => hC (by
    have h1 := congrArg (· * B⁻¹) h
    rwa [Rat.zero_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ hB, Rat.mul_one] at h1)
  have heq : (((A * C) / (C * B)) * B) * C = A * C := by
    rw [Rat.mul_assoc, Rat.mul_comm B C, Rat.div_mul_cancel hCB]
  have hinv := congrArg (· * C⁻¹) heq
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hC, Rat.mul_one,
       Rat.mul_assoc, Rat.mul_inv_cancel _ hC, Rat.mul_one] at hinv
private theorem rat_neg_div_neg (a b : Int) (hb : b ≠ 0) :
    (a : Rat) / (b : Rat) = ((-a : Int) : Rat) / ((-b : Int) : Rat) := by
  have hb0 : (b : Rat) ≠ 0 := fun h => hb (Rat.intCast_inj.mp h)
  have hn : ((-a : Int) : Rat) = (a : Rat) * ((-1 : Int) : Rat) := by
    rw [← Rat.intCast_mul, Int.mul_neg, Int.mul_one]
  have hd : ((-b : Int) : Rat) = ((-1 : Int) : Rat) * (b : Rat) := by
    rw [← Rat.intCast_mul, Int.neg_mul, Int.one_mul]
  calc (a : Rat) / (b : Rat) = (a : Rat) * (b : Rat)⁻¹ := Rat.div_def _ _
    _ = (((a : Rat) * ((-1 : Int) : Rat)) / (((-1 : Int) : Rat) * (b : Rat)) * (b : Rat)) *
          (b : Rat)⁻¹ := by rw [rat_mul_div_mul_cancel _ _ _ hb0 (by decide)]
    _ = ((-a : Int) : Rat) / ((-b : Int) : Rat) := by
        rw [← hn, ← hd, Rat.mul_assoc, Rat.mul_inv_cancel _ hb0, Rat.mul_one]
private theorem lineIntersect_vert_eq {ln1a ln1b ln2a ln2b : Point64}
    (hdet : (ln1b.y - ln1a.y) * (ln2b.x - ln2a.x) - (ln2b.y - ln2a.y) * (ln1b.x - ln1a.x) ≠ 0)
    (hv : ln2a.x = ln2b.x) :
    let dx1 := ln1b.x - ln1a.x; let dy1 := ln1b.y - ln1a.y
    let dx2 := ln2b.x - ln2a.x; let dy2 := ln2b.y - ln2a.y
    (ln1a.x : Rat) + ((((ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2 : Int) : Rat) /
      ((dy1 * dx2 - dy2 * dx1 : Int) : Rat)) * (dx1 : Rat) = (ln2a.x : Rat) := by
  dsimp only; have hdx2 : ln2b.x - ln2a.x = 0 := by rw [← hv, Int.sub_self]
  rw [hdx2, Int.mul_zero, Int.zero_sub] at hdet
  rw [hdx2, Int.mul_zero, Int.sub_zero, Int.mul_zero, Int.zero_sub]
  let dy2 := ln2b.y - ln2a.y; let dx1 := ln1b.x - ln1a.x
  have hnum : (ln1a.x - ln2a.x) * dy2 = (ln2a.x - ln1a.x) * (-dy2) := by
    rw [← Int.neg_sub ln2a.x ln1a.x, Int.neg_mul, ← Int.mul_neg]
  have hden : -(dy2 * dx1) = (-dy2) * dx1 := (Int.neg_mul dy2 dx1).symm
  have hndy2 : ((-dy2 : Int) : Rat) ≠ 0 := fun hz => by
    have h0 : -dy2 = 0 := Rat.intCast_inj.mp hz; rw [hden, h0, Int.zero_mul] at hdet; exact hdet rfl
  have hdx1 : (dx1 : Rat) ≠ 0 := fun hz => by
    have h0 : dx1 = 0 := Rat.intCast_inj.mp hz; rw [hden, h0, Int.mul_zero] at hdet; exact hdet rfl
  change (ln1a.x : Rat) +
      ((((ln1a.x - ln2a.x) * dy2 : Int) : Rat) / ((-(dy2 * dx1) : Int) : Rat)) * (dx1 : Rat) =
    (ln2a.x : Rat)
  rw [hnum, hden, Rat.intCast_mul, Rat.intCast_mul, rat_mul_div_mul_cancel _ _ _ hdx1 hndy2,
    ← Rat.intCast_add, Int.add_comm, Int.sub_add_cancel]
private theorem lineIntersect_horz_eq {ln1a ln1b ln2a ln2b : Point64}
    (hdet : (ln1b.y - ln1a.y) * (ln2b.x - ln2a.x) - (ln2b.y - ln2a.y) * (ln1b.x - ln1a.x) ≠ 0)
    (hh : ln2a.y = ln2b.y) :
    let dx1 := ln1b.x - ln1a.x; let dy1 := ln1b.y - ln1a.y
    let dx2 := ln2b.x - ln2a.x; let dy2 := ln2b.y - ln2a.y
    (ln1a.y : Rat) + ((((ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2 : Int) : Rat) /
      ((dy1 * dx2 - dy2 * dx1 : Int) : Rat)) * (dy1 : Rat) = (ln2a.y : Rat) := by
  let sw : Point64 → Point64 := fun p => ⟨p.y, p.x, 0⟩
  have hdet' : ((sw ln1b).y - (sw ln1a).y) * ((sw ln2b).x - (sw ln2a).x) -
      ((sw ln2b).y - (sw ln2a).y) * ((sw ln1b).x - (sw ln1a).x) ≠ 0 := by
    dsimp only [sw]; intro h0; apply hdet; have hneg := congrArg (- ·) h0
    rw [Int.neg_sub, Int.mul_comm (ln1b.x - ln1a.x), Int.mul_comm (ln2b.x - ln2a.x)] at hneg
    exact hneg
  have hv := lineIntersect_vert_eq (ln1a := sw ln1a) (ln1b := sw ln1b)
    (ln2a := sw ln2a) (ln2b := sw ln2b) hdet' hh
  dsimp only [sw] at hv ⊢
  have hn : (ln1a.y - ln2a.y) * (ln2b.x - ln2a.x) - (ln1a.x - ln2a.x) * (ln2b.y - ln2a.y) =
      -((ln1a.x - ln2a.x) * (ln2b.y - ln2a.y) - (ln1a.y - ln2a.y) * (ln2b.x - ln2a.x)) :=
    (Int.neg_sub _ _).symm
  have hd : (ln1b.x - ln1a.x) * (ln2b.y - ln2a.y) - (ln2b.x - ln2a.x) * (ln1b.y - ln1a.y) =
      -((ln1b.y - ln1a.y) * (ln2b.x - ln2a.x) - (ln2b.y - ln2a.y) * (ln1b.x - ln1a.x)) := by
    rw [Int.neg_sub, Int.mul_comm (ln1b.x - ln1a.x), Int.mul_comm (ln2b.x - ln2a.x)]
  rwa [hn, hd, ← rat_neg_div_neg _ _ hdet] at hv
private theorem snap_coord_err (e i : Int) (ps : Rat) (hna : (e - i).natAbs ≤ 1)
    (herr : -((1 : Rat) / 2) ≤ (i : Rat) - ps ∧ (i : Rat) - ps ≤ (1 : Rat) / 2) :
    -((3 : Rat) / 2) ≤ (e : Rat) - ps ∧ (e : Rat) - ps ≤ (3 : Rat) / 2 := by
  have ⟨hd1, hd2⟩ := i_bounds_of_natAbs_le hna
  have q1 : ((-1 : Int) : Rat) ≤ (e : Rat) - (i : Rat) := by
    rw [← Rat.intCast_sub]; exact rat_intCast_le hd1
  have q2 : (e : Rat) - (i : Rat) ≤ ((1 : Int) : Rat) := by
    rw [← Rat.intCast_sub]; exact rat_intCast_le hd2
  have hl := rat_add_le_add q1 herr.1; have hr := rat_add_le_add q2 herr.2
  rw [rat_sub_add_sub] at hl hr
  have hc1 : -((3 : Rat) / 2) ≤ ((-1 : Int) : Rat) + -((1 : Rat) / 2) := by
    change -(((3 : Int) : Rat) / ((2 : Int) : Rat)) ≤
      ((-1 : Int) : Rat) + -(((1 : Int) : Rat) / ((2 : Int) : Rat))
    rw [rat_neg_div_int, rat_neg_div_int, rat_add_div_int (-1) (-1) 2 (by decide)]
    exact Rat.le_refl
  have hc2 : ((1 : Int) : Rat) + (1 : Rat) / 2 ≤ (3 : Rat) / 2 := by
    change ((1 : Int) : Rat) + ((1 : Int) : Rat) / ((2 : Int) : Rat) ≤
      ((3 : Int) : Rat) / ((2 : Int) : Rat)
    rw [rat_add_div_int 1 1 2 (by decide)]; exact Rat.le_refl
  exact ⟨Rat.le_trans hc1 hl, Rat.le_trans hr hc2⟩

/-! ### Shared Area, Bounds, Snapping & Collinearity Helpers -/

private def area2Prefix (path : Path64) (m : Nat) : Int :=
  (List.range m).foldl (fun acc i =>
    let prev := path[(i + path.size - 1) % path.size]!; let curr := path[i]!
    acc + (prev.y + curr.y) * (prev.x - curr.x)) 0
private theorem area2Prefix_succ (path : Path64) (m : Nat) :
    area2Prefix path (m + 1) = area2Prefix path m +
      (path[(m + path.size - 1) % path.size]!.y + path[m]!.y) *
      (path[(m + path.size - 1) % path.size]!.x - path[m]!.x) := by
  unfold area2Prefix; rw [List.range_succ, List.foldl_append]; rfl
private theorem area2UnrolledAux_inv (path : Path64) (pairs : Nat)
    (hn : 3 ≤ path.size) (hpairs : 2 * pairs ≤ path.size) :
    ∀ rem acc it2, rem ≤ pairs →
      it2 = (if pairs - rem = 0 then path.size - 1 else 2 * (pairs - rem) - 1) →
      area2UnrolledAux path pairs rem acc it2 =
        (acc + (area2Prefix path (2 * pairs) - area2Prefix path (2 * (pairs - rem))),
         if pairs = 0 then path.size - 1 else 2 * pairs - 1) := by
  intro rem; induction rem with
  | zero =>
    intro acc it2 _ hit2; simp only [Nat.sub_zero] at hit2 ⊢
    unfold area2UnrolledAux; rw [hit2, Int.sub_self, Int.add_zero]
  | succ r ih =>
    intro acc it2 hle hit2; unfold area2UnrolledAux
    let done := pairs - (r + 1); have hdone_eq : pairs - r = done + 1 := n_sub_succ_add1 hle
    have hdone_lt : done < pairs :=
      Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ r) hle) (Nat.zero_lt_succ r)
    have h2done1_lt : 2 * done + 1 < path.size := by
      have h1 : 2 * (done + 1) ≤ 2 * pairs := Nat.mul_le_mul_left 2 hdone_lt
      rw [Nat.mul_add] at h1
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans h1 hpairs)
    have h1 : (2 * done + path.size - 1) % path.size = it2 := by
      rw [hit2]; by_cases hd0 : done = 0
      · rw [ite_eq_left hd0, hd0, Nat.mul_zero, Nat.zero_add]
        exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hn) (by decide))
      · rw [ite_eq_right hd0]
        exact prev_idx_mod (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hd0))
          (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) h2done1_lt))
    have h2 : (2 * done + 1 + path.size - 1) % path.size = 2 * done :=
      prev_idx_mod (Nat.le_add_left 1 (2 * done)) (Nat.le_of_lt h2done1_lt)
    have hit2' : 2 * done + 1 =
        (if pairs - r = 0 then path.size - 1 else 2 * (pairs - r) - 1) := by
      rw [hdone_eq, ite_eq_right (Nat.succ_ne_zero _), Nat.mul_add]; rfl
    rw [ih _ (2 * done + 1) (Nat.le_of_lt hle) hit2', hdone_eq, Nat.mul_add,
      area2Prefix_succ path (2 * done + 1), area2Prefix_succ path (2 * done), h1, h2]
    refine Prod.ext ?_ rfl; dsimp only
    have hcancel : ∀ a b c d e : Int, a + b + c + (d - (e + b + c)) = a + (d - e) :=
      fun a b c d e => by
        have hbc : a + b + c + (d + (-e + -b + -c)) =
          a + (d + -e) + (b + -b) + (c + -c) := by ac_rfl
        simp only [Int.sub_eq_add_neg, Int.neg_add]
        rw [hbc, Int.add_right_neg, Int.add_right_neg, Int.add_zero, Int.add_zero]
    exact hcancel _ _ _ _ _
private def shoelacePrefix (path : Path64) (m : Nat) : Int :=
  (List.range m).foldl (fun acc i =>
    let prev := path[(i + path.size - 1) % path.size]!; let curr := path[i]!
    acc + (prev.x * curr.y - prev.y * curr.x)) 0
private theorem shoelace_step_diff (px py cx cy : Int) :
    (py + cy) * (px - cx) - (px * cy - py * cx) = px * py - cx * cy := by
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm py px, Int.mul_comm cy px,
    Int.mul_comm cy cx]
  have h : (px * py - py * cx + (px * cy - cx * cy)) - (px * cy - py * cx) =
      (px * py - cx * cy) + (-(py * cx) + py * cx) + (px * cy + -(px * cy)) := by
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]; ac_rfl
  rw [h, i_neg_add_self, Int.add_right_neg, Int.add_zero, Int.add_zero]
private theorem area2Prefix_sub_shoelace (path : Path64) (hn : 1 ≤ path.size) :
    ∀ m, m ≤ path.size →
      area2Prefix path m - shoelacePrefix path m =
        if m = 0 then 0
        else path[path.size - 1]!.x * path[path.size - 1]!.y - path[m - 1]!.x * path[m - 1]!.y := by
  intro m; induction m with
  | zero => intro _; rfl
  | succ k ih =>
    intro hle
    have hs : shoelacePrefix path (k + 1) = shoelacePrefix path k +
        (path[(k + path.size - 1) % path.size]!.x * path[k]!.y -
         path[(k + path.size - 1) % path.size]!.y * path[k]!.x) := by
      unfold shoelacePrefix; rw [List.range_succ, List.foldl_append]; rfl
    have hda : ∀ a1 a2 s1 s2 : Int, (a1 + a2) - (s1 + s2) = (a1 - s1) + (a2 - s2) :=
      fun a1 a2 s1 s2 => by simp only [Int.sub_eq_add_neg, Int.neg_add]; ac_rfl
    rw [area2Prefix_succ, hs, hda, shoelace_step_diff, ih (Nat.le_of_lt hle)]
    by_cases hk0 : k = 0
    · subst hk0; rw [ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero _), Nat.zero_add,
        Int.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hn (by decide))]
    · rw [ite_eq_right hk0, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
        prev_idx_mod (Nat.pos_of_ne_zero hk0) (Nat.le_of_lt hle), i_sub_add_sub]
private theorem rat_min_max (a b : Rat) :
    min a b ≤ a ∧ min a b ≤ b ∧ a ≤ max a b ∧ b ≤ max a b := by
  change (if a ≤ b then a else b) ≤ a ∧ (if a ≤ b then a else b) ≤ b ∧
    a ≤ (if a ≤ b then b else a) ∧ b ≤ (if a ≤ b then b else a)
  by_cases h : a ≤ b
  · simp only [ite_eq_left h]; exact ⟨Rat.le_refl, h, h, Rat.le_refl⟩
  · have hlt := Rat.le_of_lt (Rat.not_le.mp h)
    simp only [ite_eq_right h]; exact ⟨hlt, Rat.le_refl, Rat.le_refl, hlt⟩
private def lineIntersectExactBody (a1x a1y b1x b1y a2x a2y b2x b2y : Int) : Option Point64 :=
  let dx1 := b1x - a1x; let dy1 := b1y - a1y; let dx2 := b2x - a2x; let dy2 := b2y - a2y
  let det := dy1 * dx2 - dy2 * dx1
  if det == 0 then none
  else
    let t : Rat := (((a1x - a2x) * dy2 - (a1y - a2y) * dx2 : Int) : Rat) / (det : Rat)
    if t ≤ 0 then some { x := a1x, y := a1y, z := 0 }
    else if t ≥ 1 then some { x := b1x, y := b1y, z := 0 }
    else some { x := roundEvenRat ((a1x : Rat) + t * (dx1 : Rat)),
                y := roundEvenRat ((a1y : Rat) + t * (dy1 : Rat)), z := 0 }
private def snapStep (ip0 : Point64) (acc : Option (Point64 × Int))
    (c : Point64 × Bool) : Option (Point64 × Int) :=
  let (e, onOther) := c; let ex : Int := (e.x - ip0.x).natAbs; let ey : Int := (e.y - ip0.y).natAbs
  let bestD := match acc with | none => (3 : Int) | some (_, d) => d
  if ex ≤ 1 && ey ≤ 1 && ex + ey < bestD && onOther then some ({ e with z := 0 }, ex + ey) else acc
private theorem snap_fold_spec (ip0 : Point64) (cands : List (Point64 × Bool))
    (acc : Option (Point64 × Int)) :
    match cands.foldl (snapStep ip0) acc with
    | none => True
    | some (e, _) =>
      (match acc with | some (e0, _) => e = e0 | none => False) ∨
      ((e.x - ip0.x).natAbs ≤ 1 ∧ (e.y - ip0.y).natAbs ≤ 1) := by
  induction cands generalizing acc with
  | nil => cases acc with | none => trivial | some _ => exact Or.inl rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]; rcases hd with ⟨e, onOther⟩
    let ex : Int := (e.x - ip0.x).natAbs; let ey : Int := (e.y - ip0.y).natAbs
    let bestD : Int := match acc with | none => 3 | some (_, d) => d
    have hhead : snapStep ip0 acc (e, onOther) =
      (if (ex ≤ 1 && ey ≤ 1 && ex + ey < bestD && onOther) = true then
        some ({ e with z := 0 }, ex + ey) else acc) := rfl
    rw [hhead]
    by_cases hcond : (ex ≤ 1 && ey ≤ 1 && ex + ey < bestD && onOther) = true
    · rw [ite_eq_left hcond]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hsub := ih (some ({ e with z := 0 }, ex + ey))
      cases hfl : List.foldl (snapStep ip0) (some ({ e with z := 0 }, ex + ey)) tl with
      | none => trivial
      | some res =>
        rw [hfl] at hsub; rcases res with ⟨e', _⟩; dsimp only at hsub ⊢
        exact hsub.elim (fun heq => by
          rw [heq]; exact Or.inr ⟨Int.ofNat_le.mp hcond.1.1.1, Int.ofNat_le.mp hcond.1.1.2⟩) Or.inr
    · rw [ite_eq_right hcond]; have hsub := ih acc
      cases hfl : List.foldl (snapStep ip0) acc tl with
      | none => trivial
      | some _ => rw [hfl] at hsub; exact hsub
private theorem foldl_push_size_le {α : Type} (xs : List Nat) (acc : Array α)
    (f : Array α → Nat → Array α) (hf : ∀ a i, (f a i).size ≤ a.size + 1) :
    (xs.foldl f acc).size ≤ acc.size + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h2 := Nat.add_le_add_right (hf acc x) tl.length
    rw [Nat.add_right_comm] at h2; exact Nat.le_trans (ih (f acc x)) h2
private theorem exactWithSnap_eq_or_near (s1a s1b s2a s2b : Point64) :
    getLineIntersectPtExactWithSnap s1a s1b s2a s2b = getLineIntersectPtExact s1a s1b s2a s2b ∨
    ∃ ip ip0, getLineIntersectPtExactWithSnap s1a s1b s2a s2b = some ip ∧
      getLineIntersectPtExact s1a s1b s2a s2b = some ip0 ∧
      (ip.x - ip0.x).natAbs ≤ 1 ∧ (ip.y - ip0.y).natAbs ≤ 1 := by
  let P := fun (ws ex : Option Point64) => ws = ex ∨ ∃ ip ip0, ws = some ip ∧ ex = some ip0 ∧
    (ip.x - ip0.x).natAbs ≤ 1 ∧ (ip.y - ip0.y).natAbs ≤ 1
  change P (getLineIntersectPtExactWithSnap s1a s1b s2a s2b)
           (getLineIntersectPtExact s1a s1b s2a s2b)
  unfold getLineIntersectPtExactWithSnap getLineIntersectPtExact
  rcases canonicalizeSeg s1a s1b with ⟨ln1a, ln1b⟩
  rcases canonicalizeSeg s2a s2b with ⟨ln2a, ln2b⟩; dsimp only
  by_cases hdet : ((ln1b.y - ln1a.y) * (ln2b.x - ln2a.x) -
      (ln2b.y - ln2a.y) * (ln1b.x - ln1a.x) == 0) = true
  · rw [ite_eq_left hdet, ite_eq_left hdet]; exact Or.inl rfl
  · rw [ite_eq_right hdet, ite_eq_right hdet]
    let t : Rat := (((ln1a.x - ln2a.x) * (ln2b.y - ln2a.y) -
        (ln1a.y - ln2a.y) * (ln2b.x - ln2a.x) : Int) : Rat) /
      (((ln1b.y - ln1a.y) * (ln2b.x - ln2a.x) - (ln2b.y - ln2a.y) * (ln1b.x - ln1a.x) : Int) : Rat)
    by_cases ht0 : t ≤ 0
    · rw [ite_eq_left ht0, ite_eq_left ht0]; exact Or.inl rfl
    · rw [ite_eq_right ht0, ite_eq_right ht0]
      by_cases ht1 : t ≥ 1
      · rw [ite_eq_left ht1, ite_eq_left ht1]; exact Or.inl rfl
      · rw [ite_eq_right ht1, ite_eq_right ht1]
        let ip0 : Point64 :=
          { x := roundEvenRat ((ln1a.x : Rat) + t * ((ln1b.x - ln1a.x : Int) : Rat)),
            y := roundEvenRat ((ln1a.y : Rat) + t * ((ln1b.y - ln1a.y : Int) : Rat)), z := 0 }
        let cands :=
          [ (ln1a, perpDistLeHalfQ ln1a ln2a ln2b), (ln1b, perpDistLeHalfQ ln1b ln2a ln2b),
            (ln2a, perpDistLeHalfQ ln2a ln1a ln1b), (ln2b, perpDistLeHalfQ ln2b ln1a ln1b) ]
        by_cases hlen :
            (decide (distSqrInt ln1a ln1b ≥ 64) && decide (distSqrInt ln2a ln2b ≥ 64)) = true
        · rw [ite_eq_left hlen]; have hsp := snap_fold_spec ip0 cands none
          change P (match cands.foldl (snapStep ip0) none with
            | some (e, _) => some e | none => some ip0) (some ip0)
          cases hfl : cands.foldl (snapStep ip0) none with
          | none => exact Or.inl rfl
          | some p =>
            rcases p with ⟨pe, _⟩; rw [hfl] at hsp
            exact hsp.elim False.elim (fun ⟨hx1, hy1⟩ => Or.inr ⟨pe, ip0, rfl, rfl, hx1, hy1⟩)
        · rw [ite_eq_right hlen]; exact Or.inl rfl

public section

/-! ## 1. 128-bit multiplication and exact signed cross-product predicates -/

theorem multiplyUInt64_exact (a b : UInt64) :
    (multiplyUInt64 a b).hi.toNat * 2^64 + (multiplyUInt64 a b).lo.toNat = a.toNat * b.toNat := by
  unfold multiplyUInt64
  have hMod : ∀ x : UInt64, (x &&& (0xFFFFFFFF : UInt64)).toNat = x.toNat % 2^32 := fun x => by
    rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2^32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have hModLt : ∀ x : UInt64, (x &&& (0xFFFFFFFF : UInt64)).toNat < 2^32 := fun x => by
    rw [hMod]; exact Nat.mod_lt _ (by decide)
  have hSh : ∀ x : UInt64, (x >>> (32 : UInt64)).toNat = x.toNat / 2^32 := fun x => by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hShLt : ∀ x : UInt64, (x >>> (32 : UInt64)).toNat < 2^32 := fun x => by
    rw [hSh]; exact Nat.div_lt_of_lt_mul x.toNat_lt_size
  have hOr : ∀ u v : UInt64, u.toNat < 2^32 → v.toNat < 2^32 →
      ((u <<< (32 : UInt64)) ||| v).toNat = u.toNat * 2^32 + v.toNat := fun u v hu hv => by
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 by decide,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
        rw [show (2^64 : Nat) = 2^32 * 2^32 by decide]
        exact Nat.mul_lt_mul_of_pos_right hu (by decide))]
    exact nat_mul_pow32_or_eq_add u.toNat v.toNat hv
  dsimp only; let x1 : UInt64 := (a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))
  let x2 : UInt64 := (a >>> (32 : UInt64)) * (b &&& (0xFFFFFFFF : UInt64)) + (x1 >>> (32 : UInt64))
  let x3 : UInt64 :=
    (a &&& (0xFFFFFFFF : UInt64)) * (b >>> (32 : UInt64)) + (x2 &&& (0xFFFFFFFF : UInt64))
  have z32 : 0 < 2^32 := by decide
  have ⟨hx1_lt, _, _, _⟩ := mul32_bounds (hModLt a) (hModLt b) z32 z32
  have hx1 : x1.toNat = (a.toNat % 2^32) * (b.toNat % 2^32) := by
    show ((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))).toNat = _
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hx1_lt, hMod, hMod]
  have ⟨hx2, _⟩ := u64_mul_add_exact (hShLt a) (hModLt b) (hShLt x1)
  have ⟨hx3, _⟩ := u64_mul_add_exact (hModLt a) (hShLt b) (hModLt x2)
  have ⟨_, _, _, hhi_lt⟩ := mul32_bounds (hShLt a) (hShLt b) (hShLt x2) (hShLt x3)
  have ⟨hhi0_val, _⟩ := u64_mul_add_exact (hShLt a) (hShLt b) (hShLt x2)
  have hhi_val : ((a >>> (32 : UInt64)) * (b >>> (32 : UInt64)) + (x2 >>> (32 : UInt64)) +
      (x3 >>> (32 : UInt64))).toNat = (a.toNat / 2^32) * (b.toNat / 2^32) +
      (x2.toNat / 2^32) + (x3.toNat / 2^32) := by
    rw [UInt64.toNat_add, hhi0_val, Nat.mod_eq_of_lt hhi_lt, hSh a, hSh b, hSh x2, hSh x3]
  rw [hSh a, hMod b, hSh x1, hx1] at hx2; rw [hMod a, hSh b, hMod x2, hx2] at hx3
  have hlo_val : (((x3 &&& (0xFFFFFFFF : UInt64)) <<< (32 : UInt64)) |||
      (x1 &&& (0xFFFFFFFF : UInt64))).toNat = (x3.toNat % 2^32) * 2^32 + (x1.toNat % 2^32) := by
    rw [hOr _ _ (hModLt x3) (hModLt x1), hMod x3, hMod x1]
  change ((a >>> (32 : UInt64)) * (b >>> (32 : UInt64)) + (x2 >>> (32 : UInt64)) +
    (x3 >>> (32 : UInt64))).toNat * 2^64 + (((x3 &&& (0xFFFFFFFF : UInt64)) <<< (32 : UInt64)) |||
    (x1 &&& (0xFFFFFFFF : UInt64))).toNat = a.toNat * b.toNat
  rw [hhi_val, hlo_val, hx3, hx2, hx1, show (2^64 : Nat) = 2^32 * 2^32 by decide]
  conv => rhs; rw [show a.toNat = (a.toNat / 2^32) * 2^32 + a.toNat % 2^32 by
      rw [Nat.mul_comm, Nat.div_add_mod],
    show b.toNat = (b.toNat / 2^32) * 2^32 + b.toNat % 2^32 by rw [Nat.mul_comm, Nat.div_add_mod]]
  exact mul64_schoolbook (a.toNat / 2^32) (a.toNat % 2^32) (b.toNat / 2^32) (b.toNat % 2^32) (2^32)

theorem productsAreEqualFallback_iff {a b c d : Int}
    (ha : a.natAbs < 2^64) (hb : b.natAbs < 2^64)
    (hc : c.natAbs < 2^64) (hd : d.natAbs < 2^64) :
    productsAreEqualFallback a b c d = true ↔ a * b = c * d := by
  unfold productsAreEqualFallback
  rw [Bool.and_eq_true, uint128_eq_iff, beq_iff_eq, multiplyUInt64_exact, multiplyUInt64_exact,
    absUInt64_toNat ha, absUInt64_toNat hb, absUInt64_toNat hc, absUInt64_toNat hd,
    triSign_mul, triSign_mul, ← Int.natAbs_mul, ← Int.natAbs_mul]
  exact ⟨fun ⟨habs, hsgn⟩ => int_eq_of_sign_natAbs hsgn habs, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩

theorem crossProductSign64_exact (pt1 pt2 pt3 : Point64) :
    crossProductSign64 pt1 pt2 pt3 = triSign (cross2 pt1 pt2 pt3) := by
  unfold crossProductSign64 cross2 triSign; dsimp only
  let ab := (pt2.x - pt1.x) * (pt3.y - pt2.y); let cd := (pt2.y - pt1.y) * (pt3.x - pt2.x)
  change (if ab > cd then 1 else if ab < cd then -1 else 0) =
    (if ab - cd > 0 then 1 else if ab - cd < 0 then -1 else 0)
  have hgt : (ab > cd) ↔ (ab - cd > 0) := Int.sub_pos.symm
  have hlt : (ab < cd) ↔ (ab - cd < 0) := ⟨i_sub_neg, fun h => by
    have hp := Int.neg_pos_of_neg h; rw [Int.neg_sub] at hp; exact Int.sub_pos.mp hp⟩
  by_cases h1 : ab > cd
  · rw [ite_eq_left h1, ite_eq_left (hgt.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hgt.mpr h))]
    by_cases h2 : ab < cd
    · rw [ite_eq_left h2, ite_eq_left (hlt.mp h2)]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hlt.mpr h))]

theorem crossProductSign64Fallback_eq (pt1 pt2 pt3 : Point64)
    (h1 : ValidPoint pt1) (h2 : ValidPoint pt2) (h3 : ValidPoint pt3) :
    crossProductSign64Fallback pt1 pt2 pt3 = crossProductSign64 pt1 pt2 pt3 := by
  rw [crossProductSign64_exact]; unfold crossProductSign64Fallback cross2; dsimp only
  rw [triSign_mul, triSign_mul, u128_lex_cmp, multiplyUInt64_exact, multiplyUInt64_exact,
    absUInt64_toNat (validCoord_diff_bound h2.1 h1.1),
    absUInt64_toNat (validCoord_diff_bound h3.2 h2.2),
    absUInt64_toNat (validCoord_diff_bound h2.2 h1.2),
    absUInt64_toNat (validCoord_diff_bound h3.1 h2.1), ← Int.natAbs_mul, ← Int.natAbs_mul]
  exact fallback_sign_natAbs_eq _ _

theorem isCollinear64_iff (p1 p2 p3 : Point64) :
    isCollinear64 p1 p2 p3 = true ↔ cross2 p1 p2 p3 = 0 := by
  unfold isCollinear64 productsAreEqual cross2; rw [beq_iff_eq]
  exact ⟨fun h => by rw [h, Int.sub_self], i_eq_of_sub_eq_zero⟩

theorem cross2_swap23 (p1 p2 p3 : Point64) : cross2 p1 p3 p2 = -cross2 p1 p2 p3 := by
  rw [cross2_eq_det, cross2_eq_det, Int.neg_sub,
    Int.mul_comm (p2.y - p1.y), Int.mul_comm (p2.x - p1.x)]

/-! ## 2. Exact rational SegmentsIntersect correctness & original bug counterexample -/

/-- `segmentsIntersect` holds iff the segments are non-parallel and intersect over `ℚ`. -/
theorem segmentsIntersect_iff_exact (a b c d : Point64) (inclusive : Bool) :
    segmentsIntersect a b c d inclusive = true ↔ SegsIntersectSpecQ a b c d inclusive := by
  unfold segmentsIntersect SegsIntersectSpecQ
  rw [crossProductSign64_exact, crossProductSign64_exact,
      crossProductSign64_exact, crossProductSign64_exact]
  dsimp only; let det := (b.y - a.y) * (d.x - c.x) - (d.y - c.y) * (b.x - a.x)
  let α := cross2 a b c; let β := cross2 a b d; let γ := cross2 c d a; let δ := cross2 c d b
  have hba : α - β = det := cross2_sub_eq_det a b c d
  have hdg : (-γ) - (-δ) = det := by
    have hneg : (-γ) - (-δ) = -(γ - δ) := by
      rw [Int.sub_eq_add_neg, Int.neg_neg, Int.neg_sub, Int.add_comm, ← Int.sub_eq_add_neg]
    rw [hneg, cross2_sub_eq_det c d a b, Int.neg_sub]
  have hspec : ∀ (R : Int → Int → Prop),
      (det ≠ 0 ∧ ∃ n1 n2,
        a.x * det + n1 * (b.x - a.x) = c.x * det + n2 * (d.x - c.x) ∧
        a.y * det + n1 * (b.y - a.y) = c.y * det + n2 * (d.y - c.y) ∧ R n1 n2) ↔
      (det ≠ 0 ∧ R (-γ) α) := fun R =>
    ⟨fun ⟨hd, _, _, hx, hy, hr⟩ =>
       let ⟨e1, e2⟩ := cramer_int_unique hd hx hy; ⟨hd, by rw [e1, e2] at hr; exact hr⟩,
     fun ⟨hd, hr⟩ => ⟨hd, -γ, α, cramer_x a b c d, cramer_y a b c d, hr⟩⟩
  cases inclusive
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hspec (fun n1 n2 => (det > 0 ∧ 0 < n1 ∧ n1 < det ∧ 0 < n2 ∧ n2 < det) ∨
      (det < 0 ∧ det < n1 ∧ n1 < 0 ∧ det < n2 ∧ n2 < 0)), det_sign_combine,
      ← hdg, ← triSign_strict_iff (-γ) (-δ), triSign_neg, triSign_neg, Int.neg_mul_neg]
    rw [show (((-γ - -δ > 0 ∧ 0 < α ∧ α < -γ - -δ) ∨ (-γ - -δ < 0 ∧ -γ - -δ < α ∧ α < 0))) ↔
        (triSign α * triSign β < 0) by rw [hdg, ← hba, triSign_strict_iff]]
    by_cases hge : triSign α * triSign β ≥ 0
    · rw [ite_eq_left hge]; exact ⟨fun h => absurd h Bool.false_ne_true,
        fun ⟨_, h2⟩ => absurd h2 (Int.not_lt.mpr hge)⟩
    · rw [ite_eq_right hge, decide_eq_true_eq]
      exact ⟨fun h1 => ⟨h1, Int.not_le.mp hge⟩, fun ⟨h1, _⟩ => h1⟩
  · simp only [↓reduceIte]
    rw [hspec (fun n1 n2 => (det > 0 ∧ 0 ≤ n1 ∧ n1 ≤ det ∧ 0 ≤ n2 ∧ n2 ≤ det) ∨
      (det < 0 ∧ det ≤ n1 ∧ n1 ≤ 0 ∧ det ≤ n2 ∧ n2 ≤ 0)), det_sign_combine,
      ← hdg, ← triSign_range_iff (-γ) (-δ), triSign_neg, triSign_neg, Int.neg_mul_neg]
    rw [show (((-γ - -δ > 0 ∧ 0 ≤ α ∧ α ≤ -γ - -δ) ∨ (-γ - -δ < 0 ∧ -γ - -δ ≤ α ∧ α ≤ 0))) ↔
        ((triSign α ≠ 0 ∨ triSign β ≠ 0) ∧ triSign α * triSign β ≤ 0) by
      rw [hdg, ← hba, triSign_range_iff]]
    have hneg0 : ∀ z : Int, (-z ≠ 0) ↔ (z ≠ 0) := fun z =>
      ⟨fun e h0 => e (by rw [h0]; rfl), fun e h0 => e (i_neg_eq_zero h0)⟩
    rw [hneg0, hneg0]
    by_cases hif :
        ((triSign α == 0 && triSign β == 0) || decide (triSign α * triSign β > 0)) = true
    · rw [ite_eq_left hif]; refine ⟨fun h => absurd h Bool.false_ne_true, fun ⟨_, hc2⟩ => ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hif
      exact hif.elim (fun ⟨a0, b0⟩ => hc2.1.elim (absurd a0) (absurd b0))
        (fun hg => absurd hc2.2 (Int.not_le.mpr hg))
    · rw [ite_eq_right hif]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne, decide_eq_true_eq]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hif
      have hc2 : (triSign α ≠ 0 ∨ triSign β ≠ 0) ∧ triSign α * triSign β ≤ 0 :=
        ⟨if hα : triSign α = 0 then
           if hβ : triSign β = 0 then absurd (Or.inl ⟨hα, hβ⟩) hif else Or.inr hβ
         else Or.inl hα, Int.not_lt.mp (fun g => hif (Or.inr g))⟩
      exact ⟨fun h1 => ⟨h1, hc2⟩, fun ⟨h1, _⟩ => h1⟩

/-- Counterexample proving original C++ & C# `SegmentsIntersect(..., true)` was unsound. -/
theorem segmentsIntersectBuggyOrig_unsound :
    let a : Point64 := ⟨0, 0, 0⟩; let b : Point64 := ⟨10, 0, 0⟩
    let c : Point64 := ⟨0, 5, 0⟩; let d : Point64 := ⟨0, 10, 0⟩
    segmentsIntersectBuggyOrig a b c d = true ∧
    segmentsIntersect a b c d true = false ∧
    ¬ SegsIntersectSpecQ a b c d true := by
  refine ⟨by decide, by decide, ?_⟩; rw [← segmentsIntersect_iff_exact]; decide

/-! ## 3. Nearest-integer rounding and GetLineIntersectPt correctness (Fix C3 / #1084, #1095) -/

/-- `roundRat q` is within `1/2` of `q` in exact rational arithmetic. -/
theorem roundRat_error_le_half (q : Rat) :
    -((1 : Rat) / 2) ≤ (roundRat q : Rat) - q ∧ (roundRat q : Rat) - q ≤ (1 : Rat) / 2 := by
  rw [int_sub_rat_err_le_half_iff]; unfold roundRat; let d : Int := q.den
  have h2d : 0 < 2 * d := Int.mul_pos (by decide) (Int.natCast_pos.mpr q.den_pos)
  have hdiv : ∀ x : Int, 2 * x - d ≤ (2 * d) * ((2 * x + d) / (2 * d)) ∧
      (2 * d) * ((2 * x + d) / (2 * d)) ≤ 2 * x + d := fun x => by
    let m := 2 * x + d; have hdm := Int.mul_ediv_add_emod m (2 * d)
    have hhi := Int.add_le_add_left (Int.emod_nonneg m (Int.ne_of_gt h2d)) ((2 * d) * (m / (2 * d)))
    rw [Int.add_zero, hdm] at hhi
    have hlo0 := Int.add_le_add_left (Int.le_of_lt (Int.emod_lt_of_pos m h2d))
      ((2 * d) * (m / (2 * d)))
    rw [hdm] at hlo0; have hlo := Int.sub_le_sub_right hlo0 (2 * d); rw [Int.add_sub_cancel] at hlo
    have hsub : m - 2 * d = 2 * x - d := by
      dsimp only [m]; rw [Int.two_mul d, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc (2 * x) d,
        ← Int.add_assoc d (-d) (-d), Int.add_right_neg, Int.zero_add, ← Int.sub_eq_add_neg]
    rw [hsub] at hlo; exact ⟨hlo, hhi⟩
  by_cases hn : q.num ≥ 0
  · rw [ite_eq_left hn]; exact hdiv q.num
  · rw [ite_eq_right hn]; have ⟨hlo, hhi⟩ := hdiv (-q.num)
    have h1 := Int.neg_le_neg hhi; have h2 := Int.neg_le_neg hlo
    rw [Int.mul_neg, Int.neg_add, Int.neg_neg, ← Int.sub_eq_add_neg] at h1
    have he2 : -(2 * (-q.num) - d) = 2 * q.num + d := by
      rw [Int.mul_neg, Int.neg_sub, Int.sub_neg, Int.add_comm]
    rw [he2] at h2; rw [Int.mul_neg]; exact ⟨by rwa [← Int.mul_neg 2 q.num] at h1, h2⟩

/-- `roundRat` preserves integer bounds `[lo, hi]`. -/
theorem roundRat_mono_bounds {lo hi : Int} {q : Rat} (hlo : (lo : Rat) ≤ q) (hhi : q ≤ (hi : Rat)) :
    lo ≤ roundRat q ∧ roundRat q ≤ hi :=
  int_mono_bounds_of_err_le_half (roundRat_error_le_half q) hlo hhi

/-- Complete specification of `getLineIntersectPt64` (exact `ℚ` intersection + axis pinning). -/
theorem getLineIntersectPt64_spec (ln1a ln1b ln2a ln2b : Point64) :
    let dx1 := ln1b.x - ln1a.x; let dy1 := ln1b.y - ln1a.y
    let dx2 := ln2b.x - ln2a.x; let dy2 := ln2b.y - ln2a.y; let det := dy1 * dx2 - dy2 * dx1
    match getLineIntersectPt64 ln1a ln1b ln2a ln2b with
    | none => det = 0
    | some ip =>
      det ≠ 0 ∧
      let num := (ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2
      let tRaw : Rat := (num : Rat) / (det : Rat)
      let tClamp : Rat := if tRaw ≤ 0 then 0 else if tRaw ≥ 1 then 1 else tRaw
      let px : Rat := (ln1a.x : Rat) + tClamp * (dx1 : Rat)
      let py : Rat := (ln1a.y : Rat) + tClamp * (dy1 : Rat)
      (-((1 : Rat) / 2) ≤ (ip.x : Rat) - px ∧ (ip.x : Rat) - px ≤ (1 : Rat) / 2) ∧
      (-((1 : Rat) / 2) ≤ (ip.y : Rat) - py ∧ (ip.y : Rat) - py ≤ (1 : Rat) / 2) ∧
      (min ln1a.x ln1b.x ≤ ip.x ∧ ip.x ≤ max ln1a.x ln1b.x) ∧
      (min ln1a.y ln1b.y ≤ ip.y ∧ ip.y ≤ max ln1a.y ln1b.y) ∧
      (0 < tRaw ∧ tRaw < 1 ∧ ln2a.x = ln2b.x → ip.x = ln2a.x) ∧
      (0 < tRaw ∧ tRaw < 1 ∧ ln2a.y = ln2b.y → ip.y = ln2a.y) := by
  unfold getLineIntersectPt64; dsimp only; let dx1 := ln1b.x - ln1a.x; let dy1 := ln1b.y - ln1a.y
  let dx2 := ln2b.x - ln2a.x; let dy2 := ln2b.y - ln2a.y; let det := dy1 * dx2 - dy2 * dx1
  by_cases hdet : det = 0
  · rw [ite_eq_left (beq_iff_eq.mpr hdet)]; exact hdet
  · rw [ite_eq_right (fun h => hdet (beq_iff_eq.mp h))]
    let num := (ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2
    let tRaw : Rat := (num : Rat) / (det : Rat)
    have ht_eq : (((ln1a.x - ln2a.x) * (ln2b.y - ln2a.y) -
        (ln1a.y - ln2a.y) * (ln2b.x - ln2a.x) : Int) : Rat) /
      (((ln1b.y - ln1a.y) * (ln2b.x - ln2a.x) -
        (ln2b.y - ln2a.y) * (ln1b.x - ln1a.x) : Int) : Rat) = tRaw := rfl
    by_cases ht0 : tRaw ≤ 0
    · rw [ht_eq, ite_eq_left ht0]; dsimp only; rw [ite_eq_left ht0]
      exact ⟨hdet, by rw [rat_clamp0_err]; exact rat_half_bounds_zero,
        by rw [rat_clamp0_err]; exact rat_half_bounds_zero, ⟨i_min_le_l _ _, i_le_max_l _ _⟩,
        ⟨i_min_le_l _ _, i_le_max_l _ _⟩, fun ⟨p, _, _⟩ => absurd p (Rat.not_lt.mpr ht0),
        fun ⟨p, _, _⟩ => absurd p (Rat.not_lt.mpr ht0)⟩
    · rw [ht_eq, ite_eq_right ht0]
      by_cases ht1 : tRaw ≥ 1
      · rw [ite_eq_left ht1]; dsimp only; rw [ite_eq_right ht0, ite_eq_left ht1]
        exact ⟨hdet, by rw [rat_clamp1_err]; exact rat_half_bounds_zero,
          by rw [rat_clamp1_err]; exact rat_half_bounds_zero, ⟨i_min_le_r _ _, i_le_max_r _ _⟩,
          ⟨i_min_le_r _ _, i_le_max_r _ _⟩, fun ⟨_, l, _⟩ => absurd l (Rat.not_lt.mpr ht1),
          fun ⟨_, l, _⟩ => absurd l (Rat.not_lt.mpr ht1)⟩
      · rw [ite_eq_right ht1]; dsimp only; rw [ite_eq_right ht0, ite_eq_right ht1]
        have ht_ge0 := Rat.le_of_lt (Rat.not_le.mp ht0)
        have ht_le1 := Rat.le_of_lt (Rat.not_le.mp ht1)
        have hAxis : ∀ (a1 b1 a2 b2 : Int),
            (a2 = b2 → (a1 : Rat) + tRaw * ((b1 - a1 : Int) : Rat) = (a2 : Rat)) →
            (let iv := if a2 == b2 then a2 else a1 + roundRat (tRaw * ((b1 - a1 : Int) : Rat))
             let pv := (a1 : Rat) + tRaw * ((b1 - a1 : Int) : Rat)
             (-((1 : Rat) / 2) ≤ (iv : Rat) - pv ∧ (iv : Rat) - pv ≤ (1 : Rat) / 2) ∧
             (min a1 b1 ≤ iv ∧ iv ≤ max a1 b1)) := fun a1 b1 a2 b2 hPin => by
          dsimp only; by_cases he : a2 = b2
          · rw [ite_eq_left (beq_iff_eq.mpr he)]
            have hEq := hPin he; have hb := line_interp_box ht_ge0 ht_le1 a1 b1; rw [hEq] at hb
            exact ⟨by rw [hEq, Rat.sub_self]; exact rat_half_bounds_zero,
              (rat_le_iff_int _ _).mp hb.1, (rat_le_iff_int _ _).mp hb.2⟩
          · rw [ite_eq_right (fun h => he (beq_iff_eq.mp h))]
            have hb0 := line_interp_box ht_ge0 ht_le1 0 (b1 - a1)
            rw [Int.sub_zero, show ((0 : Int) : Rat) = 0 from rfl, Rat.zero_add] at hb0
            have ⟨hr1, hr2⟩ := roundRat_mono_bounds hb0.1 hb0.2
            have ⟨hm1, hm2⟩ := i_min_max_add_sub a1 b1
            exact ⟨by rw [Rat.intCast_add, rat_sub_eq_add_sub]; exact roundRat_error_le_half _,
              by rw [hm1]; exact Int.add_le_add_left hr1 _,
              by rw [hm2]; exact Int.add_le_add_left hr2 _⟩
        have hx := hAxis ln1a.x ln1b.x ln2a.x ln2b.x (fun hv => by
          have h := lineIntersect_vert_eq hdet hv; dsimp only at h; rwa [ht_eq] at h)
        have hy := hAxis ln1a.y ln1b.y ln2a.y ln2b.y (fun hh => by
          have h := lineIntersect_horz_eq hdet hh; dsimp only at h; rwa [ht_eq] at h)
        exact ⟨hdet, hx.1, hy.1, hx.2, hy.2,
          fun ⟨_, _, hv⟩ => ite_eq_left (beq_iff_eq.mpr hv),
          fun ⟨_, _, hh⟩ => ite_eq_left (beq_iff_eq.mpr hh)⟩

/-- Concrete verification on Issue #1095's diagonal edge vs vertical rect boundary. -/
theorem issue1095_exact_boundary_pin :
    let e1a : Point64 := ⟨8821540, -379573701, 0⟩; let e1b : Point64 := ⟨54494616, -398026821, 0⟩
    let rRightA : Point64 := ⟨24669914, -390330085, 0⟩
    let rRightB : Point64 := ⟨24669914, -385330085, 0⟩
    (getLineIntersectPt64 e1a e1b rRightA rRightB).map (·.x) = some 24669914 := by
  dsimp only
  let e1a : Point64 := ⟨8821540, -379573701, 0⟩; let e1b : Point64 := ⟨54494616, -398026821, 0⟩
  let rA : Point64 := ⟨24669914, -390330085, 0⟩; let rB : Point64 := ⟨24669914, -385330085, 0⟩
  have hdet_ne : (e1b.y - e1a.y) * (rB.x - rA.x) - (rB.y - rA.y) * (e1b.x - e1a.x) ≠ 0 := by decide
  have hspec := getLineIntersectPt64_spec e1a e1b rA rB
  cases hgi : getLineIntersectPt64 e1a e1b rA rB with
  | none => rw [hgi] at hspec; exact absurd hspec hdet_ne
  | some ip =>
    rw [hgi] at hspec; rcases hspec with ⟨_, _, _, _, _, hv, _⟩
    simp only [Option.map_some, Option.some.injEq]
    let num := (e1a.x - rA.x) * (rB.y - rA.y) - (e1a.y - rA.y) * (rB.x - rA.x)
    let det := (e1b.y - e1a.y) * (rB.x - rA.x) - (rB.y - rA.y) * (e1b.x - e1a.x)
    have hpos := rat_neg_div_neg num det hdet_ne
    refine hv ⟨by rw [hpos]; exact rat_div_pos (by decide) (by decide), ?_, rfl⟩
    rw [hpos]; apply Rat.not_le.mp; intro hle
    have h1 := rat_add_div_int 1 0 1 (by decide)
    rw [rat_0_div.symm, Rat.add_zero, Int.mul_one, Int.add_zero] at h1
    rw [show (1 : Rat) = _ from h1, rat_div_le_div_iff (by decide) (by decide)] at hle
    exact absurd hle (by decide)

/-! ## 4. Unrolled Area == Mathematical Shoelace Formula -/

theorem area2Unrolled_eq_area2Spec (path : Path64) :
    area2Unrolled path = area2Spec path := by
  unfold area2Unrolled area2Spec
  by_cases hn : path.size < 3
  · rw [ite_eq_left hn, ite_eq_left hn]
  · rw [ite_eq_right hn, ite_eq_right hn]
    have hn3 : 3 ≤ path.size := Nat.not_lt.mp hn
    have hpairs : 2 * (path.size / 2) ≤ path.size := Nat.mul_div_le path.size 2
    have hpairs_pos : path.size / 2 ≠ 0 := Nat.ne_of_gt
      ((Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_trans (by decide) hn3))
    have haux := area2UnrolledAux_inv path (path.size / 2) hn3 hpairs
      (path.size / 2) 0 (path.size - 1) (Nat.le_refl _) (by simp)
    simp only [Nat.sub_self, Nat.mul_zero, hpairs_pos, ↓reduceIte] at haux
    rw [show area2Prefix path 0 = 0 from rfl, Int.sub_zero, Int.zero_add] at haux
    dsimp only; rw [haux]
    change (if (path.size % 2 == 1) = true then _ else _) = area2Prefix path path.size
    by_cases hodd : path.size % 2 = 1
    · rw [ite_eq_left (beq_iff_eq.mpr hodd)]
      have hn_eq : path.size = 2 * (path.size / 2) + 1 := by
        have hdm := (Nat.div_add_mod path.size 2).symm; rwa [hodd] at hdm
      conv => rhs; arg 2; rw [hn_eq]
      rw [area2Prefix_succ,
        prev_idx_mod (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hpairs_pos)) hpairs]
      have hlast : path.size - 1 = 2 * (path.size / 2) := by
        conv => lhs; arg 1; rw [hn_eq]
        exact Nat.add_sub_cancel _ 1
      rw [hlast]
    · rw [ite_eq_right (fun h => hodd (beq_iff_eq.mp h))]
      have hmod0 : path.size % 2 = 0 := by
        have hlt : path.size % 2 < 2 := Nat.mod_lt _ (by decide)
        cases hm : path.size % 2 with
        | zero => rfl
        | succ k => cases k with
          | zero => exact absurd hm hodd
          | succ _ => rw [hm] at hlt; exact absurd (Nat.lt_of_succ_lt_succ
              (Nat.lt_of_succ_lt_succ hlt)) (Nat.not_lt_zero _)
      have hdm := Nat.div_add_mod path.size 2; rw [hmod0, Nat.add_zero] at hdm; rw [hdm]

/-- Full equivalence between Clipper2's unrolled `Area` and the standard shoelace formula. -/
theorem area2Unrolled_eq_shoelace2 (path : Path64) :
    area2Unrolled path = shoelace2 path := by
  rw [area2Unrolled_eq_area2Spec]; unfold area2Spec shoelace2
  by_cases hn : path.size < 3
  · rw [ite_eq_left hn, ite_eq_left hn]
  · rw [ite_eq_right hn, ite_eq_right hn]
    have hn1 : 1 ≤ path.size := Nat.le_trans (by decide) (Nat.not_lt.mp hn)
    have hdiff := area2Prefix_sub_shoelace path hn1 path.size (Nat.le_refl _)
    rw [ite_eq_right (Nat.ne_of_gt hn1), Int.sub_self] at hdiff; exact i_eq_of_sub_eq_zero hdiff

/-! ## 5. Bounds & ScalePaths safety (Fix C4) -/

theorem getBoundsPath_contains (path : Path64) (r : Rect64) (hr : getBoundsPath path = some r)
    (i : Nat) (hi : i < path.size) :
    r.left ≤ path[i].x ∧ path[i].x ≤ r.right ∧ r.top ≤ path[i].y ∧ path[i].y ≤ r.bottom := by
  unfold getBoundsPath at hr; have hne : path.size ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hi)
  simp only [hne, ↓reduceDIte, Option.some.injEq] at hr; rw [← hr]
  let step := fun (a : Rect64) (q : Point64) =>
    ({ left := min a.left q.x, top := min a.top q.y,
       right := max a.right q.x, bottom := max a.bottom q.y } : Rect64)
  have hmono : ∀ (xs : List Point64) (acc : Rect64),
      (xs.foldl step acc).left ≤ acc.left ∧ acc.right ≤ (xs.foldl step acc).right ∧
      (xs.foldl step acc).top ≤ acc.top ∧ acc.bottom ≤ (xs.foldl step acc).bottom := by
    intro xs; induction xs with
    | nil => intro acc; exact ⟨Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _⟩
    | cons x xs' ihx =>
      intro acc; simp only [List.foldl_cons]; have h := ihx (step acc x)
      exact ⟨Int.le_trans h.1 (i_min_le_l _ _), Int.le_trans (i_le_max_l _ _) h.2.1,
             Int.le_trans h.2.2.1 (i_min_le_l _ _), Int.le_trans (i_le_max_l _ _) h.2.2.2⟩
  have hfold : ∀ (l : List Point64) (init : Rect64) (p : Point64), p ∈ l →
      let res := l.foldl step init
      res.left ≤ p.x ∧ p.x ≤ res.right ∧ res.top ≤ p.y ∧ p.y ≤ res.bottom := by
    intro l; induction l with
    | nil => intro _ _ hp; cases hp
    | cons hd tl ih =>
      intro init p hp; simp only [List.foldl_cons]; rcases List.mem_cons.mp hp with rfl | hmem
      · have hm := hmono tl (step init p)
        exact ⟨Int.le_trans hm.1 (i_min_le_r _ _), Int.le_trans (i_le_max_r _ _) hm.2.1,
               Int.le_trans hm.2.2.1 (i_min_le_r _ _), Int.le_trans (i_le_max_r _ _) hm.2.2.2⟩
      · exact ih _ p hmem
  rw [← Array.foldl_toList]; exact hfold path.toList _ path[i] (Array.getElem_mem_toList hi)

theorem scaleBoundsInRange_sound (path : Path64) (sx sy : Rat)
    (hok : scaleBoundsInRange (getBoundsPath path) sx sy = true)
    (i : Nat) (hi : i < path.size) :
    (MIN_COORD : Rat) ≤ (path[i].x : Rat) * sx ∧ (path[i].x : Rat) * sx ≤ (MAX_COORD : Rat) ∧
    (MIN_COORD : Rat) ≤ (path[i].y : Rat) * sy ∧ (path[i].y : Rat) * sy ≤ (MAX_COORD : Rat) := by
  cases hr : getBoundsPath path with
  | none => unfold getBoundsPath at hr; simp [Nat.ne_of_gt (Nat.zero_lt_of_lt hi)] at hr
  | some b =>
    rw [hr] at hok; unfold scaleBoundsInRange at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have ⟨⟨⟨hxlo, hxhi⟩, hylo⟩, hyhi⟩ := hok
    have ⟨hbl, hbr, hbt, hbb⟩ := getBoundsPath_contains path b hr i hi
    have hlin : ∀ (lo v hi : Int) (s : Rat), lo ≤ v → v ≤ hi →
        min ((lo : Rat) * s) ((hi : Rat) * s) ≤ (v : Rat) * s ∧
        (v : Rat) * s ≤ max ((lo : Rat) * s) ((hi : Rat) * s) := fun lo v hi s h1 h2 => by
      have ⟨ml, mr, xl, xr⟩ := rat_min_max ((lo : Rat) * s) ((hi : Rat) * s)
      by_cases hs : (0 : Rat) ≤ s
      · exact ⟨Rat.le_trans ml (rat_mul_le_mul_of_nonneg_right (rat_intCast_le h1) hs),
               Rat.le_trans (rat_mul_le_mul_of_nonneg_right (rat_intCast_le h2) hs) xr⟩
      · have hsub := (Rat.lt_iff_sub_pos s 0).mp (Rat.not_le.mp hs)
        rw [Rat.sub_eq_add_neg, Rat.zero_add] at hsub; have hns := Rat.le_of_lt hsub
        have hflp : ∀ x y : Rat, x * (-s) ≤ y * (-s) → y * s ≤ x * s := fun x y h => by
          rw [Rat.mul_neg, Rat.mul_neg, Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg,
            Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg] at h
          exact (Rat.le_iff_sub_nonneg _ _).mpr h
        exact ⟨Rat.le_trans mr (hflp _ _ (rat_mul_le_mul_of_nonneg_right (rat_intCast_le h2) hns)),
               Rat.le_trans (hflp _ _ (rat_mul_le_mul_of_nonneg_right (rat_intCast_le h1) hns)) xl⟩
    have ⟨hx1, hx2⟩ := hlin b.left path[i].x b.right sx hbl hbr
    have ⟨hy1, hy2⟩ := hlin b.top path[i].y b.bottom sy hbt hbb
    exact ⟨Rat.le_trans hxlo hx1, Rat.le_trans hx2 hxhi,
           Rat.le_trans hylo hy1, Rat.le_trans hy2 hyhi⟩

/-- `inCoordRange pt = true` is equivalent to `ValidPoint pt`. -/
theorem inCoordRange_iff_validPoint (pt : Point64) :
    inCoordRange pt = true ↔ ValidPoint pt := by
  unfold inCoordRange ValidPoint ValidCoord; simp only [decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
         fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- Bounded coordinate subtraction safety (Fix C4): zero `int64_t` overflow across `±MAX_COORD`. -/
theorem inCoordRange_diff_no_int64_overflow (p1 p2 : Point64)
    (h1 : inCoordRange p1 = true) (h2 : inCoordRange p2 = true) :
    -(2^62 - 2 : Int) ≤ p2.x - p1.x ∧ p2.x - p1.x ≤ 2^62 - 2 ∧
    -(2^62 - 2 : Int) ≤ p2.y - p1.y ∧ p2.y - p1.y ≤ 2^62 - 2 ∧
    -(2^63 : Int) ≤ p2.x - p1.x ∧ p2.x - p1.x ≤ 2^63 - 1 ∧
    -(2^63 : Int) ≤ p2.y - p1.y ∧ p2.y - p1.y ≤ 2^63 - 1 := by
  have ⟨x1, y1⟩ := (inCoordRange_iff_validPoint p1).mp h1
  have ⟨x2, y2⟩ := (inCoordRange_iff_validPoint p2).mp h2
  have ⟨hxlo, hxhi⟩ := validCoord_diff_bounds x2 x1
  have ⟨hylo, hyhi⟩ := validCoord_diff_bounds y2 y1
  exact ⟨hxlo, hxhi, hylo, hyhi, Int.le_trans (by decide) hxlo, Int.le_trans hxhi (by decide),
    Int.le_trans (by decide) hylo, Int.le_trans hyhi (by decide)⟩

/-- 2-arg `CrossProduct(vec1, vec2)` matches 3-arg overload at the origin over `±MAX_COORD`. -/
theorem cross2Arg_eq_cross3Arg_origin (vec1 vec2 : Point64) :
    let origin : Point64 := ⟨0, 0, 0⟩
    cross2DblSpec vec1 vec2 = cross3DblSpec origin vec2 vec1 ∧
    cross2DblSpec vec1 vec2 = -cross3DblSpec origin vec1 vec2 ∧
    cross2DblSpec vec1 vec2 = ((vec1.y * vec2.x - vec2.y * vec1.x : Int) : Rat) := by
  unfold cross2DblSpec cross3DblSpec; dsimp only
  have hc : (vec1.y : Rat) * (vec2.x : Rat) - (vec2.y : Rat) * (vec1.x : Rat) =
      ((vec1.y * vec2.x - vec2.y * vec1.x : Int) : Rat) := by
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul]
  refine ⟨hc.trans ?_, hc.trans ?_, hc⟩
  · rw [Int.sub_zero, Int.sub_zero, ← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_sub]
    congr 1; rw [i_bilinear_cancel, Int.mul_comm vec2.x, Int.mul_comm vec2.y]
  · rw [Int.sub_zero, Int.sub_zero, ← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_sub,
      ← Rat.intCast_neg]; congr 1
    rw [i_bilinear_cancel, Int.neg_sub, Int.mul_comm vec1.y, Int.mul_comm vec1.x]

/-- 2-arg `DotProduct(vec1, vec2)` matches 3-arg overload through the origin over `±MAX_COORD`. -/
theorem dot2Arg_eq_dot3Arg_origin (vec1 vec2 : Point64) :
    let origin : Point64 := ⟨0, 0, 0⟩; let neg1 : Point64 := ⟨-vec1.x, -vec1.y, 0⟩
    let sum12 : Point64 := ⟨vec1.x + vec2.x, vec1.y + vec2.y, 0⟩
    dot2DblSpec vec1 vec2 = dot3DblSpec neg1 origin vec2 ∧
    dot2DblSpec vec1 vec2 = dot3DblSpec origin vec1 sum12 ∧
    dot2DblSpec vec1 vec2 = ((vec1.x * vec2.x + vec1.y * vec2.y : Int) : Rat) := by
  unfold dot2DblSpec dot3DblSpec; dsimp only
  refine ⟨?_, ?_, by rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul]⟩
  · rw [Int.zero_sub, Int.neg_neg, Int.sub_zero, Int.zero_sub, Int.neg_neg, Int.sub_zero]
  · rw [Int.sub_zero, Int.sub_zero, Int.add_comm vec1.x, Int.add_sub_cancel,
        Int.add_comm vec1.y, Int.add_sub_cancel]

/-- `ScalePaths` range-check soundness (Fix C4) with `0 ↦ 1` fallback and negative scales. -/
theorem scaleBoundsInRangeWithFallback_sound (path : Path64) (sx sy : Rat)
    (hok : scaleBoundsInRangeWithFallback (getBoundsPath path) sx sy = true)
    (i : Nat) (hi : i < path.size) :
    let sx' := if sx = 0 then (1 : Rat) else sx; let sy' := if sy = 0 then (1 : Rat) else sy
    (MIN_COORD : Rat) ≤ (path[i].x : Rat) * sx' ∧ (path[i].x : Rat) * sx' ≤ (MAX_COORD : Rat) ∧
    (MIN_COORD : Rat) ≤ (path[i].y : Rat) * sy' ∧ (path[i].y : Rat) * sy' ≤ (MAX_COORD : Rat) := by
  unfold scaleBoundsInRangeWithFallback normalizeScaleFactor at hok
  have hnorm : ∀ s : Rat, (if (s == 0) = true then (1 : Rat) else s) = (if s = 0 then 1 else s) :=
    fun s => by by_cases hs : s = 0 <;> simp [hs, beq_iff_eq]
  rw [hnorm sx, hnorm sy] at hok; exact scaleBoundsInRange_sound path _ _ hok i hi

/-! ## 6. Exact Round-to-Nearest-Even, Canonicalized `GetLineIntersectPt`, `NearCollinear` -/

theorem roundEvenRat_error_le_half (q : Rat) :
    -((1 : Rat) / 2) ≤ (roundEvenRat q : Rat) - q ∧
    (roundEvenRat q : Rat) - q ≤ (1 : Rat) / 2 := by
  rw [int_sub_rat_err_le_half_iff]; unfold roundEvenRat; dsimp only
  let d : Int := q.den; let n : Int := q.num; let fl : Int := n / d; let r : Int := n % d
  have hd_pos : 0 < d := Int.natCast_pos.mpr q.den_pos
  have hr_ge : 0 ≤ r := Int.emod_nonneg n (Int.ne_of_gt hd_pos)
  have hr_le : r ≤ d := Int.le_of_lt (Int.emod_lt_of_pos n hd_pos)
  have h2ge : (0 : Int) ≤ 2 := by decide
  have h2n : 2 * (d * fl) + 2 * r = 2 * n := by rw [← Int.mul_add, Int.mul_ediv_add_emod]
  have h_fl : 2 * r ≤ d → 2 * n - d ≤ 2 * d * fl ∧ 2 * d * fl ≤ 2 * n + d := fun hrd => by
    rw [Int.mul_assoc 2 d fl]; have h1 := Int.add_le_add_left hrd (2 * (d * fl)); rw [h2n] at h1
    have hlo := Int.sub_le_sub_right h1 d; rw [Int.add_sub_cancel] at hlo
    have hhi0 := Int.add_le_add_left (Int.mul_nonneg h2ge hr_ge) (2 * (d * fl))
    rw [Int.add_zero, h2n] at hhi0
    have hhi1 := Int.add_le_add_left (Int.le_of_lt hd_pos) (2 * n); rw [Int.add_zero] at hhi1
    exact ⟨hlo, Int.le_trans hhi0 hhi1⟩
  have h_fl1 :
      d ≤ 2 * r → 2 * n - d ≤ 2 * d * (fl + 1) ∧ 2 * d * (fl + 1) ≤ 2 * n + d := fun hdr => by
    rw [Int.mul_add, Int.mul_one, Int.mul_assoc]
    have h1 := Int.add_le_add_left hdr (2 * (d * fl)); rw [h2n] at h1
    have hhi := Int.add_le_add_right h1 d; rw [Int.add_assoc, ← Int.two_mul] at hhi
    have h2 := Int.add_le_add_left (Int.mul_le_mul_of_nonneg_left hr_le h2ge) (2 * (d * fl))
    rw [h2n] at h2
    have hlo0 := Int.sub_le_sub_left (Int.le_of_lt hd_pos) (2 * n); rw [Int.sub_zero] at hlo0
    exact ⟨Int.le_trans hlo0 h2, hhi⟩
  let kv := if 2 * r < d then fl else if 2 * r > d then fl + 1
            else if fl % 2 == 0 then fl else fl + 1
  change 2 * n - d ≤ 2 * d * kv ∧ 2 * d * kv ≤ 2 * n + d; dsimp only [kv]
  by_cases h1 : 2 * r < d
  · rw [ite_eq_left h1]; exact h_fl (Int.le_of_lt h1)
  · rw [ite_eq_right h1]; by_cases h2 : 2 * r > d
    · rw [ite_eq_left h2]; exact h_fl1 (Int.le_of_lt h2)
    · rw [ite_eq_right h2]; by_cases h3 : (fl % 2 == 0) = true
      · rw [ite_eq_left h3]; exact h_fl (Int.not_lt.mp h2)
      · rw [ite_eq_right h3]; exact h_fl1 (Int.not_lt.mp h1)

theorem roundEvenRat_mono_bounds {lo hi : Int} {q : Rat}
    (hlo : (lo : Rat) ≤ q) (hhi : q ≤ (hi : Rat)) :
    lo ≤ roundEvenRat q ∧ roundEvenRat q ≤ hi :=
  int_mono_bounds_of_err_le_half (roundEvenRat_error_le_half q) hlo hhi

theorem roundEvenRat_int (k : Int) : roundEvenRat (k : Rat) = k :=
  let ⟨h1, h2⟩ := roundEvenRat_mono_bounds (q := (k : Rat)) Rat.le_refl Rat.le_refl
  Int.le_antisymm h2 h1

theorem canonicalizeSeg_swap_2d (a b : Point64) :
    let (p1, q1) := canonicalizeSeg a b; let (p2, q2) := canonicalizeSeg b a
    p1.x = p2.x ∧ p1.y = p2.y ∧ q1.x = q2.x ∧ q1.y = q2.y := by
  unfold canonicalizeSeg; rcases Int.lt_trichotomy a.y b.y with hy | hy | hy
  · rw [ite_eq_left (Bool.or_eq_true _ _ |>.mpr (Or.inl (decide_eq_true hy))),
      ite_eq_right (by simp [Int.not_lt.mpr (Int.le_of_lt hy), beq_false_of_ne (Int.ne_of_lt hy)])]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hy, Int.lt_irrefl, beq_self_eq_true, Bool.true_and]
    rcases Int.lt_trichotomy a.x b.x with hx | hx | hx
    · simp [hx, Int.not_lt.mpr (Int.le_of_lt hx)]
    · simp [hx, hy]
    · simp [hx, Int.not_lt.mpr (Int.le_of_lt hx)]
  · have hle := Int.le_of_lt hy
    rw [ite_eq_right (by simp [Int.not_lt.mpr hle, beq_false_of_ne (Int.ne_of_lt hy)]),
      ite_eq_left (Bool.or_eq_true _ _ |>.mpr (Or.inl (decide_eq_true hy)))]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact canonicalized `GetLineIntersectPt` spec (`L_∞ ≤ 1/2`, bbox, symmetry, pinning). -/
theorem getLineIntersectPtExact_spec (s1a s1b s2a s2b : Point64) :
    let (ln1a, ln1b) := canonicalizeSeg s1a s1b; let (ln2a, ln2b) := canonicalizeSeg s2a s2b
    let dx1 := ln1b.x - ln1a.x; let dy1 := ln1b.y - ln1a.y
    let dx2 := ln2b.x - ln2a.x; let dy2 := ln2b.y - ln2a.y; let det := dy1 * dx2 - dy2 * dx1
    match getLineIntersectPtExact s1a s1b s2a s2b with
    | none => det = 0
    | some ip =>
      det ≠ 0 ∧
      let num := (ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2
      let t := (num : Rat) / (det : Rat); let tc := if t ≤ 0 then 0 else if t ≥ 1 then 1 else t
      let px := (ln1a.x : Rat) + tc * (dx1 : Rat); let py := (ln1a.y : Rat) + tc * (dy1 : Rat)
      (-((1 : Rat) / 2) ≤ (ip.x : Rat) - px ∧ (ip.x : Rat) - px ≤ (1 : Rat) / 2) ∧
      (-((1 : Rat) / 2) ≤ (ip.y : Rat) - py ∧ (ip.y : Rat) - py ≤ (1 : Rat) / 2) ∧
      (min s1a.x s1b.x ≤ ip.x ∧ ip.x ≤ max s1a.x s1b.x) ∧
      (min s1a.y s1b.y ≤ ip.y ∧ ip.y ≤ max s1a.y s1b.y) ∧
      getLineIntersectPtExact s1b s1a s2a s2b = some ip ∧
      getLineIntersectPtExact s1a s1b s2b s2a = some ip ∧
      (0 < t ∧ t < 1 ∧ ln2a.x = ln2b.x → ip.x = ln2a.x) ∧
      (0 < t ∧ t < 1 ∧ ln2a.y = ln2b.y → ip.y = ln2a.y) := by
  have hbody : ∀ a b c d : Point64, getLineIntersectPtExact a b c d =
      lineIntersectExactBody (canonicalizeSeg a b).1.x (canonicalizeSeg a b).1.y
        (canonicalizeSeg a b).2.x (canonicalizeSeg a b).2.y (canonicalizeSeg c d).1.x
        (canonicalizeSeg c d).1.y (canonicalizeSeg c d).2.x (canonicalizeSeg c d).2.y :=
    fun _ _ _ _ => rfl
  have hsw : ∀ u v : Point64,
      (canonicalizeSeg u v).1.x = (canonicalizeSeg v u).1.x ∧
      (canonicalizeSeg u v).1.y = (canonicalizeSeg v u).1.y ∧
      (canonicalizeSeg u v).2.x = (canonicalizeSeg v u).2.x ∧
      (canonicalizeSeg u v).2.y = (canonicalizeSeg v u).2.y := fun u v => by
    have h := canonicalizeSeg_swap_2d u v
    rcases hc1 : canonicalizeSeg u v with ⟨_, _⟩; rcases hc2 : canonicalizeSeg v u with ⟨_, _⟩
    rw [hc1, hc2] at h; exact h
  have hsym1 : getLineIntersectPtExact s1b s1a s2a s2b =
      getLineIntersectPtExact s1a s1b s2a s2b := by
    have ⟨x1, y1, x2, y2⟩ := hsw s1a s1b; rw [hbody s1b s1a, hbody s1a s1b, x1, y1, x2, y2]
  have hsym2 : getLineIntersectPtExact s1a s1b s2b s2a =
      getLineIntersectPtExact s1a s1b s2a s2b := by
    have ⟨x1, y1, x2, y2⟩ := hsw s2a s2b
    rw [hbody s1a s1b s2b s2a, hbody s1a s1b s2a s2b, x1, y1, x2, y2]
  have hcan_mm : ∀ f : Point64 → Int,
      min (f (canonicalizeSeg s1a s1b).1) (f (canonicalizeSeg s1a s1b).2) = min (f s1a) (f s1b) ∧
      max (f (canonicalizeSeg s1a s1b).1) (f (canonicalizeSeg s1a s1b).2) =
        max (f s1a) (f s1b) := fun f => by
    unfold canonicalizeSeg
    by_cases h : (s1b.y > s1a.y || (s1b.y == s1a.y && s1b.x < s1a.x)) = true
    · rw [ite_eq_left h]; exact i_min_max_comm _ _
    · rw [ite_eq_right h]; exact ⟨rfl, rfl⟩
  have ⟨hminx, hmaxx⟩ := hcan_mm (·.x); have ⟨hminy, hmaxy⟩ := hcan_mm (·.y)
  dsimp only; generalize hres : getLineIntersectPtExact s1a s1b s2a s2b = opt
  rw [hres] at hsym1 hsym2; unfold getLineIntersectPtExact at hres
  rcases hc1 : canonicalizeSeg s1a s1b with ⟨ln1a, ln1b⟩
  rcases hc2 : canonicalizeSeg s2a s2b with ⟨ln2a, ln2b⟩
  rw [hc1] at hres hminx hmaxx hminy hmaxy; rw [hc2] at hres
  dsimp only at hres hminx hmaxx hminy hmaxy ⊢
  let dx1 := ln1b.x - ln1a.x; let dy1 := ln1b.y - ln1a.y
  let dx2 := ln2b.x - ln2a.x; let dy2 := ln2b.y - ln2a.y; let det := dy1 * dx2 - dy2 * dx1
  by_cases hdet : det = 0
  · rw [ite_eq_left (beq_iff_eq.mpr hdet)] at hres; subst hres; exact hdet
  · rw [ite_eq_right (fun h => hdet (beq_iff_eq.mp h))] at hres
    let num := (ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2
    let t : Rat := (num : Rat) / (det : Rat)
    have ht_eq : (((ln1a.x - ln2a.x) * (ln2b.y - ln2a.y) -
        (ln1a.y - ln2a.y) * (ln2b.x - ln2a.x) : Int) : Rat) /
      (((ln1b.y - ln1a.y) * (ln2b.x - ln2a.x) -
        (ln2b.y - ln2a.y) * (ln1b.x - ln1a.x) : Int) : Rat) = t := rfl
    by_cases ht0 : t ≤ 0
    · rw [ht_eq, ite_eq_left ht0] at hres; subst hres; rw [ht_eq, ite_eq_left ht0]
      exact ⟨hdet, by rw [rat_clamp0_err]; exact rat_half_bounds_zero,
        by rw [rat_clamp0_err]; exact rat_half_bounds_zero,
        by rw [← hminx, ← hmaxx]; exact ⟨i_min_le_l _ _, i_le_max_l _ _⟩,
        by rw [← hminy, ← hmaxy]; exact ⟨i_min_le_l _ _, i_le_max_l _ _⟩, hsym1, hsym2,
        fun ⟨p, _, _⟩ => absurd p (Rat.not_lt.mpr ht0),
        fun ⟨p, _, _⟩ => absurd p (Rat.not_lt.mpr ht0)⟩
    · rw [ht_eq, ite_eq_right ht0] at hres
      by_cases ht1 : t ≥ 1
      · rw [ite_eq_left ht1] at hres; subst hres; rw [ht_eq, ite_eq_right ht0, ite_eq_left ht1]
        exact ⟨hdet, by rw [rat_clamp1_err]; exact rat_half_bounds_zero,
          by rw [rat_clamp1_err]; exact rat_half_bounds_zero,
          by rw [← hminx, ← hmaxx]; exact ⟨i_min_le_r _ _, i_le_max_r _ _⟩,
          by rw [← hminy, ← hmaxy]; exact ⟨i_min_le_r _ _, i_le_max_r _ _⟩, hsym1, hsym2,
          fun ⟨_, l, _⟩ => absurd l (Rat.not_lt.mpr ht1),
          fun ⟨_, l, _⟩ => absurd l (Rat.not_lt.mpr ht1)⟩
      · rw [ite_eq_right ht1] at hres; subst hres; rw [ht_eq, ite_eq_right ht0, ite_eq_right ht1]
        have ht_ge0 := Rat.le_of_lt (Rat.not_le.mp ht0)
        have ht_le1 := Rat.le_of_lt (Rat.not_le.mp ht1)
        have hbx := line_interp_box ht_ge0 ht_le1 ln1a.x ln1b.x
        have hby := line_interp_box ht_ge0 ht_le1 ln1a.y ln1b.y
        refine ⟨hdet, roundEvenRat_error_le_half _, roundEvenRat_error_le_half _,
          by rw [← hminx, ← hmaxx]; exact roundEvenRat_mono_bounds hbx.1 hbx.2,
          by rw [← hminy, ← hmaxy]; exact roundEvenRat_mono_bounds hby.1 hby.2,
          hsym1, hsym2, fun ⟨_, _, hv⟩ => ?_, fun ⟨_, _, hh⟩ => ?_⟩
        · have hEq := lineIntersect_vert_eq hdet hv; dsimp only at hEq; rw [ht_eq] at hEq
          change roundEvenRat ((ln1a.x : Rat) + t * (dx1 : Rat)) = ln2a.x
          rw [hEq, roundEvenRat_int]
        · have hEq := lineIntersect_horz_eq hdet hh; dsimp only at hEq; rw [ht_eq] at hEq
          change roundEvenRat ((ln1a.y : Rat) + t * (dy1 : Rat)) = ln2a.y
          rw [hEq, roundEvenRat_int]

/-- Honest specification of `GetLineIntersectPt` with `733d8da` snapping (`L_∞ ≤ 3/2`). -/
theorem getLineIntersectPtExactWithSnap_spec (s1a s1b s2a s2b : Point64) :
    let (ln1a, ln1b) := canonicalizeSeg s1a s1b; let (ln2a, ln2b) := canonicalizeSeg s2a s2b
    let dx1 := ln1b.x - ln1a.x; let dy1 := ln1b.y - ln1a.y
    let dx2 := ln2b.x - ln2a.x; let dy2 := ln2b.y - ln2a.y; let det := dy1 * dx2 - dy2 * dx1
    match getLineIntersectPtExactWithSnap s1a s1b s2a s2b with
    | none => det = 0
    | some ip =>
      det ≠ 0 ∧
      let num := (ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2
      let t := (num : Rat) / (det : Rat); let tc := if t ≤ 0 then 0 else if t ≥ 1 then 1 else t
      let px := (ln1a.x : Rat) + tc * (dx1 : Rat); let py := (ln1a.y : Rat) + tc * (dy1 : Rat)
      (-((3 : Rat) / 2) ≤ (ip.x : Rat) - px ∧ (ip.x : Rat) - px ≤ (3 : Rat) / 2) ∧
      (-((3 : Rat) / 2) ≤ (ip.y : Rat) - py ∧ (ip.y : Rat) - py ≤ (3 : Rat) / 2) := by
  have hex := getLineIntersectPtExact_spec s1a s1b s2a s2b
  rcases hc1 : canonicalizeSeg s1a s1b with ⟨ln1a, ln1b⟩
  rcases hc2 : canonicalizeSeg s2a s2b with ⟨ln2a, ln2b⟩
  rw [hc1, hc2] at hex; dsimp only at hex ⊢
  rcases exactWithSnap_eq_or_near s1a s1b s2a s2b with heq | ⟨ip, ip0, hs, he, hx1, hy1⟩
  · rw [heq]; cases hopt : getLineIntersectPtExact s1a s1b s2a s2b with
    | none => rw [hopt] at hex; exact hex
    | some ip =>
      rw [hopt] at hex
      exact ⟨hex.1, rat_widen_half_to_three_half hex.2.1.1 hex.2.1.2,
                    rat_widen_half_to_three_half hex.2.2.1.1 hex.2.2.1.2⟩
  · rw [hs]; rw [he] at hex; dsimp only at hex ⊢
    exact ⟨hex.1, snap_coord_err ip.x ip0.x _ hx1 hex.2.1,
                  snap_coord_err ip.y ip0.y _ hy1 hex.2.2.1⟩

/-- Exact characterization of `nearCollinearQ` (`sin²(θ) < sinSqMin`, including 0-len). -/
theorem nearCollinearQ_iff (p1 p2 p3 : Point64) (sinSqMin : Rat) :
    nearCollinearQ p1 p2 p3 sinSqMin = true ↔
      (p1.eq2D p2 = true ∨ p2.eq2D p3 = true) ∨
      (((cross2 p1 p2 p3 * cross2 p1 p2 p3 : Int) : Rat) <
        sinSqMin * ((distSqrInt p1 p2 * distSqrInt p2 p3 : Int) : Rat)) := by
  unfold nearCollinearQ distSqrInt Point64.eq2D
  have hsq0 : ∀ a b : Int, a * a + b * b = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have ha0 : a * a = 0 := Classical.byContradiction fun hne => by
      have hp := i_add_pos_nn (int_sq_nonneg b) (i_lt_of_le_ne (int_sq_nonneg a) (Ne.symm hne))
      rw [Int.add_comm] at hp; exact Int.ne_of_gt hp h
    have hb0 : b * b = 0 := by rwa [ha0, Int.zero_add] at h
    exact ⟨(Int.mul_eq_zero.mp ha0).elim id id, (Int.mul_eq_zero.mp hb0).elim id id⟩
  by_cases hd1 : (p2.x - p1.x) * (p2.x - p1.x) + (p2.y - p1.y) * (p2.y - p1.y) = 0
  · have ⟨hx, hy⟩ := hsq0 _ _ hd1
    simp [(i_eq_of_sub_eq_zero hx).symm, (i_eq_of_sub_eq_zero hy).symm]
  · by_cases hd2 : (p3.x - p2.x) * (p3.x - p2.x) + (p3.y - p2.y) * (p3.y - p2.y) = 0
    · have ⟨hx, hy⟩ := hsq0 _ _ hd2
      simp [(i_eq_of_sub_eq_zero hx).symm, (i_eq_of_sub_eq_zero hy).symm]
    · have hne1 : ¬(p1.x = p2.x ∧ p1.y = p2.y) := fun ⟨hx, hy⟩ => hd1 (by simp [hx, hy])
      have hne2 : ¬(p2.x = p3.x ∧ p2.y = p3.y) := fun ⟨hx, hy⟩ => hd2 (by simp [hx, hy])
      simp only [beq_false_of_ne hd1, beq_false_of_ne hd2, Bool.or_false, Bool.false_eq_true,
        ↓reduceIte, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      exact ⟨Or.inr, fun h => h.elim (fun h' => h'.elim (absurd · hne1) (absurd · hne2)) id⟩

/-- `TrimCollinear` never emits `< 2` open, `< 3` closed, or 2-pt duplicate paths. -/
theorem trimCollinear64_nondegenerate (p : Path64) (isOpen : Bool) :
    let out := trimCollinear64 p isOpen
    if isOpen then out.size = 0 ∨ (out.size ≥ 2 ∧ (out.size = 2 → out[0]!.eq2D out[1]! = false))
    else out.size = 0 ∨ out.size ≥ 3 := by
  have hloop : ∀ fuel q, q.size < fuel →
      (trimCollinearClosedLoop fuel q).size = 0 ∨ (trimCollinearClosedLoop fuel q).size ≥ 3 := by
    intro fuel; induction fuel with
    | zero => intro _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ f ih =>
      intro q hlt; unfold trimCollinearClosedLoop; dsimp only
      by_cases h1 : q.size < 3
      · rw [ite_eq_left h1]; exact Or.inl rfl
      · rw [ite_eq_right h1]
        generalize hfilt : (List.range q.size).foldl (fun (acc : Path64) i =>
          let prev := if acc.isEmpty then q[q.size - 1]! else acc[acc.size - 1]!
          let curr := q[i]!; let next := q[(i + 1) % q.size]!
          if curr.eq2D prev || curr.eq2D next || isCollinear64 prev curr next then acc
          else acc.push curr) #[] = filt
        by_cases h2 : filt.size < 3
        · rw [ite_eq_left h2]; exact Or.inl rfl
        · rw [ite_eq_right h2]
          by_cases h3 : (filt.size == q.size) = true
          · rw [ite_eq_left h3]; exact Or.inr (Nat.not_lt.mp h2)
          · rw [ite_eq_right h3]
            have hle : filt.size ≤ 0 + (List.range q.size).length := by
              rw [← hfilt]; exact foldl_push_size_le (List.range q.size) #[] _ (fun a i => by
                dsimp only; split <;> (split <;> simp))
            rw [List.length_range, Nat.zero_add] at hle
            exact ih filt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne hle
              (fun heq => h3 (beq_iff_eq.mpr heq))) (Nat.le_of_lt_succ hlt))
  cases isOpen
  · dsimp only [trimCollinear64]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact hloop _ _ (Nat.lt_succ_self _)
  · dsimp only [trimCollinear64]; simp only [↓reduceIte]; generalize stripConsecDups64 p = dedup
    by_cases h1 : dedup.size < 2
    · rw [ite_eq_left h1]; exact Or.inl rfl
    · rw [ite_eq_right h1]
      generalize (List.range dedup.size).foldl (fun (acc : Path64) i =>
        if i == 0 || i + 1 == dedup.size then acc.push dedup[i]!
        else if isCollinear64 acc[acc.size - 1]! dedup[i]! dedup[i + 1]! then acc
        else acc.push dedup[i]!) #[] = out
      by_cases h2 : (decide (out.size < 2) ||
          (out[0]!.eq2D out[out.size - 1]! && (out.size == 2))) = true
      · rw [ite_eq_left h2]; exact Or.inl rfl
      · rw [ite_eq_right h2]
        refine Or.inr ⟨Nat.not_lt.mp fun hlt => h2 (Bool.or_eq_true _ _ |>.mpr
          (Or.inl (decide_eq_true hlt))), fun hsz => ?_⟩
        cases heq : out[0]!.eq2D out[1]! with
        | false => rfl
        | true =>
          exfalso; apply h2
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
          exact Or.inr ⟨by rw [hsz]; exact heq, hsz⟩

end

end LeanQbe.T.Examples.Clipper2.Proofs
