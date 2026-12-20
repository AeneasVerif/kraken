/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
public import LeanQbe.T.Examples.Flint.Proofs.MatrixCharpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Algebraic Polynomial & Cauchy-Bound Math for FLINT `qqbar_roots`
(`Proofs/QqbarRootsPolyMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) algebraic foundation for `Flint/Src/QqbarRoots.lean`:
1. `cRealAbs`, `evalZPolyC`/`evalQPolyC`/`zPolySgnRat` bridges, midpoint geometry.
2. Complex polynomial degree bound (`evalZPolyC_root_count_le_deg`,
   `evalZPolyC_roots_complete_of_deg`).
3. Squarefree simple-root theorem (`zPoly_sqfree_simple_roots`, `zPoly_gcd_const_simple_roots`,
   `zPolyPrimitivePart_simple_roots`, `zPoly_sqfree_length_ge_two`).
4. Power-of-two Cauchy real-root bound (`qqbar_cauchy_bound_pow2_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

public section

/-! ## 0. Private Pure-Kernel Micro-Kit -/

private theorem cc_mul_zero (z : CComplex) : CComplex.cMul z 0 = 0 := CComplex.cMul_zero z
private theorem cc_zero_mul (z : CComplex) : CComplex.cMul 0 z = 0 := CComplex.zero_cMul z
private theorem cc_add_zero (z : CComplex) : CComplex.cAdd z 0 = z := CComplex.cAdd_zero z
private theorem cc_mul_one (z : CComplex) : CComplex.cMul z 1 = z := CComplex.cMul_one z
private theorem cc_one_mul (z : CComplex) : CComplex.cMul 1 z = z := CComplex.one_cMul z

private theorem cc_mul_left_comm (a b c : CComplex) :
    CComplex.cMul a (CComplex.cMul b c) = CComplex.cMul b (CComplex.cMul a c) := by
  rw [← CComplex.cMul_assoc, CComplex.cMul_comm a b, CComplex.cMul_assoc]

private theorem cc_mul_right_comm (a b c : CComplex) :
    CComplex.cMul (CComplex.cMul a b) c = CComplex.cMul (CComplex.cMul a c) b := by
  rw [CComplex.cMul_assoc, CComplex.cMul_comm b c, ← CComplex.cMul_assoc]

private theorem cc_mul_swap2 (a b c d : CComplex) :
    CComplex.cMul (CComplex.cMul a b) (CComplex.cMul c d) =
      CComplex.cMul (CComplex.cMul a c) (CComplex.cMul b d) := by
  rw [CComplex.cMul_assoc, cc_mul_left_comm b c d, ← CComplex.cMul_assoc]

private theorem r_add_swap2 (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc, ← Rat.add_assoc b c d, Rat.add_comm b c, Rat.add_assoc c b d, ← Rat.add_assoc]

private theorem r_mul_swap2 (a b c d : Rat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Rat.mul_assoc, ← Rat.mul_assoc b c d, Rat.mul_comm b c, Rat.mul_assoc c b d, ← Rat.mul_assoc]

private theorem cr_mul_left_comm (a b c : CReal) : a * (b * c) = b * (a * c) := by
  rw [← CReal.mul_assoc, CReal.mul_comm a b, CReal.mul_assoc]

private theorem cr_add_swap2 (a b c d : CReal) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [CReal.add_assoc, ← CReal.add_assoc b c d, CReal.add_comm b c, CReal.add_assoc c b d,
    ← CReal.add_assoc]

private theorem r_neg_pos {a : Rat} (h : a < 0) : 0 < -a := by
  have h1 := Rat.neg_lt_neg h; rwa [Rat.neg_zero] at h1

private theorem r_lt_of_neg_pos {a : Rat} (h : 0 < -a) : a < 0 := by
  have h1 := Rat.neg_lt_neg h; rwa [Rat.neg_neg, Rat.neg_zero] at h1

private theorem cr_le_of_not_lt {a b : CReal} (h : ¬ b < a) : a ≤ b :=
  (CReal.le_total a b).elim id fun hba =>
    Classical.byCases (fun heq : b = a => heq ▸ CReal.le_refl _) (fun hne => absurd ⟨hba, hne⟩ h)

private theorem nat_add_sub_one_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a + b - 1 :=
  Nat.lt_of_lt_of_le ha (Nat.le_sub_of_add_le (Nat.add_le_add_left hb a))

private theorem int_bounds_of_natAbs_le {a b : Int} (hb : 0 ≤ b) (h : a.natAbs ≤ b.natAbs) :
    -b ≤ a ∧ a ≤ b := by
  have hba : (b.natAbs : Int) = b := Int.natAbs_of_nonneg hb
  have hle : (a.natAbs : Int) ≤ b := hba ▸ Int.ofNat_le.mpr h
  cases a with
  | ofNat n =>
    exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg hb) (Int.natCast_nonneg n), hle⟩
  | negSucc n =>
    have heq : Int.negSucc n = -((Int.negSucc n).natAbs : Int) := by
      change Int.negSucc n = -((n + 1 : Nat) : Int); rfl
    rw [heq]
    exact ⟨Int.neg_le_neg hle, Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) hb⟩

private theorem cr_mul_sym_bound {x y Bx By : CReal} (hBx : 0 ≤ Bx)
    (hx : -Bx ≤ x ∧ x ≤ Bx) (hy : -By ≤ y ∧ y ≤ By) :
    -(Bx * By) ≤ x * y ∧ x * y ≤ Bx * By := by
  have hpos : ∀ {u v : CReal}, 0 ≤ v → -Bx ≤ u → u ≤ Bx → v ≤ By →
      -(Bx * By) ≤ u * v ∧ u * v ≤ Bx * By := by
    intro u v hv hu1 hu2 hvB
    have h1 := CReal.mul_le_mul_of_nonneg_right hu1 hv; rw [CReal.neg_mul] at h1
    have h3 := CReal.mul_le_mul_of_nonneg_left hvB hBx
    exact ⟨CReal.le_trans (CReal.neg_le_neg h3) h1,
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_right hu2 hv) h3⟩
  rcases CReal.le_total 0 y with hy0 | hy0
  · exact hpos hy0 hx.1 hx.2 hy.2
  · have h := hpos (cr_neg_nonneg hy0) (CReal.neg_le_neg hx.2)
      (by have h' := CReal.neg_le_neg hx.1; rwa [CReal.neg_neg] at h')
      (by have h' := CReal.neg_le_neg hy.1; rwa [CReal.neg_neg] at h')
    rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at h

/-! ## 1. `cRealAbs`, Evaluation Bridges, Sign Predicates, & Midpoint Geometry -/

theorem cRealAbs_nonneg (x : CReal) : (0 : CReal) ≤ cRealAbs x := by
  unfold cRealAbs; split
  · assumption
  · rename_i h; exact cr_neg_nonneg ((CReal.le_total 0 x).resolve_left h)

theorem cRealAbs_eq_of_nonneg {x : CReal} (h : (0 : CReal) ≤ x) : cRealAbs x = x := by
  unfold cRealAbs; simp only [h, ↓reduceIte]

theorem cRealAbs_eq_of_nonpos {x : CReal} (h : x ≤ (0 : CReal)) : cRealAbs x = -x := by
  unfold cRealAbs; split
  · rename_i h0; rw [CReal.le_antisymm h h0, CReal.neg_zero]
  · rfl

theorem arb_abs_contains_cRealAbs {vres : ArbVal} {r : CReal}
    (h : (0 ≤ r → vres.contains r) ∧ (r ≤ 0 → vres.contains (-r))) :
    vres.contains (cRealAbs r) := by
  rcases CReal.le_total 0 r with h0 | h0
  · rw [cRealAbs_eq_of_nonneg h0]; exact h.1 h0
  · rw [cRealAbs_eq_of_nonpos h0]; exact h.2 h0

private theorem rat_inv_ne_zero {q : Rat} (hq : q ≠ 0) : q⁻¹ ≠ 0 := fun h0 => by
  have h1 := Rat.mul_inv_cancel q hq; rw [h0, Rat.mul_zero] at h1; exact absurd h1 (by decide)

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h0 => by
  have h1 : a * b * b⁻¹ = 0 := by rw [h0, Rat.zero_mul]
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one] at h1; exact ha h1

theorem evalZPolyC_ofRat (P : FmpzPoly) (x : Rat) :
    evalZPolyC P (CReal.ofRat x, 0) = (CReal.ofRat (evalZPoly P x), 0) := by
  rw [evalZPolyC_eq_evalZPolyComplex]
  exact (evalZPolyComplex_ofReal P (CReal.ofRat x)).trans
    (congrArg CComplex.ofReal (evalZPolyReal_ofRat P x))

theorem evalZPolyC_real_im_zero (P : FmpzPoly) (r : CReal) :
    (evalZPolyC P (r, 0)).2 = 0 := by
  rw [evalZPolyC_eq_evalZPolyComplex]
  exact congrArg Prod.snd (evalZPolyComplex_ofReal P r)

theorem evalQPolyC_ofZPoly_iff {cs : FmpzPoly} {den : Nat} (hd : 0 < den) (z : CComplex) :
    evalQPolyC (qPolyOfZPoly cs den) z = (0, 0) ↔ evalZPolyC cs z = (0, 0) := by
  rw [evalQPolyC_eq_evalQPolyComplex, evalZPolyC_eq_evalZPolyComplex,
    evalQPolyComplex_ofZPoly cs den z]
  have hden : ((den : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.ne_of_gt hd)
  have hinv : CComplex.ofRat ((1 : Rat) / ((den : Int) : Rat)) ≠ (0, 0) := fun h0 => by
    have h1 := CReal.ofRat_inj.mp (congrArg Prod.fst h0)
    have h2 : (1 : Rat) / ((den : Int) : Rat) ≠ 0 := by
      rw [rat_intCast_natCast, Rat.div_def, Rat.one_mul]; exact rat_inv_ne_zero hden
    exact h2 h1
  constructor
  · intro h
    rcases CComplex.cMul_eq_zero_iff.mp h with h1 | h2
    · exact absurd h1 hinv
    · exact h2
  · intro h; rw [h]; exact CComplex.cMul_zero _

theorem evalQPolyC_ofZPoly_one (P : FmpzPoly) (z : CComplex) :
    evalQPolyC (qPolyOfZPoly P 1) z = evalZPolyC P z := by
  rw [evalQPolyC_eq_evalQPolyComplex, evalZPolyC_eq_evalZPolyComplex,
    evalQPolyComplex_ofZPoly P 1 z]
  have h1 : (1 : Rat) / (((1 : Nat) : Int) : Rat) = 1 := r_div_one 1
  rw [h1]; exact CComplex.one_cMul _

theorem evalQPolyC_sub (a b : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolySub a b) z = evalQPolyC a z - evalQPolyC b z := by
  rw [evalQPolyC_eq_evalQPolyComplex, evalQPolyC_eq_evalQPolyComplex,
    evalQPolyC_eq_evalQPolyComplex]
  exact evalQPolyComplex_sub a b z

theorem evalQPolyC_mul (a b : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyMul a b) z = evalQPolyC a z * evalQPolyC b z := by
  rw [evalQPolyC_eq_evalQPolyComplex, evalQPolyC_eq_evalQPolyComplex,
    evalQPolyC_eq_evalQPolyComplex]
  exact evalQPolyComplex_mul a b z

theorem evalQPolyC_scale (c : Rat) (p : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyScale c p) z = CComplex.ofRat c * evalQPolyC p z := by
  rw [evalQPolyC_eq_evalQPolyComplex, evalQPolyC_eq_evalQPolyComplex]
  exact evalQPolyComplex_scale c p z

theorem zPolySgnRat_neg_iff (P : FmpzPoly) (x : Rat) :
    zPolySgnRat P x = -1 ↔ evalZPoly P x < 0 := by
  unfold zPolySgnRat; dsimp only; split
  · exact ⟨fun _ => ‹_›, fun _ => rfl⟩
  · rename_i h1; split
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩

theorem zPolySgnRat_zero_iff (P : FmpzPoly) (x : Rat) :
    zPolySgnRat P x = 0 ↔ evalZPoly P x = 0 := by
  unfold zPolySgnRat; dsimp only; split
  · rename_i h1
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (Rat.ne_of_lt h1)⟩
  · rename_i h1; split
    · rename_i h2
      exact ⟨fun h => absurd h (by decide), fun h => absurd h.symm (Rat.ne_of_lt h2)⟩
    · rename_i h2
      exact ⟨fun _ => Rat.le_antisymm (Rat.not_lt.mp h2) (Rat.not_lt.mp h1), fun _ => rfl⟩

theorem zPolySgnRat_pos_iff (P : FmpzPoly) (x : Rat) :
    zPolySgnRat P x = 1 ↔ 0 < evalZPoly P x := by
  unfold zPolySgnRat; dsimp only; split
  · rename_i h1
    exact ⟨fun h => absurd h (by decide),
      fun h => absurd Rat.le_refl (Rat.not_le.mpr (r_lt_trans h1 h))⟩
  · split
    · exact ⟨fun _ => ‹_›, fun _ => rfl⟩
    · rename_i h2
      exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩

theorem zPolySgnRat_mul_neg_of_opp {P : FmpzPoly} {lo hi : Rat}
    (hlo : zPolySgnRat P lo = -1 ∨ zPolySgnRat P lo = 1)
    (hhi : zPolySgnRat P hi = -1 ∨ zPolySgnRat P hi = 1)
    (hne : zPolySgnRat P lo ≠ zPolySgnRat P hi) :
    evalZPoly P lo * evalZPoly P hi < 0 := by
  rcases hlo with h1 | h1 <;> rcases hhi with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · have hpos := Rat.mul_pos (r_neg_pos ((zPolySgnRat_neg_iff P lo).mp h1))
      ((zPolySgnRat_pos_iff P hi).mp h2)
    rw [Rat.neg_mul] at hpos; exact r_lt_of_neg_pos hpos
  · have hpos := Rat.mul_pos ((zPolySgnRat_pos_iff P lo).mp h1)
      (r_neg_pos ((zPolySgnRat_neg_iff P hi).mp h2))
    rw [Rat.mul_neg] at hpos; exact r_lt_of_neg_pos hpos
  · exact absurd (h1.trans h2.symm) hne

theorem rat_mid_strict_between {a b : Rat} (h : a < b) :
    a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  have he : ∀ x : Rat, (x + x) / 2 = x := fun x => by
    rw [← r_two_mul, r_div_two, Rat.mul_comm 2, Rat.mul_assoc, r_two_mul_half, Rat.mul_one]
  exact ⟨by
      have h1 := Rat.mul_lt_mul_of_pos_right (Rat.add_lt_add_left (c := a).mpr h) r_half_pos
      rwa [← r_div_two, ← r_div_two, he] at h1,
    by
      have h1 := Rat.mul_lt_mul_of_pos_right (Rat.add_lt_add_right (c := b).mpr h) r_half_pos
      rwa [← r_div_two, ← r_div_two, he] at h1⟩

theorem rat_mid_bisect_zero_inv (lo hi : Rat) :
    ((lo + (lo + hi) / 2) / 2 + ((lo + hi) / 2 + hi) / 2) / 2 = (lo + hi) / 2 := by
  let m : Rat := (lo + hi) / 2
  change ((lo + m) / 2 + (m + hi) / 2) / 2 = m
  have hm : m + m = lo + hi := by
    dsimp only [m]
    rw [← r_two_mul, r_div_two, Rat.mul_comm 2, Rat.mul_assoc, r_half_mul_two, Rat.mul_one]
  rw [r_div_two (lo + m), r_div_two (m + hi), ← Rat.add_mul,
    Rat.add_comm m hi, r_add_swap2 lo m hi m, hm, ← r_two_mul, Rat.mul_comm 2, Rat.mul_assoc,
    r_two_mul_half, Rat.mul_one]

theorem zPolyPrimitivePart_length_eq {P : FmpzPoly} (hn : zPolyIsNormal P) (hne : P ≠ []) :
    (zPolyPrimitivePart P).length = P.length := by
  have hsc := zPolyScale_content_primitivePart P; dsimp only at hsc
  let c : Int := if zPolyLead P < 0 then -(zPolyContent P : Int) else (zPolyContent P : Int)
  have hneN : zPolyNormalise P ≠ [] := by rw [← hn]; exact hne
  have hcpos : 0 < zPolyContent P := zPolyContent_pos hneN
  have hcnz : c ≠ 0 := by
    dsimp only [c]; split
    · exact Int.neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hcpos))
    · exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hcpos)
  have hpr := zPolyPrimitivePart_props hneN
  have hneP : zPolyPrimitivePart P ≠ [] := hpr.1.2.1
  have hnormP : zPolyIsNormal (zPolyPrimitivePart P) := hpr.1.1
  have hposP : 0 < (zPolyPrimitivePart P).length := List.length_pos_iff.mpr hneP
  have hltP : (zPolyPrimitivePart P).length - 1 < (zPolyPrimitivePart P).length :=
    Nat.sub_lt hposP Nat.zero_lt_one
  have hlenSc : (zPolyScale c (zPolyPrimitivePart P)).length = (zPolyPrimitivePart P).length := by
    unfold zPolyScale
    have hlast := zPolyIsNormal_last_ne_zero hnormP hneP
    have hmapLen : ((zPolyPrimitivePart P).map (fun x => c * x)).length =
        (zPolyPrimitivePart P).length := List.length_map ..
    have hlastMap : ((zPolyPrimitivePart P).map (fun x => c * x)).getD
        (((zPolyPrimitivePart P).map (fun x => c * x)).length - 1) 0 ≠ 0 := by
      rw [hmapLen, list_getD_lt (hmapLen.symm ▸ hltP), List.getElem_map]
      have hget := list_getD_lt (i := (zPolyPrimitivePart P).length - 1) (d := (0 : Int))
        (l := zPolyPrimitivePart P) hltP
      rw [← hget]; exact Int.mul_ne_zero hcnz hlast
    have hnormMap := zPolyIsNormal_of_last_ne_zero (Or.inr hlastMap)
    rw [← hnormMap, hmapLen]
  have heq : (zPolyScale c (zPolyPrimitivePart P)).length = P.length := by
    change (zPolyScale c (zPolyPrimitivePart P)).length = P.length
    rw [hsc, ← hn]
  exact hlenSc.symm.trans heq

/-! ## 2. Complex Polynomial Degree Bound (`evalZPolyC_root_count_le_deg`) -/

private theorem ruffiniComplex_length (p : List CComplex) (r : CComplex) :
    (ruffiniComplex p r).1.length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons _ cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      change (ruffiniComplex (d :: ds) r).1.length + 1 = ds.length + 1
      rw [ih]; rfl

private theorem ruffiniComplex_last (p : List CComplex) (r : CComplex) (hp : 2 ≤ p.length) :
    (ruffiniComplex p r).1.getD ((ruffiniComplex p r).1.length - 1) 0 =
      p.getD (p.length - 1) 0 := by
  induction p with
  | nil => exact absurd hp (by decide)
  | cons a cs ih =>
    cases cs with
    | nil => exact absurd (Nat.le_of_succ_le_succ hp) (Nat.not_succ_le_zero _)
    | cons b ds =>
      cases ds with
      | nil => rfl
      | cons c es =>
        have ih' := ih (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le es.length)))
        have hlen : (ruffiniComplex (b :: c :: es) r).1.length = es.length + 1 :=
          ruffiniComplex_length (b :: c :: es) r
        change ((ruffiniComplex (b :: c :: es) r).2 :: (ruffiniComplex (b :: c :: es) r).1).getD
          ((ruffiniComplex (b :: c :: es) r).1.length + 1 - 1) 0 =
            (b :: c :: es).getD (es.length + 1) 0
        rw [Nat.add_sub_cancel, hlen]
        change (ruffiniComplex (b :: c :: es) r).1.getD es.length 0 =
          (b :: c :: es).getD (es.length + 1) 0
        rw [hlen] at ih'
        exact ih'

private theorem cPoly_root_count_le (n : Nat) :
    ∀ (p : List CComplex) (zs : List CComplex),
      p.length = n + 1 → p.getD n 0 ≠ 0 →
      zs.Nodup → (∀ z ∈ zs, evalComplexPoly p z = 0) →
      zs.length ≤ n := by
  induction n with
  | zero =>
    intro p zs hlen hlast _ hroots
    cases p with
    | nil => exact absurd hlen (by decide)
    | cons a as =>
      cases as with
      | cons _ _ => exact absurd (Nat.succ.inj hlen) (Nat.succ_ne_zero _)
      | nil =>
        cases zs with
        | nil => exact Nat.le_refl 0
        | cons z _ =>
          have hz := hroots z (List.mem_cons_self ..)
          change CComplex.cAdd a (CComplex.cMul z CComplex.zero) = 0 at hz
          rw [CComplex.cMul_zero, CComplex.cAdd_zero] at hz
          exact absurd hz hlast
  | succ n ih =>
    intro p zs hlen hlast hnodup hroots
    cases zs with
    | nil => exact Nat.zero_le _
    | cons r rest =>
      have hnd : r ∉ rest ∧ rest.Nodup := List.nodup_cons.mp hnodup
      have hr0 : evalComplexPoly p r = 0 := hroots r (List.mem_cons_self ..)
      let q := (ruffiniComplex p r).1
      have hqLen : q.length = n + 1 := by
        dsimp [q]; rw [ruffiniComplex_length, hlen]; rfl
      have hqLast : q.getD n 0 ≠ 0 := by
        have h := ruffiniComplex_last p r
          (hlen ▸ Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
        change q.getD (q.length - 1) 0 = p.getD (p.length - 1) 0 at h
        rw [hqLen, hlen, Nat.add_sub_cancel, Nat.add_sub_cancel] at h
        rw [h]; exact hlast
      have hqRoots : ∀ z ∈ rest, evalComplexPoly q z = 0 := by
        intro z hz
        have hpz : evalComplexPoly p z = 0 := hroots z (List.mem_cons_of_mem r hz)
        have hrf := ruffiniComplex_eval p r z
        rw [ruffiniComplex_rem, hpz, hr0, cc_add_zero] at hrf
        rcases CComplex.cMul_eq_zero_iff.mp hrf.symm with hzr | hqz
        · have heq : z = r := Prod.ext
            (CReal.sub_eq_zero_iff.mp (congrArg Prod.fst hzr))
            (CReal.sub_eq_zero_iff.mp (congrArg Prod.snd hzr))
          exact absurd (heq ▸ hz) hnd.1
        · exact hqz
      exact Nat.succ_le_succ (ih q rest hqLen hqLast hnd.2 hqRoots)

/-- **Degree Bound on Complex Roots:** a nonzero normalized `FmpzPoly` `P` has at most
`P.length - 1` distinct roots in `ℂ`. -/
theorem evalZPolyC_root_count_le_deg {P : FmpzPoly} (hn : zPolyIsNormal P) (hne : P ≠ [])
    {zs : List CComplex} (hnd : zs.Nodup) (hroots : ∀ z ∈ zs, evalZPolyC P z = (0, 0)) :
    zs.length ≤ P.length - 1 := by
  let pC := P.map fun c : Int => CComplex.ofRat (c : Rat)
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  have hltP : P.length - 1 < P.length := Nat.sub_lt hpos Nat.zero_lt_one
  have hlen : pC.length = (P.length - 1) + 1 :=
    (List.length_map _).trans (Nat.sub_add_cancel hpos).symm
  have hlastZ : P.getD (P.length - 1) 0 ≠ 0 := zPolyIsNormal_last_ne_zero hn hne
  have hlastC : pC.getD (P.length - 1) 0 ≠ 0 := by
    rw [list_getD_lt ((List.length_map _).symm ▸ hltP)]
    dsimp only [pC]; rw [List.getElem_map]
    intro h0
    have h2 : (P[P.length - 1]'hltP : Rat) = 0 := CReal.ofRat_inj.mp (congrArg Prod.fst h0)
    have h3 : P[P.length - 1]'hltP = 0 :=
      Rat.intCast_inj.mp (h2.trans (show (0 : Rat) = ((0 : Int) : Rat) from rfl))
    rw [list_getD_lt hltP] at hlastZ
    exact hlastZ h3
  exact cPoly_root_count_le (P.length - 1) pC zs hlen hlastC hnd fun z hz => by
    have := hroots z hz; rwa [evalZPolyC_eq_evalZPolyComplex] at this

/-- **Root-Set Completeness at Full Degree:** `deg P` pairwise-distinct roots of `P` exhaust ALL
complex roots of `P`. -/
theorem evalZPolyC_roots_complete_of_deg {P : FmpzPoly} (hn : zPolyIsNormal P) (hne : P ≠ [])
    {zs : List CComplex} (hnd : zs.Nodup) (hlen : zs.length = P.length - 1)
    (hroots : ∀ z ∈ zs, evalZPolyC P z = (0, 0)) :
    ∀ w : CComplex, evalZPolyC P w = (0, 0) → w ∈ zs := by
  intro w hw
  apply Classical.byContradiction; intro hnot
  have hnd' : (w :: zs).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hr' : ∀ z ∈ w :: zs, evalZPolyC P z = (0, 0) := by
    intro z hz; rcases List.mem_cons.mp hz with rfl | hmem
    · exact hw
    · exact hroots z hmem
  have hle := evalZPolyC_root_count_le_deg hn hne hnd' hr'
  rw [List.length_cons, hlen] at hle
  exact Nat.not_succ_le_self _ hle

/-! ## 3. Squarefree Simple-Root Theorem (`zPoly_sqfree_simple_roots`) -/

private theorem zPolyDeriv_isNormal (P : FmpzPoly) : zPolyIsNormal (zPolyDeriv P) := by
  cases P with
  | nil => rfl
  | cons _ _ => exact zPolyIsNormal_normalise _

private theorem qPolyDeriv_isNormal (p : FmpqPoly) : qPolyIsNormal (qPolyDeriv p) := by
  cases p with
  | nil => exact qPolyIsNormal_nil
  | cons _ _ => exact qPolyIsNormal_normalise _

private theorem zPolyToQ_isNormal {P : FmpzPoly} (hn : zPolyIsNormal P) :
    qPolyIsNormal (zPolyToQ P) := by
  unfold qPolyIsNormal; rw [zPolyToQ_normalise, ← hn]

private theorem zPolyToQ_getD (P : FmpzPoly) (i : Nat) :
    (zPolyToQ P).getD i 0 = (P.getD i 0 : Rat) := by
  unfold zPolyToQ
  by_cases hi : i < P.length
  · rw [list_getD_lt ((List.length_map _).symm ▸ hi), List.getElem_map, list_getD_lt hi]
  · have hle := Nat.le_of_not_lt hi
    rw [list_getD_eq_zero_of_le ((List.length_map _).symm ▸ hle), list_getD_eq_zero_of_le hle]; rfl

private theorem qPolyDeriv_zPolyToQ (P : FmpzPoly) :
    qPolyDeriv (zPolyToQ P) = zPolyToQ (zPolyDeriv P) := by
  apply qPoly_eq_of_normal_getD (qPolyDeriv_isNormal _) (zPolyToQ_isNormal (zPolyDeriv_isNormal P))
  intro i
  rw [qPolyDeriv_getD, zPolyToQ_getD, zPolyToQ_getD, zPolyDeriv_getD,
    Rat.intCast_mul, rat_intCast_natCast]

private theorem qPolyDeriv_ne_nil {p : FmpqPoly} (hn : qPolyIsNormal p) (hlen : 2 ≤ p.length) :
    qPolyDeriv p ≠ [] ∧ (qPolyDeriv p).length < p.length := by
  cases p with
  | nil => exact absurd hlen (by decide)
  | cons a cs =>
    cases cs with
    | nil => exact absurd (Nat.le_of_succ_le_succ hlen) (Nat.not_succ_le_zero _)
    | cons b ds =>
      have hlast := qPolyIsNormal_last_ne_zero hn (List.cons_ne_nil a _)
      have hdg : (qPolyDeriv (a :: b :: ds)).getD ds.length 0 ≠ 0 := by
        rw [qPolyDeriv_getD]
        exact rat_mul_ne_zero (rat_natCast_ne_zero (Nat.succ_ne_zero ds.length)) hlast
      refine ⟨fun h0 => hdg (by rw [h0]; rfl), ?_⟩
      unfold qPolyDeriv
      have hle := qPolyNormalise_length_le (qPolyDerivAux 1 (b :: ds))
      have haux : ∀ (idx : Nat) (l : FmpqPoly), (qPolyDerivAux idx l).length = l.length := by
        intro idx l; induction l generalizing idx with
        | nil => rfl
        | cons _ _ ih => exact congrArg (· + 1) (ih (idx + 1))
      rw [haux] at hle
      exact Nat.lt_succ_of_le hle

private theorem qPoly_xgcd_exists (a b : FmpqPoly) :
    ∃ g s t : FmpqPoly, qPolyXgcdSpec g s t a b :=
  ⟨(qPolyXgcdRef a b).1, (qPolyXgcdRef a b).2.1, (qPolyXgcdRef a b).2.2, qPolyXgcdRef_spec a b⟩

private theorem qPolyDivides_mul_right' {d a : FmpqPoly} (b : FmpqPoly) (h : qPolyDivides d a) :
    qPolyDivides d (qPolyMul a b) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨qPolyMul b q, ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z
  have h1 := congrArg (fun p => evalQPolyComplex p z) hq
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at h1
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul,
    evalQPolyComplex_mul, h1, CComplex.cMul_comm, ← CComplex.cMul_assoc]

private theorem qPolyDivides_coprime_mul {a b c : FmpqPoly}
    (hcop : ∃ s t : FmpqPoly, qPolyOne = qPolyAdd (qPolyMul s a) (qPolyMul t b))
    (hdiv : qPolyDivides a (qPolyMul b c)) : qPolyDivides a c := by
  obtain ⟨s, t, hst⟩ := hcop; obtain ⟨q, hq⟩ := hdiv
  refine ⟨qPolyAdd (qPolyMul s c) (qPolyMul t q), ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z
  have h1 := congrArg (fun p => evalQPolyComplex p z) hst
  have h2 := congrArg (fun p => evalQPolyComplex p z) hq
  rw [evalQPolyComplex_one, evalQPolyComplex_add, evalQPolyComplex_mul,
    evalQPolyComplex_mul] at h1
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul] at h2
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_add,
    evalQPolyComplex_mul, evalQPolyComplex_mul]
  calc evalQPolyComplex c z
      = CComplex.cMul 1 (evalQPolyComplex c z) := (cc_one_mul _).symm
    _ = CComplex.cMul
          (CComplex.cAdd (CComplex.cMul (evalQPolyComplex s z) (evalQPolyComplex a z))
            (CComplex.cMul (evalQPolyComplex t z) (evalQPolyComplex b z)))
          (evalQPolyComplex c z) := by rw [h1]
    _ = CComplex.cAdd
          (CComplex.cMul (CComplex.cMul (evalQPolyComplex s z) (evalQPolyComplex c z))
            (evalQPolyComplex a z))
          (CComplex.cMul (evalQPolyComplex t z)
            (CComplex.cMul (evalQPolyComplex b z) (evalQPolyComplex c z))) := by
          rw [CComplex.cAdd_cMul, cc_mul_right_comm, CComplex.cMul_assoc (evalQPolyComplex t z)]
    _ = CComplex.cMul
          (CComplex.cAdd (CComplex.cMul (evalQPolyComplex s z) (evalQPolyComplex c z))
            (CComplex.cMul (evalQPolyComplex t z) (evalQPolyComplex q z)))
          (evalQPolyComplex a z) := by
          rw [h2, CComplex.cAdd_cMul, ← CComplex.cMul_assoc]

private theorem qPolyDivides_coprime_both {a b c : FmpqPoly}
    (hcop : ∃ s t : FmpqPoly, qPolyOne = qPolyAdd (qPolyMul s a) (qPolyMul t b))
    (ha : qPolyDivides a c) (hb : qPolyDivides b c) : qPolyDivides (qPolyMul a b) c := by
  obtain ⟨qa, hqa⟩ := ha; obtain ⟨qb, hqb⟩ := hb
  have hbc : qPolyDivides b (qPolyMul a qa) := by
    refine ⟨qb, ?_⟩
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
    intro z
    have e1 := congrArg (fun p => evalQPolyComplex p z) hqa
    have e2 := congrArg (fun p => evalQPolyComplex p z) hqb
    rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at e1 e2
    rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul,
      ← e2, e1, CComplex.cMul_comm]
  have hcop' : ∃ s t : FmpqPoly, qPolyOne = qPolyAdd (qPolyMul s b) (qPolyMul t a) := by
    obtain ⟨s, t, hst⟩ := hcop
    refine ⟨t, s, ?_⟩
    apply qPoly_eq_of_normal_evalC qPolyIsNormal_one (qPolyIsNormal_add _ _)
    intro z
    have h1 := congrArg (fun p => evalQPolyComplex p z) hst
    rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul] at h1 ⊢
    rw [h1]; exact CComplex.cAdd_comm _ _
  obtain ⟨u, hu⟩ := qPolyDivides_coprime_mul hcop' hbc
  refine ⟨u, ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z
  have h1 := congrArg (fun p => evalQPolyComplex p z) hqa
  have h2 := congrArg (fun p => evalQPolyComplex p z) hu
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at h1 h2
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul, h1, h2,
    CComplex.cMul_assoc, CComplex.cMul_comm (evalQPolyComplex b z)]

private def qPolyPow (p : FmpqPoly) : Nat → FmpqPoly
  | 0 => qPolyOne
  | n + 1 => qPolyMul p (qPolyPow p n)

private theorem qPolyPow_isNormal (p : FmpqPoly) (n : Nat) : qPolyIsNormal (qPolyPow p n) := by
  cases n with | zero => exact qPolyIsNormal_one | succ _ => exact qPolyIsNormal_mul _ _

private theorem qPolyPow_ne_nil {p : FmpqPoly} (hp : qPolyIsNormal p) (hne : p ≠ []) (n : Nat) :
    qPolyPow p n ≠ [] := by
  induction n with
  | zero => exact List.cons_ne_nil 1 []
  | succ k ih =>
    have hlen := qPolyMul_length_eq hp (qPolyPow_isNormal p k) hne ih
    intro h0; change qPolyMul p (qPolyPow p k) = [] at h0; rw [h0] at hlen
    exact Nat.ne_of_gt
      (nat_add_sub_one_pos (List.length_pos_iff.mpr hne) (List.length_pos_iff.mpr ih)) hlen.symm

private theorem qPolyPow_length {p : FmpqPoly} (hp : qPolyIsNormal p) (hne : p ≠ []) (n : Nat) :
    (qPolyPow p n).length = n * (p.length - 1) + 1 := by
  induction n with
  | zero => change 1 = 0 * (p.length - 1) + 1; rw [Nat.zero_mul]
  | succ k ih =>
    have hlen := qPolyMul_length_eq hp (qPolyPow_isNormal p k) hne (qPolyPow_ne_nil hp hne k)
    change (qPolyMul p (qPolyPow p k)).length = _
    rw [hlen, ih, ← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul,
      Nat.add_assoc, Nat.sub_add_cancel (List.length_pos_iff.mpr hne), Nat.add_comm]

private theorem qPolyPow_coprime {a b : FmpqPoly} (n : Nat)
    (hcop : ∃ s t : FmpqPoly, qPolyOne = qPolyAdd (qPolyMul s a) (qPolyMul t b)) :
    ∃ s t : FmpqPoly, qPolyOne = qPolyAdd (qPolyMul s (qPolyPow a n)) (qPolyMul t b) := by
  induction n with
  | zero =>
    refine ⟨qPolyOne, [], ?_⟩
    apply qPoly_eq_of_normal_evalC qPolyIsNormal_one (qPolyIsNormal_add _ _)
    intro z
    change evalQPolyComplex qPolyOne z =
      evalQPolyComplex (qPolyAdd (qPolyMul qPolyOne qPolyOne) (qPolyMul [] b)) z
    rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
      evalQPolyComplex_one, evalQPolyComplex_nil, cc_mul_one, cc_zero_mul, cc_add_zero]
  | succ k ih =>
    obtain ⟨s1, t1, h1⟩ := hcop; obtain ⟨s2, t2, h2⟩ := ih
    refine ⟨qPolyMul s1 s2, qPolyAdd (qPolyMul (qPolyMul s1 a) t2) t1, ?_⟩
    apply qPoly_eq_of_normal_evalC qPolyIsNormal_one (qPolyIsNormal_add _ _)
    intro z
    have e1 := congrArg (fun p => evalQPolyComplex p z) h1
    have e2 := congrArg (fun p => evalQPolyComplex p z) h2
    rw [evalQPolyComplex_one, evalQPolyComplex_add, evalQPolyComplex_mul,
      evalQPolyComplex_mul] at e1 e2
    change evalQPolyComplex qPolyOne z =
      evalQPolyComplex (qPolyAdd (qPolyMul (qPolyMul s1 s2) (qPolyMul a (qPolyPow a k)))
        (qPolyMul (qPolyAdd (qPolyMul (qPolyMul s1 a) t2) t1) b)) z
    rw [evalQPolyComplex_one, evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
      evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_add, evalQPolyComplex_mul,
      evalQPolyComplex_mul]
    calc (1 : CComplex)
        = CComplex.cAdd (CComplex.cMul (evalQPolyComplex s1 z) (evalQPolyComplex a z))
            (CComplex.cMul (evalQPolyComplex t1 z) (evalQPolyComplex b z)) := e1
      _ = CComplex.cAdd
            (CComplex.cMul (CComplex.cMul (evalQPolyComplex s1 z) (evalQPolyComplex a z)) 1)
            (CComplex.cMul (evalQPolyComplex t1 z) (evalQPolyComplex b z)) := by
            rw [cc_mul_one]
      _ = CComplex.cAdd
            (CComplex.cMul (CComplex.cMul (evalQPolyComplex s1 z) (evalQPolyComplex a z))
              (CComplex.cAdd (CComplex.cMul (evalQPolyComplex s2 z)
                (evalQPolyComplex (qPolyPow a k) z))
                (CComplex.cMul (evalQPolyComplex t2 z) (evalQPolyComplex b z))))
            (CComplex.cMul (evalQPolyComplex t1 z) (evalQPolyComplex b z)) := by rw [← e2]
      _ = _ := by
            rw [CComplex.cMul_cAdd, CComplex.cAdd_cMul, CComplex.cAdd_assoc, cc_mul_swap2,
              ← CComplex.cMul_assoc (CComplex.cMul (evalQPolyComplex s1 z)
                (evalQPolyComplex a z))]

private theorem qPolyPow_deriv_divides (f : FmpqPoly) (k : Nat) (hk : 1 ≤ k) :
    qPolyDivides (qPolyPow f (k - 1)) (qPolyDeriv (qPolyPow f k)) := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ m =>
    clear hk
    rw [Nat.add_sub_cancel]
    induction m with
    | zero => exact qPolyDivides_one _
    | succ j ih =>
      change qPolyDivides (qPolyPow f (j + 1)) (qPolyDeriv (qPolyMul f (qPolyPow f (j + 1))))
      rw [qPolyDeriv_mul]
      apply qPolyDivides_add
      · exact ⟨qPolyDeriv f, (qPolyIsNormal_mul _ _).symm⟩
      · obtain ⟨q, hq⟩ := ih
        refine ⟨q, ?_⟩
        apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
        intro z
        have h1 := congrArg (fun p => evalQPolyComplex p z) hq
        rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at h1
        change evalQPolyComplex (qPolyNormalise (qPolyMul f (qPolyDeriv (qPolyPow f (j + 1))))) z =
          evalQPolyComplex (qPolyMul q (qPolyMul f (qPolyPow f j))) z
        rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul,
          evalQPolyComplex_mul, h1, cc_mul_left_comm, ← CComplex.cMul_assoc]

private theorem qPoly_exists_irred_factor (D : FmpqPoly) (hD : qPolyIsNormal D)
    (hD2 : 2 ≤ D.length) :
    ∃ F : FmpqPoly, qPolyIsNormal F ∧ 2 ≤ F.length ∧ qPolyDivides F D ∧
      ∀ A : FmpqPoly, qPolyIsNormal A → qPolyDivides A F →
        A.length ≤ 1 ∨ A.length = F.length := by
  suffices h : ∀ (n : Nat) (D : FmpqPoly), D.length ≤ n → qPolyIsNormal D → 2 ≤ D.length →
      ∃ F : FmpqPoly, qPolyIsNormal F ∧ 2 ≤ F.length ∧ qPolyDivides F D ∧
        ∀ A : FmpqPoly, qPolyIsNormal A → qPolyDivides A F →
          A.length ≤ 1 ∨ A.length = F.length from
    h D.length D (Nat.le_refl _) hD hD2
  intro n; induction n with
  | zero => intro _ h1 _ h2; exact absurd (Nat.le_trans h2 h1) (by decide)
  | succ k ih =>
    intro D hlen hD hD2
    by_cases hirr : ∀ A : FmpqPoly, qPolyIsNormal A → qPolyDivides A D →
        A.length ≤ 1 ∨ A.length = D.length
    · exact ⟨D, hD, hD2, qPolyDivides_self D, hirr⟩
    · have hex : ∃ A : FmpqPoly, qPolyIsNormal A ∧ qPolyDivides A D ∧
          2 ≤ A.length ∧ A.length < D.length := by
        apply Classical.byContradiction; intro hno; apply hirr; intro A hA hAD
        have hDne : D ≠ [] := fun h0 => by subst h0; exact absurd hD2 (by decide)
        have hle := qPolyDivides_length_le hA hD hDne hAD
        by_cases h1 : A.length ≤ 1
        · exact Or.inl h1
        · by_cases h2 : A.length = D.length
          · exact Or.inr h2
          · exact False.elim (hno ⟨A, hA, hAD, Nat.lt_of_not_le h1, Nat.lt_of_le_of_ne hle h2⟩)
      obtain ⟨A, hA, hAD, hA2, hAlt⟩ := hex
      obtain ⟨F, hF, hF2, hFA, hFir⟩ :=
        ih A (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hAlt hlen)) hA hA2
      exact ⟨F, hF, hF2, qPolyDivides_trans hFA hAD, hFir⟩

private theorem qPoly_irred_coprime_of_not_dvd {F A : FmpqPoly}
    (hF : qPolyIsNormal F) (hF2 : 2 ≤ F.length)
    (hFir : ∀ B : FmpqPoly, qPolyIsNormal B → qPolyDivides B F →
      B.length ≤ 1 ∨ B.length = F.length)
    (hndvd : ¬ qPolyDivides F A) :
    ∃ s t : FmpqPoly, qPolyOne = qPolyAdd (qPolyMul s F) (qPolyMul t A) := by
  obtain ⟨g, s, t, hspec⟩ := qPoly_xgcd_exists F A
  have hg : qPolyIsNormal g := hspec.1.1
  have hgF : qPolyDivides g F := hspec.1.2.2.1
  have hgA : qPolyDivides g A := hspec.1.2.2.2.1
  have hbez : qPolyAdd (qPolyMul s F) (qPolyMul t A) = g := hspec.2.2.2
  have hFne : F ≠ [] := fun h0 => by subst h0; exact absurd hF2 (by decide)
  have hmon : qPolyIsMonic g :=
    hspec.1.2.1.resolve_left fun h => hFne (hF.trans h.1)
  rcases hFir g hg hgF with hlen1 | hlenF
  · have hg1 : g = qPolyOne := by
      cases hgc : g with
      | nil => exact absurd hgc hmon.2.1
      | cons c cs =>
        cases cs with
        | cons _ _ =>
          rw [hgc] at hlen1
          exact absurd (Nat.le_of_succ_le_succ hlen1) (Nat.not_succ_le_zero _)
        | nil =>
          have hld := qPolyLead_eq_getD hmon.1 hmon.2.1
          rw [hmon.2.2, hgc] at hld
          exact congrArg (· :: []) hld.symm
    exact ⟨s, t, hg1 ▸ hbez.symm⟩
  · obtain ⟨q, hq⟩ := hgF
    let qn := qPolyNormalise q
    have hqnNorm : qPolyIsNormal qn := qPolyIsNormal_normalise q
    have hqMul : F = qPolyMul qn g := by
      rw [hF, hq]
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
      intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_normalise]
    have hqnNe : qn ≠ [] := fun h0 => by
      rw [h0] at hqMul; exact hFne hqMul
    have hlenM := qPolyMul_length_eq hqnNorm hg hqnNe hmon.2.1
    rw [← hqMul, hlenF] at hlenM
    have hqn1 : qn.length = 1 := by
      have hposF : 1 ≤ F.length := List.length_pos_iff.mpr hFne
      have h1 : F.length + 1 = F.length + qn.length := by
        rw [Nat.add_comm F.length qn.length,
          ← Nat.sub_add_cancel (Nat.le_trans hposF (Nat.le_add_left F.length qn.length)),
          ← hlenM]
      exact (Nat.add_left_cancel h1).symm
    have hFg : qPolyDivides F g := by
      cases hqnc : qn with
      | nil => exact absurd hqnc hqnNe
      | cons c cs =>
        cases cs with
        | cons _ _ => rw [hqnc] at hqn1; exact absurd (Nat.succ.inj hqn1) (Nat.succ_ne_zero _)
        | nil =>
          have hc : c ≠ 0 := by
            have := qPolyIsNormal_last_ne_zero hqnNorm hqnNe
            rw [hqnc] at this; exact this
          have hsc : F = qPolyScale c g := by
            rw [hqMul, hqnc]
            apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_scale _ _)
            intro z
            rw [evalQPolyComplex_mul, evalQPolyComplex_singleton, evalQPolyComplex_scale]
          rw [hsc]; exact (qPolyDivides_scale_left hc).mpr (qPolyDivides_self g)
    exact absurd (qPolyDivides_trans hFg hgA) hndvd

private theorem qPoly_factor_pow (F A : FmpqPoly) (hF : qPolyIsNormal F) (hF2 : 2 ≤ F.length)
    (hA : qPolyIsNormal A) (hAne : A ≠ []) :
    ∃ (k : Nat) (A0 : FmpqPoly), qPolyIsNormal A0 ∧ A0 ≠ [] ∧
      ¬ qPolyDivides F A0 ∧ A = qPolyMul (qPolyPow F k) A0 := by
  suffices h : ∀ (n : Nat) (A : FmpqPoly), A.length ≤ n → qPolyIsNormal A → A ≠ [] →
      ∃ (k : Nat) (A0 : FmpqPoly), qPolyIsNormal A0 ∧ A0 ≠ [] ∧
        ¬ qPolyDivides F A0 ∧ A = qPolyMul (qPolyPow F k) A0 from
    h A.length A (Nat.le_refl _) hA hAne
  intro n; induction n with
  | zero =>
    intro A hlen _ hne
    exact absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)) hne
  | succ m ih =>
    intro A hlen hA hAne
    by_cases hdvd : qPolyDivides F A
    · obtain ⟨q, hq⟩ := hdvd
      let qn := qPolyNormalise q
      have hqn : qPolyIsNormal qn := qPolyIsNormal_normalise q
      have hAeq : A = qPolyMul qn F := by
        rw [hA, hq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
        intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_normalise]
      have hqnNe : qn ≠ [] := fun h0 => by rw [h0] at hAeq; exact hAne hAeq
      have hFne : F ≠ [] := fun h0 => by subst h0; exact absurd hF2 (by decide)
      have hlenM := qPolyMul_length_eq hqn hF hqnNe hFne
      rw [← hAeq] at hlenM
      have hqnLe : qn.length ≤ m :=
        Nat.le_of_succ_le_succ
          (Nat.le_trans (hlenM ▸ Nat.le_sub_of_add_le (Nat.add_le_add_left hF2 qn.length)) hlen)
      obtain ⟨k, A0, hA0, hA0ne, hnd, hqnEq⟩ := ih qn hqnLe hqn hqnNe
      refine ⟨k + 1, A0, hA0, hA0ne, hnd, ?_⟩
      apply qPoly_eq_of_normal_evalC hA (qPolyIsNormal_mul _ _)
      intro z
      have e1 := congrArg (fun p => evalQPolyComplex p z) hAeq
      have e2 := congrArg (fun p => evalQPolyComplex p z) hqnEq
      rw [evalQPolyComplex_mul] at e1 e2
      change evalQPolyComplex A z =
        evalQPolyComplex (qPolyMul (qPolyMul F (qPolyPow F k)) A0) z
      rw [evalQPolyComplex_mul, evalQPolyComplex_mul, e1, e2,
        CComplex.cMul_comm _ (evalQPolyComplex F z), ← CComplex.cMul_assoc]
    · refine ⟨0, A, hA, hAne, hdvd, ?_⟩
      apply qPoly_eq_of_normal_evalC hA (qPolyIsNormal_mul _ _)
      intro z
      change evalQPolyComplex A z = evalQPolyComplex (qPolyMul qPolyOne A) z
      rw [evalQPolyComplex_mul, evalQPolyComplex_one]
      exact (cc_one_mul _).symm

private theorem qPoly_clear_denoms (H : FmpqPoly) (hH : qPolyIsNormal H) (hHne : H ≠ []) :
    ∃ (Hz : FmpzPoly) (α : Rat), α ≠ 0 ∧ zPolyIsPrimitive Hz ∧
      H = qPolyScale α (zPolyToQ Hz) := by
  have hex : ∀ (l : FmpqPoly), ∃ (d : Nat) (zs : FmpzPoly), 0 < d ∧
      l = zs.map fun c : Int => (c : Rat) / (d : Rat) := by
    intro l; induction l with
    | nil => exact ⟨1, [], Nat.zero_lt_one, rfl⟩
    | cons r rs ih =>
      obtain ⟨d, zs, hd, hrs⟩ := ih
      refine ⟨r.den * d, (r.num * (d : Int)) :: zs.map (fun c => c * (r.den : Int)),
        Nat.mul_pos r.den_pos hd, ?_⟩
      rw [List.map_cons, List.map_map]
      congr 1
      · have hdn : (d : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.ne_of_gt hd)
        rw [Rat.intCast_mul, rat_intCast_natCast, Rat.natCast_mul, Rat.div_def, Rat.inv_mul_rev,
          Rat.mul_comm (d : Rat)⁻¹ (r.den : Rat)⁻¹, r_mul_swap2, Rat.mul_inv_cancel _ hdn,
          Rat.mul_one, ← Rat.div_def, ← Rat.mkRat_eq_div, Rat.mkRat_self]
      · rw [hrs]; apply List.map_congr_left; intro c _
        have hrd : (r.den : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.ne_of_gt r.den_pos)
        dsimp only [Function.comp]
        rw [Rat.intCast_mul, rat_intCast_natCast, Rat.natCast_mul, Rat.div_def, Rat.div_def,
          Rat.inv_mul_rev, r_mul_swap2, Rat.mul_inv_cancel _ hrd, Rat.mul_one]
  obtain ⟨d, zs, hd, hzs⟩ := hex H
  have hEq : H = qPolyOfZPoly zs d := by rw [hH, hzs]; rfl
  have hzsN : zPolyNormalise zs ≠ [] := fun h0 => hHne <| by
    rw [hEq]
    apply qPoly_eq_of_normal_evalC (qPolyOfZPoly_isNormal _ _) qPolyIsNormal_nil
    intro z
    rw [evalQPolyComplex_ofZPoly, ← evalZPolyComplex_normalise, h0]
    exact cc_mul_zero _
  let Hz := zPolyPrimitivePart zs
  have hpr := zPolyPrimitivePart_props hzsN
  have hsc := zPolyScale_content_primitivePart zs; dsimp only at hsc
  let c : Int := if zPolyLead zs < 0 then -(zPolyContent zs : Int) else (zPolyContent zs : Int)
  have hcpos : 0 < zPolyContent zs := zPolyContent_pos hzsN
  have hcnz : c ≠ 0 := by
    dsimp only [c]; split
    · exact Int.neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hcpos))
    · exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hcpos)
  have hα : (c : Rat) / (d : Rat) ≠ 0 := by
    rw [Rat.div_def]
    exact rat_mul_ne_zero (rat_intCast_ne_zero hcnz)
      (rat_inv_ne_zero (rat_natCast_ne_zero (Nat.ne_of_gt hd)))
  refine ⟨Hz, (c : Rat) / (d : Rat), hα, hpr.1, ?_⟩
  rw [hEq]
  apply qPoly_eq_of_normal_evalC (qPolyOfZPoly_isNormal _ _) (qPolyIsNormal_scale _ _)
  intro z
  rw [evalQPolyComplex_ofZPoly, evalQPolyComplex_scale, ← evalZPolyComplex_eq_evalQPolyComplex]
  have h1 := congrArg (fun p => evalZPolyComplex p z) hsc
  rw [evalZPolyComplex_scale, evalZPolyComplex_normalise] at h1
  rw [← h1]
  change CComplex.cMul (CComplex.ofRat (1 / ((d : Int) : Rat)))
      (CComplex.cMul (CComplex.ofRat (c : Rat)) (evalZPolyComplex Hz z)) = _
  rw [← CComplex.cMul_assoc, ← CComplex.ofRat_mul,
    rat_intCast_natCast, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]

/-- **Squarefree Simple-Root Theorem:** if `P ≠ []` is normalized, `G = gcd(P, P')`, and
`Rad * G = P` with `Rad` normalized, then `Rad` has only simple complex roots
(`ZPolySimpleRoots`). -/
theorem zPoly_sqfree_simple_roots {P G Rad : FmpzPoly}
    (hPnorm : zPolyIsNormal P) (hPne : P ≠ [])
    (hG : zPolyIsGcd G P (zPolyDeriv P))
    (hRadNorm : zPolyIsNormal Rad) (hdiv : zPolyMul Rad G = P) :
    ZPolySimpleRoots Rad := by
  intro z hrz hdz
  have hRadNe : Rad ≠ [] := fun h0 => by rw [h0] at hdiv; exact hPne (hdiv.symm.trans rfl)
  have hGne : G ≠ [] := fun h0 => by rw [h0, zPolyMul_zero] at hdiv; exact hPne hdiv.symm
  let qP := zPolyToQ P; let qG := zPolyToQ G; let qR := zPolyToQ Rad
  have hqP : qPolyIsNormal qP := zPolyToQ_isNormal hPnorm
  have hqG : qPolyIsNormal qG := zPolyToQ_isNormal hG.1
  have hqR : qPolyIsNormal qR := zPolyToQ_isNormal hRadNorm
  have hqGne : qG ≠ [] := fun h0 => hGne (List.map_eq_nil_iff.mp h0)
  have hqRne : qR ≠ [] := fun h0 => hRadNe (List.map_eq_nil_iff.mp h0)
  have hqPeq : qP = qPolyMul qR qG := by
    apply qPoly_eq_of_normal_evalC hqP (qPolyIsNormal_mul _ _)
    intro w
    have h1 := congrArg (fun p => evalZPolyComplex p w) hdiv
    rw [evalZPolyComplex_mul] at h1
    dsimp only [qP, qR, qG]
    rw [evalQPolyComplex_mul, ← evalZPolyComplex_eq_evalQPolyComplex,
      ← evalZPolyComplex_eq_evalQPolyComplex, ← evalZPolyComplex_eq_evalQPolyComplex]
    exact h1.symm
  obtain ⟨D, S, T, hxspec⟩ := qPoly_xgcd_exists qR (qPolyDeriv qR)
  have hD : qPolyIsNormal D := hxspec.1.1
  have hDR : qPolyDivides D qR := hxspec.1.2.2.1
  have hDR' : qPolyDivides D (qPolyDeriv qR) := hxspec.1.2.2.2.1
  have hbez := hxspec.2.2.2
  have hDz : evalQPolyComplex D z = 0 := by
    have h1 := congrArg (fun p => evalQPolyComplex p z) hbez
    rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul] at h1
    have hrC : evalQPolyComplex qR z = 0 := by
      dsimp [qR]; rw [← evalZPolyComplex_eq_evalQPolyComplex, ← evalZPolyC_eq_evalZPolyComplex]
      exact hrz
    have hdC : evalQPolyComplex (qPolyDeriv qR) z = 0 := by
      dsimp [qR]; rw [qPolyDeriv_zPolyToQ, ← evalZPolyComplex_eq_evalQPolyComplex,
        ← evalZPolyC_eq_evalZPolyComplex]
      exact hdz
    rw [hrC, hdC, cc_mul_zero, cc_mul_zero, cc_add_zero] at h1
    exact h1.symm
  have hDne : D ≠ [] := fun h0 => by
    obtain ⟨u, hu⟩ := hDR; rw [h0] at hu
    have : qPolyNormalise qR = [] := by
      rw [hu]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
      intro w; rw [evalQPolyComplex_mul, evalQPolyComplex_nil]; exact cc_mul_zero _
    rw [← hqR] at this; exact hqRne this
  have hD2 : 2 ≤ D.length := by
    cases hDc : D with
    | nil => exact absurd hDc hDne
    | cons c cs =>
      cases cs with
      | nil =>
        have hcnz : c ≠ 0 := by
          have := qPolyIsNormal_last_ne_zero hD hDne; rw [hDc] at this; exact this
        rw [hDc, evalQPolyComplex_singleton] at hDz
        exact absurd (CReal.ofRat_inj.mp (congrArg Prod.fst hDz)) hcnz
      | cons _ ds => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le ds.length))
  obtain ⟨F, hF, hF2, hFD, hFir⟩ := qPoly_exists_irred_factor D hD hD2
  have hFne : F ≠ [] := fun h0 => by subst h0; exact absurd hF2 (by decide)
  have hFR : qPolyDivides F qR := qPolyDivides_trans hFD hDR
  have hFR' : qPolyDivides F (qPolyDeriv qR) := qPolyDivides_trans hFD hDR'
  obtain ⟨m, R0, hR0, hR0ne, hFR0, hReq⟩ := qPoly_factor_pow F qR hF hF2 hqR hqRne
  obtain ⟨k, G0, hG0, hG0ne, hFG0, hGeq⟩ := qPoly_factor_pow F qG hF hF2 hqG hqGne
  have hm2 : 2 ≤ m := by
    cases m with
    | zero =>
      have : qR = R0 := by
        rw [hReq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) hR0
        intro w
        change evalQPolyComplex (qPolyMul qPolyOne R0) w = evalQPolyComplex R0 w
        rw [evalQPolyComplex_mul, evalQPolyComplex_one]; exact cc_one_mul _
      exact absurd (this ▸ hFR) hFR0
    | succ m' =>
      cases m' with
      | succ m'' => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m''))
      | zero =>
        have hReq1 : qR = qPolyMul F R0 := by
          rw [hReq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
          intro w
          change evalQPolyComplex (qPolyMul (qPolyMul F qPolyOne) R0) w =
            evalQPolyComplex (qPolyMul F R0) w
          rw [evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_mul,
            evalQPolyComplex_one, cc_mul_one]
        rw [hReq1, qPolyDeriv_mul] at hFR'
        have hFR'2 : qPolyDivides F (qPolyMul F (qPolyDeriv R0)) :=
          ⟨qPolyDeriv R0, by
            apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
            intro w
            rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul]
            exact CComplex.cMul_comm _ _⟩
        have hFF'R0 : qPolyDivides F (qPolyMul (qPolyDeriv F) R0) := by
          obtain ⟨u1, hu1⟩ := hFR'; obtain ⟨u2, hu2⟩ := hFR'2
          refine ⟨qPolySub u1 u2, ?_⟩
          apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
          intro w
          have e1 := congrArg (fun p => evalQPolyComplex p w) hu1
          have e2 := congrArg (fun p => evalQPolyComplex p w) hu2
          rw [evalQPolyComplex_normalise, evalQPolyComplex_add, evalQPolyComplex_mul,
            evalQPolyComplex_mul, evalQPolyComplex_mul] at e1
          rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul] at e2
          rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul,
            evalQPolyComplex_sub, CComplex.cSub_cMul, ← e1, ← e2,
            CComplex.cSub_eq_cAdd_cNeg, CComplex.cAdd_assoc, CComplex.cAdd_cNeg,
            CComplex.cAdd_zero]
        have hndF' : ¬ qPolyDivides F (qPolyDeriv F) := by
          intro hdivF'
          obtain ⟨hneF', hltF'⟩ := qPolyDeriv_ne_nil hF hF2
          exact Nat.not_le.mpr hltF'
            (qPolyDivides_length_le hF (qPolyDeriv_isNormal F) hneF' hdivF')
        have hcop := qPoly_irred_coprime_of_not_dvd hF hF2 hFir hndF'
        exact absurd (qPolyDivides_coprime_mul hcop hFF'R0) hFR0
  have hkm1 : 1 ≤ k + m := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans hm2 (Nat.le_add_left m k))
  have hkmS : k + m - 1 + 1 = k + m := Nat.sub_add_cancel hkm1
  let H := qPolyMul (qPolyPow F (k + m - 1)) G0
  have hHnorm : qPolyIsNormal H := qPolyIsNormal_mul _ _
  have hHne : H ≠ [] := by
    have hlen := qPolyMul_length_eq (qPolyPow_isNormal F (k + m - 1)) hG0
      (qPolyPow_ne_nil hF hFne (k + m - 1)) hG0ne
    intro h0; change qPolyMul (qPolyPow F (k + m - 1)) G0 = [] at h0; rw [h0] at hlen
    exact Nat.ne_of_gt
      (nat_add_sub_one_pos (List.length_pos_iff.mpr (qPolyPow_ne_nil hF hFne (k + m - 1)))
        (List.length_pos_iff.mpr hG0ne)) hlen.symm
  have hPfac : qP = qPolyMul (qPolyPow F (k + m)) (qPolyMul R0 G0) := by
    apply qPoly_eq_of_normal_evalC hqP (qPolyIsNormal_mul _ _)
    intro w
    have hpowAdd : ∀ a b : Nat, evalQPolyComplex (qPolyPow F (a + b)) w =
        CComplex.cMul (evalQPolyComplex (qPolyPow F a) w)
          (evalQPolyComplex (qPolyPow F b) w) := by
      intro a b; induction a with
      | zero =>
        rw [Nat.zero_add]
        change evalQPolyComplex (qPolyPow F b) w =
          CComplex.cMul (evalQPolyComplex qPolyOne w) (evalQPolyComplex (qPolyPow F b) w)
        rw [evalQPolyComplex_one]; exact (cc_one_mul _).symm
      | succ j ihj =>
        rw [Nat.succ_add]
        change evalQPolyComplex (qPolyMul F (qPolyPow F (j + b))) w =
          CComplex.cMul (evalQPolyComplex (qPolyMul F (qPolyPow F j)) w)
            (evalQPolyComplex (qPolyPow F b) w)
        rw [evalQPolyComplex_mul, evalQPolyComplex_mul, ihj, ← CComplex.cMul_assoc]
    have e1 := congrArg (fun p => evalQPolyComplex p w) hqPeq
    have e2 := congrArg (fun p => evalQPolyComplex p w) hReq
    have e3 := congrArg (fun p => evalQPolyComplex p w) hGeq
    rw [evalQPolyComplex_mul] at e1 e2 e3
    rw [e1, e2, e3, evalQPolyComplex_mul, evalQPolyComplex_mul, hpowAdd,
      cc_mul_swap2, CComplex.cMul_comm (evalQPolyComplex (qPolyPow F m) w)]
  have hHP : qPolyDivides H qP := by
    refine ⟨qPolyMul F R0, ?_⟩
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
    intro w
    have hpowS : evalQPolyComplex (qPolyPow F (k + m)) w =
        CComplex.cMul (evalQPolyComplex F w)
          (evalQPolyComplex (qPolyPow F (k + m - 1)) w) := by
      conv => lhs; rw [← hkmS]
      exact evalQPolyComplex_mul F (qPolyPow F (k + m - 1)) w
    have e1 := congrArg (fun p => evalQPolyComplex p w) hPfac
    rw [evalQPolyComplex_normalise, e1]
    dsimp [H]
    rw [evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_mul,
      evalQPolyComplex_mul, hpowS, cc_mul_swap2]
  have hFkmP' : qPolyDivides (qPolyPow F (k + m - 1)) (qPolyDeriv qP) := by
    rw [hPfac, qPolyDeriv_mul]
    apply qPolyDivides_add
    · exact qPolyDivides_mul_right' _ (qPolyPow_deriv_divides F (k + m) hkm1)
    · have hpowD : qPolyDivides (qPolyPow F (k + m - 1)) (qPolyPow F (k + m)) := by
        refine ⟨F, ?_⟩
        apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
        intro w
        rw [evalQPolyComplex_normalise, evalQPolyComplex_mul]
        conv => lhs; rw [← hkmS]
        exact evalQPolyComplex_mul F (qPolyPow F (k + m - 1)) w
      exact qPolyDivides_mul_right' _ hpowD
  have hG0P' : qPolyDivides G0 (qPolyDeriv qP) := by
    have hG0G : qPolyDivides G0 qG := ⟨qPolyPow F k, by rw [← hqG, hGeq]⟩
    have hGP' : qPolyDivides qG (qPolyDeriv qP) := by
      dsimp [qP, qG]; rw [qPolyDeriv_zPolyToQ]
      exact qPolyDivides_of_zPolyDivides hG.2.2.2.1
    exact qPolyDivides_trans hG0G hGP'
  have hcopFG0 := qPoly_irred_coprime_of_not_dvd hF hF2 hFir hFG0
  have hHP' : qPolyDivides H (qPolyDeriv qP) :=
    qPolyDivides_coprime_both (qPolyPow_coprime (k + m - 1) hcopFG0) hFkmP' hG0P'
  obtain ⟨Hz, α, hα, hHzPrim, hHeq⟩ := qPoly_clear_denoms H hHnorm hHne
  have hHzP : zPolyDivides Hz P :=
    zPolyDivides_of_qPolyDivides hHzPrim
      ((qPolyDivides_scale_left hα (d := zPolyToQ Hz) (a := qP)).mp (hHeq ▸ hHP))
  have hHzP' : zPolyDivides Hz (zPolyDeriv P) := by
    apply zPolyDivides_of_qPolyDivides hHzPrim
    have h1 := (qPolyDivides_scale_left hα (d := zPolyToQ Hz) (a := qPolyDeriv qP)).mp
      (hHeq ▸ hHP')
    rwa [qPolyDeriv_zPolyToQ] at h1
  have hHzG : zPolyDivides Hz G := hG.2.2.2.2 Hz hHzP hHzP'
  have hHG : qPolyDivides H qG := by
    rw [hHeq]
    exact (qPolyDivides_scale_left hα (d := zPolyToQ Hz) (a := qG)).mpr
      (qPolyDivides_of_zPolyDivides hHzG)
  have hleHG := qPolyDivides_length_le hHnorm hqG hqGne hHG
  have hHlen : H.length = (k + m - 1) * (F.length - 1) + G0.length := by
    have h1 := qPolyMul_length_eq (qPolyPow_isNormal F (k + m - 1)) hG0
      (qPolyPow_ne_nil hF hFne (k + m - 1)) hG0ne
    rw [qPolyPow_length hF hFne, Nat.add_right_comm, Nat.add_sub_cancel] at h1
    exact h1
  have hGlen : qG.length = k * (F.length - 1) + G0.length := by
    have h1 := qPolyMul_length_eq (qPolyPow_isNormal F k) hG0 (qPolyPow_ne_nil hF hFne k) hG0ne
    rw [← hGeq, qPolyPow_length hF hFne, Nat.add_right_comm, Nat.add_sub_cancel] at h1
    exact h1
  rw [hHlen, hGlen] at hleHG
  have hmul := Nat.le_of_add_le_add_right hleHG
  have hle_km : k + m - 1 ≤ k := Nat.le_of_mul_le_mul_right hmul (Nat.sub_pos_of_lt hF2)
  have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 2) hm2
  rw [Nat.add_sub_assoc hm1] at hle_km
  have h1m : 1 ≤ m - 1 := Nat.le_sub_of_add_le hm2
  exact Nat.not_succ_le_self k (Nat.le_trans (Nat.add_le_add_left h1m k) hle_km)

theorem zPoly_gcd_const_simple_roots {P G : FmpzPoly}
    (hPnorm : zPolyIsNormal P) (hPne : P ≠ [])
    (hG : zPolyIsGcd G P (zPolyDeriv P)) (hG1 : G.length ≤ 1) :
    ZPolySimpleRoots P := by
  have hGne : G ≠ [] := fun h0 => by
    obtain ⟨q, hq⟩ := hG.2.2.1; rw [h0, zPolyMul_zero] at hq
    rw [← hPnorm] at hq; exact hPne hq
  have hGpos : 0 < zPolyLead G := by
    rcases hG.2.1 with h0 | hpos; exact absurd h0 hGne; exact hpos
  have hGeq : G = [zPolyLead G] := by
    cases hGc : G with
    | nil => exact absurd hGc hGne
    | cons c cs =>
      cases cs with
      | cons _ _ =>
        rw [hGc] at hG1
        exact absurd (Nat.le_of_succ_le_succ hG1) (Nat.not_succ_le_zero _)
      | nil =>
        have hl : zPolyLead [c] = c := by
          have := zPolyLead_eq_getD (hGc ▸ hG.1) (List.cons_ne_nil c []); exact this
        rw [hl]
  let c := zPolyLead G
  obtain ⟨Rad, hRad⟩ := hG.2.2.1
  have hPeq : zPolyScale c Rad = P := by
    rw [hPnorm, hRad, hGeq]
    apply zPoly_eq_of_normal_evalC (zPolyIsNormal_scale _ _) (zPolyIsNormal_mul _ _)
    intro z
    rw [evalZPolyComplex_scale, evalZPolyComplex_mul]
    have h1 : evalZPolyComplex [c] z = CComplex.ofRat (c : Rat) := by
      change CComplex.cAdd (CComplex.ofRat (c : Rat)) (CComplex.cMul z CComplex.zero) = _
      rw [CComplex.cMul_zero, CComplex.cAdd_zero]
    rw [h1]; exact CComplex.cMul_comm _ _
  have hsimp := zPoly_sqfree_simple_roots hPnorm hPne hG (zPolyIsNormal_normalise Rad)
    (by rw [zPolyMul_normalise_left, ← hRad, ← hPnorm])
  intro z hpz hdz
  have hcC : CComplex.ofRat (c : Rat) ≠ 0 := fun h0 =>
    Rat.ne_of_gt (Rat.intCast_pos.mpr hGpos) (CReal.ofRat_inj.mp (congrArg Prod.fst h0))
  have hRz : evalZPolyC (zPolyNormalise Rad) z = (0, 0) := by
    rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_normalise]
    have h1 := congrArg (fun p => evalZPolyComplex p z) hPeq
    rw [evalZPolyComplex_scale, ← evalZPolyC_eq_evalZPolyComplex P, hpz] at h1
    rcases CComplex.cMul_eq_zero_iff.mp h1 with h | h
    · exact absurd h hcC
    · exact h
  have hRdz : evalZPolyC (zPolyDeriv (zPolyNormalise Rad)) z = (0, 0) := by
    have hP'eq : zPolyDeriv P = zPolyScale c (zPolyDeriv (zPolyNormalise Rad)) := by
      apply zPoly_eq_of_normal_getD (zPolyDeriv_isNormal P) (zPolyIsNormal_scale _ _)
      intro i
      rw [zPolyDeriv_getD, zPolyScale_getD, zPolyDeriv_getD, zPolyNormalise_getD]
      have hget := congrArg (fun p => p.getD (i + 1) 0) hPeq
      rw [zPolyScale_getD] at hget; rw [← hget, Int.mul_left_comm]
    have h1 := congrArg (fun p => evalZPolyComplex p z) hP'eq
    rw [evalZPolyComplex_scale, ← evalZPolyC_eq_evalZPolyComplex, hdz] at h1
    rw [evalZPolyC_eq_evalZPolyComplex]
    rcases CComplex.cMul_eq_zero_iff.mp h1.symm with h | h
    · exact absurd h hcC
    · exact h
  exact hsimp z hRz hRdz

theorem zPolyPrimitivePart_simple_roots {P : FmpzPoly} (h : ZPolySimpleRoots P) :
    ZPolySimpleRoots (zPolyPrimitivePart P) := by
  by_cases hN : zPolyNormalise P = []
  · exfalso
    have hP0 : evalZPolyC P (0, 0) = (0, 0) := by
      rw [evalZPolyC_eq_evalZPolyComplex, ← evalZPolyComplex_normalise, hN]; rfl
    have hD0 : zPolyDeriv P = [] := by
      apply zPoly_eq_of_normal_getD (zPolyDeriv_isNormal P) (show zPolyIsNormal [] from rfl)
      intro i; rw [zPolyDeriv_getD]
      have h0 : P.getD (i + 1) 0 = 0 := by
        have := zPolyNormalise_getD P (i + 1); rw [hN] at this; exact this.symm
      rw [h0, Int.mul_zero]; rfl
    exact h (0, 0) hP0 (by rw [hD0]; rfl)
  · have hsc := zPolyScale_content_primitivePart P; dsimp only at hsc
    let c : Int := if zPolyLead P < 0 then -(zPolyContent P : Int) else (zPolyContent P : Int)
    intro z hrz hdz
    have hpz : evalZPolyC P z = (0, 0) := by
      rw [evalZPolyC_eq_evalZPolyComplex] at hrz ⊢
      exact (zPolyPrimitivePart_root_iff z).mp hrz
    have hpdz : evalZPolyC (zPolyDeriv P) z = (0, 0) := by
      have hP'eq : zPolyDeriv P = zPolyScale c (zPolyDeriv (zPolyPrimitivePart P)) := by
        apply zPoly_eq_of_normal_getD (zPolyDeriv_isNormal P) (zPolyIsNormal_scale _ _)
        intro i
        rw [zPolyDeriv_getD, zPolyScale_getD, zPolyDeriv_getD]
        have hget := congrArg (fun p => p.getD (i + 1) 0) hsc
        rw [zPolyNormalise_getD, zPolyScale_getD] at hget; rw [← hget, Int.mul_left_comm]
      rw [hP'eq, evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_scale,
        ← evalZPolyC_eq_evalZPolyComplex, hdz]
      exact CComplex.cMul_zero _
    exact h z hpz hpdz

theorem zPoly_sqfree_length_ge_two {P G Rad : FmpzPoly}
    (hPnorm : zPolyIsNormal P) (hP2 : 2 ≤ P.length)
    (hG : zPolyIsGcd G P (zPolyDeriv P))
    (hRadNorm : zPolyIsNormal Rad) (hdiv : zPolyMul Rad G = P) :
    2 ≤ Rad.length := by
  have hPne : P ≠ [] := fun h0 => by subst h0; exact absurd hP2 (by decide)
  have hRadNe : Rad ≠ [] := fun h0 => by rw [h0] at hdiv; exact hPne (hdiv.symm.trans rfl)
  have hGne : G ≠ [] := fun h0 => by rw [h0, zPolyMul_zero] at hdiv; exact hPne hdiv.symm
  have hDne : zPolyDeriv P ≠ [] := by
    cases P with
    | nil => exact absurd hP2 (by decide)
    | cons a cs =>
      cases cs with
      | nil => exact absurd (Nat.le_of_succ_le_succ hP2) (Nat.not_succ_le_zero _)
      | cons b ds =>
        have hlast := zPolyIsNormal_last_ne_zero hPnorm (List.cons_ne_nil a _)
        have hd := zPolyDeriv_getD (a :: b :: ds) ds.length
        intro h0; rw [h0] at hd
        exact Int.mul_ne_zero (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero ds.length)) hlast hd.symm
  have hDlen : (zPolyDeriv P).length < P.length := by
    cases P with
    | nil => exact absurd hP2 (by decide)
    | cons _ cs =>
      unfold zPolyDeriv
      have h1 := zPolyNormalise_length_le (zPolyDerivAux 1 cs)
      have h2 : ∀ (idx : Nat) (l : FmpzPoly), (zPolyDerivAux idx l).length = l.length := by
        intro idx l; induction l generalizing idx with
        | nil => rfl
        | cons _ _ ih => exact congrArg (· + 1) (ih (idx + 1))
      rw [h2] at h1
      exact Nat.lt_succ_of_le h1
  have hGle : G.length ≤ (zPolyDeriv P).length := by
    have hq := qPolyDivides_length_le (zPolyToQ_isNormal hG.1)
      (zPolyToQ_isNormal (zPolyDeriv_isNormal P))
      (fun h0 => hDne (List.map_eq_nil_iff.mp h0))
      (qPolyDivides_of_zPolyDivides hG.2.2.2.1)
    dsimp only [zPolyToQ] at hq
    rw [List.length_map, List.length_map] at hq
    exact hq
  have hmulLen : P.length = Rad.length + G.length - 1 :=
    hdiv ▸ (zPolyMul_lead_length hRadNorm hG.1 hRadNe hGne).1
  have hGlt : G.length < P.length := Nat.lt_of_le_of_lt hGle hDlen
  apply Nat.lt_of_not_le; intro hR1
  have h1 : Rad.length + G.length - 1 ≤ G.length :=
    Nat.sub_le_of_le_add (Nat.add_comm G.length 1 ▸ Nat.add_le_add_right hR1 G.length)
  exact Nat.not_le.mpr hGlt (hmulLen ▸ h1)

/-! ## 4. Power-of-Two Cauchy Real-Root Bound (`qqbar_cauchy_bound_pow2_sound`) -/

theorem natBitLen_two_pow_gt (n : Nat) : n < 2 ^ natBitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natBitLen
    by_cases h0 : n = 0
    · subst h0; decide
    · simp only [h0, ↓reduceIte]
      have hsub := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))
      rw [Nat.pow_add, Nat.pow_one]
      have hlt1 : n < 2 * (n / 2) + 2 := by
        conv => lhs; rw [← Nat.div_add_mod n 2]
        exact Nat.add_lt_add_left (Nat.mod_lt n (by decide)) _
      have hle2 : 2 * (n / 2) + 2 ≤ 2 * 2 ^ natBitLen (n / 2) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 hsub
      exact Nat.lt_of_lt_of_le hlt1 hle2

private def rSumC (f : Nat → CReal) : Nat → CReal
  | 0 => 0
  | n + 1 => rSumC f n + f n

private theorem cReal_mul_pos {x y : CReal} (hx : (0 : CReal) < x) (hy : (0 : CReal) < y) :
    (0 : CReal) < x * y := by
  have h := CReal.mul_lt_mul_of_pos_right hx hy
  rwa [CReal.zero_mul] at h

private theorem cReal_pow_pos {x : CReal} (hx : (0 : CReal) < x) (n : Nat) :
    (0 : CReal) < cRealPow x n := by
  induction n with
  | zero => exact (CReal.ofRat_lt_iff 0 1).mpr (by decide)
  | succ k ih => exact cReal_mul_pos hx ih

private theorem cReal_geom_sum_eq (x : CReal) (n : Nat) :
    (x - 1) * rSumC (fun k => cRealPow x k) n = cRealPow x n - 1 := by
  induction n with
  | zero => exact (CReal.mul_zero (x - 1)).trans (CReal.sub_self 1).symm
  | succ k ih =>
    change (x - 1) * (rSumC (fun k => cRealPow x k) k + cRealPow x k) = x * cRealPow x k - 1
    rw [CReal.mul_add, ih, CReal.sub_mul, CReal.one_mul,
      CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
      CReal.add_comm (x * cRealPow x k) (-cRealPow x k), cr_add_swap2,
      CReal.add_neg_cancel, CReal.zero_add, CReal.add_comm (-1)]

private theorem evalZPolyC_real_fst_decomp (P : FmpzPoly) (r : CReal) :
    (evalZPolyC P (r, 0)).1 =
      rSumC (fun i => CReal.ofRat (P.getD i 0 : Rat) * cRealPow r i) P.length := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    have hshift : ∀ (n : Nat) (f : Nat → CReal),
        rSumC f (n + 1) = f 0 + rSumC (fun i => f (i + 1)) n := by
      intro n f; induction n with
      | zero => exact (CReal.zero_add _).trans (CReal.add_zero _).symm
      | succ j ihj =>
        change rSumC f (j + 1) + f (j + 1) = f 0 + (rSumC (fun i => f (i + 1)) j + f (j + 1))
        rw [ihj, CReal.add_assoc]
    have hmulR : ∀ (n : Nat) (f : Nat → CReal),
        r * rSumC f n = rSumC (fun i => r * f i) n := by
      intro n f; induction n with
      | zero => exact CReal.mul_zero r
      | succ j ihj =>
        change r * (rSumC f j + f j) = rSumC (fun i => r * f i) j + r * f j
        rw [CReal.mul_add, ihj]
    have hcongr : ∀ (n : Nat) (f g : Nat → CReal), (∀ i, i < n → f i = g i) →
        rSumC f n = rSumC g n := by
      intro n f g h; induction n with
      | zero => rfl
      | succ j ihj =>
        change rSumC f j + f j = rSumC g j + g j
        rw [ihj fun i hi => h i (Nat.lt_succ_of_lt hi), h j (Nat.lt_succ_self j)]
    change CReal.ofRat (c : Rat) +
      (r * (evalZPolyC cs (r, 0)).1 - 0 * (evalZPolyC cs (r, 0)).2) = _
    rw [ih, List.length_cons, hshift, CReal.zero_mul, CReal.sub_zero]
    have h0 : CReal.ofRat ((c :: cs).getD 0 0 : Rat) * cRealPow r 0 = CReal.ofRat (c : Rat) :=
      CReal.mul_one _
    rw [h0, hmulR]; congr 1
    apply hcongr; intro i _
    change r * (CReal.ofRat (cs.getD i 0 : Rat) * cRealPow r i) =
      CReal.ofRat (cs.getD i 0 : Rat) * (r * cRealPow r i)
    exact cr_mul_left_comm _ _ _

private theorem cRealAbs_le_of_bounds {x B : CReal} (h1 : -B ≤ x) (h2 : x ≤ B) :
    cRealAbs x ≤ B := by
  unfold cRealAbs; split
  · exact h2
  · have h := CReal.neg_le_neg h1; rwa [CReal.neg_neg] at h

private theorem cRealAbs_bounds (x : CReal) : -cRealAbs x ≤ x ∧ x ≤ cRealAbs x := by
  unfold cRealAbs; split
  · rename_i h; exact ⟨cr_neg_le_of_nonneg h h, CReal.le_refl _⟩
  · rename_i h; have hx := (CReal.le_total 0 x).resolve_left h
    exact ⟨by rw [CReal.neg_neg]; exact CReal.le_refl _, CReal.le_trans hx (cr_neg_nonneg hx)⟩

private theorem cRealAbs_neg (u : CReal) : cRealAbs (-u) = cRealAbs u := by
  rcases CReal.le_total 0 u with hu | hu
  · have hnu : -u ≤ 0 := CReal.neg_zero ▸ CReal.neg_le_neg hu
    rw [cRealAbs_eq_of_nonneg hu, cRealAbs_eq_of_nonpos hnu, CReal.neg_neg]
  · rw [cRealAbs_eq_of_nonpos hu, cRealAbs_eq_of_nonneg (cr_neg_nonneg hu)]

private theorem cRealAbs_mul (a b : CReal) : cRealAbs (a * b) = cRealAbs a * cRealAbs b := by
  rcases CReal.le_total 0 a with ha | ha <;> rcases CReal.le_total 0 b with hb | hb
  · rw [cRealAbs_eq_of_nonneg ha, cRealAbs_eq_of_nonneg hb,
      cRealAbs_eq_of_nonneg (CReal.mul_nonneg ha hb)]
  · have hmp : a * b ≤ 0 := by
      have h := CReal.mul_nonneg ha (cr_neg_nonneg hb)
      rw [CReal.mul_neg] at h
      have h' := CReal.neg_le_neg h; rwa [CReal.neg_neg, CReal.neg_zero] at h'
    rw [cRealAbs_eq_of_nonneg ha, cRealAbs_eq_of_nonpos hb, cRealAbs_eq_of_nonpos hmp,
      CReal.mul_neg]
  · have hmp : a * b ≤ 0 := by
      have h := CReal.mul_nonneg (cr_neg_nonneg ha) hb
      rw [CReal.neg_mul] at h
      have h' := CReal.neg_le_neg h; rwa [CReal.neg_neg, CReal.neg_zero] at h'
    rw [cRealAbs_eq_of_nonpos ha, cRealAbs_eq_of_nonneg hb, cRealAbs_eq_of_nonpos hmp,
      CReal.neg_mul]
  · have hmp : 0 ≤ a * b := by
      have h := CReal.mul_nonneg (cr_neg_nonneg ha) (cr_neg_nonneg hb)
      rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at h
    rw [cRealAbs_eq_of_nonpos ha, cRealAbs_eq_of_nonpos hb, cRealAbs_eq_of_nonneg hmp,
      CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]

private theorem cReal_abs_pow (r : CReal) (n : Nat) :
    cRealAbs (cRealPow r n) = cRealPow (cRealAbs r) n := by
  induction n with
  | zero => exact cRealAbs_eq_of_nonneg ((CReal.ofRat_le_iff 0 1).mpr (by decide))
  | succ k ih => exact (cRealAbs_mul r (cRealPow r k)).trans (congrArg (cRealAbs r * ·) ih)

/-- **Cauchy Bound Soundness:** `B = 2^(bitlen(mx / lc + 2))` strictly bounds every real root of
`P` (`2 ≤ P.length`, `0 < lc`, `∀ k < deg, |c_k| ≤ mx`). -/
theorem qqbar_cauchy_bound_pow2_sound {P : FmpzPoly} {zmx : Int}
    (hnorm : zPolyIsNormal P) (hP2 : 2 ≤ P.length) (hlc : 0 < zPolyLead P)
    (hmx0 : 0 ≤ zmx) (hmx : ∀ k, k < P.length - 1 → (P.getD k 0).natAbs ≤ zmx.natAbs) :
    let q := zmx.ediv (zPolyLead P)
    let bnd := q + 2
    let B : Int := (2 ^ natBitLen bnd.natAbs : Nat)
    IsCauchyBound P B := by
  intro q bnd B
  have hq0 : 0 ≤ q := Int.ediv_nonneg hmx0 (Int.le_of_lt hlc)
  have hbnd0 : 0 ≤ bnd := Int.add_nonneg hq0 (by decide)
  have hBgt : bnd < B := by
    have h1 : bnd.natAbs < 2 ^ natBitLen bnd.natAbs := natBitLen_two_pow_gt bnd.natAbs
    have h2 : (bnd.natAbs : Int) < ((2 ^ natBitLen bnd.natAbs : Nat) : Int) :=
      Int.ofNat_lt.mpr h1
    have h3 : (bnd.natAbs : Int) = bnd := Int.natAbs_of_nonneg hbnd0
    dsimp [B]; rw [← h3]; exact h2
  have hBpos : 0 < B := Int.lt_of_le_of_lt hbnd0 hBgt
  refine ⟨hBpos, fun r hroot => ?_⟩
  have hlc_eq : P.getD (P.length - 1) 0 = zPolyLead P :=
    (zPolyLead_eq_getD hnorm (fun h0 => by subst h0; exact absurd hP2 (by decide))).symm
  have hB_ineq : (zmx : Rat) < ((B - 1 : Int) : Rat) * (zPolyLead P : Rat) := by
    have hdiv : zmx < (q + 1) * zPolyLead P := by
      have hmod := Int.emod_lt_of_pos zmx hlc
      have hdm := Int.mul_ediv_add_emod zmx (zPolyLead P)
      have hmul : (q + 1) * zPolyLead P = zPolyLead P * (zmx / zPolyLead P) + zPolyLead P := by
        dsimp [q]; rw [Int.add_mul, Int.one_mul, Int.mul_comm]; rfl
      rw [hmul]; conv => lhs; rw [← hdm]
      exact Int.add_lt_add_left hmod _
    have hq1B1 : q + 1 ≤ B - 1 := by
      have hle : q + 2 ≤ B := Int.le_of_lt hBgt
      have hsub := Int.sub_le_sub_right hle 1
      have hq2 : q + 2 - 1 = q + 1 := by rw [Int.add_sub_assoc]; rfl
      rwa [hq2] at hsub
    have hmul : (q + 1) * zPolyLead P ≤ (B - 1) * zPolyLead P :=
      Int.mul_le_mul_of_nonneg_right hq1B1 (Int.le_of_lt hlc)
    have hlt := Rat.intCast_lt_intCast.mpr (Int.lt_of_lt_of_le hdiv hmul)
    rwa [Rat.intCast_mul] at hlt
  have habs_lt : cRealAbs r < CReal.ofRat (B : Rat) := by
    apply Classical.byContradiction; intro hnot
    have hge : CReal.ofRat (B : Rat) ≤ cRealAbs r := cr_le_of_not_lt hnot
    have h1B : (1 : CReal) < CReal.ofRat (B : Rat) :=
      (CReal.ofRat_lt_iff 1 (B : Rat)).mpr (by
        have h12 : (1 : Int) < 2 := by decide
        have h2b : (2 : Int) ≤ bnd := by
          have := Int.add_le_add_right hq0 2; rwa [Int.zero_add] at this
        exact Rat.intCast_lt_intCast.mpr (Int.lt_trans (Int.lt_of_lt_of_le h12 h2b) hBgt))
    have h1lt : (1 : CReal) < cRealAbs r := cr_lt_of_lt_of_le h1B hge
    have hgt0 : (0 : CReal) < cRealAbs r := cr_lt_trans CReal.zero_lt_one h1lt
    let d := P.length - 1
    let tail := rSumC (fun i => CReal.ofRat (P.getD i 0 : Rat) * cRealPow r i) d
    have hdecomp := evalZPolyC_real_fst_decomp P r
    have hlenS : P.length = d + 1 :=
      (Nat.sub_add_cancel (Nat.lt_of_lt_of_le Nat.zero_lt_two hP2)).symm
    rw [hlenS] at hdecomp
    have hfst0 : (evalZPolyC P (r, 0)).1 = 0 := congrArg Prod.fst hroot
    rw [hfst0] at hdecomp
    change 0 = tail + CReal.ofRat (P.getD d 0 : Rat) * cRealPow r d at hdecomp
    rw [hlc_eq] at hdecomp
    have hzn : (0 : CReal) ≤ CReal.ofRat (zmx : Rat) :=
      (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr hmx0)
    have hsum_le : ∀ n : Nat, n ≤ d →
        let s := rSumC (fun i => CReal.ofRat (P.getD i 0 : Rat) * cRealPow r i) n;
        let g := rSumC (fun i => cRealPow (cRealAbs r) i) n;
        -(CReal.ofRat (zmx : Rat) * g) ≤ s ∧ s ≤ CReal.ofRat (zmx : Rat) * g := by
      intro n; induction n with
      | zero =>
        intro _
        change -(CReal.ofRat (zmx : Rat) * 0) ≤ (0 : CReal) ∧
          (0 : CReal) ≤ CReal.ofRat (zmx : Rat) * 0
        rw [CReal.mul_zero, CReal.neg_zero]; exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩
      | succ k ihk =>
        intro hk
        obtain ⟨hl, hu⟩ := ihk (Nat.le_of_succ_le hk)
        have hck := int_bounds_of_natAbs_le hmx0 (hmx k (Nat.lt_of_succ_le hk))
        have hcr1 : -CReal.ofRat (zmx : Rat) ≤ CReal.ofRat (P.getD k 0 : Rat) := by
          rw [← CReal.ofRat_neg, ← Rat.intCast_neg]
          exact (CReal.ofRat_le_iff _ _).mpr (Rat.intCast_le_intCast.mpr hck.1)
        have hcr2 : CReal.ofRat (P.getD k 0 : Rat) ≤ CReal.ofRat (zmx : Rat) :=
          (CReal.ofRat_le_iff _ _).mpr (Rat.intCast_le_intCast.mpr hck.2)
        have hpow_le : -cRealPow (cRealAbs r) k ≤ cRealPow r k ∧
            cRealPow r k ≤ cRealPow (cRealAbs r) k := by
          rw [← cReal_abs_pow]; exact cRealAbs_bounds (cRealPow r k)
        have hterm := cr_mul_sym_bound hzn ⟨hcr1, hcr2⟩ hpow_le
        dsimp only at hl hu ⊢
        change -(CReal.ofRat (zmx : Rat) * (rSumC (fun i => cRealPow (cRealAbs r) i) k +
            cRealPow (cRealAbs r) k)) ≤
            rSumC (fun i => CReal.ofRat (P.getD i 0 : Rat) * cRealPow r i) k +
              CReal.ofRat (P.getD k 0 : Rat) * cRealPow r k ∧
          rSumC (fun i => CReal.ofRat (P.getD i 0 : Rat) * cRealPow r i) k +
              CReal.ofRat (P.getD k 0 : Rat) * cRealPow r k ≤
            CReal.ofRat (zmx : Rat) * (rSumC (fun i => cRealPow (cRealAbs r) i) k +
              cRealPow (cRealAbs r) k)
        exact ⟨by rw [CReal.mul_add, CReal.neg_add]; exact cr_add_le hl hterm.1,
          by rw [CReal.mul_add]; exact cr_add_le hu hterm.2⟩
    obtain ⟨htL, htU⟩ := hsum_le d (Nat.le_refl d)
    have htail_abs : cRealAbs tail ≤ CReal.ofRat (zmx : Rat) *
        rSumC (fun i => cRealPow (cRealAbs r) i) d :=
      cRealAbs_le_of_bounds htL htU
    have hgeom := cReal_geom_sum_eq (cRealAbs r) d
    have hrm1 : (0 : CReal) < cRealAbs r - 1 := cr_sub_pos h1lt
    have hmul_tail := CReal.mul_le_mul_of_nonneg_left htail_abs hrm1.1
    rw [cr_mul_left_comm, hgeom] at hmul_tail
    have htail_eq : tail = -(CReal.ofRat (zPolyLead P : Rat) * cRealPow r d) := by
      have h := congrArg (· + -(CReal.ofRat (zPolyLead P : Rat) * cRealPow r d)) hdecomp
      rw [CReal.zero_add, CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h
      exact h.symm
    have hlcR : (0 : CReal) ≤ CReal.ofRat (zPolyLead P : Rat) :=
      (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (Int.le_of_lt hlc))
    have htail_abs_eq : cRealAbs tail =
        CReal.ofRat (zPolyLead P : Rat) * cRealPow (cRealAbs r) d := by
      rw [htail_eq, cRealAbs_neg, cRealAbs_mul, cRealAbs_eq_of_nonneg hlcR, cReal_abs_pow]
    rw [htail_abs_eq] at hmul_tail
    have hBineqC : CReal.ofRat (zmx : Rat) <
        (cRealAbs r - 1) * CReal.ofRat (zPolyLead P : Rat) := by
      have h1 : CReal.ofRat (zmx : Rat) <
          CReal.ofRat (((B - 1 : Int) : Rat) * (zPolyLead P : Rat)) :=
        (CReal.ofRat_lt_iff _ _).mpr hB_ineq
      have h2 : CReal.ofRat ((B - 1 : Int) : Rat) ≤ cRealAbs r - 1 := by
        rw [Rat.intCast_sub, CReal.ofRat_sub]
        exact cr_sub_le_sub hge (CReal.le_refl 1)
      have h3 := CReal.mul_le_mul_of_nonneg_right h2 hlcR
      rw [CReal.ofRat_mul] at h1
      exact cr_lt_of_lt_of_le h1 h3
    have hstrict := CReal.mul_lt_mul_of_pos_right hBineqC (cReal_pow_pos hgt0 d)
    have hlt1 := CReal.mul_le_mul_of_nonneg_left
      (cr_sub_le_self (a := cRealPow (cRealAbs r) d) CReal.zero_lt_one.1) hzn
    have hleAll := CReal.le_trans hmul_tail hlt1
    rw [CReal.mul_assoc] at hstrict
    exact cr_not_lt_of_le hleAll hstrict
  rw [Rat.intCast_neg, CReal.ofRat_neg]
  have hb := cRealAbs_bounds r
  exact ⟨cr_lt_of_lt_of_le (cr_neg_lt_neg habs_lt) hb.1, cr_lt_of_le_of_lt hb.2 habs_lt⟩

#assert_std3 evalZPolyC_root_count_le_deg
#assert_std3 zPoly_sqfree_simple_roots
#assert_std3 qqbar_cauchy_bound_pow2_sound

end

end LeanQbe.T.Examples.Flint.Proofs
