/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.CoreRobust
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMathBig
import LeanQbe.T.Examples.Clipper2.Proofs.CoreF64Math

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.CoreRobustMath: Strengthened machine-checked proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.CoreRobust`:
  1. `area2PathsI64_192_correct` & `areaTriangleI64_192_correct`
  2. `scalePointI64PerAxis_sound`
  3. `roundDivExact192Newton_exact` & `roundDivExact192NewtonF64_exact`
  Pure Lean 4 (`Init` only), zero `sorry`s, zero `omega`, zero `grind`, zero extra axioms.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Compact Pure-`Init` Arithmetic Micro-Helpers -/

private theorem r_zero_lt_one : (0 : Rat) < 1 := Rat.natCast_pos.mpr Nat.zero_lt_one
private theorem r_eps_le_inv (k : Nat) (hk : k ≤ 53) : f64Eps ≤ (1 : Rat) / ((2^k : Nat) : Rat) :=
  rat_inv_pow2_le hk
private theorem r_64_34 : (64 : Rat) * ((3 : Rat) / 4) = 48 := by
  rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm (64 : Rat) 3, Rat.mul_assoc 3,
      show (64 : Rat) = 16 * 4 from (rat_intCast_mul_eq (a := 16) (b := 4) (c := 64) rfl).symm,
      Rat.mul_assoc 16, Rat.mul_inv_cancel (4 : Rat) (by decide), Rat.mul_one]
  exact rat_intCast_mul_eq (a := 3) (b := 16) (c := 48) rfl
private theorem r_64_164 : (64 : Rat) * ((1 : Rat) / 64) = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel (64 : Rat) (by decide)]
private theorem r_one_sub_half : (1 : Rat) - (1 : Rat) / 2 = (1 : Rat) / 2 := by
  rw [Rat.sub_eq_add_neg]; apply Rat.add_right_cancel (c := (1 : Rat) / 2)
  rw [Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.div_def, ← Rat.add_mul,
      show (1 : Rat) + 1 = 2 from rat_intCast_add_eq (a := 1) (b := 1) (c := 2) rfl,
      Rat.mul_inv_cancel (2 : Rat) (by decide)]

/-! ## 1. Multi-Path 192-Bit `Area(Paths64)` & Origin-Shifted 192-Bit `AreaTriangle` -/

private theorem accumCross192_exact (acc0 : Int192Acc) (p0 pi pj : PointI64) (k : Nat)
    (hv0 : ValidI64 p0) (hvi : ValidI64 pi) (hvj : ValidI64 pj)
    (hbd : acc0.toInt.natAbs ≤ k * 2^125) (hk : k + 1 < 2^60) :
    let acc2 := accumCross192 acc0 (pi.x - p0.x) (pi.y - p0.y) (pj.x - p0.x) (pj.y - p0.y)
    acc2.toInt = acc0.toInt +
      ((pi.x.toInt - p0.x.toInt) * (pj.y.toInt - p0.y.toInt) -
       (pi.y.toInt - p0.y.toInt) * (pj.x.toInt - p0.x.toInt)) ∧
    acc2.toInt.natAbs ≤ (k + 1) * 2^125 :=
  area2_step_exact acc0 p0 pi pj k hv0 hvi hvj hbd hk

public theorem accumPathArea2_192_exact (acc : Int192Acc) (path : Array PointI64) (used : Nat)
    (hvalid : ∀ p ∈ path, ValidI64 p) (hbd : acc.toInt.natAbs ≤ used * 2^125)
    (hlim : used + path.size < 2^60) :
    (accumPathArea2_192 acc path).toInt = acc.toInt + shoelace2 (path.map PointI64.toPoint64) ∧
    (accumPathArea2_192 acc path).toInt.natAbs ≤ (used + path.size) * 2^125 := by
  have h1 := (area2I64_192_correct path hvalid
    (Nat.lt_of_le_of_lt (Nat.le_add_left path.size used) hlim)).1
  unfold accumPathArea2_192; unfold area2I64_192 area2I64_192Acc at h1
  by_cases hlt3 : path.size < 3
  · rw [ite_eq_left hlt3]; rw [ite_eq_left hlt3, int192Acc_empty_toInt] at h1
    rw [← h1, Int.add_zero]
    exact ⟨rfl, Nat.le_trans hbd (Nat.mul_le_mul_right _ (Nat.le_add_right used path.size))⟩
  · rw [ite_eq_right hlt3]; rw [ite_eq_right hlt3] at h1
    have hge3 : 3 ≤ path.size := Nat.not_lt.mp hlt3
    have hv0 := array_getBang_valid path hvalid 0 (Nat.lt_of_lt_of_le (by decide) hge3)
    let step : Int192Acc → Nat → Int192Acc := fun a k =>
      accumCross192 a (path[k + 1]!.x - path[0]!.x) (path[k + 1]!.y - path[0]!.y)
        (path[k + 2]!.x - path[0]!.x) (path[k + 2]!.y - path[0]!.y)
    have hinv : ∀ m, m ≤ path.size - 2 →
        ((List.range m).foldl step acc).toInt =
          acc.toInt + ((List.range m).foldl step {}).toInt ∧
        ((List.range m).foldl step acc).toInt.natAbs ≤ (used + m) * 2^125 ∧
        ((List.range m).foldl step {}).toInt.natAbs ≤ m * 2^125 := by
      intro m; induction m with
      | zero =>
        intro _; simp only [List.range_zero, List.foldl_nil, int192Acc_empty_toInt, Int.add_zero,
          Nat.add_zero, Nat.zero_mul]
        exact ⟨trivial, hbd, by decide⟩
      | succ k ih =>
        intro hle; have ⟨ihEq, ihBdA, ihBd0⟩ := ih (Nat.le_trans (Nat.le_succ k) hle)
        have hk2_lt : k + 2 < path.size := by
          have h2 := Nat.add_le_add_right hle 2
          rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 3) hge3)] at h2
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2
        have hk1_lt : k + 1 < path.size := Nat.lt_trans (Nat.lt_succ_self _) hk2_lt
        have hku : used + k + 1 < 2^60 := Nat.lt_trans
          (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left hk1_lt used) hlim
        have hk0 : k + 1 < 2^60 := Nat.lt_of_le_of_lt (Nat.le_add_left _ used) hku
        have hv1 := array_getBang_valid path hvalid (k + 1) hk1_lt
        have hv2 := array_getBang_valid path hvalid (k + 2) hk2_lt
        have hstA := accumCross192_exact ((List.range k).foldl step acc) path[0]! path[k + 1]!
          path[k + 2]! (used + k) hv0 hv1 hv2 ihBdA hku
        have hst0 := accumCross192_exact ((List.range k).foldl step {}) path[0]! path[k + 1]!
          path[k + 2]! k hv0 hv1 hv2 ihBd0 hk0
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨?_, by rw [← Nat.add_assoc]; exact hstA.2, hst0.2⟩
        change (step ((List.range k).foldl step acc) k).toInt =
          acc.toInt + (step ((List.range k).foldl step {}) k).toInt
        rw [hstA.1, hst0.1, ihEq, Int.add_assoc]
    have ⟨heq, hbdA, _⟩ := hinv (path.size - 2) (Nat.le_refl _)
    have hstepEq : ((List.range (path.size - 2)).foldl step {}).toInt =
        shoelace2 (path.map PointI64.toPoint64) := h1
    change ((List.range (path.size - 2)).foldl step acc).toInt = _ ∧
      ((List.range (path.size - 2)).foldl step acc).toInt.natAbs ≤ _
    refine ⟨by rw [heq, hstepEq], Nat.le_trans hbdA (Nat.mul_le_mul_right _
      (Nat.add_le_add_left (Nat.sub_le path.size 2) used))⟩

private theorem area2Paths_fold_exact (paths : List (Array PointI64)) :
    ∀ (acc : Int192Acc) (used : Nat),
      (∀ p ∈ paths, ∀ pt ∈ p, ValidI64 pt) →
      acc.toInt.natAbs ≤ used * 2^125 →
      used + pathsVertCount paths < 2^60 →
      (paths.foldl accumPathArea2_192 acc).toInt = acc.toInt + pathsShoelace2 paths := by
  induction paths with
  | nil => intro acc _ _ _ _; simp [pathsShoelace2]
  | cons p ps ih =>
    intro acc used hval hbd hlim; unfold pathsVertCount at hlim
    have hpVal : ∀ pt ∈ p, ValidI64 pt := hval p (List.mem_cons_self ..)
    have hpsVal : ∀ q ∈ ps, ∀ pt ∈ q, ValidI64 pt :=
      fun q hq => hval q (List.mem_cons_of_mem p hq)
    have hlimP : used + p.size < 2^60 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right p.size (pathsVertCount ps)) used)
        hlim
    have ⟨haccP, hbdP⟩ := accumPathArea2_192_exact acc p used hpVal hbd hlimP
    rw [List.foldl_cons,
        ih (accumPathArea2_192 acc p) (used + p.size) hpsVal hbdP (by rwa [Nat.add_assoc]),
        haccP, pathsShoelace2, Int.add_assoc]

private theorem pathsShoelace2_eq_pathsArea2Spec (paths : List (Array PointI64)) :
    pathsShoelace2 paths = pathsArea2Spec paths := by
  induction paths with
  | nil => rfl
  | cons p ps ih =>
    unfold pathsShoelace2 pathsArea2Spec
    rw [← area2Unrolled_eq_shoelace2, area2Unrolled_eq_area2Spec, ih]

public section

/--
  Multi-path shared 192-bit `Area(Paths64)` (`area2PathsI64_192`) never overflows `s2 : Int64`
  across any list of `ValidI64` paths with total vertex count `< 2^60` and equals the exact
  sum of `shoelace2` and `area2Spec` (eliminating cross-path cancellation across `±MAX_COORD`).
-/
theorem area2PathsI64_192_correct (paths : List (Array PointI64))
    (hvalid : ∀ p ∈ paths, ∀ pt ∈ p, ValidI64 pt) (hn : pathsVertCount paths < 2^60) :
    area2PathsI64_192 paths = pathsShoelace2 paths ∧
    area2PathsI64_192 paths = pathsArea2Spec paths := by
  have h1 := area2Paths_fold_exact paths {} 0 hvalid
    (by simp [int192Acc_empty_toInt]) (by rwa [Nat.zero_add])
  unfold area2PathsI64_192 area2PathsI64_192Acc
  rw [h1, int192Acc_empty_toInt, Int.zero_add]
  exact ⟨rfl, pathsShoelace2_eq_pathsArea2Spec paths⟩

/--
  Origin-shifted 192-bit `AreaTriangle` (`areaTriangleI64_192`) is bit-exact for ALL `ValidI64`
  triangles across `±MAX_COORD` (eliminating `double` `2^58` `DoSplitOp` area drops).
-/
theorem areaTriangleI64_192_correct (a b c : PointI64)
    (ha : ValidI64 a) (hb : ValidI64 b) (hc : ValidI64 c) :
    areaTriangleI64_192 a b c = area2Spec #[a.toPoint64, b.toPoint64, c.toPoint64] ∧
    areaTriangleI64_192 a b c = shoelace2 #[a.toPoint64, b.toPoint64, c.toPoint64] := by
  have hval : ∀ p ∈ (#[a, b, c] : Array PointI64), ValidI64 p := by
    intro p hp; simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hsz : (#[a, b, c] : Array PointI64).size < 2^60 := by
    rw [show (#[a, b, c] : Array PointI64).size = 3 from rfl]; decide
  have h := area2I64_192_correct #[a, b, c] hval hsz
  have hdef : areaTriangleI64_192 a b c = area2I64_192 #[a, b, c] := rfl
  have hmap : (#[a, b, c] : Array PointI64).map PointI64.toPoint64 =
      #[a.toPoint64, b.toPoint64, c.toPoint64] := by simp
  rw [hdef, ← hmap]; exact ⟨h.2, h.1⟩

end

/-! ## 2. Per-Axis `ScalePointI64` Soundness & Exact `±1` Preservation -/

private theorem i64_neg_valid {v : Int64} (hv : ValidCoord v.toInt) :
    (-v).toInt = -v.toInt ∧ ValidCoord (-v).toInt := by
  have hvB := validCoord_bounds hv
  have hlo : -(2^63 : Int) ≤ -v.toInt := Int.le_trans (by decide) (Int.neg_le_neg hvB.2)
  have hhi : -v.toInt < (2^63 : Int) := by
    have h1 := Int.neg_le_neg hvB.1; rw [Int.neg_neg] at h1
    exact Int.lt_of_le_of_lt h1 (by decide)
  have hneg : (-v).toInt = -v.toInt := by rw [Int64.toInt_neg]; exact bmod_pow64_eq hlo hhi
  refine ⟨hneg, ?_⟩; rw [hneg]; unfold ValidCoord MIN_COORD at hv ⊢
  exact ⟨Int.neg_le_neg hv.2, by have := Int.neg_le_neg hv.1; rwa [Int.neg_neg] at this⟩

private theorem scaleAxisI64_sound (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (v : Int64) (s : Rat) (hv : ValidCoord v.toInt)
    (hfin : s ≠ 1 ∧ s ≠ -1 → ratAbs ((v.toInt : Rat) * s) ≤ f64MaxFinite) :
    (s = 1 → scaleAxisI64 rn v s = some v) ∧
    (s = -1 → scaleAxisI64 rn v s = some (-v)) ∧
    (∀ out, scaleAxisI64 rn v s = some out →
      ValidCoord out.toInt ∧
      (s = 1 → out.toInt = v.toInt) ∧
      (s = -1 → out.toInt = -v.toInt)) := by
  have hchk : (decide (MIN_COORD ≤ v.toInt) && decide (v.toInt ≤ MAX_COORD)) = true := by
    simp [hv.1, hv.2]
  have h1ne : ((-1 : Rat) == (1 : Rat)) = false := by decide
  refine ⟨fun hs1 => by unfold scaleAxisI64; rw [hs1]; simp [hchk],
    fun hsm1 => by unfold scaleAxisI64; rw [hsm1, h1ne]; simp [hchk], fun out hok => ?_⟩
  unfold scaleAxisI64 at hok
  by_cases hs1 : (s == 1) = true
  · have hseq : s = 1 := beq_iff_eq.mp hs1
    rw [ite_eq_left hs1, ite_eq_left hchk] at hok; cases hok
    exact ⟨hv, fun _ => rfl, fun h => absurd (hseq.symm.trans h) (by decide)⟩
  · rw [ite_eq_right hs1] at hok
    by_cases hsm1 : (s == -1) = true
    · have hseq : s = -1 := beq_iff_eq.mp hsm1
      rw [ite_eq_left hsm1, ite_eq_left hchk] at hok; cases hok
      have ⟨hne, hnv⟩ := i64_neg_valid hv
      exact ⟨hnv, fun h => absurd (hseq.symm.trans h) (by decide), fun _ => hne⟩
    · rw [ite_eq_right hsm1] at hok
      have hne1 : s ≠ 1 := fun h => hs1 (beq_iff_eq.mpr h)
      have hnem1 : s ≠ -1 := fun h => hsm1 (beq_iff_eq.mpr h)
      have hsc := (scaleCoordDToI64_sound rn hrn (v.toInt : Rat) s (hfin ⟨hne1, hnem1⟩) out hok).1
      exact ⟨hsc, fun h => absurd h hne1, fun h => absurd h hnem1⟩

public section

/--
  Per-axis `ScalePointI64` (`scalePointI64PerAxis`) is 100% sound for ANY compliant IEEE-754
  rounding `rn` and ALL `ValidI64` points:
  - Whenever scaling succeeds (`= some out`), `ValidI64 out` holds;
  - If `sx = 1` (resp. `sx = -1`), then regardless of `sy`, `out.x.toInt = pt.x.toInt`
    (resp. `-pt.x.toInt`) with 0 error and `ValidCoord` (ruling out `ScalePath(1.0, 0.5)`
    `MAX_COORD → 2^61` overflow); symmetrically for `sy = ±1`.
-/
theorem scalePointI64PerAxis_sound (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (pt : PointI64) (sx sy : Rat) (hpt : ValidI64 pt)
    (hfinX : sx ≠ 1 ∧ sx ≠ -1 → ratAbs ((pt.x.toInt : Rat) * sx) ≤ f64MaxFinite)
    (hfinY : sy ≠ 1 ∧ sy ≠ -1 → ratAbs ((pt.y.toInt : Rat) * sy) ≤ f64MaxFinite) :
    (sx = 1 → scaleAxisI64 rn pt.x sx = some pt.x) ∧
    (sx = -1 → scaleAxisI64 rn pt.x sx = some (-pt.x)) ∧
    (sy = 1 → scaleAxisI64 rn pt.y sy = some pt.y) ∧
    (sy = -1 → scaleAxisI64 rn pt.y sy = some (-pt.y)) ∧
    (∀ out, scalePointI64PerAxis rn pt sx sy = some out →
      ValidI64 out ∧
      (sx = 1 → out.x.toInt = pt.x.toInt) ∧ (sx = -1 → out.x.toInt = -pt.x.toInt) ∧
      (sy = 1 → out.y.toInt = pt.y.toInt) ∧ (sy = -1 → out.y.toInt = -pt.y.toInt)) := by
  have hx := scaleAxisI64_sound rn hrn pt.x sx hpt.1 hfinX
  have hy := scaleAxisI64_sound rn hrn pt.y sy hpt.2 hfinY
  refine ⟨hx.1, hx.2.1, hy.1, hy.2.1, fun out hok => ?_⟩
  unfold scalePointI64PerAxis at hok
  cases hxs : scaleAxisI64 rn pt.x sx with
  | none => simp [hxs] at hok
  | some x' =>
    cases hys : scaleAxisI64 rn pt.y sy with
    | none => simp [hxs, hys] at hok
    | some y' =>
      simp only [hxs, hys, Option.some.injEq] at hok; subst hok
      have ⟨hvx, hx1, hxm1⟩ := hx.2.2 x' hxs
      have ⟨hvy, hy1, hym1⟩ := hy.2.2 y' hys
      exact ⟨⟨hvx, hvy⟩, hx1, hxm1, hy1, hym1⟩

end

/-! ## 3. Exact Convergence of C++ `RoundDivExact192` 8-Step Newton Loop -/

private theorem newton_base_exact (stepEst : Int → Int → Int) (N D q : Int) (f : Nat)
    (hD : 0 < D) (hrem : (N - q * D).natAbs < D.natAbs) :
    roundDivExact192NewtonLoop stepEst N D (f + 1) q = roundEvenRat ((N : Rat) / (D : Rat)) := by
  unfold roundDivExact192NewtonLoop; rw [roundEvenRat_div_eq N D hD]
  have hDne : D ≠ 0 := Int.ne_of_gt hD
  have hDnat : (D.natAbs : Int) = D := Int.natAbs_of_nonneg (Int.le_of_lt hD)
  let rem := N - q * D
  by_cases h0 : (rem == 0) = true
  · have hN : N = q * D := Int.sub_eq_zero.mp (beq_iff_eq.mp h0)
    rw [ite_eq_left h0, hN, Int.mul_ediv_cancel _ hDne, Int.mul_emod_left, Int.mul_zero,
        ite_eq_left hD]
  · rw [ite_eq_right h0]
    have hremNe : rem ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
    have habsLt : ((rem.natAbs : Nat) : Int) < D := hDnat ▸ Int.ofNat_lt.mpr hrem
    by_cases hpos : rem > 0
    · have habsEq : (rem.natAbs : Int) = rem := Int.natAbs_of_nonneg (Int.le_of_lt hpos)
      have hN : N = rem + q * D := by dsimp only [rem]; rw [Int.sub_add_cancel]
      have hdiv : N / D = q := by
        rw [hN, Int.add_mul_ediv_right _ _ hDne,
            Int.ediv_eq_zero_of_lt (Int.le_of_lt hpos) (habsEq ▸ habsLt), Int.zero_add]
      have hmod : N % D = rem := by
        rw [hN, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (Int.le_of_lt hpos) (habsEq ▸ habsLt)]
      change (if 2 * (rem.natAbs : Int) < D then q
        else if (2 * (rem.natAbs : Int) == D) = true then
          let qLo := if rem > 0 then q else q - 1; if qLo % 2 == 0 then qLo else qLo + 1
        else if (rem.natAbs : Int) < D then if rem > 0 then q + 1 else q - 1 else _) = _
      rw [hdiv, hmod, habsEq]
      by_cases hlt : 2 * rem < D
      · rw [ite_eq_left hlt, ite_eq_left hlt]
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        by_cases heq : (2 * rem == D) = true
        · rw [ite_eq_left heq, ite_eq_left hpos, beq_iff_eq.mp heq, ite_eq_right (Int.lt_irrefl D)]
        · have hgt : 2 * rem > D :=
            i_lt_of_le_ne (Int.not_lt.mp hlt) (fun h => heq (beq_iff_eq.mpr h.symm))
          rw [ite_eq_right heq, ite_eq_left (habsEq ▸ habsLt), ite_eq_left hpos, ite_eq_left hgt]
    · have hneg : rem < 0 := i_lt_of_le_ne (Int.not_lt.mp hpos) hremNe
      have habsEq : (rem.natAbs : Int) = -rem := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg)
      have hremPos : 0 < D + rem := by
        have h1 := Int.add_lt_add_left (habsEq ▸ habsLt) rem
        rwa [Int.add_right_neg, Int.add_comm] at h1
      have hremLtD : D + rem < D := by simpa [Int.add_zero] using Int.add_lt_add_left hneg D
      have hN : N = (D + rem) + (q - 1) * D := by
        dsimp only [rem]
        rw [Int.sub_mul, Int.one_mul, Int.sub_eq_add_neg (a := q * D), Int.add_comm D,
            Int.add_assoc, Int.add_comm D, Int.add_assoc (q * D), Int.add_left_neg, Int.add_zero,
            Int.sub_add_cancel]
      have hdiv : N / D = q - 1 := by
        rw [hN, Int.add_mul_ediv_right _ _ hDne,
            Int.ediv_eq_zero_of_lt (Int.le_of_lt hremPos) hremLtD, Int.zero_add]
      have hmod : N % D = D + rem := by
        rw [hN, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.le_of_lt hremPos) hremLtD]
      have h2r : 2 * (D + rem) = 2 * D - 2 * (-rem) := by
        rw [Int.mul_add, Int.mul_neg, Int.sub_neg]
      have h2d : 2 * D - D = D := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.add_sub_cancel]
      change (if 2 * (rem.natAbs : Int) < D then q
        else if (2 * (rem.natAbs : Int) == D) = true then
          let qLo := if rem > 0 then q else q - 1; if qLo % 2 == 0 then qLo else qLo + 1
        else if (rem.natAbs : Int) < D then if rem > 0 then q + 1 else q - 1 else _) = _
      rw [hdiv, hmod, habsEq]
      by_cases hlt : 2 * (-rem) < D
      · have hgt' : D < 2 * (D + rem) := by
          rw [h2r]; have h1 := Int.add_lt_add_left (Int.neg_lt_neg hlt) (2 * D)
          rwa [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg, h2d] at h1
        rw [ite_eq_left hlt, ite_eq_right (Int.not_lt.mpr (Int.le_of_lt hgt')), ite_eq_left hgt',
            Int.sub_add_cancel]
      · rw [ite_eq_right hlt]
        by_cases heq : (2 * (-rem) == D) = true
        · have h2eq : 2 * (D + rem) = D := by rw [h2r, beq_iff_eq.mp heq, h2d]
          rw [ite_eq_left heq, ite_eq_right hpos, h2eq, ite_eq_right (Int.lt_irrefl D),
              ite_eq_right (Int.lt_irrefl D)]
        · have hgt : D < 2 * (-rem) :=
            i_lt_of_le_ne (Int.not_lt.mp hlt) (fun h => heq (beq_iff_eq.mpr h.symm))
          have hlt' : 2 * (D + rem) < D := by
            rw [h2r]; have h1 := Int.add_lt_add_left (Int.neg_lt_neg hgt) (2 * D)
            rwa [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg, h2d] at h1
          rw [ite_eq_right heq, ite_eq_left (habsEq ▸ habsLt), ite_eq_right hpos, ite_eq_left hlt']

private theorem newton_step_contract (stepEst : Int → Int → Int) (N D q : Int) (f : Nat)
    (hD : 0 < D) (hge : D.natAbs ≤ (N - q * D).natAbs)
    (hest : ratAbs ((stepEst (N - q * D) D : Rat) - ((N - q * D : Int) : Rat) / (D : Rat)) ≤
      (3 : Rat) / 4 + ((1 : Rat) / 64) * ratAbs (((N - q * D : Int) : Rat) / (D : Rat))) :
    let rem := N - q * D; let s := stepEst rem D
    roundDivExact192NewtonLoop stepEst N D (f + 1) q =
      roundDivExact192NewtonLoop stepEst N D f (q + s) ∧
    64 * (N - (q + s) * D).natAbs ≤ 48 * D.natAbs + rem.natAbs := by
  let rem := N - q * D; let s := stepEst rem D
  have hDnat : (D.natAbs : Int) = D := Int.natAbs_of_nonneg (Int.le_of_lt hD)
  have hDposQ : (0 : Rat) < (D : Rat) := Rat.intCast_pos.mpr hD
  have hDneQ : (D : Rat) ≠ 0 := rat_ne_zero_of_pos hDposQ
  have hremPos : 0 < rem.natAbs := Nat.lt_of_lt_of_le (Int.natAbs_pos.mpr (Int.ne_of_gt hD)) hge
  have hremNe : rem ≠ 0 := Int.natAbs_pos.mp hremPos
  have hgeI : D ≤ (rem.natAbs : Int) := hDnat ▸ Int.ofNat_le.mpr hge
  have h2geI : D < 2 * (rem.natAbs : Int) := Int.lt_of_le_of_lt hgeI (by
    rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    simpa [Int.add_zero] using Int.add_lt_add_left (Int.natCast_pos.mpr hremPos) (rem.natAbs : Int))
  have hsNe : s ≠ 0 := fun hs0 => by
    have h0 : ratAbs ((s : Rat) - (rem : Rat) / (D : Rat)) ≤
        (3 : Rat) / 4 + ((1 : Rat) / 64) * ratAbs ((rem : Rat) / (D : Rat)) := hest
    rw [hs0, Rat.intCast_zero, Rat.sub_eq_add_neg, Rat.zero_add, ratAbs_neg] at h0
    have h1 := rat_mul_le_mul_of_nonneg_left h0 (by decide : (0 : Rat) ≤ 64)
    rw [Rat.mul_add, ← Rat.mul_assoc, r_64_34, r_64_164, Rat.one_mul] at h1
    have hge1 : (1 : Rat) ≤ ratAbs ((rem : Rat) / (D : Rat)) := by
      rw [ratAbs_div, ratAbs_intCast, ratAbs_of_nonneg (Rat.le_of_lt hDposQ),
          rat_le_div_iff hDposQ, Rat.one_mul, ← Rat.intCast_natCast]
      exact Rat.intCast_le_intCast.mpr hgeI
    have h63 := (Rat.add_le_add_right (c := -ratAbs ((rem : Rat) / (D : Rat)))).mpr h1
    rw [Rat.add_assoc 48, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg,
        show (64 : Rat) * ratAbs ((rem : Rat) / (D : Rat)) - ratAbs ((rem : Rat) / (D : Rat)) =
          63 * ratAbs ((rem : Rat) / (D : Rat)) by
          rw [show (64 : Rat) = 63 + 1 from (rat_intCast_add_eq (a := 63) (b := 1) (c :=
            64) rfl).symm,
              Rat.add_mul, Rat.one_mul, Rat.add_sub_cancel]] at h63
    have h63ge : (63 : Rat) ≤ 63 * ratAbs ((rem : Rat) / (D : Rat)) := by
      simpa [Rat.mul_one] using rat_mul_le_mul_of_nonneg_left hge1 (by decide : (0 : Rat) ≤ 63)
    exact Rat.not_lt.mpr (Rat.le_trans h63ge h63) (by decide)
  have hloop : roundDivExact192NewtonLoop stepEst N D (f + 1) q =
      roundDivExact192NewtonLoop stepEst N D f (q + s) := by
    conv => lhs; unfold roundDivExact192NewtonLoop
    dsimp only
    rw [beq_false_of_ne hremNe, ite_eq_right Bool.false_ne_true,
        ite_eq_right (Int.not_lt.mpr (Int.le_of_lt h2geI)),
        beq_false_of_ne (Int.ne_of_gt h2geI), ite_eq_right Bool.false_ne_true,
        ite_eq_right (Int.not_lt.mpr hgeI), beq_false_of_ne hsNe, ite_eq_right Bool.false_ne_true]
  refine ⟨hloop, ?_⟩
  have hrem' : ((N - (q + s) * D : Int) : Rat) =
      -((s : Rat) - (rem : Rat) / (D : Rat)) * (D : Rat) := by
    rw [Rat.neg_mul, rat_sub_mul, Rat.div_mul_cancel hDneQ, Rat.neg_sub, ← Rat.intCast_mul,
        ← Rat.intCast_sub]; congr 1; dsimp only [rem]
    rw [Int.add_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.neg_add, Int.add_assoc]
  have hq : ((64 * (N - (q + s) * D).natAbs : Nat) : Rat) ≤
      ((48 * D.natAbs + rem.natAbs : Nat) : Rat) := by
    have hm := rat_mul_le_mul_of_nonneg_right hest (Rat.le_of_lt hDposQ)
    rw [Rat.add_mul, Rat.mul_assoc ((1 : Rat) / 64), ratAbs_div, ratAbs_intCast,
        ratAbs_of_nonneg (Rat.le_of_lt hDposQ), Rat.div_mul_cancel hDneQ] at hm
    have hmul64 := rat_mul_le_mul_of_nonneg_left hm (by decide : (0 : Rat) ≤ 64)
    have hL : (64 : Rat) * (ratAbs ((s : Rat) - (rem : Rat) / (D : Rat)) * (D : Rat)) =
        ((64 * (N - (q + s) * D).natAbs : Nat) : Rat) := by
      rw [Rat.natCast_mul, ← ratAbs_intCast, hrem', ratAbs_mul, ratAbs_neg,
          ratAbs_of_nonneg (Rat.le_of_lt hDposQ)]; rfl
    have hR : (64 : Rat) * ((3 : Rat) / 4 * (D : Rat) + (1 : Rat) / 64 * (rem.natAbs : Rat)) =
        ((48 * D.natAbs + rem.natAbs : Nat) : Rat) := by
      rw [Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc, r_64_34, r_64_164, Rat.one_mul,
          Rat.natCast_add, Rat.natCast_mul, ← Rat.intCast_natCast D.natAbs, hDnat]; rfl
    rwa [hL, hR] at hmul64
  rw [← Rat.intCast_natCast, ← Rat.intCast_natCast, Rat.intCast_le_intCast] at hq
  exact Int.ofNat_le.mp hq

private theorem newton_4steps_exact (stepEst : Int → Int → Int) (N D : Int) (hD : 0 < D)
    (hest : ∀ rem : Int, D.natAbs ≤ rem.natAbs → rem.natAbs ≤ 2^14 * D.natAbs →
      ratAbs ((stepEst rem D : Rat) - (rem : Rat) / (D : Rat)) ≤
        (3 : Rat) / 4 + ((1 : Rat) / 64) * ratAbs ((rem : Rat) / (D : Rat)))
    (f : Nat) (hf : 4 ≤ f) (q0 : Int) (hq0 : (N - q0 * D).natAbs ≤ 2^14 * D.natAbs) :
    roundDivExact192NewtonLoop stepEst N D f q0 = roundEvenRat ((N : Rat) / (D : Rat)) := by
  have hstep : ∀ (k : Nat) (q : Int) (B B' : Nat),
      B ≤ 2^14 → 48 + B ≤ 64 * B' → (N - q * D).natAbs ≤ B * D.natAbs →
      (∀ q1, (N - q1 * D).natAbs ≤ B' * D.natAbs →
        roundDivExact192NewtonLoop stepEst N D k q1 = roundEvenRat ((N : Rat) / (D : Rat))) →
      roundDivExact192NewtonLoop stepEst N D (k + 1) q =
        roundEvenRat ((N : Rat) / (D : Rat)) := fun k q B B' hB hBB' hbd hcont => by
    by_cases hlt : (N - q * D).natAbs < D.natAbs
    · exact newton_base_exact stepEst N D q k hD hlt
    · have hge := Nat.not_lt.mp hlt
      have ⟨hl, hc⟩ := newton_step_contract stepEst N D q k hD hge
        (hest _ hge (Nat.le_trans hbd (Nat.mul_le_mul_right D.natAbs hB)))
      rw [hl]; apply hcont
      have h64 : 64 * (N - (q + stepEst (N - q * D) D) * D).natAbs ≤ 64 * (B' * D.natAbs) := by
        calc 64 * (N - (q + stepEst (N - q * D) D) * D).natAbs
            ≤ 48 * D.natAbs + (N - q * D).natAbs := hc
          _ ≤ 48 * D.natAbs + B * D.natAbs := Nat.add_le_add_left hbd _
          _ = (48 + B) * D.natAbs := (Nat.add_mul 48 B D.natAbs).symm
          _ ≤ (64 * B') * D.natAbs := Nat.mul_le_mul_right D.natAbs hBB'
          _ = 64 * (B' * D.natAbs) := Nat.mul_assoc 64 B' D.natAbs
      exact Nat.le_of_mul_le_mul_left h64 (by decide)
  obtain ⟨r, rfl⟩ : ∃ r, f = r + 4 := ⟨f - 4, (Nat.sub_add_cancel hf).symm⟩
  refine hstep (r + 3) q0 (2^14) 257 (Nat.le_refl _) (by decide) hq0 fun q1 hq1 => ?_
  refine hstep (r + 2) q1 257 5 (by decide) (by decide) hq1 fun q2 hq2 => ?_
  by_cases hlt2 : (N - q2 * D).natAbs < D.natAbs
  · exact newton_base_exact stepEst N D q2 (r + 1) hD hlt2
  · have hge2 := Nat.not_lt.mp hlt2
    have ⟨hl2, hc2⟩ := newton_step_contract stepEst N D q2 (r + 1) hD hge2
      (hest _ hge2 (Nat.le_trans hq2 (Nat.mul_le_mul_right D.natAbs (by decide : 5 ≤ 2^14))))
    rw [hl2]
    have hlt3 : (N - (q2 + stepEst (N - q2 * D) D) * D).natAbs < D.natAbs := by
      have h64 : 64 * (N - (q2 + stepEst (N - q2 * D) D) * D).natAbs < 64 * D.natAbs := by
        calc 64 * (N - (q2 + stepEst (N - q2 * D) D) * D).natAbs
            ≤ 48 * D.natAbs + (N - q2 * D).natAbs := hc2
          _ ≤ 48 * D.natAbs + 5 * D.natAbs := Nat.add_le_add_left hq2 _
          _ = 53 * D.natAbs := (Nat.add_mul 48 5 D.natAbs).symm
          _ < 64 * D.natAbs := Nat.mul_lt_mul_of_pos_right (by decide)
              (Int.natAbs_pos.mpr (Int.ne_of_gt hD))
      exact Nat.lt_of_mul_lt_mul_left h64
    exact newton_base_exact stepEst N D _ r hD hlt3

public section

/--
  Actual C++ `RoundDivExact192` 8-step Newton refinement loop convergence theorem:
  for ANY `N D q0 : Int` with `0 < D`, `|N - q0 * D| ≤ 2^14 * D`, and ANY bounded-error
  step estimator `|stepEst rem D - rem / D| ≤ 3/4 + (1/64) * |rem / D|`, `fuel = 8` steps
  ALWAYS produce exact `roundEvenRat (N / D)`.
-/
theorem roundDivExact192Newton_exact (stepEst : Int → Int → Int) (N D q0 : Int)
    (hD : 0 < D) (hq0 : (N - q0 * D).natAbs ≤ 2^14 * D.natAbs)
    (hest : ∀ rem : Int, D.natAbs ≤ rem.natAbs → rem.natAbs ≤ 2^14 * D.natAbs →
      ratAbs ((stepEst rem D : Rat) - (rem : Rat) / (D : Rat)) ≤
        (3 : Rat) / 4 + ((1 : Rat) / 64) * ratAbs ((rem : Rat) / (D : Rat))) :
    roundDivExact192NewtonLoop stepEst N D 8 q0 = roundEvenRat ((N : Rat) / (D : Rat)) :=
  newton_4steps_exact stepEst N D hD hest 8 (by decide) q0 hq0

/--
  End-to-end IEEE-754 binary64 `RoundDivExact192` exactness theorem:
  for ANY compliant `IsIEEE64Rounding rn`, ANY `0 < D`, and ANY `|N| ≤ 2^62 * D`,
  the binary64 seed `rn (N / D)` satisfies `|N - q0 * D| ≤ 2^14 * D`, the binary64 step
  `rn (rem / D)` satisfies relative accuracy `≤ 1/64`, and the 8-step C++ Newton loop
  returns exact `roundEvenRat (N / D)`.
-/
theorem roundDivExact192NewtonF64_exact (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (N D : Int) (hD : 0 < D) (hN_le : N.natAbs ≤ 2^62 * D.natAbs) :
    roundDivExact192NewtonF64 rn N D = roundEvenRat ((N : Rat) / (D : Rat)) := by
  have hDpos : (0 : Rat) < (D : Rat) := Rat.intCast_pos.mpr hD
  have hDnat : (D.natAbs : Int) = D := Int.natAbs_of_nonneg (Int.le_of_lt hD)
  have hdiv_err : ∀ (A : Int) (B : Nat), B ≤ 62 → A.natAbs ≤ 2^B * D.natAbs →
      ratAbs ((f64NewtonStepEst rn A D : Rat) - (A : Rat) / (D : Rat)) ≤
        (1 : Rat) / 2 + f64Eps * ratAbs ((A : Rat) / (D : Rat)) + f64SubnormalHalfUlp := by
    intro A B hB hA; unfold f64NewtonStepEst
    have hAB : ratAbs ((A : Rat) / (D : Rat)) ≤ ((2^B : Nat) : Rat) := by
      rw [ratAbs_div, ratAbs_intCast, ratAbs_of_nonneg (Rat.le_of_lt hDpos), rat_div_le_iff hDpos,
          ← hDnat, Rat.intCast_natCast, ← Rat.natCast_mul]
      exact rat_natCast_le hA
    have hfin : ratAbs ((A : Rat) / (D : Rat)) ≤ f64MaxFinite :=
      Rat.le_trans hAB (pow2_le_f64MaxFinite B (Nat.le_trans hB (by decide)))
    have ⟨e1, e2⟩ := roundEvenRat_error_le_half (rn ((A : Rat) / (D : Rat)))
    have htri := ratAbs_add_le
      ((roundEvenRat (rn ((A : Rat) / (D : Rat))) : Rat) - rn ((A : Rat) / (D : Rat)))
      (rn ((A : Rat) / (D : Rat)) - (A : Rat) / (D : Rat))
    rw [rat_sub_add_sub] at htri
    have hsum := Rat.le_trans htri
      (rat_add_le_add (ratAbs_le_iff.mpr ⟨e1, e2⟩) (hrn.err_bound _ hfin))
    rwa [← Rat.add_assoc] at hsum
  have hq0_err : ratAbs ((f64NewtonStepEst rn N D : Rat) - (N : Rat) / (D : Rat)) ≤
      ((2^14 : Nat) : Rat) := by
    have hND62 : ratAbs ((N : Rat) / (D : Rat)) ≤ ((2^62 : Nat) : Rat) := by
      rw [ratAbs_div, ratAbs_intCast, ratAbs_of_nonneg (Rat.le_of_lt hDpos), rat_div_le_iff hDpos,
          ← hDnat, Rat.intCast_natCast, ← Rat.natCast_mul]
      exact rat_natCast_le hN_le
    have hu62 : f64Eps * ((2^62 : Nat) : Rat) = ((2^9 : Nat) : Rat) := by
      unfold f64Eps
      rw [show (2^62 : Nat) = 2^53 * 2^9 by rw [← Nat.pow_add], Rat.natCast_mul,
          ← Rat.mul_assoc, Rat.div_mul_cancel (rat_pow2_ne_zero 53), Rat.one_mul]
    have heps1 : f64Eps ≤ 1 := by
      have := r_eps_le_inv 0 (by decide)
      rwa [Nat.pow_zero, show ((1 : Nat) : Rat) = 1 from rfl, r_div_one] at this
    have h1 := Rat.le_trans (hdiv_err N 62 (Nat.le_refl _) hN_le) (rat_add_le_add
      (rat_add_le_add (rat_div_le_int (by decide) (by decide) : (1 : Rat) / 2 ≤ 1)
        (hu62 ▸ rat_mul_le_mul_of_nonneg_left hND62 f64Eps_nonneg))
      (Rat.le_trans f64SubnormalHalfUlp_le_eps heps1))
    refine Rat.le_trans h1 ?_
    change ((1 : Nat) : Rat) + ((2^9 : Nat) : Rat) + ((1 : Nat) : Rat) ≤ _
    rw [← Rat.natCast_add, ← Rat.natCast_add]; exact rat_natCast_le (by decide)
  have hq0 : (N - f64NewtonStepEst rn N D * D).natAbs ≤ 2^14 * D.natAbs := by
    have hm := rat_mul_le_mul_of_nonneg_right hq0_err (Rat.le_of_lt hDpos)
    have hL : ratAbs ((f64NewtonStepEst rn N D : Rat) - (N : Rat) / (D : Rat)) * (D : Rat) =
        ((N - f64NewtonStepEst rn N D * D).natAbs : Rat) := by
      calc ratAbs ((f64NewtonStepEst rn N D : Rat) - (N : Rat) / (D : Rat)) * (D : Rat)
          = ratAbs ((f64NewtonStepEst rn N D : Rat) - (N : Rat) / (D : Rat)) *
              ratAbs (D : Rat) := by rw [ratAbs_of_nonneg (Rat.le_of_lt hDpos)]
        _ = ratAbs (((f64NewtonStepEst rn N D : Rat) - (N : Rat) / (D : Rat)) * (D : Rat)) :=
              (ratAbs_mul _ _).symm
        _ = ratAbs (((f64NewtonStepEst rn N D * D - N : Int) : Rat)) := by
              rw [rat_sub_mul, Rat.div_mul_cancel (rat_ne_zero_of_pos hDpos), ← Rat.intCast_mul,
                  ← Rat.intCast_sub]
        _ = ((N - f64NewtonStepEst rn N D * D).natAbs : Rat) := by
              rw [Rat.intCast_sub, ← Rat.neg_sub (N : Rat), ratAbs_neg, ← Rat.intCast_sub,
                  ratAbs_intCast]
    have hR : ((2^14 : Nat) : Rat) * (D : Rat) = ((2^14 * D.natAbs : Nat) : Rat) := by
      rw [Rat.natCast_mul, ← Rat.intCast_natCast D.natAbs, hDnat]
    rw [hL, hR, ← Rat.intCast_natCast, ← Rat.intCast_natCast, Rat.intCast_le_intCast] at hm
    exact Int.ofNat_le.mp hm
  refine roundDivExact192Newton_exact (f64NewtonStepEst rn) N D _ hD hq0 fun rem hge hle => ?_
  have hge1 : (1 : Rat) ≤ ratAbs ((rem : Rat) / (D : Rat)) := by
    rw [ratAbs_div, ratAbs_intCast, ratAbs_of_nonneg (Rat.le_of_lt hDpos), rat_le_div_iff hDpos,
        Rat.one_mul, ← hDnat, Rat.intCast_natCast]; exact rat_natCast_le hge
  have hη := Rat.le_trans f64SubnormalHalfUlp_le_eps
    (by simpa [Rat.mul_one] using rat_mul_le_mul_of_nonneg_left hge1 f64Eps_nonneg)
  have h2e : f64Eps + f64Eps ≤ (1 : Rat) / 64 := by
    have h := rat_add_le_add (r_eps_le_inv 7 (by decide)) (r_eps_le_inv 7 (by decide))
    refine Rat.le_trans h ?_
    rw [Rat.div_def, ← Rat.add_mul,
        show (1 : Rat) + 1 = 2 from rat_intCast_add_eq (a := 1) (b := 1) (c := 2) rfl,
          ← Rat.div_def]
    change ((2 : Int) : Rat) / ((2^7 : Int) : Rat) ≤ ((1 : Int) : Rat) / ((64 : Int) : Rat)
    exact (rat_le_iff_int' (by decide) (by decide)).mpr (by decide)
  have h1 := hdiv_err rem 14 (by decide) hle; rw [Rat.add_assoc] at h1
  refine Rat.le_trans h1 (rat_add_le_add
    ((rat_le_iff_int' (by decide) (by decide)).mpr (by decide) : (1 : Rat) / 2 ≤ (3 : Rat) / 4) ?_)
  have h2 := rat_add_le_add (Rat.le_refl (a := f64Eps * ratAbs ((rem : Rat) / (D : Rat)))) hη
  rw [← Rat.add_mul] at h2
  exact Rat.le_trans h2 (rat_mul_le_mul_of_nonneg_right h2e (ratAbs_nonneg _))

end


end LeanQbe.T.Examples.Clipper2.Proofs
