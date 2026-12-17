/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
public import LeanQbe.T.Examples.NumOpt.Interval.Iv64Norm
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `NumOpt.Proofs.Iv64`: FrameCalc WP Proofs for Zero-MXCSR `iv64.h` (`<= std3`)

Verifies all `14` elaborated C0 functions of `iv64.h` inside `Src.Checker` directly against
`Spec.Float64ModelBridge`:
1. `f64_next_up_wp`, `f64_next_dn_wp`: exact bit-level equality with `ivNextUp` / `ivNextDn`.
2. `f64_{add,sub,mul,div}_{lo,hi}_wp`: sound outward rational bracketing (covering normals,
   subnormals, zero fast-paths, and overflow-to-infinity boundaries via `NearestOrOverflow`).
3. `f64_sqrt_{lo,hi}_wp`: zero-`Real` outward rational square-root bracketing via
   `sqrt_bracket_rat`.
4. `iv_dot_f64_wp`, `iv_norm2_sq_f64_wp`: 4-way unrolled + tree-combined + tail Rump /
   Jeannerod-Rump enclosure (`iv_dot_rump_enclosure`), supporting both disjoint and aliased
   (`a = b`) read-only input vectors.
5. Exports `iv64Specs : List SpecEntry` and `iv64Cert : SegCert [] iv64Fns iv64Specs`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Iv64

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Pure Arithmetic & Direct Memory Stepping Helpers -/

private theorem rat_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Rat.add_le_add_left (c := a).mpr hb
  rw [Rat.add_zero] at h
  exact Rat.le_trans ha h

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_sub_nonneg {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := Rat.add_le_add_right (c := -b).mpr h
  rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
  exact h1

private theorem rat_sub_le_sub_right {a b : Rat} (c : Rat) (h : a ≤ b) : a - c ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.add_le_add_right.mpr h

private theorem rat_le_add_nonneg_right {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by
  have h1 := Rat.add_le_add_left (c := a).mpr h
  rwa [Rat.add_zero] at h1

private theorem rat_sub_le_of_nonneg {a b : Rat} (h : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_eq_add_neg]
  have h1 := Rat.add_le_add_left (c := a).mpr (Rat.neg_le_neg_iff.mpr h)
  rw [Rat.neg_zero, Rat.add_zero] at h1
  exact h1

private theorem rat_lt_of_not_le {a b : Rat} (h : ¬a ≤ b) : b < a :=
  Rat.not_le.mp h

private theorem u64_le_one : u64 ≤ 1 := by
  unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)

private theorem u64_lt_one : u64 < 1 := by
  have h1 : u64 ≤ pow2Z (-1) := by
    unfold u64; exact pow2Z_le_of_le (by decide)
  rw [pow2Z_neg_one] at h1
  refine Rat.not_le.mp fun h => ?_
  have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h h1) (by decide : (0 : Rat) ≤ 2)
  rw [Rat.one_mul, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel (a := (2 : Rat)) (by decide),
    Rat.mul_one] at h2
  exact absurd h2 (by decide)

private theorem one_le_one_add_u64 : (1 : Rat) ≤ 1 + u64 :=
  rat_le_add_nonneg_right (Rat.le_of_lt u64_pos)

private theorem zero_le_one_sub_u64 : (0 : Rat) ≤ 1 - u64 :=
  rat_sub_nonneg u64_le_one

private theorem one_sub_u64_le_one : 1 - u64 ≤ (1 : Rat) :=
  rat_sub_le_of_nonneg (Rat.le_of_lt u64_pos)

private theorem rat_zero_abs_le_zero_mul (a : Rat) : (0 : Rat).abs ≤ (1 - 1) * a := by
  rw [rat_abs_eq, ite_eq_left Rat.le_refl, Rat.sub_self, Rat.zero_mul]
  exact Rat.le_refl

private theorem lane_sum_depth_le (q : Nat) (hq : 1 ≤ q) : q + 1 ≤ 4 * q - 1 := by
  have h2 : 2 ≤ 3 * q := Nat.le_trans (by decide : 2 ≤ 3 * 1) (Nat.mul_le_mul_left 3 hq)
  have hsum : q + 2 ≤ q + 3 * q := Nat.add_le_add_left h2 q
  have h4 : q + 3 * q = 4 * q := by
    calc q + 3 * q = 1 * q + 3 * q := by rw [Nat.one_mul]
    _ = (1 + 3) * q := (Nat.add_mul 1 3 q).symm
    _ = 4 * q := rfl
  rw [h4] at hsum
  exact Nat.le_sub_of_add_le hsum

private theorem foldl_range_step (f : Nat → Rat) (m : Nat) :
    (List.range (m + 1)).foldl (fun acc i => acc + f i) 0 =
      (List.range m).foldl (fun acc i => acc + f i) 0 + f m := by
  rw [List.range_succ, List.foldl_append]; rfl

private theorem rat_four_lane_reassoc (e0 e1 e2 e3 x0 x1 x2 x3 : Rat) :
    (((e0 + e1) + (e2 + e3)) + x0 + x1 + x2 + x3) =
      ((e0 + x0) + (e1 + x1)) + ((e2 + x2) + (e3 + x3)) := by
  have h1 : ∀ a b c : Rat, a + b + c = a + c + b := fun a b c => by
    rw [Rat.add_assoc, Rat.add_comm b c, ← Rat.add_assoc]
  calc (((e0 + e1) + (e2 + e3)) + x0 + x1 + x2 + x3)
      = ((e0 + e1) + (e2 + e3)) + (x0 + x1) + (x2 + x3) := by
        simp only [Rat.add_assoc]
    _ = ((e0 + e1) + (x0 + x1)) + ((e2 + e3) + (x2 + x3)) := by
        rw [h1 (e0 + e1) (e2 + e3) (x0 + x1), Rat.add_assoc ((e0 + e1) + (x0 + x1))]
    _ = ((e0 + x0) + (e1 + x1)) + ((e2 + x2) + (e3 + x3)) := by
        have hp : ∀ a b c d : Rat, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
          rw [← Rat.add_assoc, h1 a b c, Rat.add_assoc]
        rw [hp e0 e1 x0 x1, hp e2 e3 x2 x3]

private theorem foldl_range_four_lanes (f : Nat → Rat) :
    ∀ q : Nat,
      (List.range (4 * q)).foldl (fun acc i => acc + f i) 0 =
      ((List.range q).foldl (fun acc k => acc + f (4 * k)) 0 +
       (List.range q).foldl (fun acc k => acc + f (4 * k + 1)) 0) +
      ((List.range q).foldl (fun acc k => acc + f (4 * k + 2)) 0 +
       (List.range q).foldl (fun acc k => acc + f (4 * k + 3)) 0)
  | 0 => by simp only [Nat.mul_zero, List.range_zero, List.foldl_nil, Rat.add_zero]
  | q + 1 => by
    rw [Nat.mul_succ, foldl_range_step, foldl_range_step, foldl_range_step, foldl_range_step,
      foldl_range_four_lanes f q,
      foldl_range_step, foldl_range_step, foldl_range_step, foldl_range_step]
    exact rat_four_lane_reassoc _ _ _ _ _ _ _ _

private theorem iv_dot_combine_tree {s0 s1 s2 s3 s01 s23 s a0 a1 a2 a3 a01 a23 abs_s : BitVec 64}
    {q : Nat} (hq : 1 ≤ q) {E0 E1 E2 E3 A0 A1 A2 A3 : Rat}
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (hE0 : E0.abs ≤ A0) (hE1 : E1.abs ≤ A1) (hE2 : E2.abs ≤ A2) (hE3 : E3.abs ≤ A3)
    (hs01 : s01 = f64Add s0 s1) (hs23 : s23 = f64Add s2 s3) (hs : s = f64Add s01 s23)
    (ha01 : a01 = f64Add a0 a1) (ha23 : a23 = f64Add a2 a3) (habs : abs_s = f64Add a01 a23)
    (hsf : f64IsFinite s = true) (haf : f64IsFinite abs_s = true)
    (hL0 : (f64ValRat s0 - E0).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A0)
    (hL1 : (f64ValRat s1 - E1).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A1)
    (hL2 : (f64ValRat s2 - E2).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A2)
    (hL3 : (f64ValRat s3 - E3).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A3)
    (hB0 : ratPow (1 - u64) (q - 1) * A0 ≤ f64ValRat a0)
    (hB1 : ratPow (1 - u64) (q - 1) * A1 ≤ f64ValRat a1)
    (hB2 : ratPow (1 - u64) (q - 1) * A2 ≤ f64ValRat a2)
    (hB3 : ratPow (1 - u64) (q - 1) * A3 ≤ f64ValRat a3) :
    (f64ValRat s - ((E0 + E1) + (E2 + E3))).abs ≤
      (ratPow (1 + u64) (q + 1) - 1) * ((A0 + A1) + (A2 + A3)) ∧
    ratPow (1 - u64) (q + 1) * ((A0 + A1) + (A2 + A3)) ≤ f64ValRat abs_s := by
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have hu1 : u64 ≤ 1 := u64_le_one
  have hqm1 : q - 1 + 1 = q := Nat.sub_add_cancel hq
  rw [hs] at hsf; obtain ⟨hs01f, hs23f⟩ := f64IsFinite_operands_of_fadd hsf
  rw [hs01] at hs01f; obtain ⟨hs0f, hs1f⟩ := f64IsFinite_operands_of_fadd hs01f
  rw [hs23] at hs23f; obtain ⟨hs2f, hs3f⟩ := f64IsFinite_operands_of_fadd hs23f
  rw [habs] at haf; obtain ⟨ha01f, ha23f⟩ := f64IsFinite_operands_of_fadd haf
  rw [ha01] at ha01f; obtain ⟨ha0f, ha1f⟩ := f64IsFinite_operands_of_fadd ha01f
  rw [ha23] at ha23f; obtain ⟨ha2f, ha3f⟩ := f64IsFinite_operands_of_fadd ha23f
  have hc01 := pureRelAdd_combine hu0 hA0 hA1 hE0 hE1 hL0 hL1
    (hs01 ▸ fadd_exact_subnormal_relErr hs0f hs1f hs01f)
  have hc23 := pureRelAdd_combine hu0 hA2 hA3 hE2 hE3 hL2 hL3
    (hs23 ▸ fadd_exact_subnormal_relErr hs2f hs3f hs23f)
  rw [Nat.max_self, hqm1] at hc01 hc23
  have hcAll := pureRelAdd_combine hu0 (rat_add_nonneg hA0 hA1) (rat_add_nonneg hA2 hA3)
    (Rat.le_trans (rat_abs_add_le E0 E1) (rat_add_le_add hE0 hE1))
    (Rat.le_trans (rat_abs_add_le E2 E3) (rat_add_le_add hE2 hE3)) hc01 hc23
    (hs ▸ fadd_exact_subnormal_relErr (hs01 ▸ hs01f) (hs23 ▸ hs23f) hsf)
  rw [Nat.max_self] at hcAll
  have hb01 := pureRelAbsAdd_combine hu0 hu1 hA0 hA1 hB0 hB1
    (ha01 ▸ fadd_exact_subnormal_relErr ha0f ha1f ha01f)
  have hb23 := pureRelAbsAdd_combine hu0 hu1 hA2 hA3 hB2 hB3
    (ha23 ▸ fadd_exact_subnormal_relErr ha2f ha3f ha23f)
  rw [Nat.max_self, hqm1] at hb01 hb23
  have hbAll := pureRelAbsAdd_combine hu0 hu1 (rat_add_nonneg hA0 hA1) (rat_add_nonneg hA2 hA3)
    hb01 hb23 (habs ▸ fadd_exact_subnormal_relErr (ha01 ▸ ha01f) (ha23 ▸ ha23f) haf)
  rw [Nat.max_self] at hbAll
  exact ⟨hcAll, hbAll⟩

private theorem sep3_assoc {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q ⋆ R) m) : (P ⋆ (Q ⋆ R)) m := fperm% h

private theorem wp_ld {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem loadVal_f64_arr64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + i * 8#64) = some xs[i.toNat] := by
  rw [show a + i * 8#64 = a + BitVec.ofNat 64 (8 * i.toNat) from addr_mul8 a i i.toNat rfl]
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h

private theorem loadVal_f64_arr64_add {k : Nat} {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hk64 : i.toNat + k < 2 ^ 64)
    (hi : i.toNat + k < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + (i + BitVec.ofNat 64 k) * 8#64) = some xs[i.toNat + k] := by
  have hkLt64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left k i.toNat) hk64
  have hik : (i + BitVec.ofNat 64 k).toNat = i.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt64, Nat.mod_eq_of_lt hk64]
  rw [show a + (i + BitVec.ofNat 64 k) * 8#64 = a + BitVec.ofNat 64 (8 * (i.toNat + k)) from
    addr_mul8 a (i + BitVec.ofNat 64 k) (i.toNat + k) hik]
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h

private theorem loadVal_f64_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal m f64 a = some v :=
  loadVal_cell (t := f64) (by decide) h

private theorem wp_st_cell64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a v0 : BitVec 64) {R : Mem 64 → Prop} {v : Arg Val f64} {pa : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : (cell64 a v0 ⋆ R) m) (ha : pa.val = a)
    (hk : ∀ m', (cell64 a v.val ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v pa cont) m :=
  let ⟨hok, hst⟩ := store_cell (t := f64) v.val (by decide) hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩

private theorem wp_st_cell64_pair {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 v10 v20 : BitVec 64} {R : Mem 64 → Prop}
    {v1 v2 : Arg Val f64} {pa1 pa2 : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (cell64 a1 v10 ⋆ cell64 a2 v20 ⋆ R) m) (ha1 : pa1.val = a1) (ha2 : pa2.val = a2)
    (hk : ∀ m', (cell64 a1 v1.val ⋆ cell64 a2 v2.val ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v1 pa1 (.store (t := f64) v2 pa2 cont)) m :=
  wp_st_cell64 a1 v10 (sep3_assoc hm) ha1 fun _ hm1 =>
    wp_st_cell64 a2 v20 (fperm% hm1 : (cell64 a2 v20 ⋆ (cell64 a1 v1.val ⋆ R)) _) ha2 fun _ hm2 =>
      hk _ (fperm% hm2)

private theorem sub_mod4_zero (n : Nat) : (n - n % 4) % 4 = 0 := by
  have h : n - n % 4 = 4 * (n / 4) := Nat.sub_eq_of_eq_add (Nat.div_add_mod n 4).symm
  rw [h, Nat.mul_mod_right]

private theorem add4_le_of_lt_mod4 {i m : Nat} (hi : i < m)
    (him : i % 4 = 0) (hmm : m % 4 = 0) : i + 4 ≤ m := by
  have h1 : 4 * (i / 4) = i := by
    have := Nat.div_add_mod i 4; rw [him, Nat.add_zero] at this; exact this
  have h2 : 4 * (m / 4) = m := by
    have := Nat.div_add_mod m 4; rw [hmm, Nat.add_zero] at this; exact this
  have hlt : i / 4 < m / 4 := by
    rcases Nat.lt_or_ge (i / 4) (m / 4) with h | h
    · exact h
    · exact absurd (h2 ▸ h1 ▸ Nat.mul_le_mul_left 4 h) (Nat.not_le_of_gt hi)
  have hle := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hlt)
  rw [Nat.mul_succ, h1, h2] at hle
  exact hle

private theorem lt_pow64_of_lt_pow51 {x n : Nat} (hx : x ≤ n) (hn : n < 2 ^ 51) : x < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt hx hn) (by decide)

private theorem f64_nonneg_of_fcmp_lt_false {x : BitVec 64} (hx : f64IsFinite x = true)
    (h : fcmpLeaf .lt .d x 0#64 = false) : 0 ≤ f64ValRat x := by
  by_cases hnn : 0 ≤ f64ValRat x
  · exact hnn
  · exfalso
    have hlt := (fcmpLeaf_lt_zero_iff hx).mpr (rat_lt_of_not_le hnn)
    exact Bool.false_ne_true (h.symm.trans hlt)

/-! ## 2. FrameCalc WP Proofs for Scalar `iv64.h` Functions -/

private theorem rat_sub_zero' (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem rat_zero_sub' (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

/-- `f64_next_up` computes `ivNextUp x` bit-for-bit. -/
public theorem f64_next_up_wp (Γ : Env) :
    ∀ xs m Q X, f64NextUpSpec xs m Q X → Func.wp Γ f64_next_up_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_next_up_body
  unfold f64NextUpSpec ivNextUp at hQ
  dsimp only at hQ
  fsteps_straight
  fguard => hNan hNotNan
  · fsteps_straight
    have hNanBv : 0x7FF0000000000000#64 < (x &&& 0x7FFFFFFFFFFFFFFF#64) :=
      BitVec.lt_def.mpr hNan
    rw [ite_eq_left hNanBv] at hQ; exact hQ
  · have hNotNanBv : ¬(0x7FF0000000000000#64 < (x &&& 0x7FFFFFFFFFFFFFFF#64)) :=
      fun h => Nat.not_lt_of_ge hNotNan (BitVec.lt_def.mp h)
    rw [ite_eq_right hNotNanBv] at hQ
    fsteps_straight
    fguard => hInf hNotInf
    · fsteps_straight
      rw [ite_eq_left (beq_iff_eq.mpr hInf)] at hQ; exact hQ
    · rw [ite_eq_right (fun h => hNotInf (beq_iff_eq.mp h))] at hQ
      fsteps_straight
      fguard => hZero hNotZero
      · fsteps_straight
        rw [ite_eq_left (beq_iff_eq.mpr hZero)] at hQ; exact hQ
      · rw [ite_eq_right (fun h => hNotZero (beq_iff_eq.mp h))] at hQ
        fsteps_straight
        fguard => hNeg hPos
        · rw [ite_eq_left (bne_iff_ne.mpr hNeg)] at hQ
          fsteps_straight
          fguard => hNegEta hNotNegEta
          · fsteps_straight
            rw [ite_eq_left (beq_iff_eq.mpr hNegEta)] at hQ; exact hQ
          · fsteps_straight
            rw [ite_eq_right (fun h => hNotNegEta (beq_iff_eq.mp h))] at hQ; exact hQ
        · fsteps_straight
          rw [ite_eq_right (fun h => bne_iff_ne.mp h hPos)] at hQ; exact hQ

/-- `f64_next_dn` computes `ivNextDn x` bit-for-bit. -/
public theorem f64_next_dn_wp (Γ : Env) :
    ∀ xs m Q X, f64NextDnSpec xs m Q X → Func.wp Γ f64_next_dn_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_next_dn_body
  unfold f64NextDnSpec ivNextDn at hQ
  dsimp only at hQ
  fsteps_straight
  fguard => hNan hNotNan
  · fsteps_straight
    have hNanBv : 0x7FF0000000000000#64 < (x &&& 0x7FFFFFFFFFFFFFFF#64) :=
      BitVec.lt_def.mpr hNan
    rw [ite_eq_left hNanBv] at hQ; exact hQ
  · have hNotNanBv : ¬(0x7FF0000000000000#64 < (x &&& 0x7FFFFFFFFFFFFFFF#64)) :=
      fun h => Nat.not_lt_of_ge hNotNan (BitVec.lt_def.mp h)
    rw [ite_eq_right hNotNanBv] at hQ
    fsteps_straight
    fguard => hInf hNotInf
    · fsteps_straight
      rw [ite_eq_left (beq_iff_eq.mpr hInf)] at hQ; exact hQ
    · rw [ite_eq_right (fun h => hNotInf (beq_iff_eq.mp h))] at hQ
      fsteps_straight
      fguard => hZero hNotZero
      · fsteps_straight
        rw [ite_eq_left (beq_iff_eq.mpr hZero)] at hQ; exact hQ
      · rw [ite_eq_right (fun h => hNotZero (beq_iff_eq.mp h))] at hQ
        fsteps_straight
        fguard => hPos hNeg
        · fsteps_straight
          rw [ite_eq_left (beq_iff_eq.mpr hPos)] at hQ; exact hQ
        · fsteps_straight
          rw [ite_eq_right (fun h => hNeg (beq_iff_eq.mp h))] at hQ; exact hQ

/-- `f64_add_lo` satisfies `f64AddLoSpec`. -/
public theorem f64_add_lo_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64AddLoSpec xs m Q X → Func.wp Γ f64_add_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_add_lo_body
  fsteps_straight
  fguard => haF0 _
  · fsteps_straight
    fguard => hbF0 _
    · have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr haF0
      have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr hbF0
      fsteps_straight
      fguard => hbZ _
      · fsteps_straight
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hbZ
        exact hQ a fun _ => ⟨ha, hb, by rw [hb0, Rat.add_zero]; exact Rat.le_refl⟩
      · fsteps_straight
        fguard => haZ _
        · fsteps_straight
          have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp haZ
          exact hQ b fun _ => ⟨ha, hb, by rw [ha0, Rat.zero_add]; exact Rat.le_refl⟩
        · fsteps_straight
          rename_i r hRel
          refine head_wp_call (vs := (r, ())) rfl (hDn (r, ()) mem _ X ?_)
          unfold f64NextDnSpec; fsteps_straight
          exact hQ (ivNextDn r) fun hrf => by
            obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
            have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            exact ⟨ha, hb, hseq ▸ ivNextDn_le_of_nearestOrOverflow hno (hseq ▸ hrf)⟩
    · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)
  · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)

/-- `f64_add_hi` satisfies `f64AddHiSpec`. -/
public theorem f64_add_hi_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64AddHiSpec xs m Q X → Func.wp Γ f64_add_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_add_hi_body
  fsteps_straight
  fguard => haF0 _
  · fsteps_straight
    fguard => hbF0 _
    · have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr haF0
      have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr hbF0
      fsteps_straight
      fguard => hbZ _
      · fsteps_straight
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hbZ
        exact hQ a fun _ => ⟨ha, hb, by rw [hb0, Rat.add_zero]; exact Rat.le_refl⟩
      · fsteps_straight
        fguard => haZ _
        · fsteps_straight
          have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp haZ
          exact hQ b fun _ => ⟨ha, hb, by rw [ha0, Rat.zero_add]; exact Rat.le_refl⟩
        · fsteps_straight
          rename_i r hRel
          refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
          unfold f64NextUpSpec; fsteps_straight
          exact hQ (ivNextUp r) fun hrf => by
            obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
            have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            exact ⟨ha, hb, hseq ▸ le_ivNextUp_of_nearestOrOverflow hno (hseq ▸ hrf)⟩
    · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)
  · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)

/-- `f64_sub_lo` satisfies `f64SubLoSpec`. -/
public theorem f64_sub_lo_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64SubLoSpec xs m Q X → Func.wp Γ f64_sub_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_sub_lo_body
  fsteps_straight
  fguard => haF0 _
  · fsteps_straight
    fguard => hbF0 _
    · have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr haF0
      have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr hbF0
      fsteps_straight
      fguard => hbZ _
      · fsteps_straight
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hbZ
        exact hQ a fun _ => ⟨ha, hb, by rw [hb0, rat_sub_zero']; exact Rat.le_refl⟩
      · fsteps_straight
        fguard => haZ _
        · fsteps_straight
          have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp haZ
          exact hQ _ fun _ => ⟨ha, hb, by rw [f64ValRat_neg, ha0, rat_zero_sub']; exact Rat.le_refl⟩
        · fsteps_straight
          rename_i r hRel
          refine head_wp_call (vs := (r, ())) rfl (hDn (r, ()) mem _ X ?_)
          unfold f64NextDnSpec; fsteps_straight
          exact hQ (ivNextDn r) fun hrf => by
            obtain ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
            have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            exact ⟨ha, hb, hseq ▸ ivNextDn_le_of_nearestOrOverflow hno (hseq ▸ hrf)⟩
    · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)
  · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)

/-- `f64_sub_hi` satisfies `f64SubHiSpec`. -/
public theorem f64_sub_hi_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SubHiSpec xs m Q X → Func.wp Γ f64_sub_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_sub_hi_body
  fsteps_straight
  fguard => haF0 _
  · fsteps_straight
    fguard => hbF0 _
    · have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr haF0
      have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr hbF0
      fsteps_straight
      fguard => hbZ _
      · fsteps_straight
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hbZ
        exact hQ a fun _ => ⟨ha, hb, by rw [hb0, rat_sub_zero']; exact Rat.le_refl⟩
      · fsteps_straight
        fguard => haZ _
        · fsteps_straight
          have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp haZ
          exact hQ _ fun _ => ⟨ha, hb, by rw [f64ValRat_neg, ha0, rat_zero_sub']; exact Rat.le_refl⟩
        · fsteps_straight
          rename_i r hRel
          refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
          unfold f64NextUpSpec; fsteps_straight
          exact hQ (ivNextUp r) fun hrf => by
            obtain ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
            have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            exact ⟨ha, hb, hseq ▸ le_ivNextUp_of_nearestOrOverflow hno (hseq ▸ hrf)⟩
    · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)
  · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)

/-- `f64_mul_lo` satisfies `f64MulLoSpec`. -/
public theorem f64_mul_lo_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64MulLoSpec xs m Q X → Func.wp Γ f64_mul_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_mul_lo_body
  fsteps_straight
  fguard => haF0 _
  · fsteps_straight
    fguard => hbF0 _
    · have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr haF0
      have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr hbF0
      fsteps_straight
      fguard => haZ _
      · fsteps_straight
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp haZ
        exact hQ 0#64 fun _ =>
          ⟨ha, hb, by rw [f64ValRat_zero, ha0, Rat.zero_mul]; exact Rat.le_refl⟩
      · fsteps_straight
        fguard => hbZ _
        · fsteps_straight
          have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hbZ
          exact hQ 0#64 fun _ =>
            ⟨ha, hb, by rw [f64ValRat_zero, hb0, Rat.mul_zero]; exact Rat.le_refl⟩
        · fsteps_straight
          rename_i r hRel
          refine head_wp_call (vs := (r, ())) rfl (hDn (r, ()) mem _ X ?_)
          unfold f64NextDnSpec; fsteps_straight
          exact hQ (ivNextDn r) fun hrf => by
            obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
            have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            exact ⟨ha, hb, hpeq ▸ ivNextDn_le_of_nearestOrOverflow hno (hpeq ▸ hrf)⟩
    · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)
  · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)

/-- `f64_mul_hi` satisfies `f64MulHiSpec`. -/
public theorem f64_mul_hi_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64MulHiSpec xs m Q X → Func.wp Γ f64_mul_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_mul_hi_body
  fsteps_straight
  fguard => haF0 _
  · fsteps_straight
    fguard => hbF0 _
    · have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr haF0
      have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr hbF0
      fsteps_straight
      fguard => haZ _
      · fsteps_straight
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp haZ
        exact hQ 0#64 fun _ =>
          ⟨ha, hb, by rw [f64ValRat_zero, ha0, Rat.zero_mul]; exact Rat.le_refl⟩
      · fsteps_straight
        fguard => hbZ _
        · fsteps_straight
          have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hbZ
          exact hQ 0#64 fun _ =>
            ⟨ha, hb, by rw [f64ValRat_zero, hb0, Rat.mul_zero]; exact Rat.le_refl⟩
        · fsteps_straight
          rename_i r hRel
          refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
          unfold f64NextUpSpec; fsteps_straight
          exact hQ (ivNextUp r) fun hrf => by
            obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
            have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            exact ⟨ha, hb, hpeq ▸ le_ivNextUp_of_nearestOrOverflow hno (hpeq ▸ hrf)⟩
    · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)
  · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)

/-- `f64_div_lo` satisfies `f64DivLoSpec`. -/
public theorem f64_div_lo_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64DivLoSpec xs m Q X → Func.wp Γ f64_div_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_div_lo_body
  fsteps_straight
  fguard => haF0 _
  · fsteps_straight
    fguard => hbF0 _
    · have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr haF0
      have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr hbF0
      fsteps_straight
      fguard => _ hbNZ
      · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)
      · have hb0 : f64ValRat b ≠ 0 := fun h0 =>
          Bool.false_ne_true (hbNZ.symm.trans ((fcmpLeaf_eq_zero_iff hb).mpr h0))
        fsteps_straight
        fguard => haZ _
        · fsteps_straight
          have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp haZ
          exact hQ 0#64 fun _ =>
            ⟨ha, hb, hb0, by rw [f64ValRat_zero, ha0, Rat.div_def, Rat.zero_mul]; exact Rat.le_refl⟩
        · fsteps_straight
          rename_i hRel
          refine head_wp_call (vs := (r, ())) rfl (hDn (r, ()) mem _ X ?_)
          unfold f64NextDnSpec; dsimp only; fsteps_straight
          exact hQ (ivNextDn r) fun hrf => by
            obtain ⟨hnan, hno⟩ := fdiv_nearestOrOverflow ha hb hb0
            have hqeq : r = f64Div a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            exact ⟨ha, hb, hb0, hqeq ▸ ivNextDn_le_of_nearestOrOverflow hno (hqeq ▸ hrf)⟩
    · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)
  · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)

/-- `f64_div_hi` satisfies `f64DivHiSpec`. -/
public theorem f64_div_hi_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64DivHiSpec xs m Q X → Func.wp Γ f64_div_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_div_hi_body
  fsteps_straight
  fguard => haF0 _
  · fsteps_straight
    fguard => hbF0 _
    · have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr haF0
      have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr hbF0
      fsteps_straight
      fguard => _ hbNZ
      · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)
      · have hb0 : f64ValRat b ≠ 0 := fun h0 =>
          Bool.false_ne_true (hbNZ.symm.trans ((fcmpLeaf_eq_zero_iff hb).mpr h0))
        fsteps_straight
        fguard => haZ _
        · fsteps_straight
          have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp haZ
          exact hQ 0#64 fun _ =>
            ⟨ha, hb, hb0, by rw [f64ValRat_zero, ha0, Rat.div_def, Rat.zero_mul]; exact Rat.le_refl⟩
        · fsteps_straight
          rename_i hRel
          refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
          unfold f64NextUpSpec; dsimp only; fsteps_straight
          exact hQ (ivNextUp r) fun hrf => by
            obtain ⟨hnan, hno⟩ := fdiv_nearestOrOverflow ha hb hb0
            have hqeq : r = f64Div a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            exact ⟨ha, hb, hb0, hqeq ▸ le_ivNextUp_of_nearestOrOverflow hno (hqeq ▸ hrf)⟩
    · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)
  · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)

/-- `f64_sqrt_lo` satisfies `f64SqrtLoSpec` via `sqrt_bracket_rat` (zero `Real`!). -/
public theorem f64_sqrt_lo_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64SqrtLoSpec xs m Q X → Func.wp Γ f64_sqrt_lo_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_sqrt_lo_body
  fsteps_straight
  fguard => hxF0 _
  · have hx : f64IsFinite x = true := (f64IsFinite_iff_expMask x).mpr hxF0
    fsteps_straight
    fguard => _ hxNotLt
    · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)
    · have hxNN : 0 ≤ f64ValRat x := f64_nonneg_of_fcmp_lt_false hx hxNotLt
      fsteps_straight
      fguard => hxZ _
      · fsteps_straight
        have hx0 : f64ValRat x = 0 := (fcmpLeaf_eq_zero_iff hx).mp hxZ
        exact hQ 0#64 fun _ =>
          ⟨hx, by rw [hx0]; exact Rat.le_refl, by rw [f64ValRat_zero]; exact Rat.le_refl,
            by rw [f64ValRat_zero, hx0]; unfold ratSq; rw [Rat.zero_mul]; exact Rat.le_refl⟩
      · fsteps_straight
        rename_i hRel
        refine head_wp_call (vs := (r, ())) rfl (hDn (r, ()) mem _ X ?_)
        unfold f64NextDnSpec; dsimp only; fsteps_straight
        apply wp_unroll_group; intro Js hJs
        fsteps_straight
        fguard => _ hloNotLt
        · fsteps_straight
          exact hQ 0#64 fun _ =>
            ⟨hx, hxNN, by rw [f64ValRat_zero]; exact Rat.le_refl,
              by rw [f64ValRat_zero]; unfold ratSq; rw [Rat.zero_mul]; exact hxNN⟩
        · fsteps_straight
          exact hQ (ivNextDn r) fun hloFin => by
            obtain ⟨hnan, hrFin⟩ := fsqrt_finite_of_nonneg hx hxNN
            have hreq : r = f64Sqrt x := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            have ⟨_, hdnSq, _⟩ := sqrt_bracket_rat hx hxNN hrFin
            have hrNotNan := isFloatNaN_of_f64IsFinite_true hrFin
            rw [hreq] at hloFin hloNotLt ⊢
            have hdnFin : f64IsFinite (f64NextDn (f64Sqrt x)) = true := by
              rwa [← f64IsFinite_ivNextDn (f64Sqrt x) hrNotNan]
            have hloNN : 0 ≤ f64ValRat (ivNextDn (f64Sqrt x)) :=
              f64_nonneg_of_fcmp_lt_false hloFin hloNotLt
            rw [ivNextDn_valRat_eq_f64NextDn (f64Sqrt x) hrNotNan] at hloNN ⊢
            exact ⟨hx, hxNN, hloNN, hdnSq hdnFin hloNN⟩
  · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)

/-- `f64_sqrt_hi` satisfies `f64SqrtHiSpec` via `sqrt_bracket_rat` (zero `Real`!). -/
public theorem f64_sqrt_hi_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SqrtHiSpec xs m Q X → Func.wp Γ f64_sqrt_hi_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_sqrt_hi_body
  fsteps_straight
  fguard => hxF0 _
  · have hx : f64IsFinite x = true := (f64IsFinite_iff_expMask x).mpr hxF0
    fsteps_straight
    fguard => _ hxNotLt
    · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)
    · have hxNN : 0 ≤ f64ValRat x := f64_nonneg_of_fcmp_lt_false hx hxNotLt
      fsteps_straight
      fguard => hxZ _
      · fsteps_straight
        have hx0 : f64ValRat x = 0 := (fcmpLeaf_eq_zero_iff hx).mp hxZ
        exact hQ 0#64 fun _ =>
          ⟨hx, by rw [hx0]; exact Rat.le_refl, by rw [f64ValRat_zero]; exact Rat.le_refl,
            by rw [f64ValRat_zero, hx0]; unfold ratSq; rw [Rat.zero_mul]; exact Rat.le_refl⟩
      · fsteps_straight
        rename_i hRel
        refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
        unfold f64NextUpSpec; dsimp only; fsteps_straight
        exact hQ (ivNextUp r) fun hhiFin => by
          obtain ⟨hnan, hrFin⟩ := fsqrt_finite_of_nonneg hx hxNN
          have hreq : r = f64Sqrt x := floatResultRel_eq_pack_of_res_not_nan hRel hnan
          have ⟨hrNN, _, hupSq⟩ := sqrt_bracket_rat hx hxNN hrFin
          have hrNotNan := isFloatNaN_of_f64IsFinite_true hrFin
          rw [hreq] at hhiFin ⊢
          have hupFin : f64IsFinite (f64NextUp (f64Sqrt x)) = true := by
            rwa [← f64IsFinite_ivNextUp (f64Sqrt x) hrNotNan]
          have hlt := f64ValRat_lt_nextUp hrFin hupFin
          rw [ivNextUp_valRat_eq_f64NextUp (f64Sqrt x) hrNotNan]
          exact ⟨hx, hxNN, Rat.le_trans hrNN (Rat.le_of_lt hlt), hupSq hupFin⟩
  · fsteps_straight; exact hQ ivQNaNBits fun hf => absurd hf (by decide)

/-! ## 3. Pure 4-Way Unrolled Rump Dot-Product Invariants & Lemmas -/

/-- Pure 4-way Rump invariant for the unrolled main loop of `iv_dot_f64`. -/
private def dotLoop4Inv (as bs : List (BitVec 64)) (n4 : Nat)
    (s0 s1 s2 s3 a0 a1 a2 a3 i : BitVec 64) : Prop :=
  i.toNat ≤ n4 ∧ i.toNat % 4 = 0 ∧
  let q := i.toNat / 4
  let prodR (idx : Nat) : Rat := f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
  let exactR (idx : Nat) : Rat := f64ValRat (as.getD idx 0#64) * f64ValRat (bs.getD idx 0#64)
  (q = 0 → s0 = 0#64 ∧ s1 = 0#64 ∧ s2 = 0#64 ∧ s3 = 0#64 ∧
           a0 = 0#64 ∧ a1 = 0#64 ∧ a2 = 0#64 ∧ a3 = 0#64) ∧
  (1 ≤ q →
    (f64IsFinite s0 = true ∧ f64IsFinite s1 = true ∧ f64IsFinite s2 = true ∧
     f64IsFinite s3 = true ∧ f64IsFinite a0 = true ∧ f64IsFinite a1 = true ∧
     f64IsFinite a2 = true ∧ f64IsFinite a3 = true →
      (∀ idx < i.toNat,
        f64IsFinite (as.getD idx 0#64) = true ∧ f64IsFinite (bs.getD idx 0#64) = true ∧
        f64IsFinite (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64)) = true ∧
        MixedRnErr u64 eta64 (exactR idx) (prodR idx)) ∧
      (let E0 := (List.range q).foldl (fun acc k => acc + prodR (4 * k)) 0
       let A0 := (List.range q).foldl (fun acc k => acc + (prodR (4 * k)).abs) 0
       let E1 := (List.range q).foldl (fun acc k => acc + prodR (4 * k + 1)) 0
       let A1 := (List.range q).foldl (fun acc k => acc + (prodR (4 * k + 1)).abs) 0
       let E2 := (List.range q).foldl (fun acc k => acc + prodR (4 * k + 2)) 0
       let A2 := (List.range q).foldl (fun acc k => acc + (prodR (4 * k + 2)).abs) 0
       let E3 := (List.range q).foldl (fun acc k => acc + prodR (4 * k + 3)) 0
       let A3 := (List.range q).foldl (fun acc k => acc + (prodR (4 * k + 3)).abs) 0
       (f64ValRat s0 - E0).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A0 ∧
       (f64ValRat s1 - E1).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A1 ∧
       (f64ValRat s2 - E2).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A2 ∧
       (f64ValRat s3 - E3).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A3 ∧
       ratPow (1 - u64) (q - 1) * A0 ≤ f64ValRat a0 ∧
       ratPow (1 - u64) (q - 1) * A1 ≤ f64ValRat a1 ∧
       ratPow (1 - u64) (q - 1) * A2 ≤ f64ValRat a2 ∧
       ratPow (1 - u64) (q - 1) * A3 ≤ f64ValRat a3)))

/-- Pure tail-loop Rump invariant for `iv_dot_f64`. -/
private def dotTailInv (as bs : List (BitVec 64)) (n : Nat)
    (s abs_s i : BitVec 64) : Prop :=
  i.toNat ≤ n ∧
  let prodR (idx : Nat) : Rat := f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
  let exactR (idx : Nat) : Rat := f64ValRat (as.getD idx 0#64) * f64ValRat (bs.getD idx 0#64)
  (i.toNat = 0 → s = 0#64 ∧ abs_s = 0#64) ∧
  (1 ≤ i.toNat →
    f64IsFinite s = true ∧ f64IsFinite abs_s = true →
      (∀ idx < i.toNat,
        f64IsFinite (as.getD idx 0#64) = true ∧ f64IsFinite (bs.getD idx 0#64) = true ∧
        f64IsFinite (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64)) = true ∧
        MixedRnErr u64 eta64 (exactR idx) (prodR idx)) ∧
      let Sp := (List.range i.toNat).foldl (fun acc k => acc + prodR k) 0
      let P := (List.range i.toNat).foldl (fun acc k => acc + (prodR k).abs) 0
      0 ≤ f64ValRat abs_s ∧
      (f64ValRat s - Sp).abs ≤ (ratPow (1 + u64) (i.toNat - 1) - 1) * P ∧
      ratPow (1 - u64) (i.toNat - 1) * P ≤ f64ValRat abs_s)

private theorem foldl_range_sum_abs_le (f : Nat → Rat) :
    ∀ q : Nat,
      0 ≤ (List.range q).foldl (fun acc k => acc + (f k).abs) 0 ∧
      ((List.range q).foldl (fun acc k => acc + f k) 0).abs ≤
        (List.range q).foldl (fun acc k => acc + (f k).abs) 0
  | 0 => by simp
  | q + 1 => by
    obtain ⟨hnn, habs⟩ := foldl_range_sum_abs_le f q
    rw [foldl_range_step, foldl_range_step]
    have h1 := rat_abs_nonneg (f q)
    have h2 := rat_abs_add_le ((List.range q).foldl (fun acc k => acc + f k) 0) (f q)
    exact ⟨rat_add_nonneg hnn h1, Rat.le_trans h2 (rat_add_le_add habs Rat.le_refl)⟩

private theorem iv_dot_step_lane (sOld pNew sNew aOld aNew aBit bBit : BitVec 64)
    (qCur : Nat) (Eold Aold : Rat)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d aBit) (unpackFloat .d bBit)) pNew)
    (hsRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d sOld) (unpackFloat .d pNew)) sNew)
    (haRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d aOld) (unpackFloat .d (pNew &&& ivAbsMask))) aNew)
    (hsNewF : f64IsFinite sNew = true) (haNewF : f64IsFinite aNew = true)
    (h0 : qCur = 0 → sOld = 0#64 ∧ aOld = 0#64 ∧ Eold = 0 ∧ Aold = 0)
    (h1 : 1 ≤ qCur → 0 ≤ Aold ∧ Eold.abs ≤ Aold ∧
      (f64ValRat sOld - Eold).abs ≤ (ratPow (1 + u64) (qCur - 1) - 1) * Aold ∧
      ratPow (1 - u64) (qCur - 1) * Aold ≤ f64ValRat aOld) :
    f64IsFinite sOld = true ∧ f64IsFinite aOld = true ∧
    f64IsFinite aBit = true ∧ f64IsFinite bBit = true ∧
    f64IsFinite (f64Mul aBit bBit) = true ∧
    MixedRnErr u64 eta64 (f64ValRat aBit * f64ValRat bBit) (f64ValRat (f64Mul aBit bBit)) ∧
    (f64ValRat sNew - (Eold + f64ValRat (f64Mul aBit bBit))).abs ≤
      (ratPow (1 + u64) qCur - 1) * (Aold + (f64ValRat (f64Mul aBit bBit)).abs) ∧
    ratPow (1 - u64) qCur * (Aold + (f64ValRat (f64Mul aBit bBit)).abs) ≤ f64ValRat aNew := by
  have hsEq : sNew = f64Add sOld pNew := (floatResultRel_eq_pack_of_finite hsRel hsNewF).2
  have haEq : aNew = f64Add aOld (pNew &&& ivAbsMask) :=
    (floatResultRel_eq_pack_of_finite haRel haNewF).2
  obtain ⟨hsOldF, hpF⟩ := f64IsFinite_operands_of_fadd (hsEq ▸ hsNewF)
  obtain ⟨haOldF, hpAbsF⟩ := f64IsFinite_operands_of_fadd (haEq ▸ haNewF)
  have hpEq : pNew = f64Mul aBit bBit := (floatResultRel_eq_pack_of_finite hpRel hpF).2
  obtain ⟨haBF, hbBF⟩ := f64IsFinite_operands_of_fmul (hpEq ▸ hpF)
  have hmix := fmul_mixedRnErr haBF hbBF (hpEq ▸ hpF)
  have haddS := fadd_exact_subnormal_relErr hsOldF hpF (hsEq ▸ hsNewF)
  have haddA := fadd_exact_subnormal_relErr haOldF hpAbsF (haEq ▸ haNewF)
  rw [← hsEq] at haddS; rw [← haEq] at haddA
  rw [ivAbsMask, f64ValRat_fabs] at haddA
  refine ⟨hsOldF, haOldF, haBF, hbBF, hpEq ▸ hpF, hmix, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos qCur with rfl | hqp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0 rfl
      have hz := (fadd_zero_left_valRat hpF).2
      rw [hsEq, hz, hpEq, ratPow_zero, Rat.zero_add, Rat.sub_self]
      exact rat_zero_abs_le_zero_mul _
    · obtain ⟨hAnn, hEabs, hSprev, _⟩ := h1 hqp
      have hc := pureRelAdd_combine (dL := qCur - 1) (dR := 0) (Rat.le_of_lt u64_pos)
        hAnn (rat_abs_nonneg _) hEabs Rat.le_refl hSprev
        (by rw [ratPow_zero, Rat.sub_self]; exact rat_zero_abs_le_zero_mul _) haddS
      rw [Nat.max_eq_left (Nat.zero_le _), Nat.sub_add_cancel hqp, hpEq] at hc
      exact hc
  · rcases Nat.eq_zero_or_pos qCur with rfl | hqp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0 rfl
      have hz := (fadd_zero_left_valRat hpAbsF).2
      rw [haEq, hz, ivAbsMask, f64ValRat_fabs, hpEq, ratPow_zero, Rat.zero_add, Rat.one_mul]
      exact Rat.le_refl
    · obtain ⟨hAnn, _, _, hAprev⟩ := h1 hqp
      have hc := pureRelAbsAdd_combine (dL := qCur - 1) (dR := 0) (A_R := (f64ValRat pNew).abs)
        (Rat.le_of_lt u64_pos) u64_le_one hAnn (rat_abs_nonneg _) hAprev
        (by rw [ratPow_zero, Rat.one_mul]; exact Rat.le_refl) haddA
      rw [Nat.max_eq_left (Nat.zero_le _), Nat.sub_add_cancel hqp, hpEq] at hc
      exact hc

private theorem iv_dot_rump_finish {n : Nat} {as bs : List (BitVec 64)}
    {s abs_s nu_hi two_nu_hi denom_lo coeff_hi c_abs_hi n_eta_hi err_hi lo hi : BitVec 64}
    (hasL : as.length = n) (hbsL : bs.length = n)
    (hnPos : 1 ≤ n) (hnMax : n < 2 ^ 51)
    (hloF : f64IsFinite lo = true) (hhiF : f64IsFinite hi = true)
    (hdenF : f64IsFinite denom_lo = true) (hdenPos : 0 < f64ValRat denom_lo)
    (habsNN : 0 ≤ f64ValRat abs_s)
    (hprods : ∀ idx < n,
      f64IsFinite (as.getD idx 0#64) = true ∧ f64IsFinite (bs.getD idx 0#64) = true ∧
      f64IsFinite (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64)) = true ∧
      MixedRnErr u64 eta64 (f64ValRat (as.getD idx 0#64) * f64ValRat (bs.getD idx 0#64))
        (f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))))
    (hsumBd : (f64ValRat s - (List.range n).foldl (fun acc k =>
        acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0).abs ≤
      (ratPow (1 + u64) (n - 1) - 1) * (List.range n).foldl (fun acc k =>
        acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0)
    (habsPow : ratPow (1 - u64) (n - 1) * (List.range n).foldl (fun acc k =>
        acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0 ≤ f64ValRat abs_s)
    (hnu : f64IsFinite nu_hi = true → f64IsFinite (f64OfInt (n : Int)) = true ∧
      f64IsFinite ivUBits = true ∧
      f64ValRat (f64OfInt (n : Int)) * f64ValRat ivUBits ≤ f64ValRat nu_hi)
    (h2nu : f64IsFinite two_nu_hi = true → f64IsFinite 0x4000000000000000#64 = true ∧
      f64IsFinite nu_hi = true ∧
      f64ValRat 0x4000000000000000#64 * f64ValRat nu_hi ≤ f64ValRat two_nu_hi)
    (hden : f64IsFinite denom_lo = true → f64IsFinite 0x3FF0000000000000#64 = true ∧
      f64IsFinite two_nu_hi = true ∧
      f64ValRat denom_lo ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat two_nu_hi)
    (hcoeff : f64IsFinite coeff_hi = true → f64IsFinite nu_hi = true ∧
      f64IsFinite denom_lo = true ∧ f64ValRat denom_lo ≠ 0 ∧
      f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (hcabs : f64IsFinite c_abs_hi = true → f64IsFinite coeff_hi = true ∧
      f64IsFinite abs_s = true ∧ f64ValRat coeff_hi * f64ValRat abs_s ≤ f64ValRat c_abs_hi)
    (hneta : f64IsFinite n_eta_hi = true → f64IsFinite (f64OfInt (n : Int)) = true ∧
      f64IsFinite ivEtaBits = true ∧
      f64ValRat (f64OfInt (n : Int)) * f64ValRat ivEtaBits ≤ f64ValRat n_eta_hi)
    (herr : f64IsFinite err_hi = true → f64IsFinite c_abs_hi = true ∧
      f64IsFinite n_eta_hi = true ∧ f64ValRat c_abs_hi + f64ValRat n_eta_hi ≤ f64ValRat err_hi)
    (hlo : f64IsFinite lo = true → f64IsFinite s = true ∧ f64IsFinite err_hi = true ∧
      f64ValRat lo ≤ f64ValRat s - f64ValRat err_hi)
    (hhi : f64IsFinite hi = true → f64IsFinite s = true ∧ f64IsFinite err_hi = true ∧
      f64ValRat s + f64ValRat err_hi ≤ f64ValRat hi) :
    let aVec : RVec n := fun i => f64ValRat (as.getD i.val 0#64)
    let bVec : RVec n := fun i => f64ValRat (bs.getD i.val 0#64)
    f64ValRat lo ≤ dot aVec bVec ∧ dot aVec bVec ≤ f64ValRat hi := by
  have hnf := uitofp64_exact_lt_2_53 n (Nat.lt_trans hnMax (by decide))
  have hPnn : 0 ≤ (List.range n).foldl (fun acc k =>
      acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0 :=
    (foldl_range_sum_abs_le (fun k => f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) n).1
  have hBern := one_sub_mul_le_pow (Rat.le_of_lt u64_pos) u64_le_one (n - 1)
  have habsLin : (1 - ((n - 1 : Nat) : Rat) * u64) *
      (List.range n).foldl (fun acc k =>
        acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0 ≤
      f64ValRat abs_s :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hBern hPnn) habsPow
  have hProdInv := sum_mixedRnErr_inv_bound (Rat.le_of_lt u64_pos) u64_lt_one
    (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64))
    (fun k => f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64)))
    (fun k => if hk : k < n then (hprods k hk).2.2.2
      else by
        have hge : n ≤ k := Nat.le_of_not_lt hk
        have haBit : as.getD k 0#64 = 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (hasL ▸ hge), Option.getD_none]
        have hbBit : bs.getD k 0#64 = 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (hbsL ▸ hge), Option.getD_none]
        rw [haBit, hbBit, show f64Mul 0#64 0#64 = 0#64 by decide, f64ValRat_zero]
        unfold MixedRnErr
        rw [Rat.zero_mul, Rat.sub_self, rat_abs_eq, ite_eq_left Rat.le_refl, Rat.mul_zero,
          Rat.zero_add]
        exact Rat.le_of_lt eta64_pos) n
  have hloB := hlo hloF; have hhiB := hhi hhiF
  have herrB := herr hloB.2.1
  have hcabsB := hcabs herrB.1; have hnetaB := hneta herrB.2.1
  have hcoeffB := hcoeff hcabsB.1
  have hdenB := hden hdenF
  have h2nuB := h2nu hdenB.2.1
  have hnuB := hnu h2nuB.2.1
  have hdotEq : dot (fun i : Fin n => f64ValRat (as.getD i.val 0#64))
      (fun i : Fin n => f64ValRat (bs.getD i.val 0#64)) =
      (List.range n).foldl (fun acc k =>
        acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0 :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  have hErrGe : f64ValRat coeff_hi * f64ValRat abs_s + (n : Rat) * (2 * eta64) ≤
      f64ValRat err_hi := by
    rw [hnf.2, ivEtaBits, f64ValRat_ivEta] at hnetaB
    exact Rat.le_trans (rat_add_le_add hcabsB.2.2 hnetaB.2.2) herrB.2.2
  have hEnc := iv_dot_rump_enclosure hnPos hnMax hPnn habsNN hsumBd habsLin hProdInv
    (by rw [hnf.2, ivUBits, f64ValRat_u64] at hnuB; exact hnuB.2.2)
    (by rw [f64ValRat_two] at h2nuB; exact h2nuB.2.2)
    (by rw [f64ValRat_one] at hdenB; exact hdenB.2.2)
    hdenPos hcoeffB.2.2.2 hErrGe hloB.2.2 hhiB.2.2
  dsimp only; rwa [hdotEq]

private theorem dotLoop4Inv_step (as bs : List (BitVec 64)) (n4 : Nat)
    (s0 s1 s2 s3 a0 a1 a2 a3 i p0 p1 p2 p3 s0' s1' s2' s3' a0' a1' a2' a3' : BitVec 64)
    (hiLt : i.toNat < n4) (hn4 : n4 < 2 ^ 51) (hn4Mod4 : n4 % 4 = 0)
    (hinv : dotLoop4Inv as bs n4 s0 s1 s2 s3 a0 a1 a2 a3 i)
    (hp0 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))) p0)
    (hp1 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (as.getD (i.toNat + 1) 0#64))
      (unpackFloat .d (bs.getD (i.toNat + 1) 0#64))) p1)
    (hp2 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (as.getD (i.toNat + 2) 0#64))
      (unpackFloat .d (bs.getD (i.toNat + 2) 0#64))) p2)
    (hp3 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (as.getD (i.toNat + 3) 0#64))
      (unpackFloat .d (bs.getD (i.toNat + 3) 0#64))) p3)
    (hs0' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s0) (unpackFloat .d p0)) s0')
    (hs1' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s1) (unpackFloat .d p1)) s1')
    (hs2' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s2) (unpackFloat .d p2)) s2')
    (hs3' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s3) (unpackFloat .d p3)) s3')
    (ha0' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a0) (unpackFloat .d (p0 &&& ivAbsMask))) a0')
    (ha1' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a1) (unpackFloat .d (p1 &&& ivAbsMask))) a1')
    (ha2' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a2) (unpackFloat .d (p2 &&& ivAbsMask))) a2')
    (ha3' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a3) (unpackFloat .d (p3 &&& ivAbsMask))) a3') :
    dotLoop4Inv as bs n4 s0' s1' s2' s3' a0' a1' a2' a3' (i + (4 : BitVec 64)) := by
  rcases hinv with ⟨hiLe, hiMod4, hq0, hq1⟩
  have hi4Le : i.toNat + 4 ≤ n4 := add4_le_of_lt_mod4 hiLt hiMod4 hn4Mod4
  have hi4 : (i + (4 : BitVec 64)).toNat = i.toNat + 4 :=
    bv64_add_toNat i 4 (lt_pow64_of_lt_pow51 hi4Le hn4)
  have hqStep : (i + (4 : BitVec 64)).toNat / 4 = i.toNat / 4 + 1 := by
    rw [hi4, Nat.add_div_right _ (by decide)]
  have hi4Mod : (i + (4 : BitVec 64)).toNat % 4 = 0 := by
    rw [hi4, Nat.add_mod_right, hiMod4]
  refine ⟨hi4 ▸ hi4Le, hi4Mod, fun h => absurd (hqStep ▸ h) (Nat.succ_ne_zero _),
    fun _ hfinAll => ?_⟩
  obtain ⟨hs0f', hs1f', hs2f', hs3f', ha0f', ha1f', ha2f', ha3f'⟩ := hfinAll
  have hs0OldF := (f64IsFinite_operands_of_fadd
    ((floatResultRel_eq_pack_of_finite hs0' hs0f').2 ▸ hs0f')).1
  have hs1OldF := (f64IsFinite_operands_of_fadd
    ((floatResultRel_eq_pack_of_finite hs1' hs1f').2 ▸ hs1f')).1
  have hs2OldF := (f64IsFinite_operands_of_fadd
    ((floatResultRel_eq_pack_of_finite hs2' hs2f').2 ▸ hs2f')).1
  have hs3OldF := (f64IsFinite_operands_of_fadd
    ((floatResultRel_eq_pack_of_finite hs3' hs3f').2 ▸ hs3f')).1
  have ha0OldF := (f64IsFinite_operands_of_fadd
    ((floatResultRel_eq_pack_of_finite ha0' ha0f').2 ▸ ha0f')).1
  have ha1OldF := (f64IsFinite_operands_of_fadd
    ((floatResultRel_eq_pack_of_finite ha1' ha1f').2 ▸ ha1f')).1
  have ha2OldF := (f64IsFinite_operands_of_fadd
    ((floatResultRel_eq_pack_of_finite ha2' ha2f').2 ▸ ha2f')).1
  have ha3OldF := (f64IsFinite_operands_of_fadd
    ((floatResultRel_eq_pack_of_finite ha3' ha3f').2 ▸ ha3f')).1
  let q := i.toNat / 4
  have h4q : 4 * q = i.toNat := by
    have := Nat.div_add_mod i.toNat 4; rw [hiMod4, Nat.add_zero] at this; exact this
  let prodR (idx : Nat) : Rat :=
    f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
  have hL0 := iv_dot_step_lane s0 p0 s0' a0 a0'
    (as.getD i.toNat 0#64) (bs.getD i.toNat 0#64) q
    ((List.range q).foldl (fun acc k => acc + prodR (4 * k)) 0)
    ((List.range q).foldl (fun acc k => acc + (prodR (4 * k)).abs) 0)
    hp0 hs0' ha0' hs0f' ha0f'
    (fun h0 => by
      obtain ⟨rfl, _, _, _, rfl, _, _, _⟩ := hq0 h0
      rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun h1 => by
      have hprev := (hq1 h1 ⟨hs0OldF, hs1OldF, hs2OldF, hs3OldF,
        ha0OldF, ha1OldF, ha2OldF, ha3OldF⟩).2
      have hba := foldl_range_sum_abs_le (fun k => prodR (4 * k)) q
      exact ⟨hba.1, hba.2, hprev.1, hprev.2.2.2.2.1⟩)
  have hL1 := iv_dot_step_lane s1 p1 s1' a1 a1'
    (as.getD (i.toNat + 1) 0#64) (bs.getD (i.toNat + 1) 0#64) q
    ((List.range q).foldl (fun acc k => acc + prodR (4 * k + 1)) 0)
    ((List.range q).foldl (fun acc k => acc + (prodR (4 * k + 1)).abs) 0)
    hp1 hs1' ha1' hs1f' ha1f'
    (fun h0 => by
      obtain ⟨_, rfl, _, _, _, rfl, _, _⟩ := hq0 h0
      rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun h1 => by
      have hprev := (hq1 h1 ⟨hs0OldF, hs1OldF, hs2OldF, hs3OldF,
        ha0OldF, ha1OldF, ha2OldF, ha3OldF⟩).2
      have hba := foldl_range_sum_abs_le (fun k => prodR (4 * k + 1)) q
      exact ⟨hba.1, hba.2, hprev.2.1, hprev.2.2.2.2.2.1⟩)
  have hL2 := iv_dot_step_lane s2 p2 s2' a2 a2'
    (as.getD (i.toNat + 2) 0#64) (bs.getD (i.toNat + 2) 0#64) q
    ((List.range q).foldl (fun acc k => acc + prodR (4 * k + 2)) 0)
    ((List.range q).foldl (fun acc k => acc + (prodR (4 * k + 2)).abs) 0)
    hp2 hs2' ha2' hs2f' ha2f'
    (fun h0 => by
      obtain ⟨_, _, rfl, _, _, _, rfl, _⟩ := hq0 h0
      rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun h1 => by
      have hprev := (hq1 h1 ⟨hs0OldF, hs1OldF, hs2OldF, hs3OldF,
        ha0OldF, ha1OldF, ha2OldF, ha3OldF⟩).2
      have hba := foldl_range_sum_abs_le (fun k => prodR (4 * k + 2)) q
      exact ⟨hba.1, hba.2, hprev.2.2.1, hprev.2.2.2.2.2.2.1⟩)
  have hL3 := iv_dot_step_lane s3 p3 s3' a3 a3'
    (as.getD (i.toNat + 3) 0#64) (bs.getD (i.toNat + 3) 0#64) q
    ((List.range q).foldl (fun acc k => acc + prodR (4 * k + 3)) 0)
    ((List.range q).foldl (fun acc k => acc + (prodR (4 * k + 3)).abs) 0)
    hp3 hs3' ha3' hs3f' ha3f'
    (fun h0 => by
      obtain ⟨_, _, _, rfl, _, _, _, rfl⟩ := hq0 h0
      rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun h1 => by
      have hprev := (hq1 h1 ⟨hs0OldF, hs1OldF, hs2OldF, hs3OldF,
        ha0OldF, ha1OldF, ha2OldF, ha3OldF⟩).2
      have hba := foldl_range_sum_abs_le (fun k => prodR (4 * k + 3)) q
      exact ⟨hba.1, hba.2, hprev.2.2.2.1, hprev.2.2.2.2.2.2.2⟩)
  constructor
  · intro idx hidx
    rw [hi4] at hidx
    by_cases hlt : idx < i.toNat
    · have hqPos : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with h0 | hp
        · rw [h0] at h4q; exact absurd (h4q ▸ hlt) (Nat.not_lt_zero _)
        · exact hp
      exact (hq1 hqPos ⟨hs0OldF, hs1OldF, hs2OldF, hs3OldF,
        ha0OldF, ha1OldF, ha2OldF, ha3OldF⟩).1 idx hlt
    · have hge := Nat.le_of_not_lt hlt
      have hdiff : idx - i.toNat < 4 := Nat.sub_lt_left_of_lt_add hge hidx
      have hEq : idx = i.toNat + (idx - i.toNat) := (Nat.add_sub_of_le hge).symm
      rw [hEq]
      match idx - i.toNat, hdiff with
      | 0, _ => exact ⟨hL0.2.2.1, hL0.2.2.2.1, hL0.2.2.2.2.1, hL0.2.2.2.2.2.1⟩
      | 1, _ => exact ⟨hL1.2.2.1, hL1.2.2.2.1, hL1.2.2.2.2.1, hL1.2.2.2.2.2.1⟩
      | 2, _ => exact ⟨hL2.2.2.1, hL2.2.2.2.1, hL2.2.2.2.2.1, hL2.2.2.2.2.2.1⟩
      | 3, _ => exact ⟨hL3.2.2.1, hL3.2.2.2.1, hL3.2.2.2.2.1, hL3.2.2.2.2.2.1⟩
      | _ + 4, hd => exact absurd hd (Nat.not_lt_of_ge (Nat.le_add_left 4 _))
  · dsimp only
    rw [hqStep, Nat.add_sub_cancel]
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [q] at h4q
    rw [h4q]
    dsimp only [q, prodR] at hL0 hL1 hL2 hL3
    exact ⟨hL0.2.2.2.2.2.2.1, hL1.2.2.2.2.2.2.1, hL2.2.2.2.2.2.2.1, hL3.2.2.2.2.2.2.1,
      hL0.2.2.2.2.2.2.2, hL1.2.2.2.2.2.2.2, hL2.2.2.2.2.2.2.2, hL3.2.2.2.2.2.2.2⟩

private theorem dotLoop4Inv_to_tailInv {as bs : List (BitVec 64)} {n n4 : Nat}
    {s0 s1 s2 s3 a0 a1 a2 a3 s01 s23 s a01 a23 abs_s i : BitVec 64}
    (hn4Le : n4 ≤ n) (hiEq : i.toNat = n4)
    (hinv : dotLoop4Inv as bs n4 s0 s1 s2 s3 a0 a1 a2 a3 i)
    (hs01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s0) (unpackFloat .d s1)) s01)
    (hs23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s2) (unpackFloat .d s3)) s23)
    (hs : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s01) (unpackFloat .d s23)) s)
    (ha01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a0) (unpackFloat .d a1)) a01)
    (ha23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a2) (unpackFloat .d a3)) a23)
    (ha : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a01) (unpackFloat .d a23)) abs_s) :
    dotTailInv as bs n s abs_s i := by
  rcases hinv with ⟨_, hiMod4, hq0, hq1⟩
  refine ⟨hiEq ▸ hn4Le, fun h0 => ?_, fun h1 hf => ?_⟩
  · have hq0' : i.toNat / 4 = 0 := by rw [h0]
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hq0 hq0'
    have hadd0 : (UnpackedFloat.add .binary64 (unpackFloat .d 0#64)
        (unpackFloat .d 0#64)).isNaN = false := rfl
    have hz : f64Add 0#64 0#64 = 0#64 := by decide
    have hs01z : s01 = 0#64 := (floatResultRel_eq_pack_of_res_not_nan hs01 hadd0).trans hz
    have hs23z : s23 = 0#64 := (floatResultRel_eq_pack_of_res_not_nan hs23 hadd0).trans hz
    rw [hs01z, hs23z] at hs
    have hsz : s = 0#64 := (floatResultRel_eq_pack_of_res_not_nan hs hadd0).trans hz
    have ha01z : a01 = 0#64 := (floatResultRel_eq_pack_of_res_not_nan ha01 hadd0).trans hz
    have ha23z : a23 = 0#64 := (floatResultRel_eq_pack_of_res_not_nan ha23 hadd0).trans hz
    rw [ha01z, ha23z] at ha
    have haz : abs_s = 0#64 := (floatResultRel_eq_pack_of_res_not_nan ha hadd0).trans hz
    exact ⟨hsz, haz⟩
  · let q := i.toNat / 4
    have h4q : i.toNat = 4 * q := by
      have := Nat.div_add_mod i.toNat 4; rw [hiMod4, Nat.add_zero] at this; exact this.symm
    have hqp : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | hp
      · rw [h0, Nat.mul_zero] at h4q
        exact absurd (by rw [h4q] at h1; exact h1) (Nat.not_succ_le_zero 0)
      · exact hp
    obtain ⟨hsf, haf⟩ := hf
    have hsEq : s = f64Add s01 s23 := (floatResultRel_eq_pack_of_finite hs hsf).2
    have haEq : abs_s = f64Add a01 a23 := (floatResultRel_eq_pack_of_finite ha haf).2
    obtain ⟨hs01f, hs23f⟩ := f64IsFinite_operands_of_fadd (hsEq ▸ hsf)
    obtain ⟨ha01f, ha23f⟩ := f64IsFinite_operands_of_fadd (haEq ▸ haf)
    have hs01Eq : s01 = f64Add s0 s1 := (floatResultRel_eq_pack_of_finite hs01 hs01f).2
    have hs23Eq : s23 = f64Add s2 s3 := (floatResultRel_eq_pack_of_finite hs23 hs23f).2
    have ha01Eq : a01 = f64Add a0 a1 := (floatResultRel_eq_pack_of_finite ha01 ha01f).2
    have ha23Eq : a23 = f64Add a2 a3 := (floatResultRel_eq_pack_of_finite ha23 ha23f).2
    obtain ⟨hs0f, hs1f⟩ := f64IsFinite_operands_of_fadd (hs01Eq ▸ hs01f)
    obtain ⟨hs2f, hs3f⟩ := f64IsFinite_operands_of_fadd (hs23Eq ▸ hs23f)
    obtain ⟨ha0f, ha1f⟩ := f64IsFinite_operands_of_fadd (ha01Eq ▸ ha01f)
    obtain ⟨ha2f, ha3f⟩ := f64IsFinite_operands_of_fadd (ha23Eq ▸ ha23f)
    obtain ⟨hprods, hlanes⟩ := hq1 hqp ⟨hs0f, hs1f, hs2f, hs3f, ha0f, ha1f, ha2f, ha3f⟩
    let prodR (idx : Nat) : Rat := f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
    have hb0 := foldl_range_sum_abs_le (fun k => prodR (4 * k)) q
    have hb1 := foldl_range_sum_abs_le (fun k => prodR (4 * k + 1)) q
    have hb2 := foldl_range_sum_abs_le (fun k => prodR (4 * k + 2)) q
    have hb3 := foldl_range_sum_abs_le (fun k => prodR (4 * k + 3)) q
    obtain ⟨hCombS, hCombA⟩ := iv_dot_combine_tree hqp
      hb0.1 hb1.1 hb2.1 hb3.1 hb0.2 hb1.2 hb2.2 hb3.2
      hs01Eq hs23Eq hsEq ha01Eq ha23Eq haEq hsf haf
      hlanes.1 hlanes.2.1 hlanes.2.2.1 hlanes.2.2.2.1
      hlanes.2.2.2.2.1 hlanes.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.2
    have hdep : q + 1 ≤ i.toNat - 1 := h4q ▸ lane_sum_depth_le q hqp
    have hMonoP := ratPow_mono_of_ge_one one_le_one_add_u64 hdep
    have hAntiM := ratPow_antitone_le zero_le_one_sub_u64 one_sub_u64_le_one hdep
    have hSfl := foldl_range_four_lanes prodR q
    have hAfl := foldl_range_four_lanes (fun k => (prodR k).abs) q
    have hAnn : 0 ≤ (List.range (4 * q)).foldl (fun acc k => acc + (prodR k).abs) 0 := by
      rw [hAfl]; exact rat_add_nonneg (rat_add_nonneg hb0.1 hb1.1) (rat_add_nonneg hb2.1 hb3.1)
    have hPnn1 := ratPow_nonneg zero_le_one_sub_u64 (i.toNat - 1)
    let Atot := (List.range (4 * q)).foldl (fun acc k => acc + (prodR k).abs) 0
    have h1' : (ratPow (1 + u64) (q + 1) - 1) * Atot ≤
        (ratPow (1 + u64) (4 * q - 1) - 1) * Atot :=
      Rat.mul_le_mul_of_nonneg_right (rat_sub_le_sub_right 1 (h4q ▸ hMonoP)) hAnn
    have h2' : ratPow (1 - u64) (4 * q - 1) * Atot ≤ ratPow (1 - u64) (q + 1) * Atot :=
      Rat.mul_le_mul_of_nonneg_right (h4q ▸ hAntiM) hAnn
    have h3' : 0 ≤ ratPow (1 - u64) (4 * q - 1) * Atot :=
      Rat.mul_nonneg (h4q ▸ hPnn1) hAnn
    have hAfl' : Atot = _ := hAfl
    rw [hAfl'] at h1' h2' h3'
    refine ⟨hprods, ?_⟩
    dsimp only; rw [h4q, hSfl, hAfl]
    exact ⟨Rat.le_trans h3' (Rat.le_trans h2' hCombA),
      Rat.le_trans hCombS h1', Rat.le_trans h2' hCombA⟩

private theorem dotTailInv_step {as bs : List (BitVec 64)} {n : Nat}
    {s abs_s j pNew sNew aNew : BitVec 64}
    (hjLt : j.toNat < n) (hnMax : n < 2 ^ 51)
    (hinv : dotTailInv as bs n s abs_s j)
    (hpNew : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (as.getD j.toNat 0#64)) (unpackFloat .d (bs.getD j.toNat 0#64))) pNew)
    (hsNew : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s) (unpackFloat .d pNew)) sNew)
    (haNew : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d abs_s) (unpackFloat .d (pNew &&& ivAbsMask))) aNew) :
    dotTailInv as bs n sNew aNew (j + 1#64) := by
  rcases hinv with ⟨hjLe, hj0, hj1⟩
  have hj1' : (j + 1#64).toNat = j.toNat + 1 :=
    bv64_add1_toNat j (lt_pow64_of_lt_pow51 hjLt hnMax)
  refine ⟨hj1' ▸ hjLt, fun h => absurd (hj1' ▸ h) (Nat.succ_ne_zero _), fun _ hf => ?_⟩
  obtain ⟨hsNewF, haNewF⟩ := hf
  let prodR (idx : Nat) : Rat := f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
  have hsOldF := (f64IsFinite_operands_of_fadd
    ((floatResultRel_eq_pack_of_finite hsNew hsNewF).2 ▸ hsNewF)).1
  have haOldF := (f64IsFinite_operands_of_fadd
    ((floatResultRel_eq_pack_of_finite haNew haNewF).2 ▸ haNewF)).1
  have hStep := iv_dot_step_lane s pNew sNew abs_s aNew
    (as.getD j.toNat 0#64) (bs.getD j.toNat 0#64) j.toNat
    ((List.range j.toNat).foldl (fun acc k => acc + prodR k) 0)
    ((List.range j.toNat).foldl (fun acc k => acc + (prodR k).abs) 0)
    hpNew hsNew haNew hsNewF haNewF
    (fun h0 => by obtain ⟨rfl, rfl⟩ := hj0 h0; rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun h1 => by
      have hprev := hj1 h1 ⟨hsOldF, haOldF⟩
      have hba := foldl_range_sum_abs_le prodR j.toNat
      exact ⟨hba.1, hba.2, hprev.2.2.1, hprev.2.2.2⟩)
  constructor
  · intro idx hidx
    rw [hj1'] at hidx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with hlt | rfl
    · exact (hj1 (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt) ⟨hsOldF, haOldF⟩).1 idx hlt
    · exact ⟨hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1⟩
  · dsimp only
    rw [hj1', Nat.add_sub_cancel, foldl_range_step, foldl_range_step]
    have hba := foldl_range_sum_abs_le prodR j.toNat
    have hAnn : 0 ≤ (List.range j.toNat).foldl
        (fun acc k => acc + (prodR k).abs) 0 + (prodR j.toNat).abs :=
      rat_add_nonneg hba.1 (rat_abs_nonneg (prodR j.toNat))
    have hPnn := Rat.mul_nonneg (ratPow_nonneg zero_le_one_sub_u64 j.toNat) hAnn
    dsimp only [prodR] at hStep hPnn hAnn
    exact ⟨Rat.le_trans hPnn hStep.2.2.2.2.2.2.2, hStep.2.2.2.2.2.2.1, hStep.2.2.2.2.2.2.2⟩

private theorem dot_ez_step {as bs : List (BitVec 64)} {n : Nat} {k : BitVec 64}
    (hkLt : k.toNat < n) (hk1 : (k + 1#64).toNat = k.toNat + 1)
    (hEz : ∀ idx < k.toNat,
      f64ValRat (as.getD idx 0#64) = 0 ∨ f64ValRat (bs.getD idx 0#64) = 0)
    (hCur : f64ValRat (as.getD k.toNat 0#64) = 0 ∨ f64ValRat (bs.getD k.toNat 0#64) = 0) :
    (k + 1#64).toNat ≤ n ∧ ∀ idx < (k + 1#64).toNat,
      f64ValRat (as.getD idx 0#64) = 0 ∨ f64ValRat (bs.getD idx 0#64) = 0 := by
  refine ⟨hk1 ▸ hkLt, fun idx hidx => ?_⟩
  rw [hk1] at hidx
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with hlt | rfl
  · exact hEz idx hlt
  · exact hCur

/-! ## 4. `iv_dot_f64_wp` & `iv_norm2_sq_f64_wp` -/

/-- `iv_dot_f64` satisfies `ivDotF64Spec` via `iv_dot_rump_enclosure`. -/
public theorem iv_dot_f64_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec) :
    ∀ xs m Q X, ivDotF64Spec xs m Q X → Func.wp Γ iv_dot_f64_body xs m Q X := by
  rintro ⟨aPtr, bPtr, n, loPtr, hiPtr, ⟨⟩⟩ mem Q X
    ⟨as, bs, lo0, hi0, R, hm, hAB, hasL, hbsL, hn58, hQ⟩
  unfold Func.wp iv_dot_f64_body
  have hfail : ∀ m', (cell64 loPtr ivNInfBits ⋆ cell64 hiPtr ivPInfBits ⋆ R) m' →
      Q (false, ()) m' := fun m' hm' => hQ false ivNInfBits ivPInfBits m' hm' (fun h => nomatch h)
  fsteps_straight
  fguard => hnEq0 hnNe0
  · fsteps_straight
    have hn0 : n.toNat = 0 := by rw [hnEq0]; rfl
    have hnoFin : ∀ i : Fin n.toNat, False := fun i =>
      Nat.not_lt_zero i.val (by rw [← hn0]; exact i.isLt)
    refine wp_st_cell64_pair hm rfl rfl fun _ hm2 => ?_
    exact hQ true 0#64 0#64 _ hm2 fun _ => by
      refine ⟨f64IsFinite_zero, f64IsFinite_zero, fun i => False.elim (hnoFin i), ?_⟩
      have hd0 : dot (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64))
          (fun i : Fin n.toNat => f64ValRat (bs.getD i.val 0#64)) = 0 := by
        unfold dot
        rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => False.elim (hnoFin i)), hn0]; rfl
      dsimp only; rw [hd0, f64ValRat_zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩
  fsteps_straight
  fguard => _ hnLtMax0
  · fsteps_straight
    refine wp_st_cell64 loPtr lo0 (sep3_assoc hm) rfl fun _ hm1 => ?_; fsteps_straight
    refine wp_st_cell64 hiPtr hi0 (fperm% hm1 : (cell64 hiPtr hi0 ⋆ (cell64 loPtr _ ⋆ R)) _) rfl
      fun _ hm2 => ?_; fsteps_straight
    exact hfail _ (fperm% hm2)
  have hnPos : 1 ≤ n.toNat := Nat.pos_of_ne_zero fun h => hnNe0 (BitVec.eq_of_toNat_eq h)
  have hnMax : n.toNat < 2 ^ 51 := hnLtMax0
  let n4 := (n &&& ~~~(3 : BitVec 64)).toNat
  have hn4_eq : n4 = n.toNat - n.toNat % 4 := bv64_and_not3_toNat n
  have hn4Le : n4 ≤ n.toNat := hn4_eq ▸ Nat.sub_le _ _
  have hn4Mod : n4 % 4 = 0 := hn4_eq ▸ sub_mod4_zero n.toNat
  have hn4Max : n4 < 2 ^ 51 := Nat.lt_of_le_of_lt hn4Le hnMax
  have hAB_m : (∃ Ra, (array64 aPtr as ⋆ Ra) mem) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mem) := by
    rw [sep_iff] at hm; rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
    obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB m2 h2
    exact ⟨⟨(cell64 loPtr lo0 ⋆ cell64 hiPtr hi0) ⋆ Ra,
      fperm% (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRa⟩)⟩,
      ⟨(cell64 loPtr lo0 ⋆ cell64 hiPtr hi0) ⋆ Rb,
      fperm% (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRb⟩)⟩⟩
  obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB_m
  fsteps_straight
  -- Loop 1: 4-way unrolled accumulation `while (i < n4)`
  refine wp_loop_inv_same (ts := [f64, f64, f64, f64, f64, f64, f64, f64, i64])
    (fun (s0, s1, s2, s3, a0, a1, a2, a3, i, ()) =>
      dotLoop4Inv as bs n4 s0 s1 s2 s3 a0 a1 a2 a3 i)
    (fun (_, _, _, _, _, _, _, _, i, ()) => n4 - i.toNat)
    (fun J hJ => by
      fsteps_straight; apply hJ
      exact ⟨Nat.zero_le _, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun h => absurd h (Nat.not_succ_le_zero 0)⟩)
    (fun J (s0, s1, s2, s3, a0, a1, a2, a3, i, ()) hinv ih => ?_)
  have hiLe := hinv.1; have hiMod := hinv.2.1
  fguard => hiLt hiGe
  · have hi4LeN : i.toNat + 4 ≤ n.toNat :=
      Nat.le_trans (add4_le_of_lt_mod4 hiLt hiMod hn4Mod) hn4Le
    have hi0Lt : i.toNat < n.toNat := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi4LeN
    have hi1Lt : i.toNat + 1 < n.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) _) hi4LeN
    have hi2Lt : i.toNat + 2 < n.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) _) hi4LeN
    have hi3Lt : i.toNat + 3 < n.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) hi4LeN
    have hi1_64 : i.toNat + 1 < 2 ^ 64 := lt_pow64_of_lt_pow51 (Nat.le_of_lt hi1Lt) hnMax
    have hi2_64 : i.toNat + 2 < 2 ^ 64 := lt_pow64_of_lt_pow51 (Nat.le_of_lt hi2Lt) hnMax
    have hi3_64 : i.toNat + 3 < 2 ^ 64 := lt_pow64_of_lt_pow51 (Nat.le_of_lt hi3Lt) hnMax
    fsteps_straight
    refine wp_ld (loadVal_f64_arr64_mul8 (hasL.symm ▸ hi0Lt) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_mul8 (hbsL.symm ▸ hi0Lt) hRb) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 1) hi1_64 (hasL.symm ▸ hi1Lt) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 1) hi1_64 (hbsL.symm ▸ hi1Lt) hRb) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 2) hi2_64 (hasL.symm ▸ hi2Lt) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 2) hi2_64 (hbsL.symm ▸ hi2Lt) hRb) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 3) hi3_64 (hasL.symm ▸ hi3Lt) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 3) hi3_64 (hbsL.symm ▸ hi3Lt) hRb) ?_; fsteps_straight
    rename_i p0 hp0 p1 hp1 p2 hp2 p3 hp3 s0' hs0' s1' hs1' s2' hs2' s3' hs3'
      a0' ha0' a1' ha1' a2' ha2' ha3'
    have hi4 : (i + 4#64).toNat = i.toNat + 4 :=
      bv64_add_toNat i 4 (lt_pow64_of_lt_pow51 hi4LeN hnMax)
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi0Lt) rfl,
      getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi0Lt) rfl] at hp0
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi1Lt) rfl,
      getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi1Lt) rfl] at hp1
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi2Lt) rfl,
      getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi2Lt) rfl] at hp2
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi3Lt) rfl,
      getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi3Lt) rfl] at hp3
    exact ih (s0', s1', s2', s3', a0', a1', a2', r, i + 4#64, ())
      (by dsimp only; rw [hi4]
          exact Nat.sub_lt_sub_left hiLt (Nat.lt_add_of_pos_right (by decide)))
      (dotLoop4Inv_step as bs n4 s0 s1 s2 s3 a0 a1 a2 a3 i
        p0 p1 p2 p3 s0' s1' s2' s3' a0' a1' a2' r
        hiLt hn4Max hn4Mod hinv hp0 hp1 hp2 hp3 hs0' hs1' hs2' hs3' ha0' ha1' ha2' ha3')
  · -- Exit Loop 1 (`i = n4`): combine `(s0 + s1) + (s2 + s3)` and enter tail loop
    have hiEq : i.toNat = n4 := Nat.le_antisymm hiLe hiGe
    fsteps_straight
    rename_i s01 hs01 s23 hs23 sInit hsInit a01 ha01 a23 ha23 haInit
    refine wp_loop_inv_same (ts := [i64, f64, f64])
      (fun (j, s, abs_s, ()) => dotTailInv as bs n.toNat s abs_s j)
      (fun (j, _, _, ()) => n.toNat - j.toNat)
      (fun Jt hJt => by
        fsteps_straight; apply hJt
        exact dotLoop4Inv_to_tailInv hn4Le hiEq hinv hs01 hs23 hsInit ha01 ha23 haInit)
      (fun Jt (j, s, abs_s, ()) hinvT ihT => ?_)
    have hjLe := hinvT.1
    fguard => hjLt hjGe
    · fsteps_straight
      refine wp_ld (loadVal_f64_arr64_mul8 (hasL.symm ▸ hjLt) hRa) ?_; fsteps_straight
      refine wp_ld (loadVal_f64_arr64_mul8 (hbsL.symm ▸ hjLt) hRb) ?_; fsteps_straight
      rename_i pNew hpNew sNew hsNew haNew
      have hj1' : (j + 1#64).toNat = j.toNat + 1 :=
        bv64_add1_toNat j (lt_pow64_of_lt_pow51 hjLt hnMax)
      rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hjLt) rfl,
        getElem_eq_getD bs 0#64 (hbsL.symm ▸ hjLt) rfl] at hpNew
      exact ihT (j + 1#64, sNew, r, ())
        (by dsimp only; rw [hj1']
            exact Nat.sub_lt_sub_left hjLt (Nat.lt_add_of_pos_right (by decide)))
        (dotTailInv_step hjLt hnMax hinvT hpNew hsNew haNew)
    · -- Exit Tail Loop (`j = n`)
      have hjEq : j.toNat = n.toNat := Nat.le_antisymm hjLe hjGe
      fsteps_straight; apply wp_unroll_group; intro Jf hJf
      have hJfail : Jf () mem := by
        apply hJf () mem; fsteps_straight
        refine wp_st_cell64 loPtr lo0 (sep3_assoc hm) rfl fun _ hm1 => ?_; fsteps_straight
        refine wp_st_cell64 hiPtr hi0 (fperm% hm1 : (cell64 hiPtr hi0 ⋆ (cell64 loPtr _ ⋆ R)) _)
          rfl fun _ hm2 => ?_; fsteps_straight
        exact hfail _ (fperm% hm2)
      clear hJf
      fguard => hsF0 _
      rotate_left 1
      · exact hJfail
      fsteps_straight
      fguard => haF0 _
      rotate_left 1
      · exact hJfail
      have hsf : f64IsFinite s = true := (f64IsFinite_iff_expMask s).mpr hsF0
      have haf : f64IsFinite abs_s = true := (f64IsFinite_iff_expMask abs_s).mpr haF0
      obtain ⟨hprods, habsNN, hsumBd, habsPow⟩ := hinvT.2.2 (hjEq ▸ hnPos) ⟨hsf, haf⟩
      fsteps_straight; apply wp_unroll_group; intro Jr hJr
      have hRumpOk : Jr () mem := by
        apply hJr () mem; fsteps_straight
        refine head_wp_call (vs := (_, ivUBits, ())) rfl
          (hMulHi _ mem _ X fun nu_hi hnu => ?_)
        fsteps_straight
        refine head_wp_call (vs := (0x4000000000000000#64, nu_hi, ())) rfl
          (hMulHi _ mem _ X fun two_nu_hi h2nu => ?_)
        fsteps_straight
        refine head_wp_call (vs := (0x3FF0000000000000#64, two_nu_hi, ())) rfl
          (hSubLo _ mem _ X fun denom_lo hden => ?_)
        fsteps_straight; apply wp_unroll_group; intro Jf2 hJf2
        have hJfail2 : Jf2 () mem := by
          apply hJf2 () mem; fsteps_straight
          refine wp_st_cell64 loPtr lo0 (sep3_assoc hm) rfl fun _ hm1 => ?_; fsteps_straight
          refine wp_st_cell64 hiPtr hi0 (fperm% hm1 : (cell64 hiPtr hi0 ⋆ (cell64 loPtr _ ⋆ R)) _)
            rfl fun _ hm2 => ?_; fsteps_straight
          exact hfail _ (fperm% hm2)
        clear hJf2
        fguard => hdenF0 _
        rotate_left 1
        · exact hJfail2
        fsteps_straight
        fguard => hdenPos0 _
        rotate_left 1
        · exact hJfail2
        fsteps_straight
        refine head_wp_call (vs := (nu_hi, denom_lo, ())) rfl
          (hDivHi _ mem _ X fun coeff_hi hcoeff => ?_)
        fsteps_straight
        refine head_wp_call (vs := (coeff_hi, abs_s, ())) rfl
          (hMulHi _ mem _ X fun c_abs_hi hcabs => ?_)
        fsteps_straight
        refine head_wp_call (vs := (_, ivEtaBits, ())) rfl
          (hMulHi _ mem _ X fun n_eta_hi hneta => ?_)
        fsteps_straight
        refine head_wp_call (vs := (c_abs_hi, n_eta_hi, ())) rfl
          (hAddHi _ mem _ X fun err_hi herr => ?_)
        fsteps_straight
        refine head_wp_call (vs := (s, err_hi, ())) rfl
          (hSubLo _ mem _ X fun lo hlo => ?_)
        fsteps_straight
        refine head_wp_call (vs := (s, err_hi, ())) rfl
          (hAddHi _ mem _ X fun hi hhi => ?_)
        fsteps_straight; apply wp_unroll_group; intro Jf3 hJf3
        have hJfail3 : Jf3 () mem := by
          apply hJf3 () mem; fsteps_straight
          refine wp_st_cell64 loPtr lo0 (sep3_assoc hm) rfl fun _ hm1 => ?_; fsteps_straight
          refine wp_st_cell64 hiPtr hi0 (fperm% hm1 : (cell64 hiPtr hi0 ⋆ (cell64 loPtr _ ⋆ R)) _)
            rfl fun _ hm2 => ?_; fsteps_straight
          exact hfail _ (fperm% hm2)
        clear hJf3
        fguard => hloF0 _
        rotate_left 1
        · exact hJfail3
        fsteps_straight
        fguard => hhiF0 _
        rotate_left 1
        · exact hJfail3
        fsteps_straight
        refine wp_st_cell64_pair hm rfl rfl fun _ hm2 => ?_
        have hloF : f64IsFinite lo = true := (f64IsFinite_iff_expMask lo).mpr hloF0
        have hhiF : f64IsFinite hi = true := (f64IsFinite_iff_expMask hi).mpr hhiF0
        have hdenF : f64IsFinite denom_lo = true := (f64IsFinite_iff_expMask denom_lo).mpr hdenF0
        have hdenPos : 0 < f64ValRat denom_lo := (fcmpLeaf_gt_zero_iff hdenF).mp hdenPos0
        have hEnc := iv_dot_rump_finish hasL hbsL hnPos hnMax hloF hhiF hdenF hdenPos habsNN
          (hjEq ▸ hprods) (hjEq ▸ hsumBd) (hjEq ▸ habsPow)
          hnu h2nu hden hcoeff hcabs hneta herr hlo hhi
        exact hQ true lo hi _ hm2 fun _ =>
          ⟨hloF, hhiF, fun idx => ⟨(hprods idx.val (hjEq.symm ▸ idx.isLt)).1,
            (hprods idx.val (hjEq.symm ▸ idx.isLt)).2.1⟩, hEnc⟩
      clear hJr
      fguard => _ _
      rotate_left 1
      · exact hRumpOk
      fsteps_straight; apply wp_unroll_group; intro Jez hJez
      have hJezOk : ∀ (ez : Bool) (k : BitVec 64),
          (ez = true → ∀ idx < n.toNat,
            f64ValRat (as.getD idx 0#64) = 0 ∨ f64ValRat (bs.getD idx 0#64) = 0) →
          Jez (ez, k, ()) mem := by
        intro ez k hEzAll
        apply hJez (ez, k, ()) mem
        fguard => hezT _
        · fsteps_straight
          refine wp_st_cell64_pair hm rfl rfl fun _ hm2 => ?_
          exact hQ true 0#64 0#64 _ hm2 fun _ => by
            refine ⟨f64IsFinite_zero, f64IsFinite_zero,
              fun idx => ⟨(hprods idx.val (hjEq.symm ▸ idx.isLt)).1,
                (hprods idx.val (hjEq.symm ▸ idx.isLt)).2.1⟩, ?_⟩
            have hd0 : dot (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64))
                (fun i : Fin n.toNat => f64ValRat (bs.getD i.val 0#64)) = 0 := by
              unfold dot
              rw [finSum_congr (g := fun _ => (0 : Rat)) (fun idx => by
                dsimp only
                rcases hEzAll hezT idx.val idx.isLt with h0 | h0
                · rw [h0, Rat.zero_mul]
                · rw [h0, Rat.mul_zero]), finSum_zero]
            dsimp only; rw [hd0, f64ValRat_zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩
        · exact hRumpOk
      clear hJez
      refine wp_loop_inv_same (ts := [i64])
        (fun (k, ()) => k.toNat ≤ n.toNat ∧
          ∀ idx < k.toNat,
            f64ValRat (as.getD idx 0#64) = 0 ∨ f64ValRat (bs.getD idx 0#64) = 0)
        (fun (k, ()) => n.toNat - k.toNat)
        (fun Jz hJz => by
          fsteps_straight; apply hJz
          exact ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
        (fun Jz (k, ()) hinvZ ihZ => ?_)
      rcases hinvZ with ⟨hkLe, hEz⟩
      fguard => hkLt hkGe
      · fsteps_straight; apply wp_unroll_group; intro _ _; fsteps_straight
        refine wp_ld (loadVal_f64_arr64_mul8 (hasL.symm ▸ hkLt) hRa) ?_; fsteps_straight
        have hk1 : (k + 1#64).toNat = k.toNat + 1 :=
          bv64_add1_toNat k (lt_pow64_of_lt_pow51 hkLt hnMax)
        have hfinK := hprods k.toNat (hjEq.symm ▸ hkLt)
        fguard => _ haEq
        · fsteps_straight
          refine wp_ld (loadVal_f64_arr64_mul8 (hbsL.symm ▸ hkLt) hRb) ?_; fsteps_straight
          fguard => _ hbEq
          · fsteps_straight; exact hJezOk false k (fun h => nomatch h)
          · fsteps_straight
            have hCur : f64ValRat (bs.getD k.toNat 0#64) = 0 := by
              by_cases hb0 : f64ValRat (bs.getD k.toNat 0#64) = 0
              · exact hb0
              · exfalso
                have h2 := (fcmpLeaf_ne_zero_iff hfinK.2.1).mpr hb0
                rw [getElem_eq_getD bs 0#64 (hbsL.symm ▸ hkLt) rfl] at hbEq
                exact Bool.false_ne_true (hbEq.symm.trans h2)
            exact ihZ (k + 1#64, ())
              (by dsimp only; rw [hk1]
                  exact Nat.sub_lt_sub_left hkLt (Nat.lt_add_of_pos_right (by decide)))
              (dot_ez_step hkLt hk1 hEz (Or.inr hCur))
        · fsteps_straight
          have hCur : f64ValRat (as.getD k.toNat 0#64) = 0 := by
            by_cases ha0 : f64ValRat (as.getD k.toNat 0#64) = 0
            · exact ha0
            · exfalso
              have h1 := (fcmpLeaf_ne_zero_iff hfinK.1).mpr ha0
              rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hkLt) rfl] at haEq
              exact Bool.false_ne_true (haEq.symm.trans h1)
          exact ihZ (k + 1#64, ())
            (by dsimp only; rw [hk1]
                exact Nat.sub_lt_sub_left hkLt (Nat.lt_add_of_pos_right (by decide)))
            (dot_ez_step hkLt hk1 hEz (Or.inl hCur))
      · fsteps_straight
        have hkEq : k.toNat = n.toNat := Nat.le_antisymm hkLe hkGe
        exact hJezOk true k fun _ idx hidx => hEz idx (hkEq.symm ▸ hidx)

/-- `iv_norm2_sq_f64` satisfies `ivNorm2SqF64Spec` (passing `a` aliased to `iv_dot_f64`). -/
public theorem iv_norm2_sq_f64_wp (Γ : Env)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec) :
    ∀ xs m Q X, ivNorm2SqF64Spec xs m Q X → Func.wp Γ iv_norm2_sq_f64_body xs m Q X := by
  rintro ⟨aPtr, n, loPtr, hiPtr, ⟨⟩⟩ mem Q X ⟨as, lo0, hi0, R, hm, hasL, hn58, hQ⟩
  unfold Func.wp iv_norm2_sq_f64_body
  have hAlias : ∀ mR, (array64 aPtr as ⋆ R) mR →
      (∃ Ra, (array64 aPtr as ⋆ Ra) mR) ∧ (∃ Rb, (array64 aPtr as ⋆ Rb) mR) :=
    fun mR hmR => ⟨⟨R, hmR⟩, ⟨R, hmR⟩⟩
  have hmDot : (cell64 loPtr lo0 ⋆ cell64 hiPtr hi0 ⋆ (array64 aPtr as ⋆ R)) mem := fperm% hm
  fsteps_straight
  refine head_wp_call (vs := (aPtr, aPtr, n, loPtr, hiPtr, ())) rfl
    (hDot (aPtr, aPtr, n, loPtr, hiPtr, ()) mem _ X
      ⟨as, as, lo0, hi0, array64 aPtr as ⋆ R, hmDot, hAlias, hasL, hasL, hn58,
        fun ok lo' hi' m1 hm1 hok => ?_⟩)
  fsteps_straight
  fguard => hokT _
  · fsteps_straight
    obtain ⟨hloF, hhiF, hfinA, hloLe, hhiGe⟩ := hok hokT
    have hdotSelf : dot (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64))
        (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64)) =
        normSq (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64)) := dot_self _
    rw [hdotSelf] at hloLe hhiGe
    apply wp_unroll_group; intro Js hJs
    refine wp_ld (loadVal_f64_cell64 (a := loPtr) (v := lo') (sep3_assoc hm1)) ?_; fsteps_straight
    fguard => _ hloNotLt
    · fsteps_straight
      refine wp_st_cell64 loPtr lo' (sep3_assoc hm1) rfl fun _ hm2 => ?_; fsteps_straight
      exact hQ true 0#64 hi' _ (fperm% hm2) fun _ =>
        ⟨f64IsFinite_zero, hhiF, by rw [f64ValRat_zero]; exact Rat.le_refl,
          fun i => (hfinA i).1,
          by dsimp only; rw [f64ValRat_zero]; exact ⟨normSq_nonneg _, hhiGe⟩⟩
    · fsteps_straight
      have hloNN : 0 ≤ f64ValRat lo' := f64_nonneg_of_fcmp_lt_false hloF hloNotLt
      exact hQ true lo' hi' m1 (fperm% hm1) fun _ =>
        ⟨hloF, hhiF, hloNN, fun i => (hfinA i).1, by dsimp only; exact ⟨hloLe, hhiGe⟩⟩
  · fsteps_straight; exact hQ false lo' hi' m1 (fperm% hm1) (fun h => nomatch h)

/-! ## 5. Canonical `iv64` Segment Certificate -/

public theorem iv64Cert : SegCert [] iv64Fns iv64Specs := by
  intro Γ _ hSat
  have hUp : Γ.Has "f64_next_up" f64NextUpSpec :=
    Env.Sat.has (e := ⟨"f64_next_up", [f64], [f64], f64NextUpSpec, true⟩)
      hSat (List.Mem.head _) (by xfree)
  have hDn : Γ.Has "f64_next_dn" f64NextDnSpec :=
    Env.Sat.has (e := ⟨"f64_next_dn", [f64], [f64], f64NextDnSpec, true⟩)
      hSat (List.Mem.tail _ (List.Mem.head _)) (by xfree)
  have hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec :=
    Env.Sat.has (e := ⟨"f64_add_hi", [f64, f64], [f64], f64AddHiSpec, true⟩)
      hSat (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (by xfree)
  have hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec :=
    Env.Sat.has (e := ⟨"f64_sub_lo", [f64, f64], [f64], f64SubLoSpec, true⟩)
      hSat (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _))))) (by xfree)
  have hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec :=
    Env.Sat.has (e := ⟨"f64_mul_hi", [f64, f64], [f64], f64MulHiSpec, true⟩)
      hSat (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (by xfree)
  have hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec :=
    Env.Sat.has (e := ⟨"f64_div_hi", [f64, f64], [f64], f64DivHiSpec, true⟩)
      hSat (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.head _)))))))))) (by xfree)
  have hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec :=
    Env.Sat.has (e := ⟨"f64_sqrt_hi", [f64], [f64], f64SqrtHiSpec, true⟩)
      hSat (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))
      (by xfree)
  have hDot : Γ.Has "iv_dot_f64" ivDotF64Spec :=
    Env.Sat.has (e := ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool], ivDotF64Spec, true⟩)
      hSat (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _))))))))))))) (by xfree)
  have hNormErr : Γ.Has "iv_norm_dot_err_hi" ivNormDotErrHiSpec :=
    Env.Sat.has (e := ⟨"iv_norm_dot_err_hi", [f64, f64, f64, f64], [f64],
      ivNormDotErrHiSpec, true⟩)
      hSat (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _))))))))))))))))) (by xfree)
  exact ⟨SpecEntry.Impl.of (f64_next_up_wp Γ), SpecEntry.Impl.of (f64_next_dn_wp Γ),
    SpecEntry.Impl.of (f64_add_lo_wp Γ hDn), SpecEntry.Impl.of (f64_add_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_sub_lo_wp Γ hDn), SpecEntry.Impl.of (f64_sub_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_mul_lo_wp Γ hDn), SpecEntry.Impl.of (f64_mul_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_div_lo_wp Γ hDn), SpecEntry.Impl.of (f64_div_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_sqrt_lo_wp Γ hDn), SpecEntry.Impl.of (f64_sqrt_hi_wp Γ hUp),
    SpecEntry.Impl.of (iv_dot_f64_wp Γ hAddHi hSubLo hMulHi hDivHi),
    SpecEntry.Impl.of (iv_norm2_sq_f64_wp Γ hDot),
    SpecEntry.Impl.of (iv_dot_norm_f64_wp Γ hAddHi hSubLo),
    SpecEntry.Impl.of (iv_dot_and_norm_f64_wp Γ),
    SpecEntry.Impl.of (iv_norm_dot_err_hi_wp Γ hAddHi hMulHi hSqrtHi),
    SpecEntry.Impl.of (iv_norm_enclose_pair_wp Γ hAddHi hSubLo hNormErr), trivial⟩

end LeanQbe.T.Examples.NumOpt.Proofs.Iv64
