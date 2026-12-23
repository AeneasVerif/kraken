/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.FlatLemmas
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Proofs.PrimalResMath`: Shared Primal Residual & Pure Helpers (`<= std3`)

Shared zero-duplication pure lemmas used by both `Checker/PrimalUpper.lean` and
`Solver/PrimalLower.lean`:
1. Per-row & column sparse residual Rump accumulation invariants (`PrimalResRowState`,
   `PrimalResOuterInv`, `PrimalResColInnerInv`) and their init/step/4-way/enclosure lemmas.
2. Shared `PrimalRumpCoeffs` predicate, box-feasibility decoders (`loSat_of_fcmp_le`,
   `hiSat_of_fcmp_le`), `finSum_prefix_step`, `bwen_gkind_decode_cases`, BitVec measure helpers
   (`bv64_measure_sub1`, `bv64_measure_sub4`), `nat_eq_of_le_not_lt`, `primal_effNg_lt64`,
   and entry-first join wrappers (`wp_join_same_eb`, `wp_join0_same_eb`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open Float.Model

/-! ## 0. Private Direct `Rat`/`Nat`/`BitVec`/`List` Micro-Helpers -/

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem r_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := r_add_le ha hb; rwa [Rat.add_zero] at h

private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b := by
  rw [Rat.sub_eq_add_neg]
  have h1 := Rat.add_lt_add_right (c := -b).mpr h
  rwa [Rat.add_neg_cancel] at h1

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact r_add_le h1 (Rat.neg_le_neg h2)

private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg]; exact Rat.add_zero a

private theorem r_sub_sub_eq (a b c : Rat) : a - (b + c) = a - b - c := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]

private theorem r_add_sub_cancel (a b : Rat) : a + (b - a) = b := by
  rw [Rat.sub_eq_add_neg, Rat.add_comm b (-a), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem r_add4_swap (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc, ← Rat.add_assoc b, Rat.add_comm b c, Rat.add_assoc c, ← Rat.add_assoc]

private theorem r_sub_add_neg_sub (a b c d : Rat) :
    a - b + -(c - d) = (a - c) - (b - d) := by
  rw [Rat.sub_eq_add_neg, r_neg_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm d (-c), r_add4_swap]

private theorem r_half_lt_one : (1 : Rat) / 2 < 1 := by
  have h2 : (0 : Rat) < 2 := by decide
  have h1 : (1 : Rat) < 1 * 2 := by rw [Rat.one_mul]; decide
  have hinv : (0 : Rat) < (2 : Rat)⁻¹ := by
    have := rat_div_pos (a := (1 : Rat)) (b := 2) (by decide) h2
    rwa [Rat.div_def, Rat.one_mul] at this
  have hm := Rat.mul_lt_mul_of_pos_right h1 hinv
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel (2 : Rat) (by decide), Rat.mul_one, ← Rat.div_def] at hm

private theorem r_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun hca => Rat.not_le.mpr h2 (Rat.le_trans hca h1)

private theorem r_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_of_le_of_lt (Rat.le_of_lt h1) h2

private theorem r_div_self {a : Rat} (h : a ≠ 0) : a / a = 1 := by
  rw [Rat.div_def, Rat.mul_inv_cancel a h]

private theorem r_le_of_sub_le {a b c : Rat} (h : a - c ≤ b) : a ≤ b + c := by
  have h1 := Rat.add_le_add_right (c := c).mpr h
  rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1

private theorem r_ne_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 :=
  fun heq => Rat.lt_irrefl (heq ▸ h)

private theorem r_div_eq_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]

private theorem r_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem r_div_mul_assoc (a b c : Rat) : (a / b) * c = (a * c) / b := by
  rw [Rat.mul_comm, r_mul_div_assoc, Rat.mul_comm]

private theorem r_div_add_div_same (a b c : Rat) : a / c + b / c = (a + b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul]

private theorem r_abs_zero : (0 : Rat).abs = 0 := by decide

private theorem r_abs_le_zero_eq {a b : Rat} (h : (a - b).abs ≤ 0) : a = b := by
  rw [rat_abs_le_iff] at h
  have h1 : a ≤ b := by
    have := Rat.add_le_add_right (c := b).mpr h.2
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at this
  have h2 : b ≤ a := by
    have := Rat.add_le_add_right (c := b).mpr h.1
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
      show -(0 : Rat) + b = b from Rat.zero_add b] at this
  exact Rat.le_antisymm h1 h2

private theorem r_sub_le_of_le_add {a b c : Rat} (h : a ≤ b + c) : a - c ≤ b := by
  have h1 := Rat.add_le_add_right (c := -c).mpr h
  rwa [← Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1

private theorem r_mul_two_add (a b : Rat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a]
  have h2 : a * b + a * b = 2 * (a * b) := by
    rw [show (2 : Rat) = 1 + 1 from Rat.natCast_add 1 1, Rat.add_mul, Rat.one_mul]
  rw [← Rat.add_assoc, Rat.add_assoc (a * a), h2]

private theorem r_sq_lin (c a s t : Rat) :
    ratSq c * ratSq a + 2 * c * t * (a * s) + ratSq s * ratSq t = ratSq (c * a + s * t) := by
  unfold ratSq
  rw [r_mul_two_add (c * a) (s * t)]
  have h1 : (c * c) * (a * a) = (c * a) * (c * a) := by
    rw [Rat.mul_assoc c c, ← Rat.mul_assoc c a a, Rat.mul_comm c a, Rat.mul_assoc a c a,
      ← Rat.mul_assoc c a, Rat.mul_comm a c]
  have h2 : 2 * c * t * (a * s) = 2 * ((c * a) * (s * t)) := by
    rw [Rat.mul_assoc 2 c t, Rat.mul_assoc 2 (c * t) (a * s), Rat.mul_assoc c t (a * s),
      Rat.mul_comm t (a * s), Rat.mul_assoc a s t, ← Rat.mul_assoc c a (s * t)]
  have h3 : (s * s) * (t * t) = (s * t) * (s * t) := by
    rw [Rat.mul_assoc s s, ← Rat.mul_assoc s t t, Rat.mul_comm s t, Rat.mul_assoc t s t,
      ← Rat.mul_assoc s t, Rat.mul_comm t s]
  rw [h1, h2, h3]

private theorem bv64_add_toNat' (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_add1_toNat' (a : BitVec 64) (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1).toNat = a.toNat + 1 :=
  bv64_add_toNat' a 1 h

private theorem getD_set_self' {α : Type} (ws : List α) (k : Nat) (v dflt : α)
    (hk : k < ws.length) : (ws.set k v).getD k dflt = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hk, Option.getD_some]

private theorem getD_set_ne' {α : Type} (ws : List α) (k j : Nat) (v dflt : α)
    (hne : j ≠ k) : (ws.set k v).getD j dflt = ws.getD j dflt := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

private theorem nat_lt_of_add3 {k n : Nat} (h : k + 3 < n) : k < n :=
  Nat.lt_of_le_of_lt (Nat.le_add_right k 3) h

private theorem nat_add1_lt_of_add3 {k n : Nat} (h : k + 3 < n) : k + 1 < n :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) k) h

private theorem nat_add2_lt_of_add3 {k n : Nat} (h : k + 3 < n) : k + 2 < n :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) k) h

private theorem nat_ne_add_pos (k d : Nat) (hd : 0 < d) : k + d ≠ k :=
  Nat.ne_of_gt (Nat.lt_add_of_pos_right hd)

private theorem nat_add_ne_add (k a b : Nat) (h : a ≠ b) : k + a ≠ k + b :=
  fun heq => h (Nat.add_left_cancel heq)

private theorem nat_sub_mod4_le_sub4 {x n : Nat}
    (hlt : x < n - n % 4) (hmod : x % 4 = 0) : x + 4 ≤ n - n % 4 := by
  have h1 : n - n % 4 = 4 * (n / 4) := Nat.sub_eq_of_eq_add (Nat.div_add_mod n 4).symm
  have h2 : 4 * (x / 4) = x := by
    have := Nat.div_add_mod x 4; rwa [hmod, Nat.add_zero] at this
  have hdiv : x / 4 < n / 4 := by
    rcases Nat.lt_or_ge (x / 4) (n / 4) with h | hge
    · exact h
    · exact absurd hlt (Nat.not_lt.mpr (h1.symm ▸ h2 ▸ Nat.mul_le_mul_left 4 hge))
  have hm := Nat.mul_le_mul_left 4 hdiv
  rwa [Nat.mul_succ, h2, ← h1] at hm

/-! ## 1. Per-Row & Column Sparse Residual Rump Invariants -/

/-- Per-row Rump residual accumulation state after `nnz` nonzero column updates (`bwen_primal_upper`
and `bwen_vsolv_primal_lower`). Whenever `rBit` and `aBit` are finite, there exist exact
rounded-product sum `Sp` and abs-sum `Pabs` satisfying all preconditions of
`bwen_primal_res_rump_enclosure` and `bwen_primal_res_rump_lower` relative to `exactR`. -/
@[expose] public def PrimalResRowState (rBit aBit : BitVec 64) (nnz : Nat) (exactR : Rat) : Prop :=
  ∃ Sp Pabs : Rat,
    0 ≤ Pabs ∧
    Sp.abs ≤ Pabs ∧
    (nnz = 0 → Sp = exactR) ∧
    (f64IsFinite rBit = true ∧ f64IsFinite aBit = true →
      0 ≤ f64ValRat aBit ∧
      (f64ValRat rBit - Sp).abs ≤ (ratPow (1 + u64) nnz - 1) * Pabs ∧
      ratPow (1 - u64) nnz * Pabs ≤ f64ValRat aBit ∧
      (Sp - exactR).abs ≤ (u64 / (1 - u64)) * Pabs + ((nnz : Rat) / (1 - u64)) * eta64)

/-- Outer column-loop invariant for sparse residual accumulation (`j ≤ P.p`, `nnz ≤ j`). -/
@[expose] public def PrimalResOuterInv (P : UnifiedProb) (β : RVec P.p) (j nnz : Nat)
    (rWs aWs : List (BitVec 64)) : Prop :=
  j ≤ P.p ∧ nnz ≤ j ∧ rWs.length = P.n ∧ aWs.length = P.n ∧
  ∀ i : Fin P.n,
    PrimalResRowState (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) nnz
      (P.y i - rangeSum 0 j (fun c => P.X i c * β c))

/-- Inner row-loop invariant for updating column `j` across rows `0..k` (4-way unrolled + tail). -/
@[expose] public def PrimalResColInnerInv (P : UnifiedProb) (β : RVec P.p) (j nnz k : Nat)
    (rWs aWs : List (BitVec 64)) : Prop :=
  rWs.length = P.n ∧ aWs.length = P.n ∧
  ∀ i : Fin P.n,
    if i.val < k then
      PrimalResRowState (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) (nnz + 1)
        (P.y i - rangeSum 0 (j + 1) (fun c => P.X i c * β c))
    else
      PrimalResRowState (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) nnz
        (P.y i - rangeSum 0 j (fun c => P.X i c * β c))

private theorem u64_le_one : u64 ≤ 1 := by
  unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)

private theorem u64_lt_one : u64 < 1 := by
  have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -1 by decide)
  rw [pow2Z_neg_one] at h1; unfold u64; exact r_lt_of_le_of_lt h1 r_half_lt_one

public theorem primalResRowState_init (yBit : BitVec 64) :
    PrimalResRowState yBit (yBit &&& ivAbsMask) 0 (f64ValRat yBit) := by
  refine ⟨f64ValRat yBit, (f64ValRat yBit).abs, rat_abs_nonneg _, Rat.le_refl,
    fun _ => rfl, fun _ => ?_⟩
  have hnn := rat_abs_nonneg (f64ValRat yBit)
  have hu0 := Rat.le_of_lt u64_pos
  have hfrac : 0 ≤ u64 / (1 - u64) := rat_div_nonneg hu0 (r_sub_pos u64_lt_one)
  have hmul : 0 ≤ (u64 / (1 - u64)) * (f64ValRat yBit).abs := Rat.mul_nonneg hfrac hnn
  rw [ivAbsMask, f64ValRat_fabs, ratPow_zero, ratPow_zero]
  refine ⟨hnn, ?_, by rw [Rat.one_mul]; exact Rat.le_refl, ?_⟩
  · rw [Rat.sub_self, r_abs_zero, Rat.sub_self, Rat.zero_mul]; exact Rat.le_refl
  · rw [Rat.sub_self, r_abs_zero, show ((0 : Nat) : Rat) = 0 from rfl,
      Rat.div_def (0 : Rat), Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
    exact hmul

public theorem primalResRowState_step {rOld aOld xBit bBit pNew rNew aNew : BitVec 64}
    {nnz : Nat} {exactOld : Rat}
    (hOld : PrimalResRowState rOld aOld nnz exactOld)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xBit) (unpackFloat .d bBit)) pNew)
    (hrRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d rOld) (unpackFloat .d pNew)) rNew)
    (haRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d aOld) (unpackFloat .d (pNew &&& ivAbsMask))) aNew) :
    PrimalResRowState rNew aNew (nnz + 1) (exactOld - f64ValRat xBit * f64ValRat bBit) := by
  rcases hOld with ⟨SpOld, PabsOld, hPnn, hSpAbs, _, hOldFin⟩
  let prodR : Rat := f64ValRat (f64Mul xBit bBit)
  refine ⟨SpOld - prodR, PabsOld + prodR.abs, r_add_nonneg hPnn (rat_abs_nonneg prodR), ?_,
    fun h => absurd h (Nat.succ_ne_zero nnz), fun ⟨hrNewF, haNewF⟩ => ?_⟩
  · have h1 := rat_abs_add_le SpOld (-prodR)
    rw [rat_abs_neg, ← Rat.sub_eq_add_neg] at h1
    exact Rat.le_trans h1 (r_add_le hSpAbs Rat.le_refl)
  · have hrEq : rNew = f64Sub rOld pNew := (floatResultRel_eq_pack_of_finite hrRel hrNewF).2
    have haEq : aNew = f64Add aOld (pNew &&& ivAbsMask) :=
      (floatResultRel_eq_pack_of_finite haRel haNewF).2
    obtain ⟨hrOldF, hpF⟩ := f64IsFinite_operands_of_fsub (hrEq ▸ hrNewF)
    obtain ⟨haOldF, hpAbsF⟩ := f64IsFinite_operands_of_fadd (haEq ▸ haNewF)
    have hpEq : pNew = f64Mul xBit bBit := (floatResultRel_eq_pack_of_finite hpRel hpF).2
    obtain ⟨hxF, hbF⟩ := f64IsFinite_operands_of_fmul (hpEq ▸ hpF)
    obtain ⟨haOldNN, hsumOld, habsOld, hprodOld⟩ := hOldFin ⟨hrOldF, haOldF⟩
    have haNewNN : 0 ≤ f64ValRat aNew := by
      rw [haEq]
      exact fadd_nonneg_of_nonneg haOldF hpAbsF (haEq ▸ haNewF) haOldNN
        (f64ValRat_nonneg_of_fabs pNew)
    have hsubErr := fsub_exact_subnormal_relErr hrOldF hpF (hrEq ▸ hrNewF)
    rw [← hrEq, hpEq] at hsubErr
    have haddErr := fadd_exact_subnormal_relErr haOldF hpAbsF (haEq ▸ haNewF)
    rw [← haEq, ivAbsMask, f64ValRat_fabs, hpEq] at haddErr
    have hsumNew : (f64ValRat rNew - (SpOld - prodR)).abs ≤
        (ratPow (1 + u64) (nnz + 1) - 1) * (PabsOld + prodR.abs) := by
      have hc := pureRelAdd_combine (dL := nnz) (dR := 0) (sL := f64ValRat rOld)
        (sR := -prodR) (E_L := SpOld) (E_R := -prodR) (A_L := PabsOld) (A_R := prodR.abs)
        (s := f64ValRat rNew) (Rat.le_of_lt u64_pos) hPnn (rat_abs_nonneg prodR) hSpAbs
        (by rw [rat_abs_neg]; exact Rat.le_refl) hsumOld
        (by
          rw [ratPow_zero, Rat.sub_self, r_abs_zero, Rat.sub_self, Rat.zero_mul]
          exact Rat.le_refl)
        (by rw [← Rat.sub_eq_add_neg]; exact hsubErr)
      rw [Nat.max_eq_left (Nat.zero_le _), ← Rat.sub_eq_add_neg] at hc
      exact hc
    have habsNew : ratPow (1 - u64) (nnz + 1) * (PabsOld + prodR.abs) ≤ f64ValRat aNew := by
      have hc := pureRelAbsAdd_combine (dL := nnz) (dR := 0) (aL := f64ValRat aOld)
        (aR := prodR.abs) (A_L := PabsOld) (A_R := prodR.abs) (a := f64ValRat aNew)
        (Rat.le_of_lt u64_pos) u64_le_one hPnn (rat_abs_nonneg prodR) habsOld
        (by rw [ratPow_zero, Rat.one_mul]; exact Rat.le_refl) haddErr
      rw [Nat.max_eq_left (Nat.zero_le _)] at hc
      exact hc
    have hprodNew : ((SpOld - prodR) - (exactOld - f64ValRat xBit * f64ValRat bBit)).abs ≤
        (u64 / (1 - u64)) * (PabsOld + prodR.abs) +
        (((nnz + 1 : Nat) : Rat) / (1 - u64)) * eta64 := by
      have hmix := fmul_mixedRnErr hxF hbF (hpEq ▸ hpF)
      have hinv := mixedRnErr_inv_bound (Rat.le_of_lt u64_pos) u64_lt_one hmix
      have htri := rat_abs_add_le (SpOld - exactOld) (-(prodR - f64ValRat xBit * f64ValRat bBit))
      rw [rat_abs_neg, r_sub_add_neg_sub] at htri
      have hsum := Rat.le_trans htri (r_add_le hprodOld hinv)
      have hrhs :
          (u64 / (1 - u64)) * PabsOld + ((nnz : Rat) / (1 - u64)) * eta64 +
            ((u64 / (1 - u64)) * prodR.abs + 1 / (1 - u64) * eta64) =
          (u64 / (1 - u64)) * (PabsOld + prodR.abs) +
            (((nnz + 1 : Nat) : Rat) / (1 - u64)) * eta64 := by
        rw [Rat.mul_add, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
          ← r_div_add_div_same, Rat.add_mul, r_add4_swap]
      exact hrhs ▸ hsum
    exact ⟨haNewNN, hsumNew, habsNew, hprodNew⟩

public theorem primalResRowState_zero_eq {rBit aBit : BitVec 64} {exactR : Rat}
    (h : PrimalResRowState rBit aBit 0 exactR)
    (hrF : f64IsFinite rBit = true) (haF : f64IsFinite aBit = true) :
    f64ValRat rBit = exactR ∧
    exactR.abs = f64ValRat (rBit &&& ivAbsMask) ∧
    ratSq exactR = ratSq (f64ValRat (rBit &&& ivAbsMask)) := by
  rcases h with ⟨Sp, Pabs, _, _, h0, hfin⟩
  have hsp : Sp = exactR := h0 rfl
  obtain ⟨_, hsum, _, _⟩ := hfin ⟨hrF, haF⟩
  rw [hsp, ratPow_zero, Rat.sub_self, Rat.zero_mul] at hsum
  have heq : f64ValRat rBit = exactR := r_abs_le_zero_eq hsum
  refine ⟨heq, ?_, ?_⟩
  · rw [ivAbsMask, f64ValRat_fabs, heq]
  · rw [ivAbsMask, f64ValRat_fabs, heq, rat_abs_sq]

public theorem primalResRowState_rump_upper {nnz : Nat} (hnnz1 : 1 ≤ nnz)
    (hnnzMax : nnz + 1 < 2 ^ 51)
    {rBit aBit ku_hi two_ku_hi denom_lo coeff_hi eta_term_hi err_i r_abs_hi : BitVec 64}
    {exactR : Rat}
    (hRow : PrimalResRowState rBit aBit nnz exactR)
    (hrF : f64IsFinite rBit = true) (haF : f64IsFinite aBit = true)
    (hku : ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi)
    (h2ku : 2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat two_ku_hi)
    (hdenPos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (hetaHi : (nnz : Rat) * (2 * eta64) ≤ f64ValRat eta_term_hi)
    (herr : f64ValRat coeff_hi * f64ValRat aBit + f64ValRat eta_term_hi ≤ f64ValRat err_i)
    (hrabs : (f64ValRat rBit).abs + f64ValRat err_i ≤ f64ValRat r_abs_hi) :
    exactR.abs ≤ f64ValRat r_abs_hi ∧ ratSq exactR ≤ ratSq (f64ValRat r_abs_hi) := by
  rcases hRow with ⟨Sp, Pabs, hPnn, _, _, hfin⟩
  obtain ⟨haNN, hsum, habsPow, hprod⟩ := hfin ⟨hrF, haF⟩
  have hBern := one_sub_mul_le_pow (Rat.le_of_lt u64_pos) u64_le_one nnz
  have habsLin : (1 - (nnz : Rat) * u64) * Pabs ≤ f64ValRat aBit :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hBern hPnn) habsPow
  exact bwen_primal_res_rump_enclosure hnnz1 hnnzMax hPnn haNN hsum habsLin hprod
    hku h2ku hden hdenPos hcoeff hetaHi herr hrabs

public theorem primalResRowState_rump_lower {nnz : Nat} (hnnz1 : 1 ≤ nnz)
    (hnnzMax : nnz + 1 < 2 ^ 51)
    {rBit aBit ku_hi two_ku_hi denom_lo coeff_hi eta_term_hi err_i r_abs_lo : BitVec 64}
    {exactR : Rat}
    (hRow : PrimalResRowState rBit aBit nnz exactR)
    (hrF : f64IsFinite rBit = true) (haF : f64IsFinite aBit = true)
    (hku : ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi)
    (h2ku : 2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat two_ku_hi)
    (hdenPos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (hetaHi : (nnz : Rat) * (2 * eta64) ≤ f64ValRat eta_term_hi)
    (herr : f64ValRat coeff_hi * f64ValRat aBit + f64ValRat eta_term_hi ≤ f64ValRat err_i)
    (hrabs : f64ValRat r_abs_lo ≤ (f64ValRat rBit).abs - f64ValRat err_i) :
    f64ValRat r_abs_lo ≤ exactR.abs ∧
    (0 ≤ f64ValRat r_abs_lo → ratSq (f64ValRat r_abs_lo) ≤ ratSq exactR) := by
  rcases hRow with ⟨Sp, Pabs, hPnn, _, _, hfin⟩
  obtain ⟨haNN, hsum, habsPow, hprod⟩ := hfin ⟨hrF, haF⟩
  have hBern := one_sub_mul_le_pow (Rat.le_of_lt u64_pos) u64_le_one nnz
  have habsLin : (1 - (nnz : Rat) * u64) * Pabs ≤ f64ValRat aBit :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hBern hPnn) habsPow
  exact bwen_primal_res_rump_lower hnnz1 hnnzMax hPnn haNN hsum habsLin hprod
    hku h2ku hden hdenPos hcoeff hetaHi herr hrabs

public theorem primalResOuterInv_of_init {P : UnifiedProb} {β : RVec P.p}
    {yWs rWs aWs : List (BitVec 64)}
    (hrL : rWs.length = P.n) (haL : aWs.length = P.n)
    (hY : ∀ i : Fin P.n, f64ValRat (yWs.getD i.val 0#64) = P.y i)
    (hInit : ∀ i : Fin P.n,
      rWs.getD i.val 0#64 = yWs.getD i.val 0#64 ∧
      aWs.getD i.val 0#64 = (yWs.getD i.val 0#64) &&& ivAbsMask) :
    PrimalResOuterInv P β 0 0 rWs aWs := by
  refine ⟨Nat.zero_le _, Nat.le_refl _, hrL, haL, fun i => ?_⟩
  rw [rangeSum_empty, r_sub_zero, ← hY i, (hInit i).1, (hInit i).2]
  exact primalResRowState_init (yWs.getD i.val 0#64)

public theorem primalResOuterInv_step_zero {P : UnifiedProb} {β : RVec P.p}
    {j nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hj : j < P.p) (hInv : PrimalResOuterInv P β j nnz rWs aWs)
    (hb0 : β ⟨j, hj⟩ = 0) :
    PrimalResOuterInv P β (j + 1) nnz rWs aWs := by
  rcases hInv with ⟨_, hnnzLe, hrL, haL, hrows⟩
  refine ⟨hj, Nat.le_succ_of_le hnnzLe, hrL, haL, fun i => ?_⟩
  rw [rangeSum_step (Nat.zero_le j) hj, hb0, Rat.mul_zero, Rat.add_zero]
  exact hrows i

public theorem primalResColInnerInv_of_outer {P : UnifiedProb} {β : RVec P.p}
    {j nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hInv : PrimalResOuterInv P β j nnz rWs aWs) :
    PrimalResColInnerInv P β j nnz 0 rWs aWs := by
  rcases hInv with ⟨_, _, hrL, haL, hrows⟩
  refine ⟨hrL, haL, fun i => ?_⟩
  simp only [Nat.not_lt_zero, ↓reduceIte]
  exact hrows i

public theorem primalResColInnerInv_step1 {P : UnifiedProb} {β : RVec P.p}
    {j nnz k : Nat} {rWs aWs : List (BitVec 64)}
    {xBit bBit pNew rNew aNew : BitVec 64}
    (hj : j < P.p) (hk : k < P.n)
    (hInv : PrimalResColInnerInv P β j nnz k rWs aWs)
    (hxVal : f64ValRat xBit = P.X ⟨k, hk⟩ ⟨j, hj⟩)
    (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xBit) (unpackFloat .d bBit)) pNew)
    (hrRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rWs.getD k 0#64)) (unpackFloat .d pNew)) rNew)
    (haRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aWs.getD k 0#64)) (unpackFloat .d (pNew &&& ivAbsMask))) aNew) :
    PrimalResColInnerInv P β j nnz (k + 1) (rWs.set k rNew) (aWs.set k aNew) := by
  rcases hInv with ⟨hrL, haL, hrows⟩
  refine ⟨by rw [List.length_set, hrL], by rw [List.length_set, haL], fun i => ?_⟩
  by_cases hik : i.val = k
  · have hiEq : i = ⟨k, hk⟩ := Fin.ext hik
    subst hiEq
    simp only [Nat.lt_succ_self, ↓reduceIte]
    rw [getD_set_self' rWs k rNew 0#64 (hrL.symm ▸ hk),
      getD_set_self' aWs k aNew 0#64 (haL.symm ▸ hk)]
    have hprev := hrows ⟨k, hk⟩
    simp only [Nat.lt_irrefl, ↓reduceIte] at hprev
    have hstep := primalResRowState_step hprev hpRel hrRel haRel
    rw [hxVal, hbVal] at hstep
    rw [rangeSum_step (Nat.zero_le j) hj, r_sub_sub_eq]
    exact hstep
  · rw [getD_set_ne' rWs k i.val rNew 0#64 hik, getD_set_ne' aWs k i.val aNew 0#64 hik]
    have hprev := hrows i
    by_cases hlt : i.val < k
    · have hlt1 : i.val < k + 1 := Nat.lt_succ_of_lt hlt
      simp only [hlt, hlt1, ↓reduceIte] at hprev ⊢
      exact hprev
    · have hlt1 : ¬(i.val < k + 1) :=
        fun h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim hlt hik
      simp only [hlt, hlt1, ↓reduceIte] at hprev ⊢
      exact hprev

public theorem primalResColInnerInv_step4 {P : UnifiedProb} {β : RVec P.p}
    {j nnz k : Nat} {rWs aWs : List (BitVec 64)}
    {x0 x1 x2 x3 bBit p0 p1 p2 p3 r0 r1 r2 r3 a0 a1 a2 a3 : BitVec 64}
    (hj : j < P.p) (hk3 : k + 3 < P.n)
    (hInv : PrimalResColInnerInv P β j nnz k rWs aWs)
    (hx0 : f64ValRat x0 = P.X ⟨k, Nat.lt_of_le_of_lt (Nat.le_add_right k 3) hk3⟩ ⟨j, hj⟩)
    (hx1 : f64ValRat x1 = P.X ⟨k + 1, Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) k) hk3⟩
      ⟨j, hj⟩)
    (hx2 : f64ValRat x2 = P.X ⟨k + 2, Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) k) hk3⟩
      ⟨j, hj⟩)
    (hx3 : f64ValRat x3 = P.X ⟨k + 3, hk3⟩ ⟨j, hj⟩)
    (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hp0 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x0) (unpackFloat .d bBit)) p0)
    (hp1 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x1) (unpackFloat .d bBit)) p1)
    (hp2 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x2) (unpackFloat .d bBit)) p2)
    (hp3 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x3) (unpackFloat .d bBit)) p3)
    (hr0 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rWs.getD k 0#64)) (unpackFloat .d p0)) r0)
    (hr1 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rWs.getD (k + 1) 0#64)) (unpackFloat .d p1)) r1)
    (hr2 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rWs.getD (k + 2) 0#64)) (unpackFloat .d p2)) r2)
    (hr3 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rWs.getD (k + 3) 0#64)) (unpackFloat .d p3)) r3)
    (ha0 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aWs.getD k 0#64)) (unpackFloat .d (p0 &&& ivAbsMask))) a0)
    (ha1 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aWs.getD (k + 1) 0#64)) (unpackFloat .d (p1 &&& ivAbsMask))) a1)
    (ha2 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aWs.getD (k + 2) 0#64)) (unpackFloat .d (p2 &&& ivAbsMask))) a2)
    (ha3 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aWs.getD (k + 3) 0#64)) (unpackFloat .d (p3 &&& ivAbsMask))) a3) :
    PrimalResColInnerInv P β j nnz (k + 4)
      ((((rWs.set k r0).set (k + 1) r1).set (k + 2) r2).set (k + 3) r3)
      ((((aWs.set k a0).set (k + 1) a1).set (k + 2) a2).set (k + 3) a3) := by
  have h1 := primalResColInnerInv_step1 hj (nat_lt_of_add3 hk3) hInv hx0 hbVal hp0 hr0 ha0
  have hr1' : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((rWs.set k r0).getD (k + 1) 0#64)) (unpackFloat .d p1)) r1 := by
    rwa [getD_set_ne' rWs k (k + 1) r0 0#64 (nat_ne_add_pos k 1 (by decide))]
  have ha1' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((aWs.set k a0).getD (k + 1) 0#64))
      (unpackFloat .d (p1 &&& ivAbsMask))) a1 := by
    rwa [getD_set_ne' aWs k (k + 1) a0 0#64 (nat_ne_add_pos k 1 (by decide))]
  have h2 := primalResColInnerInv_step1 hj (nat_add1_lt_of_add3 hk3) h1 hx1 hbVal hp1 hr1' ha1'
  have hr2' : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (((rWs.set k r0).set (k + 1) r1).getD (k + 2) 0#64))
      (unpackFloat .d p2)) r2 := by
    rwa [getD_set_ne' _ (k + 1) (k + 2) r1 0#64 (nat_add_ne_add k 2 1 (by decide)),
      getD_set_ne' rWs k (k + 2) r0 0#64 (nat_ne_add_pos k 2 (by decide))]
  have ha2' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (((aWs.set k a0).set (k + 1) a1).getD (k + 2) 0#64))
      (unpackFloat .d (p2 &&& ivAbsMask))) a2 := by
    rwa [getD_set_ne' _ (k + 1) (k + 2) a1 0#64 (nat_add_ne_add k 2 1 (by decide)),
      getD_set_ne' aWs k (k + 2) a0 0#64 (nat_ne_add_pos k 2 (by decide))]
  have h3 := primalResColInnerInv_step1 hj (nat_add2_lt_of_add3 hk3) h2 hx2 hbVal hp2 hr2' ha2'
  have hr3' : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((((rWs.set k r0).set (k + 1) r1).set (k + 2) r2).getD (k + 3) 0#64))
      (unpackFloat .d p3)) r3 := by
    rwa [getD_set_ne' _ (k + 2) (k + 3) r2 0#64 (nat_add_ne_add k 3 2 (by decide)),
      getD_set_ne' _ (k + 1) (k + 3) r1 0#64 (nat_add_ne_add k 3 1 (by decide)),
      getD_set_ne' rWs k (k + 3) r0 0#64 (nat_ne_add_pos k 3 (by decide))]
  have ha3' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((((aWs.set k a0).set (k + 1) a1).set (k + 2) a2).getD (k + 3) 0#64))
      (unpackFloat .d (p3 &&& ivAbsMask))) a3 := by
    rwa [getD_set_ne' _ (k + 2) (k + 3) a2 0#64 (nat_add_ne_add k 3 2 (by decide)),
      getD_set_ne' _ (k + 1) (k + 3) a1 0#64 (nat_add_ne_add k 3 1 (by decide)),
      getD_set_ne' aWs k (k + 3) a0 0#64 (nat_ne_add_pos k 3 (by decide))]
  exact primalResColInnerInv_step1 hj hk3 h3 hx3 hbVal hp3 hr3' ha3'

public theorem primalResOuterInv_of_col_done {P : UnifiedProb} {β : RVec P.p}
    {j nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hj : j < P.p) (hnnzLe : nnz ≤ j)
    (hCol : PrimalResColInnerInv P β j nnz P.n rWs aWs) :
    PrimalResOuterInv P β (j + 1) (nnz + 1) rWs aWs := by
  rcases hCol with ⟨hrL, haL, hrows⟩
  refine ⟨hj, Nat.add_le_add_right hnnzLe 1, hrL, haL, fun i => ?_⟩
  have h := hrows i
  simp only [i.isLt, ↓reduceIte] at h
  exact h

public theorem primalResRowState_at_full {P : UnifiedProb} {β : RVec P.p}
    {nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hInv : PrimalResOuterInv P β P.p nnz rWs aWs) (i : Fin P.n) :
    PrimalResRowState (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) nnz (P.res β i) := by
  have h := hInv.2.2.2.2 i
  rwa [rangeSum_full] at h

/-! ## 2. Shared Rump-Coefficient, Box-Feasibility, Block-Kind, & Join Helpers -/

@[expose] public def PrimalRumpCoeffs (nnz : Nat) (coeff_hi eta_term_hi : BitVec 64) : Prop :=
  0 < nnz →
    ∃ ku_hi two_ku_hi denom_lo : BitVec 64,
      0 < f64ValRat denom_lo ∧
      ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi ∧
      2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi ∧
      f64ValRat denom_lo ≤ 1 - f64ValRat two_ku_hi ∧
      (f64IsFinite coeff_hi = true → f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi) ∧
      (f64IsFinite eta_term_hi = true → (nnz : Rat) * (2 * eta64) ≤ f64ValRat eta_term_hi)

public theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group (fun xs m' => m' = m ∧ P xs)
    (fun J xs _ ⟨hm, hp⟩ => hm ▸ hbody J xs hp)
    (fun J hJ => hentry J fun xs hp => hJ xs m ⟨rfl, hp⟩)

public theorem wp_join0_same_eb {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Prop)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X ((bodies (J, ())).get Member.here ()) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group (fun _ m' => m' = m ∧ P)
    (fun J _ _ ⟨hm, hp⟩ => hm ▸ hbody J hp)
    (fun J hJ => hentry J fun hp => hJ () m ⟨rfl, hp⟩)

public theorem loSat_of_fcmp_le {wLo bj : BitVec 64} {lo : Option Rat}
    (hdec : decodeLoBound wLo = some lo) (hbF : f64IsFinite bj = true)
    (hle : fcmpLeaf .le .d wLo bj = true) : loSat lo (f64ValRat bj) := by
  unfold decodeLoBound at hdec
  by_cases hf : f64IsFinite wLo = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    subst hdec; unfold loSat
    exact (fcmpLeaf_eq_rat_le hf hbF).mp hle
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · simp only [Option.some.injEq] at hdec; subst hdec; trivial
    · cases hdec

public theorem hiSat_of_fcmp_le {wHi bj : BitVec 64} {hi : Option Rat}
    (hdec : decodeHiBound wHi = some hi) (hbF : f64IsFinite bj = true)
    (hle : fcmpLeaf .le .d bj wHi = true) : hiSat hi (f64ValRat bj) := by
  unfold decodeHiBound at hdec
  by_cases hf : f64IsFinite wHi = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    subst hdec; unfold hiSat
    exact (fcmpLeaf_eq_rat_le hbF hf).mp hle
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · simp only [Option.some.injEq] at hdec; subst hdec; trivial
    · cases hdec

public theorem finSum_prefix_step_congr {m : Nat} (g : Nat) (hg : g < m)
    (f f' : Fin m → Rat) (hPrev : ∀ k : Fin m, k.val < g → f' k = f k) :
    finSum (fun k : Fin m => if k.val < g + 1 then f' k else 0) =
      finSum (fun k : Fin m => if k.val < g then f k else 0) + f' ⟨g, hg⟩ := by
  rw [← finSum_ite_eq ⟨g, hg⟩ (f' ⟨g, hg⟩), ← finSum_add]
  refine finSum_congr fun k => ?_
  by_cases hkg : k = ⟨g, hg⟩
  · subst hkg
    simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, Rat.zero_add]
  · have hne : k.val ≠ g := fun h => hkg (Fin.ext h)
    by_cases hlt : k.val < g
    · have hlt1 : k.val < g + 1 := Nat.lt_succ_of_lt hlt
      simp only [hlt, hlt1, hkg, ↓reduceIte, Rat.add_zero, hPrev k hlt]
    · have hlt1 : ¬(k.val < g + 1) :=
        fun h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim hlt hne
      simp only [hlt, hlt1, hkg, ↓reduceIte, Rat.add_zero]

public theorem finSum_prefix_step {m : Nat} (g : Nat) (hg : g < m) (f : Fin m → Rat) :
    finSum (fun k : Fin m => if k.val < g + 1 then f k else 0) =
      finSum (fun k : Fin m => if k.val < g then f k else 0) + f ⟨g, hg⟩ :=
  finSum_prefix_step_congr g hg f f (fun _ _ => rfl)

public theorem bwen_gkind_decode_cases {kd : BitVec 32} {kind : BlockKind}
    (hdec : decodeBlockKind kd.toNat = some kind) :
    (kd = 1#32 ↔ kind = .elitist) ∧ (kd = 2#32 ↔ kind = .groupSgl) ∧
    (kd ≠ 1#32 → kd ≠ 2#32 → kind = .bwen) := by
  unfold decodeBlockKind at hdec
  cases h0 : kd.toNat with
  | zero =>
    rw [h0] at hdec; simp only [Option.some.injEq] at hdec; subst hdec
    have hkd : kd = 0#32 := BitVec.eq_of_toNat_eq h0
    subst hkd; decide
  | succ n1 =>
    cases n1 with
    | zero =>
      rw [h0] at hdec; simp only [Option.some.injEq] at hdec; subst hdec
      have hkd : kd = 1#32 := BitVec.eq_of_toNat_eq h0
      subst hkd; decide
    | succ n2 =>
      cases n2 with
      | zero =>
        rw [h0] at hdec; simp only [Option.some.injEq] at hdec; subst hdec
        have hkd : kd = 2#32 := BitVec.eq_of_toNat_eq h0
        subst hkd; decide
      | succ _ => rw [h0] at hdec; cases hdec

public theorem bv64_measure_sub1 {x : BitVec 64} {n : Nat}
    (hlt : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 ∧ (x + 1).toNat ≤ n ∧ n - (x + 1).toNat < n - x.toNat := by
  have h1 := bv64_add1_toNat' x (Nat.lt_of_le_of_lt hlt hn)
  exact ⟨h1, h1 ▸ hlt, h1 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self x.toNat)⟩

public theorem bv64_measure_sub4 {x : BitVec 64} {n : Nat}
    (hlt : x.toNat < n - n % 4) (hmod : x.toNat % 4 = 0) (hn : n < 2 ^ 64) :
    (x + 4).toNat = x.toNat + 4 ∧ x.toNat + 3 < n ∧
    (n - n % 4) - (x + 4).toNat < (n - n % 4) - x.toNat ∧
    (x + 4).toNat ≤ n - n % 4 ∧ (x + 4).toNat % 4 = 0 := by
  have hle4 : x.toNat + 4 ≤ n - n % 4 := nat_sub_mod4_le_sub4 hlt hmod
  have hleN : x.toNat + 4 ≤ n := Nat.le_trans hle4 (Nat.sub_le n (n % 4))
  have hlt64 : x.toNat + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt hleN hn
  have h4c : (4 : BitVec 64).toNat = 4 := rfl
  have h4 := bv64_add_toNat' x 4 (h4c.symm ▸ hlt64)
  rw [h4c] at h4
  refine ⟨h4, hleN,
    h4 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_add_of_pos_right (by decide)),
    h4 ▸ hle4, ?_⟩
  rw [h4, Nat.add_mod, hmod, Nat.mod_self, Nat.add_zero, Nat.zero_mod]

public theorem nat_eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnot : ¬a < b) : a = b :=
  Nat.le_antisymm hle (Nat.le_of_not_lt hnot)

public theorem primal_effNg_lt64 (P : UnifiedProb) : P.effNg < 2 ^ 64 := by
  unfold UnifiedProb.effNg
  by_cases h : (P.ng == 0) = true
  · simp only [h, ↓reduceIte]; decide
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact Nat.lt_of_le_of_lt (Nat.le_trans P.hng P.hp.2) (by decide)

/-! ## 3. Vectorized Primal Residual-Norm Helpers (`iv_dot_and_norm_f64`) -/

@[expose] public def PuNormCtx (n : Nat) (etaN inv1mcHi : BitVec 64) : Prop :=
  ∃ nuHi denomLo coeffHi oneMcLo : BitVec 64,
    (n : Rat) * u64 ≤ f64ValRat nuHi ∧
    f64ValRat denomLo ≤ 1 - f64ValRat nuHi ∧
    0 < f64ValRat denomLo ∧
    f64ValRat nuHi / f64ValRat denomLo ≤ f64ValRat coeffHi ∧
    ((n : Rat) * eta64) / f64ValRat denomLo ≤ f64ValRat etaN ∧
    f64ValRat oneMcLo ≤ 1 - f64ValRat coeffHi ∧
    0 < f64ValRat oneMcLo ∧
    1 / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi ∧
    0 ≤ f64ValRat inv1mcHi

public theorem pu_normSq_le {n : Nat} {a : RVec n}
    {a2 etaN inv1mcHi sumHi a2Hi : BitVec 64}
    (hctx : PuNormCtx n etaN inv1mcHi)
    (hX : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat a2 - normSq a).abs ≤ (ratPow (1 + u64) d - 1) * normSq a + c_eta * eta64)
    (hSum : f64ValRat a2 + f64ValRat etaN ≤ f64ValRat sumHi)
    (hMul : f64ValRat inv1mcHi * f64ValRat sumHi ≤ f64ValRat a2Hi) :
    normSq a ≤ f64ValRat a2Hi := by
  obtain ⟨nuHi, denomLo, coeffHi, oneMcLo, hnu, hden, hdenPos, hcoeff, hetaN,
    honeMc, honeMcPos, hinv, hinvNN⟩ := hctx
  obtain ⟨hnu_lt1, hcf, heta_bd⟩ := norm_coeff_hi_bound hnu hden hdenPos hcoeff
  obtain ⟨dX, cX, hdX, hcX, hbdX⟩ := hX
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heta0 : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have h1u : (1 : Rat) ≤ 1 + u64 := by
    have := Rat.add_le_add_left (c := (1 : Rat)).mpr hu0; rwa [Rat.add_zero] at this
  have hpowX : ratPow (1 + u64) dX ≤ ratPow (1 + u64) n :=
    ratPow_mono_of_ge_one h1u hdX
  have hgam := one_add_pow_sub_one_le_gamma hu0 n hnu_lt1
  unfold highamGamma at hgam
  have hpow_n : ratPow (1 + u64) n ≤ 1 / (1 - (n : Rat) * u64) := by
    have hne : 1 - (n : Rat) * u64 ≠ 0 := r_ne_of_pos (r_sub_pos hnu_lt1)
    have heq : ((n : Rat) * u64) / (1 - (n : Rat) * u64) + 1 = 1 / (1 - (n : Rat) * u64) := by
      have h1 : (1 : Rat) = (1 - (n : Rat) * u64) / (1 - (n : Rat) * u64) := (r_div_self hne).symm
      conv => lhs; rhs; rw [h1]
      rw [r_div_add_div_same, r_add_sub_cancel]
    exact heq ▸ r_le_of_sub_le hgam
  have hcx_le : cX * eta64 ≤ f64ValRat etaN := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hpowX hpow_n)
      (Rat.natCast_nonneg (a := n))
    have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hcX h1) heta0
    have heq : (n : Rat) * (1 / (1 - (n : Rat) * u64)) * eta64 =
        ((n : Rat) * eta64) / (1 - (n : Rat) * u64) := by
      rw [r_div_eq_mul_one_div, r_div_mul_assoc]
    rw [heq] at h2
    exact Rat.le_trans h2 (Rat.le_trans heta_bd hetaN)
  have hna_nn : 0 ≤ normSq a := normSq_nonneg a
  have hd_sub_le : ratPow (1 + u64) dX - 1 ≤ f64ValRat coeffHi :=
    Rat.le_trans (r_sub_le hpowX Rat.le_refl) (Rat.le_trans hgam hcf)
  have hmul_na := Rat.mul_le_mul_of_nonneg_right hd_sub_le hna_nn
  rw [rat_abs_le_iff] at hbdX
  have h1mc_na : f64ValRat oneMcLo * normSq a ≤ f64ValRat a2 + f64ValRat etaN := by
    have h1 := Rat.mul_le_mul_of_nonneg_right honeMc hna_nn
    have h2 : (1 - f64ValRat coeffHi) * normSq a = normSq a - f64ValRat coeffHi * normSq a := by
      rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.one_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
    have h3 : normSq a - f64ValRat a2 ≤ f64ValRat coeffHi * normSq a + f64ValRat etaN := by
      have hneg := Rat.neg_le_neg hbdX.1
      rw [Rat.neg_neg, r_neg_sub] at hneg
      exact Rat.le_trans hneg (r_add_le hmul_na hcx_le)
    have h4 : normSq a - f64ValRat coeffHi * normSq a ≤ f64ValRat a2 + f64ValRat etaN := by
      have h5 := r_le_of_sub_le h3
      exact r_sub_le_of_le_add (a := normSq a) (b := f64ValRat a2 + f64ValRat etaN)
        (c := f64ValRat coeffHi * normSq a)
        (by
          rw [Rat.add_assoc, Rat.add_comm (f64ValRat etaN) (f64ValRat a2)] at h5
          rwa [Rat.add_comm (f64ValRat a2 + f64ValRat etaN)])
    exact Rat.le_trans h1 (h2 ▸ h4)
  have h1 := Rat.mul_le_mul_of_nonneg_left h1mc_na
    (rat_div_nonneg (a := (1 : Rat)) (by decide) honeMcPos)
  have h2 : (1 / f64ValRat oneMcLo) * (f64ValRat oneMcLo * normSq a) = normSq a := by
    rw [← Rat.mul_assoc, Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ (r_ne_of_pos honeMcPos),
      Rat.one_mul]
  have hsum_nn : 0 ≤ f64ValRat a2 + f64ValRat etaN :=
    Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt honeMcPos) hna_nn) h1mc_na
  have h3 := Rat.mul_le_mul_of_nonneg_right hinv hsum_nn
  have h4 := Rat.mul_le_mul_of_nonneg_left hSum hinvNN
  rw [h2] at h1
  exact Rat.le_trans h1 (Rat.le_trans h3 (Rat.le_trans h4 hMul))

public theorem primalResRowState_rump_vec_err {nnz : Nat} (hnnz1 : 1 ≤ nnz)
    (hnnzMax : nnz + 1 < 2 ^ 51) {rBit aBit coeff_hi eta_term_hi : BitVec 64} {exactR : Rat}
    (hRow : PrimalResRowState rBit aBit nnz exactR)
    (hCoeffs : PrimalRumpCoeffs nnz coeff_hi eta_term_hi)
    (hrF : f64IsFinite rBit = true) (haF : f64IsFinite aBit = true)
    (hcF : f64IsFinite coeff_hi = true) (heF : f64IsFinite eta_term_hi = true) :
    0 ≤ f64ValRat aBit ∧ 0 ≤ f64ValRat coeff_hi ∧ 0 ≤ f64ValRat eta_term_hi ∧
    exactR.abs ≤ (f64ValRat rBit).abs +
      (f64ValRat coeff_hi * f64ValRat aBit + f64ValRat eta_term_hi) := by
  obtain ⟨ku_hi, two_ku_hi, denom_lo, hdenPos, hku, h2ku, hden, hcoeff, heta⟩ :=
    hCoeffs hnnz1
  have hcoeffLe := hcoeff hcF
  have hetaLe := heta heF
  rcases hRow with ⟨Sp, Pabs, hPnn, _, _, hfin⟩
  obtain ⟨haNN, hsum, habsPow, hprod⟩ := hfin ⟨hrF, haF⟩
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have hu1 : u64 ≤ 1 := u64_le_one
  have huHalf : u64 ≤ 1 / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)
  have hBern := one_sub_mul_le_pow hu0 hu1 nnz
  have habsLin : (1 - (nnz : Rat) * u64) * Pabs ≤ f64ValRat aBit :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hBern hPnn) habsPow
  have h2ku_lt1 : 2 * (((nnz + 1 : Nat) : Rat) * u64) < 1 := by
    have hlt51 := Rat.natCast_lt_natCast.mpr hnnzMax
    have hmul := Rat.mul_lt_mul_of_pos_right hlt51 u64_pos
    have hpow : ((2 ^ 51 : Nat) : Rat) * u64 = pow2Z (-2) := by
      unfold u64; rw [← pow2Z_ofNat_eq 51, ← pow2Z_add]; congr 1
    rw [hpow] at hmul
    have hm2 := Rat.mul_lt_mul_of_pos_left hmul (by decide : (0 : Rat) < 2)
    rw [← pow2Z_add_one, show (-2 : Int) + 1 = -1 from rfl, pow2Z_neg_one] at hm2
    exact r_lt_trans hm2 r_half_lt_one
  have hcf : (((nnz + 1 : Nat) : Rat) * u64) / (1 - 2 * (((nnz + 1 : Nat) : Rat) * u64)) ≤
      f64ValRat coeff_hi := by
    have h2ku_le : 2 * (((nnz + 1 : Nat) : Rat) * u64) ≤ f64ValRat two_ku_hi :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hku (by decide)) h2ku
    have hden_le : f64ValRat denom_lo ≤ 1 - 2 * (((nnz + 1 : Nat) : Rat) * u64) :=
      Rat.le_trans hden (r_sub_le Rat.le_refl h2ku_le)
    have hku_nn : 0 ≤ ((nnz + 1 : Nat) : Rat) * u64 :=
      Rat.mul_nonneg Rat.natCast_nonneg hu0
    have h1 := rat_one_div_le_one_div hdenPos hden_le
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 hku_nn
    have h3 := Rat.mul_le_mul_of_nonneg_right hku
      (rat_div_nonneg (a := (1 : Rat)) (by decide) hdenPos)
    rw [r_div_eq_mul_one_div, r_div_eq_mul_one_div] at h2
    rw [r_div_eq_mul_one_div, r_div_eq_mul_one_div] at h3
    exact Rat.le_trans h2 (Rat.le_trans h3 hcoeffLe)
  have hrump := rump_enclosure (k := nnz + 1) (m_prod := nnz)
    hu0 huHalf (Rat.le_of_lt eta64_pos) (Nat.succ_pos nnz) h2ku_lt1 hPnn haNN
    (by simpa using hsum) (by simpa using habsLin) hprod
  have hcfMul := Rat.mul_le_mul_of_nonneg_right hcf haNN
  have htri := rat_abs_add_le (f64ValRat rBit) (exactR - f64ValRat rBit)
  have hneg : (exactR - f64ValRat rBit).abs = (f64ValRat rBit - exactR).abs := by
    rw [← r_neg_sub (f64ValRat rBit) exactR, rat_abs_neg]
  rw [r_add_sub_cancel, hneg] at htri
  have hkuNN : 0 ≤ f64ValRat ku_hi :=
    Rat.le_trans (Rat.mul_nonneg (Rat.natCast_nonneg (a := nnz + 1)) hu0) hku
  have hcNN : 0 ≤ f64ValRat coeff_hi :=
    Rat.le_trans (rat_div_nonneg hkuNN hdenPos) hcoeffLe
  have heNN : 0 ≤ f64ValRat eta_term_hi :=
    Rat.le_trans (Rat.mul_nonneg (Rat.natCast_nonneg (a := nnz))
      (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))) hetaLe
  have herrBd : (f64ValRat rBit - exactR).abs ≤
      f64ValRat coeff_hi * f64ValRat aBit + f64ValRat eta_term_hi :=
    Rat.le_trans hrump (r_add_le hcfMul hetaLe)
  exact ⟨haNN, hcNN, heNN, Rat.le_trans htri (r_add_le Rat.le_refl herrBd)⟩

public theorem primalFit_vec_bound {n : Nat} {res rVec aVec : RVec n}
    {c t r2Base a2Hi rNorm aNorm sqrtN errNorm cross err2 r2Hi : Rat}
    (hr2Base : normSq rVec ≤ r2Base) (ha2Hi : normSq aVec ≤ a2Hi)
    (hc0 : 0 ≤ c) (ht0 : 0 ≤ t)
    (hRow : ∀ i : Fin n, 0 ≤ aVec i ∧ (res i).abs ≤ (rVec i).abs + (c * aVec i + t))
    (hrNorm0 : 0 ≤ rNorm) (hrNorm : r2Base ≤ ratSq rNorm)
    (haNorm0 : 0 ≤ aNorm) (haNorm : a2Hi ≤ ratSq aNorm)
    (hSqrtN0 : 0 ≤ sqrtN) (hSqrtN : (n : Rat) ≤ ratSq sqrtN)
    (hErrNorm : c * aNorm + sqrtN * t ≤ errNorm)
    (hCross : 2 * (rNorm * errNorm) ≤ cross)
    (hErr2 : ratSq errNorm ≤ err2)
    (hTot : r2Base + (cross + err2) ≤ r2Hi) :
    rangeSum 0 n (fun i => ratSq (res i)) ≤ r2Hi := by
  rw [rangeSum_full]
  let e : RVec n := fun i => c * aVec i + t
  have he0 : ∀ i : Fin n, 0 ≤ e i := fun i =>
    r_add_nonneg (Rat.mul_nonneg hc0 (hRow i).1) ht0
  have hOnesSq : normSq (fun _ : Fin n => (1 : Rat)) ≤ ratSq sqrtN := by
    unfold normSq
    rw [finSum_congr (g := fun _ => (1 : Rat)) (fun _ => by unfold ratSq; exact Rat.mul_one 1),
      finSum_const, Rat.mul_one]
    exact hSqrtN
  have haOne := finSum_abs_mul_le haNorm0 hSqrtN0 (Rat.le_trans ha2Hi haNorm) hOnesSq
  have hNormE_eq : normSq e =
      ratSq c * normSq aVec + (2 * c * t) * finSum (fun i => (aVec i * (1 : Rat)).abs) +
      (n : Rat) * ratSq t := by
    unfold normSq
    have hpt : ∀ i : Fin n, ratSq (e i) =
        ratSq c * ratSq (aVec i) + (2 * c * t) * (aVec i * (1 : Rat)).abs + ratSq t := by
      intro i
      have haI := (hRow i).1
      have habs1 : (aVec i * (1 : Rat)).abs = aVec i := by
        rw [Rat.mul_one, rat_abs_eq, ite_eq_left haI]
      rw [habs1]; dsimp only [e]
      have hlin := (r_sq_lin c (aVec i) 1 t).symm
      rw [Rat.one_mul, Rat.mul_one, show ratSq (1 : Rat) = 1 from Rat.mul_one 1,
        Rat.one_mul] at hlin
      exact hlin
    rw [finSum_congr hpt, finSum_add, finSum_add, finSum_mul_left, finSum_mul_left, finSum_const]
  have h2ctNN : 0 ≤ 2 * c * t := Rat.mul_nonneg (Rat.mul_nonneg (by decide) hc0) ht0
  have hLinNN : 0 ≤ c * aNorm + sqrtN * t :=
    r_add_nonneg (Rat.mul_nonneg hc0 haNorm0) (Rat.mul_nonneg hSqrtN0 ht0)
  have hErrNN : 0 ≤ errNorm := Rat.le_trans hLinNN hErrNorm
  have hNormE : normSq e ≤ ratSq errNorm := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans ha2Hi haNorm) (ratSq_nonneg c)
    have h2 := Rat.mul_le_mul_of_nonneg_left haOne h2ctNN
    have h3 := Rat.mul_le_mul_of_nonneg_right hSqrtN (ratSq_nonneg t)
    have hsq : ratSq (c * aNorm + sqrtN * t) ≤ ratSq errNorm :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_eq, rat_abs_eq, ite_eq_left hLinNN, ite_eq_left hErrNN]; exact hErrNorm)
    rw [hNormE_eq]
    exact Rat.le_trans (r_add_le (r_add_le h1 h2) h3) (r_sq_lin c aNorm sqrtN t ▸ hsq)
  have hCrossCS := finSum_abs_mul_le hrNorm0 hErrNN (Rat.le_trans hr2Base hrNorm) hNormE
  have hResPt : ∀ i : Fin n,
      ratSq (res i) ≤ ratSq (rVec i) + 2 * (rVec i * e i).abs + ratSq (e i) := by
    intro i
    have hri := rat_abs_nonneg (rVec i)
    have hei := he0 i
    have hsq := rat_sq_le_sq_of_abs_le (a := res i) (b := (rVec i).abs + e i)
      (by
        rw [rat_abs_eq ((rVec i).abs + e i), ite_eq_left (r_add_nonneg hri hei)]
        exact (hRow i).2)
    have hmulAbs : (rVec i * e i).abs = (rVec i).abs * e i := by
      rw [rat_abs_mul, rat_abs_eq (e i), ite_eq_left hei]
    have hrSq : ratSq ((rVec i).abs) = ratSq (rVec i) := rat_abs_sq (rVec i)
    have hexp : ratSq ((rVec i).abs + e i) =
        ratSq ((rVec i).abs) + 2 * ((rVec i).abs * e i) + ratSq (e i) :=
      r_mul_two_add (rVec i).abs (e i)
    rw [hmulAbs, ← hrSq, ← hexp]; exact hsq
  have hSumLe := finSum_le hResPt
  rw [finSum_add, finSum_add, finSum_mul_left] at hSumLe
  have hCross2 : 2 * finSum (fun i => (rVec i * e i).abs) ≤ cross :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hCrossCS (by decide)) hCross
  have hNormE2 : normSq e ≤ err2 := Rat.le_trans hNormE hErr2
  have hAll : normSq rVec + 2 * finSum (fun i => (rVec i * e i).abs) + normSq e ≤ r2Hi := by
    rw [Rat.add_assoc]
    exact Rat.le_trans (r_add_le hr2Base (r_add_le hCross2 hNormE2)) hTot
  exact Rat.le_trans hSumLe hAll

public theorem primalFit_exactZero_bound {n : Nat} {res : RVec n}
    (h0 : ∀ i : Fin n, res i = 0) :
    rangeSum 0 n (fun i => ratSq (res i)) ≤ f64ValRat 0#64 := by
  rw [rangeSum_full, f64ValRat_zero,
    finSum_congr (g := fun _ => (0 : Rat)) (fun i => by rw [h0 i]; exact Rat.mul_zero 0),
    finSum_zero]
  exact Rat.le_refl

end LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
