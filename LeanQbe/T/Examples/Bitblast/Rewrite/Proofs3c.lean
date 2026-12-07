/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs3b
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `Bitblast.Rewrite.Proofs3c`: WP Proof for `rw_opt_eq`

Proves `Func.wp` (`<= std3`, `0` `sorry`) for `rw_opt_eq` covering KnownBits conflict/const fold,
`~x == ~y`, `ADD`/`XOR` operand cancellation, linear `(x + c1 == c2)` / `(x ^ c1 == c2)` /
odd-multiplier `(c_odd * x == c2)` modular-inverse rewriting, and `(c_odd * x == c_odd * y)`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Rewrite.Program

/-! ## 1. Pure Arithmetic & Cancellation Lemmas -/

private theorem bv_beq_comm {w : Nat} (x y : BitVec w) : (x == y) = (y == x) := by
  cases h : (y == x)
  · simp only [beq_eq_false_iff_ne] at h ⊢; exact fun heq => h heq.symm
  · simp only [beq_iff_eq] at h ⊢; exact h.symm

private theorem eq_sub_ofNat64 {w : Nat} (hw : w ≤ 64) (c2 c1 : BitVec 64) :
    BitVec.ofNat w (c2 &&& mask64 w).toNat - BitVec.ofNat w (c1 &&& mask64 w).toNat =
      BitVec.ofNat w (((c2 &&& mask64 w) - (c1 &&& mask64 w)) &&& mask64 w).toNat := by
  rw [ofNat_and_mask64 hw, ofNat_and_mask64 hw, ofNat_and_mask64 hw]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_sub, toNat_and_mask64 hw, toNat_and_mask64 hw]
  have hdvd : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
  rw [Nat.mod_mod_of_dvd _ hdvd]
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 1 ≤ k := by
    cases k with
    | zero => simp at hk
    | succ _ => omega
  have hsub : 2 ^ 64 - c1.toNat % 2 ^ w + c2.toNat % 2 ^ w =
      (2 ^ w - c1.toNat % 2 ^ w + c2.toNat % 2 ^ w) + 2 ^ w * (k - 1) := by
    have hlt : c1.toNat % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    have hkm : 2 ^ w * k = 2 ^ w + 2 ^ w * (k - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have : 2 ^ w ≤ 2 ^ w * k := Nat.le_mul_of_pos_right _ hkpos
      omega
    rw [hk, hkm]; omega
  rw [hsub, Nat.add_mul_mod_self_left]

private theorem eq_xor_ofNat64 {w : Nat} (hw : w ≤ 64) (c2 c1 : BitVec 64) :
    BitVec.ofNat w (c2 &&& mask64 w).toNat ^^^ BitVec.ofNat w (c1 &&& mask64 w).toNat =
      BitVec.ofNat w (((c2 &&& mask64 w) ^^^ (c1 &&& mask64 w)) &&& mask64 w).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := by omega
  simp [hi, hi64, mask64_getLsbD]

private theorem eq_mul_inv_ofNat64 {w : Nat} (hw : w ≤ 64) (inv c2 : BitVec 64) :
    BitVec.ofNat w inv.toNat * BitVec.ofNat w (c2 &&& mask64 w).toNat =
      BitVec.ofNat w ((inv * (c2 &&& mask64 w)) &&& mask64 w).toNat := by
  rw [ofNat_and_mask64 hw, ofNat_and_mask64 hw]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_mul, toNat_and_mask64 hw, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw),
    Nat.mul_mod inv.toNat, Nat.mod_mod]

private theorem opt_eq_add_xor_cancel {cfg : RwCfg} {s : RwState} {ew a b x y : Nat}
    {ea eb : BVExpr ew} (hInv : OutDagInv cfg s)
    (ha : a < s.nn) (hb : b < s.nn)
    (hga : s.ndMap.get? a = some (.bv ew ea)) (hgb : s.ndMap.get? b = some (.bv ew eb))
    (hop : (ndW s.outNd (5 * a) = opAdd ∧ ndW s.outNd (5 * b) = opAdd) ∨
           (ndW s.outNd (5 * a) = opXor ∧ ndW s.outNd (5 * b) = opXor))
    (hmatch :
      (ndW s.outNd (5 * a + 2) = ndW s.outNd (5 * b + 2) ∧
        x = ndW s.outNd (5 * a + 3) ∧ y = ndW s.outNd (5 * b + 3)) ∨
      (ndW s.outNd (5 * a + 2) = ndW s.outNd (5 * b + 3) ∧
        x = ndW s.outNd (5 * a + 3) ∧ y = ndW s.outNd (5 * b + 2)) ∨
      (ndW s.outNd (5 * a + 3) = ndW s.outNd (5 * b + 2) ∧
        x = ndW s.outNd (5 * a + 2) ∧ y = ndW s.outNd (5 * b + 3)) ∨
      (ndW s.outNd (5 * a + 3) = ndW s.outNd (5 * b + 3) ∧
        x = ndW s.outNd (5 * a + 2) ∧ y = ndW s.outNd (5 * b + 2))) :
    x < s.nn ∧ y < s.nn ∧ ∃ ex ey : BVExpr ew,
      s.ndMap.get? x = some (.bv ew ex) ∧ s.ndMap.get? y = some (.bv ew ey) ∧
      ∀ env, (ex.eval env == ey.eval env) = (ea.eval env == eb.eval env) := by
  rcases hop with ⟨haop, hbop⟩ | ⟨haop, hbop⟩
  · obtain ⟨ha0, ha1, ea0, ea1, hga0, hga1, _, _, _, heva, _⟩ :=
      outDag_inv_bin hInv ha hga haop (by decide) (by decide)
    obtain ⟨hb0, hb1, eb0, eb1, hgb0, hgb1, _, _, _, hevb, _⟩ :=
      outDag_inv_bin hInv hb hgb hbop (by decide) (by decide)
    rcases hmatch with ⟨heq, rfl, rfl⟩ | ⟨heq, rfl, rfl⟩ | ⟨heq, rfl, rfl⟩ | ⟨heq, rfl, rfl⟩
    · rw [heq, hgb0] at hga0; cases hga0
      exact ⟨Nat.lt_trans ha1 ha, Nat.lt_trans hb1 hb, ea1, eb1, hga1, hgb1, fun env => by
        rw [heva rfl env, hevb rfl env, rw_eq_add_cancel]⟩
    · rw [heq, hgb1] at hga0; cases hga0
      exact ⟨Nat.lt_trans ha1 ha, Nat.lt_trans hb0 hb, ea1, eb0, hga1, hgb0, fun env => by
        rw [heva rfl env, hevb rfl env, BitVec.add_comm (eb0.eval env), rw_eq_add_cancel]⟩
    · rw [heq, hgb0] at hga1; cases hga1
      exact ⟨Nat.lt_trans ha0 ha, Nat.lt_trans hb1 hb, ea0, eb1, hga0, hgb1, fun env => by
        rw [heva rfl env, hevb rfl env, BitVec.add_comm (ea0.eval env), rw_eq_add_cancel]⟩
    · rw [heq, hgb1] at hga1; cases hga1
      exact ⟨Nat.lt_trans ha0 ha, Nat.lt_trans hb0 hb, ea0, eb0, hga0, hgb0, fun env => by
        rw [heva rfl env, hevb rfl env, BitVec.add_comm (ea0.eval env),
          BitVec.add_comm (eb0.eval env), rw_eq_add_cancel]⟩
  · obtain ⟨ha0, ha1, ea0, ea1, hga0, hga1, _, _, heva, _, _⟩ :=
      outDag_inv_bin hInv ha hga haop (by decide) (by decide)
    obtain ⟨hb0, hb1, eb0, eb1, hgb0, hgb1, _, _, hevb, _, _⟩ :=
      outDag_inv_bin hInv hb hgb hbop (by decide) (by decide)
    rcases hmatch with ⟨heq, rfl, rfl⟩ | ⟨heq, rfl, rfl⟩ | ⟨heq, rfl, rfl⟩ | ⟨heq, rfl, rfl⟩
    · rw [heq, hgb0] at hga0; cases hga0
      exact ⟨Nat.lt_trans ha1 ha, Nat.lt_trans hb1 hb, ea1, eb1, hga1, hgb1, fun env => by
        rw [heva rfl env, hevb rfl env, rw_eq_xor_cancel]⟩
    · rw [heq, hgb1] at hga0; cases hga0
      exact ⟨Nat.lt_trans ha1 ha, Nat.lt_trans hb0 hb, ea1, eb0, hga1, hgb0, fun env => by
        rw [heva rfl env, hevb rfl env, BitVec.xor_comm (eb0.eval env), rw_eq_xor_cancel]⟩
    · rw [heq, hgb0] at hga1; cases hga1
      exact ⟨Nat.lt_trans ha0 ha, Nat.lt_trans hb1 hb, ea0, eb1, hga0, hgb1, fun env => by
        rw [heva rfl env, hevb rfl env, BitVec.xor_comm (ea0.eval env), rw_eq_xor_cancel]⟩
    · rw [heq, hgb1] at hga1; cases hga1
      exact ⟨Nat.lt_trans ha0 ha, Nat.lt_trans hb0 hb, ea0, eb0, hga0, hgb0, fun env => by
        rw [heva rfl env, hevb rfl env, BitVec.xor_comm (ea0.eval env),
          BitVec.xor_comm (eb0.eval env), rw_eq_xor_cancel]⟩

private theorem opt_eq_mul_odd_cancel {cfg : RwCfg} {s : RwState} {ew a b cm x y : Nat}
    {ea eb : BVExpr ew} (hInv : OutDagInv cfg s) (hw64 : ew ≤ 64)
    (ha : a < s.nn) (hb : b < s.nn)
    (hga : s.ndMap.get? a = some (.bv ew ea)) (hgb : s.ndMap.get? b = some (.bv ew eb))
    (haop : ndW s.outNd (5 * a) = opMul) (hbop : ndW s.outNd (5 * b) = opMul)
    (hmatch :
      (cm = ndW s.outNd (5 * a + 2) ∧ cm = ndW s.outNd (5 * b + 2) ∧
        x = ndW s.outNd (5 * a + 3) ∧ y = ndW s.outNd (5 * b + 3)) ∨
      (cm = ndW s.outNd (5 * a + 2) ∧ cm = ndW s.outNd (5 * b + 3) ∧
        x = ndW s.outNd (5 * a + 3) ∧ y = ndW s.outNd (5 * b + 2)) ∨
      (cm = ndW s.outNd (5 * a + 3) ∧ cm = ndW s.outNd (5 * b + 2) ∧
        x = ndW s.outNd (5 * a + 2) ∧ y = ndW s.outNd (5 * b + 3)) ∨
      (cm = ndW s.outNd (5 * a + 3) ∧ cm = ndW s.outNd (5 * b + 3) ∧
        x = ndW s.outNd (5 * a + 2) ∧ y = ndW s.outNd (5 * b + 2)))
    (hfull : ((s.ok0.getD cm 0#64 ||| s.ok1.getD cm 0#64) &&& mask64 ew) = mask64 ew)
    (hodd : ((s.ok1.getD cm 0#64 &&& mask64 ew) &&& 1#64) = 1#64) :
    x < s.nn ∧ y < s.nn ∧ ∃ ex ey : BVExpr ew,
      s.ndMap.get? x = some (.bv ew ex) ∧ s.ndMap.get? y = some (.bv ew ey) ∧
      ∀ env, (ex.eval env == ey.eval env) = (ea.eval env == eb.eval env) := by
  obtain ⟨ha0, ha1, ea0, ea1, hga0, hga1, _, _, _, _, heva⟩ :=
    outDag_inv_bin hInv ha hga haop (by decide) (by decide)
  obtain ⟨hb0, hb1, eb0, eb1, hgb0, hgb1, _, _, _, _, hevb⟩ :=
    outDag_inv_bin hInv hb hgb hbop (by decide) (by decide)
  rcases hmatch with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ |
      ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩
  · have hcm : cm < s.nn := by rw [h1]; exact Nat.lt_trans ha0 ha
    rw [← h1] at hga0; rw [← h2] at hgb0; rw [hga0] at hgb0; cases hgb0
    have hcv := outDag_const_val hInv hcm hw64 hga0 hfull
    exact ⟨Nat.lt_trans ha1 ha, Nat.lt_trans hb1 hb, ea1, eb1, hga1, hgb1, fun env => by
      rw [heva rfl env, hevb rfl env, hcv env, rw_eq_mul_odd_cancel hw64 hodd]⟩
  · have hcm : cm < s.nn := by rw [h1]; exact Nat.lt_trans ha0 ha
    rw [← h1] at hga0; rw [← h2] at hgb1; rw [hga0] at hgb1; cases hgb1
    have hcv := outDag_const_val hInv hcm hw64 hga0 hfull
    exact ⟨Nat.lt_trans ha1 ha, Nat.lt_trans hb0 hb, ea1, eb0, hga1, hgb0, fun env => by
      rw [heva rfl env, hevb rfl env, BitVec.mul_comm (eb0.eval env), hcv env,
        rw_eq_mul_odd_cancel hw64 hodd]⟩
  · have hcm : cm < s.nn := by rw [h1]; exact Nat.lt_trans ha1 ha
    rw [← h1] at hga1; rw [← h2] at hgb0; rw [hga1] at hgb0; cases hgb0
    have hcv := outDag_const_val hInv hcm hw64 hga1 hfull
    exact ⟨Nat.lt_trans ha0 ha, Nat.lt_trans hb1 hb, ea0, eb1, hga0, hgb1, fun env => by
      rw [heva rfl env, hevb rfl env, BitVec.mul_comm (ea0.eval env), hcv env,
        rw_eq_mul_odd_cancel hw64 hodd]⟩
  · have hcm : cm < s.nn := by rw [h1]; exact Nat.lt_trans ha1 ha
    rw [← h1] at hga1; rw [← h2] at hgb1; rw [hga1] at hgb1; cases hgb1
    have hcv := outDag_const_val hInv hcm hw64 hga1 hfull
    exact ⟨Nat.lt_trans ha0 ha, Nat.lt_trans hb0 hb, ea0, eb0, hga0, hgb0, fun env => by
      rw [heva rfl env, hevb rfl env, BitVec.mul_comm (ea0.eval env),
        BitVec.mul_comm (eb0.eval env), hcv env, rw_eq_mul_odd_cancel hw64 hodd]⟩

private theorem ndW_idx0_eq_of_eq {s : RwState} {cap : Nat}
    (hCap : cap < 0x0FFFFFFF) (x : BitVec 32) (hx : x.toNat < cap)
    (hLen : s.outNd.length = 5 * cap) (c : BitVec 32)
    {hbi : x.toNat % 2 ^ 64 * (5 % 2 ^ 64) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < s.outNd.length}
    (h : s.outNd[x.toNat % 2 ^ 64 * (5 % 2 ^ 64) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4]'hbi = c) :
    ndW s.outNd (5 * x.toNat) = c.toNat := by
  have h0 : x.toNat * 5 * 4 % 18446744073709551616 / 4 = 5 * x.toNat := by omega
  rw [ndW_of_getElem (by omega)]
  exact congrArg BitVec.toNat (by simpa [h0] using h)

private theorem ndW_idx2_eq_idx2_3c {s : RwState} {cap : Nat} {x y : BitVec 32}
    (hCap : cap < 0x0FFFFFFF) (hx : x.toNat < cap) (hy : y.toNat < cap)
    (hLen : s.outNd.length = 5 * cap)
    {hbx : (x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < s.outNd.length}
    {hby : (y.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < s.outNd.length}
    (h : s.outNd[(x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
        (4 % 2 ^ 64) % 2 ^ 64 / 4]'hbx =
      s.outNd[(y.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
        (4 % 2 ^ 64) % 2 ^ 64 / 4]'hby) :
    ndW s.outNd (5 * x.toNat + 2) = ndW s.outNd (5 * y.toNat + 2) := by
  have hx2 : (x.toNat % 18446744073709551616 * 5 + 2) * 4 %
      18446744073709551616 / 4 = 5 * x.toNat + 2 := by omega
  have hy2 : (y.toNat % 18446744073709551616 * 5 + 2) * 4 %
      18446744073709551616 / 4 = 5 * y.toNat + 2 := by omega
  rw [ndW_of_getElem (by omega), ndW_of_getElem (by omega)]
  exact congrArg BitVec.toNat (by simpa [hx2, hy2] using h)

private theorem opt_eq_lhs_rhs_sem {cfg : RwCfg} {s : RwState} {ew : Nat}
    {a b lhs rhsC : BitVec 32} {ea eb : BVExpr ew} {ac bc : Bool}
    {fT : BVExpr.Assignment → Bool}
    (hInv : OutDagInv cfg s) (hew64 : ew ≤ 64)
    (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv ew ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv ew eb))
    (hSem : ∀ env, (ea.eval env == eb.eval env) = fT env)
    (hac : ac = true → ew ≤ 64 ∧
      ((s.ok0.getD a.toNat 0#64 ||| s.ok1.getD a.toNat 0#64) &&& mask64 ew) = mask64 ew)
    (hbc : bc = true → ew ≤ 64 ∧
      ((s.ok0.getD b.toNat 0#64 ||| s.ok1.getD b.toNat 0#64) &&& mask64 ew) = mask64 ew)
    (hne_ab : ac ≠ bc) (hlhs : lhs = if ac then b else a)
    (hrhsC : rhsC = if ac then a else b) :
    ∃ elhs : BVExpr ew,
      s.ndMap.get? lhs.toNat = some (.bv ew elhs) ∧
      ∀ env, (elhs.eval env ==
        BitVec.ofNat ew (s.ok1.getD rhsC.toNat 0#64 &&& mask64 ew).toNat) = fT env := by
  cases hac' : ac
  · have hbc' : bc = true := by
      cases h : bc; exfalso; exact hne_ab (by rw [hac', h]); rfl
    have hcvb := outDag_const_val hInv hb hew64 hgb (hbc hbc').2
    rw [hlhs, hrhsC, hac']
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨ea, hga, fun env => by rw [← hcvb env, hSem env]⟩
  · have hcva := outDag_const_val hInv ha hew64 hga (hac hac').2
    rw [hlhs, hrhsC, hac']
    simp only [↓reduceIte]
    exact ⟨eb, hgb, fun env => by rw [← hcva env, bv_beq_comm, hSem env]⟩

private theorem opt_eq_linear_decomp {cfg : RwCfg} {s : RwState} {ew : Nat}
    {lhs l0 l1 x c1i lop : BitVec 32} {elhs : BVExpr ew} {l0c l1c : Bool}
    (hInv : OutDagInv cfg s) (hew64 : ew ≤ 64) (hlhs_nn : lhs.toNat < s.nn)
    (hglhs : s.ndMap.get? lhs.toNat = some (.bv ew elhs))
    (hlop_nat : lop.toNat = ndW s.outNd (5 * lhs.toNat))
    (hlop3 : lop.toNat = opAdd ∨ lop.toNat = opXor ∨ lop.toNat = opMul)
    (hl0_nat : l0.toNat = ndW s.outNd (5 * lhs.toNat + 2))
    (hl1_nat : l1.toNat = ndW s.outNd (5 * lhs.toNat + 3))
    (hl0_nn : l0.toNat < s.nn) (hl1_nn : l1.toNat < s.nn)
    (hl0c : l0c = true → ew ≤ 64 ∧
      ((s.ok0.getD l0.toNat 0#64 ||| s.ok1.getD l0.toNat 0#64) &&& mask64 ew) = mask64 ew)
    (hl1c : l1c = true → ew ≤ 64 ∧
      ((s.ok0.getD l1.toNat 0#64 ||| s.ok1.getD l1.toNat 0#64) &&& mask64 ew) = mask64 ew)
    (hl01 : l0c = true ∨ l1c = true)
    (hx_eq : x = if l0c then l1 else l0) (hc1i : c1i = if l0c then l0 else l1) :
    ∃ ex : BVExpr ew,
      s.ndMap.get? x.toNat = some (.bv ew ex) ∧
      (lop.toNat = opAdd → ∀ env, elhs.eval env =
        ex.eval env + BitVec.ofNat ew (s.ok1.getD c1i.toNat 0#64 &&& mask64 ew).toNat) ∧
      (lop.toNat = opXor → ∀ env, elhs.eval env =
        ex.eval env ^^^ BitVec.ofNat ew (s.ok1.getD c1i.toNat 0#64 &&& mask64 ew).toNat) ∧
      (lop.toNat = opMul → ∀ env, elhs.eval env =
        BitVec.ofNat ew (s.ok1.getD c1i.toNat 0#64 &&& mask64 ew).toNat * ex.eval env) := by
  have hlo_b : opAnd ≤ lop.toNat := by rcases hlop3 with h | h | h <;> rw [h] <;> decide
  have hhi_b : lop.toNat ≤ opUmod := by rcases hlop3 with h | h | h <;> rw [h] <;> decide
  obtain ⟨_, _, el0, el1, hgl0, hgl1, _, _, hevxor, hevadd, hevmul⟩ :=
    outDag_inv_bin hInv hlhs_nn hglhs hlop_nat.symm hlo_b hhi_b
  rw [← hl0_nat] at hgl0; rw [← hl1_nat] at hgl1
  cases h0 : l0c
  · have h1 : l1c = true := by rcases hl01 with h | h; rw [h0] at h; cases h; exact h
    have hcv1 := outDag_const_val hInv hl1_nn hew64 hgl1 (hl1c h1).2
    rw [hx_eq, hc1i, h0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨el0, hgl0,
      fun h env => by rw [hevadd h env, hcv1 env],
      fun h env => by rw [hevxor h env, hcv1 env],
      fun h env => by rw [hevmul h env, hcv1 env, BitVec.mul_comm]⟩
  · have hcv0 := outDag_const_val hInv hl0_nn hew64 hgl0 (hl0c h0).2
    rw [hx_eq, hc1i, h0]
    simp only [↓reduceIte]
    exact ⟨el1, hgl1,
      fun h env => by rw [hevadd h env, hcv0 env, BitVec.add_comm],
      fun h env => by rw [hevxor h env, hcv0 env, BitVec.xor_comm],
      fun h env => by rw [hevmul h env, hcv0 env]⟩

private theorem eq_linear_add_ev {s : RwState} {ew : Nat} {rhsC c1i : BitVec 32}
    {elhs ex : BVExpr ew} {fT : BVExpr.Assignment → Bool}
    (hew64 : ew ≤ 64) (hrhs_ok1 : rhsC.toNat < s.ok1.length)
    (hc1_ok1 : c1i.toNat < s.ok1.length)
    (hevlhs : ∀ env, (elhs.eval env ==
      BitVec.ofNat ew (s.ok1.getD rhsC.toNat 0#64 &&& mask64 ew).toNat) = fT env)
    (hadd : ∀ env, elhs.eval env =
      ex.eval env + BitVec.ofNat ew (s.ok1.getD c1i.toNat 0#64 &&& mask64 ew).toNat) :
    ∀ env, (ex.eval env ==
      BitVec.ofNat ew
        (((s.ok1[rhsC.toNat]'hrhs_ok1 &&& mask64 ew) -
          (s.ok1[c1i.toNat]'hc1_ok1 &&& mask64 ew)) &&& mask64 ew).toNat) = fT env := by
  intro env
  rw [← hevlhs env, hadd env, rw_eq_add_const, eq_sub_ofNat64 hew64]
  simp [ok_getElem_eq_getD hrhs_ok1, ok_getElem_eq_getD hc1_ok1]

private theorem eq_linear_xor_ev {s : RwState} {ew : Nat} {rhsC c1i : BitVec 32}
    {elhs ex : BVExpr ew} {fT : BVExpr.Assignment → Bool}
    (hew64 : ew ≤ 64) (hrhs_ok1 : rhsC.toNat < s.ok1.length)
    (hc1_ok1 : c1i.toNat < s.ok1.length)
    (hevlhs : ∀ env, (elhs.eval env ==
      BitVec.ofNat ew (s.ok1.getD rhsC.toNat 0#64 &&& mask64 ew).toNat) = fT env)
    (hxor : ∀ env, elhs.eval env =
      ex.eval env ^^^ BitVec.ofNat ew (s.ok1.getD c1i.toNat 0#64 &&& mask64 ew).toNat) :
    ∀ env, (ex.eval env ==
      BitVec.ofNat ew
        (((s.ok1[rhsC.toNat]'hrhs_ok1 &&& mask64 ew) ^^^
          (s.ok1[c1i.toNat]'hc1_ok1 &&& mask64 ew)) &&& mask64 ew).toNat) = fT env := by
  intro env
  rw [← hevlhs env, hxor env, rw_eq_xor_const, eq_xor_ofNat64 hew64]
  simp [ok_getElem_eq_getD hrhs_ok1, ok_getElem_eq_getD hc1_ok1]

private theorem eq_linear_mul_ev {s : RwState} {ew : Nat} {rhsC c1i : BitVec 32}
    {elhs ex : BVExpr ew} {fT : BVExpr.Assignment → Bool}
    (hew64 : ew ≤ 64) (hrhs_ok1 : rhsC.toNat < s.ok1.length)
    (hc1_ok1 : c1i.toNat < s.ok1.length)
    (hodd : ((s.ok1[c1i.toNat]'hc1_ok1 &&& mask64 ew) &&& 1#64) = 1#64)
    (hevlhs : ∀ env, (elhs.eval env ==
      BitVec.ofNat ew (s.ok1.getD rhsC.toNat 0#64 &&& mask64 ew).toNat) = fT env)
    (hmul : ∀ env, elhs.eval env =
      BitVec.ofNat ew (s.ok1.getD c1i.toNat 0#64 &&& mask64 ew).toNat * ex.eval env) :
    ∀ env, (ex.eval env ==
      BitVec.ofNat ew
        ((modInv64 (s.ok1[c1i.toNat]'hc1_ok1 &&& mask64 ew) *
          (s.ok1[rhsC.toNat]'hrhs_ok1 &&& mask64 ew)) &&& mask64 ew).toNat) = fT env := by
  intro env
  rw [← hevlhs env, hmul env, ← ok_getElem_eq_getD hc1_ok1, ← ok_getElem_eq_getD hrhs_ok1,
    rw_eq_mul_odd_const hew64 hodd, eq_mul_inv_ofNat64 hew64]

private theorem eq_not_same_ev {cfg : RwCfg} {s : RwState} {ew : Nat} {a b : BitVec 32}
    {ea eb : BVExpr ew} {fT : BVExpr.Assignment → Bool}
    (hInv : OutDagInv cfg s) (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv ew ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv ew eb))
    (hSem : ∀ env, (ea.eval env == eb.eval env) = fT env)
    (hna : ndW s.outNd (5 * a.toNat) = opNot) (hnb : ndW s.outNd (5 * b.toNat) = opNot)
    (hxy : ndW s.outNd (5 * a.toNat + 2) = ndW s.outNd (5 * b.toNat + 2)) :
    ∀ env, fT env = ((1#32 &&& 1#32) != 0#32) := by
  obtain ⟨_, ex, hgx, heva⟩ := outDag_inv_not hInv ha hga hna
  obtain ⟨_, ey, hgy, hevb⟩ := outDag_inv_not hInv hb hgb hnb
  rw [hxy, hgy] at hgx; cases hgx
  intro env; rw [← hSem env, heva env, hevb env]; simp

private theorem eq_not_diff_info {cfg : RwCfg} {s : RwState} {ew : Nat}
    {a b x y : BitVec 32} {ea eb : BVExpr ew} {fT : BVExpr.Assignment → Bool}
    (hInv : OutDagInv cfg s) (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv ew ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv ew eb))
    (hSem : ∀ env, (ea.eval env == eb.eval env) = fT env)
    (hna : ndW s.outNd (5 * a.toNat) = opNot) (hnb : ndW s.outNd (5 * b.toNat) = opNot)
    (hx_nat : x.toNat = ndW s.outNd (5 * a.toNat + 2))
    (hy_nat : y.toNat = ndW s.outNd (5 * b.toNat + 2)) :
    x.toNat < s.nn ∧ y.toNat < s.nn ∧ ∃ ex ey : BVExpr ew,
      s.ndMap.get? x.toNat = some (.bv ew ex) ∧
      s.ndMap.get? y.toNat = some (.bv ew ey) ∧
      ∀ env, (ex.eval env == ey.eval env) = fT env := by
  obtain ⟨hx_lt, ex, hgx, heva⟩ := outDag_inv_not hInv ha hga hna
  obtain ⟨hy_lt, ey, hgy, hevb⟩ := outDag_inv_not hInv hb hgb hnb
  rw [← hx_nat] at hx_lt hgx; rw [← hy_nat] at hy_lt hgy
  exact ⟨Nat.lt_trans hx_lt ha, Nat.lt_trans hy_lt hb, ex, ey, hgx, hgy,
    fun env => by rw [← rw_eq_not_not, ← heva env, ← hevb env, hSem env]⟩

/-! ## 2. Factored WP Sub-Lemmas for `rw_opt_eq` -/

private theorem eq_swap_emit_wp {Γ : Env} {cfg : RwCfg} {s s1 : RwState}
    {fT : BVExpr.Assignment → Bool} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {ew : Nat} {ex ey : BVExpr ew} {x y : BitVec 32}
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hBox : OptBoolCtx cfg s fT R Q) (hInv1 : OutDagInv cfg s1) (hExt1 : OutDagExt s s1)
    (hm : (RwMem cfg s1 ⋆ R) m) (hx : x.toNat < s1.nn) (hy : y.toNat < s1.nn)
    (hgx : s1.ndMap.get? x.toNat = some (.bv ew ex))
    (hgy : s1.ndMap.get? y.toNat = some (.bv ew ey))
    (hev : ∀ env, (ex.eval env == ey.eval env) = fT env) :
    wp Γ Q X
      (Expr.group
        (fun _Js => Blocks.cons (ts := [i32, i32]) (fun p =>
          Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
            (Arg.var cfg.stPtr, Arg.imm 22, Arg.imm 1, Arg.var p.fst, Arg.var p.snd.fst,
              Arg.imm 0, ())
            (fun r => Expr.ret (Arg.var r.fst, ()))) Blocks.nil)
        (fun Js =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
              args := (Arg.var x, Arg.var y, ()) }
          fun p => Expr.jnz (Arg.var p.fst)
            (Expr.jump Js.fst (Arg.var y, Arg.var x, ()))
            (Expr.jump Js.fst (Arg.var x, Arg.var y, ())))) m := by
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p mS => mS = m ∧ p.1.toNat < s1.nn ∧ p.2.toNat < s1.nn ∧
      ∃ ex' ey' : BVExpr ew,
        s1.ndMap.get? p.1.toNat = some (.bv ew ex') ∧
        s1.ndMap.get? p.2.toNat = some (.bv ew ey') ∧
        ∀ env, (ex'.eval env == ey'.eval env) = fT env) ?_ ?_
  · intro _JS ⟨x1, y1⟩ mS ⟨rfl, hx1, hy1, ex', ey', hgx', hgy', hev'⟩
    dsimp only at hx1 hy1 ex' ey' hgx' hgy' hev' ⊢
    exact ret_eq_raw_wp hRaw hBox hInv1 hExt1 hm hx1 hy1 hgx' hgy' hev'
  · intro JS hJS
    sym =>
      fsteps_nogrp
      · ftactic => exact hJS (y, x) m ⟨rfl, hy, hx, ey, ex, hgy, hgx,
          fun env => by rw [bv_beq_comm, hev env]⟩
      · ftactic => exact hJS (x, y) m ⟨rfl, hx, hy, ex, ey, hgx, hgy, hev⟩

private theorem eq_linear_emit_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {fT : BVExpr.Assignment → Bool} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {ew : Nat} {ew32 x : BitVec 32} {ex : BVExpr ew} {v : BitVec 64}
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hBox : OptBoolCtx cfg s fT R Q) (hm : (RwMem cfg s ⋆ R) m)
    (hew_nat : ew32.toNat = ew) (hx : x.toNat < s.nn)
    (hgx : s.ndMap.get? x.toNat = some (.bv ew ex))
    (hev : ∀ env, (ex.eval env == BitVec.ofNat ew v.toNat) = fT env) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
        (Arg.var cfg.stPtr, Arg.var ew32, Arg.var v, ())
        (fun r =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
              args := (Arg.var r.fst, Arg.imm 4294967295, ()) }
          fun p => Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 4294967295, ()))
            (Expr.group
              (fun _Js => Blocks.cons (ts := [i32, i32]) (fun q =>
                Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
                  (Arg.var cfg.stPtr, Arg.imm 22, Arg.imm 1, Arg.var q.fst, Arg.var q.snd.fst,
                    Arg.imm 0, ())
                  (fun r2 => Expr.ret (Arg.var r2.fst, ()))) Blocks.nil)
              (fun Js =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                    args := (Arg.var x, Arg.var r.fst, ()) }
                fun q => Expr.jnz (Arg.var q.fst)
                  (Expr.jump Js.fst (Arg.var r.fst, Arg.var x, ()))
                  (Expr.jump Js.fst (Arg.var x, Arg.var r.fst, ())))))) m := by
  refine wp_call_of_spec _ _ (hConst (cfg.stPtr, ew32, v, ()) m _ X ?_)
  refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩
  intro rhs s1 m1 hInv1 hExt1 hm1 hres1
  sym =>
    fsteps_nogrp
    · ftactic => exact hBox.hQ rwErr s1 m1 hInv1 hExt1 hm1 (fun h => (h rfl).elim)
    · ftactic =>
        have hne : rhs ≠ rwErr := by assumption
        obtain ⟨_, hrhs_lt, erhs, hgrhs, hevrhs⟩ := hres1 hne
        subst hew_nat
        have hx1 : x.toNat < s1.nn := Nat.lt_of_lt_of_le hx hExt1.nnLe
        have hgx1 : s1.ndMap.get? x.toNat = some (.bv ew32.toNat ex) := by
          rw [(hExt1.ndEq x.toNat hx).2]; exact hgx
        exact eq_swap_emit_wp hRaw hBox hInv1 hExt1 hm1 hx1 hrhs_lt hgx1 hgrhs
          (fun env => by rw [hevrhs env, hev env])

private theorem eq_both_const_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {fT : BVExpr.Assignment → Bool} {R : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {ew : Nat} {ew32 a b : BitVec 32} {ea eb : BVExpr ew} {J1 : Cont []}
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hBox : OptBoolCtx cfg s fT R Q) (hm : (RwMem cfg s ⋆ R) m0)
    (hew64 : ew ≤ 64) (hew_nat : ew32.toNat = ew)
    (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv ew ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv ew eb))
    (hSem : ∀ env, (ea.eval env == eb.eval env) = fT env)
    (hJ1 : ∀ u m', m' = m0 → J1 u m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) (bs := [Ty.bool]) "rw_is_const"
        (Arg.var cfg.stPtr, Arg.var a, Arg.var ew32, ()) fun p35 =>
        Expr.jnz (Arg.var p35.fst)
          (Expr.call (as := [i64, i32, i32]) (bs := [Ty.bool]) "rw_is_const"
            (Arg.var cfg.stPtr, Arg.var b, Arg.var ew32, ()) fun p36 =>
            Expr.jnz (Arg.var p36.fst)
              (Expr.group
                (fun _Js =>
                  Blocks.cons (ts := [i32])
                    (fun p37 =>
                      Expr.call (as := [i64, i32]) (bs := [i32]) "rw_emit_bconst"
                        (Arg.var cfg.stPtr, Arg.var p37.fst, ())
                        fun r => Expr.ret (Arg.var r.fst, ()))
                    Blocks.nil)
                fun Js =>
                  Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var a, ()) }
                  fun pa0 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var pa0.fst, Arg.imm 8, ()) }
                    fun pa1 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var cfg.ok1Ptr, Arg.var pa1.fst, ()) }
                      fun pa2 =>
                        Expr.load i64 (Arg.var pa2.fst) fun lda =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.and i64,
                              args := (Arg.var lda, Arg.var (mask64 ew), ()) }
                          fun va =>
                            Expr.let_
                              { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var b, ()) }
                            fun pb0 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var pb0.fst, Arg.imm 8, ()) }
                              fun pb1 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var cfg.ok1Ptr, Arg.var pb1.fst, ()) }
                                fun pb2 =>
                                  Expr.load i64 (Arg.var pb2.fst) fun ldb =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.and i64,
                                        args := (Arg.var ldb, Arg.var (mask64 ew), ()) }
                                    fun vb =>
                                      Expr.let_
                                        { sig := [i64, i64],
                                          code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                          args := (Arg.var va.fst, Arg.var vb.fst, ()) }
                                      fun q =>
                                        Expr.jnz (Arg.var q.fst)
                                          (Expr.jump Js.fst (Arg.imm 1, ()))
                                          (Expr.jump Js.fst (Arg.imm 0, ())))
              (Expr.jump J1 ()))
          (Expr.jump J1 ())) m0 := by
  have hndCapLt := hBox.hCfg.ndCapLt; have hnnLe := hBox.hInv.nnLe
  have hok1Len := hBox.hInv.ok1Len
  obtain ⟨_, _, _, _, _, _, _, _, _, hda8, hma8⟩ :=
    rw_idx_arith hndCapLt (by omega : a.toNat < cfg.ndCap)
  obtain ⟨_, _, _, _, _, _, _, _, _, hdb8, hmb8⟩ :=
    rw_idx_arith hndCapLt (by omega : b.toNat < cfg.ndCap)
  have ha_ok1 : a.toNat < s.ok1.length := by rw [hok1Len]; omega
  have hb_ok1 : b.toNat < s.ok1.length := by rw [hok1Len]; omega
  unfold RwMem rwStWords at hm
  refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, a, ew32, ()) m0 _ X ?_)
  refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ha, ?_⟩
  intro ac hac
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hta : ac = true := by assumption
        refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, b, ew32, ()) m0 _ X ?_)
        refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hb, ?_⟩
        intro bc hbc
        sym =>
          fsteps_nogrp
          · ftactic =>
              have htb : bc = true := by assumption
              rw [hew_nat] at hac hbc
              have hcva := outDag_const_val hBox.hInv ha hew64 hga (hac hta).2
              have hcvb := outDag_const_val hBox.hInv hb hew64 hgb (hbc htb).2
              refine wp_join_state (ts := [i32]) (fun v : BitVec 32 => (v, ()))
                (fun v mV => mV = m0 ∧ ∀ env, fT env = ((v &&& 1#32) != 0#32)) ?_ ?_
              · intro _JV v mV ⟨rfl, hev⟩
                exact ret_bconst_wp hBConst hBox hm v hev
              · intro JV hJV
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have heq : (s.ok1[a.toNat]'ha_ok1 &&& mask64 ew) =
                          (s.ok1[b.toNat]'hb_ok1 &&& mask64 ew) := by assumption
                      rw [ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD hb_ok1] at heq
                      exact ⟨rfl, fun env => by
                        rw [← hSem env, hcva env, hcvb env, heq]; simp⟩
                  · ftactic =>
                      have hne : (s.ok1[a.toNat]'ha_ok1 &&& mask64 ew) ≠
                          (s.ok1[b.toNat]'hb_ok1 &&& mask64 ew) := by assumption
                      rw [ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD hb_ok1] at hne
                      refine ⟨rfl, fun env => ?_⟩
                      rw [← hSem env, hcva env, hcvb env]
                      have hne_bv :
                          BitVec.ofNat ew (s.ok1.getD a.toNat 0#64 &&& mask64 ew).toNat ≠
                          BitVec.ofNat ew (s.ok1.getD b.toNat 0#64 &&& mask64 ew).toNat := by
                        intro heq; apply hne; apply BitVec.eq_of_toNat_eq
                        have h1 := congrArg BitVec.toNat heq
                        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                          toNat_and_mask64 hew64, toNat_and_mask64 hew64,
                          Nat.mod_mod, Nat.mod_mod] at h1
                        rw [toNat_and_mask64 hew64, toNat_and_mask64 hew64]; exact h1
                      rw [beq_eq_false_iff_ne.mpr hne_bv]; rfl
          · ftactic => exact rfl
    · ftactic => exact rfl

private theorem eq_add_xor_cancel_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {fT : BVExpr.Assignment → Bool} {R : Mem 64 → Prop} {mA : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {ew : Nat} {a b xa0 xa1 xb0 xb1 : BitVec 32} {ea eb : BVExpr ew} {J3 : Cont []}
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hBox : OptBoolCtx cfg s fT R Q) (hm : (RwMem cfg s ⋆ R) mA)
    (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv ew ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv ew eb))
    (hSem : ∀ env, (ea.eval env == eb.eval env) = fT env)
    (hax : (ndW s.outNd (5 * a.toNat) = opAdd ∧ ndW s.outNd (5 * b.toNat) = opAdd) ∨
           (ndW s.outNd (5 * a.toNat) = opXor ∧ ndW s.outNd (5 * b.toNat) = opXor))
    (hxa0 : xa0.toNat = ndW s.outNd (5 * a.toNat + 2))
    (hxa1 : xa1.toNat = ndW s.outNd (5 * a.toNat + 3))
    (hxb0 : xb0.toNat = ndW s.outNd (5 * b.toNat + 2))
    (hxb1 : xb1.toNat = ndW s.outNd (5 * b.toNat + 3))
    (hJ3 : ∀ u m', m' = mA → J3 u m') :
    wp Γ Q X
      (Expr.group
        (fun _Js2 =>
          Blocks.cons (ts := [i32, i32])
            (fun p31 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                  args := (Arg.var p31.fst, Arg.imm 4294967295, ()) }
              fun p32 =>
                Expr.jnz (Arg.var p32.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                      args := (Arg.var p31.fst, Arg.var p31.snd.fst, ()) }
                  fun p33 =>
                    Expr.jnz (Arg.var p33.fst)
                      (Expr.call (as := [i64, i32]) (bs := [i32]) "rw_emit_bconst"
                        (Arg.var cfg.stPtr, Arg.imm 1, ())
                        fun r => Expr.ret (Arg.var r.fst, ()))
                      (Expr.group
                        (fun _Js =>
                          Blocks.cons (ts := [i32, i32])
                            (fun p34 =>
                              Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32])
                                "rw_emit_raw"
                                (Arg.var cfg.stPtr, Arg.imm 22, Arg.imm 1, Arg.var p34.fst,
                                  Arg.var p34.snd.fst, Arg.imm 0, ())
                                fun r => Expr.ret (Arg.var r.fst, ()))
                            Blocks.nil)
                        fun Js =>
                          Expr.let_
                            { sig := [i32, i32],
                              code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                              args := (Arg.var p31.fst, Arg.var p31.snd.fst, ()) }
                          fun q =>
                            Expr.jnz (Arg.var q.fst)
                              (Expr.jump Js.fst (Arg.var p31.snd.fst, Arg.var p31.fst, ()))
                              (Expr.jump Js.fst (Arg.var p31.fst, Arg.var p31.snd.fst, ()))))
                  (Expr.jump J3 ()))
            Blocks.nil)
        fun Js =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
              args := (Arg.var xa0, Arg.var xb0, ()) }
          fun q0 =>
            Expr.jnz (Arg.var q0.fst)
              (Expr.jump Js.fst (Arg.var xa1, Arg.var xb1, ()))
              (Expr.group
                (fun _Js2 =>
                  Blocks.cons (ts := [i32, i32])
                    (fun q => Expr.jump Js.fst (Arg.var q.fst, Arg.var q.snd.fst, ()))
                    Blocks.nil)
                fun Js1 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                      args := (Arg.var xa0, Arg.var xb1, ()) }
                  fun q1 =>
                    Expr.jnz (Arg.var q1.fst)
                      (Expr.jump Js1.fst (Arg.var xa1, Arg.var xb0, ()))
                      (Expr.group
                        (fun _Js2 =>
                          Blocks.cons (ts := [i32, i32])
                            (fun q =>
                              Expr.jump Js1.fst (Arg.var q.fst, Arg.var q.snd.fst, ()))
                            Blocks.nil)
                        fun Js2 =>
                          Expr.let_
                            { sig := [i32, i32],
                              code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                              args := (Arg.var xa1, Arg.var xb0, ()) }
                          fun q2 =>
                            Expr.jnz (Arg.var q2.fst)
                              (Expr.jump Js2.fst (Arg.var xa0, Arg.var xb1, ()))
                              (Expr.group
                                (fun _Js2 =>
                                  Blocks.cons (ts := [i32, i32])
                                    (fun q =>
                                      Expr.jump Js2.fst
                                        (Arg.var q.fst, Arg.var q.snd.fst, ()))
                                    Blocks.nil)
                                fun Js3 =>
                                  Expr.let_
                                    { sig := [i32, i32],
                                      code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                      args := (Arg.var xa1, Arg.var xb1, ()) }
                                  fun q3 =>
                                    Expr.jnz (Arg.var q3.fst)
                                      (Expr.jump Js3.fst (Arg.var xa0, Arg.var xb0, ()))
                                      (Expr.jump Js3.fst
                                        (Arg.imm 4294967295, Arg.imm 4294967295, ())))))) mA := by
  let AxP : BitVec 32 × BitVec 32 → Mem 64 → Prop := fun p mX =>
    mX = mA ∧ (p.1 ≠ rwErr →
      (ndW s.outNd (5 * a.toNat + 2) = ndW s.outNd (5 * b.toNat + 2) ∧
        p.1.toNat = ndW s.outNd (5 * a.toNat + 3) ∧
        p.2.toNat = ndW s.outNd (5 * b.toNat + 3)) ∨
      (ndW s.outNd (5 * a.toNat + 2) = ndW s.outNd (5 * b.toNat + 3) ∧
        p.1.toNat = ndW s.outNd (5 * a.toNat + 3) ∧
        p.2.toNat = ndW s.outNd (5 * b.toNat + 2)) ∨
      (ndW s.outNd (5 * a.toNat + 3) = ndW s.outNd (5 * b.toNat + 2) ∧
        p.1.toNat = ndW s.outNd (5 * a.toNat + 2) ∧
        p.2.toNat = ndW s.outNd (5 * b.toNat + 3)) ∨
      (ndW s.outNd (5 * a.toNat + 3) = ndW s.outNd (5 * b.toNat + 3) ∧
        p.1.toNat = ndW s.outNd (5 * a.toNat + 2) ∧
        p.2.toNat = ndW s.outNd (5 * b.toNat + 2)))
  refine wp_join_state (ts := [i32, i32])
    (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ())) AxP ?_ ?_
  · intro _JX ⟨x, y⟩ mX hX
    obtain ⟨rfl, hxy_ok⟩ := hX
    dsimp only at hxy_ok ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hne : x ≠ rwErr := by assumption
          obtain ⟨_, _, ex, ey, hgx, hgy, hevxy⟩ :=
            opt_eq_add_xor_cancel hBox.hInv ha hb hga hgb hax (hxy_ok hne)
          have hxy : x = y := by assumption
          subst hxy; rw [hgx] at hgy; cases hgy
          exact ret_bconst_wp hBConst hBox hm 1#32 (fun env => by
            rw [← hSem env, ← hevxy env]; simp)
      · ftactic =>
          have hne : x ≠ rwErr := by assumption
          obtain ⟨hx_nn, hy_nn, ex, ey, hgx, hgy, hevxy⟩ :=
            opt_eq_add_xor_cancel hBox.hInv ha hb hga hgb hax (hxy_ok hne)
          exact eq_swap_emit_wp hRaw hBox hBox.hInv (OutDagExt.refl s) hm
            hx_nn hy_nn hgx hgy (fun env => by rw [hevxy env, hSem env])
      · ftactic => exact rfl
  · intro JX hJX
    sym =>
      fsteps_nogrp
      · ftactic =>
          have h : xa0 = xb0 := by assumption
          exact hJX (xa1, xb1) mA
            ⟨rfl, fun _ => .inl ⟨by rw [← hxa0, ← hxb0, h], hxa1, hxb1⟩⟩
      · ftactic =>
          refine wp_join_state (ts := [i32, i32])
            (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ())) AxP
            (by intro _ p m' h; exact hJX p m' h) ?_
          intro JX1 hJX1
          sym =>
            fsteps_nogrp
            · ftactic =>
                have h : xa0 = xb1 := by assumption
                exact hJX1 (xa1, xb0) mA
                  ⟨rfl, fun _ => .inr (.inl ⟨by rw [← hxa0, ← hxb1, h], hxa1, hxb0⟩)⟩
            · ftactic =>
                refine wp_join_state (ts := [i32, i32])
                  (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ())) AxP
                  (by intro _ p m' h; exact hJX1 p m' h) ?_
                intro JX2 hJX2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have h : xa1 = xb0 := by assumption
                      exact hJX2 (xa0, xb1) mA ⟨rfl, fun _ =>
                        .inr (.inr (.inl ⟨by rw [← hxa1, ← hxb0, h], hxa0, hxb1⟩))⟩
                  · ftactic =>
                      refine wp_join_state (ts := [i32, i32])
                        (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ())) AxP
                        (by intro _ p m' h; exact hJX2 p m' h) ?_
                      intro JX3 hJX3
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have h : xa1 = xb1 := by assumption
                            exact hJX3 (xa0, xb0) mA ⟨rfl, fun _ =>
                              .inr (.inr (.inr ⟨by rw [← hxa1, ← hxb1, h], hxa0, hxb0⟩))⟩
                        · ftactic =>
                            exact hJX3 (rwErr, rwErr) mA ⟨rfl, fun h => (h rfl).elim⟩

private theorem eq_mul_odd_cancel_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {fT : BVExpr.Assignment → Bool} {R : Mem 64 → Prop} {m4 : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {ew : Nat} {ew32 a b ma0 ma1 mb0 mb1 : BitVec 32} {ea eb : BVExpr ew} {JF' : Cont []}
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hBox : OptBoolCtx cfg s fT R Q) (hm : (RwMem cfg s ⋆ R) m4)
    (hew64 : ew ≤ 64) (hew_nat : ew32.toNat = ew)
    (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv ew ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv ew eb))
    (hSem : ∀ env, (ea.eval env == eb.eval env) = fT env)
    (hma : ndW s.outNd (5 * a.toNat) = opMul)
    (hmb : ndW s.outNd (5 * b.toNat) = opMul)
    (hma0 : ma0.toNat = ndW s.outNd (5 * a.toNat + 2))
    (hma1 : ma1.toNat = ndW s.outNd (5 * a.toNat + 3))
    (hmb0 : mb0.toNat = ndW s.outNd (5 * b.toNat + 2))
    (hmb1 : mb1.toNat = ndW s.outNd (5 * b.toNat + 3))
    (hma0_nn : ma0.toNat < s.nn) (hma1_nn : ma1.toNat < s.nn)
    (hJF' : ∀ u m', m' = m4 → JF' u m') :
    wp Γ Q X
      (Expr.group
        (fun _Js2 =>
          Blocks.cons (ts := [i32, i32, i32])
            (fun p42 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                  args := (Arg.var p42.fst, Arg.imm 4294967295, ()) }
              fun p43 =>
                Expr.jnz (Arg.var p43.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p42.fst, ()) }
                  fun p44 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p44.fst, Arg.imm 8, ()) }
                    fun p45 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var cfg.ok1Ptr, Arg.var p45.fst, ()) }
                      fun p46 =>
                        Expr.load i64 (Arg.var p46.fst) fun ld =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.and i64,
                              args := (Arg.var ld, Arg.var (mask64 ew), ()) }
                          fun p47 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.and i64,
                                args := (Arg.var p47.fst, Arg.imm 1, ()) }
                            fun p48 =>
                              Expr.let_
                                { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                  args := (Arg.var p48.fst, Arg.imm 1, ()) }
                              fun p49 =>
                                Expr.jnz (Arg.var p49.fst)
                                  (Expr.let_
                                    { sig := [i32, i32],
                                      code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                      args := (Arg.var p42.snd.fst, Arg.var p42.snd.snd.fst, ()) }
                                  fun p50 =>
                                    Expr.jnz (Arg.var p50.fst)
                                      (Expr.call (as := [i64, i32]) (bs := [i32])
                                        "rw_emit_bconst"
                                        (Arg.var cfg.stPtr, Arg.imm 1, ())
                                        fun r => Expr.ret (Arg.var r.fst, ()))
                                      (Expr.group
                                        (fun _Js =>
                                          Blocks.cons (ts := [i32, i32])
                                            (fun p51 =>
                                              Expr.call
                                                (as := [i64, i32, i32, i32, i32, i32])
                                                (bs := [i32]) "rw_emit_raw"
                                                (Arg.var cfg.stPtr, Arg.imm 22, Arg.imm 1,
                                                  Arg.var p51.fst, Arg.var p51.snd.fst,
                                                  Arg.imm 0, ())
                                                fun r => Expr.ret (Arg.var r.fst, ()))
                                            Blocks.nil)
                                        fun Js =>
                                          Expr.let_
                                            { sig := [i32, i32],
                                              code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                                              args :=
                                                (Arg.var p42.snd.fst, Arg.var p42.snd.snd.fst, ()) }
                                          fun q =>
                                            Expr.jnz (Arg.var q.fst)
                                              (Expr.jump Js.fst
                                                (Arg.var p42.snd.snd.fst, Arg.var p42.snd.fst, ()))
                                              (Expr.jump Js.fst
                                                (Arg.var p42.snd.fst, Arg.var p42.snd.snd.fst,
                                                  ()))))
                                  (Expr.jump JF' ()))
                  (Expr.jump JF' ()))
            Blocks.nil)
        fun JM =>
          Expr.group
            (fun _Js2 =>
              Blocks.cons (ts := [])
                (fun _p42 =>
                  Expr.group
                    (fun _Js3 =>
                      Blocks.cons (ts := [i32, i32, i32])
                        (fun p =>
                          Expr.jump JM.fst
                            (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ()))
                        Blocks.nil)
                    fun JM1 =>
                      Expr.group
                        (fun _Js3 =>
                          Blocks.cons (ts := [])
                            (fun _p43 =>
                              Expr.group
                                (fun _Js4 =>
                                  Blocks.cons (ts := [i32, i32, i32])
                                    (fun p =>
                                      Expr.jump JM1.fst
                                        (Arg.var p.fst, Arg.var p.snd.fst,
                                          Arg.var p.snd.snd.fst, ()))
                                    Blocks.nil)
                                fun JM2 =>
                                  Expr.group
                                    (fun _Js4 =>
                                      Blocks.cons (ts := [])
                                        (fun _p44 =>
                                          Expr.group
                                            (fun _Js5 =>
                                              Blocks.cons (ts := [i32, i32, i32])
                                                (fun p =>
                                                  Expr.jump JM2.fst
                                                    (Arg.var p.fst, Arg.var p.snd.fst,
                                                      Arg.var p.snd.snd.fst, ()))
                                                Blocks.nil)
                                            fun JM3 =>
                                              Expr.let_
                                                { sig := [i32, i32],
                                                  code :=
                                                    OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                                  args := (Arg.var ma1, Arg.var mb1, ()) }
                                              fun q4 =>
                                                Expr.jnz (Arg.var q4.fst)
                                                  (Expr.call (as := [i64, i32, i32])
                                                    (bs := [Ty.bool]) "rw_is_const"
                                                    (Arg.var cfg.stPtr, Arg.var ma1,
                                                      Arg.var ew32, ())
                                                    fun p =>
                                                      Expr.jnz (Arg.var p.fst)
                                                        (Expr.jump JM3.fst
                                                          (Arg.var ma1, Arg.var ma0,
                                                            Arg.var mb0, ()))
                                                        (Expr.jump JM3.fst
                                                          (Arg.imm 4294967295, Arg.imm 4294967295,
                                                            Arg.imm 4294967295, ())))
                                                  (Expr.jump JM3.fst
                                                    (Arg.imm 4294967295, Arg.imm 4294967295,
                                                      Arg.imm 4294967295, ())))
                                        Blocks.nil)
                                    fun JE3 =>
                                      Expr.let_
                                        { sig := [i32, i32],
                                          code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                          args := (Arg.var ma1, Arg.var mb0, ()) }
                                      fun q3 =>
                                        Expr.jnz (Arg.var q3.fst)
                                          (Expr.call (as := [i64, i32, i32])
                                            (bs := [Ty.bool]) "rw_is_const"
                                            (Arg.var cfg.stPtr, Arg.var ma1, Arg.var ew32, ())
                                            fun p =>
                                              Expr.jnz (Arg.var p.fst)
                                                (Expr.jump JM2.fst
                                                  (Arg.var ma1, Arg.var ma0, Arg.var mb1, ()))
                                                (Expr.jump JE3.fst ()))
                                          (Expr.jump JE3.fst ()))
                            Blocks.nil)
                        fun JE2 =>
                          Expr.let_
                            { sig := [i32, i32],
                              code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                              args := (Arg.var ma0, Arg.var mb1, ()) }
                          fun q2 =>
                            Expr.jnz (Arg.var q2.fst)
                              (Expr.call (as := [i64, i32, i32])
                                (bs := [Ty.bool]) "rw_is_const"
                                (Arg.var cfg.stPtr, Arg.var ma0, Arg.var ew32, ())
                                fun p =>
                                  Expr.jnz (Arg.var p.fst)
                                    (Expr.jump JM1.fst
                                      (Arg.var ma0, Arg.var ma1, Arg.var mb0, ()))
                                    (Expr.jump JE2.fst ()))
                              (Expr.jump JE2.fst ()))
                Blocks.nil)
            fun JE1 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                  args := (Arg.var ma0, Arg.var mb0, ()) }
              fun q1 =>
                Expr.jnz (Arg.var q1.fst)
                  (Expr.call (as := [i64, i32, i32]) (bs := [Ty.bool]) "rw_is_const"
                    (Arg.var cfg.stPtr, Arg.var ma0, Arg.var ew32, ())
                    fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.jump JM.fst (Arg.var ma0, Arg.var ma1, Arg.var mb1, ()))
                        (Expr.jump JE1.fst ()))
                  (Expr.jump JE1.fst ())) m4 := by
  have hndCapLt := hBox.hCfg.ndCapLt; have hnnLe := hBox.hInv.nnLe
  have hok1Len := hBox.hInv.ok1Len
  unfold RwMem rwStWords at hm
  let MulP : BitVec 32 × BitVec 32 × BitVec 32 → Mem 64 → Prop :=
    fun p mM => mM = m4 ∧ (p.1 ≠ rwErr → p.1.toNat < s.nn ∧
      ((s.ok0.getD p.1.toNat 0#64 ||| s.ok1.getD p.1.toNat 0#64) &&&
        mask64 ew) = mask64 ew ∧
      ((p.1.toNat = ndW s.outNd (5 * a.toNat + 2) ∧
        p.1.toNat = ndW s.outNd (5 * b.toNat + 2) ∧
        p.2.1.toNat = ndW s.outNd (5 * a.toNat + 3) ∧
        p.2.2.toNat = ndW s.outNd (5 * b.toNat + 3)) ∨
       (p.1.toNat = ndW s.outNd (5 * a.toNat + 2) ∧
        p.1.toNat = ndW s.outNd (5 * b.toNat + 3) ∧
        p.2.1.toNat = ndW s.outNd (5 * a.toNat + 3) ∧
        p.2.2.toNat = ndW s.outNd (5 * b.toNat + 2)) ∨
       (p.1.toNat = ndW s.outNd (5 * a.toNat + 3) ∧
        p.1.toNat = ndW s.outNd (5 * b.toNat + 2) ∧
        p.2.1.toNat = ndW s.outNd (5 * a.toNat + 2) ∧
        p.2.2.toNat = ndW s.outNd (5 * b.toNat + 3)) ∨
       (p.1.toNat = ndW s.outNd (5 * a.toNat + 3) ∧
        p.1.toNat = ndW s.outNd (5 * b.toNat + 3) ∧
        p.2.1.toNat = ndW s.outNd (5 * a.toNat + 2) ∧
        p.2.2.toNat = ndW s.outNd (5 * b.toNat + 2))))
  refine wp_join_state (ts := [i32, i32, i32])
    (fun p : BitVec 32 × BitVec 32 × BitVec 32 => (p.1, p.2.1, p.2.2, ())) MulP ?_ ?_
  · intro _JM ⟨cm, x, y⟩ mM hM
    obtain ⟨rfl, hcm_ok⟩ := hM
    dsimp only at hcm_ok ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hne : cm ≠ rwErr := by assumption
          obtain ⟨hcm_nn, hfull_cm, hmatch⟩ := hcm_ok hne
          obtain ⟨_, _, _, _, _, _, _, _, _, hdcm8, hmcm8⟩ :=
            rw_idx_arith hndCapLt (by omega : cm.toNat < cfg.ndCap)
          have hcm_ok1 : cm.toNat < s.ok1.length := by rw [hok1Len]; omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hodd : ((s.ok1.getD cm.toNat 0#64 &&& mask64 ew) &&& 1#64) = 1#64 := by
                  have h : ((s.ok1[cm.toNat]'hcm_ok1 &&& mask64 ew) &&& 1#64) = 1#64 :=
                    by assumption
                  simpa [ok_getElem_eq_getD hcm_ok1] using h
                obtain ⟨_, _, ex, ey, hgx, hgy, hevxy⟩ :=
                  opt_eq_mul_odd_cancel hBox.hInv hew64 ha hb hga hgb hma hmb
                    hmatch hfull_cm hodd
                have hxy : x = y := by assumption
                subst hxy; rw [hgx] at hgy; cases hgy
                exact ret_bconst_wp hBConst hBox hm 1#32 (fun env => by
                  rw [← hSem env, ← hevxy env]; simp)
            · ftactic =>
                have hodd : ((s.ok1.getD cm.toNat 0#64 &&& mask64 ew) &&& 1#64) = 1#64 := by
                  have h : ((s.ok1[cm.toNat]'hcm_ok1 &&& mask64 ew) &&& 1#64) = 1#64 :=
                    by assumption
                  simpa [ok_getElem_eq_getD hcm_ok1] using h
                obtain ⟨hx_nn, hy_nn, ex, ey, hgx, hgy, hevxy⟩ :=
                  opt_eq_mul_odd_cancel hBox.hInv hew64 ha hb hga hgb hma hmb
                    hmatch hfull_cm hodd
                exact eq_swap_emit_wp hRaw hBox hBox.hInv (OutDagExt.refl s) hm
                  hx_nn hy_nn hgx hgy (fun env => by rw [hevxy env, hSem env])
            · ftactic => exact rfl
      · ftactic => exact rfl
  · intro JM hJM
    refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mE1 => mE1 = m4) ?_ ?_
    · intro _JE1 _ mE1 rfl
      refine wp_join_state (ts := [i32, i32, i32])
        (fun p : BitVec 32 × BitVec 32 × BitVec 32 => (p.1, p.2.1, p.2.2, ())) MulP
        (by intro _ p m' h; exact hJM p m' h) ?_
      intro JM1 hJM1
      refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mE2 => mE2 = mE1) ?_ ?_
      · intro _JE2 _ mE2 rfl
        refine wp_join_state (ts := [i32, i32, i32])
          (fun p : BitVec 32 × BitVec 32 × BitVec 32 => (p.1, p.2.1, p.2.2, ())) MulP
          (by intro _ p m' h; exact hJM1 p m' h) ?_
        intro JM2 hJM2
        refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mE3 => mE3 = mE2) ?_ ?_
        · intro _JE3 _ mE3 rfl
          refine wp_join_state (ts := [i32, i32, i32])
            (fun p : BitVec 32 × BitVec 32 × BitVec 32 => (p.1, p.2.1, p.2.2, ())) MulP
            (by intro _ p m' h; exact hJM2 p m' h) ?_
          intro JM3 hJM3
          sym =>
            fsteps_nogrp
            · ftactic =>
                have heq4 : ma1 = mb1 := by assumption
                refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, ma1, ew32, ()) mE3 _ X ?_)
                refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hma1_nn, ?_⟩
                intro isc4 hisc4
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have ht4 : isc4 = true := by assumption
                      rw [hew_nat] at hisc4
                      exact hJM3 (ma1, ma0, mb0) mE3 ⟨rfl, fun _ =>
                        ⟨hma1_nn, (hisc4 ht4).2,
                          .inr (.inr (.inr ⟨hma1, by rw [heq4, hmb1], hma0, hmb0⟩))⟩⟩
                  · ftactic =>
                      exact hJM3 (rwErr, rwErr, rwErr) mE3 ⟨rfl, fun h => (h rfl).elim⟩
            · ftactic =>
                exact hJM3 (rwErr, rwErr, rwErr) mE3 ⟨rfl, fun h => (h rfl).elim⟩
        · intro JE3 hJE3
          sym =>
            fsteps_nogrp
            · ftactic =>
                have heq3 : ma1 = mb0 := by assumption
                refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, ma1, ew32, ()) mE2 _ X ?_)
                refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hma1_nn, ?_⟩
                intro isc3 hisc3
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have ht3 : isc3 = true := by assumption
                      rw [hew_nat] at hisc3
                      exact hJM2 (ma1, ma0, mb1) mE2 ⟨rfl, fun _ =>
                        ⟨hma1_nn, (hisc3 ht3).2,
                          .inr (.inr (.inl ⟨hma1, by rw [heq3, hmb0], hma0, hmb1⟩))⟩⟩
                  · ftactic => exact hJE3 () mE2 rfl
            · ftactic => exact hJE3 () mE2 rfl
      · intro JE2 hJE2
        sym =>
          fsteps_nogrp
          · ftactic =>
              have heq2 : ma0 = mb1 := by assumption
              refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, ma0, ew32, ()) mE1 _ X ?_)
              refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hma0_nn, ?_⟩
              intro isc2 hisc2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have ht2 : isc2 = true := by assumption
                    rw [hew_nat] at hisc2
                    exact hJM1 (ma0, ma1, mb0) mE1 ⟨rfl, fun _ =>
                      ⟨hma0_nn, (hisc2 ht2).2,
                        .inr (.inl ⟨hma0, by rw [heq2, hmb1], hma1, hmb0⟩)⟩⟩
                · ftactic => exact hJE2 () mE1 rfl
          · ftactic => exact hJE2 () mE1 rfl
    · intro JE1 hJE1
      sym =>
        fsteps_nogrp
        · ftactic =>
            have heq1 : ma0 = mb0 := by assumption
            refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, ma0, ew32, ()) m4 _ X ?_)
            refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hma0_nn, ?_⟩
            intro isc1 hisc1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have ht1 : isc1 = true := by assumption
                  rw [hew_nat] at hisc1
                  exact hJM (ma0, ma1, mb1) m4 ⟨rfl, fun _ =>
                    ⟨hma0_nn, (hisc1 ht1).2,
                      .inl ⟨hma0, by rw [heq1, hmb0], hma1, hmb1⟩⟩⟩
              · ftactic => exact hJE1 () m4 rfl
        · ftactic => exact hJE1 () m4 rfl

/-! ## 3. WP Proof for `rw_opt_eq` -/

set_option maxHeartbeats 1600000 in
public theorem rw_opt_eq_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hModInv : Γ.Has "rw_mod_inv64" rwModInv64Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwOptEqSpec xs m Q X → Func.wp Γ rw_opt_eq_body xs m Q X := by
  rintro ⟨stPtr, a0, b0, ⟨⟩⟩ mem Q X
    ⟨cfg, s, ew, ea0, eb0, R, rfl, hCfg, hInv, hm, ha0, hb0, hga0, hgb0, hQ⟩
  unfold Func.wp rw_opt_eq_body
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen; have hok0Len := hInv.ok0Len; have hok1Len := hInv.ok1Len
  let fT : BVExpr.Assignment → Bool := fun env => ea0.eval env == eb0.eval env
  have hBox : OptBoolCtx cfg s fT R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  unfold RwMem rwStWords at hm
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p m0 => m0 = mem ∧ p.1.toNat < s.nn ∧ p.2.toNat < s.nn ∧
      ∃ ea eb : BVExpr ew,
        s.ndMap.get? p.1.toNat = some (.bv ew ea) ∧ s.ndMap.get? p.2.toNat = some (.bv ew eb) ∧
        ∀ env, (ea.eval env == eb.eval env) = fT env) ?_ ?_
  · intro _J0 ⟨a, b⟩ m0 ⟨rfl, ha, hb, ea, eb, hga, hgb, hSem⟩
    dsimp only at ha hb ea eb hga hgb hSem ⊢
    obtain ⟨_, hda0, hma0, hda1, hma1, hda2, hma2, hda3, hma3, hda8, hma8⟩ :=
      rw_idx_arith hndCapLt (by omega : a.toNat < cfg.ndCap)
    obtain ⟨_, hdb0, hmb0, _, _, hdb2, hmb2, hdb3, hmb3, hdb8, hmb8⟩ :=
      rw_idx_arith hndCapLt (by omega : b.toNat < cfg.ndCap)
    have ha_ok0 : a.toNat < s.ok0.length := by rw [hok0Len]; omega
    have ha_ok1 : a.toNat < s.ok1.length := by rw [hok1Len]; omega
    have hb_ok0 : b.toNat < s.ok0.length := by rw [hok0Len]; omega
    have hb_ok1 : b.toNat < s.ok1.length := by rw [hok1Len]; omega
    have hwa := (outDag_bv_info hBox.hInv ha hga).2.1
    sym =>
      fsteps_nogrp
      · ftactic =>
          subst ‹a = b›; rw [hga] at hgb; cases hgb
          exact ret_bconst_wp hBConst hBox hm 1#32 (fun env => by rw [← hSem env]; simp)
      · ftactic =>
          generalize hew_eq :
            s.outNd[((BitVec.setWidth 64 a * 5#64 + 1#64) * 4#64).toNat / 4]'(by
              rw [hda1]; omega) = ew32
          have hew_nat : ew32.toNat = ew := by
            rw [← hew_eq, ← hwa, ndW_of_getElem (by omega)]; simp only [hda1]
          clear hew_eq hda1 hma1
          refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m1 => m1 = m0) ?_ ?_
          · intro _J1 _ m1 rfl
            refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m2 => m2 = m1) ?_ ?_
            · intro _J2 _ m2 rfl
              refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m3 => m3 = m2) ?_ ?_
              · intro _J3 _ m3 rfl
                refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mF => mF = m3) ?_ ?_
                · intro _JF _ mF rfl
                  exact ret_eq_raw_wp hRaw hBox hBox.hInv (OutDagExt.refl s) hm ha hb hga hgb hSem
                · intro JF hJF
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hew64 : ew ≤ 64 := by rw [← hew_nat]; bv_omega
                        refine wp_call_of_spec _ _ (hMask (ew32, ()) m3 _ X ?_)
                        dsimp only [rwMask64Spec]; rw [hew_nat]
                        let m := mask64 ew
                        refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, a, ew32, ()) m3 _ X ?_)
                        refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ha, ?_⟩
                        intro ac hac
                        refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, b, ew32, ()) m3 _ X ?_)
                        refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hb, ?_⟩
                        intro bc hbc
                        refine wp_join_state (ts := []) (fun _ : Unit => ())
                          (fun _ m4 => m4 = m3) ?_ ?_
                        · intro _J4 _ m4 rfl
                          refine wp_join_state (ts := []) (fun _ : Unit => ())
                            (fun _ m4' => m4' = m4)
                            (by intro _ _ m4' rfl; exact hJF () m4' rfl) ?_
                          intro JF' hJF'
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hma : ndW s.outNd (5 * a.toNat) = opMul :=
                                  ndW_idx0_eq_of_eq hndCapLt a (by omega) hndLen 7#32
                                    (by assumption)
                                have hmb : ndW s.outNd (5 * b.toNat) = opMul :=
                                  ndW_idx0_eq_of_eq hndCapLt b (by omega) hndLen 7#32
                                    (by assumption)
                                obtain ⟨ha0lt, ha1lt, _, _, _, _, _, _, _, _, _⟩ :=
                                  outDag_inv_bin hBox.hInv ha hga hma (by decide) (by decide)
                                generalize ha0_eq :
                                  s.outNd[((BitVec.setWidth 64 a * 5#64 + 2#64) * 4#64).toNat /
                                    4]'(by rw [hda2]; omega) = ma0
                                generalize ha1_eq :
                                  s.outNd[((BitVec.setWidth 64 a * 5#64 + 3#64) * 4#64).toNat /
                                    4]'(by rw [hda3]; omega) = ma1
                                generalize hb0_eq :
                                  s.outNd[((BitVec.setWidth 64 b * 5#64 + 2#64) * 4#64).toNat /
                                    4]'(by rw [hdb2]; omega) = mb0
                                generalize hb1_eq :
                                  s.outNd[((BitVec.setWidth 64 b * 5#64 + 3#64) * 4#64).toNat /
                                    4]'(by rw [hdb3]; omega) = mb1
                                have hma0 : ma0.toNat = ndW s.outNd (5 * a.toNat + 2) := by
                                  rw [← ha0_eq, ndW_of_getElem (by omega)]; simp only [hda2]
                                have hma1 : ma1.toNat = ndW s.outNd (5 * a.toNat + 3) := by
                                  rw [← ha1_eq, ndW_of_getElem (by omega)]; simp only [hda3]
                                have hmb0 : mb0.toNat = ndW s.outNd (5 * b.toNat + 2) := by
                                  rw [← hb0_eq, ndW_of_getElem (by omega)]; simp only [hdb2]
                                have hmb1 : mb1.toNat = ndW s.outNd (5 * b.toNat + 3) := by
                                  rw [← hb1_eq, ndW_of_getElem (by omega)]; simp only [hdb3]
                                exact eq_mul_odd_cancel_wp hIsC hBConst hRaw hBox hm hew64 hew_nat
                                  ha hb hga hgb hSem hma hmb hma0 hma1 hmb0 hmb1
                                  (by rw [hma0]; omega) (by rw [hma1]; omega)
                                  (fun _ m' h => hJF' () m' h)
                            · ftactic => exact hJF' () m4 rfl
                            · ftactic => exact hJF' () m4 rfl
                        · intro J4 hJ4
                          -- `if (ac != bc)` linear / odd-mul-inv cancellation
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hne_ab : ac ≠ bc := by
                                  have hc : ¬BitVec.ofNat 32 ac.toNat = BitVec.ofNat 32 bc.toNat :=
                                    by assumption
                                  exact fun h => hc (by rw [h])
                                refine wp_join_state (ts := [i32])
                                  (fun lhs : BitVec 32 => (lhs, ()))
                                  (fun lhs mL => mL = m3 ∧ lhs = if ac then b else a) ?_ ?_
                                · intro _JL lhs mL ⟨rfl, hlhs⟩
                                  refine wp_join_state (ts := [i32])
                                    (fun rhsC : BitVec 32 => (rhsC, ()))
                                    (fun rhsC mR => mR = mL ∧ rhsC = if ac then a else b) ?_ ?_
                                  · intro _JR rhsC mR ⟨rfl, hrhsC⟩
                                    have hlhs_nn : lhs.toNat < s.nn := by
                                      rw [hlhs]; cases ac <;> assumption
                                    have hrhsC_nn : rhsC.toNat < s.nn := by
                                      rw [hrhsC]; cases ac <;> assumption
                                    rw [hew_nat] at hac hbc
                                    obtain ⟨elhs, hglhs, hevlhs⟩ :=
                                      opt_eq_lhs_rhs_sem hBox.hInv hew64 ha hb hga hgb hSem
                                        hac hbc hne_ab hlhs hrhsC
                                    clear hda0 hma0 hda2 hma2 hda3 hma3 hda8 hma8
                                      hdb0 hmb0 hdb2 hmb2 hdb3 hmb3 hdb8 hmb8
                                    obtain ⟨_, hdl0, hml0, _, _, hdl2, hml2, hdl3, hml3, _, _⟩ :=
                                      rw_idx_arith hndCapLt (by omega : lhs.toNat < cfg.ndCap)
                                    obtain ⟨_, _, _, _, _, _, _, _, _, hdr8, hmr8⟩ :=
                                      rw_idx_arith hndCapLt (by omega : rhsC.toNat < cfg.ndCap)
                                    have hrhs_ok1 : rhsC.toNat < s.ok1.length := by
                                      rw [hok1Len]; omega
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        generalize hlop_eq :
                                          s.outNd[(BitVec.setWidth 64 lhs * 5#64 * 4#64).toNat /
                                            4]'(by rw [hdl0]; omega) = lop
                                        have hlop_nat : lop.toNat = ndW s.outNd (5 * lhs.toNat) :=
                                          by
                                            rw [← hlop_eq, ndW_of_getElem (by omega)]
                                            simp only [hdl0]
                                        clear hlop_eq hdl0 hml0
                                        refine wp_join_state (ts := []) (fun _ : Unit => ())
                                          (fun _ mO0 => mO0 = mR)
                                          (by intro _ _ mO0 rfl; exact hJ4 () mO0 rfl) ?_
                                        intro J4' hJ4'
                                        refine wp_join_state (ts := []) (fun _ : Unit => ())
                                          (fun _ mO => mO = mR ∧
                                            (lop.toNat = opAdd ∨ lop.toNat = opXor ∨
                                              lop.toNat = opMul)) ?_ ?_
                                        · intro _JO _ mO ⟨rfl, hlop3⟩
                                          have hlo_b : opAnd ≤ lop.toNat := by
                                            rcases hlop3 with h | h | h <;> rw [h] <;> decide
                                          have hhi_b : lop.toNat ≤ opUmod := by
                                            rcases hlop3 with h | h | h <;> rw [h] <;> decide
                                          obtain ⟨hl0lt, hl1lt, _, _, _, _, _, _, _, _, _⟩ :=
                                            outDag_inv_bin hBox.hInv hlhs_nn hglhs hlop_nat.symm
                                              hlo_b hhi_b
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              generalize hl0_eq :
                                                s.outNd[((BitVec.setWidth 64 lhs * 5#64 + 2#64) *
                                                  4#64).toNat / 4]'(by rw [hdl2]; omega) = l0
                                              generalize hl1_eq :
                                                s.outNd[((BitVec.setWidth 64 lhs * 5#64 + 3#64) *
                                                  4#64).toNat / 4]'(by rw [hdl3]; omega) = l1
                                              have hl0_nat :
                                                  l0.toNat = ndW s.outNd (5 * lhs.toNat + 2) := by
                                                rw [← hl0_eq, ndW_of_getElem (by omega)]
                                                simp only [hdl2]
                                              have hl1_nat :
                                                  l1.toNat = ndW s.outNd (5 * lhs.toNat + 3) := by
                                                rw [← hl1_eq, ndW_of_getElem (by omega)]
                                                simp only [hdl3]
                                              have hl0_nn : l0.toNat < s.nn := by
                                                rw [hl0_nat]; omega
                                              have hl1_nn : l1.toNat < s.nn := by
                                                rw [hl1_nat]; omega
                                              clear hl0_eq hl1_eq hdl2 hml2 hdl3 hml3
                                              refine wp_call_of_spec _ _
                                                (hIsC (cfg.stPtr, l0, ew32, ()) mO _ X ?_)
                                              refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm,
                                                hl0_nn, ?_⟩
                                              intro l0c hl0c
                                              refine wp_call_of_spec _ _
                                                (hIsC (cfg.stPtr, l1, ew32, ()) mO _ X ?_)
                                              refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm,
                                                hl1_nn, ?_⟩
                                              intro l1c hl1c
                                              refine wp_join_state (ts := []) (fun _ : Unit => ())
                                                (fun _ mC0 => mC0 = mO)
                                                (by intro _ _ mC0 rfl; exact hJ4' () mC0 rfl) ?_
                                              intro J4'' hJ4''
                                              refine wp_join_state (ts := []) (fun _ : Unit => ())
                                                (fun _ mC => mC = mO ∧
                                                  (l0c = true ∨ l1c = true)) ?_ ?_
                                              · intro _JC _ mC ⟨rfl, hl01⟩
                                                refine wp_join_state (ts := [i32])
                                                  (fun x : BitVec 32 => (x, ()))
                                                  (fun x mX => mX = mC ∧
                                                    x = if l0c then l1 else l0) ?_ ?_
                                                · intro _JX x mX ⟨rfl, hx_eq⟩
                                                  refine wp_join_state (ts := [i32])
                                                    (fun c1i : BitVec 32 => (c1i, ()))
                                                    (fun c1i mC1 => mC1 = mX ∧
                                                      c1i = if l0c then l0 else l1) ?_ ?_
                                                  · intro _JC1 c1i mC1 ⟨rfl, hc1i⟩
                                                    have hx_nn : x.toNat < s.nn := by
                                                      rw [hx_eq]; cases l0c <;> assumption
                                                    have hc1_nn : c1i.toNat < s.nn := by
                                                      rw [hc1i]; cases l0c <;> assumption
                                                    obtain ⟨_, _, _, _, _, _, _, _, _,
                                                        hdc18, hmc18⟩ :=
                                                      rw_idx_arith hndCapLt
                                                        (by omega : c1i.toNat < cfg.ndCap)
                                                    have hc1_ok1 : c1i.toNat < s.ok1.length := by
                                                      rw [hok1Len]; omega
                                                    rw [hew_nat] at hl0c hl1c
                                                    obtain ⟨ex, hgx, hadd_x, hxor_x, hmul_x⟩ :=
                                                      opt_eq_linear_decomp hBox.hInv hew64
                                                        hlhs_nn hglhs hlop_nat hlop3 hl0_nat
                                                        hl1_nat hl0_nn hl1_nn hl0c hl1c hl01
                                                        hx_eq hc1i
                                                    clear hga0 hgb0 hga hgb ha0 hb0 ha hb hSem
                                                      ha_ok0 ha_ok1 hb_ok0 hb_ok1 hwa
                                                      hac hbc hne_ab hlhs hrhsC hlhs_nn hrhsC_nn
                                                      hglhs hlop_nat hlop3 hlo_b hhi_b
                                                      hl0lt hl1lt hl0_nat hl1_nat hl0_nn hl1_nn
                                                      hl0c hl1c hl01 hx_eq hc1i
                                                      hMask hIsC hBConst hdr8 hmr8
                                                    let c1 := s.ok1[c1i.toNat]'hc1_ok1 &&& m
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          have h6 : lop = 6#32 := by assumption
                                                          exact eq_linear_emit_wp hConst hRaw hBox
                                                            hm hew_nat hx_nn hgx
                                                            (eq_linear_add_ev hew64 hrhs_ok1
                                                              hc1_ok1 hevlhs
                                                              (hadd_x (by rw [h6]; rfl)))
                                                      · ftactic =>
                                                          have h5 : lop = 5#32 := by assumption
                                                          exact eq_linear_emit_wp hConst hRaw hBox
                                                            hm hew_nat hx_nn hgx
                                                            (eq_linear_xor_ev hew64 hrhs_ok1
                                                              hc1_ok1 hevlhs
                                                              (hxor_x (by rw [h5]; rfl)))
                                                      · ftactic =>
                                                          have h7 : lop = 7#32 := by assumption
                                                          have hodd : (c1 &&& 1#64) = 1#64 :=
                                                            by assumption
                                                          refine wp_call_of_spec _ _
                                                            (hModInv (c1, ()) mC1 _ X ?_)
                                                          dsimp only [rwModInv64Spec]
                                                          exact eq_linear_emit_wp hConst hRaw hBox
                                                            hm hew_nat hx_nn hgx
                                                            (eq_linear_mul_ev hew64 hrhs_ok1
                                                              hc1_ok1 hodd hevlhs
                                                              (hmul_x (by rw [h7]; rfl)))
                                                      · ftactic => exact hJ4'' () mC1 rfl
                                                      · ftactic => exact hJ4'' () mC1 rfl
                                                  · intro JC1 hJC1
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          exact ⟨rfl, by simp [‹l0c = true›]⟩
                                                      · ftactic =>
                                                          exact ⟨rfl, by simp [‹l0c = false›]⟩
                                                · intro JX hJX
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        exact ⟨rfl, by simp [‹l0c = true›]⟩
                                                    · ftactic =>
                                                        exact ⟨rfl, by simp [‹l0c = false›]⟩
                                              · intro JC hJC
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact hJC () mO ⟨rfl, .inl ‹l0c = true›⟩
                                                  · ftactic =>
                                                      exact hJC () mO ⟨rfl, .inr ‹l1c = true›⟩
                                                  · ftactic => exact hJ4'' () mO rfl
                                        · intro JO hJO
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have h6 : lop = 6#32 := by assumption
                                                exact hJO () mR ⟨rfl, .inl (by rw [h6]; rfl)⟩
                                            · ftactic =>
                                                have h5 : lop = 5#32 := by assumption
                                                exact hJO () mR
                                                  ⟨rfl, .inr (.inl (by rw [h5]; rfl))⟩
                                            · ftactic =>
                                                have h7 : lop = 7#32 := by assumption
                                                exact hJO () mR
                                                  ⟨rfl, .inr (.inr (by rw [h7]; rfl))⟩
                                            · ftactic => exact hJ4' () mR rfl
                                  · intro JR hJR
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact ⟨rfl, by simp [‹ac = true›]⟩
                                      · ftactic => exact ⟨rfl, by simp [‹ac = false›]⟩
                                · intro JL hJL
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact ⟨rfl, by simp [‹ac = true›]⟩
                                    · ftactic => exact ⟨rfl, by simp [‹ac = false›]⟩
                            · ftactic => exact hJ4 () m3 rfl
                    · ftactic => exact hJF () m3 rfl
              · intro J3 hJ3
                -- ADD/XOR shared-operand cancellation
                refine wp_join_state (ts := []) (fun _ : Unit => ())
                  (fun _ mA => mA = m2 ∧
                    ((ndW s.outNd (5 * a.toNat) = opAdd ∧ ndW s.outNd (5 * b.toNat) = opAdd) ∨
                     (ndW s.outNd (5 * a.toNat) = opXor ∧ ndW s.outNd (5 * b.toNat) = opXor)))
                  ?_ ?_
                · intro _JA _ mA ⟨rfl, hax⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      generalize ha0_eq :
                        s.outNd[((BitVec.setWidth 64 a * 5#64 + 2#64) * 4#64).toNat / 4]'(by
                          rw [hda2]; omega) = xa0
                      generalize ha1_eq :
                        s.outNd[((BitVec.setWidth 64 a * 5#64 + 3#64) * 4#64).toNat / 4]'(by
                          rw [hda3]; omega) = xa1
                      generalize hb0_eq :
                        s.outNd[((BitVec.setWidth 64 b * 5#64 + 2#64) * 4#64).toNat / 4]'(by
                          rw [hdb2]; omega) = xb0
                      generalize hb1_eq :
                        s.outNd[((BitVec.setWidth 64 b * 5#64 + 3#64) * 4#64).toNat / 4]'(by
                          rw [hdb3]; omega) = xb1
                      have hxa0 : xa0.toNat = ndW s.outNd (5 * a.toNat + 2) := by
                        rw [← ha0_eq, ndW_of_getElem (by omega)]; simp only [hda2]
                      have hxa1 : xa1.toNat = ndW s.outNd (5 * a.toNat + 3) := by
                        rw [← ha1_eq, ndW_of_getElem (by omega)]; simp only [hda3]
                      have hxb0 : xb0.toNat = ndW s.outNd (5 * b.toNat + 2) := by
                        rw [← hb0_eq, ndW_of_getElem (by omega)]; simp only [hdb2]
                      have hxb1 : xb1.toNat = ndW s.outNd (5 * b.toNat + 3) := by
                        rw [← hb1_eq, ndW_of_getElem (by omega)]; simp only [hdb3]
                      exact eq_add_xor_cancel_wp hBConst hRaw hBox hm ha hb hga hgb hSem hax
                        hxa0 hxa1 hxb0 hxb1 (fun _ m' h => hJ3 () m' h)
                · intro JA hJA
                  refine wp_join_state (ts := []) (fun _ : Unit => ())
                    (fun _ mA2 => mA2 = m2) ?_ ?_
                  · intro _JA2 _ mA2 rfl
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hJA () mA2 ⟨rfl, .inr
                            ⟨ndW_idx0_eq_of_eq hndCapLt a (by omega) hndLen 5#32 (by assumption),
                             ndW_idx0_eq_of_eq hndCapLt b (by omega) hndLen 5#32 (by assumption)⟩⟩
                      · ftactic => exact hJ3 () mA2 rfl
                      · ftactic => exact hJ3 () mA2 rfl
                  · intro JA2 hJA2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hJA () m2 ⟨rfl, .inl
                            ⟨ndW_idx0_eq_of_eq hndCapLt a (by omega) hndLen 6#32 (by assumption),
                             ndW_idx0_eq_of_eq hndCapLt b (by omega) hndLen 6#32 (by assumption)⟩⟩
                      · ftactic => exact hJA2 () m2 rfl
                      · ftactic => exact hJA2 () m2 rfl
            · intro J2 hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact ret_bconst_wp hBConst hBox hm 1#32
                      (eq_not_same_ev hBox.hInv ha hb hga hgb hSem
                        (ndW_idx0_eq_of_eq hndCapLt a (by omega) hndLen 10#32 (by assumption))
                        (ndW_idx0_eq_of_eq hndCapLt b (by omega) hndLen 10#32 (by assumption))
                        (ndW_idx2_eq_idx2_3c hndCapLt (by omega) (by omega) hndLen (by assumption)))
                · ftactic =>
                    generalize hx_eq :
                      s.outNd[((BitVec.setWidth 64 a * 5#64 + 2#64) * 4#64).toNat / 4]'(by
                        rw [hda2]; omega) = x
                    generalize hy_eq :
                      s.outNd[((BitVec.setWidth 64 b * 5#64 + 2#64) * 4#64).toNat / 4]'(by
                        rw [hdb2]; omega) = y
                    have hx_nat : x.toNat = ndW s.outNd (5 * a.toNat + 2) := by
                      rw [← hx_eq, ndW_of_getElem (by omega)]; simp only [hda2]
                    have hy_nat : y.toNat = ndW s.outNd (5 * b.toNat + 2) := by
                      rw [← hy_eq, ndW_of_getElem (by omega)]; simp only [hdb2]
                    obtain ⟨hx_nn, hy_nn, ex, ey, hgx, hgy, hevxy⟩ :=
                      eq_not_diff_info hBox.hInv ha hb hga hgb hSem
                        (ndW_idx0_eq_of_eq hndCapLt a (by omega) hndLen 10#32 (by assumption))
                        (ndW_idx0_eq_of_eq hndCapLt b (by omega) hndLen 10#32 (by assumption))
                        hx_nat hy_nat
                    exact eq_swap_emit_wp hRaw hBox hBox.hInv (OutDagExt.refl s) hm
                      hx_nn hy_nn hgx hgy hevxy
                · ftactic => exact hJ2 () m1 rfl
                · ftactic => exact hJ2 () m1 rfl
          · intro J1 hJ1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hew64 : ew ≤ 64 := by rw [← hew_nat]; bv_omega
                  refine wp_call_of_spec _ _ (hMask (ew32, ()) m0 _ X ?_)
                  dsimp only [rwMask64Spec]; rw [hew_nat]
                  let m := mask64 ew
                  have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
                  have ⟨_, _, hkbb⟩ := outDag_bv_info hBox.hInv hb hgb
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hcon : (((s.ok0[a.toNat]'ha_ok0 &&& s.ok1[b.toNat]'hb_ok1) |||
                            (s.ok1[a.toNat]'ha_ok1 &&& s.ok0[b.toNat]'hb_ok0)) &&& m) ≠ 0#64 :=
                          by assumption
                        rw [ok_getElem_eq_getD ha_ok0, ok_getElem_eq_getD hb_ok1,
                          ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD hb_ok0] at hcon
                        exact ret_bconst_wp hBConst hBox hm 0#32 (fun env => by
                          rw [← hSem env, kb_eq_false hew64 (hkba env) (hkbb env) hcon]; rfl)
                    · ftactic =>
                        exact eq_both_const_wp hIsC hBConst hBox hm hew64 hew_nat
                          ha hb hga hgb hSem (fun _ m' h => hJ1 () m' h)
              · ftactic => exact hJ1 () m0 rfl
  · intro J0 hJ0
    sym =>
      fsteps_nogrp
      · ftactic => exact hJ0 (b0, a0) mem ⟨rfl, hb0, ha0, eb0, ea0, hgb0, hga0,
          fun env => bv_beq_comm _ _⟩
      · ftactic => exact hJ0 (a0, b0) mem ⟨rfl, ha0, hb0, ea0, eb0, hga0, hgb0, fun _ => rfl⟩

end LeanQbe.T.Examples.Bitblast.Rewrite
