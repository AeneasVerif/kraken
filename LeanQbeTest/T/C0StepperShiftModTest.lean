module

import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0

/-!
# Regression Tests for `C0Stepper` `normIdx_*` Shift-Mod & Stride-Mod Collapse (REMED-FC-1B)

Verifies:
1. Direct `normIdx_mod_2pow{32,64,16,8}_mod_*`, `normIdx_mod_256_mod_8`,
   `normIdx_ofNat{32,64,16,8}_toNat_mod_*`, `normIdx_ofNat32_toNat_mod_64`, and
   `normIdx_bv64_mul{4,8}_toNat` lemmas in `FC.C0Stepper`.
2. Automatic collapse of `a % 2 ^ w % w ↦ a % w` and `(BitVec.ofNat w n).toNat % w ↦ n % w`
   (for `w ∈ {8, 16, 32, 64}`, widened `u32 → u64` shifts, and `.jnz` equality branches where
   `bv_c0` already rewrote `.toNat`) inside `fsteps_nogrp` / `fsteps` when
   `framecalc.normIdx = true`.
3. `wp_while_record_break` loop projecting `Nat` ghost state via `BitVec.ofNat 32` over C0 shift
   branches (`1u << ord`), discharging cleanly under tight `fc_budget` without `whnf` blowup.
4. Automatic `((a + b) * 8#64).toNat / 8 ↦ a.toNat + b.toNat` and
   `((a + b) * 4#64).toNat / 4 ↦ a.toNat + b.toNat` collapse inside `fsteps` when
   `framecalc.normIdx = true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.normIdx true

namespace LeanQbeTest.T.C0StepperShiftModTest

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. Pure shift-mod & `bv64_mul` lemma checks -/

theorem pure_shift_mod_lemmas_smoke (a n : Nat) (k : BitVec 64) :
    (a % 2 ^ 32 % 32 = a % 32) ∧
    (a % 2 ^ 64 % 64 = a % 64) ∧
    (a % 2 ^ 32 % 64 = a % 64) ∧
    (a % 2 ^ 16 % 16 = a % 16) ∧
    (a % 2 ^ 8 % 8 = a % 8) ∧
    (a % 256 % 8 = a % 8) ∧
    ((BitVec.ofNat 32 n).toNat % 32 = n % 32) ∧
    ((BitVec.ofNat 64 n).toNat % 64 = n % 64) ∧
    ((BitVec.ofNat 32 n).toNat % 64 = n % 64) ∧
    ((BitVec.ofNat 16 n).toNat % 16 = n % 16) ∧
    ((BitVec.ofNat 8 n).toNat % 8 = n % 8) ∧
    ((k * 4#64).toNat = (4 * k.toNat) % 2 ^ 64) ∧
    ((k * 8#64).toNat = (8 * k.toNat) % 2 ^ 64) :=
  ⟨FC.C0Stepper.normIdx_mod_2pow32_mod_32 a,
   FC.C0Stepper.normIdx_mod_2pow64_mod_64 a,
   FC.C0Stepper.normIdx_mod_2pow32_mod_64 a,
   FC.C0Stepper.normIdx_mod_2pow16_mod_16 a,
   FC.C0Stepper.normIdx_mod_2pow8_mod_8 a,
   FC.C0Stepper.normIdx_mod_256_mod_8 a,
   FC.C0Stepper.normIdx_ofNat32_toNat_mod_32 n,
   FC.C0Stepper.normIdx_ofNat64_toNat_mod_64 n,
   FC.C0Stepper.normIdx_ofNat32_toNat_mod_64 n,
   FC.C0Stepper.normIdx_ofNat16_toNat_mod_16 n,
   FC.C0Stepper.normIdx_ofNat8_toNat_mod_8 n,
   FC.C0Stepper.normIdx_bv64_mul4_toNat k,
   FC.C0Stepper.normIdx_bv64_mul8_toNat k⟩

/-! ## 2. C0 & IL shift-mod branch normalization (`u32`, `u64`, `u32 → u64`, `u16`, `u8`) -/

c0_decl! shift_mod_prog "
u32 shl32_lt(u32 ord, u32 lim) {
  u32 m = 1u << ord;
  if (m < lim) {
    return 1u;
  }
  return 0u;
}

u32 shl32_mask_eq0(u32 bmap, u32 ord) {
  u32 m = 1u << ord;
  if ((bmap & m) == 0u) {
    return 1u;
  }
  return 0u;
}

u64 shl64_lt(u64 ord, u64 lim) {
  u64 m = 1ULL << ord;
  if (m < lim) {
    return 1ULL;
  }
  return 0ULL;
}

u64 shl64_zext32_lt(u32 ord, u64 lim) {
  u64 m = 1ULL << (u64)ord;
  if (m < lim) {
    return 1ULL;
  }
  return 0ULL;
}

u32 scan_buddy_orders(u32 bmap, u32 ord0, u32 max_ord) {
  u32 ord = ord0;
  while (ord < max_ord) {
    u32 mask = 1u << ord;
    if ((bmap & mask) == 0u) {
      break;
    }
    ord = ord + 1u;
  }
  return ord;
}

u64 add_idx64_rw(u64 p_addr, u64 a, u64 b, u64 dv) {
  u64 *arr = (u64 *)p_addr;
  u64 k = a + b;
  u64 cur = arr[k];
  u64 nv = cur + dv;
  arr[k] = nv;
  return nv;
}

u32 add_idx32_rw(u64 p_addr, u64 a, u64 b, u32 dv) {
  u32 *arr = (u32 *)p_addr;
  u64 k = a + b;
  u32 cur = arr[k];
  u32 nv = cur + dv;
  arr[k] = nv;
  return nv;
}
"

fc_budget 1800 in
/-- Unbounded `n : Nat` projected via `BitVec.ofNat 32 n`: `(BitVec.ofNat 32 n).toNat % 32`
    collapses directly to `n % 32`. -/
theorem shl32_ofNat_unbounded_branch_norm (Γ : Env) (X : XPost) (n : Nat) (lim : BitVec 32)
    (m : Mem 64) :
    Func.wp Γ shl32_lt_body (BitVec.ofNat 32 n, lim, ()) m
      (fun res m' =>
        m' = m ∧
        ((2 ^ (n % 32) % 2 ^ 32 < lim.toNat ∧ res.1 = 1#32) ∨
         (lim.toNat ≤ 2 ^ (n % 32) % 2 ^ 32 ∧ res.1 = 0#32))) X := by
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hlt : 2 ^ (n % 32) % 2 ^ 32 < lim.toNat := by assumption
      exact ⟨rfl, Or.inl ⟨hlt, rfl⟩⟩
  · ftactic =>
      have hge : lim.toNat ≤ 2 ^ (n % 32) % 2 ^ 32 := by assumption
      exact ⟨rfl, Or.inr ⟨hge, rfl⟩⟩

fc_budget 1800 in
/-- Bounded `n < 32` projected via `BitVec.ofNat 32 n`: `normIdx` collapses
    `(BitVec.ofNat 32 n).toNat % 32` all the way to `n`. -/
theorem shl32_ofNat_bounded_branch_norm (Γ : Env) (X : XPost) (n : Nat) (lim : BitVec 32)
    (m : Mem 64) (hn : n < 32) :
    Func.wp Γ shl32_lt_body (BitVec.ofNat 32 n, lim, ()) m
      (fun res m' =>
        m' = m ∧
        ((2 ^ n % 2 ^ 32 < lim.toNat ∧ res.1 = 1#32) ∨
         (lim.toNat ≤ 2 ^ n % 2 ^ 32 ∧ res.1 = 0#32))) X := by
  have _ := hn
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hlt : 2 ^ n % 2 ^ 32 < lim.toNat := by assumption
      exact ⟨rfl, Or.inl ⟨hlt, rfl⟩⟩
  · ftactic =>
      have hge : lim.toNat ≤ 2 ^ n % 2 ^ 32 := by assumption
      exact ⟨rfl, Or.inr ⟨hge, rfl⟩⟩

fc_budget 1800 in
/-- `.jnz` equality branch (`== 0u`) where `bv_c0` already stripped `BitVec.toNat`, leaving
    `bmap &&& 1#32 <<< (n % 2 ^ 32 % 32) = 0#32`: verifies `hasNestedOrOfNatMod` triggers
    `normIdx` and collapses the shift amount to `n` when `n < 32`! -/
theorem shl32_mask_eq0_ofNat_bounded_norm (Γ : Env) (X : XPost) (bmap : BitVec 32) (n : Nat)
    (m : Mem 64) (hn : n < 32) :
    Func.wp Γ shl32_mask_eq0_body (bmap, BitVec.ofNat 32 n, ()) m
      (fun res m' =>
        m' = m ∧
        ((bmap &&& (1#32 <<< n) = 0#32 ∧ res.1 = 1#32) ∨
         (bmap &&& (1#32 <<< n) ≠ 0#32 ∧ res.1 = 0#32))) X := by
  have _ := hn
  sym =>
  fsteps_nogrp
  · ftactic =>
      have heq : bmap &&& (1#32 <<< n) = 0#32 := by assumption
      exact ⟨rfl, Or.inl ⟨heq, rfl⟩⟩
  · ftactic =>
      have hne : bmap &&& (1#32 <<< n) ≠ 0#32 := by assumption
      exact ⟨rfl, Or.inr ⟨hne, rfl⟩⟩

fc_budget 1800 in
/-- Unbounded `n : Nat` projected via `BitVec.ofNat 64 n`: `(BitVec.ofNat 64 n).toNat % 64`
    collapses directly to `n % 64`. -/
theorem shl64_ofNat_unbounded_branch_norm (Γ : Env) (X : XPost) (n : Nat) (lim : BitVec 64)
    (m : Mem 64) :
    Func.wp Γ shl64_lt_body (BitVec.ofNat 64 n, lim, ()) m
      (fun res m' =>
        m' = m ∧
        ((2 ^ (n % 64) % 2 ^ 64 < lim.toNat ∧ res.1 = 1#64) ∨
         (lim.toNat ≤ 2 ^ (n % 64) % 2 ^ 64 ∧ res.1 = 0#64))) X := by
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hlt : 2 ^ (n % 64) % 2 ^ 64 < lim.toNat := by assumption
      exact ⟨rfl, Or.inl ⟨hlt, rfl⟩⟩
  · ftactic =>
      have hge : lim.toNat ≤ 2 ^ (n % 64) % 2 ^ 64 := by assumption
      exact ⟨rfl, Or.inr ⟨hge, rfl⟩⟩

fc_budget 1800 in
/-- Widened `(u64)ord` shift where `ord = BitVec.ofNat 32 n`:
    `(BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat % 64` collapses `n % 2 ^ 32 % 64 ↦ n % 64`. -/
theorem shl64_zext32_ofNat_unbounded_branch_norm (Γ : Env) (X : XPost) (n : Nat) (lim : BitVec 64)
    (m : Mem 64) :
    Func.wp Γ shl64_zext32_lt_body (BitVec.ofNat 32 n, lim, ()) m
      (fun res m' =>
        m' = m ∧
        ((2 ^ (n % 64) % 2 ^ 64 < lim.toNat ∧ res.1 = 1#64) ∨
         (lim.toNat ≤ 2 ^ (n % 64) % 2 ^ 64 ∧ res.1 = 0#64))) X := by
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hlt : 2 ^ (n % 64) % 2 ^ 64 < lim.toNat := by assumption
      exact ⟨rfl, Or.inl ⟨hlt, rfl⟩⟩
  · ftactic =>
      have hge : lim.toNat ≤ 2 ^ (n % 64) % 2 ^ 64 := by assumption
      exact ⟨rfl, Or.inr ⟨hge, rfl⟩⟩

/-- Direct `i16` `.lshr` IL program exercising `normIdx_mod_2pow16_mod_16` inside `fsteps_nogrp`. -/
def shr16IlExpr (x : BitVec 16) (n : Nat) (lim : BitVec 16) : Expr Val Cont [i16] :=
  .let_ (op2 (.lshr i16) (.var x) (.var (BitVec.ofNat 16 n))) fun (v, ()) =>
  .let_ (op2 (.ult i16) (.var v) (.var lim)) fun (c, ()) =>
  .jnz (.var c) (.ret (.imm 1#16, ())) (.ret (.imm 0#16, ()))

fc_budget 1800 in
theorem shr16_il_ofNat_unbounded_branch_norm (Γ : Env) (X : XPost) (x lim : BitVec 16) (n : Nat)
    (m : Mem 64) :
    wp Γ (rs := [i16]) (fun (res : Tup Val [i16]) m' =>
        m' = m ∧
        ((x.toNat / 2 ^ (n % 16) < lim.toNat ∧ res.1 = 1#16) ∨
         (lim.toNat ≤ x.toNat / 2 ^ (n % 16) ∧ res.1 = 0#16))) X
      (shr16IlExpr x n lim) m := by
  unfold shr16IlExpr
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hlt : x.toNat / 2 ^ (n % 16) < lim.toNat := by assumption
      exact ⟨rfl, Or.inl ⟨hlt, rfl⟩⟩
  · ftactic =>
      have hge : lim.toNat ≤ x.toNat / 2 ^ (n % 16) := by assumption
      exact ⟨rfl, Or.inr ⟨hge, rfl⟩⟩

/-- Direct `i8` `.lshr` IL program exercising `normIdx_mod_2pow8_mod_8` / `normIdx_mod_256_mod_8`
    inside `fsteps_nogrp`. -/
def shr8IlExpr (x : BitVec 8) (n : Nat) (lim : BitVec 8) : Expr Val Cont [i8] :=
  .let_ (op2 (.lshr i8) (.var x) (.var (BitVec.ofNat 8 n))) fun (v, ()) =>
  .let_ (op2 (.ult i8) (.var v) (.var lim)) fun (c, ()) =>
  .jnz (.var c) (.ret (.imm 1#8, ())) (.ret (.imm 0#8, ()))

fc_budget 1800 in
theorem shr8_il_ofNat_unbounded_branch_norm (Γ : Env) (X : XPost) (x lim : BitVec 8) (n : Nat)
    (m : Mem 64) :
    wp Γ (rs := [i8]) (fun (res : Tup Val [i8]) m' =>
        m' = m ∧
        ((x.toNat / 2 ^ (n % 8) < lim.toNat ∧ res.1 = 1#8) ∨
         (lim.toNat ≤ x.toNat / 2 ^ (n % 8) ∧ res.1 = 0#8))) X
      (shr8IlExpr x n lim) m := by
  unfold shr8IlExpr
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hlt : x.toNat / 2 ^ (n % 8) < lim.toNat := by assumption
      exact ⟨rfl, Or.inl ⟨hlt, rfl⟩⟩
  · ftactic =>
      have hge : lim.toNat ≤ x.toNat / 2 ^ (n % 8) := by assumption
      exact ⟨rfl, Or.inr ⟨hge, rfl⟩⟩

/-! ## 3. `wp_while_record_break` projecting `Nat` ghost state via `BitVec.ofNat 32` (RC-2) -/

fc_budget 4500 in
theorem scan_buddy_orders_wp (Γ : Env) (X : XPost) (bmap : BitVec 32) (ord0 : Nat)
    (maxOrd : BitVec 32) (R : Mem 64 → Prop) (m : Mem 64)
    (hmax : maxOrd.toNat ≤ 32) (h0 : ord0 ≤ maxOrd.toNat) (hm : (emp ⋆ R) m) :
    Func.wp Γ scan_buddy_orders_body (bmap, BitVec.ofNat 32 ord0, maxOrd, ()) m
      (fun res m' =>
        (emp ⋆ R) m' ∧
        ∃ k : Nat, ord0 ≤ k ∧ k ≤ maxOrd.toNat ∧ res.1 = BitVec.ofNat 32 k ∧
          (k < maxOrd.toNat → bmap &&& (1#32 <<< k) = 0#32)) X := by
  have _ := hmax
  unfold Func.wp scan_buddy_orders_body
  sym =>
  fsteps_nogrp
  ftactic =>
    refine wp_while_record_break
      (α := Nat) (β := Nat)
      (projBrk := fun k => (BitVec.ofNat 32 k, ()))
      (BrkInv := fun k => ord0 ≤ k ∧ k ≤ maxOrd.toNat ∧
        (k < maxOrd.toNat → bmap &&& (1#32 <<< k) = 0#32))
      (BrkMem := fun _ => emp)
      (projLp := fun k => (BitVec.ofNat 32 k, ()))
      (μ := fun k => maxOrd.toNat - k)
      (Inv := fun k => ord0 ≤ k ∧ k ≤ maxOrd.toNat)
      (MemPred := fun _ => emp)
      (R := R)
      (fun B bst ml hbi hbm => ?_)
      (fun B L st ml hB hL hinv hml => ?_)
      (fun B L hB hL => ?_)
  · fsteps_nogrp
    ftactic =>
      exact ⟨hbm, bst, ‹ord0 ≤ bst›, ‹bst ≤ maxOrd.toNat›, rfl,
        ‹bst < maxOrd.toNat → bmap &&& (1#32 <<< bst) = 0#32›⟩
  · fsteps_nogrp
    · ftactic =>
        -- `normIdx` collapsed `bmap &&& 1#32 <<< (st % 2 ^ 32 % 32) = 0#32` all the way to `st`!
        have hmask : bmap &&& (1#32 <<< st) = 0#32 := by assumption
        exact ⟨‹ord0 ≤ st›, ‹st ≤ maxOrd.toNat›, fun _ => hmask⟩
    · framecalc
    · ftactic =>
        have hltMod : st % 2 ^ 32 < maxOrd.toNat := by assumption
        have hstLe : st ≤ maxOrd.toNat := by assumption
        simp only [BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega : st < 2 ^ 32)] at hltMod ⊢
        omega
    · ftactic =>
        have hltMod : st % 2 ^ 32 < maxOrd.toNat := by assumption
        have hordLe : ord0 ≤ st := by assumption
        have hstLe : st ≤ maxOrd.toNat := by assumption
        simp only [BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega : st < 2 ^ 32)] at hltMod ⊢
        exact ⟨by omega, by omega⟩
    · framecalc
    · ftactic =>
        have hgeMod : ¬(st % 2 ^ 32 < maxOrd.toNat) := by assumption
        have hstLe : st ≤ maxOrd.toNat := by assumption
        rw [Nat.mod_eq_of_lt (by omega : st < 2 ^ 32)] at hgeMod
        exact ⟨‹ord0 ≤ st›, hstLe, fun hlt => absurd hlt hgeMod⟩
    · framecalc
  · fsteps_nogrp
    · ftactic => exact ⟨Nat.le_refl _, h0⟩
    · framecalc

/-! ## 4. `((a + b) * 8#64).toNat / 8` and `((a + b) * 4#64).toNat / 4` collapse -/

fc_budget 4500 in
theorem normIdx_add_u64_mul8_rw (Γ : Env) (X : XPost) (p q a b dv : BitVec 64)
    (ys : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q) (hab : a.toNat + b.toNat < ys.length) (_hfit : 8 * ys.length < 2 ^ 64)
    (hm : (array64 q ys ⋆ R) m) :
    Func.wp Γ add_idx64_rw_body (p, a, b, dv, ()) m
      (fun res m' =>
        let idx := a.toNat + b.toNat
        let val := ys[idx] + dv
        res.1 = val ∧ (array64 q (ys.set idx val) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 4500 in
theorem normIdx_add_u64_mul4_rw (Γ : Env) (X : XPost) (p q a b : BitVec 64) (dv : BitVec 32)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q) (hab : a.toNat + b.toNat < xs.length) (_hfit : 4 * xs.length < 2 ^ 64)
    (hm : (array (t := i32) q xs ⋆ R) m) :
    Func.wp Γ add_idx32_rw_body (p, a, b, dv, ()) m
      (fun res m' =>
        let idx := a.toNat + b.toNat
        let val := xs[idx] + dv
        res.1 = val ∧ (array (t := i32) q (xs.set idx val) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

/-! ## 5. Axiom audit (`<= std3`, zero `sorryAx`) -/

#eval Lean.collectAxioms ``pure_shift_mod_lemmas_smoke
#eval Lean.collectAxioms ``shl32_ofNat_unbounded_branch_norm
#eval Lean.collectAxioms ``shl32_ofNat_bounded_branch_norm
#eval Lean.collectAxioms ``shl32_mask_eq0_ofNat_bounded_norm
#eval Lean.collectAxioms ``shl64_ofNat_unbounded_branch_norm
#eval Lean.collectAxioms ``shl64_zext32_ofNat_unbounded_branch_norm
#eval Lean.collectAxioms ``shr16_il_ofNat_unbounded_branch_norm
#eval Lean.collectAxioms ``shr8_il_ofNat_unbounded_branch_norm
#eval Lean.collectAxioms ``scan_buddy_orders_wp
#eval Lean.collectAxioms ``normIdx_add_u64_mul8_rw
#eval Lean.collectAxioms ``normIdx_add_u64_mul4_rw

end LeanQbeTest.T.C0StepperShiftModTest
