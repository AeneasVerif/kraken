module

import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# Regression tests for `FC.atomizeHyp` with local `let` definitions and dependent proof terms

Exercises `set_option framecalc.check true` (G1 kernel check) across:
1. Local `let xs' := (xs.set ...).set ...` in context during chained C0 `load`/`store` steps
   (Grind unfolds `xs'` inside `GetElem`'s bounds proof `pLt`).
2. Local `let xs' := dupWords (ys.set ...)` (function over `List.set`, mirroring `unpackU64ToU32`).
3. Direct `array (t := i32) a (xs.set ...)` with no `let`: `atomizeHyp` atomizes the array
   buffer to `pk` while leaving `GetElem`'s `List.length_set` proof untouched.
4. Simultaneous `let xs' := xs.set k v0` (unfolded inside `pLt`) and an actual store producing
   the identical `xs.set k v0` in a sibling array atom in the same heap hypothesis.
5. Storing `xs'[...]'pLt` into a `bytes` buffer (`bs.take ... ++ ... ++ bs.drop ...` atomization
   with a `let`-bound list in context).
6. Direct chained `Func.wp` (`store_i32_pair` followed by `read_u32_lo_hi`) keeping `let xs'` in
   context across both `fsteps` phases.
7. Storing directly into `array (t := i32) a xs'` (where `xs'` is a `let`) and reading back.
8. Axiom audit asserting all theorems use `≤ {propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCAtomizeLetCheckTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

c0_decl! atomize_let_mod "
void read_u32_lo_hi(u64 p_addr, u64 idx, u64 out_lo, u64 out_hi) {
  u32 *p = (u32 *)p_addr;
  *(u32 *)out_lo = p[idx * 2ULL];
  *(u32 *)out_hi = p[idx * 2ULL + 1ULL];
}

void read_and_copy_to_second(u64 p_addr, u64 q_addr, u64 idx, u32 v0, u64 out_lo, u64 out_hi) {
  u32 *p = (u32 *)p_addr;
  u32 *q = (u32 *)q_addr;
  *(u32 *)out_lo = p[idx * 2ULL];
  q[idx * 2ULL] = v0;
  *(u32 *)out_hi = p[idx * 2ULL + 1ULL];
}

void store_i32_pair(u64 p_addr, u64 idx, u32 v0, u32 v1) {
  u32 *p = (u32 *)p_addr;
  p[idx * 2ULL] = v0;
  p[idx * 2ULL + 1ULL] = v1;
}

u32 store_then_read_u32(u64 p_addr, u64 idx, u32 v) {
  u32 *p = (u32 *)p_addr;
  p[idx] = v;
  return p[idx];
}

void store_ten_u64(u64 p_addr, u64 idx, u64 v0) {
  u64 *p = (u64 *)p_addr;
  p[0] = v0;
  p[1] = v0 + 1ULL;
  p[2] = v0 + 2ULL;
  p[3] = v0 + 3ULL;
  p[4] = v0 + 4ULL;
  p[5] = v0 + 5ULL;
  p[6] = v0 + 6ULL;
  p[7] = v0 + 7ULL;
  p[8] = v0 + 8ULL;
  p[idx] = 99ULL;
}

u32 store_then_branch_u32(u64 p_addr, u64 idx, u32 v) {
  u32 *p = (u32 *)p_addr;
  p[idx] = v;
  if (p[idx] == 0u) return 1u;
  return p[idx];
}
"

/-- Simple 2x list expansion mirroring `unpackU64ToU32`, with a `[scoped grind hom]` length rule. -/
def dupWords : List (BitVec 64) → List (BitVec 32)
  | [] => []
  | w :: ws => w.truncate 32 :: (w >>> 32).truncate 32 :: dupWords ws

theorem dupWords_length (ys : List (BitVec 64)) : (dupWords ys).length = 2 * ys.length := by
  induction ys with
  | nil => rfl
  | cons _ _ ih => simp [dupWords, ih]; omega

attribute [local grind hom] dupWords_length

/-! ## 1. Exact bug reproducer: `let xs' := (xs.set ...).set ...` across chained loads & stores -/

fc_budget 6000 in
theorem let_list_set_chained_load_store (Γ : Env) (X : XPost)
    (a idx out_lo out_hi : BitVec 64) (old_lo old_hi v0 v1 : BitVec 32)
    (xs : List (BitVec 32)) (n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : xs.length = 2 * n)
    (hidx : idx.toNat < n)
    (hfit : idx.toNat * 8 + 4 < 2 ^ 64)
    (hm : (array (t := i32) a
      ((xs.set (2 * idx.toNat) v0).set (2 * idx.toNat + 1) v1) ⋆
      cell (t := i32) out_lo old_lo ⋆
      cell (t := i32) out_hi old_hi ⋆ R) m) :
    Func.wp Γ read_u32_lo_hi_body (a, idx, out_lo, out_hi, ()) m
      (fun _ m' =>
        (array (t := i32) a
          ((xs.set (2 * idx.toNat) v0).set (2 * idx.toNat + 1) v1) ⋆
         cell (t := i32) out_lo v0 ⋆
         cell (t := i32) out_hi v1 ⋆ R) m') X := by
  let xs' := (xs.set (2 * idx.toNat) v0).set (2 * idx.toNat + 1) v1
  have hxs'_len : xs'.length = 2 * n := by simp [xs', hlen]
  have hmul2 : (idx * 2#64).toNat = 2 * idx.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hmul4_lo : ((idx * 2#64) * 4#64).toNat = 8 * idx.toNat := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, hmul2,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hmul4_hi : (((idx * 2#64) + 1#64) * 4#64).toNat = 8 * idx.toNat + 4 := by
    have hadd1 : ((idx * 2#64) + 1#64).toNat = 2 * idx.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, hmul2,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, hadd1,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hdiv_lo : ((idx * 2#64) * 4#64).toNat / 4 = 2 * idx.toNat := by omega
  have hdiv_hi : (((idx * 2#64) + 1#64) * 4#64).toNat / 4 = 2 * idx.toNat + 1 := by omega
  have hm' : (array (t := i32) a xs' ⋆ cell (t := i32) out_lo old_lo ⋆
      cell (t := i32) out_hi old_hi ⋆ R) m := hm
  clear hm
  sym =>
  fsteps
  tactic =>
    have hxs'_lo : xs'[2 * idx.toNat]'(by omega) = v0 := by
      simp [xs', List.getElem_set_ne (by omega : 2 * idx.toNat + 1 ≠ 2 * idx.toNat),
        List.getElem_set_self]
    have hxs'_hi : xs'[2 * idx.toNat + 1]'(by omega) = v1 := by
      simp [xs', List.getElem_set_self]
    simp only [hdiv_lo, hdiv_hi, hxs'_lo, hxs'_hi] at *
    framecalc

/-! ## 2. Local `let xs' := dupWords (ys.set ...)` (mirroring `unpackU64ToU32 (ys.set ...)`) -/

fc_budget 6000 in
theorem let_transformed_list_set_chained (Γ : Env) (X : XPost)
    (a idx out_lo out_hi : BitVec 64) (old_lo old_hi : BitVec 32) (val : BitVec 64)
    (ys : List (BitVec 64)) (n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : ys.length = n)
    (hidx : idx.toNat < n)
    (hfit : idx.toNat * 8 + 4 < 2 ^ 64)
    (hm : (array (t := i32) a (dupWords (ys.set idx.toNat val)) ⋆
      cell (t := i32) out_lo old_lo ⋆
      cell (t := i32) out_hi old_hi ⋆ R) m) :
    Func.wp Γ read_u32_lo_hi_body (a, idx, out_lo, out_hi, ()) m
      (fun _ m' =>
        (array (t := i32) a (dupWords (ys.set idx.toNat val)) ⋆
         cell (t := i32) out_lo ((dupWords (ys.set idx.toNat val))[2 * idx.toNat]'(by
           rw [dupWords_length, List.length_set, hlen]; omega)) ⋆
         cell (t := i32) out_hi ((dupWords (ys.set idx.toNat val))[2 * idx.toNat + 1]'(by
           rw [dupWords_length, List.length_set, hlen]; omega)) ⋆ R) m') X := by
  let xs' := dupWords (ys.set idx.toNat val)
  have hmul2 : (idx * 2#64).toNat = 2 * idx.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hmul4_lo : ((idx * 2#64) * 4#64).toNat = 8 * idx.toNat := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, hmul2,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hmul4_hi : (((idx * 2#64) + 1#64) * 4#64).toNat = 8 * idx.toNat + 4 := by
    have hadd1 : ((idx * 2#64) + 1#64).toNat = 2 * idx.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, hmul2,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, hadd1,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hdiv_lo : ((idx * 2#64) * 4#64).toNat / 4 = 2 * idx.toNat := by omega
  have hdiv_hi : (((idx * 2#64) + 1#64) * 4#64).toNat / 4 = 2 * idx.toNat + 1 := by omega
  have hm' : (array (t := i32) a xs' ⋆ cell (t := i32) out_lo old_lo ⋆
      cell (t := i32) out_hi old_hi ⋆ R) m := hm
  clear hm
  sym =>
  fsteps
  tactic =>
    simp only [hdiv_lo, hdiv_hi] at *
    framecalc

/-! ## 3. Direct `List.set` in hypothesis (no `let`): atomize buffer without breaking `pLt` -/

fc_budget 6000 in
theorem direct_list_set_atomize_and_getelem (Γ : Env) (X : XPost)
    (a idx out_lo out_hi : BitVec 64) (old_lo old_hi v0 : BitVec 32)
    (xs : List (BitVec 32)) (n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : xs.length = 2 * n)
    (hidx : idx.toNat < n)
    (hfit : idx.toNat * 8 + 4 < 2 ^ 64)
    (hm : (array (t := i32) a (xs.set (2 * idx.toNat) v0) ⋆
      cell (t := i32) out_lo old_lo ⋆
      cell (t := i32) out_hi old_hi ⋆ R) m) :
    Func.wp Γ read_u32_lo_hi_body (a, idx, out_lo, out_hi, ()) m
      (fun _ m' =>
        (array (t := i32) a (xs.set (2 * idx.toNat) v0) ⋆
         cell (t := i32) out_lo v0 ⋆
         cell (t := i32) out_hi (xs[2 * idx.toNat + 1]'(by omega)) ⋆ R) m') X := by
  have hmul2 : (idx * 2#64).toNat = 2 * idx.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hmul4_lo : ((idx * 2#64) * 4#64).toNat = 8 * idx.toNat := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, hmul2,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hmul4_hi : (((idx * 2#64) + 1#64) * 4#64).toNat = 8 * idx.toNat + 4 := by
    have hadd1 : ((idx * 2#64) + 1#64).toNat = 2 * idx.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, hmul2,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, hadd1,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hdiv_lo : ((idx * 2#64) * 4#64).toNat / 4 = 2 * idx.toNat := by omega
  have hdiv_hi : (((idx * 2#64) + 1#64) * 4#64).toNat / 4 = 2 * idx.toNat + 1 := by omega
  sym =>
  fsteps
  tactic =>
    have h_lo : (xs.set (2 * idx.toNat) v0)[2 * idx.toNat]'(by simp [hlen]; omega) = v0 := by
      simp [List.getElem_set_self]
    have h_hi :
        (xs.set (2 * idx.toNat) v0)[2 * idx.toNat + 1]'(by simp [hlen]; omega) =
          xs[2 * idx.toNat + 1]'(by omega) := by
      simp [List.getElem_set_ne (by omega : 2 * idx.toNat ≠ 2 * idx.toNat + 1)]
    simp only [hdiv_lo, hdiv_hi, h_lo] at *
    rename_i pk pk_h _ _ _ _
    subst pk_h
    simp only [h_hi] at *
    framecalc

/-! ## 4. Simultaneous `let xs' := xs.set k v0` in `pLt` and sibling `array b (xs.set k v0)` -/

fc_budget 7000 in
theorem let_list_set_plus_sibling_store_atomize (Γ : Env) (X : XPost)
    (a b idx out_lo out_hi : BitVec 64) (old_lo old_hi v0 : BitVec 32)
    (xs : List (BitVec 32)) (n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : xs.length = 2 * n)
    (hidx : idx.toNat < n)
    (hfit : idx.toNat * 8 + 4 < 2 ^ 64)
    (hm : (array (t := i32) a (xs.set (2 * idx.toNat) v0) ⋆
      array (t := i32) b xs ⋆
      cell (t := i32) out_lo old_lo ⋆
      cell (t := i32) out_hi old_hi ⋆ R) m) :
    Func.wp Γ read_and_copy_to_second_body (a, b, idx, v0, out_lo, out_hi, ()) m
      (fun _ m' =>
        (array (t := i32) a (xs.set (2 * idx.toNat) v0) ⋆
         array (t := i32) b (xs.set (2 * idx.toNat) v0) ⋆
         cell (t := i32) out_lo v0 ⋆
         cell (t := i32) out_hi (xs[2 * idx.toNat + 1]'(by omega)) ⋆ R) m') X := by
  let xs' := xs.set (2 * idx.toNat) v0
  have hmul2 : (idx * 2#64).toNat = 2 * idx.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hmul4_lo : ((idx * 2#64) * 4#64).toNat = 8 * idx.toNat := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, hmul2,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hmul4_hi : (((idx * 2#64) + 1#64) * 4#64).toNat = 8 * idx.toNat + 4 := by
    have hadd1 : ((idx * 2#64) + 1#64).toNat = 2 * idx.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, hmul2,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, hadd1,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hdiv_lo : ((idx * 2#64) * 4#64).toNat / 4 = 2 * idx.toNat := by omega
  have hdiv_hi : (((idx * 2#64) + 1#64) * 4#64).toNat / 4 = 2 * idx.toNat + 1 := by omega
  have hm' : (array (t := i32) a xs' ⋆ array (t := i32) b xs ⋆
      cell (t := i32) out_lo old_lo ⋆ cell (t := i32) out_hi old_hi ⋆ R) m := hm
  clear hm
  sym =>
  fsteps
  tactic =>
    have hxs'_lo : xs'[2 * idx.toNat]'(by simp [xs', hlen]; omega) = v0 := by
      simp [xs', List.getElem_set_self]
    have hxs'_hi :
        xs'[2 * idx.toNat + 1]'(by simp [xs', hlen]; omega) =
          xs[2 * idx.toNat + 1]'(by omega) := by
      simp [xs', List.getElem_set_ne (by omega : 2 * idx.toNat ≠ 2 * idx.toNat + 1)]
    simp only [hdiv_lo, hdiv_hi, hxs'_lo, hxs'_hi] at *
    framecalc

/-! ## 5. Storing `xs'[...]'pLt` into a `bytes` buffer (`bs.take .. ++ .. ++ bs.drop ..`) -/

fc_budget 6500 in
theorem let_list_set_store_into_bytes_buf (Γ : Env) (X : XPost)
    (a idx out_buf : BitVec 64) (v0 v1 : BitVec 32)
    (xs : List (BitVec 32)) (bs : List UInt8) (n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : xs.length = 2 * n)
    (hbs : bs.length = 16)
    (hidx : idx.toNat < n)
    (hfit : idx.toNat * 8 + 4 < 2 ^ 64)
    (hm : (array (t := i32) a
      ((xs.set (2 * idx.toNat) v0).set (2 * idx.toNat + 1) v1) ⋆
      bytes out_buf bs ⋆ R) m) :
    Func.wp Γ read_u32_lo_hi_body (a, idx, out_buf + 4#64, out_buf + 8#64, ()) m
      (fun _ m' =>
        ∃ bs' : List UInt8, bs'.length = 16 ∧
          (array (t := i32) a
            ((xs.set (2 * idx.toNat) v0).set (2 * idx.toNat + 1) v1) ⋆
           bytes out_buf bs' ⋆ R) m') X := by
  let xs' := (xs.set (2 * idx.toNat) v0).set (2 * idx.toNat + 1) v1
  have hmul2 : (idx * 2#64).toNat = 2 * idx.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hmul4_lo : ((idx * 2#64) * 4#64).toNat = 8 * idx.toNat := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, hmul2,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hmul4_hi : (((idx * 2#64) + 1#64) * 4#64).toNat = 8 * idx.toNat + 4 := by
    have hadd1 : ((idx * 2#64) + 1#64).toNat = 2 * idx.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, hmul2,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, hadd1,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hdiv_lo : ((idx * 2#64) * 4#64).toNat / 4 = 2 * idx.toNat := by omega
  have hdiv_hi : (((idx * 2#64) + 1#64) * 4#64).toNat / 4 = 2 * idx.toNat + 1 := by omega
  have hm' : (array (t := i32) a xs' ⋆ bytes out_buf bs ⋆ R) m := hm
  clear hm
  sym =>
  fsteps
  framecalc

/-! ## 6. Chained `Func.wp` (`store_i32_pair` then `read_u32_lo_hi`) keeping `let xs'` in context -/

fc_budget 10000 in
theorem chained_store_then_read_with_let (Γ : Env) (X : XPost)
    (a idx out_lo out_hi : BitVec 64) (old_lo old_hi v0 v1 : BitVec 32)
    (xs : List (BitVec 32)) (n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : xs.length = 2 * n)
    (hidx : idx.toNat < n)
    (hfit : idx.toNat * 8 + 4 < 2 ^ 64)
    (hm : (array (t := i32) a xs ⋆ cell (t := i32) out_lo old_lo ⋆
      cell (t := i32) out_hi old_hi ⋆ R) m) :
    Func.wp Γ store_i32_pair_body (a, idx, v0, v1, ()) m
      (fun _ m1 =>
        Func.wp Γ read_u32_lo_hi_body (a, idx, out_lo, out_hi, ()) m1
          (fun _ m2 =>
            (array (t := i32) a
              ((xs.set (2 * idx.toNat) v0).set (2 * idx.toNat + 1) v1) ⋆
             cell (t := i32) out_lo v0 ⋆
             cell (t := i32) out_hi v1 ⋆ R) m2) X) X := by
  let xs' := (xs.set (2 * idx.toNat) v0).set (2 * idx.toNat + 1) v1
  have hmul2 : (idx * 2#64).toNat = 2 * idx.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hmul4_lo : ((idx * 2#64) * 4#64).toNat = 8 * idx.toNat := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, hmul2,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hmul4_hi : (((idx * 2#64) + 1#64) * 4#64).toNat = 8 * idx.toNat + 4 := by
    have hadd1 : ((idx * 2#64) + 1#64).toNat = 2 * idx.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, hmul2,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, hadd1,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hdiv_lo : ((idx * 2#64) * 4#64).toNat / 4 = 2 * idx.toNat := by omega
  have hdiv_hi : (((idx * 2#64) + 1#64) * 4#64).toNat / 4 = 2 * idx.toNat + 1 := by omega
  sym =>
  fsteps
  ftactic =>
    rename_i pk1 pk1_h _ _ _ pk2 pk2_h hpk2 hm2
    have hpk2_eq : pk2 = xs' := by
      rw [pk2_h, pk1_h, hdiv_lo, hdiv_hi]
    rw [hpk2_eq] at hm2
    clear hpk2 pk2_h hpk2_eq pk2
    dsimp only [read_u32_lo_hi_body]
  fsteps
  tactic =>
    have hxs'_lo : xs'[2 * idx.toNat]'(by simp [xs', hlen]; omega) = v0 := by
      simp [xs', List.getElem_set_ne (by omega : 2 * idx.toNat + 1 ≠ 2 * idx.toNat),
        List.getElem_set_self]
    have hxs'_hi : xs'[2 * idx.toNat + 1]'(by simp [xs', hlen]; omega) = v1 := by
      simp [xs', List.getElem_set_self]
    simp only [hdiv_lo, hdiv_hi, hxs'_lo, hxs'_hi] at *
    framecalc

/-! ## 7. Storing directly into `array (t := i32) a xs'` (with `let xs' := xs.set ...`) -/

fc_budget 4000 in
theorem store_into_let_array_then_load (Γ : Env) (X : XPost)
    (a idx : BitVec 64) (v0 v1 : BitVec 32)
    (xs : List (BitVec 32)) (n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : xs.length = n)
    (hidx : idx.toNat < n)
    (hfit : idx.toNat * 4 < 2 ^ 64)
    (hm : (array (t := i32) a (xs.set 0 v0) ⋆ R) m) :
    Func.wp Γ store_then_read_u32_body (a, idx, v1, ()) m
      (fun r m' =>
        r.1 = v1 ∧ (array (t := i32) a ((xs.set 0 v0).set idx.toNat v1) ⋆ R) m') X := by
  let xs' := xs.set 0 v0
  have hmul4 : (idx * 4#64).toNat = 4 * idx.toNat := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hdiv4 : (idx * 4#64).toNat / 4 = idx.toNat := by omega
  have hm' : (array (t := i32) a xs' ⋆ R) m := hm
  clear hm
  sym =>
  fsteps
  ftactic => refine ⟨?_, ?_⟩
  · tactic =>
      rename_i pk pk_h _ _
      simp only [hdiv4] at *
      simp [pk_h, List.getElem_set_self]
  · framecalc

/-! ## 8. Multi-store `10`-set chain resolution, `fold_pk`, and `framecalc.foldPk` tests -/

fc_budget 12000 in
theorem ten_store_chain_framecalc (Γ : Env) (X : XPost)
    (a idx v0 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hidx : idx.toNat < 16) (hfit : idx.toNat * 8 < 2 ^ 64)
    (hm : (array64 a (List.replicate 16 0#64) ⋆ R) m) :
    Func.wp Γ store_ten_u64_body (a, idx, v0, ()) m
      (fun _ m' =>
        (array64 a
          (((((((((((List.replicate 16 0#64).set 0 v0).set 1 (v0 + 1#64)).set 2 (v0 + 2#64)
            ).set 3 (v0 + 3#64)).set 4 (v0 + 4#64)).set 5 (v0 + 5#64)
            ).set 6 (v0 + 6#64)).set 7 (v0 + 7#64)).set 8 (v0 + 8#64)).set idx.toNat 99#64)
          ⋆ R) m') X := by
  have hdiv8 : (idx * 8#64).toNat / 8 = idx.toNat := by
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
  have _ := hdiv8
  sym =>
  fsteps
  framecalc

theorem ten_store_chain_mismatch_fails (a : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : List (BitVec 64)) (m : Mem 64)
    (h0 : p0 = (List.replicate 16 0#64).set 0 1#64)
    (h1 : p1 = p0.set 1 2#64) (h2 : p2 = p1.set 2 3#64)
    (h3 : p3 = p2.set 3 4#64) (h4 : p4 = p3.set 4 5#64)
    (h5 : p5 = p4.set 5 6#64) (h6 : p6 = p5.set 6 7#64)
    (h7 : p7 = p6.set 7 8#64) (h8 : p8 = p7.set 8 9#64)
    (h9 : p9 = p8.set 9 10#64)
    (hm : array64 a p9 m) : True := by
  have _ := hm
  have _ := h0; have _ := h1; have _ := h2; have _ := h3; have _ := h4
  have _ := h5; have _ := h6; have _ := h7; have _ := h8; have _ := h9
  fail_if_success
    have _bad : array64 a
        (((((((((((List.replicate 16 0#64).set 0 1#64).set 1 2#64).set 2 3#64
          ).set 3 4#64).set 4 5#64).set 5 6#64).set 6 7#64).set 7 8#64
          ).set 8 9#64).set 9 11#64) m := by
      framecalc
  trivial

theorem fold_pk_standalone_chain (idx : BitVec 64) (v0 v1 : BitVec 32)
    (xs p0 p1 : List (BitVec 32)) (hxs : xs.length = 4)
    (hidx : idx.toNat < 4) (_hfit : idx.toNat * 4 < 2 ^ 64)
    (h0 : p0 = xs.set (8 / 8) v0)
    (h1 : p1 = p0.set ((idx * 4#64).toNat / 4) v1) :
    p1 = (xs.set 1 v0).set idx.toNat v1 ∧
    p1[idx.toNat]'(by simp [h1, h0, hxs, hidx]) = v1 := by
  have _ := And.intro h0 h1
  constructor
  · fold_pk; rfl
  · fold_pk
    exact List.getElem_set_self _

section FoldPkOptionTests

set_option framecalc.foldPk false in
fc_budget 3500 in
theorem foldPk_false_preserves_pk_until_manual_fold (Γ : Env) (X : XPost)
    (a idx : BitVec 64) (v0 v1 : BitVec 32)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hidx : idx.toNat < xs.length) (hfit : idx.toNat * 4 < 2 ^ 64)
    (hm : (array (t := i32) a (xs.set 0 v0) ⋆ R) m) :
    Func.wp Γ store_then_read_u32_body (a, idx, v1, ()) m
      (fun r m' =>
        r.1 = v1 ∧ (array (t := i32) a ((xs.set 0 v0).set idx.toNat v1) ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic => refine ⟨?_, ?_⟩
  · tactic =>
      fail_if_success exact List.getElem_set_self _
      fold_pk
      have hdiv4 : (idx * 4#64).toNat / 4 = idx.toNat := by
        rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
      simp only [hdiv4, List.getElem_set_self]
  · framecalc

set_option framecalc.foldPk true in
set_option framecalc.normIdx true in
fc_budget 3500 in
theorem foldPk_true_with_normIdx_closes_without_rename (Γ : Env) (X : XPost)
    (a idx : BitVec 64) (v0 v1 : BitVec 32)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hidx : idx.toNat < xs.length) (_hfit : idx.toNat * 4 < 2 ^ 64)
    (hm : (array (t := i32) a (xs.set 0 v0) ⋆ R) m) :
    Func.wp Γ store_then_read_u32_body (a, idx, v1, ()) m
      (fun r m' =>
        r.1 = v1 ∧ (array (t := i32) a ((xs.set 0 v0).set idx.toNat v1) ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic => refine ⟨List.getElem_set_self _, ?_⟩
  framecalc

set_option framecalc.foldPk true in
fc_budget 8500 in
theorem foldPk_true_branch_pure_hyp_and_target (Γ : Env) (X : XPost)
    (a idx : BitVec 64) (v : BitVec 32)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hidx : idx.toNat < xs.length) (hfit : idx.toNat * 4 < 2 ^ 64)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    Func.wp Γ store_then_branch_u32_body (a, idx, v, ()) m
      (fun r m' =>
        ((v = 0#32 ∧ r.1 = 1#32) ∨ (v ≠ 0#32 ∧ r.1 = v)) ∧
        (array (t := i32) a (xs.set idx.toNat v) ⋆ R) m') X := by
  sym =>
  fsteps_nogrp
  · ftactic =>
      refine ⟨Or.inl ⟨?_, rfl⟩, ?_⟩
      · have hbr : (xs.set idx.toNat v)[(idx * 4#64).toNat / 4]'(by
            simp [List.length_set]; omega) = 0#32 := by assumption
        have hdiv4 : (idx * 4#64).toNat / 4 = idx.toNat := by
          rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
        simp only [hdiv4, List.getElem_set_self] at hbr
        exact hbr
      · framecalc
  · ftactic =>
      refine ⟨Or.inr ⟨?_, ?_⟩, ?_⟩
      · have hbr : (xs.set idx.toNat v)[(idx * 4#64).toNat / 4]'(by
            simp [List.length_set]; omega) ≠ 0#32 := by assumption
        have hdiv4 : (idx * 4#64).toNat / 4 = idx.toNat := by
          rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
        simp only [hdiv4, List.getElem_set_self] at hbr
        exact hbr
      · have hdiv4 : (idx * 4#64).toNat / 4 = idx.toNat := by
          rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
        simp only [hdiv4, List.getElem_set_self]
      · framecalc

end FoldPkOptionTests

/-! ## 9. Axiom audit (`≤ {propext, Classical.choice, Quot.sound}`) -/

open Lean in
run_meta do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name := #[
    ``dupWords_length,
    ``let_list_set_chained_load_store,
    ``let_transformed_list_set_chained,
    ``direct_list_set_atomize_and_getelem,
    ``let_list_set_plus_sibling_store_atomize,
    ``let_list_set_store_into_bytes_buf,
    ``chained_store_then_read_with_let,
    ``store_into_let_array_then_load,
    ``ten_store_chain_framecalc,
    ``ten_store_chain_mismatch_fails,
    ``fold_pk_standalone_chain,
    ``foldPk_false_preserves_pk_until_manual_fold,
    ``foldPk_true_with_normIdx_closes_without_rename,
    ``foldPk_true_branch_pure_hyp_and_target
  ]
  for nm in targets do
    let axs ← Lean.collectAxioms nm
    for ax in axs do
      if !allowed.contains ax then
        throwError "unexpected axiom `{ax}` in `{nm}`"

end FCAtomizeLetCheckTest
