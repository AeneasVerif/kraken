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
# `ArrayView` (`array (t := i32)` <-> `array64`) Bridge Tests

Exercises:
1. Cell-level little-endian agreement (`cell_i32_pair_eq_cell64`, `cell64_eq_cell_i32_pair`) with
   concrete & symbolic values, `framecalc [cell64_eq_cell_i32_pair]`, and raw `bytes`.
2. Opt-in `framecalc` array view bridges (`[→ array_i32_to_array64]`, `[→ array64_to_array_i32]`,
   `[← array64_of_array_i32]`, `[← array_i32_of_array64]`, `[array_i32_eq_array64_pack]`,
   `[array64_eq_array_i32_unpack]`) with arbitrary frames `R`, zero `2 ^ 64` length bounds, and a
   negative test verifying the bridge is opt-in (not globally registered).
3. End-to-end C0 `sym => fsteps` round-trips with `set_option framecalc.check true`:
   * `swap_u64_slot_on_i32_array`: start with `array (t := i32) a xs ⋆ R`, view as `array64`,
     execute an `i64` load + store via `fsteps`, view back as `array (t := i32)` and verify the
     loaded 64-bit value and updated `(lo, hi)` 32-bit array.
   * `store_u64_then_read_u32_lo_hi`: start with `array (t := i32) a xs`, view as `array64`,
     store an `i64` via `fsteps`, view back as `array (t := i32)`, and execute `i32` loads of
     `p[2 * idx]` and `p[2 * idx + 1]` via `fsteps`, verifying they read `u64ToU32Lo val` and
     `u64ToU32Hi val`.
4. Congruence-style 3-array scratch-buffer focus/unfocus tests using `array_i32_to_array64_sep` /
   `array64_to_array_i32_sep` and single-call `framecalc` for arbitrary `n : Nat`.
5. Axiom audit asserting all new theorems use `≤ {propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCArrayViewBridgeTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. Cell-level little-endian agreement -/

example : u32PairToU64 0x04030201#32 0x08070605#32 = 0x0807060504030201#64 := by decide
example : u64ToU32Lo 0x0807060504030201#64 = 0x04030201#32 := by decide
example : u64ToU32Hi 0x0807060504030201#64 = 0x08070605#32 := by decide
example :
    packU32ToU64 [0x04030201#32, 0x08070605#32, 0x0c0b0a09#32, 0x100f0e0d#32] =
      [0x0807060504030201#64, 0x100f0e0d0c0b0a09#64] := by decide
example :
    unpackU64ToU32 [0x0807060504030201#64, 0x100f0e0d0c0b0a09#64] =
      [0x04030201#32, 0x08070605#32, 0x0c0b0a09#32, 0x100f0e0d#32] := by decide

theorem concrete_cell_pair_eq_bytes (a : BitVec 64) :
    (cell (t := i32) a 0x04030201#32 ⋆ cell (t := i32) (a + 4) 0x08070605#32) =
      bytes a [1, 2, 3, 4, 5, 6, 7, 8] := by
  rw [cell_i32_pair_eq_cell64, cell64_eq_bytes]
  rfl

fc_budget 300 in
theorem sym_cell_pair_to_cell64 (a : BitVec 64) (lo hi : BitVec 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell (t := i32) a lo ⋆ cell (t := i32) (a + 4) hi ⋆ R) m) :
    (cell64 a (u32PairToU64 lo hi) ⋆ R) m := by
  rw [cell_i32_pair_eq_cell64] at hm
  exact hm

fc_budget 300 in
theorem sym_cell64_to_cell_pair (a v : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 a v ⋆ R) m) :
    (cell (t := i32) a (u64ToU32Lo v) ⋆ cell (t := i32) (a + 4) (u64ToU32Hi v) ⋆ R) m := by
  framecalc [cell64_eq_cell_i32_pair]

fc_budget 400 in
theorem sym_cell_pair_to_bytes (a : BitVec 64) (lo hi : BitVec 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell (t := i32) a lo ⋆ cell (t := i32) (a + 4) hi ⋆ R) m) :
    (bytes a (Int.toBytes 8 (u32PairToU64 lo hi).toInt) ⋆ R) m := by
  rw [cell_i32_pair_eq_cell64] at hm
  framecalc

/-! ## 2. Opt-in `framecalc` array view bridges -/

fc_budget 300 in
theorem fc_i32_to_u64_fwd (a : BitVec 64) (xs : List (BitVec 32)) (n : Nat)
    (hlen : xs.length = 2 * n) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    (array64 a (packU32ToU64 xs) ⋆ R) m := by
  framecalc [→ array_i32_to_array64]

fc_budget 300 in
theorem fc_u64_to_i32_fwd (a : BitVec 64) (ys : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array64 a ys ⋆ R) m) :
    (array (t := i32) a (unpackU64ToU32 ys) ⋆ R) m := by
  framecalc [→ array64_to_array_i32]

fc_budget 300 in
theorem fc_i32_to_u64_bwd (a : BitVec 64) (xs : List (BitVec 32)) (n : Nat)
    (hlen : xs.length = 2 * n) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ ys : List (BitVec 64), ys.length = n ∧ (array64 a ys ⋆ R) m := by
  framecalc [← array64_of_array_i32]

fc_budget 300 in
theorem fc_u64_to_i32_bwd (a : BitVec 64) (ys : List (BitVec 64)) (n : Nat)
    (hlen : ys.length = n) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array64 a ys ⋆ R) m) :
    ∃ xs : List (BitVec 32), xs.length = 2 * n ∧ (array (t := i32) a xs ⋆ R) m := by
  framecalc [← array_i32_of_array64]

fc_budget 300 in
theorem fc_i32_to_u64_eq (a : BitVec 64) (xs : List (BitVec 32))
    (heven : xs.length % 2 = 0) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    (array64 a (packU32ToU64 xs) ⋆ R) m := by
  framecalc [array_i32_eq_array64_pack]

fc_budget 300 in
theorem fc_u64_to_i32_eq (a : BitVec 64) (ys : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array64 a ys ⋆ R) m) :
    (array (t := i32) a (unpackU64ToU32 ys) ⋆ R) m := by
  framecalc [array64_eq_array_i32_unpack]

-- Opt-in guard: without passing `[→ array_i32_to_array64]`, plain `framecalc` does not fire it.
/-- framecalc: no hypothesis frames -/
#guard_msgs (substring := true) in
example (a : BitVec 64) (xs : List (BitVec 32)) (heven : xs.length % 2 = 0)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (array (t := i32) a xs ⋆ R) m) :
    (array64 a (packU32ToU64 xs) ⋆ R) m := by
  framecalc

/-! ## 3. End-to-end C0 `sym => fsteps` round-trip tests -/

c0_decl! view_mod "
u64 swap_u64_slot(u64 p_addr, u64 idx, u64 val) {
  u64 *p = (u64 *)p_addr;
  u64 old = p[idx];
  p[idx] = val;
  return old;
}

void store_u64_slot(u64 p_addr, u64 idx, u64 val) {
  u64 *p = (u64 *)p_addr;
  p[idx] = val;
}

void read_u32_lo_hi(u64 p_addr, u64 idx, u64 out_lo, u64 out_hi) {
  u32 *p = (u32 *)p_addr;
  *(u32 *)out_lo = p[idx * 2ULL];
  *(u32 *)out_hi = p[idx * 2ULL + 1ULL];
}
"

fc_budget 2500 in
theorem swap_u64_slot_on_i32_array (Γ : Env) (X : XPost) (a idx val : BitVec 64)
    (xs : List (BitVec 32)) (n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : xs.length = 2 * n)
    (hidx : idx.toNat < n)
    (hfit : idx.toNat * 8 < 2 ^ 64)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    Func.wp Γ swap_u64_slot_body (a, idx, val, ()) m
      (fun r m' =>
        r.1 = u32PairToU64
          (xs[2 * idx.toNat]'(by omega))
          (xs[2 * idx.toNat + 1]'(by omega)) ∧
        (array (t := i32) a
          ((xs.set (2 * idx.toNat) (u64ToU32Lo val)).set
            (2 * idx.toNat + 1) (u64ToU32Hi val)) ⋆ R) m') X := by
  have heven : xs.length % 2 = 0 := by rw [hlen, Nat.mul_mod_right]
  have hmul : (idx * 8#64).toNat = 8 * idx.toNat := by
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt hfit, Nat.mul_comm]
  have hdiv : (idx * 8#64).toNat / 8 = idx.toNat := by
    rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
  have hm64 : (array64 a (packU32ToU64 xs) ⋆ R) m := by
    framecalc [→ array_i32_to_array64]
  clear hm
  sym =>
  fsteps
  ftactic => refine ⟨?_, ?_⟩
  · tactic =>
      have hpack_lt : idx.toNat < (packU32ToU64 xs).length := by
        rw [packU32ToU64_length, hlen, Nat.mul_div_cancel_left _ (by decide)]
        exact hidx
      simp only [hdiv]
      exact packU32ToU64_getElem xs idx.toNat hpack_lt
  · ftactic =>
      rw [← unpackU64ToU32_packU32ToU64 xs heven, ← unpackU64ToU32_set, ← hdiv]
    framecalc [→ array64_to_array_i32]

fc_budget 5000 in
theorem read_u32_lo_hi_safe (Γ : Env) (X : XPost)
    (a idx out_lo out_hi : BitVec 64) (old_lo old_hi : BitVec 32)
    (ys32 : List (BitVec 32)) (n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : ys32.length = 2 * n)
    (hidx : idx.toNat < n)
    (hfit : idx.toNat * 8 + 4 < 2 ^ 64)
    (hm : (array (t := i32) a ys32 ⋆ cell (t := i32) out_lo old_lo ⋆
      cell (t := i32) out_hi old_hi ⋆ R) m) :
    Func.wp Γ read_u32_lo_hi_body (a, idx, out_lo, out_hi, ()) m
      (fun _ m' =>
        (array (t := i32) a ys32 ⋆
         cell (t := i32) out_lo (ys32[2 * idx.toNat]'(by omega)) ⋆
         cell (t := i32) out_hi (ys32[2 * idx.toNat + 1]'(by omega)) ⋆ R) m') X := by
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
  framecalc

fc_budget 3800 in
theorem store_u64_then_read_u32_lo_hi (Γ : Env) (X : XPost)
    (a idx val out_lo out_hi : BitVec 64) (old_lo old_hi : BitVec 32)
    (xs : List (BitVec 32)) (n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : xs.length = 2 * n)
    (hidx : idx.toNat < n)
    (hfit : idx.toNat * 8 + 4 < 2 ^ 64)
    (hm : (array (t := i32) a xs ⋆ cell (t := i32) out_lo old_lo ⋆
      cell (t := i32) out_hi old_hi ⋆ R) m) :
    Func.wp Γ store_u64_slot_body (a, idx, val, ()) m
      (fun _ m1 =>
        Func.wp Γ read_u32_lo_hi_body (a, idx, out_lo, out_hi, ()) m1
          (fun _ m2 =>
            (array (t := i32) a
              ((xs.set (2 * idx.toNat) (u64ToU32Lo val)).set
                (2 * idx.toNat + 1) (u64ToU32Hi val)) ⋆
             cell (t := i32) out_lo (u64ToU32Lo val) ⋆
             cell (t := i32) out_hi (u64ToU32Hi val) ⋆ R) m2) X) X := by
  have heven : xs.length % 2 = 0 := by rw [hlen, Nat.mul_mod_right]
  have hmul8 : (idx * 8#64).toNat = 8 * idx.toNat := by
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hdiv8 : (idx * 8#64).toNat / 8 = idx.toNat := by
    rw [hmul8, Nat.mul_div_cancel_left _ (by decide)]
  let xs' := (xs.set (2 * idx.toNat) (u64ToU32Lo val)).set (2 * idx.toNat + 1) (u64ToU32Hi val)
  have hxs'_len : xs'.length = 2 * n := by simp [xs', hlen]
  have hxs'_lo : xs'[2 * idx.toNat]'(by omega) = u64ToU32Lo val := by
    simp [xs', List.getElem_set_ne (by omega : 2 * idx.toNat + 1 ≠ 2 * idx.toNat),
      List.getElem_set_self]
  have hxs'_hi : xs'[2 * idx.toNat + 1]'(by omega) = u64ToU32Hi val := by
    simp [xs', List.getElem_set_self]
  have hread : ∀ m1,
      (array (t := i32) a xs' ⋆ cell (t := i32) out_lo old_lo ⋆
        cell (t := i32) out_hi old_hi ⋆ R) m1 →
      Func.wp Γ read_u32_lo_hi_body (a, idx, out_lo, out_hi, ()) m1
        (fun _ m2 =>
          (array (t := i32) a xs' ⋆
           cell (t := i32) out_lo (u64ToU32Lo val) ⋆
           cell (t := i32) out_hi (u64ToU32Hi val) ⋆ R) m2) X := fun m1 hm1 => by
    have h := read_u32_lo_hi_safe Γ X a idx out_lo out_hi old_lo old_hi xs' n R m1
      hxs'_len hidx hfit hm1
    rwa [hxs'_lo, hxs'_hi] at h
  have hm64 : (array64 a (packU32ToU64 xs) ⋆ cell (t := i32) out_lo old_lo ⋆
      cell (t := i32) out_hi old_hi ⋆ R) m := by
    framecalc [→ array_i32_to_array64]
  clear hm
  sym =>
  fsteps
  ftactic =>
    refine hread _ ?_
    dsimp only [xs']
    rw [← unpackU64ToU32_packU32ToU64 xs heven, ← unpackU64ToU32_set, ← hdiv8]
  framecalc [→ array64_to_array_i32]

/-! ## 4. Congruence-style 3-array scratch-buffer focus/unfocus tests -/

fc_budget 600 in
theorem focus_3_scratch_arrays {a1 a2 a3 : BitVec 64}
    {w1 w2 w3 : List (BitVec 32)} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : w1.length = 2 * n) (h2 : w2.length = 2 * n) (h3 : w3.length = 2 * n)
    (hm : (array (t := i32) a1 w1 ⋆ array (t := i32) a2 w2 ⋆
      array (t := i32) a3 w3 ⋆ R) m) :
    ∃ y1 y2 y3 : List (BitVec 64),
      y1.length = n ∧ y2.length = n ∧ y3.length = n ∧
      (array64 a1 y1 ⋆ array64 a2 y2 ⋆ array64 a3 y3 ⋆ R) m := by
  obtain ⟨y1, hy1, hm1⟩ := array_i32_to_array64_sep h1 (by framecalc :
    (array (t := i32) a1 w1 ⋆
      (array (t := i32) a2 w2 ⋆ array (t := i32) a3 w3 ⋆ R)) m)
  obtain ⟨y2, hy2, hm2⟩ := array_i32_to_array64_sep h2 (by framecalc :
    (array (t := i32) a2 w2 ⋆
      (array64 a1 y1 ⋆ array (t := i32) a3 w3 ⋆ R)) m)
  obtain ⟨y3, hy3, hm3⟩ := array_i32_to_array64_sep h3 (by framecalc :
    (array (t := i32) a3 w3 ⋆
      (array64 a1 y1 ⋆ array64 a2 y2 ⋆ R)) m)
  exact ⟨y1, y2, y3, hy1, hy2, hy3, by framecalc⟩

fc_budget 600 in
theorem unfocus_3_scratch_arrays {a1 a2 a3 : BitVec 64}
    {y1 y2 y3 : List (BitVec 64)} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : y1.length = n) (h2 : y2.length = n) (h3 : y3.length = n)
    (hm : (array64 a1 y1 ⋆ array64 a2 y2 ⋆ array64 a3 y3 ⋆ R) m) :
    ∃ w1 w2 w3 : List (BitVec 32),
      w1.length = 2 * n ∧ w2.length = 2 * n ∧ w3.length = 2 * n ∧
      (array (t := i32) a1 w1 ⋆ array (t := i32) a2 w2 ⋆
        array (t := i32) a3 w3 ⋆ R) m := by
  obtain ⟨w1, hw1, hm1⟩ := array64_to_array_i32_sep h1 (by framecalc :
    (array64 a1 y1 ⋆ (array64 a2 y2 ⋆ array64 a3 y3 ⋆ R)) m)
  obtain ⟨w2, hw2, hm2⟩ := array64_to_array_i32_sep h2 (by framecalc :
    (array64 a2 y2 ⋆ (array (t := i32) a1 w1 ⋆ array64 a3 y3 ⋆ R)) m)
  obtain ⟨w3, hw3, hm3⟩ := array64_to_array_i32_sep h3 (by framecalc :
    (array64 a3 y3 ⋆ (array (t := i32) a1 w1 ⋆ array (t := i32) a2 w2 ⋆ R)) m)
  exact ⟨w1, w2, w3, hw1, hw2, hw3, by framecalc⟩

fc_budget 650 in
theorem focus_3_scratch_arrays_fc {a1 a2 a3 : BitVec 64}
    {w1 w2 w3 : List (BitVec 32)} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : w1.length = 2 * n) (h2 : w2.length = 2 * n) (h3 : w3.length = 2 * n)
    (hm : (array (t := i32) a1 w1 ⋆ array (t := i32) a2 w2 ⋆
      array (t := i32) a3 w3 ⋆ R) m) :
    ∃ y1 y2 y3 : List (BitVec 64),
      y1.length = n ∧ y2.length = n ∧ y3.length = n ∧
      (array64 a1 y1 ⋆ array64 a2 y2 ⋆ array64 a3 y3 ⋆ R) m := by
  framecalc [← array64_of_array_i32]

fc_budget 500 in
theorem unfocus_3_scratch_arrays_fc {a1 a2 a3 : BitVec 64}
    {y1 y2 y3 : List (BitVec 64)} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : y1.length = n) (h2 : y2.length = n) (h3 : y3.length = n)
    (hm : (array64 a1 y1 ⋆ array64 a2 y2 ⋆ array64 a3 y3 ⋆ R) m) :
    ∃ w1 w2 w3 : List (BitVec 32),
      w1.length = 2 * n ∧ w2.length = 2 * n ∧ w3.length = 2 * n ∧
      (array (t := i32) a1 w1 ⋆ array (t := i32) a2 w2 ⋆
        array (t := i32) a3 w3 ⋆ R) m := by
  framecalc [← array_i32_of_array64]

/-! ## 5. Axiom audit (`≤ {propext, Classical.choice, Quot.sound}`) -/

open Lean in
run_meta do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name := #[
    ``LeanQbe.T.FC.u64ToU32Lo_u32PairToU64,
    ``LeanQbe.T.FC.u64ToU32Hi_u32PairToU64,
    ``LeanQbe.T.FC.u32PairToU64_lo_hi,
    ``LeanQbe.T.FC.packU32ToU64_length,
    ``LeanQbe.T.FC.unpackU64ToU32_length,
    ``LeanQbe.T.FC.packU32ToU64_unpackU64ToU32,
    ``LeanQbe.T.FC.unpackU64ToU32_packU32ToU64,
    ``LeanQbe.T.FC.packU32ToU64_getElem,
    ``LeanQbe.T.FC.unpackU64ToU32_getElem_even,
    ``LeanQbe.T.FC.unpackU64ToU32_getElem_odd,
    ``LeanQbe.T.FC.unpackU64ToU32_set,
    ``LeanQbe.T.FC.packU32ToU64_set,
    ``LeanQbe.T.FC.packU32ToU64_set_even,
    ``LeanQbe.T.FC.packU32ToU64_set_odd,
    ``LeanQbe.T.FC.packU32ToU64_append,
    ``LeanQbe.T.FC.unpackU64ToU32_append,
    ``LeanQbe.T.FC.toBytes8_eq_toBytes4_append,
    ``LeanQbe.T.FC.cell64_eq_cell_i32_pair,
    ``LeanQbe.T.FC.cell_i32_pair_eq_cell64,
    ``LeanQbe.T.FC.array_i32_eq_array64_pack,
    ``LeanQbe.T.FC.array64_eq_array_i32_unpack,
    ``LeanQbe.T.FC.array_i32_to_array64,
    ``LeanQbe.T.FC.array64_to_array_i32,
    ``LeanQbe.T.FC.array_i32_of_array64,
    ``LeanQbe.T.FC.array64_of_array_i32,
    ``LeanQbe.T.FC.array_i32_to_array64_sep,
    ``LeanQbe.T.FC.array64_to_array_i32_sep,
    ``swap_u64_slot_on_i32_array,
    ``read_u32_lo_hi_safe,
    ``store_u64_then_read_u32_lo_hi,
    ``focus_3_scratch_arrays,
    ``unfocus_3_scratch_arrays,
    ``focus_3_scratch_arrays_fc,
    ``unfocus_3_scratch_arrays_fc
  ]
  for nm in targets do
    let axs ← Lean.collectAxioms nm
    for ax in axs do
      if !allowed.contains ax then
        throwError "unexpected axiom `{ax}` in `{nm}`"

end FCArrayViewBridgeTest
