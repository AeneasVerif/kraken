/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.BlasKernels`: Verified WP Proofs for VerifiedSolver BLAS Kernels

Verifies the three core BLAS & residual kernels of `bwen_verified_solver.h` (`<= std3`):
1. `bwen_vsolv_dot_wp`: 4-way unrolled + tree-combined + tail FMA dot product supporting both
   aliased (`aPtr = bPtr`) and disjoint read-only inputs, with no-overflow finiteness,
   `2 * n * u64 * absDot + 2 * n * eta64` error bound, and nonnegativity preservation.
2. `bwen_vsolv_axpy_wp`: 4-way unrolled + tail FMA AXPY `dst[i] = fma(scale, src[i], dst[i])`.
3. `bwen_vsolv_refresh_residual_wp`: sparse-aware residual refresh `r = y - X * beta` calling
   `bwen_vsolv_axpy`, with per-row sequential FMA no-overflow finiteness and
   `2 * p * u64 * Mr + 2 * p * eta64` error bound.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlasKernels

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Pure Math, Nat/BitVec & Direct WP Micro-Helpers -/

private abbrev rangeFold := VecF64LoopKit.rangeFold

private theorem rangeFold_zero (f : Nat → Rat) : rangeFold f 0 = 0 :=
  VecF64LoopKit.rangeFold_zero f

private theorem rangeFold_succ (f : Nat → Rat) (k : Nat) :
    rangeFold f (k + 1) = rangeFold f k + f k :=
  VecF64LoopKit.rangeFold_succ f k

private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem nat_sub_add_lt {a b s : Nat} (hs : 0 < s) (h : a < b) : b - (a + s) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_add_of_pos_right hs)

private theorem nat_sub_mod_eq_mul_div (n m : Nat) : n - n % m = m * (n / m) :=
  Nat.sub_eq_of_eq_add (Nat.div_add_mod n m).symm

private theorem nat_sub_mod_mod (n m : Nat) : (n - n % m) % m = 0 := by
  rw [nat_sub_mod_eq_mul_div]; exact Nat.mul_mod_right m (n / m)

private theorem nat_mul_div_of_mod_zero {x m : Nat} (h : x % m = 0) : m * (x / m) = x := by
  have := Nat.div_add_mod x m; rwa [h, Nat.add_zero] at this

private theorem nat_add_le_of_lt_mod {i n m : Nat}
    (hlt : i < n) (hi : i % m = 0) (hn : n % m = 0) : i + m ≤ n := by
  have hiE := nat_mul_div_of_mod_zero hi
  have hnE := nat_mul_div_of_mod_zero hn
  have hdiv : i / m < n / m := by
    rcases Nat.lt_or_ge (i / m) (n / m) with h | hge
    · exact h
    · exact absurd hlt (Nat.not_lt.mpr (hiE ▸ hnE ▸ Nat.mul_le_mul_left m hge))
  have h := Nat.mul_le_mul_left m hdiv
  rwa [Nat.mul_succ, hiE, hnE] at h

private theorem nat_sub_mod_two_mul_le (n m : Nat) : n - n % (2 * m) ≤ n - n % m := by
  rw [nat_sub_mod_eq_mul_div, nat_sub_mod_eq_mul_div]
  have h : 2 * (n / (2 * m)) ≤ n / m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.le_div_iff_mul_le hm).mpr
        (by rw [Nat.mul_assoc, Nat.mul_comm (n / (2 * m)) m, ← Nat.mul_assoc]
            exact Nat.mul_div_le n (2 * m))
  have h1 : 2 * m * (n / (2 * m)) = m * (2 * (n / (2 * m))) := by
    rw [Nat.mul_comm 2 m, Nat.mul_assoc]
  rw [h1]
  exact Nat.mul_le_mul_left m h

private theorem nat_mod_of_two_mul_mod {x m : Nat} (h : x % (2 * m) = 0) : x % m = 0 := by
  have hx := nat_mul_div_of_mod_zero h
  rw [← hx, Nat.mul_comm 2 m, Nat.mul_assoc]
  exact Nat.mul_mod_right m _

private theorem nat_div_half_add1_le {x m : Nat} (hm : 0 < m)
    (hx : x % (2 * m) = 0) (hpos : 0 < x / (2 * m)) : x / (2 * m) + 1 ≤ x / m := by
  have hxE := nat_mul_div_of_mod_zero hx
  have h1 : 2 * m * (x / (2 * m)) = m * (2 * (x / (2 * m))) := by
    rw [Nat.mul_comm 2 m, Nat.mul_assoc]
  have heq : x = m * (2 * (x / (2 * m))) := hxE.symm.trans h1
  have hdiv : x / m = 2 * (x / (2 * m)) := by
    conv => lhs; rw [heq]
    exact Nat.mul_div_cancel_left _ hm
  have h2 : 2 * (x / (2 * m)) = x / (2 * m) + x / (2 * m) := Nat.two_mul _
  rw [hdiv, h2]
  exact Nat.add_le_add_left hpos _

private theorem nat_div_add_le_of_mul_ge {x m k : Nat} (hm : 4 ≤ m) (hk : k ≤ 3)
    (hx : x % m = 0) (hpos : 0 < x / m) : x / m + k ≤ x := by
  have hxE := nat_mul_div_of_mod_zero hx
  have h1 : x / m + k ≤ 4 * (x / m) := by
    have h3 : k ≤ 3 * (x / m) := Nat.le_trans hk (Nat.le_mul_of_pos_right 3 hpos)
    have h4 : x / m + 3 * (x / m) = 4 * (x / m) := by rw [Nat.add_comm, ← Nat.succ_mul]
    exact h4 ▸ Nat.add_le_add_left h3 (x / m)
  have h2 : 4 * (x / m) ≤ m * (x / m) := Nat.mul_le_mul_right (x / m) hm
  rw [hxE] at h2
  exact Nat.le_trans h1 h2

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem nat_div_pos_of_sub_mod {n m : Nat} (hm : 0 < m) (hle : m ≤ n) :
    0 < (n - n % m) / m := by
  rw [nat_sub_mod_eq_mul_div, Nat.mul_div_cancel_left _ hm]
  exact Nat.div_pos hle hm

private theorem nat_lt_pow64_of_lt58 {n : Nat} (h : n < 2 ^ 58) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem nat_add_lt_pow64 {i n k : Nat} (h : i + k ≤ n) (hn : n < 2 ^ 58) :
    i + k < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (nat_lt_pow64_of_lt58 hn)

private theorem nat_le_pow21_of_maxDim {n : Nat} (h : n ≤ bwenMaxDim) : n ≤ 2 ^ 21 :=
  Nat.le_trans h (by decide)

private theorem nat_lt_of_lt_succ_ne {a b : Nat} (h : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne

private theorem nat_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b :=
  Nat.le_sub_of_add_le h

private theorem nat_add_lt_of_add_le {i k l n : Nat} (h : i + k ≤ n) (hl : l < k) : i + l < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl i) h

private theorem lt_of_jnz_ult {a b : BitVec 64} {n : Nat}
    (hb : b.toNat = n) (hT : decide (a.toNat < b.toNat) = true) : a.toNat < n :=
  hb ▸ decide_eq_true_iff.mp hT

private theorem eq_of_le_of_not_ult {a b : BitVec 64} {n : Nat}
    (hb : b.toNat = n) (hle : a.toNat ≤ n)
    (hF : decide (a.toNat < b.toNat) = false) : a.toNat = n :=
  Nat.le_antisymm hle (Nat.not_lt.mp (hb ▸ (decide_eq_false_iff_not.mp hF)))

private theorem bv64_addr_idx (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem bv64_addr_idx_plus (base j : BitVec 64) (c : Nat) :
    base + j * 8#64 + BitVec.ofNat 64 (8 * c) = base + BitVec.ofNat 64 (8 * (j.toNat + c)) := by
  rw [bv64_addr_idx, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod, Nat.mul_add]

private theorem bv64_addr_idx_add (base j : BitVec 64) (c : Nat) (hc : j.toNat + c < 2 ^ 64) :
    base + (j + BitVec.ofNat 64 c) * 8#64 = base + BitVec.ofNat 64 (8 * (j.toNat + c)) := by
  have hc64 : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left c j.toNat) hc)]
  have hadd : (j + BitVec.ofNat 64 c).toNat = j.toNat + c := by
    rw [bv64_add_toNat j (BitVec.ofNat 64 c) (hc64.symm ▸ hc), hc64]
  exact (bv64_addr_idx base (j + BitVec.ofNat 64 c)).trans (by rw [hadd])

private theorem bv64_step_pow2_toNat {i : BitVec 64} {n s : Nat}
    (hs : 0 < s) (hlt : i.toNat < n) (hi : i.toNat % s = 0) (hn : n % s = 0)
    (hn58 : n < 2 ^ 58) :
    (i + BitVec.ofNat 64 s).toNat = i.toNat + s ∧
    i.toNat + s ≤ n ∧
    n - (i + BitVec.ofNat 64 s).toNat < n - i.toNat ∧
    (i + BitVec.ofNat 64 s).toNat % s = 0 := by
  have hle := nat_add_le_of_lt_mod hlt hi hn
  have hs64 : (BitVec.ofNat 64 s).toNat = s := by
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left s i.toNat) (nat_add_lt_pow64 hle hn58))]
  have hadd : (i + BitVec.ofNat 64 s).toNat = i.toNat + s := by
    rw [bv64_add_toNat i (BitVec.ofNat 64 s) (hs64.symm ▸ nat_add_lt_pow64 hle hn58), hs64]
  refine ⟨hadd, hle, hadd ▸ nat_sub_add_lt hs hlt, ?_⟩
  rw [hadd, Nat.add_mod, hi, Nat.mod_self, Nat.add_zero, Nat.zero_mod]

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

private theorem wp_join_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m', P xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', P xs m' →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) m') :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group P hbody hentry

private theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

private theorem wp_ld_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} (idx : Nat) (v : BitVec 64)
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * idx))
    (hi : idx < xs.length) (hv : xs[idx]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_ld_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} (idx : Nat)
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * idx))
    (hi : idx < xs.length) (hk : wp Γ Q X (k (xs.getD idx 0#64)) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨xs[idx]'hi, ha ▸ loadVal_array64 hi hm, getElem_eq_getD xs 0#64 hi rfl ▸ hk⟩

private theorem store_array64_f64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) :=
  store_array64 v hi h

private theorem wp_st_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {B R : Mem 64 → Prop} (idx : Nat)
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ B ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * idx))
    (hi : idx < xs.length)
    (hk : ∀ m', (array64 base (xs.set idx v.val) ⋆ B ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64_f64 v.val hi (sep2_1 hm)
  ⟨ha ▸ hok, hk _ (sep2_1_back (ha ▸ hst))⟩

private theorem wp_ld_vecF64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {d : Nat} {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} (off : Nat)
    {a : Arg Val i64} {k : Val (Ty.vec d f64) → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * off))
    (hb : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hk : wp Γ Q X (k (vecF64OfList d ((xs.drop off).take (2 ^ d)))) m) :
    wp Γ Q X (.load (Ty.vec d f64) a k) m := by
  have hm' : (array64 (base + BitVec.ofNat 64 (8 * off)) ((xs.drop off).take (2 ^ d)) ⋆
      ((array64 base (xs.take off) ⋆
        array64 (base + BitVec.ofNat 64 (8 * (off + 2 ^ d))) (xs.drop (off + 2 ^ d))) ⋆ R)) m := by
    rw [array64_slice_out base xs off (2 ^ d) hb, sep_assoc] at hm; exact hm
  have hlen : ((xs.drop off).take (2 ^ d)).length = 2 ^ d := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (Nat.le_sub_of_add_le' hb)
  exact head_wp_load_vecF64 ha hm' hlen hw hk

private theorem wp_st_vecF64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {d : Nat} {base : BitVec 64} {xs : List (BitVec 64)} {B R : Mem 64 → Prop} (off : Nat)
    {v : Arg Val (Ty.vec d f64)} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ B ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * off))
    (hb : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hk : ∀ m',
      (array64 base (xs.take off ++ vecF64ToList d v.val ++ xs.drop (off + 2 ^ d)) ⋆ B ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  have hm0 := sep2_1 hm
  have hm' : (array64 (base + BitVec.ofNat 64 (8 * off)) ((xs.drop off).take (2 ^ d)) ⋆
      ((array64 base (xs.take off) ⋆
        array64 (base + BitVec.ofNat 64 (8 * (off + 2 ^ d))) (xs.drop (off + 2 ^ d))) ⋆
        (B ⋆ R))) m := by
    rw [array64_slice_out base xs off (2 ^ d) hb, sep_assoc] at hm0; exact hm0
  have hlen : ((xs.drop off).take (2 ^ d)).length = 2 ^ d := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (Nat.le_sub_of_add_le' hb)
  refine head_wp_store_vecF64 rfl ha hm' hlen hw fun m' hm'' => hk m' ?_
  rw [← sep_assoc, array64_slice_in base xs (vecF64ToList d v.val) off (2 ^ d) hb
    (vecF64ToList_length d v.val)] at hm''
  exact sep2_1_back hm''

private theorem rangeFold_nonneg {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i) :
    ∀ k : Nat, 0 ≤ rangeFold f k
  | 0 => by rw [rangeFold_zero]; decide
  | k + 1 => by
    rw [rangeFold_succ]; have := rangeFold_nonneg hf k; have := hf k; grind

private theorem rangeFold_abs_le (f : Nat → Rat) :
    ∀ k : Nat,
      0 ≤ rangeFold (fun i => (f i).abs) k ∧
      (rangeFold f k).abs ≤ rangeFold (fun i => (f i).abs) k
  | 0 => by rw [rangeFold_zero, rangeFold_zero]; decide
  | k + 1 => by
    obtain ⟨hnn, habs⟩ := rangeFold_abs_le f k
    rw [rangeFold_succ, rangeFold_succ]
    have h1 := rat_abs_nonneg (f k)
    have h2 := rat_abs_add_le (rangeFold f k) (f k)
    exact ⟨by grind, by grind⟩

private theorem rangeFold_mono_nonneg {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i) :
    ∀ {a b : Nat}, a ≤ b → rangeFold f a ≤ rangeFold f b := by
  intro a b hab
  induction hab with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    rw [rangeFold_succ]; have := hf m; grind

private theorem rangeFold_four_lanes (f : Nat → Rat) :
    ∀ q : Nat,
      rangeFold f (4 * q) =
        (rangeFold (fun k => f (4 * k)) q + rangeFold (fun k => f (4 * k + 1)) q) +
        (rangeFold (fun k => f (4 * k + 2)) q + rangeFold (fun k => f (4 * k + 3)) q)
  | 0 => by simp only [Nat.mul_zero, rangeFold_zero]; grind
  | q + 1 => by
    rw [Nat.mul_succ,
      rangeFold_succ, rangeFold_succ, rangeFold_succ, rangeFold_succ,
      rangeFold_four_lanes f q,
      rangeFold_succ (fun k => f (4 * k)) q,
      rangeFold_succ (fun k => f (4 * k + 1)) q,
      rangeFold_succ (fun k => f (4 * k + 2)) q,
      rangeFold_succ (fun k => f (4 * k + 3)) q]
    grind

private theorem ratPow_one_add_u64_ge_one (d : Nat) : 1 ≤ ratPow (1 + u64) d := by
  have h := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.zero_le d)
  rwa [ratPow_zero] at h

private theorem fmaEtaCoeff_le_succ {u : Rat} (hu : 0 ≤ u) (k : Nat) :
    fmaEtaCoeff u k ≤ fmaEtaCoeff u (k + 1) := by
  change fmaEtaCoeff u k ≤ (1 + u) * fmaEtaCoeff u k + 1
  have hnn := fmaEtaCoeff_nonneg hu k
  have hm := Rat.mul_nonneg hu hnn
  grind

private theorem fma_acc_step {aBit bBit sOld sNew : BitVec 64}
    {E0 A0 c0 bound : Rat} {d0 n : Nat}
    (hn : n ≤ bwenMaxDim) (hd : d0 ≤ n)
    (hc0_le : c0 ≤ 2 * (n : Rat))
    (haF : f64IsFinite aBit = true) (hbF : f64IsFinite bBit = true)
    (hsOldF : f64IsFinite sOld = true)
    (hA0 : 0 ≤ A0) (hE0 : E0.abs ≤ A0)
    (hPrev : (f64ValRat sOld - E0).abs ≤ (ratPow (1 + u64) d0 - 1) * A0 + c0 * eta64)
    (hA1_le : A0 + (f64ValRat aBit * f64ValRat bBit).abs ≤ bound)
    (hBound : 2 * bound + 2 * (n : Rat) * eta64 < pow2Z 900)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d aBit) (unpackFloat .d bBit) (unpackFloat .d sOld)) sNew) :
    sNew = f64Fma aBit bBit sOld ∧
    f64IsFinite sNew = true ∧
    (f64ValRat sNew - (E0 + f64ValRat aBit * f64ValRat bBit)).abs ≤
      (ratPow (1 + u64) (d0 + 1) - 1) * (A0 + (f64ValRat aBit * f64ValRat bBit).abs) +
      ((1 + u64) * c0 + 1) * eta64 ∧
    (0 ≤ f64ValRat aBit * f64ValRat bBit → 0 ≤ f64ValRat sOld → 0 ≤ f64ValRat sNew) := by
  obtain ⟨hNotNan, hNO⟩ := ffma_nearestOrOverflow haF hbF hsOldF
  have hEq : sNew = f64Fma aBit bBit sOld := floatResultRel_eq_pack_of_res_not_nan hRel hNotNan
  have hd21 : d0 ≤ 2 ^ 21 := Nat.le_trans hd (nat_le_pow21_of_maxDim hn)
  have hpow2 : ratPow (1 + u64) d0 ≤ 2 := ratPow_one_add_u64_le_two hd21
  have hpow1 : 1 ≤ ratPow (1 + u64) d0 := ratPow_one_add_u64_ge_one d0
  have hsAbs : (f64ValRat sOld).abs ≤ ratPow (1 + u64) d0 * A0 + c0 * eta64 := by
    have h1 := rat_abs_add_le (f64ValRat sOld - E0) E0
    rw [show f64ValRat sOld - E0 + E0 = f64ValRat sOld by grind] at h1; grind
  have hxAbs : (f64ValRat aBit * f64ValRat bBit + f64ValRat sOld).abs < f64ValRat ivMaxFinP := by
    have h1 := rat_abs_add_le (f64ValRat aBit * f64ValRat bBit) (f64ValRat sOld)
    have h2 := Rat.mul_le_mul_of_nonneg_right hpow1
      (rat_abs_nonneg (f64ValRat aBit * f64ValRat bBit))
    have hA1_nn : 0 ≤ A0 + (f64ValRat aBit * f64ValRat bBit).abs := by
      have := rat_abs_nonneg (f64ValRat aBit * f64ValRat bBit); grind
    have h3 := Rat.mul_le_mul_of_nonneg_right hpow2 hA1_nn
    have h4 := Rat.mul_le_mul_of_nonneg_right hc0_le (Rat.le_of_lt eta64_pos)
    have h5 := pow2Z_900_lt_maxFinP
    grind
  have hFin : f64IsFinite sNew = true :=
    hEq ▸ f64IsFinite_of_nearestOrOverflow_lt hNO hxAbs
  have hMix := ffma_mixedRnErr haF hbF hsOldF (hEq ▸ hFin)
  have hErr := fmaStep_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos) hA0 hE0 hPrev
    (hEq ▸ hMix)
  refine ⟨hEq, hFin, hErr, fun h1 h2 => ?_⟩
  rw [hEq]
  exact ffma_nonneg_of_nonneg haF hbF hsOldF (hEq ▸ hFin) (by grind)

private theorem fadd_acc_combine {sL sR sNew : BitVec 64}
    {EL ER AL AR cL cR bound : Rat} {d n : Nat}
    (hn : n ≤ bwenMaxDim) (hd : d ≤ n)
    (hAL : 0 ≤ AL) (hAR : 0 ≤ AR) (hEL : EL.abs ≤ AL) (hER : ER.abs ≤ AR)
    (hcSum : cL + cR ≤ 2 * (n : Rat))
    (hsLF : f64IsFinite sL = true) (hsRF : f64IsFinite sR = true)
    (hL : (f64ValRat sL - EL).abs ≤ (ratPow (1 + u64) d - 1) * AL + cL * eta64)
    (hR : (f64ValRat sR - ER).abs ≤ (ratPow (1 + u64) d - 1) * AR + cR * eta64)
    (hABound : AL + AR ≤ bound)
    (hBound : 2 * bound + 2 * (n : Rat) * eta64 < pow2Z 900)
    (hRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d sL) (unpackFloat .d sR)) sNew) :
    sNew = f64Add sL sR ∧
    f64IsFinite sNew = true ∧
    (f64ValRat sNew - (EL + ER)).abs ≤
      (ratPow (1 + u64) (d + 1) - 1) * (AL + AR) + (1 + u64) * (cL + cR) * eta64 ∧
    (0 ≤ f64ValRat sL → 0 ≤ f64ValRat sR → 0 ≤ f64ValRat sNew) := by
  obtain ⟨hNotNan, hNO⟩ := fadd_nearestOrOverflow hsLF hsRF
  have hEq : sNew = f64Add sL sR := floatResultRel_eq_pack_of_res_not_nan hRel hNotNan
  have hd21 : d ≤ 2 ^ 21 := Nat.le_trans hd (nat_le_pow21_of_maxDim hn)
  have hpow2 : ratPow (1 + u64) d ≤ 2 := ratPow_one_add_u64_le_two hd21
  have hsLAbs : (f64ValRat sL).abs ≤ ratPow (1 + u64) d * AL + cL * eta64 := by
    have h1 := rat_abs_add_le (f64ValRat sL - EL) EL
    rw [show f64ValRat sL - EL + EL = f64ValRat sL by grind] at h1; grind
  have hsRAbs : (f64ValRat sR).abs ≤ ratPow (1 + u64) d * AR + cR * eta64 := by
    have h1 := rat_abs_add_le (f64ValRat sR - ER) ER
    rw [show f64ValRat sR - ER + ER = f64ValRat sR by grind] at h1; grind
  have hxAbs : (f64ValRat sL + f64ValRat sR).abs < f64ValRat ivMaxFinP := by
    have h1 := rat_abs_add_le (f64ValRat sL) (f64ValRat sR)
    have h2 := Rat.mul_le_mul_of_nonneg_right hpow2 (by grind : 0 ≤ AL + AR)
    have h3 := Rat.mul_le_mul_of_nonneg_right hcSum (Rat.le_of_lt eta64_pos)
    have h4 := pow2Z_900_lt_maxFinP
    grind
  have hFin : f64IsFinite sNew = true :=
    hEq ▸ f64IsFinite_of_nearestOrOverflow_lt hNO hxAbs
  have hRelErr := fadd_exact_subnormal_relErr hsLF hsRF (hEq ▸ hFin)
  have hComb := fmaAdd_combine_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos)
    hAL hAR hEL hER hL hR (hEq ▸ hRelErr)
  rw [Nat.max_self] at hComb
  refine ⟨hEq, hFin, hComb, fun h1 h2 => ?_⟩
  rw [hEq]
  exact fadd_nonneg_of_nonneg hsLF hsRF (hEq ▸ hFin) h1 h2

private theorem bv64_measure_sub1 {x : BitVec 64} {n : Nat}
    (hlt : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 ∧ (x + 1).toNat ≤ n ∧ n - (x + 1).toNat < n - x.toNat := by
  have h1 := bv64_add1_toNat x (Nat.lt_of_le_of_lt hlt hn)
  exact ⟨h1, h1 ▸ hlt, h1 ▸ nat_sub_succ_lt hlt⟩

private theorem bv64_measure_sub4 {x : BitVec 64} {n : Nat}
    (hlt : x.toNat < n - n % 4) (hmod : x.toNat % 4 = 0) (hn : n < 2 ^ 64) :
    (x + 4).toNat = x.toNat + 4 ∧ x.toNat + 3 < n ∧
    (n - n % 4) - (x + 4).toNat < (n - n % 4) - x.toNat ∧
    (x + 4).toNat ≤ n - n % 4 ∧ (x + 4).toNat % 4 = 0 := by
  have hle4 := nat_add_le_of_lt_mod hlt hmod (nat_sub_mod_mod n 4)
  have hleN := Nat.le_trans hle4 (Nat.sub_le n (n % 4))
  have h4 := bv64_add_toNat x 4 (Nat.lt_of_le_of_lt hleN hn)
  have h4c : (4 : BitVec 64).toNat = 4 := rfl
  rw [h4c] at h4
  refine ⟨h4, hleN, h4 ▸ nat_sub_add_lt (by decide) hlt, h4 ▸ hle4, ?_⟩
  rw [h4, Nat.add_mod, hmod]

/-! ## 2. `bwen_vsolv_dot_wp` -/

private def dotTerm (as bs : List (BitVec 64)) (idx : Nat) : Rat :=
  f64ValRat (as.getD idx 0#64) * f64ValRat (bs.getD idx 0#64)

private def DotGood (as bs : List (BitVec 64)) (n : Nat) : Prop :=
  n ≤ bwenMaxDim ∧
  (∀ i : Fin n,
    f64IsFinite (as.getD i.val 0#64) = true ∧ f64IsFinite (bs.getD i.val 0#64) = true) ∧
  2 * finSum (fun i : Fin n => (dotTerm as bs i.val).abs) +
    2 * (n : Rat) * eta64 < pow2Z 900

private theorem dotGood_absDot_eq {as bs : List (BitVec 64)} {n : Nat} :
    finSum (fun i : Fin n => (dotTerm as bs i.val).abs) =
      rangeFold (fun k => (dotTerm as bs k).abs) n :=
  finSum_eq_foldl_range _ _ (fun _ => rfl)

private def vsolvDotTailInv (as bs : List (BitVec 64)) (n : Nat)
    (s j : BitVec 64) : Prop :=
  j.toNat ≤ n ∧
  (DotGood as bs n →
    let f := dotTerm as bs
    let E := rangeFold f j.toNat
    let A := rangeFold (fun k => (f k).abs) j.toNat
    f64IsFinite s = true ∧
    (∃ (d : Nat) (c : Rat),
      d ≤ j.toNat ∧ 0 ≤ c ∧ c ≤ (j.toNat : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat s - E).abs ≤ (ratPow (1 + u64) d - 1) * A + c * eta64) ∧
    ((∀ idx : Fin n, 0 ≤ f idx.val) → 0 ≤ f64ValRat s))

private theorem vsolvDot_tail_step {as bs : List (BitVec 64)} {n : Nat}
    {sOld sNew j : BitVec 64} (hjLt : j.toNat < n)
    (hInv : vsolvDotTailInv as bs n sOld j)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD j.toNat 0#64))
      (unpackFloat .d (bs.getD j.toNat 0#64))
      (unpackFloat .d sOld)) sNew)
    (hj1 : (j + 1#64).toNat = j.toNat + 1) :
    vsolvDotTailInv as bs n sNew (j + 1#64) := by
  rcases hInv with ⟨_, hGoodImp⟩
  refine ⟨hj1 ▸ hjLt, fun hGood => ?_⟩
  obtain ⟨hsOldF, ⟨d, c, hdLe, hcNN, hcLe, hErr⟩, hNN⟩ := hGoodImp hGood
  rcases hGood with ⟨hnM, hFinAll, hBd⟩
  rw [dotGood_absDot_eq] at hBd
  have hFinJ := hFinAll ⟨j.toNat, hjLt⟩
  have hEA := rangeFold_abs_le (dotTerm as bs) j.toNat
  have hdLeN : d ≤ n := Nat.le_trans hdLe (Nat.le_of_lt hjLt)
  have hd21 : d ≤ 2 ^ 21 := Nat.le_trans hdLeN (nat_le_pow21_of_maxDim hnM)
  have hpow2 : ratPow (1 + u64) d ≤ 2 := ratPow_one_add_u64_le_two hd21
  have hc2n : c ≤ 2 * (n : Rat) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hpow2 (Rat.natCast_nonneg (a := j.toNat))
    have h2 : (j.toNat : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt hjLt)
    grind
  have hA1Le : rangeFold (fun k => (dotTerm as bs k).abs) j.toNat +
      (f64ValRat (as.getD j.toNat 0#64) * f64ValRat (bs.getD j.toNat 0#64)).abs ≤
      rangeFold (fun k => (dotTerm as bs k).abs) n := by
    have heq : rangeFold (fun k => (dotTerm as bs k).abs) (j.toNat + 1) =
        rangeFold (fun k => (dotTerm as bs k).abs) j.toNat +
          (f64ValRat (as.getD j.toNat 0#64) * f64ValRat (bs.getD j.toNat 0#64)).abs :=
      rangeFold_succ (fun k => (dotTerm as bs k).abs) j.toNat
    rw [← heq]
    exact rangeFold_mono_nonneg (fun k => rat_abs_nonneg (dotTerm as bs k)) hjLt
  have hSt := fma_acc_step hnM hdLeN hc2n hFinJ.1 hFinJ.2 hsOldF
    hEA.1 hEA.2 hErr hA1Le hBd hRel
  have hcNextNN : 0 ≤ (1 + u64) * c + 1 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64) hcNN; grind
  have hcNextLe : (1 + u64) * c + 1 ≤
      ((j + 1#64).toNat : Rat) * ratPow (1 + u64) (d + 1) := by
    rw [hj1, Rat.natCast_add, ratPow_succ (1 + u64) d]
    have h1 := Rat.mul_le_mul_of_nonneg_left hcLe (by have := u64_pos; grind : 0 ≤ 1 + u64)
    have hge1 := ratPow_one_add_u64_ge_one (d + 1)
    rw [ratPow_succ (1 + u64) d] at hge1
    grind
  refine ⟨hSt.2.1, ⟨d + 1, (1 + u64) * c + 1, hj1 ▸ Nat.succ_le_succ hdLe, hcNextNN, hcNextLe, ?_⟩,
    fun hNNAll => hSt.2.2.2 (hNNAll ⟨j.toNat, hjLt⟩) (hNN hNNAll)⟩
  rw [hj1, rangeFold_succ (dotTerm as bs) j.toNat,
    rangeFold_succ (fun k => (dotTerm as bs k).abs) j.toNat]
  exact hSt.2.2.1

private theorem vsolvDot_finish {as bs : List (BitVec 64)} {n : Nat} {s j : BitVec 64}
    (hjEq : j.toNat = n) (hInv : vsolvDotTailInv as bs n s j) :
    n ≤ bwenMaxDim →
    (∀ i : Fin n,
      f64IsFinite (as.getD i.val 0#64) = true ∧ f64IsFinite (bs.getD i.val 0#64) = true) →
    let aVec : RVec n := fun i => f64ValRat (as.getD i.val 0#64)
    let bVec : RVec n := fun i => f64ValRat (bs.getD i.val 0#64)
    let absDot := finSum (fun i : Fin n => (aVec i * bVec i).abs)
    2 * absDot + 2 * (n : Rat) * eta64 < pow2Z 900 →
    f64IsFinite s = true ∧
    (f64ValRat s - dot aVec bVec).abs ≤
      2 * (n : Rat) * u64 * absDot + 2 * (n : Rat) * eta64 ∧
    ((∀ i : Fin n, 0 ≤ aVec i * bVec i) → 0 ≤ f64ValRat s) := by
  intro hnM hFinAll aVec bVec absDot hBd
  have hGood : DotGood as bs n := ⟨hnM, hFinAll, hBd⟩
  obtain ⟨hsF, ⟨d, c, hdLe, _, hcLe, hErr⟩, hNN⟩ := hInv.2 hGood
  rw [hjEq] at hdLe hcLe hErr
  have hdotEq : dot aVec bVec = rangeFold (dotTerm as bs) n :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  have habsEq : absDot = rangeFold (fun k => (dotTerm as bs k).abs) n :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  have hAbsNN : 0 ≤ absDot := (habsEq ▸ rangeFold_abs_le (dotTerm as bs) n).1
  have hn21 : n ≤ 2 ^ 21 := nat_le_pow21_of_maxDim hnM
  have hd21 : d ≤ 2 ^ 21 := Nat.le_trans hdLe hn21
  have hpowLe : ratPow (1 + u64) d - 1 ≤ 2 * (n : Rat) * u64 := by
    have h1 := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) hdLe
    have h2 := ratPow_one_add_u64_sub_one_le hn21
    grind
  have hc2n : c ≤ 2 * (n : Rat) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (ratPow_one_add_u64_le_two hd21)
      (Rat.natCast_nonneg (a := n))
    grind
  have hm1 := Rat.mul_le_mul_of_nonneg_right hpowLe hAbsNN
  have hm2 := Rat.mul_le_mul_of_nonneg_right hc2n (Rat.le_of_lt eta64_pos)
  rw [← hdotEq, ← habsEq] at hErr
  exact ⟨hsF, by grind, hNN⟩

private theorem fma_c_eta_step_s {u : Rat} (hu : 0 ≤ u) {c : Rat} {k d : Nat}
    (hc : c ≤ (k : Rat) * ratPow (1 + u) d) :
    (1 + u) * c + 1 ≤ ((k + 1 : Nat) : Rat) * ratPow (1 + u) (d + 1) := by
  have h1 : 1 ≤ ratPow (1 + u) (d + 1) := by
    have := ratPow_mono_of_ge_one (by grind : 1 ≤ 1 + u) (Nat.zero_le (d + 1))
    rwa [ratPow_zero] at this
  have h2 := Rat.mul_le_mul_of_nonneg_left hc (by grind : 0 ≤ 1 + u)
  rw [show (1 + u) * ((k : Rat) * ratPow (1 + u) d) =
      (k : Rat) * ratPow (1 + u) (d + 1) by rw [ratPow_succ]; grind] at h2
  rw [Rat.natCast_add]; grind

private theorem fma_lane_step_s {aBit bBit sOld sNew : BitVec 64}
    {E0 A0 c0 : Rat} {d0 : Nat}
    (hA0 : 0 ≤ A0) (hE0 : E0.abs ≤ A0)
    (hsRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d aBit) (unpackFloat .d bBit) (unpackFloat .d sOld)) sNew)
    (hsNewF : f64IsFinite sNew = true)
    (hPrev : f64IsFinite sOld = true →
      (f64ValRat sOld - E0).abs ≤ (ratPow (1 + u64) d0 - 1) * A0 + c0 * eta64) :
    f64IsFinite aBit = true ∧ f64IsFinite bBit = true ∧ f64IsFinite sOld = true ∧
    (f64ValRat sNew - (E0 + f64ValRat aBit * f64ValRat bBit)).abs ≤
      (ratPow (1 + u64) (d0 + 1) - 1) * (A0 + (f64ValRat aBit * f64ValRat bBit).abs) +
      ((1 + u64) * c0 + 1) * eta64 := by
  have hsEq : sNew = f64Fma aBit bBit sOld := (floatResultRel_eq_pack_of_finite hsRel hsNewF).2
  obtain ⟨haF, hbF, hsOldF⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hsNewF)
  have hstep := fmaStep_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos) hA0 hE0 (hPrev hsOldF)
    (hsEq ▸ ffma_mixedRnErr haF hbF hsOldF (hsEq ▸ hsNewF))
  exact ⟨haF, hbF, hsOldF, hstep⟩

private def dotSoundTailInv (as bs : List (BitVec 64)) (n : Nat) (s i : BitVec 64) : Prop :=
  i.toNat ≤ n ∧
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  let faA : Nat → Rat := fun k => (fa k).abs
  f64IsFinite s = true →
    (∀ k, k < i.toNat →
      f64IsFinite (as.getD k 0#64) = true ∧ f64IsFinite (bs.getD k 0#64) = true) ∧
    ∃ d c_eta, d ≤ i.toNat ∧ c_eta ≤ (i.toNat : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat s - rangeFold fa i.toNat).abs ≤
        (ratPow (1 + u64) d - 1) * rangeFold faA i.toNat + c_eta * eta64

private theorem dotSoundTailInv_step {as bs : List (BitVec 64)} {n : Nat} {s s' i : BitVec 64}
    (hiLt : i.toNat < n) (hn58 : n < 2 ^ 58)
    (hinv : dotSoundTailInv as bs n s i)
    (hs' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s)) s') :
    dotSoundTailInv as bs n s' (i + 1#64) := by
  rcases hinv with ⟨hiLe, hfinPrev⟩
  have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
    bv64_add1_toNat i (nat_add_lt_pow64 hiLt hn58)
  refine ⟨hi1 ▸ hiLt, fun hsf' => ?_⟩
  have hsEq : s' = f64Fma (as.getD i.toNat 0#64) (bs.getD i.toNat 0#64) s :=
    (floatResultRel_eq_pack_of_finite hs' hsf').2
  obtain ⟨haF, hbF, hsf⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hsf')
  obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hfinPrev hsf
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  have hB := rangeFold_abs_le fa i.toNat
  have hS := fma_lane_step_s hB.1 hB.2 hs' hsf' (fun _ => hbd)
  refine ⟨fun k hk => ?_, d + 1, (1 + u64) * c_eta + 1, hi1 ▸ Nat.succ_le_succ hd,
    by rw [hi1]; exact fma_c_eta_step_s (Rat.le_of_lt u64_pos) hc, ?_⟩
  · rw [hi1] at hk
    by_cases hlt : k < i.toNat
    · exact hfinK k hlt
    · obtain rfl : k = i.toNat := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.not_lt.mp hlt)
      exact ⟨haF, hbF⟩
  · rw [hi1, rangeFold_succ, rangeFold_succ]; exact hS.2.2.2

private theorem dotSoundTailInv_finish {as bs : List (BitVec 64)} {n : Nat} {s j : BitVec 64}
    (hjEq : j.toNat = n) (hinv : dotSoundTailInv as bs n s j) :
    f64IsFinite s = true →
      (∀ i : Fin n,
        f64IsFinite (as.getD i.val 0#64) = true ∧ f64IsFinite (bs.getD i.val 0#64) = true) ∧
      let aVec : RVec n := fun i => f64ValRat (as.getD i.val 0#64)
      let bVec : RVec n := fun i => f64ValRat (bs.getD i.val 0#64)
      ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat s - dot aVec bVec).abs ≤
          (ratPow (1 + u64) d - 1) * finSum (fun i => (aVec i * bVec i).abs) + c_eta * eta64 := by
  intro hsf
  obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hinv.2 hsf
  rw [hjEq] at hfinK hd hc hbd
  have hdotEq : dot (fun i : Fin n => f64ValRat (as.getD i.val 0#64))
      (fun i : Fin n => f64ValRat (bs.getD i.val 0#64)) =
      rangeFold (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) n :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  have habsEq : finSum (fun i : Fin n =>
      (f64ValRat (as.getD i.val 0#64) * f64ValRat (bs.getD i.val 0#64)).abs) =
      rangeFold (fun k => (f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)).abs) n :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  rw [← hdotEq, ← habsEq] at hbd
  exact ⟨fun i => hfinK i.val i.isLt, d, c_eta, hd, hc, hbd⟩

private abbrev zeroV4 : Val (Ty.vec 2 f64) := ((0#64, 0#64), (0#64, 0#64))
private abbrev zeroV8 : Val (Ty.vec 3 f64) := (zeroV4, zeroV4)

private theorem pairLane_zeroV8 : VecF64LoopKit.pairLane 3 zeroV8 zeroV8 = fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, hl => nomatch Nat.not_lt.mpr (Nat.le_add_left 16 _) hl

private theorem pairLane_zeroV4 : VecF64LoopKit.pairLane 2 zeroV4 zeroV4 = fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | _ + 8, hl => nomatch Nat.not_lt.mpr (Nat.le_add_left 8 _) hl

private theorem lane_splatV4 (x : BitVec 64) (l : Fin 4) :
    lane 2 (((x, x), (x, x)) : Val (Ty.vec 2 f64)) l.val = x := by
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, hl => nomatch Nat.not_lt.mpr (Nat.le_add_left 4 _) hl

private theorem lane_splatV8 (x : BitVec 64) (l : Fin 8) :
    lane 3 ((((x, x), (x, x)), ((x, x), (x, x))) : Val (Ty.vec 3 f64)) l.val = x := by
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | _ + 8, hl => nomatch Nat.not_lt.mpr (Nat.le_add_left 8 _) hl

private theorem vecFmaTreeInv_to_dotInv_nL {L depth nL nL2 : Nat}
    {as bs : List (BitVec 64)} {laneVal : Fin L → BitVec 64} {i : BitVec 64}
    (hnL : nL ≤ nL2) (hd : depth ≤ i.toNat / L)
    (h : VecF64LoopKit.VecFmaTreeInv L depth as bs nL laneVal i) :
    VecF64LoopKit.VecFmaDotInv L as bs nL2 laneVal i := by
  have h1 := VecF64LoopKit.vecFmaTreeInv_mono hd h
  exact ⟨h1.1, Nat.le_trans h1.2.1 hnL, h1.2.2⟩

private theorem rangeFold_lane_le_full_gen {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i)
    {L l q n : Nat} (hl : l < L) (hq : L * q ≤ n) :
    rangeFold (fun k => f (L * k + l)) q ≤ rangeFold f n := by
  induction q generalizing n with
  | zero => rw [rangeFold_zero]; exact rangeFold_nonneg hf n
  | succ q ih =>
    rw [rangeFold_succ]
    have h1 : rangeFold (fun k => f (L * k + l)) q ≤ rangeFold f (L * q) :=
      ih (Nat.le_refl _)
    have h2 : rangeFold f (L * q) + f (L * q + l) ≤ rangeFold f (L * (q + 1)) := by
      have hle1 : rangeFold f (L * q) ≤ rangeFold f (L * q + l) :=
        rangeFold_mono_nonneg hf (Nat.le_add_right _ _)
      have hle2 : rangeFold f (L * q + l + 1) ≤ rangeFold f (L * (q + 1)) :=
        rangeFold_mono_nonneg hf (Nat.mul_succ L q ▸ Nat.add_le_add_left hl (L * q))
      rw [rangeFold_succ] at hle2; grind
    have h3 : rangeFold f (L * (q + 1)) ≤ rangeFold f n := rangeFold_mono_nonneg hf hq
    grind

/-- Width-polymorphic forward no-overflow + error + nonnegativity invariant for `bwen_vsolv_dot`. -/
private def VecVsolvDotTreeInv (L depth : Nat) (as bs : List (BitVec 64)) (n nL : Nat)
    (laneVal : Fin L → BitVec 64) (i : BitVec 64) : Prop :=
  0 < L ∧ i.toNat ≤ nL ∧ nL ≤ n ∧ i.toNat % L = 0 ∧ depth ≤ i.toNat ∧
  let q := i.toNat / L
  let f := dotTerm as bs
  (i.toNat = 0 → ∀ l : Fin L, laneVal l = 0#64) ∧
  (DotGood as bs n →
    ∀ l : Fin L,
      f64IsFinite (laneVal l) = true ∧
      (∃ c : Rat, 0 ≤ c ∧ c ≤ (q : Rat) * ratPow (1 + u64) depth ∧
        (f64ValRat (laneVal l) - rangeFold (fun k => f (L * k + l.val)) q).abs ≤
          (ratPow (1 + u64) depth - 1) * rangeFold (fun k => (f (L * k + l.val)).abs) q +
          c * eta64) ∧
      ((∀ idx : Fin n, 0 ≤ f idx.val) → 0 ≤ f64ValRat (laneVal l)))

private abbrev VecVsolvDotInv (L : Nat) (as bs : List (BitVec 64)) (n nL : Nat)
    (laneVal : Fin L → BitVec 64) (i : BitVec 64) : Prop :=
  VecVsolvDotTreeInv L (i.toNat / L) as bs n nL laneVal i

private theorem vecVsolvDotInv_init {L : Nat} (hL : 0 < L)
    (as bs : List (BitVec 64)) (n nL : Nat) (hnL : nL ≤ n) :
    VecVsolvDotInv L as bs n nL (fun _ => 0#64) 0#64 := by
  refine ⟨hL, Nat.zero_le _, hnL, Nat.zero_mod _, Nat.div_le_self _ _,
    fun _ _ => rfl, fun _ _ => ?_⟩
  refine ⟨f64IsFinite_zero, ⟨0, by decide, by simp [ratPow_zero], ?_⟩,
    fun _ => by rw [f64ValRat_zero]; decide⟩
  simp [rangeFold_zero, f64ValRat_zero, ratPow_zero]; grind

private theorem vecVsolvDotTreeInv_mono {L d1 d2 n nL nL2 : Nat}
    {as bs : List (BitVec 64)} {laneVal : Fin L → BitVec 64} {i : BitVec 64}
    (hnL : nL ≤ nL2) (hnL2 : nL2 ≤ n) (hd : d1 ≤ d2) (hd2 : d2 ≤ i.toNat)
    (hInv : VecVsolvDotTreeInv L d1 as bs n nL laneVal i) :
    VecVsolvDotTreeInv L d2 as bs n nL2 laneVal i := by
  rcases hInv with ⟨hL, hiLe, _, hiMod, _, hz0, hGoodImp⟩
  refine ⟨hL, Nat.le_trans hiLe hnL, hnL2, hiMod, hd2, hz0, fun hGood l => ?_⟩
  obtain ⟨hf, ⟨c, hc0, hcLe, hbd⟩, hnn⟩ := hGoodImp hGood l
  have hpow : ratPow (1 + u64) d1 ≤ ratPow (1 + u64) d2 :=
    ratPow_mono_of_ge_one (by have := u64_pos; grind) hd
  have hAnn := (rangeFold_abs_le (fun k => dotTerm as bs (L * k + l.val)) (i.toNat / L)).1
  have hc2 : ((i.toNat / L : Nat) : Rat) * ratPow (1 + u64) d1 ≤
      ((i.toNat / L : Nat) : Rat) * ratPow (1 + u64) d2 :=
    Rat.mul_le_mul_of_nonneg_left hpow Rat.natCast_nonneg
  have hterm : (ratPow (1 + u64) d1 - 1) *
      rangeFold (fun k => (dotTerm as bs (L * k + l.val)).abs) (i.toNat / L) ≤
      (ratPow (1 + u64) d2 - 1) *
      rangeFold (fun k => (dotTerm as bs (L * k + l.val)).abs) (i.toNat / L) :=
    Rat.mul_le_mul_of_nonneg_right (by grind) hAnn
  exact ⟨hf, ⟨c, hc0, Rat.le_trans hcLe hc2, by grind⟩, hnn⟩

private theorem vecVsolvDotInv_step_lanes {k n nL : Nat} {as bs : List (BitVec 64)}
    {laneOld laneNew : Fin (2 ^ k) → BitVec 64} {i : BitVec 64}
    (hk : k ≤ 63) (hiLt : i.toNat < nL) (hnLMod : nL % 2 ^ k = 0) (hnL64 : nL < 2 ^ 64)
    (hInv : VecVsolvDotInv (2 ^ k) as bs n nL laneOld i)
    (hRel : ∀ l : Fin (2 ^ k), floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD (i.toNat + l.val) 0#64))
      (unpackFloat .d (bs.getD (i.toNat + l.val) 0#64))
      (unpackFloat .d (laneOld l))) (laneNew l)) :
    VecVsolvDotInv (2 ^ k) as bs n nL laneNew (i + BitVec.ofNat 64 (2 ^ k)) := by
  rcases hInv with ⟨hLpos, hiLe, hnLle, hiMod, _, _, hGoodImp⟩
  have hnLeq : nL - nL % 2 ^ k = nL := by rw [hnLMod, Nat.sub_zero]
  have hmeas := bv64_measure_sub_pow2 hk (hnLeq.symm ▸ hiLt) hiMod hnL64
  rw [hnLeq] at hmeas
  obtain ⟨hiAdd, hiAddLeN, _, hiAddLe, hiAddMod⟩ := hmeas
  have hqStep : (i + BitVec.ofNat 64 (2 ^ k)).toNat / 2 ^ k = i.toNat / 2 ^ k + 1 := by
    rw [hiAdd, Nat.add_div_right _ hLpos]
  have hLq : 2 ^ k * (i.toNat / 2 ^ k) = i.toNat := nat_mul_div_of_mod_zero hiMod
  refine ⟨hLpos, hiAddLe, hnLle, hiAddMod, Nat.div_le_self _ _,
    fun h0 => absurd (hiAdd ▸ h0) (Nat.ne_of_gt (Nat.add_pos_right _ hLpos)), fun hGood l => ?_⟩
  obtain ⟨hOldF, ⟨c, hc0, hcLe, hbd⟩, hnn⟩ := hGoodImp hGood l
  rcases hGood with ⟨hnM, hFinAll, hBd⟩
  rw [dotGood_absDot_eq] at hBd
  let q := i.toNat / 2 ^ k
  have hiStepLeN : i.toNat + 2 ^ k ≤ n := Nat.le_trans hiAddLeN hnLle
  have hidx : 2 ^ k * q + l.val < n := hLq.symm ▸ nat_add_lt_of_add_le hiStepLeN l.isLt
  have hFinIdx := hFinAll ⟨2 ^ k * q + l.val, hidx⟩
  have hEA := rangeFold_abs_le (fun m => dotTerm as bs (2 ^ k * m + l.val)) q
  have hqLeN : q ≤ n := Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans hiLe hnLle)
  have hq21 : q ≤ 2 ^ 21 := Nat.le_trans hqLeN (nat_le_pow21_of_maxDim hnM)
  have hpow2 : ratPow (1 + u64) q ≤ 2 := ratPow_one_add_u64_le_two hq21
  have hc2n : c ≤ 2 * (n : Rat) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hpow2 (Rat.natCast_nonneg (a := q))
    have h2 : (q : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hqLeN
    grind
  have hA1Le : rangeFold (fun m => (dotTerm as bs (2 ^ k * m + l.val)).abs) q +
      (f64ValRat (as.getD (2 ^ k * q + l.val) 0#64) *
        f64ValRat (bs.getD (2 ^ k * q + l.val) 0#64)).abs ≤
      rangeFold (fun m => (dotTerm as bs m).abs) n := by
    change rangeFold (fun m => (dotTerm as bs (2 ^ k * m + l.val)).abs) q +
      (dotTerm as bs (2 ^ k * q + l.val)).abs ≤ _
    rw [← rangeFold_succ (fun m => (dotTerm as bs (2 ^ k * m + l.val)).abs) q]
    exact rangeFold_lane_le_full_gen (fun m => rat_abs_nonneg (dotTerm as bs m)) l.isLt
      (by dsimp only [q]; rw [Nat.mul_succ, hLq]; exact hiStepLeN)
  have hrl := hRel l; rw [← hLq] at hrl
  have hSt := fma_acc_step hnM hqLeN hc2n hFinIdx.1 hFinIdx.2 hOldF
    hEA.1 hEA.2 hbd hA1Le hBd hrl
  have hu1 : (0 : Rat) ≤ 1 + u64 := by have := u64_pos; grind
  have hcNext0 : 0 ≤ (1 + u64) * c + 1 := by
    have := Rat.mul_nonneg hu1 hc0; grind
  have hcNextLe : (1 + u64) * c + 1 ≤ ((q + 1 : Nat) : Rat) * ratPow (1 + u64) (q + 1) := by
    have h1 : 1 ≤ ratPow (1 + u64) (q + 1) := by
      have := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.zero_le (q + 1))
      rwa [ratPow_zero] at this
    have h2 := Rat.mul_le_mul_of_nonneg_left hcLe hu1
    rw [show (1 + u64) * ((q : Rat) * ratPow (1 + u64) q) =
        (q : Rat) * ratPow (1 + u64) (q + 1) by rw [ratPow_succ]; grind] at h2
    rw [Rat.natCast_add]; grind
  rw [hqStep]
  refine ⟨hSt.2.1, ⟨(1 + u64) * c + 1, hcNext0, hcNextLe, ?_⟩,
    fun hNN => hSt.2.2.2 (hNN ⟨2 ^ k * q + l.val, hidx⟩) (hnn hNN)⟩
  rw [rangeFold_succ (fun m => dotTerm as bs (2 ^ k * m + l.val)) q,
    rangeFold_succ (fun m => (dotTerm as bs (2 ^ k * m + l.val)).abs) q]
  exact hSt.2.2.1

private theorem vecVsolvDotInv_step1 {d n nL : Nat} {as bs : List (BitVec 64)}
    {va vb acc acc' : Val (Ty.vec d f64)} {i : BitVec 64}
    (hd : d ≤ 63) (hiLt : i.toNat < nL) (hnLMod : nL % 2 ^ d = 0) (hnL64 : nL < 2 ^ 64)
    (hInv : VecVsolvDotInv (2 ^ d) as bs n nL (fun l => lane d acc l.val) i)
    (hRel : vecFloatRel3 UnpackedFloat.fma d va vb acc acc')
    (hva : ∀ l : Fin (2 ^ d), lane d va l.val = as.getD (i.toNat + l.val) 0#64)
    (hvb : ∀ l : Fin (2 ^ d), lane d vb l.val = bs.getD (i.toNat + l.val) 0#64) :
    VecVsolvDotInv (2 ^ d) as bs n nL (fun l => lane d acc' l.val)
      (i + BitVec.ofNat 64 (2 ^ d)) := by
  refine vecVsolvDotInv_step_lanes hd hiLt hnLMod hnL64 hInv fun l => ?_
  have h := vecFloatRel3_lane UnpackedFloat.fma d va vb acc acc' hRel l.val
  rwa [hva l, hvb l] at h

private theorem vecVsolvDotInv_step2 {d n nL : Nat} {as bs : List (BitVec 64)}
    {va0 vb0 acc0 acc0' va1 vb1 acc1 acc1' : Val (Ty.vec d f64)} {i : BitVec 64}
    (hd : d + 1 ≤ 63) (hiLt : i.toNat < nL) (hnLMod : nL % 2 ^ (d + 1) = 0) (hnL64 : nL < 2 ^ 64)
    (hInv : VecVsolvDotInv (2 ^ (d + 1)) as bs n nL (VecF64LoopKit.pairLane d acc0 acc1) i)
    (hRel0 : vecFloatRel3 UnpackedFloat.fma d va0 vb0 acc0 acc0')
    (hRel1 : vecFloatRel3 UnpackedFloat.fma d va1 vb1 acc1 acc1')
    (hva0 : ∀ l : Fin (2 ^ d), lane d va0 l.val = as.getD (i.toNat + l.val) 0#64)
    (hvb0 : ∀ l : Fin (2 ^ d), lane d vb0 l.val = bs.getD (i.toNat + l.val) 0#64)
    (hva1 : ∀ l : Fin (2 ^ d), lane d va1 l.val = as.getD (i.toNat + 2 ^ d + l.val) 0#64)
    (hvb1 : ∀ l : Fin (2 ^ d), lane d vb1 l.val = bs.getD (i.toNat + 2 ^ d + l.val) 0#64) :
    VecVsolvDotInv (2 ^ (d + 1)) as bs n nL (VecF64LoopKit.pairLane d acc0' acc1')
      (i + BitVec.ofNat 64 (2 ^ (d + 1))) := by
  refine vecVsolvDotInv_step_lanes hd hiLt hnLMod hnL64 hInv fun l => ?_
  unfold VecF64LoopKit.pairLane
  by_cases hlt : l.val < 2 ^ d
  · simp only [hlt, ↓reduceIte]
    have h := vecFloatRel3_lane UnpackedFloat.fma d va0 vb0 acc0 acc0' hRel0 l.val
    rwa [hva0 ⟨l.val, hlt⟩, hvb0 ⟨l.val, hlt⟩] at h
  · simp only [hlt, ↓reduceIte]
    have hge : 2 ^ d ≤ l.val := Nat.not_lt.mp hlt
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    have hlt1 : l.val - 2 ^ d < 2 ^ d := Nat.sub_lt_left_of_lt_add hge (hpow ▸ l.isLt)
    have h := vecFloatRel3_lane UnpackedFloat.fma d va1 vb1 acc1 acc1' hRel1 (l.val - 2 ^ d)
    have hidx : i.toNat + 2 ^ d + (l.val - 2 ^ d) = i.toNat + l.val := by
      rw [Nat.add_assoc, Nat.add_sub_of_le hge]
    rw [hva1 ⟨l.val - 2 ^ d, hlt1⟩, hvb1 ⟨l.val - 2 ^ d, hlt1⟩, hidx] at h
    exact h

private theorem vecVsolvDotTreeInv_halve {k depth n nL : Nat} {as bs : List (BitVec 64)}
    {vLo vHi vSum : Val (Ty.vec k f64)} {i : BitVec 64}
    (hdNext : depth + 1 ≤ i.toNat)
    (hInv : VecVsolvDotTreeInv (2 ^ (k + 1)) depth as bs n nL (VecF64LoopKit.pairLane k vLo vHi) i)
    (hRel : vecFloatRel2 UnpackedFloat.add k vLo vHi vSum) :
    VecVsolvDotTreeInv (2 ^ k) (depth + 1) as bs n nL (fun l => lane k vSum l.val) i := by
  rcases hInv with ⟨_, hiLe, hnLle, hiMod, hdLe, hz0, hGoodImp⟩
  have hpowPos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpowAdd : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [hpow2, Nat.two_mul]
  have hdiv : 2 ^ (k + 1) * (i.toNat / 2 ^ (k + 1)) = i.toNat := nat_mul_div_of_mod_zero hiMod
  have heq : i.toNat = 2 ^ k * (2 * (i.toNat / 2 ^ (k + 1))) := by rw [← hdiv, hpow2]; grind
  have hiModK : i.toNat % 2 ^ k = 0 := by rw [heq, Nat.mul_mod_right]
  have hq2 : i.toNat / 2 ^ k = 2 * (i.toNat / 2 ^ (k + 1)) := by
    conv => lhs; rw [heq]
    exact Nat.mul_div_cancel_left _ hpowPos
  refine ⟨hpowPos, hiLe, hnLle, hiModK, hdNext, ?_, fun hGood l => ?_⟩
  · intro hi0 l
    have hloLt : l.val < 2 ^ (k + 1) := hpowAdd ▸ Nat.lt_of_lt_of_le l.isLt (Nat.le_add_right _ _)
    have hhiLt : 2 ^ k + l.val < 2 ^ (k + 1) := hpowAdd ▸ Nat.add_lt_add_left l.isLt (2 ^ k)
    have hlo : lane k vLo l.val = 0#64 := by
      simpa [VecF64LoopKit.pairLane, l.isLt] using hz0 hi0 ⟨l.val, hloLt⟩
    have hhi : lane k vHi l.val = 0#64 := by
      have hnot : ¬(2 ^ k + l.val < 2 ^ k) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      simpa [VecF64LoopKit.pairLane, hnot, Nat.add_sub_cancel_left] using
        hz0 hi0 ⟨2 ^ k + l.val, hhiLt⟩
    have hr := vecFloatRel2_lane UnpackedFloat.add k vLo vHi vSum hRel l.val
    rw [hlo, hhi] at hr
    exact (floatResultRel_eq_pack_of_res_not_nan hr (by decide)).trans (by decide)
  · let q := i.toNat / 2 ^ (k + 1)
    let f := dotTerm as bs
    have hloLt : l.val < 2 ^ (k + 1) := hpowAdd ▸ Nat.lt_of_lt_of_le l.isLt (Nat.le_add_right _ _)
    have hhiLt : 2 ^ k + l.val < 2 ^ (k + 1) := hpowAdd ▸ Nat.add_lt_add_left l.isLt (2 ^ k)
    obtain ⟨hloF, ⟨cLo, hcLo0, hcLoLe, hbdLo⟩, hnnLo⟩ := hGoodImp hGood ⟨l.val, hloLt⟩
    obtain ⟨hhiF, ⟨cHi, hcHi0, hcHiLe, hbdHi⟩, hnnHi⟩ := hGoodImp hGood ⟨2 ^ k + l.val, hhiLt⟩
    have hnot : ¬(2 ^ k + l.val < 2 ^ k) := Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp only [VecF64LoopKit.pairLane, l.isLt, ↓reduceIte] at hloF hbdLo hnnLo
    simp only [VecF64LoopKit.pairLane, hnot, ↓reduceIte,
      Nat.add_sub_cancel_left] at hhiF hbdHi hnnHi
    rcases hGood with ⟨hnM, _, hBd⟩
    rw [dotGood_absDot_eq] at hBd
    have hB0 := rangeFold_abs_le (fun m => f (2 ^ (k + 1) * m + l.val)) q
    have hB1 := rangeFold_abs_le (fun m => f (2 ^ (k + 1) * m + (2 ^ k + l.val))) q
    have hdLeN : depth ≤ n := Nat.le_trans hdLe (Nat.le_trans hiLe hnLle)
    have hd21 : depth ≤ 2 ^ 21 := Nat.le_trans hdLeN (nat_le_pow21_of_maxDim hnM)
    have hpowD2 : ratPow (1 + u64) depth ≤ 2 := ratPow_one_add_u64_le_two hd21
    have h2kQ : 2 ^ k * (2 * q) ≤ n := heq ▸ Nat.le_trans hiLe hnLle
    have h2qLeN : 2 * q ≤ n :=
      Nat.le_trans (Nat.le_mul_of_pos_left (2 * q) hpowPos) h2kQ
    have h2c : cLo + cHi ≤ 2 * (n : Rat) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hpowD2 (Rat.natCast_nonneg (a := q))
      have h2 : (2 * q : Rat) ≤ (n : Rat) := by
        have := Rat.natCast_le_natCast.mpr h2qLeN
        rwa [Rat.natCast_mul] at this
      grind
    have hE : rangeFold (fun m => f (2 ^ (k + 1) * m + l.val)) q +
        rangeFold (fun m => f (2 ^ (k + 1) * m + (2 ^ k + l.val))) q =
        rangeFold (fun m => f (2 ^ k * m + l.val)) (2 * q) := by
      have h := VecF64LoopKit.rangeFold_halve f (2 ^ k) l.val q
      rw [← hpow2] at h; exact h
    have hA : rangeFold (fun m => (f (2 ^ (k + 1) * m + l.val)).abs) q +
        rangeFold (fun m => (f (2 ^ (k + 1) * m + (2 ^ k + l.val))).abs) q =
        rangeFold (fun m => (f (2 ^ k * m + l.val)).abs) (2 * q) := by
      have h := VecF64LoopKit.rangeFold_halve (fun m => (f m).abs) (2 ^ k) l.val q
      rw [← hpow2] at h; exact h
    have hALe : rangeFold (fun m => (f (2 ^ k * m + l.val)).abs) (2 * q) ≤
        rangeFold (fun m => (f m).abs) n :=
      rangeFold_lane_le_full_gen (fun m => rat_abs_nonneg (f m)) l.isLt h2kQ
    have hr := vecFloatRel2_lane UnpackedFloat.add k vLo vHi vSum hRel l.val
    have hC := fadd_acc_combine hnM hdLeN hB0.1 hB1.1 hB0.2 hB1.2 h2c
      hloF hhiF hbdLo hbdHi (by rw [hA]; exact hALe) hBd hr
    have hu1 : (0 : Rat) ≤ 1 + u64 := by have := u64_pos; grind
    refine ⟨hC.2.1, ⟨(1 + u64) * (cLo + cHi), Rat.mul_nonneg hu1 (by grind), ?_, ?_⟩,
      fun hNN => hC.2.2.2 (hnnLo hNN) (hnnHi hNN)⟩
    · rw [hq2, Rat.natCast_mul]
      have hsum : cLo + cHi ≤ ((2 : Nat) : Rat) * (q : Rat) * ratPow (1 + u64) depth := by grind
      have hmul := Rat.mul_le_mul_of_nonneg_left hsum hu1
      rw [ratPow_succ]; grind
    · rw [hq2]
      change (f64ValRat (lane k vSum l.val) -
          rangeFold (fun m => f (2 ^ k * m + l.val)) (2 * q)).abs ≤
        (ratPow (1 + u64) (depth + 1) - 1) *
          rangeFold (fun m => (f (2 ^ k * m + l.val)).abs) (2 * q) + _
      rw [← hE, ← hA]; exact hC.2.2.1

private theorem vecVsolvDotTreeInv4_to_tail {depth n nL : Nat} {as bs : List (BitVec 64)}
    {v : Val (Ty.vec 2 f64)} {a01 a23 r i : BitVec 64}
    (hd2 : 0 < i.toNat → depth + 2 ≤ i.toNat)
    (hInv : VecVsolvDotTreeInv 4 depth as bs n nL (fun l => lane 2 v l.val) i)
    (h01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (lane 2 v 0)) (unpackFloat .d (lane 2 v 1))) a01)
    (h23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (lane 2 v 2)) (unpackFloat .d (lane 2 v 3))) a23)
    (hr : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a01) (unpackFloat .d a23)) r) :
    vsolvDotTailInv as bs n r i := by
  rcases hInv with ⟨_, hiLe, hnLle, hiMod, hdLe, hz0, hGoodImp⟩
  have hiLeN : i.toNat ≤ n := Nat.le_trans hiLe hnLle
  refine ⟨hiLeN, fun hGood => ?_⟩
  by_cases hi0 : i.toNat = 0
  · have h0 : lane 2 v 0 = 0#64 := hz0 hi0 ⟨0, by decide⟩
    have h1 : lane 2 v 1 = 0#64 := hz0 hi0 ⟨1, by decide⟩
    have h2 : lane 2 v 2 = 0#64 := hz0 hi0 ⟨2, by decide⟩
    have h3 : lane 2 v 3 = 0#64 := hz0 hi0 ⟨3, by decide⟩
    rw [h0, h1] at h01; rw [h2, h3] at h23
    have ha01 : a01 = 0#64 :=
      (floatResultRel_eq_pack_of_res_not_nan h01 (by decide)).trans (by decide)
    have ha23 : a23 = 0#64 :=
      (floatResultRel_eq_pack_of_res_not_nan h23 (by decide)).trans (by decide)
    rw [ha01, ha23] at hr
    have hr0 : r = 0#64 := (floatResultRel_eq_pack_of_res_not_nan hr (by decide)).trans (by decide)
    subst hr0
    refine ⟨f64IsFinite_zero, ⟨0, 0, Nat.zero_le _, by decide, by rw [ratPow_zero]; grind, ?_⟩,
      fun _ => by rw [f64ValRat_zero]; decide⟩
    rw [hi0, rangeFold_zero, rangeFold_zero, f64ValRat_zero, ratPow_zero]
    rw [show (0 : Rat) - 0 = 0 by grind, show (0 : Rat).abs = 0 by decide]; grind
  · have hd2' : depth + 2 ≤ i.toNat := hd2 (Nat.pos_of_ne_zero hi0)
    let q := i.toNat / 4
    have h4q : i.toNat = 4 * q := (nat_mul_div_of_mod_zero hiMod).symm
    let f := dotTerm as bs
    obtain ⟨h0F, ⟨c0, hc00, hc0Le, hbd0⟩, hnn0⟩ := hGoodImp hGood ⟨0, by decide⟩
    obtain ⟨h1F, ⟨c1, hc10, hc1Le, hbd1⟩, hnn1⟩ := hGoodImp hGood ⟨1, by decide⟩
    obtain ⟨h2F, ⟨c2, hc20, hc2Le, hbd2⟩, hnn2⟩ := hGoodImp hGood ⟨2, by decide⟩
    obtain ⟨h3F, ⟨c3, hc30, hc3Le, hbd3⟩, hnn3⟩ := hGoodImp hGood ⟨3, by decide⟩
    rcases hGood with ⟨hnM, _, hBd⟩
    rw [dotGood_absDot_eq] at hBd
    have hB0 := rangeFold_abs_le (fun m => f (4 * m + 0)) q
    have hB1 := rangeFold_abs_le (fun m => f (4 * m + 1)) q
    have hB2 := rangeFold_abs_le (fun m => f (4 * m + 2)) q
    have hB3 := rangeFold_abs_le (fun m => f (4 * m + 3)) q
    have hS4 := rangeFold_four_lanes f q
    have hA4 := rangeFold_four_lanes (fun m => (f m).abs) q
    have h4qLeN : 4 * q ≤ n := h4q ▸ hiLeN
    have hA4Le : rangeFold (fun m => (f m).abs) (4 * q) ≤ rangeFold (fun m => (f m).abs) n :=
      rangeFold_mono_nonneg (fun m => rat_abs_nonneg (f m)) h4qLeN
    have hd1LeN : depth + 1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_succ _) hd2') hiLeN
    have hdLeN : depth ≤ n := Nat.le_trans (Nat.le_succ _) hd1LeN
    have hd21 : depth ≤ 2 ^ 21 := Nat.le_trans hdLeN (nat_le_pow21_of_maxDim hnM)
    have hd1_21 : depth + 1 ≤ 2 ^ 21 := Nat.le_trans hd1LeN (nat_le_pow21_of_maxDim hnM)
    have hpowD2 : ratPow (1 + u64) depth ≤ 2 := ratPow_one_add_u64_le_two hd21
    have hpowD1_2 : ratPow (1 + u64) (depth + 1) ≤ 2 := ratPow_one_add_u64_le_two hd1_21
    have hu1 : (0 : Rat) ≤ 1 + u64 := by have := u64_pos; grind
    have h4qR : (4 * q : Rat) ≤ (n : Rat) := by
      have := Rat.natCast_le_natCast.mpr h4qLeN
      rwa [Rat.natCast_mul] at this
    have hqR : (q : Rat) * ratPow (1 + u64) depth ≤ 2 * (q : Rat) := by
      have := Rat.mul_le_mul_of_nonneg_left hpowD2 (Rat.natCast_nonneg (a := q)); grind
    have hC01 := fadd_acc_combine hnM hdLeN hB0.1 hB1.1 hB0.2 hB1.2 (by grind)
      h0F h1F hbd0 hbd1 (by rw [hA4] at hA4Le; simp only [Nat.add_zero] at *; grind) hBd h01
    have hC23 := fadd_acc_combine hnM hdLeN hB2.1 hB3.1 hB2.2 hB3.2 (by grind)
      h2F h3F hbd2 hbd3 (by rw [hA4] at hA4Le; grind) hBd h23
    have h4c : (1 + u64) * (c0 + c1) + (1 + u64) * (c2 + c3) ≤ 2 * (n : Rat) := by
      have hsum : c0 + c1 + (c2 + c3) ≤ (4 : Rat) * (q : Rat) * ratPow (1 + u64) depth := by grind
      have hm1 := Rat.mul_le_mul_of_nonneg_left hsum hu1
      have hpow1 : (1 + u64) * ((4 : Rat) * (q : Rat) * ratPow (1 + u64) depth) =
          (4 * q : Rat) * ratPow (1 + u64) (depth + 1) := by rw [ratPow_succ]; grind
      have hm2 := Rat.mul_le_mul_of_nonneg_left hpowD1_2 (show (0 : Rat) ≤ 4 * (q : Rat) by
        have := Rat.natCast_nonneg (a := q); grind)
      grind
    have hCAll := fadd_acc_combine hnM hd1LeN
      (by grind) (by grind)
      (Rat.le_trans (rat_abs_add_le _ _) (by grind))
      (Rat.le_trans (rat_abs_add_le _ _) (by grind))
      h4c hC01.2.1 hC23.2.1 hC01.2.2.1 hC23.2.2.1
      (by simp only [Nat.add_zero]; rw [← hA4]; exact hA4Le) hBd hr
    have hcOutNN : 0 ≤ (1 + u64) * ((1 + u64) * (c0 + c1) + (1 + u64) * (c2 + c3)) :=
      Rat.mul_nonneg hu1 (by
        have := Rat.mul_nonneg hu1 (by grind : 0 ≤ c0 + c1)
        have := Rat.mul_nonneg hu1 (by grind : 0 ≤ c2 + c3); grind)
    have hcOutLe : (1 + u64) * ((1 + u64) * (c0 + c1) + (1 + u64) * (c2 + c3)) ≤
        (i.toNat : Rat) * ratPow (1 + u64) (depth + 1 + 1) := by
      have hsum : c0 + c1 + (c2 + c3) ≤ (4 : Rat) * (q : Rat) * ratPow (1 + u64) depth := by grind
      have hm1 := Rat.mul_le_mul_of_nonneg_left hsum hu1
      have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 hu1
      have hiR : (i.toNat : Rat) = (4 : Rat) * (q : Rat) := by rw [h4q, Rat.natCast_mul]; rfl
      rw [hiR, ratPow_succ (1 + u64) (depth + 1), ratPow_succ (1 + u64) depth]; grind
    refine ⟨hCAll.2.1, ⟨depth + 1 + 1, _, hd2', hcOutNN, hcOutLe, ?_⟩,
      fun hNN => hCAll.2.2.2 (hC01.2.2.2 (hnn0 hNN) (hnn1 hNN)) (hC23.2.2.2 (hnn2 hNN) (hnn3 hNN))⟩
    rw [h4q, hS4, hA4]; simp only [Nat.add_zero] at hCAll; exact hCAll.2.2.1

private c0_subexpr! vsolvDotTier1Sub from bwen_vsolv_dot_body at
  [to_group, entry, to_jnz, jnzT]

private c0_subexpr! vsolvDotTier2Sub from bwen_vsolv_dot_body at
  [to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! vsolvDotTier3Sub from bwen_vsolv_dot_body at
  [to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private theorem bwen_vsolv_dot_tier1_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {aPtr bPtr n : BitVec 64} {as bs : List (BitVec 64)}
    {Ra Rb : Mem 64 → Prop} {mem : Mem 64}
    {Jtail : Cont [f64, i64]}
    (hasL : as.length = n.toNat) (hbsL : bs.length = n.toNat) (hn58 : n.toNat < 2 ^ 58)
    (hn256 : 256 ≤ n.toNat)
    (hRa : (array64 aPtr as ⋆ Ra) mem) (hRb : (array64 bPtr bs ⋆ Rb) mem)
    (hJtail : ∀ (s i : BitVec 64),
      vsolvDotTailInv as bs n.toNat s i →
      dotSoundTailInv as bs n.toNat s i →
      Jtail (s, i, ()) mem) :
    wp Γ Q X (vsolvDotTier1Sub aPtr bPtr n (Jtail, ())) mem := by
  unfold vsolvDotTier1Sub
  have hn16Eq : (n &&& 18446744073709551600#64).toNat = n.toNat - n.toNat % 16 :=
    bv64_and_not_pow2_sub1_toNat 4 (by decide) n
  have hn8Eq : (n &&& 18446744073709551608#64).toNat = n.toNat - n.toNat % 8 :=
    bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  let n16 := n.toNat - n.toNat % 16
  let n8 := n.toNat - n.toNat % 8
  have hn16Le : n16 ≤ n.toNat := Nat.sub_le _ _
  have hn8Le : n8 ≤ n.toNat := Nat.sub_le _ _
  have hn16Mod : n16 % 16 = 0 := nat_sub_mod_mod n.toNat 16
  have hn8Mod : n8 % 8 = 0 := nat_sub_mod_mod n.toNat 8
  have hn16Lt58 : n16 < 2 ^ 58 := Nat.lt_of_le_of_lt hn16Le hn58
  have hn8Lt58 : n8 < 2 ^ 58 := Nat.lt_of_le_of_lt hn8Le hn58
  have hw8 : 8 * 2 ^ 3 ≤ 2 ^ 64 := by decide
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64, Ty.vec 3 f64, Ty.vec 3 f64])
    (fun (i, acc0, acc1, ()) =>
      VecVsolvDotInv 16 as bs n.toNat n16 (VecF64LoopKit.pairLane 3 acc0 acc1) i ∧
      VecF64LoopKit.VecFmaDotInv 16 as bs n16 (VecF64LoopKit.pairLane 3 acc0 acc1) i)
    (fun (i, _, _, ()) => n16 - i.toNat)
    (fun J1 hJ1 => ?_) (fun J1 (i, acc0, acc1, ()) hinv1 ih1 => ?_)
  · fsteps_straight
    refine hJ1 (0#64, zeroV8, zeroV8, ()) ?_
    dsimp only; rw [pairLane_zeroV8]
    exact ⟨vecVsolvDotInv_init (by decide) as bs n.toNat n16 hn16Le,
      VecF64LoopKit.vecFmaDotInv_init (by decide) as bs n16⟩
  · rcases hinv1 with ⟨hV1, hS1⟩
    have hiLe := hS1.2.1; have hiMod := hS1.2.2.1
    fsteps_straight
    refine wp_jnz_split (fun hiLtB => ?_) (fun hiGeB => ?_)
    · have hiLt : i.toNat < n16 := lt_of_jnz_ult hn16Eq hiLtB
      have hStep := bv64_step_pow2_toNat (by decide) hiLt hiMod hn16Mod hn16Lt58
      have hi16LeN : i.toNat + 16 ≤ n.toNat := Nat.le_trans hStep.2.1 hn16Le
      have hi8LeN : i.toNat + 8 ≤ n.toNat :=
        Nat.le_trans (Nat.add_le_add_left (by decide) i.toNat) hi16LeN
      have hi88LeN : i.toNat + 8 + 8 ≤ n.toNat := (Nat.add_assoc i.toNat 8 8).symm ▸ hi16LeN
      fsteps_straight
      refine wp_ld_vecF64 (d := 3) i.toNat hRa (bv64_addr_idx aPtr i) (hasL.symm ▸ hi8LeN) hw8 ?_
      fsteps_straight
      refine wp_ld_vecF64 (d := 3) i.toNat hRb (bv64_addr_idx bPtr i) (hbsL.symm ▸ hi8LeN) hw8 ?_
      fsteps_straight
      refine wp_ld_vecF64 (d := 3) (i.toNat + 8) hRa (bv64_addr_idx_plus aPtr i 8)
        (hasL.symm ▸ hi88LeN) hw8 ?_
      fsteps_straight
      refine wp_ld_vecF64 (d := 3) (i.toNat + 8) hRb (bv64_addr_idx_plus bPtr i 8)
        (hbsL.symm ▸ hi88LeN) hw8 ?_
      fsteps_straight
      rename_i acc0' hRel0 hRel1
      exact ih1 (i + 16#64, acc0', r, ()) hStep.2.2.1
        ⟨vecVsolvDotInv_step2 (d := 3) (by decide) hiLt hn16Mod (nat_lt_pow64_of_lt58 hn16Lt58)
            hV1 hRel0 hRel1
            (fun l => lane_vecF64OfList_slice (hasL.symm ▸ hi8LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (hbsL.symm ▸ hi8LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8) (xs := as)
              (hasL.symm ▸ hi88LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8) (xs := bs)
              (hbsL.symm ▸ hi88LeN) l.isLt),
          VecF64LoopKit.vecFmaDotInv_step2 (d := 3) (by decide) hiLt hn16Mod
            (nat_lt_pow64_of_lt58 hn16Lt58) hS1 hRel0 hRel1
            (fun l => lane_vecF64OfList_slice (hasL.symm ▸ hi8LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (hbsL.symm ▸ hi8LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8) (xs := as)
              (hasL.symm ▸ hi88LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8) (xs := bs)
              (hbsL.symm ▸ hi88LeN) l.isLt)⟩
    · have hiEq : i.toNat = n16 := eq_of_le_of_not_ult hn16Eq hiLe hiGeB
      have hiDivPos : 0 < i.toNat / 16 :=
        hiEq.symm ▸ nat_div_pos_of_sub_mod (by decide) (Nat.le_trans (by decide) hn256)
      have hdHalfLe : i.toNat / 16 + 1 ≤ i.toNat / 8 :=
        nat_div_half_add1_le (m := 8) (by decide) hiMod hiDivPos
      have hn16Le8 : n16 ≤ n8 := nat_sub_mod_two_mul_le n.toNat 8
      fsteps_straight
      rename_i hAdd
      have hV8 : VecVsolvDotInv 8 as bs n.toNat n8 (fun l => lane 3 r l.val) i :=
        vecVsolvDotTreeInv_mono hn16Le8 hn8Le hdHalfLe (Nat.div_le_self _ _)
          (vecVsolvDotTreeInv_halve (k := 3)
            (Nat.le_trans hdHalfLe (Nat.div_le_self _ _)) hV1 hAdd)
      have hS8 : VecF64LoopKit.VecFmaDotInv 8 as bs n8 (fun l => lane 3 r l.val) i :=
        vecFmaTreeInv_to_dotInv_nL hn16Le8 hdHalfLe
          (VecF64LoopKit.vecFmaDotInv_halve (k := 3) hS1 hAdd)
      refine wp_loop_inv_same (ts := [i64, Ty.vec 3 f64])
        (fun (k, acc, ()) =>
          VecVsolvDotInv 8 as bs n.toNat n8 (fun l => lane 3 acc l.val) k ∧
          VecF64LoopKit.VecFmaDotInv 8 as bs n8 (fun l => lane 3 acc l.val) k)
        (fun (k, _, ()) => n8 - k.toNat)
        (fun J2 hJ2 => by fsteps_straight; exact hJ2 (i, r, ()) ⟨hV8, hS8⟩)
        (fun J2 (k, acc, ()) hinv2 ih2 => ?_)
      rcases hinv2 with ⟨hV2, hS2⟩
      have hkLe := hS2.2.1; have hkMod := hS2.2.2.1
      fsteps_straight
      refine wp_jnz_split (fun hkLtB => ?_) (fun hkGeB => ?_)
      · have hkLt : k.toNat < n8 := lt_of_jnz_ult hn8Eq hkLtB
        have hStep := bv64_step_pow2_toNat (by decide) hkLt hkMod hn8Mod hn8Lt58
        have hk8LeN : k.toNat + 8 ≤ n.toNat := Nat.le_trans hStep.2.1 hn8Le
        fsteps_straight
        refine wp_ld_vecF64 (d := 3) k.toNat hRa (bv64_addr_idx aPtr k) (hasL.symm ▸ hk8LeN) hw8 ?_
        fsteps_straight
        refine wp_ld_vecF64 (d := 3) k.toNat hRb (bv64_addr_idx bPtr k) (hbsL.symm ▸ hk8LeN) hw8 ?_
        fsteps_straight
        rename_i hRel
        exact ih2 (k + 8#64, r, ()) hStep.2.2.1
          ⟨vecVsolvDotInv_step1 (d := 3) (by decide) hkLt hn8Mod (nat_lt_pow64_of_lt58 hn8Lt58)
              hV2 hRel
              (fun l => lane_vecF64OfList_slice (hasL.symm ▸ hk8LeN) l.isLt)
              (fun l => lane_vecF64OfList_slice (hbsL.symm ▸ hk8LeN) l.isLt),
            VecF64LoopKit.vecFmaDotInv_step1 (d := 3) (by decide) hkLt hn8Mod
              (nat_lt_pow64_of_lt58 hn8Lt58) hS2 hRel
              (fun l => lane_vecF64OfList_slice (hasL.symm ▸ hk8LeN) l.isLt)
              (fun l => lane_vecF64OfList_slice (hbsL.symm ▸ hk8LeN) l.isLt)⟩
      · have hkEq : k.toNat = n8 := eq_of_le_of_not_ult hn8Eq hkLe hkGeB
        have hkDivPos : 0 < k.toNat / 8 :=
          hkEq.symm ▸ nat_div_pos_of_sub_mod (by decide) (Nat.le_trans (by decide) hn256)
        have hdk3 : k.toNat / 8 + 3 ≤ k.toNat :=
          nat_div_add_le_of_mul_ge (by decide) (by decide) hkMod hkDivPos
        have hdk1 : k.toNat / 8 + 1 ≤ k.toNat :=
          Nat.le_trans (Nat.add_le_add_left (by decide) _) hdk3
        fsteps_straight
        rename_i s4 hs4 a01 ha01 a23 ha23 hs
        refine hJtail r k ?_ ?_
        · have hV4 := vecVsolvDotTreeInv_halve (k := 2) (depth := k.toNat / 8) (i := k)
            hdk1 (by rw [VecF64LoopKit.pairLane_eq_lane_succ 2 acc]; exact hV2) hs4
          exact vecVsolvDotTreeInv4_to_tail (fun _ => hdk3) hV4 ha01 ha23 hs
        · have hS4 := VecF64LoopKit.vecFmaDotInv_halve (k := 2)
            (by rwa [VecF64LoopKit.pairLane_eq_lane_succ 2 acc]) hs4
          exact VecF64LoopKit.vecFmaTreeInv_to_fmaTailInv hn8Le
            (VecF64LoopKit.vecFmaTreeInv4_hsum hS4 ha01 ha23 hs) (fun _ => hdk3)

private theorem bwen_vsolv_dot_tier2_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {aPtr bPtr n : BitVec 64} {as bs : List (BitVec 64)}
    {Ra Rb : Mem 64 → Prop} {mem : Mem 64}
    {Jtail : Cont [f64, i64]}
    (hasL : as.length = n.toNat) (hbsL : bs.length = n.toNat) (hn58 : n.toNat < 2 ^ 58)
    (hn128 : 128 ≤ n.toNat)
    (hRa : (array64 aPtr as ⋆ Ra) mem) (hRb : (array64 bPtr bs ⋆ Rb) mem)
    (hJtail : ∀ (s i : BitVec 64),
      vsolvDotTailInv as bs n.toNat s i →
      dotSoundTailInv as bs n.toNat s i →
      Jtail (s, i, ()) mem) :
    wp Γ Q X (vsolvDotTier2Sub aPtr bPtr n (Jtail, ())) mem := by
  unfold vsolvDotTier2Sub
  have hn8Eq : (n &&& 18446744073709551608#64).toNat = n.toNat - n.toNat % 8 :=
    bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  have hn4Eq : (n &&& 18446744073709551612#64).toNat = n.toNat - n.toNat % 4 :=
    bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  let n8 := n.toNat - n.toNat % 8
  let n4 := n.toNat - n.toNat % 4
  have hn8Le : n8 ≤ n.toNat := Nat.sub_le _ _
  have hn4Le : n4 ≤ n.toNat := Nat.sub_le _ _
  have hn8Mod : n8 % 8 = 0 := nat_sub_mod_mod n.toNat 8
  have hn4Mod : n4 % 4 = 0 := nat_sub_mod_mod n.toNat 4
  have hn8Lt58 : n8 < 2 ^ 58 := Nat.lt_of_le_of_lt hn8Le hn58
  have hn4Lt58 : n4 < 2 ^ 58 := Nat.lt_of_le_of_lt hn4Le hn58
  have hw4 : 8 * 2 ^ 2 ≤ 2 ^ 64 := by decide
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64, Ty.vec 2 f64, Ty.vec 2 f64])
    (fun (i, acc0, acc1, ()) =>
      VecVsolvDotInv 8 as bs n.toNat n8 (VecF64LoopKit.pairLane 2 acc0 acc1) i ∧
      VecF64LoopKit.VecFmaDotInv 8 as bs n8 (VecF64LoopKit.pairLane 2 acc0 acc1) i)
    (fun (i, _, _, ()) => n8 - i.toNat)
    (fun J1 hJ1 => ?_) (fun J1 (i, acc0, acc1, ()) hinv1 ih1 => ?_)
  · fsteps_straight
    refine hJ1 (0#64, zeroV4, zeroV4, ()) ?_
    dsimp only; rw [pairLane_zeroV4]
    exact ⟨vecVsolvDotInv_init (by decide) as bs n.toNat n8 hn8Le,
      VecF64LoopKit.vecFmaDotInv_init (by decide) as bs n8⟩
  · rcases hinv1 with ⟨hV1, hS1⟩
    have hiLe := hS1.2.1; have hiMod := hS1.2.2.1
    fsteps_straight
    refine wp_jnz_split (fun hiLtB => ?_) (fun hiGeB => ?_)
    · have hiLt : i.toNat < n8 := lt_of_jnz_ult hn8Eq hiLtB
      have hStep := bv64_step_pow2_toNat (by decide) hiLt hiMod hn8Mod hn8Lt58
      have hi8LeN : i.toNat + 8 ≤ n.toNat := Nat.le_trans hStep.2.1 hn8Le
      have hi4LeN : i.toNat + 4 ≤ n.toNat :=
        Nat.le_trans (Nat.add_le_add_left (by decide) i.toNat) hi8LeN
      have hi44LeN : i.toNat + 4 + 4 ≤ n.toNat := (Nat.add_assoc i.toNat 4 4).symm ▸ hi8LeN
      fsteps_straight
      refine wp_ld_vecF64 (d := 2) i.toNat hRa (bv64_addr_idx aPtr i) (hasL.symm ▸ hi4LeN) hw4 ?_
      fsteps_straight
      refine wp_ld_vecF64 (d := 2) i.toNat hRb (bv64_addr_idx bPtr i) (hbsL.symm ▸ hi4LeN) hw4 ?_
      fsteps_straight
      refine wp_ld_vecF64 (d := 2) (i.toNat + 4) hRa (bv64_addr_idx_plus aPtr i 4)
        (hasL.symm ▸ hi44LeN) hw4 ?_
      fsteps_straight
      refine wp_ld_vecF64 (d := 2) (i.toNat + 4) hRb (bv64_addr_idx_plus bPtr i 4)
        (hbsL.symm ▸ hi44LeN) hw4 ?_
      fsteps_straight
      rename_i acc0' hRel0 hRel1
      exact ih1 (i + 8#64, acc0', r, ()) hStep.2.2.1
        ⟨vecVsolvDotInv_step2 (d := 2) (by decide) hiLt hn8Mod (nat_lt_pow64_of_lt58 hn8Lt58)
            hV1 hRel0 hRel1
            (fun l => lane_vecF64OfList_slice (hasL.symm ▸ hi4LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (hbsL.symm ▸ hi4LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4) (xs := as)
              (hasL.symm ▸ hi44LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4) (xs := bs)
              (hbsL.symm ▸ hi44LeN) l.isLt),
          VecF64LoopKit.vecFmaDotInv_step2 (d := 2) (by decide) hiLt hn8Mod
            (nat_lt_pow64_of_lt58 hn8Lt58) hS1 hRel0 hRel1
            (fun l => lane_vecF64OfList_slice (hasL.symm ▸ hi4LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (hbsL.symm ▸ hi4LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4) (xs := as)
              (hasL.symm ▸ hi44LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4) (xs := bs)
              (hbsL.symm ▸ hi44LeN) l.isLt)⟩
    · have hiEq : i.toNat = n8 := eq_of_le_of_not_ult hn8Eq hiLe hiGeB
      have hiDivPos : 0 < i.toNat / 8 :=
        hiEq.symm ▸ nat_div_pos_of_sub_mod (by decide) (Nat.le_trans (by decide) hn128)
      have hdHalfLe : i.toNat / 8 + 1 ≤ i.toNat / 4 :=
        nat_div_half_add1_le (m := 4) (by decide) hiMod hiDivPos
      have hn8Le4 : n8 ≤ n4 := nat_sub_mod_two_mul_le n.toNat 4
      fsteps_straight
      rename_i hAdd
      have hV4 : VecVsolvDotInv 4 as bs n.toNat n4 (fun l => lane 2 r l.val) i :=
        vecVsolvDotTreeInv_mono hn8Le4 hn4Le hdHalfLe (Nat.div_le_self _ _)
          (vecVsolvDotTreeInv_halve (k := 2)
            (Nat.le_trans hdHalfLe (Nat.div_le_self _ _)) hV1 hAdd)
      have hS4 : VecF64LoopKit.VecFmaDotInv 4 as bs n4 (fun l => lane 2 r l.val) i :=
        vecFmaTreeInv_to_dotInv_nL hn8Le4 hdHalfLe
          (VecF64LoopKit.vecFmaDotInv_halve (k := 2) hS1 hAdd)
      refine wp_loop_inv_same (ts := [i64, Ty.vec 2 f64])
        (fun (k, acc, ()) =>
          VecVsolvDotInv 4 as bs n.toNat n4 (fun l => lane 2 acc l.val) k ∧
          VecF64LoopKit.VecFmaDotInv 4 as bs n4 (fun l => lane 2 acc l.val) k)
        (fun (k, _, ()) => n4 - k.toNat)
        (fun J2 hJ2 => by fsteps_straight; exact hJ2 (i, r, ()) ⟨hV4, hS4⟩)
        (fun J2 (k, acc, ()) hinv2 ih2 => ?_)
      rcases hinv2 with ⟨hV2, hS2⟩
      have hkLe := hS2.2.1; have hkMod := hS2.2.2.1
      fsteps_straight
      refine wp_jnz_split (fun hkLtB => ?_) (fun hkGeB => ?_)
      · have hkLt : k.toNat < n4 := lt_of_jnz_ult hn4Eq hkLtB
        have hStep := bv64_step_pow2_toNat (by decide) hkLt hkMod hn4Mod hn4Lt58
        have hk4LeN : k.toNat + 4 ≤ n.toNat := Nat.le_trans hStep.2.1 hn4Le
        fsteps_straight
        refine wp_ld_vecF64 (d := 2) k.toNat hRa (bv64_addr_idx aPtr k) (hasL.symm ▸ hk4LeN) hw4 ?_
        fsteps_straight
        refine wp_ld_vecF64 (d := 2) k.toNat hRb (bv64_addr_idx bPtr k) (hbsL.symm ▸ hk4LeN) hw4 ?_
        fsteps_straight
        rename_i hRel
        exact ih2 (k + 4#64, r, ()) hStep.2.2.1
          ⟨vecVsolvDotInv_step1 (d := 2) (by decide) hkLt hn4Mod (nat_lt_pow64_of_lt58 hn4Lt58)
              hV2 hRel
              (fun l => lane_vecF64OfList_slice (hasL.symm ▸ hk4LeN) l.isLt)
              (fun l => lane_vecF64OfList_slice (hbsL.symm ▸ hk4LeN) l.isLt),
            VecF64LoopKit.vecFmaDotInv_step1 (d := 2) (by decide) hkLt hn4Mod
              (nat_lt_pow64_of_lt58 hn4Lt58) hS2 hRel
              (fun l => lane_vecF64OfList_slice (hasL.symm ▸ hk4LeN) l.isLt)
              (fun l => lane_vecF64OfList_slice (hbsL.symm ▸ hk4LeN) l.isLt)⟩
      · have hkEq : k.toNat = n4 := eq_of_le_of_not_ult hn4Eq hkLe hkGeB
        have hkDivPos : 0 < k.toNat / 4 :=
          hkEq.symm ▸ nat_div_pos_of_sub_mod (by decide) (Nat.le_trans (by decide) hn128)
        have hdk2 : k.toNat / 4 + 2 ≤ k.toNat :=
          nat_div_add_le_of_mul_ge (by decide) (by decide) hkMod hkDivPos
        fsteps_straight
        rename_i a01 ha01 a23 ha23 hs
        exact hJtail r k (vecVsolvDotTreeInv4_to_tail (fun _ => hdk2) hV2 ha01 ha23 hs)
          (VecF64LoopKit.vecFmaTreeInv_to_fmaTailInv hn4Le
            (VecF64LoopKit.vecFmaTreeInv4_hsum hS2 ha01 ha23 hs) (fun _ => hdk2))

private theorem lane_tuple4 (xs : List (BitVec 64)) (i : Nat) (l : Fin 4) :
    lane 2 (((xs.getD i 0#64, xs.getD (i + 1) 0#64),
      (xs.getD (i + 2) 0#64, xs.getD (i + 3) 0#64)) : Val (Ty.vec 2 f64)) l.val =
      xs.getD (i + l.val) 0#64 := by
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, hl => nomatch Nat.not_lt.mpr (Nat.le_add_left 4 _) hl

private theorem bwen_vsolv_dot_tier3_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {aPtr bPtr n : BitVec 64} {as bs : List (BitVec 64)}
    {Ra Rb : Mem 64 → Prop} {mem : Mem 64}
    {Jtail : Cont [f64, i64]}
    (hasL : as.length = n.toNat) (hbsL : bs.length = n.toNat) (hn58 : n.toNat < 2 ^ 58)
    (hRa : (array64 aPtr as ⋆ Ra) mem) (hRb : (array64 bPtr bs ⋆ Rb) mem)
    (hJtail : ∀ (s i : BitVec 64),
      vsolvDotTailInv as bs n.toNat s i →
      dotSoundTailInv as bs n.toNat s i →
      Jtail (s, i, ()) mem) :
    wp Γ Q X (vsolvDotTier3Sub aPtr bPtr n (Jtail, ())) mem := by
  unfold vsolvDotTier3Sub
  have hn4Eq : (n &&& 18446744073709551612#64).toNat = n.toNat - n.toNat % 4 :=
    bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  let n4 := n.toNat - n.toNat % 4
  have hn4Le : n4 ≤ n.toNat := Nat.sub_le _ _
  have hn4Mod : n4 % 4 = 0 := nat_sub_mod_mod n.toNat 4
  have hnLt64 : n.toNat < 2 ^ 64 := nat_lt_pow64_of_lt58 hn58
  have hn4Lt64 : n4 < 2 ^ 64 := Nat.lt_of_le_of_lt hn4Le hnLt64
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64, f64, f64, f64, f64])
    (fun (i, s0, s1, s2, s3, ()) =>
      VecVsolvDotInv 4 as bs n.toNat n4 (fun l => lane 2 ((s0, s1), (s2, s3)) l.val) i ∧
      VecF64LoopKit.VecFmaDotInv 4 as bs n4 (fun l => lane 2 ((s0, s1), (s2, s3)) l.val) i)
    (fun (i, _, _, _, _, ()) => n4 - i.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      refine hJ1 (0#64, 0#64, 0#64, 0#64, 0#64, ()) ?_
      dsimp only
      rw [show (fun l : Fin 4 => lane 2 zeroV4 l.val) = fun _ => 0#64 from
        funext (lane_splatV4 0#64)]
      exact ⟨vecVsolvDotInv_init (by decide) as bs n.toNat n4 hn4Le,
        VecF64LoopKit.vecFmaDotInv_init (by decide) as bs n4⟩)
    (fun J1 (i, s0, s1, s2, s3, ()) hinv1 ih1 => ?_)
  rcases hinv1 with ⟨hV1, hS1⟩
  have hiLe := hS1.2.1; have hiMod4 := hS1.2.2.1
  fsteps_straight
  refine wp_jnz_split (fun hiLtB => ?_) (fun hiGeB => ?_)
  · have hiLt : i.toNat < n4 := lt_of_jnz_ult hn4Eq hiLtB
    obtain ⟨hi4, hi3, hiMeas, hi4Le, _⟩ := bv64_measure_sub4 hiLt hiMod4 hnLt64
    have hi4LeN : i.toNat + 4 ≤ n.toNat := Nat.le_trans (hi4 ▸ hi4Le) hn4Le
    have hi0Lt : i.toNat < n.toNat :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hi4LeN
    have hi1Lt : i.toNat + 1 < n.toNat := nat_add_lt_of_add_le hi4LeN (by decide)
    have hi2Lt : i.toNat + 2 < n.toNat := nat_add_lt_of_add_le hi4LeN (by decide)
    have hi1_64 : i.toNat + 1 < 2 ^ 64 := Nat.lt_trans hi1Lt hnLt64
    have hi2_64 : i.toNat + 2 < 2 ^ 64 := Nat.lt_trans hi2Lt hnLt64
    have hi3_64 : i.toNat + 3 < 2 ^ 64 := Nat.lt_trans hi3 hnLt64
    fsteps_straight
    refine wp_ld_f64 i.toNat hRa (bv64_addr_idx aPtr i) (hasL.symm ▸ hi0Lt) ?_
    fsteps_straight
    refine wp_ld_f64 i.toNat hRb (bv64_addr_idx bPtr i) (hbsL.symm ▸ hi0Lt) ?_
    fsteps_straight
    refine wp_ld_f64 (i.toNat + 1) hRa (bv64_addr_idx_add aPtr i 1 hi1_64) (hasL.symm ▸ hi1Lt) ?_
    fsteps_straight
    refine wp_ld_f64 (i.toNat + 1) hRb (bv64_addr_idx_add bPtr i 1 hi1_64) (hbsL.symm ▸ hi1Lt) ?_
    fsteps_straight
    refine wp_ld_f64 (i.toNat + 2) hRa (bv64_addr_idx_add aPtr i 2 hi2_64) (hasL.symm ▸ hi2Lt) ?_
    fsteps_straight
    refine wp_ld_f64 (i.toNat + 2) hRb (bv64_addr_idx_add bPtr i 2 hi2_64) (hbsL.symm ▸ hi2Lt) ?_
    fsteps_straight
    refine wp_ld_f64 (i.toNat + 3) hRa (bv64_addr_idx_add aPtr i 3 hi3_64) (hasL.symm ▸ hi3) ?_
    fsteps_straight
    refine wp_ld_f64 (i.toNat + 3) hRb (bv64_addr_idx_add bPtr i 3 hi3_64) (hbsL.symm ▸ hi3) ?_
    fsteps_straight
    rename_i s0' hs0' s1' hs1' s2' hs2' hs3'
    have hRel : vecFloatRel3 UnpackedFloat.fma 2
        ((as.getD i.toNat 0#64, as.getD (i.toNat + 1) 0#64),
          (as.getD (i.toNat + 2) 0#64, as.getD (i.toNat + 3) 0#64))
        ((bs.getD i.toNat 0#64, bs.getD (i.toNat + 1) 0#64),
          (bs.getD (i.toNat + 2) 0#64, bs.getD (i.toNat + 3) 0#64))
        ((s0, s1), (s2, s3)) ((s0', s1'), (s2', r)) := ⟨⟨hs0', hs1'⟩, ⟨hs2', hs3'⟩⟩
    exact ih1 (i + 4#64, s0', s1', s2', r, ()) hiMeas
      ⟨vecVsolvDotInv_step1 (d := 2) (by decide) hiLt hn4Mod hn4Lt64 hV1 hRel
          (lane_tuple4 as i.toNat) (lane_tuple4 bs i.toNat),
        VecF64LoopKit.vecFmaDotInv_step1 (d := 2) (by decide) hiLt hn4Mod hn4Lt64 hS1 hRel
          (lane_tuple4 as i.toNat) (lane_tuple4 bs i.toNat)⟩
  · have hdk : 0 < i.toNat → i.toNat / 4 + 2 ≤ i.toNat := fun hpos =>
      nat_div_add_le_of_mul_ge (by decide) (by decide) hiMod4
        (Nat.pos_of_ne_zero fun hz =>
          Nat.ne_of_gt hpos (by rw [← nat_mul_div_of_mod_zero hiMod4, hz]))
    fsteps_straight
    rename_i s01 hs01 s23 hs23 hs
    exact hJtail r i (vecVsolvDotTreeInv4_to_tail hdk hV1 hs01 hs23 hs)
      (VecF64LoopKit.vecFmaTreeInv_to_fmaTailInv hn4Le
        (VecF64LoopKit.vecFmaTreeInv4_hsum hS1 hs01 hs23 hs) hdk)

/-- `bwen_vsolv_dot` satisfies `bwenVsolvDotSpec` for both aliased and disjoint inputs
(3-tier vectorized `v8f64`/`v4f64`/scalar). -/
public theorem bwen_vsolv_dot_wp (Γ : Env) :
    ∀ xs m Q X, bwenVsolvDotSpec xs m Q X → Func.wp Γ bwen_vsolv_dot_body xs m Q X := by
  rintro ⟨aPtr, bPtr, n, ⟨⟩⟩ mem Q X ⟨as, bs, R, hm, hAB, hasL, hbsL, hn58, hQ⟩
  unfold Func.wp bwen_vsolv_dot_body
  obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB mem hm
  have hnLt64 : n.toNat < 2 ^ 64 := nat_lt_pow64_of_lt58 hn58
  fsteps_straight
  refine wp_join_same_eb (ts := [f64, i64])
    (fun (s0, i0, ()) =>
      vsolvDotTailInv as bs n.toNat s0 i0 ∧ dotSoundTailInv as bs n.toNat s0 i0)
    (fun J hJ => ?_) (fun _ (s0, i0, ()) ⟨hT1_0, hT2_0⟩ => ?_)
  · fsteps_straight
    refine wp_jnz_split (fun hn256B => ?_) (fun _ => ?_)
    · have hn256 : 256 ≤ n.toNat := decide_eq_true_iff.mp hn256B
      fsplit_wp (bwen_vsolv_dot_tier1_wp hasL hbsL hn58 hn256 hRa hRb
        (fun s i h1 h2 => hJ (s, i, ()) ⟨h1, h2⟩))
    · fsteps_straight
      refine wp_join_same_eb (ts := [f64, i64])
        (fun (s0, i0, ()) =>
          vsolvDotTailInv as bs n.toNat s0 i0 ∧ dotSoundTailInv as bs n.toNat s0 i0)
        (fun J2 hJ2 => ?_) (fun _ (s0, i0, ()) ⟨h1, h2⟩ => by
          fsteps_straight; exact hJ (s0, i0, ()) ⟨h1, h2⟩)
      fsteps_straight
      refine wp_jnz_split (fun hn128B => ?_) (fun _ => ?_)
      · have hn128 : 128 ≤ n.toNat := decide_eq_true_iff.mp hn128B
        fsplit_wp (bwen_vsolv_dot_tier2_wp hasL hbsL hn58 hn128 hRa hRb
          (fun s i h1 h2 => hJ2 (s, i, ()) ⟨h1, h2⟩))
      · fsplit_wp (bwen_vsolv_dot_tier3_wp hasL hbsL hn58 hRa hRb
          (fun s i h1 h2 => hJ2 (s, i, ()) ⟨h1, h2⟩))
  · fsteps_straight
    refine wp_loop_inv_same (ts := [f64, i64])
      (fun (s, j, ()) =>
        vsolvDotTailInv as bs n.toNat s j ∧ dotSoundTailInv as bs n.toNat s j)
      (fun (_, j, ()) => n.toNat - j.toNat)
      (fun J2 hJ2 => by fsteps_straight; exact hJ2 (s0, i0, ()) ⟨hT1_0, hT2_0⟩)
      (fun J2 (s, j, ()) ⟨hT1, hT2⟩ ih2 => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLt : j.toNat < n.toNat := decide_eq_true_iff.mp hjLtB
      have hStep := bv64_measure_sub1 hjLt hnLt64
      fsteps_straight
      refine wp_ld_f64 j.toNat hRa (bv64_addr_idx aPtr j) (hasL.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_ld_f64 j.toNat hRb (bv64_addr_idx bPtr j) (hbsL.symm ▸ hjLt) ?_
      fsteps_straight
      rename_i hsNew
      exact ih2 (r, j + 1#64, ()) hStep.2.2
        ⟨vsolvDot_tail_step hjLt hT1 hsNew hStep.1, dotSoundTailInv_step hjLt hn58 hT2 hsNew⟩
    · have hjEq : j.toNat = n.toNat := eq_of_le_of_not_ult rfl hT1.1 hjGeB
      fsteps_straight
      exact hQ s (vsolvDot_finish hjEq hT1) (dotSoundTailInv_finish hjEq hT2)

/-! ## 3. `bwen_vsolv_axpy_wp` Helpers & Guarded Core -/

private def axpyElemOk (scale src dst dst' : BitVec 64) : Prop :=
  floatResultRel .d
    (UnpackedFloat.fma .binary64
      (unpackFloat .d scale) (unpackFloat .d src) (unpackFloat .d dst))
    dst'

private def axpyPrefixInv (dstWs srcWs : List (BitVec 64)) (scale : BitVec 64)
    (n k : Nat) (cur : List (BitVec 64)) : Prop :=
  cur.length = n ∧
  ∀ idx : Fin n,
    if idx.val < k then
      axpyElemOk scale (srcWs.getD idx.val 0#64) (dstWs.getD idx.val 0#64) (cur.getD idx.val 0#64)
    else
      cur.getD idx.val 0#64 = dstWs.getD idx.val 0#64

private theorem list_drop_splice {α : Type} {xs ys : List α} {i s : Nat}
    (hb : i + s ≤ xs.length) (hy : ys.length = s) :
    (xs.take i ++ ys ++ xs.drop (i + s)).drop (i + s) = xs.drop (i + s) := by
  have hlen : (xs.take i ++ ys).length = i + s := by
    rw [List.length_append, List.length_take, hy,
      Nat.min_eq_left (Nat.le_trans (Nat.le_add_right i s) hb)]
  exact List.drop_left' hlen

private theorem axpyPrefixInv_step1 {dstWs srcWs cur : List (BitVec 64)}
    {scale rNew : BitVec 64} {n k : Nat} (hk : k < n)
    (hInv : axpyPrefixInv dstWs srcWs scale n k cur)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d scale)
      (unpackFloat .d (srcWs.getD k 0#64))
      (unpackFloat .d (cur.getD k 0#64))) rNew) :
    axpyPrefixInv dstWs srcWs scale n (k + 1) (cur.set k rNew) := by
  rcases hInv with ⟨hL, hEl⟩
  refine ⟨(List.length_set).trans hL, fun idx => ?_⟩
  by_cases hki : idx.val = k
  · have heq : idx = ⟨k, hk⟩ := Fin.ext hki
    subst heq
    simp only [Nat.lt_succ_self, ↓reduceIte]
    rw [getD_set_self cur k rNew 0#64 (hL.symm ▸ hk)]
    have hprev := hEl ⟨k, hk⟩
    simp only [Nat.lt_irrefl, ↓reduceIte] at hprev
    unfold axpyElemOk; rwa [hprev] at hRel
  · rw [getD_set_ne cur k idx.val rNew 0#64 hki]
    have hprev := hEl idx
    by_cases hlt : idx.val < k
    · have hlt1 : idx.val < k + 1 := Nat.lt_succ_of_lt hlt
      simp only [hlt, hlt1, ↓reduceIte] at hprev ⊢; exact hprev
    · have hlt1 : ¬(idx.val < k + 1) := fun h => hlt (nat_lt_of_lt_succ_ne h hki)
      simp only [hlt, hlt1, ↓reduceIte] at hprev ⊢; exact hprev

private theorem axpyPrefixInv_step4 {dstWs srcWs cur : List (BitVec 64)}
    {scale r0 r1 r2 r3 : BitVec 64} {n k : Nat} (hk3 : k + 3 < n)
    (hInv : axpyPrefixInv dstWs srcWs scale n k cur)
    (h0 : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d scale) (unpackFloat .d (srcWs.getD k 0#64))
      (unpackFloat .d (cur.getD k 0#64))) r0)
    (h1 : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d scale) (unpackFloat .d (srcWs.getD (k + 1) 0#64))
      (unpackFloat .d ((cur.set k r0).getD (k + 1) 0#64))) r1)
    (h2 : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d scale) (unpackFloat .d (srcWs.getD (k + 2) 0#64))
      (unpackFloat .d (((cur.set k r0).set (k + 1) r1).getD (k + 2) 0#64))) r2)
    (h3 : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d scale) (unpackFloat .d (srcWs.getD (k + 3) 0#64))
      (unpackFloat .d ((((cur.set k r0).set (k + 1) r1).set (k + 2) r2).getD (k + 3) 0#64))) r3) :
    axpyPrefixInv dstWs srcWs scale n (k + 4)
      ((((cur.set k r0).set (k + 1) r1).set (k + 2) r2).set (k + 3) r3) := by
  have hk2 : k + 2 < n := Nat.lt_trans (Nat.lt_succ_self _) hk3
  have hk1 : k + 1 < n := Nat.lt_trans (Nat.lt_succ_self _) hk2
  have hk0 : k < n := Nat.lt_trans (Nat.lt_succ_self _) hk1
  have s1 := axpyPrefixInv_step1 hk0 hInv h0
  have s2 := axpyPrefixInv_step1 hk1 s1 h1
  have s3 := axpyPrefixInv_step1 hk2 s2 h2
  exact axpyPrefixInv_step1 hk3 s3 h3

private theorem axpyPrefixInv_stepVec {d n k : Nat}
    {dstWs srcWs cur : List (BitVec 64)} {scale : BitVec 64}
    {vsc r : Val (Ty.vec d f64)}
    (hk : k + 2 ^ d ≤ n) (hsrcL : srcWs.length = n)
    (hInv : axpyPrefixInv dstWs srcWs scale n k cur)
    (hvsc : ∀ l : Fin (2 ^ d), lane d vsc l.val = scale)
    (hRel : vecFloatRel3 UnpackedFloat.fma d vsc
      (vecF64OfList d ((srcWs.drop k).take (2 ^ d)))
      (vecF64OfList d ((cur.drop k).take (2 ^ d))) r) :
    axpyPrefixInv dstWs srcWs scale n (k + 2 ^ d)
      (cur.take k ++ vecF64ToList d r ++ cur.drop (k + 2 ^ d)) := by
  have hcurL : cur.length = n := hInv.1
  unfold axpyPrefixInv at hInv ⊢
  refine VecF64LoopKit.vecPrefixInv_splice_step
    (ElemOk := fun idx v => axpyElemOk scale (srcWs.getD idx 0#64) (dstWs.getD idx 0#64) v)
    hk hInv fun l => ?_
  have h := vecFloatRel3_lane UnpackedFloat.fma d _ _ _ r hRel l.val
  rw [hvsc l, lane_vecF64OfList_slice (hsrcL.symm ▸ hk) l.isLt,
    lane_vecF64OfList_slice (hcurL.symm ▸ hk) l.isLt] at h
  have hprev := hInv.2 ⟨k + l.val, nat_add_lt_of_add_le hk l.isLt⟩
  have hnot : ¬(k + l.val < k) := Nat.not_lt.mpr (Nat.le_add_right _ _)
  simp only [hnot, ↓reduceIte] at hprev
  unfold axpyElemOk; rwa [hprev] at h

private c0_subexpr! vsolvAxpyTier1Sub from bwen_vsolv_axpy_body at
  [to_group, entry, to_jnz, jnzT]

private c0_subexpr! vsolvAxpyTier2Sub from bwen_vsolv_axpy_body at
  [to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private theorem bwen_vsolv_axpy_tier1_wp {Γ : Env} {Q : Post []} {X : XPost}
    {dstPtr srcPtr scale n : BitVec 64} {mem : Mem 64}
    {dstWs srcWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {Jtail : Cont [i64]}
    (hm : (array64 dstPtr dstWs ⋆ array64 srcPtr srcWs ⋆ R) mem)
    (hdstL : dstWs.length = n.toNat) (hsrcL : srcWs.length = n.toNat)
    (hn58 : n.toNat < 2 ^ 58) (_hn256 : 256 ≤ n.toNat)
    (hJtail : ∀ (i : BitVec 64) (cur : List (BitVec 64)) (m' : Mem 64),
      i.toNat ≤ n.toNat → axpyPrefixInv dstWs srcWs scale n.toNat i.toNat cur →
      (array64 dstPtr cur ⋆ array64 srcPtr srcWs ⋆ R) m' → Jtail (i, ()) m') :
    wp Γ Q X (vsolvAxpyTier1Sub dstPtr srcPtr scale n (Jtail, ())) mem := by
  unfold vsolvAxpyTier1Sub
  have hn16Eq : (n &&& 18446744073709551600#64).toNat = n.toNat - n.toNat % 16 :=
    bv64_and_not_pow2_sub1_toNat 4 (by decide) n
  have hn8Eq : (n &&& 18446744073709551608#64).toNat = n.toNat - n.toNat % 8 :=
    bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  let n16 := n.toNat - n.toNat % 16
  let n8 := n.toNat - n.toNat % 8
  have hn16Le : n16 ≤ n.toNat := Nat.sub_le _ _
  have hn8Le : n8 ≤ n.toNat := Nat.sub_le _ _
  have hn16Mod : n16 % 16 = 0 := nat_sub_mod_mod n.toNat 16
  have hn8Mod : n8 % 8 = 0 := nat_sub_mod_mod n.toNat 8
  have hn16Lt58 : n16 < 2 ^ 58 := Nat.lt_of_le_of_lt hn16Le hn58
  have hn8Lt58 : n8 < 2 ^ 58 := Nat.lt_of_le_of_lt hn8Le hn58
  have hw8 : 8 * 2 ^ 3 ≤ 2 ^ 64 := by decide
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (i, ()) ml => i.toNat ≤ n16 ∧ i.toNat % 16 = 0 ∧
      ∃ cur : List (BitVec 64),
        axpyPrefixInv dstWs srcWs scale n.toNat i.toNat cur ∧
        (array64 dstPtr cur ⋆ array64 srcPtr srcWs ⋆ R) ml)
    (fun (i, ()) => n16 - i.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      exact hJ1 (0#64, ()) mem ⟨Nat.zero_le _, rfl, dstWs, ⟨hdstL, fun _ => by simp⟩, hm⟩)
    (fun J1 (i, ()) ml hinv1 ih1 => ?_)
  rcases hinv1 with ⟨hiLe, hiMod16, cur, hPref, hml⟩
  have hcurL : cur.length = n.toNat := hPref.1
  fsteps_straight
  refine wp_jnz_split (fun hiLtB => ?_) (fun hiGeB => ?_)
  · have hiLt : i.toNat < n16 := lt_of_jnz_ult hn16Eq hiLtB
    obtain ⟨hi16, hi16Le, hiMeas, hi16Mod⟩ :=
      bv64_step_pow2_toNat (by decide) hiLt hiMod16 hn16Mod hn16Lt58
    have hi16LeN : i.toNat + 16 ≤ n.toNat := Nat.le_trans hi16Le hn16Le
    have hi8LeN : i.toNat + 8 ≤ n.toNat :=
      Nat.le_trans (Nat.add_le_add_left (by decide) i.toNat) hi16LeN
    have hi88LeN : i.toNat + 8 + 8 ≤ n.toNat := (Nat.add_assoc i.toNat 8 8).symm ▸ hi16LeN
    fsteps_straight
    refine wp_ld_vecF64 (d := 3) i.toNat (sep2_2 hml) (bv64_addr_idx srcPtr i)
      (hsrcL.symm ▸ hi8LeN) hw8 ?_
    fsteps_straight
    refine wp_ld_vecF64 (d := 3) i.toNat (sep2_1 hml) (bv64_addr_idx dstPtr i)
      (hcurL.symm ▸ hi8LeN) hw8 ?_
    fsteps_straight
    refine wp_ld_vecF64 (d := 3) (i.toNat + 8) (sep2_2 hml) (bv64_addr_idx_plus srcPtr i 8)
      (hsrcL.symm ▸ hi88LeN) hw8 ?_
    fsteps_straight
    refine wp_ld_vecF64 (d := 3) (i.toNat + 8) (sep2_1 hml) (bv64_addr_idx_plus dstPtr i 8)
      (hcurL.symm ▸ hi88LeN) hw8 ?_
    fsteps_straight
    rename_i d0 hd0 hd1
    refine wp_st_vecF64 (d := 3) i.toNat hml (bv64_addr_idx dstPtr i)
      (hcurL.symm ▸ hi8LeN) hw8 fun ml1 hml1 => ?_
    have hS0 := axpyPrefixInv_stepVec (d := 3) hi8LeN hsrcL hPref (lane_splatV8 scale) hd0
    let p0 := cur.take i.toNat ++ vecF64ToList 3 d0 ++ cur.drop (i.toNat + 8)
    have hp0L : p0.length = n.toNat := hS0.1
    fsteps_straight
    refine wp_st_vecF64 (d := 3) (i.toNat + 8) hml1 (bv64_addr_idx_plus dstPtr i 8)
      (hp0L.symm ▸ hi88LeN) hw8 fun ml2 hml2 => ?_
    have hdrop : p0.drop (i.toNat + 8) = cur.drop (i.toNat + 8) :=
      list_drop_splice (hcurL.symm ▸ hi8LeN) (vecF64ToList_length 3 d0)
    have hd1' : vecFloatRel3 UnpackedFloat.fma 3
        ((((scale, scale), scale, scale), (scale, scale), scale, scale) : Val (Ty.vec 3 f64))
        (vecF64OfList 3 ((srcWs.drop (i.toNat + 8)).take 8))
        (vecF64OfList 3 ((p0.drop (i.toNat + 8)).take 8)) r := hdrop.symm ▸ hd1
    have hS1 := axpyPrefixInv_stepVec (d := 3) hi88LeN hsrcL hS0 (lane_splatV8 scale) hd1'
    fsteps_straight
    have hi16Eq : (i + 16#64).toNat = i.toNat + 8 + 8 := hi16.trans (Nat.add_assoc i.toNat 8 8).symm
    exact ih1 (i + 16#64, ()) ml2 hiMeas ⟨hi16 ▸ hi16Le, hi16Mod, _, hi16Eq.symm ▸ hS1, hml2⟩
  · have hiLe8 : i.toNat ≤ n8 := Nat.le_trans hiLe (nat_sub_mod_two_mul_le n.toNat 8)
    have hiMod8 : i.toNat % 8 = 0 := nat_mod_of_two_mul_mod hiMod16
    fsteps_straight
    refine wp_loop_inv_mu (ts := [i64])
      (fun (i, ()) ml2 => i.toNat ≤ n8 ∧ i.toNat % 8 = 0 ∧
        ∃ cur2 : List (BitVec 64),
          axpyPrefixInv dstWs srcWs scale n.toNat i.toNat cur2 ∧
          (array64 dstPtr cur2 ⋆ array64 srcPtr srcWs ⋆ R) ml2)
      (fun (i, ()) => n8 - i.toNat)
      (fun J2 hJ2 => by fsteps_straight; exact hJ2 (i, ()) ml ⟨hiLe8, hiMod8, cur, hPref, hml⟩)
      (fun J2 (i, ()) ml2 hinv2 ih2 => ?_)
    rcases hinv2 with ⟨hiLe2, hiMod8, cur2, hPref2, hml2⟩
    have hcur2L : cur2.length = n.toNat := hPref2.1
    fsteps_straight
    refine wp_jnz_split (fun hiLtB => ?_) (fun _ => ?_)
    · have hiLt : i.toNat < n8 := lt_of_jnz_ult hn8Eq hiLtB
      obtain ⟨hi8, hi8Le, hiMeas, hi8Mod⟩ :=
        bv64_step_pow2_toNat (by decide) hiLt hiMod8 hn8Mod hn8Lt58
      have hi8LeN : i.toNat + 8 ≤ n.toNat := Nat.le_trans hi8Le hn8Le
      fsteps_straight
      refine wp_ld_vecF64 (d := 3) i.toNat (sep2_2 hml2) (bv64_addr_idx srcPtr i)
        (hsrcL.symm ▸ hi8LeN) hw8 ?_
      fsteps_straight
      refine wp_ld_vecF64 (d := 3) i.toNat (sep2_1 hml2) (bv64_addr_idx dstPtr i)
        (hcur2L.symm ▸ hi8LeN) hw8 ?_
      fsteps_straight
      rename_i hd0
      refine wp_st_vecF64 (d := 3) i.toNat hml2 (bv64_addr_idx dstPtr i)
        (hcur2L.symm ▸ hi8LeN) hw8 fun ml3 hml3 => ?_
      have hS0 := axpyPrefixInv_stepVec (d := 3) hi8LeN hsrcL hPref2 (lane_splatV8 scale) hd0
      fsteps_straight
      exact ih2 (i + 8#64, ()) ml3 hiMeas ⟨hi8 ▸ hi8Le, hi8Mod, _, hi8.symm ▸ hS0, hml3⟩
    · fsteps_straight
      exact hJtail i cur2 ml2 (Nat.le_trans hiLe2 hn8Le) hPref2 hml2

private theorem bwen_vsolv_axpy_tier2_wp {Γ : Env} {Q : Post []} {X : XPost}
    {dstPtr srcPtr scale n : BitVec 64} {mem : Mem 64}
    {dstWs srcWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {Jtail : Cont [i64]}
    (hm : (array64 dstPtr dstWs ⋆ array64 srcPtr srcWs ⋆ R) mem)
    (hdstL : dstWs.length = n.toNat) (hsrcL : srcWs.length = n.toNat)
    (hn58 : n.toNat < 2 ^ 58) (_hn128 : 128 ≤ n.toNat)
    (hJtail : ∀ (i : BitVec 64) (cur : List (BitVec 64)) (m' : Mem 64),
      i.toNat ≤ n.toNat → axpyPrefixInv dstWs srcWs scale n.toNat i.toNat cur →
      (array64 dstPtr cur ⋆ array64 srcPtr srcWs ⋆ R) m' → Jtail (i, ()) m') :
    wp Γ Q X (vsolvAxpyTier2Sub dstPtr srcPtr scale n (Jtail, ())) mem := by
  unfold vsolvAxpyTier2Sub
  have hn8Eq : (n &&& 18446744073709551608#64).toNat = n.toNat - n.toNat % 8 :=
    bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  have hn4Eq : (n &&& 18446744073709551612#64).toNat = n.toNat - n.toNat % 4 :=
    bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  let n8 := n.toNat - n.toNat % 8
  let n4 := n.toNat - n.toNat % 4
  have hn8Le : n8 ≤ n.toNat := Nat.sub_le _ _
  have hn4Le : n4 ≤ n.toNat := Nat.sub_le _ _
  have hn8Mod : n8 % 8 = 0 := nat_sub_mod_mod n.toNat 8
  have hn4Mod : n4 % 4 = 0 := nat_sub_mod_mod n.toNat 4
  have hn8Lt58 : n8 < 2 ^ 58 := Nat.lt_of_le_of_lt hn8Le hn58
  have hn4Lt58 : n4 < 2 ^ 58 := Nat.lt_of_le_of_lt hn4Le hn58
  have hw4 : 8 * 2 ^ 2 ≤ 2 ^ 64 := by decide
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (i, ()) ml => i.toNat ≤ n8 ∧ i.toNat % 8 = 0 ∧
      ∃ cur : List (BitVec 64),
        axpyPrefixInv dstWs srcWs scale n.toNat i.toNat cur ∧
        (array64 dstPtr cur ⋆ array64 srcPtr srcWs ⋆ R) ml)
    (fun (i, ()) => n8 - i.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      exact hJ1 (0#64, ()) mem ⟨Nat.zero_le _, rfl, dstWs, ⟨hdstL, fun _ => by simp⟩, hm⟩)
    (fun J1 (i, ()) ml hinv1 ih1 => ?_)
  rcases hinv1 with ⟨hiLe, hiMod8, cur, hPref, hml⟩
  have hcurL : cur.length = n.toNat := hPref.1
  fsteps_straight
  refine wp_jnz_split (fun hiLtB => ?_) (fun _ => ?_)
  · have hiLt : i.toNat < n8 := lt_of_jnz_ult hn8Eq hiLtB
    obtain ⟨hi8, hi8Le, hiMeas, hi8Mod⟩ :=
      bv64_step_pow2_toNat (by decide) hiLt hiMod8 hn8Mod hn8Lt58
    have hi8LeN : i.toNat + 8 ≤ n.toNat := Nat.le_trans hi8Le hn8Le
    have hi4LeN : i.toNat + 4 ≤ n.toNat :=
      Nat.le_trans (Nat.add_le_add_left (by decide) i.toNat) hi8LeN
    have hi44LeN : i.toNat + 4 + 4 ≤ n.toNat := (Nat.add_assoc i.toNat 4 4).symm ▸ hi8LeN
    fsteps_straight
    refine wp_ld_vecF64 (d := 2) i.toNat (sep2_2 hml) (bv64_addr_idx srcPtr i)
      (hsrcL.symm ▸ hi4LeN) hw4 ?_
    fsteps_straight
    refine wp_ld_vecF64 (d := 2) i.toNat (sep2_1 hml) (bv64_addr_idx dstPtr i)
      (hcurL.symm ▸ hi4LeN) hw4 ?_
    fsteps_straight
    refine wp_ld_vecF64 (d := 2) (i.toNat + 4) (sep2_2 hml) (bv64_addr_idx_plus srcPtr i 4)
      (hsrcL.symm ▸ hi44LeN) hw4 ?_
    fsteps_straight
    refine wp_ld_vecF64 (d := 2) (i.toNat + 4) (sep2_1 hml) (bv64_addr_idx_plus dstPtr i 4)
      (hcurL.symm ▸ hi44LeN) hw4 ?_
    fsteps_straight
    rename_i d0 hd0 hd1
    refine wp_st_vecF64 (d := 2) i.toNat hml (bv64_addr_idx dstPtr i)
      (hcurL.symm ▸ hi4LeN) hw4 fun ml1 hml1 => ?_
    have hS0 := axpyPrefixInv_stepVec (d := 2) hi4LeN hsrcL hPref (lane_splatV4 scale) hd0
    let p0 := cur.take i.toNat ++ vecF64ToList 2 d0 ++ cur.drop (i.toNat + 4)
    have hp0L : p0.length = n.toNat := hS0.1
    fsteps_straight
    refine wp_st_vecF64 (d := 2) (i.toNat + 4) hml1 (bv64_addr_idx_plus dstPtr i 4)
      (hp0L.symm ▸ hi44LeN) hw4 fun ml2 hml2 => ?_
    have hdrop : p0.drop (i.toNat + 4) = cur.drop (i.toNat + 4) :=
      list_drop_splice (hcurL.symm ▸ hi4LeN) (vecF64ToList_length 2 d0)
    have hd1' : vecFloatRel3 UnpackedFloat.fma 2
        (((scale, scale), scale, scale) : Val (Ty.vec 2 f64))
        (vecF64OfList 2 ((srcWs.drop (i.toNat + 4)).take 4))
        (vecF64OfList 2 ((p0.drop (i.toNat + 4)).take 4)) r := hdrop.symm ▸ hd1
    have hS1 := axpyPrefixInv_stepVec (d := 2) hi44LeN hsrcL hS0 (lane_splatV4 scale) hd1'
    fsteps_straight
    have hi8Eq : (i + 8#64).toNat = i.toNat + 4 + 4 := hi8.trans (Nat.add_assoc i.toNat 4 4).symm
    exact ih1 (i + 8#64, ()) ml2 hiMeas ⟨hi8 ▸ hi8Le, hi8Mod, _, hi8Eq.symm ▸ hS1, hml2⟩
  · have hiLe4 : i.toNat ≤ n4 := Nat.le_trans hiLe (nat_sub_mod_two_mul_le n.toNat 4)
    have hiMod4 : i.toNat % 4 = 0 := nat_mod_of_two_mul_mod hiMod8
    fsteps_straight
    refine wp_loop_inv_mu (ts := [i64])
      (fun (i, ()) ml2 => i.toNat ≤ n4 ∧ i.toNat % 4 = 0 ∧
        ∃ cur2 : List (BitVec 64),
          axpyPrefixInv dstWs srcWs scale n.toNat i.toNat cur2 ∧
          (array64 dstPtr cur2 ⋆ array64 srcPtr srcWs ⋆ R) ml2)
      (fun (i, ()) => n4 - i.toNat)
      (fun J2 hJ2 => by fsteps_straight; exact hJ2 (i, ()) ml ⟨hiLe4, hiMod4, cur, hPref, hml⟩)
      (fun J2 (i, ()) ml2 hinv2 ih2 => ?_)
    rcases hinv2 with ⟨hiLe2, hiMod4, cur2, hPref2, hml2⟩
    have hcur2L : cur2.length = n.toNat := hPref2.1
    fsteps_straight
    refine wp_jnz_split (fun hiLtB => ?_) (fun _ => ?_)
    · have hiLt : i.toNat < n4 := lt_of_jnz_ult hn4Eq hiLtB
      obtain ⟨hi4, hi4Le, hiMeas, hi4Mod⟩ :=
        bv64_step_pow2_toNat (by decide) hiLt hiMod4 hn4Mod hn4Lt58
      have hi4LeN : i.toNat + 4 ≤ n.toNat := Nat.le_trans hi4Le hn4Le
      fsteps_straight
      refine wp_ld_vecF64 (d := 2) i.toNat (sep2_2 hml2) (bv64_addr_idx srcPtr i)
        (hsrcL.symm ▸ hi4LeN) hw4 ?_
      fsteps_straight
      refine wp_ld_vecF64 (d := 2) i.toNat (sep2_1 hml2) (bv64_addr_idx dstPtr i)
        (hcur2L.symm ▸ hi4LeN) hw4 ?_
      fsteps_straight
      rename_i hd0
      refine wp_st_vecF64 (d := 2) i.toNat hml2 (bv64_addr_idx dstPtr i)
        (hcur2L.symm ▸ hi4LeN) hw4 fun ml3 hml3 => ?_
      have hS0 := axpyPrefixInv_stepVec (d := 2) hi4LeN hsrcL hPref2 (lane_splatV4 scale) hd0
      fsteps_straight
      exact ih2 (i + 4#64, ()) ml3 hiMeas ⟨hi4 ▸ hi4Le, hi4Mod, _, hi4.symm ▸ hS0, hml3⟩
    · fsteps_straight
      exact hJtail i cur2 ml2 (Nat.le_trans hiLe2 hn4Le) hPref2 hml2

private theorem bwen_vsolv_axpy_wp_rel (Γ : Env)
    (dstPtr srcPtr scale n : BitVec 64) (mem : Mem 64) (Q : Post []) (X : XPost)
    (dstWs srcWs : List (BitVec 64)) (R : Mem 64 → Prop)
    (hm : (array64 dstPtr dstWs ⋆ array64 srcPtr srcWs ⋆ R) mem)
    (hdstL : dstWs.length = n.toNat) (hsrcL : srcWs.length = n.toNat) (hn58 : n.toNat < 2 ^ 58)
    (hQ : ∀ (dstWs' : List (BitVec 64)) (m' : Mem 64),
      dstWs'.length = n.toNat →
      (array64 dstPtr dstWs' ⋆ array64 srcPtr srcWs ⋆ R) m' →
      (∀ i : Fin n.toNat,
        axpyElemOk scale (srcWs.getD i.val 0#64) (dstWs.getD i.val 0#64)
          (dstWs'.getD i.val 0#64)) →
      Q () m') :
    Func.wp Γ bwen_vsolv_axpy_body (dstPtr, srcPtr, scale, n, ()) mem Q X := by
  unfold Func.wp bwen_vsolv_axpy_body
  have hnLt64 : n.toNat < 2 ^ 64 := nat_lt_pow64_of_lt58 hn58
  fsteps_straight
  refine wp_join_eb (ts := [i64])
    (fun (i0, ()) m0 => i0.toNat ≤ n.toNat ∧
      ∃ cur0 : List (BitVec 64),
        axpyPrefixInv dstWs srcWs scale n.toNat i0.toNat cur0 ∧
        (array64 dstPtr cur0 ⋆ array64 srcPtr srcWs ⋆ R) m0)
    (fun J hJ => ?_) (fun _ (i0, ()) m0 ⟨hi0, cur0, hPref0, hm0⟩ => ?_)
  · fsteps_straight
    refine wp_jnz_split (fun hn256B => ?_) (fun _ => ?_)
    · have hn256 : 256 ≤ n.toNat := decide_eq_true_iff.mp hn256B
      fsplit_wp (bwen_vsolv_axpy_tier1_wp hm hdstL hsrcL hn58 hn256
        (fun i cur m' hi hP hm' => hJ (i, ()) m' ⟨hi, cur, hP, hm'⟩))
    · fsteps_straight
      refine wp_join_eb (ts := [i64])
        (fun (i0, ()) m0 => i0.toNat ≤ n.toNat ∧
          ∃ cur0 : List (BitVec 64),
            axpyPrefixInv dstWs srcWs scale n.toNat i0.toNat cur0 ∧
            (array64 dstPtr cur0 ⋆ array64 srcPtr srcWs ⋆ R) m0)
        (fun J2 hJ2 => ?_) (fun _ (i0, ()) m0 h0 => by fsteps_straight; exact hJ (i0, ()) m0 h0)
      fsteps_straight
      refine wp_jnz_split (fun hn128B => ?_) (fun _ => ?_)
      · have hn128 : 128 ≤ n.toNat := decide_eq_true_iff.mp hn128B
        fsplit_wp (bwen_vsolv_axpy_tier2_wp hm hdstL hsrcL hn58 hn128
          (fun i cur m' hi hP hm' => hJ2 (i, ()) m' ⟨hi, cur, hP, hm'⟩))
      · have hn4Eq : (n &&& 18446744073709551612#64).toNat = n.toNat - n.toNat % 4 :=
          bv64_and_not_pow2_sub1_toNat 2 (by decide) n
        let n4 := n.toNat - n.toNat % 4
        have hn4Le : n4 ≤ n.toNat := Nat.sub_le _ _
        fsteps_straight
        refine wp_loop_inv_mu (ts := [i64])
          (fun (i, ()) ml => i.toNat ≤ n4 ∧ i.toNat % 4 = 0 ∧
            ∃ cur : List (BitVec 64),
              axpyPrefixInv dstWs srcWs scale n.toNat i.toNat cur ∧
              (array64 dstPtr cur ⋆ array64 srcPtr srcWs ⋆ R) ml)
          (fun (i, ()) => n4 - i.toNat)
          (fun J1 hJ1 => by
            fsteps_straight
            exact hJ1 (0#64, ()) mem ⟨Nat.zero_le _, rfl, dstWs, ⟨hdstL, fun _ => by simp⟩, hm⟩)
          (fun J1 (i, ()) ml hinv1 ih1 => ?_)
        rcases hinv1 with ⟨hiLe, hiMod4, cur, hPref, hml⟩
        have hcurL : cur.length = n.toNat := hPref.1
        fsteps_straight
        refine wp_jnz_split (fun hiLtB => ?_) (fun _ => ?_)
        · have hiLt : i.toNat < n4 := lt_of_jnz_ult hn4Eq hiLtB
          obtain ⟨hi4, hi3, hiMeas, hi4Le, hi4Mod⟩ := bv64_measure_sub4 hiLt hiMod4 hnLt64
          have hi4LeN : i.toNat + 4 ≤ n.toNat := Nat.le_trans (hi4 ▸ hi4Le) hn4Le
          have hi0Lt : i.toNat < n.toNat :=
            Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hi4LeN
          have hi1Lt : i.toNat + 1 < n.toNat := nat_add_lt_of_add_le hi4LeN (by decide)
          have hi2Lt : i.toNat + 2 < n.toNat := nat_add_lt_of_add_le hi4LeN (by decide)
          have hi1_64 : i.toNat + 1 < 2 ^ 64 := Nat.lt_trans hi1Lt hnLt64
          have hi2_64 : i.toNat + 2 < 2 ^ 64 := Nat.lt_trans hi2Lt hnLt64
          have hi3_64 : i.toNat + 3 < 2 ^ 64 := Nat.lt_trans hi3 hnLt64
          fsteps_straight
          refine wp_ld_f64 i.toNat (sep2_2 hml) (bv64_addr_idx srcPtr i)
            (hsrcL.symm ▸ hi0Lt) ?_
          fsteps_straight
          refine wp_ld_f64 i.toNat (sep2_1 hml) (bv64_addr_idx dstPtr i) (hcurL.symm ▸ hi0Lt) ?_
          fsteps_straight
          rename_i hr0
          refine wp_st_f64 i.toNat hml (bv64_addr_idx dstPtr i) (hcurL.symm ▸ hi0Lt)
            fun ml1 hml1 => ?_
          have hp0L : (cur.set i.toNat r).length = n.toNat := (List.length_set).trans hcurL
          fsteps_straight
          refine wp_ld_f64 (i.toNat + 1) (sep2_2 hml1) (bv64_addr_idx_add srcPtr i 1 hi1_64)
            (hsrcL.symm ▸ hi1Lt) ?_
          fsteps_straight
          refine wp_ld_f64 (i.toNat + 1) (sep2_1 hml1) (bv64_addr_idx_add dstPtr i 1 hi1_64)
            (hp0L.symm ▸ hi1Lt) ?_
          fsteps_straight
          rename_i r0 hr1
          refine wp_st_f64 (i.toNat + 1) hml1 (bv64_addr_idx_add dstPtr i 1 hi1_64)
            (hp0L.symm ▸ hi1Lt) fun ml2 hml2 => ?_
          have hp1L : ((cur.set i.toNat r0).set (i.toNat + 1) r).length = n.toNat :=
            (List.length_set).trans hp0L
          fsteps_straight
          refine wp_ld_f64 (i.toNat + 2) (sep2_2 hml2) (bv64_addr_idx_add srcPtr i 2 hi2_64)
            (hsrcL.symm ▸ hi2Lt) ?_
          fsteps_straight
          refine wp_ld_f64 (i.toNat + 2) (sep2_1 hml2) (bv64_addr_idx_add dstPtr i 2 hi2_64)
            (hp1L.symm ▸ hi2Lt) ?_
          fsteps_straight
          rename_i r1 hr2
          refine wp_st_f64 (i.toNat + 2) hml2 (bv64_addr_idx_add dstPtr i 2 hi2_64)
            (hp1L.symm ▸ hi2Lt) fun ml3 hml3 => ?_
          have hp2L :
              (((cur.set i.toNat r0).set (i.toNat + 1) r1).set (i.toNat + 2) r).length = n.toNat :=
            (List.length_set).trans hp1L
          fsteps_straight
          refine wp_ld_f64 (i.toNat + 3) (sep2_2 hml3) (bv64_addr_idx_add srcPtr i 3 hi3_64)
            (hsrcL.symm ▸ hi3) ?_
          fsteps_straight
          refine wp_ld_f64 (i.toNat + 3) (sep2_1 hml3) (bv64_addr_idx_add dstPtr i 3 hi3_64)
            (hp2L.symm ▸ hi3) ?_
          fsteps_straight
          rename_i r2 hr3
          refine wp_st_f64 (i.toNat + 3) hml3 (bv64_addr_idx_add dstPtr i 3 hi3_64)
            (hp2L.symm ▸ hi3) fun ml4 hml4 => ?_
          fsteps_straight
          have hStep := axpyPrefixInv_step4 hi3 hPref hr0 hr1 hr2 hr3
          exact ih1 (i + 4#64, ()) ml4 hiMeas ⟨hi4Le, hi4Mod, _, hi4.symm ▸ hStep, hml4⟩
        · fsteps_straight
          exact hJ2 (i, ()) ml ⟨Nat.le_trans hiLe hn4Le, cur, hPref, hml⟩
  · fsteps_straight
    refine wp_loop_inv_mu (ts := [i64])
      (fun (j, ()) ml2 => j.toNat ≤ n.toNat ∧
        ∃ cur2 : List (BitVec 64),
          axpyPrefixInv dstWs srcWs scale n.toNat j.toNat cur2 ∧
          (array64 dstPtr cur2 ⋆ array64 srcPtr srcWs ⋆ R) ml2)
      (fun (j, ()) => n.toNat - j.toNat)
      (fun J2 hJ2 => by fsteps_straight; exact hJ2 (i0, ()) m0 ⟨hi0, cur0, hPref0, hm0⟩)
      (fun J2 (j, ()) ml2 hinv2 ih2 => ?_)
    rcases hinv2 with ⟨hjLe, cur2, hPref2, hml2⟩
    have hcur2L : cur2.length = n.toNat := hPref2.1
    fsteps_straight
    refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLt : j.toNat < n.toNat := decide_eq_true_iff.mp hjLtB
      obtain ⟨hj1, hj1Le, hjMeas⟩ := bv64_measure_sub1 hjLt hnLt64
      fsteps_straight
      refine wp_ld_f64 j.toNat (sep2_2 hml2) (bv64_addr_idx srcPtr j) (hsrcL.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_ld_f64 j.toNat (sep2_1 hml2) (bv64_addr_idx dstPtr j) (hcur2L.symm ▸ hjLt) ?_
      fsteps_straight
      rename_i hrNew
      refine wp_st_f64 j.toNat hml2 (bv64_addr_idx dstPtr j) (hcur2L.symm ▸ hjLt)
        fun ml3 hml3 => ?_
      fsteps_straight
      have hStep := axpyPrefixInv_step1 hjLt hPref2 hrNew
      exact ih2 (j + 1#64, ()) ml3 hjMeas ⟨hj1Le, _, hj1.symm ▸ hStep, hml3⟩
    · have hjEq : j.toNat = n.toNat := eq_of_le_of_not_ult rfl hjLe hjGeB
      fsteps_straight
      refine hQ cur2 ml2 hcur2L hml2 fun idx => ?_
      have h := hPref2.2 idx
      simp only [hjEq, idx.isLt, ↓reduceIte] at h
      exact h

public theorem bwen_vsolv_axpy_wp (Γ : Env) :
    ∀ xs m Q X, bwenVsolvAxpySpec xs m Q X → Func.wp Γ bwen_vsolv_axpy_body xs m Q X := by
  rintro ⟨dstPtr, srcPtr, scale, n, ⟨⟩⟩ mem Q X ⟨dstWs, srcWs, R, hm, hdstL, hsrcL, hn58, hQ⟩
  refine bwen_vsolv_axpy_wp_rel Γ dstPtr srcPtr scale n mem Q X dstWs srcWs R hm hdstL hsrcL hn58
    fun dstWs' m' hlen hm' hRel => hQ dstWs' m' hlen hm' fun i hS hSrc hDst => ?_
  have hNotNan := (ffma_nearestOrOverflow hS hSrc hDst).1
  exact floatResultRel_eq_pack_of_res_not_nan (hRel i) hNotNan

/-! ## 4. `bwen_vsolv_refresh_residual_wp` -/

private def RefreshGood (P : UnifiedProb) (betaWs : List (BitVec 64)) (Mr : Rat) : Prop :=
  0 ≤ Mr ∧
  (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
  (∀ i : Fin P.n,
    (P.y i).abs +
      finSum (fun j : Fin P.p => (P.X i j * f64ValRat (betaWs.getD j.val 0#64)).abs) ≤ Mr) ∧
  2 * Mr + 2 * (P.p : Rat) * eta64 < pow2Z 900

private def refreshRowInv (P : UnifiedProb) (betaWs : List (BitVec 64))
    (j : Nat) (rCur : List (BitVec 64)) : Prop :=
  j ≤ P.p ∧ rCur.length = P.n ∧
  ∀ (Mr : Rat), RefreshGood P betaWs Mr →
    let β : RVec P.p := fun k => f64ValRat (betaWs.getD k.val 0#64)
    ∀ i : Fin P.n,
      let E := P.y i - rangeSum 0 j (fun k => P.X i k * β k)
      let A := (P.y i).abs + rangeSum 0 j (fun k => (P.X i k * β k).abs)
      f64IsFinite (rCur.getD i.val 0#64) = true ∧
      (f64ValRat (rCur.getD i.val 0#64) - E).abs ≤
        (ratPow (1 + u64) j - 1) * A + fmaEtaCoeff u64 j * eta64

private theorem rangeSum_le_finSum_nonneg {p : Nat} (j : Nat) {f : Fin p → Rat}
    (hf : ∀ k, 0 ≤ f k) : rangeSum 0 j f ≤ finSum f := by
  unfold rangeSum
  refine finSum_le fun k => ?_
  by_cases h : 0 ≤ k.val ∧ k.val < j
  · simp only [h]; exact Rat.le_refl
  · simp only [h, ite_false]; exact hf k

private theorem rangeSum_abs_le {p : Nat} (j : Nat) (f : Fin p → Rat) :
    (rangeSum 0 j f).abs ≤ rangeSum 0 j (fun k => (f k).abs) := by
  unfold rangeSum
  refine Rat.le_trans (finSum_abs_le_l1 _) ?_
  unfold l1Norm
  refine finSum_le fun k => ?_
  dsimp only
  by_cases h : 0 ≤ k.val ∧ k.val < j
  · simp only [h]; exact Rat.le_refl
  · simp only [h, ite_false]; rw [show (0 : Rat).abs = 0 by decide]; exact Rat.le_refl

private theorem refreshRowInv_init {P : UnifiedProb} {yWs betaWs rCur : List (BitVec 64)}
    (hrL : rCur.length = P.n)
    (hY : ∀ i : Fin P.n,
      f64IsFinite (yWs.getD i.val 0#64) = true ∧ f64ValRat (yWs.getD i.val 0#64) = P.y i)
    (hCopy : ∀ i : Fin P.n, rCur.getD i.val 0#64 = yWs.getD i.val 0#64) :
    refreshRowInv P betaWs 0 rCur := by
  refine ⟨Nat.zero_le _, hrL, fun _ _ i => ?_⟩
  rw [hCopy i, rangeSum_empty, rangeSum_empty, (hY i).2, ratPow_zero, fmaEtaCoeff]
  refine ⟨(hY i).1, ?_⟩
  rw [show P.y i - 0 = P.y i by grind, show P.y i - P.y i = 0 by grind,
    show (0 : Rat).abs = 0 by decide]
  grind

private theorem refreshRowInv_step_zero {P : UnifiedProb} {betaWs rCur : List (BitVec 64)}
    {j : Nat} (hj : j < P.p) (hInv : refreshRowInv P betaWs j rCur)
    (hZero : fcmpLeaf .ne .d (betaWs.getD j 0#64) 0#64 = false) :
    refreshRowInv P betaWs (j + 1) rCur := by
  rcases hInv with ⟨_, hrL, hRows⟩
  refine ⟨hj, hrL, fun Mr hGood i => ?_⟩
  have hbjF : f64IsFinite (betaWs.getD j 0#64) = true := hGood.2.1 ⟨j, hj⟩
  have hbj0 : f64ValRat (betaWs.getD j 0#64) = 0 := by
    by_cases h0 : f64ValRat (betaWs.getD j 0#64) = 0
    · exact h0
    · exfalso
      have ht := (fcmpLeaf_ne_zero_iff hbjF).mpr h0
      exact Bool.false_ne_true (hZero.symm.trans ht)
  obtain ⟨hrF, hrErr⟩ := hRows Mr hGood i
  refine ⟨hrF, ?_⟩
  dsimp only at hrErr ⊢
  rw [rangeSum_step (Nat.zero_le j) hj, rangeSum_step (Nat.zero_le j) hj]
  have hz1 : P.X i ⟨j, hj⟩ * f64ValRat (betaWs.getD j 0#64) = 0 := by rw [hbj0]; grind
  rw [hz1, show (0 : Rat).abs = 0 by decide]
  have hA_nn : 0 ≤ (P.y i).abs + rangeSum 0 j
      (fun k => (P.X i k * f64ValRat (betaWs.getD k.val 0#64)).abs) := by
    have h1 := rat_abs_nonneg (P.y i)
    have h2 := rangeSum_nonneg (p := P.p) (g0 := 0) (g1 := j)
      (f := fun k => (P.X i k * f64ValRat (betaWs.getD k.val 0#64)).abs)
      (fun k _ _ => rat_abs_nonneg _)
    grind
  have hPowMono := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.le_succ j)
  have hEtaMono := fmaEtaCoeff_le_succ (Rat.le_of_lt u64_pos) j
  have hm1 := Rat.mul_le_mul_of_nonneg_right (by grind : ratPow (1 + u64) j - 1 ≤
    ratPow (1 + u64) (j + 1) - 1) hA_nn
  have hm2 := Rat.mul_le_mul_of_nonneg_right hEtaMono (Rat.le_of_lt eta64_pos)
  grind

private theorem refreshRowInv_step_axpy {P : UnifiedProb}
    {betaWs xjWs rCur rNext : List (BitVec 64)}
    {j : Nat} (hj : j < P.p) (hInv : refreshRowInv P betaWs j rCur)
    (hrNextL : rNext.length = P.n)
    (hXCol : ∀ i : Fin P.n,
      f64IsFinite (xjWs.getD i.val 0#64) = true ∧ f64ValRat (xjWs.getD i.val 0#64) = P.X i ⟨j, hj⟩)
    (hAxpy : ∀ i : Fin P.n,
      f64IsFinite (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) = true →
      f64IsFinite (xjWs.getD i.val 0#64) = true →
      f64IsFinite (rCur.getD i.val 0#64) = true →
      rNext.getD i.val 0#64 =
        f64Fma (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64)
          (xjWs.getD i.val 0#64) (rCur.getD i.val 0#64)) :
    refreshRowInv P betaWs (j + 1) rNext := by
  rcases hInv with ⟨_, _, hRows⟩
  refine ⟨hj, hrNextL, fun Mr hGood i => ?_⟩
  obtain ⟨hrF, hrErr⟩ := hRows Mr hGood i
  rcases hGood with ⟨_, hβFin, hMr, hBd⟩
  have hbjF : f64IsFinite (betaWs.getD j 0#64) = true := hβFin ⟨j, hj⟩
  have hnegF : f64IsFinite (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) = true := by
    rw [f64IsFinite_fneg]; exact hbjF
  have hnegV : f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) =
      -f64ValRat (betaWs.getD j 0#64) := f64ValRat_neg _
  have ⟨hxiF, hxiV⟩ := hXCol i
  have hEq : rNext.getD i.val 0#64 =
      f64Fma (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64)
        (xjWs.getD i.val 0#64) (rCur.getD i.val 0#64) := hAxpy i hnegF hxiF hrF
  have ⟨hNotNan, _⟩ := ffma_nearestOrOverflow hnegF hxiF hrF
  have hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64))
      (unpackFloat .d (xjWs.getD i.val 0#64))
      (unpackFloat .d (rCur.getD i.val 0#64))) (rNext.getD i.val 0#64) := by
    unfold floatResultRel
    rw [hNotNan]
    exact hEq
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hjLeP : j ≤ P.p := Nat.le_of_lt hj
  have hcLe : fmaEtaCoeff u64 j ≤ 2 * (P.p : Rat) := by
    have hj21 : j ≤ 2 ^ 21 := Nat.le_trans hjLeP (nat_le_pow21_of_maxDim hpM)
    have h1 := fmaEtaCoeff_u64_le_two_mul hj21
    have h2 : (j : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hjLeP
    grind
  let β : RVec P.p := fun k => f64ValRat (betaWs.getD k.val 0#64)
  let E0 := P.y i - rangeSum 0 j (fun k => P.X i k * β k)
  let A0 := (P.y i).abs + rangeSum 0 j (fun k => (P.X i k * β k).abs)
  have hA0_nn : 0 ≤ A0 := by
    have h1 := rat_abs_nonneg (P.y i)
    have h2 := rangeSum_nonneg (p := P.p) (g0 := 0) (g1 := j)
      (f := fun k => (P.X i k * β k).abs) (fun k _ _ => rat_abs_nonneg _)
    dsimp only [A0]; grind
  have hE0_abs : E0.abs ≤ A0 := by
    have h1 := rat_abs_add_le (P.y i) (-(rangeSum 0 j (fun k => P.X i k * β k)))
    rw [rat_abs_neg, show P.y i + -(rangeSum 0 j (fun k => P.X i k * β k)) = E0 by
      dsimp only [E0]; grind] at h1
    have h2 := rangeSum_abs_le j (fun k => P.X i k * β k)
    dsimp only [A0]; grind
  have hProdEq : f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64) = -(P.X i ⟨j, hj⟩ * β ⟨j, hj⟩) := by
    rw [hnegV, hxiV]; dsimp only [β]; grind
  have hProdAbs : (f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64)).abs = (P.X i ⟨j, hj⟩ * β ⟨j, hj⟩).abs := by
    rw [hProdEq, rat_abs_neg]
  have hA1Le : A0 + (f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64)).abs ≤ Mr := by
    rw [hProdAbs]
    have hstep : A0 + (P.X i ⟨j, hj⟩ * β ⟨j, hj⟩).abs =
        (P.y i).abs + rangeSum 0 (j + 1) (fun k => (P.X i k * β k).abs) := by
      rw [rangeSum_step (Nat.zero_le j) hj]; dsimp only [A0]; grind
    rw [hstep]
    have hle := rangeSum_le_finSum_nonneg (j + 1) (f := fun k => (P.X i k * β k).abs)
      (fun k => rat_abs_nonneg _)
    have hmi := hMr i
    dsimp only [β] at hle; grind
  have hSt := fma_acc_step hpM hjLeP hcLe hnegF hxiF hrF hA0_nn hE0_abs hrErr hA1Le hBd hRel
  refine ⟨hSt.2.1, ?_⟩
  have hE1 : E0 + f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64) =
      P.y i - rangeSum 0 (j + 1) (fun k => P.X i k * β k) := by
    rw [hProdEq, rangeSum_step (Nat.zero_le j) hj]; dsimp only [E0]; grind
  have hA1 : A0 + (f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64)).abs =
      (P.y i).abs + rangeSum 0 (j + 1) (fun k => (P.X i k * β k).abs) := by
    rw [hProdAbs, rangeSum_step (Nat.zero_le j) hj]; dsimp only [A0]; grind
  have hErr' := hSt.2.2.1
  rw [hE1, hA1] at hErr'
  exact hErr'

private theorem refreshRowInv_finish {P : UnifiedProb} {betaWs rCur : List (BitVec 64)}
    (hInv : refreshRowInv P betaWs P.p rCur) :
    ∀ (Mr : Rat),
      0 ≤ Mr →
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) →
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ i : Fin P.n, (P.y i).abs + finSum (fun j : Fin P.p => (P.X i j * β j).abs) ≤ Mr) →
      2 * Mr + 2 * (P.p : Rat) * eta64 < pow2Z 900 →
      ∀ i : Fin P.n,
        f64IsFinite (rCur.getD i.val 0#64) = true ∧
        (f64ValRat (rCur.getD i.val 0#64) - P.res β i).abs ≤
          2 * (P.p : Rat) * u64 * Mr + 2 * (P.p : Rat) * eta64 := by
  intro Mr hMrNN hβFin β hMr hBd i
  obtain ⟨hrF, hrErr⟩ := hInv.2.2 Mr ⟨hMrNN, hβFin, hMr, hBd⟩ i
  refine ⟨hrF, ?_⟩
  rw [rangeSum_full, rangeSum_full] at hrErr
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hp21 : P.p ≤ 2 ^ 21 := nat_le_pow21_of_maxDim hpM
  have hpowLe := ratPow_one_add_u64_sub_one_le hp21
  have hetaLe := fmaEtaCoeff_u64_le_two_mul hp21
  have hpowNN : 0 ≤ ratPow (1 + u64) P.p - 1 := by
    have := ratPow_one_add_u64_ge_one P.p; grind
  have hm1 := Rat.mul_le_mul_of_nonneg_left (hMr i) hpowNN
  have hm2 := Rat.mul_le_mul_of_nonneg_right hpowLe hMrNN
  have hm3 := Rat.mul_le_mul_of_nonneg_right hetaLe (Rat.le_of_lt eta64_pos)
  have hresEq : P.y i - finSum (fun k => P.X i k * β k) = P.res β i := rfl
  rw [hresEq] at hrErr
  grind

private theorem wp_refr_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {B C D E R : Mem 64 → Prop} {probPtr : BitVec 64} {probWs : List (BitVec 64)}
    (idx : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 probPtr probWs ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * idx))
    (hi : idx < probWs.length) (hv : probWs[idx]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m :=
  wp_ld_i64 idx v (fperm% hm) ha hi hv hk

private theorem wp_refr_ld_y {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {A B D E R : Mem 64 → Prop} {yPtr : BitVec 64} {yWs : List (BitVec 64)} (idx : Nat)
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (A ⋆ B ⋆ array64 yPtr yWs ⋆ D ⋆ E ⋆ R) m)
    (ha : a.val = yPtr + BitVec.ofNat 64 (8 * idx)) (hi : idx < yWs.length)
    (hk : wp Γ Q X (k (yWs.getD idx 0#64)) m) :
    wp Γ Q X (.load f64 a k) m :=
  wp_ld_f64 idx (fperm% hm) ha hi hk

private theorem wp_refr_st_r {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {A B C D R : Mem 64 → Prop} {rPtr : BitVec 64} {rCur : List (BitVec 64)} (idx : Nat)
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (A ⋆ B ⋆ C ⋆ D ⋆ array64 rPtr rCur ⋆ R) m)
    (ha : a.val = rPtr + BitVec.ofNat 64 (8 * idx)) (hi : idx < rCur.length)
    (hk : ∀ m', (A ⋆ B ⋆ C ⋆ D ⋆ array64 rPtr (rCur.set idx v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64_f64 v.val hi (fperm% hm)
  ⟨ha ▸ hok, hk _ (fperm% (ha ▸ hst))⟩

private theorem wp_refr_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {A B C E R : Mem 64 → Prop} {betaPtr : BitVec 64} {betaWs : List (BitVec 64)} (idx : Nat)
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (A ⋆ B ⋆ C ⋆ array64 betaPtr betaWs ⋆ E ⋆ R) m)
    (ha : a.val = betaPtr + BitVec.ofNat 64 (8 * idx)) (hi : idx < betaWs.length)
    (hk : wp Γ Q X (k (betaWs.getD idx 0#64)) m) :
    wp Γ Q X (.load f64 a k) m :=
  wp_ld_f64 idx (fperm% hm) ha hi hk

/-- `bwen_vsolv_refresh_residual` satisfies `bwenVsolvRefreshResidualSpec`. -/
public theorem bwen_vsolv_refresh_residual_wp (Γ : Env)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec) :
    ∀ xs m Q X, bwenVsolvRefreshResidualSpec xs m Q X →
      Func.wp Γ bwen_vsolv_refresh_residual_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, rPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, rWs, R, hm, hVal, hbetaL, hrL, hQ⟩
  unfold Func.wp bwen_vsolv_refresh_residual_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hPnLt64 : P.n < 2 ^ 64 := Nat.lt_of_le_of_lt hPnMax (by decide)
  have hPpLt64 : P.p < 2 ^ 64 := Nat.lt_of_le_of_lt hPpMax (by decide)
  have hXLen : pb.xWs.length = P.n * P.p := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hVal; exact h
  have hYLen : pb.yWs.length = P.n := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hVal; exact h
  have hXVal : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧
      f64ValRat (pb.xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hVal; exact h
  have hYVal : ∀ i : Fin P.n,
      f64IsFinite (pb.yWs.getD i.val 0#64) = true ∧ f64ValRat (pb.yWs.getD i.val 0#64) = P.y i := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hVal; exact h
  let Rrest : Mem 64 → Prop :=
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R
  let probWs : List (BitVec 64) :=
    [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
     ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW]
  have hMemEq : ∀ (rCur : List (BitVec 64)) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 rPtr rCur ⋆ R) m0 ↔
      (array64 probPtr probWs ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 betaPtr betaWs ⋆ array64 rPtr rCur ⋆ Rrest) m0 := by
    intro rCur m0
    unfold ProbMem BwenProbMem BwenProbStruct.toWords
    dsimp only [Rrest, probWs]
    constructor <;> intro h <;> exact fperm% h
  have hm0 := (hMemEq rWs mem).mp hm
  clear hm
  fsteps_straight
  refine wp_refr_ld_prob 0 ps.n hm0 (BitVec.add_zero probPtr).symm
    (list_lt 13 rfl (by decide)) rfl ?_
  fsteps_straight
  refine wp_refr_ld_prob 1 ps.p hm0 rfl (list_lt 13 rfl (by decide)) rfl ?_
  fsteps_straight
  -- Loop 1: `while (i < n) { r[i] = prob->y[i]; i = i + 1; }`
  refine wp_loop_inv_mu (ts := [i64])
    (fun (i, ()) m1 => i.toNat ≤ P.n ∧
      ∃ rCur : List (BitVec 64), rCur.length = P.n ∧
        (∀ idx : Fin P.n, idx.val < i.toNat →
          rCur.getD idx.val 0#64 = pb.yWs.getD idx.val 0#64) ∧
        (array64 probPtr probWs ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 betaPtr betaWs ⋆ array64 rPtr rCur ⋆ Rrest) m1)
    (fun (i, ()) => P.n - i.toNat)
    (fun J1 hJ1 => ?_) (fun J1 (i, ()) m1 hinv1 ih1 => ?_)
  · fsteps_straight
    exact hJ1 (0#64, ()) mem
      ⟨Nat.zero_le _, rWs, hrL, fun _ h => absurd h (Nat.not_lt_zero _), hm0⟩
  · rcases hinv1 with ⟨hiLe, rCur, hrCurL, hCopied, hm1⟩
    fsteps_straight
    refine wp_jnz_split (fun hiLtB => ?_) (fun hiGeB => ?_)
    · have hiLt : i.toNat < P.n := hPn ▸ (decide_eq_true_iff.mp hiLtB)
      obtain ⟨hi1, hi1Le, hiMeas⟩ := bv64_measure_sub1 hiLt hPnLt64
      fsteps_straight
      refine wp_refr_ld_prob 4 ps.pY hm1 rfl (list_lt 13 rfl (by decide)) rfl ?_
      fsteps_straight
      refine wp_refr_ld_y i.toNat hm1 (bv64_addr_idx ps.pY i) (hYLen.symm ▸ hiLt) ?_
      fsteps_straight
      refine wp_refr_st_r i.toNat hm1 (bv64_addr_idx rPtr i) (hrCurL.symm ▸ hiLt)
        fun m1' hm1' => ?_
      fsteps_straight
      refine ih1 (i + 1#64, ()) m1' hiMeas
        ⟨hi1Le, rCur.set i.toNat (pb.yWs.getD i.toNat 0#64),
         (List.length_set).trans hrCurL, fun idx hidx => ?_, hm1'⟩
      rw [show (i + 1#64).toNat = i.toNat + 1 from hi1] at hidx
      by_cases hik : idx.val = i.toNat
      · rw [hik, getD_set_self rCur i.toNat _ 0#64 (hrCurL.symm ▸ hiLt)]
      · rw [getD_set_ne rCur i.toNat idx.val _ 0#64 hik]
        exact hCopied idx (nat_lt_of_lt_succ_ne hidx hik)
    · have hiEq : i.toNat = P.n := eq_of_le_of_not_ult hPn hiLe hiGeB
      have hInitRow : refreshRowInv P betaWs 0 rCur :=
        refreshRowInv_init hrCurL hYVal (fun idx => hCopied idx (hiEq.symm ▸ idx.isLt))
      fsteps_straight
      -- Loop 2: `while (j < p)`
      refine wp_loop_inv_mu (ts := [i64])
        (fun (j, ()) m2 =>
          ∃ r2 : List (BitVec 64),
            refreshRowInv P betaWs j.toNat r2 ∧
            (array64 probPtr probWs ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
              array64 betaPtr betaWs ⋆ array64 rPtr r2 ⋆ Rrest) m2)
        (fun (j, ()) => P.p - j.toNat)
        (fun J2 hJ2 => by fsteps_straight; exact hJ2 (0#64, ()) m1 ⟨rCur, hInitRow, hm1⟩)
        (fun J2 (j, ()) m2 hinv2 ih2 => ?_)
      rcases hinv2 with ⟨r2, hRow2, hm2⟩
      have hjLe2 : j.toNat ≤ P.p := hRow2.1
      have hr2L : r2.length = P.n := hRow2.2.1
      fsteps_straight
      refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
      · have hjLt : j.toNat < P.p := hPp ▸ (decide_eq_true_iff.mp hjLtB)
        fsteps_straight
        refine wp_refr_ld_beta j.toNat hm2 (bv64_addr_idx betaPtr j) (hbetaL.symm ▸ hjLt) ?_
        fsteps_straight
        refine wp_join0
          (fun mNext => ∃ rNext : List (BitVec 64),
            refreshRowInv P betaWs (j.toNat + 1) rNext ∧
            (array64 probPtr probWs ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
              array64 betaPtr betaWs ⋆ array64 rPtr rNext ⋆ Rrest) mNext)
          (fun _ mNext ⟨rNext, hRowNext, hmNext⟩ => ?_)
          (fun J hJ => ?_)
        · obtain ⟨hj1, _, hjMeas⟩ := bv64_measure_sub1 hjLt hPpLt64
          fsteps_straight
          exact ih2 (j + 1#64, ()) mNext hjMeas ⟨rNext, hj1.symm ▸ hRowNext, hmNext⟩
        · fsteps_straight
          refine wp_jnz_split (fun _ => ?_) (fun hZeroB => ?_)
          · -- Branch `bj != 0.0`: call `bwen_vsolv_axpy(r, prob->X + j * n, -bj, n)`
            let xjOff : Nat := j.toNat * P.n
            have hxjMul : (j * ps.n).toNat = xjOff := by
              rw [BitVec.toNat_mul, hPn]
              have h1 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hjLt) hPpMax) hPnMax
              exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 (by decide))
            have hxjAddr : ps.pX + BitVec.ofNat 64 (8 * xjOff) = ps.pX + (j * ps.n) * 8#64 :=
              (addr_mul8 ps.pX (j * ps.n) xjOff hxjMul).symm
            have hxjBound : xjOff + P.n ≤ pb.xWs.length := by
              rw [hXLen, Nat.mul_comm P.n P.p]
              have h1 := Nat.mul_le_mul_right P.n hjLt
              rwa [Nat.succ_mul] at h1
            let xjWs : List (BitVec 64) := (pb.xWs.drop xjOff).take P.n
            have hxjWsL : xjWs.length = P.n := by
              dsimp only [xjWs]; rw [List.length_take, List.length_drop]
              exact Nat.min_eq_left (Nat.le_sub_of_add_le' hxjBound)
            let Rxj : Mem 64 → Prop :=
              array64 ps.pX (pb.xWs.take xjOff) ⋆
              array64 (ps.pX + BitVec.ofNat 64 (8 * (xjOff + P.n))) (pb.xWs.drop (xjOff + P.n))
            have hSliceEq : array64 ps.pX pb.xWs =
                (array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Rxj) := by
              dsimp only [xjWs, Rxj]
              rw [array64_slice_out ps.pX pb.xWs xjOff P.n hxjBound, hxjAddr]
            let Rax : Mem 64 → Prop :=
              array64 probPtr probWs ⋆ Rxj ⋆ array64 ps.pY pb.yWs ⋆
                array64 betaPtr betaWs ⋆ Rrest
            have hmAx : (array64 rPtr r2 ⋆ array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Rax) m2 := by
              rw [hSliceEq] at hm2; dsimp only [Rax]; exact fperm% hm2
            have hxjCol : ∀ i : Fin P.n,
                f64IsFinite (xjWs.getD i.val 0#64) = true ∧
                f64ValRat (xjWs.getD i.val 0#64) = P.X i ⟨j.toNat, hjLt⟩ := by
              intro i
              have hiX : xjOff + i.val < pb.xWs.length :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt xjOff) hxjBound
              have hget : xjWs.getD i.val 0#64 = pb.xWs.getD (xjOff + i.val) 0#64 := by
                rw [getD_eq_getElem _ _ _ (hxjWsL.symm ▸ i.isLt)]
                dsimp only [xjWs]
                rw [List.getElem_take, List.getElem_drop]
                exact getElem_eq_getD pb.xWs 0#64 hiX rfl
              rw [hget]; exact hXVal i ⟨j.toNat, hjLt⟩
            fsteps_straight
            refine wp_refr_ld_prob 3 ps.pX hm2 rfl (list_lt 13 rfl (by decide)) rfl ?_
            fsteps_straight
            refine head_wp_call
              (vs := (rPtr, ps.pX + (j * ps.n) * 8#64,
                betaWs.getD j.toNat 0#64 ^^^ 0x8000000000000000#64, ps.n, ()))
              rfl
              (hAxpy (rPtr, ps.pX + (j * ps.n) * 8#64,
                betaWs.getD j.toNat 0#64 ^^^ 0x8000000000000000#64, ps.n, ())
                m2 _ X
                ⟨r2, xjWs, Rax, hmAx, hr2L.trans hPn.symm, hxjWsL.trans hPn.symm,
                  hPn.symm ▸ Nat.lt_of_le_of_lt hPnMax (by decide),
                  fun rNext mNext hrNextL hmNext hFmaEq => ?_⟩)
            have hRowNext : refreshRowInv P betaWs (j.toNat + 1) rNext := by
              refine refreshRowInv_step_axpy hjLt hRow2 (hrNextL.trans hPn) hxjCol ?_
              intro i hS hSrc hDst
              exact hFmaEq ⟨i.val, hPn.symm ▸ i.isLt⟩ hS hSrc hDst
            have hmBack : (array64 probPtr probWs ⋆ array64 ps.pX pb.xWs ⋆
                array64 ps.pY pb.yWs ⋆ array64 betaPtr betaWs ⋆
                array64 rPtr rNext ⋆ Rrest) mNext := by
              rw [hSliceEq]; dsimp only [Rax] at hmNext; exact fperm% hmNext
            fsteps_straight
            exact hJ mNext ⟨rNext, hRowNext, hmBack⟩
          · -- Branch `bj == 0.0`: skip AXPY
            fsteps_straight
            exact hJ m2 ⟨r2, refreshRowInv_step_zero hjLt hRow2 hZeroB, hm2⟩
      · -- Exit Loop 2 (`j = p`)
        have hjEq : j.toNat = P.p := eq_of_le_of_not_ult hPp hjLe2 hjGeB
        fsteps_straight
        exact hQ r2 m2 hr2L ((hMemEq r2 m2).mpr hm2) (refreshRowInv_finish (hjEq ▸ hRow2))

#assert_std3 bwen_vsolv_dot_wp
#assert_std3 bwen_vsolv_axpy_wp
#assert_std3 bwen_vsolv_refresh_residual_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlasKernels
