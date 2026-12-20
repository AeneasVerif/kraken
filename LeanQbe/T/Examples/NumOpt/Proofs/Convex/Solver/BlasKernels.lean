/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.CoreMath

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

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore.Kit (bv64_addr_idx
  list_lt lt_of_lt_succ_ne nat_sub_succ_lt store_array64_f64 wp_jnz_split
  wp_join_eb wp_join_same_eb r_tr r_al r_ar r_an r_add_le r_sub_le r_le_add_r r_le_add_l
  r_sub_nn r_ml r_mr r_mn r_nn r_u_nn r_e_nn r_1pu_nn r_tri_abs r_two_mul r_le_lt
  r_nle r_nmul r_one_le_mul r_sub_mul)

/-! ## 1. Pure Math, Nat/BitVec & Direct WP Micro-Helpers -/

open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit (rangeFold rangeFold_zero rangeFold_succ)

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private theorem r_1le_1pu : (1 : Rat) ≤ 1 + u64 := r_le_add_r r_u_nn
private theorem r_sub_zero (x : Rat) : x - 0 = x := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_sub1_mul_add (p A c : Rat) : (p - 1) * A + c + A = p * A + c := by
  rw [r_sub_mul, Rat.one_mul,
    show p * A - A + c + A = p * A - A + A + c by ac_rfl, Rat.sub_add_cancel]
private theorem sep_lc (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]
private theorem sep2_1 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (A ⋆ (B ⋆ R)) m := sep_assoc A B R ▸ h
private theorem sep2_1_back {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ R)) m) : (A ⋆ B ⋆ R) m := (sep_assoc A B R).symm ▸ h
private theorem sep2_2 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (B ⋆ (A ⋆ R)) m := sep_assoc B A R ▸ (sep_comm A B ▸ h)
private theorem sep_pull3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ (B ⋆ D))) m := by
  rw [sep_lc B C D, sep_lc A C (B ⋆ D)] at h; exact h
private theorem sep_pull4 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ E)))) m := by
  rw [sep_lc C D E] at h; exact sep_pull3 h
private theorem sep_pull5 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m) : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ F))))) m := by
  rw [sep_lc D E F] at h; exact sep_pull4 h
private theorem sep_put5 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ F))))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m := by
  rw [sep_lc E A, sep_lc E B, sep_lc E C, sep_lc E D] at h; exact h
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
private theorem nat_add_lt_of_add_le {i k l n : Nat} (h : i + k ≤ n) (hl : l < k) : i + l < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl i) h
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
private theorem wp_st_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {B R : Mem 64 → Prop} (idx : Nat)
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ B ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * idx))
    (hi : idx < xs.length)
    (hk : ∀ m', (array64 base (xs.set idx v.val) ⋆ B ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let h := store_array64_f64 v.val hi (sep2_1 hm)
  ⟨ha ▸ h.1, hk _ (sep2_1_back (ha ▸ h.2))⟩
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
private theorem bv64_addr_idx_plus_mul (base j : BitVec 64) (c : Nat) :
    base + j * 8#64 + BitVec.ofNat 64 c * 8#64 = base + BitVec.ofNat 64 (8 * (j.toNat + c)) := by
  rw [← bv64_addr_idx_plus]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_comm]
private abbrev eMul8Add {rs : List Ty} (base i : BitVec 64) (k : K1 rs i64) : Expr Val Cont rs :=
  .let_ (Op.mk (.mul i64) (.var i, .imm 8#64, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) k
private abbrev eUltJnz {rs : List Ty} (a b : Arg Val i64) (t e : Expr Val Cont rs) :
    Expr Val Cont rs :=
  .let_ (Op.mk (.cmp .ult i64 .bool rfl) (a, b, ())) fun p => .jnz (.var p.1) t e
private abbrev eLdVec {rs : List Ty} (d : Nat) (base i : BitVec 64)
    (k : Val (Ty.vec d f64) → Expr Val Cont rs) : Expr Val Cont rs :=
  eMul8Add base i fun p2 => .load (Ty.vec d f64) (.var p2.1) k
private abbrev eLdVecP {rs : List Ty} (d : Nat) (base i cB : BitVec 64)
    (k : Val (Ty.vec d f64) → Expr Val Cont rs) : Expr Val Cont rs :=
  eMul8Add base i fun p2 =>
  .let_ (Op.mk (.mul i64) (.imm cB, .imm 8#64, ())) fun p3 =>
  .let_ (Op.mk (.add i64) (.var p2.1, .var p3.1, ())) fun p4 =>
  .load (Ty.vec d f64) (.var p4.1) k
private abbrev eStVec {rs : List Ty} (d : Nat) (base i : BitVec 64)
    (v : Arg Val (Ty.vec d f64)) (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  eMul8Add base i fun p2 => .store v (.var p2.1) cont
private abbrev eStVecP {rs : List Ty} (d : Nat) (base i cB : BitVec 64)
    (v : Arg Val (Ty.vec d f64)) (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  eMul8Add base i fun p2 =>
  .let_ (Op.mk (.mul i64) (.imm cB, .imm 8#64, ())) fun p3 =>
  .let_ (Op.mk (.add i64) (.var p2.1, .var p3.1, ())) fun p4 =>
  .store v (.var p4.1) cont
private abbrev eLdF64 {rs : List Ty} (base i : BitVec 64)
    (k : Val f64 → Expr Val Cont rs) : Expr Val Cont rs :=
  eMul8Add base i fun p2 => .load f64 (.var p2.1) k
private abbrev eLdF64A {rs : List Ty} (base i cB : BitVec 64)
    (k : Val f64 → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ (Op.mk (.add i64) (.var i, .imm cB, ())) fun p0 => eLdF64 base p0.1 k
private theorem wp_ult_jnz {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.toNat < b.val.toNat → wp Γ Q X t m)
    (he : b.val.toNat ≤ a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (eUltJnz a b t e) m :=
  head_wp_cmp_ult rfl rfl (wp_jnz_split
    (fun h => ht (decide_eq_true_iff.mp h))
    (fun h => he (Nat.not_lt.mp (decide_eq_false_iff_not.mp h))))
private theorem wp_uge_jnz {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat ≤ a.val.toNat → wp Γ Q X t m)
    (he : a.val.toNat < b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m :=
  head_wp_cmp_uge rfl rfl (wp_jnz_split
    (fun h => ht (decide_eq_true_iff.mp h))
    (fun h => he (Nat.not_le.mp (decide_eq_false_iff_not.mp h))))
private theorem wp_3tier_dispatch {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {n : BitVec 64} (c1 c2 : BitVec 64)
    {t1 t2 t3 : Tup Cont [ts] → Expr Val Cont rs}
    {body : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs}
    {jargs : Tup Val ts → Tup (Arg Val) ts}
    (P : Tup Val ts → Mem 64 → Prop)
    (ht1 : c1.toNat ≤ n.toNat → ∀ J : Cont ts, (∀ xs m', P xs m' → J xs m') →
      wp Γ Q X (t1 (J, ())) m)
    (ht2 : c2.toNat ≤ n.toNat → ∀ J : Cont ts, (∀ xs m', P xs m' → J xs m') →
      wp Γ Q X (t2 (J, ())) m)
    (ht3 : ∀ J : Cont ts, (∀ xs m', P xs m' → J xs m') → wp Γ Q X (t3 (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', P xs m' → wp Γ Q X (body (J, ()) xs) m')
    (hjargs : ∀ xs, vals (jargs xs) = xs) :
    wp Γ Q X (.group (sig := [ts]) (fun Js => Blocks.cons (body Js) Blocks.nil) (fun Js =>
      .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var n, .imm c1, ())) fun p1 =>
      .jnz (.var p1.1) (t1 Js)
        (.group (sig := [ts])
          (fun _ => Blocks.cons (fun xs => .jump Js.1 (jargs xs)) Blocks.nil)
          (fun Js2 =>
            .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var n, .imm c2, ())) fun p2 =>
            .jnz (.var p2.1) (t2 Js2) (t3 Js2))))) m :=
  wp_join_eb P (fun J hJ => wp_uge_jnz (fun h1 => ht1 h1 J hJ) (fun _ =>
    wp_join_eb P (fun J2 hJ2 => wp_uge_jnz (fun h2 => ht2 h2 J2 hJ2) (fun _ => ht3 J2 hJ2))
      (fun _ xs m' hP => by change J (vals (jargs xs)) m'; rw [hjargs]; exact hJ xs m' hP))) hbody
private theorem wp_ld_vec_idx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {d : Nat} {base i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val (Ty.vec d f64) → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (hb : i.toNat + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hk : wp Γ Q X (k (vecF64OfList d ((xs.drop i.toNat).take (2 ^ d)))) m) :
    wp Γ Q X (eLdVec d base i k) m :=
  head_wp_mul rfl rfl (head_wp_add rfl rfl
    (wp_ld_vecF64 i.toNat hm (bv64_addr_idx base i) hb hw hk))
private theorem wp_ld_vec_idx_plus {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {d c : Nat} {base i cB : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val (Ty.vec d f64) → Expr Val Cont rs} (hc : cB = BitVec.ofNat 64 c)
    (hm : (array64 base xs ⋆ R) m) (hb : i.toNat + c + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hk : wp Γ Q X (k (vecF64OfList d ((xs.drop (i.toNat + c)).take (2 ^ d)))) m) :
    wp Γ Q X (eLdVecP d base i cB k) m :=
  head_wp_mul rfl rfl (head_wp_add rfl rfl (head_wp_mul rfl rfl (head_wp_add rfl rfl
    (wp_ld_vecF64 (i.toNat + c) hm (hc ▸ bv64_addr_idx_plus_mul base i c) hb hw hk))))
private theorem wp_st_vec_idx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {d : Nat} {base i : BitVec 64} {xs : List (BitVec 64)} {B R : Mem 64 → Prop}
    {v : Arg Val (Ty.vec d f64)} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ B ⋆ R) m) (hb : i.toNat + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hk : ∀ m',
      (array64 base (xs.take i.toNat ++ vecF64ToList d v.val ++ xs.drop (i.toNat + 2 ^ d)) ⋆
        B ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (eStVec d base i v cont) m :=
  head_wp_mul rfl rfl (head_wp_add rfl rfl
    (wp_st_vecF64 i.toNat hm (bv64_addr_idx base i) hb hw hk))
private theorem wp_st_vec_idx_plus {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {d c : Nat} {base i cB : BitVec 64} {xs : List (BitVec 64)} {B R : Mem 64 → Prop}
    {v : Arg Val (Ty.vec d f64)} {cont : Expr Val Cont rs} (hc : cB = BitVec.ofNat 64 c)
    (hm : (array64 base xs ⋆ B ⋆ R) m) (hb : i.toNat + c + 2 ^ d ≤ xs.length)
    (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hk : ∀ m',
      (array64 base (xs.take (i.toNat + c) ++ vecF64ToList d v.val ++
        xs.drop (i.toNat + c + 2 ^ d)) ⋆ B ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (eStVecP d base i cB v cont) m :=
  head_wp_mul rfl rfl (head_wp_add rfl rfl (head_wp_mul rfl rfl (head_wp_add rfl rfl
    (wp_st_vecF64 (i.toNat + c) hm (hc ▸ bv64_addr_idx_plus_mul base i c) hb hw hk))))
private theorem wp_ld_f64_idx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (hi : i.toNat < xs.length)
    (hk : wp Γ Q X (k (xs.getD i.toNat 0#64)) m) :
    wp Γ Q X (eLdF64 base i k) m :=
  head_wp_mul rfl rfl (head_wp_add rfl rfl (wp_ld_f64 i.toNat hm (bv64_addr_idx base i) hi hk))
private theorem wp_ld_f64_idx_add {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Nat} {base i cB : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val f64 → Expr Val Cont rs} (hc : cB = BitVec.ofNat 64 c)
    (hc64 : i.toNat + c < 2 ^ 64) (hm : (array64 base xs ⋆ R) m) (hi : i.toNat + c < xs.length)
    (hk : wp Γ Q X (k (xs.getD (i.toNat + c) 0#64)) m) :
    wp Γ Q X (eLdF64A base i cB k) m :=
  head_wp_add rfl rfl (head_wp_mul rfl rfl (head_wp_add rfl rfl
    (wp_ld_f64 (i.toNat + c) hm (hc ▸ bv64_addr_idx_add base i c hc64) hi hk)))
private theorem wp_dot_elem0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aPtr bPtr i s : BitVec 64} {as bs : List (BitVec 64)} {Ra Rb : Mem 64 → Prop}
    {k : K1 rs f64}
    (hRa : (array64 aPtr as ⋆ Ra) m) (hRb : (array64 bPtr bs ⋆ Rb) m)
    (ha : i.toNat < as.length) (hb : i.toNat < bs.length)
    (hk : ∀ r, floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s)) r → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (eLdF64 aPtr i fun va => eLdF64 bPtr i fun vb =>
      .let_ (Op.mk (.ffma f64) (.var va, .var vb, .var s, ())) k) m :=
  wp_ld_f64_idx hRa ha (wp_ld_f64_idx hRb hb (head_wp_ffma_d rfl rfl rfl hk))
private theorem wp_dot_elem_add {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Nat} {aPtr bPtr i cB s : BitVec 64} {as bs : List (BitVec 64)} {Ra Rb : Mem 64 → Prop}
    {k : K1 rs f64} (hc : cB = BitVec.ofNat 64 c) (hc64 : i.toNat + c < 2 ^ 64)
    (hRa : (array64 aPtr as ⋆ Ra) m) (hRb : (array64 bPtr bs ⋆ Rb) m)
    (ha : i.toNat + c < as.length) (hb : i.toNat + c < bs.length)
    (hk : ∀ r, floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD (i.toNat + c) 0#64)) (unpackFloat .d (bs.getD (i.toNat + c) 0#64))
      (unpackFloat .d s)) r → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (eLdF64A aPtr i cB fun va => eLdF64A bPtr i cB fun vb =>
      .let_ (Op.mk (.ffma f64) (.var va, .var vb, .var s, ())) k) m :=
  wp_ld_f64_idx_add hc hc64 hRa ha
    (wp_ld_f64_idx_add hc hc64 hRb hb (head_wp_ffma_d rfl rfl rfl hk))
private theorem rangeFold_nonneg {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i) (k : Nat) :
    0 ≤ rangeFold f k := by
  induction k with
  | zero => rw [rangeFold_zero]; exact Rat.le_refl
  | succ k ih => rw [rangeFold_succ]; exact r_an ih (hf k)
private abbrev rangeFold_abs_le := VecF64LoopKit.rangeFold_abs_le_sum
private theorem rangeFold_mono_nonneg {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i) :
    ∀ {a b : Nat}, a ≤ b → rangeFold f a ≤ rangeFold f b := by
  intro a b hab
  induction hab with
  | refl => exact Rat.le_refl
  | @step m _ ih => rw [rangeFold_succ]; exact r_tr ih (r_le_add_r (hf m))
private theorem rangeFold_four_lanes (f : Nat → Rat) (q : Nat) :
    rangeFold f (4 * q) =
      (rangeFold (fun k => f (4 * k)) q + rangeFold (fun k => f (4 * k + 1)) q) +
      (rangeFold (fun k => f (4 * k + 2)) q + rangeFold (fun k => f (4 * k + 3)) q) := by
  induction q with
  | zero => simp only [Nat.mul_zero, rangeFold_zero, Rat.add_zero]
  | succ q ih =>
    rw [Nat.mul_succ,
      rangeFold_succ, rangeFold_succ, rangeFold_succ, rangeFold_succ, ih,
      rangeFold_succ (fun k => f (4 * k)) q,
      rangeFold_succ (fun k => f (4 * k + 1)) q,
      rangeFold_succ (fun k => f (4 * k + 2)) q,
      rangeFold_succ (fun k => f (4 * k + 3)) q]
    ac_rfl
private theorem ratPow_one_add_u64_ge_one (d : Nat) : 1 ≤ ratPow (1 + u64) d := by
  have h := ratPow_mono_of_ge_one r_1le_1pu (Nat.zero_le d)
  rwa [ratPow_zero] at h
private theorem fmaEtaCoeff_le_succ {u : Rat} (hu : 0 ≤ u) (k : Nat) :
    fmaEtaCoeff u k ≤ fmaEtaCoeff u (k + 1) := by
  change fmaEtaCoeff u k ≤ (1 + u) * fmaEtaCoeff u k + 1
  rw [Rat.add_mul, Rat.one_mul, Rat.add_assoc]
  exact r_le_add_r (r_an (r_mn hu (fmaEtaCoeff_nonneg hu k)) (r_nle 0 1 rfl))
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
    have h1 := r_tr (r_tri_abs (f64ValRat sOld) E0) (r_add_le hPrev hE0)
    rwa [r_sub1_mul_add] at h1
  have hxAbs : (f64ValRat aBit * f64ValRat bBit + f64ValRat sOld).abs < f64ValRat ivMaxFinP := by
    have h1 := r_tr (rat_abs_add_le (f64ValRat aBit * f64ValRat bBit) (f64ValRat sOld))
      (r_add_le (r_one_le_mul hpow1 (rat_abs_nonneg _)) hsAbs)
    have hA1_nn : 0 ≤ A0 + (f64ValRat aBit * f64ValRat bBit).abs := r_an hA0 (rat_abs_nonneg _)
    have h2 : ratPow (1 + u64) d0 * (f64ValRat aBit * f64ValRat bBit).abs +
        (ratPow (1 + u64) d0 * A0 + c0 * eta64) =
        ratPow (1 + u64) d0 * (A0 + (f64ValRat aBit * f64ValRat bBit).abs) + c0 * eta64 := by
      rw [Rat.mul_add]; ac_rfl
    rw [h2] at h1
    have h3 := r_tr h1 (r_add_le (r_tr (r_mr hpow2 hA1_nn) (r_ml hA1_le (r_nle 0 2 rfl)))
      (r_mr hc0_le r_e_nn))
    exact r_le_lt h3 (r_le_lt (Rat.le_of_lt hBound) pow2Z_900_lt_maxFinP)
  have hFin : f64IsFinite sNew = true :=
    hEq ▸ f64IsFinite_of_nearestOrOverflow_lt hNO hxAbs
  have hMix := ffma_mixedRnErr haF hbF hsOldF (hEq ▸ hFin)
  have hErr := fmaStep_err r_u_nn r_e_nn hA0 hE0 hPrev (hEq ▸ hMix)
  refine ⟨hEq, hFin, hErr, fun h1 h2 => ?_⟩
  rw [hEq]
  exact ffma_nonneg_of_nonneg haF hbF hsOldF (hEq ▸ hFin) (r_an h1 h2)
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
    have h1 := r_tr (r_tri_abs (f64ValRat sL) EL) (r_add_le hL hEL)
    rwa [r_sub1_mul_add] at h1
  have hsRAbs : (f64ValRat sR).abs ≤ ratPow (1 + u64) d * AR + cR * eta64 := by
    have h1 := r_tr (r_tri_abs (f64ValRat sR) ER) (r_add_le hR hER)
    rwa [r_sub1_mul_add] at h1
  have hxAbs : (f64ValRat sL + f64ValRat sR).abs < f64ValRat ivMaxFinP := by
    have h1 := r_tr (rat_abs_add_le (f64ValRat sL) (f64ValRat sR)) (r_add_le hsLAbs hsRAbs)
    have h2 : ratPow (1 + u64) d * AL + cL * eta64 + (ratPow (1 + u64) d * AR + cR * eta64) =
        ratPow (1 + u64) d * (AL + AR) + (cL + cR) * eta64 := by
      rw [Rat.mul_add, Rat.add_mul]; ac_rfl
    rw [h2] at h1
    have h3 := r_tr h1 (r_add_le
      (r_tr (r_mr hpow2 (r_an hAL hAR)) (r_ml hABound (r_nle 0 2 rfl)))
      (r_mr hcSum r_e_nn))
    exact r_le_lt h3 (r_le_lt (Rat.le_of_lt hBound) pow2Z_900_lt_maxFinP)
  have hFin : f64IsFinite sNew = true :=
    hEq ▸ f64IsFinite_of_nearestOrOverflow_lt hNO hxAbs
  have hRelErr := fadd_exact_subnormal_relErr hsLF hsRF (hEq ▸ hFin)
  have hComb := fmaAdd_combine_err r_u_nn r_e_nn hAL hAR hEL hER hL hR (hEq ▸ hRelErr)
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
private theorem fma_c_eta_step_s {u : Rat} (hu : 0 ≤ u) {c : Rat} {k d : Nat}
    (hc : c ≤ (k : Rat) * ratPow (1 + u) d) :
    (1 + u) * c + 1 ≤ ((k + 1 : Nat) : Rat) * ratPow (1 + u) (d + 1) := by
  have h1 : 1 ≤ ratPow (1 + u) (d + 1) := by
    have := ratPow_mono_of_ge_one (r_le_add_r hu) (Nat.zero_le (d + 1))
    rwa [ratPow_zero] at this
  have h2 := r_ml hc (r_an (r_nle 0 1 rfl) hu)
  rw [show (1 + u) * ((k : Rat) * ratPow (1 + u) d) = (k : Rat) * ratPow (1 + u) (d + 1) by
    rw [ratPow_succ]; ac_rfl] at h2
  rw [Rat.natCast_add, Rat.add_mul (k : Rat), show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
  exact r_add_le h2 h1
private theorem vsolvDot_tail_step {as bs : List (BitVec 64)} {n : Nat}
    {sOld sNew j : BitVec 64} (hjLt : j.toNat < n)
    (hInv : vsolvDotTailInv as bs n sOld j)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD j.toNat 0#64))
      (unpackFloat .d (bs.getD j.toNat 0#64))
      (unpackFloat .d sOld)) sNew)
    (hj1 : (j + 1#64).toNat = j.toNat + 1) :
    vsolvDotTailInv as bs n sNew (j + 1#64) := by
  refine ⟨hj1 ▸ hjLt, fun hGood => ?_⟩
  have hP := hInv.2 hGood
  rcases hP.2.1 with ⟨d, c, hdc⟩
  have hBd : 2 * rangeFold (fun k => (dotTerm as bs k).abs) n + 2 * (n : Rat) * eta64 < pow2Z 900 :=
    dotGood_absDot_eq ▸ hGood.2.2
  have hFinJ := hGood.2.1 ⟨j.toNat, hjLt⟩
  have hEA := rangeFold_abs_le (dotTerm as bs) j.toNat
  have hdLeN : d ≤ n := Nat.le_trans hdc.1 (Nat.le_of_lt hjLt)
  have hpow2 : ratPow (1 + u64) d ≤ 2 :=
    ratPow_one_add_u64_le_two (Nat.le_trans hdLeN (nat_le_pow21_of_maxDim hGood.1))
  have hc2n : c ≤ 2 * (n : Rat) := by
    have h1 := r_tr hdc.2.2.1 (r_ml hpow2 r_nn)
    rw [Rat.mul_comm] at h1
    exact r_tr h1 (r_ml (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hjLt)) (r_nle 0 2 rfl))
  have hA1Le : rangeFold (fun k => (dotTerm as bs k).abs) j.toNat +
      (f64ValRat (as.getD j.toNat 0#64) * f64ValRat (bs.getD j.toNat 0#64)).abs ≤
      rangeFold (fun k => (dotTerm as bs k).abs) n := by
    change rangeFold (fun k => (dotTerm as bs k).abs) j.toNat + (dotTerm as bs j.toNat).abs ≤ _
    rw [← rangeFold_succ (fun k => (dotTerm as bs k).abs) j.toNat]
    exact rangeFold_mono_nonneg (fun k => rat_abs_nonneg (dotTerm as bs k)) hjLt
  have hSt := fma_acc_step hGood.1 hdLeN hc2n hFinJ.1 hFinJ.2 hP.1
    hEA.1 hEA.2 hdc.2.2.2 hA1Le hBd hRel
  refine ⟨hSt.2.1, ⟨d + 1, (1 + u64) * c + 1, hj1 ▸ Nat.succ_le_succ hdc.1,
    r_an (r_mn r_1pu_nn hdc.2.1) (r_nle 0 1 rfl),
    by rw [hj1]; exact fma_c_eta_step_s r_u_nn hdc.2.2.1, ?_⟩,
    fun hNNAll => hSt.2.2.2 (hNNAll ⟨j.toNat, hjLt⟩) (hP.2.2 hNNAll)⟩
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
  have hP := hInv.2 ⟨hnM, hFinAll, hBd⟩
  rcases hP.2.1 with ⟨d, c, hdc⟩
  rw [hjEq] at hdc
  have hdotEq : dot aVec bVec = rangeFold (dotTerm as bs) n :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  have habsEq : absDot = rangeFold (fun k => (dotTerm as bs k).abs) n :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  have hAbsNN : 0 ≤ absDot := (habsEq ▸ rangeFold_abs_le (dotTerm as bs) n).1
  have hn21 : n ≤ 2 ^ 21 := nat_le_pow21_of_maxDim hnM
  have hpowLe : ratPow (1 + u64) d - 1 ≤ 2 * (n : Rat) * u64 :=
    r_tr (r_sub_le (ratPow_mono_of_ge_one r_1le_1pu hdc.1) Rat.le_refl)
      (ratPow_one_add_u64_sub_one_le hn21)
  have hc2n : c ≤ 2 * (n : Rat) := by
    have h1 := r_tr hdc.2.2.1 (r_ml (ratPow_one_add_u64_le_two (Nat.le_trans hdc.1 hn21)) r_nn)
    rwa [Rat.mul_comm] at h1
  have hErr := hdc.2.2.2
  rw [← hdotEq, ← habsEq] at hErr
  exact ⟨hP.1, r_tr hErr (r_add_le (r_mr hpowLe hAbsNN) (r_mr hc2n r_e_nn)), hP.2.2⟩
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
  have hOps := f64IsFinite_operands_of_ffma (hsEq ▸ hsNewF)
  exact ⟨hOps.1, hOps.2.1, hOps.2.2,
    fmaStep_err r_u_nn r_e_nn hA0 hE0 (hPrev hOps.2.2)
      (hsEq ▸ ffma_mixedRnErr hOps.1 hOps.2.1 hOps.2.2 (hsEq ▸ hsNewF))⟩
private abbrev dotSoundTailInv := VecF64LoopKit.FmaTailInv
private theorem dotSoundTailInv_step {as bs : List (BitVec 64)} {n : Nat} {s s' i : BitVec 64}
    (hiLt : i.toNat < n) (hn58 : n < 2 ^ 58)
    (hinv : dotSoundTailInv as bs n s i)
    (hs' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s)) s') :
    dotSoundTailInv as bs n s' (i + 1#64) := by
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat i (nat_add_lt_pow64 hiLt hn58)
  refine ⟨hi1 ▸ hiLt, fun hsf' => ?_⟩
  have hsEq : s' = f64Fma (as.getD i.toNat 0#64) (bs.getD i.toNat 0#64) s :=
    (floatResultRel_eq_pack_of_finite hs' hsf').2
  have hOps := f64IsFinite_operands_of_ffma (hsEq ▸ hsf')
  have hPrev := hinv.2 hOps.2.2
  rcases hPrev.2 with ⟨d, c_eta, hdc⟩
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  have hB := rangeFold_abs_le fa i.toNat
  have hS := fma_lane_step_s hB.1 hB.2 hs' hsf' (fun _ => hdc.2.2)
  refine ⟨fun k hk => ?_, d + 1, (1 + u64) * c_eta + 1, hi1 ▸ Nat.succ_le_succ hdc.1,
    by rw [hi1]; exact fma_c_eta_step_s r_u_nn hdc.2.1, ?_⟩
  · rw [hi1] at hk
    by_cases hlt : k < i.toNat
    · exact hPrev.1 k hlt
    · have hkEq : k = i.toNat := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.not_lt.mp hlt)
      exact hkEq ▸ ⟨hOps.1, hOps.2.1⟩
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
  have hP := hinv.2 hsf
  rcases hP.2 with ⟨d, c_eta, hdc⟩
  have hfinK := hP.1; rw [hjEq] at hfinK hdc
  have hdotEq : dot (fun i : Fin n => f64ValRat (as.getD i.val 0#64))
      (fun i : Fin n => f64ValRat (bs.getD i.val 0#64)) =
      rangeFold (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) n :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  have habsEq : finSum (fun i : Fin n =>
      (f64ValRat (as.getD i.val 0#64) * f64ValRat (bs.getD i.val 0#64)).abs) =
      rangeFold (fun k => (f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)).abs) n :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  have hbd := hdc.2.2; rw [← hdotEq, ← habsEq] at hbd
  exact ⟨fun i => hfinK i.val i.isLt, d, c_eta, hdc.1, hdc.2.1, hbd⟩
private def splatVec (x : BitVec 64) (d : Nat) : Val (Ty.vec d f64) :=
  Nat.rec (motive := fun k => Val (Ty.vec k f64)) x (fun _ ih => (ih, ih)) d
private theorem lane_splatVec (x : BitVec 64) (d : Nat) :
    ∀ l : Nat, lane d (splatVec x d) l = x := by
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro l
    change (if l < 2 ^ d then lane d (splatVec x d) l else lane d (splatVec x d) (l - 2 ^ d)) = x
    by_cases h : l < 2 ^ d
    · simp only [h, ↓reduceIte, ih]
    · simp only [h, ↓reduceIte, ih]
private theorem pairLane_splatVec (x : BitVec 64) (d : Nat) :
    VecF64LoopKit.pairLane d (splatVec x d) (splatVec x d) = fun _ => x := by
  funext l
  change (if l.val < 2 ^ d then lane d (splatVec x d) l.val
    else lane d (splatVec x d) (l.val - 2 ^ d)) = x
  by_cases h : l.val < 2 ^ d <;> simp only [h, ↓reduceIte, lane_splatVec]
private theorem lane_splatV4 (x : BitVec 64) (l : Fin 4) :
    lane 2 (((x, x), (x, x)) : Val (Ty.vec 2 f64)) l.val = x :=
  lane_splatVec x 2 l.val
private theorem lane_splatV8 (x : BitVec 64) (l : Fin 8) :
    lane 3 ((((x, x), (x, x)), ((x, x), (x, x))) : Val (Ty.vec 3 f64)) l.val = x :=
  lane_splatVec x 3 l.val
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
      rw [rangeFold_succ] at hle2
      exact r_tr (r_ar hle1) hle2
    have h3 : rangeFold f (L * (q + 1)) ≤ rangeFold f n := rangeFold_mono_nonneg hf hq
    exact r_tr (r_tr (r_ar h1) h2) h3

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
  refine ⟨f64IsFinite_zero, ⟨0, r_nle 0 0 rfl, by simp [ratPow_zero], ?_⟩,
    fun _ => by rw [f64ValRat_zero]; exact Rat.le_refl⟩
  have hq0 : (0#64).toNat / L = 0 := Nat.zero_div L
  dsimp only
  rw [hq0, rangeFold_zero, rangeFold_zero, f64ValRat_zero, ratPow_zero,
    Rat.sub_self, Rat.sub_self, Rat.zero_mul, Rat.zero_mul, Rat.add_zero,
    show (0 : Rat).abs = 0 by decide]
  exact Rat.le_refl
private theorem vecVsolvDotTreeInv_mono {L d1 d2 n nL nL2 : Nat}
    {as bs : List (BitVec 64)} {laneVal : Fin L → BitVec 64} {i : BitVec 64}
    (hnL : nL ≤ nL2) (hnL2 : nL2 ≤ n) (hd : d1 ≤ d2) (hd2 : d2 ≤ i.toNat)
    (hInv : VecVsolvDotTreeInv L d1 as bs n nL laneVal i) :
    VecVsolvDotTreeInv L d2 as bs n nL2 laneVal i := by
  refine ⟨hInv.1, Nat.le_trans hInv.2.1 hnL, hnL2, hInv.2.2.2.1, hd2, hInv.2.2.2.2.2.1,
    fun hGood l => ?_⟩
  have hL := hInv.2.2.2.2.2.2 hGood l
  rcases hL.2.1 with ⟨c, hc⟩
  have hpow : ratPow (1 + u64) d1 ≤ ratPow (1 + u64) d2 := ratPow_mono_of_ge_one r_1le_1pu hd
  have hAnn := (rangeFold_abs_le (fun k => dotTerm as bs (L * k + l.val)) (i.toNat / L)).1
  exact ⟨hL.1, ⟨c, hc.1, r_tr hc.2.1 (r_ml hpow r_nn),
    r_tr hc.2.2 (r_ar (r_mr (r_sub_le hpow Rat.le_refl) hAnn))⟩, hL.2.2⟩
private theorem vecVsolvDotInv_step_lanes {k n nL : Nat} {as bs : List (BitVec 64)}
    {laneOld laneNew : Fin (2 ^ k) → BitVec 64} {i : BitVec 64}
    (hk : k ≤ 63) (hiLt : i.toNat < nL) (hnLMod : nL % 2 ^ k = 0) (hnL64 : nL < 2 ^ 64)
    (hInv : VecVsolvDotInv (2 ^ k) as bs n nL laneOld i)
    (hRel : ∀ l : Fin (2 ^ k), floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD (i.toNat + l.val) 0#64))
      (unpackFloat .d (bs.getD (i.toNat + l.val) 0#64))
      (unpackFloat .d (laneOld l))) (laneNew l)) :
    VecVsolvDotInv (2 ^ k) as bs n nL laneNew (i + BitVec.ofNat 64 (2 ^ k)) := by
  have hLpos := hInv.1; have hiLe := hInv.2.1; have hnLle := hInv.2.2.1
  have hiMod := hInv.2.2.2.1
  have hnLeq : nL - nL % 2 ^ k = nL := by rw [hnLMod, Nat.sub_zero]
  have hmeas := bv64_measure_sub_pow2 hk (hnLeq.symm ▸ hiLt) hiMod hnL64
  rw [hnLeq] at hmeas
  have hqStep : (i + BitVec.ofNat 64 (2 ^ k)).toNat / 2 ^ k = i.toNat / 2 ^ k + 1 := by
    rw [hmeas.1, Nat.add_div_right _ hLpos]
  have hLq : 2 ^ k * (i.toNat / 2 ^ k) = i.toNat := nat_mul_div_of_mod_zero hiMod
  refine ⟨hLpos, hmeas.2.2.2.1, hnLle, hmeas.2.2.2.2, Nat.div_le_self _ _,
    fun h0 => absurd (hmeas.1 ▸ h0) (Nat.ne_of_gt (Nat.add_pos_right _ hLpos)), fun hGood l => ?_⟩
  have hL := hInv.2.2.2.2.2.2 hGood l
  rcases hL.2.1 with ⟨c, hc⟩
  have hBd : 2 * rangeFold (fun m => (dotTerm as bs m).abs) n + 2 * (n : Rat) * eta64 < pow2Z 900 :=
    dotGood_absDot_eq ▸ hGood.2.2
  let q := i.toNat / 2 ^ k
  have hiStepLeN : i.toNat + 2 ^ k ≤ n := Nat.le_trans hmeas.2.1 hnLle
  have hidx : 2 ^ k * q + l.val < n := hLq.symm ▸ nat_add_lt_of_add_le hiStepLeN l.isLt
  have hFinIdx := hGood.2.1 ⟨2 ^ k * q + l.val, hidx⟩
  have hEA := rangeFold_abs_le (fun m => dotTerm as bs (2 ^ k * m + l.val)) q
  have hqLeN : q ≤ n := Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans hiLe hnLle)
  have hpow2 : ratPow (1 + u64) q ≤ 2 :=
    ratPow_one_add_u64_le_two (Nat.le_trans hqLeN (nat_le_pow21_of_maxDim hGood.1))
  have hc2n : c ≤ 2 * (n : Rat) := by
    have h1 := r_tr hc.2.1 (r_ml hpow2 r_nn)
    rw [Rat.mul_comm] at h1
    exact r_tr h1 (r_ml (Rat.natCast_le_natCast.mpr hqLeN) (r_nle 0 2 rfl))
  have hA1Le : rangeFold (fun m => (dotTerm as bs (2 ^ k * m + l.val)).abs) q +
      (f64ValRat (as.getD (2 ^ k * q + l.val) 0#64) *
        f64ValRat (bs.getD (2 ^ k * q + l.val) 0#64)).abs ≤
      rangeFold (fun m => (dotTerm as bs m).abs) n := by
    change rangeFold (fun m => (dotTerm as bs (2 ^ k * m + l.val)).abs) q +
      (dotTerm as bs (2 ^ k * q + l.val)).abs ≤ _
    rw [← rangeFold_succ (fun m => (dotTerm as bs (2 ^ k * m + l.val)).abs) q]
    exact rangeFold_lane_le_full_gen (fun m => rat_abs_nonneg (dotTerm as bs m)) l.isLt
      (by dsimp only [q]; rw [Nat.mul_succ, hLq]; exact hiStepLeN)
  have hSt := fma_acc_step hGood.1 hqLeN hc2n hFinIdx.1 hFinIdx.2 hL.1
    hEA.1 hEA.2 hc.2.2 hA1Le hBd (hLq.symm ▸ hRel l)
  rw [hqStep]
  refine ⟨hSt.2.1, ⟨(1 + u64) * c + 1, r_an (r_mn r_1pu_nn hc.1) (r_nle 0 1 rfl),
    fma_c_eta_step_s r_u_nn hc.2.1, ?_⟩,
    fun hNN => hSt.2.2.2 (hNN ⟨2 ^ k * q + l.val, hidx⟩) (hL.2.2 hNN)⟩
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
private theorem halve_c_bound {q depth n : Nat} {cLo cHi : Rat}
    (hnM : n ≤ bwenMaxDim) (hdLeN : depth ≤ n) (h2qLeN : 2 * q ≤ n)
    (hcLoLe : cLo ≤ (q : Rat) * ratPow (1 + u64) depth)
    (hcHiLe : cHi ≤ (q : Rat) * ratPow (1 + u64) depth) :
    cLo + cHi ≤ 2 * (n : Rat) ∧
    (1 + u64) * (cLo + cHi) ≤ ((2 * q : Nat) : Rat) * ratPow (1 + u64) (depth + 1) := by
  have hpowD2 : ratPow (1 + u64) depth ≤ 2 :=
    ratPow_one_add_u64_le_two (Nat.le_trans hdLeN (nat_le_pow21_of_maxDim hnM))
  have hsum : cLo + cHi ≤ ((2 : Nat) : Rat) * (q : Rat) * ratPow (1 + u64) depth := by
    rw [show ((2 : Nat) : Rat) * (q : Rat) * ratPow (1 + u64) depth =
        (q : Rat) * ratPow (1 + u64) depth + (q : Rat) * ratPow (1 + u64) depth by
      rw [show ((2 : Nat) : Rat) = 2 from rfl, Rat.mul_assoc, r_two_mul]]
    exact r_add_le hcLoLe hcHiLe
  have h2qR : ((2 : Nat) : Rat) * (q : Rat) ≤ (n : Rat) := by
    have := Rat.natCast_le_natCast.mpr h2qLeN; rwa [Rat.natCast_mul] at this
  have h1 := r_tr hsum (r_ml hpowD2 (r_mn (r_nle 0 2 rfl) r_nn))
  rw [Rat.mul_comm] at h1
  refine ⟨r_tr h1 (r_ml h2qR (r_nle 0 2 rfl)), ?_⟩
  rw [Rat.natCast_mul]
  have hmul := r_ml hsum r_1pu_nn
  rwa [show (1 + u64) * (((2 : Nat) : Rat) * (q : Rat) * ratPow (1 + u64) depth) =
      ((2 : Nat) : Rat) * (q : Rat) * ratPow (1 + u64) (depth + 1) by
    rw [ratPow_succ]; ac_rfl] at hmul
private theorem fadd4_acc_combine {s0 s1 s2 s3 a01 a23 r : BitVec 64}
    {E0 E1 E2 E3 A0 A1 A2 A3 c0 c1 c2 c3 bound : Rat} {depth q n : Nat}
    (hnM : n ≤ bwenMaxDim) (hd1LeN : depth + 1 ≤ n) (h4qLeN : 4 * q ≤ n)
    (hB0 : 0 ≤ A0 ∧ E0.abs ≤ A0) (hB1 : 0 ≤ A1 ∧ E1.abs ≤ A1)
    (hB2 : 0 ≤ A2 ∧ E2.abs ≤ A2) (hB3 : 0 ≤ A3 ∧ E3.abs ≤ A3)
    (h0F : f64IsFinite s0 = true) (h1F : f64IsFinite s1 = true)
    (h2F : f64IsFinite s2 = true) (h3F : f64IsFinite s3 = true)
    (hc00 : 0 ≤ c0) (hc10 : 0 ≤ c1) (hc20 : 0 ≤ c2) (hc30 : 0 ≤ c3)
    (hc0Le : c0 ≤ (q : Rat) * ratPow (1 + u64) depth)
    (hc1Le : c1 ≤ (q : Rat) * ratPow (1 + u64) depth)
    (hc2Le : c2 ≤ (q : Rat) * ratPow (1 + u64) depth)
    (hc3Le : c3 ≤ (q : Rat) * ratPow (1 + u64) depth)
    (hbd0 : (f64ValRat s0 - E0).abs ≤ (ratPow (1 + u64) depth - 1) * A0 + c0 * eta64)
    (hbd1 : (f64ValRat s1 - E1).abs ≤ (ratPow (1 + u64) depth - 1) * A1 + c1 * eta64)
    (hbd2 : (f64ValRat s2 - E2).abs ≤ (ratPow (1 + u64) depth - 1) * A2 + c2 * eta64)
    (hbd3 : (f64ValRat s3 - E3).abs ≤ (ratPow (1 + u64) depth - 1) * A3 + c3 * eta64)
    (hA4Le : (A0 + A1) + (A2 + A3) ≤ bound)
    (hBd : 2 * bound + 2 * (n : Rat) * eta64 < pow2Z 900)
    (h01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s0) (unpackFloat .d s1)) a01)
    (h23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s2) (unpackFloat .d s3)) a23)
    (hr : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a01) (unpackFloat .d a23)) r) :
    f64IsFinite r = true ∧
    (∃ c : Rat, 0 ≤ c ∧ c ≤ ((4 * q : Nat) : Rat) * ratPow (1 + u64) (depth + 2) ∧
      (f64ValRat r - ((E0 + E1) + (E2 + E3))).abs ≤
        (ratPow (1 + u64) (depth + 2) - 1) * ((A0 + A1) + (A2 + A3)) + c * eta64) ∧
    (0 ≤ f64ValRat s0 → 0 ≤ f64ValRat s1 → 0 ≤ f64ValRat s2 → 0 ≤ f64ValRat s3 →
      0 ≤ f64ValRat r) := by
  have hdLeN : depth ≤ n := Nat.le_trans (Nat.le_succ _) hd1LeN
  have hpowD2 : ratPow (1 + u64) depth ≤ 2 :=
    ratPow_one_add_u64_le_two (Nat.le_trans hdLeN (nat_le_pow21_of_maxDim hnM))
  have hpowD1_2 : ratPow (1 + u64) (depth + 1) ≤ 2 :=
    ratPow_one_add_u64_le_two (Nat.le_trans hd1LeN (nat_le_pow21_of_maxDim hnM))
  have h4qR : (4 * q : Rat) ≤ (n : Rat) := by
    have := Rat.natCast_le_natCast.mpr h4qLeN; rwa [Rat.natCast_mul] at this
  have hqR : (q : Rat) * ratPow (1 + u64) depth ≤ 2 * (q : Rat) := by
    have := r_ml hpowD2 (r_nn (n := q)); rwa [Rat.mul_comm (q : Rat) 2] at this
  have h2q2n : (q : Rat) * ratPow (1 + u64) depth + (q : Rat) * ratPow (1 + u64) depth ≤
      2 * (n : Rat) := by
    have h1 := r_tr (r_add_le hqR hqR)
      (by rw [← r_two_mul, ← Rat.mul_assoc, r_nmul 2 2 4 rfl]; exact Rat.le_refl)
    exact r_tr h1 (r_tr h4qR (r_tr (r_le_add_r r_nn) (by rw [← r_two_mul]; exact Rat.le_refl)))
  have hC01 := fadd_acc_combine hnM hdLeN hB0.1 hB1.1 hB0.2 hB1.2
    (r_tr (r_add_le hc0Le hc1Le) h2q2n) h0F h1F hbd0 hbd1
    (r_tr (r_le_add_r (r_an hB2.1 hB3.1)) hA4Le) hBd h01
  have hC23 := fadd_acc_combine hnM hdLeN hB2.1 hB3.1 hB2.2 hB3.2
    (r_tr (r_add_le hc2Le hc3Le) h2q2n) h2F h3F hbd2 hbd3
    (r_tr (r_le_add_l (r_an hB0.1 hB1.1)) hA4Le) hBd h23
  have hsum4 : c0 + c1 + (c2 + c3) ≤ (4 : Rat) * (q : Rat) * ratPow (1 + u64) depth := by
    have h1 := r_add_le (r_add_le hc0Le hc1Le) (r_add_le hc2Le hc3Le)
    rwa [show (q : Rat) * ratPow (1 + u64) depth + (q : Rat) * ratPow (1 + u64) depth +
        ((q : Rat) * ratPow (1 + u64) depth + (q : Rat) * ratPow (1 + u64) depth) =
        (4 : Rat) * (q : Rat) * ratPow (1 + u64) depth by
      rw [← r_two_mul, ← r_two_mul, ← Rat.mul_assoc, r_nmul 2 2 4 rfl, Rat.mul_assoc]] at h1
  have h4c : (1 + u64) * (c0 + c1) + (1 + u64) * (c2 + c3) ≤ 2 * (n : Rat) := by
    rw [← Rat.mul_add]
    have hm1 := r_ml hsum4 r_1pu_nn
    rw [show (1 + u64) * ((4 : Rat) * (q : Rat) * ratPow (1 + u64) depth) =
        (4 * q : Rat) * ratPow (1 + u64) (depth + 1) by rw [ratPow_succ]; ac_rfl] at hm1
    have hm2 := r_ml hpowD1_2 (r_mn (r_nle 0 4 rfl) (r_nn (n := q)))
    rw [Rat.mul_comm _ 2] at hm2
    exact r_tr (r_tr hm1 hm2) (r_ml h4qR (r_nle 0 2 rfl))
  have hCAll := fadd_acc_combine hnM hd1LeN (r_an hB0.1 hB1.1) (r_an hB2.1 hB3.1)
    (r_tr (rat_abs_add_le _ _) (r_add_le hB0.2 hB1.2))
    (r_tr (rat_abs_add_le _ _) (r_add_le hB2.2 hB3.2))
    h4c hC01.2.1 hC23.2.1 hC01.2.2.1 hC23.2.2.1 hA4Le hBd hr
  refine ⟨hCAll.2.1, ⟨(1 + u64) * ((1 + u64) * (c0 + c1) + (1 + u64) * (c2 + c3)),
    r_mn r_1pu_nn (r_an (r_mn r_1pu_nn (r_an hc00 hc10)) (r_mn r_1pu_nn (r_an hc20 hc30))),
    ?_, hCAll.2.2.1⟩,
    fun h0 h1 h2 h3 => hCAll.2.2.2 (hC01.2.2.2 h0 h1) (hC23.2.2.2 h2 h3)⟩
  rw [← Rat.mul_add]
  have hm2 := r_ml (r_ml hsum4 r_1pu_nn) r_1pu_nn
  rw [Rat.natCast_mul, show ((4 : Nat) : Rat) = 4 from rfl,
    ratPow_succ (1 + u64) (depth + 1), ratPow_succ (1 + u64) depth]
  rwa [show (1 + u64) * ((1 + u64) * ((4 : Rat) * (q : Rat) * ratPow (1 + u64) depth)) =
      (4 : Rat) * (q : Rat) * ((1 + u64) * ((1 + u64) * ratPow (1 + u64) depth)) by ac_rfl] at hm2
private theorem vecVsolvDotTreeInv_halve {k depth n nL : Nat} {as bs : List (BitVec 64)}
    {vLo vHi vSum : Val (Ty.vec k f64)} {i : BitVec 64}
    (hdNext : depth + 1 ≤ i.toNat)
    (hInv : VecVsolvDotTreeInv (2 ^ (k + 1)) depth as bs n nL (VecF64LoopKit.pairLane k vLo vHi) i)
    (hRel : vecFloatRel2 UnpackedFloat.add k vLo vHi vSum) :
    VecVsolvDotTreeInv (2 ^ k) (depth + 1) as bs n nL (fun l => lane k vSum l.val) i := by
  have hiLe := hInv.2.1; have hnLle := hInv.2.2.1; have hiMod := hInv.2.2.2.1
  have hdLe := hInv.2.2.2.2.1; have hz0 := hInv.2.2.2.2.2.1; have hGoodImp := hInv.2.2.2.2.2.2
  have hpowPos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpowAdd : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [hpow2, Nat.two_mul]
  have hdiv : 2 ^ (k + 1) * (i.toNat / 2 ^ (k + 1)) = i.toNat := nat_mul_div_of_mod_zero hiMod
  have heq : i.toNat = 2 ^ k * (2 * (i.toNat / 2 ^ (k + 1))) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2, ← hpow2, hdiv]
  have hiModK : i.toNat % 2 ^ k = 0 := by rw [heq, Nat.mul_mod_right]
  have hq2 : i.toNat / 2 ^ k = 2 * (i.toNat / 2 ^ (k + 1)) := by
    conv => lhs; rw [heq]
    exact Nat.mul_div_cancel_left _ hpowPos
  refine ⟨hpowPos, hiLe, hnLle, hiModK, hdNext, ?_, fun hGood l => ?_⟩
  · intro hi0 l
    have hloLt : l.val < 2 ^ (k + 1) := hpowAdd ▸ Nat.lt_of_lt_of_le l.isLt (Nat.le_add_right _ _)
    have hhiLt : 2 ^ k + l.val < 2 ^ (k + 1) := hpowAdd ▸ Nat.add_lt_add_left l.isLt (2 ^ k)
    have hLoEq : VecF64LoopKit.pairLane k vLo vHi ⟨l.val, hloLt⟩ = lane k vLo l.val := by
      dsimp only [VecF64LoopKit.pairLane]; exact ite_eq_left l.isLt
    have hHiEq : VecF64LoopKit.pairLane k vLo vHi ⟨2 ^ k + l.val, hhiLt⟩ = lane k vHi l.val := by
      dsimp only [VecF64LoopKit.pairLane]
      rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
    have hlo : lane k vLo l.val = 0#64 := hLoEq.symm.trans (hz0 hi0 ⟨l.val, hloLt⟩)
    have hhi : lane k vHi l.val = 0#64 := hHiEq.symm.trans (hz0 hi0 ⟨2 ^ k + l.val, hhiLt⟩)
    have hr := vecFloatRel2_lane UnpackedFloat.add k vLo vHi vSum hRel l.val
    rw [hlo, hhi] at hr
    exact (floatResultRel_eq_pack_of_res_not_nan hr (by decide)).trans (by decide)
  · let q := i.toNat / 2 ^ (k + 1)
    let f := dotTerm as bs
    have hloLt : l.val < 2 ^ (k + 1) := hpowAdd ▸ Nat.lt_of_lt_of_le l.isLt (Nat.le_add_right _ _)
    have hhiLt : 2 ^ k + l.val < 2 ^ (k + 1) := hpowAdd ▸ Nat.add_lt_add_left l.isLt (2 ^ k)
    have hLoEq : VecF64LoopKit.pairLane k vLo vHi ⟨l.val, hloLt⟩ = lane k vLo l.val := by
      dsimp only [VecF64LoopKit.pairLane]; exact ite_eq_left l.isLt
    have hHiEq : VecF64LoopKit.pairLane k vLo vHi ⟨2 ^ k + l.val, hhiLt⟩ = lane k vHi l.val := by
      dsimp only [VecF64LoopKit.pairLane]
      rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
    have hLo := hGoodImp hGood ⟨l.val, hloLt⟩
    have hHi := hGoodImp hGood ⟨2 ^ k + l.val, hhiLt⟩
    rcases hLo.2.1 with ⟨cLo, hcLo⟩
    rcases hHi.2.1 with ⟨cHi, hcHi⟩
    have hBd : 2 * rangeFold (fun m => (dotTerm as bs m).abs) n +
        2 * (n : Rat) * eta64 < pow2Z 900 :=
      dotGood_absDot_eq ▸ hGood.2.2
    have hB0 := rangeFold_abs_le (fun m => f (2 ^ (k + 1) * m + l.val)) q
    have hB1 := rangeFold_abs_le (fun m => f (2 ^ (k + 1) * m + (2 ^ k + l.val))) q
    have hdLeN : depth ≤ n := Nat.le_trans hdLe (Nat.le_trans hiLe hnLle)
    have h2kQ : 2 ^ k * (2 * q) ≤ n := heq ▸ Nat.le_trans hiLe hnLle
    have h2qLeN : 2 * q ≤ n := Nat.le_trans (Nat.le_mul_of_pos_left (2 * q) hpowPos) h2kQ
    have hCB := halve_c_bound hGood.1 hdLeN h2qLeN hcLo.2.1 hcHi.2.1
    have hE : rangeFold (fun m => f (2 ^ (k + 1) * m + l.val)) q +
        rangeFold (fun m => f (2 ^ (k + 1) * m + (2 ^ k + l.val))) q =
        rangeFold (fun m => f (2 ^ k * m + l.val)) (2 * q) :=
      hpow2.symm ▸ VecF64LoopKit.rangeFold_halve f (2 ^ k) l.val q
    have hA : rangeFold (fun m => (f (2 ^ (k + 1) * m + l.val)).abs) q +
        rangeFold (fun m => (f (2 ^ (k + 1) * m + (2 ^ k + l.val))).abs) q =
        rangeFold (fun m => (f (2 ^ k * m + l.val)).abs) (2 * q) :=
      hpow2.symm ▸ VecF64LoopKit.rangeFold_halve (fun m => (f m).abs) (2 ^ k) l.val q
    have hALe : rangeFold (fun m => (f (2 ^ k * m + l.val)).abs) (2 * q) ≤
        rangeFold (fun m => (f m).abs) n :=
      rangeFold_lane_le_full_gen (fun m => rat_abs_nonneg (f m)) l.isLt h2kQ
    have hr := vecFloatRel2_lane UnpackedFloat.add k vLo vHi vSum hRel l.val
    have hC := fadd_acc_combine hGood.1 hdLeN hB0.1 hB1.1 hB0.2 hB1.2 hCB.1
      (hLoEq ▸ hLo.1) (hHiEq ▸ hHi.1) (hLoEq ▸ hcLo.2.2) (hHiEq ▸ hcHi.2.2)
      (hA.symm ▸ hALe) hBd hr
    refine ⟨hC.2.1, ⟨(1 + u64) * (cLo + cHi), r_mn r_1pu_nn (r_an hcLo.1 hcHi.1),
      hq2.symm ▸ hCB.2, ?_⟩, fun hNN => hC.2.2.2 (hLoEq ▸ hLo.2.2 hNN) (hHiEq ▸ hHi.2.2 hNN)⟩
    rw [hq2, ← hE, ← hA]; exact hC.2.2.1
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
  have hiLeN : i.toNat ≤ n := Nat.le_trans hInv.2.1 hInv.2.2.1
  refine ⟨hiLeN, fun hGood => ?_⟩
  by_cases hi0 : i.toNat = 0
  · have hz0 : ∀ l : Fin 4, lane 2 v l.val = 0#64 := hInv.2.2.2.2.2.1 hi0
    rw [hz0 ⟨0, by decide⟩, hz0 ⟨1, by decide⟩] at h01
    rw [hz0 ⟨2, by decide⟩, hz0 ⟨3, by decide⟩] at h23
    have ha01 : a01 = 0#64 :=
      (floatResultRel_eq_pack_of_res_not_nan h01 (by decide)).trans (by decide)
    have ha23 : a23 = 0#64 :=
      (floatResultRel_eq_pack_of_res_not_nan h23 (by decide)).trans (by decide)
    rw [ha01, ha23] at hr
    have hr0 : r = 0#64 := (floatResultRel_eq_pack_of_res_not_nan hr (by decide)).trans (by decide)
    subst hr0
    refine ⟨f64IsFinite_zero,
      ⟨0, 0, Nat.zero_le _, r_nle 0 0 rfl, by rw [ratPow_zero, Rat.mul_one]; exact r_nn, ?_⟩,
      fun _ => by rw [f64ValRat_zero]; exact Rat.le_refl⟩
    rw [hi0, rangeFold_zero, rangeFold_zero, f64ValRat_zero, ratPow_zero,
      Rat.sub_self, Rat.sub_self, Rat.zero_mul, Rat.zero_mul, Rat.add_zero,
      show (0 : Rat).abs = 0 by decide]
    exact Rat.le_refl
  · have hd2' : depth + 2 ≤ i.toNat := hd2 (Nat.pos_of_ne_zero hi0)
    let q := i.toNat / 4
    have h4q : i.toNat = 4 * q := (nat_mul_div_of_mod_zero hInv.2.2.2.1).symm
    let f := dotTerm as bs
    have hGoodImp := hInv.2.2.2.2.2.2 hGood
    have h0 := hGoodImp ⟨0, by decide⟩; have h1 := hGoodImp ⟨1, by decide⟩
    have h2 := hGoodImp ⟨2, by decide⟩; have h3 := hGoodImp ⟨3, by decide⟩
    rcases h0.2.1 with ⟨c0, hc0⟩; rcases h1.2.1 with ⟨c1, hc1⟩
    rcases h2.2.1 with ⟨c2, hc2⟩; rcases h3.2.1 with ⟨c3, hc3⟩
    have hBd : 2 * rangeFold (fun m => (dotTerm as bs m).abs) n +
        2 * (n : Rat) * eta64 < pow2Z 900 :=
      dotGood_absDot_eq ▸ hGood.2.2
    have hB0 := rangeFold_abs_le (fun m => f (4 * m)) q
    have hB1 := rangeFold_abs_le (fun m => f (4 * m + 1)) q
    have hB2 := rangeFold_abs_le (fun m => f (4 * m + 2)) q
    have hB3 := rangeFold_abs_le (fun m => f (4 * m + 3)) q
    have hS4 := rangeFold_four_lanes f q
    have hA4 := rangeFold_four_lanes (fun m => (f m).abs) q
    have h4qLeN : 4 * q ≤ n := h4q ▸ hiLeN
    have hA4Le : rangeFold (fun m => (f m).abs) (4 * q) ≤ rangeFold (fun m => (f m).abs) n :=
      rangeFold_mono_nonneg (fun m => rat_abs_nonneg (f m)) h4qLeN
    have hd1LeN : depth + 1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_succ _) hd2') hiLeN
    have hbd0 := hc0.2.2; simp only [Nat.add_zero] at hbd0
    have hF4 := fadd4_acc_combine hGood.1 hd1LeN h4qLeN hB0 hB1 hB2 hB3 h0.1 h1.1 h2.1 h3.1
      hc0.1 hc1.1 hc2.1 hc3.1 hc0.2.1 hc1.2.1 hc2.2.1 hc3.2.1 hbd0 hc1.2.2 hc2.2.2 hc3.2.2
      (hA4 ▸ hA4Le) hBd h01 h23 hr
    rcases hF4.2.1 with ⟨cOut, hcOut⟩
    refine ⟨hF4.1, ⟨depth + 2, cOut, hd2', hcOut.1, h4q.symm ▸ hcOut.2.1, ?_⟩,
      fun hNN => hF4.2.2 (h0.2.2 hNN) (h1.2.2 hNN) (h2.2.2 hNN) (h3.2.2 hNN)⟩
    rw [h4q, hS4, hA4]; exact hcOut.2.2
private def VecDotBothInv (L : Nat) (as bs : List (BitVec 64)) (n nL : Nat)
    (laneVal : Fin L → BitVec 64) (i : BitVec 64) : Prop :=
  VecVsolvDotInv L as bs n nL laneVal i ∧ VecF64LoopKit.VecFmaDotInv L as bs nL laneVal i
private theorem vecDotBothInv_init {L : Nat} (hL : 0 < L)
    (as bs : List (BitVec 64)) (n nL : Nat) (hnL : nL ≤ n) :
    VecDotBothInv L as bs n nL (fun _ => 0#64) 0#64 :=
  ⟨vecVsolvDotInv_init hL as bs n nL hnL, VecF64LoopKit.vecFmaDotInv_init hL as bs nL⟩
private theorem vecDotBothInv_step1_slice {d n nL : Nat} {as bs : List (BitVec 64)}
    {acc acc' : Val (Ty.vec d f64)} {i : BitVec 64}
    (hd : d ≤ 63) (hiLt : i.toNat < nL) (hnLMod : nL % 2 ^ d = 0) (hnL58 : nL < 2 ^ 58)
    (hasL : as.length = n) (hbsL : bs.length = n) (hiLeN : i.toNat + 2 ^ d ≤ n)
    (hInv : VecDotBothInv (2 ^ d) as bs n nL (fun l => lane d acc l.val) i)
    (hRel : vecFloatRel3 UnpackedFloat.fma d
      (vecF64OfList d ((as.drop i.toNat).take (2 ^ d)))
      (vecF64OfList d ((bs.drop i.toNat).take (2 ^ d))) acc acc') :
    VecDotBothInv (2 ^ d) as bs n nL (fun l => lane d acc' l.val)
      (i + BitVec.ofNat 64 (2 ^ d)) := by
  have hnL64 := nat_lt_pow64_of_lt58 hnL58
  have ha := fun l : Fin (2 ^ d) => lane_vecF64OfList_slice (hasL.symm ▸ hiLeN) l.isLt
  have hb := fun l : Fin (2 ^ d) => lane_vecF64OfList_slice (hbsL.symm ▸ hiLeN) l.isLt
  exact ⟨vecVsolvDotInv_step1 hd hiLt hnLMod hnL64 hInv.1 hRel ha hb,
    VecF64LoopKit.vecFmaDotInv_step1 hd hiLt hnLMod hnL64 hInv.2 hRel ha hb⟩
private theorem vecDotBothInv_step2_slice {d n nL : Nat} {as bs : List (BitVec 64)}
    {acc0 acc0' acc1 acc1' : Val (Ty.vec d f64)} {i : BitVec 64}
    (hd : d + 1 ≤ 63) (hiLt : i.toNat < nL) (hnLMod : nL % 2 ^ (d + 1) = 0) (hnL58 : nL < 2 ^ 58)
    (hasL : as.length = n) (hbsL : bs.length = n)
    (hi1LeN : i.toNat + 2 ^ d ≤ n) (hi2LeN : i.toNat + 2 ^ d + 2 ^ d ≤ n)
    (hInv : VecDotBothInv (2 ^ (d + 1)) as bs n nL (VecF64LoopKit.pairLane d acc0 acc1) i)
    (hRel0 : vecFloatRel3 UnpackedFloat.fma d
      (vecF64OfList d ((as.drop i.toNat).take (2 ^ d)))
      (vecF64OfList d ((bs.drop i.toNat).take (2 ^ d))) acc0 acc0')
    (hRel1 : vecFloatRel3 UnpackedFloat.fma d
      (vecF64OfList d ((as.drop (i.toNat + 2 ^ d)).take (2 ^ d)))
      (vecF64OfList d ((bs.drop (i.toNat + 2 ^ d)).take (2 ^ d))) acc1 acc1') :
    VecDotBothInv (2 ^ (d + 1)) as bs n nL (VecF64LoopKit.pairLane d acc0' acc1')
      (i + BitVec.ofNat 64 (2 ^ (d + 1))) := by
  have hnL64 := nat_lt_pow64_of_lt58 hnL58
  have ha0 := fun l : Fin (2 ^ d) => lane_vecF64OfList_slice (hasL.symm ▸ hi1LeN) l.isLt
  have hb0 := fun l : Fin (2 ^ d) => lane_vecF64OfList_slice (hbsL.symm ▸ hi1LeN) l.isLt
  have ha1 := fun l : Fin (2 ^ d) =>
    lane_vecF64OfList_slice (d := d) (i := i.toNat + 2 ^ d) (xs := as) (hasL.symm ▸ hi2LeN) l.isLt
  have hb1 := fun l : Fin (2 ^ d) =>
    lane_vecF64OfList_slice (d := d) (i := i.toNat + 2 ^ d) (xs := bs) (hbsL.symm ▸ hi2LeN) l.isLt
  exact ⟨vecVsolvDotInv_step2 hd hiLt hnLMod hnL64 hInv.1 hRel0 hRel1 ha0 hb0 ha1 hb1,
    VecF64LoopKit.vecFmaDotInv_step2 hd hiLt hnLMod hnL64 hInv.2 hRel0 hRel1 ha0 hb0 ha1 hb1⟩
private theorem vecDotBothInv_halve {k n nL nL2 : Nat} {as bs : List (BitVec 64)}
    {acc0 acc1 r : Val (Ty.vec k f64)} {i : BitVec 64}
    (hnL : nL ≤ nL2) (hnL2 : nL2 ≤ n)
    (hdHalfLe : i.toNat / 2 ^ (k + 1) + 1 ≤ i.toNat / 2 ^ k)
    (hInv : VecDotBothInv (2 ^ (k + 1)) as bs n nL (VecF64LoopKit.pairLane k acc0 acc1) i)
    (hAdd : vecFloatRel2 UnpackedFloat.add k acc0 acc1 r) :
    VecDotBothInv (2 ^ k) as bs n nL2 (fun l => lane k r l.val) i :=
  ⟨vecVsolvDotTreeInv_mono hnL hnL2 hdHalfLe (Nat.div_le_self _ _)
      (vecVsolvDotTreeInv_halve (Nat.le_trans hdHalfLe (Nat.div_le_self _ _)) hInv.1 hAdd),
    vecFmaTreeInv_to_dotInv_nL hnL hdHalfLe (VecF64LoopKit.vecFmaDotInv_halve hInv.2 hAdd)⟩
private c0_subexpr! vsolvDotTier1Sub from bwen_vsolv_dot_body at
  [to_group, entry, to_jnz, jnzT]
private c0_subexpr! vsolvDotTier2Sub from bwen_vsolv_dot_body at
  [to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]
private c0_subexpr! vsolvDotTier3Sub from bwen_vsolv_dot_body at
  [to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]
private theorem wp_dot_hsum4 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : Val (Ty.vec 2 f64)} {k : BitVec 64} {Jtail : Cont [f64, i64]}
    (h : ∀ a01 a23 r,
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d (lane 2 v 0)) (unpackFloat .d (lane 2 v 1))) a01 →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d (lane 2 v 2)) (unpackFloat .d (lane 2 v 3))) a23 →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d a01) (unpackFloat .d a23)) r →
      Jtail (r, k, ()) m) :
    wp Γ Q X (.let_ (Op.mk (.unpair (Ty.pair f64 f64) (Ty.pair f64 f64)) (.var v, ())) fun p0 =>
      .let_ (Op.mk (.unpair f64 f64) (.var p0.1, ())) fun p1 =>
      .let_ (Op.mk (.unpair f64 f64) (.var p0.2.1, ())) fun p2 =>
      .let_ (Op.mk (.fadd f64) (.var p1.1, .var p1.2.1, ())) fun s01 =>
      .let_ (Op.mk (.fadd f64) (.var p2.1, .var p2.2.1, ())) fun s23 =>
      .let_ (Op.mk (.fadd f64) (.var s01.1, .var s23.1, ())) fun s =>
      .jump Jtail (.var s.1, .var k, ())) m :=
  head_wp_unpair rfl rfl (head_wp_unpair rfl rfl (head_wp_unpair rfl rfl
    (head_wp_fadd_d rfl rfl fun a01 h01 =>
      head_wp_fadd_d rfl rfl fun a23 h23 =>
        head_wp_fadd_d rfl rfl fun r hr => h a01 a23 r h01 h23 hr)))
private def DotTailBothInv (as bs : List (BitVec 64)) (n : Nat) (s i : BitVec 64) : Prop :=
  vsolvDotTailInv as bs n s i ∧ dotSoundTailInv as bs n s i
private theorem wp_dot_vec_loop1x {d : Nat} {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {aPtr bPtr n m1 s1 i : BitVec 64} {accInit : Val (Ty.vec d f64)}
    {as bs : List (BitVec 64)} {Ra Rb : Mem 64 → Prop} {mem : Mem 64}
    {exitE : Tup Val [i64, Ty.vec d f64] → Expr Val Cont rs}
    (hd0 : d ≤ 63) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hm1 : m1 = BitVec.ofNat 64 (2 ^ d - 1)) (hs1 : s1 = BitVec.ofNat 64 (2 ^ d))
    (hasL : as.length = n.toNat) (hbsL : bs.length = n.toNat) (hn58 : n.toNat < 2 ^ 58)
    (hRa : (array64 aPtr as ⋆ Ra) mem) (hRb : (array64 bPtr bs ⋆ Rb) mem)
    (hB1 : VecDotBothInv (2 ^ d) as bs n.toNat (n.toNat - n.toNat % 2 ^ d)
      (fun l => lane d accInit l.val) i)
    (hExit : ∀ (q : Tup Val [i64, Ty.vec d f64]),
      q.1.toNat = n.toNat - n.toNat % 2 ^ d →
      VecDotBothInv (2 ^ d) as bs n.toNat (n.toNat - n.toNat % 2 ^ d)
        (fun l => lane d q.2.1 l.val) q.1 →
      wp Γ Q X (exitE q) mem) :
    wp Γ Q X (.let_ (Op.mk (.not i64) (.imm m1, ())) fun pm1 =>
      .let_ (Op.mk (.and i64) (.var n, .var pm1.1, ())) fun pn1 =>
      .group (sig := [[i64, Ty.vec d f64]])
        (fun Js2 => Blocks.cons (fun q => eUltJnz (.var q.1) (.var pn1.1)
          (eLdVec d aPtr q.1 fun va => eLdVec d bPtr q.1 fun vb =>
           .let_ (Op.mk (.ffma (Ty.vec d f64)) (.var va, .var vb, .var q.2.1, ())) fun qf =>
           .let_ (Op.mk (.add i64) (.var q.1, .imm s1, ())) fun qi =>
           .jump Js2.1 (.var qi.1, .var qf.1, ()))
          (exitE q)) Blocks.nil)
        (fun Js2 => .jump Js2.1 (.var i, .var accInit, ()))) mem := by
  let n1 := n.toNat - n.toNat % 2 ^ d
  have hn1Eq : (n &&& ~~~m1).toNat = n1 := hm1 ▸ bv64_and_not_pow2_sub1_toNat d hd0 n
  have hn1Le : n1 ≤ n.toNat := Nat.sub_le _ _
  have hn1Mod : n1 % 2 ^ d = 0 := nat_sub_mod_mod n.toNat (2 ^ d)
  have hn1Lt58 : n1 < 2 ^ 58 := Nat.lt_of_le_of_lt hn1Le hn58
  refine head_wp_not_bits rfl (head_wp_and rfl rfl ?_)
  refine wp_loop_inv_same (ts := [i64, Ty.vec d f64])
    (fun q => VecDotBothInv (2 ^ d) as bs n.toNat n1 (fun l => lane d q.2.1 l.val) q.1)
    (fun q => n1 - q.1.toNat)
    (fun J2 hJ2 => hJ2 (i, accInit, ()) hB1) (fun J2 q hinv2 ih2 => ?_)
  let k := q.1
  refine wp_ult_jnz (fun hkLtB => ?_) (fun hkGeB => ?_)
  · have hkLt : k.toNat < n1 := hn1Eq ▸ hkLtB
    have hStep := bv64_step_pow2_toNat (Nat.two_pow_pos d) hkLt hinv2.2.2.2.1 hn1Mod hn1Lt58
    have hk1LeN : k.toNat + 2 ^ d ≤ n.toNat := Nat.le_trans hStep.2.1 hn1Le
    exact wp_ld_vec_idx hRa (hasL.symm ▸ hk1LeN) hw
      (wp_ld_vec_idx hRb (hbsL.symm ▸ hk1LeN) hw
        (head_wp_ffma_vec rfl rfl rfl fun acc' hRel =>
          head_wp_add rfl rfl (ih2 (k + s1, acc', ()) (hs1 ▸ hStep.2.2.1)
            (hs1 ▸ vecDotBothInv_step1_slice hd0 hkLt hn1Mod hn1Lt58 hasL hbsL
              hk1LeN hinv2 hRel))))
  · have hkGe : n1 ≤ k.toNat := hn1Eq ▸ hkGeB
    exact hExit q (Nat.le_antisymm hinv2.2.2.1 hkGe) hinv2
private theorem wp_dot_vec_tier {d : Nat} {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {aPtr bPtr n m2 m1 s1 s2 : BitVec 64}
    {as bs : List (BitVec 64)} {Ra Rb : Mem 64 → Prop} {mem : Mem 64}
    {exitE : Tup Val [i64, Ty.vec d f64] → Expr Val Cont rs}
    (hd : d + 1 ≤ 63) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hm2 : m2 = BitVec.ofNat 64 (2 ^ (d + 1) - 1)) (hm1 : m1 = BitVec.ofNat 64 (2 ^ d - 1))
    (hs1 : s1 = BitVec.ofNat 64 (2 ^ d)) (hs2 : s2 = BitVec.ofNat 64 (2 ^ (d + 1)))
    (hasL : as.length = n.toNat) (hbsL : bs.length = n.toNat) (hn58 : n.toNat < 2 ^ 58)
    (hnMin : 2 ^ (d + 1) ≤ n.toNat)
    (hRa : (array64 aPtr as ⋆ Ra) mem) (hRb : (array64 bPtr bs ⋆ Rb) mem)
    (hExit : ∀ (q : Tup Val [i64, Ty.vec d f64]),
      q.1.toNat = n.toNat - n.toNat % 2 ^ d →
      VecDotBothInv (2 ^ d) as bs n.toNat (n.toNat - n.toNat % 2 ^ d)
        (fun l => lane d q.2.1 l.val) q.1 →
      wp Γ Q X (exitE q) mem) :
    wp Γ Q X (.let_ (Op.mk (.not i64) (.imm m2, ())) fun pm2 =>
      .let_ (Op.mk (.and i64) (.var n, .var pm2.1, ())) fun pn2 =>
      .group (sig := [[i64, Ty.vec d f64, Ty.vec d f64]])
        (fun Js => Blocks.cons (fun p => eUltJnz (.var p.1) (.var pn2.1)
          (eLdVec d aPtr p.1 fun va0 => eLdVec d bPtr p.1 fun vb0 =>
           .let_ (Op.mk (.ffma (Ty.vec d f64)) (.var va0, .var vb0, .var p.2.1, ())) fun pf0 =>
           eLdVecP d aPtr p.1 s1 fun va1 => eLdVecP d bPtr p.1 s1 fun vb1 =>
           .let_ (Op.mk (.ffma (Ty.vec d f64)) (.var va1, .var vb1, .var p.2.2.1, ())) fun pf1 =>
           .let_ (Op.mk (.add i64) (.var p.1, .imm s2, ())) fun pi =>
           .jump Js.1 (.var pi.1, .var pf0.1, .var pf1.1, ()))
          (.let_ (Op.mk (.fadd (Ty.vec d f64)) (.var p.2.1, .var p.2.2.1, ())) fun padd =>
           .let_ (Op.mk (.not i64) (.imm m1, ())) fun pm1 =>
           .let_ (Op.mk (.and i64) (.var n, .var pm1.1, ())) fun pn1 =>
           .group (sig := [[i64, Ty.vec d f64]])
             (fun Js2 => Blocks.cons (fun q => eUltJnz (.var q.1) (.var pn1.1)
               (eLdVec d aPtr q.1 fun va => eLdVec d bPtr q.1 fun vb =>
                .let_ (Op.mk (.ffma (Ty.vec d f64)) (.var va, .var vb, .var q.2.1, ())) fun qf =>
                .let_ (Op.mk (.add i64) (.var q.1, .imm s1, ())) fun qi =>
                .jump Js2.1 (.var qi.1, .var qf.1, ()))
               (exitE q)) Blocks.nil)
             (fun Js2 => .jump Js2.1 (.var p.1, .var padd.1, ()))))
          Blocks.nil)
        (fun Js => .jump Js.1
          (.imm 0#64, .imm (splatVec 0#64 d), .imm (splatVec 0#64 d), ()))) mem := by
  have hd0 : d ≤ 63 := Nat.le_trans (Nat.le_succ d) hd
  have hpowPos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hpow2Pos : 0 < 2 ^ (d + 1) := Nat.two_pow_pos (d + 1)
  have hpow2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
  let n2 := n.toNat - n.toNat % 2 ^ (d + 1)
  have hn2Eq : (n &&& ~~~m2).toNat = n2 := hm2 ▸ bv64_and_not_pow2_sub1_toNat (d + 1) hd n
  have hn2Le : n2 ≤ n.toNat := Nat.sub_le _ _
  have hn2Mod : n2 % 2 ^ (d + 1) = 0 := nat_sub_mod_mod n.toNat (2 ^ (d + 1))
  have hn2Lt58 : n2 < 2 ^ 58 := Nat.lt_of_le_of_lt hn2Le hn58
  refine head_wp_not_bits rfl (head_wp_and rfl rfl ?_)
  refine wp_loop_inv_same (ts := [i64, Ty.vec d f64, Ty.vec d f64])
    (fun t => VecDotBothInv (2 ^ (d + 1)) as bs n.toNat n2
      (VecF64LoopKit.pairLane d t.2.1 t.2.2.1) t.1)
    (fun t => n2 - t.1.toNat)
    (fun J1 hJ1 => hJ1 (0#64, splatVec 0#64 d, splatVec 0#64 d, ()) (by
      dsimp only; rw [pairLane_splatVec]
      exact vecDotBothInv_init hpow2Pos as bs n.toNat n2 hn2Le))
    (fun J1 t hinv1 ih1 => ?_)
  let i := t.1
  have hiLe : i.toNat ≤ n2 := hinv1.2.2.1; have hiMod : i.toNat % 2 ^ (d + 1) = 0 := hinv1.2.2.2.1
  refine wp_ult_jnz (fun hiLtB => ?_) (fun hiGeB => ?_)
  · have hiLt : i.toNat < n2 := hn2Eq ▸ hiLtB
    have hStep := bv64_step_pow2_toNat hpow2Pos hiLt hiMod hn2Mod hn2Lt58
    have hi2LeN : i.toNat + 2 ^ (d + 1) ≤ n.toNat := Nat.le_trans hStep.2.1 hn2Le
    have hadd2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [hpow2, Nat.two_mul]
    have hi1LeN : i.toNat + 2 ^ d ≤ n.toNat :=
      Nat.le_trans (Nat.add_le_add_left (hadd2 ▸ Nat.le_add_right (2 ^ d) (2 ^ d)) i.toNat) hi2LeN
    have hi11LeN : i.toNat + 2 ^ d + 2 ^ d ≤ n.toNat :=
      (Nat.add_assoc i.toNat (2 ^ d) (2 ^ d)).symm ▸ (hadd2 ▸ hi2LeN)
    exact wp_ld_vec_idx hRa (hasL.symm ▸ hi1LeN) hw
      (wp_ld_vec_idx hRb (hbsL.symm ▸ hi1LeN) hw
        (head_wp_ffma_vec rfl rfl rfl fun acc0' hRel0 =>
          wp_ld_vec_idx_plus hs1 hRa (hasL.symm ▸ hi11LeN) hw
            (wp_ld_vec_idx_plus hs1 hRb (hbsL.symm ▸ hi11LeN) hw
              (head_wp_ffma_vec rfl rfl rfl fun acc1' hRel1 =>
                head_wp_add rfl rfl (ih1 (i + s2, acc0', acc1', ()) (hs2 ▸ hStep.2.2.1)
                  (hs2 ▸ vecDotBothInv_step2_slice hd hiLt hn2Mod hn2Lt58 hasL hbsL
                    hi1LeN hi11LeN hinv1 hRel0 hRel1))))))
  · have hiEq : i.toNat = n2 := Nat.le_antisymm hiLe (hn2Eq ▸ hiGeB)
    have hiDivPos : 0 < i.toNat / 2 ^ (d + 1) := hiEq.symm ▸ nat_div_pos_of_sub_mod hpow2Pos hnMin
    have hdHalfLe : i.toNat / 2 ^ (d + 1) + 1 ≤ i.toNat / 2 ^ d :=
      hpow2 ▸ nat_div_half_add1_le hpowPos (hpow2 ▸ hiMod) (hpow2 ▸ hiDivPos)
    have hn2Le1 : n2 ≤ n.toNat - n.toNat % 2 ^ d := by
      show n.toNat - n.toNat % 2 ^ (d + 1) ≤ n.toNat - n.toNat % 2 ^ d
      rw [hpow2]; exact nat_sub_mod_two_mul_le n.toNat (2 ^ d)
    exact head_wp_fadd_vec rfl rfl fun accInit hAdd =>
      wp_dot_vec_loop1x hd0 hw hm1 hs1 hasL hbsL hn58 hRa hRb
        (vecDotBothInv_halve hn2Le1 (Nat.sub_le _ _) hdHalfLe hinv1 hAdd) hExit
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
  dsimp only [vsolvDotTier1Sub]
  refine wp_dot_vec_tier (d := 3) (by decide) (by decide) rfl rfl rfl rfl
    hasL hbsL hn58 (Nat.le_trans (by decide) hn256) hRa hRb fun q hkEq hinv2 => ?_
  let k := q.1; let acc := q.2.1
  have hkMod : k.toNat % 8 = 0 := hinv2.2.2.2.1
  have hkDivPos : 0 < k.toNat / 8 :=
    hkEq.symm ▸ nat_div_pos_of_sub_mod (by decide) (Nat.le_trans (by decide) hn256)
  have hdk3 : k.toNat / 8 + 3 ≤ k.toNat :=
    nat_div_add_le_of_mul_ge (by decide) (by decide) hkMod hkDivPos
  have hdk1 : k.toNat / 8 + 1 ≤ k.toNat := Nat.le_trans (Nat.add_le_add_left (by decide) _) hdk3
  refine head_wp_unpair (v1 := acc.1) (v2 := acc.2) rfl rfl
    (head_wp_fadd_vec (d := 2) (va := acc.1) (vb := acc.2) rfl rfl fun s4 hs4 =>
      wp_dot_hsum4 fun a01 a23 r ha01 ha23 hr => hJtail r k ?_ ?_)
  · have hV4 := vecVsolvDotTreeInv_halve (k := 2) (depth := k.toNat / 8) (i := k)
      hdk1 (by rw [VecF64LoopKit.pairLane_eq_lane_succ 2 acc]; exact hinv2.1) hs4
    exact vecVsolvDotTreeInv4_to_tail (fun _ => hdk3) hV4 ha01 ha23 hr
  · have hS4 := VecF64LoopKit.vecFmaDotInv_halve (k := 2)
      (by rw [VecF64LoopKit.pairLane_eq_lane_succ 2 acc]; exact hinv2.2) hs4
    exact VecF64LoopKit.vecFmaTreeInv_to_fmaTailInv (Nat.sub_le _ _)
      (VecF64LoopKit.vecFmaTreeInv4_hsum hS4 ha01 ha23 hr) (fun _ => hdk3)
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
  dsimp only [vsolvDotTier2Sub]
  refine wp_dot_vec_tier (d := 2) (by decide) (by decide) rfl rfl rfl rfl
    hasL hbsL hn58 (Nat.le_trans (by decide) hn128) hRa hRb fun q hkEq hinv2 => ?_
  let k := q.1
  have hkMod : k.toNat % 4 = 0 := hinv2.2.2.2.1
  have hkDivPos : 0 < k.toNat / 4 :=
    hkEq.symm ▸ nat_div_pos_of_sub_mod (by decide) (Nat.le_trans (by decide) hn128)
  have hdk2 : k.toNat / 4 + 2 ≤ k.toNat :=
    nat_div_add_le_of_mul_ge (by decide) (by decide) hkMod hkDivPos
  refine wp_dot_hsum4 fun a01 a23 r ha01 ha23 hr =>
    hJtail r k (vecVsolvDotTreeInv4_to_tail (fun _ => hdk2) hinv2.1 ha01 ha23 hr)
      (VecF64LoopKit.vecFmaTreeInv_to_fmaTailInv (Nat.sub_le _ _)
        (VecF64LoopKit.vecFmaTreeInv4_hsum hinv2.2 ha01 ha23 hr) (fun _ => hdk2))
private theorem lane_tuple4 (xs : List (BitVec 64)) (i : Nat) (l : Fin 4) :
    lane 2 (((xs.getD i 0#64, xs.getD (i + 1) 0#64),
      (xs.getD (i + 2) 0#64, xs.getD (i + 3) 0#64)) : Val (Ty.vec 2 f64)) l.val =
      xs.getD (i + l.val) 0#64 := by
  rcases l with ⟨_ | _ | _ | _ | k, hl⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd hl (Nat.not_lt.mpr (Nat.le_add_left 4 k))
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
  dsimp only [vsolvDotTier3Sub]
  let n4 := n.toNat - n.toNat % 4
  have hn4Eq : (n &&& ~~~3#64).toNat = n4 := bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  have hn4Le : n4 ≤ n.toNat := Nat.sub_le _ _
  have hn4Mod : n4 % 4 = 0 := nat_sub_mod_mod n.toNat 4
  have hnLt64 : n.toNat < 2 ^ 64 := nat_lt_pow64_of_lt58 hn58
  have hn4Lt64 : n4 < 2 ^ 64 := Nat.lt_of_le_of_lt hn4Le hnLt64
  refine head_wp_not_bits rfl (head_wp_and rfl rfl ?_)
  refine wp_loop_inv_same (ts := [i64, f64, f64, f64, f64])
    (fun t =>
      VecVsolvDotInv 4 as bs n.toNat n4
        (fun l => lane 2 ((t.2.1, t.2.2.1), (t.2.2.2.1, t.2.2.2.2.1)) l.val) t.1 ∧
      VecF64LoopKit.VecFmaDotInv 4 as bs n4
        (fun l => lane 2 ((t.2.1, t.2.2.1), (t.2.2.2.1, t.2.2.2.2.1)) l.val) t.1)
    (fun t => n4 - t.1.toNat)
    (fun J1 hJ1 => hJ1 (0#64, 0#64, 0#64, 0#64, 0#64, ()) (by
      have hz : (fun l : Fin 4 =>
          lane 2 (((0#64, 0#64), (0#64, 0#64)) : Val (Ty.vec 2 f64)) l.val) = fun _ => 0#64 :=
        funext (lane_splatV4 0#64)
      exact hz.symm ▸ ⟨vecVsolvDotInv_init (by decide) as bs n.toNat n4 hn4Le,
        VecF64LoopKit.vecFmaDotInv_init (by decide) as bs n4⟩))
    (fun J1 t hinv1 ih1 => ?_)
  let i := t.1; let s0 := t.2.1; let s1 := t.2.2.1; let s2 := t.2.2.2.1; let s3 := t.2.2.2.2.1
  have hiMod4 := hinv1.2.2.2.1
  refine wp_ult_jnz (fun hiLtB => ?_) (fun _ => ?_)
  · have hiLt : i.toNat < n4 := hn4Eq ▸ hiLtB
    have hM := bv64_measure_sub4 hiLt hiMod4 hnLt64
    have hi4LeN : i.toNat + 4 ≤ n.toNat := Nat.le_trans (hM.1 ▸ hM.2.2.2.1) hn4Le
    have hi0Lt : i.toNat < n.toNat :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hi4LeN
    have hi1Lt : i.toNat + 1 < n.toNat := nat_add_lt_of_add_le hi4LeN (by decide)
    have hi2Lt : i.toNat + 2 < n.toNat := nat_add_lt_of_add_le hi4LeN (by decide)
    refine wp_dot_elem0 hRa hRb (hasL.symm ▸ hi0Lt) (hbsL.symm ▸ hi0Lt) fun s0' hs0' =>
      wp_dot_elem_add rfl (Nat.lt_trans hi1Lt hnLt64) hRa hRb (hasL.symm ▸ hi1Lt)
        (hbsL.symm ▸ hi1Lt) fun s1' hs1' =>
      wp_dot_elem_add rfl (Nat.lt_trans hi2Lt hnLt64) hRa hRb (hasL.symm ▸ hi2Lt)
        (hbsL.symm ▸ hi2Lt) fun s2' hs2' =>
      wp_dot_elem_add rfl (Nat.lt_trans hM.2.1 hnLt64) hRa hRb (hasL.symm ▸ hM.2.1)
        (hbsL.symm ▸ hM.2.1) fun s3' hs3' =>
      head_wp_add rfl rfl (ih1 (i + 4#64, s0', s1', s2', s3', ()) hM.2.2.1 ?_)
    have hRel : vecFloatRel3 UnpackedFloat.fma 2
        ((as.getD i.toNat 0#64, as.getD (i.toNat + 1) 0#64),
          (as.getD (i.toNat + 2) 0#64, as.getD (i.toNat + 3) 0#64))
        ((bs.getD i.toNat 0#64, bs.getD (i.toNat + 1) 0#64),
          (bs.getD (i.toNat + 2) 0#64, bs.getD (i.toNat + 3) 0#64))
        ((s0, s1), (s2, s3)) ((s0', s1'), (s2', s3')) := ⟨⟨hs0', hs1'⟩, ⟨hs2', hs3'⟩⟩
    exact ⟨vecVsolvDotInv_step1 (d := 2) (by decide) hiLt hn4Mod hn4Lt64 hinv1.1 hRel
        (lane_tuple4 as i.toNat) (lane_tuple4 bs i.toNat),
      VecF64LoopKit.vecFmaDotInv_step1 (d := 2) (by decide) hiLt hn4Mod hn4Lt64 hinv1.2 hRel
        (lane_tuple4 as i.toNat) (lane_tuple4 bs i.toNat)⟩
  · have hdk : 0 < i.toNat → i.toNat / 4 + 2 ≤ i.toNat := fun hpos =>
      nat_div_add_le_of_mul_ge (by decide) (by decide) hiMod4
        (Nat.pos_of_ne_zero fun hz =>
          Nat.ne_of_gt hpos (by rw [← nat_mul_div_of_mod_zero hiMod4, hz]))
    refine head_wp_fadd_d rfl rfl fun s01 hs01 =>
      head_wp_fadd_d rfl rfl fun s23 hs23 =>
      head_wp_fadd_d rfl rfl fun r hs =>
      hJtail r i (vecVsolvDotTreeInv4_to_tail hdk hinv1.1 hs01 hs23 hs)
        (VecF64LoopKit.vecFmaTreeInv_to_fmaTailInv hn4Le
          (VecF64LoopKit.vecFmaTreeInv4_hsum hinv1.2 hs01 hs23 hs) hdk)

/-- `bwen_vsolv_dot` satisfies `bwenVsolvDotSpec` for both aliased and disjoint inputs
(3-tier vectorized `v8f64`/`v4f64`/scalar). -/
public theorem bwen_vsolv_dot_wp (Γ : Env) :
    ∀ xs m Q X, bwenVsolvDotSpec xs m Q X → Func.wp Γ bwen_vsolv_dot_body xs m Q X := by
  intro xs mem Q X hSpec
  rcases xs with ⟨aPtr, bPtr, n, ⟨⟩⟩
  rcases hSpec with ⟨as, bs, R, hS⟩
  have hAB := hS.2.1 mem hS.1
  rcases hAB.1 with ⟨Ra, hRa⟩; rcases hAB.2 with ⟨Rb, hRb⟩
  have hasL := hS.2.2.1; have hbsL := hS.2.2.2.1; have hn58 := hS.2.2.2.2.1; have hQ := hS.2.2.2.2.2
  have hnLt64 : n.toNat < 2 ^ 64 := nat_lt_pow64_of_lt58 hn58
  dsimp only [Func.wp, bwen_vsolv_dot_body]
  refine wp_3tier_dispatch (ts := [f64, i64]) 256#64 128#64
    (fun t m' => m' = mem ∧ DotTailBothInv as bs n.toNat t.1 t.2.1)
    (fun hn256 J hJ => by
      fsplit_wp (bwen_vsolv_dot_tier1_wp hasL hbsL hn58 hn256 hRa hRb
        (fun s i h1 h2 => hJ (s, i, ()) mem ⟨rfl, h1, h2⟩)))
    (fun hn128 J hJ => by
      fsplit_wp (bwen_vsolv_dot_tier2_wp hasL hbsL hn58 hn128 hRa hRb
        (fun s i h1 h2 => hJ (s, i, ()) mem ⟨rfl, h1, h2⟩)))
    (fun J hJ => by
      fsplit_wp (bwen_vsolv_dot_tier3_wp hasL hbsL hn58 hRa hRb
        (fun s i h1 h2 => hJ (s, i, ()) mem ⟨rfl, h1, h2⟩)))
    (fun _ t0 m' hT0 => ?_) (fun _ => rfl)
  rw [hT0.1]
  refine wp_loop_inv_same (ts := [f64, i64])
    (fun t => DotTailBothInv as bs n.toNat t.1 t.2.1) (fun t => n.toNat - t.2.1.toNat)
    (fun J2 hJ2 => hJ2 t0 hT0.2) (fun J2 t hT ih2 => ?_)
  let s := t.1; let j := t.2.1
  refine wp_ult_jnz (fun hjLt => ?_) (fun hjGe => ?_)
  · have hStep := bv64_measure_sub1 hjLt hnLt64
    exact wp_dot_elem0 hRa hRb (hasL.symm ▸ hjLt) (hbsL.symm ▸ hjLt) fun s' hsNew =>
      head_wp_add rfl rfl (ih2 (s', j + 1#64, ()) hStep.2.2
        ⟨vsolvDot_tail_step hjLt hT.1 hsNew hStep.1, dotSoundTailInv_step hjLt hn58 hT.2 hsNew⟩)
  · have hjEq : j.toNat = n.toNat := Nat.le_antisymm hT.1.1 hjGe
    exact hQ s (vsolvDot_finish hjEq hT.1) (dotSoundTailInv_finish hjEq hT.2)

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
    · have hlt1 : ¬(idx.val < k + 1) := fun h => hlt (lt_of_lt_succ_ne h hki)
      simp only [hlt, hlt1, ↓reduceIte] at hprev ⊢; exact hprev
private def AxpyLoopInv (dstWs srcWs : List (BitVec 64)) (dstPtr srcPtr scale : BitVec 64)
    (R : Mem 64 → Prop) (n nL stride : Nat) (i : BitVec 64) (ml : Mem 64) : Prop :=
  i.toNat ≤ nL ∧ i.toNat % stride = 0 ∧
  ∃ cur : List (BitVec 64),
    axpyPrefixInv dstWs srcWs scale n i.toNat cur ∧
    (array64 dstPtr cur ⋆ array64 srcPtr srcWs ⋆ R) ml
private theorem wp_axpy_elem0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {dstPtr srcPtr scale i : BitVec 64} {n : Nat}
    {dstWs srcWs cur : List (BitVec 64)} {R : Mem 64 → Prop} {cont : Expr Val Cont rs}
    (hm : (array64 dstPtr cur ⋆ array64 srcPtr srcWs ⋆ R) m)
    (hsrcL : srcWs.length = n) (hi : i.toNat < n)
    (hInv : axpyPrefixInv dstWs srcWs scale n i.toNat cur)
    (hk : ∀ r m', axpyPrefixInv dstWs srcWs scale n (i.toNat + 1) (cur.set i.toNat r) →
      (array64 dstPtr (cur.set i.toNat r) ⋆ array64 srcPtr srcWs ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var i, .imm 8#64, ())) fun pd1 =>
      .let_ (Op.mk (.add i64) (.var dstPtr, .var pd1.1, ())) fun pd2 =>
      eLdF64 srcPtr i fun vs => eLdF64 dstPtr i fun vd =>
      .let_ (Op.mk (.ffma f64) (.var scale, .var vs, .var vd, ())) fun pf =>
      .store (t := f64) (.var pf.1) (.var pd2.1) cont) m :=
  head_wp_mul rfl rfl (head_wp_add rfl rfl
    (wp_ld_f64_idx (sep2_2 hm) (hsrcL.symm ▸ hi)
      (wp_ld_f64_idx (sep2_1 hm) (hInv.1.symm ▸ hi)
        (head_wp_ffma_d rfl rfl rfl fun r hr =>
          wp_st_f64 i.toNat hm (bv64_addr_idx dstPtr i) (hInv.1.symm ▸ hi) fun m' hm' =>
            hk r m' (axpyPrefixInv_step1 hi hInv hr) hm'))))
private theorem wp_axpy_elem_add {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c n : Nat} {dstPtr srcPtr scale i cB : BitVec 64}
    {dstWs srcWs cur : List (BitVec 64)} {R : Mem 64 → Prop} {cont : Expr Val Cont rs}
    (hc : cB = BitVec.ofNat 64 c) (hc64 : i.toNat + c < 2 ^ 64)
    (hm : (array64 dstPtr cur ⋆ array64 srcPtr srcWs ⋆ R) m)
    (hsrcL : srcWs.length = n) (hi : i.toNat + c < n)
    (hInv : axpyPrefixInv dstWs srcWs scale n (i.toNat + c) cur)
    (hk : ∀ r m',
      axpyPrefixInv dstWs srcWs scale n (i.toNat + c + 1) (cur.set (i.toNat + c) r) →
      (array64 dstPtr (cur.set (i.toNat + c) r) ⋆ array64 srcPtr srcWs ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var i, .imm cB, ())) fun pd0 =>
      .let_ (Op.mk (.mul i64) (.var pd0.1, .imm 8#64, ())) fun pd1 =>
      .let_ (Op.mk (.add i64) (.var dstPtr, .var pd1.1, ())) fun pd2 =>
      eLdF64A srcPtr i cB fun vs => eLdF64A dstPtr i cB fun vd =>
      .let_ (Op.mk (.ffma f64) (.var scale, .var vs, .var vd, ())) fun pf =>
      .store (t := f64) (.var pf.1) (.var pd2.1) cont) m :=
  head_wp_add rfl rfl (head_wp_mul rfl rfl (head_wp_add rfl rfl
    (wp_ld_f64_idx_add hc hc64 (sep2_2 hm) (hsrcL.symm ▸ hi)
      (wp_ld_f64_idx_add hc hc64 (sep2_1 hm) (hInv.1.symm ▸ hi)
        (head_wp_ffma_d rfl rfl rfl fun r hr =>
          wp_st_f64 (i.toNat + c) hm (hc ▸ bv64_addr_idx_add dstPtr i c hc64) (hInv.1.symm ▸ hi)
            fun m' hm' => hk r m' (axpyPrefixInv_step1 hi hInv hr) hm')))))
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
private theorem axpyPrefixInv_stepVec2 {d n k : Nat}
    {dstWs srcWs cur : List (BitVec 64)} {scale : BitVec 64}
    {vsc d0 d1 : Val (Ty.vec d f64)}
    (hk1 : k + 2 ^ d ≤ n) (hk2 : k + 2 ^ d + 2 ^ d ≤ n) (hsrcL : srcWs.length = n)
    (hInv : axpyPrefixInv dstWs srcWs scale n k cur)
    (hvsc : ∀ l : Fin (2 ^ d), lane d vsc l.val = scale)
    (hd0 : vecFloatRel3 UnpackedFloat.fma d vsc
      (vecF64OfList d ((srcWs.drop k).take (2 ^ d)))
      (vecF64OfList d ((cur.drop k).take (2 ^ d))) d0)
    (hd1 : vecFloatRel3 UnpackedFloat.fma d vsc
      (vecF64OfList d ((srcWs.drop (k + 2 ^ d)).take (2 ^ d)))
      (vecF64OfList d ((cur.drop (k + 2 ^ d)).take (2 ^ d))) d1) :
    let p0 := cur.take k ++ vecF64ToList d d0 ++ cur.drop (k + 2 ^ d)
    p0.length = n ∧
    axpyPrefixInv dstWs srcWs scale n (k + (2 ^ d + 2 ^ d))
      (p0.take (k + 2 ^ d) ++ vecF64ToList d d1 ++ p0.drop (k + 2 ^ d + 2 ^ d)) := by
  have hS0 := axpyPrefixInv_stepVec hk1 hsrcL hInv hvsc hd0
  have hdrop : (cur.take k ++ vecF64ToList d d0 ++ cur.drop (k + 2 ^ d)).drop (k + 2 ^ d) =
      cur.drop (k + 2 ^ d) :=
    list_drop_splice (hInv.1.symm ▸ hk1) (vecF64ToList_length d d0)
  have hS1 := axpyPrefixInv_stepVec hk2 hsrcL hS0 hvsc (hdrop.symm ▸ hd1)
  exact ⟨hS0.1, Nat.add_assoc k (2 ^ d) (2 ^ d) ▸ hS1⟩
private c0_subexpr! vsolvAxpyTier1Sub from bwen_vsolv_axpy_body at
  [to_group, entry, to_jnz, jnzT]
private c0_subexpr! vsolvAxpyTier2Sub from bwen_vsolv_axpy_body at
  [to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]
private c0_subexpr! vsolvAxpyTier3Sub from bwen_vsolv_axpy_body at
  [to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]
private theorem wp_axpy_vec_loop1x {d : Nat} {Γ : Env} {Q : Post []} {X : XPost}
    {dstPtr srcPtr scale n m1 s1 i : BitVec 64} {vsc : Val (Ty.vec d f64)} {ml : Mem 64}
    {dstWs srcWs : List (BitVec 64)} {R : Mem 64 → Prop} {Jtail : Cont [i64]}
    (hd0 : d ≤ 63) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hm1 : m1 = BitVec.ofNat 64 (2 ^ d - 1)) (hs1 : s1 = BitVec.ofNat 64 (2 ^ d))
    (hsrcL : srcWs.length = n.toNat) (hn58 : n.toNat < 2 ^ 58)
    (hvsc : ∀ l : Fin (2 ^ d), lane d vsc l.val = scale)
    (hInit : AxpyLoopInv dstWs srcWs dstPtr srcPtr scale R n.toNat (n.toNat - n.toNat % 2 ^ d)
      (2 ^ d) i ml)
    (hJtail : ∀ (i : BitVec 64) (cur : List (BitVec 64)) (m' : Mem 64),
      i.toNat ≤ n.toNat → axpyPrefixInv dstWs srcWs scale n.toNat i.toNat cur →
      (array64 dstPtr cur ⋆ array64 srcPtr srcWs ⋆ R) m' → Jtail (i, ()) m') :
    wp Γ Q X (.let_ (Op.mk (.not i64) (.imm m1, ())) fun pm1 =>
      .let_ (Op.mk (.and i64) (.var n, .var pm1.1, ())) fun pn1 =>
      .group (sig := [[i64]])
        (fun Js2 => Blocks.cons (fun q => eUltJnz (.var q.1) (.var pn1.1)
          (eLdVec d srcPtr q.1 fun vs => eLdVec d dstPtr q.1 fun vd =>
           .let_ (Op.mk (.ffma (Ty.vec d f64)) (.var vsc, .var vs, .var vd, ())) fun qf =>
           eStVec d dstPtr q.1 (.var qf.1)
             (.let_ (Op.mk (.add i64) (.var q.1, .imm s1, ())) fun qi =>
              .jump Js2.1 (.var qi.1, ())))
          (.jump Jtail (.var q.1, ()))) Blocks.nil)
        (fun Js2 => .jump Js2.1 (.var i, ()))) ml := by
  let n1 := n.toNat - n.toNat % 2 ^ d
  have hn1Eq : (n &&& ~~~m1).toNat = n1 := hm1 ▸ bv64_and_not_pow2_sub1_toNat d hd0 n
  have hn1Le : n1 ≤ n.toNat := Nat.sub_le _ _
  have hn1Mod : n1 % 2 ^ d = 0 := nat_sub_mod_mod n.toNat (2 ^ d)
  have hn1Lt58 : n1 < 2 ^ 58 := Nat.lt_of_le_of_lt hn1Le hn58
  refine head_wp_not_bits rfl (head_wp_and rfl rfl ?_)
  refine wp_loop_inv_mu (ts := [i64])
    (fun q ml2 => AxpyLoopInv dstWs srcWs dstPtr srcPtr scale R n.toNat n1 (2 ^ d) q.1 ml2)
    (fun q => n1 - q.1.toNat)
    (fun J2 hJ2 => hJ2 (i, ()) ml hInit) (fun J2 q ml2 hinv2 ih2 => ?_)
  let k := q.1
  rcases hinv2.2.2 with ⟨cur2, hcur2⟩
  have hcur2L : cur2.length = n.toNat := hcur2.1.1
  refine wp_ult_jnz (fun hkLtB => ?_) (fun _ => ?_)
  · have hkLt : k.toNat < n1 := hn1Eq ▸ hkLtB
    have hS := bv64_step_pow2_toNat (Nat.two_pow_pos d) hkLt hinv2.2.1 hn1Mod hn1Lt58
    have hk1LeN : k.toNat + 2 ^ d ≤ n.toNat := Nat.le_trans hS.2.1 hn1Le
    exact wp_ld_vec_idx (sep2_2 hcur2.2) (hsrcL.symm ▸ hk1LeN) hw
      (wp_ld_vec_idx (sep2_1 hcur2.2) (hcur2L.symm ▸ hk1LeN) hw
        (head_wp_ffma_vec rfl rfl rfl fun d0 hd0 =>
          wp_st_vec_idx hcur2.2 (hcur2L.symm ▸ hk1LeN) hw fun ml3 hml3 =>
            head_wp_add rfl rfl (ih2 (k + s1, ()) ml3 (hs1 ▸ hS.2.2.1)
              ⟨hs1 ▸ hS.1 ▸ hS.2.1, hs1 ▸ hS.2.2.2, _,
                hs1 ▸ hS.1.symm ▸ axpyPrefixInv_stepVec hk1LeN hsrcL hcur2.1 hvsc hd0, hml3⟩)))
  · exact hJtail k cur2 ml2 (Nat.le_trans hinv2.1 hn1Le) hcur2.1 hcur2.2
private theorem wp_axpy_vec_tier {d : Nat} {Γ : Env} {Q : Post []} {X : XPost}
    {dstPtr srcPtr scale n m2 m1 s1 s2 : BitVec 64} {vsc : Val (Ty.vec d f64)} {mem : Mem 64}
    {dstWs srcWs : List (BitVec 64)} {R : Mem 64 → Prop} {Jtail : Cont [i64]}
    (hd : d + 1 ≤ 63) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hm2 : m2 = BitVec.ofNat 64 (2 ^ (d + 1) - 1)) (hm1 : m1 = BitVec.ofNat 64 (2 ^ d - 1))
    (hs1 : s1 = BitVec.ofNat 64 (2 ^ d)) (hs2 : s2 = BitVec.ofNat 64 (2 ^ (d + 1)))
    (hm : (array64 dstPtr dstWs ⋆ array64 srcPtr srcWs ⋆ R) mem)
    (hdstL : dstWs.length = n.toNat) (hsrcL : srcWs.length = n.toNat) (hn58 : n.toNat < 2 ^ 58)
    (hvsc : ∀ l : Fin (2 ^ d), lane d vsc l.val = scale)
    (hJtail : ∀ (i : BitVec 64) (cur : List (BitVec 64)) (m' : Mem 64),
      i.toNat ≤ n.toNat → axpyPrefixInv dstWs srcWs scale n.toNat i.toNat cur →
      (array64 dstPtr cur ⋆ array64 srcPtr srcWs ⋆ R) m' → Jtail (i, ()) m') :
    wp Γ Q X (.let_ (Op.mk (.not i64) (.imm m2, ())) fun pm2 =>
      .let_ (Op.mk (.and i64) (.var n, .var pm2.1, ())) fun pn2 =>
      .group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p => eUltJnz (.var p.1) (.var pn2.1)
          (eLdVec d srcPtr p.1 fun vs0 => eLdVec d dstPtr p.1 fun vd0 =>
           .let_ (Op.mk (.ffma (Ty.vec d f64)) (.var vsc, .var vs0, .var vd0, ())) fun pf0 =>
           eLdVecP d srcPtr p.1 s1 fun vs1 => eLdVecP d dstPtr p.1 s1 fun vd1 =>
           .let_ (Op.mk (.ffma (Ty.vec d f64)) (.var vsc, .var vs1, .var vd1, ())) fun pf1 =>
           eStVec d dstPtr p.1 (.var pf0.1) (eStVecP d dstPtr p.1 s1 (.var pf1.1)
             (.let_ (Op.mk (.add i64) (.var p.1, .imm s2, ())) fun pi =>
               .jump Js.1 (.var pi.1, ()))))
          (.let_ (Op.mk (.not i64) (.imm m1, ())) fun pm1 =>
           .let_ (Op.mk (.and i64) (.var n, .var pm1.1, ())) fun pn1 =>
           .group (sig := [[i64]])
             (fun Js2 => Blocks.cons (fun q => eUltJnz (.var q.1) (.var pn1.1)
               (eLdVec d srcPtr q.1 fun vs => eLdVec d dstPtr q.1 fun vd =>
                .let_ (Op.mk (.ffma (Ty.vec d f64)) (.var vsc, .var vs, .var vd, ())) fun qf =>
                eStVec d dstPtr q.1 (.var qf.1)
                  (.let_ (Op.mk (.add i64) (.var q.1, .imm s1, ())) fun qi =>
                   .jump Js2.1 (.var qi.1, ())))
               (.jump Jtail (.var q.1, ()))) Blocks.nil)
             (fun Js2 => .jump Js2.1 (.var p.1, ()))))
          Blocks.nil)
        (fun Js => .jump Js.1 (.imm 0#64, ()))) mem := by
  have hd0 : d ≤ 63 := Nat.le_trans (Nat.le_succ d) hd
  have hpow2Pos : 0 < 2 ^ (d + 1) := Nat.two_pow_pos (d + 1)
  have hpow2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
  have hadd2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [hpow2, Nat.two_mul]
  let n2 := n.toNat - n.toNat % 2 ^ (d + 1)
  have hn2Eq : (n &&& ~~~m2).toNat = n2 := hm2 ▸ bv64_and_not_pow2_sub1_toNat (d + 1) hd n
  have hn2Le : n2 ≤ n.toNat := Nat.sub_le _ _
  have hn2Mod : n2 % 2 ^ (d + 1) = 0 := nat_sub_mod_mod n.toNat (2 ^ (d + 1))
  have hn2Lt58 : n2 < 2 ^ 58 := Nat.lt_of_le_of_lt hn2Le hn58
  refine head_wp_not_bits rfl (head_wp_and rfl rfl ?_)
  refine wp_loop_inv_mu (ts := [i64])
    (fun t ml => AxpyLoopInv dstWs srcWs dstPtr srcPtr scale R n.toNat n2 (2 ^ (d + 1)) t.1 ml)
    (fun t => n2 - t.1.toNat)
    (fun J1 hJ1 => hJ1 (0#64, ()) mem
      ⟨Nat.zero_le _, Nat.zero_mod _, dstWs, ⟨hdstL, fun _ => by simp⟩, hm⟩)
    (fun J1 t ml hinv1 ih1 => ?_)
  let i := t.1
  rcases hinv1.2.2 with ⟨cur, hcur⟩
  have hcurL : cur.length = n.toNat := hcur.1.1
  refine wp_ult_jnz (fun hiLtB => ?_) (fun _ => ?_)
  · have hiLt : i.toNat < n2 := hn2Eq ▸ hiLtB
    have hS := bv64_step_pow2_toNat hpow2Pos hiLt hinv1.2.1 hn2Mod hn2Lt58
    have hi2LeN : i.toNat + 2 ^ (d + 1) ≤ n.toNat := Nat.le_trans hS.2.1 hn2Le
    have hi1LeN : i.toNat + 2 ^ d ≤ n.toNat :=
      Nat.le_trans (Nat.add_le_add_left (hadd2 ▸ Nat.le_add_right (2 ^ d) (2 ^ d)) i.toNat) hi2LeN
    have hi11LeN : i.toNat + 2 ^ d + 2 ^ d ≤ n.toNat :=
      (Nat.add_assoc i.toNat (2 ^ d) (2 ^ d)).symm ▸ (hadd2 ▸ hi2LeN)
    refine wp_ld_vec_idx (sep2_2 hcur.2) (hsrcL.symm ▸ hi1LeN) hw
      (wp_ld_vec_idx (sep2_1 hcur.2) (hcurL.symm ▸ hi1LeN) hw
        (head_wp_ffma_vec rfl rfl rfl fun d0 hd0 =>
          wp_ld_vec_idx_plus hs1 (sep2_2 hcur.2) (hsrcL.symm ▸ hi11LeN) hw
            (wp_ld_vec_idx_plus hs1 (sep2_1 hcur.2) (hcurL.symm ▸ hi11LeN) hw
              (head_wp_ffma_vec rfl rfl rfl fun d1 hd1 => ?_))))
    have hS12 := axpyPrefixInv_stepVec2 hi1LeN hi11LeN hsrcL hcur.1 hvsc hd0 hd1
    exact wp_st_vec_idx hcur.2 (hcurL.symm ▸ hi1LeN) hw fun ml1 hml1 =>
      wp_st_vec_idx_plus hs1 hml1 (hS12.1.symm ▸ hi11LeN) hw fun ml2 hml2 =>
      head_wp_add rfl rfl (ih1 (i + s2, ()) ml2 (hs2 ▸ hS.2.2.1)
        ⟨hs2 ▸ hS.1 ▸ hS.2.1, hs2 ▸ hS.2.2.2, _, hs2 ▸ hS.1.symm ▸ hadd2.symm ▸ hS12.2, hml2⟩)
  · have hiLe1 : i.toNat ≤ n.toNat - n.toNat % 2 ^ d := Nat.le_trans hinv1.1 (by
      show n.toNat - n.toNat % 2 ^ (d + 1) ≤ n.toNat - n.toNat % 2 ^ d
      rw [hpow2]; exact nat_sub_mod_two_mul_le n.toNat (2 ^ d))
    exact wp_axpy_vec_loop1x hd0 hw hm1 hs1 hsrcL hn58 hvsc
      ⟨hiLe1, nat_mod_of_two_mul_mod (hpow2 ▸ hinv1.2.1), cur, hcur.1, hcur.2⟩ hJtail
private theorem bwen_vsolv_axpy_tier1_wp {Γ : Env} {Q : Post []} {X : XPost}
    {dstPtr srcPtr scale n : BitVec 64} {mem : Mem 64}
    {dstWs srcWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {Jtail : Cont [i64]}
    (hm : (array64 dstPtr dstWs ⋆ array64 srcPtr srcWs ⋆ R) mem)
    (hdstL : dstWs.length = n.toNat) (hsrcL : srcWs.length = n.toNat)
    (hn58 : n.toNat < 2 ^ 58)
    (hJtail : ∀ (i : BitVec 64) (cur : List (BitVec 64)) (m' : Mem 64),
      i.toNat ≤ n.toNat → axpyPrefixInv dstWs srcWs scale n.toNat i.toNat cur →
      (array64 dstPtr cur ⋆ array64 srcPtr srcWs ⋆ R) m' → Jtail (i, ()) m') :
    wp Γ Q X (vsolvAxpyTier1Sub dstPtr srcPtr scale n (Jtail, ())) mem := by
  dsimp only [vsolvAxpyTier1Sub]
  exact head_wp_mkpair rfl rfl (head_wp_mkpair rfl rfl (head_wp_mkpair rfl rfl
    (wp_axpy_vec_tier (d := 3) (by decide) (by decide) rfl rfl rfl rfl
      hm hdstL hsrcL hn58 (lane_splatV8 scale) hJtail)))
private theorem bwen_vsolv_axpy_tier2_wp {Γ : Env} {Q : Post []} {X : XPost}
    {dstPtr srcPtr scale n : BitVec 64} {mem : Mem 64}
    {dstWs srcWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {Jtail : Cont [i64]}
    (hm : (array64 dstPtr dstWs ⋆ array64 srcPtr srcWs ⋆ R) mem)
    (hdstL : dstWs.length = n.toNat) (hsrcL : srcWs.length = n.toNat)
    (hn58 : n.toNat < 2 ^ 58)
    (hJtail : ∀ (i : BitVec 64) (cur : List (BitVec 64)) (m' : Mem 64),
      i.toNat ≤ n.toNat → axpyPrefixInv dstWs srcWs scale n.toNat i.toNat cur →
      (array64 dstPtr cur ⋆ array64 srcPtr srcWs ⋆ R) m' → Jtail (i, ()) m') :
    wp Γ Q X (vsolvAxpyTier2Sub dstPtr srcPtr scale n (Jtail, ())) mem := by
  dsimp only [vsolvAxpyTier2Sub]
  exact head_wp_mkpair rfl rfl (head_wp_mkpair rfl rfl
    (wp_axpy_vec_tier (d := 2) (by decide) (by decide) rfl rfl rfl rfl
      hm hdstL hsrcL hn58 (lane_splatV4 scale) hJtail))
private theorem bwen_vsolv_axpy_tier3_wp {Γ : Env} {Q : Post []} {X : XPost}
    {dstPtr srcPtr scale n : BitVec 64} {mem : Mem 64}
    {dstWs srcWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {Jtail : Cont [i64]}
    (hm : (array64 dstPtr dstWs ⋆ array64 srcPtr srcWs ⋆ R) mem)
    (hdstL : dstWs.length = n.toNat) (hsrcL : srcWs.length = n.toNat)
    (hn58 : n.toNat < 2 ^ 58)
    (hJtail : ∀ (i : BitVec 64) (cur : List (BitVec 64)) (m' : Mem 64),
      i.toNat ≤ n.toNat → axpyPrefixInv dstWs srcWs scale n.toNat i.toNat cur →
      (array64 dstPtr cur ⋆ array64 srcPtr srcWs ⋆ R) m' → Jtail (i, ()) m') :
    wp Γ Q X (vsolvAxpyTier3Sub dstPtr srcPtr scale n (Jtail, ())) mem := by
  dsimp only [vsolvAxpyTier3Sub]
  let n4 := n.toNat - n.toNat % 4
  have hn4Eq : (n &&& ~~~3#64).toNat = n4 := bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  have hn4Le : n4 ≤ n.toNat := Nat.sub_le _ _
  have hnLt64 : n.toNat < 2 ^ 64 := nat_lt_pow64_of_lt58 hn58
  refine head_wp_not_bits rfl (head_wp_and rfl rfl ?_)
  refine wp_loop_inv_mu (ts := [i64])
    (fun t ml => AxpyLoopInv dstWs srcWs dstPtr srcPtr scale R n.toNat n4 4 t.1 ml)
    (fun t => n4 - t.1.toNat)
    (fun J1 hJ1 => hJ1 (0#64, ()) mem
      ⟨Nat.zero_le _, rfl, dstWs, ⟨hdstL, fun _ => by simp⟩, hm⟩)
    (fun J1 t ml hinv1 ih1 => ?_)
  let i := t.1
  rcases hinv1.2.2 with ⟨cur, hcur⟩
  refine wp_ult_jnz (fun hiLtB => ?_) (fun _ => ?_)
  · have hiLt : i.toNat < n4 := hn4Eq ▸ hiLtB
    have hM := bv64_measure_sub4 hiLt hinv1.2.1 hnLt64
    have hi4LeN : i.toNat + 4 ≤ n.toNat := Nat.le_trans (hM.1 ▸ hM.2.2.2.1) hn4Le
    have hi0Lt : i.toNat < n.toNat :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hi4LeN
    have hi1Lt : i.toNat + 1 < n.toNat := nat_add_lt_of_add_le hi4LeN (by decide)
    have hi2Lt : i.toNat + 2 < n.toNat := nat_add_lt_of_add_le hi4LeN (by decide)
    refine wp_axpy_elem0 hcur.2 hsrcL hi0Lt hcur.1 fun _ ml1 hP1 hml1 =>
      wp_axpy_elem_add rfl (Nat.lt_trans hi1Lt hnLt64) hml1 hsrcL hi1Lt hP1 fun _ ml2 hP2 hml2 =>
      wp_axpy_elem_add rfl (Nat.lt_trans hi2Lt hnLt64) hml2 hsrcL hi2Lt hP2 fun _ ml3 hP3 hml3 =>
      wp_axpy_elem_add rfl (Nat.lt_trans hM.2.1 hnLt64) hml3 hsrcL hM.2.1 hP3 fun _ ml4 hP4 hml4 =>
      head_wp_add rfl rfl (ih1 (i + 4#64, ()) ml4 hM.2.2.1
        ⟨hM.2.2.2.1, hM.2.2.2.2, _, hM.1.symm ▸ hP4, hml4⟩)
  · exact hJtail i cur ml (Nat.le_trans hinv1.1 hn4Le) hcur.1 hcur.2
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
  dsimp only [Func.wp, bwen_vsolv_axpy_body]
  have hnLt64 : n.toNat < 2 ^ 64 := nat_lt_pow64_of_lt58 hn58
  refine wp_3tier_dispatch (ts := [i64]) 256#64 128#64
    (fun t m0 => AxpyLoopInv dstWs srcWs dstPtr srcPtr scale R n.toNat n.toNat 1 t.1 m0)
    (fun _ J hJ => by
      fsplit_wp (bwen_vsolv_axpy_tier1_wp hm hdstL hsrcL hn58
        (fun i cur m' hi hP hm' => hJ (i, ()) m' ⟨hi, Nat.mod_one _, cur, hP, hm'⟩)))
    (fun _ J hJ => by
      fsplit_wp (bwen_vsolv_axpy_tier2_wp hm hdstL hsrcL hn58
        (fun i cur m' hi hP hm' => hJ (i, ()) m' ⟨hi, Nat.mod_one _, cur, hP, hm'⟩)))
    (fun J hJ => by
      fsplit_wp (bwen_vsolv_axpy_tier3_wp hm hdstL hsrcL hn58
        (fun i cur m' hi hP hm' => hJ (i, ()) m' ⟨hi, Nat.mod_one _, cur, hP, hm'⟩)))
    (fun _ t0 m0 h0 => ?_) (fun _ => rfl)
  refine wp_loop_inv_mu (ts := [i64])
    (fun t ml2 => AxpyLoopInv dstWs srcWs dstPtr srcPtr scale R n.toNat n.toNat 1 t.1 ml2)
    (fun t => n.toNat - t.1.toNat) (fun J2 hJ2 => hJ2 t0 m0 h0) (fun J2 t ml2 hinv2 ih2 => ?_)
  let j := t.1
  rcases hinv2.2.2 with ⟨cur2, hcur2⟩
  refine wp_ult_jnz (fun hjLt => ?_) (fun hjGe => ?_)
  · have hS := bv64_measure_sub1 hjLt hnLt64
    exact wp_axpy_elem0 hcur2.2 hsrcL hjLt hcur2.1 fun _ ml3 hStep hml3 =>
      head_wp_add rfl rfl (ih2 (j + 1#64, ()) ml3 hS.2.2
        ⟨hS.2.1, Nat.mod_one _, _, hS.1.symm ▸ hStep, hml3⟩)
  · have hjEq : t.1.toNat = n.toNat := Nat.le_antisymm hinv2.1 hjGe
    refine hQ cur2 ml2 hcur2.1.1 hcur2.2 fun idx => ?_
    have h := hcur2.1.2 idx
    simp only [hjEq, idx.isLt, ↓reduceIte] at h
    exact h

public theorem bwen_vsolv_axpy_wp (Γ : Env) :
    ∀ xs m Q X, bwenVsolvAxpySpec xs m Q X → Func.wp Γ bwen_vsolv_axpy_body xs m Q X := by
  intro xs mem Q X hSpec
  rcases xs with ⟨dstPtr, srcPtr, scale, n, ⟨⟩⟩
  rcases hSpec with ⟨dstWs, srcWs, R, hS⟩
  refine bwen_vsolv_axpy_wp_rel Γ dstPtr srcPtr scale n mem Q X dstWs srcWs R
    hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1
    fun dstWs' m' hlen hm' hRel => hS.2.2.2.2 dstWs' m' hlen hm' fun i hSc hSrc hDst =>
      floatResultRel_eq_pack_of_res_not_nan (hRel i) (ffma_nearestOrOverflow hSc hSrc hDst).1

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
  rw [hCopy i, rangeSum_empty, rangeSum_empty, (hY i).2, ratPow_zero]
  refine ⟨(hY i).1, ?_⟩
  change (P.y i - (P.y i - 0)).abs ≤ (1 - 1) * ((P.y i).abs + 0) + 0 * eta64
  rw [r_sub_zero, Rat.sub_self, Rat.sub_self, Rat.zero_mul, Rat.zero_mul, Rat.add_zero,
    show (0 : Rat).abs = 0 by decide]
  exact Rat.le_refl
private theorem refreshRowInv_step_zero {P : UnifiedProb} {betaWs rCur : List (BitVec 64)}
    {j : Nat} (hj : j < P.p) (hInv : refreshRowInv P betaWs j rCur)
    (hZero : fcmpLeaf .ne .d (betaWs.getD j 0#64) 0#64 = false) :
    refreshRowInv P betaWs (j + 1) rCur := by
  refine ⟨hj, hInv.2.1, fun Mr hGood i => ?_⟩
  have hbjF : f64IsFinite (betaWs.getD j 0#64) = true := hGood.2.1 ⟨j, hj⟩
  have hbj0 : f64ValRat (betaWs.getD j 0#64) = 0 := by
    by_cases h0 : f64ValRat (betaWs.getD j 0#64) = 0
    · exact h0
    · exact absurd (hZero.symm.trans ((fcmpLeaf_ne_zero_iff hbjF).mpr h0)) Bool.false_ne_true
  have hRow := hInv.2.2 Mr hGood i
  refine ⟨hRow.1, ?_⟩
  have hrErr := hRow.2; dsimp only at hrErr ⊢
  rw [rangeSum_step (Nat.zero_le j) hj, rangeSum_step (Nat.zero_le j) hj]
  have hz1 : P.X i ⟨j, hj⟩ * f64ValRat (betaWs.getD j 0#64) = 0 := by rw [hbj0, Rat.mul_zero]
  rw [hz1, show (0 : Rat).abs = 0 by decide, Rat.add_zero, Rat.add_zero]
  have hA_nn : 0 ≤ (P.y i).abs + rangeSum 0 j
      (fun k => (P.X i k * f64ValRat (betaWs.getD k.val 0#64)).abs) :=
    r_an (rat_abs_nonneg (P.y i))
      (rangeSum_nonneg (p := P.p) (g0 := 0) (g1 := j)
        (f := fun k => (P.X i k * f64ValRat (betaWs.getD k.val 0#64)).abs)
        (fun _ _ _ => rat_abs_nonneg _))
  exact r_tr hrErr (r_add_le
    (r_mr (r_sub_le (ratPow_mono_of_ge_one r_1le_1pu (Nat.le_succ j)) Rat.le_refl) hA_nn)
    (r_mr (fmaEtaCoeff_le_succ r_u_nn j) r_e_nn))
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
  refine ⟨hj, hrNextL, fun Mr hGood i => ?_⟩
  have hRow := hInv.2.2 Mr hGood i
  have hbjF : f64IsFinite (betaWs.getD j 0#64) = true := hGood.2.1 ⟨j, hj⟩
  have hnegF : f64IsFinite (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) = true := by
    rw [f64IsFinite_fneg]; exact hbjF
  have hnegV : f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) =
      -f64ValRat (betaWs.getD j 0#64) := f64ValRat_neg _
  have hX := hXCol i
  have hEq := hAxpy i hnegF hX.1 hRow.1
  have hNotNan := (ffma_nearestOrOverflow hnegF hX.1 hRow.1).1
  have hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64))
      (unpackFloat .d (xjWs.getD i.val 0#64))
      (unpackFloat .d (rCur.getD i.val 0#64))) (rNext.getD i.val 0#64) := by
    unfold floatResultRel; rw [hNotNan]; exact hEq
  have hjLeP : j ≤ P.p := Nat.le_of_lt hj
  have hcLe : fmaEtaCoeff u64 j ≤ 2 * (P.p : Rat) :=
    r_tr (fmaEtaCoeff_u64_le_two_mul (Nat.le_trans hjLeP (nat_le_pow21_of_maxDim P.hp.2)))
      (r_ml (Rat.natCast_le_natCast.mpr hjLeP) (r_nle 0 2 rfl))
  let β : RVec P.p := fun k => f64ValRat (betaWs.getD k.val 0#64)
  let E0 := P.y i - rangeSum 0 j (fun k => P.X i k * β k)
  let A0 := (P.y i).abs + rangeSum 0 j (fun k => (P.X i k * β k).abs)
  have hA0_nn : 0 ≤ A0 :=
    r_an (rat_abs_nonneg (P.y i))
      (rangeSum_nonneg (p := P.p) (g0 := 0) (g1 := j)
        (f := fun k => (P.X i k * β k).abs) (fun _ _ _ => rat_abs_nonneg _))
  have hE0_abs : E0.abs ≤ A0 := by
    have h1 := rat_abs_add_le (P.y i) (-(rangeSum 0 j (fun k => P.X i k * β k)))
    rw [rat_abs_neg, ← Rat.sub_eq_add_neg] at h1
    exact r_tr h1 (r_al (rangeSum_abs_le j (fun k => P.X i k * β k)))
  have hProdEq : f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64) = -(P.X i ⟨j, hj⟩ * β ⟨j, hj⟩) := by
    rw [hnegV, hX.2, Rat.neg_mul, Rat.mul_comm]
  have hProdAbs : (f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64)).abs = (P.X i ⟨j, hj⟩ * β ⟨j, hj⟩).abs := by
    rw [hProdEq, rat_abs_neg]
  have hA1 : A0 + (f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64)).abs =
      (P.y i).abs + rangeSum 0 (j + 1) (fun k => (P.X i k * β k).abs) := by
    rw [hProdAbs, rangeSum_step (Nat.zero_le j) hj]; exact Rat.add_assoc _ _ _
  have hA1Le : A0 + (f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64)).abs ≤ Mr := by
    rw [hA1]
    exact r_tr (r_al (rangeSum_le_finSum_nonneg (j + 1) (f := fun k => (P.X i k * β k).abs)
      (fun _ => rat_abs_nonneg _))) (hGood.2.2.1 i)
  have hSt := fma_acc_step P.hp.2 hjLeP hcLe hnegF hX.1 hRow.1
    hA0_nn hE0_abs hRow.2 hA1Le hGood.2.2.2 hRel
  refine ⟨hSt.2.1, ?_⟩
  have hE1 : E0 + f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64) =
      P.y i - rangeSum 0 (j + 1) (fun k => P.X i k * β k) := by
    rw [hProdEq, rangeSum_step (Nat.zero_le j) hj]
    dsimp only [E0]; rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
  have hErr' := hSt.2.2.1; rw [hE1, hA1] at hErr'; exact hErr'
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
  have hp21 : P.p ≤ 2 ^ 21 := nat_le_pow21_of_maxDim P.hp.2
  have hm1 := r_ml (hMr i) (r_sub_nn (ratPow_one_add_u64_ge_one P.p))
  have hm2 := r_mr (ratPow_one_add_u64_sub_one_le hp21) hMrNN
  have hm3 := r_mr (fmaEtaCoeff_u64_le_two_mul hp21) r_e_nn
  exact r_tr hrErr (r_add_le (r_tr hm1 hm2) hm3)
private def RefrMem (probPtr betaPtr rPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (betaWs rCur : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 rPtr rCur ⋆ R
private def RefrTail (ps : BwenProbStruct) (pb : ProbBufs) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  array64 ps.pLamPos pb.lpWs ⋆ (array64 ps.pLamNeg pb.lnWs ⋆ (array64 ps.pRho pb.rhoWs ⋆
   (array64 ps.pLo pb.loWs ⋆ (array64 ps.pHi pb.hiWs ⋆
    ((if ps.nGroups = 0#64 then emp
      else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
           array (t := i32) ps.pGroupKind pb.gKindWs ⋆
           array64 ps.pGroupW pb.gWws) ⋆ R)))))
private theorem sep_refr_eq0 (A B C T D E R : Mem 64 → Prop) :
    ((A ⋆ (B ⋆ (C ⋆ T))) ⋆ D ⋆ E ⋆ R) = (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (T ⋆ R)))))) := by
  simp only [sep_assoc]; rw [sep_lc T D, sep_lc T E]
private theorem sep_refr_eq (A B C T1 T2 T3 T4 T5 T6 D E R : Mem 64 → Prop) :
    ((A ⋆ B ⋆ C ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ T6) ⋆ D ⋆ E ⋆ R) =
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (T1 ⋆ (T2 ⋆ (T3 ⋆ (T4 ⋆ (T5 ⋆ (T6 ⋆ R))))))))))) := by
  have hT : (A ⋆ B ⋆ C ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ T6) =
      (A ⋆ (B ⋆ (C ⋆ (T1 ⋆ (T2 ⋆ (T3 ⋆ (T4 ⋆ (T5 ⋆ T6)))))))) := by simp only [sep_assoc]
  rw [hT, sep_refr_eq0]
  simp only [sep_assoc]
private theorem sep_refr_axpy_eq (A X1 Xrest C D E Tail : Mem 64 → Prop) :
    (A ⋆ ((X1 ⋆ Xrest) ⋆ (C ⋆ (D ⋆ (E ⋆ Tail))))) =
    (E ⋆ X1 ⋆ (A ⋆ (Xrest ⋆ (C ⋆ (D ⋆ Tail))))) := by
  have h1 : (A ⋆ ((X1 ⋆ Xrest) ⋆ (C ⋆ (D ⋆ (E ⋆ Tail))))) =
      (E ⋆ (A ⋆ ((X1 ⋆ Xrest) ⋆ (C ⋆ (D ⋆ Tail))))) :=
    funext fun _ => propext ⟨sep_pull5, sep_put5⟩
  rw [h1, sep_assoc X1 Xrest, sep_lc A X1, ← sep_assoc E X1]
private theorem refrMem_eq (probPtr betaPtr rPtr : BitVec 64) (ps : BwenProbStruct)
    (pb : ProbBufs) (betaWs rCur : List (BitVec 64)) (R : Mem 64 → Prop) :
    RefrMem probPtr betaPtr rPtr ps pb betaWs rCur R =
      (array64 probPtr ps.toWords ⋆ (array64 ps.pX pb.xWs ⋆ (array64 ps.pY pb.yWs ⋆
        (array64 betaPtr betaWs ⋆ (array64 rPtr rCur ⋆ RefrTail ps pb R))))) := by
  unfold RefrMem ProbMem BwenProbMem RefrTail
  exact sep_refr_eq _ _ _ _ _ _ _ _ _ _ _ _
private theorem wp_refr_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr rPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rCur : List (BitVec 64)} {R : Mem 64 → Prop}
    (idx : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : RefrMem probPtr betaPtr rPtr ps pb betaWs rCur R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * idx))
    (hi : idx < ps.toWords.length) (hv : ps.toWords[idx]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m :=
  wp_ld_i64 (base := probPtr) (xs := ps.toWords) idx v
    (refrMem_eq probPtr betaPtr rPtr ps pb betaWs rCur R ▸ hm) ha hi hv hk
private theorem wp_refr_ld_y {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr rPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rCur : List (BitVec 64)} {R : Mem 64 → Prop} (idx : Nat)
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : RefrMem probPtr betaPtr rPtr ps pb betaWs rCur R m)
    (ha : a.val = ps.pY + BitVec.ofNat 64 (8 * idx)) (hi : idx < pb.yWs.length)
    (hk : wp Γ Q X (k (pb.yWs.getD idx 0#64)) m) :
    wp Γ Q X (.load f64 a k) m :=
  wp_ld_f64 (base := ps.pY) (xs := pb.yWs) idx
    (sep_pull3 (refrMem_eq probPtr betaPtr rPtr ps pb betaWs rCur R ▸ hm)) ha hi hk
private theorem wp_refr_st_r {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr rPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rCur : List (BitVec 64)} {R : Mem 64 → Prop} (idx : Nat)
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : RefrMem probPtr betaPtr rPtr ps pb betaWs rCur R m)
    (ha : a.val = rPtr + BitVec.ofNat 64 (8 * idx)) (hi : idx < rCur.length)
    (hk : ∀ m', RefrMem probPtr betaPtr rPtr ps pb betaWs (rCur.set idx v.val) R m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let h := store_array64_f64 v.val hi
    (sep_pull5 (refrMem_eq probPtr betaPtr rPtr ps pb betaWs rCur R ▸ hm))
  ⟨ha ▸ h.1, hk _ ((refrMem_eq probPtr betaPtr rPtr ps pb betaWs _ R).symm ▸
    sep_put5 (ha ▸ h.2))⟩
private theorem wp_refr_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr rPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rCur : List (BitVec 64)} {R : Mem 64 → Prop} (idx : Nat)
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : RefrMem probPtr betaPtr rPtr ps pb betaWs rCur R m)
    (ha : a.val = betaPtr + BitVec.ofNat 64 (8 * idx)) (hi : idx < betaWs.length)
    (hk : wp Γ Q X (k (betaWs.getD idx 0#64)) m) :
    wp Γ Q X (.load f64 a k) m :=
  wp_ld_f64 (base := betaPtr) (xs := betaWs) idx
    (sep_pull4 (refrMem_eq probPtr betaPtr rPtr ps pb betaWs rCur R ▸ hm)) ha hi hk
private theorem valProb_xy {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) :
    ps.n.toNat = P.n ∧ ps.p.toNat = P.p ∧
    pb.xWs.length = P.n * P.p ∧ pb.yWs.length = P.n ∧
    (∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧
      f64ValRat (pb.xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j) ∧
    (∀ i : Fin P.n,
      f64IsFinite (pb.yWs.getD i.val 0#64) = true ∧
      f64ValRat (pb.yWs.getD i.val 0#64) = P.y i) :=
  let h11 := hVal.2.2.2.2.2.2.2.2.2.2.2
  let h19 := h11.2.2.2.2.2.2.2.2
  ⟨hVal.1, hVal.2.1, h11.1, h11.2.1, h19.1, h19.2.1⟩
private theorem wp_refr_copy_step {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr rPtr i : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rCur : List (BitVec 64)} {R : Mem 64 → Prop} {cont : Expr Val Cont rs}
    (hm : RefrMem probPtr betaPtr rPtr ps pb betaWs rCur R m)
    (hy : i.toNat < pb.yWs.length) (hr : i.toNat < rCur.length)
    (hk : ∀ m', RefrMem probPtr betaPtr rPtr ps pb betaWs
      (rCur.set i.toNat (pb.yWs.getD i.toNat 0#64)) R m' → wp Γ Q X cont m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var i, .imm 8#64, ())) fun pr1 =>
      .let_ (Op.mk (.add i64) (.var rPtr, .var pr1.1, ())) fun pr2 =>
      .let_ (Op.mk (.add i64) (.var probPtr, .imm 32#64, ())) fun pp =>
      .load i64 (.var pp.1) fun yPtr =>
      .let_ (Op.mk (.mul i64) (.var i, .imm 8#64, ())) fun py1 =>
      .let_ (Op.mk (.add i64) (.var yPtr, .var py1.1, ())) fun py2 =>
      .load f64 (.var py2.1) fun vy =>
      .store (t := f64) (.var vy) (.var pr2.1) cont) m :=
  head_wp_mul rfl rfl (head_wp_add rfl rfl (head_wp_add rfl rfl
    (wp_refr_ld_prob 4 ps.pY hm rfl (list_lt 13 rfl (by decide)) rfl
      (head_wp_mul rfl rfl (head_wp_add rfl rfl
        (wp_refr_ld_y i.toNat hm (bv64_addr_idx ps.pY i) hy
          (wp_refr_st_r i.toNat hm (bv64_addr_idx rPtr i) hr hk)))))))
private theorem wp_refr_ld_beta_idx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr rPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rCur : List (BitVec 64)} {R : Mem 64 → Prop} {k : Val f64 → Expr Val Cont rs}
    (hm : RefrMem probPtr betaPtr rPtr ps pb betaWs rCur R m) (hj : j.toNat < betaWs.length)
    (hk : wp Γ Q X (k (betaWs.getD j.toNat 0#64)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var j, .imm 8#64, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var betaPtr, .var p1.1, ())) fun p2 =>
      .load f64 (.var p2.1) k) m :=
  head_wp_mul rfl rfl (head_wp_add rfl rfl
    (wp_refr_ld_beta j.toNat hm (bv64_addr_idx betaPtr j) hj hk))
private theorem refr_axpy_col_wp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    {probPtr betaPtr rPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {P : UnifiedProb} {betaWs r2 : List (BitVec 64)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {args : Tup (Arg Val) [i64, i64, f64, i64]}
    {k : Tup Val [] → Expr Val Cont rs}
    (hargs : vals args = (rPtr, ps.pX + (j * ps.n) * 8#64,
      betaWs.getD j.toNat 0#64 ^^^ 0x8000000000000000#64, ps.n, ()))
    (hPn : ps.n.toNat = P.n) (hXLen : pb.xWs.length = P.n * P.p)
    (hXVal : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧
      f64ValRat (pb.xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j)
    (hjLt : j.toNat < P.p)
    (hRow2 : refreshRowInv P betaWs j.toNat r2)
    (hm2 : RefrMem probPtr betaPtr rPtr ps pb betaWs r2 R m2)
    (hk : ∀ (rNext : List (BitVec 64)) (mNext : Mem 64),
      refreshRowInv P betaWs (j.toNat + 1) rNext →
      RefrMem probPtr betaPtr rPtr ps pb betaWs rNext R mNext →
      wp Γ Q X (k ()) mNext) :
    wp Γ Q X (Expr.call "bwen_vsolv_axpy" args k) m2 := by
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hr2L : r2.length = P.n := hRow2.2.1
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
  have hmU := refrMem_eq probPtr betaPtr rPtr ps pb betaWs r2 R ▸ hm2
  rw [array64_slice_out ps.pX pb.xWs xjOff P.n hxjBound, hxjAddr, sep_refr_axpy_eq] at hmU
  have hxjCol : ∀ i : Fin P.n,
      f64IsFinite (xjWs.getD i.val 0#64) = true ∧
      f64ValRat (xjWs.getD i.val 0#64) = P.X i ⟨j.toNat, hjLt⟩ := fun i => by
    have hiX : xjOff + i.val < pb.xWs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt xjOff) hxjBound
    have hget : xjWs.getD i.val 0#64 = pb.xWs.getD (xjOff + i.val) 0#64 := by
      rw [getD_eq_getElem _ _ _ (hxjWsL.symm ▸ i.isLt)]
      dsimp only [xjWs]; rw [List.getElem_take, List.getElem_drop]
      exact getElem_eq_getD pb.xWs 0#64 hiX rfl
    rw [hget]; exact hXVal i ⟨j.toNat, hjLt⟩
  refine head_wp_call hargs (hAxpy _ m2 _ X ⟨r2, xjWs, _, hmU,
    hr2L.trans hPn.symm, hxjWsL.trans hPn.symm,
    hPn.symm ▸ Nat.lt_of_le_of_lt hPnMax (by decide),
    fun rNext mNext hrNextL hmNext hFmaEq => ?_⟩)
  have hRowNext : refreshRowInv P betaWs (j.toNat + 1) rNext :=
    refreshRowInv_step_axpy hjLt hRow2 (hrNextL.trans hPn) hxjCol
      fun i hS hSrc hDst => hFmaEq ⟨i.val, hPn.symm ▸ i.isLt⟩ hS hSrc hDst
  refine hk rNext mNext hRowNext ((refrMem_eq probPtr betaPtr rPtr ps pb betaWs rNext R).symm ▸ ?_)
  rw [array64_slice_out ps.pX pb.xWs xjOff P.n hxjBound, hxjAddr, sep_refr_axpy_eq]
  exact hmNext
private theorem wp_refr_axpy_branch {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    {probPtr betaPtr rPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {P : UnifiedProb} {betaWs r2 : List (BitVec 64)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {J : Cont []}
    (hPn : ps.n.toNat = P.n) (hXLen : pb.xWs.length = P.n * P.p)
    (hXVal : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧
      f64ValRat (pb.xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j)
    (hjLt : j.toNat < P.p) (hRow2 : refreshRowInv P betaWs j.toNat r2)
    (hm2 : RefrMem probPtr betaPtr rPtr ps pb betaWs r2 R m2)
    (hk : ∀ (rNext : List (BitVec 64)) (mNext : Mem 64),
      refreshRowInv P betaWs (j.toNat + 1) rNext →
      RefrMem probPtr betaPtr rPtr ps pb betaWs rNext R mNext → J () mNext) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var probPtr, .imm 24#64, ())) fun p0 =>
      .load i64 (.var p0.1) fun pX =>
      .let_ (Op.mk (.mul i64) (.var j, .var ps.n, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 8#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var pX, .var p2.1, ())) fun p3 =>
      .let_ (Op.mk (.fneg f64) (.var (betaWs.getD j.toNat 0#64), ())) fun p4 =>
      .call (as := [i64, i64, f64, i64]) (bs := []) "bwen_vsolv_axpy"
        (.var rPtr, .var p3.1, .var p4.1, .var ps.n, ()) fun _ => .jump J ()) m2 :=
  head_wp_add rfl rfl (wp_refr_ld_prob 3 ps.pX hm2 rfl (list_lt 13 rfl (by decide)) rfl
    (head_wp_mul rfl rfl (head_wp_mul rfl rfl (head_wp_add rfl rfl (head_wp_fneg_d rfl
      (refr_axpy_col_wp hAxpy rfl hPn hXLen hXVal hjLt hRow2 hm2 hk))))))
private def RefrCopyInv (probPtr betaPtr rPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (P : UnifiedProb) (betaWs : List (BitVec 64)) (R : Mem 64 → Prop)
    (i : BitVec 64) (m : Mem 64) : Prop :=
  i.toNat ≤ P.n ∧
  ∃ rCur : List (BitVec 64), rCur.length = P.n ∧
    (∀ idx : Fin P.n, idx.val < i.toNat → rCur.getD idx.val 0#64 = pb.yWs.getD idx.val 0#64) ∧
    RefrMem probPtr betaPtr rPtr ps pb betaWs rCur R m
private def RefrRowMem (probPtr betaPtr rPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (P : UnifiedProb) (betaWs : List (BitVec 64)) (R : Mem 64 → Prop)
    (j : Nat) (m : Mem 64) : Prop :=
  ∃ rCur : List (BitVec 64),
    refreshRowInv P betaWs j rCur ∧ RefrMem probPtr betaPtr rPtr ps pb betaWs rCur R m
private theorem refr_copy_set_inv {rCur yWs : List (BitVec 64)} {n : Nat} {i : BitVec 64}
    (hrL : rCur.length = n) (hiLt : i.toNat < n) (hi1 : (i + 1#64).toNat = i.toNat + 1)
    (hCopied : ∀ idx : Fin n, idx.val < i.toNat → rCur.getD idx.val 0#64 = yWs.getD idx.val 0#64) :
    ∀ idx : Fin n, idx.val < (i + 1#64).toNat →
      (rCur.set i.toNat (yWs.getD i.toNat 0#64)).getD idx.val 0#64 = yWs.getD idx.val 0#64 := by
  intro idx hidx; rw [hi1] at hidx
  by_cases hik : idx.val = i.toNat
  · rw [hik, getD_set_self rCur i.toNat _ 0#64 (hrL.symm ▸ hiLt)]
  · rw [getD_set_ne rCur i.toNat idx.val _ 0#64 hik]
    exact hCopied idx (lt_of_lt_succ_ne hidx hik)
private theorem refr_loop2_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    {probPtr betaPtr rPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p) (hXLen : pb.xWs.length = P.n * P.p)
    (hbetaL : betaWs.length = P.p)
    (hXVal : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧
      f64ValRat (pb.xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j)
    (hInit : RefrRowMem probPtr betaPtr rPtr ps pb P betaWs R 0 m1)
    (hQ : ∀ (r2 : List (BitVec 64)) (m2 : Mem 64),
      refreshRowInv P betaWs P.p r2 →
      RefrMem probPtr betaPtr rPtr ps pb betaWs r2 R m2 → Q () m2) :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => Blocks.cons (fun t =>
      eUltJnz (.var t.1) (.var ps.p)
        (eLdF64 betaPtr t.1 fun bj =>
          .group (sig := [[]])
            (fun _ => Blocks.cons (fun _ =>
              .let_ (Op.mk (.add i64) (.var t.1, .imm 1#64, ())) fun pj =>
                .jump Js.1 (.var pj.1, ()))
              Blocks.nil)
            (fun J =>
              .let_ (Op.mk (.fcmp .ne f64 .bool rfl) (.var bj, .imm 0#64, ())) fun pc =>
              .jnz (.var pc.1)
                (.let_ (Op.mk (.add i64) (.var probPtr, .imm 24#64, ())) fun p0 =>
                 .load i64 (.var p0.1) fun pX =>
                 .let_ (Op.mk (.mul i64) (.var t.1, .var ps.n, ())) fun p1 =>
                 .let_ (Op.mk (.mul i64) (.var p1.1, .imm 8#64, ())) fun p2 =>
                 .let_ (Op.mk (.add i64) (.var pX, .var p2.1, ())) fun p3 =>
                 .let_ (Op.mk (.fneg f64) (.var bj, ())) fun p4 =>
                 .call (as := [i64, i64, f64, i64]) (bs := []) "bwen_vsolv_axpy"
                   (.var rPtr, .var p3.1, .var p4.1, .var ps.n, ()) fun _ => .jump J.1 ())
                (.jump J.1 ())))
        (.ret ())) Blocks.nil) (fun Js => .jump Js.1 (.imm 0#64, ()))) m1 := by
  have hPpLt64 : P.p < 2 ^ 64 := Nat.lt_of_le_of_lt P.hp.2 (by decide)
  refine wp_loop_inv_mu (ts := [i64])
    (fun t m2 => RefrRowMem probPtr betaPtr rPtr ps pb P betaWs R t.1.toNat m2)
    (fun t => P.p - t.1.toNat) (fun J2 hJ2 => hJ2 (0#64, ()) m1 hInit)
    (fun J2 t m2 hinv2 ih2 => ?_)
  let j := t.1
  rcases hinv2 with ⟨r2, hr2⟩
  refine wp_ult_jnz (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hjLt : j.toNat < P.p := hPp ▸ hjLtB
    refine wp_refr_ld_beta_idx hr2.2 (hbetaL.symm ▸ hjLt) ?_
    refine wp_join0 (RefrRowMem probPtr betaPtr rPtr ps pb P betaWs R (j.toNat + 1))
      (fun _ mNext hNext => ?_) (fun J hJ => ?_)
    · rcases hNext with ⟨rNext, hrN⟩
      have hS := bv64_measure_sub1 hjLt hPpLt64
      exact head_wp_add rfl rfl (ih2 (j + 1#64, ()) mNext hS.2.2 ⟨rNext, hS.1.symm ▸ hrN.1, hrN.2⟩)
    · refine head_wp_fcmp_d rfl rfl (wp_jnz_split (fun _ => ?_) (fun hZeroB => ?_))
      · exact wp_refr_axpy_branch hAxpy hPn hXLen hXVal hjLt hr2.1 hr2.2
          fun rNext mNext hRowNext hmNext => hJ mNext ⟨rNext, hRowNext, hmNext⟩
      · exact hJ m2 ⟨r2, refreshRowInv_step_zero hjLt hr2.1 hZeroB, hr2.2⟩
  · have hjEq : j.toNat = P.p := Nat.le_antisymm hr2.1.1 (hPp ▸ hjGeB)
    exact hQ r2 m2 (hjEq ▸ hr2.1) hr2.2

/-- `bwen_vsolv_refresh_residual` satisfies `bwenVsolvRefreshResidualSpec`. -/
public theorem bwen_vsolv_refresh_residual_wp (Γ : Env)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec) :
    ∀ xs m Q X, bwenVsolvRefreshResidualSpec xs m Q X →
      Func.wp Γ bwen_vsolv_refresh_residual_body xs m Q X := by
  intro xs mem Q X hSpec
  rcases xs with ⟨probPtr, betaPtr, rPtr, ⟨⟩⟩
  rcases hSpec with ⟨ps, pb, P, betaWs, rWs, R, hS⟩
  have hm0 : RefrMem probPtr betaPtr rPtr ps pb betaWs rWs R mem := hS.1
  have hXY := valProb_xy hS.2.1
  have hPn := hXY.1; have hPp := hXY.2.1; have hXLen := hXY.2.2.1; have hYLen := hXY.2.2.2.1
  have hXVal := hXY.2.2.2.2.1; have hYVal := hXY.2.2.2.2.2
  have hbetaL := hS.2.2.1; have hrL := hS.2.2.2.1; have hQ := hS.2.2.2.2
  have hPnLt64 : P.n < 2 ^ 64 := Nat.lt_of_le_of_lt P.hn.2 (by decide)
  clear hS hXY
  dsimp only [Func.wp, bwen_vsolv_refresh_residual_body]
  refine wp_refr_ld_prob 0 ps.n hm0 (BitVec.add_zero probPtr).symm
    (list_lt 13 rfl (by decide)) rfl
    (head_wp_add rfl rfl (wp_refr_ld_prob 1 ps.p hm0 rfl (list_lt 13 rfl (by decide)) rfl ?_))
  refine wp_loop_inv_mu (ts := [i64])
    (fun t m1 => RefrCopyInv probPtr betaPtr rPtr ps pb P betaWs R t.1 m1)
    (fun t => P.n - t.1.toNat)
    (fun J1 hJ1 => hJ1 (0#64, ()) mem
      ⟨Nat.zero_le _, rWs, hrL, fun _ h => absurd h (Nat.not_lt_zero _), hm0⟩)
    (fun J1 t m1 hinv1 ih1 => ?_)
  let i := t.1
  rcases hinv1.2 with ⟨rCur, hr⟩
  refine wp_ult_jnz (fun hiLtB => ?_) (fun hiGeB => ?_)
  · have hiLt : i.toNat < P.n := hPn ▸ hiLtB
    have hS := bv64_measure_sub1 hiLt hPnLt64
    exact wp_refr_copy_step hr.2.2 (hYLen.symm ▸ hiLt) (hr.1.symm ▸ hiLt) fun m1' hm1' =>
      head_wp_add rfl rfl (ih1 (i + 1#64, ()) m1' hS.2.2
        ⟨hS.2.1, rCur.set i.toNat (pb.yWs.getD i.toNat 0#64), (List.length_set).trans hr.1,
         refr_copy_set_inv hr.1 hiLt hS.1 hr.2.1, hm1'⟩)
  · have hiEq : i.toNat = P.n := Nat.le_antisymm hinv1.1 (hPn ▸ hiGeB)
    exact refr_loop2_wp hAxpy hPn hPp hXLen hbetaL hXVal
      ⟨rCur, refreshRowInv_init hr.1 hYVal (fun idx => hr.2.1 idx (hiEq.symm ▸ idx.isLt)), hr.2.2⟩
      fun r2 m2 hRow2 hm2 => hQ r2 m2 hRow2.2.1 hm2 (refreshRowInv_finish hRow2)

#assert_std3 bwen_vsolv_dot_wp
#assert_std3 bwen_vsolv_axpy_wp
#assert_std3 bwen_vsolv_refresh_residual_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlasKernels
