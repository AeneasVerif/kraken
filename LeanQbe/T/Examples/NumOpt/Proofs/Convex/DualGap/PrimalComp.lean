/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalRegComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalFitComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.PrimalComp`: Completeness WP Proof for `bwen_primal_upper` (`<= std3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalRegComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalFitComp
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp.Kit (bv64_addr_idx8
  decodeHiBound_some_fin decodeLoBound_some_fin wp_ld)

/-! ## 1. Compact Sub-AST Slices & O(1) Separation-Logic / Arithmetic Combinators -/

private c0_subexpr_slice! puBoxInitSlice from bwen_primal_upper_body at []
  cut [kRes at [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]]

private c0_subexpr_slice! puBoxSlice from puBoxInitSlice at []
  cut [kInit at [to_group, body 0, to_jnz, jnzF]]

private c0_subexpr! puInitSlice from puBoxInitSlice at
  [to_group, body 0, to_jnz, jnzF]

private c0_subexpr_slice! puResSlice from puResSub at []
  cut [kFit at [to_group, body 0, to_jnz, jnzF],
       kTail at [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
         to_group, body 0],
       kT1 at [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
         to_group, entry, to_jnz, jnzT],
       kT2 at [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
         to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT],
       kT3 at [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
         to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]]

private c0_subexpr! puColTailSub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT, to_group, body 0]

private c0_subexpr_slice! puColTier1L1Slice from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT]
  cut [kL2 at [to_group, body 0, to_jnz, jnzF]]

private c0_subexpr! puColTier1L2Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_group, body 0, to_jnz, jnzF]

private c0_subexpr_slice! puColTier2L1Slice from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]
  cut [kL2 at [to_group, body 0, to_jnz, jnzF]]

private c0_subexpr! puColTier2L2Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT,
   to_group, body 0, to_jnz, jnzF]

private c0_subexpr! puColTier3Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private c0_subexpr_slice! puColTier3HeadSlice from puColTier3Sub at []
  cut [kR at [to_group, body 0, to_jnz, jnzT, to_load 5]]

private c0_subexpr_slice! puColTier3RSlice from puColTier3Sub at
  [to_group, body 0, to_jnz, jnzT, to_load 5]
  cut [kA at [to_load 5]]

private c0_subexpr! puColTier3ASub from puColTier3Sub at
  [to_group, body 0, to_jnz, jnzT, to_load 9]

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨ht, he⟩

private theorem wp_jnz_ult {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : a.toNat < b.toNat → wp Γ Q X t m) (he : b.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.jnz (Arg.var (a.ult b)) t e) m :=
  ⟨fun h => ht (by rw [BitVec.ult_eq_decide] at h; exact of_decide_eq_true h),
   fun h => he (by rw [BitVec.ult_eq_decide] at h; exact Nat.le_of_not_lt (of_decide_eq_false h))⟩

private theorem sep_lc (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem sep4_to1 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ R)) m := by
  simpa only [sep_assoc] using h

private theorem sep4_to2 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ R)) m := by
  simp only [sep_assoc] at h ⊢; rw [sep_lc A B] at h; exact h

private theorem sep4_from2 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := by
  simp only [sep_assoc] at h ⊢; rw [sep_lc B A] at h; exact h

private theorem sep4_to3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ R)) m := by
  simp only [sep_assoc] at h ⊢; rw [sep_lc B C, sep_lc A C] at h; exact h

private theorem sep4_from3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := by
  simp only [sep_assoc] at h ⊢; rw [sep_lc C A, sep_lc C B] at h; exact h

private theorem sep4_to4 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ (D ⋆ E)) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ E)) m := by
  simp only [sep_assoc] at h ⊢; rw [sep_lc C D, sep_lc B D, sep_lc A D] at h; exact h

private theorem sep6_to1 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ R)) m := by
  simpa only [sep_assoc] using h

private theorem sep6_to3 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ R)) m := by
  simp only [sep_assoc] at h ⊢; rw [sep_lc B C, sep_lc A C] at h; exact h

private theorem puRes_slice_enter {A B C D E H F G : Mem 64 → Prop} {m : Mem 64}
    (hEq : B = (G ⋆ F)) (hm : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ H) m) :
    (G ⋆ D ⋆ E ⋆ (A ⋆ F ⋆ C ⋆ H)) m := by
  rw [hEq] at hm; simp only [sep_assoc] at hm ⊢
  rw [sep_lc A G, sep_lc C D, sep_lc F D, sep_lc A D, sep_lc C E, sep_lc F E, sep_lc A E] at hm
  exact hm

private theorem puRes_slice_exit {A B C D E H F G : Mem 64 → Prop} {m : Mem 64}
    (hEq : B = (G ⋆ F)) (hm : (G ⋆ D ⋆ E ⋆ (A ⋆ F ⋆ C ⋆ H)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ H) m := by
  rw [hEq]; simp only [sep_assoc] at hm ⊢
  rw [sep_lc E A, sep_lc D A, sep_lc G A, sep_lc E F, sep_lc D F, sep_lc E C, sep_lc D C] at hm
  exact hm

private theorem nat_sub_succ_lt {a n : Nat} (h : a < n) : n - (a + 1) < n - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem nat_sub_step_lt {a s n : Nat} (hs : 0 < s) (h : a < n) : n - (a + s) < n - a :=
  Nat.sub_lt_sub_left h (Nat.lt_add_of_pos_right hs)

private theorem nat_mul_step_le {k n s : Nat} (hk : k % s = 0) (hlt : k < n - n % s) :
    k + s ≤ n - n % s := by
  have hkE : s * (k / s) = k := by
    have h := Nat.div_add_mod k s; rwa [hk, Nat.add_zero] at h
  have hnE : s * (n / s) = n - n % s :=
    (Nat.sub_eq_of_eq_add (Nat.div_add_mod n s).symm).symm
  have hdiv : k / s < n / s := by
    refine Nat.lt_of_not_ge fun hge => Nat.not_lt.mpr ?_ hlt
    exact hkE ▸ hnE ▸ Nat.mul_le_mul_left s hge
  have h := Nat.mul_le_mul_left s hdiv
  rwa [Nat.mul_succ, hkE, hnE] at h

private theorem nat_add_mod_zero {k s : Nat} (h : k % s = 0) : (k + s) % s = 0 := by
  rw [Nat.add_mod, h, Nat.mod_self, Nat.add_zero, Nat.zero_mod]

private theorem nat_mod_sub_le_half {n s : Nat} : n - n % (2 * s) ≤ n - n % s := by
  have h1 : n - n % (2 * s) = 2 * s * (n / (2 * s)) :=
    Nat.sub_eq_of_eq_add (Nat.div_add_mod n (2 * s)).symm
  have h2 : n - n % s = s * (n / s) :=
    Nat.sub_eq_of_eq_add (Nat.div_add_mod n s).symm
  rw [h1, h2, Nat.mul_comm 2 s, Nat.mul_assoc]
  exact Nat.mul_le_mul_left s (by
    rw [← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le (n / s) 2)

private theorem nat_mod_of_mul2 {k s : Nat} (h : k % (2 * s) = 0) : k % s = 0 := by
  have hkE : 2 * s * (k / (2 * s)) = k := by
    have h1 := Nat.div_add_mod k (2 * s); rwa [h, Nat.add_zero] at h1
  rw [← hkE, Nat.mul_comm 2 s, Nat.mul_assoc]; exact Nat.mul_mod_right s _

private theorem nat_lt3_0 {k n : Nat} (h : k + 3 < n) : k < n :=
  Nat.lt_of_le_of_lt (Nat.le_add_right k 3) h

private theorem nat_lt3_1 {k n : Nat} (h : k + 3 < n) : k + 1 < n :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) k) h

private theorem nat_lt3_2 {k n : Nat} (h : k + 3 < n) : k + 2 < n :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) k) h

private theorem nat_dim_lt_pow64 {n : Nat} (h : n ≤ bwenMaxDim) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem bv64_add_small {k : BitVec 64} {s n : Nat} (h : k.toNat + s ≤ n) (hn : n < 2 ^ 64) :
    (k + BitVec.ofNat 64 s).toNat = k.toNat + s := by
  have hs64 : s < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left s k.toNat) h) hn
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs64,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h hn)]

private theorem bv64_add1_max {j : BitVec 64} {n : Nat} (hj : j.toNat < n) (hn : n ≤ bwenMaxDim) :
    (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt hj (nat_dim_lt_pow64 hn))

private theorem lane_splatV4 (x : BitVec 64) (l : Fin 4) :
    lane 2 (((x, x), (x, x)) : Val (Ty.vec 2 f64)) l.val = x := by
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | k + 4, hl => exact absurd hl (Nat.not_lt.mpr (Nat.le_add_left 4 k))

private theorem lane_splatV8 (x : BitVec 64) (l : Fin 8) :
    lane 3 ((((x, x), (x, x)), ((x, x), (x, x))) : Val (Ty.vec 3 f64)) l.val = x := by
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | k + 8, hl => exact absurd hl (Nat.not_lt.mpr (Nat.le_add_left 8 k))

private theorem array64_replace_slice {a : BitVec 64} {xs ys : List (BitVec 64)} {off len : Nat}
    (hfit : off + len ≤ xs.length) (hylen : ys.length = len) :
    array64 a (xs.take off ++ ys ++ xs.drop (off + len)) =
      (array64 (a + BitVec.ofNat 64 (8 * off)) ys ⋆
        (array64 a (xs.take off) ⋆
          array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len)))) := by
  have h1 : (xs.take off).length = off :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right off len) hfit)
  rw [array64_append, array64_append, h1, List.length_append, h1, hylen,
    sep_assoc, sep_lc (array64 a (xs.take off))]

private theorem a8o (a i : BitVec 64) (k : Nat) :
    a + i * 8#64 + BitVec.ofNat 64 (8 * k) = a + BitVec.ofNat 64 (8 * (i.toNat + k)) := by
  rw [bv64_addr_idx8 a i, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

private theorem a8a (a i : BitVec 64) (k : Nat) (h : i.toNat + k < 2 ^ 64) :
    a + (i + BitVec.ofNat 64 k) * 8#64 = a + BitVec.ofNat 64 (8 * (i.toNat + k)) :=
  addr_mul8 a (i + BitVec.ofNat 64 k) (i.toNat + k) (bv64_add_small (Nat.le_refl _) h)

private theorem ldV {d : Nat} (a : BitVec 64) (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : p = a + BitVec.ofNat 64 (8 * off))
    (h : (array64 a xs ⋆ R) m) (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64) :
    loadVal m (Ty.vec d f64) p = some (vecF64OfList d ((xs.drop off).take (2 ^ d))) := by
  rw [hp]; rw [array64_slice_out a xs off (2 ^ d) hi, sep_assoc] at h
  have hlen : ((xs.drop off).take (2 ^ d)).length = 2 ^ d := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hi)]
  exact loadVal_vecF64_of_array64 h hlen hw

private theorem stV {Γ : Env} {rs : List Ty} {d : Nat} {Q : Post rs} {X : XPost} (a : BitVec 64)
    (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} (v : Val (Ty.vec d f64))
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (array64 a xs ⋆ R) m)
    (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hk : ∀ m', (array64 a (xs.take off ++ vecF64ToList d v ++ xs.drop (off + 2 ^ d)) ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := Ty.vec d f64) (Arg.var v) (Arg.var p) cont) m := by
  rw [array64_slice_out a xs off (2 ^ d) hi, sep_assoc] at h
  have hlen : ((xs.drop off).take (2 ^ d)).length = 2 ^ d := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hi)]
  refine ⟨hp ▸ storeOk_vecF64_of_array64 h hlen hw, hk _ ?_⟩
  dsimp only [Arg.val]; rw [hp, array64_replace_slice hi (vecF64ToList_length d v), sep_assoc]
  exact storeMem_vecF64_array64 h hlen hw v

private theorem ldF (a : BitVec 64) (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : p = a + BitVec.ofNat 64 (8 * off))
    (h : (array64 a xs ⋆ R) m) (hi : off < xs.length) : loadVal m f64 p = some xs[off] := by
  rw [hp]; rw [array64_focus a xs hi, sep_assoc] at h; exact loadVal_cell (t := f64) (by decide) h

private theorem stF {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (a : BitVec 64) (off : Nat)
    {p : BitVec 64} {xs : List (BitVec 64)} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont rs} (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (array64 a xs ⋆ R) m)
    (hi : off < xs.length)
    (hk : ∀ m', (array64 a (xs.set off v) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) (Arg.var v) (Arg.var p) cont) m := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨hp ▸ h1, hk _ (by dsimp only [Arg.val]; rw [hp, array64_set a xs hi, sep_assoc]; exact h2)⟩

private theorem ldV_0 {d : Nat} (a : BitVec 64) (off : Nat) {p : BitVec 64}
    {xs : List (BitVec 64)} {B C R : Mem 64 → Prop} {m : Mem 64}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (array64 a xs ⋆ B ⋆ C ⋆ R) m)
    (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64) :
    loadVal m (Ty.vec d f64) p = some (vecF64OfList d ((xs.drop off).take (2 ^ d))) :=
  ldV a off hp (sep4_to1 h) hi hw

private theorem ldV_1 {d : Nat} (a : BitVec 64) (off : Nat) {p : BitVec 64}
    {xs : List (BitVec 64)} {A C R : Mem 64 → Prop} {m : Mem 64}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ array64 a xs ⋆ C ⋆ R) m)
    (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64) :
    loadVal m (Ty.vec d f64) p = some (vecF64OfList d ((xs.drop off).take (2 ^ d))) :=
  ldV a off hp (sep4_to2 h) hi hw

private theorem ldV_2 {d : Nat} (a : BitVec 64) (off : Nat) {p : BitVec 64}
    {xs : List (BitVec 64)} {A B R : Mem 64 → Prop} {m : Mem 64}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ B ⋆ array64 a xs ⋆ R) m)
    (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64) :
    loadVal m (Ty.vec d f64) p = some (vecF64OfList d ((xs.drop off).take (2 ^ d))) :=
  ldV a off hp (sep4_to3 h) hi hw

private theorem stV_1 {Γ : Env} {rs : List Ty} {d : Nat} {Q : Post rs} {X : XPost}
    (a : BitVec 64) (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)}
    (v : Val (Ty.vec d f64)) {A C R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ array64 a xs ⋆ C ⋆ R) m)
    (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hk : ∀ m', (A ⋆ array64 a (xs.take off ++ vecF64ToList d v ++ xs.drop (off + 2 ^ d)) ⋆
      C ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := Ty.vec d f64) (Arg.var v) (Arg.var p) cont) m :=
  stV a off v hp (sep4_to2 h) hi hw fun m' hm' => hk m' (sep4_from2 hm')

private theorem stV_2 {Γ : Env} {rs : List Ty} {d : Nat} {Q : Post rs} {X : XPost}
    (a : BitVec 64) (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)}
    (v : Val (Ty.vec d f64)) {A B R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ B ⋆ array64 a xs ⋆ R) m)
    (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hk : ∀ m',
      (A ⋆ B ⋆ array64 a (xs.take off ++ vecF64ToList d v ++ xs.drop (off + 2 ^ d)) ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := Ty.vec d f64) (Arg.var v) (Arg.var p) cont) m :=
  stV a off v hp (sep4_to3 h) hi hw fun m' hm' => hk m' (sep4_from3 hm')

private theorem ldF_0 (a : BitVec 64) (off : Nat) {p : BitVec 64}
    {xs : List (BitVec 64)} {B C R : Mem 64 → Prop} {m : Mem 64}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (array64 a xs ⋆ B ⋆ C ⋆ R) m)
    (hi : off < xs.length) : loadVal m f64 p = some xs[off] :=
  ldF a off hp (sep4_to1 h) hi

private theorem ldF_1 (a : BitVec 64) (off : Nat) {p : BitVec 64}
    {xs : List (BitVec 64)} {A C R : Mem 64 → Prop} {m : Mem 64}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ array64 a xs ⋆ C ⋆ R) m)
    (hi : off < xs.length) : loadVal m f64 p = some xs[off] :=
  ldF a off hp (sep4_to2 h) hi

private theorem ldF_2 (a : BitVec 64) (off : Nat) {p : BitVec 64}
    {xs : List (BitVec 64)} {A B R : Mem 64 → Prop} {m : Mem 64}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ B ⋆ array64 a xs ⋆ R) m)
    (hi : off < xs.length) : loadVal m f64 p = some xs[off] :=
  ldF a off hp (sep4_to3 h) hi

private theorem stF_1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (a : BitVec 64) (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} (v : BitVec 64)
    {A C R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ array64 a xs ⋆ C ⋆ R) m)
    (hi : off < xs.length)
    (hk : ∀ m', (A ⋆ array64 a (xs.set off v) ⋆ C ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) (Arg.var v) (Arg.var p) cont) m :=
  stF a off v hp (sep4_to2 h) hi fun m' hm' => hk m' (sep4_from2 hm')

private theorem stF_2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (a : BitVec 64) (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} (v : BitVec 64)
    {A B R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ B ⋆ array64 a xs ⋆ R) m)
    (hi : off < xs.length)
    (hk : ∀ m', (A ⋆ B ⋆ array64 a (xs.set off v) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) (Arg.var v) (Arg.var p) cont) m :=
  stF a off v hp (sep4_to3 h) hi fun m' hm' => hk m' (sep4_from3 hm')

private abbrev PuProbHdr (probPtr : BitVec 64) (ps : BwenProbStruct) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW]

private abbrev PuInitRest (betaPtr outPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (betaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
       array64 ps.pGroupW pb.gWws) ⋆
    array64 betaPtr betaWs ⋆
    array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
      out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R

private abbrev PuResRest (outPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
       array64 ps.pGroupW pb.gWws) ⋆
    array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
      out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R

private theorem puMem_of_probMem {probPtr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs w2nWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hPn : ps.n.toNat = P.n) (hnLe : P.n ≤ w2nWs.length)
    (hm : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m) :
    PuMem probPtr betaPtr work2nPtr (work2nPtr + ps.n * 8#64) outPtr ps pb betaWs
      (w2nWs.take P.n) (w2nWs.drop P.n) out0 R m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords at hm
  have hAddr : work2nPtr + BitVec.ofNat 64 (8 * P.n) = work2nPtr + ps.n * 8#64 := by
    rw [← hPn, bv64_addr_idx8]
  rw [array64_split_at work2nPtr w2nWs P.n hnLe, hAddr] at hm
  unfold PuMem; simpa only [sep_assoc] using hm

private theorem probMem_of_puMem {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs aWs : List (BitVec 64)} {outS : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hrL : rWs.length = P.n) (haPtr : work2nPtr + BitVec.ofNat 64 (8 * P.n) = aPtr)
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m) :
    (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr (rWs ++ aWs) ⋆ BwenCertOutMem outPtr outS ⋆ R) m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
  unfold PuMem at hm; rw [array64_append work2nPtr rWs aWs, hrL, haPtr]
  simpa only [sep_assoc] using hm

private theorem puMem_beta_lo_hi {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m) :
    (∃ R0, (PuProbHdr probPtr ps ⋆ R0) m) ∧
    (∃ R1, (array64 betaPtr betaWs ⋆ R1) m) ∧
    (∃ R2, (array64 ps.pLo pb.loWs ⋆ R2) m) ∧
    (∃ R3, (array64 ps.pHi pb.hiWs ⋆ R3) m) := by
  unfold PuMem at hm; simp only [sep_assoc] at hm
  have h1 : ∃ R2, (array64 ps.pLo pb.loWs ⋆ R2) m := by
    rw [sep_lc (array64 ps.pRho _), sep_lc (array64 ps.pLamNeg _), sep_lc (array64 ps.pLamPos _),
      sep_lc (array64 ps.pY _), sep_lc (array64 ps.pX _), sep_lc (array64 probPtr _)] at hm
    exact ⟨_, hm⟩
  have h2 : ∃ R3, (array64 ps.pHi pb.hiWs ⋆ R3) m := by
    rw [sep_lc (array64 ps.pLo _), sep_lc (array64 ps.pRho _), sep_lc (array64 ps.pLamNeg _),
      sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _), sep_lc (array64 ps.pX _),
      sep_lc (array64 probPtr _)] at hm
    exact ⟨_, hm⟩
  have h3 : ∃ R1, (array64 betaPtr betaWs ⋆ R1) m := by
    rw [sep_lc (if ps.nGroups = 0#64 then emp else _), sep_lc (array64 ps.pHi _),
      sep_lc (array64 ps.pLo _), sep_lc (array64 ps.pRho _), sep_lc (array64 ps.pLamNeg _),
      sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _), sep_lc (array64 ps.pX _),
      sep_lc (array64 probPtr _)] at hm
    exact ⟨_, hm⟩
  exact ⟨⟨_, hm⟩, h3, h1, h2⟩

private theorem puMem_split_init {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    (array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
      (PuProbHdr probPtr ps ⋆ PuInitRest betaPtr outPtr ps pb betaWs out0 R)) m := by
  unfold PuMem at hm; dsimp only [PuProbHdr, PuInitRest]
  simp only [sep_assoc] at hm ⊢
  rw [sep_lc (array64 ps.pX _) (array64 ps.pY _),
    sep_lc (array64 probPtr _) (array64 ps.pY _)] at hm
  let mid := array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
       array64 ps.pGroupW pb.gWws) ⋆ array64 betaPtr betaWs
  let tail := array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
    out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R
  have hm1 : (array64 ps.pY pb.yWs ⋆ (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
      ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      (mid ⋆ (array64 work2nPtr rWs ⋆ (array64 aPtr aWs ⋆ tail))))) m := by
    simpa only [mid, tail, sep_assoc] using hm
  rw [sep_lc mid (array64 work2nPtr rWs), sep_lc (array64 probPtr _) (array64 work2nPtr rWs),
    sep_lc mid (array64 aPtr aWs), sep_lc (array64 probPtr _) (array64 aPtr aWs)] at hm1
  simpa only [mid, tail, sep_assoc] using hm1

private theorem puMem_join_init {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
      (PuProbHdr probPtr ps ⋆ PuInitRest betaPtr outPtr ps pb betaWs out0 R)) m) :
    PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m := by
  unfold PuMem; dsimp only [PuProbHdr, PuInitRest] at hm
  let mid := array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
       array64 ps.pGroupW pb.gWws) ⋆ array64 betaPtr betaWs
  let tail := array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
    out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R
  have hm1 : (array64 ps.pY pb.yWs ⋆ (array64 work2nPtr rWs ⋆ (array64 aPtr aWs ⋆
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ (mid ⋆ tail))))) m := by
    simpa only [mid, tail, sep_assoc] using hm
  rw [sep_lc (array64 aPtr aWs) (array64 probPtr _), sep_lc (array64 aPtr aWs) mid,
    sep_lc (array64 work2nPtr rWs) (array64 probPtr _), sep_lc (array64 work2nPtr rWs) mid] at hm1
  simp only [mid, tail, sep_assoc] at hm1 ⊢
  rw [sep_lc (array64 ps.pY _) (array64 probPtr _),
    sep_lc (array64 ps.pY _) (array64 ps.pX _)] at hm1
  exact hm1

private theorem puMem_split_res {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    (PuProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ PuResRest outPtr ps pb out0 R) m := by
  unfold PuMem at hm; dsimp only [PuProbHdr, PuResRest]
  let mid := array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
       array64 ps.pGroupW pb.gWws)
  let tail := array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
    out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R
  have hm1 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      (array64 ps.pX pb.xWs ⋆ (mid ⋆ (array64 betaPtr betaWs ⋆
        (array64 work2nPtr rWs ⋆ (array64 aPtr aWs ⋆ tail)))))) m := by
    simpa only [mid, tail, sep_assoc] using hm
  rw [sep_lc mid (array64 betaPtr betaWs), sep_lc mid (array64 work2nPtr rWs),
    sep_lc mid (array64 aPtr aWs)] at hm1
  simpa only [mid, tail, sep_assoc] using hm1

private theorem puMem_join_res {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PuProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ PuResRest outPtr ps pb out0 R) m) :
    PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m := by
  unfold PuMem; dsimp only [PuProbHdr, PuResRest] at hm
  let mid := array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
       array64 ps.pGroupW pb.gWws)
  let tail := array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
    out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R
  have hm1 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      (array64 ps.pX pb.xWs ⋆ (array64 betaPtr betaWs ⋆ (array64 work2nPtr rWs ⋆
        (array64 aPtr aWs ⋆ (mid ⋆ tail)))))) m := by
    simpa only [mid, tail, sep_assoc] using hm
  rw [sep_lc (array64 aPtr aWs) mid, sep_lc (array64 work2nPtr rWs) mid,
    sep_lc (array64 betaPtr betaWs) mid] at hm1
  simpa only [mid, tail, sep_assoc] using hm1

private def PuRegWp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
    (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
    (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (betaWs : List (BitVec 64)) (R : Mem 64 → Prop) : Prop :=
  ∀ (j3 r2_hi : BitVec 64) (rWs3 aWs3 : List (BitVec 64))
    (outJ : BwenCertOutStruct) (mJoin : Mem 64),
    rWs3.length = P.n → aWs3.length = P.n → f64IsFinite r2_hi = true →
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    normSq (B.res β) ≤ f64ValRat r2_hi →
    f64ValRat r2_hi ≤ normSq (B.res β) +
      (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
      (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64 →
    PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outJ R mJoin →
    wp Γ Q X (puRegSub probPtr betaPtr outPtr j3 r2_hi) mJoin

private def ColTierHyp (P : UnifiedProb) (β : RVec P.p) (M_y M_X M_β : Rat)
    (j nnz : Nat) (n bj : BitVec 64) (xjWs : List (BitVec 64)) : Prop :=
  n.toNat = P.n ∧ P.n < 2 ^ 64 ∧ ∃ (hj : j < P.p), nnz + 1 ≤ bwenMaxDim ∧
    ∃ (hxjL : xjWs.length = P.n), 0 ≤ M_y ∧ 0 ≤ M_X ∧ 0 ≤ M_β ∧
    M_y ≤ pow2Z 200 ∧ M_X ≤ pow2Z 200 ∧ M_β ≤ pow2Z 200 ∧
    (∀ (idx : Nat) (hi : idx < P.n), f64IsFinite (xjWs[idx]'(hxjL.symm ▸ hi)) = true ∧
      f64ValRat (xjWs[idx]'(hxjL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j, hj⟩) ∧
    f64IsFinite bj = true ∧ f64ValRat bj = β ⟨j, hj⟩ ∧
    (∀ idx : Fin P.n, (P.X idx ⟨j, hj⟩).abs ≤ M_X) ∧ (β ⟨j, hj⟩).abs ≤ M_β

/-! ## 2. Sliced Column-Kernel Completeness WPs (Tiers 1, 2, 3 & Scalar Tail) -/

private theorem pu_col_tier1_l2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj k0 : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {M_y M_X M_β : Rat} {j nnz : Nat}
    {xjWs rW aW : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3a : Mem 64} {Jtail : Cont [i64]}
    (H : ColTierHyp P β M_y M_X M_β j nnz n bj xjWs)
    (hkLe0 : k0.toNat ≤ P.n - P.n % 8) (hkMod0 : k0.toNat % 8 = 0)
    (hCol0 : PrimalResColComp P β M_y M_X M_β j nnz k0.toNat rW aW)
    (hm3a : (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier1L2Sub work2nPtr n aPtr xjPtr (Jtail, ())
      ((((bj, bj), (bj, bj)), ((bj, bj), (bj, bj)))) k0) m3a := by
  rcases H with ⟨hPn, hPnLt64, hjLt3, hnnzM, hxjWsL, hMy0, hMX0, hMβ0, hMyBd, hMXBd, hMβBd,
    hxjGet, hbF, hgbj, hxBd, hbBd⟩
  unfold puColTier1L2Sub; let n8 := P.n - P.n % 8
  have hw : 8 * 2 ^ 3 ≤ 2 ^ 64 := by decide
  have hn8 : (n &&& ~~~7#64).toNat = n8 := by
    dsimp only [n8]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3b => k.toNat ≤ n8 ∧ k.toNat % 8 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3b)
    (fun (k, ()) => n8 - k.toNat)
    (fun _ hJ3b => by fsteps_straight; exact hJ3b _ _ ⟨hkLe0, hkMod0, rW, aW, hCol0, hm3a⟩)
    (fun J3b (k, ()) m3b hinv3b ih3b => ?_)
  clear hm3a; rcases hinv3b with ⟨hkLe2, hkMod8, rW2, aW2, hCol2, hm3b⟩
  have hrW2L := hCol2.1; have haW2L := hCol2.2.1
  refine wp_jnz_ult (fun hkLt20 => ?_) (fun _ => ?_)
  · have hkLt : k.toNat < n8 := hn8 ▸ hkLt20
    have hk8Le : k.toNat + 8 ≤ n8 := nat_mul_step_le hkMod8 hkLt
    have hk8Pn : k.toNat + 8 ≤ P.n := Nat.le_trans hk8Le (Nat.sub_le _ _)
    have hk8 : (k + 8#64).toNat = k.toNat + 8 := bv64_add_small hk8Pn hPnLt64
    fsteps_straight
    refine wp_ld (ldV_0 (d := 3) xjPtr k.toNat (bv64_addr_idx8 _ k) hm3b
      (hxjWsL.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldV_1 (d := 3) work2nPtr k.toNat (bv64_addr_idx8 _ k) hm3b
      (hrW2L.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
    refine stV_1 (d := 3) work2nPtr k.toNat r0 (bv64_addr_idx8 _ k) hm3b
      (hrW2L.symm ▸ hk8Pn) hw fun _ hmR0 => ?_; fsteps_straight
    refine wp_ld (ldV_2 (d := 3) aPtr k.toNat (bv64_addr_idx8 _ k) hmR0
      (haW2L.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
    refine stV_2 (d := 3) aPtr k.toNat a0 (bv64_addr_idx8 _ k) hmR0
      (haW2L.symm ▸ hk8Pn) hw fun _ hmA0 => ?_; fsteps_straight
    have hS0 := primalResColComp_stepVec (d := 3) hjLt3 hk8Pn hnnzM hxjWsL hMy0 hMX0 hMβ0
      hMyBd hMXBd hMβBd hCol2 hxjGet hbF hgbj hxBd hbBd (lane_splatV8 bj) hp0 hr0 ha0
    exact ih3b (k + 8#64, ()) _
      (by dsimp only; rw [hk8]; exact nat_sub_step_lt (by decide : 0 < 8) hkLt)
      ⟨hk8.symm ▸ hk8Le, hk8.symm ▸ nat_add_mod_zero hkMod8, _, _, hk8.symm ▸ hS0, hmA0⟩
  · fsteps_straight; exact hJtail k rW2 aW2 m3b (Nat.le_trans hkLe2 (Nat.sub_le _ _)) hCol2 hm3b

private theorem pu_col_tier1_l1_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {M_y M_X M_β : Rat} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64}
    {kL2 : Val (((f64.pair f64).pair (f64.pair f64)).pair ((f64.pair f64).pair (f64.pair f64))) →
      Val i64 → Expr Val Cont [.bool]}
    (H : ColTierHyp P β M_y M_X M_β j nnz n bj xjWs)
    (hCol0 : PrimalResColComp P β M_y M_X M_β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hL2 : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n - P.n % 8 → k.toNat % 8 = 0 →
      PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      wp Γ Q X (kL2 ((((bj, bj), (bj, bj)), ((bj, bj), (bj, bj)))) k) m') :
    wp Γ Q X (puColTier1L1Slice work2nPtr n aPtr bj xjPtr kL2) m3 := by
  rcases H with ⟨hPn, hPnLt64, hjLt3, hnnzM, hxjWsL, hMy0, hMX0, hMβ0, hMyBd, hMXBd, hMβBd,
    hxjGet, hbF, hgbj, hxBd, hbBd⟩
  unfold puColTier1L1Slice; let n16 := P.n - P.n % 16
  have hw : 8 * 2 ^ 3 ≤ 2 ^ 64 := by decide
  have hn16 : (n &&& ~~~15#64).toNat = n16 := by
    dsimp only [n16]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 4 (by decide) n
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3a => k.toNat ≤ n16 ∧ k.toNat % 16 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (fun (k, ()) => n16 - k.toNat)
    (fun _ h => by fsteps_straight; exact h _ _ ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
    (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
  clear hmIn0; rcases hinv3a with ⟨hkLe, hkMod16, rW, aW, hCol, hm3a⟩
  have hrWL := hCol.1; have haWL := hCol.2.1
  refine wp_jnz_ult (fun hkLt0 => ?_) (fun _ => ?_)
  · have hkLt : k.toNat < n16 := hn16 ▸ hkLt0
    have hk16Le : k.toNat + 16 ≤ n16 := nat_mul_step_le hkMod16 hkLt
    have hk16Pn : k.toNat + 16 ≤ P.n := Nat.le_trans hk16Le (Nat.sub_le _ _)
    have hk8Pn : k.toNat + 8 ≤ P.n :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) k.toNat) hk16Pn
    have hk88Pn : k.toNat + 8 + 8 ≤ P.n := (Nat.add_assoc k.toNat 8 8).symm ▸ hk16Pn
    have hk16 : (k + 16#64).toNat = k.toNat + 16 := bv64_add_small hk16Pn hPnLt64
    fsteps_straight
    refine wp_ld (ldV_0 (d := 3) xjPtr k.toNat (bv64_addr_idx8 _ k) hm3a
      (hxjWsL.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldV_1 (d := 3) work2nPtr k.toNat (bv64_addr_idx8 _ k) hm3a
      (hrWL.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
    refine stV_1 (d := 3) work2nPtr k.toNat r0 (bv64_addr_idx8 _ k) hm3a
      (hrWL.symm ▸ hk8Pn) hw fun _ hmR0 => ?_; fsteps_straight
    refine wp_ld (ldV_2 (d := 3) aPtr k.toNat (bv64_addr_idx8 _ k) hmR0
      (haWL.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
    refine stV_2 (d := 3) aPtr k.toNat a0 (bv64_addr_idx8 _ k) hmR0
      (haWL.symm ▸ hk8Pn) hw fun _ hmA0 => ?_; fsteps_straight
    have hS0 := primalResColComp_stepVec (d := 3) hjLt3 hk8Pn hnnzM hxjWsL hMy0 hMX0 hMβ0
      hMyBd hMXBd hMβBd hCol hxjGet hbF hgbj hxBd hbBd (lane_splatV8 bj) hp0 hr0 ha0
    have hr1L := hS0.1; have ha1L := hS0.2.1
    refine wp_ld (ldV_0 (d := 3) xjPtr (k.toNat + 8) (a8o _ k 8) hmA0
      (hxjWsL.symm ▸ hk88Pn) hw) ?_
    fsteps_straight; rename_i hp1; revert r hp1; intro p1 hp1
    refine wp_ld (ldV_1 (d := 3) work2nPtr (k.toNat + 8) (a8o _ k 8) hmA0
      (hr1L.symm ▸ hk88Pn) hw) ?_
    fsteps_straight; rename_i hr1; revert r hr1; intro r1 hr1
    refine stV_1 (d := 3) work2nPtr (k.toNat + 8) r1 (a8o _ k 8) hmA0
      (hr1L.symm ▸ hk88Pn) hw fun _ hmR1 => ?_; fsteps_straight
    refine wp_ld (ldV_2 (d := 3) aPtr (k.toNat + 8) (a8o _ k 8) hmR1
      (ha1L.symm ▸ hk88Pn) hw) ?_
    fsteps_straight; rename_i ha1; revert r ha1; intro a1 ha1
    refine stV_2 (d := 3) aPtr (k.toNat + 8) a1 (a8o _ k 8) hmR1
      (ha1L.symm ▸ hk88Pn) hw fun _ hmA1 => ?_; fsteps_straight
    have hS1 := primalResColComp_stepVec (d := 3) hjLt3 hk88Pn hnnzM hxjWsL hMy0 hMX0 hMβ0
      hMyBd hMXBd hMβBd hS0 hxjGet hbF hgbj hxBd hbBd (lane_splatV8 bj) hp1 hr1 ha1
    exact ih3a (k + 16#64, ()) _
      (by dsimp only; rw [hk16]; exact nat_sub_step_lt (by decide : 0 < 16) hkLt)
      ⟨hk16.symm ▸ hk16Le, hk16.symm ▸ nat_add_mod_zero hkMod16, _, _,
        (hk16.trans (Nat.add_assoc k.toNat 8 8).symm).symm ▸ hS1, hmA1⟩
  · exact hL2 k rW aW m3a (Nat.le_trans hkLe (nat_mod_sub_le_half (s := 8)))
      (nat_mod_of_mul2 (s := 8) hkMod16) hCol hm3a

private theorem pu_col_tier2_l2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj k0 : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {M_y M_X M_β : Rat} {j nnz : Nat}
    {xjWs rW aW : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3a : Mem 64} {Jtail : Cont [i64]}
    (H : ColTierHyp P β M_y M_X M_β j nnz n bj xjWs)
    (hkLe0 : k0.toNat ≤ P.n - P.n % 4) (hkMod0 : k0.toNat % 4 = 0)
    (hCol0 : PrimalResColComp P β M_y M_X M_β j nnz k0.toNat rW aW)
    (hm3a : (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier2L2Sub work2nPtr n aPtr xjPtr (Jtail, ()) ((bj, bj), (bj, bj)) k0) m3a := by
  rcases H with ⟨hPn, hPnLt64, hjLt3, hnnzM, hxjWsL, hMy0, hMX0, hMβ0, hMyBd, hMXBd, hMβBd,
    hxjGet, hbF, hgbj, hxBd, hbBd⟩
  unfold puColTier2L2Sub; let n4 := P.n - P.n % 4
  have hw : 8 * 2 ^ 2 ≤ 2 ^ 64 := by decide
  have hn4 : (n &&& ~~~3#64).toNat = n4 := by
    dsimp only [n4]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3b => k.toNat ≤ n4 ∧ k.toNat % 4 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3b)
    (fun (k, ()) => n4 - k.toNat)
    (fun _ hJ3b => by fsteps_straight; exact hJ3b _ _ ⟨hkLe0, hkMod0, rW, aW, hCol0, hm3a⟩)
    (fun J3b (k, ()) m3b hinv3b ih3b => ?_)
  clear hm3a; rcases hinv3b with ⟨hkLe2, hkMod4, rW2, aW2, hCol2, hm3b⟩
  have hrW2L := hCol2.1; have haW2L := hCol2.2.1
  refine wp_jnz_ult (fun hkLt20 => ?_) (fun _ => ?_)
  · have hkLt : k.toNat < n4 := hn4 ▸ hkLt20
    have hk4Le : k.toNat + 4 ≤ n4 := nat_mul_step_le hkMod4 hkLt
    have hk4Pn : k.toNat + 4 ≤ P.n := Nat.le_trans hk4Le (Nat.sub_le _ _)
    have hk4 : (k + 4#64).toNat = k.toNat + 4 := bv64_add_small hk4Pn hPnLt64
    fsteps_straight
    refine wp_ld (ldV_0 (d := 2) xjPtr k.toNat (bv64_addr_idx8 _ k) hm3b
      (hxjWsL.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldV_1 (d := 2) work2nPtr k.toNat (bv64_addr_idx8 _ k) hm3b
      (hrW2L.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
    refine stV_1 (d := 2) work2nPtr k.toNat r0 (bv64_addr_idx8 _ k) hm3b
      (hrW2L.symm ▸ hk4Pn) hw fun _ hmR0 => ?_; fsteps_straight
    refine wp_ld (ldV_2 (d := 2) aPtr k.toNat (bv64_addr_idx8 _ k) hmR0
      (haW2L.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
    refine stV_2 (d := 2) aPtr k.toNat a0 (bv64_addr_idx8 _ k) hmR0
      (haW2L.symm ▸ hk4Pn) hw fun _ hmA0 => ?_; fsteps_straight
    have hS0 := primalResColComp_stepVec (d := 2) hjLt3 hk4Pn hnnzM hxjWsL hMy0 hMX0 hMβ0
      hMyBd hMXBd hMβBd hCol2 hxjGet hbF hgbj hxBd hbBd (lane_splatV4 bj) hp0 hr0 ha0
    exact ih3b (k + 4#64, ()) _
      (by dsimp only; rw [hk4]; exact nat_sub_step_lt (by decide : 0 < 4) hkLt)
      ⟨hk4.symm ▸ hk4Le, hk4.symm ▸ nat_add_mod_zero hkMod4, _, _, hk4.symm ▸ hS0, hmA0⟩
  · fsteps_straight; exact hJtail k rW2 aW2 m3b (Nat.le_trans hkLe2 (Nat.sub_le _ _)) hCol2 hm3b

private theorem pu_col_tier2_l1_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {M_y M_X M_β : Rat} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64}
    {kL2 : Val ((f64.pair f64).pair (f64.pair f64)) → Val i64 → Expr Val Cont [.bool]}
    (H : ColTierHyp P β M_y M_X M_β j nnz n bj xjWs)
    (hCol0 : PrimalResColComp P β M_y M_X M_β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hL2 : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n - P.n % 4 → k.toNat % 4 = 0 →
      PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      wp Γ Q X (kL2 ((bj, bj), (bj, bj)) k) m') :
    wp Γ Q X (puColTier2L1Slice work2nPtr n aPtr bj xjPtr kL2) m3 := by
  rcases H with ⟨hPn, hPnLt64, hjLt3, hnnzM, hxjWsL, hMy0, hMX0, hMβ0, hMyBd, hMXBd, hMβBd,
    hxjGet, hbF, hgbj, hxBd, hbBd⟩
  unfold puColTier2L1Slice; let n8 := P.n - P.n % 8
  have hw : 8 * 2 ^ 2 ≤ 2 ^ 64 := by decide
  have hn8 : (n &&& ~~~7#64).toNat = n8 := by
    dsimp only [n8]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3a => k.toNat ≤ n8 ∧ k.toNat % 8 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (fun (k, ()) => n8 - k.toNat)
    (fun _ h => by fsteps_straight; exact h _ _ ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
    (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
  clear hmIn0; rcases hinv3a with ⟨hkLe, hkMod8, rW, aW, hCol, hm3a⟩
  have hrWL := hCol.1; have haWL := hCol.2.1
  refine wp_jnz_ult (fun hkLt0 => ?_) (fun _ => ?_)
  · have hkLt : k.toNat < n8 := hn8 ▸ hkLt0
    have hk8Le : k.toNat + 8 ≤ n8 := nat_mul_step_le hkMod8 hkLt
    have hk8Pn : k.toNat + 8 ≤ P.n := Nat.le_trans hk8Le (Nat.sub_le _ _)
    have hk4Pn : k.toNat + 4 ≤ P.n :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) k.toNat) hk8Pn
    have hk44Pn : k.toNat + 4 + 4 ≤ P.n := (Nat.add_assoc k.toNat 4 4).symm ▸ hk8Pn
    have hk8 : (k + 8#64).toNat = k.toNat + 8 := bv64_add_small hk8Pn hPnLt64
    fsteps_straight
    refine wp_ld (ldV_0 (d := 2) xjPtr k.toNat (bv64_addr_idx8 _ k) hm3a
      (hxjWsL.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldV_1 (d := 2) work2nPtr k.toNat (bv64_addr_idx8 _ k) hm3a
      (hrWL.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
    refine stV_1 (d := 2) work2nPtr k.toNat r0 (bv64_addr_idx8 _ k) hm3a
      (hrWL.symm ▸ hk4Pn) hw fun _ hmR0 => ?_; fsteps_straight
    refine wp_ld (ldV_2 (d := 2) aPtr k.toNat (bv64_addr_idx8 _ k) hmR0
      (haWL.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
    refine stV_2 (d := 2) aPtr k.toNat a0 (bv64_addr_idx8 _ k) hmR0
      (haWL.symm ▸ hk4Pn) hw fun _ hmA0 => ?_; fsteps_straight
    have hS0 := primalResColComp_stepVec (d := 2) hjLt3 hk4Pn hnnzM hxjWsL hMy0 hMX0 hMβ0
      hMyBd hMXBd hMβBd hCol hxjGet hbF hgbj hxBd hbBd (lane_splatV4 bj) hp0 hr0 ha0
    have hr1L := hS0.1; have ha1L := hS0.2.1
    refine wp_ld (ldV_0 (d := 2) xjPtr (k.toNat + 4) (a8o _ k 4) hmA0
      (hxjWsL.symm ▸ hk44Pn) hw) ?_
    fsteps_straight; rename_i hp1; revert r hp1; intro p1 hp1
    refine wp_ld (ldV_1 (d := 2) work2nPtr (k.toNat + 4) (a8o _ k 4) hmA0
      (hr1L.symm ▸ hk44Pn) hw) ?_
    fsteps_straight; rename_i hr1; revert r hr1; intro r1 hr1
    refine stV_1 (d := 2) work2nPtr (k.toNat + 4) r1 (a8o _ k 4) hmA0
      (hr1L.symm ▸ hk44Pn) hw fun _ hmR1 => ?_; fsteps_straight
    refine wp_ld (ldV_2 (d := 2) aPtr (k.toNat + 4) (a8o _ k 4) hmR1
      (ha1L.symm ▸ hk44Pn) hw) ?_
    fsteps_straight; rename_i ha1; revert r ha1; intro a1 ha1
    refine stV_2 (d := 2) aPtr (k.toNat + 4) a1 (a8o _ k 4) hmR1
      (ha1L.symm ▸ hk44Pn) hw fun _ hmA1 => ?_; fsteps_straight
    have hS1 := primalResColComp_stepVec (d := 2) hjLt3 hk44Pn hnnzM hxjWsL hMy0 hMX0 hMβ0
      hMyBd hMXBd hMβBd hS0 hxjGet hbF hgbj hxBd hbBd (lane_splatV4 bj) hp1 hr1 ha1
    exact ih3a (k + 8#64, ()) _
      (by dsimp only; rw [hk8]; exact nat_sub_step_lt (by decide : 0 < 8) hkLt)
      ⟨hk8.symm ▸ hk8Le, hk8.symm ▸ nat_add_mod_zero hkMod8, _, _,
        (hk8.trans (Nat.add_assoc k.toNat 4 4).symm).symm ▸ hS1, hmA1⟩
  · exact hL2 k rW aW m3a (Nat.le_trans hkLe (nat_mod_sub_le_half (s := 4)))
      (nat_mod_of_mul2 (s := 4) hkMod8) hCol hm3a

private theorem pu_col_tier3_r_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr k p0 p1 p2 p3 : BitVec 64}
    {P : UnifiedProb} {xjWs rW aW : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3a : Mem 64}
    {kA : Val i64 → Val i64 → Expr Val Cont [.bool]}
    (hPnLt64 : P.n < 2 ^ 64) (hrWL : rW.length = P.n) (hk3 : k.toNat + 3 < P.n)
    (hm3a : (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (hCont : ∀ r0 r1 r2 r3 m',
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d (rW[k.toNat]'(hrWL.symm ▸ nat_lt3_0 hk3))) (unpackFloat .d p0)) r0 →
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d ((rW.set k.toNat r0)[k.toNat + 1]'
          ((List.length_set ..).symm ▸ hrWL.symm ▸ nat_lt3_1 hk3)))
        (unpackFloat .d p1)) r1 →
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d (((rW.set k.toNat r0).set (k.toNat + 1) r1)[k.toNat + 2]'
          ((List.length_set ..).symm ▸ (List.length_set ..).symm ▸
            hrWL.symm ▸ nat_lt3_2 hk3)))
        (unpackFloat .d p2)) r2 →
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d ((((rW.set k.toNat r0).set (k.toNat + 1) r1).set
          (k.toNat + 2) r2)[k.toNat + 3]'
          ((List.length_set ..).symm ▸ (List.length_set ..).symm ▸
            (List.length_set ..).symm ▸ hrWL.symm ▸ hk3)))
        (unpackFloat .d p3)) r3 →
      (array64 xjPtr xjWs ⋆
        array64 work2nPtr ((((rW.set k.toNat r0).set (k.toNat + 1) r1).set (k.toNat + 2) r2).set
          (k.toNat + 3) r3) ⋆ array64 aPtr aW ⋆ R_in) m' →
      wp Γ Q X (kA (aPtr + k * 8#64) (aPtr + k * 8#64)) m') :
    wp Γ Q X (puColTier3RSlice work2nPtr aPtr k p0 p1 p2 p3
      (work2nPtr + k * 8#64) (work2nPtr + k * 8#64) kA) m3a := by
  unfold puColTier3RSlice
  have hk0 := nat_lt3_0 hk3; have hk1 := nat_lt3_1 hk3; have hk2 := nat_lt3_2 hk3
  have h164 := Nat.lt_trans hk1 hPnLt64; have h264 := Nat.lt_trans hk2 hPnLt64
  have h364 := Nat.lt_trans hk3 hPnLt64
  refine wp_ld (ldF_1 work2nPtr k.toNat (bv64_addr_idx8 _ k) hm3a (hrWL.symm ▸ hk0)) ?_
  fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
  refine stF_1 work2nPtr k.toNat r0 (bv64_addr_idx8 _ k) hm3a (hrWL.symm ▸ hk0) fun _ hmr0 => ?_
  fsteps_straight; have hr1L : (rW.set k.toNat r0).length = P.n := by rw [List.length_set, hrWL]
  refine wp_ld (ldF_1 work2nPtr (k.toNat + 1) (a8a _ k 1 h164) hmr0 (hr1L.symm ▸ hk1)) ?_
  fsteps_straight; rename_i hr1; revert r hr1; intro r1 hr1
  refine stF_1 work2nPtr (k.toNat + 1) r1 (a8a _ k 1 h164) hmr0 (hr1L.symm ▸ hk1)
    fun _ hmr1 => ?_; fsteps_straight
  have hr2L : ((rW.set k.toNat r0).set (k.toNat + 1) r1).length = P.n := by
    rw [List.length_set, hr1L]
  refine wp_ld (ldF_1 work2nPtr (k.toNat + 2) (a8a _ k 2 h264) hmr1 (hr2L.symm ▸ hk2)) ?_
  fsteps_straight; rename_i hr2; revert r hr2; intro r2 hr2
  refine stF_1 work2nPtr (k.toNat + 2) r2 (a8a _ k 2 h264) hmr1 (hr2L.symm ▸ hk2)
    fun _ hmr2 => ?_; fsteps_straight
  have hr3L : (((rW.set k.toNat r0).set (k.toNat + 1) r1).set (k.toNat + 2) r2).length = P.n := by
    rw [List.length_set, hr2L]
  refine wp_ld (ldF_1 work2nPtr (k.toNat + 3) (a8a _ k 3 h364) hmr2 (hr3L.symm ▸ hk3)) ?_
  fsteps_straight; rename_i hr3; revert r hr3; intro r3 hr3
  refine stF_1 work2nPtr (k.toNat + 3) r3 (a8a _ k 3 h364) hmr2 (hr3L.symm ▸ hk3)
    fun _ hmr3 => ?_; fsteps_straight
  exact hCont r0 r1 r2 r3 _ hr0 hr1 hr2 hr3 hmr3

private theorem pu_col_tier3_a_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr k p0 p1 p2 p3 : BitVec 64}
    {P : UnifiedProb} {xjWs rW' aW : List (BitVec 64)} {R_in : Mem 64 → Prop} {m' : Mem 64}
    {J3a : Cont [i64]}
    (hPnLt64 : P.n < 2 ^ 64) (haWL : aW.length = P.n) (hk3 : k.toNat + 3 < P.n)
    (hmr3 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rW' ⋆ array64 aPtr aW ⋆ R_in) m')
    (hCont : ∀ a0 a1 a2 a3 m'',
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d (aW[k.toNat]'(haWL.symm ▸ nat_lt3_0 hk3)))
        (unpackFloat .d (p0 &&& ivAbsMask))) a0 →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d ((aW.set k.toNat a0)[k.toNat + 1]'
          ((List.length_set ..).symm ▸ haWL.symm ▸ nat_lt3_1 hk3)))
        (unpackFloat .d (p1 &&& ivAbsMask))) a1 →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d (((aW.set k.toNat a0).set (k.toNat + 1) a1)[k.toNat + 2]'
          ((List.length_set ..).symm ▸ (List.length_set ..).symm ▸
            haWL.symm ▸ nat_lt3_2 hk3)))
        (unpackFloat .d (p2 &&& ivAbsMask))) a2 →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d ((((aW.set k.toNat a0).set (k.toNat + 1) a1).set
          (k.toNat + 2) a2)[k.toNat + 3]'
          ((List.length_set ..).symm ▸ (List.length_set ..).symm ▸
            (List.length_set ..).symm ▸ haWL.symm ▸ hk3)))
        (unpackFloat .d (p3 &&& ivAbsMask))) a3 →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW' ⋆
        array64 aPtr ((((aW.set k.toNat a0).set (k.toNat + 1) a1).set (k.toNat + 2) a2).set
          (k.toNat + 3) a3) ⋆ R_in) m'' →
      J3a (k + 4#64, ()) m'') :
    wp Γ Q X (puColTier3ASub aPtr (J3a, ()) k p0 p1 p2 p3
      (aPtr + k * 8#64) (aPtr + k * 8#64)) m' := by
  unfold puColTier3ASub
  have hk0 := nat_lt3_0 hk3; have hk1 := nat_lt3_1 hk3; have hk2 := nat_lt3_2 hk3
  have h164 := Nat.lt_trans hk1 hPnLt64; have h264 := Nat.lt_trans hk2 hPnLt64
  have h364 := Nat.lt_trans hk3 hPnLt64
  refine wp_ld (ldF_2 aPtr k.toNat (bv64_addr_idx8 _ k) hmr3 (haWL.symm ▸ hk0)) ?_
  fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
  refine stF_2 aPtr k.toNat a0 (bv64_addr_idx8 _ k) hmr3 (haWL.symm ▸ hk0) fun _ hma0 => ?_
  fsteps_straight; have ha1L : (aW.set k.toNat a0).length = P.n := by rw [List.length_set, haWL]
  refine wp_ld (ldF_2 aPtr (k.toNat + 1) (a8a _ k 1 h164) hma0 (ha1L.symm ▸ hk1)) ?_
  fsteps_straight; rename_i ha1; revert r ha1; intro a1 ha1
  refine stF_2 aPtr (k.toNat + 1) a1 (a8a _ k 1 h164) hma0 (ha1L.symm ▸ hk1)
    fun _ hma1 => ?_; fsteps_straight
  have ha2L : ((aW.set k.toNat a0).set (k.toNat + 1) a1).length = P.n := by
    rw [List.length_set, ha1L]
  refine wp_ld (ldF_2 aPtr (k.toNat + 2) (a8a _ k 2 h264) hma1 (ha2L.symm ▸ hk2)) ?_
  fsteps_straight; rename_i ha2; revert r ha2; intro a2 ha2
  refine stF_2 aPtr (k.toNat + 2) a2 (a8a _ k 2 h264) hma1 (ha2L.symm ▸ hk2)
    fun _ hma2 => ?_; fsteps_straight
  have ha3L : (((aW.set k.toNat a0).set (k.toNat + 1) a1).set (k.toNat + 2) a2).length = P.n := by
    rw [List.length_set, ha2L]
  refine wp_ld (ldF_2 aPtr (k.toNat + 3) (a8a _ k 3 h364) hma2 (ha3L.symm ▸ hk3)) ?_
  fsteps_straight; rename_i ha3; revert r ha3; intro a3 ha3
  refine stF_2 aPtr (k.toNat + 3) a3 (a8a _ k 3 h364) hma2 (ha3L.symm ▸ hk3)
    fun _ hma3 => ?_; fsteps_straight
  exact hCont a0 a1 a2 a3 _ ha0 ha1 ha2 ha3 hma3

private theorem pu_col_tier3_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {M_y M_X M_β : Rat} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64} {Jtail : Cont [i64]}
    (H : ColTierHyp P β M_y M_X M_β j nnz n bj xjWs)
    (hCol0 : PrimalResColComp P β M_y M_X M_β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier3HeadSlice work2nPtr n bj xjPtr (Jtail, ())
      (fun J3a k p0 p1 p2 p3 r0A1 r0A2 =>
        puColTier3RSlice work2nPtr aPtr k p0 p1 p2 p3 r0A1 r0A2
          (fun a0A1 a0A2 => puColTier3ASub aPtr J3a k p0 p1 p2 p3 a0A1 a0A2))) m3 := by
  let kR := fun (J3a : Tup Cont [[i64]]) (k : Val i64) (p0 p1 p2 p3 : Val f64)
      (r0A1 r0A2 : Val i64) =>
    puColTier3RSlice work2nPtr aPtr k p0 p1 p2 p3 r0A1 r0A2
      (fun a0A1 a0A2 => puColTier3ASub aPtr J3a k p0 p1 p2 p3 a0A1 a0A2)
  change wp Γ Q X (puColTier3HeadSlice work2nPtr n bj xjPtr (Jtail, ()) kR) m3
  rcases H with ⟨hPn, hPnLt64, hjLt3, hnnzM, hxjWsL, hMy0, hMX0, hMβ0, hMyBd, hMXBd, hMβBd,
    hxjGet, hbF, hgbj, hxBd, hbBd⟩
  unfold puColTier3HeadSlice; let n4 := P.n - P.n % 4
  have hn4 : (n &&& ~~~3#64).toNat = n4 := by
    dsimp only [n4]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3a => k.toNat ≤ n4 ∧ k.toNat % 4 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (fun (k, ()) => n4 - k.toNat)
    (fun _ h => by fsteps_straight; exact h _ _ ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
    (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
  clear hmIn0; rcases hinv3a with ⟨hkLe, hkMod4, rW, aW, hCol, hm3a⟩
  have hrWL := hCol.1; have haWL := hCol.2.1
  refine wp_jnz_ult (fun hkLt0 => ?_) (fun _ => ?_)
  · have hkLt : k.toNat < n4 := hn4 ▸ hkLt0
    obtain ⟨hk4, hk3, hkDec, hk4Le, hk4Mod⟩ := bv64_measure_sub4 hkLt hkMod4 hPnLt64
    have hk0 := nat_lt3_0 hk3; have hk1 := nat_lt3_1 hk3; have hk2 := nat_lt3_2 hk3
    have h164 := Nat.lt_trans hk1 hPnLt64; have h264 := Nat.lt_trans hk2 hPnLt64
    have h364 := Nat.lt_trans hk3 hPnLt64
    fsteps_straight
    refine wp_ld (ldF_0 xjPtr k.toNat (bv64_addr_idx8 _ k) hm3a (hxjWsL.symm ▸ hk0)) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldF_0 xjPtr (k.toNat + 1) (a8a _ k 1 h164) hm3a (hxjWsL.symm ▸ hk1)) ?_
    fsteps_straight; rename_i hp1; revert r hp1; intro p1 hp1
    refine wp_ld (ldF_0 xjPtr (k.toNat + 2) (a8a _ k 2 h264) hm3a (hxjWsL.symm ▸ hk2)) ?_
    fsteps_straight; rename_i hp2; revert r hp2; intro p2 hp2
    refine wp_ld (ldF_0 xjPtr (k.toNat + 3) (a8a _ k 3 h364) hm3a (hxjWsL.symm ▸ hk3)) ?_
    fsteps_straight; rename_i hp3; revert r hp3; intro p3 hp3
    dsimp only [kR]
    refine pu_col_tier3_r_wp hPnLt64 hrWL hk3 hm3a fun r0 r1 r2 r3 m' hr0 hr1 hr2 hr3 hmr3 => ?_
    refine pu_col_tier3_a_wp hPnLt64 haWL hk3 hmr3 fun a0 a1 a2 a3 m'' ha0 ha1 ha2 ha3 hma3 => ?_
    have h0 := hxjGet k.toNat hk0; have h1 := hxjGet (k.toNat + 1) hk1
    have h2 := hxjGet (k.toNat + 2) hk2; have h3 := hxjGet (k.toNat + 3) hk3
    have hStep4 := primalResColComp_step4_pk hjLt3 hk3 hnnzM hMy0 hMX0 hMβ0
      hMyBd hMXBd hMβBd hCol h0.1 h1.1 h2.1 h3.1 hbF h0.2 h1.2 h2.2 h3.2 hgbj hxBd hbBd
      hp0 hp1 hp2 hp3 rfl rfl rfl rfl rfl rfl rfl rfl hr0 hr1 hr2 hr3 ha0 ha1 ha2 ha3
    exact ih3a (k + 4#64, ()) m'' hkDec ⟨hk4Le, hk4Mod, _, _, hk4.symm ▸ hStep4, hma3⟩
  · fsteps_straight; exact hJtail k rW aW m3a (Nat.le_trans hkLe (Nat.sub_le _ _)) hCol hm3a

private theorem pu_col_tail_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj k0 nnz : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {M_y M_X M_β : Rat} {j3 : Nat}
    {xjWs rW0 aW0 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m0 : Mem 64} {Jcol : Cont [i64]}
    (H : ColTierHyp P β M_y M_X M_β j3 nnz.toNat n bj xjWs)
    (hnnzLe3 : nnz.toNat ≤ j3) (hnnz1 : (nnz + 1#64).toNat = nnz.toNat + 1)
    (hk0Le : k0.toNat ≤ P.n)
    (hCol0 : PrimalResColComp P β M_y M_X M_β j3 nnz.toNat k0.toNat rW0 aW0)
    (hm0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rW0 ⋆ array64 aPtr aW0 ⋆ R_in) m0)
    (hJcol : ∀ (rWt aWt : List (BitVec 64)) (m' : Mem 64),
      PrimalResOuterComp P β M_y M_X M_β (j3 + 1) (nnz + 1#64).toNat rWt aWt →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_in) m' →
      Jcol (nnz + 1#64, ()) m') :
    wp Γ Q X (puColTailSub work2nPtr n aPtr bj (Jcol, ()) (nnz + 1#64) xjPtr k0) m0 := by
  rcases H with ⟨hPn, hPnLt64, hjLt3, hnnzM, hxjWsL, hMy0, hMX0, hMβ0, hMyBd, hMXBd, hMβBd,
    hxjGet, hbF, hgbj, hxBd, hbBd⟩
  unfold puColTailSub; fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (kt, ()) m3b => kt.toNat ≤ P.n ∧ ∃ rWt aWt : List (BitVec 64),
      PrimalResColComp P β M_y M_X M_β j3 nnz.toNat kt.toNat rWt aWt ∧
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_in) m3b)
    (fun (kt, ()) => P.n - kt.toNat)
    (fun _ hJ3b => by fsteps_straight; exact hJ3b _ _ ⟨hk0Le, rW0, aW0, hCol0, hm0⟩)
    (fun J3b (kt, ()) m3b hinv3b ih3b => ?_)
  clear hm0; rcases hinv3b with ⟨hktLe, rWt, aWt, hColT, hm3b⟩
  have hrWtL := hColT.1; have haWtL := hColT.2.1
  refine wp_jnz_ult (fun hktLt0 => ?_) (fun hktGe0 => ?_)
  · have hktLt : kt.toNat < P.n := hPn ▸ hktLt0
    obtain ⟨hkt1, hkt1Le, hktDec⟩ := bv64_measure_sub1 hktLt hPnLt64
    fsteps_straight
    refine wp_ld (ldF_0 xjPtr kt.toNat (bv64_addr_idx8 _ kt) hm3b (hxjWsL.symm ▸ hktLt)) ?_
    fsteps_straight; rename_i hpk; revert r hpk; intro pk hpk
    refine wp_ld (ldF_1 work2nPtr kt.toNat (bv64_addr_idx8 _ kt) hm3b (hrWtL.symm ▸ hktLt)) ?_
    fsteps_straight; rename_i hrk; revert r hrk; intro rk hrk
    refine stF_1 work2nPtr kt.toNat rk (bv64_addr_idx8 _ kt) hm3b (hrWtL.symm ▸ hktLt)
      fun _ hmr => ?_; fsteps_straight
    refine wp_ld (ldF_2 aPtr kt.toNat (bv64_addr_idx8 _ kt) hmr (haWtL.symm ▸ hktLt)) ?_
    fsteps_straight; rename_i hak; revert r hak; intro ak hak
    refine stF_2 aPtr kt.toNat ak (bv64_addr_idx8 _ kt) hmr (haWtL.symm ▸ hktLt)
      fun _ hma => ?_; fsteps_straight
    rw [getElem_eq_getD rWt 0#64 (hrWtL.symm ▸ hktLt) rfl] at hrk
    rw [getElem_eq_getD aWt 0#64 (haWtL.symm ▸ hktLt) rfl] at hak
    have hxk := hxjGet kt.toNat hktLt
    have hStep1 := primalResColComp_step1 hjLt3 hktLt hnnzM hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd
      hxk.1 hbF hxk.2 hgbj (hxBd _) hbBd hColT hpk hrk hak
    exact ih3b (kt + 1#64, ()) _ hktDec ⟨hkt1Le, _, _, hkt1.symm ▸ hStep1, hma⟩
  · fsteps_straight
    have hktEq : kt.toNat = P.n := Nat.le_antisymm hktLe (hPn ▸ hktGe0)
    have hDone := primalResOuterComp_of_col_done hjLt3 hnnzLe3 (hktEq ▸ hColT)
    exact hJcol rWt aWt m3b (hnnz1.symm ▸ hDone) hm3b

/-! ## 3. Parameterized Residual Outer Loop, Init Loop, Box Loop & Public Exports -/

private theorem pu_res_slice_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {kFit : Val i64 → Val i64 → Expr Val Cont [.bool]}
    {kTail : Val f64 → Tup Cont [[i64]] → Val i64 → Val i64 → Val i64 → Expr Val Cont [.bool]}
    {kT1 kT2 kT3 : Val f64 → Val i64 → Tup Cont [[i64]] → Expr Val Cont [.bool]}
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hInitAll : PrimalResOuterComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
      Reg.M_y Reg.M_X Reg.M_β 0 0 rWs aWs)
    (hml : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R ml)
    (hTail : ∀ (j3 nnz bj xjPtr k0 : BitVec 64) (xjWs rW0 aW0 : List (BitVec 64))
      (R_in : Mem 64 → Prop) (m0 : Mem 64) (Jcol : Cont [i64]),
      ColTierHyp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
        Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat ps.n bj xjWs →
      nnz.toNat ≤ j3.toNat → (nnz + 1#64).toNat = nnz.toNat + 1 → k0.toNat ≤ P.n →
      PrimalResColComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
        Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat k0.toNat rW0 aW0 →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW0 ⋆ array64 aPtr aW0 ⋆ R_in) m0 →
      (∀ (rWt aWt : List (BitVec 64)) (m' : Mem 64),
        PrimalResOuterComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
          Reg.M_y Reg.M_X Reg.M_β (j3.toNat + 1) (nnz + 1#64).toNat rWt aWt →
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_in) m' →
        Jcol (nnz + 1#64, ()) m') →
      wp Γ Q X (kTail bj (Jcol, ()) (nnz + 1#64) xjPtr k0) m0)
    (hT1 : ∀ (j3 nnz bj xjPtr : BitVec 64) (xjWs rWs3 aWs3 : List (BitVec 64))
      (R_in : Mem 64 → Prop) (m3 : Mem 64) (Jtail : Cont [i64]),
      ColTierHyp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
        Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat ps.n bj xjWs →
      PrimalResColComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
        Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat 0 rWs3 aWs3 →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 →
      (∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
        k.toNat ≤ P.n →
        PrimalResColComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
          Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat k.toNat rW aW →
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
        Jtail (k, ()) m') →
      wp Γ Q X (kT1 bj xjPtr (Jtail, ())) m3)
    (hT2 : ∀ (j3 nnz bj xjPtr : BitVec 64) (xjWs rWs3 aWs3 : List (BitVec 64))
      (R_in : Mem 64 → Prop) (m3 : Mem 64) (Jtail : Cont [i64]),
      ColTierHyp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
        Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat ps.n bj xjWs →
      PrimalResColComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
        Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat 0 rWs3 aWs3 →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 →
      (∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
        k.toNat ≤ P.n →
        PrimalResColComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
          Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat k.toNat rW aW →
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
        Jtail (k, ()) m') →
      wp Γ Q X (kT2 bj xjPtr (Jtail, ())) m3)
    (hT3 : ∀ (j3 nnz bj xjPtr : BitVec 64) (xjWs rWs3 aWs3 : List (BitVec 64))
      (R_in : Mem 64 → Prop) (m3 : Mem 64) (Jtail : Cont [i64]),
      ColTierHyp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
        Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat ps.n bj xjWs →
      PrimalResColComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
        Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat 0 rWs3 aWs3 →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 →
      (∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
        k.toNat ≤ P.n →
        PrimalResColComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
          Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat k.toNat rW aW →
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
        Jtail (k, ()) m') →
      wp Γ Q X (kT3 bj xjPtr (Jtail, ())) m3)
    (hFit : ∀ (j3 nnz : BitVec 64) (rWs3 aWs3 : List (BitVec 64)) (m3 : Mem 64),
      PrimalResOuterComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
        Reg.M_y Reg.M_X Reg.M_β P.p nnz.toNat rWs3 aWs3 →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3 →
      wp Γ Q X (kFit j3 nnz) m3) :
    wp Γ Q X (puResSlice probPtr betaPtr ps.n ps.p kFit kTail kT1 kT2 kT3) ml := by
  unfold puResSlice
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _, hxL, _, _, _, _, _, _, _, hX, _, _, _, _⟩
  have hPnLt64 : P.n < 2 ^ 64 := nat_dim_lt_pow64 P.hn.2
  let pHdr := PuProbHdr probPtr ps
  let R_l3 := PuResRest outPtr ps pb out0 R
  have hmL3 : (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R_l3) ml := puMem_split_res hml
  clear hml
  refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (j3, nnz, ()) m3 => ∃ rWs3 aWs3 : List (BitVec 64),
      PrimalResOuterComp P β Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat rWs3 aWs3 ∧
      (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_l3) m3)
    (fun (j3, _, ()) => P.p - j3.toNat)
    (fun _ hJ3 => by fsteps_straight; exact hJ3 _ _ ⟨rWs, aWs, hInitAll, hmL3⟩)
    (fun J3 (j3, nnz, ()) m3 hinv3 ih3 => ?_)
  clear hmL3; rcases hinv3 with ⟨rWs3, aWs3, hOut3, hm3⟩
  have hjLe3 := hOut3.1; have hnnzLe3 := hOut3.2.1
  refine wp_jnz_ult (fun hjLt30 => ?_) (fun hjGe30 => ?_)
  · have hjLt3 : j3.toNat < P.p := hPp ▸ hjLt30
    have hjBeta : j3.toNat < betaWs.length := hbetaL.symm ▸ hjLt3
    fsteps_straight
    refine wp_ld (ldF betaPtr j3.toNat (bv64_addr_idx8 _ j3) (sep6_to3 hm3) hjBeta) ?_
    fsteps_straight; apply wp_unroll_group; intro Jcol hJcol
    have hJcolOk : ∀ (nnz' : BitVec 64) (rWs' aWs' : List (BitVec 64)) (m' : Mem 64),
        PrimalResOuterComp P β Reg.M_y Reg.M_X Reg.M_β (j3.toNat + 1) nnz'.toNat rWs' aWs' →
        (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr rWs' ⋆ array64 aPtr aWs' ⋆ R_l3) m' → Jcol (nnz', ()) m' := by
      intro nnz' rWs' aWs' m' hOutNext hmNext
      apply hJcol (nnz', ()) m'; fsteps_straight
      have hj1 : (j3 + 1#64).toNat = j3.toNat + 1 := bv64_add1_max hjLt3 P.hp.2
      exact ih3 (j3 + 1#64, nnz', ()) m' (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt3)
        ⟨rWs', aWs', hj1.symm ▸ hOutNext, hmNext⟩
    clear hJcol
    refine wp_jnz_split (fun _ => ?_) (fun hbjEq0 => ?_)
    · fsteps_straight
      have hLdX : loadVal m3 i64 (probPtr + 24#64) = some ps.pX :=
        loadVal_array64 (i := 3) (by dsimp only [List.length]; decide) (sep6_to1 hm3)
      refine wp_ld hLdX ?_; fsteps_straight
      have hnnzLtP : nnz.toNat < P.p := Nat.lt_of_le_of_lt hnnzLe3 hjLt3
      have hnnz1 : (nnz + 1#64).toNat = nnz.toNat + 1 := bv64_add1_max hnnzLtP P.hp.2
      have hnnzM : nnz.toNat + 1 ≤ bwenMaxDim := Nat.le_trans hnnzLtP P.hp.2
      let xjOff : Nat := j3.toNat * P.n
      have hxjMul : (j3 * ps.n).toNat = xjOff := by
        rw [BitVec.toNat_mul, hPn]
        have h1 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hjLt3) P.hp.2) P.hn.2
        exact Nat.mod_eq_of_lt
          (Nat.lt_of_le_of_lt h1 (by decide : bwenMaxDim * bwenMaxDim < 2 ^ 64))
      have hxjAddr : ps.pX + BitVec.ofNat 64 (8 * xjOff) = ps.pX + (j3 * ps.n) * 8#64 :=
        (addr_mul8 ps.pX (j3 * ps.n) xjOff hxjMul).symm
      have hxjBound : xjOff + P.n ≤ pb.xWs.length := by
        dsimp only [xjOff]
        have h1 : (j3.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt3
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1; exact hxL.symm ▸ h1
      obtain ⟨xjWs, hxjWsDef⟩ : ∃ xjWs : List (BitVec 64),
          xjWs = (pb.xWs.drop xjOff).take P.n := ⟨_, rfl⟩
      have hxjWsL : xjWs.length = P.n := by
        rw [hxjWsDef, List.length_take, List.length_drop,
          Nat.min_eq_left (Nat.le_sub_of_add_le' hxjBound)]
      obtain ⟨Rxj, hRxjDef⟩ : ∃ Rxj : Mem 64 → Prop,
          Rxj = (array64 ps.pX (pb.xWs.take xjOff) ⋆
            array64 (ps.pX + BitVec.ofNat 64 (8 * (xjOff + P.n)))
              (pb.xWs.drop (xjOff + P.n))) := ⟨_, rfl⟩
      have hSliceEq : array64 ps.pX pb.xWs =
          (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆ Rxj) := by
        rw [hxjWsDef, hRxjDef, array64_slice_out ps.pX pb.xWs xjOff P.n hxjBound, hxjAddr]
      obtain ⟨R_in, hRinDef⟩ : ∃ R_in : Mem 64 → Prop,
          R_in = (pHdr ⋆ Rxj ⋆ array64 betaPtr betaWs ⋆ R_l3) := ⟨_, rfl⟩
      have hmIn0 : (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆
          array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 := by
        rw [hRinDef]; exact puRes_slice_enter hSliceEq hm3
      clear hm3 hLdX
      generalize hxjPtrDef : ps.pX + (j3 * ps.n) * 8#64 = xjPtr at hSliceEq hmIn0 ⊢
      have hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
          f64IsFinite (xjWs[idx]'(hxjWsL.symm ▸ hi)) = true ∧
          f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩ :=
        fun idx hi => by
        have hget : xjWs[idx]'(hxjWsL.symm ▸ hi) = pb.xWs.getD (xjOff + idx) 0#64 := by
          simp only [hxjWsDef, List.getElem_take, List.getElem_drop]
          exact getElem_eq_getD pb.xWs 0#64
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi xjOff) hxjBound) rfl
        rw [hget]; exact hX ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩
      have hgb := getElem_eq_getD betaWs 0#64 hjBeta rfl
      have hbjF : f64IsFinite (betaWs[j3.toNat]'hjBeta) = true :=
        hgb.symm ▸ hBetaFin ⟨j3.toNat, hjLt3⟩
      have hgbj : f64ValRat (betaWs[j3.toNat]'hjBeta) = β ⟨j3.toNat, hjLt3⟩ := by rw [hgb]
      have hxBd : ∀ idx : Fin P.n, (P.X idx ⟨j3.toNat, hjLt3⟩).abs ≤ Reg.M_X :=
        fun idx => Reg.hX idx ⟨j3.toNat, hjLt3⟩
      have hbBd : (β ⟨j3.toNat, hjLt3⟩).abs ≤ Reg.M_β := by
        have ⟨hl, hh⟩ := hBoxFeas ⟨j3.toNat, hjLt3⟩; have ⟨hlB, hhB⟩ := Reg.hbox ⟨j3.toNat, hjLt3⟩
        rw [rat_abs_le_iff] at hlB hhB ⊢
        exact ⟨Rat.le_trans hlB.1 hl, Rat.le_trans hh hhB.2⟩
      have hCT : ColTierHyp P β Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat ps.n
          (betaWs[j3.toNat]'hjBeta) xjWs :=
        ⟨hPn, hPnLt64, hjLt3, hnnzM, hxjWsL, Reg.hMy, Reg.hMX, Reg.hMβ, Reg.hNoOverflow.2.1,
          Reg.hNoOverflow.1, Reg.hNoOverflow.2.2.1, hxjGet, hbjF, hgbj, hxBd, hbBd⟩
      apply wp_unroll_group; intro Jtail hJtail0
      have hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
          k.toNat ≤ P.n → PrimalResColComp P β Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat k.toNat
            rW aW →
          (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
          Jtail (k, ()) m' := by
        intro k0 rW0 aW0 m0 hk0Le hCol0 hm0
        apply hJtail0 (k0, ()) m0
        exact hTail j3 nnz (betaWs[j3.toNat]'hjBeta) xjPtr k0 xjWs rW0 aW0 R_in m0 Jcol hCT
          hnnzLe3 hnnz1 hk0Le hCol0 hm0 fun rWt aWt m3b hDone hm3b => by
            have hmBack : (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
                array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_l3) m3b := by
              rw [hRinDef] at hm3b; exact puRes_slice_exit hSliceEq hm3b
            exact hJcolOk (nnz + 1#64) rWt aWt m3b hDone hmBack
      clear hJtail0
      refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
      · exact hT1 j3 nnz _ xjPtr xjWs rWs3 aWs3 R_in m3 Jtail hCT
          (primalResColComp_of_outer hOut3) hmIn0 hJtail
      · fsteps_straight; apply wp_unroll_group; intro Jt2 hJt2
        have hJtail2 : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
            k.toNat ≤ P.n → PrimalResColComp P β Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat k.toNat
              rW aW →
            (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
            Jt2 (k, ()) m' := fun k0 rW0 aW0 m0 hk0 hCol0 hm0 =>
          hJt2 (k0, ()) m0 <| by fsteps_straight; exact hJtail k0 rW0 aW0 m0 hk0 hCol0 hm0
        clear hJt2
        refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
        · exact hT2 j3 nnz _ xjPtr xjWs rWs3 aWs3 R_in m3 Jt2 hCT
            (primalResColComp_of_outer hOut3) hmIn0 hJtail2
        · exact hT3 j3 nnz _ xjPtr xjWs rWs3 aWs3 R_in m3 Jt2 hCT
            (primalResColComp_of_outer hOut3) hmIn0 hJtail2
    · fsteps_straight
      have hbjF := hBetaFin ⟨j3.toNat, hjLt3⟩
      have hgb := getElem_eq_getD betaWs 0#64 hjBeta rfl
      have hbj0 : β ⟨j3.toNat, hjLt3⟩ = 0 := by
        by_cases h0 : β ⟨j3.toNat, hjLt3⟩ = 0; · exact h0
        · exfalso; have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr h0
          rw [hgb] at hbjEq0; exact Bool.false_ne_true (hbjEq0.symm.trans h1)
      exact hJcolOk nnz rWs3 aWs3 m3 (primalResOuterComp_step_zero hjLt3 hOut3 hbj0) hm3
  · fsteps_straight
    have hj3Eq : j3.toNat = P.p := Nat.le_antisymm hjLe3 (hPp ▸ hjGe30)
    have hOutFull : PrimalResOuterComp P β Reg.M_y Reg.M_X Reg.M_β P.p nnz.toNat rWs3 aWs3 := by
      rwa [hj3Eq] at hOut3
    exact hFit j3 nnz rWs3 aWs3 m3 hOutFull (puMem_join_res hm3)

private theorem pu_init_slice_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs0 aWs0 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mem : Mem 64}
    {kRes : Val i64 → Val i64 → Val i64 → Expr Val Cont [.bool]}
    (hPn : ps.n.toNat = P.n) (hyL : pb.yWs.length = P.n)
    (hY : ∀ i : Fin P.n, f64IsFinite (pb.yWs.getD i.val 0#64) = true ∧
      f64ValRat (pb.yWs.getD i.val 0#64) = P.y i)
    (hrWs0L : rWs0.length = P.n) (haWs0L : aWs0.length = P.n)
    (hmUnf : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs0 aWs0 out0 R mem)
    (hRes : ∀ (rWs aWs : List (BitVec 64)) (ml : Mem 64),
      PrimalResOuterComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
        Reg.M_y Reg.M_X Reg.M_β 0 0 rWs aWs →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R ml →
      wp Γ Q X (kRes ps.n ps.p aPtr) ml) :
    wp Γ Q X (puInitSlice probPtr work2nPtr kRes ps.n ps.p aPtr) mem := by
  unfold puInitSlice
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let pHdr := PuProbHdr probPtr ps
  let R_l2 := PuInitRest betaPtr outPtr ps pb betaWs out0 R
  have hmL2 : (array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs0 ⋆ array64 aPtr aWs0 ⋆
      (pHdr ⋆ R_l2)) mem := puMem_split_init hmUnf
  clear hmUnf
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (i, ()) ml => i.toNat ≤ P.n ∧ ∃ rWs aWs : List (BitVec 64),
      rWs.length = P.n ∧ aWs.length = P.n ∧
      (array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ (pHdr ⋆ R_l2)) ml ∧
      ∀ k : Fin P.n, k.val < i.toNat →
        rWs.getD k.val 0#64 = pb.yWs.getD k.val 0#64 ∧
        aWs.getD k.val 0#64 = (pb.yWs.getD k.val 0#64) &&& ivAbsMask)
    (fun (i, ()) => P.n - i.toNat)
    (fun _ hJ2 => by
      fsteps_straight; exact hJ2 _ _ ⟨Nat.zero_le _, rWs0, aWs0, hrWs0L, haWs0L, hmL2,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun J2 (i, ()) ml hinv2 ih2 => ?_)
  clear hmL2; rcases hinv2 with ⟨hiLe, rWs, aWs, hrL, haL, hml, hinit⟩
  refine wp_jnz_ult (fun hiLt0 => ?_) (fun hiGe0 => ?_)
  · have hiLt : i.toNat < P.n := hPn ▸ hiLt0
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_max hiLt P.hn.2
    fsteps_straight
    have hLdY : loadVal ml i64 (probPtr + 32#64) = some ps.pY :=
      loadVal_array64 (i := 4) (by dsimp only [List.length]; decide) (sep4_to4 hml)
    refine wp_ld hLdY ?_; fsteps_straight
    refine wp_ld (ldF_0 ps.pY i.toNat (bv64_addr_idx8 _ i) hml (hyL.symm ▸ hiLt)) ?_
    fsteps_straight
    refine stF_1 work2nPtr i.toNat (pb.yWs[i.toNat]'(hyL.symm ▸ hiLt)) (bv64_addr_idx8 _ i) hml
      (hrL.symm ▸ hiLt) fun _ hmr => ?_; fsteps_straight
    refine stF_2 aPtr i.toNat ((pb.yWs[i.toNat]'(hyL.symm ▸ hiLt)) &&& ivAbsMask)
      (bv64_addr_idx8 _ i) hmr (haL.symm ▸ hiLt) fun _ hma => ?_; fsteps_straight
    refine ih2 (i + 1#64, ()) _ (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
      ⟨hi1.symm ▸ hiLt, _, _, by rw [List.length_set, hrL], by rw [List.length_set, haL],
       hma, fun k hk => ?_⟩
    rw [hi1] at hk
    by_cases hki : k.val = i.toNat
    · rw [hki, getD_set_self rWs i.toNat _ 0#64 (hrL.symm ▸ hiLt),
        getD_set_self aWs i.toNat _ 0#64 (haL.symm ▸ hiLt),
        getElem_eq_getD pb.yWs 0#64 (hyL.symm ▸ hiLt) rfl]
      exact ⟨rfl, rfl⟩
    · rw [getD_set_ne rWs i.toNat k.val _ 0#64 hki, getD_set_ne aWs i.toNat k.val _ 0#64 hki]
      exact hinit k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hki)
  · fsteps_straight
    have hiEq : i.toNat = P.n := Nat.le_antisymm hiLe (hPn ▸ hiGe0)
    have hInitAll : PrimalResOuterComp P β Reg.M_y Reg.M_X Reg.M_β 0 0 rWs aWs :=
      primalResOuterComp_of_init hrL haL hY Reg.hy (fun k => hinit k (hiEq.symm ▸ k.isLt))
    exact hRes rWs aWs ml hInitAll (puMem_join_init hml)

private theorem pu_box_slice_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {betaWs w2nWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mem : Mem 64}
    {kInit : Val i64 → Val i64 → Val i64 → Expr Val Cont [.bool]}
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p) (hw2nL : w2nWs.length = 2 * P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hm : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) mem)
    (hInit : ∀ (aPtr : BitVec 64) (rWs0 aWs0 : List (BitVec 64)),
      work2nPtr + BitVec.ofNat 64 (8 * P.n) = aPtr →
      rWs0.length = P.n → aWs0.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs0 aWs0 out0 R mem →
      wp Γ Q X (kInit ps.n ps.p aPtr) mem) :
    wp Γ Q X (puBoxSlice probPtr betaPtr work2nPtr outPtr kInit) mem := by
  unfold puBoxSlice
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hloL, hhiL, _, _, _, hC,
    _, _⟩
  let rWs0 : List (BitVec 64) := w2nWs.take P.n; let aWs0 : List (BitVec 64) := w2nWs.drop P.n
  have hnLeW2 : P.n ≤ w2nWs.length := hw2nL.symm ▸ Nat.le_mul_of_pos_left P.n (by decide : 0 < 2)
  have hrWs0L : rWs0.length = P.n := List.length_take_of_le hnLeW2
  have haWs0L : aWs0.length = P.n := by
    dsimp only [aWs0]; rw [List.length_drop, hw2nL, Nat.two_mul, Nat.add_sub_cancel]
  have hmUnf0 : PuMem probPtr betaPtr work2nPtr (work2nPtr + ps.n * 8#64) outPtr ps pb
      betaWs rWs0 aWs0 out0 R mem := puMem_of_probMem hPn hnLeW2 hm
  clear hm
  obtain ⟨⟨_, hmProb⟩, ⟨_, hmBeta⟩, ⟨_, hmLo⟩, ⟨_, hmHi⟩⟩ := puMem_beta_lo_hi hmUnf0
  have hLdN : loadVal mem i64 probPtr = some ps.n := by
    simpa [BitVec.add_zero] using
      loadVal_array64 (i := 0) (by dsimp only [List.length]; decide) hmProb
  have hLdP : loadVal mem i64 (probPtr + 8#64) = some ps.p :=
    loadVal_array64 (i := 1) (by dsimp only [List.length]; decide) hmProb
  have hLdLo : loadVal mem i64 (probPtr + 64#64) = some ps.pLo :=
    loadVal_array64 (i := 8) (by dsimp only [List.length]; decide) hmProb
  have hLdHi : loadVal mem i64 (probPtr + 72#64) = some ps.pHi :=
    loadVal_array64 (i := 9) (by dsimp only [List.length]; decide) hmProb
  clear hmProb
  fsteps_straight; refine wp_ld hLdN ?_; fsteps_straight; refine wp_ld hLdP ?_; fsteps_straight
  generalize haPtrDef : work2nPtr + ps.n * 8#64 = aPtr at hmUnf0 ⊢
  have haPtrEq : work2nPtr + BitVec.ofNat 64 (8 * P.n) = aPtr :=
    (addr_mul8 work2nPtr ps.n P.n hPn).symm.trans haPtrDef
  refine wp_loop_inv_same (ts := [i64]) (fun (j, ()) => j.toNat ≤ P.p)
    (fun (j, ()) => P.p - j.toNat)
    (fun _ hJb => by fsteps_straight; exact hJb _ (Nat.zero_le _))
    (fun Jb (j, ()) _ ihB => ?_)
  refine wp_jnz_ult (fun hjLt0 => ?_) (fun _ => ?_)
  · have hjLt : j.toNat < P.p := hPp ▸ hjLt0
    have hjBeta : j.toNat < betaWs.length := hbetaL.symm ▸ hjLt
    have hjLo : j.toNat < pb.loWs.length := hloL.symm ▸ hjLt
    have hjHi : j.toNat < pb.hiWs.length := hhiL.symm ▸ hjLt
    let cF : Fin P.p := ⟨j.toNat, hjLt⟩
    have hgb := getElem_eq_getD betaWs 0#64 hjBeta rfl
    have hglo := getElem_eq_getD pb.loWs 0#64 hjLo rfl
    have hghi := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
    have hbf : f64IsFinite (betaWs[j.toNat]'hjBeta) = true := hgb.symm ▸ hBetaFin cF
    have hCj := hC cF
    have hloDec := hCj.2.2.2.2.2.2.1; rw [hlo cF] at hloDec
    have hhiDec := hCj.2.2.2.2.2.2.2; rw [hhi cF] at hhiDec
    obtain ⟨hloF, hloV⟩ := decodeLoBound_some_fin hloDec
    obtain ⟨hhiF, hhiV⟩ := decodeHiBound_some_fin hhiDec
    have hleLo : fcmpLeaf .le .d (pb.loWs[j.toNat]'hjLo) (betaWs[j.toNat]'hjBeta) = true := by
      rw [hglo, hgb, fcmpLeaf_eq_rat_le hloF (hBetaFin cF), hloV]; exact (hBoxFeas cF).1
    have hleHi : fcmpLeaf .le .d (betaWs[j.toNat]'hjBeta) (pb.hiWs[j.toNat]'hjHi) = true := by
      rw [hgb, hghi, fcmpLeaf_eq_rat_le (hBetaFin cF) hhiF, hhiV]; exact (hBoxFeas cF).2
    fsteps_straight
    refine wp_ld (ldF betaPtr j.toNat (bv64_addr_idx8 _ j) hmBeta hjBeta) ?_
    fsteps_straight; apply wp_unroll_group; intro _ _
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun hbfNF => ?_)
    · fsteps_straight; refine wp_ld hLdLo ?_; fsteps_straight
      refine wp_ld (ldF ps.pLo j.toNat (bv64_addr_idx8 _ j) hmLo hjLo) ?_
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun hloGt => ?_)
      · fsteps_straight; refine wp_ld hLdHi ?_; fsteps_straight
        refine wp_ld (ldF ps.pHi j.toNat (bv64_addr_idx8 _ j) hmHi hjHi) ?_
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun hhiGt => ?_)
        · fsteps_straight
          have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_max hjLt P.hp.2
          exact ihB (j + 1#64, ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
            (by dsimp only; rw [hj1]; exact hjLt)
        · exact Bool.noConfusion (hleHi.symm.trans hhiGt)
      · exact Bool.noConfusion (hleLo.symm.trans hloGt)
    · exact False.elim (not_iv_is_finite_false hbf (bne_eq_false_iff_eq.mp hbfNF))
  · exact hInit aPtr rWs0 aWs0 haPtrEq hrWs0L haWs0L hmUnf0

/-- Shared residual + fit completeness WP for `bwen_primal_upper` parameterized by the regularizer
continuation `puRegSub` (reused verbatim by BOTH Tier-1 `P.ng = 0` and Tier-2 `P.ng > 0`!). -/
public theorem bwen_primal_upper_comp_wp_cont {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    {probPtr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs w2nWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) mem)
    (hVal : ValidatedProb ps pb P)
    (hbetaL : betaWs.length = P.p) (hw2nL : w2nWs.length = 2 * P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hRegK : ∀ (j3 r2_hi : BitVec 64) (rWs3 aWs3 : List (BitVec 64))
      (outJ : BwenCertOutStruct) (mJoin : Mem 64),
      rWs3.length = P.n → aWs3.length = P.n → f64IsFinite r2_hi = true →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      normSq (B.res β) ≤ f64ValRat r2_hi →
      f64ValRat r2_hi ≤ normSq (B.res β) +
        (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
        (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64 →
      PuMem probPtr betaPtr work2nPtr (work2nPtr + BitVec.ofNat 64 (8 * P.n)) outPtr ps pb
        betaWs rWs3 aWs3 outJ R mJoin →
      wp Γ Q X (puRegSub probPtr betaPtr outPtr j3 r2_hi) mJoin) :
    Func.wp Γ bwen_primal_upper_body (probPtr, betaPtr, work2nPtr, outPtr, ()) mem Q X := by
  have hRegH : PuRegWp Γ Q X probPtr betaPtr work2nPtr (work2nPtr + BitVec.ofNat 64 (8 * P.n))
      outPtr ps pb P loVal hiVal hlo hhi hcurv Reg betaWs R := hRegK
  clear hRegK
  have hVal0 := hVal
  rcases hVal with ⟨hPn, _, _, _, _, _, _, _, _, _, _, _, hyL, _, _, _, _, _, _, _, hY, _, _, _⟩
  change wp Γ Q X (puBoxSlice probPtr betaPtr work2nPtr outPtr (fun n p aPtr =>
    puInitSlice probPtr work2nPtr
      (fun n' p' aPtr' => puResSlice probPtr betaPtr n' p'
        (fun j3 nnz => puFitSub probPtr betaPtr work2nPtr outPtr n' aPtr' j3 nnz)
        (fun bj Jcol nnz1 xjPtr k0 => puColTailSub work2nPtr n' aPtr' bj Jcol nnz1 xjPtr k0)
        (fun bj xjPtr Jtail => puColTier1L1Slice work2nPtr n' aPtr' bj xjPtr
          (fun vbj k0 => puColTier1L2Sub work2nPtr n' aPtr' xjPtr Jtail vbj k0))
        (fun bj xjPtr Jtail => puColTier2L1Slice work2nPtr n' aPtr' bj xjPtr
          (fun vbj k0 => puColTier2L2Sub work2nPtr n' aPtr' xjPtr Jtail vbj k0))
        (fun bj xjPtr Jtail => puColTier3HeadSlice work2nPtr n' bj xjPtr Jtail
          (fun J3a k p0 p1 p2 p3 r0A1 r0A2 =>
            puColTier3RSlice work2nPtr aPtr' k p0 p1 p2 p3 r0A1 r0A2
              (fun a0A1 a0A2 => puColTier3ASub aPtr' J3a k p0 p1 p2 p3 a0A1 a0A2))))
      n p aPtr)) mem
  refine pu_box_slice_comp_wp hVal0 hbetaL hw2nL hBetaFin hBoxFeas hm
    fun aPtr rWs0 aWs0 haPtrEq hrWs0L haWs0L hmUnf => ?_
  refine pu_init_slice_comp_wp (Reg := Reg) hPn hyL hY hrWs0L haWs0L hmUnf
    fun rWs aWs ml hInitAll hml => ?_
  refine pu_res_slice_comp_wp (Reg := Reg) hVal0 hbetaL hBetaFin hBoxFeas hInitAll hml
    ?_ ?_ ?_ ?_ ?_
  · intro j3 nnz bj xjPtr k0 xjWs rW0 aW0 R_in m0 Jcol hCT hnnzLe3 hnnz1 hk0Le hCol0 hm0 hJcol
    exact pu_col_tail_comp_wp hCT hnnzLe3 hnnz1 hk0Le hCol0 hm0 hJcol
  · intro j3 nnz bj xjPtr xjWs rWs3 aWs3 R_in m3 Jtail hCT hCol0 hmIn0 hJtail
    exact pu_col_tier1_l1_comp_wp hCT hCol0 hmIn0 fun k rW aW m' hkLe hkMod hCol hm' =>
      pu_col_tier1_l2_comp_wp hCT hkLe hkMod hCol hm' hJtail
  · intro j3 nnz bj xjPtr xjWs rWs3 aWs3 R_in m3 Jtail hCT hCol0 hmIn0 hJtail
    exact pu_col_tier2_l1_comp_wp hCT hCol0 hmIn0 fun k rW aW m' hkLe hkMod hCol hm' =>
      pu_col_tier2_l2_comp_wp hCT hkLe hkMod hCol hm' hJtail
  · intro j3 nnz bj xjPtr xjWs rWs3 aWs3 R_in m3 Jtail hCT hCol0 hmIn0 hJtail
    exact pu_col_tier3_comp_wp hCT hCol0 hmIn0 hJtail
  · intro j3 nnz rWs3 aWs3 m3 hOutFull hm4
    have hrL3 := hOutFull.2.2.1; have haL3 := hOutFull.2.2.2.1
    exact pu_fit_comp_wp_cont (Reg := Reg) hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
      hVal0 hBoxFeas hOutFull hm4 fun r2_hi outJ mJoin hr2F hr2Lo hr2Ub hmJ =>
        hRegH j3 r2_hi rWs3 aWs3 outJ mJoin hrL3 haL3 hr2F hr2Lo hr2Ub (haPtrEq.symm ▸ hmJ)

#assert_std3 bwen_primal_upper_comp_wp_cont

/-- `bwen_primal_upper` satisfies `bwenPrimalUpperCompSpec` on Tier-1 finite-box problems
(`<= std3`, zero `sorry`). -/
public theorem bwen_primal_upper_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec) :
    ∀ xs m Q X, bwenPrimalUpperCompSpec xs m Q X →
      Func.wp Γ bwen_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, betaWs, w2nWs, out0, R,
      hm, hVal, hNg0, hbetaL, hw2nL, hBetaFin, hBoxFeas, hQ⟩
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hPBoxFeas : P.BoxFeas β :=
    (P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv β).mp hBoxFeas
  exact bwen_primal_upper_comp_wp_cont (Reg := Reg) hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
    hm hVal hbetaL hw2nL hBetaFin hBoxFeas fun j3 r2_hi rWs3 aWs3 outJ mJoin hr3 ha3 hr2F hr2Lo
      hr2Ub hmJ =>
    pu_reg_comp_wp (Reg := Reg) hAddHi hMulHi hVal hNg0 hbetaL hr3 ha3 hBetaFin hBoxFeas hr2F
      hr2Lo hr2Ub hmJ fun rWs aWs pHi m' hrL haL hm' ⟨hpF, hLo, hUb⟩ => by
        have hNorm : ∃ sβ : Fin P.effNg →
            Rat, P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat pHi := by
          let sβ : Fin P.effNg → Rat :=
            fun g => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) + 1
          have hNB : P.NormBounds β sβ := fun g => by
            have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
              (f := fun j => ratSq (β j)) (fun j _ _ => ratSq_nonneg (β j))
            dsimp only [sβ]
            let a := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))
            have ha0 : 0 ≤ a := hnn
            have ha1 : 0 ≤ a + 1 := Rat.add_nonneg ha0 (by decide)
            have ha2 : 0 ≤ a * a := Rat.mul_nonneg ha0 ha0
            have hsq : a ≤ ratSq (a + 1) := by
              unfold ratSq
              rw [Rat.add_mul, Rat.mul_add, Rat.one_mul, Rat.mul_one, Rat.add_assoc]
              have h1 : a ≤ a + (a + 1) := by
                have h := Rat.add_le_add_left (c := a).mpr ha1; rwa [Rat.add_zero] at h
              have h2 : a + (a + 1) ≤ a * a + (a + (a + 1)) := by
                have h := Rat.add_le_add_right (c := a + (a + 1)).mpr ha2
                rwa [Rat.zero_add] at h
              exact Rat.le_trans h1 h2
            exact ⟨ha1, hsq⟩
          have hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0 := fun g =>
            Or.inl ((hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hNg0).2.2 g).1
          have hEq := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen β sβ
          exact ⟨sβ, hNB, hEq ▸ hLo⟩
        refine hQ (rWs ++ aWs) { outJ with P_hi := pHi } m'
          (by rw [List.length_append, hrL, haL, Nat.two_mul])
          (probMem_of_puMem hrL rfl hm') hpF hPBoxFeas hNorm hLo hUb

#assert_std3 bwen_primal_upper_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalComp
