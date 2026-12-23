/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProgram
import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProofsCommon
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.Linarith.LfkProofsBn`: `LcnfC0BigNum` Helper WP Proofs for `LFK1`

Proves:
- Multi-limb slot & flat-workspace split/unsplit helpers (`split_bn_work`, `unsplit_bn_work`,
  `eq_of_cmpResult64_zero`, `limbsVal_pos_of_trimLenLoop_ne_zero`, `limbSlot_splice`)
- `lfk_bn_add_acc_wp`
- `lfk_accum_hyp_bn_wp`
- `lfk_check_eq_bn_wp`
(`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 0. Linear-Size Separation & WP Combinators -/

private theorem wp_ret_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {c : BitVec 64} {m : Mem 64}
    (h : Q (c, ()) m) : wp Γ Q X (.ret (Arg.imm c, ())) m := by rw [wp_ret]; exact h

private theorem wp_ret_var {Γ : Env} {Q : Post [i64]} {X : XPost} {v : BitVec 64} {m : Mem 64}
    (h : Q (v, ()) m) : wp Γ Q X (.ret (Arg.var v, ())) m := by rw [wp_ret]; exact h

private theorem wp_jump0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Cont []} {m : Mem 64} (h : k () m) : wp Γ Q X (.jump k ()) m := by
  rw [wp_jump]; exact h

private theorem wp_jump1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Cont [i64]} {a : Arg Val i64} {m : Mem 64} (h : k (a.val, ()) m) :
    wp Γ Q X (.jump k (a, ())) m := by rw [wp_jump]; exact h

private theorem sep_rc (X A B : Mem 64 → Prop) : X ⋆ A ⋆ B = X ⋆ B ⋆ A := by
  rw [sep_assoc, sep_comm A B, ← sep_assoc]

private theorem sep_f3 (A B C : Mem 64 → Prop) : A ⋆ B ⋆ C = C ⋆ A ⋆ B := by
  rw [sep_comm, ← sep_assoc]

private theorem sep_f4 (A B C D : Mem 64 → Prop) : A ⋆ B ⋆ C ⋆ D = D ⋆ A ⋆ B ⋆ C := by
  rw [sep_comm, ← sep_assoc, ← sep_assoc]

private theorem sep_f5 (A B C D E : Mem 64 → Prop) : A ⋆ B ⋆ C ⋆ D ⋆ E = E ⋆ A ⋆ B ⋆ C ⋆ D := by
  rw [sep_comm, ← sep_assoc, ← sep_assoc, ← sep_assoc]

private theorem sep_f6 (A B C D E F : Mem 64 → Prop) :
    A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F = F ⋆ A ⋆ B ⋆ C ⋆ D ⋆ E := by
  rw [sep_comm, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc]

private theorem sep_f7 (A B C D E F G : Mem 64 → Prop) :
    A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G = G ⋆ A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F := by
  rw [sep_comm, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc]

private theorem sep_f8 (A B C D E F G H : Mem 64 → Prop) :
    A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H = H ⋆ A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G := by
  rw [sep_comm, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc]

private theorem sep_f9 (A B C D E F G H I : Mem 64 → Prop) :
    A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I = I ⋆ A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H := by
  rw [sep_comm, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc,
    ← sep_assoc]

private theorem sep_swap23 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (A ⋆ C ⋆ (B ⋆ R)) m := by
  rw [sep_rc A B C, sep_assoc (A ⋆ C) B R] at h; exact h

private theorem sep_swap23_back {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ C ⋆ (B ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := by
  rw [← sep_assoc (A ⋆ C) B R, sep_rc A C B] at h; exact h

private theorem sep_slice_in {A1 A2 A3 L P S R : Mem 64 → Prop} {m : Mem 64}
    (h : ((A1 ⋆ A2 ⋆ A3) ⋆ L ⋆ P ⋆ S ⋆ R) m) : (A2 ⋆ P ⋆ S ⋆ (A1 ⋆ A3 ⋆ L ⋆ R)) m := by
  rw [sep_f6 A1 A2 A3 L P S, sep_f6 S A1 A2 A3 L P, sep_f4 P S A1 A2,
    sep_assoc (A2 ⋆ P ⋆ S), sep_assoc (A2 ⋆ P ⋆ S), sep_assoc (A2 ⋆ P ⋆ S)] at h; exact h

private theorem sep_slice_out {A1 A2 A3 L P S R : Mem 64 → Prop} {m : Mem 64}
    (h : (A2 ⋆ P ⋆ S ⋆ (A1 ⋆ A3 ⋆ L ⋆ R)) m) : ((A1 ⋆ A2 ⋆ A3) ⋆ L ⋆ P ⋆ S ⋆ R) m := by
  rw [← sep_assoc (A2 ⋆ P ⋆ S), ← sep_assoc (A2 ⋆ P ⋆ S), ← sep_assoc (A2 ⋆ P ⋆ S),
    ← sep_f4 P S A1 A2, ← sep_f6 S A1 A2 A3 L P, ← sep_f6 A1 A2 A3 L P S] at h; exact h

private theorem sep10_head {A1 A2 A3 A4 A5 A6 A7 A8 A9 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ R) m) :
    (A1 ⋆ (A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ R)) m := by
  rw [sep_assoc A1, sep_assoc A1, sep_assoc A1, sep_assoc A1, sep_assoc A1,
    sep_assoc A1, sep_assoc A1, sep_assoc A1] at h; exact h

private theorem sep10_cf_pre {T W Po Ne Pl Nl Cf Pr Sm R : Mem 64 → Prop} {m : Mem 64}
    (h : (T ⋆ W ⋆ Po ⋆ Ne ⋆ Pl ⋆ Nl ⋆ Cf ⋆ Pr ⋆ Sm ⋆ R) m) :
    (Cf ⋆ (W ⋆ Pr ⋆ (T ⋆ Po ⋆ Ne ⋆ Pl ⋆ Nl ⋆ Sm ⋆ R))) m := by
  rw [sep_f8 T W Po Ne Pl Nl Cf Pr, sep_f3 Pr T W, sep_f8 W Pr T Po Ne Pl Nl Cf,
    sep_assoc (Cf ⋆ W ⋆ Pr), sep_assoc (Cf ⋆ W ⋆ Pr), sep_assoc (Cf ⋆ W ⋆ Pr),
    sep_assoc (Cf ⋆ W ⋆ Pr), sep_assoc (Cf ⋆ W ⋆ Pr), sep_assoc (Cf ⋆ W ⋆ Pr),
    sep_assoc Cf W Pr, sep_assoc Cf (W ⋆ Pr)] at h; exact h

private theorem sep10_cf_mul {Cf W Pr X : Mem 64 → Prop} {m : Mem 64}
    (h : (Cf ⋆ (W ⋆ Pr ⋆ X)) m) : (W ⋆ Cf ⋆ Pr ⋆ X) m := by
  rw [← sep_assoc Cf (W ⋆ Pr) X, ← sep_assoc Cf W Pr, sep_comm Cf W] at h; exact h

private theorem sep10_cf_post {T W Po Ne Pl Nl Cf Pr Sm R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ Cf ⋆ Pr ⋆ (T ⋆ Po ⋆ Ne ⋆ Pl ⋆ Nl ⋆ Sm ⋆ R)) m) :
    (T ⋆ W ⋆ Po ⋆ Ne ⋆ Pl ⋆ Nl ⋆ Cf ⋆ Pr ⋆ Sm ⋆ R) m := by
  rw [sep_comm W Cf, ← sep_assoc (Cf ⋆ W ⋆ Pr), ← sep_assoc (Cf ⋆ W ⋆ Pr),
    ← sep_assoc (Cf ⋆ W ⋆ Pr), ← sep_assoc (Cf ⋆ W ⋆ Pr), ← sep_assoc (Cf ⋆ W ⋆ Pr),
    ← sep_assoc (Cf ⋆ W ⋆ Pr), ← sep_f8 W Pr T Po Ne Pl Nl Cf, ← sep_f3 Pr T W,
    ← sep_f8 T W Po Ne Pl Nl Cf Pr] at h; exact h

private theorem sep10_pos {T W Po Ne Pl Nl Cf Pr Sm R : Mem 64 → Prop} {m : Mem 64}
    (h : (T ⋆ W ⋆ Po ⋆ Ne ⋆ Pl ⋆ Nl ⋆ Cf ⋆ Pr ⋆ Sm ⋆ R) m) :
    (Po ⋆ Pl ⋆ Pr ⋆ Sm ⋆ (T ⋆ W ⋆ Ne ⋆ Nl ⋆ Cf ⋆ R)) m := by
  rw [sep_f9 T W Po Ne Pl Nl Cf Pr Sm, sep_f9 Sm T W Po Ne Pl Nl Cf Pr,
    sep_f7 Pr Sm T W Po Ne Pl, sep_f6 Pl Pr Sm T W Po,
    sep_assoc (Po ⋆ Pl ⋆ Pr ⋆ Sm), sep_assoc (Po ⋆ Pl ⋆ Pr ⋆ Sm),
    sep_assoc (Po ⋆ Pl ⋆ Pr ⋆ Sm), sep_assoc (Po ⋆ Pl ⋆ Pr ⋆ Sm),
    sep_assoc (Po ⋆ Pl ⋆ Pr ⋆ Sm)] at h; exact h

private theorem sep10_pos_back {T W Po Ne Pl Nl Cf Pr Sm R : Mem 64 → Prop} {m : Mem 64}
    (h : (Po ⋆ Pl ⋆ Pr ⋆ Sm ⋆ (T ⋆ W ⋆ Ne ⋆ Nl ⋆ Cf ⋆ R)) m) :
    (T ⋆ W ⋆ Po ⋆ Ne ⋆ Pl ⋆ Nl ⋆ Cf ⋆ Pr ⋆ Sm ⋆ R) m := by
  rw [← sep_assoc (Po ⋆ Pl ⋆ Pr ⋆ Sm), ← sep_assoc (Po ⋆ Pl ⋆ Pr ⋆ Sm),
    ← sep_assoc (Po ⋆ Pl ⋆ Pr ⋆ Sm), ← sep_assoc (Po ⋆ Pl ⋆ Pr ⋆ Sm),
    ← sep_assoc (Po ⋆ Pl ⋆ Pr ⋆ Sm), ← sep_f6 Pl Pr Sm T W Po, ← sep_f7 Pr Sm T W Po Ne Pl,
    ← sep_f9 Sm T W Po Ne Pl Nl Cf Pr, ← sep_f9 T W Po Ne Pl Nl Cf Pr Sm] at h; exact h

private theorem sep10_neg {T W Po Ne Pl Nl Cf Pr Sm R : Mem 64 → Prop} {m : Mem 64}
    (h : (T ⋆ W ⋆ Po ⋆ Ne ⋆ Pl ⋆ Nl ⋆ Cf ⋆ Pr ⋆ Sm ⋆ R) m) :
    (Ne ⋆ Nl ⋆ Pr ⋆ Sm ⋆ (T ⋆ W ⋆ Po ⋆ Pl ⋆ Cf ⋆ R)) m := by
  rw [sep_f9 T W Po Ne Pl Nl Cf Pr Sm, sep_f9 Sm T W Po Ne Pl Nl Cf Pr,
    sep_f8 Pr Sm T W Po Ne Pl Nl, sep_f7 Nl Pr Sm T W Po Ne,
    sep_assoc (Ne ⋆ Nl ⋆ Pr ⋆ Sm), sep_assoc (Ne ⋆ Nl ⋆ Pr ⋆ Sm),
    sep_assoc (Ne ⋆ Nl ⋆ Pr ⋆ Sm), sep_assoc (Ne ⋆ Nl ⋆ Pr ⋆ Sm),
    sep_assoc (Ne ⋆ Nl ⋆ Pr ⋆ Sm)] at h; exact h

private theorem sep10_neg_back {T W Po Ne Pl Nl Cf Pr Sm R : Mem 64 → Prop} {m : Mem 64}
    (h : (Ne ⋆ Nl ⋆ Pr ⋆ Sm ⋆ (T ⋆ W ⋆ Po ⋆ Pl ⋆ Cf ⋆ R)) m) :
    (T ⋆ W ⋆ Po ⋆ Ne ⋆ Pl ⋆ Nl ⋆ Cf ⋆ Pr ⋆ Sm ⋆ R) m := by
  rw [← sep_assoc (Ne ⋆ Nl ⋆ Pr ⋆ Sm), ← sep_assoc (Ne ⋆ Nl ⋆ Pr ⋆ Sm),
    ← sep_assoc (Ne ⋆ Nl ⋆ Pr ⋆ Sm), ← sep_assoc (Ne ⋆ Nl ⋆ Pr ⋆ Sm),
    ← sep_assoc (Ne ⋆ Nl ⋆ Pr ⋆ Sm), ← sep_f7 Nl Pr Sm T W Po Ne, ← sep_f8 Pr Sm T W Po Ne Pl Nl,
    ← sep_f9 Sm T W Po Ne Pl Nl Cf Pr, ← sep_f9 T W Po Ne Pl Nl Cf Pr Sm] at h; exact h

private theorem sep_cmp_slots {P1 P2 P3 N1 N2 N3 Pl Nl R : Mem 64 → Prop} {m : Mem 64}
    (h : ((P1 ⋆ P2 ⋆ P3) ⋆ (N1 ⋆ N2 ⋆ N3) ⋆ Pl ⋆ Nl ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (P2 ⋆ N2 ⋆ F) m := by
  rw [← sep_assoc (P1 ⋆ P2 ⋆ P3) (N1 ⋆ N2) N3, ← sep_assoc (P1 ⋆ P2 ⋆ P3) N1 N2,
    sep_f5 P1 P2 P3 N1 N2, sep_f3 N2 P1 P2, sep_assoc (P2 ⋆ N2), sep_assoc (P2 ⋆ N2),
    sep_assoc (P2 ⋆ N2), sep_assoc (P2 ⋆ N2), sep_assoc (P2 ⋆ N2), sep_assoc (P2 ⋆ N2)] at h
  exact ⟨_, h⟩

/-! ## 1. Pure Multi-Limb, Slot & Pointer Helpers -/

private theorem bn_work_lt_2p58 {nv cap : Nat} (hnv : nv ≤ 0x100000) (hcap : cap ≤ 1026) :
    2 * (nv * cap) + 2 * nv + 2 + 2 * cap < 2 ^ 58 := by
  have h1 : nv * cap ≤ 0x100000 * 1026 := Nat.mul_le_mul hnv hcap
  have h2 : 2 * (nv * cap) + 2 * nv + 2 + 2 * cap ≤
      2 * (0x100000 * 1026) + 2 * 0x100000 + 2 + 2 * 1026 :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 h1)
      (Nat.mul_le_mul_left 2 hnv)) 2) (Nat.mul_le_mul_left 2 hcap)
  exact Nat.lt_of_le_of_lt h2 (by decide)

private theorem eq_of_cmpResult64_zero {x y : Nat} (h : cmpResult64 x y = 0#64) : x = y := by
  unfold cmpResult64 at h
  rcases Nat.lt_trichotomy x y with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte] at h; exact absurd h (by decide)
  · rfl
  · have hn : ¬ x < y := Nat.not_lt_of_gt hgt
    simp only [hn, hgt, ↓reduceIte] at h; exact absurd h (by decide)

private theorem limbsVal_append (xs ys : List (BitVec 64)) :
    limbsVal (xs ++ ys) = limbsVal xs + 2 ^ (64 * xs.length) * limbsVal ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
      limbsVal, Nat.zero_add]
  | cons x rest ih =>
    simp only [List.cons_append, limbsVal, ih, List.length_cons]
    have hpow : 2 ^ (64 * (rest.length + 1)) = 2 ^ 64 * 2 ^ (64 * rest.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (64 * rest.length) 64, Nat.pow_add]
    rw [hpow, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]

public theorem limbsVal_pos_of_trimLenLoop_ne_zero (xs : List (BitVec 64)) :
    ∀ n, n ≤ xs.length → trimLenLoop xs n ≠ 0 → 0 < limbsVal (xs.take n) := by
  intro n
  induction n with
  | zero => intro _ hne; exact absurd rfl hne
  | succ k ih =>
    intro hle hne
    unfold trimLenLoop at hne
    have hk : k < xs.length := hle
    rw [List.take_succ_eq_append_getElem hk, limbsVal_append]
    by_cases hz : xs[k]! == 0#64
    · simp only [hz, ↓reduceIte] at hne
      exact Nat.lt_of_lt_of_le (ih (Nat.le_of_lt hk) hne) (Nat.le_add_right _ _)
    · have hne0 : xs[k]'hk ≠ 0#64 := fun heq => hz (by rw [getElem!_pos xs k hk, heq]; rfl)
      have hpos : 0 < (xs[k]'hk).toNat :=
        Nat.pos_of_ne_zero (fun h0 => hne0 (BitVec.eq_of_toNat_eq h0))
      have h1 : limbsVal [xs[k]'hk] = (xs[k]'hk).toNat := by
        simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
      rw [h1]
      exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos _) hpos) (Nat.le_add_left _ _)

private theorem limbSlot_splice (arr : List (BitVec 64)) (v accCap : Nat)
    (slot' : List (BitVec 64)) (hslot : slot'.length = accCap)
    (hlen : (v + 1) * accCap ≤ arr.length) (u : Nat) :
    limbSlot (arr.take (v * accCap) ++ slot' ++ arr.drop ((v + 1) * accCap)) u accCap =
      if u = v then slot' else limbSlot arr u accCap := by
  have hsucc : (v + 1) * accCap = v * accCap + accCap := Nat.succ_mul v accCap
  have hv_le : v * accCap ≤ arr.length :=
    Nat.le_trans (Nat.mul_le_mul_right accCap (Nat.le_succ v)) hlen
  have htk : (arr.take (v * accCap)).length = v * accCap := List.length_take_of_le hv_le
  have hlen1 : (arr.take (v * accCap) ++ slot').length = (v + 1) * accCap := by
    rw [List.length_append, htk, hslot, ← hsucc]
  unfold limbSlot
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, List.append_assoc]
    have hd : (arr.take (u * accCap) ++ (slot' ++ arr.drop ((u + 1) * accCap))).drop
        (arr.take (u * accCap)).length = slot' ++ arr.drop ((u + 1) * accCap) := List.drop_left
    rw [htk] at hd; rw [hd]
    have ht : (slot' ++ arr.drop ((u + 1) * accCap)).take slot'.length = slot' := List.take_left
    rwa [hslot] at ht
  · simp only [huv, ↓reduceIte]
    by_cases hlt : u < v
    · have hle : (u + 1) * accCap ≤ v * accCap := Nat.mul_le_mul_right accCap hlt
      have hus : (u + 1) * accCap = u * accCap + accCap := Nat.succ_mul u accCap
      have hule : u * accCap ≤ (arr.take (v * accCap)).length := by
        rw [htk]; exact Nat.mul_le_mul_right accCap (Nat.le_of_lt hlt)
      have hsub : accCap ≤ v * accCap - u * accCap :=
        Nat.le_sub_of_add_le (Nat.add_comm _ accCap ▸ hus ▸ hle)
      have hacc_le : accCap ≤ ((arr.take (v * accCap)).drop (u * accCap)).length := by
        rw [List.length_drop, htk]; exact hsub
      rw [List.append_assoc, List.drop_append_of_le_length hule,
        List.take_append_of_le_length hacc_le, List.drop_take, List.take_take,
        Nat.min_eq_left hsub]
    · have hge' : (v + 1) * accCap ≤ u * accCap :=
        Nat.mul_le_mul_right accCap (Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm huv))
      rw [List.drop_append, hlen1, List.drop_eq_nil_of_le (hlen1 ▸ hge'), List.nil_append,
        List.drop_drop, Nat.add_sub_cancel' hge']

private theorem array64_split_drop (p : BitVec 64) (ws : List (BitVec 64)) (off len : Nat)
    (hle : off + len ≤ ws.length) (hfit : 8 * ws.length ≤ 2 ^ 64) :
    array64 (p + BitVec.ofNat 64 (8 * off)) (ws.drop off) =
      (array64 (p + BitVec.ofNat 64 (8 * off)) ((ws.drop off).take len) ⋆
       array64 (p + BitVec.ofNat 64 (8 * (off + len))) (ws.drop (off + len))) := by
  have hdrop_len : len ≤ (ws.drop off).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm off len ▸ hle)
  have hdrop_fit : 8 * (ws.drop off).length ≤ 2 ^ 64 := by
    rw [List.length_drop]; exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.sub_le _ _)) hfit
  have hs := array64_split (p + BitVec.ofNat 64 (8 * off)) (ws.drop off) len hdrop_len hdrop_fit
  have haddr : p + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * len) =
      p + BitVec.ofNat 64 (8 * (off + len)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ← Nat.add_mod, Nat.mul_add]
  rwa [List.drop_drop, haddr] at hs

/-- Split flat `work` array into the 9 disjoint slices used by `lfk_accum_bn`. -/
public theorem split_bn_work (workPtr : BitVec 64) (wws : List (BitVec 64))
    (nVars accCap : Nat) (hneed : 2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap ≤ wws.length)
    (hfit : 8 * wws.length ≤ 2 ^ 64) :
    let nvCap := nVars * accCap
    let s0 := wws.take nvCap
    let s1 := (wws.drop nvCap).take nvCap
    let s2 := (wws.drop (2 * nvCap)).take nVars
    let s3 := (wws.drop (2 * nvCap + nVars)).take nVars
    let s4 := (wws.drop (2 * nvCap + 2 * nVars)).take 1
    let s5 := (wws.drop (2 * nvCap + 2 * nVars + 1)).take 1
    let s6 := (wws.drop (2 * nvCap + 2 * nVars + 2)).take accCap
    let s7 := (wws.drop (2 * nvCap + 2 * nVars + 2 + accCap)).take accCap
    let s8 := wws.drop (2 * nvCap + 2 * nVars + 2 + 2 * accCap)
    array64 workPtr wws =
      (array64 workPtr s0 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) s1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) s2 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) s3 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) s4 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))) s5 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) s6 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))) s7 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCap))) s8) := by
  dsimp only
  let nvCap := nVars * accCap
  have hb7 : 2 * nvCap + 2 * nVars + 2 + accCap + accCap ≤ wws.length := by
    rw [Nat.add_assoc (2 * nvCap + 2 * nVars + 2) accCap accCap, ← Nat.two_mul]; exact hneed
  have hb6 := Nat.le_trans (Nat.le_add_right _ accCap) hb7
  have hb5 : 2 * nvCap + 2 * nVars + 1 + 1 ≤ wws.length := by
    rw [Nat.add_assoc (2 * nvCap + 2 * nVars) 1 1]; exact Nat.le_trans (Nat.le_add_right _ _) hb6
  have hb4 := Nat.le_trans (Nat.le_add_right _ 1) hb5
  have hb3 : 2 * nvCap + nVars + nVars ≤ wws.length := by
    rw [Nat.add_assoc (2 * nvCap) nVars nVars, ← Nat.two_mul]
    exact Nat.le_trans (Nat.le_add_right _ 1) hb4
  have hb2 := Nat.le_trans (Nat.le_add_right _ nVars) hb3
  have hb1 : nvCap + nvCap ≤ wws.length := by
    rw [← Nat.two_mul]; exact Nat.le_trans (Nat.le_add_right _ nVars) hb2
  have hb0 : nvCap ≤ wws.length := Nat.le_trans (Nat.le_add_right nvCap nvCap) hb1
  have h0 := array64_split workPtr wws nvCap hb0 hfit
  have h1 := array64_split_drop workPtr wws nvCap nvCap hb1 hfit
  have h2 := array64_split_drop workPtr wws (2 * nvCap) nVars hb2 hfit
  have h3 := array64_split_drop workPtr wws (2 * nvCap + nVars) nVars hb3 hfit
  have h4 := array64_split_drop workPtr wws (2 * nvCap + 2 * nVars) 1 hb4 hfit
  have h5 := array64_split_drop workPtr wws (2 * nvCap + 2 * nVars + 1) 1 hb5 hfit
  have h6 := array64_split_drop workPtr wws (2 * nvCap + 2 * nVars + 2) accCap hb6 hfit
  have h7 := array64_split_drop workPtr wws (2 * nvCap + 2 * nVars + 2 + accCap) accCap hb7 hfit
  rw [Nat.two_mul nvCap |>.symm] at h1
  rw [Nat.add_assoc (2 * nvCap) nVars nVars, ← Nat.two_mul nVars] at h3
  rw [Nat.add_assoc (2 * nvCap + 2 * nVars) 1 1] at h5
  rw [Nat.add_assoc (2 * nvCap + 2 * nVars + 2) accCap accCap, ← Nat.two_mul accCap] at h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]; simp only [sep_assoc]; rfl

private theorem array64_append_off (p : BitVec 64) (a b : List (BitVec 64)) (off len : Nat)
    (ha : a.length = len) (hfit : 8 * (a.length + b.length) ≤ 2 ^ 64) :
    (array64 (p + BitVec.ofNat 64 (8 * off)) a ⋆
      array64 (p + BitVec.ofNat 64 (8 * (off + len))) b) =
      array64 (p + BitVec.ofNat 64 (8 * off)) (a ++ b) := by
  have hle : len ≤ (a ++ b).length := by rw [List.length_append, ha]; exact Nat.le_add_right _ _
  have hs := array64_split (p + BitVec.ofNat 64 (8 * off)) (a ++ b) len hle
    (List.length_append (as := a) (bs := b) ▸ hfit)
  have haddr : p + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * len) =
      p + BitVec.ofNat 64 (8 * (off + len)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ← Nat.add_mod, Nat.mul_add]
  rw [← ha, List.take_left, List.drop_left, ha, haddr] at hs
  exact hs.symm

/-- Reassemble the 9 disjoint `work` slices back into `array64 workPtr wws'`. -/
public theorem unsplit_bn_work (workPtr : BitVec 64)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 : List (BitVec 64)) (nVars accCap : Nat)
    (h0 : s0.length = nVars * accCap) (h1 : s1.length = nVars * accCap)
    (h2 : s2.length = nVars) (h3 : s3.length = nVars)
    (h4 : s4.length = 1) (h5 : s5.length = 1)
    (h6 : s6.length = accCap) (h7 : s7.length = accCap)
    (hfit : 8 * (s0.length + s1.length + s2.length + s3.length + s4.length + s5.length +
      s6.length + s7.length + s8.length) ≤ 2 ^ 64) :
    let wws' := s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8
    let nvCap := nVars * accCap
    (array64 workPtr s0 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) s1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) s2 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) s3 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) s4 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))) s5 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) s6 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))) s7 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCap))) s8) =
      array64 workPtr wws' := by
  dsimp only
  let nvCap := nVars * accCap
  have hf : ∀ k, k ≤ s0.length + s1.length + s2.length + s3.length + s4.length + s5.length +
      s6.length + s7.length + s8.length → 8 * k ≤ 2 ^ 64 :=
    fun _ hk => Nat.le_trans (Nat.mul_le_mul_left 8 hk) hfit
  have h1l : (s0 ++ s1).length = 2 * nvCap := by rw [List.length_append, h0, h1, ← Nat.two_mul]
  have h2l : (s0 ++ s1 ++ s2).length = 2 * nvCap + nVars := by rw [List.length_append, h1l, h2]
  have h3l : (s0 ++ s1 ++ s2 ++ s3).length = 2 * nvCap + 2 * nVars := by
    rw [List.length_append, h2l, h3, Nat.add_assoc, ← Nat.two_mul]
  have h4l : (s0 ++ s1 ++ s2 ++ s3 ++ s4).length = 2 * nvCap + 2 * nVars + 1 := by
    rw [List.length_append, h3l, h4]
  have h5l : (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).length = 2 * nvCap + 2 * nVars + 2 := by
    rw [List.length_append, h4l, h5, Nat.add_assoc]
  have h6l : (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6).length =
      2 * nvCap + 2 * nVars + 2 + accCap := by rw [List.length_append, h5l, h6]
  have h7l : (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7).length =
      2 * nvCap + 2 * nVars + 2 + 2 * accCap := by
    rw [List.length_append, h6l, h7, Nat.add_assoc, ← Nat.two_mul]
  have hle8 : s0.length + s1.length + s2.length + s3.length + s4.length + s5.length +
      s6.length + s7.length + s8.length ≤ s0.length + s1.length + s2.length + s3.length +
      s4.length + s5.length + s6.length + s7.length + s8.length := Nat.le_refl _
  have hle7 := Nat.le_trans (Nat.le_add_right _ _) hle8
  have hle6 := Nat.le_trans (Nat.le_add_right _ _) hle7
  have hle5 := Nat.le_trans (Nat.le_add_right _ _) hle6
  have hle4 := Nat.le_trans (Nat.le_add_right _ _) hle5
  have hle3 := Nat.le_trans (Nat.le_add_right _ _) hle4
  have hle2 := Nat.le_trans (Nat.le_add_right _ _) hle3
  have hle1 := Nat.le_trans (Nat.le_add_right _ _) hle2
  have h00 : workPtr = workPtr + BitVec.ofNat 64 (8 * 0) := (BitVec.add_zero workPtr).symm
  have j1 := array64_append_off workPtr s0 s1 0 nvCap h0 (hf _ hle1)
  have j2 := array64_append_off workPtr (s0 ++ s1) s2 0 (2 * nvCap) h1l
    (hf _ (by rw [List.length_append]; exact hle2))
  have j3 := array64_append_off workPtr (s0 ++ s1 ++ s2) s3 0 (2 * nvCap + nVars) h2l
    (hf _ (by simp only [List.length_append]; exact hle3))
  have j4 := array64_append_off workPtr (s0 ++ s1 ++ s2 ++ s3) s4 0 (2 * nvCap + 2 * nVars) h3l
    (hf _ (by simp only [List.length_append]; exact hle4))
  have j5 := array64_append_off workPtr (s0 ++ s1 ++ s2 ++ s3 ++ s4) s5 0
    (2 * nvCap + 2 * nVars + 1) h4l (hf _ (by simp only [List.length_append]; exact hle5))
  have j6 := array64_append_off workPtr (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5) s6 0
    (2 * nvCap + 2 * nVars + 2) h5l (hf _ (by simp only [List.length_append]; exact hle6))
  have j7 := array64_append_off workPtr (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6) s7 0
    (2 * nvCap + 2 * nVars + 2 + accCap) h6l (hf _ (by simp only [List.length_append]; exact hle7))
  have j8 := array64_append_off workPtr (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7) s8 0
    (2 * nvCap + 2 * nVars + 2 + 2 * accCap) h7l
    (hf _ (by simp only [List.length_append]; exact hle8))
  simp only [Nat.zero_add, ← h00] at j1 j2 j3 j4 j5 j6 j7 j8
  rw [j1, j2, j3, j4, j5, j6, j7, j8]

/-! ## 2. `lfk_bn_add_acc_wp` -/

/-- `lfk_bn_add_acc` satisfies `lfkBnAddAccSpec`. -/
public theorem lfk_bn_add_acc_wp (Γ : Env)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, lfkBnAddAccSpec xs m Q X → Func.wp Γ lfk_bn_add_acc_body xs m Q X := by
  rintro ⟨accPtr, accLen, accCap, prodPtr, prodLen, sumPtr, ⟨⟩⟩ mem Q X
    ⟨accWs, prodWs, sumWs, R, hm, haccl, hsuml, hlenLe, hplenLe, hplenFit, hcapFit, hQ⟩
  change BitVec 64 at accPtr accLen accCap prodPtr prodLen sumPtr
  dsimp only [Func.wp, lfk_bn_add_acc_body]
  fjoin_tup (fun (mv : Tup Val [i64]) m' => m' = mem ∧
    mv.1.toNat = max accLen.toNat prodLen.toNat)
  · rintro ⟨mv, ⟨⟩⟩ m1 ⟨hm1, hmv⟩; subst m1
    change BitVec 64 at mv
    dsimp only at hmv
    refine wp_step_add_i64 (wp_jnz_ugt
      (fun _ => wp_ret_imm (hQ 18446744073709551615#64 accWs sumWs mem rfl rfl hm
        (fun h => absurd rfl h)))
      fun hfit => ?_)
    have hmax58 : max accLen.toNat prodLen.toNat < 2 ^ 58 :=
      Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt hlenLe hcapFit, hplenFit⟩
    have hmv1 : (mv + 1).toNat = mv.toNat + 1 :=
      bv64_add1_toNat mv (Nat.lt_trans (Nat.succ_lt_succ (hmv ▸ hmax58)) (by decide))
    have hm1_le : max accLen.toNat prodLen.toNat + 1 ≤ accCap.toNat := by
      have h1 : (mv + 1).toNat ≤ accCap.toNat := hfit
      rwa [hmv1, hmv] at h1
    refine call_step_vs hAdd (accPtr, accLen, prodPtr, prodLen, sumPtr, ())
      ⟨accWs, prodWs, sumWs, R, haccl.symm ▸ hlenLe, hplenLe,
        hsuml.symm ▸ hm1_le,
        Nat.lt_trans (Nat.succ_lt_succ hmax58) (by decide : 2 ^ 58 + 1 < 2 ^ 64), hm,
        fun sumWs' m2 hsl' htn hval hm2 => ?_⟩
    let tn := limbLenNat (limbsVal (accWs.take accLen.toNat) +
      limbsVal (prodWs.take prodLen.toNat))
    have htn_cap : tn ≤ accCap.toNat := hsuml ▸ htn
    have htn_eq : (BitVec.ofNat 64 tn).toNat = tn := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt htn_cap (Nat.lt_trans hcapFit (by decide)))]
    refine call_step_vs hCopy (accPtr, sumPtr, BitVec.ofNat 64 tn, ())
      ⟨accWs, sumWs', array64 prodPtr prodWs ⋆ R,
        by rw [htn_eq, haccl]; exact htn_cap,
        by rw [htn_eq, hsl', hsuml]; exact htn_cap, sep_swap23 hm2,
        fun m3 hm3_raw => wp_ret_var ?_⟩
    let accWs' := sumWs'.take tn ++ accWs.drop tn
    have hm3 : (array64 accPtr accWs' ⋆ array64 prodPtr prodWs ⋆
        array64 sumPtr sumWs' ⋆ R) m3 := by
      rw [htn_eq] at hm3_raw; exact sep_swap23_back hm3_raw
    have hsl_tn : tn ≤ sumWs'.length := hsl' ▸ htn
    have htk : accWs'.take tn = sumWs'.take tn := by
      have hl : (sumWs'.take tn).length = tn := List.length_take_of_le hsl_tn
      have h1 : (sumWs'.take tn ++ accWs.drop tn).take (sumWs'.take tn).length =
          sumWs'.take tn := List.take_left
      rwa [hl] at h1
    have hlen' : accWs'.length = accWs.length := by
      rw [List.length_append, List.length_take_of_le hsl_tn, List.length_drop,
        Nat.add_sub_cancel' (haccl.symm ▸ htn_cap)]
    exact hQ (BitVec.ofNat 64 tn) accWs' sumWs' m3 hlen' hsl' hm3
      fun _ => ⟨htn_eq.symm ▸ htn_cap, by rw [htn_eq, htk, hval]⟩
  · intro ⟨Jm, ⟨⟩⟩ hJm
    exact wp_jnz_ugt
      (fun hgt => wp_jump1 (hJm (accLen, ()) mem ⟨rfl, (Nat.max_eq_left (Nat.le_of_lt hgt)).symm⟩))
      (fun hle => wp_jump1 (hJm (prodLen, ()) mem ⟨rfl, (Nat.max_eq_right hle).symm⟩))

/-- Shared helper for updating either the `pos` or `neg` multi-limb accumulator slot `v` in
`lfk_accum_hyp_bn` via `lfk_bn_add_acc` followed by storing the updated limb length. -/
private theorem lfk_bn_update_side {Γ : Env}
    (hAddAcc : Γ.Has "lfk_bn_add_acc" lfkBnAddAccSpec)
    {Q : Post [i64]} {X : XPost} {m_mul : Mem 64}
    {arrPtr lenPtr prodPtr sumPtr accPtr lenElemPtr : BitVec 64}
    {accCapBv plenBv : BitVec 64} {v nVars accCap : Nat}
    {arrWs lenWs prodWs sumWs : List (BitVec 64)} {RF : Mem 64 → Prop}
    {prodVal : Nat}
    (hv_lt : v < nVars) (hcapEq : accCapBv.toNat = accCap) (hcapLe : accCap ≤ 1026)
    (harrl : arrWs.length = nVars * accCap) (hlenl : lenWs.length = nVars)
    (hprodl : prodWs.length = accCap) (hsuml : sumWs.length = accCap)
    (hcurLe : (lenWs.getD v 0#64).toNat ≤ accCap)
    (hplenLe : plenBv.toNat ≤ accCap)
    (hprodVal : limbsVal (prodWs.take plenBv.toNat) = prodVal)
    (haccPtr : accPtr = arrPtr + BitVec.ofNat 64 (8 * (v * accCap)))
    (hlenElemPtr : lenElemPtr = lenPtr + BitVec.ofNat 64 (8 * v))
    (hfit : 8 * (nVars * accCap) ≤ 2 ^ 64)
    (hm : (array64 arrPtr arrWs ⋆ array64 lenPtr lenWs ⋆ array64 prodPtr prodWs ⋆
      array64 sumPtr sumWs ⋆ RF) m_mul)
    (hFail : ∀ arr1 sum1 m1, arr1.length = nVars * accCap → sum1.length = accCap →
      (array64 arrPtr arr1 ⋆ array64 lenPtr lenWs ⋆ array64 prodPtr prodWs ⋆
        array64 sumPtr sum1 ⋆ RF) m1 → Q (0#64, ()) m1)
    (k : Cont [])
    (hK : ∀ arr1 len1 sum1 m2,
      arr1.length = nVars * accCap → len1.length = nVars → sum1.length = accCap →
      (array64 arrPtr arr1 ⋆ array64 lenPtr len1 ⋆ array64 prodPtr prodWs ⋆
        array64 sumPtr sum1 ⋆ RF) m2 →
      (len1.getD v 0#64).toNat ≤ accCap ∧
      (∀ u, u ≠ v → len1.getD u 0#64 = lenWs.getD u 0#64) ∧
      bnSlotVal arr1 len1 v accCap = bnSlotVal arrWs lenWs v accCap + prodVal ∧
      (∀ u, u ≠ v → bnSlotVal arr1 len1 u accCap = bnSlotVal arrWs lenWs u accCap) →
      k () m2) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lfk_bn_add_acc"
        (Arg.var accPtr, Arg.var (lenWs[v]'(hlenl ▸ hv_lt)), Arg.var accCapBv,
         Arg.var prodPtr, Arg.var plenBv, Arg.var sumPtr, PUnit.unit)
        fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
              args := (Arg.var p.fst, Arg.imm 18446744073709551615, PUnit.unit) }
            fun p_1 =>
              Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                (Expr.store (t := i64) (Arg.var p.fst) (Arg.var lenElemPtr)
                  (Expr.jump k PUnit.unit))) m_mul := by
  have hv_cap_le : (v + 1) * accCap ≤ arrWs.length := harrl ▸ Nat.mul_le_mul_right accCap hv_lt
  have hsucc : (v + 1) * accCap = v * accCap + accCap := Nat.succ_mul v accCap
  have hvc_le : v * accCap ≤ arrWs.length :=
    Nat.le_trans (Nat.mul_le_mul_right accCap (Nat.le_succ v)) hv_cap_le
  have hvc_plus : v * accCap + accCap ≤ arrWs.length := hsucc ▸ hv_cap_le
  have hsl := array64_slice arrPtr arrWs (v * accCap) accCap hvc_plus (harrl.symm ▸ hfit)
  let slot := (arrWs.drop (v * accCap)).take accCap
  have hslot_len : slot.length = accCap := take_drop_length arrWs (v * accCap) accCap hvc_plus
  rw [hsl] at hm
  have hplen_lt58 : plenBv.toNat < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hplenLe hcapLe) (by decide : 1026 < 2 ^ 58)
  have hcap_lt58 : accCapBv.toNat < 2 ^ 58 :=
    hcapEq ▸ Nat.lt_of_le_of_lt hcapLe (by decide : 1026 < 2 ^ 58)
  rw [haccPtr]
  refine call_step_vs hAddAcc
    (arrPtr + BitVec.ofNat 64 (8 * (v * accCap)), lenWs[v]'(hlenl ▸ hv_lt),
      accCapBv, prodPtr, plenBv, sumPtr, ())
    ⟨slot, prodWs, sumWs, _, sep_slice_in hm, hcapEq ▸ hslot_len,
      hcapEq ▸ hsuml, by rw [hcapEq, lfk_getElem_getD0]; exact hcurLe,
      hprodl.symm ▸ hplenLe, hplen_lt58, hcap_lt58,
      fun nl slot' sum1 m_add hsl' hsm' hm_add_raw hrc => ?_⟩
  have hsl'' : slot'.length = accCap := hslot_len ▸ hsl'
  have hsm'' : sum1.length = accCap := hsuml ▸ hsm'
  have htk : (arrWs.take (v * accCap)).length = v * accCap := List.length_take_of_le hvc_le
  have hsum_len : (arrWs.take (v * accCap)).length + slot'.length +
      (arrWs.drop ((v + 1) * accCap)).length = nVars * accCap := by
    rw [htk, hsl'', ← hsucc, List.length_drop, Nat.add_sub_cancel' hv_cap_le, harrl]
  have ha := array64_unslice arrPtr (arrWs.take (v * accCap)) slot'
    (arrWs.drop ((v + 1) * accCap)) (hsum_len ▸ hfit)
  rw [htk, hsl'', ← hsucc] at ha
  let arr1 := arrWs.take (v * accCap) ++ slot' ++ arrWs.drop ((v + 1) * accCap)
  have harr1l : arr1.length = nVars * accCap := by
    dsimp only [arr1]; rw [List.length_append, List.length_append]; exact hsum_len
  have hm_add : (array64 arrPtr arr1 ⋆ array64 lenPtr lenWs ⋆ array64 prodPtr prodWs ⋆
      array64 sumPtr sum1 ⋆ RF) m_add := by
    have hm_add' := sep_slice_out (hsucc ▸ hm_add_raw)
    rwa [ha] at hm_add'
  refine wp_jnz_eq (fun _ => wp_ret_imm (hFail arr1 sum1 m_add harr1l hsm'' hm_add)) fun hne => ?_
  obtain ⟨hnl_le_raw, hnl_val_raw⟩ := hrc hne
  have hnl_le : nl.toNat ≤ accCap := hcapEq ▸ hnl_le_raw
  have hnl_val : limbsVal (slot'.take nl.toNat) = bnSlotVal arrWs lenWs v accCap + prodVal := by
    rwa [hprodVal, lfk_getElem_getD0] at hnl_val_raw
  have hv_len : v < lenWs.length := hlenl ▸ hv_lt
  rw [hlenElemPtr]
  refine wp_store_array64 (i := v) rfl hv_len (Common.sep4_2 hm_add) fun m2 hm2 => wp_jump0 ?_
  refine hK arr1 (lenWs.set v nl) sum1 m2 harr1l (by rw [List.length_set, hlenl]) hsm''
    (Common.sep4_2_back hm2) ⟨?_, fun u hu => getD_set_ne lenWs v u nl 0#64 hu, ?_, ?_⟩
  · rw [getD_set_self lenWs v nl 0#64 hv_len]; exact hnl_le
  · unfold bnSlotVal
    rw [limbSlot_splice arrWs v accCap slot' hsl'' hv_cap_le v]
    simp only [↓reduceIte, getD_set_self lenWs v nl 0#64 hv_len]; exact hnl_val
  · intro u hne_u; unfold bnSlotVal
    rw [limbSlot_splice arrWs v accCap slot' hsl'' hv_cap_le u]
    simp only [hne_u, ↓reduceIte, getD_set_ne lenWs v u nl 0#64 hne_u]

/-! ## 3. `lfk_accum_hyp_bn_wp` -/

private theorem lfk_bn_hyp_meta_ptrs (workPtr metaWord wdesc : BitVec 64)
    {nVars accCap wlimbs : Nat} {wneg : BitVec 64}
    (hnvDef : nVars = metaWord.toNat % 2 ^ 32)
    (hcapDef : accCap = metaWord.toNat / 2 ^ 32)
    (hwnDef : wneg = wdesc &&& 1#64)
    (hwlDef : wlimbs = wdesc.toNat / 2)
    (hnvLe : nVars ≤ 0x100000) (hcapLe : accCap ≤ 1026) :
    let nvCap := nVars * accCap
    let negPtr := workPtr + BitVec.ofNat 64 (8 * nvCap)
    let plenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))
    let nlenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))
    let coeffPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))
    let prodPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))
    let sumPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))
    (metaWord &&& (4294967295 : BitVec 64)).toNat = nVars ∧
    (metaWord >>> 32).toNat = accCap ∧
    (wneg = 0#64 ∨ wneg = 1#64) ∧
    (wdesc >>> 1).toNat = wlimbs ∧
    nvCap ≤ 0x100000 * 1026 ∧
    workPtr + (metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> 32) * 8 = negPtr ∧
    workPtr + (2 : BitVec 64) *
      ((metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> 32)) * 8 = plenPtr ∧
    plenPtr + (metaWord &&& (4294967295 : BitVec 64)) * 8 = nlenPtr ∧
    nlenPtr + (metaWord &&& (4294967295 : BitVec 64)) * 8 = coeffPtr ∧
    coeffPtr + (2 : BitVec 64) * 8 = prodPtr ∧
    prodPtr + (metaWord >>> 32) * 8 = sumPtr := by
  subst hnvDef hcapDef hwnDef hwlDef
  intro nvCap negPtr plenPtr nlenPtr coeffPtr prodPtr sumPtr
  have hnvBv : (metaWord &&& (4294967295 : BitVec 64)).toNat = metaWord.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_and, show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have hcapBv : (metaWord >>> 32).toNat = metaWord.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hwneg_eq : (wdesc &&& 1#64) = 0#64 ∨ (wdesc &&& 1#64) = 1#64 := by
    have h1 : (wdesc &&& 1#64).toNat = wdesc.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide]
      exact Nat.and_two_pow_sub_one_eq_mod _ 1
    exact (Nat.mod_two_eq_zero_or_one wdesc.toNat).imp
      (fun h => BitVec.eq_of_toNat_eq (h1.trans h))
      (fun h => BitVec.eq_of_toNat_eq (h1.trans h))
  have hwlimbsBv : (wdesc >>> 1).toNat = wdesc.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hnvCap_le : nvCap ≤ 0x100000 * 1026 := Nat.mul_le_mul hnvLe hcapLe
  have hlt58 := bn_work_lt_2p58 hnvLe hcapLe
  have hnv_lt58 : metaWord.toNat % 2 ^ 32 < 2 ^ 58 := Nat.lt_of_le_of_lt hnvLe (by decide)
  have hcap_lt58 : metaWord.toNat / 2 ^ 32 < 2 ^ 58 := Nat.lt_of_le_of_lt hcapLe (by decide)
  have hnvCap_bv :
      ((metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> 32)).toNat = nvCap := by
    rw [BitVec.toNat_mul, hnvBv, hcapBv,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hnvCap_le (by decide))]
  have h2nvCap_lt58 : 2 * nvCap < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 2)
      (Nat.le_add_right _ (2 * (metaWord.toNat / 2 ^ 32))))) hlt58
  have h2nvCap_bv : ((2 : BitVec 64) *
      ((metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> 32))).toNat = 2 * nvCap := by
    rw [BitVec.toNat_mul, hnvCap_bv, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans h2nvCap_lt58 (by decide))]
  have h2nv_nv_lt58 : 2 * nvCap + metaWord.toNat % 2 ^ 32 < 2 ^ 58 := by
    have h1 := Nat.le_add_right (2 * nvCap + metaWord.toNat % 2 ^ 32) (metaWord.toNat % 2 ^ 32)
    rw [Nat.add_assoc (2 * nvCap), ← Nat.two_mul] at h1
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ 2)
      (Nat.le_add_right _ (2 * (metaWord.toNat / 2 ^ 32))))) hlt58
  have h2nv_2nv_lt58 : 2 * nvCap + 2 * (metaWord.toNat % 2 ^ 32) < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 2)
      (Nat.le_add_right _ (2 * (metaWord.toNat / 2 ^ 32)))) hlt58
  have hcoeff_lt58 : 2 * nvCap + 2 * (metaWord.toNat % 2 ^ 32) + 2 < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ (2 * (metaWord.toNat / 2 ^ 32))) hlt58
  have h_nlen := addr_mul8_add workPtr (2 * nvCap + metaWord.toNat % 2 ^ 32)
    (metaWord &&& (4294967295 : BitVec 64)) (metaWord.toNat % 2 ^ 32) h2nv_nv_lt58 hnvBv hnv_lt58
  rw [show 2 * nvCap + metaWord.toNat % 2 ^ 32 + metaWord.toNat % 2 ^ 32 =
    2 * nvCap + 2 * (metaWord.toNat % 2 ^ 32) by rw [Nat.add_assoc, ← Nat.two_mul]] at h_nlen
  refine ⟨hnvBv, hcapBv, hwneg_eq, hwlimbsBv, hnvCap_le,
    addr_mul8 workPtr _ nvCap hnvCap_bv,
    addr_mul8 workPtr _ (2 * nvCap) h2nvCap_bv,
    addr_mul8_add workPtr (2 * nvCap) _ _ h2nvCap_lt58 hnvBv hnv_lt58, h_nlen,
    addr_mul8_add workPtr (2 * nvCap + 2 * (metaWord.toNat % 2 ^ 32)) 2 2 h2nv_2nv_lt58 rfl
      (by decide),
    addr_mul8_add workPtr (2 * nvCap + 2 * (metaWord.toNat % 2 ^ 32) + 2) _ _ hcoeff_lt58 hcapBv
      hcap_lt58⟩

private theorem accValBn_upd_side (isPos : Bool)
    (posWs1 negWs1 plenWs1 nlenWs1 posWs' negWs' plenWs' nlenWs' : List (BitVec 64))
    (v nVars accCap prodVal : Nat) (prodSign : Int)
    (hsgn : prodSign = if isPos then (prodVal : Int) else -(prodVal : Int))
    (hupd : ∀ u < nVars,
      if isPos then
        negWs1 = negWs' ∧ nlenWs1 = nlenWs' ∧
        (plenWs1.getD u 0#64).toNat ≤ accCap ∧ (nlenWs'.getD u 0#64).toNat ≤ accCap ∧
        bnSlotVal posWs1 plenWs1 v accCap = bnSlotVal posWs' plenWs' v accCap + prodVal ∧
        (u ≠ v → bnSlotVal posWs1 plenWs1 u accCap = bnSlotVal posWs' plenWs' u accCap)
      else
        posWs1 = posWs' ∧ plenWs1 = plenWs' ∧
        (plenWs'.getD u 0#64).toNat ≤ accCap ∧ (nlenWs1.getD u 0#64).toNat ≤ accCap ∧
        bnSlotVal negWs1 nlenWs1 v accCap = bnSlotVal negWs' nlenWs' v accCap + prodVal ∧
        (u ≠ v → bnSlotVal negWs1 nlenWs1 u accCap = bnSlotVal negWs' nlenWs' u accCap)) :
    ∀ u < nVars,
      (plenWs1.getD u 0#64).toNat ≤ accCap ∧ (nlenWs1.getD u 0#64).toNat ≤ accCap ∧
      accValBn posWs1 negWs1 plenWs1 nlenWs1 u accCap =
        accValBn posWs' negWs' plenWs' nlenWs' u accCap + (if v = u then prodSign else 0) := by
  intro u hu
  have h := hupd u hu
  cases isPos
  · simp only [Bool.false_eq_true, ↓reduceIte] at h hsgn
    rcases h with ⟨rfl, rfl, hpl, hnl, hslot_eq, hslot_ne⟩
    refine ⟨hpl, hnl, ?_⟩
    by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]; unfold accValBn
      rw [hslot_eq, hsgn, Int.natCast_add]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
    · simp only [Ne.symm huv, ↓reduceIte, Int.add_zero]; unfold accValBn; rw [hslot_ne huv]
  · simp only [↓reduceIte] at h hsgn
    rcases h with ⟨rfl, rfl, hpl, hnl, hslot_eq, hslot_ne⟩
    refine ⟨hpl, hnl, ?_⟩
    by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]; unfold accValBn
      rw [hslot_eq, hsgn, Int.natCast_add]; simp only [Int.sub_eq_add_neg]
      exact Int.add_right_comm _ _ _
    · simp only [Ne.symm huv, ↓reduceIte, Int.add_zero]; unfold accValBn; rw [hslot_ne huv]

private theorem lfk_bn_accum_side_step {Γ : Env}
    (hAddAcc : Γ.Has "lfk_bn_add_acc" lfkBnAddAccSpec)
    {Q : Post [i64]} {X : XPost} {m_mul : Mem 64} {Jp : Cont []}
    {arrPtr lenPtr prodPtr sumPtr accPtr lenElemPtr prodPtrRaw sumPtrRaw accCapBv plenBv :
      BitVec 64}
    {v nVars accCap prodVal : Nat}
    {arrWs lenWs prodWs1 sumWs' : List (BitVec 64)} {RF : Mem 64 → Prop}
    (hv_lt : v < nVars) (hcapBv : accCapBv.toNat = accCap)
    (hcapLe : accCap ≤ 1026) (hnvCap_le : nVars * accCap ≤ 0x100000 * 1026)
    (harrl : arrWs.length = nVars * accCap) (hlenl : lenWs.length = nVars)
    (hpr1l : prodWs1.length = accCap) (hsuml' : sumWs'.length = accCap)
    (hcurLe : (lenWs.getD v 0#64).toNat ≤ accCap) (hplen_le : plenBv.toNat ≤ accCap)
    (hprod_val : limbsVal (prodWs1.take plenBv.toNat) = prodVal)
    (haccPtr : accPtr = arrPtr + BitVec.ofNat 64 (8 * (v * accCap)))
    (hlenPtr : lenElemPtr = lenPtr + BitVec.ofNat 64 (8 * v))
    (hptr_pr : prodPtrRaw = prodPtr) (hptr_sm : sumPtrRaw = sumPtr)
    (hm_side : (array64 arrPtr arrWs ⋆ array64 lenPtr lenWs ⋆
      array64 prodPtr prodWs1 ⋆ array64 sumPtr sumWs' ⋆ RF) m_mul)
    (hFail : ∀ arr1 sm1 m1, arr1.length = nVars * accCap → sm1.length = accCap →
      (array64 arrPtr arr1 ⋆ array64 lenPtr lenWs ⋆ array64 prodPtr prodWs1 ⋆
        array64 sumPtr sm1 ⋆ RF) m1 → Q (0#64, ()) m1)
    (hOk : ∀ arr1 len1 sm1 m2,
      arr1.length = nVars * accCap → len1.length = nVars → sm1.length = accCap →
      (array64 arrPtr arr1 ⋆ array64 lenPtr len1 ⋆ array64 prodPtr prodWs1 ⋆
        array64 sumPtr sm1 ⋆ RF) m2 →
      ((len1.getD v 0#64).toNat ≤ accCap ∧
       (∀ u, u ≠ v → len1.getD u 0#64 = lenWs.getD u 0#64) ∧
       bnSlotVal arr1 len1 v accCap = bnSlotVal arrWs lenWs v accCap + prodVal ∧
       (∀ u, u ≠ v → bnSlotVal arr1 len1 u accCap = bnSlotVal arrWs lenWs u accCap)) →
      Jp () m2) :
    wp Γ Q X (Expr.load i64 (Arg.var lenElemPtr) fun lv =>
      Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        "lfk_bn_add_acc"
        (Arg.var accPtr, Arg.var lv, Arg.var accCapBv, Arg.var prodPtrRaw,
         Arg.var plenBv, Arg.var sumPtrRaw, PUnit.unit)
        fun p => Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
            args := (Arg.var p.fst, Arg.imm 18446744073709551615, PUnit.unit) }
          fun p_1 => Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
            (Expr.store (t := i64) (Arg.var p.fst) (Arg.var lenElemPtr)
              (Expr.jump Jp PUnit.unit))) m_mul := by
  have hv_len : v < lenWs.length := hlenl ▸ hv_lt
  have hfit8 : 8 * (nVars * accCap) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul_left 8 hnvCap_le) (by decide)
  rw [hlenPtr, hptr_pr, hptr_sm]
  refine wp_load_array64 (i := v) rfl hv_len (Common.sep4_2 hm_side) ?_
  exact lfk_bn_update_side hAddAcc hv_lt hcapBv hcapLe harrl hlenl hpr1l hsuml'
    hcurLe hplen_le hprod_val haccPtr rfl hfit8 hm_side hFail Jp hOk

private theorem wp_mul_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (d.val + a.val * b.val * c.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, c, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (d, .var p2.1, ())) k) m :=
  wp_step_mul_i64 (wp_mul_add hk)

/-- `lfk_accum_hyp_bn` satisfies `lfkAccumHypBnSpec`. -/
public theorem lfk_accum_hyp_bn_wp (Γ : Env)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hAddAcc : Γ.Has "lfk_bn_add_acc" lfkBnAddAccSpec) :
    ∀ xs m Q X, lfkAccumHypBnSpec xs m Q X → Func.wp Γ lfk_accum_hyp_bn_body xs m Q X := by
  rintro ⟨termsPtr, nt, wptr, wdesc, workPtr, metaWord, ⟨⟩⟩ mem Q X
    ⟨ts, wWs, posWs, negWs, plenWs, nlenWs, coeffWs, prodWs, sumWs, R,
     hm, htsl, htfit, hwl, hwcap, hposl, hnegl, hplenl, hnlenl, hcoeffl, hprodl, hsuml,
     _hnvPos, hnvLe, _hcapGe, hcapLe, hlenOk, hQ⟩
  change BitVec 64 at termsPtr nt wptr wdesc workPtr metaWord
  let nVars := metaWord.toNat % 2 ^ 32
  let accCap := metaWord.toNat / 2 ^ 32
  let wneg := wdesc &&& 1#64
  let wlimbs := wdesc.toNat / 2
  let nvCap := nVars * accCap
  let negPtr := workPtr + BitVec.ofNat 64 (8 * nvCap)
  let plenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))
  let nlenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))
  let coeffPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))
  let prodPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))
  let sumPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))
  let terms := decodeTerms ts 0 nt.toNat
  have htmLen : terms.length = nt.toNat := decodeTerms_length ts 0 nt.toNat
  obtain ⟨hnvBv, hcapBv, hwneg_eq, hwlimbsBv, hnvCap_le, ha_neg, ha_plen, ha_nlen,
    ha_coeff, ha_prod, ha_sum⟩ :=
    lfk_bn_hyp_meta_ptrs workPtr metaWord wdesc rfl rfl rfl rfl hnvLe hcapLe
  dsimp only [Func.wp, lfk_accum_hyp_bn_body]
  refine wp_step_and_i64 (wp_step_lshr_i64 (wp_step_and_i64 (wp_step_lshr_i64
    (wp_step_mul_i64 (wp_mul_add (wp_mul_mul_add (wp_mul_add (wp_mul_add
      (wp_mul_add (wp_mul_add ?_))))))))))
  dsimp only [Arg.val]
  refine wp_loop_inv (ts := [i64])
    (fun xs ml => ∃ posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' : List (BitVec 64),
      xs.1.toNat ≤ nt.toNat ∧
      posWs'.length = nvCap ∧ negWs'.length = nvCap ∧
      plenWs'.length = nVars ∧ nlenWs'.length = nVars ∧
      coeffWs'.length = 1 ∧ prodWs'.length = accCap ∧ sumWs'.length = accCap ∧
      (array64 termsPtr ts ⋆ array64 wptr wWs ⋆ array64 workPtr posWs' ⋆ array64 negPtr negWs' ⋆
       array64 plenPtr plenWs' ⋆ array64 nlenPtr nlenWs' ⋆ array64 coeffPtr coeffWs' ⋆
       array64 prodPtr prodWs' ⋆ array64 sumPtr sumWs' ⋆ R) ml ∧
      (∀ tm ∈ terms.take xs.1.toNat, tm.var < nVars) ∧
      (∀ v < nVars,
        (plenWs'.getD v 0#64).toNat ≤ accCap ∧ (nlenWs'.getD v 0#64).toNat ≤ accCap ∧
        accValBn posWs' negWs' plenWs' nlenWs' v accCap =
          accValBn posWs negWs plenWs nlenWs v accCap +
            signedMag (limbsVal (wWs.take wlimbs)) wneg * termsCoeff (terms.take xs.1.toNat) v))
    (fun xs _ => nt.toNat - xs.1.toNat)
    (fun J hJ => wp_jump1 (hJ (0#64, ()) mem
      ⟨posWs, negWs, plenWs, nlenWs, coeffWs, prodWs, sumWs,
        Nat.zero_le _, hposl, hnegl, hplenl, hnlenl, hcoeffl, hprodl, hsuml, hm,
        (fun _ h => by
          rw [BitVec.toNat_zero, List.take_zero] at h; exact False.elim (List.not_mem_nil h)),
        fun v hv => ⟨(hlenOk v hv).1, (hlenOk v hv).2, by
          simp only [BitVec.toNat_zero, List.take_zero, termsCoeff, Int.mul_zero, Int.add_zero]⟩⟩))
    (fun J xs ml hi ih => ?_)
  rcases xs with ⟨t, ⟨⟩⟩
  change BitVec 64 at t
  rcases hi with ⟨posWs', negWs', plenWs', nlenWs', coeffWs', prodWs', sumWs',
    htl, hposl', hnegl', hplenl', hnlenl', hcoeffl', hprodl', hsuml', hml, hvars, hacc⟩
  refine wp_jnz_ult (fun ht_lt_nt => ?_) fun ht_ge => wp_ret_imm ?_
  · obtain ⟨_, ht1, _, _, htm_eq⟩ :=
      lfk_term_hdr_loads (termsPtr := termsPtr) (ml := ml) htsl htfit
        (BitVec.ult_iff_toNat_lt.mpr ht_lt_nt) (sep10_head hml)
    have ht_lt : t.toNat < terms.length := htmLen ▸ ht_lt_nt
    have h2t1_lt : 2 * t.toNat + 1 < ts.length := by
      rw [htsl]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * t.toNat + 1))
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 2 t.toNat).symm) (Nat.mul_le_mul_left 2 ht_lt_nt))
    have h2t_lt : 2 * t.toNat < ts.length := Nat.lt_trans (Nat.lt_succ_self _) h2t1_lt
    have h2t_bv : (2 * t).toNat = 2 * t.toNat :=
      bv64_mul2_toNat t (Nat.lt_trans h2t_lt (Nat.lt_trans htfit (by decide)))
    have h2t1_bv : (2 * t + 1).toNat = 2 * t.toNat + 1 :=
      h2t_bv ▸ bv64_add1_toNat (2 * t)
        (h2t_bv.symm ▸ Nat.lt_trans h2t1_lt (Nat.lt_trans htfit (by decide)))
    let vW := ts[2 * t.toNat]'h2t_lt
    let cW := ts[2 * t.toNat + 1]'h2t1_lt
    refine wp_mul_mul_add (wp_load_array64 (i := 2 * t.toNat)
      (by dsimp only [Arg.val]; exact addr_mul8 termsPtr (2 * t) (2 * t.toNat) h2t_bv)
      h2t_lt (sep10_head hml) ?_)
    refine wp_step_mul_i64 (wp_add_mul_add (wp_load_array64 (i := 2 * t.toNat + 1)
      (by dsimp only [Arg.val]; exact addr_mul8 termsPtr (2 * t + 1) (2 * t.toNat + 1) h2t1_bv)
      h2t1_lt (sep10_head hml) ?_))
    refine wp_jnz_uge (fun _ => wp_ret_imm (hQ 0#64 posWs' negWs' plenWs' nlenWs' coeffWs'
      prodWs' sumWs' ml hposl' hnegl' hplenl' hnlenl' hcoeffl' hprodl' hsuml' hml
      (fun h => absurd rfl h))) fun hv_lt_raw => ?_
    have hv_lt : vW.toNat < nVars := by
      change vW.toNat < metaWord.toNat % 2 ^ 32; rw [← hnvBv]; exact hv_lt_raw
    fjoin_tup (fun (_ : Tup Val []) m' =>
      ∃ posWs1 negWs1 plenWs1 nlenWs1 coeffWs1 prodWs1 sumWs1 : List (BitVec 64),
        posWs1.length = nvCap ∧ negWs1.length = nvCap ∧
        plenWs1.length = nVars ∧ nlenWs1.length = nVars ∧
        coeffWs1.length = 1 ∧ prodWs1.length = accCap ∧ sumWs1.length = accCap ∧
        (array64 termsPtr ts ⋆ array64 wptr wWs ⋆ array64 workPtr posWs1 ⋆
         array64 negPtr negWs1 ⋆ array64 plenPtr plenWs1 ⋆ array64 nlenPtr nlenWs1 ⋆
         array64 coeffPtr coeffWs1 ⋆ array64 prodPtr prodWs1 ⋆ array64 sumPtr sumWs1 ⋆ R) m' ∧
        (∀ u < nVars,
          (plenWs1.getD u 0#64).toNat ≤ accCap ∧ (nlenWs1.getD u 0#64).toNat ≤ accCap ∧
          accValBn posWs1 negWs1 plenWs1 nlenWs1 u accCap =
            accValBn posWs' negWs' plenWs' nlenWs' u accCap +
              (if vW.toNat = u then
                signedMag (limbsVal (wWs.take wlimbs)) wneg * cW.toInt else 0)))
    · rintro _ m' ⟨pos1, neg1, pl1, nl1, cf1, pr1, sm1,
          hp1, hn1, hpl1, hnl1, hcf1, hpr1, hsm1, hm', hupd⟩
      refine wp_step_add_i64 (wp_jump1 ?_)
      obtain ⟨hvars', hacc'⟩ := lfk_hyp_step_inv terms
        (fun u => accValBn posWs negWs plenWs nlenWs u accCap)
        (fun u => accValBn posWs' negWs' plenWs' nlenWs' u accCap)
        (fun u => accValBn pos1 neg1 pl1 nl1 u accCap)
        (signedMag (limbsVal (wWs.take wlimbs)) wneg)
        t.toNat vW.toNat nVars cW ht_lt htm_eq hv_lt hvars
        (fun u hu => (hacc u hu).2.2) (fun u hu => (hupd u hu).2.2)
      have ht1' : (t + 1).toNat = t.toNat + 1 := ht1
      exact ih (t + 1, ()) m'
        (by dsimp only; rw [ht1']; exact Nat.sub_succ_lt_self nt.toNat t.toNat ht_lt_nt)
        ⟨pos1, neg1, pl1, nl1, cf1, pr1, sm1, ht1' ▸ ht_lt_nt,
          hp1, hn1, hpl1, hnl1, hcf1, hpr1, hsm1, hm', ht1' ▸ hvars',
          fun u hu => ⟨(hupd u hu).1, (hupd u hu).2.1, ht1' ▸ hacc' u hu⟩⟩
    · intro ⟨Jskip, ⟨⟩⟩ hJskip
      have hskip : ∀ (hz : signedMag (limbsVal (wWs.take wlimbs)) wneg * cW.toInt = 0),
          Jskip () ml := fun hz =>
        hJskip () ml ⟨posWs', negWs', plenWs', nlenWs', coeffWs', prodWs', sumWs',
          hposl', hnegl', hplenl', hnlenl', hcoeffl', hprodl', hsuml', hml,
          fun u hu => ⟨(hacc u hu).1, (hacc u hu).2.1,
            by simp only [hz, ite_self, Int.add_zero]⟩⟩
      refine wp_jnz_ne (fun _ => wp_jnz_ne (fun _ => ?_) fun hcw_z => wp_jump0 (hskip (by
        have hcw' : cW = 0#64 := hcw_z
        simp only [hcw', BitVec.toInt_zero, Int.mul_zero]))) fun hwl_z => wp_jump0 (hskip (by
          have h0 : wdesc >>> 1 = 0#64 := hwl_z
          have hw0 : wlimbs = 0 := by
            change wdesc.toNat / 2 = 0; rw [← hwlimbsBv, h0]; rfl
          simp only [hw0, List.take_zero, limbsVal, Int.ofNat_zero, signedMag, Int.neg_zero,
            ite_self, Int.zero_mul]))
      refine wp_step_lshr_i64 ?_
      let cneg := cW >>> (63 : BitVec 64)
      have hcneg : cneg = 0#64 ∨ cneg = 1#64 := bv_shr63_eq cW
      fjoin_tup (fun (cm : Tup Val [i64]) m' => m' = ml ∧
        cm.1 = (if cneg ≠ 0#64 then 0#64 - cW else cW))
      · rintro ⟨cmag, ⟨⟩⟩ m_cm ⟨hm_cm, hcmag⟩; subst m_cm
        change BitVec 64 at cmag
        dsimp only at hcmag
        have hcRaw : signedMag cmag.toNat cneg = cW.toInt := hcmag ▸ signedMag_of_raw cW
        let coeffRaw := workPtr + (2 : BitVec 64) *
            ((metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> 32)) * 8 +
            (metaWord &&& (4294967295 : BitVec 64)) * 8 +
            (metaWord &&& (4294967295 : BitVec 64)) * 8
        have hptr_cf : coeffRaw = coeffPtr := by
          dsimp only [coeffRaw]; rw [ha_plen, ha_nlen, ha_coeff]
        have hptr_pr : coeffRaw + (2 : BitVec 64) * (8 : BitVec 64) = prodPtr := by
          rw [hptr_cf, ha_prod]
        have hptr_sm : coeffRaw + (2 : BitVec 64) * (8 : BitVec 64) +
            (metaWord >>> 32) * (8 : BitVec 64) = sumPtr := by rw [hptr_pr, ha_sum]
        let coeffWs1 := coeffWs'.set 0 cmag
        have hcf1_len : coeffWs1.length = 1 := by simp only [coeffWs1, List.length_set, hcoeffl']
        have hcf1_val : limbsVal (coeffWs1.take 1) = cmag.toNat := by
          cases coeffWs' with
          | nil => exact absurd hcoeffl' (Nat.ne_of_lt Nat.zero_lt_one)
          | cons _ rest =>
            cases rest with
            | nil =>
              simp only [coeffWs1, List.set_cons_zero, List.take_succ_cons,
                List.take_zero, limbsVal, Nat.mul_zero, Nat.add_zero]
            | cons _ _ =>
              exact absurd hcoeffl' (Nat.ne_of_gt (by
                rw [List.length_cons, List.length_cons]
                exact Nat.succ_lt_succ (Nat.zero_lt_succ _)))
        have hml_cf := sep10_cf_pre hml
        rw [← hptr_cf, ← hptr_pr] at hml_cf
        clear hml
        refine wp_store_imm 0 (hcoeffl' ▸ Nat.zero_lt_one) hml_cf fun m_cf hm_cf => ?_
        refine call_step_vs hMul
          (wptr, wdesc >>> 1, coeffRaw, 1#64, coeffRaw + (2 : BitVec 64) * 8, ())
          ⟨wWs, coeffWs1, prodWs', _,
            hwlimbsBv ▸ hwl,
            by rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hcf1_len]; exact Nat.le_refl _,
            by rw [hwlimbsBv, show (1#64 : BitVec 64).toNat = 1 from rfl, hprodl']; exact hwcap,
            by rw [hwlimbsBv, show (1#64 : BitVec 64).toNat = 1 from rfl]
               exact Nat.lt_of_le_of_lt (Nat.le_trans hwcap hcapLe) (by decide),
            sep10_cf_mul hm_cf,
            fun prodWs1 m_mul hpl1 htn hval hm_mul_raw => ?_⟩
        rw [hptr_cf, ha_prod] at hm_mul_raw
        rw [hwlimbsBv, show (1#64 : BitVec 64).toNat = 1 from rfl, hcf1_val] at htn hval
        have hpr1l : prodWs1.length = accCap := hprodl' ▸ hpl1
        have htn_cap : limbLenNat (limbsVal (wWs.take wlimbs) * cmag.toNat) ≤ accCap :=
          Nat.le_trans htn (Nat.le_of_eq hprodl')
        let plenBv := BitVec.ofNat 64 (limbLenNat (limbsVal (wWs.take wlimbs) * cmag.toNat))
        have htn_eq : plenBv.toNat = limbLenNat (limbsVal (wWs.take wlimbs) * cmag.toNat) := by
          dsimp only [plenBv]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
            (Nat.lt_of_le_of_lt htn_cap (Nat.lt_of_le_of_lt hcapLe (by decide)))]
        have hplen_le : plenBv.toNat ≤ accCap := htn_eq.symm ▸ htn_cap
        have hprod_val : limbsVal (prodWs1.take plenBv.toNat) =
            limbsVal (wWs.take wlimbs) * cmag.toNat := htn_eq.symm ▸ hval
        have hm_mul := sep10_cf_post hm_mul_raw
        have hplen_eq : BitVec.ofNat 64
            (limbLenNat (limbsVal (wWs.take (wdesc >>> 1).toNat) *
              limbsVal (coeffWs1.take (1#64 : BitVec 64).toNat))) = plenBv := by
          dsimp only [plenBv]
          rw [hwlimbsBv, show (1#64 : BitVec 64).toNat = 1 from rfl, hcf1_val]
        rw [hplen_eq]
        refine wp_step_xor_i64 ?_
        fjoin_tup (fun (_ : Tup Val []) m' => Jskip () m')
        · rintro _ m' h; exact wp_jump0 h
        · intro ⟨Jp, ⟨⟩⟩ hJp
          have hpsign_eq : (wneg ^^^ cneg = 0#64 ↔ wneg = cneg) := by
            dsimp only [wneg, cneg] at hwneg_eq hcneg ⊢
            rcases hwneg_eq with hw | hw <;> rcases hcneg with hc | hc <;>
              rw [hw, hc] <;> decide
          have hvc_lt64 : vW.toNat * accCap < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.le_trans
              (Nat.mul_le_mul_right accCap (Nat.le_of_lt hv_lt)) hnvCap_le) (by decide)
          have hvc_bv : (vW * (metaWord >>> 32)).toNat = vW.toNat * accCap := by
            rw [bv64_mul_toNat vW _ (hcapBv ▸ hvc_lt64), hcapBv]
          have hsgn_all := signedMag_limbsVal_mul (limbsVal (wWs.take wlimbs)) wneg
            cneg cmag cW hwneg_eq hcneg hcRaw
          refine wp_jnz_eq (fun hps0 => ?_) fun hps1 => ?_
          · have hptr_v : workPtr + vW * (metaWord >>> 32) * 8 =
                workPtr + BitVec.ofNat 64 (8 * (vW.toNat * accCap)) :=
              addr_mul8 workPtr _ (vW.toNat * accCap) hvc_bv
            have hpl_ptr : workPtr + (2 : BitVec 64) *
                ((metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> 32)) * 8 + vW * 8 =
                plenPtr + BitVec.ofNat 64 (8 * vW.toNat) := by
              rw [ha_plen, addr_mul8 plenPtr vW vW.toNat rfl]
            have hsgn : signedMag (limbsVal (wWs.take wlimbs)) wneg * cW.toInt =
                if true then ((limbsVal (wWs.take wlimbs) * cmag.toNat : Nat) : Int)
                else -((limbsVal (wWs.take wlimbs) * cmag.toNat : Nat) : Int) := by
              rw [hsgn_all]; simp only [eq_true (hpsign_eq.mp hps0), ↓reduceIte]
            refine wp_mul_mul_add (wp_mul_add ?_)
            dsimp only [Arg.val]
            exact lfk_bn_accum_side_step hAddAcc hv_lt hcapBv hcapLe hnvCap_le
              hposl' hplenl' hpr1l hsuml' (hacc vW.toNat hv_lt).1
              hplen_le hprod_val hptr_v hpl_ptr hptr_pr hptr_sm (sep10_pos hm_mul)
              (fun pos1 sm1 m1 hp1 hsm1 hm1 =>
                hQ 0#64 pos1 negWs' plenWs' nlenWs' coeffWs1 prodWs1 sm1 m1
                  hp1 hnegl' hplenl' hnlenl' hcf1_len hpr1l hsm1 (sep10_pos_back hm1)
                  (fun h => absurd rfl h))
              (fun pos1 pl1 sm1 m2 hp1 hpl1 hsm1 hm2
                  ⟨hvl_le, hlen_ne, hslot_eq, hslot_ne⟩ =>
                hJp () m2 (hJskip () m2 ⟨pos1, negWs', pl1, nlenWs', coeffWs1,
                  prodWs1, sm1, hp1, hnegl', hpl1, hnlenl', hcf1_len, hpr1l, hsm1,
                  sep10_pos_back hm2,
                  accValBn_upd_side true pos1 negWs' pl1 nlenWs' posWs' negWs'
                    plenWs' nlenWs' vW.toNat nVars accCap
                    (limbsVal (wWs.take wlimbs) * cmag.toNat) _ hsgn
                    (fun u hu => ⟨rfl, rfl,
                      (if huv : u = vW.toNat then huv ▸ hvl_le
                       else hlen_ne u huv ▸ (hacc u hu).1),
                      (hacc u hu).2.1, hslot_eq, hslot_ne u⟩)⟩))
          · have hptr_v : workPtr + (metaWord &&& (4294967295 : BitVec 64)) *
                (metaWord >>> 32) * (8 : BitVec 64) + vW * (metaWord >>> 32) * (8 : BitVec 64) =
                negPtr + BitVec.ofNat 64 (8 * (vW.toNat * accCap)) := by
              rw [ha_neg]; exact addr_mul8 negPtr _ (vW.toNat * accCap) hvc_bv
            have hnl_ptr : workPtr + (2 : BitVec 64) *
                ((metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> 32)) * 8 +
                (metaWord &&& (4294967295 : BitVec 64)) * 8 + vW * 8 =
                nlenPtr + BitVec.ofNat 64 (8 * vW.toNat) := by
              rw [ha_plen, ha_nlen, addr_mul8 nlenPtr vW vW.toNat rfl]
            have hwne : wneg ≠ cneg := fun h => hps1 (hpsign_eq.mpr h)
            have hsgn : signedMag (limbsVal (wWs.take wlimbs)) wneg * cW.toInt =
                if false then ((limbsVal (wWs.take wlimbs) * cmag.toNat : Nat) : Int)
                else -((limbsVal (wWs.take wlimbs) * cmag.toNat : Nat) : Int) := by
              rw [hsgn_all]; simp only [eq_false hwne, Bool.false_eq_true, ↓reduceIte]
            refine wp_mul_mul_add (wp_mul_add ?_)
            dsimp only [Arg.val]
            exact lfk_bn_accum_side_step hAddAcc hv_lt hcapBv hcapLe hnvCap_le
              hnegl' hnlenl' hpr1l hsuml' (hacc vW.toNat hv_lt).2.1
              hplen_le hprod_val hptr_v hnl_ptr hptr_pr hptr_sm (sep10_neg hm_mul)
              (fun neg1 sm1 m1 hn1 hsm1 hm1 =>
                hQ 0#64 posWs' neg1 plenWs' nlenWs' coeffWs1 prodWs1 sm1 m1
                  hposl' hn1 hplenl' hnlenl' hcf1_len hpr1l hsm1 (sep10_neg_back hm1)
                  (fun h => absurd rfl h))
              (fun neg1 nl1 sm1 m2 hn1 hnl1 hsm1 hm2
                  ⟨hvl_le, hlen_ne, hslot_eq, hslot_ne⟩ =>
                hJp () m2 (hJskip () m2 ⟨posWs', neg1, plenWs', nl1, coeffWs1,
                  prodWs1, sm1, hposl', hn1, hplenl', hnl1, hcf1_len, hpr1l, hsm1,
                  sep10_neg_back hm2,
                  accValBn_upd_side false posWs' neg1 plenWs' nl1 posWs' negWs'
                    plenWs' nlenWs' vW.toNat nVars accCap
                    (limbsVal (wWs.take wlimbs) * cmag.toNat) _ hsgn
                    (fun u hu => ⟨rfl, rfl, (hacc u hu).1,
                      (if huv : u = vW.toNat then huv ▸ hvl_le
                       else hlen_ne u huv ▸ (hacc u hu).2.1),
                      hslot_eq, hslot_ne u⟩)⟩))
      · intro ⟨Jcm, ⟨⟩⟩ hJcm
        refine wp_jnz_ne (fun hne => wp_step_sub_i64 (wp_jump1 ?_))
          (fun heq => wp_jump1 ?_)
        · refine hJcm (0 - cW, ()) ml ⟨rfl, ?_⟩
          have h : cneg ≠ 0#64 := hne
          change 0 - cW = if cneg ≠ 0#64 then 0#64 - cW else cW
          simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
        · refine hJcm (cW, ()) ml ⟨rfl, ?_⟩
          have h : cneg = 0#64 := heq
          change cW = if cneg ≠ 0#64 then 0#64 - cW else cW
          simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
  · have htake : terms.take t.toNat = terms := by
      rw [Nat.le_antisymm htl ht_ge, ← htmLen, List.take_length]
    rw [htake] at hvars hacc
    exact hQ 1#64 posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' ml
      hposl' hnegl' hplenl' hnlenl' hcoeffl' hprodl' hsuml' hml fun _ => ⟨hvars, hacc⟩

/-! ## 4. `lfk_check_eq_bn_wp` -/

private theorem limbSlot_length (arr : List (BitVec 64)) (v accCap : Nat)
    (h : (v + 1) * accCap ≤ arr.length) : (limbSlot arr v accCap).length = accCap :=
  take_drop_length arr (v * accCap) accCap (Nat.succ_mul v accCap ▸ h)

/-- `lfk_check_eq_bn` satisfies `lfkCheckEqBnSpec`. -/
public theorem lfk_check_eq_bn_wp (Γ : Env)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec) :
    ∀ xs m Q X, lfkCheckEqBnSpec xs m Q X → Func.wp Γ lfk_check_eq_bn_body xs m Q X := by
  rintro ⟨workPtr, nVars, accCap, ⟨⟩⟩ mem Q X
    ⟨posWs, negWs, plenWs, nlenWs, R, hm, hposl, hnegl, hplenl, hnlenl, hnvLe, hcapLe, hlenOk, hQ⟩
  change BitVec 64 at workPtr nVars accCap
  let nvCap := nVars.toNat * accCap.toNat
  have hnvCap_le : nvCap ≤ 0x100000 * 1026 := Nat.mul_le_mul hnvLe hcapLe
  have hlt58 := bn_work_lt_2p58 hnvLe hcapLe
  have hnv_lt58 : nVars.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hnvLe (by decide)
  have h2nvCap_lt58 : 2 * nvCap < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 2)
      (Nat.le_add_right _ (2 * accCap.toNat)))) hlt58
  have hnvCap_bv : (nVars * accCap).toNat = nvCap :=
    bv64_mul_toNat nVars accCap (Nat.lt_of_le_of_lt hnvCap_le (by decide))
  have h2nvCap_bv : (2 * (nVars * accCap)).toNat = 2 * nvCap := by
    rw [bv64_mul_toNat 2 (nVars * accCap)
        (hnvCap_bv ▸ Nat.lt_trans h2nvCap_lt58 (by decide)),
      show (2 : BitVec 64).toNat = 2 from rfl, hnvCap_bv]
  let negPtr := workPtr + BitVec.ofNat 64 (8 * nvCap)
  let plenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))
  let nlenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars.toNat))
  have ha_neg : workPtr + nVars * accCap * 8 = negPtr := addr_mul8 workPtr _ nvCap hnvCap_bv
  have ha_plen : workPtr + 2 * (nVars * accCap) * 8 = plenPtr :=
    addr_mul8 workPtr _ (2 * nvCap) h2nvCap_bv
  have ha_nlen : plenPtr + nVars * 8 = nlenPtr :=
    addr_mul8_add workPtr (2 * nvCap) nVars nVars.toNat h2nvCap_lt58 rfl hnv_lt58
  have hfit8 : 8 * nvCap ≤ 2 ^ 64 := Nat.le_trans (Nat.mul_le_mul_left 8 hnvCap_le) (by decide)
  have hnv64 : nVars.toNat < 2 ^ 64 := Nat.lt_trans hnv_lt58 (by decide)
  dsimp only [Func.wp, lfk_check_eq_bn_body]
  refine wp_step_mul_i64 (wp_mul_add (wp_mul_mul_add (wp_mul_add ?_)))
  dsimp only [Arg.val]
  refine wp_loop_inv (ts := [i64])
    (fun xs ml => ml = mem ∧ xs.1.toNat ≤ nVars.toNat ∧
      (∀ u < xs.1.toNat, accValBn posWs negWs plenWs nlenWs u accCap.toNat = 0))
    (fun xs _ => nVars.toNat - xs.1.toNat)
    (fun J hJ => wp_jump1
      (hJ (0#64, ()) mem ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩))
    (fun J xs ml hi ih => ?_)
  rcases xs with ⟨v, ⟨⟩⟩
  change BitVec 64 at v
  rcases hi with ⟨rfl, _, hzero⟩
  refine wp_jnz_ult (fun hv_lt => ?_) fun hv_ge =>
    wp_ret_imm (hQ 1#64 (fun _ u hu => hzero u (Nat.lt_of_lt_of_le hu hv_ge)))
  have hv_pl : v.toNat < plenWs.length := hplenl ▸ hv_lt
  have hv_nl : v.toNat < nlenWs.length := hnlenl ▸ hv_lt
  have hv_cap_le : (v.toNat + 1) * accCap.toNat ≤ nvCap := Nat.mul_le_mul_right accCap.toNat hv_lt
  have hsucc_v : (v.toNat + 1) * accCap.toNat = v.toNat * accCap.toNat + accCap.toNat :=
    Nat.succ_mul v.toNat accCap.toNat
  have hvc_lt64 : v.toNat * accCap.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hv_lt)) hnvCap_le)
      (by decide)
  have hpsl := array64_slice workPtr posWs (v.toNat * accCap.toNat) accCap.toNat
    (hposl.symm ▸ hsucc_v ▸ hv_cap_le) (hposl.symm ▸ hfit8)
  have hnsl := array64_slice negPtr negWs (v.toNat * accCap.toNat) accCap.toNat
    (hnegl.symm ▸ hsucc_v ▸ hv_cap_le) (hnegl.symm ▸ hfit8)
  have hptr_p : workPtr + v * accCap * 8 =
      workPtr + BitVec.ofNat 64 (8 * (v.toNat * accCap.toNat)) :=
    addr_mul8 workPtr _ (v.toNat * accCap.toNat) (bv64_mul_toNat v accCap hvc_lt64)
  have hptr_n : workPtr + nVars * accCap * 8 + v * accCap * 8 =
      negPtr + BitVec.ofNat 64 (8 * (v.toNat * accCap.toNat)) := by
    rw [ha_neg]
    exact addr_mul8 negPtr _ (v.toNat * accCap.toNat) (bv64_mul_toNat v accCap hvc_lt64)
  have hpSlot_len : (limbSlot posWs v.toNat accCap.toNat).length = accCap.toNat :=
    limbSlot_length posWs v.toNat accCap.toNat (hposl.symm ▸ hv_cap_le)
  have hnSlot_len : (limbSlot negWs v.toNat accCap.toNat).length = accCap.toNat :=
    limbSlot_length negWs v.toNat accCap.toNat (hnegl.symm ▸ hv_cap_le)
  have hm1 := hm
  rw [hpsl, hnsl] at hm1
  obtain ⟨Fcmp, hm_cmp⟩ := sep_cmp_slots hm1
  have hm_ld : (array64 workPtr posWs ⋆ array64 negPtr negWs ⋆
      array64 plenPtr plenWs ⋆ array64 nlenPtr nlenWs ⋆ R) ml := hm
  rw [← ha_nlen, ← ha_plen] at hm_ld
  refine wp_mul_mul_add (wp_mul_add (wp_load_array64 (i := v.toNat)
    (by dsimp only [Arg.val]; exact Common.addr_mul8_var _ v) hv_pl (Common.sep4_3 hm_ld) ?_))
  refine wp_mul_mul_add (wp_mul_add (wp_load_array64 (i := v.toNat)
    (by dsimp only [Arg.val]; exact Common.addr_mul8_var _ v) hv_nl (Common.sep4_4 hm_ld) ?_))
  rw [← hptr_p, ← hptr_n] at hm_cmp
  refine call_step_vs hCmp
    (workPtr + v * accCap * 8, plenWs[v.toNat]'hv_pl,
      workPtr + nVars * accCap * 8 + v * accCap * 8, nlenWs[v.toNat]'hv_nl, ())
    ⟨_, _, Fcmp,
      by rw [lfk_getElem_getD0]
         exact Nat.le_trans (hlenOk v.toNat hv_lt).1
           (by rw [← limbSlot, hpSlot_len]; exact Nat.le_refl _),
      by rw [lfk_getElem_getD0]
         exact Nat.le_trans (hlenOk v.toNat hv_lt).2
           (by rw [← limbSlot, hnSlot_len]; exact Nat.le_refl _),
      hm_cmp, ?_⟩
  refine wp_step_sext32_64
    (wp_jnz_ne (fun _ => wp_ret_imm (hQ 0#64 (fun h => absurd h (by decide)))) fun hc0 => ?_)
  have heq_val : bnSlotVal posWs plenWs v.toNat accCap.toNat =
      bnSlotVal negWs nlenWs v.toNat accCap.toNat := by
    unfold bnSlotVal limbSlot
    simpa only [lfk_getElem_getD0] using eq_of_cmpResult64_zero hc0
  have hv1 : (v + 1).toNat = v.toNat + 1 := bv64_add1_toNat v (Nat.lt_of_le_of_lt hv_lt hnv64)
  refine wp_step_add_i64 (wp_jump1 (ih (v + 1, ()) ml
    (by dsimp only; rw [hv1]; exact Nat.sub_succ_lt_self nVars.toNat v.toNat hv_lt)
    ⟨rfl, hv1 ▸ hv_lt, fun u hu => ?_⟩))
  rw [hv1] at hu
  rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt' | rfl
  · exact hzero u hlt'
  · unfold accValBn; rw [heq_val, Int.sub_self]

end LeanQbe.T.Examples.GrindCheckers.Linarith
