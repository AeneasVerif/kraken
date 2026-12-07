/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProofsI128
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.Linarith.LfkProofsBn`: `LcnfC0BigNum` Helper WP Proofs for `LFK1`

Proves:
- Multi-limb slot & flat-workspace split/unsplit helpers (`split_bn_work`, `unsplit_bn_work`,
  `eq_of_cmpResult64_zero`, `limbsVal_pos_of_trimLenLoop_ne_zero`, `limbSlot_splice`)
- `lfk_bn_add_acc_wp`
- `lfk_accum_hyp_bn_wp`
- `lfk_check_eq_bn_wp`
(`<= std3`, zero `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open scoped LeanQbe.T.FC

/-! ## 1. Pure Multi-Limb, Slot & Pointer Helpers -/

public theorem addr_mul8 (p : BitVec 64) (x : BitVec 64) (a : Nat)
    (hx : x.toNat = a) :
    p + x * 8 = p + BitVec.ofNat 64 (8 * a) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, hx, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm]

public theorem addr_mul8_add (p : BitVec 64) (a : Nat) (x : BitVec 64) (b : Nat)
    (ha : a < 2 ^ 58) (hx : x.toNat = b) (hb : b < 2 ^ 58) :
    p + BitVec.ofNat 64 (8 * a) + x * 8 = p + BitVec.ofNat 64 (8 * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_mul, hx,
    show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

public theorem eq_of_cmpResult64_zero {x y : Nat} (h : cmpResult64 x y = 0#64) : x = y := by
  unfold cmpResult64 at h
  by_cases hlt : x < y
  · simp [hlt] at h
  · by_cases hgt : y < x
    · simp [hlt, hgt] at h
    · omega

private theorem limbsVal_append (xs ys : List (BitVec 64)) :
    limbsVal (xs ++ ys) = limbsVal xs + 2 ^ (64 * xs.length) * limbsVal ys := by
  induction xs with
  | nil => simp [limbsVal]
  | cons x rest ih =>
    simp only [List.cons_append, limbsVal, ih, List.length_cons]
    have hpow : 2 ^ (64 * (rest.length + 1)) = 2 ^ 64 * 2 ^ (64 * rest.length) := by
      rw [show 64 * (rest.length + 1) = 64 + 64 * rest.length by omega, Nat.pow_add]
    rw [hpow, Nat.mul_add, ← Nat.mul_assoc]; omega

public theorem limbsVal_pos_of_trimLenLoop_ne_zero (xs : List (BitVec 64)) :
    ∀ n, n ≤ xs.length → trimLenLoop xs n ≠ 0 → 0 < limbsVal (xs.take n)
  | 0, _, hne => absurd rfl hne
  | k + 1, hle, hne => by
    unfold trimLenLoop at hne
    rw [List.take_succ_eq_append_getElem (show k < xs.length by omega), limbsVal_append]
    have hget : xs[k]! = xs[k]'(by omega) := by simp [show k < xs.length by omega]
    by_cases hz : xs[k]! == 0#64
    · simp only [hz, ↓reduceIte] at hne
      have ih := limbsVal_pos_of_trimLenLoop_ne_zero xs k (by omega) hne
      omega
    · have hne0 : xs[k]'(by omega) ≠ 0#64 := by
        intro heq; apply hz; rw [hget, heq]; rfl
      have hpos : 0 < (xs[k]'(by omega)).toNat :=
        Nat.pos_of_ne_zero (fun h0 => hne0 (BitVec.eq_of_toNat_eq h0))
      have hpow : 0 < 2 ^ (64 * (xs.take k).length) := Nat.two_pow_pos _
      have h1 : limbsVal [xs[k]'(by omega)] = (xs[k]'(by omega)).toNat := by simp [limbsVal]
      rw [h1]
      have hmul : 0 < 2 ^ (64 * (xs.take k).length) * (xs[k]'(by omega)).toNat :=
        Nat.mul_pos hpow hpos
      omega

public theorem limbSlot_splice (arr : List (BitVec 64)) (v accCap : Nat)
    (slot' : List (BitVec 64)) (hslot : slot'.length = accCap)
    (hlen : (v + 1) * accCap ≤ arr.length) (u : Nat) :
    limbSlot (arr.take (v * accCap) ++ slot' ++ arr.drop ((v + 1) * accCap)) u accCap =
      if u = v then slot' else limbSlot arr u accCap := by
  have hsucc : (v + 1) * accCap = v * accCap + accCap := Nat.succ_mul v accCap
  have htk : (arr.take (v * accCap)).length = v * accCap :=
    List.length_take_of_le (by omega)
  have hlen1 : (arr.take (v * accCap) ++ slot').length = (v + 1) * accCap := by
    simp [htk, hslot, hsucc]
  unfold limbSlot
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, List.append_assoc]
    have hd : (arr.take (u * accCap) ++ (slot' ++ arr.drop ((u + 1) * accCap))).drop
        (arr.take (u * accCap)).length = slot' ++ arr.drop ((u + 1) * accCap) := List.drop_left
    rw [htk] at hd
    rw [hd]
    have ht : (slot' ++ arr.drop ((u + 1) * accCap)).take slot'.length = slot' := List.take_left
    rwa [hslot] at ht
  · simp only [huv, ↓reduceIte]
    by_cases hlt : u < v
    · have hle : (u + 1) * accCap ≤ v * accCap := Nat.mul_le_mul_right accCap hlt
      have hus : (u + 1) * accCap = u * accCap + accCap := Nat.succ_mul u accCap
      rw [List.append_assoc, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop, htk]; omega),
        List.drop_take, List.take_take]
      rw [show min accCap (v * accCap - u * accCap) = accCap by omega]
    · have hge : v + 1 ≤ u := by omega
      have hge' : (v + 1) * accCap ≤ u * accCap := Nat.mul_le_mul_right accCap hge
      rw [List.drop_append, hlen1, List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.drop_drop,
        show (v + 1) * accCap + (u * accCap - (v + 1) * accCap) = u * accCap by omega]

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
  have hstep : ∀ (p : BitVec 64) (a b : Nat),
      p + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) =
        p + BitVec.ofNat 64 (8 * (a + b)) := fun p a b => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
  have h0 := array64_split workPtr wws nvCap (by omega) hfit
  have h1 := array64_split (workPtr + BitVec.ofNat 64 (8 * nvCap)) (wws.drop nvCap) nvCap
    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
  have h2 := array64_split (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap)))
    (wws.drop (2 * nvCap)) nVars
    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
  have h3 := array64_split (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars)))
    (wws.drop (2 * nvCap + nVars)) nVars
    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
  have h4 := array64_split (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars)))
    (wws.drop (2 * nvCap + 2 * nVars)) 1
    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
  have h5 := array64_split (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1)))
    (wws.drop (2 * nvCap + 2 * nVars + 1)) 1
    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
  have h6 := array64_split (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2)))
    (wws.drop (2 * nvCap + 2 * nVars + 2)) accCap
    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
  have h7 := array64_split (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap)))
    (wws.drop (2 * nvCap + 2 * nVars + 2 + accCap)) accCap
    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
  rw [h0, h1, List.drop_drop, show nvCap + nvCap = 2 * nvCap by omega, hstep,
    show nvCap + nvCap = 2 * nvCap by omega, h2, List.drop_drop, hstep, h3, List.drop_drop,
    show 2 * nvCap + nVars + nVars = 2 * nvCap + 2 * nVars by omega, hstep,
    show 2 * nvCap + nVars + nVars = 2 * nvCap + 2 * nVars by omega, h4, List.drop_drop, hstep,
    h5, List.drop_drop, show 2 * nvCap + 2 * nVars + 1 + 1 = 2 * nvCap + 2 * nVars + 2 by omega,
    hstep, show 2 * nvCap + 2 * nVars + 1 + 1 = 2 * nvCap + 2 * nVars + 2 by omega,
    h6, List.drop_drop, hstep, h7, List.drop_drop,
    show 2 * nvCap + 2 * nVars + 2 + accCap + accCap =
      2 * nvCap + 2 * nVars + 2 + 2 * accCap by omega, hstep,
    show 2 * nvCap + 2 * nVars + 2 + accCap + accCap =
      2 * nvCap + 2 * nVars + 2 + 2 * accCap by omega]
  simp only [sep_assoc]
  rfl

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
  let wws' := s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8
  have hlen : wws'.length = s0.length + s1.length + s2.length + s3.length + s4.length +
      s5.length + s6.length + s7.length + s8.length := by simp [wws']; omega
  have hsp := split_bn_work workPtr wws' nVars accCap (by omega) (by omega)
  dsimp only at hsp
  have ht0 : wws'.take (nVars * accCap) = s0 := by
    simp only [wws', List.append_assoc, ← h0]; exact List.take_left
  have ht1 : (wws'.drop (nVars * accCap)).take (nVars * accCap) = s1 := by
    have hd : wws'.drop s0.length = s1 ++ (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ (s7 ++ s8)))))) := by
      simp only [wws', List.append_assoc]; exact List.drop_left
    rw [h0] at hd; rw [hd, ← h1]; exact List.take_left
  have ht2 : (wws'.drop (2 * (nVars * accCap))).take nVars = s2 := by
    have hl : (s0 ++ s1).length = 2 * (nVars * accCap) := by simp [h0, h1]; omega
    have heq : wws' = (s0 ++ s1) ++ (s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8) := by
      simp [wws', List.append_assoc]
    rw [heq, ← hl, List.drop_left, List.append_assoc, ← h2]; simp
  have ht3 : (wws'.drop (2 * (nVars * accCap) + nVars)).take nVars = s3 := by
    have hl : (s0 ++ s1 ++ s2).length = 2 * (nVars * accCap) + nVars := by simp [h0, h1, h2]; omega
    have heq : wws' = (s0 ++ s1 ++ s2) ++ (s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8) := by
      simp [wws', List.append_assoc]
    rw [heq, ← hl, List.drop_left, List.append_assoc, ← h3]; simp
  have ht4 : (wws'.drop (2 * (nVars * accCap) + 2 * nVars)).take 1 = s4 := by
    have hl : (s0 ++ s1 ++ s2 ++ s3).length = 2 * (nVars * accCap) + 2 * nVars := by
      simp [h0, h1, h2, h3]; omega
    have heq : wws' = (s0 ++ s1 ++ s2 ++ s3) ++ (s4 ++ s5 ++ s6 ++ s7 ++ s8) := by
      simp [wws', List.append_assoc]
    rw [heq, ← hl, List.drop_left, List.append_assoc, ← h4]; simp
  have ht5 : (wws'.drop (2 * (nVars * accCap) + 2 * nVars + 1)).take 1 = s5 := by
    have hl : (s0 ++ s1 ++ s2 ++ s3 ++ s4).length = 2 * (nVars * accCap) + 2 * nVars + 1 := by
      simp [h0, h1, h2, h3, h4]; omega
    have heq : wws' = (s0 ++ s1 ++ s2 ++ s3 ++ s4) ++ (s5 ++ s6 ++ s7 ++ s8) := by
      simp [wws', List.append_assoc]
    rw [heq, ← hl, List.drop_left, List.append_assoc, ← h5]; simp
  have ht6 : (wws'.drop (2 * (nVars * accCap) + 2 * nVars + 2)).take accCap = s6 := by
    have hl : (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).length =
        2 * (nVars * accCap) + 2 * nVars + 2 := by simp [h0, h1, h2, h3, h4, h5]; omega
    have heq : wws' = (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5) ++ (s6 ++ s7 ++ s8) := by
      simp [wws', List.append_assoc]
    rw [heq, ← hl, List.drop_left, List.append_assoc, ← h6]; exact List.take_left
  have ht7 : (wws'.drop (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)).take accCap = s7 := by
    have hl : (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6).length =
        2 * (nVars * accCap) + 2 * nVars + 2 + accCap := by simp [h0, h1, h2, h3, h4, h5, h6]; omega
    have heq : wws' = (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6) ++ (s7 ++ s8) := by
      simp [wws', List.append_assoc]
    rw [heq, ← hl, List.drop_left, ← h7]; exact List.take_left
  have ht8 : wws'.drop (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap) = s8 := by
    have hl : (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7).length =
        2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap := by
      simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega
    have heq : wws' = (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7) ++ s8 := by
      simp [wws', List.append_assoc]
    rw [heq, ← hl, List.drop_left]
  rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8] at hsp
  exact hsp.symm

/-! ## 2. `lfk_bn_add_acc_wp` -/

/-- `lfk_bn_add_acc` satisfies `lfkBnAddAccSpec`. -/
public theorem lfk_bn_add_acc_wp (Γ : Env)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, lfkBnAddAccSpec xs m Q X → Func.wp Γ lfk_bn_add_acc_body xs m Q X := by
  rintro ⟨accPtr, accLen, accCap, prodPtr, prodLen, sumPtr, ⟨⟩⟩ mem Q X
    ⟨accWs, prodWs, sumWs, R, hm, haccl, hsuml, hlenLe, hplenLe, hplenFit, hcapFit, hQ⟩
  unfold Func.wp lfk_bn_add_acc_body
  wp_unfold
  refine wp_join_group (ts := [i64]) (fun mv m' => m' = mem ∧
      mv.1.toNat = max accLen.toNat prodLen.toNat) ?_ ?_
  · rintro _ ⟨mv, ⟨⟩⟩ m1 ⟨hm1, hmv⟩
    subst m1; dsimp only [Blocks.get_here] at hmv ⊢; wp_unfold
    refine ⟨fun _ => hQ 18446744073709551615#64 accWs sumWs mem rfl rfl hm
        (fun h => absurd rfl h), fun hfit => ?_⟩
    have hmv1 : (mv + 1).toNat = mv.toNat + 1 := by bv_omega
    have hm1_le : max accLen.toNat prodLen.toNat + 1 ≤ accCap.toNat := by
      have h1 : ¬ accCap.toNat < (mv + 1).toNat := by simpa [BitVec.ult] using hfit
      omega
    refine ⟨fun r m2 => ∃ sumWs',
        sumWs'.length = sumWs.length ∧
        r.1 = BitVec.ofNat 64 (limbLenNat (limbsVal (accWs.take accLen.toNat) +
          limbsVal (prodWs.take prodLen.toNat))) ∧
        limbLenNat (limbsVal (accWs.take accLen.toNat) +
          limbsVal (prodWs.take prodLen.toNat)) ≤ sumWs.length ∧
        limbsVal (sumWs'.take (limbLenNat (limbsVal (accWs.take accLen.toNat) +
          limbsVal (prodWs.take prodLen.toNat)))) =
          limbsVal (accWs.take accLen.toNat) + limbsVal (prodWs.take prodLen.toNat) ∧
        (array64 accPtr accWs ⋆ array64 prodPtr prodWs ⋆ array64 sumPtr sumWs' ⋆ R) m2,
      X, ?_, ?_, fun _ _ _ _ h => h⟩
    · exact hAdd _ mem _ X ⟨accWs, prodWs, sumWs, R,
        by dsimp only [Arg.val]; omega, by dsimp only [Arg.val]; exact hplenLe,
        by dsimp only [Arg.val]; omega, by dsimp only [Arg.val]; omega, hm,
        fun sumWs' m2 hsl htn hval hm2 => ⟨sumWs', hsl, rfl, htn, hval, hm2⟩⟩
    · rintro ⟨nl, ⟨⟩⟩ m2 ⟨sumWs', hsl', rfl, htn, hval, hm2⟩
      let tn := limbLenNat (limbsVal (accWs.take accLen.toNat) +
        limbsVal (prodWs.take prodLen.toNat))
      have htn_eq : (BitVec.ofNat 64 tn).toNat = tn := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨fun _ m3 => (array64 accPtr (sumWs'.take tn ++ accWs.drop tn) ⋆
          array64 prodPtr prodWs ⋆ array64 sumPtr sumWs' ⋆ R) m3,
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · have hm2_c : (array64 accPtr accWs ⋆ array64 sumPtr sumWs' ⋆
            (array64 prodPtr prodWs ⋆ R)) m2 := by framecalc using hm2
        exact hCopy _ m2 _ X ⟨accWs, sumWs', _,
          by dsimp only [Arg.val]; change (BitVec.ofNat 64 tn).toNat ≤ _; rw [htn_eq]; omega,
          by dsimp only [Arg.val]; change (BitVec.ofNat 64 tn).toNat ≤ _; rw [htn_eq]; omega,
          hm2_c, fun m3 hm3 => by
            dsimp only [Arg.val] at hm3 ⊢
            have hm3' : (array64 accPtr (sumWs'.take tn ++ accWs.drop tn) ⋆
                array64 sumPtr sumWs' ⋆ (array64 prodPtr prodWs ⋆ R)) m3 := by
              have heq : (BitVec.ofNat 64 tn).toNat = tn := htn_eq
              dsimp only [tn] at heq ⊢
              simpa only [heq] using hm3
            framecalc using hm3'⟩
      · rintro ⟨⟩ m3 hm3
        wp_unfold
        let accWs' := sumWs'.take tn ++ accWs.drop tn
        have htk : accWs'.take tn = sumWs'.take tn := by
          have hl : (sumWs'.take tn).length = tn := List.length_take_of_le (by omega)
          have h1 : (sumWs'.take tn ++ accWs.drop tn).take (sumWs'.take tn).length =
              sumWs'.take tn := List.take_left
          rwa [hl] at h1
        refine hQ (BitVec.ofNat 64 tn) accWs' sumWs' m3 (by simp [accWs']; omega) hsl' hm3
          fun _ => ⟨by rw [htn_eq]; omega, by rw [htn_eq, htk, hval]⟩
  · intro Jm hJm
    wp_unfold
    exact ⟨fun hgt => hJm (accLen, ()) mem ⟨rfl, by
        dsimp only
        have hlt : prodLen.toNat < accLen.toNat := by simpa [BitVec.ult] using hgt
        omega⟩,
      fun hle => hJm (prodLen, ()) mem ⟨rfl, by
        dsimp only
        have hge : accLen.toNat ≤ prodLen.toNat := by simp [BitVec.ult] at hle; omega
        omega⟩⟩

/-- Shared helper for updating either the `pos` or `neg` multi-limb accumulator slot `v` in
`lfk_accum_hyp_bn` via `lfk_bn_add_acc` followed by storing the updated limb length. -/
private theorem lfk_bn_update_side {Γ : Env}
    (hAddAcc : Γ.Has "lfk_bn_add_acc" lfkBnAddAccSpec)
    {Q : Post [i64]} {X : XPost} {m_mul : Mem 64}
    {arrPtr lenPtr prodPtr sumPtr accPtr lenElemPtr : BitVec 64}
    {accCapBv plenBv : BitVec 64} {v nVars accCap : Nat}
    {arrWs lenWs prodWs sumWs : List (BitVec 64)} {RF : Mem 64 → Prop}
    {prodVal : Nat}
    (hv_lt : v < nVars) (hcapEq : accCapBv.toNat = accCap)
    (hcapGe : 2 ≤ accCap) (hcapLe : accCap ≤ 1026)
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
        (Arg.var accPtr, Arg.var (lenWs[v]'(by omega)), Arg.var accCapBv,
         Arg.var prodPtr, Arg.var plenBv, Arg.var sumPtr, PUnit.unit)
        fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
              args := (Arg.var p.fst, Arg.imm 18446744073709551615, PUnit.unit) }
            fun p_1 =>
              Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                (Expr.store (t := i64) (Arg.var p.fst) (Arg.var lenElemPtr)
                  (Expr.jump k PUnit.unit))) m_mul := by
  have hv_cap_le : (v + 1) * accCap ≤ arrWs.length := by
    rw [harrl]; exact Nat.mul_le_mul_right accCap hv_lt
  have hsucc : (v + 1) * accCap = v * accCap + accCap := Nat.succ_mul v accCap
  have hvc_le : v * accCap ≤ arrWs.length := by omega
  have hsl := array64_slice arrPtr arrWs (v * accCap) accCap (by omega) (by omega)
  let slot := (arrWs.drop (v * accCap)).take accCap
  have hslot_len : slot.length = accCap := by
    simp [slot, List.length_take_of_le (show accCap ≤ (arrWs.drop (v * accCap)).length by
      rw [List.length_drop]; omega)]
  have hm_add_in : (array64 (arrPtr + BitVec.ofNat 64 (8 * (v * accCap))) slot ⋆
      array64 prodPtr prodWs ⋆ array64 sumPtr sumWs ⋆
      (array64 arrPtr (arrWs.take (v * accCap)) ⋆
       array64 (arrPtr + BitVec.ofNat 64 (8 * (v * accCap + accCap)))
         (arrWs.drop (v * accCap + accCap)) ⋆
       array64 lenPtr lenWs ⋆ RF)) m_mul := by
    rw [hsl] at hm; framecalc using hm
  rw [wp]
  refine ⟨fun r m_add => ∃ slot' sum1 : List (BitVec 64),
      slot'.length = accCap ∧ sum1.length = accCap ∧
      (array64 arrPtr (arrWs.take (v * accCap) ++ slot' ++ arrWs.drop ((v + 1) * accCap)) ⋆
       array64 lenPtr lenWs ⋆ array64 prodPtr prodWs ⋆ array64 sumPtr sum1 ⋆ RF) m_add ∧
      (r.1 ≠ 18446744073709551615#64 → r.1.toNat ≤ accCap ∧
        limbsVal (slot'.take r.1.toNat) = bnSlotVal arrWs lenWs v accCap + prodVal),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · dsimp only [vals, Arg.val]
    rw [haccPtr]
    exact hAddAcc _ m_mul _ X ⟨slot, prodWs, sumWs, _, hm_add_in,
      by rw [hcapEq]; exact hslot_len, by rw [hcapEq]; exact hsuml,
      by rw [hcapEq, lfk_getElem_getD0]; exact hcurLe,
      by omega, by omega, by rw [hcapEq]; omega,
      fun rc slot' sum1 m_add hsl' hsm' hm_add hrc => by
        have htk : (arrWs.take (v * accCap)).length = v * accCap :=
          List.length_take_of_le hvc_le
        have ha := array64_unslice arrPtr (arrWs.take (v * accCap)) slot'
          (arrWs.drop ((v + 1) * accCap))
          (by simp [htk, hsl', hslot_len, ← hsucc]; omega)
        rw [htk, hsl', hslot_len, ← hsucc] at ha
        have hgrp : ((array64 arrPtr (arrWs.take (v * accCap)) ⋆
            array64 (arrPtr + BitVec.ofNat 64 (8 * (v * accCap))) slot' ⋆
            array64 (arrPtr + BitVec.ofNat 64 (8 * ((v + 1) * accCap)))
              (arrWs.drop ((v + 1) * accCap))) ⋆
            (array64 lenPtr lenWs ⋆ array64 prodPtr prodWs ⋆ array64 sumPtr sum1 ⋆ RF)) m_add := by
          rw [hsucc]; framecalc using hm_add
        rw [ha] at hgrp
        refine ⟨slot', sum1, by omega, by omega, by framecalc using hgrp, fun hne => ?_⟩
        obtain ⟨hle, hval⟩ := hrc hne
        rw [hcapEq] at hle
        rw [hprodVal, lfk_getElem_getD0] at hval
        exact ⟨hle, hval⟩⟩
  · rintro ⟨nl, ⟨⟩⟩ m_add ⟨slot', sum1, hsl', hsm', hm_add, hnl⟩
    let arr1 := arrWs.take (v * accCap) ++ slot' ++ arrWs.drop ((v + 1) * accCap)
    have harr1l : arr1.length = nVars * accCap := by
      simp [arr1, List.length_take_of_le hvc_le, hsl', hsucc]; omega
    wp_unfold
    refine ⟨fun _ => hFail arr1 sum1 m_add harr1l hsm' hm_add, fun hne => ?_⟩
    obtain ⟨hnl_le, hnl_val⟩ := hnl hne
    have hm_len : (array64 lenPtr lenWs ⋆
        (array64 arrPtr arr1 ⋆ array64 prodPtr prodWs ⋆ array64 sumPtr sum1 ⋆ RF)) m_add := by
      framecalc using hm_add
    obtain ⟨hst_ok, hst_mem⟩ := store_array64 nl (i := v) (by omega) hm_len
    rw [hlenElemPtr]
    refine ⟨hst_ok, hK arr1 (lenWs.set v nl) sum1 _ harr1l (by simp [hlenl]) hsm'
      (by framecalc using hst_mem) ⟨?_, ?_, ?_, ?_⟩⟩
    · have hgd : (lenWs.set v nl).getD v 0#64 = nl := by
        simp [List.getD_eq_getElem?_getD, show v < lenWs.length by omega]
      rw [hgd]; exact hnl_le
    · intro u hne_u
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne_u)]
    · have hgd : (lenWs.set v nl).getD v 0#64 = nl := by
        simp [List.getD_eq_getElem?_getD, show v < lenWs.length by omega]
      have hspl := limbSlot_splice arrWs v accCap slot' hsl' hv_cap_le v
      unfold bnSlotVal
      rw [hspl]; simp only [↓reduceIte, hgd]; exact hnl_val
    · intro u hne_u
      have hgd : (lenWs.set v nl).getD u 0#64 = lenWs.getD u 0#64 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne_u)]
      have hspl := limbSlot_splice arrWs v accCap slot' hsl' hv_cap_le u
      unfold bnSlotVal
      rw [hspl]; simp only [hne_u, ↓reduceIte, hgd]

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
    (metaWord >>> (32 : BitVec 64)).toNat = accCap ∧
    (wneg = 0#64 ∨ wneg = 1#64) ∧
    (wdesc >>> (1 : BitVec 64)).toNat = wlimbs ∧
    nvCap ≤ 0x100000 * 1026 ∧
    workPtr + (metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> (32 : BitVec 64)) * 8 =
      negPtr ∧
    workPtr + (2 : BitVec 64) *
      ((metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> (32 : BitVec 64))) * 8 =
      plenPtr ∧
    plenPtr + (metaWord &&& (4294967295 : BitVec 64)) * 8 = nlenPtr ∧
    nlenPtr + (metaWord &&& (4294967295 : BitVec 64)) * 8 = coeffPtr ∧
    coeffPtr + (2 : BitVec 64) * 8 = prodPtr ∧
    prodPtr + (metaWord >>> (32 : BitVec 64)) * 8 = sumPtr := by
  subst hnvDef hcapDef hwnDef hwlDef
  intro nvCap negPtr plenPtr nlenPtr coeffPtr prodPtr sumPtr
  have hnvBv : (metaWord &&& (4294967295 : BitVec 64)).toNat = metaWord.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_and, show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have hcapBv : (metaWord >>> (32 : BitVec 64)).toNat = metaWord.toNat / 2 ^ 32 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hwneg_eq : (wdesc &&& 1#64) = 0#64 ∨ (wdesc &&& 1#64) = 1#64 := by
    have h1 : (wdesc &&& 1#64).toNat = wdesc.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide]
      exact Nat.and_two_pow_sub_one_eq_mod _ 1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (wdesc &&& 1#64).toNat ≤ 1) with h0 | h1'
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq h1')
  have hwlimbsBv : (wdesc >>> (1 : BitVec 64)).toNat = wdesc.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hnvCap_le : nvCap ≤ 0x100000 * 1026 := Nat.mul_le_mul hnvLe hcapLe
  have hnvCap_bv :
      ((metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> (32 : BitVec 64))).toNat =
      nvCap := by
    rw [BitVec.toNat_mul, hnvBv, hcapBv, Nat.mod_eq_of_lt (by omega)]
  have h2nvCap_bv : ((2 : BitVec 64) *
      ((metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> (32 : BitVec 64)))).toNat =
      2 * nvCap := by
    rw [BitVec.toNat_mul, hnvCap_bv, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨hnvBv, hcapBv, hwneg_eq, hwlimbsBv, hnvCap_le,
    addr_mul8 workPtr _ nvCap hnvCap_bv,
    addr_mul8 workPtr _ (2 * nvCap) h2nvCap_bv,
    addr_mul8_add workPtr (2 * nvCap) _ _ (by omega) hnvBv (by omega), ?_,
    addr_mul8_add workPtr (2 * nvCap + 2 * (metaWord.toNat % 2 ^ 32)) 2 2
      (by omega) rfl (by omega),
    addr_mul8_add workPtr (2 * nvCap + 2 * (metaWord.toNat % 2 ^ 32) + 2) _ _
      (by omega) hcapBv (by omega)⟩
  have := addr_mul8_add workPtr (2 * nvCap + metaWord.toNat % 2 ^ 32)
    (metaWord &&& (4294967295 : BitVec 64)) (metaWord.toNat % 2 ^ 32) (by omega) hnvBv (by omega)
  simpa [nlenPtr, coeffPtr, show 2 * nvCap + metaWord.toNat % 2 ^ 32 + metaWord.toNat % 2 ^ 32 =
    2 * nvCap + 2 * (metaWord.toNat % 2 ^ 32) by omega] using this

/-- `lfk_accum_hyp_bn` satisfies `lfkAccumHypBnSpec`. -/
public theorem lfk_accum_hyp_bn_wp (Γ : Env)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hAddAcc : Γ.Has "lfk_bn_add_acc" lfkBnAddAccSpec) :
    ∀ xs m Q X, lfkAccumHypBnSpec xs m Q X → Func.wp Γ lfk_accum_hyp_bn_body xs m Q X := by
  rintro ⟨termsPtr, nt, wptr, wdesc, workPtr, metaWord, ⟨⟩⟩ mem Q X
    ⟨ts, wWs, posWs, negWs, plenWs, nlenWs, coeffWs, prodWs, sumWs, R,
     hm, htsl, htfit, hwl, hwcap, hposl, hnegl, hplenl, hnlenl, hcoeffl, hprodl, hsuml,
     hnvPos, hnvLe, hcapGe, hcapLe, hlenOk, hQ⟩
  let nVars := metaWord.toNat % 2 ^ 32
  let accCap := metaWord.toNat / 2 ^ 32
  let wneg := wdesc &&& 1#64
  let wlimbs := wdesc.toNat / 2
  let nvCap := nVars * accCap
  let terms := decodeTerms ts 0 nt.toNat
  have htmLen : terms.length = nt.toNat := decodeTerms_length ts 0 nt.toNat
  let negPtr := workPtr + BitVec.ofNat 64 (8 * nvCap)
  let plenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))
  let nlenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))
  let coeffPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))
  let prodPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))
  let sumPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))
  obtain ⟨hnvBv, hcapBv, hwneg_eq, hwlimbsBv, hnvCap_le, ha_neg, ha_plen, ha_nlen,
    ha_coeff, ha_prod, ha_sum⟩ :=
    lfk_bn_hyp_meta_ptrs workPtr metaWord wdesc (nVars := nVars) (accCap := accCap)
      (wneg := wneg) (wlimbs := wlimbs) rfl rfl rfl rfl hnvLe hcapLe
  unfold Func.wp lfk_accum_hyp_bn_body
  wp_unfold
  refine wp_loop_inv (ts := [i64])
    (fun (t, ()) ml => ∃ posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' : List (BitVec 64),
      t.toNat ≤ nt.toNat ∧
      posWs'.length = nvCap ∧ negWs'.length = nvCap ∧
      plenWs'.length = nVars ∧ nlenWs'.length = nVars ∧
      coeffWs'.length = 1 ∧ prodWs'.length = accCap ∧ sumWs'.length = accCap ∧
      (array64 termsPtr ts ⋆ array64 wptr wWs ⋆ array64 workPtr posWs' ⋆ array64 negPtr negWs' ⋆
       array64 plenPtr plenWs' ⋆ array64 nlenPtr nlenWs' ⋆ array64 coeffPtr coeffWs' ⋆
       array64 prodPtr prodWs' ⋆ array64 sumPtr sumWs' ⋆ R) ml ∧
      (∀ tm ∈ terms.take t.toNat, tm.var < nVars) ∧
      (∀ v < nVars,
        (plenWs'.getD v 0#64).toNat ≤ accCap ∧ (nlenWs'.getD v 0#64).toNat ≤ accCap ∧
        accValBn posWs' negWs' plenWs' nlenWs' v accCap =
          accValBn posWs negWs plenWs nlenWs v accCap +
            signedMag (limbsVal (wWs.take wlimbs)) wneg * termsCoeff (terms.take t.toNat) v))
    (fun (t, ()) _ => nt.toNat - t.toNat) (fun J hJ => ?_) (fun J (t, ()) ml hi ih => ?_)
  · wp_unfold
    exact hJ (0#64, ()) mem ⟨posWs, negWs, plenWs, nlenWs, coeffWs, prodWs, sumWs,
      Nat.zero_le _, hposl, hnegl, hplenl, hnlenl, hcoeffl, hprodl, hsuml, hm,
      fun _ h => by simp at h,
      fun v hv => ⟨(hlenOk v hv).1, (hlenOk v hv).2, by simp [termsCoeff]⟩⟩
  · rcases hi with ⟨posWs', negWs', plenWs', nlenWs', coeffWs', prodWs', sumWs',
      htl, hposl', hnegl', hplenl', hnlenl', hcoeffl', hprodl', hsuml', hml, hvars, hacc⟩
    dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have ht_lt_nt : t.toNat < nt.toNat := by simpa [BitVec.ult] using hlt
      have ht_lt : t.toNat < terms.length := by rw [htmLen]; exact ht_lt_nt
      have ht1 : (t + 1).toNat = t.toNat + 1 := by bv_omega
      have ha_v : termsPtr + 2 * t * 8 = termsPtr + BitVec.ofNat 64 (8 * (2 * t.toNat)) :=
        addr_mul8 termsPtr (2 * t) (2 * t.toNat) (by bv_omega)
      have ha_c : termsPtr + (2 * t + 1) * 8 =
          termsPtr + BitVec.ofNat 64 (8 * (2 * t.toNat + 1)) :=
        addr_mul8 termsPtr (2 * t + 1) (2 * t.toNat + 1) (by bv_omega)
      let vW := ts[2 * t.toNat]'(by omega)
      let cW := ts[2 * t.toNat + 1]'(by omega)
      have hvW_gd : vW = ts.getD (2 * t.toNat) 0#64 := lfk_getElem_getD0 ts _ (by omega)
      have hcW_gd : cW = ts.getD (2 * t.toNat + 1) 0#64 := lfk_getElem_getD0 ts _ (by omega)
      have htm_eq : terms[t.toNat]'ht_lt = ⟨vW.toNat, cW.toInt⟩ := by
        rw [hvW_gd, hcW_gd]; simpa [terms] using decodeTerms_getElem ts 0 nt.toNat t.toNat ht_lt_nt
      have hml_t : (array64 termsPtr ts ⋆ (array64 wptr wWs ⋆ array64 workPtr posWs' ⋆
          array64 negPtr negWs' ⋆ array64 plenPtr plenWs' ⋆ array64 nlenPtr nlenWs' ⋆
          array64 coeffPtr coeffWs' ⋆ array64 prodPtr prodWs' ⋆ array64 sumPtr sumWs' ⋆ R)) ml := by
        framecalc using hml
      have hld_v : loadVal ml i64 (termsPtr + 2 * t * 8) = some vW := by
        rw [ha_v]; exact loadVal_array64 (by omega) hml_t
      have hld_c : loadVal ml i64 (termsPtr + (2 * t + 1) * 8) = some cW := by
        rw [ha_c]; exact loadVal_array64 (by omega) hml_t
      refine ⟨vW, hld_v, cW, hld_c,
        fun _ => hQ 0#64 posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' ml
          hposl' hnegl' hplenl' hnlenl' hcoeffl' hprodl' hsuml' hml (fun h => absurd rfl h),
        fun hv_ok => ?_⟩
      have hv_lt : vW.toNat < nVars := by
        have h1 : ¬ (metaWord &&& 4294967295).toNat ≤ vW.toNat := by
          simpa [BitVec.ule] using hv_ok
        omega
      refine wp_join_group (ts := []) (fun _ m' =>
        ∃ posWs1 negWs1 plenWs1 nlenWs1 coeffWs1 prodWs1 sumWs1 : List (BitVec 64),
          posWs1.length = nvCap ∧ negWs1.length = nvCap ∧
          plenWs1.length = nVars ∧ nlenWs1.length = nVars ∧
          coeffWs1.length = 1 ∧ prodWs1.length = accCap ∧ sumWs1.length = accCap ∧
          (array64 termsPtr ts ⋆ array64 wptr wWs ⋆ array64 workPtr posWs1 ⋆ array64 negPtr negWs1 ⋆
           array64 plenPtr plenWs1 ⋆ array64 nlenPtr nlenWs1 ⋆ array64 coeffPtr coeffWs1 ⋆
           array64 prodPtr prodWs1 ⋆ array64 sumPtr sumWs1 ⋆ R) m' ∧
          (∀ u < nVars,
            (plenWs1.getD u 0#64).toNat ≤ accCap ∧ (nlenWs1.getD u 0#64).toNat ≤ accCap ∧
            accValBn posWs1 negWs1 plenWs1 nlenWs1 u accCap =
              accValBn posWs' negWs' plenWs' nlenWs' u accCap +
                (if vW.toNat = u then
                  signedMag (limbsVal (wWs.take wlimbs)) wneg * cW.toInt else 0)))
        ?_ ?_
      · rintro _ ⟨⟩ m' ⟨pos1, neg1, pl1, nl1, cf1, pr1, sm1,
            hp1, hn1, hpl1, hnl1, hcf1, hpr1, hsm1, hm', hupd⟩
        dsimp only [Blocks.get_here]; wp_unfold
        refine ih (t + 1, ()) m' (by dsimp only; omega)
          ⟨pos1, neg1, pl1, nl1, cf1, pr1, sm1, by omega, hp1, hn1, hpl1, hnl1, hcf1, hpr1, hsm1,
            hm', ?_, ?_⟩
        · intro tm htm
          rw [ht1, List.take_succ_eq_append_getElem ht_lt, List.mem_append,
            List.mem_singleton] at htm
          rcases htm with hprev | rfl
          · exact hvars tm hprev
          · rw [htm_eq]; exact hv_lt
        · intro u hu
          obtain ⟨hpu, hnu, hau⟩ := hupd u hu
          refine ⟨hpu, hnu, ?_⟩
          rw [ht1, termsCoeff_take_succ terms ht_lt u, htm_eq, Int.mul_add, ← Int.add_assoc,
            ← (hacc u hu).2.2, hau]
          split <;> simp
      · intro Jskip hJskip
        have hskip : ∀ (hz : signedMag (limbsVal (wWs.take wlimbs)) wneg * cW.toInt = 0),
            Jskip () ml := by
          intro hz
          exact hJskip () ml ⟨posWs', negWs', plenWs', nlenWs', coeffWs', prodWs', sumWs',
            hposl', hnegl', hplenl', hnlenl', hcoeffl', hprodl', hsuml', hml,
            fun u hu => ⟨(hacc u hu).1, (hacc u hu).2.1, by split <;> simp [hz]⟩⟩
        wp_unfold
        refine ⟨fun hwl_nz => ⟨fun hcw_nz => ?_, fun hcw_z => hskip (by rw [hcw_z]; simp)⟩,
          fun hwl_z => hskip (by
            have h0 : wdesc >>> (1 : BitVec 64) = 0#64 := hwl_z
            have hw0 : wlimbs = 0 := by rw [← hwlimbsBv, h0]; rfl
            rw [hw0]; simp [signedMag])⟩
        let cneg := cW >>> (63 : BitVec 64)
        have hcneg : cneg = 0#64 ∨ cneg = 1#64 := bv_shr63_eq cW
        refine wp_join_group (ts := [i64]) (fun cm m' => m' = ml ∧
            cm.1 = (if cneg ≠ 0#64 then 0#64 - cW else cW)) ?_ ?_
        · rintro _ ⟨cmag, ⟨⟩⟩ m_cm ⟨hm_cm, hcmag⟩
          subst m_cm; dsimp only [Blocks.get_here] at hcmag ⊢
          have hcRaw : signedMag cmag.toNat cneg = cW.toInt := by
            rw [hcmag]; exact signedMag_of_raw cW
          wp_unfold
          have hptr_cf : workPtr + (2 : BitVec 64) *
              ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
              (metaWord &&& (4294967295 : BitVec 64)) * 8 +
              (metaWord &&& (4294967295 : BitVec 64)) * 8 = coeffPtr := by
            rw [ha_plen, ha_nlen, ha_coeff]
          have hptr_pr : workPtr + (2 : BitVec 64) *
              ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
              (metaWord &&& (4294967295 : BitVec 64)) * 8 +
              (metaWord &&& (4294967295 : BitVec 64)) * 8 + (2 : BitVec 64) * 8 = prodPtr := by
            rw [hptr_cf, ha_prod]
          have hptr_sm : workPtr + (2 : BitVec 64) *
              ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
              (metaWord &&& (4294967295 : BitVec 64)) * 8 +
              (metaWord &&& (4294967295 : BitVec 64)) * 8 + (2 : BitVec 64) * 8 +
              (metaWord >>> (32 : BitVec 64)) * 8 = sumPtr := by
            rw [hptr_pr, ha_sum]
          have hcf_addr : coeffPtr + 0 * 8 = coeffPtr + BitVec.ofNat 64 (8 * 0) := by bv_omega
          have hml_cf : (array64 coeffPtr coeffWs' ⋆
              (array64 termsPtr ts ⋆ array64 wptr wWs ⋆ array64 workPtr posWs' ⋆
               array64 negPtr negWs' ⋆ array64 plenPtr plenWs' ⋆ array64 nlenPtr nlenWs' ⋆
               array64 prodPtr prodWs' ⋆ array64 sumPtr sumWs' ⋆ R)) ml := by
            framecalc using hml
          obtain ⟨hst_ok, hst_mem⟩ := store_array64 cmag (i := 0) (by omega) hml_cf
          have hcf_all : workPtr + (2 : BitVec 64) *
              ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
              (metaWord &&& (4294967295 : BitVec 64)) * 8 +
              (metaWord &&& (4294967295 : BitVec 64)) * 8 + 0 * 8 =
              coeffPtr + BitVec.ofNat 64 (8 * 0) := by rw [hptr_cf, hcf_addr]
          refine ⟨by change storeOk ml i64 (workPtr + (2 : BitVec 64) *
              ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
              (metaWord &&& (4294967295 : BitVec 64)) * 8 +
              (metaWord &&& (4294967295 : BitVec 64)) * 8 + 0 * 8); rw [hcf_all]; exact hst_ok, ?_⟩
          let m_cf := storeMem ml i64 (coeffPtr + BitVec.ofNat 64 (8 * 0)) cmag
          have hm_cf_eq : storeMem ml i64 (workPtr + (2 : BitVec 64) *
              ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
              (metaWord &&& (4294967295 : BitVec 64)) * 8 +
              (metaWord &&& (4294967295 : BitVec 64)) * 8 + 0 * 8) cmag = m_cf := by
            rw [hcf_all]
          let coeffWs1 := coeffWs'.set 0 cmag
          have hcf1_len : coeffWs1.length = 1 := by simp [coeffWs1, hcoeffl']
          have hcf1_val : limbsVal (coeffWs1.take 1) = cmag.toNat := by
            cases coeffWs' with
            | nil => simp at hcoeffl'
            | cons x rest =>
              cases rest with
              | nil => simp [coeffWs1, limbsVal]
              | cons _ _ => simp at hcoeffl'
          refine ⟨fun r m_mul => ∃ prodWs1 : List (BitVec 64),
              prodWs1.length = accCap ∧
              r.1.toNat ≤ accCap ∧
              limbsVal (prodWs1.take r.1.toNat) = limbsVal (wWs.take wlimbs) * cmag.toNat ∧
              (array64 termsPtr ts ⋆ array64 wptr wWs ⋆ array64 workPtr posWs' ⋆
               array64 negPtr negWs' ⋆ array64 plenPtr plenWs' ⋆ array64 nlenPtr nlenWs' ⋆
               array64 coeffPtr coeffWs1 ⋆ array64 prodPtr prodWs1 ⋆
               array64 sumPtr sumWs' ⋆ R) m_mul,
            X, ?_, ?_, fun _ _ _ _ h => h⟩
          · have hm_mul_in :
                (array64 wptr wWs ⋆ array64 coeffPtr coeffWs1 ⋆ array64 prodPtr prodWs' ⋆
                 (array64 termsPtr ts ⋆ array64 workPtr posWs' ⋆ array64 negPtr negWs' ⋆
                  array64 plenPtr plenWs' ⋆ array64 nlenPtr nlenWs' ⋆
                  array64 sumPtr sumWs' ⋆ R)) m_cf := by
              dsimp only [m_cf, coeffWs1]; framecalc using hst_mem
            change Γ "bn_mul" [i64, i64, i64, i64, i64] [i64] (wptr, wdesc >>> (1 : BitVec 64),
              workPtr + (2 : BitVec 64) *
                ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                (metaWord &&& (4294967295 : BitVec 64)) * 8 +
                (metaWord &&& (4294967295 : BitVec 64)) * 8,
              1, workPtr + (2 : BitVec 64) *
                ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                (metaWord &&& (4294967295 : BitVec 64)) * 8 +
                (metaWord &&& (4294967295 : BitVec 64)) * 8 + (2 : BitVec 64) * 8, ())
              (storeMem ml i64 (workPtr + (2 : BitVec 64) *
                ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                (metaWord &&& (4294967295 : BitVec 64)) * 8 +
                (metaWord &&& (4294967295 : BitVec 64)) * 8 + 0 * 8) cmag) _ X
            rw [hptr_cf, ha_prod, hcf_addr]
            exact hMul _ m_cf _ X ⟨wWs, coeffWs1, prodWs', _,
              by rw [hwlimbsBv]; exact hwl,
              by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega,
              by rw [hwlimbsBv, show (1 : BitVec 64).toNat = 1 from rfl]; omega,
              by rw [hwlimbsBv, show (1 : BitVec 64).toNat = 1 from rfl]; omega, hm_mul_in,
              fun prodWs1 m_mul hpl1 htn hval hm_mul => by
                rw [hwlimbsBv, show (1 : BitVec 64).toNat = 1 from rfl, hcf1_val] at htn hval ⊢
                have htn_eq :
                    (BitVec.ofNat 64 (limbLenNat (limbsVal (wWs.take wlimbs) * cmag.toNat))).toNat =
                    limbLenNat (limbsVal (wWs.take wlimbs) * cmag.toNat) := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                exact ⟨prodWs1, by omega, by rw [htn_eq]; omega, by rw [htn_eq]; exact hval,
                  by framecalc using hm_mul⟩⟩
          · rintro ⟨plenBv, ⟨⟩⟩ m_mul ⟨prodWs1, hpr1l, hplen_le, hprod_val, hm_mul⟩
            dsimp only at hplen_le hprod_val
            rw [wp]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals]
            refine wp_join_group (ts := []) (fun _ m' => Jskip () m')
              (fun _ _ _ h => by dsimp only [Blocks.get_here]; wp_unfold; exact h)
              (fun Jp hJp => ?_)
            wp_unfold
            have hpsign_eq : (wneg ^^^ cneg = 0#64 ↔ wneg = cneg) := by
              rcases hwneg_eq with hw | hw <;> rcases hcneg with hc | hc <;>
                rw [hw, hc] <;> decide
            refine ⟨fun hps0 => ?_, fun hps1 => ?_⟩
            · -- Positive accumulator
              have hweq : wneg = cneg := hpsign_eq.mp hps0
              have hprod_sign : signedMag (limbsVal (wWs.take wlimbs)) wneg * cW.toInt =
                  ((limbsVal (wWs.take wlimbs) * cmag.toNat : Nat) : Int) := by
                rw [← hcRaw, ← hweq]
                rcases hwneg_eq with hw | hw <;> rw [hw] <;>
                  simp [signedMag, Int.natCast_mul, Int.neg_mul_neg]
              have hld_pl : loadVal m_mul i64 (plenPtr + vW * 8) =
                  some (plenWs'[vW.toNat]'(by omega)) := by
                rw [addr_mul8 plenPtr vW vW.toNat rfl]
                exact loadVal_array64 (by omega) (by framecalc using hm_mul)
              refine ⟨plenWs'[vW.toNat]'(by omega),
                by change loadVal m_mul i64 (workPtr + (2 : BitVec 64) *
                    ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                    vW * 8) = _; rw [ha_plen]; exact hld_pl, ?_⟩
              have hvc_le : vW.toNat * accCap ≤ nvCap := Nat.mul_le_mul_right accCap (by omega)
              have hptr_v : workPtr + vW * (metaWord >>> (32 : BitVec 64)) * 8 =
                  workPtr + BitVec.ofNat 64 (8 * (vW.toNat * accCap)) :=
                addr_mul8 workPtr _ (vW.toNat * accCap)
                  (by rw [BitVec.toNat_mul, hcapBv, Nat.mod_eq_of_lt (by omega)])
              have hpl_ptr : workPtr + (2 : BitVec 64) *
                  ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                  vW * 8 = plenPtr + BitVec.ofNat 64 (8 * vW.toNat) := by
                rw [ha_plen, addr_mul8 plenPtr vW vW.toNat rfl]
              have hm_side : (array64 workPtr posWs' ⋆ array64 plenPtr plenWs' ⋆
                  array64 prodPtr prodWs1 ⋆ array64 sumPtr sumWs' ⋆
                  (array64 termsPtr ts ⋆ array64 wptr wWs ⋆ array64 negPtr negWs' ⋆
                   array64 nlenPtr nlenWs' ⋆ array64 coeffPtr coeffWs1 ⋆ R)) m_mul := by
                framecalc using hm_mul
              have hSide := lfk_bn_update_side hAddAcc (Q := Q) (X := X)
                (arrPtr := workPtr) (lenPtr := plenPtr) (prodPtr := prodPtr) (sumPtr := sumPtr)
                (accPtr := workPtr + vW * (metaWord >>> (32 : BitVec 64)) * 8)
                (lenElemPtr := workPtr + (2 : BitVec 64) *
                  ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                  vW * 8)
                (accCapBv := metaWord >>> (32 : BitVec 64)) (plenBv := plenBv)
                hv_lt hcapBv hcapGe hcapLe hposl' hplenl' hpr1l hsuml'
                (hacc vW.toNat hv_lt).1 hplen_le hprod_val hptr_v hpl_ptr (by omega) hm_side
                (fun pos1 sm1 m1 hp1 hsm1 hm1 =>
                  hQ 0#64 pos1 negWs' plenWs' nlenWs' coeffWs1 prodWs1 sm1 m1
                    hp1 hnegl' hplenl' hnlenl' hcf1_len hpr1l hsm1 (by framecalc using hm1)
                    (fun h => absurd rfl h))
                Jp
                (fun pos1 pl1 sm1 m2 hp1 hpl1 hsm1 hm2 ⟨hvl_le, hlen_ne, hslot_eq, hslot_ne⟩ =>
                  hJp () m2 (hJskip () m2 ⟨pos1, negWs', pl1, nlenWs', coeffWs1, prodWs1, sm1,
                    hp1, hnegl', hpl1, hnlenl', hcf1_len, hpr1l, hsm1, by framecalc using hm2,
                    fun u hu => by
                      by_cases huv : u = vW.toNat
                      · subst huv
                        refine ⟨hvl_le, (hacc vW.toNat hv_lt).2.1, ?_⟩
                        unfold accValBn
                        rw [hslot_eq, hprod_sign]; simp only [↓reduceIte, Int.natCast_add]; omega
                      · refine ⟨by rw [hlen_ne u huv]; exact (hacc u hu).1, (hacc u hu).2.1, ?_⟩
                        unfold accValBn
                        rw [hslot_ne u huv]; simp only [Ne.symm huv, ↓reduceIte, Int.add_zero]⟩))
              change wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                "lfk_bn_add_acc"
                (Arg.var (workPtr + vW * (metaWord >>> (32 : BitVec 64)) * 8),
                 Arg.var (plenWs'[vW.toNat]'(by omega)), Arg.var (metaWord >>> (32 : BitVec 64)),
                 Arg.var (workPtr + (2 : BitVec 64) *
                   ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                   (metaWord &&& (4294967295 : BitVec 64)) * 8 +
                   (metaWord &&& (4294967295 : BitVec 64)) * 8 + (2 : BitVec 64) * 8),
                 Arg.var plenBv,
                 Arg.var (workPtr + (2 : BitVec 64) *
                   ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                   (metaWord &&& (4294967295 : BitVec 64)) * 8 +
                   (metaWord &&& (4294967295 : BitVec 64)) * 8 + (2 : BitVec 64) * 8 +
                   (metaWord >>> (32 : BitVec 64)) * 8), PUnit.unit)
                fun p => Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                    args := (Arg.var p.fst, Arg.imm 18446744073709551615, PUnit.unit) }
                  fun p_1 => Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                    (Expr.store (t := i64) (Arg.var p.fst) (Arg.var (workPtr + (2 : BitVec 64) *
                      ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                      vW * 8)) (Expr.jump Jp PUnit.unit))) m_mul
              rw [hptr_pr, ha_sum]; exact hSide
            · -- Negative accumulator
              have hwne : wneg ≠ cneg := fun h => hps1 (hpsign_eq.mpr h)
              have hprod_sign : signedMag (limbsVal (wWs.take wlimbs)) wneg * cW.toInt =
                  -((limbsVal (wWs.take wlimbs) * cmag.toNat : Nat) : Int) := by
                rw [← hcRaw]
                rcases hwneg_eq with hw0 | hw1 <;> rcases hcneg with hc0 | hc1
                · rw [hw0, hc0] at hwne; exact absurd rfl hwne
                · rw [hw0, hc1]; simp [signedMag, show (1#64 : BitVec 64) ≠ 0#64 by decide,
                    Int.natCast_mul, Int.mul_neg]
                · rw [hw1, hc0]; simp [signedMag, show (1#64 : BitVec 64) ≠ 0#64 by decide,
                    Int.natCast_mul, Int.neg_mul]
                · rw [hw1, hc1] at hwne; exact absurd rfl hwne
              have hld_nl : loadVal m_mul i64 (nlenPtr + vW * 8) =
                  some (nlenWs'[vW.toNat]'(by omega)) := by
                rw [addr_mul8 nlenPtr vW vW.toNat rfl]
                exact loadVal_array64 (by omega) (by framecalc using hm_mul)
              refine ⟨nlenWs'[vW.toNat]'(by omega),
                by change loadVal m_mul i64 (workPtr + (2 : BitVec 64) *
                    ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                    (metaWord &&& (4294967295 : BitVec 64)) * 8 + vW * 8) = _
                   rw [ha_plen, ha_nlen]; exact hld_nl, ?_⟩
              have hvc_le : vW.toNat * accCap ≤ nvCap := Nat.mul_le_mul_right accCap (by omega)
              have hptr_v : workPtr + (metaWord &&& (4294967295 : BitVec 64)) *
                  (metaWord >>> (32 : BitVec 64)) * 8 +
                  vW * (metaWord >>> (32 : BitVec 64)) * 8 =
                  negPtr + BitVec.ofNat 64 (8 * (vW.toNat * accCap)) := by
                rw [ha_neg]
                exact addr_mul8 negPtr _ (vW.toNat * accCap)
                  (by rw [BitVec.toNat_mul, hcapBv, Nat.mod_eq_of_lt (by omega)])
              have hnl_ptr : workPtr + (2 : BitVec 64) *
                  ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                  (metaWord &&& (4294967295 : BitVec 64)) * 8 + vW * 8 =
                  nlenPtr + BitVec.ofNat 64 (8 * vW.toNat) := by
                rw [ha_plen, ha_nlen, addr_mul8 nlenPtr vW vW.toNat rfl]
              have hm_side : (array64 negPtr negWs' ⋆ array64 nlenPtr nlenWs' ⋆
                  array64 prodPtr prodWs1 ⋆ array64 sumPtr sumWs' ⋆
                  (array64 termsPtr ts ⋆ array64 wptr wWs ⋆ array64 workPtr posWs' ⋆
                   array64 plenPtr plenWs' ⋆ array64 coeffPtr coeffWs1 ⋆ R)) m_mul := by
                framecalc using hm_mul
              have hSide := lfk_bn_update_side hAddAcc (Q := Q) (X := X)
                (arrPtr := negPtr) (lenPtr := nlenPtr) (prodPtr := prodPtr) (sumPtr := sumPtr)
                (accPtr := workPtr + (metaWord &&& (4294967295 : BitVec 64)) *
                  (metaWord >>> (32 : BitVec 64)) * 8 + vW * (metaWord >>> (32 : BitVec 64)) * 8)
                (lenElemPtr := workPtr + (2 : BitVec 64) *
                  ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                  (metaWord &&& (4294967295 : BitVec 64)) * 8 + vW * 8)
                (accCapBv := metaWord >>> (32 : BitVec 64)) (plenBv := plenBv)
                hv_lt hcapBv hcapGe hcapLe hnegl' hnlenl' hpr1l hsuml'
                (hacc vW.toNat hv_lt).2.1 hplen_le hprod_val hptr_v hnl_ptr (by omega) hm_side
                (fun neg1 sm1 m1 hn1 hsm1 hm1 =>
                  hQ 0#64 posWs' neg1 plenWs' nlenWs' coeffWs1 prodWs1 sm1 m1
                    hposl' hn1 hplenl' hnlenl' hcf1_len hpr1l hsm1 (by framecalc using hm1)
                    (fun h => absurd rfl h))
                Jp
                (fun neg1 nl1 sm1 m2 hn1 hnl1 hsm1 hm2 ⟨hvl_le, hlen_ne, hslot_eq, hslot_ne⟩ =>
                  hJp () m2 (hJskip () m2 ⟨posWs', neg1, plenWs', nl1, coeffWs1, prodWs1, sm1,
                    hposl', hn1, hplenl', hnl1, hcf1_len, hpr1l, hsm1, by framecalc using hm2,
                    fun u hu => by
                      by_cases huv : u = vW.toNat
                      · subst huv
                        refine ⟨(hacc vW.toNat hv_lt).1, hvl_le, ?_⟩
                        unfold accValBn
                        rw [hslot_eq, hprod_sign]; simp only [↓reduceIte, Int.natCast_add]; omega
                      · refine ⟨(hacc u hu).1, by rw [hlen_ne u huv]; exact (hacc u hu).2.1, ?_⟩
                        unfold accValBn
                        rw [hslot_ne u huv]; simp only [Ne.symm huv, ↓reduceIte, Int.add_zero]⟩))
              change wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                "lfk_bn_add_acc"
                (Arg.var (workPtr + (metaWord &&& (4294967295 : BitVec 64)) *
                   (metaWord >>> (32 : BitVec 64)) * 8 + vW * (metaWord >>> (32 : BitVec 64)) * 8),
                 Arg.var (nlenWs'[vW.toNat]'(by omega)), Arg.var (metaWord >>> (32 : BitVec 64)),
                 Arg.var (workPtr + (2 : BitVec 64) *
                   ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                   (metaWord &&& (4294967295 : BitVec 64)) * 8 +
                   (metaWord &&& (4294967295 : BitVec 64)) * 8 + (2 : BitVec 64) * 8),
                 Arg.var plenBv,
                 Arg.var (workPtr + (2 : BitVec 64) *
                   ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                   (metaWord &&& (4294967295 : BitVec 64)) * 8 +
                   (metaWord &&& (4294967295 : BitVec 64)) * 8 + (2 : BitVec 64) * 8 +
                   (metaWord >>> (32 : BitVec 64)) * 8), PUnit.unit)
                fun p => Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                    args := (Arg.var p.fst, Arg.imm 18446744073709551615, PUnit.unit) }
                  fun p_1 => Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                    (Expr.store (t := i64) (Arg.var p.fst) (Arg.var (workPtr + (2 : BitVec 64) *
                      ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                      (metaWord &&& (4294967295 : BitVec 64)) * 8 + vW * 8))
                      (Expr.jump Jp PUnit.unit))) m_mul
              rw [hptr_pr, ha_sum]; exact hSide
        · intro Jcm hJcm; wp_unfold
          exact ⟨fun hne => hJcm (0 - cW, ()) ml ⟨rfl, by have h : cneg ≠ 0#64 := hne; simp [h]⟩,
            fun heq => hJcm (cW, ()) ml ⟨rfl, by have h : cneg = 0#64 := heq; simp [h]⟩⟩
    · have ht_ge : nt.toNat ≤ t.toNat := by simp [BitVec.ult] at hge; omega
      have htake : terms.take t.toNat = terms := by
        rw [show t.toNat = nt.toNat by omega, ← htmLen, List.take_length]
      rw [htake] at hvars hacc
      exact hQ 1#64 posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' ml
        hposl' hnegl' hplenl' hnlenl' hcoeffl' hprodl' hsuml' hml fun _ => ⟨hvars, hacc⟩

/-! ## 4. `lfk_check_eq_bn_wp` -/

/-- `lfk_check_eq_bn` satisfies `lfkCheckEqBnSpec`. -/
public theorem lfk_check_eq_bn_wp (Γ : Env)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec) :
    ∀ xs m Q X, lfkCheckEqBnSpec xs m Q X → Func.wp Γ lfk_check_eq_bn_body xs m Q X := by
  rintro ⟨workPtr, nVars, accCap, ⟨⟩⟩ mem Q X
    ⟨posWs, negWs, plenWs, nlenWs, R, hm, hposl, hnegl, hplenl, hnlenl, hnvLe, hcapLe, hlenOk, hQ⟩
  let nvCap := nVars.toNat * accCap.toNat
  have hnvCap_le : nvCap ≤ 0x100000 * 1026 := Nat.mul_le_mul hnvLe hcapLe
  have hnvCap_bv : (nVars * accCap).toNat = nvCap := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have h2nvCap_bv : (2 * (nVars * accCap)).toNat = 2 * nvCap := by
    rw [BitVec.toNat_mul, hnvCap_bv, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  let negPtr := workPtr + BitVec.ofNat 64 (8 * nvCap)
  let plenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))
  let nlenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars.toNat))
  have ha_neg : workPtr + nVars * accCap * 8 = negPtr := addr_mul8 workPtr _ nvCap hnvCap_bv
  have ha_plen : workPtr + 2 * (nVars * accCap) * 8 = plenPtr :=
    addr_mul8 workPtr _ (2 * nvCap) h2nvCap_bv
  have ha_nlen : plenPtr + nVars * 8 = nlenPtr :=
    addr_mul8_add workPtr (2 * nvCap) nVars nVars.toNat (by omega) rfl (by omega)
  unfold Func.wp lfk_check_eq_bn_body
  wp_unfold
  refine wp_loop_inv (ts := [i64])
    (fun (v, ()) ml => ml = mem ∧ v.toNat ≤ nVars.toNat ∧
      (∀ u < v.toNat, accValBn posWs negWs plenWs nlenWs u accCap.toNat = 0))
    (fun (v, ()) _ => nVars.toNat - v.toNat) (fun J hJ => ?_) (fun J (v, ()) ml hi ih => ?_)
  · wp_unfold
    exact hJ (0#64, ()) mem ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rcases hi with ⟨rfl, hvl, hzero⟩
    dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hv_lt : v.toNat < nVars.toNat := by simpa [BitVec.ult] using hlt
      have hld_pl : loadVal ml i64 (plenPtr + v * 8) = some (plenWs[v.toNat]'(by omega)) := by
        rw [addr_mul8 plenPtr v v.toNat rfl]
        exact loadVal_array64 (by omega) (by framecalc using hm)
      have hld_nl : loadVal ml i64 (nlenPtr + v * 8) = some (nlenWs[v.toNat]'(by omega)) := by
        rw [addr_mul8 nlenPtr v v.toNat rfl]
        exact loadVal_array64 (by omega) (by framecalc using hm)
      rw [ha_plen, ha_nlen]
      refine ⟨plenWs[v.toNat]'(by omega), hld_pl, nlenWs[v.toNat]'(by omega), hld_nl, ?_⟩
      have hv_cap_le : (v.toNat + 1) * accCap.toNat ≤ nvCap :=
        Nat.mul_le_mul_right accCap.toNat hv_lt
      have hsucc_v : (v.toNat + 1) * accCap.toNat = v.toNat * accCap.toNat + accCap.toNat :=
        Nat.succ_mul v.toNat accCap.toNat
      have hvc_le : v.toNat * accCap.toNat ≤ nvCap := Nat.mul_le_mul_right accCap.toNat (by omega)
      have hpsl := array64_slice workPtr posWs (v.toNat * accCap.toNat) accCap.toNat
        (by omega) (by omega)
      have hnsl := array64_slice negPtr negWs (v.toNat * accCap.toNat) accCap.toNat
        (by omega) (by omega)
      have hptr_p : workPtr + v * accCap * 8 =
          workPtr + BitVec.ofNat 64 (8 * (v.toNat * accCap.toNat)) :=
        addr_mul8 workPtr _ (v.toNat * accCap.toNat)
          (by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)])
      have hptr_n : workPtr + nVars * accCap * 8 + v * accCap * 8 =
          negPtr + BitVec.ofNat 64 (8 * (v.toNat * accCap.toNat)) := by
        rw [ha_neg]
        exact addr_mul8 negPtr _ (v.toNat * accCap.toNat)
          (by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)])
      have hpSlot_len : (limbSlot posWs v.toNat accCap.toNat).length = accCap.toNat := by
        simp [limbSlot, List.length_take_of_le
          (show accCap.toNat ≤ (posWs.drop (v.toNat * accCap.toNat)).length by
            rw [List.length_drop]; omega)]
      have hnSlot_len : (limbSlot negWs v.toNat accCap.toNat).length = accCap.toNat := by
        simp [limbSlot, List.length_take_of_le
          (show accCap.toNat ≤ (negWs.drop (v.toNat * accCap.toNat)).length by
            rw [List.length_drop]; omega)]
      have hm_cmp : (array64 (workPtr + BitVec.ofNat 64 (8 * (v.toNat * accCap.toNat)))
            ((posWs.drop (v.toNat * accCap.toNat)).take accCap.toNat) ⋆
          array64 (negPtr + BitVec.ofNat 64 (8 * (v.toNat * accCap.toNat)))
            ((negWs.drop (v.toNat * accCap.toNat)).take accCap.toNat) ⋆
          (array64 workPtr (posWs.take (v.toNat * accCap.toNat)) ⋆
           array64 (workPtr + BitVec.ofNat 64 (8 * (v.toNat * accCap.toNat + accCap.toNat)))
             (posWs.drop (v.toNat * accCap.toNat + accCap.toNat)) ⋆
           array64 negPtr (negWs.take (v.toNat * accCap.toNat)) ⋆
           array64 (negPtr + BitVec.ofNat 64 (8 * (v.toNat * accCap.toNat + accCap.toNat)))
             (negWs.drop (v.toNat * accCap.toNat + accCap.toNat)) ⋆
           array64 plenPtr plenWs ⋆ array64 nlenPtr nlenWs ⋆ R)) ml := by
        have hm1 := hm
        rw [hpsl, hnsl] at hm1
        framecalc using hm1
      rw [hptr_p, hptr_n]
      refine ⟨fun r m' => m' = ml ∧
          r.1 = cmpResult64 (bnSlotVal posWs plenWs v.toNat accCap.toNat)
            (bnSlotVal negWs nlenWs v.toNat accCap.toNat),
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · exact hCmp _ ml _ X ⟨_, _, _,
          by dsimp only [Arg.val]; rw [lfk_getElem_getD0]
             exact Nat.le_trans (hlenOk v.toNat hv_lt).1
               (by rw [← limbSlot, hpSlot_len]; exact Nat.le_refl _),
          by dsimp only [Arg.val]; rw [lfk_getElem_getD0]
             exact Nat.le_trans (hlenOk v.toNat hv_lt).2
               (by rw [← limbSlot, hnSlot_len]; exact Nat.le_refl _),
          hm_cmp,
          ⟨rfl, by dsimp only [Arg.val]; simp only [bnSlotVal, limbSlot, lfk_getElem_getD0]⟩⟩
      · rintro ⟨c, ⟨⟩⟩ m' ⟨hm_eq, hc⟩
        subst m'
        dsimp only at hc
        wp_unfold
        refine ⟨fun _ => hQ 0#64 (fun h => absurd h (by decide)), fun hc0 => ?_⟩
        have hc0' : c = 0#64 := hc0
        have heq_val : bnSlotVal posWs plenWs v.toNat accCap.toNat =
            bnSlotVal negWs nlenWs v.toNat accCap.toNat :=
          eq_of_cmpResult64_zero (hc.symm.trans hc0')
        have hv1 : (v + 1).toNat = v.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        refine ih (v + 1, ()) ml (by dsimp only; omega) ⟨rfl, by omega, fun u hu => ?_⟩
        rw [hv1] at hu
        by_cases heq : u = v.toNat
        · subst heq; unfold accValBn; rw [heq_val]; omega
        · exact hzero u (by omega)
    · have hv_ge : nVars.toNat ≤ v.toNat := by simp [BitVec.ult] at hge; omega
      exact hQ 1#64 (fun _ u hu => hzero u (by omega))

end LeanQbe.T.Examples.GrindCheckers.Linarith
