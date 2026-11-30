/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_fill_u64
public import LeanQbe.T.Logic.CanonicalEnv
import Kraken.Separation
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_fill_u64` (`Proofs.Limits.kissat_fill_u64`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec.Limits

private theorem cell64_self_disjoint_false {a v0 v1 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell64 a v0 ⋆ cell64 a v1 ⋆ R) m) : False := by
  rw [sep_assoc] at h
  obtain ⟨_, h0⟩ := store_cell64 0#64 h
  have h1 : (cell64 a v1 ⋆ (cell64 a 0#64 ⋆ R)) (storeMem m i64 a 0#64) := by
    rwa [← sep_assoc, sep_comm (cell64 a 0#64), sep_assoc] at h0
  have hv0 := loadVal_cell64 h0
  have hv1 := loadVal_cell64 h1
  have h01 : v1 = 0#64 := Option.some.inj (hv1.symm.trans hv0)
  obtain ⟨_, h2⟩ := store_cell64 1#64 h
  have h3 : (cell64 a v1 ⋆ (cell64 a 1#64 ⋆ R)) (storeMem m i64 a 1#64) := by
    rwa [← sep_assoc, sep_comm (cell64 a 1#64), sep_assoc] at h2
  have hv2 := loadVal_cell64 h2
  have hv3 := loadVal_cell64 h3
  have h11 : v1 = 1#64 := Option.some.inj (hv3.symm.trans hv2)
  exact absurd (h01.symm.trans h11) (by decide)

private theorem array64_length_le {a : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) : xs.length ≤ 2 ^ 61 := by
  by_cases hle : xs.length ≤ 2 ^ 61
  · exact hle
  · exfalso
    have hlt : 2 ^ 61 < xs.length := Nat.lt_of_not_le hle
    rw [array64_focus a xs (i := 0) (by omega)] at h
    simp only [List.take_zero, array64_nil, emp_sep, Nat.mul_zero, Nat.zero_add,
      BitVec.add_zero] at h
    have hd : 2 ^ 61 - 1 < (xs.drop 1).length := by simp; omega
    rw [sep_assoc, array64_focus (a + 8) (xs.drop 1) (i := 2 ^ 61 - 1) hd, ← sep_assoc] at h
    have haddr : (a + 8) + BitVec.ofNat 64 (8 * (2 ^ 61 - 1)) = a := by
      rw [BitVec.add_assoc,
        show (8 : BitVec 64) + BitVec.ofNat 64 (8 * (2 ^ 61 - 1)) = 0#64 by decide,
        BitVec.add_zero]
    rw [haddr, ← sep_assoc, sep_assoc (cell64 a xs[0] ⋆ cell64 a _)] at h
    exact cell64_self_disjoint_false h

private theorem fill_step_list (xs : List (BitVec 64)) (val : BitVec 64) {i : Nat}
    (hi : i < xs.length) :
    (List.replicate i val ++ xs.drop i).set i val =
      List.replicate (i + 1) val ++ xs.drop (i + 1) := by
  apply List.ext_getElem?
  intro k
  by_cases hki : k = i
  · subst hki
    have hlt : k < (List.replicate k val ++ xs.drop k).length := by simp; omega
    rw [List.getElem?_set_self hlt, List.getElem?_append_left (by simp),
      List.getElem?_replicate]
    simp only [Nat.lt_succ_self, ↓reduceIte]
  · rw [List.getElem?_set_ne (Ne.symm hki)]
    by_cases hlt : k < i
    · rw [List.getElem?_append_left (by simp; omega)]
      rw [List.getElem?_append_left (by simp; omega)]
      simp [hlt, show k < i + 1 by omega]
    · have hkgt : i < k := by omega
      rw [List.getElem?_append_right (by simp; omega)]
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getElem?_drop]
      congr 1; omega

private theorem fill_unroll4_list (xs : List (BitVec 64)) (val : BitVec 64) {i : Nat}
    (hi : i + 4 ≤ xs.length) :
    ((((List.replicate i val ++ xs.drop i).set i val).set (i + 1) val).set
        (i + 2) val).set (i + 3) val =
      List.replicate (i + 4) val ++ xs.drop (i + 4) := by
  rw [fill_step_list xs val (by omega)]
  rw [fill_step_list xs val (by omega)]
  rw [fill_step_list xs val (by omega)]
  rw [fill_step_list xs val (by omega)]

public theorem kissat_fill_u64_wp (_Γ : Env) :
    ∀ a m Q X, fillU64Spec a m Q X → Func.wp _Γ kissat_fill_u64_body a m Q X := by
  intro (dst, n, val, ()) m Q X ⟨xs, R, hn_len, hn_bd, hm, hQ⟩
  have hxs_bd : xs.length ≤ 2 ^ 61 := array64_length_le hm
  unfold Func.wp kissat_fill_u64_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => i.toNat ≤ n.toNat ∧
          (array64 dst (List.replicate i.toNat val ++ xs.drop i.toNat) ⋆ R) ml)
        (fun (i, ()) _ => n.toNat - i.toNat) ?_ ?_
      · intro _ hLoop1
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨Nat.zero_le _, by simpa using hm⟩
      · rintro _ ⟨i, ⟨⟩⟩ ml ⟨hi_le, hml⟩ hLoop1
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic => (
              have hi4 : (i + 4#64).toNat ≤ n.toNat := by assumption
              bv_omega)
          · ftactic => (
              have hi4 : (i + 4#64).toNat ≤ n.toNat := by assumption
              refine ⟨by bv_omega, ?_⟩
              have hi4' : i.toNat + 4 ≤ n.toNat := by bv_omega
              have hex4 : BitVec.toNat (i + 4) = i.toNat + 4 := by bv_omega
              have hd0 : (i * 8#64).toNat / 8 = i.toNat := by bv_omega
              have hd1 : ((i + 1#64) * 8#64).toNat / 8 = i.toNat + 1 := by bv_omega
              have hd2 : ((i + 2#64) * 8#64).toNat / 8 = i.toNat + 2 := by bv_omega
              have hd3 : ((i + 3#64) * 8#64).toNat / 8 = i.toNat + 3 := by bv_omega
              rw [hex4, ← fill_unroll4_list xs val (by omega)]
              subst_eqs
              simp only [hd0, hd1, hd2, hd3] at *
              assumption)
          · ftactic => (
              refine wp_loop_inv (ts := [i64])
                (fun (j, ()) ml2 => j.toNat ≤ n.toNat ∧
                  (array64 dst (List.replicate j.toNat val ++ xs.drop j.toNat) ⋆ R) ml2)
                (fun (j, ()) _ => n.toNat - j.toNat) ?_ ?_
              · intro _ hLoop2
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨hi_le, hml⟩
              · rintro _ ⟨j, ⟨⟩⟩ ml2 ⟨hj_le, hml2⟩ hLoop2
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic => (
                      have hjlt : j.toNat < n.toNat := by assumption
                      bv_omega)
                  · ftactic => (
                      have hjlt : j.toNat < n.toNat := by assumption
                      refine ⟨by bv_omega, ?_⟩
                      have hj1 : BitVec.toNat (j + 1) = j.toNat + 1 := by bv_omega
                      have hd0 : (j * 8#64).toNat / 8 = j.toNat := by bv_omega
                      rw [hj1, ← fill_step_list xs val (by omega)]
                      subst_eqs
                      simp only [hd0] at *
                      assumption)
                  · ftactic => (
                      have hjge : ¬ j.toNat < n.toNat := by assumption
                      have hj_eq : j.toNat = n.toNat := by omega
                      rw [hj_eq] at hml2
                      exact hml2)))

end LeanQbe.T.Examples.Kissat.Proofs.Limits
