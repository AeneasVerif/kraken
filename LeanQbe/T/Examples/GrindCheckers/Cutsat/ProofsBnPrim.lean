/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# Mode 1 Signed-BigNum Primitive WP Proofs (`GrindCheckers.Cutsat.ProofsBnPrim`)

Complete FrameCalc WP soundness proofs (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for all `6` signed-magnitude BigNum helper functions in `ProgramBn`:
- `sbn_read_wp`
- `sbn_from_i64_wp`
- `sbn_add_signed_wp`
- `sbn_mul_acc_wp`
- `sbn_finish_wp`
- `sbn_finish_mod_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 1. Shared Signed-BigNum Slot & Accumulator Lemmas -/

public theorem sbnSlot_split2 (p : BitVec 64) (xs : List (BitVec 64)) (h2 : 2 ≤ xs.length) :
    array64 p xs = (array64 p (xs.take 2) ⋆ array64 (p + 16#64) (xs.drop 2)) := by
  simpa only [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] using array64_split_at p xs 2 h2

public theorem sbnSlot_join2 (p : BitVec 64) (h0 h1 : BitVec 64) (body : List (BitVec 64)) :
    (array64 p [h0, h1] ⋆ array64 (p + 16#64) body) = array64 p (h0 :: h1 :: body) := by
  have h := array64_append p [h0, h1] body
  simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] using h.symm

public theorem decodeSbnAt_cons2 (h0 h1 : BitVec 64) (body : List (BitVec 64)) :
    decodeSbnAt (h0 :: h1 :: body) 0 =
      if h0.toNat = 0 then Int.ofNat (limbsVal (body.take h1.toNat))
      else -Int.ofNat (limbsVal (body.take h1.toNat)) := by
  unfold decodeSbnAt; rfl

public theorem decodeSbnAt_eq_of_wf (xs : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf xs 0 maxLimbs) :
    let neg := (xs.getD 0 0#64).toNat
    let len := (xs.getD 1 0#64).toNat
    (neg = 0 ∨ neg = 1) ∧ len ≤ maxLimbs ∧ 2 + maxLimbs ≤ xs.length ∧
    (len = 0 → neg = 0) ∧
    (0 < len → xs.getD (2 + len - 1) 0#64 ≠ 0#64) ∧
    decodeSbnAt xs 0 =
      if neg = 0 then Int.ofNat (limbsVal ((xs.drop 2).take len))
      else -Int.ofNat (limbsVal ((xs.drop 2).take len)) := by
  rcases hwf with ⟨hblen, hneg, hlen, hzero, hnz⟩
  exact ⟨hneg, hlen, hblen, hzero, hnz, rfl⟩

private theorem limbsVal_eq_zero_of_take_zero (xs : List (BitVec 64)) :
    limbsVal (xs.take 0) = 0 := rfl

private theorem list_take1_drop2_set012 {α : Type _} (xs : List α) (a b c : α)
    (h : 3 ≤ xs.length) :
    ((((xs.set 0 a).set 1 b).set 2 c).drop 2).take 1 = [c] := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
  all_goals first | rfl | (simp at h)

private theorem limbLenNat_trimmed_of_wf {xs : List (BitVec 64)} {maxLimbs : Nat}
    (hwf : sbnSlotWf xs 0 maxLimbs) :
    let n := xs.getD 1 0#64
    limbLenNat (limbsVal ((xs.drop 2).take n.toNat)) = n.toNat := by
  rcases hwf with ⟨hblen, _, hlen, _, hnz⟩
  simp only [Nat.zero_add] at hblen hlen hnz
  dsimp only
  by_cases h0 : (xs.getD 1 0#64).toNat = 0
  · rw [h0, limbsVal_eq_zero_of_take_zero, limbLenNat_zero]
  · have hpos : 0 < (xs.getD 1 0#64).toNat := Nat.pos_of_ne_zero h0
    have hlt : (xs.getD 1 0#64).toNat ≤ (xs.drop 2).length := by rw [List.length_drop]; omega
    have hne : (xs.drop 2).take (xs.getD 1 0#64).toNat ≠ [] := by
      intro he; have hlen' := congrArg List.length he
      rw [List.length_take_of_le hlt] at hlen'; simp only [List.length_nil] at hlen'; omega
    have hlast : ((xs.drop 2).take (xs.getD 1 0#64).toNat).getLast! ≠ 0#64 := by
      rw [list_getLast!_eq_getLast _ hne, List.getLast_eq_getElem hne]
      simp only [List.length_take_of_le hlt, List.getElem_take, List.getElem_drop]
      have hnz' := hnz hpos
      have hltA : 2 + (xs.getD 1 0#64).toNat - 1 < xs.length := by omega
      have hltB : 2 + ((xs.getD 1 0#64).toNat - 1) < xs.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltA, Option.getD_some] at hnz'
      rw [← getElem!_pos xs (2 + ((xs.getD 1 0#64).toNat - 1)) hltB,
        show 2 + ((xs.getD 1 0#64).toNat - 1) = 2 + (xs.getD 1 0#64).toNat - 1 by omega,
        getElem!_pos xs (2 + (xs.getD 1 0#64).toNat - 1) hltA]
      exact hnz'
    have htm := limbLenNat_eq_length_of_trimmed hne hlast
    rwa [List.length_take_of_le hlt] at htm

public theorem limbLenNat_le_of_lt_pow_lia {n k : Nat} (h : n < 2 ^ (64 * k)) :
    limbLenNat n ≤ k := by
  by_cases h0 : n = 0
  · subst h0; simp [limbLenNat]
  · unfold limbLenNat; simp only [h0, ↓reduceIte]
    have hlog : n.log2 < 64 * k := (Nat.log2_lt h0).mpr h
    omega

private theorem sbn_sep_2to1 {A1 A2 B1 B2 F : Mem 64 → Prop} {m : Mem 64}
    (h : ((A1 ⋆ A2) ⋆ (B1 ⋆ B2) ⋆ F) m) : (A2 ⋆ B2 ⋆ (A1 ⋆ B1 ⋆ F)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_2from1 {A1 A2 B1 B2 F : Mem 64 → Prop} {m : Mem 64}
    (h : (A2 ⋆ B2 ⋆ (A1 ⋆ B1 ⋆ F)) m) : ((A1 ⋆ A2) ⋆ (B1 ⋆ B2) ⋆ F) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_slot_out {O A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ O ⋆ R) m) : (O ⋆ (A ⋆ B ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_slot_out4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (C ⋆ (A ⋆ B ⋆ D)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_slot_rejoin_copy {O1 O2 A R : Mem 64 → Prop} {m : Mem 64}
    (h : (O2 ⋆ A ⋆ (O1 ⋆ R)) m) : ((O1 ⋆ O2) ⋆ (A ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_slot_rejoin2 {O1 O2 A1 A2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (O2 ⋆ A2 ⋆ (O1 ⋆ A1 ⋆ R)) m) : ((O1 ⋆ O2) ⋆ (A1 ⋆ A2) ⋆ R) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_slot_split2 {O1 O2 A1 A2 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((O1 ⋆ O2) ⋆ (A1 ⋆ A2) ⋆ R) m) : (O2 ⋆ A2 ⋆ (O1 ⋆ A1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_rot_4_to_3 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (B ⋆ C ⋆ (A ⋆ D ⋆ E)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_split5 {P1 P2 N1 N2 T F : Mem 64 → Prop} {m : Mem 64}
    (h : ((P1 ⋆ P2 ⋆ N1 ⋆ N2 ⋆ T) ⋆ F) m) : (P2 ⋆ N2 ⋆ (P1 ⋆ N1 ⋆ T ⋆ F)) m :=
  sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_split5_sw {P1 P2 N1 N2 T F : Mem 64 → Prop} {m : Mem 64}
    (h : ((P1 ⋆ P2 ⋆ N1 ⋆ N2 ⋆ T) ⋆ F) m) : (N2 ⋆ P2 ⋆ (P1 ⋆ N1 ⋆ T ⋆ F)) m :=
  sep_cast h (by ac_rfl)
private theorem sbn_sep_read_split {O1 O2 C M R : Mem 64 → Prop} {m : Mem 64}
    (h : ((O1 ⋆ O2) ⋆ (C ⋆ M ⋆ R)) m) : (O2 ⋆ (O1 ⋆ C ⋆ M ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_sub {P1 P2 N1 N2 T O F : Mem 64 → Prop} {m : Mem 64}
    (h : (P2 ⋆ N2 ⋆ (P1 ⋆ N1 ⋆ T ⋆ O ⋆ F)) m) : (P2 ⋆ N2 ⋆ O ⋆ (P1 ⋆ N1 ⋆ T ⋆ F)) m :=
  sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_sub_sw {P1 P2 N1 N2 T O F : Mem 64 → Prop} {m : Mem 64}
    (h : (P2 ⋆ N2 ⋆ (P1 ⋆ N1 ⋆ T ⋆ O ⋆ F)) m) : (N2 ⋆ P2 ⋆ O ⋆ (P1 ⋆ N1 ⋆ T ⋆ F)) m :=
  sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_rejoin5 {P1 P2 N1 N2 T O F : Mem 64 → Prop} {m : Mem 64}
    (h : (P2 ⋆ N2 ⋆ O ⋆ (P1 ⋆ N1 ⋆ T ⋆ F)) m) : ((P1 ⋆ P2 ⋆ N1 ⋆ N2 ⋆ T) ⋆ O ⋆ F) m :=
  sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_rejoin5_sw {P1 P2 N1 N2 T O F : Mem 64 → Prop} {m : Mem 64}
    (h : (N2 ⋆ P2 ⋆ O ⋆ (P1 ⋆ N1 ⋆ T ⋆ F)) m) : ((P1 ⋆ P2 ⋆ N1 ⋆ N2 ⋆ T) ⋆ O ⋆ F) m :=
  sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_rejoin_cmp {P1 P2 N1 N2 T F : Mem 64 → Prop} {m : Mem 64}
    (h : (P2 ⋆ N2 ⋆ (P1 ⋆ N1 ⋆ T ⋆ F)) m) : ((P1 ⋆ P2 ⋆ N1 ⋆ N2 ⋆ T) ⋆ F) m :=
  sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_fin_out {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (B ⋆ C ⋆ (A ⋆ D)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_fin_in {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ C ⋆ (A ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_slot_split1 {O1 O2 A R : Mem 64 → Prop} {m : Mem 64}
    (h : ((O1 ⋆ O2) ⋆ (A ⋆ R)) m) : (O2 ⋆ A ⋆ (O1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_read_loop {C M O R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (O ⋆ R))) m) : (C ⋆ M ⋆ O ⋆ R) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_out_b_r5 {A O B T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (O ⋆ (B ⋆ (T ⋆ R)))) m) : (O ⋆ B ⋆ (A ⋆ T ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_out_a_r5 {A B O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (O ⋆ (T ⋆ R)))) m) : (O ⋆ A ⋆ (B ⋆ T ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_copy_b_split2 {A O1 O2 B1 B2 T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B1 ⋆ B2 ⋆ ((O1 ⋆ O2) ⋆ (T ⋆ R)))) m) :
    (O2 ⋆ B2 ⋆ (O1 ⋆ B1 ⋆ A ⋆ T ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_copy_a_split2 {A1 A2 B O1 O2 T R : Mem 64 → Prop} {m : Mem 64}
    (h : ((A1 ⋆ A2) ⋆ (B ⋆ ((O1 ⋆ O2) ⋆ (T ⋆ R)))) m) :
    (O2 ⋆ A2 ⋆ (O1 ⋆ A1 ⋆ B ⋆ T ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_copy_b_hm3 {O2 B2 O1 B1 A T R : Mem 64 → Prop} {m : Mem 64}
    (h : (O2 ⋆ B2 ⋆ (O1 ⋆ B1 ⋆ A ⋆ T ⋆ R)) m) :
    (O2 ⋆ B2 ⋆ (O1 ⋆ B1 ⋆ (A ⋆ T ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_copy_a_hm3 {O2 A2 O1 A1 B T R : Mem 64 → Prop} {m : Mem 64}
    (h : (O2 ⋆ A2 ⋆ (O1 ⋆ A1 ⋆ B ⋆ T ⋆ R)) m) :
    (O2 ⋆ A2 ⋆ (O1 ⋆ A1 ⋆ (B ⋆ T ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_copy_b_ret {B O A T R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ O ⋆ (A ⋆ T ⋆ R)) m) : (A ⋆ B ⋆ O ⋆ T ⋆ R) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_copy_a_ret {A O B T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ O ⋆ (B ⋆ T ⋆ R)) m) : (A ⋆ B ⋆ O ⋆ T ⋆ R) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_assoc_pair_r5 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (A ⋆ B ⋆ (C ⋆ D ⋆ E)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_pull3_in {A2 B2 A1 B1 O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A2 ⋆ B2 ⋆ (A1 ⋆ B1 ⋆ (O ⋆ T ⋆ R))) m) :
    (A2 ⋆ B2 ⋆ T ⋆ (A1 ⋆ B1 ⋆ O ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_cmp_ok {A2 B2 A1 B1 O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A2 ⋆ B2 ⋆ (A1 ⋆ B1 ⋆ (O ⋆ T ⋆ R))) m) :
    (A2 ⋆ B2 ⋆ (A1 ⋆ B1 ⋆ O ⋆ T ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_cmp0_rejoin_prep {A2 B2 A1 B1 O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A2 ⋆ (B2 ⋆ (A1 ⋆ (B1 ⋆ (O ⋆ (T ⋆ R)))))) m) :
    (A2 ⋆ B2 ⋆ (A1 ⋆ B1 ⋆ (O ⋆ T ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_cmp0_done {A B O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (O ⋆ T ⋆ R)) m) : (A ⋆ B ⋆ O ⋆ T ⋆ R) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_cmp_out {A2 B2 A1 B1 O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A2 ⋆ B2 ⋆ (A1 ⋆ B1 ⋆ O ⋆ T ⋆ R)) m) :
    (A2 ⋆ B2 ⋆ T ⋆ (A1 ⋆ B1 ⋆ O ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_cmp_out_sw {A2 B2 A1 B1 O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A2 ⋆ B2 ⋆ (A1 ⋆ B1 ⋆ O ⋆ T ⋆ R)) m) :
    (B2 ⋆ A2 ⋆ T ⋆ (A1 ⋆ B1 ⋆ O ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_sub_cont_sw {B2 A2 T F : Mem 64 → Prop} {m : Mem 64}
    (h : (B2 ⋆ A2 ⋆ T ⋆ F) m) : (A2 ⋆ B2 ⋆ T ⋆ F) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_rejoin_in_t {A2 B2 T A1 B1 O R : Mem 64 → Prop} {m : Mem 64}
    (h : (A2 ⋆ B2 ⋆ T ⋆ (A1 ⋆ B1 ⋆ O ⋆ R)) m) :
    (A2 ⋆ B2 ⋆ (A1 ⋆ B1 ⋆ (T ⋆ O ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_rejoin_in_t_sw {B2 A2 T A1 B1 O R : Mem 64 → Prop} {m : Mem 64}
    (h : (B2 ⋆ A2 ⋆ T ⋆ (A1 ⋆ B1 ⋆ O ⋆ R)) m) :
    (A2 ⋆ B2 ⋆ (A1 ⋆ B1 ⋆ (T ⋆ O ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_rejoin_out_t {A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (T ⋆ O ⋆ R)) m) : (O ⋆ T ⋆ (A ⋆ B ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_rejoin_fail {A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (T ⋆ O ⋆ R)) m) : (A ⋆ B ⋆ O ⋆ T ⋆ R) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_ot_to_ab {O T A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (O ⋆ T ⋆ (A ⋆ B ⋆ R)) m) : (A ⋆ B ⋆ O ⋆ T ⋆ R) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_mul_in {Acc W A T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (Acc ⋆ W ⋆ A ⋆ T0 ⋆ T1 ⋆ R) m) : (W ⋆ A ⋆ (Acc ⋆ T0 ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_mul_split {W1 W2 A1 A2 Acc T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((W1 ⋆ W2) ⋆ (A1 ⋆ A2) ⋆ (Acc ⋆ T0 ⋆ T1 ⋆ R)) m) :
    (W2 ⋆ A2 ⋆ T0 ⋆ (W1 ⋆ A1 ⋆ Acc ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_mul_rejoin_prep {W2 A2 T0 W1 A1 Acc T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (W2 ⋆ A2 ⋆ T0 ⋆ (W1 ⋆ A1 ⋆ Acc ⋆ T1 ⋆ R)) m) :
    ((W1 ⋆ W2) ⋆ (A1 ⋆ A2) ⋆ (Acc ⋆ T0 ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_mul_rejoin_done {W A Acc T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ A ⋆ (Acc ⋆ T0 ⋆ T1 ⋆ R)) m) : (Acc ⋆ W ⋆ A ⋆ T0 ⋆ T1 ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_side_sw {C1 A1 C2 A2 T F : Mem 64 → Prop} {m : Mem 64}
    (h : (C1 ⋆ A1 ⋆ C2 ⋆ A2 ⋆ T ⋆ F) m) : (C2 ⋆ A2 ⋆ C1 ⋆ A1 ⋆ T ⋆ F) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_pack5 {C1 A1 C2 A2 T F : Mem 64 → Prop} {m : Mem 64}
    (h : (C1 ⋆ A1 ⋆ C2 ⋆ A2 ⋆ T ⋆ F) m) : ((C1 ⋆ A1 ⋆ C2 ⋆ A2 ⋆ T) ⋆ F) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_pack5_sw {C2 A2 C1 A1 T F : Mem 64 → Prop} {m : Mem 64}
    (h : (C2 ⋆ A2 ⋆ C1 ⋆ A1 ⋆ T ⋆ F) m) : ((C1 ⋆ A1 ⋆ C2 ⋆ A2 ⋆ T) ⋆ F) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_unpack_wa {C1 A1 C2 A2 T W A T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((C1 ⋆ A1 ⋆ C2 ⋆ A2 ⋆ T) ⋆ W ⋆ A ⋆ T0 ⋆ T1 ⋆ R) m) :
    (C1 ⋆ A1 ⋆ C2 ⋆ A2 ⋆ T ⋆ (W ⋆ A ⋆ T0 ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_split_frame {C1 A1 C2 A2 T F : Mem 64 → Prop} {m : Mem 64}
    (h : ((C1 ⋆ A1 ⋆ C2 ⋆ A2 ⋆ T) ⋆ F) m) : (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ F)) m :=
  sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_rejoin_frame {A1 A2 C1 C2 T F : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ F)) m) : ((C1 ⋆ A1 ⋆ C2 ⋆ A2 ⋆ T) ⋆ F) m :=
  sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_add_call {CS AS CO AO T W A T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (CS ⋆ AS ⋆ CO ⋆ AO ⋆ T ⋆ (W ⋆ A ⋆ T0 ⋆ T1 ⋆ R)) m) :
    (AS ⋆ T0 ⋆ T1 ⋆ ((CS ⋆ CO ⋆ AO ⋆ T) ⋆ W ⋆ A ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_add_ret_pos {CS AS CO AO T W A T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (AS ⋆ T0 ⋆ T1 ⋆ ((CS ⋆ CO ⋆ AO ⋆ T) ⋆ W ⋆ A ⋆ R)) m) :
    ((CS ⋆ AS ⋆ CO ⋆ AO ⋆ T) ⋆ (W ⋆ A ⋆ T0 ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_add_ret_neg {CO AO CS AS T W A T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (AS ⋆ T0 ⋆ T1 ⋆ ((CS ⋆ CO ⋆ AO ⋆ T) ⋆ W ⋆ A ⋆ R)) m) :
    ((CO ⋆ AO ⋆ CS ⋆ AS ⋆ T) ⋆ (W ⋆ A ⋆ T0 ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_copy_prep {AS T0 T1 Fother W A R : Mem 64 → Prop} {m : Mem 64}
    (h : (AS ⋆ T0 ⋆ T1 ⋆ (Fother ⋆ W ⋆ A ⋆ R)) m) :
    (AS ⋆ T1 ⋆ (Fother ⋆ W ⋆ A ⋆ T0 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_rejoin_copy {AS T1 CS CO AO T W A T0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (AS ⋆ (T1 ⋆ (CS ⋆ (CO ⋆ (AO ⋆ (T ⋆ (W ⋆ (A ⋆ (T0 ⋆ R))))))))) m) :
    (CS ⋆ AS ⋆ CO ⋆ AO ⋆ T ⋆ (W ⋆ A ⋆ T0 ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_pair_flat5 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_to_pair {A O T0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ O ⋆ T0 ⋆ R) m) : (A ⋆ (O ⋆ T0 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_from_pair {A O T0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (O ⋆ T0 ⋆ R)) m) : (A ⋆ O ⋆ T0 ⋆ R) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_fin_cmp_pre {A1 A2 C1 C2 T O T0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ (O ⋆ T0 ⋆ R))) m) :
    (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ O ⋆ T0 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_fin_cmp0 {A1 A2 C1 C2 T O T0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ (A2 ⋆ (C1 ⋆ (C2 ⋆ (T ⋆ (O ⋆ (T0 ⋆ R))))))) m) :
    (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ (O ⋆ T0 ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_fin_sub {A1 A2 C1 C2 T O T0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ (O ⋆ T0 ⋆ R))) m) :
    (A1 ⋆ A2 ⋆ T0 ⋆ (C1 ⋆ C2 ⋆ T ⋆ O ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_fin_sub_sw {A1 A2 C1 C2 T O T0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ (O ⋆ T0 ⋆ R))) m) :
    (A2 ⋆ A1 ⋆ T0 ⋆ (C1 ⋆ C2 ⋆ T ⋆ O ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_fin_rejoin_sub {A1 A2 T0 C1 C2 T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ T0 ⋆ (C1 ⋆ C2 ⋆ T ⋆ O ⋆ R)) m) :
    (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ (O ⋆ T0 ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_fin_rejoin_sub_sw {A2 A1 T0 C1 C2 T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (A2 ⋆ A1 ⋆ T0 ⋆ (C1 ⋆ C2 ⋆ T ⋆ O ⋆ R)) m) :
    (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ (O ⋆ T0 ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_mod_to_pair {A D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ D ⋆ O ⋆ T0 ⋆ T1 ⋆ R) m) : (A ⋆ (D ⋆ O ⋆ T0 ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_fin_mod_cmp_pre {A1 A2 C1 C2 T D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ (D ⋆ O ⋆ T0 ⋆ T1 ⋆ R))) m) :
    (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ D ⋆ O ⋆ T0 ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_acc_fin_mod_cmp0 {A1 A2 C1 C2 T D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ (A2 ⋆ (C1 ⋆ (C2 ⋆ (T ⋆ (D ⋆ (O ⋆ (T0 ⋆ (T1 ⋆ R))))))))) m) :
    (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ (D ⋆ O ⋆ T0 ⋆ T1 ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_mod_flat6 {A D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (D ⋆ (O ⋆ (T0 ⋆ (T1 ⋆ R))))) m) : (A ⋆ D ⋆ O ⋆ T0 ⋆ T1 ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_mod_split_in {A D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ D ⋆ O ⋆ T0 ⋆ T1 ⋆ R) m) : (D ⋆ O ⋆ (A ⋆ T0 ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_div_split {D1 D2 O1 O2 A T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((D1 ⋆ D2) ⋆ (O1 ⋆ O2) ⋆ (A ⋆ T0 ⋆ T1 ⋆ R)) m) :
    (T0 ⋆ D2 ⋆ T1 ⋆ O2 ⋆ (D1 ⋆ O1 ⋆ A ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_div_trim {T0 D2 T1 O2 D1 O1 A R : Mem 64 → Prop} {m : Mem 64}
    (h : (T0 ⋆ D2 ⋆ T1 ⋆ O2 ⋆ (D1 ⋆ O1 ⋆ A ⋆ R)) m) :
    (O2 ⋆ (T0 ⋆ D2 ⋆ T1 ⋆ D1 ⋆ O1 ⋆ A ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_div_out_rejoin {T0 D2 T1 O2 D1 O1 A R : Mem 64 → Prop} {m : Mem 64}
    (h : (T0 ⋆ (D2 ⋆ (T1 ⋆ (O2 ⋆ (D1 ⋆ (O1 ⋆ (A ⋆ R))))))) m) :
    ((D1 ⋆ D2) ⋆ (O1 ⋆ O2) ⋆ (A ⋆ T0 ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_mod_store_ret {O A D T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (O ⋆ (A ⋆ (D ⋆ (T0 ⋆ (T1 ⋆ R))))) m) : (A ⋆ D ⋆ O ⋆ T0 ⋆ T1 ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_div_sub {T0 D2 T1 O2 D1 O1 A R : Mem 64 → Prop} {m : Mem 64}
    (h : (T0 ⋆ D2 ⋆ T1 ⋆ O2 ⋆ (D1 ⋆ O1 ⋆ A ⋆ R)) m) :
    (D2 ⋆ O2 ⋆ T0 ⋆ (D1 ⋆ O1 ⋆ T1 ⋆ A ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_div_copy {D2 O2 T0 D1 O1 T1 A R : Mem 64 → Prop} {m : Mem 64}
    (h : (D2 ⋆ O2 ⋆ T0 ⋆ (D1 ⋆ O1 ⋆ T1 ⋆ A ⋆ R)) m) :
    (O2 ⋆ T0 ⋆ (D2 ⋆ D1 ⋆ O1 ⋆ T1 ⋆ A ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_div_rejoin4 {O2 T0 D2 D1 O1 T1 A R : Mem 64 → Prop} {m : Mem 64}
    (h : (O2 ⋆ T0 ⋆ (D2 ⋆ D1 ⋆ O1 ⋆ T1 ⋆ A ⋆ R)) m) :
    ((D1 ⋆ D2) ⋆ (O1 ⋆ O2) ⋆ (A ⋆ T0 ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_mod_ret {A D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ O ⋆ (A ⋆ T0 ⋆ T1 ⋆ R)) m) : (A ⋆ D ⋆ O ⋆ T0 ⋆ T1 ⋆ R) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_mod_sub_pos {A1 A2 C1 C2 T D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ (D ⋆ O ⋆ T0 ⋆ T1 ⋆ R))) m) :
    (A1 ⋆ A2 ⋆ T0 ⋆ (C1 ⋆ C2 ⋆ T ⋆ D ⋆ O ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_mod_sub_sw {A1 A2 C1 C2 T D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ (D ⋆ O ⋆ T0 ⋆ T1 ⋆ R))) m) :
    (A2 ⋆ A1 ⋆ T0 ⋆ (C1 ⋆ C2 ⋆ T ⋆ D ⋆ O ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_mod_sub_rejoin {A2 A1 C1 C2 T D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A2 ⋆ A1 ⋆ T0 ⋆ (C1 ⋆ C2 ⋆ T ⋆ D ⋆ O ⋆ T1 ⋆ R)) m) :
    (A1 ⋆ A2 ⋆ T0 ⋆ (C1 ⋆ C2 ⋆ T ⋆ D ⋆ O ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_mod_sub_cont_rejoin {A1 A2 T0 C1 C2 T D O T1 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ T0 ⋆ (C1 ⋆ C2 ⋆ T ⋆ D ⋆ O ⋆ T1 ⋆ R)) m) :
    (A1 ⋆ A2 ⋆ (C1 ⋆ C2 ⋆ T ⋆ (D ⋆ O ⋆ T0 ⋆ T1 ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem sbn_sep_fin_mod_out_ret {O1 O2 A D T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((O1 ⋆ O2) ⋆ (A ⋆ (D ⋆ (T0 ⋆ (T1 ⋆ R))))) m) :
    (A ⋆ D ⋆ (O1 ⋆ O2) ⋆ T0 ⋆ T1 ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sbn_array64_len2 {a b : BitVec 64} {xs ys : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ array64 b ys ⋆ R) m) :
    ys.length ≤ 2 ^ 61 :=
  array64_length_le_pow61 (by exact sep_cast h (by ac_rfl) : (array64 b ys ⋆ (array64 a xs ⋆ R)) m)

private theorem sbn_split_2slots (a b : BitVec 64) (aXs bXs : List (BitVec 64))
    (F : Mem 64 → Prop) (m : Mem 64) (ha : 2 ≤ aXs.length) (hb : 2 ≤ bXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ F) m) :
    (array64 (a + 16#64) (aXs.drop 2) ⋆ array64 (b + 16#64) (bXs.drop 2) ⋆
      (array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ F)) m := by
  rw [sbnSlot_split2 a aXs ha, sbnSlot_split2 b bXs hb] at hm
  exact sbn_sep_2to1 hm

private theorem sbn_rejoin_2slots (a b : BitVec 64) (aXs bXs : List (BitVec 64))
    (F : Mem 64 → Prop) (m : Mem 64) (ha : 2 ≤ aXs.length) (hb : 2 ≤ bXs.length)
    (hm : (array64 (a + 16#64) (aXs.drop 2) ⋆ array64 (b + 16#64) (bXs.drop 2) ⋆
      (array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ F)) m) :
    (array64 a aXs ⋆ array64 b bXs ⋆ F) m := by
  have h1 := sbn_sep_2from1 hm
  rw [← sbnSlot_split2 a aXs ha, ← sbnSlot_split2 b bXs hb] at h1
  exact h1

public theorem sbnSlotWf_of_trimmed_copy (h0 : BitVec 64) (src dst : List (BitVec 64))
    (maxLimbs len : Nat)
    (hmax : maxLimbs ≤ 64) (hlen : len ≤ maxLimbs) (hsrc : len ≤ src.length)
    (hdst : maxLimbs ≤ dst.length)
    (h01 : h0 = 0#64 ∨ h0 = 1#64)
    (h0z : len = 0 → h0 = 0#64)
    (hval : limbLenNat (limbsVal (src.take len)) = len) :
    sbnSlotWf (h0 :: BitVec.ofNat 64 len :: (src.take len ++ dst.drop len)) 0 maxLimbs ∧
    decodeSbnAt (h0 :: BitVec.ofNat 64 len :: (src.take len ++ dst.drop len)) 0 =
      if h0 = 0#64 then Int.ofNat (limbsVal (src.take len))
      else -Int.ofNat (limbsVal (src.take len)) := by
  have hlenNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htake : (src.take len ++ dst.drop len).take len = src.take len := by
    rw [List.take_append_of_le_length (by rw [List.length_take_of_le hsrc]; exact Nat.le_refl _),
      List.take_take, Nat.min_self]
  constructor
  · refine ⟨by simp [List.length_take_of_le hsrc]; omega, ?_, ?_, ?_, ?_⟩
    · rcases h01 with rfl | rfl <;> simp
    · simpa [hlenNat] using hlen
    · intro hz
      simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, hlenNat] at hz ⊢
      rw [h0z hz]; rfl
    · intro hpos
      simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, hlenNat] at hpos ⊢
      have hnz := limb_last_nonzero_of_limbLenNat hsrc hpos hval
      have hidx : 2 + len - 1 = len - 1 + 2 := by omega
      rw [hidx]
      simp only [List.getElem?_cons_succ]
      have hlt : len - 1 < (src.take len ++ dst.drop len).length := by
        simp [List.length_take_of_le hsrc]; omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [List.getElem_append_left (by rw [List.length_take_of_le hsrc]; omega),
        List.getElem_take]
      simpa [getElem!_pos src (len - 1) (by omega)] using hnz
  · rw [decodeSbnAt_cons2, hlenNat, htake]
    rcases h01 with rfl | rfl <;> simp

public theorem sbnSlotWf_zero_write (os : List (BitVec 64)) (maxLimbs : Nat)
    (hlen : 2 + maxLimbs ≤ os.length) :
    sbnSlotWf ((os.set 0 0#64).set 1 0#64) 0 maxLimbs ∧
    decodeSbnAt ((os.set 0 0#64).set 1 0#64) 0 = 0 := by
  constructor
  · refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
    · left; simp [List.getD_eq_getElem?_getD, show 0 < os.length by omega, List.getElem_set_ne]
    · simp [List.getD_eq_getElem?_getD, show 1 < os.length by omega]
    · intro _; simp [List.getD_eq_getElem?_getD, show 0 < os.length by omega, List.getElem_set_ne]
    · intro h; simp [List.getD_eq_getElem?_getD, show 1 < os.length by omega] at h
  · unfold decodeSbnAt
    simp [List.getD_eq_getElem?_getD, show 0 < os.length by omega, show 1 < os.length by omega,
      List.getElem_set_ne]

private theorem cmpResult64_gt0_iff (x y : Nat) :
    (0#64 : BitVec 64).slt (cmpResult64 x y) = true ↔ y < x := by
  dsimp only [cmpResult64]
  by_cases h1 : x < y <;> by_cases h2 : x > y <;> simp [h1, h2] <;> omega

private theorem cmpResult64_eq0_eq (x y : Nat) : cmpResult64 x y = 0#64 ↔ x = y := by
  have := cmpResult64_eq0_iff x y
  simpa using this

private theorem lt_of_cmp_not_eq0_not_gt0 {a b : Nat}
    (hne : cmpResult64 a b ≠ 0#64)
    (hng : (0#64 : BitVec 64).slt (cmpResult64 a b) = false) :
    a < b := by
  have h1 : a ≠ b := fun he => hne ((cmpResult64_eq0_eq a b).mpr he)
  have h2 : ¬ b < a := fun hg => by
    have ht := (cmpResult64_gt0_iff a b).mpr hg
    rw [hng] at ht; exact Bool.false_ne_true ht
  omega

private theorem accBn_split (acc : BitVec 64) (as : List (BitVec 64)) (cap : Nat)
    (hlen : 2 * (cap + 1) ≤ as.length) :
    array64 acc as =
      (cell64 acc (as[0]'(by omega)) ⋆
        array64 (acc + 8#64) ((as.drop 1).take cap) ⋆
        cell64 (acc + BitVec.ofNat 64 (8 * (cap + 1))) (as[cap + 1]'(by omega)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (cap + 2))) ((as.drop (cap + 2)).take cap) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) (as.drop (2 * (cap + 1)))) := by
  have ha : ∀ a b : Nat,
      acc + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) =
        acc + BitVec.ofNat 64 (8 * (a + b)) := by
    intro a b; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.mul_add]
  rw [array64_split_at acc as 1 (by omega)]
  have ht0 : as.take 1 = [as[0]'(by omega)] := by
    cases as with
    | nil => simp at hlen
    | cons _ _ => rfl
  rw [ht0, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl]
  rw [array64_split_at (acc + 8#64) (as.drop 1) cap (by simp; omega)]
  rw [List.drop_drop, show 1 + cap = cap + 1 by omega]
  have ha1 : acc + 8#64 + BitVec.ofNat 64 (8 * cap) = acc + BitVec.ofNat 64 (8 * (cap + 1)) := by
    simpa only [show 8#64 = BitVec.ofNat 64 (8 * 1) from rfl,
      show 1 + cap = cap + 1 by omega] using ha 1 cap
  rw [ha1]
  rw [array64_split_at (acc + BitVec.ofNat 64 (8 * (cap + 1))) (as.drop (cap + 1)) 1 (by
    simp; omega)]
  have ht1 : (as.drop (cap + 1)).take 1 = [as[cap + 1]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega)]; rfl
  rw [ht1, List.drop_drop, show cap + 1 + 1 = cap + 2 by omega]
  rw [ha (cap + 1) 1, show cap + 1 + 1 = cap + 2 by omega]
  rw [array64_split_at (acc + BitVec.ofNat 64 (8 * (cap + 2))) (as.drop (cap + 2)) cap
    (by simp; omega)]
  rw [List.drop_drop, ha (cap + 2) cap, show cap + 2 + cap = 2 * (cap + 1) by omega]
  simp only [array64, Std.ExtHashMap.sep_emp, sep_assoc]

private theorem accBn_join (acc : BitVec 64) (pLen nLen : BitVec 64)
    (pBody nBody tail : List (BitVec 64)) (cap : Nat)
    (hp : pBody.length = cap) (hn : nBody.length = cap) :
    (cell64 acc pLen ⋆
      array64 (acc + 8#64) pBody ⋆
      cell64 (acc + BitVec.ofNat 64 (8 * (cap + 1))) nLen ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap + 2))) nBody ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) tail) =
      array64 acc (pLen :: pBody ++ nLen :: nBody ++ tail) := by
  have ha : ∀ a b : Nat,
      acc + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) =
        acc + BitVec.ofNat 64 (8 * (a + b)) := by
    intro a b; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.mul_add]
  have h1 : array64 acc (pLen :: pBody ++ nLen :: nBody ++ tail) =
      array64 acc ((pLen :: pBody) ++ ((nLen :: nBody) ++ tail)) := by
    simp [List.append_assoc]
  rw [h1, array64_append, array64_append]
  simp only [List.length_cons, hp, hn, array64, sep_assoc]
  have h2 : acc + (8 : BitVec 64) = acc + 8#64 := rfl
  have h3 : acc + BitVec.ofNat 64 (8 * (cap + 1)) + (8 : BitVec 64) =
      acc + BitVec.ofNat 64 (8 * (cap + 2)) := by
    simpa only [show (8 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl,
      show cap + 1 + 1 = cap + 2 by omega] using ha (cap + 1) 1
  have h4 : acc + BitVec.ofNat 64 (8 * (cap + 1)) + BitVec.ofNat 64 (8 * (cap + 1)) =
      acc + BitVec.ofNat 64 (8 * (2 * (cap + 1))) := by
    simpa only [show cap + 1 + (cap + 1) = 2 * (cap + 1) by omega] using ha (cap + 1) (cap + 1)
  rw [h2, h3, h4]

private theorem accBnVal_of_parts (pLen nLen : BitVec 64) (pBody nBody tail : List (BitVec 64))
    (cap : Nat) (hp : pBody.length = cap) (hn : nBody.length = cap)
    (hpl : pLen.toNat ≤ cap) (hnl : nLen.toNat ≤ cap) :
    accBnVal (pLen :: pBody ++ nLen :: nBody ++ tail) 0 cap =
      Int.ofNat (limbsVal (pBody.take pLen.toNat)) -
        Int.ofNat (limbsVal (nBody.take nLen.toNat)) := by
  unfold accBnVal
  have h1 : (pLen :: pBody ++ nLen :: nBody ++ tail).getD (0 + cap + 1) 0#64 = nLen := by
    rw [Nat.zero_add, List.getD_eq_getElem?_getD,
      show pLen :: pBody ++ nLen :: nBody ++ tail = (pLen :: pBody) ++ (nLen :: (nBody ++ tail))
        by simp [List.append_assoc],
      show cap + 1 = (pLen :: pBody).length by simp [hp],
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hd1 : ((pLen :: pBody ++ nLen :: nBody ++ tail).drop (0 + 1)).take pLen.toNat =
      pBody.take pLen.toNat := by
    rw [show pLen :: pBody ++ nLen :: nBody ++ tail = pLen :: (pBody ++ (nLen :: nBody ++ tail))
        by simp [List.append_assoc],
      Nat.zero_add, List.drop_succ_cons, List.drop_zero, List.take_append_of_le_length (by omega)]
  have hd2 : ((pLen :: pBody ++ nLen :: nBody ++ tail).drop (0 + cap + 2)).take nLen.toNat =
      nBody.take nLen.toNat := by
    have hlen : (pLen :: pBody ++ [nLen]).length = 0 + cap + 2 := by simp [hp]
    rw [show pLen :: pBody ++ nLen :: nBody ++ tail = (pLen :: pBody ++ [nLen]) ++ (nBody ++ tail)
        by simp [List.append_assoc], ← hlen, List.drop_left,
      List.take_append_of_le_length (by omega)]
  dsimp only; rw [show (pLen :: pBody ++ nLen :: nBody ++ tail).getD 0 0#64 = pLen from rfl, h1,
    hd1, hd2]

private theorem accBnWf_of_parts (pLen nLen : BitVec 64) (pBody nBody tail : List (BitVec 64))
    (cap : Nat) (hp : pBody.length = cap) (hn : nBody.length = cap)
    (hpl : pLen.toNat ≤ cap) (hnl : nLen.toNat ≤ cap) :
    accBnWf (pLen :: pBody ++ nLen :: nBody ++ tail) 0 cap := by
  refine ⟨by simp [hp, hn]; omega, hpl, ?_⟩
  rw [show (pLen :: pBody ++ nLen :: nBody ++ tail).getD (0 + cap + 1) 0#64 = nLen by
    rw [show pLen :: pBody ++ nLen :: nBody ++ tail = (pLen :: pBody) ++ (nLen :: (nBody ++ tail))
        by simp [List.append_assoc], Nat.zero_add, List.getD_eq_getElem?_getD,
      show cap + 1 = (pLen :: pBody).length by simp [hp],
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl]
  exact hnl

/-! ## 2. `sbn_read_wp` & `sbn_from_i64_wp` -/

/-- WP soundness of `sbn_read(cert, cwords, meta, out, max_limbs)`. -/
public theorem sbn_read_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, sbnReadSpec xs m Q X → Func.wp Γ sbn_read_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, out, maxLimbs, ⟨⟩⟩ m Q X
    ⟨cs, ms, os, R, hcw, hcsLt, hmsLen, hoffLe, hmlPos, hmlLe, hosLen, hosLt, hm, hQ⟩
  let off0 := (ms.getD 10 0#64).toNat
  have hms10 : ms[80 / 8]'(by omega) = ms.getD 10 0#64 := by
    simp [List.getD_eq_getElem?_getD, hmsLen]
  have hFail0 : ∀ (os' : List (BitVec 64)) (m' : Mem 64),
      os'.length = os.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 out os' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun os' m' hol hm' =>
      hQ 0#64 ms os' m' (Or.inl rfl) hmsLen hol hm' (fun h => absurd h (by decide))
  unfold Func.wp sbn_read_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 os m rfl hm
    · tactic => exact hFail0 os m rfl hm
    · tactic => exact hFail0 os m rfl hm
    · tactic =>
        rename_i hcOff hcLen
        have hoffLt : off0 < cs.length := by rw [hms10, hcw] at hcOff; dsimp only [off0]; omega
        have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_trans hoffLt hcsLt
        have hm10Lt : 10 < ms.length := hmsLen ▸ (by decide : 10 < 16)
        have hms10' : ms[10]'hm10Lt = ms.getD 10 0#64 := hms10
        have hcr0 : (ms[10]'hm10Lt).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off0 := by
          rw [hms10']; have h8 : 8 % 2 ^ 64 = 8 := by decide
          rw [h8, Nat.mod_eq_of_lt (show off0 * 8 < 2 ^ 64 by omega)]; omega
        have hc80 : (ms[10]'hm10Lt * 8#64).toNat / 8 = off0 := by
          rw [hms10', BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (show off0 * 8 < 2 ^ 64 by omega)]; omega
        let hdr := cs[off0]'hoffLt
        let negBv := hdr &&& 1#64
        let lenBv := hdr >>> 1#64
        have hneg01 : negBv = 0#64 ∨ negBv = 1#64 := by
          have hm : (hdr &&& 1#64).toNat = hdr.toNat % 2 := by
            rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod]
          have hlt2 : negBv.toNat < 2 := by
            dsimp only [negBv]; rw [hm]; exact Nat.mod_lt _ (by decide)
          rcases (by omega : negBv.toNat = 0 ∨ negBv.toNat = 1) with h0 | h1
          · exact Or.inl (BitVec.eq_of_toNat_eq h0)
          · exact Or.inr (BitVec.eq_of_toNat_eq h1)
        have heqShift : (cs[off0]'hoffLt >>> (OfNat.ofNat 1 : Nat)) = lenBv := rfl
        have hlenLe : lenBv.toNat ≤ maxLimbs.toNat := by
          simp only [hcr0] at hcLen; rw [heqShift] at hcLen; exact Nat.le_of_not_lt hcLen
        have hoffEnd : off0 + 1 + lenBv.toNat ≤ cs.length := by
          simp only [hcr0] at hc; rw [heqShift] at hc
          simp only [hms10, hcw, show BitVec.toNat (1 : BitVec 64) = 1 from rfl] at hc
          rw [Nat.mod_eq_of_lt (show off0 + 1 + lenBv.toNat < 2 ^ 64 by omega)] at hc
          exact Nat.le_of_not_lt hc
        have hhdrMatch : cs[(ms[10]'hm10Lt * 8#64).toNat / 8]'(by rw [hc80]; exact hoffLt) =
            hdr := by simp only [hc80]; rfl
        simp only [hhdrMatch]
        let I_i : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨i, ()⟩ mI =>
          ∃ osI : List (BitVec 64), osI.length = os.length ∧
            (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 out osI ⋆ R) mI ∧ i.toNat ≤ lenBv.toNat
        refine wp_while_record_mem id (fun p => lenBv.toNat - p.1.toNat) I_i
          (fun Ji hJi => hJi (0#64, ()) m ⟨os, rfl, hm, Nat.zero_le _⟩) ?_
        rintro Ji ⟨i, ⟨⟩⟩ mI ⟨osI, hosILen, hmI, hiLe⟩ hIRec
        dsimp only [Blocks.get, id_eq]
        refine wp_ult_jnz (fun hiLt0 => ?_) (fun hiGe0 => ?_)
        · have hiLt : i.toNat < lenBv.toNat := hiLt0
          have hci : ((ms[80 / 8]'(by omega) + 1#64 + i) * 8#64).toNat / 8 =
              off0 + 1 + i.toNat := by
            have h1 : (ms[80 / 8]'(by omega) + 1#64 + i).toNat = off0 + 1 + i.toNat := by
              rw [BitVec.toNat_add, BitVec.toNat_add, hms10,
                show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            exact (bv64_mul8_div8 _ (by rw [h1]; omega)).trans h1
          have hoi : ((2#64 + i) * 8#64).toNat / 8 = 2 + i.toNat := by
            have h1 : (2#64 + i).toNat = 2 + i.toNat := by
              rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            exact (bv64_mul8_div8 _ (by rw [h1]; omega)).trans h1
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
          sym =>
            fsteps
            · tactic => exact Nat.sub_lt_sub_left hiLt (hi1 ▸ Nat.lt_succ_self _)
            · tactic =>
                rename_i m' os' _ _ hm'
                exact ⟨os', by omega, sbn_sep_read_loop hm', hi1 ▸ hiLt⟩
        · have hiEq : i.toNat = lenBv.toNat := Nat.le_antisymm hiLe hiGe0
          sym =>
            fsteps
            · tactic =>
                have hmSplit : (array64 (out + (2 : BitVec 64) * (8 : BitVec 64)) (osI.drop 2) ⋆
                    (array64 out (osI.take 2) ⋆ array64 cert cs ⋆ array64 mPtr ms ⋆ R)) mI := by
                  have h1 := sbn_sep_slot_out hmI
                  rw [sbnSlot_split2 out osI (by omega)] at h1
                  rw [show (2 : BitVec 64) * (8 : BitVec 64) = 16#64 from rfl]
                  exact sbn_sep_read_split h1
                apply wp_call_of_spec; apply hTrim
                dsimp only [bnTrimSpec, vals, Tup.map]; simp only [arg_val_var]
                refine ⟨osI.drop 2, _, by rw [List.length_drop]; change lenBv.toNat ≤ _; omega,
                  hmSplit, ?_⟩
                clear hmSplit
                let tn := trimLenLoop (osI.drop 2) lenBv.toNat
                have htnLe : tn ≤ lenBv.toNat := trimLenLoop_le (osI.drop 2) lenBv.toNat
                have htnBnd : tn ≤ maxLimbs.toNat := Nat.le_trans htnLe hlenLe
                have htnNat : (BitVec.ofNat 64 tn).toNat = tn := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      refine wp_join_tup _ _ (fun ⟨ng, ()⟩ mJ => mJ = mI ∧
                        ng = if tn = 0 then 0#64 else negBv) ?_ ?_
                      · rintro ⟨ng, ⟨⟩⟩ mJ ⟨hmJ, hng⟩; subst hmJ
                        sym =>
                          fsteps
                          · tactic =>
                              rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2 m3 mp3 mp3Eq hmp3 hm3
                              have ho2Eq : o2 = ng :: BitVec.ofNat 64 tn :: osI.drop 2 := by
                                rw [o2Eq, o1Eq]; exact list_set01_eq osI ng _ (by omega)
                              have hmp3Eq : mp3 = ms.set 10 (ms.getD 10 0#64 + 1#64 + lenBv) := by
                                rw [mp3Eq]; simp only [hms10']; rfl
                              have hm310 : mp3.getD 10 0#64 = ms.getD 10 0#64 + 1#64 + lenBv := by
                                rw [hmp3Eq, getD0_set_self _ _ _ (by omega)]
                              have hm310Nat :
                                  (mp3.getD 10 0#64).toNat = off0 + 1 + lenBv.toNat := by
                                rw [hm310, BitVec.toNat_add, BitVec.toNat_add,
                                  show (1#64 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                              refine hQ 1#64 mp3 o2 m3 (Or.inr rfl) (by omega) (by omega)
                                (sbn_sep_read_loop hm3) (fun _ => ⟨
                                  fun k hk hne => by
                                    rw [hmp3Eq, getD0_set_ne _ _ _ _ hne],
                                  by rw [hm310Nat]; omega, by rw [hm310Nat]; omega, ?_⟩)
                              rw [ho2Eq]
                              refine ⟨by simp; omega, ?_, by simp [htnNat]; omega,
                                fun hz => by simp [htnNat] at hz; simp [hng, hz], fun hpos => ?_⟩
                              · rw [hng]; split
                                · left; rfl
                                · rcases hneg01 with h | h <;> simp [h]
                              · simp only [Nat.zero_add, List.getD_eq_getElem?_getD,
                                  List.getElem?_cons_zero, List.getElem?_cons_succ,
                                  Option.getD_some, htnNat] at hpos ⊢
                                have hnz := trimLenLoop_nonzero (osI.drop 2) lenBv.toNat hpos
                                have hlt : tn - 1 < (osI.drop 2).length := by simp; omega
                                rw [show 2 + tn - 1 = tn - 1 + 2 by omega]
                                simp only [List.getElem?_cons_succ,
                                  List.getElem?_eq_getElem hlt, Option.getD_some]
                                rwa [← getElem!_pos (osI.drop 2) (tn - 1) hlt]
                      · intro Jng hJng
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have h0 : BitVec.ofNat 64 tn = 0#64 := by assumption
                              have ht0 : tn = 0 := by
                                have := congrArg BitVec.toNat h0; simpa [htnNat] using this
                              exact hJng (0#64, ()) mI ⟨rfl, by simp [ht0]⟩
                          · tactic =>
                              have hne : BitVec.ofNat 64 tn ≠ 0#64 := by assumption
                              have htne : tn ≠ 0 := fun h0 => hne (by simp [h0])
                              exact hJng (negBv, ()) mI ⟨rfl, by simp [htne]⟩

/-- WP soundness of `sbn_from_i64(out, x)`. -/
public theorem sbn_from_i64_wp (Γ : Env) :
    ∀ xs m Q X, sbnFromI64Spec xs m Q X → Func.wp Γ sbn_from_i64_body xs m Q X := by
  rintro ⟨out, x, ⟨⟩⟩ m Q X ⟨os, maxLimbs, R, hmlPos, hmlLe, hosLen, hosLt, hm, hQ⟩
  unfold Func.wp sbn_from_i64_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0#64 os m (Or.inl rfl) rfl hm (fun h => absurd h (by decide))
    · tactic =>
        rename_i hxNe m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
        have hx0 : x = 0#64 := hc
        have ho2Eq : o2 = (os.set 0 0#64).set 1 0#64 := by rw [o2Eq, o1Eq]
        refine hQ 1#64 o2 m2 (Or.inr rfl) (by omega) hm2 (fun _ => ?_)
        rw [ho2Eq, hx0]
        exact sbnSlotWf_zero_write os maxLimbs (by omega)
    · tactic =>
        rename_i hxNe
        have hxNe0 : x ≠ 0#64 := hc
        have ⟨h01, hmagLt, hxInt⟩ := bv64_signed_mag x hxNe
        refine wp_join_tup _ _ (fun ⟨mag, ()⟩ m1 => m1 = m ∧
          mag = if (x >>> 63#64) ≠ 0#64 then 0#64 - x else x) ?_ ?_
        · rintro ⟨mag, ⟨⟩⟩ m1 ⟨hm1, hmag⟩
          subst hm1
          have hmagNe0 : mag ≠ 0#64 := by
            rw [hmag]; rcases h01 with h0 | h1
            · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]; exact hxNe0
            · rw [h1]; change 0#64 - x ≠ 0#64
              intro hz; have hx0 : x = 0#64 := by
                have h := congrArg (· + x) hz; simpa using h.symm
              exact hxNe0 hx0
          sym =>
            fsteps
            · tactic =>
                rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2 m3 o3 o3Eq ho3 hm3
                have ho3Eq : o3 = ((os.set 0 (x >>> 63#64)).set 1 1#64).set 2 mag := by
                  rw [o3Eq, o2Eq, o1Eq]; rfl
                have hget0 : o3.getD 0 0#64 = x >>> 63#64 := by
                  rw [ho3Eq]; simp [List.getD_eq_getElem?_getD, show 0 < os.length by omega,
                    List.getElem_set_ne (by decide : 2 ≠ 0),
                    List.getElem_set_ne (by decide : 1 ≠ 0), List.getElem_set_self]
                have hget1 : o3.getD 1 0#64 = 1#64 := by
                  rw [ho3Eq]; simp [List.getD_eq_getElem?_getD, show 1 < os.length by omega,
                    List.getElem_set_ne (by decide : 2 ≠ 1), List.getElem_set_self]
                have hget2 : o3.getD 2 0#64 = mag := by
                  rw [ho3Eq]; simp [List.getD_eq_getElem?_getD, show 2 < os.length by omega,
                    List.getElem_set_self]
                refine hQ 1#64 o3 m3 (Or.inr rfl) (by omega) hm3 (fun _ => ⟨⟨by
                  rw [ho3Eq]; simp; omega, ?_, ?_, ?_, ?_⟩, ?_⟩)
                · rw [hget0]; rcases h01 with h | h <;> simp [h]
                · rw [hget1]; change 1 ≤ maxLimbs; omega
                · rw [hget1]; intro h; exact absurd h (by decide)
                · intro _; simp only [Nat.zero_add, hget1,
                    show (1#64 : BitVec 64).toNat = 1 from rfl, show 2 + 1 - 1 = 2 by rfl]
                  rw [hget2]; exact hmagNe0
                · unfold decodeSbnAt
                  have hd := list_take1_drop2_set012 os (x >>> 63#64) 1#64 mag (by omega)
                  simp only [Nat.zero_add]
                  rw [hget0, hget1, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    ho3Eq, hd, hxInt, hmag]
                  simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
                  rcases h01 with h | h <;> simp [h]
        · intro Jm hJm
          sym =>
            fsteps_nogrp
            · tactic =>
                have hne : x >>> 63#64 ≠ 0#64 := by assumption
                exact hJm (0#64 - x, ()) m ⟨rfl, (ite_eq_left (fun h => absurd h hne)).symm⟩
            · tactic =>
                have heq : x >>> 63#64 = 0#64 := by assumption
                exact hJm (x, ()) m ⟨rfl, (ite_eq_right (fun h => absurd heq h)).symm⟩

/-! ## 3. `sbn_add_signed_wp` -/

/-- Helper for writing a `bn_add` / `bn_sub` result `(rn, tmp0)` into `out` via `bn_copy`. -/
private theorem sbn_write_res_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {out tmp0 : BitVec 64} {oXs tXs' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {maxLimbs signBv : BitVec 64} {val : Nat}
    (hmlLe : maxLimbs.toNat ≤ 64) (hosLen : maxLimbs.toNat + 2 ≤ oXs.length)
    (htLen : limbLenNat val ≤ tXs'.length) (hval : limbsVal (tXs'.take (limbLenNat val)) = val)
    (hs01 : signBv = 0#64 ∨ signBv = 1#64) (hm : (array64 out oXs ⋆ array64 tmp0 tXs' ⋆ R) m)
    (hFail : Q (0#64, ()) m)
    (hOk : ∀ (oXs' : List (BitVec 64)) (m' : Mem 64), oXs'.length = oXs.length →
      (array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m' → sbnSlotWf oXs' 0 maxLimbs.toNat →
      decodeSbnAt oXs' 0 = (if signBv = 0#64 then Int.ofNat val else -Int.ofNat val) →
      Q (1#64, ()) m') :
    let rn := BitVec.ofNat 64 (limbLenNat val)
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args :=
        (Arg.var rn, Arg.var maxLimbs, ()) } fun pgt =>
      Expr.jnz (Arg.var pgt.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 0, Arg.imm 8, ()) } fun o0a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var out, Arg.var o0a.fst, ()) } fun o0 =>
      Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun png =>
        Expr.store (t := i64) (Arg.var png.fst) (Arg.var o0.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.imm 1, Arg.imm 8, ()) } fun o1a =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var out, Arg.var o1a.fst, ()) } fun o1 =>
              Expr.store (t := i64) (Arg.var rn) (Arg.var o1.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.imm 2, Arg.imm 8, ()) } fun o2a =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var out, Arg.var o2a.fst, ()) } fun o2 =>
              Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                (Arg.var o2.fst, Arg.var tmp0, Arg.var rn, ()) fun _ =>
              Expr.ret (Arg.imm (t := i64) 1, ()))))
            Blocks.nil)
        fun Jng =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
            (Arg.var rn, Arg.imm 0, ()) } fun rz =>
          Expr.jnz (Arg.var rz.fst) (Expr.jump Jng.fst (Arg.imm 0, ()))
            (Expr.jump Jng.fst (Arg.var signBv, ())))) m := by
  intro rn
  have hrnLt64 : limbLenNat val < 2 ^ 64 := by
    have htLt : tXs'.length ≤ 2 ^ 61 := sbn_array64_len2 hm
    omega
  have hrnNat : rn.toNat = limbLenNat val := by
    dsimp only [rn]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnLt64]
  sym =>
    fsteps_nogrp
    · tactic => exact hFail
    · tactic =>
        have hrnLe : limbLenNat val ≤ maxLimbs.toNat := by
          have h : ¬ maxLimbs.toNat < rn.toNat := by assumption
          rw [hrnNat] at h; omega
        refine wp_join_tup _ _ (fun ⟨ng, ()⟩ m1 => m1 = m ∧
          ng = if limbLenNat val = 0 then 0#64 else signBv) ?_ ?_
        · rintro ⟨ng, ⟨⟩⟩ m1 ⟨hm1, hng⟩; subst hm1
          sym =>
            fsteps
            · tactic =>
                rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
                have ho2Split : o2 = ng :: rn :: oXs.drop 2 := by
                  rw [o2Eq, o1Eq]; exact list_set01_eq oXs ng rn (by omega)
                have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                have hm2Split : (array64 (out + (2 : BitVec 64) * (8 : BitVec 64)) (oXs.drop 2) ⋆
                    array64 tmp0 tXs' ⋆ (array64 out [ng, rn] ⋆ R)) m2 := by
                  rw [ho2Split] at hm2
                  have h1 : (array64 out (ng :: rn :: oXs.drop 2) ⋆ (array64 tmp0 tXs' ⋆ R)) m2 :=
                    hm2
                  rw [← sbnSlot_join2 out ng rn (oXs.drop 2)] at h1; rw [h16]
                  exact sbn_sep_slot_split1 h1
                apply wp_call_of_spec; apply hCopy
                dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
                refine ⟨oXs.drop 2, tXs', array64 out [ng, rn] ⋆ R,
                  by simp [hrnNat]; omega, by rw [hrnNat]; exact htLen, hm2Split, ?_⟩
                intro m3 hm3
                let body' := tXs'.take (limbLenNat val) ++ (oXs.drop 2).drop (limbLenNat val)
                let oXs' := ng :: rn :: body'
                have hm3Re : (array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m3 := by
                  rw [h16, hrnNat] at hm3
                  have h1 := sbn_sep_slot_rejoin_copy hm3
                  rw [sbnSlot_join2 out ng rn body'] at h1; exact sep_assoc_l3 h1
                have hng01 : ng = 0#64 ∨ ng = 1#64 := by
                  rw [hng]; by_cases h : limbLenNat val = 0 <;> simp [h, hs01]
                have ⟨hwf, hdec⟩ := sbnSlotWf_of_trimmed_copy ng tXs' (oXs.drop 2) maxLimbs.toNat
                  (limbLenNat val) hmlLe hrnLe htLen (by simp; omega) hng01
                  (fun hz => by simp [hng, hz]) (by rw [hval])
                have hdec' : decodeSbnAt oXs' 0 =
                    if signBv = 0#64 then Int.ofNat val else -Int.ofNat val := by
                  change decodeSbnAt (ng :: BitVec.ofNat 64 (limbLenNat val) :: body') 0 = _
                  rw [hdec, hval]
                  by_cases hz : limbLenNat val = 0
                  · have hv0 : val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fun hp =>
                      Nat.ne_of_gt (limbLenNat_pos_iff.mpr hp) hz)
                    subst hv0; simp [hng, hz]
                  · simp [hng, hz]
                exact hOk oXs' m3 (by simp [oXs', body', List.length_take_of_le htLen]; omega)
                  hm3Re hwf hdec'
        · intro Jng hJng
          sym =>
            fsteps_nogrp
            · tactic =>
                have h0 : rn = 0#64 := by assumption
                have ht0 : limbLenNat val = 0 := by
                  have := congrArg BitVec.toNat h0; simpa [hrnNat] using this
                exact hJng (0#64, ()) m ⟨rfl, by simp [ht0]⟩
            · tactic =>
                have hne : rn ≠ 0#64 := by assumption
                have htne : limbLenNat val ≠ 0 := fun h0 =>
                  hne (by dsimp only [rn]; simp [h0])
                exact hJng (signBv, ()) m ⟨rfl, by simp [htne]⟩

private theorem sbn_copy_slot_post (out src : BitVec 64)
    (oXs srcXs : List (BitVec 64)) (R : Mem 64 → Prop) (m3 : Mem 64)
    (ng : BitVec 64) (maxLimbs : Nat)
    (hsLen : 2 + maxLimbs ≤ srcXs.length) (hoLen : maxLimbs + 2 ≤ oXs.length)
    (hmlLe : maxLimbs ≤ 64) (hsnLe : (srcXs.getD 1 0#64).toNat ≤ maxLimbs)
    (hng01 : ng = 0#64 ∨ ng = 1#64) (hngZ : (srcXs.getD 1 0#64).toNat = 0 → ng = 0#64)
    (hsTrim : limbLenNat (limbsVal ((srcXs.drop 2).take (srcXs.getD 1 0#64).toNat)) =
      (srcXs.getD 1 0#64).toNat)
    (hm3 : (array64 (out + 16#64) ((srcXs.drop 2).take (srcXs.getD 1 0#64).toNat ++
        (oXs.drop 2).drop (srcXs.getD 1 0#64).toNat) ⋆ array64 (src + 16#64) (srcXs.drop 2) ⋆
      (array64 out [ng, srcXs.getD 1 0#64] ⋆ array64 src (srcXs.take 2) ⋆ R)) m3) :
    let oXs' := ng :: srcXs.getD 1 0#64 ::
      ((srcXs.drop 2).take (srcXs.getD 1 0#64).toNat ++
        (oXs.drop 2).drop (srcXs.getD 1 0#64).toNat)
    oXs'.length = oXs.length ∧ (array64 src srcXs ⋆ array64 out oXs' ⋆ R) m3 ∧
    sbnSlotWf oXs' 0 maxLimbs ∧ decodeSbnAt oXs' 0 =
      if ng = 0#64 then Int.ofNat (limbsVal ((srcXs.drop 2).take (srcXs.getD 1 0#64).toNat))
      else -Int.ofNat (limbsVal ((srcXs.drop 2).take (srcXs.getD 1 0#64).toNat)) := by
  intro oXs'
  let sn := srcXs.getD 1 0#64
  let body' := (srcXs.drop 2).take sn.toNat ++ (oXs.drop 2).drop sn.toNat
  have hm3Re : (array64 src srcXs ⋆ array64 out oXs' ⋆ R) m3 := by
    have h1 := sbn_sep_slot_rejoin2 hm3
    rw [sbnSlot_join2 out ng sn body', ← sbnSlot_split2 src srcXs (by omega)] at h1
    exact sep_rot2 h1
  have hsnBv : sn = BitVec.ofNat 64 sn.toNat := (bv64_ofNat_toNat sn).symm
  have hsLen' : (srcXs.getD 1 0#64).toNat ≤ (srcXs.drop 2).length := by
    rw [List.length_drop]; omega
  have ⟨hwf, hdec⟩ := sbnSlotWf_of_trimmed_copy ng (srcXs.drop 2) (oXs.drop 2) maxLimbs
    (srcXs.getD 1 0#64).toNat hmlLe hsnLe hsLen' (by rw [List.length_drop]; omega)
    hng01 hngZ hsTrim
  refine ⟨by simp only [oXs', List.length_cons, List.length_append,
      List.length_take_of_le hsLen', List.length_drop]; omega, hm3Re,
    by dsimp only [oXs', sn, body']; rwa [← hsnBv] at hwf,
    by dsimp only [oXs', sn, body']; rwa [← hsnBv] at hdec⟩

private theorem sbn_add_signed_sub_cont {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (a b out tmp0 : BitVec 64) (aXs bXs oXs tXs' : List (BitVec 64))
    (R : Mem 64 → Prop) (m1 : Mem 64) (maxLimbs signBv : BitVec 64) (bigVal smallVal : Nat)
    (hmlLe : maxLimbs.toNat ≤ 64) (hosLen : maxLimbs.toNat + 2 ≤ oXs.length)
    (haLen : 2 ≤ aXs.length) (hbLen : 2 ≤ bXs.length) (hs01 : signBv = 0#64 ∨ signBv = 1#64)
    (hm1 : (array64 (a + 16#64) (aXs.drop 2) ⋆ array64 (b + 16#64) (bXs.drop 2) ⋆
      array64 tmp0 tXs' ⋆ (array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆
      array64 out oXs ⋆ R)) m1)
    (htnLe : limbLenNat (bigVal - smallVal) ≤ tXs'.length)
    (hdiffVal : limbsVal (tXs'.take (limbLenNat (bigVal - smallVal))) = bigVal - smallVal)
    (hFail : Q (0#64, ()) m1)
    (hDone : ∀ (oXs' : List (BitVec 64)) (m2 : Mem 64), oXs'.length = oXs.length →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m2 →
      sbnSlotWf oXs' 0 maxLimbs.toNat → decodeSbnAt oXs' 0 =
        (if signBv = 0#64 then Int.ofNat (bigVal - smallVal) else -Int.ofNat (bigVal - smallVal)) →
      Q (1#64, ()) m2) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args :=
        (Arg.var (BitVec.ofNat 64 (limbLenNat (bigVal - smallVal))),
          Arg.var maxLimbs, ()) } fun pgt =>
      Expr.jnz (Arg.var pgt.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 0, Arg.imm 8, ()) } fun o0a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var out, Arg.var o0a.fst, ()) } fun o0 =>
      Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun png =>
        Expr.store (t := i64) (Arg.var png.fst) (Arg.var o0.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.imm 1, Arg.imm 8, ()) } fun o1a =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var out, Arg.var o1a.fst, ()) } fun o1 =>
        Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 (limbLenNat (bigVal - smallVal))))
          (Arg.var o1.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.imm 2, Arg.imm 8, ()) } fun o2a =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var out, Arg.var o2a.fst, ()) } fun o2 =>
        Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy" (Arg.var o2.fst, Arg.var tmp0,
          Arg.var (BitVec.ofNat 64 (limbLenNat (bigVal - smallVal))), ()) fun _ =>
        Expr.ret (Arg.imm (t := i64) 1, ())))) Blocks.nil)
        fun Jng =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
            (Arg.var (BitVec.ofNat 64 (limbLenNat (bigVal - smallVal))),
              Arg.imm 0, ()) } fun rz =>
          Expr.jnz (Arg.var rz.fst) (Expr.jump Jng.fst (Arg.imm 0, ()))
            (Expr.jump Jng.fst (Arg.var signBv, ())))) m1 := by
  have hm1Re : (array64 out oXs ⋆ array64 tmp0 tXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m1 := by
    have h1 := sbn_rejoin_2slots a b aXs bXs (array64 tmp0 tXs' ⋆ array64 out oXs ⋆ R) m1
      haLen hbLen (sep_cast hm1 (by ac_rfl))
    exact sep_cast h1 (by ac_rfl)
  refine sbn_write_res_wp hCopy (val := bigVal - smallVal) hmlLe hosLen htnLe hdiffVal hs01 hm1Re
    hFail fun oXs' m2 ho2Len hm2 hwf hdec =>
      hDone oXs' m2 ho2Len (sep_cast hm2 (by ac_rfl)) hwf hdec

private theorem sbn_decode_ite_of_01 {xs : List (BitVec 64)}
    (h01 : (xs.getD 0 0#64).toNat = 0 ∨ (xs.getD 0 0#64).toNat = 1)
    (hdec : decodeSbnAt xs 0 = if (xs.getD 0 0#64).toNat = 0
      then Int.ofNat (limbsVal ((xs.drop 2).take (xs.getD 1 0#64).toNat))
      else -Int.ofNat (limbsVal ((xs.drop 2).take (xs.getD 1 0#64).toNat))) :
    decodeSbnAt xs 0 = if xs.getD 0 0#64 = 0#64
      then Int.ofNat (limbsVal ((xs.drop 2).take (xs.getD 1 0#64).toNat))
      else -Int.ofNat (limbsVal ((xs.drop 2).take (xs.getD 1 0#64).toNat)) := by
  rw [hdec]; rcases h01 with h0 | h1
  · have h0' : xs.getD 0 0#64 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
    rw [h0, h0']; rfl
  · have h1' : xs.getD 0 0#64 = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h1)
    rw [h1, h1']; simp [show (1#64 : BitVec 64) ≠ 0#64 by decide]

/-- WP soundness of `sbn_add_signed(a, b, out, tmp0, max_limbs)`. -/
public theorem sbn_add_signed_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) :
    ∀ xs m Q X, sbnAddSignedSpec xs m Q X → Func.wp Γ sbn_add_signed_body xs m Q X := by
  rintro ⟨a, b, out, tmp0, maxLimbs, ⟨⟩⟩ m Q X
    ⟨aXs, bXs, oXs, tXs, R, hmlPos, hmlLe, hAWf, hBWf, hosLen, htLen,
      haLt, hbLt, hoLt, htLt, hm, hQ⟩
  have ⟨haNeg01, haLenLe, _, haZ, _, haDec⟩ := decodeSbnAt_eq_of_wf aXs maxLimbs.toNat hAWf
  have ⟨hbNeg01, hbLenLe, _, hbZ, _, hbDec⟩ := decodeSbnAt_eq_of_wf bXs maxLimbs.toNat hBWf
  have haLen : 2 + maxLimbs.toNat ≤ aXs.length := by simpa only [Nat.zero_add] using hAWf.1
  have hbLen : 2 + maxLimbs.toNat ≤ bXs.length := by simpa only [Nat.zero_add] using hBWf.1
  let aneg := aXs.getD 0 0#64; let an := aXs.getD 1 0#64
  let bneg := bXs.getD 0 0#64; let bn := bXs.getD 1 0#64
  let aMag := limbsVal ((aXs.drop 2).take an.toNat)
  let bMag := limbsVal ((bXs.drop 2).take bn.toNat)
  have haLenLe' : an.toNat ≤ maxLimbs.toNat := haLenLe
  have hbLenLe' : bn.toNat ≤ maxLimbs.toNat := hbLenLe
  have ha0 : aXs[0]'(by omega) = aneg := by simp [aneg, List.getD_eq_getElem?_getD,
    show 0 < aXs.length by omega]
  have ha1 : aXs[8 / 8]'(by omega) = an := by simp [an, List.getD_eq_getElem?_getD,
    show 1 < aXs.length by omega]
  have hb0 : bXs[0]'(by omega) = bneg := by simp [bneg, List.getD_eq_getElem?_getD,
    show 0 < bXs.length by omega]
  have hb1 : bXs[8 / 8]'(by omega) = bn := by simp [bn, List.getD_eq_getElem?_getD,
    show 1 < bXs.length by omega]
  have haNegBv : aneg = 0#64 ∨ aneg = 1#64 := bv01_of_toNat haNeg01
  have hbNegBv : bneg = 0#64 ∨ bneg = 1#64 := bv01_of_toNat hbNeg01
  have haDec' : decodeSbnAt aXs 0 = if aneg = 0#64 then Int.ofNat aMag else -Int.ofNat aMag :=
    sbn_decode_ite_of_01 haNeg01 haDec
  have hbDec' : decodeSbnAt bXs 0 = if bneg = 0#64 then Int.ofNat bMag else -Int.ofNat bMag :=
    sbn_decode_ite_of_01 hbNeg01 hbDec
  have haTrim : limbLenNat aMag = an.toNat := limbLenNat_trimmed_of_wf hAWf
  have hbTrim : limbLenNat bMag = bn.toNat := limbLenNat_trimmed_of_wf hBWf
  have hFail0 : ∀ (oXs' tXs' : List (BitVec 64)) (m' : Mem 64),
      oXs'.length = oXs.length → tXs'.length = tXs.length →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun o' t' m' hol htl hm' =>
      hQ 0#64 o' t' m' (Or.inl rfl) hol htl hm' (fun h => absurd h (by decide))
  unfold Func.wp sbn_add_signed_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have han0 : an = 0#64 := by rw [← ha1]; assumption
        have haVal0 : decodeSbnAt aXs 0 = 0 := by
          rw [haDec]; change (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) = 0
          simp [aMag, han0]
        refine wp_join_tup _ _ (fun ⟨ng, ()⟩ m1 => m1 = m ∧
          ng = if bn = 0#64 then 0#64 else bneg) ?_ ?_
        · rintro ⟨ng, ⟨⟩⟩ m1 ⟨hm1, hng⟩; subst hm1
          sym =>
            fsteps
            · tactic =>
                rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
                have ho2Split : o2 = ng :: bn :: oXs.drop 2 := by
                  rw [o2Eq, o1Eq, hb1]; exact list_set01_eq oXs ng bn (by omega)
                have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                have hm2Split : (array64 (out + (2 : BitVec 64) * (8 : BitVec 64)) (oXs.drop 2) ⋆
                    array64 (b + (2 : BitVec 64) * (8 : BitVec 64)) (bXs.drop 2) ⋆
                    (array64 out [ng, bn] ⋆ array64 b (bXs.take 2) ⋆ array64 a aXs ⋆
                      array64 tmp0 tXs ⋆ R)) m2 := by
                  rw [ho2Split] at hm2
                  have h1 := hm2
                  rw [← sbnSlot_join2 out ng bn (oXs.drop 2), sbnSlot_split2 b bXs (by omega)] at h1
                  rw [h16]
                  exact sbn_sep_copy_b_split2 h1
                apply wp_call_of_spec; apply hCopy
                dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
                refine ⟨oXs.drop 2, bXs.drop 2,
                  array64 out [ng, bn] ⋆ array64 b (bXs.take 2) ⋆ array64 a aXs ⋆ array64 tmp0 tXs ⋆
                    R,
                  by rw [List.length_drop, hb1]; omega,
                  by rw [List.length_drop, hb1]; omega, hm2Split, ?_⟩
                intro m3 hm3
                rw [h16, hb1] at hm3
                have hng01 : ng = 0#64 ∨ ng = 1#64 := by
                  rw [hng]; by_cases h : bn = 0#64 <;> simp [h, hbNegBv]
                have ⟨hoL, hm3Re, hwf', hdec'⟩ := sbn_copy_slot_post out b oXs bXs
                  (array64 a aXs ⋆ array64 tmp0 tXs ⋆ R) m3 ng maxLimbs.toNat hbLen hosLen hmlLe
                  hbLenLe' hng01
                  (fun hz => by
                    have hz' : bXs.getD 1 0#64 = 0#64 := BitVec.eq_of_toNat_eq hz
                    simp only [hng, show bn = 0#64 from hz', ↓reduceIte])
                  hbTrim (by dsimp only [bn] at hm3; exact sbn_sep_copy_b_hm3 hm3)
                refine hQ 1#64 _ tXs m3 (Or.inr rfl) hoL rfl (sbn_sep_copy_b_ret hm3Re)
                  (fun _ => ⟨hwf', ?_⟩)
                rw [hdec', haVal0, Int.zero_add, hbDec', hng]
                dsimp only [bn, bneg, bMag]
                by_cases hbz : bXs.getD 1 0#64 = 0#64
                · have h0' : bXs.getD 0 0#64 = 0#64 :=
                    BitVec.eq_of_toNat_eq (hbZ (by rw [hbz]; rfl))
                  simp only [hbz, h0', ↓reduceIte]
                · simp only [hbz, ↓reduceIte]
        · intro Jng hJng
          sym =>
            fsteps_nogrp
            · tactic =>
                exact hJng (0#64, ()) m ⟨rfl, by simp [show bn = 0#64 by rw [← hb1]; assumption]⟩
            · tactic =>
                rw [hb0]
                exact hJng (bneg, ()) m ⟨rfl, by simp [show bn ≠ 0#64 by rw [← hb1]; assumption]⟩
    · tactic =>
        have hanNe0 : an ≠ 0#64 := by rw [← ha1]; assumption
        have hbn0 : bn = 0#64 := by rw [← hb1]; assumption
        have hbVal0 : decodeSbnAt bXs 0 = 0 := by
          rw [hbDec]; change (if bneg.toNat = 0 then Int.ofNat bMag else -Int.ofNat bMag) = 0
          simp [bMag, hbn0]
        sym =>
          fsteps
          · tactic =>
              rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
              have ho2Split : o2 = aneg :: an :: oXs.drop 2 := by
                rw [o2Eq, o1Eq, ha0, ha1]; exact list_set01_eq oXs aneg an (by omega)
              have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
              have hm2Split : (array64 (out + (2 : BitVec 64) * (8 : BitVec 64)) (oXs.drop 2) ⋆
                  array64 (a + (2 : BitVec 64) * (8 : BitVec 64)) (aXs.drop 2) ⋆ (array64 out
                  [aneg, an] ⋆ array64 a (aXs.take 2) ⋆ array64 b bXs ⋆ array64 tmp0 tXs ⋆ R))
                  m2 := by
                rw [ho2Split] at hm2
                have h1 := hm2
                rw [← sbnSlot_join2 out aneg an (oXs.drop 2), sbnSlot_split2 a aXs (by omega)] at h1
                rw [h16]
                exact sbn_sep_copy_a_split2 h1
              apply wp_call_of_spec; apply hCopy
              dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
              refine ⟨oXs.drop 2, aXs.drop 2, array64 out [aneg, an] ⋆ array64 a (aXs.take 2) ⋆
                  array64 b bXs ⋆ array64 tmp0 tXs ⋆ R, by rw [List.length_drop, ha1]; omega,
                by rw [List.length_drop, ha1]; omega, hm2Split, ?_⟩
              intro m3 hm3; rw [h16, ha1] at hm3
              have ⟨hoL, hm3Re, hwf', hdec'⟩ := sbn_copy_slot_post out a oXs aXs
                (array64 b bXs ⋆ array64 tmp0 tXs ⋆ R) m3 aneg maxLimbs.toNat haLen hosLen hmlLe
                haLenLe' haNegBv (fun hz => absurd (BitVec.eq_of_toNat_eq hz) hanNe0) haTrim
                (by dsimp only [an] at hm3; exact sbn_sep_copy_a_hm3 hm3)
              refine hQ 1#64 _ tXs m3 (Or.inr rfl) hoL rfl (sbn_sep_copy_a_ret hm3Re)
                (fun _ => ⟨hwf', by rw [hdec', hbVal0, Int.add_zero, haDec']⟩)
    · tactic =>
        have hsame : aneg = bneg := by rw [← ha0, ← hb0]; assumption
        have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
        have hmSplit : (array64 (a + (2 : BitVec 64) * (8 : BitVec 64)) (aXs.drop 2) ⋆
            array64 (b + (2 : BitVec 64) * (8 : BitVec 64)) (bXs.drop 2) ⋆ array64 tmp0 tXs ⋆
            (array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ R)) m := by
          rw [h16]
          have h1 := sbn_split_2slots a b aXs bXs (array64 out oXs ⋆ array64 tmp0 tXs ⋆ R) m
            (by omega) (by omega) (sbn_sep_assoc_pair_r5 hm)
          exact sbn_sep_pull3_in h1
        apply wp_call_of_spec; apply hAdd
        dsimp only [bnAddSpec, vals, Tup.map]; simp only [arg_val_var]
        refine ⟨aXs.drop 2, bXs.drop 2, tXs,
          array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ R,
          by rw [List.length_drop, ha1]; omega, by rw [List.length_drop, hb1]; omega,
          by rw [ha1, hb1]; have := Nat.max_le.mpr ⟨haLenLe', hbLenLe'⟩; omega,
          by rw [ha1, hb1]; have := Nat.max_le.mpr ⟨haLenLe', hbLenLe'⟩; omega, hmSplit, ?_⟩
        intro tXs' m1 ht1Len htn1Le hsumVal hm1; rw [h16] at hm1
        have hm1Re : (array64 out oXs ⋆ array64 tmp0 tXs' ⋆
            (array64 a aXs ⋆ array64 b bXs ⋆ R)) m1 := by
          have h1 := sbn_rejoin_2slots a b aXs bXs (array64 tmp0 tXs' ⋆ array64 out oXs ⋆ R) m1
            (by omega) (by omega) (sbn_sep_rejoin_in_t hm1)
          exact sbn_sep_rejoin_out_t h1
        rw [ha0, ha1, hb1]
        refine sbn_write_res_wp hCopy (val := aMag + bMag) hmlLe hosLen
          (by rw [ht1Len]; simpa [ha1, hb1, aMag, bMag] using htn1Le)
          (by simpa [ha1, hb1, aMag, bMag] using hsumVal) haNegBv hm1Re
          (hFail0 oXs tXs' m1 rfl ht1Len (sbn_sep_ot_to_ab hm1Re))
          fun oXs' m2 ho2Len hm2 hwf hdec => hQ 1#64 oXs' tXs' m2 (Or.inr rfl) ho2Len ht1Len
            (sbn_sep_ot_to_ab hm2) fun _ => ⟨hwf, by
              rw [hdec, haDec', hbDec', ← hsame]
              rcases haNegBv with h | h <;> simp [h, show (1#64 : BitVec 64) ≠ 0#64 by decide] <;>
                omega⟩
    · tactic =>
        have hdiff : aneg ≠ bneg := by rw [← ha0, ← hb0]; assumption
        have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
        have hmCmp : (array64 (a + (2 : BitVec 64) * (8 : BitVec 64)) (aXs.drop 2) ⋆
            array64 (b + (2 : BitVec 64) * (8 : BitVec 64)) (bXs.drop 2) ⋆
            (array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆
              array64 tmp0 tXs ⋆ R)) m := by
          rw [h16]
          exact sbn_sep_cmp_ok (sbn_split_2slots a b aXs bXs
            (array64 out oXs ⋆ array64 tmp0 tXs ⋆ R) m (by omega) (by omega)
            (sbn_sep_assoc_pair_r5 hm))
        clear hm
        apply wp_call_of_spec; apply hCmp
        dsimp only [bnCmpSpec, vals, Tup.map]; simp only [arg_val_var]
        refine ⟨aXs.drop 2, bXs.drop 2,
          array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ array64 tmp0 tXs ⋆ R,
          by rw [List.length_drop, ha1]; omega,
          by rw [List.length_drop, hb1]; omega, hmCmp, ?_⟩
        sym =>
          fsteps_nogrp
          · tactic =>
              rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
              have heqMag : aMag = bMag := by
                have h : cmpResult64 (limbsVal ((aXs.drop 2).take (aXs[8 / 8]'(by omega)).toNat))
                    (limbsVal ((bXs.drop 2).take (bXs[8 / 8]'(by omega)).toNat)) = 0#64 := by
                      assumption
                rw [ha1, hb1] at h; exact (cmpResult64_eq0_eq aMag bMag).mp h
              have ho2Eq : o2 = (oXs.set 0 0#64).set 1 0#64 := by rw [o2Eq, o1Eq]
              rw [h16] at hm2
              have hm2Re : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out o2 ⋆
                  array64 tmp0 tXs ⋆ R) m2 := by
                have h1 := sbn_rejoin_2slots a b aXs bXs (array64 out o2 ⋆ array64 tmp0 tXs ⋆ R) m2
                  (by omega) (by omega) (sbn_sep_cmp0_rejoin_prep hm2)
                exact sbn_sep_cmp0_done h1
              have ⟨hwf, hdec⟩ := sbnSlotWf_zero_write oXs maxLimbs.toNat (by omega)
              refine hQ 1#64 o2 tXs m2 (Or.inr rfl) (by omega) rfl hm2Re (fun _ => ⟨by
                rwa [ho2Eq], ?_⟩)
              rw [ho2Eq, hdec, haDec', hbDec', heqMag]
              rcases haNegBv with h0 | h1 <;> rcases hbNegBv with h2 | h3
              · exact absurd (h0.trans h2.symm) hdiff
              · simp [h0, h3]; omega
              · simp [h1, h2]; omega
              · exact absurd (h1.trans h3.symm) hdiff
          · tactic =>
              have hgtMag : bMag < aMag := (cmpResult64_gt0_iff aMag bMag).mp (by
                simpa [ha1, hb1, aMag, bMag] using (by assumption : (0#64 : BitVec 64).slt
                  (cmpResult64 (limbsVal ((aXs.drop 2).take (aXs[8 / 8]'(by omega)).toNat))
                    (limbsVal ((bXs.drop 2).take (bXs[8 / 8]'(by omega)).toNat))) = true))
              apply wp_call_of_spec; apply hSub
              dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]
              refine ⟨aXs.drop 2, bXs.drop 2, tXs,
                array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ R,
                by rw [List.length_drop, ha1]; omega, by rw [List.length_drop, hb1]; omega,
                by rw [ha1]; omega, by simp only [ha1, hb1]; exact Nat.le_of_lt hgtMag,
                sbn_sep_cmp_out hmCmp, fun tXs' m1 ht1Len htn1Le hdiffVal hm1 => ?_⟩
              rw [h16] at hm1; rw [ha0, ha1, hb1]
              refine sbn_add_signed_sub_cont hCopy a b out tmp0 aXs bXs oXs tXs' R m1 maxLimbs
                aneg aMag bMag hmlLe hosLen (by omega) (by omega) haNegBv hm1
                (by rw [ht1Len]; simpa [ha1, hb1, aMag, bMag] using htn1Le)
                (by simpa [ha1, hb1, aMag, bMag] using hdiffVal)
                (hFail0 oXs tXs' m1 rfl ht1Len (by
                  have h1 := sbn_rejoin_2slots a b aXs bXs
                    (array64 tmp0 tXs' ⋆ array64 out oXs ⋆ R) m1 (by omega) (by omega)
                    (sbn_sep_rejoin_in_t hm1)
                  exact sbn_sep_rejoin_fail h1)) fun oXs' m2 ho2Len hm2 hwf hdec =>
                hQ 1#64 oXs' tXs' m2 (Or.inr rfl) ho2Len ht1Len hm2 fun _ => ⟨hwf, by
                  rw [hdec, haDec', hbDec']
                  rcases haNegBv with h0 | h1 <;> rcases hbNegBv with h2 | h3
                  · exact absurd (h0.trans h2.symm) hdiff
                  · simp [h0, h3]; omega
                  · simp [h1, h2, show (1#64 : BitVec 64) ≠ 0#64 by decide]; omega
                  · exact absurd (h1.trans h3.symm) hdiff⟩
          · tactic =>
              have hltMag : aMag < bMag := lt_of_cmp_not_eq0_not_gt0
                (by simpa [ha1, hb1, aMag, bMag] using (by assumption :
                  cmpResult64 (limbsVal ((aXs.drop 2).take (aXs[8 / 8]'(by omega)).toNat))
                    (limbsVal ((bXs.drop 2).take (bXs[8 / 8]'(by omega)).toNat)) ≠ 0#64))
                (by simpa [ha1, hb1, aMag, bMag] using (by assumption : (0#64 : BitVec 64).slt
                  (cmpResult64 (limbsVal ((aXs.drop 2).take (aXs[8 / 8]'(by omega)).toNat))
                    (limbsVal ((bXs.drop 2).take (bXs[8 / 8]'(by omega)).toNat))) = false))
              apply wp_call_of_spec; apply hSub
              dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]
              refine ⟨bXs.drop 2, aXs.drop 2, tXs,
                array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ R,
                by rw [List.length_drop, hb1]; omega, by rw [List.length_drop, ha1]; omega,
                by rw [hb1]; omega, by simp only [ha1, hb1]; exact Nat.le_of_lt hltMag,
                sbn_sep_cmp_out_sw hmCmp, fun tXs' m1 ht1Len htn1Le hdiffVal hm1 => ?_⟩
              rw [h16] at hm1; rw [hb0, ha1, hb1]
              refine sbn_add_signed_sub_cont hCopy a b out tmp0 aXs bXs oXs tXs' R m1 maxLimbs
                bneg bMag aMag hmlLe hosLen (by omega) (by omega) hbNegBv (sbn_sep_sub_cont_sw hm1)
                (by rw [ht1Len]; simpa [ha1, hb1, aMag, bMag] using htn1Le)
                (by simpa [ha1, hb1, aMag, bMag] using hdiffVal)
                (hFail0 oXs tXs' m1 rfl ht1Len (by
                  have h1 := sbn_rejoin_2slots a b aXs bXs
                    (array64 tmp0 tXs' ⋆ array64 out oXs ⋆ R) m1 (by omega) (by omega)
                    (sbn_sep_rejoin_in_t_sw hm1)
                  exact sbn_sep_rejoin_fail h1)) fun oXs' m2 ho2Len hm2 hwf hdec =>
                hQ 1#64 oXs' tXs' m2 (Or.inr rfl) ho2Len ht1Len hm2 fun _ => ⟨hwf, by
                  rw [hdec, haDec', hbDec']
                  rcases haNegBv with h0 | h1 <;> rcases hbNegBv with h2 | h3
                  · exact absurd (h0.trans h2.symm) hdiff
                  · simp [h0, h3, show (1#64 : BitVec 64) ≠ 0#64 by decide]; omega
                  · simp [h1, h2]; omega
                  · exact absurd (h1.trans h3.symm) hdiff⟩

/-! ## 4. `sbn_mul_acc_wp`, `sbn_finish_wp`, `sbn_finish_mod_wp` -/

private theorem sbn_mul_acc_split_wa {acc wSlot aSlot tmp0 tmp1 : BitVec 64}
    {accXs wXs aXs t0Xs t1Xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwLen : 2 ≤ wXs.length) (haLen : 2 ≤ aXs.length)
    (hm : (array64 acc accXs ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
      array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R) m) :
    (array64 (wSlot + (2 : BitVec 64) * (8 : BitVec 64)) (wXs.drop 2) ⋆
      array64 (aSlot + (2 : BitVec 64) * (8 : BitVec 64)) (aXs.drop 2) ⋆
      array64 tmp0 t0Xs ⋆
      (array64 wSlot (wXs.take 2) ⋆ array64 aSlot (aXs.take 2) ⋆ array64 acc accXs ⋆
        array64 tmp1 t1Xs ⋆ R)) m := by
  have h1 := sbn_sep_mul_in hm
  rw [sbnSlot_split2 wSlot wXs hwLen, sbnSlot_split2 aSlot aXs haLen] at h1
  rw [show (2 : BitVec 64) * (8 : BitVec 64) = 16#64 from rfl]
  exact sbn_sep_mul_split h1

private theorem sbn_mul_acc_rejoin_wa {acc wSlot aSlot tmp0 tmp1 : BitVec 64}
    {accXs wXs aXs t0Xs' t1Xs : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hwLen : 2 ≤ wXs.length) (haLen : 2 ≤ aXs.length)
    (hm1 : (array64 (wSlot + (2 : BitVec 64) * (8 : BitVec 64)) (wXs.drop 2) ⋆
      array64 (aSlot + (2 : BitVec 64) * (8 : BitVec 64)) (aXs.drop 2) ⋆
      array64 tmp0 t0Xs' ⋆
      (array64 wSlot (wXs.take 2) ⋆ array64 aSlot (aXs.take 2) ⋆ array64 acc accXs ⋆
        array64 tmp1 t1Xs ⋆ R)) m1) :
    (array64 acc accXs ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
      array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R) m1 := by
  rw [show (2 : BitVec 64) * (8 : BitVec 64) = 16#64 from rfl] at hm1
  have h1 := sbn_sep_mul_rejoin_prep hm1
  rw [← sbnSlot_split2 wSlot wXs hwLen, ← sbnSlot_split2 aSlot aXs haLen] at h1
  exact sbn_sep_mul_rejoin_done h1

private theorem accBn_split_side (isPos : Bool) (acc pLen0 nLen0 : BitVec 64)
    (pBody0 nBody0 tail0 : List (BitVec 64)) (cap : Nat) (F : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 acc pLen0 ⋆ array64 (acc + 8#64) pBody0 ⋆
      cell64 (acc + BitVec.ofNat 64 (8 * (cap + 1))) nLen0 ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap + 2))) nBody0 ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) tail0 ⋆ F) m) :
    let sideIdx := if isPos then 0 else cap + 1
    let otherIdx := if isPos then cap + 1 else 0
    (cell64 (acc + BitVec.ofNat 64 (8 * sideIdx)) (if isPos then pLen0 else nLen0) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (sideIdx + 1))) (if isPos then pBody0 else nBody0) ⋆
      cell64 (acc + BitVec.ofNat 64 (8 * otherIdx)) (if isPos then nLen0 else pLen0) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (otherIdx + 1))) (if isPos then nBody0 else pBody0) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) tail0 ⋆ F) m := by
  cases isPos
  · simp only [Bool.false_eq_true, ↓reduceIte, show (0 : Nat) + 1 = 1 by rfl,
      show 8 * 0 = 0 from rfl, BitVec.add_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl, show cap + 1 + 1 = cap + 2 by omega]
    exact sbn_sep_acc_side_sw hm
  · simp only [↓reduceIte, show (0 : Nat) + 1 = 1 by rfl, show 8 * 0 = 0 from rfl, BitVec.add_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl, show cap + 1 + 1 = cap + 2 by omega]
    exact hm

private theorem accBn_rejoin_side_upd (isPos : Bool) (acc pLen0 nLen0 newLen : BitVec 64)
    (pBody0 nBody0 body' tail0 : List (BitVec 64)) (cap : Nat) (F : Mem 64 → Prop) (m : Mem 64)
    (hpB : pBody0.length = cap) (hnB : nBody0.length = cap) (hb' : body'.length = cap)
    (hm : (cell64 (acc + BitVec.ofNat 64 (8 * (if isPos then 0 else cap + 1))) newLen ⋆
      array64 (acc + BitVec.ofNat 64 (8 * ((if isPos then 0 else cap + 1) + 1))) body' ⋆
      cell64 (acc + BitVec.ofNat 64 (8 * (if isPos then cap + 1 else 0)))
        (if isPos then nLen0 else pLen0) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * ((if isPos then cap + 1 else 0) + 1)))
        (if isPos then nBody0 else pBody0) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) tail0 ⋆ F) m) :
    (array64 acc (if isPos then newLen :: body' ++ nLen0 :: nBody0 ++ tail0
      else pLen0 :: pBody0 ++ newLen :: body' ++ tail0) ⋆ F) m := by
  cases isPos
  · simp only [Bool.false_eq_true, ↓reduceIte, show (0 : Nat) + 1 = 1 by rfl,
      show 8 * 0 = 0 from rfl, BitVec.add_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl, show cap + 1 + 1 = cap + 2 by omega] at hm ⊢
    have h1 := sbn_sep_acc_pack5_sw hm
    rw [accBn_join acc pLen0 newLen pBody0 body' tail0 cap hpB hb'] at h1; exact h1
  · simp only [↓reduceIte, show (0 : Nat) + 1 = 1 by rfl, show 8 * 0 = 0 from rfl,
      BitVec.add_zero, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
      show cap + 1 + 1 = cap + 2 by omega] at hm ⊢
    have h1 := sbn_sep_acc_pack5 hm
    rw [accBn_join acc newLen nLen0 body' nBody0 tail0 cap hb' hnB] at h1; exact h1

private theorem accBn_upd_wf_val (isPos : Bool) (pLen0 nLen0 newLen : BitVec 64)
    (pBody0 nBody0 src tail0 : List (BitVec 64)) (cap accLen : Nat)
    (hpB : pBody0.length = cap) (hnB : nBody0.length = cap)
    (hpLe : pLen0.toNat ≤ cap) (hnLe : nLen0.toNat ≤ cap)
    (hnewLen : newLen.toNat ≤ cap) (hsrc : newLen.toNat ≤ src.length)
    (htail : tail0.length = accLen - 2 * (cap + 1)) (haccBnd : 2 * (cap + 1) ≤ accLen) :
    let sideBody := if isPos then pBody0 else nBody0
    let body' := src.take newLen.toNat ++ sideBody.drop newLen.toNat
    let accXs' := if isPos then newLen :: body' ++ nLen0 :: nBody0 ++ tail0
      else pLen0 :: pBody0 ++ newLen :: body' ++ tail0
    body'.length = cap ∧ accXs'.length = accLen ∧ accBnWf accXs' 0 cap ∧
    accBnVal accXs' 0 cap =
      (if isPos then
        Int.ofNat (limbsVal (src.take newLen.toNat)) -
          Int.ofNat (limbsVal (nBody0.take nLen0.toNat))
      else
        Int.ofNat (limbsVal (pBody0.take pLen0.toNat)) -
          Int.ofNat (limbsVal (src.take newLen.toNat))) := by
  intro sideBody body' accXs'
  have hb' : body'.length = cap := by
    have hsb : sideBody.length = cap := by cases isPos <;> simp [sideBody, hpB, hnB]
    simp only [body', List.length_append, List.length_take_of_le hsrc, List.length_drop]; omega
  have hlen' : accXs'.length = accLen := by
    cases isPos <;> simp [accXs', hpB, hnB, hb', htail] <;> omega
  have htake : body'.take newLen.toNat = src.take newLen.toNat := by
    dsimp only [body']
    rw [List.take_append_of_le_length (by rw [List.length_take_of_le hsrc]; exact Nat.le_refl _),
      List.take_take, Nat.min_self]
  cases isPos
  · simp only [Bool.false_eq_true, ↓reduceIte, accXs'] at hlen' ⊢
    refine ⟨hb', hlen', accBnWf_of_parts pLen0 newLen pBody0 body' tail0 cap hpB hb' hpLe hnewLen,
      ?_⟩
    rw [accBnVal_of_parts pLen0 newLen pBody0 body' tail0 cap hpB hb' hpLe hnewLen, htake]
  · simp only [↓reduceIte, accXs'] at hlen' ⊢
    refine ⟨hb', hlen', accBnWf_of_parts newLen nLen0 body' nBody0 tail0 cap hb' hnB hnewLen hnLe,
      ?_⟩
    rw [accBnVal_of_parts newLen nLen0 body' nBody0 tail0 cap hb' hnB hnewLen hnLe, htake]

/-- WP soundness of `sbn_mul_acc(acc_slot, w_slot, a_slot, tmp0, tmp1, cap)`. -/
public theorem sbn_mul_acc_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec) :
    ∀ xs m Q X, sbnMulAccSpec xs m Q X → Func.wp Γ sbn_mul_acc_body xs m Q X := by
  rintro ⟨acc, wSlot, aSlot, tmp0, tmp1, cap, ⟨⟩⟩ m Q X
    ⟨accXs, wXs, aXs, t0Xs, t1Xs, maxLimbs, R, hmlPos, hmlLe, hcapEq,
      hAccWf, hWWf, hAWf, ht0Len, ht1Len, haccLt, hwLt, haLt, ht0Lt, ht1Lt, hm, hQ⟩
  have ⟨hwNeg01, hwLenLe, hwBlen, hwZ, _, hwDec⟩ := decodeSbnAt_eq_of_wf wXs maxLimbs hWWf
  have ⟨haNeg01, haLenLe, haBlen, haZ, _, haDec⟩ := decodeSbnAt_eq_of_wf aXs maxLimbs hAWf
  rcases hAccWf with ⟨hAccLen, hpnLe, hnnLe⟩
  let wneg := wXs.getD 0 0#64
  let wn := wXs.getD 1 0#64
  let aneg := aXs.getD 0 0#64
  let an := aXs.getD 1 0#64
  let wMag := limbsVal ((wXs.drop 2).take wn.toNat)
  let aMag := limbsVal ((aXs.drop 2).take an.toNat)
  have hwLenLe' : wn.toNat ≤ maxLimbs := hwLenLe
  have haLenLe' : an.toNat ≤ maxLimbs := haLenLe
  have hw0 : wXs[0]'(by omega) = wneg := by simp [wneg, List.getD_eq_getElem?_getD,
    show 0 < wXs.length by omega]
  have hw1 : wXs[8 / 8]'(by omega) = wn := by simp [wn, List.getD_eq_getElem?_getD,
    show 1 < wXs.length by omega]
  have ha0 : aXs[0]'(by omega) = aneg := by simp [aneg, List.getD_eq_getElem?_getD,
    show 0 < aXs.length by omega]
  have ha1 : aXs[8 / 8]'(by omega) = an := by simp [an, List.getD_eq_getElem?_getD,
    show 1 < aXs.length by omega]
  have hwNegBv : wneg = 0#64 ∨ wneg = 1#64 := bv01_of_toNat hwNeg01
  have haNegBv : aneg = 0#64 ∨ aneg = 1#64 := bv01_of_toNat haNeg01
  have hFail0 : ∀ (acc' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      acc'.length = accXs.length → t0'.length = t0Xs.length → t1'.length = t1Xs.length →
      (array64 acc acc' ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R) m' → Q (0#64, ()) m' :=
    fun a' t0' t1' m' hal ht0l ht1l hm' =>
      hQ 0#64 a' t0' t1' m' (Or.inl rfl) hal ht0l ht1l hm' (fun h => absurd h (by decide))
  unfold Func.wp sbn_mul_acc_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hwn0 : wn = 0#64 := by rw [← hw1]; assumption
        have hwv0 : decodeSbnAt wXs 0 = 0 := by
          rw [hwDec]; change (if wneg.toNat = 0 then Int.ofNat (limbsVal
            ((wXs.drop 2).take wn.toNat))
            else -Int.ofNat (limbsVal ((wXs.drop 2).take wn.toNat))) = 0
          rw [hwn0]; simp
        refine hQ 1#64 accXs t0Xs t1Xs m (Or.inr rfl) rfl rfl rfl hm (fun _ => ?_)
        rw [hwv0, Int.zero_mul, Int.add_zero]
        exact ⟨⟨hAccLen, hpnLe, hnnLe⟩, rfl⟩
    · tactic =>
        have han0 : an = 0#64 := by rw [← ha1]; assumption
        have hav0 : decodeSbnAt aXs 0 = 0 := by
          rw [haDec]; change (if aneg.toNat = 0 then Int.ofNat (limbsVal
            ((aXs.drop 2).take an.toNat))
            else -Int.ofNat (limbsVal ((aXs.drop 2).take an.toNat))) = 0
          rw [han0]; simp
        refine hQ 1#64 accXs t0Xs t1Xs m (Or.inr rfl) rfl rfl rfl hm (fun _ => ?_)
        rw [hav0, Int.mul_zero, Int.add_zero]
        exact ⟨⟨hAccLen, hpnLe, hnnLe⟩, rfl⟩
    · tactic =>
        have hwaLe : wn.toNat + an.toNat ≤ cap.toNat := by omega
        have hmMul := sbn_mul_acc_split_wa (by omega) (by omega) hm
        apply wp_call_of_spec; apply hMul
        dsimp only [bnMulSpec, vals, Tup.map]; simp only [arg_val_var]
        refine ⟨wXs.drop 2, aXs.drop 2, t0Xs, array64 wSlot (wXs.take 2) ⋆ array64 aSlot
            (aXs.take 2) ⋆ array64 acc accXs ⋆ array64 tmp1 t1Xs ⋆ R,
          by simp [hw1]; omega, by simp [ha1]; omega, by simp [hw1, ha1]; omega,
          by simp [hw1, ha1]; omega, hmMul, ?_⟩
        intro t0Xs' m1 ht0'Len hpnLeT0 hprodVal hm1
        have hm1Re := sbn_mul_acc_rejoin_wa (by omega) (by omega) hm1
        clear hm1; let pn := limbLenNat (wMag * aMag)
        have hpnEq : limbLenNat (limbsVal ((wXs.drop 2).take (wXs[8 / 8]'(by omega)).toNat) *
            limbsVal ((aXs.drop 2).take (aXs[8 / 8]'(by omega)).toNat)) = pn := by
          simp [pn, hw1, ha1, wMag, aMag]
        have hpnLeCap : pn ≤ cap.toNat := by
          have h1 : wMag < 2 ^ (64 * wn.toNat) := by
            simpa [List.length_take_of_le (show wn.toNat ≤ (wXs.drop 2).length by
              simp; omega)] using limbsVal_lt_pow ((wXs.drop 2).take wn.toNat)
          have h2 : aMag < 2 ^ (64 * an.toNat) := by
            simpa [List.length_take_of_le (show an.toNat ≤ (aXs.drop 2).length by
              simp; omega)] using limbsVal_lt_pow ((aXs.drop 2).take an.toNat)
          exact Nat.le_trans (limbLenNat_le_of_lt_pow_lia (by
            rw [Nat.mul_add, Nat.pow_add]; exact Nat.mul_lt_mul'' h1 h2)) hwaLe
        have hpnNat : (BitVec.ofNat 64 pn).toNat = pn := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hpnEq] at hpnLeT0 hprodVal ⊢
        sym =>
          fsteps_nogrp
          · tactic =>
              have hpn0 : pn = 0 := by
                have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 pn = 0#64)
                simpa [hpnNat] using this
              have hmul0 : wMag * aMag = 0 := by
                cases h : wMag * aMag with
                | zero => rfl
                | succ k =>
                  have := limbLenNat_pos_iff.mpr (Nat.zero_lt_succ k)
                  have hpn0' : limbLenNat (k + 1) = 0 := by simpa [pn, h] using hpn0
                  exact absurd hpn0' (Nat.ne_of_gt this)
              have hprodInt : decodeSbnAt wXs 0 * decodeSbnAt aXs 0 = 0 := by
                rw [hwDec, haDec]
                change (if wneg.toNat = 0 then Int.ofNat wMag else -Int.ofNat wMag) *
                  (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) = 0
                have hzm : Int.ofNat wMag * Int.ofNat aMag = 0 := by
                  change Int.ofNat (wMag * aMag) = 0; rw [hmul0]; rfl
                rcases hwNegBv with h | h <;> rcases haNegBv with h' | h' <;>
                  simp only [h, h', show (0#64 : BitVec 64).toNat = 0 from rfl,
                    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte,
                    Int.neg_mul, Int.mul_neg, hzm, Int.neg_zero]
              refine hQ 1#64 accXs t0Xs' t1Xs m1 (Or.inr rfl) rfl ht0'Len rfl hm1Re (fun _ =>
                ⟨⟨hAccLen, hpnLe, hnnLe⟩, by rw [hprodInt, Int.add_zero]⟩)
          · tactic =>
              -- `pn ≠ 0`: dispatch on `is_neg = wneg ^ aneg` into pos (`dst_off = 0`) or neg
              -- (`dst_off = cap + 1`)
              let pLen0 := accXs[0]'(by omega)
              let pBody0 := (accXs.drop 1).take cap.toNat
              let nLen0 := accXs[cap.toNat + 1]'(by omega)
              let nBody0 := (accXs.drop (cap.toNat + 2)).take cap.toNat
              let tail0 := accXs.drop (2 * (cap.toNat + 1))
              have hpBLen : pBody0.length = cap.toNat := by simp [pBody0]; omega
              have hnBLen : nBody0.length = cap.toNat := by simp [nBody0]; omega
              have hpLenEq : pLen0 = accXs.getD 0 0#64 := by
                simp [pLen0, List.getD_eq_getElem?_getD, show 0 < accXs.length by omega]
              have hnLenEq : nLen0 = accXs.getD (cap.toNat + 1) 0#64 := by
                simp [nLen0, List.getD_eq_getElem?_getD, show cap.toNat + 1 < accXs.length by omega]
              have hAccVal0 : accBnVal accXs 0 cap.toNat =
                  Int.ofNat (limbsVal (pBody0.take pLen0.toNat)) -
                    Int.ofNat (limbsVal (nBody0.take nLen0.toNat)) := by
                unfold accBnVal
                have hpLe : pLen0.toNat ≤ cap.toNat := by rw [hpLenEq]; exact hpnLe
                have hnLe : nLen0.toNat ≤ cap.toNat := by
                  rw [hnLenEq]; simpa only [Nat.zero_add] using hnnLe
                dsimp only [pBody0, nBody0]
                simp only [Nat.zero_add]
                rw [← hpLenEq, ← hnLenEq, List.take_take, List.take_take,
                  Nat.min_eq_left hpLe, Nat.min_eq_left hnLe]
              refine wp_join_tup _ _ (fun ⟨doff, ()⟩ m2 => m2 = m1 ∧
                doff = if (wneg ^^^ aneg) = 0#64 then 0#64 else cap + 1#64) ?_ ?_
              · rintro ⟨doff, ⟨⟩⟩ m2 ⟨hm2, hdoff⟩
                subst hm2
                let isPos := decide ((wneg ^^^ aneg) = 0#64)
                let sideIdx := if isPos then 0 else cap.toNat + 1
                let otherIdx := if isPos then cap.toNat + 1 else 0
                let sideLen := if isPos then pLen0 else nLen0
                let otherLen := if isPos then nLen0 else pLen0
                let sideBody := if isPos then pBody0 else nBody0
                let otherBody := if isPos then nBody0 else pBody0
                have ⟨hdoffIdx, hcellPtr, hbodyPtr⟩ : (doff * 8#64).toNat / 8 = sideIdx ∧
                    acc + doff * (8 : BitVec 64) = acc + BitVec.ofNat 64 (8 * sideIdx) ∧
                    acc + doff * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) =
                      acc + BitVec.ofNat 64 (8 * (sideIdx + 1)) := by
                  by_cases hsign : wneg ^^^ aneg = 0#64
                  · simp [isPos, sideIdx, hdoff, hsign]
                  · simp only [isPos, sideIdx, hdoff, hsign, decide_false, Bool.false_eq_true,
                      ↓reduceIte]
                    have hc1 : (cap + 1).toNat = cap.toNat + 1 := bv64_add1_toNat cap (by omega)
                    have hc1' : (cap + 1#64).toNat = cap.toNat + 1 := hc1
                    refine ⟨bv64_add_k_mul8_div8 cap 1 (by omega),
                      addr_mul8 acc (cap + 1) (cap.toNat + 1) hc1, ?_⟩
                    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_add, BitVec.toNat_mul, hc1',
                      show (8 : BitVec 64).toNat = 8 from rfl,
                      show ((1 : BitVec 64) * (8 : BitVec 64)).toNat = 8 from rfl,
                      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                have hprodSide : decodeSbnAt wXs 0 * decodeSbnAt aXs 0 =
                    if isPos then Int.ofNat (wMag * aMag) else -Int.ofNat (wMag * aMag) := by
                  rw [hwDec, haDec]
                  change (if wneg.toNat = 0 then Int.ofNat wMag else -Int.ofNat wMag) *
                    (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) = _
                  rcases hwNegBv with hwv | hwv <;> rcases haNegBv with hav | hav <;>
                    simp [isPos, hwv, hav, show (0#64 : BitVec 64).toNat = 0 from rfl,
                      show (1#64 : BitVec 64).toNat = 1 from rfl, Int.mul_neg, Int.neg_mul,
                      Int.neg_neg, show (0#64 ^^^ 0#64 : BitVec 64) = 0#64 from rfl,
                      show (0#64 ^^^ 1#64 : BitVec 64) = 1#64 from rfl,
                      show (1#64 ^^^ 0#64 : BitVec 64) = 1#64 from rfl,
                      show (1#64 ^^^ 1#64 : BitVec 64) = 0#64 from rfl] <;> rfl
                have hsideBLen : sideBody.length = cap.toNat := by
                  cases hps : isPos <;> simp [hps, sideBody, hpBLen, hnBLen]
                have hp0Le : pLen0.toNat ≤ cap.toNat := by rw [hpLenEq]; exact hpnLe
                have hn0Le : nLen0.toNat ≤ cap.toNat := by
                  rw [hnLenEq]; simpa only [Nat.zero_add] using hnnLe
                have hsideLe : sideLen.toNat ≤ cap.toNat := by
                  cases hps : isPos <;> simp [hps, sideLen, hp0Le, hn0Le]
                have hSideBnd : sideIdx < accXs.length := by
                  cases hps : isPos <;> simp [hps, sideIdx] <;> omega
                have hSideCell : accXs[(doff * 8#64).toNat / 8]'(by
                    rw [hdoffIdx]; exact hSideBnd) = sideLen := by
                  rw [← getElem!_pos accXs _ (by rw [hdoffIdx]; exact hSideBnd), hdoffIdx]
                  cases hps : isPos <;> simp only [hps, Bool.false_eq_true, ↓reduceIte,
                    sideIdx, sideLen]
                  · exact getElem!_pos accXs (cap.toNat + 1) (by omega)
                  · exact getElem!_pos accXs 0 (by omega)
                let Fother := cell64 (acc + BitVec.ofNat 64 (8 * sideIdx)) sideLen ⋆
                  cell64 (acc + BitVec.ofNat 64 (8 * otherIdx)) otherLen ⋆
                  array64 (acc + BitVec.ofNat 64 (8 * (otherIdx + 1))) otherBody ⋆
                  array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail0
                sym =>
                  fsteps
                  · tactic =>
                      have hAccSplit0 : (cell64 acc pLen0 ⋆ array64 (acc + 8#64) pBody0 ⋆
                          cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen0 ⋆
                          array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody0 ⋆
                          array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail0 ⋆
                          (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆
                            array64 tmp1 t1Xs ⋆ R)) m2 := by
                        rw [accBn_split acc accXs cap.toNat (by omega)] at hm1Re
                        exact sbn_sep_acc_unpack_wa hm1Re
                      have hAccSplit := accBn_split_side isPos acc pLen0 nLen0 pBody0 nBody0
                        tail0 cap.toNat (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
                          array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R) m2 hAccSplit0
                      dsimp only at hAccSplit; clear hm1Re
                      apply wp_call_of_spec; apply hAdd
                      dsimp only [bnAddSpec, vals, Tup.map, Prod.fst]; simp only [arg_val_var]
                      rw [hbodyPtr, hSideCell]
                      refine ⟨sideBody, t0Xs', t1Xs, Fother ⋆
                          array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ R,
                        by rw [hsideBLen]; exact hsideLe, by rw [hpnNat, ht0'Len]; exact hpnLeT0,
                        by omega, by rw [hpnNat]; omega,
                        by dsimp only [Fother, otherIdx, otherLen, otherBody]
                           exact sbn_sep_acc_add_call hAccSplit, ?_⟩
                      intro t1Xs' m2 ht1'Len hrnLeT1 hsumS hm2
                      let sSum := limbsVal (sideBody.take sideLen.toNat) + wMag * aMag
                      have hsSumEq : limbsVal (sideBody.take sideLen.toNat) +
                          limbsVal (t0Xs'.take (BitVec.ofNat 64 pn).toNat) = sSum := by
                        rw [hpnNat, show limbsVal (t0Xs'.take pn) = wMag * aMag by
                          simpa [hw1, ha1, wMag, aMag] using hprodVal]
                      rw [hsSumEq] at hrnLeT1 hsumS ⊢
                      have hm2Re : (array64 acc accXs ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
                          array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs' ⋆ R) m2 := by
                        have h1 : ((cell64 acc pLen0 ⋆ array64 (acc + 8#64) pBody0 ⋆
                            cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen0 ⋆
                            array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody0 ⋆
                            array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail0) ⋆
                            (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆
                              array64 tmp1 t1Xs' ⋆ R)) m2 := by
                          cases hps : isPos <;>
                            simp only [hps, Bool.false_eq_true, ↓reduceIte, sideIdx, sideLen,
                              sideBody, Fother, otherIdx, otherLen, otherBody,
                              show (0 : Nat) + 1 = 1 by rfl, show 8 * 0 = 0 from rfl,
                              BitVec.add_zero, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
                              show cap.toNat + 1 + 1 = cap.toNat + 2 by omega] at hm2 ⊢
                          · exact sbn_sep_acc_add_ret_neg hm2
                          · exact sbn_sep_acc_add_ret_pos hm2
                        rw [← accBn_split acc accXs cap.toNat (by omega)] at h1
                        exact sbn_sep_pair_flat5 h1
                      sym =>
                        fsteps_nogrp
                        · tactic => exact hFail0 accXs t0Xs' t1Xs' m2 rfl ht0'Len ht1'Len hm2Re
                        · tactic =>
                            have hrnLt64 : limbLenNat sSum < 2 ^ 64 := by omega
                            have hrnLeCap : limbLenNat sSum ≤ cap.toNat := by
                              have h : ¬ cap.toNat < (BitVec.ofNat 64 (limbLenNat sSum)).toNat := by
                                assumption
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnLt64] at h; omega
                            have hrnNat : (BitVec.ofNat 64 (limbLenNat sSum)).toNat =
                                limbLenNat sSum := by
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnLt64]
                            have hCopySp : (array64 (acc + BitVec.ofNat 64 (8 * (sideIdx + 1)))
                                sideBody ⋆ array64 tmp1 t1Xs' ⋆
                                (Fother ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
                                  array64 tmp0 t0Xs' ⋆ R)) m2 := by
                              clear hm2Re
                              exact sbn_sep_acc_copy_prep hm2
                            apply wp_call_of_spec; apply hCopy
                            dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
                            rw [hbodyPtr]
                            refine ⟨sideBody, t1Xs', Fother ⋆ array64 wSlot wXs ⋆
                                array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆ R,
                              by rw [hsideBLen, hrnNat]; exact hrnLeCap,
                              by rw [hrnNat, ht1'Len]; exact hrnLeT1, hCopySp, ?_⟩
                            intro m3 hm3
                            clear hm2 hm2Re; dsimp only [Fother] at hm3; rw [← hcellPtr] at hm3
                            sym =>
                              fsteps
                              · tactic =>
                                  rename_i m4 pk pkEq hpk hm4
                                  let newLen := BitVec.ofNat 64 (limbLenNat sSum)
                                  let body' := t1Xs'.take newLen.toNat ++
                                    sideBody.drop newLen.toNat
                                  let accXs' := if isPos then
                                    newLen :: body' ++ nLen0 :: nBody0 ++ tail0
                                    else pLen0 :: pBody0 ++ newLen :: body' ++ tail0
                                  have ⟨hb'Len, haccLen', hwf', hval'⟩ := accBn_upd_wf_val isPos
                                    pLen0 nLen0 newLen pBody0 nBody0 t1Xs' tail0 cap.toNat
                                    accXs.length hpBLen hnBLen hp0Le hn0Le
                                    (by dsimp only [newLen]; rw [hrnNat]; exact hrnLeCap)
                                    (by dsimp only [newLen]; rw [hrnNat, ht1'Len]; exact hrnLeT1)
                                    (by simp [tail0, List.length_drop]) (by omega)
                                  have hm4Re : (array64 acc accXs' ⋆ array64 wSlot wXs ⋆
                                      array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆
                                      array64 tmp1 t1Xs' ⋆ R) m4 := by
                                    rw [hcellPtr, pkEq] at hm4
                                    dsimp only [Fother, otherIdx, otherLen, otherBody] at hm4
                                    have hF := sbn_sep_acc_rejoin_copy hm4
                                    have hR := accBn_rejoin_side_upd isPos acc pLen0 nLen0 newLen
                                      pBody0 nBody0 body' tail0 cap.toNat
                                      (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
                                        array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs' ⋆ R) m4
                                      hpBLen hnBLen hb'Len hF
                                    exact sbn_sep_pair_flat5 hR
                                  refine hQ 1#64 accXs' t0Xs' t1Xs' m4 (Or.inr rfl) haccLen'
                                    ht0'Len ht1'Len hm4Re (fun _ => ⟨hwf', ?_⟩)
                                  rw [hval', hAccVal0, hprodSide]
                                  have hsum' : limbsVal (t1Xs'.take newLen.toNat) = sSum := by
                                    dsimp only [newLen]; rw [hrnNat, hsumS]
                                  rw [hsum']; dsimp only [sSum, sideBody, sideLen]
                                  cases hps : isPos <;>
                                    simp only [hps, Bool.false_eq_true, ↓reduceIte,
                                      Int.ofNat_eq_natCast] at * <;> omega
              · intro Jd hJd
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have h0 : wneg ^^^ aneg = 0#64 := by rw [← hw0, ← ha0]; assumption
                      exact hJd (0#64, ()) m1 ⟨rfl, by simp [h0]⟩
                  · tactic =>
                      have hne : wneg ^^^ aneg ≠ 0#64 := by rw [← hw0, ← ha0]; assumption
                      exact hJd (cap + 1#64, ()) m1 ⟨rfl, by simp [hne]⟩

private theorem sbn_finish_mod_acc_val0 (accXs : List (BitVec 64)) (cap : BitVec 64)
    (hAccLen : 0 + 2 * (cap.toNat + 1) ≤ accXs.length)
    (hpLenLe : (accXs[0]'(by omega)).toNat ≤ cap.toNat)
    (hnLenLe : (accXs[cap.toNat + 1]'(by omega)).toNat ≤ cap.toNat) :
    accBnVal accXs 0 cap.toNat =
      Int.ofNat (limbsVal (((accXs.drop 1).take cap.toNat).take (accXs[0]'(by omega)).toNat)) -
      Int.ofNat (limbsVal (((accXs.drop (cap.toNat + 2)).take cap.toNat).take
        (accXs[cap.toNat + 1]'(by omega)).toNat)) := by
  unfold accBnVal
  have h0 : accXs.getD 0 0#64 = accXs[0]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show 0 < accXs.length by omega]
  have h1 : accXs.getD (0 + cap.toNat + 1) 0#64 = accXs[cap.toNat + 1]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show cap.toNat + 1 < accXs.length by omega]
  rw [h0, h1]
  simp only [Nat.zero_add, List.take_take, Nat.min_eq_left hpLenLe, Nat.min_eq_left hnLenLe]

private theorem sbn_acc_rejoin_frame {acc cap : BitVec 64} {accXs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} (hAccLen : 0 + 2 * (cap.toNat + 1) ≤ accXs.length)
    (hm : (array64 (acc + 8#64) ((accXs.drop 1).take cap.toNat) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)))
        ((accXs.drop (cap.toNat + 2)).take cap.toNat) ⋆
      (cell64 acc (accXs[0]'(by omega)) ⋆
        cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) (accXs[cap.toNat + 1]'(by omega)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1))))
          (accXs.drop (2 * (cap.toNat + 1))) ⋆ F)) m) :
    (array64 acc accXs ⋆ F) m := by
  have h1 := sbn_sep_acc_rejoin_frame hm
  rw [← accBn_split acc accXs cap.toNat (by omega)] at h1; exact h1

private theorem sbn_acc_split_frame {acc cap : BitVec 64} {accXs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} (hAccLen : 0 + 2 * (cap.toNat + 1) ≤ accXs.length)
    (hm : (array64 acc accXs ⋆ F) m) :
    (array64 (acc + (1 : BitVec 64) * (8 : BitVec 64)) ((accXs.drop 1).take cap.toNat) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)))
        ((accXs.drop (cap.toNat + 2)).take cap.toNat) ⋆
      (cell64 acc (accXs[0]'(by omega)) ⋆
        cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) (accXs[cap.toNat + 1]'(by omega)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1))))
          (accXs.drop (2 * (cap.toNat + 1))) ⋆ F)) m := by
  rw [accBn_split acc accXs cap.toNat (by omega)] at hm
  rw [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl]
  exact sbn_sep_acc_split_frame hm

private theorem sbn_finish_write_nz_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {out tmp0 : BitVec 64} {oXs t0Xs' : List (BitVec 64)} {F : Mem 64 → Prop} {m1 : Mem 64}
    {maxLimbs : BitVec 64} (signBv : BitVec 64) (diffVal : Nat)
    (hmlLe : maxLimbs.toNat ≤ 64) (hosLen : maxLimbs.toNat + 2 ≤ oXs.length)
    (ht0Len' : limbLenNat diffVal ≤ t0Xs'.length)
    (hdiffVal : limbsVal (t0Xs'.take (limbLenNat diffVal)) = diffVal)
    (hs01 : signBv = 0#64 ∨ signBv = 1#64) (hdiffPos : 0 < diffVal)
    (hm1 : (array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ F) m1)
    (hFail : Q (0#64, ()) m1)
    (hOk : ∀ (oXs' : List (BitVec 64)) (m4 : Mem 64), oXs'.length = oXs.length →
      (array64 out oXs' ⋆ array64 tmp0 t0Xs' ⋆ F) m4 →
      sbnSlotWf oXs' 0 maxLimbs.toNat →
      decodeSbnAt oXs' 0 =
        (if signBv = 0#64 then Int.ofNat diffVal else -Int.ofNat diffVal) →
      Q (1#64, ()) m4) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args :=
        (Arg.var (BitVec.ofNat 64 (limbLenNat diffVal)), Arg.var maxLimbs, ()) } fun pgt =>
      Expr.jnz (Arg.var pgt.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 8, ()) }
          fun o0a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var out, Arg.var o0a.fst, ()) } fun o0 =>
      Expr.store (t := i64) (Arg.imm (t := i64) signBv) (Arg.var o0.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1, Arg.imm 8, ()) }
          fun o1a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var out, Arg.var o1a.fst, ()) } fun o1 =>
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 (limbLenNat diffVal))) (Arg.var o1.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.imm 8, ()) }
          fun o2a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var out, Arg.var o2a.fst, ()) } fun o2 =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (Arg.var o2.fst, Arg.var tmp0, Arg.var (BitVec.ofNat 64 (limbLenNat diffVal)), ())
        fun _ => Expr.ret (Arg.imm (t := i64) 1, ()))))) m1 := by
  have hrnLt64 : limbLenNat diffVal < 2 ^ 64 := by
    have htLt : t0Xs'.length ≤ 2 ^ 61 := sbn_array64_len2 hm1
    omega
  have hrnPos : 0 < limbLenNat diffVal := limbLenNat_pos_iff.mpr hdiffPos
  sym =>
    fsteps_nogrp
    · tactic => exact hFail
    · tactic =>
        have hrnLe : limbLenNat diffVal ≤ maxLimbs.toNat := by
          have h : ¬ maxLimbs.toNat < (BitVec.ofNat 64 (limbLenNat diffVal)).toNat := by assumption
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnLt64] at h; omega
        have hrnNat : (BitVec.ofNat 64 (limbLenNat diffVal)).toNat = limbLenNat diffVal := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnLt64]
        rename_i m2 o1 o1Eq ho1 hm2 m3 o2 o2Eq ho2 hm3
        have ho2Split : o2 = signBv :: BitVec.ofNat 64 (limbLenNat diffVal) :: oXs.drop 2 := by
          rw [o2Eq, o1Eq]; exact list_set01_eq oXs signBv _ (by omega)
        have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
        have hm3Split : (array64 (out + (2 : BitVec 64) * (8 : BitVec 64)) (oXs.drop 2) ⋆
            array64 tmp0 t0Xs' ⋆ (array64 out [signBv,
              BitVec.ofNat 64 (limbLenNat diffVal)] ⋆ F)) m3 := by
          rw [ho2Split] at hm3
          have h1 : (array64 out (signBv :: BitVec.ofNat 64 (limbLenNat diffVal) :: oXs.drop 2) ⋆
              (array64 tmp0 t0Xs' ⋆ F)) m3 := hm3
          rw [← sbnSlot_join2 out signBv _ (oXs.drop 2)] at h1; rw [h16]
          exact sbn_sep_slot_split1 h1
        apply wp_call_of_spec; apply hCopy
        dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
        refine ⟨oXs.drop 2, t0Xs',
          array64 out [signBv, BitVec.ofNat 64 (limbLenNat diffVal)] ⋆ F,
          by simp; omega, by rw [hrnNat]; exact ht0Len', hm3Split, ?_⟩
        intro m4 hm4
        let body' := t0Xs'.take (limbLenNat diffVal) ++ (oXs.drop 2).drop (limbLenNat diffVal)
        let oXs' := signBv :: BitVec.ofNat 64 (limbLenNat diffVal) :: body'
        have hm4Re : (array64 out oXs' ⋆ array64 tmp0 t0Xs' ⋆ F) m4 := by
          rw [h16, hrnNat] at hm4
          have h1 := sbn_sep_slot_rejoin_copy hm4
          rw [sbnSlot_join2 out signBv _ body'] at h1; exact sep_assoc_l3 h1
        have ⟨hwf, hdec⟩ := sbnSlotWf_of_trimmed_copy signBv t0Xs' (oXs.drop 2) maxLimbs.toNat
          (limbLenNat diffVal) hmlLe hrnLe ht0Len' (by simp; omega) hs01 (fun _ => by omega)
          (by rw [hdiffVal])
        exact hOk oXs' m4 (by simp [oXs', body']; omega) hm4Re hwf (by rw [hdec, hdiffVal])

/-- WP soundness of `sbn_finish(acc_slot, out_slot, tmp0, cap, max_limbs)`. -/
public theorem sbn_finish_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) :
    ∀ xs m Q X, sbnFinishSpec xs m Q X → Func.wp Γ sbn_finish_body xs m Q X := by
  rintro ⟨acc, out, tmp0, cap, maxLimbs, ⟨⟩⟩ m Q X
    ⟨accXs, oXs, t0Xs, R, hmlPos, hmlLe, hcapEq, hAccWf, hosLen, ht0Len,
      haccLt, hoLt, ht0Lt, hm, hQ⟩
  rcases hAccWf with ⟨hAccLen, hpnLe, hnnLe⟩
  let pLen := accXs[0]'(by omega); let pBody := (accXs.drop 1).take cap.toNat
  let nLen := accXs[cap.toNat + 1]'(by omega)
  let nBody := (accXs.drop (cap.toNat + 2)).take cap.toNat
  let tail := accXs.drop (2 * (cap.toNat + 1))
  let pVal := limbsVal (pBody.take pLen.toNat); let nVal := limbsVal (nBody.take nLen.toNat)
  have hpBLen : pBody.length = cap.toNat := by simp [pBody]; omega
  have hnBLen : nBody.length = cap.toNat := by simp [nBody]; omega
  have hpLenLe : pLen.toNat ≤ cap.toNat := by
    simpa [pLen, List.getD_eq_getElem?_getD, show 0 < accXs.length by omega] using hpnLe
  have hnLenLe : nLen.toNat ≤ cap.toNat := by
    simpa [nLen, List.getD_eq_getElem?_getD, show cap.toNat + 1 < accXs.length by omega] using hnnLe
  have hAccVal0 : accBnVal accXs 0 cap.toNat = Int.ofNat pVal - Int.ofNat nVal :=
    sbn_finish_mod_acc_val0 accXs cap hAccLen hpLenLe hnLenLe
  have haddrN2 : acc + (cap + (1 : BitVec 64)) * (8 : BitVec 64) + (1 : BitVec 64) *
      (8 : BitVec 64) = acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)) := by
    have hc1 : (cap + 1).toNat = cap.toNat + 1 := bv64_add1_toNat cap (by omega)
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, hc1, show (8 : BitVec 64).toNat = 8 from rfl,
      show ((1 : BitVec 64) * (8 : BitVec 64)).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hnIdx : ((cap + 1#64) * 8#64).toNat / 8 = cap.toNat + 1 :=
    bv64_add_k_mul8_div8 cap 1 (by omega)
  have hFail0 : ∀ (o' t0' : List (BitVec 64)) (m' : Mem 64),
      o'.length = oXs.length → t0'.length = t0Xs.length →
      (array64 acc accXs ⋆ array64 out o' ⋆ array64 tmp0 t0' ⋆ R) m' → Q (0#64, ()) m' :=
    fun o' t0' m' hol ht0l hm' =>
      hQ 0#64 o' t0' m' (Or.inl rfl) hol ht0l hm' (fun h => absurd h (by decide))
  unfold Func.wp sbn_finish_body
  sym =>
    fsteps
    · tactic =>
        have hAccSplit := sbn_acc_split_frame hAccLen (m := m)
          (F := array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ R) (sbn_sep_fin_to_pair hm)
        apply wp_call_of_spec; apply hCmp
        dsimp only [bnCmpSpec, vals, Tup.map]; simp only [arg_val_var]
        rw [haddrN2]
        have hp0 : accXs[0 / 8]'(by omega) = pLen := rfl
        have hnEq : accXs[((cap + 1#64) * 8#64).toNat / 8]'(by rw [hnIdx]; omega) = nLen := by
          simp only [hnIdx]; rfl
        rw [hp0, hnEq]
        refine ⟨pBody, nBody, cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat +
            1))) nLen ⋆ array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
            array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ R,
          by rw [hpBLen]; exact hpLenLe, by rw [hnBLen]; exact hnLenLe,
          by dsimp only [pLen, pBody, nLen, nBody, tail] at hAccSplit ⊢
             exact sbn_sep_acc_fin_cmp_pre hAccSplit,
          ?_⟩
        clear hm
        sym =>
          fsteps_nogrp
          · tactic =>
              rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
              have heq : pVal = nVal := (cmpResult64_eq0_eq pVal nVal).mp (by assumption)
              have ho2Eq : o2 = (oXs.set 0 0#64).set 1 0#64 := by rw [o2Eq, o1Eq]
              have hm2Re := sbn_acc_rejoin_frame hAccLen (m := m2)
                (F := array64 out o2 ⋆ array64 tmp0 t0Xs ⋆ R)
                (sbn_sep_acc_fin_cmp0 hm2)
              have ⟨hwf, hdec⟩ := sbnSlotWf_zero_write oXs maxLimbs.toNat (by omega)
              refine hQ 1#64 o2 t0Xs m2 (Or.inr rfl) (by omega) rfl (sbn_sep_fin_from_pair hm2Re)
                (fun _ => ⟨by rw [ho2Eq]; exact hwf, by rw [ho2Eq, hdec, hAccVal0, heq]; omega⟩)
          · tactic =>
              have hgt : nVal < pVal := (cmpResult64_gt0_iff pVal nVal).mp (by assumption)
              apply wp_call_of_spec; apply hSub
              dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]
              rw [haddrN2]
              refine ⟨pBody, nBody, t0Xs, cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64
                  (8 * (cap.toNat + 1))) nLen ⋆ array64 (acc + BitVec.ofNat 64 (8 * (2 *
                  (cap.toNat + 1)))) tail ⋆ array64 out oXs ⋆ R,
                by rw [hpBLen]; exact hpLenLe, by rw [hnBLen]; exact hnLenLe, by omega,
                Nat.le_of_lt hgt, sbn_sep_acc_fin_sub hAccSplit, ?_⟩
              intro t0Xs' m1 ht0'Len htnLe hdiffVal hm1
              have hm1Re := sbn_acc_rejoin_frame hAccLen (m := m1)
                (F := array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ R)
                (by rw [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl] at hm1
                    exact sbn_sep_acc_fin_rejoin_sub hm1)
              have hm1Flat := sbn_sep_fin_from_pair hm1Re
              refine sbn_finish_write_nz_wp hCopy (F := array64 acc accXs ⋆ R) 0#64 (pVal - nVal)
                hmlLe (by omega) (by rw [ht0'Len]; exact htnLe) hdiffVal (Or.inl rfl) (by omega)
                (sbn_sep_acc_fin_out hm1Flat) (hFail0 oXs t0Xs' m1 rfl ht0'Len hm1Flat)
                fun oXs' m4 ho4L hm4 hwf hdec => hQ 1#64 oXs' t0Xs' m4 (Or.inr rfl) ho4L ht0'Len
                  (sbn_sep_acc_fin_in hm4) fun _ => ⟨hwf, by rw [hdec, hAccVal0]; simp; omega⟩
          · tactic =>
              have hlt : pVal < nVal := lt_of_cmp_not_eq0_not_gt0 (by assumption) (by assumption)
              apply wp_call_of_spec; apply hSub
              dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]
              rw [haddrN2]
              refine ⟨nBody, pBody, t0Xs, cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64
                  (8 * (cap.toNat + 1))) nLen ⋆ array64 (acc + BitVec.ofNat 64 (8 * (2 *
                  (cap.toNat + 1)))) tail ⋆ array64 out oXs ⋆ R,
                by rw [hnBLen]; exact hnLenLe, by rw [hpBLen]; exact hpLenLe, by omega,
                Nat.le_of_lt hlt, sbn_sep_acc_fin_sub_sw hAccSplit, ?_⟩
              intro t0Xs' m1 ht0'Len htnLe hdiffVal hm1
              have hm1Re := sbn_acc_rejoin_frame hAccLen (m := m1)
                (F := array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ R)
                (by rw [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl] at hm1
                    exact sbn_sep_acc_fin_rejoin_sub_sw hm1)
              have hm1Flat := sbn_sep_fin_from_pair hm1Re
              refine sbn_finish_write_nz_wp hCopy (F := array64 acc accXs ⋆ R) 1#64 (nVal - pVal)
                hmlLe (by omega) (by rw [ht0'Len]; exact htnLe) hdiffVal (Or.inr rfl) (by omega)
                (sbn_sep_acc_fin_out hm1Flat) (hFail0 oXs t0Xs' m1 rfl ht0'Len hm1Flat)
                fun oXs' m4 ho4L hm4 hwf hdec => hQ 1#64 oXs' t0Xs' m4 (Or.inr rfl) ho4L ht0'Len
                  (sbn_sep_acc_fin_in hm4) fun _ => ⟨hwf, by rw [hdec, hAccVal0]; simp; omega⟩

private theorem sbn_finish_mod_d_props (dXs : List (BitVec 64)) (maxLimbs : Nat)
    (hDWf : sbnSlotWf dXs 0 maxLimbs)
    (hdneg0 : dXs.getD 0 0#64 = 0#64) (hdnPos : 0 < (dXs.getD 1 0#64).toNat) :
    (dXs.drop 2)[(dXs.getD 1 0#64).toNat - 1]! ≠ 0#64 ∧
    0 < limbsVal ((dXs.drop 2).take (dXs.getD 1 0#64).toNat) ∧
    decodeSbnAt dXs 0 = Int.ofNat (limbsVal ((dXs.drop 2).take (dXs.getD 1 0#64).toNat)) := by
  have ⟨_, hdLenLe, hdBlen, _, hdNz, hdDec⟩ := decodeSbnAt_eq_of_wf dXs maxLimbs hDWf
  let dn := dXs.getD 1 0#64
  have hdLenLe' : dn.toNat ≤ maxLimbs := hdLenLe
  have hdnPos' : 0 < dn.toNat := hdnPos
  have hdMsbNz : (dXs.drop 2)[dn.toNat - 1]! ≠ 0#64 := by
    have hnz := hdNz hdnPos
    have hltD : 2 + dn.toNat - 1 < dXs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltD, Option.getD_some] at hnz
    have hlt2 : dn.toNat - 1 < (dXs.drop 2).length := by simp; omega
    rw [getElem!_pos (dXs.drop 2) (dn.toNat - 1) hlt2, List.getElem_drop]
    simpa [show 2 + (dn.toNat - 1) = 2 + dn.toNat - 1 by omega] using hnz
  have hdValPos : 0 < limbsVal ((dXs.drop 2).take dn.toNat) := by
    have hne : (dXs.drop 2).take dn.toNat ≠ [] := by
      intro he; have := congrArg List.length he
      simp [List.length_take_of_le (show dn.toNat ≤ (dXs.drop 2).length by simp; omega)] at this
      omega
    have hlast : ((dXs.drop 2).take dn.toNat).getLast! ≠ 0#64 := by
      rw [list_getLast!_eq_getLast _ hne, List.getLast_eq_getElem hne]
      have hlt : dn.toNat ≤ (dXs.drop 2).length := by simp; omega
      simp only [List.length_take_of_le hlt, List.getElem_take]
      simpa [getElem!_pos (dXs.drop 2) (dn.toNat - 1) (by omega)] using hdMsbNz
    have hlen := limbLenNat_eq_length_of_trimmed hne hlast
    have hlt : dn.toNat ≤ (dXs.drop 2).length := by simp; omega
    rw [List.length_take_of_le hlt] at hlen
    exact limbLenNat_pos_iff.mp (by omega)
  have hdDecPos : decodeSbnAt dXs 0 = Int.ofNat (limbsVal ((dXs.drop 2).take dn.toNat)) := by
    rw [hdDec]
    have h0 : (dXs.getD 0 0#64).toNat = 0 := by rw [hdneg0]; rfl
    simp only [h0, ↓reduceIte, dn]
  exact ⟨hdMsbNz, hdValPos, hdDecPos⟩

private theorem sbn_finish_mod_out_wf (oBody' : List (BitVec 64)) (dn : BitVec 64)
    (maxLimbs : Nat) (hmlLe : maxLimbs ≤ 64) (hdnLe : dn.toNat ≤ maxLimbs)
    (hoBodyLen : maxLimbs ≤ oBody'.length) :
    let rlen := trimLenLoop oBody' dn.toNat
    sbnSlotWf (0#64 :: BitVec.ofNat 64 rlen :: oBody') 0 maxLimbs := by
  intro rlen
  have hrlenLe : rlen ≤ dn.toNat := trimLenLoop_le oBody' dn.toNat
  have hrlenNat : (BitVec.ofNat 64 rlen).toNat = rlen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by simp; omega, Or.inl rfl, by simp [hrlenNat]; omega, fun _ => rfl, fun hpos => ?_⟩
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, hrlenNat] at hpos ⊢
  have hnz : oBody'[rlen - 1]! ≠ 0#64 := trimLenLoop_nonzero oBody' dn.toNat hpos
  rw [show 2 + rlen - 1 = rlen - 1 + 2 by omega]
  simp only [List.getElem?_cons_succ]
  have hlt : rlen - 1 < oBody'.length := by omega
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [getElem!_pos oBody' (rlen - 1) hlt] at hnz
  exact hnz

private theorem sbn_finish_mod_rejoin4 {acc dSlot out tmp0 tmp1 : BitVec 64}
    {accXs dXs oXs t0Xs'' t1Xs' oBody' : List (BitVec 64)} {R : Mem 64 → Prop} {m4 : Mem 64}
    {fnVal : Nat} (hdLen : 2 ≤ dXs.length) (hoLen : 2 ≤ oXs.length)
    (hfnNat : (BitVec.ofNat 64 (limbLenNat fnVal)).toNat = limbLenNat fnVal)
    (hm4 : (array64 (out + (2 : BitVec 64) * (8 : BitVec 64))
        (t0Xs''.take (BitVec.ofNat 64 (limbLenNat fnVal)).toNat ++
          oBody'.drop (BitVec.ofNat 64 (limbLenNat fnVal)).toNat) ⋆
      array64 tmp0 t0Xs'' ⋆
      (array64 (dSlot + (2 : BitVec 64) * (8 : BitVec 64)) (dXs.drop 2) ⋆
        array64 dSlot (dXs.take 2) ⋆ array64 out (oXs.take 2) ⋆
        array64 tmp1 t1Xs' ⋆ array64 acc accXs ⋆ R)) m4) :
    let body2 := t0Xs''.take (limbLenNat fnVal) ++ oBody'.drop (limbLenNat fnVal)
    (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out (oXs.take 2 ++ body2) ⋆
      array64 tmp0 t0Xs'' ⋆ array64 tmp1 t1Xs' ⋆ R) m4 := by
  intro body2
  rw [show (2 : BitVec 64) * (8 : BitVec 64) = 16#64 from rfl, hfnNat] at hm4
  have h1 := sbn_sep_fin_div_rejoin4 hm4
  have hoApp : array64 out (oXs.take 2 ++ body2) =
      (array64 out (oXs.take 2) ⋆ array64 (out + 16#64) body2) := by
    rw [array64_append, List.length_take_of_le hoLen]
  rw [← sbnSlot_split2 dSlot dXs hdLen, ← hoApp] at h1
  exact sbn_sep_fin_mod_ret h1

private theorem sbn_finish_mod_set01_eq (oXs body2 : List (BitVec 64)) (v : BitVec 64)
    (h2 : 2 ≤ oXs.length) :
    ((oXs.take 2 ++ body2).set 0 0#64).set 1 v = 0#64 :: v :: body2 := by
  cases oXs with
  | nil => simp at h2
  | cons a r => cases r with | nil => simp at h2 | cons b t => rfl

private theorem sbn_finish_mod_fn_le_max (dXs : List (BitVec 64)) (dn : BitVec 64)
    (maxLimbs fnVal : Nat) (hdBlen : 2 + maxLimbs ≤ dXs.length) (hdLenLe : dn.toNat ≤ maxLimbs)
    (hle : fnVal ≤ limbsVal ((dXs.drop 2).take dn.toNat)) :
    limbLenNat fnVal ≤ maxLimbs := by
  have h2 : limbLenNat (limbsVal ((dXs.drop 2).take dn.toNat)) ≤ dn.toNat := by
    have := limbsVal_lt_pow ((dXs.drop 2).take dn.toNat)
    rw [List.length_take_of_le (show dn.toNat ≤ (dXs.drop 2).length by simp; omega)] at this
    exact limbLenNat_le_of_lt_pow_lia this
  exact Nat.le_trans (limbLenNat_mono hle) (Nat.le_trans h2 hdLenLe)

private theorem sbn_sub_diff_le_cap (body : List (BitVec 64)) (len cap other : Nat)
    (hbl : body.length = cap) (hle : len ≤ cap) :
    limbLenNat (limbsVal (body.take len) - other) ≤ cap := by
  have h2 := limbsVal_lt_pow (body.take len)
  rw [List.length_take_of_le (by rw [hbl]; exact hle)] at h2
  have h3 : 2 ^ (64 * len) ≤ 2 ^ (64 * cap) := Nat.pow_le_pow_right (by decide) (by omega)
  exact limbLenNat_le_of_lt_pow_lia (by omega)

private theorem sbn_finish_mod_sub_cont {acc dSlot out tmp0 tmp1 cap : BitVec 64}
    {accXs dXs oXs t0Xs t0Xs' t1Xs : List (BitVec 64)} {R : Mem 64 → Prop} (m1 : Mem 64)
    {Jsub : Cont [i64, i64]} (isNeg : Bool) {bigVal smallVal : Nat}
    (hAccLen : 0 + 2 * (cap.toNat + 1) ≤ accXs.length) (ht0'Len : t0Xs'.length = t0Xs.length)
    (hm1 : (array64 (acc + (1 : BitVec 64) * (8 : BitVec 64)) ((accXs.drop 1).take cap.toNat) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)))
        ((accXs.drop (cap.toNat + 2)).take cap.toNat) ⋆ array64 tmp0 t0Xs' ⋆
      (cell64 acc (accXs[0]'(by omega)) ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1)))
        (accXs[cap.toNat + 1]'(by omega)) ⋆ array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat +
        1)))) (accXs.drop (2 * (cap.toNat + 1))) ⋆ array64 dSlot dXs ⋆ array64 out oXs ⋆
        array64 tmp1 t1Xs ⋆ R)) m1)
    (htnLe : limbLenNat (bigVal - smallVal) ≤ t0Xs'.length)
    (hdiffVal : limbsVal (t0Xs'.take (limbLenNat (bigVal - smallVal))) = bigVal - smallVal)
    (hcapBnd : limbLenNat (bigVal - smallVal) ≤ cap.toNat) (hAccRel : accBnVal accXs 0 cap.toNat =
      if isNeg then -(Int.ofNat bigVal - Int.ofNat smallVal)
      else Int.ofNat bigVal - Int.ofNat smallVal) (hSmallLe : smallVal ≤ bigVal)
    (hJsub : ∀ p m, (∃ t0Xs' : List (BitVec 64), t0Xs'.length = t0Xs.length ∧
        (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆
          array64 tmp1 t1Xs ⋆ R) m ∧ (p.1 = 0#64 ∨ p.1 = 1#64) ∧ p.2.1.toNat ≤ cap.toNat ∧
        p.2.1.toNat ≤ t0Xs'.length ∧
    (p.1 = 0#64 → accBnVal accXs 0 cap.toNat = Int.ofNat (limbsVal (t0Xs'.take p.2.1.toNat))) ∧
    (p.1 = 1#64 → accBnVal accXs 0 cap.toNat = -Int.ofNat (limbsVal (t0Xs'.take p.2.1.toNat)))) →
      Jsub p m) :
    Jsub ((if isNeg then 1#64 else 0#64), BitVec.ofNat 64 (limbLenNat (bigVal - smallVal)), ())
      m1 := by
  have hm1Re := sbn_sep_pair_flat5 (sbn_acc_rejoin_frame (acc := acc) hAccLen (m := m1)
    (F := array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R)
    (by rw [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl] at hm1
        exact sbn_sep_fin_mod_sub_cont_rejoin hm1))
  have hlt64 : limbLenNat (bigVal - smallVal) < 2 ^ 64 := Nat.lt_of_le_of_lt hcapBnd cap.isLt
  have hrnNat : (BitVec.ofNat 64 (limbLenNat (bigVal - smallVal))).toNat =
      limbLenNat (bigVal - smallVal) := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  cases isNeg
  · simp only [Bool.false_eq_true, ↓reduceIte] at hAccRel ⊢
    refine hJsub _ m1 ⟨t0Xs', ht0'Len, hm1Re, Or.inl rfl,
      by rw [hrnNat]; exact hcapBnd, by rw [hrnNat]; exact htnLe, fun _ => ?_,
      fun h => by dsimp only at h; exact absurd h (by decide)⟩
    rw [hrnNat, hdiffVal, hAccRel]; simp only [Int.ofNat_eq_natCast]; omega
  · simp only [↓reduceIte] at hAccRel ⊢
    refine hJsub _ m1 ⟨t0Xs', ht0'Len, hm1Re, Or.inr rfl,
      by rw [hrnNat]; exact hcapBnd, by rw [hrnNat]; exact htnLe,
      fun h => by dsimp only at h; exact absurd h (by decide), fun _ => ?_⟩
    rw [hrnNat, hdiffVal, hAccRel]; simp only [Int.ofNat_eq_natCast]; omega

/-- WP soundness of `sbn_finish_mod(acc_slot, d_slot, out_slot, tmp0, tmp1, cap)`. -/
public theorem sbn_finish_mod_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) :
    ∀ xs m Q X, sbnFinishModSpec xs m Q X → Func.wp Γ sbn_finish_mod_body xs m Q X := by
  rintro ⟨acc, dSlot, out, tmp0, tmp1, cap, ⟨⟩⟩ m Q X
    ⟨accXs, dXs, oXs, t0Xs, t1Xs, maxLimbs, R, hmlPos, hmlLe, hcapEq,
      hAccWf, hDWf, hosLen, ht0Len, ht1Len, haccLt, hdLt, hoLt, ht0Lt, ht1Lt, hm, hQ⟩
  have ⟨_, hdLenLe, hdBlen, _, _, _⟩ := decodeSbnAt_eq_of_wf dXs maxLimbs hDWf
  rcases hAccWf with ⟨hAccLen, hpnLe, hnnLe⟩
  let dneg := dXs.getD 0 0#64; let dn := dXs.getD 1 0#64
  let dVal := limbsVal ((dXs.drop 2).take dn.toNat)
  let pLen := accXs[0]'(by omega); let pBody := (accXs.drop 1).take cap.toNat
  let nLen := accXs[cap.toNat + 1]'(by omega)
  let nBody := (accXs.drop (cap.toNat + 2)).take cap.toNat
  let tail := accXs.drop (2 * (cap.toNat + 1))
  let pVal := limbsVal (pBody.take pLen.toNat); let nVal := limbsVal (nBody.take nLen.toNat)
  have hdLenLe' : dn.toNat ≤ maxLimbs := hdLenLe
  have hd0 : dXs[0]'(by omega) = dneg := by
    simp [dneg, List.getD_eq_getElem?_getD, show 0 < dXs.length by omega]
  have hd1 : dXs[8 / 8]'(by omega) = dn := by
    simp [dn, List.getD_eq_getElem?_getD, show 1 < dXs.length by omega]
  have hpBLen : pBody.length = cap.toNat := by simp [pBody]; omega
  have hnBLen : nBody.length = cap.toNat := by simp [nBody]; omega
  have hpLenLe : pLen.toNat ≤ cap.toNat := by
    simpa [pLen, List.getD_eq_getElem?_getD, show 0 < accXs.length by omega] using hpnLe
  have hnLenLe : nLen.toNat ≤ cap.toNat := by
    simpa [nLen, List.getD_eq_getElem?_getD, show cap.toNat + 1 < accXs.length by omega] using hnnLe
  have hAccVal0 : accBnVal accXs 0 cap.toNat = Int.ofNat pVal - Int.ofNat nVal :=
    sbn_finish_mod_acc_val0 accXs cap hAccLen hpLenLe hnLenLe
  have haddrN2 : acc + (cap + (1 : BitVec 64)) * (8 : BitVec 64) + (1 : BitVec 64) *
      (8 : BitVec 64) = acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)) := by
    have hc1 : (cap + 1).toNat = cap.toNat + 1 := bv64_add1_toNat cap (by omega)
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, hc1, show (8 : BitVec 64).toNat = 8 from rfl,
      show ((1 : BitVec 64) * (8 : BitVec 64)).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hnIdx : ((cap + 1#64) * 8#64).toNat / 8 = cap.toNat + 1 :=
    bv64_add_k_mul8_div8 cap 1 (by omega)
  have hFail0 : ∀ (o' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      o'.length = oXs.length → t0'.length = t0Xs.length → t1'.length = t1Xs.length →
      (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out o' ⋆ array64 tmp0 t0' ⋆
        array64 tmp1 t1' ⋆ R) m' → Q (0#64, ()) m' := fun o' t0' t1' m' hol ht0l ht1l hm' =>
    hQ 0#64 o' t0' t1' m' (Or.inl rfl) hol ht0l ht1l hm' (fun h => absurd h (by decide))
  unfold Func.wp sbn_finish_mod_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 oXs t0Xs t1Xs m rfl rfl rfl hm
    · tactic => exact hFail0 oXs t0Xs t1Xs m rfl rfl rfl hm
    · tactic =>
        have hdnPos : 0 < dn.toNat := by
          have hne : dn ≠ 0#64 := by rw [← hd1]; assumption
          exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        have hdneg0 : dneg = 0#64 := by rw [← hd0]; assumption
        have ⟨hdMsbNz, hdValPos, hdDecPos⟩ :=
          sbn_finish_mod_d_props dXs maxLimbs hDWf hdneg0 hdnPos
        have hAccSplit := sbn_acc_split_frame hAccLen (m := m)
          (F := array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R)
          (sbn_sep_fin_mod_to_pair hm)
        apply wp_call_of_spec; apply hCmp
        dsimp only [bnCmpSpec, vals, Tup.map]; simp only [arg_val_var]
        rw [haddrN2]
        have hp0 : accXs[0 / 8]'(by omega) = pLen := rfl
        have hnEq : accXs[((cap + 1#64) * 8#64).toNat / 8]'(by rw [hnIdx]; omega) = nLen := by
          simp only [hnIdx]; rfl
        rw [hp0, hnEq]
        refine ⟨pBody, nBody, cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat +
            1))) nLen ⋆ array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
            array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R,
          by rw [hpBLen]; exact hpLenLe, by rw [hnBLen]; exact hnLenLe,
          by dsimp only [pLen, pBody, nLen, nBody, tail] at hAccSplit ⊢
             exact sbn_sep_acc_fin_mod_cmp_pre hAccSplit,
          ?_⟩
        clear hm
        sym =>
          fsteps_nogrp
          · tactic =>
              rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
              have heq : pVal = nVal := (cmpResult64_eq0_eq pVal nVal).mp (by assumption)
              have ho2Eq : o2 = (oXs.set 0 0#64).set 1 0#64 := by rw [o2Eq, o1Eq]
              have hm2Re := sbn_sep_pair_flat5 (sbn_acc_rejoin_frame (acc := acc) hAccLen (m := m2)
                (F := array64 dSlot dXs ⋆ array64 out o2 ⋆ array64 tmp0 t0Xs ⋆
                  array64 tmp1 t1Xs ⋆ R) (sbn_sep_acc_fin_mod_cmp0 hm2))
              have ⟨hwf, hdec⟩ := sbnSlotWf_zero_write oXs maxLimbs (by omega)
              refine hQ 1#64 o2 t0Xs t1Xs m2 (Or.inr rfl) (by omega) rfl rfl hm2Re (fun _ =>
                  ⟨by rw [hdDecPos]; exact Int.ofNat_lt.mpr hdValPos,
                  by rw [ho2Eq]; exact hwf,
                  by rw [ho2Eq, hdec, hAccVal0, heq, hdDecPos, Int.sub_self]; rfl⟩)
          · tactic =>
              refine wp_join_tup _ _ (fun ⟨isNeg, rn, ()⟩ m1 => ∃ t0Xs' : List (BitVec 64),
                t0Xs'.length = t0Xs.length ∧ (array64 acc accXs ⋆ array64 dSlot dXs ⋆
                  array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R) m1 ∧
                (isNeg = 0#64 ∨ isNeg = 1#64) ∧ rn.toNat ≤ cap.toNat ∧ rn.toNat ≤ t0Xs'.length ∧
                (isNeg = 0#64 → accBnVal accXs 0 cap.toNat = Int.ofNat (limbsVal (t0Xs'.take
                  rn.toNat))) ∧
                (isNeg = 1#64 → accBnVal accXs 0 cap.toNat = -Int.ofNat (limbsVal (t0Xs'.take
                  rn.toNat)))) ?_ ?_
              · rintro ⟨isNeg, rn, ⟨⟩⟩ m1 ⟨t0Xs', ht0'Len, hm1, his01, hrnCap, hrnT0, hPosV, hNegV⟩
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      rename_i m2 o1 o1Eq ho1 hm2 m3 o2 o2Eq ho2 hm3
                      have hrn0 : rn = 0#64 := by assumption
                      have hacc0 : accBnVal accXs 0 cap.toNat = 0 := by
                        rcases his01 with rfl | rfl
                        · rw [hPosV rfl, hrn0]; rfl
                        · rw [hNegV rfl, hrn0]; rfl
                      have ho2Eq : o2 = (oXs.set 0 0#64).set 1 0#64 := by rw [o2Eq, o1Eq]
                      have ⟨hwf, hdec⟩ := sbnSlotWf_zero_write oXs maxLimbs (by omega)
                      refine hQ 1#64 o2 t0Xs' t1Xs m3 (Or.inr rfl) (by omega) ht0'Len rfl
                        (sbn_sep_fin_mod_flat6 hm3)
                        (fun _ => ⟨by rw [hdDecPos]; exact Int.ofNat_lt.mpr hdValPos,
                          by rw [ho2Eq]; exact hwf, by rw [ho2Eq, hdec, hacc0, hdDecPos]; rfl⟩)
                  · tactic =>
                      have hrnPos : 0 < rn.toNat := by
                        have hne : rn ≠ 0#64 := by assumption
                        exact Nat.pos_of_ne_zero (fun h => hne (BitVec.eq_of_toNat_eq h))
                      have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
                      have hmDiv : (array64 tmp0 t0Xs' ⋆
                          array64 (dSlot + (2 : BitVec 64) * (8 : BitVec 64)) (dXs.drop 2) ⋆
                          array64 tmp1 t1Xs ⋆
                          array64 (out + (2 : BitVec 64) * (8 : BitVec 64)) (oXs.drop 2) ⋆
                          (array64 dSlot (dXs.take 2) ⋆ array64 out (oXs.take 2) ⋆
                            array64 acc accXs ⋆ R)) m1 := by
                        have h1 := sbn_sep_fin_mod_split_in hm1
                        rw [sbnSlot_split2 dSlot dXs (by omega), sbnSlot_split2 out oXs (by omega)]
                          at h1
                        rw [h16]; exact sbn_sep_fin_div_split h1
                      apply wp_call_of_spec; apply hDivMod
                      dsimp only [bnDivModSpec, vals, Tup.map]; simp only [arg_val_var]
                      refine ⟨t0Xs', dXs.drop 2, t1Xs, oXs.drop 2, array64 dSlot (dXs.take 2) ⋆
                          array64 out (oXs.take 2) ⋆ array64 acc accXs ⋆ R,
                        hrnPos, by rw [hd1]; exact hdnPos, hrnT0, by simp [hd1]; omega, by omega,
                        by simp [hd1]; omega, by rw [hd1]; exact hdMsbNz, hmDiv, ?_⟩
                      intro t1Xs' oBody' m2 ht1'Len hoBodyLen _ hremVal hm2
                      have hremVal' : limbsVal (oBody'.take dn.toNat) =
                          limbsVal (t0Xs'.take rn.toNat) % dVal := by
                        simpa [hd1, dVal] using hremVal
                      sym =>
                        fsteps
                        · tactic =>
                            apply wp_call_of_spec; apply hTrim
                            dsimp only [bnTrimSpec, vals, Tup.map]; simp only [arg_val_var]
                            refine ⟨oBody', array64 tmp0 t0Xs' ⋆ array64 (dSlot + (2 : BitVec 64) *
                                (8 : BitVec 64)) (dXs.drop 2) ⋆ array64 tmp1 t1Xs' ⋆ array64 dSlot
                                (dXs.take 2) ⋆ array64 out (oXs.take 2) ⋆ array64 acc accXs ⋆ R,
                              by rw [hoBodyLen, hd1]; simp; omega, sbn_sep_fin_div_trim hm2, ?_⟩
                            let rlen := trimLenLoop oBody' dn.toNat
                            rw [show trimLenLoop oBody' (dXs[8 / 8]'(by omega)).toNat = rlen by
                              rw [hd1]]
                            have hrlenLe : rlen ≤ dn.toNat := trimLenLoop_le oBody' dn.toNat
                            have hrlenVal : limbsVal (oBody'.take rlen) =
                                limbsVal (t0Xs'.take rn.toNat) % dVal := by
                              rw [← hremVal']; exact limbsVal_trimLenLoop oBody' dn.toNat (by
                                rw [hoBodyLen]; simp; omega)
                            have hrlenTrim : limbLenNat (limbsVal (oBody'.take rlen)) = rlen := by
                              rw [limbsVal_trimLenLoop oBody' dn.toNat (by
                                rw [hoBodyLen]; simp; omega)]
                              exact limbLenNat_trimLenLoop (by rw [hoBodyLen]; simp; omega)
                            have hrlenNat : (BitVec.ofNat 64 rlen).toNat = rlen := by
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            refine wp_join_tup _ _ (fun ⟨⟩ mJ =>
                              mJ = m2 ∧ (isNeg = 0#64 ∨ rlen = 0)) ?_ ?_
                            · rintro ⟨⟩ mJ ⟨hmJ, hOr⟩; subst hmJ
                              sym =>
                                fsteps
                                · tactic =>
                                    rename_i m3 o1 o1Eq ho1 hm3 m4 o2 o2Eq ho2 hm4
                                    have ho2Eq : o2 = [0#64, BitVec.ofNat 64 rlen] := by
                                      have h2 : 2 ≤ oXs.length := by omega
                                      have h1 : ((oXs.take 2).set 0 0#64).set 1 (BitVec.ofNat 64
                                          rlen) = [0#64, BitVec.ofNat 64 rlen] := by cases oXs with
                                        | nil => simp at h2
                                        | cons a r => cases r with
                                          | nil => simp at h2 | cons _ _ => rfl
                                      rw [o2Eq, o1Eq]; exact h1
                                    let outFin := 0#64 :: BitVec.ofNat 64 rlen :: oBody'
                                    have hm4Re : (array64 acc accXs ⋆ array64 dSlot dXs ⋆
                                        array64 out outFin ⋆ array64 tmp0 t0Xs' ⋆
                                        array64 tmp1 t1Xs' ⋆ R) m4 := by
                                      rw [h16, ho2Eq] at hm4
                                      have h1 := sbn_sep_fin_div_out_rejoin hm4
                                      rw [← sbnSlot_split2 dSlot dXs (by omega),
                                        sbnSlot_join2 out 0#64 _ oBody'] at h1
                                      exact sbn_sep_fin_mod_ret h1
                                    refine hQ 1#64 outFin t0Xs' t1Xs' m4 (Or.inr rfl)
                                      (by simp [outFin, hoBodyLen]; omega) ht0'Len ht1'Len hm4Re
                                      (fun _ => ⟨by rw [hdDecPos]; exact Int.ofNat_lt.mpr hdValPos,
                                      sbn_finish_mod_out_wf oBody' dn maxLimbs hmlLe hdLenLe
                                        (by rw [hoBodyLen]; simp; omega), ?_⟩)
                                    dsimp only [outFin]
                                    rw [decodeSbnAt_cons2, hrlenNat, hrlenVal, hdDecPos]
                                    simp only [BitVec.toNat_ofNat, ↓reduceIte]
                                    rcases hOr with his0 | hrl0
                                    · rw [hPosV his0]; rfl
                                    · have hrem0 : limbsVal (t0Xs'.take rn.toNat) % dVal = 0 := by
                                        rw [← hrlenVal, hrl0]; rfl
                                      rw [hrem0]; rcases his01 with his0 | his1
                                      · rw [hPosV his0]; change Int.ofNat 0 = Int.ofNat (limbsVal
                                          (t0Xs'.take rn.toNat) % dVal); rw [hrem0]
                                      · rw [hNegV his1, neg_emod_eq _ dVal hdValPos, hrem0]; rfl
                            · intro Jz hJz
                              sym =>
                                fsteps_nogrp
                                · tactic => exact hJz () m2 ⟨rfl, Or.inl (by assumption)⟩
                                · tactic =>
                                    have hr0 : BitVec.ofNat 64 rlen = 0#64 := by assumption
                                    exact hJz () m2 ⟨rfl, Or.inr (by
                                      have := congrArg BitVec.toNat hr0
                                      simpa [hrlenNat] using this)⟩
                                · tactic =>
                                    have his1 : isNeg = 1#64 := his01.resolve_left (by assumption)
                                    have hrlPos : 0 < rlen := by
                                      have hne : BitVec.ofNat 64 rlen ≠ 0#64 := by assumption
                                      exact Nat.pos_of_ne_zero fun h0 => hne (by simp [h0])
                                    have hremLtD : limbsVal (oBody'.take rlen) < dVal := by
                                      rw [hrlenVal]; exact Nat.mod_lt _ hdValPos
                                    have hremNe0 : limbsVal (t0Xs'.take rn.toNat) % dVal ≠ 0 := by
                                      rw [← hrlenVal]; intro h0; rw [h0,
                                        limbLenNat_zero] at hrlenTrim; omega
                                    apply wp_call_of_spec; apply hSub
                                    dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]
                                    refine ⟨dXs.drop 2, oBody', t0Xs',
                                      array64 dSlot (dXs.take 2) ⋆ array64 out (oXs.take 2) ⋆
                                        array64 tmp1 t1Xs' ⋆ array64 acc accXs ⋆ R,
                                      by simp [hd1]; omega,
                                      by rw [hoBodyLen, hrlenNat]; simp; omega,
                                      by rw [hd1]; omega,
                                      by rw [hd1, hrlenNat]; exact Nat.le_of_lt hremLtD,
                                      sbn_sep_fin_div_sub hm2, ?_⟩
                                    intro t0Xs'' m3 ht0''Len hfnLeT0 hfnVal hm3
                                    let fnVal := dVal - limbsVal (t0Xs'.take rn.toNat) % dVal
                                    have hfnEq : limbsVal ((dXs.drop 2).take (dXs[8 / 8]'(by
                                        omega)).toNat) - limbsVal (oBody'.take
                                        (BitVec.ofNat 64 rlen).toNat) = fnVal := by
                                      rw [hd1, hrlenNat, hrlenVal]
                                    rw [hfnEq] at hfnLeT0 hfnVal ⊢
                                    have hfnLeT0' : limbLenNat fnVal ≤ t0Xs''.length := by
                                      rw [ht0''Len]; exact hfnLeT0
                                    have hfnLeMax : limbLenNat fnVal ≤ maxLimbs :=
                                      sbn_finish_mod_fn_le_max dXs dn maxLimbs fnVal hdBlen hdLenLe
                                        (Nat.sub_le _ _)
                                    have hfnNat : (BitVec.ofNat 64 (limbLenNat fnVal)).toNat =
                                        limbLenNat fnVal := by
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                    sym =>
                                      fsteps
                                      · tactic =>
                                          apply wp_call_of_spec; apply hCopy
                                          dsimp only [bnCopySpec, vals, Tup.map]
                                          simp only [arg_val_var]
                                          refine ⟨oBody', t0Xs'', array64 (dSlot + (2 : BitVec 64)
                                              * (8 : BitVec 64)) (dXs.drop 2) ⋆ array64 dSlot
                                              (dXs.take 2) ⋆ array64 out (oXs.take 2) ⋆
                                              array64 tmp1 t1Xs' ⋆ array64 acc accXs ⋆ R,
                                            by rw [hoBodyLen, hfnNat]; simp; omega,
                                            by rw [hfnNat]; exact hfnLeT0',
                                            sbn_sep_fin_div_copy hm3, ?_⟩
                                          intro m4 hm4
                                          let body2 := t0Xs''.take (limbLenNat fnVal) ++
                                            oBody'.drop (limbLenNat fnVal)
                                          have hm4Re : (array64 acc accXs ⋆ array64 dSlot dXs ⋆
                                              array64 out (oXs.take 2 ++ body2) ⋆ array64 tmp0
                                              t0Xs'' ⋆ array64 tmp1 t1Xs' ⋆ R) m4 :=
                                            sbn_finish_mod_rejoin4 (by omega) (by omega) hfnNat hm4
                                          clear hm4
                                          sym =>
                                            fsteps
                                            · tactic =>
                                                rename_i m5 o1 o1Eq ho1 hm5 m6 o2 o2Eq ho2 hm6
                                                have ho2Eq : o2 = 0#64 :: BitVec.ofNat 64
                                                    (limbLenNat fnVal) :: body2 := by
                                                  rw [o2Eq, o1Eq]; exact sbn_finish_mod_set01_eq oXs
                                                    body2 _ (by omega)
                                                have ⟨hwf, hdec⟩ := sbnSlotWf_of_trimmed_copy 0#64
                                                  t0Xs'' oBody' maxLimbs (limbLenNat fnVal) hmlLe
                                                  hfnLeMax hfnLeT0' (by rw [hoBodyLen]; simp; omega)
                                                  (Or.inl rfl) (fun _ => rfl) (by rw [hfnVal])
                                                refine hQ 1#64 o2 t0Xs'' t1Xs' m6 (Or.inr rfl) (by
                                                  rw [ho2Eq]; simp [body2, hoBodyLen]; omega)
                                                  (by omega) ht1'Len (sbn_sep_fin_mod_flat6 hm6)
                                                  (fun _ => ⟨by
                                                    rw [hdDecPos]; exact Int.ofNat_lt.mpr hdValPos,
                                                  by rw [ho2Eq]; exact hwf, ?_⟩)
                                                rw [ho2Eq, hdec, hfnVal, hNegV his1, hdDecPos,
                                                  neg_emod_eq _ dVal hdValPos]
                                                simp only [hremNe0, ↓reduceIte]; rfl
              · intro Jsub hJsub
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hgt : nVal < pVal := (cmpResult64_gt0_iff pVal nVal).mp (by assumption)
                      apply wp_call_of_spec; apply hSub
                      dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]; rw [haddrN2]
                      refine ⟨pBody, nBody, t0Xs, cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64
                          (8 * (cap.toNat + 1))) nLen ⋆ array64 (acc + BitVec.ofNat 64 (8 * (2 *
                          (cap.toNat + 1)))) tail ⋆ array64 dSlot dXs ⋆ array64 out oXs ⋆
                          array64 tmp1 t1Xs ⋆ R,
                        by rw [hpBLen]; exact hpLenLe, by rw [hnBLen]; exact hnLenLe,
                        by omega, Nat.le_of_lt hgt, by
                          rw [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl] at hAccSplit
                          exact sbn_sep_fin_mod_sub_pos hAccSplit, ?_⟩
                      intro t0Xs' m1 ht0'Len htnLe hdiffVal hm1
                      rw [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl] at hm1
                      exact sbn_finish_mod_sub_cont (accXs := accXs) (dXs := dXs) (oXs := oXs)
                        (t0Xs := t0Xs) (t1Xs := t1Xs) (R := R) m1 false (bigVal := pVal)
                        (smallVal := nVal) hAccLen ht0'Len hm1 (by rw [ht0'Len]; exact htnLe)
                        hdiffVal (sbn_sub_diff_le_cap pBody pLen.toNat cap.toNat nVal hpBLen
                          hpLenLe) hAccVal0 (Nat.le_of_lt hgt) hJsub
                  · tactic =>
                      have hlt : pVal < nVal := lt_of_cmp_not_eq0_not_gt0 (by assumption)
                        (by assumption)
                      apply wp_call_of_spec; apply hSub
                      dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]; rw [haddrN2]
                      refine ⟨nBody, pBody, t0Xs, cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64
                          (8 * (cap.toNat + 1))) nLen ⋆ array64 (acc + BitVec.ofNat 64 (8 * (2 *
                          (cap.toNat + 1)))) tail ⋆ array64 dSlot dXs ⋆ array64 out oXs ⋆
                          array64 tmp1 t1Xs ⋆ R,
                        by rw [hnBLen]; exact hnLenLe, by rw [hpBLen]; exact hpLenLe,
                        by omega, Nat.le_of_lt hlt, by
                          rw [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl] at hAccSplit
                          exact sbn_sep_fin_mod_sub_sw hAccSplit, ?_⟩
                      intro t0Xs' m1 ht0'Len htnLe hdiffVal hm1
                      rw [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl] at hm1
                      exact sbn_finish_mod_sub_cont (accXs := accXs) (dXs := dXs) (oXs := oXs)
                        (t0Xs := t0Xs) (t1Xs := t1Xs) (R := R) m1 true (bigVal := nVal)
                        (smallVal := pVal) hAccLen ht0'Len (sbn_sep_fin_mod_sub_rejoin hm1)
                        (by rw [ht0'Len]; exact htnLe) hdiffVal
                        (sbn_sub_diff_le_cap nBody nLen.toNat cap.toNat pVal hnBLen hnLenLe)
                        (by rw [hAccVal0, Int.neg_sub]; rfl) (Nat.le_of_lt hlt) hJsub

end LeanQbe.T.Examples.GrindCheckers.Cutsat
