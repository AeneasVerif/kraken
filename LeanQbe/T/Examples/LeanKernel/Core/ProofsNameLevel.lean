/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Proofs for Core `LeanObj`, `Name`, & `Level` (`Core/ProofsNameLevel.lean`)

`Γ`-parametric, `XPost := False`, `<= std3` FrameCalc WP soundness proofs for:
1. Core `LeanObj` helpers (`lk_rt_init`, `lk_box`, `lk_unbox`, `lk_is_scalar`, `lk_obj_tag`,
   `lk_is_exclusive`, `lk_inc_n`, `lk_inc`, `lk_del_push`, `lk_dec_child`, `lk_drop_children`,
   `lk_dec`, `lk_alloc_ctor`, `lk_ctor_{get,set}`, `lk_ctor_{get,set}_uint8`,
   `lk_ctor_{get,set}_uint64`, `lk_expr_data`).
2. `Name` hashing & accessors (`lk_mix_hash`, `lk_mix_hash32`, `lk_nat_hash`,
   `lk_name_num_hash_part`, `lk_name_anon`, `lk_name_hash`).
3. `List` & `Level` `Level.Data` packing & accessors (`lk_list_{nil,head,tail}`,
   `lk_level_mk_data`, `lk_level_zero`, `lk_level_data`, `lk_level_hash`, `lk_level_depth`,
   `lk_level_has_mvar`, `lk_level_has_param`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open scoped LeanQbe.T.FC

public section

/-! ## 1. Re-exported Runtime Helpers & `lk_expr_data_wp` -/

export LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj (
  leanObjHdr_toWord_low32 leanObjHdr_toWord_other leanObjHdr_toWord_tag leanObjHdr_withRc_toWord
  bv32_setWidth64_toNat bv32_setWidth64_eq_zero_iff isTaggedScalar_iff_and1_ne
  isTaggedScalar_false_iff_and1_eq region_split_at addr_off_add cell64_to_region8
  lk_rt_init_wp lk_box_wp lk_unbox_wp lk_is_scalar_wp lk_obj_tag_wp lk_is_exclusive_wp
  lk_inc_n_wp lk_inc_wp lk_del_push_wp lk_alloc_ctor_region_wp lk_ctor_get_wp lk_ctor_set_wp
  lk_ctor_get_uint8_wp lk_ctor_set_uint8_wp lk_ctor_get_uint64_wp lk_ctor_set_uint64_wp
  lk_string_size_wp lk_string_byte_at_wp
)

export LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom (
  lk_dec_child_full_wp lk_drop_children_full_wp lk_dec_core_wp lkDecCoreSpec_mono
)

theorem lk_expr_data_wp (Γ : Env) :
    ∀ xs m Q X, lkExprDataSpec xs m Q X → Func.wp Γ lk_expr_data.body xs m Q X := by
  dsimp [lk_expr_data]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨hdr, d, R, hm, hQ⟩
  unfold Func.wp lk_expr_data_body
  change (cell64 o hdr.toWord ⋆ cell64 (o + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R) m at hm
  have hoth := leanObjHdr_toWord_other hdr
  sym => fsteps

/-! ## 4. `Name` Hashing & Accessor WP Proofs -/

theorem lk_mix_hash_wp (Γ : Env) :
    ∀ xs m Q X, lkMixHashSpec xs m Q X → Func.wp Γ lk_mix_hash.body xs m Q X := by
  dsimp [lk_mix_hash]; rintro ⟨h, k, ⟨⟩⟩ m Q X hQ; unfold Func.wp lk_mix_hash_body
  dsimp only [lkMixHashSpec, lkMixHash] at hQ; sym => fsteps

theorem lk_mix_hash32_wp (Γ : Env) :
    ∀ xs m Q X, lkMixHash32Spec xs m Q X → Func.wp Γ lk_mix_hash32.body xs m Q X := by
  dsimp [lk_mix_hash32]; rintro ⟨h, k, ⟨⟩⟩ m Q X hQ; unfold Func.wp lk_mix_hash32_body
  dsimp only [lkMixHash32Spec, lkMixHash32] at hQ; sym => fsteps

private theorem array64_get_cell_nl {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (hm : (array64 base xs ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (cell64 (base + BitVec.ofNat 64 i * 8#64) xs[i] ⋆ R) m := by
  have hcat : xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by
    have h1 := (List.take_append_drop i xs).symm
    rw [List.drop_eq_getElem_cons hi] at h1; exact h1
  have hm1 : (array64 base (xs.take i ++ xs[i] :: xs.drop (i + 1)) ⋆ F) m := hcat ▸ hm
  rw [array64_append, List.length_take_of_le (by omega), array64] at hm1
  have hoff : BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 i * 8#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm 8 i]
    simp [Nat.mul_mod]
  rw [hoff] at hm1
  refine ⟨array64 base (xs.take i) ⋆
    array64 (base + BitVec.ofNat 64 i * 8#64 + 8#64) (xs.drop (i + 1)) ⋆ F, ?_⟩
  framecalc using hm1

private theorem lkTrimZeroLimbs_append_zero (xs : List (BitVec 64)) :
    lkTrimZeroLimbs (xs ++ [0#64]) = lkTrimZeroLimbs xs := by
  induction xs with
  | nil => simp [lkTrimZeroLimbs]
  | cons w ws ih => simp only [List.cons_append, lkTrimZeroLimbs, ih]

private theorem lkTrimZeroLimbs_append_nz (xs : List (BitVec 64)) {w : BitVec 64}
    (hw : w ≠ 0#64) : lkTrimZeroLimbs (xs ++ [w]) = xs ++ [w] := by
  induction xs with
  | nil => simp [lkTrimZeroLimbs, hw]
  | cons x rest ih =>
    simp only [List.cons_append, lkTrimZeroLimbs, ih]
    cases rest with
    | nil => rfl
    | cons _ _ => rfl

private theorem list_take_succ_eq_append {α : Type} (xs : List α) {k : Nat} (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]] := by
  rw [List.take_succ_eq_append_getElem hk]

private theorem list_take_cons_drop1 {α : Type} (xs : List α) {k : Nat}
    (hk : 0 < k) (hle : k ≤ xs.length) :
    xs.take k = xs[0]'(by omega) :: (xs.take k).drop 1 := by
  cases xs with
  | nil => simp at hle; omega
  | cons w ws =>
    cases k with
    | zero => omega
    | succ n => rfl

private theorem bv32_sle_zero_false_toNat {s : BitVec 32} (h : s.sle 0#32 = false) :
    0 < s.toNat ∧ s.toNat < 2 ^ 31 ∧ (s.setWidth 64).toNat = s.toNat := by
  have hnot : ¬(s.toInt ≤ 0) := by
    intro hle
    have : s.sle 0#32 = true := by
      unfold BitVec.sle; change decide (s.toInt ≤ 0) = true; exact decide_eq_true hle
    rw [h] at this; exact Bool.noConfusion this
  have hgt : 0 < s.toInt := by omega
  have hlt : s.toNat < 2 ^ 31 := by
    by_cases h : s.toNat < 2 ^ 31
    · exact h
    · have hneg : s.toInt = (s.toNat : Int) - 2 ^ 32 := by
        rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      have := s.isLt; omega
  have hpos : 0 < s.toNat := by
    have heq : s.toInt = (s.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    omega
  refine ⟨hpos, hlt, ?_⟩
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

theorem lk_nat_hash_wp (Γ : Env) :
    ∀ xs m Q X, lkNatHashSpec xs m Q X → Func.wp Γ lk_nat_hash.body xs m Q X := by
  dsimp [lk_nat_hash]; rintro ⟨o, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_nat_hash_body
  dsimp only [lkNatHashSpec] at hspec
  by_cases hsc : isTaggedScalar o = true
  · have hand := (isTaggedScalar_iff_and1_ne o).mp hsc
    rw [ite_eq_left hsc] at hspec; unfold lkUnbox at hspec; sym => fsteps
  · have hand0 := (isTaggedScalar_false_iff_and1_eq o).mp (Bool.eq_false_iff.mpr hsc)
    rw [ite_eq_right hsc] at hspec; rcases hspec with ⟨mpSize, mpD, limbs, R, hbranch⟩
    by_cases hle0 : mpSize.sle 0#32 = true
    · rw [ite_eq_left hle0] at hbranch; rcases hbranch with ⟨hm, hQ⟩; sym => fsteps
    · have hleF : mpSize.sle 0#32 = false := Bool.eq_false_iff.mpr hle0
      rw [ite_eq_right hle0] at hbranch
      rcases hbranch with ⟨hszEq, hlenLt, hm, hQ⟩
      have ⟨hszPos, hszLt31, hswEq⟩ := bv32_sle_zero_false_toNat hleF
      have hnotLe : ¬(mpSize.toInt ≤ 0) := by
        intro hle
        have : mpSize.sle 0#32 = true := by
          unfold BitVec.sle; change decide (mpSize.toInt ≤ 0) = true; exact decide_eq_true hle
        rw [hleF] at this; exact Bool.noConfusion this
      sym =>
        fsteps_nogrp
        ftactic =>
          have hArr : (array64 mpD limbs ⋆
              (cell (t := i32) (o + 12#64) mpSize ⋆ cell64 (o + 16#64) mpD ⋆ R)) m := by
            framecalc using hm
          refine wp_join_state1 (t := i64) (α := BitVec 64) id
            (fun sz m1 => m1 = m ∧ sz.toNat ≤ limbs.length ∧
              lkTrimZeroLimbs limbs = limbs.take sz.toNat)
            (fun _ sz m1 ⟨hm1, hszLe, htrim⟩ => ?_)
            (fun Jtrim hJtrim => ?_)
          · subst hm1; dsimp only [id]
            by_cases hsz0 : sz = 0#64
            · subst hsz0
              have hnil : lkTrimZeroLimbs limbs = [] := by simpa using htrim
              have hh0 : lkHashLimbs limbs = 0#64 := by simp [lkHashLimbs, hnil]
              rw [hh0] at hQ; sym => fsteps
            · have hszP : 0 < sz.toNat := by
                by_cases h0 : sz.toNat = 0
                · exact absurd (BitVec.eq_of_toNat_eq h0) hsz0
                · omega
              obtain ⟨R0, hm0⟩ := array64_get_cell_nl (i := 0) (by omega) hArr
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_load_cell (by decide) hm0 ?_
                  refine wp_while_record_pure (ts := [i64, i64])
                    (α := BitVec 64 × BitVec 64)
                    (fun st => (st.1, st.2, ())) (fun st => sz.toNat - st.2.toNat)
                    (fun st => 1 ≤ st.2.toNat ∧ st.2.toNat ≤ sz.toNat ∧
                      lkHashLimbsAcc st.1 ((limbs.take sz.toNat).drop st.2.toNat) =
                        lkHashLimbs limbs)
                    (fun _ hL => by
                      dsimp only [wp, vals, Arg.val]
                      exact hL (limbs[0]'(by omega), 1#64)
                        ⟨by change 1 ≤ (1#64 : BitVec 64).toNat; decide,
                        by change (1#64 : BitVec 64).toNat ≤ sz.toNat
                           rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega, by
                        unfold lkHashLimbs; rw [htrim]
                        rw [list_take_cons_drop1 limbs hszP hszLe]; rfl⟩)
                    fun _ ⟨hcur, icur⟩ ⟨hiGe, hiLe, hacc⟩ ih => ?_
                  dsimp only [Blocks.get] at hiGe hiLe hacc ⊢
                  by_cases hilt : icur.toNat < sz.toNat
                  · have hult : icur.ult sz = true := by simp [BitVec.ult, hilt]
                    have hdrop : (limbs.take sz.toNat).drop icur.toNat =
                        limbs[icur.toNat]'(by omega) ::
                          (limbs.take sz.toNat).drop (icur.toNat + 1) := by
                      have hltT : icur.toNat < (limbs.take sz.toNat).length := by
                        rw [List.length_take_of_le hszLe]; omega
                      rw [List.drop_eq_getElem_cons hltT, List.getElem_take]
                    rw [hdrop, lkHashLimbsAcc] at hacc
                    have hi1 : (icur + 1#64).toNat = icur.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    obtain ⟨Ri, hmi⟩ := array64_get_cell_nl (i := icur.toNat) (by omega) hArr
                    rw [show BitVec.ofNat 64 icur.toNat = icur from
                      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt icur.isLt])] at hmi
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_load_cell (by decide) hmi ?_
                        sym =>
                          fsteps
                          tactic =>
                            have hmix :
                                (hcur ^^^
                                  (((limbs[icur.toNat]'(by omega) * 0xc6a4a7935bd1e995#64) ^^^
                                    ((limbs[icur.toNat]'(by omega) * 0xc6a4a7935bd1e995#64) >>>
                                      (47 : BitVec 64))) ^^^ 0xc6a4a7935bd1e995#64)) *
                                  0xc6a4a7935bd1e995#64 =
                                lkMixHash hcur (limbs[icur.toNat]'(by omega)) := rfl
                            exact ih
                              ((hcur ^^^
                                (((limbs[icur.toNat]'(by omega) * 0xc6a4a7935bd1e995#64) ^^^
                                  ((limbs[icur.toNat]'(by omega) * 0xc6a4a7935bd1e995#64) >>>
                                    (47 : BitVec 64))) ^^^ 0xc6a4a7935bd1e995#64)) *
                                0xc6a4a7935bd1e995#64, icur + 1#64)
                              (by dsimp only; rw [hi1]; omega)
                              ⟨by dsimp only; rw [hi1]; omega, by dsimp only; rw [hi1]; omega,
                                by dsimp only; rw [hmix, hi1]; exact hacc⟩
                  · have hult : icur.ult sz = false := by simp [BitVec.ult, hilt]
                    have hieq : icur.toNat = sz.toNat := by omega
                    have hdnil : (limbs.take sz.toNat).drop icur.toNat = [] := by
                      rw [List.drop_eq_nil_iff, List.length_take_of_le hszLe]; omega
                    rw [hdnil, lkHashLimbsAcc] at hacc
                    sym => fsteps; tactic => rw [hacc]; exact hQ
          · refine wp_while_record_pure (ts := [i64]) (α := BitVec 64)
              (fun sz => (sz, ())) (fun sz => sz.toNat)
              (fun sz => sz.toNat ≤ limbs.length ∧
                lkTrimZeroLimbs (limbs.take sz.toNat) = lkTrimZeroLimbs limbs)
              (fun _ hL => by
                dsimp only [wp, vals, Arg.val]
                exact hL (mpSize.setWidth 64)
                  ⟨by omega, by rw [hswEq, hszEq, List.take_length]⟩)
              fun _ sz ⟨hszLe, htr⟩ ih => ?_
            dsimp only [Blocks.get] at hszLe htr ⊢
            by_cases hgt : 0 < sz.toNat
            · have hugt : (0#64 : BitVec 64).ult sz = true := by simp [BitVec.ult, hgt]
              have hsub : (sz - 1#64).toNat = sz.toNat - 1 := by
                rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
                rfl
              have htk : limbs.take sz.toNat =
                  limbs.take (sz.toNat - 1) ++ [limbs[sz.toNat - 1]'(by omega)] := by
                have := list_take_succ_eq_append limbs (k := sz.toNat - 1) (by omega)
                rwa [Nat.sub_add_cancel hgt] at this
              obtain ⟨Rk, hmk⟩ := array64_get_cell_nl (i := sz.toNat - 1) (by omega) hArr
              rw [show BitVec.ofNat 64 (sz.toNat - 1) = sz - 1#64 from
                BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hsub,
                  Nat.mod_eq_of_lt (by omega)])] at hmk
              generalize hx : limbs[sz.toNat - 1]'(by omega) = x at hmk
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_load_cell (by decide) hmk ?_
                  by_cases hnz : x = 0#64
                  · sym =>
                      fsteps
                      · tactic => change (sz - 1#64).toNat < sz.toNat; rw [hsub]; omega
                      · tactic =>
                          rw [htk, hx, hnz, lkTrimZeroLimbs_append_zero] at htr
                          change (sz - 1#64).toNat ≤ limbs.length ∧
                            lkTrimZeroLimbs (limbs.take (sz - 1#64).toNat) = lkTrimZeroLimbs limbs
                          rw [hsub]; exact ⟨by omega, htr⟩
                  · sym =>
                      fsteps
                      tactic =>
                        rw [htk, hx, lkTrimZeroLimbs_append_nz _ hnz] at htr
                        exact ⟨rfl, hszLe, by rw [← htr, htk, hx]⟩
            · have hugt : (0#64 : BitVec 64).ult sz = false := by simp [BitVec.ult, hgt]
              have hsz0 : sz.toNat = 0 := by omega
              sym =>
                fsteps
                tactic =>
                  rw [hsz0, List.take_zero, lkTrimZeroLimbs] at htr
                  exact ⟨rfl, hszLe, by rw [← htr, hsz0, List.take_zero]⟩

theorem lk_name_num_hash_part_wp (Γ : Env) :
    ∀ xs m Q X, lkNameNumHashPartSpec xs m Q X → Func.wp Γ lk_name_num_hash_part.body xs m Q X := by
  dsimp [lk_name_num_hash_part]; rintro ⟨o, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_name_num_hash_part_body; dsimp only [lkNameNumHashPartSpec] at hspec
  by_cases hsc : isTaggedScalar o = true
  · have hand := (isTaggedScalar_iff_and1_ne o).mp hsc
    rw [ite_eq_left hsc] at hspec; unfold lkUnbox at hspec; sym => fsteps
  · have hand0 := (isTaggedScalar_false_iff_and1_eq o).mp (Bool.eq_false_iff.mpr hsc)
    rw [ite_eq_right hsc] at hspec; rcases hspec with ⟨mpSize, mpD, R, hbranch⟩
    by_cases h1 : mpSize = 1#32
    · rw [ite_eq_left h1] at hbranch; rcases hbranch with ⟨l0, hm, hQ⟩; sym => fsteps
    · rw [ite_eq_right h1] at hbranch; rcases hbranch with ⟨hm, hQ⟩; sym => fsteps

theorem lk_name_anon_wp (Γ : Env) :
    ∀ xs m Q X, lkNameAnonSpec xs m Q X → Func.wp Γ lk_name_anon.body xs m Q X := by
  dsimp [lk_name_anon]; rintro ⟨⟩ m Q X hQ; unfold Func.wp lk_name_anon_body
  dsimp only [lkNameAnonSpec] at hQ; sym => fsteps

theorem lk_name_hash_wp (Γ : Env) (hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec) :
    ∀ xs m Q X, lkNameHashSpec xs m Q X → Func.wp Γ lk_name_hash.body xs m Q X := by
  dsimp [lk_name_hash]; rintro ⟨n, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_name_hash_body
  dsimp only [lkNameHashSpec] at hspec
  by_cases hsc : isTaggedScalar n = true
  · have hand := (isTaggedScalar_iff_and1_ne n).mp hsc
    rw [ite_eq_left hsc] at hspec; sym => fsteps
  · have hand0 := (isTaggedScalar_false_iff_and1_eq n).mp (Bool.eq_false_iff.mpr hsc)
    rw [ite_eq_right hsc] at hspec; rcases hspec with ⟨h, R, hm, hQ⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGetU64; dsimp only [vals, Arg.val, lkCtorGetU64Spec]
        have haddr : n + 8#64 + (16#32 : BitVec 32).setWidth 64 = n + 24#64 := by
          rw [BitVec.add_assoc]; rfl
        exact ⟨h, R, haddr.symm ▸ hm, hQ⟩

/-! ## 5. `List` & `Level` WP Proofs -/

theorem lk_list_nil_wp (Γ : Env) :
    ∀ xs m Q X, lkListNilSpec xs m Q X → Func.wp Γ lk_list_nil.body xs m Q X := by
  dsimp [lk_list_nil]; rintro ⟨⟩ m Q X hQ; unfold Func.wp lk_list_nil_body
  dsimp only [lkListNilSpec] at hQ; sym => fsteps

theorem lk_list_head_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkListHeadSpec xs m Q X → Func.wp Γ lk_list_head.body xs m Q X := by
  dsimp [lk_list_head]; rintro ⟨l, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩; unfold Func.wp lk_list_head_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨v, R, by simpa using hm, hQ⟩

theorem lk_list_tail_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkListTailSpec xs m Q X → Func.wp Γ lk_list_tail.body xs m Q X := by
  dsimp [lk_list_tail]; rintro ⟨l, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩; unfold Func.wp lk_list_tail_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      have haddr : l + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) = l + 16#64 := by
        rw [BitVec.add_assoc]; rfl
      exact ⟨v, R, haddr.symm ▸ hm, hQ⟩

private theorem bv32_and1_setWidth64_eq (x : BitVec 32) :
    (x &&& 1#32).setWidth 64 = if ((x &&& 1#32) == 1#32) then 1#64 else 0#64 := by
  have hlt : (x &&& 1#32).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
  by_cases h1 : x &&& 1#32 = 1#32
  · simp [h1]
  · have h0 : x &&& 1#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      have : (x &&& 1#32).toNat ≠ 1 := fun hz => h1 (BitVec.eq_of_toNat_eq hz)
      change (x &&& 1#32).toNat = 0; omega
    simp [h0]

theorem lk_level_mk_data_wp (Γ : Env) :
    ∀ xs m Q X, lkLevelMkDataSpec xs m Q X → Func.wp Γ lk_level_mk_data.body xs m Q X := by
  dsimp [lk_level_mk_data]; rintro ⟨h, dp, hm, hp, ⟨⟩⟩ m Q X hQ
  unfold Func.wp lk_level_mk_data_body
  dsimp only [lkLevelMkDataSpec] at hQ
  have hhm : (hm &&& 1#32).setWidth 64 <<< (32 : BitVec 64) =
      if ((hm &&& 1#32) == 1#32) = true then (1#64 : BitVec 64) <<< (32 : Nat) else 0#64 := by
    rw [bv32_and1_setWidth64_eq hm]
    by_cases h1 : ((hm &&& 1#32) == 1#32) = true
    · simp only [h1, ↓reduceIte]; rfl
    · simp only [h1]; exact BitVec.zero_shiftLeft _
  have hhp : (hp &&& 1#32).setWidth 64 <<< (33 : BitVec 64) =
      if ((hp &&& 1#32) == 1#32) = true then (1#64 : BitVec 64) <<< (33 : Nat) else 0#64 := by
    rw [bv32_and1_setWidth64_eq hp]
    by_cases h1 : ((hp &&& 1#32) == 1#32) = true
    · simp only [h1, ↓reduceIte]; rfl
    · simp only [h1]; exact BitVec.zero_shiftLeft _
  have hdp : BitVec.ofNat 64 dp.toNat = dp :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt dp.isLt])
  by_cases hgt : lkLevelMaxDepth < dp.toNat
  · have hgt' : (0xFFFFFF#64 : BitVec 64).ult dp = true := by
      unfold BitVec.ult; unfold lkLevelMaxDepth at hgt; simp [hgt]
    have hres :
        (((h &&& 0xFFFFFFFF#64) ||| ((hm &&& 1#32).setWidth 64 <<< (32 : BitVec 64)) |||
          ((hp &&& 1#32).setWidth 64 <<< (33 : BitVec 64)) |||
          ((0xFFFFFF#64 : BitVec 64) <<< (40 : BitVec 64)))) =
        lkLevelMkData h dp.toNat ((hm &&& 1#32) == 1#32) ((hp &&& 1#32) == 1#32) := by
      unfold lkLevelMkData; dsimp only; rw [ite_eq_left hgt, hhm, hhp]; rfl
    generalize lkLevelMkData h dp.toNat ((hm &&& 1#32) == 1#32) ((hp &&& 1#32) == 1#32) =
        res at hQ hres
    sym => fsteps; tactic => exact hres ▸ hQ
  · have hgt' : (0xFFFFFF#64 : BitVec 64).ult dp = false := by
      unfold BitVec.ult; unfold lkLevelMaxDepth at hgt; simp [hgt]
    have hres :
        (((h &&& 0xFFFFFFFF#64) ||| ((hm &&& 1#32).setWidth 64 <<< (32 : BitVec 64)) |||
          ((hp &&& 1#32).setWidth 64 <<< (33 : BitVec 64)) |||
          (dp <<< (40 : BitVec 64)))) =
        lkLevelMkData h dp.toNat ((hm &&& 1#32) == 1#32) ((hp &&& 1#32) == 1#32) := by
      unfold lkLevelMkData; dsimp only; rw [ite_eq_right hgt, hhm, hhp, hdp]; rfl
    generalize lkLevelMkData h dp.toNat ((hm &&& 1#32) == 1#32) ((hp &&& 1#32) == 1#32) =
        res at hQ hres
    sym => fsteps; tactic => exact hres ▸ hQ

theorem lk_level_zero_wp (Γ : Env) :
    ∀ xs m Q X, lkLevelZeroSpec xs m Q X → Func.wp Γ lk_level_zero.body xs m Q X := by
  dsimp [lk_level_zero]; rintro ⟨⟩ m Q X hQ; unfold Func.wp lk_level_zero_body
  dsimp only [lkLevelZeroSpec] at hQ; sym => fsteps

theorem lk_level_data_wp (Γ : Env) (hED : Γ.Has "lk_expr_data" lkExprDataSpec) :
    ∀ xs m Q X, lkLevelDataSpec xs m Q X → Func.wp Γ lk_level_data.body xs m Q X := by
  dsimp [lk_level_data]; rintro ⟨u, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_level_data_body
  dsimp only [lkLevelDataSpec] at hspec
  by_cases hsc : isTaggedScalar u = true
  · have hand := (isTaggedScalar_iff_and1_ne u).mp hsc
    rw [ite_eq_left hsc] at hspec; sym => fsteps
  · have hand0 := (isTaggedScalar_false_iff_and1_eq u).mp (Bool.eq_false_iff.mpr hsc)
    rw [ite_eq_right hsc] at hspec
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]; exact hspec

theorem lk_level_hash_wp (Γ : Env) (hLD : Γ.Has "lk_level_data" lkLevelDataSpec) :
    ∀ xs m Q X, lkLevelHashSpec xs m Q X → Func.wp Γ lk_level_hash.body xs m Q X := by
  dsimp [lk_level_hash]; rintro ⟨u, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_level_hash_body
  dsimp only [lkLevelHashSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
      refine lkLevelDataSpec_mono hspec ?_
      rintro ⟨d, ⟨⟩⟩ m' hQ; unfold lkLvlDataHash at hQ; sym => fsteps
where
  lkLevelDataSpec_mono {u : BitVec 64} {m : Mem 64} {Q1 Q2 : Tup Val [i64] → Mem 64 → Prop}
      {X1 X2} (h : lkLevelDataSpec (u, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
      lkLevelDataSpec (u, ()) m Q2 X2 := by
    dsimp only [lkLevelDataSpec] at h ⊢
    by_cases hsc : isTaggedScalar u = true
    · rw [ite_eq_left hsc] at h ⊢; exact himp _ _ h
    · rw [ite_eq_right hsc] at h ⊢
      rcases h with ⟨hdr, d, R, hm, hQ⟩; exact ⟨hdr, d, R, hm, himp _ _ hQ⟩

theorem lk_level_depth_wp (Γ : Env) (hLD : Γ.Has "lk_level_data" lkLevelDataSpec) :
    ∀ xs m Q X, lkLevelDepthSpec xs m Q X → Func.wp Γ lk_level_depth.body xs m Q X := by
  dsimp [lk_level_depth]; rintro ⟨u, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_level_depth_body
  dsimp only [lkLevelDepthSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
      refine lk_level_hash_wp.lkLevelDataSpec_mono hspec ?_
      rintro ⟨d, ⟨⟩⟩ m' hQ; sym => fsteps

theorem bv64_bit_to_u32 (d : BitVec 64) (s : Nat) :
    ((d >>> s) &&& 1#64).setWidth 32 = if (((d >>> s) &&& 1#64) == 1#64) then 1#32 else 0#32 := by
  have hlt : ((d >>> s) &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
  by_cases h1 : (d >>> s) &&& 1#64 = 1#64
  · simp [h1]
  · have h0 : (d >>> s) &&& 1#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have : ((d >>> s) &&& 1#64).toNat ≠ 1 := fun hz => h1 (BitVec.eq_of_toNat_eq hz)
      change ((d >>> s) &&& 1#64).toNat = 0; omega
    simp [h0]

theorem lk_level_has_mvar_wp (Γ : Env) (hLD : Γ.Has "lk_level_data" lkLevelDataSpec) :
    ∀ xs m Q X, lkLevelHasMVarSpec xs m Q X → Func.wp Γ lk_level_has_mvar.body xs m Q X := by
  dsimp [lk_level_has_mvar]; rintro ⟨u, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_level_has_mvar_body
  dsimp only [lkLevelHasMVarSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
      refine lk_level_hash_wp.lkLevelDataSpec_mono hspec ?_
      rintro ⟨d, ⟨⟩⟩ m' hQ; unfold lkLvlDataHasMVar at hQ
      sym =>
        fsteps
        tactic =>
          have h := bv64_bit_to_u32 d 32
          change Q ((((d >>> (32 : Nat)) &&& 1#64).setWidth 32), ()) m'
          rw [h]; exact hQ

theorem lk_level_has_param_wp (Γ : Env) (hLD : Γ.Has "lk_level_data" lkLevelDataSpec) :
    ∀ xs m Q X, lkLevelHasParamSpec xs m Q X → Func.wp Γ lk_level_has_param.body xs m Q X := by
  dsimp [lk_level_has_param]; rintro ⟨u, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_level_has_param_body
  dsimp only [lkLevelHasParamSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
      refine lk_level_hash_wp.lkLevelDataSpec_mono hspec ?_
      rintro ⟨d, ⟨⟩⟩ m' hQ; unfold lkLvlDataHasParam at hQ
      sym =>
        fsteps
        tactic =>
          have h := bv64_bit_to_u32 d 33
          change Q ((((d >>> (33 : Nat)) &&& 1#64).setWidth 32), ()) m'
          rw [h]; exact hQ

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
