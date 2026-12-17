/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Extend.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_weaken_binary` (`Proofs.Extend.kissat_weaken_binary`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Extend

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Src.Extend
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem bv64_mul4_div4 {x : BitVec 64} (hx : x.toNat < 2 ^ 30) :
    (x * 4#64).toNat / 4 = x.toNat := by
  have hlt : x.toNat * 4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hx (by decide)) (by decide)
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hlt,
    Nat.mul_div_cancel _ (by decide)]

public theorem kissat_weaken_binary_wp (Γ : Env) :
    ∀ xs m Q X, weakenBinarySpec xs m Q X →
      Func.wp Γ kissat_weaken_binary_body xs m Q X := by
  rintro ⟨hp, blkLit, other, ⟨⟩⟩ m Q X ⟨h, vals, lvl, ext, R, hok, hm, hQ⟩
  have hmv := hok.mv_bound
  have hec := hok.ec_bound
  have hcv := hok.cv_le
  have hel := hok.el_le
  have hvl := hok.vals_len
  have hll := hok.lvl_len
  have hex := hok.ext_len
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_lt63_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt hcv hmv) (by decide))
  dsimp only [Func.wp, kissat_weaken_binary_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state_pure (ts := [.bool]) (α := Bool) (fun b => (b, ())) (fun _ => True)
        ?_ ?_
      · intro _ skip_ot _
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state_pure (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
              (fun need => need = if skip_ot then 1#64 else 2#64) ?_ ?_
            · intro _ need hneed
              have hneed_nat : need.toNat = if skip_ot then 1 else 2 := by
                rw [hneed]; cases skip_ot <;> rfl
              have hneed_pos : 0 < need.toNat := by
                rw [hneed_nat]; cases skip_ot <;> decide
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hQ false h.extend_len ext m rfl hel (fun _ _ => rfl) (by framecalc)
                · ftactic =>
                    have hfit : h.extend_len.toNat + need.toNat ≤ h.extend_cap.toNat := by
                      have hle : need.toNat ≤ (h.extend_cap - h.extend_len).toNat := by
                        apply Nat.le_of_not_lt; assumption
                      rw [bv64_sub_toNat hel] at hle
                      have hsum := Nat.add_le_add_left hle h.extend_len.toNat
                      rwa [Nat.add_sub_of_le hel] at hsum
                    have hi0 : h.extend_len.toNat < ext.length :=
                      hex ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hneed_pos) hfit
                    have hel30 : h.extend_len.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hel hec
                    have hel1_toNat : (h.extend_len + 1#64).toNat = h.extend_len.toNat + 1 :=
                      bv64_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right hel30 1) (by decide))
                    have hel1_30 : (h.extend_len + 1#64).toNat < 2 ^ 30 := by
                      rw [hel1_toNat]
                      exact Nat.lt_of_le_of_lt
                        (Nat.le_trans (Nat.add_le_add_left hneed_pos _) hfit) hec
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_state0 (α := List (BitVec 32))
                          (fun ext1 m1 =>
                            ext1.length = ext.length ∧
                            (∀ i < h.extend_len.toNat, ext1[i]? = ext[i]?) ∧
                            (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                              array (t := i32) h.level lvl ⋆
                              array (t := i32) h.extend_stk ext1 ⋆ R) m1)
                          ?_ ?_
                        · rintro _ ext1 m1 ⟨hext1, hpres, hm1⟩
                          sym =>
                            fsteps
                            ftactic =>
                              have hadd : (h.extend_len + need).toNat ≤ h.extend_cap.toNat := by
                                rw [bv64_add_toNat
                                  (Nat.lt_trans (Nat.lt_of_le_of_lt hfit hec) (by decide))]
                                exact hfit
                              refine hQ true (h.extend_len + need) ext1 _ hext1 hadd hpres ?_
                              framecalc
                        · intro Jw hJw
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine hJw
                                  (ext.set ((h.extend_len * 4#64).toNat / 4)
                                    ((blkLit &&& 0x7FFFFFFF#32) ||| 0x80000000#32))
                                  _ ⟨by simp [hex], ?_, ?_⟩
                                · intro i hi
                                  rw [List.getElem?_set_ne (by
                                    rw [bv64_mul4_div4 hel30]; exact Nat.ne_of_gt hi)]
                                · framecalc
                            · ftactic =>
                                refine hJw
                                  ((ext.set ((h.extend_len * 4#64).toNat / 4)
                                    ((blkLit &&& 0x7FFFFFFF#32) ||| 0x80000000#32)).set
                                    (((h.extend_len + 1#64) * 4#64).toNat / 4)
                                    (other &&& 0x7FFFFFFF#32))
                                  _ ⟨by simp [hex], ?_, ?_⟩
                                · intro i hi
                                  rw [List.getElem?_set_ne (by
                                      rw [bv64_mul4_div4 hel1_30, hel1_toNat]
                                      exact Nat.ne_of_gt (Nat.lt_succ_of_lt hi)),
                                    List.getElem?_set_ne (by
                                      rw [bv64_mul4_div4 hel30]; exact Nat.ne_of_gt hi)]
                                · framecalc
            · intro Jn hJn
              sym =>
                fsteps
                all_goals ftactic => first | exact hJn _ rfl | simp_all
      · intro Js hJs
        sym =>
          fsteps
          all_goals ftactic => first | exact hJs _ trivial | trivial

end LeanQbe.T.Examples.Kissat.Proofs.Extend
