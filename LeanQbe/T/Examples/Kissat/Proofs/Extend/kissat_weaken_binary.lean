/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_weaken_binary
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Extend.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_weaken_binary` (`Proofs.Extend.kissat_weaken_binary`)
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Extend

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Src.Extend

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
    bv64_shl1_toNat (by omega)
  unfold Func.wp kissat_weaken_binary_body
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
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hQ false h.extend_len ext m rfl hel (fun _ _ => rfl) (by framecalc)
                · ftactic =>
                    have hfit : h.extend_len.toNat + need.toNat ≤ h.extend_cap.toNat := by
                      have h1 : need.toNat ≤ (2 ^ 64 - h.extend_len.toNat + h.extend_cap.toNat) %
                          2 ^ 64 := Nat.not_lt.mp (by assumption)
                      rw [Nat.mod_eq_sub_mod (by omega)] at h1
                      rw [show 2 ^ 64 - h.extend_len.toNat + h.extend_cap.toNat - 2 ^ 64 =
                          h.extend_cap.toNat - h.extend_len.toNat by omega] at h1
                      rw [Nat.mod_eq_of_lt (by omega)] at h1
                      omega
                    have hi0 : h.extend_len.toNat < ext.length := by
                      rw [hex]; cases skip_ot <;> simp at hneed_nat <;> omega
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
                              refine hQ true (h.extend_len + need) ext1 _ hext1
                                (by bv_omega) hpres ?_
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
                                  rw [List.getElem?_set_ne (by bv_omega)]
                                · framecalc
                            · ftactic =>
                                refine hJw
                                  ((ext.set ((h.extend_len * 4#64).toNat / 4)
                                    ((blkLit &&& 0x7FFFFFFF#32) ||| 0x80000000#32)).set
                                    (((h.extend_len + 1#64) * 4#64).toNat / 4)
                                    (other &&& 0x7FFFFFFF#32))
                                  _ ⟨by simp [hex], ?_, ?_⟩
                                · intro i hi
                                  rw [List.getElem?_set_ne (by bv_omega),
                                    List.getElem?_set_ne (by bv_omega)]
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
