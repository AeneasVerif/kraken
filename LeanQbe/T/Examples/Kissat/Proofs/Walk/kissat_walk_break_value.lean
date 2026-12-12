/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_break_value
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Basic
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_walk_break_value` (`Proofs.Walk.kissat_walk_break_value`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk

public theorem kissat_walk_break_value_wp (Γ : Env) :
    ∀ a m Q X, walkBreakValueSpec a m Q X →
      Func.wp Γ kissat_walk_break_value_body a m Q X := by
  rintro ⟨hp, not_lit, ncl, ⟨⟩⟩ m Q X ⟨h, vs, R, hmx, hsc_lt, hlen, hm, hQ⟩
  unfold dimacsBound at hmx hsc_lt
  have htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat :=
    hlen .tarjan_mark (by decide)
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat :=
    hlen .tarjan_reach (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
    hlen .scratch_buf (by decide)
  have hret : ∀ r : BitVec 32, Q (r, ()) m := fun r => hQ r m hm
  clear hQ
  simp only [walkBreakArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
  have hm_box : Unit →
      (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        (Eq (h.At hp) ⋆ R)) m := fun () => by framecalc using hm
  obtain ⟨P_hdr, hm_hdr⟩ : ∃ P : Mem 64 → Prop, (Eq (h.At hp) ⋆ P) m :=
    ⟨array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R, by framecalc using hm⟩
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hm_hdr P_hdr
      have hoff_in : not_lit.toNat < vs.tarjan_mark.length := by omega
      have htrc_in : not_lit.toNat < vs.tarjan_reach.length := by omega
      have hm_tr := hm_box ()
      sym =>
        fsteps_nogrp
        ftactic =>
          clear hm_tr
          have hsub1 : (2 ^ 64 - (2200 + 5 * ncl.toNat) + h.scratch_cap.toNat) % 2 ^ 64 =
              h.scratch_cap.toNat - (2200 + 5 * ncl.toNat) := by omega
          have hoff_bd : vs.tarjan_mark[not_lit.toNat].toNat ≤
              h.scratch_cap.toNat - (2200 + 5 * ncl.toNat) := by omega
          obtain ⟨R_scr, hm_scr⟩ :
              ∃ R_scr : Mem 64 → Prop,
                (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R_scr) m :=
            ⟨_, by have hb := hm_box (); exact by framecalc using hb⟩
          clear hm_box
          refine wp_join_group (fun (len, ()) m0 =>
              m0 = m ∧
              len.toNat ≤ h.scratch_cap.toNat - (2200 + 5 * ncl.toNat) -
                vs.tarjan_mark[not_lit.toNat].toNat)
            (fun _ ⟨len, ⟨⟩⟩ m0 ⟨hm0, hlen_bd⟩ => by
              rw [hm0]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_inv
                    (Inv := fun (k, _, ()) mL =>
                      mL = m ∧ k.toNat ≤ len.toNat)
                    (μ := fun (k, _, ()) _ => len.toNat - k.toNat)
                    (fun _ _ => by
                      sym => fsteps_nogrp; ftactic => exact ⟨rfl, Nat.zero_le _⟩)
                    (fun _ ⟨k, brk, ⟨⟩⟩ mL ⟨hmL, hk_le⟩ _ih => by
                      rw [hmL]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hk_lt : k.toNat < len.toNat := by assumption
                          have hocc_lt : 2200 + 5 * ncl.toNat +
                              vs.tarjan_mark[not_lit.toNat].toNat + k.toNat <
                              vs.scratch_buf.length := by omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group
                                (fun _ m1 => m1 = m)
                                (fun _ ⟨brk1, ⟨⟩⟩ m1 hm1 => by
                                  rw [hm1]
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hk1 : (k + 1 : BitVec 64).toNat = k.toNat + 1 :=
                                          bv64_add1_lt hk_lt (by omega)
                                        rw [hk1]; omega
                                    · ftactic =>
                                        have hk1 : (k + 1 : BitVec 64).toNat = k.toNat + 1 :=
                                          bv64_add1_lt hk_lt (by omega)
                                        exact ⟨rfl, by rw [hk1]; omega⟩)
                                (fun _ _ => by
                                  sym =>
                                    fsteps_nogrp <;> ftactic => rfl)))
            (fun _ _ => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hsub : (h.scratch_cap - (2200 + 5 * ncl) -
                        vs.tarjan_mark[not_lit.toNat].setWidth 64).toNat =
                        h.scratch_cap.toNat - (2200 + 5 * ncl.toNat) -
                        vs.tarjan_mark[not_lit.toNat].toNat := by bv_omega
                    exact ⟨rfl, by rw [hsub]; exact Nat.le_refl _⟩
                · ftactic =>
                    have hsub2 : (2 ^ 64 - vs.tarjan_mark[not_lit.toNat].toNat +
                        (2 ^ 64 - (2200 + 5 * ncl.toNat) + h.scratch_cap.toNat)) % 2 ^ 64 =
                        h.scratch_cap.toNat - (2200 + 5 * ncl.toNat) -
                        vs.tarjan_mark[not_lit.toNat].toNat := by omega
                    have hwid : (BitVec.setWidth 64 vs.tarjan_reach[not_lit.toNat]).toNat =
                        vs.tarjan_reach[not_lit.toNat].toNat := by bv_omega
                    exact ⟨rfl, by omega⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
