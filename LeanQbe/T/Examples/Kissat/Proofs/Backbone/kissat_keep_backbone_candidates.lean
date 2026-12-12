/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_keep_backbone_candidates
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_keep_backbone_candidates`
(`Proofs.Backbone.kissat_keep_backbone_candidates`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Src.Backbone

private theorem bb_keep_idx4 (x : BitVec 64) (hx : 4 * x.toNat < 2 ^ 64) :
    x.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = x.toNat := by
  change x.toNat * 4 % 2 ^ 64 / 4 = x.toNat
  rw [Nat.mul_comm, Nat.mod_eq_of_lt hx]
  exact Nat.mul_div_right _ (by decide : 0 < 4)

private theorem bb_keep_lit_var_lt {ws1 fl : List (BitVec 32)} {cand_n : Nat}
    (hcands : ∀ j < cand_n, (ws1[j]?.getD 0#32).toNat / 2 < fl.length)
    {i : BitVec 64} (hi : i.toNat < cand_n) (hw_len : i.toNat < ws1.length)
    (hidx : i.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i.toNat) (hfl_lt : fl.length < 2 ^ 62) :
    let lit := ws1[i.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx]; omega)
    let lv := lit >>> BitVec.ofNat 32 1
    (BitVec.setWidth 64 lv).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 < fl.length := by
  intro lit lv
  have hget : lit = ws1[i.toNat]?.getD 0#32 := by
    dsimp only [lit]; rw [List.getElem?_eq_getElem hw_len, Option.getD_some]; congr 1
  have hlv : (BitVec.setWidth 64 lv).toNat = (ws1[i.toNat]?.getD 0#32).toNat / 2 := by
    dsimp only [lv]
    rw [bv32_setWidth64_toNat, hget]
    change ((ws1[i.toNat]?.getD 0#32) >>> (1 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hc := hcands i.toNat hi
  rw [bb_keep_idx4 _ (by rw [hlv]; omega), hlv]
  exact hc

/-- FrameCalc WP soundness proof for `kissat_keep_backbone_candidates`. -/
public theorem kissat_keep_backbone_candidates_wp (Γ : Env) :
    ∀ a m Q X, keepBackboneCandidatesSpec a m Q X →
      Func.wp Γ kissat_keep_backbone_candidates_body a m Q X := by
  rintro ⟨hp, cand_n, ⟨⟩⟩ m0 Q X ⟨h, fl, ws1, R, hok, hm0, hQ⟩
  have hcand_le : cand_n.toNat ≤ ws1.length := hok.cand_le
  have hws1_lt : ws1.length < 2 ^ 62 := hok.ws1_lt
  have hfl_lt : fl.length < 2 ^ 62 := hok.fl_lt
  have hcands_lt : ∀ j < cand_n.toNat, (ws1[j]?.getD 0#32).toNat / 2 < fl.length := hok.cands_lt
  let St1 := BitVec 64 × BitVec 64 × BitVec 64
  let Inv1 : St1 → Mem 64 → Prop := fun (_, _, i) m1 =>
    i.toNat ≤ cand_n.toNat ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.work_stk1 ws1 ⋆ R) m1
  unfold Func.wp kissat_keep_backbone_candidates_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (α := St1) (fun st => (st.1, st.2.1, st.2.2, ()))
        (fun st => cand_n.toNat - st.2.2.toNat) Inv1 ?_ ?_
      · intro _ hL1
        sym =>
          fsteps_nogrp
          ftactic => exact hL1 (0#64, 0#64, 0#64) m0 ⟨Nat.zero_le _, hm0⟩
      · rintro _ ⟨prio, rem, i⟩ m1 ⟨hi_le, hm1⟩ hL1
        rw [Blocks.get_here]
        have hi_idx : i.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i.toNat :=
          bb_keep_idx4 i (by omega)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i.toNat < cand_n.toNat := by assumption
              have hlv_idx := bb_keep_lit_var_lt hcands_lt hi_lt (by omega) hi_idx hfl_lt
              let J1Ty := BitVec 64 × BitVec 64
              let J1Inv : J1Ty → Mem 64 → Prop := fun _ m' =>
                (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆
                  array (t := i32) h.work_stk1 ws1 ⋆ R) m'
              refine wp_join_state (α := J1Ty) (fun st => (st.1, st.2, ())) J1Inv ?_ ?_
              · rintro _ ⟨p', r'⟩ m' hm'
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    exact hL1 (p', r', i + 1#64) m' (by dsimp only; rw [hi1]; omega)
                      ⟨by rw [hi1]; omega, hm'⟩
              · intro _ hJ1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_join_state (α := BitVec 32) (fun b => (b, ()))
                        (fun _ mb => (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆
                          array (t := i32) h.work_stk1 ws1 ⋆ R) mb) ?_ ?_
                      · rintro _ bit mb hmb
                        rw [Blocks.get_here]
                        refine wp_join_state (α := BitVec 64) (fun p => (p, ()))
                          (fun _ mb' => (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆
                            array (t := i32) h.work_stk1 ws1 ⋆ R) mb') ?_ ?_
                        · rintro _ prio' mb' hmb'
                          rw [Blocks.get_here]
                          exact hJ1 (prio', rem + 1#64) mb' hmb'
                        · intro _ hJprio
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hmb
                            · ftactic => exact hmb
                      · intro _ hJbit
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact hm1
                          · ftactic => exact hm1
                  · ftactic => exact hJ1 (prio, rem) m1 hm1
          · ftactic => exact hQ fl m1 rfl hm1
          · ftactic => exact hQ fl m1 rfl hm1
          · ftactic => exact hQ fl m1 rfl hm1
          · ftactic =>
              let St2 := BitVec 64 × List (BitVec 32)
              let Inv2 : St2 → Mem 64 → Prop := fun (j, fl') m2 =>
                fl'.length = fl.length ∧ j.toNat ≤ cand_n.toNat ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆
                  array (t := i32) h.work_stk1 ws1 ⋆ R) m2
              refine wp_while_state (α := St2) (fun st => (st.1, ()))
                (fun st => cand_n.toNat - st.1.toNat) Inv2 ?_ ?_
              · intro _ hL2
                sym =>
                  fsteps_nogrp
                  ftactic => exact hL2 (0#64, fl) m1 ⟨rfl, Nat.zero_le _, hm1⟩
              · rintro _ ⟨j, fl'⟩ m2 ⟨hfl'_l, hj_le, hm2⟩ hL2
                rw [Blocks.get_here]
                have hj_idx := bb_keep_idx4 j (by omega)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hj_lt : j.toNat < cand_n.toNat := by assumption
                      have hcands_lt' :
                          ∀ k < cand_n.toNat,
                            (ws1[k]?.getD 0#32).toNat / 2 < fl'.length := by
                        intro k hk; rw [hfl'_l]; exact hcands_lt k hk
                      have hlv_idx := bb_keep_lit_var_lt hcands_lt' hj_lt
                        (by omega) hj_idx (by omega)
                      refine wp_join0 (fun m'' => ∃ fl'' : List (BitVec 32),
                        fl''.length = fl.length ∧
                        (Eq (h.At hp) ⋆ (array (t := i32) h.flags fl'' ⋆
                          (array (t := i32) h.work_stk1 ws1 ⋆ R))) m'') ?_ ?_
                      · rintro _ m'' ⟨fl'', hfl''_l, hm''⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
                              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            exact hL2 (j + 1#64, fl'') m'' (by dsimp only; rw [hj1]; omega)
                              ⟨hfl''_l, by rw [hj1]; omega, by framecalc⟩
                      · intro _ hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine wp_join0 (fun m'' => ∃ fl'' : List (BitVec 32),
                                fl''.length = fl.length ∧
                                (Eq (h.At hp) ⋆ (array (t := i32) h.flags fl'' ⋆
                                  (array (t := i32) h.work_stk1 ws1 ⋆ R))) m'') ?_ ?_
                              · rintro _ m'' hm''
                                rw [Blocks.get_here]
                                exact hJ2 m'' hm''
                              · intro _ hJ2_in
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      apply Exists.intro; apply And.intro
                                      rotate_left
                                      · assumption
                                      · omega
                                  · ftactic =>
                                      apply Exists.intro; apply And.intro
                                      rotate_left
                                      · assumption
                                      · omega
                          · ftactic => exact ⟨fl', hfl'_l, by framecalc⟩
                  · ftactic => exact hQ fl' m2 hfl'_l hm2

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
