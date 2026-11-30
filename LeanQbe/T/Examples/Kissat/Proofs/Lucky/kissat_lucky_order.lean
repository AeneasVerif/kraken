/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky_order
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_lucky_order` (`Proofs.Lucky.kissat_lucky_order`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Lucky

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Src.Lucky

public theorem kissat_lucky_order_wp (Γ : Env) :
    ∀ a m Q X, luckyOrderSpec a m Q X →
      Func.wp Γ kissat_lucky_order_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ord, tmk, ext, R, hok, hm, hQ⟩
  have hmv_lt := hok.max_vars_lt
  have hec_lt := hok.extend_cap_lt
  unfold dimacsBound at hmv_lt hec_lt
  have hcv_le := hok.cur_vars_le
  have hord_len := hok.ord_len
  have hord_lt := hok.ord_lt
  have htmk_len := hok.tmk_len
  have htmk_lt := hok.tmk_lt
  have hext_len := hok.ext_len
  have hext_lt := hok.ext_lt
  let StateInv : Mem 64 → Prop := fun ml =>
    ∃ ord1 tmk1 : List (BitVec 32),
      ord1.length = ord.length ∧ tmk1.length = tmk.length ∧
      (Eq (h.At hp) ⋆ (array (t := i32) h.tarjan_reach ord1 ⋆
        (array (t := i32) h.tarjan_mark tmk1 ⋆ (array (t := i32) h.extend_stk ext ⋆ R)))) ml
  unfold Func.wp kissat_lucky_order_body
  dsimp only [LuckyOrderMem] at hm hQ
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [.bool, i64])
        (fun (has_perm, orig_mv, ()) m1 =>
          m = m1 ∧ (has_perm = true →
            orig_mv.toNat ≤ h.max_vars.toNat ∧
            1 + orig_mv.toNat ≤ h.extend_len.toNat ∧
            h.extend_len.toNat ≤ h.extend_cap.toNat)) ?_ ?_
      · rintro _ ⟨has_perm, orig_mv, ⟨⟩⟩ m1 ⟨rfl, hperm⟩
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              obtain ⟨homv_le, h1omv_le, hlen_le⟩ := hperm (by assumption)
              refine wp_loop_inv (ts := [i64])
                (fun (_, ()) ml => StateInv ml)
                (fun (e, ()) _ => orig_mv.toNat - e.toNat) ?_ ?_
              · intro _ hELoop
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨ord, tmk, rfl, rfl, by framecalc⟩
              · rintro _ ⟨e, ⟨⟩⟩ ml ⟨ord1, tmk1, hord1, htmk1, hm1⟩ hELoop
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have he_lt : e.toNat < orig_mv.toNat := by assumption
                      bv_omega
                  · ftactic =>
                      refine ⟨_, tmk1, ?_, htmk1, by assumption⟩
                      omega
                  · ftactic =>
                      refine wp_loop_inv (ts := [i64, i64])
                        (fun (_, _, ()) mp => StateInv mp)
                        (fun (_, p, ()) _ => h.extend_len.toNat - p.toNat) ?_ ?_
                      · intro _ hPLoop
                        sym =>
                          fsteps_nogrp
                          ftactic => exact ⟨ord1, tmk1, hord1, htmk1, hm1⟩
                      · rintro _ ⟨e_p, p, ⟨⟩⟩ mp ⟨ord2, tmk2, hord2, htmk2, hm2⟩ hPLoop
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hp_lt : p.toNat < h.extend_len.toNat := by assumption
                              have hp_ext : p.toNat < ext.length := by omega
                              refine wp_join_group (ts := [i64, i64])
                                (fun (_, p', ()) mx => p.toNat < p'.toNat ∧ StateInv mx) ?_ ?_
                              · rintro _ ⟨e_p', p', ⟨⟩⟩ mx ⟨hp_gt, hst_x⟩
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic => omega
                              · intro _ hPNext
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine wp_join_group (ts := [i64, i64])
                                        (fun (_, p', ()) mx =>
                                          p.toNat < p'.toNat ∧ StateInv mx) ?_ ?_
                                      · rintro _ ⟨_, p', ⟨⟩⟩ mx hres
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => exact hres
                                      · intro _ hPCompact
                                        refine wp_join_group (ts := [])
                                          (fun _ mx => StateInv mx) ?_ ?_
                                        · rintro _ ⟨⟩ mx hst_x
                                          rw [Blocks.get_here]; dsimp only
                                          sym =>
                                            fsteps_nogrp
                                            ftactic => exact ⟨by bv_omega, hst_x⟩
                                        · intro _ hPBad
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hidx_p :
                                                    p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                                      p.toNat := by omega
                                                have hidx_p_bv :
                                                    (p * 4#64).toNat / 4 = p.toNat := by
                                                  rw [BitVec.toNat_mul]
                                                  simp only [BitVec.toNat_ofNat]; omega
                                                simp only [hidx_p, hidx_p_bv] at *
                                                let head : BitVec 32 := ext[p.toNat]'hp_ext
                                                let ncv : BitVec 64 :=
                                                  (head &&& 0x3FFFFFFF#32).setWidth 64
                                                have hncv_lt : ncv.toNat < 2 ^ 30 := by
                                                  dsimp only [ncv]
                                                  rw [bv32_setWidth64_toNat]
                                                  exact bv32_and_cnt_lt head
                                                have hncv_le : ncv.toNat ≤ h.max_vars.toNat := by
                                                  have h1 : (head &&& 1073741823#32).toNat %
                                                      2 ^ 64 ≤ h.max_vars.toNat := by assumption
                                                  have hlt := (head &&& 1073741823#32).isLt
                                                  dsimp only [ncv]; rw [bv32_setWidth64_toNat]
                                                  omega
                                                have hp1ncv_eq :
                                                    (p + 1#64 + ncv).toNat =
                                                      p.toNat + 1 + ncv.toNat := by
                                                  bv_omega
                                                have hp1ncv_le :
                                                    p.toNat + 1 + ncv.toNat ≤
                                                      h.extend_len.toNat := by
                                                  have h1 :
                                                      (p.toNat + BitVec.toNat (1#64) +
                                                        (head &&& 1073741823#32).toNat) % 2 ^ 64 ≤
                                                      h.extend_len.toNat := by assumption
                                                  have hlt := (head &&& 1073741823#32).isLt
                                                  have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
                                                  rw [h1n] at h1
                                                  dsimp only [ncv] at hncv_le ⊢
                                                  rw [bv32_setWidth64_toNat] at hncv_le ⊢
                                                  omega
                                                refine wp_loop_inv (ts := [i64])
                                                  (fun _ mz => StateInv mz)
                                                  (fun (z, ()) _ => h.max_vars.toNat - z.toNat)
                                                  ?_ ?_
                                                · intro _ hZLoop
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic => exact ⟨ord2, tmk2, hord2, htmk2, hm2⟩
                                                · rintro _ ⟨z, ⟨⟩⟩ mz
                                                    ⟨ord3, tmk3, hord3, htmk3, hm3⟩ hZLoop
                                                  rw [Blocks.get_here]; dsimp only
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic => bv_omega
                                                    · ftactic =>
                                                        refine ⟨ord3, _, hord3, ?_, by assumption⟩
                                                        omega
                                                    · ftactic =>
                                                        refine wp_loop_inv (ts := [i64])
                                                          (fun _ mk => StateInv mk)
                                                          (fun (k, ()) _ => ncv.toNat - k.toNat)
                                                          ?_ ?_
                                                        · intro _ hKLoop
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              exact ⟨ord3, tmk3, hord3, htmk3, hm3⟩
                                                        · rintro _ ⟨k, ⟨⟩⟩ mk
                                                            ⟨ord4, tmk4, hord4, htmk4, hm4⟩ hKLoop
                                                          rw [Blocks.get_here]; dsimp only
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic =>
                                                                have hk_lt :
                                                                    k.toNat < ncv.toNat := by
                                                                  have h1 : k.toNat <
                                                                      (head &&& 1073741823#32).toNat
                                                                        % 2 ^ 64 := by assumption
                                                                  have hlt :=
                                                                    (head &&& 1073741823#32).isLt
                                                                  dsimp only [ncv]
                                                                  rw [bv32_setWidth64_toNat]
                                                                  omega
                                                                refine wp_join_group (ts := [])
                                                                  (fun _ m4 => StateInv m4) ?_ ?_
                                                                · rintro _ ⟨⟩ m4 hst4
                                                                  rw [Blocks.get_here]
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    ftactic => bv_omega
                                                                · intro _ hKNext
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    · ftactic =>
                                                                        refine ⟨ord4, _, hord4, ?_,
                                                                          by assumption⟩
                                                                        omega
                                                                    · ftactic =>
                                                                        exact ⟨ord4, tmk4, hord4,
                                                                          htmk4, hm4⟩
                                                            · ftactic =>
                                                                refine wp_loop_inv (ts := [i64])
                                                                  (fun _ me => StateInv me)
                                                                  (fun (e2, ()) _ =>
                                                                    orig_mv.toNat - e2.toNat) ?_ ?_
                                                                · intro _ hE2Loop
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    ftactic =>
                                                                      exact ⟨ord4, tmk4, hord4,
                                                                        htmk4, hm4⟩
                                                                · rintro _ ⟨e2, ⟨⟩⟩ me
                                                                    ⟨ord5, tmk5, hord5, htmk5, hm5⟩
                                                                    hE2Loop
                                                                  rw [Blocks.get_here]; dsimp only
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    · ftactic =>
                                                                        have he2_lt :
                                                                            e2.toNat <
                                                                              orig_mv.toNat := by
                                                                          assumption
                                                                        refine wp_join_group
                                                                          (ts := [i32])
                                                                          (fun _ mv => StateInv mv)
                                                                          ?_ ?_
                                                                        · rintro _ ⟨val, ⟨⟩⟩ mv
                                                                            ⟨ord6, tmk6, hord6,
                                                                              htmk6, hm6⟩
                                                                          rw [Blocks.get_here]
                                                                          dsimp only
                                                                          sym =>
                                                                            fsteps_nogrp
                                                                            · ftactic => bv_omega
                                                                            · ftactic =>
                                                                                refine ⟨_, tmk6,
                                                                                  ?_, htmk6,
                                                                                  by assumption⟩
                                                                                omega
                                                                        · intro _ hCur
                                                                          sym =>
                                                                            fsteps_nogrp
                                                                            all_goals ftactic =>
                                                                              exact ⟨ord5, tmk5,
                                                                                hord5, htmk5, hm5⟩
                                                                    · ftactic =>
                                                                        exact ⟨by bv_omega, ord5,
                                                                          tmk5, hord5, htmk5, hm5⟩
                                            all_goals ftactic =>
                                              exact ⟨ord2, tmk2, hord2, htmk2, hm2⟩
                                  · ftactic =>
                                      refine wp_loop_inv (ts := [i64])
                                        (fun (p1, ()) ms => p.toNat < p1.toNat ∧ StateInv ms)
                                        (fun (p1, ()) _ => h.extend_len.toNat - p1.toNat) ?_ ?_
                                      · intro _ hSkLoop
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            exact ⟨by bv_omega, ord2, tmk2, hord2, htmk2, hm2⟩
                                      · rintro _ ⟨p1, ⟨⟩⟩ ms
                                          ⟨hp_lt1, ord_s, tmk_s, hord_s, htmk_s, hm_s⟩ hSkLoop
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => bv_omega
                                          · ftactic =>
                                              exact ⟨by bv_omega, ord_s, tmk_s, hord_s, htmk_s,
                                                hm_s⟩
                                          · ftactic =>
                                              exact ⟨hp_lt1, ord_s, tmk_s, hord_s, htmk_s, hm_s⟩
                                          · ftactic =>
                                              exact ⟨hp_lt1, ord_s, tmk_s, hord_s, htmk_s, hm_s⟩
                          · ftactic =>
                              refine wp_loop_inv (ts := [i64])
                                (fun _ mz => StateInv mz)
                                (fun (z, ()) _ => h.cur_vars.toNat - z.toNat) ?_ ?_
                              · intro _ hZLoop
                                sym =>
                                  fsteps_nogrp
                                  ftactic => exact ⟨ord2, tmk2, hord2, htmk2, hm2⟩
                              · rintro _ ⟨z, ⟨⟩⟩ mz ⟨ord3, tmk3, hord3, htmk3, hm3⟩ hZLoop
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => bv_omega
                                  · ftactic =>
                                      refine ⟨ord3, _, hord3, ?_, by assumption⟩
                                      omega
                                  · ftactic =>
                                      refine wp_loop_inv (ts := [i64, i64])
                                        (fun (_, n, ()) md =>
                                          n.toNat ≤ h.cur_vars.toNat ∧ StateInv md)
                                        (fun (e3, _, ()) _ => orig_mv.toNat - e3.toNat) ?_ ?_
                                      · intro _ hDLoop
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            exact ⟨Nat.zero_le _, ord3, tmk3, hord3, htmk3, hm3⟩
                                      · rintro _ ⟨e3, n, ⟨⟩⟩ md
                                          ⟨hn_le, ord4, tmk4, hord4, htmk4, hm4⟩ hDLoop
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have he3_lt : e3.toNat < orig_mv.toNat := by
                                                assumption
                                              refine wp_join_group (ts := [i64])
                                                (fun (n', ()) mn =>
                                                  n'.toNat ≤ h.cur_vars.toNat ∧ StateInv mn) ?_ ?_
                                              · rintro _ ⟨n', ⟨⟩⟩ mn hst_n
                                                rw [Blocks.get_here]; dsimp only
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => bv_omega
                                                  · ftactic => exact hst_n
                                              · intro _ hDNext
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hn_lt : n.toNat < h.cur_vars.toNat := by
                                                        assumption
                                                      refine ⟨by bv_omega, _, _, ?_, ?_,
                                                        by assumption⟩ <;> omega
                                                  all_goals ftactic =>
                                                    exact ⟨hn_le, ord4, tmk4, hord4, htmk4, hm4⟩
                                          · ftactic =>
                                              refine wp_loop_inv (ts := [i64, i64])
                                                (fun (n2, _, ()) mv =>
                                                  n2.toNat ≤ h.cur_vars.toNat ∧ StateInv mv)
                                                (fun (_, v, ()) _ =>
                                                  h.cur_vars.toNat - v.toNat) ?_ ?_
                                              · intro _ hVLoop
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    exact ⟨hn_le, ord4, tmk4, hord4, htmk4, hm4⟩
                                              · rintro _ ⟨n2, v, ⟨⟩⟩ mv
                                                  ⟨hn2_le, ord5, tmk5, hord5, htmk5, hm5⟩ hVLoop
                                                rw [Blocks.get_here]; dsimp only
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hv_lt : v.toNat < h.cur_vars.toNat := by
                                                        assumption
                                                      refine wp_join_group (ts := [i64])
                                                        (fun (n', ()) mn =>
                                                          n'.toNat ≤ h.cur_vars.toNat ∧ StateInv mn)
                                                        ?_ ?_
                                                      · rintro _ ⟨n', ⟨⟩⟩ mn hst_n
                                                        rw [Blocks.get_here]; dsimp only
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic => bv_omega
                                                          · ftactic => exact hst_n
                                                      · intro _ hVNext
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              have hn2_lt :
                                                                  n2.toNat < h.cur_vars.toNat := by
                                                                assumption
                                                              refine ⟨by bv_omega, _, tmk5, ?_,
                                                                htmk5, by assumption⟩
                                                              omega
                                                          all_goals ftactic =>
                                                            exact ⟨hn2_le, ord5, tmk5, hord5,
                                                              htmk5, hm5⟩
                                                  · ftactic =>
                                                      exact hQ n2 ord5 tmk5 mv hord5 htmk5 hn2_le
                                                        (by framecalc)
          · ftactic =>
              refine wp_loop_inv (ts := [i64])
                (fun (_, ()) ml =>
                  ∃ ord1 : List (BitVec 32), ord1.length = ord.length ∧
                    (Eq (h.At hp) ⋆ (array (t := i32) h.tarjan_reach ord1 ⋆
                      (array (t := i32) h.tarjan_mark tmk ⋆
                        (array (t := i32) h.extend_stk ext ⋆ R)))) ml)
                (fun (v, ()) _ => h.cur_vars.toNat - v.toNat) ?_ ?_
              · intro _ hFLoop
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨ord, rfl, by framecalc⟩
              · rintro _ ⟨v, ⟨⟩⟩ ml ⟨ord1, hord1, hm1⟩ hFLoop
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hv_lt : v.toNat < h.cur_vars.toNat := by assumption
                      bv_omega
                  · ftactic =>
                      refine ⟨_, ?_, by assumption⟩
                      omega
                  · ftactic =>
                      exact hQ h.cur_vars ord1 tmk ml hord1 rfl (Nat.le_refl _) (by framecalc)
      · intro _ hPermJoin
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlen_le : h.extend_len.toNat ≤ h.extend_cap.toNat := by assumption
              have hlen_pos : 0 < h.extend_len.toNat := by
                have h1 : (0#64 : BitVec 64).toNat < h.extend_len.toNat := by assumption
                exact h1
              have h0_ext : 0 < ext.length := by omega
              sym =>
                fsteps
                · ftactic =>
                    refine ⟨rfl, fun _ => ⟨?_, ?_, hlen_le⟩⟩
                    · rw [bv32_setWidth64_toNat]
                      have h1 : (ext[0 / 4]'(by omega) &&& 536870911#32).toNat % 2 ^ 64 ≤
                          h.max_vars.toNat := by assumption
                      have hlt := (ext[0 / 4]'(by omega) &&& 536870911#32).isLt
                      rwa [Nat.mod_eq_of_lt (by omega)] at h1
                    · rw [bv32_setWidth64_toNat]
                      have h1 : (BitVec.toNat (1#64) +
                          (ext[0 / 4]'(by omega) &&& 536870911#32).toNat) % 2 ^ 64 ≤
                          h.extend_len.toNat := by assumption
                      have hlt := (ext[0 / 4]'(by omega) &&& 536870911#32).isLt
                      have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
                      rw [h1n, Nat.mod_eq_of_lt (by omega)] at h1
                      exact h1
                all_goals ftactic => exact ⟨rfl, fun hf => by cases hf⟩
          all_goals ftactic => exact ⟨rfl, fun hf => by cases hf⟩

end LeanQbe.T.Examples.Kissat.Proofs.Lucky
