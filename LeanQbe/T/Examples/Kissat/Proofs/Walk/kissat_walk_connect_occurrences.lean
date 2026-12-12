/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_connect_occurrences
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.ConnectLoop3Helpers
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_walk_connect_occurrences`
(`Proofs.Walk.kissat_walk_connect_occurrences`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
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

private def CMBox (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) (ws tmk trc scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  ConnectMem h hp vs R ws tmk trc scr m

private def CMScrArRest (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) (ws tmk trc : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i8) h.walk_vals vs.walk_vals ⋆
    array (t := i32) h.wsort ws ⋆
    array (t := i32) h.tarjan_mark tmk ⋆
    array (t := i32) h.tarjan_reach trc ⋆ R

private theorem cmBox_to_scr_ar {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {ws tmk trc scr : List (BitVec 32)} {m : Mem 64}
    (hm : CMBox h hp vs R ws tmk trc scr m) :
    (array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.arena vs.arena ⋆
      CMScrArRest h hp vs R ws tmk trc) m := by
  unfold CMBox ConnectMem at hm; unfold CMScrArRest; exact by framecalc using hm

public theorem kissat_walk_connect_occurrences_wp (Γ : Env) :
    ∀ a m Q X, walkConnectOccsSpec a m Q X →
      Func.wp Γ kissat_walk_connect_occurrences_body a m Q X := by
  rintro ⟨hp, ncl, ⟨⟩⟩ m Q X ⟨h, vs, R, hbd, hlen, hm, hQ⟩
  have hmx := hbd.dense.max_vars_lt; unfold dimacsBound at hmx
  have hac := hbd.dense.arena_cap_lt; unfold dimacsBound at hac
  have hwc := hbd.dense.wcap_lt; unfold dimacsBound at hwc
  have hsc := hbd.scratch_cap_lt; unfold dimacsBound at hsc
  have hcv_le := hbd.dense.cur_vars_le
  have hal_le := hbd.dense.arena_len_le
  have hal_lt : h.arena_len.toNat < 2 ^ 29 := by omega
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hwv_len : vs.walk_vals.length = 2 * h.max_vars.toNat := hlen .walk_vals (by decide)
  have hws_len : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  have htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlen .tarjan_mark (by decide)
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  simp only [walkConnectArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
  have hret0 : Q (0#64, ()) m := by
    refine hQ vs.wsort vs.tarjan_mark vs.tarjan_reach vs.scratch_buf 0#64 m
      rfl rfl rfl rfl (walkScrPrefixPres_refl _) (Nat.zero_le _) ?_
    simpa only [walkConnectArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] using hm
  obtain ⟨P_hdr, hm_hdr⟩ : ∃ P : Mem 64 → Prop, (Eq (h.At hp) ⋆ P) m :=
    ⟨_, by framecalc using hm⟩
  have hm0 : ConnectMem h hp vs R vs.wsort vs.tarjan_mark vs.tarjan_reach vs.scratch_buf m := by
    unfold ConnectMem; exact by framecalc using hm
  clear hm
  have hm_box : Unit → ConnectMem h hp vs R vs.wsort vs.tarjan_mark vs.tarjan_reach
      vs.scratch_buf m := fun () => hm0
  clear hm0
  sym =>
    fsteps_nogrp
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic =>
        clear hm_hdr P_hdr
        have hcv_pos : 0 < h.cur_vars.toNat := by
          have hne : h.cur_vars ≠ 0 := by assumption
          exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
        have h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := by
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
        have hncl_pos : 0 < ncl.toNat := by
          have hne : ncl ≠ 0 := by assumption
          exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
        have hncl_le : ncl.toNat ≤ h.scratch_cap.toNat := by omega
        have h5ncl : 2200 + 5 * ncl.toNat ≤ h.scratch_cap.toNat :=
          connect_5ncl_lt hsc (by assumption) hncl_le
        have hocc_cap := connect_rem_eq hsc h5ncl
        refine connect_loop1_wp (hp := hp) (R := R) hsc hal_lt hcv_le hal_le hncl_le h5ncl
          hvals_len har_len hwv_len htrc_len hscr_len h2cv (hm_box ()) ?_
        intro ulen _cb trc1 scr1 m1 htrc1 hscr1 hpre1 hulen_le hm1
        clear hm_box hret0
        have hsc_bv : BitVec.ofNat 64 h.scratch_cap.toNat = h.scratch_cap :=
          BitVec.eq_of_toNat_eq (by simp)
        have hocc_cap' := hocc_cap
        rw [hsc_bv] at hocc_cap'
        refine connect_loop2_hdr_wp (hp := hp) (R := R)
          hmx hsc hcv_le h5ncl hws_len htmk_len htrc_len htrc1 h2cv hocc_cap' hm1 ?_
        intro ws2 tmk2 trc2 m2 hws2 htmk2 htrc2 hm2
        clear hm1
        have hsh_ncl : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat := by
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
        refine wp_loop_inv
          (Inv := fun (cb, ()) m3 =>
            ∃ ws3 scr3, ws3.length = vs.wsort.length ∧ scr3.length = vs.scratch_buf.length ∧
              WalkScrPrefixPres vs.scratch_buf scr3 ∧ cb.toNat ≤ ncl.toNat ∧
              CMBox h hp vs R ws3 tmk2 trc2 scr3 m3)
          (μ := fun (cb, ()) _ => ncl.toNat - cb.toNat)
          (fun _ _ => by
            sym =>
              fsteps_nogrp
              ftactic => exact ⟨ws2, scr1, hws2, hscr1, hpre1, Nat.zero_le _, hm2⟩)
          (fun _ ⟨cb, ⟨⟩⟩ m3 ⟨ws3, scr3, hws3, hscr3, hpre3, hcb_le, hm3⟩ _ih3 => by
            clear hm2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hcb_lt : cb.toNat < ncl.toNat := by assumption
                  have hsh_cb : (cb <<< (1 : Nat)).toNat = 2 * cb.toNat := by
                    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
                    omega
                  have hcb1 : (cb + 1 : BitVec 64).toNat = cb.toNat + 1 := by
                    have : cb.toNat < 2 ^ 28 := by omega
                    bv_omega
                  have hscr_i0 : ((2200#64 + (cb <<< 1#64)) * 4#64).toNat / 4 < scr3.length := by
                    have : (cb <<< 1#64).toNat = 2 * cb.toNat := hsh_cb
                    bv_omega
                  have hscr_i1 : ((2200#64 + (cb <<< 1#64) + 1#64) * 4#64).toNat / 4 <
                      scr3.length := by
                    have : (cb <<< 1#64).toNat = 2 * cb.toNat := hsh_cb
                    bv_omega
                  have hm3_ld := cmBox_to_scr_ar hm3
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      clear hm3_ld
                      refine wp_join0
                        (fun m4 => ∃ ws4 scr4, ws4.length = vs.wsort.length ∧
                          scr4.length = vs.scratch_buf.length ∧
                          WalkScrPrefixPres vs.scratch_buf scr4 ∧
                          CMBox h hp vs R ws4 tmk2 trc2 scr4 m4) ?_ ?_
                      · rintro _ m4 ⟨ws4, scr4, hws4, hscr4, hpre4, hm4⟩
                        clear hm3
                        sym =>
                          fsteps_nogrp
                          · ftactic => bv_omega
                          · ftactic => exact ⟨ws4, scr4, hws4, hscr4, hpre4, by omega, hm4⟩
                      · intro _ hJs_c
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact connect_loop3_bin_wp hmx hsc hcv_le h5ncl hvals_len hws_len
                                hws3 htmk_len htmk2 htrc_len htrc2 hscr_len hscr3 h2cv hpre3 hm3
                                fun ws4 scr4 m4 hws4 hscr4 hpre4 hm4 =>
                                  hJs_c m4 ⟨ws4, scr4, hws4, hscr4, hpre4, hm4⟩
                          · ftactic =>
                              refine wp_join0
                                (fun m4 => ∃ ws4 scr4, ws4.length = vs.wsort.length ∧
                                  scr4.length = vs.scratch_buf.length ∧
                                  WalkScrPrefixPres vs.scratch_buf scr4 ∧
                                  CMBox h hp vs R ws4 tmk2 trc2 scr4 m4) ?_ ?_
                              · rintro _ m4 ⟨ws4, scr4, hws4, hscr4, hpre4, hm4⟩
                                clear hm3
                                sym =>
                                  fsteps_nogrp
                                  ftactic => exact ⟨ws4, scr4, hws4, hscr4, hpre4, hm4⟩
                              · intro _ hJs_lg
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hidx0 : (2200 + (cb <<< 1).toNat) % 2 ^ 64 *
                                          (4 % 2 ^ 64) % 2 ^ 64 / 4 = 2200 + 2 * cb.toNat := by
                                        rw [hsh_cb, Nat.mod_eq_of_lt (by omega),
                                          show (4 % 2 ^ 64) = 4 from rfl,
                                          Nat.mod_eq_of_lt (by omega),
                                          Nat.mul_div_cancel _ (by omega)]
                                      have hidx0' : ((2200#64 + (cb <<< (1 : Nat))) *
                                          4#64).toNat / 4 = 2200 + 2 * cb.toNat := by
                                        bv_omega
                                      have hw0_in : 2200 + 2 * cb.toNat < scr3.length := by omega
                                      have hw0_in_raw : (2200 + (cb <<< 1).toNat) % 2 ^ 64 *
                                          (4 % 2 ^ 64) % 2 ^ 64 / 4 < scr3.length := by
                                        rw [hidx0]; exact hw0_in
                                      let w0 := scr3[2200 + 2 * cb.toNat]'hw0_in
                                      have hw0 := w0.isLt
                                      have hw0_raw : scr3[2200 + 2 * cb.toNat]'hw0_in =
                                          scr3[(2200 + (cb <<< 1).toNat) % 2 ^ 64 *
                                            (4 % 2 ^ 64) % 2 ^ 64 / 4]'hw0_in_raw := by
                                        congr 1; exact hidx0.symm
                                      have hc1 : (w0.toNat + 3) % 2 ^ 64 ≤
                                          h.arena_len.toNat := by
                                        dsimp only [w0]
                                        rw [hw0_raw,
                                          ← show BitVec.toNat (3 : BitVec 64) = 3 from rfl]
                                        assumption
                                      have hw0_3_le : w0.toNat + 3 ≤ h.arena_len.toNat := by
                                        rwa [Nat.mod_eq_of_lt (by omega)] at hc1
                                      have hw0_64 : (w0.setWidth 64).toNat = w0.toNat := by
                                        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                                      have har_c : (w0.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) %
                                          2 ^ 64 / 4 < vs.arena.length := by
                                        rw [Nat.mod_eq_of_lt (by omega),
                                          show (4 % 2 ^ 64) = 4 from rfl,
                                          Nat.mod_eq_of_lt (by omega),
                                          Nat.mul_div_cancel _ (by omega)]
                                        omega
                                      have har_idx : ((w0.setWidth 64 + 2#64) * 4#64).toNat / 4 =
                                          (w0.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                                          4 := by
                                        bv_omega
                                      have hw_eq : scr3[((2200#64 + (cb <<< (1 : Nat))) *
                                          4#64).toNat / 4]'(by rw [hidx0']; exact hw0_in) =
                                          w0 := by
                                        dsimp only [w0]; congr 1
                                      have har_load : (((scr3[((2200#64 +
                                          (cb <<< (1 : Nat))) * 4#64).toNat / 4]'(by
                                            rw [hidx0']; exact hw0_in)).setWidth 64 + 2#64) *
                                          4#64).toNat / 4 < vs.arena.length := by
                                        rw [hw_eq, har_idx]; exact har_c
                                      have hm3_ld2 := cmBox_to_scr_ar hm3
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          clear hm3_ld2
                                          refine wp_join0
                                            (fun m4 => ∃ ws4 scr4, ws4.length = vs.wsort.length ∧
                                              scr4.length = vs.scratch_buf.length ∧
                                              WalkScrPrefixPres vs.scratch_buf scr4 ∧
                                              CMBox h hp vs R ws4 tmk2 trc2 scr4 m4) ?_ ?_
                                          · rintro _ m4 ⟨ws4, scr4, hws4, hscr4, hpre4, hm4⟩
                                            clear hm3
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                exact ⟨ws4, scr4, hws4, hscr4, hpre4, hm4⟩
                                          · intro _ hJs_in
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  let csz := vs.arena[(w0.toNat + 2) % 2 ^ 64 *
                                                    (4 % 2 ^ 64) % 2 ^ 64 / 4]'har_c
                                                  have hcw := csz.isLt
                                                  have hcsz_raw : vs.arena[(w0.toNat + 2) % 2 ^ 64
                                                      * (4 % 2 ^ 64) % 2 ^ 64 / 4]'har_c =
                                                      vs.arena[(scr3[(2200 + (cb <<< 1).toNat) %
                                                        2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                                                        4].toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) %
                                                        2 ^ 64 / 4]'(by
                                                          dsimp only [w0] at har_c
                                                          rwa [hw0_raw] at har_c) := by
                                                    congr 2; dsimp only [w0]; rw [hw0_raw]
                                                  have hc0 : (w0.toNat + 3 + csz.toNat) % 2 ^ 64 ≤
                                                      h.arena_len.toNat := by
                                                    have har_in_raw : ((scr3[(2200 +
                                                        (cb <<< 1).toNat) % 2 ^ 64 *
                                                        (4 % 2 ^ 64) % 2 ^ 64 /
                                                        4]'hw0_in_raw).toNat + 2) % 2 ^ 64 *
                                                        (4 % 2 ^ 64) % 2 ^ 64 / 4 <
                                                        vs.arena.length := by
                                                      dsimp only [w0] at har_c
                                                      rwa [hw0_raw] at har_c
                                                    have hraw_end : ((scr3[(2200 +
                                                        (cb <<< 1).toNat) % 2 ^ 64 *
                                                        (4 % 2 ^ 64) % 2 ^ 64 /
                                                        4]'hw0_in_raw).toNat +
                                                        BitVec.toNat (3 : BitVec 64) +
                                                        (vs.arena[((scr3[(2200 +
                                                          (cb <<< 1).toNat) % 2 ^ 64 *
                                                          (4 % 2 ^ 64) % 2 ^ 64 /
                                                          4]'hw0_in_raw).toNat + 2) % 2 ^ 64 *
                                                          (4 % 2 ^ 64) % 2 ^ 64 /
                                                          4]'har_in_raw).toNat) % 2 ^ 64 ≤
                                                        h.arena_len.toNat := by
                                                      assumption
                                                    have hw0_nat : scr3[(2200 + (cb <<< 1).toNat)
                                                        % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                                                        4]'hw0_in_raw = w0 :=
                                                      hw0_raw.symm
                                                    have hcsz_nat : (vs.arena[((scr3[(2200 +
                                                        (cb <<< 1).toNat) % 2 ^ 64 *
                                                        (4 % 2 ^ 64) % 2 ^ 64 /
                                                        4]'hw0_in_raw).toNat + 2) % 2 ^ 64 *
                                                        (4 % 2 ^ 64) % 2 ^ 64 /
                                                        4]'har_in_raw).toNat = csz.toNat :=
                                                      congrArg BitVec.toNat hcsz_raw.symm
                                                    have hw0_nat' : (scr3[(2200 +
                                                        (cb <<< 1).toNat) % 2 ^ 64 *
                                                        (4 % 2 ^ 64) % 2 ^ 64 /
                                                        4]'hw0_in_raw).toNat = w0.toNat :=
                                                      congrArg BitVec.toNat hw0_nat
                                                    have h3 :=
                                                      show BitVec.toNat (3 : BitVec 64) = 3 from
                                                        rfl
                                                    rw [hcsz_nat, hw0_nat', h3] at hraw_end
                                                    exact hraw_end
                                                  have hwend_nat : w0.toNat + 3 + csz.toNat ≤
                                                      h.arena_len.toNat := by
                                                    rwa [Nat.mod_eq_of_lt (by omega)] at hc0
                                                  have hcsz_64 : (csz.setWidth 64).toNat =
                                                      csz.toNat := by
                                                    rw [BitVec.toNat_setWidth,
                                                      Nat.mod_eq_of_lt (by omega)]
                                                  have ha_eq : vs.arena[((w0.setWidth 64 + 2#64) *
                                                      4#64).toNat / 4]'(by
                                                        rw [har_idx]; exact har_c) = csz := by
                                                    dsimp only [csz]; congr 1
                                                  have ha_eq2 : vs.arena[(((scr3[((2200#64 +
                                                      (cb <<< (1 : Nat))) * 4#64).toNat / 4]'(by
                                                        rw [hidx0']; exact hw0_in)).setWidth 64 +
                                                      2#64) * 4#64).toNat / 4]'(by
                                                        rw [hw_eq, har_idx]; exact har_c) =
                                                      csz := by
                                                    rw [← ha_eq]; congr 2; rw [hw_eq]
                                                  have hwend : ((scr3[((2200#64 +
                                                      (cb <<< (1 : Nat))) * 4#64).toNat / 4]'(by
                                                        rw [hidx0']; exact hw0_in)).setWidth 64 +
                                                      3#64 +
                                                      (vs.arena[(((scr3[((2200#64 +
                                                        (cb <<< (1 : Nat))) * 4#64).toNat / 4]'(by
                                                          rw [hidx0']; exact hw0_in)).setWidth 64
                                                        + 2#64) * 4#64).toNat / 4]'(by
                                                          rw [hw_eq, har_idx]; exact har_c)
                                                      ).setWidth 64).toNat ≤
                                                        h.arena_len.toNat := by
                                                    rw [ha_eq2, hw_eq, BitVec.toNat_add,
                                                      BitVec.toNat_add, hw0_64, hcsz_64,
                                                      show (3#64 : BitVec 64).toNat = 3 from rfl,
                                                      Nat.mod_eq_of_lt (by omega),
                                                      Nat.mod_eq_of_lt (by omega)]
                                                    exact hwend_nat
                                                  exact connect_loop3_j_wp hmx hsc hcv_le hal_lt
                                                    h5ncl hvals_len har_len hal_le hws_len hws3
                                                    htmk_len htmk2 htrc_len htrc2 hscr_len hscr3
                                                    hwend h2cv hpre3 hm3
                                                    fun ws4 scr4 m4 hws4 hscr4 hpre4 hm4 =>
                                                      hJs_in m4 ⟨ws4, scr4, hws4, hscr4, hpre4,
                                                        hm4⟩
                                              · ftactic =>
                                                  exact ⟨ws3, scr3, hws3, hscr3, hpre3, hm3⟩
                                              · ftactic =>
                                                  exact ⟨ws3, scr3, hws3, hscr3, hpre3, hm3⟩
                                  · ftactic => exact ⟨ws3, scr3, hws3, hscr3, hpre3, hm3⟩
              · ftactic =>
                  unfold CMBox ConnectMem at hm3
                  refine hQ ws3 tmk2 trc2 scr3 ulen m3 hws3 htmk2 htrc2 hscr3 hpre3 hulen_le ?_
                  simp only [walkConnectArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
                  exact by framecalc using hm3)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
