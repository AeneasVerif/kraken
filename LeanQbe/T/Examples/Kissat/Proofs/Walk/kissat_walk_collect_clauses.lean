/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_collect_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.CollectHelpers
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_walk_collect_clauses` (`Proofs.Walk.kissat_walk_collect_clauses`)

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
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk

private def ColBox (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  CollectMem h hp vs R h.arena_garbage h.num_irred vs.arena scr m

private def ColVwvRest (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) (scr : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (((h.set_arena_garbage h.arena_garbage).set_num_irred h.num_irred).At hp) ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆
    array (t := i32) h.arena vs.arena ⋆
    array (t := i32) h.scratch_buf scr ⋆ R

private theorem colBox_to_vwv {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {scr : List (BitVec 32)} {m : Mem 64}
    (hm : ColBox h hp vs R scr m) :
    (array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      ColVwvRest h hp vs R scr) m := by
  unfold ColBox CollectMem at hm; unfold ColVwvRest; exact by framecalc using hm

public theorem kissat_walk_collect_clauses_wp (Γ : Env)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ a m Q X, walkCollectClausesSpec a m Q X →
      Func.wp Γ kissat_walk_collect_clauses_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hbd, hlen, hm, hQ⟩
  have hmx := hbd.dense.max_vars_lt; unfold dimacsBound at hmx
  have hac := hbd.dense.arena_cap_lt; unfold dimacsBound at hac
  have hwc := hbd.dense.wcap_lt; unfold dimacsBound at hwc
  have hsc := hbd.scratch_cap_lt; unfold dimacsBound at hsc
  have hcv_le := hbd.dense.cur_vars_le
  have hal_le := hbd.dense.arena_len_le
  have hwl_le := hbd.dense.wlen_le
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have h_agn_eq : (h.set_arena_garbage h.arena_garbage).set_num_irred h.num_irred = h := by
    cases h; rfl
  simp only [walkCollectArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
  have hret0 : Q (0#64, ()) m := by
    refine hQ h.arena_garbage h.num_irred vs.arena vs.scratch_buf 0#64 m rfl rfl rfl
      arenaRefsGarbPerm_refl (fun _ hh => hh) (fun _ hw => hw) (fun hn => hn) (fun hs => hs) ?_
    rw [h_agn_eq]
    simpa only [walkCollectArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] using hm
  have hm0_box : Unit → ColBox h hp vs R vs.scratch_buf m := fun () => by
    unfold ColBox CollectMem; rw [h_agn_eq]; exact by framecalc using hm
  obtain ⟨P_hdr, hm_hdr⟩ : ∃ P : Mem 64 → Prop, (Eq (h.At hp) ⋆ P) m :=
    ⟨_, by framecalc using hm⟩
  clear hm
  sym =>
    fsteps_nogrp
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic =>
        clear hm_hdr P_hdr hret0
        have hcv_pos : 0 < h.cur_vars.toNat := by
          have hne : h.cur_vars ≠ 0 := by assumption
          exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
        have h2300 : 2300 ≤ h.scratch_cap.toNat := by
          have hc2 : ¬ h.scratch_cap.toNat < (2300#64 : BitVec 64).toNat := by assumption
          simp only [BitVec.toNat_ofNat] at hc2; omega
        have h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := by
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
        refine wp_loop_inv
          (Inv := fun (ncl, tot, full, lit0, ()) mL =>
            ∃ scrL, scrL.length = vs.scratch_buf.length ∧
              lit0.toNat ≤ 2 * h.cur_vars.toNat ∧
              CollectFit h ncl tot full ∧
              ColBox h hp vs R scrL mL)
          (μ := fun (_, _, full, lit0, ()) _ =>
            (if full then 0 else 1) + (2 * h.cur_vars.toNat - lit0.toNat))
          (fun _ _ => by
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ⟨vs.scratch_buf, rfl, Nat.zero_le _,
                  fun _ => ⟨by simp, by simp, by simp; omega⟩, hm0_box ()⟩)
          (fun _ ⟨ncl, tot, full, lit0, ⟨⟩⟩ mL ⟨scrL, hscrL, hlit_le, hok, hmL⟩ ih => by
            clear hm0_box
            rw [Blocks.get_here]
            refine wp_join0
              (fun mE => ∃ scrE, scrE.length = vs.scratch_buf.length ∧
                CollectFit h ncl tot full ∧
                ColBox h hp vs R scrE mE)
              (fun _ mE ⟨scrE, hscrE, hokE, hmE⟩ => by
                clear hlit_le ih hmL hscrL scrL
                refine collect_arena_loop_wp Γ hArenaNext ?_ hac hsc hal_le hcv_le
                  hvals_len har_len hscr_len h2cv hscrE hokE hmE
                intro ag' ni' ar' scr' r m' _h' har' hscr' hpres hm'
                exact hQ ag' ni' ar' scr' r m' har' hscr' hpres.refs_eq hpres.perm
                  hpres.clauses (fun F_cur => hpres.watches F_cur _ _ _) hpres.nodup hpres.srch hm')
              (fun _ _ => by
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨scrL, hscrL, hok, hmL⟩
                  · ftactic =>
                      have hlit_lt : lit0.toNat < 2 * h.cur_vars.toNat := by
                        have hlt0 : lit0.toNat < (h.cur_vars <<< (1 : Nat)).toNat := by assumption
                        omega
                      have hfull_f : full = false := by
                        cases full
                        · rfl
                        · exact absurd (by assumption : (true : Bool) = false) (by decide)
                      obtain ⟨hncl, htot, hfit⟩ := hok hfull_f
                      have hlit_vals : lit0.toNat < vs.values.length := by omega
                      refine wp_join_group
                        (fun (ncl', tot', full', ()) mN =>
                          ∃ scrN, scrN.length = vs.scratch_buf.length ∧
                            CollectFit h ncl' tot' full' ∧
                            ColBox h hp vs R scrN mN)
                        (fun _ ⟨ncl', tot', full', ⟨⟩⟩ mN ⟨scrN, hscrN, hokN, hmN⟩ => by
                          clear hmL
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hlit1 : (lit0 + 1 : BitVec 64).toNat = lit0.toNat + 1 :=
                                  bv64_add1_lt hlit_lt (by omega)
                                rw [hlit1, hfull_f]
                                cases full' <;> simp <;> omega
                            · ftactic =>
                                have hlit1 : (lit0 + 1 : BitVec 64).toNat = lit0.toNat + 1 :=
                                  bv64_add1_lt hlit_lt (by omega)
                                exact ⟨scrN, hscrN, by rw [hlit1]; omega, hokN, hmN⟩)
                        (fun _ _ => by
                          have h2l0 : 2 * lit0.toNat < vs.watch_vec.length := by omega
                          have h2l01 : 2 * lit0.toNat + 1 < vs.watch_vec.length := by omega
                          have hmL_vw := colBox_to_vwv hmL
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    clear hmL_vw
                                    refine wp_join_group
                                      (fun (ncl1, tot1, full1, ()) m1 =>
                                        ∃ scr1, scr1.length = vs.scratch_buf.length ∧
                                          CollectFit h ncl1 tot1 full1 ∧
                                          ColBox h hp vs R scr1 m1)
                                      (fun _ ⟨ncl1, tot1, full1, ⟨⟩⟩ m1 h1 => by
                                        clear hmL
                                        sym => fsteps_nogrp; ftactic => exact h1)
                                      (fun _ hJs1 => by
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hsh_l0 :
                                                  (lit0 <<< (1 : Nat)).toNat = 2 * lit0.toNat := by
                                                rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                                                  Nat.mod_eq_of_lt (by omega)]; omega
                                              have hidx_wv : (lit0 <<< (1 : Nat)).toNat *
                                                  (4 % 2 ^ 64) % 2 ^ 64 / 4 <
                                                    vs.watch_vec.length := by
                                                rw [hsh_l0]; omega
                                              have hidx2_wv : ((lit0 <<< (1 : Nat)).toNat + 1) %
                                                  2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 <
                                                    vs.watch_vec.length := by
                                                rw [hsh_l0]; omega
                                              let offv := vs.watch_vec[(lit0 <<< (1 : Nat)).toNat *
                                                (4 % 2 ^ 64) % 2 ^ 64 / 4]'hidx_wv
                                              let szv :=
                                                vs.watch_vec[((lit0 <<< (1 : Nat)).toNat + 1) %
                                                  2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hidx2_wv
                                              have hlt1 := offv.isLt; have hlt2 := szv.isLt
                                              have h_off0 :
                                                  offv.toNat % 2 ^ 64 ≤ h.wlen.toNat := by
                                                assumption
                                              have h_off_m : offv.toNat % 2 ^ 64 = offv.toNat :=
                                                Nat.mod_eq_of_lt (by omega)
                                              have h_off : offv.toNat ≤ h.wlen.toNat := by
                                                rwa [h_off_m] at h_off0
                                              have h_sz0 : szv.toNat % 2 ^ 64 ≤
                                                  (2 ^ 64 - offv.toNat % 2 ^ 64 + h.wlen.toNat) %
                                                    2 ^ 64 := by
                                                assumption
                                              have h_sz_m : szv.toNat % 2 ^ 64 = szv.toNat :=
                                                Nat.mod_eq_of_lt (by omega)
                                              have h_end_le :
                                                  (offv.setWidth 64 + szv.setWidth 64).toNat ≤
                                                    h.wlen.toNat := by
                                                simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
                                                rw [h_off_m, h_sz_m] at h_sz0 ⊢
                                                rw [Nat.mod_eq_of_lt (by omega)]; omega
                                              have hoff_le_we :
                                                  (offv.setWidth 64).toNat ≤
                                                    (offv.setWidth 64 + szv.setWidth 64).toNat := by
                                                simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
                                                rw [h_off_m, h_sz_m]
                                                rw [Nat.mod_eq_of_lt (by omega)]; omega
                                              exact collect_watch_k_wp h_end_le hoff_le_we hlit_lt
                                                (by omega) hsc hwl_le hcv_le hvals_len hws_len
                                                hscr_len h2cv hscrL hok hmL
                                                (fun ncl' tot' full' m' hh =>
                                                  hJs1 (ncl', tot', full', ()) m' hh)
                                          · ftactic => exact ⟨scrL, hscrL, hok, hmL⟩
                                          · ftactic => exact ⟨scrL, hscrL, hok, hmL⟩)
                            · ftactic => clear hmL_vw; exact ⟨scrL, hscrL, hok, hmL⟩)
                  · ftactic => exact ⟨scrL, hscrL, hok, hmL⟩))

end LeanQbe.T.Examples.Kissat.Proofs.Walk
