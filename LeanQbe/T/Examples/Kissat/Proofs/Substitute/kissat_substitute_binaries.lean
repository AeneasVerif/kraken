/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute_binaries
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteBinsHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteBinsLoops
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas

/-!
# Canonical FrameCalc WP Proof for `kissat_substitute_binaries`
(`Proofs.Substitute.kissat_substitute_binaries`)

Proves `kissat_substitute_binaries_wp_framed` against `substBinsSpecWith F` and specializes
`F := substEmpFrame` to `kissat_substitute_binaries_wp` against `substBinsSpec`
(`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem rb_scanRest_upd_wstk {h_out : FullHdr} {vs : ArrVals} {ws : List (BitVec 32)} :
    ArrSet h_out rbScanRest { vs with watch_stk := ws } = ArrSet h_out rbScanRest vs :=
  rb_arrSet_scanRest_congr fun a _ hnot => by
    cases a <;> first | rfl | exact absurd (by decide) hnot

/-- Framed `substBinsArrs` WP proof for `kissat_substitute_binaries`. -/
public theorem kissat_substitute_binaries_wp_framed (F : SubstExtraFrame)
    (hF : SubstExtraFrameOk F) (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substBinsArrs F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinSpecWith substBinsArrs F)) :
    ∀ args m Q X, substBinsSpecWith F args m Q X →
      Func.wp Γ kissat_substitute_binaries_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h0, vs0, R, hb0, hlen0, hinv0, hrepr0, hm0, hQ⟩
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hb0.dense.max_vars_lt
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb0.dense.cur_vars_le
  have hwcap0 : h0.wcap.toNat < 2 * dimacsBound := hb0.dense.wcap_lt
  unfold dimacsBound at hmx0 hwcap0
  unfold Func.wp kissat_substitute_binaries_body
  have hm0' : (Eq (h0.At hp) ⋆ ArrSet h0 substBinsArrs vs0 ⋆ F hp h0 ⋆ R) m := by
    unfold SubstMem at hm0; framecalc using hm0
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ true h0 vs0 m (DenseHdrFrame.refl h0) hb0 hlen0 hinv0 rfl rfl rfl hrepr0
          (fun h => by cases h) hm0
    · ftactic =>
        clear hm0'
        have hnlits : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
          rb_u64_shl1_toNat h0.cur_vars (by omega)
        refine wp_loop_inv (ts := [i64])
          (fun (l, ()) ml => ∃ h_out vs_out,
            RbOuterPure F0 F_cur h0 h_out vs0 vs_out l.toNat ∧
            (SubstMem hp h_out substBinsArrs vs_out ⋆ F hp h_out ⋆ R) ml)
          (fun (l, ()) _ => 2 * h0.cur_vars.toNat - l.toNat) ?_ ?_
        · intro _ hJ
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ⟨h0, vs0, ⟨DenseHdrFrame.refl h0, hb0, hlen0, hinv0, rfl, rfl, rfl,
                hrepr0, Nat.zero_le _⟩, hm0⟩
        rintro _ ⟨l, ⟨⟩⟩ ml ⟨h_out, vs_out, ho, hml⟩ hJ
        have hcv_out : h_out.cur_vars = h0.cur_vars := ho.fr.cur_vars
        have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
        have hwc_out : h_out.wcap = h0.wcap := congrArg FullHdrCfg.wcap ho.fr.cfg
        have hcv_le_o : h_out.cur_vars.toNat ≤ h_out.max_vars.toNat := ho.hb.dense.cur_vars_le
        have hwvl_o : vs_out.watch_vec.length = 4 * h_out.max_vars.toNat :=
          ho.len .watch_vec (by decide)
        have hrpl_o : vs_out.repr.length = 2 * h_out.max_vars.toNat := ho.len .repr (by decide)
        have hwsl_o : vs_out.watch_stk.length = h_out.wcap.toNat := ho.len .watch_stk (by decide)
        have hwat_o := rb_outer_watches ho.inv
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hc_lt : l.toNat < (h0.cur_vars <<< (1 : Nat)).toNat := by assumption
              have hl_lt : l.toNat < 2 * h0.cur_vars.toNat := by rwa [hnlits] at hc_lt
              have hl_lt_o : l.toNat < 2 * h_out.cur_vars.toNat := by rw [hcv_out]; exact hl_lt
              have hl1 : (l + 1).toNat = l.toNat + 1 := bv64_add1_toNat (by omega)
              have h2l_toNat : (l <<< (1 : Nat)).toNat = 2 * l.toNat :=
                rb_u64_shl1_toNat l (by omega)
              have h2l1_toNat : ((l <<< (1 : Nat)) + 1#64).toNat = 2 * l.toNat + 1 := by
                rw [BitVec.toNat_add, h2l_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have h2l_lt : 2 * l.toNat < vs_out.watch_vec.length := by rw [hwvl_o, hmv_out]; omega
              have h2l1_lt : 2 * l.toNat + 1 < vs_out.watch_vec.length := by
                rw [hwvl_o, hmv_out]; omega
              let off := watchOff vs_out.watch_vec l.toNat
              let sz := watchSize vs_out.watch_vec l.toNat
              have hoff_eq : (vs_out.watch_vec[2 * l.toNat]'h2l_lt).toNat = off := by
                dsimp only [off, watchOff]; rw [List.getElem?_eq_getElem h2l_lt, Option.getD_some]
              have hsz_eq : (vs_out.watch_vec[2 * l.toNat + 1]'h2l1_lt).toNat = sz := by
                dsimp only [sz, watchSize]; rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
              have hbound : off + sz ≤ h_out.wlen.toNat := hwat_o.layout.bounds l.toNat hl_lt_o
              have hend_le : off + sz ≤ h_out.wcap.toNat := Nat.le_trans hbound ho.hb.dense.wlen_le
              have hend_lt : off + sz < 2 * 2 ^ 28 := by rw [hwc_out] at hend_le; omega
              have h2l_div : ((l <<< (1 : Nat)) * 4#64).toNat / 4 = 2 * l.toNat := by
                rw [BitVec.toNat_mul, h2l_toNat, show (4#64 : BitVec 64).toNat = 4 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by omega)]
              have h2l1_div : (((l <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4 = 2 * l.toNat + 1 := by
                rw [BitVec.toNat_mul, h2l1_toNat, show (4#64 : BitVec 64).toNat = 4 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by omega)]
              have h2l_lt' : ((l <<< (1 : Nat)) * 4#64).toNat / 4 < vs_out.watch_vec.length := by
                rw [h2l_div]; exact h2l_lt
              have h2l1_lt' :
                  (((l <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4 < vs_out.watch_vec.length := by
                rw [h2l1_div]; exact h2l1_lt
              have hl_rp : l.toNat < vs_out.repr.length := by rw [hrpl_o, hmv_out]; omega
              have hl_div : (l * 4#64).toNat / 4 = l.toNat := bv64_mul4_div4 l (by omega)
              have hl_rp' : (l * 4#64).toNat / 4 < vs_out.repr.length := by rw [hl_div]; exact hl_rp
              have hml_open := rb_open_mem0 hF ho.fr (rbHdrEq_refl h_out) hml
              sym =>
                fsteps_nogrp
                · ftactic => rw [hl1]; omega
                · ftactic =>
                    exact ⟨h_out, vs_out, ⟨ho.fr, ho.hb, ho.len, ho.inv, ho.fuel_eq, ho.alen_eq,
                      ho.ar_eq, ho.repr_ok, by rw [hl1]; omega⟩, hml⟩
                · ftactic =>
                    let off_bv : BitVec 64 := BitVec.setWidth 64
                      (vs_out.watch_vec[((l <<< (1 : Nat)) * 4#64).toNat / 4]'h2l_lt')
                    let sz_bv : BitVec 64 := BitVec.setWidth 64
                      (vs_out.watch_vec[(((l <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4]'h2l1_lt')
                    have hoff_bv : off_bv.toNat = off := by
                      dsimp only [off_bv]; rw [FC.bv32_setWidth64_toNat]
                      rw [getElem_congr_idx _ _ h2l_div]; exact hoff_eq
                    have hsz_bv : sz_bv.toNat = sz := by
                      dsimp only [sz_bv]; rw [FC.bv32_setWidth64_toNat]
                      rw [getElem_congr_idx _ _ h2l1_div]; exact hsz_eq
                    have hend_bv : (off_bv + sz_bv).toNat = off + sz := by
                      rw [BitVec.toNat_add, hoff_bv, hsz_bv, Nat.mod_eq_of_lt (by omega)]
                    clear hml
                    refine wp_loop_inv (ts := [i64, .bool, i64, i64])
                      (fun (pn, ovf, p, q, ()) m1 => ∃ h1 vs1,
                        RbInner1Pure F_cur h_out h1 vs_out vs1 l.toNat off sz pn.toNat p.toNat
                          q.toNat ∧ RbScanMem0 F hp h0 h_out h1 vs1 R m1)
                      (fun (_, _, p, _, ()) _ => off + sz - p.toNat) ?_ ?_
                    · intro _ hJ1
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact ⟨h_out, vs_out, by
                            rw [hoff_bv]; exact (rb_inner1_init ho hl_lt).2, hml_open⟩
                    rintro _ ⟨pn, ovf, p, q, ⟨⟩⟩ m1 ⟨h1, vs1, hin, hm1⟩ hJ1
                    have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
                    have hmv1 : h1.max_vars = h_out.max_vars :=
                      congrArg FullHdrCfg.max_vars hfr1.cfg
                    have hwc1 : h1.wcap = h_out.wcap := congrArg FullHdrCfg.wcap hfr1.cfg
                    have hwsl1 : vs1.watch_stk.length = h_out.wcap.toNat := by
                      rw [← hwc1]; exact hin.len .watch_stk (by decide)
                    have hq_lo := hin.q_lo; have hqp := hin.qp
                    have hp_hi := hin.p_hi; have hpn_le := hin.pn_le
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          -- Non-binary watch case: (w0 & 0x80000000) == 0
                          have hc_plt : p.toNat < (off_bv + sz_bv).toNat := by assumption
                          have hp_lt : p.toNat < off + sz := by rwa [hend_bv] at hc_plt
                          have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1_toNat (by omega)
                          have hp_div : (p * 4#64).toNat / 4 = p.toNat :=
                            bv64_mul4_div4 p (by omega)
                          have hp_w : p.toNat < vs1.watch_stk.length := by rw [hwsl1]; omega
                          have hp_w' : (p * 4#64).toNat / 4 < vs1.watch_stk.length := by
                            rw [hp_div]; exact hp_w
                          let w0 := vs1.watch_stk[(p * 4#64).toNat / 4]'hp_w'
                          have hw0_eq : vs_out.watch_stk[p.toNat]? = some w0 := by
                            dsimp only [w0]; rw [getElem_congr_idx _ _ hp_div]
                            rw [← hin.tail_eq p.toNat (Nat.le_refl _),
                              List.getElem?_eq_getElem hp_w]
                          have hfl0 : (w0 &&& 0x80000000#32) = 0#32 := by assumption
                          obtain ⟨hp1_lt, cref, hcr_eq, hin_nb⟩ :=
                            rb_nonbin_step hin hp_lt hend_le hw0_eq hfl0
                          have hq1 : (q + 1#64).toNat = q.toNat + 1 := bv64_add1_toNat (by omega)
                          have hq2 : (q + 2).toNat = q.toNat + 2 := by
                            rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          have hp2 : (p + 1 + 1).toNat = p.toNat + 2 := by
                            rw [BitVec.toNat_add, hp1, show (1 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          have hq_div : (q * 4#64).toNat / 4 = q.toNat :=
                            bv64_mul4_div4 q (by omega)
                          have hq1_div : ((q + 1#64) * 4#64).toNat / 4 = q.toNat + 1 := by
                            rw [bv64_mul4_div4 _ (by rw [hq1]; omega), hq1]
                          have hp1_div : ((p + 1#64) * 4#64).toNat / 4 = p.toNat + 1 := by
                            have hp1' : (p + 1#64).toNat = p.toNat + 1 := hp1
                            rw [bv64_mul4_div4 _ (by rw [hp1']; omega), hp1']
                          have hq_w : q.toNat < vs1.watch_stk.length := by rw [hwsl1]; omega
                          have hp1_w : p.toNat + 1 < vs1.watch_stk.length := by rw [hwsl1]; omega
                          have hcr_val : vs1.watch_stk[p.toNat + 1]'hp1_w = cref :=
                            Option.some.inj ((List.getElem?_eq_getElem hp1_w).symm.trans hcr_eq)
                          refine wp_join_group (ts := [i64, i64])
                            (fun (p', q', ()) m2 => ∃ h2 vs2, p.toNat < p'.toNat ∧
                              RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat off sz pn.toNat
                                p'.toNat q'.toNat ∧ RbScanMem0 F hp h0 h_out h2 vs2 R m2)
                            (fun _ ⟨p', q', ⟨⟩⟩ m2 ⟨h2, vs2, hpp', hin2, hm2⟩ => by
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                · ftactic => omega
                                · ftactic => exact ⟨h2, vs2, hin2, hm2⟩)
                            (fun _ hNb => ?_)
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i pk1 pk1_h _ _ _ pk2 pk2_h _ hm_nb
                                let ws' := (vs1.watch_stk.set q.toNat w0).set (q.toNat + 1) cref
                                have hpk2_eq : pk2 = ws' := by
                                  rw [pk2_h, hq1_div]
                                  have hcr_idx :
                                      pk1[((p + 1#64) * 4#64).toNat / 4]'(by
                                        rw [pk1_h, List.length_set, hp1_div]; exact hp1_w) =
                                      cref := by
                                    have hopt :
                                        pk1[((p + 1#64) * 4#64).toNat / 4]? = some cref := by
                                      rw [pk1_h, hp1_div, hq_div, List.getElem?_set_ne (by omega),
                                        List.getElem?_eq_getElem hp1_w, hcr_val]
                                    exact Option.some.inj
                                      ((List.getElem?_eq_getElem _).symm.trans hopt)
                                  rw [hcr_idx, pk1_h, hq_div]
                                refine ⟨h1, { vs1 with watch_stk := ws' }, by omega, ?_, ?_⟩
                                · rw [hp2, hq2]; exact hin_nb
                                · rw [rb_scanRest_upd_wstk]; rw [hpk2_eq] at hm_nb
                                  framecalc using hm_nb
                            · ftactic =>
                                have hc_ge : ¬ (p + 1).toNat < (off_bv + sz_bv).toNat := by
                                  assumption
                                rw [hp1, hend_bv] at hc_ge; omega
                      · ftactic =>
                          -- Binary watch case: (w0 & 0x80000000) != 0
                          have hc_plt : p.toNat < (off_bv + sz_bv).toNat := by assumption
                          have hp_lt : p.toNat < off + sz := by rwa [hend_bv] at hc_plt
                          have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1_toNat (by omega)
                          have hp_div : (p * 4#64).toNat / 4 = p.toNat :=
                            bv64_mul4_div4 p (by omega)
                          have hp_w : p.toNat < vs1.watch_stk.length := by rw [hwsl1]; omega
                          have hp_w' : (p * 4#64).toNat / 4 < vs1.watch_stk.length := by
                            rw [hp_div]; exact hp_w
                          let w0 := vs1.watch_stk[(p * 4#64).toNat / 4]'hp_w'
                          have hw0_eq : vs_out.watch_stk[p.toNat]? = some w0 := by
                            dsimp only [w0]; rw [getElem_congr_idx _ _ hp_div]
                            rw [← hin.tail_eq p.toNat (Nat.le_refl _),
                              List.getElem?_eq_getElem hp_w]
                          have hfl_ne : (w0 &&& 0x80000000#32) ≠ 0#32 := by assumption
                          have hrl_eq : vs_out.repr[l.toNat]?.getD 0#32 =
                              vs_out.repr[(l * 4#64).toNat / 4]'hl_rp' := by
                            rw [List.getElem?_eq_getElem hl_rp, Option.getD_some]
                            exact (getElem_congr_idx _ _ hl_div).symm
                          exact rb_bin_step ho hin hl_lt hp_lt hend_le hrl_eq hw0_eq hfl_ne hm1
                            (fun pn' ovf' q' m2 hpost =>
                              hJ1 (pn', ovf', p + 1, q', ()) m2 (by dsimp only; omega) hpost)
                      · ftactic =>
                          -- Post-scan phase: p >= end
                          exact rb_post_scan hF hAddUnit hAddBin ho hin hl_lt hoff_bv hend_bv
                            hend_le hm1 hQ
                            (fun h5 vs5 m5 ho5 hm5 =>
                              hJ (l + 1, ()) m5 (by dsimp only; rw [hl1]; omega)
                                ⟨h5, vs5, ho5, hm5⟩)
          · ftactic =>
              exact hQ true h_out vs_out ml ho.fr ho.hb ho.len ho.inv ho.fuel_eq ho.alen_eq
                ho.ar_eq ho.repr_ok (fun h => by cases h) hml

/-- Canonical standalone WP soundness theorem for `kissat_substitute_binaries` against
`Spec.Substitute.substBinsSpec`. -/
public theorem kissat_substitute_binaries_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substBinsArrs substEmpFrame))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinSpecWith substBinsArrs substEmpFrame)) :
    ∀ args m Q X, substBinsSpec args m Q X →
      Func.wp Γ kissat_substitute_binaries_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h0, vs0, R, hb0, hlen0, hinv0, hrepr0, hm0, hQ⟩
  exact kissat_substitute_binaries_wp_framed substEmpFrame substEmpFrame_ok Γ hAddUnit hAddBin
    (hp, ()) m Q X ⟨F0, F_cur, h0, vs0, R, hb0, hlen0, hinv0, hrepr0,
      by unfold substEmpFrame; framecalc using hm0,
      fun ok h' vs' m' hfr hb' hlen' hinv' hfl hal har hrepr hfail hm' =>
        hQ ok h' vs' m' hfr hb' hlen' hinv' hfl hal har hrepr hfail
          (by unfold substEmpFrame at hm'; framecalc using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
