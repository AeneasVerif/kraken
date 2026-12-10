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
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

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
open LeanQbe.T.Examples.Kissat.Proofs.Common hiding bv64_mul4_div4

private theorem rb_m6Ext_refl' (ext : List (BitVec 64)) : M6ExtW2aRel ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩

private theorem rb_init_outer_pure {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} {lmz : List (BitVec 8)}
    (hb0 : SubstHdrBounds h0) (hlen0 : ArrLensOk h0 substBinsArrs vs0)
    (hinv0 : SubstRewriteInvW F0 F_cur h0 vs0)
    (hwat0 : DenseWatchLargeOk (h0.set_oom 1#64) vs0)
    (hrepr0 : ReprEquiv F_cur h0.cur_vars.toNat vs0.repr)
    (hoom0 : h0.oom = 0#64)
    (hlml : lmz.length = 2 * h0.max_vars.toNat)
    (hlmz : ∀ x < 2 * h0.max_vars.toNat, lmz[x]?.getD 0#8 = 0#8) :
    RbOuterPure F0 F_cur h0 h0 vs0 { vs0 with lit_mark := lmz } 0 0 := by
  let vsz : ArrVals := { vs0 with lit_mark := lmz }
  have hrest : ∀ a ∈ substBinsArrs, a ∉ rbScanArrs → vsz a = vs0 a := fun a _ hnot => by
    cases a <;> first | rfl | exact absurd (by decide) hnot
  have hlenz : ArrLensOk h0 substBinsArrs vsz := fun a ha => by
    by_cases hlm : a = .lit_mark
    · subst hlm; exact hlml
    · have : vsz a = vs0 a := by cases a <;> first | rfl | exact absurd rfl hlm
      rw [this]; exact hlen0 a ha
  have hwz : CoreWitnessInv F0 F_cur h0 vsz := { hinv0.core.witness with }
  exact
    ⟨rbHdrEq_refl h0, hb0, hlenz,
     ⟨hwz, hinv0.core.cur_level_zero, hinv0.core.arena_nodup, hinv0.core.dense_zero⟩,
     denseWatchLargeOk_congr hwat0 rfl rfl rfl rfl rfl rfl rfl,
     hoom0, rfl, rfl, rfl, hrepr0, Nat.zero_le _, Nat.zero_le _,
     fun _ hk => by omega, fun x hx hnz => absurd (hlmz x hx) hnz,
     fun _ hl' => by omega, hrest⟩

/-- Framed `substBinsArrs` + `M6HdrExt` WP proof for `kissat_substitute_binaries`. -/
public theorem kissat_substitute_binaries_wp_framed (F : SubstExtraFrame)
    (hF : SubstExtraFrameOk F) (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch" (substPushWatchSpecWith substBinsArrs F))
    (hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith substBinsArrs F))
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substBinsArrs F))
    (hProp : Γ.Has "kissat_search_propagate" (propSearchSpecWith substBinsArrs F)) :
    ∀ args m Q X, (substBinsSpecWith F) args m Q X →
      Func.wp Γ kissat_substitute_binaries_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, ext, vs0, R, hm_ext, hb0, hlen0, hinv0, hwat0, hrepr0, hm0, hQ⟩
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hb0.dense.max_vars_lt
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb0.dense.cur_vars_le
  have hwcap0 : h0.wcap.toNat < 2 * dimacsBound := hb0.dense.wcap_lt
  unfold dimacsBound at hmx0 hwcap0
  unfold Func.wp kissat_substitute_binaries_body
  have hm0_u : (Eq (h0.At hp) ⋆ ArrSet h0 substBinsArrs vs0 ⋆ array64 (hp - 2304#64) ext ⋆
      F hp h0 ⋆ R) m := by
    unfold SubstM6Mem at hm0; framecalc using hm0
  dsimp only [FullHdr.At] at hm0_u
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ true h0 ext vs0 m hm_ext (rb_m6Ext_refl' ext) (DenseHdrFrame.refl h0) hb0 hlen0
          hinv0 hwat0 (Nat.le_refl _) rfl rfl rfl hrepr0 (fun h => by cases h)
          (fun _ hoom => by exfalso; exact (by assumption : h0.oom ≠ 0#64) hoom) rfl hm0
    · ftactic =>
        have hoom0 : h0.oom = 0#64 := by assumption
        have hnlits : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
          rb_u64_shl1_toNat h0.cur_vars (by omega)
        refine wp_loop_inv (ts := [i64])
          (fun (zi, ()) mz => ∃ lmz,
            lmz.length = 2 * h0.max_vars.toNat ∧
            (∀ x < 2 * h0.max_vars.toNat, lmz[x]?.getD 0#8 = 0#8) ∧
            zi.toNat ≤ 2 * h0.cur_vars.toNat ∧
            (SubstM6Mem hp h0 ext substBinsArrs { vs0 with lit_mark := lmz } ⋆ F hp h0 ⋆ R) mz)
          (fun (zi, ()) _ => 2 * h0.cur_vars.toNat - zi.toNat) ?_ ?_
        · intro _ hJz
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ⟨vs0.lit_mark, hlen0 .lit_mark (by decide), hinv0.lit_mark_zero,
                Nat.zero_le _, by cases vs0; exact hm0⟩
        rintro _ ⟨zi, ⟨⟩⟩ mz ⟨lmz, hlml_z, hlmz, hzi_le, hmz⟩ hJz
        have hmz_o := rb_open_mem0 hF (DenseHdrFrame.refl h0) (rbHdrEq_refl h0) hmz
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hzi_lt : zi.toNat < (h0.cur_vars <<< (1 : Nat)).toNat := by assumption
              rw [hnlits] at hzi_lt
              have hzi1 : (zi + 1).toNat = zi.toNat + 1 := bv64_add1_toNat (by omega)
              rw [hzi1]; omega
          · ftactic =>
              have hzi_lt : zi.toNat < (h0.cur_vars <<< (1 : Nat)).toNat := by assumption
              rw [hnlits] at hzi_lt
              have hzi1 : (zi + 1).toNat = zi.toNat + 1 := bv64_add1_toNat (by omega)
              have hzi_lm : zi.toNat < lmz.length := by rw [hlml_z]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i pk pk_h _ hmz'
                  let lmz' := lmz.set zi.toNat 0#8
                  refine ⟨lmz', by rw [List.length_set, hlml_z], fun x hx => ?_,
                    by rw [hzi1]; omega, ?_⟩
                  · dsimp only [lmz']
                    by_cases hxzi : x = zi.toNat
                    · subst hxzi; rw [List.getElem?_set_self hzi_lm]; rfl
                    · rw [List.getElem?_set_ne (Ne.symm hxzi)]; exact hlmz x hx
                  · rw [pk_h] at hmz'
                    rw [rb_arrSet_scanRest_lm] at hmz'
                    simp only [Nat.div_one] at hmz'
                    refine rb_close_mem0 hF (DenseHdrFrame.refl h0) (rbHdrEq_refl h0) ?_
                    unfold RbScanMem0; rw [rb_arrSet_scanRest_lm]
                    dsimp only [lmz']
                    framecalc using hmz'
          · ftactic =>
              have hzi_ge : ¬ zi.toNat < (h0.cur_vars <<< (1 : Nat)).toNat := by assumption
              rw [hnlits] at hzi_ge
              let vs_init : ArrVals := { vs0 with lit_mark := lmz }
              refine wp_loop_inv (ts := [i64, i64, i64, i64])
                (fun (wv_v, ws_v, un, l, ()) ml => ∃ h_out vs_out,
                  wv_v = h0.watch_vec ∧ ws_v = h0.watch_stk ∧
                  RbOuterPure F0 F_cur h0 h_out vs0 vs_out l.toNat un.toNat ∧
                  (SubstM6Mem hp h_out ext substBinsArrs vs_out ⋆ F hp h_out ⋆ R) ml)
                (fun (_, _, _, l, ()) _ => 2 * h0.cur_vars.toNat - l.toNat) ?_ ?_
              · intro _ hJ
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨h0, vs_init, rfl, rfl,
                      rb_init_outer_pure hb0 hlen0 hinv0 hwat0 hrepr0 hoom0 hlml_z hlmz, hmz⟩
              rintro _ ⟨wv_v, ws_v, un, l, ⟨⟩⟩ ml ⟨h_out, vs_out, hwv_eq, hws_eq, ho, hml⟩ hJ
              subst hwv_eq hws_eq
              have hfr0 := rbHdrEq_denseFrame ho.hdr_eq
              have hcv_out : h_out.cur_vars = h0.cur_vars := hfr0.cur_vars
              have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr0.cfg
              have hwc_out : h_out.wcap = h0.wcap := congrArg FullHdrCfg.wcap hfr0.cfg
              have hwvl_o : vs_out.watch_vec.length = 4 * h0.max_vars.toNat := by
                rw [← hmv_out]; exact ho.len .watch_vec (by decide)
              have hrpl_o : vs_out.repr.length = 2 * h0.max_vars.toNat := by
                rw [← hmv_out]; exact ho.len .repr (by decide)
              have hwsl_o : vs_out.watch_stk.length = h0.wcap.toNat := by
                rw [← hwc_out]; exact ho.len .watch_stk (by decide)
              have hwat_o := rb_outer_watches ho.inv_core
              have hml_open := rb_open_mem0 hF hfr0 (rbHdrEq_refl h_out) hml
              have hml_u := hml_open
              unfold RbScanMem0 at hml_u
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hc_lt : l.toNat < (h0.cur_vars <<< (1 : Nat)).toNat := by assumption
                    rw [hnlits] at hc_lt
                    have hl1 : (l + 1).toNat = l.toNat + 1 := bv64_add1_toNat (by omega)
                    rw [hl1]; omega
                · ftactic =>
                    have hc_lt : l.toNat < (h0.cur_vars <<< (1 : Nat)).toNat := by assumption
                    have hl_lt : l.toNat < 2 * h0.cur_vars.toNat := by rwa [hnlits] at hc_lt
                    have hl1 : (l + 1).toNat = l.toNat + 1 := bv64_add1_toNat (by omega)
                    have h2l_lt : 2 * l.toNat < vs_out.watch_vec.length := by
                      rw [hwvl_o]; omega
                    have h2l1_lt : 2 * l.toNat + 1 < vs_out.watch_vec.length := by
                      rw [hwvl_o]; omega
                    have hsz_eq : (vs_out.watch_vec[2 * l.toNat + 1]'h2l1_lt).toNat =
                        watchSize vs_out.watch_vec l.toNat := by
                      unfold watchSize
                      rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
                    have h2l_div : ((l <<< (1 : Nat)) * 4#64).toNat / 4 = 2 * l.toNat := by grind
                    have h2l1_div : (((l <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4 =
                        2 * l.toNat + 1 := by grind
                    have h2l1_lt' :
                        (((l <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4 < vs_out.watch_vec.length :=
                      by rw [h2l1_div]; exact h2l1_lt
                    have hsz_z :
                        (BitVec.setWidth 64
                          (vs_out.watch_vec[(((l <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4]'
                            h2l1_lt')) = 0#64 := by assumption
                    have hsz0 : watchSize vs_out.watch_vec l.toNat = 0 := by
                      rw [← hsz_eq]
                      have h1 := congrArg BitVec.toNat hsz_z
                      rw [FC.bv32_setWidth64_toNat, getElem_congr_idx _ _ h2l1_div] at h1
                      exact h1
                    rename_i pk pk_h _ hml'
                    let vs1 : ArrVals :=
                      { vs_out with watch_vec := vs_out.watch_vec.set (2 * l.toNat) 0#32 }
                    refine ⟨h_out, vs1, rfl, rfl, ?_, ?_⟩
                    · rw [hl1]; exact rb_sz0_step ho hl_lt hsz0
                    · rw [pk_h, h2l_div] at hml'
                      refine rb_close_mem0 hF hfr0 (rbHdrEq_refl h_out) ?_
                      unfold RbScanMem0; rw [rb_arrSet_scanRest_wv]; dsimp only [vs1]
                      framecalc using hml'
                · ftactic =>
                    have hc_lt : l.toNat < (h0.cur_vars <<< (1 : Nat)).toNat := by assumption
                    have hl_lt : l.toNat < 2 * h0.cur_vars.toNat := by rwa [hnlits] at hc_lt
                    have hl_lt_o : l.toNat < 2 * h_out.cur_vars.toNat := by
                      rw [hcv_out]; exact hl_lt
                    have hl1 : (l + 1).toNat = l.toNat + 1 := bv64_add1_toNat (by omega)
                    have h2l_lt : 2 * l.toNat < vs_out.watch_vec.length := by
                      rw [hwvl_o]; omega
                    have h2l1_lt : 2 * l.toNat + 1 < vs_out.watch_vec.length := by
                      rw [hwvl_o]; omega
                    let off := watchOff vs_out.watch_vec l.toNat
                    let sz := watchSize vs_out.watch_vec l.toNat
                    have hoff_eq : (vs_out.watch_vec[2 * l.toNat]'h2l_lt).toNat = off := by
                      dsimp only [off, watchOff]
                      rw [List.getElem?_eq_getElem h2l_lt, Option.getD_some]
                    have hsz_eq : (vs_out.watch_vec[2 * l.toNat + 1]'h2l1_lt).toNat = sz := by
                      dsimp only [sz, watchSize]
                      rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
                    have hbound : off + sz ≤ h_out.wlen.toNat :=
                      hwat_o.layout.bounds l.toNat hl_lt_o
                    have hend_le : off + sz ≤ h_out.wcap.toNat :=
                      Nat.le_trans hbound ho.hb.dense.wlen_le
                    have hend_lt : off + sz < 2 * 2 ^ 28 := by rw [hwc_out] at hend_le; omega
                    have h2l_div : ((l <<< (1 : Nat)) * 4#64).toNat / 4 = 2 * l.toNat := by grind
                    have h2l1_div : (((l <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4 =
                        2 * l.toNat + 1 := by grind
                    have h2l_lt' : ((l <<< (1 : Nat)) * 4#64).toNat / 4 < vs_out.watch_vec.length :=
                      by rw [h2l_div]; exact h2l_lt
                    have h2l1_lt' :
                        (((l <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4 < vs_out.watch_vec.length :=
                      by rw [h2l1_div]; exact h2l1_lt
                    have hl_rp : l.toNat < vs_out.repr.length := by rw [hrpl_o]; omega
                    have hl_div : (l * 4#64).toNat / 4 = l.toNat := bv64_mul4_div4 l (by omega)
                    have hl_rp' : (l * 4#64).toNat / 4 < vs_out.repr.length := by
                      rw [hl_div]; exact hl_rp
                    let off_bv : BitVec 64 := BitVec.setWidth 64
                      (vs_out.watch_vec[((l <<< (1 : Nat)) * 4#64).toNat / 4]'h2l_lt')
                    let sz_bv : BitVec 64 := BitVec.setWidth 64
                      (vs_out.watch_vec[(((l <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4]'
                        h2l1_lt')
                    have hoff_bv : off_bv.toNat = off := by
                      dsimp only [off_bv]; rw [FC.bv32_setWidth64_toNat]
                      rw [getElem_congr_idx _ _ h2l_div]; exact hoff_eq
                    have hsz_bv : sz_bv.toNat = sz := by
                      dsimp only [sz_bv]; rw [FC.bv32_setWidth64_toNat]
                      rw [getElem_congr_idx _ _ h2l1_div]; exact hsz_eq
                    have hend_bv : (off_bv + sz_bv).toNat = off + sz := by grind
                    let rl := vs_out.repr[(l * 4#64).toNat / 4]'hl_rp'
                    have hrl_eq : vs_out.repr[l.toNat]?.getD 0#32 = rl := by
                      rw [List.getElem?_eq_getElem hl_rp, Option.getD_some]
                      exact (getElem_congr_idx _ _ hl_div).symm
                    have hml_open := rb_open_mem0 hF hfr0 (rbHdrEq_refl h_out) hml
                    clear hml
                    refine wp_loop_inv (ts := [i64, i64, .bool, i64, i64])
                      (fun (un_in, dn, ovf, p, q, ()) m1 => ∃ h1 vs1,
                        RbInner1Pure F_cur h_out h1 vs_out vs1 l.toNat off sz
                          dn.toNat un_in.toNat p.toNat q.toNat ∧
                        RbScanMem0 F hp ext h0 h_out h1 vs1 R m1)
                      (fun (_, _, _, p, _, ()) _ => off + sz - p.toNat) ?_ ?_
                    · intro _ hJ1
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact ⟨h_out, vs_out, by
                            rw [hoff_bv]; exact (rb_inner1_init ho hl_lt).2, hml_open⟩
                    rintro _ ⟨un_in, dn, ovf, p, q, ⟨⟩⟩ m1 ⟨h1, vs1, hin, hm1⟩ hJ1
                    have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
                    have hwc1 : h1.wcap = h_out.wcap := congrArg FullHdrCfg.wcap hfr1.cfg
                    have hwsl1 : vs1.watch_stk.length = h0.wcap.toNat := by
                      rw [← hwc_out, ← hwc1]; exact hin.len .watch_stk (by decide)
                    have hq_lo := hin.q_lo; have hqp := hin.qp; have hp_hi := hin.p_hi
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hc_plt : p.toNat < (off_bv + sz_bv).toNat := by assumption
                          have hp_lt : p.toNat < off + sz := by rwa [hend_bv] at hc_plt
                          have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1_toNat (by omega)
                          have hp_div : (p * 4#64).toNat / 4 = p.toNat :=
                            bv64_mul4_div4 p (by omega)
                          have hp_w : p.toNat < vs1.watch_stk.length := by
                            rw [hwsl1, ← hwc_out]; exact Nat.lt_of_lt_of_le hp_lt hend_le
                          have hp_w' : (p * 4#64).toNat / 4 < vs1.watch_stk.length := by
                            rw [hp_div]; exact hp_w
                          let w0 := vs1.watch_stk[(p * 4#64).toNat / 4]'hp_w'
                          have hw0_eq : vs_out.watch_stk[p.toNat]? = some w0 := by
                            dsimp only [w0]; rw [getElem_congr_idx _ _ hp_div]
                            rw [← hin.tail_eq p.toNat (Nat.le_refl _),
                              List.getElem?_eq_getElem hp_w]
                          have hfl0 : (w0 &&& 0x80000000#32) = 0#32 := by assumption
                          have hdrop := rb_nonbin_drop_step hin hp_lt hw0_eq hfl0
                          refine wp_join_group (ts := [i64])
                            (fun (p', ()) m2 =>
                              p.toNat < p'.toNat ∧
                              RbInner1Pure F_cur h_out h1 vs_out vs1 l.toNat off sz
                                dn.toNat un_in.toNat p'.toNat q.toNat ∧
                              m2 = m1)
                            (fun _ ⟨p', ⟨⟩⟩ m2 ⟨hpp', hin2, hm2⟩ => by
                              subst hm2; rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                · ftactic => omega
                                · ftactic => exact ⟨h1, vs1, hin2, hm1⟩)
                            (fun _ _ => by
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hc_p1 : (p + 1).toNat < (off_bv + sz_bv).toNat := by
                                      assumption
                                    rw [hp1, hend_bv] at hc_p1
                                    have hp2 : (p + 1 + 1).toNat = p.toNat + 2 := by grind
                                    have hin2 : RbInner1Pure F_cur h_out h1 vs_out vs1 l.toNat
                                        off sz dn.toNat un_in.toNat (p + 1 + 1).toNat
                                        q.toNat := by
                                      rw [hp2]; simpa only [hc_p1, ↓reduceIte] using hdrop
                                    exact ⟨by omega, hin2, rfl⟩
                                · ftactic =>
                                    have hc_p1 : ¬ (p + 1).toNat < (off_bv + sz_bv).toNat := by
                                      assumption
                                    rw [hp1, hend_bv] at hc_p1
                                    have hin2 : RbInner1Pure F_cur h_out h1 vs_out vs1 l.toNat
                                        off sz dn.toNat un_in.toNat (p + 1).toNat q.toNat := by
                                      rw [hp1]; simpa only [hc_p1, ↓reduceIte] using hdrop
                                    exact ⟨by omega, hin2, rfl⟩)
                      · ftactic =>
                          have hc_plt : p.toNat < (off_bv + sz_bv).toNat := by assumption
                          have hp_lt : p.toNat < off + sz := by rwa [hend_bv] at hc_plt
                          have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1_toNat (by omega)
                          have hp_div : (p * 4#64).toNat / 4 = p.toNat :=
                            bv64_mul4_div4 p (by omega)
                          have hp_w : p.toNat < vs1.watch_stk.length := by
                            rw [hwsl1, ← hwc_out]; exact Nat.lt_of_lt_of_le hp_lt hend_le
                          have hp_w' : (p * 4#64).toNat / 4 < vs1.watch_stk.length := by
                            rw [hp_div]; exact hp_w
                          let w0 := vs1.watch_stk[(p * 4#64).toNat / 4]'hp_w'
                          have hw0_eq : vs_out.watch_stk[p.toNat]? = some w0 := by
                            dsimp only [w0]; rw [getElem_congr_idx _ _ hp_div]
                            rw [← hin.tail_eq p.toNat (Nat.le_refl _),
                              List.getElem?_eq_getElem hp_w]
                          have hfl_ne : (w0 &&& 0x80000000#32) ≠ 0#32 := by assumption
                          dsimp only [w0, rl]
                          dsimp only [off, sz] at hin
                          exact rb_bin_step (ovf := ovf) ho hin hl_lt hp_lt hend_le
                            hrl_eq hw0_eq hfl_ne hm1
                            (fun un' dn' ovf' q' m2 hpost =>
                              hJ1 (un', dn', ovf', p + 1, q', ()) m2
                                (by dsimp only; omega) hpost)
                      · ftactic =>
                          have hc_ge : ¬ p.toNat < (off_bv + sz_bv).toNat := by assumption
                          rw [hend_bv] at hc_ge
                          have hp_eq : p.toNat = off + sz := by omega
                          dsimp only [off_bv, sz_bv, rl]
                          dsimp only [off, sz] at hin; rw [hp_eq] at hin
                          exact rb_post_scan (ovf := ovf) hF hPush ho hin hl_lt hrl_eq
                            hoff_bv hend_bv hend_le hm_ext hm1 hQ
                            (fun h5 vs5 m5 ho5 hm5 =>
                              hJ (h0.watch_vec, h0.watch_stk, un_in, l + 1, ()) m5
                                (by dsimp only; rw [hl1]; omega)
                                ⟨h5, vs5, rfl, rfl, ho5, hm5⟩)
                · ftactic =>
                    have hl_ge : ¬ l.toNat < (h0.cur_vars <<< (1 : Nat)).toNat := by assumption
                    rw [hnlits] at hl_ge
                    obtain ⟨hc0, hcleared⟩ := rb_outer_to_clear ho (by omega)
                    exact rb_final hF hDefrag hAddUnit hProp hc0 ho.oom_z hcleared hm_ext hml hQ

/-- Canonical standalone WP soundness theorem for `kissat_substitute_binaries` against
`Spec.Substitute.substBinsSpec`. -/
public theorem kissat_substitute_binaries_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch" (substPushWatchSpecWith substBinsArrs substEmpFrame))
    (hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith substBinsArrs substEmpFrame))
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substBinsArrs substEmpFrame))
    (hProp : Γ.Has "kissat_search_propagate" (propSearchSpecWith substBinsArrs substEmpFrame)) :
    ∀ args m Q X, substBinsSpec args m Q X →
      Func.wp Γ kissat_substitute_binaries_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, ext, vs0, R, hm_ext, hb0, hlen0, hinv0, hwat0, hrepr0, hm0, hQ⟩
  exact kissat_substitute_binaries_wp_framed substEmpFrame substEmpFrame_ok Γ
    hPush hDefrag hAddUnit hProp (hp, ()) m Q X
    ⟨F0, F_cur, h0, ext, vs0, R, hm_ext, hb0, hlen0, hinv0, hwat0, hrepr0,
      by unfold substEmpFrame; framecalc using hm0,
      fun ok h' ext' vs' m' hm_g hm_r hfr hb' hlen' hinv' hwat' hfl hal hfred har hrepr hfail hnol
          hgu hm' =>
        hQ ok h' ext' vs' m' hm_g hm_r hfr hb' hlen' hinv' hwat' hfl hal hfred har hrepr hfail hnol
          hgu
          (by unfold substEmpFrame at hm'; framecalc using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
