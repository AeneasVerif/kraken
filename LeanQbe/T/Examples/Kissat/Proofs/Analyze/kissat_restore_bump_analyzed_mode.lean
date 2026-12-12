/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_restore_bump_analyzed_mode
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_restore_bump_analyzed_mode`
(`Proofs.Analyze.kissat_restore_bump_analyzed_mode`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Src.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem restoreRest_upd_mrk_ws1 (h : FullHdr) (vs : ArrVals)
    (mrk : List (BitVec 8)) (ws1 : List (BitVec 32)) :
    ArrSet h restoreRestTags { vs with mark := mrk, work_stk1 := ws1 } =
      ArrSet h restoreRestTags vs :=
  ArrSet.congr_vals fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)

private theorem restoreBumpLengthsOk_upd {h : FullHdr} {vs : ArrVals}
    (hl : RestoreBumpLengthsOk h vs) {w : BitVec 64} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)} (hw : w.toNat ≤ h.max_vars.toNat)
    (hmrk : mrk.length = h.max_vars.toNat) (hws1 : ws1.length = 2 * h.max_vars.toNat) :
    RestoreBumpLengthsOk (h.set_min_clr_len w) { vs with mark := mrk, work_stk1 := ws1 } :=
  { max_vars_lt := hl.max_vars_lt
    arena_cap_lt := hl.arena_cap_lt
    scratch_cap_lt := hl.scratch_cap_lt
    cur_vars_le := hl.cur_vars_le
    arena_len_le := hl.arena_len_le
    tmp_len_le := hl.tmp_len_le
    min_clr_len_le := hw
    values_len := hl.values_len
    mark_len := hmrk
    flags_len := hl.flags_len
    level_len := hl.level_len
    reason_len := hl.reason_len
    tmp_lits_len := hl.tmp_lits_len
    repr_len := hl.repr_len
    arena_len_arr := hl.arena_len_arr
    heap_len_arr := hl.heap_len_arr
    pos_len := hl.pos_len
    q_prev_len := hl.q_prev_len
    q_next_len := hl.q_next_len
    q_stamp_len := hl.q_stamp_len
    wsort_len := hl.wsort_len
    work_stk1_len := hws1
    score_len := hl.score_len
    scratch_buf_len := hl.scratch_buf_len }

private theorem restoreBumpLengthsOk_set0 {h : FullHdr} {vs : ArrVals}
    (hl : RestoreBumpLengthsOk h vs) {mrk' : List (BitVec 8)}
    (hmrk' : mrk'.length = h.max_vars.toNat) :
    RestoreBumpLengthsOk (h.set_min_clr_len 0#64) { vs with mark := mrk' } :=
  restoreBumpLengthsOk_upd hl (by change (0#64 : BitVec 64).toNat ≤ _; exact Nat.zero_le _)
    hmrk' hl.work_stk1_len

private theorem restore_bump_clear_wp {Γ : Env} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {hp : BitVec 64} {h0 : FullHdr} {ext : List (BitVec 64)} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost} {ar : Bool}
    {w : BitVec 64} {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)} {K : Expr Val Cont []}
    (hBump : Γ.Has "kissat_bump_analyzed" (bumpAnalyzedSpecWith F ExtRel))
    (hClr : Γ.Has "kissat_reset_analyzed" (restoreResetSpecWith F))
    (hm6 : M6Geom hp ext) (hl0 : RestoreBumpLengthsOk h0 vs0) (hprob0 : h0.probing = 0#64)
    (hmrk_len : mrk.length = h0.max_vars.toNat) (hws1_len : ws1.length = 2 * h0.max_vars.toNat)
    (hcov : AnaMarksCov (h0.set_min_clr_len w) mrk ws1)
    (hm : (RestoreBumpMem hp (h0.set_min_clr_len w) ext { vs0 with mark := mrk, work_stk1 := ws1 } ⋆
      F hp (h0.set_min_clr_len w) ⋆ R) m)
    (hK : ∀ m', Q () m' → wp Γ Q X K m')
    (hQ : ∀ h' ext' vs' m', RestoreBumpPostRel ExtRel hp h0 h' ext ext' vs0 vs' →
      (RestoreBumpMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q () m') :
    wp Γ Q X
      (Expr.call (as := [i64, .bool]) (bs := []) "kissat_bump_analyzed"
        (Arg.var hp, Arg.var ar, ()) fun _ =>
        Expr.call (as := [i64]) (bs := []) "kissat_reset_analyzed" (Arg.var hp, ()) fun _ =>
          K) m := by
  let h1 := h0.set_min_clr_len w
  let vs1 : ArrVals := { vs0 with mark := mrk, work_stk1 := ws1 }
  have hw_le : w.toNat ≤ h0.max_vars.toNat := Nat.le_trans hcov.1 hl0.cur_vars_le
  have hl1 : RestoreBumpLengthsOk h1 vs1 :=
    restoreBumpLengthsOk_upd hl0 hw_le hmrk_len hws1_len
  have hbp : BumpPre ar h1 vs1 := by
    cases ar
    · exact ⟨hcov.1, fun k hk => (hcov.2.2.1 k hk).1⟩
    · exact hcov
  refine wp_call_of_spec _ _ (hBump (hp, ar, ()) m _ X ?_)
  refine ⟨h1, ext, vs1, R, hm6, hl1, hbp, hm, fun h2 ext2 vs2 m2 hpst2 hm2 => ?_⟩
  have hcov2 : AnaMarksCov h2 vs2.mark vs2.work_stk1 := hpst2.cov_pres hcov
  refine wp_call_of_spec _ _ (hClr (hp, ()) m2 _ X ?_)
  refine ⟨h2, ext2, vs2, R, hpst2.m6, hpst2.lengths, hm2,
    fun mrk3 m3 hmrk3 _ hall0 hm3 => ?_⟩
  let h3 := h2.set_min_clr_len 0#64
  let vs3 : ArrVals := { vs2 with mark := mrk3 }
  have hhdr3 : RestoreBumpHdrFrame h0 h3 :=
    RestoreBumpHdrFrame.trans (h1 := h0) (h2 := h1) ⟨rfl, rfl, rfl⟩
      (RestoreBumpHdrFrame.trans (h1 := h1) (h2 := h2) hpst2.hdr ⟨rfl, rfl, rfl⟩)
  exact hK m3 (hQ h3 ext2 vs3 m3
    { hdr := hhdr3
      m6 := hpst2.m6
      ext_w2a := hpst2.ext_w2a
      lengths := restoreBumpLengthsOk_set0 hpst2.lengths hmrk3
      values_eq := hpst2.values_eq
      flags_eq := hpst2.flags_eq
      level_eq := hpst2.level_eq
      reason_eq := hpst2.reason_eq
      tmp_lits_eq := hpst2.tmp_lits_eq
      arena_eq := hpst2.arena_eq
      mrk_zero := hall0 hcov2
      probing_zero := fun _ => rfl
      probing_nz := fun hne => absurd hprob0 hne } hm3)

private def RbTail (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h restoreRestTags vs ⋆ F hp h ⋆ R

public theorem kissat_restore_bump_analyzed_mode_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtRefl : ∀ e, ExtRel e e)
    (hF : ∀ hp h h', RestoreBumpHdrFrame h h' → F hp h = F hp h')
    (hBump : Γ.Has "kissat_bump_analyzed" (bumpAnalyzedSpecWith F ExtRel))
    (hClr : Γ.Has "kissat_reset_analyzed" (restoreResetSpecWith F)) :
    ∀ a m Q X, restoreBumpCallSpecWith F ExtRel a m Q X →
      Func.wp Γ kissat_restore_bump_analyzed_mode_body a m Q X := by
  rintro ⟨hp, ar, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hpre, hm, hQ⟩
  have hl := hpre.lengths
  have hmv_lt := hl.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hl.cur_vars_le
  have hmrk_len0 := hl.mark_len
  have hlvl_len0 := hl.level_len
  have htmp_len0 := hl.tmp_lits_len
  have hws1_len0 := hl.work_stk1_len
  let LoopState : BitVec 64 → Mem 64 → Prop := fun w ml =>
    ∃ (mrk1 : List (BitVec 8)) (ws1_1 : List (BitVec 32)),
      mrk1.length = h.max_vars.toNat ∧ ws1_1.length = 2 * h.max_vars.toNat ∧
      AnaMarksCov (h.set_min_clr_len w) mrk1 ws1_1 ∧
      (array (t := i8) h.mark mrk1 ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.work_stk1 ws1_1 ⋆
        RbTail hp h ext vs F R) ml
  unfold Func.wp kissat_restore_bump_analyzed_mode_body
  rw [restoreBumpMem_carve_focus] at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hpnz : h.probing ≠ 0#64 := by assumption
        refine hQ h ext vs m
          { hdr := RestoreBumpHdrFrame.refl h, m6 := hpre.m6, ext_w2a := hExtRefl ext
            lengths := hl, values_eq := rfl, flags_eq := rfl, level_eq := rfl, reason_eq := rfl
            tmp_lits_eq := rfl, arena_eq := rfl, mrk_zero := hpre.mrk_zero
            probing_zero := fun h0 => absurd h0 hpnz, probing_nz := fun _ => rfl } ?_
        change (RestoreBumpMem hp h ext vs ⋆ F hp h ⋆ R) m
        rw [restoreBumpMem_carve_focus]; framecalc
    · ftactic =>
        have hprob0 : h.probing = 0#64 := by assumption
        refine wp_join_group (ts := [i64])
          (fun (ana_n, ()) m1 => ana_n.toNat ≤ h.cur_vars.toNat ∧ m1 = m) ?_ ?_
        · rintro _ ⟨ana_n, ⟨⟩⟩ _ ⟨hana_le, rfl⟩
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_loop_inv (ts := [i64, i64])
                (fun (w, k, ()) ml => k.toNat ≤ ana_n.toNat ∧ LoopState w ml)
                (fun (_, k, ()) _ => ana_n.toNat - k.toNat) ?_ ?_
              · intro _ hL1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨Nat.zero_le _, vs.mark, vs.work_stk1, hmrk_len0, hws1_len0,
                      anaMarksCov_empty hpre.mrk_zero rfl,
                      by unfold RbTail; framecalc⟩
              · rintro _ ⟨w, k, ⟨⟩⟩ ml ⟨hk_le, mrk1, ws1_1, hml1, hwl1, hcov1, hm1⟩ hL1
                clear hm
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hk_lt : k.toNat < ana_n.toNat := by assumption
                      have hk_ws1 : k.toNat < ws1_1.length := by omega
                      have hidx_k : k.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = k.toNat :=
                        idx_mul4_div4 (by omega)
                      refine wp_join_group (ts := [i64])
                        (fun (w', ()) m2 => LoopState w' m2) ?_ ?_
                      · rintro _ ⟨w', ⟨⟩⟩ m2 hst2
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat_lt hk_lt
                            omega
                          ftactic =>
                            have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat_lt hk_lt
                            exact ⟨by omega, hst2⟩
                      · intro _ hJ1
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i pk_m hpm hpk_m hm_m
                              have hav_lt : (ws1_1[k.toNat]'hk_ws1).toNat < h.cur_vars.toNat := by
                                have h1 : (ws1_1[k.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                    rw [hidx_k]; exact hk_ws1)).toNat %
                                    2 ^ 64 < h.cur_vars.toNat := by assumption
                                simp only [hidx_k] at h1
                                have := (ws1_1[k.toNat]'hk_ws1).isLt; omega
                              have hav_ml : (ws1_1[k.toNat]'hk_ws1).toNat < mrk1.length := by omega
                              have hmrk_eq0 :
                                  mrk1[(ws1_1[k.toNat]'hk_ws1).toNat]?.getD 0#8 = 0#8 := by
                                have h1 : BitVec.setWidth 32
                                    (mrk1[(ws1_1[k.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                      rw [hidx_k]; exact hk_ws1)).toNat]'(by
                                      simp only [hidx_k]; exact hav_ml)) =
                                    0#32 := by assumption
                                simp only [hidx_k] at h1
                                rw [List.getElem?_eq_getElem hav_ml, Option.getD_some]
                                exact (bv8_zext32_eq0_iff _).mp h1
                              have hpush := anaMarksCov_push (h := h.set_min_clr_len w)
                                hmv_lt hcv_le hml1 hwl1 hcov1
                                hav_lt hmrk_eq0 (by decide : (1#8 : BitVec 8) ≠ 0#8)
                              have hw_lt : w.toNat < h.cur_vars.toNat := hpush.1
                              have hw_ws1 : w.toNat < ws1_1.length := by omega
                              have hk_mul4 : (k * 4#64).toNat / 4 = k.toNat := by
                                rw [BitVec.toNat_mul]; exact hidx_k
                              have hw_mul4 : (w * 4#64).toNat / 4 = w.toNat := by
                                rw [BitVec.toNat_mul]; exact idx_mul4_div4 (by omega)
                              have hw_mod4 : (w * 4#64).toNat % 4 = 0 := by
                                rw [BitVec.toNat_mul]
                                have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
                                rw [h4, Nat.mod_eq_of_lt (by omega : w.toNat * 4 < 2 ^ 64)]
                                omega
                              have hav_bv :
                                  BitVec.ofNat 32 (ws1_1[k.toNat]'hk_ws1).toNat =
                                    ws1_1[k.toNat]'hk_ws1 := by
                                apply BitVec.eq_of_toNat_eq
                                simp
                              dsimp only
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i pk_w hpw hpk_w hm_w
                                  refine ⟨pk_m, pk_w, hpk_m.trans hml1, hpk_w.trans hwl1, ?_,
                                    by framecalc⟩
                                  rw [hpm, hpw]
                                  simp only [hk_mul4, hw_mul4]
                                  have hcov2 := hpush.2
                                  have hsh : (h.set_min_clr_len w).set_min_clr_len
                                      ((h.set_min_clr_len w).min_clr_len + 1#64) =
                                      h.set_min_clr_len (w + 1) := by cases h; rfl
                                  have hmw : (h.set_min_clr_len w).min_clr_len = w := rfl
                                  rw [hsh, hmw, hav_bv] at hcov2
                                  exact hcov2
                          · ftactic =>
                              exact ⟨mrk1, ws1_1, hml1, hwl1, hcov1, by framecalc⟩
                          · ftactic =>
                              exact ⟨mrk1, ws1_1, hml1, hwl1, hcov1, by framecalc⟩
                  · ftactic =>
                      have hm1_u := hm1; unfold RbTail at hm1_u
                      sym =>
                        fsteps_nogrp
                        ftactic => {
                      clear hm1_u
                      refine wp_join_group (ts := [i64])
                        (fun (w2, ()) m2 => LoopState w2 m2) ?_ ?_
                      · rintro _ ⟨w2, ⟨⟩⟩ m2 ⟨mrk2, ws1_2, hml2, hwl2, hcov2, hm2⟩
                        clear hm1
                        unfold RbTail at hm2
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group (ts := []) (fun () m' => Q () m') ?_ ?_
                            · rintro _ ⟨⟩ m' hq'
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                ftactic => exact hq'
                            · intro Js hJret
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine restore_bump_clear_wp hBump hClr hpre.m6 hl hprob0
                                      hml2 hwl2 hcov2 ?_ (fun m' hq' => hJret () m' hq') hQ
                                    rw [restoreBumpMem_carve_focus, restoreRest_upd_mrk_ws1,
                                      ← ArrSet.congr_hdr (h := h) (h' := h.set_min_clr_len w2) rfl,
                                      ← hF hp h (h.set_min_clr_len w2) ⟨rfl, rfl, rfl⟩]
                                    dsimp only [FullHdr.set_min_clr_len]
                                    framecalc
                                · ftactic =>
                                    have hw2_0 : w2 = 0#64 := by
                                      apply BitVec.eq_of_toNat_eq
                                      have h1 : ¬ (0#64 : BitVec 64).toNat < w2.toNat := by
                                        assumption
                                      change ¬ 0 < w2.toNat at h1
                                      change w2.toNat = 0; omega
                                    subst hw2_0
                                    let h1 := h.set_min_clr_len 0#64
                                    let vs1 : ArrVals :=
                                      { vs with mark := mrk2, work_stk1 := ws1_2 }
                                    refine hQ h1 ext vs1 _
                                      { hdr := ⟨rfl, rfl, rfl⟩, m6 := hpre.m6
                                        ext_w2a := hExtRefl ext
                                        lengths := restoreBumpLengthsOk_upd hl
                                          (by change (0#64 : BitVec 64).toNat ≤ _
                                              exact Nat.zero_le _)
                                          hml2 hwl2
                                        values_eq := rfl, flags_eq := rfl, level_eq := rfl
                                        reason_eq := rfl, tmp_lits_eq := rfl, arena_eq := rfl
                                        mrk_zero := mrkZero_of_anaMarksCov_zero hcov2 rfl
                                        probing_zero := fun _ => rfl
                                        probing_nz := fun hn => absurd hprob0 hn } ?_
                                    change (RestoreBumpMem hp h1 ext vs1 ⋆ F hp h1 ⋆ R) _
                                    rw [restoreBumpMem_carve_focus, restoreRest_upd_mrk_ws1,
                                      ← ArrSet.congr_hdr (h := h) (h' := h1) rfl,
                                      ← hF hp h h1 ⟨rfl, rfl, rfl⟩]
                                    dsimp only [h1, vs1, FullHdr.set_min_clr_len]
                                    framecalc
                      · intro _ hAfter2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have htlen_le : h.tmp_len.toNat ≤ h.cur_vars.toNat := by assumption
                              refine wp_loop_inv (ts := [i64, i64])
                                (fun (w2, ti, ()) m2 => ti.toNat ≤ h.tmp_len.toNat ∧
                                  LoopState w2 m2)
                                (fun (_, ti, ()) _ => ti.toNat) ?_ ?_
                              · intro _ hL2
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact ⟨Nat.le_refl _, mrk1, ws1_1, hml1, hwl1, hcov1,
                                      by framecalc⟩
                              · rintro _ ⟨w2, ti, ⟨⟩⟩ m2 ⟨hti_le, mrk2, ws1_2, hml2, hwl2, hcov2,
                                  hm2⟩ hL2
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hti_pos : 0 < ti.toNat := by
                                        have h1 : (0#64 : BitVec 64).toNat < ti.toNat := by
                                          assumption
                                        simpa using h1
                                      have hti1_to : (ti - 1#64).toNat = ti.toNat - 1 :=
                                        bv64_sub1_toNat_of_pos hti_pos
                                      have hti1_lt : (ti - 1#64).toNat < h.tmp_len.toNat := by omega
                                      have hti1_tmp : (ti - 1#64).toNat < vs.tmp_lits.length := by
                                        omega
                                      have hidx_ti :
                                          (ti - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                            (ti - 1#64).toNat :=
                                        idx_mul4_div4 (by omega)
                                      refine wp_join_group (ts := [i64])
                                        (fun (w3, ()) m3 => LoopState w3 m3) ?_ ?_
                                      · rintro _ ⟨w3, ⟨⟩⟩ m3 hst3
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            have hti1 : (ti - 1).toNat = ti.toNat - 1 := hti1_to
                                            omega
                                          ftactic =>
                                            have hti1 : (ti - 1).toNat = ti.toNat - 1 := hti1_to
                                            exact ⟨by omega, hst3⟩
                                      · intro _ hJ2
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              rename_i pk_m hpm hpk_m _ _ pk_w hpw hpk_w _
                                              let tv :=
                                                (vs.tmp_lits[(ti - 1#64).toNat]'hti1_tmp) >>> 1
                                              have htv_lt : tv.toNat < h.cur_vars.toNat := by
                                                have h1 :
                                                    ((vs.tmp_lits[(ti - 1#64).toNat * (4 % 2 ^ 64) %
                                                      2 ^ 64 / 4]'(by
                                                        rw [hidx_ti]; exact hti1_tmp)) >>>
                                                      1).toNat % 2 ^ 64 <
                                                      h.cur_vars.toNat := by assumption
                                                simp only [hidx_ti] at h1
                                                change tv.toNat % 2 ^ 64 < h.cur_vars.toNat at h1
                                                have := tv.isLt; omega
                                              have htv_ml : tv.toNat < mrk2.length := by omega
                                              have hmrk_eq0 : mrk2[tv.toNat]?.getD 0#8 = 0#8 := by
                                                have h1 : BitVec.setWidth 32
                                                    (mrk2[((vs.tmp_lits[(ti - 1#64).toNat *
                                                      (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                                        rw [hidx_ti]; exact hti1_tmp)) >>>
                                                      1).toNat]'(by
                                                      simp only [hidx_ti]; exact htv_ml)) =
                                                    0#32 := by assumption
                                                simp only [hidx_ti] at h1
                                                rw [List.getElem?_eq_getElem htv_ml,
                                                  Option.getD_some]
                                                exact (bv8_zext32_eq0_iff _).mp h1
                                              have hpush := anaMarksCov_push
                                                (h := h.set_min_clr_len w2) hmv_lt hcv_le hml2
                                                hwl2 hcov2 htv_lt hmrk_eq0
                                                (by decide : (1#8 : BitVec 8) ≠ 0#8)
                                              have hw2_lt : w2.toNat < h.cur_vars.toNat := hpush.1
                                              have hti_mul4 :
                                                  ((ti - 1#64) * 4#64).toNat / 4 =
                                                    (ti - 1#64).toNat := by
                                                rw [BitVec.toNat_mul]; exact hidx_ti
                                              have hw2_mul4 : (w2 * 4#64).toNat / 4 = w2.toNat := by
                                                rw [BitVec.toNat_mul]
                                                exact idx_mul4_div4 (by omega)
                                              have htv_bv : BitVec.ofNat 32 tv.toNat = tv := by
                                                apply BitVec.eq_of_toNat_eq
                                                simp
                                              refine ⟨pk_m, pk_w, hpk_m.trans hml2,
                                                hpk_w.trans hwl2, ?_, by framecalc⟩
                                              rw [hpm, hpw]
                                              simp only [hti_mul4, hw2_mul4]
                                              have hcov3 := hpush.2
                                              have hsh : (h.set_min_clr_len w2).set_min_clr_len
                                                  ((h.set_min_clr_len w2).min_clr_len + 1#64) =
                                                  h.set_min_clr_len (w2 + 1) := by cases h; rfl
                                              have hmw : (h.set_min_clr_len w2).min_clr_len =
                                                  w2 := rfl
                                              rw [hsh, hmw, htv_bv] at hcov3
                                              exact hcov3
                                          · ftactic =>
                                              exact ⟨mrk2, ws1_2, hml2, hwl2, hcov2, by framecalc⟩
                                          · ftactic =>
                                              exact ⟨mrk2, ws1_2, hml2, hwl2, hcov2, by framecalc⟩
                                          · ftactic =>
                                              exact ⟨mrk2, ws1_2, hml2, hwl2, hcov2, by framecalc⟩
                                          · ftactic =>
                                              exact ⟨mrk2, ws1_2, hml2, hwl2, hcov2, by framecalc⟩
                                  · ftactic =>
                                      exact ⟨mrk2, ws1_2, hml2, hwl2, hcov2, by framecalc⟩
                          · ftactic =>
                              exact ⟨mrk1, ws1_1, hml1, hwl1, hcov1, by framecalc⟩ }
        · intro _ hAnaJ
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨Nat.le_refl _, rfl⟩
            · ftactic =>
                have hle : h.res_sz.toNat ≤ h.cur_vars.toNat := by
                  have h1 : ¬ h.cur_vars < h.res_sz := by assumption
                  bv_omega
                exact ⟨hle, rfl⟩

public theorem kissat_restore_bump_analyzed_mode_wp (Γ : Env)
    (hBump : Γ.Has "kissat_bump_analyzed" bumpAnalyzedSpec)
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec) :
    ∀ a m Q X, Spec.Analyze.restoreBumpAnaModeSpec a m Q X →
      Func.wp Γ kissat_restore_bump_analyzed_mode_body a m Q X :=
  fun a m Q X hs =>
    kissat_restore_bump_analyzed_mode_wp_framed Γ analyzeEmpFrame (ExtRel := M6ExtW2aRel)
      M6ExtW2aRel.refl (fun _ _ _ _ => rfl)
      hBump (hClr.of_le (restoreResetSpecWith_of_spec fun _ _ _ _ => rfl))
      a m Q X (restoreBumpSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
