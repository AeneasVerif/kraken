/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_gates
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_ites
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find_units_equivs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_forward_subsume
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CongTopHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CongTopAttach
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CongTopWorklist
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Proof of `kissat_congruence` (`Proofs.Congruence.kissat_congruence`)

FrameCalc V2 WP proof of `kissat_congruence_wp : Γ.Has "kissat_congruence" congDenseSpec`.
Zero `FullMem`, zero `public section`, zero `Proof.*`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

private theorem cg_gcap_bounds (scr_cap : BitVec 64) (hsc_ge : 256 ≤ scr_cap.toNat)
    (hsc_lt : scr_cap.toNat < dimacsBound) :
    let g_cap0 := (scr_cap * 3#64) >>> BitVec.signExtend 64 3#32
    g_cap0.toNat ≤ 3 * scr_cap.toNat / 8 ∧
      (0x03FFFFFF#64 < g_cap0 → (0x03FFFFFF#64 : BitVec 64).toNat ≤ 3 * scr_cap.toNat / 8 ∧
        (0x03FFFFFF#64 : BitVec 64).toNat ≤ 67108863) ∧
      (¬0x03FFFFFF#64 < g_cap0 → g_cap0.toNat ≤ 67108863) := by
  unfold dimacsBound at hsc_lt
  have h3 : (scr_cap * 3#64).toNat = 3 * scr_cap.toNat := by bv_omega
  have hse : BitVec.signExtend 64 3#32 = 3#64 := by decide
  have hr : ((scr_cap * 3#64) >>> BitVec.signExtend 64 3#32).toNat = 3 * scr_cap.toNat / 8 := by
    rw [hse, show (scr_cap * 3#64) >>> 3#64 = (scr_cap * 3#64) >>> (3#64 : BitVec 64).toNat
      from rfl, BitVec.toNat_ushiftRight, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.shiftRight_eq_div_pow, h3]
  have hmax : (0x03FFFFFF#64 : BitVec 64).toNat = 67108863 := by decide
  refine ⟨by rw [hr]; exact Nat.le_refl _, fun hlt => ⟨?_, by rw [hmax]; exact Nat.le_refl _⟩,
    fun hle => ?_⟩
  · have h1 := BitVec.lt_def.mp hlt; rw [hmax, hr] at h1; omega
  · have h1 := BitVec.not_lt.mp hle; have h2 := BitVec.le_def.mp h1; rw [hmax] at h2; exact h2

private theorem cg_bv64_shl_nat1_top (x : BitVec 64) : (x <<< (1 : Nat)) = x <<< 1#64 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]

private theorem cg_coreState_rebase {F0 : CNF Nat} {F_cur : List (List Nat)}
    {big : List ArrayFieldTag} {h0 ha hb : FullHdr} {vs0 vsa vsb : ArrVals}
    (ha_st : CongCoreState F0 F_cur big h0 ha vs0 vsa)
    (hb_st : CongCoreState F0 F_cur big ha hb vsa vsb) :
    CongCoreState F0 F_cur big h0 hb vs0 vsb :=
  ⟨hb_st.arr_lens, hb_st.core, ha_st.hdr.trans hb_st.hdr,
    hb_st.arena_refs.trans ha_st.arena_refs, hb_st.repr_inv⟩

private theorem cg_dense_prop_core (Γ : Env)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64} {hp : BitVec 64}
    {J_out : Cont [.bool]} (retFalse : Arg Val .bool)
    (hret : retFalse = .imm false ∨ retFalse = .var false)
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m)
    (hJ : ∀ (e' : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      vs'.scratch_buf = vs.scratch_buf →
      (e' = true → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' →
      J_out (e', ()) m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, (.imm 152, ()))⟩ fun p1 =>
       .load i64 (.var p1.1) fun l1 =>
       .let_ ⟨.add i64, (.var hp, (.imm 144, ()))⟩ fun p2 =>
       .load i64 (.var p2.1) fun l2 =>
       .let_ ⟨.cmp .ult i64 .bool rfl, (.var l1, (.var l2, ()))⟩ fun pc =>
       .jnz (.var pc.1)
         (.call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (.var hp, ()) fun pr =>
          .jnz (.var pr.1) (.jump J_out (retFalse, ())) (.jump J_out (.imm true, ())))
         (.jump J_out (retFalse, ()))) m := by
  by_cases hlt : h.propagated.toNat < h.trail_end.toNat
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have hm_dp : (Eq (h.At hp) ⋆ ArrSet h densePropArrs vs ⋆
              (ArrSet h (congAllArrs.filter (· ∉ densePropArrs)) vs ⋆ R)) m := by
            rw [cg_carve_denseProp] at hm; framecalc
          c0_hcall hDenseProp
          refine ⟨h, F0, F_cur, vs, ArrSet h (congAllArrs.filter (· ∉ densePropArrs)) vs ⋆ R,
            hst.core.bounds, (fun _ ha => hst.arr_lens _ (densePropArrs_sub_all ha)),
            cg_coreDense_to_level0 hst.core, hst.core.nodup, hst.core.dense_nonzero,
            hm_dp,
            fun ok h' vs' m' hfr hdb' hlen' hlw' hnd' hte' _h_t h_f hm' => ?_⟩
          let vs_m := cgOverlay densePropArrs vs' vs
          have hst' := cg_coreState_of_denseProp hst hfr hdb' hlen' hlw' hnd' hte'
          have hlm' : CongLitMarksClear h'.max_vars.toNat vs_m.lit_mark := by
            change CongLitMarksClear h'.max_vars.toNat (vs_m.get .lit_mark)
            rw [cgOverlay_not_mem (a := .lit_mark) (by decide)]
            have : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.hdr.cfg
            rw [this]; exact hlm
          have hm_all : (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs_m ⋆ R) m' := by
            rw [cgOverlay_arrSet densePropArrs_sub_all congAllArrs_nodup (by decide)]
            have hre : ArrSet h' (congAllArrs.filter (· ∉ densePropArrs)) vs =
                ArrSet h (congAllArrs.filter (· ∉ densePropArrs)) vs :=
              (ArrSet.congr_hdr hfr.hdr.cfg).symm
            rw [hre]; framecalc
          have hscr_m : vs_m.scratch_buf = vs.scratch_buf :=
            cgOverlay_not_mem (sub := densePropArrs) (a := .scratch_buf) (by decide)
          by_cases hok : ok = true
          · subst hok
            rcases hret with rfl | rfl <;>
              (sym => fsteps_nogrp; ftactic =>
                exact hJ false h' vs_m m' hst' hlm' hscr_m (fun h => by cases h) hm_all)
          · have hokf : ok = false := Bool.eq_false_iff.mpr hok; subst hokf
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hJ true h' vs_m m' hst' hlm' hscr_m (fun _ => (h_f rfl).1) hm_all
  · rcases hret with rfl | rfl <;>
      (sym => fsteps_nogrp; ftactic =>
        exact hJ false h vs m hst hlm rfl (fun h => by cases h) hm)

private theorem cg_dense_prop_step (Γ : Env)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64} {hp : BitVec 64}
    {J_out : Cont [.bool]} {early20 : Bool}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (huns : early20 = true → F0.Unsat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m)
    (hJ : ∀ (e' : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      vs'.scratch_buf = vs.scratch_buf →
      (e' = true → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' →
      J_out (e', ()) m') :
    wp Γ Q X (.jnz (.var early20) (.jump J_out (.var early20, ()))
      (.let_ ⟨.add i64, (.var hp, (.imm 152, ()))⟩ fun p1 =>
       .load i64 (.var p1.1) fun l1 =>
       .let_ ⟨.add i64, (.var hp, (.imm 144, ()))⟩ fun p2 =>
       .load i64 (.var p2.1) fun l2 =>
       .let_ ⟨.cmp .ult i64 .bool rfl, (.var l1, (.var l2, ()))⟩ fun pc =>
       .jnz (.var pc.1)
         (.call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (.var hp, ()) fun pr =>
          .jnz (.var pr.1) (.jump J_out (.var early20, ())) (.jump J_out (.imm true, ())))
         (.jump J_out (.var early20, ())))) m := by
  by_cases he : early20 = true
  · subst he; sym => fsteps_nogrp; ftactic => exact hJ true h vs m hst hlm rfl huns hm
  · have hef : early20 = false := Bool.eq_false_iff.mpr he; subst hef
    sym =>
      fstep
      ftactic =>
        exact cg_dense_prop_core Γ hDenseProp (.var false) (Or.inr rfl) hst hlm hm hJ

private def cg_post_wkl_expr {V : Ty → Type} {L : List Ty → Type}
    (hp tick_lim g_len g_cap pScr nlits d0 cv1 pTmk : V i64) (p14 : V .bool) :
    Expr V L [i64] :=
  .group (sig := [[i64, .bool]]) (fun _Jw => .cons (fun pw =>
    .let_ ⟨.add i64, (.var hp, (.imm 104, ()))⟩ fun aw1 =>
    .load i64 (.var aw1.1) fun wvec =>
    .let_ ⟨.add i64, (.var hp, (.imm 120, ()))⟩ fun aw2 =>
    .load i64 (.var aw2.1) fun wstk =>
    cg_flush_defrag_expr hp nlits wvec wstk
      (cg_tail_expr hp tick_lim cv1 pTmk pw.2.1)) .nil)
  fun Jw => cg_worklist_setup_expr Jw.1 hp tick_lim g_len g_cap pScr nlits d0 p14

private def cg_mid_s3_expr {V : Ty → Type} {L : List Ty → Type}
    (hp tick_lim g_len g_cap pScr nlits d0 cv1 pTmk : V i64) (p13 : V .bool) :
    Expr V L [i64] :=
  .group (sig := [[.bool]]) (fun _Js => .cons (fun p14 =>
    cg_post_wkl_expr hp tick_lim g_len g_cap pScr nlits d0 cv1 pTmk p14.1) .nil)
  fun Js => .jnz (.var p13) (.jump Js.1 (.var p13, ()))
    (.let_ ⟨.add i64, (.var hp, (.imm 152, ()))⟩ fun p1 =>
     .load i64 (.var p1.1) fun l1 =>
     .let_ ⟨.add i64, (.var hp, (.imm 144, ()))⟩ fun p2 =>
     .load i64 (.var p2.1) fun l2 =>
     .let_ ⟨.cmp .ult i64 .bool rfl, (.var l1, (.var l2, ()))⟩ fun pc =>
     .jnz (.var pc.1)
       (.call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (.var hp, ()) fun pr =>
        .jnz (.var pr.1) (.jump Js.1 (.var p13, ())) (.jump Js.1 (.imm true, ())))
       (.jump Js.1 (.var p13, ())))

private def cg_mid_s2_expr {V : Ty → Type} {L : List Ty → Type}
    (hp tick_lim g_len g_cap pScr nlits d0 cv1 pTmk : V i64) (p12 : V .bool) :
    Expr V L [i64] :=
  .group (sig := [[.bool]]) (fun _Js => .cons (fun p13 =>
    cg_mid_s3_expr hp tick_lim g_len g_cap pScr nlits d0 cv1 pTmk p13.1) .nil)
  fun Js => .jnz (.var p12) (.jump Js.1 (.var p12, ()))
    (.call (as := [i64]) (bs := [i64]) "kissat_congruence_find_units_equivs"
       (.var hp, ()) fun r =>
     .let_ ⟨.cmp .eq i64 .bool rfl, (.var r.1, (.imm 20, ()))⟩ fun cr =>
     .jnz (.var cr.1) (.jump Js.1 (.imm true, ())) (.jump Js.1 (.var p12, ())))

private def cg_mid_expr {V : Ty → Type} {L : List Ty → Type}
    (hp tick_lim g_len g_cap pScr nlits d0 cv1 pTmk : V i64) : Expr V L [i64] :=
  .group (sig := [[.bool]]) (fun _Js => .cons (fun p12 =>
    cg_mid_s2_expr hp tick_lim g_len g_cap pScr nlits d0 cv1 pTmk p12.1) .nil)
  fun Js =>
  .let_ ⟨.add i64, (.var hp, (.imm 152, ()))⟩ fun p1 =>
  .load i64 (.var p1.1) fun l1 =>
  .let_ ⟨.add i64, (.var hp, (.imm 144, ()))⟩ fun p2 =>
  .load i64 (.var p2.1) fun l2 =>
  .let_ ⟨.cmp .ult i64 .bool rfl, (.var l1, (.var l2, ()))⟩ fun pc =>
  .jnz (.var pc.1)
    (.call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (.var hp, ()) fun pr =>
     .jnz (.var pr.1) (.jump Js.1 (.imm false, ())) (.jump Js.1 (.imm true, ())))
    (.jump Js.1 (.imm false, ()))

private theorem cg_post_wkl_wp (Γ : Env)
    (hWkl : Γ.Has "kissat_congruence_worklist" congWorklistSpec)
    (hFwd : Γ.Has "kissat_congruence_forward_subsume" congFwdSubsumeSpec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h1 h3 h6 : FullHdr} {vs0 vs3 vs6 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m6 : Mem 64}
    {hp tick_lim g_len g_cap nlits d0 : BitVec 64} {e3 : Bool}
    (hscr_6 : 256 ≤ h6.scratch_cap.toNat)
    (hg_cap6 : g_cap.toNat ≤ 3 * h6.scratch_cap.toNat / 8)
    (hg_cap67 : g_cap.toNat ≤ 67108863)
    (hnlits0 : nlits.toNat = 2 * h3.cur_vars.toNat)
    (hnlits6 : nlits.toNat = 2 * h6.cur_vars.toNat)
    (hcv10 : h1.cur_vars = h0.cur_vars)
    (htmk10 : h1.tarjan_mark = h0.tarjan_mark)
    (hst3 : CongCoreState F0 F_cur congAllArrs h0 h3 vs0 vs3)
    (hst6 : CongCoreState F0 F_cur congAllArrs h0 h6 vs0 vs6)
    (hlm6 : CongLitMarksClear h6.max_vars.toNat vs6.lit_mark)
    (hgates6 : CongGateSeqOk congAndArityMax F_cur h6.cur_vars.toNat vs6.scratch_buf
      g_len.toNat 0)
    (huns3 : e3 = true → F0.Unsat)
    (hm6 : (Eq (h6.At hp) ⋆ ArrSet h6 congAllArrs vs6 ⋆ R) m6)
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (cg_post_wkl_expr hp tick_lim g_len g_cap h6.scratch_buf nlits d0 h1.cur_vars
      h1.tarjan_mark e3) m6 := by
  unfold cg_post_wkl_expr
  refine wp_join_group (ts := [i64, .bool])
    (fun (d, e4, ()) m7 => ∃ h7 vs7,
      CongCoreState F0 F_cur congAllArrs h0 h7 vs0 vs7 ∧
      CongLitMarksClear h7.max_vars.toNat vs7.lit_mark ∧
      (e4 = true → F0.Unsat) ∧
      (Eq (h7.At hp) ⋆ ArrSet h7 congAllArrs vs7 ⋆ R) m7)
    (fun _ ⟨d, e4, ⟨⟩⟩ m7 ⟨h7, vs7, hst7, hlm7, huns4, hm7⟩ => by
      have hnlits7 : nlits.toNat = 2 * h7.cur_vars.toNat := by
        rw [hst7.hdr.cur_vars, ← hst3.hdr.cur_vars]; exact hnlits0
      sym =>
        fsteps_nogrp
        ftactic =>
          refine cg_flush_defrag_wp Γ hDefrag hnlits7 hst7 hm7
            fun hd vsd md hstd hlmd_e hmd => ?_
          have hlmd : CongLitMarksClear hd.max_vars.toNat vsd.lit_mark := by
            change CongLitMarksClear hd.max_vars.toNat vsd.lit_mark
            rw [hlmd_e, show hd.max_vars = h7.max_vars from
              (congrArg FullHdrCfg.max_vars hstd.hdr.cfg).trans
                (congrArg FullHdrCfg.max_vars hst7.hdr.cfg).symm]
            exact hlm7
          rw [htmk10]
          exact cg_tail_wp Γ hFwd hcv10 hstd hlmd huns4 hmd hQ)
    fun Jw hJw => cg_worklist_setup_wp Γ hWkl hscr_6 hg_cap6 hg_cap67 hnlits6
      hst6 hlm6 hgates6 huns3 hm6 fun d e4 hb vsb mb hstb hlmb hunsb hmb =>
        hJw (d, e4, ()) mb ⟨hb, vsb, hstb, hlmb, hunsb, hmb⟩

private theorem cg_mid_s3_wp (Γ : Env)
    (hWkl : Γ.Has "kissat_congruence_worklist" congWorklistSpec)
    (hFwd : Γ.Has "kissat_congruence_forward_subsume" congFwdSubsumeSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h1 h3 h5 : FullHdr} {vs0 vs3 vs5 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m5 : Mem 64}
    {hp tick_lim g_len g_cap nlits d0 : BitVec 64} {e2 : Bool}
    (hscr_ge : 256 ≤ h3.scratch_cap.toNat)
    (hg_cap : g_cap.toNat ≤ 3 * h3.scratch_cap.toNat / 8)
    (hg_cap67 : g_cap.toNat ≤ 67108863)
    (hnlits0 : nlits.toNat = 2 * h3.cur_vars.toNat)
    (hcv10 : h1.cur_vars = h0.cur_vars)
    (htmk10 : h1.tarjan_mark = h0.tarjan_mark)
    (hst3 : CongCoreState F0 F_cur congAllArrs h0 h3 vs0 vs3)
    (hgates3 : CongGateSeqOk congAndArityMax F_cur h3.cur_vars.toNat vs3.scratch_buf
      g_len.toNat 0)
    (hst5 : CongCoreState F0 F_cur congAllArrs h0 h5 vs0 vs5)
    (hlm5 : CongLitMarksClear h5.max_vars.toNat vs5.lit_mark)
    (hscr5 : vs5.scratch_buf = vs3.scratch_buf)
    (huns2 : e2 = true → F0.Unsat)
    (hm5 : (Eq (h5.At hp) ⋆ ArrSet h5 congAllArrs vs5 ⋆ R) m5)
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (cg_mid_s3_expr hp tick_lim g_len g_cap h3.scratch_buf nlits d0 h1.cur_vars
      h1.tarjan_mark e2) m5 := by
  unfold cg_mid_s3_expr
  refine wp_join_group (ts := [.bool])
    (fun (e3, ()) m6 => ∃ h6 vs6,
      CongCoreState F0 F_cur congAllArrs h0 h6 vs0 vs6 ∧
      CongLitMarksClear h6.max_vars.toNat vs6.lit_mark ∧
      vs6.scratch_buf = vs3.scratch_buf ∧ (e3 = true → F0.Unsat) ∧
      (Eq (h6.At hp) ⋆ ArrSet h6 congAllArrs vs6 ⋆ R) m6)
    (fun _ ⟨e3, ⟨⟩⟩ m6 ⟨h6, vs6, hst6, hlm6, hscr6, huns3, hm6⟩ => by
      have hsc_e6 : h6.cfg.scratch_cap = h3.cfg.scratch_cap :=
        (congrArg FullHdrCfg.scratch_cap hst6.hdr.cfg).trans
          (congrArg FullHdrCfg.scratch_cap hst3.hdr.cfg).symm
      have hscr_6 : 256 ≤ h6.scratch_cap.toNat := by
        change 256 ≤ h6.cfg.scratch_cap.toNat; rw [hsc_e6]; exact hscr_ge
      have hg_cap6 : g_cap.toNat ≤ 3 * h6.scratch_cap.toNat / 8 := by
        change g_cap.toNat ≤ 3 * h6.cfg.scratch_cap.toNat / 8; rw [hsc_e6]; exact hg_cap
      have hnlits6 : nlits.toNat = 2 * h6.cur_vars.toNat := by
        rw [hst6.hdr.cur_vars, ← hst3.hdr.cur_vars]; exact hnlits0
      have hgates6 : CongGateSeqOk congAndArityMax F_cur h6.cur_vars.toNat
          vs6.scratch_buf g_len.toNat 0 := by
        rw [hscr6, hst6.hdr.cur_vars, ← hst3.hdr.cur_vars]; exact hgates3
      have hscr_b : h6.cfg.scratch_buf = h3.cfg.scratch_buf :=
        (congrArg FullHdrCfg.scratch_buf hst6.hdr.cfg).trans
          (congrArg FullHdrCfg.scratch_buf hst3.hdr.cfg).symm
      change wp Γ Q X (cg_post_wkl_expr hp tick_lim g_len g_cap h3.cfg.scratch_buf nlits d0
        h1.cur_vars h1.tarjan_mark e3) m6
      rw [← hscr_b]
      exact cg_post_wkl_wp Γ hWkl hFwd hDefrag hscr_6 hg_cap6 hg_cap67 hnlits0 hnlits6 hcv10
        htmk10 hst3 hst6 hlm6 hgates6 huns3 hm6 hQ)
    fun Js hJs => cg_dense_prop_step Γ hDenseProp hst5 hlm5 huns2 hm5
      fun e' h' vs' m' hst' hlm' hscr' huns' hm' =>
        hJs (e', ()) m' ⟨h', vs', hst', hlm', hscr'.trans hscr5, huns', hm'⟩

private theorem cg_mid_s2_wp (Γ : Env)
    (hUnits : Γ.Has "kissat_congruence_find_units_equivs" congFindUnitsEquivsSpec)
    (hWkl : Γ.Has "kissat_congruence_worklist" congWorklistSpec)
    (hFwd : Γ.Has "kissat_congruence_forward_subsume" congFwdSubsumeSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h1 h3 h4 : FullHdr} {vs0 vs3 vs4 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m4 : Mem 64}
    {hp tick_lim g_len g_cap nlits d0 : BitVec 64} {e1 : Bool}
    (hscr_ge : 256 ≤ h3.scratch_cap.toNat)
    (hg_cap : g_cap.toNat ≤ 3 * h3.scratch_cap.toNat / 8)
    (hg_cap67 : g_cap.toNat ≤ 67108863)
    (hnlits0 : nlits.toNat = 2 * h3.cur_vars.toNat)
    (hcv10 : h1.cur_vars = h0.cur_vars)
    (htmk10 : h1.tarjan_mark = h0.tarjan_mark)
    (hst3 : CongCoreState F0 F_cur congAllArrs h0 h3 vs0 vs3)
    (hgates3 : CongGateSeqOk congAndArityMax F_cur h3.cur_vars.toNat vs3.scratch_buf
      g_len.toNat 0)
    (hst4 : CongCoreState F0 F_cur congAllArrs h0 h4 vs0 vs4)
    (hlm4 : CongLitMarksClear h4.max_vars.toNat vs4.lit_mark)
    (hscr4 : vs4.scratch_buf = vs3.scratch_buf)
    (huns1 : e1 = true → F0.Unsat)
    (hm4 : (Eq (h4.At hp) ⋆ ArrSet h4 congAllArrs vs4 ⋆ R) m4)
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (cg_mid_s2_expr hp tick_lim g_len g_cap h3.scratch_buf nlits d0 h1.cur_vars
      h1.tarjan_mark e1) m4 := by
  unfold cg_mid_s2_expr
  refine wp_join_group (ts := [.bool])
    (fun (e2, ()) m5 => ∃ h5 vs5, CongCoreState F0 F_cur congAllArrs h0 h5 vs0 vs5 ∧
      CongLitMarksClear h5.max_vars.toNat vs5.lit_mark ∧
      vs5.scratch_buf = vs3.scratch_buf ∧ (e2 = true → F0.Unsat) ∧
      (Eq (h5.At hp) ⋆ ArrSet h5 congAllArrs vs5 ⋆ R) m5)
    (fun _ ⟨e2, ⟨⟩⟩ m5 ⟨h5, vs5, hst5, hlm5, hscr5, huns2, hm5⟩ =>
      cg_mid_s3_wp Γ hWkl hFwd hDenseProp hDefrag hscr_ge hg_cap hg_cap67 hnlits0 hcv10 htmk10
        hst3 hgates3 hst5 hlm5 hscr5 huns2 hm5 hQ)
    fun Js hJs => by
      by_cases he1 : e1 = true
      · subst he1; sym => fsteps_nogrp; ftactic =>
          exact ⟨h4, vs4, hst4, hlm4, hscr4, huns1, hm4⟩
      · have he1f : e1 = false := Bool.eq_false_iff.mpr he1; subst he1f
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hm_fu : (Eq (h4.At hp) ⋆ ArrSet h4 congFindUnitsArrs vs4 ⋆
                  (ArrSet h4 (congAllArrs.filter (· ∉ congFindUnitsArrs)) vs4 ⋆ R)) m4 := by
                rw [cg_carve_findUnits] at hm4; framecalc
              c0_hcall hUnits
              refine ⟨F0, F_cur, h4, vs4,
                ArrSet h4 (congAllArrs.filter (· ∉ congFindUnitsArrs)) vs4 ⋆ R,
                (fun _ ha => hst4.arr_lens _ (congFindUnitsArrs_sub_all ha)),
                hst4.core, hlm4, hst4.repr_inv, hm_fu,
                fun r5 h5 vs5 m5 hcfg5 hlen5 hcore5 hlm5 hcv5 hfl5 hal5 htmp5 hmc5 hext5
                  hdel5 hd5 hrefs5 hrepr5 hr5 huns5 hm5 => ?_⟩
              let vs_m := cgOverlay congFindUnitsArrs vs5 vs4
              have hst5 := cg_coreState_of_sub_cong hst4
                ⟨hcfg5, hcv5, hfl5, hal5, htmp5, hmc5, hext5, hdel5, hd5⟩
                hlen5 hcore5 hrefs5 hrepr5 (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              have hlm5 : CongLitMarksClear h5.max_vars.toNat vs_m.lit_mark := by
                change CongLitMarksClear h5.max_vars.toNat (vs_m.get .lit_mark)
                rw [cgOverlay_mem (sub := congFindUnitsArrs) (a := .lit_mark) (by decide)]
                exact hlm5
              have hscr5 : vs_m.scratch_buf = vs3.scratch_buf := by
                change vs_m.get .scratch_buf = vs3.scratch_buf
                exact (cgOverlay_not_mem (sub := congFindUnitsArrs) (a := .scratch_buf)
                  (by decide)).trans hscr4
              have hm5_all : (Eq (h5.At hp) ⋆ ArrSet h5 congAllArrs vs_m ⋆ R) m5 := by
                rw [cgOverlay_arrSet congFindUnitsArrs_sub_all congAllArrs_nodup (by decide)]
                have hre : ArrSet h5 (congAllArrs.filter (· ∉ congFindUnitsArrs)) vs4 =
                    ArrSet h4 (congAllArrs.filter (· ∉ congFindUnitsArrs)) vs4 :=
                  (ArrSet.congr_hdr hcfg5).symm
                rw [hre]; framecalc
              by_cases hr20 : r5 = 20#64
              · subst hr20; sym => fsteps_nogrp; ftactic =>
                  exact ⟨h5, vs_m, hst5, hlm5, hscr5, fun _ => huns5 rfl, hm5_all⟩
              · sym => fsteps_nogrp; ftactic =>
                  exact ⟨h5, vs_m, hst5, hlm5, hscr5, (fun h => by cases h), hm5_all⟩

private theorem cg_mid_wp (Γ : Env)
    (hUnits : Γ.Has "kissat_congruence_find_units_equivs" congFindUnitsEquivsSpec)
    (hWkl : Γ.Has "kissat_congruence_worklist" congWorklistSpec)
    (hFwd : Γ.Has "kissat_congruence_forward_subsume" congFwdSubsumeSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h1 h3 : FullHdr} {vs0 vs3 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m3 : Mem 64}
    {hp tick_lim g_len g_cap nlits d0 : BitVec 64}
    (hscr_ge : 256 ≤ h3.scratch_cap.toNat)
    (hg_cap : g_cap.toNat ≤ 3 * h3.scratch_cap.toNat / 8)
    (hg_cap67 : g_cap.toNat ≤ 67108863)
    (hnlits0 : nlits.toNat = 2 * h3.cur_vars.toNat)
    (hcv10 : h1.cur_vars = h0.cur_vars)
    (htmk10 : h1.tarjan_mark = h0.tarjan_mark)
    (hst3 : CongCoreState F0 F_cur congAllArrs h0 h3 vs0 vs3)
    (hlm3 : CongLitMarksClear h3.max_vars.toNat vs3.lit_mark)
    (hgates3 : CongGateSeqOk congAndArityMax F_cur h3.cur_vars.toNat vs3.scratch_buf
      g_len.toNat 0)
    (hm3 : (Eq (h3.At hp) ⋆ ArrSet h3 congAllArrs vs3 ⋆ R) m3)
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (cg_mid_expr hp tick_lim g_len g_cap h3.scratch_buf nlits d0 h1.cur_vars
      h1.tarjan_mark) m3 := by
  unfold cg_mid_expr
  refine wp_join_group (ts := [.bool])
    (fun (e1, ()) m4 => ∃ h4 vs4, CongCoreState F0 F_cur congAllArrs h0 h4 vs0 vs4 ∧
      CongLitMarksClear h4.max_vars.toNat vs4.lit_mark ∧ vs4.scratch_buf = vs3.scratch_buf ∧
      (e1 = true → F0.Unsat) ∧ (Eq (h4.At hp) ⋆ ArrSet h4 congAllArrs vs4 ⋆ R) m4)
    (fun _ ⟨e1, ⟨⟩⟩ m4 ⟨h4, vs4, hst4, hlm4, hscr4, huns1, hm4⟩ =>
      cg_mid_s2_wp Γ hUnits hWkl hFwd hDenseProp hDefrag hscr_ge hg_cap hg_cap67 hnlits0 hcv10
        htmk10 hst3 hgates3 hst4 hlm4 hscr4 huns1 hm4 hQ)
    fun Js hJs => cg_dense_prop_core Γ hDenseProp (.imm false) (Or.inl rfl) hst3 hlm3 hm3
      fun e' h' vs' m' hst' hlm' hscr' huns' hm' =>
        hJs (e', ()) m' ⟨h', vs', hst', hlm', hscr', huns', hm'⟩

private theorem cg_post_clear_wp (Γ : Env)
    (hUnits : Γ.Has "kissat_congruence_find_units_equivs" congFindUnitsEquivsSpec)
    (hIte : Γ.Has "kissat_congruence_extract_ites" congExtractItesSpec)
    (hFid : Γ.Has "kissat_congruence_extract_gates" congExtractGatesSpec)
    (hWkl : Γ.Has "kissat_congruence_worklist" congWorklistSpec)
    (hFwd : Γ.Has "kissat_congruence_forward_subsume" congFwdSubsumeSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h1 : FullHdr} {vs0 vs_3 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mt : Mem 64}
    {hp tick_lim g_cap0 nlits d0 : BitVec 64}
    (hscr_ge : 256 ≤ h1.scratch_cap.toNat)
    (hgcap_eq : g_cap0 = (h1.scratch_cap * 3#64) >>> BitVec.signExtend 64 3#32)
    (hnlits : nlits.toNat = 2 * h1.cur_vars.toNat)
    (hcv10 : h1.cur_vars = h0.cur_vars)
    (htmk10 : h1.tarjan_mark = h0.tarjan_mark)
    (hst3 : CongCoreState F0 F_cur congAllArrs h0 h1 vs0 vs_3)
    (hlm3 : CongLitMarksClear h1.max_vars.toNat vs_3.lit_mark)
    (hmt : (Eq (h1.At hp) ⋆ ArrSet h1 congAllArrs vs_3 ⋆ R) mt)
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun _Js => .cons (fun g_cap =>
      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "kissat_congruence_extract_gates"
        (.var hp, (.imm 0, (.var g_cap.1, (.var tick_lim, ())))) fun g_len0 =>
      .group (sig := [[i64]]) (fun _Js => .cons (fun g_len =>
        .let_ ⟨.add i64, (.var hp, (.imm 112, ()))⟩ fun pa =>
        .load i64 (.var pa.1) fun p_ar =>
        .let_ ⟨.add i64, (.var hp, (.imm 64, ()))⟩ fun pv =>
        .load i64 (.var pv.1) fun p_vals =>
        cg_attach_loop_expr hp p_ar p_vals nlits
          (cg_mid_expr hp tick_lim g_len.1 g_cap.1 h1.scratch_buf nlits d0 h1.cur_vars
            h1.tarjan_mark)) .nil)
      fun Js =>
      .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun s1 =>
      .let_ ⟨.lshr i64, (.var g_cap.1, (.var s1.1, ()))⟩ fun gh =>
      .let_ ⟨.cmp .ule i64 .bool rfl, (.var g_len0.1, (.var gh.1, ()))⟩ fun cg =>
      .jnz (.var cg.1)
        (.let_ ⟨.trunc 64 32, (.var g_len0.1, ())⟩ fun gl32 =>
         .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun s2 =>
         .let_ ⟨.lshr i64, (.var g_cap.1, (.var s2.1, ()))⟩ fun gh2 =>
         .let_ ⟨.trunc 64 32, (.var gh2.1, ())⟩ fun gh32 =>
         .call (as := [i64, i32, i32, i64]) (bs := [i32]) "kissat_congruence_extract_ites"
           (.var hp, (.var gl32.1, (.var gh32.1, (.var tick_lim, ())))) fun gi =>
         .let_ ⟨.zext 32 64, (.var gi.1, ())⟩ fun gi64 => .jump Js.1 (.var gi64.1, ()))
        (.jump Js.1 (.var g_len0.1, ()))) .nil)
    fun Js =>
    .let_ ⟨.cmp .ugt i64 .bool rfl, (.var g_cap0, (.imm 67108863, ()))⟩ fun cu =>
    .jnz (.var cu.1) (.jump Js.1 (.imm 67108863, ())) (.jump Js.1 (.var g_cap0, ()))) mt := by
  have hsc_lt := hst3.core.caps.scratch_cap_lt
  obtain ⟨hgcap0_le, hgcap_gt, hgcap_le⟩ := cg_gcap_bounds h1.scratch_cap hscr_ge hsc_lt
  rw [← hgcap_eq] at hgcap0_le hgcap_gt hgcap_le
  refine wp_join_group (ts := [i64])
    (fun (g_cap, ()) mg => mg = mt ∧ g_cap.toNat ≤ 3 * h1.scratch_cap.toNat / 8 ∧
      g_cap.toNat ≤ 67108863)
    (fun _ ⟨g_cap, ⟨⟩⟩ mg ⟨hmg, hgcap_38, hgcap_67⟩ => by
      subst mg
      have hgcap_sc : g_cap.toNat ≤ h1.scratch_cap.toNat := by omega
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hm_eg : (Eq (h1.At hp) ⋆ ArrSet h1 congExtractGatesArrs vs_3 ⋆
                (ArrSet h1 (congAllArrs.filter (· ∉ congExtractGatesArrs)) vs_3 ⋆ R)) mt := by
              rw [cg_carve_extractGates] at hmt; framecalc
            c0_hcall hFid
            refine ⟨F0, F_cur, h1, vs_3,
              ArrSet h1 (congAllArrs.filter (· ∉ congExtractGatesArrs)) vs_3 ⋆ R,
              hst3.core.bounds, hst3.core.caps,
              (fun _ ha => hst3.arr_lens _ (congExtractGatesArrs_sub_all ha)),
              hst3.core.witness.arena, hst3.core.nodup, hst3.core.witness.watches,
              cg_congValsSound_of_core hst3.core.witness hst3.core.cur_level_zero,
              hst3.core.witness.ext_sound, hlm3, hst3.core.cur_level_zero,
              hst3.core.dense_nonzero, Nat.zero_le _, hgcap_sc, .done, hm_eg,
              fun g_len0 rsz' vs4 m4 hlen4 har4 hval4 hwv4 hws4 hlm4 _hg0 hgl0_cap hgates0
                hm4 => ?_⟩
            let h2 := h1.set_res_sz rsz'
            let vs_4 := cgOverlay congExtractGatesArrs vs4 vs_3
            have hst_eg := cg_coreState_of_extractGates hst3 rsz' hlen4 har4 hval4 hwv4 hws4
            change CongCoreState F0 F_cur congAllArrs h0 h2 vs0 vs_4 at hst_eg
            have hlm_4 : CongLitMarksClear h2.max_vars.toNat vs_4.lit_mark := by
              change CongLitMarksClear h2.max_vars.toNat (vs_4.get .lit_mark)
              rw [cgOverlay_mem (sub := congExtractGatesArrs) (a := .lit_mark) (by decide)]
              exact hlm4
            have hscr_4 : vs_4.scratch_buf = vs4.scratch_buf :=
              cgOverlay_mem (sub := congExtractGatesArrs) (a := .scratch_buf) (by decide)
            have hm_4 : (Eq (h2.At hp) ⋆ ArrSet h2 congAllArrs vs_4 ⋆ R) m4 := by
              rw [cgOverlay_arrSet congExtractGatesArrs_sub_all congAllArrs_nodup (by decide)]
              have hre : ArrSet h2 (congAllArrs.filter (· ∉ congExtractGatesArrs)) vs_3 =
                  ArrSet h1 (congAllArrs.filter (· ∉ congExtractGatesArrs)) vs_3 :=
                (ArrSet.congr_hdr (rfl : h2.CfgEq h1)).symm
              rw [hre]; framecalc
            have hgates_4 : CongGateSeqOk congAndArityMax F_cur h2.cur_vars.toNat vs_4.scratch_buf
                g_len0.toNat 0 := by
              rw [hscr_4]; exact hgates0
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [i64])
                  (fun (g_len, ()) m5 => ∃ h5 vs5,
                    CongCoreState F0 F_cur congAllArrs h0 h5 vs0 vs5 ∧
                    CongLitMarksClear h5.max_vars.toNat vs5.lit_mark ∧
                    g_len.toNat ≤ g_cap.toNat ∧
                    CongGateSeqOk congAndArityMax F_cur h5.cur_vars.toNat vs5.scratch_buf
                      g_len.toNat 0 ∧
                    (Eq (h5.At hp) ⋆ ArrSet h5 congAllArrs vs5 ⋆ R) m5)
                  (fun _ ⟨g_len, ⟨⟩⟩ m5 ⟨h5, vs5, hst5, hlm5, hgl_cap, hgates5, hm5⟩ => by
                    have hsc_e5 : h5.cfg.scratch_cap = h1.cfg.scratch_cap :=
                      (congrArg FullHdrCfg.scratch_cap hst5.hdr.cfg).trans
                        (congrArg FullHdrCfg.scratch_cap hst3.hdr.cfg).symm
                    have hscr5 : 256 ≤ h5.scratch_cap.toNat := by
                      change 256 ≤ h5.cfg.scratch_cap.toNat
                      rw [hsc_e5]; exact hscr_ge
                    have hg_cap5 : g_cap.toNat ≤ 3 * h5.scratch_cap.toNat / 8 := by
                      change g_cap.toNat ≤ 3 * h5.cfg.scratch_cap.toNat / 8
                      rw [hsc_e5]; exact hgcap_38
                    have hnlits5 : nlits.toNat = 2 * h5.cur_vars.toNat := by
                      rw [hst5.hdr.cur_vars, ← hst3.hdr.cur_vars]; exact hnlits
                    have hscr_b5 : h5.scratch_buf = h1.scratch_buf :=
                      (congrArg FullHdrCfg.scratch_buf hst5.hdr.cfg).trans
                        (congrArg FullHdrCfg.scratch_buf hst3.hdr.cfg).symm
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hst5_self : CongCoreState F0 F_cur congAllArrs h5 h5 vs5 vs5 :=
                          ⟨hst5.arr_lens, hst5.core, .refl h5, rfl, hst5.repr_inv⟩
                        refine cg_attach_loop_wp Γ hNext hWatchPush hnlits5 hst5_self hm5
                          fun h_att vs_att m_att hst_att hlm_e hscr_e hm_att => ?_
                        have hst_att0 := cg_coreState_rebase hst5 hst_att
                        have hsc_ea : h_att.cfg.scratch_cap = h5.cfg.scratch_cap :=
                          congrArg FullHdrCfg.scratch_cap hst_att.hdr.cfg
                        have hscr_a : 256 ≤ h_att.scratch_cap.toNat := by
                          change 256 ≤ h_att.cfg.scratch_cap.toNat
                          rw [hsc_ea]; exact hscr5
                        have hg_capa : g_cap.toNat ≤ 3 * h_att.scratch_cap.toNat / 8 := by
                          change g_cap.toNat ≤ 3 * h_att.cfg.scratch_cap.toNat / 8
                          rw [hsc_ea]; exact hg_cap5
                        have hnlits_a : nlits.toNat = 2 * h_att.cur_vars.toNat := by
                          rw [hst_att.hdr.cur_vars]; exact hnlits5
                        have hlm_att : CongLitMarksClear h_att.max_vars.toNat vs_att.lit_mark := by
                          change CongLitMarksClear h_att.max_vars.toNat vs_att.lit_mark
                          rw [hlm_e, show h_att.max_vars = h5.max_vars from
                            congrArg FullHdrCfg.max_vars hst_att.hdr.cfg]
                          exact hlm5
                        have hgates_att : CongGateSeqOk congAndArityMax F_cur h_att.cur_vars.toNat
                            vs_att.scratch_buf g_len.toNat 0 := by
                          rw [hscr_e, hst_att.hdr.cur_vars]; exact hgates5
                        have hscr_ba : h1.cfg.scratch_buf = h_att.cfg.scratch_buf := by
                          rw [← show h5.cfg.scratch_buf = h1.cfg.scratch_buf from hscr_b5]
                          exact (congrArg FullHdrCfg.scratch_buf hst_att.hdr.cfg).symm
                        change wp Γ Q X (cg_mid_expr hp tick_lim g_len g_cap h1.cfg.scratch_buf
                          nlits d0 h1.cur_vars h1.tarjan_mark) m_att
                        rw [hscr_ba]
                        exact cg_mid_wp Γ hUnits hWkl hFwd hDenseProp hDefrag hscr_a hg_capa
                          hgcap_67 hnlits_a hcv10 htmk10 hst_att0 hlm_att hgates_att hm_att hQ)
                  fun Jgl hJgl => by
                    by_cases hle_half : g_len0.toNat ≤ (g_cap >>> (1 : Nat)).toNat
                    · have hgh_n : (g_cap >>> (1 : Nat)).toNat = g_cap.toNat / 2 := by
                        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                      have hgh_lt32 : (g_cap >>> (1 : Nat)).toNat < 2 ^ 32 := by
                        rw [hgh_n]; omega
                      have hgl0_lt32 : g_len0.toNat < 2 ^ 32 := by rw [hgh_n] at hle_half; omega
                      have hgl32_n : (g_len0.setWidth 32).toNat = g_len0.toNat := by
                        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hgl0_lt32]
                      have hgh32_n : ((g_cap >>> (1 : Nat)).setWidth 32).toNat =
                          g_cap.toNat / 2 := by
                        rw [BitVec.toNat_setWidth, hgh_n, Nat.mod_eq_of_lt (by omega)]
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hm_ei : (Eq (h2.At hp) ⋆ ArrSet h2 congExtractItesArrs vs_4 ⋆
                                (ArrSet h2 (congAllArrs.filter (· ∉ congExtractItesArrs)) vs_4 ⋆
                                  R)) m4 := by
                              rw [cg_carve_extractItes] at hm_4; framecalc
                            c0_hcall hIte
                            refine ⟨congAndArityMax, F_cur, h2, vs_4,
                              ArrSet h2 (congAllArrs.filter (· ∉ congExtractItesArrs)) vs_4 ⋆ R,
                              by decide, Nat.le_refl _, hst_eg.core.bounds, hst_eg.core.caps,
                              (fun _ ha => hst_eg.arr_lens _ (congExtractItesArrs_sub_all ha)),
                              hst_eg.core.witness.arena, hst_eg.core.witness.watches,
                              cg_congValsSound_of_core hst_eg.core.witness
                                hst_eg.core.cur_level_zero,
                              hst_eg.core.cur_level_zero, hst_eg.core.dense_nonzero,
                              by rw [hgl32_n, hgh32_n]; rw [hgh_n] at hle_half; exact hle_half,
                              by have hsc21 : h2.scratch_cap = h1.scratch_cap := rfl
                                 rw [hsc21, hgh32_n]; omega,
                              by rw [hgl32_n]; exact hgates_4, hm_ei,
                              fun ret wlen' wu' oom' vs5 m5 hdb5 hlen5 hmw5 _hfl5 hval5 har5
                                _hret_ge hret_le _hpref hgates5 hm5 => ?_⟩
                            let h5 := ((h2.set_wlen wlen').set_wusable wu').set_oom oom'
                            let vs_5 := cgOverlay congExtractItesArrs vs5 vs_4
                            have hst5 := cg_coreState_of_extractItes hst_eg hdb5 hlen5 hmw5
                              hval5 har5
                            change CongCoreState F0 F_cur congAllArrs h0 h5 vs0 vs_5 at hst5
                            have hlm5 : CongLitMarksClear h5.max_vars.toNat vs_5.lit_mark := by
                              change CongLitMarksClear h5.max_vars.toNat (vs_5.get .lit_mark)
                              rw [cgOverlay_not_mem (sub := congExtractItesArrs) (a := .lit_mark)
                                (by decide)]
                              have : h5.max_vars = h2.max_vars := rfl
                              rw [this]; exact hlm_4
                            have hscr5 : vs_5.scratch_buf = vs5.scratch_buf :=
                              cgOverlay_mem (sub := congExtractItesArrs) (a := .scratch_buf)
                                (by decide)
                            have hret_n : (ret.setWidth 64).toNat = ret.toNat := by
                              rw [BitVec.toNat_setWidth]
                              exact Nat.mod_eq_of_lt (Nat.lt_trans ret.isLt (by decide))
                            have hm5_all : (Eq (h5.At hp) ⋆ ArrSet h5 congAllArrs vs_5 ⋆ R) m5 := by
                              rw [cgOverlay_arrSet congExtractItesArrs_sub_all congAllArrs_nodup
                                (by decide)]
                              have hre : ArrSet h5 (congAllArrs.filter (· ∉ congExtractItesArrs))
                                    vs_4 = ArrSet h2 (congAllArrs.filter (· ∉ congExtractItesArrs))
                                    vs_4 := (ArrSet.congr_hdr (rfl : h5.CfgEq h2)).symm
                              rw [hre]; framecalc
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact ⟨h5, vs_5, hst5, hlm5,
                                  by rw [hret_n]; rw [hgh32_n] at hret_le; omega,
                                  by rw [hret_n, hscr5]; exact hgates5, hm5_all⟩
                    · sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact ⟨h2, vs_4, hst_eg, hlm_4, hgl0_cap, hgates_4, hm_4⟩)
    fun Js _ => by
      by_cases hgt : 0x03FFFFFF#64 < g_cap0
      · sym => fsteps_nogrp; ftactic => exact ⟨rfl, hgcap_gt hgt⟩
      · sym => fsteps_nogrp; ftactic => exact ⟨rfl, hgcap0_le, hgcap_le hgt⟩

public theorem kissat_congruence_wp (Γ : Env)
    (hBin : Γ.Has "kissat_congruence_extract_binaries" congExtractBinariesSpec)
    (hUnits : Γ.Has "kissat_congruence_find_units_equivs" congFindUnitsEquivsSpec)
    (hIte : Γ.Has "kissat_congruence_extract_ites" congExtractItesSpec)
    (hFid : Γ.Has "kissat_congruence_extract_gates" congExtractGatesSpec)
    (hWkl : Γ.Has "kissat_congruence_worklist" congWorklistSpec)
    (hFwd : Γ.Has "kissat_congruence_forward_subsume" congFwdSubsumeSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec) :
    ∀ args m Q X, congDenseSpec args m Q X →
      Func.wp Γ kissat_congruence_body args m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m0 Q X ⟨F0, F_cur, h0, vs0, R, hlen0, hcore0, hlm0, hm0, hQ⟩
  dsimp only [Func.wp, kissat_congruence_body]
  by_cases hscr_lt : h0.scratch_cap.toNat < 256
  · sym =>
      fsteps_nogrp
      ftactic =>
        exact hQ 1#64 F_cur h0 vs0 m0 rfl hlen0 hcore0 hlm0 rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (Or.inl rfl) (fun h => absurd h (by decide)) hm0
  · have hscr_ge : 256 ≤ h0.scratch_cap.toNat := Nat.le_of_not_lt hscr_lt
    by_cases htl0 : tick_lim = 0#64
    · subst htl0
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hQ 1#64 F_cur h0 vs0 m0 rfl hlen0 hcore0 hlm0 rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (Or.inl rfl) (fun h => absurd h (by decide)) hm0
    · let h_a0 := h0.set_ant_sz 0#64
      have hhdr_a0 : UnitHdrFrame h0 h_a0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hlen_a0 : ArrLensOk h_a0 congAllArrs vs0 := fun a ha => by
        rw [expectedArrLen_congr_hdr hhdr_a0.cfg a]; exact hlen0 a ha
      have hcore_a0 := cg_core_congr_set_hdr hcore0 hhdr_a0 rfl rfl rfl rfl rfl rfl
      sym =>
        fsteps_nogrp
        · ftactic =>
            c0_hcall hBin
            refine ⟨F0, F_cur, h_a0, vs0,
              ArrSet h_a0 (congAllArrs.filter (· ∉ congExtractBinsArrs)) vs0 ⋆ R,
              (fun a ha => hlen_a0 a (congExtractBinsArrs_sub_all ha)), hcore_a0, ?_, ?_⟩
            · refine sep_cast (P := Eq (h_a0.At hp) ⋆ ArrSet h0 congAllArrs vs0 ⋆ R)
                (by framecalc) ?_
              rw [ArrSet.congr_hdr (h := h0) (h' := h_a0) rfl, cg_carve_extractBins]; ac_rfl
            · intro r1 h1 vs1 m1 hcfg1 hlen1 hcore1 hcv1 hfl1 hal1 htmp1 hmc1 hext1 hdel1 hd1
                har1 hft1 hr1 huns1 hm1
              let vs_1 := cgOverlay congExtractBinsArrs vs1 vs0
              have hhdr1 : UnitHdrFrame h_a0 h1 :=
                ⟨hcfg1, hcv1, hfl1, hal1, htmp1, hmc1, hext1, hdel1, hd1⟩
              have hhdr01 := hhdr_a0.trans hhdr1
              have hlen_1 : ArrLensOk h1 congAllArrs vs_1 :=
                cgOverlay_arrLensOk hcfg1 hlen1 hlen_a0
              have har_1 : vs_1.arena = vs0.arena :=
                (cgOverlay_mem (sub := congExtractBinsArrs) (a := .arena) (by decide)).trans har1
              have hcore_1 : CongDenseCore F0 F_cur h1 vs_1 :=
                cg_congDenseCore_congr hcore1 rfl rfl rfl rfl rfl hcore1.cur_level_zero
                  rfl rfl hcore1.witness.inconsistent_sound
                  (cgOverlay_mem (sub := congExtractBinsArrs) (a := .values) (by decide))
                  (cgOverlay_mem (sub := congExtractBinsArrs) (a := .level) (by decide))
                  (cgOverlay_mem (sub := congExtractBinsArrs) (a := .reason) (by decide))
                  (cgOverlay_mem (sub := congExtractBinsArrs) (a := .trail) (by decide))
                  (cgOverlay_mem (sub := congExtractBinsArrs) (a := .trail_pos) (by decide))
                  ((cgOverlay_not_mem (sub := congExtractBinsArrs) (a := .frame_trail)
                    (by decide)).trans hft1.symm)
                  (cgOverlay_mem (sub := congExtractBinsArrs) (a := .arena) (by decide))
                  (cgOverlay_mem (sub := congExtractBinsArrs) (a := .watch_vec) (by decide))
                  (cgOverlay_mem (sub := congExtractBinsArrs) (a := .watch_stk) (by decide))
              have hlm_1 : CongLitMarksClear h1.max_vars.toNat vs_1.lit_mark := by
                change CongLitMarksClear h1.max_vars.toNat (vs_1.get .lit_mark)
                rw [cgOverlay_not_mem (sub := congExtractBinsArrs) (a := .lit_mark) (by decide)]
                have : h1.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hhdr01.cfg
                rw [this]; exact hlm0
              have hm_1 : (Eq (h1.At hp) ⋆ ArrSet h1 congAllArrs vs_1 ⋆ R) m1 := by
                rw [cgOverlay_arrSet congExtractBinsArrs_sub_all congAllArrs_nodup (by decide)]
                have hre : ArrSet h1 (congAllArrs.filter (· ∉ congExtractBinsArrs)) vs0 =
                    ArrSet h_a0 (congAllArrs.filter (· ∉ congExtractBinsArrs)) vs0 :=
                  (ArrSet.congr_hdr hcfg1).symm
                rw [hre]; framecalc
              by_cases hr20 : r1 = 20#64
              · subst hr20
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    let h1' := h1.set_ant_sz 0#64
                    have hhdr1' : UnitHdrFrame h1 h1' :=
                      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                    have hlen1' : ArrLensOk h1' congAllArrs vs_1 := fun a ha => by
                      rw [expectedArrLen_congr_hdr hhdr1'.cfg a]; exact hlen_1 a ha
                    have hcore1' := cg_core_congr_set_hdr hcore_1 hhdr1' rfl rfl rfl rfl rfl rfl
                    exact hQ 20#64 F_cur h1' vs_1 _ (hhdr01.trans hhdr1').cfg hlen1' hcore1'
                      hlm_1 hhdr01.cur_vars hhdr01.fuel hhdr01.arena_len hhdr01.tmp_len
                      hhdr01.min_clr_len hhdr01.extend_len hhdr01.delayed_len hhdr01.d_eq
                      (by rw [har_1, show h1'.arena_len = h1.arena_len from rfl,
                        hhdr01.arena_len])
                      (Or.inr rfl) (fun _ => huns1 rfl)
                      (by rw [ArrSet.congr_hdr (h := h1') (h' := h1) rfl]; framecalc)
              · have hcv_le1 := hcore_1.bounds.cur_vars_le
                have hmx1 := hcore_1.bounds.max_vars_lt; unfold dimacsBound at hmx1
                have hnlits1 : (h1.cur_vars <<< (1 : Nat)).toNat = 2 * h1.cur_vars.toNat := by
                  rw [cg_bv64_shl_nat1_top]; exact cg_bv64_shl1_lt (by omega)
                have hrep_len0 : vs_1.repr.length = 2 * h1.max_vars.toNat :=
                  hlen_1 .repr (by decide)
                have hm_rep0 : (Eq (h1.At hp) ⋆ array (t := i32) h1.repr vs_1.repr ⋆
                    ArrSet h1 (congAllArrs.filter (· ∉ [.repr])) vs_1 ⋆ R) m1 := by
                  rw [cg_carve_repr] at hm_1; framecalc
                clear hm1 hm_1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_loop_inv (ts := [i64])
                      (Inv := fun (i, ()) mr => ∃ rep : List (BitVec 32),
                        i.toNat ≤ 2 * h1.cur_vars.toNat ∧ rep.length = 2 * h1.max_vars.toNat ∧
                        (∀ l, l < i.toNat → (rep[l]?.getD 0#32).toNat = l) ∧
                        (Eq (h1.At hp) ⋆ array (t := i32) h1.repr rep ⋆
                          ArrSet h1 (congAllArrs.filter (· ∉ [.repr])) vs_1 ⋆ R) mr)
                      (μ := fun (i, ()) _ => 2 * h1.cur_vars.toNat - i.toNat)
                      (fun Jr _ => by
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨vs_1.repr, Nat.zero_le _, hrep_len0, fun _ hl => by simp at hl,
                              hm_rep0⟩)
                      fun Jr (i, ()) mr ⟨rep, hi_le, hr_len, hid, hmr⟩ _ihr => by
                        by_cases hi_lt : i.toNat < 2 * h1.cur_vars.toNat
                        · have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                          have hi_arr : i.toNat < rep.length := by rw [hr_len]; omega
                          sym =>
                            fsteps_nogrp
                            · ftactic => rw [hi1]; omega
                            · ftactic =>
                                refine ⟨rep.set i.toNat (BitVec.setWidth 32 i),
                                  by rw [hi1]; omega, by rw [List.length_set, hr_len],
                                  fun l hl => by
                                    rw [hi1] at hl
                                    by_cases hl_i : l = i.toNat
                                    · subst hl_i
                                      rw [List.getElem?_set_self hi_arr, Option.getD_some,
                                        BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                                    · rw [List.getElem?_set_ne (by omega)]; exact hid l (by omega),
                                  ?_⟩
                                framecalc
                        · have hi_eq : i.toNat = 2 * h1.cur_vars.toNat := by omega
                          have hrepr_inv : CongReprInv F_cur (2 * h1.cur_vars.toNat) rep :=
                            cg_congReprInv_of_id F_cur _ rep (by rw [hr_len]; omega)
                              fun l hl => hid l (by omega)
                          let vs_2 := vs_1.set .repr rep
                          have hlen_2 : ArrLensOk h1 congAllArrs vs_2 :=
                            cg_arrLensOk_set hlen_1 (a := .repr) hr_len
                          have hm_2 : (Eq (h1.At hp) ⋆ ArrSet h1 congAllArrs vs_2 ⋆ R) mr := by
                            rw [cg_carve_repr]
                            have h1e : ArrSet h1 (congAllArrs.filter (· ∉ [.repr])) vs_2 =
                                ArrSet h1 (congAllArrs.filter (· ∉ [.repr])) vs_1 :=
                              ArrSet.congr_vals fun b hb => ArrVals.get_set_ne _ (fun e => by
                                subst e; simp at hb) _
                            rw [h1e]; dsimp only [vs_2, ArrVals.set]; framecalc
                          have hm_tmk0 : (Eq (h1.At hp) ⋆
                              array (t := i32) h1.tarjan_mark vs_2.tarjan_mark ⋆
                              ArrSet h1 (congAllArrs.filter (· ∉ [.tarjan_mark])) vs_2 ⋆ R) mr := by
                            rw [cg_carve_tmk] at hm_2; framecalc
                          clear hmr hm_2
                          have htmk_len0 : vs_2.tarjan_mark.length = 2 * h1.max_vars.toNat :=
                            hlen_2 .tarjan_mark (by decide)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_loop_inv (ts := [i64])
                                (Inv := fun (j, ()) mt => ∃ tmk : List (BitVec 32),
                                  j.toNat ≤ h1.cur_vars.toNat ∧ tmk.length = 2 * h1.max_vars.toNat ∧
                                  (Eq (h1.At hp) ⋆ array (t := i32) h1.tarjan_mark tmk ⋆
                                    ArrSet h1 (congAllArrs.filter (· ∉ [.tarjan_mark])) vs_2 ⋆ R)
                                    mt)
                                (μ := fun (j, ()) _ => h1.cur_vars.toNat - j.toNat)
                                (fun Jt _ => by
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact ⟨vs_2.tarjan_mark, Nat.zero_le _, htmk_len0, hm_tmk0⟩)
                                fun Jt (j, ()) mt ⟨tmk, hj_le, ht_len, hmt⟩ _iht => by
                                  by_cases hj_lt : j.toNat < h1.cur_vars.toNat
                                  · have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                                    have hj_arr : j.toNat < tmk.length := by rw [ht_len]; omega
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => rw [hj1]; omega
                                      · ftactic =>
                                          refine ⟨tmk.set j.toNat 0#32, by rw [hj1]; omega,
                                            by rw [List.length_set, ht_len], ?_⟩
                                          framecalc
                                  · let vs_3 := vs_2.set .tarjan_mark tmk
                                    have hlen_3 : ArrLensOk h1 congAllArrs vs_3 :=
                                      cg_arrLensOk_set hlen_2 (a := .tarjan_mark) ht_len
                                    have hlm_3 :
                                        CongLitMarksClear h1.max_vars.toNat vs_3.lit_mark :=
                                      hlm_1
                                    have hrepr_3 : CongReprInv F_cur (2 * h1.cur_vars.toNat)
                                        vs_3.repr := hrepr_inv
                                    have hcore_3 : CongDenseCore F0 F_cur h1 vs_3 :=
                                      cg_congDenseCore_congr hcore_1 rfl rfl rfl rfl rfl
                                        hcore_1.cur_level_zero rfl rfl
                                        hcore_1.witness.inconsistent_sound
                                        rfl rfl rfl rfl rfl rfl rfl rfl rfl
                                    have har_3 : arenaClauseRefs vs_3.arena h1.arena_len.toNat =
                                        arenaClauseRefs vs0.arena h0.arena_len.toNat := by
                                      change arenaClauseRefs vs_1.arena h1.arena_len.toNat = _
                                      rw [har_1, hhdr01.arena_len]
                                    have hst3 : CongCoreState F0 F_cur congAllArrs h0 h1 vs0 vs_3 :=
                                      ⟨hlen_3, hcore_3, hhdr01, har_3, hrepr_3⟩
                                    have hm_3 :
                                        (Eq (h1.At hp) ⋆ ArrSet h1 congAllArrs vs_3 ⋆ R) mt := by
                                      rw [cg_carve_tmk]
                                      have h1e : ArrSet h1
                                          (congAllArrs.filter (· ∉ [.tarjan_mark])) vs_3 =
                                          ArrSet h1 (congAllArrs.filter
                                            (· ∉ [.tarjan_mark])) vs_2 :=
                                        ArrSet.congr_vals fun b hb => ArrVals.get_set_ne _ (fun e =>
                                          by subst e; simp at hb) _
                                      rw [h1e]; dsimp only [vs_3, ArrVals.set]; framecalc
                                    clear hmt
                                    have hscr_ge1 : 256 ≤ h1.scratch_cap.toNat := by
                                      change 256 ≤ h1.cfg.scratch_cap.toNat
                                      rw [congrArg FullHdrCfg.scratch_cap hhdr01.cfg]
                                      exact hscr_ge
                                    have htmk10 : h1.tarjan_mark = h0.tarjan_mark :=
                                      congrArg FullHdrCfg.tarjan_mark hhdr01.cfg
                                    have hscr_b1 : h1.scratch_buf = h0.scratch_buf :=
                                      congrArg FullHdrCfg.scratch_buf hhdr01.cfg
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact cg_post_clear_wp Γ hUnits hIte hFid hWkl hFwd
                                          hDenseProp hNext hWatchPush hDefrag hscr_ge1 rfl hnlits1
                                          hhdr01.cur_vars htmk10 hst3 hlm_3 hm_3
                                          fun r h' vs' m' hst' hlm' hr_or huns' hm' =>
                                            hQ r F_cur h' vs' m' hst'.hdr.cfg hst'.arr_lens
                                              hst'.core hlm' hst'.hdr.cur_vars hst'.hdr.fuel
                                              hst'.hdr.arena_len hst'.hdr.tmp_len
                                              hst'.hdr.min_clr_len hst'.hdr.extend_len
                                              hst'.hdr.delayed_len hst'.hdr.d_eq
                                              hst'.arena_refs hr_or huns' hm'
