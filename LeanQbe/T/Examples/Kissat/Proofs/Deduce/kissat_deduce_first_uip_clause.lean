/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.DeduceStepHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_deduce_first_uip_clause
public import LeanQbe.T.Examples.Kissat.Src.Deduce
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-! WP Soundness Proof for `kissat_deduce_first_uip_clause` against `deduceFirstUipSpec`. -/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Src.Deduce

private abbrev dedOp64 (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ { sig := [i64, i64], code := c, args := (a, b, ()) } fun p => k p.1
private abbrev dedCmp64 (c : CmpOp) (a b : Arg Val i64) (k : Val .bool → Expr Val Cont [i64]) :=
  Expr.let_ { sig := [i64, i64], code := .cmp c i64 .bool, args := (a, b, ()) } fun p => k p.1
private abbrev dedCmp32 (c : CmpOp) (a b : Arg Val i32) (k : Val .bool → Expr Val Cont [i64]) :=
  Expr.let_ { sig := [i32, i32], code := .cmp c i32 .bool, args := (a, b, ()) } fun p => k p.1
private abbrev dedAddLoad (t : Ty) (p : Val i64) (off : BitVec 64)
    (k : Val t → Expr Val Cont [i64]) :=
  dedOp64 (.add i64) (.var p) (.imm off) fun a => Expr.load (t := t) (.var a) k
private abbrev dedAddStore (t : Ty) (v : Arg Val t) (p : Val i64) (off : BitVec 64)
    (nx : Expr Val Cont [i64]) :=
  dedOp64 (.add i64) (.var p) (.imm off) fun a => Expr.store (t := t) v (.var a) nx
private abbrev dedTrunc32 (x : Val i64) (k : Val i32 → Expr Val Cont [i64]) :=
  Expr.let_ { sig := [i64], code := .trunc 64 32, args := (.var x, ()) } fun p => k p.1
private abbrev dedZext64 (x : Val i32) (k : Val i64 → Expr Val Cont [i64]) :=
  Expr.let_ { sig := [i32], code := .zext 32 64, args := (.var x, ()) } fun p => k p.1
private abbrev dedArr32Load (base idx : Val i64) (k : Val i32 → Expr Val Cont [i64]) :=
  dedOp64 (.mul i64) (.var idx) (.imm 4#64) fun o =>
    dedOp64 (.add i64) (.var base) (.var o) fun a => Expr.load (t := i32) (.var a) k
private abbrev dedReset (hp : Val i64) (r : BitVec 64) : Expr Val Cont [i64] :=
  .call (as := [i64]) (bs := []) "kissat_reset_analyzed" (.var hp, ()) fun _ => .ret (.imm r, ())

private def DedSeedPost (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
    (hp : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64)) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (seed_ok : Bool) (m' : Mem 64) : Prop :=
  ∃ (hb : FullHdr) (extb : List (BitVec 64)) (vsb : ArrVals),
    M6Geom hp extb ∧ M6ExtW2aRel ext0 extb ∧ DeduceLengthsOk hb vsb ∧
    DeduceCutCoreInvW F0 F_cur cut hb vsb ∧ AnaMarksCov hb vsb.mark vsb.work_stk1 ∧
    DedStaticEq h0 hb vs0 vsb ∧
    (hb.confl_type = h0.confl_type ∧ hb.confl_ref = h0.confl_ref ∧
      arenaClauseRefs hb vsb.arena = arenaClauseRefs h0 vs0.arena ∧
      (h0.confl_type = 2#64 → arenaClauseGarb vsb.arena h0.confl_ref.toNat = false)) ∧
    (seed_ok = true → DedStateInv F0 F_cur cut hb.trail_end.toNat hp h0 hb ext0 extb vs0 vsb) ∧
    (DedFocusMem hp h0 hb extb vsb ⋆ R) m'

private theorem ded_clear_ret0_wp {Γ : Env} (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp : Val i64} {h0 h : FullHdr}
    {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hm6 : M6Geom hp ext) (hext : M6ExtW2aRel ext0 ext) (hlen : DeduceLengthsOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hcov : AnaMarksCov h vs.mark vs.work_stk1)
    (hstat : DedStaticEq h0 h vs0 vs) (hm : (DedFocusMem hp h0 h ext vs ⋆ R) m) :
    wp Γ Q X (dedReset hp 0#64) m := by
  refine wp_call_of_spec _ _ (ded_clear_call_wp hClr hlen.toResetAna hstat.hdr.cfg hm
    fun mrk' m' hmrk _ _ hzero hm' => ?_)
  dsimp only [wp_ret]
  exact ded_post_ret0 hQ hm6 hext (ded_lengthsOk_clear hlen hmrk)
    (ded_cutCoreInvW_congr hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun v hv => hzero hcov v hv) (dedStaticEq_mrk hstat ⟨rfl, rfl⟩) hm'

private def DedHdrTail (hp : BitVec 64) (h_ptr : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆ array (t := i8) h_ptr.mark vs.mark ⋆
    array (t := i32) h_ptr.level vs.level ⋆ array (t := i32) h_ptr.reason vs.reason ⋆
    array (t := i32) h_ptr.trail vs.trail ⋆ array (t := i32) h_ptr.tmp_lits vs.tmp_lits ⋆
    array (t := i32) h_ptr.arena vs.arena ⋆ ArrSet h_ptr dedRestArrs vs ⋆ R

private noncomputable abbrev dedInitAna (h0 : FullHdr) : FullHdr :=
  anaLitHdr h0 0#64 0#64 1#64 0#64 0#64

private theorem dedFocus_to_hdr {hp h_ptr h ext vs R m}
    (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m) :
    (Eq (h.toBytes.At hp) ⋆ DedHdrTail hp h_ptr ext vs R) m := by
  unfold DedFocusMem at hm; unfold DedHdrTail; dsimp only [FullHdr.At] at *; exact sep_ac hm

private theorem dedFocus_of_hdr {hp h_ptr h ext vs R m}
    (hm : (Eq (h.toBytes.At hp) ⋆ DedHdrTail hp h_ptr ext vs R) m) :
    (DedFocusMem hp h_ptr h ext vs ⋆ R) m := by
  unfold DedHdrTail at hm; unfold DedFocusMem; dsimp only [FullHdr.At] at *; exact sep_ac hm

private theorem ded_lengthsOk_anaLit_of_anaLitOk {h : FullHdr} {vs : ArrVals}
    (hlen : DeduceLengthsOk h vs) (mcl tc tl ant res : BitVec 64) (mrk' : List (BitVec 8))
    (tmp' ws1' : List (BitVec 32)) (hok : AnaLitOk (anaLitHdr h mcl tc tl ant res)
      { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' })
    (htl_cv : tl.toNat ≤ h.cur_vars.toNat) : DeduceLengthsOk (anaLitHdr h mcl tc tl ant res)
      { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' } :=
  ded_lengthsOk_anaLit hlen (Nat.le_trans htl_cv hlen.cur_vars_le)
    hok.min_clr_len_le hok.mark_len hok.tmp_lits_len hok.work_stk1_len

private theorem dedStaticEq_of_anaLit {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hs : DedStaticEq h0 h vs0 vs) (mcl tc tl ant res : BitVec 64) (mrk' : List (BitVec 8))
    (tmp' ws1' : List (BitVec 32)) : DedStaticEq h0 (anaLitHdr h mcl tc tl ant res) vs0
      { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' } :=
  hs.trans ⟨deduceHdrFrame_of_anaLitHdr _ _ _ _ _ _, rfl, rfl, rfl,
    fun a hna => by cases a <;> first | rfl | exact absurd hna (by decide), rfl⟩

private theorem ded_seed_bin_wp {Γ : Env} (hLit : Γ.Has "kissat_analyze_literal" analyzeLiteralSpec)
    {F0 F_cur cut} {hp : BitVec 64} {h0 : FullHdr} {ext0} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m : Mem 64} (hm6 : M6Geom hp ext0)
    (hlena : DeduceLengthsOk (dedInitAna h0) vs0)
    (hwa : DeduceCutCoreInvW F0 F_cur cut (dedInitAna h0) vs0)
    (hlp0 : SparseWatchLargePairs0 h0 vs0)
    (hcov_a : AnaMarksCov (dedInitAna h0) vs0.mark vs0.work_stk1)
    (hstat_a : DedStaticEq h0 (dedInitAna h0) vs0 vs0)
    (hconfl_a : DeduceConflictOkCut F_cur cut (dedInitAna h0) vs0)
    (htc_a_eq : (0#64 : BitVec 64).toNat =
      (dedCurTrailIdxs (dedInitAna h0) vs0 h0.trail_end.toNat).length)
    (hlow_a : DedLowerInv (dedInitAna h0) vs0) (hmcov_a : DedMarksCov (dedInitAna h0) vs0)
    (hcm_a : DedCurMarksBelow (dedInitAna h0) vs0 h0.trail_end.toNat cut)
    (hana_a : AnaLitOk (dedInitAna h0) vs0) (hct0 : h0.confl_type = 1#64)
    (hm : (DedFocusMem hp h0 (dedInitAna h0) ext0 vs0 ⋆ R) m)
    {J1 : Cont [.bool]} (hJ1 : ∀ (xs : Tup Val [.bool]) (m' : Mem 64),
      DedSeedPost F0 F_cur cut hp h0 ext0 vs0 R xs.1 m' → J1 xs m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_analyze_literal"
        (.var hp, .var (h0.confl_lit0.setWidth 32), .imm 0xFFFFFFFF#32, ()) fun p =>
        .jnz (.var p.1) (dedAddLoad i64 hp 544#64 fun ld2 => dedTrunc32 ld2 fun p3 =>
          .call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_analyze_literal"
            (.var hp, .var p3, .imm 0xFFFFFFFF#32, ()) fun p4 =>
            .jnz (.var p4.1) (.jump J1 (.imm true, ())) (.jump J1 (.imm false, ())))
          (.jump J1 (.imm false, ()))) m := by
  let ha := anaLitHdr h0 0#64 0#64 1#64 0#64 0#64; have hct1 : ha.confl_type = 1#64 := hct0
  obtain ⟨_, hl0_lt, hl1_lt, hl0_f, hl1_f, hent_bin⟩ := hconfl_a.1.resolve_right (fun h => by
    have hct2 : ha.confl_type = 2#64 := h.1; rw [hct1] at hct2; exact absurd hct2 (by decide))
  have hl0_32 : (h0.confl_lit0.setWidth 32).toNat = ha.confl_lit0.toNat :=
    ded_lit32_toNat (Nat.lt_of_lt_of_le hl0_lt (Nat.mul_le_mul_left 2 hlena.cur_vars_le))
      hlena.max_vars_lt
  have hl1_32 : (h0.confl_lit1.setWidth 32).toNat = ha.confl_lit1.toNat :=
    ded_lit32_toNat (Nat.lt_of_lt_of_le hl1_lt (Nat.mul_le_mul_left 2 hlena.cur_vars_le))
      hlena.max_vars_lt
  have hc_tail := hconfl_a.2; rw [ite_eq_left hct1] at hc_tail
  have hres_a : ha.res_sz = BitVec.ofNat 64 ((ha.tmp_len.toNat - 1) + ha.tmp_cnt.toNat) := rfl
  have htc_a_lt : ha.tmp_cnt.toNat + 1 < 2 ^ 64 := by change 0 + 1 < 2 ^ 64; omega
  refine wp_call_of_spec _ _ (ded_lit_call_wp hLit (lit := h0.confl_lit0.setWidth 32)
    (skip_var := 0xFFFFFFFF#32) hana_a hcov_a htc_a_lt hstat_a.hdr.cfg hm
    fun ok1 mrk1 tmp1 ws1 tc1 tl1 mcl1 ant1 res1 m1 hana1 hcov1 htl1_ge htl1_le htl1_cv _ _
      hres1 htc1 hmp1 htp1 hnm1 hnt1 hok1 hm1 => ?_)
  dsimp only [Arg.val] at hm1
  let hb1 := anaLitHdr ha mcl1 tc1 tl1 ant1 res1
  let vsb1 := { vs0 with mark := mrk1, tmp_lits := tmp1, work_stk1 := ws1 }
  have hlen1 := ded_lengthsOk_anaLit_of_anaLitOk hlena mcl1 tc1 tl1 ant1 res1 mrk1 tmp1 ws1 hana1
    htl1_cv
  have hw1 := ded_cutCoreInvW_anaLit hwa mcl1 tc1 tl1 ant1 res1 mrk1 tmp1 ws1
  have hstat1 := dedStaticEq_of_anaLit hstat_a mcl1 tc1 tl1 ant1 res1 mrk1 tmp1 ws1; dsimp only
  refine wp_jnz_bool ok1 rfl (fun hok1_t => ?_) (fun _ => hJ1 (false, ()) m1 ⟨hb1, ext0, vsb1, hm6,
    M6ExtW2aRel.refl ext0, hlen1, hw1, hcov1, hstat1,
    ⟨rfl, rfl, rfl, fun h => absurd (hct0.symm.trans h) (by decide)⟩,
    fun h => Bool.noConfusion h, hm1⟩)
  have hmaxv1 := hlen1.max_vars_lt; unfold dimacsBound at hmaxv1; have hcv1 := hlen1.cur_vars_le
  obtain ⟨_, _, _, _, htl1_1, htl1_cv', htc1_eq, hlow1, hmcov1, hcm1, _, hl0_res, hres1',
      hm6_1, hext1⟩ :=
    ded_seed_lit_step hm6 (M6ExtW2aRel.refl ext0) hlena hwa hstat_a
      (Nat.le_refl 1) htc_a_eq hlow_a hmcov_a hcm_a hres_a (by rw [hl0_32]; exact hl0_lt)
      (by rw [hl0_32]; exact hl0_f) (fun h => by
        rw [hl0_32] at h; obtain ⟨m, hm, heq⟩ := hc_tail.1 h
        exact ⟨m, hm, by rw [hl0_32]; exact heq⟩)
      hb1 vsb1 rfl rfl hana1 hcov1 htl1_ge htl1_le htl1_cv hmp1 htp1 hnm1 hnt1 hres1 htc1
      ⟨(hok1 hok1_t).1, (hok1 hok1_t).2 (by
        have hl := (hok1 hok1_t).1; rw [show ha.cur_vars = h0.cur_vars from rfl] at hl
        rw [show (0xFFFFFFFF#32).toNat = 4294967295 from rfl]; omega)⟩
  have htc1_lt : hb1.tmp_cnt.toNat + 1 < 2 ^ 64 := by
    have htc1' : hb1.tmp_cnt = 0#64 + _ := htc1; rw [htc1']; split <;> bv_omega
  have hm1_hdr := dedFocus_to_hdr hm1
  sym =>
    fsteps_nogrp
    ftactic =>
      dsimp only
      refine wp_call_of_spec _ _ (ded_lit_call_wp hLit (lit := h0.confl_lit1.setWidth 32)
        (skip_var := 0xFFFFFFFF#32) hana1 hcov1 htc1_lt hstat1.hdr.cfg hm1
        fun ok2 mrk2 tmp2 ws2 tc2 tl2 mcl2 ant2 res2 m2 hana2 hcov2 htl2_ge htl2_le htl2_cv _ _
          hres2 htc2 hmp2 htp2 hnm2 hnt2 hok2 hm2 => ?_)
      dsimp only [Arg.val] at hm2
      let hb2 := anaLitHdr hb1 mcl2 tc2 tl2 ant2 res2
      let vsb2 := { vsb1 with mark := mrk2, tmp_lits := tmp2, work_stk1 := ws2 }
      have hlen2 := ded_lengthsOk_anaLit_of_anaLitOk hlen1 mcl2 tc2 tl2 ant2 res2 mrk2 tmp2 ws2
        hana2 htl2_cv
      have hw2 := ded_cutCoreInvW_anaLit hw1 mcl2 tc2 tl2 ant2 res2 mrk2 tmp2 ws2
      have hstat2 := dedStaticEq_of_anaLit hstat1 mcl2 tc2 tl2 ant2 res2 mrk2 tmp2 ws2; dsimp only
      refine wp_jnz_bool ok2 rfl (fun hok2_t => ?_) (fun _ => hJ1 (false, ()) m2 ⟨hb2, ext0, vsb2,
        hm6_1, hext1, hlen2, hw2, hcov2, hstat2,
        ⟨rfl, rfl, rfl, fun h => absurd (hct0.symm.trans h) (by decide)⟩,
        fun h => Bool.noConfusion h, hm2⟩)
      have hmaxv2 := hlen2.max_vars_lt; unfold dimacsBound at hmaxv2; have hcv2 := hlen2.cur_vars_le
      obtain ⟨_, _, _, _, htl2_1, htl2_cv', htc2_eq, hlow2, hmcov2, hcm2, _, hl1_res, hres2',
          hm6_2, hext2⟩ := ded_seed_lit_step hm6_1 hext1 hlen1 hw1 hstat1 htl1_1 htc1_eq hlow1
        hmcov1 hcm1 hres1' (by rw [hl1_32, hstat1.cur_vars]; exact hl1_lt)
        (by rw [hl1_32, hstat1.values]; exact hl1_f)
        (fun h => by rw [hl1_32, hstat1.level, hstat1.cur_level] at h
                     obtain ⟨m, hm, heq⟩ := hc_tail.2 h
                     exact ⟨m, hm, by rw [hl1_32, hstat1.trail]; exact heq⟩)
        hb2 vsb2 rfl rfl hana2 hcov2 htl2_ge htl2_le htl2_cv hmp2 htp2 hnm2 hnt2 hres2 htc2
        ⟨(hok2 hok2_t).1, (hok2 hok2_t).2 (by
          have hl := (hok2 hok2_t).1; rw [hstat1.cur_vars] at hl
          rw [show (0xFFFFFFFF#32).toNat = 4294967295 from rfl]; omega)⟩
      have htl2_l : tl2.toNat ≤ tmp2.length := by
        rw [hana2.tmp_lits_len, anaLitHdr_max_vars, anaLitHdr_max_vars, anaLitHdr_max_vars]
        exact Nat.le_trans htl2_cv (by
          rw [hstat1.cur_vars, ← anaLitHdr_max_vars h0]; exact hlena.cur_vars_le)
      have hl0_mono : h0.confl_lit0.toNat ∈ dedActiveResolvent hb1 vsb1 hb1.trail_end.toNat →
          h0.confl_lit0.toNat ∈ dedActiveResolvent hb2 vsb2 hb2.trail_end.toNat := fun h => by
        have h1 := dedMem_activeResolvent_mono (mcl' := mcl2) (tc' := tc2) (ant' := ant2)
          (res' := res2) hlen1 hw1 htl2_l htl2_ge htp2 hmp2 h
        have hvs2' : vsb2 = { { vsb1 with mark := mrk2, tmp_lits := tmp2 } with
            work_stk1 := ws2 } := arrVals_mrk_tmp_ws1 vsb1 mrk2 tmp2 ws2
        rw [hvs2', dedActiveResolvent_with_ws1, anaLitHdr_trail_end hb1]; exact h1
      have hlp_b2 : SparseWatchLargePairs0 hb2 vsb2 :=
        SparseWatchLargePairs0.congr rfl rfl rfl rfl rfl rfl hlp0
      have hst := ded_seed_bin_sem (h0 := h0) (ha := hb1) (hb := hb2) (vsa := vsb1) (vsb := vsb2)
        hent_bin (by rw [hl0_32] at hl0_res; exact hl0_res)
        (by rw [hl1_32] at hl1_res; exact hl1_res) hl0_mono hm6_2 hext2 hlen2 hw2 hlp_b2 hcov2
        hstat2 htl2_1 htl2_cv' htc2_eq hlow2 hmcov2 hcm2 hres2'
      exact hJ1 (true, ()) m2 ⟨hb2, ext0, vsb2, hm6_2, hext2, hlen2, hw2, hcov2, hstat2,
        ⟨rfl, rfl, rfl, fun h => absurd (hct0.symm.trans h) (by decide)⟩, fun _ => hst, hm2⟩

private abbrev dedEarlyExitExpr (hp : Val i64) (seed_ok : Val .bool) : Expr Val Cont [i64] :=
  .call (as := [i64]) (bs := []) "kissat_reset_analyzed" (.var hp, ()) fun _ =>
    .jnz (.var seed_ok)
      (dedAddLoad i64 hp 192#64 fun ld => dedCmp64 .eq (.var ld) (.imm 1#64) fun p2 =>
        .jnz (.var p2) (.ret (.imm 20#64, ())) (.ret (.imm 0#64, ()))) (.ret (.imm 0#64, ()))

private theorem ded_early_exit_wp {Γ : Env} (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 hb : FullHdr} {ext0 extb} {vs0 vsb : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q) (hm6 : M6Geom hp extb)
    (hext : M6ExtW2aRel ext0 extb) (hlen : DeduceLengthsOk hb vsb)
    (hw : DeduceCutCoreInvW F0 F_cur cut hb vsb) (hcov : AnaMarksCov hb vsb.mark vsb.work_stk1)
    (hstat : DedStaticEq h0 hb vs0 vsb) (seed_ok : Bool)
    (hst_b : seed_ok = true →
      DedStateInv F0 F_cur cut hb.trail_end.toNat hp h0 hb ext0 extb vs0 vsb)
    (hdisj : seed_ok = false ∨ hb.tmp_cnt = 0#64) (hm : (DedFocusMem hp h0 hb extb vsb ⋆ R) m) :
    wp Γ Q X (dedEarlyExitExpr hp seed_ok) m := by
  refine wp_call_of_spec _ _ (ded_clear_call_wp hClr hlen.toResetAna hstat.hdr.cfg hm
    fun mrk' m' hmrk _ _ hzero hm' => ?_)
  dsimp only [Arg.val] at hm'
  let h' := hb.set_min_clr_len 0#64; let vs' := { vsb with mark := mrk' }
  have hmrk0 : MrkZero h' mrk' := fun v hv => hzero hcov v hv
  have hlen' := ded_lengthsOk_clear hlen hmrk
  have hw' : DeduceCutCoreInvW F0 F_cur cut h' vs' :=
    ded_cutCoreInvW_congr hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hstat' : DedStaticEq h0 h' vs0 vs' := dedStaticEq_mrk hstat ⟨rfl, rfl⟩
  refine wp_jnz_bool seed_ok rfl (fun hs_t => ?_) (fun _ => by
    dsimp only [wp_ret]; exact ded_post_ret0 hQ hm6 hext hlen' hw' hmrk0 hstat' hm')
  have hm'_hdr := dedFocus_to_hdr hm'
  sym =>
    fsteps_nogrp
    · ftactic =>
        have htl_1 : h'.tmp_len = 1#64 := by assumption
        have htc0 : hb.tmp_cnt = 0#64 := hdisj.resolve_left (by rw [hs_t]; decide)
        exact ded_post_ret20 hQ hm6 hext hlen' hw' hmrk0 hstat'
          (ded_unsat_of_seed0 (hst_b hs_t) htc0 htl_1) hm'
    · ftactic => exact ded_post_ret0 hQ hm6 hext hlen' hw' hmrk0 hstat' hm'

private structure DedBrkState (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64)) (vs0 : ArrVals) where
  cut_cur : Nat
  h : FullHdr
  ext : List (BitVec 64)
  vs : ArrVals
  idx : BitVec 64
  uip : BitVec 32
  resolved : BitVec 64
  m6 : M6Geom hp ext
  ext_rel : M6ExtW2aRel ext0 ext
  len : DeduceLengthsOk h vs
  hw : DeduceCutCoreInvW F0 F_cur cut_cur h vs
  cov : AnaMarksCov h vs.mark vs.work_stk1
  stat : DedStaticEq h0 h vs0 vs
  tl_ge : 1 ≤ h.tmp_len.toNat
  tl_cv : h.tmp_len.toNat ≤ h.cur_vars.toNat
  low : DedLowerInv h vs
  huip : uip = 0xFFFFFFFF#32 ∨ (h.tmp_cnt = 0#64 ∧ (dedCurTrailIdxs h vs idx.toNat).length = 0 ∧
    (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat ∧
    uip.toNat < 2 * h.cur_vars.toNat ∧ vs.values[uip.toNat]?.getD 0#8 = 0xFF#8 ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause (uip.toNat :: dedLowerLits vs.tmp_lits h.tmp_len.toNat)))

private def DedTmpTail (hp : BitVec 64) (h_ptr : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆ array (t := i8) h_ptr.mark vs.mark ⋆
    array (t := i32) h_ptr.level vs.level ⋆ array (t := i32) h_ptr.reason vs.reason ⋆
    array (t := i32) h_ptr.trail vs.trail ⋆ array (t := i32) h_ptr.arena vs.arena ⋆
    ArrSet h_ptr dedRestArrs vs ⋆ R

private theorem dedFocus_to_tmp {hp h_ptr h ext vs R m}
    (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m) :
    (Eq (h.toBytes.At hp) ⋆ array (t := i32) h_ptr.tmp_lits vs.tmp_lits ⋆
      DedTmpTail hp h_ptr ext vs R) m := by
  unfold DedFocusMem at hm; unfold DedTmpTail; dsimp only [FullHdr.At] at *; exact sep_ac hm

private theorem dedFocus_of_tmp {hp h_ptr h ext vs R m}
    (hm : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h_ptr.tmp_lits vs.tmp_lits ⋆
      DedTmpTail hp h_ptr ext vs R) m) : (DedFocusMem hp h_ptr h ext vs ⋆ R) m := by
  unfold DedTmpTail at hm; unfold DedFocusMem; dsimp only [FullHdr.At] at *; exact sep_ac hm

private abbrev dedHafterExpr (hp tmp_lits_p : Val i64) (uip_v : Val i32) : Expr Val Cont [i64] :=
  dedCmp32 .eq (.var uip_v) (.imm 0xFFFFFFFF#32) fun p => .jnz (.var p) (dedReset hp 0#64)
    (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun p1 =>
      dedOp64 (.mul i64) (.var p1.1) (.imm 4#64) fun p2 =>
        dedOp64 (.add i64) (.var tmp_lits_p) (.var p2) fun p3 =>
          .store (t := i32) (.var uip_v) (.var p3)
            (dedAddLoad i64 hp 272#64 fun ld => dedAddStore i64 (.var ld) hp 1144#64
              (dedReset hp 1#64)))

private theorem ded_hafter_wp {Γ : Env} (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : Val i64} {h0 hb : FullHdr}
    {ext0 : List (BitVec 64)} {vs0 : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q) (hb_tmp : hb.tmp_lits = h0.tmp_lits)
    (bst : DedBrkState F0 F_cur hp h0 ext0 vs0)
    (hm : (DedFocusMem hp h0 bst.h bst.ext bst.vs ⋆ R) m) :
    wp Γ Q X (dedHafterExpr hp hb.tmp_lits bst.uip) m := by
  have htmp_pos : 0 < bst.vs.tmp_lits.length := by
    rw [bst.len.tmp_lits_len]
    exact Nat.lt_of_lt_of_le (Nat.zero_lt_of_ne_zero (by have := bst.tl_ge; omega))
      (Nat.le_trans bst.tl_cv bst.len.cur_vars_le)
  have htmp_mem := dedFocus_to_tmp hm; rw [← hb_tmp] at htmp_mem
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact ded_clear_ret0_wp hClr hQ bst.m6 bst.ext_rel bst.len bst.hw bst.cov bst.stat
          (dedFocus_of_tmp (by rwa [hb_tmp] at htmp_mem))
    · ftactic =>
        rename_i pk_tmp hpk_eq _ _ m_st hm_st
        have hne : bst.uip ≠ 0xFFFFFFFF#32 := by assumption
        obtain ⟨_, _, hlv, hlt, hf, hent⟩ := bst.huip.resolve_left hne
        let h1 := bst.h.set_res_sz bst.h.min_clr_len
        let vs1 := { bst.vs with tmp_lits := bst.vs.tmp_lits.set 0 bst.uip }
        have hm1 : (DedFocusMem hp h0 h1 bst.ext vs1 ⋆ R) m_st :=
          dedFocus_of_tmp (by rw [hpk_eq, hb_tmp] at hm_st; exact sep_ac hm_st)
        have hlen1 : DeduceLengthsOk h1 vs1 :=
          { ded_lengthsOk_with_res bst.len bst.h.min_clr_len with
            tmp_lits_len := by rw [List.length_set]; exact bst.len.tmp_lits_len }
        have hstat1 : DedStaticEq h0 h1 vs0 vs1 := bst.stat.trans ⟨⟨rfl, rfl⟩, rfl, rfl, rfl,
          fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide), rfl⟩
        refine wp_call_of_spec _ _ (ded_clear_call_wp hClr hlen1.toResetAna hstat1.hdr.cfg hm1
          fun mrk' m' hmrk _ _ hzero hm' => ?_)
        dsimp only [Arg.val] at hm'; dsimp only [wp_ret]
        exact ded_post_ret1 hQ bst.m6 bst.ext_rel (ded_lengthsOk_clear hlen1 hmrk)
          (ded_cutCoreInvW_congr bst.hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            rfl rfl) (fun v hv => hzero bst.cov v hv) (dedStaticEq_mrk hstat1 ⟨rfl, rfl⟩)
          bst.tl_ge bst.tl_cv bst.low rfl rfl rfl rfl rfl rfl hlv hlt hf hent hm'

private def DedArenaTail (hp : BitVec 64) (h_ptr : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆ array (t := i8) h_ptr.mark vs.mark ⋆
    array (t := i32) h_ptr.level vs.level ⋆ array (t := i32) h_ptr.reason vs.reason ⋆
    array (t := i32) h_ptr.trail vs.trail ⋆ array (t := i32) h_ptr.tmp_lits vs.tmp_lits ⋆
    ArrSet h_ptr dedRestArrs vs ⋆ R

private theorem dedFocus_to_arena {hp h_ptr h ext vs R m}
    (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m) :
    (Eq (h.toBytes.At hp) ⋆ array (t := i32) h_ptr.arena vs.arena ⋆
      DedArenaTail hp h_ptr ext vs R) m := by
  unfold DedFocusMem at hm; unfold DedArenaTail; dsimp only [FullHdr.At] at *; exact sep_ac hm

private theorem dedFocus_of_arena {hp h_ptr h ext vs R m}
    (hm : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h_ptr.arena vs.arena ⋆
      DedArenaTail hp h_ptr ext vs R) m) : (DedFocusMem hp h_ptr h ext vs ⋆ R) m := by
  unfold DedArenaTail at hm; unfold DedFocusMem; dsimp only [FullHdr.At] at *; exact sep_ac hm

private abbrev dedOtfsSubsumeRet2Expr (hp resolved_v init_res_sz old_ct old_cr : Val i64)
    (new_confl_arg : Arg Val i32) (to_bin : Bool) : Expr Val Cont [i64] :=
  .group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
    dedAddLoad i64 hp 272#64 fun ld => dedAddStore i64 (.var ld) hp 1144#64 (dedReset hp 2#64))
    Blocks.nil) fun Js =>
    dedCmp64 .eq (.var resolved_v) (.imm 1#64) fun p => .jnz (.var p)
      (dedAddLoad i64 hp 1144#64 fun ld => dedCmp64 .ult (.var ld) (.var init_res_sz) fun p2 =>
        .jnz (.var p2)
          (.call (as := [i64, i32, i64, i64, .bool]) (bs := []) "kissat_on_the_fly_subsume"
            (.var hp, new_confl_arg, .var old_ct, .var old_cr, .imm to_bin, ())
            fun _ => .jump Js.1 PUnit.unit) (.jump Js.1 PUnit.unit)) (.jump Js.1 PUnit.unit)

private abbrev dedOtfsBinStep (hp : Val i64) (off : BitVec 64) (Jred : Cont []) :
    Expr Val Cont [i64] :=
  .group (fun _ => Blocks.cons (fun (_ : Tup Val []) => .jump Jred PUnit.unit) Blocks.nil) fun J =>
    dedAddLoad i64 hp off fun n => dedCmp64 .ugt (.var n) (.imm 0#64) fun pb =>
      .jnz (.var pb) (dedAddLoad i64 hp off fun n' => dedOp64 (.sub i64) (.var n') (.imm 1#64)
        fun pc => dedAddStore i64 (.var pc) hp off (.jump J.1 PUnit.unit)) (.jump J.1 PUnit.unit)

private abbrev dedOtfsBinTrueExpr (hp : Val i64) (rsn : Val i32)
    (resolved_v init_res_sz old_ct old_cr : Val i64) : Expr Val Cont [i64] :=
  dedAddLoad i64 hp 112#64 fun ar_p => dedZext64 rsn fun r64 =>
    dedArr32Load ar_p r64 fun hdr_w =>
      .let_ { sig := [i32, i32], code := .and i32,
              args := (.var hdr_w, .imm 0x00400000#32, ()) } fun p16 =>
        dedCmp32 .ne (.var p16.1) (.imm 0#32) fun rsn_red =>
          .group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
            dedOtfsSubsumeRet2Expr hp resolved_v init_res_sz old_ct old_cr (.imm 0#32) true)
            Blocks.nil) fun Jred =>
            .jnz (.var rsn_red) (dedOtfsBinStep hp 496#64 Jred.1) (dedOtfsBinStep hp 488#64 Jred.1)

private abbrev dedOtfsLargeTrueExpr (hp : Val i64) (rsn : Val i32)
    (resolved_v init_res_sz old_ct old_cr : Val i64) : Expr Val Cont [i64] :=
  dedAddStore i64 (.imm 2#64) hp 528#64
    (dedZext64 rsn fun r64 => dedAddStore i64 (.var r64) hp 176#64
      (dedOtfsSubsumeRet2Expr hp resolved_v init_res_sz old_ct old_cr (.var rsn) false))

private theorem ded_otfs_subsume_ret2_wp {Γ : Env}
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut_u} {hp : Val i64} {h0 h_otfs : FullHdr} {ext0 ext_otfs} {vs0 vs_otfs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {resolved_v init_res_sz old_ct old_cr : BitVec 64} {new_confl_arg : Arg Val i32}
    {new_confl : BitVec 32} {to_bin : Bool} (hnc : new_confl_arg.val = new_confl)
    (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q) (hm6 : M6Geom hp ext_otfs)
    (hext : M6ExtW2aRel ext0 ext_otfs) (hlen : DeduceLengthsOk h_otfs vs_otfs)
    (hw : DeduceCutCoreInvW F0 F_cur cut_u h_otfs vs_otfs)
    (hlp : SparseWatchLargePairs0 h_otfs vs_otfs)
    (hcov : AnaMarksCov h_otfs vs_otfs.mark vs_otfs.work_stk1)
    (hstat : DedStaticEq h0 h_otfs vs0 vs_otfs)
    (hconfl : DeduceConflictOkCut F_cur cut_u h_otfs vs_otfs)
    (hng_old : resolved_v = 1#64 → h_otfs.res_sz < init_res_sz → old_ct = 2#64 →
      old_cr ≠ 0xFFFFFFFF#64 → arenaClauseGarb vs_otfs.arena old_cr.toNat = false)
    (hsub_pre : resolved_v = 1#64 → h_otfs.res_sz < init_res_sz → old_ct = 2#64 →
      old_cr ≠ 0xFFFFFFFF#64 → old_cr.toNat ∈ arenaClauseRefs h_otfs vs_otfs.arena ∧
      (to_bin = false → new_confl.toNat ∈ arenaClauseRefs h_otfs vs_otfs.arena) ∧
      ∀ idx < h_otfs.trail_end.toNat, let v := (vs_otfs.trail[idx]?.getD 0#32).toNat / 2
        let rsn := vs_otfs.reason[v]?.getD 0xFFFFFFFF#32
        (idx < cut_u ∨ (vs_otfs.level[v]?.getD 0#32).toNat < h_otfs.cur_level.toNat) →
        rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ old_cr.toNat)
    (hconfl_pres : resolved_v = 1#64 → h_otfs.res_sz < init_res_sz →
      ∀ (arena' : List (BitVec 32)) (ag' ni' nr' : BitVec 64),
        let h' := otfsSubsumeHdr h_otfs ag' nr' ni'; let vs' := { vs_otfs with arena := arena' }
        arenaClauseRefs h' arena' = arenaClauseRefs h_otfs vs_otfs.arena →
        (∀ r ∈ arenaClauseRefs h_otfs vs_otfs.arena, arenaClauseLits arena' r =
          arenaClauseLits vs_otfs.arena r ∧ ((old_ct = 2#64 → r ≠ old_cr.toNat) →
            arenaClauseGarb arena' r = arenaClauseGarb vs_otfs.arena r)) →
        DeduceConflictOkCut F_cur cut_u h' vs')
    (hm : (DedFocusMem hp h0 h_otfs ext_otfs vs_otfs ⋆ R) m) :
    wp Γ Q X (dedOtfsSubsumeRet2Expr hp resolved_v init_res_sz old_ct old_cr
      new_confl_arg to_bin) m := by
  have hm_hdr := dedFocus_to_hdr hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun (_ : Tup Val []) m' => ∃ (h_s : FullHdr) (vs_s : ArrVals),
          DeduceLengthsOk h_s vs_s ∧ DeduceCutCoreInvW F0 F_cur cut_u h_s vs_s ∧
          SparseWatchLargePairs0 h_s vs_s ∧ AnaMarksCov h_s vs_s.mark vs_s.work_stk1 ∧
          DedStaticEq h0 h_s vs0 vs_s ∧
          DeduceConflictOkCut F_cur cut_u h_s vs_s ∧ (DedFocusMem hp h0 h_s ext_otfs vs_s ⋆ R) m')
        (fun _ () m' ⟨h_s, vs_s, hlen_s, hw_s, hlp_s, hcov_s, hstat_s, hconfl_s, hm_s⟩ => by
          rw [Blocks.get_here]; have hm_s_hdr := dedFocus_to_hdr hm_s
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_res hm_res
              let h1 := h_s.set_res_sz h_s.min_clr_len
              have hm1 : (DedFocusMem hp h0 h1 ext_otfs vs_s ⋆ R) m_res := dedFocus_of_hdr hm_res
              have hlen1 := ded_lengthsOk_with_res hlen_s h_s.min_clr_len
              have hstat1 : DedStaticEq h0 h1 vs0 vs_s :=
                hstat_s.trans ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
              refine wp_call_of_spec _ _ (ded_clear_call_wp hClr hlen1.toResetAna hstat1.hdr.cfg hm1
                fun mrk' m'' hmrk _ _ hzero hm'' => ?_)
              dsimp only [Arg.val] at hm''; dsimp only [wp_ret]
              exact ded_post_ret2 hQ hm6 hext (ded_lengthsOk_clear hlen1 hmrk)
                (ded_cutCoreInvW_congr hw_s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  rfl rfl) (SparseWatchLargePairs0.congr rfl rfl rfl rfl rfl rfl hlp_s)
                (ded_conflOk_congr hconfl_s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                    fun _ => ⟨rfl, rfl⟩) (fun v hv => hzero hcov_s v hv)
                (dedStaticEq_mrk hstat1 ⟨rfl, rfl⟩) hm'')
        (fun Js hJs => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hr1 : resolved_v = 1#64 := by assumption
                have hlt : h_otfs.res_sz < init_res_sz := by assumption
                dsimp only
                refine wp_call_of_spec _ _ (ded_otfs_subsume_call_wp hSub (old_ctype := old_ct)
                  (old_cref := old_cr) (new_confl := new_confl_arg.val) (to_bin := to_bin)
                  hlen.toOtfsSubsume hw hlp (hng_old hr1 hlt) (by rw [hnc]; exact hsub_pre hr1 hlt)
                  hstat.hdr.cfg hm
                  fun arena' ag' ni' nr' m' hok' hw' hlp' hrefs' hprops' hm' => ?_)
                let h' := otfsSubsumeHdr h_otfs ag' nr' ni'
                let vs' := { vs_otfs with arena := arena' }
                have hstat' : DedStaticEq h0 h' vs0 vs' := hstat.trans ⟨⟨rfl, rfl⟩, rfl, rfl, rfl,
                  fun (a : ArrayFieldTag) ha => by
                    cases a <;> first | rfl | exact absurd (by decide : _ ∈ deduceArrs) ha, hrefs'⟩
                exact hJs () m' ⟨h', vs', { hlen with arena_len_arr := hok'.arena_len_arr }, hw',
                  hlp', hcov, hstat', hconfl_pres hr1 hlt arena' ag' ni' nr' hrefs' hprops', hm'⟩
            · ftactic => exact ⟨h_otfs, vs_otfs, hlen, hw, hlp, hcov, hstat, hconfl, hm⟩
            · ftactic => exact ⟨h_otfs, vs_otfs, hlen, hw, hlp, hcov, hstat, hconfl, hm⟩)

private theorem dedStaticEq_of_anaRsn {h0 h1 h2 : FullHdr} {vs0 vs1 : ArrVals}
    {mrk' : List (BitVec 8)} {tmp' mclr' ar' ws' : List (BitVec 32)}
    (hs : DedStaticEq h0 h1 vs0 vs1) (hfrm : DeduceHdrFrame h1 h2)
    (hrefs : arenaClauseRefs h2 ar' = arenaClauseRefs h1 vs1.arena) :
    DedStaticEq h0 h2 vs0 { vs1 with mark := mrk', tmp_lits := tmp', min_clr := mclr',
                                     arena := ar', work_stk1 := ws' } :=
  hs.trans ⟨hfrm, rfl, rfl, rfl,
    fun a ha => by cases a <;> first | rfl | exact absurd (by decide : _ ∈ deduceArrs) ha, hrefs⟩

private def DedLpArrTail (hp : BitVec 64) (h_ptr : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆ array (t := i32) h_ptr.tmp_lits vs.tmp_lits ⋆
    array (t := i32) h_ptr.arena vs.arena ⋆ ArrSet h_ptr dedRestArrs vs ⋆ R

private theorem dedFocus_to_lparr {hp h_ptr h ext vs R m}
    (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m) :
    (Eq (h.toBytes.At hp) ⋆ array (t := i8) h_ptr.mark vs.mark ⋆
      array (t := i32) h_ptr.level vs.level ⋆ array (t := i32) h_ptr.reason vs.reason ⋆
      array (t := i32) h_ptr.trail vs.trail ⋆ DedLpArrTail hp h_ptr ext vs R) m := by
  unfold DedFocusMem at hm; unfold DedLpArrTail; dsimp only [FullHdr.At] at *; exact sep_ac hm

private theorem dedFocus_of_lparr {hp h_ptr h ext vs R m}
    (hm : (Eq (h.toBytes.At hp) ⋆ array (t := i8) h_ptr.mark vs.mark ⋆
      array (t := i32) h_ptr.level vs.level ⋆ array (t := i32) h_ptr.reason vs.reason ⋆
      array (t := i32) h_ptr.trail vs.trail ⋆ DedLpArrTail hp h_ptr ext vs R) m) :
    (DedFocusMem hp h_ptr h ext vs ⋆ R) m := by
  unfold DedLpArrTail at hm; unfold DedFocusMem; dsimp only [FullHdr.At] at *; exact sep_ac hm

private structure DedLpState (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
    (hp : BitVec 64) (h0 hb : FullHdr) (ext0 : List (BitVec 64)) (vs0 : ArrVals) where
  cut_cur : Nat
  h : FullHdr
  ext : List (BitVec 64)
  vs : ArrVals
  idx : BitVec 64
  resolved : BitVec 64
  hcut_le : cut_cur ≤ cut
  hinv : DedStateInv F0 F_cur cut_cur idx.toNat hp h0 h ext0 ext vs0 vs
  hidx : idx.toNat ≤ h.trail_end.toNat
  hres_bd : resolved.toNat + idx.toNat ≤ h.trail_end.toNat
  hrsz0 : resolved = 0#64 → h.res_sz = hb.res_sz
  hct0 : resolved = 0#64 → h.confl_type = h0.confl_type ∧ h.confl_ref = h0.confl_ref ∧
    arenaClauseRefs h vs.arena = arenaClauseRefs h0 vs0.arena ∧
    (h0.confl_type = 2#64 → arenaClauseGarb vs.arena h0.confl_ref.toNat = false)

private def dedBrkState_of_lp {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h0 hb : FullHdr} {ext0 : List (BitVec 64)} {vs0 : ArrVals}
    (st : DedLpState F0 F_cur cut hp h0 hb ext0 vs0) : DedBrkState F0 F_cur hp h0 ext0 vs0 :=
  ⟨st.cut_cur, st.h, st.ext, st.vs, st.idx, 0xFFFFFFFF#32, st.resolved, st.hinv.m6,
   st.hinv.ext_rel, st.hinv.len, st.hinv.hw, st.hinv.cov, st.hinv.stat, st.hinv.tl_ge,
   st.hinv.tl_cv, st.hinv.low, Or.inl rfl⟩

private noncomputable def ded_uip_brk_state {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h0 hb : FullHdr} {ext0 : List (BitVec 64)} {vs0 : ArrVals}
    (st : DedLpState F0 F_cur cut hp h0 hb ext0 vs0) (idx' : BitVec 64) (p_bv : BitVec 32)
    (hidx_pos : 0 < st.idx.toNat) (hidx'_toNat : idx'.toNat = st.idx.toNat - 1)
    (hidx'_te : idx'.toNat < st.h.trail_end.toNat)
    (hp_nat : (st.vs.trail[idx'.toNat]?.getD 0#32).toNat = p_bv.toNat)
    (hm_p : st.vs.mark[p_bv.toNat / 2]?.getD 0#8 ≠ 0#8)
    (hl_p : (st.vs.level[p_bv.toNat / 2]?.getD 0#32).toNat = st.h.cur_level.toNat)
    (htc0 : st.h.tmp_cnt - 1#64 = 0#64) : DedBrkState F0 F_cur hp h0 ext0 vs0 :=
  let hs := st.hinv; let h_brk := st.h.set_tmp_cnt (st.h.tmp_cnt - 1#64)
  have hst_eq : st.idx.toNat = idx'.toNat + 1 := by omega
  have hct0_idx : (dedCurTrailIdxs st.h st.vs idx'.toNat).length = 0 := by
    have h1 := hs.tc_eq
    rw [hst_eq, dedCurTrailIdxs_succ_true (by rw [hp_nat]; exact hm_p)
      (by rw [hp_nat]; exact hl_p), List.length_append, List.length_singleton] at h1
    have h2 : (st.h.tmp_cnt - 1#64).toNat = st.h.tmp_cnt.toNat - 1 := by bv_omega
    rw [htc0] at h2; change 0 = _ at h2; omega
  have hent_st : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (dedActiveResolvent st.h st.vs (idx'.toNat + 1))) := by
    have h1 := hs.ent; rwa [hst_eq] at h1
  have huip_ent := dedUip_entails hct0_idx (by rw [hp_nat]; exact hm_p)
    (by rw [hp_nat]; exact hl_p) hp_nat hent_st
  have huip_lt : (p_bv ^^^ 1#32).toNat < 2 * h_brk.cur_vars.toNat := by
    have hlt := hs.hw.trail_lits_lt idx'.toNat hidx'_te; rw [hp_nat] at hlt
    rw [bv32_xor1_toNat]; have hdiv := nat_xor1_div2 p_bv.toNat
    change p_bv.toNat ^^^ 1 < 2 * st.h.cur_vars.toNat; omega
  have huip_f : st.vs.values[(p_bv ^^^ 1#32).toNat]?.getD 0#8 = 0xFF#8 := by
    refine (hs.hw.vals_false_iff _ huip_lt).mpr ⟨idx'.toNat, hidx'_te, ?_⟩
    rw [hp_nat, bv32_xor1_toNat, nat_xor1_xor1]
  ⟨st.cut_cur, h_brk, st.ext, st.vs, idx', p_bv ^^^ 1#32, st.resolved, hs.m6, hs.ext_rel,
   { hs.len with },
   ded_cutCoreInvW_congr hs.hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hs.cov, hs.stat.trans ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩,
   hs.tl_ge, hs.tl_cv, hs.low,
   Or.inr ⟨htc0, hct0_idx, by rw [bv32_xor1_toNat, nat_xor1_div2]; exact hl_p,
     huip_lt, huip_f, huip_ent⟩⟩

private theorem ded_otfs_old_cr_ctx {F0 : CNF Nat} {F_cur : List (List Nat)} {cut st_cut : Nat}
    {h0 h3 h_c : FullHdr} {vs0 vs2 vs_c : ArrVals} {idx' resolved_old : BitVec 64}
    (hw0 : DeduceCutCoreInvW F0 F_cur cut h0 vs0) (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0)
    (hst_cut : st_cut ≤ cut) (hidx'_cut : idx'.toNat < st_cut)
    (hres_add1 : (resolved_old + 1#64).toNat = resolved_old.toNat + 1)
    (hr1 : resolved_old + 1#64 = 1#64) (hct2 : h3.confl_type = 2#64)
    (hinit : resolved_old = 0#64 → h3.confl_type = h0.confl_type ∧ h3.confl_ref = h0.confl_ref ∧
      arenaClauseRefs h3 vs2.arena = arenaClauseRefs h0 vs0.arena ∧
      (h0.confl_type = 2#64 → arenaClauseGarb vs2.arena h0.confl_ref.toNat = false))
    (hstat_c : DedStaticEq h0 h_c vs0 vs_c) :
    h3.confl_ref.toNat ∈ arenaClauseRefs h0 vs0.arena ∧
    (∀ (u_rsn : BitVec 32), (vs_c.trail[idx'.toNat]?.getD 0#32).toNat < 2 * h_c.cur_vars.toNat →
      vs_c.reason[(vs_c.trail[idx'.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = u_rsn →
      u_rsn ≠ 0xFFFFFFFF#32 → (u_rsn &&& pwBinFlag) = 0#32 → u_rsn.toNat ≠ h3.confl_ref.toNat) ∧
    (∀ idx < h_c.trail_end.toNat,
      let v := (vs_c.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vs_c.reason[v]?.getD 0xFFFFFFFF#32
      (idx < idx'.toNat ∨ (vs_c.level[v]?.getD 0#32).toNat < h_c.cur_level.toNat) →
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ h3.confl_ref.toNat) ∧
    arenaClauseRefs h3 vs2.arena = arenaClauseRefs h0 vs0.arena ∧
    arenaClauseGarb vs2.arena h3.confl_ref.toNat = false := by
  have hr0 : resolved_old = 0#64 := BitVec.eq_of_toNat_eq (by
    have h1 := congrArg BitVec.toNat hr1; rw [hres_add1] at h1
    change resolved_old.toNat + 1 = 1 at h1; change resolved_old.toNat = 0; omega)
  obtain ⟨hct0, hcr0, hrefs0, hng0⟩ := hinit hr0
  have hna := ded_otfs_old_cr_nonactive hw0 hconfl0 (Nat.lt_of_lt_of_le hidx'_cut hst_cut) hstat_c
    (by rwa [← hct0])
  rw [hcr0]; exact ⟨hna.1, hna.2.1, hna.2.2, hrefs0, hng0 (hct0.symm.trans hct2)⟩

private theorem ded_otfs_bin_wp {Γ : Env} (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 hb h2 h3 : FullHdr} {ext0 ext2} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m3 : Mem 64} {idx' : BitVec 64}
    {p_bv rsn : BitVec 32} {resolved_old init_res_sz : BitVec 64} {st_cut : Nat} {Jo : Cont []}
    (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0) (hcur_pos : 0 < h0.cur_level.toNat)
    (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0) (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hJo : ∀ (_ : Tup Val []) (m'' : Mem 64), (∃ st' : DedLpState F0 F_cur cut hp h0 hb ext0 vs0,
      st'.idx = idx' ∧ st'.h.tmp_cnt = h2.tmp_cnt ∧ st'.resolved = resolved_old + 1#64 ∧
      (DedFocusMem hp h0 st'.h st'.ext st'.vs ⋆ R) m'') → Jo PUnit.unit m'')
    (hst_cut : st_cut ≤ cut) (hidx'_cut : idx'.toNat < st_cut)
    (hidx'_te : idx'.toNat < h3.trail_end.toNat) (h2_tc : h3.tmp_cnt = h2.tmp_cnt)
    (hres_add1 : (resolved_old + 1#64).toNat = resolved_old.toNat + 1)
    (hres_nz1 : resolved_old + 1#64 ≠ 0#64)
    (hres_bd3 : (resolved_old + 1#64).toNat + idx'.toNat ≤ h3.trail_end.toNat)
    (hs3 : DedStateInv F0 F_cur st_cut idx'.toNat hp h0 h3 ext0 ext2 vs0 vs2)
    (hp_get3 : (vs2.trail[idx'.toNat]?.getD 0#32).toNat = p_bv.toNat)
    (hrsn_get3 : vs2.reason[p_bv.toNat / 2]?.getD 0xFFFFFFFF#32 = rsn)
    (hlvl_get3 : (vs2.level[p_bv.toNat / 2]?.getD 0#32).toNat = h3.cur_level.toNat)
    (hnb : (rsn &&& pwBinFlag) = 0#32) (hcref : rsn.toNat ∈ arenaClauseRefs h3 vs2.arena)
    (hng : arenaClauseGarb vs2.arena rsn.toNat = false)
    (hmrk_rsn : ∀ l ∈ arenaClauseLits vs2.arena rsn.toNat, l / 2 ≠ p_bv.toNat / 2 →
      0 < (vs2.level[l / 2]?.getD 0#32).toNat → vs2.mark[l / 2]?.getD 0#8 ≠ 0#8)
    (hant_eq : h3.ant_sz.toNat = ((arenaClauseLits vs2.arena rsn.toNat).filter fun l =>
      decide (0 < (vs2.level[l / 2]?.getD 0#32).toNat)).length)
    (hant3 : h3.ant_sz = 3#64) (hlt_ant : h3.res_sz < h3.ant_sz)
    (hinit : resolved_old = 0#64 → h3.confl_type = h0.confl_type ∧ h3.confl_ref = h0.confl_ref ∧
      arenaClauseRefs h3 vs2.arena = arenaClauseRefs h0 vs0.arena ∧
      (h0.confl_type = 2#64 → arenaClauseGarb vs2.arena h0.confl_ref.toNat = false))
    (hm3 : (DedFocusMem hp h0 h3 ext2 vs2 ⋆ R) m3) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool])
      "kissat_binary_on_the_fly_strengthen" (.var hp, .var rsn, .var p_bv, ()) fun p_11 =>
      .jnz (.var p_11.1) (dedOtfsBinTrueExpr hp rsn (resolved_old + 1#64) init_res_sz
        h3.confl_type h3.confl_ref) (.jump Jo PUnit.unit)) m3 := by
  have huip_lt : p_bv.toNat < 2 * h3.cur_vars.toNat := by
    have h1 := hs3.hw.trail_lits_lt idx'.toNat hidx'_te; rwa [hp_get3] at h1
  have hent_b := otfs_entails_bin_of_res_lt_ant hs3 hcur_pos hidx'_te hidx'_cut hp_get3 hrsn_get3
    hlvl_get3 hnb hcref hng hmrk_rsn hant_eq hant3 hlt_ant
  refine wp_call_of_spec _ _ (ded_otfs_bin_call_wp hBin hs3.len.toOtfsBin hs3.hw hcref hng huip_lt
    hidx'_cut hp_get3 hrsn_get3 hlvl_get3 hent_b hs3.stat.hdr.cfg hm3
    fun ok_b h_b ar_b wv_b ws_b wso_b m_b hpres_b hok_b hw_b hrefs_b hlp_b hng_oth_b hconfl_b
      hm_b => ?_)
  dsimp only [Arg.val] at hm_b; let vs_b : ArrVals :=
    { vs2 with arena := ar_b, watch_vec := wv_b, watch_stk := ws_b, wsort := wso_b }
  have hlen_b : DeduceLengthsOk h_b vs_b := ded_lengthsOk_otfsBin hs3.len hpres_b hok_b
  have hstat_b : DedStaticEq h0 h_b vs0 vs_b := hs3.stat.trans ⟨hpres_b.toDeduceHdrFrame, rfl, rfl,
    rfl, fun a hna => by cases a <;> first | rfl | exact absurd (by decide : _ ∈ deduceArrs) hna,
    hrefs_b⟩
  have hmv_b : h_b.max_vars = h3.max_vars := (congrArg FullHdrCfg.max_vars hstat_b.hdr.cfg).trans
    (congrArg FullHdrCfg.max_vars hs3.stat.hdr.cfg).symm
  have hcov_b : AnaMarksCov h_b vs_b.mark vs_b.work_stk1 := by
    have hc := hs3.cov; unfold AnaMarksCov at hc ⊢
    rw [hpres_b.min_clr_len, hstat_b.cur_vars, ← hs3.stat.cur_vars, hmv_b]; exact hc
  dsimp only; refine wp_jnz_bool ok_b rfl (fun ok_t => ?_) (fun _ => by
    have hs_fail := dedStateInv_otfs_fail hs3 hlen_b hw_b (hlp_b hs3.lp) hpres_b.toDeduceHdrFrame
      rfl rfl rfl rfl rfl rfl hpres_b.tmp_cnt hpres_b.tmp_len hpres_b.min_clr_len hpres_b.res_sz
      (fun a hna => by cases a <;> first | rfl | exact absurd (by decide : _ ∈ deduceArrs) hna)
      hrefs_b
    exact hJo () m_b ⟨⟨idx'.toNat, h_b, ext2, vs_b, idx', resolved_old + 1#64,
      Nat.le_of_lt (Nat.lt_of_lt_of_le hidx'_cut hst_cut), hs_fail,
      by rw [hstat_b.trail_end, ← hs3.stat.trail_end]; exact Nat.le_of_lt hidx'_te,
      by rw [hstat_b.trail_end, ← hs3.stat.trail_end]; exact hres_bd3,
      fun h => absurd h hres_nz1, fun h => absurd h hres_nz1⟩,
      rfl, by rw [hpres_b.tmp_cnt, h2_tc], rfl, hm_b⟩)
  have hcref_b : rsn.toNat ∈ arenaClauseRefs h_b vs_b.arena := by rw [hrefs_b]; exact hcref
  have hwf_b := hw_b.arena.refs_wf rsn.toNat hcref_b; have hcap_b := hlen_b.arena_cap_lt
  unfold dimacsBound at hcap_b; have har_len_b := hlen_b.arena_len_le
  have har_arr_b := hlen_b.arena_len_arr
  have hrsn_lt_ar : (BitVec.setWidth 64 rsn).toNat < vs_b.arena.length := by
    rw [bv32_setWidth64_toNat]; omega
  have har_ptr_b : h_b.arena = h0.arena := congrArg FullHdrCfg.arena hstat_b.hdr.cfg
  have hm_ar := dedFocus_to_arena hm_b; rw [← har_ptr_b] at hm_ar
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun (_ : Tup Val []) m' => ∃ (nr' ni' : BitVec 64),
          (DedFocusMem hp h0 ((h_b.set_num_redundant nr').set_num_irred ni') ext2 vs_b ⋆ R) m')
        (fun _ () m' ⟨nr', ni', hm'⟩ => by
          rw [Blocks.get_here]; let h_cnt := (h_b.set_num_redundant nr').set_num_irred ni'
          have hw_c : DeduceCutCoreInvW F0 F_cur idx'.toNat h_cnt vs_b :=
            deduceCutCoreInvW_with_hdr hw_b rfl rfl rfl rfl rfl rfl rfl
          have hstat_c : DedStaticEq h0 h_cnt vs0 vs_b :=
            hstat_b.trans ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
          have hconfl_c : DeduceConflictOkCut F_cur idx'.toNat h_cnt vs_b :=
            ded_conflOk_congr (hconfl_b ok_t).2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (fun h => by rw [(hconfl_b ok_t).1] at h; cases h)
          have hlp_c : SparseWatchLargePairs0 h_cnt vs_b :=
            SparseWatchLargePairs0.congr rfl rfl rfl rfl rfl rfl (hlp_b hs3.lp)
          refine ded_otfs_subsume_ret2_wp hClr hSub (h_otfs := h_cnt) (new_confl := 0#32) rfl hQ
            hs3.m6 hs3.ext_rel { hlen_b with } hw_c hlp_c hcov_b hstat_c hconfl_c
            (fun hr1 _ hold2 _ => by
              obtain ⟨hmem0, hna1, _, hrefs0, hng0⟩ := ded_otfs_old_cr_ctx hw0.core hconfl0 hst_cut
                hidx'_cut hres_add1 hr1 hold2 hinit hstat_c
              have hrsn_ne : rsn ≠ 0xFFFFFFFF#32 := fun h => by subst h; simp [pwBinFlag] at hnb
              have hrsn_u : vs_b.reason[(vs_b.trail[idx'.toNat]?.getD 0#32).toNat / 2]?.getD
                  0xFFFFFFFF#32 = rsn := by
                rw [show vs_b.reason = vs2.reason from rfl, show vs_b.trail = vs2.trail from rfl,
                  hp_get3, hrsn_get3]
              have htr_lt :
                  (vs_b.trail[idx'.toNat]?.getD 0#32).toNat < 2 * h_cnt.cur_vars.toNat := by
                rw [show vs_b.trail = vs2.trail from rfl, hp_get3, hstat_c.cur_vars,
                  ← hs3.stat.cur_vars]; exact huip_lt
              have href_b : h3.confl_ref.toNat ∈ arenaClauseRefs h3 vs2.arena := by
                rw [hrefs0]; exact hmem0
              exact (hng_oth_b h3.confl_ref.toNat href_b
                (Ne.symm (hna1 rsn htr_lt hrsn_u hrsn_ne hnb))).trans hng0)
            (fun hr1 _ hold2 _ => ?_)
            (fun _ _ ar' ag' ni'' nr'' hrefs' _ => ded_conflOk_congr (hconfl_b ok_t).2 rfl rfl rfl
              rfl rfl rfl rfl rfl rfl hrefs' (fun h => by rw [(hconfl_b ok_t).1] at h; cases h)) hm'
          obtain ⟨_, _, hna2, hrefs0, _⟩ := ded_otfs_old_cr_ctx hw0.core hconfl0 hst_cut hidx'_cut
            hres_add1 hr1 hold2 hinit hstat_c
          refine ⟨?_, fun h => Bool.noConfusion h, hna2⟩
          have har_c : arenaClauseRefs h_cnt vs_b.arena = arenaClauseRefs h_b vs_b.arena := rfl
          rwa [har_c, hrefs_b, hrefs0])
        (fun Jred hJred => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_group (fun (_ : Tup Val []) m' => ∃ nr' : BitVec 64,
                    (DedFocusMem hp h0 (h_b.set_num_redundant nr') ext2 vs_b ⋆ R) m')
                  (fun _ () m' ⟨nr', hm'⟩ => by
                    rw [Blocks.get_here]; exact hJred () m' ⟨nr', h_b.num_irred, hm'⟩)
                  (fun Jnr _ => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i m' hm'; exact ⟨h_b.num_redundant - 1#64, dedFocus_of_arena
                            (by rw [har_ptr_b] at hm'; exact sep_ac hm')⟩
                      · ftactic => exact ⟨h_b.num_redundant, dedFocus_of_arena
                          (by rw [har_ptr_b] at hm_ar; exact sep_ac hm_ar)⟩)
            · ftactic =>
                refine wp_join_group (fun (_ : Tup Val []) m' => ∃ ni' : BitVec 64,
                    (DedFocusMem hp h0 (h_b.set_num_irred ni') ext2 vs_b ⋆ R) m')
                  (fun _ () m' ⟨ni', hm'⟩ => by
                    rw [Blocks.get_here]
                    have hm_ : (DedFocusMem hp h0 ((h_b.set_num_redundant
                        h_b.num_redundant).set_num_irred ni') ext2 vs_b ⋆ R) m' := hm'
                    exact hJred () m' ⟨h_b.num_redundant, ni', hm_⟩)
                  (fun Jni _ => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i m' hm'; exact ⟨h_b.num_irred - 1#64, dedFocus_of_arena
                            (by rw [har_ptr_b] at hm'; exact sep_ac hm')⟩
                      · ftactic => exact ⟨h_b.num_irred, dedFocus_of_arena
                          (by rw [har_ptr_b] at hm_ar; exact sep_ac hm_ar)⟩))

private theorem ded_otfs_large_wp {Γ : Env} (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 hb h2 h3 : FullHdr} {ext0 ext2} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m3 : Mem 64} {idx' : BitVec 64}
    {p_bv rsn : BitVec 32} {resolved_old init_res_sz : BitVec 64} {st_cut : Nat} {Jo : Cont []}
    (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0) (hcur_pos : 0 < h0.cur_level.toNat)
    (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0) (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hJo : ∀ (_ : Tup Val []) (m'' : Mem 64), (∃ st' : DedLpState F0 F_cur cut hp h0 hb ext0 vs0,
      st'.idx = idx' ∧ st'.h.tmp_cnt = h2.tmp_cnt ∧ st'.resolved = resolved_old + 1#64 ∧
      (DedFocusMem hp h0 st'.h st'.ext st'.vs ⋆ R) m'') → Jo PUnit.unit m'')
    (hst_cut : st_cut ≤ cut) (hidx'_cut : idx'.toNat < st_cut)
    (hidx'_te : idx'.toNat < h3.trail_end.toNat) (h2_tc : h3.tmp_cnt = h2.tmp_cnt)
    (hres_add1 : (resolved_old + 1#64).toNat = resolved_old.toNat + 1)
    (hres_nz1 : resolved_old + 1#64 ≠ 0#64)
    (hres_bd3 : (resolved_old + 1#64).toNat + idx'.toNat ≤ h3.trail_end.toNat)
    (hs3 : DedStateInv F0 F_cur st_cut idx'.toNat hp h0 h3 ext0 ext2 vs0 vs2)
    (hp_get3 : (vs2.trail[idx'.toNat]?.getD 0#32).toNat = p_bv.toNat)
    (hrsn_get3 : vs2.reason[p_bv.toNat / 2]?.getD 0xFFFFFFFF#32 = rsn)
    (hlvl_get3 : (vs2.level[p_bv.toNat / 2]?.getD 0#32).toNat = h3.cur_level.toNat)
    (hnb : (rsn &&& pwBinFlag) = 0#32) (hcref : rsn.toNat ∈ arenaClauseRefs h3 vs2.arena)
    (hng : arenaClauseGarb vs2.arena rsn.toNat = false)
    (hmrk_rsn : ∀ l ∈ arenaClauseLits vs2.arena rsn.toNat, l / 2 ≠ p_bv.toNat / 2 →
      0 < (vs2.level[l / 2]?.getD 0#32).toNat → vs2.mark[l / 2]?.getD 0#8 ≠ 0#8)
    (hant_eq : h3.ant_sz.toNat = ((arenaClauseLits vs2.arena rsn.toNat).filter fun l =>
      decide (0 < (vs2.level[l / 2]?.getD 0#32).toNat)).length) (hlt_ant : h3.res_sz < h3.ant_sz)
    (hinit : resolved_old = 0#64 → h3.confl_type = h0.confl_type ∧ h3.confl_ref = h0.confl_ref ∧
      arenaClauseRefs h3 vs2.arena = arenaClauseRefs h0 vs0.arena ∧
      (h0.confl_type = 2#64 → arenaClauseGarb vs2.arena h0.confl_ref.toNat = false))
    (hm3 : (DedFocusMem hp h0 h3 ext2 vs2 ⋆ R) m3) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool])
      "kissat_large_on_the_fly_strengthen" (.var hp, .var rsn, .var p_bv, ()) fun p_11 =>
      .jnz (.var p_11.1) (dedOtfsLargeTrueExpr hp rsn (resolved_old + 1#64) init_res_sz
        h3.confl_type h3.confl_ref) (.jump Jo PUnit.unit)) m3 := by
  have huip_lt : p_bv.toNat < 2 * h3.cur_vars.toNat := by
    have h1 := hs3.hw.trail_lits_lt idx'.toNat hidx'_te; rwa [hp_get3] at h1
  have hent_l := otfs_entails_large_of_res_lt_ant hs3 hcur_pos hidx'_te hidx'_cut hp_get3 hrsn_get3
    hlvl_get3 hnb hcref hng hmrk_rsn hant_eq hlt_ant
  refine wp_call_of_spec _ _ (ded_otfs_large_call_wp hLarge hs3.len.toOtfsLarge hs3.hw hs3.lp
    hcref hng huip_lt hidx'_cut hp_get3 hrsn_get3 hlvl_get3 hent_l hs3.stat.hdr.cfg hm3
    fun ok_l h_l fl_l ar_l wv_l ws_l wso_l m_l hpres_l hok_l hw_l hrefs_l hlp_l hng_oth_l hlits_l
      hm_l => ?_)
  dsimp only [Arg.val] at hm_l; let vs_l : ArrVals :=
    { vs2 with flags := fl_l, arena := ar_l, watch_vec := wv_l, watch_stk := ws_l, wsort := wso_l }
  have hlen_l : DeduceLengthsOk h_l vs_l := ded_lengthsOk_otfsLarge hs3.len hpres_l hok_l
  have hstat_l : DedStaticEq h0 h_l vs0 vs_l := hs3.stat.trans ⟨hpres_l.toDeduceHdrFrame, rfl, rfl,
    rfl, fun a hna => by cases a <;> first | rfl | exact absurd (by decide : _ ∈ deduceArrs) hna,
    hrefs_l⟩
  have hmv_l : h_l.max_vars = h3.max_vars := (congrArg FullHdrCfg.max_vars hstat_l.hdr.cfg).trans
    (congrArg FullHdrCfg.max_vars hs3.stat.hdr.cfg).symm
  have hcov_l : AnaMarksCov h_l vs_l.mark vs_l.work_stk1 := by
    have hc := hs3.cov; unfold AnaMarksCov at hc ⊢
    rw [hpres_l.min_clr_len, hstat_l.cur_vars, ← hs3.stat.cur_vars, hmv_l]; exact hc
  dsimp only; refine wp_jnz_bool ok_l rfl (fun ok_t => ?_) (fun _ => by
    have hs_fail := dedStateInv_otfs_fail hs3 hlen_l hw_l hlp_l hpres_l.toDeduceHdrFrame rfl rfl rfl
      rfl rfl rfl hpres_l.tmp_cnt hpres_l.tmp_len hpres_l.min_clr_len hpres_l.res_sz
      (fun a hna => by
        cases a <;> first | rfl | exact absurd (by decide : _ ∈ deduceArrs) hna) hrefs_l
    exact hJo () m_l ⟨⟨idx'.toNat, h_l, ext2, vs_l, idx', resolved_old + 1#64,
      Nat.le_of_lt (Nat.lt_of_lt_of_le hidx'_cut hst_cut), hs_fail,
      by rw [hstat_l.trail_end, ← hs3.stat.trail_end]; exact Nat.le_of_lt hidx'_te,
      by rw [hstat_l.trail_end, ← hs3.stat.trail_end]; exact hres_bd3,
      fun h => absurd h hres_nz1, fun h => absurd h hres_nz1⟩,
      rfl, by rw [hpres_l.tmp_cnt, h2_tc], rfl, hm_l⟩)
  have hm_l_hdr := dedFocus_to_hdr hm_l
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i hm_lg
      let h_lg := (h_l.set_confl_type 2#64).set_confl_ref (rsn.setWidth 64)
      have hm_lg' : (DedFocusMem hp h0 h_lg ext2 vs_l ⋆ R) _ := dedFocus_of_hdr hm_lg
      have hw_lg : DeduceCutCoreInvW F0 F_cur idx'.toNat h_lg vs_l :=
        deduceCutCoreInvW_with_hdr hw_l rfl rfl rfl rfl rfl rfl rfl
      have hstat_lg : DedStaticEq h0 h_lg vs0 vs_l :=
        hstat_l.trans ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
      dsimp only [Arg.val] at hlits_l; obtain ⟨hcref_l, hng_l, hvals_l⟩ := hlits_l ok_t
      have hconfl_lg := ded_conflOk_large_init (F_cur := F_cur) (h := h_lg) (vs := vs_l)
        hcref_l hng_l rfl rfl hvals_l
      have hrsn_ne : rsn ≠ 0xFFFFFFFF#32 := fun h => by subst h; simp [pwBinFlag] at hnb
      have hlp_lg : SparseWatchLargePairs0 h_lg vs_l :=
        SparseWatchLargePairs0.congr rfl rfl rfl rfl rfl rfl hlp_l
      refine ded_otfs_subsume_ret2_wp hClr hSub (h_otfs := h_lg) (new_confl := rsn) rfl hQ hs3.m6
        hs3.ext_rel { hlen_l with } hw_lg hlp_lg hcov_l hstat_lg hconfl_lg
        (fun hr1 _ hold2 _ => by
          obtain ⟨hmem0, hna1, _, hrefs0, hng0⟩ :=
            ded_otfs_old_cr_ctx hw0.core hconfl0 hst_cut hidx'_cut
              hres_add1 hr1 hold2 hinit hstat_lg
          have hrsn_u : vs_l.reason[(vs_l.trail[idx'.toNat]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32 = rsn := by
            rw [show vs_l.reason = vs2.reason from rfl, show vs_l.trail = vs2.trail from rfl,
              hp_get3, hrsn_get3]
          have htr_lt :
              (vs_l.trail[idx'.toNat]?.getD 0#32).toNat < 2 * h_lg.cur_vars.toNat := by
            rw [show vs_l.trail = vs2.trail from rfl, hp_get3, hstat_lg.cur_vars,
              ← hs3.stat.cur_vars]; exact huip_lt
          have href_l : h3.confl_ref.toNat ∈ arenaClauseRefs h3 vs2.arena := by
            rw [hrefs0]; exact hmem0
          exact (hng_oth_l h3.confl_ref.toNat href_l
            (Ne.symm (hna1 rsn htr_lt hrsn_u hrsn_ne hnb))).trans hng0)
        (fun hr1 _ hold2 _ => ?_)
        (fun hr1 _ ar' ag' ni' nr' hrefs' hprops' => ?_) hm_lg'
      · obtain ⟨hmem0, _, hna2, hrefs0, _⟩ :=
          ded_otfs_old_cr_ctx hw0.core hconfl0 hst_cut hidx'_cut hres_add1 hr1 hold2 hinit hstat_lg
        refine ⟨?_, fun _ => hcref_l, hna2⟩
        have har_lg : arenaClauseRefs h_lg vs_l.arena = arenaClauseRefs h_l vs_l.arena := rfl
        rwa [har_lg, hrefs_l, hrefs0]
      · have hmem_lits := hprops' rsn.toNat hcref_l
        have hcr_nat : h_lg.confl_ref.toNat = rsn.toNat := bv32_setWidth64_toNat rsn
        refine ded_conflOk_congr hconfl_lg rfl rfl rfl rfl rfl rfl rfl rfl rfl hrefs' fun _ =>
          ⟨by rw [hcr_nat]; refine hmem_lits.2 fun hold2 heq => ?_
              obtain ⟨_, hna1, _, _, _⟩ := ded_otfs_old_cr_ctx hw0.core hconfl0 hst_cut hidx'_cut
                hres_add1 hr1 hold2 hinit hstat_lg
              have hrsn_u : vs_l.reason[(vs_l.trail[idx'.toNat]?.getD 0#32).toNat / 2]?.getD
                  0xFFFFFFFF#32 = rsn := by
                rw [show vs_l.reason = vs2.reason from rfl, show vs_l.trail = vs2.trail from rfl,
                  hp_get3, hrsn_get3]
              have htr_lt :
                  (vs_l.trail[idx'.toNat]?.getD 0#32).toNat < 2 * h_lg.cur_vars.toNat := by
                rw [show vs_l.trail = vs2.trail from rfl, hp_get3, hstat_lg.cur_vars,
                  ← hs3.stat.cur_vars]; exact huip_lt
              exact hna1 rsn htr_lt hrsn_u hrsn_ne hnb heq, by rw [hcr_nat]; exact hmem_lits.1⟩

private abbrev dedRsnAfterExpr (hp : Val i64) (p_bv rsn : Val i32)
    (res_next init_res_sz : Val i64) (Js : Cont [i64, i32, i64]) : Expr Val Cont [i64] :=
  dedAddLoad i64 hp 184#64 fun ld => dedAddLoad i64 hp 1144#64 fun ld1 =>
    .group (fun _ => Blocks.cons (fun (p2 : Tup Val [i64]) =>
      dedAddLoad i64 hp 1136#64 fun ld2 =>
        .group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
          .jump Js (.var ld, .imm 0xFFFFFFFF#32, .var res_next, ())) Blocks.nil) fun Jsi =>
          dedCmp64 .uge (.var ld2) (.imm 3#64) fun p4 => .jnz (.var p4)
            (dedCmp64 .ult (.var p2.1) (.var ld2) fun p5 => .jnz (.var p5)
              (.let_ { sig := [i32, i32], code := .and i32,
                       args := (.var rsn, .imm 0x80000000#32, ()) } fun p6 =>
                dedCmp32 .eq (.var p6.1) (.imm 0#32) fun p7 => .jnz (.var p7)
                  (dedAddLoad i64 hp 528#64 fun oct => dedAddLoad i64 hp 176#64 fun ocr =>
                    .group (fun _ => Blocks.cons (fun (_ : Tup Val []) => .jump Jsi.1 PUnit.unit)
                      Blocks.nil) fun Jo =>
                      dedCmp64 .eq (.var ld2) (.imm 3#64) fun p10 => .jnz (.var p10)
                        (.call (as := [i64, i32, i32]) (bs := [.bool])
                          "kissat_binary_on_the_fly_strengthen" (.var hp, .var rsn, .var p_bv, ())
                          fun p11 => .jnz (.var p11.1)
                            (dedOtfsBinTrueExpr hp rsn res_next init_res_sz oct ocr)
                            (.jump Jo.1 PUnit.unit))
                        (.call (as := [i64, i32, i32]) (bs := [.bool])
                          "kissat_large_on_the_fly_strengthen" (.var hp, .var rsn, .var p_bv, ())
                          fun p11 => .jnz (.var p11.1)
                            (dedOtfsLargeTrueExpr hp rsn res_next init_res_sz oct ocr)
                            (.jump Jo.1 PUnit.unit)))
                  (.jump Jsi.1 PUnit.unit)) (.jump Jsi.1 PUnit.unit))
            (.jump Jsi.1 PUnit.unit)) Blocks.nil) fun Js1 =>
      dedCmp64 .ugt (.var ld1) (.imm 0#64) fun p2 => .jnz (.var p2)
        (dedOp64 (.sub i64) (.var ld1) (.imm 1#64) fun p3 =>
          dedAddStore i64 (.var p3) hp 1144#64 (.jump Js1.1 (.var p3, ())))
        (.jump Js1.1 (.var ld1, ()))

private theorem ded_rsn_after_wp {Γ : Env} (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 hb h2 : FullHdr} {ext0 ext2} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m2 : Mem 64} {idx' : BitVec 64}
    {p_bv rsn : BitVec 32} {resolved_old init_res_sz : BitVec 64} {Js : Cont [i64, i32, i64]}
    (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0) (hcur_pos : 0 < h0.cur_level.toNat)
    (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0) (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hJs : ∀ (xs : Tup Val [i64, i32, i64]) (m : Mem 64),
      (∃ st' : DedLpState F0 F_cur cut hp h0 hb ext0 vs0,
        st'.idx = idx' ∧ st'.h.tmp_cnt = xs.1 ∧ st'.resolved = xs.2.2.1 ∧
        (DedFocusMem hp h0 st'.h st'.ext st'.vs ⋆ R) m) → Js xs m)
    (st_cut : Nat) (hst_cut : st_cut ≤ cut) (hidx'_cut : idx'.toNat < st_cut)
    (hidx'_te : idx'.toNat < h2.trail_end.toNat) (hpos_res : 0#64 < h2.res_sz)
    (hs3 : DedStateInv F0 F_cur st_cut idx'.toNat hp h0
      (h2.set_res_sz (h2.res_sz - 1#64)) ext0 ext2 vs0 vs2)
    (hp_get3 : (vs2.trail[idx'.toNat]?.getD 0#32).toNat = p_bv.toNat)
    (hrsn_get3 : vs2.reason[p_bv.toNat / 2]?.getD 0xFFFFFFFF#32 = rsn)
    (hlvl_get3 : (vs2.level[p_bv.toNat / 2]?.getD 0#32).toNat = h2.cur_level.toNat)
    (hrsn_ar : (rsn &&& pwBinFlag) = 0#32 →
      rsn.toNat ∈ arenaClauseRefs (h2.set_res_sz (h2.res_sz - 1#64)) vs2.arena ∧
      arenaClauseGarb vs2.arena rsn.toNat = false ∧
      (h2.set_res_sz (h2.res_sz - 1#64)).ant_sz.toNat =
        ((arenaClauseLits vs2.arena rsn.toNat).filter fun l =>
          decide (0 < (vs2.level[l / 2]?.getD 0#32).toNat)).length)
    (hall_mrk3 : (rsn &&& pwBinFlag) = 0#32 →
      ∀ l ∈ arenaClauseLits vs2.arena rsn.toNat, l / 2 ≠ p_bv.toNat / 2 →
        0 < (vs2.level[l / 2]?.getD 0#32).toNat → vs2.mark[l / 2]?.getD 0#8 ≠ 0#8)
    (hres_bd0 : resolved_old.toNat + (idx'.toNat + 1) ≤ h2.trail_end.toNat)
    (hinit : resolved_old = 0#64 → (h2.set_res_sz (h2.res_sz - 1#64)).confl_type = h0.confl_type ∧
      (h2.set_res_sz (h2.res_sz - 1#64)).confl_ref = h0.confl_ref ∧
      arenaClauseRefs (h2.set_res_sz (h2.res_sz - 1#64)) vs2.arena = arenaClauseRefs h0 vs0.arena ∧
      (h0.confl_type = 2#64 → arenaClauseGarb vs2.arena h0.confl_ref.toNat = false))
    (hm2 : (DedFocusMem hp h0 h2 ext2 vs2 ⋆ R) m2) :
    wp Γ Q X (dedRsnAfterExpr hp p_bv rsn (resolved_old + 1#64) init_res_sz Js) m2 := by
  let h3 := h2.set_res_sz (h2.res_sz - 1#64)
  have hmv_lt := hs3.len.max_vars_lt; unfold dimacsBound at hmv_lt
  have hres_add1 : (resolved_old + 1#64).toNat = resolved_old.toNat + 1 := by
    have := hs3.len.trail_end_le; have : h3.trail_end = h2.trail_end := rfl; bv_omega
  have hres_nz1 : resolved_old + 1#64 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hres_add1] at this; change _ = 0 at this; omega
  have hres_bd3 : (resolved_old + 1#64).toNat + idx'.toNat ≤ h3.trail_end.toNat := by
    rw [hres_add1, show h3.trail_end = h2.trail_end from rfl]; omega
  let st3 : DedLpState F0 F_cur cut hp h0 hb ext0 vs0 := ⟨st_cut, h3, ext2, vs2, idx',
    resolved_old + 1#64, hst_cut, hs3, Nat.le_of_lt hidx'_te, hres_bd3,
    fun h => absurd h hres_nz1, fun h => absurd h hres_nz1⟩
  have hm2_hdr := dedFocus_to_hdr hm2
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun (p : Tup Val [i64]) m' =>
          p.1 = h3.res_sz ∧ (DedFocusMem hp h0 h3 ext2 vs2 ⋆ R) m')
        (fun _ (rsz, ()) m3 ⟨hrsz_eq, hm3⟩ => by
          rw [Blocks.get_here]; dsimp only; subst hrsz_eq; have hm3_hdr := dedFocus_to_hdr hm3
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (fun (_ : Tup Val []) m'' =>
                  ∃ st' : DedLpState F0 F_cur cut hp h0 hb ext0 vs0, st'.idx = idx' ∧
                    st'.h.tmp_cnt = h2.tmp_cnt ∧ st'.resolved = resolved_old + 1#64 ∧
                    (DedFocusMem hp h0 st'.h st'.ext st'.vs ⋆ R) m'')
                (fun _ () m'' h_ => by rw [Blocks.get_here]; exact hJs _ m'' h_)
                (fun Jc hJc => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hant_ge : 3#64 ≤ h3.ant_sz := by assumption
                        have hlt_ant : h3.res_sz < h3.ant_sz := by assumption
                        have hnb' : (rsn &&& pwBinFlag) = 0#32 := by assumption
                        obtain ⟨hcref, hng, hant_eq⟩ := hrsn_ar hnb'
                        refine wp_join_group (fun (_ : Tup Val []) m'' =>
                            ∃ st' : DedLpState F0 F_cur cut hp h0 hb ext0 vs0, st'.idx = idx' ∧
                              st'.h.tmp_cnt = h2.tmp_cnt ∧ st'.resolved = resolved_old + 1#64 ∧
                              (DedFocusMem hp h0 st'.h st'.ext st'.vs ⋆ R) m'')
                          (fun _ () m'' h_ => by rw [Blocks.get_here]; exact hJc () m'' h_)
                          (fun Jo hJo => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hant3 : h3.ant_sz = 3#64 := by assumption
                                  exact ded_otfs_bin_wp (h2 := h2) (h3 := h3) hClr hBin hSub hw0
                                    hcur_pos hconfl0 hQ hJo hst_cut hidx'_cut hidx'_te rfl
                                    hres_add1 hres_nz1 hres_bd3 hs3 hp_get3 hrsn_get3 hlvl_get3 hnb'
                                    hcref hng (hall_mrk3 hnb') hant_eq hant3 hlt_ant hinit hm3
                              · ftactic =>
                                  exact ded_otfs_large_wp (h2 := h2) (h3 := h3) hClr hLarge hSub
                                    hw0 hcur_pos hconfl0 hQ hJo hst_cut hidx'_cut hidx'_te rfl
                                    hres_add1 hres_nz1 hres_bd3 hs3 hp_get3 hrsn_get3 hlvl_get3 hnb'
                                    hcref hng (hall_mrk3 hnb') hant_eq hlt_ant hinit hm3)
                    · ftactic => exact ⟨st3, rfl, rfl, rfl, hm3⟩
                    · ftactic => exact ⟨st3, rfl, rfl, rfl, hm3⟩
                    · ftactic => exact ⟨st3, rfl, rfl, rfl, hm3⟩))
        (fun J1 hJ1 => by sym => fsteps_nogrp; ftactic =>
          rename_i m3 hm3; exact ⟨rfl, dedFocus_of_hdr hm3⟩)

private def ded_lp_skip_state {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h0 hb : FullHdr} {ext0 : List (BitVec 64)} {vs0 : ArrVals}
    (st : DedLpState F0 F_cur cut hp h0 hb ext0 vs0) (idx' : BitVec 64)
    (hidx_pos : 0 < st.idx.toNat) (hidx'_toNat : idx'.toNat = st.idx.toNat - 1)
    (hidx'_te : idx'.toNat < st.h.trail_end.toNat)
    (hnot : ¬ (st.vs.mark[(st.vs.trail[idx'.toNat]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 ∧
      (st.vs.level[(st.vs.trail[idx'.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        st.h.cur_level.toNat)) : DedLpState F0 F_cur cut hp h0 hb ext0 vs0 :=
  have hst_eq : idx'.toNat + 1 = st.idx.toNat := by omega
  ⟨st.cut_cur, st.h, st.ext, st.vs, idx', st.resolved, st.hcut_le,
   dedStateInv_skip (by have h1 := st.hinv; rwa [hst_eq]) rfl hnot, Nat.le_of_lt hidx'_te,
   by have := st.hres_bd; omega, st.hrsz0, st.hct0⟩

private theorem ded_lp_rsn_wp {Γ : Env} (hRsn : Γ.Has "kissat_analyze_reason" analyzeReasonSpec)
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 hb : FullHdr} {ext0} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m_hl : Mem 64} (st : DedLpState F0 F_cur cut hp h0 hb ext0 vs0)
    (idx' : BitVec 64) {p_bv rsn : BitVec 32} {Js : Cont [i64, i32, i64]}
    (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0) (hcur_pos : 0 < h0.cur_level.toNat)
    (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0) (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hJs : ∀ (xs : Tup Val [i64, i32, i64]) (m : Mem 64),
      (∃ st' : DedLpState F0 F_cur cut hp h0 hb ext0 vs0,
        st'.idx = idx' ∧ st'.h.tmp_cnt = xs.1 ∧ st'.resolved = xs.2.2.1 ∧
        (DedFocusMem hp h0 st'.h st'.ext st'.vs ⋆ R) m) → Js xs m)
    (hidx_pos : 0 < st.idx.toNat) (htc_pos : 0#64 < st.h.tmp_cnt)
    (hidx'_toNat : idx'.toNat = st.idx.toNat - 1) (hidx'_te : idx'.toNat < st.h.trail_end.toNat)
    (hp_bv : p_bv = st.vs.trail[idx'.toNat]?.getD 0#32)
    (hrsn_bv : rsn = st.vs.reason[(p_bv >>> 1#32).toNat]?.getD 0xFFFFFFFF#32)
    (hm_p : st.vs.mark[p_bv.toNat / 2]?.getD 0#8 ≠ 0#8)
    (hl_p : (st.vs.level[p_bv.toNat / 2]?.getD 0#32).toNat = st.h.cur_level.toNat)
    (hm_hl : (DedFocusMem hp h0 ((st.h.set_tmp_cnt (st.h.tmp_cnt - 1#64)).set_ant_sz 0#64)
      st.ext st.vs ⋆ R) m_hl) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_analyze_reason"
        (.var hp, .var rsn, .var (p_bv >>> 1#32), ()) fun ok2 => .jnz (.var ok2.1)
          (dedRsnAfterExpr hp p_bv rsn (st.resolved + 1#64) hb.res_sz Js) (dedReset hp 0#64))
      m_hl := by
  let hs := st.hinv
  let hl := (st.h.set_tmp_cnt (st.h.tmp_cnt - 1#64)).set_ant_sz 0#64
  have hp_nat : (st.vs.trail[idx'.toNat]?.getD 0#32).toNat = p_bv.toNat :=
    congrArg BitVec.toNat hp_bv.symm
  have hpv_lt_cv : (p_bv >>> 1#32).toNat < st.h.cur_vars.toNat := by
    have hlt := hs.hw.trail_lits_lt idx'.toNat hidx'_te; rw [hp_nat] at hlt
    rw [bv32_lshr1_toNat]; omega
  have hcv_le := hs.len.cur_vars_le
  have hrsn_eq : st.vs.reason[p_bv.toNat / 2]?.getD 0xFFFFFFFF#32 = rsn := by
    rw [← bv32_lshr1_toNat]; exact hrsn_bv.symm
  have hidx_cut := hs.cmcut idx'.toNat (by omega) (by rw [hp_nat]; exact hm_p)
    (by rw [hp_nat]; exact hl_p)
  have hmv_lt := hs.len.max_vars_lt; unfold dimacsBound at hmv_lt
  have hok_l : AnalyzeRsnOk hl st.vs := ⟨hs.len.max_vars_lt, hs.len.arena_cap_lt,
    hs.len.cur_vars_le, hs.len.arena_len_le, hs.len.trail_end_le, hs.tl_cv,
    hs.len.min_clr_len_le, hs.len.arena_len_arr, hs.len.level_len, hs.len.frame_trail_len,
    hs.len.min_clr_len_arr, hs.len.mark_len, hs.len.tmp_lits_len, hs.len.work_stk1_len⟩
  have hw_l : DeduceCutCoreInvW F0 F_cur st.cut_cur hl st.vs :=
    deduceCutCoreInvW_with_hdr hs.hw rfl rfl rfl rfl rfl rfl rfl
  have htc_lt : hl.tmp_cnt.toNat + hl.cur_vars.toNat + 1 < 2 ^ 64 := by
    have hle_te : st.h.tmp_cnt.toNat ≤ st.h.trail_end.toNat := by
      rw [hs.tc_eq]; unfold dedCurTrailIdxs
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact st.hidx)
    have hte_le' := hs.len.trail_end_le
    have hl_tc_le : hl.tmp_cnt.toNat ≤ st.h.tmp_cnt.toNat := by
      have htp : 0 < st.h.tmp_cnt.toNat := htc_pos
      change (st.h.tmp_cnt - 1#64).toNat ≤ st.h.tmp_cnt.toNat; bv_omega
    have hl_cv_eq : hl.cur_vars.toNat = st.h.cur_vars.toNat := rfl; omega
  have href_l : rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 →
      rsn.toNat ∈ arenaClauseRefs hl st.vs.arena := fun hne hnb => by
    have hi := hs.hw.reason_inv_cut idx'.toNat hidx_cut (by rw [hp_nat, hrsn_eq]; exact hne)
    rw [hp_nat, hrsn_eq, ite_eq_right (fun h => h hnb)] at hi; exact hi.1
  have hstat_l : DedStaticEq h0 hl vs0 st.vs :=
    hs.stat.trans ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  refine wp_call_of_spec _ _ (ded_rsn_call_wp hRsn (rsn := rsn) (skip_var := p_bv >>> 1#32)
    hs.m6 hok_l hw_l hs.cov htc_lt href_l hstat_l.hdr.cfg hm_hl
    fun ok2 mrk2 tmp2 mclr2 ar2 ws2 tc2 tl2 mcl2 ant2 res2 ext2 m2 hm6_2 hext2 hok2 hw2 hcov2
      htl2_ge htl2_cv htc2_ge hrefs2 hcl2 hmp2 htp2 hnm2 hnt2 hnd2 hcnt2 hres2 hok2_lits hm2 => ?_)
  dsimp only [Arg.val] at hm2; dsimp only
  refine wp_jnz_bool ok2 rfl (fun hok2_t => ?_) (fun _ => ded_clear_ret0_wp hClr hQ hm6_2
    (hs.ext_rel.trans hext2) (ded_lengthsOk_analyzeRsn ({ hs.len with } : DeduceLengthsOk hl st.vs)
      hok2) hw2 hcov2 (dedStaticEq_of_anaRsn hstat_l (deduceHdrFrame_of_anaLitHdr _ _ _ _ _ _)
        hrefs2) hm2)
  let h2 := anaLitHdr hl mcl2 tc2 tl2 ant2 res2
  let vs2 : ArrVals :=
    { st.vs with mark := mrk2, tmp_lits := tmp2, min_clr := mclr2, arena := ar2, work_stk1 := ws2 }
  have hst_eq : st.idx.toNat = idx'.toNat + 1 := by omega
  obtain ⟨hidx'_cut_s, hpos_res, hs3, hrsn_ar, hall_mrk⟩ :=
    ded_loop_rsn_sem (h1 := st.h) (vs1 := st.vs) (by rwa [hst_eq] at hs) hidx'_te hp_nat
      hm_p hl_p hrsn_eq rfl rfl rfl hm6_2 hext2 hok2 hw2 hcov2 htl2_ge htl2_cv htc2_ge hrefs2
      hcl2 hmp2 htp2 hnm2 hnt2 hnd2 hcnt2 hres2
      (hok2_lits hok2_t).1 (hok2_lits hok2_t).2.1 (hok2_lits hok2_t).2.2
  have hall_mrk' : (rsn &&& pwBinFlag) = 0#32 → ∀ l ∈ arenaClauseLits vs2.arena rsn.toNat,
      l / 2 ≠ p_bv.toNat / 2 → 0 < (vs2.level[l / 2]?.getD 0#32).toNat →
      vs2.mark[l / 2]?.getD 0#8 ≠ 0#8 := fun hnb l hl_ => by
    have hne := (hok2_lits hok2_t).1
    have hmem_rsn : l ∈ rsnLits st.vs.arena rsn := by unfold rsnLits; rw [ite_eq_right hne,
      ite_eq_right (fun h => h hnb), ← (hcl2 rsn.toNat (href_l hne hnb)).2.2]; exact hl_
    exact hall_mrk l hmem_rsn
  have hres_bd_l : st.resolved.toNat + (idx'.toNat + 1) ≤ h2.trail_end.toNat := by
    have := st.hres_bd; rw [show h2.trail_end = st.h.trail_end from rfl]; omega
  have hinit_l : st.resolved = 0#64 →
      (h2.set_res_sz (h2.res_sz - 1#64)).confl_type = h0.confl_type ∧
      (h2.set_res_sz (h2.res_sz - 1#64)).confl_ref = h0.confl_ref ∧
      arenaClauseRefs (h2.set_res_sz (h2.res_sz - 1#64)) vs2.arena = arenaClauseRefs h0 vs0.arena ∧
      (h0.confl_type = 2#64 → arenaClauseGarb vs2.arena h0.confl_ref.toNat = false) :=
    fun hr0 => by
      obtain ⟨hc1, hc2, hc3, hc4⟩ := st.hct0 hr0
      refine ⟨hc1, hc2, ?_, fun hct2 => ?_⟩
      · change arenaClauseRefs h2 vs2.arena = _; rw [hrefs2]
        change arenaClauseRefs st.h st.vs.arena = _; exact hc3
      · have hmem0 : h0.confl_ref.toNat ∈ arenaClauseRefs h0 vs0.arena :=
          (hconfl0.1.resolve_left (fun h => by
            have h1 := h.1; rw [hct2] at h1; exact absurd h1 (by decide))).2.1
        have hmem_hl : h0.confl_ref.toNat ∈ arenaClauseRefs hl st.vs.arena := by
          change h0.confl_ref.toNat ∈ arenaClauseRefs st.h st.vs.arena
          rw [hc3]; exact hmem0
        change arenaClauseGarb ar2 h0.confl_ref.toNat = false
        rw [(hcl2 h0.confl_ref.toNat hmem_hl).2.1]
        exact hc4 hct2
  exact ded_rsn_after_wp hClr hLarge hBin hSub (h2 := h2) (p_bv := p_bv) (rsn := rsn)
    (resolved_old := st.resolved) (init_res_sz := hb.res_sz) hw0 hcur_pos hconfl0 hQ hJs
    st.cut_cur st.hcut_le hidx'_cut_s hidx'_te hpos_res hs3 hp_nat hrsn_eq
    hl_p hrsn_ar hall_mrk' hres_bd_l hinit_l hm2

private abbrev dedSeedBody (hp : Val i64) (Js : Cont [.bool]) : Expr Val Cont [i64] :=
  dedAddLoad i64 hp 528#64 fun ld => dedCmp64 .eq (.var ld) (.imm 1#64) fun p => .jnz (.var p)
    (.group (fun _ => Blocks.cons (fun (p : Tup Val [.bool]) => .jump Js (.var p.1, ()))
      Blocks.nil) fun J1 => dedAddLoad i64 hp 536#64 fun ld => dedTrunc32 ld fun p =>
        .call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_analyze_literal"
          (.var hp, .var p, .imm 0xFFFFFFFF#32, ()) fun p => .jnz (.var p.1)
          (dedAddLoad i64 hp 544#64 fun ld => dedTrunc32 ld fun p =>
            .call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_analyze_literal"
              (.var hp, .var p, .imm 0xFFFFFFFF#32, ()) fun p =>
              .jnz (.var p.1) (.jump J1.1 (.imm true, ())) (.jump J1.1 (.imm false, ())))
          (.jump J1.1 (.imm false, ())))
    (.group (fun _ => Blocks.cons (fun (p : Tup Val [.bool]) => .jump Js (.var p.1, ()))
      Blocks.nil) fun J2 => dedAddLoad i64 hp 176#64 fun ld => dedOp64 (.add i64) (.var ld)
        (.imm 3#64) fun p => dedAddLoad i64 hp 48#64 fun ld => dedCmp64 .ule (.var p) (.var ld)
        fun p => .jnz (.var p) (dedAddLoad i64 hp 176#64 fun ld => dedTrunc32 ld fun p =>
          .call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_analyze_reason"
            (.var hp, .var p, .imm 0xFFFFFFFF#32, ()) fun p => .jump J2.1 (.var p.1, ()))
          (.jump J2.1 (.imm false, ())))

private theorem ded_seed_wp {Γ : Env} (hLit : Γ.Has "kissat_analyze_literal" analyzeLiteralSpec)
    (hRsn : Γ.Has "kissat_analyze_reason" analyzeReasonSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 : FullHdr} {ext0} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m_init : Mem 64} {Jseed : Cont [.bool]}
    (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0) (hlp0 : SparseWatchLargePairs0 h0 vs0)
    (hcur_pos : 0 < h0.cur_level.toNat)
    (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0)
    (hm_init : (Eq (dedInitAna h0 |>.toBytes.At hp) ⋆ DedHdrTail hp h0 ext0 vs0 R) m_init)
    (hJseed : ∀ (xs : Tup Val [.bool]) (m' : Mem 64),
      DedSeedPost F0 F_cur cut hp h0 ext0 vs0 R xs.1 m' → Jseed xs m') :
    wp Γ Q X (dedSeedBody hp Jseed) m_init := by
  let ha := dedInitAna h0
  have h1_cv : 1 ≤ h0.cur_vars.toNat := by
    have := hw0.core.cur_level_le; have := hw0.lengths.trail_end_le; omega
  have h1_mv := Nat.le_trans h1_cv hw0.lengths.cur_vars_le
  have hlena : DeduceLengthsOk ha vs0 :=
    { hw0.lengths with tmp_len_le := h1_mv, min_clr_len_le := Nat.zero_le _ }
  have hwa : DeduceCutCoreInvW F0 F_cur cut ha vs0 :=
    deduceCutCoreInvW_with_hdr hw0.core rfl rfl rfl rfl rfl rfl rfl
  have hcov_a : AnaMarksCov ha vs0.mark vs0.work_stk1 := by
    simp only [AnaMarksCov, ha, anaLitHdr, FullHdr.set_res_sz, FullHdr.set_ant_sz,
      FullHdr.set_tmp_len, FullHdr.set_tmp_cnt, FullHdr.set_min_clr_len]
    refine ⟨Nat.zero_le _, by simp, fun k hk => absurd hk (Nat.not_lt_zero k),
      fun v hv hnz => absurd (hw0.mrk_zero v hv) hnz⟩
  have hstat_a : DedStaticEq h0 ha vs0 vs0 :=
    ⟨deduceHdrFrame_of_anaLitHdr _ _ _ _ _ _, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  have hconfl_a : DeduceConflictOkCut F_cur cut ha vs0 := hconfl0
  have htc_a_eq : ha.tmp_cnt.toNat = (dedCurTrailIdxs ha vs0 ha.trail_end.toNat).length := by
    have hnil := dedCurTrailIdxs_nil_of_clear (Nat.le_refl _) hlena.cur_vars_le
      hwa.trail_lits_lt hw0.mrk_zero
    change (0#64 : BitVec 64).toNat = _; rw [hnil]; rfl
  have hlow_a : DedLowerInv ha vs0 := ⟨fun j _ hj2 => by change j < 1 at hj2; omega,
    fun _ j2 _ _ hj2 => by change j2 < 1 at hj2; omega⟩
  have hmcov_a : DedMarksCov ha vs0 := fun v hv hnz =>
    absurd (hw0.mrk_zero v (Nat.lt_of_lt_of_le hv hw0.lengths.cur_vars_le)) hnz
  have hcm_a : DedCurMarksBelow ha vs0 ha.trail_end.toNat cut := fun j hj hnz _ => by
    have hv := hwa.trail_lits_lt j hj; rw [show ha.cur_vars = h0.cur_vars from rfl] at hv
    exact absurd (hw0.mrk_zero _ (Nat.lt_of_lt_of_le (by omega) hw0.lengths.cur_vars_le)) hnz
  have hmaxv_a := hlena.max_vars_lt; unfold dimacsBound at hmaxv_a
  have htc_a_rsn : ha.tmp_cnt.toNat + ha.cur_vars.toNat + 1 < 2 ^ 64 := by
    have := hlena.cur_vars_le; change 0 + _ + 1 < _; omega
  have hcl_lt32 : ha.cur_level.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans
    hw0.core.cur_level_le (Nat.le_trans hw0.lengths.trail_end_le hw0.lengths.cur_vars_le))
    (Nat.lt_trans hmaxv_a (by decide))
  have hana_a : AnaLitOk ha vs0 :=
    ⟨hlena.toResetAna, h1_cv, hcl_lt32, hlena.level_len, hlena.tmp_lits_len⟩
  have hm_a : (DedFocusMem hp h0 ha ext0 vs0 ⋆ R) m_init := dedFocus_of_hdr hm_init
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hct0 : h0.confl_type = 1#64 := by assumption
        refine wp_join_group (fun (p : Tup Val [.bool]) =>
            DedSeedPost F0 F_cur cut hp h0 ext0 vs0 R p.1)
          (fun _ (b, ()) m1 h => hJseed (b, ()) m1 h) (fun J1 hJ1 => by
            sym =>
              fsteps_nogrp
              ftactic =>
                dsimp only; exact ded_seed_bin_wp hLit hw0.m6 hlena hwa hlp0 hcov_a hstat_a hconfl_a
                  htc_a_eq hlow_a hmcov_a hcm_a hana_a hct0 hm_a hJ1)
    · ftactic =>
        have hnbin0 : h0.confl_type ≠ 1#64 := by assumption
        have hnbin : ha.confl_type ≠ 1#64 := hnbin0
        obtain ⟨_, hbd, _, _, _, href32, _⟩ := ded_seed_rsn_pre hlena hwa hconfl_a hnbin
        refine wp_join_group (fun (p : Tup Val [.bool]) =>
            DedSeedPost F0 F_cur cut hp h0 ext0 vs0 R p.1)
          (fun _ (b, ()) m1 h => hJseed (b, ()) m1 h) (fun J2 hJ2 => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hok_a : AnalyzeRsnOk ha vs0 := ⟨hmaxv_a, hlena.arena_cap_lt,
                    hlena.cur_vars_le, hlena.arena_len_le, hlena.trail_end_le, h1_cv,
                    hlena.min_clr_len_le, hlena.arena_len_arr, hlena.level_len,
                    hlena.frame_trail_len, hlena.min_clr_len_arr, hlena.mark_len,
                    hlena.tmp_lits_len, hlena.work_stk1_len⟩
                  dsimp only
                  refine wp_call_of_spec _ _ (ded_rsn_call_wp hRsn (rsn := h0.confl_ref.setWidth 32)
                    (skip_var := 0xFFFFFFFF#32) hw0.m6 hok_a hwa hcov_a htc_a_rsn
                    (fun _ _ => href32) hstat_a.hdr.cfg hm_a
                    fun ok2 mrk2 tmp2 mclr2 ar2 ws2 tc2 tl2 mcl2 ant2 res2 ext2 m2 hm6_2 hext2 hok2
                      hw2 hcov2 htl2_ge htl2_cv _ hrefs2 hcl2 hmp2 htp2 hnm2 hnt2 hnd2 hcnt2 hres2
                      hok2_lits hm2 => ?_)
                  let hb2 := anaLitHdr ha mcl2 tc2 tl2 ant2 res2
                  let vsb2 := { vs0 with mark := mrk2, tmp_lits := tmp2, min_clr := mclr2,
                                         arena := ar2, work_stk1 := ws2 }
                  have hlen2 := ded_lengthsOk_analyzeRsn hlena hok2
                  have hstat2 : DedStaticEq h0 hb2 vs0 vsb2 := hstat_a.trans
                    ⟨deduceHdrFrame_of_anaLitHdr _ _ _ _ _ _, rfl, rfl, rfl, (fun a hna => by
                      cases a <;> first | rfl | exact absurd hna (by decide)), hrefs2⟩
                  exact hJ2 (ok2, ()) m2 ⟨hb2, ext2, vsb2, hm6_2, hext2, hlen2, hw2, hcov2, hstat2,
                    ⟨rfl, rfl, hrefs2, fun hct2 => by
                      have hc2 := hconfl0.1.resolve_left (fun h => by
                        have h1 := h.1; rw [hct2] at h1; exact absurd h1 (by decide))
                      change arenaClauseGarb ar2 h0.confl_ref.toNat = false
                      rw [(hcl2 h0.confl_ref.toNat hc2.2.1).2.1]
                      exact hc2.2.2.1⟩,
                    fun hokt => ded_seed_rsn_sem hw0.lengths hw0.core hlp0 hcur_pos
                      hw0.mrk_zero hconfl0 rfl rfl rfl hm6_2 hext2 hok2 hw2 hcov2 htl2_ge htl2_cv
                      hrefs2 hcl2 hmp2 htp2 hnm2 hnt2 hnd2 hcnt2 hres2
                      (hok2_lits hokt).2.2 hnbin, hm2⟩
              · ftactic =>
                  have hno : ¬ h0.confl_ref + 3#64 ≤ h0.arena_len := by assumption
                  have hcap := hw0.lengths.arena_cap_lt; unfold dimacsBound at hcap
                  have hare := hw0.lengths.arena_len_le
                  have hbd0 : h0.confl_ref.toNat + 3 ≤ h0.arena_len.toNat := hbd
                  have h1_cf : (h0.confl_ref + 3#64).toNat = h0.confl_ref.toNat + 3 := by bv_omega
                  exact absurd (BitVec.le_def.mpr (by rw [h1_cf]; exact hbd0)) hno)

private abbrev dedLpMrkExpr (hp tc_v res_v mrk_p lvl_p rsn_p : Val i64) (ld10 cl_v : Val i32)
    (init_res_sz p22 : Val i64) (v32 : Val i32) (B : Cont [i64, i64, i32, i64])
    (Js : Cont [i64, i32, i64]) : Expr Val Cont [i64] :=
  dedZext64 v32 fun p28 => dedOp64 (.add i64) (.var mrk_p) (.var p28) fun p29 =>
    .load (t := i8) (.var p29) fun ld11 =>
      .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 0#32, ()) } fun p30 =>
        .let_ { sig := [i8], code := .zext 8 32, args := (.var ld11, ()) } fun p31 =>
          .let_ { sig := [i8], code := .zext 8 32, args := (.var p30.1, ()) } fun p32 =>
            dedCmp32 .ne (.var p31.1) (.var p32.1) fun p33 =>
              .jnz (.var p33) (dedZext64 v32 fun p34 => dedArr32Load lvl_p p34 fun ld12 =>
                dedCmp32 .eq (.var ld12) (.var cl_v) fun p37 => .jnz (.var p37)
                  (dedOp64 (.sub i64) (.var tc_v) (.imm 1#64) fun p38 =>
                    dedAddStore i64 (.var p38) hp 184#64
                      (dedCmp64 .eq (.var p38) (.imm 0#64) fun p40 => .jnz (.var p40)
                        (.let_ { sig := [i32, i32], code := .xor i32,
                                 args := (.var ld10, .imm 1#32, ()) } fun px =>
                          .jump B (.var p38, .var p22, .var px.1, .var res_v, ()))
                        (dedZext64 v32 fun p41 => dedArr32Load rsn_p p41 fun ld13 =>
                          dedAddStore i64 (.imm 0#64) hp 1136#64
                            (dedOp64 (.add i64) (.var res_v) (.imm 1#64) fun p45 =>
                              .call (as := [i64, i32, i32]) (bs := [.bool])
                                "kissat_analyze_reason" (.var hp, .var ld13, .var v32, ())
                                fun p46 => .jnz (.var p46.1)
                                  (dedRsnAfterExpr hp ld10 ld13 p45 init_res_sz Js)
                                  (dedReset hp 0#64)))))
                  (.jump Js (.var tc_v, .imm 0xFFFFFFFF#32, .var res_v, ())))
                (.jump Js (.var tc_v, .imm 0xFFFFFFFF#32, .var res_v, ()))

private abbrev dedLpIterExpr (hp tc_v idx_v res_v cv_v trl_p mrk_p lvl_p rsn_p : Val i64)
    (cl_v : Val i32) (init_res_sz : Val i64)
    (B : Cont [i64, i64, i32, i64]) (L : Cont [i64, i64, i64]) : Expr Val Cont [i64] :=
  dedCmp64 .ugt (.var tc_v) (.imm 0#64) fun p => .jnz (.var p)
    (dedCmp64 .eq (.var idx_v) (.imm 0#64) fun p => .jnz (.var p) (dedReset hp 0#64)
      (dedOp64 (.sub i64) (.var idx_v) (.imm 1#64) fun p22 =>
        dedArr32Load trl_p p22 fun ld10 =>
          .let_ { sig := [i32, i32], code := .lshr i32, args := (.var ld10, .imm 1#32, ()) }
            fun p25 => dedZext64 p25.1 fun p26 => dedCmp64 .uge (.var p26) (.var cv_v) fun p27 =>
              .jnz (.var p27) (dedReset hp 0#64)
                (.group (fun _ => Blocks.cons (fun (p28 : Tup Val [i64, i32, i64]) =>
                  .jump L (.var p28.1, .var p22, .var p28.2.2.1, ())) Blocks.nil) fun Js =>
                  dedLpMrkExpr hp tc_v res_v mrk_p lvl_p rsn_p ld10 cl_v init_res_sz p22
                    p25.1 B Js.1)))
    (.jump B (.var tc_v, .var idx_v, .imm 0xFFFFFFFF#32, .var res_v, ()))

private theorem ded_lp_mrk_ne {mrk : List (BitVec 8)} {p_bv : BitVec 32}
    (hlt : (p_bv >>> 1#32).toNat < mrk.length)
    (hm : ¬ BitVec.setWidth 32 mrk[(p_bv >>> 1#32).toNat] = 0#32) :
    mrk[p_bv.toNat / 2]?.getD 0#8 ≠ 0#8 := fun h0 => by
  have hm' : ¬ BitVec.setWidth 32 (mrk[(p_bv >>> 1#32).toNat]?.getD 0#8) = 0#32 := by
    rwa [List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [bv32_lshr1_toNat] at hm'; exact hm' (by rw [h0]; rfl)

private theorem ded_lp_lvl_eq {lvl : List (BitVec 32)} {p_bv : BitVec 32} {cl cb : BitVec 64}
    (hlt : (p_bv >>> 1#32).toNat < lvl.length) (hcl_lt32 : cl.toNat < 2 ^ 32) (hcl_eq : cb = cl)
    (hl : lvl[(p_bv >>> 1#32).toNat] = BitVec.setWidth 32 cb) :
    (lvl[p_bv.toNat / 2]?.getD 0#32).toNat = cl.toNat := by
  have hl_eq : lvl[p_bv.toNat / 2]?.getD 0#32 = BitVec.setWidth 32 cb := by
    rw [← bv32_lshr1_toNat, List.getElem?_eq_getElem hlt, Option.getD_some]; exact hl
  rw [hl_eq, hcl_eq, bv64_setWidth32_toNat hcl_lt32]

private theorem ded_lp_iter_wp {Γ : Env} (hRsn : Γ.Has "kissat_analyze_reason" analyzeReasonSpec)
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 hb : FullHdr} {ext0} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m' : Mem 64} (B : Cont [i64, i64, i32, i64])
    (L : Cont [i64, i64, i64]) (st : DedLpState F0 F_cur cut hp h0 hb ext0 vs0)
    (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0) (hcur_pos : 0 < h0.cur_level.toNat)
    (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0) (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (htrl_ptr : hb.trail = h0.trail) (hmrk_ptr : hb.mark = h0.mark)
    (hlvl_ptr : hb.level = h0.level) (hrsn_ptr : hb.reason = h0.reason)
    (hcv_b : hb.cur_vars = h0.cur_vars) (hcl_b : hb.cur_level = h0.cur_level)
    (hB : ∀ (bst : DedBrkState F0 F_cur hp h0 ext0 vs0) (m'' : Mem 64),
      (DedFocusMem hp h0 bst.h bst.ext bst.vs ⋆ R) m'' →
      B (bst.h.tmp_cnt, bst.idx, bst.uip, bst.resolved, ()) m'')
    (hL : ∀ (st' : DedLpState F0 F_cur cut hp h0 hb ext0 vs0) (m'' : Mem 64),
      st'.idx.toNat < st.idx.toNat → (DedFocusMem hp h0 st'.h st'.ext st'.vs ⋆ R) m'' →
      L (st'.h.tmp_cnt, st'.idx, st'.resolved, ()) m'')
    (hm_st : (DedFocusMem hp h0 st.h st.ext st.vs ⋆ R) m') :
    wp Γ Q X (dedLpIterExpr hp st.h.tmp_cnt st.idx st.resolved hb.cur_vars hb.trail
      hb.mark hb.level hb.reason (BitVec.setWidth 32 hb.cur_level) hb.res_sz B L) m' := by
  have hs := st.hinv
  have hcv_eq : hb.cur_vars = st.h.cur_vars :=
    hcv_b.trans (congrArg DeduceStaticHdr.cur_vars hs.stat.hdr.static).symm
  have hcl_eq : hb.cur_level = st.h.cur_level :=
    hcl_b.trans (congrArg DeduceStaticHdr.cur_level hs.stat.hdr.static).symm
  have hm_lp := dedFocus_to_lparr hm_st
  rw [← htrl_ptr, ← hmrk_ptr, ← hlvl_ptr, ← hrsn_ptr] at hm_lp
  have hidx_max : st.idx.toNat ≤ st.vs.trail.length := by
    rw [hs.len.trail_len]; exact Nat.le_trans st.hidx (Nat.le_trans hs.len.trail_end_le
      hs.len.cur_vars_le)
  have hmv_lt := hs.len.max_vars_lt; unfold dimacsBound at hmv_lt; have htrl_len := hs.len.trail_len
  sym =>
    fsteps_nogrp
    · ftactic => exact ded_clear_ret0_wp hClr hQ hs.m6 hs.ext_rel hs.len hs.hw hs.cov hs.stat hm_st
    · ftactic => exact ded_clear_ret0_wp hClr hQ hs.m6 hs.ext_rel hs.len hs.hw hs.cov hs.stat hm_st
    · ftactic =>
        have htc_pos : 0#64 < st.h.tmp_cnt := by assumption
        have hidx_nz : st.idx ≠ 0#64 := by assumption
        have hidx_pos : 0 < st.idx.toNat :=
          Nat.pos_of_ne_zero (fun h => hidx_nz (BitVec.eq_of_toNat_eq h))
        let idx' := st.idx - 1#64
        have hidx'_toNat : idx'.toNat = st.idx.toNat - 1 := by
          change (st.idx - 1#64).toNat = _; bv_omega
        have hidx'_lt : idx'.toNat < st.idx.toNat := by omega
        have hidx'_te : idx'.toNat < st.h.trail_end.toNat := Nat.lt_of_lt_of_le hidx'_lt st.hidx
        have hcv_le := hs.len.cur_vars_le
        let p_bv := st.vs.trail[st.idx.toNat - 1]
        have hp_bv : p_bv = st.vs.trail[idx'.toNat]?.getD 0#32 := by
          rw [hidx'_toNat, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hp_nat : (st.vs.trail[idx'.toNat]?.getD 0#32).toNat = p_bv.toNat :=
          congrArg BitVec.toNat hp_bv.symm
        have hpv_lt_cv : (p_bv >>> 1#32).toNat < st.h.cur_vars.toNat := by
          have hlt := hs.hw.trail_lits_lt idx'.toNat hidx'_te; rw [hp_nat] at hlt
          rw [bv32_lshr1_toNat]; omega
        have hmrk_lt : (p_bv >>> 1#32).toNat < st.vs.mark.length := by
          rw [hs.len.mark_len]; exact Nat.lt_of_lt_of_le hpv_lt_cv hcv_le
        have hlvl_lt : (p_bv >>> 1#32).toNat < st.vs.level.length := by
          rw [hs.len.level_len]; exact Nat.lt_of_lt_of_le hpv_lt_cv hcv_le
        have hcl_lt32 : st.h.cur_level.toNat < 2 ^ 32 := by
          have := hs.hw.cur_level_le; have := hs.len.trail_end_le; omega
        have hpv_lt_mrk : (BitVec.setWidth 64 (p_bv >>> 1#32)).toNat < st.vs.mark.length := by
          rw [bv32_setWidth64_toNat]; exact hmrk_lt
        have hpv_lt_lvl : (BitVec.setWidth 64 (p_bv >>> 1#32)).toNat < st.vs.level.length := by
          rw [bv32_setWidth64_toNat]; exact hlvl_lt
        have hpv_lt_rsn : (BitVec.setWidth 64 (p_bv >>> 1#32)).toNat < st.vs.reason.length := by
          rw [bv32_setWidth64_toNat, hs.len.reason_len]; exact Nat.lt_of_lt_of_le hpv_lt_cv hcv_le
        apply wp_join_group (fun (xs : Tup Val [i64, i32, i64]) m'' =>
          ∃ st' : DedLpState F0 F_cur cut hp h0 hb ext0 vs0,
            st'.idx = idx' ∧ st'.h.tmp_cnt = xs.1 ∧ st'.resolved = xs.2.2.1 ∧
            (DedFocusMem hp h0 st'.h st'.ext st'.vs ⋆ R) m'')
        · intro Js xs m'' ⟨st', hix, htc, hrs, hm''⟩
          rw [Blocks.get_here]; dsimp only [wp, vals]; change L (xs.1, idx', xs.2.2.1, ()) m''
          rw [← hix, ← htc, ← hrs]; exact hL st' m'' (by rw [hix]; exact hidx'_lt) hm''
        · intro Js hJs
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i m_tc hm_tc
                have htc0 : st.h.tmp_cnt - 1#64 = 0#64 := by assumption
                have hm_brk : (DedFocusMem hp h0 (st.h.set_tmp_cnt (st.h.tmp_cnt - 1#64))
                    st.ext st.vs ⋆ R) m_tc := by
                  rw [htrl_ptr, hmrk_ptr, hlvl_ptr, hrsn_ptr] at hm_tc
                  exact dedFocus_of_lparr (by simp only [sep_assoc]; exact hm_tc)
                exact hB (ded_uip_brk_state st idx' p_bv hidx_pos hidx'_toNat hidx'_te hp_nat
                  (ded_lp_mrk_ne hmrk_lt (by assumption))
                  (ded_lp_lvl_eq hlvl_lt hcl_lt32 hcl_eq (by assumption)) htc0) m_tc hm_brk
            · ftactic =>
                rename_i m_hl hm_hl
                have hm_hl' :
                    (DedFocusMem hp h0 ((st.h.set_tmp_cnt (st.h.tmp_cnt - 1#64)).set_ant_sz 0#64)
                      st.ext st.vs ⋆ R) m_hl := by
                  rw [htrl_ptr, hmrk_ptr, hlvl_ptr, hrsn_ptr] at hm_hl
                  exact dedFocus_of_lparr (by simp only [sep_assoc]; exact hm_hl)
                have hrsn_bv : st.vs.reason[(p_bv >>> 1#32).toNat] =
                    st.vs.reason[(p_bv >>> 1#32).toNat]?.getD 0xFFFFFFFF#32 := by
                  rw [List.getElem?_eq_getElem (by
                    rw [hs.len.reason_len]; exact Nat.lt_of_lt_of_le hpv_lt_cv hcv_le),
                    Option.getD_some]
                exact ded_lp_rsn_wp hRsn hClr hLarge hBin hSub st idx' (p_bv := p_bv)
                  (rsn := st.vs.reason[(p_bv >>> 1#32).toNat]) hw0 hcur_pos hconfl0 hQ hJs
                  hidx_pos htc_pos hidx'_toNat hidx'_te hp_bv hrsn_bv
                  (ded_lp_mrk_ne hmrk_lt (by assumption))
                  (ded_lp_lvl_eq hlvl_lt hcl_lt32 hcl_eq (by assumption)) hm_hl'
            · ftactic =>
                have hne : st.vs.level[(p_bv >>> 1#32).toNat] ≠
                    BitVec.setWidth 32 hb.cur_level := by assumption
                have hnot : ¬ (st.vs.mark[(st.vs.trail[idx'.toNat]?.getD 0#32).toNat / 2]?.getD
                    0#8 ≠ 0#8 ∧ (st.vs.level[(st.vs.trail[idx'.toNat]?.getD 0#32).toNat / 2]?.getD
                      0#32).toNat = st.h.cur_level.toNat) := fun ⟨_, hlv⟩ => by
                  rw [hp_nat, ← bv32_lshr1_toNat, List.getElem?_eq_getElem hlvl_lt,
                    Option.getD_some] at hlv
                  exact hne (BitVec.eq_of_toNat_eq (by
                    rw [hlv, hcl_eq, bv64_setWidth32_toNat hcl_lt32]))
                exact ⟨ded_lp_skip_state st idx' hidx_pos hidx'_toNat hidx'_te hnot, rfl, rfl, rfl,
                  hm_st⟩
            · ftactic =>
                have hm0 : BitVec.setWidth 32 st.vs.mark[(p_bv >>> 1#32).toNat] = 0#32 := by
                  assumption
                have hnot : ¬ (st.vs.mark[(st.vs.trail[idx'.toNat]?.getD 0#32).toNat / 2]?.getD
                    0#8 ≠ 0#8 ∧ (st.vs.level[(st.vs.trail[idx'.toNat]?.getD 0#32).toNat / 2]?.getD
                      0#32).toNat = st.h.cur_level.toNat) := fun ⟨hmz, _⟩ => by
                  rw [hp_nat, ← bv32_lshr1_toNat, List.getElem?_eq_getElem hmrk_lt,
                    Option.getD_some] at hmz
                  have h_ := congrArg BitVec.toNat hm0
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                    (by decide))] at h_
                  exact hmz (BitVec.eq_of_toNat_eq h_)
                exact ⟨ded_lp_skip_state st idx' hidx_pos hidx'_toNat hidx'_te hnot,
                  rfl, rfl, rfl, hm_st⟩
    · ftactic => exact hB (dedBrkState_of_lp st) m' hm_st

private abbrev dedWhileExpr (hp tc_0 te_0 cv_v trl_p mrk_p lvl_p rsn_p tmp_lits_p : Val i64)
    (cl_v : Val i32) (init_res_sz : Val i64) : Expr Val Cont [i64] :=
  .group (fun _ => Blocks.cons (fun (p_19 : Tup Val [i64, i64, i32, i64]) =>
    dedHafterExpr hp tmp_lits_p p_19.2.2.1) Blocks.nil) fun Js =>
    .group (fun L => Blocks.cons (fun (p_19 : Tup Val [i64, i64, i64]) =>
      dedLpIterExpr hp p_19.1 p_19.2.1 p_19.2.2.1 cv_v trl_p mrk_p lvl_p rsn_p
        cl_v init_res_sz Js.1 L.1) Blocks.nil) fun L =>
      .jump L.1 (.var tc_0, .var te_0, .imm 0#64, ())

private theorem ded_while_wp {Γ : Env} (hRsn : Γ.Has "kissat_analyze_reason" analyzeReasonSpec)
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 hb : FullHdr} {ext0 extb} {vs0 vsb : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m1 : Mem 64}
    (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0) (hcur_pos : 0 < h0.cur_level.toNat)
    (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0) (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hstat_b : DedStaticEq h0 hb vs0 vsb) (hb_confl : hb.confl_type = h0.confl_type ∧
      hb.confl_ref = h0.confl_ref ∧ arenaClauseRefs hb vsb.arena = arenaClauseRefs h0 vs0.arena ∧
      (h0.confl_type = 2#64 → arenaClauseGarb vsb.arena h0.confl_ref.toNat = false))
    (hst_b : DedStateInv F0 F_cur cut hb.trail_end.toNat hp h0 hb ext0 extb vs0 vsb)
    (hm_b : (DedFocusMem hp h0 hb extb vsb ⋆ R) m1) :
    wp Γ Q X (dedWhileExpr hp hb.tmp_cnt hb.trail_end hb.cur_vars hb.trail hb.mark
      hb.level hb.reason hb.tmp_lits (BitVec.setWidth 32 hb.cur_level) hb.res_sz) m1 := by
  apply wp_while_break_state
    (fun (bst : DedBrkState F0 F_cur hp h0 ext0 vs0) =>
      (bst.h.tmp_cnt, bst.idx, bst.uip, bst.resolved, ()))
    (fun bst m' => (DedFocusMem hp h0 bst.h bst.ext bst.vs ⋆ R) m')
    (fun (st : DedLpState F0 F_cur cut hp h0 hb ext0 vs0) =>
      (st.h.tmp_cnt, st.idx, st.resolved, ()))
    (fun st => st.idx.toNat) (fun st m' => (DedFocusMem hp h0 st.h st.ext st.vs ⋆ R) m')
  · intro _ bst m' hm_bst; rw [Blocks.get_here]; dsimp only
    exact ded_hafter_wp hClr hQ (congrArg FullHdrCfg.tmp_lits hstat_b.hdr.cfg) bst hm_bst
  · intro B L st m' hB hL hm_st; rw [Blocks.get_here]; dsimp only
    exact ded_lp_iter_wp hRsn hClr hLarge hBin hSub B L st hw0 hcur_pos hconfl0 hQ
      (congrArg FullHdrCfg.trail hstat_b.hdr.cfg) (congrArg FullHdrCfg.mark hstat_b.hdr.cfg)
      (congrArg FullHdrCfg.level hstat_b.hdr.cfg) (congrArg FullHdrCfg.reason hstat_b.hdr.cfg)
      (congrArg DeduceStaticHdr.cur_vars hstat_b.hdr.static)
      (congrArg DeduceStaticHdr.cur_level hstat_b.hdr.static) hB hL hm_st
  · intro _ L _ hL
    let st0 : DedLpState F0 F_cur cut hp h0 hb ext0 vs0 := ⟨cut, hb, extb, vsb, hb.trail_end, 0#64,
      Nat.le_refl _, hst_b, Nat.le_refl _, by simp, fun _ => rfl, fun _ => hb_confl⟩
    dsimp only; exact hL st0 m1 hm_b

private abbrev dedPostSeedExpr (hp : Val i64) (seed_ok : Val .bool) : Expr Val Cont [i64] :=
  dedAddLoad i64 hp 1144#64 fun ld => dedAddLoad i64 hp 184#64 fun ld1 =>
    .group (fun _ => Blocks.cons (fun (_ : Tup Val []) => dedEarlyExitExpr hp seed_ok) Blocks.nil)
      fun Js => .jnz (.var seed_ok)
        (dedCmp64 .eq (.var ld1) (.imm 0#64) fun p9 => .jnz (.var p9) (.jump Js.1 PUnit.unit)
          (dedAddLoad i64 hp 72#64 fun ld2 => dedAddLoad i64 hp 80#64 fun ld3 =>
            dedAddLoad i64 hp 88#64 fun ld4 => dedAddLoad i64 hp 96#64 fun ld5 =>
              dedAddLoad i64 hp 136#64 fun ld6 => dedAddLoad i64 hp 776#64 fun ld7 =>
                dedAddLoad i64 hp 160#64 fun ld8 => dedTrunc32 ld8 fun p17 =>
                  dedAddLoad i64 hp 144#64 fun ld9 =>
                    dedWhileExpr hp ld1 ld9 ld7 ld5 ld2 ld3 ld4 ld6 p17 ld))
        (.jump Js.1 PUnit.unit)

private theorem ded_post_seed_wp {Γ : Env} (hRsn : Γ.Has "kissat_analyze_reason" analyzeReasonSpec)
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 : FullHdr} {ext0} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m1 : Mem 64} (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0)
    (hcur_pos : 0 < h0.cur_level.toNat) (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0)
    (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q) (seed_ok : Bool)
    (hs1 : DedSeedPost F0 F_cur cut hp h0 ext0 vs0 R seed_ok m1) :
    wp Γ Q X (dedPostSeedExpr hp seed_ok) m1 := by
  obtain ⟨hb, extb, vsb, hm6_b, hext_b, hlen_b, hw_b, hcov_b, hstat_b, hb_confl, hst_b, hm_b⟩ := hs1
  have hm_b_hdr := dedFocus_to_hdr hm_b
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_join0 (fun m' =>
          (seed_ok = false ∨ hb.tmp_cnt = 0#64) ∧ (DedFocusMem hp h0 hb extb vsb ⋆ R) m')
      · intro _ _ ⟨hdisj, hm_b'⟩; rw [Blocks.get_here]
        exact ded_early_exit_wp hClr hQ hm6_b hext_b hlen_b hw_b hcov_b hstat_b seed_ok hst_b
          hdisj hm_b'
      · intro _ _
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨Or.inr (by assumption), hm_b⟩
          · ftactic =>
              have hs_t : seed_ok = true := by assumption
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact ded_while_wp hRsn hClr hLarge hBin hSub hw0 hcur_pos hconfl0 hQ hstat_b
                    hb_confl (hst_b hs_t) hm_b
          · ftactic => exact ⟨Or.inl (by cases hsb : seed_ok <;> simp_all), hm_b⟩

public theorem kissat_deduce_first_uip_clause_wp (Γ : Env)
    (hLit : Γ.Has "kissat_analyze_literal" analyzeLiteralSpec)
    (hRsn : Γ.Has "kissat_analyze_reason" analyzeReasonSpec)
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec) :
    ∀ a m Q X,
      deduceFirstUipSpec a m Q X → Func.wp Γ kissat_deduce_first_uip_clause_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h0, ext0, vs0, R, hw0, hlp0, hcur_pos, hconfl0, hm0, hQ⟩
  rw [← dedFocusMem_eq_deduceMem (FullHdr.CfgEq.refl h0)] at hm0
  have hm0_hdr := dedFocus_to_hdr hm0; unfold kissat_deduce_first_uip_clause_body Func.wp
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_init hm_init
      refine wp_join_group (fun (p : Tup Val [.bool]) =>
          DedSeedPost F0 F_cur cut hp h0 ext0 vs0 R p.1)
        (fun _ (seed_ok, ()) m1 hs1 => by
          rw [Blocks.get_here]
          exact ded_post_seed_wp hRsn hClr hLarge hBin hSub hw0 hcur_pos hconfl0 hQ seed_ok hs1)
        (fun Jseed hJseed => by
          have ha_eq : (((((h0.set_tmp_cnt 0#64).set_tmp_len 1#64).set_min_clr_len 0#64).set_ant_sz
              0#64).set_res_sz 0#64) = dedInitAna h0 := rfl
          rw [ha_eq] at hm_init
          exact ded_seed_wp hLit hRsn hw0 hlp0 hcur_pos hconfl0 hm_init hJseed)

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
