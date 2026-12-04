/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.CheckClauseHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_check_clause
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_forward_check_clause`
(`Proofs.Forward.kissat_forward_check_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Post-Filter Sub-Proof (`cc_post_filter_wp`) -/

private theorem set_ag_fsc_self (h : FullHdr) (ag : BitVec 64) :
    (h.set_arena_garbage ag).set_fwd_sub_cnt h.fwd_sub_cnt = h.set_arena_garbage ag := by
  cases h; rfl

private def mergeDenseUnit (vs_old vs_new : ArrVals) : ArrVals :=
  { vs_old with
    values := vs_new.values, flags := vs_new.flags, level := vs_new.level,
    reason := vs_new.reason, trail := vs_new.trail, trail_pos := vs_new.trail_pos,
    watch_vec := vs_new.watch_vec, arena := vs_new.arena, watch_stk := vs_new.watch_stk,
    phases := vs_new.phases, frame_trail := vs_new.frame_trail,
    phases_target := vs_new.phases_target, phases_best := vs_new.phases_best,
    heap := vs_new.heap, pos := vs_new.pos, q_stamp := vs_new.q_stamp, score := vs_new.score }

private theorem cc_flush_merge_ok {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h h' : FullHdr} {refs0 : List Nat} {vs vs' : ArrVals}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hok : CcStateOk F0 F_cur h0 refs0 h vs) (hpfr : DensePropFrame h h' vs vs')
    (hb' : DenseHdrBounds h') (hlen' : ArrLensOk h' denseUnitArrs vs')
    (hw' : CoreWitnessInv F0 F_cur h' vs') (hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hl0' : h'.cur_level = 0#64)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ F hp h' ⋆
      (ArrSet h (checkClauseArrs.filter (· ∉ denseUnitArrs)) vs ⋆ R)) m') :
    CcStateOk F0 F_cur h0 refs0 h' (mergeDenseUnit vs vs') ∧
    CcMem F hp h' (mergeDenseUnit vs vs') R m' := by
  let vsm := mergeDenseUnit vs vs'
  have hout : ∀ a, a ∉ denseUnitArrs → vsm a = vs a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hin : ∀ a ∈ denseUnitArrs, vsm a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hlenm : ArrLensOk h' denseUnitArrs vsm := fun a ha => by rw [hin a ha]; exact hlen' a ha
  have hwm : CoreWitnessInv F0 F_cur h' vsm :=
    coreWitnessInv_congr (h' := h') (vs' := vsm) hw' rfl rfl rfl rfl rfl rfl
      hw'.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hpfr' : DensePropFrame h h' vs vsm :=
    ⟨hpfr.hdr, hpfr.arena_len, hpfr.wlen, hpfr.fuel, hpfr.dense_mode,
     hpfr.watch_vec, hpfr.watch_stk, hpfr.arena_refs⟩
  have hokm := cc_flush_post hok hpfr' hb' hlenm hwm hnd' hl0' hout
  have hArr : ArrSet h' denseUnitArrs vsm = ArrSet h' denseUnitArrs vs' := ArrSet.congr_vals hin
  exact ⟨hokm, cc_uncarve_sub denseUnitArrs_subset_checkClauseArrs denseUnitArrs_nodup_cc
    hpfr.hdr.cfg hout (hArr ▸ hm')⟩

private abbrev ccPostFilterNsz2Ast (hp arPtr tmpPtr : BitVec 64) (cref hdr sz : Val i32) :
    Expr Val Cont [Ty.bool] :=
  ccQSx (Arg.imm 0) fun p => ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
  ccQA64 (Arg.var tmpPtr) (Arg.var p.1) fun p => Expr.load i32 (Arg.var p.1) fun ld =>
  ccQSx (Arg.imm 1) fun p => ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
  ccQA64 (Arg.var tmpPtr) (Arg.var p.1) fun p => Expr.load i32 (Arg.var p.1) fun ld1 =>
  Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
    (Arg.var hp, Arg.var ld, Arg.var ld1, ()) fun p =>
  ccQC64 .eq (Arg.var p.1) (Arg.imm 20) fun p1 =>
  Expr.jnz (Arg.var p1.1) (Expr.ret (Arg.imm false, ()))
    (ccQC64 .eq (Arg.var p.1) (Arg.imm 2) fun p =>
    Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm true, ()))
      (ccQZ32 (Arg.var cref) fun p => ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
      ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
      ccQO32 (Arg.var hdr) (Arg.imm 524288) fun p2 =>
      ccQO32 (Arg.var p2.1) (Arg.imm 16777216) fun p3 =>
      Expr.store (Arg.var p3.1) (Arg.var p.1)
        (ccQZ32 (Arg.var cref) fun p => ccQA64 (Arg.var p.1) (Arg.imm 3) fun p =>
        ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
        ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
        Expr.store (Arg.var ld) (Arg.var p.1)
          (ccQZ32 (Arg.var cref) fun p => ccQA64 (Arg.var p.1) (Arg.imm 4) fun p =>
          ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
          ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
          Expr.store (Arg.var ld1) (Arg.var p.1)
            (ccQA64 (Arg.var hp) (Arg.imm 472) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
            ccQA64 (Arg.var ld) (Arg.imm 3) fun p => ccQZ32 (Arg.var sz) fun p4 =>
            ccQA64 (Arg.var p.1) (Arg.var p4.1) fun p =>
            ccQA64 (Arg.var hp) (Arg.imm 472) fun p5 =>
            Expr.store (Arg.var p.1) (Arg.var p5.1)
              (Expr.call (as := [i64]) (bs := [.bool]) "kissat_dense_flush_units"
                (Arg.var hp, ()) fun p => Expr.ret (Arg.var p.1, ())))))))

private abbrev ccPostFilterNsz3Ast (arPtr tmpPtr : BitVec 64) (cref hdr sz nsz : Val i32)
    (L : Cont [i32, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p =>
    ccQC32 .ult (Arg.var p.1) (Arg.var nsz) fun p1 => Expr.jnz (Arg.var p1.1)
      (ccQZ32 (Arg.var cref) fun p2 => ccQA64 (Arg.var p2.1) (Arg.imm 3) fun p3 =>
      ccQZ32 (Arg.var p.1) fun p4 => ccQA64 (Arg.var p3.1) (Arg.var p4.1) fun p5 =>
      ccQM64 (Arg.var p5.1) (Arg.imm 4) fun p6 =>
      ccQA64 (Arg.var arPtr) (Arg.var p6.1) fun p7 =>
      ccQZ32 (Arg.var p.1) fun p8 => ccQM64 (Arg.var p8.1) (Arg.imm 4) fun p9 =>
      ccQA64 (Arg.var tmpPtr) (Arg.var p9.1) fun p10 =>
      Expr.load i32 (Arg.var p10.1) fun ld =>
      Expr.store (Arg.var ld) (Arg.var p7.1)
        (ccQA32 (Arg.var p.1) (Arg.imm 1) fun p => Expr.jump Js.1 (Arg.var p.1, ())))
      (ccQZ32 (Arg.var cref) fun p => ccQA64 (Arg.var p.1) (Arg.imm 2) fun p =>
      ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
      ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
      Expr.store (Arg.var nsz) (Arg.var p.1)
        (ccQZ32 (Arg.var cref) fun p => ccQA64 (Arg.var p.1) (Arg.imm 1) fun p =>
        ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
        ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
        Expr.store (t := i32) (Arg.imm 2) (Arg.var p.1)
          (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
            ccQO32 (Arg.var p.1) (Arg.imm 16777216) fun p =>
            ccQZ32 (Arg.var cref) fun p2 => ccQM64 (Arg.var p2.1) (Arg.imm 4) fun p3 =>
            ccQA64 (Arg.var arPtr) (Arg.var p3.1) fun p4 =>
            Expr.store (Arg.var p.1) (Arg.var p4.1)
              (Expr.jump L (Arg.var p.1, Arg.var nsz, ()))) Blocks.nil) fun Jsh =>
          ccQN32 (Arg.var hdr) (Arg.imm 8388608) fun p =>
          ccQC32 .eq (Arg.var p.1) (Arg.imm 0) fun p => Expr.jnz (Arg.var p.1)
            (ccQZ32 (Arg.var cref) fun p => ccQA64 (Arg.var p.1) (Arg.imm 3) fun p =>
            ccQZ32 (Arg.var sz) fun p2 => ccQA64 (Arg.var p.1) (Arg.var p2.1) fun p =>
            ccQS64 (Arg.var p.1) (Arg.imm 1) fun p =>
            ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
            ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
            Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.1)
              (ccQO32 (Arg.var hdr) (Arg.imm 8388608) fun p =>
              ccQZ32 (Arg.var cref) fun p3 => ccQM64 (Arg.var p3.1) (Arg.imm 4) fun p4 =>
              ccQA64 (Arg.var arPtr) (Arg.var p4.1) fun p5 =>
              Expr.store (Arg.var p.1) (Arg.var p5.1) (Expr.jump Jsh.1 (Arg.var p.1, ()))))
            (Expr.jump Jsh.1 (Arg.var hdr, ())))))) Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.imm 0, ())

private abbrev ccPostFilterAst (hp arPtr tmpPtr : BitVec 64) (cref hdr sz nsz : Val i32)
    (L : Cont [i32, i32]) : Expr Val Cont [Ty.bool] :=
  ccQC32 .uge (Arg.var nsz) (Arg.var sz) fun p =>
  Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm true, ()))
    (ccQC32 .eq (Arg.var nsz) (Arg.imm 0) fun p =>
    Expr.jnz (Arg.var p.1)
      (ccQZ32 (Arg.var cref) fun p => ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
      ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
      ccQO32 (Arg.var hdr) (Arg.imm 524288) fun p1 =>
      Expr.store (Arg.var p1.1) (Arg.var p.1)
        (ccQA64 (Arg.var hp) (Arg.imm 472) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
        ccQA64 (Arg.var ld) (Arg.imm 3) fun p => ccQZ32 (Arg.var sz) fun p2 =>
        ccQA64 (Arg.var p.1) (Arg.var p2.1) fun p =>
        ccQA64 (Arg.var hp) (Arg.imm 472) fun p3 => Expr.store (Arg.var p.1) (Arg.var p3.1)
          (ccQA64 (Arg.var hp) (Arg.imm 1024) fun p =>
          Expr.store (t := i64) (Arg.imm 1) (Arg.var p.1) (Expr.ret (Arg.imm false, ())))))
      (ccQC32 .eq (Arg.var nsz) (Arg.imm 1) fun p =>
      Expr.jnz (Arg.var p.1)
        (ccQZ32 (Arg.var cref) fun p => ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
        ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
        ccQO32 (Arg.var hdr) (Arg.imm 524288) fun p1 =>
        Expr.store (Arg.var p1.1) (Arg.var p.1)
          (ccQA64 (Arg.var hp) (Arg.imm 472) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
          ccQA64 (Arg.var ld) (Arg.imm 3) fun p => ccQZ32 (Arg.var sz) fun p2 =>
          ccQA64 (Arg.var p.1) (Arg.var p2.1) fun p =>
          ccQA64 (Arg.var hp) (Arg.imm 472) fun p3 => Expr.store (Arg.var p.1) (Arg.var p3.1)
            (ccQSx (Arg.imm 0) fun p => ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
            ccQA64 (Arg.var tmpPtr) (Arg.var p.1) fun p => Expr.load i32 (Arg.var p.1) fun ld =>
            Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
              (Arg.var hp, Arg.var ld, ()) fun p =>
            Expr.jnz (Arg.var p.1)
              (Expr.call (as := [i64]) (bs := [.bool]) "kissat_dense_flush_units"
                (Arg.var hp, ()) fun p => Expr.ret (Arg.var p.1, ()))
              (Expr.ret (Arg.imm false, ())))))
        (ccQC32 .eq (Arg.var nsz) (Arg.imm 2) fun p =>
        Expr.jnz (Arg.var p.1)
          (ccPostFilterNsz2Ast hp arPtr tmpPtr cref hdr sz)
          (ccPostFilterNsz3Ast arPtr tmpPtr cref hdr sz nsz L))))

private theorem cc_post_filter_nsz2_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hf : FullHdr}
    {refs0 : List Nat} {vsf : ArrVals} {R : Mem 64 → Prop} {cref hdr sz : BitVec 32}
    {mf : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    (hok : CcStateOk F0 F_cur h0 refs0 hf vsf) (hdm0 : h0.dense_mode ≠ 0#64)
    (hsz3 : 3 ≤ sz.toNat) (href : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hng : arenaClauseGarb vsf.arena cref.toNat = false)
    (hsz : arenaClauseSize vsf.arena cref.toNat = sz.toNat)
    (hhdr : hdr = arenaHdr vsf.arena cref.toNat)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vsf.tmp_lits.take 2).map BitVec.toNat)))
    (hmf : CcMem F hp hf vsf R mf)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcStateOk F0 F_cur h0 refs0 h' vs' → (ok = false → F0.Unsat) →
      CcMem F hp h' vs' R m' → Q (ok, ()) m') :
    wp Γ Q X (ccPostFilterNsz2Ast hp h0.arena h0.tmp_lits cref hdr sz) mf := by
  have hfr := hok.1; have hb := hok.2.1; have hlen := hok.2.2.1; have hw := hok.2.2.2.1
  have hnd := hok.2.2.2.2.2.1; have hcfg : h0.CfgEq hf := hfr.hdr.cfg
  have hac_lt := hb.arena_cap_lt; have hmv_lt := hb.max_vars_lt
  unfold dimacsBound at hac_lt hmv_lt
  have har_len : vsf.arena.length = hf.arena_cap.toNat := hlen .arena (by decide)
  have htmp_len : vsf.tmp_lits.length = hf.max_vars.toNat := hlen .tmp_lits (by decide)
  have hal : hf.arena_len.toNat ≤ vsf.arena.length := by have := hb.arena_len_le; omega
  have hwf := hw.arena.refs_wf cref.toNat href
  have hsz_cv := cc_clause_len_le_cv hal hw.arena hnd href hng
  have h0_tmp : 0 < vsf.tmp_lits.length := by have := hb.cur_vars_le; omega
  have h1_tmp : 1 < vsf.tmp_lits.length := by have := hb.cur_vars_le; omega
  have htake2 : (vsf.tmp_lits.take 2).map BitVec.toNat =
      [(vsf.tmp_lits[0]'h0_tmp).toNat, (vsf.tmp_lits[1]'h1_tmp).toNat] := by
    rw [show vsf.tmp_lits.take 2 = [vsf.tmp_lits[0]'h0_tmp, vsf.tmp_lits[1]'h1_tmp] from
      match vsf.tmp_lits, h0_tmp, h1_tmp with | _ :: _ :: _, _, _ => rfl]; rfl
  rw [htake2] at htmp_ent
  replace hmf := cc_carve_body hcfg hmf
  unfold ccPostFilterNsz2Ast
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_of_spec _ _ (hAddBin _ mf _ X ?_)
    dsimp only [addBinTopSpecWith, T.vals, Arg.val]
    refine ⟨F0, F_cur, hf, vsf, ArrSet hf (checkClauseArrs.filter (· ∉ addBinArrs)) vsf ⋆ R,
      cc_add_bin_pre hok, ⟨F_cur, hf.arena_len.toNat, vsf.arena, hok.2.2.2.1.watches⟩,
      fun _ _ => htmp_ent,
      cc_carve_sub addBinArrs_sub_checkClause addBinArrs_nodup (cc_uncarve_body hcfg hmf), ?_⟩
    intro br te' unass' unfl' wlen' wu' nb' oom' inc' vs2 m2 hpost hm2
    let h2 := addBinHdr hf te' unass' unfl' wlen' wu' nb' oom' inc'
    have hok2 := cc_add_bin_post hok hpost
    have hcfg2 : h0.CfgEq h2 := hcfg.trans rfl
    replace hm2 := cc_carve_body hcfg2 (cc_uncarve_sub addBinArrs_sub_checkClause addBinArrs_nodup
      (h := hf) (h' := h2) rfl hpost.unowned_eq hm2)
    have har2_eq : vs2.arena = vsf.arena := hpost.unowned_eq .arena (by decide)
    have har2_len : vs2.arena.length = hf.arena_cap.toNat := by rw [har2_eq]; exact har_len
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hQ false h2 vs2 m2 hok2 (fun _ => (hpost.on_20 (by assumption)).1)
            (cc_uncarve_body hcfg2 hm2)
      · ftactic =>
          exact hQ true h2 vs2 m2 hok2 (fun h => by cases h) (cc_uncarve_body hcfg2 hm2)
      · ftactic =>
          let ag' := h2.arena_garbage + 3#64 + sz.setWidth 64
          let h3 := h2.set_arena_garbage ag'
          let b0 := vsf.tmp_lits[0]'h0_tmp
          let b1 := vsf.tmp_lits[1]'h1_tmp
          let ar3 := ((vs2.arena.set cref.toNat ((hdr ||| 0x00080000#32) ||| 0x01000000#32)).set
            (cref.toNat + 3) b0).set (cref.toNat + 4) b1
          let vs3 := { vs2 with arena := ar3 }
          have hok3 : CcStateOk F0 F_cur h0 refs0 h3 vs3 :=
            cc_nsz2_garb_ok (b0 := b0) (b1 := b1) (ag' := ag') hok2 (har2_eq.symm ▸ href)
              (har2_eq.symm ▸ hhdr)
          refine wp_call_of_spec _ _ (hFlush _ _ _ X ?_)
          dsimp only [denseFlushUnitsSpecWithFwd, T.vals, Arg.val]
          refine ⟨h3, F0, F_cur, vs3,
            ArrSet h3 (checkClauseArrs.filter (· ∉ denseUnitArrs)) vs3 ⋆ R,
            hok3.2.1, arrLensOk_mono denseUnitArrs_subset_checkClauseArrs hok3.2.2.1,
            hok3.2.2.2.1, hok3.2.2.2.2.2.1, hok3.1.cur_level_zero,
            by rw [hok3.1.dense_mode]; exact hdm0,
            cc_carve_sub denseUnitArrs_subset_checkClauseArrs denseUnitArrs_nodup_cc (by
              refine cc_uncarve_body_mod (vs := vs2) hcfg2
                (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
              unfold CcBodyMem
              rw [← hF hp h2 h3 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]; framecalc), ?_⟩
          intro ok4 h4 vs4 m4 hpfr4 hb4 hlen4 hw4 hnd4 hl04 huns4 hm4
          obtain ⟨hok4, hm4'⟩ := cc_flush_merge_ok hok3 hpfr4 hb4 hlen4 hw4 hnd4 hl04 hm4
          sym => fsteps_nogrp; ftactic => exact hQ ok4 h4 _ m4 hok4 huns4 hm4'

private theorem cc_post_filter_nsz3_wp (Γ : Env) (F : FwdExtraFrame)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hf : FullHdr}
    {refs0 : List Nat} {vsf : ArrVals} {R : Mem 64 → Prop} {cref hdr sz nsz : BitVec 32}
    {mf : Mem 64} {Q : Post [Ty.bool]} {X : XPost} {L : Cont [i32, i32]}
    (hok : CcStateOk F0 F_cur h0 refs0 hf vsf)
    (hnsz3 : 3 ≤ nsz.toNat) (hnsz_lt : nsz.toNat < sz.toNat)
    (href : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hng : arenaClauseGarb vsf.arena cref.toNat = false)
    (hsz : arenaClauseSize vsf.arena cref.toNat = sz.toNat)
    (hhdr : hdr = arenaHdr vsf.arena cref.toNat)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vsf.tmp_lits.take nsz.toNat).map BitVec.toNat)))
    (htmp_nd : (((vsf.tmp_lits.take nsz.toNat).map BitVec.toNat).map (· / 2)).Nodup)
    (htmp_lt : ∀ l ∈ (vsf.tmp_lits.take nsz.toNat).map BitVec.toNat, l < 2 * hf.cur_vars.toNat)
    (hmf : CcMem F hp hf vsf R mf)
    (hL : ∀ (hdr' sz' : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      sz'.toNat < sz.toNat → 3 ≤ sz'.toNat → CcStateOk F0 F_cur h0 refs0 h' vs' →
      hdr' = arenaHdr vs'.arena cref.toNat → arenaClauseSize vs'.arena cref.toNat = sz'.toNat →
      arenaClauseGarb vs'.arena cref.toNat = false → CcMem F hp h' vs' R m' →
      L (hdr', sz', ()) m') :
    wp Γ Q X (ccPostFilterNsz3Ast h0.arena h0.tmp_lits cref hdr sz nsz L) mf := by
  have hfr := hok.1; have hb := hok.2.1; have hlen := hok.2.2.1; have hw := hok.2.2.2.1
  have hnd := hok.2.2.2.2.2.1; have hcfg : h0.CfgEq hf := hfr.hdr.cfg
  have hac_lt := hb.arena_cap_lt; have hmv_lt := hb.max_vars_lt
  unfold dimacsBound at hac_lt hmv_lt
  have har_len : vsf.arena.length = hf.arena_cap.toNat := hlen .arena (by decide)
  have htmp_len : vsf.tmp_lits.length = hf.max_vars.toNat := hlen .tmp_lits (by decide)
  have hal : hf.arena_len.toNat ≤ vsf.arena.length := by have := hb.arena_len_le; omega
  have hwf := hw.arena.refs_wf cref.toNat href
  have hsz_cv := cc_clause_len_le_cv hal hw.arena hnd href hng
  replace hmf := cc_carve_body hcfg hmf
  unfold ccPostFilterNsz3Ast
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32)) (fun s => s.1)
    (fun s => nsz.toNat - s.1.toNat)
    (fun (ic, ar_c) mc => ar_c.length = vsf.arena.length ∧ ic.toNat ≤ nsz.toNat ∧
      (∀ idx, idx < cref.toNat + 3 ∨ cref.toNat + 3 + ic.toNat ≤ idx →
        ar_c[idx]? = vsf.arena[idx]?) ∧
      (∀ idx < ic.toNat, ar_c[cref.toNat + 3 + idx]? = vsf.tmp_lits[idx]?) ∧
      CcBodyMem F hp h0 hf ar_c vsf.flags vsf.watch_vec vsf.tmp_lits vsf.values vsf.lit_mark
        vsf R mc) ?_ ?_
  · intro _ hLc
    sym => fsteps_nogrp; ftactic =>
      exact hLc (0#32, vsf.arena) mf ⟨rfl, Nat.zero_le _, fun _ _ => rfl,
        fun _ hi => by simp at hi, hmf⟩
  · rintro _ ⟨ic, ar_c⟩ mc ⟨harc_l, hic_le, hout_c, hcopy_c, hmc⟩ hLc
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hic_lt : ic.toNat < nsz.toNat := by assumption
          have hic_tmp : ic.toNat < vsf.tmp_lits.length := by have := hb.cur_vars_le; omega
          have hic_ar : cref.toNat + ic.toNat + 3 < ar_c.length := by omega
          have hic1 := cc_add1_bv32 (i := ic) (by omega)
          obtain ⟨hl', ho', hc'⟩ := cc_copy_iter harc_l hic_ar hic_tmp hout_c hcopy_c
          sym => fsteps_nogrp; ftactic =>
            exact hLc (ic + 1#32, ar_c.set (cref.toNat + ic.toNat + 3)
              (vsf.tmp_lits[ic.toNat]'hic_tmp)) _ (by dsimp only; omega)
              ⟨hl', by omega, by rw [hic1]; exact ho', by rw [hic1]; exact hc', by framecalc⟩
      · ftactic =>
          have hic_eq : ic.toNat = nsz.toNat := by omega
          let ar_w := (ar_c.set (cref.toNat + 2) nsz).set (cref.toNat + 1) 2#32
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
              (fun x => (x.1, ()))
              (fun (hdr_s, ar_s) ms' =>
                CcStateOk F0 F_cur h0 refs0 hf { vsf with arena := ar_s } ∧
                hdr_s = arenaHdr ar_s cref.toNat ∧
                arenaClauseSize ar_s cref.toNat = nsz.toNat ∧
                arenaClauseGarb ar_s cref.toNat = false ∧
                CcBodyMem F hp h0 hf ar_s vsf.flags vsf.watch_vec vsf.tmp_lits vsf.values
                  vsf.lit_mark vsf R ms') ?_ ?_
            · rintro _ ⟨hdr_s, ar_s⟩ ms' ⟨hoks, hhdrs, hszs, hngs, hms'⟩
              rw [Blocks.get_here]; dsimp only
              have href_s : cref.toNat ∈ arenaClauseRefs ar_s hf.arena_len.toNat := by
                rw [hoks.2.2.2.2.2.2, ← hok.2.2.2.2.2.2]; exact href
              have hars_len : ar_s.length = hf.arena_cap.toNat := hoks.2.2.1 .arena (by decide)
              have hwf_s := hoks.2.2.2.1.arena.refs_wf cref.toNat href_s
              have hal_s : hf.arena_len.toNat ≤ ar_s.length := by
                have := hoks.2.1.arena_len_le; omega
              have hsub := cc_nsz3_sub_ok hoks href_s hngs hszs hhdrs
              sym => fsteps_nogrp; ftactic =>
                refine hL (hdr_s ||| 0x01000000#32) nsz hf
                  { vsf with arena := ar_s.set cref.toNat (hdr_s ||| 0x01000000#32) } _
                  hnsz_lt hnsz3 hsub.1 hsub.2.1 hsub.2.2.1 hsub.2.2.2 ?_
                refine cc_uncarve_body_mod (vs := vsf) hcfg
                  (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
                unfold CcBodyMem; framecalc
            · intro _ hJsh
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hsh0 : (hdr &&& 0x00800000#32) = 0#32 := by assumption
                    let ar_s := (ar_w.set (cref.toNat + sz.toNat + 3 - 1) 0xFFFFFFFF#32).set
                      cref.toNat (hdr ||| 0x00800000#32)
                    have hsp := cc_shrink_post (ar_c := ar_c) (ar' := ar_s)
                      (hdr' := hdr ||| 0x00800000#32) hok href hng hsz hhdr hnsz3 hnsz_lt
                      (by simp [ar_s, ar_w, harc_l]) harc_l
                      (fun idx hidx => hout_c idx (by omega))
                      (fun idx hidx => hcopy_c idx (by omega))
                      htmp_lt htmp_nd htmp_ent (by simp [hsh0])
                      (by dsimp only [ar_s]
                          rw [List.getElem?_set_self (by simp [ar_w, harc_l]; omega)])
                      (by dsimp only [ar_s, ar_w]
                          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                            List.getElem?_set_self (by simp [harc_l]; omega)])
                      (by dsimp only [ar_s, ar_w]
                          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                            List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
                          simp)
                      (fun idx hidx => by
                        dsimp only [ar_s, ar_w]
                        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
                      (fun _ => ⟨by
                        dsimp only [ar_s]
                        rw [List.getElem?_set_ne (by omega),
                          show cref.toNat + 3 + sz.toNat - 1 = cref.toNat + sz.toNat + 3 - 1
                            by omega,
                          List.getElem?_set_self (by simp [ar_w, harc_l]; omega)],
                        fun idx h1 h2 => by
                          dsimp only [ar_s, ar_w]
                          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]⟩)
                      (fun hne => absurd hsh0 hne)
                      (fun idx hidx => by
                        dsimp only [ar_s, ar_w]
                        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
                    exact hJsh (hdr ||| 0x00800000#32, ar_s) _
                      ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2, by dsimp only [ar_s, ar_w]; framecalc⟩
                · ftactic =>
                    have hsh1 : (hdr &&& 0x00800000#32) ≠ 0#32 := by assumption
                    have hsp := cc_shrink_post (ar_c := ar_c) (ar' := ar_w) (hdr' := hdr)
                      hok href hng hsz hhdr hnsz3 hnsz_lt (by simp [ar_w, harc_l]) harc_l
                      (fun idx hidx => hout_c idx (by omega))
                      (fun idx hidx => hcopy_c idx (by omega))
                      htmp_lt htmp_nd htmp_ent (by simp [hsh1])
                      (by dsimp only [ar_w]
                          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                            hout_c cref.toNat (Or.inl (by omega)), hhdr]
                          unfold arenaHdr; rw [List.getElem?_eq_getElem (by omega),
                            Option.getD_some])
                      (by dsimp only [ar_w]
                          rw [List.getElem?_set_self (by simp [harc_l]; omega)])
                      (by dsimp only [ar_w]
                          rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
                          simp)
                      (fun idx hidx => by
                        dsimp only [ar_w]
                        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
                      (fun h0' => absurd h0' hsh1)
                      (fun _ idx h1 h2 => by
                        dsimp only [ar_w]
                        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
                      (fun idx hidx => by
                        dsimp only [ar_w]
                        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
                    exact hJsh (hdr, ar_w) _
                      ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2, by dsimp only [ar_w]; framecalc⟩

private theorem cc_post_filter_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hf : FullHdr}
    {refs0 : List Nat} {vsf : ArrVals} {R : Mem 64 → Prop} {cref hdr sz nsz : BitVec 32}
    {mf : Mem 64} {Q : Post [Ty.bool]} {X : XPost} {L : Cont [i32, i32]}
    (hok : CcStateOk F0 F_cur h0 refs0 hf vsf) (hdm0 : h0.dense_mode ≠ 0#64)
    (hsz3 : 3 ≤ sz.toNat) (href : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hng : arenaClauseGarb vsf.arena cref.toNat = false)
    (hsz : arenaClauseSize vsf.arena cref.toNat = sz.toNat)
    (hhdr : hdr = arenaHdr vsf.arena cref.toNat)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vsf.tmp_lits.take nsz.toNat).map BitVec.toNat)))
    (htmp_nd : (((vsf.tmp_lits.take nsz.toNat).map BitVec.toNat).map (· / 2)).Nodup)
    (htmp_lt : ∀ l ∈ (vsf.tmp_lits.take nsz.toNat).map BitVec.toNat, l < 2 * hf.cur_vars.toNat)
    (hmf : CcMem F hp hf vsf R mf)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcStateOk F0 F_cur h0 refs0 h' vs' → (ok = false → F0.Unsat) →
      CcMem F hp h' vs' R m' → Q (ok, ()) m')
    (hL : ∀ (hdr' sz' : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      sz'.toNat < sz.toNat → 3 ≤ sz'.toNat → CcStateOk F0 F_cur h0 refs0 h' vs' →
      hdr' = arenaHdr vs'.arena cref.toNat → arenaClauseSize vs'.arena cref.toNat = sz'.toNat →
      arenaClauseGarb vs'.arena cref.toNat = false → CcMem F hp h' vs' R m' →
      L (hdr', sz', ()) m') :
    wp Γ Q X (ccPostFilterAst hp h0.arena h0.tmp_lits cref hdr sz nsz L) mf := by
  have hfr := hok.1; have hb := hok.2.1; have hlen := hok.2.2.1; have hw := hok.2.2.2.1
  have hnd := hok.2.2.2.2.2.1; have hcfg : h0.CfgEq hf := hfr.hdr.cfg
  have hac_lt := hb.arena_cap_lt; have hmv_lt := hb.max_vars_lt
  unfold dimacsBound at hac_lt hmv_lt
  have har_len : vsf.arena.length = hf.arena_cap.toNat := hlen .arena (by decide)
  have htmp_len : vsf.tmp_lits.length = hf.max_vars.toNat := hlen .tmp_lits (by decide)
  have hal : hf.arena_len.toNat ≤ vsf.arena.length := by have := hb.arena_len_le; omega
  have hwf := hw.arena.refs_wf cref.toNat href
  have hsz_cv := cc_clause_len_le_cv hal hw.arena hnd href hng
  have h0_tmp : 0 < vsf.tmp_lits.length := by have := hb.cur_vars_le; omega
  have hdm : hf.dense_mode ≠ 0#64 := by rw [hfr.dense_mode]; exact hdm0
  unfold ccPostFilterAst
  generalize hE2 : ccPostFilterNsz2Ast hp h0.arena h0.tmp_lits cref hdr sz = E2
  generalize hE3 : ccPostFilterNsz3Ast h0.arena h0.tmp_lits cref hdr sz nsz L = E3
  replace hmf := cc_carve_body hcfg hmf
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ true hf vsf mf hok (fun h => by cases h) (cc_uncarve_body hcfg hmf)
    · ftactic =>
        have hnsz0 : nsz.toNat = 0 := by rw [‹nsz = 0#32›]; rfl
        rw [hnsz0, List.take_zero, List.map_nil] at htmp_ent
        have huns := fwd_entails_empty_unsat htmp_ent
        let ag' := hf.arena_garbage + 3#64 + sz.setWidth 64
        let h1 := (hf.set_arena_garbage ag').set_fwd_sub_cnt hf.fwd_sub_cnt
        have hok1 := cc_mark_garb_ok (ag' := ag') (fsc' := hf.fwd_sub_cnt) hok href hhdr
        obtain ⟨hok2, hf0_uns⟩ := cc_set_inc_unsat_ok hok1 huns
        let h2 := (hf.set_arena_garbage ag').set_inconsistent 1#64
        have h12 : h1.set_inconsistent 1#64 = h2 := by dsimp only [h1, h2]; rw [set_ag_fsc_self]
        rw [h12] at hok2
        refine hQ false h2 _ _ hok2 (fun _ => hf0_uns) ?_
        refine cc_uncarve_body_mod (vs := vsf) hcfg
          (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
        unfold CcBodyMem
        rw [← hF hp hf h2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]; framecalc
    · ftactic =>
        have hnsz1 : nsz.toNat = 1 := by rw [‹nsz = 1#32›]; rfl
        have htake1 : (vsf.tmp_lits.take nsz.toNat).map BitVec.toNat =
            [(vsf.tmp_lits[0]'h0_tmp).toNat] := by
          rw [hnsz1, show vsf.tmp_lits.take 1 = [vsf.tmp_lits[0]'h0_tmp] from
            match vsf.tmp_lits, h0_tmp with | _ :: _, _ => rfl]; rfl
        rw [htake1] at htmp_ent htmp_lt
        let ag' := hf.arena_garbage + 3#64 + sz.setWidth 64
        let h1 := hf.set_arena_garbage ag'
        let vs1 := { vsf with arena := vsf.arena.set cref.toNat (hdr ||| 0x00080000#32) }
        have hok1 : CcStateOk F0 F_cur h0 refs0 h1 vs1 := by
          have := cc_mark_garb_ok (ag' := ag') (fsc' := hf.fwd_sub_cnt) hok href hhdr
          rwa [set_ag_fsc_self] at this
        have ht0_lt : (vsf.tmp_lits[0]'h0_tmp).toNat < 2 * h1.cur_vars.toNat :=
          htmp_lt _ (List.mem_singleton_self _)
        refine wp_call_of_spec _ _ (hUnit _ _ _ X ?_)
        dsimp only [assignUnitSpecWith, T.vals, Arg.val]
        refine ⟨F0, F_cur, h1, vs1, ArrSet h1 (checkClauseArrs.filter (· ∉ assignUnitArrs)) vs1 ⋆ R,
          cc_assign_unit_pre hok1, fun _ => htmp_ent,
          cc_carve_sub assignUnitArrs_sub_checkClause assignUnitArrs_nodup (by
            refine cc_uncarve_body_mod (vs := vsf) hcfg
              (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
            unfold CcBodyMem
            rw [← hF hp hf h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]; framecalc), ?_⟩
        intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' vs2 m2 hpost hm2
        let h2 := assignUnitHdr h1 te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss'
        have hok2 := cc_assign_unit_post hok1 hpost
        replace hm2 := cc_uncarve_sub assignUnitArrs_sub_checkClause assignUnitArrs_nodup
          (h := h1) (h' := h2) rfl hpost.unowned_eq hm2
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_call_of_spec _ _ (hFlush _ m2 _ X ?_)
              dsimp only [denseFlushUnitsSpecWithFwd, T.vals, Arg.val]
              refine ⟨h2, F0, F_cur, vs2,
                ArrSet h2 (checkClauseArrs.filter (· ∉ denseUnitArrs)) vs2 ⋆ R,
                hok2.2.1, arrLensOk_mono denseUnitArrs_subset_checkClauseArrs hok2.2.2.1,
                hok2.2.2.2.1, hok2.2.2.2.2.2.1, hok2.1.cur_level_zero,
                by rw [hok2.1.dense_mode]; exact hdm0,
                cc_carve_sub denseUnitArrs_subset_checkClauseArrs denseUnitArrs_nodup_cc hm2, ?_⟩
              intro ok3 h3 vs3 m3 hpfr3 hb3 hlen3 hw3 hnd3 hl03 huns3 hm3
              obtain ⟨hok3, hm3'⟩ := cc_flush_merge_ok hok2 hpfr3 hb3 hlen3 hw3 hnd3 hl03 hm3
              sym => fsteps_nogrp; ftactic => exact hQ ok3 h3 _ m3 hok3 huns3 hm3'
          · ftactic =>
              exact hQ false h2 vs2 m2 hok2 (fun _ => (hpost.on_false_lt ht0_lt (by assumption)).1)
                hm2
    · ftactic =>
        have hnsz2 : nsz.toNat = 2 := by rw [‹nsz = 2#32›]; rfl
        rw [hnsz2] at htmp_ent; rw [← hE2]
        exact cc_post_filter_nsz2_wp Γ F hF hFlush hAddBin hok hdm0 hsz3 href hng hsz hhdr
          htmp_ent (cc_uncarve_body hcfg hmf) hQ
    · ftactic =>
        have hnsz_lt : nsz.toNat < sz.toNat := by omega
        have hnsz3 : 3 ≤ nsz.toNat := by grind
        rw [← hE3]
        exact cc_post_filter_nsz3_wp Γ F hok hnsz3 hnsz_lt href hng hsz hhdr htmp_ent htmp_nd
          htmp_lt (cc_uncarve_body hcfg hmf) hL

/-! ## 2. Strengthening & Filtering Sub-Proof (`cc_strengthen_wp`) -/

private abbrev ccStrengthenAst (hp arPtr valsPtr tmpPtr : BitVec 64)
    (cref hdr sz drop : Val i32) (L : Cont [i32, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    ccQA64 (Arg.var hp) (Arg.imm 1128) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
    ccQA64 (Arg.var ld) (Arg.imm 1) fun p => ccQA64 (Arg.var hp) (Arg.imm 1128) fun p1 =>
    Expr.store (Arg.var p.1) (Arg.var p1.1)
      (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
        (Arg.var hp, Arg.var drop, Arg.var cref, ()) fun _ =>
      Expr.group (sig := [[i32, i32]]) (fun Lf => Blocks.cons (fun p =>
        ccQC32 .ult (Arg.var p.1) (Arg.var sz) fun p1 => Expr.jnz (Arg.var p1.1)
          (ccQZ32 (Arg.var cref) fun p2 => ccQA64 (Arg.var p2.1) (Arg.imm 3) fun p3 =>
          ccQZ32 (Arg.var p.1) fun p4 => ccQA64 (Arg.var p3.1) (Arg.var p4.1) fun p5 =>
          ccQM64 (Arg.var p5.1) (Arg.imm 4) fun p6 =>
          ccQA64 (Arg.var arPtr) (Arg.var p6.1) fun p7 =>
          Expr.load i32 (Arg.var p7.1) fun ld =>
          Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun q =>
            ccQA32 (Arg.var p.1) (Arg.imm 1) fun p8 =>
            Expr.jump Lf.1 (Arg.var p8.1, Arg.var q.1, ())) Blocks.nil) fun J =>
          ccQC32 .ne (Arg.var ld) (Arg.var drop) fun p9 => Expr.jnz (Arg.var p9.1)
            (ccQZ32 (Arg.var p.2.1) fun p10 => ccQM64 (Arg.var p10.1) (Arg.imm 4) fun p11 =>
            ccQA64 (Arg.var tmpPtr) (Arg.var p11.1) fun p12 =>
            Expr.store (Arg.var ld) (Arg.var p12.1)
              (ccQA32 (Arg.var p.2.1) (Arg.imm 1) fun p13 => Expr.jump J.1 (Arg.var p13.1, ())))
            (Expr.jump J.1 (Arg.var p.2.1, ())))
          (ccPostFilterAst hp arPtr tmpPtr cref hdr sz p.2.1 L)) Blocks.nil)
        fun Lf => Expr.jump Lf.1 (Arg.imm 0, Arg.imm 0, ()))) Blocks.nil) fun Jf =>
  ccQZ32 (Arg.var drop) fun p => ccQA64 (Arg.var valsPtr) (Arg.var p.1) fun p =>
  Expr.load i8 (Arg.var p.1) fun ld =>
  ccQTr (Arg.imm 0) fun p1 => ccQL (OpCode.sext 8 32) (Arg.var ld, ()) fun p2 =>
  ccQL (OpCode.sext 8 32) (Arg.var p1.1, ()) fun p3 =>
  ccQC32 .eq (Arg.var p2.1) (Arg.var p3.1) fun p4 =>
  Expr.jnz (Arg.var p4.1)
    (ccQA64 (Arg.var hp) (Arg.imm 800) fun p => Expr.load i64 (Arg.var p.1) fun fl_c =>
    ccQL (OpCode.lshr i32) (Arg.var drop, Arg.imm 1, ()) fun p => ccQZ32 (Arg.var p.1) fun p =>
    ccQM64 (Arg.var p.1) (Arg.imm 4) fun p => ccQA64 (Arg.var fl_c) (Arg.var p.1) fun p5 =>
    ccQL (OpCode.lshr i32) (Arg.var drop, Arg.imm 1, ()) fun p => ccQZ32 (Arg.var p.1) fun p =>
    ccQM64 (Arg.var p.1) (Arg.imm 4) fun p => ccQA64 (Arg.var fl_c) (Arg.var p.1) fun p6 =>
    Expr.load i32 (Arg.var p6.1) fun ld2 => ccQO32 (Arg.var ld2) (Arg.imm 16) fun p7 =>
    Expr.store (Arg.var p7.1) (Arg.var p5.1) (Expr.jump Jf.1 ()))
    (Expr.jump Jf.1 ())

private theorem cc_strengthen_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hUnw : Γ.Has "kissat_unwatch_large" (unwatchLargeSpecWith F))
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hf : FullHdr}
    {refs0 : List Nat} {vsf : ArrVals} {R : Mem 64 → Prop} {cref hdr sz drop_f : BitVec 32}
    {mj : Mem 64} {Q : Post [Ty.bool]} {X : XPost} {L : Cont [i32, i32]}
    (hokf : CcStateOk F0 F_cur h0 refs0 hf vsf) (hdm0 : h0.dense_mode ≠ 0#64)
    (hsz3 : 3 ≤ sz.toNat) (href_f : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hng_f : arenaClauseGarb vsf.arena cref.toNat = false)
    (hsz_f : arenaClauseSize vsf.arena cref.toNat = sz.toNat)
    (hhdr_f : hdr = arenaHdr vsf.arena cref.toNat)
    (hdrop_lt_f : drop_f.toNat < 2 * hf.cur_vars.toNat)
    (hent_drop : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((arenaClauseLits vsf.arena cref.toNat).filter (· != drop_f.toNat))))
    (hmj : CcMem F hp hf vsf R mj)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcStateOk F0 F_cur h0 refs0 h' vs' → (ok = false → F0.Unsat) →
      CcMem F hp h' vs' R m' → Q (ok, ()) m')
    (hL : ∀ (hdr' sz' : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      sz'.toNat < sz.toNat → 3 ≤ sz'.toNat → CcStateOk F0 F_cur h0 refs0 h' vs' →
      hdr' = arenaHdr vs'.arena cref.toNat → arenaClauseSize vs'.arena cref.toNat = sz'.toNat →
      arenaClauseGarb vs'.arena cref.toNat = false → CcMem F hp h' vs' R m' →
      L (hdr', sz', ()) m') :
    wp Γ Q X (ccStrengthenAst hp h0.arena h0.values h0.tmp_lits cref hdr sz drop_f L) mj := by
  have hfr_f := hokf.1; have hb_f := hokf.2.1; have hlen_f := hokf.2.2.1
  have hw_f := hokf.2.2.2.1; have hnd_f := hokf.2.2.2.2.2.1
  have hcfg_f : h0.CfgEq hf := hfr_f.hdr.cfg
  have hac_lt := hb_f.arena_cap_lt; have hmv_lt := hb_f.max_vars_lt
  unfold dimacsBound at hac_lt hmv_lt
  have har_len_f : vsf.arena.length = hf.arena_cap.toNat := hlen_f .arena (by decide)
  have hvals_len_f : vsf.values.length = 2 * hf.max_vars.toNat := hlen_f .values (by decide)
  have hfl_len_f : vsf.flags.length = hf.max_vars.toNat := hlen_f .flags (by decide)
  have hal_f : hf.arena_len.toNat ≤ vsf.arena.length := by have := hb_f.arena_len_le; omega
  have hwf_f := hw_f.arena.refs_wf cref.toNat href_f
  have hsz_cv := cc_clause_len_le_cv hal_f hw_f.arena hnd_f href_f hng_f
  have hdrop_v : drop_f.toNat < vsf.values.length := by have := hb_f.cur_vars_le; omega
  have hdrop_fl : (drop_f >>> (1 : Nat)).toNat < vsf.flags.length := by grind
  have hfl_ptr : hf.flags = h0.flags := congrArg FullHdrCfg.flags hcfg_f
  replace hmj := cc_carve_body hcfg_f hmj
  unfold ccStrengthenAst
  refine wp_join_state0 (α := List (BitVec 32))
    (fun fl1 mf1 => fl1.length = hf.max_vars.toNat ∧
      CcBodyMem F hp h0 hf vsf.arena fl1 vsf.watch_vec vsf.tmp_lits
        vsf.values vsf.lit_mark vsf R mf1) ?_ ?_
  · intro _ fl1 mf1 ⟨hfl1, hmf1⟩
    rw [Blocks.get_here]
    let h_u0 := hf.set_fwd_str_cnt (hf.fwd_str_cnt + 1#64)
    let vs_u0 := { vsf with flags := fl1 }
    have hok_u0 := cc_set_fwd_str_ok (hf.fwd_str_cnt + 1#64) (cc_set_flags_ok hokf hfl1)
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_of_spec _ _ (hUnw _ _ _ X ?_)
      dsimp only [unwatchLargeSpecWith, T.vals, Arg.val]
      refine ⟨h_u0, vs_u0.watch_vec, vs_u0.watch_stk, ArrSet h_u0 ccUnwRest vs_u0 ⋆ R,
        hb_f.max_vars_lt, hb_f.wcap_lt, hb_f.cur_vars_le, hb_f.wlen_le,
        hlen_f .watch_vec (by decide), hlen_f .watch_stk (by decide),
        modeWatchesInv_layout hok_u0.2.2.2.1.watches,
        cc_carve_unw (by
          refine cc_uncarve_body_mod (vs := vsf) hcfg_f
            (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
          unfold CcBodyMem
          rw [← hF hp hf h_u0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]; framecalc), ?_⟩
      intro wu' wv' ws' m_u hwv' hws' _ hmode' hm_u
      let h_u := h_u0.set_wusable wu'
      let vs_u := { vs_u0 with watch_vec := wv', watch_stk := ws' }
      have hok_u := cc_unwatch_ok (wu' := wu') hok_u0 hwv' hws'
        (hmode' F_cur h_u0.arena_len.toNat vs_u0.arena hok_u0.2.2.2.1.watches)
      have hcfg_u : h0.CfgEq h_u := hok_u.1.hdr.cfg
      have hcfg_u0 : h_u0.CfgEq h_u := rfl
      have hm_u1 : CcMem F hp h_u vs_u R m_u :=
        cc_uncarve_unw (h := h_u0) (h' := h_u) (vs := vs_u0) hcfg_u0 hm_u
      replace hm_u := cc_carve_body hcfg_u hm_u1; clear hm_u1
      have htmp_len_u : vs_u.tmp_lits.length = h_u.max_vars.toNat :=
        hok_u.2.2.1 .tmp_lits (by decide)
      have hal_u : h_u.arena_len.toNat ≤ vs_u.arena.length := hal_f
      refine wp_while_state (α := BitVec 32 × BitVec 32 × List (BitVec 32))
        (fun x => (x.1, x.2.1, ())) (fun x => sz.toNat - x.1.toNat)
        (fun (i, nsz, tmp') mf => tmp'.length = h_u.max_vars.toNat ∧
          i.toNat ≤ sz.toNat ∧ nsz.toNat ≤ i.toNat ∧
          (tmp'.take nsz.toNat).map BitVec.toNat =
            ((arenaClauseLits vsf.arena cref.toNat).take i.toNat).filter (· != drop_f.toNat) ∧
          CcBodyMem F hp h0 h_u vs_u.arena vs_u.flags vs_u.watch_vec tmp'
            vs_u.values vs_u.lit_mark vs_u R mf) ?_ ?_
      · intro _ hLf
        sym => fsteps_nogrp; ftactic =>
          exact hLf (0#32, 0#32, vs_u.tmp_lits) m_u
            ⟨htmp_len_u, Nat.zero_le _, Nat.zero_le _, by simp, hm_u⟩
      · rintro _ ⟨i, nsz, tmp'⟩ mf ⟨htl', hi_le, hnsz_le, hfilt, hmf⟩ hLf
        rw [Blocks.get_here]; dsimp only
        sym =>
          fstep; fstep
          · ftactic =>
              have hi_lt : i.toNat < sz.toNat := by assumption
              obtain ⟨_, hcri, hli_get, _, _⟩ :=
                cc_lit_at hal_u hok_u.2.2.2.1.arena href_f hng_f hsz_f hi_lt
              have hcl_len : (arenaClauseLits vsf.arena cref.toNat).length = sz.toNat := by
                rw [arenaClauseLits_length (by omega), hsz_f]
              have hli_s : (arenaClauseLits vsf.arena cref.toNat)[i.toNat]'(by omega) =
                  (vs_u.arena[cref.toNat + i.toNat + 3]'hcri).toNat := hli_get
              have hi1 := cc_add1_bv32 (i := i) (by omega)
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
                  (fun x => (x.1, ()))
                  (fun (nsz', tmp'') mj' => tmp''.length = h_u.max_vars.toNat ∧
                    nsz'.toNat ≤ i.toNat + 1 ∧
                    (tmp''.take nsz'.toNat).map BitVec.toNat =
                      ((arenaClauseLits vsf.arena cref.toNat).take (i.toNat + 1)).filter
                        (· != drop_f.toNat) ∧
                    CcBodyMem F hp h0 h_u vs_u.arena vs_u.flags vs_u.watch_vec tmp''
                      vs_u.values vs_u.lit_mark vs_u R mj') ?_ ?_
                · rintro _ ⟨nsz', tmp''⟩ mj' ⟨htl'', hnl', hfl', hmj'⟩
                  rw [Blocks.get_here]; dsimp only
                  sym => fsteps_nogrp; ftactic =>
                    exact hLf (i + 1#32, nsz', tmp'') mj' (by dsimp only; omega)
                      ⟨htl'', by omega, by rw [hi1]; exact hnl', by rw [hi1]; exact hfl', hmj'⟩
                · intro _ hJ52
                  let l_i := vs_u.arena[cref.toNat + i.toNat + 3]'hcri
                  have hnsz_tmp : nsz.toNat < tmp'.length := by
                    have := hb_f.cur_vars_le; change tmp'.length = hf.max_vars.toNat at htl'; omega
                  have hnsz1 := cc_add1_bv32 (i := nsz) (by omega)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hne_n : l_i.toNat ≠ drop_f.toNat :=
                          fun h => ‹l_i ≠ drop_f› (BitVec.eq_of_toNat_eq h)
                        exact hJ52 (nsz + 1#32, tmp'.set nsz.toNat l_i) _
                          ⟨by simp [htl'], by rw [hnsz1]; omega, by
                            rw [hnsz1]
                            exact cc_filter_take_set hnsz_tmp (by omega) hli_s hne_n hfilt,
                           by framecalc⟩
                    · ftactic =>
                        have heq_n : l_i.toNat = drop_f.toNat :=
                          congrArg BitVec.toNat (by assumption)
                        exact hJ52 (nsz, tmp') mf
                          ⟨htl', Nat.le_succ_of_le hnsz_le, by
                            rw [cc_filter_take_skip (by omega) hli_s heq_n]; exact hfilt, hmf⟩
          · ftactic =>
              have hi_eq : i.toNat = sz.toNat := by omega
              have hcl_len : (arenaClauseLits vsf.arena cref.toNat).length = sz.toNat := by
                rw [arenaClauseLits_length (by omega), hsz_f]
              have htmp_eq : (tmp'.take nsz.toNat).map BitVec.toNat =
                  (arenaClauseLits vsf.arena cref.toNat).filter (· != drop_f.toNat) := by
                rw [hi_eq, ← hcl_len, List.take_length] at hfilt; exact hfilt
              have hok_f' := cc_set_tmp_ok hok_u htl'
              have hm_f' := cc_uncarve_body_mod (vs := vs_u)
                (vs' := { vs_u with tmp_lits := tmp' }) hcfg_u
                (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hmf
              refine cc_post_filter_wp Γ F hF hUnit hFlush hAddBin hok_f' hdm0 hsz3 href_f hng_f
                hsz_f hhdr_f (by dsimp only; rw [htmp_eq]; exact hent_drop)
                (by dsimp only; rw [htmp_eq]
                    exact fwd_filter_nodup (hnd_f cref.toNat href_f hng_f))
                (fun l hl => by
                  dsimp only at hl; rw [htmp_eq] at hl
                  exact hw_f.arena.lits_lt cref.toNat href_f hng_f l (List.mem_filter.mp hl).1)
                hm_f' hQ hL
  · intro _ hJf
    sym =>
      fsteps_nogrp
      · ftactic =>
          let idx_f := (drop_f >>> (1 : Nat)).toNat
          exact hJf (vsf.flags.set idx_f (vsf.flags[idx_f]'hdrop_fl ||| 16#32)) _
            ⟨by simp [hfl_len_f], by dsimp only [idx_f]; framecalc⟩
      · ftactic => exact hJf vsf.flags mj ⟨hfl_len_f, hmj⟩

/-! ## 3. Framed and Unframed WP Soundness Proofs -/

/-- Framed WP soundness proof for `kissat_forward_check_clause`. -/
public theorem kissat_forward_check_clause_wp_framed (Γ : Env)
    (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hScan : Γ.Has "kissat_forward_scan_literal" (forwardScanLiteralSpecWith F))
    (hUnw : Γ.Has "kissat_unwatch_large" (unwatchLargeSpecWith F))
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F)) :
    ∀ a m Q X, forwardCheckClauseSpecWith F a m Q X →
      Func.wp Γ kissat_forward_check_clause_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m0 Q X ⟨h0, F0, F_cur, vs0, R, hb0, hlen0, hw0, hlm0, hnd0, hl0, hdm0,
    href0, hm0, hQ⟩
  let refs0 := arenaClauseRefs vs0.arena h0.arena_len.toNat
  have hok0 : CcStateOk F0 F_cur h0 refs0 h0 vs0 :=
    ⟨ForwardDenseFrame.refl hl0, hb0, hlen0, hw0, hlm0, hnd0, rfl⟩
  have hQ' : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcStateOk F0 F_cur h0 refs0 h' vs' → (ok = false → F0.Unsat) →
      CcMem F hp h' vs' R m' → Q (ok, ()) m' :=
    fun ok h' vs' m' ⟨hfr', hb', hlen', hw', hlm', hnd', hrefs'⟩ huns' hm' =>
      hQ ok h' vs' m' hfr' hb' hlen' hw' hlm' hnd' hrefs' huns' hm'
  have hac_lt := hb0.arena_cap_lt; have hmv_lt := hb0.max_vars_lt
  unfold dimacsBound at hac_lt hmv_lt
  have har_len0 : vs0.arena.length = h0.arena_cap.toNat := hlen0 .arena (by decide)
  have hwf0 := hw0.arena.refs_wf cref.toNat href0
  have hal0 : h0.arena_len.toNat ≤ vs0.arena.length := by have := hb0.arena_len_le; omega
  replace hm0 := cc_carve_body (h0 := h0) (h := h0) rfl hm0
  unfold Func.wp kissat_forward_check_clause_body; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ' true h0 vs0 m0 hok0 (fun h => by cases h) (cc_uncarve_body rfl hm0)
    · ftactic => exact hQ' true h0 vs0 m0 hok0 (fun h => by cases h) (cc_uncarve_body rfl hm0)
    · ftactic =>
        let hdr0 := vs0.arena[cref.toNat]'(by omega)
        let sz0 := vs0.arena[cref.toNat + 2]'(by omega)
        have hhdr0 : hdr0 = arenaHdr vs0.arena cref.toNat := by
          dsimp only [hdr0]; unfold arenaHdr
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hsz0 : arenaClauseSize vs0.arena cref.toNat = sz0.toNat := by
          dsimp only [sz0]; unfold arenaClauseSize
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hng0 : arenaClauseGarb vs0.arena cref.toNat = false := by
          unfold arenaClauseGarb; rw [← hhdr0]
          have hgr := bv32_and_garb_red_eq_zero (by assumption)
          simp only [hdr0, hgr, bne_self_eq_false]
        have hsz3_0 : 3 ≤ sz0.toNat := by rw [← hsz0]; exact hwf0.2.1
        let OutSt := BitVec 32 × BitVec 32 × FullHdr × ArrVals
        let OutInv : OutSt → Mem 64 → Prop := fun (hdr, sz, hs, vss) ms =>
          3 ≤ sz.toNat ∧ CcStateOk F0 F_cur h0 refs0 hs vss ∧
          hdr = arenaHdr vss.arena cref.toNat ∧ arenaClauseSize vss.arena cref.toNat = sz.toNat ∧
          arenaClauseGarb vss.arena cref.toNat = false ∧ CcMem F hp hs vss R ms
        refine wp_while_state (α := OutSt) (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat)
          OutInv ?_ ?_
        · intro _ hLoop
          sym => fsteps_nogrp; ftactic =>
            exact hLoop (hdr0, sz0, h0, vs0) m0
              ⟨hsz3_0, hok0, hhdr0, hsz0, hng0, cc_uncarve_body rfl hm0⟩
        · rintro _ ⟨hdr, sz, hs, vss⟩ ms ⟨hsz3, hoks, hhdrs, hszs, hngs, hms⟩ hLoop
          rw [Blocks.get_here]; dsimp only
          have hfr_s := hoks.1; have hb_s := hoks.2.1; have hlen_s := hoks.2.2.1
          have hw_s := hoks.2.2.2.1; have hnd_s := hoks.2.2.2.2.2.1
          have hcfg_s : h0.CfgEq hs := hfr_s.hdr.cfg
          have href_s : cref.toNat ∈ arenaClauseRefs vss.arena hs.arena_len.toNat := by
            rw [hoks.2.2.2.2.2.2]; exact href0
          have har_len_s : vss.arena.length = hs.arena_cap.toNat := hlen_s .arena (by decide)
          have hvals_len_s : vss.values.length = 2 * hs.max_vars.toNat := hlen_s .values (by decide)
          have hal_s : hs.arena_len.toNat ≤ vss.arena.length := by have := hb_s.arena_len_le; omega
          have hwf_s := hw_s.arena.refs_wf cref.toNat href_s
          have hsz_cv := cc_clause_len_le_cv hal_s hw_s.arena hnd_s href_s hngs
          have hent_C := hw_s.arena.entails cref.toNat href_s hngs
          replace hms := cc_carve_body hcfg_s hms
          refine wp_jnz_true rfl ?_
          let FalseDrop : BitVec 32 → Prop := fun d => d ≠ 0xFFFFFFFF#32 →
            d.toNat < 2 * hs.cur_vars.toNat ∧ vss.values[d.toNat]?.getD 0#8 = 0xFF#8
          refine wp_while_break_state (brkTs := [.bool, i32, i32]) (lpTs := [i32, i32])
            (β := Bool × BitVec 32 × BitVec 32) (α := BitVec 32 × BitVec 32)
            (fun b => (b.1, b.2.1, b.2.2, ()))
            (fun (sat_b, drop_b, _) m1 => m1 = ms ∧ (sat_b = false → FalseDrop drop_b))
            (fun s => (s.1, s.2, ())) (fun s => sz.toNat - s.2.toNat)
            (fun (drop_i, i) mi => mi = ms ∧ i.toNat ≤ sz.toNat ∧ FalseDrop drop_i) ?_ ?_ ?_
          · rintro _ ⟨sat_b, drop_b, unk_b⟩ m1 ⟨rfl, hfd⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  let ag' := hs.arena_garbage + 3#64 + sz.setWidth 64
                  let h_g := hs.set_arena_garbage ag'
                  let vs_g := { vss with arena := vss.arena.set cref.toNat (hdr ||| 0x00080000#32) }
                  have hok_g : CcStateOk F0 F_cur h0 refs0 h_g vs_g := by
                    have := cc_mark_garb_ok (ag' := ag') (fsc' := hs.fwd_sub_cnt) hoks href_s hhdrs
                    rwa [set_ag_fsc_self] at this
                  rw [show hs.flags = h0.flags from congrArg FullHdrCfg.flags hcfg_s]
                  refine cc_mark_elim_wp Γ F hoks href_s hngs hszs hok_g
                    (fun i hi => List.getElem?_set_ne hi.symm) (by
                      refine cc_uncarve_body_mod (vs := vss) hcfg_s
                        (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
                      unfold CcBodyMem
                      rw [← hF hp hs h_g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]; framecalc)
                    fun fl' m' hfl' hm' =>
                      hQ' true h_g { vs_g with flags := fl' } m' (cc_set_flags_ok hok_g hfl')
                        (fun h => by cases h) hm'
              · ftactic =>
                  have hsat_f : sat_b = false := by assumption
                  have hdrop0 : drop_b ≠ 0xFFFFFFFF#32 →
                      (cnfOfClauses F_cur).EntailsClause
                        (cnfClause ((arenaClauseLits vss.arena cref.toNat).filter
                          (· != drop_b.toNat))) ∧ drop_b.toNat < 2 * hs.cur_vars.toNat :=
                    fun hne =>
                      let ⟨hlt_d, hff_d⟩ := hfd hsat_f hne
                      ⟨cc_drop_false_entails hw_s hfr_s.cur_level_zero hent_C hlt_d hff_d, hlt_d⟩
                  let JmSt := Bool × BitVec 32 × BitVec 32 × FullHdr × ArrVals
                  let JmInv : JmSt → Mem 64 → Prop := fun (sub_b, drop_f, _, hf, vsf) mj =>
                    CcStateOk F0 F_cur h0 refs0 hf vsf ∧
                    arenaHdr vsf.arena cref.toNat = arenaHdr vss.arena cref.toNat ∧
                    arenaClauseSize vsf.arena cref.toNat = arenaClauseSize vss.arena cref.toNat ∧
                    arenaClauseLits vsf.arena cref.toNat = arenaClauseLits vss.arena cref.toNat ∧
                    arenaClauseGarb vsf.arena cref.toNat = false ∧
                    (sub_b = false → drop_f ≠ 0xFFFFFFFF#32 →
                      (cnfOfClauses F_cur).EntailsClause
                        (cnfClause ((arenaClauseLits vss.arena cref.toNat).filter
                          (· != drop_f.toNat))) ∧ drop_f.toNat < 2 * hs.cur_vars.toNat) ∧
                    CcMem F hp hf vsf R mj
                  refine wp_join_state (ts := [i32, i32, .bool]) (α := JmSt)
                    (fun x => (x.2.1, x.2.2.1, x.1, ())) JmInv ?_ ?_
                  · rintro _ ⟨sub_b, drop_f, _, hf, vsf⟩ mj
                      ⟨hokf, hhdr_eq, hsz_eq, hlits_eq, hng_f, hdrop_ent, hmj⟩
                    rw [Blocks.get_here]; dsimp only
                    have hfr_f := hokf.1; have hb_f := hokf.2.1; have hlen_f := hokf.2.2.1
                    have hcfg_f : h0.CfgEq hf := hfr_f.hdr.cfg
                    have href_f : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat := by
                      rw [hokf.2.2.2.2.2.2]; exact href0
                    have hhdr_f : hdr = arenaHdr vsf.arena cref.toNat := hhdrs.trans hhdr_eq.symm
                    have hsz_f : arenaClauseSize vsf.arena cref.toNat = sz.toNat :=
                      hsz_eq.trans hszs
                    have har_len_f : vsf.arena.length = hf.arena_cap.toNat :=
                      hlen_f .arena (by decide)
                    have hvals_len_f : vsf.values.length = 2 * hf.max_vars.toNat :=
                      hlen_f .values (by decide)
                    have hfl_len_f : vsf.flags.length = hf.max_vars.toNat :=
                      hlen_f .flags (by decide)
                    have hcv_fs : hf.cur_vars = hs.cur_vars :=
                      hfr_f.hdr.cur_vars.trans hfr_s.hdr.cur_vars.symm
                    replace hmj := cc_carve_body hcfg_f hmj
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          let ag' := hf.arena_garbage + 3#64 + sz.setWidth 64
                          let fsc' := hf.fwd_sub_cnt + 1#64
                          let h_g := (hf.set_arena_garbage ag').set_fwd_sub_cnt fsc'
                          let ar_g := vsf.arena.set cref.toNat (hdr ||| 0x00080000#32)
                          let vs_g := { vsf with arena := ar_g }
                          have hok_g := cc_mark_garb_ok (ag' := ag') (fsc' := fsc') hokf href_f
                            hhdr_f
                          rw [show hf.flags = h0.flags from congrArg FullHdrCfg.flags hcfg_f]
                          refine cc_mark_elim_wp Γ F hokf href_f hng_f hsz_f hok_g
                            (fun i hi => List.getElem?_set_ne hi.symm) (by
                              refine cc_uncarve_body_mod (vs := vsf) hcfg_f
                                (fun a ha => by
                                  cases a <;> first | rfl | exact absurd (by decide) ha) ?_
                              unfold CcBodyMem
                              rw [← hF hp hf h_g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
                              framecalc)
                            fun fl' m' hfl' hm' =>
                              hQ' true h_g { vs_g with flags := fl' } m'
                                (cc_set_flags_ok hok_g hfl') (fun h => by cases h) hm'
                      · ftactic =>
                          exact hQ' true hf vsf mj hokf (fun h => by cases h)
                            (cc_uncarve_body hcfg_f hmj)
                      · ftactic =>
                          obtain ⟨hent_drop, hdrop_lt⟩ := hdrop_ent (by assumption) (by assumption)
                          refine cc_strengthen_wp Γ F hF hUnw hUnit hFlush hAddBin hokf hdm0 hsz3
                            href_f hng_f hsz_f hhdr_f (by rw [hcv_fs]; exact hdrop_lt)
                            (by rw [hlits_eq]; exact hent_drop) (cc_uncarve_body hcfg_f hmj) hQ'
                            (fun hdr' sz' h' vs' m' hlt hge hok' hhdr' hsz' hng' hm' =>
                              hLoop (hdr', sz', h', vs') m' (by dsimp only; exact hlt)
                                ⟨hge, hok', hhdr', hsz', hng', hm'⟩)
                  · intro _ hJm
                    exact cc_mark_scan_wp Γ F hF hScan hoks hdm0 hsz3 href_s hngs hszs
                      (cc_uncarve_body hcfg_s hms) hdrop0
                      (fun sub_b drop_f unk_f hf vsf mf h1 h2 h3 h4 h5 h6 h7 =>
                        hJm (sub_b, drop_f, unk_f, hf, vsf) mf ⟨h1, h2, h3, h4, h5, h6, h7⟩)
          · rintro _ _ ⟨drop_i, i⟩ mi hBi hLi ⟨rfl, hi_le, hdrop_ok⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hi_lt : i.toNat < sz.toNat := by assumption
                  obtain ⟨_, hcri, _, _, hli_lt⟩ :=
                    cc_lit_at hal_s hw_s.arena href_s hngs hszs hi_lt
                  let li := vss.arena[cref.toNat + i.toNat + 3]'hcri
                  have hli_v : li.toNat < vss.values.length := by
                    dsimp only [li]; have := hb_s.cur_vars_le; omega
                  have hi1 := cc_add1_bv32 (i := i) (by omega)
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hBi (true, drop_i, i) mi ⟨rfl, fun h => by cases h⟩
                    · ftactic =>
                        refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun d => (d, ()))
                          FalseDrop ?_ ?_
                        · intro _ drop' hdrop'
                          rw [Blocks.get_here]; dsimp only
                          sym => fsteps_nogrp; ftactic =>
                            exact hLi (drop', i + 1#32) mi (by dsimp only; omega)
                              ⟨rfl, by omega, hdrop'⟩
                        · intro _ hJd
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hv_dom := hw_s.vals_domain li.toNat hli_lt
                                have hv_ff : vss.values[li.toNat]?.getD 0#8 = 0xFF#8 := by
                                  have hlt0 : ((vss.values[li.toNat]'hli_v).signExtend 32).slt
                                      0#32 = true := by assumption
                                  rw [List.getElem?_eq_getElem hli_v, Option.getD_some] at hv_dom ⊢
                                  exact fwd_bv8_dom_neg_slt hv_dom hlt0
                                exact fun _ => ⟨hli_lt, hv_ff⟩
                            · ftactic => exact hdrop_ok
                            · ftactic => exact hdrop_ok
              · ftactic => exact hBi (false, drop_i, i) mi ⟨rfl, fun _ => hdrop_ok⟩
          · intro _ _ _ hLi
            sym => fsteps_nogrp; ftactic =>
              exact hLi (0xFFFFFFFF#32, 0#32) ms ⟨rfl, Nat.zero_le _, fun h => absurd rfl h⟩

/-- Unframed small-footprint WP soundness proof for `kissat_forward_check_clause`. -/
public theorem kissat_forward_check_clause_wp (Γ : Env)
    (hScan : Γ.Has "kissat_forward_scan_literal" forwardScanLiteralSpec)
    (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hFlush : Γ.Has "kissat_dense_flush_units" denseFlushUnitsSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec) :
    ∀ a m Q X, forwardCheckClauseSpec a m Q X →
      Func.wp Γ kissat_forward_check_clause_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hlm, hnd, hl0, hdm, href, hm, hQ⟩
  exact kissat_forward_check_clause_wp_framed Γ fwdEmpFrame fwdEmpFrame_ok
    (forwardScanLiteralSpecWith_emp_of_spec hScan) hUnw
    (assignUnitSpecWith_emp_of_spec hUnit)
    (denseFlushUnitsSpecWithFwd_emp_of_spec hFlush)
    (addBinTopSpecWith_emp_of_spec hAddBin)
    (hp, cref, ()) m Q X
    ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hlm, hnd, hl0, hdm, href,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun ok h' vs' m' hfr hb' hlen' hw' hlm' hnd' hrefs' huns hm' =>
        hQ ok h' vs' m' hfr hb' hlen' hw' hlm' hnd' hrefs' huns
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
