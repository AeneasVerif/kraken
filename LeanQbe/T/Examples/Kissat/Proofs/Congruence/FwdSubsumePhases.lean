/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_forward_subsume
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# Forward Subsumption Sub-Loop WP Lemmas, Part 1 (`Proofs.Congruence.FwdSubsumePhases`)

FrameCalc V2 WP proofs for `fs_last_irred`, `fs_finish_dense_prop`, `fs_clear_lm`,
`fs_mch_init`, `fs_find_fast`, `fs_reduce_k`, and `fs_pass1_k`.
Zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Clause

/-! ## 1. Last-Irredundant Scan & Dense-Propagate Tail -/

@[expose] public def fs_last_irred_expr {V : Ty → Type} {L : List Ty → Type}
    (h pArena : V i64) (kExit : Tup V [i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64]]) (fun Jex => .cons kExit .nil) fun Jex =>
  .group (sig := [[i64, i64]]) (fun Jp => .cons (fun pp =>
    .let_ ⟨.add i64, (.var h, (.imm 48, ()))⟩ fun pa => .load i64 (.var pa.1) fun alen =>
    .let_ ⟨.cmp .ult i64, (.var pp.2.1, (.var alen, ()))⟩ fun pc => .jnz (.var pc.1)
      (.let_ ⟨.mul i64, (.var pp.2.1, (.imm 4, ()))⟩ fun p1 =>
       .let_ ⟨.add i64, (.var pArena, (.var p1.1, ()))⟩ fun p2 =>
       .load i32 (.var p2.1) fun hdr =>
       .group (sig := [[i64]]) (fun Jli => .cons (fun pli =>
          .let_ ⟨.trunc 64 32, (.var pp.2.1, ())⟩ fun p32 =>
          .call "kissat_arena_next" (as := [i64, i32]) (bs := [i32])
            (Arg.var h, (Arg.var p32.1, ())) fun pnp32 =>
          .let_ ⟨.zext 32 64, (.var pnp32.1, ())⟩ fun np =>
          .let_ ⟨.cmp .ule i64, (.var np.1, (.var pp.2.1, ()))⟩ fun pbr =>
          .jnz (.var pbr.1) (.jump Jex.1 (.var pli.1, (.var pp.2.1, ())))
            (.jump Jp.1 (.var pli.1, (.var np.1, ())))) .nil) fun Jli =>
       .let_ ⟨.or i32, (.imm 524288, (.imm 4194304, ()))⟩ fun pm =>
       .let_ ⟨.and i32, (.var hdr, (.var pm.1, ()))⟩ fun pand =>
       .let_ ⟨.cmp .eq i32, (.var pand.1, (.imm 0, ()))⟩ fun peq =>
       .jnz (.var peq.1) (.jump Jli.1 (.var pp.2.1, ())) (.jump Jli.1 (.var pp.1, ())))
      (.jump Jex.1 (.var pp.1, (.var pp.2.1, ())))) .nil)
  fun Jp => .jump Jp.1 (.imm 18446744073709551615, (.imm 0, ()))

public theorem fs_last_irred_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64} {hp : BitVec 64}
    {kExit : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m0)
    (hk : ∀ (last_irred p_f : Val i64), wp Γ Q X (kExit (last_irred, p_f, ())) m0) :
    wp Γ Q X (fs_last_irred_expr hp h.arena kExit) m0 := by
  have hac := hst.core.bounds.arena_cap_lt; unfold dimacsBound at hac
  have har_le := hst.core.bounds.arena_len_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have har_ok := cg_arenaOk_of_dense hst.core.bounds har_len
  rw [fs_carve_arena] at hm0
  let R' := ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vs ⋆ R
  have hm0' : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ R') m0 := by
    dsimp only [R']; framecalc
  clear hm0
  unfold fs_last_irred_expr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64, i64]) (fun _ m => m = m0)
        (fun _ ⟨li, pf, ⟨⟩⟩ m hm => by subst hm; sym => fsteps; ftactic => exact hk li pf) ?_
      intro Jex hJex
      refine wp_loop_inv (ts := [i64, i64])
        (fun (_li, p, ()) m => m = m0 ∧ p.toNat ≤ h.arena_len.toNat ∧
          (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat))
        (fun (_, p, ()) _ => h.arena_len.toNat - p.toNat)
        (fun Jp hJp => by
          have h0_mem : 0 = h.arena_len.toNat ∨ 0 ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
            (Nat.eq_zero_or_pos h.arena_len.toNat).elim (fun hz => Or.inl hz.symm)
              (fun hpos => Or.inr (cg_arenaClauseRefs_zero_mem hst.core.witness.arena hpos))
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨rfl, Nat.zero_le _, h0_mem⟩)
        (fun Jp (li, p, ()) mp ⟨hmp, hp_le, hp_mem⟩ ihp => ?_)
      rw [hmp]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hp_lt_bv : p < h.arena_len := by assumption
            have hp_lt : p.toNat < h.arena_len.toNat := hp_lt_bv
            have hp_lt32 : p.toNat < 2 ^ 32 := by omega
            have hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
              hp_mem.resolve_left (by omega)
            have hp_arr : p.toNat < vs.arena.length := by omega
            refine wp_join_group (ts := [i64]) (fun _ m => m = m0)
              (fun _ ⟨li', ⟨⟩⟩ m hm => by
                subst hm
                have hp_32n : (p.setWidth 32).toNat = p.toNat := by
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hp_lt32]
                have hp_wf := hst.core.witness.arena.refs_wf p.toNat hp_ref
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hNext
                    refine ⟨h, vs.arena, _, har_ok, hm0', ?_⟩
                    let np_nat := arenaNextOff vs.arena h.arena_len.toNat p.toNat
                    have hnp_bds : p.toNat < np_nat ∧ np_nat ≤ h.arena_len.toNat := by
                      dsimp only [np_nat]
                      exact ⟨by have := hp_wf.2.1; have := hp_wf.2.2.1; omega, hp_wf.2.2.2.1⟩
                    let np32 := BitVec.ofNat 32
                      (arenaNextOff vs.arena h.arena_len.toNat (p.setWidth 32).toNat)
                    have hnp32_n : np32.toNat = np_nat := by
                      dsimp only [np32, np_nat]
                      rw [hp_32n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    have hnp_n : (np32.setWidth 64).toNat = np_nat := by
                      rw [BitVec.toNat_setWidth, hnp32_n,
                        Nat.mod_eq_of_lt (by omega : np_nat < 2 ^ 64)]
                    have hnp_mem : np_nat = h.arena_len.toNat ∨
                        np_nat ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
                      cg_arenaClauseRefs_next_or_end hst.core.witness.arena hp_ref
                    sym =>
                      fsteps_nogrp
                      · ftactic => dsimp only [np32] at hnp_n; rw [hnp_n]; omega
                      · ftactic =>
                          dsimp only [np32] at hnp_n
                          exact ⟨rfl, by rw [hnp_n]; exact hnp_bds.2,
                            by rw [hnp_n]; exact hnp_mem⟩)
              (fun Jli hJli => by
                sym =>
                  fsteps_nogrp
                  · ftactic => rfl
                  · ftactic => rfl)
        · ftactic => exact rfl

@[expose] public def fs_finish_dense_prop_expr {V : Ty → Type} {L : List Ty → Type}
    (h : V i64) : Expr V L [i64] :=
  .group (sig := [[]]) (fun Jscf => .cons (fun _ =>
     .group (sig := [[i64]]) (fun Jr => .cons (fun r => .ret (.var r.1, ())) .nil) fun Jr =>
     .let_ ⟨.add i64, (.var h, (.imm 1024, ()))⟩ fun pa => .load i64 (.var pa.1) fun ldi =>
     .let_ ⟨.cmp .ne i64, (.var ldi, (.imm 0, ()))⟩ fun pb =>
     .jnz (.var pb.1) (.jump Jr.1 (.imm 20, ())) (.jump Jr.1 (.imm 1, ()))) .nil) fun Jscf =>
  .let_ ⟨.add i64, (.var h, (.imm 152, ()))⟩ fun p1 => .load i64 (.var p1.1) fun pr =>
  .let_ ⟨.add i64, (.var h, (.imm 144, ()))⟩ fun p2 => .load i64 (.var p2.1) fun te =>
  .let_ ⟨.cmp .ult i64, (.var pr, (.var te, ()))⟩ fun pc => .jnz (.var pc.1)
    (.call "kissat_dense_propagate" (as := [i64]) (bs := [.bool]) (Arg.var h, ()) fun ok =>
     .jnz (.var ok.1) (.jump Jscf.1 ()) (.ret (.imm 20, ())))
    (.jump Jscf.1 ())

public theorem fs_finish_dense_prop_wp (Γ : Env)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64} {hp : BitVec 64}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (htail : FwdArenaTail h0 vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fs_finish_dense_prop_expr hp) m := by
  unfold fs_finish_dense_prop_expr
  let PropPost : Mem 64 → Prop := fun mf => ∃ hf vsf,
    CongCoreState F0 F_cur congFwdSubsumeArrs h0 hf vs0 vsf ∧
    FwdArenaTail h0 vs0 vsf ∧
    CongLitMarksClear hf.max_vars.toNat vsf.lit_mark ∧
    (Eq (hf.At hp) ⋆ ArrSet hf congFwdSubsumeArrs vsf ⋆ R) mf
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0 PropPost ?_ ?_
      · rintro _ mf ⟨hf, vsf, hstf, htailf, hlmf, hmf⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [i64])
              (fun (r, ()) mr => mr = mf ∧ (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat))
              (fun _ ⟨r, ⟨⟩⟩ mr ⟨hmr, hr_dom, huns⟩ => by
                subst hmr
                sym => fsteps; ftactic => exact hQ r hf vsf mr hstf htailf hlmf hr_dom huns hmf)
              (fun Jr hJr => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact ⟨rfl, Or.inr rfl, fun _ =>
                        cg_unsat_of_inconsistent hstf.core.witness (by assumption)⟩
                  · ftactic => exact ⟨rfl, Or.inl rfl, fun h => by cases h⟩)
      · intro Jscf hJscf
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hm_dp : (Eq (h.At hp) ⋆ ArrSet h densePropArrs vs ⋆
                  (ArrSet h (congFwdSubsumeArrs.filter (· ∉ densePropArrs)) vs ⋆ R)) m := by
                rw [fs_carve_denseProp] at hm; exact sep_cast hm (by ac_rfl)
              refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hDenseProp
              refine ⟨h, F0, F_cur, vs, _, hst.core.bounds,
                fun a ha => hst.arr_lens a (densePropArrs_sub_fwdSubsume ha),
                cg_coreDense_to_level0 hst.core, hst.core.nodup, hst.core.dense_nonzero,
                hm_dp, ?_⟩
              intro dp_ok hd vsd_raw md hd_frame hdb_d hlen_dp hlw_d hnodup_d hte_le
                _hdp_ok hdp_false hmd
              let vsd := cgOverlay densePropArrs vsd_raw vs
              have hst_d := cg_coreState_of_denseProp hst hd_frame hdb_d hlen_dp hlw_d
                hnodup_d hte_le
              have htail_d : FwdArenaTail h0 vs0 vsd := fun idx hidx => by
                have har_e : vsd.arena = vsd_raw.arena :=
                  cgOverlay_mem (a := .arena) (by decide)
                rw [har_e]
                exact (hd_frame.arena_tail idx (hst.hdr.arena_len.symm ▸ hidx)).trans
                  (htail idx hidx)
              have hlm_d : CongLitMarksClear hd.max_vars.toNat vsd.lit_mark := by
                have hmv : hd.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hd_frame.hdr.cfg
                have hlme : vsd.lit_mark = vs.lit_mark :=
                  cgOverlay_not_mem (a := .lit_mark) (by decide)
                rw [hmv, hlme]; exact hlm
              have hmd_pack : (Eq (hd.At hp) ⋆ ArrSet hd congFwdSubsumeArrs vsd ⋆ R) md := by
                have hrest : ArrSet h (congFwdSubsumeArrs.filter (· ∉ densePropArrs)) vs =
                    ArrSet hd (congFwdSubsumeArrs.filter (· ∉ densePropArrs)) vs :=
                  ArrSet.congr_hdr hd_frame.hdr.cfg
                rw [cgOverlay_arrSet densePropArrs_sub_fwdSubsume congFwdSubsumeArrs_nodup
                  (by decide), ← hrest]
                exact sep_cast hmd (by ac_rfl)
              clear hm hm_dp hmd
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨hd, vsd, hst_d, htail_d, hlm_d, hmd_pack⟩
                · ftactic =>
                    have hfail := hdp_false (by assumption)
                    exact hQ 20#64 hd vsd md hst_d htail_d hlm_d (Or.inr rfl)
                      (fun _ => hfail.1) hmd_pack
          · ftactic => exact ⟨h, vs, hst, htail, hlm, hm⟩

/-! ## 2. Literal-Mark Clear & Match-Init Loops -/

@[expose] public def fs_clear_lm_expr {V : Ty → Type} {L : List Ty → Type}
    (pLitMark pTmp : V i64) (msz : V i32) (kExit : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i32]]) (fun Js => .cons (fun p =>
    .let_ ⟨.cmp .ult i32, (.var p.1, (.var msz, ()))⟩ fun p_cmp =>
    .jnz (.var p_cmp.1)
      (.let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p1 =>
       .let_ ⟨.mul i64, (.var p1.1, (.imm 4, ()))⟩ fun p2 =>
       .let_ ⟨.add i64, (.var pTmp, (.var p2.1, ()))⟩ fun p3 => .load i32 (.var p3.1) fun ld =>
       .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p4 =>
       .let_ ⟨.add i64, (.var pLitMark, (.var p4.1, ()))⟩ fun p5 =>
       .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p6 =>
       .store (t := i8) (.var p6.1) (.var p5.1)
         (.let_ ⟨.add i32, (.var p.1, (.imm 1, ()))⟩ fun p7 => .jump Js.1 (.var p7.1, ())))
      kExit) .nil) (fun Js => .jump Js.1 (.imm 0, ()))

public theorem fs_clear_lm_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m_in : Mem 64} {hp : BitVec 64} {msz : Val i32} {kExit : Expr Val Cont [i64]}
    (hst0 : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hm_in : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m_in)
    (hmsz_cv : msz.toNat ≤ h.cur_vars.toNat)
    (hmk0 : FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat vs.tmp_lits vs.lit_mark)
    (hk : ∀ (lm' : List (BitVec 8)) (mc : Mem 64),
      let vs' := vs.set .lit_mark lm'
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs' →
      CongLitMarksClear h.max_vars.toNat lm' →
      (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs' ⋆ R) mc → wp Γ Q X kExit mc) :
    wp Γ Q X (fs_clear_lm_expr h.lit_mark h.tmp_lits msz kExit) m_in := by
  have hmx := hst0.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := hst0.core.bounds.cur_vars_le
  have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hst0.arr_lens .tmp_lits (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hst0.arr_lens .lit_mark (by decide)
  rw [fs_carve_clearLm] at hm_in
  let R' := ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits, .lit_mark])) vs ⋆ R
  have hm_in' : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.lit_mark vs.lit_mark ⋆ R') m_in := by
    dsimp only [R']; framecalc
  clear hm_in
  unfold fs_clear_lm_expr
  refine wp_loop_inv (ts := [i32])
    (fun (kc, ()) mc => ∃ lm : List (BitVec 8), kc.toNat ≤ msz.toNat ∧
      lm.length = 2 * h.max_vars.toNat ∧
      (∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 = 0#8 ∨
        (∃ j, kc.toNat ≤ j ∧ j < msz.toNat ∧
          (vs.tmp_lits[j]?.getD 0#32).toNat = l ∧ l < 2 * h.cur_vars.toNat)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i8) h.lit_mark lm ⋆ R') mc)
    (fun (kc, ()) _ => msz.toNat - kc.toNat)
    (fun Jc hJc => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨vs.lit_mark, Nat.zero_le _, hlm_len, fsMarkOk_clear_zero hmk0, hm_in'⟩)
    (fun Jc (kc, ()) mc ⟨lm, hkc_le, hlml, hlmc, hmc⟩ ihc => ?_)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hkc_lt_bv : kc < msz := by assumption
        have hkc_lt : kc.toNat < msz.toNat := hkc_lt_bv
        have hkc1 : (kc + 1).toNat = kc.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hkc_arr : kc.toNat < vs.tmp_lits.length := by omega
        let rk := vs.tmp_lits[kc.toNat]'hkc_arr
        have hrk_lt : rk.toNat < 2 * h.cur_vars.toNat := by
          have h1 := hmk0.1 kc.toNat hkc_lt
          rwa [List.getElem?_eq_getElem hkc_arr, Option.getD_some] at h1
        have hrk_arr : rk.toNat < lm.length := by omega
        have hkc_z : (kc.setWidth 64).toNat = kc.toNat := BitVec.toNat_setWidth_of_le (by omega)
        have hlmc' := fs_lm_clear_step hkc_lt hkc_arr hrk_arr hlmc
        sym =>
          fsteps_nogrp
          · ftactic => rw [hkc1]; omega
          · ftactic =>
              refine ⟨lm.set rk.toNat 0#8, by omega, by rw [List.length_set]; exact hlml,
                by rw [hkc1]; exact hlmc', ?_⟩
              dsimp only [rk]; framecalc
    · ftactic =>
        have hkc_lt : ¬ (kc < msz) := by assumption
        have hkc_eq : kc.toNat = msz.toNat := by
          rw [BitVec.lt_def] at hkc_lt; omega
        have hclr := fsMarkOk_clear_done (hkc_eq ▸ hlmc)
        let vs' := vs.set .lit_mark lm
        have hst' := fs_coreState_set_arr hst0 (a := .lit_mark) (xs := lm) (by decide) hlml
        have hrest : ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits, .lit_mark])) vs' =
            ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits, .lit_mark])) vs :=
          ArrSet.congr_vals fun a ha => by
            have hf := (List.mem_filter.mp ha).2
            simp only [decide_eq_true_eq] at hf
            exact ArrVals.get_set_ne vs (fun (he : a = .lit_mark) => hf (by subst he; decide)) lm
        have hm_out : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs' ⋆ R) mc := by
          rw [fs_carve_clearLm h vs', hrest]
          have htmp_eq : vs'.tmp_lits = vs.tmp_lits := rfl
          have hlm_eq : vs'.lit_mark = lm := rfl
          rw [htmp_eq, hlm_eq]
          dsimp only [R'] at hmc; framecalc
        exact hk lm mc hst' hclr hm_out

@[expose] public def fs_mch_init_expr {V : Ty → Type} {L : List Ty → Type}
    (pMinClr pFlags pRepr cv64 : V i64) (kExit : Tup V [i64, .bool] → Expr V L [i64]) :
    Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Ji => .cons (fun p =>
    .let_ ⟨.cmp .ult i64, (.var p.1, (.var cv64, ()))⟩ fun p_lt =>
    .jnz (.var p_lt.1)
      (.let_ ⟨.mul i64, (.var p.1, (.imm 4, ()))⟩ fun p2 =>
       .let_ ⟨.add i64, (.var pMinClr, (.var p2.1, ()))⟩ fun p3 =>
       .store (t := i32) (.imm 0) (.var p3.1)
         (.let_ ⟨.add i64, (.var p.1, (.imm 1, ()))⟩ fun pi1 => .jump Ji.1 (.var pi1.1, ())))
      (.group (sig := [[i64, .bool]]) (fun Jm => .cons (fun pm =>
         .let_ ⟨.cmp .ult i64, (.var pm.1, (.var cv64, ()))⟩ fun pm_lt =>
         .jnz (.var pm_lt.1)
           (.group (sig := [[.bool]]) (fun Jhm => .cons (fun phm =>
              .let_ ⟨.add i64, (.var pm.1, (.imm 1, ()))⟩ fun pm1 =>
              .jump Jm.1 (.var pm1.1, (.var phm.1, ()))) .nil) fun Jhm =>
            .let_ ⟨.mul i64, (.var pm.1, (.imm 4, ()))⟩ fun pm_off =>
            .let_ ⟨.add i64, (.var pFlags, (.var pm_off.1, ()))⟩ fun pm_ptr =>
            .load i32 (.var pm_ptr.1) fun ldf =>
            .let_ ⟨.and i32, (.var ldf, (.imm 1, ()))⟩ fun pm_and =>
            .let_ ⟨.cmp .ne i32, (.var pm_and.1, (.imm 0, ()))⟩ fun pm_ne =>
            .jnz (.var pm_ne.1)
              (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p_s1 =>
               .let_ ⟨.shl i64, (.var pm.1, (.var p_s1.1, ()))⟩ fun p_sh =>
               .let_ ⟨.trunc 64 32, (.var p_sh.1, ())⟩ fun p_lit =>
               .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
                 (Arg.var pRepr, (Arg.var p_lit.1, ())) fun p_rr =>
               .group (sig := [[.bool]]) (fun Jhm2 => .cons (fun phm2 =>
                  .jump Jhm.1 (.var phm2.1, ())) .nil) fun Jhm2 =>
                .let_ ⟨.cmp .ne i32, (.var p_rr.1, (.var p_lit.1, ()))⟩ fun p_neq =>
                .jnz (.var p_neq.1)
                  (.let_ ⟨.mul i64, (.var pm.1, (.imm 4, ()))⟩ fun q1 =>
                   .let_ ⟨.add i64, (.var pMinClr, (.var q1.1, ()))⟩ fun q2 =>
                   .store (t := i32) (.imm 1) (.var q2.1)
                     (.let_ ⟨.lshr i32, (.var p_rr.1, (.imm 1, ()))⟩ fun q3 =>
                      .let_ ⟨.zext 32 64, (.var q3.1, ())⟩ fun q4 =>
                      .let_ ⟨.mul i64, (.var q4.1, (.imm 4, ()))⟩ fun q5 =>
                      .let_ ⟨.add i64, (.var pMinClr, (.var q5.1, ()))⟩ fun q6 =>
                      .store (t := i32) (.imm 1) (.var q6.1) (.jump Jhm2.1 (.imm true, ()))))
                  (.jump Jhm2.1 (.var pm.2.1, ())))
              (.jump Jhm.1 (.var pm.2.1, ())))
           (kExit pm)) .nil) fun Jm => .jump Jm.1 (.imm 0, (.imm false, ())))) .nil)
  fun Ji => .jump Ji.1 (.imm 0, ())

public theorem fs_mch_init_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64} {hp : BitVec 64}
    {kExit : Tup Val [i64, .bool] → Expr Val Cont [i64]}
    (hst0 : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m0)
    (hk : ∀ (i2 : Val i64) (hmch : Bool) (vs2 : ArrVals) (m2 : Mem 64),
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs2 →
      vs2.arena = vs.arena → vs2.values = vs.values → vs2.tmp_lits = vs.tmp_lits →
      vs2.lit_mark = vs.lit_mark → vs2.scratch_buf = vs.scratch_buf →
      vs2.watch_vec = vs.watch_vec → vs2.watch_stk = vs.watch_stk →
      vs2.work_stk2 = vs.work_stk2 →
      (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs2 ⋆ R) m2 →
      wp Γ Q X (kExit (i2, hmch, ())) m2) :
    wp Γ Q X (fs_mch_init_expr h.min_clr h.flags h.repr h.cur_vars kExit) m0 := by
  have hmx := hst0.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := hst0.core.bounds.cur_vars_le
  have hmc_len : vs.min_clr.length = h.max_vars.toNat := hst0.arr_lens .min_clr (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hst0.arr_lens .flags (by decide)
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hst0.arr_lens .repr (by decide)
  rw [fs_carve_mchInit] at hm0
  let R' := ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.min_clr, .flags, .repr])) vs ⋆ R
  have hm0' : (Eq (h.At hp) ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆ R') m0 := by
    dsimp only [R']; framecalc
  clear hm0
  unfold fs_mch_init_expr
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) mi => ∃ mc : List (BitVec 32), i.toNat ≤ h.cur_vars.toNat ∧
      mc.length = h.max_vars.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.min_clr mc ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.repr vs.repr ⋆ R') mi)
    (fun (i, ()) _ => h.cur_vars.toNat - i.toNat)
    (fun J0 hJ0 => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨vs.min_clr, Nat.zero_le _, hmc_len, hm0'⟩)
    (fun J0 (i, ()) mi ⟨mc, hi_le, hmcl, hmi⟩ ihi => ?_)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hi_lt_bv : i < h.cur_vars := by assumption
        have hi_lt : i.toNat < h.cur_vars.toNat := hi_lt_bv
        have hi1 : (i + 1).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        rw [hi1]; omega
    · ftactic =>
        have hi_lt_bv : i < h.cur_vars := by assumption
        have hi_lt : i.toNat < h.cur_vars.toNat := hi_lt_bv
        have hi1 : (i + 1).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        exact ⟨mc.set i.toNat 0#32, by rw [hi1]; omega, by simp [hmcl], by framecalc⟩
    · ftactic =>
        clear J0 hi_le ihi hm0'
        refine wp_loop_inv (ts := [i64, .bool])
          (fun (i2, _hmch, ()) mi2 => ∃ (mc2 repr2 : List (BitVec 32)),
            i2.toNat ≤ h.cur_vars.toNat ∧ mc2.length = h.max_vars.toNat ∧
            repr2.length = 2 * h.max_vars.toNat ∧
            CongReprInv F_cur (2 * h.cur_vars.toNat) repr2 ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.min_clr mc2 ⋆ array (t := i32) h.flags vs.flags ⋆
              array (t := i32) h.repr repr2 ⋆ R') mi2)
          (fun (i2, _, ()) _ => h.cur_vars.toNat - i2.toNat)
          (fun Jm hJm => by
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ⟨mc, vs.repr, Nat.zero_le _, hmcl, hrp_len, hst0.repr_inv, hmi⟩)
          (fun Jm (i2, hmch, ()) mi2 ⟨mc2, repr2, hi2_le, hmc2l, hrp2l, hrepr2, hmi2⟩ ihm => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi2_lt_bv : i2 < h.cur_vars := by assumption
              have hi2_lt : i2.toNat < h.cur_vars.toNat := hi2_lt_bv
              have hi2_1 : (i2 + 1).toNat = i2.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine wp_join_group (ts := [.bool])
                (fun (_hm', ()) mj => ∃ (mcj reprj : List (BitVec 32)),
                  mcj.length = h.max_vars.toNat ∧ reprj.length = 2 * h.max_vars.toNat ∧
                  CongReprInv F_cur (2 * h.cur_vars.toNat) reprj ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.min_clr mcj ⋆
                    array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr reprj ⋆ R') mj)
                (fun _ ⟨hm', ⟨⟩⟩ mj ⟨mcj, reprj, hmcjl, hrpjl, hreprj, hmj⟩ => by
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hi2_1]; omega
                    · ftactic =>
                        exact ⟨mcj, reprj, by rw [hi2_1]; omega, hmcjl, hrpjl, hreprj, hmj⟩)
                (fun Jhm hJhm => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlit_n : (BitVec.setWidth 32 (i2 <<< (1 : Nat))).toNat =
                            2 * i2.toNat := by
                          rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
                            Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hFind
                        refine ⟨F_cur, 2 * h.cur_vars.toNat, repr2,
                          Eq (h.At hp) ⋆ array (t := i32) h.min_clr mc2 ⋆
                            array (t := i32) h.flags vs.flags ⋆ R',
                          hrepr2, by rw [hlit_n]; omega, by framecalc,
                          fun rr repr_r mr hrl_r hrepr_r _ hrr_lt _ hmr => ?_⟩
                        have hmr' : (Eq (h.At hp) ⋆ array (t := i32) h.min_clr mc2 ⋆
                            array (t := i32) h.flags vs.flags ⋆
                            array (t := i32) h.repr repr_r ⋆ R') mr := by framecalc
                        clear hmr
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group (ts := [.bool])
                              (fun (_hm'', ()) mj => ∃ (mcj reprj : List (BitVec 32)),
                                mcj.length = h.max_vars.toNat ∧
                                reprj.length = 2 * h.max_vars.toNat ∧
                                CongReprInv F_cur (2 * h.cur_vars.toNat) reprj ∧
                                (Eq (h.At hp) ⋆ array (t := i32) h.min_clr mcj ⋆
                                  array (t := i32) h.flags vs.flags ⋆
                                  array (t := i32) h.repr reprj ⋆ R') mj)
                              (fun _ ⟨hm'', ⟨⟩⟩ mj hpack => hJhm (hm'', ()) mj hpack)
                              (fun Jhm2 hJhm2 => by
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact ⟨(mc2.set i2.toNat 1#32).set (rr.toNat / 2) 1#32,
                                        repr_r, by simp [hmc2l],
                                        hrl_r.trans hrp2l, hrepr_r, by framecalc⟩
                                  · ftactic =>
                                      exact ⟨mc2, repr_r, hmc2l, hrl_r.trans hrp2l, hrepr_r, hmr'⟩)
                    · ftactic => exact ⟨mc2, repr2, hmc2l, hrp2l, hrepr2, hmi2⟩)
          · ftactic =>
              let vs2 := (vs.set .min_clr mc2).set .repr repr2
              have hst1 := fs_coreState_set_arr hst0 (a := .min_clr) (xs := mc2) (by decide) hmc2l
              have hst2 := fs_coreState_set_repr hst1 hrp2l hrepr2
              have hrest : ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.min_clr, .flags, .repr]))
                  vs2 = ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.min_clr, .flags, .repr]))
                  vs :=
                ArrSet.congr_vals fun a ha => by
                  have hf := (List.mem_filter.mp ha).2
                  simp only [decide_eq_true_eq] at hf
                  have hnr : a ≠ .repr := fun he => hf (by subst he; decide)
                  have hnm : a ≠ .min_clr := fun he => hf (by subst he; decide)
                  dsimp only [vs2]
                  rw [ArrVals.get_set_ne _ hnr repr2, ArrVals.get_set_ne _ hnm mc2]
              have hm2 : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs2 ⋆ R) mi2 := by
                rw [fs_carve_mchInit h vs2, hrest]
                have hm_e : vs2.min_clr = mc2 := by dsimp only [vs2]; rfl
                have hf_e : vs2.flags = vs.flags := by dsimp only [vs2]; rfl
                have hr_e : vs2.repr = repr2 := by dsimp only [vs2]; rfl
                rw [hm_e, hf_e, hr_e]; dsimp only [R'] at hmi2; framecalc
              exact hk i2 hmch vs2 mi2 hst2 rfl rfl rfl rfl rfl rfl rfl rfl hm2

/-! ## 3. Clause Reduction Inner Loops (`fs_find_fast_wp`, `fs_reduce_k_wp`, `fs_pass1_k_wp`) -/

@[expose] public def fs_find_fast_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr : V i64) (l : V i32) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i32]]) (fun Jr => .cons (fun r => k r.1) .nil) fun Jr =>
  .let_ ⟨.zext 32 64, (.var l, ())⟩ fun pz =>
  .let_ ⟨.mul i64, (.var pz.1, (.imm 4, ()))⟩ fun pm =>
  .let_ ⟨.add i64, (.var pRepr, (.var pm.1, ()))⟩ fun pa =>
  .load i32 (.var pa.1) fun lr =>
  .let_ ⟨.cmp .eq i32, (.var lr, (.var l, ()))⟩ fun peq =>
  .jnz (.var peq.1)
    (.jump Jr.1 (.var l, ()))
    (.call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
      (Arg.var pRepr, (Arg.var l, ())) fun rr => .jump Jr.1 (.var rr.1, ()))

public theorem fs_find_fast_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F_cur : List (List Nat)} {cv0 : Nat} {repr_ptr : BitVec 64}
    {repr : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {l : Val i32} {k : Val i32 → Expr Val Cont [i64]}
    (hrepr : CongReprInv F_cur (2 * cv0) repr) (hl_lt : l.toNat < 2 * cv0)
    (hm : (array (t := i32) repr_ptr repr ⋆ R) m)
    (hk : ∀ (r : Val i32) (repr' : List (BitVec 32)) (mr : Mem 64),
      repr'.length = repr.length → CongReprInv F_cur (2 * cv0) repr' →
      r.toNat < 2 * cv0 → LitEquiv (cnfOfClauses F_cur) l.toNat r.toNat →
      (array (t := i32) repr_ptr repr' ⋆ R) mr → wp Γ Q X (k r) mr) :
    wp Γ Q X (fs_find_fast_expr repr_ptr l k) m := by
  have hl_z : (l.setWidth 64).toNat = l.toNat := BitVec.toNat_setWidth_of_le (by omega)
  have hl_repr : l.toNat < repr.length := by have := hrepr.1.1; omega
  unfold fs_find_fast_expr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i32])
        (fun (r, ()) mr => ∃ repr' : List (BitVec 32), repr'.length = repr.length ∧
          CongReprInv F_cur (2 * cv0) repr' ∧ r.toNat < 2 * cv0 ∧
          LitEquiv (cnfOfClauses F_cur) l.toNat r.toNat ∧
          (array (t := i32) repr_ptr repr' ⋆ R) mr)
        (fun _ ⟨r, ⟨⟩⟩ mr ⟨repr', hlen, hrep', hr_lt, heqv, hmr⟩ =>
          hk r repr' mr hlen hrep' hr_lt heqv hmr) ?_
      intro Jr hJr
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨repr, rfl, hrepr, hl_lt, LitEquiv.refl _ _, hm⟩
        · ftactic =>
            refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hFind
            refine ⟨F_cur, 2 * cv0, repr, R, hrepr, hl_lt, hm,
              fun r repr_r mr hrl_r hrepr_r _ hr_lt heqv_lr hmr => ?_⟩
            sym =>
              fsteps_nogrp
              ftactic => exact ⟨repr_r, hrl_r, hrepr_r, hr_lt, heqv_lr, hmr⟩

@[expose] public def fs_reduce_k_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr pArena pVals pLitMark pTmp cv64 : V i64) (cref csz : V i32)
    (Jk2_ex : L [.bool, .bool, .bool, i32, i32]) : Expr V L [i64] :=
  .group (sig := [[i32, i32]]) (fun Jk => .cons (fun p =>
    .let_ ⟨.cmp .ult i32, (.var p.2.1, (.var csz, ()))⟩ fun p_lt =>
    .jnz (.var p_lt.1)
      (.let_ ⟨.zext 32 64, (.var cref, ())⟩ fun p2 =>
       .let_ ⟨.add i64, (.var p2.1, (.imm 3, ()))⟩ fun p3 =>
       .let_ ⟨.zext 32 64, (.var p.2.1, ())⟩ fun p4 =>
       .let_ ⟨.add i64, (.var p3.1, (.var p4.1, ()))⟩ fun p5 =>
       .let_ ⟨.mul i64, (.var p5.1, (.imm 4, ()))⟩ fun p6 =>
       .let_ ⟨.add i64, (.var pArena, (.var p6.1, ()))⟩ fun p7 => .load i32 (.var p7.1) fun l =>
       .let_ ⟨.zext 32 64, (.var l, ())⟩ fun p8 =>
       .let_ ⟨.add i64, (.var pVals, (.var p8.1, ()))⟩ fun p9 => .load i8 (.var p9.1) fun lv =>
       .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p10 =>
       .let_ ⟨.sext 8 32, (.var lv, ())⟩ fun p11 =>
       .let_ ⟨.sext 8 32, (.var p10.1, ())⟩ fun p12 =>
       .let_ ⟨.cmp .sgt i32, (.var p11.1, (.var p12.1, ()))⟩ fun p13 =>
       .jnz (.var p13.1)
         (.jump Jk2_ex (.imm true, (.imm false, (.imm false, (.var p.1, (.var p.2.1, ()))))))
         (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p14 =>
          .let_ ⟨.sext 8 32, (.var lv, ())⟩ fun p15 =>
          .let_ ⟨.sext 8 32, (.var p14.1, ())⟩ fun p16 =>
          .let_ ⟨.cmp .slt i32, (.var p15.1, (.var p16.1, ()))⟩ fun p17 =>
          .jnz (.var p17.1)
            (.let_ ⟨.add i32, (.var p.2.1, (.imm 1, ()))⟩ fun p18 =>
             .jump Jk.1 (.var p.1, (.var p18.1, ())))
            (fs_find_fast_expr pRepr l fun rr =>
             .let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p19 =>
             .let_ ⟨.add i64, (.var pVals, (.var p19.1, ()))⟩ fun p20 =>
             .load i8 (.var p20.1) fun rv =>
             .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p21 =>
             .let_ ⟨.sext 8 32, (.var rv, ())⟩ fun p22 =>
             .let_ ⟨.sext 8 32, (.var p21.1, ())⟩ fun p23 =>
             .let_ ⟨.cmp .sgt i32, (.var p22.1, (.var p23.1, ()))⟩ fun p24 =>
             .jnz (.var p24.1)
               (.jump Jk2_ex (.imm true, (.imm false, (.imm false, (.var p.1, (.var p.2.1, ()))))))
               (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p25 =>
                .let_ ⟨.sext 8 32, (.var rv, ())⟩ fun p26 =>
                .let_ ⟨.sext 8 32, (.var p25.1, ())⟩ fun p27 =>
                .let_ ⟨.cmp .slt i32, (.var p26.1, (.var p27.1, ()))⟩ fun p28 =>
                .jnz (.var p28.1)
                  (.let_ ⟨.add i32, (.var p.2.1, (.imm 1, ()))⟩ fun p29 =>
                   .jump Jk.1 (.var p.1, (.var p29.1, ())))
                  (.let_ ⟨.xor i32, (.var rr, (.imm 1, ()))⟩ fun p29 =>
                   .let_ ⟨.zext 32 64, (.var p29.1, ())⟩ fun p30 =>
                   .let_ ⟨.add i64, (.var pLitMark, (.var p30.1, ()))⟩ fun p31 =>
                   .load i8 (.var p31.1) fun lm1 =>
                   .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p32 =>
                   .let_ ⟨.zext 8 32, (.var lm1, ())⟩ fun p33 =>
                   .let_ ⟨.zext 8 32, (.var p32.1, ())⟩ fun p34 =>
                   .let_ ⟨.cmp .ne i32, (.var p33.1, (.var p34.1, ()))⟩ fun p35 =>
                   .jnz (.var p35.1)
                     (.jump Jk2_ex
                       (.imm false, (.imm true, (.imm false, (.var p.1, (.var p.2.1, ()))))))
                     (.group (sig := [[.bool, i32]]) (fun Jov => .cons (fun p36 =>
                        .let_ ⟨.add i32, (.var p.2.1, (.imm 1, ()))⟩ fun pk1 =>
                        .jump Jk.1 (.var p36.2.1, (.var pk1.1, ()))) .nil) fun Jov =>
                      .let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p36 =>
                      .let_ ⟨.add i64, (.var pLitMark, (.var p36.1, ()))⟩ fun p37 =>
                      .load i8 (.var p37.1) fun lm0 =>
                      .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p38 =>
                      .let_ ⟨.zext 8 32, (.var lm0, ())⟩ fun p39 =>
                      .let_ ⟨.zext 8 32, (.var p38.1, ())⟩ fun p40 =>
                      .let_ ⟨.cmp .eq i32, (.var p39.1, (.var p40.1, ()))⟩ fun p41 =>
                      .jnz (.var p41.1)
                        (.let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p42 =>
                         .let_ ⟨.cmp .ult i64, (.var p42.1, (.var cv64, ()))⟩ fun p43 =>
                         .jnz (.var p43.1)
                           (.let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p44 =>
                            .let_ ⟨.add i64, (.var pLitMark, (.var p44.1, ()))⟩ fun p45 =>
                            .let_ ⟨.trunc 32 8, (.imm 1, ())⟩ fun p46 =>
                            .store (t := i8) (.var p46.1) (.var p45.1)
                              (.let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p47 =>
                               .let_ ⟨.mul i64, (.var p47.1, (.imm 4, ()))⟩ fun p48 =>
                               .let_ ⟨.add i64, (.var pTmp, (.var p48.1, ()))⟩ fun p49 =>
                               .store (t := i32) (.var rr) (.var p49.1)
                                 (.let_ ⟨.add i32, (.var p.1, (.imm 1, ()))⟩ fun pm1 =>
                                  .jump Jov.1 (.imm false, (.var pm1.1, ())))))
                           (.jump Jk2_ex
                             (.imm false, (.imm false, (.imm true, (.var p.1, (.var p.2.1, ())))))))
                        (.jump Jov.1 (.imm false, (.var p.1, ())))))))))
      (.jump Jk2_ex (.imm false, (.imm false, (.imm false, (.var p.1, (.var p.2.1, ()))))))
  ) .nil) (fun Jk => .jump Jk.1 (.imm 0, (.imm 0, ())))

private theorem fs_pack_reduce2 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {hp : BitVec 64}
    {cref csz msz : Val i32} {mk : Mem 64} (sat taut ovf : Bool)
    (hst2 : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (repr_k : List (BitVec 32)) (lm_k : List (BitVec 8)) (tmp_k : List (BitVec 32))
    (hrl : repr_k.length = 2 * h.max_vars.toNat)
    (hrepr_k : CongReprInv F_cur (2 * h.cur_vars.toNat) repr_k)
    (hlml : lm_k.length = 2 * h.max_vars.toNat) (html : tmp_k.length = h.max_vars.toNat)
    (hmsz_cv : msz.toNat ≤ h.cur_vars.toNat)
    (hmk_ok : FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k)
    (hsem : sat = false → taut = false → ovf = false →
      FsRedSem F_cur vs.arena tmp_k cref.toNat csz.toNat msz.toNat)
    (hmk : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr repr_k ⋆
      array (t := i8) h.lit_mark lm_k ⋆ array (t := i32) h.tmp_lits tmp_k ⋆
      ArrSet h (congFwdSubsumeArrs.filter
        (· ∉ [.arena, .values, .repr, .lit_mark, .tmp_lits])) vs ⋆ R) mk) :
    ∃ repr_k' tmp_k' lm_k',
      let vsk := ((vs.set .repr repr_k').set .tmp_lits tmp_k').set .lit_mark lm_k'
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsk ∧
      msz.toNat ≤ h.cur_vars.toNat ∧
      FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k' lm_k' ∧
      (sat = false → taut = false → ovf = false →
        FsRedSem F_cur vs.arena tmp_k' cref.toNat csz.toNat msz.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsk ⋆ R) mk := by
  let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
  have hst_1 := fs_coreState_set_repr hst2 hrl hrepr_k
  have hst_2 := fs_coreState_set_arr hst_1 (a := .tmp_lits) (xs := tmp_k) (by decide) html
  have hst_3 := fs_coreState_set_arr hst_2 (a := .lit_mark) (xs := lm_k) (by decide) hlml
  have hrest : ArrSet h (congFwdSubsumeArrs.filter
        (· ∉ [.arena, .values, .repr, .lit_mark, .tmp_lits])) vsk =
      ArrSet h (congFwdSubsumeArrs.filter
        (· ∉ [.arena, .values, .repr, .lit_mark, .tmp_lits])) vs :=
    ArrSet.congr_vals fun a ha => by
      have hf := (List.mem_filter.mp ha).2
      simp only [decide_eq_true_eq] at hf
      have hnl : a ≠ .lit_mark := fun he => hf (by subst he; decide)
      have hnt : a ≠ .tmp_lits := fun he => hf (by subst he; decide)
      have hnr : a ≠ .repr := fun he => hf (by subst he; decide)
      dsimp only [vsk]
      rw [ArrVals.get_set_ne _ hnl lm_k, ArrVals.get_set_ne _ hnt tmp_k,
        ArrVals.get_set_ne _ hnr repr_k]
  have hmk_out : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsk ⋆ R) mk := by
    rw [fs_carve_reduce2 h vsk, hrest]
    have ha_e : vsk.arena = vs.arena := rfl
    have hv_e : vsk.values = vs.values := rfl
    have hr_e : vsk.repr = repr_k := rfl
    have hl_e : vsk.lit_mark = lm_k := rfl
    have ht_e : vsk.tmp_lits = tmp_k := rfl
    rw [ha_e, hv_e, hr_e, hl_e, ht_e]; framecalc
  exact ⟨repr_k, tmp_k, lm_k, hst_3, hmsz_cv, hmk_ok, hsem, hmk_out⟩

public theorem fs_reduce_k_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m2 : Mem 64} {hp : BitVec 64}
    {cref csz : Val i32} {Jk2_ex : Cont [.bool, .bool, .bool, i32, i32]}
    (hst2 : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hlm2 : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hcsz : arenaClauseSize vs.arena cref.toNat = csz.toNat)
    (hm2 : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m2)
    (hJk2_ex : ∀ (sat taut ovf : Bool) (msz k_r : Val i32) (mk : Mem 64),
      (∃ repr_k tmp_k lm_k,
        let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
        CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsk ∧
        msz.toNat ≤ h.cur_vars.toNat ∧
        FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k ∧
        (sat = false → taut = false → ovf = false →
          FsRedSem F_cur vs.arena tmp_k cref.toNat csz.toNat msz.toNat) ∧
        (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsk ⋆ R) mk) →
      Jk2_ex (sat, taut, ovf, msz, k_r, ()) mk) :
    wp Γ Q X (fs_reduce_k_expr h.repr h.arena h.values h.lit_mark h.tmp_lits h.cur_vars
      cref csz Jk2_ex) m2 := by
  have hmx := hst2.core.bounds.max_vars_lt; have hac := hst2.core.bounds.arena_cap_lt
  unfold dimacsBound at hmx hac
  have hcv_le := hst2.core.bounds.cur_vars_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hst2.arr_lens .arena (by decide)
  have hvl_len : vs.values.length = 2 * h.max_vars.toNat := hst2.arr_lens .values (by decide)
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hst2.arr_lens .repr (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hst2.arr_lens .lit_mark (by decide)
  have htm_len : vs.tmp_lits.length = h.max_vars.toNat := hst2.arr_lens .tmp_lits (by decide)
  have hcr_z : (cref.setWidth 64).toNat = cref.toNat := BitVec.toNat_setWidth_of_le (by omega)
  rw [fs_carve_reduce2] at hm2
  let R' := ArrSet h (congFwdSubsumeArrs.filter
    (· ∉ [.arena, .values, .repr, .lit_mark, .tmp_lits])) vs ⋆ R
  have hm2' : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs.repr ⋆
      array (t := i8) h.lit_mark vs.lit_mark ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆ R') m2 := by
    dsimp only [R']; framecalc
  clear hm2
  unfold fs_reduce_k_expr
  refine wp_loop_inv (ts := [i32, i32])
    (fun (msz, k, ()) mk_in => ∃ repr_k tmp_k lm_k,
      k.toNat ≤ csz.toNat ∧ msz.toNat ≤ h.cur_vars.toNat ∧
      repr_k.length = 2 * h.max_vars.toNat ∧ CongReprInv F_cur (2 * h.cur_vars.toNat) repr_k ∧
      tmp_k.length = h.max_vars.toNat ∧ lm_k.length = 2 * h.max_vars.toNat ∧
      FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k ∧
      FsRedSem F_cur vs.arena tmp_k cref.toNat k.toNat msz.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr repr_k ⋆
        array (t := i8) h.lit_mark lm_k ⋆ array (t := i32) h.tmp_lits tmp_k ⋆ R') mk_in)
    (fun (_, k, ()) _ => csz.toNat - k.toNat)
    (fun Jk hJk => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨vs.repr, vs.tmp_lits, vs.lit_mark, Nat.zero_le _,
            Nat.zero_le _, hrp_len, hst2.repr_inv, htm_len, hlm_len,
            fsMarkOk_empty hlm2, fsRedSem_zero _ _ _ _, hm2'⟩)
    (fun Jk (msz, k, ()) mk_in ⟨repr_k, tmp_k, lm_k, hk_le, hmsz_cv, hrkl, hreprk,
      html, hlml, hmk_in, hsem_in, hmk_in_m⟩ ihk => ?_)
  sym =>
    fstep; fstep; fstep
    · ftactic =>
        have hk_lt_bv : k < csz := by assumption
        have hk_lt : k.toNat < csz.toNat := hk_lt_bv
        have hk1 : (k + 1).toNat = k.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        obtain ⟨hk_arr, hl_lt⟩ := fs_k_lit_lt (p := cref.setWidth 64) har_len hst2.core
          (by rw [hcr_z]; exact hcr_ref) (by rw [hcr_z]; exact hng)
          (by rw [hcr_z]; exact hcsz) hk_lt
        simp only [hcr_z] at hk_arr hl_lt
        let l := vs.arena[cref.toNat + 3 + k.toNat]'hk_arr
        have hl_lt' : (vs.arena[cref.toNat + k.toNat + 3]'(by omega)).toNat <
            2 * h.cur_vars.toNat := by
          simpa only [Nat.add_right_comm] using hl_lt
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine fs_pack_reduce2 true false false hst2 repr_k lm_k tmp_k
                hrkl hreprk hlml html hmsz_cv hmk_in (fun h => Bool.noConfusion h) ?_
              dsimp only [R'] at hmk_in_m; framecalc
          · ftactic => rw [hk1]; omega
          · ftactic =>
              have hlt_v : (vs.values[l.toNat]?.getD 0#8).slt 0#8 = true := by
                rw [List.getElem?_eq_getElem (by dsimp only [l]; omega), Option.getD_some]
                refine fs_bv8_sext32_slt0_true ?_
                have hcmp : (BitVec.signExtend 32
                    vs.values[(vs.arena[cref.toNat + k.toNat + 3]'(by omega)).toNat]).slt 0#32 =
                    true := by assumption
                simpa only [l, Nat.add_right_comm] using hcmp
              have hsem' := fsRedSem_false hst2.core hsem_in hk_arr hl_lt hlt_v
              exact ⟨repr_k, tmp_k, lm_k, by rw [hk1]; omega, hmsz_cv, hrkl, hreprk, html, hlml,
                hmk_in, by rw [hk1]; exact hsem', hmk_in_m⟩
          · ftactic =>
              refine fs_find_fast_wp Γ hFind hreprk hl_lt'
                (R := Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
                  array (t := i8) h.values vs.values ⋆ array (t := i8) h.lit_mark lm_k ⋆
                  array (t := i32) h.tmp_lits tmp_k ⋆ R') ?_
                fun r repr_r mr hrl_r hrepr_r hr_lt heqv_lr hmr => ?_
              · framecalc
              have hmr' : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
                  array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr repr_r ⋆
                  array (t := i8) h.lit_mark lm_k ⋆ array (t := i32) h.tmp_lits tmp_k ⋆ R') mr := by
                framecalc
              clear hmr
              have hr1_lt : (r ^^^ 1).toNat < 2 * h.cur_vars.toNat := by
                have h1 := cg_bv32_xor1_eq_litNeg r
                rw [show (1 : BitVec 32) = 1#32 from rfl, h1, litNeg_eq]; split <;> omega
              have heqv_pk : LitEquiv (cnfOfClauses F_cur) l.toNat r.toNat := by
                simpa only [l, Nat.add_right_comm] using heqv_lr
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine fs_pack_reduce2 true false false hst2 repr_r lm_k tmp_k
                      (hrl_r.trans hrkl) hrepr_r hlml html hmsz_cv hmk_in
                      (fun h => Bool.noConfusion h) ?_
                    dsimp only [R'] at hmr'; framecalc
                · ftactic => rw [hk1]; omega
                · ftactic =>
                    have hr_slt : (vs.values[r.toNat]?.getD 0#8).slt 0#8 = true := by
                      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                      exact fs_bv8_sext32_slt0_true (by assumption)
                    have hsem' := fsRedSem_equiv hst2.core hsem_in hk_arr hr_lt heqv_pk hr_slt
                    exact ⟨repr_r, tmp_k, lm_k, by rw [hk1]; omega, hmsz_cv, hrl_r.trans hrkl,
                      hrepr_r, html, hlml, hmk_in, by rw [hk1]; exact hsem', hmr'⟩
                · ftactic =>
                    refine fs_pack_reduce2 false true false hst2 repr_r lm_k tmp_k
                      (hrl_r.trans hrkl) hrepr_r hlml html hmsz_cv hmk_in
                      (fun _ h => Bool.noConfusion h) ?_
                    dsimp only [R'] at hmr'; framecalc
                · ftactic =>
                    refine wp_join_group (ts := [.bool, i32])
                      (fun (ovf', msz', ()) m1 => ∃ repr_1 tmp_1 lm_1,
                        ovf' = false ∧ msz'.toNat ≤ h.cur_vars.toNat ∧
                        repr_1.length = 2 * h.max_vars.toNat ∧
                        CongReprInv F_cur (2 * h.cur_vars.toNat) repr_1 ∧
                        tmp_1.length = h.max_vars.toNat ∧ lm_1.length = 2 * h.max_vars.toNat ∧
                        FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz'.toNat tmp_1 lm_1 ∧
                        FsRedSem F_cur vs.arena tmp_1 cref.toNat (k.toNat + 1) msz'.toNat ∧
                        (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
                          array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr repr_1 ⋆
                          array (t := i8) h.lit_mark lm_1 ⋆
                          array (t := i32) h.tmp_lits tmp_1 ⋆ R') m1)
                      (fun _ ⟨_, msz', ⟨⟩⟩ m1 ⟨r1, t1, l1, _, hm1, hr1l, hrep1, ht1l, hl1l,
                        hmk1, hsem1, hm1_m⟩ => by
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hk1]; omega
                          · ftactic =>
                              exact ⟨r1, t1, l1, by rw [hk1]; omega, hm1, hr1l, hrep1, ht1l, hl1l,
                                hmk1, by rw [hk1]; exact hsem1, hm1_m⟩) ?_
                    intro Jov hJov
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hmsz_lt_bv : msz.toNat % 2 ^ 64 < h.cur_vars.toNat := by assumption
                          have hmsz_lt : msz.toNat < h.cur_vars.toNat := by
                            rwa [Nat.mod_eq_of_lt (by omega)] at hmsz_lt_bv
                          have hmsz1 : (msz + 1).toNat = msz.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          have hmsz_arr : msz.toNat < tmp_k.length := by omega
                          have hmk' := fsMarkOk_push hmk_in hr_lt hmsz_arr
                          have hsem' := fsRedSem_push hsem_in hk_arr hmsz_arr heqv_pk
                          refine ⟨repr_r, tmp_k.set msz.toNat r, lm_k.set r.toNat 1#8, rfl,
                              by rw [hmsz1]; omega, hrl_r.trans hrkl, hrepr_r,
                              by rw [List.length_set]; exact html,
                              by rw [List.length_set]; exact hlml,
                              by rw [hmsz1]; exact hmk', by rw [hmsz1]; exact hsem', ?_⟩
                          framecalc
                      · ftactic =>
                          refine fs_pack_reduce2 false false true hst2 repr_r lm_k tmp_k
                            (hrl_r.trans hrkl) hrepr_r hlml html hmsz_cv hmk_in
                            (fun _ _ h => Bool.noConfusion h) ?_
                          dsimp only [R'] at hmr'; framecalc
                      · ftactic =>
                          have hneq : lm_k[r.toNat]?.getD 0#8 ≠ 0#8 := by
                            intro h0
                            have hc : ¬ BitVec.setWidth 32 (lm_k[r.toNat]'(by omega)) =
                                0#32 := by assumption
                            rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h0
                            exact hc (by simp [h0])
                          have hsem' := fsRedSem_mem hsem_in hk_arr hr_lt hcv_le hmk_in hneq heqv_pk
                          exact ⟨repr_r, tmp_k, lm_k, rfl, hmsz_cv, hrl_r.trans hrkl, hrepr_r,
                              html, hlml, hmk_in, hsem', hmr'⟩
    · ftactic =>
        have hk_lt : ¬ (k < csz) := by assumption
        have hk_eq : k.toNat = csz.toNat := by rw [BitVec.lt_def] at hk_lt; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine fs_pack_reduce2 false false false hst2 repr_k lm_k tmp_k
              hrkl hreprk hlml html hmsz_cv hmk_in (fun _ _ _ => hk_eq ▸ hsem_in) ?_
            dsimp only [R'] at hmk_in_m; framecalc

@[expose] public def fs_pass1_k_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr pMinClr pArena pVals pLitMark pTmp p64 cv64 : V i64) (sz : V i32)
    (Jk1_ex : L [.bool, .bool, .bool, .bool, i32, i32]) : Expr V L [i64] :=
  .group (sig := [[.bool, i32, i32]]) (fun Jk => .cons (fun p =>
    .let_ ⟨.cmp .ult i32, (.var p.2.2.1, (.var sz, ()))⟩ fun p_lt =>
    .jnz (.var p_lt.1)
      (.let_ ⟨.add i64, (.var p64, (.imm 3, ()))⟩ fun p2 =>
       .let_ ⟨.zext 32 64, (.var p.2.2.1, ())⟩ fun p3 =>
       .let_ ⟨.add i64, (.var p2.1, (.var p3.1, ()))⟩ fun p4 =>
       .let_ ⟨.mul i64, (.var p4.1, (.imm 4, ()))⟩ fun p5 =>
       .let_ ⟨.add i64, (.var pArena, (.var p5.1, ()))⟩ fun p6 => .load i32 (.var p6.1) fun l =>
       .let_ ⟨.zext 32 64, (.var l, ())⟩ fun p7 =>
       .let_ ⟨.add i64, (.var pVals, (.var p7.1, ()))⟩ fun p8 => .load i8 (.var p8.1) fun lv =>
       .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p9 =>
       .let_ ⟨.sext 8 32, (.var lv, ())⟩ fun p10 =>
       .let_ ⟨.sext 8 32, (.var p9.1, ())⟩ fun p11 =>
       .let_ ⟨.cmp .sgt i32, (.var p10.1, (.var p11.1, ()))⟩ fun p12 =>
       .jnz (.var p12.1)
         (.jump Jk1_ex (.imm true, (.imm false, (.var p.1, (.imm false, (.var p.2.1, (.var p.2.2.1,
           ())))))))
         (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p13 =>
          .let_ ⟨.sext 8 32, (.var lv, ())⟩ fun p14 =>
          .let_ ⟨.sext 8 32, (.var p13.1, ())⟩ fun p15 =>
          .let_ ⟨.cmp .slt i32, (.var p14.1, (.var p15.1, ()))⟩ fun p16 =>
          .jnz (.var p16.1)
            (.let_ ⟨.add i32, (.var p.2.2.1, (.imm 1, ()))⟩ fun p17 =>
             .jump Jk.1 (.var p.1, (.var p.2.1, (.var p17.1, ()))))
            (.group (sig := [[.bool]]) (fun Jcm => .cons (fun p17 =>
               fs_find_fast_expr pRepr l fun rr =>
               .let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p18 =>
               .let_ ⟨.add i64, (.var pVals, (.var p18.1, ()))⟩ fun p19 =>
               .load i8 (.var p19.1) fun rv =>
               .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p20 =>
               .let_ ⟨.sext 8 32, (.var rv, ())⟩ fun p21 =>
               .let_ ⟨.sext 8 32, (.var p20.1, ())⟩ fun p22 =>
               .let_ ⟨.cmp .sgt i32, (.var p21.1, (.var p22.1, ()))⟩ fun p23 =>
               .jnz (.var p23.1)
                 (.jump Jk1_ex (.imm true, (.imm false, (.var p17.1, (.imm false, (.var p.2.1,
                   (.var p.2.2.1, ())))))))
                 (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p24 =>
                  .let_ ⟨.sext 8 32, (.var rv, ())⟩ fun p25 =>
                  .let_ ⟨.sext 8 32, (.var p24.1, ())⟩ fun p26 =>
                  .let_ ⟨.cmp .slt i32, (.var p25.1, (.var p26.1, ()))⟩ fun p27 =>
                  .jnz (.var p27.1)
                    (.let_ ⟨.add i32, (.var p.2.2.1, (.imm 1, ()))⟩ fun p28 =>
                     .jump Jk.1 (.var p17.1, (.var p.2.1, (.var p28.1, ()))))
                    (.let_ ⟨.xor i32, (.var rr, (.imm 1, ()))⟩ fun p28 =>
                     .let_ ⟨.zext 32 64, (.var p28.1, ())⟩ fun p29 =>
                     .let_ ⟨.add i64, (.var pLitMark, (.var p29.1, ()))⟩ fun p30 =>
                     .load i8 (.var p30.1) fun lm1 =>
                     .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p31 =>
                     .let_ ⟨.zext 8 32, (.var lm1, ())⟩ fun p32 =>
                     .let_ ⟨.zext 8 32, (.var p31.1, ())⟩ fun p33 =>
                     .let_ ⟨.cmp .ne i32, (.var p32.1, (.var p33.1, ()))⟩ fun p34 =>
                     .jnz (.var p34.1)
                       (.jump Jk1_ex (.imm false, (.imm true, (.var p17.1, (.imm false,
                         (.var p.2.1, (.var p.2.2.1, ())))))))
                       (.group (sig := [[.bool, i32]]) (fun Jov => .cons (fun p35 =>
                          .let_ ⟨.add i32, (.var p.2.2.1, (.imm 1, ()))⟩ fun pk1 =>
                          .jump Jk.1 (.var p17.1, (.var p35.2.1, (.var pk1.1,
                            ())))) .nil) fun Jov =>
                        .let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p35 =>
                        .let_ ⟨.add i64, (.var pLitMark, (.var p35.1, ()))⟩ fun p36 =>
                        .load i8 (.var p36.1) fun lm0 =>
                        .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p37 =>
                        .let_ ⟨.zext 8 32, (.var lm0, ())⟩ fun p38 =>
                        .let_ ⟨.zext 8 32, (.var p37.1, ())⟩ fun p39 =>
                        .let_ ⟨.cmp .eq i32, (.var p38.1, (.var p39.1, ()))⟩ fun p40 =>
                        .jnz (.var p40.1)
                          (.let_ ⟨.zext 32 64, (.var p.2.1, ())⟩ fun p41 =>
                           .let_ ⟨.cmp .ult i64, (.var p41.1, (.var cv64, ()))⟩ fun p42 =>
                           .jnz (.var p42.1)
                             (.let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p43 =>
                              .let_ ⟨.add i64, (.var pLitMark, (.var p43.1, ()))⟩ fun p44 =>
                              .let_ ⟨.trunc 32 8, (.imm 1, ())⟩ fun p45 =>
                              .store (t := i8) (.var p45.1) (.var p44.1)
                                (.let_ ⟨.zext 32 64, (.var p.2.1, ())⟩ fun p46 =>
                                 .let_ ⟨.mul i64, (.var p46.1, (.imm 4, ()))⟩ fun p47 =>
                                 .let_ ⟨.add i64, (.var pTmp, (.var p47.1, ()))⟩ fun p48 =>
                                 .store (t := i32) (.var rr) (.var p48.1)
                                   (.let_ ⟨.add i32, (.var p.2.1, (.imm 1, ()))⟩ fun pm1 =>
                                    .jump Jov.1 (.imm false, (.var pm1.1, ())))))
                             (.jump Jk1_ex (.imm false, (.imm false, (.var p17.1, (.imm true,
                               (.var p.2.1, (.var p.2.2.1, ()))))))))
                          (.jump Jov.1 (.imm false, (.var p.2.1, ()))))))) .nil)
             fun Jcm =>
             .let_ ⟨.lshr i32, (.var l, (.imm 1, ()))⟩ fun q1 =>
             .let_ ⟨.zext 32 64, (.var q1.1, ())⟩ fun q2 =>
             .let_ ⟨.mul i64, (.var q2.1, (.imm 4, ()))⟩ fun q3 =>
             .let_ ⟨.add i64, (.var pMinClr, (.var q3.1, ()))⟩ fun q4 =>
               .load i32 (.var q4.1) fun lmch =>
             .let_ ⟨.cmp .ne i32, (.var lmch, (.imm 0, ()))⟩ fun q5 =>
             .jnz (.var q5.1) (.jump Jcm.1 (.imm true, ())) (.jump Jcm.1 (.var p.1, ())))))
      (.jump Jk1_ex (.imm false, (.imm false, (.var p.1, (.imm false, (.var p.2.1, (.var p.2.2.1,
        ())))))))
  ) .nil) (fun Jk => .jump Jk.1 (.imm false, (.imm 0, (.imm 0, ()))))

private theorem fs_pack_reduce1 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {hp p64 : BitVec 64}
    {sz msz : Val i32} {mk : Mem 64} (sat taut ovf : Bool)
    (hstp : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (repr_k : List (BitVec 32)) (lm_k : List (BitVec 8)) (tmp_k : List (BitVec 32))
    (hrl : repr_k.length = 2 * h.max_vars.toNat)
    (hrepr_k : CongReprInv F_cur (2 * h.cur_vars.toNat) repr_k)
    (hlml : lm_k.length = 2 * h.max_vars.toNat) (html : tmp_k.length = h.max_vars.toNat)
    (hmsz_cv : msz.toNat ≤ h.cur_vars.toNat)
    (hmk_ok : FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k)
    (hsem : sat = false → taut = false → ovf = false →
      FsRedSem F_cur vs.arena tmp_k p64.toNat sz.toNat msz.toNat)
    (hmk : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
      array (t := i32) h.repr repr_k ⋆ array (t := i8) h.lit_mark lm_k ⋆
      array (t := i32) h.tmp_lits tmp_k ⋆
      ArrSet h (congFwdSubsumeArrs.filter
        (· ∉ [.arena, .values, .min_clr, .repr, .lit_mark, .tmp_lits])) vs ⋆ R) mk) :
    ∃ repr_k' tmp_k' lm_k',
      let vsk := ((vs.set .repr repr_k').set .tmp_lits tmp_k').set .lit_mark lm_k'
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsk ∧
      msz.toNat ≤ h.cur_vars.toNat ∧
      FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k' lm_k' ∧
      (sat = false → taut = false → ovf = false →
        FsRedSem F_cur vs.arena tmp_k' p64.toNat sz.toNat msz.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsk ⋆ R) mk := by
  let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
  have hst_1 := fs_coreState_set_repr hstp hrl hrepr_k
  have hst_2 := fs_coreState_set_arr hst_1 (a := .tmp_lits) (xs := tmp_k) (by decide) html
  have hst_3 := fs_coreState_set_arr hst_2 (a := .lit_mark) (xs := lm_k) (by decide) hlml
  have hrest : ArrSet h (congFwdSubsumeArrs.filter
        (· ∉ [.arena, .values, .min_clr, .repr, .lit_mark, .tmp_lits])) vsk =
      ArrSet h (congFwdSubsumeArrs.filter
        (· ∉ [.arena, .values, .min_clr, .repr, .lit_mark, .tmp_lits])) vs :=
    ArrSet.congr_vals fun a ha => by
      have hf := (List.mem_filter.mp ha).2
      simp only [decide_eq_true_eq] at hf
      have hnl : a ≠ .lit_mark := fun he => hf (by subst he; decide)
      have hnt : a ≠ .tmp_lits := fun he => hf (by subst he; decide)
      have hnr : a ≠ .repr := fun he => hf (by subst he; decide)
      dsimp only [vsk]
      rw [ArrVals.get_set_ne _ hnl lm_k, ArrVals.get_set_ne _ hnt tmp_k,
        ArrVals.get_set_ne _ hnr repr_k]
  have hmk_out : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsk ⋆ R) mk := by
    rw [fs_carve_reduce1 h vsk, hrest]
    have ha_e : vsk.arena = vs.arena := rfl
    have hv_e : vsk.values = vs.values := rfl
    have hm_e : vsk.min_clr = vs.min_clr := rfl
    have hr_e : vsk.repr = repr_k := rfl
    have hl_e : vsk.lit_mark = lm_k := rfl
    have ht_e : vsk.tmp_lits = tmp_k := rfl
    rw [ha_e, hv_e, hm_e, hr_e, hl_e, ht_e]; framecalc
  exact ⟨repr_k, tmp_k, lm_k, hst_3, hmsz_cv, hmk_ok, hsem, hmk_out⟩

public theorem fs_pass1_k_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mp : Mem 64} {hp p64 : BitVec 64}
    {sz : Val i32} {Jk1_ex : Cont [.bool, .bool, .bool, .bool, i32, i32]}
    (hstp : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hlmp : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hp_ref : p64.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena p64.toNat = false)
    (hsz : arenaClauseSize vs.arena p64.toNat = sz.toNat)
    (hmp : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mp)
    (hJk1_ex : ∀ (sat taut c_mch ovf : Bool) (msz k_r : Val i32) (mk : Mem 64),
      (∃ repr_k tmp_k lm_k,
        let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
        CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsk ∧
        msz.toNat ≤ h.cur_vars.toNat ∧
        FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k ∧
        (sat = false → taut = false → ovf = false →
          FsRedSem F_cur vs.arena tmp_k p64.toNat sz.toNat msz.toNat) ∧
        (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsk ⋆ R) mk) →
      Jk1_ex (sat, taut, c_mch, ovf, msz, k_r, ()) mk) :
    wp Γ Q X (fs_pass1_k_expr h.repr h.min_clr h.arena h.values h.lit_mark h.tmp_lits
      p64 h.cur_vars sz Jk1_ex) mp := by
  have hmx := hstp.core.bounds.max_vars_lt; have hac := hstp.core.bounds.arena_cap_lt
  unfold dimacsBound at hmx hac
  have hcv_le := hstp.core.bounds.cur_vars_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hstp.arr_lens .arena (by decide)
  have hvl_len : vs.values.length = 2 * h.max_vars.toNat := hstp.arr_lens .values (by decide)
  have hmc_len : vs.min_clr.length = h.max_vars.toNat := hstp.arr_lens .min_clr (by decide)
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hstp.arr_lens .repr (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hstp.arr_lens .lit_mark (by decide)
  have htm_len : vs.tmp_lits.length = h.max_vars.toNat := hstp.arr_lens .tmp_lits (by decide)
  have hp_lt_ac : p64.toNat < h.arena_cap.toNat := by
    have := hstp.core.witness.arena.refs_wf p64.toNat hp_ref
    have := hstp.core.bounds.arena_len_le
    omega
  rw [fs_carve_reduce1] at hmp
  let R' := ArrSet h (congFwdSubsumeArrs.filter
    (· ∉ [.arena, .values, .min_clr, .repr, .lit_mark, .tmp_lits])) vs ⋆ R
  have hmp' : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
      array (t := i32) h.repr vs.repr ⋆ array (t := i8) h.lit_mark vs.lit_mark ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆ R') mp := by
    dsimp only [R']; framecalc
  clear hmp
  unfold fs_pass1_k_expr
  refine wp_loop_inv (ts := [.bool, i32, i32])
    (fun (_cm, msz, k, ()) mk_in => ∃ repr_k tmp_k lm_k,
      k.toNat ≤ sz.toNat ∧ msz.toNat ≤ h.cur_vars.toNat ∧
      repr_k.length = 2 * h.max_vars.toNat ∧ CongReprInv F_cur (2 * h.cur_vars.toNat) repr_k ∧
      tmp_k.length = h.max_vars.toNat ∧ lm_k.length = 2 * h.max_vars.toNat ∧
      FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k ∧
      FsRedSem F_cur vs.arena tmp_k p64.toNat k.toNat msz.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
        array (t := i32) h.repr repr_k ⋆ array (t := i8) h.lit_mark lm_k ⋆
        array (t := i32) h.tmp_lits tmp_k ⋆ R') mk_in)
    (fun (_, _, k, ()) _ => sz.toNat - k.toNat)
    (fun Jk hJk => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨vs.repr, vs.tmp_lits, vs.lit_mark, Nat.zero_le _,
            Nat.zero_le _, hrp_len, hstp.repr_inv, htm_len, hlm_len,
            fsMarkOk_empty hlmp, fsRedSem_zero _ _ _ _, hmp'⟩)
    (fun Jk (cm, msz, k, ()) mk_in ⟨repr_k, tmp_k, lm_k, hk_le, hmsz_cv, hrkl, hreprk,
      html, hlml, hmk_in, hsem_in, hmk_in_m⟩ ihk => ?_)
  sym =>
    fstep; fstep; fstep
    · ftactic =>
        have hk_lt_bv : k < sz := by assumption
        have hk_lt : k.toNat < sz.toNat := hk_lt_bv
        have hk1 : (k + 1).toNat = k.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        obtain ⟨hk_arr, hl_lt⟩ := fs_k_lit_lt (p := p64) har_len hstp.core
          hp_ref hng hsz hk_lt
        let l := vs.arena[p64.toNat + 3 + k.toNat]'hk_arr
        have hl_lt' : (vs.arena[p64.toNat + k.toNat + 3]'(by omega)).toNat <
            2 * h.cur_vars.toNat := by
          simpa only [Nat.add_right_comm] using hl_lt
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine fs_pack_reduce1 true false false hstp repr_k lm_k tmp_k
                hrkl hreprk hlml html hmsz_cv hmk_in (fun h => Bool.noConfusion h) ?_
              dsimp only [R'] at hmk_in_m; framecalc
          · ftactic => rw [hk1]; omega
          · ftactic =>
              have hlt_v : (vs.values[l.toNat]?.getD 0#8).slt 0#8 = true := by
                rw [List.getElem?_eq_getElem (by dsimp only [l]; omega), Option.getD_some]
                refine fs_bv8_sext32_slt0_true ?_
                have hcmp : (BitVec.signExtend 32
                    vs.values[(vs.arena[p64.toNat + k.toNat + 3]'(by omega)).toNat]).slt 0#32 =
                    true := by assumption
                simpa only [l, Nat.add_right_comm] using hcmp
              have hsem' := fsRedSem_false hstp.core hsem_in hk_arr hl_lt hlt_v
              refine ⟨repr_k, tmp_k, lm_k, by rw [hk1]; omega, hmsz_cv, hrkl, hreprk, html, hlml,
                hmk_in, by rw [hk1]; exact hsem', hmk_in_m⟩
          · ftactic =>
              refine wp_join_group (ts := [.bool])
                (fun (_cm', ()) m1 => m1 = mk_in)
                (fun _ ⟨cm', ⟨⟩⟩ m1 hm1 => by
                  subst hm1
                  rw [Blocks.get_here]
                  refine fs_find_fast_wp Γ hFind hreprk hl_lt'
                    (R := Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
                      array (t := i8) h.values vs.values ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
                      array (t := i8) h.lit_mark lm_k ⋆ array (t := i32) h.tmp_lits tmp_k ⋆ R')
                    (by framecalc)
                    fun r repr_r mr hrl_r hrepr_r hr_lt heqv_lr hmr => ?_
                  have hmr' : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
                      array (t := i8) h.values vs.values ⋆
                      array (t := i32) h.min_clr vs.min_clr ⋆
                      array (t := i32) h.repr repr_r ⋆
                      array (t := i8) h.lit_mark lm_k ⋆
                      array (t := i32) h.tmp_lits tmp_k ⋆ R') mr := by
                    framecalc
                  clear hmr
                  have hr1_lt : (r ^^^ 1).toNat < 2 * h.cur_vars.toNat := by
                    have h1 := cg_bv32_xor1_eq_litNeg r
                    rw [show (1 : BitVec 32) = 1#32 from rfl, h1, litNeg_eq]; split <;> omega
                  have heqv_pk : LitEquiv (cnfOfClauses F_cur) l.toNat r.toNat := by
                    simpa only [l, Nat.add_right_comm] using heqv_lr
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine fs_pack_reduce1 true false false hstp repr_r lm_k tmp_k
                          (hrl_r.trans hrkl) hrepr_r hlml html hmsz_cv hmk_in
                          (fun h => Bool.noConfusion h) ?_
                        dsimp only [R'] at hmr'; framecalc
                    · ftactic => rw [hk1]; omega
                    · ftactic =>
                        have hr_slt : (vs.values[r.toNat]?.getD 0#8).slt 0#8 = true := by
                          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                          exact fs_bv8_sext32_slt0_true (by assumption)
                        have hsem' := fsRedSem_equiv hstp.core hsem_in hk_arr hr_lt heqv_pk
                          hr_slt
                        refine ⟨repr_r, tmp_k, lm_k, by rw [hk1]; omega, hmsz_cv,
                          hrl_r.trans hrkl, hrepr_r, html, hlml, hmk_in,
                          by rw [hk1]; exact hsem', hmr'⟩
                    · ftactic =>
                        refine fs_pack_reduce1 false true false hstp repr_r lm_k tmp_k
                          (hrl_r.trans hrkl) hrepr_r hlml html hmsz_cv hmk_in
                          (fun _ h => Bool.noConfusion h) ?_
                        dsimp only [R'] at hmr'; framecalc
                    · ftactic =>
                        refine wp_join_group (ts := [.bool, i32])
                          (fun (ovf', msz', ()) m1 => ∃ repr_1 tmp_1 lm_1,
                            ovf' = false ∧ msz'.toNat ≤ h.cur_vars.toNat ∧
                            repr_1.length = 2 * h.max_vars.toNat ∧
                            CongReprInv F_cur (2 * h.cur_vars.toNat) repr_1 ∧
                            tmp_1.length = h.max_vars.toNat ∧
                            lm_1.length = 2 * h.max_vars.toNat ∧
                            FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz'.toNat tmp_1 lm_1 ∧
                            FsRedSem F_cur vs.arena tmp_1 p64.toNat (k.toNat + 1)
                              msz'.toNat ∧
                            (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
                              array (t := i8) h.values vs.values ⋆
                              array (t := i32) h.min_clr vs.min_clr ⋆
                              array (t := i32) h.repr repr_1 ⋆
                              array (t := i8) h.lit_mark lm_1 ⋆
                              array (t := i32) h.tmp_lits tmp_1 ⋆ R') m1)
                          (fun _ ⟨_, msz', ⟨⟩⟩ m1 ⟨r1, t1, l1, _, hm1, hr1l, hrep1, ht1l,
                            hl1l, hmk1, hsem1, hm1_m⟩ => by
                            sym =>
                              fsteps_nogrp
                              · ftactic => rw [hk1]; omega
                              · ftactic =>
                                  exact ⟨r1, t1, l1, by rw [hk1]; omega, hm1, hr1l, hrep1,
                                    ht1l, hl1l, hmk1, by rw [hk1]; exact hsem1, hm1_m⟩) ?_
                        intro Jov hJov
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hmsz_lt_bv : msz.toNat % 2 ^ 64 < h.cur_vars.toNat := by
                                assumption
                              have hmsz_lt : msz.toNat < h.cur_vars.toNat := by
                                rwa [Nat.mod_eq_of_lt (by omega)] at hmsz_lt_bv
                              have hmsz1 : (msz + 1).toNat = msz.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              have hmsz_arr : msz.toNat < tmp_k.length := by omega
                              have hmk' := fsMarkOk_push hmk_in hr_lt hmsz_arr
                              have hsem' := fsRedSem_push hsem_in hk_arr hmsz_arr heqv_pk
                              refine ⟨repr_r, tmp_k.set msz.toNat r, lm_k.set r.toNat 1#8, rfl,
                                  by rw [hmsz1]; omega, hrl_r.trans hrkl, hrepr_r,
                                  by rw [List.length_set]; exact html,
                                  by rw [List.length_set]; exact hlml,
                                  by rw [hmsz1]; exact hmk', by rw [hmsz1]; exact hsem', ?_⟩
                              framecalc
                          · ftactic =>
                              refine fs_pack_reduce1 false false true hstp repr_r lm_k tmp_k
                                (hrl_r.trans hrkl) hrepr_r hlml html hmsz_cv hmk_in
                                (fun _ _ h => Bool.noConfusion h) ?_
                              dsimp only [R'] at hmr'; framecalc
                          · ftactic =>
                              have hneq : lm_k[r.toNat]?.getD 0#8 ≠ 0#8 := by
                                intro h0
                                have hc : ¬ BitVec.setWidth 32 (lm_k[r.toNat]'(by omega)) =
                                    0#32 := by assumption
                                rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h0
                                exact hc (by simp [h0])
                              have hsem' := fsRedSem_mem hsem_in hk_arr hr_lt hcv_le hmk_in hneq
                                heqv_pk
                              exact ⟨repr_r, tmp_k, lm_k, rfl, hmsz_cv, hrl_r.trans hrkl,
                                  hrepr_r, html, hlml, hmk_in, hsem', hmr'⟩)
                (fun Jcm hJcm => by
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact rfl
                    · ftactic => exact rfl)
    · ftactic =>
        have hk_lt : ¬ (k < sz) := by assumption
        have hk_eq : k.toNat = sz.toNat := by rw [BitVec.lt_def] at hk_lt; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine fs_pack_reduce1 false false false hstp repr_k lm_k tmp_k
              hrkl hreprk hlml html hmsz_cv hmk_in (fun _ _ _ => hk_eq ▸ hsem_in) ?_
            dsimp only [R'] at hmk_in_m; framecalc

/-! ## 5. Clause-Count Decrement (`fs_dec_red_irred_wp`, `fs_dec_hdr_red_wp`) -/

@[expose] public def fs_dec_hdr_word_expr {V : Ty → Type} {L : List Ty → Type}
    (hp : V i64) (off : BitVec 64) (k : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[]]) (fun _Jd => .cons (fun _ => k) .nil) fun Jd =>
  .let_ ⟨.add i64, (.var hp, (.imm off, ()))⟩ fun p1 =>
  .load i64 (.var p1.1) fun v =>
  .let_ ⟨.cmp .ugt i64 .bool rfl, (.var v, (.imm 0, ()))⟩ fun c =>
  .jnz (.var c.1)
    (.let_ ⟨.add i64, (.var hp, (.imm off, ()))⟩ fun p2 =>
     .load i64 (.var p2.1) fun v2 =>
     .let_ ⟨.sub i64, (.var v2, (.imm 1, ()))⟩ fun v3 =>
     .let_ ⟨.add i64, (.var hp, (.imm off, ()))⟩ fun p3 =>
     .store (t := i64) (.var v3.1) (.var p3.1) (.jump Jd.1 ()))
    (.jump Jd.1 ())

@[expose] public def fs_dec_red_irred_expr {V : Ty → Type} {L : List Ty → Type}
    (hp : V i64) (isRed : V .bool) (k : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[]]) (fun _J => .cons (fun _ => k) .nil) fun J =>
  .jnz (.var isRed)
    (fs_dec_hdr_word_expr hp 496 (.jump J.1 ()))
    (fs_dec_hdr_word_expr hp 488 (.jump J.1 ()))

@[expose] public def fs_dec_hdr_red_expr {V : Ty → Type} {L : List Ty → Type}
    (hp : V i64) (hdr : V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[]]) (fun _J => .cons (fun _ => k) .nil) fun J =>
  .let_ ⟨.and i32, (.var hdr, (.imm 4194304, ()))⟩ fun p1 =>
  .let_ ⟨.cmp .ne i32 .bool rfl, (.var p1.1, (.imm 0, ()))⟩ fun p2 =>
  .jnz (.var p2.1)
    (fs_dec_hdr_word_expr hp 496 (.jump J.1 ()))
    (fs_dec_hdr_word_expr hp 488 (.jump J.1 ()))

private theorem fs_dec_red_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {hp : Val i64} {k : Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hk : ∀ h' m', h'.CfgEq h → h'.arena_len = h.arena_len → h'.cur_vars = h.cur_vars →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (fs_dec_hdr_word_expr hp 496 k) m := by
  unfold fs_dec_hdr_word_expr
  refine wp_join_group (ts := [])
    (fun () md => ∃ h', h'.CfgEq h ∧ h'.arena_len = h.arena_len ∧ h'.cur_vars = h.cur_vars ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs ∧
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs ⋆ R) md)
    (fun _ ⟨⟩ md ⟨h', hcfg, hal, hcv, hst', hmd⟩ => hk h' md hcfg hal hcv hst' hmd) ?_
  intro Jd hJd
  sym =>
    fsteps_nogrp
    · ftactic =>
        let h' := h.set_num_redundant (h.num_redundant - 1#64)
        have hst' : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs :=
          ⟨hst.arr_lens, ⟨cg_denseHdrBounds_of_same hst.core.bounds rfl rfl rfl rfl rfl rfl,
            cg_congCapBounds_of_cfgEq hst.core.caps rfl, { hst.core.witness with },
            hst.core.nodup, hst.core.cur_level_zero, hst.core.dense_nonzero⟩,
            hst.hdr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            hst.arena_refs, hst.repr_inv, hst.glue_used23_eq⟩
        exact ⟨h', rfl, rfl, rfl, hst', by
          have ha : ArrSet h congFwdSubsumeArrs vs = ArrSet h' congFwdSubsumeArrs vs := rfl
          rw [← ha]; framecalc⟩
    · ftactic => exact ⟨h, rfl, rfl, rfl, hst, hm⟩

private theorem fs_dec_irred_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {hp : Val i64} {k : Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hk : ∀ h' m', h'.CfgEq h → h'.arena_len = h.arena_len → h'.cur_vars = h.cur_vars →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (fs_dec_hdr_word_expr hp 488 k) m := by
  unfold fs_dec_hdr_word_expr
  refine wp_join_group (ts := [])
    (fun () md => ∃ h', h'.CfgEq h ∧ h'.arena_len = h.arena_len ∧ h'.cur_vars = h.cur_vars ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs ∧
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs ⋆ R) md)
    (fun _ ⟨⟩ md ⟨h', hcfg, hal, hcv, hst', hmd⟩ => hk h' md hcfg hal hcv hst' hmd) ?_
  intro Jd hJd
  sym =>
    fsteps_nogrp
    · ftactic =>
        let h' := h.set_num_irred (h.num_irred - 1#64)
        have hst' : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs :=
          ⟨hst.arr_lens, ⟨cg_denseHdrBounds_of_same hst.core.bounds rfl rfl rfl rfl rfl rfl,
            cg_congCapBounds_of_cfgEq hst.core.caps rfl, { hst.core.witness with },
            hst.core.nodup, hst.core.cur_level_zero, hst.core.dense_nonzero⟩,
            hst.hdr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            hst.arena_refs, hst.repr_inv, hst.glue_used23_eq⟩
        exact ⟨h', rfl, rfl, rfl, hst', by
          have ha : ArrSet h congFwdSubsumeArrs vs = ArrSet h' congFwdSubsumeArrs vs := rfl
          rw [← ha]; framecalc⟩
    · ftactic => exact ⟨h, rfl, rfl, rfl, hst, hm⟩

public theorem fs_dec_red_irred_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {hp : Val i64} {isRed : Bool} {k : Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hk : ∀ h' m', h'.CfgEq h → h'.arena_len = h.arena_len → h'.cur_vars = h.cur_vars →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (fs_dec_red_irred_expr hp isRed k) m := by
  unfold fs_dec_red_irred_expr
  refine wp_join_group (ts := [])
    (fun () md => ∃ h', h'.CfgEq h ∧ h'.arena_len = h.arena_len ∧ h'.cur_vars = h.cur_vars ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs ∧
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs ⋆ R) md)
    (fun _ ⟨⟩ md ⟨h', hcfg, hal, hcv, hst', hmd⟩ => hk h' md hcfg hal hcv hst' hmd) ?_
  intro J hJ
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact fs_dec_red_wp Γ hst hm fun h' m' hcfg hal hcv hst' hm' => by
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨h', hcfg, hal, hcv, hst', hm'⟩
    · ftactic =>
        exact fs_dec_irred_wp Γ hst hm fun h' m' hcfg hal hcv hst' hm' => by
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨h', hcfg, hal, hcv, hst', hm'⟩

public theorem fs_dec_hdr_red_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {hp : Val i64} {hdr : Val i32} {k : Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hk : ∀ h' m', h'.CfgEq h → h'.arena_len = h.arena_len → h'.cur_vars = h.cur_vars →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (fs_dec_hdr_red_expr hp hdr k) m := by
  unfold fs_dec_hdr_red_expr
  refine wp_join_group (ts := [])
    (fun () md => ∃ h', h'.CfgEq h ∧ h'.arena_len = h.arena_len ∧ h'.cur_vars = h.cur_vars ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs ∧
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs ⋆ R) md)
    (fun _ ⟨⟩ md ⟨h', hcfg, hal, hcv, hst', hmd⟩ => hk h' md hcfg hal hcv hst' hmd) ?_
  intro J hJ
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact fs_dec_red_wp Γ hst hm fun h' m' hcfg hal hcv hst' hm' => by
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨h', hcfg, hal, hcv, hst', hm'⟩
    · ftactic =>
        exact fs_dec_irred_wp Γ hst hm fun h' m' hcfg hal hcv hst' hm' => by
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨h', hcfg, hal, hcv, hst', hm'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
