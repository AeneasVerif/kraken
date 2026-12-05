/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_forward_subsume
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumePhases
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Forward Subsumption Sub-Loop WP Lemmas, Part 2 (`Proofs.Congruence.FwdSubsumePhases2`)

FrameCalc V2 WP proofs for `fs_sub_dj`, `fs_subsumption`, and `fs_flush`.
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
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Pure Helpers for Subsumption & Watch-Flush Arithmetic -/

private theorem fs_sub_garb_false {hdr : BitVec 32} (h : (hdr &&& 0x00080000#32) = 0#32) :
    arenaClauseGarb [hdr] 0 = false := by
  simp [arenaClauseGarb, arenaHdr, h]

private theorem fs_sub_ngarb {ar : List (BitVec 32)} {p : Nat} (hp : p < ar.length)
    (h : ((ar[p]'hp) &&& 0x00080000#32) = 0#32) : arenaClauseGarb ar p = false := by
  unfold arenaClauseGarb arenaHdr
  rw [List.getElem?_eq_getElem hp, Option.getD_some]
  simp [h]

private theorem fs_flush_set_sz {maxv lit new_sz : Nat} {wvec : List (BitVec 32)}
    (hwv_len : wvec.length = 4 * maxv) (hlit : lit < 2 * maxv) (hcv_ub : 2 * maxv < 2 ^ 31)
    (_hsz_lt : new_sz < 2 ^ 32) :
    let idx := ((BitVec.ofNat 64 lit <<< BitVec.signExtend 64 1#32) + 1#64).toNat
    wvec.set idx (BitVec.ofNat 32 new_sz) = wvec.set (2 * lit + 1) (BitVec.ofNat 32 new_sz) := by
  intro idx
  have hshl : (BitVec.ofNat 64 lit <<< BitVec.signExtend 64 1#32).toNat = 2 * lit := by
    rw [show (BitVec.ofNat 64 lit <<< BitVec.signExtend 64 1#32) =
        BitVec.ofNat 64 lit <<< (1 : Nat) from rfl,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hidx : idx = 2 * lit + 1 := by
    dsimp only [idx]; rw [BitVec.toNat_add, hshl, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [hidx]

/-! ## 2. Inner Candidate Literal-Check Loop (`fs_sub_dj_wp`) -/

@[expose] public def fs_sub_dj_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr pArena pVals pLitMark : V i64) (dref dsz : V i32)
    (Jdj_ex : L [.bool, i32]) : Expr V L [i64] :=
  let ldVal (lit : V i32) (k : V i8 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.zext 32 64, (.var lit, ())⟩ fun z =>
    .let_ ⟨.add i64, (.var pVals, (.var z.1, ()))⟩ fun p => .load i8 (.var p.1) k
  let cmp0 (op : CmpOp) (v : V i8) (t e : Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z => .let_ ⟨.sext 8 32, (.var v, ())⟩ fun sv =>
    .let_ ⟨.sext 8 32, (.var z.1, ())⟩ fun sz =>
    .let_ ⟨.cmp op i32, (.var sv.1, (.var sz.1, ()))⟩ fun c => .jnz (.var c.1) t e
  .group (sig := [[i32]]) (fun Jdj => .cons (fun dj =>
    .let_ ⟨.cmp .ult i32, (.var dj.1, (.var dsz, ()))⟩ fun pj1 =>
    .jnz (.var pj1.1)
      (.let_ ⟨.zext 32 64, (.var dref, ())⟩ fun pj2 =>
       .let_ ⟨.add i64, (.var pj2.1, (.imm 3, ()))⟩ fun pj3 =>
       .let_ ⟨.zext 32 64, (.var dj.1, ())⟩ fun pj4 =>
       .let_ ⟨.add i64, (.var pj3.1, (.var pj4.1, ()))⟩ fun pj5 =>
       .let_ ⟨.mul i64, (.var pj5.1, (.imm 4, ()))⟩ fun pja =>
       .let_ ⟨.add i64, (.var pArena, (.var pja.1, ()))⟩ fun pjb =>
       .load i32 (.var pjb.1) fun ol => ldVal ol fun ov =>
       cmp0 .sgt ov (.jump Jdj_ex (.imm false, (.var dj.1, ())))
         (.group (sig := [[.bool]]) (fun Jdo => .cons (fun _ =>
            .let_ ⟨.add i32, (.var dj.1, (.imm 1, ()))⟩ fun pdj1 =>
            .jump Jdj.1 (.var pdj1.1, ())) .nil) fun Jdo =>
          cmp0 .eq ov
            (fs_find_fast_expr pRepr ol fun ro =>
             ldVal ro fun rov => cmp0 .sgt rov (.jump Jdj_ex (.imm false, (.var dj.1, ())))
               (cmp0 .eq rov
                 (.let_ ⟨.zext 32 64, (.var ro, ())⟩ fun pj28 =>
                  .let_ ⟨.add i64, (.var pLitMark, (.var pj28.1, ()))⟩ fun pj29 =>
                  .load i8 (.var pj29.1) fun rlm =>
                  .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun pj30 =>
                  .let_ ⟨.zext 8 32, (.var rlm, ())⟩ fun pj31 =>
                  .let_ ⟨.zext 8 32, (.var pj30.1, ())⟩ fun pj32 =>
                  .let_ ⟨.cmp .eq i32, (.var pj31.1, (.var pj32.1, ()))⟩ fun pj33 =>
                  .jnz (.var pj33.1) (.jump Jdj_ex (.imm false, (.var dj.1, ())))
                    (.jump Jdo.1 (.imm true, ())))
                 (.jump Jdo.1 (.imm true, ()))))
            (.jump Jdo.1 (.imm true, ()))))
      (.jump Jdj_ex (.imm true, (.var dj.1, ())))) .nil) fun Jdj => .jump Jdj.1 (.imm 0, ())

public theorem fs_sub_dj_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs vs_d : ArrVals}
    {R' : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {md_in : Mem 64} {hp : BitVec 64}
    {dref dsz : Val i32} {Jdj_ex : Cont [.bool, i32]}
    (hst_d : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_d)
    (hne_d : ∀ b, b ≠ .repr → vs_d b = vs b)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hvl_len : vs.values.length = 2 * h.max_vars.toNat)
    (hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat)
    (hdref_ref : dref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng_d : arenaClauseGarb vs.arena dref.toNat = false)
    (hdsz_eq : arenaClauseSize vs.arena dref.toNat = dsz.toNat)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs_d.repr ⋆
      array (t := i8) h.lit_mark vs.lit_mark ⋆ R') md_in)
    (hJ : ∀ (dok : Bool) (dj : Val i32) (vs' : ArrVals) (md' : Mem 64),
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs' →
      (∀ b, b ≠ .repr → vs' b = vs b) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs'.repr ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆ R') md' →
      Jdj_ex (dok, dj, ()) md') :
    wp Γ Q X (fs_sub_dj_expr h.repr h.arena h.values h.lit_mark dref dsz Jdj_ex) md_in := by
  have hmx := hst_d.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := hst_d.core.bounds.cur_vars_le
  have har_d : vs_d.arena = vs.arena := hne_d .arena (by decide)
  have hdr_z : (dref.setWidth 64).toNat = dref.toNat := BitVec.toNat_setWidth_of_le (by omega)
  have hrp_d : vs_d.repr.length = 2 * h.max_vars.toNat := hst_d.arr_lens .repr (by decide)
  unfold fs_sub_dj_expr
  refine wp_loop_inv (ts := [i32])
    (fun (dj, ()) md => ∃ vs_j : ArrVals, dj.toNat ≤ dsz.toNat ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_j ∧
      (∀ b, b ≠ .repr → vs_j b = vs b) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs_j.repr ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆ R') md)
    (fun (dj, ()) _ => dsz.toNat - dj.toNat)
    (fun Jd hJd => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨vs_d, Nat.zero_le _, hst_d, hne_d, hm_in⟩)
    (fun Jd (dj, ()) md ⟨vs_j, hdj_le, hst_j, hne_j, hm_j⟩ ihd => ?_)
  sym =>
    fstep; fstep; fstep
    · ftactic =>
        have hdj_lt : dj.toNat < dsz.toNat := by assumption
        have hdj1 : (dj + 1).toNat = dj.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have har_j : vs_j.arena = vs.arena := hne_j .arena (by decide)
        obtain ⟨hol_arr, hol_lt⟩ := fs_k_lit_lt (p := dref.setWidth 64)
          (by rw [har_j]; exact har_len) hst_j.core
          (by rw [hdr_z, har_j]; exact hdref_ref)
          (by rw [hdr_z, har_j]; exact hng_d)
          (by rw [hdr_z, har_j]; exact hdsz_eq) hdj_lt
        have hol_arr' : dref.toNat + dj.toNat + 3 < vs.arena.length := by
          rw [har_j] at hol_arr; rw [hdr_z] at hol_arr; omega
        have hol_lt' : (vs.arena[dref.toNat + dj.toNat + 3]'hol_arr').toNat <
            2 * h.cur_vars.toNat := by
          simpa [har_j, hdr_z, Nat.add_right_comm] using hol_lt
        have hrp_j : vs_j.repr.length = 2 * h.max_vars.toNat := hst_j.arr_lens .repr (by decide)
        sym =>
          fsteps_nogrp
          · ftactic => exact hJ false dj vs_j md hst_j hne_j hm_j
          · ftactic =>
              refine wp_join_group (ts := [.bool])
                (fun (_dok', ()) m1 => ∃ vs_1 : ArrVals,
                  CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_1 ∧
                  (∀ b, b ≠ .repr → vs_1 b = vs b) ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                    array (t := i32) h.work_stk2 vs.work_stk2 ⋆
                    array (t := i32) h.watch_vec vs.watch_vec ⋆
                    array (t := i32) h.watch_stk vs.watch_stk ⋆
                    array (t := i32) h.arena vs.arena ⋆
                    array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs_1.repr ⋆
                    array (t := i8) h.lit_mark vs.lit_mark ⋆ R') m1)
                (fun _ _ m1 ⟨vs_1, hst_1, hne_1, hm_1⟩ => by
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hdj1]; omega
                    · ftactic => exact ⟨vs_1, by rw [hdj1]; omega, hst_1, hne_1, hm_1⟩) ?_
              intro Jdo hJdo
              sym =>
                fsteps_nogrp
                · ftactic =>
                    let ol := vs.arena[dref.toNat + dj.toNat + 3]'hol_arr'
                    refine fs_find_fast_wp Γ hFind hst_j.repr_inv hol_lt'
                      (R := Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                        array (t := i32) h.work_stk2 vs.work_stk2 ⋆
                        array (t := i32) h.watch_vec vs.watch_vec ⋆
                        array (t := i32) h.watch_stk vs.watch_stk ⋆
                        array (t := i32) h.arena vs.arena ⋆
                        array (t := i8) h.values vs.values ⋆
                        array (t := i8) h.lit_mark vs.lit_mark ⋆ R')
                      (by framecalc)
                      fun ro repr_r mr hrl_r hrepr_r hro_lt _ hmr => ?_
                    have hmr' : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                        array (t := i32) h.work_stk2 vs.work_stk2 ⋆
                        array (t := i32) h.watch_vec vs.watch_vec ⋆
                        array (t := i32) h.watch_stk vs.watch_stk ⋆
                        array (t := i32) h.arena vs.arena ⋆
                        array (t := i8) h.values vs.values ⋆
                        array (t := i32) h.repr repr_r ⋆
                        array (t := i8) h.lit_mark vs.lit_mark ⋆ R') mr := by framecalc
                    clear hmr hm_j
                    let vs_r := vs_j.set .repr repr_r
                    have hst_r := fs_coreState_set_repr hst_j (hrl_r.trans hrp_j) hrepr_r
                    have hne_r : ∀ b, b ≠ .repr → vs_r b = vs b := fun b hb =>
                      (ArrVals.get_set_ne vs_j hb repr_r).trans (hne_j b hb)
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hJ false dj vs_r mr hst_r hne_r hmr'
                      · ftactic => exact hJ false dj vs_r mr hst_r hne_r hmr'
                      · ftactic => exact ⟨vs_r, hst_r, hne_r, hmr'⟩
                      · ftactic => exact ⟨vs_r, hst_r, hne_r, hmr'⟩
                · ftactic => exact ⟨vs_j, hst_j, hne_j, hm_j⟩
    · ftactic =>
        sym =>
          fsteps_nogrp
          ftactic => exact hJ true dj vs_j md hst_j hne_j hm_j

/-! ## 3. Candidate Subsumption Loop (`fs_subsumption_wp`) -/

@[expose] public def fs_sub_occ_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr pArena pVals pLitMark : V i64) (dref msz cref : V i32) (cRed dRed : V .bool)
    (dMsz : V i32) (skipWp exTrue : Expr V L [i64]) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  let ld32u (b : V i64) (idx : V i32) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z => ld32 b z.1 k
  let ld32o (b : V i64) (idx : V i32) (off : Nat) (k : V i32 → Expr V L [i64]) :
      Expr V L [i64] :=
    .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z =>
    .let_ ⟨.add i64, (.var z.1, (.imm (BitVec.ofNat 64 off), ()))⟩ fun p => ld32 b p.1 k
  let body :=
    ld32u pArena dref fun dhdr =>
    .let_ ⟨.and i32, (.var dhdr, (.imm 524288, ()))⟩ fun pg1 =>
    .let_ ⟨.cmp .ne i32, (.var pg1.1, (.imm 0, ()))⟩ fun pg2 =>
    .jnz (.var pg2.1) skipWp
      (ld32o pArena dref 2 fun dsz =>
       .group (sig := [[.bool, i32]])
         (fun Jdj_ex => .cons (fun pdj => .jnz (.var pdj.1) exTrue skipWp) .nil)
         fun Jdj_ex =>
       fs_sub_dj_expr pRepr pArena pVals pLitMark dref dsz Jdj_ex.1)
  .let_ ⟨.cmp .ugt i32, (.var dMsz, (.var msz, ()))⟩ fun pc5 =>
  .jnz (.var pc5.1) skipWp
    (.group (sig := [[]]) (fun Jscf => .cons (fun _ =>
       .let_ ⟨.cmp .eq i32, (.var dref, (.var cref, ()))⟩ fun pc6 =>
       .jnz (.var pc6.1) skipWp body) .nil) fun Jscf =>
     .jnz (.var cRed) (.jump Jscf.1 ()) (.jnz (.var dRed) skipWp (.jump Jscf.1 ())))

private theorem fs_sub_occ_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs vs_nd : ArrVals}
    {R' : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mnd : Mem 64} {hp : BitVec 64}
    {dref msz cref dMsz : Val i32} {cRed dRed : Bool}
    {skipWp exTrue : Expr Val Cont [i64]}
    (hst_nd : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_nd)
    (hne_nd : ∀ b, b ≠ .repr → vs_nd b = vs b)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hvl_len : vs.values.length = 2 * h.max_vars.toNat)
    (hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat)
    (hdref_ref : dref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hm_nd : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs_nd.repr ⋆
      array (t := i8) h.lit_mark vs.lit_mark ⋆ R') mnd)
    (hskip : ∀ vs_j m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_j →
      (∀ b, b ≠ .repr → vs_j b = vs b) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs_j.repr ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆ R') m' →
      wp Γ Q X skipWp m')
    (hex : ∀ vs_j m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_j →
      (∀ b, b ≠ .repr → vs_j b = vs b) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs_j.repr ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆ R') m' →
      wp Γ Q X exTrue m') :
    wp Γ Q X (fs_sub_occ_expr h.repr h.arena h.values h.lit_mark dref msz cref cRed dRed dMsz
      skipWp exTrue) mnd := by
  have har_nd : vs_nd.arena = vs.arena := hne_nd .arena (by decide)
  have hcr_nd : dref.toNat ∈ arenaClauseRefs vs_nd.arena h.arena_len.toNat := by
    rw [har_nd]; exact hdref_ref
  have hwf := hst_nd.core.witness.arena.refs_wf dref.toNat hcr_nd
  have har_le := hst_nd.core.bounds.arena_len_le
  have hd_z : (dref.setWidth 64).toNat = dref.toNat := BitVec.toNat_setWidth_of_le (by omega)
  unfold fs_sub_occ_expr
  sym =>
    fsteps_nogrp
    · ftactic => exact hskip vs_nd mnd hst_nd hne_nd hm_nd
    · ftactic =>
        refine wp_join_group (ts := []) (fun () md => md = mnd)
          (fun _ ⟨⟩ md hmd => by
            subst md
            sym =>
              fsteps_nogrp
              · ftactic => exact hskip vs_nd mnd hst_nd hne_nd hm_nd
              · ftactic => exact hskip vs_nd mnd hst_nd hne_nd hm_nd
              · ftactic =>
                  have hgarb0 : (vs.arena[dref.toNat]'(by omega) &&& 524288#32) = 0 := by
                    simpa only [hd_z] using (by assumption :
                      (vs.arena[(dref.setWidth 64).toNat]'(by rw [hd_z]; omega) &&&
                        524288#32) = 0)
                  have hng_d : arenaClauseGarb vs.arena dref.toNat = false :=
                    fs_sub_ngarb (by omega) hgarb0
                  let dsz := vs.arena[dref.toNat + 2]'(by omega)
                  have hdsz_eq : arenaClauseSize vs.arena dref.toNat = dsz.toNat := by
                    unfold arenaClauseSize
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                  refine wp_join_group (ts := [.bool, i32])
                    (fun (_dok, _dj, ()) mdj => ∃ vs_j : ArrVals,
                      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_j ∧
                      (∀ b, b ≠ .repr → vs_j b = vs b) ∧
                      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                        array (t := i32) h.work_stk2 vs.work_stk2 ⋆
                        array (t := i32) h.watch_vec vs.watch_vec ⋆
                        array (t := i32) h.watch_stk vs.watch_stk ⋆
                        array (t := i32) h.arena vs.arena ⋆
                        array (t := i8) h.values vs.values ⋆
                        array (t := i32) h.repr vs_j.repr ⋆
                        array (t := i8) h.lit_mark vs.lit_mark ⋆ R') mdj)
                    (fun _ ⟨dok, _, ⟨⟩⟩ mdj ⟨vs_j, hst_j, hne_j, hm_j⟩ => by
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hex vs_j mdj hst_j hne_j hm_j
                        · ftactic => exact hskip vs_j mdj hst_j hne_j hm_j) ?_
                  intro Jdj_ex hJdj_ex
                  exact fs_sub_dj_wp Γ hFind hst_nd hne_nd har_len hvl_len hlm_len
                    hdref_ref hng_d hdsz_eq hm_nd fun dok dj vs' md' hst' hne' hm' =>
                    hJdj_ex (dok, dj, ()) md' ⟨vs', hst', hne', hm'⟩)
          (fun Jscf hJscf => by
            sym =>
              fsteps_nogrp
              · ftactic => exact rfl
              · ftactic => exact hskip vs_nd mnd hst_nd hne_nd hm_nd
              · ftactic => exact rfl)

@[expose] public def fs_sub_wp_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr pArena pVals pLitMark pWstk tl woff wend : V i64)
    (msz cref : V i32) (cRed : V .bool) (tkInit : V i64) (subInit : V .bool)
    (Jwp_ex : L [i64, .bool, i64]) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  .group (sig := [[i64, i64]]) (fun Jwp => .cons (fun pwp =>
     let exFalse := .jump Jwp_ex (.var pwp.1, (.var subInit, (.var pwp.2.1, ())))
     .let_ ⟨.cmp .ult i64, (.var pwp.2.1, (.var wend, ()))⟩ fun pn1 =>
     .jnz (.var pn1.1)
       (.let_ ⟨.cmp .ult i64, (.var pwp.1, (.var tl, ()))⟩ fun pn2 =>
        .jnz (.var pn2.1)
          (ld32 pWstk pwp.2.1 fun w0 =>
           .let_ ⟨.and i32, (.var w0, (.imm 2147483648, ()))⟩ fun pb1 =>
           .let_ ⟨.cmp .ne i32, (.var pb1.1, (.imm 0, ()))⟩ fun pb2 =>
           .jnz (.var pb2.1)
             (.let_ ⟨.add i64, (.var pwp.2.1, (.imm 1, ()))⟩ fun pwp1 =>
              .jump Jwp.1 (.var pwp.1, (.var pwp1.1, ())))
             (.let_ ⟨.add i64, (.var pwp.2.1, (.imm 1, ()))⟩ fun pwp1 =>
              .let_ ⟨.cmp .uge i64, (.var pwp1.1, (.var wend, ()))⟩ fun pb3 =>
              .jnz (.var pb3.1) exFalse
                (.let_ ⟨.add i64, (.var pwp.2.1, (.imm 1, ()))⟩ fun pwp1b =>
                 ld32 pWstk pwp1b.1 fun dref =>
                 .let_ ⟨.add i64, (.var pwp.2.1, (.imm 2, ()))⟩ fun pwp2 =>
                 .let_ ⟨.add i64, (.var pwp.1, (.imm 1, ()))⟩ fun ptk1 =>
                 .let_ ⟨.and i32, (.var w0, (.imm 1073741824, ()))⟩ fun pr1 =>
                 .let_ ⟨.cmp .ne i32, (.var pr1.1, (.imm 0, ()))⟩ fun d_red =>
                 .let_ ⟨.and i32, (.var w0, (.imm 536870911, ()))⟩ fun d_msz =>
                 fs_sub_occ_expr pRepr pArena pVals pLitMark dref msz cref cRed d_red.1 d_msz.1
                   (.jump Jwp.1 (.var ptk1.1, (.var pwp2.1, ())))
                   (.jump Jwp_ex (.var ptk1.1, (.imm true, (.var pwp2.1, ())))))))
          exFalse) exFalse) .nil)
  fun Jwp => .jump Jwp.1 (.var tkInit, (.var woff, ()))

private theorem fs_sub_wp_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs vs_s : ArrVals}
    {R' : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {ms : Mem 64} {hp : BitVec 64}
    {tl woff wend tkInit : Val i64} {rk msz cref : Val i32} {cRed subInit : Bool}
    {Jwp_ex : Cont [i64, .bool, i64]}
    (hst_s : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_s)
    (hne_s : ∀ b, b ≠ .repr → vs_s b = vs b)
    (hws_len : vs.watch_stk.length = h.wcap.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hvl_len : vs.values.length = 2 * h.max_vars.toNat)
    (hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat)
    (_hrk_lt : rk.toNat < 2 * h.cur_vars.toNat)
    (htk_le : tkInit.toNat ≤ tl.toNat)
    (hwoff_le : woff.toNat ≤ wend.toNat)
    (hwend_le : wend.toNat ≤ h.wcap.toNat)
    (hsl0 : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      rk.toNat woff.toNat (wend.toNat - woff.toNat))
    (hm_s : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs_s.repr ⋆
      array (t := i8) h.lit_mark vs.lit_mark ⋆ R') ms)
    (hJwp_ex : ∀ (tk_n' : Val i64) (sub_n' : Bool) (wp' : Val i64) (vs_ne : ArrVals)
      (m' : Mem 64), tk_n'.toNat ≤ tl.toNat →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_ne →
      (∀ b, b ≠ .repr → vs_ne b = vs b) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs_ne.repr ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆ R') m' →
      Jwp_ex (tk_n', sub_n', wp', ()) m') :
    wp Γ Q X (fs_sub_wp_expr h.repr h.arena h.values h.lit_mark h.watch_stk tl woff wend
      msz cref cRed tkInit subInit Jwp_ex) ms := by
  have hwc := hst_s.core.bounds.wcap_lt; unfold dimacsBound at hwc
  unfold fs_sub_wp_expr
  refine wp_loop_inv (ts := [i64, i64])
    (fun (tk_n, wp, ()) mnd => ∃ vs_nd : ArrVals,
      tk_n.toNat ≤ tl.toNat ∧ woff.toNat ≤ wp.toNat ∧ wp.toNat ≤ wend.toNat ∧
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        rk.toNat wp.toNat (wend.toNat - wp.toNat) ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_nd ∧
      (∀ b, b ≠ .repr → vs_nd b = vs b) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs_nd.repr ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆ R') mnd)
    (fun (_, wp, ()) _ => wend.toNat - wp.toNat)
    (fun Jwp hJwp => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨vs_s, htk_le, Nat.le_refl _, hwoff_le, hsl0, hst_s, hne_s, hm_s⟩)
    (fun Jwp (tk_n, wp, ()) mnd
      ⟨vs_nd, htkn_le, hwp_lo, hwp_le, hsl_nd, hst_nd, hne_nd, hm_nd⟩ ihnd => ?_)
  sym =>
    fstep; fstep; fstep
    · ftactic =>
        have hwp_lt : wp.toNat < wend.toNat := by assumption
        sym =>
          fstep
          · ftactic =>
              have htkn_lt : tk_n.toNat < tl.toNat := by assumption
              have htkn1 : (tk_n + 1).toNat = tk_n.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hwp1 : (wp + 1).toNat = wp.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              let w0 := vs.watch_stk[wp.toNat]'(by omega)
              sym =>
                fstep; fstep; fstep; fstep; fstep; fstep
                · ftactic =>
                    have hne0 : (vs.watch_stk[wp.toNat]'(by omega) &&& 2147483648#32) ≠ 0 := by
                      assumption
                    have hmsb : (w0 &&& 0x80000000#32) ≠ 0#32 := by
                      simpa only [w0, show (2147483648#32 : BitVec 32) = 0x80000000#32 from rfl,
                        show (0 : BitVec 32) = 0#32 from rfl] using hne0
                    sym =>
                      fsteps_nogrp
                      · ftactic => rw [hwp1]; omega
                      · ftactic =>
                          exact ⟨vs_nd, htkn_le, by rw [hwp1]; omega, by rw [hwp1]; omega,
                            by rw [hwp1]
                               exact (denseSlice_step_bin hsl_nd (by omega)
                                 (List.getElem?_eq_getElem (by omega)) hmsb).2.2.2,
                            hst_nd, hne_nd, hm_nd⟩
                · ftactic =>
                    have heq0 : (vs.watch_stk[wp.toNat]'(by omega) &&& 2147483648#32) = 0 := by
                      assumption
                    have hw0_z : (w0 &&& 0x80000000#32) = 0#32 := by
                      simpa only [w0, show (2147483648#32 : BitVec 32) = 0x80000000#32 from rfl,
                        show (0 : BitVec 32) = 0#32 from rfl] using heq0
                    obtain ⟨dref', hwp2_le, hdref', _, _, hdref_ref, hsl_rest⟩ :=
                      denseSlice_step_occ hsl_nd (by omega)
                        (List.getElem?_eq_getElem (by omega)) hw0_z
                    have hwp2 : (wp + 2).toNat = wp.toNat + 2 := by
                      rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    let dref := vs.watch_stk[wp.toNat + 1]'(by omega)
                    have hdref_eq : dref' = dref :=
                      Option.some.inj (hdref'.symm.trans (List.getElem?_eq_getElem (by omega)))
                    have hcr_ref0 : dref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
                      rw [← hdref_eq]; exact hdref_ref
                    have hsl_rest' : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
                        vs.arena vs.watch_stk rk.toNat (wp + 2).toNat
                        (wend.toNat - (wp + 2).toNat) := by
                      rw [hwp2]; exact hsl_rest
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine fs_sub_occ_wp Γ hFind hst_nd hne_nd har_len hvl_len hlm_len
                          hcr_ref0 hm_nd ?_ ?_
                        · intro vs_j m' hst_j hne_j hm'
                          sym =>
                            fsteps_nogrp
                            · ftactic => rw [hwp2]; omega
                            · ftactic =>
                                exact ⟨vs_j, by rw [htkn1]; omega, by rw [hwp2]; omega,
                                  by rw [hwp2]; omega, hsl_rest', hst_j, hne_j, hm'⟩
                        · intro vs_j m' hst_j hne_j hm'
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hJwp_ex (tk_n + 1) true (wp + 2) vs_j m'
                                (by rw [htkn1]; omega) hst_j hne_j hm'
          · ftactic =>
              sym =>
                fsteps_nogrp
                ftactic => exact hJwp_ex tk_n subInit wp vs_nd mnd htkn_le hst_nd hne_nd hm_nd
    · ftactic =>
        sym =>
          fsteps_nogrp
          ftactic => exact hJwp_ex tk_n subInit wp vs_nd mnd htkn_le hst_nd hne_nd hm_nd

@[expose] public def fs_subsumption_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr pArena pVals pLitMark pW2 pWvec pWstk tl tk2p1 : V i64)
    (msz csz cref lr0 : V i32) (cRed : V .bool)
    (kExit : Tup V [i64, i32, i32, i32, .bool] → Expr V L [i64]) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  let ld32u (b : V i64) (idx : V i32) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z => ld32 b z.1 k
  .group (sig := [[i64, i32, i32, i32, .bool]]) (fun Js5 => .cons (fun p72 =>
    .group (sig := [[]]) (fun Js6 => .cons (fun _ => kExit p72) .nil) fun Js6 =>
    .let_ ⟨.cmp .ult i32, (.var p72.2.1, (.var csz, ()))⟩ fun pc1 => .jnz (.var pc1.1)
      (.jnz (.var p72.2.2.2.2.1) (.jump Js6.1 ())
        (.let_ ⟨.cmp .ult i64, (.var p72.1, (.var tl, ()))⟩ fun pc2 => .jnz (.var pc2.1)
           (.let_ ⟨.zext 32 64, (.var cref, ())⟩ fun pa1 =>
            .let_ ⟨.add i64, (.var pa1.1, (.imm 3, ()))⟩ fun pa2 =>
            .let_ ⟨.zext 32 64, (.var p72.2.1, ())⟩ fun pa3 =>
            .let_ ⟨.add i64, (.var pa2.1, (.var pa3.1, ()))⟩ fun pa4 =>
            ld32 pArena pa4.1 fun lk =>
            fs_find_fast_expr pRepr lk fun rk =>
            ld32u pW2 rk fun cnt =>
            .group (sig := [[i32, i32]]) (fun Jlr => .cons (fun plr =>
               .group (sig := [[i64, .bool]]) (fun Jcnt => .cons (fun pcnt =>
                  .let_ ⟨.add i32, (.var p72.2.1, (.imm 1, ()))⟩ fun pki1 =>
                  .jump Js5.1 (.var pcnt.1, (.var pki1.1, (.var plr.1, (.var plr.2.1,
                    (.var pcnt.2.1, ())))))) .nil) fun Jcnt =>
               .let_ ⟨.cmp .ugt i32, (.var cnt, (.imm 0, ()))⟩ fun pgz => .jnz (.var pgz.1)
                 (.let_ ⟨.zext 32 64, (.var rk, ())⟩ fun pw1 =>
                  .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun pw2 =>
                  .let_ ⟨.shl i64, (.var pw1.1, (.var pw2.1, ()))⟩ fun pw3 =>
                  ld32 pWvec pw3.1 fun woff32 => .let_ ⟨.zext 32 64, (.var woff32, ())⟩ fun woff =>
                  .let_ ⟨.zext 32 64, (.var rk, ())⟩ fun pw4 =>
                  .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun pw5 =>
                  .let_ ⟨.shl i64, (.var pw4.1, (.var pw5.1, ()))⟩ fun pw6 =>
                  .let_ ⟨.add i64, (.var pw6.1, (.imm 1, ()))⟩ fun pw7 =>
                  ld32 pWvec pw7.1 fun wsz32 => .let_ ⟨.zext 32 64, (.var wsz32, ())⟩ fun wsz =>
                  .let_ ⟨.add i64, (.var woff.1, (.var wsz.1, ()))⟩ fun wend =>
                  .group (sig := [[i64, .bool, i64]]) (fun Jwp_ex => .cons (fun pex =>
                     .jump Jcnt.1 (.var pex.1, (.var pex.2.1, ()))) .nil) fun Jwp_ex =>
                  fs_sub_wp_expr pRepr pArena pVals pLitMark pWstk tl woff.1 wend.1
                    msz cref cRed p72.1 p72.2.2.2.2.1 Jwp_ex.1)
                 (.jump Jcnt.1 (.var p72.1, (.var p72.2.2.2.2.1, ())))) .nil)
            fun Jlr => .let_ ⟨.cmp .ult i32, (.var cnt, (.var p72.2.2.2.1, ()))⟩ fun pl1 =>
              .jnz (.var pl1.1) (.jump Jlr.1 (.var rk, (.var cnt, ())))
                (.jump Jlr.1 (.var p72.2.2.1, (.var p72.2.2.2.1, ()))))
           (.jump Js6.1 ())))
      (.jump Js6.1 ())) .nil)
  fun Js5 => .jump Js5.1 (.var tk2p1, (.imm 0, (.var lr0, (.imm 4294967295, (.imm false, ())))))

public theorem fs_subsumption_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mk : Mem 64} {hp : BitVec 64}
    {tl tk2p1 : Val i64} {msz csz cref lr0 : Val i32} {cRed : Val .bool}
    {kExit : Tup Val [i64, i32, i32, i32, .bool] → Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hcsz_eq : arenaClauseSize vs.arena cref.toNat = csz.toNat)
    (htkk_le : tk2p1.toNat ≤ tl.toNat) (hlr0_lt : lr0.toNat < 2 * h.cur_vars.toNat)
    (_hmsz_cv : msz.toNat ≤ h.cur_vars.toNat)
    (_hmk_ok : FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat vs.tmp_lits vs.lit_mark)
    (hm_k : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mk)
    (hk : ∀ (tk_k : Val i64) (ki lr lcnt : Val i32) (sub_k : Bool) (vs_cl : ArrVals)
      (m_cl : Mem 64), tk_k.toNat ≤ tl.toNat → lr.toNat < 2 * h.cur_vars.toNat →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_cl →
      (∀ b, b ≠ .repr → vs_cl b = vs b) →
      (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs_cl ⋆ R) m_cl →
      wp Γ Q X (kExit (tk_k, ki, lr, lcnt, sub_k, ())) m_cl) :
    wp Γ Q X (fs_subsumption_expr h.repr h.arena h.values h.lit_mark h.work_stk2
      h.watch_vec h.watch_stk tl tk2p1 msz csz cref lr0 cRed kExit) mk := by
  have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hwc := hst.core.bounds.wcap_lt; unfold dimacsBound at hwc
  have hac := hst.core.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hcv_le := hst.core.bounds.cur_vars_le
  have har_le := hst.core.bounds.arena_len_le
  have hwl_le := hst.core.bounds.wlen_le
  have hwf_c := hst.core.witness.arena.refs_wf cref.toNat hcr_ref
  have hcr_z : (cref.setWidth 64).toNat = cref.toNat := BitVec.toNat_setWidth_of_le (by omega)
  have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hst.arr_lens .tmp_lits (by decide)
  have hw2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hst.arr_lens .work_stk2 (by decide)
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hst.arr_lens .watch_vec (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hst.arr_lens .watch_stk (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hvl_len : vs.values.length = 2 * h.max_vars.toNat := hst.arr_lens .values (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hst.arr_lens .lit_mark (by decide)
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hw := hst.core.witness.watches
    unfold ModeWatchesInv at hw; simpa [hst.core.dense_nonzero] using hw
  rw [fs_carve_subsumption] at hm_k
  let R' := ArrSet h (congFwdSubsumeArrs.filter
    (· ∉ [.tmp_lits, .work_stk2, .watch_vec, .watch_stk,
          .arena, .values, .repr, .lit_mark])) vs ⋆ R
  have hm_k' : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs.repr ⋆
      array (t := i8) h.lit_mark vs.lit_mark ⋆ R') mk := by
    dsimp only [R']; framecalc
  clear hm_k
  have packMem : ∀ (vs_x : ArrVals) (mx : Mem 64), (∀ b, b ≠ .repr → vs_x b = vs b) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs_x.repr ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆ R') mx →
      (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs_x ⋆ R) mx := by
    intro vs_x mx hne hmx_p
    have hrest : ArrSet h (congFwdSubsumeArrs.filter
        (· ∉ [.tmp_lits, .work_stk2, .watch_vec, .watch_stk,
              .arena, .values, .repr, .lit_mark])) vs_x =
        ArrSet h (congFwdSubsumeArrs.filter
          (· ∉ [.tmp_lits, .work_stk2, .watch_vec, .watch_stk,
                .arena, .values, .repr, .lit_mark])) vs :=
      ArrSet.congr_vals fun a ha => by
        have hf := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at hf
        exact hne a fun he => hf (by subst he; decide)
    rw [fs_carve_subsumption, hrest]
    have ht : vs_x.tmp_lits = vs.tmp_lits := hne .tmp_lits (by decide)
    have hw2 : vs_x.work_stk2 = vs.work_stk2 := hne .work_stk2 (by decide)
    have hwv : vs_x.watch_vec = vs.watch_vec := hne .watch_vec (by decide)
    have hws : vs_x.watch_stk = vs.watch_stk := hne .watch_stk (by decide)
    have har : vs_x.arena = vs.arena := hne .arena (by decide)
    have hvl : vs_x.values = vs.values := hne .values (by decide)
    have hlm : vs_x.lit_mark = vs.lit_mark := hne .lit_mark (by decide)
    rw [ht, hw2, hwv, hws, har, hvl, hlm]
    dsimp only [R'] at hmx_p; framecalc
  unfold fs_subsumption_expr
  refine wp_loop_inv (ts := [i64, i32, i32, i32, .bool])
    (fun (tk_k, ki, lr, _lcnt, _sub_k, ()) mk_s => ∃ vs_s : ArrVals, ki.toNat ≤ csz.toNat ∧
      tk_k.toNat ≤ tl.toNat ∧ lr.toNat < 2 * h.cur_vars.toNat ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_s ∧
      (∀ b, b ≠ .repr → vs_s b = vs b) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs_s.repr ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆ R') mk_s)
    (fun (_, ki, _, _, _, ()) _ => csz.toNat - ki.toNat)
    (fun Js5 hJs5 => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨vs, Nat.zero_le _, htkk_le, hlr0_lt, hst, fun _ _ => rfl, hm_k'⟩)
    (fun Js5 (tk_k, ki, lr, lcnt, sub_k, ()) mk_s
      ⟨vs_s, hki_le, htkk_le, hlr_lt, hst_s, hne_s, hm_s⟩ ihsub => ?_)
  dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [Blocks.get_here]
      refine wp_join_group (ts := [])
        (fun _ m_cl => ∃ vs_cl : ArrVals, tk_k.toNat ≤ tl.toNat ∧
          lr.toNat < 2 * h.cur_vars.toNat ∧
          CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_cl ∧
          (∀ b, b ≠ .repr → vs_cl b = vs b) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
            array (t := i32) h.work_stk2 vs.work_stk2 ⋆
            array (t := i32) h.watch_vec vs.watch_vec ⋆
            array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
            array (t := i8) h.values vs.values ⋆ array (t := i32) h.repr vs_cl.repr ⋆
            array (t := i8) h.lit_mark vs.lit_mark ⋆ R') m_cl)
        (fun _ ⟨⟩ m_cl ⟨vs_cl, ht1, ht2, hst_cl, hne_cl, hm_cl⟩ => by
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hk tk_k ki lr lcnt sub_k vs_cl m_cl ht1 ht2 hst_cl hne_cl
                (packMem vs_cl m_cl hne_cl hm_cl)) ?_
      intro Js6 hJs6
      sym =>
        fstep; fstep
        · ftactic =>
            have hki_lt : ki.toNat < csz.toNat := by assumption
            have hki1 : (ki + 1).toNat = ki.toNat + 1 := by
              rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hki_z : (ki.setWidth 64).toNat = ki.toNat :=
              BitVec.toNat_setWidth_of_le (by omega)
            have hlk_arr : cref.toNat + ki.toNat + 3 < vs.arena.length := by omega
            obtain ⟨hlk_arr0, hlk_lt0⟩ := fs_k_lit_lt (p := cref.setWidth 64)
              har_len hst.core (by rw [hcr_z]; exact hcr_ref) (by rw [hcr_z]; exact hng)
              (by rw [hcr_z]; exact hcsz_eq) hki_lt
            have hlk_lt : (vs.arena[cref.toNat + ki.toNat + 3]'hlk_arr).toNat <
                2 * h.cur_vars.toNat := by
              have hidx : (cref.setWidth 64).toNat + 3 + ki.toNat = cref.toNat + ki.toNat + 3 := by
                rw [hcr_z]; omega
              simpa only [hidx] using hlk_lt0
            have hrp_s : vs_s.repr.length = 2 * h.max_vars.toNat :=
              hst_s.arr_lens .repr (by decide)
            sym =>
              fsteps_nogrp
              · ftactic => exact ⟨vs_s, htkk_le, hlr_lt, hst_s, hne_s, hm_s⟩
              · ftactic =>
                  refine fs_find_fast_wp Γ hFind hst_s.repr_inv hlk_lt
                    (R := Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
                      array (t := i32) h.watch_vec vs.watch_vec ⋆
                      array (t := i32) h.watch_stk vs.watch_stk ⋆
                      array (t := i32) h.arena vs.arena ⋆
                      array (t := i8) h.values vs.values ⋆
                      array (t := i8) h.lit_mark vs.lit_mark ⋆ R')
                    (by framecalc)
                    fun rk repr_r mr hrl_r hrepr_r hrk_lt _heqv_r hmr => ?_
                  have hmr' : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
                      array (t := i32) h.watch_vec vs.watch_vec ⋆
                      array (t := i32) h.watch_stk vs.watch_stk ⋆
                      array (t := i32) h.arena vs.arena ⋆
                      array (t := i8) h.values vs.values ⋆
                      array (t := i32) h.repr repr_r ⋆
                      array (t := i8) h.lit_mark vs.lit_mark ⋆ R') mr := by framecalc
                  clear hm_s hmr
                  let vs_r := vs_s.set .repr repr_r
                  have hst_r := fs_coreState_set_repr hst_s (hrl_r.trans hrp_s) hrepr_r
                  have hne_r : ∀ b, b ≠ .repr → vs_r b = vs b := fun b hb =>
                    (ArrVals.get_set_ne vs_s hb repr_r).trans (hne_s b hb)
                  have hrk_z : (rk.setWidth 64).toNat = rk.toNat :=
                    BitVec.toNat_setWidth_of_le (by omega)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [i32, i32])
                        (fun (lr', _lcnt', ()) mlr => mlr = mr ∧ lr'.toNat < 2 * h.cur_vars.toNat)
                        (fun _ ⟨lr', lcnt', ⟨⟩⟩ mlr ⟨hmlr, hlr'_lt⟩ => by
                          subst mlr
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group (ts := [i64, .bool])
                                (fun (tk_n', _sub_n', ()) mcnt => ∃ vs_ne : ArrVals,
                                  tk_n'.toNat ≤ tl.toNat ∧
                                  CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_ne ∧
                                  (∀ b, b ≠ .repr → vs_ne b = vs b) ∧
                                  (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                                    array (t := i32) h.work_stk2 vs.work_stk2 ⋆
                                    array (t := i32) h.watch_vec vs.watch_vec ⋆
                                    array (t := i32) h.watch_stk vs.watch_stk ⋆
                                    array (t := i32) h.arena vs.arena ⋆
                                    array (t := i8) h.values vs.values ⋆
                                    array (t := i32) h.repr vs_ne.repr ⋆
                                    array (t := i8) h.lit_mark vs.lit_mark ⋆ R') mcnt)
                                (fun _ ⟨tk_n', sub_n', ⟨⟩⟩ mcnt
                                  ⟨vs_ne, htkn', hst_ne, hne_ne, hm_ne⟩ => by
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => rw [hki1]; omega
                                    · ftactic => exact ⟨vs_ne, by rw [hki1]; omega, htkn', hlr'_lt,
                                        hst_ne, hne_ne, hm_ne⟩) ?_
                              intro Jcnt hJcnt
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hbd_r := hdw.layout.bounds rk.toNat hrk_lt
                                    have hrk_wv0 : ((rk.setWidth 64) <<<
                                        BitVec.signExtend 64 1#32).toNat = 2 * rk.toNat := by
                                      rw [show (rk.setWidth 64 <<< BitVec.signExtend 64 1#32) =
                                          rk.setWidth 64 <<< (1 : Nat) from rfl,
                                        BitVec.toNat_shiftLeft, hrk_z,
                                        Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
                                        Nat.mod_eq_of_lt (by omega)]
                                    have hrk_wv1 : ((rk.setWidth 64) <<<
                                        BitVec.signExtend 64 1#32 + 1#64).toNat =
                                        2 * rk.toNat + 1 := by
                                      rw [BitVec.toNat_add, hrk_wv0,
                                        show (1#64 : BitVec 64).toNat = 1 from rfl,
                                        Nat.mod_eq_of_lt (by omega)]
                                    let woff := BitVec.setWidth 64
                                      (vs.watch_vec[2 * rk.toNat]'(by omega))
                                    let wsz := BitVec.setWidth 64
                                      (vs.watch_vec[2 * rk.toNat + 1]'(by omega))
                                    have hwoff_n : woff.toNat = watchOff vs.watch_vec rk.toNat := by
                                      dsimp only [woff, watchOff]
                                      rw [BitVec.toNat_setWidth,
                                        Nat.mod_eq_of_lt (Nat.lt_trans
                                          (vs.watch_vec[2 * rk.toNat]'(by omega)).isLt (by decide)),
                                        List.getElem?_eq_getElem (by omega), Option.getD_some]
                                    have hwsz_n : wsz.toNat = watchSize vs.watch_vec rk.toNat := by
                                      dsimp only [wsz, watchSize]
                                      rw [BitVec.toNat_setWidth,
                                        Nat.mod_eq_of_lt (Nat.lt_trans
                                          (vs.watch_vec[2 * rk.toNat + 1]'(by omega)).isLt
                                          (by decide)),
                                        List.getElem?_eq_getElem (by omega), Option.getD_some]
                                    let wend := woff + wsz
                                    have hwend_n : wend.toNat = woff.toNat + wsz.toNat := by
                                      dsimp only [wend]
                                      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                                    refine wp_join_group (ts := [i64, .bool, i64])
                                      (fun (tk_n', _sub_n', _, ()) mwp_e => ∃ vs_ne : ArrVals,
                                        tk_n'.toNat ≤ tl.toNat ∧
                                        CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_ne ∧
                                        (∀ b, b ≠ .repr → vs_ne b = vs b) ∧
                                        (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                                          array (t := i32) h.work_stk2 vs.work_stk2 ⋆
                                          array (t := i32) h.watch_vec vs.watch_vec ⋆
                                          array (t := i32) h.watch_stk vs.watch_stk ⋆
                                          array (t := i32) h.arena vs.arena ⋆
                                          array (t := i8) h.values vs.values ⋆
                                          array (t := i32) h.repr vs_ne.repr ⋆
                                          array (t := i8) h.lit_mark vs.lit_mark ⋆ R') mwp_e)
                                      (fun _ ⟨tk_n', sub_n', _, ⟨⟩⟩ mwp_e h => by
                                        sym => fsteps_nogrp; ftactic => exact h)
                                      (fun Jwp_ex hJwp_ex =>
                                        fs_sub_wp_wp Γ hFind hst_r hne_r hws_len har_len hvl_len
                                          hlm_len hrk_lt htkk_le
                                          (by rw [hwend_n]; exact Nat.le_add_right _ _)
                                          (by rw [hwend_n, hwoff_n, hwsz_n]
                                              have := hst_r.core.bounds.wlen_le; omega)
                                          (by rw [hwend_n, Nat.add_sub_cancel_left, hwoff_n, hwsz_n]
                                              exact hdw.slices rk.toNat hrk_lt)
                                          hmr'
                                          fun tk_n' sub_n' wp' vs_ne m' htk' hst' hne' hm' =>
                                            hJwp_ex (tk_n', sub_n', wp', ()) m'
                                              ⟨vs_ne, htk', hst', hne', hm'⟩)
                                · ftactic => exact ⟨vs_r, htkk_le, hst_r, hne_r, hmr'⟩)
                        (fun Jlr hJlr => by
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact ⟨rfl, hrk_lt⟩
                            · ftactic => exact ⟨rfl, hlr_lt⟩)
              · ftactic => exact ⟨vs_s, htkk_le, hlr_lt, hst_s, hne_s, hm_s⟩
        · ftactic =>
            sym =>
              fsteps_nogrp
              ftactic => exact ⟨vs_s, htkk_le, hlr_lt, hst_s, hne_s, hm_s⟩

/-! ## 4. Temporary Occ-Watch Flush (`fs_flush_wp`) -/

@[expose] public def fs_flush_expr {V : Ty → Type} {L : List Ty → Type}
    (h nlits pW2 pWvec pWstk iInit : V i64) (any_pushed : V .bool) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  .group (sig := [[i64]]) (fun Jany => .cons (fun _ => fs_finish_dense_prop_expr h) .nil)
    fun Jany =>
  .jnz (.var any_pushed)
    (.group (sig := [[i64]]) (fun Ji => .cons (fun pi =>
       .let_ ⟨.cmp .ult i64, (.var pi.1, (.var nlits, ()))⟩ fun pc1 => .jnz (.var pc1.1)
         (.group (sig := [[]]) (fun Jocc => .cons (fun _ =>
            .let_ ⟨.add i64, (.var pi.1, (.imm 1, ()))⟩ fun pi1 => .jump Ji.1 (.var pi1.1, ()))
            .nil) fun Jocc =>
          ld32 pW2 pi.1 fun cnt =>
          .let_ ⟨.cmp .ugt i32, (.var cnt, (.imm 0, ()))⟩ fun pc2 => .jnz (.var pc2.1)
            (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps1 =>
             .let_ ⟨.shl i64, (.var pi.1, (.var ps1.1, ()))⟩ fun pw1 =>
             ld32 pWvec pw1.1 fun woff32 => .let_ ⟨.zext 32 64, (.var woff32, ())⟩ fun woff =>
             .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps2 =>
             .let_ ⟨.shl i64, (.var pi.1, (.var ps2.1, ()))⟩ fun pw2 =>
             .let_ ⟨.add i64, (.var pw2.1, (.imm 1, ()))⟩ fun pw3 =>
             ld32 pWvec pw3.1 fun wsz32 => .let_ ⟨.zext 32 64, (.var wsz32, ())⟩ fun wsz =>
             .let_ ⟨.add i64, (.var woff.1, (.var wsz.1, ()))⟩ fun wend =>
             .group (sig := [[i64, i64]]) (fun Jw => .cons (fun pw =>
               .let_ ⟨.cmp .ult i64, (.var pw.1, (.var wend.1, ()))⟩ fun pwc => .jnz (.var pwc.1)
                 (ld32 pWstk pw.1 fun w0 =>
                  .group (sig := [[i64, i64]]) (fun Jwif => .cons (fun pwif =>
                     .jump Jw.1 (.var pwif.1, (.var pwif.2.1, ()))) .nil) fun Jwif =>
                  .let_ ⟨.and i32, (.var w0, (.imm 2147483648, ()))⟩ fun pm1 =>
                  .let_ ⟨.cmp .ne i32, (.var pm1.1, (.imm 0, ()))⟩ fun pm2 => .jnz (.var pm2.1)
                    (.let_ ⟨.mul i64, (.var pw.2.1, (.imm 4, ()))⟩ fun pq1 =>
                     .let_ ⟨.add i64, (.var pWstk, (.var pq1.1, ()))⟩ fun pq2 =>
                     .store (t := i32) (.var w0) (.var pq2.1)
                       (.let_ ⟨.add i64, (.var pw.2.1, (.imm 1, ()))⟩ fun wq1 =>
                        .let_ ⟨.add i64, (.var pw.1, (.imm 1, ()))⟩ fun wp1 =>
                        .jump Jwif.1 (.var wp1.1, (.var wq1.1, ()))))
                    (.let_ ⟨.add i64, (.var pw.1, (.imm 2, ()))⟩ fun wp2 =>
                     .jump Jwif.1 (.var wp2.1, (.var pw.2.1, ()))))
                 (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun qs1 =>
                  .let_ ⟨.shl i64, (.var pi.1, (.var qs1.1, ()))⟩ fun q1 =>
                  .let_ ⟨.add i64, (.var q1.1, (.imm 1, ()))⟩ fun q2 =>
                  .let_ ⟨.mul i64, (.var q2.1, (.imm 4, ()))⟩ fun q3 =>
                  .let_ ⟨.add i64, (.var pWvec, (.var q3.1, ()))⟩ fun q4 =>
                  .let_ ⟨.sub i64, (.var pw.2.1, (.var woff.1, ()))⟩ fun q5 =>
                  .let_ ⟨.trunc 64 32, (.var q5.1, ())⟩ fun q6 =>
                  .store (t := i32) (.var q6.1) (.var q4.1)
                    (.group (sig := [[i64]]) (fun Jwu => .cons (fun _ => .jump Jocc.1 ()) .nil)
                     fun Jwu =>
                     .let_ ⟨.cmp .ult i64, (.var pw.2.1, (.var wend.1, ()))⟩ fun qc =>
                     .jnz (.var qc.1)
                       (.let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun pu1 =>
                        .load i64 (.var pu1.1) fun wus =>
                        .let_ ⟨.sub i64, (.var wend.1, (.var pw.2.1, ()))⟩ fun pu2 =>
                        .let_ ⟨.add i64, (.var wus, (.var pu2.1, ()))⟩ fun pu3 =>
                        .let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun pu4 =>
                        .store (t := i64) (.var pu3.1) (.var pu4.1)
                          (.group (sig := [[i64]]) (fun Jf => .cons (fun pf =>
                             .let_ ⟨.cmp .ult i64, (.var pf.1, (.var wend.1, ()))⟩ fun pfc =>
                             .jnz (.var pfc.1)
                               (.let_ ⟨.mul i64, (.var pf.1, (.imm 4, ()))⟩ fun pf1 =>
                                .let_ ⟨.add i64, (.var pWstk, (.var pf1.1, ()))⟩ fun pf2 =>
                                .store (t := i32) (.imm 4294967295) (.var pf2.1)
                                  (.let_ ⟨.add i64, (.var pf.1, (.imm 1, ()))⟩ fun pf3 =>
                                   .jump Jf.1 (.var pf3.1, ())))
                               (.jump Jwu.1 (.var pf.1, ()))) .nil)
                           fun Jf => .jump Jf.1 (.var pw.2.1, ())))
                       (.jump Jwu.1 (.var pw.2.1, ()))))) .nil)
             fun Jw => .jump Jw.1 (.var woff.1, (.var woff.1, ()))) (.jump Jocc.1 ()))
         (.jump Jany.1 (.var pi.1, ()))) .nil) fun Ji => .jump Ji.1 (.imm 0, ()))
    (.jump Jany.1 (.var iInit, ()))

private theorem fs_flush_lit_wp (Γ : Env)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R' : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64} {hp : BitVec 64}
    {li : Val i64} {Jocc : Cont []}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hli_lt : li.toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ R') m)
    (hJocc : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h'.CfgEq h → h'.cur_vars = h.cur_vars →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (∀ b, b ∉ [.work_stk2, .watch_vec, .watch_stk] → vs' b = vs b) →
      (Eq (h'.At hp) ⋆ array (t := i32) h'.work_stk2 vs'.work_stk2 ⋆
        array (t := i32) h'.watch_vec vs'.watch_vec ⋆
        array (t := i32) h'.watch_stk vs'.watch_stk ⋆ R') m' →
      Jocc () m')
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark) :
    let ld32 := fun (b idx : Val i64) (k : Val i32 → Expr Val Cont [i64]) =>
      .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
      .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
    wp Γ Q X
      (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps1 =>
       .let_ ⟨.shl i64, (.var li, (.var ps1.1, ()))⟩ fun pw1 =>
       ld32 h.watch_vec pw1.1 fun woff32 => .let_ ⟨.zext 32 64, (.var woff32, ())⟩ fun woff =>
       .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps2 =>
       .let_ ⟨.shl i64, (.var li, (.var ps2.1, ()))⟩ fun pw2 =>
       .let_ ⟨.add i64, (.var pw2.1, (.imm 1, ()))⟩ fun pw3 =>
       ld32 h.watch_vec pw3.1 fun wsz32 => .let_ ⟨.zext 32 64, (.var wsz32, ())⟩ fun wsz =>
       .let_ ⟨.add i64, (.var woff.1, (.var wsz.1, ()))⟩ fun wend =>
       .group (sig := [[i64, i64]]) (fun Jw => .cons (fun pw =>
         .let_ ⟨.cmp .ult i64, (.var pw.1, (.var wend.1, ()))⟩ fun pwc => .jnz (.var pwc.1)
           (ld32 h.watch_stk pw.1 fun w0 =>
            .group (sig := [[i64, i64]]) (fun _Jwif => .cons (fun pwif =>
               .jump Jw.1 (.var pwif.1, (.var pwif.2.1, ()))) .nil) fun Jwif =>
            .let_ ⟨.and i32, (.var w0, (.imm 2147483648, ()))⟩ fun pm1 =>
            .let_ ⟨.cmp .ne i32, (.var pm1.1, (.imm 0, ()))⟩ fun pm2 => .jnz (.var pm2.1)
              (.let_ ⟨.mul i64, (.var pw.2.1, (.imm 4, ()))⟩ fun pq1 =>
               .let_ ⟨.add i64, (.var h.watch_stk, (.var pq1.1, ()))⟩ fun pq2 =>
               .store (t := i32) (.var w0) (.var pq2.1)
                 (.let_ ⟨.add i64, (.var pw.2.1, (.imm 1, ()))⟩ fun wq1 =>
                  .let_ ⟨.add i64, (.var pw.1, (.imm 1, ()))⟩ fun wp1 =>
                  .jump Jwif.1 (.var wp1.1, (.var wq1.1, ()))))
              (.let_ ⟨.add i64, (.var pw.1, (.imm 2, ()))⟩ fun wp2 =>
               .jump Jwif.1 (.var wp2.1, (.var pw.2.1, ()))))
           (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun qs1 =>
            .let_ ⟨.shl i64, (.var li, (.var qs1.1, ()))⟩ fun q1 =>
            .let_ ⟨.add i64, (.var q1.1, (.imm 1, ()))⟩ fun q2 =>
            .let_ ⟨.mul i64, (.var q2.1, (.imm 4, ()))⟩ fun q3 =>
            .let_ ⟨.add i64, (.var h.watch_vec, (.var q3.1, ()))⟩ fun q4 =>
            .let_ ⟨.sub i64, (.var pw.2.1, (.var woff.1, ()))⟩ fun q5 =>
            .let_ ⟨.trunc 64 32, (.var q5.1, ())⟩ fun q6 =>
            .store (t := i32) (.var q6.1) (.var q4.1)
              (.group (sig := [[i64]]) (fun _Jwu => .cons (fun _ => .jump Jocc ()) .nil)
               fun Jwu =>
               .let_ ⟨.cmp .ult i64, (.var pw.2.1, (.var wend.1, ()))⟩ fun qc =>
               .jnz (.var qc.1)
                 (.let_ ⟨.add i64, (.var hp, (.imm 464, ()))⟩ fun pu1 =>
                  .load i64 (.var pu1.1) fun wus =>
                  .let_ ⟨.sub i64, (.var wend.1, (.var pw.2.1, ()))⟩ fun pu2 =>
                  .let_ ⟨.add i64, (.var wus, (.var pu2.1, ()))⟩ fun pu3 =>
                  .let_ ⟨.add i64, (.var hp, (.imm 464, ()))⟩ fun pu4 =>
                  .store (t := i64) (.var pu3.1) (.var pu4.1)
                    (.group (sig := [[i64]]) (fun Jf => .cons (fun pf =>
                       .let_ ⟨.cmp .ult i64, (.var pf.1, (.var wend.1, ()))⟩ fun pfc =>
                       .jnz (.var pfc.1)
                         (.let_ ⟨.mul i64, (.var pf.1, (.imm 4, ()))⟩ fun pf1 =>
                          .let_ ⟨.add i64, (.var h.watch_stk, (.var pf1.1, ()))⟩ fun pf2 =>
                          .store (t := i32) (.imm 4294967295) (.var pf2.1)
                            (.let_ ⟨.add i64, (.var pf.1, (.imm 1, ()))⟩ fun pf3 =>
                             .jump Jf.1 (.var pf3.1, ())))
                         (.jump Jwu.1 (.var pf.1, ()))) .nil)
                     fun Jf => .jump Jf.1 (.var pw.2.1, ())))
                 (.jump Jwu.1 (.var pw.2.1, ()))))) .nil)
       fun Jw => .jump Jw.1 (.var woff.1, (.var woff.1, ()))) m := by
  have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hwc := hst.core.bounds.wcap_lt; unfold dimacsBound at hwc
  have hcv_le := hst.core.bounds.cur_vars_le
  have hwl_le := hst.core.bounds.wlen_le
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hst.arr_lens .watch_vec (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hst.arr_lens .watch_stk (by decide)
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hw := hst.core.witness.watches
    unfold ModeWatchesInv at hw; simpa [hst.core.dense_nonzero] using hw
  have hbd := hdw.layout.bounds li.toNat hli_lt
  have hli_wv0 : (li <<< BitVec.signExtend 64 1#32).toNat = 2 * li.toNat := by
    rw [show (li <<< BitVec.signExtend 64 1#32) = li <<< (1 : Nat) from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have hli_wv1 : ((li <<< BitVec.signExtend 64 1#32) + 1#64).toNat = 2 * li.toNat + 1 := by
    rw [BitVec.toNat_add, hli_wv0, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  let woff := BitVec.setWidth 64 (vs.watch_vec[2 * li.toNat]'(by omega))
  let wsz := BitVec.setWidth 64 (vs.watch_vec[2 * li.toNat + 1]'(by omega))
  have hwoff_n : woff.toNat = watchOff vs.watch_vec li.toNat := by
    dsimp only [woff, watchOff]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans
      (vs.watch_vec[2 * li.toNat]'(by omega)).isLt (by decide)),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hwsz_n : wsz.toNat = watchSize vs.watch_vec li.toNat := by
    dsimp only [wsz, watchSize]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans
      (vs.watch_vec[2 * li.toNat + 1]'(by omega)).isLt (by decide)),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  let wend := woff + wsz
  have hwend_n : wend.toNat = woff.toNat + wsz.toNat := by
    dsimp only [wend]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hwoff_v : woff.toNat = vs.watch_vec[2 * li.toNat].toNat := by
    dsimp only [woff]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  have hwsz_v : wsz.toNat = vs.watch_vec[2 * li.toNat + 1].toNat := by
    dsimp only [wsz]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  have hwend_v : wend.toNat =
      vs.watch_vec[2 * li.toNat].toNat + vs.watch_vec[2 * li.toNat + 1].toNat := by
    rw [hwend_n, hwoff_v, hwsz_v]
  dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      let FlushInv (wp wq : Val i64) (mw : Mem 64) : Prop :=
        ∃ wstk1 : List (BitVec 32), woff.toNat ≤ wq.toNat ∧ wq.toNat ≤ wp.toNat ∧
          wp.toNat ≤ wend.toNat ∧ wstk1.length = h.wcap.toNat ∧
          (∀ idx, idx < woff.toNat ∨ wp.toNat ≤ idx → wstk1[idx]? = vs.watch_stk[idx]?) ∧
          DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
            li.toNat wp.toNat (wend.toNat - wp.toNat) ∧
          DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk1
            li.toNat woff.toNat (wq.toNat - woff.toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
            array (t := i32) h.watch_vec vs.watch_vec ⋆
            array (t := i32) h.watch_stk wstk1 ⋆ R') mw
      refine wp_loop_inv (ts := [i64, i64]) (fun (wp, wq, ()) mw => FlushInv wp wq mw)
        (fun (wp, _, ()) _ => wend.toNat - wp.toNat) ?_ ?_
      · intro Jw hJw
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ⟨vs.watch_stk, Nat.le_refl _, Nat.le_refl _,
              by rw [hwend_n]; exact Nat.le_add_right _ _, hws_len,
              fun _ _ => rfl,
              by rw [hwend_n, Nat.add_sub_cancel_left, hwoff_n, hwsz_n]
                 exact hdw.slices li.toNat hli_lt,
              by rw [Nat.sub_self]; exact .empty, hm⟩
      rintro Jw ⟨wp, wq, ⟨⟩⟩ mw
        ⟨wstk1, hwq_lo, hwq_wp, hwp_end, hwl1, hkeep1, hsl_rem, hsl_pre, hmw⟩ ihw
      sym =>
        fstep; fstep; fstep
        · ftactic =>
            have hc_lt : wp.toNat < vs.watch_vec[2 * li.toNat].toNat +
                vs.watch_vec[2 * li.toNat + 1].toNat := by assumption
            have hwp_lt : wp.toNat < wend.toNat := by rw [hwend_v]; exact hc_lt
            have hwp1 : (wp + 1).toNat = wp.toNat + 1 := by
              rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [i64, i64])
                  (fun (wp', wq', ()) mw' => wp.toNat < wp'.toNat ∧ FlushInv wp' wq' mw')
                  (fun _ ⟨wp', wq', ⟨⟩⟩ mw' ⟨_, hinv⟩ => by
                    sym =>
                      fsteps_nogrp
                      ftactic => omega) ?_
                intro Jwif hJwif
                sym =>
                  fstep; fstep; fstep
                  · ftactic =>
                      have hwq1 : (wq + 1).toNat = wq.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have hne0 : (wstk1[wp.toNat]'(by omega) &&& 2147483648#32) ≠ 0 := by
                        assumption
                      have hmsb : (wstk1[wp.toNat]'(by omega) &&& 0x80000000#32) ≠ 0#32 := by
                        simpa only [show (2147483648#32 : BitVec 32) = 0x80000000#32 from rfl,
                          show (0 : BitVec 32) = 0#32 from rfl] using hne0
                      have hstep := fs_flush_bin_step hwl1 (by rw [← hwoff_n]; exact hwq_lo)
                        hwq_wp hwp_lt (by omega) (by simpa only [hwoff_n] using hkeep1)
                        hsl_rem (by simpa only [hwoff_n] using hsl_pre)
                        (List.getElem?_eq_getElem (by omega)) hmsb
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact ⟨by rw [hwp1]; omega, _, by rw [hwq1]; omega,
                            by rw [hwp1, hwq1]; omega, by rw [hwp1]; omega, hstep.1,
                            by rw [hwp1]; simpa only [hwoff_n] using hstep.2.1,
                            by rw [hwp1]; exact hstep.2.2.1,
                            by rw [hwq1]; simpa only [hwoff_n] using hstep.2.2.2,
                            by framecalc⟩
                  · ftactic =>
                      let w0 := wstk1[wp.toNat]'(by omega)
                      have heq0 : (wstk1[wp.toNat]'(by omega) &&& 2147483648#32) = 0 := by
                        assumption
                      have hw0_z : (w0 &&& 0x80000000#32) = 0#32 := by
                        simpa only [w0, show (2147483648#32 : BitVec 32) = 0x80000000#32 from rfl,
                          show (0 : BitVec 32) = 0#32 from rfl] using heq0
                      have hw0_s : vs.watch_stk[wp.toNat]? = some w0 := by
                        rw [← List.getElem?_eq_getElem (by omega)]
                        exact (hkeep1 wp.toNat (Or.inr (Nat.le_refl _))).symm
                      obtain ⟨_, hwp2_le, _, _, _, _, hrest⟩ :=
                        denseSlice_step_occ hsl_rem (by omega) hw0_s hw0_z
                      have hwp2 : (wp + 2).toNat = wp.toNat + 2 := by
                        rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact ⟨by rw [hwp2]; omega, wstk1, hwq_lo, by rw [hwp2]; omega,
                            by rw [hwp2]; omega, hwl1,
                            fun idx hidx => hkeep1 idx (by rw [hwp2] at hidx; omega),
                            by rw [hwp2]; exact hrest, hsl_pre, hmw⟩
        · ftactic =>
            have hc_ge : vs.watch_vec[2 * li.toNat].toNat +
                vs.watch_vec[2 * li.toNat + 1].toNat ≤ wp.toNat := by assumption
            have hwp_eq : wp.toNat = wend.toNat := by rw [← hwend_v] at hc_ge; omega
            clear Jw ihw hsl_rem
            let new_sz : Nat := wq.toNat - woff.toNat
            have hnsz_le : new_sz ≤ watchSize vs.watch_vec li.toNat := by omega
            have hsz_lt : new_sz < 2 ^ 32 := by omega
            have hidx_w1 : (wq - woff).setWidth 32 = BitVec.ofNat 32 new_sz := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_setWidth, BitVec.toNat_sub]
              have hsub_n : (2 ^ 64 - woff.toNat + wq.toNat) % 2 ^ 64 = wq.toNat - woff.toNat := by
                omega
              rw [hsub_n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
            let wvec' := vs.watch_vec.set (2 * li.toNat + 1) (BitVec.ofNat 32 new_sz)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [i64])
                  (fun (_wq', ()) mw2 => ∃ (wu' : BitVec 64) (wstk2 : List (BitVec 32)),
                    wstk2.length = h.wcap.toNat ∧
                    (∀ idx, idx < woff.toNat ∨ wend.toNat ≤ idx →
                      wstk2[idx]? = vs.watch_stk[idx]?) ∧
                    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk2
                      li.toNat woff.toNat new_sz ∧
                    (Eq ((h.set_wusable wu').At hp) ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
                      array (t := i32) h.watch_vec wvec' ⋆
                      array (t := i32) h.watch_stk wstk2 ⋆ R') mw2)
                  (fun _ ⟨_wq', ⟨⟩⟩ mw2 ⟨wu', wstk2, hwl2, hout2, hsl2, hmw2⟩ => by
                    have hst2 := fs_coreState_shrink_slice hst hli_lt hnsz_le hwl2 wu'
                      (by simpa only [hwoff_n, hwend_n, hwsz_n] using hout2)
                      (by simpa only [hwoff_n] using hsl2)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine hJocc (h.set_wusable wu') _ mw2 rfl rfl hst2 hlm
                          (fun b hb => ?_) hmw2
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                        have hnb1 : b ≠ .watch_stk := fun he => hb (Or.inr (Or.inr he))
                        have hnb2 : b ≠ .watch_vec := fun he => hb (Or.inr (Or.inl he))
                        exact (ArrVals.get_set_ne _ hnb1 _).trans (ArrVals.get_set_ne _ hnb2 _)) ?_
                intro Jwu hJwu
                sym =>
                  fstep; fstep; fstep
                  · ftactic =>
                      have hqc : wq.toNat < vs.watch_vec[2 * li.toNat].toNat +
                          vs.watch_vec[2 * li.toNat + 1].toNat := by assumption
                      have hq_lt : wq.toNat < wend.toNat := by rw [hwend_v]; exact hqc
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_loop_inv (ts := [i64])
                            (fun (wq2, ()) mw2 => ∃ wstk2 : List (BitVec 32),
                              wq.toNat ≤ wq2.toNat ∧ wq2.toNat ≤ wend.toNat ∧
                              wstk2.length = h.wcap.toNat ∧
                              (∀ idx, idx < wq.toNat ∨ wend.toNat ≤ idx →
                                wstk2[idx]? = wstk1[idx]?) ∧
                              (Eq ((h.set_wusable (h.wusable + (wend - wq))).At hp) ⋆
                                array (t := i32) h.work_stk2 vs.work_stk2 ⋆
                                array (t := i32) h.watch_vec wvec' ⋆
                                array (t := i32) h.watch_stk wstk2 ⋆ R') mw2)
                            (fun (wq2, ()) _ => wend.toNat - wq2.toNat)
                            (fun Jf hJf => by
                              have hwvec_eq : vs.watch_vec.set (2 * li.toNat + 1)
                                  (BitVec.setWidth 32 (wq - woff)) = wvec' := by
                                dsimp only [wvec']; rw [hidx_w1]
                              clear hmw
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine ⟨wstk1, Nat.le_refl _, by omega, hwl1, fun _ _ => rfl, ?_⟩
                                  rw [hwvec_eq] at *; framecalc)
                            (fun Jf (wq2, ()) mw2
                              ⟨wstk2, hq2_lo, hq2_end, hwl2, hkeep2, hmw2⟩ ihf => ?_)
                          sym =>
                            fstep; fstep; fstep
                            · ftactic =>
                                have hqc2 : wq2.toNat < vs.watch_vec[2 * li.toNat].toNat +
                                    vs.watch_vec[2 * li.toNat + 1].toNat := by assumption
                                have hq2_lt : wq2.toNat < wend.toNat := by rw [hwend_v]; exact hqc2
                                have hq21 : (wq2 + 1).toNat = wq2.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hq21]; omega
                                  · ftactic =>
                                      exact ⟨wstk2.set wq2.toNat 4294967295#32,
                                        by rw [hq21]; omega, by rw [hq21]; omega,
                                        by simp [hwl2],
                                        fun idx hidx => by
                                          rw [List.getElem?_set_ne (by omega)]
                                          exact hkeep2 idx hidx,
                                        by framecalc⟩
                            · ftactic =>
                                have hqc2 : vs.watch_vec[2 * li.toNat].toNat +
                                    vs.watch_vec[2 * li.toNat + 1].toNat ≤ wq2.toNat := by
                                  assumption
                                have hq2_eq : wq2.toNat = wend.toNat := by
                                  rw [← hwend_v] at hqc2; omega
                                have hsl2 : DenseWatchSliceOk F_cur h.cur_vars.toNat
                                    h.arena_len.toNat vs.arena wstk2 li.toNat woff.toNat new_sz :=
                                  Dense.denseWatchSliceOk_relocate (fun idx hidx => by
                                    have hi : woff.toNat + idx < wq.toNat := by omega
                                    exact hkeep2 (woff.toNat + idx) (Or.inl hi)) hsl_pre
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact ⟨h.wusable + (wend - wq), wstk2, hwl2,
                                      fun idx hidx => by
                                        rw [hkeep2 idx (by omega), hkeep1 idx (by omega)],
                                      hsl2, hmw2⟩
                  · ftactic =>
                      have hqc : vs.watch_vec[2 * li.toNat].toNat +
                          vs.watch_vec[2 * li.toNat + 1].toNat ≤ wq.toNat := by assumption
                      have hq_eq : wq.toNat = wend.toNat := by rw [← hwend_v] at hqc; omega
                      have heq_h : h.set_wusable h.wusable = h := by cases h; rfl
                      have hwvec_eq : vs.watch_vec.set (2 * li.toNat + 1)
                          (BitVec.setWidth 32 (wq - woff)) = wvec' := by
                        dsimp only [wvec']; rw [hidx_w1]
                      clear hmw
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine ⟨h.wusable, wstk1, hwl1,
                            fun idx hidx => hkeep1 idx (by omega), hsl_pre, ?_⟩
                          rw [heq_h]; rw [hwvec_eq] at *; framecalc

public theorem fs_flush_wp (Γ : Env)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64} {hp : BitVec 64}
    {iInit : Val i64} {any_pushed : Bool}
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
    wp Γ Q X (fs_flush_expr hp (h.cur_vars <<< (1 : Nat)) h.work_stk2 h.watch_vec
      h.watch_stk iInit any_pushed) m := by
  have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hwc := hst.core.bounds.wcap_lt; unfold dimacsBound at hwc
  have hcv_le := hst.core.bounds.cur_vars_le
  have hwl_le := hst.core.bounds.wlen_le
  have hnlits_n : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [fs_carve_flush] at hm
  let R' := ArrSet h (congFwdSubsumeArrs.filter
    (· ∉ [.work_stk2, .watch_vec, .watch_stk])) vs ⋆ R
  have hm' : (Eq (h.At hp) ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ R') m := by
    dsimp only [R']; framecalc
  clear hm
  have packMem : ∀ (hf : FullHdr) (vsf : ArrVals) (mf : Mem 64),
      hf.CfgEq h → (∀ b, b ∉ [.work_stk2, .watch_vec, .watch_stk] → vsf b = vs b) →
      (Eq (hf.At hp) ⋆ array (t := i32) hf.work_stk2 vsf.work_stk2 ⋆
        array (t := i32) hf.watch_vec vsf.watch_vec ⋆
        array (t := i32) hf.watch_stk vsf.watch_stk ⋆ R') mf →
      (Eq (hf.At hp) ⋆ ArrSet hf congFwdSubsumeArrs vsf ⋆ R) mf := by
    intro hf vsf mf hcfg hne hmf
    have hrest : ArrSet hf (congFwdSubsumeArrs.filter
        (· ∉ [.work_stk2, .watch_vec, .watch_stk])) vsf =
        ArrSet h (congFwdSubsumeArrs.filter
          (· ∉ [.work_stk2, .watch_vec, .watch_stk])) vs :=
      (ArrSet.congr_vals fun a ha => by
        have hf_m := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at hf_m
        exact hne a hf_m).trans (ArrSet.congr_hdr hcfg)
    rw [fs_carve_flush, hrest]
    dsimp only [R'] at hmf; framecalc
  unfold fs_flush_expr
  dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64])
        (fun _ mf => ∃ hf vsf, hf.CfgEq h ∧ hf.cur_vars = h.cur_vars ∧
          CongCoreState F0 F_cur congFwdSubsumeArrs h0 hf vs0 vsf ∧
          CongLitMarksClear hf.max_vars.toNat vsf.lit_mark ∧
          (∀ b, b ∉ [.work_stk2, .watch_vec, .watch_stk] → vsf b = vs b) ∧
          (Eq (hf.At hp) ⋆ array (t := i32) hf.work_stk2 vsf.work_stk2 ⋆
            array (t := i32) hf.watch_vec vsf.watch_vec ⋆
            array (t := i32) hf.watch_stk vsf.watch_stk ⋆ R') mf)
        (fun _ ⟨_, ⟨⟩⟩ mf ⟨hf, vsf, hcfg, _, hstf, hlmf, hnef, hmf⟩ =>
          fs_finish_dense_prop_wp Γ hDenseProp hstf
            (fun idx hidx => by
              rw [show vsf.arena = vs.arena from hnef .arena (by decide)]; exact htail idx hidx)
            hlmf (packMem hf vsf mf hcfg hnef hmf) hQ)
        ?_
      intro Jany hJany
      sym =>
        fstep
        · ftactic =>
            refine wp_loop_inv (ts := [i64])
              (fun (li, ()) mf => ∃ h_f vs_f, li.toNat ≤ 2 * h.cur_vars.toNat ∧
                h_f.CfgEq h ∧ h_f.cur_vars = h.cur_vars ∧
                h_f.work_stk2 = h.work_stk2 ∧ h_f.watch_vec = h.watch_vec ∧
                h_f.watch_stk = h.watch_stk ∧
                CongCoreState F0 F_cur congFwdSubsumeArrs h0 h_f vs0 vs_f ∧
                CongLitMarksClear h_f.max_vars.toNat vs_f.lit_mark ∧
                (∀ b, b ∉ [.work_stk2, .watch_vec, .watch_stk] → vs_f b = vs b) ∧
                (Eq (h_f.At hp) ⋆ array (t := i32) h_f.work_stk2 vs_f.work_stk2 ⋆
                  array (t := i32) h_f.watch_vec vs_f.watch_vec ⋆
                  array (t := i32) h_f.watch_stk vs_f.watch_stk ⋆ R') mf)
              (fun (li, ()) _ => 2 * h.cur_vars.toNat - li.toNat)
              (fun Ji hJi => by
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨h, vs, Nat.zero_le _, rfl, rfl, rfl, rfl, rfl,
                    hst, hlm, fun _ _ => rfl, hm'⟩)
              (fun Ji (li, ()) mf ⟨h_f, vs_f, hli_le, hcfg_f, hcv_f, hw2p, hwvp, hwsp,
                hst_f, hlm_f, hne_f, hmf⟩ ihi => ?_)
            sym =>
              fstep; fstep
              · ftactic =>
                  have hli_lt : li.toNat < 2 * h.cur_vars.toNat := by
                    simpa only [hnlits_n] using (by assumption : li.toNat < _)
                  have hli1 : (li + 1).toNat = li.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hw2_f : vs_f.work_stk2.length = 2 * h_f.max_vars.toNat :=
                    hst_f.arr_lens .work_stk2 (by decide)
                  have hmv_f : h_f.max_vars = h.max_vars :=
                    (congrArg FullHdrCfg.max_vars hcfg_f).symm
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [])
                        (fun _ mf2 => ∃ hf2 vs2, hf2.CfgEq h ∧ hf2.cur_vars = h.cur_vars ∧
                          hf2.work_stk2 = h.work_stk2 ∧ hf2.watch_vec = h.watch_vec ∧
                          hf2.watch_stk = h.watch_stk ∧
                          CongCoreState F0 F_cur congFwdSubsumeArrs h0 hf2 vs0 vs2 ∧
                          CongLitMarksClear hf2.max_vars.toNat vs2.lit_mark ∧
                          (∀ b, b ∉ [.work_stk2, .watch_vec, .watch_stk] → vs2 b = vs b) ∧
                          (Eq (hf2.At hp) ⋆ array (t := i32) hf2.work_stk2 vs2.work_stk2 ⋆
                            array (t := i32) hf2.watch_vec vs2.watch_vec ⋆
                            array (t := i32) hf2.watch_stk vs2.watch_stk ⋆ R') mf2) ?_ ?_
                      · rintro _ ⟨⟩ mf2 ⟨hf2, vs2, hcfg2, hcv2, hw2_2, hwv_2, hws_2,
                          hst2, hlm2, hne2, hmf2⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hli1]; omega
                          · ftactic => exact ⟨hf2, vs2, by rw [hli1]; omega, hcfg2, hcv2,
                              hw2_2, hwv_2, hws_2, hst2, hlm2, hne2, hmf2⟩
                      intro Jocc hJocc
                      rw [← hw2p, ← hwvp, ← hwsp]
                      sym =>
                        fstep; fstep; fstep; fstep; fstep
                        · ftactic =>
                            refine fs_flush_lit_wp Γ hst_f (by rw [hcv_f]; exact hli_lt) hmf
                              (fun h' vs' m' hcfg' hcv' hst' hlm' hne' hm' =>
                                hJocc () m' ⟨h', vs', hcfg'.trans hcfg_f, hcv'.trans hcv_f,
                                  (congrArg FullHdrCfg.work_stk2 hcfg').symm.trans hw2p,
                                  (congrArg FullHdrCfg.watch_vec hcfg').symm.trans hwvp,
                                  (congrArg FullHdrCfg.watch_stk hcfg').symm.trans hwsp,
                                  hst', hlm', fun b hb => (hne' b hb).trans (hne_f b hb),
                                  hm'⟩) hlm_f
                        · ftactic =>
                            sym =>
                              fsteps_nogrp
                              ftactic => exact ⟨h_f, vs_f, hcfg_f, hcv_f, hw2p, hwvp, hwsp,
                                hst_f, hlm_f, hne_f, hmf⟩
              · ftactic =>
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨h_f, vs_f, hcfg_f, hcv_f, hst_f, hlm_f, hne_f, hmf⟩
        · ftactic =>
            sym =>
              fsteps_nogrp
              ftactic => exact ⟨h, vs, rfl, rfl, hst, hlm, fun _ _ => rfl, hm'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
