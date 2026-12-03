/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sort_pairs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_forward_subsume
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumePhases
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumePhases2
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumePass2
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc V2 Proof for `kissat_congruence_forward_subsume`

Assembles Pass-1 loop body (`fs_pass1_body_wp`) and entry proof
(`kissat_congruence_forward_subsume_wp`) using Pass-2 (`FwdSubsumePass2`) and phase helpers.
Zero `FullMem`, zero `public section`, `<= 450`L/decl.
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
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Pass-1 Loop Body (`fs_pass1_body_expr`, `fs_pass1_body_wp`) -/

@[expose] public def fs_pass1_post_expr {V : Ty → Type} {L : List Ty → Type}
    (hp pArena pLitMark pTmp pScr maxCand np ncand tk1 p : V i64) (hdr sz : V i32)
    (sat taut cMch ovf : V .bool) (msz : V i32)
    (Jp : L [i64, i64, i64]) : Expr V L [i64] :=
  let markGarb (p64 : V i64) (sz0 : V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var p64, (.imm 4, ()))⟩ fun pm1 =>
    .let_ ⟨.add i64, (.var pArena, (.var pm1.1, ()))⟩ fun pm2 =>
    .let_ ⟨.or i32, (.var hdr, (.imm 524288, ()))⟩ fun pm3 =>
    .store (t := i32) (.var pm3.1) (.var pm2.1)
      (.let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg1 => .load i64 (.var pg1.1) fun ldg =>
       .let_ ⟨.add i64, (.var ldg, (.imm 3, ()))⟩ fun pg2 =>
       .let_ ⟨.zext 32 64, (.var sz0, ())⟩ fun pg3 =>
       .let_ ⟨.add i64, (.var pg2.1, (.var pg3.1, ()))⟩ fun pg4 =>
       .let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg5 =>
       .store (t := i64) (.var pg4.1) (.var pg5.1) k)
  let jNext : Expr V L [i64] := .jump Jp (.var np, (.var ncand, (.var tk1, ())))
  fs_clear_lm_expr pLitMark pTmp msz
    (.group (sig := [[]]) (fun _Jst => .cons (fun _ => markGarb p sz jNext) .nil) fun Jst =>
     .jnz (.var sat) (.jump Jst.1 ()) (.jnz (.var taut) (.jump Jst.1 ())
       (.jnz (.var ovf) jNext
         (.let_ ⟨.cmp .eq i32, (.var msz, (.imm 0, ()))⟩ fun p0 =>
          .jnz (.var p0.1)
            (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun pi2 =>
             .store (t := i64) (.imm 1) (.var pi2.1) (.ret (.imm 20, ())))
            (.let_ ⟨.cmp .eq i32, (.var msz, (.imm 1, ()))⟩ fun p1b =>
             .jnz (.var p1b.1)
               (markGarb p sz
                  (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun pu1 =>
                   .let_ ⟨.mul i64, (.var pu1.1, (.imm 4, ()))⟩ fun pu2 =>
                   .let_ ⟨.add i64, (.var pTmp, (.var pu2.1, ()))⟩ fun pu3 =>
                   .load i32 (.var pu3.1) fun u0 =>
                   .call "kissat_assign_unit" (as := [i64, i32])
                     (bs := [.bool]) (Arg.var hp, (Arg.var u0, ())) fun pok =>
                   .jnz (.var pok.1) jNext (.ret (.imm 20, ()))))
               (.jnz (.var cMch)
                  (.group (sig := [[i64]]) (fun _Jnc => .cons (fun pnc_out =>
                     .jump Jp (.var np, (.var pnc_out.1, (.var tk1, ())))) .nil) fun Jnc =>
                   .let_ ⟨.cmp .ult i64, (.var ncand, (.var maxCand, ()))⟩ fun pnc =>
                   .jnz (.var pnc.1)
                     (.let_ ⟨.shl i32, (.var msz, (.imm 1, ()))⟩ fun pksh =>
                      .group (sig := [[i32]]) (fun _Jbit => .cons (fun pbit =>
                         .let_ ⟨.or i32, (.var pksh.1, (.var pbit.1, ()))⟩ fun key =>
                         .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps2b =>
                         .let_ ⟨.shl i64, (.var ncand, (.var ps2b.1, ()))⟩ fun pa1 =>
                         .let_ ⟨.mul i64, (.var pa1.1, (.imm 4, ()))⟩ fun pa2 =>
                         .let_ ⟨.add i64, (.var pScr, (.var pa2.1, ()))⟩ fun pa3 =>
                         .store (t := i32) (.var key.1) (.var pa3.1)
                           (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps3b =>
                            .let_ ⟨.shl i64, (.var ncand, (.var ps3b.1, ()))⟩ fun pb1 =>
                            .let_ ⟨.add i64, (.var pb1.1, (.imm 1, ()))⟩ fun pb2 =>
                            .let_ ⟨.mul i64, (.var pb2.1, (.imm 4, ()))⟩ fun pb3 =>
                            .let_ ⟨.add i64, (.var pScr, (.var pb3.1, ()))⟩ fun pb4 =>
                            .let_ ⟨.trunc 64 32, (.var p, ())⟩ fun p32b =>
                            .store (t := i32) (.var p32b.1) (.var pb4.1)
                              (.let_ ⟨.add i64, (.var ncand, (.imm 1, ()))⟩ fun nc1 =>
                               .jump Jnc.1 (.var nc1.1, ())))) .nil)
                       fun Jbit =>
                       .let_ ⟨.and i32, (.var hdr, (.imm 4194304, ()))⟩ fun pb =>
                       .let_ ⟨.cmp .ne i32, (.var pb.1, (.imm 0, ()))⟩ fun pbc =>
                       .jnz (.var pbc.1) (.jump Jbit.1 (.imm 1, ()))
                         (.jump Jbit.1 (.imm 0, ())))
                     (.jump Jnc.1 (.var ncand, ())))
                  jNext))))))

@[expose] public def fs_pass1_step_expr {V : Ty → Type} {L : List Ty → Type}
    (hp cv64 pRepr pMinClr pArena pVals pLitMark pTmp pScr maxCand p np ncand tk1 : V i64)
    (hdr sz : V i32) (Jp : L [i64, i64, i64]) : Expr V L [i64] :=
  let jNext : Expr V L [i64] := .jump Jp (.var np, (.var ncand, (.var tk1, ())))
  .let_ ⟨.and i32, (.var hdr, (.imm 524288, ()))⟩ fun p6 =>
  .let_ ⟨.cmp .ne i32, (.var p6.1, (.imm 0, ()))⟩ fun p7 =>
  .jnz (.var p7.1) jNext
    (.let_ ⟨.cmp .ult i32, (.var sz, (.imm 3, ()))⟩ fun p8 =>
     .jnz (.var p8.1) jNext
       (.group (sig := [[.bool, .bool, .bool, .bool, i32, i32]]) (fun _Jk1 =>
           .cons (fun pk =>
             fs_pass1_post_expr hp pArena pLitMark pTmp pScr maxCand np ncand
               tk1 p hdr sz pk.1 pk.2.1 pk.2.2.1 pk.2.2.2.1 pk.2.2.2.2.1 Jp) .nil) fun Jk1 =>
        fs_pass1_k_expr pRepr pMinClr pArena pVals pLitMark pTmp p cv64 sz Jk1.1))

@[expose] public def fs_pass1_body_expr {V : Ty → Type} {L : List Ty → Type}
    (hp cv64 tl pRepr pMinClr pArena pVals pLitMark pTmp pScr maxCand lastIrred
      p ncand ticks : V i64) (Jp : L [i64, i64, i64]) (JpEx : L []) :
    Expr V L [i64] :=
  .let_ ⟨.cmp .ule i64, (.var p, (.var lastIrred, ()))⟩ fun pc1 => .jnz (.var pc1.1)
    (.let_ ⟨.add i64, (.var hp, (.imm 48, ()))⟩ fun pa => .load i64 (.var pa.1) fun alen =>
     .let_ ⟨.cmp .ult i64, (.var p, (.var alen, ()))⟩ fun pc2 => .jnz (.var pc2.1)
       (.let_ ⟨.cmp .ult i64, (.var ticks, (.var tl, ()))⟩ fun pc3 => .jnz (.var pc3.1)
          (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun pi1 => .load i64 (.var pi1.1) fun inc =>
           .let_ ⟨.cmp .eq i64, (.var inc, (.imm 0, ()))⟩ fun pc4 => .jnz (.var pc4.1)
             (.let_ ⟨.mul i64, (.var p, (.imm 4, ()))⟩ fun p1 =>
              .let_ ⟨.add i64, (.var pArena, (.var p1.1, ()))⟩ fun p2 =>
              .load i32 (.var p2.1) fun hdr =>
              .let_ ⟨.add i64, (.var p, (.imm 2, ()))⟩ fun p3 =>
              .let_ ⟨.mul i64, (.var p3.1, (.imm 4, ()))⟩ fun p4 =>
              .let_ ⟨.add i64, (.var pArena, (.var p4.1, ()))⟩ fun p5 =>
              .load i32 (.var p5.1) fun sz =>
              .let_ ⟨.trunc 64 32, (.var p, ())⟩ fun p32 =>
              .call "kissat_arena_next" (as := [i64, i32]) (bs := [i32])
                (Arg.var hp, (Arg.var p32.1, ())) fun pnp32 =>
              .let_ ⟨.zext 32 64, (.var pnp32.1, ())⟩ fun np =>
              .let_ ⟨.add i64, (.var ticks, (.imm 1, ()))⟩ fun tk1 =>
              fs_pass1_step_expr hp cv64 pRepr pMinClr pArena pVals pLitMark pTmp pScr maxCand
                p np.1 ncand tk1.1 hdr sz Jp)
             (.jump JpEx ()))
          (.jump JpEx ()))
       (.jump JpEx ()))
    (.jump JpEx ())

private theorem fs_pass1_post_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mk : Mem 64} {hp : BitVec 64}
    {tl maxCand np p ncand ticks : Val i64} {hdr sz msz : Val i32}
    {sat taut c_mch ovf : Bool} {Jp : Cont [i64, i64, i64]}
    {repr_k tmp_k : List (BitVec 32)} {lm_k : List (BitVec 8)}
    (hmaxc_eq : maxCand.toNat = h.scratch_cap.toNat / 2)
    (hnc_le : ncand.toNat ≤ maxCand.toNat)
    (htk1 : (ticks + 1).toNat = ticks.toNat + 1)
    (htk_lt : ticks.toNat < tl.toNat)
    (hp_32n : (p.setWidth 32).toNat = p.toNat)
    (hp_ref0 : p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng_p : arenaClauseGarb vs.arena p.toNat = false)
    (hsz_eq : arenaClauseSize vs.arena p.toNat = sz.toNat)
    (hhdr_eq : ∀ hp_arr : p.toNat < vs.arena.length, vs.arena[p.toNat]'hp_arr = hdr)
    (hnp_n : np.toNat = arenaNextOff vs.arena h.arena_len.toNat p.toNat)
    (hnp_bds : p.toNat < arenaNextOff vs.arena h.arena_len.toNat p.toNat ∧
      arenaNextOff vs.arena h.arena_len.toNat p.toNat ≤ h.arena_len.toNat)
    (hnp_mem : arenaNextOff vs.arena h.arena_len.toNat p.toNat = h.arena_len.toNat ∨
      arenaNextOff vs.arena h.arena_len.toNat p.toNat ∈
        arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hpairs : CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vs.scratch_buf ncand.toNat)
    (hstk : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0
      (((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k))
    (hmsz_cv : msz.toNat ≤ h.cur_vars.toNat)
    (hmk_ok : FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k)
    (hsem_ok : sat = false → taut = false → ovf = false →
      FsRedSem F_cur vs.arena tmp_k p.toNat sz.toNat msz.toNat)
    (hmk : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs
      (((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k) ⋆ R) mk)
    (hJp : ∀ (h' : FullHdr) (vs' : ArrVals) (np' ncand' ticks' : Val i64) (m' : Mem 64),
      h'.CfgEq h → h'.arena_len = h.arena_len → p.toNat < np'.toNat →
      np'.toNat ≤ h'.arena_len.toNat →
      (np'.toNat = h'.arena_len.toNat ∨
        np'.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) →
      ncand'.toNat ≤ maxCand.toNat → ticks'.toNat ≤ tl.toNat →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
        vs'.scratch_buf ncand'.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' →
      Jp (np', ncand', ticks', ()) m')
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fs_pass1_post_expr hp h.arena h.lit_mark h.tmp_lits h.scratch_buf maxCand np ncand
      (ticks + 1) p hdr sz sat taut c_mch ovf msz Jp) mk := by
  have hJc1 : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h'.CfgEq h → h'.arena_len = h.arena_len →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
        vs'.scratch_buf ncand.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' →
      Jp (np, ncand, ticks + 1, ()) m' := fun h' vs' m' hcfg' hal' hst' hlm' hpairs' hm' =>
    hJp h' vs' np ncand (ticks + 1) m' hcfg' hal'
      (by rw [hnp_n]; exact hnp_bds.1) (by rw [hal', hnp_n]; exact hnp_bds.2)
      (by rw [hal', hnp_n]; exact hnp_mem) hnc_le (by rw [htk1]; omega) hst' hlm' hpairs' hm'
  have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hac := hst.core.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hsc := hst.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
    hst.arr_lens .scratch_buf (by decide)
  have hwf := hst.core.witness.arena.refs_wf p.toNat hp_ref
  have har_le := hst.core.bounds.arena_len_le
  have hcv_le := hst.core.bounds.cur_vars_le
  let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
  have har_k : vsk.arena = vs.arena := rfl
  have hsc_k : vsk.scratch_buf = vs.scratch_buf := rfl
  have hp_ref_k : p.toNat ∈ arenaClauseRefs vsk.arena h.arena_len.toNat := hp_ref
  have hp_arr_k : p.toNat < vsk.arena.length := by rw [har_k]; omega
  unfold fs_pass1_post_expr
  refine fs_clear_lm_wp Γ hstk hmk hmsz_cv hmk_ok fun lm' mc hstc hclrc hmc => by
    let vsc := vsk.set .lit_mark lm'
    have hp_ref_c : p.toNat ∈ arenaClauseRefs vsc.arena h.arena_len.toNat := hp_ref
    have hp_arr_c : p.toNat < vsc.arena.length := hp_arr_k
    have hsc_c : vsc.scratch_buf = vs.scratch_buf := rfl
    have har_c : vsc.arena = vs.arena := rfl
    have hhdr_c : vsc.arena[p.toNat]'hp_arr_c = hdr := hhdr_eq (by rw [← har_c]; exact hp_arr_c)
    refine wp_join_group (ts := []) (fun () mm => mm = mc ∧ (sat = true ∨ taut = true))
      (fun _ ⟨⟩ mm ⟨hmm, _⟩ => by
        subst mm
        have hm_ar_c : (Eq (h.At hp) ⋆ array (t := i32) h.arena vsc.arena ⋆
            ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vsc ⋆ R) mc := by
          rw [fs_carve_arena] at hmc; framecalc
        clear hmc
        sym =>
          fsteps_nogrp
          ftactic =>
            let ag' := h.arena_garbage + 3#64 + sz.setWidth 64
            let hm := h.set_arena_garbage ag'
            let vsm := vsc.set .arena
              (vsc.arena.set p.toNat ((vsc.arena[p.toNat]'hp_arr_c) ||| 0x00080000#32))
            have hstm := fs_coreState_markGarb hstc hp_ref_c hp_arr_c ag'
            have hrestm : ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vsc =
                ArrSet hm (congFwdSubsumeArrs.filter (· ∉ [.arena])) vsm :=
              (ArrSet.congr_vals fun a ha => by
                have hf := (List.mem_filter.mp ha).2
                simp only [decide_eq_true_eq] at hf
                exact (ArrVals.get_set_ne (a := .arena) (b := a) vsc
                  (fun he => hf (by subst he; decide)) _).symm).trans
                (ArrSet.congr_hdr (by rfl))
            refine hJc1 hm vsm _ rfl rfl hstm hclrc hpairs ?_
            rw [fs_carve_arena, ← hrestm]
            have har_e : vsm.arena = vsc.arena.set p.toNat (hdr ||| 524288#32) := by
              dsimp only [vsm]; rw [hhdr_c]; rfl
            have har_p : hm.arena = h.arena := rfl
            rw [har_e, har_p]
            dsimp only [ag', hm, ArrSet.cons, ArrSet.nil, arrAtom]
            fold_pk; framecalc) ?_
    intro Jst hJst
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, Or.inl (by assumption)⟩
      · ftactic => exact ⟨rfl, Or.inr (by assumption)⟩
      · ftactic => exact hJc1 h vsc mc rfl rfl hstc hclrc hpairs hmc
      · ftactic =>
          have hsat_f : sat = false := by assumption
          have htaut_f : taut = false := by assumption
          have hovf_f : ovf = false := by assumption
          have hmsz0 : msz.toNat = 0 := by
            have h0b : msz = 0 := by assumption
            rw [h0b]; rfl
          have hsem0 : FsRedSem F_cur vs.arena tmp_k p.toNat sz.toNat 0 := by
            rw [← hmsz0]; exact hsem_ok hsat_f htaut_f hovf_f
          have hu_cur : (cnfOfClauses F_cur).Unsat :=
            fs_msz0_unsat (har_c ▸ har_len) hstc.core hp_ref_c hng_p hsz_eq hsem0
          let hinc := h.set_inconsistent 1#64
          have hsti := fs_coreState_set_inc hstc hu_cur 1#64
          refine hQ 20#64 hinc vsc _ hsti hclrc (Or.inr rfl)
            (fun _ => hstc.core.witness.ext_sound.2 hu_cur) ?_
          rw [← ArrSet.congr_hdr (show h.CfgEq hinc from rfl)]
          dsimp only [hinc]; fold_pk; framecalc
      · ftactic =>
          have hsat_f : sat = false := by assumption
          have htaut_f : taut = false := by assumption
          have hovf_f : ovf = false := by assumption
          have hmsz1 : msz.toNat = 1 := by
            have h1b : msz = 1 := by assumption
            rw [h1b]; rfl
          have h0_tmp : 0 < vsc.tmp_lits.length := by
            have : 0 < msz.toNat := by rw [hmsz1]; decide
            change 0 < tmp_k.length
            rw [show tmp_k.length = h.max_vars.toNat from hstc.arr_lens .tmp_lits (by decide)]
            omega
          have h0_k : 0 < tmp_k.length := h0_tmp
          let u0 := vsc.tmp_lits[0]'h0_tmp
          have hu0_def : u0 = tmp_k[0]'h0_k := rfl
          have hu0_lt : u0.toNat < 2 * h.cur_vars.toNat := by
            have h_lt := hmk_ok.1 0 (by omega)
            rw [List.getElem?_eq_getElem h0_k, Option.getD_some] at h_lt
            rwa [hu0_def]
          have hsem1 : FsRedSem F_cur vs.arena tmp_k p.toNat sz.toNat 1 := by
            rw [← hmsz1]; exact hsem_ok hsat_f htaut_f hovf_f
          have hent_u : (cnfOfClauses F_cur).EntailsClause (cnfClause [u0.toNat]) := by
            have h1 := fs_msz1_entails (har_c ▸ har_len) hstc.core hp_ref_c hng_p hsz_eq hsem1
            rw [List.getElem?_eq_getElem h0_k, Option.getD_some] at h1
            rwa [hu0_def]
          have hm_ca : (Eq (h.At hp) ⋆ array (t := i32) h.arena vsc.arena ⋆
              array (t := i32) h.tmp_lits vsc.tmp_lits ⋆
              ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena, .tmp_lits])) vsc ⋆ R) mc := by
            have hcrv := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vsc)
              [.arena, .tmp_lits] (by decide) congFwdSubsumeArrs_nodup (by decide)
            rw [hcrv] at hmc
            simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hmc
          clear hmc
          sym =>
            fsteps_nogrp
            ftactic =>
              let ag' := h.arena_garbage + 3#64 + sz.setWidth 64
              let hm := h.set_arena_garbage ag'
              let vsm := vsc.set .arena
                (vsc.arena.set p.toNat ((vsc.arena[p.toNat]'hp_arr_c) ||| 0x00080000#32))
              have hstm := fs_coreState_markGarb hstc hp_ref_c hp_arr_c ag'
              have hrestm : ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena, .tmp_lits])) vsc =
                  ArrSet hm (congFwdSubsumeArrs.filter (· ∉ [.arena, .tmp_lits])) vsm :=
                (ArrSet.congr_vals fun a ha => by
                  have hf := (List.mem_filter.mp ha).2
                  simp only [decide_eq_true_eq] at hf
                  exact (ArrVals.get_set_ne (a := .arena) (b := a) vsc
                    (fun he => hf (by subst he; decide)) _).symm).trans
                  (ArrSet.congr_hdr (by rfl))
              c0_hcall hAddUnit
              refine ⟨F0, F_cur, hm, vsm,
                ArrSet hm (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vsm ⋆ R,
                cg_assignUnitOk_of_core hstm.core.bounds
                  (fun a ha => hstm.arr_lens a (assignUnitArrs_sub_fwdSubsume ha))
                  hstm.core.witness,
                fun _ => hent_u, ?_, ?_⟩
              · rw [show (Eq (hm.At hp) ⋆ ArrSet hm assignUnitArrs vsm ⋆
                    (ArrSet hm (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vsm ⋆ R)) =
                    (Eq (hm.At hp) ⋆ ArrSet hm congFwdSubsumeArrs vsm ⋆ R) by
                  rw [fs_carve_assignUnit]; ac_rfl]
                have hcrv := ArrSet.carve (h := hm) (as := congFwdSubsumeArrs) (vs := vsm)
                  [.arena, .tmp_lits] (by decide) congFwdSubsumeArrs_nodup (by decide)
                rw [hcrv]
                dsimp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
                have har_e : vsm.arena = vsc.arena.set p.toNat (hdr ||| 524288#32) := by
                  dsimp only [vsm]; rw [hhdr_c]; rfl
                have htmp_e : vsm.tmp_lits = vsc.tmp_lits := rfl
                have har_p : hm.arena = h.arena := rfl
                have htmp_p : hm.tmp_lits = h.tmp_lits := rfl
                rw [har_e, htmp_e, ← hrestm, har_p, htmp_p]
                dsimp only [ag', hm, u0]
                fold_pk; framecalc
              intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' vs1 m1 _h1 hpost1
                hm1
              let h1 := assignUnitHdr hm te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss'
              have hst1 := cg_coreState_of_assignUnit hstm hpost1
              have hlm1' : CongLitMarksClear h1.max_vars.toNat vs1.lit_mark := by
                have hne_lm : vs1.lit_mark = vsm.lit_mark := hpost1.unowned_eq .lit_mark (by decide)
                rw [hne_lm]; exact hclrc
              have hm1_pack : (Eq (h1.At hp) ⋆ ArrSet h1 congFwdSubsumeArrs vs1 ⋆ R) m1 := by
                have hrest : ArrSet hm (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vsm =
                    ArrSet h1 (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vs1 :=
                  (ArrSet.congr_vals fun a ha => by
                    have hf := (List.mem_filter.mp ha).2
                    simp only [decide_eq_true_eq] at hf
                    exact (hpost1.unowned_eq a hf).symm).trans (ArrSet.congr_hdr (by rfl))
                rw [fs_carve_assignUnit, ← hrest]; framecalc
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hsc_u1 : vs1.scratch_buf = vsm.scratch_buf :=
                      hpost1.unowned_eq .scratch_buf (by decide)
                    have hsc_m : vsm.scratch_buf = vs.scratch_buf := rfl
                    exact hJc1 h1 vs1 m1 rfl rfl hst1 hlm1'
                      (by rw [hsc_u1, hsc_m]; exact hpairs) hm1_pack
                · ftactic =>
                    have hu0 := (hpost1.on_false_lt hu0_lt (by assumption)).1
                    exact hQ 20#64 h1 vs1 m1 hst1 hlm1' (Or.inr rfl) (fun _ => hu0) hm1_pack
      · ftactic =>
          refine wp_join_group (ts := [i64])
            (fun (nc', ()) mj => ∃ vsj, nc'.toNat ≤ maxCand.toNat ∧
              CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsj ∧
              CongLitMarksClear h.max_vars.toNat vsj.lit_mark ∧
              CongPairsOk (fun _ cr =>
                cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
                vsj.scratch_buf nc'.toNat ∧
              (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsj ⋆ R) mj)
            (fun _ ⟨nc', ⟨⟩⟩ mj ⟨vsj, hncj, hstj, hlmj, hpairsj, hmj⟩ => by
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hJp h vsj np nc' (ticks + 1) mj rfl rfl
                    (by rw [hnp_n]; exact hnp_bds.1) (by rw [hnp_n]; exact hnp_bds.2)
                    (by rw [hnp_n]; exact hnp_mem) hncj (by rw [htk1]; omega)
                    hstj hlmj hpairsj hmj) ?_
          intro Jnc hJnc
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hnc_lt : ncand.toNat < maxCand.toNat := BitVec.lt_def.mp (by assumption)
                have hnc1 : (ncand + 1).toNat = ncand.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hnc2 : (ncand <<< BitVec.signExtend 64 1#32).toNat = 2 * ncand.toNat := by
                  rw [show (ncand <<< BitVec.signExtend 64 1#32) = ncand <<< (1 : Nat) from rfl,
                    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
                    Nat.mod_eq_of_lt (by omega)]
                have hnc21 : (ncand <<< BitVec.signExtend 64 1#32 + 1#64).toNat =
                    2 * ncand.toNat + 1 := by
                  rw [BitVec.toNat_add, hnc2, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hnc2_bd : (ncand <<< BitVec.signExtend 64 1#32).toNat <
                    vsc.scratch_buf.length := by rw [hnc2, hsc_c, hscr_len]; omega
                have hnc21_bd : (ncand <<< BitVec.signExtend 64 1#32 + 1#64).toNat <
                    vsc.scratch_buf.length := by rw [hnc21, hsc_c, hscr_len]; omega
                have hm_sc_c : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vsc.scratch_buf ⋆
                    ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsc ⋆ R) mc := by
                  rw [fs_carve_scr] at hmc; framecalc
                clear hmc
                refine wp_join_group (ts := [i32]) (fun (_bit, ()) mb => mb = mc)
                  (fun _ ⟨bit, ⟨⟩⟩ mb hmb => by
                    subst mb
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        let scr_n := (vsc.scratch_buf.set (2 * ncand.toNat)
                          ((msz <<< 1#32) ||| bit)).set (2 * ncand.toNat + 1)
                          (p.setWidth 32)
                        let vsn := vsc.set .scratch_buf scr_n
                        have hstn := fs_coreState_set_arr hstc (a := .scratch_buf) (xs := scr_n)
                          (by decide)
                          (by unfold expectedArrLen; dsimp only [scr_n]
                              exact List.length_set.trans
                                (List.length_set.trans (hsc_c ▸ hscr_len)))
                        have hpairs' := fs_congPairsOk_push hpairs (key := (msz <<< 1#32) ||| bit)
                          (cr := p.setWidth 32) (by omega) (by rw [hp_32n]; exact hp_ref0)
                        refine ⟨vsn, by rw [hnc1]; omega, hstn, hclrc,
                          by rw [hnc1]; exact hpairs', ?_⟩
                        rw [fs_carve_scr h vsn]
                        have hrest : ArrSet h
                            (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsn =
                            ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsc :=
                          ArrSet.congr_vals fun a ha => by
                            have hf := (List.mem_filter.mp ha).2
                            simp only [decide_eq_true_eq] at hf
                            exact ArrVals.get_set_ne (a := .scratch_buf) (b := a) vsc
                              (fun he => hf (by subst he; decide)) _
                        rw [hrest]
                        have hsc_e : vsn.scratch_buf = (vsc.scratch_buf.set (2 * ncand.toNat)
                          ((msz <<< 1#32) ||| bit)).set (2 * ncand.toNat + 1)
                          (p.setWidth 32) := rfl
                        rw [hsc_e, ← hnc21, ← hnc2]
                        fold_pk; framecalc)
                  (fun Jbit hJbit => by
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact rfl
                      · ftactic => exact rfl)
            · ftactic => exact ⟨vsc, hnc_le, hstc, hclrc, hpairs, hmc⟩
      · ftactic => exact hJc1 h vsc mc rfl rfl hstc hclrc hpairs hmc

private theorem fs_pass1_step_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mp : Mem 64} {hp : BitVec 64}
    {tl maxCand p np ncand ticks : Val i64} {hdr sz : Val i32}
    {Jp : Cont [i64, i64, i64]}
    (hmaxc_eq : maxCand.toNat = h.scratch_cap.toNat / 2)
    (hnc_le : ncand.toNat ≤ maxCand.toNat)
    (htk1 : (ticks + 1).toNat = ticks.toNat + 1) (htk_lt : ticks.toNat < tl.toNat)
    (hp_32n : (p.setWidth 32).toNat = p.toNat)
    (hp_ref0 : p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsz_eq : arenaClauseSize vs.arena p.toNat = sz.toNat)
    (hnp_n : np.toNat = arenaNextOff vs.arena h.arena_len.toNat p.toNat)
    (hnp_bds : p.toNat < arenaNextOff vs.arena h.arena_len.toNat p.toNat ∧
      arenaNextOff vs.arena h.arena_len.toNat p.toNat ≤ h.arena_len.toNat)
    (hnp_mem : arenaNextOff vs.arena h.arena_len.toNat p.toNat = h.arena_len.toNat ∨
      arenaNextOff vs.arena h.arena_len.toNat p.toNat ∈
        arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hpairs : CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vs.scratch_buf ncand.toNat)
    (hhdr_eq : ∀ hp_arr : p.toNat < vs.arena.length, vs.arena[p.toNat]'hp_arr = hdr)
    (hmp : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mp)
    (hJp : ∀ (h' : FullHdr) (vs' : ArrVals) (np' ncand' ticks' : Val i64) (m' : Mem 64),
      h'.CfgEq h → h'.arena_len = h.arena_len → p.toNat < np'.toNat →
      np'.toNat ≤ h'.arena_len.toNat →
      (np'.toNat = h'.arena_len.toNat ∨
        np'.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) →
      ncand'.toNat ≤ maxCand.toNat → ticks'.toNat ≤ tl.toNat →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
        vs'.scratch_buf ncand'.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' →
      Jp (np', ncand', ticks', ()) m')
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fs_pass1_step_expr hp h.cur_vars h.repr h.min_clr h.arena h.values h.lit_mark
      h.tmp_lits h.scratch_buf maxCand p np ncand (ticks + 1#64) hdr sz Jp) mp := by
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hwf := hst.core.witness.arena.refs_wf p.toNat hp_ref
  have har_le := hst.core.bounds.arena_len_le
  unfold fs_pass1_step_expr
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hJp h vs np ncand (ticks + 1) mp rfl rfl (by rw [hnp_n]; exact hnp_bds.1)
          (by rw [hnp_n]; exact hnp_bds.2) (by rw [hnp_n]; exact hnp_mem) hnc_le
          (by rw [htk1]; omega) hst hlm hpairs hmp
    · ftactic =>
        have hgarb0 : (hdr &&& 524288#32) = 0#32 := by assumption
        have hng_p : arenaClauseGarb vs.arena p.toNat = false := by
          unfold arenaClauseGarb arenaHdr
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hhdr_eq (by omega)]
          exact fs_garb_false_of_and hgarb0
        have hsz_cv : sz.toNat ≤ h.cur_vars.toNat := by
          rw [← hsz_eq]; exact fs_size_cv_le har_len hst.core hp_ref hng_p
        refine wp_join_group (ts := [.bool, .bool, .bool, .bool, i32, i32])
          (fun (sat, taut, _c_mch, ovf, msz, _k, ()) mk => ∃ repr_k tmp_k lm_k,
            let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set
              .lit_mark lm_k
            CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsk ∧
            msz.toNat ≤ h.cur_vars.toNat ∧
            FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k ∧
            (sat = false → taut = false → ovf = false →
              FsRedSem F_cur vs.arena tmp_k p.toNat sz.toNat msz.toNat) ∧
            (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsk ⋆ R) mk) ?_
          (fun Jk1 hJk1 =>
            fs_pass1_k_wp Γ hFind hst hlm hp_ref hng_p hsz_eq hmp
              fun sat taut c_mch ovf msz k_r mk h =>
                hJk1 (sat, taut, c_mch, ovf, msz, k_r, ()) mk h)
        rintro _ ⟨sat, taut, c_mch, ovf, msz, _k, ⟨⟩⟩ mk
          ⟨repr_k, tmp_k, lm_k, hstk, hmsz_cv, hmk_ok, hsem_ok, hmk⟩
        exact fs_pass1_post_wp Γ hAddUnit hmaxc_eq hnc_le htk1 htk_lt hp_32n
          hp_ref0 hp_ref hng_p hsz_eq (fun _ => hhdr_eq _) hnp_n hnp_bds hnp_mem hst
          hpairs hstk hmsz_cv hmk_ok hsem_ok hmk hJp hQ

private theorem fs_pass1_body_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mp : Mem 64} {hp : BitVec 64}
    {tl maxCand lastIrred p ncand ticks : Val i64}
    {Jp : Cont [i64, i64, i64]} {JpEx : Cont []}
    (hmaxc_eq : maxCand.toNat = h.scratch_cap.toNat / 2)
    (hnc_le : ncand.toNat ≤ maxCand.toNat)
    (_hp_le : p.toNat ≤ h.arena_len.toNat)
    (hp_mem : p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (_htk_le : ticks.toNat ≤ tl.toNat) (htl_le : tl.toNat ≤ 0x7FFFFFFFFFFFFFFF)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hpairs : CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vs.scratch_buf ncand.toNat)
    (hmp : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mp)
    (hJp : ∀ (h' : FullHdr) (vs' : ArrVals) (np' ncand' ticks' : Val i64) (m' : Mem 64),
      h'.CfgEq h → h'.arena_len = h.arena_len → p.toNat < np'.toNat →
      np'.toNat ≤ h'.arena_len.toNat →
      (np'.toNat = h'.arena_len.toNat ∨
        np'.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) →
      ncand'.toNat ≤ maxCand.toNat → ticks'.toNat ≤ tl.toNat →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
        vs'.scratch_buf ncand'.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' →
      Jp (np', ncand', ticks', ()) m')
    (hJpEx : JpEx () mp)
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fs_pass1_body_expr hp h.cur_vars tl h.repr h.min_clr h.arena h.values h.lit_mark
      h.tmp_lits h.scratch_buf maxCand lastIrred p ncand ticks Jp JpEx) mp := by
  have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hac := hst.core.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hsc := hst.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hcv_le := hst.core.bounds.cur_vars_le
  have har_le := hst.core.bounds.arena_len_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
    hst.arr_lens .scratch_buf (by decide)
  have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hst.arr_lens .tmp_lits (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hst.arr_lens .lit_mark (by decide)
  unfold fs_pass1_body_expr
  sym =>
    fsteps_nogrp
    ftactic =>
      have hp_lt : p.toNat < h.arena_len.toNat := by assumption
      have htk_lt : ticks.toNat < tl.toNat := by assumption
      have htk1 : (ticks + 1).toNat = ticks.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hp_ref0 : p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat :=
        hp_mem.resolve_left (by omega)
      have hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
        hst.arena_refs.symm ▸ hp_ref0
      have hwf := hst.core.witness.arena.refs_wf p.toNat hp_ref
      have hp_32n : (p.setWidth 32).toNat = p.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      have hm_ar : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
          ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vs ⋆ R) mp := by
        rw [fs_carve_arena] at hmp; exact sep_cast hmp (by ac_rfl)
      clear hmp
      sym =>
        fsteps_nogrp
        · ftactic =>
            c0_hcall hNext
            refine ⟨h, vs.arena, ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vs ⋆ R,
              cg_arenaOk_of_dense hst.core.bounds har_len,
              (by fold_pk; framecalc), ?_⟩
            let np_nat := arenaNextOff vs.arena h.arena_len.toNat p.toNat
            have hnp_bds : p.toNat < np_nat ∧ np_nat ≤ h.arena_len.toNat := by
              dsimp only [np_nat]
              exact ⟨by have := hwf.2.1; have := hwf.2.2.1; omega, hwf.2.2.2.1⟩
            let np32 := BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat
              (p.setWidth 32).toNat)
            let np := np32.setWidth 64
            have hnp_n : np.toNat = np_nat := by
              dsimp only [np, np32, np_nat]
              rw [hp_32n, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hnp_mem : np_nat = h.arena_len.toNat ∨
                np_nat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat := by
              have h1 := cg_arenaClauseRefs_next_or_end hst.core.witness.arena hp_ref
              exact h1.elim Or.inl fun h2 => Or.inr (hst.arena_refs ▸ h2)
            let hdr := vs.arena[p.toNat]'(by omega)
            let sz := vs.arena[p.toNat + 2]'(by omega)
            have hsz_eq : arenaClauseSize vs.arena p.toNat = sz.toNat := by
              unfold arenaClauseSize
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            sym =>
              fsteps_nogrp
              ftactic =>
                have hm_full : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mp := by
                  rw [fs_carve_arena]; fold_pk; framecalc
                exact fs_pass1_step_wp Γ hAddUnit hFind hmaxc_eq hnc_le htk1 htk_lt hp_32n
                  hp_ref0 hp_ref hsz_eq hnp_n hnp_bds hnp_mem hst hlm hpairs
                  (fun _ => rfl) hm_full hJp hQ

/-! ## 2. Entry Theorem (`kissat_congruence_forward_subsume_wp`) -/

public theorem kissat_congruence_forward_subsume_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hSortPairs : Γ.Has "kissat_congruence_sort_pairs" congSortPairsSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec) :
    ∀ args m Q X, congFwdSubsumeSpec args m Q X →
      Func.wp Γ kissat_congruence_forward_subsume_body args m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m0 Q X ⟨F0, F_cur, h0, vs0, R, hlen0, hcore0, hlm0, hrepr0, hm0, hQ⟩
  have hst0 := cg_coreState_init hlen0 hcore0 hrepr0
  have hmx := hcore0.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hac := hcore0.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hwc := hcore0.bounds.wcap_lt; unfold dimacsBound at hwc
  have hsc := hcore0.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hcv_le := hcore0.bounds.cur_vars_le
  have har_le := hcore0.bounds.arena_len_le
  have hwl_le := hcore0.bounds.wlen_le
  unfold Func.wp kissat_congruence_forward_subsume_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := []) (fun () mj => mj = m0 ∧
          (h0.inconsistent ≠ 0#64 ∨ h0.ant_sz ≠ 0#64))
        (fun _ ⟨⟩ mj ⟨hmj, _⟩ => by
          subst mj
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [i64]) (fun (r, ()) mr => mr = m0 ∧
                  (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat))
                (fun _ ⟨r, ⟨⟩⟩ mr ⟨hmr, hr_dom, huns⟩ => by
                  subst mr
                  sym =>
                    fsteps_nogrp
                    ftactic => exact fs_exit_eq hQ hst0 hlm0 hr_dom huns hm0)
                (fun Jret hJret => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact ⟨rfl, Or.inr rfl, fun _ =>
                          cg_unsat_of_inconsistent hcore0.witness (by assumption)⟩
                    · ftactic => exact ⟨rfl, Or.inl rfl, fun h => by cases h⟩))
        ?_
      intro Jearly hJearly
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, Or.inl (by assumption)⟩
        · ftactic => exact ⟨rfl, Or.inr (by assumption)⟩
        · ftactic =>
            refine wp_join_group (ts := [i64]) (fun (tl, ()) mtl => mtl = m0 ∧
                tl.toNat ≤ 0x7FFFFFFFFFFFFFFF) ?_
              (fun Jtl hJtl => by
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, by decide⟩
                  · ftactic =>
                      have hle : tick_lim.toNat ≤ 0x7FFFFFFFFFFFFFFF := by
                        have hc : ¬ 0x7FFFFFFFFFFFFFFF < tick_lim.toNat := by assumption
                        omega
                      exact ⟨rfl, hle⟩)
            rintro _ ⟨tl, ⟨⟩⟩ mtl ⟨hmtl, htl_le⟩; subst mtl
            sym =>
              fsteps_nogrp
              · ftactic => exact fs_exit_eq hQ hst0 hlm0 (Or.inl rfl) (fun h => by cases h) hm0
              · ftactic => exact fs_exit_eq hQ hst0 hlm0 (Or.inl rfl) (fun h => by cases h) hm0
              · ftactic =>
                  refine fs_mch_init_wp Γ hFind hst0 hm0
                    fun _i2 hmch vs2 m2 hst2 ha2 hv2 ht2 hl2 hs2 hwv2 hws2 hw22 hm2 => by
                    have hlm2 : CongLitMarksClear h0.max_vars.toNat vs2.lit_mark := by
                      rw [hl2]; exact hlm0
                    dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine fs_last_irred_wp Γ hNext hst2 hm2 fun last_irred _p_f => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact fs_exit_eq hQ hst2 hlm2 (Or.inl rfl)
                                    (fun h => by cases h) hm2
                              · ftactic =>
                                  have hmaxc_n : (h0.scratch_cap >>>
                                      BitVec.signExtend 64 1#32).toNat =
                                      h0.scratch_cap.toNat / 2 := by
                                    rw [show (h0.scratch_cap >>> BitVec.signExtend 64 1#32) =
                                        h0.scratch_cap >>> (1 : Nat) from rfl,
                                      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                                      Nat.pow_one]
                                  refine wp_loop_inv (ts := [i64, i64, i64])
                                    (fun (p, ncand, ticks, ()) mp => ∃ hp_s vsp,
                                      hp_s.CfgEq h0 ∧ hp_s.arena_len = h0.arena_len ∧
                                      p.toNat ≤ hp_s.arena_len.toNat ∧
                                      (p.toNat = hp_s.arena_len.toNat ∨
                                        p.toNat ∈ arenaClauseRefs vs0.arena
                                          h0.arena_len.toNat) ∧
                                      ncand.toNat ≤ h0.scratch_cap.toNat / 2 ∧
                                      ticks.toNat ≤ tl.toNat ∧
                                      CongCoreState F0 F_cur congFwdSubsumeArrs h0 hp_s vs0
                                        vsp ∧
                                      CongLitMarksClear hp_s.max_vars.toNat vsp.lit_mark ∧
                                      CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs
                                        vs0.arena h0.arena_len.toNat) vsp.scratch_buf
                                        ncand.toNat ∧
                                      (Eq (hp_s.At hp) ⋆ ArrSet hp_s congFwdSubsumeArrs vsp ⋆
                                        R) mp)
                                    (fun p _ => h0.arena_len.toNat - p.1.toNat)
                                    (fun Jp hJp => by
                                      have h0_mem : 0 = h0.arena_len.toNat ∨
                                          0 ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat :=
                                        (Nat.eq_zero_or_pos h0.arena_len.toNat).elim
                                          (fun hz => Or.inl hz.symm) fun hpos =>
                                          Or.inr (cg_arenaClauseRefs_zero_mem
                                            hcore0.witness.arena hpos)
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          exact ⟨h0, vs2, rfl, rfl, Nat.zero_le _, h0_mem,
                                            Nat.zero_le _, Nat.zero_le _, hst2, hlm2,
                                            fun _ h => absurd h (Nat.not_lt_zero _), hm2⟩)
                                    (fun Jp (p, ncand, ticks, ()) mp ⟨hp_s, vsp, hcfg_p, hal_p,
                                      hp_le, hp_mem, hnc_le, htk_le, hst_p, hlm_p, hpairs_p,
                                      hm_p⟩ ihp => ?_)
                                  have hsc_p : hp_s.scratch_cap = h0.scratch_cap :=
                                    (congrArg FullHdrCfg.scratch_cap hcfg_p).symm
                                  refine wp_join_group (ts := []) (fun () me => me = mp)
                                    ?_ ?_
                                  · rintro _ ⟨⟩ me hme; subst me
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hu := cg_unsat_of_inconsistent hst_p.core.witness
                                            (by assumption)
                                          exact fs_exit_eq hQ hst_p hlm_p (Or.inr rfl)
                                            (fun _ => hu) hm_p
                                      · ftactic =>
                                          refine wp_join_group (ts := []) (fun () mf => mf = mp)
                                            (fun _ ⟨⟩ mf hmf => by
                                              subst mf
                                              exact fs_finish_dense_prop_wp Γ hDenseProp hst_p hlm_p
                                                hm_p fun r hf vsf mf hstf hlmf hr huns hmf =>
                                                fs_exit_eq hQ hstf hlmf hr huns hmf) ?_
                                          intro Jsct hJsct
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => exact rfl
                                            · ftactic => exact rfl
                                            · ftactic =>
                                                have hnc_gt1 : 1 < ncand.toNat := by
                                                  have hc : ¬ ncand.toNat ≤
                                                      (1 : BitVec 64).toNat := by
                                                    assumption
                                                  rw [show (1 : BitVec 64).toNat = 1 from rfl] at hc
                                                  omega
                                                have hsc_e_len : vsp.scratch_buf.length =
                                                    hp_s.scratch_cap.toNat :=
                                                  hst_p.arr_lens .scratch_buf (by decide)
                                                have hmv_e : hp_s.max_vars = h0.max_vars :=
                                                  (congrArg FullHdrCfg.max_vars hcfg_p).symm
                                                have hm_sc_e : (Eq (hp_s.At hp) ⋆
                                                    array (t := i32) hp_s.scratch_buf
                                                      vsp.scratch_buf ⋆
                                                    ArrSet hp_s (congFwdSubsumeArrs.filter
                                                      (· ∉ [.scratch_buf])) vsp ⋆ R) mp := by
                                                  rw [fs_carve_scr] at hm_p; framecalc
                                                clear hm_p
                                                dsimp only
                                                c0_hcall hSortPairs
                                                refine ⟨fun _ cr =>
                                                    cr.toNat ∈ arenaClauseRefs vs0.arena
                                                      h0.arena_len.toNat,
                                                  vsp.scratch_buf, _,
                                                  by have := hsc_p ▸ hsc
                                                     have := hsc_p ▸ hnc_le
                                                     rw [hsc_e_len]; omega,
                                                  by have := hsc_p ▸ hsc
                                                     rw [hsc_e_len]; omega,
                                                  hpairs_p, by
                                                    rw [show h0.scratch_buf = hp_s.scratch_buf from
                                                      congrArg FullHdrCfg.scratch_buf hcfg_p]
                                                    framecalc,
                                                  fun scr_s m_s hscrl_s hpairs_s _ hm_s => ?_⟩
                                                let vss := vsp.set .scratch_buf scr_s
                                                have hsts := fs_coreState_set_arr hst_p
                                                  (a := .scratch_buf) (by decide)
                                                  (by dsimp only [expectedArrLen]
                                                      exact hscrl_s.trans hsc_e_len)
                                                have hlms : CongLitMarksClear hp_s.max_vars.toNat
                                                    vss.lit_mark := hlm_p
                                                have hm_s' : (Eq (hp_s.At hp) ⋆ ArrSet hp_s
                                                    congFwdSubsumeArrs vss ⋆ R) m_s := by
                                                  rw [fs_carve_scr hp_s vss]
                                                  have hrest : ArrSet hp_s
                                                      (congFwdSubsumeArrs.filter
                                                        (· ∉ [.scratch_buf])) vss =
                                                      ArrSet hp_s (congFwdSubsumeArrs.filter
                                                        (· ∉ [.scratch_buf])) vsp :=
                                                    ArrSet.congr_vals fun a ha => by
                                                      have hf := (List.mem_filter.mp ha).2
                                                      simp only [decide_eq_true_eq] at hf
                                                      exact ArrVals.get_set_ne
                                                        (a := .scratch_buf) (b := a) vsp
                                                        (fun heq => hf (by subst heq; decide))
                                                        _
                                                  rw [hrest]
                                                  rw [show hp_s.scratch_buf = h0.scratch_buf from
                                                    (congrArg FullHdrCfg.scratch_buf hcfg_p).symm]
                                                  have hvss_scr : vss.scratch_buf = scr_s := rfl
                                                  rw [hvss_scr]
                                                  fold_pk; framecalc
                                                clear hm_s
                                                have hw2_s : vss.work_stk2.length =
                                                    2 * hp_s.max_vars.toNat :=
                                                  hsts.arr_lens .work_stk2 (by decide)
                                                have hcv_e : hp_s.cur_vars = h0.cur_vars :=
                                                  hst_p.hdr.cur_vars
                                                have hm_w2 : (Eq (hp_s.At hp) ⋆
                                                    array (t := i32) hp_s.work_stk2 vss.work_stk2 ⋆
                                                    ArrSet hp_s (congFwdSubsumeArrs.filter
                                                      (· ∉ [.work_stk2])) vss ⋆ R) m_s := by
                                                  rw [fs_carve_w2] at hm_s'; framecalc
                                                clear hm_s'
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    refine wp_loop_inv (ts := [i64])
                                                      (fun (io, ()) mio => ∃ vsio,
                                                        io.toNat ≤ 2 * h0.cur_vars.toNat ∧
                                                        CongCoreState F0 F_cur
                                                          congFwdSubsumeArrs h0 hp_s vs0 vsio ∧
                                                        CongLitMarksClear hp_s.max_vars.toNat
                                                          vsio.lit_mark ∧
                                                        CongPairsOk (fun _ cr => cr.toNat ∈
                                                          arenaClauseRefs vs0.arena
                                                            h0.arena_len.toNat)
                                                          vsio.scratch_buf ncand.toNat ∧
                                                        (Eq (hp_s.At hp) ⋆
                                                          array (t := i32) hp_s.work_stk2
                                                            vsio.work_stk2 ⋆
                                                          ArrSet hp_s (congFwdSubsumeArrs.filter
                                                            (· ∉ [.work_stk2])) vsio ⋆ R) mio)
                                                      (fun (io, ()) _ =>
                                                        2 * h0.cur_vars.toNat - io.toNat)
                                                      (fun Jo hJo => by
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            exact ⟨vss, Nat.zero_le _, hsts,
                                                              hlms, hpairs_s, hm_w2⟩)
                                                      (fun Jo (io, ()) mio ⟨vsio, hio_le, hstio,
                                                        hlmio, hpairsio, hmio⟩ iho => ?_)
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          have hio_lt : io.toNat <
                                                              2 * h0.cur_vars.toNat := by
                                                            assumption
                                                          have hio1 : (io + 1).toNat =
                                                              io.toNat + 1 := by
                                                            rw [BitVec.toNat_add,
                                                              show (1 : BitVec 64).toNat = 1 from
                                                                rfl,
                                                              Nat.mod_eq_of_lt (by omega)]
                                                          have hw2_io : vsio.work_stk2.length =
                                                              2 * hp_s.max_vars.toNat :=
                                                            hstio.arr_lens .work_stk2 (by decide)
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic => rw [hio1]; omega
                                                            · ftactic =>
                                                                let vsio' := vsio.set .work_stk2
                                                                  (vsio.work_stk2.set io.toNat
                                                                    0#32)
                                                                have hstio' := fs_coreState_set_arr
                                                                  hstio (a := .work_stk2)
                                                                  (xs := vsio.work_stk2.set
                                                                    io.toNat 0#32)
                                                                  (by decide)
                                                                  (by unfold expectedArrLen
                                                                      exact List.length_set.trans
                                                                        hw2_io)
                                                                have hrest : ArrSet hp_s
                                                                    (congFwdSubsumeArrs.filter
                                                                      (· ∉ [.work_stk2])) vsio' =
                                                                    ArrSet hp_s
                                                                      (congFwdSubsumeArrs.filter
                                                                        (· ∉ [.work_stk2]))
                                                                      vsio :=
                                                                  ArrSet.congr_vals fun a ha => by
                                                                    have hf :=
                                                                      (List.mem_filter.mp ha).2
                                                                    simp only [decide_eq_true_eq]
                                                                      at hf
                                                                    exact ArrVals.get_set_ne
                                                                      (a := .work_stk2) (b := a)
                                                                      vsio (fun heq => hf (by
                                                                        subst heq; decide))
                                                                      _
                                                                refine ⟨vsio', by rw [hio1]; omega,
                                                                  hstio', hlmio, hpairsio, ?_⟩
                                                                rw [hrest]
                                                                have hvsio_e : vsio'.work_stk2 =
                                                                    vsio.work_stk2.set io.toNat
                                                                      0#32 := rfl
                                                                rw [hvsio_e]
                                                                try rw [← ‹_ = vsio.work_stk2.set
                                                                  io.toNat 0#32›]
                                                                fold_pk; framecalc
                                                      · ftactic =>
                                                          have hm_p2 : (Eq (hp_s.At hp) ⋆
                                                              ArrSet hp_s congFwdSubsumeArrs vsio ⋆
                                                              R) mio := by
                                                            rw [fs_carve_w2]; framecalc
                                                          refine (congrArg (fun e => wp Γ Q X e
                                                            mio) ?_).mpr
                                                            (fs_pass2_wp Γ hAddUnit hFind
                                                              hWatchPush hDenseProp (iInit := io)
                                                              hnc_gt1 (hsc_p ▸ hnc_le) htk_le
                                                              htl_le hstio hlmio hpairsio hm_p2
                                                              fun r h' vs' m' hst' hlm' hr huns
                                                                hm' =>
                                                                fs_exit_eq hQ hst' hlm' hr huns
                                                                  hm')
                                                          unfold fs_pass2_expr fs_pass2_body_expr
                                                            fs_pass2_push_expr fs_flush_expr
                                                            fs_finish_dense_prop_expr
                                                            fs_subsumption_expr fs_sub_wp_expr
                                                            fs_sub_occ_expr fs_sub_dj_expr
                                                            fs_reduce_k_expr fs_clear_lm_expr
                                                            fs_find_fast_expr
                                                          dsimp only
                                                          rw [show h0.repr = hp_s.repr from
                                                              congrArg FullHdrCfg.repr hcfg_p,
                                                            show h0.arena = hp_s.arena from
                                                              congrArg FullHdrCfg.arena hcfg_p,
                                                            show h0.values = hp_s.values from
                                                              congrArg FullHdrCfg.values hcfg_p,
                                                            show h0.lit_mark = hp_s.lit_mark from
                                                              congrArg FullHdrCfg.lit_mark hcfg_p,
                                                            show h0.tmp_lits = hp_s.tmp_lits from
                                                              congrArg FullHdrCfg.tmp_lits hcfg_p,
                                                            show h0.scratch_buf = hp_s.scratch_buf
                                                              from congrArg FullHdrCfg.scratch_buf
                                                                hcfg_p,
                                                            show h0.work_stk2 = hp_s.work_stk2 from
                                                              congrArg FullHdrCfg.work_stk2 hcfg_p,
                                                            show h0.watch_vec = hp_s.watch_vec from
                                                              congrArg FullHdrCfg.watch_vec hcfg_p,
                                                            show h0.watch_stk = hp_s.watch_stk from
                                                              congrArg FullHdrCfg.watch_stk hcfg_p,
                                                            hcv_e]
                                                          rfl
                                  · intro JpEx hJpEx
                                    refine (congrArg (fun e => wp Γ Q X e mp) ?_).mpr
                                      (fs_pass1_body_wp Γ hNext hAddUnit hFind (h := hp_s)
                                        (maxCand := h0.scratch_cap >>> BitVec.signExtend 64 1#32)
                                        (lastIrred := last_irred)
                                        (hsc_p ▸ hmaxc_n) (hsc_p ▸ hnc_le) hp_le
                                        (hal_p ▸ hp_mem) htk_le htl_le hst_p hlm_p hpairs_p hm_p
                                        (fun h' vs' np' nc' tk' m' hcfg' hal' hlt_np hnp_le
                                          hnp_mem hnc' htk' hst' hlm' hpairs' hm' =>
                                          ihp (np', nc', tk', ()) m'
                                            (by dsimp only at *; rw [hal'] at hnp_le
                                                rw [← hal_p]; omega)
                                            ⟨h', vs', hcfg'.trans hcfg_p, hal'.trans hal_p,
                                              hnp_le, hal_p ▸ hnp_mem, hsc_p ▸ hnc', htk', hst',
                                              hlm', hpairs', hm'⟩)
                                        (hJpEx () mp rfl)
                                        fun r h' vs' m' hst' hlm' hr huns hm' =>
                                          fs_exit_eq hQ hst' hlm' hr huns hm')
                                    unfold fs_pass1_body_expr fs_pass1_step_expr fs_pass1_post_expr
                                      fs_pass1_k_expr fs_find_fast_expr fs_clear_lm_expr
                                    dsimp only
                                    rw [show h0.cur_vars = hp_s.cur_vars from
                                        hst_p.hdr.cur_vars.symm,
                                      show h0.repr = hp_s.repr from
                                        congrArg FullHdrCfg.repr hcfg_p,
                                      show h0.min_clr = hp_s.min_clr from
                                        congrArg FullHdrCfg.min_clr hcfg_p,
                                      show h0.arena = hp_s.arena from
                                        congrArg FullHdrCfg.arena hcfg_p,
                                      show h0.values = hp_s.values from
                                        congrArg FullHdrCfg.values hcfg_p,
                                      show h0.lit_mark = hp_s.lit_mark from
                                        congrArg FullHdrCfg.lit_mark hcfg_p,
                                      show h0.tmp_lits = hp_s.tmp_lits from
                                        congrArg FullHdrCfg.tmp_lits hcfg_p,
                                      show h0.scratch_buf = hp_s.scratch_buf from
                                        congrArg FullHdrCfg.scratch_buf hcfg_p]
                                    rfl
                      · ftactic =>
                          exact fs_exit_eq hQ hst2 hlm2 (Or.inl rfl) (fun h => by cases h) hm2

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
