/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_deduce
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_recompute_and_promote
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_subsumes_binary
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_subsumes_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DeduceBfs
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_vivify_deduce` (`Proofs.Vivify.kissat_vivify_deduce`)

- `dedP1Expr` / `ded_p1_wp`: BFS seeding (implied literal, binary conflict, or large conflict
  clause) followed by the phase-2 BFS `ded_p2_wp`,
- `kissat_vivify_deduce_wp`: the `lit_mark` loop over `tmp_lits[0 ..< sz)`, the `ant_sz`/`res_sz`
  initialisation, and the exit-contract transport to `vivDeduceSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify

/-! ## 1. Seeding -/

/-- Opaque-to-the-stepper wrapper of `dedP1bBinExpr`. -/
private noncomputable def dedP1bBinD
    (hp pVars pMark pLevel pWs1 : Val i64) (Jexit : Cont [i64]) :
    Expr Val Cont [i32] :=
  dedP1bBinExpr hp pVars pMark pLevel pWs1 Jexit

/-- Seeding (`J27` entry) and phase-2 BFS (`J27` body). -/
private noncomputable def dedP1Expr
    (hp pMark pLitMark pTmp pLevel pArena pRsns pWs1 pWs2 pVars : Val i64)
    (cref sz implied : Val i32) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i32]]) (fun _ => Blocks.cons (fun p28 =>
    dedP2BodyExpr hp pMark pLitMark pTmp pLevel pArena pRsns pWs1 pWs2 pVars
      cref sz implied p28.fst p28.snd.fst) Blocks.nil) fun J27 =>
  dfv (OpCode.cmp .ne i32 .bool (by decide))
    (Arg.var implied, Arg.imm 4294967295, ()) fun p28 =>
  Expr.jnz (Arg.var p28.fst)
    (dfv (OpCode.lshr i32) (Arg.var implied, Arg.imm 1, ()) fun p29 =>
     Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p31 =>
       dfv (OpCode.zext 32 64) (Arg.imm (t := i32) 0, ()) fun p32 =>
       dfv (OpCode.mul i64) (Arg.var p32.fst, Arg.imm 4, ()) fun p33 =>
       dfv (OpCode.add i64) (Arg.var pWs2, Arg.var p33.fst, ()) fun p34 =>
       Expr.store (Arg.var implied) (Arg.var p34.fst)
         (dfv (OpCode.add i32) (Arg.imm (t := i32) 0, Arg.imm 1, ()) fun p35 =>
          Expr.jump J27.fst (Arg.var p31.fst, Arg.var p35.fst, ()))) Blocks.nil) fun J30 =>
     dfv (OpCode.zext 32 64) (Arg.var p29.fst, ()) fun p31 =>
     dfv (OpCode.cmp .ult i64 .bool (by decide))
       (Arg.var p31.fst, Arg.var pVars, ()) fun p32 =>
     Expr.jnz (Arg.var p32.fst)
       (dfv (OpCode.zext 32 64) (Arg.var p29.fst, ()) fun p33 =>
        dfv (OpCode.mul i64) (Arg.var p33.fst, Arg.imm 4, ()) fun p34 =>
        dfv (OpCode.add i64) (Arg.var pLevel, Arg.var p34.fst, ()) fun p35 =>
        Expr.load i32 (Arg.var p35.fst) fun ld36 =>
        dfv (OpCode.cmp .ugt i32 .bool (by decide))
          (Arg.var ld36, Arg.imm 0, ()) fun p37 =>
        Expr.jnz (Arg.var p37.fst)
          (dfv (OpCode.zext 32 64) (Arg.var p29.fst, ()) fun p38 =>
           dfv (OpCode.add i64) (Arg.var pMark, Arg.var p38.fst, ()) fun p39 =>
           dfv (OpCode.trunc 32 8) (Arg.imm (t := i32) 1, ()) fun p40 =>
           Expr.store (Arg.var p40.fst) (Arg.var p39.fst)
             (dfv (OpCode.mul i64) (Arg.imm (t := i64) 0, Arg.imm 4, ()) fun p41 =>
              dfv (OpCode.add i64) (Arg.var pWs1, Arg.var p41.fst, ()) fun p42 =>
              Expr.store (Arg.var p29.fst) (Arg.var p42.fst)
                (dfv (OpCode.add i64) (Arg.imm (t := i64) 0, Arg.imm 1, ()) fun p43 =>
                 Expr.jump J30.fst (Arg.var p43.fst, ()))))
          (Expr.jump J30.fst (Arg.imm 0, ())))
       (Expr.jump J30.fst (Arg.imm 0, ())))
    (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p30 =>
       Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p32 =>
         Expr.jump J27.fst (Arg.var p32.fst, Arg.imm 0, ())) Blocks.nil) fun J31 =>
       dfv (OpCode.add i64) (Arg.var hp, Arg.imm 528, ()) fun p32 =>
       Expr.load i64 (Arg.var p32.fst) fun ld33 =>
       dfv (OpCode.cmp .eq i64 .bool (by decide)) (Arg.var ld33, Arg.imm 1, ()) fun p34 =>
       Expr.jnz (Arg.var p34.fst)
         (dedP1bBinD hp pVars pMark pLevel pWs1 J31.fst)
         (dedP1bLargeExpr hp pVars pMark pLevel pArena pWs1 cref sz p30.fst J31.fst))
       Blocks.nil) fun J29 =>
     dfv (OpCode.add i64) (Arg.var hp, Arg.imm 528, ()) fun p30 =>
     Expr.load i64 (Arg.var p30.fst) fun ld31 =>
     dfv (OpCode.cmp .eq i64 .bool (by decide)) (Arg.var ld31, Arg.imm 2, ()) fun p32 =>
     Expr.jnz (Arg.var p32.fst)
       (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 176, ()) fun p33 =>
        Expr.load i64 (Arg.var p33.fst) fun ld34 =>
        dfv (OpCode.trunc 64 32) (Arg.var ld34, ()) fun p35 =>
        Expr.jump J29.fst (Arg.var p35.fst, ()))
       (Expr.jump J29.fst (Arg.var cref, ())))

private theorem ded_p1_wp (Γ : Env)
    (hPromote : Γ.Has "kissat_recompute_and_promote" vivRecomputePromoteSpec)
    (hSubBin : Γ.Has "kissat_vivify_subsumes_binary" vivSubsumesBinSpec)
    (hSubCl : Γ.Has "kissat_vivify_subsumes_clause" vivSubsumesClSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {R : Mem 64 → Prop} {cref sz implied : Val i32}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivDeduceArrs vs)
    (hw : VivDeduceCoreOk F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hmz : VivMrkZero h.max_vars.toNat vs.mark)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcr_ng : arenaClauseGarb vs.arena cref.toNat = false)
    (hsz_le : sz.toNat ≤ h.max_vars.toNat)
    (htmp_lt : ∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hlm_len : lm.length = 2 * h.max_vars.toNat)
    (hlm_dom : ∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 ≠ 0#8 →
      ∃ t < sz.toNat, (vs.tmp_lits[t]?.getD 0#32).toNat = l)
    (hconfl : implied = 0xFFFFFFFF#32 →
      VivConflictOk F_cur h vs ∨ (h.confl_type = 0#64 ∧
        ∀ l ∈ arenaClauseLits vs.arena cref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8))
    (himp : implied ≠ 0xFFFFFFFF#32 →
      implied.toNat < 2 * h.cur_vars.toNat ∧ vs.values[implied.toNat]?.getD 0#8 = 1#8)
    (hm : (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 0#64 vs vs.arena vs.min_clr vs.work_stk1
      vs.work_stk2 vs.mark lm ⋆ R) m)
    (hQ : DedPost F_cur hp h vs R sz Q) :
    wp Γ Q X (dedP1Expr hp h.mark h.lit_mark h.tmp_lits h.level h.arena h.reason h.work_stk1
      h.work_stk2 h.cur_vars cref sz implied) m := by
  have hmx := hbd.max_vars_lt; have hcv_le := hbd.cur_vars_le
  have hmx' := hmx; unfold dimacsBound at hmx'
  have hmrk_len : vs.mark.length = h.max_vars.toNat := hlen .mark (by decide)
  have hws1_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hws2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hlvl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hmclr : vs.min_clr.length = h.max_vars.toNat := hlen .min_clr (by decide)
  have hq0 : VivQueueOk h vs vs.mark vs.work_stk1 0 :=
    ded_queue_init hmrk_len hws1_len hmz hcv_le
  have har0 : DedArOk F_cur h vs vs.arena := dedArOk_init hlen hw hnd
  dsimp only [dedP1Expr, dfv]
  refine wp_join_group (ts := [i64, i32])
    (fun (qlen_i, olen_i, ()) mi => ∃ (ar mclr : List (BitVec 32)) (mrk : List (BitVec 8))
        (ws1 ws2 : List (BitVec 32)) (asz rsz : BitVec 64),
      DedArOk F_cur h vs ar ∧ mclr.length = h.max_vars.toNat ∧
      VivQueueOk h vs mrk ws1 qlen_i.toNat ∧ ws2.length = 2 * h.max_vars.toNat ∧
      (implied ≠ 0xFFFFFFFF#32 →
        (vs.level[implied.toNat / 2]?.getD 0#32).toNat = 0 ∨
        implied.toNat / 2 ∈ (ws1.take qlen_i.toNat).map BitVec.toNat) ∧
      VivOutOk h vs implied ws1 ws2 0 olen_i.toNat false ∧ DedSubOk h vs asz ∧
      (asz ≠ 0xFFFFFFFFFFFFFFFF#64 → VivDeduceSubWitness F_cur h vs sz.toNat) ∧
      (asz = 0xFFFFFFFFFFFFFFFF#64 →
        VivSeedOk h vs cref implied ws1 ws2 qlen_i.toNat olen_i.toNat false) ∧
      (DedMem hp h asz rsz vs ar mclr ws1 ws2 mrk lm ⋆ R) mi)
    (fun _ (qlen_i, olen_i, ()) mi ⟨ar, mclr, mrk, ws1, ws2, asz, rsz, h1, h2, h3, h4, h5, h6,
        h7, h8, h9, hmi⟩ => by
      rw [Blocks.get_here]
      exact ded_p2_wp Γ hPromote hSubBin hSubCl hbd hlen hw h1 h2 hsz_le htmp_lt hlm_len hlm_dom
        h4 himp h5 hcr_ref hcr_ng hconfl h3 h6 h7 h8 h9 hmi hQ)
    (fun _ hJ27 => ?_)
  simp only [DedMem, sep_assoc] at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have himp_ne : implied ≠ 0xFFFFFFFF#32 := by assumption
        obtain ⟨himp_lt, himp_val⟩ := himp himp_ne
        have hv_div : (implied >>> 1#32).toNat = implied.toNat / 2 := ded_bv32_lshr1_toNat _
        have hws2_pos : 0 < vs.work_stk2.length := by omega
        have hws1_pos : 0 < vs.work_stk1.length := by omega
        have himp_lvl : implied.toNat / 2 < vs.level.length := by omega
        have himp_mrk : implied.toNat / 2 < vs.mark.length := by omega
        refine wp_join_group (ts := [i64])
          (fun (qlen_i, ()) mj => ∃ (mrk_i : List (BitVec 8)) (ws1_i : List (BitVec 32)),
            VivQueueOk h vs mrk_i ws1_i qlen_i.toNat ∧
            ((vs.level[implied.toNat / 2]?.getD 0#32).toNat = 0 ∨
              implied.toNat / 2 ∈ (ws1_i.take qlen_i.toNat).map BitVec.toNat) ∧
            (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 0#64 vs vs.arena vs.min_clr ws1_i vs.work_stk2
              mrk_i lm ⋆ R) mj)
          (fun _ (qlen_i, ()) mj ⟨mrk_i, ws1_i, hq_i, hcov_i, hmj⟩ => by
            rw [Blocks.get_here]
            simp only [DedMem, sep_assoc] at hmj
            have hws2_get0 : (vs.work_stk2.set 0 implied)[0]? = some implied :=
              List.getElem?_set_self hws2_pos
            have ho_0 : VivOutOk h vs implied ws1_i (vs.work_stk2.set 0 implied) 0 1 false := by
              intro _
              refine ⟨by omega, fun i hi => ?_, ?_, fun i hi => ?_,
                fun _ => ⟨Nat.zero_lt_one, hws2_get0⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
              · have hi0 : i = 0 := by omega
                subst hi0; simp [hws2_get0]; exact himp_lt
              · rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
                  (by simpa using hws2_pos)) with ⟨x, xs, hxs⟩
                rw [hxs]; simp
              · have hi0 : i = 0 := by omega
                subst hi0; exact Or.inl ⟨himp_ne, rfl, by simp [hws2_get0]⟩
            have hsd_0 : VivSeedOk h vs cref implied ws1_i (vs.work_stk2.set 0 implied)
                qlen_i.toNat 1 false := by
              intro _; rw [ite_eq_left himp_ne]
              exact List.mem_map.mpr ⟨implied,
                List.mem_iff_getElem?.mpr ⟨0, by rw [List.getElem?_take_of_lt Nat.zero_lt_one,
                  hws2_get0]⟩, rfl⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ⟨vs.arena, vs.min_clr, mrk_i, ws1_i, vs.work_stk2.set 0 implied, _, _, har0,
                  hmclr, hq_i, by simp [hws2_len], fun _ => hcov_i, ho_0, dedSubOk_none h vs,
                  fun h => absurd rfl h, fun _ => hsd_0, by framecalc⟩)
          (fun _ hJ30 => ?_)
        have hv_div' : (implied >>> (1 : BitVec 32)).toNat = implied.toNat / 2 :=
          ded_bv32_lshr1_toNat _
        have hv_cv : (implied >>> 1#32).toNat < h.cur_vars.toNat := by rw [hv_div]; omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hpos0 : (0 : BitVec 32).toNat < (vs.level[implied.toNat / 2]'himp_lvl).toNat :=
                by assumption
              have hpos : 0 < (vs.level[(implied >>> 1#32).toNat]?.getD 0#32).toNat := by
                rw [hv_div, List.getElem?_eq_getElem himp_lvl, Option.getD_some]; exact hpos0
              have hmrk0 : vs.mark[(implied >>> 1#32).toNat]?.getD 0#8 = 0#8 :=
                hmz _ (by omega)
              obtain ⟨idx_i, hidx_i, htrl_i⟩ := hw.vals_pos_on_trail implied.toNat himp_lt himp_val
                (by rwa [← hv_div])
              have hstep := ded_push_queue_step hq0 hcv_le hv_cv hpos hmrk0
                ⟨idx_i, hidx_i, by rw [htrl_i, hv_div]⟩
              have hq1 := hstep.2.1
              rw [hv_div] at hq1
              have hmem : implied.toNat / 2 ∈
                  ((vs.work_stk1.set 0 (implied >>> 1#32)).take 1).map BitVec.toNat :=
                List.mem_map.mpr ⟨implied >>> 1#32, List.mem_iff_getElem?.mpr ⟨0, by
                  rw [List.getElem?_take_of_lt Nat.zero_lt_one,
                    List.getElem?_set_self hws1_pos]⟩, hv_div⟩
              exact ⟨_, _, hq1, Or.inr hmem, by framecalc⟩
          · ftactic =>
              have hle0 : ¬(0 : BitVec 32).toNat < (vs.level[implied.toNat / 2]'himp_lvl).toNat :=
                by assumption
              have hlvl0 : (vs.level[implied.toNat / 2]?.getD 0#32).toNat = 0 := by
                rw [List.getElem?_eq_getElem himp_lvl, Option.getD_some]; simp at hle0; omega
              exact ⟨vs.mark, vs.work_stk1, hq0, Or.inl hlvl0, by simpa only [sep_assoc] using hm⟩
          · ftactic =>
              have hge : ¬(implied >>> (1 : BitVec 32)).toNat % 2 ^ 64 < h.cur_vars.toNat := by
                assumption
              rw [hv_div'] at hge; omega
    · ftactic =>
        have himp_eq : implied = 0xFFFFFFFF#32 := by assumption
        have hcf := hconfl himp_eq
        have ho_0 : ∀ ws1_1 : List (BitVec 32),
            VivOutOk h vs implied ws1_1 vs.work_stk2 0 0 false := fun _ _ =>
          ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _), by simp,
            fun i hi => absurd hi (Nat.not_lt_zero _), fun h => absurd himp_eq h,
            fun j hj => absurd hj (Nat.not_lt_zero _)⟩
        refine wp_join_group (ts := [i32])
          (fun (src_cr, ()) mj =>
            src_cr.toNat = (if h.confl_type = 2#64 then h.confl_ref.toNat else cref.toNat) ∧
            src_cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
            arenaClauseGarb vs.arena src_cr.toNat = false ∧
            (h.confl_type ≠ 1#64 → ∀ l ∈ arenaClauseLits vs.arena src_cr.toNat,
              vs.values[l]?.getD 0#8 = 0xFF#8) ∧
            (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 0#64 vs vs.arena vs.min_clr vs.work_stk1
              vs.work_stk2 vs.mark lm ⋆ R) mj)
          (fun _ (src_cr, ()) mj ⟨hsrc_eq, hsrc_ref, hsrc_ng, hfal, hmj⟩ => by
            rw [Blocks.get_here]
            refine wp_join_group (ts := [i64])
              (fun (qlen_v, ()) mk => ∃ (ar mclr : List (BitVec 32)) (mrk1 : List (BitVec 8))
                  (ws1_1 : List (BitVec 32)) (asz1 rsz1 : BitVec 64),
                DedArOk F_cur h vs ar ∧ mclr.length = h.max_vars.toNat ∧
                VivQueueOk h vs mrk1 ws1_1 qlen_v.toNat ∧ DedSubOk h vs asz1 ∧
                (asz1 ≠ 0xFFFFFFFFFFFFFFFF#64 → VivDeduceSubWitness F_cur h vs sz.toNat) ∧
                (asz1 = 0xFFFFFFFFFFFFFFFF#64 →
                  VivSeedOk h vs cref implied ws1_1 vs.work_stk2 qlen_v.toNat 0 false) ∧
                (DedMem hp h asz1 rsz1 vs ar mclr ws1_1 vs.work_stk2 mrk1 lm ⋆ R) mk)
              (fun _ (qlen_v, ()) mk ⟨ar, mclr, mrk1, ws1_1, asz1, rsz1, h1, h2, h3, h4, h5, h6,
                  hmk⟩ => by
                rw [Blocks.get_here]
                exact hJ27 (qlen_v, 0#32, ()) mk ⟨ar, mclr, mrk1, ws1_1, vs.work_stk2, asz1, rsz1,
                  h1, h2, h3, hws2_len, fun h => absurd himp_eq h, ho_0 ws1_1, h4, h5, h6, hmk⟩)
              (fun _ hJ31 => ?_)
            simp only [DedMem, sep_assoc] at hmj
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hct1 : h.confl_type = 1#64 := by assumption
                  have hcw : VivConflictOk F_cur h vs := hcf.resolve_right fun ⟨h0, _⟩ => by
                    rw [hct1] at h0; exact absurd h0 (by decide)
                  exact ded_p1b_bin_wp Γ hSubBin hbd hlen hw hlm_len hlm_dom himp_eq hct1 hcw hq0
                    (by simp only [DedMem, sep_assoc]; exact hmj)
                    fun qlen_v mrk1 ws1_1 asz1 m' h1 h2 h3 h4 hm' => hJ31 (qlen_v, ()) m'
                      ⟨vs.arena, vs.min_clr, mrk1, ws1_1, asz1, 0#64, har0, hmclr, h1,
                        h3.elim (fun e => e ▸ dedSubOk_none h vs) (fun e => e ▸ dedSubOk_bin h vs),
                        h4, h2, hm'⟩
              · ftactic =>
                  have hct_ne1 : ¬h.confl_type = 1#64 := by assumption
                  exact ded_p1b_large_wp Γ hPromote hSubCl hbd hlen hw hnd hlm_len hlm_dom himp_eq
                    hct_ne1 hsrc_eq hsrc_ref hsrc_ng (hfal hct_ne1) hq0
                    (by simp only [DedMem, sep_assoc]; exact hmj)
                    fun qlen_v ar mclr mrk1 ws1_1 asz1 rsz1 m' h1 h2 h3 h4 h5 h6 hm' =>
                      hJ31 (qlen_v, ()) m' ⟨ar, mclr, mrk1, ws1_1, asz1, rsz1, h1, h2, h3, h5, h6,
                        h4, hm'⟩)
          (fun _ hJ29 => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hct2 : h.confl_type = 2#64 := by assumption
              rcases hcf with (⟨hct1, _⟩ | ⟨_, href_c, hng_c, hfal_c⟩) | ⟨hct0, _⟩
              · exact absurd (hct1.symm.trans hct2) (by decide)
              · have hal := hbd.arena_len_le
                have hca := hbd.arena_cap_lt; unfold dimacsBound at hca
                have hb := (har0.bd hal href_c).1
                have hcr64 : (BitVec.setWidth 32 h.confl_ref).toNat = h.confl_ref.toNat := by
                  simp only [BitVec.toNat_setWidth]; omega
                exact ⟨by rw [hcr64]; simp [hct2], by rw [hcr64]; exact href_c,
                  by rw [hcr64]; exact hng_c, fun _ => by rw [hcr64]; exact hfal_c,
                  by simp only [sep_assoc]; exact hm⟩
              · exact absurd (hct0.symm.trans hct2) (by decide)
          · ftactic =>
              have hct_ne2 : ¬h.confl_type = 2#64 := by assumption
              refine ⟨by simp [hct_ne2], hcr_ref, hcr_ng, fun hne1 => ?_,
                by simp only [sep_assoc]; exact hm⟩
              rcases hcf with (⟨hct1, _⟩ | ⟨hct2, _⟩) | ⟨_, hf⟩
              · exact absurd hct1 hne1
              · exact absurd hct2 hct_ne2
              · exact hf

/-! ## 2. Exit-Contract Transport -/

private theorem ded_core_post {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {ar' mclr' ws1' ws2' : List (BitVec 32)} {mrk' lm' : List (BitVec 8)}
    {a r : BitVec 64} (hw : VivDeduceCoreOk F0 F_cur h vs) (har : DedArOk F_cur h vs ar') :
    VivDeduceCoreOk F0 F_cur (dedHdr h a r)
      { vs with arena := ar', min_clr := mclr', mark := mrk', lit_mark := lm',
                work_stk1 := ws1', work_stk2 := ws2' } :=
  { hw with
    arena := har.inv
    reason_inv := fun idx hidx => by
      dsimp only
      intro hne
      have h0 := hw.reason_inv idx hidx hne
      split
      · rename_i hb; rw [ite_eq_left hb] at h0; exact h0
      · rename_i hb; rw [ite_eq_right hb] at h0
        obtain ⟨hr, hg, hl⟩ := h0
        exact ⟨by show _ ∈ arenaClauseRefs ar' h.arena_len.toNat; rw [har.refs]; exact hr,
          by rw [har.garb hr]; exact hg,
          by rw [har.lits hr]; exact hl⟩
    reason_lit_mem := fun idx hidx => by
      dsimp only
      intro hne hlg
      have h0 := hw.reason_inv idx hidx hne
      have hb : ¬(vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
          0x80000000#32) ≠ 0#32 := fun hh => hh hlg
      rw [ite_eq_right hb] at h0
      rw [har.lits h0.1]; exact hw.reason_lit_mem idx hidx hne hlg
    srch_ok := viv_arenaLargeSrchOk_of_pres hw.srch_ok har.refs fun r hr =>
      let p := har.pres.2 r hr; ⟨p.1, p.2.1, p.2.2.2.2.2.2.2⟩ }

/-- Entry-header memory during the `lit_mark` loop. -/
private abbrev DedMem0 (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (lm : List (BitVec 8)) :
    Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.mark vs.mark ⋆
  array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
  array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
  array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.trail_pos vs.trail_pos ⋆
  array (t := i32) h.frame_trail vs.frame_trail ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
  array (t := i8) h.values vs.values ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
  array (t := i32) h.work_stk2 vs.work_stk2

/-! ## 3. Top-Level Proof -/

public theorem kissat_vivify_deduce_wp (Γ : Env)
    (hPromote : Γ.Has "kissat_recompute_and_promote" vivRecomputePromoteSpec)
    (hSubBin : Γ.Has "kissat_vivify_subsumes_binary" vivSubsumesBinSpec)
    (hSubCl : Γ.Has "kissat_vivify_subsumes_clause" vivSubsumesClSpec) :
    ∀ a m Q X, vivDeduceSpec a m Q X → Func.wp Γ kissat_vivify_deduce_body a m Q X := by
  rintro ⟨hp, cref, sz, implied, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, vs, R, hbd, hlen, hw, hnd, hlmc, hmz, hcr_ref, hcr_ng, hsz_le, htmp_lt,
      hconfl, himp, hm, hQ⟩
  have hmx := hbd.max_vars_lt; have hcv_le := hbd.cur_vars_le
  have hmx' := hmx; unfold dimacsBound at hmx'
  have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hlm0_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hQ' : DedPost F_cur hp h vs R sz Q := by
    intro olen ar' mclr' ws1' ws2' mrk' lm' asz' rsz' m' har' hmclr' hws1' hws2' hmrk' hlm'
      hmz' hlc' hsub' hent hwit hm'
    refine hQ olen ar' mclr' ws1' ws2' mrk' lm' asz' rsz' m' ?_ (ded_core_post hw har')
      har'.nodup hlc' hmz' ?_ ?_ har'.pres hent hwit ?_
    · refine viv_arrLensOk_of_cfgEq (dedHdr_cfg h _ _) fun t ht => ?_
      simp only [vivDeduceArrs, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact har'.len
      · exact hmrk'
      · exact hlm'
      · exact hlen .tmp_lits (by decide)
      · exact hlen .level (by decide)
      · exact hlen .reason (by decide)
      · exact hlen .trail (by decide)
      · exact hlen .trail_pos (by decide)
      · exact hlen .frame_trail (by decide)
      · exact hmclr'
      · exact hlen .values (by decide)
      · exact hws1'
      · exact hws2'
    · rcases hsub'.1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (by
          show _ ∈ arenaClauseRefs ar' h.arena_len.toNat; rw [har'.refs]; exact h1))
    · intro h1 h2
      obtain ⟨hr, hg⟩ := hsub'.2 h1 h2
      exact ⟨by show _ ∈ arenaClauseRefs ar' h.arena_len.toNat; rw [har'.refs]; exact hr,
        by rw [har'.garb hr]; exact hg⟩
    · show (Eq ((dedHdr h asz' rsz').At hp) ⋆ ArrSet (dedHdr h asz' rsz') vivDeduceArrs _ ⋆ R) m'
      rw [← ArrSet.congr_hdr (dedHdr_cfg h asz' rsz')]
      simp only [ArrSet, vivDeduceArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc]
      simp only [DedMem, sep_assoc] at hm'
      framecalc
  simp only [ArrSet, vivDeduceArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc] at hm
  unfold Func.wp kissat_vivify_deduce_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i32])
        (fun (k, ()) mk => ∃ lm : List (BitVec 8), k.toNat ≤ sz.toNat ∧
          lm.length = 2 * h.max_vars.toNat ∧
          (∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 ≠ 0#8 →
            ∃ t < k.toNat, (vs.tmp_lits[t]?.getD 0#32).toNat = l) ∧
          (DedMem0 hp h vs lm ⋆ R) mk)
        (fun (k, ()) _ => sz.toNat - k.toNat) (fun Js hJs => ?_) (fun Js a mk hinv hrec => ?_)
      · exact hJs (0#32, ()) m ⟨vs.lit_mark, Nat.zero_le _, hlm0_len,
          fun l hl hne => absurd (hlmc l hl) hne, by simp only [DedMem0, sep_assoc]; exact hm⟩
      · obtain ⟨k, ⟨⟩⟩ := a
        obtain ⟨lm, hk_le, hlm_len, hlm_dom, hmk⟩ := hinv
        rw [Blocks.get_here]
        simp only [DedMem0, sep_assoc] at hmk
        dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hk : k.toNat < sz.toNat := by assumption
              have hk_tmp : k.toNat < vs.tmp_lits.length := by omega
              have hlt := htmp_lt k.toNat hk
              rw [List.getElem?_eq_getElem hk_tmp, Option.getD_some] at hlt
              have hlit_lm : (vs.tmp_lits[k.toNat]'hk_tmp).toNat < lm.length := by omega
              have hk1 : (k + (1 : BitVec 32)).toNat = k.toNat + 1 := by bv_omega
              sym =>
                fsteps_nogrp
                · ftactic =>
                    simp only [hk1]; omega
                · ftactic =>
                    refine ⟨lm.set (vs.tmp_lits[k.toNat]'hk_tmp).toNat 1#8,
                      by simp only [hk1]; omega, by simp [hlm_len], fun l hl hne => ?_,
                      by simp only [sep_assoc]; framecalc⟩
                    simp only [hk1]
                    by_cases hll : l = (vs.tmp_lits[k.toNat]'hk_tmp).toNat
                    · exact ⟨k.toNat, by omega, by
                        rw [List.getElem?_eq_getElem hk_tmp, Option.getD_some, hll]⟩
                    · have hne' : lm[l]?.getD 0#8 ≠ 0#8 := by
                        rwa [List.getElem?_set_ne (Ne.symm hll)] at hne
                      obtain ⟨t, ht, hteq⟩ := hlm_dom l hl hne'
                      exact ⟨t, by omega, hteq⟩
          · ftactic =>
              have hge : ¬k.toNat < sz.toNat := by assumption
              have hk_eq : k.toNat = sz.toNat := by omega
              rw [hk_eq] at hlm_dom
              exact ded_p1_wp Γ hPromote hSubBin hSubCl hbd hlen hw hnd hmz hcr_ref hcr_ng hsz_le
                htmp_lt hlm_len hlm_dom hconfl himp (by simp only [DedMem, sep_assoc]; assumption)
                hQ'

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
