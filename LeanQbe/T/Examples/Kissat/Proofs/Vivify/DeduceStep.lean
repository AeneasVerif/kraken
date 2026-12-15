/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DeduceRsn
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Binary-Reason & Dispatch BFS Steps for `kissat_vivify_deduce` (`Proofs.Vivify.DeduceStep`)

- `dedP2BinCall` / `ded_p2_bin_wp`: binary-reason subsumption check and queueing of the other
  literal's variable,
- `dedP2StepExpr` / `ded_p2_step_wp`: one BFS step on queue entry `ws1[qi]` (decision, binary,
  or large reason).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify

/-! ## 1. Binary-Reason Step -/

/-- Binary subsumption check on `(lit0, ot)` via `lit_mark`; else queue `ot >> 1`. -/
public noncomputable abbrev dedP2BinCall
    (hp pLitMark pVars pMark pLevel pWs1 : Val i64) (lit0 ot olen : Val i32)
    (qlen qi1 : Val i64) (taut : Val .bool) (J30 : Cont [i64, i64, i32, .bool])
    (J50 : Cont [i64]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
    dfv (OpCode.lshr i32) (Arg.var ot, Arg.imm 1, ()) fun p63 =>
    Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p65 =>
      Expr.jump J50 (Arg.var p65.fst, ())) Blocks.nil) fun J64 =>
    dedPushExpr pVars pMark pLevel pWs1 p63.fst qlen J64.fst) Blocks.nil) fun Jelse =>
  dfv (OpCode.zext 32 64) (Arg.var lit0, ()) fun p =>
  dfv (OpCode.add i64) (Arg.var pLitMark, Arg.var p.fst, ()) fun p =>
  Expr.load i8 (Arg.var p.fst) fun ld1 =>
  dfv (OpCode.trunc 32 8) (Arg.imm 0, ()) fun p0 =>
  dfv (OpCode.zext 8 32) (Arg.var ld1, ()) fun pa =>
  dfv (OpCode.zext 8 32) (Arg.var p0.fst, ()) fun pb =>
  dfv (OpCode.cmp .ne i32 .bool (by decide)) (Arg.var pa.fst, Arg.var pb.fst, ()) fun pc =>
  Expr.jnz (Arg.var pc.fst)
    (dfv (OpCode.zext 32 64) (Arg.var ot, ()) fun p =>
     dfv (OpCode.add i64) (Arg.var pLitMark, Arg.var p.fst, ()) fun p =>
     Expr.load i8 (Arg.var p.fst) fun ld2 =>
     dfv (OpCode.trunc 32 8) (Arg.imm 0, ()) fun p0 =>
     dfv (OpCode.zext 8 32) (Arg.var ld2, ()) fun pa =>
     dfv (OpCode.zext 8 32) (Arg.var p0.fst, ()) fun pb =>
     dfv (OpCode.cmp .ne i32 .bool (by decide)) (Arg.var pa.fst, Arg.var pb.fst, ()) fun pc =>
     Expr.jnz (Arg.var pc.fst)
       (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ()) fun p =>
        Expr.store (Arg.imm (t := i64) 18446744073709551614) (Arg.var p.fst)
          (Expr.jump J30 (Arg.var qlen, Arg.var qi1, Arg.var olen, Arg.var taut, ())))
       (Expr.jump Jelse.fst ()))
    (Expr.jump Jelse.fst ())

/-- Binary-reason step: load the trail literal of `v_bv` and run `dedP2BinCall`. -/
@[expose] public noncomputable def dedP2BinExpr
    (hp pLitMark pMark pLevel pWs1 pTrl pTpos pVars : Val i64)
    (v_bv rsn_bv olen : Val i32) (qlen qi1 : Val i64) (taut : Val .bool)
    (J30 : Cont [i64, i64, i32, .bool]) (J50 : Cont [i64]) : Expr Val Cont [i32] :=
  dfv (OpCode.and i32) (Arg.var rsn_bv, Arg.imm 2147483647, ()) fun p53 =>
  dfv (OpCode.zext 32 64) (Arg.var v_bv, ()) fun p =>
  dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
  dfv (OpCode.add i64) (Arg.var pTpos, Arg.var p.fst, ()) fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld_pos =>
  dfv (OpCode.zext 32 64) (Arg.var ld_pos, ()) fun p =>
  dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
  dfv (OpCode.add i64) (Arg.var pTrl, Arg.var p.fst, ()) fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld_lit0 =>
  dedP2BinCall hp pLitMark pVars pMark pLevel pWs1 ld_lit0 p53.fst olen qlen qi1 taut J30 J50

private theorem ded_p2_bin_wp (Γ : Env)
    (_hSubBin : Γ.Has "kissat_vivify_subsumes_binary" vivSubsumesBinSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar mclr ws1 ws2 : List (BitVec 32)} {mrk lm : List (BitVec 8)} {rsz : BitVec 64}
    {R : Mem 64 → Prop} {cref sz implied lit0 ot rsn_bv olen : Val i32} {qlen qi1 : Val i64}
    {taut : Val .bool} {qi idx0 : Nat} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    {J30 : Cont [i64, i64, i32, .bool]} {J50 : Cont [i64]}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivDeduceArrs vs)
    (hw : VivDeduceCoreOk F0 F_cur h vs)
    (hlm_len : lm.length = 2 * h.max_vars.toNat)
    (hlm_dom : ∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 ≠ 0#8 →
      ∃ t < sz.toNat, (vs.tmp_lits[t]?.getD 0#32).toNat = l)
    (hq : VivQueueOk h vs mrk ws1 qlen.toNat) (hqi : qi < qlen.toNat)
    (hidx0 : idx0 < h.trail_end.toNat)
    (htrl0 : (vs.trail[idx0]?.getD 0#32).toNat / 2 = (ws1[qi]?.getD 0#32).toNat)
    (hrsn_eq : vs.reason[(ws1[qi]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 = rsn_bv)
    (hrsn_ne : rsn_bv ≠ 0xFFFFFFFF#32) (hbin : rsn_bv &&& 0x80000000#32 ≠ 0#32)
    (hlit0 : lit0 = vs.trail[idx0]?.getD 0#32) (hot : ot = rsn_bv &&& 0x7FFFFFFF#32)
    (hclo : VivClosedOk h vs implied ws1 ws2 qi qlen.toNat olen.toNat taut)
    (hout : VivOutOk h vs implied ws1 ws2 qi olen.toNat taut)
    (hsd : VivSeedOk h vs cref implied ws1 ws2 qlen.toNat olen.toNat taut)
    (hm : (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 rsz vs ar mclr ws1 ws2 mrk lm ⋆ R) m)
    (hJ30 : ∀ (m' : Mem 64), VivDeduceSubWitness F_cur h vs sz.toNat →
      (DedMem hp h 0xFFFFFFFFFFFFFFFE#64 rsz vs ar mclr ws1 ws2 mrk lm ⋆ R) m' →
      J30 (qlen, qi1, olen, taut, ()) m')
    (hJ50 : ∀ (qlen' : Val i64) (mrk' : List (BitVec 8)) (ws1' : List (BitVec 32)) (m' : Mem 64),
      qlen.toNat ≤ qlen'.toNat → (∀ k < qlen.toNat, ws1'[k]? = ws1[k]?) →
      VivQueueOk h vs mrk' ws1' qlen'.toNat →
      VivOutOk h vs implied ws1' ws2 (qi + 1) olen.toNat taut →
      VivClosedOk h vs implied ws1' ws2 (qi + 1) qlen'.toNat olen.toNat taut →
      VivSeedOk h vs cref implied ws1' ws2 qlen'.toNat olen.toNat taut →
      (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 rsz vs ar mclr ws1' ws2 mrk' lm ⋆ R) m' →
      J50 (qlen', ()) m') :
    wp Γ Q X (dedP2BinCall hp h.lit_mark h.cur_vars h.mark h.level h.work_stk1 lit0 ot olen qlen qi1
      taut J30 J50) m := by
  have hmx := hbd.max_vars_lt; have hcv_le := hbd.cur_vars_le
  have hlvl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hmx' := hmx; unfold dimacsBound at hmx'
  have hql := hq.qlen_le; have hws1_len := hq.ws1_len
  obtain ⟨hov_cv, hov_trl⟩ := ded_bin_other_trl hw hidx0 htrl0 hrsn_eq hrsn_ne hbin
  have hot_lt : ot.toNat < 2 * h.cur_vars.toNat := by
    have := ded_bv32_lshr1_toNat (rsn_bv &&& 0x7FFFFFFF#32)
    rw [hot]; omega
  have hlit0_lt : lit0.toNat < 2 * h.cur_vars.toNat := by rw [hlit0]; exact hw.trail_lits_lt _ hidx0
  have hlit0_lm : lit0.toNat < lm.length := by omega
  have hot_lm : ot.toNat < lm.length := by omega
  have hset_ant : ∀ (a r x : BitVec 64),
      ((h.set_ant_sz a).set_res_sz r).set_ant_sz x = (h.set_ant_sz x).set_res_sz r :=
    fun _ _ _ => by cases h; rfl
  dsimp only [dedP2BinCall, dfv]
  refine wp_join_group (ts := []) (fun () me => me = m) (fun _ () me hme => ?_) (fun _ hJelse => ?_)
  · subst hme
    rw [Blocks.get_here]
    have hq_eq : ∀ (ws1' : List (BitVec 32)), (∀ k < qlen.toNat, ws1'[k]? = ws1[k]?) →
        ws1'[qi]?.getD 0#32 = ws1[qi]?.getD 0#32 := fun _ heq => by rw [heq qi hqi]
    have hov : (ot >>> 1#32).toNat =
        (vs.reason[(ws1[qi]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 &&&
          0x7FFFFFFF#32).toNat / 2 := by
      rw [ded_bv32_lshr1_toNat, hrsn_eq, hot]
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [i64]) (fun (q', ()) mo => J50 (q', ()) mo)
          (fun _ (q', ()) mo hmo => by rw [Blocks.get_here]; exact hmo)
          (fun _ hJ64 => ?_)
        refine ded_push_wp Γ hmx hlvl_len hq (by rw [hot]; exact hov_cv)
          (by rw [hot]; exact hov_trl) hm
          fun qlen' mrk' ws1' m' hle _ heq hq' hcov hm' => hJ64 (qlen', ()) m' ?_
        have hws1' := hq'.ws1_len; have := hq'.qlen_le
        have hout1 := ded_out_mono_qi (qlen := qlen.toNat) hout (by omega) (by omega)
          (Or.inr (Or.inr (by rw [hrsn_eq]; exact hrsn_ne)))
        refine hJ50 qlen' mrk' ws1' m' hle heq hq'
          (ded_out_mono_qlen hout1 (by omega) (by omega) (by omega) heq) ?_
          (ded_seed_mono_q hsd hle (by omega) (by omega) heq) hm'
        have hclo1 := ded_closed_mono_q hclo (by omega) hle (by omega) (by omega) heq
        refine ded_closed_step_bin hclo1 hw.trail_vars_nodup hidx0
          (by rw [hq_eq ws1' heq]; exact htrl0) (by rw [hq_eq ws1' heq, hrsn_eq]; exact hrsn_ne)
          (by rw [hq_eq ws1' heq, hrsn_eq]; exact hbin) ?_
        rw [hq_eq ws1' heq, ← hov]; exact hcov
  · dsimp only [DedMem] at hm
    sym =>
      fsteps_nogrp
      · ftactic =>
          have h1 : lm[lit0.toNat]?.getD 0#8 ≠ 0#8 := by
            intro heq
            rw [List.getElem?_eq_getElem hlit0_lm, Option.getD_some] at heq
            have hne : (lm[lit0.toNat]'hlit0_lm).setWidth 32 ≠ (0#8).setWidth 32 := by assumption
            exact hne (by rw [heq])
          have h2 : lm[ot.toNat]?.getD 0#8 ≠ 0#8 := by
            intro heq
            rw [List.getElem?_eq_getElem hot_lm, Option.getD_some] at heq
            have hne : (lm[ot.toNat]'hot_lm).setWidth 32 ≠ (0#8).setWidth 32 := by assumption
            exact hne (by rw [heq])
          have hsw : VivDeduceSubWitness F_cur h vs sz.toNat := by
            refine ded_bin_subWitness (lm1 := lm) (v_bv := ws1[qi]?.getD 0#32) (ot_bv := ot)
              hw hcv_le hlm_dom hidx0 hlit0 (by rw [hlit0]; exact htrl0)
              (by rw [hrsn_eq]; exact hrsn_ne) (by rw [hrsn_eq]; exact hot)
              (by rw [hrsn_eq]; exact hbin) fun l hl => ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact ⟨hlit0_lt, Or.inl h1⟩
            · exact ⟨hot_lt, Or.inl h2⟩
          exact hsw
      · ftactic =>
          simp only [hset_ant] at *
          fperm
      · ftactic => exact rfl
      · ftactic => exact rfl

/-! ## 2. One BFS Step -/

/-- One BFS step on queue entry `ws1[qi]`: decision literal, binary reason, or large reason. -/
@[expose] public noncomputable def dedP2StepExpr
    (hp pLitMark pMark pLevel pArena pRsns pWs1 pWs2 pTrl pTpos pVars : Val i64)
    (cref sz implied : Val i32) (qlen qi : Val i64) (olen : Val i32) (taut : Val .bool)
    (J30 J31 : Cont [i64, i64, i32, .bool]) : Expr Val Cont [i32] :=
  dfv (OpCode.mul i64) (Arg.var qi, Arg.imm 4, ()) fun p =>
  dfv (OpCode.add i64) (Arg.var pWs1, Arg.var p.fst, ()) fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld_v =>
  dfv (OpCode.add i64) (Arg.var qi, Arg.imm 1, ()) fun p_qi1 =>
  dfv (OpCode.zext 32 64) (Arg.var ld_v, ()) fun p =>
  dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
  dfv (OpCode.add i64) (Arg.var pRsns, Arg.var p.fst, ()) fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld_r =>
  Expr.group (sig := [[i64, i32, .bool]]) (fun _ => Blocks.cons (fun p49 =>
    Expr.jump J31 (Arg.var p49.fst, Arg.var p_qi1.fst,
      Arg.var p49.snd.fst, Arg.var p49.snd.snd.fst, ())) Blocks.nil) fun J48 =>
  dfv (OpCode.cmp .eq i32 .bool (by decide)) (Arg.var ld_r, Arg.imm 4294967295, ()) fun p =>
  Expr.jnz (Arg.var p.fst)
    (dfv (OpCode.zext 32 64) (Arg.var ld_v, ()) fun p =>
     dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
     dfv (OpCode.add i64) (Arg.var pTpos, Arg.var p.fst, ()) fun p =>
     Expr.load i32 (Arg.var p.fst) fun ld_pos =>
     dfv (OpCode.zext 32 64) (Arg.var ld_pos, ()) fun p =>
     dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
     dfv (OpCode.add i64) (Arg.var pTrl, Arg.var p.fst, ()) fun p =>
     Expr.load i32 (Arg.var p.fst) fun ld_lit =>
     Expr.group (sig := [[i32, .bool]]) (fun _ => Blocks.cons (fun p59 =>
       Expr.jump J48.fst (Arg.var qlen, Arg.var p59.fst, Arg.var p59.snd.fst, ()))
       Blocks.nil) fun J58 =>
     dfv (OpCode.cmp .eq i32 .bool (by decide)) (Arg.var ld_lit, Arg.var implied, ()) fun p =>
     Expr.jnz (Arg.var p.fst)
       (Expr.jump J58.fst (Arg.var olen, Arg.imm true, ()))
       (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p61 =>
          Expr.jump J58.fst (Arg.var p61.fst, Arg.var taut, ())) Blocks.nil) fun J60 =>
        dfv (OpCode.zext 32 64) (Arg.var olen, ()) fun p =>
        dfv (OpCode.cmp .ult i64 .bool (by decide))
          (Arg.var p.fst, Arg.var pVars, ()) fun p =>
        Expr.jnz (Arg.var p.fst)
          (dfv (OpCode.zext 32 64) (Arg.var olen, ()) fun p =>
           dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
           dfv (OpCode.add i64) (Arg.var pWs2, Arg.var p.fst, ()) fun p =>
           dfv (OpCode.xor i32) (Arg.var ld_lit, Arg.imm 1, ()) fun p66 =>
           Expr.store (Arg.var p66.fst) (Arg.var p.fst)
             (dfv (OpCode.add i32) (Arg.var olen, Arg.imm 1, ()) fun p67 =>
              Expr.jump J60.fst (Arg.var p67.fst, ())))
          (Expr.jump J60.fst (Arg.var olen, ()))))
    (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p51 =>
       Expr.jump J48.fst (Arg.var p51.fst, Arg.var olen, Arg.var taut, ()))
       Blocks.nil) fun J50 =>
     dfv (OpCode.and i32) (Arg.var ld_r, Arg.imm 2147483648, ()) fun p =>
     dfv (OpCode.cmp .ne i32 .bool (by decide)) (Arg.var p.fst, Arg.imm 0, ()) fun p =>
     Expr.jnz (Arg.var p.fst)
       (dedP2BinExpr hp pLitMark pMark pLevel pWs1 pTrl pTpos pVars ld_v ld_r olen qlen
         p_qi1.fst taut J30 J50.fst)
       (dedLargeRsnExpr hp pVars pMark pLevel pArena pWs1 cref sz ld_r ld_v
         qlen p_qi1.fst olen taut J30 J50.fst))

public theorem ded_p2_step_wp (Γ : Env)
    (hPromote : Γ.Has "kissat_recompute_and_promote" vivRecomputePromoteSpec)
    (hSubBin : Γ.Has "kissat_vivify_subsumes_binary" vivSubsumesBinSpec)
    (hSubCl : Γ.Has "kissat_vivify_subsumes_clause" vivSubsumesClSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar mclr ws1 ws2 : List (BitVec 32)} {mrk lm : List (BitVec 8)} {rsz : BitVec 64}
    {R : Mem 64 → Prop} {cref sz implied olen : Val i32} {qlen qi : Val i64}
    {taut : Val .bool} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    {J30 J31 : Cont [i64, i64, i32, .bool]}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivDeduceArrs vs)
    (hw : VivDeduceCoreOk F0 F_cur h vs) (har : DedArOk F_cur h vs ar)
    (hmclr : mclr.length = h.max_vars.toNat)
    (hlm_len : lm.length = 2 * h.max_vars.toNat)
    (hlm_dom : ∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 ≠ 0#8 →
      ∃ t < sz.toNat, (vs.tmp_lits[t]?.getD 0#32).toNat = l)
    (hws2_len : ws2.length = 2 * h.max_vars.toNat)
    (himp : implied ≠ 0xFFFFFFFF#32 →
      implied.toNat < 2 * h.cur_vars.toNat ∧ vs.values[implied.toNat]?.getD 0#8 = 1#8)
    (hq : VivQueueOk h vs mrk ws1 qlen.toNat) (hqi : qi.toNat < qlen.toNat)
    (hclo : VivClosedOk h vs implied ws1 ws2 qi.toNat qlen.toNat olen.toNat taut)
    (hout : VivOutOk h vs implied ws1 ws2 qi.toNat olen.toNat taut)
    (hsd : VivSeedOk h vs cref implied ws1 ws2 qlen.toNat olen.toNat taut)
    (hm : (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 rsz vs ar mclr ws1 ws2 mrk lm ⋆ R) m)
    (hJ30 : ∀ (ar' mclr' : List (BitVec 32)) (asz rsz' : BitVec 64) (m' : Mem 64),
      DedArOk F_cur h vs ar' → mclr'.length = h.max_vars.toNat → DedSubOk h vs asz →
      asz ≠ 0xFFFFFFFFFFFFFFFF#64 → VivDeduceSubWitness F_cur h vs sz.toNat →
      (DedMem hp h asz rsz' vs ar' mclr' ws1 ws2 mrk lm ⋆ R) m' →
      J30 (qlen, qi + 1#64, olen, taut, ()) m')
    (hJ31 : ∀ (ar' mclr' : List (BitVec 32)) (qlen' : Val i64) (mrk' : List (BitVec 8))
        (ws1' ws2' : List (BitVec 32)) (olen' : Val i32) (taut' : Val .bool) (rsz' : BitVec 64)
        (m' : Mem 64),
      DedArOk F_cur h vs ar' → mclr'.length = h.max_vars.toNat →
      qlen.toNat ≤ qlen'.toNat → (∀ k < qlen.toNat, ws1'[k]? = ws1[k]?) →
      ws2'.length = 2 * h.max_vars.toNat → VivQueueOk h vs mrk' ws1' qlen'.toNat →
      VivOutOk h vs implied ws1' ws2' (qi.toNat + 1) olen'.toNat taut' →
      VivClosedOk h vs implied ws1' ws2' (qi.toNat + 1) qlen'.toNat olen'.toNat taut' →
      VivSeedOk h vs cref implied ws1' ws2' qlen'.toNat olen'.toNat taut' →
      (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 rsz' vs ar' mclr' ws1' ws2' mrk' lm ⋆ R) m' →
      J31 (qlen', qi + 1#64, olen', taut', ()) m') :
    wp Γ Q X (dedP2StepExpr hp h.lit_mark h.mark h.level h.arena h.reason h.work_stk1 h.work_stk2
      h.trail h.trail_pos h.cur_vars cref sz implied qlen qi olen taut J30 J31) m := by
  have hmx := hbd.max_vars_lt; have hcv_le := hbd.cur_vars_le; have hte := hbd.trail_end_le
  have hmx' := hmx; unfold dimacsBound at hmx'
  have hql := hq.qlen_le; have hws1_len := hq.ws1_len
  have hrsn_len : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
  have htp_len : vs.trail_pos.length = h.max_vars.toNat := hlen .trail_pos (by decide)
  have htrl_len : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
  have hqi_ws1 : qi.toNat < ws1.length := by omega
  have hv_eq : ws1[qi.toNat]?.getD 0#32 = ws1[qi.toNat]'hqi_ws1 := by
    rw [List.getElem?_eq_getElem hqi_ws1, Option.getD_some]
  have hv_cv : (ws1[qi.toNat]'hqi_ws1).toNat < h.cur_vars.toNat := by
    rw [← hv_eq]; exact hq.lt _ hqi
  obtain ⟨_, idx0, hidx0, htrl0⟩ := hq.lvl_trl _ hqi
  have hv_rsn : (ws1[qi.toNat]'hqi_ws1).toNat < vs.reason.length := by omega
  have hv_tp : (ws1[qi.toNat]'hqi_ws1).toNat < vs.trail_pos.length := by omega
  have hrsn_eq : vs.reason[(ws1[qi.toNat]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 =
      vs.reason[(ws1[qi.toNat]'hqi_ws1).toNat]'hv_rsn := by
    rw [hv_eq, List.getElem?_eq_getElem hv_rsn, Option.getD_some]
  have htp_eq : (vs.trail_pos[(ws1[qi.toNat]'hqi_ws1).toNat]'hv_tp).toNat = idx0 := by
    have hinv := hw.trail_pos_inv idx0 hidx0
    rw [htrl0, hv_eq, List.getElem?_eq_getElem hv_tp, Option.getD_some] at hinv
    exact hinv
  have hidx0_trl : idx0 < vs.trail.length := by omega
  have hlit_eq : vs.trail[idx0]?.getD 0#32 = vs.trail[idx0]'hidx0_trl := by
    rw [List.getElem?_eq_getElem hidx0_trl, Option.getD_some]
  have hpos_trl : (vs.trail_pos[(ws1[qi.toNat]'hqi_ws1).toNat]'hv_tp).toNat <
      vs.trail.length := by rw [htp_eq]; exact hidx0_trl
  have hlit_raw : vs.trail[(vs.trail_pos[(ws1[qi.toNat]'hqi_ws1).toNat]'hv_tp).toNat]'
      hpos_trl = vs.trail[idx0]?.getD 0#32 := by
    rw [hlit_eq]
    exact Option.some.inj (by
      rw [← List.getElem?_eq_getElem hpos_trl, ← List.getElem?_eq_getElem hidx0_trl, htp_eq])
  have htrl0v : (vs.trail[idx0]?.getD 0#32).toNat / 2 = (ws1[qi.toNat]'hqi_ws1).toNat := by
    rw [← hv_eq]; exact htrl0
  have hrsn_eqv : vs.reason[(ws1[qi.toNat]'hqi_ws1).toNat]?.getD 0xFFFFFFFF#32 =
      vs.reason[(ws1[qi.toNat]'hqi_ws1).toNat]'hv_rsn := by
    rw [List.getElem?_eq_getElem hv_rsn, Option.getD_some]
  dsimp only [DedMem] at hm
  dsimp only [dedP2StepExpr, dedP2BinExpr, dfv]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64, i32, .bool])
        (fun (qlen', olen', taut', ()) mo => ∃ (ar' mclr' : List (BitVec 32))
            (mrk' : List (BitVec 8)) (ws1' ws2' : List (BitVec 32)) (rsz' : BitVec 64),
          DedArOk F_cur h vs ar' ∧ mclr'.length = h.max_vars.toNat ∧
          qlen.toNat ≤ qlen'.toNat ∧ (∀ k < qlen.toNat, ws1'[k]? = ws1[k]?) ∧
          ws2'.length = 2 * h.max_vars.toNat ∧ VivQueueOk h vs mrk' ws1' qlen'.toNat ∧
          VivOutOk h vs implied ws1' ws2' (qi.toNat + 1) olen'.toNat taut' ∧
          VivClosedOk h vs implied ws1' ws2' (qi.toNat + 1) qlen'.toNat olen'.toNat taut' ∧
          VivSeedOk h vs cref implied ws1' ws2' qlen'.toNat olen'.toNat taut' ∧
          (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 rsz' vs ar' mclr' ws1' ws2' mrk' lm ⋆ R) mo)
        (fun _ (q', o', t', ()) mo ⟨ar', mclr', mrk', ws1', ws2', rsz', h1, h2, h3, h4, h5, h6,
            h7, h8, h9, hmo⟩ => by
          rw [Blocks.get_here]
          exact hJ31 ar' mclr' q' mrk' ws1' ws2' o' t' rsz' mo h1 h2 h3 h4 h5 h6 h7 h8 h9 hmo)
        (fun _ hJ48 => ?_)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hc0 : vs.reason[(ws1[qi.toNat]'hqi_ws1).toNat]'hv_rsn = 4294967295#32 := by
              assumption
            have hrsn_ff : vs.reason[(ws1[qi.toNat]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 =
                0xFFFFFFFF#32 := by rw [hrsn_eq]; exact hc0
            have htrl0' : (vs.trail[idx0]?.getD 0#32).toNat / 2 =
                (ws1[qi.toNat]?.getD 0#32).toNat := htrl0
            rw [hlit_raw]
            refine wp_join_group (ts := [i32, .bool])
              (fun (o', t', ()) mo => ∃ ws2' : List (BitVec 32),
                ws2'.length = 2 * h.max_vars.toNat ∧
                VivOutOk h vs implied ws1 ws2' (qi.toNat + 1) o'.toNat t' ∧
                VivClosedOk h vs implied ws1 ws2' (qi.toNat + 1) qlen.toNat o'.toNat t' ∧
                VivSeedOk h vs cref implied ws1 ws2' qlen.toNat o'.toNat t' ∧
                (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 rsz vs ar mclr ws1 ws2' mrk lm ⋆ R) mo)
              (fun _ (o', t', ()) mo ⟨ws2', h1, h2, h3, h4, hmo⟩ => by
                rw [Blocks.get_here]
                exact hJ48 (qlen, o', t', ()) mo ⟨ar, mclr, mrk, ws1, ws2', rsz, har, hmclr,
                  Nat.le_refl _, fun _ _ => rfl, h1, hq, h2, h3, h4, hmo⟩)
              (fun _ hJ58 => ?_)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact ⟨ws2, hws2_len, fun h => Bool.noConfusion h,
                    ded_closed_taut hclo hrsn_ff, fun h => Bool.noConfusion h,
                    fperm% [DedMem, FullHdr.At] hm⟩
              · ftactic =>
                  have hne0 : ¬vs.trail[idx0]?.getD 0#32 = implied := by assumption
                  have hne_imp : implied ≠ 0xFFFFFFFF#32 → vs.trail[idx0]?.getD 0#32 ≠ implied :=
                    fun _ => hne0
                  refine wp_join_group (ts := [i32])
                    (fun (o', ()) mo => ∃ ws2' : List (BitVec 32),
                      ws2'.length = 2 * h.max_vars.toNat ∧
                      VivOutOk h vs implied ws1 ws2' (qi.toNat + 1) o'.toNat taut ∧
                      VivClosedOk h vs implied ws1 ws2' (qi.toNat + 1) qlen.toNat o'.toNat taut ∧
                      VivSeedOk h vs cref implied ws1 ws2' qlen.toNat o'.toNat taut ∧
                      (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 rsz vs ar mclr ws1 ws2' mrk lm ⋆ R) mo)
                    (fun _ (o', ()) mo hmo => by
                      rw [Blocks.get_here]
                      exact hJ58 (o', taut, ()) mo hmo)
                    (fun _ hJ60 => ?_)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i pk_h _ hm'
                        by_cases ht : taut = true
                        · subst ht
                          exact ⟨ws2.set olen.toNat (vs.trail[idx0]?.getD 0#32 ^^^ 1#32),
                            by simp [hws2_len], fun h => Bool.noConfusion h,
                            ded_closed_taut hclo hrsn_ff, fun h => Bool.noConfusion h,
                            by rw [pk_h] at hm'; fperm! hm'⟩
                        · have ht' : taut = false := by simpa using ht
                          subst ht'
                          obtain ⟨hol_cv, _, ho', hcl', hpre⟩ := ded_out_push_step hw hq hqi hout
                            hclo himp hidx0 htrl0' hrsn_ff hne_imp hws2_len hmx
                          have hol1 : (olen + (1 : BitVec 32)).toNat = olen.toNat + 1 := by
                            wnf_omega
                          simp only [hol1]
                          exact ⟨ws2.set olen.toNat (vs.trail[idx0]?.getD 0#32 ^^^ 1#32),
                            by simp [hws2_len], ho', hcl',
                            ded_seed_mono_ws2 hsd (by omega) (by omega) (by simp; omega) hpre,
                            by rw [pk_h] at hm'; fperm! hm'⟩
                    · ftactic =>
                        by_cases ht : taut = true
                        · subst ht
                          exact ⟨ws2, hws2_len, fun h => Bool.noConfusion h,
                            ded_closed_taut hclo hrsn_ff, fun h => Bool.noConfusion h,
                            fperm% [DedMem, FullHdr.At] hm⟩
                        · have ht' : taut = false := by simpa using ht
                          subst ht'
                          have hlt := (ded_out_push_lt hw hq hqi hout himp hidx0 htrl0' hne_imp
                            (by have := (hout rfl).1; omega)).1
                          have hc1 : ¬olen.toNat % 2 ^ 64 < h.cur_vars.toNat := by assumption
                          exact absurd (by omega) hc1
        · ftactic =>
            have hrsn_ne : vs.reason[(ws1[qi.toNat]'hqi_ws1).toNat]'hv_rsn ≠ 0xFFFFFFFF#32 := by
              assumption
            have hrsn_ne' : vs.reason[(ws1[qi.toNat]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 ≠
                0xFFFFFFFF#32 := by rw [hrsn_eq]; exact hrsn_ne
            refine wp_join_group (ts := [i64])
              (fun (q', ()) mo => ∃ (ar' mclr' : List (BitVec 32)) (mrk' : List (BitVec 8))
                  (ws1' : List (BitVec 32)) (rsz' : BitVec 64),
                DedArOk F_cur h vs ar' ∧ mclr'.length = h.max_vars.toNat ∧
                qlen.toNat ≤ q'.toNat ∧ (∀ k < qlen.toNat, ws1'[k]? = ws1[k]?) ∧
                VivQueueOk h vs mrk' ws1' q'.toNat ∧
                VivOutOk h vs implied ws1' ws2 (qi.toNat + 1) olen.toNat taut ∧
                VivClosedOk h vs implied ws1' ws2 (qi.toNat + 1) q'.toNat olen.toNat taut ∧
                VivSeedOk h vs cref implied ws1' ws2 q'.toNat olen.toNat taut ∧
                (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 rsz' vs ar' mclr' ws1' ws2 mrk' lm ⋆ R) mo)
              (fun _ (q', ()) mo ⟨ar', mclr', mrk', ws1', rsz', h1, h2, h3, h4, h5, h6, h7, h8,
                  hmo⟩ => by
                rw [Blocks.get_here]
                exact hJ48 (q', olen, taut, ()) mo ⟨ar', mclr', mrk', ws1', ws2, rsz', h1, h2, h3,
                  h4, hws2_len, h5, h6, h7, h8, hmo⟩)
              (fun _ hJ50 => ?_)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hbin : vs.reason[(ws1[qi.toNat]'hqi_ws1).toNat]'hv_rsn &&& 0x80000000#32 ≠
                      0#32 := by assumption
                  exact ded_p2_bin_wp Γ hSubBin (idx0 := idx0) hbd hlen hw hlm_len hlm_dom hq hqi
                    hidx0 htrl0 hrsn_eq hrsn_ne hbin hlit_raw rfl hclo hout hsd
                    (fperm% [DedMem, FullHdr.At] hm)
                    (fun m' hsw hm' => hJ30 ar mclr _ rsz m' har hmclr (dedSubOk_bin h vs)
                      (by decide) hsw hm')
                    (fun q' mrk' ws1' m' h1 h2 h3 h4 h5 h6 hm' => hJ50 (q', ()) m'
                      ⟨ar, mclr, mrk', ws1', rsz, har, hmclr, h1, h2, h3, h4, h5, h6, hm'⟩)
              · ftactic =>
                  have hnbin : vs.reason[(ws1[qi.toNat]'hqi_ws1).toNat]'hv_rsn &&& 0x80000000#32 =
                      0#32 := by assumption
                  obtain ⟨href, hng, hlits_r⟩ :=
                    ded_large_rsn_facts hw hidx0 htrl0v hrsn_eqv hrsn_ne hnbin
                  have hasz_ne : (vs.reason[(ws1[qi.toNat]'hqi_ws1).toNat]'hv_rsn).setWidth 64 ≠
                      0xFFFFFFFFFFFFFFFF#64 := by
                    intro heq; have h1 := congrArg BitVec.toNat heq
                    rw [ded_bv32_setWidth64_toNat] at h1
                    have h2 := (vs.reason[(ws1[qi.toNat]'hqi_ws1).toNat]'hv_rsn).isLt
                    change _ = 18446744073709551615 at h1; omega
                  have hout1 := ded_out_mono_qi (qlen := qlen.toNat) hout (by omega) (by omega)
                    (Or.inr (Or.inr hrsn_ne'))
                  refine ded_large_rsn_wp Γ hPromote hSubCl hbd hlen hw har hmclr hlm_len hlm_dom
                    href hng hrsn_ne hidx0 htrl0v hrsn_eqv hlits_r hq
                    (fperm% [DedMem, FullHdr.At] hm)
                    (fun ar' mclr' rsz' m' h1 h2 h3 h4 hm' =>
                      hJ30 ar' mclr' _ rsz' m' h1 h2 h3 hasz_ne h4 hm')
                    (fun ar' mclr' q' mrk' ws1' rsz' m' h1 h2 h3 h4 h5 hcov hm' => hJ50 (q', ()) m'
                      ⟨ar', mclr', mrk', ws1', rsz', h1, h2, h3, h4, h5, ?_, ?_, ?_, hm'⟩)
                  · have := h5.ws1_len; have := h5.qlen_le
                    exact ded_out_mono_qlen hout1 (by omega) (by omega) (by omega) h4
                  · have := h5.ws1_len; have := h5.qlen_le
                    have hclo1 := ded_closed_mono_q hclo (by omega) h3 (by omega) (by omega) h4
                    have hqe : ws1'[qi.toNat]?.getD 0#32 = ws1[qi.toNat]?.getD 0#32 := by
                      rw [h4 _ hqi]
                    refine ded_closed_step_large hclo1 hw.trail_vars_nodup hidx0
                      (by rw [hqe]; exact htrl0) (by rw [hqe]; exact hrsn_ne')
                      (by rw [hqe, hrsn_eq]; exact hnbin) (fun q hq hne => ?_) (fun q hq => ?_)
                    · rw [hqe, hrsn_eq] at hq; rw [hqe, hv_eq] at hne; exact hcov q hq hne
                    · rw [hqe, hrsn_eq] at hq
                      rcases hlits_r q hq with h | hl0 | ⟨k, hk, hk2, _⟩
                      · exact Or.inl h
                      · exact Or.inr (Or.inl hl0)
                      · exact Or.inr (Or.inr ⟨k, hk, hk2⟩)
                  · have := h5.ws1_len; have := h5.qlen_le
                    exact ded_seed_mono_q hsd h3 (by omega) (by omega) h4

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
