/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DeduceStep
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Phase-2 BFS Loop of `kissat_vivify_deduce` (`Proofs.Vivify.DeduceBfs`)

- `DedPost`: the deduce exit contract over the entry header/arrays (`DedMem` form),
- `dedP2BodyExpr` / `ded_p2_wp`: the BFS loop over `work_stk1[qi ..< qlen)` followed by the
  `mark`/`lit_mark` clearing exit `dedClearExpr`.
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

/-! ## 1. Exit Contract -/

/-- Exit contract of the deduce BFS: arena glue-preserving, marks cleared, `ant_sz` a valid
subsumption reference, and the entailed / witnessed `work_stk2` prefix. -/
public abbrev DedPost (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (sz : Val i32) (Q : Post [i32]) : Prop :=
  ∀ (olen : Val i32) (ar' mclr' ws1' ws2' : List (BitVec 32)) (mrk' lm' : List (BitVec 8))
    (asz' rsz' : BitVec 64) (m' : Mem 64),
    DedArOk F_cur h vs ar' → mclr'.length = h.max_vars.toNat →
    ws1'.length = 2 * h.max_vars.toNat → ws2'.length = 2 * h.max_vars.toNat →
    mrk'.length = h.max_vars.toNat → lm'.length = 2 * h.max_vars.toNat →
    VivMrkZero h.max_vars.toNat mrk' → VivLitMarksClear h.max_vars.toNat lm' →
    DedSubOk h vs asz' →
    (asz' = 0xFFFFFFFFFFFFFFFF#64 → olen ≠ 0xFFFFFFFF#32 →
      olen.toNat ≤ h.cur_vars.toNat ∧
      (∀ k < olen.toNat, (ws2'[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      ((ws2'.take olen.toNat).map fun x => x.toNat / 2).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause ((ws2'.take olen.toNat).map BitVec.toNat))) →
    (asz' ≠ 0xFFFFFFFFFFFFFFFF#64 → olen ≠ 0xFFFFFFFF#32 →
      olen.toNat ≤ h.cur_vars.toNat ∧
      (∀ k < olen.toNat, (ws2'[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      VivDeduceSubWitness F_cur h vs sz.toNat) →
    (DedMem hp h asz' rsz' vs ar' mclr' ws1' ws2' mrk' lm' ⋆ R) m' → Q (olen, ()) m'

/-! ## 2. BFS Loop -/

/-- Phase-2 body: load `trail`/`trail_pos`, run the BFS loop `J31`, and clear at `J30`. -/
@[expose] public noncomputable def dedP2BodyExpr
    (hp pMark pLitMark pTmp pLevel pArena pRsns pWs1 pWs2 pVars : Val i64)
    (cref sz implied : Val i32) (qlen_init : Val i64) (olen_init : Val i32) :
    Expr Val Cont [i32] :=
  dfv (OpCode.add i64) (Arg.var hp, Arg.imm 96, ()) fun p =>
  Expr.load i64 (Arg.var p.fst) fun pTrl =>
  dfv (OpCode.add i64) (Arg.var hp, Arg.imm 360, ()) fun p =>
  Expr.load i64 (Arg.var p.fst) fun pTpos =>
  Expr.group (sig := [[i64, i64, i32, .bool]]) (fun _ => Blocks.cons (fun p31 =>
    dedClearExpr hp pMark pLitMark pTmp pWs1 sz p31.fst p31.snd.snd.fst
      p31.snd.snd.snd.fst) Blocks.nil) fun J30 =>
  Expr.group (sig := [[i64, i64, i32, .bool]]) (fun J31 => Blocks.cons (fun p32 =>
    dfv (OpCode.cmp .ult i64 .bool (by decide))
      (Arg.var p32.snd.fst, Arg.var p32.fst, ()) fun p =>
    Expr.jnz (Arg.var p.fst)
      (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ()) fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld_asz =>
       dfv (OpCode.cmp .eq i64 .bool (by decide))
         (Arg.var ld_asz, Arg.imm 18446744073709551615, ()) fun p =>
       Expr.jnz (Arg.var p.fst)
         (dedP2StepExpr hp pLitMark pMark pLevel pArena pRsns pWs1 pWs2 pTrl pTpos pVars
           cref sz implied p32.fst p32.snd.fst p32.snd.snd.fst p32.snd.snd.snd.fst J30.fst J31.fst)
         (Expr.jump J30.fst (Arg.var p32.fst, Arg.var p32.snd.fst,
           Arg.var p32.snd.snd.fst, Arg.var p32.snd.snd.snd.fst, ())))
      (Expr.jump J30.fst (Arg.var p32.fst, Arg.var p32.snd.fst,
        Arg.var p32.snd.snd.fst, Arg.var p32.snd.snd.snd.fst, ()))) Blocks.nil) fun J31 =>
  Expr.jump J31.fst (Arg.var qlen_init, Arg.imm 0, Arg.var olen_init, Arg.imm false, ())

public theorem ded_p2_wp (Γ : Env)
    (hPromote : Γ.Has "kissat_recompute_and_promote" vivRecomputePromoteSpec)
    (hSubBin : Γ.Has "kissat_vivify_subsumes_binary" vivSubsumesBinSpec)
    (hSubCl : Γ.Has "kissat_vivify_subsumes_clause" vivSubsumesClSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar mclr ws1 ws2 : List (BitVec 32)} {mrk lm : List (BitVec 8)} {asz rsz : BitVec 64}
    {R : Mem 64 → Prop} {cref sz implied olen : Val i32} {qlen : Val i64}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivDeduceArrs vs)
    (hw : VivDeduceCoreOk F0 F_cur h vs) (har : DedArOk F_cur h vs ar)
    (hmclr : mclr.length = h.max_vars.toNat)
    (hsz_le : sz.toNat ≤ h.max_vars.toNat)
    (htmp_lt : ∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hlm_len : lm.length = 2 * h.max_vars.toNat)
    (hlm_dom : ∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 ≠ 0#8 →
      ∃ t < sz.toNat, (vs.tmp_lits[t]?.getD 0#32).toNat = l)
    (hws2_len : ws2.length = 2 * h.max_vars.toNat)
    (himp : implied ≠ 0xFFFFFFFF#32 →
      implied.toNat < 2 * h.cur_vars.toNat ∧ vs.values[implied.toNat]?.getD 0#8 = 1#8)
    (himp_cov : implied ≠ 0xFFFFFFFF#32 →
      (vs.level[implied.toNat / 2]?.getD 0#32).toNat = 0 ∨
      implied.toNat / 2 ∈ (ws1.take qlen.toNat).map BitVec.toNat)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcr_ng : arenaClauseGarb vs.arena cref.toNat = false)
    (hconfl : implied = 0xFFFFFFFF#32 →
      VivConflictOk F_cur h vs ∨ (h.confl_type = 0#64 ∧
        ∀ l ∈ arenaClauseLits vs.arena cref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8))
    (hq : VivQueueOk h vs mrk ws1 qlen.toNat)
    (hout : VivOutOk h vs implied ws1 ws2 0 olen.toNat false)
    (hsub : DedSubOk h vs asz)
    (hsw : asz ≠ 0xFFFFFFFFFFFFFFFF#64 → VivDeduceSubWitness F_cur h vs sz.toNat)
    (hsd : asz = 0xFFFFFFFFFFFFFFFF#64 →
      VivSeedOk h vs cref implied ws1 ws2 qlen.toNat olen.toNat false)
    (hm : (DedMem hp h asz rsz vs ar mclr ws1 ws2 mrk lm ⋆ R) m)
    (hQ : DedPost F_cur hp h vs R sz Q) :
    wp Γ Q X (dedP2BodyExpr hp h.mark h.lit_mark h.tmp_lits h.level h.arena h.reason
      h.work_stk1 h.work_stk2 h.cur_vars cref sz implied qlen olen) m := by
  have hmx := hbd.max_vars_lt; have hcv_le := hbd.cur_vars_le
  have hmx' := hmx; unfold dimacsBound at hmx'
  have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  dsimp only [DedMem] at hm
  dsimp only [dedP2BodyExpr, dfv]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64, i64, i32, .bool])
        (fun (qlen_c, _, olen_c, taut_c, ()) mn => ∃ (ar' mclr' : List (BitVec 32))
            (mrk' : List (BitVec 8)) (ws1' ws2' : List (BitVec 32)) (asz' rsz' : BitVec 64),
          DedArOk F_cur h vs ar' ∧ mclr'.length = h.max_vars.toNat ∧
          VivQueueOk h vs mrk' ws1' qlen_c.toNat ∧ ws2'.length = 2 * h.max_vars.toNat ∧
          DedSubOk h vs asz' ∧
          (taut_c = false → olen_c.toNat ≤ h.cur_vars.toNat ∧
            ∀ k < olen_c.toNat, (ws2'[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
          (asz' ≠ 0xFFFFFFFFFFFFFFFF#64 → VivDeduceSubWitness F_cur h vs sz.toNat) ∧
          (asz' = 0xFFFFFFFFFFFFFFFF#64 → taut_c = false →
            VivOutOk h vs implied ws1' ws2' qlen_c.toNat olen_c.toNat false ∧
            VivClosedOk h vs implied ws1' ws2' qlen_c.toNat qlen_c.toNat olen_c.toNat false ∧
            VivSeedOk h vs cref implied ws1' ws2' qlen_c.toNat olen_c.toNat false ∧
            (implied ≠ 0xFFFFFFFF#32 →
              (vs.level[implied.toNat / 2]?.getD 0#32).toNat = 0 ∨
              implied.toNat / 2 ∈ (ws1'.take qlen_c.toNat).map BitVec.toNat)) ∧
          (DedMem hp h asz' rsz' vs ar' mclr' ws1' ws2' mrk' lm ⋆ R) mn)
        (fun _ (qlen_c, _, olen_c, taut_c, ()) mn ⟨ar', mclr', mrk', ws1', ws2', asz', rsz',
            har', hmclr', hq', hws2', hsub', hbd', hsw', hdone, hmn⟩ => by
          rw [Blocks.get_here]
          refine ded_clear_wp Γ hmx htmp_len hsz_le htmp_lt hq' hlm_len hlm_dom hmn
            fun ret mrk'' lm' a' m' hmrk_len hlm_len' hmz hlc ht_t ht_f hm' => ?_
          have htf : ret ≠ 0xFFFFFFFF#32 → taut_c = false := fun hret => by
            cases htc : taut_c
            · rfl
            · exact absurd (ht_t htc).1 hret
          refine hQ ret ar' mclr' ws1' ws2' mrk'' lm' a' rsz' m' har' hmclr' hq'.ws1_len hws2'
            hmrk_len hlm_len' hmz hlc ?_ ?_ ?_ hm'
          · cases htc : taut_c
            · rw [(ht_f htc).2]; exact hsub'
            · rw [(ht_t htc).2]; exact dedSubOk_none h vs
          · intro hasz hret
            have ht := htf hret
            obtain ⟨rfl, rfl⟩ := ht_f ht
            obtain ⟨ho, hcl, hsd', hcov⟩ := hdone hasz ht
            obtain ⟨ho_cv, ho_lt, ho_nd, _, _, _⟩ := ho rfl
            have hent := ded_phase2_sound hw hq' hcr_ref hcr_ng hcl hsd' himp hconfl hcov
            exact ⟨ho_cv, ho_lt, by simpa only [List.map_map, Function.comp_def] using ho_nd,
              hent⟩
          · intro hasz hret
            have ht := htf hret
            obtain ⟨rfl, rfl⟩ := ht_f ht
            exact ⟨(hbd' ht).1, (hbd' ht).2, hsw' hasz⟩)
        (fun _ hJ30 => ?_)
      refine wp_loop_inv (ts := [i64, i64, i32, .bool])
        (fun (qlen_c, qi_c, olen_c, taut_c, ()) mc => ∃ (ar' mclr' : List (BitVec 32))
            (mrk' : List (BitVec 8)) (ws1' ws2' : List (BitVec 32)) (asz' rsz' : BitVec 64),
          DedArOk F_cur h vs ar' ∧ mclr'.length = h.max_vars.toNat ∧
          qlen.toNat ≤ qlen_c.toNat ∧ qi_c.toNat ≤ qlen_c.toNat ∧
          (∀ k < qlen.toNat, ws1'[k]? = ws1[k]?) ∧ ws2'.length = 2 * h.max_vars.toNat ∧
          VivQueueOk h vs mrk' ws1' qlen_c.toNat ∧ DedSubOk h vs asz' ∧
          (asz' ≠ 0xFFFFFFFFFFFFFFFF#64 → VivDeduceSubWitness F_cur h vs sz.toNat) ∧
          VivOutOk h vs implied ws1' ws2' qi_c.toNat olen_c.toNat taut_c ∧
          (asz' = 0xFFFFFFFFFFFFFFFF#64 →
            VivClosedOk h vs implied ws1' ws2' qi_c.toNat qlen_c.toNat olen_c.toNat taut_c ∧
            VivSeedOk h vs cref implied ws1' ws2' qlen_c.toNat olen_c.toNat taut_c) ∧
          (DedMem hp h asz' rsz' vs ar' mclr' ws1' ws2' mrk' lm ⋆ R) mc)
        (fun (_, qi_c, _, _, ()) _ => h.cur_vars.toNat - qi_c.toNat)
        (fun J31 hJ31 => ?_) (fun J31 a mc hinv hrec => ?_)
      · exact hJ31 (qlen, 0#64, olen, false, ()) m ⟨ar, mclr, mrk, ws1, ws2, asz, rsz, har,
          hmclr, Nat.le_refl _, Nat.zero_le _, fun _ _ => rfl, hws2_len, hq, hsub, hsw, hout,
          fun hasz => ⟨fun k hk => absurd hk (Nat.not_lt_zero _), hsd hasz⟩,
          by fperm [DedMem, FullHdr.At] hm⟩
      · obtain ⟨qlen_c, qi_c, olen_c, taut_c, ⟨⟩⟩ := a
        obtain ⟨ar', mclr', mrk', ws1', ws2', asz', rsz', har', hmclr', hql_i, hqi_le, heq_i,
          hws2', hq', hsub', hsw', hout', hcs, hmc⟩ := hinv
        rw [Blocks.get_here]
        dsimp only [DedMem] at hmc
        dsimp only [dfv]
        have hcov : implied ≠ 0xFFFFFFFF#32 →
            (vs.level[implied.toNat / 2]?.getD 0#32).toNat = 0 ∨
            implied.toNat / 2 ∈ (ws1'.take qlen_c.toNat).map BitVec.toNat := fun hi =>
          (himp_cov hi).elim Or.inl fun hmem => Or.inr (by
            obtain ⟨k, hk, hkeq⟩ := (ded_mem_map_take_iff (by
              have := hq.ws1_len; have := hq.qlen_le; omega)).mp hmem
            exact (ded_mem_map_take_iff (by
              have := hq'.ws1_len; have := hq'.qlen_le; omega)).mpr
              ⟨k, by omega, by rw [heq_i k hk]; exact hkeq⟩)
        have hws1'_len := hq'.ws1_len; have hql' := hq'.qlen_le
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hasz : asz' = 0xFFFFFFFFFFFFFFFF#64 := by assumption
              have hqi : qi_c.toNat < qlen_c.toNat := by assumption
              subst hasz
              obtain ⟨hclo, hsd'⟩ := hcs rfl
              refine ded_p2_step_wp Γ hPromote hSubBin hSubCl hbd hlen hw har' hmclr' hlm_len
                hlm_dom hws2' himp hq' hqi hclo hout' hsd'
                (by fperm [DedMem, FullHdr.At] hmc) ?_ ?_
              · intro ar'' mclr'' asz'' rsz'' m'' h1 h2 h3 h4 h5 hm''
                exact hJ30 (qlen_c, qi_c + 1#64, olen_c, taut_c, ()) m''
                  ⟨ar'', mclr'', mrk', ws1', ws2', asz'', rsz'', h1, h2, hq', hws2', h3,
                    fun ht => ⟨(hout' ht).1, (hout' ht).2.1⟩, fun _ => h5,
                    fun h => absurd h h4, hm''⟩
              · intro ar'' mclr'' q'' mrk'' ws1'' ws2'' o'' t'' rsz'' m'' h1 h2 h3 h4 h5 h6 h7 h8
                  h9 hm''
                have hqi1 : (qi_c + 1#64).toNat = qi_c.toNat + 1 := by wnf_omega
                have := h6.qlen_le
                exact hrec (q'', qi_c + 1#64, o'', t'', ()) m'' (by dsimp only; omega)
                  ⟨ar'', mclr'', mrk'', ws1'', ws2'', _, rsz'', h1, h2, by omega, by omega,
                    fun k hk => (h4 k (by omega)).trans (heq_i k hk), h5, h6,
                    dedSubOk_none h vs, fun h => absurd rfl h, by rw [hqi1]; exact h7,
                    fun _ => ⟨by rw [hqi1]; exact h8, h9⟩, hm''⟩
          · ftactic =>
              have hne : ¬asz' = 0xFFFFFFFFFFFFFFFF#64 := by assumption
              exact ⟨ar', mclr', mrk', ws1', ws2', asz', rsz', har', hmclr', hq', hws2', hsub',
                fun ht => ⟨(hout' ht).1, (hout' ht).2.1⟩, hsw', fun h => absurd h hne,
                by fperm [DedMem, FullHdr.At] hmc⟩
          · ftactic =>
              have hge : ¬qi_c.toNat < qlen_c.toNat := by assumption
              have hqe : qi_c.toNat = qlen_c.toNat := by omega
              refine ⟨ar', mclr', mrk', ws1', ws2', asz', rsz', har', hmclr', hq', hws2', hsub',
                fun ht => ⟨(hout' ht).1, (hout' ht).2.1⟩, hsw', fun hasz ht => ?_,
                by fperm [DedMem, FullHdr.At] hmc⟩
              subst ht
              obtain ⟨hclo, hsd'⟩ := hcs hasz
              rw [hqe] at hclo hout'
              exact ⟨hout', hclo, hsd', hcov⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
