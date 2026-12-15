/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DeduceLoops
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Seeding WP Building Blocks for `kissat_vivify_deduce` (`Proofs.Vivify.DeduceSeed`)

- `DedSubOk` (subsumption witness register invariant),
- `dedP1bLargeExpr` / `ded_p1b_large_wp` (seeding from a falsified large clause: optional glue
  promotion, clause subsumption check, and queueing of its literal variables).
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

/-! ## 1. Subsumption Register Invariant -/

/-- `ant_sz` register: none (`-1`), binary (`-2`), or a live entry-arena clause ref. -/
@[expose] public def DedSubOk (h : FullHdr) (vs : ArrVals) (asz : BitVec 64) : Prop :=
  VivSubRefOk h vs asz ∧
  (asz ≠ 0xFFFFFFFFFFFFFFFF#64 → asz ≠ 0xFFFFFFFFFFFFFFFE#64 →
    asz.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
    arenaClauseGarb vs.arena asz.toNat = false)

public theorem dedSubOk_none (h : FullHdr) (vs : ArrVals) : DedSubOk h vs 0xFFFFFFFFFFFFFFFF#64 :=
  ⟨Or.inl rfl, fun hh => absurd rfl hh⟩

public theorem dedSubOk_bin (h : FullHdr) (vs : ArrVals) : DedSubOk h vs 0xFFFFFFFFFFFFFFFE#64 :=
  ⟨Or.inr (Or.inl rfl), fun _ hh => absurd rfl hh⟩

public theorem dedSubOk_ref {h : FullHdr} {vs : ArrVals} {r : BitVec 32}
    (hr : r.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena r.toNat = false) : DedSubOk h vs (r.setWidth 64) := by
  have h64 : (r.setWidth 64).toNat = r.toNat := ded_bv32_setWidth64_toNat r
  exact ⟨Or.inr (Or.inr (by rw [h64]; exact hr)), fun _ _ => by rw [h64]; exact ⟨hr, hng⟩⟩

/-! ## 2. `ded_p1b_large_wp` -/

/-- Seeding from falsified large clause `src_cr`. -/
@[expose] public noncomputable def dedP1bLargeExpr
    (hp pVars pMark pLevel pArena pWs1 : Val i64)
    (cref _sz src_cr : Val i32) (Jexit : Cont [i64]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
    Expr.jump Jexit (Arg.var p.fst, ())) Blocks.nil) fun J31 =>
  dfv (OpCode.zext 32 64) (Arg.var src_cr, ()) fun p =>
  dfv (OpCode.add i64) (Arg.var p.fst, Arg.imm 3, ()) fun p3 =>
  dfv (OpCode.add i64) (Arg.var hp, Arg.imm 48, ()) fun p48 =>
  Expr.load i64 (Arg.var p48.fst) fun ld_len =>
  dfv (OpCode.cmp .ule i64 .bool (by decide)) (Arg.var p3.fst, Arg.var ld_len, ()) fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
      Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
        Expr.jump J31.fst (Arg.var p.fst, ())) Blocks.nil) fun J38 =>
      dfv (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ()) fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      dfv (OpCode.cmp .eq i64 .bool (by decide))
        (Arg.var ld, Arg.imm 18446744073709551615, ()) fun p =>
      Expr.jnz (Arg.var p.fst)
        (dedSrcLoopExpr pVars pMark pLevel pArena pWs1 src_cr J38.fst)
        (Expr.jump J38.fst (Arg.imm 0, ()))) Blocks.nil) fun J37 =>
     dfv (OpCode.cmp .ne i32 .bool (by decide)) (Arg.var src_cr, Arg.var cref, ()) fun p =>
     Expr.jnz (Arg.var p.fst)
       (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
            Expr.jump J37.fst ()) Blocks.nil) fun J40 =>
          Expr.call "kissat_vivify_subsumes_clause" (as := [i64, i32, .bool]) (bs := [.bool])
            (Arg.var hp, Arg.var src_cr, Arg.imm true, ()) fun ok =>
          Expr.jnz (Arg.var ok.fst)
            (dfv (OpCode.zext 32 64) (Arg.var src_cr, ()) fun pr =>
             dfv (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ()) fun p =>
             Expr.store (Arg.var pr.fst) (Arg.var p.fst) (Expr.jump J40.fst ()))
            (Expr.jump J40.fst ())) Blocks.nil) fun J39 =>
        dfv (OpCode.zext 32 64) (Arg.var src_cr, ()) fun p =>
        dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
        dfv (OpCode.add i64) (Arg.var pArena, Arg.var p.fst, ()) fun p =>
        Expr.load i32 (Arg.var p.fst) fun ld =>
        dfv (OpCode.and i32) (Arg.var ld, Arg.imm 4194304, ()) fun p =>
        dfv (OpCode.cmp .ne i32 .bool (by decide)) (Arg.var p.fst, Arg.imm 0, ()) fun p =>
        Expr.jnz (Arg.var p.fst)
          (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 1144, ()) fun p =>
           Expr.store (Arg.imm (t := i64) 1) (Arg.var p.fst)
             (Expr.call "kissat_recompute_and_promote" (as := [i64, i32]) (bs := [])
                (Arg.var hp, Arg.var src_cr, ()) fun _ => Expr.jump J39.fst ()))
          (Expr.jump J39.fst ()))
       (Expr.jump J37.fst ()))
    (Expr.jump J31.fst (Arg.imm 0, ()))

private theorem ded_r2l {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ (P5 ⋆ (P6 ⋆ (P7 ⋆ (P8 ⋆ (P9 ⋆ (P10 ⋆ (P11 ⋆ (P12 ⋆
      (P13 ⋆ R)))))))))))))) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ R) m :=
  fperm% h

public theorem ded_p1b_large_wp (Γ : Env)
    (hPromote : Γ.Has "kissat_recompute_and_promote" vivRecomputePromoteSpec)
    (hSubCl : Γ.Has "kissat_vivify_subsumes_clause" vivSubsumesClSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {sz cref src_cr implied : Val i32} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {Jexit : Cont [i64]}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivDeduceArrs vs)
    (hw : VivDeduceCoreOk F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hlm_len : lm.length = 2 * h.max_vars.toNat)
    (hlm_dom : ∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 ≠ 0#8 →
      ∃ t < sz.toNat, (vs.tmp_lits[t]?.getD 0#32).toNat = l)
    (himp : implied = 0xFFFFFFFF#32) (hct_ne1 : h.confl_type ≠ 1#64)
    (hsrc_eq : src_cr.toNat =
      (if h.confl_type = 2#64 then h.confl_ref.toNat else cref.toNat))
    (hsrc_ref : src_cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsrc_ng : arenaClauseGarb vs.arena src_cr.toNat = false)
    (hfal_src : ∀ l ∈ arenaClauseLits vs.arena src_cr.toNat, vs.values[l]?.getD 0#8 = 0xFF#8)
    (hq0 : VivQueueOk h vs vs.mark vs.work_stk1 0)
    (hm : (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 0#64 vs vs.arena vs.min_clr vs.work_stk1
      vs.work_stk2 vs.mark lm ⋆ R) m)
    (hJ : ∀ (qlen : Val i64) (ar mclr : List (BitVec 32)) (mrk1 : List (BitVec 8))
        (ws1_1 : List (BitVec 32)) (asz1 rsz1 : BitVec 64) (m' : Mem 64),
      DedArOk F_cur h vs ar → mclr.length = h.max_vars.toNat →
      VivQueueOk h vs mrk1 ws1_1 qlen.toNat →
      (asz1 = 0xFFFFFFFFFFFFFFFF#64 →
        VivSeedOk h vs cref implied ws1_1 vs.work_stk2 qlen.toNat 0 false) →
      DedSubOk h vs asz1 →
      (asz1 ≠ 0xFFFFFFFFFFFFFFFF#64 → VivDeduceSubWitness F_cur h vs sz.toNat) →
      (DedMem hp h asz1 rsz1 vs ar mclr ws1_1 vs.work_stk2 mrk1 lm ⋆ R) m' →
      Jexit (qlen, ()) m') :
    wp Γ Q X (dedP1bLargeExpr hp h.cur_vars h.mark h.level h.arena h.work_stk1
      cref sz src_cr Jexit) m := by
  have hmx := hbd.max_vars_lt; have hcv_le := hbd.cur_vars_le; have hal := hbd.arena_len_le
  have hac := hbd.arena_cap_lt
  have har0 := dedArOk_init hlen hw hnd
  have hmclr0 : vs.min_clr.length = h.max_vars.toNat := hlen .min_clr (by decide)
  have hsrc_wf := hw.arena.refs_wf src_cr.toNat hsrc_ref
  have hmx' := hmx; unfold dimacsBound at hmx' hac
  have hsrc_ar := (har0.bd hal hsrc_ref).2
  have hsrc0 : src_cr.toNat < vs.arena.length := by omega
  have hlits_cov : ∀ (ar : List (BitVec 32)) (ws1_1 : List (BitVec 32)) (q : Val i64),
      (∀ l ∈ arenaClauseLits vs.arena src_cr.toNat,
        (vs.level[l / 2]?.getD 0#32).toNat = 0 ∨
          l / 2 ∈ (ws1_1.take q.toNat).map BitVec.toNat) →
      VivSeedOk h vs cref implied ws1_1 vs.work_stk2 q.toNat 0 false := by
    intro _ ws1_1 q hc _
    dsimp only [VivSeedOk]
    rw [ite_eq_right (fun hh => hh himp), ite_eq_right hct_ne1, ← hsrc_eq]
    exact hc
  have hset_ant : ∀ (a r x : BitVec 64),
      ((h.set_ant_sz a).set_res_sz r).set_ant_sz x = (h.set_ant_sz x).set_res_sz r :=
    fun _ _ _ => by cases h; rfl
  have hset_res : ∀ (a r x : BitVec 64),
      ((h.set_ant_sz a).set_res_sz r).set_res_sz x = (h.set_ant_sz a).set_res_sz x :=
    fun _ _ _ => by cases h; rfl
  dsimp only [dedP1bLargeExpr, dfv]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64])
        (fun (q, ()) mq => ∃ (ar mclr : List (BitVec 32)) (mrk1 : List (BitVec 8))
            (ws1_1 : List (BitVec 32)) (asz1 rsz1 : BitVec 64),
          DedArOk F_cur h vs ar ∧ mclr.length = h.max_vars.toNat ∧
          VivQueueOk h vs mrk1 ws1_1 q.toNat ∧
          (asz1 = 0xFFFFFFFFFFFFFFFF#64 →
            VivSeedOk h vs cref implied ws1_1 vs.work_stk2 q.toNat 0 false) ∧
          DedSubOk h vs asz1 ∧
          (asz1 ≠ 0xFFFFFFFFFFFFFFFF#64 → VivDeduceSubWitness F_cur h vs sz.toNat) ∧
          (DedMem hp h asz1 rsz1 vs ar mclr ws1_1 vs.work_stk2 mrk1 lm ⋆ R) mq)
        (fun _ (q, ()) mq ⟨ar, mclr, mrk1, ws1_1, asz1, rsz1, h1, h2, h3, h4, h5, h6, hmq⟩ => by
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic => exact hJ q ar mclr mrk1 ws1_1 asz1 rsz1 mq h1 h2 h3 h4 h5 h6 hmq)
        (fun _ hJ31 => ?_)
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (ts := [])
            (fun () ms => ∃ (ar mclr : List (BitVec 32)) (asz rsz : BitVec 64),
              DedArOk F_cur h vs ar ∧ mclr.length = h.max_vars.toNat ∧ DedSubOk h vs asz ∧
              (asz ≠ 0xFFFFFFFFFFFFFFFF#64 → VivDeduceSubWitness F_cur h vs sz.toNat) ∧
              (DedMem hp h asz rsz vs ar mclr vs.work_stk1 vs.work_stk2 vs.mark lm ⋆ R) ms)
            (fun _ () ms ⟨ar, mclr, asz, rsz, har, hmclr, hsub, hsw, hms⟩ => by
              rw [Blocks.get_here]; dsimp only
              have hbd_ar := (har.bd hal hsrc_ref).2
              have hsrc2 : src_cr.toNat + 2 < ar.length := by omega
              refine wp_join_group (ts := [i64])
                (fun (q, ()) mq => ∃ (mrk1 : List (BitVec 8)) (ws1_1 : List (BitVec 32)),
                  VivQueueOk h vs mrk1 ws1_1 q.toNat ∧
                  (asz = 0xFFFFFFFFFFFFFFFF#64 →
                    VivSeedOk h vs cref implied ws1_1 vs.work_stk2 q.toNat 0 false) ∧
                  (DedMem hp h asz rsz vs ar mclr ws1_1 vs.work_stk2 mrk1 lm ⋆ R) mq)
                (fun _ (q, ()) mq ⟨mrk1, ws1_1, hq1, hsd1, hmq⟩ => by
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨ar, mclr, mrk1, ws1_1, asz, rsz, har, hmclr, hq1, hsd1, hsub, hsw,
                        hmq⟩)
                (fun _ hJ38 => ?_)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hasz : asz = 0xFFFFFFFFFFFFFFFF#64 := by assumption
                    refine ded_src_loop_wp Γ hbd hlen hw har (csz := ar[src_cr.toNat + 2]'hsrc2)
                      (by unfold arenaClauseSize
                          rw [List.getElem?_eq_getElem hsrc2, Option.getD_some])
                      hsrc_ref hsrc_ng hfal_src hq0 hms
                      fun q mrk1 ws1_1 mq hq1 hcov1 hmq => ?_
                    exact hJ38 (q, ()) mq ⟨mrk1, ws1_1, hq1,
                      fun _ => hlits_cov ar ws1_1 q hcov1, hmq⟩
                · ftactic =>
                    have hasz : ¬asz = 0xFFFFFFFFFFFFFFFF#64 := by assumption
                    exact ⟨vs.mark, vs.work_stk1, hq0, fun he => absurd he hasz, hms⟩)
            (fun _ hJ37 => ?_)
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_group (ts := [])
                  (fun () mp => ∃ (ar mclr : List (BitVec 32)) (rsz : BitVec 64),
                    DedArOk F_cur h vs ar ∧ mclr.length = h.max_vars.toNat ∧
                    (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 rsz vs ar mclr vs.work_stk1 vs.work_stk2
                      vs.mark lm ⋆ R) mp)
                  (fun _ () mp ⟨ar, mclr, rsz, har, hmclr, hmp⟩ => by
                    rw [Blocks.get_here]; dsimp only
                    have hlits_ar := har.lits hsrc_ref
                    have href_ar : src_cr.toNat ∈ arenaClauseRefs ar h.arena_len.toNat := by
                      rw [har.refs]; exact hsrc_ref
                    have hng_ar : arenaClauseGarb ar src_cr.toNat = false := by
                      rw [har.garb hsrc_ref]; exact hsrc_ng
                    refine wp_join_group (ts := [])
                      (fun () mf => ∃ asz : BitVec 64, DedSubOk h vs asz ∧
                        (asz ≠ 0xFFFFFFFFFFFFFFFF#64 → VivDeduceSubWitness F_cur h vs sz.toNat) ∧
                        (DedMem hp h asz rsz vs ar mclr vs.work_stk1 vs.work_stk2 vs.mark lm ⋆ R)
                          mf)
                      (fun _ () mf ⟨asz, hsub, hsw, hmf⟩ => by
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic => exact ⟨ar, mclr, asz, rsz, har, hmclr, hsub, hsw, hmf⟩)
                      (fun _ hJ40 => ?_)
                    have hlens_sc : ArrLensOk (dedHdr h 0xFFFFFFFFFFFFFFFF#64 rsz)
                        vivSubsumesClArrs { vs with arena := ar, lit_mark := lm } := by
                      refine viv_arrLensOk_of_cfgEq (dedHdr_cfg h _ _) fun t ht => ?_
                      simp only [vivSubsumesClArrs, List.mem_cons, List.not_mem_nil,
                        or_false] at ht
                      rcases ht with rfl | rfl | rfl | rfl
                      · exact har.len
                      · exact hlm_len
                      · exact hlen .values (by decide)
                      · exact hlen .level (by decide)
                    refine wp_call_of_spec _ _ (hSubCl _ mp _ X ?_)
                    refine ⟨F_cur, dedHdr h 0xFFFFFFFFFFFFFFFF#64 rsz,
                      { vs with arena := ar, lit_mark := lm }, _, hmx, hbd.arena_cap_lt, hcv_le,
                      hal, hlens_sc, har.inv, hw.vals_domain, href_ar, hng_ar,
                      ded_mem_subCl hmp, fun ok hok => ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hok' := hok (by assumption)
                          have hsw : VivDeduceSubWitness F_cur h vs sz.toNat := by
                            refine ded_subWitness_of_cover hcv_le
                              (hw.arena.entails _ hsrc_ref hsrc_ng) (fun l hl => ?_)
                              (fun l hl => ?_) hlm_dom
                            · have hok_l := hok' l (by
                                show l ∈ arenaClauseLits ar src_cr.toNat
                                rw [hlits_ar]; exact hl)
                              exact ⟨hok_l.1, hok_l.2.elim Or.inl (fun h => Or.inr h.2)⟩
                            · left; rw [hfal_src l hl]; decide
                          rename_i hm'; rw [hset_ant] at hm'
                          exact ⟨src_cr.setWidth 64, dedSubOk_ref hsrc_ref hsrc_ng,
                            fun _ => hsw, ded_r2l hm'⟩
                      · ftactic =>
                          exact ⟨0xFFFFFFFFFFFFFFFF#64, dedSubOk_none h vs,
                            fun hh => absurd rfl hh, hmp⟩)
                  (fun _ hJ39 => ?_)
                have hlens_rec : ArrLensOk (dedHdr h 0xFFFFFFFFFFFFFFFF#64 1#64) vivRecomputeArrs
                    { vs with arena := vs.arena, min_clr := vs.min_clr } :=
                  viv_arrLensOk_of_cfgEq (dedHdr_cfg h _ _) fun t ht =>
                    hlen t ((by decide : vivRecomputeArrs ⊆ vivDeduceArrs) ht)
                have hcl_mv : h.cur_level.toNat ≤ h.max_vars.toNat := by
                  have := hw.cur_level_le; have := hbd.trail_end_le; omega
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i hm'; rw [hset_res] at hm'
                      refine wp_call_of_spec _ _ (hPromote _ _ _ X ?_)
                      refine ⟨F_cur, dedHdr h 0xFFFFFFFFFFFFFFFF#64 1#64,
                        { vs with arena := vs.arena, min_clr := vs.min_clr }, _, hmx, hac,
                        hcv_le, hal, hcl_mv, hlens_rec, hw.arena, hnd, hsrc_ref, hsrc_ng,
                        ded_mem_rec (ws1 := vs.work_stk1) (ws2 := vs.work_stk2) (mrk := vs.mark)
                          (lm := lm) (R := R) (ded_r2l hm'),
                        fun ar' mclr' m'' hlen' hmclr' hinv' hnd' hpres' hm'' => ?_⟩
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact ⟨ar', mclr', 1#64, har0.trans hlen' hinv' hnd' hpres', hmclr',
                            ded_mem_rec_back hm''⟩
                  · ftactic =>
                      exact ⟨vs.arena, vs.min_clr, 0#64, har0, hmclr0, hm⟩
            · ftactic =>
                exact ⟨vs.arena, vs.min_clr, 0xFFFFFFFFFFFFFFFF#64, 0#64, har0, hmclr0,
                  dedSubOk_none h vs, fun hh => absurd rfl hh, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
