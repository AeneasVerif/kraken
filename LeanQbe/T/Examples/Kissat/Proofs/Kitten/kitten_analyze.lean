/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_analyze_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_move_to_front
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_watch_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_analyze
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Analyze
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kitten_analyze` (`Proofs.Kitten.kitten_analyze`)

Proves `Func.wp Γ kitten_analyze_body` against `kittenAnalyzeSpec` under
canonical `framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Phase 1: UIP Resolution Loop Step -/

@[reducible] private def k2aUipStepExpr (E : KittenSub) (kPtr : BitVec 64)
    (clvl idx_bv : BitVec 32) (B : Cont [i32, i32]) (L' : Cont [i32]) :
    Expr Val Cont [.bool] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 20, ()) } fun p_1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 4, ()) }
    fun p_2 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p_2.fst, ()) }
    fun p_3 =>
  Expr.load i32 (Arg.var p_3.fst) fun ld =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
      args := (Arg.var ld, Arg.imm 0, ()) } fun p_4 =>
  Expr.jnz (Arg.var p_4.fst)
    (Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
        args := (Arg.var idx_bv, Arg.imm 0, ()) } fun p_5 =>
    Expr.jnz (Arg.var p_5.fst)
      (Expr.jump B (Arg.var idx_bv, Arg.imm 4294967295, ()))
      (Expr.let_
        { sig := [i32, i32], code := OpCode.sub i32,
          args := (Arg.var idx_bv, Arg.imm 1, ()) } fun p =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p_6 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_6.fst, Arg.imm 4, ()) } fun p_7 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oTrl)), Arg.var p_7.fst, ()) } fun p_8 =>
      Expr.load i32 (Arg.var p_8.fst) fun ld =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.lshr i32,
          args := (Arg.var ld, Arg.imm 1, ()) } fun p_9 =>
      Expr.group (sig := [[i32]])
        (fun _ => Blocks.cons (fun _ => Expr.jump L' (Arg.var p.fst, ())) Blocks.nil)
        fun Js =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_9.fst, ()) }
          fun p_10 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_10.fst, Arg.imm 4, ()) } fun p_11 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)), Arg.var p_11.fst, ()) }
          fun p_12 =>
        Expr.load i32 (Arg.var p_12.fst) fun ld_1 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.and i32,
            args := (Arg.var ld_1, Arg.imm 2, ()) } fun p_13 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
            args := (Arg.var p_13.fst, Arg.imm 0, ()) } fun p_14 =>
        Expr.jnz (Arg.var p_14.fst)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_9.fst, ()) }
            fun p_15 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_15.fst, Arg.imm 4, ()) } fun p_16 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oLvl)), Arg.var p_16.fst, ()) }
            fun p_17 =>
          Expr.load i32 (Arg.var p_17.fst) fun ld_2 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
              args := (Arg.var ld_2, Arg.var clvl, ()) } fun p_18 =>
          Expr.jnz (Arg.var p_18.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 20, ()) }
              fun p_19 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_19.fst, Arg.imm 4, ()) } fun p_20 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var kPtr, Arg.var p_20.fst, ()) } fun p_21 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 20, ()) }
              fun p_22 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_22.fst, Arg.imm 4, ()) } fun p_23 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var kPtr, Arg.var p_23.fst, ()) } fun p_24 =>
            Expr.load i32 (Arg.var p_24.fst) fun ld_3 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.sub i32,
                args := (Arg.var ld_3, Arg.imm 1, ()) } fun p_25 =>
            Expr.store (Arg.var p_25.fst) (Arg.var p_21.fst)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 20, ()) }
                fun p_26 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_26.fst, Arg.imm 4, ()) } fun p_27 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var kPtr, Arg.var p_27.fst, ()) } fun p_28 =>
              Expr.load i32 (Arg.var p_28.fst) fun ld_4 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var ld_4, Arg.imm 0, ()) } fun p_29 =>
              Expr.jnz (Arg.var p_29.fst)
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.xor i32,
                    args := (Arg.var ld, Arg.imm 1, ()) } fun p_30 =>
                Expr.jump B (Arg.var p.fst, Arg.var p_30.fst, ()))
                (Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var p_9.fst, ()) } fun p_31 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_31.fst, Arg.imm 4, ()) } fun p_32 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oRsn)), Arg.var p_32.fst, ()) }
                  fun p_33 =>
                Expr.load i32 (Arg.var p_33.fst) fun ld_5 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                    args := (Arg.var ld_5, Arg.imm 4294967295, ()) } fun p_34 =>
                Expr.jnz (Arg.var p_34.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.xor i32,
                      args := (Arg.var ld, Arg.imm 1, ()) } fun p_35 =>
                  Expr.jump B (Arg.var p.fst, Arg.var p_35.fst, ()))
                  (Expr.call (as := [i64, i32, i32]) (bs := []) "kitten_analyze_clause"
                    (Arg.var kPtr, Arg.var ld_5, Arg.var p_9.fst, ())
                    fun _ => Expr.jump Js.fst (Arg.imm 4294967295, ())))))
            (Expr.jump Js.fst (Arg.imm 4294967295, ())))
          (Expr.jump Js.fst (Arg.imm 4294967295, ()))))
    (Expr.jump B (Arg.var idx_bv, Arg.imm 4294967295, ()))

private theorem k2a_uip_loop_step {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks st : KittenState} {clvl idx_bv : BitVec 32} {R : Mem 64 → Prop} {mL : Mem 64}
    {B : Cont [i32, i32]} {L' : Cont [i32]}
    (hAnaCl : Γ.Has "kitten_analyze_clause" kittenAnalyzeClauseSpec)
    (hE : E.Valid) (hclvl : clvl = ks.lvl)
    (hinvL : KittenAnaInv E P st idx_bv.toNat) (hpresL : KittenAnaPreserved ks st)
    (htlL : kittenTailEq E.cap ks st)
    (hentL : kittenSemEntails P (kittenResolventLits st idx_bv.toNat))
    (hmL : K2AnalyzeMem E kPtr st R mL)
    (hB : ∀ (b : BitVec 32 × BitVec 32 × KittenState) (mb : Mem 64),
      K2AnaBrkPost E P ks b.2.1 b.2.2 ∧ K2AnalyzeMem E kPtr b.2.2 R mb →
      B (b.1, b.2.1, ()) mb)
    (hL : ∀ (p : BitVec 32 × KittenState) (ml : Mem 64), p.1.toNat < idx_bv.toNat →
      KittenAnaInv E P p.2 p.1.toNat ∧ KittenAnaPreserved ks p.2 ∧
      kittenTailEq E.cap ks p.2 ∧ kittenSemEntails P (kittenResolventLits p.2 p.1.toNat) ∧
      K2AnalyzeMem E kPtr p.2 R ml → L' (p.1, ()) ml) :
    wp Γ Q X (k2aUipStepExpr E kPtr clvl idx_bv B L') mL := by
  dsimp only [k2aUipStepExpr]
  dsimp only [K2AnalyzeMem] at hmL
  generalize hRuip : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) st.ana ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) st.kl ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) st.clOff ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) st.clSz ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) st.arena ⋆
            (kittenAnalyzeRest E kPtr st ⋆ R)))))) = R_uip at hmL
  have hkhL : (kittenHdrWords st).length = 32 := kittenHdrWords_length hinvL.shapes.hdrTail_len
  have h20_L : (kittenHdrWords st)[80 / 4]'(by rw [hkhL]; decide) = st.openCnt := rfl
  sym =>
    fstep; fstep; fstep; fstep; fstep
    ftactic =>
      rw [h20_L]
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · sym =>
          fstep
          ftactic =>
            refine ⟨fun _ => ?_, fun hidx_nz => ?_⟩
            · rw [← hRuip] at hmL
              exact hB (idx_bv, 0xFFFFFFFF#32, st) mL
                ⟨k2AnaBrkPost_of_uip_ff hinvL hpresL htlL, hmL⟩
            · have hne : idx_bv ≠ 0#32 := by intro h; simp [h] at hidx_nz
              have hidx_pos : 0 < idx_bv.toNat :=
                Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
              have hidx_sub : (idx_bv - 1#32).toNat = idx_bv.toNat - 1 := by
                rw [BitVec.toNat_sub]; have := idx_bv.isLt; simp; omega
              let p := st.trl[idx_bv.toNat - 1]?.getD 0#32
              obtain ⟨hidx'_lt, hidx'_mv, hp_lt, hpv_eq, hpv_mv, hidx_succ, hp_eq, _⟩ :=
                k2a_ana_loop_p_facts hinvL hidx_pos hidx_sub
              have hinvL' : KittenAnaInv E P st ((idx_bv.toNat - 1) + 1) := by rwa [← hidx_succ]
              have hentL' : kittenSemEntails P
                  (kittenResolventLits st ((idx_bv.toNat - 1) + 1)) := by rwa [← hidx_succ]
              have hidx_trl : (idx_bv - 1#32).toNat < st.trl.length := by
                rw [hinvL.shapes.trl_len]; exact hidx'_mv
              have hp_get : st.trl[(idx_bv - 1#32).toNat]'hidx_trl = p := by
                dsimp only [p]
                rw [← hp_eq, List.getElem?_eq_getElem hidx_trl, Option.getD_some]
              have hpv_fl : (p >>> 1).toNat < st.flags.length := by
                rw [hinvL.shapes.flags_len]; exact hpv_mv
              have hpv_lv : (p >>> 1).toNat < st.lvlArr.length := by
                rw [hinvL.shapes.lvlArr_len]; exact hpv_mv
              have hpv_rs : (p >>> 1).toNat < st.rsn.length := by
                rw [hinvL.shapes.rsn_len]; exact hpv_mv
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [hp_get]
                  refine wp_unroll_group fun Js hJs => ?_
                  sym =>
                    fstep; fstep; fstep; fstep; fstep; fstep
                    ftactic =>
                      refine ⟨fun hfl_t => ?_, fun hfl_f => ?_⟩
                      · have hfl_hit : (st.flags[p.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
                          have hc : (st.flags[(p >>> 1).toNat]'hpv_fl &&& 2#32) ≠ 0#32 := by
                            simpa [Arg.val] using hfl_t
                          rwa [← hpv_eq, List.getElem?_eq_getElem hpv_fl, Option.getD_some]
                        sym =>
                          fstep; fstep; fstep; fstep; fstep
                          ftactic =>
                            refine ⟨fun hlv_t => ?_, fun hlv_f => ?_⟩
                            · have hlvl_hit : st.lvlArr[p.toNat / 2]?.getD 0#32 = st.lvl := by
                                have hc : st.lvlArr[(p >>> 1).toNat]'hpv_lv = clvl := by
                                  simpa [Arg.val] using hlv_t
                                rw [← hpv_eq, List.getElem?_eq_getElem hpv_lv, Option.getD_some,
                                  hpresL.lvl, ← hclvl]
                                exact hc
                              obtain ⟨_, hinv1, hpres1, htl1', hres_hit⟩ :=
                                k2a_resolvent_step_hit hinvL' ⟨hfl_hit, hlvl_hit⟩
                              have hent_hit : kittenSemEntails P ((p.toNat ^^^ 1) ::
                                  kittenResolventLits { st with openCnt := st.openCnt - 1#32 }
                                    (idx_bv.toNat - 1)) :=
                                kittenSemEntails_subset hres_hit hentL'
                              sym =>
                                fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                                fstep; fstep; fstep; fstep; fstep; fstep
                                ftactic =>
                                  rename_i _ pOp pOp_h _ hm1
                                  rw [pOp_h, h20_L, k2a_hdr_set_open] at hm1
                                  refine ⟨fun hop0_t => ?_, fun hop0_f => ?_⟩
                                  · have hop0 : ({ st with openCnt := st.openCnt - 1#32 } :
                                        KittenState).openCnt = 0#32 := by
                                      simpa [Arg.val, pOp_h, h20_L, k2a_hdr_set_open] using hop0_t
                                    sym =>
                                      fstep
                                      ftactic =>
                                        rw [← hRuip] at hm1
                                        exact hB (idx_bv - 1#32, p ^^^ 1#32,
                                          { st with openCnt := st.openCnt - 1#32 }) _
                                          ⟨k2a_ana_uip_exit_post hinv1 hpresL hpres1 htlL htl1' rfl
                                            hop0 hp_lt hlvl_hit hent_hit, hm1⟩
                                  · have hst1_ne : st.openCnt - 1#32 ≠ 0#32 := by
                                      intro heq; simp [Arg.val, pOp_h, h20_L, heq] at hop0_f
                                    have hst1_pos : 0 < ({ st with openCnt := st.openCnt - 1#32 } :
                                        KittenState).openCnt.toNat :=
                                      Nat.pos_of_ne_zero fun h =>
                                        hst1_ne (BitVec.eq_of_toNat_eq h)
                                    obtain ⟨_, _, _, hrsn_ne, hrsn_lt, hp_mem, hp_uniq, hoth⟩ :=
                                      k2a_rsn_pre hinv1 hidx'_lt hst1_pos hlvl_hit
                                    sym =>
                                      fstep; fstep; fstep; fstep; fstep
                                      ftactic =>
                                        refine ⟨fun hrsn_ff => ?_, fun _ => ?_⟩
                                        · exfalso
                                          have hc : st.rsn[(p >>> 1).toNat]'hpv_rs =
                                              0xFFFFFFFF#32 := by simpa [Arg.val] using hrsn_ff
                                          apply hrsn_ne; dsimp only
                                          rw [List.getElem?_eq_getElem hpv_rs, Option.getD_some]
                                          exact hc
                                        · rw [← hRuip] at hm1
                                          have hm1' : (kittenMem E kPtr { st with
                                              openCnt := st.openCnt - 1#32 } ⋆ R) _ :=
                                            k2Analyze_to_kittenMem hm1
                                          have hrsn_get : st.rsn[(p >>> 1).toNat]'hpv_rs =
                                              st.rsn[(p >>> 1).toNat]?.getD 0#32 := by
                                            rw [List.getElem?_eq_getElem hpv_rs, Option.getD_some]
                                          rw [hrsn_get]
                                          refine wp_call_of_spec _ _
                                            (hAnaCl (kPtr, st.rsn[(p >>> 1).toNat]?.getD 0#32,
                                              p >>> 1, ()) _ _ _
                                              ⟨E, P, { st with openCnt := st.openCnt - 1#32 },
                                                idx_bv.toNat - 1, R,
                                                ⟨hE, hinv1, hrsn_lt,
                                                  ⟨p.toNat / 2, Nat.div_lt_of_lt_mul hp_lt,
                                                    hlvl_hit⟩,
                                                  fun l hl hne => by
                                                    have h1 := hoth l hl
                                                      (by rw [hpv_eq] at hne; exact hne)
                                                    exact ⟨h1.1, fun _ => h1.2⟩,
                                                  fun _ => by
                                                    refine ⟨p.toNat, hp_mem, hpv_eq.symm, hp_uniq,
                                                      by rw [hpv_eq]; exact hfl_hit,
                                                      by rw [hpv_eq]; exact hlvl_hit, hent_hit⟩⟩,
                                                hm1', ?_⟩)
                                          rintro ks2 m2 ⟨hinv2, hpres2, htl2, hent2, _⟩ hm2
                                          exact hJs (0xFFFFFFFF#32, ()) m2
                                            (hL (idx_bv - 1#32, ks2) m2
                                              (by dsimp only; rw [hidx_sub]; omega)
                                              ⟨by dsimp only; rw [hidx_sub]; exact hinv2,
                                               kittenAnaPreserved_trans hpresL
                                                 (kittenAnaPreserved_trans hpres1 hpres2),
                                               kittenTailEq_trans (kittenTailEq_trans htlL htl1')
                                                 htl2,
                                               by dsimp only; rw [hidx_sub]; exact hent2,
                                               kittenMem_to_k2Analyze hm2⟩)
                            · have hnlv : st.lvlArr[p.toNat / 2]?.getD 0#32 ≠ st.lvl := by
                                have hc : st.lvlArr[(p >>> 1).toNat]'hpv_lv ≠ clvl := by
                                  simpa [Arg.val] using hlv_f
                                rw [← hpv_eq, List.getElem?_eq_getElem hpv_lv, Option.getD_some,
                                  hpresL.lvl, ← hclvl]
                                exact hc
                              obtain ⟨hinvS, hresS⟩ :=
                                k2a_resolvent_step_skip hinvL' fun h => hnlv h.2
                              rw [← hRuip] at hmL
                              exact hJs (0xFFFFFFFF#32, ()) mL
                                (hL (idx_bv - 1#32, st) mL (by dsimp only; rw [hidx_sub]; omega)
                                  ⟨by dsimp only; rw [hidx_sub]; exact hinvS, hpresL, htlL,
                                   by dsimp only; rw [hidx_sub, ← hresS]; exact hentL', hmL⟩)
                      · have hfl0 : (st.flags[p.toNat / 2]?.getD 0#32 &&& 2#32) = 0#32 := by
                          have hc : (st.flags[(p >>> 1).toNat]'hpv_fl &&& 2#32) = 0#32 := by
                            simpa [Arg.val] using hfl_f
                          rwa [← hpv_eq, List.getElem?_eq_getElem hpv_fl, Option.getD_some]
                        obtain ⟨hinvS, hresS⟩ := k2a_resolvent_step_skip hinvL' fun h => h.1 hfl0
                        rw [← hRuip] at hmL
                        exact hJs (0xFFFFFFFF#32, ()) mL
                          (hL (idx_bv - 1#32, st) mL (by dsimp only; rw [hidx_sub]; omega)
                            ⟨by dsimp only; rw [hidx_sub]; exact hinvS, hpresL, htlL,
                             by dsimp only; rw [hidx_sub, ← hresS]; exact hentL', hmL⟩)
      · rw [← hRuip] at hmL
        exact hB (idx_bv, 0xFFFFFFFF#32, st) mL ⟨k2AnaBrkPost_of_uip_ff hinvL hpresL htlL, hmL⟩

/-! ## 2. Phase 2: `kl[0] = uip`, Jump-Level Loop, & Watch-Lit Swap -/

@[reducible] private def k2aJlvlSwapExpr (E : KittenSub) (kPtr : BitVec 64) (uip : BitVec 32)
    (cont : BitVec 32 → BitVec 32 → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)), Arg.var p.fst, ()) } fun p =>
  Expr.store (Arg.var (t := i32) uip) (Arg.var p.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 16, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
      fun p =>
    Expr.load i32 (Arg.var p.fst) fun ld =>
    Expr.group (sig := [[i32, i32, i32]])
      (fun Js =>
        Blocks.cons
          (fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                args := (Arg.var p.snd.snd.fst, Arg.var ld, ()) } fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.let_
                { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var p.snd.snd.fst, ()) } fun p_2 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_2.fst, Arg.imm 4, ()) } fun p_3 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)), Arg.var p_3.fst, ()) }
                fun p_4 =>
              Expr.load i32 (Arg.var p_4.fst) fun ld =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.lshr i32,
                  args := (Arg.var ld, Arg.imm 1, ()) } fun p_5 =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_5.fst, ()) }
                fun p_6 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_6.fst, Arg.imm 4, ()) } fun p_7 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oLvl)), Arg.var p_7.fst, ()) }
                fun p_8 =>
              Expr.load i32 (Arg.var p_8.fst) fun ld =>
              Expr.group (sig := [[i32, i32]])
                (fun _ =>
                  Blocks.cons
                    (fun p_9 =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var p.snd.snd.fst, Arg.imm 1, ()) } fun p =>
                      Expr.jump Js.fst (Arg.var p_9.fst, Arg.var p_9.snd.fst, Arg.var p.fst, ()))
                    Blocks.nil)
                fun Js =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                    args := (Arg.var ld, Arg.var p.fst, ()) } fun p_9 =>
                Expr.jnz (Arg.var p_9.fst)
                  (Expr.jump Js.fst (Arg.var ld, Arg.var p.snd.snd.fst, ()))
                  (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())))
              (Expr.group (sig := [[]])
                (fun _ => Blocks.cons (fun _ => cont ld p.fst) Blocks.nil)
                fun Js =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool rfl,
                    args := (Arg.var ld, Arg.imm 2, ()) } fun p_2 =>
                Expr.jnz (Arg.var p_2.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                      args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p_3 =>
                  Expr.jnz (Arg.var p_3.fst)
                    (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) }
                      fun p_4 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p_5 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)),
                          Arg.var p_5.fst, ()) } fun p_6 =>
                    Expr.load i32 (Arg.var p_6.fst) fun ld =>
                    Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) }
                      fun p_7 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_7.fst, Arg.imm 4, ()) } fun p_8 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)),
                          Arg.var p_8.fst, ()) } fun p_9 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var p.snd.fst, ()) } fun p_10 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_10.fst, Arg.imm 4, ()) } fun p_11 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)),
                          Arg.var p_11.fst, ()) } fun p_12 =>
                    Expr.load i32 (Arg.var p_12.fst) fun ld_1 =>
                    Expr.store (Arg.var ld_1) (Arg.var p_9.fst)
                      (Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var p.snd.fst, ()) } fun p_13 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_13.fst, Arg.imm 4, ()) } fun p_14 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)),
                            Arg.var p_14.fst, ()) } fun p_15 =>
                      Expr.store (Arg.var ld) (Arg.var p_15.fst) (Expr.jump Js.fst ())))
                    (Expr.jump Js.fst ()))
                  (Expr.jump Js.fst ())))
          Blocks.nil)
      fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 1, Arg.imm 1, ()))

private theorem k2a_jlvl_swap {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stF : KittenState} {uip : BitVec 32} {R : Mem 64 → Prop} {mf : Mem 64}
    {cont : BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hE : E.Valid) (hmv : ks.max_v = E.mv32) (hlvl_pos : 0 < ks.lvl.toNat)
    (hinvF : KittenInv E.cap P stF) (hsyncF : KittenTrailSynced stF)
    (hpresF : KittenAnaPreserved ks stF) (htlF : kittenTailEq E.cap ks stF)
    (hnkl_pos : 1 ≤ stF.nkl.toNat) (hnkl_le : stF.nkl.toNat ≤ stF.nv.toNat)
    (hkl_ntF : ∀ k, 1 ≤ k → k < stF.nkl.toNat →
      let l := (stF.kl[k]?.getD 0#32).toNat
      l < 2 * stF.nv.toNat ∧ 0 < (stF.lvlArr[l / 2]?.getD 0#32).toNat ∧
      (stF.lvlArr[l / 2]?.getD 0#32).toNat < stF.lvl.toNat ∧ stF.vals[l]? = some 2#8)
    (hmf : K2AnalyzeMem E kPtr stF R mf)
    (hcont : ∀ (jlvl : BitVec 32) (stSw : KittenState) (m4 : Mem 64),
      jlvl.toNat < ks.lvl.toNat →
      (stF.nkl.toNat = 1 → jlvl = 0#32) →
      (2 ≤ stF.nkl.toNat → 0 < jlvl.toNat) →
      KittenInv E.cap P stSw → KittenTrailSynced stSw → KittenAnaPreserved ks stSw →
      kittenTailEq E.cap ks stSw → stSw.nkl = stF.nkl → stSw.nana = stF.nana →
      stSw.ana = stF.ana → stSw.kl[0]? = some uip →
      (∀ x ∈ uip.toNat :: ((stF.kl.take stF.nkl.toNat).drop 1).map BitVec.toNat,
        x ∈ (stSw.kl.take stSw.nkl.toNat).map BitVec.toNat) →
      (∀ k, 1 ≤ k → k < stSw.nkl.toNat →
        let l := (stSw.kl[k]?.getD 0#32).toNat
        l < 2 * stSw.nv.toNat ∧ 0 < (stSw.lvlArr[l / 2]?.getD 0#32).toNat ∧
        (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧ stSw.vals[l]? = some 2#8) →
      K2AnalyzeMem E kPtr stSw R m4 → wp Γ Q X (cont stF.nkl jlvl) m4) :
    wp Γ Q X (k2aJlvlSwapExpr E kPtr uip cont) mf := by
  have hev := kittenSub_effV_bounds hE
  have hmvF : stF.max_v = E.mv32 := hpresF.max_v.trans hmv
  have hshF := kittenInv_shapes_at hE hinvF hmvF
  have hclF := kittenInv_clauses_at hE hinvF hmvF
  have hkhF : (kittenHdrWords stF).length = 32 := kittenHdrWords_length hshF.hdrTail_len
  have h16_F : (kittenHdrWords stF)[64 / 4]'(by rw [hkhF]; decide) = stF.nkl := rfl
  have hklF_len : stF.kl.length = E.effV := hshF.kl_len
  have hkl0_len : 0 < stF.kl.length := by rw [hklF_len]; omega
  let stKl0 : KittenState := { stF with kl := stF.kl.set 0 uip }
  dsimp only [k2aJlvlSwapExpr]
  dsimp only [K2AnalyzeMem] at hmf
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ pKl0 pKl0_h _ hmKl0
      rw [pKl0_h] at hmKl0
      rw [h16_F]
      refine wp_while_state_pure (ts := [i32, i32, i32])
        (α := BitVec 32 × BitVec 32 × BitVec 32) (fun t => (t.1, t.2.1, t.2.2, ()))
        (fun t => stF.nkl.toNat - t.2.2.toNat)
        (fun t => K2JlvlInv stF ks.lvl t.1 t.2.1 t.2.2) ?_ ?_
      · intro L3 hL3
        exact wp_jump_state
          (proj := fun t : BitVec 32 × BitVec 32 × BitVec 32 => (t.1, t.2.1, t.2.2, ()))
          (0#32, 1#32, 1#32) rfl (hL3 (0#32, 1#32, 1#32) ⟨by decide, hnkl_pos, hlvl_pos,
            fun _ => ⟨rfl, rfl⟩, fun h => by simp at h, fun k h1 h2 => by simp at h2; omega⟩)
      · rintro L3 ⟨jlvl, wi, i⟩ hinvJ ih3
        rw [Blocks.get_here]
        have ⟨hi1, hi_le, hj_lt, hi_eq1, hi_ge2, hall_le⟩ := hinvJ
        dsimp only at hi1 hi_le hj_lt hi_eq1 hi_ge2 hall_le ih3
        sym =>
          fstep
          ftactic =>
            refine ⟨fun hi_t => ?_, fun hi_f => ?_⟩
            · have hi_lt : i.toNat < stF.nkl.toNat := by simpa [Arg.val, BitVec.ult] using hi_t
              obtain ⟨hi_mv, hlv_div, hlv_mv, hi1_add, _, hjl_step⟩ :=
                k2a_lvl_loop_prep hE hinvF hmvF hpresF.lvl hinvJ hi_lt hkl_ntF (uip := uip)
              let il := stF.lvlArr[(stF.kl[i.toNat]?.getD 0#32).toNat / 2]?.getD 0#32
              have hi_kl : i.toNat < (stF.kl.set 0 uip).length := by
                rw [List.length_set, hklF_len]; exact hi_mv
              have hkl_get : (stF.kl.set 0 uip)[i.toNat]'hi_kl =
                  stKl0.kl[i.toNat]?.getD 0#32 := by
                rw [List.getElem?_eq_getElem hi_kl, Option.getD_some]
              have hil_lv :
                  ((stF.kl.set 0 uip)[i.toNat]'hi_kl >>> 1).toNat < stF.lvlArr.length := by
                rw [hshF.lvlArr_len, hkl_get]; exact hlv_mv
              have hil_get :
                  stF.lvlArr[((stF.kl.set 0 uip)[i.toNat]'hi_kl >>> 1).toNat]'hil_lv = il := by
                dsimp only [il]
                rw [← hlv_div, ← hkl_get, List.getElem?_eq_getElem hil_lv, Option.getD_some]
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [hil_get]
                  refine wp_unroll_group fun J3 hJ3 => ?_
                  sym =>
                    fstep
                    ftactic =>
                      refine ⟨fun hgt_t => ?_, fun hgt_f => ?_⟩
                      · have hgt : jlvl.toNat < il.toNat := by
                          simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hgt_t
                        refine hJ3 (il, i, ()) _ ?_
                        rw [Blocks.get_here]
                        sym =>
                          fstep
                          ftactic =>
                            exact ih3 (il, i, i + 1#32)
                              (show stF.nkl.toNat - (i + 1#32).toNat < stF.nkl.toNat - i.toNat by
                                rw [hi1_add]; exact Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
                              (hjl_step.1 hgt)
                      · have hle : il.toNat ≤ jlvl.toNat := by
                          have hc : ¬ jlvl.toNat < il.toNat := by
                            simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hgt_f
                          omega
                        refine hJ3 (jlvl, wi, ()) _ ?_
                        rw [Blocks.get_here]
                        sym =>
                          fstep
                          ftactic =>
                            exact ih3 (jlvl, wi, i + 1#32)
                              (show stF.nkl.toNat - (i + 1#32).toNat < stF.nkl.toNat - i.toNat by
                                rw [hi1_add]; exact Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
                              (hjl_step.2 hle)
            · have hi_eq : i.toNat = stF.nkl.toNat := by
                have hc : ¬ i.toNat < stF.nkl.toNat := by simpa [Arg.val, BitVec.ult] using hi_f
                omega
              rw [hi_eq] at hi_eq1 hi_ge2 hall_le
              let stSw : KittenState := if 2 ≤ stF.nkl.toNat ∧ wi ≠ 1#32 then
                { stKl0 with
                  kl := (stKl0.kl.set 1 (stKl0.kl[wi.toNat]?.getD 0#32)).set wi.toNat
                    (stKl0.kl[1]?.getD 0#32) }
                else stKl0
              obtain ⟨hinvSw, hsyncSw, hpresSwF, htlSwF, hsw_nkl, hsw_nana, hsw_ana, hsw0,
                hsw_mem, hsw_nt⟩ := k2a_swap_kl_preserves hE hinvF hmvF hsyncF hnkl_pos hnkl_le
                  (fun h2 => ⟨(hi_ge2 h2).1, (hi_ge2 h2).2.1⟩)
                  (fun k hk1 hk_lt => let h := hkl_ntF k hk1 hk_lt
                    ⟨h.1, h.2.1, hall_le k hk1 hk_lt, h.2.2.2⟩)
              have hpresSw := kittenAnaPreserved_trans hpresF hpresSwF
              have htlSw := kittenTailEq_trans htlF htlSwF
              refine wp_join0 (fun m4 => K2AnalyzeMem E kPtr stSw R m4) ?_ ?_
              · intro J4 m4 hm4
                rw [Blocks.get_here]
                exact hcont jlvl stSw m4 hj_lt (fun h1 => (hi_eq1 h1).1)
                  (fun h2 => (hi_ge2 h2).2.2.1) hinvSw hsyncSw hpresSw htlSw hsw_nkl hsw_nana
                  hsw_ana hsw0 (by rw [hsw_nkl]; exact hsw_mem) hsw_nt hm4
              · intro J4 hJ4
                sym =>
                  fstep
                  ftactic =>
                    refine ⟨fun h2_t => ?_, fun h2_f => ?_⟩
                    · have hnkl_ge2 : 2 ≤ stF.nkl.toNat := by
                        simpa [Arg.val, BitVec.ule] using h2_t
                      sym =>
                        fstep
                        ftactic =>
                          refine ⟨fun hwi_ne_t => ?_, fun hwi_ne_f => ?_⟩
                          · have hwi_ne1 : wi ≠ 1#32 := by simpa [Arg.val] using hwi_ne_t
                            have h1_kl : 1 < (stF.kl.set 0 uip).length := by
                              rw [List.length_set, hklF_len]; omega
                            have hwi_kl : wi.toNat < (stF.kl.set 0 uip).length := by
                              have h1 := (hi_ge2 hnkl_ge2).2.1
                              have h2 := hclF.nkl_le
                              rw [List.length_set, hklF_len]; omega
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i _ pSw1 pSw1_h _ _ _ pSw2 pSw2_h _ hmSw
                                rw [pSw2_h, pSw1_h] at hmSw
                                have hkl_sw_eq :
                                    ((stF.kl.set 0 uip).set (4 / 4)
                                        ((stF.kl.set 0 uip)[wi.toNat]'hwi_kl)).set wi.toNat
                                        ((stF.kl.set 0 uip)[4 / 4]'h1_kl) = stSw.kl := by
                                  dsimp only [stSw, stKl0]
                                  rw [k1a_ite_t ⟨hnkl_ge2, hwi_ne1⟩]
                                  rw [List.getElem?_eq_getElem hwi_kl,
                                    List.getElem?_eq_getElem h1_kl,
                                    Option.getD_some, Option.getD_some]
                                rw [hkl_sw_eq] at hmSw
                                have hsw_eq : stSw = { stF with kl := stSw.kl } := by
                                  dsimp only [stSw, stKl0]
                                  rw [k1a_ite_t ⟨hnkl_ge2, hwi_ne1⟩]
                                rw [hsw_eq]; exact hmSw
                          · have hwi_eq1 : wi = 1#32 := by simpa [Arg.val] using hwi_ne_f
                            have hsw_eq : stSw = stKl0 := by
                              dsimp only [stSw]; rw [k1a_ite_f (fun h => h.2 hwi_eq1)]
                            exact hJ4 _ (by rw [hsw_eq]; exact hmKl0)
                    · have hnkl_lt2 : ¬ 2 ≤ stF.nkl.toNat := by
                        simpa [Arg.val, BitVec.ule] using h2_f
                      have hsw_eq : stSw = stKl0 := by
                        dsimp only [stSw]; rw [k1a_ite_f (fun h => hnkl_lt2 h.1)]
                      exact hJ4 _ (by rw [hsw_eq]; exact hmKl0)

/-! ## 3. Phase 3 (`nkl >= 2` Learned Clause) & Phase 4 (Backtrack + MTF + Assign) -/

private def k2aNkl2Expr (E : KittenSub) (kPtr : BitVec 64) (uip nkl : BitVec 32) :
    Expr Val Cont [.bool] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 1, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
    fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld_1 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 13, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
    fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld_2 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 14, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
    fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld_3 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool rfl,
      args := (Arg.var ld_1, Arg.var E.mc32, ()) } fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm false, ()))
    (Expr.let_
      { sig := [i32, i32], code := OpCode.add i32,
        args := (Arg.var ld_2, Arg.var nkl, ()) } fun p =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
        args := (Arg.var p.fst, Arg.var ld_3, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm false, ()))
      (Expr.group (sig := [[i32]])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p.fst, Arg.var nkl, ()) } fun p_2 =>
              Expr.jnz (Arg.var p_2.fst)
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var ld_2, Arg.var p.fst, ()) } fun p_3 =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var p_3.fst, ()) } fun p_4 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p_5 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                      Arg.var p_5.fst, ()) } fun p_6 =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var p.fst, ()) } fun p_7 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_7.fst, Arg.imm 4, ()) } fun p_8 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)),
                      Arg.var p_8.fst, ()) } fun p_9 =>
                Expr.load i32 (Arg.var p_9.fst) fun ld =>
                Expr.store (Arg.var (t := i32) ld) (Arg.var p_6.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                  Expr.jump Js.fst (Arg.var p.fst, ())))
                (Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.imm 13, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var ld_2, Arg.var nkl, ()) } fun p_3 =>
                Expr.store (Arg.var (t := i32) p_3.fst) (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var ld_1, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)),
                        Arg.var p.fst, ()) } fun p =>
                  Expr.store (Arg.var (t := i32) ld_2) (Arg.var p.fst)
                    (Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var ld_1, ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)),
                          Arg.var p.fst, ()) } fun p =>
                    Expr.store (Arg.var (t := i32) nkl) (Arg.var p.fst)
                      (Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.imm 1, ()) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var ld_1, Arg.imm 1, ()) } fun p_4 =>
                      Expr.store (Arg.var (t := i32) p_4.fst) (Arg.var p.fst)
                        (Expr.let_
                          { sig := [i32], code := OpCode.sext 32 64,
                            args := (Arg.imm 0, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)),
                              Arg.var p.fst, ()) } fun p =>
                        Expr.load i32 (Arg.var p.fst) fun ld =>
                        Expr.let_
                          { sig := [i32], code := OpCode.sext 32 64,
                            args := (Arg.imm 1, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)),
                              Arg.var p.fst, ()) } fun p =>
                        Expr.load i32 (Arg.var p.fst) fun ld_4 =>
                        Expr.call (as := [i64, i32, i32, i32]) (bs := []) "kitten_watch_clause"
                          (Arg.var kPtr, Arg.var ld_1, Arg.var ld, Arg.var ld_4, ()) fun _ =>
                        Expr.call (as := [i64, i32, i32]) (bs := []) "kitten_assign"
                          (Arg.var kPtr, Arg.var uip, Arg.var ld_1, ()) fun _ =>
                        Expr.ret (Arg.imm true, ())))))))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())))

private theorem k2a_nkl2_learn {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stSw ksBt st5 : KittenState} {uip jlvl : BitVec 32}
    {R : Mem 64 → Prop} {m5 : Mem 64}
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid) (hinv5 : KittenInv E.cap P st5) (hmv5 : st5.max_v = E.mv32)
    (hsync5 : KittenTrailSynced st5) (hst5_eq : K2AnaQSt ksBt st5)
    (hbtPres : KittenBtPreserved stSw ksBt) (hpresSw : KittenAnaPreserved ks stSw)
    (htl_st5 : kittenTailEq E.cap ks st5) (hlvlBt : ksBt.lvl = jlvl)
    (hj_lt : jlvl.toNat < ks.lvl.toNat) (hjlvl_pos : 0 < jlvl.toNat)
    (huip_lt_k : uip.toNat < 2 * ks.nv.toNat)
    (huip_none : ¬ ∃ i < ksBt.trl_end.toNat,
      (ksBt.trl[i]?.getD 0#32).toNat / 2 = uip.toNat / 2)
    (huip_v0 : ksBt.vals[uip.toNat]? = some 0#8) (hte_lt_nv : ksBt.trl_end.toNat < ksBt.nv.toNat)
    (hkl_bt_trl : ∀ l < 2 * ks.nv.toNat, stSw.vals[l]? = some 2#8 →
      (ks.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      ∃ j < ksBt.trl_end.toNat, (ksBt.trl[j]?.getD 0#32).toNat = l ^^^ 1)
    (hdec_ks : ∀ d ∈ kittenTrailDecisions ksBt, ∃ i < ks.trl_end.toNat,
      (ks.trl[i]?.getD 0#32).toNat = d ∧ d ∈ kittenTrailDecisions ks ∧
      (ks.lvlArr[d / 2]?.getD 0#32).toNat ≤ jlvl.toNat)
    (hA2_bt : ∀ i < ks.trl_end.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      i < ksBt.trl_end.toNat ∧ ksBt.trl[i]? = ks.trl[i]? ∧
      ksBt.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? =
        ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?)
    (hsw0 : stSw.kl[0]? = some uip)
    (hsw_nt : ∀ k, 1 ≤ k → k < stSw.nkl.toNat →
      let l := (stSw.kl[k]?.getD 0#32).toNat
      l < 2 * stSw.nv.toNat ∧ 0 < (stSw.lvlArr[l / 2]?.getD 0#32).toNat ∧
      (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧ stSw.vals[l]? = some 2#8)
    (hnkl5_ge2 : 2 ≤ st5.nkl.toNat) (hca5 : st5.acap.toNat = E.acap)
    (hent_kl5 : kittenSemEntails P ((st5.kl.take st5.nkl.toNat).map BitVec.toNat))
    (hm5 : K2AnalyzeMem E kPtr st5 R m5)
    (hQ : ∀ ok ks' m', KittenAnalyzePost E P ks ks' ok →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (k2aNkl2Expr E kPtr uip st5.nkl) m5 := by
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hsh5 := kittenInv_shapes_at hE hinv5 hmv5
  have hcl5 := kittenInv_clauses_at hE hinv5 hmv5
  have hbt_nv : ksBt.nv = ks.nv := hbtPres.nv.trans hpresSw.nv
  have hkh5 : (kittenHdrWords st5).length = 32 := kittenHdrWords_length hsh5.hdrTail_len
  have h1_5 : (kittenHdrWords st5)[4 / 4]'(by rw [hkh5]; decide) = st5.nc := rfl
  have h13_5 : (kittenHdrWords st5)[52 / 4]'(by rw [hkh5]; decide) = st5.alen := rfl
  have h14_5 : (kittenHdrWords st5)[56 / 4]'(by rw [hkh5]; decide) = st5.acap := rfl
  have hret5 : KittenAnalyzePost E P ks st5 false :=
    k2a_ret5_post hinv5 hsync5 htl_st5 hbtPres hpresSw hbt_nv hst5_eq
  dsimp only [k2aNkl2Expr]
  dsimp only [K2AnalyzeMem] at hm5
  sym =>
    fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep
    ftactic =>
      rw [h1_5, h13_5, h14_5]
      sym =>
        fstep
        ftactic =>
          refine ⟨fun hnc_ge => ?_, fun hnc_lt' => ?_⟩
          · exact hQ false st5 m5 hret5 (k2Analyze_to_kittenMem hm5)
          · have hmc32 : E.mc32.toNat = E.maxCl := kittenSub_mc32_toNat hE
            have hnc_lt : st5.nc.toNat < E.maxCl := by
              have hc : ¬ E.mc32.toNat ≤ st5.nc.toNat := by
                simpa [Arg.val, BitVec.ule] using hnc_lt'
              omega
            have hal_le : st5.alen.toNat ≤ E.acap := hcl5.alen_le
            have hnkl_le : st5.nkl.toNat ≤ E.effV := hcl5.nkl_le
            have hadd_al : (st5.alen + st5.nkl).toNat = st5.alen.toNat + st5.nkl.toNat := by
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold Ref.dimacsBound at hac; omega)]
            sym =>
              fstep; fstep
              ftactic =>
                refine ⟨fun hfit_f => ?_, fun hfit_t => ?_⟩
                · exact hQ false st5 m5 hret5 (k2Analyze_to_kittenMem hm5)
                · have hfit : st5.alen.toNat + st5.nkl.toNat ≤ E.acap := by
                    have hc : ¬ st5.acap.toNat < (st5.alen + st5.nkl).toNat := by
                      simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hfit_t
                    rw [hadd_al, hca5] at hc; omega
                  refine wp_while_state1 (fun p : BitVec 32 × List (BitVec 32) => p.1)
                    (fun p => st5.nkl.toNat - p.1.toNat)
                    (fun p m7 => p.1.toNat ≤ st5.nkl.toNat ∧ p.2.length = E.acap ∧
                      (∀ k < st5.alen.toNat, p.2[k]? = st5.arena[k]?) ∧
                      (∀ k < p.1.toNat, p.2[st5.alen.toNat + k]? = st5.kl[k]?) ∧
                      K2AnalyzeMem E kPtr { st5 with arena := p.2 } R m7)
                    (fun L7 hL7 => hL7 (0#32, st5.arena) m5
                      ⟨Nat.zero_le _, hsh5.arena_len, fun _ _ => rfl,
                        fun _ hk => by simp at hk, hm5⟩) ?_
                  rintro L7 ⟨i7, ar7⟩ m7 ⟨hi7_le, har7_len, har7_old, har7_lits, hm7⟩ ih7
                  rw [Blocks.get_here]
                  dsimp only at hi7_le har7_len har7_old har7_lits hm7
                  sym =>
                    fstep
                    ftactic =>
                      refine ⟨fun hi7_t => ?_, fun hi7_f => ?_⟩
                      · have hi7_lt : i7.toNat < st5.nkl.toNat := by
                          simpa [Arg.val, BitVec.ult] using hi7_t
                        have hi7_kl : i7.toNat < st5.kl.length := by rw [hsh5.kl_len]; omega
                        have hoff_i : (st5.alen + i7).toNat = st5.alen.toNat + i7.toNat := by
                          rw [BitVec.toNat_add,
                            Nat.mod_eq_of_lt (by unfold Ref.dimacsBound at hac; omega)]
                        have hoff_ar : (st5.alen + i7).toNat < ar7.length := by
                          rw [hoff_i, har7_len]; omega
                        have hi7_1 : (i7 + 1#32).toNat = i7.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        dsimp only [K2AnalyzeMem] at hm7
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i _ pAr pAr_h _ hm7'
                            have hstep := k2a_arena_copy_step har7_len hsh5.kl_len hi7_lt hnkl_le
                              hfit hi7_1 har7_old har7_lits
                            have hpAr_eq : pAr = ar7.set (st5.alen.toNat + i7.toNat)
                                (st5.kl[i7.toNat]?.getD 0#32) := by
                              rw [pAr_h, hoff_i, List.getElem?_eq_getElem hi7_kl, Option.getD_some]
                            rw [hpAr_eq] at hm7'
                            exact ih7 (i7 + 1#32, ar7.set (st5.alen.toNat + i7.toNat)
                                (st5.kl[i7.toNat]?.getD 0#32)) _
                              (by dsimp only; rw [hi7_1]; omega)
                              ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2, hm7'⟩
                      · have hi7_eq : i7.toNat = st5.nkl.toNat := by
                          have hc : ¬ i7.toNat < st5.nkl.toNat := by
                            simpa [Arg.val, BitVec.ult] using hi7_f
                          omega
                        rw [hi7_eq] at har7_lits
                        have hco_len : st5.nc.toNat < st5.clOff.length := by
                          rw [hsh5.clOff_len]; exact hnc_lt
                        have hcs_len : st5.nc.toNat < st5.clSz.length := by
                          rw [hsh5.clSz_len]; exact hnc_lt
                        have hkl0_len : 0 < st5.kl.length := by rw [hsh5.kl_len]; omega
                        have hkl1_len : 1 < st5.kl.length := by rw [hsh5.kl_len]; omega
                        have hkh7 : (kittenHdrWords { st5 with arena := ar7 }).length = 32 := hkh5
                        dsimp only [K2AnalyzeMem] at hm7
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i _ pH1 pH1_h _ _ _ pCo pCo_h _ _ _ pCs pCs_h _ _
                              _ pH2 pH2_h _ hmM
                            let stM : KittenState :=
                              { st5 with
                                arena := ar7
                                alen := st5.alen + st5.nkl
                                clOff := st5.clOff.set st5.nc.toNat st5.alen
                                clSz := st5.clSz.set st5.nc.toNat st5.nkl
                                nc := st5.nc + 1#32 }
                            rw [pH2_h, pH1_h, pCo_h, pCs_h, k2a_hdr_set_alen, k2a_hdr_set_nc] at hmM
                            have hmM' : (kittenMem E kPtr stM ⋆ R) _ := k2Analyze_to_kittenMem hmM
                            have hkl0_eq : st5.kl[0]'hkl0_len = st5.kl[0]?.getD 0#32 := by
                              rw [List.getElem?_eq_getElem hkl0_len, Option.getD_some]
                            have hkl1_eq : st5.kl[1]'hkl1_len = st5.kl[1]?.getD 0#32 := by
                              rw [List.getElem?_eq_getElem hkl1_len, Option.getD_some]
                            have hsw1_lt : (stSw.kl[1]?.getD 0#32).toNat < 2 * stSw.nv.toNat := by
                              obtain ⟨_, _, _, _, _, _, _, hst5⟩ := hst5_eq
                              have hge2_sw : 2 ≤ stSw.nkl.toNat := by
                                rw [← hbtPres.nkl]; rw [hst5] at hnkl5_ge2; exact hnkl5_ge2
                              exact (hsw_nt 1 (by omega) (by omega)).1
                            obtain ⟨hshM, hmvM, hmcM, hk0_lt, hk1_lt, hshW, hmvW, hstW_eq, hteW⟩ :=
                              k2a_nkl2_watch_prep hE hinv5 hmv5 hst5_eq hbtPres hpresSw hsw0
                                huip_lt_k hsw1_lt hte_lt_nv har7_len
                            have hnv_le5 : st5.nv.toNat ≤ E.effV := hcl5.nv_le
                            change (st5.kl[0]?.getD 0#32).toNat < 2 * st5.nv.toNat at hk0_lt
                            change (st5.kl[1]?.getD 0#32).toNat < 2 * st5.nv.toNat at hk1_lt
                            rw [hkl0_eq, hkl1_eq]
                            refine wp_call_of_spec _ _
                              (hWatch (kPtr, st5.nc, st5.kl[0]?.getD 0#32,
                                  st5.kl[1]?.getD 0#32, ()) _ _ _
                                ⟨E, stM, R, hE, hshM, hmvM, hmcM, hnc_lt,
                                  by omega, by omega, hmM', ?_⟩)
                            intro mW hmW
                            let stW := kittenWatchStep stM st5.nc (st5.kl[0]?.getD 0#32)
                              (st5.kl[1]?.getD 0#32)
                            change stW.trl_end.toNat < stW.nv.toNat at hteW
                            have huip_ev : uip.toNat < 2 * E.effV := by
                              have hnv5 : ks.nv.toNat ≤ E.effV := by
                                obtain ⟨_, _, _, _, _, _, _, hst5⟩ := hst5_eq
                                have := hcl5.nv_le; rw [hst5, hbt_nv] at this; exact this
                              omega
                            refine wp_call_of_spec _ _
                              (hAssign (kPtr, uip, st5.nc, ()) _ _ _
                                ⟨E, stW, R, hE, hshW, hmvW, huip_ev,
                                  by have : stW.nv.toNat ≤ E.effV := hnv_le5; omega, hmW, ?_⟩)
                            intro mFin hmFin
                            exact hQ true (kittenAssignStep stW uip st5.nc) mFin
                              (k2a_nkl2_assign_finish hE hinv5 hmv5 hsync5 hst5_eq hbtPres hpresSw
                                htl_st5 hlvlBt hj_lt hjlvl_pos huip_lt_k huip_none huip_v0 hte_lt_nv
                                hkl_bt_trl hdec_ks hA2_bt hsw0 hsw_nt hnc_lt hnkl5_ge2 hfit
                                har7_len har7_old har7_lits hent_kl5) hmFin

private def k2aPostBtExpr (E : KittenSub) (kPtr : BitVec 64)
    (uip nana nkl jlvl : BitVec 32) : Expr Val Cont [.bool] :=
  Expr.call (as := [i64, i32]) (bs := []) "kitten_backtrack" (Arg.var kPtr, Arg.var jlvl, ())
    fun _ =>
  Expr.group (sig := [[i32]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var p.fst, Arg.var nana, ()) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var p.fst, ()) } fun p_2 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_2.fst, Arg.imm 4, ()) } fun p_3 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)),
                  Arg.var p_3.fst, ()) } fun p_4 =>
            Expr.load i32 (Arg.var p_4.fst) fun ld =>
            Expr.call (as := [i64, i32]) (bs := []) "kitten_move_to_front"
              (Arg.var kPtr, Arg.var ld, ()) fun _ =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
            Expr.jump Js.fst (Arg.var p.fst, ()))
            (Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var nkl, Arg.imm 1, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.call (as := [i64, i32, i32]) (bs := []) "kitten_assign"
                (Arg.var kPtr, Arg.var uip, Arg.imm 0xFFFFFFFF, ()) fun _ =>
              Expr.ret (Arg.imm true, ()))
              (k2aNkl2Expr E kPtr uip nkl)))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem k2a_post_bt {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stF stSw : KittenState} {uip jlvl : BitVec 32}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hBt : Γ.Has "kitten_backtrack" kittenBacktrackSpec)
    (hMtf : Γ.Has "kitten_move_to_front" kittenMoveToFrontSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid) (hmv : ks.max_v = E.mv32)
    (huip_lt_k : uip.toNat < 2 * ks.nv.toNat)
    (huip_lvl_k : ks.lvlArr[uip.toNat / 2]?.getD 0#32 = ks.lvl)
    (hent_uip : kittenSemEntails P
      (uip.toNat :: ((stF.kl.take stF.nkl.toNat).drop 1).map BitVec.toNat))
    (hnkl_pos : 1 ≤ stF.nkl.toNat)
    (hj_lt : jlvl.toNat < ks.lvl.toNat)
    (hj0_of_1 : stF.nkl.toNat = 1 → jlvl = 0#32)
    (hjpos_of_2 : 2 ≤ stF.nkl.toNat → 0 < jlvl.toNat)
    (hinvSw : KittenInv E.cap P stSw) (hsyncSw : KittenTrailSynced stSw)
    (hpresSw : KittenAnaPreserved ks stSw) (htlSw : kittenTailEq E.cap ks stSw)
    (hsw_nkl : stSw.nkl = stF.nkl) (hsw_nana : stSw.nana = stF.nana)
    (_hsw_ana : stSw.ana = stF.ana) (hsw0 : stSw.kl[0]? = some uip)
    (hsw_mem : ∀ x ∈ uip.toNat :: ((stF.kl.take stF.nkl.toNat).drop 1).map BitVec.toNat,
      x ∈ (stSw.kl.take stSw.nkl.toNat).map BitVec.toNat)
    (hsw_nt : ∀ k, 1 ≤ k → k < stSw.nkl.toNat →
      let l := (stSw.kl[k]?.getD 0#32).toNat
      l < 2 * stSw.nv.toNat ∧ 0 < (stSw.lvlArr[l / 2]?.getD 0#32).toNat ∧
      (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧ stSw.vals[l]? = some 2#8)
    (hm4 : K2AnalyzeMem E kPtr stSw R m4)
    (hQ : ∀ ok ks' m', KittenAnalyzePost E P ks ks' ok →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (k2aPostBtExpr E kPtr uip stF.nana stF.nkl jlvl) m4 := by
  have hev := kittenSub_effV_bounds hE
  have hmvSw : stSw.max_v = E.mv32 := hpresSw.max_v.trans hmv
  dsimp only [k2aPostBtExpr]
  refine wp_call_of_spec _ _
    (hBt (kPtr, jlvl, ()) m4 _ _
      ⟨E, P, stSw, R, ⟨hE, hinvSw, hmvSw, Or.inr hsyncSw⟩, k2Analyze_to_kittenMem hm4, ?_⟩)
  rintro ksBt mBt ⟨hinvBt, hsyncBt, hlvlBt, hte_le, hbtPres, htlBt, hbtKept, hB1⟩ hmBt
  have hmvBt : ksBt.max_v = E.mv32 := hbtPres.max_v.trans hmvSw
  have hshBt := kittenInv_shapes_at hE hinvBt hmvBt
  have hclBt := kittenInv_clauses_at hE hinvBt hmvBt
  have htl_bt := kittenTailEq_trans htlSw htlBt
  obtain ⟨huip_none, huip_v0, hte_lt_nv, hkl_bt_trl, hdec_ks, hA2_bt⟩ :=
    k2a_after_bt_facts hinvSw hsyncSw hpresSw huip_lt_k huip_lvl_k hj_lt hinvBt hlvlBt hte_le
      hbtPres hbtKept hB1
  have hna_le : stF.nana.toNat ≤ E.effV := by
    have := hclBt.nana_le; rw [hbtPres.nana, hsw_nana] at this; exact this
  refine wp_while_state1 (fun p : BitVec 32 × KittenState => p.1)
    (fun p => stF.nana.toNat - p.1.toNat)
    (fun p mM => p.1.toNat ≤ stF.nana.toNat ∧ p.2.ShapesOk E ∧ K2AnaQSt ksBt p.2 ∧
      (kittenMem E kPtr p.2 ⋆ R) mM)
    (fun LM hLM => hLM (0#32, ksBt) mBt
      ⟨Nat.zero_le _, hshBt, ⟨_, _, _, _, _, _, _, rfl⟩, hmBt⟩) ?_
  rintro LM ⟨ai, stM⟩ mM ⟨hai_le, hshM, hstM_eq, hmM⟩ ihM
  rw [Blocks.get_here]
  dsimp only at hai_le hshM hstM_eq hmM
  sym =>
    fstep
    ftactic =>
      refine ⟨fun hai_t => ?_, fun hai_f => ?_⟩
      · have hai_lt : ai.toNat < stF.nana.toNat := by simpa [Arg.val, BitVec.ult] using hai_t
        have hai_an : ai.toNat < stM.ana.length := by rw [hshM.ana_len]; omega
        have hai1 : (ai + 1#32).toNat = ai.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hmMA := kittenMem_to_k2Analyze hmM
        dsimp only [K2AnalyzeMem] at hmMA
        sym =>
          fsteps_nogrp
          ftactic =>
            obtain ⟨qf, ql, qs, qst, qp, qn, qsa, hstM⟩ := hstM_eq
            have hmvM : stM.max_v = E.mv32 := by rw [hstM]; exact hmvBt
            have hnvM : stM.nv.toNat ≤ E.effV := by rw [hstM]; exact hclBt.nv_le
            refine wp_call_of_spec _ _
              (hMtf (kPtr, stM.ana[ai.toNat]'hai_an, ()) mM _ _
                ⟨E, stM, R, hE, hshM, hmvM, hnvM, hmM, ?_⟩)
            intro qf' ql' qs' qst' qp' qn' qsa' mM' stM' hshM' hmM'
            sym =>
              fstep
              ftactic =>
                exact ihM (ai + 1#32, stM') mM'
                  (by dsimp only; rw [hai1]; omega)
                  ⟨by rw [hai1]; omega, hshM',
                    ⟨qf', ql', qs', qst', qp', qn', qsa', by dsimp only [stM']; rw [hstM]⟩, hmM'⟩
      · obtain ⟨hinv5, hsync5, htl_st5, hent_kl5, hca5, _⟩ :=
          k2a_ana_mtf_exit_inv hE hinvBt hmvBt hsyncBt htl_bt hbtPres hsw_nkl hsw_mem hent_uip
            hshM hstM_eq
        obtain ⟨qf, ql, qs, qst, qp, qn, qsa, hstM⟩ := hstM_eq
        have hmv5 : stM.max_v = E.mv32 := by rw [hstM]; exact hmvBt
        have hnkl5 : stM.nkl = stF.nkl := by rw [hstM, hbtPres.nkl, hsw_nkl]
        sym =>
          fstep
          ftactic =>
            refine ⟨fun hnkl1_t => ?_, fun hnkl1_f => ?_⟩
            · have hnkl1 : stF.nkl = 1#32 := by simpa [Arg.val] using hnkl1_t
              have hj0 : jlvl = 0#32 := hj0_of_1 (by rw [hnkl1]; rfl)
              have hcl5 := kittenInv_clauses_at hE hinv5 hmv5
              have hbt_nv : ksBt.nv = ks.nv := hbtPres.nv.trans hpresSw.nv
              have huip_ev : uip.toNat < 2 * E.effV := by
                have := hcl5.nv_le; rw [hstM, hbt_nv] at this; omega
              have hte_ev : stM.trl_end.toNat < E.effV := by
                have := hcl5.nv_le; rw [hstM] at this ⊢; dsimp only at this ⊢; omega
              have hent1 : kittenSemEntails P [uip.toNat] := by
                have htake := k2a_kl_take1_eq (st5 := stM) (ksBt := ksBt) (stSw := stSw)
                  ⟨by rw [hstM], by rw [hstM]⟩ hbtPres.kl (hbtPres.nkl.trans hsw_nkl) hnkl1 hsw0
                rwa [htake] at hent_kl5
              refine wp_call_of_spec _ _
                (hAssign (kPtr, uip, 0xFFFFFFFF#32, ()) mM _ _
                  ⟨E, stM, R, hE, hshM, hmv5, huip_ev, hte_ev, hmM, ?_⟩)
              intro mFin hmFin
              exact hQ true (kittenAssignStep stM uip 0xFFFFFFFF#32) mFin
                (k2a_nkl1_finish hE hinv5 hsync5 ⟨qf, ql, qs, qst, qp, qn, qsa, hstM⟩
                  hbtPres hpresSw htl_st5 hlvlBt hj0 hj_lt huip_lt_k huip_none huip_v0 hte_lt_nv
                  hent1 hdec_ks hA2_bt) hmFin
            · have hnkl_ne1 : stF.nkl ≠ 1#32 := by simpa [Arg.val] using hnkl1_f
              have hnkl_ge2 : 2 ≤ stF.nkl.toNat := by
                have : stF.nkl.toNat ≠ 1 := fun h =>
                  hnkl_ne1 (BitVec.eq_of_toNat_eq (by simpa using h))
                omega
              rw [← hnkl5]
              exact k2a_nkl2_learn hWatch hAssign hE hinv5 hmv5 hsync5
                ⟨qf, ql, qs, qst, qp, qn, qsa, hstM⟩ hbtPres hpresSw htl_st5 hlvlBt hj_lt
                (hjpos_of_2 hnkl_ge2) huip_lt_k huip_none huip_v0 hte_lt_nv hkl_bt_trl hdec_ks
                hA2_bt hsw0 hsw_nt (by rw [hnkl5]; exact hnkl_ge2) hca5 hent_kl5
                (kittenMem_to_k2Analyze hmM) hQ

/-! ## 4. Main `Func.wp` Theorem for `kitten_analyze` -/

/-- FrameCalc `Func.wp` proof for `kitten_analyze`. -/
public theorem kitten_analyze_wp (Γ : Env)
    (hAnaCl : Γ.Has "kitten_analyze_clause" kittenAnalyzeClauseSpec)
    (hBt : Γ.Has "kitten_backtrack" kittenBacktrackSpec)
    (hMtf : Γ.Has "kitten_move_to_front" kittenMoveToFrontSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec) :
    ∀ args m Q X, kittenAnalyzeSpec args m Q X →
      Func.wp Γ kitten_analyze_body args m Q X := by
  rintro ⟨kPtr, confl_cid, ⟨⟩⟩ m Q X
    ⟨E, P, ks, R, ⟨hE, hinv, hmv, hsync, hlvl_pos, hlvl_wit, hconfl_lt, hconfl_fals⟩, hm, hQ⟩
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le
  have hmc : ks.max_cl = E.mc32 := hcl.max_cl_eq
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h21 : (kittenHdrWords ks)[84 / 4]'(by rw [hkh]; decide) = E.mv32 := by rw [← hmv]; rfl
  have h23 : (kittenHdrWords ks)[92 / 4]'(by rw [hkh]; decide) = E.mc32 := by rw [← hmc]; rfl
  have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
    rw [hsh.trl_len]; have := hinv.assign.trl_end_le; omega
  have hvdec : ∃ v < ks.nv.toNat, ks.lvlArr[v]?.getD 0#32 = ks.lvl := by
    obtain ⟨i0, hi0, hl0⟩ := hlvl_wit
    have hlt := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hi0 htrl_len)
    exact ⟨(ks.trl[i0]?.getD 0#32).toNat / 2, by omega, hl0⟩
  have hptr_lv : kPtr + BitVec.ofNat 64 32 * 4 = kPtr + BitVec.ofNat 64 (4 * E.oLvl) := rfl
  have hptr_rs := k1_ptr_rsn kPtr hE
  have hptr_tr := k1_ptr_trl kPtr hE
  have hptr_fl := k1_ptr_flags kPtr hE
  have hptr_an := k1_ptr_ana kPtr hE
  have hptr_kl := k1_ptr_kl kPtr hE
  have hptr_co := k2a_ptr_cloff kPtr hE
  have hptr_cs := k1_ptr_clsz_step kPtr hE
  have hptr_ar := k1_ptr_arena_step kPtr hE
  unfold Func.wp kitten_analyze_body
  have hmA := kittenMem_to_k2Analyze hm
  clear hm
  dsimp only [K2AnalyzeMem] at hmA
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i
        _ p16 p16_h _ _
        _ p17 p17_h _ _
        _ p20 p20_h _ hm0
      rw [p20_h, p17_h, p16_h, k2a_hdr_set_init] at hm0
      dsimp only
      rw [h21, h23, hptr_lv, hptr_rs, hptr_tr, hptr_fl, hptr_an, hptr_kl, hptr_co, hptr_cs,
        hptr_ar]
      let ks0 : KittenState := { ks with nkl := 1#32, nana := 0#32, openCnt := 0#32 }
      obtain ⟨hinv0, hpres0, htl0⟩ := k2a_init_anaInv hE hinv hmv hsync hlvl_pos hvdec
      have hm0' : (kittenMem E kPtr ks0 ⋆ R) _ := k2Analyze_to_kittenMem hm0
      refine wp_call_of_spec _ _
        (hAnaCl (kPtr, confl_cid, 0xFFFFFFFF#32, ()) _ _ _
          ⟨E, P, ks0, ks.trl_end.toNat, R,
            ⟨hE, hinv0, hconfl_lt, hvdec,
              k2a_init_clause_res hinv hsync hconfl_lt hconfl_fals, fun h => absurd rfl h⟩,
            hm0', ?_⟩)
      rintro ks1 m1 ⟨hinv1, hpres1, htl1, hent1, _⟩ hm1
      have hpres_k1 := kittenAnaPreserved_trans hpres0 hpres1
      have htl_k1 := kittenTailEq_trans htl0 htl1
      have hm1A := kittenMem_to_k2Analyze hm1
      clear hm1 hm0 hm0' hmA
      have hkh1 : (kittenHdrWords ks1).length = 32 :=
        kittenHdrWords_length hinv1.shapes.hdrTail_len
      have h2_1 : (kittenHdrWords ks1)[8 / 4]'(by rw [hkh1]; decide) = ks1.lvl := rfl
      have h4_1 : (kittenHdrWords ks1)[16 / 4]'(by rw [hkh1]; decide) = ks1.trl_end := rfl
      dsimp only [K2AnalyzeMem] at hm1A
      sym =>
        fsteps_nogrp
        ftactic =>
          rw [h2_1, h4_1]
          refine wp_while_break_state
            (brkTs := [i32, i32]) (lpTs := [i32]) (β := BitVec 32 × BitVec 32 × KittenState)
            (fun b => (b.1, b.2.1, ()))
            (fun b mb => K2AnaBrkPost E P ks b.2.1 b.2.2 ∧ K2AnalyzeMem E kPtr b.2.2 R mb)
            (α := BitVec 32 × KittenState) (fun p => (p.1, ())) (fun p => p.1.toNat)
            (fun p ml => KittenAnaInv E P p.2 p.1.toNat ∧ KittenAnaPreserved ks p.2 ∧
              kittenTailEq E.cap ks p.2 ∧ kittenSemEntails P (kittenResolventLits p.2 p.1.toNat) ∧
              K2AnalyzeMem E kPtr p.2 R ml) ?_ ?_ ?_
          · rintro B ⟨_, uip, stB⟩ mB ⟨hBrk, hmB⟩
            rw [Blocks.get_here]
            dsimp only at hBrk hmB
            clear hm1A hptr_lv hptr_rs hptr_tr hptr_fl hptr_an hptr_kl hptr_co hptr_cs hptr_ar
              h21 h23 hkh h2_1 h4_1 hkh1 hconfl_fals hconfl_lt hlvl_wit hvdec htrl_len hinv1
              hpres1 htl1 hent1 hinv0 hpres0 htl0 hAnaCl
            have hnvB : stB.nv = ks.nv := hBrk.pres.nv
            have hna_mv : stB.nana.toNat ≤ E.effV := by
              have := hBrk.nana_le; rw [hnvB] at this; omega
            have hnk_mv : stB.nkl.toNat ≤ E.effV := by
              have := hBrk.nkl_le; rw [hnvB] at this; omega
            have hkhB : (kittenHdrWords stB).length = 32 :=
              kittenHdrWords_length hBrk.sh.hdrTail_len
            have h17_B : (kittenHdrWords stB)[68 / 4]'(by rw [hkhB]; decide) = stB.nana := rfl
            dsimp only [K2AnalyzeMem] at hmB
            sym =>
              fstep; fstep; fstep; fstep
              ftactic =>
                rw [h17_B]
                refine wp_while_state1 (fun p : BitVec 32 × List (BitVec 32) => p.1)
                  (fun p => stB.nana.toNat - p.1.toNat)
                  (fun p mf => p.1.toNat ≤ stB.nana.toNat ∧ p.2.length = E.effV ∧
                    (∀ v < stB.nv.toNat,
                      (∃ j < p.1.toNat, (stB.ana[j]?.getD 0#32).toNat = v) →
                      (p.2[v]?.getD 0#32 &&& 2#32) = 0#32) ∧
                    (∀ v < stB.nv.toNat, (stB.flags[v]?.getD 0#32 &&& 2#32) = 0#32 →
                      (p.2[v]?.getD 0#32 &&& 2#32) = 0#32) ∧
                    (∀ v, stB.nv.toNat ≤ v → v < E.effV → p.2[v]? = stB.flags[v]?) ∧
                    K2AnalyzeMem E kPtr { stB with flags := p.2 } R mf)
                  (fun Lf hLf => hLf (0#32, stB.flags) mB ⟨Nat.zero_le _, hBrk.sh.flags_len,
                    fun _ _ ⟨_, hj, _⟩ => by simp at hj, fun _ _ h => h, fun _ _ _ => rfl, hmB⟩) ?_
                rintro Lf ⟨ai, fls⟩ mf ⟨hai_le, hfls_len, hcl_done, hcl_orig, htl_fl, hmf⟩ ihf
                rw [Blocks.get_here]
                dsimp only at hai_le hfls_len hcl_done hcl_orig htl_fl hmf
                sym =>
                  fstep
                  ftactic =>
                    refine ⟨fun hai_t => ?_, fun hai_f => ?_⟩
                    · have hai_lt : ai.toNat < stB.nana.toNat := by
                        simpa [Arg.val, BitVec.ult] using hai_t
                      have hai_an : ai.toNat < stB.ana.length := by rw [hBrk.sh.ana_len]; omega
                      have hav_lt : (stB.ana[ai.toNat]?.getD 0#32).toNat < stB.nv.toNat :=
                        hBrk.ana_lt ai.toNat hai_lt
                      have hav_fl : (stB.ana[ai.toNat]'hai_an).toNat < fls.length := by
                        rw [hfls_len]
                        rw [List.getElem?_eq_getElem hai_an, Option.getD_some] at hav_lt
                        rw [hnvB] at hav_lt; omega
                      have hai1 : (ai + 1#32).toNat = ai.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      dsimp only [K2AnalyzeMem] at hmf
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i _ pFl pFl_h _ hmf'
                          have hcf := k2a_clear_flags_step_inv hfls_len (hnvB ▸ hnv) hai_lt hav_lt
                            hai1 hcl_done hcl_orig htl_fl
                          have hpFl_eq : pFl = fls.set (stB.ana[ai.toNat]?.getD 0#32).toNat
                              (fls[(stB.ana[ai.toNat]?.getD 0#32).toNat]?.getD 0#32 &&& ~~~2#32) :=
                            by
                              rw [pFl_h, List.getElem?_eq_getElem hai_an, Option.getD_some,
                                List.getElem?_eq_getElem hav_fl, Option.getD_some]
                          rw [hpFl_eq] at hmf'
                          exact ihf (ai + 1#32, fls.set (stB.ana[ai.toNat]?.getD 0#32).toNat
                              (fls[(stB.ana[ai.toNat]?.getD 0#32).toNat]?.getD 0#32 &&& ~~~2#32)) _
                            (by dsimp only; rw [hai1]; omega)
                            ⟨hcf.1, hcf.2.1, hcf.2.2.1, hcf.2.2.2.1, hcf.2.2.2.2, hmf'⟩
                    · have hai_eq : ai.toNat = stB.nana.toNat := by
                        have hc : ¬ ai.toNat < stB.nana.toNat := by
                          simpa [Arg.val, BitVec.ult] using hai_f
                        omega
                      obtain ⟨hinvF, hsyncF, hpresF, htlF⟩ := k2a_clear_flags_exit hE hinv hmv hsync
                        hBrk hfls_len hna_mv hnk_mv (by rw [← hai_eq]; exact hcl_done)
                        hcl_orig htl_fl
                      let stF : KittenState := { stB with flags := fls }
                      sym =>
                        fstep
                        ftactic =>
                          refine ⟨fun _ => ?_, fun huip_ne' => ?_⟩
                          · exact hQ false stF mf ⟨hinvF, hsyncF, hpresF.nv, htlF, hpresF.nassump,
                              hpresF.assump, hpresF.incons, hpresF.status, hpresF.neq,
                              fun h => by cases h⟩ (k2Analyze_to_kittenMem hmf)
                          · have huip_ne : uip ≠ 0xFFFFFFFF#32 := by
                              intro h; simp [Arg.val, h] at huip_ne'
                            obtain ⟨huip_lt, huip_lvl, hkl_ntB, hent_uip⟩ := hBrk.uip_ok huip_ne
                            have huip_lt_k : uip.toNat < 2 * ks.nv.toNat := by
                              rw [← hnvB]; exact huip_lt
                            have huip_lvl_k : ks.lvlArr[uip.toNat / 2]?.getD 0#32 = ks.lvl := by
                              rw [← hBrk.pres.lvlArr, ← hBrk.pres.lvl]; exact huip_lvl
                            refine k2a_jlvl_swap
                              (cont := fun nkl jlvl =>
                                k2aPostBtExpr E kPtr uip stF.nana nkl jlvl)
                              hE hmv hlvl_pos hinvF hsyncF hpresF htlF hBrk.nkl_pos hBrk.nkl_le
                              hkl_ntB hmf ?_
                            intro jlvl stSw m4 hj_lt hj0_1 hjpos_2 hinvSw hsyncSw hpresSw htlSw
                              hsw_nkl hsw_nana hsw_ana hsw0 hsw_mem hsw_nt hm4
                            exact k2a_post_bt hBt hMtf hWatch hAssign hE hmv huip_lt_k huip_lvl_k
                              hent_uip hBrk.nkl_pos hj_lt hj0_1 hjpos_2 hinvSw hsyncSw hpresSw
                              htlSw hsw_nkl hsw_nana hsw_ana hsw0 hsw_mem hsw_nt hm4 hQ
          · rintro B L' ⟨idx_bv, st⟩ mL hB hL ⟨hinvL, hpresL, htlL, hentL, hmL⟩
            rw [Blocks.get_here]
            exact k2a_uip_loop_step hAnaCl hE hpres_k1.lvl hinvL hpresL htlL hentL hmL hB hL
          · intro B L' _hB hL
            exact wp_jump_state (proj := fun p : BitVec 32 × KittenState => (p.1, ()))
              (ks1.trl_end, ks1) rfl (hL (ks1.trl_end, ks1) m1
                ⟨by rw [hpres_k1.trl_end]; exact hinv1, hpres_k1, htl_k1,
                 by rw [hpres_k1.trl_end]; exact hent1, hm1A⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
