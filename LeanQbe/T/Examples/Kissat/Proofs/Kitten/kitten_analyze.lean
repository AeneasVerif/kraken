/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_analyze_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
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
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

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
open LeanQbe.T LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Phase 1: UIP Resolution Loop Step -/

private c0_subexpr! k2aUipStepSub from kitten_analyze_body at [to_group, entry, body 0]
private c0_subexpr! k2aJlvlRoot from kitten_analyze_body at
  [to_group, body 0, to_group, body 0, to_jnz 2, jnzF]
private c0_subexpr_slice! k2aJlvlSwapSub from k2aJlvlRoot at []
  cut [cont at [to_group, body 0, to_jnz, jnzF]]
private c0_subexpr! k2aPostSwapSub from k2aJlvlRoot at [to_group, body 0, to_jnz, jnzF]
private c0_subexpr! k2aPostMtfLearnSub from k2aPostSwapSub at [body 0, to_jnz, jnzF]
private c0_subexpr! k2aLearnTailSub from k2aPostMtfLearnSub at
  [to_jnz 2, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0]
private c0_subexpr! k2aUnitOrWatchSub from k2aLearnTailSub at
  [letSkip 6, storeSkip, letSkip 4, storeSkip, callSkip 2]

private noncomputable abbrev k2aUipStepExpr (E : KittenSub) (kPtr : BitVec 64)
    (clvl idx_bv : BitVec 32) (B : Cont [i32, i32]) (L' : Cont [i32]) :
    Expr Val Cont [.bool] :=
  k2aUipStepSub kPtr (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
    (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) clvl
    (B, ()) (L', ()) idx_bv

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

private noncomputable abbrev k2aJlvlSwapExpr (E : KittenSub) (kPtr : BitVec 64) (uip : BitVec 32)
    (cont : BitVec 32 → BitVec 32 → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  k2aJlvlSwapSub kPtr (kPtr + BitVec.ofNat 64 (4 * E.oLvl))
    (kPtr + BitVec.ofNat 64 (4 * E.oKl)) uip cont

private theorem k2a_jlvl_swap {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stF : KittenState} {uip : BitVec 32} {R : Mem 64 → Prop} {mf : Mem 64}
    {cont : BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hE : E.Valid) (hmv : ks.max_v = E.mv32) (hlvl_pos : 0 < ks.lvl.toNat)
    (hinvF : KittenInv E.cap P stF) (hsyncF : KittenTrailSynced stF)
    (hpresF : KittenAnaPreserved ks stF) (htlF : kittenTailEq E.cap ks stF)
    (hnkl_pos : 1 ≤ stF.nkl.toNat) (_hnkl_le : stF.nkl.toNat ≤ stF.nv.toNat)
    (hkl_ntF : ∀ k, 1 ≤ k → k < stF.nkl.toNat →
      let l := (stF.kl[k]?.getD 0#32).toNat
      l < 2 * stF.nv.toNat ∧ (stF.lvlArr[l / 2]?.getD 0#32).toNat < stF.lvl.toNat ∧
      stF.vals[l]? = some 2#8)
    (hmf : K2AnalyzeMem E kPtr stF R mf)
    (hcont : ∀ (jlvl : BitVec 32) (stSw : KittenState) (m4 : Mem 64),
      jlvl.toNat < ks.lvl.toNat →
      (stF.nkl.toNat = 1 → jlvl = 0#32) →
      KittenInv E.cap P stSw → KittenTrailSynced stSw → KittenAnaPreserved ks stSw →
      kittenTailEq E.cap ks stSw → stSw.nkl = stF.nkl → stSw.nana = stF.nana →
      stSw.ana = stF.ana → stSw.alen = stF.alen → stSw.hdrTail = stF.hdrTail →
      stSw.arena = stF.arena → stSw.kl[0]? = some uip →
      (∀ x ∈ uip.toNat :: ((stF.kl.take stF.nkl.toNat).drop 1).map BitVec.toNat,
        x ∈ (stSw.kl.take stSw.nkl.toNat).map BitVec.toNat) →
      (∀ k, 1 ≤ k → k < stSw.nkl.toNat →
        let l := (stSw.kl[k]?.getD 0#32).toNat
        l < 2 * stSw.nv.toNat ∧ (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
        stSw.vals[l]? = some 2#8) →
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
      let JlInv : (BitVec 32 × BitVec 32 × List (BitVec 32)) → Mem 64 → Prop := fun t m =>
        1 ≤ t.2.1.toNat ∧ t.2.1.toNat ≤ stF.nkl.toNat ∧ t.1.toNat < ks.lvl.toNat ∧
        (t.2.1.toNat = 1 → t.1 = 0#32) ∧
        t.2.2.length = E.effV ∧ t.2.2[0]? = some uip ∧
        (∀ k, 1 ≤ k → k < stF.nkl.toNat →
          ∃ k', 1 ≤ k' ∧ k' < stF.nkl.toNat ∧ t.2.2[k]? = stF.kl[k']?) ∧
        (∀ k, 1 ≤ k → k < stF.nkl.toNat →
          ∃ k', 1 ≤ k' ∧ k' < stF.nkl.toNat ∧ stF.kl[k]? = t.2.2[k']?) ∧
        (∀ k, 1 ≤ k → k < t.2.1.toNat →
          (stF.lvlArr[(t.2.2[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ t.1.toNat) ∧
        K2AnalyzeMem E kPtr { stF with kl := t.2.2 } R m
      refine wp_while_state (ts := [i32, i32])
        (α := BitVec 32 × BitVec 32 × List (BitVec 32)) (fun t => (t.1, t.2.1, ()))
        (fun t => stF.nkl.toNat - t.2.1.toNat) JlInv ?_ ?_
      · intro L3 hL3
        exact wp_jump_state
          (proj := fun t : BitVec 32 × BitVec 32 × List (BitVec 32) => (t.1, t.2.1, ()))
          (0#32, 1#32, stKl0.kl) rfl (hL3 (0#32, 1#32, stKl0.kl) _
            ⟨by show 1 ≤ (1#32 : BitVec 32).toNat; decide, hnkl_pos, hlvl_pos, fun _ => rfl,
             by simp [stKl0, hklF_len], List.getElem?_set_self hkl0_len,
             fun k hk1 hk_lt => ⟨k, hk1, hk_lt, List.getElem?_set_ne (by omega)⟩,
             fun k hk1 hk_lt => ⟨k, hk1, hk_lt, (List.getElem?_set_ne (by omega)).symm⟩,
             fun _ h1 h2 => by simp at h2; omega, hmKl0⟩)
      · rintro L3 ⟨jlvl, i, klc⟩ m_i
          ⟨hi1, hi_le, hj_lt, hi1_eq0, hklc_len, hklc0, hfwd, hbwd, hall_le, hm_i⟩ ih3
        rw [Blocks.get_here]
        dsimp only [JlInv, K2AnalyzeMem] at hi1 hi_le hj_lt hi1_eq0 hklc_len hklc0
        dsimp only [JlInv, K2AnalyzeMem] at hfwd hbwd hall_le hm_i ih3 ⊢
        sym =>
          fstep
          ftactic =>
            refine ⟨fun hi_t => ?_, fun hi_f => ?_⟩
            · have hi_lt : i.toNat < stF.nkl.toNat := by simpa [Arg.val, BitVec.ult] using hi_t
              have hi_mv : i.toNat < E.effV := by have := hclF.nkl_le; omega
              have hi_kl : i.toNat < klc.length := by rw [hklc_len]; exact hi_mv
              obtain ⟨k', hk'1, hk'lt, hk'eq⟩ := hfwd i.toNat hi1 hi_lt
              have hnt := hkl_ntF k' hk'1 hk'lt; dsimp only at hnt
              have hl_eq : klc[i.toNat]'hi_kl = stF.kl[k']?.getD 0#32 := by
                rw [← Option.some_inj, ← List.getElem?_eq_getElem hi_kl, hk'eq,
                  List.getElem?_eq_getElem (by rw [hklF_len]; have := hclF.nkl_le; omega)]
                simp
              have hl_div : ((klc[i.toNat]'hi_kl) >>> 1).toNat = (klc[i.toNat]'hi_kl).toNat / 2 :=
                by rw [hl_eq]; exact (k1_bv32_div2_lt hnt.1).1
              have hlv_lt : ((klc[i.toNat]'hi_kl) >>> 1).toNat < stF.lvlArr.length := by
                rw [hshF.lvlArr_len, hl_div, hl_eq]; have := hclF.nv_le; omega
              have hi1_add : (i + 1#32).toNat = i.toNat + 1 := by
                have := hclF.nkl_le; bv_omega
              let il := stF.lvlArr[((klc[i.toNat]'hi_kl) >>> 1).toNat]'hlv_lt
              have hil_lt : il.toNat < ks.lvl.toNat := by
                dsimp only [il]
                have h1 : ((klc[i.toNat]'hi_kl) >>> 1).toNat =
                    (stF.kl[k']?.getD 0#32).toNat / 2 := by rw [hl_div, hl_eq]
                have h2 := hnt.2.1; rw [hpresF.lvl] at h2
                rw [List.getElem?_eq_getElem (by rw [hshF.lvlArr_len]; have := hclF.nv_le; omega),
                  Option.getD_some] at h2
                simpa only [h1] using h2
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_unroll_group fun J3 hJ3 => ?_
                  have hstep : ∀ (jl' : BitVec 32) (klc' : List (BitVec 32)) (m' : Mem 64),
                      JlInv (jl', i + 1#32, klc') m' → J3 (jl', ()) m' := fun jl' klc' m' hinv' =>
                    hJ3 (jl', ()) m' (by
                      rw [Blocks.get_here]
                      sym =>
                        fstep
                        ftactic =>
                          exact ih3 (jl', i + 1#32, klc') m'
                            (show stF.nkl.toNat - (i + 1#32).toNat < stF.nkl.toNat - i.toNat by
                              rw [hi1_add]; omega) hinv')
                  sym =>
                    fstep
                    ftactic =>
                      refine ⟨fun hgt_t => ?_, fun hgt_f => ?_⟩
                      · have hgt : jlvl.toNat < il.toNat := by
                          have h : jlvl.toNat <
                              (stF.lvlArr[(klc[i.toNat]'hi_kl >>> 1).toNat]'hlv_lt).toNat := by
                            simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hgt_t
                          exact h
                        refine wp_unroll_group fun Jsw hJsw => ?_
                        have hsw_done : ∀ (klc' : List (BitVec 32)) (m' : Mem 64),
                            JlInv (il, i + 1#32, klc') m' → Jsw () m' := fun klc' m' hinv' =>
                          hJsw () m' (by rw [Blocks.get_here]; exact hstep il klc' m' hinv')
                        sym =>
                          fstep
                          ftactic =>
                            refine ⟨fun hi_gt1 => ?_, fun hi_le1 => ?_⟩
                            · have hi_gt : 1 < i.toNat := by
                                simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hi_gt1
                              have h1_kl : 1 < klc.length := by rw [hklc_len]; omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i _ pKl1 pKl1_h _ _ _ pKl2 pKl2_h _ hmSw
                                  rw [pKl2_h, pKl1_h] at hmSw
                                  let klc' :=
                                    (klc.set i.toNat (klc[1]'h1_kl)).set 1 (klc[i.toNat]'hi_kl)
                                  have hklc'_eq : (klc.set i.toNat (klc[4 / 4]'h1_kl)).set (4 / 4)
                                      (klc[i.toNat]'hi_kl) = klc' := rfl
                                  rw [hklc'_eq] at hmSw
                                  refine ih3 (il, i + 1#32, klc') _
                                    (show stF.nkl.toNat - (i + 1#32).toNat <
                                        stF.nkl.toNat - i.toNat by rw [hi1_add]; omega)
                                    ⟨by rw [hi1_add]; omega, by rw [hi1_add]; omega, hil_lt,
                                     fun h => by rw [hi1_add] at h; omega,
                                     by simp [klc', hklc_len],
                                     by simp [klc', List.getElem?_set_ne (by omega : 1 ≠ 0),
                                          List.getElem?_set_ne (by omega : i.toNat ≠ 0), hklc0],
                                     ?_, ?_, ?_, hmSw⟩
                                  · intro k hk1 hk_lt
                                    by_cases hk_1 : k = 1
                                    · subst hk_1
                                      refine ⟨k', hk'1, hk'lt, ?_⟩
                                      rw [List.getElem?_set_self
                                          (by rw [List.length_set]; exact h1_kl),
                                        ← List.getElem?_eq_getElem hi_kl, hk'eq]
                                    · by_cases hk_i : k = i.toNat
                                      · subst hk_i
                                        obtain ⟨k1, hk1_1, hk1_lt, hk1_eq⟩ :=
                                          hfwd 1 (by omega) (by omega)
                                        refine ⟨k1, hk1_1, hk1_lt, ?_⟩
                                        rw [List.getElem?_set_ne (by omega),
                                          List.getElem?_set_self hi_kl,
                                          ← List.getElem?_eq_getElem h1_kl, hk1_eq]
                                      · obtain ⟨kk, hkk1, hkk_lt, hkk_eq⟩ := hfwd k hk1 hk_lt
                                        refine ⟨kk, hkk1, hkk_lt, ?_⟩
                                        rw [List.getElem?_set_ne (Ne.symm hk_1),
                                          List.getElem?_set_ne (Ne.symm hk_i), hkk_eq]
                                  · intro k hk1 hk_lt
                                    obtain ⟨j, hj1, hj_lt, hjeq⟩ := hbwd k hk1 hk_lt
                                    by_cases hj_1 : j = 1
                                    · subst hj_1
                                      refine ⟨i.toNat, hi1, hi_lt, ?_⟩
                                      rw [List.getElem?_set_ne (by omega),
                                        List.getElem?_set_self hi_kl,
                                        ← List.getElem?_eq_getElem h1_kl, ← hjeq]
                                    · by_cases hj_i : j = i.toNat
                                      · subst hj_i
                                        refine ⟨1, by omega, by omega, ?_⟩
                                        rw [List.getElem?_set_self
                                            (by rw [List.length_set]; exact h1_kl),
                                          ← List.getElem?_eq_getElem hi_kl, ← hjeq]
                                      · refine ⟨j, hj1, hj_lt, ?_⟩
                                        rw [List.getElem?_set_ne (Ne.symm hj_1),
                                          List.getElem?_set_ne (Ne.symm hj_i), ← hjeq]
                                  · intro k hk1 hk_lt
                                    dsimp only at hk_lt ⊢
                                    rw [hi1_add] at hk_lt
                                    by_cases hk_1 : k = 1
                                    · subst hk_1
                                      rw [List.getElem?_set_self
                                          (by rw [List.length_set]; exact h1_kl),
                                        Option.getD_some]
                                      dsimp only [il]
                                      rw [← hl_div, List.getElem?_eq_getElem hlv_lt,
                                        Option.getD_some]
                                      exact Nat.le_refl _
                                    · by_cases hk_i : k = i.toNat
                                      · subst hk_i
                                        rw [List.getElem?_set_ne (by omega),
                                          List.getElem?_set_self hi_kl, Option.getD_some]
                                        have h1le := hall_le 1 (by omega) hi_gt
                                        rw [List.getElem?_eq_getElem h1_kl,
                                          Option.getD_some] at h1le
                                        omega
                                      · rw [List.getElem?_set_ne (Ne.symm hk_1),
                                          List.getElem?_set_ne (Ne.symm hk_i)]
                                        have hkle := hall_le k hk1 (by omega)
                                        omega
                            · have hi_eq1 : i.toNat = 1 := by
                                have hc : ¬ 1 < i.toNat := by
                                  simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hi_le1
                                omega
                              exact hsw_done klc m_i
                                ⟨by rw [hi1_add]; omega, by rw [hi1_add]; omega, hil_lt,
                                 fun h => by rw [hi1_add] at h; omega,
                                 hklc_len, hklc0, hfwd, hbwd,
                                 fun k hk1 hk_lt => by
                                   rw [hi1_add] at hk_lt
                                   have hke : k = i.toNat := by omega
                                   subst hke
                                   rw [List.getElem?_eq_getElem hi_kl, Option.getD_some]
                                   dsimp only [il]
                                   rw [← hl_div, List.getElem?_eq_getElem hlv_lt, Option.getD_some]
                                   exact Nat.le_refl _,
                                 hm_i⟩
                      · have hle : il.toNat ≤ jlvl.toNat := by
                          have hc : ¬ jlvl.toNat <
                              (stF.lvlArr[(klc[i.toNat]'hi_kl >>> 1).toNat]'hlv_lt).toNat := by
                            simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hgt_f
                          dsimp only [il]; omega
                        exact hstep jlvl klc m_i
                          ⟨by rw [hi1_add]; omega, by rw [hi1_add]; omega, hj_lt,
                           fun h => by rw [hi1_add] at h; omega,
                           hklc_len, hklc0, hfwd, hbwd,
                           fun k hk1 hk_lt => by
                             rw [hi1_add] at hk_lt
                             by_cases hki : k = i.toNat
                             · subst hki
                               rw [List.getElem?_eq_getElem hi_kl, Option.getD_some]
                               dsimp only [il] at hle
                               rw [← hl_div, List.getElem?_eq_getElem hlv_lt, Option.getD_some]
                               exact hle
                             · exact hall_le k hk1 (by omega),
                           hm_i⟩
            · have hi_eq : i.toNat = stF.nkl.toNat := by
                have hc : ¬ i.toNat < stF.nkl.toNat := by simpa [Arg.val, BitVec.ult] using hi_f
                omega
              let stSw : KittenState := { stF with kl := klc }
              have hshSw : stSw.ShapesOk E := { hshF with kl_len := hklc_len }
              have hpresSwF : KittenAnaPreserved stF stSw := kittenAnaPreserved_frame _
              have htlSwF : kittenTailEq E.cap stF stSw :=
                ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
              have ⟨hinvSw, hsyncSw⟩ := k1a_inv_of_ana_clean hE hinvF hmvF hsyncF hshSw hpresSwF
                hclF.alen_le hclF.nkl_le hclF.nana_le hclF.flags_clean hclF.nunits_le hclF.units_ok
                hclF.fail_cid_ok
              have hmem_of_idx : ∀ k < stF.nkl.toNat,
                  (klc[k]?.getD 0#32).toNat ∈ (klc.take stF.nkl.toNat).map BitVec.toNat := by
                intro k hk
                have hk_len : k < klc.length := by rw [hklc_len]; have := hclF.nkl_le; omega
                rw [List.mem_map]
                refine ⟨klc[k]'hk_len, List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩,
                  by simp [List.getElem?_eq_getElem hk_len]⟩
              exact hcont jlvl stSw m_i hj_lt (fun h1 => hi1_eq0 (by omega))
                hinvSw hsyncSw (kittenAnaPreserved_trans hpresF hpresSwF)
                (kittenTailEq_trans htlF htlSwF) rfl rfl rfl rfl rfl rfl hklc0
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx_tl
                  · have h0 := hmem_of_idx 0 (by omega); rwa [hklc0, Option.getD_some] at h0
                  · rw [List.mem_map] at hx_tl; obtain ⟨b, hb, rfl⟩ := hx_tl
                    rw [List.mem_iff_getElem] at hb; obtain ⟨k, hk, rfl⟩ := hb
                    have hk1 : k + 1 < stF.nkl.toNat := by
                      simp [List.length_take, hklF_len] at hk; omega
                    have hb_eq : (((stF.kl.take stF.nkl.toNat).drop 1)[k]'hk) =
                        stF.kl[k + 1]?.getD 0#32 := by
                      simp only [List.getElem_drop, List.getElem_take]
                      rw [List.getElem?_eq_getElem (by rw [hklF_len]; have := hclF.nkl_le; omega),
                        Option.getD_some]; congr 1; omega
                    rw [hb_eq]
                    obtain ⟨j, _, hj_lt, hjeq⟩ := hbwd (k + 1) (by omega) hk1
                    rw [hjeq]; exact hmem_of_idx j hj_lt)
                (fun k hk1 hk_lt => by
                  obtain ⟨k', hk'1, hk'lt, hk'eq⟩ := hfwd k hk1 hk_lt
                  have h := hkl_ntF k' hk'1 hk'lt
                  dsimp only [stSw] at *
                  refine ⟨?_, ?_, ?_⟩
                  · rw [hk'eq]; exact h.1
                  · rw [← hi_eq] at hk_lt; exact hall_le k hk1 hk_lt
                  · rw [hk'eq]; exact h.2.2)
                hm_i

/-! ## 3. Phase 3 (`nkl == 1` vs `nkl >= 2` Watch & Assign) -/

private theorem k2a_hdr28_eq (ks : KittenState) (h : ks.hdrTail.length = 7) :
    (kittenHdrWords ks)[112 / 4]'(by rw [kittenHdrWords_length h]; decide) =
      ks.hdrTail[3]?.getD 0#32 := by
  unfold kittenHdrWords
  rw [List.getElem_append_right (by simp), List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp

private theorem k2a_hdr29_eq (ks : KittenState) (h : ks.hdrTail.length = 7) :
    (kittenHdrWords ks)[116 / 4]'(by rw [kittenHdrWords_length h]; decide) =
      ks.hdrTail[4]?.getD 0#32 := by
  unfold kittenHdrWords
  rw [List.getElem_append_right (by simp), List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp

private theorem k2a_mv32_toNat {E : KittenSub} (hE : E.Valid) : E.mv32.toNat = E.effV := by
  have hev := kittenSub_effV_bounds hE
  dsimp only [KittenSub.mv32]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private noncomputable abbrev k2aUnitOrWatchExpr (E : KittenSub) (kPtr : BitVec 64)
    (uip nkl nc : BitVec 32) : Expr Val Cont [.bool] :=
  k2aUnitOrWatchSub kPtr E.mv32 E.mc32 (kPtr + BitVec.ofNat 64 (4 * E.oKl))
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) uip nkl nc

private theorem k2a_bt_clause_false_or_uip {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stQ stSw stBt : KittenState} {uip jlvl old_nc : BitVec 32}
    (hE : E.Valid) (hinvBt : KittenInv E.cap P stBt) (hmvBt : stBt.max_v = E.mv32)
    (hsyncBt : KittenTrailSynced stBt) (_hshBt : stBt.ShapesOk E) (hshQ : stQ.ShapesOk E)
    (hlits_Bt : kittenClauseLits stBt old_nc.toNat =
      (stQ.kl.take stBt.nkl.toNat).map BitVec.toNat)
    (hkl_eq : stQ.kl = stSw.kl) (hsw_nkl : stBt.nkl = stSw.nkl) (hsw0 : stSw.kl[0]? = some uip)
    (hnkl_pos : 1 ≤ stSw.nkl.toNat)
    (hsw_nt : ∀ k, 1 ≤ k → k < stSw.nkl.toNat →
      let l := (stSw.kl[k]?.getD 0#32).toNat
      l < 2 * stSw.nv.toNat ∧ (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
      stSw.vals[l]? = some 2#8)
    (hsw_nv : stSw.nv = ks.nv) (_hbt_nv : stBt.nv = ks.nv) (hsw_la : stSw.lvlArr = ks.lvlArr)
    (hvals_Q : stQ.vals = stSw.vals)
    (hkl_bt_trl : ∀ l < 2 * ks.nv.toNat, stQ.vals[l]? = some 2#8 →
      (ks.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      ∃ j < stBt.trl_end.toNat, (stBt.trl[j]?.getD 0#32).toNat = l ^^^ 1) :
    uip.toNat ∈ kittenClauseLits stBt old_nc.toNat ∧
    (∀ x ∈ kittenClauseLits stBt old_nc.toNat, x = uip.toNat ∨ stBt.vals[x]? = some 2#8) := by
  have hev := kittenSub_effV_bounds hE
  have hclBt := kittenInv_clauses_at hE hinvBt hmvBt
  have hnkl_le : stBt.nkl.toNat ≤ E.effV := hclBt.nkl_le
  have hkl_lenQ : stQ.kl.length = E.effV := hshQ.kl_len
  have hbt_pos : 1 ≤ stBt.nkl.toNat := hsw_nkl ▸ hnkl_pos
  have hsw_le : stSw.nkl.toNat ≤ E.effV := hsw_nkl ▸ hnkl_le
  refine ⟨?_, ?_⟩
  · rw [hlits_Bt, List.mem_map]
    refine ⟨uip, ?_, rfl⟩
    have hget0 : (stQ.kl.take stBt.nkl.toNat)[0]? = some uip := by
      rw [List.getElem?_take_of_lt (by omega), hkl_eq, hsw0]
    exact List.mem_of_getElem? hget0
  · intro x hx
    rw [hlits_Bt, List.mem_map] at hx
    rcases hx with ⟨bv, hbv, rfl⟩
    rw [List.mem_iff_getElem?] at hbv
    obtain ⟨k, hbv_eq⟩ := hbv
    have hk_nkl : k < stBt.nkl.toNat := by
      by_cases h : k < stBt.nkl.toNat
      · exact h
      · have hc := hbv_eq; rw [List.getElem?_take] at hc; simp [h] at hc
    have hbv_q : stQ.kl[k]? = some bv := by
      have htk := hbv_eq
      rw [List.getElem?_take_of_lt hk_nkl] at htk
      exact htk
    by_cases hk0 : k = 0
    · subst hk0
      rw [hkl_eq, hsw0] at hbv_q
      left; cases hbv_q; rfl
    · right
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_sw : k < stSw.nkl.toNat := hsw_nkl ▸ hk_nkl
      have hnt := hsw_nt k hk1 hk_sw
      have hgetk : (stSw.kl[k]?.getD 0#32).toNat = bv.toNat := by
        rw [← hkl_eq, hbv_q, Option.getD_some]
      rw [hgetk] at hnt
      have hlt_ks : bv.toNat < 2 * ks.nv.toNat := by rw [← hsw_nv]; exact hnt.1
      have hlv_le : (ks.lvlArr[bv.toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat := by
        rw [← hsw_la]; exact hnt.2.1
      have hval_q : stQ.vals[bv.toNat]? = some 2#8 := by rw [hvals_Q]; exact hnt.2.2
      obtain ⟨j, hj_lt, hj_eq⟩ := hkl_bt_trl bv.toNat hlt_ks hval_q hlv_le
      have hj_tr := (hsyncBt j hj_lt).2
      have hxx : (bv.toNat ^^^ 1) ^^^ 1 = bv.toNat := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_xor]
        cases bv.toNat.testBit i <;> cases (1 : Nat).testBit i <;> rfl
      rw [hj_eq, hxx] at hj_tr
      exact hj_tr

private theorem k2a_bv32_shl1_or1 {x : BitVec 32} (hx : x.toNat < 32768) :
    ((x <<< 1#32) ||| 1#32).toNat = 2 * x.toNat + 1 := by
  have hlt : x.toNat < 2 ^ 28 := by omega
  have hor : ((x <<< (1 : Nat)) ||| 1#32).toNat = 2 * x.toNat + 1 := by
    apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind
  simpa [show x <<< 1#32 = x <<< (1 : Nat) from rfl] using hor

private theorem k2a_unit_or_watch_assign {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stQ stSw stBt : KittenState} {uip jlvl old_nc : BitVec 32}
    {R : Mem 64 → Prop} {mBt : Mem 64}
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid) (hinvQ : KittenInv E.cap P stQ) (hmvQ : stQ.max_v = E.mv32)
    (hshQ : stQ.ShapesOk E) (hncQ : stQ.nc = old_nc) (hq_nv : stQ.nv = ks.nv)
    (hinvBt : KittenInv E.cap P stBt) (hmvBt : stBt.max_v = E.mv32)
    (hsyncBt : KittenTrailSynced stBt)
    (hhtl_bt : kittenTailEq E.cap ks stBt) (hlvlBt : stBt.lvl = jlvl)
    (hbt_nv : stBt.nv = ks.nv) (hbt_nass : stBt.nassump = ks.nassump)
    (hbt_ass : stBt.assump = ks.assump) (hbt_inc : stBt.incons = ks.incons)
    (hbt_st : stBt.status = ks.status) (hbt_nq : stBt.neq = ks.neq)
    (hbt_wh : stBt.whead = stQ.whead) (hbt_wn : stBt.wnext = stQ.wnext)
    (hbt_wt : stBt.wtail = stQ.wtail)
    (hnkl_pos : 1 ≤ stBt.nkl.toNat) (hnc_lt_E : old_nc.toNat < E.maxCl)
    (hnc_lt_Bt : old_nc.toNat < stBt.nc.toNat)
    (hsz_Bt : kittenClauseSize stBt old_nc.toNat = stBt.nkl.toNat)
    (hlits_Bt : kittenClauseLits stBt old_nc.toNat =
      (stQ.kl.take stBt.nkl.toNat).map BitVec.toNat)
    (har_0 : (stBt.arena[kittenClauseOff stBt old_nc.toNat]?.getD 0#32).toNat =
      (stBt.kl[0]?.getD 0#32).toNat)
    (har_1 : 2 ≤ stBt.nkl.toNat →
      (stBt.arena[kittenClauseOff stBt old_nc.toNat + 1]?.getD 0#32).toNat =
        (stBt.kl[1]?.getD 0#32).toNat)
    (hkl_eq_Q : stQ.kl = stSw.kl) (hkl_eq_Bt : stBt.kl = stSw.kl)
    (hnkl_eq : stBt.nkl = stSw.nkl) (hsw0 : stSw.kl[0]? = some uip)
    (hsw_nt : ∀ k, 1 ≤ k → k < stSw.nkl.toNat →
      let l := (stSw.kl[k]?.getD 0#32).toNat
      l < 2 * stSw.nv.toNat ∧ (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
      stSw.vals[l]? = some 2#8)
    (hsw_nv : stSw.nv = ks.nv) (hsw_la : stSw.lvlArr = ks.lvlArr)
    (hvals_Q : stQ.vals = stSw.vals) (hj_lt : jlvl.toNat < ks.lvl.toNat)
    (huip_lt_k : uip.toNat < 2 * ks.nv.toNat) (huip_v0 : stBt.vals[uip.toNat]? = some 0#8)
    (hno_uip : ¬ ∃ i < stBt.trl_end.toNat,
      (stBt.trl[i]?.getD 0#32).toNat / 2 = uip.toNat / 2)
    (hte_lt_nv : stBt.trl_end.toNat < stBt.nv.toNat)
    (hdec_ks : ∀ d ∈ kittenTrailDecisions stBt, ∃ i < ks.trl_end.toNat,
      (ks.trl[i]?.getD 0#32).toNat = d ∧ d ∈ kittenTrailDecisions ks ∧
      (ks.lvlArr[d / 2]?.getD 0#32).toNat ≤ jlvl.toNat)
    (hA2_bt : ∀ i < ks.trl_end.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      i < stBt.trl_end.toNat ∧ stBt.trl[i]? = ks.trl[i]? ∧
      stBt.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? =
        ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?)
    (hkl_bt_trl : ∀ l < 2 * ks.nv.toNat, stQ.vals[l]? = some 2#8 →
      (ks.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      ∃ j < stBt.trl_end.toNat, (stBt.trl[j]?.getD 0#32).toNat = l ^^^ 1)
    (hmBt : (kittenMem E kPtr stBt ⋆ R) mBt)
    (hQ : ∀ ok ks' m', KittenAnalyzePost E P ks ks' ok →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (k2aUnitOrWatchExpr E kPtr uip stBt.nkl old_nc) mBt := by
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hmv_nat : E.mv32.toNat = E.effV := k2a_mv32_toNat hE
  have hshBt := kittenInv_shapes_at hE hinvBt hmvBt
  have hclBt := kittenInv_clauses_at hE hinvBt hmvBt
  have hnc_ne : old_nc ≠ 0xFFFFFFFF#32 := by
    intro heq
    have : old_nc.toNat = 4294967295 := by simp [heq]
    omega
  obtain ⟨huip_mem, hlits_f⟩ := k2a_bt_clause_false_or_uip hE hinvBt hmvBt hsyncBt hshBt hshQ
    hlits_Bt hkl_eq_Q hnkl_eq hsw0 (hnkl_eq ▸ hnkl_pos) hsw_nt hsw_nv hbt_nv hsw_la hvals_Q
    hkl_bt_trl
  dsimp only [k2aUnitOrWatchExpr]
  sym =>
    fstep
    ftactic =>
      refine ⟨fun hnkl1_t => ?_, fun hnkl1_f => ?_⟩
      · have hnkl1 : stBt.nkl = 1#32 := by simpa [Arg.val] using hnkl1_t
        have hsz1 : kittenClauseSize stBt old_nc.toNat = 1 := by
          rw [hsz_Bt, hnkl1]; rfl
        have hmBtA := kittenMem_to_k2Analyze hmBt
        have h29_Bt := k2a_hdr29_eq stBt hshBt.hdrTail_len
        have hkhBt : (kittenHdrWords stBt).length = 32 :=
          kittenHdrWords_length hshBt.hdrTail_len
        let nu := stBt.hdrTail[4]?.getD 0#32
        let stU := if nu.toNat < E.effV then
          { stBt with
            hdrTail := stBt.hdrTail.set 4 (nu + 1#32)
            units := stBt.units.set nu.toNat old_nc }
          else stBt
        have hmvU : stU.max_v = E.mv32 := by
          dsimp only [stU]; by_cases h : nu.toNat < E.effV <;> simp [h, hmvBt]
        obtain ⟨hinvU, hsyncU, hshU, htlU, hnc_lt_U, hu_lvl, hu_nv, hu_te, hu_trl, hu_la,
          hu_rsn, hu_vals, hu_nass, hu_ass, hu_inc, hu_st, hu_nq, hu_lits⟩ :=
          k2a_add_unit_preserves hE hinvBt hmvBt hsyncBt hhtl_bt hnc_lt_Bt hsz1
        dsimp only [K2AnalyzeMem] at hmBtA
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [h29_Bt, k1_ptr_units_step kPtr hE]
            refine wp_unroll_group fun Js hJs => ?_
            let assignCall : Expr Val Cont [.bool] :=
              Expr.call (as := [i64, i32, i32]) (bs := []) "kitten_assign"
                (Arg.var kPtr, Arg.var uip, Arg.var old_nc, ()) fun _ =>
                Expr.ret (Arg.imm (t := .bool) true, ())
            have hrunJs : ∀ mU, (kittenMem E kPtr stU ⋆ R) mU → wp Γ Q X assignCall mU := by
              intro mU hmU
              dsimp only [assignCall]
              refine wp_call_of_spec _ _
                (hAssign (kPtr, uip, old_nc, ()) mU _ _
                  ⟨E, P, stU, R, hE, hinvU, hsyncU, hmvU,
                    by rw [hu_nv, hbt_nv]; exact huip_lt_k,
                    by rw [hu_te, hu_nv]; exact hte_lt_nv,
                    by rw [hu_vals]; exact huip_v0,
                    fun _ h => absurd h hnc_ne,
                    fun _ h => absurd h hnc_ne,
                    Or.inr ⟨hnc_lt_U, by
                      rw [hu_lits]; intro x hx
                      rcases hlits_f x hx with h | h
                      · exact Or.inl h
                      · exact Or.inr (by rw [hu_vals]; exact h),
                      by rw [hu_lits]; exact huip_mem⟩,
                    hmU, ?_⟩)
              intro ksFin mFin hAssignPost hmFin
              exact hQ true ksFin mFin
                (k2a_assignPost_finish hE hinvU hmvU htlU hAssignPost hnc_ne
                  (hu_nv.trans hbt_nv) (hu_nass.trans hbt_nass) (hu_ass.trans hbt_ass)
                  (hu_inc.trans hbt_inc) (hu_st.trans hbt_st) (hu_nq.trans hbt_nq)
                  (hu_lvl.trans hlvlBt) hu_te hu_trl hu_la hu_rsn hj_lt huip_lt_k hte_lt_nv
                  hbt_nv hno_uip hdec_ks hA2_bt) hmFin
            sym =>
              fstep
              ftactic =>
                refine ⟨fun hnu_t => ?_, fun hnu_f => ?_⟩
                · have hnu_lt : nu.toNat < E.effV := by
                    simpa [Arg.val, BitVec.ult, hmv_nat] using hnu_t
                  have hnu_len : nu.toNat < stBt.units.length := by
                    rw [hshBt.units_len]; exact hnu_lt
                  have hkhBt_u : (kittenHdrWords
                      { stBt with units := stBt.units.set nu.toNat old_nc }).length = 32 := hkhBt
                  have hmBtU := hmBtA
                  rw [k2a_units_to_front] at hmBtU
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i _ pUn pUn_h _ _ mU pNu pNu_h _ hmU
                      rw [pNu_h, pUn_h] at hmU
                      have hstU_eq : stU = { stBt with
                          hdrTail := stBt.hdrTail.set 4 (nu + 1#32)
                          units := stBt.units.set nu.toNat old_nc } := by
                        dsimp only [stU]; exact k1a_ite_t hnu_lt
                      have hhdr_u := k2a_hdr_set_nunits stBt (nu + 1#32) hshBt.hdrTail_len
                        (pk := (kittenHdrWords stBt).set (116 / 4) (nu + 1#32)) rfl
                      rw [hhdr_u] at hmU
                      have hmU' : K2AnalyzeMem E kPtr stU R mU := by
                        rw [hstU_eq]
                        dsimp only [K2AnalyzeMem]
                        rw [k2a_units_to_front]
                        simp only [sep_assoc]
                        exact hmU
                      rw [Blocks.get_here]
                      exact hrunJs mU (k2Analyze_to_kittenMem hmU')
                · have hnu_ge : ¬ nu.toNat < E.effV := by
                    simpa [Arg.val, BitVec.ult, hmv_nat] using hnu_f
                  have hstU_eq : stU = stBt := by
                    dsimp only [stU]; exact k1a_ite_f hnu_ge
                  sym =>
                    fstep
                    ftactic =>
                      refine hJs () _ (by
                        rw [Blocks.get_here]
                        exact hrunJs _ (k2Analyze_to_kittenMem (by rw [hstU_eq]; exact hmBtA)))
      · have hnkl_ne1 : stBt.nkl ≠ 1#32 := by simpa [Arg.val] using hnkl1_f
        have hnkl_ge2 : 2 ≤ stBt.nkl.toNat := by
          have : stBt.nkl.toNat ≠ 1 := fun h =>
            hnkl_ne1 (BitVec.eq_of_toNat_eq (by simpa using h))
          omega
        have hsz_ge2 : 2 ≤ kittenClauseSize stBt old_nc.toNat := by omega
        have hkl_lenBt : stBt.kl.length = E.effV := hshBt.kl_len
        have hl0_lt_Bt : 0 < stBt.kl.length := by rw [hkl_lenBt]; omega
        have hl1_lt_Bt : 1 < stBt.kl.length := by rw [hkl_lenBt]; omega
        let l0 := stBt.kl[0]?.getD 0#32
        let l1 := stBt.kl[1]?.getD 0#32
        have hl0_eq : stBt.kl[0]'hl0_lt_Bt = l0 := by
          dsimp only [l0]; rw [List.getElem?_eq_getElem hl0_lt_Bt, Option.getD_some]
        have hl1_eq : stBt.kl[1]'hl1_lt_Bt = l1 := by
          dsimp only [l1]; rw [List.getElem?_eq_getElem hl1_lt_Bt, Option.getD_some]
        have hl0_uip : l0 = uip := by dsimp only [l0]; rw [hkl_eq_Bt, hsw0]; rfl
        have hl0_lt : l0.toNat < 2 * stBt.nv.toNat := by rw [hl0_uip, hbt_nv]; exact huip_lt_k
        have hl1_lt : l1.toNat < 2 * stBt.nv.toNat := by
          dsimp only [l1]; rw [hbt_nv, hkl_eq_Bt, ← hsw_nv]
          exact (hsw_nt 1 (by omega) (by rw [← hnkl_eq]; omega)).1
        have hnv_le : stBt.nv.toNat ≤ E.effV := hclBt.nv_le
        have hl0_ev : l0.toNat < 2 * E.effV := by omega
        have hl1_ev : l1.toNat < 2 * E.effV := by omega
        have hw0_eq : old_nc <<< 1#32 = old_nc <<< (1 : Nat) := rfl
        have hw0_val : (old_nc <<< (1 : Nat)).toNat = 2 * old_nc.toNat := by
          rw [BitVec.toNat_shiftLeft]; simp; unfold Ref.dimacsBound at *; omega
        have hw0_ge : 2 * old_nc.toNat ≤ (old_nc <<< 1#32).toNat := by rw [hw0_eq]; omega
        have hw1_ge : 2 * old_nc.toNat ≤ ((old_nc <<< 1#32) ||| 1#32).toNat := by
          have h_or := k2a_bv32_shl1_or1 (by omega : old_nc.toNat < 32768)
          omega
        have hwt0 := k2a_watch_wtail_pre (l := l0) hE hinvQ hmvQ hncQ hnc_lt_E hbt_wt
          (by rw [hq_nv, ← hbt_nv]; exact hl0_lt) hw0_ge
        have hwt1 := k2a_watch_wtail_pre (l := l1) hE hinvQ hmvQ hncQ hnc_lt_E hbt_wt
          (by rw [hq_nv, ← hbt_nv]; exact hl1_lt) hw1_ge
        have hl1_mem : l1.toNat ∈ kittenClauseLits stBt old_nc.toNat := by
          rw [hlits_Bt, List.mem_map]
          refine ⟨l1, ?_, rfl⟩
          have hget1 : (stQ.kl.take stBt.nkl.toNat)[1]? = some l1 := by
            rw [List.getElem?_take_of_lt (by omega), hkl_eq_Q, ← hkl_eq_Bt]
            dsimp only [l1]; rw [List.getElem?_eq_getElem hl1_lt_Bt]; rfl
          exact List.mem_of_getElem? hget1
        have hmBtA := kittenMem_to_k2Analyze hmBt
        dsimp only [K2AnalyzeMem] at hmBtA
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [hl0_eq, hl1_eq]
            refine wp_call_of_spec _ _
              (hWatch (kPtr, old_nc, l0, l1, ()) _ _ _
                ⟨E, stBt, R, hE, hshBt, hmvBt, hclBt.max_cl_eq, hnc_lt_E, hl0_ev, hl1_ev,
                  hwt0, hwt1, hmBt, ?_⟩)
            intro mW hmW
            let stW := kittenWatchStep stBt old_nc l0 l1
            obtain ⟨hinvW, hsyncW, hshW, htlW⟩ := k2a_watch_step_preserves_inv hE hinvQ hinvBt hmvBt
              hsyncBt hhtl_bt hncQ hnc_lt_Bt (by rw [hbt_nv, hq_nv]) hbt_wh hbt_wn
              hbt_wt hl0_lt hl1_lt hsz_ge2 (hl0_uip ▸ huip_mem) hl1_mem
              (by simpa [l0] using har_0) (by simpa [l1] using har_1 hnkl_ge2)
            refine wp_call_of_spec _ _
              (hAssign (kPtr, uip, old_nc, ()) mW _ _
                ⟨E, P, stW, R, hE, hinvW, hsyncW, hmvBt,
                  by change uip.toNat < 2 * stBt.nv.toNat; rw [hbt_nv]; exact huip_lt_k,
                  hte_lt_nv, huip_v0,
                  fun _ h => absurd h hnc_ne,
                  fun _ h => absurd h hnc_ne,
                  Or.inr ⟨hnc_lt_Bt, hlits_f, huip_mem⟩,
                  hmW, ?_⟩)
            intro ksFin mFin hAssignPost hmFin
            exact hQ true ksFin mFin
              (k2a_assignPost_finish hE hinvW hmvBt htlW hAssignPost hnc_ne
                hbt_nv hbt_nass hbt_ass hbt_inc hbt_st hbt_nq hlvlBt rfl rfl rfl rfl
                hj_lt huip_lt_k hte_lt_nv hbt_nv hno_uip hdec_ks hA2_bt) hmFin

private noncomputable abbrev k2aLearnTailExpr (E : KittenSub) (kPtr : BitVec 64)
    (uip nkl nc enc_na jlvl : BitVec 32) : Expr Val Cont [.bool] :=
  k2aLearnTailSub kPtr E.mv32 E.mc32 (kPtr + BitVec.ofNat 64 (4 * E.oKl))
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) uip nkl jlvl nc enc_na

private theorem k2a_learn_ticks_bt {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stQ stSw : KittenState} {ar7 : List (BitVec 32)} {uip jlvl enc_na : BitVec 32}
    {R : Mem 64 → Prop} {mOff : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hBt : Γ.Has "kitten_backtrack" kittenBacktrackSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid) (hinvQ : KittenInv E.cap P stQ) (hmvQ : stQ.max_v = E.mv32)
    (hshQ : stQ.ShapesOk E) (hsyncQ : KittenTrailSynced stQ) (htlQ : kittenTailEq E.cap ks stQ)
    (hnc_lt : stQ.nc.toNat < E.maxCl) (hnkl_pos : 1 ≤ stQ.nkl.toNat)
    (hnant_le : stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat ≤ E.acap)
    (hant_ok : ∀ j < (stQ.hdrTail[3]?.getD 0#32).toNat,
      (stQ.arena[stQ.alen.toNat + j]?.getD 0#32).toNat < stQ.nc.toNat)
    (hfit : stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat + stQ.nkl.toNat ≤ E.acap)
    (har7_len : ar7.length = E.acap)
    (har7_old : ∀ k < stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat, ar7[k]? = stQ.arena[k]?)
    (har7_lits : ∀ k < stQ.nkl.toNat,
      ar7[stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat + k]? = stQ.kl[k]?)
    (hkl_lt : ∀ k < stQ.nkl.toNat, (stQ.kl[k]?.getD 0#32).toNat < 2 * stQ.nv.toNat)
    (hent_klQ : kittenSemEntails P ((stQ.kl.take stQ.nkl.toNat).map BitVec.toNat))
    (henc_le : enc_na.toNat ≤ (stQ.hdrTail[3]?.getD 0#32).toNat) (henc_16 : enc_na.toNat ≤ 65535)
    (hkl_eq_Q : stQ.kl = stSw.kl) (hnkl_eq : stQ.nkl = stSw.nkl) (hsw0 : stSw.kl[0]? = some uip)
    (hsw_nt : ∀ k, 1 ≤ k → k < stSw.nkl.toNat →
      let l := (stSw.kl[k]?.getD 0#32).toNat
      l < 2 * stSw.nv.toNat ∧ (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
      stSw.vals[l]? = some 2#8)
    (hsw_nv : stSw.nv = ks.nv) (hsw_la : stSw.lvlArr = ks.lvlArr)
    (hvals_Q : stQ.vals = stSw.vals) (hj_lt : jlvl.toNat < ks.lvl.toNat)
    (huip_lt_k : uip.toNat < 2 * ks.nv.toNat)
    (huip_lvl_k : ks.lvlArr[uip.toNat / 2]?.getD 0#32 = ks.lvl)
    (hpresSw : KittenAnaPreserved ks stSw) (hstQ_eq : K2AnaQSt stSw stQ)
    (hmOff : K2AnalyzeMem E kPtr { stQ with
      arena := ar7
      alen := (stQ.alen + (stQ.hdrTail[3]?.getD 0#32)) + stQ.nkl
      clOff := stQ.clOff.set stQ.nc.toNat (stQ.alen + (stQ.hdrTail[3]?.getD 0#32)) } R mOff)
    (hQ : ∀ ok ks' m', KittenAnalyzePost E P ks ks' ok →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (k2aLearnTailExpr E kPtr uip stQ.nkl stQ.nc enc_na jlvl) mOff := by
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hcs_len : stQ.nc.toNat < stQ.clSz.length := by rw [hshQ.clSz_len]; exact hnc_lt
  let nant := stQ.hdrTail[3]?.getD 0#32
  let l_off := stQ.alen + nant
  let stPre : KittenState := { stQ with
    arena := ar7
    alen := l_off + stQ.nkl
    clOff := stQ.clOff.set stQ.nc.toNat l_off
    clSz := stQ.clSz.set stQ.nc.toNat ((stQ.nkl ||| 16384#32) ||| (enc_na <<< 16#32))
    nc := stQ.nc + 1#32 }
  have hshPre : stPre.ShapesOk E :=
    { hshQ with
      clOff_len := by simp [stPre, hshQ.clOff_len]
      clSz_len := by simp [stPre, hshQ.clSz_len]
      arena_len := har7_len }
  have hkhOff : (kittenHdrWords { stQ with
      arena := ar7
      alen := (stQ.alen + (stQ.hdrTail[3]?.getD 0#32)) + stQ.nkl
      clOff := stQ.clOff.set stQ.nc.toNat (stQ.alen + (stQ.hdrTail[3]?.getD 0#32)) }).length = 32 :=
    kittenHdrWords_length hshQ.hdrTail_len
  dsimp only [k2aLearnTailExpr]
  dsimp only [K2AnalyzeMem] at hmOff
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ pCo pCo_h _ pCs pCs_h _ _ _ pNc pNc_h _ hmPre
      rw [pNc_h, pCs_h, pCo_h, k2a_hdr_set_nc] at hmPre
      have hmPre' : (kittenMem E kPtr stPre ⋆ R) _ := k2Analyze_to_kittenMem hmPre
      refine wp_call_of_spec _ _
        (hAddTicks (kPtr, 1#64, ()) _ _ _ ⟨E, stPre, R, hE, hshPre, hmPre', ?_⟩)
      intro tk' mTk hmTk
      let stL := { stPre with ticks := tk' }
      obtain ⟨hinvL, hsyncL, hshL, htlL, hnc_lt_L, hoff_L, hsz_L, hlits_L⟩ :=
        k2a_learn_clause_preserves hE hinvQ hmvQ hsyncQ htlQ hnc_lt hnkl_pos hnant_le hant_ok
          hfit har7_len har7_old har7_lits hkl_lt hent_klQ henc_le henc_16
      have hmvL : stL.max_v = E.mv32 := hmvQ
      refine wp_call_of_spec _ _
        (hBt (kPtr, jlvl, ()) mTk _ _
          ⟨E, P, stL, R, ⟨hE, hinvL, hmvL, Or.inr hsyncL⟩, hmTk, ?_⟩)
      rintro stBt mBt hbtPost hmBt
      have ⟨_, _, _, _, hbtPres, htlBt, _, _⟩ := hbtPost
      have htl_bt := kittenTailEq_trans htlL htlBt
      obtain ⟨_, _, _, _, _, _, _, hq_st⟩ := hstQ_eq
      have hstQ_nv : stQ.nv = ks.nv := by rw [hq_st]; exact hpresSw.nv
      have hstQ_te : stQ.trl_end = ks.trl_end := by rw [hq_st]; exact hpresSw.trl_end
      have hstQ_tr : stQ.trl = ks.trl := by rw [hq_st]; exact hpresSw.trl
      have hstQ_la : stQ.lvlArr = ks.lvlArr := by rw [hq_st]; exact hpresSw.lvlArr
      have hstQ_rs : stQ.rsn = ks.rsn := by rw [hq_st]; exact hpresSw.rsn
      have hstQ_nass : stQ.nassump = ks.nassump := by rw [hq_st]; exact hpresSw.nassump
      have hstQ_ass : stQ.assump = ks.assump := by rw [hq_st]; exact hpresSw.assump
      have hstQ_inc : stQ.incons = ks.incons := by rw [hq_st]; exact hpresSw.incons
      have hstQ_st : stQ.status = ks.status := by rw [hq_st]; exact hpresSw.status
      have hstQ_nq : stQ.neq = ks.neq := by rw [hq_st]; exact hpresSw.neq
      obtain ⟨huip_v0, hno_uip, hte_lt_nv, hdec_ks, hA2_bt, hkl_bt_trl⟩ :=
        k2a_bt_uip_ready hE hbtPost (hbtPost.pres.max_v.trans hmvL) hinvL hsyncL hstQ_nv hstQ_te
          hstQ_tr hstQ_la hstQ_rs hj_lt huip_lt_k huip_lvl_k
      have hbt_nkl : stBt.nkl = stQ.nkl := hbtPres.nkl
      have hsz_Bt : kittenClauseSize stBt stQ.nc.toNat = stBt.nkl.toNat := by
        rw [hbt_nkl]; unfold kittenClauseSize; rw [hbtPres.clSz]; exact hsz_L
      have hlits_Bt : kittenClauseLits stBt stQ.nc.toNat =
          (stQ.kl.take stBt.nkl.toNat).map BitVec.toNat := by
        rw [hbt_nkl]; unfold kittenClauseLits kittenClauseOff kittenClauseSize
        rw [hbtPres.clOff, hbtPres.clSz, hbtPres.arena]; exact hlits_L
      have hclQ := kittenInv_clauses_at hE hinvQ hmvQ
      have hacQ : stQ.acap.toNat = E.acap := by
        have hac := kittenSub_acap_bounds hE
        rw [hclQ.acap_eq, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by unfold Ref.dimacsBound at *; omega)
      have hloff_toNat : l_off.toNat = stQ.alen.toNat + nant.toNat := by
        have hadd := k2a_learn_bounds_check hE hacQ hclQ.nkl_le hnant_le
        exact hadd.1
      have har_0 : (stBt.arena[kittenClauseOff stBt stQ.nc.toNat]?.getD 0#32).toNat =
          (stBt.kl[0]?.getD 0#32).toNat := by
        have hco : kittenClauseOff stBt stQ.nc.toNat = l_off.toNat := by
          unfold kittenClauseOff; rw [hbtPres.clOff]; exact hoff_L
        rw [hco, hloff_toNat, hbtPres.arena, hbtPres.kl]
        change (ar7[stQ.alen.toNat + nant.toNat]?.getD 0#32).toNat = (stQ.kl[0]?.getD 0#32).toNat
        have h0 := har7_lits 0 hnkl_pos
        rw [Nat.add_zero] at h0; rw [h0]
      have har_1 : 2 ≤ stBt.nkl.toNat →
          (stBt.arena[kittenClauseOff stBt stQ.nc.toNat + 1]?.getD 0#32).toNat =
            (stBt.kl[1]?.getD 0#32).toNat := by
        intro h2
        have hco : kittenClauseOff stBt stQ.nc.toNat = l_off.toNat := by
          unfold kittenClauseOff; rw [hbtPres.clOff]; exact hoff_L
        rw [hco, hloff_toNat, hbtPres.arena, hbtPres.kl]
        change (ar7[stQ.alen.toNat + nant.toNat + 1]?.getD 0#32).toNat =
          (stQ.kl[1]?.getD 0#32).toNat
        rw [har7_lits 1 (by rw [← hbt_nkl]; exact h2)]
      rw [← hbt_nkl]
      exact k2a_unit_or_watch_assign hWatch hAssign hE hinvQ hmvQ hshQ rfl hstQ_nv
        hbtPost.inv (hbtPost.pres.max_v.trans hmvL) hbtPost.sync htl_bt hbtPost.lvl_eq
        (hbtPres.nv.trans hstQ_nv)
        (hbtPres.nassump.trans hstQ_nass) (hbtPres.assump.trans hstQ_ass)
        (hbtPres.incons.trans hstQ_inc) (hbtPres.status.trans hstQ_st)
        (hbtPres.neq.trans hstQ_nq) hbtPres.whead hbtPres.wnext hbtPres.wtail
        (hbt_nkl ▸ hnkl_pos) hnc_lt (hbtPres.nc ▸ hnc_lt_L) hsz_Bt hlits_Bt har_0 har_1
        hkl_eq_Q (hbtPres.kl.trans hkl_eq_Q) (hbt_nkl.trans hnkl_eq) hsw0 hsw_nt hsw_nv
        hsw_la hvals_Q hj_lt huip_lt_k huip_v0 hno_uip hte_lt_nv hdec_ks hA2_bt
        (fun l hl hv hlv => hkl_bt_trl l hl hv hlv) hmBt hQ

private noncomputable abbrev k2aPostMtfLearnExpr (E : KittenSub) (kPtr : BitVec 64)
    (uip nkl jlvl : BitVec 32) : Expr Val Cont [.bool] :=
  k2aPostMtfLearnSub kPtr E.mv32 E.mc32 (kPtr + BitVec.ofNat 64 (4 * E.oKl))
    (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
    (kPtr + BitVec.ofNat 64 (4 * E.oArena)) uip nkl jlvl

private theorem k2a_post_mtf_learn {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stSw stQ : KittenState} {uip jlvl : BitVec 32}
    {R : Mem 64 → Prop} {mQ : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hBt : Γ.Has "kitten_backtrack" kittenBacktrackSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid) (hinvQ : KittenInv E.cap P stQ) (hmvQ : stQ.max_v = E.mv32)
    (hshQ : stQ.ShapesOk E) (hsyncQ : KittenTrailSynced stQ) (htlQ : kittenTailEq E.cap ks stQ)
    (hent_klQ : kittenSemEntails P ((stQ.kl.take stQ.nkl.toNat).map BitVec.toNat))
    (hcaQ : stQ.acap.toNat = E.acap) (hnkl_pos : 1 ≤ stQ.nkl.toNat)
    (hnant_le : stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat ≤ E.acap)
    (hant_ok : ∀ j < (stQ.hdrTail[3]?.getD 0#32).toNat,
      (stQ.arena[stQ.alen.toNat + j]?.getD 0#32).toNat < stQ.nc.toNat)
    (hkl_lt : ∀ k < stQ.nkl.toNat, (stQ.kl[k]?.getD 0#32).toNat < 2 * stQ.nv.toNat)
    (hkl_eq_Q : stQ.kl = stSw.kl) (hnkl_eq : stQ.nkl = stSw.nkl) (hsw0 : stSw.kl[0]? = some uip)
    (hsw_nt : ∀ k, 1 ≤ k → k < stSw.nkl.toNat →
      let l := (stSw.kl[k]?.getD 0#32).toNat
      l < 2 * stSw.nv.toNat ∧ (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
      stSw.vals[l]? = some 2#8)
    (hsw_nv : stSw.nv = ks.nv) (hsw_la : stSw.lvlArr = ks.lvlArr)
    (hvals_Q : stQ.vals = stSw.vals) (hj_lt : jlvl.toNat < ks.lvl.toNat)
    (huip_lt_k : uip.toNat < 2 * ks.nv.toNat)
    (huip_lvl_k : ks.lvlArr[uip.toNat / 2]?.getD 0#32 = ks.lvl)
    (hpresSw : KittenAnaPreserved ks stSw) (hstQ_eq : K2AnaQSt stSw stQ)
    (hretQ : KittenAnalyzePost E P ks stQ false)
    (hmQ : K2AnalyzeMem E kPtr stQ R mQ)
    (hQ : ∀ ok ks' m', KittenAnalyzePost E P ks ks' ok →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (k2aPostMtfLearnExpr E kPtr uip stQ.nkl jlvl) mQ := by
  have hev := kittenSub_effV_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hclQ := kittenInv_clauses_at hE hinvQ hmvQ
  have hkhQ : (kittenHdrWords stQ).length = 32 := kittenHdrWords_length hshQ.hdrTail_len
  have h1_Q : (kittenHdrWords stQ)[4 / 4]'(by rw [hkhQ]; decide) = stQ.nc := rfl
  have h13_Q : (kittenHdrWords stQ)[52 / 4]'(by rw [hkhQ]; decide) = stQ.alen := rfl
  have h14_Q : (kittenHdrWords stQ)[56 / 4]'(by rw [hkhQ]; decide) = stQ.acap := rfl
  have h28_Q := k2a_hdr28_eq stQ hshQ.hdrTail_len
  dsimp only [k2aPostMtfLearnExpr]
  dsimp only [K2AnalyzeMem] at hmQ
  sym =>
    fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep
    ftactic =>
      rw [h28_Q, h1_Q, h13_Q, h14_Q]
      sym =>
        fstep
        ftactic =>
          refine ⟨fun _ => ?_, fun hnc_lt' => ?_⟩
          · exact hQ false stQ mQ hretQ (k2Analyze_to_kittenMem hmQ)
          · have hmc32 : E.mc32.toNat = E.maxCl := kittenSub_mc32_toNat hE
            have hnc_lt : stQ.nc.toNat < E.maxCl := by
              have hc : ¬ E.mc32.toNat ≤ stQ.nc.toNat := by
                simpa [Arg.val, BitVec.ule] using hnc_lt'
              omega
            have hnkl_le : stQ.nkl.toNat ≤ E.effV := hclQ.nkl_le
            have hbc := k2a_learn_bounds_check hE hcaQ hnkl_le hnant_le
            sym =>
              fstep; fstep; fstep
              ftactic =>
                refine ⟨fun _ => ?_, fun hfit_t => ?_⟩
                · exact hQ false stQ mQ hretQ (k2Analyze_to_kittenMem hmQ)
                · have hfit : stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat + stQ.nkl.toNat ≤
                      E.acap := hbc.2.2 (by simpa [Arg.val, liftCmp, CmpOp.evalBits] using hfit_t)
                  let base := stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_while_state1 (fun p : BitVec 32 × List (BitVec 32) => p.1)
                        (fun p => stQ.nkl.toNat - p.1.toNat)
                        (fun p m7 => p.1.toNat ≤ stQ.nkl.toNat ∧ p.2.length = E.acap ∧
                          (∀ k < base, p.2[k]? = stQ.arena[k]?) ∧
                          (∀ k < p.1.toNat, p.2[base + k]? = stQ.kl[k]?) ∧
                          K2AnalyzeMem E kPtr { stQ with arena := p.2 } R m7)
                        (fun L7 hL7 => hL7 (0#32, stQ.arena) mQ
                          ⟨Nat.zero_le _, hshQ.arena_len, fun _ _ => rfl,
                            fun _ hk => by simp at hk, hmQ⟩) ?_
                      rintro L7 ⟨i7, ar7⟩ m7 ⟨hi7_le, har7_len, har7_old, har7_lits, hm7⟩ ih7
                      rw [Blocks.get_here]
                      dsimp only at hi7_le har7_len har7_old har7_lits hm7
                      sym =>
                        fstep
                        ftactic =>
                          refine ⟨fun hi7_t => ?_, fun hi7_f => ?_⟩
                          · have hi7_lt : i7.toNat < stQ.nkl.toNat := by
                              simpa [Arg.val, BitVec.ult] using hi7_t
                            have hi7_kl : i7.toNat < stQ.kl.length := by rw [hshQ.kl_len]; omega
                            have hoff_i : (stQ.alen + (stQ.hdrTail[3]?.getD 0#32) + i7).toNat =
                                base + i7.toNat := by
                              rw [BitVec.toNat_add, hbc.1,
                                Nat.mod_eq_of_lt (by unfold Ref.dimacsBound at hac; omega)]
                            have hoff_ar : (stQ.alen + (stQ.hdrTail[3]?.getD 0#32) + i7).toNat <
                                ar7.length := by rw [hoff_i, har7_len]; omega
                            have hi7_1 : (i7 + 1#32).toNat = i7.toNat + 1 := by
                              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            dsimp only [K2AnalyzeMem] at hm7
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i _ pAr pAr_h _ hm7'
                                have hstep := k2a_arena_copy_step_at har7_len hshQ.kl_len hi7_lt
                                  hnkl_le hfit hi7_1 har7_old har7_lits
                                have hpAr_eq : pAr = ar7.set (base + i7.toNat)
                                    (stQ.kl[i7.toNat]?.getD 0#32) := by
                                  rw [pAr_h, hoff_i, List.getElem?_eq_getElem hi7_kl,
                                    Option.getD_some]
                                rw [hpAr_eq] at hm7'
                                exact ih7 (i7 + 1#32, ar7.set (base + i7.toNat)
                                    (stQ.kl[i7.toNat]?.getD 0#32)) _
                                  (by dsimp only; rw [hi7_1]; omega)
                                  ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2, hm7'⟩
                          · have hi7_eq : i7.toNat = stQ.nkl.toNat := by
                              have hc : ¬ i7.toNat < stQ.nkl.toNat := by
                                simpa [Arg.val, BitVec.ult] using hi7_f
                              omega
                            rw [hi7_eq] at har7_lits
                            have hco_len : stQ.nc.toNat < stQ.clOff.length := by
                              rw [hshQ.clOff_len]; exact hnc_lt
                            have hkh7 : (kittenHdrWords { stQ with arena := ar7 }).length = 32 :=
                              hkhQ
                            dsimp only [K2AnalyzeMem] at hm7
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i _ pH1 pH1_h _ _ _ pCo pCo_h _ hmOff
                                rw [pCo_h, pH1_h, k2a_hdr_set_alen] at hmOff
                                refine wp_unroll_group fun Js hJs => ?_
                                sym =>
                                  fstep
                                  ftactic =>
                                    refine ⟨fun hgt_t => ?_, fun hgt_f => ?_⟩
                                    · have hgt : 65535 < (stQ.hdrTail[3]?.getD 0#32).toNat := by
                                        simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult]
                                          using hgt_t
                                      refine hJs (65535#32, ()) _ ?_
                                      rw [Blocks.get_here]
                                      exact k2a_learn_ticks_bt hAddTicks hBt hWatch hAssign hE
                                        hinvQ hmvQ hshQ hsyncQ htlQ hnc_lt hnkl_pos hnant_le
                                        hant_ok hfit har7_len har7_old har7_lits hkl_lt hent_klQ
                                        (by change 65535 ≤ _; omega) (by decide) hkl_eq_Q hnkl_eq
                                        hsw0 hsw_nt hsw_nv hsw_la hvals_Q hj_lt huip_lt_k huip_lvl_k
                                        hpresSw hstQ_eq hmOff hQ
                                    · have hle : (stQ.hdrTail[3]?.getD 0#32).toNat ≤ 65535 := by
                                        have hc : ¬ 65535 < (stQ.hdrTail[3]?.getD 0#32).toNat := by
                                          simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult]
                                            using hgt_f
                                        omega
                                      refine hJs (stQ.hdrTail[3]?.getD 0#32, ()) _ ?_
                                      rw [Blocks.get_here]
                                      exact k2a_learn_ticks_bt hAddTicks hBt hWatch hAssign hE
                                        hinvQ hmvQ hshQ hsyncQ htlQ hnc_lt hnkl_pos hnant_le
                                        hant_ok hfit har7_len har7_old har7_lits hkl_lt hent_klQ
                                        (Nat.le_refl _) hle hkl_eq_Q hnkl_eq hsw0 hsw_nt hsw_nv
                                        hsw_la hvals_Q hj_lt huip_lt_k huip_lvl_k hpresSw hstQ_eq
                                        hmOff hQ

private noncomputable abbrev k2aPostSwapExpr (E : KittenSub) (kPtr : BitVec 64)
    (uip nana nkl jlvl : BitVec 32) : Expr Val Cont [.bool] :=
  k2aPostSwapSub kPtr E.mv32 E.mc32 (kPtr + BitVec.ofNat 64 (4 * E.oAna))
    (kPtr + BitVec.ofNat 64 (4 * E.oKl)) (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) (kPtr + BitVec.ofNat 64 (4 * E.oArena))
    uip nana nkl jlvl

private theorem k2a_post_swap {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stF stSw : KittenState} {uip jlvl : BitVec 32}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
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
    (hinvSw : KittenInv E.cap P stSw) (hsyncSw : KittenTrailSynced stSw)
    (hpresSw : KittenAnaPreserved ks stSw) (htlSw : kittenTailEq E.cap ks stSw)
    (hsw_nkl : stSw.nkl = stF.nkl) (hsw_nana : stSw.nana = stF.nana)
    (_hsw_ana : stSw.ana = stF.ana) (hsw0 : stSw.kl[0]? = some uip)
    (hsw_mem : ∀ x ∈ uip.toNat :: ((stF.kl.take stF.nkl.toNat).drop 1).map BitVec.toNat,
      x ∈ (stSw.kl.take stSw.nkl.toNat).map BitVec.toNat)
    (hsw_nt : ∀ k, 1 ≤ k → k < stSw.nkl.toNat →
      let l := (stSw.kl[k]?.getD 0#32).toNat
      l < 2 * stSw.nv.toNat ∧ (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
      stSw.vals[l]? = some 2#8)
    (hnant_le : stSw.alen.toNat + (stSw.hdrTail[3]?.getD 0#32).toNat ≤ E.acap)
    (hant_ok : ∀ j < (stSw.hdrTail[3]?.getD 0#32).toNat,
      (stSw.arena[stSw.alen.toNat + j]?.getD 0#32).toNat < stSw.nc.toNat)
    (hm4 : K2AnalyzeMem E kPtr stSw R m4)
    (hQ : ∀ ok ks' m', KittenAnalyzePost E P ks ks' ok →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (k2aPostSwapExpr E kPtr uip stF.nana stF.nkl jlvl) m4 := by
  have hev := kittenSub_effV_bounds hE
  have hmvSw : stSw.max_v = E.mv32 := hpresSw.max_v.trans hmv
  have hshSw := kittenInv_shapes_at hE hinvSw hmvSw
  have hclSw := kittenInv_clauses_at hE hinvSw hmvSw
  have hna_le : stF.nana.toNat ≤ E.effV := by
    have := hclSw.nana_le; rw [hsw_nana] at this; exact this
  dsimp only [k2aPostSwapExpr]
  refine wp_while_state1 (fun p : BitVec 32 × KittenState => p.1)
    (fun p => stF.nana.toNat - p.1.toNat)
    (fun p mQ => p.1.toNat ≤ stF.nana.toNat ∧ p.2.ShapesOk E ∧ K2AnaQSt stSw p.2 ∧
      (kittenMem E kPtr p.2 ⋆ R) mQ)
    (fun LM hLM => hLM (0#32, stSw) m4
      ⟨Nat.zero_le _, hshSw, ⟨_, _, _, _, _, _, _, rfl⟩, k2Analyze_to_kittenMem hm4⟩) ?_
  rintro LM ⟨ai, stQ⟩ mQ ⟨hai_le, hshQ, hstQ_eq, hmQ⟩ ihQ
  rw [Blocks.get_here]
  dsimp only at hai_le hshQ hstQ_eq hmQ
  sym =>
    fstep
    ftactic =>
      refine ⟨fun hai_t => ?_, fun hai_f => ?_⟩
      · have hai_lt : ai.toNat < stF.nana.toNat := by simpa [Arg.val, BitVec.ult] using hai_t
        have hai_an : ai.toNat < stQ.ana.length := by rw [hshQ.ana_len]; omega
        have hai1 : (ai + 1#32).toNat = ai.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hmQA := kittenMem_to_k2Analyze hmQ
        dsimp only [K2AnalyzeMem] at hmQA
        sym =>
          fsteps_nogrp
          ftactic =>
            obtain ⟨qf, ql, qs, qst, qp, qn, qsa, hstQ⟩ := hstQ_eq
            have hmvQ : stQ.max_v = E.mv32 := by rw [hstQ]; exact hmvSw
            have hnvQ : stQ.nv.toNat ≤ E.effV := by rw [hstQ]; exact hclSw.nv_le
            refine wp_call_of_spec _ _
              (hMtf (kPtr, stQ.ana[ai.toNat]'hai_an, ()) mQ _ _
                ⟨E, stQ, R, hE, hshQ, hmvQ, hnvQ, hmQ, ?_⟩)
            intro qf' ql' qs' qst' qp' qn' qsa' mQ' stQ' hshQ' hmQ'
            sym =>
              fstep
              ftactic =>
                exact ihQ (ai + 1#32, stQ') mQ'
                  (by dsimp only; rw [hai1]; omega)
                  ⟨by rw [hai1]; omega, hshQ',
                    ⟨qf', ql', qs', qst', qp', qn', qsa', by dsimp only [stQ']; rw [hstQ]⟩, hmQ'⟩
      · obtain ⟨hinvQ, hsyncQ, htlQ, hent_klQ, hcaQ, _⟩ :=
          k2a_mtf_pre_learn_inv hE hinvSw hmvSw hsyncSw htlSw hsw_mem hent_uip hshQ hstQ_eq
        obtain ⟨qf, ql, qs, qst, qp, qn, qsa, hstQ⟩ := hstQ_eq
        have hmvQ : stQ.max_v = E.mv32 := by rw [hstQ]; exact hmvSw
        have hnklQ : stQ.nkl = stF.nkl := by rw [hstQ, hsw_nkl]
        have hkl_eq_Q : stQ.kl = stSw.kl := by rw [hstQ]
        have hnkl_eq : stQ.nkl = stSw.nkl := by rw [hstQ]
        have hvals_Q : stQ.vals = stSw.vals := by rw [hstQ]
        have hnant_le_Q : stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat ≤ E.acap := by
          rw [hstQ]; exact hnant_le
        have hant_ok_Q : ∀ j < (stQ.hdrTail[3]?.getD 0#32).toNat,
            (stQ.arena[stQ.alen.toNat + j]?.getD 0#32).toNat < stQ.nc.toNat := by
          rw [hstQ]; exact hant_ok
        have hkl_lt : ∀ k < stQ.nkl.toNat, (stQ.kl[k]?.getD 0#32).toNat < 2 * stQ.nv.toNat := by
          intro k hk
          by_cases hk0 : k = 0
          · subst hk0
            have hk0' : (stQ.kl[0]?.getD 0#32).toNat = uip.toNat := by
              rw [hkl_eq_Q, hsw0]; rfl
            rw [hk0', show stQ.nv = ks.nv by rw [hstQ]; exact hpresSw.nv]
            exact huip_lt_k
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
            rw [hkl_eq_Q, show stQ.nv = stSw.nv by rw [hstQ]]
            exact (hsw_nt k hk1 (by rw [← hnkl_eq]; exact hk)).1
        have hretQ := k2a_ret_q_post hinvQ hsyncQ htlQ hpresSw ⟨qf, ql, qs, qst, qp, qn, qsa, hstQ⟩
        rw [← hnklQ]
        exact k2a_post_mtf_learn hAddTicks hBt hWatch hAssign hE hinvQ hmvQ hshQ hsyncQ htlQ
          hent_klQ hcaQ (hnklQ ▸ hnkl_pos) hnant_le_Q hant_ok_Q hkl_lt hkl_eq_Q hnkl_eq hsw0
          hsw_nt hpresSw.nv hpresSw.lvlArr hvals_Q hj_lt huip_lt_k huip_lvl_k hpresSw
          ⟨qf, ql, qs, qst, qp, qn, qsa, hstQ⟩ hretQ (kittenMem_to_k2Analyze hmQ) hQ

/-! ## 4. Main `Func.wp` Theorem for `kitten_analyze` -/

/-- FrameCalc `Func.wp` proof for `kitten_analyze`. -/
public theorem kitten_analyze_wp (Γ : Env)
    (hAnaCl : Γ.Has "kitten_analyze_clause" kittenAnalyzeClauseSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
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
        _ p20 p20_h _ _
        _ p28 p28_h _ hm0
      rw [p28_h, p20_h, p17_h, p16_h, k2a_hdr_set_init ks hsh.hdrTail_len] at hm0
      dsimp only
      rw [h21, h23, hptr_lv, hptr_rs, hptr_tr, hptr_fl, hptr_an, hptr_kl, hptr_co, hptr_cs,
        hptr_ar]
      let ks0 : KittenState :=
        { ks with nkl := 1#32, nana := 0#32, openCnt := 0#32, hdrTail := ks.hdrTail.set 3 0#32 }
      obtain ⟨hinv0, hpres0, htl0⟩ := k2a_init_anaInv hE hinv hmv hsync hlvl_pos hvdec
      have hm0' : (kittenMem E kPtr ks0 ⋆ R) _ := k2Analyze_to_kittenMem hm0
      refine wp_call_of_spec _ _
        (hAnaCl (kPtr, confl_cid, 0xFFFFFFFF#32, ()) _ _ _
          ⟨E, P, ks0, ks.trl_end.toNat, R,
            ⟨hE, hinv0, hconfl_lt, hvdec,
              by simpa only [ks0, kittenClauseLits, kittenClauseOff, kittenClauseSize] using
                k2a_init_clause_res hinv hsync hconfl_lt hconfl_fals,
              fun h => absurd rfl h⟩,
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
                                k2aPostSwapExpr E kPtr uip stF.nana nkl jlvl)
                              hE hmv hlvl_pos hinvF hsyncF hpresF htlF hBrk.nkl_pos hBrk.nkl_le
                              hkl_ntB hmf ?_
                            intro jlvl stSw m4 hj_lt _hj0_1 hinvSw hsyncSw hpresSw htlSw
                              hsw_nkl hsw_nana hsw_ana hsw_al hsw_ht hsw_ar hsw0 hsw_mem hsw_nt hm4
                            have hnant_sw : stSw.alen.toNat + (stSw.hdrTail[3]?.getD 0#32).toNat ≤
                                E.acap := by
                              rw [hsw_al, hsw_ht]; simpa [stF] using hBrk.nant_le
                            have hant_sw : ∀ j < (stSw.hdrTail[3]?.getD 0#32).toNat,
                                (stSw.arena[stSw.alen.toNat + j]?.getD 0#32).toNat <
                                  stSw.nc.toNat := by
                              rw [hsw_al, hsw_ht, hsw_ar, hpresSw.nc]
                              simpa [stF, hBrk.pres.nc] using hBrk.ant_ok
                            exact k2a_post_swap hAddTicks hBt hMtf hWatch hAssign hE hmv huip_lt_k
                              huip_lvl_k hent_uip hBrk.nkl_pos hj_lt hinvSw hsyncSw hpresSw htlSw
                              hsw_nkl hsw_nana hsw_ana hsw0 hsw_mem hsw_nt hnant_sw hant_sw hm4 hQ
          · rintro B L' ⟨idx_bv, st⟩ mL hB hL ⟨hinvL, hpresL, htlL, hentL, hmL⟩
            rw [Blocks.get_here]
            exact k2a_uip_loop_step hAnaCl hE hpres_k1.lvl hinvL hpresL htlL hentL hmL hB hL
          · intro B L' _hB hL
            exact wp_jump_state (proj := fun p : BitVec 32 × KittenState => (p.1, ()))
              (ks1.trl_end, ks1) rfl (hL (ks1.trl_end, ks1) m1
                ⟨by rw [hpres_k1.trl_end]; exact hinv1, hpres_k1, htl_k1,
                 by rw [hpres_k1.trl_end]; exact hent1, hm1A⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
