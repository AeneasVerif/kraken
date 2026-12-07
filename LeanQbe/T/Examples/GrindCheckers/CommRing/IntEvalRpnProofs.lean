/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntEvalLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CommRing.IntEvalRpnProofs`: Profile B RPN Loop & Hypothesis Loader WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_int_eval_rpn_wp`
* `crp_int_load_hyps_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. Pure Helpers for `crp_int_eval_rpn` and `crp_int_load_hyps` -/

private theorem int_getD_set_ite' (l : List (BitVec 64)) (i j : Nat) (v : BitVec 64)
    (hi : i < l.length) :
    (l.set i v).getD j 0#64 = if j = i then v else l.getD j 0#64 := by
  by_cases h : j = i
  · subst h; simp only [↓reduceIte]; exact bv64_getD_set_self l j v hi
  · simp only [h, ↓reduceIte]; exact bv64_getD_set_ne l i j v (Ne.symm h)

private theorem int_rpnLoopK_step_drop {α : Type} [Ring α] (ctx : Context α)
    (cs : List (BitVec 64)) (pc len : Nat) (hlt : pc < len) (hlen : len ≤ cs.length)
    (stk : List α) :
    rpnLoopK ctx (len - pc) (wordStream (cs.drop pc)) stk =
      rpnLoopK ctx (len - (pc + 1)) (wordStream (cs.drop (pc + 1)))
        (rpnStepK ctx (cs[pc]'(by omega)).toNat stk) := by
  rw [show len - pc = (len - (pc + 1)) + 1 by omega]
  change rpnLoopK ctx (len - (pc + 1)) (next64 (wordStream (cs.drop pc)))
      (rpnStepK ctx (low64 (wordStream (cs.drop pc))) stk) = _
  rw [List.drop_eq_getElem_cons (by omega : pc < cs.length),
    low64_wordStream_cons, next64_wordStream_cons]

private theorem int_load_hyp_post {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1 hdr' : List (BitVec 64)} {hi : Nat}
    (hh1L : hdr1.length = 2048) (hpL : pool.length = 3 * unit) (hp1L : pool1.length = 3 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (hbpL : bnPool.length = 4 * unit) (hbp1L : bnPool1.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hwf1 : IntStateWf unit hdr1 pool1 tm1 tc1 bnPool1)
    (hext1 : IntExtends hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1)
    (hhiLt : hi < 256) (hnh0 : (hdr.getD 3 0#64).toNat = hi)
    (hnh1 : hdr1.getD 3 0#64 = hdr.getD 3 0#64) (hns1 : hdr1.getD 4 0#64 = 0#64)
    (hsp1 : hdr1.getD 2 0#64 = 1#64)
    (hhdr' : hdr' = (((hdr1.set (256 + hi) (hdr1.getD 64 0#64)).set
      (512 + hi) (hdr1.getD 128 0#64)).set 2 0#64).set 3 (BitVec.ofNat 64 hi + 1#64)) :
    IntStateWf unit hdr' pool1 tm1 tc1 bnPool1 ∧ IntIdealSound hdr' pool1 tm1 tc1 bnPool1 ∧
    hdr'.getD 2 0#64 = 0#64 ∧ hdr'.getD 3 0#64 = BitVec.ofNat 64 hi + 1#64 ∧
    hdr'.getD 4 0#64 = 0#64 ∧
    (∀ h < hi, ∀ {α : Type} [CommRing α] (ctx : Context α),
      intHypDen ctx hdr' pool1 tm1 tc1 bnPool1 h = intHypDen ctx hdr pool tmon tcoef bnPool h) ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      intHypDen ctx hdr' pool1 tm1 tc1 bnPool1 hi = intStkDen ctx hdr1 pool1 tm1 tc1 bnPool1 0) :=
          by
  have ⟨hm1, hmU1, hp01, hb1, hbU1, htU1, _, _, _, htcV1, hstkWf1, hhypWf1, _⟩ := hwf1
  have hhi1 : (BitVec.ofNat 64 hi + 1#64).toNat = hi + 1 := by
    rw [bv64_add_toNat _ 1#64 (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  have hg : ∀ u, hdr'.getD u 0#64 = if u = 3 then BitVec.ofNat 64 hi + 1#64 else if u = 2 then 0#64
      else if u = 512 + hi then hdr1.getD 128 0#64 else if u = 256 + hi then hdr1.getD 64 0#64
      else hdr1.getD u 0#64 := fun u => by
    rw [hhdr']; repeat rw [int_getD_set_ite' _ _ _ _ (by simp only [List.length_set, hh1L]; omega)]
  have hgOth : ∀ u, u ≠ 2 ∧ u ≠ 3 ∧ u ≠ 256 + hi ∧ u ≠ 512 + hi →
      hdr'.getD u 0#64 = hdr1.getD u 0#64 := fun u h => by
    rw [hg]; simp only [h.1, h.2.1, h.2.2.1, h.2.2.2, ↓reduceIte]
  have hg0 := hgOth 0 (by omega); have hg1 := hgOth 1 (by omega); have hg7 := hgOth 7 (by omega)
  have hg2 : hdr'.getD 2 0#64 = 0#64 := by rw [hg]; simp
  have hg3 : hdr'.getD 3 0#64 = BitVec.ofNat 64 hi + 1#64 := by rw [hg]; simp
  have hg4 : hdr'.getD 4 0#64 = 0#64 := by rw [hgOth 4 (by omega), hns1]
  have hgHB : hdr'.getD (256 + hi) 0#64 = hdr1.getD 64 0#64 := by
    rw [hg]; simp [show 256 + hi ≠ 2 by omega, show 256 + hi ≠ 3 by omega]
  have hgHL : hdr'.getD (512 + hi) 0#64 = hdr1.getD 128 0#64 := by
    rw [hg]; simp [show 512 + hi ≠ 2 by omega, show 512 + hi ≠ 3 by omega]
  refine ⟨⟨by rw [hg0]; exact hm1, by rw [hg0]; exact hmU1, hp01, by rw [hg7]; exact hb1,
      by rw [hg7]; exact hbU1, by rw [hg1]; exact htU1, by rw [hg2]; simp,
      by rw [hg3, hhi1]; omega, by rw [hg4]; simp,
      fun k hk => by rw [hg0, hg7]; rw [hg1] at hk; exact htcV1 k hk,
      fun s hs => by rw [hg2] at hs; simp at hs,
      fun h hh => by
        rw [hg3, hhi1] at hh; rw [hg1]; by_cases hlt : h < hi
        · rw [hgOth (256 + h) (by omega), hgOth (512 + h) (by omega)]
          exact hhypWf1 h (by rw [hnh1, hnh0]; exact hlt)
        · have hhe : h = hi := by omega
          subst hhe; rw [hgHB, hgHL]; exact (hstkWf1 0 (by rw [hsp1]; decide)).1,
      fun t ht => by rw [hg4] at ht; simp at ht⟩,
    fun _ _ => ⟨fun s hs => by rw [hg2] at hs; simp at hs,
                fun t ht => by rw [hg4] at ht; simp at ht⟩,
    hg2, hg3, hg4, fun h hh {α} _ ctx => ?_,
    fun {α} _ ctx => by unfold intHypDen intStkDen; rw [hgHB, hgHL]⟩
  unfold intHypDen; rw [hgOth (256 + h) (by omega), hgOth (512 + h) (by omega)]
  exact intExtends_hypDen hwf hpL hp1L htmL htm1L htcL htc1L hbpL hbp1L hext1 hwf1 (by omega) ctx

private theorem int_denoteHypsStreamK_split {α : Type} [Ring α] (ctx : Context α) :
    ∀ (k : Nat) (r : Nat), denoteHypsStreamK ctx (k + 1) r ↔
      denoteHypsStreamK ctx k r ∧ denoteHeadExprK ctx (skipExprsK k r) = 0
  | 0, r => by
    change (denoteHeadExprK ctx r = 0 ∧ True) ↔ (True ∧ denoteHeadExprK ctx r = 0); exact and_comm
  | k + 1, r => by
    change (denoteHeadExprK ctx r = 0 ∧ denoteHypsStreamK ctx (k + 1) (skipOneExprK r)) ↔
      (denoteHeadExprK ctx r = 0 ∧ denoteHypsStreamK ctx k (skipOneExprK r)) ∧
      denoteHeadExprK ctx (skipExprsK k (skipOneExprK r)) = 0
    rw [int_denoteHypsStreamK_split ctx k (skipOneExprK r), and_assoc]

private theorem int_skipExprsK_succ_end :
    ∀ (k : Nat) (r : Nat), skipExprsK (k + 1) r = skipOneExprK (skipExprsK k r)
  | 0, _ => rfl
  | k + 1, r => int_skipExprsK_succ_end k (skipOneExprK r)

/-! ## 2. `crp_int_eval_rpn_wp` -/

private structure EvalRpnIter (unit : Nat) (len allow_cert : BitVec 64)
    (cs hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1 : List (BitVec 64))
    (pc : BitVec 64) : Prop where
  hwf1 : IntStateWf unit hdr1 pool1 tm1 tc1 bnPool1
  hideal1 : IntIdealSound hdr1 pool1 tm1 tc1 bnPool1
  hext1 : IntExtends hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1
  hrpn1 : allow_cert = 0#64 →
    hdr1.getD 4 0#64 = hdr.getD 4 0#64 ∧
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      rpnLoopK ctx (len.toNat - pc.toNat) (wordStream (cs.drop pc.toNat))
        (intStkList ctx hdr1 pool1 tm1 tc1 bnPool1 (hdr1.getD 2 0#64).toNat) =
      rpnLoopK ctx len.toNat (wordStream cs)
        (intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat)

/-- `crp_int_eval_rpn` satisfies `intEvalRpnSpec`. -/
public theorem crp_int_eval_rpn_wp (Γ : Env)
    (hStep : Γ.Has "crp_int_eval_step" intEvalStepSpec) :
    ∀ xs m Q X, intEvalRpnSpec xs m Q X → Func.wp Γ crp_int_eval_rpn_body xs m Q X := by
  rintro ⟨work, unit, code, len, allow_cert, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut, cs, R,
      hm, hlenLe, hcsLt, hwf, hideal, hQ⟩
  unfold Func.wp crp_int_eval_rpn_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (pc, ()) ml =>
          ∃ (hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1 bnOut1 : List (BitVec 64)),
            (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1
              bnPool1 bnA1 bnB1 bnOut1 ⋆ array64 code cs ⋆ R) ml ∧
            pc.toNat ≤ len.toNat ∧
            EvalRpnIter unit.toNat len allow_cert cs hdr pool tmon tcoef bnPool
              hdr1 pool1 tm1 tc1 bnPool1 pc)
        (fun (pc, ()) _ => len.toNat - pc.toNat)
        (fun J hJ => ?_) (fun J (pc, ()) ml hinv ih => ?_)
      · sym =>
          fsteps_nogrp
          tactic =>
            exact ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
              hm, Nat.zero_le _,
              ⟨hwf, hideal, intExtends_refl hdr pool tmon tcoef bnPool,
                fun _ => ⟨rfl, fun _ => by simp⟩⟩⟩
      · rcases hinv with ⟨hdr1, pool1, tm1, tc1, tmpM1, tmpC1, ix1, ix2_1, bnPool1, bnA1, bnB1,
          bnOut1, hml, hpcle, hiter⟩
        clear hm hwf hideal
        sym =>
          fstep; fstep
          · -- pc < len
            ftactic =>
              have hpclt : pc.toNat < len.toNat := hc
              have hidx : (pc * 8#64).toNat / 8 = pc.toNat := bv64_mul8_div8 pc (by omega)
              have hml' : (array64 code cs ⋆ (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1
                  tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1 bnOut1 ⋆ R)) ml := by framecalc
              clear hml
              have hidxLt : (pc * 8#64).toNat / 8 < cs.length := by rw [hidx]; omega
            fsteps_nogrp
            ftactic =>
              have hwm1 : (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1
                  bnPool1 bnA1 bnB1 bnOut1 ⋆ (array64 code cs ⋆ R)) ml := by framecalc using hml'
              have hwf1 := hiter.hwf1
              have hideal1 : IntIdealSound hdr1 pool1 tm1 tc1 bnPool1 := hiter.hideal1
              clear hml'
            fcall hStep using hwm1
            rename_i r hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b bnPool2 bnA2 bnB2 bnOut2
              mem2 hstepP
            fsteps_nogrp
            · tactic =>
                exact hQ 0#64 hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b bnPool2 bnA2 bnB2 bnOut2
                  mem2 (by framecalc) (fun h => absurd rfl h)
            · tactic =>
                have : (pc + 1).toNat = pc.toNat + 1 := bv64_add1_toNat pc (by omega)
                omega
            · tactic =>
                obtain ⟨hwf2, hideal2, hext2, hstk2⟩ := hstepP hc
                have hpc1 : (pc + 1).toNat = pc.toNat + 1 := bv64_add1_toNat pc (by omega)
                refine ⟨hdr2, pool2, tm2, tc2, tmpM2, tmpC2, ix2_a, ix2_b, bnPool2, bnA2, bnB2,
                  bnOut2, by framecalc, by omega,
                  ⟨hwf2, hideal2, intExtends_trans hiter.hext1 hext2, fun h0 =>
                    ⟨(hstk2 h0).1.trans (hiter.hrpn1 h0).1, fun ctx => ?_⟩⟩⟩
                rw [hpc1, (hstk2 h0).2 ctx]
                have hcsEq : cs[(pc * 8#64).toNat / 8]'hidxLt = cs[pc.toNat]'(by omega) := by
                  congr 1
                rw [hcsEq, ← int_rpnLoopK_step_drop ctx cs pc.toNat len.toNat hpclt hlenLe,
                  (hiter.hrpn1 h0).2 ctx]
          · -- pc == len
            fsteps_nogrp
            tactic =>
              have hpceq : pc.toNat = len.toNat := by omega
              refine hQ 1#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1 bnOut1
                ml hml fun _ =>
                ⟨hiter.hwf1, hiter.hideal1, hiter.hext1, fun h0 =>
                  ⟨(hiter.hrpn1 h0).1, fun ctx => ?_⟩⟩
              have h := (hiter.hrpn1 h0).2 ctx
              rw [hpceq, Nat.sub_self] at h
              exact h

/-! ## 3. `crp_int_load_hyps_wp` -/

private structure LoadHypsIter (unit : Nat) (ps hdr1 pool1 tm1 tc1 bnPool1 : List (BitVec 64))
    (pos hi : BitVec 64) : Prop where
  hwf1 : IntStateWf unit hdr1 pool1 tm1 tc1 bnPool1
  hideal1 : IntIdealSound hdr1 pool1 tm1 tc1 bnPool1
  hsp1 : hdr1.getD 2 0#64 = 0#64
  hnh1 : hdr1.getD 3 0#64 = hi
  hns1 : hdr1.getD 4 0#64 = 0#64
  hskip1 : skipExprsK hi.toNat (probBody (wordStream ps)) = wordStream (ps.drop pos.toNat)
  hhyps1 : ∀ {α : Type} [CommRing α] (ctx : Context α),
    denoteHypsStreamK ctx hi.toNat (probBody (wordStream ps)) →
    ∀ h < hi.toNat, intHypDen ctx hdr1 pool1 tm1 tc1 bnPool1 h = 0

/-- `crp_int_load_hyps` satisfies `intLoadHypsSpec`. -/
public theorem crp_int_load_hyps_wp (Γ : Env)
    (hEval : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec) :
    ∀ xs m Q X, intLoadHypsSpec xs m Q X → Func.wp Γ crp_int_load_hyps_body xs m Q X := by
  rintro ⟨prob, pwords, work, unit, m, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut, ps, R,
      hm, hpsL, hps58, hps2, hm256, hsp0, hnh0, hns0, hwf, hideal, hQ⟩
  unfold Func.wp crp_int_load_hyps_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (pos, hi, ()) ml =>
          ∃ (hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1 bnOut1 : List (BitVec 64)),
            (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1
              bnPool1 bnA1 bnB1 bnOut1 ⋆ array64 prob ps ⋆ R) ml ∧
            2 ≤ pos.toNat ∧ pos.toNat ≤ ps.length ∧ hi.toNat ≤ m.toNat ∧
            LoadHypsIter unit.toNat ps hdr1 pool1 tm1 tc1 bnPool1 pos hi)
        (fun (_, hi, ()) _ => m.toNat - hi.toNat)
        (fun J hJ => ?_) (fun J (pos, hi, ()) ml hinv ih => ?_)
      · sym =>
          fsteps_nogrp
          tactic =>
            exact ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
              hm, Nat.le_refl _, hps2, Nat.zero_le _,
              ⟨hwf, hideal, hsp0, hnh0, hns0, probBody_wordStream ps,
                fun _ _ _ hh => by simp at hh⟩⟩
      · rcases hinv with ⟨hdr1, pool1, tm1, tc1, tmpM1, tmpC1, ix1, ix2_1, bnPool1, bnA1, bnB1,
          bnOut1, hml, hpos2, hposLe, hhile, hiter⟩
        clear hm hwf hideal
        sym =>
          fstep; fstep
          · -- hi < m
            ftactic =>
              have hhilt : hi.toNat < m.toNat := hc
              have hml' : (array64 prob ps ⋆ (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1
                  tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1 bnOut1 ⋆ R)) ml := by framecalc
              clear hml
            fsteps_nogrp
            · tactic =>
                exact hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1 bnOut1
                  ml (by framecalc) (fun h => absurd rfl h)
            · tactic =>
                exact hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1 bnOut1
                  ml (by framecalc) (fun h => absurd rfl h)
            · ftactic =>
                rename_i _ hcPos
                have hposLt : pos.toNat < ps.length := by
                  change ¬pwords.toNat ≤ pos.toNat at hcPos; omega
                have hposIdx : (pos * 8#64).toNat / 8 = pos.toNat := bv64_mul8_div8 pos (by omega)
                have hposIdxLt : (pos * 8#64).toNat / 8 < ps.length := by rw [hposIdx]; exact hposLt
                generalize hliV : ps[(pos * 8#64).toNat / 8]'hposIdxLt = li at ⊢
                have hliEq : li = ps[pos.toNat]'hposLt := hliV.symm.trans (by congr 1)
                have hliFit : pos.toNat + 1 + li.toNat ≤ ps.length := by
                  have hidxM : pos.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
                      (pos * 8#64).toNat / 8 := by rw [BitVec.toNat_mul]; rfl
                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                  simp only [hidxM, hliV, h1] at hc; omega
                have hsplit := array64_split prob ps (pos.toNat + 1) (by omega) (by omega)
                have hptrEq : prob + (pos + 1#64) * 8#64 =
                    prob + BitVec.ofNat 64 (8 * (pos.toNat + 1)) := by
                  congr 1; apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul,
                    bv64_add_toNat pos 1#64
                      (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega),
                    show (1#64 : BitVec 64).toNat = 1 from rfl,
                    show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                have hwmE : (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1
                    bnPool1 bnA1 bnB1 bnOut1 ⋆
                    array64 (prob + (pos + 1#64) * 8#64) (ps.drop (pos.toNat + 1)) ⋆
                    (array64 prob (ps.take (pos.toNat + 1)) ⋆ R)) ml := by
                  rw [hptrEq]; have hml2 := hml'; rw [hsplit] at hml2; framecalc using hml2
                have hliLe : li.toNat ≤ (ps.drop (pos.toNat + 1)).length := by simp; omega
                have hdropLt : (ps.drop (pos.toNat + 1)).length < 2 ^ 59 := by simp; omega
                have hwf1 := hiter.hwf1
                have hideal1 : IntIdealSound hdr1 pool1 tm1 tc1 bnPool1 := hiter.hideal1
                obtain ⟨_, hp1L, htm1L, htc1L, hbp1L, _, _, _, _, _⟩ :=
                  intWorkMem_split_hdr (by framecalc using hml' :
                    (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1
                      bnPool1 bnA1 bnB1 bnOut1 ⋆ (array64 prob ps ⋆ R)) ml)
                clear hml'
              fcall hEval using hwmE
              rename_i r hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b bnPool2 bnA2 bnB2 bnOut2
                mem2 hevalP
              ftactic =>
                have hml2 : (IntWorkMem work unit.toNat hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a
                    ix2_b bnPool2 bnA2 bnB2 bnOut2 ⋆ array64 prob ps ⋆ R) mem2 := by
                  rw [hsplit]; rw [hptrEq] at hm; framecalc using hm
                clear hm hwmE hwf1 hideal1
              fsteps_nogrp
              · tactic =>
                  exact hQ 0#64 hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b bnPool2 bnA2 bnB2
                    bnOut2 mem2 hml2 (fun h => absurd rfl h)
              · ftactic =>
                  obtain ⟨hwf2, _, hext2, hstk2⟩ := hevalP hc
                  obtain ⟨hh2L, hp2L, htm2L, htc2L, hbp2L, _, _, Rh2, hsepH2, hreH2⟩ :=
                    intWorkMem_split_hdr (by rw [sep_assoc] at hml2; exact hml2)
                  have hhiB : ((256#64 + hi) * 8#64).toNat / 8 = 256 + hi.toNat := by
                    rw [bv64_add_mul8_div8 256#64 hi
                      (by rw [show (256#64 : BitVec 64).toNat = 256 from rfl]; omega)]; rfl
                  have hhiL : ((512#64 + hi) * 8#64).toNat / 8 = 512 + hi.toNat := by
                    rw [bv64_add_mul8_div8 512#64 hi
                      (by rw [show (512#64 : BitVec 64).toNat = 512 from rfl]; omega)]; rfl
                  have hhiBLt : ((256#64 + hi) * 8#64).toNat / 8 < hdr2.length := by
                    rw [hhiB]; omega
                  have hhiLLt : ((512#64 + hi) * 8#64).toNat / 8 < hdr2.length := by
                    rw [hhiL]; omega
                  clear hml2 hevalP hc
                fsteps_nogrp
                · tactic =>
                    have hwm2 := hreH2 hdr2 mem2 hh2L hsepH2; rw [← sep_assoc] at hwm2
                    exact hQ 0#64 hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b bnPool2 bnA2 bnB2
                      bnOut2 mem2 hwm2 (fun h => absurd rfl h)
                · tactic =>
                    have : (hi + 1).toNat = hi.toNat + 1 := bv64_add1_toNat hi (by omega)
                    omega
                · tactic =>
                    rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ m3 pk4 hpk4 _ hm3
                    have hsp2 : hdr2.getD 2 0#64 = 1#64 := by
                      rw [← bv64_getElem_getD0 hdr2 (by omega : 16 / 8 < hdr2.length) rfl]
                      exact hc
                    have hnh2 : hdr2.getD 3 0#64 = hdr1.getD 3 0#64 := hext2.2.2.2.2.2.2.2.1
                    have hns2 : hdr2.getD 4 0#64 = 0#64 := (hstk2 rfl).1.trans hiter.hns1
                    have hpk1' : pk1 = hdr2.set (256 + hi.toNat) (hdr2.getD 64 0#64) := by
                      rw [hpk1, hhiB, bv64_getElem_getD0 hdr2 (by omega) rfl]
                    have hpk2' : pk2 = pk1.set (512 + hi.toNat) (hdr2.getD 128 0#64) := by
                      rw [hpk2, hhiL, bv64_getElem_getD0 pk1 (by rw [hpk1']; simp [hh2L]) rfl,
                        hpk1', bv64_getD_set_ne _ _ _ _ (by omega)]
                    have hpk4' : pk4 = (((hdr2.set (256 + hi.toNat) (hdr2.getD 64 0#64)).set
                        (512 + hi.toNat) (hdr2.getD 128 0#64)).set 2 0#64).set
                        3 (BitVec.ofNat 64 hi.toNat + 1#64) := by
                      rw [hpk4, hpk3, hpk2', hpk1', BitVec.ofNat_toNat]; rfl
                    have hwm3 := hreH2 pk4 m3 (by rw [hpk4']; simp [hh2L]) hm3
                    rw [← sep_assoc] at hwm3
                    have hpost := int_load_hyp_post hh2L hp1L hp2L htm1L htc1L htm2L htc2L
                      hbp1L hbp2L hiter.hwf1 hwf2 hext2 (by omega) (by rw [hiter.hnh1])
                      hnh2 hns2 hsp2 hpk4'
                    have hposNew : (pos + 1 + li).toNat = pos.toNat + 1 + li.toNat := by
                      rw [bv64_add_toNat _ li (by rw [bv64_add1_toNat pos (by omega)]; omega),
                        bv64_add1_toNat pos (by omega)]
                    have hhiNew : (hi + 1).toNat = hi.toNat + 1 := bv64_add1_toNat hi (by omega)
                    refine ⟨pk4, pool2, tm2, tc2, tmpM2, tmpC2, ix2_a, ix2_b, bnPool2, bnA2, bnB2,
                      bnOut2, hwm3, by omega, by omega, by omega,
                      ⟨hpost.1, hpost.2.1, hpost.2.2.1,
                        by rw [hpost.2.2.2.1, BitVec.ofNat_toNat]; rfl, hpost.2.2.2.2.1, ?_,
                        fun ctx hhyps h hh => ?_⟩⟩
                    · rw [hhiNew, int_skipExprsK_succ_end, hiter.hskip1,
                        skipOneExprK_wordStream ps pos.toNat hposLt, ← hliEq, hposNew]
                    · rw [hhiNew] at hhyps hh; rw [int_denoteHypsStreamK_split] at hhyps
                      by_cases hlt : h < hi.toNat
                      · rw [hpost.2.2.2.2.2.1 h hlt ctx]; exact hiter.hhyps1 ctx hhyps.1 h hlt
                      · have hhe : h = hi.toNat := by omega
                        subst hhe; rw [hpost.2.2.2.2.2.2 ctx]
                        have hs := (hstk2 rfl).2 ctx; rw [hsp2, hiter.hsp1] at hs
                        simp only [show (1#64 : BitVec 64).toNat = 1 from rfl,
                          show (0#64 : BitVec 64).toNat = 0 from rfl, intStkList] at hs
                        have hhead : intStkDen ctx hdr2 pool2 tm2 tc2 bnPool2 0 =
                            denoteExprK ctx li.toNat (wordStream (ps.drop (pos.toNat + 1))) := by
                          unfold denoteExprK; rw [← hs]
                        rw [hhead, hliEq, ← denoteHeadExprK_wordStream ctx ps pos.toNat hposLt,
                          ← hiter.hskip1]
                        exact hhyps.2
          · -- hi == m -> return pos
            fsteps_nogrp
            tactic =>
              have hhieq : hi.toNat = m.toNat := by omega
              have hhiEqBV : hi = m := BitVec.eq_of_toNat_eq hhieq
              refine hQ pos hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1 bnOut1
                ml hml fun _ =>
                ⟨hposLe, hiter.hwf1, hiter.hideal1, hiter.hsp1, by rw [hiter.hnh1, hhiEqBV],
                  by rw [← hhieq]; exact hiter.hskip1,
                  fun ctx hhyps h hh => hiter.hhyps1 ctx (by rw [hhieq]; exact hhyps) h (by omega)⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
