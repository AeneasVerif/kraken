/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_and
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.MatchHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc V2 WP Proof of `kissat_congruence_match_and`
(`Proofs.Congruence.kissat_congruence_match_and`)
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
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private theorem ma_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h congMatchAndArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i32) h.repr vs.repr ⋆
        array (t := i8) h.values vs.values ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i8) h.lit_mark vs.lit_mark) := by
  simp only [congMatchAndArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem ma_arrSet_upd (h : FullHdr) (vs : ArrVals)
    (repr' : List (BitVec 32)) (lm' : List (BitVec 8)) :
    ArrSet h congMatchAndArrs ((vs.set .repr repr').set .lit_mark lm') =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i32) h.repr repr' ⋆
        array (t := i8) h.values vs.values ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i8) h.lit_mark lm') := by
  rw [ma_arrSet_eq]; rfl

private abbrev maHeap (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (repr' : List (BitVec 32)) (lm' : List (BitVec 8)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
    array (t := i32) h.repr repr' ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i8) h.lit_mark lm') ⋆ R

private def maLoop1Inv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (ua : BitVec 32)
    (R : Mem 64 → Prop) : Tup Val [i32, i32] → Mem 64 → Prop
  | (marked, k, _), m1 =>
    k.toNat ≤ ua.toNat ∧ marked.toNat ≤ k.toNat ∧
    ∃ lm1 : List (BitVec 8),
      lm1.length = 2 * h.max_vars.toNat ∧
      (∀ x, x < 2 * h.max_vars.toNat → lm1[x]?.getD 0#8 = 0#8 ∨ lm1[x]?.getD 0#8 = 1#8) ∧
      (∀ x, lm1[x]?.getD 0#8 ≠ 0#8 →
        ∃ p, p < k.toNat ∧ (vs.tmp_lits[p]?.getD 0#32).toNat = x ∧ x < 2 * h.cur_vars.toNat) ∧
      (∀ p, p < k.toNat → (vs.tmp_lits[p]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        lm1[(vs.tmp_lits[p]?.getD 0#32).toNat]?.getD 0#8 = 1#8) ∧
      mhLmCount lm1 (2 * h.cur_vars.toNat) 1#8 = marked.toNat ∧
      maHeap h hp vs vs.repr lm1 R m1

private def maLoop2Inv (F_cur : List (List Nat)) (h : FullHdr) (hp : BitVec 64)
    (vs : ArrVals) (scr0 : List (BitVec 32)) (ent ua marked mword : BitVec 32)
    (R : Mem 64 → Prop) : Tup Val [i32, i32] → Mem 64 → Prop
  | (cnt, j, _), mc =>
    cnt.toNat ≤ marked.toNat ∧ j.toNat ≤ congGateArity mword ∧
    ∃ (repr2 : List (BitVec 32)) (lm2 : List (BitVec 8)),
      repr2.length = 2 * h.max_vars.toNat ∧ lm2.length = 2 * h.max_vars.toNat ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) repr2 ∧
      mhLmCount lm2 (2 * h.cur_vars.toNat) 1#8 + cnt.toNat = marked.toNat ∧
      (∀ x, x < 2 * h.max_vars.toNat →
        lm2[x]?.getD 0#8 = 0#8 ∨ lm2[x]?.getD 0#8 = 1#8 ∨ lm2[x]?.getD 0#8 = 2#8) ∧
      (∀ x, lm2[x]?.getD 0#8 ≠ 0#8 →
        ∃ k, k < ua.toNat ∧ (vs.tmp_lits[k]?.getD 0#32).toNat = x) ∧
      (∀ k, k < ua.toNat → (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        (lm2[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
         lm2[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 2#8)) ∧
      (∀ idx, idx < j.toNat → ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
        evalLitVal α (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat = true ∨
        ∃ k, k < ua.toNat ∧ LitEquiv (cnfOfClauses F_cur)
          (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat (vs.tmp_lits[k]?.getD 0#32).toNat) ∧
      (∀ x, x < 2 * h.cur_vars.toNat → lm2[x]?.getD 0#8 = 2#8 →
        ∃ idx, idx < congGateArity mword ∧ LitEquiv (cnfOfClauses F_cur)
          (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat x) ∧
      maHeap h hp vs repr2 lm2 R mc

private def maLoop2Post (F_cur : List (List Nat)) (h : FullHdr) (hp : BitVec 64)
    (vs : ArrVals) (scr0 : List (BitVec 32)) (ent ua marked mword : BitVec 32)
    (R : Mem 64 → Prop) : Tup Val [.bool, i32, i32] → Mem 64 → Prop
  | (ok, cnt, _), mc =>
    ∃ (repr2 : List (BitVec 32)) (lm2 : List (BitVec 8)),
      repr2.length = 2 * h.max_vars.toNat ∧ lm2.length = 2 * h.max_vars.toNat ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) repr2 ∧
      (∀ x, lm2[x]?.getD 0#8 ≠ 0#8 →
        ∃ k, k < ua.toNat ∧ (vs.tmp_lits[k]?.getD 0#32).toNat = x) ∧
      (ok = true →
        mhLmCount lm2 (2 * h.cur_vars.toNat) 1#8 + cnt.toNat = marked.toNat ∧
        (∀ idx, idx < congGateArity mword → ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
          evalLitVal α (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat = true ∨
          ∃ k, k < ua.toNat ∧ LitEquiv (cnfOfClauses F_cur)
            (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat (vs.tmp_lits[k]?.getD 0#32).toNat) ∧
        (∀ x, x < 2 * h.cur_vars.toNat → lm2[x]?.getD 0#8 = 2#8 →
          ∃ idx, idx < congGateArity mword ∧ LitEquiv (cnfOfClauses F_cur)
            (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat x) ∧
        (∀ k, k < ua.toNat → (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
          (lm2[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
           lm2[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 2#8))) ∧
      maHeap h hp vs repr2 lm2 R mc

private theorem ma_loop1_mark_step {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {ua marked k : BitVec 32} {R : Mem 64 → Prop} {lm1 : List (BitVec 8)} {m' : Mem 64}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hk_lt : k.toNat < ua.toNat)
    (_hua_le : ua.toNat ≤ h.cur_vars.toNat) (hlml1 : lm1.length = 2 * h.max_vars.toNat)
    (hk_tl : k.toNat < vs.tmp_lits.length)
    (hl_lt : vs.tmp_lits[k.toNat].toNat < 2 * h.cur_vars.toNat)
    (hl0_raw : lm1[vs.tmp_lits[k.toNat].toNat]'(by omega) = 0#8)
    (hcnt1 : mhLmCount lm1 (2 * h.cur_vars.toNat) 1#8 = marked.toNat)
    (hdom1 : ∀ x, x < 2 * h.max_vars.toNat → lm1[x]?.getD 0#8 = 0#8 ∨ lm1[x]?.getD 0#8 = 1#8)
    (hnz1 : ∀ x, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ p, p < k.toNat ∧ (vs.tmp_lits[p]?.getD 0#32).toNat = x ∧ x < 2 * h.cur_vars.toNat)
    (htmp1 : ∀ p, p < k.toNat → (vs.tmp_lits[p]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      lm1[(vs.tmp_lits[p]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hmr_le : marked.toNat ≤ k.toNat)
    (hm' : maHeap h hp vs vs.repr (lm1.set vs.tmp_lits[k.toNat].toNat 1#8) R m') :
    (marked + 1#32).toNat ≤ k.toNat + 1 ∧
    maLoop1Inv h hp vs ua R (marked + 1#32, k + 1#32, ()) m' := by
  have hl0 : lm1[vs.tmp_lits[k.toNat].toNat]?.getD 0#8 = 0#8 := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hl0_raw
  have hstep := mh_andMatch_loop1_mark_inv hlml1 hcv_le (by omega) hl_lt
    (by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]) hl0 hcnt1 hdom1 hnz1 htmp1
  refine ⟨by bv_omega, by bv_omega, by bv_omega, lm1.set vs.tmp_lits[k.toNat].toNat 1#8,
    by simp [hlml1], hstep.1, ?_, ?_, ?_, hm'⟩
  · intro x hx; obtain ⟨p, hp, hpx⟩ := hstep.2.1 x hx; exact ⟨p, by bv_omega, hpx⟩
  · intro p hp; exact hstep.2.2.1 p (by bv_omega)
  · rw [hstep.2.2.2]; bv_omega

private theorem ma_loop1_nomark_step {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {ua marked k : BitVec 32} {R : Mem 64 → Prop} {lm1 : List (BitVec 8)} {m' : Mem 64}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hk_lt : k.toNat < ua.toNat)
    (_hua_le : ua.toNat ≤ h.cur_vars.toNat) (hlml1 : lm1.length = 2 * h.max_vars.toNat)
    (hk_tl : k.toNat < vs.tmp_lits.length)
    (hl_lt : vs.tmp_lits[k.toNat].toNat < 2 * h.cur_vars.toNat)
    (hne0 : lm1[vs.tmp_lits[k.toNat].toNat]'(by omega) ≠ 0#8)
    (hcnt1 : mhLmCount lm1 (2 * h.cur_vars.toNat) 1#8 = marked.toNat)
    (hdom1 : ∀ x, x < 2 * h.max_vars.toNat → lm1[x]?.getD 0#8 = 0#8 ∨ lm1[x]?.getD 0#8 = 1#8)
    (hnz1 : ∀ x, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ p, p < k.toNat ∧ (vs.tmp_lits[p]?.getD 0#32).toNat = x ∧ x < 2 * h.cur_vars.toNat)
    (htmp1 : ∀ p, p < k.toNat → (vs.tmp_lits[p]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      lm1[(vs.tmp_lits[p]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hmr_le : marked.toNat ≤ k.toNat) (hm' : maHeap h hp vs vs.repr lm1 R m') :
    marked.toNat ≤ k.toNat + 1 ∧ maLoop1Inv h hp vs ua R (marked, k + 1#32, ()) m' := by
  refine ⟨by omega, by bv_omega, by bv_omega, lm1, hlml1, hdom1, ?_, ?_, hcnt1, hm'⟩
  · intro x hx; obtain ⟨p, hp, hpx⟩ := hnz1 x hx; exact ⟨p, by bv_omega, hpx⟩
  · intro p hp
    by_cases hpk : p = k.toNat
    · subst p
      refine ⟨by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hl_lt, ?_⟩
      have hlm_lt : vs.tmp_lits[k.toNat].toNat < lm1.length := by omega
      rcases hdom1 vs.tmp_lits[k.toNat].toNat (by omega) with h0 | h1
      · rw [List.getElem?_eq_getElem hlm_lt, Option.getD_some] at h0
        exact absurd h0 hne0
      · rw [List.getElem?_eq_getElem hlm_lt, Option.getD_some] at h1
        rw [List.getElem?_eq_getElem hk_tl, Option.getD_some,
          List.getElem?_eq_getElem hlm_lt, Option.getD_some]
        exact h1
    · exact htmp1 p (by bv_omega)

public theorem kissat_congruence_match_and_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec) :
    ∀ a m Q X, congMatchAndSpec a m Q X →
      Func.wp Γ kissat_congruence_match_and_body a m Q X := by
  rintro ⟨hp, ent, ua, ⟨⟩⟩ m0 Q X ⟨maxA, F_cur, h, vs, scr0, g_len, R,
    hmaxA, hmx, hcv_le, hsc_bd, hlen, hvals, hlm_clr, hrepr, hg_le, hscr_eq, hgat, htag,
    hua_le, hm0, hQ⟩
  unfold dimacsBound at hmx hsc_bd
  unfold congAndArityMax at hmaxA
  obtain ⟨lhs, mword, hlhs, hmword, hlhs_lt, hge_g, har_le_cv, har_le_max, har_ge2,
    hscr_len, hrhs, hand⟩ := mh_andMatch_gate_facts hgat htag
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hrl : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have htl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hlml : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hmword_buf : vs.scratch_buf[ent.toNat + 1]'(by omega) = mword := by
    have h := hscr_eq (ent.toNat + 1) (by omega)
    rw [List.getElem?_eq_getElem (by omega), hmword, Option.some_inj] at h
    exact h
  have hfail : ∀ repr' lm' m', repr'.length = 2 * h.max_vars.toNat →
      lm'.length = 2 * h.max_vars.toNat → CongLitMarksClear h.max_vars.toNat lm' →
      CongReprInv F_cur (2 * h.cur_vars.toNat) repr' →
      maHeap h hp vs repr' lm' R m' → Q (false, ()) m' := by
    intro repr' lm' m' hr' hl' hclr' hrep' hm'
    exact hQ false repr' lm' m' hr' hl' hclr' hrep' (by simp)
      (by rw [ma_arrSet_upd]; exact hm')
  rw [ma_arrSet_eq] at hm0
  unfold Func.wp kissat_congruence_match_and_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hfail vs.repr vs.lit_mark m0 hrl hlml hlm_clr hrepr hm0
    · ftactic => exact hfail vs.repr vs.lit_mark m0 hrl hlml hlm_clr hrepr hm0
    · ftactic =>
        refine wp_join_group (ts := [i32])
          (fun (ea_bv, ()) m => ea_bv.toNat = congGateArity mword ∧ m = m0) ?_ ?_
        · rintro _ ⟨ea_bv, ⟨⟩⟩ mj ⟨hea_eq, rfl⟩
          have hua_ge2 : 2 ≤ ua.toNat := by bv_omega
          have hua_le_max : ua.toNat ≤ congAndArityMax := by
            unfold congAndArityMax; bv_omega
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_loop_inv (ts := [i32, i32]) (maLoop1Inv h hp vs ua R)
                (fun (_, k, _) _ => ua.toNat - k.toNat)
                (fun J1 hJ1 => by
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨Nat.zero_le _, Nat.zero_le _, vs.lit_mark,
                        hlml, fun x hx => Or.inl (hlm_clr x hx),
                        fun x hx => by
                          by_cases hlt : x < 2 * h.max_vars.toNat
                          · exact absurd (hlm_clr x hlt) hx
                          · rw [List.getElem?_eq_none (by omega)] at hx
                            exact absurd hx (by decide),
                        fun _ hp => absurd hp (Nat.not_lt_zero _), ?_, hm0⟩
                      unfold mhLmCount
                      rw [show BitVec.toNat (0 : BitVec 32) = 0 from rfl, List.countP_eq_zero]
                      intro x hx; rw [List.mem_range] at hx
                      rw [hlm_clr x (by omega)]; decide)
                (fun J1 ⟨marked, k, _⟩ ml ⟨hk_le, hmr_le, lm1, hlml1, hdom1, hnz1,
                    htmp1, hcnt1, hml⟩ ih1 => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hk_lt : k.toNat < ua.toNat := by bv_omega
                        have hoob : 2 * h.cur_vars.toNat ≤ vs.tmp_lits[k.toNat].toNat := by
                          bv_omega
                        refine wp_loop_inv (ts := [i32])
                          (fun (c, ()) mc => c.toNat ≤ k.toNat ∧ ∃ lmc : List (BitVec 8),
                            lmc.length = 2 * h.max_vars.toNat ∧
                            (∀ y, lmc[y]?.getD 0#8 ≠ 0#8 →
                              ∃ p, c.toNat ≤ p ∧ p < k.toNat ∧
                                (vs.tmp_lits[p]?.getD 0#32).toNat = y ∧
                                y < 2 * h.cur_vars.toNat) ∧
                            (∀ p, c.toNat ≤ p → p < k.toNat →
                              (vs.tmp_lits[p]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                            maHeap h hp vs vs.repr lmc R mc)
                          (fun (c, ()) _ => k.toNat - c.toNat)
                          (fun Jc hJc => by
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact ⟨Nat.zero_le _, lm1, hlml1, fun y hy => by
                                  obtain ⟨p, hp, hpy, hyl⟩ := hnz1 y hy
                                  exact ⟨p, Nat.zero_le _, hp, hpy, hyl⟩,
                                  fun p _ hp => (htmp1 p hp).1, hml⟩)
                          (fun Jc ⟨c, ()⟩ mc ⟨hc_le, lmc, hlmlc, hnzc, hltc, hmc⟩ ihc => by
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hc_lt : c.toNat < k.toNat := by bv_omega
                                  have hval_lt : (vs.tmp_lits[c.toNat]' (by omega)).toNat <
                                      2 * h.cur_vars.toNat := by
                                    have q := hltc c.toNat (Nat.le_refl _) hc_lt
                                    rwa [List.getElem?_eq_getElem (by omega),
                                      Option.getD_some] at q
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => bv_omega
                                    · ftactic =>
                                        refine ⟨by bv_omega,
                                          lmc.set vs.tmp_lits[c.toNat].toNat 0#8,
                                          by simp [hlmlc], fun y hy => ?_,
                                          fun p hp1 hp2 => hltc p (by bv_omega) hp2, ?_⟩
                                        · have hc_tl : c.toNat < vs.tmp_lits.length := by omega
                                          have hy' : (lmc.set (vs.tmp_lits[c.toNat]?.getD
                                              0#32).toNat 0#8)[y]?.getD 0#8 ≠ 0#8 := by
                                            rw [List.getElem?_eq_getElem hc_tl,
                                              Option.getD_some]; exact hy
                                          obtain ⟨p, hp1, hp2, hpy, _⟩ := mh_clear_lm_nz_step
                                            hc_lt (by rw [List.getElem?_eq_getElem hc_tl,
                                              Option.getD_some]; omega)
                                            (fun z hz => by
                                              obtain ⟨q, hq1, hq2, hqz, hzl⟩ := hnzc z hz
                                              exact ⟨q, hq1, hq2, hqz, by omega⟩) hy'
                                          have hlt_p := hltc p (by omega) hp2
                                          rw [hpy] at hlt_p
                                          exact ⟨p, by bv_omega, hp2, hpy, hlt_p⟩
                                        · framecalc
                              · ftactic =>
                                  have hc_eq : c.toNat = k.toNat := by bv_omega
                                  rw [hc_eq] at hnzc
                                  have hclr := mh_congLitMarksClear_of_clear (mv :=
                                    h.max_vars.toNat) fun y hy => by
                                    obtain ⟨p, hp1, hp2, _, hyl⟩ := hnzc y hy
                                    exact ⟨p, hp1, hp2, by omega⟩
                                  exact hfail vs.repr lmc mc hrl hlmlc hclr hrepr hmc)
                    · ftactic =>
                        have hk_lt : k.toNat < ua.toNat := by bv_omega
                        have hl_lt : vs.tmp_lits[k.toNat].toNat < 2 * h.cur_vars.toNat := by
                          bv_omega
                        refine wp_join_group (ts := [i32])
                          (fun (mk_out, ()) m' => mk_out.toNat ≤ k.toNat + 1 ∧
                            maLoop1Inv h hp vs ua R (mk_out, k + 1#32, ()) m') ?_ ?_
                        · rintro _ ⟨mk_out, _⟩ m' ⟨hmk_le, hinv_nxt⟩
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            · ftactic => bv_omega
                            · ftactic => exact hinv_nxt
                        · intro Jm hJm
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hl0_raw : lm1[vs.tmp_lits[k.toNat].toNat]'(by omega) =
                                    0#8 := by bv_omega
                                exact ma_loop1_mark_step hcv_le hk_lt hua_le hlml1 (by omega)
                                  hl_lt hl0_raw hcnt1 hdom1 hnz1 htmp1 hmr_le
                                  (by dsimp only [maHeap]; framecalc)
                            · ftactic =>
                                have hne0 : lm1[vs.tmp_lits[k.toNat].toNat]'(by omega) ≠
                                    0#8 := by bv_omega
                                exact ma_loop1_nomark_step hcv_le hk_lt hua_le hlml1 (by omega)
                                  hl_lt hne0 hcnt1 hdom1 hnz1 htmp1 hmr_le hml
                    · ftactic =>
                        have hk_eq : k.toNat = ua.toNat := by bv_omega
                        rw [hk_eq] at hmr_le hnz1 htmp1
                        refine wp_join_group (ts := [.bool, i32, i32])
                          (maLoop2Post F_cur h hp vs scr0 ent ua marked mword R) ?_ ?_
                        · rintro _ ⟨ok, cnt, _⟩ mp ⟨repr2, lm2, hrl2, hlml2, hrepr2, hnz2,
                              hok2, hmp⟩
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_loop_inv (ts := [i32])
                                (fun (kc, _) m3 => kc.toNat ≤ ua.toNat ∧
                                  ∃ lm3 : List (BitVec 8), lm3.length = 2 * h.max_vars.toNat ∧
                                    (∀ y, lm3[y]?.getD 0#8 ≠ 0#8 →
                                      ∃ p, kc.toNat ≤ p ∧ p < ua.toNat ∧
                                        (vs.tmp_lits[p]?.getD 0#32).toNat = y ∧
                                        y < 2 * h.cur_vars.toNat) ∧
                                    maHeap h hp vs repr2 lm3 R m3)
                                (fun (kc, _) _ => ua.toNat - kc.toNat) ?_ ?_
                              · intro J3 hJ3
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact ⟨Nat.zero_le _, lm2, hlml2, fun y hy => by
                                      obtain ⟨q, hq1, hq2⟩ := hnz2 y hy
                                      exact ⟨q, Nat.zero_le _, hq1, hq2, by
                                        rw [← hq2]; exact (htmp1 q hq1).1⟩, hmp⟩
                              · rintro J3 ⟨kc, _⟩ m3 ⟨hkc_le, lm3, hlml3, hnz3, hmk3⟩ ih3
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hkc_lt : kc.toNat < ua.toNat := by bv_omega
                                      have hval_lt : (vs.tmp_lits[kc.toNat]' (by omega)).toNat <
                                          2 * h.cur_vars.toNat := by
                                        have q := (htmp1 kc.toNat hkc_lt).1
                                        rwa [List.getElem?_eq_getElem (by omega),
                                          Option.getD_some] at q
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => bv_omega
                                        · ftactic =>
                                            refine ⟨by bv_omega,
                                              lm3.set vs.tmp_lits[kc.toNat].toNat 0#8,
                                              by simp [hlml3], fun y hy => ?_, ?_⟩
                                            · have hkc_tl : kc.toNat < vs.tmp_lits.length :=
                                                by omega
                                              have hy' : (lm3.set (vs.tmp_lits[kc.toNat]?.getD
                                                  0#32).toNat 0#8)[y]?.getD 0#8 ≠ 0#8 := by
                                                rw [List.getElem?_eq_getElem hkc_tl,
                                                  Option.getD_some]; exact hy
                                              obtain ⟨p, hp1, hp2, hpy, _⟩ :=
                                                mh_clear_lm_nz_step hkc_lt
                                                  (by rw [List.getElem?_eq_getElem hkc_tl,
                                                    Option.getD_some]; omega)
                                                  (fun z hz => by
                                                    obtain ⟨q, hq1, hq2, hqz, hzl⟩ := hnz3 z hz
                                                    exact ⟨q, hq1, hq2, hqz, by omega⟩) hy'
                                              exact ⟨p, by bv_omega, hp2, hpy,
                                                (htmp1 p hp2).1 |> fun hlt => hpy ▸ hlt⟩
                                            · framecalc
                                  · ftactic =>
                                      have hkc_eq : kc.toNat = ua.toNat := by bv_omega
                                      rw [hkc_eq] at hnz3
                                      have hclr3 := mh_congLitMarksClear_of_clear (mv :=
                                        h.max_vars.toNat) fun y hy => by
                                        obtain ⟨p, hp1, hp2, _, _⟩ := hnz3 y hy
                                        exact ⟨p, hp1, hp2, by omega⟩
                                      refine wp_join_group (ts := [.bool])
                                        (fun (res, _) m' => m' = m3 ∧
                                          (res = true → ok = true ∧ cnt = marked)) ?_ ?_
                                      · rintro _ ⟨res, _⟩ m' ⟨rfl, hres⟩
                                        rw [Blocks.get_here]
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            cases res
                                            · exact hfail repr2 lm3 m' hrl2 hlml3 hclr3 hrepr2 hmk3
                                            · obtain ⟨hok_t, hcnt_t⟩ := hres rfl
                                              obtain ⟨hcnt_m, hclosed, h2_rev, htmp2_ok⟩ :=
                                                hok2 hok_t
                                              have hsound := mh_andMatch_sound_post hcnt_m
                                                (by rw [hcnt_t]) hand hscr_len hclosed h2_rev
                                                htmp2_ok
                                              exact hQ true repr2 lm3 m' hrl2 hlml3 hclr3 hrepr2
                                                (fun _ => ⟨hua_ge2, hua_le_max, fun α hα => by
                                                  rw [hlhs, Option.getD_some]
                                                  exact hsound α hα⟩)
                                                (by rw [ma_arrSet_upd]; exact hmk3)
                                      · intro Jres hJres
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              exact ⟨rfl, fun _ =>
                                                ⟨by assumption, by assumption⟩⟩
                                          · ftactic => exact ⟨rfl, fun hf => absurd hf (by decide)⟩
                                          · ftactic => exact ⟨rfl, fun hf => absurd hf (by decide)⟩
                        · intro J2 hJ2
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_loop_inv (ts := [i32, i32])
                                (maLoop2Inv F_cur h hp vs scr0 ent ua marked mword R)
                                (fun (_, j, _) _ => congGateArity mword - j.toNat) ?_ ?_
                              · intro Jw hJw
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine ⟨Nat.zero_le _, Nat.zero_le _, vs.repr, lm1, hrl,
                                      hlml1, hrepr,
                                      by rw [show BitVec.toNat (0 : BitVec 32) = 0 from rfl,
                                        Nat.add_zero]; exact hcnt1,
                                      fun x hx => (hdom1 x hx).elim Or.inl
                                        (fun h1 => Or.inr (Or.inl h1)),
                                      fun x hx => by
                                        obtain ⟨p, hp, hpx, _⟩ := hnz1 x hx
                                        exact ⟨p, hp, hpx⟩,
                                      fun k hk =>
                                        ⟨(htmp1 k hk).1, Or.inl (htmp1 k hk).2⟩,
                                      fun _ hi => absurd hi (Nat.not_lt_zero _),
                                      fun x hx h2 => by
                                        exfalso
                                        have hx_mv : x < 2 * h.max_vars.toNat := by omega
                                        rcases hdom1 x hx_mv with h0 | h1
                                        · rw [h0] at h2; exact absurd h2 (by decide)
                                        · rw [h1] at h2; exact absurd h2 (by decide),
                                      hml⟩
                              · rintro Jw ⟨cnt, j, _⟩ mc ⟨hcnt_le, hj_le, repr2, lm2, hrl2,
                                    hlml2, hrepr2, hcnt_m, hdom2, hnz2, htmp2, hclosed2, h2_rev,
                                    hmc⟩ ihw
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hj_lt : j.toNat < congGateArity mword := by bv_omega
                                      obtain ⟨gl, hgl_eq, hgl_cv⟩ := hrhs j.toNat hj_lt
                                      have hgl_buf : vs.scratch_buf[ent.toNat + j.toNat + 2]'
                                          (by omega) = gl := by
                                        have hs := hscr_eq (ent.toNat + 2 + j.toNat) (by omega)
                                        rw [List.getElem?_eq_getElem (by omega), hgl_eq,
                                          Option.some_inj] at hs
                                        simpa only [show ent.toNat + j.toNat + 2 =
                                          ent.toNat + 2 + j.toNat by omega] using hs
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          c0_hcall hFind
                                          refine ⟨F_cur, 2 * h.cur_vars.toNat, repr2,
                                            Eq (h.At hp) ⋆
                                              array (t := i32) h.scratch_buf vs.scratch_buf ⋆
                                              array (t := i8) h.values vs.values ⋆
                                              array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                                              array (t := i8) h.lit_mark lm2 ⋆ R,
                                            hrepr2, by rw [hgl_buf]; exact hgl_cv,
                                            by framecalc, ?_⟩
                                          intro r repr_f m_f hrl_f hrepr_f _ hr_lt heq_gl hm_f
                                          rw [hgl_buf] at heq_gl
                                          have hmc_f : maHeap h hp vs repr_f lm2 R m_f := by
                                            dsimp only [maHeap]; framecalc
                                          clear hm_f
                                          have hr_vl : r.toNat < vs.values.length := by omega
                                          have hr_dom := hvals.domain r.toNat hr_lt
                                          rw [List.getElem?_eq_getElem hr_vl,
                                            Option.getD_some] at hr_dom
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact ⟨repr_f, lm2, hrl_f.trans hrl2, hlml2,
                                                  hrepr_f, hnz2, fun hf => absurd hf (by decide),
                                                  hmc_f⟩
                                            · ftactic =>
                                                have hnslt := hc
                                                refine wp_join_group (ts := [.bool, i32])
                                                  (fun (_, cnt', _) mj =>
                                                    cnt'.toNat ≤ marked.toNat ∧
                                                    maLoop2Inv F_cur h hp vs scr0 ent ua
                                                      marked mword R (cnt', j + 1#32, ()) mj) ?_ ?_
                                                · rintro _ ⟨_, cnt', _⟩ mj ⟨_, hinv_nxt⟩
                                                  rw [Blocks.get_here]
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic => bv_omega
                                                    · ftactic => exact hinv_nxt
                                                · intro Jm2 hJm2
                                                  sym =>
                                                    fsteps
                                                    · ftactic =>
                                                        exact ⟨repr_f, lm2, hrl_f.trans hrl2, hlml2,
                                                          hrepr_f, hnz2,
                                                          fun hf => absurd hf (by decide), hmc_f⟩
                                                    · ftactic =>
                                                        have hmv1 : lm2[r.toNat]'(by omega) =
                                                            1#8 := by bv_omega
                                                        have hrlm1 : lm2[r.toNat]?.getD 0#8 =
                                                            1#8 := by
                                                          rw [List.getElem?_eq_getElem (by omega),
                                                            Option.getD_some]; exact hmv1
                                                        obtain ⟨kr, hkr_ua, hkr_eq⟩ :=
                                                          hnz2 r.toNat (by rw [hrlm1]; decide)
                                                        have hst :=
                                                          mh_andMatch_loop2_mark_inv hlml2 hcv_le
                                                            hj_lt hr_lt
                                                            (by rw [hgl_eq, Option.getD_some])
                                                            heq_gl hrlm1 hcnt_m hkr_ua hkr_eq
                                                            hdom2 hnz2 (fun k hk => (htmp2 k hk).2)
                                                            h2_rev
                                                        have hcl := mh_andMatch_closed_step hgl_eq
                                                          heq_gl hclosed2 kr hkr_ua hkr_eq
                                                        refine ⟨by bv_omega, by bv_omega,
                                                          by bv_omega, repr_f, lm2.set r.toNat 2#8,
                                                          hrl_f.trans hrl2, by simp [hlml2],
                                                          hrepr_f,
                                                          by rw [← hst.2.2.2.1]; bv_omega,
                                                          hst.2.1, hst.2.2.1,
                                                          (fun k hk =>
                                                            ⟨(htmp2 k hk).1, hst.2.2.2.2.1 k hk⟩),
                                                          fun idx hi => hcl idx (by bv_omega),
                                                          hst.2.2.2.2.2,
                                                          by dsimp only [maHeap]; framecalc⟩
                                                    · ftactic =>
                                                        have hne0 : lm2[r.toNat]'(by omega) ≠
                                                            0#8 := by bv_omega
                                                        obtain ⟨kr, hkr_ua, hkr_eq⟩ :=
                                                          hnz2 r.toNat (by
                                                            rwa [List.getElem?_eq_getElem
                                                              (by omega), Option.getD_some])
                                                        have hcl := mh_andMatch_closed_step hgl_eq
                                                          heq_gl hclosed2 kr hkr_ua hkr_eq
                                                        exact ⟨hcnt_le, hcnt_le, by bv_omega,
                                                          repr_f, lm2, hrl_f.trans hrl2, hlml2,
                                                          hrepr_f, hcnt_m, hdom2, hnz2, htmp2,
                                                          fun idx hi => hcl idx (by bv_omega),
                                                          h2_rev, hmc_f⟩
                                                    · ftactic =>
                                                        have hne0 : vs.values[r.toNat]'
                                                            (by omega) ≠ 0#8 := by
                                                          intro h0
                                                          have hs0 : BitVec.signExtend 32
                                                              (vs.values[r.toNat]'
                                                                (by omega)) = 0#32 := by
                                                            rw [h0]; rfl
                                                          exact absurd hs0 (by assumption)
                                                        have hv1 : vs.values[r.toNat]?.getD 0#8 =
                                                            1#8 := by
                                                          rw [List.getElem?_eq_getElem (by omega),
                                                            Option.getD_some]
                                                          rcases hr_dom with h0 | h1 | hff
                                                          · exact absurd h0 hne0
                                                          · exact h1
                                                          · exfalso
                                                            have hslt :=
                                                              (mh_sext32_slt0_iff
                                                                (Or.inr (Or.inr hff))).mpr hff
                                                            rw [hnslt] at hslt; cases hslt
                                                        have hcl := mh_andMatch_closed_true_step
                                                          hvals hr_lt hv1 hgl_eq heq_gl hclosed2
                                                        exact ⟨hcnt_le, hcnt_le, by bv_omega,
                                                          repr_f, lm2, hrl_f.trans hrl2, hlml2,
                                                          hrepr_f, hcnt_m, hdom2, hnz2, htmp2,
                                                          fun idx hi => hcl idx (by bv_omega),
                                                          h2_rev, hmc_f⟩
                                  · ftactic =>
                                      have hj_eq : j.toNat = congGateArity mword := by bv_omega
                                      rw [hj_eq] at hclosed2
                                      exact ⟨repr2, lm2, hrl2, hlml2, hrepr2, hnz2,
                                        fun _ => ⟨hcnt_m, hclosed2, h2_rev, htmp2⟩, hmc⟩)
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                rw [hmword_buf] at hc ⊢
                exact ⟨(congGateArity_of_eq3 hc).symm, rfl⟩
            · ftactic =>
                rw [hmword_buf] at hc ⊢
                exact ⟨(congGateArity_of_ne3 hc).symm, rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
