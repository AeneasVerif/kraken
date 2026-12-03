/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_instantiate_check
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_instantiate_check`
(`Proofs.Vivify.kissat_vivify_instantiate_check`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify

private def InstMarked (h : FullHdr) (vs : ArrVals) (lm : List (BitVec 8)) (j : Nat) : Prop :=
  lm.length = 2 * h.max_vars.toNat ∧
  (∀ k < j, lm[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8) ∧
  (∀ l < 2 * h.max_vars.toNat,
    (∃ k < j, l = (vs.tmp_lits[k]?.getD 0#32).toNat) ∨ lm[l]? = vs.lit_mark[l]?)

private def InstClear (h : FullHdr) (vs : ArrVals) (lm : List (BitVec 8))
    (sz k : Nat) : Prop :=
  lm.length = 2 * h.max_vars.toNat ∧
  (∀ l < 2 * h.max_vars.toNat,
    (∃ j, k ≤ j ∧ j + 1 < sz ∧ l = (vs.tmp_lits[j]?.getD 0#32).toNat) ∨
    (∃ j, j + 1 < sz ∧ l = (vs.tmp_lits[j]?.getD 0#32).toNat ∧ lm[l]? = some 0#8) ∨
    lm[l]? = vs.lit_mark[l]?)

private theorem instMarked_step {h : FullHdr} {vs : ArrVals} {lm : List (BitVec 8)}
    {k : Nat} (hk : k < h.max_vars.toNat)
    (htmp : (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hm : InstMarked h vs lm k) :
    let lit := vs.tmp_lits[k]?.getD 0#32
    InstMarked h vs (lm.set lit.toNat 1#8) (k + 1) := by
  intro lit
  have hlt : lit.toNat < 2 * h.max_vars.toNat := by dsimp only [lit]; omega
  refine ⟨by simp [hm.1], fun j hj => ?_, fun l hl => ?_⟩
  · by_cases hjk : j = k
    · subst hjk
      rw [List.getElem?_eq_getElem (by simp [hm.1]; exact hlt), Option.getD_some,
        List.getElem_set_self (by simp [hm.1]; exact hlt)]
    · by_cases hsame : (vs.tmp_lits[j]?.getD 0#32).toNat = lit.toNat
      · rw [hsame, List.getElem?_eq_getElem (by simp [hm.1]; exact hlt), Option.getD_some,
          List.getElem_set_self (by simp [hm.1]; exact hlt)]
      · rw [List.getElem?_set_ne (Ne.symm hsame)]; exact hm.2.1 j (by omega)
  · by_cases hlk : l = lit.toNat
    · exact Or.inl ⟨k, by omega, hlk⟩
    · rw [List.getElem?_set_ne (Ne.symm hlk)]
      rcases hm.2.2 l hl with ⟨j, hj, heq⟩ | hsame
      · exact Or.inl ⟨j, by omega, heq⟩
      · exact Or.inr hsame

private theorem instClear_step {h : FullHdr} {vs : ArrVals} {lm : List (BitVec 8)}
    {sz k : Nat} (hk1 : k + 1 < sz)
    (htmp : (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hc : InstClear h vs lm sz k) :
    let lit := vs.tmp_lits[k]?.getD 0#32
    InstClear h vs (lm.set lit.toNat 0#8) sz (k + 1) := by
  intro lit
  have hlt : lit.toNat < 2 * h.max_vars.toNat := by dsimp only [lit]; omega
  refine ⟨by simp [hc.1], fun l hl => ?_⟩
  by_cases hlk : l = lit.toNat
  · by_cases hex : ∃ j, k + 1 ≤ j ∧ j + 1 < sz ∧ l = (vs.tmp_lits[j]?.getD 0#32).toNat
    · exact Or.inl hex
    · refine Or.inr (Or.inl ⟨k, hk1, hlk, ?_⟩)
      rw [hlk, List.getElem?_eq_getElem (by simp [hc.1]; exact hlt),
        List.getElem_set_self (by simp [hc.1]; exact hlt)]
  · rw [List.getElem?_set_ne (Ne.symm hlk)]
    rcases hc.2 l hl with ⟨j, hge, hj, heq⟩ | h0 | hsame
    · have hne : j ≠ k := by intro hjeq; subst hjeq; exact hlk heq
      exact Or.inl ⟨j, by omega, hj, heq⟩
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr hsame)

private abbrev InstMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (lm : List (BitVec 8))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
    (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i8) h.lit_mark lm)) ⋆ R) m

/-- WP Soundness Proof for `kissat_vivify_instantiate_check` (`vivInstCheckSpec`). -/
public theorem kissat_vivify_instantiate_check_wp (Γ : Env) :
    ∀ a m Q X, vivInstCheckSpec a m Q X →
      Func.wp Γ kissat_vivify_instantiate_check_body a m Q X := by
  rintro ⟨hp, sz, iolen, not_lit, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hcv, hsz1, hsz_le, hio_le, hlen, hclr, htmp, hws2, hm, hQ⟩
  unfold dimacsBound at hmv
  have htl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hml : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  simp only [ArrSet, vivInstCheckArrs, List.map, ArrSet.sepL, arrAtom, sep_emp] at hm
  unfold Func.wp kissat_vivify_instantiate_check_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (α := BitVec 32 × List (BitVec 8)) (fun st => st.1)
        (fun st => sz.toNat - 1 - st.1.toNat)
        (fun (k, lm) mL =>
          k.toNat + 1 ≤ sz.toNat ∧ InstMarked h vs lm k.toNat ∧ InstMem hp h vs lm R mL)
        (fun J hLoop => by
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hLoop (0#32, vs.lit_mark) m
                ⟨by grind (instances := 0),
                  ⟨hml, fun _ hk => by grind (instances := 0), fun _ _ => Or.inr rfl⟩, hm⟩)
        (fun J (k, lm) mL ⟨hk_le, hmk, hmL⟩ hLoop => ?_)
      rw [Blocks.get_here]; dsimp only
      have hlm_len : lm.length = 2 * h.max_vars.toNat := hmk.1
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hk1_lt : k.toNat + 1 < sz.toNat := by grind (instances := 0)
            have hk_lt : k.toNat < sz.toNat := by omega
            have hk_idx : (k.setWidth 64 * 4#64).toNat / 4 = k.toNat := by grind (instances := 0)
            have hlit_lt : (vs.tmp_lits[k.toNat]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
              htmp k.toNat hk_lt
            have hk_len : k.toNat < vs.tmp_lits.length := by omega
            have hlit_elem : (vs.tmp_lits[k.toNat]'hk_len).toNat < 2 * h.cur_vars.toNat := by
              rwa [List.getElem?_eq_getElem hk_len, Option.getD_some] at hlit_lt
            sym =>
              fsteps_nogrp
              ftactic =>
                have hk1_bv : (k + 1#32).toNat = k.toNat + 1 := by grind (instances := 0)
                have heq : vs.tmp_lits[k.toNat]'hk_len = vs.tmp_lits[k.toNat]?.getD 0#32 := by
                  rw [List.getElem?_eq_getElem hk_len, Option.getD_some]
                refine hLoop (k + 1#32, lm.set (vs.tmp_lits[k.toNat]'hk_len).toNat 1#8) _
                  (by dsimp only; grind (instances := 0)) ⟨by grind (instances := 0), ?_, ?_⟩
                · rw [hk1_bv, heq]; exact instMarked_step (by omega) hlit_lt hcv hmk
                · framecalc
        · ftactic =>
            have hk_eq : k.toNat + 1 = sz.toNat := by grind (instances := 0)
            have hmk_sz : InstMarked h vs lm (sz.toNat - 1) := by
              simpa [show sz.toNat - 1 = k.toNat by omega] using hmk
            let BrkSt := Bool × BitVec 32 × List (BitVec 8)
            let BrkPost : BrkSt → Mem 64 → Prop := fun (ok, _j, lm1) m1 =>
              lm1.length = 2 * h.max_vars.toNat ∧
              (∀ l < 2 * h.max_vars.toNat,
                (∃ k, k + 1 < sz.toNat ∧ l = (vs.tmp_lits[k]?.getD 0#32).toNat) ∨
                  lm1[l]? = vs.lit_mark[l]?) ∧
              (ok = true → ∀ idx < iolen.toNat,
                vs.work_stk2[idx]?.getD 0#32 = not_lit ∨
                ∃ k, k + 1 < sz.toNat ∧
                  vs.work_stk2[idx]?.getD 0#32 = vs.tmp_lits[k]?.getD 0#32) ∧
              InstMem hp h vs lm1 R m1
            refine wp_while_break_state (β := BrkSt) (α := BitVec 32)
              (fun s => (s.1, s.2.1, ())) BrkPost
              (fun j => (j, ())) (fun j => iolen.toNat - j.toNat)
              (fun j m2 =>
                m2 = mL ∧ j.toNat ≤ iolen.toNat ∧
                ∀ idx < j.toNat,
                  vs.work_stk2[idx]?.getD 0#32 = not_lit ∨
                  ∃ k, k + 1 < sz.toNat ∧
                    vs.work_stk2[idx]?.getD 0#32 = vs.tmp_lits[k]?.getD 0#32)
              ?_ ?_ ?_
            · rintro _ ⟨ok, _j, lm1⟩ m1 ⟨hlm1_len, hlm1_pres, hok_post, hm1⟩
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_while_state1 (α := BitVec 32 × List (BitVec 8)) (fun st => st.1)
                    (fun st => sz.toNat - 1 - st.1.toNat)
                    (fun (k2, lmC) mC =>
                      k2.toNat + 1 ≤ sz.toNat ∧ InstClear h vs lmC sz.toNat k2.toNat ∧
                      InstMem hp h vs lmC R mC)
                    (fun J2 hLoop2 => by
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine hLoop2 (0#32, lm1) m1
                            ⟨by grind (instances := 0), ⟨hlm1_len, fun l hl => ?_⟩, hm1⟩
                          rcases hlm1_pres l hl with ⟨k, hk, heq⟩ | hsame
                          · exact Or.inl ⟨k, by grind (instances := 0), hk, heq⟩
                          · exact Or.inr (Or.inr hsame))
                    (fun J2 (k2, lmC) mC ⟨hk2_le, hclrC, hmC⟩ hLoop2 => ?_)
                  rw [Blocks.get_here]; dsimp only
                  have hlmC_len : lmC.length = 2 * h.max_vars.toNat := hclrC.1
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hk2_1 : k2.toNat + 1 < sz.toNat := by grind (instances := 0)
                        have hk2_idx : (k2.setWidth 64 * 4#64).toNat / 4 = k2.toNat := by
                          grind (instances := 0)
                        have hlit_lt : (vs.tmp_lits[k2.toNat]?.getD 0#32).toNat <
                            2 * h.cur_vars.toNat := htmp k2.toNat (by omega)
                        have hk2_len : k2.toNat < vs.tmp_lits.length := by omega
                        have hlit_elem : (vs.tmp_lits[k2.toNat]'hk2_len).toNat <
                            2 * h.cur_vars.toNat := by
                          rwa [List.getElem?_eq_getElem hk2_len, Option.getD_some] at hlit_lt
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hk2_inc : (k2 + 1#32).toNat = k2.toNat + 1 := by
                              grind (instances := 0)
                            have heq : vs.tmp_lits[k2.toNat]'hk2_len =
                                vs.tmp_lits[k2.toNat]?.getD 0#32 := by
                              rw [List.getElem?_eq_getElem hk2_len, Option.getD_some]
                            refine hLoop2
                              (k2 + 1#32, lmC.set (vs.tmp_lits[k2.toNat]'hk2_len).toNat 0#8) _
                              (by dsimp only; grind (instances := 0))
                              ⟨by grind (instances := 0), ?_, ?_⟩
                            · rw [hk2_inc, heq]; exact instClear_step hk2_1 hlit_lt hcv hclrC
                            · framecalc
                    · ftactic =>
                        have hk2_eq : k2.toNat + 1 = sz.toNat := by grind (instances := 0)
                        have hclr' : VivLitMarksClear h.max_vars.toNat lmC := fun l hl => by
                          rcases hclrC.2 l hl with ⟨j, hjge, hjlt, _⟩ | ⟨j, _, _, hl0⟩ | hsame
                          · omega
                          · rw [hl0]; rfl
                          · rw [hsame]; exact hclr l hl
                        refine hQ ok lmC mC hlmC_len hclr' hok_post ?_
                        simp only [ArrSet, vivInstCheckArrs, List.map, ArrSet.sepL, arrAtom,
                          sep_emp]
                        exact hmC
            · rintro B L j m2 hB hL ⟨rfl, hj_le, hpre⟩
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hj_lt : j.toNat < iolen.toNat := by grind (instances := 0)
                    have hj_idx : (j.setWidth 64 * 4#64).toNat / 4 = j.toNat := by
                      grind (instances := 0)
                    have hws_lt : (vs.work_stk2[j.toNat]?.getD 0#32).toNat <
                        2 * h.cur_vars.toNat := hws2 j.toNat hj_lt
                    have hj_len : j.toNat < vs.work_stk2.length := by omega
                    have hwl_elem : (vs.work_stk2[j.toNat]'hj_len).toNat <
                        2 * h.cur_vars.toNat := by
                      rwa [List.getElem?_eq_getElem hj_len, Option.getD_some] at hws_lt
                    have hwl_eq : vs.work_stk2[j.toNat]'hj_len =
                        vs.work_stk2[j.toNat]?.getD 0#32 := by
                      rw [List.getElem?_eq_getElem hj_len, Option.getD_some]
                    refine wp_join0
                      (fun m3 => m3 = m2 ∧
                        (vs.work_stk2[j.toNat]?.getD 0#32 = not_lit ∨
                          ∃ k, k + 1 < sz.toNat ∧
                            vs.work_stk2[j.toNat]?.getD 0#32 = vs.tmp_lits[k]?.getD 0#32))
                      ?_ ?_
                    · rintro _ m3 ⟨rfl, hwl_ok⟩
                      rw [Blocks.get_here]
                      have hj1_bv : (j + 1#32).toNat = j.toNat + 1 := by grind (instances := 0)
                      sym =>
                        fsteps_nogrp
                        · ftactic => grind (instances := 0)
                        · ftactic =>
                            refine ⟨rfl, by grind (instances := 0), fun idx hidx => ?_⟩
                            have hidx' : idx < j.toNat + 1 := by grind (instances := 0)
                            by_cases hidx_j : idx = j.toNat
                            · subst hidx_j; exact hwl_ok
                            · exact hpre idx (by omega)
                    · intro _ hJs
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine hB (false, j, lm) m2 ⟨hmk_sz.1, fun l hl => ?_,
                              fun hf => Bool.noConfusion hf, hmL⟩
                            rcases hmk_sz.2.2 l hl with ⟨k, hk, heq⟩ | hsame
                            · exact Or.inl ⟨k, by omega, heq⟩
                            · exact Or.inr hsame
                        · ftactic =>
                            have hmk_ne0 : lm[(vs.work_stk2[j.toNat]'hj_len).toNat]?.getD 0#8 ≠
                                0#8 := by
                              rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                              have hc' : (lm[(vs.work_stk2[j.toNat]'hj_len).toNat]'(
                                  by omega)).setWidth 32 ≠ 0#32 := by
                                simpa [hj_idx] using ‹_›
                              exact fun h0 => hc' (by simp [h0])
                            have hex_k : ∃ k, k + 1 < sz.toNat ∧
                                vs.work_stk2[j.toNat]?.getD 0#32 = vs.tmp_lits[k]?.getD 0#32 := by
                              rcases hmk_sz.2.2 (vs.work_stk2[j.toNat]'hj_len).toNat (by omega) with
                                  ⟨k, hk, heq⟩ | hsame
                              · refine ⟨k, by omega, ?_⟩
                                rw [← hwl_eq]; exact BitVec.eq_of_toNat_eq heq
                              · exfalso; apply hmk_ne0; rw [hsame]
                                exact hclr _ (by omega)
                            exact ⟨rfl, Or.inr hex_k⟩
                        · ftactic =>
                            have heq_nl : vs.work_stk2[j.toNat]?.getD 0#32 = not_lit := by
                              rw [← hwl_eq]; grind (instances := 0)
                            exact ⟨rfl, Or.inl heq_nl⟩
                · ftactic =>
                    have hj_eq : j.toNat = iolen.toNat := by grind (instances := 0)
                    refine hB (true, j, lm) m2 ⟨hmk_sz.1, fun l hl => ?_,
                      fun _ => hj_eq ▸ hpre, hmL⟩
                    rcases hmk_sz.2.2 l hl with ⟨k, hk, heq⟩ | hsame
                    · exact Or.inl ⟨k, by omega, heq⟩
                    · exact Or.inr hsame
            · intro B L hB hL
              sym =>
                fsteps_nogrp
                ftactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by grind (instances := 0)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
