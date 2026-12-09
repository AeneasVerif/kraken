/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_pick_candidate
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_pick_candidate`
(`Proofs.Factor.kissat_factor_pick_candidate`)

Verifies `Src.Factor.kissat_factor_pick_candidate_body` against
`Spec.Factor.factorPickCandidateSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Src.Factor

private abbrev PickMem (hp : BitVec 64) (h : FullHdr)
    (rp ws ws1 : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.repr rp ⋆
    array (t := i32) h.wsort ws ⋆ array (t := i32) h.work_stk1 ws1 ⋆ R

fc_unfold PickMem

private theorem pickMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorPickCandArrs vs ⋆ R) m) :
    PickMem hp h vs.repr vs.wsort vs.work_stk1 R m := by
  simpa only [PickMem, factorPickCandArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
    sep_assoc] using hm

private theorem pickMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ws' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PickMem hp h vs.repr ws' vs.work_stk1 R m) :
    (Eq (h.At hp) ⋆ ArrSet h factorPickCandArrs (vs.set .wsort ws') ⋆ R) m := by
  have harr : ArrSet h factorPickCandArrs (vs.set .wsort ws') =
      (array (t := i32) h.repr vs.repr ⋆
        (array (t := i32) h.wsort ws' ⋆ array (t := i32) h.work_stk1 vs.work_stk1)) := by
    simp only [factorPickCandArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp]
  rw [harr]
  simpa only [PickMem, sep_assoc] using hm

/-- FrameCalc WP soundness proof for `kissat_factor_pick_candidate`. -/
public theorem kissat_factor_pick_candidate_wp (Γ : Env) :
    ∀ a m Q X, factorPickCandidateSpec a m Q X →
      Func.wp Γ kissat_factor_pick_candidate_body a m Q X := by
  rintro ⟨hp, ncntd, f0, ⟨⟩⟩ m Q X ⟨h, vs, R, hmx, hcv, hlen, _hf0, hnc, hok, hm, hQ⟩
  have hm0 := pickMem_of_arrSet hm
  clear hm
  unfold dimacsBound at hmx
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have hws_len : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  have hws1_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  unfold Func.wp kissat_factor_pick_candidate_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_while_state_pure (id : Tup Val [i32, i32, i32, i32] → _)
          (fun st => ncntd.toNat - st.2.2.2.1.toNat)
          (fun st => st.2.2.2.1.toNat ≤ ncntd.toNat ∧
            (st.2.2.1 = 0xFFFFFFFF#32 ∨ st.2.2.1.toNat < 2 * h.cur_vars.toNat))
        · intro J hJ
          exact hJ (0#32, 0#32, 0xFFFFFFFF#32, 0#32, ()) ⟨Nat.zero_le _, Or.inl rfl⟩
        · intro J ⟨bc, bd, best, ci, ⟨⟩⟩ ⟨hci, hbest⟩ hrec
          dsimp only [id_eq, Blocks.get]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hlt : vs.work_stk1[ci.toNat].toNat < 2 * h.cur_vars.toNat := by
                  have := hok ci.toNat hc
                  rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at this
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      apply wp_join_state_pure (id : Tup Val [i32, i32, i32] → _)
                        (fun st =>
                          st.2.2.1 = 0xFFFFFFFF#32 ∨ st.2.2.1.toNat < 2 * h.cur_vars.toNat)
                      · intro J2 ⟨bc2, bd2, best2, ⟨⟩⟩ hbest2
                        dsimp only [id_eq, Blocks.get]
                        sym =>
                          fsteps_nogrp
                          · ftactic => simp [BitVec.toNat_add]; omega
                          · ftactic =>
                              refine ⟨?_, hbest2⟩
                              simp [BitVec.toNat_add]; omega
                      · intro J2 hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              apply wp_join_state_pure (id : Tup Val [i32, i32, i32] → _)
                                (fun st => st.2.2.1 = 0xFFFFFFFF#32 ∨
                                  st.2.2.1.toNat < 2 * h.cur_vars.toNat)
                              · intro J3 ⟨bc3, bd3, best3, ⟨⟩⟩ hbest3
                                dsimp only [id_eq, Blocks.get]
                                exact hJ2 (bc3, bd3, best3, ()) hbest3
                              · intro J3 hJ3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact Or.inr hlt
                                  · ftactic =>
                                      apply wp_join_state_pure (id : Tup Val [i32, i32] → _)
                                        (fun st => st.2.1 = 0xFFFFFFFF#32 ∨
                                          st.2.1.toNat < 2 * h.cur_vars.toNat)
                                      · intro J4 ⟨bd4, best4, ⟨⟩⟩ hbest4
                                        dsimp only [id_eq, Blocks.get]
                                        exact hJ3 (bc, bd4, best4, ()) hbest4
                                      · intro J4 hJ4
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              apply wp_join_state_pure
                                                (id : Tup Val [i32, i32] → _)
                                                (fun st => st.2.1 = 0xFFFFFFFF#32 ∨
                                                  st.2.1.toNat < 2 * h.cur_vars.toNat)
                                              · intro J5 ⟨bd5, best5, ⟨⟩⟩ hbest5
                                                dsimp only [id_eq, Blocks.get]
                                                exact hJ4 (bd5, best5, ()) hbest5
                                              · intro J5 hJ5
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => exact Or.inr hlt
                                                  · ftactic => exact hbest
                                          · ftactic => exact hbest
                          · ftactic => exact hbest
            · ftactic =>
                clear hc
                have hm0' : (Eq (h.At hp) ⋆ (array (t := i32) h.repr vs.repr ⋆
                    (array (t := i32) h.wsort vs.wsort ⋆
                      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R)))) m := by
                  simpa only [PickMem, sep_assoc] using hm0
                apply wp_while_state1 (id : BitVec 32 → BitVec 32)
                  (fun ci2 => ncntd.toNat - ci2.toNat)
                  (fun ci2 m' => ci2.toNat ≤ ncntd.toNat ∧
                    ∃ ws', ws'.length = 2 * h.max_vars.toNat ∧
                      (Eq (h.At hp) ⋆ (array (t := i32) h.repr vs.repr ⋆
                        (array (t := i32) h.wsort ws' ⋆
                          (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R)))) m')
                · intro J2 hJ2
                  exact hJ2 0#32 m ⟨Nat.zero_le _, vs.wsort, hws_len, hm0'⟩
                · rintro J2 ci2 m' ⟨hci2, ws', hws', hm'⟩ hrec2
                  dsimp only [id_eq, Blocks.get]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlt : vs.work_stk1[ci2.toNat].toNat < 2 * h.cur_vars.toNat := by
                          have := hok ci2.toNat hc
                          rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at this
                        sym =>
                          fsteps_nogrp
                          · ftactic => simp [BitVec.toNat_add]; omega
                          · ftactic =>
                              rename_i _ pk _ hpk hm_upd
                              refine ⟨by simp [BitVec.toNat_add]; omega, pk, hpk.trans hws',
                                hm_upd⟩
                    · ftactic =>
                        apply wp_join_state1 (id : BitVec 32 → BitVec 32)
                          (fun r m'' => (r = 0xFFFFFFFF#32 ∨ r.toNat < 2 * h.cur_vars.toNat) ∧
                            ∃ ws'', ws''.length = 2 * h.max_vars.toNat ∧
                              (Eq (h.At hp) ⋆ (array (t := i32) h.repr vs.repr ⋆
                                (array (t := i32) h.wsort ws'' ⋆
                                  (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R)))) m'')
                        · intro J3 r m'' ⟨hr, ws'', hws'', hm''⟩
                          dsimp [Blocks.get, vals]
                          refine hQ r ws'' m'' hws'' hr (pickMem_to_arrSet ?_)
                          simpa only [PickMem, sep_assoc] using hm''
                        · intro J3 hJ3
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact ⟨Or.inl rfl, ws', hws', hm'⟩
                            · ftactic => exact ⟨hbest, ws', hws', hm'⟩
