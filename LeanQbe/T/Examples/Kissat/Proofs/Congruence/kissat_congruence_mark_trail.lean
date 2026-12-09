/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_mark_trail
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kissat_congruence_mark_trail`
(`Proofs.Congruence.kissat_congruence_mark_trail`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private theorem mt_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h congMarkTrailArrs vs =
      (array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.repr vs.repr ⋆
        array (t := i32) h.tarjan_mark vs.tarjan_mark) := by
  simp only [congMarkTrailArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

private theorem mt_arrSet_upd (h : FullHdr) (vs : ArrVals) (repr' tmk' : List (BitVec 32)) :
    ArrSet h congMarkTrailArrs ((vs.set .repr repr').set .tarjan_mark tmk') =
      (array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.repr repr' ⋆
        array (t := i32) h.tarjan_mark tmk') := by
  rw [mt_arrSet_eq]; rfl

private theorem mt_arrLensOk_upd (h : FullHdr) (vs : ArrVals)
    (hlen : ArrLensOk h congMarkTrailArrs vs)
    {repr' tmk' : List (BitVec 32)}
    (hr' : repr'.length = 2 * h.max_vars.toNat)
    (ht' : tmk'.length = 2 * h.max_vars.toNat) :
    ArrLensOk h congMarkTrailArrs ((vs.set .repr repr').set .tarjan_mark tmk') := by
  intro a ha
  cases a with
  | trail => exact hlen .trail ha
  | repr => exact hr'
  | tarjan_mark => exact ht'
  | _ => exact absurd ha (by decide)

/-- Canonical FrameCalc WP soundness proof for `kissat_congruence_mark_trail`. -/
public theorem kissat_congruence_mark_trail_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec) :
    ∀ a m Q X, congMarkTrailSpec a m Q X →
      Func.wp Γ kissat_congruence_mark_trail_body a m Q X := by
  rintro ⟨hp, prev_te, ep, ⟨⟩⟩ m0 Q X
    ⟨F_cur, h, vs, R, hmx, hcv, hte, hlen0, hrepr0, hm0, hQ⟩
  unfold dimacsBound at hmx
  have htrl_len : vs.trail.length = h.max_vars.toNat := hlen0 .trail (by decide)
  have hr_len0 : vs.repr.length = 2 * h.max_vars.toNat := hlen0 .repr (by decide)
  have ht_len0 : vs.tarjan_mark.length = 2 * h.max_vars.toNat :=
    hlen0 .tarjan_mark (by decide)
  rw [mt_arrSet_eq] at hm0
  let St := BitVec 64 × List (BitVec 32) × List (BitVec 32)
  let Inv : St → Mem 64 → Prop := fun (i, repr_i, tmk_i) mi =>
    repr_i.length = 2 * h.max_vars.toNat ∧
    tmk_i.length = 2 * h.max_vars.toNat ∧
    CongReprInv F_cur (2 * h.cur_vars.toNat) repr_i ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.repr repr_i ⋆
      array (t := i32) h.tarjan_mark tmk_i ⋆ R) mi
  unfold Func.wp kissat_congruence_mark_trail_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (α := St) (fun st => st.1)
        (fun st => h.trail_end.toNat - st.1.toNat) Inv
        (fun J hL => hL (prev_te, vs.repr, vs.tarjan_mark) m0
          ⟨hr_len0, ht_len0, hrepr0, by simpa only [sep_assoc] using hm0⟩)
        (fun J ⟨i, repr_i, tmk_i⟩ mi ⟨hrli, htmki, hrepri, hmi⟩ ih => by
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi_lt : i.toNat < h.trail_end.toNat := by assumption
                let LPost : Mem 64 → Prop := fun m' =>
                  ∃ repr' tmk', repr'.length = 2 * h.max_vars.toNat ∧
                    tmk'.length = 2 * h.max_vars.toNat ∧
                    CongReprInv F_cur (2 * h.cur_vars.toNat) repr' ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.trail vs.trail ⋆
                      array (t := i32) h.repr repr' ⋆
                      array (t := i32) h.tarjan_mark tmk' ⋆ R) m'
                refine wp_join0 LPost ?_ ?_
                · rintro J_1 m' ⟨repr', tmk', hrl', htk', hrepr', hm'⟩
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ih (i + 1, repr', tmk') m' (by
                        have hlt2 : i.toNat + 1 < 2 ^ 64 := by omega
                        have hadd : (i + 1).toNat = i.toNat + 1 := by
                          simp [BitVec.toNat_add]; omega
                        dsimp only; rw [hadd]; omega) ⟨hrl', htk', hrepr', hm'⟩
                · intro J_1 hJs
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i hc m1 tmk1 htmk1_eq htmk1_len hm1
                        have hlit_lt : vs.trail[i.toNat].toNat < 2 * h.cur_vars.toNat := by omega
                        refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hFind
                        refine ⟨F_cur, 2 * h.cur_vars.toNat, repr_i,
                          Eq (h.At hp) ⋆ array (t := i32) h.trail vs.trail ⋆
                            array (t := i32) h.tarjan_mark tmk1 ⋆ R,
                          hrepri, hlit_lt, by framecalc, ?_⟩
                        rintro r repr_f m_f hrl_f hinv_f _ _ _ hm_f
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join0 LPost ?_ ?_
                            · rintro J_2 m_f' hm_f'
                              rw [Blocks.get_here]
                              sym => fsteps_nogrp
                            · intro J_2 hJs2
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    rename_i _ m2 tmk2 _ htmk2_len hm2
                                    refine ⟨repr_f, tmk2, by omega, by omega, hinv_f, ?_⟩
                                    framecalc
                                · ftactic =>
                                    refine ⟨repr_f, tmk1, by omega, by omega, hinv_f, ?_⟩
                                    framecalc
                    · ftactic =>
                        exact ⟨repr_i, tmk_i, hrli, htmki, hrepri, hmi⟩
            · ftactic =>
                refine hQ repr_i tmk_i mi (mt_arrLensOk_upd h vs hlen0 hrli htmki) hrepri ?_
                rw [mt_arrSet_upd]; simpa only [sep_assoc] using hmi)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
