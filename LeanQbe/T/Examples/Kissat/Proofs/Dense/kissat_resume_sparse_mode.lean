/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_resume_sparse_mode
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_resume_sparse_mode` (`Proofs.Dense.kissat_resume_sparse_mode`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Src.Dense

/-- Framed WP soundness proof for `kissat_resume_sparse_mode`. -/
public theorem kissat_resume_sparse_mode_wp_framed (Γ : Env) (trackTrail : Bool)
    (HFr : FullHdr → FullHdr → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hNosort : Γ.Has "kissat_resume_sparse_nosort" (resumeSparseSpecWith trackTrail HFr ExtRel F))
    (hSort : Γ.Has "kissat_sort_binary_watches" (sortBinaryWatchesSpecWith F)) :
    ∀ a m Q X, resumeSparseSpecWith trackTrail HFr ExtRel F a m Q X →
      Func.wp Γ kissat_resume_sparse_mode_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g0, hb0, hm6c0, hlen0, hw0, hnd0, hll0, hdm0, hm0, hQ⟩
  unfold Func.wp kissat_resume_sparse_mode_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hNosort _ m _ X ?_)
      dsimp only [resumeSparseSpecWith, vals, Arg.val]
      refine ⟨h, F0, ext, vs, R, hm6g0, hb0, hm6c0, hlen0, hw0, hnd0, hll0, hdm0, hm0, ?_⟩
      intro rr h1 ext1 vs1 m1 hm6g1 hm6r1 hfr1 hb1 hlen1 ⟨F_cur1, hw1⟩ hwat1 hnd1 hll1 hdm1
        hte1 hfl1 hrr hrr20 hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (ts := []) (fun _ m2 =>
            ∃ vs2 : ArrVals,
              ArrLensOk h1 resumeSparseArrs vs2 ∧
              Level0WitnessInv F0 F_cur1 h1 vs2 ∧
              DenseWatchLargeOk h1 vs2 ∧
              vs2.arena = vs1.arena ∧ vs2.last_learned = vs1.last_learned ∧
              (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                ArrSet h1 resumeSparseArrs vs2 ⋆ F hp h1 ⋆ R) m2) ?_ ?_
          · rintro _ ⟨⟩ m2 ⟨vs2, hlen2, hw2, hwat2, har2, hll2, hm2⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hQ rr h1 ext1 vs2 m2 hm6g1 hm6r1 hfr1 hb1 hlen2 ⟨F_cur1, hw2⟩ hwat2
                  (by rwa [har2]) (by rwa [har2, hll2]) hdm1 hte1 hfl1 hrr hrr20 hm2
          · intro _ hDone
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_call_of_spec _ _ (hSort _ m1 _ X ?_)
                  dsimp only [sortBinaryWatchesSpecWith, vals, Arg.val]
                  refine ⟨h1, F0, F_cur1, vs1, array64 (hp - 2304#64) ext1 ⋆ R,
                    hb1, hlen1, hw1, hwat1, hnd1, hll1, hdm1, by framecalc, ?_⟩
                  intro wstk2 m2 hwl2 hw2 hwat2 hm2
                  let vs2 := { vs1 with watch_stk := wstk2 }
                  refine hDone () m2 ⟨vs2, ?_, hw2, hwat2, rfl, rfl, by framecalc⟩
                  intro a ha
                  cases a with
                  | watch_stk => exact hwl2
                  | _ => exact hlen1 _ ha
              · ftactic =>
                  exact ⟨vs1, hlen1, hw1, hwat1, rfl, rfl, hm1⟩

/-- Unframed small-footprint WP soundness proof for `kissat_resume_sparse_mode`. -/
public theorem kissat_resume_sparse_mode_wp (Γ : Env)
    (hNosort : Γ.Has "kissat_resume_sparse_nosort" resumeSparseNosortSpec)
    (hSort : Γ.Has "kissat_sort_binary_watches" sortBinaryWatchesSpec) :
    ∀ a m Q X, resumeSparseModeSpec a m Q X →
      Func.wp Γ kissat_resume_sparse_mode_body a m Q X :=
  fun a m Q X hs =>
    kissat_resume_sparse_mode_wp_framed Γ true DenseHdrFrame M6ExtW2aRel denseEmpFrame
      (fun a' m' Q' X' hs' =>
        hNosort a' m' Q' X' (resumeSparseSpecWith_le_nosort a' m' Q' X' hs'))
      hSort a m Q X (resumeSparseModeSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
