/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reorder.kissat_reorder
public import LeanQbe.T.Examples.Kissat.Src.Reorder
public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_reorder` (`Proofs.Reorder.kissat_reorder`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reorder

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reorder
open LeanQbe.T.Examples.Kissat.Src.Reorder

/-- Generic WP rule for `kissat_reorder` parameterized by any callee spec `S` for
`kissat_reorder_impl`. -/
public theorem kissat_reorder_wp_spec (Γ : Env) (S : Spec [i64] [i64])
    (hImpl : Γ.Has "kissat_reorder_impl" S)
    {hp budget : BitVec 64} {h : FullHdr} {Rest : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm : (Eq (h.At hp) ⋆ Rest) m)
    (hSkip : h.cur_level ≠ 0#64 → Q (0#64, ()) m)
    (hCall : h.cur_level = 0#64 →
      S (hp, ()) m (fun r m' => Q r m') X) :
    Func.wp Γ kissat_reorder_body (hp, budget, ()) m Q X := by
  unfold Func.wp kissat_reorder_body
  sym =>
    fsteps_nogrp
    · ftactic => assumption
    · ftactic =>
        refine wp_call_of_spec _ _ (hImpl _ m _ X ?_)
        exact hCall (by assumption)

/-- Framed soundness proof for `kissat_reorder` against `reorderSpecWith F`. -/
public theorem kissat_reorder_wp_framed (Γ : Env) (F : ReorderExtraFrame)
    (L : ArrVals → Prop := fun _ => True)
    (hImpl : Γ.Has "kissat_reorder_impl" (reorderImplSpecWith F L)) :
    ∀ a m Q X, reorderSpecWith F L a m Q X → Func.wp Γ kissat_reorder_body a m Q X := by
  rintro ⟨hp, _budget, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, hL, hm, hQ⟩
  have hm' : (Eq (h.At hp) ⋆ (ArrSet h reorderArrs vs ⋆ F hp h ⋆ R)) m := by
    dsimp only [ReorderMem] at hm; framecalc using hm
  exact kissat_reorder_wp_spec Γ (reorderImplSpecWith F L) hImpl hm'
    (fun _ => hQ 0#64 h vs m (reorderHdrPres_refl h) (reorderArrsPres_refl vs)
      (fun _ => ⟨rfl, rfl, rfl⟩) hm)
    (fun hcl0 => ⟨h, vs, R, hok, hL, hm, fun r h' vs' m' hhp hap hm' =>
      hQ r h' vs' m' hhp hap (fun hne => absurd hcl0 hne) hm'⟩)

/-- Canonical soundness proof for `kissat_reorder` against `reorderSpec`. -/
public theorem kissat_reorder_wp (Γ : Env)
    (hImpl : Γ.Has "kissat_reorder_impl" reorderImplSpec) :
    ∀ a m Q X, reorderSpec a m Q X → Func.wp Γ kissat_reorder_body a m Q X :=
  fun a m Q X hs =>
    kissat_reorder_wp_framed Γ reorderEmpFrame (fun _ => True)
      (hImpl.of_le reorderImplSpecWith_emp_le) a m Q X (reorderSpec_le_emp a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Reorder
