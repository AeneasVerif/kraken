/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_ite_gate_side
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_if_then_else_gate
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_find_if_then_else_gate`
(`Proofs.Gates.kissat_find_if_then_else_gate`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates

/-- Framed FrameCalc WP proof for `kissat_find_if_then_else_gate`. -/
public theorem kissat_find_if_then_else_gate_wp_framed (Γ : Env)
    (hp : BitVec 64) (v np nn : BitVec 32) (m0 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (h : FullHdr) (ar : List (BitVec 32)) (vals : List (BitVec 8)) (scr : List (BitVec 32))
    (R : Mem 64 → Prop)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.scratch_buf scr ⋆ R) m0)
    (hFindIteSide : ∀ (neg : Bool) (scr_c : List (BitVec 32)) (m_c : Mem 64)
      (Qc : Post [.bool]) (Xc : XPost),
      ScrFrame scr scr_c 4002 4138 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr_c scr' 4002 4138 →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Qc (ok, ()) m') →
      Γ "kissat_find_ite_gate_side" [i64, i32, i32, i32, .bool] [.bool]
        (hp, v, np, nn, neg, ()) m_c Qc Xc)
    (hQ : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' gatesM8Ite.winLo gatesM8Ite.winHi →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    Func.wp Γ kissat_find_if_then_else_gate_body (hp, v, np, nn, ()) m0 Q X := by
  unfold Func.wp kissat_find_if_then_else_gate_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _
        (hFindIteSide false scr m0 _ X (scrFrame_refl scr _ _) hm0 ?_)
      intro ok1 scr1 m1 hf1 hm1
      sym =>
        fsteps_nogrp
        · ftactic => exact hQ true scr1 m1 hf1 hm1
        · ftactic =>
            refine wp_call_of_spec _ _ (hFindIteSide true scr1 m1 _ X hf1 hm1 ?_)
            intro ok2 scr2 m2 hf2 hm2
            sym =>
              fsteps_nogrp
              ftactic => exact hQ ok2 scr2 m2 (scrFrame_trans hf1 hf2) hm2

/-- Canonical FrameCalc WP proof for `kissat_find_if_then_else_gate`. -/
public theorem kissat_find_if_then_else_gate_wp (Γ : Env)
    (hSide : Γ.Has "kissat_find_ite_gate_side" findIteGateSideSpec) :
    ∀ a m Q X, findIfThenElseGateSpec a m Q X →
      Func.wp Γ kissat_find_if_then_else_gate_body a m Q X := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m0 Q X
    ⟨h, ar, scr, vals, nv, R, hvals, hnv, hv, hscr, hnp, hnn, hp_ok, hn_ok, hm0, hQ⟩
  have hscr_ge : 16384 ≤ scr.length := hscr
  have hnp_le : np.toNat ≤ 2001 := hnp
  have hnn_le : nn.toNat ≤ 2001 := hnn
  exact kissat_find_if_then_else_gate_wp_framed Γ hp v np nn m0 Q X h ar vals scr R hm0
    (fun neg scr_c m_c Qc Xc hf hm_c hQc =>
      hSide (hp, v, np, nn, neg, ()) m_c Qc Xc
        ⟨h, ar, scr_c, vals, nv, R, hvals, hnv, hv, by rw [hf.1]; exact hscr_ge, hnp_le, hnn_le,
          fun i hi => by
            rw [getElem?_getD_eq scr_c (by have := hf.1; omega),
              scrFrame_getElem hf (by omega) (Or.inl (by change i < 4002; omega)),
              ← getElem?_getD_eq scr (by omega)]
            exact hp_ok i hi,
          fun j hj => by
            change GateEntryOk ar nv (scr_c[2001 + j]?.getD 0#32)
            rw [getElem?_getD_eq scr_c (by have := hf.1; omega),
              scrFrame_getElem hf (by omega) (Or.inl (by change 2001 + j < 4002; omega)),
              ← getElem?_getD_eq scr (by omega)]
            exact hn_ok j hj,
          hm_c, hQc⟩)
    hQ

end LeanQbe.T.Examples.Kissat.Proofs.Gates
