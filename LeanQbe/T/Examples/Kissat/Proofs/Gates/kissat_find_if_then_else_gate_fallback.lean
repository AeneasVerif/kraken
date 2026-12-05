/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_if_then_else_gate_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_ite_gate_side_fallback
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kissat_find_if_then_else_gate_fallback`
(`Proofs.Gates.kissat_find_if_then_else_gate_fallback`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

public theorem kissat_find_if_then_else_gate_fallback_wp_framed (Γ : Env)
    (hp : BitVec 64) (v np nn : BitVec 32) (m0 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (h : FullHdr) (ar : List (BitVec 32)) (vals : List (BitVec 8)) (scr : List (BitVec 32))
    (R : Mem 64 → Prop)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.scratch_buf scr ⋆ R) m0)
    (hFindIteSide : ∀ (neg : Bool) (scr_c : List (BitVec 32)) (m_c : Mem 64)
      (Qc : Post [.bool]) (Xc : XPost),
      ScrFrame scr scr_c 1024 1066 →
      scr_c[1059]? = scr[1059]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr_c scr' 1024 1066 →
        scr'[1059]? = scr_c[1059]? →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Qc (ok, ()) m') →
      Γ "kissat_find_ite_gate_side_fallback" [i64, i32, i32, i32, .bool] [.bool]
        (hp, v, np, nn, neg, ()) m_c Qc Xc)
    (hQ : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' 1024 1066 →
      scr'[1059]? = scr[1059]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    Func.wp Γ kissat_find_if_then_else_gate_fallback_body (hp, v, np, nn, ()) m0 Q X := by
  unfold Func.wp kissat_find_if_then_else_gate_fallback_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_call_of_spec _ _
        (hFindIteSide false scr m0 _ X (scrFrame_refl scr _ _) rfl hm0 ?_)
      intro ok1 scr1 m1 hf1 hp1 hm1
      sym =>
        fsteps_nogrp
        · ftactic => exact hQ true scr1 m1 hf1 hp1 hm1
        · ftactic => (
            refine wp_call_of_spec _ _ (hFindIteSide true scr1 m1 _ X hf1 hp1 hm1 ?_)
            intro ok2 scr2 m2 hf2 hp2 hm2
            sym =>
              fsteps
              ftactic => exact hQ ok2 scr2 m2 (scrFrame_trans hf1 hf2) (hp2.trans hp1) hm2))

public theorem kissat_find_if_then_else_gate_fallback_wp (Γ : Env)
    (hFindIteSide : Γ.Has "kissat_find_ite_gate_side_fallback" findIteGateSideFallbackSpec) :
    ∀ a m Q X, findIfThenElseGateFallbackSpec a m Q X →
      Func.wp Γ kissat_find_if_then_else_gate_fallback_body a m Q X := by
  intro (hp, v, np, nn, ()) m0 Q X
    ⟨h, ar, vals, scr, nv, R, hvals, hscr, hnp, hnn, hp_ok, hn_ok, hm0, hQ⟩
  exact kissat_find_if_then_else_gate_fallback_wp_framed Γ hp v np nn m0 Q X h ar vals scr R hm0
    (fun neg scr_c m_c Qc Xc hf _hp_c hm_c hQc =>
      hFindIteSide (hp, v, np, nn, neg, ()) m_c Qc Xc
        ⟨h, ar, vals, scr_c, nv, R, hvals, by rw [hf.1]; exact hscr, hnp, hnn,
          fun i hi => by rw [hf.2 i (by omega) (Or.inl (by omega))]; exact hp_ok i hi,
          fun j hj => by rw [hf.2 (512 + j) (by omega) (Or.inl (by omega))]; exact hn_ok j hj,
          hm_c, hQc⟩)
    hQ

end LeanQbe.T.Examples.Kissat.Proofs.Gates
