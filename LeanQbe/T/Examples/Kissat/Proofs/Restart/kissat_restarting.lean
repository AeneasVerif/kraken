/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Restart
public import LeanQbe.T.Examples.Kissat.Spec.Restart.kissat_restarting
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_sub
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ilog10
public import LeanQbe.T.Examples.Kissat.Proofs.Restart.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_restarting` (`Proofs.Restart.kissat_restarting`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Restart

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Src.Restart
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Restart

/-- Soundness proof of `kissat_restarting` against `restartingSpec`. -/
public theorem kissat_restarting_wp (Γ : Env)
    (hSub : Γ.Has "f64u_sub" f64uSubSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hIlog : Γ.Has "kissat_ilog10" ilog10Spec) :
    ∀ xs m Q X, restartingSpec xs m Q X → Func.wp Γ kissat_restarting_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, R, hm, hQ⟩
  unfold Func.wp kissat_restarting_body
  let FireInv : Bool → Mem 64 → Prop := fun _ m' => m' = m
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ h.rel_trigger h.restart_limit 0#64 m (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩)
          (by rw [restartingHdr_self]; exact hm)
    · ftactic =>
        exact hQ h.rel_trigger h.restart_limit 0#64 m (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩)
          (by rw [restartingHdr_self]; exact hm)
    · ftactic =>
        exact hQ 0#64 h.restart_limit 1#64 _ (Or.inr rfl) (fun h0 => by simp at h0)
          (by rw [← restartingHdr_set_rt]; framecalc)
    · ftactic =>
        exact hQ h.rel_trigger h.restart_limit 0#64 m (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩)
          (by rw [restartingHdr_self]; exact hm)
    · ftactic => (
        refine wp_join_state (ts := [.bool]) (fun b : Bool => (b, ())) FireInv ?_ ?_
        · intro Jf fire m1 hm1
          subst m1
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic => (
                refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
                  (fun _ m' => m' = m) ?_ ?_
                · intro Jrst _rst m2 hm2
                  subst m2
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic => (
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [LeanQbe.T.vals, Arg.val]
                      apply hIlog
                      intro delta _ _
                      sym =>
                        fsteps_nogrp
                        ftactic => (
                          refine wp_join_state (ts := [i64]) (fun d : BitVec 64 => (d, ()))
                            (fun _ m' => m' = m) ?_ ?_
                          · intro Jd d' m5 hm5
                            subst m5
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hQ h.rel_trigger (h.conflicts + d') 1#64 _ (Or.inr rfl)
                                  (fun h0 => by simp at h0)
                                  (by rw [← restartingHdr_set_rl]; framecalc)
                          · intro Jd hJd
                            sym =>
                              fsteps_nogrp
                              ftactic => exact rfl))
                · intro Jrst hJrst
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact rfl
                    · ftactic => exact rfl)
            · ftactic =>
                exact hQ h.rel_trigger h.restart_limit 0#64 m (Or.inl rfl)
                  (fun _ => ⟨rfl, rfl⟩) (by rw [restartingHdr_self]; exact hm)
        · intro Jf hJf
          sym =>
            fsteps_nogrp
            ftactic => (
              refine wp_join0 (fun m' => m' = m) ?_ ?_
              · intro Jfe m_fe hm_fe
                subst m_fe
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic => (
                    refine wp_join_state (ts := [i64]) (fun x : BitVec 64 => (x, ()))
                      (fun _ m' => m' = m) ?_ ?_
                    · intro Jfd fdiv m1 hm1
                      subst m1
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic => (
                          refine wp_join_state (ts := [i64]) (fun x : BitVec 64 => (x, ()))
                            (fun _ m' => m' = m) ?_ ?_
                          · intro Jsd sdiv m2 hm2
                            subst m2
                            rw [Blocks.get_here]
                            refine wp_join_state (ts := [.bool]) (fun b : Bool => (b, ()))
                              (fun _ m' => m' = m) ?_ ?_
                            · intro Jfs _ m3 hm3
                              subst m3; rw [Blocks.get_here]
                              sym => fsteps_nogrp; ftactic => exact rfl
                            · intro Jfs hJfs
                              refine wp_join0 (fun m' => m' = m) ?_ ?_
                              · intro Jz m3 hm3
                                subst m3; rw [Blocks.get_here]
                                refine wp_join_state (ts := [.bool]) (fun b : Bool => (b, ()))
                                  (fun _ m' => m' = m) ?_ ?_
                                · intro Jb _ m4 hm4
                                  subst m4; rw [Blocks.get_here]
                                  sym => fsteps_nogrp; ftactic => exact rfl
                                · intro Jb hJb
                                  sym => fsteps_nogrp <;> ftactic => exact rfl
                              · intro Jz hJz
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact rfl
                                  · ftactic => exact rfl
                                  · ftactic => (
                                      refine wp_call_of_spec _ _ ?_
                                      dsimp only [LeanQbe.T.vals, Arg.val]
                                      apply hMul
                                      intro p1
                                      sym =>
                                        fsteps_nogrp
                                        ftactic => (
                                          refine wp_call_of_spec _ _ ?_
                                          dsimp only [LeanQbe.T.vals, Arg.val]
                                          apply hMul
                                          intro lhs
                                          sym =>
                                            fsteps_nogrp
                                            ftactic => (
                                              refine wp_call_of_spec _ _ ?_
                                              dsimp only [LeanQbe.T.vals, Arg.val]
                                              apply hMul
                                              intro rhs
                                              sym =>
                                                fsteps_nogrp
                                                ftactic => exact rfl)))
                          · intro Jsd hJsd
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact rfl
                              · ftactic => (
                                  refine wp_call_of_spec _ _ ?_
                                  dsimp only [LeanQbe.T.vals, Arg.val]
                                  apply hSub
                                  intro d
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => exact rfl))
                    · intro Jfd hJfd
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact rfl
                        · ftactic => (
                            refine wp_call_of_spec _ _ ?_
                            dsimp only [LeanQbe.T.vals, Arg.val]
                            apply hSub
                            intro d
                            sym =>
                              fsteps_nogrp
                              ftactic => exact rfl))
              · intro Jfe hJfe
                sym =>
                  fsteps_nogrp
                  · ftactic => (
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [LeanQbe.T.vals, Arg.val]
                      apply hMul
                      intro p
                      sym =>
                        fsteps_nogrp
                        ftactic => exact rfl)
                  · ftactic => exact rfl
                  · ftactic => exact rfl))

end LeanQbe.T.Examples.Kissat.Proofs.Restart
