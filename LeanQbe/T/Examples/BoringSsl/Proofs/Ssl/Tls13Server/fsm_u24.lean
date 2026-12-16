/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `fsm_u24` (`Proofs.Ssl.Tls13Server.fsm_u24`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open scoped LeanQbe.T.FC

public theorem fsm_u24_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, fsmU24Spec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ fsm_u24_body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨b0, b1, b2, hr, hQ⟩
  have hsp : bytes p [b0, b1, b2] =
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
       cell (t := i8) (p + 2#64) b2.toBitVec) := by
    rw [bytes_cons_eq_cell_i8 p b0 [b1, b2] (by simp),
      bytes_cons_eq_cell_i8 (p + 1#64) b1 [b2] (by simp),
      bytes_cons_eq_cell_i8 (p + 1#64 + 1#64) b2 [] (by simp), bytes_nil_eq_emp, sep_emp,
      BitVec.add_assoc, show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl, sep_assoc]
  dsimp only [Func.wpRoInd, fsm_u24_body]
  rcases hr with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · change (bytes p [b0, b1, b2] ⋆ R) m at hm; rw [hsp] at hm
    sym => fsteps
  · change (bytes p [b0, b1, b2] ⋆ R_ro) ro.mem at hro; rw [hsp] at hro
    sym => fsteps

#assert_std3 fsm_u24_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
