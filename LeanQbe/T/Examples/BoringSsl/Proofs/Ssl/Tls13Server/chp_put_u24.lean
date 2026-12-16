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
# WP Soundness Proof for `chp_put_u24` (`Proofs.Ssl.Tls13Server.chp_put_u24`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open scoped LeanQbe.T.FC

public theorem chp_put_u24_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, chpPutU24Spec xs m Q X →
      Func.wpRoInd ro Γ Ψ chp_put_u24_body xs m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨old, hold, hm⟩ := region_sep_elim hm
  match old, hold with
  | [o0, o1, o2], _ =>
    change (bytes p [o0, o1, o2] ⋆ R) m at hm
    rw [bytes_cons_eq_cell_i8 p o0 [o1, o2] (by simp),
        bytes_cons_eq_cell_i8 (p + 1#64) o1 [o2] (by simp),
        bytes_cons_eq_cell_i8 (p + 1#64 + 1#64) o2 [] (by simp), bytes_nil_eq_emp] at hm
    dsimp only [Func.wpRoInd, chp_put_u24_body]
    sym =>
      fsteps
      tactic =>
        change (bytes p (u24BeBytes v) ⋆ R) _
        rw [u24BeBytes_eq, bytes_cons_eq_cell_i8 p _ _ (by simp),
            bytes_cons_eq_cell_i8 (p + 1#64) _ _ (by simp),
            bytes_cons_eq_cell_i8 (p + 1#64 + 1#64) _ _ (by simp), bytes_nil_eq_emp,
            ← u24_byte_hi v, ← u24_byte_mid v, ← u24_byte_lo v]
        framecalc

#assert_std3 chp_put_u24_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
