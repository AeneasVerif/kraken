/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `hs_step_server_finished`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open scoped LeanQbe.T.FC

/-- `hs_step_server_finished(hs, in, in_len, out, out_len)` zeroes `*out_len` and invokes
`bssl_tls13_fail_closed` on `rc < 0`. -/
public theorem hs_step_server_finished_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInner : Γ.Has "hs_step_server_finished_inner" (hsStepServerFinishedInnerSpec ro))
    (hFail : Γ.Has "bssl_tls13_fail_closed" (bsslTls13FailClosedSpec ro)) :
    ∀ xs m Q X, hsStepServerFinishedSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_step_server_finished_body xs m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, outPtr, outLenPtr, ⟨⟩⟩ m Q X hspec
  dsimp only [hsStepServerFinishedSpec] at hspec
  unfold Func.wpRoInd hs_step_server_finished_body
  dsimp only [wpRoInd, vals, Arg.val]
  refine ⟨_, _, hInner _ _ _ _ hspec, fun ⟨rc, ⟨⟩⟩ m1 h1 => ?_, fun _ _ _ _ hx => hx⟩
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i32, i64]
  intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hneg : rc.toInt < 0 := by
      simp only [BitVec.slt, decide_eq_true_eq] at hlt; exact hlt
    rw [ite_eq_left hneg] at h1
    rcases h1 with ⟨R_ol, hreg, hcont⟩
    obtain ⟨bs, hbsL, hm1⟩ := region_to_eq_At hreg
    have hcell : (cell (t := i64) outLenPtr (BitVec.ofInt 64 (Int.ofBytes bs)) ⋆ R_ol) m1 :=
      sep_mono (fun _ h => by
        rw [cell_i64_eq]; unfold cell64; rw [toBytes_ofInt_ofBytes 64 8 rfl hbsL]; exact h) hm1
    obtain ⟨hst, hm2⟩ := store_cell (t := i64) 0#64 (by decide) hcell
    refine ⟨hst, _, _, hFail _ _ _ _ (hcont _ (by rwa [cell_i64_eq] at hm2)),
      fun () m3 hq => hJ () m3 hq, fun _ _ _ _ hx => hx⟩
  · have hpos : ¬ rc.toInt < 0 := by
      simp only [BitVec.slt, decide_eq_false_iff_not] at hge; exact hge
    rw [ite_eq_right hpos] at h1
    exact hJ () m1 h1

#assert_std3 hs_step_server_finished_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
