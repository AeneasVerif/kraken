/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `hs_sf_install_app`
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

/-- `hs_sf_install_app(hs, out, out_len)` sequentially composes
`hs_sf_derive_app → bssl_tls13_derive_resumption_secret → hs_sf_set_read → hs_sf_set_write`. -/
public theorem hs_sf_install_app_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDerive : Γ.Has "hs_sf_derive_app" (hsSfDeriveAppSpec ro))
    (hRes : Γ.Has "bssl_tls13_derive_resumption_secret" (bsslTls13DeriveResumptionSecretSpec ro))
    (hRead : Γ.Has "hs_sf_set_read" (hsSfSetReadSpec ro))
    (hWrite : Γ.Has "hs_sf_set_write" (hsSfSetWriteSpec ro)) :
    ∀ xs m Q X, hsSfInstallAppSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_sf_install_app_body xs m Q X := by
  rintro ⟨hsPtr, outPtr, outLenPtr, ⟨⟩⟩ m Q X hspec
  dsimp only [hsSfInstallAppSpec] at hspec
  unfold Func.wpRoInd hs_sf_install_app_body
  dsimp only [wpRoInd, vals, Arg.val]
  exact ⟨_, _, hDerive _ _ _ _ hspec, fun ⟨rc1, ⟨⟩⟩ m1 h1 => by
    dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
    refine ⟨fun hne => ?_, fun heq => ?_⟩
    · have hne' : rc1 ≠ 1#32 := by simpa using hne
      rw [ite_eq_left hne'] at h1; exact h1
    · have heq' : rc1 = 1#32 := by simpa using heq
      rw [ite_eq_right (fun h => h heq')] at h1
      exact ⟨_, _, hRes _ _ _ _ h1, fun ⟨resOk, ⟨⟩⟩ m2 h2 => by
        dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
          CmpOp.evalBits, i32]
        refine ⟨fun h0 => ?_, fun hnz => ?_⟩
        · have h0' : resOk = 0#32 := by simpa using h0
          rw [ite_eq_left h0'] at h2; exact h2
        · have hnz' : resOk ≠ 0#32 := by simpa using hnz
          rw [ite_eq_right hnz'] at h2
          exact ⟨_, _, hRead _ _ _ _ h2, fun ⟨rc2, ⟨⟩⟩ m3 h3 => by
            dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
              CmpOp.evalBits, i32]
            refine ⟨fun hne2 => ?_, fun heq2 => ?_⟩
            · have hne2' : rc2 ≠ 1#32 := by simpa using hne2
              rw [ite_eq_left hne2'] at h3; exact h3
            · have heq2' : rc2 = 1#32 := by simpa using heq2
              rw [ite_eq_right (fun h => h heq2')] at h3
              exact ⟨_, _, hWrite _ _ _ _ h3, fun r m4 h4 => h4, fun _ _ _ _ hx => hx⟩,
            fun _ _ _ _ hx => hx⟩,
        fun _ _ _ _ hx => hx⟩,
    fun _ _ _ _ hx => hx⟩

#assert_std3 hs_sf_install_app_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
