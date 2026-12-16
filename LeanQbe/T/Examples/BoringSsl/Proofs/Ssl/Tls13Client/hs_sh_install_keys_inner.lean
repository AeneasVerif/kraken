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
# WP Soundness Proof for `hs_sh_install_keys_inner`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open scoped LeanQbe.T.FC

/-- `hs_sh_install_keys_inner(hs, in, in_len)` sequentially composes
`hs_sh_run_ecdh_ks_inner → hs_sh_set_read_inner → hs_sh_set_write_inner`. -/
public theorem hs_sh_install_keys_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hEcdh : Γ.Has "hs_sh_run_ecdh_ks_inner" (hsShRunEcdhKsInnerSpec ro))
    (hRead : Γ.Has "hs_sh_set_read_inner" (hsShSetReadInnerSpec ro))
    (hWrite : Γ.Has "hs_sh_set_write_inner" (hsShSetWriteInnerSpec ro)) :
    ∀ xs m Q X, hsShInstallKeysInnerSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_sh_install_keys_inner_body xs m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, ⟨⟩⟩ m Q X hspec
  dsimp only [hsShInstallKeysInnerSpec] at hspec
  unfold Func.wpRoInd hs_sh_install_keys_inner_body
  dsimp only [wpRoInd, vals, Arg.val]
  exact ⟨_, _, hEcdh _ _ _ _ hspec, fun ⟨rc1, ⟨⟩⟩ m1 h1 => by
    dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
    refine ⟨fun hne => ?_, fun heq => ?_⟩
    · have hne' : rc1 ≠ 1#32 := by simpa using hne
      rw [ite_eq_left hne'] at h1; exact h1
    · have heq' : rc1 = 1#32 := by simpa using heq
      rw [ite_eq_right (fun h => h heq')] at h1
      exact ⟨_, _, hRead _ _ _ _ h1, fun ⟨rc2, ⟨⟩⟩ m2 h2 => by
        dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
        refine ⟨fun hne2 => ?_, fun heq2 => ?_⟩
        · have hne2' : rc2 ≠ 1#32 := by simpa using hne2
          rw [ite_eq_left hne2'] at h2; exact h2
        · have heq2' : rc2 = 1#32 := by simpa using heq2
          rw [ite_eq_right (fun h => h heq2')] at h2
          exact ⟨_, _, hWrite _ _ _ _ h2, fun r m3 h3 => h3, fun _ _ _ _ hx => hx⟩,
        fun _ _ _ _ hx => hx⟩,
    fun _ _ _ _ hx => hx⟩

#assert_std3 hs_sh_install_keys_inner_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
