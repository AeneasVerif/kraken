/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional & DOIT CT Proofs for `keccak_rotl64`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open scoped LeanQbe.T.FC

/-- WP soundness proof for `keccak_rotl64` against `keccakRotl64Spec`. -/
public theorem keccak_rotl64_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, keccakRotl64Spec xs m Q X →
      Func.wpRoInd ro Γ Ψ keccak_rotl64_body xs m Q X := by
  rintro ⟨x, r, ⟨⟩⟩ m Q X ⟨hr1, hr2, hQ⟩
  unfold Func.wpRoInd keccak_rotl64_body
  sym => fsteps_nogrp; tactic =>
    rw [show (64 : BitVec 32) = 64#32 from rfl, rotl64_bv_eq x r hr1 hr2]
    exact hQ

/-- `keccak_rotl64` is zero-leakage DOIT constant-time (`Func.IsCTRo`, trace `[]`). -/
public theorem keccak_rotl64_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ keccak_rotl64_body
      (Pub := BitVec 32) (Sec := BitVec 64)
      (fun r x => (x, r, ())) (fun _ _ => ∅) (fun _ _ => True) (fun _ => []) := by
  intro r x tr₀ _
  dsimp only [Func.wpGenRo, keccak_rotl64_body]
  rw [wpGenRo_ct_let_eq]; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32, i64]
  refine ⟨by decide, ?_⟩
  rw [wpGenRo_ct_let_eq]; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
  refine ⟨by decide, ?_⟩
  rw [wpGenRo_ct_let_eq]; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i32]
  refine ⟨by decide, ?_⟩
  rw [wpGenRo_ct_let_eq]; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32, i64]
  refine ⟨by decide, ?_⟩
  rw [wpGenRo_ct_let_eq]; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
  refine ⟨by decide, ?_⟩
  rw [wpGenRo_ct_let_eq]; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
  refine ⟨by decide, ?_⟩
  simp [wpGenRo]

#assert_std3 keccak_rotl64_wp
#assert_std3 keccak_rotl64_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
