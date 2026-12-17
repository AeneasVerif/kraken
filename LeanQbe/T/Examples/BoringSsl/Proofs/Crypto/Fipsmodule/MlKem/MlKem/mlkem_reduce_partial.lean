/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional & DOIT CT (`ObsSem.ct`) Proofs for `mlkem_reduce_partial`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem

private theorem reduce_partial_bv (x : BitVec 32) :
    x - BitVec.setWidth 32 ((BitVec.setWidth 64 x * (1290167 : BitVec 64)) >>>
      ((BitVec.signExtend 64 (32 : BitVec 32)).toNat % 64)) * (3329 : BitVec 32) =
      BitVec.ofNat 32 (reduceBarrettPartial x.toNat) := by
  have hx := x.isLt
  have hsh : (BitVec.signExtend 64 (32 : BitVec 32)).toNat % 64 = 32 := by decide
  rw [hsh]
  dsimp only [reduceBarrettPartial, mlkemQ, mlkemBarrettMult]
  have h1290 : (1290167 : BitVec 64).toNat = 1290167 := rfl
  have h3329n : (3329 : BitVec 32).toNat = 3329 := rfl
  have hprod : (BitVec.setWidth 64 x * (1290167 : BitVec 64)).toNat = x.toNat * 1290167 := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, h1290,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hqLt : (x.toNat * 1290167) / 2 ^ 32 < 2 ^ 32 := by omega
  have hq : (BitVec.setWidth 32 ((BitVec.setWidth 64 x * (1290167 : BitVec 64)) >>> 32)).toNat =
      (x.toNat * 1290167) / 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hprod, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hqLt]
  have hmulLe : ((x.toNat * 1290167) / 2 ^ 32) * 3329 ≤ x.toNat := by
    have h1 : ((x.toNat * 1290167) / 2 ^ 32) * 2 ^ 32 ≤ x.toNat * 1290167 :=
      Nat.div_mul_le_self _ _
    have h2 : ((x.toNat * 1290167) / 2 ^ 32) * 3329 * 2 ^ 32 ≤ x.toNat * (1290167 * 3329) := by
      have h3 := Nat.mul_le_mul_right 3329 h1
      calc ((x.toNat * 1290167) / 2 ^ 32) * 3329 * 2 ^ 32
          = ((x.toNat * 1290167) / 2 ^ 32) * 2 ^ 32 * 3329 := by
            rw [Nat.mul_assoc, Nat.mul_comm 3329 (2 ^ 32), ← Nat.mul_assoc]
        _ ≤ x.toNat * 1290167 * 3329 := h3
        _ = x.toNat * (1290167 * 3329) := Nat.mul_assoc _ _ _
    have h4 : x.toNat * (1290167 * 3329) ≤ x.toNat * 2 ^ 32 :=
      Nat.mul_le_mul_left _ (by decide)
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h2 h4) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_mul, hq, h3329n, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : ((x.toNat * 1290167) / 2 ^ 32) * 3329 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : x.toNat - ((x.toNat * 1290167) / 2 ^ 32) * 3329 < 2 ^ 32)]
  have : 2 ^ 32 - ((x.toNat * 1290167) / 2 ^ 32) * 3329 + x.toNat =
      2 ^ 32 + (x.toNat - ((x.toNat * 1290167) / 2 ^ 32) * 3329) := by omega
  rw [this, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega : x.toNat - ((x.toNat * 1290167) / 2 ^ 32) * 3329 < 2 ^ 32)]

/-- WP soundness proof for `mlkem_reduce_partial` against `mlkemReducePartialSpec`. -/
public theorem mlkem_reduce_partial_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, mlkemReducePartialSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_reduce_partial_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ
  unfold Func.wpRoInd mlkem_reduce_partial_body
  dsimp only
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  dsimp only [wpRoInd, vals, Arg.val]
  have h3329 : BitVec.setWidth 32 (BitVec.setWidth 16 (3329 : BitVec 32)) = (3329 : BitVec 32) := by
    decide
  rw [h3329, reduce_partial_bv x]
  exact hQ

/-- `mlkem_reduce_partial` is DOIT constant-time (`Func.IsCTRo` over `ObsSem.ct`, trace `[]`). -/
public theorem mlkem_reduce_partial_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ mlkem_reduce_partial_body
      (Pub := Unit) (Sec := BitVec 32 × Mem 64)
      (fun _ sec => (sec.1, ()))
      (fun _ sec => sec.2)
      (fun _ _ => True)
      (fun _ => []) := by
  intro _ ⟨x, m⟩ tr₀ _
  unfold Func.wpGenRo mlkem_reduce_partial_body
  dsimp only
  repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
    lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
  dsimp only [wpGenRo]
  simp

#assert_std3 mlkem_reduce_partial_wp
#assert_std3 mlkem_reduce_partial_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
