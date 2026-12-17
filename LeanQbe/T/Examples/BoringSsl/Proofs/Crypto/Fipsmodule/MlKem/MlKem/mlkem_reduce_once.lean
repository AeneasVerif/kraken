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
# FrameCalc V2.9 Functional & DOIT CT (`ObsSem.ct`) Proofs for `mlkem_reduce_once`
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

private theorem reduce_once_bv (x : BitVec 16) (hx : x.toNat < 2 * mlkemQ) :
    let sub : BitVec 16 := BitVec.setWidth 16 (BitVec.setWidth 32 x - (3329 : BitVec 32))
    let sh : BitVec 32 := (BitVec.setWidth 32 sub).sshiftRight ((15 : BitVec 32).toNat % 32)
    let mask : BitVec 16 := BitVec.setWidth 16 ((0 : BitVec 32) - sh)
    BitVec.setWidth 16 (BitVec.setWidth 32 sub +
      (BitVec.setWidth 32 mask &&& (3329 : BitVec 32))) =
      BitVec.ofNat 16 (reduceOnce x.toNat) := by
  have hq : mlkemQ = 3329 := rfl
  rw [hq] at hx
  dsimp only [reduceOnce, mlkemQ]
  have hsh : (15 : BitVec 32).toNat % 32 = 15 := by decide
  have h3329n : (3329 : BitVec 32).toNat = 3329 := rfl
  have h1n : (1 : BitVec 32).toNat = 1 := rfl
  have h0n : (0 : BitVec 32).toNat = 0 := rfl
  rw [hsh]
  have hsshr : ∀ (v : BitVec 16),
      (BitVec.setWidth 32 v).sshiftRight 15 = BitVec.setWidth 32 v >>> 15 := by
    intro v
    have hmsb : (BitVec.setWidth 32 v).msb = false := by
      rw [BitVec.msb_eq_decide]
      have hv := v.isLt
      have hlt : (BitVec.setWidth 32 v).toNat < 2 ^ 31 := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
      exact decide_eq_false (by omega)
    rw [BitVec.sshiftRight_eq_of_msb_false hmsb]
  rw [hsshr]
  by_cases hlt : x.toNat < 3329
  · simp only [hlt, ↓reduceIte]
    have hsub : (BitVec.setWidth 16 (BitVec.setWidth 32 x - (3329 : BitVec 32))).toNat =
        65536 - 3329 + x.toNat := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth, h3329n,
        Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]
      have h1 : (2 ^ 32 - 3329 + x.toNat) % 2 ^ 32 = 2 ^ 32 - 3329 + x.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1]; omega
    have hsh1 : (BitVec.setWidth 32 (BitVec.setWidth 16
        (BitVec.setWidth 32 x - (3329 : BitVec 32))) >>> 15) = (1 : BitVec 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, hsub, h1n,
        Nat.mod_eq_of_lt (by omega : 65536 - 3329 + x.toNat < 2 ^ 32),
        Nat.shiftRight_eq_div_pow]
      omega
    rw [hsh1]
    have hm1 : BitVec.setWidth 32 (BitVec.setWidth 16 ((0 : BitVec 32) - (1 : BitVec 32))) &&&
        (3329 : BitVec 32) = (3329 : BitVec 32) := by decide
    rw [hm1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, hsub, h3329n,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 65536 - 3329 + x.toNat < 2 ^ 32)]
    omega
  · simp only [hlt, ↓reduceIte]
    have hsub : (BitVec.setWidth 16 (BitVec.setWidth 32 x - (3329 : BitVec 32))).toNat =
        x.toNat - 3329 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth, h3329n,
        Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]
      have h1 : (2 ^ 32 - 3329 + x.toNat) % 2 ^ 32 = x.toNat - 3329 := by
        have : 2 ^ 32 - 3329 + x.toNat = 2 ^ 32 + (x.toNat - 3329) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have hsh0 : (BitVec.setWidth 32 (BitVec.setWidth 16
        (BitVec.setWidth 32 x - (3329 : BitVec 32))) >>> 15) = (0 : BitVec 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, hsub, h0n,
        Nat.mod_eq_of_lt (by omega : x.toNat - 3329 < 2 ^ 32), Nat.shiftRight_eq_div_pow]
      omega
    rw [hsh0]
    have hm0 : BitVec.setWidth 32 (BitVec.setWidth 16 ((0 : BitVec 32) - (0 : BitVec 32))) &&&
        (3329 : BitVec 32) = (0 : BitVec 32) := by decide
    rw [hm0]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, hsub, h0n,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.toNat - 3329 < 2 ^ 32)]
    omega

/-- WP soundness proof for `mlkem_reduce_once` against `mlkemReduceOnceSpec`. -/
public theorem mlkem_reduce_once_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, mlkemReduceOnceSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_reduce_once_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨hx, hQ⟩
  unfold Func.wpRoInd mlkem_reduce_once_body
  dsimp only
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32]; exact hp) ?_)
  dsimp only [wpRoInd, vals, Arg.val]
  have h3329 : BitVec.setWidth 32 (BitVec.setWidth 16 (3329 : BitVec 32)) = (3329 : BitVec 32) := by
    decide
  rw [h3329, reduce_once_bv x hx]
  exact hQ

/-- `mlkem_reduce_once` is DOIT constant-time (`Func.IsCTRo` over `ObsSem.ct`, empty trace `[]`). -/
public theorem mlkem_reduce_once_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ mlkem_reduce_once_body
      (Pub := Unit) (Sec := BitVec 16 × Mem 64)
      (fun _ sec => (sec.1, ()))
      (fun _ sec => sec.2)
      (fun _ _ => True)
      (fun _ => []) := by
  intro _ ⟨x, m⟩ tr₀ _
  unfold Func.wpGenRo mlkem_reduce_once_body
  dsimp only
  repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
    lift1, lift2, i16, i32]; refine ⟨by decide, ?_⟩)
  dsimp only [wpGenRo]
  simp

#assert_std3 mlkem_reduce_once_wp
#assert_std3 mlkem_reduce_once_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
