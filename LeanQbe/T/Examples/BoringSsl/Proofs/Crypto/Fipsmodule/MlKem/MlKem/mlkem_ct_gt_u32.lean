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
# FrameCalc V2.9 Functional & DOIT CT (`ObsSem.ct`) Proofs for `mlkem_ct_gt_u32`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem

private theorem ct_gt_u32_bv (a b : BitVec 32) :
    BitVec.setWidth 32 ((BitVec.setWidth 64 b - BitVec.setWidth 64 a) >>>
      ((BitVec.signExtend 64 (63 : BitVec 32)).toNat % 64)) =
      if a.toNat > b.toNat then 1#32 else 0#32 := by
  have ha := a.isLt
  have hb := b.isLt
  have hsh : (BitVec.signExtend 64 (63 : BitVec 32)).toNat % 64 = 63 := by decide
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_sub,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]
  by_cases hgt : a.toNat > b.toNat
  · simp only [hgt, ↓reduceIte, BitVec.toNat_ofNat]
    have hd : (2 ^ 64 - a.toNat + b.toNat) % 2 ^ 64 = 2 ^ 64 - a.toNat + b.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hd]; omega
  · simp only [hgt, ↓reduceIte, BitVec.toNat_ofNat]
    have hd : (2 ^ 64 - a.toNat + b.toNat) % 2 ^ 64 = b.toNat - a.toNat := by
      have : 2 ^ 64 - a.toNat + b.toNat = 2 ^ 64 + (b.toNat - a.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hd]; omega

/-- WP soundness proof for `mlkem_ct_gt_u32` against `mlkemCtGtU32Spec`. -/
public theorem mlkem_ct_gt_u32_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, mlkemCtGtU32Spec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_ct_gt_u32_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  unfold Func.wpRoInd mlkem_ct_gt_u32_body
  dsimp only
  repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
    lift1, lift2, i32, i64])
  dsimp only [wpRoInd, vals, Arg.val]
  rw [ct_gt_u32_bv a b]
  exact hQ

/-- `mlkem_ct_gt_u32` is DOIT constant-time (`Func.IsCTRo` over `ObsSem.ct`, empty trace `[]`). -/
public theorem mlkem_ct_gt_u32_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ mlkem_ct_gt_u32_body
      (Pub := Unit) (Sec := BitVec 32 × BitVec 32 × Mem 64)
      (fun _ sec => (sec.1, sec.2.1, ()))
      (fun _ sec => sec.2.2)
      (fun _ _ => True)
      (fun _ => []) := by
  intro _ ⟨a, b, m⟩ tr₀ _
  unfold Func.wpGenRo mlkem_ct_gt_u32_body
  dsimp only
  repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
    lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
  dsimp only [wpGenRo]
  simp

#assert_std3 mlkem_ct_gt_u32_wp
#assert_std3 mlkem_ct_gt_u32_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
