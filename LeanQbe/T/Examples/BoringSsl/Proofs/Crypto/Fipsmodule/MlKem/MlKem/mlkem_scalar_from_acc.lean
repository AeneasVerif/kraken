/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `mlkem_scalar_from_acc`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

private def accReducePrefix (out0 acc : Poly) (k : Nat) : Poly :=
  (List.range mlkemN).map fun i =>
    if i < k then acc.getD i 0 % mlkemQ else out0.getD i 0

private theorem accReducePrefix_zero (out0 acc : Poly) (hl : out0.length = mlkemN) :
    accReducePrefix out0 acc 0 = out0 := by
  unfold accReducePrefix
  apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem accReducePrefix_full (out0 acc : Poly) (hl : acc.length = mlkemN) :
    accReducePrefix out0 acc mlkemN = acc.map (· % mlkemQ) := by
  unfold accReducePrefix
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, h1, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < acc.length),
      Option.getD_some]

private theorem accReducePrefix_step (out0 acc : Poly) (k : Nat) (hk : k < mlkemN) :
    (accReducePrefix out0 acc k).set k (acc.getD k 0 % mlkemQ) =
      accReducePrefix out0 acc (k + 1) := by
  unfold accReducePrefix
  apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < mlkemN := by simp at h1; exact h1
    by_cases heq : i = k
    · subst heq; rw [List.getElem_set_self]
      simp [show i < i + 1 by omega]
    · rw [List.getElem_set_ne (Ne.symm heq)]
      simp only [List.getElem_map, List.getElem_range]
      by_cases hlt : i < k
      · simp [hlt, show i < k + 1 by omega]
      · simp [hlt, show ¬ (i < k + 1) by omega]

/-- WP soundness proof for `mlkem_scalar_from_acc` against `mlkemScalarFromAccSpec`. -/
public theorem mlkem_scalar_from_acc_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRed : Γ.Has "mlkem_reduce" mlkemReduceSpec) :
    ∀ xs m Q X, mlkemScalarFromAccSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_scalar_from_acc_body xs m Q X := by
  rintro ⟨outPtr, accPtr, ⟨⟩⟩ m Q X ⟨acc, R, ⟨haccL, haccB⟩, hm0, hQ⟩
  obtain ⟨out0, hout0L, hm0'⟩ := region512_to_scalar outPtr
    (R := array (t := i32) accPtr (polyToBv32 acc) ⋆ R) (by fperm hm0)
  unfold Func.wpRoInd mlkem_scalar_from_acc_body
  dsimp only
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 256 ∧
    (ScalarMem outPtr (accReducePrefix out0 acc i.toNat) ⋆
      array (t := i32) accPtr (polyToBv32 acc) ⋆ R) ml
  refine wpRoInd_loop_inv Inv (fun (i, ()) _ => 256 - i.toNat) (fun J hJ => ?_)
    (fun J (i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) m ⟨Nat.zero_le _, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, accReducePrefix_zero out0 acc hout0L]
      fperm hm0'⟩
  · rcases hI with ⟨hile, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    by_cases hlt : i < 256#64
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt
      have hiLt256 : i.toNat < 256 := hiLt
      have hcmp : BitVec.ult i (256 : BitVec 64) = true := by simp [BitVec.ult, hiLt256]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      have hm2 : i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h2n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat * 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64), Nat.mul_comm]
      have hm4 : i * (4 : BitVec 64) = BitVec.ofNat 64 (4 * i.toNat) := by
        have h4n : (4 : BitVec 64).toNat = 4 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h4n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat * 4 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 4 * i.toNat < 2 ^ 64), Nat.mul_comm]
      have haccL' : (polyToBv32 acc).length = 256 := by rw [polyToBv32, List.length_map, haccL]; rfl
      have hld := load_array32_at ro i.toNat (by rw [haccL']; exact hiLt256) (by fperm hml)
      have hget : (polyToBv32 acc)[i.toNat]'(by rw [haccL']; exact hiLt256) =
          BitVec.ofNat 32 (acc.getD i.toNat 0) := by
        simp only [polyToBv32, List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [haccL]; exact hiLt256), Option.getD_some]
      rw [hget] at hld
      have haccVal : (BitVec.ofNat 32 (acc.getD i.toNat 0)).toNat = acc.getD i.toNat 0 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (haccB i.toNat hiLt256)]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm4]; exact hld) ?_
      refine wpRoInd_call_m hRed ?_
      dsimp only [mlkemReduceSpec, vals, Arg.val]; rw [haccVal]
      have hcurL : (accReducePrefix out0 acc i.toNat).length = 256 := by
        simp [accReducePrefix, mlkemN]
      obtain ⟨hst, hml'⟩ := store_scalar_at i.toNat (acc.getD i.toNat 0 % mlkemQ)
        (by rw [hcurL]; exact hiLt256) (by fperm hml)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2]; exact hst) ?_
      dsimp only [Arg.val]; rw [hm2]
      repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64])
      dsimp only [wpRoInd, vals, Arg.val]
      have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hi1_eq]
      rw [accReducePrefix_step out0 acc i.toNat hiLt256] at hml'
      exact ih (i + 1#64, ()) _ hdec ⟨hi1Le, by rw [hi1Eq]; fperm hml'⟩
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      rw [hiEq, show (256 : Nat) = mlkemN from rfl, accReducePrefix_full out0 acc haccL] at hml
      exact hQ ml hml

#assert_std3 mlkem_scalar_from_acc_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
