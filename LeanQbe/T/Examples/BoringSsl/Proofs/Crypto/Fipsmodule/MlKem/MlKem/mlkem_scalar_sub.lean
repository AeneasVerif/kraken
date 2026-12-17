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
# FrameCalc V2.9 Functional & DOIT CT (`ObsSem.ct`) Proofs for `mlkem_scalar_sub`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

private def polySubPrefix (a b : Poly) (k : Nat) : Poly :=
  (List.range mlkemN).map fun i =>
    if i < k then (a.getD i 0 + mlkemQ - b.getD i 0) % mlkemQ else a.getD i 0

private theorem polySubPrefix_zero (a b : Poly) (hl : a.length = mlkemN) :
    polySubPrefix a b 0 = a := by
  unfold polySubPrefix
  apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem polySubPrefix_full (a b : Poly) (hb : ∀ i < mlkemN, b.getD i 0 < mlkemQ) :
    polySubPrefix a b mlkemN = polySub a b := by
  unfold polySubPrefix polySub
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, h1, ↓reduceIte,
      Nat.mod_eq_of_lt (hb i h1)]

private theorem polySubPrefix_step (a b : Poly) (k : Nat) (hk : k < mlkemN) :
    (polySubPrefix a b k).set k ((a.getD k 0 + mlkemQ - b.getD k 0) % mlkemQ) =
      polySubPrefix a b (k + 1) := by
  unfold polySubPrefix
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

private theorem bv64_mul2_eq (i : BitVec 64) (hi : i.toNat < 256) :
    i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
  have h2n : (2 : BitVec 64).toNat = 2 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, h2n, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i.toNat * 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64), Nat.mul_comm]

/-- WP soundness proof for `mlkem_scalar_sub` against `mlkemScalarSubSpec`. -/
public theorem mlkem_scalar_sub_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hOnce : Γ.Has "mlkem_reduce_once" mlkemReduceOnceSpec) :
    ∀ xs m Q X, mlkemScalarSubSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_scalar_sub_body xs m Q X := by
  rintro ⟨lhsPtr, rhsPtr, ⟨⟩⟩ m Q X ⟨a, b, R, ⟨haL, haB⟩, ⟨hbL, hbB⟩, hm0, hQ⟩
  unfold Func.wpRoInd mlkem_scalar_sub_body
  dsimp only
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 256 ∧ (ScalarMem lhsPtr (polySubPrefix a b i.toNat) ⋆ ScalarMem rhsPtr b ⋆ R) ml
  refine wpRoInd_loop_inv Inv (fun (i, ()) _ => 256 - i.toNat) (fun J hJ => ?_)
    (fun J (i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) m ⟨Nat.zero_le _, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, polySubPrefix_zero a b haL]; exact hm0⟩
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
      have hcurL : (polySubPrefix a b i.toNat).length = 256 := by simp [polySubPrefix, mlkemN]
      have hgetCur : (polySubPrefix a b i.toNat).getD i.toNat 0 = a.getD i.toNat 0 := by
        simp [polySubPrefix, mlkemN, hiLt256]
      have hldL := load_scalar_at ro i.toNat (by rw [hcurL]; exact hiLt256) (by fperm hml)
      rw [hgetCur] at hldL
      have hldR := load_scalar_at ro i.toNat (by rw [hbL]; exact hiLt256) (by fperm hml)
      have hm2 := bv64_mul2_eq i hiLt256
      have ha_i : a.getD i.toNat 0 < mlkemQ := haB i.toNat hiLt256
      have hb_i : b.getD i.toNat 0 < mlkemQ := hbB i.toNat hiLt256
      have hq : mlkemQ = 3329 := rfl
      have hdiffToNat : (BitVec.setWidth 16
          (BitVec.setWidth 32 (BitVec.ofNat 16 (a.getD i.toNat 0)) + (3329 : BitVec 32) -
            BitVec.setWidth 32 (BitVec.ofNat 16 (b.getD i.toNat 0)))).toNat =
          a.getD i.toNat 0 + mlkemQ - b.getD i.toNat 0 := by
        have h3329n : (3329 : BitVec 32).toNat = 3329 := rfl
        rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_setWidth,
          BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h3329n]
        rw [Nat.mod_eq_of_lt (by omega : a.getD i.toNat 0 < 2 ^ 16),
          Nat.mod_eq_of_lt (by omega : a.getD i.toNat 0 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : b.getD i.toNat 0 < 2 ^ 16),
          Nat.mod_eq_of_lt (by omega : b.getD i.toNat 0 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : a.getD i.toNat 0 + 3329 < 2 ^ 32)]
        have h1 : 2 ^ 32 - b.getD i.toNat 0 + (a.getD i.toNat 0 + 3329) =
            2 ^ 32 + (a.getD i.toNat 0 + 3329 - b.getD i.toNat 0) := by omega
        rw [h1, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : a.getD i.toNat 0 + 3329 - b.getD i.toNat 0 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : a.getD i.toNat 0 + 3329 - b.getD i.toNat 0 < 2 ^ 16), hq]
      repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i16, i32, i64])
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2]; exact hldL) ?_
      repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i16, i32, i64])
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2]; exact hldR) ?_
      repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i16, i32, i64])
      have h3329 : BitVec.setWidth 32 (BitVec.setWidth 16 (3329 : BitVec 32)) =
        (3329 : BitVec 32) := by
        decide
      refine wpRoInd_call_m hOnce ⟨by dsimp only [Arg.val]; rw [h3329, hdiffToNat]; omega, ?_⟩
      dsimp only [Arg.val]; rw [h3329, hdiffToNat, reduceOnce_eq _ (by omega)]
      obtain ⟨hst, hml'⟩ := store_scalar_at i.toNat
        ((a.getD i.toNat 0 + mlkemQ - b.getD i.toNat 0) % mlkemQ)
        (by rw [hcurL]; exact hiLt256) (by fperm hml)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2]; exact hst) ?_
      dsimp only [Arg.val]; rw [hm2]
      repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64])
      dsimp only [wpRoInd, vals, Arg.val]
      have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hi1_eq]
      rw [polySubPrefix_step a b i.toNat hiLt256] at hml'
      exact ih (i + 1#64, ()) _ hdec ⟨hi1Le, by rw [hi1Eq]; fperm hml'⟩
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      rw [hiEq, show (256 : Nat) = mlkemN from rfl, polySubPrefix_full a b hbB] at hml
      exact hQ ml hml

/-- `mlkem_scalar_sub` is DOIT constant-time (`Func.IsCTRo` over `ObsSem.ct`). -/
public theorem mlkem_scalar_sub_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace)
    (hOnceCt : ∀ (x : BitVec 16) (m : Mem 64) (tr : LeakTrace)
      (Q : PostG LeakTrace [i16]) (X : XPostG LeakTrace),
      Q (BitVec.ofNat 16 (reduceOnce x.toNat), ()) m tr →
      Γ.call "mlkem_reduce_once" [i16] [i16] (x, ()) m tr Q X) :
    Func.IsCTRo ro Γ Ψ mlkem_scalar_sub_body
      (Pub := BitVec 64 × BitVec 64)
      (Sec := Poly × Poly × Mem 64)
      (fun pub _ => (pub.1, pub.2, ()))
      (fun _ sec => sec.2.2)
      (fun pub sec =>
        sec.1.length = 256 ∧ sec.2.1.length = 256 ∧
        ∃ R, (ScalarMem pub.1 sec.1 ⋆ ScalarMem pub.2 sec.2.1 ⋆ R) sec.2.2)
      (fun pub =>
        (List.range 256).flatMap (fun i =>
          [.branch true, .load i16 (pub.1 + BitVec.ofNat 64 (2 * i)),
           .load i16 (pub.2 + BitVec.ofNat 64 (2 * i)), .call "mlkem_reduce_once",
           .store i16 (pub.1 + BitVec.ofNat 64 (2 * i))]) ++ [.branch false]) := by
  intro ⟨lhsPtr, rhsPtr⟩ ⟨a0, b, m0⟩ tr₀ ⟨ha0L, hbL, ⟨R, hm0⟩⟩
  unfold Func.wpGenRo mlkem_scalar_sub_body
  dsimp only
  let stepEv : Nat → LeakTrace := fun k =>
    [.branch true, .load i16 (lhsPtr + BitVec.ofNat 64 (2 * k)),
     .load i16 (rhsPtr + BitVec.ofNat 64 (2 * k)), .call "mlkem_reduce_once",
     .store i16 (lhsPtr + BitVec.ofNat 64 (2 * k))]
  let Inv : Tup Val [i64] → Mem 64 → LeakTrace → Prop := fun (i, ()) ml tr =>
    i.toNat ≤ 256 ∧
    (∃ a : Poly, a.length = 256 ∧ (ScalarMem lhsPtr a ⋆ ScalarMem rhsPtr b ⋆ R) ml) ∧
    tr = tr₀ ++ (List.range i.toNat).flatMap stepEv
  refine mlkem_ct_loop_inv Inv (fun (i, ()) _ _ => 256 - i.toNat) (fun J hJ => ?_)
    (fun J (i, ()) ml tr hI ih => ?_)
  · dsimp only [wpGenRo, vals, Arg.val]
    exact hJ (0#64, ()) m0 tr₀ ⟨Nat.zero_le _, ⟨a0, ha0L, hm0⟩, by simp⟩
  · rcases hI with ⟨hile, ⟨a, haL, hml⟩, rfl⟩
    dsimp only [Blocks.get]
    refine mlkem_ct_let ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    refine ⟨by decide, mlkem_ct_jnz (fun hlt => ?_) (fun hge => ?_)⟩
    · have hiLt : i.toNat < 256 := bv_ult_true_lt hlt
      have hm2 := bv64_mul2_eq i hiLt
      have hldL := load_scalar_at ro i.toNat (by rw [haL]; exact hiLt) (by fperm hml)
      have hldR := load_scalar_at ro i.toNat (by rw [hbL]; exact hiLt) (by fperm hml)
      repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i16, i32, i64]; refine ⟨by decide, ?_⟩)
      refine mlkem_ct_load (by dsimp only [Arg.val]; rw [hm2]; exact hldL) ?_
      dsimp only [Arg.val]; rw [hm2]
      repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i16, i32, i64]; refine ⟨by decide, ?_⟩)
      refine mlkem_ct_load (by dsimp only [Arg.val]; rw [hm2]; exact hldR) ?_
      dsimp only [Arg.val]; rw [hm2]
      repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i16, i32, i64]; refine ⟨by decide, ?_⟩)
      refine mlkem_ct_call (hOnceCt _ _ _ _ _ ?_)
      let newV := reduceOnce (BitVec.setWidth 16
          (BitVec.setWidth 32 (BitVec.ofNat 16 (a.getD i.toNat 0)) +
            BitVec.setWidth 32 (BitVec.setWidth 16 (3329 : BitVec 32)) -
            BitVec.setWidth 32 (BitVec.ofNat 16 (b.getD i.toNat 0)))).toNat
      obtain ⟨hst, hml'⟩ := store_scalar_at i.toNat newV
        (by rw [haL]; exact hiLt) (by fperm hml)
      refine mlkem_ct_store (by (try dsimp only [Arg.val]); (try rw [hm2]); exact hst) ?_
      (try dsimp only [Arg.val]); (try rw [hm2])
      repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      dsimp only [wpGenRo, vals, Arg.val]
      have hi1 := bv64_add_sext1_toNat (bv_ult_true_lt hlt)
      refine ih (i + BitVec.signExtend 64 (1 : BitVec 32), ()) _ _
        (by dsimp only; rw [hi1]; omega)
        ⟨by omega, ⟨a.set i.toNat newV, by rw [List.length_set, haL], by fperm hml'⟩, ?_⟩
      dsimp only [Arg.val] at hlt
      rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton, hlt]
      simp only [stepEv, List.append_assoc, List.cons_append, List.nil_append]
    · have hiEq : i.toNat = 256 := by have h := bv_ult_false_le hge; simp at h; omega
      dsimp only [wpGenRo]
      dsimp only [Arg.val] at hge
      rw [hiEq, hge]
      simp [stepEv, List.append_assoc]

#assert_std3 mlkem_scalar_sub_wp
#assert_std3 mlkem_scalar_sub_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
