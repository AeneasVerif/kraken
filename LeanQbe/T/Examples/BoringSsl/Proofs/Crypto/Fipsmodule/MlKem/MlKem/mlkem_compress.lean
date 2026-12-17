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
# FrameCalc V2.9 Functional & DOIT CT (`ObsSem.ct`) Proofs for `mlkem_compress`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak

private theorem compress_bv_eq (x : BitVec 16) (bits : BitVec 32)
    (hbits : bits.toNat = 1 ∨ bits.toNat = 4 ∨ bits.toNat = 10) (hx : x.toNat < mlkemQ) :
    let shifted : BitVec 32 := BitVec.setWidth 32 x <<< (bits.toNat % 32)
    let prod : BitVec 64 := BitVec.setWidth 64 shifted * (1290167 : BitVec 64)
    let quot : BitVec 32 := BitVec.setWidth 32 (prod >>>
      ((BitVec.signExtend 64 (32 : BitVec 32)).toNat % 64))
    let rem : BitVec 32 := shifted - quot * (3329 : BitVec 32)
    let q1 : BitVec 32 := quot + (if rem.toNat > (1664 : BitVec 32).toNat then 1#32 else 0#32)
    let q2 : BitVec 32 := q1 +
      (if rem.toNat > ((3329 : BitVec 32) + (1664 : BitVec 32)).toNat then 1#32 else 0#32)
    BitVec.setWidth 16 (q2 &&& (((1 : BitVec 32) <<< (bits.toNat % 32)) - (1 : BitVec 32))) =
      BitVec.ofNat 16 (compress bits.toNat x.toNat) := by
  have hq : mlkemQ = 3329 := rfl
  rw [hq] at hx
  rw [← compress_barrett_eq bits.toNat x.toNat hbits (by rw [hq]; exact hx)]
  dsimp only [compressBarrett, mlkemQ, mlkemHalfQ, mlkemBarrettMult]
  have hsh32 : (BitVec.signExtend 64 (32 : BitVec 32)).toNat % 64 = 32 := by decide
  rw [hsh32]
  have hdLe : bits.toNat ≤ 10 := by omega
  have h2dLe : 2 ^ bits.toNat ≤ 1024 := by
    rcases hbits with h | h | h <;> simp [h]
  have hshMod : bits.toNat % 32 = bits.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hshMod]
  have hxMulLe : x.toNat * 2 ^ bits.toNat < 3329 * 1024 := by
    have h1 : x.toNat * 2 ^ bits.toNat ≤ x.toNat * 1024 := Nat.mul_le_mul_left _ h2dLe
    omega
  have hshifted : (BitVec.setWidth 32 x <<< bits.toNat).toNat = x.toNat * 2 ^ bits.toNat := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : x.toNat * 2 ^ bits.toNat < 2 ^ 32)]
  have h1290 : (1290167 : BitVec 64).toNat = 1290167 := rfl
  have h3329n : (3329 : BitVec 32).toNat = 3329 := rfl
  have hprod : (BitVec.setWidth 64 (BitVec.setWidth 32 x <<< bits.toNat) *
      (1290167 : BitVec 64)).toNat = (x.toNat * 2 ^ bits.toNat) * 1290167 := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, hshifted, h1290,
      Nat.mod_eq_of_lt (by omega : x.toNat * 2 ^ bits.toNat < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hqVal : (BitVec.setWidth 32
      ((BitVec.setWidth 64 (BitVec.setWidth 32 x <<< bits.toNat) *
        (1290167 : BitVec 64)) >>> 32)).toNat =
      ((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hprod, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : ((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 < 2 ^ 32)]
  have hmulLe : (((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32) * 3329 ≤
      x.toNat * 2 ^ bits.toNat := by
    have h1 := Nat.div_mul_le_self ((x.toNat * 2 ^ bits.toNat) * 1290167) (2 ^ 32)
    have h2 : (((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32) * 3329 * 2 ^ 32 ≤
        (x.toNat * 2 ^ bits.toNat) * (1290167 * 3329) := by
      have h3 := Nat.mul_le_mul_right 3329 h1
      calc (((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32) * 3329 * 2 ^ 32
          = (((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32) * 2 ^ 32 * 3329 := by
            rw [Nat.mul_assoc, Nat.mul_comm 3329 (2 ^ 32), ← Nat.mul_assoc]
        _ ≤ (x.toNat * 2 ^ bits.toNat) * 1290167 * 3329 := h3
        _ = (x.toNat * 2 ^ bits.toNat) * (1290167 * 3329) := Nat.mul_assoc _ _ _
    have h4 : (x.toNat * 2 ^ bits.toNat) * (1290167 * 3329) ≤
        (x.toNat * 2 ^ bits.toNat) * 2 ^ 32 := Nat.mul_le_mul_left _ (by decide)
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h2 h4) (by decide)
  have hremVal : ((BitVec.setWidth 32 x <<< bits.toNat) -
      BitVec.setWidth 32 ((BitVec.setWidth 64 (BitVec.setWidth 32 x <<< bits.toNat) *
        (1290167 : BitVec 64)) >>> 32) * (3329 : BitVec 32)).toNat =
      x.toNat * 2 ^ bits.toNat - (((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32) * 3329 := by
    rw [BitVec.toNat_sub, hshifted, BitVec.toNat_mul, hqVal, h3329n,
      Nat.mod_eq_of_lt (by omega :
        (((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32) * 3329 < 2 ^ 32)]
    have hsub : 2 ^ 32 - (((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32) * 3329 +
        x.toNat * 2 ^ bits.toNat =
        2 ^ 32 + (x.toNat * 2 ^ bits.toNat -
          (((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32) * 3329) := by omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmask : (((1 : BitVec 32) <<< bits.toNat) - (1 : BitVec 32)) =
      BitVec.ofNat 32 (2 ^ bits.toNat - 1) := by
    rcases hbits with h | h | h <;> rw [h] <;> decide
  have hq2Lt : ((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 + 2 < 2 ^ 32 := by omega
  have hc1 : (1664 : BitVec 32).toNat = 1664 := rfl
  have hc2 : ((3329 : BitVec 32) + (1664 : BitVec 32)).toNat = 3329 + 1664 := by decide
  rw [hremVal, hc1, hc2, hmask]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_add, hqVal]
  have hif1 : (if x.toNat * 2 ^ bits.toNat -
      ((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 * 3329 > 1664 then 1#32 else 0#32).toNat =
      if x.toNat * 2 ^ bits.toNat -
        ((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 * 3329 > 1664 then 1 else 0 := by
    split <;> rfl
  have hif2 : (if x.toNat * 2 ^ bits.toNat -
      ((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 * 3329 > 3329 + 1664
      then 1#32 else 0#32).toNat =
      if x.toNat * 2 ^ bits.toNat -
        ((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 * 3329 > 3329 + 1664 then 1 else 0 := by
    split <;> rfl
  rw [hif1, hif2]
  let q := ((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 +
    (if x.toNat * 2 ^ bits.toNat -
      ((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 * 3329 > 1664 then 1 else 0) +
    (if x.toNat * 2 ^ bits.toNat -
      ((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 * 3329 > 3329 + 1664 then 1 else 0)
  have hmod1 : ((((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 +
      (if x.toNat * 2 ^ bits.toNat -
        ((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 * 3329 > 1664 then 1 else 0)) % 2 ^ 32 +
      (if x.toNat * 2 ^ bits.toNat -
        ((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 * 3329 > 3329 + 1664 then 1 else 0)) %
      2 ^ 32 = q := by
    have hlt1 : ((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 +
        (if x.toNat * 2 ^ bits.toNat -
          ((x.toNat * 2 ^ bits.toNat) * 1290167) / 2 ^ 32 * 3329 > 1664 then 1 else 0) < 2 ^ 32 :=
            by
      split <;> omega
    have hlt2 : q < 2 ^ 32 := by dsimp only [q]; split <;> split <;> omega
    rw [Nat.mod_eq_of_lt hlt1]; exact Nat.mod_eq_of_lt hlt2
  rw [hmod1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 ^ bits.toNat - 1 < 2 ^ 32),
    Nat.and_two_pow_sub_one_eq_mod]
  change (q % 2 ^ bits.toNat) % 2 ^ 16 = (q % 2 ^ bits.toNat) % 2 ^ 16
  rfl

/-- WP soundness proof for `mlkem_compress` against `mlkemCompressSpec`. -/
public theorem mlkem_compress_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGt : Γ.Has "mlkem_ct_gt_u32" mlkemCtGtU32Spec) :
    ∀ xs m Q X, mlkemCompressSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_compress_body xs m Q X := by
  rintro ⟨x, bits, ⟨⟩⟩ m Q X ⟨hbits, hx, hQ⟩
  unfold Func.wpRoInd mlkem_compress_body
  dsimp only
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
    exact hp) ?_)
  refine wpRoInd_call_m hGt ?_
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
    exact hp) ?_)
  refine wpRoInd_call_m hGt ?_
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
    exact hp) ?_)
  dsimp only [wpRoInd, vals, Arg.val]
  have h3329 : BitVec.setWidth 32 (BitVec.setWidth 16 (3329 : BitVec 32)) = (3329 : BitVec 32) := by
    decide
  have h1664 : BitVec.setWidth 32 (BitVec.setWidth 16 (1664 : BitVec 32)) = (1664 : BitVec 32) := by
    decide
  simp only [h3329, h1664]
  rw [compress_bv_eq x bits hbits hx]
  exact hQ

/-- `mlkem_compress` is DOIT constant-time (`Func.IsCTRo` over `ObsSem.ct`). -/
public theorem mlkem_compress_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace)
    (hGtCt : ∀ (a b : BitVec 32) (m : Mem 64) (tr : LeakTrace)
      (Q : PostG LeakTrace [i32]) (X : XPostG LeakTrace),
      Q (if a.toNat > b.toNat then 1#32 else 0#32, ()) m tr →
      Γ.call "mlkem_ct_gt_u32" [i32, i32] [i32] (a, b, ()) m tr Q X) :
    Func.IsCTRo ro Γ Ψ mlkem_compress_body
      (Pub := BitVec 32) (Sec := BitVec 16 × Mem 64)
      (fun pub sec => (sec.1, pub, ()))
      (fun _ sec => sec.2)
      (fun _ _ => True)
      (fun _ => [.call "mlkem_ct_gt_u32", .call "mlkem_ct_gt_u32"]) := by
  intro bits ⟨x, m⟩ tr₀ _
  unfold Func.wpGenRo mlkem_compress_body
  dsimp only
  repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
    lift1, lift2, i16, i32, i64]; refine ⟨by decide, ?_⟩)
  refine mlkem_ct_call (hGtCt _ _ _ _ _ _ ?_)
  repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
    lift1, lift2, i16, i32, i64]; refine ⟨by decide, ?_⟩)
  refine mlkem_ct_call (hGtCt _ _ _ _ _ _ ?_)
  repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
    lift1, lift2, i16, i32, i64]; refine ⟨by decide, ?_⟩)
  dsimp only [wpGenRo]
  simp [List.append_assoc]

#assert_std3 mlkem_compress_wp
#assert_std3 mlkem_compress_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
