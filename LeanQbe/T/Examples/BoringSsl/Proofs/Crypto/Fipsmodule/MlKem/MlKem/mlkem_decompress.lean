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
# FrameCalc V2.9 Functional & DOIT CT (`ObsSem.ct`) Proofs for `mlkem_decompress`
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

private theorem decompress_bv_eq (x : BitVec 16) (bits : BitVec 32)
    (hbits : bits.toNat = 1 ∨ bits.toNat = 4 ∨ bits.toNat = 10) (hx : x.toNat < 2 ^ bits.toNat) :
    let prod : BitVec 32 := BitVec.setWidth 32 x * (3329 : BitVec 32)
    let lower : BitVec 32 := prod >>> (bits.toNat % 32)
    let rbit : BitVec 32 := (prod >>> ((bits - (1 : BitVec 32)).toNat % 32)) &&& (1 : BitVec 32)
    BitVec.setWidth 16 (lower + rbit) = BitVec.ofNat 16 (decompress bits.toNat x.toNat) := by
  dsimp only [decompress, mlkemQ]
  have hsh1 : bits.toNat % 32 = bits.toNat := Nat.mod_eq_of_lt (by omega)
  have h1n : (1 : BitVec 32).toNat = 1 := rfl
  have h3329n : (3329 : BitVec 32).toNat = 3329 := rfl
  have hsh2 : (bits - (1 : BitVec 32)).toNat % 32 = bits.toNat - 1 := by
    rw [BitVec.toNat_sub, h1n]
    have : (2 ^ 32 - 1 + bits.toNat) % 2 ^ 32 = bits.toNat - 1 := by
      have h1 : 2 ^ 32 - 1 + bits.toNat = 2 ^ 32 + (bits.toNat - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [hsh1, hsh2]
  have hxLt : x.toNat < 1024 := by rcases hbits with h | h | h <;> rw [h] at hx <;> omega
  have hprod : (BitVec.setWidth 32 x * (3329 : BitVec 32)).toNat = x.toNat * 3329 := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, h3329n,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, hprod, h1n, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have hround : ∀ (n k : Nat), 0 < k → n / (2 * k) + (n / k) % 2 = (n + k) / (2 * k) := by
    intro n k hk
    have h1 : n / (2 * k) = (n / k) / 2 := by rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    have h2 : (n + k) / (2 * k) = (n / k + 1) / 2 := by
      rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ hk]
    rw [h1, h2]; omega
  rcases hbits with h | h | h <;> rw [h] at hx ⊢
  · have hr : x.toNat * 3329 / 2 + x.toNat * 3329 / 1 % 2 = (x.toNat * 3329 + 1) / 2 :=
      hround (x.toNat * 3329) 1 (by decide)
    change ((x.toNat * 3329 / 2 + x.toNat * 3329 / 1 % 2) % 2 ^ 32) % 2 ^ 16 =
      ((x.toNat * 3329 + 1) / 2) % 2 ^ 16
    rw [hr]; omega
  · have hr : x.toNat * 3329 / 16 + x.toNat * 3329 / 8 % 2 = (x.toNat * 3329 + 8) / 16 :=
      hround (x.toNat * 3329) 8 (by decide)
    change ((x.toNat * 3329 / 16 + x.toNat * 3329 / 8 % 2) % 2 ^ 32) % 2 ^ 16 =
      ((x.toNat * 3329 + 8) / 16) % 2 ^ 16
    rw [hr]; omega
  · have hr : x.toNat * 3329 / 1024 + x.toNat * 3329 / 512 % 2 = (x.toNat * 3329 + 512) / 1024 :=
      hround (x.toNat * 3329) 512 (by decide)
    change ((x.toNat * 3329 / 1024 + x.toNat * 3329 / 512 % 2) % 2 ^ 32) % 2 ^ 16 =
      ((x.toNat * 3329 + 512) / 1024) % 2 ^ 16
    rw [hr]; omega

/-- WP soundness proof for `mlkem_decompress` against `mlkemDecompressSpec`. -/
public theorem mlkem_decompress_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, mlkemDecompressSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_decompress_body xs m Q X := by
  rintro ⟨x, bits, ⟨⟩⟩ m Q X ⟨hbits, hx, hQ⟩
  unfold Func.wpRoInd mlkem_decompress_body
  dsimp only
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32]; exact hp) ?_)
  dsimp only [wpRoInd, vals, Arg.val]
  have h3329 : BitVec.setWidth 32 (BitVec.setWidth 16 (3329 : BitVec 32)) = (3329 : BitVec 32) := by
    decide
  rw [h3329, decompress_bv_eq x bits hbits hx]
  exact hQ

/-- `mlkem_decompress` is DOIT constant-time (`Func.IsCTRo` over `ObsSem.ct`, trace `[]`). -/
public theorem mlkem_decompress_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ mlkem_decompress_body
      (Pub := BitVec 32) (Sec := BitVec 16 × Mem 64)
      (fun pub sec => (sec.1, pub, ()))
      (fun _ sec => sec.2)
      (fun _ _ => True)
      (fun _ => []) := by
  intro bits ⟨x, m⟩ tr₀ _
  unfold Func.wpGenRo mlkem_decompress_body
  dsimp only
  repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
    lift1, lift2, i16, i32]; refine ⟨by decide, ?_⟩)
  dsimp only [wpGenRo]
  simp

#assert_std3 mlkem_decompress_wp
#assert_std3 mlkem_decompress_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
