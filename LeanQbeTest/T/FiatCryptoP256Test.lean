module

import LeanQbe.T.Examples.FiatCrypto.WeightStream
import LeanQbe.T.Examples.FiatCrypto.P256ADX
import LeanQbe.T.Examples.FiatCrypto.P256Cert
import LeanQbe.T.FlatLemmas
import LeanQbe.T.SemExt.CT
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Unit, Parity, Aliasing, CT & Axiom Tests for `FiatCrypto` `P256ADX`

Zero x86-64 / AArch64 imports, `<= std3`:
1. Pure `WeightStream.Saturated` algebraic checks & both closed Coq `Admitted`s
   (`addMulSmall_correct`, `length_mul`, plus `length_mul_coq_typo_counterexample`).
2. `P256ADX` mathematical parity on edge cases (`0`, `1`, `R mod p256`, `p256 - 1`),
   `p256MontSqr a = p256MontMul a a`, and exact `umulw` / `0`-branch structural checks.
3. Disjoint + all in-place aliasing contracts (`out = pa`, `out = pb`, `out = pa = pb`, `pa = pb`),
   `Func.IsCT` + 2-run `Func.ct_noninterference`, `fnIsDoitSafe`, and `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCryptoP256Test

open LeanQbe.T LeanQbe.T.SemExt
open LeanQbe.T.Examples.FiatCrypto.WeightStream
open LeanQbe.T.Examples.FiatCrypto.P256ADX
open LeanQbe.T.Examples.FiatCrypto.P256Cert

/-! ## 1. `WeightStream.Saturated` Unit & Closed-`Admitted` Checks -/

private def b64 : Saturated.Stream Nat := fun _ => 2 ^ 64

private theorem b64_pos : Saturated.PosBound b64 := fun _ => Nat.pow_pos (by decide)

theorem ws_addMulSmall_unit :
    Saturated.addMulSmall b64 [1, 2, 3] 5 [7, 11] =
      (Saturated.encode b64 3 (Saturated.eval b64 [1, 2, 3] + 5 * Saturated.eval b64 [7, 11]),
       (Saturated.eval b64 [1, 2, 3] + 5 * Saturated.eval b64 [7, 11]) /
         (Saturated.weight b64 3 : Int)) :=
  Saturated.addMulSmall_correct b64_pos [1, 2, 3] 5 [7, 11]

theorem ws_length_mul_unit :
    (Saturated.mul b64 [1, 2] [3, 4, 5, 6]).length = 6 := by
  simpa using Saturated.length_mul b64_pos [1, 2] [3, 4, 5, 6] (by simp)

theorem ws_coq_admitted2_counterexample :
    (Saturated.mul b64 [] [1]).length ≠ ([] : List Int).length + ([1] : List Int).length := by
  have ⟨h1, h2⟩ := Saturated.length_mul_coq_typo_counterexample
  change (Saturated.mul b64 [] [1]).length = 0 at h1
  omega

/-! ## 2. `P256ADX` Algebraic Parity & Structural Checks (`20` / `14` `umulw`, `0` Branches) -/

/-- Montgomery `1` representation `R mod p256`. -/
private def p256OneMont : Nat := p256R % p256

theorem p256MontMul_one_right (a : Nat) (ha : a < p256) :
    p256MontMul a p256OneMont = a := by
  unfold p256MontMul p256OneMont
  have h1 : (a * (p256R % p256) * p256RInv) % p256 = (a * (p256R * p256RInv)) % p256 := by
    calc (a * (p256R % p256) * p256RInv) % p256
        = ((a * (p256R % p256)) % p256 * p256RInv) % p256 := by rw [Nat.mod_mul_mod]
      _ = ((a * p256R) % p256 * p256RInv) % p256 := by rw [Nat.mul_mod_mod]
      _ = (a * p256R * p256RInv) % p256 := by rw [Nat.mod_mul_mod]
      _ = (a * (p256R * p256RInv)) % p256 := by rw [Nat.mul_assoc]
  rw [h1, ← Nat.mul_mod_mod, p256R_mul_RInv_mod, Nat.mul_one, Nat.mod_eq_of_lt ha]

theorem p256MontSqr_eq_mul (a : Nat) : p256MontSqr a = p256MontMul a a := rfl

theorem p256MontMul_edges :
    p256MontMul 0 (p256 - 1) = 0 ∧
    p256MontMul p256OneMont p256OneMont = p256OneMont ∧
    p256MontSqr (p256 - 1) = p256RInv % p256 := by
  decide

private def isUmulwCode {sig rs : List Ty} : OpCode sig rs → Nat
  | .umulw _ => 1
  | _ => 0

private def countUmulw : {rs : List Ty} → TFlat rs → Nat
  | _, .let_ op k => isUmulwCode op.code + countUmulw k
  | _, .load _ _ k => countUmulw k
  | _, .store _ _ k => countUmulw k
  | _, .call _ _ _ k => countUmulw k
  | _, .jnz _ t e => countUmulw t + countUmulw e
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt => 0
  | _, .group _ k => countUmulw k

private def countJnz : {rs : List Ty} → TFlat rs → Nat
  | _, .let_ _ k => countJnz k
  | _, .load _ _ k => countJnz k
  | _, .store _ _ k => countJnz k
  | _, .call _ _ _ k => countJnz k
  | _, .jnz _ t e => 1 + countJnz t + countJnz e
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt => 0
  | _, .group _ k => countJnz k

/-- Static IR verification: `p256_mul` has EXACTLY `20` `umulw`s and `0` branches! -/
theorem p256Mul_ir_counts :
    countUmulw (reifyFunc p256Mul) = 20 ∧ countJnz (reifyFunc p256Mul) = 0 :=
  ⟨by t_kernel_rfl, by t_kernel_rfl⟩

/-- Static IR verification: `p256_sqr` has EXACTLY `14` `umulw`s and `0` branches! -/
theorem p256Sqr_ir_counts :
    countUmulw (reifyFunc p256Sqr) = 14 ∧ countJnz (reifyFunc p256Sqr) = 0 :=
  ⟨by t_kernel_rfl, by t_kernel_rfl⟩

/-! ## 3. Two-Run Constant-Time Noninterference Corollaries -/

theorem p256Mul_ct_noninterference (Γ : WpEnvG LeakTrace)
    (pub : BitVec 64 × BitVec 64 × BitVec 64) (s₁ s₂ : P256MulSec)
    (h₁ : s₁.as.length = 4 ∧ s₁.bs.length = 4 ∧ s₁.out0.length = 4 ∧
      (array64 pub.1 s₁.out0 ⋆ array64 pub.2.1 s₁.as ⋆ array64 pub.2.2 s₁.bs ⋆ s₁.R) s₁.m)
    (h₂ : s₂.as.length = 4 ∧ s₂.bs.length = 4 ∧ s₂.out0.length = 4 ∧
      (array64 pub.1 s₂.out0 ⋆ array64 pub.2.1 s₂.as ⋆ array64 pub.2.2 s₂.bs ⋆ s₂.R) s₂.m) :
    ∃ L : LeakTrace,
      p256Mul.wpGen ObsSem.ct Γ (pub.1, pub.2.1, pub.2.2, ()) s₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256Mul.wpGen ObsSem.ct Γ (pub.1, pub.2.1, pub.2.2, ()) s₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (p256Mul_isCT Γ) h₁ h₂

theorem p256Sqr_ct_noninterference (Γ : WpEnvG LeakTrace)
    (pub : BitVec 64 × BitVec 64) (s₁ s₂ : P256SqrSec)
    (h₁ : s₁.as.length = 4 ∧ s₁.out0.length = 4 ∧
      (array64 pub.1 s₁.out0 ⋆ array64 pub.2 s₁.as ⋆ s₁.R) s₁.m)
    (h₂ : s₂.as.length = 4 ∧ s₂.out0.length = 4 ∧
      (array64 pub.1 s₂.out0 ⋆ array64 pub.2 s₂.as ⋆ s₂.R) s₂.m) :
    ∃ L : LeakTrace,
      p256Sqr.wpGen ObsSem.ct Γ (pub.1, pub.2, ()) s₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256Sqr.wpGen ObsSem.ct Γ (pub.1, pub.2, ()) s₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (p256Sqr_isCT Γ) h₁ h₂

/-! ## 4. Strict `<= std3` Axiom Assertions -/

#assert_std3 ws_addMulSmall_unit
#assert_std3 ws_length_mul_unit
#assert_std3 ws_coq_admitted2_counterexample
#assert_std3 p256MontMul_one_right
#assert_std3 p256MontMul_edges
#assert_std3 p256Mul_ir_counts
#assert_std3 p256Sqr_ir_counts
#assert_std3 p256Mul_doitSafe
#assert_std3 p256Sqr_doitSafe
#assert_std3 p256Mul_ct_noninterference
#assert_std3 p256Sqr_ct_noninterference
#assert_std3 p256Mod_moduleOk
#assert_std3 p256Unit
#assert_std3 p256MulProc
#assert_std3 p256SqrProc

end LeanQbeTest.T.FiatCryptoP256Test
