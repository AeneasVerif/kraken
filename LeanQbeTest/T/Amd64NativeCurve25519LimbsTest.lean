module

import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Amd64.Examples.NativeCurve25519Limbs
import LeanQbe.T.Amd64.Native.AbiClean
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# x86-64 + Arch-Free Tests for `Curve25519Limbs` (`Amd64NativeCurve25519LimbsTest`)

Zero AArch64 imports, `<= std3`:
1. Arch-free `NativeProc` checks (`mul4x4Proc`, `addMod25519Proc`, `subMod25519Proc`): shared
   `curve25519Unit`, `curve25519Dom_sized32`, `mul4x4_of_post`, `mod25519_of_post`.
2. Closed x86-64 `curve25519Img` exports all three symbols inside **one** image, plus
   `abiClean curve25519Cert.code = true`.
3. Multi-entry consistency & totality sharing one `curve25519Real`, with `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Amd64NativeCurve25519LimbsTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.Native.Curve25519Limbs
open LeanQbe.T.Amd64.Examples.NativeCurve25519Limbs

/-! ## 1. Multi-Entry Image Checks (`3` Entry Points in One Image) -/

theorem x64_entries_len : curve25519Img.entries.length = 3 := by decide
theorem x64_has_mul4x4 :
    ∃ off, (curve25519Img : CodeImage).entry? "mul4x4_limbs" = some off ∧
      off < (curve25519Img : CodeImage).text.size :=
  (LeanQbe.T.Amd64.Native.ImageOk.of_checkValidNat curve25519Img.valid).entry_ok
    "mul4x4_limbs" (by decide)
theorem x64_has_add25519 :
    ∃ off, (curve25519Img : CodeImage).entry? "addMod25519_limbs" = some off ∧
      off < (curve25519Img : CodeImage).text.size :=
  (LeanQbe.T.Amd64.Native.ImageOk.of_checkValidNat curve25519Img.valid).entry_ok
    "addMod25519_limbs" (by decide)
theorem x64_has_sub25519 :
    ∃ off, (curve25519Img : CodeImage).entry? "subMod25519_limbs" = some off ∧
      off < (curve25519Img : CodeImage).text.size :=
  (LeanQbe.T.Amd64.Native.ImageOk.of_checkValidNat curve25519Img.valid).entry_ok
    "subMod25519_limbs" (by decide)

/-! ## 2. x86-64 `abiClean`, Consistency & Totality (`<= std3`) -/

theorem x64_curve25519_abiClean :
    LeanQbe.T.Amd64.Native.abiClean curve25519Cert.code = true := by
  t_kernel_rfl

theorem x64_all_three_consistent (a b : Nat) :
    (¬ QbeCallSpec curve25519Unit "mul4x4_limbs" (curve25519Abi 64) (curve25519Dom 64)
        (fun _ _ => False)) ∧
    (¬ QbeCallSpec curve25519Unit "addMod25519_limbs" (curve25519Abi 32) (curve25519Dom 32)
        (fun _ _ => False)) ∧
    (¬ QbeCallSpec curve25519Unit "subMod25519_limbs" (curve25519Abi 32) (curve25519Dom 32)
        (fun _ _ => False)) :=
  ⟨mul4x4_x64_consistent a b,
   addMod25519_x64_consistent a b,
   subMod25519_x64_consistent a b⟩

theorem x64_addMod25519_exists_nat (a b : Nat) (_ha : a < p25519) (_hb : b < p25519) :
    ∃ obs,
      addMod25519Proc.Returns (sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]) obs ∧
      addMod25519Post (sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]) obs := by
  obtain ⟨obs, _, hr, hp⟩ := addMod25519_x64_exists_returns a b
  exact ⟨obs, hr, hp⟩

/-! ## 3. Strict `<= std3` Axiom Assertions -/

#assert_std3 mul4x4Proc
#assert_std3 addMod25519Proc
#assert_std3 subMod25519Proc
#assert_std3 curve25519Dom_sized32
#assert_std3 mul4x4_of_post
#assert_std3 mod25519_of_post
#assert_std3 curve25519Real
#assert_std3 mul4x4_x64_spec
#assert_std3 addMod25519_x64_spec
#assert_std3 subMod25519_x64_spec
#assert_std3 x64_curve25519_abiClean
#assert_std3 x64_all_three_consistent
#assert_std3 x64_addMod25519_exists_nat

end LeanQbeTest.T.Amd64NativeCurve25519LimbsTest
