module

import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe51Native
import LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe51
import LeanQbe.T.Arm64.Native.AbiClean
import LeanQbe.T.Arm64.SemExt
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# AArch64 + Arch-Free Tests for Curve25519 5×51 (`FiatCrypto.Fe51Arm64Test`)

Zero x86-64 imports, `<= std3`:
1. Multi-entry image checks: `fe51Img.image` exports all five 5×51 entries
   (`fe51_{mul,sqr,add,sub,carry}_limbs`) inside one kernel-validated `Nat`-literal image.
2. Kernel-checked `abiClean` and syntactic `armProgIsDoit` (`FEAT_DIT`) constant-time safety.
3. Multi-entry consistency & totality (`fe51_*_arm64_exists_returns`) sharing `fe51Real`.
4. Strict `#assert_std3` on every AArch64 headline theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCrypto.Fe51Arm64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.FiatCrypto.Curve25519
open LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe51

/-! ## 1. Multi-Entry Image Checks (`5` Entry Points in One Image) -/

theorem arm64_entries_len : fe51Img.image.entries.length = 5 := by decide

theorem arm64_has_fe51_mul :
    ∃ off, fe51Img.image.entry? "fe51_mul_limbs" = some off ∧
      off < fe51Img.image.text.size :=
  (LeanQbe.T.Arm64.Native.ImageOk.of_checkValidNat
    (LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_validNat fe51Img.core)).entry_ok
    "fe51_mul_limbs" (by decide)

theorem arm64_has_fe51_sqr :
    ∃ off, fe51Img.image.entry? "fe51_sqr_limbs" = some off ∧
      off < fe51Img.image.text.size :=
  (LeanQbe.T.Arm64.Native.ImageOk.of_checkValidNat
    (LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_validNat fe51Img.core)).entry_ok
    "fe51_sqr_limbs" (by decide)

theorem arm64_has_fe51_add :
    ∃ off, fe51Img.image.entry? "fe51_add_limbs" = some off ∧
      off < fe51Img.image.text.size :=
  (LeanQbe.T.Arm64.Native.ImageOk.of_checkValidNat
    (LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_validNat fe51Img.core)).entry_ok
    "fe51_add_limbs" (by decide)

theorem arm64_has_fe51_sub :
    ∃ off, fe51Img.image.entry? "fe51_sub_limbs" = some off ∧
      off < fe51Img.image.text.size :=
  (LeanQbe.T.Arm64.Native.ImageOk.of_checkValidNat
    (LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_validNat fe51Img.core)).entry_ok
    "fe51_sub_limbs" (by decide)

theorem arm64_has_fe51_carry :
    ∃ off, fe51Img.image.entry? "fe51_carry_limbs" = some off ∧
      off < fe51Img.image.text.size :=
  (LeanQbe.T.Arm64.Native.ImageOk.of_checkValidNat
    (LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_validNat fe51Img.core)).entry_ok
    "fe51_carry_limbs" (by decide)

/-! ## 2. AArch64 `abiClean`, DOIT, Consistency & Totality (`<= std3`) -/

theorem arm64_fe51_abiClean :
    LeanQbe.T.Arm64.Native.abiClean fe51Cert.code = true :=
  fe51_arm64_abiClean

theorem arm64_fe51_doit :
    LeanQbe.T.Arm64.armProgIsDoit fe51Cert.code = true :=
  fe51_arm64_doit_syntactic

theorem arm64_all_five_consistent (a b : Nat) :
    (¬ QbeCallSpec fe51Unit "fe51_mul_limbs" fe51Abi fe51Dom (fun _ _ => False)) ∧
    (¬ QbeCallSpec fe51Unit "fe51_sqr_limbs" fe51UnaryAbi fe51UnaryDom (fun _ _ => False)) ∧
    (¬ QbeCallSpec fe51Unit "fe51_add_limbs" fe51Abi fe51Dom (fun _ _ => False)) ∧
    (¬ QbeCallSpec fe51Unit "fe51_sub_limbs" fe51Abi fe51Dom (fun _ _ => False)) ∧
    (¬ QbeCallSpec fe51Unit "fe51_carry_limbs" fe51UnaryAbi fe51UnaryDom (fun _ _ => False)) :=
  ⟨fe51_mul_arm64_consistent a b,
   fe51_sqr_arm64_consistent a,
   fe51_add_arm64_consistent a b,
   fe51_sub_arm64_consistent a b,
   fe51_carry_arm64_consistent a⟩

theorem arm64_all_five_exists_returns (a b : Nat) :
    (∃ obs, fe51MulProc.Returns (sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]) obs ∧
      fe51MulPost (sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]) obs) ∧
    (∃ obs, fe51SqrProc.Returns (sizedInputs #[SizedBytes.ofNat 40 a]) obs ∧
      fe51SqrPost (sizedInputs #[SizedBytes.ofNat 40 a]) obs) ∧
    (∃ obs, fe51AddProc.Returns (sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]) obs ∧
      fe51AddPost (sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]) obs) ∧
    (∃ obs, fe51SubProc.Returns (sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]) obs ∧
      fe51SubPost (sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]) obs) ∧
    (∃ obs, fe51CarryProc.Returns (sizedInputs #[SizedBytes.ofNat 40 a]) obs ∧
      fe51CarryPost (sizedInputs #[SizedBytes.ofNat 40 a]) obs) := by
  obtain ⟨o1, _, r1, p1⟩ := fe51_mul_arm64_exists_returns a b
  obtain ⟨o2, _, r2, p2⟩ := fe51_sqr_arm64_exists_returns a
  obtain ⟨o3, _, r3, p3⟩ := fe51_add_arm64_exists_returns a b
  obtain ⟨o4, _, r4, p4⟩ := fe51_sub_arm64_exists_returns a b
  obtain ⟨o5, _, r5, p5⟩ := fe51_carry_arm64_exists_returns a
  exact ⟨⟨o1, r1, p1⟩, ⟨o2, r2, p2⟩, ⟨o3, r3, p3⟩, ⟨o4, r4, p4⟩, ⟨o5, r5, p5⟩⟩

/-! ## 3. Strict `<= std3` Axiom Assertions (AArch64) -/

#assert_std3 fe51Real
#assert_std3 fe51_arm64_abiClean
#assert_std3 fe51_arm64_doit_syntactic
#assert_std3 fe51_mul_arm64_spec
#assert_std3 fe51_sqr_arm64_spec
#assert_std3 fe51_add_arm64_spec
#assert_std3 fe51_sub_arm64_spec
#assert_std3 fe51_carry_arm64_spec
#assert_std3 arm64_all_five_consistent
#assert_std3 arm64_all_five_exists_returns

end LeanQbeTest.T.FiatCrypto.Fe51Arm64Test
