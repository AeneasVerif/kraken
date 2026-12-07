module

import LeanQbe.T.Examples.FiatCrypto.Core.Assoc
import LeanQbe.T.Examples.FiatCrypto.Core.Positional
import LeanQbe.T.Examples.FiatCrypto.Core.Bounds
import LeanQbe.T.Examples.FiatCrypto.Core.LowerKSpec
import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe51Spec
import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe51Native
import LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe51
import LeanQbe.T.Amd64.Native.AbiClean
import LeanQbe.T.Amd64.SemExt
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# x86-64 + Arch-Free Tests for Curve25519 5×51 (`FiatCrypto.Fe51X64Test`)

Zero AArch64 imports, `<= std3`:
1. Multi-entry image checks: `fe51Img` exports all five 5×51 entries (`fe51_{mul,sqr,add,sub,carry}`
   `_limbs`) inside one kernel-validated `Nat`-literal image.
2. Kernel-checked `abiClean` and syntactic `x64ProgIsDoit` constant-time safety.
3. Multi-entry consistency & totality (`fe51_*_x64_exists_returns`) sharing `fe51Real`.
4. Strict `#assert_std3` on every headline theorem across `Core/`, `Kit/`, `Curve25519/`, and
   `Amd64.Examples.FiatCrypto.NativeFe51`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCrypto.Fe51X64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.FiatCrypto.Core
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Curve25519
open LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe51

/-! ## 1. Multi-Entry Image Checks (`5` Entry Points in One Image) -/

theorem x64_entries_len : fe51Img.entries.length = 5 := by decide

theorem x64_has_fe51_mul :
    ∃ off, (fe51Img : CodeImage).entry? "fe51_mul_limbs" = some off ∧
      off < (fe51Img : CodeImage).text.size :=
  (LeanQbe.T.Amd64.Native.ImageOk.of_checkValidNat fe51Img.valid).entry_ok
    "fe51_mul_limbs" (by decide)

theorem x64_has_fe51_sqr :
    ∃ off, (fe51Img : CodeImage).entry? "fe51_sqr_limbs" = some off ∧
      off < (fe51Img : CodeImage).text.size :=
  (LeanQbe.T.Amd64.Native.ImageOk.of_checkValidNat fe51Img.valid).entry_ok
    "fe51_sqr_limbs" (by decide)

theorem x64_has_fe51_add :
    ∃ off, (fe51Img : CodeImage).entry? "fe51_add_limbs" = some off ∧
      off < (fe51Img : CodeImage).text.size :=
  (LeanQbe.T.Amd64.Native.ImageOk.of_checkValidNat fe51Img.valid).entry_ok
    "fe51_add_limbs" (by decide)

theorem x64_has_fe51_sub :
    ∃ off, (fe51Img : CodeImage).entry? "fe51_sub_limbs" = some off ∧
      off < (fe51Img : CodeImage).text.size :=
  (LeanQbe.T.Amd64.Native.ImageOk.of_checkValidNat fe51Img.valid).entry_ok
    "fe51_sub_limbs" (by decide)

theorem x64_has_fe51_carry :
    ∃ off, (fe51Img : CodeImage).entry? "fe51_carry_limbs" = some off ∧
      off < (fe51Img : CodeImage).text.size :=
  (LeanQbe.T.Amd64.Native.ImageOk.of_checkValidNat fe51Img.valid).entry_ok
    "fe51_carry_limbs" (by decide)

/-! ## 2. x86-64 `abiClean`, DOIT, Consistency & Totality (`<= std3`) -/

theorem x64_fe51_abiClean :
    LeanQbe.T.Amd64.Native.abiClean fe51Cert.code = true :=
  fe51_x64_abiClean

theorem x64_fe51_doit :
    LeanQbe.T.Amd64.x64ProgIsDoit fe51Cert.code = true :=
  fe51_x64_doit_syntactic

theorem x64_all_five_consistent (a b : Nat) :
    (¬ QbeCallSpec fe51Unit "fe51_mul_limbs" fe51Abi fe51Dom (fun _ _ => False)) ∧
    (¬ QbeCallSpec fe51Unit "fe51_sqr_limbs" fe51UnaryAbi fe51UnaryDom (fun _ _ => False)) ∧
    (¬ QbeCallSpec fe51Unit "fe51_add_limbs" fe51Abi fe51Dom (fun _ _ => False)) ∧
    (¬ QbeCallSpec fe51Unit "fe51_sub_limbs" fe51Abi fe51Dom (fun _ _ => False)) ∧
    (¬ QbeCallSpec fe51Unit "fe51_carry_limbs" fe51UnaryAbi fe51UnaryDom (fun _ _ => False)) :=
  ⟨fe51_mul_x64_consistent a b,
   fe51_sqr_x64_consistent a,
   fe51_add_x64_consistent a b,
   fe51_sub_x64_consistent a b,
   fe51_carry_x64_consistent a⟩

theorem x64_all_five_exists_returns (a b : Nat) :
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
  obtain ⟨o1, _, r1, p1⟩ := fe51_mul_x64_exists_returns a b
  obtain ⟨o2, _, r2, p2⟩ := fe51_sqr_x64_exists_returns a
  obtain ⟨o3, _, r3, p3⟩ := fe51_add_x64_exists_returns a b
  obtain ⟨o4, _, r4, p4⟩ := fe51_sub_x64_exists_returns a b
  obtain ⟨o5, _, r5, p5⟩ := fe51_carry_x64_exists_returns a
  exact ⟨⟨o1, r1, p1⟩, ⟨o2, r2, p2⟩, ⟨o3, r3, p3⟩, ⟨o4, r4, p4⟩, ⟨o5, r5, p5⟩⟩

/-! ## 3. Strict `<= std3` Axiom Assertions (Core, Kit, Curve25519, x86-64) -/

-- Core/Assoc
#assert_std3 Assoc.eval_mul
#assert_std3 Assoc.eval_square
#assert_std3 Assoc.eval_reduce
#assert_std3 Assoc.eval_reduce_square
#assert_std3 Assoc.eval_carry
#assert_std3 Assoc.eval_borrow

-- Core/Positional
#assert_std3 Positional.eval_mulmod
#assert_std3 Positional.eval_squaremod
#assert_std3 Positional.eval_add
#assert_std3 Positional.eval_sub
#assert_std3 Positional.eval_carry
#assert_std3 Positional.eval_chained_carries

-- Core/Bounds & Core/LowerKSpec
#assert_std3 E.rng_sound
#assert_std3 lowerK_spec
#assert_std3 lowerSchedK_spec
#assert_std3 lowerListK_spec
#assert_std3 lowerListSchedK_spec

-- Kit/LimbMem & Kit/LimbNative
#assert_std3 loadNK_spec
#assert_std3 storeNK_spec
#assert_std3 binAllLayouts_prove
#assert_std3 unaryAllLayouts_prove
#assert_std3 checkLimbsLeK_spec

-- Curve25519/Fe51Spec & Curve25519/Fe51Native
#assert_std3 fe51_mul_correct
#assert_std3 fe51_mulSched_correct
#assert_std3 fe51_sqr_correct
#assert_std3 fe51_add_correct
#assert_std3 fe51_sub_correct
#assert_std3 fe51_carry_correct
#assert_std3 fe51_moduleOk
#assert_std3 fe51NativeMod_ok
#assert_std3 fe51MulProc
#assert_std3 fe51SqrProc
#assert_std3 fe51AddProc
#assert_std3 fe51SubProc
#assert_std3 fe51CarryProc

-- Amd64/Examples/FiatCrypto/NativeFe51
#assert_std3 fe51Real
#assert_std3 fe51_x64_abiClean
#assert_std3 fe51_x64_doit_syntactic
#assert_std3 fe51_mul_x64_spec
#assert_std3 fe51_sqr_x64_spec
#assert_std3 fe51_add_x64_spec
#assert_std3 fe51_sub_x64_spec
#assert_std3 fe51_carry_x64_spec
#assert_std3 x64_all_five_consistent
#assert_std3 x64_all_five_exists_returns

end LeanQbeTest.T.FiatCrypto.Fe51X64Test
