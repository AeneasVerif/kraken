module

import LeanQbeTest.T.Common.CtByteSemCommon
import LeanQbeTest.T.Common.CtByteSemX64
import LeanQbeTest.T.Common.CtByteSemArm64
meta import LeanQbe.T.Native.Std3Guard

/-!
# Dual-Arch `byteSem` Constant-Time Security Verification Suite (`CtByteSemTest`)

Leaf test (`rdeps == 0`, private `import`s only per M6, `<= std3`, `0` sorry/unsafe) combining
the x86-64 and AArch64 `byteSem` constant-time verification suites:

1. Kernel-checked `ctCheckProg = true` certificates on compiled x86-64 AND AArch64 Curve25519
   machine bytes (`mul4x4`, `addMod25519`, `subMod25519`, `mul4x4_limbs`).
2. End-to-end `byteSem` constant-time noninterference (`tr₁ = tr₂`) across all 4 Curve25519
   kernels on BOTH architectures.
3. Non-vacuous dual-arch totality + constant-time theorem
   (`dual_arch_mul4x4_limbs_byteSem_ct_total`): simultaneously for x86-64 and AArch64, every pair
   of 256-bit secret integers `(a, b : Nat)` terminates on `byteSem` with exact 512-bit product
   `mul4x4Post` AND emits a fixed non-empty hardware `LeakTrace`.
4. Sixteen negative rejection theorems (`8` x86-64 + `8` AArch64, all `= false` via `t_kernel_rfl`),
   including secret branches, secret-indexed loads/stores, variable-latency division, secret shift
   counts, indirect jumps/branches, and real compiled `addMod25519_limbs` outer wrappers.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CtByteSemTest

open LeanQbe.T.Native LeanQbe.T.Examples.Native.Curve25519Limbs
open LeanQbeTest.T.Common.CtByteSemCommon
open LeanQbeTest.T.Common.CtByteSemX64
open LeanQbeTest.T.Common.CtByteSemArm64

/-! ## 1. Dual-Arch `ctCheckProg` Certificate Parity (`8/8 = true`) -/

theorem dual_arch_curve25519_ctCheck_all_ok :
    (x64Mul4x4CtOk = true ∧ x64AddMod25519CtOk = true ∧
      x64SubMod25519CtOk = true ∧ x64Mul4x4LimbsCtOk = true) ∧
    (arm64Mul4x4CtOk = true ∧ arm64AddMod25519CtOk = true ∧
      arm64SubMod25519CtOk = true ∧ arm64Mul4x4LimbsCtOk = true) :=
  ⟨⟨x64_mul4x4_ctCheck_ok, x64_addMod25519_ctCheck_ok,
    x64_subMod25519_ctCheck_ok, x64_mul4x4_limbs_ctCheck_ok⟩,
   ⟨arm64_mul4x4_ctCheck_ok, arm64_addMod25519_ctCheck_ok,
    arm64_subMod25519_ctCheck_ok, arm64_mul4x4_limbs_ctCheck_ok⟩⟩
#assert_std3 dual_arch_curve25519_ctCheck_all_ok

/-! ## 2. Dual-Arch Non-Vacuous Totality + `byteSem` Constant-Time Noninterference -/

theorem dual_arch_mul4x4_limbs_byteSem_ct_total :
    (∃ (ctx : X64ArenaCtx x64Curve25519SharedImg "mul4x4_limbs" (curve25519Abi 64))
       (L : LeakTrace),
      L ≠ [] ∧
      ∀ a b : Nat,
        ∃ obs : NativeObs,
          X64ExecCT ctx (sized32Inputs a b) L obs ∧
          x64Curve25519SharedImg.Returns x64ByteSem "mul4x4_limbs" (curve25519Abi 64)
            (sized32Inputs a b) obs ∧
          mul4x4Post (sized32Inputs a b) obs) ∧
    (∃ (ctx : Arm64ArenaCtx arm64Curve25519SharedImg "mul4x4_limbs" (curve25519Abi 64))
       (L : LeakTrace),
      L ≠ [] ∧
      ∀ a b : Nat,
        ∃ obs : NativeObs,
          Arm64ExecCT ctx (sized32Inputs a b) L obs ∧
          arm64Curve25519SharedImg.Returns arm64ByteSem "mul4x4_limbs" (curve25519Abi 64)
            (sized32Inputs a b) obs ∧
          mul4x4Post (sized32Inputs a b) obs) :=
  ⟨x64_mul4x4_limbs_byteSem_ct_total, arm64_mul4x4_limbs_byteSem_ct_total⟩
#assert_std3 dual_arch_mul4x4_limbs_byteSem_ct_total

/-! ## 3. Dual-Arch Non-Vacuity of Standalone Kernel Arenas -/

theorem dual_arch_curve25519_arenas_nonempty :
    (Nonempty (X64ArenaCtx x64Curve25519CtImg "mul4x4" (bignum3Abi 64)) ∧
      Nonempty (X64ArenaCtx x64Curve25519CtImg "addMod25519" (bignum3Abi 32)) ∧
      Nonempty (X64ArenaCtx x64Curve25519CtImg "subMod25519" (bignum3Abi 32))) ∧
    (Nonempty (Arm64ArenaCtx arm64Curve25519CtImg "mul4x4" (bignum3Abi 64)) ∧
      Nonempty (Arm64ArenaCtx arm64Curve25519CtImg "addMod25519" (bignum3Abi 32)) ∧
      Nonempty (Arm64ArenaCtx arm64Curve25519CtImg "subMod25519" (bignum3Abi 32))) :=
  ⟨⟨x64_mul4x4_arena_nonempty, x64_addMod25519_arena_nonempty, x64_subMod25519_arena_nonempty⟩,
   ⟨arm64_mul4x4_arena_nonempty, arm64_addMod25519_arena_nonempty,
    arm64_subMod25519_arena_nonempty⟩⟩
#assert_std3 dual_arch_curve25519_arenas_nonempty

/-! ## 4. Dual-Arch Sixteen Negative Rejection Suite (`16/16 = false`) -/

theorem dual_arch_negative_rejections_all_ok :
    (x64NegSecretBranchRes = false ∧ x64NegSecretLoadRes = false ∧
      x64NegSecretStoreRes = false ∧ x64NegDivRes = false ∧
      x64NegIdivRes = false ∧ x64NegSecretShiftRes = false ∧
      x64NegIndirectJmpRes = false ∧ x64NegAddMod25519WrapperRes = false) ∧
    (arm64NegSecretBcondRes = false ∧ arm64NegSecretCbzRes = false ∧
      arm64NegSecretLoadRes = false ∧ arm64NegSecretStoreRes = false ∧
      arm64NegUdivRes = false ∧ arm64NegSdivRes = false ∧
      arm64NegIndirectBrRes = false ∧ arm64NegAddMod25519WrapperRes = false) :=
  ⟨⟨x64_neg_secret_branch_rejected, x64_neg_secret_load_rejected,
    x64_neg_secret_store_rejected, x64_neg_div_rejected,
    x64_neg_idiv_rejected, x64_neg_secret_shift_rejected,
    x64_neg_indirect_jmp_rejected, x64_neg_addMod25519_limbs_wrapper_secret_branch_rejected⟩,
   ⟨arm64_neg_secret_bcond_rejected, arm64_neg_secret_cbz_rejected,
    arm64_neg_secret_load_rejected, arm64_neg_secret_store_rejected,
    arm64_neg_udiv_rejected, arm64_neg_sdiv_rejected,
    arm64_neg_indirect_br_rejected, arm64_neg_addMod25519_limbs_wrapper_secret_branch_rejected⟩⟩
#assert_std3 dual_arch_negative_rejections_all_ok

theorem x64_byte_prefetch_ct_regression :
    x64BytePrefetchT0SecretRes = false ∧
    x64BytePrefetchT1SecretRes = false ∧
    x64BytePrefetchT0PubRes = true :=
  ⟨x64_byte_prefetcht0_secret_rejected,
   x64_byte_prefetcht1_secret_rejected,
   x64_byte_prefetcht0_pub_accepted⟩
#assert_std3 x64_byte_prefetch_ct_regression

/-! ## 5. Strict `<= std3` Re-Audits on Every Per-Arch Constant-Time Theorem -/

#assert_std3 x64_mul4x4_byteSem_constantTime
#assert_std3 x64_addMod25519_byteSem_constantTime
#assert_std3 x64_subMod25519_byteSem_constantTime
#assert_std3 x64_mul4x4_limbs_byteSem_constantTime
#assert_std3 x64ExecCT_sound

#assert_std3 arm64_mul4x4_byteSem_constantTime
#assert_std3 arm64_addMod25519_byteSem_constantTime
#assert_std3 arm64_subMod25519_byteSem_constantTime
#assert_std3 arm64_mul4x4_limbs_byteSem_constantTime
#assert_std3 arm64ExecCT_sound

end LeanQbeTest.T.CtByteSemTest
