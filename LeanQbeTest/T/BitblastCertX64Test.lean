/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Build.Flat
import LeanQbeTest.T.BitblastCertCommon
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.PrintAsm0
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.Bitblast.Proofs.Full
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbeTest.T.BitblastCertCommon
meta import LeanQbeTest.T.BitblastCertX64
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Bitblast SysV x86-64 Certificate Audit & Sanity (`BitblastCertX64Test`)

Kept separate from `BitblastCertArm64Test.lean` so `Kraken.X64.Syntax` and
`Kraken.AArch64.Syntax` remain strictly isolated in separate Lean modules.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BitblastCertX64Test

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Build
open LeanQbeTest.T.BitblastCertCommon
open LeanQbeTest.T.BitblastCertX64

#guard checkBitblastLinkedInvariants
#guard checkBitblastEmitAsm x64Isa x64LegalTarget printAsm0

theorem audit_flat_eq : bitblastFlatMod = bitblastModule := bitblastFlatMod_eq
theorem audit_bounds_len : bitblastX64Cert.bounds.length = 65 :=
  bitblastCert_bounds_len bitblastX64Cert
theorem audit_maxBound_le : bitblastX64Cert.bound "bv_solve_bytes" ≤ 2048 :=
  bitblastCert_maxBound_le bitblastX64Cert

#assert_std3 LeanQbe.T.Examples.Bitblast.Build.bitblastFlatMod_fns_eq

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.Examples.Bitblast.Build.bitblastFlatMod_eq,
  ``LeanQbeTest.T.BitblastCertCommon.kissatSolveBytesUnsatSpec_refines_solveBytesSpec,
  ``LeanQbeTest.T.BitblastCertCommon.bitblastLinkedEnv_sound,
  ``LeanQbeTest.T.BitblastCertCommon.bitblastLinkedEnv_moduleOk,
  ``LeanQbeTest.T.BitblastCertCommon.nvSlab_trivialUnsat,
  ``LeanQbeTest.T.BitblastCertCommon.nvSlab_sep, ``LeanQbeTest.T.BitblastCertX64.bitblastX64Cert,
  ``LeanQbeTest.T.BitblastCertX64.bitblastX64_legalSigAll,
  ``LeanQbeTest.T.BitblastCertX64.bitblastX64_bv_solve_bytes_fnSpec,
  ``LeanQbeTest.T.BitblastCertX64.bitblastX64_host_bv_solve_bytes_fnSpec,
  ``LeanQbeTest.T.BitblastCertX64.bitblastX64_bv_solve_bytes_unsat_sound,
  ``LeanQbeTest.T.BitblastCertX64.bitblastX64_host_bv_solve_bytes_unsat_sound,
  ``LeanQbeTest.T.BitblastCertX64.bitblastX64_nv_unsat_run]
end LeanQbeTest.T.BitblastCertX64Test
