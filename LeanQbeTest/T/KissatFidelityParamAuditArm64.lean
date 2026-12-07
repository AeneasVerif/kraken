/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.KissatFidelityParam
import LeanQbe.T.Native.Std3Guard
meta import Kraken.Mem
meta import LeanQbe.T.CopyWiden

/-!
# KissatFidelity (`Src.Full.kissatModule`, `418` fns) Parameterized Audit: AAPCS64 Arm64 (`std3`)

Audits every parameterized Arm64 theorem in `LeanQbe.T.Arm64.KissatFidelityParam`
(`Src.Full.kissatModule`, `418` fns) against `[propext, Classical.choice, Quot.sound]`
(`0` `Kissat.Full*`, `0` `*Cert*`, `0` `*Inl*`, `0` x64).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.KissatFidelityParamAuditArm64

open LeanQbe.T.Arm64.KissatFidelityParam

abbrev ax_fnspec_compile := @fid_module_fnspec_arm64_of_compile
abbrev ax_fnspec_compile_maxB := @fid_module_fnspec_arm64_maxB_of_compile
abbrev ax_solve_compile := @fid_solve_bytes_unsat_arm64_of_compile
abbrev ax_correct_compile := @kissat_fid_arm64_unsat_correct_of_compile
abbrev ax_nv_compile := @kissat_fid_arm64_unsat_nonvacuous_of_compile
abbrev ax_run_compile := @kissat_fid_arm64_run_unsat_of_compile
abbrev ax_fnspec_cert := @fid_module_fnspec_of_cert
abbrev ax_solve_cert := @fid_solve_bytes_unsat_arm64_of_cert
abbrev ax_solve_maxB_cert := @fid_solve_bytes_unsat_arm64_maxB_of_cert
abbrev ax_correct_cert := @kissat_fid_arm64_unsat_correct_of_cert
abbrev ax_correct_maxB_cert := @kissat_fid_arm64_unsat_correct_maxB_of_cert
abbrev ax_nv_cert := @kissat_fid_arm64_unsat_nonvacuous_of_cert
abbrev ax_nv_maxB_cert := @kissat_fid_arm64_unsat_nonvacuous_maxB_of_cert
abbrev ax_run_cert := @kissat_fid_arm64_run_unsat_of_cert
abbrev ax_run_maxB_cert := @kissat_fid_arm64_run_unsat_maxB_of_cert

#assert_std3 ax_fnspec_compile
#assert_std3 ax_fnspec_compile_maxB
#assert_std3 ax_solve_compile
#assert_std3 ax_correct_compile
#assert_std3 ax_nv_compile
#assert_std3 ax_run_compile
#assert_std3 ax_fnspec_cert
#assert_std3 ax_solve_cert
#assert_std3 ax_solve_maxB_cert
#assert_std3 ax_correct_cert
#assert_std3 ax_correct_maxB_cert
#assert_std3 ax_nv_cert
#assert_std3 ax_nv_maxB_cert
#assert_std3 ax_run_cert
#assert_std3 ax_run_maxB_cert

end LeanQbeTest.T.KissatFidelityParamAuditArm64
