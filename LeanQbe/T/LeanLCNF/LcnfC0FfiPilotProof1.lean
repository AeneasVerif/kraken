/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0FfiPilotProof0
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.lcnf_c0_xor_ba
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.lcnf_c0_xor_nat

/-!
# Legacy Compatibility Shell `F3` Pilot XOR (`LcnfC0FfiPilotProof1`)

Compatibility `Γ`-specialized WP wrappers for `lcnf_c0_xor_ba` / `lcnf_c0_xor_nat` delegating to
`Runtime.Proofs.FfiPilot.*`, plus `pilotC0_table_impl`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.LcnfC0FfiPilot

open LeanQbe.T
open LeanQbe.T.LeanLCNF

private theorem hBaLen : pilotC0Env.Has "lcnf_ffi_ba_len" ffiBaLenSpec :=
  fun _ _ _ _ => pilotC0Env_ba_len

private theorem hBaWrapOk : pilotC0Env.Has "lcnf_ffi_ba_wrap_ok" ffiBaWrapOkSpec :=
  fun _ _ _ _ => pilotC0Env_ba_wrap_ok

private theorem hBaPtr : pilotC0Env.Has "lcnf_ffi_ba_ptr" ffiBaPtrSpec :=
  fun _ _ _ _ => pilotC0Env_ba_ptr

private theorem hGetEnd : pilotC0Env.Has "lcnf_ffi_get_end" ffiGetEndSpec :=
  fun _ _ _ _ => pilotC0Env_get_end

private theorem hCarve : pilotC0Env.Has "lcnf_ffi_carve_scratch" ffiCarveScratchSpec :=
  fun _ _ _ _ => pilotC0Env_carve_scratch

private theorem hXor : pilotC0Env.Has "c0_xor_bytes" c0XorBytesSpec :=
  fun _ _ _ _ => pilotC0Env_c0_xor_bytes

private theorem hRestore : pilotC0Env.Has "lcnf_ffi_restore_scratch" ffiRestoreScratchSpec :=
  fun _ _ _ _ => pilotC0Env_restore_scratch

private theorem hNatLen : pilotC0Env.Has "lcnf_ffi_nat_bytes_len" ffiNatBytesLenSpec :=
  fun _ _ _ _ => pilotC0Env_nat_bytes_len

private theorem hNatWrapOk : pilotC0Env.Has "lcnf_ffi_nat_wrap_ok" ffiNatWrapOkSpec :=
  fun _ _ _ _ => pilotC0Env_nat_wrap_ok

private theorem hNatPtr : pilotC0Env.Has "lcnf_ffi_nat_bytes_ptr" ffiNatBytesPtrSpec :=
  fun _ _ _ _ => pilotC0Env_nat_bytes_ptr

public section

theorem lcnf_c0_xor_ba_wp :
    ∀ xs m Q X, pilotXorBASpec xs m Q X → Func.wp pilotC0Env lcnf_c0_xor_ba.body xs m Q X :=
  Runtime.Proofs.FfiPilot.lcnf_c0_xor_ba_wp pilotC0Env
    hBaLen hBaWrapOk hBaPtr hGetEnd hCarve hXor hRestore

theorem lcnf_c0_xor_nat_wp :
    ∀ xs m Q X, pilotXorNatSpec xs m Q X → Func.wp pilotC0Env lcnf_c0_xor_nat.body xs m Q X :=
  Runtime.Proofs.FfiPilot.lcnf_c0_xor_nat_wp pilotC0Env
    hNatLen hNatWrapOk hNatPtr hGetEnd hCarve hXor hRestore

theorem pilotC0_table_impl : TableImpl pilotC0Env pilotC0_fns pilotC0SpecEntries := by
  dsimp only [pilotC0_fns, pilotC0SpecEntries, TableImpl]
  refine ⟨SpecEntry.Impl.of c0_xor_bytes_wp, SpecEntry.Impl.of lcnf_c0_kissat_raw_wp,
    SpecEntry.Impl.of lcnf_c0_kissat_solve_ba_wp,
    SpecEntry.Impl.of lcnf_c0_kissat_solve_nat_wp,
    SpecEntry.Impl.of lcnf_c0_xor_ba_wp, SpecEntry.Impl.of lcnf_c0_xor_nat_wp, trivial⟩

end

end LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
