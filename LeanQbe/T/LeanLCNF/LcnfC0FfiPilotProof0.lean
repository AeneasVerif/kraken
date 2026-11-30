/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
public import LeanQbe.T.LeanLCNF.LcnfC0FfiSpec
public import LeanQbe.T.LeanLCNF.LcnfC0LinkKit
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FfiPilot
public import LeanQbe.T.Examples.Kissat.PlainLemmas
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.c0_xor_bytes
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.lcnf_c0_kissat_raw
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.lcnf_c0_kissat_solve_ba
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.lcnf_c0_kissat_solve_nat

/-!
# Legacy Compatibility Shell `F3` Pilot C0 (`LcnfC0FfiPilotProof0`)

Compatibility re-exports (`pilotC0Env`, lookup helpers, separation helpers) and `Γ`-specialized
WP wrappers delegating to canonical per-function leaves under `Runtime.Proofs.FfiPilot.*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.LcnfC0FfiPilot

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.Examples.Kissat.Plain

public section

/-! ## 1. Specifications (`K2a` Kernel & 5 Thin Non-Aborting C0 Wrappers)

Re-exported from canonical `Runtime.Spec.FfiPilot` (`L0b`); proofs stay here until Wave 2 (`L6`). -/

export LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot (
  pilotXorBaOk instDecidablePilotXorBaOk pilotXorNatOk instDecidablePilotXorNatOk
  c0XorBytesSpec pilotKissatRawSpec pilotKissatSolveBASpec pilotKissatSolveNatSpec
  pilotXorBASpec pilotXorNatSpec)

/-! ## 2. Pilot C0 Table & Environment Composition -/

/-- Specification table for `pilotC0_fns`. -/
@[expose] def pilotC0SpecEntries : List SpecEntry :=
  [ SpecEntry.ofFn c0_xor_bytes c0XorBytesSpec true
  , SpecEntry.ofFn lcnf_c0_kissat_raw pilotKissatRawSpec true
  , SpecEntry.ofFn lcnf_c0_kissat_solve_ba pilotKissatSolveBASpec true
  , SpecEntry.ofFn lcnf_c0_kissat_solve_nat pilotKissatSolveNatSpec true
  , SpecEntry.ofFn lcnf_c0_xor_ba pilotXorBASpec true
  , SpecEntry.ofFn lcnf_c0_xor_nat pilotXorNatSpec true
  ]

theorem pilotC0SpecEntries_nodup : (pilotC0SpecEntries.map SpecEntry.name).Nodup :=
  Runtime.Spec.FfiPilot.specs_nodup

theorem pilotC0_table_sat :
    (Env.ofTable pilotC0SpecEntries).Sat Runtime.Spec.FfiPilot.specs :=
  Env.Sat.ofTable_self pilotC0SpecEntries_nodup

theorem pilotC0_table_of_mem {e : SpecEntry} (he : e ∈ pilotC0SpecEntries)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost} (h : e.eff xs m Q X) :
    Env.ofTable pilotC0SpecEntries e.name e.as e.rs xs m Q X :=
  Env.ofTable_of_mem he pilotC0SpecEntries_nodup h

@[expose] def ffiPureMod : Module := { ffiMod with externs := [] }

/-- Core `plainModule` environment supporting both general correctness and deterministic UNSAT/SAT
witnesses. -/
@[expose] def pilotPlainEnv : Env := mkPlainEnv plainSolveBytesCoreSpec

/-- Environment covering `plainModule`, `ffiMod`, and `pilotC0_fns`. -/
@[expose] def pilotC0Env : Env := fun f as bs xs m Q X =>
  Env.ofModule plainModule pilotPlainEnv f as bs xs m Q X ∨
    Env.ofModule ffiPureMod ffiEnv f as bs xs m Q X ∨
      Env.ofTable pilotC0SpecEntries f as bs xs m Q X

/-- `pilotC0Env` satisfies all `6` canonical `Runtime.Spec.FfiPilot.specs` rows. -/
theorem pilotC0Env_sat : pilotC0Env.Sat Runtime.Spec.FfiPilot.specs :=
  fun e he xs m Q X h => Or.inr (Or.inr (pilotC0_table_sat e he xs m Q X h))

/-! ## 3. Environment Lookup & Separation Helpers -/

theorem pilotC0Env_kissat_solve_bytes {xs m Q X}
    (h : plainSolveBytesCoreSpec xs m Q X) :
    pilotC0Env "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X := by
  refine Or.inl ⟨?_, ?_⟩
  · decide
  · exact mkPlainEnv_solve_bytes plainSolveBytesCoreSpec (fun _ _ _ _ h' => h') _ m _ X h

private theorem ffiEnv_of_mem {e : SpecEntry} (he : e ∈ ffiSpecEntries)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost} (h : e.eff xs m Q X) :
    ffiEnv e.name e.as e.rs xs m Q X :=
  Env.ofTable_of_mem he ffiSpecEntries_nodup h

theorem pilotC0Env_ffi_mem {e : SpecEntry} (he : e ∈ ffiSpecEntries)
    (hm : (e.name, e.as, e.rs) ∈ ffiPureMod.sigs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost} (h : e.eff xs m Q X) :
    pilotC0Env e.name e.as e.rs xs m Q X :=
  Or.inr (Or.inl ⟨hm, ffiEnv_of_mem he h⟩)

theorem pilotC0Env_get_end {xs m Q X}
    (h : ffiGetEndSpec xs m Q (fun _ _ _ _ => False)) :
    pilotC0Env "lcnf_ffi_get_end" [i64] [i64] xs m Q X :=
  pilotC0Env_ffi_mem (e := SpecEntry.ofFn lcnf_ffi_get_end ffiGetEndSpec true)
    (by simp [ffiSpecEntries]) (by decide) h

theorem pilotC0Env_carve_scratch {xs m Q X}
    (h : ffiCarveScratchSpec xs m Q (fun _ _ _ _ => False)) :
    pilotC0Env "lcnf_ffi_carve_scratch" [i64, i64] [i64] xs m Q X :=
  pilotC0Env_ffi_mem (e := SpecEntry.ofFn lcnf_ffi_carve_scratch ffiCarveScratchSpec true)
    (by simp [ffiSpecEntries]) (by decide) h

theorem pilotC0Env_restore_scratch {xs m Q X}
    (h : ffiRestoreScratchSpec xs m Q (fun _ _ _ _ => False)) :
    pilotC0Env "lcnf_ffi_restore_scratch" [i64, i64] [] xs m Q X :=
  pilotC0Env_ffi_mem (e := SpecEntry.ofFn lcnf_ffi_restore_scratch ffiRestoreScratchSpec true)
    (by simp [ffiSpecEntries]) (by decide) h

theorem pilotC0Env_ba_ptr {xs m Q X}
    (h : ffiBaPtrSpec xs m Q (fun _ _ _ _ => False)) :
    pilotC0Env "lcnf_ffi_ba_ptr" [i64] [i64] xs m Q X :=
  pilotC0Env_ffi_mem (e := SpecEntry.ofFn lcnf_ffi_ba_ptr ffiBaPtrSpec true)
    (by simp [ffiSpecEntries]) (by decide) h

theorem pilotC0Env_ba_len {xs m Q X}
    (h : ffiBaLenSpec xs m Q (fun _ _ _ _ => False)) :
    pilotC0Env "lcnf_ffi_ba_len" [i64] [i64] xs m Q X :=
  pilotC0Env_ffi_mem (e := SpecEntry.ofFn lcnf_ffi_ba_len ffiBaLenSpec true)
    (by simp [ffiSpecEntries]) (by decide) h

theorem pilotC0Env_ba_wrap_ok {xs m Q X}
    (h : ffiBaWrapOkSpec xs m Q (fun _ _ _ _ => False)) :
    pilotC0Env "lcnf_ffi_ba_wrap_ok" [i64, i64, i64] [i64] xs m Q X :=
  pilotC0Env_ffi_mem (e := SpecEntry.ofFn lcnf_ffi_ba_wrap_ok ffiBaWrapOkSpec true)
    (by simp [ffiSpecEntries]) (by decide) h

theorem pilotC0Env_nat_bytes_len {xs m Q X}
    (h : ffiNatBytesLenSpec xs m Q (fun _ _ _ _ => False)) :
    pilotC0Env "lcnf_ffi_nat_bytes_len" [i64] [i64] xs m Q X :=
  pilotC0Env_ffi_mem (e := SpecEntry.ofFn lcnf_ffi_nat_bytes_len ffiNatBytesLenSpec true)
    (by simp [ffiSpecEntries]) (by decide) h

theorem pilotC0Env_nat_bytes_ptr {xs m Q X}
    (h : ffiNatBytesPtrSpec xs m Q (fun _ _ _ _ => False)) :
    pilotC0Env "lcnf_ffi_nat_bytes_ptr" [i64, i64] [i64] xs m Q X :=
  pilotC0Env_ffi_mem (e := SpecEntry.ofFn lcnf_ffi_nat_bytes_ptr ffiNatBytesPtrSpec true)
    (by simp [ffiSpecEntries]) (by decide) h

theorem pilotC0Env_nat_wrap_ok {xs m Q X}
    (h : ffiNatWrapOkSpec xs m Q (fun _ _ _ _ => False)) :
    pilotC0Env "lcnf_ffi_nat_wrap_ok" [i64, i64, i64] [i64] xs m Q X :=
  pilotC0Env_ffi_mem (e := SpecEntry.ofFn lcnf_ffi_nat_wrap_ok ffiNatWrapOkSpec true)
    (by simp [ffiSpecEntries]) (by decide) h

theorem pilotC0Env_c0_xor_bytes {xs m Q X}
    (h : c0XorBytesSpec xs m Q (fun _ _ _ _ => False)) :
    pilotC0Env "c0_xor_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X :=
  Or.inr (Or.inr (pilotC0_table_of_mem
    (e := SpecEntry.ofFn c0_xor_bytes c0XorBytesSpec true) (by simp [pilotC0SpecEntries]) h))

theorem pilotC0Env_kissat_raw {xs m Q X}
    (h : pilotKissatRawSpec xs m Q (fun _ _ _ _ => False)) :
    pilotC0Env "lcnf_c0_kissat_raw" [i64, i64, i64, i64, i64] [i64] xs m Q X :=
  Or.inr (Or.inr (pilotC0_table_of_mem
    (e := SpecEntry.ofFn lcnf_c0_kissat_raw pilotKissatRawSpec true)
    (by simp [pilotC0SpecEntries]) h))

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  bv64_sub_max_lt_iff bv8_xor_u8_eq
  baObjShell baObj_eq_fc baObj_payload_split baObj_payload_merge
  taggedScrTail tagged_eq_fc tagged_array64_split tagged_array64_merge
  mpzHeapShell mpz_eq_fc mpz_heap_split mpz_heap_merge
  restore_xor_scratch_region bytesOfNatS_len_le
  ffiCarve_wend_add_tail ffiCarve_wptr_add_wcap ffiCarve_rem_reclaim)

/-! ## 4. Compatibility WP Specializations -/

theorem c0_xor_bytes_wp :
    ∀ xs m Q X, c0XorBytesSpec xs m Q X → Func.wp pilotC0Env c0_xor_bytes.body xs m Q X :=
  Runtime.Proofs.FfiPilot.c0_xor_bytes_wp pilotC0Env

theorem lcnf_c0_kissat_raw_wp :
    ∀ xs m Q X, pilotKissatRawSpec xs m Q X →
      Func.wp pilotC0Env lcnf_c0_kissat_raw.body xs m Q X :=
  Runtime.Proofs.FfiPilot.lcnf_c0_kissat_raw_wp pilotC0Env
    (fun _ _ _ _ => pilotC0Env_get_end) (fun _ _ _ _ => pilotC0Env_carve_scratch)
    (fun _ _ _ _ => pilotC0Env_kissat_solve_bytes) (fun _ _ _ _ => pilotC0Env_restore_scratch)

theorem lcnf_c0_kissat_solve_ba_wp :
    ∀ xs m Q X, pilotKissatSolveBASpec xs m Q X →
      Func.wp pilotC0Env lcnf_c0_kissat_solve_ba.body xs m Q X :=
  Runtime.Proofs.FfiPilot.lcnf_c0_kissat_solve_ba_wp pilotC0Env
    (fun _ _ _ _ => pilotC0Env_ba_len) (fun _ _ _ _ => pilotC0Env_ba_ptr)
    (fun _ _ _ _ => pilotC0Env_kissat_raw)

theorem lcnf_c0_kissat_solve_nat_wp :
    ∀ xs m Q X, pilotKissatSolveNatSpec xs m Q X →
      Func.wp pilotC0Env lcnf_c0_kissat_solve_nat.body xs m Q X :=
  Runtime.Proofs.FfiPilot.lcnf_c0_kissat_solve_nat_wp pilotC0Env
    (fun _ _ _ _ => pilotC0Env_nat_bytes_len) (fun _ _ _ _ => pilotC0Env_nat_bytes_ptr)
    (fun _ _ _ _ => pilotC0Env_kissat_raw)

end

end LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
