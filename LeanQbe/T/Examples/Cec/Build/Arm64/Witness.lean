/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Cec.Build.WitnessFlat
public import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Witness
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Examples.Bitblast.Build.CertElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Witness

/-!
# Closed AArch64 Certificate for Standalone Witness Checker (`Cec.Build.Arm64.Witness`)

Certifies all `23` C0 functions of `aigWitnessModule` (`0` externs, `0` exits, bound `192` B)
against `Oracle.Arm64.Witness.hints` on AAPCS64 Arm64 (`maxBound = 4096`, `0` `Spill`/`Live`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Arm64.Witness

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Cec.Build
open LeanQbe.T.Examples.Cec.Witness.Src.Module
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Cec.Build.aigWitFlatMod.fns
  (hints := LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Witness.hints)
  (ext := ([] : List (SigEntry × Nat)))
  (chunkSize := 1) (maxDirs := 600) (maxBound := 4096) (pruneExt := false)

theorem wit_fns_eq : aigWitnessModule.fns = SegChunks.allFns [cert] := by
  change aigWitnessModule.fns = cert.fns ++ []
  rw [List.append_nil]
  exact aigWitFlatMod_fns_eq.symm

theorem wit_link :
    checkLinkList armLayout [] (SegChunks.allChunks [cert]) = true := by
  t_kernel_rfl

/-- Closed `LinkedCert` for `aigWitnessModule` (`23` fns, `0` externs, `maxBound = 4096`). -/
@[expose] noncomputable def witCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      aigWitnessModule [] [] 0 4096 :=
  LinkedCert.ofSegs [cert] wit_fns_eq wit_link

theorem wit_emit_fns_eq : aigWitnessModule.fns = chunksFns witCert.chunks :=
  witCert.fns_eq

theorem wit_bound_le : witCert.bound "aig_check_witness" ≤ 4096 :=
  Nat.le_trans (chunks_bound_le witCert.chunks "aig_check_witness") witCert.maxBound_le

theorem wit_bound_eq : witCert.bound "aig_check_witness" = 192 := by
  t_kernel_rfl

theorem wit_bound_le_2048 : witCert.bound "aig_check_witness" ≤ 2048 :=
  wit_bound_eq ▸ (by decide)

theorem wit_bounds_le : (witCert.bounds.all fun p => Nat.ble p.2 4096) = true := by
  have hnodupFns : (List.map Fn.name aigWitnessModule.fns).Nodup := by
    have h1 := (List.nodup_append.mp (checkLinkList_parts witCert.linkCheck).2.2.2.1).1
    simpa [witCert.fns_eq] using h1
  have hnodup := witCert.bounds_nodup hnodupFns
  rw [List.all_eq_true]
  intro p hp
  rw [Nat.ble_eq]
  have hfind : lookupFnBound (chunksBounds witCert.chunks) p.1 = some p.2 :=
    lookupFnBound_of_mem_nodup hnodup hp
  have hle := chunks_bound_le witCert.chunks p.1
  rw [hfind, Option.getD_some] at hle
  exact Nat.le_trans hle witCert.maxBound_le

theorem wit_hints_eq :
    Oracle.Arm64.Witness.hints = chunksHints witCert.chunks := by
  dsimp only [witCert, LinkedCert.ofSegs]
  kb_hints_unfold LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Witness

theorem wit_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        aigWitnessModule.fns Oracle.Arm64.Witness.hints =
      Except.ok (witCert.code, witCert.bounds) := by
  rw [wit_emit_fns_eq, wit_hints_eq]
  rcases checkLinkList_parts witCert.linkCheck with ⟨hchk, _, _, hnodup, _⟩
  exact compileModule_chunks_eq witCert.chunks hchk (List.nodup_append.mp hnodup).1

end LeanQbe.T.Examples.Cec.Build.Arm64.Witness
