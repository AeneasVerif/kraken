/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ElfLower
public import LeanQbe.T.Examples.Kissat.Build.Arm64.FEmitData
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Full
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked

/-!
# Certified `.o` Byte Provenance for Kissat `fullCert` on AAPCS64 Arm64 (`KissatFidelityObj`)

1. `fid_arm64_emit_eq`: kernel `compileModule` equality linking computable
   `FEmitData.{fns, hints}` (used by `bench/kissat/build_solver.sh --emit obj-certified`) to
   `(Full.fullCert.code, Full.fullCert.bounds)`.
2. `fid_arm64_obj_sound`: closed-module (`loopAlign = false`, `relocs = []`) instantiation of
   `AsmV2.lowerDirectives_closed_sound` on `Full.fullCert.code`: the emitted `.text` blob is
   exactly `assembleArm64 fullCert.code choices` and every directive's bytes are sound
   (`DirsBytesSound`, grounded in `ArmXmlSpec` + `ArmMatchesKraken`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObj

open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Examples.Kissat.Build.Arm64

/-- `FEmitData.fns` is exactly the function list of `Full.fullCert.chunks`. -/
theorem fid_arm64_fns_eq : FEmitData.fns = chunksFns Full.fullCert.chunks :=
  Full.fullCert.fns_eq

/-- `FEmitData.hints` is exactly the hint list of `Full.fullCert.chunks`. -/
theorem fid_arm64_hints_eq : FEmitData.hints = chunksHints Full.fullCert.chunks :=
  LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked.h_kissat_hints

/-- Kernel-proven bridge connecting `FEmitData.{fns, hints}` directly to `Full.fullCert`. -/
theorem fid_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        FEmitData.fns FEmitData.hints =
      Except.ok (Full.fullCert.code, Full.fullCert.bounds) := by
  rw [fid_arm64_fns_eq, fid_arm64_hints_eq]
  exact Full.fullCert.compiled.compileModule_eq

/-- Closed-module (`loopAlign = false`, `relocs = []`) `.text` soundness of `Full.fullCert.code`.
-/
theorem fid_arm64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals Full.fullCert.code false true = .ok lm)
    (hno : lm.relocs = []) :
    ∃ choices : AsmV2.RelaxChoices,
      assembleArm64 Full.fullCert.code choices = .ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧
      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      DirsBytesSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob) Full.fullCert.code 0 ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=
  lowerDirectives_closed_sound globals Full.fullCert.code false true lm h hno

end LeanQbe.T.Arm64.KissatFidelityObj
