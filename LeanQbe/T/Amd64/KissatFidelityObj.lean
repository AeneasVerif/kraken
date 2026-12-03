/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Examples.Kissat.Build.Amd64.FEmitData
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Full
import LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked

/-!
# Certified `.o` Byte Provenance for Kissat `fullCert` on SysV x86-64 (`KissatFidelityObj`)

1. `fid_x64_emit_eq`: kernel `compileModule` equality linking computable
   `FEmitData.{fns, hints}` (used by `bench/kissat/build_solver.sh --emit obj-certified`) to
   `(Full.fullCert.code, Full.fullCert.bounds)`.
2. `fid_x64_obj_sound`: closed-module (`loopAlign = false`, `relocs = []`) instantiation of
   `AsmV2.lowerDirectives_closed_sound` on `Full.fullCert.code`: the emitted `.text` bytes are
   exactly `assembleX64With rc fullCert.code` and refine the directive program
   (`CodeBlobRefinesProg XedKrakenDecodeRel`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObj

open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Examples.Kissat.Build.Amd64

/-- `FEmitData.fns` is exactly the function list of `Full.fullCert.chunks`. -/
theorem fid_x64_fns_eq : FEmitData.fns = chunksFns Full.fullCert.chunks :=
  Full.fullCert.fns_eq

/-- `FEmitData.hints` is exactly the hint list of `Full.fullCert.chunks`. -/
theorem fid_x64_hints_eq : FEmitData.hints = chunksHints Full.fullCert.chunks :=
  LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked.h_kissat_hints

/-- Kernel-proven bridge connecting `FEmitData.{fns, hints}` directly to `Full.fullCert`. -/
theorem fid_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        FEmitData.fns FEmitData.hints =
      Except.ok (Full.fullCert.code, Full.fullCert.bounds) := by
  rw [fid_x64_fns_eq, fid_x64_hints_eq]
  exact Full.fullCert.compiled.compileModule_eq

/-- Closed-module (`loopAlign = false`, `relocs = []`) `.text` soundness of `Full.fullCert.code`.
-/
theorem fid_x64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals Full.fullCert.code false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc : RelaxChoices,
      assembleX64With rc Full.fullCert.code none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc Full.fullCert.code baseAddr
      let exe := Kraken.Layout.apply layout Full.fullCert.code
      (∃ hsmall : exe.sizeBefore Full.fullCert.code.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host Full.fullCert.code layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        Full.fullCert.code layout blob :=
  lowerDirectives_closed_sound globals Full.fullCert.code true lm h hno baseAddr

end LeanQbe.T.Amd64.KissatFidelityObj
