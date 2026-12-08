/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Det.OpDet
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Det.TargetLift
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbeTest.T.Common.Fixtures
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Det.OpDet
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Theorem A AAPCS64 AArch64 Determinism Tests (`FlatInterpDetArm64Test`)

AAPCS64 AArch64 machine-level lifting validation for `LeanQbe.T.Det.TargetLift`:
- `LinkedCert.det_eventually` on `armDetCert` (`compile_linked_chunks!` for `armTarget`)
- `LinkedCertScc.det_eventually` on `armDetSccCert` (`LinkedCertScc.ofLinkedCert`)
- `compile_sound_det` on single-chunk `armDetMono`
- Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.FlatInterpDetArm64Test

open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbeTest.T.Common.Fixtures
open Kraken

theorem certMod_opsDet : certMod.opsDet = true :=
  Module.opsDet_of_exprOpsDet certMod_wf (by t_kernel_rfl)

theorem certMod_moduleOk : ModuleOk certΓ certMod :=
  Module.moduleOk_of_checkAcyclic certMod_acyclic certMod_wf certMod_wp

theorem certMod_noExit :
    ∀ args m Q X X',
      certΓ fnMain.name fnMain.as fnMain.rs args m Q X →
      certΓ fnMain.name fnMain.as fnMain.rs args m Q X' :=
  fun _ _ _ _ _ h => certΓ_noExit fnMain.name fnMain.as fnMain.rs _ _ _ _ _ h

theorem certMod_arm_legalSig : LegalSigAll armLegalTarget certMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

linked_seg_cert! armDetCert
  armTarget armLayout armLegalTarget armLabelClean certMod (hints := live) (chunkSize := 2)

private theorem armDetCert_calls :
    checkChunksCalls [] [] (armDetCert.chunks.map Chunk.acyc) = true := by rfl

noncomputable def armDetSccCert :
    LinkedCertScc armTarget armLayout armLegalTarget armLabelClean certMod :=
  LinkedCertScc.ofLinkedCert armDetCert rfl armDetCert_calls

private theorem armDetScc_acyc :
    ∀ c ∈ armDetSccCert.chunks, ∃ cc, c = Chunk.acyc cc := by
  intro c hc
  dsimp only [armDetSccCert, LinkedCertScc.ofLinkedCert] at hc
  rcases List.mem_map.mp hc with ⟨cc, _, rfl⟩
  exact ⟨cc, rfl⟩

/-- End-to-end arbitrary-`Host` AAPCS64 AArch64 machine operational determinism (`LinkedCert`). -/
theorem armDetCert_det_eventually :
    ∃ F : Tup Val fnMain.as → Mem 64 → Tup Val fnMain.rs × Mem 64,
      ∀ (h : armTarget.mach.Host) (k₀ : Nat),
        armDetCert.code.IsInfixAt (armTarget.mach.prog h) k₀ →
        armTarget.LabelsUnique h →
        ∀ (args : Tup Val fnMain.as) (m : Mem 64) (Q : Post fnMain.rs),
          certΓ fnMain.name fnMain.as fnMain.rs args m Q (fun _ _ _ _ => False) →
          ∀ (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop),
            armTarget.ArgsIn args s → armTarget.frameSpec.raReg s ra →
            armTarget.frameSpec.spEntry (armTarget.mach.getGpr s armTarget.frame.sp) →
            (armTarget.mach.mem s =⋆ Eq m ⋆
              armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra
                (armDetCert.bound fnMain.name) ⋆ R) →
            Eventually (armTarget.mach.step h)
              (fun st =>
                armTarget.mach.pc st = ra ∧
                Q (F args m).1 (F args m).2 ∧
                armTarget.RetsIn (F args m).1 (armTarget.mach.data st) ∧
                armTarget.Restored s (armTarget.mach.data st) ∧
                (armTarget.mach.mem (armTarget.mach.data st) =⋆
                  Eq (F args m).2 ⋆
                    armTarget.Exit (armTarget.mach.getGpr s armTarget.frame.sp)
                      (armDetCert.bound fnMain.name) ⋆ R))
              (armTarget.mach.mkState s (armTarget.mach.labelAddr h fnMain.name)) :=
  armDetCert.det_eventually certMod_moduleOk rfl rfl certMod_opsDet
    certMod_arm_legalSig fnMain_mem_certMod certMod_noExit

/-- End-to-end `LinkedCertScc.det_eventually` on AAPCS64 AArch64 `armDetSccCert`. -/
theorem armDetSccCert_det_eventually :
    ∃ F : Tup Val fnMain.as → Mem 64 → Tup Val fnMain.rs × Mem 64,
      ∀ (args : Tup Val fnMain.as) (m : Mem 64) (Q : Post fnMain.rs),
        certΓ fnMain.name fnMain.as fnMain.rs args m Q (fun _ _ _ _ => False) →
        ∀ (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop),
          armTarget.ArgsIn args s → armTarget.frameSpec.raReg s ra →
          armTarget.frameSpec.spEntry (armTarget.mach.getGpr s armTarget.frame.sp) →
          (armTarget.mach.mem s =⋆ Eq m ⋆
            armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra
              (armDetSccCert.bound fnMain.name) ⋆ R) →
          Eventually (armTarget.mach.step armDetSccCert.host)
            (fun st =>
              armTarget.mach.pc st = ra ∧
              Q (F args m).1 (F args m).2 ∧
              armTarget.RetsIn (F args m).1 (armTarget.mach.data st) ∧
              armTarget.Restored s (armTarget.mach.data st) ∧
              (armTarget.mach.mem (armTarget.mach.data st) =⋆
                Eq (F args m).2 ⋆
                  armTarget.Exit (armTarget.mach.getGpr s armTarget.frame.sp)
                    (armDetSccCert.bound fnMain.name) ⋆ R))
            (armTarget.mach.mkState s (armTarget.mach.labelAddr armDetSccCert.host fnMain.name)) :=
  armDetSccCert.det_eventually certMod_moduleOk rfl rfl certMod_opsDet armDetScc_acyc
    fnMain_mem_certMod (certMod_arm_legalSig fnMain fnMain_mem_certMod).1
    (certMod_arm_legalSig fnMain fnMain_mem_certMod).2

linked_seg_cert! armDetMono
  armTarget armLayout armLegalTarget armLabelClean certMod (hints := live) (chunkSize := 6)

/-- Direct `compile_sound_det` instantiation on single-chunk `certMod` (`armDetMono.compiled`). -/
theorem arm_compile_sound_det_certMod :
    ∀ p ∈ armDetMono.compiled.bounds, ∃ f ∈ certMod.fns, p.1 = f.name ∧
      armTarget.Defined armDetMono.compiled.host p.1 ∧
      ∃ F : Tup Val f.as → Mem 64 → Tup Val f.rs × Mem 64,
        ∀ (args : Tup Val f.as) (m : Mem 64) (Q : Post f.rs),
          certΓ f.name f.as f.rs args m Q (fun _ _ _ _ => False) →
          ∀ (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop),
            armTarget.ArgsIn args s → armTarget.frameSpec.raReg s ra →
            armTarget.frameSpec.spEntry (armTarget.mach.getGpr s armTarget.frame.sp) →
            (armTarget.mach.mem s =⋆ Eq m ⋆
              armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra p.2 ⋆ R) →
            Eventually (armTarget.mach.step armDetMono.compiled.host)
              (fun st =>
                armTarget.mach.pc st = ra ∧
                Q (F args m).1 (F args m).2 ∧
                armTarget.RetsIn (F args m).1 (armTarget.mach.data st) ∧
                armTarget.Restored s (armTarget.mach.data st) ∧
                (armTarget.mach.mem (armTarget.mach.data st) =⋆
                  Eq (F args m).2 ⋆
                    armTarget.Exit (armTarget.mach.getGpr s armTarget.frame.sp) p.2 ⋆ R))
              (armTarget.mach.mkState s (armTarget.mach.labelAddr armDetMono.compiled.host p.1)) :=
  compile_sound_det armTarget armDetMono.compiled.host armLegalTarget certMod certΓ 0
    _ armDetMono.compiled.code armDetMono.compiled.bounds 0
    (by
      rw [armDetMono.fns_eq]
      exact armDetMono.compiled.compileModule_eq)
    armDetMono.compiled.code_infix_host
    armDetMono.compiled.labelsUnique certMod_moduleOk rfl rfl certMod_opsDet
    certMod_arm_legalSig armDetMono.supportsAll
    (fun f _ => certΓ_noExit f.name f.as f.rs)

#assert_std3 arm_compile_sound_det_certMod

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``armDetCert_det_eventually, ``armDetSccCert_det_eventually]
end LeanQbeTest.T.FlatInterpDetArm64Test

end
