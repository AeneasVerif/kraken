module

import LeanQbe.T.Amd64.Asm.LayoutBridge
import LeanQbe.T.Amd64.LratBytes
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertScc
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.BenchmarkCertKit
import LeanQbe.T.Examples.LratBytes
import LeanQbeTest.T.Common.Fixtures
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.MainCertElab
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbe.T.Amd64.Asm.LayoutBridge

/-!
# End-to-End `LayoutBridge` Verification Tests (`Amd64LayoutBridgeTest`)

Exercises Theorems B and C (`LayoutBridge`) end-to-end (`<= std3`):
1. Compiles a real verified multi-chunk SysV x64 `LinkedCert` (`x64BridgeCert` on `certMod`)
   and lifts it via `linkedCert_assembled_sound` and `linkedCert_assembled_sound_src` onto
   a real `1..15`B `Host.ofLayout` with `CodeImageRefinesHost M0DecodeRel` and
   `x64Target.FnSpec` for ALL `baseAddr : Int64`.
2. Lifts `x64BridgeCert` to `LinkedCertScc` (`x64BridgeScc`) and instantiates
   `linkedCertScc_assembled_sound`.
3. Validates `LeanQbe.T.Amd64.LratBytes.lratCert` (`assembleValidated lratCert.code`,
   `checkProgLowered`, `checkLoweredLit`) and instantiates `linkedCert_assembled_sound` for
   `lratCert` (`0` `Kissat/Build/*` rebuilds).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Amd64LayoutBridgeTest

open Lean Meta Elab Command
open Std Std.ExtHashMap
open Kraken Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Asm LeanQbe.T.Asm
open LeanQbeTest.T.Common.Fixtures

/-! ## 1. Verified X64 `LinkedCert` & `LinkedCertScc` + Meta Literal Assembler -/

theorem certMod_legalSig : LegalSigAll x64LegalTarget certMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

compile_linked_chunks! x64BridgeCert
  x64Target x64Layout x64LegalTarget x64LabelClean certMod 2 (compile := true)

private theorem x64BridgeCert_calls :
    checkChunksCalls [] [] (x64BridgeCert.chunks.map Chunk.acyc) = true := by
  rfl

noncomputable def x64BridgeScc :
    LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean certMod [] [] 0 2048 [] :=
  LinkedCertScc.ofLinkedCert x64BridgeCert rfl x64BridgeCert_calls

/-! ## 2. Concrete Theorem C Instantiations on `x64BridgeCert` & `x64BridgeScc` -/

/-- Unconditional concrete Theorem C witness upgrading `x64BridgeCert` from 4-byte
`x64UniformLayout` to real `1..15`B `Host.ofLayout` for EVERY `baseAddr : Int64`. -/
theorem x64BridgeCert_real_host {lm : LoweredModule}
    (hok : assembleValidated x64BridgeCert.code = .ok lm) (baseAddr : Int64) :
    ∃ h : _root_.Host,
      h.prog = x64BridgeCert.code ∧
      h.layout = lm.toLayout (assembleValidated_wf hok) x64BridgeCert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost M0DecodeRel x64BridgeCert.code h.layout (emitText lm) ∧
      (∀ f ∈ certMod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget (Env.ofModule certMod certΓ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (x64BridgeCert.bound f.name) 0) :=
  linkedCert_assembled_sound x64BridgeCert hok baseAddr certΓ
    certMod_acyclic certMod_wf certMod_wp

/-- Concrete `x64Target.FnSpec` for `main_entry` on the variable-length `Host.ofLayout`
at `baseAddr = 0x400000`, upgraded with zero reproof from `x64BridgeCert`. -/
theorem x64BridgeCert_main_src_at_400000 {lm : LoweredModule}
    (hok : assembleValidated x64BridgeCert.code = .ok lm) :
    ∃ h : _root_.Host,
      h.prog = x64BridgeCert.code ∧
      CodeImageRefinesHost M0DecodeRel x64BridgeCert.code h.layout (emitText lm) ∧
      x64Target.Defined h "main_entry" ∧
      x64Target.FnSpec h "main_entry" mainSpec (x64BridgeCert.bound "main_entry") 0 := by
  obtain ⟨h, hprog, _, _, href, hspecs⟩ := x64BridgeCert_real_host hok 0x400000
  obtain ⟨hdef, hfn⟩ := hspecs fnMain fnMain_mem_certMod
  have ⟨has, hrs⟩ := certMod_legalSig fnMain fnMain_mem_certMod
  have hsrc := fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
    (List.mem_append_left _ (List.mem_map_of_mem fnMain_mem_certMod))
    (certΓ_noExit "main_entry" [i64, i64] [i64]) hfn
  exact ⟨h, hprog, href, hdef, hsrc⟩

/-- Generic Theorem C witness for `x64BridgeCert` (`assemble_layout_sound`). -/
theorem x64BridgeCert_runtime_sound {lm : LoweredModule}
    (hok : assembleValidated x64BridgeCert.code = .ok lm) (baseAddr : Int64) :
    ∃ h : _root_.Host,
      h.prog = x64BridgeCert.code ∧
      CodeImageRefinesHost M0DecodeRel x64BridgeCert.code h.layout (emitText lm) ∧
      x64Target.Defined h "main_entry" ∧
      x64Target.FnSpec h "main_entry" mainSpec (x64BridgeCert.bound "main_entry") 0 := by
  obtain ⟨h, hprog, _, _, href, hspecs⟩ :=
    linkedCert_assembled_sound_src x64BridgeCert hok baseAddr certΓ
      certMod_acyclic certMod_wf certMod_wp certMod_legalSig
      (fun f hf => certΓ_noExit f.name f.as f.rs)
  obtain ⟨hdef, hfn⟩ := hspecs fnMain fnMain_mem_certMod
  exact ⟨h, hprog, href, hdef, hfn⟩

/-- Unconditional concrete Theorem C witness for `LinkedCertScc` (`x64BridgeScc`) onto
real variable-length `Host.ofLayout` for EVERY `baseAddr : Int64`. -/
theorem x64BridgeScc_real_host {lm : LoweredModule}
    (hok : assembleValidated x64BridgeScc.code = .ok lm) (baseAddr : Int64) :
    ∃ h : _root_.Host,
      h.prog = x64BridgeScc.code ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost M0DecodeRel x64BridgeScc.code h.layout (emitText lm) ∧
      (∀ f ∈ certMod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (LinkRec.Env.onlyFn f (x64BridgeScc.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (x64BridgeScc.bound f.name) 0) := by
  obtain ⟨h, hprog, _, hu, href, hspecs⟩ :=
    linkedCertScc_assembled_sound x64BridgeScc hok baseAddr certMod_wf
  exact ⟨h, hprog, hu, href, hspecs⟩

/-- Theorem C witness instantiating `linkedCert_assembled_sound` on pre-verified
`LeanQbe.T.Amd64.LratBytes.lratCert`. -/
theorem lratCert_assembled_sound {lm : LoweredModule}
    (hok : assembleValidated LeanQbe.T.Amd64.LratBytes.lratCert.code = .ok lm)
    (baseAddr : Int64)
    (Γ : Env)
    (hacyc : LeanQbe.T.Examples.LratBytes.lratBytesModule.checkAcyclic = true)
    (hwf : ∀ f ∈ LeanQbe.T.Examples.LratBytes.lratBytesModule.fns, f.Wf)
    (hwp : ∀ f ∈ LeanQbe.T.Examples.LratBytes.lratBytesModule.fns,
      ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ h : _root_.Host,
      h.prog = LeanQbe.T.Amd64.LratBytes.lratCert.code ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost M0DecodeRel LeanQbe.T.Amd64.LratBytes.lratCert.code
        h.layout (emitText lm) ∧
      (∀ f ∈ LeanQbe.T.Examples.LratBytes.lratBytesModule.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (Env.ofModule LeanQbe.T.Examples.LratBytes.lratBytesModule Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (LeanQbe.T.Amd64.LratBytes.lratCert.bound f.name) 0) := by
  obtain ⟨h, hprog, _, hu, href, hspecs⟩ :=
    linkedCert_assembled_sound LeanQbe.T.Amd64.LratBytes.lratCert hok baseAddr Γ hacyc hwf hwp
  exact ⟨h, hprog, hu, href, hspecs⟩

/-! ## 3. Runtime Smoke Check on `x64BridgeCert.code` (Meta Verification) -/

run_meta do
  let certCode := x64BridgeCert.aux.c0_code ++ x64BridgeCert.aux.c1_code ++
    x64BridgeCert.aux.c2_code
  let lmBridge ← match assembleValidated certCode with
    | .ok lm => pure lm
    | .error e => throwError "assembleValidated x64BridgeCert failed: {e}"
  unless checkProgLowered certCode lmBridge &&
      checkLoweredLit certCode lmBridge && lmBridge.codeEnd > 0 do
    throwError "checkLoweredLit / checkProgLowered x64BridgeCert failed"
  logInfo m!"Amd64LayoutBridgeTest OK: bridge={lmBridge.codeEnd}B"

end LeanQbeTest.T.Amd64LayoutBridgeTest
