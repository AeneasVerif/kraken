module

import LeanQbe.T.Arm64.LcnfC0FfiCertArm64
import LeanQbe.T.Arm64.TargLemmas
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbeTest.T.LcnfC0ExternF3Common
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.LcnfC0FfiCertArm64
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.LcnfC0ExternF3Common
meta import LeanQbe.T.MainHints

/-!
# Shard `F3` AAPCS64 Arm64 E2E `C0Extern` + `weakenNoExit` Suite (`LcnfC0ExternF3Arm64Test`)

End-to-end AAPCS64 Arm64 verification for `LCNF↔C0 FFI` Shard `F3` (SysV x86-64 companion is
`LcnfC0ExternF3Test`):
1. Architecture-isolation `#eval` audit (`0` `Amd64`/`Kraken.X64` imports).
2. Zero-recompilation three-tier `linkC0RtWithFfiCert` (`LinkedCert`) and
   `linkC0RtWithFfiSccCert` (`LinkedCertScc`) composition linking pure zero-exit C0 kernel
   `f3KernelMod` (`exits = []`, lifted FIRST via `.weakenNoExit rtExitSyms 64`), pre-verified
   `rtC0WithFfiArm64Cert` / `rtC0WithFfiArm64SccCert` (`95` fns), and compiled Lean callers
   (`f3MixTfs` + real-extracted `f3RealTfs`).
3. Whole-module `ModuleOk` via `lowerModuleWithExts_c0RtFfi_moduleOk` and closed arbitrary-host
   `armTarget.Defined` + `armTarget.FnSpec` certificates via `lean_fn_compiled_exts_c0RtFfi` and
   `lean_fn_compiled_exts_c0RtFfi_scc` across all `C0Extern` ABI modes (`passRt := true/false`,
   `c0Void := true`, user zero-exit C0 leaf) (`<= std3` axioms, `0 sorry`, `0 warnings`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LcnfC0ExternF3Arm64Test

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
open LeanQbeTest.T.Common.AxiomAudit
open LeanQbeTest.T.LcnfC0ExternF3Common

/-! ## 1. Architecture Isolation & Kernel Certificate Assembly -/

#eval show Lean.CoreM Unit from do
  checkNoForbiddenMods "LcnfC0ExternF3Arm64Test" (← Lean.getEnv).allImportedModuleNames
    isForbiddenX64Mod

linked_seg_cert! f3KernelArm64Cert armTarget armLayout armLegalTarget armLabelClean
  f3KernelMod (hints := live) (maxBound := 2048) (chunkSize := 1) (compileExt := true)

linked_seg_cert! f3MixProgArm64Cert armTarget armLayout armLegalTarget armLabelClean
  (lcnfProgMod f3MixTfs) (hints := live)
  (ext := f3KernelArm64Cert.exportedExt ++ rtC0WithFfiArm64AllExt)
  (exits := rtExitSyms) (nX := 64) (maxBound := 2048) (chunkSize := 1) (pruneExt := true)

linked_seg_cert! f3RealProgArm64Cert armTarget armLayout armLegalTarget armLabelClean
  (lcnfProgMod f3RealTfs) (hints := live)
  (ext := f3KernelArm64Cert.exportedExt ++ rtC0WithFfiArm64AllExt)
  (exits := rtExitSyms) (nX := 64) (maxBound := 2048) (chunkSize := 1) (pruneExt := true)

/-- Full `97`-function AAPCS64 Arm64 linked `F3` certificate for `f3MixLcMod`
(`f3KernelMod` lifted FIRST via `weakenNoExit` ++ `rtC0WithFfiArm64Cert` ++ `f3MixProgArm64Cert`),
with zero recompilation of `rtC0CoreMod` or `ffiMod`. -/
noncomputable def f3MixLinkedArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      (linkLcnfWithC0RtFfi f3KernelMod.fns f3MixTfs false) [] rtExitSyms 64 2048 :=
  linkC0RtWithFfiCert f3KernelArm64Cert (by t_kernel_rfl) (by t_kernel_rfl)
    rtC0WithFfiArm64Cert f3MixProgArm64Cert (by t_kernel_rfl)

/-- Full `97`-function AAPCS64 Arm64 linked `F3` certificate for real Lean-extracted `f3RealCaller`
(`@& ByteArray` -> `f3AddK (f3BaLen ba)`). -/
noncomputable def f3RealLinkedArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      (linkLcnfWithC0RtFfi f3KernelMod.fns f3RealTfs false) [] rtExitSyms 64 2048 :=
  linkC0RtWithFfiCert f3KernelArm64Cert (by t_kernel_rfl) (by t_kernel_rfl)
    rtC0WithFfiArm64Cert f3RealProgArm64Cert (by t_kernel_rfl)

/-- `LinkedCertScc` counterpart of `f3MixLinkedArm64Cert` (`LinkedCertScc.ofLinkedCert` over the
closed `97`-function `F3` linked certificate). -/
noncomputable def f3MixLinkedArm64SccCert :
    LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      (linkLcnfWithC0RtFfi f3KernelMod.fns f3MixTfs false) [] rtExitSyms 64 2048 [] :=
  LinkedCertScc.ofLinkedCert f3MixLinkedArm64Cert rfl (by t_kernel_rfl)

theorem f3MixLinkedArm64Cert_bounds_len : f3MixLinkedArm64Cert.bounds.length = 97 := by
  rw [f3MixLinkedArm64Cert.bounds_length, f3MixLinkedArm64Cert.fns_eq]
  decide

theorem f3RealLinkedArm64Cert_bounds_len : f3RealLinkedArm64Cert.bounds.length = 97 := by
  rw [f3RealLinkedArm64Cert.bounds_length, f3RealLinkedArm64Cert.fns_eq]
  decide

theorem f3MixLinkedArm64Cert_defined_panic :
    armTarget.Defined f3MixLinkedArm64Cert.host "lcnf_panic" :=
  f3MixLinkedArm64Cert.defined_exit_host (by simp [rtExitSyms])

theorem f3MixLinkedArm64SccCert_defined_panic :
    armTarget.Defined f3MixLinkedArm64SccCert.host "lcnf_panic" :=
  f3MixLinkedArm64SccCert.defined_exit_host (by simp [rtExitSyms])

/-! ## 2. Whole-Module `ModuleOk` & Arbitrary-Host `armTarget.FnSpec` Proofs -/

private theorem f3MixLinked_arm64_legalSig :
    LegalSigAll armLegalTarget (linkLcnfWithC0RtFfi f3KernelMod.fns f3MixTfs false).fns :=
  legalSigAll_of_check (by t_kernel_rfl)

private theorem f3MixCaller_lowerDecl_arm64 :
    lowerDeclWithExts f3Exts (firstOrderLEnvExts f3MixLcMod f3Exts false) f3MixCallerDecl =
      .ok f3MixTfs.tf_0 := by
  have hds := lowerModuleWithExts_firstOrder_decls f3MixLcMod_fo f3MixLcMod_lower
  change (Except.bind
      (lowerDeclWithExts f3Exts (firstOrderLEnvExts f3MixLcMod f3Exts false) f3MixCallerDecl)
      fun x => pure [x]) = .ok f3MixTfs at hds
  cases h : lowerDeclWithExts f3Exts (firstOrderLEnvExts f3MixLcMod f3Exts false)
      f3MixCallerDecl with
  | error e => rw [h] at hds; cases hds
  | ok tf0 =>
    rw [h] at hds
    injection hds with hlist
    exact congrArg Except.ok (List.cons.inj hlist).1

theorem f3MixCaller_tf0_name_arm64 :
    f3MixTfs.tf_0.toFn.name = mangleLc "LeanQbeTest.T.LcnfC0ExternF3Common.f3MixCaller" :=
  (lowerDeclWithExts_sig f3MixCaller_lowerDecl_arm64).1

theorem f3MixLinkedArm64_moduleOk :
    ModuleOk
      (linkC0RtWithFfiEnv (f3KernelMod.fns.map Fn.name) f3KernelEnv
        (liftEnvWithExts f3Exts (firstOrderLEnvExts f3MixLcMod f3Exts false).bigNatLits
          f3MixLcMod f3Delta))
      (linkLcnfWithC0RtFfi f3KernelMod.fns f3MixTfs false) :=
  lowerModuleWithExts_c0RtFfi_moduleOk f3KernelMod_moduleOk rfl f3MixLcMod_fo
    f3MixLcMod_lower f3MixLcMod_acyc f3Delta_mix_retTyped f3Delta_extsOk
    (f3Delta_extsEnv_le _) f3MixLcMod_hModuleOk f3MixLcMod_noLoop

/-- Closed arbitrary-host AAPCS64 Arm64 `F3` theorem (`lean_fn_compiled_exts_c0RtFfi`) across
all four `C0Extern` ABI modes on `f3MixLinkedArm64Cert`. -/
theorem f3MixLinkedArm64_fnSpec_any
    (h : armTarget.mach.Host) (k₀ : Nat)
    (hc : f3MixLinkedArm64Cert.code.IsInfixAt (armTarget.mach.prog h) k₀)
    (hu : armTarget.LabelsUnique h)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined h g) :
    armTarget.Defined h f3MixTfs.tf_0.toFn.name ∧
      armTarget.FnSpec h f3MixTfs.tf_0.toFn.name f3MixCallerTopSpec
        (f3MixLinkedArm64Cert.bound f3MixTfs.tf_0.toFn.name) 64 :=
  lean_fn_compiled_exts_c0RtFfi
    f3KernelMod_moduleOk rfl f3MixLcMod_fo f3MixLcMod_lower f3MixLcMod_acyc
    f3MixLcMod_noLoop f3Delta_mix_retTyped f3Delta_extsOk (f3Delta_extsEnv_le _)
    f3MixLcMod_hModuleOk f3MixLinkedArm64Cert h k₀ hc hu hexits f3MixLinked_arm64_legalSig
    (d := f3MixCallerDecl) List.mem_cons_self (tf := f3MixTfs.tf_0) List.mem_cons_self
    f3MixCaller_lowerDecl_arm64
    (spec := f3MixCallerTopSpec)
    (fun _ _ _ _ _ hs => hs)
    (ha := rfl) (hr := rfl)
    (fun args mem Q X hs => by
      rcases args with ⟨rt, ba, ⟨⟩⟩
      exact f3MixCallerTopSpec_le hs)

/-- `LinkedCertScc` counterpart of `f3MixLinkedArm64_fnSpec_any` via
`lean_fn_compiled_exts_c0RtFfi_scc`. -/
theorem f3MixLinkedArm64_scc_fnSpec_any
    (hcalls :
      checkChunksCalls rtExitSyms [] (f3MixLinkedArm64Cert.chunks.map Chunk.acyc) = true)
    (h : armTarget.mach.Host) (k₀ : Nat)
    (hc : (LinkedCertScc.ofLinkedCert f3MixLinkedArm64Cert rfl hcalls).code.IsInfixAt
      (armTarget.mach.prog h) k₀)
    (hu : armTarget.LabelsUnique h)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined h g) :
    armTarget.Defined h f3MixTfs.tf_0.toFn.name ∧
      armTarget.FnSpec h f3MixTfs.tf_0.toFn.name f3MixCallerTopSpec
        (f3MixLinkedArm64Cert.bound f3MixTfs.tf_0.toFn.name) 64 :=
  lean_fn_compiled_exts_c0RtFfi_scc
    f3KernelMod_moduleOk rfl f3MixLcMod_fo f3MixLcMod_lower f3MixLcMod_acyc
    f3MixLcMod_noLoop f3Delta_mix_retTyped f3Delta_extsOk (f3Delta_extsEnv_le _)
    f3MixLcMod_hModuleOk f3MixLinkedArm64Cert hcalls h k₀ hc hu hexits
    f3MixLinked_arm64_legalSig (d := f3MixCallerDecl) List.mem_cons_self
    (tf := f3MixTfs.tf_0) List.mem_cons_self f3MixCaller_lowerDecl_arm64
    (spec := f3MixCallerTopSpec)
    (fun _ _ _ _ _ hs => hs)
    (ha := rfl) (hr := rfl)
    (fun args mem Q X hs => by
      rcases args with ⟨rt, ba, ⟨⟩⟩
      exact f3MixCallerTopSpec_le hs)

/-- Closed concrete AAPCS64 Arm64 `Defined` + `FnSpec` on `f3MixLinkedArm64Cert.host`. -/
theorem f3MixLinkedArm64_host_fnSpec :
    armTarget.Defined f3MixLinkedArm64Cert.host f3MixTfs.tf_0.toFn.name ∧
      armTarget.FnSpec f3MixLinkedArm64Cert.host f3MixTfs.tf_0.toFn.name f3MixCallerTopSpec
        (f3MixLinkedArm64Cert.bound f3MixTfs.tf_0.toFn.name) 64 :=
  f3MixLinkedArm64_fnSpec_any f3MixLinkedArm64Cert.host 0
    f3MixLinkedArm64Cert.code_infix_host
    f3MixLinkedArm64Cert.labelsUnique
    (fun _ hg => f3MixLinkedArm64Cert.defined_exit_host hg)

/-! ## 3. Standard-Axiom Purity Check (`<= std3`) -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  Lean.Elab.Command.liftTermElabM <| checkAllowedAxioms
    [ ``LeanQbeTest.T.LcnfC0ExternF3Arm64Test.f3MixLinkedArm64Cert
    , ``LeanQbeTest.T.LcnfC0ExternF3Arm64Test.f3RealLinkedArm64Cert
    , ``LeanQbeTest.T.LcnfC0ExternF3Arm64Test.f3MixLinkedArm64SccCert
    , ``LeanQbeTest.T.LcnfC0ExternF3Arm64Test.f3MixLinkedArm64_moduleOk
    , ``LeanQbeTest.T.LcnfC0ExternF3Arm64Test.f3MixLinkedArm64_fnSpec_any
    , ``LeanQbeTest.T.LcnfC0ExternF3Arm64Test.f3MixLinkedArm64_scc_fnSpec_any
    , ``LeanQbeTest.T.LcnfC0ExternF3Arm64Test.f3MixLinkedArm64_host_fnSpec ]

end LeanQbeTest.T.LcnfC0ExternF3Arm64Test

end
