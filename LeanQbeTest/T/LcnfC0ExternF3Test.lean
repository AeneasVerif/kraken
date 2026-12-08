module

import LeanQbe.T.Amd64.LcnfC0FfiCertX64
import LeanQbe.T.Amd64.TargLemmas
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbeTest.T.LcnfC0ExternF3Common
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.LcnfC0FfiCertX64
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.LcnfC0ExternF3Common
meta import LeanQbe.T.MainHints

/-!
# Shard `F3` SysV x86-64 E2E `C0Extern` + `weakenNoExit` Certificate Suite (`LcnfC0ExternF3Test`)

End-to-end SysV x86-64 verification for `LCNF↔C0 FFI` Shard `F3` (Arm64 companion is
`LcnfC0ExternF3Arm64Test`):
1. Architecture-isolation `#eval` audit (`0` `Arm64`/`Kraken.AArch64` imports).
2. Zero-recompilation three-tier `linkC0RtWithFfiCert` (`LinkedCert`) and
   `linkC0RtWithFfiSccCert` (`LinkedCertScc`) composition linking pure zero-exit C0 kernel
   `f3KernelMod` (`exits = []`, lifted FIRST via `.weakenNoExit rtExitSyms 64`), pre-verified
   `rtC0WithFfiX64Cert` / `rtC0WithFfiX64SccCert` (`95` fns), and compiled Lean callers
   (`f3MixTfs` + real-extracted `f3RealTfs`).
3. Whole-module `ModuleOk` via `lowerModuleWithExts_c0RtFfi_moduleOk` and closed arbitrary-host
   `x64Target.Defined` + `x64Target.FnSpec` certificates via `lean_fn_compiled_exts_c0RtFfi` and
   `lean_fn_compiled_exts_c0RtFfi_scc` across all `C0Extern` ABI modes (`passRt := true/false`,
   `c0Void := true`, user zero-exit C0 leaf) (`<= std3` axioms, `0 sorry`, `0 warnings`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LcnfC0ExternF3Test

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Amd64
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
  checkNoForbiddenMods "LcnfC0ExternF3Test" (← Lean.getEnv).allImportedModuleNames
    isForbiddenArmMod

linked_seg_cert! f3KernelX64Cert x64Target x64Layout x64LegalTarget x64LabelClean
  f3KernelMod (hints := live) (maxBound := 2048) (chunkSize := 1) (compileExt := true)

linked_seg_cert! f3MixProgX64Cert x64Target x64Layout x64LegalTarget x64LabelClean
  (lcnfProgMod f3MixTfs) (hints := live)
  (ext := f3KernelX64Cert.exportedExt ++ rtC0WithFfiX64AllExt)
  (exits := rtExitSyms) (nX := 64) (maxBound := 2048) (chunkSize := 1) (pruneExt := true)

linked_seg_cert! f3RealProgX64Cert x64Target x64Layout x64LegalTarget x64LabelClean
  (lcnfProgMod f3RealTfs) (hints := live)
  (ext := f3KernelX64Cert.exportedExt ++ rtC0WithFfiX64AllExt)
  (exits := rtExitSyms) (nX := 64) (maxBound := 2048) (chunkSize := 1) (pruneExt := true)

/-- Full `97`-function SysV x64 linked `F3` certificate for `f3MixLcMod`
(`f3KernelMod` lifted FIRST via `weakenNoExit` ++ `rtC0WithFfiX64Cert` ++ `f3MixProgX64Cert`),
with zero recompilation of `rtC0CoreMod` or `ffiMod`. -/
noncomputable def f3MixLinkedX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (linkLcnfWithC0RtFfi f3KernelMod.fns f3MixTfs false) [] rtExitSyms 64 2048 :=
  linkC0RtWithFfiCert f3KernelX64Cert (by t_kernel_rfl) (by t_kernel_rfl)
    rtC0WithFfiX64Cert f3MixProgX64Cert (by t_kernel_rfl)

/-- Full `97`-function SysV x64 linked `F3` certificate for real Lean-extracted `f3RealCaller`
(`@& ByteArray` -> `f3AddK (f3BaLen ba)`). -/
noncomputable def f3RealLinkedX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (linkLcnfWithC0RtFfi f3KernelMod.fns f3RealTfs false) [] rtExitSyms 64 2048 :=
  linkC0RtWithFfiCert f3KernelX64Cert (by t_kernel_rfl) (by t_kernel_rfl)
    rtC0WithFfiX64Cert f3RealProgX64Cert (by t_kernel_rfl)

/-- `LinkedCertScc` counterpart of `f3MixLinkedX64Cert` (`LinkedCertScc.ofLinkedCert` over
the closed `97`-function `F3` linked certificate). -/
noncomputable def f3MixLinkedX64SccCert :
    LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      (linkLcnfWithC0RtFfi f3KernelMod.fns f3MixTfs false) [] rtExitSyms 64 2048 [] :=
  LinkedCertScc.ofLinkedCert f3MixLinkedX64Cert rfl (by t_kernel_rfl)

theorem f3MixLinkedX64Cert_bounds_len : f3MixLinkedX64Cert.bounds.length = 97 := by
  rw [f3MixLinkedX64Cert.bounds_length, f3MixLinkedX64Cert.fns_eq]
  decide

theorem f3RealLinkedX64Cert_bounds_len : f3RealLinkedX64Cert.bounds.length = 97 := by
  rw [f3RealLinkedX64Cert.bounds_length, f3RealLinkedX64Cert.fns_eq]
  decide

theorem f3MixLinkedX64Cert_defined_panic :
    x64Target.Defined f3MixLinkedX64Cert.host "lcnf_panic" :=
  f3MixLinkedX64Cert.defined_exit_host (by simp [rtExitSyms])

theorem f3MixLinkedX64SccCert_defined_panic :
    x64Target.Defined f3MixLinkedX64SccCert.host "lcnf_panic" :=
  f3MixLinkedX64SccCert.defined_exit_host (by simp [rtExitSyms])

/-! ## 2. Whole-Module `ModuleOk` & Arbitrary-Host `x64Target.FnSpec` Proofs -/

private theorem f3MixLinked_x64_legalSig :
    LegalSigAll x64LegalTarget (linkLcnfWithC0RtFfi f3KernelMod.fns f3MixTfs false).fns :=
  legalSigAll_of_check (by t_kernel_rfl)

private theorem f3MixCaller_lowerDecl :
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

theorem f3MixCaller_tf0_name :
    f3MixTfs.tf_0.toFn.name = mangleLc "LeanQbeTest.T.LcnfC0ExternF3Common.f3MixCaller" :=
  (lowerDeclWithExts_sig f3MixCaller_lowerDecl).1

theorem f3MixLinkedX64_moduleOk :
    ModuleOk
      (linkC0RtWithFfiEnv (f3KernelMod.fns.map Fn.name) f3KernelEnv
        (liftEnvWithExts f3Exts (firstOrderLEnvExts f3MixLcMod f3Exts false).bigNatLits
          f3MixLcMod f3Delta))
      (linkLcnfWithC0RtFfi f3KernelMod.fns f3MixTfs false) :=
  lowerModuleWithExts_c0RtFfi_moduleOk f3KernelMod_moduleOk rfl f3MixLcMod_fo
    f3MixLcMod_lower f3MixLcMod_acyc f3Delta_mix_retTyped f3Delta_extsOk
    (f3Delta_extsEnv_le _) f3MixLcMod_hModuleOk f3MixLcMod_noLoop

/-- Closed arbitrary-host SysV x86-64 `F3` theorem (`lean_fn_compiled_exts_c0RtFfi`) across all
four `C0Extern` ABI modes on `f3MixLinkedX64Cert`. -/
theorem f3MixLinkedX64_fnSpec_any
    (h : x64Target.mach.Host) (k₀ : Nat)
    (hc : f3MixLinkedX64Cert.code.IsInfixAt (x64Target.mach.prog h) k₀)
    (hu : x64Target.LabelsUnique h)
    (hexits : ∀ g ∈ rtExitSyms, x64Target.Defined h g) :
    x64Target.Defined h f3MixTfs.tf_0.toFn.name ∧
      x64Target.FnSpec h f3MixTfs.tf_0.toFn.name f3MixCallerTopSpec
        (f3MixLinkedX64Cert.bound f3MixTfs.tf_0.toFn.name) 64 :=
  lean_fn_compiled_exts_c0RtFfi
    f3KernelMod_moduleOk rfl f3MixLcMod_fo f3MixLcMod_lower f3MixLcMod_acyc
    f3MixLcMod_noLoop f3Delta_mix_retTyped f3Delta_extsOk (f3Delta_extsEnv_le _)
    f3MixLcMod_hModuleOk f3MixLinkedX64Cert h k₀ hc hu hexits f3MixLinked_x64_legalSig
    (d := f3MixCallerDecl) List.mem_cons_self (tf := f3MixTfs.tf_0) List.mem_cons_self
    f3MixCaller_lowerDecl
    (spec := f3MixCallerTopSpec)
    (fun _ _ _ _ _ hs => hs)
    (ha := rfl) (hr := rfl)
    (fun args mem Q X hs => by
      rcases args with ⟨rt, ba, ⟨⟩⟩
      exact f3MixCallerTopSpec_le hs)

/-- `LinkedCertScc` counterpart of `f3MixLinkedX64_fnSpec_any` via
`lean_fn_compiled_exts_c0RtFfi_scc`. -/
theorem f3MixLinkedX64_scc_fnSpec_any
    (hcalls : checkChunksCalls rtExitSyms [] (f3MixLinkedX64Cert.chunks.map Chunk.acyc) = true)
    (h : x64Target.mach.Host) (k₀ : Nat)
    (hc : (LinkedCertScc.ofLinkedCert f3MixLinkedX64Cert rfl hcalls).code.IsInfixAt
      (x64Target.mach.prog h) k₀)
    (hu : x64Target.LabelsUnique h)
    (hexits : ∀ g ∈ rtExitSyms, x64Target.Defined h g) :
    x64Target.Defined h f3MixTfs.tf_0.toFn.name ∧
      x64Target.FnSpec h f3MixTfs.tf_0.toFn.name f3MixCallerTopSpec
        (f3MixLinkedX64Cert.bound f3MixTfs.tf_0.toFn.name) 64 :=
  lean_fn_compiled_exts_c0RtFfi_scc
    f3KernelMod_moduleOk rfl f3MixLcMod_fo f3MixLcMod_lower f3MixLcMod_acyc
    f3MixLcMod_noLoop f3Delta_mix_retTyped f3Delta_extsOk (f3Delta_extsEnv_le _)
    f3MixLcMod_hModuleOk f3MixLinkedX64Cert hcalls h k₀ hc hu hexits f3MixLinked_x64_legalSig
    (d := f3MixCallerDecl) List.mem_cons_self (tf := f3MixTfs.tf_0) List.mem_cons_self
    f3MixCaller_lowerDecl
    (spec := f3MixCallerTopSpec)
    (fun _ _ _ _ _ hs => hs)
    (ha := rfl) (hr := rfl)
    (fun args mem Q X hs => by
      rcases args with ⟨rt, ba, ⟨⟩⟩
      exact f3MixCallerTopSpec_le hs)

/-- Closed concrete SysV x86-64 `Defined` + `FnSpec` on `f3MixLinkedX64Cert.host`. -/
theorem f3MixLinkedX64_host_fnSpec :
    x64Target.Defined f3MixLinkedX64Cert.host f3MixTfs.tf_0.toFn.name ∧
      x64Target.FnSpec f3MixLinkedX64Cert.host f3MixTfs.tf_0.toFn.name f3MixCallerTopSpec
        (f3MixLinkedX64Cert.bound f3MixTfs.tf_0.toFn.name) 64 :=
  f3MixLinkedX64_fnSpec_any f3MixLinkedX64Cert.host 0
    f3MixLinkedX64Cert.code_infix_host
    f3MixLinkedX64Cert.labelsUnique
    (fun _ hg => f3MixLinkedX64Cert.defined_exit_host hg)

/-! ## 3. Standard-Axiom Purity Check (`<= std3`) -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  Lean.Elab.Command.liftTermElabM <| checkAllowedAxioms
    [ ``LeanQbeTest.T.LcnfC0ExternF3Test.f3MixLinkedX64Cert
    , ``LeanQbeTest.T.LcnfC0ExternF3Test.f3RealLinkedX64Cert
    , ``LeanQbeTest.T.LcnfC0ExternF3Test.f3MixLinkedX64SccCert
    , ``LeanQbeTest.T.LcnfC0ExternF3Test.f3MixLinkedX64_moduleOk
    , ``LeanQbeTest.T.LcnfC0ExternF3Test.f3MixLinkedX64_fnSpec_any
    , ``LeanQbeTest.T.LcnfC0ExternF3Test.f3MixLinkedX64_scc_fnSpec_any
    , ``LeanQbeTest.T.LcnfC0ExternF3Test.f3MixLinkedX64_host_fnSpec ]

end LeanQbeTest.T.LcnfC0ExternF3Test

end
