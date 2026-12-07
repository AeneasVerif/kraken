/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.LcnfC0FullCertArm64
public import LeanQbe.T.LeanLCNF.LcnfC0LinkKit
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.LcnfC0FullCertArm64Bounds
meta import LeanQbe.T.LeanLCNF.LcnfC0Ffi
meta import LeanQbe.T.MainHints

/-!
# Whole-Module AAPCS64 Arm64 FFI Runtime Certificate (`LcnfC0FfiCertArm64`)

Compiles all `15` pure-C0 FFI adapter functions of `ffiMod` via `linked_seg_cert!` (`hints := live`)
against `rtC0CoreArm64AllExt` (`exits := ["lcnf_panic"]`, `nX := 64`, `maxBound := 2048`), and
composes with `rtC0CoreArm64Cert` (`80` functions) via `linkRtAndFfiCert` (`LinkedCert.append`)
into:
1. `rtC0WithFfiArm64Cert` (`95`-function `LinkedCert`, `0` runtime recompilation),
2. `rtC0WithFfiArm64SccCert` (`95`-function `LinkedCertScc` ready for recursive `L6`–`L8` apps),
3. `rtC0WithFfiArm64AllExt` (`95`-entry callee stack-bound prefix table), and
4. Whole-module & arbitrary-host `armTarget.Defined` + `armTarget.FnSpec` theorems.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T LeanQbe.T.LeanLCNF

/-! ## 1. `ffiMod` Compilation & `linkRtAndFfiCert` Assembly (`rtC0WithFfiArm64Cert`) -/

linked_seg_cert! ffiProgArm64Cert armTarget armLayout armLegalTarget armLabelClean
  ffiMod (hints := live) (ext := rtC0CoreArm64AllExt) (exits := rtExitSyms) (nX := 64)
  (maxBound := 2048) (chunkSize := 8) (pruneExt := true) (compileExt := true)

/-- Pre-verified callee stack-bound table covering all `95` functions of `rtC0WithFfiMod` on
`armTarget` (`80` core runtime + `15` FFI adapters). -/
@[expose] def rtC0WithFfiArm64AllExt : List (SigEntry × Nat) :=
  ffiProgArm64Cert.exportedExt

/-- Closed `95`-function AAPCS64 Arm64 `LinkedCert` (`rtC0CoreMod ++ ffiMod`, `0` externs,
`exits = ["lcnf_panic"]`, `nX = 64`), reusing `rtC0CoreArm64Cert` with zero recompilation. -/
@[expose] noncomputable def rtC0WithFfiArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      rtC0WithFfiMod [] rtExitSyms 64 2048 :=
  linkRtAndFfiCert rtC0CoreArm64Cert ffiProgArm64Cert (by t_kernel_rfl)

/-- Closed `95`-function AAPCS64 Arm64 `LinkedCertScc` for `rtC0WithFfiMod`, enabling `O(1)`
composition with recursive `.recBudgetSCC` Lean applications via `linkRtWithFfiSccCert`. -/
@[expose] noncomputable def rtC0WithFfiArm64SccCert :
    LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      rtC0WithFfiMod [] rtExitSyms 64 2048 [] :=
  LinkedCertScc.ofLinkedCert rtC0WithFfiArm64Cert rfl (by t_kernel_rfl)

/-! ## 2. Legalization & Bound Metadata -/

private theorem rtC0WithFfiMod_arm64_legalSig_check :
    checkLegalSigAll armLegalTarget rtC0WithFfiMod.fns = true := by
  t_kernel_rfl

/-- Every function signature in `rtC0WithFfiMod.fns` (`95` fns) is fixed by
`armLegalTarget.legalSig`. -/
theorem rtC0WithFfiMod_arm64_legalSig : LegalSigAll armLegalTarget rtC0WithFfiMod.fns :=
  legalSigAll_of_check rtC0WithFfiMod_arm64_legalSig_check

/-- Kernel check that `rtC0WithFfiArm64Cert.bounds` covers all `95` functions. -/
theorem rtC0WithFfiArm64Cert_bounds_len : rtC0WithFfiArm64Cert.bounds.length = 95 := by
  rw [rtC0WithFfiArm64Cert.bounds_length]
  decide

/-- Kernel check that every stack bound in `rtC0WithFfiArm64Cert` is at most `272` bytes. -/
theorem rtC0WithFfiArm64Cert_bounds_le :
    rtC0WithFfiArm64Cert.bounds.all (fun p => Nat.ble p.2 272) = true := by
  t_kernel_rfl

#guard rtC0WithFfiArm64AllExt.length == 95

/-! ## 3. Whole-Module & Arbitrary-Host `armTarget.Defined` + `FnSpec` Bridges -/

private theorem rtC0WithFfiMod_arm64_fns_wf :
    ∀ f ∈ rtC0WithFfiMod.fns, f.Wf :=
  rtC0WithFfiMod_allFns_wf.mem

private theorem rtC0WithFfiMod_arm64_hwp :
    ∀ fn ∈ rtC0WithFfiMod.fns, ∀ xs m Q X,
      rtC0WithFfiEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp rtC0WithFfiEnv fn.body xs m Q X :=
  fun _ hfn _ _ _ _ hc => rtC0WithFfiMod_fn_sound hfn hc

/-- Whole-module source-signature `armTarget.Defined` + `armTarget.FnSpec` on ANY host
`[hh : Host]` containing `rtC0WithFfiArm64Cert.code` at offset `k₀` (unique labels, `lcnf_panic`
defined). -/
theorem rtC0WithFfiArm64_all_fnSpec_any [hh : _root_.Host] (k₀ : Nat)
    (hc : rtC0WithFfiArm64Cert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g)
    {fn : Fn} (hfn : fn ∈ rtC0WithFfiMod.fns) :
    armTarget.Defined hh fn.name ∧
      armTarget.FnSpec hh fn.name
        (fun args m Q X => rtC0WithFfiEnv fn.name fn.as fn.rs args m Q
          (fun g cs xs m' =>
            X g (armLegalTarget.legalSig cs) (encodeTup armLegalTarget cs xs) m'))
        (rtC0WithFfiArm64Cert.bound fn.name) 64 := by
  obtain ⟨hdef, hsp⟩ :=
    rtC0WithFfiArm64Cert.fnSpec hh rtC0WithFfiEnv k₀ hc hu rtC0WithFfiMod_checkAcyclic
      rtC0WithFfiMod_arm64_fns_wf rtC0WithFfiMod_arm64_hwp
      (fun _ hp => nomatch hp) ⟨(fun _ hp => nomatch hp), (fun _ hp => nomatch hp)⟩ hexits hfn
  obtain ⟨has, hrs⟩ := rtC0WithFfiMod_arm64_legalSig fn hfn
  have hmem : (fn.name, fn.as, fn.rs) ∈ rtC0WithFfiMod.sigs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  exact ⟨hdef, fnSpec_of_legalEnv_legalSig_eq has hrs hmem hsp⟩

/-- Whole-module source-signature `armTarget.Defined` + `armTarget.FnSpec` across all `95`
functions on `rtC0WithFfiArm64Cert.host`. -/
theorem rtC0WithFfiArm64_all_fnSpec_src {fn : Fn} (hfn : fn ∈ rtC0WithFfiMod.fns) :
    armTarget.Defined rtC0WithFfiArm64Cert.host fn.name ∧
      armTarget.FnSpec rtC0WithFfiArm64Cert.host fn.name
        (fun args m Q X => rtC0WithFfiEnv fn.name fn.as fn.rs args m Q
          (fun g cs xs m' =>
            X g (armLegalTarget.legalSig cs) (encodeTup armLegalTarget cs xs) m'))
        (rtC0WithFfiArm64Cert.bound fn.name) 64 :=
  rtC0WithFfiArm64_all_fnSpec_any (hh := rtC0WithFfiArm64Cert.host) 0
    rtC0WithFfiArm64Cert.code_infix_host rtC0WithFfiArm64Cert.labelsUnique
    (fun _ hg => rtC0WithFfiArm64Cert.defined_exit_host hg) hfn

/-- Exit-free arbitrary-host `armTarget.Defined` + `FnSpec` for every FFI adapter `fn ∈ ffiMod.fns`
directly under `rtC0WithFfiEnv` (`noExit = true`). -/
theorem rtC0WithFfiArm64_ffi_fnSpec_any [hh : _root_.Host] (k₀ : Nat)
    (hc : rtC0WithFfiArm64Cert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g)
    {fn : Fn} (hfn : fn ∈ ffiMod.fns) :
    armTarget.Defined hh fn.name ∧
      armTarget.FnSpec hh fn.name (rtC0WithFfiEnv fn.name fn.as fn.rs)
        (rtC0WithFfiArm64Cert.bound fn.name) 64 := by
  have hfn' : fn ∈ rtC0WithFfiMod.fns := List.mem_append_right _ hfn
  obtain ⟨hdef, hsp⟩ := rtC0WithFfiArm64_all_fnSpec_any k₀ hc hu hexits hfn'
  refine ⟨hdef, Target.FnSpec.of_spec armTarget hsp fun args m Q X hs => ?_⟩
  exact rtC0WithFfiEnv_noExit_ffi hfn hs

/-- Exit-free source `armTarget.Defined` + `FnSpec` for every `fn ∈ ffiMod.fns` on
`rtC0WithFfiArm64Cert.host`. -/
theorem rtC0WithFfiArm64_ffi_fnSpec_src {fn : Fn} (hfn : fn ∈ ffiMod.fns) :
    armTarget.Defined rtC0WithFfiArm64Cert.host fn.name ∧
      armTarget.FnSpec rtC0WithFfiArm64Cert.host fn.name (rtC0WithFfiEnv fn.name fn.as fn.rs)
        (rtC0WithFfiArm64Cert.bound fn.name) 64 :=
  rtC0WithFfiArm64_ffi_fnSpec_any (hh := rtC0WithFfiArm64Cert.host) 0
    rtC0WithFfiArm64Cert.code_infix_host rtC0WithFfiArm64Cert.labelsUnique
    (fun _ hg => rtC0WithFfiArm64Cert.defined_exit_host hg) hfn

end LeanQbe.T.Arm64
