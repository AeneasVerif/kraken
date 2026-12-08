/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.LcnfC0FullCertX64
public import LeanQbe.T.LeanLCNF.LcnfC0LinkKit
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.LcnfC0FullCertX64Bounds
meta import LeanQbe.T.LeanLCNF.LcnfC0Ffi
meta import LeanQbe.T.MainHints

/-!
# Whole-Module SysV x64 FFI Runtime Certificate (`LcnfC0FfiCertX64`)

Compiles all `15` pure-C0 FFI adapter functions of `ffiMod` via `linked_seg_cert!` (`hints := live`)
against `rtC0CoreAllExt` (`exits := ["lcnf_panic"]`, `nX := 64`, `maxBound := 2048`), and composes
with `rtC0CoreCert` (`80` functions) via `linkRtAndFfiCert` (`LinkedCert.append`) into:
1. `rtC0WithFfiX64Cert` (`95`-function `LinkedCert`, `0` runtime recompilation),
2. `rtC0WithFfiX64SccCert` (`95`-function `LinkedCertScc` ready for recursive `L6`–`L8` apps),
3. `rtC0WithFfiX64AllExt` (`95`-entry callee stack-bound prefix table), and
4. Whole-module & arbitrary-host `x64Target.Defined` + `x64Target.FnSpec` theorems.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open LeanQbe.T LeanQbe.T.LeanLCNF

/-! ## 1. `ffiMod` Compilation & `linkRtAndFfiCert` Assembly (`rtC0WithFfiX64Cert`) -/

linked_seg_cert! ffiProgX64Cert x64Target x64Layout x64LegalTarget x64LabelClean
  ffiMod (hints := live) (ext := rtC0CoreAllExt) (exits := rtExitSyms) (nX := 64)
  (maxBound := 2048) (chunkSize := 8) (pruneExt := true) (compileExt := true)

/-- Pre-verified callee stack-bound table covering all `95` functions of `rtC0WithFfiMod` on
`x64Target` (`80` core runtime + `15` FFI adapters). -/
@[expose] def rtC0WithFfiX64AllExt : List (SigEntry × Nat) :=
  ffiProgX64Cert.exportedExt

/-- Closed `95`-function SysV x64 `LinkedCert` (`rtC0CoreMod ++ ffiMod`, `0` externs,
`exits = ["lcnf_panic"]`, `nX = 64`), reusing `rtC0CoreCert` with zero recompilation. -/
@[expose] noncomputable def rtC0WithFfiX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      rtC0WithFfiMod [] rtExitSyms 64 2048 :=
  linkRtAndFfiCert rtC0CoreCert ffiProgX64Cert (by t_kernel_rfl)

/-- Closed `95`-function SysV x64 `LinkedCertScc` for `rtC0WithFfiMod`, enabling `O(1)`
composition with recursive `.recBudgetSCC` Lean applications via `linkRtWithFfiSccCert`. -/
@[expose] noncomputable def rtC0WithFfiX64SccCert :
    LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      rtC0WithFfiMod [] rtExitSyms 64 2048 [] :=
  LinkedCertScc.ofLinkedCert rtC0WithFfiX64Cert rfl (by t_kernel_rfl)

/-! ## 2. Legalization & Bound Metadata -/

private theorem rtC0WithFfiMod_x64_legalSig_check :
    checkLegalSigAll x64LegalTarget rtC0WithFfiMod.fns = true := by
  t_kernel_rfl

/-- Every function signature in `rtC0WithFfiMod.fns` (`95` fns) is fixed by
`x64LegalTarget.legalSig`. -/
theorem rtC0WithFfiMod_x64_legalSig : LegalSigAll x64LegalTarget rtC0WithFfiMod.fns :=
  legalSigAll_of_check rtC0WithFfiMod_x64_legalSig_check

/-- Kernel check that `rtC0WithFfiX64Cert.bounds` covers all `95` functions. -/
theorem rtC0WithFfiX64Cert_bounds_len : rtC0WithFfiX64Cert.bounds.length = 95 := by
  rw [rtC0WithFfiX64Cert.bounds_length]
  decide

/-- Kernel check that every stack bound in `rtC0WithFfiX64Cert` is at most `272` bytes. -/
theorem rtC0WithFfiX64Cert_bounds_le :
    rtC0WithFfiX64Cert.bounds.all (fun p => Nat.ble p.2 272) = true := by
  t_kernel_rfl

#guard rtC0WithFfiX64AllExt.length == 95

/-! ## 3. Whole-Module & Arbitrary-Host `x64Target.Defined` + `FnSpec` Bridges -/

private theorem rtC0WithFfiMod_x64_fns_wf :
    ∀ f ∈ rtC0WithFfiMod.fns, f.Wf :=
  rtC0WithFfiMod_allFns_wf.mem

private theorem rtC0WithFfiMod_x64_hwp :
    ∀ fn ∈ rtC0WithFfiMod.fns, ∀ xs m Q X,
      rtC0WithFfiEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp rtC0WithFfiEnv fn.body xs m Q X :=
  fun _ hfn _ _ _ _ hc => rtC0WithFfiMod_fn_sound hfn hc

/-- Whole-module source-signature `x64Target.Defined` + `x64Target.FnSpec` on ANY host `[hh : Host]`
containing `rtC0WithFfiX64Cert.code` at offset `k₀` (unique labels, `lcnf_panic` defined). -/
theorem rtC0WithFfiX64_all_fnSpec_any [hh : _root_.Host] (k₀ : Nat)
    (hc : rtC0WithFfiX64Cert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, x64Target.Defined hh g)
    {fn : Fn} (hfn : fn ∈ rtC0WithFfiMod.fns) :
    x64Target.Defined hh fn.name ∧
      x64Target.FnSpec hh fn.name
        (fun args m Q X => rtC0WithFfiEnv fn.name fn.as fn.rs args m Q
          (fun g cs xs m' =>
            X g (x64LegalTarget.legalSig cs) (encodeTup x64LegalTarget cs xs) m'))
        (rtC0WithFfiX64Cert.bound fn.name) 64 := by
  obtain ⟨hdef, hsp⟩ :=
    rtC0WithFfiX64Cert.fnSpec hh rtC0WithFfiEnv k₀ hc hu rtC0WithFfiMod_checkAcyclic
      rtC0WithFfiMod_x64_fns_wf rtC0WithFfiMod_x64_hwp
      (fun _ hp => nomatch hp) ⟨(fun _ hp => nomatch hp), (fun _ hp => nomatch hp)⟩ hexits hfn
  obtain ⟨has, hrs⟩ := rtC0WithFfiMod_x64_legalSig fn hfn
  have hmem : (fn.name, fn.as, fn.rs) ∈ rtC0WithFfiMod.sigs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  exact ⟨hdef, fnSpec_of_legalEnv_legalSig_eq has hrs hmem hsp⟩

/-- Whole-module source-signature `x64Target.Defined` + `x64Target.FnSpec` across all `95`
functions on `rtC0WithFfiX64Cert.host`. -/
theorem rtC0WithFfiX64_all_fnSpec_src {fn : Fn} (hfn : fn ∈ rtC0WithFfiMod.fns) :
    x64Target.Defined rtC0WithFfiX64Cert.host fn.name ∧
      x64Target.FnSpec rtC0WithFfiX64Cert.host fn.name
        (fun args m Q X => rtC0WithFfiEnv fn.name fn.as fn.rs args m Q
          (fun g cs xs m' =>
            X g (x64LegalTarget.legalSig cs) (encodeTup x64LegalTarget cs xs) m'))
        (rtC0WithFfiX64Cert.bound fn.name) 64 :=
  rtC0WithFfiX64_all_fnSpec_any (hh := rtC0WithFfiX64Cert.host) 0
    rtC0WithFfiX64Cert.code_infix_host rtC0WithFfiX64Cert.labelsUnique
    (fun _ hg => rtC0WithFfiX64Cert.defined_exit_host hg) hfn

/-- Exit-free arbitrary-host `x64Target.Defined` + `FnSpec` for every FFI adapter `fn ∈ ffiMod.fns`
directly under `rtC0WithFfiEnv` (`noExit = true`). -/
theorem rtC0WithFfiX64_ffi_fnSpec_any [hh : _root_.Host] (k₀ : Nat)
    (hc : rtC0WithFfiX64Cert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, x64Target.Defined hh g)
    {fn : Fn} (hfn : fn ∈ ffiMod.fns) :
    x64Target.Defined hh fn.name ∧
      x64Target.FnSpec hh fn.name (rtC0WithFfiEnv fn.name fn.as fn.rs)
        (rtC0WithFfiX64Cert.bound fn.name) 64 := by
  have hfn' : fn ∈ rtC0WithFfiMod.fns := List.mem_append_right _ hfn
  obtain ⟨hdef, hsp⟩ := rtC0WithFfiX64_all_fnSpec_any k₀ hc hu hexits hfn'
  refine ⟨hdef, Target.FnSpec.of_spec x64Target hsp fun args m Q X hs => ?_⟩
  exact rtC0WithFfiEnv_noExit_ffi hfn hs

/-- Exit-free source `x64Target.Defined` + `FnSpec` for every `fn ∈ ffiMod.fns` on
`rtC0WithFfiX64Cert.host`. -/
theorem rtC0WithFfiX64_ffi_fnSpec_src {fn : Fn} (hfn : fn ∈ ffiMod.fns) :
    x64Target.Defined rtC0WithFfiX64Cert.host fn.name ∧
      x64Target.FnSpec rtC0WithFfiX64Cert.host fn.name (rtC0WithFfiEnv fn.name fn.as fn.rs)
        (rtC0WithFfiX64Cert.bound fn.name) 64 :=
  rtC0WithFfiX64_ffi_fnSpec_any (hh := rtC0WithFfiX64Cert.host) 0
    rtC0WithFfiX64Cert.code_infix_host rtC0WithFfiX64Cert.labelsUnique
    (fun _ hg => rtC0WithFfiX64Cert.defined_exit_host hg) hfn

end LeanQbe.T.Amd64
