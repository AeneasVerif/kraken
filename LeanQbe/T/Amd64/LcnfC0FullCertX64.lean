/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.LcnfC0FullCertX64S1
public import LeanQbe.T.Amd64.LcnfC0FullCertX64S2
public import LeanQbe.T.Amd64.LcnfC0FullCertX64S3
public import LeanQbe.T.Amd64.LcnfC0FullCertX64S4
public import LeanQbe.T.Amd64.LcnfC0FullCertX64S5
public import LeanQbe.T.Amd64.LcnfC0FullCertX64S6
public import LeanQbe.T.Amd64.LcnfC0FullCertX64S7
public import LeanQbe.T.Amd64.LcnfC0FullCertX64FnBnNatPow
public import LeanQbe.T.Amd64.LcnfC0FullCertX64FnNatArith
public import LeanQbe.T.Amd64.LcnfC0FullCertX64FnNatBits
public import LeanQbe.T.Amd64.LcnfC0FullCertX64FnIntConv
public import LeanQbe.T.Amd64.LcnfC0FullCertX64FnIntAddSubCmp
public import LeanQbe.T.Amd64.LcnfC0FullCertX64FnIntMulDiv
public import LeanQbe.T.Amd64.LcnfC0FullCertX64FnNatToStr
public import LeanQbe.T.Amd64.LcnfC0FullCertX64Bounds
public import LeanQbe.T.LeanLCNF.LcnfC0CertCommon
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x64 `LinkedCert` & `FnSpec` Bridge for `rtC0CoreMod` (80 Functions)

Combines the staged `seg_cert!` / `fn_cert!` shards (`LcnfC0FullCertX64S1`..`S7` and
`LcnfC0FullCertX64Fn*`) via `LinkedCert.ofSegs` into `rtC0CoreCert` over the complete
80-function pure-C0 LCNF runtime (`rtC0CoreMod`, `0` externs, `exits = ["lcnf_panic"]`, `nX = 64`),
and delegates `x64Target.Defined` + `x64Target.FnSpec` bridges to `LcnfC0CertCommon`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.CertCommon
open LeanQbe.T.LeanLCNF.Runtime.Spec LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

/-! ## 1. `LinkedCert.ofSegs` Assembly (`rtC0CoreCert` & `rtC0CoreSccCertX64`) -/

/-- Ordered list of all staged `SegChunks` covering the `80` functions of `rtC0CoreMod`. -/
@[expose] noncomputable def rtC0CoreAllSegs :
    List (SegChunks x64Target x64LegalTarget rtExitSyms 64 2048) :=
  [ rtC0SegS1, rtC0SegS2
  , rtC0FnBnNatPow, rtC0SegS3.part0, rtC0FnNatArith, rtC0FnNatBits
  , rtC0SegS3.part1
  , rtC0FnIntConv, rtC0FnIntAddSubCmp, rtC0FnIntMulDiv, rtC0SegS4.part0
  , rtC0SegS5, rtC0SegS6
  , rtC0SegS7.part0, rtC0FnNatToStr ]

theorem rtC0Core_allSegs_fns_eq :
    rtC0CoreMod.fns = SegChunks.allFns rtC0CoreAllSegs := by
  rw [← rtC0CoreFlatMod_fns_eq]
  t_kernel_rfl

theorem rtC0Core_link :
    checkLinkList x64Layout [] (SegChunks.allChunks rtC0CoreAllSegs) = true := by
  t_kernel_rfl

/-- Complete kernel-checked SysV x64 compilation certificate for all `80` functions of
`rtC0CoreMod` (`0` externs, `exits = ["lcnf_panic"]`, `nX = 64`). -/
@[expose] noncomputable def rtC0CoreCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      rtC0CoreMod [] rtExitSyms 64 2048 :=
  LinkedCert.ofSegs rtC0CoreAllSegs rtC0Core_allSegs_fns_eq rtC0Core_link

/-- `LinkedCertScc` lift of the `80`-fn runtime certificate `rtC0CoreCert`. -/
@[expose] noncomputable def rtC0CoreSccCertX64 :
    LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      rtC0CoreMod [] rtExitSyms 64 2048 [] :=
  rtC0CoreScc_of rtC0CoreCert (by t_kernel_rfl)

/-! ## 2. Legalization, Stack-Bound, and Whole-Module `x64Target.FnSpec` Bridges -/

private theorem rtC0CoreMod_legalSig_check :
    checkLegalSigAll x64LegalTarget rtC0CoreMod.fns = true := by
  t_kernel_rfl

/-- Every function signature in `rtC0CoreMod.fns` (`80` fns) is fixed by
`x64LegalTarget.legalSig`. -/
theorem rtC0CoreMod_legalSig : LegalSigAll x64LegalTarget rtC0CoreMod.fns :=
  legalSigAll_of_check rtC0CoreMod_legalSig_check

/-- Kernel check that `rtC0CoreCert.bounds` covers all `80` runtime functions. -/
theorem rtC0CoreCert_bounds_len : rtC0CoreCert.bounds.length = 80 :=
  rtC0CoreCert_bounds_len_of rtC0CoreCert

/-- Kernel check that every runtime stack bound in `rtC0CoreCert` is at most `312` bytes. -/
theorem rtC0CoreCert_bounds_le :
    rtC0CoreCert.bounds.all (fun p => Nat.ble p.2 312) = true := by
  t_kernel_rfl

/-- Whole-module legalized `x64Target.Defined` + `x64Target.FnSpec` across all `80` runtime fns. -/
theorem rtC0Core_all_fnSpec {fn : Fn} (hfn : fn ∈ rtC0CoreMod.fns) :
    x64Target.Defined rtC0CoreCert.host fn.name ∧
    x64Target.FnSpec rtC0CoreCert.host fn.name
      (legalEnv x64LegalTarget (Env.ofModule rtC0CoreMod rtC0CoreEnv)
        fn.name (x64LegalTarget.legalSig fn.as) (x64LegalTarget.legalSig fn.rs))
      (rtC0CoreCert.bound fn.name) 64 :=
  rtC0Core_all_fnSpec_of rtC0CoreCert hfn

/-- Whole-module source-signature `x64Target.Defined` + `x64Target.FnSpec` across all `80` fns. -/
theorem rtC0Core_all_fnSpec_src {fn : Fn} (hfn : fn ∈ rtC0CoreMod.fns) :
    x64Target.Defined rtC0CoreCert.host fn.name ∧
    x64Target.FnSpec rtC0CoreCert.host fn.name
      (fun args m Q X => rtC0CoreEnv fn.name fn.as fn.rs args m Q
        (fun g cs xs m' =>
          X g (x64LegalTarget.legalSig cs) (encodeTup x64LegalTarget cs xs) m'))
      (rtC0CoreCert.bound fn.name) 64 :=
  rtC0Core_all_fnSpec_src_of rtC0CoreCert rtC0CoreMod_legalSig hfn

/-- Index-accessed whole-module source-signature `Defined` + `FnSpec` for all `i < 80`. -/
theorem rtC0Core_fnSpec_src_at_idx {i : Nat} (hi : i < rtC0CoreMod.fns.length) :
    x64Target.Defined rtC0CoreCert.host (rtC0CoreMod.fns[i]).name ∧
    x64Target.FnSpec rtC0CoreCert.host (rtC0CoreMod.fns[i]).name
      (fun args m Q X =>
        rtC0CoreEnv (rtC0CoreMod.fns[i]).name (rtC0CoreMod.fns[i]).as (rtC0CoreMod.fns[i]).rs
          args m Q
          (fun g cs xs m' =>
            X g (x64LegalTarget.legalSig cs) (encodeTup x64LegalTarget cs xs) m'))
      (rtC0CoreCert.bound (rtC0CoreMod.fns[i]).name) 64 :=
  rtC0Core_fnSpec_src_at_idx_of rtC0CoreCert rtC0CoreMod_legalSig hi

/-! ## 3. Concrete Machine-Level Runtime `FnSpec` Theorems -/

/-- Unwrapped machine-level `FnSpec` for `lcnf_alloc` (`[i64, i64] → [i64]`) against
`lcnfAllocRemSpec`. -/
theorem rtC0Core_alloc_fnSpec :
    x64Target.Defined rtC0CoreCert.host "lcnf_alloc" ∧
    x64Target.FnSpec rtC0CoreCert.host "lcnf_alloc" lcnfAllocRemSpec
      (rtC0CoreCert.bound "lcnf_alloc") 64 :=
  rtC0Core_alloc_fnSpec_of rtC0CoreCert rtC0CoreMod_legalSig

/-- Combined machine-level `FnSpec` bundle for `lcnf_dec_ref_cold`, `lcnf_clo_under`, and
`lcnf_ba_empty` on `rtC0CoreCert.host`. -/
theorem rtC0Core_extra_fnSpecs :
    (x64Target.Defined rtC0CoreCert.host "lcnf_dec_ref_cold" ∧
      x64Target.FnSpec rtC0CoreCert.host "lcnf_dec_ref_cold" lcnfDecRefColdSpec
        (rtC0CoreCert.bound "lcnf_dec_ref_cold") 64) ∧
    (x64Target.Defined rtC0CoreCert.host "lcnf_clo_under" ∧
      x64Target.FnSpec rtC0CoreCert.host "lcnf_clo_under" lcnfCloUnderSpec
        (rtC0CoreCert.bound "lcnf_clo_under") 64) ∧
    (x64Target.Defined rtC0CoreCert.host "lcnf_ba_empty" ∧
      x64Target.FnSpec rtC0CoreCert.host "lcnf_ba_empty"
        (fun args m Q X => rtC0CoreEnv "lcnf_ba_empty" [i64] [i64] args m Q
          (fun g cs xs m' =>
            X g (x64LegalTarget.legalSig cs) (encodeTup x64LegalTarget cs xs) m'))
        (rtC0CoreCert.bound "lcnf_ba_empty") 64) :=
  rtC0Core_extra_fnSpecs_of rtC0CoreCert rtC0CoreMod_legalSig

/-- Unwrapped machine-level `FnSpec` for `lcnf_nat_slow` (`[i64, i64, i64, i64] → [i64]`)
against `lcnfNatSlowSpec`. -/
theorem rtC0Core_nat_slow_fnSpec :
    x64Target.Defined rtC0CoreCert.host "lcnf_nat_slow" ∧
    x64Target.FnSpec rtC0CoreCert.host "lcnf_nat_slow" lcnfNatSlowSpec
      (rtC0CoreCert.bound "lcnf_nat_slow") 64 :=
  rtC0Core_nat_slow_fnSpec_of rtC0CoreCert rtC0CoreMod_legalSig

/-- Unwrapped machine-level `FnSpec` for `lcnf_nat_to_str` (`[i64, i64] → [i64]`) against
`lcnfNatToStrSpec`. -/
theorem rtC0Core_nat_to_str_fnSpec :
    x64Target.Defined rtC0CoreCert.host "lcnf_nat_to_str" ∧
    x64Target.FnSpec rtC0CoreCert.host "lcnf_nat_to_str" lcnfNatToStrSpec
      (rtC0CoreCert.bound "lcnf_nat_to_str") 64 :=
  rtC0Core_nat_to_str_fnSpec_of rtC0CoreCert rtC0CoreMod_legalSig

end LeanQbe.T.Amd64
