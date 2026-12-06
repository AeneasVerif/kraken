module

public import LeanQbe.T.Arm64.LcnfC0FullCertArm64S1
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64S2
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64S3
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64S4
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64S5
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64S6
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64S7
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64FnBnNatPow
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64FnNatArith
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64FnNatBits
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64FnIntConv
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64FnIntAddSubCmp
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64FnIntMulDiv
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64FnNatToStr
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64Bounds
public import LeanQbe.T.LeanLCNF.LcnfC0FullFlat
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.AbiLemmas
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module AAPCS64 Arm64 `LinkedCert` & `FnSpec` Bridge for `rtC0CoreMod` (80 Functions)

Combines the staged `seg_cert!` / `fn_cert!` shards (`LcnfC0FullCertArm64S1`..`S7` and
`LcnfC0FullCertArm64Fn*`) via `LinkedCert.ofSegs` into `rtC0CoreArm64Cert` over the complete
80-function pure-C0 LCNF runtime (`rtC0CoreMod`, `0` externs, `exits = ["lcnf_panic"]`, `nX = 64`),
and bridges `rtC0CoreMod_moduleOk` (`rtC0CoreEnv`) to whole-module `armTarget.Defined` +
`armTarget.FnSpec` and concrete machine-level runtime `FnSpec` theorems.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

/-! ## 1. `LinkedCert.ofSegs` Assembly (`rtC0CoreArm64Cert`) -/

/-- Ordered list of all staged `SegChunks` covering the `80` functions of `rtC0CoreMod`. -/
@[expose] noncomputable def rtC0CoreArm64AllSegs :
    List (SegChunks armTarget armLegalTarget rtExitSyms 64 2048) :=
  [ rtC0Arm64SegS1, rtC0Arm64SegS2
  , rtC0Arm64FnBnNatPow, rtC0Arm64SegS3.part0, rtC0Arm64FnNatArith, rtC0Arm64FnNatBits
  , rtC0Arm64SegS3.part1
  , rtC0Arm64FnIntConv, rtC0Arm64FnIntAddSubCmp, rtC0Arm64FnIntMulDiv, rtC0Arm64SegS4.part0
  , rtC0Arm64SegS5, rtC0Arm64SegS6
  , rtC0Arm64SegS7.part0, rtC0Arm64FnNatToStr ]

theorem rtC0CoreArm64_allSegs_fns_eq :
    rtC0CoreMod.fns = SegChunks.allFns rtC0CoreArm64AllSegs := by
  rw [← rtC0CoreFlatMod_fns_eq]
  t_kernel_rfl

theorem rtC0CoreArm64_link :
    checkLinkList armLayout [] (SegChunks.allChunks rtC0CoreArm64AllSegs) = true := by
  t_kernel_rfl

/-- Complete kernel-checked AAPCS64 Arm64 compilation certificate for all `80` functions of
`rtC0CoreMod` (`0` externs, `exits = ["lcnf_panic"]`, `nX = 64`). -/
@[expose] noncomputable def rtC0CoreArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      rtC0CoreMod [] rtExitSyms 64 2048 :=
  LinkedCert.ofSegs rtC0CoreArm64AllSegs rtC0CoreArm64_allSegs_fns_eq rtC0CoreArm64_link

/-! ## 2. Legalization, Stack-Bound, and Metadata Checks -/

private theorem rtC0CoreMod_arm64_legalSig_check :
    checkLegalSigAll armLegalTarget rtC0CoreMod.fns = true := by
  t_kernel_rfl

/-- Every function signature in `rtC0CoreMod.fns` (`80` fns) is fixed by
`armLegalTarget.legalSig`. -/
theorem rtC0CoreMod_arm64_legalSig : LegalSigAll armLegalTarget rtC0CoreMod.fns :=
  legalSigAll_of_check rtC0CoreMod_arm64_legalSig_check

/-- Kernel check that `rtC0CoreArm64Cert.bounds` covers all `80` runtime functions. -/
theorem rtC0CoreArm64Cert_bounds_len : rtC0CoreArm64Cert.bounds.length = 80 :=
  rtC0CoreArm64Cert.bounds_length.trans rtC0CoreFns_length

/-- Kernel check that every runtime stack bound in `rtC0CoreArm64Cert` is at most `272` bytes. -/
theorem rtC0CoreArm64Cert_bounds_le :
    rtC0CoreArm64Cert.bounds.all (fun p => Nat.ble p.2 272) = true := by
  t_kernel_rfl

/-! ## 3. Whole-Module `armTarget.Defined` & `armTarget.FnSpec` Bridge -/

private theorem rtC0CoreMod_arm64_hwp :
    ∀ fn ∈ rtC0CoreMod.fns, ∀ xs m Q X,
      rtC0CoreEnv fn.name fn.as fn.rs xs m Q X → Func.wp rtC0CoreEnv fn.body xs m Q X := by
  intro fn hfn xs m Q X hc
  obtain ⟨pre, post, hsp⟩ := List.mem_iff_append.mp hfn
  exact (rtC0CoreMod_moduleOk.fnsOk pre fn post hsp).2.2 xs m Q X hc

/-- Whole-module legalized `armTarget.Defined` + `armTarget.FnSpec` across all `80` runtime
functions on `rtC0CoreArm64Cert.host` (`nX = 64`), derived from `rtC0CoreMod_moduleOk`. -/
theorem rtC0CoreArm64_all_fnSpec {fn : Fn} (hfn : fn ∈ rtC0CoreMod.fns) :
    armTarget.Defined rtC0CoreArm64Cert.host fn.name ∧
    armTarget.FnSpec rtC0CoreArm64Cert.host fn.name
      (legalEnv armLegalTarget (Env.ofModule rtC0CoreMod rtC0CoreEnv)
        fn.name (armLegalTarget.legalSig fn.as) (armLegalTarget.legalSig fn.rs))
      (rtC0CoreArm64Cert.bound fn.name) 64 :=
  rtC0CoreArm64Cert.fnSpec_host rtC0CoreEnv rtC0CoreMod_checkAcyclic rtC0CoreMod_fns_wf
    rtC0CoreMod_arm64_hwp hfn

/-- Whole-module source-signature `armTarget.Defined` + `armTarget.FnSpec` across all `80`
runtime functions on `rtC0CoreArm64Cert.host` (`nX = 64`), bridging `rtC0CoreMod_moduleOk` and
`rtC0CoreMod_arm64_legalSig`. -/
theorem rtC0CoreArm64_all_fnSpec_src {fn : Fn} (hfn : fn ∈ rtC0CoreMod.fns) :
    armTarget.Defined rtC0CoreArm64Cert.host fn.name ∧
    armTarget.FnSpec rtC0CoreArm64Cert.host fn.name
      (fun args m Q X => rtC0CoreEnv fn.name fn.as fn.rs args m Q
        (fun g cs xs m' =>
          X g (armLegalTarget.legalSig cs) (encodeTup armLegalTarget cs xs) m'))
      (rtC0CoreArm64Cert.bound fn.name) 64 := by
  obtain ⟨hdef, hsp⟩ := rtC0CoreArm64_all_fnSpec hfn
  obtain ⟨has, hrs⟩ := rtC0CoreMod_arm64_legalSig fn hfn
  have hmem : (fn.name, fn.as, fn.rs) ∈ rtC0CoreMod.sigs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  exact ⟨hdef, fnSpec_of_legalEnv_legalSig_eq has hrs hmem hsp⟩

/-- Index-accessed whole-module source-signature `Defined` + `FnSpec` for all `i < 80`. -/
theorem rtC0CoreArm64_fnSpec_src_at_idx {i : Nat} (hi : i < rtC0CoreMod.fns.length) :
    armTarget.Defined rtC0CoreArm64Cert.host (rtC0CoreMod.fns[i]).name ∧
    armTarget.FnSpec rtC0CoreArm64Cert.host (rtC0CoreMod.fns[i]).name
      (fun args m Q X =>
        rtC0CoreEnv (rtC0CoreMod.fns[i]).name (rtC0CoreMod.fns[i]).as (rtC0CoreMod.fns[i]).rs
          args m Q
          (fun g cs xs m' =>
            X g (armLegalTarget.legalSig cs) (encodeTup armLegalTarget cs xs) m'))
      (rtC0CoreArm64Cert.bound (rtC0CoreMod.fns[i]).name) 64 :=
  rtC0CoreArm64_all_fnSpec_src (List.getElem_mem hi)

/-! ## 4. Concrete Machine-Level Runtime `FnSpec` Theorems -/

private theorem arm64_legal_i64_i64 :
    armLegalTarget.legalSig [i64, i64] = [i64, i64] := by
  decide

/-- Unwrapped machine-level `FnSpec` for `lcnf_alloc` (`[i64, i64] → [i64]`) against
`lcnfAllocRemSpec`. -/
theorem rtC0CoreArm64_alloc_fnSpec :
    armTarget.Defined rtC0CoreArm64Cert.host "lcnf_alloc" ∧
    armTarget.FnSpec rtC0CoreArm64Cert.host "lcnf_alloc" lcnfAllocRemSpec
      (rtC0CoreArm64Cert.bound "lcnf_alloc") 64 :=
  let h := rtC0CoreArm64_fnSpec_src_at_idx (i := 0) (by decide)
  ⟨h.1, Target.FnSpec.of_spec armTarget h.2 fun _ _ _ _ hs => rtC0CoreEnv_lcnf_alloc hs⟩

/-- Combined machine-level `FnSpec` bundle for `lcnf_dec_ref_cold`, `lcnf_clo_under`, and
`lcnf_ba_empty` on `rtC0CoreArm64Cert.host`. -/
theorem rtC0CoreArm64_extra_fnSpecs :
    (armTarget.Defined rtC0CoreArm64Cert.host "lcnf_dec_ref_cold" ∧
      armTarget.FnSpec rtC0CoreArm64Cert.host "lcnf_dec_ref_cold" lcnfDecRefColdSpec
        (rtC0CoreArm64Cert.bound "lcnf_dec_ref_cold") 64) ∧
    (armTarget.Defined rtC0CoreArm64Cert.host "lcnf_clo_under" ∧
      armTarget.FnSpec rtC0CoreArm64Cert.host "lcnf_clo_under" lcnfCloUnderSpec
        (rtC0CoreArm64Cert.bound "lcnf_clo_under") 64) ∧
    (armTarget.Defined rtC0CoreArm64Cert.host "lcnf_ba_empty" ∧
      armTarget.FnSpec rtC0CoreArm64Cert.host "lcnf_ba_empty"
        (fun args m Q X => rtC0CoreEnv "lcnf_ba_empty" [i64] [i64] args m Q
          (fun g cs xs m' =>
            X g (armLegalTarget.legalSig cs) (encodeTup armLegalTarget cs xs) m'))
        (rtC0CoreArm64Cert.bound "lcnf_ba_empty") 64) := by
  have hdec := rtC0CoreArm64_fnSpec_src_at_idx (i := 2) (by decide)
  have hclo := rtC0CoreArm64_fnSpec_src_at_idx (i := 4) (by decide)
  have hba := rtC0CoreArm64_fnSpec_src_at_idx (i := 46) (by decide)
  refine ⟨⟨hdec.1, Target.FnSpec.of_spec armTarget hdec.2
      fun _ _ _ _ h => rtC0CoreEnv_lcnf_dec_ref_cold h⟩,
    ⟨hclo.1, Target.FnSpec.of_spec armTarget hclo.2
      fun _ _ _ _ h => rtC0CoreEnv_lcnf_clo_under h⟩,
    hba⟩

/-- Unwrapped machine-level `FnSpec` for `lcnf_nat_slow` (`[i64, i64, i64, i64] → [i64]`)
against `lcnfNatSlowSpec`. -/
theorem rtC0CoreArm64_nat_slow_fnSpec :
    armTarget.Defined rtC0CoreArm64Cert.host "lcnf_nat_slow" ∧
    armTarget.FnSpec rtC0CoreArm64Cert.host "lcnf_nat_slow" lcnfNatSlowSpec
      (rtC0CoreArm64Cert.bound "lcnf_nat_slow") 64 :=
  let h := rtC0CoreArm64_fnSpec_src_at_idx (i := 34) (by decide)
  ⟨h.1, Target.FnSpec.of_spec armTarget h.2 fun _ _ _ _ hs =>
     Runtime.Spec.BigNum.has_lcnf_nat_slow rtC0CoreEnv_sat_bignum _ _ _ _ hs⟩

/-- Unwrapped machine-level `FnSpec` for `lcnf_nat_to_str` (`[i64, i64] → [i64]`) against
`lcnfNatToStrSpec` (translating `lcnf_panic` exit continuations via `legal_xpost_of_legalSig_eq`).
-/
theorem rtC0CoreArm64_nat_to_str_fnSpec :
    armTarget.Defined rtC0CoreArm64Cert.host "lcnf_nat_to_str" ∧
    armTarget.FnSpec rtC0CoreArm64Cert.host "lcnf_nat_to_str" lcnfNatToStrSpec
      (rtC0CoreArm64Cert.bound "lcnf_nat_to_str") 64 := by
  have hsrc := rtC0CoreArm64_fnSpec_src_at_idx (i := 79) (by decide)
  refine ⟨hsrc.1, Target.FnSpec.of_spec armTarget hsrc.2 ?_⟩
  rintro ⟨rt, n, ⟨⟩⟩ m Q X ⟨st, val, objs, R, hIn, hwf, hm, hrest⟩
  refine Runtime.Spec.Strings.has_lcnf_nat_to_str rtC0CoreEnv_sat_strings _ _ _ _ ?_
  refine ⟨st, val, objs, R, hIn, hwf, hm, ?_⟩
  by_cases hsc : (n &&& 1#64) ≠ 0#64
  · simp only [eq_true hsc, ↓reduceIte] at hrest ⊢
    exact hrest
  · simp only [eq_false hsc, ↓reduceIte] at hrest ⊢
    rcases hrest with ⟨nObj, hmem, haddr, hcanon, hrc, hcn⟩
    refine ⟨nObj, hmem, haddr, hcanon, hrc, ?_⟩
    by_cases hzero : trimZeroLimbsLen nObj.limbs nObj.arrSize = 0
    · simp only [eq_true hzero, ↓reduceIte] at hcn ⊢
      exact hcn
    · simp only [eq_false hzero, ↓reduceIte] at hcn ⊢
      by_cases hoob : mpzMaxLimbsNat < trimZeroLimbsLen nObj.limbs nObj.arrSize
      · simp only [eq_true hoob, ↓reduceIte] at hcn ⊢
        exact legal_xpost_of_legalSig_eq arm64_legal_i64_i64 hcn
      · simp only [eq_false hoob, ↓reduceIte] at hcn ⊢
        exact hcn

end LeanQbe.T.Arm64
