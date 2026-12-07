/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64CheckProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntOpsProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntMulProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntPowProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntEvalStepProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntEvalRpnProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntEvalDiffProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCheckProofs
public import LeanQbe.T.FastInterp.DetBridgeLemmas
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas

/-!
# `GrindCheckers.CommRing.Proc`: Verified `NativeProc`, `FastInterp` (`Verified6`), & Soundness

Links Profile B (`crpInt_moduleOk`), packages Profile A (`crpBv64Unit`, `crpBv64Proc`,
`crpBv64_verified6`) and Profile B (`crpIntUnit`, `crpIntProc`, `crpInt_verified6`) over
`canon3BufAbi`, and proves end-to-end kernel-fast `denote*K` soundness theorems (`<= std3`,
`0` sorry) for Mode 0 (`RING_EQ`), Mode 1 (`IDEAL_EQ`), and Mode 2 (`IDEAL_UNSAT`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

/-! ## 1. Profile B Environment & `crpInt_moduleOk` -/

/-- Contract environment for all functions in `crpIntModule` (`LcnfC0BigNum` + `crpMon` +
`crpIntCore`). -/
@[expose] public def crpIntEnv : Env
  | "bn_trim", [.bits 64, .bits 64], [.bits 64] => bnTrimSpec
  | "bn_copy", [.bits 64, .bits 64, .bits 64], [] => bnCopySpec
  | "bn_zero", [.bits 64, .bits 64], [] => bnZeroSpec
  | "bn_cmp_fixed", [.bits 64, .bits 64, .bits 64], [.bits 64] => bnCmpFixedSpec
  | "bn_cmp", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bnCmpSpec
  | "bn_add", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bnAddSpec
  | "bn_sub", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bnSubSpec
  | "bn_mul", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bnMulSpec
  | "crp_min", [.bits 64, .bits 64], [.bits 64] => minSpec
  | "crp_mon_cmp", [.bits 64, .bits 64, .bits 64], [.bits 64] => monCmpSpec
  | "crp_mon_mul", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => monMulSpec
  | "crp_merge_pass", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] =>
    mergePassSpec
  | "crp_sort_ix", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] => sortIxSpec
  | "crp_bn_pack", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => intBnPackSpec
  | "crp_bn_unpack", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    intBnUnpackSpec
  | "crp_int_neg", [.bits 64, .bits 64, .bits 64], [.bits 64] => intNegSpec
  | "crp_int_add", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => intAddSpec
  | "crp_int_mul", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => intMulSpec
  | "crp_int_copy_terms", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] =>
    intCopyTermsSpec
  | "crp_int_scan_group", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    intScanGroupSpec
  | "crp_int_combine", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => intCombineSpec
  | "crp_int_op_neg", [.bits 64, .bits 64], [.bits 64] => intOpNegSpec
  | "crp_int_op_addsub", [.bits 64, .bits 64, .bits 64], [.bits 64] => intOpAddSubSpec
  | "crp_int_mul_row", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    intMulRowSpec15
  | "crp_int_mul_slices", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => intMulSlicesSpec
  | "crp_int_pow_step", [.bits 64, .bits 64, .bits 64], [.bits 64] => intPowStepSpec
  | "crp_int_op_pow", [.bits 64, .bits 64, .bits 64], [.bits 64] => intOpPowSpec
  | "crp_int_eval_step", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => intEvalStepSpec
  | "crp_int_eval_rpn", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    intEvalRpnSpec
  | "crp_int_load_hyps", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    intLoadHypsSpec
  | "crp_int_eval_diff", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    intEvalDiffSpec
  | "crp_int_check_cert_eq", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    intCheckCertEqSpec
  | "crp_int_check_cert_unsat", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    intCheckCertUnsatSpec
  | "crp_int_check_words", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => intCheckWordsSpec
  | "crp_int_check", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    intCheckSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem crpInt_acyclic : crpIntModule.checkAcyclic = true := by t_kernel_rfl

/-- Every function in `crpIntModule` is well-formed and satisfies its FrameCalc contract. -/
public theorem crpInt_moduleOk : ModuleOk crpIntEnv crpIntModule := by
  refine Module.moduleOk_of_checkAcyclic crpInt_acyclic (fun fn hfn => ?_) (fun fn hfn => ?_)
  · simp only [crpIntModule, crpIntFns, List.mem_append] at hfn
    rcases hfn with (hbn | hmon) | hcore
    · simp only [crpBnLimbFns, List.mem_cons, List.not_mem_nil, or_false] at hbn
      rcases hbn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact bn_trim_wf
      · exact bn_copy_wf
      · exact bn_zero_wf
      · exact bn_cmp_fixed_wf
      · exact bn_cmp_wf
      · exact bn_add_wf
      · exact bn_sub_wf
      · exact bn_mul_wf
    · simp only [crpMon_fns, List.mem_cons, List.not_mem_nil, or_false] at hmon
      rcases hmon with rfl | rfl | rfl | rfl | rfl
      · exact crp_min_wf
      · exact crp_mon_cmp_wf
      · exact crp_mon_mul_wf
      · exact crp_merge_pass_wf
      · exact crp_sort_ix_wf
    · simp only [crpIntCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hcore
      rcases hcore with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact crp_bn_pack_wf
      · exact crp_bn_unpack_wf
      · exact crp_int_neg_wf
      · exact crp_int_add_wf
      · exact crp_int_mul_wf
      · exact crp_int_copy_terms_wf
      · exact crp_int_scan_group_wf
      · exact crp_int_combine_wf
      · exact crp_int_op_neg_wf
      · exact crp_int_op_addsub_wf
      · exact crp_int_mul_row_wf
      · exact crp_int_mul_slices_wf
      · exact crp_int_pow_step_wf
      · exact crp_int_op_pow_wf
      · exact crp_int_eval_step_wf
      · exact crp_int_eval_rpn_wf
      · exact crp_int_load_hyps_wf
      · exact crp_int_eval_diff_wf
      · exact crp_int_check_cert_eq_wf
      · exact crp_int_check_cert_unsat_wf
      · exact crp_int_check_words_wf
      · exact crp_int_check_wf
  · have h : ∀ (nm : String) (as rs : List Ty) (S : Spec as rs), crpIntEnv nm as rs = S →
        crpIntEnv.Has nm S := fun _ _ _ _ heq => heq ▸ fun _ _ _ _ hx => hx
    simp only [crpIntModule, crpIntFns, List.mem_append] at hfn
    rcases hfn with (hbn | hmon) | hcore
    · simp only [crpBnLimbFns, List.mem_cons, List.not_mem_nil, or_false] at hbn
      rcases hbn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact bn_trim_wp crpIntEnv
      · exact bn_copy_wp crpIntEnv
      · exact bn_zero_wp crpIntEnv
      · exact bn_cmp_fixed_wp crpIntEnv
      · exact bn_cmp_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl)
      · exact bn_add_wp crpIntEnv (h _ _ _ _ rfl)
      · exact bn_sub_wp crpIntEnv (h _ _ _ _ rfl)
      · exact bn_mul_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl)
    · simp only [crpMon_fns, List.mem_cons, List.not_mem_nil, or_false] at hmon
      rcases hmon with rfl | rfl | rfl | rfl | rfl
      · exact crp_min_wp crpIntEnv
      · exact crp_mon_cmp_wp crpIntEnv
      · exact crp_mon_mul_wp crpIntEnv
      · exact crp_merge_pass_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl)
      · exact crp_sort_ix_wp crpIntEnv (h _ _ _ _ rfl)
    · simp only [crpIntCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hcore
      rcases hcore with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact crp_bn_pack_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl)
      · exact crp_bn_unpack_wp crpIntEnv (h _ _ _ _ rfl)
      · exact crp_int_neg_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl)
      · exact crp_int_add_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl) (h _ _ _ _ rfl)
          (h _ _ _ _ rfl) (h _ _ _ _ rfl)
      · exact crp_int_mul_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl) (h _ _ _ _ rfl)
      · exact crp_int_copy_terms_wp crpIntEnv
      · exact crp_int_scan_group_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl)
      · exact crp_int_combine_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl) (h _ _ _ _ rfl)
      · exact crp_int_op_neg_wp crpIntEnv (h _ _ _ _ rfl)
      · exact crp_int_op_addsub_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl)
      · exact crp_int_mul_row_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl)
      · exact crp_int_mul_slices_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl)
      · exact crp_int_pow_step_wp crpIntEnv (h _ _ _ _ rfl)
      · exact crp_int_op_pow_wp crpIntEnv (h _ _ _ _ rfl)
      · exact crp_int_eval_step_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl) (h _ _ _ _ rfl)
          (h _ _ _ _ rfl)
      · exact crp_int_eval_rpn_wp crpIntEnv (h _ _ _ _ rfl)
      · exact crp_int_load_hyps_wp crpIntEnv (h _ _ _ _ rfl)
      · exact crp_int_eval_diff_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl)
      · exact crp_int_check_cert_eq_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl)
      · exact crp_int_check_cert_unsat_wp crpIntEnv (h _ _ _ _ rfl)
      · exact crp_int_check_words_wp crpIntEnv (h _ _ _ _ rfl) (h _ _ _ _ rfl) (h _ _ _ _ rfl)
          (h _ _ _ _ rfl)
      · exact crp_int_check_wp crpIntEnv (h _ _ _ _ rfl)

/-! ## 2. Verified `QbeUnit`s, `InterpRealization`s, `canon3BufAbi` `NativeProc`s, & `Verified6` -/

/-- Verified QBE unit for Profile A (`BitVec 64` wrapping `u64`, zero BigNum). -/
@[expose] public def crpBv64Unit : QbeUnit := ⟨crpBv64Module, crpBv64Env, crpBv64_moduleOk⟩

/-- Verified QBE unit for Profile B (general `[CommRing α]` / `Int` + `LcnfC0BigNum`). -/
@[expose] public def crpIntUnit : QbeUnit := ⟨crpIntModule, crpIntEnv, crpInt_moduleOk⟩

/-- Certified interpreter realization of `crpBv64Unit`. -/
@[expose, interp_realization] public def crpBv64InterpReal : InterpRealization crpBv64Unit :=
  InterpRealization.ofUnit crpBv64Unit rfl

/-- Certified interpreter realization of `crpIntUnit`. -/
@[expose, interp_realization] public def crpIntInterpReal : InterpRealization crpIntUnit :=
  InterpRealization.ofUnit crpIntUnit rfl

/-- Arena domain for `canon3BufAbi cap`. -/
@[expose] public def crpDom (cap : Nat) : NativeDom :=
  nativeArenaDom (canon3BufAbi cap) maxNativeArenaBytes

/-- Profile A `NativePost`: return code `1` certifies `Bv64ProbValid` on `ins[0]`. -/
@[expose] public def crpBv64Post : NativePost := fun ins obs =>
  obs.rc = 1#64 →
    ∃ (_ : 0 < ins.size) (ps : List (BitVec 64)), bytes64 ps = ins[0] ∧ Bv64ProbValid ps

/-- Profile B `NativePost`: return code `1` certifies `IntProbValid` on `ins[0]`. -/
@[expose] public def crpIntPost : NativePost := fun ins obs =>
  obs.rc = 1#64 →
    ∃ (_ : 0 < ins.size) (ps : List (BitVec 64)), bytes64 ps = ins[0] ∧ IntProbValid ps

private theorem len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _⟩⟩ <;> simp at h ⊢

private theorem toNat_ofNat_len {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Generic `canon3BufAbi` bridge from a 6-arg `(bytes prob ⋆ bytes cert ⋆ bytes work)` WP proof
to `QbeCallSpec`. -/
private theorem canon3Buf_callSpec_of_wp {U : QbeUnit} {fnNm : Sym}
    {body : Func [i64, i64, i64, i64, i64, i64] [i64]}
    {Valid : List (BitVec 64) → Prop} (cap : Nat)
    (hmemFn : (⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], body⟩ : Fn) ∈ U.mod.fns)
    (hwp : ∀ (xs : Tup Val [i64, i64, i64, i64, i64, i64]) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      (∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
        (bytes xs.1 pb ⋆ bytes xs.2.2.1 cb ⋆ bytes xs.2.2.2.2.1 wb ⋆ R) m ∧
        xs.2.1.toNat = pb.length ∧ xs.2.2.2.1.toNat = cb.length ∧
        xs.2.2.2.2.2.1.toNat = wb.length ∧
        pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
        ∀ (r : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
          wb'.length = wb.length →
          (bytes xs.1 pb ⋆ bytes xs.2.2.1 cb ⋆ bytes xs.2.2.2.2.1 wb' ⋆ R) m' →
          (r = 1#64 → ∃ ps : List (BitVec 64), bytes64 ps = pb ∧ Valid ps) →
          Q (r, ()) m') →
      Func.wp U.env body xs m Q X) :
    QbeCallSpec U fnNm (canon3BufAbi cap) (crpDom cap)
      (fun ins obs => obs.rc = 1#64 →
        ∃ (_ : 0 < ins.size) (ps : List (BitVec 64)), bytes64 ps = ins[0] ∧ Valid ps) := by
  refine ⟨body, hmemFn, ?_, fun _ h => h, ?_⟩
  · simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, canon3BufAbi]
  intro ins hdom inBufs scrBufs hin hscr _ hnws m hm
  have hdom' : (canon3BufAbi cap).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (canon3BufAbi cap).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + cap ≤ 2 ^ 40 := by
    have hx := _root_.of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [canon3BufAbi, maxNativeArenaBytes] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, canon3BufAbi] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa [canon3BufAbi] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · simp at hscrLen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2.length = cap := by
      have := hscrEq 0 (by simp [canon3BufAbi])
      simp [canon3BufAbi] at this; rw [this, List.length_replicate]
    have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnws (p2, b2) (by simp)
    have hpair := len01_le_sum (xs := ins.toList) (by simpa using hinsLen)
    have hl0 : b0.length ≤ 2 ^ 40 := by
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hl1 : b1.length ≤ 2 ^ 40 := by
      rw [hb1]; change (ins.toList[1]'(by simp; omega)).length ≤ _; omega
    have hm' : (bytes p0 b0 ⋆ bytes p1 b1 ⋆ bytes p2 b2 ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
      simp only [bytes]; framecalc
    dsimp only [canon3BufAbi, nativeArgs, evalNativeArg, List.getD]
    refine hwp _ m _ _ ⟨b0, b1, b2, arenaMem inRest, hm',
      toNat_ofNat_len (n := b0.length) (by omega), toNat_ofNat_len (n := b1.length) (by omega),
      toNat_ofNat_len (n := b2.length) (by omega), by omega, by omega, by omega,
      fun r wb' m' hwbl hmo hr => ?_⟩
    have hwbl' : wb'.length = cap := hwbl.trans hb2
    have hm2 : (Eq (wb'.At p2) ⋆ (bytes p0 b0 ⋆ bytes p1 b1 ⋆ arenaMem inRest)) m' := by
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, bytes]
        at hmo ⊢
      framecalc using hmo
    have hro : ArenaReadsOuts m' [(p2, b2)] #[⟨0, cap⟩] #[wb'] := by
      have hld := loadBytes_sep_At (a := p2) (bs := wb') (by omega) hm2
      rw [hwbl'] at hld
      exact ArenaReadsOuts.singleton (by simpa [List.getD] using hld)
    refine ⟨#[wb'], by simpa [canon3BufAbi] using hro, fun hr1 => ?_⟩
    obtain ⟨ps, hpsB, hV⟩ := hr hr1
    exact ⟨by omega, ps, hpsB.trans hb0, hV⟩
  · simp at hscrLen1

/-- Arch-free `QbeCallSpec` for Profile A (`crp_bv64_check`) over `canon3BufAbi cap`. -/
public theorem crpBv64_callSpec (cap : Nat) :
    QbeCallSpec crpBv64Unit "crp_bv64_check" (canon3BufAbi cap) (crpDom cap) crpBv64Post := by
  refine canon3Buf_callSpec_of_wp (U := crpBv64Unit) (body := crp_bv64_check_body) cap
    (by simp [crpBv64Unit, crpBv64Module, crpBv64Fns, crpBv64Core_fns, crp_bv64_check]) ?_
  intro xs m Q X hsp
  exact crp_bv64_check_wp crpBv64Env (fun _ _ _ _ h => h) xs m Q X
    (by rcases xs with ⟨_, _, _, _, _, _, ⟨⟩⟩; exact hsp)

/-- Arch-free `QbeCallSpec` for Profile B (`crp_int_check`) over `canon3BufAbi cap`. -/
public theorem crpInt_callSpec (cap : Nat) :
    QbeCallSpec crpIntUnit "crp_int_check" (canon3BufAbi cap) (crpDom cap) crpIntPost := by
  refine canon3Buf_callSpec_of_wp (U := crpIntUnit) (body := crp_int_check_body) cap
    (by simp [crpIntUnit, crpIntModule, crpIntFns, crpIntCore_fns, crp_int_check]) ?_
  intro xs m Q X hsp
  exact crp_int_check_wp crpIntEnv (fun _ _ _ _ h => h) xs m Q X
    (by rcases xs with ⟨_, _, _, _, _, _, ⟨⟩⟩; exact hsp)

/-- Profile A (`BitVec 64`) as a verified `NativeProc` over `canon3BufAbi cap`. -/
@[expose] public def crpBv64Proc (cap : Nat) : NativeProc where
  unit := crpBv64Unit
  fn := "crp_bv64_check"
  abi := canon3BufAbi cap
  dom := crpDom cap
  post := crpBv64Post
  spec := crpBv64_callSpec cap

/-- Profile B (`[CommRing α]` / `Int`) as a verified `NativeProc` over `canon3BufAbi cap`. -/
@[expose] public def crpIntProc (cap : Nat) : NativeProc where
  unit := crpIntUnit
  fn := "crp_int_check"
  abi := canon3BufAbi cap
  dom := crpDom cap
  post := crpIntPost
  spec := crpInt_callSpec cap

private theorem fn_eq_of_mem_nodup {fns : List Fn} {f g : Fn}
    (hnodup : (fns.map Fn.name).Nodup) (hf : f ∈ fns) (hg : g ∈ fns) (hnm : f.name = g.name) :
    f = g := by
  induction fns with
  | nil => cases hf
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hf with rfl | hft
    · rcases List.mem_cons.mp hg with rfl | hgt
      · rfl
      · exact absurd (hnm ▸ List.mem_map_of_mem (f := Fn.name) hgt) hnodup.1
    · rcases List.mem_cons.mp hg with rfl | hgt
      · exact absurd (hnm.symm ▸ List.mem_map_of_mem (f := Fn.name) hft) hnodup.1
      · exact ih hnodup.2 hft hgt

private theorem crpBv64_acyclic' : crpBv64Module.checkAcyclic = true := by t_kernel_rfl

public theorem crpBv64_spec6At (cap : Nat) :
    Spec6At crpBv64Env crpBv64Module crp_bv64_check
      (fun bs1 bs2 n' => n' = cap ∧ crpDom cap #[bs1, bs2] = true)
      (fun bs1 bs2 n' rc m' =>
        ∃ out, m'.loadBytes (po bs1.length bs2.length) n' = some out ∧
          crpBv64Post #[bs1, bs2] ⟨rc, #[out]⟩) := by
  obtain ⟨body, hmem, hsp⟩ := Spec6At.ofQbeCallSpec (crpBv64_callSpec cap)
  have heq : (⟨"crp_bv64_check", [i64, i64, i64, i64, i64, i64], [i64], body⟩ : Fn) =
      crp_bv64_check :=
    fn_eq_of_mem_nodup (Module.fns_namesNodup_of_checkAcyclic crpBv64_acyclic') hmem
      (by simp [crpBv64Module, crpBv64Fns, crpBv64Core_fns]) rfl
  exact heq ▸ hsp

public theorem crpInt_spec6At (cap : Nat) :
    Spec6At crpIntEnv crpIntModule crp_int_check
      (fun bs1 bs2 n' => n' = cap ∧ crpDom cap #[bs1, bs2] = true)
      (fun bs1 bs2 n' rc m' =>
        ∃ out, m'.loadBytes (po bs1.length bs2.length) n' = some out ∧
          crpIntPost #[bs1, bs2] ⟨rc, #[out]⟩) := by
  obtain ⟨body, hmem, hsp⟩ := Spec6At.ofQbeCallSpec (crpInt_callSpec cap)
  have heq : (⟨"crp_int_check", [i64, i64, i64, i64, i64, i64], [i64], body⟩ : Fn) =
      crp_int_check :=
    fn_eq_of_mem_nodup (Module.fns_namesNodup_of_checkAcyclic crpInt_acyclic) hmem
      (by simp [crpIntModule, crpIntFns, crpIntCore_fns]) rfl
  exact heq ▸ hsp

/-- Computable runtime `Verified6` bundle for Profile A (`FastInterp` `Pack64`). -/
@[expose] public def crpBv64_verified6 (cap : Nat) {P : Prog}
    (hc : FastInterp.compile crpBv64Module = .ok P) : Verified6 :=
  Verified6.ofSpec crpBv64_moduleOk rfl
    (by simp [crpBv64Module, crpBv64Fns, crpBv64Core_fns]) (crpBv64_spec6At cap) hc

/-- Computable runtime `Verified6` bundle for Profile B (`FastInterp` `Pack64` + `LimbKernel`). -/
@[expose] public def crpInt_verified6 (cap : Nat) {P : Prog}
    (hc : FastInterp.compile crpIntModule = .ok P) : Verified6 :=
  Verified6.ofSpec crpInt_moduleOk rfl
    (by simp [crpIntModule, crpIntFns, crpIntCore_fns]) (crpInt_spec6At cap) hc

/-! ## 3. Kernel-Fast Stream Header projections & End-to-End Soundness (`<= std3`) -/

/-- Extract `mode` (`w0 >>> 32`) from a kernel stream `n` in `O(1)`. -/
public abbrev probModeK (n : Nat) : Nat :=
  Nat.shiftRight (low64 n) 32

/-- Extract `n_exprs` (`w1 & 0xFFFFFFFF`) from a kernel stream `n` in `O(1)`. -/
public abbrev probNExprsK (n : Nat) : Nat :=
  Nat.land (low64 (next64 n)) 4294967295

private theorem wordStream_hdr_eq {ps : List (BitVec 64)} (h2 : 2 ≤ ps.length) :
    (ps.getD 0 0#64 >>> 32).toNat = probModeK (wordStream ps) ∧
    (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = probNExprsK (wordStream ps) := by
  rcases ps with _ | ⟨w0, _ | ⟨w1, rest⟩⟩
  · simp at h2
  · simp at h2
  · simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      probModeK, probNExprsK, low64_wordStream_cons, next64_wordStream_cons]
    refine ⟨?_, ?_⟩
    · rw [BitVec.toNat_ushiftRight]; rfl
    · rw [BitVec.toNat_and]; rfl

private theorem wordStream_eq_sized_toNat {ps : List (BitVec 64)} {prob : SizedBytes}
    (h : bytes64 ps = prob.toList) : wordStream ps = prob.toNat := by
  rw [← littleEndian_bytes64_eq ps, h, SizedBytes.littleEndian_toList]

/-- **Profile A Mode 0 (`RING_EQ`) soundness (`<= std3`)**: if `crpBv64Proc` returns `1` on
`prob` (`probModeK prob.toNat = 0`) and opaque `cert`, then `denoteLhsK = denoteRhsK` over
`BitVec 64`. -/
public theorem crp_bv64_eq_sound {prob cert : SizedBytes} {cap : Nat} {outs : NativeOutputs}
    (hrun : (crpBv64Proc cap).post (sizedInputs #[prob, cert]) ⟨1#64, outs⟩)
    (hmode : probModeK prob.toNat = 0) (ctx : Context (BitVec 64)) :
    denoteLhsK ctx prob.toNat = denoteRhsK ctx prob.toNat := by
  obtain ⟨_, ps, hpsB, h2, hcases⟩ := hrun rfl
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil, List.getElem_toArray,
    List.getElem_cons_zero] at hpsB
  have hws := wordStream_eq_sized_toNat hpsB
  have ⟨hmEq, _⟩ := wordStream_hdr_eq h2
  rw [hws] at hmEq hcases
  rcases hcases with ⟨_, _, heq⟩ | ⟨hm1, _⟩ | ⟨hm2, _⟩
  · exact heq ctx
  · omega
  · omega

/-- **Profile A Mode 1 (`IDEAL_EQ`) soundness (`<= std3`)**: if `crpBv64Proc` returns `1` on
`prob` (`probModeK prob.toNat = 1`) and opaque `cert` (NEVER denoted by the kernel!), then the
hypotheses imply the goal equality over `BitVec 64`. -/
public theorem crp_bv64_ideal_sound {prob cert : SizedBytes} {cap : Nat} {outs : NativeOutputs}
    (hrun : (crpBv64Proc cap).post (sizedInputs #[prob, cert]) ⟨1#64, outs⟩)
    (hmode : probModeK prob.toNat = 1) (ctx : Context (BitVec 64))
    (hhyps : denoteHypsK ctx (probNExprsK prob.toNat - 2) prob.toNat) :
    denoteGoalLhsK ctx (probNExprsK prob.toNat - 2) prob.toNat =
      denoteGoalRhsK ctx (probNExprsK prob.toNat - 2) prob.toNat := by
  obtain ⟨_, ps, hpsB, h2, hcases⟩ := hrun rfl
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil, List.getElem_toArray,
    List.getElem_cons_zero] at hpsB
  have hws := wordStream_eq_sized_toNat hpsB
  have ⟨hmEq, hnEq⟩ := wordStream_hdr_eq h2
  rw [hws] at hmEq hnEq hcases
  rcases hcases with ⟨hm0, _⟩ | ⟨_, _, hideal⟩ | ⟨hm2, _⟩
  · omega
  · rw [hnEq] at hideal; exact hideal ctx hhyps
  · omega

/-- **Profile A Mode 2 (`IDEAL_UNSAT`) soundness (`<= std3`)**. -/
public theorem crp_bv64_unsat_sound {prob cert : SizedBytes} {cap : Nat} {outs : NativeOutputs}
    (hrun : (crpBv64Proc cap).post (sizedInputs #[prob, cert]) ⟨1#64, outs⟩)
    (hmode : probModeK prob.toNat = 2) (ctx : Context (BitVec 64))
    (hhyps : denoteHypsK ctx (probNExprsK prob.toNat) prob.toNat) : False := by
  obtain ⟨_, ps, hpsB, h2, hcases⟩ := hrun rfl
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil, List.getElem_toArray,
    List.getElem_cons_zero] at hpsB
  have hws := wordStream_eq_sized_toNat hpsB
  have ⟨hmEq, hnEq⟩ := wordStream_hdr_eq h2
  rw [hws] at hmEq hnEq hcases
  rcases hcases with ⟨hm0, _⟩ | ⟨hm1, _⟩ | ⟨_, hunsat⟩
  · omega
  · omega
  · rw [hnEq] at hunsat; exact hunsat ctx hhyps

/-- **Profile B Mode 0 (`RING_EQ`) polymorphic soundness (`<= std3`)**: holds for ANY
`[Lean.Grind.CommRing α]`! -/
public theorem crp_eq_sound {prob cert : SizedBytes} {cap : Nat} {outs : NativeOutputs}
    (hrun : (crpIntProc cap).post (sizedInputs #[prob, cert]) ⟨1#64, outs⟩)
    (hmode : probModeK prob.toNat = 0) {α : Type} [CommRing α] (ctx : Context α) :
    denoteLhsK ctx prob.toNat = denoteRhsK ctx prob.toNat := by
  obtain ⟨_, ps, hpsB, h2, hcases⟩ := hrun rfl
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil, List.getElem_toArray,
    List.getElem_cons_zero] at hpsB
  have hws := wordStream_eq_sized_toNat hpsB
  have ⟨hmEq, _⟩ := wordStream_hdr_eq h2
  rw [hws] at hmEq hcases
  rcases hcases with ⟨_, _, heq⟩ | ⟨hm1, _⟩ | ⟨hm2, _⟩
  · exact heq ctx
  · omega
  · omega

/-- **Profile B Mode 1 (`IDEAL_EQ`) polymorphic soundness (`<= std3`)**: holds for ANY
`[Lean.Grind.CommRing α]` with opaque `cert` (NEVER denoted by the kernel!). -/
public theorem crp_ideal_eq_sound {prob cert : SizedBytes} {cap : Nat} {outs : NativeOutputs}
    (hrun : (crpIntProc cap).post (sizedInputs #[prob, cert]) ⟨1#64, outs⟩)
    (hmode : probModeK prob.toNat = 1) {α : Type} [CommRing α] (ctx : Context α)
    (hhyps : denoteHypsK ctx (probNExprsK prob.toNat - 2) prob.toNat) :
    denoteGoalLhsK ctx (probNExprsK prob.toNat - 2) prob.toNat =
      denoteGoalRhsK ctx (probNExprsK prob.toNat - 2) prob.toNat := by
  obtain ⟨_, ps, hpsB, h2, hcases⟩ := hrun rfl
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil, List.getElem_toArray,
    List.getElem_cons_zero] at hpsB
  have hws := wordStream_eq_sized_toNat hpsB
  have ⟨hmEq, hnEq⟩ := wordStream_hdr_eq h2
  rw [hws] at hmEq hnEq hcases
  rcases hcases with ⟨hm0, _⟩ | ⟨_, _, hideal⟩ | ⟨hm2, _⟩
  · omega
  · rw [hnEq] at hideal; exact hideal ctx hhyps
  · omega

/-- **Profile B Mode 2 (`IDEAL_UNSAT`) polymorphic soundness (`<= std3`)**: holds for ANY
`[Lean.Grind.CommRing α] [IsCharP α 0]` with opaque `cert`! -/
public theorem crp_ideal_unsat_sound {prob cert : SizedBytes} {cap : Nat} {outs : NativeOutputs}
    (hrun : (crpIntProc cap).post (sizedInputs #[prob, cert]) ⟨1#64, outs⟩)
    (hmode : probModeK prob.toNat = 2) {α : Type} [CommRing α] [IsCharP α 0] (ctx : Context α)
    (hhyps : denoteHypsK ctx (probNExprsK prob.toNat) prob.toNat) : False := by
  obtain ⟨_, ps, hpsB, h2, hcases⟩ := hrun rfl
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil, List.getElem_toArray,
    List.getElem_cons_zero] at hpsB
  have hws := wordStream_eq_sized_toNat hpsB
  have ⟨hmEq, hnEq⟩ := wordStream_hdr_eq h2
  rw [hws] at hmEq hnEq hcases
  rcases hcases with ⟨hm0, _⟩ | ⟨hm1, _⟩ | ⟨_, hunsat⟩
  · omega
  · omega
  · rw [hnEq] at hunsat; exact hunsat ctx hhyps

end LeanQbe.T.Examples.GrindCheckers.CommRing
