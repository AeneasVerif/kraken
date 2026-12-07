/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Field.Wire
public import LeanQbe.T.Examples.GrindCheckers.Field.Program
public import LeanQbe.T.Examples.GrindCheckers.Field.Spec
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64Proofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64TopProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64DriverProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.BnGcdReduceProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.BnArithProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.BnEvalTopProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.PolyQProofs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_copy
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_zero
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp_fixed
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_divmod
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc

/-!
# `GrindCheckers.Field.Proc`: Verified `QbeUnit`, `NativeProc`, `FastInterp` Bundle & Soundness

Packages the 27-function C0 rational field-equality solver (`fieldModule`) as:
* `fieldModule_ok : ModuleOk fieldEnv fieldModule` (`<= std3`),
* `fieldUnit : QbeUnit` and `fieldInterpReal : InterpRealization fieldUnit`,
* `fieldProc (workBytes : Nat := 65536) : NativeProc` for `LeanQbeNative` W^X JIT & `runExec`,
* `fieldVerified6` + `Pack64` `FastInterp` execution (`runFastInterpPackedRc`, `<= std3`),
* End-to-end kernel soundness theorems `field_rat_eq_sound`, `field_polyq_eq_sound`,
  `field_fastinterp_rpn_sound`, and `field_fastinterp_polyq_sound` over arbitrary
  `[Lean.Grind.Field α] [Lean.Grind.IsCharP α 0]`,
* Ergonomic `FRAT1` Mode-0 RPN and Mode-1 `PolyQ` binary wire encoders.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Field

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open LeanQbe.T.Examples.GrindCheckers.Field.Spec
open LeanQbe.T.Examples.GrindCheckers.Field.Proofs

/-! ## 1. `ModuleOk` & `QbeUnit` Assembly (`27` Functions, `0` Externs) -/

private theorem allFns_of_forall {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | f :: _, h => ⟨h f List.mem_cons_self, allFns_of_forall fun g hg => h g (.tail _ hg)⟩

/-- Every function in `fieldModule` (`9` BigNum + `18` Field C0 functions) is well-formed and
satisfies its contract in `fieldEnv`. -/
public theorem fieldModule_ok : ModuleOk fieldEnv fieldModule := by
  refine ModuleOk.ofCanonicalSigs fieldModule_checkAcyclic
    (allFns_of_forall fieldModule_fns_wf) fieldSpecEntries_sigs (fun Γ hSat => ?_)
  have hTrim : Γ.Has "bn_trim" bnTrimSpec :=
    hSat.has_of_noExit_false (e := ⟨"bn_trim", [i64, i64], [i64], bnTrimSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hCopy : Γ.Has "bn_copy" bnCopySpec :=
    hSat.has_of_noExit_false (e := ⟨"bn_copy", [i64, i64, i64], [], bnCopySpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hZero : Γ.Has "bn_zero" bnZeroSpec :=
    hSat.has_of_noExit_false (e := ⟨"bn_zero", [i64, i64], [], bnZeroSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hCmpFixed : Γ.Has "bn_cmp_fixed" bnCmpFixedSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"bn_cmp_fixed", [i64, i64, i64], [i64], bnCmpFixedSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hCmp : Γ.Has "bn_cmp" bnCmpSpec :=
    hSat.has_of_noExit_false (e := ⟨"bn_cmp", [i64, i64, i64, i64], [i64], bnCmpSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hAdd : Γ.Has "bn_add" bnAddSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"bn_add", [i64, i64, i64, i64, i64], [i64], bnAddSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hSub : Γ.Has "bn_sub" bnSubSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"bn_sub", [i64, i64, i64, i64, i64], [i64], bnSubSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hMul : Γ.Has "bn_mul" bnMulSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"bn_mul", [i64, i64, i64, i64, i64], [i64], bnMulSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hDivMod : Γ.Has "bn_divmod" bnDivModSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"bn_divmod", [i64, i64, i64, i64, i64, i64], [], bnDivModSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hU64Gcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec :=
    hSat.has_of_noExit_false (e := ⟨"frat_u64_gcd", [i64, i64], [i64], fratU64GcdSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hI64Add : Γ.Has "frat_i64_add" fratI64AddSpec :=
    hSat.has_of_noExit_false (e := ⟨"frat_i64_add", [i64, i64], [i64], fratI64AddSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hI64Mul : Γ.Has "frat_i64_mul" fratI64MulSpec :=
    hSat.has_of_noExit_false (e := ⟨"frat_i64_mul", [i64, i64], [i64], fratI64MulSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hI64Pow : Γ.Has "frat_i64_pow" fratI64PowSpec :=
    hSat.has_of_noExit_false (e := ⟨"frat_i64_pow", [i64, i64], [i64], fratI64PowSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hI64EvalExpr : Γ.Has "frat_i64_eval_expr" fratI64EvalExprSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"frat_i64_eval_expr", [i64, i64, i64, i64, i64], [i64], fratI64EvalExprSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hEvalI64 : Γ.Has "frat_eval_i64" fratEvalI64Spec :=
    hSat.has_of_noExit_false
      (e := ⟨"frat_eval_i64", [i64, i64, i64, i64], [i64], fratEvalI64Spec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hBnGcd : Γ.Has "frat_bn_gcd" fratBnGcdSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"frat_bn_gcd", [i64, i64, i64, i64, i64], [i64], fratBnGcdSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hBnRed : Γ.Has "frat_bn_reduce_and_store" fratBnReduceAndStoreSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"frat_bn_reduce_and_store", [i64, i64, i64, i64, i64], [i64],
        fratBnReduceAndStoreSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hBnAdd : Γ.Has "frat_bn_add" fratBnAddSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"frat_bn_add", [i64, i64, i64], [i64], fratBnAddSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hBnMul : Γ.Has "frat_bn_mul" fratBnMulSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"frat_bn_mul", [i64, i64, i64], [i64], fratBnMulSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hBnPow : Γ.Has "frat_bn_pow" fratBnPowSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"frat_bn_pow", [i64, i64, i64], [i64], fratBnPowSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hBnSwap : Γ.Has "frat_bn_swap_num_den" fratBnSwapNumDenSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"frat_bn_swap_num_den", [i64, i64], [], fratBnSwapNumDenSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hBnEvalExpr : Γ.Has "frat_bn_eval_expr" fratBnEvalExprSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"frat_bn_eval_expr", [i64, i64, i64, i64, i64], [i64], fratBnEvalExprSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hEvalBn : Γ.Has "frat_eval_bn" fratEvalBnSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"frat_eval_bn", [i64, i64, i64, i64], [i64], fratEvalBnSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hPqSwap : Γ.Has "frat_pq_swap4" fratPqSwap4Spec :=
    hSat.has_of_noExit_false
      (e := ⟨"frat_pq_swap4", [i64, i64, i64], [], fratPqSwap4Spec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hPqAddSlot : Γ.Has "frat_pq_add_slot" fratPqAddSlotSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"frat_pq_add_slot", [i64, i64], [i64], fratPqAddSlotSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hPolyQ : Γ.Has "frat_polyq_check" fratPolyQCheckSpec :=
    hSat.has_of_noExit_false
      (e := ⟨"frat_polyq_check", [i64, i64, i64, i64], [i64], fratPolyQCheckSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  dsimp only [TableImpl, fieldModule, fieldFns, fieldBnFns, fieldLocal_fns, fieldSpecEntries]
  exact
    ⟨⟨⟨rfl, rfl, rfl⟩, bn_trim_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, bn_copy_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, bn_zero_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, bn_cmp_fixed_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, bn_cmp_wp Γ hTrim hCmpFixed⟩,
     ⟨⟨rfl, rfl, rfl⟩, bn_add_wp Γ hTrim⟩,
     ⟨⟨rfl, rfl, rfl⟩, bn_sub_wp Γ hTrim⟩,
     ⟨⟨rfl, rfl, rfl⟩, bn_mul_wp Γ hZero hTrim⟩,
     ⟨⟨rfl, rfl, rfl⟩, bn_divmod_wp Γ hZero hCmpFixed⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_u64_gcd_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_i64_add_wp Γ hU64Gcd⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_i64_mul_wp Γ hU64Gcd⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_i64_pow_wp Γ hU64Gcd⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_i64_eval_expr_wp Γ hU64Gcd hI64Add hI64Mul hI64Pow⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_eval_i64_wp Γ hI64EvalExpr⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_bn_gcd_wp Γ hTrim hCopy hDivMod hU64Gcd⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_bn_reduce_and_store_wp Γ hTrim hCopy hDivMod hBnGcd⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_bn_add_wp Γ hMul hAdd hSub hCmp hBnRed⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_bn_mul_wp Γ hMul hBnRed⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_bn_pow_wp Γ hCopy hMul hBnRed⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_bn_swap_num_den_wp Γ hCopy⟩,
     ⟨⟨rfl, rfl, rfl⟩,
       frat_bn_eval_expr_wp Γ hCopy hTrim hBnRed hBnSwap hBnAdd hBnMul hBnPow⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_eval_bn_wp Γ hCopy hMul hCmp hBnEvalExpr⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_pq_swap4_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_pq_add_slot_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, frat_polyq_check_wp Γ hPqSwap hPqAddSlot⟩,
     ⟨⟨rfl, rfl, rfl⟩, field_rat_eq_bytes_wp Γ hPolyQ hEvalI64 hEvalBn⟩,
     trivial⟩

/-- Verified QBE unit for `fieldModule`. -/
@[expose] public def fieldUnit : QbeUnit :=
  ⟨fieldModule, fieldEnv, fieldModule_ok⟩

/-- Certified interpreter realization of `fieldUnit` (`0` native code required). -/
@[expose, interp_realization] public def fieldInterpReal : InterpRealization fieldUnit :=
  InterpRealization.ofUnit fieldUnit rfl

/-! ## 2. `NativeProc` ABI, Domain, Postcondition & `QbeCallSpec` -/

/-- Default scratch buffer size (`65536` bytes = `8192` `u64` words; `≥ 7335` words for BigNum
fallback and room for `2048` `PolyQ` records). -/
@[expose] public def fieldDefaultWorkBytes : Nat := 65536

/-- Zero-readback C ABI for `field_rat_eq_bytes(prob_ptr, prob_len, cert_ptr, cert_len,
work_ptr, work_len)`. -/
@[expose] public def fieldAbi (workBytes : Nat := fieldDefaultWorkBytes) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workBytes]

/-- Decidable input domain (`total arena ≤ 2^40` bytes). -/
@[expose] public def fieldDom (workBytes : Nat := fieldDefaultWorkBytes) : NativeDom :=
  nativeArenaDom (fieldAbi workBytes) maxNativeArenaBytes

/-- Soundness postcondition: returns `0` or `1`, and `1` certifies `validFratEq ins[0]`. -/
@[expose] public def fieldPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 → ∀ (h : 0 < ins.size), validFratEq (ins[0]'h))

private theorem toNat_ofNat_lt64 {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Arch-free `QbeCallSpec` for `field_rat_eq_bytes` at any scratch capacity `workBytes`. -/
public theorem field_callSpec (workBytes : Nat := fieldDefaultWorkBytes) :
    QbeCallSpec fieldUnit "field_rat_eq_bytes" (fieldAbi workBytes) (fieldDom workBytes)
      fieldPost := by
  refine ⟨field_rat_eq_bytes_body, ?_, rfl, fun _ h => h, ?_⟩
  · simp [fieldUnit, fieldModule, fieldFns, fieldBnFns, fieldLocal_fns, field_rat_eq_bytes,
      nativeSig, fieldAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (fieldAbi workBytes).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (fieldAbi workBytes).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, fieldAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa [fieldAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, scrRest⟩
  · simp at hscrLen1
  rcases scrRest with _ | ⟨_, _⟩
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
    have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnwi (p1, b1) (by simp)
    have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnws (p2, b2) (by simp)
    have hm1 : (Eq (b2.At p2) ⋆ (bytes p0 b0 ⋆ bytes p1 b1 ⋆ arenaMem inRest)) m := by
      dsimp only [arenaMem] at hm
      rw [Std.ExtHashMap.sep_emp] at hm
      simp only [bytes]
      framecalc using hm
    have hmReg : (bytes p0 b0 ⋆ bytes p1 b1 ⋆ region p2 b2.length ⋆ arenaMem inRest) m := by
      have h0 := sep_mono (@bytes_to_region p2 b2) hm1
      framecalc using h0
    have hPolyQ : fieldEnv.Has "frat_polyq_check" fratPolyQCheckSpec :=
      fieldEnv_sat.has_of_noExit_false
        (e := ⟨"frat_polyq_check", [i64, i64, i64, i64], [i64], fratPolyQCheckSpec, false⟩)
        (by simp [fieldSpecEntries]) rfl
    have hEvalI64 : fieldEnv.Has "frat_eval_i64" fratEvalI64Spec :=
      fieldEnv_sat.has_of_noExit_false
        (e := ⟨"frat_eval_i64", [i64, i64, i64, i64], [i64], fratEvalI64Spec, false⟩)
        (by simp [fieldSpecEntries]) rfl
    have hEvalBn : fieldEnv.Has "frat_eval_bn" fratEvalBnSpec :=
      fieldEnv_sat.has_of_noExit_false
        (e := ⟨"frat_eval_bn", [i64, i64, i64, i64], [i64], fratEvalBnSpec, false⟩)
        (by simp [fieldSpecEntries]) rfl
    have hw2 : (BitVec.ofNat 64 b2.length).toNat = b2.length :=
      toNat_ofNat_lt64 (by omega)
    dsimp only [fieldAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD]
    refine field_rat_eq_bytes_wp fieldEnv hPolyQ hEvalI64 hEvalBn
      (p0, BitVec.ofNat 64 b0.length, p1, BitVec.ofNat 64 b1.length,
        p2, BitVec.ofNat 64 b2.length, ())
      m _ (fun _ _ _ _ => False)
      ⟨b0, b1, arenaMem inRest,
        toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
        by omega, by omega, (by rw [hw2]; omega),
        (by rw [hw2]; exact hmReg),
        fun rc m' hrc hok _ => ⟨#[], ArenaReadsOuts.empty, hrc, fun h1 _ => by
          rw [← hb0]; exact hok h1⟩⟩
  · simp only [List.length_cons] at hscrLen1; omega

/-- Arch-free verified `NativeProc` for `field_rat_eq_bytes`. -/
@[expose] public def fieldProc (workBytes : Nat := fieldDefaultWorkBytes) : NativeProc where
  unit := fieldUnit
  fn := "field_rat_eq_bytes"
  abi := fieldAbi workBytes
  dom := fieldDom workBytes
  post := fieldPost
  spec := field_callSpec workBytes

/-! ## 3. Kernel Denotation Soundness Theorems (`field_rat_eq_sound`, `field_polyq_eq_sound`) -/

/-- **Mode-0 RPN Soundness (`field_rat_eq_sound`)**: If `field_rat_eq_bytes` returns `1` on
`(prob, cert)` with `prob.Valid` and Mode-0 magic `fratMagicRpn`, then
`denoteRpnLhsK prob.n = denoteRpnRhsK prob.n` holds in every `[Field α] [IsCharP α 0]`. -/
public theorem field_rat_eq_sound {workBytes : Nat} {prob cert : SizedBytes}
    (hval : prob.Valid) (hmag : fratMagicWord prob.n = fratMagicRpn)
    (hrun : (fieldProc workBytes).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] :
    denoteRpnLhsK (α := α) prob.n = denoteRpnRhsK (α := α) prob.n := by
  have hvalid : validFratEq prob.toList := by
    have h0 := hrun.2 rfl (by simp [sizedInputs])
    simpa [sizedInputs] using h0
  exact denoteRpn_eq_of_valid prob hval (validFratEq_rpn hvalid hmag)

/-- **Mode-1 `PolyQ` Soundness (`field_polyq_eq_sound`)**: If `field_rat_eq_bytes` returns `1` on
`(prob, cert)` with `prob.Valid` and Mode-1 magic `fratMagicPolyQ`, then
`denotePolyQLhsK ctx prob.n = denotePolyQRhsK ctx prob.len prob.n` holds in every
`[Field α] [IsCharP α 0]`. -/
public theorem field_polyq_eq_sound {workBytes : Nat} {prob cert : SizedBytes}
    (hval : prob.Valid) (hmag : fratMagicWord prob.n = fratMagicPolyQ)
    (hrun : (fieldProc workBytes).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0]
    (ctx : Lean.Grind.CommRing.Context α) :
    denotePolyQLhsK ctx prob.n = denotePolyQRhsK ctx prob.len prob.n := by
  have hvalid : validFratEq prob.toList := by
    have h0 := hrun.2 rfl (by simp [sizedInputs])
    simpa [sizedInputs] using h0
  exact denotePolyQ_eq_of_valid ctx prob hval (validFratEq_polyq hvalid hmag)

/-- `OfNat`-denominator `PolyQ` LHS denotation matching `Lean.Grind.CommRing.InvVars.denoteInvs`. -/
@[expose] public noncomputable def denotePolyQOfNatLhsK {α : Type} [Lean.Grind.Field α]
    (ctx : Lean.Grind.CommRing.Context α) (n : Nat) : α :=
  pqSumK ctx (pqLhsCountK n) (Nat.shiftRight n 256) * (OfNat.ofNat (pqLhsDenK n) : α)⁻¹

/-- `OfNat`-denominator `PolyQ` RHS denotation matching `Lean.Grind.CommRing.InvVars.denoteInvs`. -/
@[expose] public noncomputable def denotePolyQOfNatRhsK {α : Type} [Lean.Grind.Field α]
    (ctx : Lean.Grind.CommRing.Context α) (lenBytes n : Nat) : α :=
  pqSumK ctx (pqRhsCountK lenBytes n)
    (Nat.shiftRight n (Nat.add 256 (Nat.mul 128 (pqLhsCountK n)))) *
    (OfNat.ofNat (pqRhsDenK n) : α)⁻¹

/-- **Mode-1 `PolyQ` `OfNat` Soundness (`field_polyq_ofNat_sound`)**: Directly matches `grind`'s
`InvVars.denoteInvs` (`(OfNat.ofNat d : α)⁻¹`) over arbitrary `[Field α] [IsCharP α 0]`. -/
public theorem field_polyq_ofNat_sound {workBytes : Nat} {prob cert : SizedBytes}
    (hval : prob.Valid) (hmag : fratMagicWord prob.n = fratMagicPolyQ)
    (hrun : (fieldProc workBytes).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0]
    (ctx : Lean.Grind.CommRing.Context α) :
    denotePolyQOfNatLhsK ctx prob.n = denotePolyQOfNatRhsK ctx prob.len prob.n := by
  let _ : NatCast α := Lean.Grind.Semiring.natCast
  have h0 := field_polyq_eq_sound hval hmag hrun ctx
  unfold denotePolyQOfNatLhsK denotePolyQOfNatRhsK
  unfold denotePolyQLhsK denotePolyQRhsK at h0
  rw [Lean.Grind.Semiring.ofNat_eq_natCast (α := α),
    Lean.Grind.Semiring.ofNat_eq_natCast (α := α)]
  exact h0

/-! ## 4. Pure-Lean `FastInterp` (`Pack64` + `Fuse` + `LimbKernel`) Bundle (`<= std3`) -/

/-- Base-0 `Spec6At` contract for `field_rat_eq_bytes` with `Pre := True` and zero output copy. -/
public theorem fieldSpec6At :
    FastInterp.Spec6At fieldEnv fieldModule field_rat_eq_bytes
      (fun _ _ _ => True)
      (fun bs1 _ _ rc _ => (rc = 0#64 ∨ rc = 1#64) ∧ (rc = 1#64 → validFratEq bs1)) := by
  refine FastInterp.Spec6At.ofAllAddrs (AddrOk := fun _ _ _ => True) ⟨rfl, rfl⟩
    (fun _ _ _ _ => trivial) ?_
  intro bs1 bs2 n p1' p2' po' m _ _ h0 h1 h2 hm
  have hmem : field_rat_eq_bytes ∈ fieldModule.fns := by
    simp [fieldModule, fieldFns, fieldBnFns, fieldLocal_fns]
  rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
  have ⟨hwf, hcalls, _⟩ := fieldModule_ok.fnsOk pre field_rat_eq_bytes post' hsplit
  have hPolyQ : fieldEnv.Has "frat_polyq_check" fratPolyQCheckSpec :=
    fieldEnv_sat.has_of_noExit_false
      (e := ⟨"frat_polyq_check", [i64, i64, i64, i64], [i64], fratPolyQCheckSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hEvalI64 : fieldEnv.Has "frat_eval_i64" fratEvalI64Spec :=
    fieldEnv_sat.has_of_noExit_false
      (e := ⟨"frat_eval_i64", [i64, i64, i64, i64], [i64], fratEvalI64Spec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hEvalBn : fieldEnv.Has "frat_eval_bn" fratEvalBnSpec :=
    fieldEnv_sat.has_of_noExit_false
      (e := ⟨"frat_eval_bn", [i64, i64, i64, i64], [i64], fratEvalBnSpec, false⟩)
      (by simp [fieldSpecEntries]) rfl
  have hn : (BitVec.ofNat 64 n).toNat = n := toNat_ofNat_lt64 (by omega)
  have hmEmp : (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ region po' n ⋆ emp) m := by
    framecalc using hm
  have hwp0 := field_rat_eq_bytes_wp fieldEnv hPolyQ hEvalI64 hEvalBn
    (p1', BitVec.ofNat 64 bs1.length, p2', BitVec.ofNat 64 bs2.length, po', BitVec.ofNat 64 n, ())
    m (fun r _ => (r.1 = 0#64 ∨ r.1 = 1#64) ∧ (r.1 = 1#64 → validFratEq bs1))
    (fun _ _ _ _ => False)
    ⟨bs1, bs2, emp, toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
      by omega, by omega, by rw [hn]; omega, by rw [hn]; exact hmEmp,
      fun rc _ hrc hok _ => ⟨hrc, hok⟩⟩
  unfold Func.wp at hwp0 ⊢
  exact wp_env_agree_of_callsOk
    (hwf Val (fun _ => Unit) Cont (fun _ => Unit) _ (Tup.units _))
    hcalls (fun g as bs hmem_g xs m0 Q0 X0 hg => ⟨by
      rcases List.mem_append.mp hmem_g with hp | he
      · exact List.mem_append_left _ (by
          rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
      · exact List.mem_append_right _ he, hg⟩)
    m hwp0

/-- Slot-allocated and fused `Verified6` bundle for `fieldModule` built from
`hc : compile fieldModule = .ok P`. -/
@[expose] public def fieldVerified6 {P : FastInterp.Prog}
    (hc : FastInterp.compile fieldModule = .ok P) : FastInterp.Verified6 :=
  (FastInterp.Verified6.ofSpec fieldModule_ok rfl
    (by simp [fieldModule, fieldFns, fieldBnFns, fieldLocal_fns]) fieldSpec6At hc).slotAlloc.fuse

/-- Pure-Lean `Pack64` `FastInterp` soundness (`<= std3`, `0` extra axioms). -/
public theorem field_fastinterp_sound {P : FastInterp.Prog}
    (hc : FastInterp.compile fieldModule = .ok P)
    (pp : FastInterp.PackedProg) (probBA certBA : ByteArray) (workBytes : Nat)
    (hFit : probBA.size + certBA.size + workBytes < USize.size)
    (hrc : FastInterp.runFastInterpPackedRc (fieldVerified6 hc) pp probBA certBA workBytes
      trivial hFit = 1) :
    validFratEq probBA.data.toList := by
  obtain ⟨_, _, _, _, hpost⟩ :=
    FastInterp.runFastInterpPackedRc_post (fieldVerified6 hc) pp probBA certBA workBytes
      trivial hFit
  have h1 : (FastInterp.runFastInterpPackedRc (fieldVerified6 hc) pp probBA certBA workBytes
      trivial hFit).toBitVec = 1#64 := by
    rw [hrc]; rfl
  exact hpost.2 h1

/-- Pure-Lean `Pack64` `FastInterp` Mode-0 RPN soundness over `[Field α] [IsCharP α 0]`
(`<= std3`, `0` extra axioms). -/
public theorem field_fastinterp_rpn_sound {P : FastInterp.Prog}
    (hc : FastInterp.compile fieldModule = .ok P)
    (pp : FastInterp.PackedProg) (prob : SizedBytes) (certBA : ByteArray) (workBytes : Nat)
    (hval : prob.Valid) (hmag : fratMagicWord prob.n = fratMagicRpn)
    (hFit : prob.toByteArray.size + certBA.size + workBytes < USize.size)
    (hrc : FastInterp.runFastInterpPackedRc (fieldVerified6 hc) pp prob.toByteArray certBA
      workBytes trivial hFit = 1)
    {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] :
    denoteRpnLhsK (α := α) prob.n = denoteRpnRhsK (α := α) prob.n := by
  have hv := field_fastinterp_sound hc pp prob.toByteArray certBA workBytes hFit hrc
  rw [SizedBytes.toByteArray_data_toList] at hv
  exact denoteRpn_eq_of_valid prob hval (validFratEq_rpn hv hmag)

/-- Pure-Lean `Pack64` `FastInterp` Mode-1 `PolyQ` soundness over `[Field α] [IsCharP α 0]`
(`<= std3`, `0` extra axioms). -/
public theorem field_fastinterp_polyq_sound {P : FastInterp.Prog}
    (hc : FastInterp.compile fieldModule = .ok P)
    (pp : FastInterp.PackedProg) (prob : SizedBytes) (certBA : ByteArray) (workBytes : Nat)
    (hval : prob.Valid) (hmag : fratMagicWord prob.n = fratMagicPolyQ)
    (hFit : prob.toByteArray.size + certBA.size + workBytes < USize.size)
    (hrc : FastInterp.runFastInterpPackedRc (fieldVerified6 hc) pp prob.toByteArray certBA
      workBytes trivial hFit = 1)
    {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0]
    (ctx : Lean.Grind.CommRing.Context α) :
    denotePolyQLhsK ctx prob.n = denotePolyQRhsK ctx prob.len prob.n := by
  have hv := field_fastinterp_sound hc pp prob.toByteArray certBA workBytes hFit hrc
  rw [SizedBytes.toByteArray_data_toList] at hv
  exact denotePolyQ_eq_of_valid ctx prob hval (validFratEq_polyq hv hmag)

/-! ## 5. Ergonomic `FRAT1` Binary Wire Encoders (Mode 0 RPN & Mode 1 `PolyQ`) -/

/-- Push a single `UInt64` word in little-endian byte order onto `ByteArray`. -/
@[expose] public def pushU64LE (ba : ByteArray) (w : UInt64) : ByteArray :=
  let ba := ba.push w.toUInt8
  let ba := ba.push (w >>> 8).toUInt8
  let ba := ba.push (w >>> 16).toUInt8
  let ba := ba.push (w >>> 24).toUInt8
  let ba := ba.push (w >>> 32).toUInt8
  let ba := ba.push (w >>> 40).toUInt8
  let ba := ba.push (w >>> 48).toUInt8
  ba.push (w >>> 56).toUInt8

/-- Decompose a natural number `n` into trimmed little-endian `UInt64` limbs (`#[]` for `0`). -/
@[expose] public def natToLimbsU64 (n : Nat) : Array UInt64 :=
  let rec loop (fuel cur : Nat) (acc : Array UInt64) : Array UInt64 :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if cur == 0 then acc
      else loop f (cur >>> 64) (acc.push (UInt64.ofNat (cur &&& Wire.mask64)))
  loop (n.log2 / 64 + 2) n #[]

/-- High-level rational RPN expression AST for building Mode-0 `FRAT1` payloads. -/
public inductive FratRpnExpr where
  | natLit (n : Nat)
  | intLit (z : Int)
  | ratLit (num : Int) (den : Nat)
  | add (a b : FratRpnExpr)
  | sub (a b : FratRpnExpr)
  | mul (a b : FratRpnExpr)
  | div (a b : FratRpnExpr)
  | inv (a : FratRpnExpr)
  | neg (a : FratRpnExpr)
  | npow (a : FratRpnExpr) (e : Nat)
  | zpow (a : FratRpnExpr) (e : Int)
  deriving Repr, Inhabited, DecidableEq

/-- Flatten a `FratRpnExpr` into `(opCount, words : Array UInt64)`. -/
@[expose] public def emitFratRpnExpr : FratRpnExpr → Nat × Array UInt64
  | .natLit n =>
    if n < 2 ^ 56 then
      (1, #[UInt64.ofNat (8 ||| (n <<< 8))])
    else
      let limbs := natToLimbsU64 n
      (1, #[UInt64.ofNat (9 ||| (limbs.size <<< 8))] ++ limbs)
  | .intLit z =>
    let isNeg : Nat := if z < 0 then 1 else 0
    let mag := z.natAbs
    if mag < 2 ^ 55 then
      (1, #[UInt64.ofNat (10 ||| (isNeg <<< 8) ||| (mag <<< 9))])
    else
      let nLimbs := natToLimbsU64 mag
      let hdr := 11 ||| (isNeg <<< 8) ||| (nLimbs.size <<< 16) ||| (1 <<< 32)
      (1, #[UInt64.ofNat hdr] ++ nLimbs ++ #[1])
  | .ratLit num den =>
    let isNeg : Nat := if num < 0 then 1 else 0
    let nLimbs := natToLimbsU64 num.natAbs
    let dLimbs := if den == 0 then #[0] else natToLimbsU64 den
    let hdr := 11 ||| (isNeg <<< 8) ||| (nLimbs.size <<< 16) ||| (dLimbs.size <<< 32)
    (1, #[UInt64.ofNat hdr] ++ nLimbs ++ dLimbs)
  | .add a b =>
    let (oa, wa) := emitFratRpnExpr a
    let (ob, wb) := emitFratRpnExpr b
    (oa + ob + 1, wa ++ wb |>.push 0)
  | .sub a b =>
    let (oa, wa) := emitFratRpnExpr a
    let (ob, wb) := emitFratRpnExpr b
    (oa + ob + 1, wa ++ wb |>.push 1)
  | .mul a b =>
    let (oa, wa) := emitFratRpnExpr a
    let (ob, wb) := emitFratRpnExpr b
    (oa + ob + 1, wa ++ wb |>.push 2)
  | .div a b =>
    let (oa, wa) := emitFratRpnExpr a
    let (ob, wb) := emitFratRpnExpr b
    (oa + ob + 1, wa ++ wb |>.push 3)
  | .inv a =>
    let (oa, wa) := emitFratRpnExpr a
    (oa + 1, wa.push 4)
  | .neg a =>
    let (oa, wa) := emitFratRpnExpr a
    (oa + 1, wa.push 5)
  | .npow a e =>
    let (oa, wa) := emitFratRpnExpr a
    (oa + 1, (wa.push 6).push (UInt64.ofNat e))
  | .zpow a e =>
    let (oa, wa) := emitFratRpnExpr a
    let ew := UInt64.ofBitVec (BitVec.ofInt 64 e)
    (oa + 1, (wa.push 7).push ew)

/-- Encode a Mode-0 `FRAT1` problem buffer `(lhs, rhs)` as a `ByteArray`. -/
@[expose] public def encodeFratRpnEq (lhs rhs : FratRpnExpr) : ByteArray :=
  let (lhsOps, lhsWords) := emitFratRpnExpr lhs
  let (rhsOps, rhsWords) := emitFratRpnExpr rhs
  let out := ByteArray.emptyWithCapacity ((4 + lhsWords.size + rhsWords.size) * 8)
  let out := pushU64LE out (UInt64.ofNat fratMagicRpn)
  let out := pushU64LE out (UInt64.ofNat lhsOps)
  let out := pushU64LE out (UInt64.ofNat lhsWords.size)
  let out := pushU64LE out (UInt64.ofNat rhsOps)
  let out := lhsWords.foldl pushU64LE out
  rhsWords.foldl pushU64LE out

/-- Pack up to `4` `(varIdx, power)` factors (`varIdx < 256`, `1 ≤ power < 256`) into one W16
`UInt64` monomial key (`0` = constant monomial `1`). -/
@[expose] public def encodePqMon (slots : Array (Nat × Nat)) : UInt64 :=
  Id.run do
    let mut acc : UInt64 := 0
    let mut sh : UInt64 := 0
    for (v, p) in slots do
      let slot := UInt64.ofNat ((v &&& 255) ||| ((p &&& 255) <<< 8))
      acc := acc ||| (slot <<< sh)
      sh := sh + 16
    return acc

/-- Encode a Mode-1 `FRAT1` `PolyQ` problem `(P_L / d_L) = (P_R / d_R)` as a `ByteArray`. -/
@[expose] public def encodeFratPolyQEq (dL : Nat) (lhsTerms : Array (UInt64 × Int))
    (dR : Nat) (rhsTerms : Array (UInt64 × Int)) : ByteArray :=
  let nRecs := lhsTerms.size + rhsTerms.size
  let out := ByteArray.emptyWithCapacity ((4 + 2 * nRecs) * 8)
  let out := pushU64LE out (UInt64.ofNat fratMagicPolyQ)
  let out := pushU64LE out (UInt64.ofNat lhsTerms.size)
  let out := pushU64LE out (UInt64.ofNat dL)
  let out := pushU64LE out (UInt64.ofNat dR)
  let pushTerm := fun (acc : ByteArray) ((mon, c) : UInt64 × Int) =>
    let cw := UInt64.ofBitVec (BitVec.ofInt 64 c)
    pushU64LE (pushU64LE acc mon) cw
  let out := lhsTerms.foldl pushTerm out
  rhsTerms.foldl pushTerm out

end LeanQbe.T.Examples.GrindCheckers.Field
