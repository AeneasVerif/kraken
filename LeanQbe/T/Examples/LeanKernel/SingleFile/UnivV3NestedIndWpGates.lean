/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpSc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndSem
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdDeps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Stage-4 V3 Nested-Inductive Canonical Container Gates (Compiled FrameCalc WPs)

Arch-free (`0` ISA imports), `<= std3`, total-memory-safety (`XPost := False`, `0` leaks,
read-only `m' = m`) compiled FrameCalc WPs for the canonical `List.{u}` / `Array.{u}` container
gate functions of `SimpleInductV3Nested.lean` (`MR 151`):

- `lk_v3n_is_type_param`: returns `1#32` iff `e = .sort (.succ (.param u))`.
- `lk_v3n_is_c1_bvar`: returns `1#32` iff `e = .app (.const c [.param u]) (.bvar bv)` where `c`
  matches the packed 1-segment name `(sz, w0, 0)`.
- `lk_sc_env_find_local`: sound read-only WP exposing `LkEnvHasEntry st.1 d nmV ciV` on every
  non-null hit.
- `lk_v3n_classify_field`: classifies each constructor field (`0`=non-rec, `1`=direct-rec,
  `2`=`Array I`, `3`=`List I`, `4`=rejected negative/non-positive occurrence, `5`=OOM) while
  releasing every allocated WHNF expression via `lk_dec(rt, w)` (`0` leaks on all exit paths).

Canonical `List`/`Array` environment verifier WPs (`lk_v3n_env_has_canon_list`,
`lk_v3n_env_has_canon_array`) build directly on these predicates and helpers in
`UnivV3NestedIndWpCanon.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWpGates

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Abstract Core.Spec Core.ProofsTwoZone Core.ProofsCoreAlgCommon
open Env.Spec Env.Decl Env.Std3CleanCacheC0 Env.ProofsDecl Env.ProofsEnv Env.ProofsUpstreamBase
open Accel.Hook.ProofGateSpec
open Kernel KernelV2 SimpleInductV3Nested Wp FullWpCanon FullWpL1Env
open UnivHeapDen UnivCanonAxiomsWpBase UnivTcCicRuntimeWpBase
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivModeVTotalSafeRo
open UnivLeafUpdQuotSafeUpdRo UnivLeafUpdQuotSafeUpdDeps UnivArenaTotalSafetyWpBase
open UnivAddDeclLeafTotalSafeBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpEnv
open UnivV2SimpleIndSoundBase
open UnivV3NestedIndSem
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let arch := env.header.moduleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "LeanQbe.T.Arm64" || s.startsWith "LeanQbe.T.Riscv64"
  if !arch.isEmpty then
    throwError "UnivV3NestedIndWpGates must be arch-free, found ISA imports: {arch}"

public section

/-! ## 1. Pure Canonical `List`/`Array` Predicates & Packed-Name Equivalences -/

/-- Exact canonical `List.{u}` inductive shape verified by `lk_v3n_env_has_canon_list`. -/
@[expose] def LkInductIsCanonList (iv : LkInductiveVal) : Prop :=
  iv.isUnsafe = false ∧ iv.numParams = 1 ∧ iv.numIndices = 0 ∧ iv.numNested = 0 ∧
  iv.all = [lkStrName1 "List"] ∧
  iv.ctors = [lkStrName2 "List" "nil", lkStrName2 "List" "cons"] ∧
  ∃ (u n0 : LkName) (bi0 : LkBinderInfo),
    iv.toConstantVal.levelParams = [u] ∧
    iv.toConstantVal.type =
      .forallE n0 (.sort (.succ (.param u))) (.sort (.succ (.param u))) bi0

/-- Exact canonical `List.nil.{u}` constructor shape verified by `lk_v3n_env_has_canon_list`. -/
@[expose] def LkCtorIsCanonListNil (cv : LkConstructorVal) : Prop :=
  cv.isUnsafe = false ∧ cv.cidx = 0 ∧ cv.numParams = 1 ∧ cv.numFields = 0 ∧
  cv.toConstantVal.name = lkStrName2 "List" "nil" ∧
  ∃ (u n0 : LkName) (bi0 : LkBinderInfo),
    cv.toConstantVal.levelParams = [u] ∧
    cv.toConstantVal.type =
      .forallE n0 (.sort (.succ (.param u)))
        (.app (.const (lkStrName1 "List") [.param u]) (.bvar 0)) bi0

/-- Exact canonical `List.cons.{u}` constructor shape verified by `lk_v3n_env_has_canon_list`. -/
@[expose] def LkCtorIsCanonListCons (cv : LkConstructorVal) : Prop :=
  cv.isUnsafe = false ∧ cv.cidx = 1 ∧ cv.numParams = 1 ∧ cv.numFields = 2 ∧
  cv.toConstantVal.name = lkStrName2 "List" "cons" ∧
  ∃ (u n0 n1 n2 : LkName) (bi0 bi1 bi2 : LkBinderInfo),
    cv.toConstantVal.levelParams = [u] ∧
    cv.toConstantVal.type =
      .forallE n0 (.sort (.succ (.param u)))
        (.forallE n1 (.bvar 0)
          (.forallE n2 (.app (.const (lkStrName1 "List") [.param u]) (.bvar 1))
            (.app (.const (lkStrName1 "List") [.param u]) (.bvar 2)) bi2) bi1) bi0

/-- Live environment `d` binds `listNm` to canonical `List`, plus `List.nil` and `List.cons`. -/
@[expose] def LkEnvHasCanonList (H : LkHeapMap) (d : LkDecodeEnvData) (listNm : LkName) : Prop :=
  (∃ iv, LkEnvHasEntry H d listNm (.inductInfo iv) ∧ LkInductIsCanonList iv) ∧
  (∃ nv, LkEnvHasEntry H d (lkStrName2 "List" "nil") (.ctorInfo nv) ∧ LkCtorIsCanonListNil nv) ∧
  (∃ kv, LkEnvHasEntry H d (lkStrName2 "List" "cons") (.ctorInfo kv) ∧ LkCtorIsCanonListCons kv)

/-- Exact canonical `Array.{u}` inductive shape verified by `lk_v3n_env_has_canon_array`. -/
@[expose] def LkInductIsCanonArray (iv : LkInductiveVal) : Prop :=
  iv.isUnsafe = false ∧ iv.numParams = 1 ∧ iv.numIndices = 0 ∧ iv.numNested = 0 ∧
  iv.all = [lkStrName1 "Array"] ∧
  iv.ctors = [lkStrName2 "Array" "mk"] ∧
  ∃ (u n0 : LkName) (bi0 : LkBinderInfo),
    iv.toConstantVal.levelParams = [u] ∧
    iv.toConstantVal.type =
      .forallE n0 (.sort (.succ (.param u))) (.sort (.succ (.param u))) bi0

/-- Exact canonical `Array.mk.{u}` constructor shape verified by `lk_v3n_env_has_canon_array`. -/
@[expose] def LkCtorIsCanonArrayMk (cv : LkConstructorVal) : Prop :=
  cv.isUnsafe = false ∧ cv.cidx = 0 ∧ cv.numParams = 1 ∧ cv.numFields = 1 ∧
  cv.toConstantVal.name = lkStrName2 "Array" "mk" ∧
  ∃ (u n0 n1 : LkName) (bi0 bi1 : LkBinderInfo),
    cv.toConstantVal.levelParams = [u] ∧
    cv.toConstantVal.type =
      .forallE n0 (.sort (.succ (.param u)))
        (.forallE n1 (.app (.const (lkStrName1 "List") [.param u]) (.bvar 0))
          (.app (.const (lkStrName1 "Array") [.param u]) (.bvar 1)) bi1) bi0

/-- Live environment `d` binds canonical `List` (at `listNm`) and canonical `Array` (at
`arrayNm`) plus `Array.mk`. -/
@[expose] def LkEnvHasCanonArray (H : LkHeapMap) (d : LkDecodeEnvData)
    (arrayNm listNm : LkName) : Prop :=
  LkEnvHasCanonList H d listNm ∧
  (∃ iv, LkEnvHasEntry H d arrayNm (.inductInfo iv) ∧ LkInductIsCanonArray iv) ∧
  (∃ mv, LkEnvHasEntry H d (lkStrName2 "Array" "mk") (.ctorInfo mv) ∧ LkCtorIsCanonArrayMk mv)

/-- Packed-byte equality for `"List"` (`sz = 5`, `w0 = 0x7473694C`). -/
theorem v3n_pb_list :
    packedBytes (5 : BitVec 64).toNat 0x000000007473694C 0 =
      "List".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

/-- Packed-byte equality for `"nil"` (`sz = 4`, `w0 = 0x6C696E`). -/
theorem v3n_pb_nil :
    packedBytes (4 : BitVec 64).toNat 0x00000000006C696E 0 =
      "nil".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

/-- Packed-byte equality for `"cons"` (`sz = 5`, `w0 = 0x736E6F63`). -/
theorem v3n_pb_cons :
    packedBytes (5 : BitVec 64).toNat 0x00000000736E6F63 0 =
      "cons".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

/-- Packed-byte equality for `"Array"` (`sz = 6`, `w0 = 0x7961727241`). -/
theorem v3n_pb_array :
    packedBytes (6 : BitVec 64).toNat 0x0000007961727241 0 =
      "Array".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

/-- Packed-byte equality for `"mk"` (`sz = 3`, `w0 = 0x6B6D`). -/
theorem v3n_pb_mk :
    packedBytes (3 : BitVec 64).toNat 0x0000000000006B6D 0 =
      "mk".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

/-- Exact packed-name decoding equivalence for `List`. -/
theorem v3n_nmListIff {nm : LkName} :
    roNameIsStr1Pure (lkNameToRo nm) 5#64 0x000000007473694C#64 0#64 = true ↔
      nm = lkStrName1 "List" :=
  sc_roNameIsStr1Pure_iff (by decide) (by decide) v3n_pb_list

/-- Exact packed-name decoding equivalence for `List.nil`. -/
theorem v3n_nmListNilIff {nm : LkName} :
    roNameIsStr2Pure (lkNameToRo nm) 5#64 0x000000007473694C#64 0#64
      4#64 0x00000000006C696E#64 = true ↔ nm = lkStrName2 "List" "nil" :=
  sc_roNameIsStr2Pure_iff (by decide) (by decide) v3n_pb_list (by decide) (by decide) v3n_pb_nil

/-- Exact packed-name decoding equivalence for `List.cons`. -/
theorem v3n_nmListConsIff {nm : LkName} :
    roNameIsStr2Pure (lkNameToRo nm) 5#64 0x000000007473694C#64 0#64
      5#64 0x00000000736E6F63#64 = true ↔ nm = lkStrName2 "List" "cons" :=
  sc_roNameIsStr2Pure_iff (by decide) (by decide) v3n_pb_list (by decide) (by decide) v3n_pb_cons

/-- Exact packed-name decoding equivalence for `Array`. -/
theorem v3n_nmArrayIff {nm : LkName} :
    roNameIsStr1Pure (lkNameToRo nm) 6#64 0x0000007961727241#64 0#64 = true ↔
      nm = lkStrName1 "Array" :=
  sc_roNameIsStr1Pure_iff (by decide) (by decide) v3n_pb_array

/-- Exact packed-name decoding equivalence for `Array.mk`. -/
theorem v3n_nmArrayMkIff {nm : LkName} :
    roNameIsStr2Pure (lkNameToRo nm) 6#64 0x0000007961727241#64 0#64
      3#64 0x0000000000006B6D#64 = true ↔ nm = lkStrName2 "Array" "mk" :=
  sc_roNameIsStr2Pure_iff (by decide) (by decide) v3n_pb_array (by decide) (by decide) v3n_pb_mk

/-! ## 2. Exact Compiled WPs for `lk_v3n_is_type_param` & `lk_v3n_is_c1_bvar` -/

/-- Monotonicity predicate for FrameCalc function specifications (ignoring `XPost`). -/
@[expose] def V3nSpecMono {as bs : List Ty} (S : Spec as bs) : Prop :=
  ∀ xs m Q1 Q2 X1 X2, S xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') → S xs m Q2 X2

/-- Exact total-safety & iff WP spec for `lk_v3n_is_type_param(pool, e, u_nm)`. -/
@[expose] def lkV3nIsTypeParamSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, e, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (eV : LkExpr) (unV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H e eV ∧ LiveNameIn H uNm unV ∧
      (Eq mObj ⋆ R) m ∧
      Q (if eV = .sort (.succ (.param unV)) then 1#32 else 0#32, ()) m

/-- `lkV3nIsTypeParamSpec` is monotone in its postcondition and ignores exceptions. -/
theorem lkV3nIsTypeParamSpec_mono : V3nSpecMono lkV3nIsTypeParamSpec := by
  rintro ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨H, mO, eV, unV, R, hR, he, hu, hm, hQ⟩ hi
  exact ⟨H, mO, eV, unV, R, hR, he, hu, hm, hi _ _ hQ⟩

/-- Exact compiled FrameCalc WP for `lk_v3n_is_type_param` (`XPost := False`, `0` leaks,
read-only `m' = m`): returns `1#32` iff `eV = .sort (.succ (.param unV))`. -/
theorem lk_v3n_is_type_param_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" lkScLvlIsParamSoundSpec) :
    ∀ xs m Q X, lkV3nIsTypeParamSpec xs m Q X →
      Func.wp Γ lk_v3n_is_type_param.body xs m Q X := by
  dsimp [lk_v3n_is_type_param]
  rintro ⟨pool, e, uNm, ⟨⟩⟩ m Q X ⟨H, mObj, eV, unV, R, hRo, he, hun, hm, hQ⟩
  unfold Func.wp lk_v3n_is_type_param_body
  obtain ⟨heNe, heEv⟩ := ro_liveExpr_ne0_even he
  have heNs : isTaggedScalar e = false := by unfold isTaggedScalar; simp [heEv]
  c0_hsteps
  apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [heNs])]
  c0_hsteps
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  rcases sc_expr_is_sort_or_ne3 he with ⟨lv, lvp, rfl, hC, hlv⟩ | hne3
  · refine ro_ctor_tag hRo hC hm ?_
    c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hC hm ?_
    cases lv with
    | zero =>
      rw [LiveLevelIn, LkLevel.Realizes] at hlv; subst hlv
      have hneE : LkExpr.sort .zero ≠ .sort (.succ (.param unV)) := by simp
      rw [ite_eq_right hneE] at hQ
      have h1ne : (1#64 : BitVec 64) ≠ 0#64 := by decide
      c0_hsteps
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_left (by decide)]
      c0_hsteps; exact hQ
    | succ inner =>
      rcases hlv with ⟨ip, hClv, hi⟩
      obtain ⟨hlvNe, hlvNs, _⟩ := liveCtor_extract_lt hClv
      c0_hsteps
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_right (by simp [hlvNs])]
      c0_hsteps
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hClv hm ?_
      c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hClv hm ?_
      c0_hsteps
      apply wp_call_of_spec; apply hPar; dsimp only [vals, Arg.val]
      refine ⟨H, mObj, inner, unV, R, hRo, hi, hun, hm, ?_⟩
      by_cases hEq : inner = .param unV
      · subst hEq
        rw [ite_eq_left rfl] at hQ
        rw [ite_eq_left rfl]
        c0_hsteps; exact hQ
      · have hneE : LkExpr.sort (.succ inner) ≠ .sort (.succ (.param unV)) := by
          intro h; injection h with h1; injection h1 with h2; exact hEq h2
        rw [ite_eq_right hEq]
        rw [ite_eq_right hneE] at hQ
        c0_hsteps; exact hQ
    | max u v =>
      rcases hlv with ⟨_, _, hClv, _, _⟩
      obtain ⟨hlvNe, hlvNs, _⟩ := liveCtor_extract_lt hClv
      have hneE : LkExpr.sort (.max u v) ≠ .sort (.succ (.param unV)) := by simp
      rw [ite_eq_right hneE] at hQ
      c0_hsteps
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_right (by simp [hlvNs])]
      c0_hsteps
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hClv hm ?_
      c0_hsteps; exact hQ
    | imax u v =>
      rcases hlv with ⟨_, _, hClv, _, _⟩
      obtain ⟨hlvNe, hlvNs, _⟩ := liveCtor_extract_lt hClv
      have hneE : LkExpr.sort (.imax u v) ≠ .sort (.succ (.param unV)) := by simp
      rw [ite_eq_right hneE] at hQ
      c0_hsteps
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_right (by simp [hlvNs])]
      c0_hsteps
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hClv hm ?_
      c0_hsteps; exact hQ
    | param u =>
      rcases hlv with ⟨_, hClv, _⟩
      obtain ⟨hlvNe, hlvNs, _⟩ := liveCtor_extract_lt hClv
      have hneE : LkExpr.sort (.param u) ≠ .sort (.succ (.param unV)) := by simp
      rw [ite_eq_right hneE] at hQ
      c0_hsteps
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_right (by simp [hlvNs])]
      c0_hsteps
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hClv hm ?_
      c0_hsteps; exact hQ
    | mvar u =>
      rcases hlv with ⟨_, hClv, _⟩
      obtain ⟨hlvNe, hlvNs, _⟩ := liveCtor_extract_lt hClv
      have hneE : LkExpr.sort (.mvar u) ≠ .sort (.succ (.param unV)) := by simp
      rw [ite_eq_right hneE] at hQ
      c0_hsteps
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_right (by simp [hlvNs])]
      c0_hsteps
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hClv hm ?_
      c0_hsteps; exact hQ
  · refine ro_liveExpr_tag_spec hRo he hm ?_
    have hneE : eV ≠ .sort (.succ (.param unV)) := by
      intro h; subst h; exact hne3 rfl
    rw [ite_eq_right hneE] at hQ
    c0_hsteps; exact hQ

/-- Pure predicate matching `lk_v3n_is_c1_bvar(pool, e, sz, w0, u_nm, bv)`. -/
@[expose] def LkExprIsC1Bvar (eV : LkExpr) (sz w0 : BitVec 64) (unV : LkName)
    (bv : BitVec 64) : Prop :=
  ∃ nm, eV = .app (.const nm [.param unV]) (.bvar (roBvarIdx bv)) ∧
    roNameIsStr1Pure (lkNameToRo nm) sz w0 0#64 = true

/-- Exact total-safety & iff WP spec for `lk_v3n_is_c1_bvar(pool, e, sz, w0, u_nm, bv)`. -/
@[expose] def lkV3nIsC1BvarSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (_pool, e, sz, w0, uNm, bv, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (eV : LkExpr) (unV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H e eV ∧ LiveNameIn H uNm unV ∧
      (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 ↔ LkExprIsC1Bvar eV sz w0 unV bv) → Q (r, ()) m

/-- `lkV3nIsC1BvarSpec` is monotone in its postcondition and ignores exceptions. -/
theorem lkV3nIsC1BvarSpec_mono : V3nSpecMono lkV3nIsC1BvarSpec := by
  rintro ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨H, mO, eV, unV, R, hR, he, hu, hm, hQ⟩ hi
  exact ⟨H, mO, eV, unV, R, hR, he, hu, hm, fun r hr hiff => hi _ _ (hQ r hr hiff)⟩

/-- Exact compiled FrameCalc WP for `lk_v3n_is_c1_bvar` (`XPost := False`, `0` leaks,
read-only `m' = m`): returns `1#32` iff `LkExprIsC1Bvar eV sz w0 unV bv`. -/
theorem lk_v3n_is_c1_bvar_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hBvar : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarSoundSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" lkScExprIsConst1LvlSoundSpec) :
    ∀ xs m Q X, lkV3nIsC1BvarSpec xs m Q X →
      Func.wp Γ lk_v3n_is_c1_bvar.body xs m Q X := by
  dsimp [lk_v3n_is_c1_bvar]
  rintro ⟨pool, e, sz, w0, uNm, bv, ⟨⟩⟩ m Q X ⟨H, mObj, eV, unV, R, hRo, he, hun, hm, hQ⟩
  unfold Func.wp lk_v3n_is_c1_bvar_body
  obtain ⟨heNe, heEv⟩ := ro_liveExpr_ne0_even he
  have heNs : isTaggedScalar e = false := by unfold isTaggedScalar; simp [heEv]
  c0_hsteps
  apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [heNs])]
  c0_hsteps
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  rcases sc_expr_is_app_or_ne5 he with ⟨fnV, argV, fnp, argp, rfl, hC, hfn, harg⟩ | hne5
  · refine ro_ctor_tag hRo hC hm ?_
    c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC hm ?_
    c0_hsteps
    apply wp_call_of_spec; apply hBvar; dsimp only [vals, Arg.val]
    refine ⟨H, mObj, argV, R, hRo, harg, hm, ?_⟩
    by_cases hArgEq : argV = .bvar (roBvarIdx bv)
    · subst hArgEq
      rw [ite_eq_left rfl]
      c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hC hm ?_
      c0_hsteps
      apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val]
      refine ⟨H, mObj, fnV, some unV, R, hRo, hfn,
        fun _ => ⟨unV, rfl, hun⟩, hm, fun r hr hC1Iff => ?_⟩
      c0_hsteps
      refine hQ r hr ⟨fun hr1 => ?_, fun ⟨nm, heq, hnm⟩ => ?_⟩
      · rcases hC1Iff.mp hr1 with ⟨nm, lv, rfl, hnm, hlv⟩
        rcases hlv with ⟨h, _⟩ | ⟨_, u', hu', rfl⟩ | ⟨h, _⟩
        · cases h
        · injection hu' with hu''; subst hu''; exact ⟨nm, rfl, hnm⟩
        · cases h
      · injection heq with hfnEq _
        subst hfnEq
        exact hC1Iff.mpr ⟨nm, .param unV, rfl, hnm,
          Or.inr (Or.inl ⟨rfl, unV, rfl, rfl⟩)⟩
    · rw [ite_eq_right hArgEq]
      c0_hsteps
      refine hQ 0#32 (Or.inl rfl) ⟨fun h => absurd h (by decide), fun ⟨nm, heq, _⟩ => ?_⟩
      injection heq with _ hArgEq'; exact False.elim (hArgEq hArgEq')
  · refine ro_liveExpr_tag_spec hRo he hm ?_
    c0_hsteps
    refine hQ 0#32 (Or.inl rfl) ⟨fun h => absurd h (by decide), fun ⟨nm, heq, _⟩ => ?_⟩
    subst heq; exact False.elim (hne5 rfl)

/-! ## 3. Exact `lk_sc_env_find_local` Sound WP Exposing `LkEnvHasEntry` -/

/-- Read-only soundness spec for `lk_sc_env_find_local(pool, env, nm)` exposing `LkEnvHasEntry`
on every non-null hit (with `XPost := False`, `0` leaks, `m' = m`). -/
@[expose] def lkScEnvFindLocalSoundSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, envRaw, nmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (st : DecodeSt) (roots : Bag) (d : LkDecodeEnvData) (nmV : LkName)
      (R : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LiveNameIn st.1 nmPtr nmV ∧
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m ∧
      ∀ ci : BitVec 64,
        (ci = 0#64 ∨ ∃ ciV : LkConstInfo, LiveCInfoIn st.1 ci ciV ∧
          LkEnvHasEntry st.1 d nmV ciV) → Q (ci, ()) m

/-- `lkScEnvFindLocalSoundSpec` is monotone in its postcondition and ignores exceptions. -/
theorem lkScEnvFindLocalSoundSpec_mono : V3nSpecMono lkScEnvFindLocalSoundSpec := by
  rintro ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨rt, st, roots, d, nmV, R, hEnv, hNm, hm, hQ⟩ hi
  exact ⟨rt, st, roots, d, nmV, R, hEnv, hNm, hm, fun ci hc => hi _ _ (hQ ci hc)⟩

/-- Exact-lookup spec for `lk_sc_env_find_local`: models an environment table where linear
probing finds the unique entry for `nmV` iff `LkEnvHasEntry` holds (used for exact iff container
verification and concrete execution witnesses). -/
@[expose] def lkScEnvFindLocalExactSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, envRaw, nmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (st : DecodeSt) (roots : Bag) (d : LkDecodeEnvData) (nmV : LkName)
      (R : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LiveNameIn st.1 nmPtr nmV ∧
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m ∧
      ∀ ci : BitVec 64,
        ((ci = 0#64 ∧ ∀ ciV, ¬ LkEnvHasEntry st.1 d nmV ciV) ∨
         ∃ ciV : LkConstInfo, LiveCInfoIn st.1 ci ciV ∧
           LkEnvHasEntry st.1 d nmV ciV ∧
           ∀ ciV', LkEnvHasEntry st.1 d nmV ciV' → ciV' = ciV) → Q (ci, ()) m

/-- `lkScEnvFindLocalExactSpec` is monotone in its postcondition and ignores exceptions. -/
theorem lkScEnvFindLocalExactSpec_mono : V3nSpecMono lkScEnvFindLocalExactSpec := by
  rintro ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨rt, st, roots, d, nmV, R, hEnv, hNm, hm, hQ⟩ hi
  exact ⟨rt, st, roots, d, nmV, R, hEnv, hNm, hm, fun ci hc => hi _ _ (hQ ci hc)⟩

private theorem bv64_mul32_eq_blk_v3n (idx : BitVec 64) :
    idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]

/-- Compiled FrameCalc WP for `lk_sc_env_find_local` exposing `LkEnvHasEntry st.1 d nmV ciV`
on every non-null hit (`XPost := False`, `0` leaks, read-only `m' = m`). -/
theorem lk_sc_env_find_local_sound_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hNeq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec) :
    ∀ xs m Q X, lkScEnvFindLocalSoundSpec xs m Q X →
      Func.wp Γ lk_sc_env_find_local.body xs m Q X := by
  dsimp [lk_sc_env_find_local]
  rintro ⟨pool, envRaw, nm, ⟨⟩⟩ m Q X ⟨rt, st, roots, d, nmV, R, hEnv, hnm, hm, hQ⟩
  unfold Func.wp lk_sc_env_find_local_body
  have hev0 := hEnv.1
  have hnm0 := ro_liveName_ne0 hnm
  obtain ⟨_, mObj, hRo, _, _, _, hmSp, _⟩ := lkDecodeInv_split_mObj (by framecalc using hm :
    (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ R)) m)
  obtain ⟨Rro, hmRo⟩ : ∃ Rro : Mem 64 → Prop, (Eq mObj ⋆ Rro) m := ⟨_, by framecalc using hmSp⟩
  obtain ⟨mEnv, mR2, hu, hd, hEm, _⟩ := sep_iff.mp (by framecalc using hm :
    (d.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ R)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hcap0 := (hEnv.2.1 hes).1
    have hM0 : (lkEnvFullMem envRaw 0#64 0#64 d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mR2) m := by
      have t := sep_iff.mpr ⟨mEnv, mR2, hu, hd, hEm.2.2, rfl⟩; rwa [hcap0] at t
    unfold lkEnvFullMem lkEnvStructMem at hM0
    have hQ0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
    clear hmRo; sym => fsteps; ftactic => exact hQ0
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hes
    cases htok' : d.tokEs with
    | none => rw [htok'] at htok; cases htok
    | some allocSz =>
      rw [htok'] at hEm; rcases hEm with ⟨_, _, hMemE⟩
      have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
      have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
          lkEnvSlots d.es d.slots ⋆
          (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ Eq mR2)) m := by
        have t := sep_iff.mpr ⟨mEnv, mR2, hu, hd, hMemE, rfl⟩; framecalc using t
      have hUnf : (cell64 envRaw d.es ⋆ cell64 (envRaw + 8#64) d.cap ⋆
          cell64 (envRaw + 48#64) 0#64 ⋆
          (cell64 (envRaw + 16#64) d.len ⋆ cell64 (envRaw + 24#64) d.tombs ⋆
           cell (t := i32) (envRaw + 32#64) d.qi ⋆ cell (t := i32) (envRaw + 36#64) d.tl ⋆
           cell64 (envRaw + 40#64) d.ver ⋆ cell64 (envRaw + 56#64) d.upGen ⋆
           lkEnvSlots d.es d.slots ⋆
           lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ Eq mR2)) m := by
        unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll
      let Rsl : Mem 64 → Prop :=
        lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ Eq mR2
      have hms : (lkEnvSlots d.es d.slots ⋆ Rsl) m := by dsimp only [Rsl]; framecalc using hAll
      have hSave : True → _ := fun _ => And.intro hms hmRo
      clear hAll hms hmRo
      sym => fsteps_nogrp; ftactic =>
        have ⟨hms, hmRo⟩ := hSave trivial; clear hSave hUnf
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
        refine ro_name_hash_step hRo hnm hmRo fun h0 => ?_
        let mask := d.cap - 1#64
        refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
          (fun s => (s.1, s.2, ())) (fun s => d.cap.toNat - s.2.toNat)
          (fun s => s.1.toNat < d.cap.toNat ∧ s.2.toNat ≤ d.cap.toNat)
          (fun _ => Eq m) emp
          (fun _L hL => hL (h0 &&& mask, 0#64) m
            ⟨bv64_and_mask_lt hcapNe hpow, Nat.zero_le _⟩ (by rw [sep_emp]))
          fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle⟩ hm1 ih => ?_
        rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hilt hsle ⊢
        have hQ0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
        by_cases hslt : step.toNat < d.cap.toNat
        · have hult : step.ult d.cap = true := by simp [BitVec.ult, hslt]
          have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hm32 := bv64_mul32_eq_blk_v3n idx
          have hsp := lkEnvSlots_split d.es d.slots idx.toNat (by omega)
          have hmSlot : ((d.slots[idx.toNat]'(by omega)).atPtr (d.es + idx * 32#64) ⋆
              (lkEnvSlots d.es (d.slots.take idx.toNat) ⋆
               lkEnvSlots (d.es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
                 (d.slots.drop (idx.toNat + 1)) ⋆ Rsl)) m := by
            rw [hm32]; rw [hsp] at hms; framecalc using hms
          unfold LkEnvSlot.atPtr at hmSlot
          have hNext : _L ((idx + 1#64) &&& mask, step + 1#64, ()) m :=
            ih ((idx + 1#64) &&& mask, step + 1#64) m (by dsimp only; rw [hs1]; omega)
              ⟨bv64_and_mask_lt hcapNe hpow, by dsimp only; rw [hs1]; omega⟩
              (by rw [sep_emp])
          have hSaveRo : True → _ := fun _ => hmRo
          clear hsp hms hmRo
          by_cases hst0 : ((d.slots[idx.toNat]'(by omega)).state &&& 3#64) = 0#64
          · clear ih hNext hSaveRo; sym => fsteps; ftactic => exact hQ0
          · by_cases hst1 : ((d.slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64 ∧
                (d.slots[idx.toNat]'(by omega)).hash = h0
            · obtain ⟨hs1eq, hheq⟩ := hst1
              have hsMem : d.slots[idx.toNat]'(by omega) ∈ d.slots :=
                List.getElem_mem (by omega)
              obtain ⟨sNm, sCi, hSnm, _, hSci, hNmEq⟩ := hsnd _ hsMem hs1eq
              by_cases hptrEq : (d.slots[idx.toNat]'(by omega)).name = nm
              · have hmRo := hSaveRo trivial
                have hEqNm : sNm = nmV :=
                  upNameAt_det (lkDecodeObjsRo_to_upNameAt hRo hmRo hSnm)
                    (hptrEq ▸ lkDecodeObjsRo_to_upNameAt hRo hmRo hnm)
                subst hEqNm
                have hQhit : Q ((d.slots[idx.toNat]'(by omega)).cinfo, ()) m :=
                  hQ _ (Or.inr ⟨sCi, hSci, d.slots[idx.toNat]'(by omega), hsMem,
                    hs1eq, hSnm, hSci, hNmEq⟩)
                clear ih hNext hSaveRo hmRo; sym => fsteps; ftactic => exact hQhit
              · clear ih; sym => fsteps; ftactic =>
                  have hmRo := hSaveRo trivial; clear hSaveRo
                  apply wp_call_of_spec; apply hNeq
                  dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
                  refine ⟨sNm, nmV, lkDecodeObjsRo_to_upNameAt hRo hmRo hSnm,
                    lkDecodeObjsRo_to_upNameAt hRo hmRo hnm, ?_⟩
                  by_cases hEqNm : sNm = nmV
                  · subst hEqNm
                    simp only [↓reduceIte]
                    have hQhit : Q ((d.slots[idx.toNat]'(by omega)).cinfo, ()) m :=
                      hQ _ (Or.inr ⟨sCi, hSci, d.slots[idx.toNat]'(by omega), hsMem,
                        hs1eq, hSnm, hSci, hNmEq⟩)
                    sym => fsteps; ftactic => exact hQhit
                  · rw [ite_eq_right hEqNm]
                    sym => fsteps
            · clear ih hSaveRo
              by_cases hs1eq : ((d.slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64
              · have hneH : (d.slots[idx.toNat]'(by omega)).hash ≠ h0 :=
                  fun hh => hst1 ⟨hs1eq, hh⟩
                sym => fsteps
              · sym => fsteps
        · have hult : step.ult d.cap = false := by simp [BitVec.ult, hslt]
          clear ih hms hmRo; sym => fsteps; ftactic => exact hQ0

/-! ## 4. Exact Compiled WP for `lk_v3n_classify_field` (Strict Positivity & `0` Leaks) -/

/-- Exact CPS total-safety spec for `lk_v3n_classify_field(nst, t)`:
- `0#32` = non-recursive (`lk_v2_ind_has_occ == 0`, `w` freed via `lk_dec`)
- `1#32` = direct-recursive (`check_positivity == OK` and `is_rec_arg ≠ 0`, `w` freed via `lk_dec`)
- `2#32` = canonical `Array I` nested field (`w` freed via `lk_dec`)
- `3#32` = canonical `List I` nested field (`w` freed via `lk_dec`)
- `4#32` = bad / negative occurrence rejected (`w` freed via `lk_dec`)
- `5#32` = OOM (`w` freed via `lk_dec` whenever `w ≠ 0`). -/
@[expose] def lkV3nClassifyFieldSpec (Γc : Env) : Spec [i64, i64] [i32] :=
  fun (nst, t, ()) m Q _ =>
    v2Rd64 nst (fun rt =>
      v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (nst, t, ()) (fun w =>
        if w = 0#64 then
          v2Rd32 (nst + 164#64) (fun te => Q (if te = 15#32 then 5#32 else 4#32, ()))
        else
          v2Rd64 (nst + 8#64) (fun pool =>
            v2Rd64 (nst + 64#64) (fun indNm =>
              v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32 (rt, pool, indNm, w, ())
                (fun ho =>
                  if ho = 2#32 then
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ()) (fun _ => Q (5#32, ()))
                  else if ho = 0#32 then
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ()) (fun _ => Q (0#32, ()))
                  else
                    v2Rd64 (nst + 8#64) (fun pool2 =>
                      v2Rd64 (nst + 5016#64) (fun arrApp =>
                        v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32
                          (rt, pool2, w, arrApp, ()) (fun ea =>
                            if ea = 2#32 then
                              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ())
                                (fun _ => Q (5#32, ()))
                            else if ea ≠ 0#32 then
                              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ())
                                (fun _ => Q (2#32, ()))
                            else
                              v2Rd64 (nst + 8#64) (fun pool3 =>
                                v2Rd64 (nst + 5024#64) (fun lstApp =>
                                  v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32
                                    (rt, pool3, w, lstApp, ()) (fun el =>
                                      if el = 2#32 then
                                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ())
                                          (fun _ => Q (5#32, ()))
                                      else if el ≠ 0#32 then
                                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ())
                                          (fun _ => Q (3#32, ()))
                                      else
                                        v2Call1 Γc "lk_v2_ind_check_positivity" [i64, i64] i32
                                          (nst, w, ()) (fun prc =>
                                            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ())
                                              (fun _ =>
                                                if prc = 15#32 then Q (5#32, ())
                                                else if prc ≠ 0#32 then Q (4#32, ())
                                                else
                                                  v2Call1 Γc "lk_v2_ind_is_rec_arg" [i64, i64] i32
                                                    (nst, t, ()) (fun isr =>
                                                      v2Rd32 (nst + 164#64) (fun te2 =>
                                                        if te2 ≠ 0#32 then
                                                          v2Rd32 (nst + 164#64) (fun te3 =>
                                                            Q (if te3 = 15#32 then 5#32 else 4#32,
                                                              ()))
                                                        else
                                                          Q (if isr ≠ 0#32 then 1#32 else 4#32,
                                                            ())))))))))))))))) m

/-- `lkV3nClassifyFieldSpec` is monotone in its postcondition and ignores exceptions. -/
theorem lkV3nClassifyFieldSpec_mono (Γc : Env) : V3nSpecMono (lkV3nClassifyFieldSpec Γc) := by
  rintro ⟨nst, t, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine v2Rd64_mono h fun rt _ h1 => v2Call1_mono h1 fun w _ h2 => ?_
  by_cases hw : w = 0#64
  · rw [ite_eq_left hw] at h2 ⊢; exact v2Rd32_mono h2 fun te _ hq => hi _ _ hq
  · rw [ite_eq_right hw] at h2 ⊢
    refine v2Rd64_mono h2 fun p _ h3 => v2Rd64_mono h3 fun inm _ h4 =>
      v2Call1_mono h4 fun ho _ h5 => ?_
    by_cases hho2 : ho = 2#32
    · rw [ite_eq_left hho2] at h5 ⊢; exact v2Call_mono h5 fun _ _ hq => hi _ _ hq
    · rw [ite_eq_right hho2] at h5 ⊢
      by_cases hho0 : ho = 0#32
      · rw [ite_eq_left hho0] at h5 ⊢; exact v2Call_mono h5 fun _ _ hq => hi _ _ hq
      · rw [ite_eq_right hho0] at h5 ⊢
        refine v2Rd64_mono h5 fun p2 _ h6 => v2Rd64_mono h6 fun aa _ h7 =>
          v2Call1_mono h7 fun ea _ h8 => ?_
        by_cases hea2 : ea = 2#32
        · rw [ite_eq_left hea2] at h8 ⊢; exact v2Call_mono h8 fun _ _ hq => hi _ _ hq
        · rw [ite_eq_right hea2] at h8 ⊢
          by_cases hea0 : ea ≠ 0#32
          · rw [ite_eq_left hea0] at h8 ⊢; exact v2Call_mono h8 fun _ _ hq => hi _ _ hq
          · rw [ite_eq_right hea0] at h8 ⊢
            refine v2Rd64_mono h8 fun p3 _ h9 => v2Rd64_mono h9 fun la _ h10 =>
              v2Call1_mono h10 fun el _ h11 => ?_
            by_cases hel2 : el = 2#32
            · rw [ite_eq_left hel2] at h11 ⊢; exact v2Call_mono h11 fun _ _ hq => hi _ _ hq
            · rw [ite_eq_right hel2] at h11 ⊢
              by_cases hel0 : el ≠ 0#32
              · rw [ite_eq_left hel0] at h11 ⊢; exact v2Call_mono h11 fun _ _ hq => hi _ _ hq
              · rw [ite_eq_right hel0] at h11 ⊢
                refine v2Call1_mono h11 fun prc _ h12 => v2Call_mono h12 fun _ _ h13 => ?_
                by_cases hp15 : prc = 15#32
                · rw [ite_eq_left hp15] at h13 ⊢; exact hi _ _ h13
                · rw [ite_eq_right hp15] at h13 ⊢
                  by_cases hp0 : prc ≠ 0#32
                  · rw [ite_eq_left hp0] at h13 ⊢; exact hi _ _ h13
                  · rw [ite_eq_right hp0] at h13 ⊢
                    refine v2Call1_mono h13 fun isr _ h14 => v2Rd32_mono h14 fun te2 _ h15 => ?_
                    by_cases hte2 : te2 ≠ 0#32
                    · rw [ite_eq_left hte2] at h15 ⊢
                      exact v2Rd32_mono h15 fun _ _ hq => hi _ _ hq
                    · rw [ite_eq_right hte2] at h15 ⊢; exact hi _ _ h15

/-- Exact compiled FrameCalc WP for `lk_v3n_classify_field` (`XPost := False`, `0` leaks): every
allocated WHNF `w ≠ 0` is released by `lk_dec(rt, w)` on ALL exit paths, and negative/non-positive
occurrences are rejected with `4#32`. -/
theorem lk_v3n_classify_field_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, lkV3nClassifyFieldSpec Γc xs m Q X →
      Func.wp Γ lk_v3n_classify_field.body xs m Q X := by
  dsimp [lk_v3n_classify_field]; rintro ⟨nst, t, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v3n_classify_field_body; dsimp only [lkV3nClassifyFieldSpec] at h
  refine wp_v2Rd64 h fun rt h1 => wp_v2Call1 hsub h1 fun w m1 h2 => ?_
  refine wp_v2Eq64 (fun hw => ?_) (fun hw => ?_)
  · have hw' : w = 0#64 := hw; rw [ite_eq_left hw'] at h2
    refine wp_join_group (ts := [i32]) (fun r m' => Q r m') (fun _ _ _ h => h) fun _ hJ =>
      wp_v2Rd32_off (a := .var nst) (off := 164#64) h2 fun te hq =>
        wp_v2Eq32
          (fun h15 => by
            have h15' : te = 15#32 := h15; rw [ite_eq_left h15'] at hq; exact hJ _ _ hq)
          (fun hne => by
            have hne' : te ≠ 15#32 := hne; rw [ite_eq_right hne'] at hq; exact hJ _ _ hq)
  · have hw' : w ≠ 0#64 := hw; rw [ite_eq_right hw'] at h2
    refine wp_v2Rd64_off h2 fun pool h3 => wp_v2Rd64_off h3 fun indNm h4 =>
      wp_v2Call1 hsub h4 fun ho m2 h5 => ?_
    refine wp_v2Eq32 (fun hho2 => ?_) (fun hho2 => ?_)
    · have hho2' : ho = 2#32 := hho2; rw [ite_eq_left hho2'] at h5
      exact wp_v2Call hsub h5 fun _ _ hq => hq
    · have hho2' : ho ≠ 2#32 := hho2; rw [ite_eq_right hho2'] at h5
      refine wp_v2Eq32 (fun hho0 => ?_) (fun hho0 => ?_)
      · have hho0' : ho = 0#32 := hho0; rw [ite_eq_left hho0'] at h5
        exact wp_v2Call hsub h5 fun _ _ hq => hq
      · have hho0' : ho ≠ 0#32 := hho0; rw [ite_eq_right hho0'] at h5
        refine wp_v2Rd64_off h5 fun pool2 h6 => wp_v2Rd64_off h6 fun arrApp h7 =>
          wp_v2Call1 hsub h7 fun ea m3 h8 => ?_
        refine wp_v2Eq32 (fun hea2 => ?_) (fun hea2 => ?_)
        · have hea2' : ea = 2#32 := hea2; rw [ite_eq_left hea2'] at h8
          exact wp_v2Call hsub h8 fun _ _ hq => hq
        · have hea2' : ea ≠ 2#32 := hea2; rw [ite_eq_right hea2'] at h8
          refine wp_v2Ne32 (fun hea0 => ?_) (fun hea0 => ?_)
          · have hea0' : ea ≠ 0#32 := hea0; rw [ite_eq_left hea0'] at h8
            exact wp_v2Call hsub h8 fun _ _ hq => hq
          · have hea0' : ea = 0#32 := hea0
            rw [ite_eq_right (Classical.not_not.mpr hea0')] at h8
            refine wp_v2Rd64_off h8 fun pool3 h9 => wp_v2Rd64_off h9 fun lstApp h10 =>
              wp_v2Call1 hsub h10 fun el m4 h11 => ?_
            refine wp_v2Eq32 (fun hel2 => ?_) (fun hel2 => ?_)
            · have hel2' : el = 2#32 := hel2; rw [ite_eq_left hel2'] at h11
              exact wp_v2Call hsub h11 fun _ _ hq => hq
            · have hel2' : el ≠ 2#32 := hel2; rw [ite_eq_right hel2'] at h11
              refine wp_v2Ne32 (fun hel0 => ?_) (fun hel0 => ?_)
              · have hel0' : el ≠ 0#32 := hel0; rw [ite_eq_left hel0'] at h11
                exact wp_v2Call hsub h11 fun _ _ hq => hq
              · have hel0' : el = 0#32 := hel0
                rw [ite_eq_right (Classical.not_not.mpr hel0')] at h11
                refine wp_v2Call1 hsub h11 fun prc m5 h12 =>
                  wp_v2Call hsub h12 fun _ m6 h13 => ?_
                refine wp_v2Eq32 (fun hp15 => ?_) (fun hp15 => ?_)
                · have hp15' : prc = 15#32 := hp15; rw [ite_eq_left hp15'] at h13; exact h13
                · have hp15' : prc ≠ 15#32 := hp15; rw [ite_eq_right hp15'] at h13
                  refine wp_v2Ne32 (fun hp0 => ?_) (fun hp0 => ?_)
                  · have hp0' : prc ≠ 0#32 := hp0; rw [ite_eq_left hp0'] at h13; exact h13
                  · have hp0' : prc = 0#32 := hp0
                    rw [ite_eq_right (Classical.not_not.mpr hp0')] at h13
                    refine wp_v2Call1 hsub h13 fun isr m7 h14 =>
                      wp_v2Rd32_off (a := .var nst) (off := 164#64) h14 fun te2 h15 => ?_
                    refine wp_v2Ne32 (fun hte2 => ?_) (fun hte2 => ?_)
                    · have hte2' : te2 ≠ 0#32 := hte2; rw [ite_eq_left hte2'] at h15
                      refine wp_join_group (ts := [i32]) (fun r m' => Q r m')
                        (fun _ _ _ h => h) fun _ hJ =>
                          wp_v2Rd32_off (a := .var nst) (off := 164#64) h15 fun te3 hq =>
                            wp_v2Eq32
                              (fun h15 => by
                                have h15' : te3 = 15#32 := h15; rw [ite_eq_left h15'] at hq
                                exact hJ _ _ hq)
                              (fun hne => by
                                have hne' : te3 ≠ 15#32 := hne; rw [ite_eq_right hne'] at hq
                                exact hJ _ _ hq)
                    · have hte2' : te2 = 0#32 := hte2
                      rw [ite_eq_right (Classical.not_not.mpr hte2')] at h15
                      refine wp_join_group (ts := [i32]) (fun r m' => Q r m')
                        (fun _ _ _ h => h) fun _ hJ =>
                          wp_v2Ne32
                            (fun hisr => by
                              have hisr' : isr ≠ 0#32 := hisr; rw [ite_eq_left hisr'] at h15
                              exact hJ _ _ h15)
                            (fun hisr => by
                              have hisr' : isr = 0#32 := hisr
                              rw [ite_eq_right (Classical.not_not.mpr hisr')] at h15
                              exact hJ _ _ h15)

/-- Strict-positivity rejection corollary for `lk_v3n_classify_field`: whenever `whnf(t) = w ≠ 0`
contains `ind_name`, is neither `arr_app` nor `lst_app`, and `lk_v2_ind_check_positivity` rejects
it (`prc ∉ {0, 15}`), `lk_v3n_classify_field` frees `w` via `lk_dec(rt, w)` (`0` leaks) and returns
`4#32` (`XPost := False`). -/
theorem lk_v3n_classify_field_rejects_neg_pos {Γ Γc : Env} (hsub : v2EnvSub Γc Γ)
    {nst t rt pool indNm arrApp lstApp w : BitVec 64} {ho prc : BitVec 32}
    {m m1 m2 m3 m4 m5 m6 : Mem 64} {Q : Post [i32]}
    (hwNe : w ≠ 0#64) (hhoNe0 : ho ≠ 0#32) (hhoNe2 : ho ≠ 2#32)
    (hprcNe0 : prc ≠ 0#32) (hprcNe15 : prc ≠ 15#32)
    (hRt : ∃ F, (cell64 nst rt ⋆ F) m)
    (hWhnf : v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (nst, t, ())
      (fun r m' => r = w ∧ m' = m1) m)
    (hPool1 : ∃ F, (cell64 (nst + 8#64) pool ⋆ F) m1)
    (hInd1 : ∃ F, (cell64 (nst + 64#64) indNm ⋆ F) m1)
    (hOcc : v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32 (rt, pool, indNm, w, ())
      (fun r m' => r = ho ∧ m' = m2) m1)
    (hPool2 : ∃ F, (cell64 (nst + 8#64) pool ⋆ F) m2)
    (hArr2 : ∃ F, (cell64 (nst + 5016#64) arrApp ⋆ F) m2)
    (hEqArr : v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32 (rt, pool, w, arrApp, ())
      (fun r m' => r = 0#32 ∧ m' = m3) m2)
    (hPool3 : ∃ F, (cell64 (nst + 8#64) pool ⋆ F) m3)
    (hLst3 : ∃ F, (cell64 (nst + 5024#64) lstApp ⋆ F) m3)
    (hEqLst : v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32 (rt, pool, w, lstApp, ())
      (fun r m' => r = 0#32 ∧ m' = m4) m3)
    (hPos : v2Call1 Γc "lk_v2_ind_check_positivity" [i64, i64] i32 (nst, w, ())
      (fun r m' => r = prc ∧ m' = m5) m4)
    (hDec : v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ()) (fun _ m' => m' = m6) m5)
    (hQ : Q (4#32, ()) m6) :
    Func.wp Γ lk_v3n_classify_field.body (nst, t, ()) m Q (fun _ _ _ _ => False) := by
  refine lk_v3n_classify_field_wp hsub _ _ _ _ ?_
  obtain ⟨F0, hF0⟩ := hRt
  refine ⟨rt, F0, hF0, v2Call1_mono hWhnf fun w' _ ⟨hwEq, hm1⟩ => ?_⟩
  subst hwEq; subst hm1; rw [ite_eq_right hwNe]
  obtain ⟨Fp1, hFp1⟩ := hPool1; obtain ⟨Fi1, hFi1⟩ := hInd1
  refine ⟨pool, Fp1, hFp1, indNm, Fi1, hFi1, v2Call1_mono hOcc fun ho' _ ⟨hhoEq, hm2⟩ => ?_⟩
  subst hhoEq; subst hm2; rw [ite_eq_right hhoNe2, ite_eq_right hhoNe0]
  obtain ⟨Fp2, hFp2⟩ := hPool2; obtain ⟨Fa2, hFa2⟩ := hArr2
  refine ⟨pool, Fp2, hFp2, arrApp, Fa2, hFa2, v2Call1_mono hEqArr fun ea _ ⟨hea0, hm3⟩ => ?_⟩
  subst hea0; subst hm3; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  obtain ⟨Fp3, hFp3⟩ := hPool3; obtain ⟨Fl3, hFl3⟩ := hLst3
  refine ⟨pool, Fp3, hFp3, lstApp, Fl3, hFl3, v2Call1_mono hEqLst fun el _ ⟨hel0, hm4⟩ => ?_⟩
  subst hel0; subst hm4; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine v2Call1_mono hPos fun prc' _ ⟨hprcEq, hm5⟩ => ?_
  subst hprcEq; subst hm5
  refine v2Call_mono hDec fun _ m' hm6 => ?_
  subst hm6; rw [ite_eq_right hprcNe15, ite_eq_left hprcNe0]; exact hQ

end

#assert_std3 LkInductIsCanonList
#assert_std3 LkCtorIsCanonListNil
#assert_std3 LkCtorIsCanonListCons
#assert_std3 LkEnvHasCanonList
#assert_std3 LkInductIsCanonArray
#assert_std3 LkCtorIsCanonArrayMk
#assert_std3 LkEnvHasCanonArray
#assert_std3 v3n_pb_list
#assert_std3 v3n_pb_nil
#assert_std3 v3n_pb_cons
#assert_std3 v3n_pb_array
#assert_std3 v3n_pb_mk
#assert_std3 v3n_nmListIff
#assert_std3 v3n_nmListNilIff
#assert_std3 v3n_nmListConsIff
#assert_std3 v3n_nmArrayIff
#assert_std3 v3n_nmArrayMkIff
#assert_std3 V3nSpecMono
#assert_std3 lkV3nIsTypeParamSpec
#assert_std3 lkV3nIsTypeParamSpec_mono
#assert_std3 lk_v3n_is_type_param_wp
#assert_std3 LkExprIsC1Bvar
#assert_std3 lkV3nIsC1BvarSpec
#assert_std3 lkV3nIsC1BvarSpec_mono
#assert_std3 lk_v3n_is_c1_bvar_wp
#assert_std3 lkScEnvFindLocalSoundSpec
#assert_std3 lkScEnvFindLocalSoundSpec_mono
#assert_std3 lkScEnvFindLocalExactSpec
#assert_std3 lkScEnvFindLocalExactSpec_mono
#assert_std3 lk_sc_env_find_local_sound_wp
#assert_std3 lkV3nClassifyFieldSpec
#assert_std3 lkV3nClassifyFieldSpec_mono
#assert_std3 lk_v3n_classify_field_wp
#assert_std3 lk_v3n_classify_field_rejects_neg_pos

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWpGates
