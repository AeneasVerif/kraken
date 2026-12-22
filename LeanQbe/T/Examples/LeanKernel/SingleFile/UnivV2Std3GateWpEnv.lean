/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpSc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Runtime Canonical-Env Gate Total-Safety & Functional-Soundness WPs
(`SingleFile/UnivV2Std3GateWpEnv`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms,
`0` `unsafe`, `0` `maxHeartbeats`, `0` new open hypothesis structures) read-only total memory
safety (`DecodeSt` & `LkDecodeEnvData` unchanged, `0` leaks) and exact functional soundness
for all `4` canonical-environment check functions in `KernelV2.lkSfV2Std3Src_fns`:
1. `lk_sf_v2_env_has_canon_eq` (`Eq` + `Eq.refl`)
2. `lk_sf_v2_env_has_canon_iff` (`Iff` + `Iff.intro`)
3. `lk_sf_v2_env_has_canon_nonempty` (`Nonempty` + `Nonempty.intro`)
4. `lk_sf_v2_env_has_canon_quot_types` (`Quot` `.type` + `Quot.mk` `.ctor`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpEnv

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Abstract Core.Spec Core.ProofsTwoZone Core.ProofsCoreAlgCommon
open Env.Spec Env.Decl Env.ProofsDecl Env.ProofsEnv Env.ProofsUpstreamBase
open TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel KernelV2 Wp FullWpCanon FullWpL1Env
open UnivHeapDen UnivCanonAxiomsWpBase UnivTcCicRuntimeWpBase
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivModeVTotalSafeRo
open UnivLeafUpdQuotSafeUpdRo UnivArenaTotalSafetyWpBase
open UnivAddDeclLeafTotalSafeBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let arch := env.header.moduleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Std3GateWpEnv leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure Canonical-Env Soundness Predicates -/

/-- Exact binding of `nm` to `ci` in an occupied slot of the live environment table `d`. -/
@[expose] def LkEnvHasEntry (H : LkHeapMap) (d : LkDecodeEnvData)
    (nm : LkName) (ci : LkConstInfo) : Prop :=
  ∃ s ∈ d.slots, (s.state &&& 3#64) = 1#64 ∧
    LiveNameIn H s.name nm ∧ LiveCInfoIn H s.cinfo ci ∧ ci.name = nm

/-- Exact canonical `Eq` inductive shape verified by `lk_sf_v2_env_has_canon_eq`. -/
@[expose] def LkInductIsCanonEq (iv : LkInductiveVal) : Prop :=
  iv.isUnsafe = false ∧ iv.numParams = 2 ∧ iv.numIndices = 1 ∧
  iv.all = [lkStrName1 "Eq"] ∧ iv.ctors = [lkStrName2 "Eq" "refl"] ∧
  iv.toConstantVal.name = lkStrName1 "Eq" ∧
  ∃ (u n0 n1 n2 : LkName) (bi0 bi1 bi2 : LkBinderInfo),
    iv.toConstantVal.levelParams = [u] ∧
    iv.toConstantVal.type =
      .forallE n0 (.sort (.param u))
        (.forallE n1 (.bvar 0) (.forallE n2 (.bvar 1) (.sort .zero) bi2) bi1) bi0

/-- Exact canonical `Eq.refl` constructor shape verified by `lk_sf_v2_env_has_canon_eq`. -/
@[expose] def LkCtorIsCanonEqRefl (cv : LkConstructorVal) : Prop :=
  cv.isUnsafe = false ∧ cv.induct = lkStrName1 "Eq" ∧
  cv.cidx = 0 ∧ cv.numParams = 2 ∧ cv.numFields = 0 ∧
  cv.toConstantVal.name = lkStrName2 "Eq" "refl" ∧
  ∃ (u n0 n1 : LkName) (bi0 bi1 : LkBinderInfo),
    cv.toConstantVal.levelParams = [u] ∧
    cv.toConstantVal.type =
      .forallE n0 (.sort (.param u))
        (.forallE n1 (.bvar 0)
          (.app (.app (.app (.const (lkStrName1 "Eq") [.param u]) (.bvar 1)) (.bvar 0))
            (.bvar 0)) bi1) bi0

/-- Live environment `d` binds canonical `Eq` and `Eq.refl`. -/
@[expose] def LkEnvHasCanonEq (H : LkHeapMap) (d : LkDecodeEnvData) : Prop :=
  (∃ iv, LkEnvHasEntry H d (lkStrName1 "Eq") (.inductInfo iv) ∧ LkInductIsCanonEq iv) ∧
  (∃ rcv, LkEnvHasEntry H d (lkStrName2 "Eq" "refl") (.ctorInfo rcv) ∧ LkCtorIsCanonEqRefl rcv)

/-- Exact canonical `Iff` inductive shape verified by `lk_sf_v2_env_has_canon_iff`. -/
@[expose] def LkInductIsCanonIff (iv : LkInductiveVal) : Prop :=
  iv.isUnsafe = false ∧ iv.numParams = 2 ∧ iv.numIndices = 0 ∧
  iv.all = [lkStrName1 "Iff"] ∧ iv.ctors = [lkStrName2 "Iff" "intro"] ∧
  iv.toConstantVal.name = lkStrName1 "Iff" ∧ iv.toConstantVal.levelParams = [] ∧
  ∃ (n0 n1 : LkName) (bi0 bi1 : LkBinderInfo),
    iv.toConstantVal.type =
      .forallE n0 (.sort .zero) (.forallE n1 (.sort .zero) (.sort .zero) bi1) bi0

/-- Exact canonical `Iff.intro` constructor shape verified by `lk_sf_v2_env_has_canon_iff`. -/
@[expose] def LkCtorIsCanonIffIntro (cv : LkConstructorVal) : Prop :=
  cv.isUnsafe = false ∧ cv.induct = lkStrName1 "Iff" ∧
  cv.cidx = 0 ∧ cv.numParams = 2 ∧ cv.numFields = 2 ∧
  cv.toConstantVal.name = lkStrName2 "Iff" "intro" ∧ cv.toConstantVal.levelParams = [] ∧
  ∃ (n0 n1 n2 n2a n3 n3a : LkName) (bi0 bi1 bi2 bi2a bi3 bi3a : LkBinderInfo),
    cv.toConstantVal.type =
      .forallE n0 (.sort .zero) (.forallE n1 (.sort .zero)
        (.forallE n2 (.forallE n2a (.bvar 1) (.bvar 1) bi2a)
          (.forallE n3 (.forallE n3a (.bvar 1) (.bvar 3) bi3a)
            (.app (.app (.const (lkStrName1 "Iff") []) (.bvar 3)) (.bvar 2)) bi3) bi2) bi1) bi0

/-- Live environment `d` binds canonical `Iff` and `Iff.intro`. -/
@[expose] def LkEnvHasCanonIff (H : LkHeapMap) (d : LkDecodeEnvData) : Prop :=
  (∃ iv, LkEnvHasEntry H d (lkStrName1 "Iff") (.inductInfo iv) ∧ LkInductIsCanonIff iv) ∧
  (∃ icv, LkEnvHasEntry H d (lkStrName2 "Iff" "intro") (.ctorInfo icv) ∧
    LkCtorIsCanonIffIntro icv)

/-- Exact canonical `Nonempty` inductive shape verified by `lk_sf_v2_env_has_canon_nonempty`. -/
@[expose] def LkInductIsCanonNonempty (iv : LkInductiveVal) : Prop :=
  iv.isUnsafe = false ∧ iv.numParams = 1 ∧ iv.numIndices = 0 ∧
  iv.all = [lkStrName1 "Nonempty"] ∧ iv.ctors = [lkStrName2 "Nonempty" "intro"] ∧
  iv.toConstantVal.name = lkStrName1 "Nonempty" ∧
  ∃ (u n0 : LkName) (bi0 : LkBinderInfo),
    iv.toConstantVal.levelParams = [u] ∧
    iv.toConstantVal.type = .forallE n0 (.sort (.param u)) (.sort .zero) bi0

/-- Exact canonical `Nonempty.intro` constructor shape verified by
`lk_sf_v2_env_has_canon_nonempty`. -/
@[expose] def LkCtorIsCanonNonemptyIntro (cv : LkConstructorVal) : Prop :=
  cv.isUnsafe = false ∧ cv.induct = lkStrName1 "Nonempty" ∧
  cv.cidx = 0 ∧ cv.numParams = 1 ∧ cv.numFields = 1 ∧
  cv.toConstantVal.name = lkStrName2 "Nonempty" "intro" ∧
  ∃ (u n0 n1 : LkName) (bi0 bi1 : LkBinderInfo),
    cv.toConstantVal.levelParams = [u] ∧
    cv.toConstantVal.type =
      .forallE n0 (.sort (.param u))
        (.forallE n1 (.bvar 0)
          (.app (.const (lkStrName1 "Nonempty") [.param u]) (.bvar 1)) bi1) bi0

/-- Live environment `d` binds canonical `Nonempty` and `Nonempty.intro`. -/
@[expose] def LkEnvHasCanonNonempty (H : LkHeapMap) (d : LkDecodeEnvData) : Prop :=
  (∃ iv, LkEnvHasEntry H d (lkStrName1 "Nonempty") (.inductInfo iv) ∧
    LkInductIsCanonNonempty iv) ∧
  (∃ icv, LkEnvHasEntry H d (lkStrName2 "Nonempty" "intro") (.ctorInfo icv) ∧
    LkCtorIsCanonNonemptyIntro icv)

/-- Live environment `d` binds `qNm` as `QuotVal (.type)` and `mNm` as `QuotVal (.ctor)`. -/
@[expose] def LkEnvHasCanonQuotTypes (H : LkHeapMap) (d : LkDecodeEnvData)
    (qNm mNm : LkName) : Prop :=
  (∃ qv, LkEnvHasEntry H d qNm (.quotInfo qv) ∧ qv.kind = .type) ∧
  (∃ mv, LkEnvHasEntry H d mNm (.quotInfo mv) ∧ mv.kind = .ctor)

/-! ## 2. Compact Read-Only, Step Combinators, & `lk_sf_env_find_local` Soundness -/

private theorem env_ro_objs {rt envRaw : BitVec 64} {st : DecodeSt} {roots : Bag}
    {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m) :
    ∃ mObj Robj, LkDecodeObjsRo st.1 mObj ∧ (Eq mObj ⋆ Robj) m := by
  obtain ⟨_, mObj, hRo, _, _, _, hmSp, _⟩ := lkDecodeInv_split_mObj (by framecalc using hm :
    (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ R)) m)
  exact ⟨mObj, _, hRo, by framecalc using hmSp⟩

private theorem g4 {H : LkHeapMap} {mObj m : Mem 64}
    {p v0 v1 v2 v3 v4 : BitVec 64} {tag : Nat} {rest : List (BitVec 64)} {sc : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: v2 :: v3 :: v4 :: rest) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v4, ()) m) : lkCtorGetSpec (p, 4#32, ()) m Q X :=
  ro_ctor_get hRo hC hm 4 (by simp) (by decide) hQ

private theorem u8Ind {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64}
    {objs : List (BitVec 64)} {b0 : UInt8} {iu : Bool} {rest : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hl : objs.length = 6) (hr : rest.length = 5)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p 0 objs (b0 :: (if iu then 1 else 0) :: rest))
    (hm : (Eq mObj ⋆ R) m)
    (h1 : iu = true → Q (1#32, ()) m) (h0 : iu = false → Q (0#32, ()) m) :
    lkCtorGetU8Spec (p, 49#32, ()) m Q X := by
  have hoff : BitVec.ofNat 32 (objs.length * 8 + 1) = 49#32 := by rw [hl]
  rw [← hoff]
  refine ro_ctor_get_u8 hRo hC hm 1 (by simp) (by simp [hr]) (by rw [hl]; decide) ?_
  cases iu with | true => exact h1 rfl | false => exact h0 rfl

private theorem u8Ctor {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64}
    {objs : List (BitVec 64)} {iu : Bool} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hl : objs.length = 5)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p 0 objs [if iu then 1 else 0])
    (hm : (Eq mObj ⋆ R) m)
    (h1 : iu = true → Q (1#32, ()) m) (h0 : iu = false → Q (0#32, ()) m) :
    lkCtorGetU8Spec (p, 40#32, ()) m Q X := by
  have hoff : BitVec.ofNat 32 (objs.length * 8 + 0) = 40#32 := by rw [hl]
  rw [← hoff]
  refine ro_ctor_get_u8 hRo hC hm 0 (by simp) (by simp) (by rw [hl]; decide) ?_
  cases iu with | true => exact h1 rfl | false => exact h0 rfl

private theorem u8Quot {H : LkHeapMap} {mObj m : Mem 64} {p cvp : BitVec 64}
    {k : LkQuotKind} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p 0 [cvp] [k.toU8.toNat.toUInt8])
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (k.toU8.setWidth 32, ()) m) :
    lkCtorGetU8Spec (p, 8#32, ()) m Q X := by
  refine ro_ctor_get_u8 hRo hC hm 0 (by simp) (by simp) (by simp) ?_
  have heq : (BitVec.ofNat 8 k.toU8.toNat.toUInt8.toNat).setWidth 32 = k.toU8.setWidth 32 := by
    cases k <;> decide
  simpa [heq] using hQ

private theorem cNe {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false := by
  obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC; exact ⟨hne, hns⟩

private theorem eNe {H : LkHeapMap} {e : BitVec 64} {eV : LkExpr}
    (he : LiveExprIn H e eV) : e ≠ 0#64 ∧ isTaggedScalar e = false := by
  obtain ⟨hne, hev⟩ := ro_liveExpr_ne0_even he
  exact ⟨hne, by unfold isTaggedScalar; simp [hev]⟩

private theorem eScF {p : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hns : isTaggedScalar p = false) (hQ : Q (0#32, ()) m) : lkIsScalarSpec (p, ()) m Q X := by
  dsimp only [lkIsScalarSpec]; rw [ite_eq_right (by simp [hns])]; exact hQ

private theorem eScN {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hQ : Q (1#32, ()) m) : lkIsScalarSpec (1#64, ()) m Q X := by
  dsimp only [lkIsScalarSpec]; rw [ite_eq_left (by decide)]; exact hQ

private theorem eBvar {H : LkHeapMap} {mObj m : Mem 64} {e idx : BitVec 64} {eV : LkExpr}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (he : LiveExprIn H e eV) (hm : (Eq mObj ⋆ R) m)
    (h0 : Q (0#32, ()) m) (h1 : eV = .bvar (roBvarIdx idx) → Q (1#32, ()) m) :
    lkScExprIsBvarSoundSpec (e, idx, ()) m Q X :=
  ⟨H, mObj, eV, R, hRo, he, hm, by
    by_cases h : eV = .bvar (roBvarIdx idx)
    · rw [ite_eq_left h]; exact h1 h
    · rw [ite_eq_right h]; exact h0⟩

private theorem eS0 {H : LkHeapMap} {mObj m : Mem 64} {e : BitVec 64} {eV : LkExpr}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (he : LiveExprIn H e eV) (hm : (Eq mObj ⋆ R) m)
    (h0 : Q (0#32, ()) m) (h1 : eV = .sort .zero → Q (1#32, ()) m) :
    lkScExprIsSortZeroSoundSpec (e, ()) m Q X :=
  ⟨H, mObj, eV, R, hRo, he, hm, by
    by_cases h : eV = .sort .zero
    · rw [ite_eq_left h]; exact h1 h
    · rw [ite_eq_right h]; exact h0⟩

private theorem ePar {H : LkHeapMap} {mObj m : Mem 64} {pool lv uNm : BitVec 64}
    {lvV : LkLevel} {unV : LkName} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hlv : LiveLevelIn H lv lvV) (hun : LiveNameIn H uNm unV)
    (hm : (Eq mObj ⋆ R) m) (h0 : Q (0#32, ()) m) (h1 : lvV = .param unV → Q (1#32, ()) m) :
    lkScLvlIsParamSoundSpec (pool, lv, uNm, ()) m Q X :=
  ⟨H, mObj, lvV, unV, R, hRo, hlv, hun, hm, by
    by_cases h : lvV = .param unV
    · rw [ite_eq_left h]; exact h1 h
    · rw [ite_eq_right h]; exact h0⟩

private theorem eS1 {H : LkHeapMap} {mObj m : Mem 64} {nm sz w0 w1 : BitVec 64}
    {nmV : LkName} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hnm : LiveNameIn H nm nmV) (hm : (Eq mObj ⋆ R) m)
    (h0 : Q (0#32, ()) m)
    (h1 : roNameIsStr1Pure (lkNameToRo nmV) sz w0 w1 = true → Q (1#32, ()) m) :
    lkScNameIsStr1SoundSpec (nm, sz, w0, w1, ()) m Q X :=
  ⟨H, mObj, nmV, R, hRo, hnm, hm, by
    by_cases h : roNameIsStr1Pure (lkNameToRo nmV) sz w0 w1 = true
    · rw [ite_eq_left h]; exact h1 h
    · rw [ite_eq_right h]; exact h0⟩

private theorem eS2 {H : LkHeapMap} {mObj m : Mem 64} {nm pSz pW0 pW1 sSz sW0 : BitVec 64}
    {nmV : LkName} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hnm : LiveNameIn H nm nmV) (hm : (Eq mObj ⋆ R) m)
    (h0 : Q (0#32, ()) m)
    (h1 : roNameIsStr2Pure (lkNameToRo nmV) pSz pW0 pW1 sSz sW0 = true → Q (1#32, ()) m) :
    lkScNameIsStr2SoundSpec (nm, pSz, pW0, pW1, sSz, sW0, ()) m Q X :=
  ⟨H, mObj, nmV, R, hRo, hnm, hm, by
    by_cases h : roNameIsStr2Pure (lkNameToRo nmV) pSz pW0 pW1 sSz sW0 = true
    · rw [ite_eq_left h]; exact h1 h
    · rw [ite_eq_right h]; exact h0⟩

private theorem eC1Param {H : LkHeapMap} {mObj m : Mem 64} {pool e sz w0 uNm : BitVec 64}
    {eV : LkExpr} {unV : LkName} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (he : LiveExprIn H e eV) (hun : LiveNameIn H uNm unV)
    (hm : (Eq mObj ⋆ R) m)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → ∃ nm, eV = .const nm [.param unV] ∧
        roNameIsStr1Pure (lkNameToRo nm) sz w0 0#64 = true) → Q (r, ()) m) :
    lkScExprIsConst1LvlSoundSpec (pool, e, sz, w0, 1#32, uNm, ()) m Q X :=
  ⟨H, mObj, eV, some unV, R, hRo, he, fun _ => ⟨unV, rfl, hun⟩, hm, fun r hr hIff =>
    hQ r hr fun hr1 => by
      rcases hIff.mp hr1 with ⟨nm, lv, rfl, hnm, ⟨h, _⟩ | ⟨_, u', hu', hlv⟩ | ⟨h, _⟩⟩
      · cases h
      · injection hu' with hu''; subst hu''; subst hlv; exact ⟨nm, rfl, hnm⟩
      · cases h⟩

private theorem lNilIff {α : Type} {H : LkHeapMap} {R : α → BitVec 64 → Prop}
    {xs : List α} {p : BitVec 64}
    (hl : LkListRealizes H LkPersistMap.empty R xs p) : p = 1#64 ↔ xs = [] := by
  cases xs with
  | nil => exact ⟨fun _ => rfl, fun _ => hl⟩
  | cons a rest =>
    rcases hl with ⟨_, _, hC, _, _⟩; obtain ⟨_, hns⟩ := cNe hC
    exact ⟨fun h => by rw [h] at hns; simp [isTaggedScalar] at hns, fun h => by cases h⟩

private theorem lCases {α : Type} {H : LkHeapMap} {R : α → BitVec 64 → Prop}
    {xs : List α} {p : BitVec 64}
    (hl : LkListRealizes H LkPersistMap.empty R xs p) :
    (xs = [] ∧ p = 1#64) ∨
    (∃ a rest hp tp, xs = a :: rest ∧
      LkTwoZoneCtor H LkPersistMap.empty p 1 [hp, tp] [] ∧
      R a hp ∧ LkListRealizes H LkPersistMap.empty R rest tp) := by
  cases xs with
  | nil => exact Or.inl ⟨rfl, hl⟩
  | cons a rest =>
    rcases hl with ⟨hp, tp, hC, ha, ht⟩; exact Or.inr ⟨a, rest, hp, tp, rfl, hC, ha, ht⟩

private theorem nEq1 {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {n : Nat}
    (hRo : LkDecodeObjsRo H mObj) (hn : LiveNatIn H p n) : p = 1#64 ↔ n = 0 := by
  simpa [roBvarIdx] using sc_liveNat_eq_box_iff hRo hn (idx := 0#64)

private theorem nEq3 {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {n : Nat}
    (hRo : LkDecodeObjsRo H mObj) (hn : LiveNatIn H p n) : p = 3#64 ↔ n = 1 := by
  simpa [roBvarIdx] using sc_liveNat_eq_box_iff hRo hn (idx := 1#64)

private theorem nEq5 {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {n : Nat}
    (hRo : LkDecodeObjsRo H mObj) (hn : LiveNatIn H p n) : p = 5#64 ↔ n = 2 := by
  simpa [roBvarIdx] using sc_liveNat_eq_box_iff hRo hn (idx := 2#64)

private theorem qkEq0 (k : LkQuotKind) : k.toU8.setWidth 32 = 0#32 ↔ k = .type := by
  cases k <;> decide

private theorem qkEq1 (k : LkQuotKind) : k.toU8.setWidth 32 = 1#32 ↔ k = .ctor := by
  cases k <;> decide

private theorem nmEqIff {nm : LkName} :
    roNameIsStr1Pure (lkNameToRo nm) 3#64 0x0000000000007145#64 0#64 = true ↔
      nm = lkStrName1 "Eq" := sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_eq

private theorem nmEqReflIff {nm : LkName} :
    roNameIsStr2Pure (lkNameToRo nm) 3#64 0x0000000000007145#64 0#64
      5#64 0x000000006C666572#64 = true ↔ nm = lkStrName2 "Eq" "refl" :=
  sc_roNameIsStr2Pure_iff (by decide) (by decide) sc_pb_eq (by decide) (by decide) sc_pb_refl

private theorem nmIffIff {nm : LkName} :
    roNameIsStr1Pure (lkNameToRo nm) 4#64 0x0000000000666649#64 0#64 = true ↔
      nm = lkStrName1 "Iff" := sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_iff

private theorem nmIffIntroIff {nm : LkName} :
    roNameIsStr2Pure (lkNameToRo nm) 4#64 0x0000000000666649#64 0#64
      6#64 0x0000006F72746E69#64 = true ↔ nm = lkStrName2 "Iff" "intro" :=
  sc_roNameIsStr2Pure_iff (by decide) (by decide) sc_pb_iff (by decide) (by decide) sc_pb_intro

private theorem nmNeIff {nm : LkName} :
    roNameIsStr1Pure (lkNameToRo nm) 9#64 0x7974706D656E6F4E#64 0#64 = true ↔
      nm = lkStrName1 "Nonempty" := sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_nonempty

private theorem nmNeIntroIff {nm : LkName} :
    roNameIsStr2Pure (lkNameToRo nm) 9#64 0x7974706D656E6F4E#64 0#64
      6#64 0x0000006F72746E69#64 = true ↔ nm = lkStrName2 "Nonempty" "intro" :=
  sc_roNameIsStr2Pure_iff (by decide) (by decide) sc_pb_nonempty (by decide) (by decide) sc_pb_intro

private theorem ciNe5 {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo} (h : LiveCInfoIn H p ci) :
    ∃ (tag : Nat) (vp : BitVec 64), LkTwoZoneCtor H LkPersistMap.empty p tag [vp] [] ∧
      (BitVec.ofNat 32 tag ≠ 5#32 ∨
       (tag = 5 ∧ ∃ iv, ci = .inductInfo iv ∧ iv.Realizes H LkPersistMap.empty vp)) := by
  cases ci with
  | inductInfo iv => rcases h with ⟨vp, hC, hv⟩; exact ⟨5, vp, hC, Or.inr ⟨rfl, iv, rfl, hv⟩⟩
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | ctorInfo _ | recInfo _ =>
    rcases h with ⟨vp, hC, _⟩; exact ⟨_, vp, hC, Or.inl (by decide)⟩

private theorem ciNe6 {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo} (h : LiveCInfoIn H p ci) :
    ∃ (tag : Nat) (vp : BitVec 64), LkTwoZoneCtor H LkPersistMap.empty p tag [vp] [] ∧
      (BitVec.ofNat 32 tag ≠ 6#32 ∨
       (tag = 6 ∧ ∃ cv, ci = .ctorInfo cv ∧ cv.Realizes H LkPersistMap.empty vp)) := by
  cases ci with
  | ctorInfo cv => rcases h with ⟨vp, hC, hv⟩; exact ⟨6, vp, hC, Or.inr ⟨rfl, cv, rfl, hv⟩⟩
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | recInfo _ =>
    rcases h with ⟨vp, hC, _⟩; exact ⟨_, vp, hC, Or.inl (by decide)⟩

private theorem ciNe4 {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo} (h : LiveCInfoIn H p ci) :
    ∃ (tag : Nat) (vp : BitVec 64), LkTwoZoneCtor H LkPersistMap.empty p tag [vp] [] ∧
      (BitVec.ofNat 32 tag ≠ 4#32 ∨
       (tag = 4 ∧ ∃ qv, ci = .quotInfo qv ∧ qv.Realizes H LkPersistMap.empty vp)) := by
  cases ci with
  | quotInfo qv => rcases h with ⟨vp, hC, hv⟩; exact ⟨4, vp, hC, Or.inr ⟨rfl, qv, rfl, hv⟩⟩
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
    rcases h with ⟨vp, hC, _⟩; exact ⟨_, vp, hC, Or.inl (by decide)⟩

/-- Sound lookup step for `lk_sf_env_find_local` over `sfSafeEnvInv`: returns either `0#64`
or a live `LkConstInfo` bound in an occupied slot of `d` under the exact queried name `nm`. -/
theorem sfSafeEnv_find_local_sound_step {rt pool envRaw nmPtr : BitVec 64} {nm : LkName}
    {st : DecodeSt} {roots : Bag} {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hEnv : sfSafeEnvInv st envRaw d) (hNm : LiveNameIn st.1 nmPtr nm)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hQ : ∀ ci : BitVec 64,
      (ci = 0#64 ∨ ∃ ciV : LkConstInfo, LiveCInfoIn st.1 ci ciV ∧
        LkEnvHasEntry st.1 d nm ciV) → Q (ci, ()) m) :
    lkSfEnvFindLocalSpec (pool, envRaw, nmPtr, ()) m Q X := by
  dsimp only [lkSfEnvFindLocalSpec]
  have hmInv : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ R)) m := by
    framecalc using hm
  have hup := lkDecodeInv_liveName_to_upNameAt hmInv hNm
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1, hup.ne_zero⟩)]
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by framecalc using hm :
    (d.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ R)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hcap0 := (hEnv.2.1 hes).1
    have hM0 : (lkEnvFullMem envRaw 0#64 0#64 d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mRest) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩; rwa [hcap0] at t
    refine ⟨0#64, 0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; framecalc using hM0, ?_⟩
    rw [ite_eq_right (by decide)]; exact hQ 0#64 (Or.inl rfl)
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, _, hliveS, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    obtain ⟨kns, hMeta, hKnsLive⟩ := sfSafeEnvInv_to_slotsMeta hmInv hEnv hes
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ Eq mRest))
        m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; framecalc using t
    refine ⟨d.es, d.cap, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll, ?_⟩
    rw [ite_eq_left ⟨hcapNe, hes⟩]
    refine ⟨d.slots, kns, nm, _, hpow, hclt, hsl, by framecalc using hAll, hup, hMeta, ?_⟩
    cases hpr : lkEnvFindSlot d.slots kns nm.hash nm (d.cap - 1#64)
        (nm.hash &&& (d.cap - 1#64)) d.cap.toNat with
    | none => dsimp only; exact hQ 0#64 (Or.inl rfl)
    | some j =>
      dsimp only
      have hj := UnivAddDeclCoreWpTable.lkEnvFindSlot_some_props hpr
      have hjlt : j < d.slots.length := hj.1
      have hget : d.slots[j]! = d.slots[j]'hjlt := getElem!_pos d.slots j hjlt
      rw [hget]
      obtain ⟨nm0, ciV, hnm0, _, hCi, hcinm⟩ := hliveS _ (List.getElem_mem hjlt) hj.2.1
      have hnmQ : LiveNameIn st.1 (d.slots[j]'hjlt).name nm := hKnsLive j hjlt hj.2.1 nm hj.2.2.2
      have hEqNm : nm0 = nm :=
        upNameAt_det (lkDecodeInv_liveName_to_upNameAt hmInv hnm0)
          (lkDecodeInv_liveName_to_upNameAt hmInv hnmQ)
      subst hEqNm
      exact hQ _ (Or.inr ⟨ciV, hCi, d.slots[j]'hjlt, List.getElem_mem hjlt,
        hj.2.1, hnm0, hCi, hcinm⟩)

/-! ## 3. CPS Combinators & Abstract-Spec C0 Bridges -/

private abbrev cCall {as bs : List Ty} (S : Spec as bs) (xs : Tup Val as)
    (K : Tup Val bs → Mem 64 → Prop) (m : Mem 64) : Prop :=
  S xs m K (fun _ _ _ _ => False)

private abbrev cPtr (SSc : Spec [i64] [i32]) (p : BitVec 64) (Q0 K : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  if p = 0#64 then Q0 m
  else cCall SSc (p, ()) (fun v m' => if v.1 = 0#32 then K m' else Q0 m') m

private abbrev cTag (SSc STag : Spec [i64] [i32]) (p : BitVec 64) (tag : BitVec 32)
    (Q0 K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  cPtr SSc p Q0 (cCall STag (p, ()) (fun v m' => if v.1 = tag then K m' else Q0 m')) m

private abbrev cFind (SFind : Spec [i64, i64, i64] [i64]) (pool envRaw nm : BitVec 64)
    (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall SFind (pool, envRaw, nm, ()) (fun v m' => K v.1 m') m

private abbrev cGet (SGet : Spec [i64, i32] [i64]) (p : BitVec 64) (i : BitVec 32)
    (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall SGet (p, i, ()) (fun v m' => K v.1 m') m

private abbrev cNz {as : List Ty} (S : Spec as [i32]) (xs : Tup Val as)
    (Q0 K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall S xs (fun v m' => if v.1 = 0#32 then Q0 m' else K m') m

private abbrev cU8Z (SU8 : Spec [i64, i32] [i32]) (p : BitVec 64) (off : BitVec 32)
    (Q0 K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall SU8 (p, off, ()) (fun v m' => if v.1 = 0#32 then K m' else Q0 m') m

private abbrev cList1 (SSc : Spec [i64] [i32]) (SGet : Spec [i64, i32] [i64]) (p : BitVec 64)
    (Q0 : Mem 64 → Prop) (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cPtr SSc p Q0 (cGet SGet p 1#32 fun tl m1 =>
    if tl = 1#64 then cGet SGet p 0#32 K m1 else Q0 m1) m

private theorem mono_sc : SpecMono lkIsScalarSpec := by
  rintro ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkIsScalarSpec] at h ⊢
  by_cases hs : isTaggedScalar p = true
  · rw [ite_eq_left hs] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hs] at h ⊢; exact hi _ _ h

private theorem mono_tag : SpecMono lkObjTagSpec := by
  rintro ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkObjTagSpec] at h ⊢
  by_cases hs : isTaggedScalar p = true
  · rw [ite_eq_left hs] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hs] at h ⊢
    rcases h with ⟨hd, F, hm, hk⟩; exact ⟨hd, F, hm, hi _ _ hk⟩

private theorem mono_get : SpecMono lkCtorGetSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, F, hm, hk⟩ hi; exact ⟨v, F, hm, hi _ _ hk⟩

private theorem mono_u8 : SpecMono lkCtorGetU8Spec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, F, hm, hk⟩ hi; exact ⟨v, F, hm, hi _ _ hk⟩

private theorem mono_s1 : SpecMono lkScNameIsStr1SoundSpec := by
  rintro ⟨_, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨H, mO, nm, R, hR, hn, hm, hk⟩ hi
  exact ⟨H, mO, nm, R, hR, hn, hm, hi _ _ hk⟩

private theorem mono_s2 : SpecMono lkScNameIsStr2SoundSpec := by
  rintro ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨H, mO, nm, R, hR, hn, hm, hk⟩ hi
  exact ⟨H, mO, nm, R, hR, hn, hm, hi _ _ hk⟩

private theorem mono_par : SpecMono lkScLvlIsParamSoundSpec := by
  rintro ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨H, mO, lv, u, R, hR, hl, hu, hm, hk⟩ hi
  exact ⟨H, mO, lv, u, R, hR, hl, hu, hm, hi _ _ hk⟩

private theorem mono_bvar : SpecMono lkScExprIsBvarSoundSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨H, mO, e, R, hR, he, hm, hk⟩ hi
  exact ⟨H, mO, e, R, hR, he, hm, hi _ _ hk⟩

private theorem mono_s0 : SpecMono lkScExprIsSortZeroSoundSpec := by
  rintro ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨H, mO, e, R, hR, he, hm, hk⟩ hi
  exact ⟨H, mO, e, R, hR, he, hm, hi _ _ hk⟩

private theorem mono_c1 : SpecMono lkScExprIsConst1LvlSoundSpec := by
  rintro ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨H, mO, e, u, R, hR, he, hu, hm, hk⟩ hi
  exact ⟨H, mO, e, u, R, hR, he, hu, hm, fun r hr hI => hi _ _ (hk r hr hI)⟩

private theorem cPtr_of_ctor {H : LkHeapMap} {m : Mem 64} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {Q0 K : Mem 64 → Prop}
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (hK : K m) :
    cPtr lkIsScalarSpec p Q0 K m := by
  obtain ⟨hne, hns⟩ := cNe hC; dsimp only [cPtr]; rw [ite_eq_right hne]
  exact eScF hns (by simp [hK])

private theorem cList1_names {H : LkHeapMap} {mO m : Mem 64} {p : BitVec 64} {xs : List LkName}
    {R : Mem 64 → Prop} {Q0 : Mem 64 → Prop} {K : BitVec 64 → Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mO)
    (hl : LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) xs p)
    (hm : (Eq mO ⋆ R) m) (h0 : Q0 m)
    (hK : ∀ a ap, xs = [a] → LiveNameIn H ap a → K ap m) :
    cList1 lkIsScalarSpec lkCtorGetSpec p Q0 K m := by
  rcases lCases hl with ⟨rfl, rfl⟩ | ⟨a, rest, ap, tp, rfl, hC, ha, ht⟩
  · dsimp only [cList1, cPtr]; rw [ite_eq_right (by decide)]; exact eScN (by simp [h0])
  · refine cPtr_of_ctor hC (ro_ctor_get1 hRo hC hm ?_); dsimp only
    by_cases htp : tp = 1#64
    · rw [ite_eq_left htp]; exact ro_ctor_get0 hRo hC hm (hK a ap (by rw [(lNilIff ht).mp htp]) ha)
    · rw [ite_eq_right htp]; exact h0

private theorem cTag_forallE {H : LkHeapMap} {mO m : Mem 64} {e : BitVec 64} {eV : LkExpr}
    {R : Mem 64 → Prop} {Q0 K : Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mO) (he : LiveExprIn H e eV) (hm : (Eq mO ⋆ R) m) (h0 : Q0 m)
    (hK : ∀ n d b bi np dp bp, eV = .forallE n d b bi →
      LkTwoZoneCtor H LkPersistMap.empty e 7 [np, dp, bp]
        (scalarToBytes i64 eV.data ++ [bi.toU8.toNat.toUInt8]) →
      LiveExprIn H dp d → LiveExprIn H bp b → K m) :
    cTag lkIsScalarSpec lkObjTagSpec e 7#32 Q0 K m := by
  obtain ⟨hne, hns⟩ := eNe he; dsimp only [cTag, cPtr]; rw [ite_eq_right hne]; refine eScF hns ?_
  rw [ite_eq_left rfl]
  rcases (sc_expr_is_forallE_or_ne7 he).symm with
    hne7 | ⟨n, d, b, bi, np, dp, bp, rfl, hC, _, hd, hb⟩
  · exact ro_liveExpr_tag_spec hRo he hm (by rw [ite_eq_right hne7]; exact h0)
  · exact ro_ctor_tag hRo hC hm (by rw [ite_eq_left rfl]; exact hK n d b bi np dp bp rfl hC hd hb)

private theorem cTag_sort {H : LkHeapMap} {mO m : Mem 64} {e : BitVec 64} {eV : LkExpr}
    {R : Mem 64 → Prop} {Q0 K : Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mO) (he : LiveExprIn H e eV) (hm : (Eq mO ⋆ R) m) (h0 : Q0 m)
    (hK : ∀ u up, eV = .sort u →
      LkTwoZoneCtor H LkPersistMap.empty e 3 [up] (scalarToBytes i64 eV.data) →
      LiveLevelIn H up u → K m) :
    cTag lkIsScalarSpec lkObjTagSpec e 3#32 Q0 K m := by
  obtain ⟨hne, hns⟩ := eNe he; dsimp only [cTag, cPtr]; rw [ite_eq_right hne]; refine eScF hns ?_
  rw [ite_eq_left rfl]
  rcases (sc_expr_is_sort_or_ne3 he).symm with hne3 | ⟨u, up, rfl, hC, hu⟩
  · exact ro_liveExpr_tag_spec hRo he hm (by rw [ite_eq_right hne3]; exact h0)
  · exact ro_ctor_tag hRo hC hm (by rw [ite_eq_left rfl]; exact hK u up rfl hC hu)

private theorem cTag_app {H : LkHeapMap} {mO m : Mem 64} {e : BitVec 64} {eV : LkExpr}
    {R : Mem 64 → Prop} {Q0 K : Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mO) (he : LiveExprIn H e eV) (hm : (Eq mO ⋆ R) m) (h0 : Q0 m)
    (hK : ∀ f a fp ap, eV = .app f a →
      LkTwoZoneCtor H LkPersistMap.empty e 5 [fp, ap] (scalarToBytes i64 eV.data) →
      LiveExprIn H fp f → LiveExprIn H ap a → K m) :
    cTag lkIsScalarSpec lkObjTagSpec e 5#32 Q0 K m := by
  obtain ⟨hne, hns⟩ := eNe he; dsimp only [cTag, cPtr]; rw [ite_eq_right hne]; refine eScF hns ?_
  rw [ite_eq_left rfl]
  rcases (sc_expr_is_app_or_ne5 he).symm with hne5 | ⟨f, a, fp, ap, rfl, hC, hf, ha⟩
  · exact ro_liveExpr_tag_spec hRo he hm (by rw [ite_eq_right hne5]; exact h0)
  · exact ro_ctor_tag hRo hC hm (by rw [ite_eq_left rfl]; exact hK f a fp ap rfl hC hf ha)

private theorem cTag_const {H : LkHeapMap} {mO m : Mem 64} {e : BitVec 64} {eV : LkExpr}
    {R : Mem 64 → Prop} {Q0 K : Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mO) (he : LiveExprIn H e eV) (hm : (Eq mO ⋆ R) m) (h0 : Q0 m)
    (hK : ∀ nm us nmp usp, eV = .const nm us →
      LkTwoZoneCtor H LkPersistMap.empty e 4 [nmp, usp] (scalarToBytes i64 eV.data) →
      LiveNameIn H nmp nm →
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us usp → K m) :
    cTag lkIsScalarSpec lkObjTagSpec e 4#32 Q0 K m := by
  obtain ⟨hne, hns⟩ := eNe he; dsimp only [cTag, cPtr]; rw [ite_eq_right hne]; refine eScF hns ?_
  rw [ite_eq_left rfl]
  rcases (sc_expr_is_const_or_ne4 he).symm with hne4 | ⟨nm, us, nmp, usp, rfl, hC, hnm, hus⟩
  · exact ro_liveExpr_tag_spec hRo he hm (by rw [ite_eq_right hne4]; exact h0)
  · exact ro_ctor_tag hRo hC hm (by rw [ite_eq_left rfl]; exact hK nm us nmp usp rfl hC hnm hus)

private theorem ite_elim {c : Prop} [Decidable c] {A B P : Prop} (h : if c then A else B)
    (ht : c → A → P) (hf : ¬c → B → P) : P := by
  by_cases hc : c
  · exact ht hc (by simpa [hc] using h)
  · exact hf hc (by simpa [hc] using h)

private theorem cPtr_elim {SSc : Spec [i64] [i32]} {p : BitVec 64} {Q0 K : Mem 64 → Prop}
    {m : Mem 64} {P : Prop} (h : cPtr SSc p Q0 K m)
    (h0 : p = 0#64 → Q0 m → P)
    (h1 : p ≠ 0#64 → SSc (p, ()) m (fun v m' => if v.1 = 0#32 then K m' else Q0 m')
      (fun _ _ _ _ => False) → P) : P :=
  ite_elim h h0 h1

private theorem cFind_elim {SFind : Spec [i64, i64, i64] [i64]} (mS : SpecMono SFind)
    {pool envRaw nm : BitVec 64} {K : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : cFind SFind pool envRaw nm K m)
    (hk : ∀ v m', K v m' → Q (v, ()) m') : SFind (pool, envRaw, nm, ()) m Q X :=
  mS _ _ _ _ _ _ h fun ⟨v, ⟨⟩⟩ m' hv => hk v m' hv

private theorem cGet_elim {SGet : Spec [i64, i32] [i64]} (mS : SpecMono SGet)
    {p : BitVec 64} {i : BitVec 32} {K : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : cGet SGet p i K m)
    (hk : ∀ v m', K v m' → Q (v, ()) m') : SGet (p, i, ()) m Q X :=
  mS _ _ _ _ _ _ h fun ⟨v, ⟨⟩⟩ m' hv => hk v m' hv

private theorem cCmp_elim {S : Spec [i64] [i32]} (mS : SpecMono S) {p : BitVec 64}
    {t : BitVec 32} {Q0 K : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : S (p, ()) m (fun v m' => if v.1 = t then K m' else Q0 m') (fun _ _ _ _ => False))
    (ht : ∀ m', K m' → Q (t, ()) m')
    (hf : ∀ tv m', tv ≠ t → Q0 m' → Q (tv, ()) m') : S (p, ()) m Q X :=
  mS _ _ _ _ _ _ h fun ⟨tv, ⟨⟩⟩ m' hv =>
    ite_elim hv (fun he hK => by dsimp only at he; subst he; exact ht m' hK)
      (fun hne hQ0 => hf tv m' hne hQ0)

private theorem cU8Z_elim {SU8 : Spec [i64, i32] [i32]} (mU8 : SpecMono SU8) {p : BitVec 64}
    {off : BitVec 32} {Q0 K : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : cU8Z SU8 p off Q0 K m)
    (ht : ∀ m', K m' → Q (0#32, ()) m')
    (hf : ∀ b m', b ≠ 0#32 → Q0 m' → Q (b, ()) m') : SU8 (p, off, ()) m Q X :=
  mU8 _ _ _ _ _ _ h fun ⟨b, ⟨⟩⟩ m' hv =>
    ite_elim hv (fun he hK => by dsimp only at he; subst he; exact ht m' hK)
      (fun hne hQ0 => hf b m' hne hQ0)

private theorem cNz_elim {as : List Ty} {S : Spec as [i32]} (mS : SpecMono S)
    {xs : Tup Val as} {Q0 K : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : cNz S xs Q0 K m)
    (h0 : ∀ m', Q0 m' → Q (0#32, ()) m')
    (h1 : ∀ r m', r ≠ 0#32 → K m' → Q (r, ()) m') : S xs m Q X :=
  mS _ _ _ _ _ _ h fun ⟨r, ⟨⟩⟩ m' hv =>
    ite_elim hv (fun he hQ0 => by dsimp only at he; subst he; exact h0 m' hQ0)
      (fun hne hK => h1 r m' hne hK)

private theorem wp_find_step {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SFind : Spec [i64, i64, i64] [i64]}
    (hFind : Γ.Has "lk_sf_env_find_local" SFind) (mFind : SpecMono SFind)
    {pool envRaw nm : BitVec 64} {K : BitVec 64 → Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i32]} {m : Mem 64}
    (h : cFind SFind pool envRaw nm K m)
    (hk : ∀ v m', K v m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_sf_env_find_local"
      (Arg.var pool, Arg.var envRaw, Arg.var nm, ()) k) m := by
  apply wp_call_of_spec; apply hFind; exact cFind_elim mFind h hk

private theorem wp_get_step {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SGet : Spec [i64, i32] [i64]}
    (hGet : Γ.Has "lk_ctor_get" SGet) (mGet : SpecMono SGet)
    {p : BitVec 64} {idx : BitVec 32} {K : BitVec 64 → Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i32]} {m : Mem 64}
    (h : cGet SGet p idx K m)
    (hk : ∀ v m', K v m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
      (Arg.var p, Arg.imm idx, ()) k) m := by
  apply wp_call_of_spec; apply hGet; exact cGet_elim mGet h hk

private theorem wp_ptr_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SSc : Spec [i64] [i32]}
    (hSc : Γ.Has "lk_is_scalar" SSc) (mSc : SpecMono SSc)
    {p : BitVec 64} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : cPtr SSc p (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ m', K m' → wp Γ Q X e m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var p, Arg.imm 0#64, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ()))
          (.call (as := [i64]) (bs := [i32]) "lk_is_scalar" (Arg.var p, ()) fun p2 =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var p2.fst, Arg.imm 0#32, ()) } fun p3 =>
              .jnz (Arg.var p3.fst) (.ret (Arg.imm 0#32, ())) e)) m := by
  refine cPtr_elim h (fun hp h0 => by subst hp; c0_hsteps; exact h0) fun hne hs => ?_
  c0_hsteps; c0_hcall hSc
  exact cCmp_elim mSc hs (fun m' hK => by c0_hsteps; exact hk m' hK)
    (fun _ _ hne' h0 => by c0_hsteps; exact h0)

private theorem wp_tag_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SSc STag : Spec [i64] [i32]}
    (hSc : Γ.Has "lk_is_scalar" SSc) (mSc : SpecMono SSc)
    (hTag : Γ.Has "lk_obj_tag" STag) (mTag : SpecMono STag)
    {p : BitVec 64} {t : BitVec 32} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : cTag SSc STag p t (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ m', K m' → wp Γ Q X e m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var p, Arg.imm 0#64, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ()))
          (.call (as := [i64]) (bs := [i32]) "lk_is_scalar" (Arg.var p, ()) fun p2 =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var p2.fst, Arg.imm 0#32, ()) } fun p3 =>
              .jnz (Arg.var p3.fst) (.ret (Arg.imm 0#32, ()))
                (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p, ()) fun p4 =>
                  .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                          args := (Arg.var p4.fst, Arg.imm t, ()) } fun p5 =>
                    .jnz (Arg.var p5.fst) (.ret (Arg.imm 0#32, ())) e))) m := by
  refine wp_ptr_ret0 hSc mSc h fun m' ht => ?_
  c0_hcall hTag
  exact cCmp_elim mTag ht (fun m'' hK => by c0_hsteps; exact hk m'' hK)
    (fun _ _ hne h0 => by c0_hsteps; exact h0)

private theorem wp_u8z_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SU8 : Spec [i64, i32] [i32]}
    (hU8 : Γ.Has "lk_ctor_get_uint8" SU8) (mU8 : SpecMono SU8)
    {p : BitVec 64} {off : BitVec 32} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : cU8Z SU8 p off (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ m', K m' → wp Γ Q X e m') :
    wp Γ Q X
      (.call (as := [i64, i32]) (bs := [i32]) "lk_ctor_get_uint8"
        (Arg.var p, Arg.imm off, ()) fun p1 =>
        .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (Arg.var p1.fst, Arg.imm 0#32, ()) } fun p2 =>
          .jnz (Arg.var p2.fst) (.ret (Arg.imm 0#32, ())) e) m := by
  c0_hcall hU8
  exact cU8Z_elim mU8 h (fun m' hK => by c0_hsteps; exact hk m' hK)
    (fun _ _ hne h0 => by c0_hsteps; exact h0)

private theorem wp_nz_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {fn : String} {as : List Ty} {S : Spec as [i32]}
    (hF : Γ.Has fn S) (mF : SpecMono S) {args : Tup (Arg Val) as}
    {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : cNz S (vals args) (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ m', K m' → wp Γ Q X e m') :
    wp Γ Q X
      (.call (as := as) (bs := [i32]) fn args fun p =>
        .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var p.fst, Arg.imm 0#32, ()) } fun p1 =>
          .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ())) e) m := by
  c0_hcall hF
  exact cNz_elim mF h (fun _ h0 => by c0_hsteps; exact h0)
    (fun _ m' hne hK => by c0_hsteps; exact hk m' hK)

private theorem wp_eq64_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {v c : BitVec 64} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : (if v = c then K else fun m' => Q (0#32, ()) m') m)
    (hk : v = c → K m → wp Γ Q X e m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
               args := (Arg.var v, Arg.imm c, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ())) e) m := by
  by_cases hv : v = c
  · subst hv; c0_hsteps; exact hk rfl (by simpa using h)
  · c0_hsteps; simpa [hv] using h

private theorem wp_list1_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SSc : Spec [i64] [i32]} {SGet : Spec [i64, i32] [i64]}
    (hSc : Γ.Has "lk_is_scalar" SSc) (mSc : SpecMono SSc)
    (hGet : Γ.Has "lk_ctor_get" SGet) (mGet : SpecMono SGet)
    {p : BitVec 64} {K : BitVec 64 → Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i32]} {m : Mem 64}
    (h : cList1 SSc SGet p (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ v m', K v m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var p, Arg.imm 0#64, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ()))
          (.call (as := [i64]) (bs := [i32]) "lk_is_scalar" (Arg.var p, ()) fun p2 =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var p2.fst, Arg.imm 0#32, ()) } fun p3 =>
              .jnz (Arg.var p3.fst) (.ret (Arg.imm 0#32, ()))
                (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                  (Arg.var p, Arg.imm 1#32, ()) fun p4 =>
                  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                          args := (Arg.var p4.fst, Arg.imm 1#64, ()) } fun p5 =>
                    .jnz (Arg.var p5.fst) (.ret (Arg.imm 0#32, ()))
                      (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                        (Arg.var p, Arg.imm 0#32, ()) k)))) m := by
  refine wp_ptr_ret0 hSc mSc h fun m1 ht => wp_get_step hGet mGet ht fun tl m2 htl => ?_
  by_cases he : tl = 1#64
  · subst he; c0_hsteps; exact wp_get_step hGet mGet (by simpa using htl) hk
  · c0_hsteps; simpa [he] using htl

local macro "sGet" hGet:ident mGet:ident v:ident h:ident : tactic =>
  `(tactic| (
    first | refine wp_get_step $hGet $mGet $h fun $v _ _ => ?_
          | refine wp_find_step $hGet $mGet $h fun $v _ _ => ?_
    clear $h:ident; rename_i $h:ident))

local macro "sPtr" hSc:ident mSc:ident _p:ident h:ident : tactic =>
  `(tactic| (
    refine wp_ptr_ret0 $hSc $mSc $h fun _ _ => ?_
    clear $h:ident; rename_i $h:ident))

local macro "sTag" hSc:ident mSc:ident hTag:ident mTag:ident _p:ident h:ident _t:term : tactic =>
  `(tactic| (
    refine wp_tag_ret0 $hSc $mSc $hTag $mTag $h fun _ _ => ?_
    clear $h:ident; rename_i $h:ident))

local macro "sU8Z" hU8:ident mU8:ident h:ident : tactic =>
  `(tactic| (
    refine wp_u8z_ret0 $hU8 $mU8 $h fun _ _ => ?_
    clear $h:ident; rename_i $h:ident))

local macro "sNz" hF:ident mF:ident h:ident : tactic =>
  `(tactic| (
    refine wp_nz_ret0 $hF $mF $h fun _ _ => ?_
    clear $h:ident; rename_i $h:ident))

local macro "sEq" _v:ident h:ident _c:term : tactic =>
  `(tactic| (
    refine wp_eq64_ret0 $h fun _ _ => ?_
    clear $h:ident; rename_i $h:ident))

local macro "sL1" hSc:ident mSc:ident hGet:ident mGet:ident _p:ident v:ident h:ident : tactic =>
  `(tactic| (
    refine wp_list1_ret0 $hSc $mSc $hGet $mGet $h fun $v _ _ => ?_
    clear $h:ident; rename_i $h:ident))

/-! ### 3a. `lk_sf_v2_env_has_canon_eq` (CPS Split: C0 → Induct → Ctor) -/

private def eqCpsCtor (SFind : Spec [i64, i64, i64] [i64]) (SSc STag : Spec [i64] [i32])
    (SGet : Spec [i64, i32] [i64]) (SU8 : Spec [i64, i32] [i32])
    (SS1 : Spec [i64, i64, i64, i64] [i32]) (SS2 : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (SPar : Spec [i64, i64, i64] [i32]) (SBvar : Spec [i64, i64] [i32])
    (SC1 : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (pool envRaw reflNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  cFind SFind pool envRaw reflNm (fun ci =>
    cTag SSc STag ci 6#32 Q0 (cGet SGet ci 0#32 fun rcv =>
      cPtr SSc rcv Q0 (cU8Z SU8 rcv 40#32 Q0 (cGet SGet rcv 1#32 fun rind =>
        cNz SS1 (rind, 3#64, 0x7145#64, 0#64, ()) Q0 (cGet SGet rcv 2#32 fun rcidx =>
          if rcidx = 1#64 then cGet SGet rcv 3#32 fun rnp =>
            if rnp = 5#64 then cGet SGet rcv 4#32 fun rnf =>
              if rnf = 1#64 then cGet SGet rcv 0#32 fun rcval =>
                cPtr SSc rcval Q0 (cGet SGet rcval 0#32 fun rcnm =>
                  cNz SS2 (rcnm, 3#64, 0x7145#64, 0#64, 5#64, 0x6C666572#64, ()) Q0
                    (cGet SGet rcval 1#32 fun rlps =>
                      cList1 SSc SGet rlps Q0 fun ru => cGet SGet rcval 2#32 fun rty =>
                        cTag SSc STag rty 7#32 Q0 (cGet SGet rty 1#32 fun rsu =>
                          cTag SSc STag rsu 3#32 Q0 (cGet SGet rsu 0#32 fun rlv =>
                            cNz SPar (pool, rlv, ru, ()) Q0 (cGet SGet rty 2#32 fun rb1 =>
                              cTag SSc STag rb1 7#32 Q0 (cGet SGet rb1 1#32 fun rd1 =>
                                cNz SBvar (rd1, 0#64, ()) Q0 (cGet SGet rb1 2#32 fun rret =>
                                  cTag SSc STag rret 5#32 Q0 (cGet SGet rret 1#32 fun ra0 =>
                                    cNz SBvar (ra0, 0#64, ()) Q0 (cGet SGet rret 0#32 fun e2 =>
                                      cTag SSc STag e2 5#32 Q0 (cGet SGet e2 1#32 fun ra1 =>
                                        cNz SBvar (ra1, 0#64, ()) Q0 (cGet SGet e2 0#32 fun e1 =>
                                          cTag SSc STag e1 5#32 Q0 (cGet SGet e1 1#32 fun ra2 =>
                                            cNz SBvar (ra2, 1#64, ()) Q0
                                              (cGet SGet e1 0#32 fun hd =>
                                                cCall SC1 (pool, hd, 3#64, 0x7145#64, 1#32, ru, ())
                                                  Q)))))))))))))
              else Q0
            else Q0
          else Q0))))) m

private def eqCpsInd (SFind : Spec [i64, i64, i64] [i64]) (SSc STag : Spec [i64] [i32])
    (SGet : Spec [i64, i32] [i64]) (SU8 : Spec [i64, i32] [i32])
    (SS1 : Spec [i64, i64, i64, i64] [i32]) (SS2 : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (SPar : Spec [i64, i64, i64] [i32]) (SBvar : Spec [i64, i64] [i32])
    (SS0 : Spec [i64] [i32]) (SC1 : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (pool envRaw eqNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  cFind SFind pool envRaw eqNm (fun ci =>
    cTag SSc STag ci 5#32 Q0 (cGet SGet ci 0#32 fun iv =>
      cPtr SSc iv Q0 (cU8Z SU8 iv 49#32 Q0 (cGet SGet iv 1#32 fun np =>
        if np = 5#64 then cGet SGet iv 2#32 fun ni =>
          if ni = 3#64 then cGet SGet iv 3#32 fun all =>
            cList1 SSc SGet all Q0 fun a0 =>
              cNz SS1 (a0, 3#64, 0x7145#64, 0#64, ()) Q0 (cGet SGet iv 4#32 fun ctors =>
                cList1 SSc SGet ctors Q0 fun reflNm =>
                  cNz SS2 (reflNm, 3#64, 0x7145#64, 0#64, 5#64, 0x6C666572#64, ()) Q0
                    (cGet SGet iv 0#32 fun cv =>
                      cPtr SSc cv Q0 (cGet SGet cv 0#32 fun cvnm =>
                        cNz SS1 (cvnm, 3#64, 0x7145#64, 0#64, ()) Q0
                          (cGet SGet cv 1#32 fun lps =>
                            cList1 SSc SGet lps Q0 fun uNm => cGet SGet cv 2#32 fun ty =>
                              cTag SSc STag ty 7#32 Q0 (cGet SGet ty 1#32 fun su =>
                                cTag SSc STag su 3#32 Q0 (cGet SGet su 0#32 fun lv =>
                                  cNz SPar (pool, lv, uNm, ()) Q0 (cGet SGet ty 2#32 fun b1 =>
                                    cTag SSc STag b1 7#32 Q0 (cGet SGet b1 1#32 fun d1 =>
                                      cNz SBvar (d1, 0#64, ()) Q0 (cGet SGet b1 2#32 fun b2 =>
                                        cTag SSc STag b2 7#32 Q0 (cGet SGet b2 1#32 fun d2 =>
                                          cNz SBvar (d2, 1#64, ()) Q0 (cGet SGet b2 2#32 fun r =>
                                            cNz SS0 (r, ()) Q0
                                              (eqCpsCtor SFind SSc STag SGet SU8 SS1 SS2 SPar SBvar
                                                SC1 pool envRaw reflNm Q))))))))))))
          else Q0
        else Q0)))) m

private theorem eq_cps_wp (Γ : Env)
    {SFind : Spec [i64, i64, i64] [i64]} {SSc STag : Spec [i64] [i32]}
    {SGet : Spec [i64, i32] [i64]} {SU8 : Spec [i64, i32] [i32]}
    {SS1 : Spec [i64, i64, i64, i64] [i32]} {SS2 : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {SPar : Spec [i64, i64, i64] [i32]} {SBvar : Spec [i64, i64] [i32]}
    {SS0 : Spec [i64] [i32]} {SC1 : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (mFind : SpecMono SFind) (mSc : SpecMono SSc) (mTag : SpecMono STag) (mGet : SpecMono SGet)
    (mU8 : SpecMono SU8) (mS1 : SpecMono SS1) (mS2 : SpecMono SS2) (mPar : SpecMono SPar)
    (mBvar : SpecMono SBvar) (mS0 : SpecMono SS0) (mC1 : SpecMono SC1)
    (hFind : Γ.Has "lk_sf_env_find_local" SFind) (hSc : Γ.Has "lk_is_scalar" SSc)
    (hTag : Γ.Has "lk_obj_tag" STag) (hGet : Γ.Has "lk_ctor_get" SGet)
    (hU8 : Γ.Has "lk_ctor_get_uint8" SU8) (hS1 : Γ.Has "lk_sc_name_is_str1" SS1)
    (hS2 : Γ.Has "lk_sc_name_is_str2" SS2) (hPar : Γ.Has "lk_sc_lvl_is_param" SPar)
    (hBvar : Γ.Has "lk_sc_expr_is_bvar" SBvar) (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" SS0)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" SC1)
    {pool envRaw eqNm : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : eqCpsInd SFind SSc STag SGet SU8 SS1 SS2 SPar SBvar SS0 SC1 pool envRaw eqNm Q m) :
    Func.wp Γ lk_sf_v2_env_has_canon_eq.body (pool, envRaw, eqNm, ()) m Q X := by
  dsimp [lk_sf_v2_env_has_canon_eq]; unfold Func.wp lk_sf_v2_env_has_canon_eq_body
  unfold eqCpsInd at h; extract_lets at h
  sGet hFind mFind ci h; sTag hSc mSc hTag mTag ci h 5#32; sGet hGet mGet iv h
  sPtr hSc mSc iv h; sU8Z hU8 mU8 h; sGet hGet mGet np h; sEq np h 5#64
  sGet hGet mGet ni h; sEq ni h 3#64; sGet hGet mGet all h; sL1 hSc mSc hGet mGet all a0 h
  sNz hS1 mS1 h; sGet hGet mGet ct h; sL1 hSc mSc hGet mGet ct reflNm h; sNz hS2 mS2 h
  sGet hGet mGet cv h; sPtr hSc mSc cv h; sGet hGet mGet cvnm h; sNz hS1 mS1 h
  sGet hGet mGet lps h; sL1 hSc mSc hGet mGet lps uNm h; sGet hGet mGet ty h
  sTag hSc mSc hTag mTag ty h 7#32; sGet hGet mGet su h; sTag hSc mSc hTag mTag su h 3#32
  sGet hGet mGet lv h; sNz hPar mPar h; sGet hGet mGet b1 h; sTag hSc mSc hTag mTag b1 h 7#32
  sGet hGet mGet d1 h; sNz hBvar mBvar h; sGet hGet mGet b2 h; sTag hSc mSc hTag mTag b2 h 7#32
  sGet hGet mGet d2 h; sNz hBvar mBvar h; sGet hGet mGet r0 h; sNz hS0 mS0 h
  unfold eqCpsCtor at h; extract_lets at h
  sGet hFind mFind rci h; sTag hSc mSc hTag mTag rci h 6#32; sGet hGet mGet rcv h
  sPtr hSc mSc rcv h; sU8Z hU8 mU8 h; sGet hGet mGet rind h; sNz hS1 mS1 h
  sGet hGet mGet rcidx h; sEq rcidx h 1#64; sGet hGet mGet rnp h; sEq rnp h 5#64
  sGet hGet mGet rnf h; sEq rnf h 1#64; sGet hGet mGet rcval h; sPtr hSc mSc rcval h
  sGet hGet mGet rcnm h; sNz hS2 mS2 h; sGet hGet mGet rlps h; sL1 hSc mSc hGet mGet rlps ru h
  sGet hGet mGet rty h; sTag hSc mSc hTag mTag rty h 7#32; sGet hGet mGet rsu h
  sTag hSc mSc hTag mTag rsu h 3#32; sGet hGet mGet rlv h; sNz hPar mPar h
  sGet hGet mGet rb1 h; sTag hSc mSc hTag mTag rb1 h 7#32; sGet hGet mGet rd1 h; sNz hBvar mBvar h
  sGet hGet mGet rret h; sTag hSc mSc hTag mTag rret h 5#32; sGet hGet mGet ra0 h; sNz hBvar mBvar h
  sGet hGet mGet e2 h; sTag hSc mSc hTag mTag e2 h 5#32; sGet hGet mGet ra1 h; sNz hBvar mBvar h
  sGet hGet mGet e1 h; sTag hSc mSc hTag mTag e1 h 5#32; sGet hGet mGet ra2 h; sNz hBvar mBvar h
  sGet hGet mGet hd h; c0_hcall hC1
  exact mC1 _ _ _ _ _ _ h fun ⟨r, ⟨⟩⟩ _ h => by c0_hsteps; exact h

private theorem eqCpsCtor_sound {rt pool envRaw reflP : BitVec 64} {st : DecodeSt} {roots : Bag}
    {d : LkDecodeEnvData} {R Robj : Mem 64 → Prop} {mO m : Mem 64} {Q : Post [i32]}
    (hEnv : sfSafeEnvInv st envRaw d) (hRo : LkDecodeObjsRo st.1 mO) (hM : (Eq mO ⋆ Robj) m)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hRefl : LiveNameIn st.1 reflP (lkStrName2 "Eq" "refl"))
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → ∃ rcv, LkEnvHasEntry st.1 d (lkStrName2 "Eq" "refl") (.ctorInfo rcv) ∧
        LkCtorIsCanonEqRefl rcv) → Q (r, ()) m) :
    eqCpsCtor lkSfEnvFindLocalSpec lkIsScalarSpec lkObjTagSpec lkCtorGetSpec lkCtorGetU8Spec
      lkScNameIsStr1SoundSpec lkScNameIsStr2SoundSpec lkScLvlIsParamSoundSpec
      lkScExprIsBvarSoundSpec lkScExprIsConst1LvlSoundSpec pool envRaw reflP Q m := by
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  unfold eqCpsCtor
  refine sfSafeEnv_find_local_sound_step hEnv hRefl hm fun rci hrci => ?_
  rcases hrci with rfl | ⟨rciV, hRciL, hRciE⟩
  · dsimp only [cTag, cPtr]; rw [ite_eq_left rfl]; exact hZ
  rcases ciNe6 hRciL with ⟨rTag, rcvp, hCrci, hRciC⟩
  refine cPtr_of_ctor hCrci (ro_ctor_tag hRo hCrci hM ?_)
  rcases hRciC with hne6 | ⟨rfl, ⟨rcval, rind, rcidx, rnp, rnf, riu⟩, rfl,
    rcvalp, rindp, rcidxp, rnpp, rnfp, hCrcv, hRcvalR, hRindR, hRcidxR, hRnpR, hRnfR⟩
  · rw [ite_eq_right hne6]; exact hZ
  rw [ite_eq_left rfl]; refine ro_ctor_get0 hRo hCrci hM (cPtr_of_ctor hCrcv ?_)
  refine u8Ctor hRo rfl hCrcv hM (fun _ => by rw [ite_eq_right (by decide)]; exact hZ)
    fun hRiu => ?_
  rw [ite_eq_left rfl]; refine ro_ctor_get1 hRo hCrcv hM ?_
  refine eS1 hRo hRindR hM (by rw [ite_eq_left rfl]; exact hZ) fun hRindOk => ?_
  rw [ite_eq_right (by decide)]; have hRindEq := nmEqIff.mp hRindOk
  refine ro_ctor_get2 hRo hCrcv hM ?_; dsimp only
  by_cases hRcidx : rcidxp = 1#64; rotate_left; · rw [ite_eq_right hRcidx]; exact hZ
  rw [ite_eq_left hRcidx]; have hRcidx0 := (nEq1 hRo hRcidxR).mp hRcidx
  refine ro_ctor_get3 hRo hCrcv hM ?_; dsimp only
  by_cases hRnp : rnpp = 5#64; rotate_left; · rw [ite_eq_right hRnp]; exact hZ
  rw [ite_eq_left hRnp]; have hRnp2 := (nEq5 hRo hRnpR).mp hRnp
  refine g4 hRo hCrcv hM ?_; dsimp only
  by_cases hRnf : rnfp = 1#64; rotate_left; · rw [ite_eq_right hRnf]; exact hZ
  rw [ite_eq_left hRnf]; have hRnf0 := (nEq1 hRo hRnfR).mp hRnf
  refine ro_ctor_get0 hRo hCrcv hM ?_
  rcases rcval with ⟨rcNm, rcLps, rcTy⟩
  rcases hRcvalR with ⟨rcnp, rclpp, rctyp, hCrcval, hRcNmR, hRcLpR, hRcTyR⟩
  refine cPtr_of_ctor hCrcval (ro_ctor_get0 hRo hCrcval hM ?_)
  refine eS2 hRo hRcNmR hM (by rw [ite_eq_left rfl]; exact hZ) fun hRcNmOk => ?_
  rw [ite_eq_right (by decide)]; have hRcNmEq := nmEqReflIff.mp hRcNmOk
  refine ro_ctor_get1 hRo hCrcval hM (cList1_names hRo hRcLpR hM hZ fun ru0 ru0p hLps hru0R => ?_)
  refine ro_ctor_get2 hRo hCrcval hM (cTag_forallE hRo hRcTyR hM hZ
    fun rn0 rsuV rb1V rbi0 _ _ _ hTyEq hCrty hrsu hrb1 => ?_)
  refine ro_ctor_get1 hRo hCrty hM (cTag_sort hRo hrsu hM hZ fun rlvV _ hSuEq hCrsu hrlv => ?_)
  refine ro_ctor_get0 hRo hCrsu hM (ePar hRo hrlv hru0R hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hLvEq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCrty hM (cTag_forallE hRo hrb1 hM hZ
    fun rn1 rd1V rretV rbi1 _ _ _ hB1Eq hCrb1 hrd1 hrret => ?_)
  refine ro_ctor_get1 hRo hCrb1 hM (eBvar hRo hrd1 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hD1Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCrb1 hM (cTag_app hRo hrret hM hZ
    fun e2V a0V _ _ hRetEq hCrret he2 ha0 => ?_)
  refine ro_ctor_get1 hRo hCrret hM (eBvar hRo ha0 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hA0Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get0 hRo hCrret hM (cTag_app hRo he2 hM hZ
    fun e1V a1V _ _ hE2Eq hCe2 he1 ha1 => ?_)
  refine ro_ctor_get1 hRo hCe2 hM (eBvar hRo ha1 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hA1Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get0 hRo hCe2 hM (cTag_app hRo he1 hM hZ
    fun hdV a2V _ _ hE1Eq hCe1 hhd ha2 => ?_)
  refine ro_ctor_get1 hRo hCe1 hM (eBvar hRo ha2 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hA2Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get0 hRo hCe1 hM (eC1Param hRo hhd hru0R hM fun r hr h1 => hQ r hr fun hr1 => ?_)
  rcases h1 hr1 with ⟨hNm', hHdEq, hhNm⟩; have hNmEq := nmEqIff.mp hhNm
  refine ⟨_, hRciE, hRiu, hRindEq, hRcidx0, hRnp2, hRnf0, hRcNmEq, ru0, rn0, rn1, rbi0, rbi1, hLps,
    ?_⟩
  rw [hTyEq, hSuEq, hLvEq, hB1Eq, hD1Eq, hRetEq, hA0Eq, hE2Eq, hA1Eq, hE1Eq, hA2Eq, hHdEq, hNmEq]
  rfl

private theorem eqCpsInd_sound {rt pool envRaw eqNmPtr : BitVec 64} {st : DecodeSt} {roots : Bag}
    {d : LkDecodeEnvData} {eqNm : LkName} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hEnv : sfSafeEnvInv st envRaw d) (hNm : LiveNameIn st.1 eqNmPtr eqNm)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → eqNm = lkStrName1 "Eq" ∧ LkEnvHasCanonEq st.1 d) → Q (r, ()) m) :
    eqCpsInd lkSfEnvFindLocalSpec lkIsScalarSpec lkObjTagSpec lkCtorGetSpec lkCtorGetU8Spec
      lkScNameIsStr1SoundSpec lkScNameIsStr2SoundSpec lkScLvlIsParamSoundSpec
      lkScExprIsBvarSoundSpec lkScExprIsSortZeroSoundSpec lkScExprIsConst1LvlSoundSpec
      pool envRaw eqNmPtr Q m := by
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  obtain ⟨mO, Robj, hRo, hM⟩ := env_ro_objs hm
  unfold eqCpsInd
  refine sfSafeEnv_find_local_sound_step hEnv hNm hm fun ci hci => ?_
  rcases hci with rfl | ⟨ciV, hCiL, hCiE⟩; · dsimp only [cTag, cPtr]; rw [ite_eq_left rfl]; exact hZ
  rcases ciNe5 hCiL with ⟨ciTag, ivp, hCci, hCiC⟩
  refine cPtr_of_ctor hCci (ro_ctor_tag hRo hCci hM ?_)
  rcases hCiC with hne5 | ⟨rfl, ⟨cv, np, ni, all, ctors, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩,
    rfl, hIrefl, cvp, npp, nip, ap, cp, nnp, hCiv, hCvR, hNpR, hNiR, hAllR, hCtR, _⟩
  · rw [ite_eq_right hne5]; exact hZ
  rw [ite_eq_left rfl]; refine ro_ctor_get0 hRo hCci hM (cPtr_of_ctor hCiv ?_)
  refine u8Ind hRo rfl rfl hCiv hM (fun _ => by rw [ite_eq_right (by decide)]; exact hZ)
    fun hIu => ?_
  rw [ite_eq_left rfl]; refine ro_ctor_get1 hRo hCiv hM ?_; dsimp only
  by_cases hNp : npp = 5#64; rotate_left; · rw [ite_eq_right hNp]; exact hZ
  rw [ite_eq_left hNp]; have hNp2 := (nEq5 hRo hNpR).mp hNp
  refine ro_ctor_get2 hRo hCiv hM ?_; dsimp only
  by_cases hNi : nip = 3#64; rotate_left; · rw [ite_eq_right hNi]; exact hZ
  rw [ite_eq_left hNi]; have hNi1 := (nEq3 hRo hNiR).mp hNi
  refine ro_ctor_get3 hRo hCiv hM (cList1_names hRo hAllR hM hZ fun a0 a0p hAll ha0R => ?_)
  refine eS1 hRo ha0R hM (by rw [ite_eq_left rfl]; exact hZ) fun ha0Ok => ?_
  rw [ite_eq_right (by decide)]; have ha0Nm := nmEqIff.mp ha0Ok
  refine g4 hRo hCiv hM (cList1_names hRo hCtR hM hZ fun c0 c0p hCt hc0R => ?_)
  refine eS2 hRo hc0R hM (by rw [ite_eq_left rfl]; exact hZ) fun hc0Ok => ?_
  rw [ite_eq_right (by decide)]; have hc0Nm := nmEqReflIff.mp hc0Ok
  refine ro_ctor_get0 hRo hCiv hM ?_
  rcases cv with ⟨cvNm, cvLps, cvTy⟩
  rcases hCvR with ⟨cvnp, cvlpp, cvtyp, hCcv, hCvNmR, hCvLpR, hCvTyR⟩
  refine cPtr_of_ctor hCcv (ro_ctor_get0 hRo hCcv hM ?_)
  refine eS1 hRo hCvNmR hM (by rw [ite_eq_left rfl]; exact hZ) fun hcvNmOk => ?_
  rw [ite_eq_right (by decide)]; have hcvNmEq := nmEqIff.mp hcvNmOk
  refine ro_ctor_get1 hRo hCcv hM (cList1_names hRo hCvLpR hM hZ fun u0 u0p hLps hu0R => ?_)
  refine ro_ctor_get2 hRo hCcv hM (cTag_forallE hRo hCvTyR hM hZ
    fun n0 suV b1V bi0 _ _ _ hTyEq hCty hsu hb1 => ?_)
  refine ro_ctor_get1 hRo hCty hM (cTag_sort hRo hsu hM hZ fun lvV _ hSuEq hCsu hlv => ?_)
  refine ro_ctor_get0 hRo hCsu hM (ePar hRo hlv hu0R hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hLvEq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCty hM (cTag_forallE hRo hb1 hM hZ
    fun n1 d1V b2V bi1 _ _ _ hB1Eq hCb1 hd1 hb2 => ?_)
  refine ro_ctor_get1 hRo hCb1 hM (eBvar hRo hd1 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hD1Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCb1 hM (cTag_forallE hRo hb2 hM hZ
    fun n2 d2V rV bi2 _ _ _ hB2Eq hCb2 hd2 hr => ?_)
  refine ro_ctor_get1 hRo hCb2 hM (eBvar hRo hd2 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hD2Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCb2 hM (eS0 hRo hr hM (by rw [ite_eq_left rfl]; exact hZ) fun hREq => ?_)
  rw [ite_eq_right (by decide)]
  have hEqNmEq : eqNm = lkStrName1 "Eq" := by
    obtain ⟨_, _, _, _, _, hcin⟩ := hCiE
    dsimp [LkConstInfo.name, LkConstInfo.toConstantVal] at hcin; rw [← hcin, hcvNmEq]
  have hInd : ∃ iv, LkEnvHasEntry st.1 d (lkStrName1 "Eq") (.inductInfo iv) ∧
      LkInductIsCanonEq iv :=
    ⟨_, hEqNmEq ▸ hCiE, hIu, hNp2, hNi1, by rw [hAll, ha0Nm], by rw [hCt, hc0Nm], hcvNmEq,
      u0, n0, n1, n2, bi0, bi1, bi2, hLps,
      by rw [hTyEq, hSuEq, hLvEq, hB1Eq, hD1Eq, hB2Eq, hD2Eq, hREq]; rfl⟩
  exact eqCpsCtor_sound hEnv hRo hM hm (hc0Nm ▸ hc0R) fun r hr hC =>
    hQ r hr fun hr1 => ⟨hEqNmEq, hInd, hC hr1⟩

/-- Total-safety & exact-soundness WP contract for `lk_sf_v2_env_has_canon_eq`. -/
@[expose] def lkSfV2EnvHasCanonEqSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, envRaw, eqNmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (st : DecodeSt) (roots : Bag) (d : LkDecodeEnvData) (eqNm : LkName)
      (R : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LiveNameIn st.1 eqNmPtr eqNm ∧
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → eqNm = lkStrName1 "Eq" ∧ LkEnvHasCanonEq st.1 d) → Q (r, ()) m

theorem lkSfV2EnvHasCanonEqSpec_mono : SpecMono lkSfV2EnvHasCanonEqSpec := by
  rintro ⟨pool, envRaw, eqNmPtr, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨rt, st, roots, d, eqNm, R, hEnv, hNm, hm, hQ⟩ himp
  exact ⟨rt, st, roots, d, eqNm, R, hEnv, hNm, hm, fun r hr hs => himp _ _ (hQ r hr hs)⟩

theorem lk_sf_v2_env_has_canon_eq_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" lkScLvlIsParamSoundSpec)
    (hBvar : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarSoundSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" lkScExprIsSortZeroSoundSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" lkScExprIsConst1LvlSoundSpec) :
    ∀ xs m Q X, lkSfV2EnvHasCanonEqSpec xs m Q X →
      Func.wp Γ lk_sf_v2_env_has_canon_eq.body xs m Q X :=
  fun ⟨_, _, _, ⟨⟩⟩ _ _ _ ⟨_, _, _, _, _, _, hEnv, hNm, hm, hQ⟩ =>
    eq_cps_wp Γ lkSfEnvFindLocalSpec_mono mono_sc mono_tag mono_get mono_u8 mono_s1 mono_s2
      mono_par mono_bvar mono_s0 mono_c1 hFind hSc hTag hGet hU8 hS1 hS2 hPar hBvar hS0 hC1
      (eqCpsInd_sound hEnv hNm hm hQ)

/-! ### 3b. `lk_sf_v2_env_has_canon_iff` (CPS Split: C0 → Induct → Ctor) -/

private def iffCpsCtor (SFind : Spec [i64, i64, i64] [i64]) (SSc STag : Spec [i64] [i32])
    (SGet : Spec [i64, i32] [i64]) (SU8 : Spec [i64, i32] [i32])
    (SS1 : Spec [i64, i64, i64, i64] [i32]) (SS2 : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (SBvar : Spec [i64, i64] [i32]) (SS0 : Spec [i64] [i32])
    (pool envRaw inNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  cFind SFind pool envRaw inNm (fun ci =>
    cTag SSc STag ci 6#32 Q0 (cGet SGet ci 0#32 fun icv =>
      cPtr SSc icv Q0 (cU8Z SU8 icv 40#32 Q0 (cGet SGet icv 1#32 fun iind =>
        cNz SS1 (iind, 4#64, 0x666649#64, 0#64, ()) Q0 (cGet SGet icv 2#32 fun icidx =>
          if icidx = 1#64 then cGet SGet icv 3#32 fun inp =>
            if inp = 5#64 then cGet SGet icv 4#32 fun inf =>
              if inf = 5#64 then cGet SGet icv 0#32 fun icval =>
                cPtr SSc icval Q0 (cGet SGet icval 0#32 fun icnm =>
                  cNz SS2 (icnm, 4#64, 0x666649#64, 0#64, 6#64, 0x6F72746E69#64, ()) Q0
                    (cGet SGet icval 1#32 fun ilps =>
                      if ilps = 1#64 then cGet SGet icval 2#32 fun rty =>
                        cTag SSc STag rty 7#32 Q0 (cGet SGet rty 1#32 fun rd0 =>
                          cNz SS0 (rd0, ()) Q0 (cGet SGet rty 2#32 fun rb1 =>
                            cTag SSc STag rb1 7#32 Q0 (cGet SGet rb1 1#32 fun rd1 =>
                              cNz SS0 (rd1, ()) Q0 (cGet SGet rb1 2#32 fun rb2 =>
                                cTag SSc STag rb2 7#32 Q0 (cGet SGet rb2 1#32 fun dmp =>
                                  cTag SSc STag dmp 7#32 Q0 (cGet SGet dmp 1#32 fun mp1 =>
                                    cNz SBvar (mp1, 1#64, ()) Q0 (cGet SGet dmp 2#32 fun mp2 =>
                                      cNz SBvar (mp2, 1#64, ()) Q0 (cGet SGet rb2 2#32 fun rb3 =>
                                        cTag SSc STag rb3 7#32 Q0 (cGet SGet rb3 1#32 fun dmpr =>
                                          cTag SSc STag dmpr 7#32 Q0
                                            (cGet SGet dmpr 1#32 fun mpr1 =>
                                              cNz SBvar (mpr1, 1#64, ()) Q0
                                                (cGet SGet dmpr 2#32 fun mpr2 =>
                                                  cNz SBvar (mpr2, 3#64, ()) Q0
                                                    (cGet SGet rb3 2#32 fun ret =>
                                                      cTag SSc STag ret 5#32 Q0
                                                        (cGet SGet ret 1#32 fun ra2 =>
                                                          cNz SBvar (ra2, 2#64, ()) Q0
                                                            (cGet SGet ret 0#32 fun e1 =>
                                                              cTag SSc STag e1 5#32 Q0
                                                                (cGet SGet e1 1#32 fun ra3 =>
                                                                  cNz SBvar (ra3, 3#64, ()) Q0
                                                                    (cGet SGet e1 0#32 fun hd =>
                                                                      cTag SSc STag hd 4#32 Q0
                                                                        (cGet SGet hd 1#32
                                                                          fun hus =>
                                                                          if hus = 1#64 then
                                                                            cGet SGet hd 0#32
                                                                              fun hnm =>
                                                                              cCall SS1
                                                                                (hnm, 4#64,
                                                                                  0x666649#64,
                                                                                  0#64, ()) Q
                                                                          else Q0)))))))))))))))))
                      else Q0))
              else Q0
            else Q0
          else Q0))))) m

private def iffCpsInd (SFind : Spec [i64, i64, i64] [i64]) (SSc STag : Spec [i64] [i32])
    (SGet : Spec [i64, i32] [i64]) (SU8 : Spec [i64, i32] [i32])
    (SS1 : Spec [i64, i64, i64, i64] [i32]) (SS2 : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (SBvar : Spec [i64, i64] [i32]) (SS0 : Spec [i64] [i32])
    (pool envRaw iffNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  cFind SFind pool envRaw iffNm (fun ci =>
    cTag SSc STag ci 5#32 Q0 (cGet SGet ci 0#32 fun iv =>
      cPtr SSc iv Q0 (cU8Z SU8 iv 49#32 Q0 (cGet SGet iv 1#32 fun np =>
        if np = 5#64 then cGet SGet iv 2#32 fun ni =>
          if ni = 1#64 then cGet SGet iv 3#32 fun all =>
            cList1 SSc SGet all Q0 fun a0 =>
              cNz SS1 (a0, 4#64, 0x666649#64, 0#64, ()) Q0 (cGet SGet iv 4#32 fun ctors =>
                cList1 SSc SGet ctors Q0 fun inNm =>
                  cNz SS2 (inNm, 4#64, 0x666649#64, 0#64, 6#64, 0x6F72746E69#64, ()) Q0
                    (cGet SGet iv 0#32 fun cv =>
                      cPtr SSc cv Q0 (cGet SGet cv 0#32 fun cvnm =>
                        cNz SS1 (cvnm, 4#64, 0x666649#64, 0#64, ()) Q0
                          (cGet SGet cv 1#32 fun lps =>
                            if lps = 1#64 then cGet SGet cv 2#32 fun ty =>
                              cTag SSc STag ty 7#32 Q0 (cGet SGet ty 1#32 fun d0 =>
                                cNz SS0 (d0, ()) Q0 (cGet SGet ty 2#32 fun b1 =>
                                  cTag SSc STag b1 7#32 Q0 (cGet SGet b1 1#32 fun d1 =>
                                    cNz SS0 (d1, ()) Q0 (cGet SGet b1 2#32 fun r =>
                                      cNz SS0 (r, ()) Q0
                                        (iffCpsCtor SFind SSc STag SGet SU8 SS1 SS2 SBvar SS0
                                          pool envRaw inNm Q)))))
                            else Q0))))
          else Q0
        else Q0)))) m

private theorem iff_cps_wp (Γ : Env)
    {SFind : Spec [i64, i64, i64] [i64]} {SSc STag : Spec [i64] [i32]}
    {SGet : Spec [i64, i32] [i64]} {SU8 : Spec [i64, i32] [i32]}
    {SS1 : Spec [i64, i64, i64, i64] [i32]} {SS2 : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {SBvar : Spec [i64, i64] [i32]} {SS0 : Spec [i64] [i32]}
    (mFind : SpecMono SFind) (mSc : SpecMono SSc) (mTag : SpecMono STag) (mGet : SpecMono SGet)
    (mU8 : SpecMono SU8) (mS1 : SpecMono SS1) (mS2 : SpecMono SS2)
    (mBvar : SpecMono SBvar) (mS0 : SpecMono SS0)
    (hFind : Γ.Has "lk_sf_env_find_local" SFind) (hSc : Γ.Has "lk_is_scalar" SSc)
    (hTag : Γ.Has "lk_obj_tag" STag) (hGet : Γ.Has "lk_ctor_get" SGet)
    (hU8 : Γ.Has "lk_ctor_get_uint8" SU8) (hS1 : Γ.Has "lk_sc_name_is_str1" SS1)
    (hS2 : Γ.Has "lk_sc_name_is_str2" SS2) (hBvar : Γ.Has "lk_sc_expr_is_bvar" SBvar)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" SS0)
    {pool envRaw iffNm : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : iffCpsInd SFind SSc STag SGet SU8 SS1 SS2 SBvar SS0 pool envRaw iffNm Q m) :
    Func.wp Γ lk_sf_v2_env_has_canon_iff.body (pool, envRaw, iffNm, ()) m Q X := by
  dsimp [lk_sf_v2_env_has_canon_iff]; unfold Func.wp lk_sf_v2_env_has_canon_iff_body
  unfold iffCpsInd at h; extract_lets at h
  sGet hFind mFind ci h; sTag hSc mSc hTag mTag ci h 5#32; sGet hGet mGet iv h
  sPtr hSc mSc iv h; sU8Z hU8 mU8 h; sGet hGet mGet np h; sEq np h 5#64
  sGet hGet mGet ni h; sEq ni h 1#64; sGet hGet mGet all h; sL1 hSc mSc hGet mGet all a0 h
  sNz hS1 mS1 h; sGet hGet mGet ct h; sL1 hSc mSc hGet mGet ct inNm h; sNz hS2 mS2 h
  sGet hGet mGet cv h; sPtr hSc mSc cv h; sGet hGet mGet cvnm h; sNz hS1 mS1 h
  sGet hGet mGet lps h; sEq lps h 1#64; sGet hGet mGet ty h
  sTag hSc mSc hTag mTag ty h 7#32; sGet hGet mGet d0 h; sNz hS0 mS0 h
  sGet hGet mGet b1 h; sTag hSc mSc hTag mTag b1 h 7#32; sGet hGet mGet d1 h; sNz hS0 mS0 h
  sGet hGet mGet r0 h; sNz hS0 mS0 h; unfold iffCpsCtor at h; extract_lets at h
  sGet hFind mFind ici h; sTag hSc mSc hTag mTag ici h 6#32; sGet hGet mGet icv h
  sPtr hSc mSc icv h; sU8Z hU8 mU8 h; sGet hGet mGet iind h; sNz hS1 mS1 h
  sGet hGet mGet icidx h; sEq icidx h 1#64; sGet hGet mGet inp h; sEq inp h 5#64
  sGet hGet mGet inf h; sEq inf h 5#64; sGet hGet mGet icval h; sPtr hSc mSc icval h
  sGet hGet mGet icnm h; sNz hS2 mS2 h; sGet hGet mGet ilps h; sEq ilps h 1#64
  sGet hGet mGet rty h; sTag hSc mSc hTag mTag rty h 7#32; sGet hGet mGet rd0 h; sNz hS0 mS0 h
  sGet hGet mGet rb1 h; sTag hSc mSc hTag mTag rb1 h 7#32; sGet hGet mGet rd1 h; sNz hS0 mS0 h
  sGet hGet mGet rb2 h; sTag hSc mSc hTag mTag rb2 h 7#32; sGet hGet mGet dmp h
  sTag hSc mSc hTag mTag dmp h 7#32; sGet hGet mGet mp1 h; sNz hBvar mBvar h
  sGet hGet mGet mp2 h; sNz hBvar mBvar h; sGet hGet mGet rb3 h; sTag hSc mSc hTag mTag rb3 h 7#32
  sGet hGet mGet dmpr h; sTag hSc mSc hTag mTag dmpr h 7#32
  sGet hGet mGet mpr1 h; sNz hBvar mBvar h
  sGet hGet mGet mpr2 h; sNz hBvar mBvar h; sGet hGet mGet ret h; sTag hSc mSc hTag mTag ret h 5#32
  sGet hGet mGet ra2 h; sNz hBvar mBvar h; sGet hGet mGet e1 h; sTag hSc mSc hTag mTag e1 h 5#32
  sGet hGet mGet ra3 h; sNz hBvar mBvar h; sGet hGet mGet hd h; sTag hSc mSc hTag mTag hd h 4#32
  sGet hGet mGet hus h; sEq hus h 1#64; sGet hGet mGet hnm h
  c0_hcall hS1; exact mS1 _ _ _ _ _ _ h fun ⟨r, ⟨⟩⟩ _ h => by c0_hsteps; exact h

private theorem iffCpsCtor_sound {rt pool envRaw inP : BitVec 64} {st : DecodeSt} {roots : Bag}
    {d : LkDecodeEnvData} {R Robj : Mem 64 → Prop} {mO m : Mem 64} {Q : Post [i32]}
    (hEnv : sfSafeEnvInv st envRaw d) (hRo : LkDecodeObjsRo st.1 mO) (hM : (Eq mO ⋆ Robj) m)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hIn : LiveNameIn st.1 inP (lkStrName2 "Iff" "intro"))
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → ∃ icv, LkEnvHasEntry st.1 d (lkStrName2 "Iff" "intro") (.ctorInfo icv) ∧
        LkCtorIsCanonIffIntro icv) → Q (r, ()) m) :
    iffCpsCtor lkSfEnvFindLocalSpec lkIsScalarSpec lkObjTagSpec lkCtorGetSpec lkCtorGetU8Spec
      lkScNameIsStr1SoundSpec lkScNameIsStr2SoundSpec lkScExprIsBvarSoundSpec
      lkScExprIsSortZeroSoundSpec pool envRaw inP Q m := by
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  unfold iffCpsCtor
  refine sfSafeEnv_find_local_sound_step hEnv hIn hm fun ici hici => ?_
  rcases hici with rfl | ⟨iciV, hIciL, hIciE⟩
  · dsimp only [cTag, cPtr]; rw [ite_eq_left rfl]; exact hZ
  rcases ciNe6 hIciL with ⟨iTag, icvp, hCici, hIciC⟩
  refine cPtr_of_ctor hCici (ro_ctor_tag hRo hCici hM ?_)
  rcases hIciC with hne6 | ⟨rfl, ⟨icval, iind, icidx, inp, inf, iiu⟩, rfl,
    icvalp, iindp, icidxp, inpp, infp, hCicv, hIcvalR, hIindR, hIcidxR, hInpR, hInfR⟩
  · rw [ite_eq_right hne6]; exact hZ
  rw [ite_eq_left rfl]; refine ro_ctor_get0 hRo hCici hM (cPtr_of_ctor hCicv ?_)
  refine u8Ctor hRo rfl hCicv hM (fun _ => by rw [ite_eq_right (by decide)]; exact hZ)
    fun hIiu => ?_
  rw [ite_eq_left rfl]; refine ro_ctor_get1 hRo hCicv hM ?_
  refine eS1 hRo hIindR hM (by rw [ite_eq_left rfl]; exact hZ) fun hIindOk => ?_
  rw [ite_eq_right (by decide)]; have hIindEq := nmIffIff.mp hIindOk
  refine ro_ctor_get2 hRo hCicv hM ?_; dsimp only
  by_cases hIcidx : icidxp = 1#64; rotate_left; · rw [ite_eq_right hIcidx]; exact hZ
  rw [ite_eq_left hIcidx]; have hIcidx0 := (nEq1 hRo hIcidxR).mp hIcidx
  refine ro_ctor_get3 hRo hCicv hM ?_; dsimp only
  by_cases hInp : inpp = 5#64; rotate_left; · rw [ite_eq_right hInp]; exact hZ
  rw [ite_eq_left hInp]; have hInp2 := (nEq5 hRo hInpR).mp hInp
  refine g4 hRo hCicv hM ?_; dsimp only
  by_cases hInf : infp = 5#64; rotate_left; · rw [ite_eq_right hInf]; exact hZ
  rw [ite_eq_left hInf]; have hInf2 := (nEq5 hRo hInfR).mp hInf
  refine ro_ctor_get0 hRo hCicv hM ?_
  rcases icval with ⟨icNm, icLps, icTy⟩
  rcases hIcvalR with ⟨icnp, iclpp, ictyp, hCicval, hIcNmR, hIcLpR, hIcTyR⟩
  refine cPtr_of_ctor hCicval (ro_ctor_get0 hRo hCicval hM ?_)
  refine eS2 hRo hIcNmR hM (by rw [ite_eq_left rfl]; exact hZ) fun hIcNmOk => ?_
  rw [ite_eq_right (by decide)]; have hIcNmEq := nmIffIntroIff.mp hIcNmOk
  refine ro_ctor_get1 hRo hCicval hM ?_; dsimp only
  by_cases hLpN : iclpp = 1#64; rotate_left; · rw [ite_eq_right hLpN]; exact hZ
  rw [ite_eq_left hLpN]; have hLpEq := (lNilIff hIcLpR).mp hLpN
  refine ro_ctor_get2 hRo hCicval hM (cTag_forallE hRo hIcTyR hM hZ
    fun in0 id0V ib1V ibi0 _ _ _ hTyEq hCity hid0 hib1 => ?_)
  refine ro_ctor_get1 hRo hCity hM (eS0 hRo hid0 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hD0Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCity hM (cTag_forallE hRo hib1 hM hZ
    fun in1 id1V ib2V ibi1 _ _ _ hB1Eq hCib1 hid1 hib2 => ?_)
  refine ro_ctor_get1 hRo hCib1 hM (eS0 hRo hid1 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hD1Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCib1 hM (cTag_forallE hRo hib2 hM hZ
    fun in2 mpV ib3V ibi2 _ _ _ hB2Eq hCib2 hmp hib3 => ?_)
  refine ro_ctor_get1 hRo hCib2 hM (cTag_forallE hRo hmp hM hZ
    fun in2a mp1V mp2V ibi2a _ _ _ hMpEq hCmp hmp1 hmp2 => ?_)
  refine ro_ctor_get1 hRo hCmp hM (eBvar hRo hmp1 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hMp1Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCmp hM (eBvar hRo hmp2 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hMp2Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCib2 hM (cTag_forallE hRo hib3 hM hZ
    fun in3 mprV retV ibi3 _ _ _ hB3Eq hCib3 hmpr hret => ?_)
  refine ro_ctor_get1 hRo hCib3 hM (cTag_forallE hRo hmpr hM hZ
    fun in3a mpr1V mpr2V ibi3a _ _ _ hMprEq hCmpr hmpr1 hmpr2 => ?_)
  refine ro_ctor_get1 hRo hCmpr hM (eBvar hRo hmpr1 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hMpr1Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCmpr hM (eBvar hRo hmpr2 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hMpr2Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCib3 hM (cTag_app hRo hret hM hZ
    fun e1V a2V _ _ hRetEq hCret he1 ha2 => ?_)
  refine ro_ctor_get1 hRo hCret hM (eBvar hRo ha2 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hA2Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get0 hRo hCret hM (cTag_app hRo he1 hM hZ
    fun hdV a3V _ _ hE1Eq hCe1 hhd ha3 => ?_)
  refine ro_ctor_get1 hRo hCe1 hM (eBvar hRo ha3 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hA3Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get0 hRo hCe1 hM (cTag_const hRo hhd hM hZ
    fun hNm hUs _ hUsp hHdEq hChd hhNmR hhUsR => ?_)
  refine ro_ctor_get1 hRo hChd hM ?_; dsimp only
  by_cases hUsN : hUsp = 1#64; rotate_left; · rw [ite_eq_right hUsN]; exact hZ
  rw [ite_eq_left hUsN]; have hUsEq := (lNilIff hhUsR).mp hUsN
  refine ro_ctor_get0 hRo hChd hM (eS1 hRo hhNmR hM hZ fun hhOk => ?_)
  have hNmEq := nmIffIff.mp hhOk
  refine hQ 1#32 (Or.inr rfl) fun _ => ⟨_, hIciE, hIiu, hIindEq, hIcidx0, hInp2, hInf2,
    hIcNmEq, hLpEq, in0, in1, in2, in2a, in3, in3a, ibi0, ibi1, ibi2, ibi2a, ibi3, ibi3a, ?_⟩
  rw [hTyEq, hD0Eq, hB1Eq, hD1Eq, hB2Eq, hMpEq, hMp1Eq, hMp2Eq, hB3Eq, hMprEq, hMpr1Eq, hMpr2Eq,
    hRetEq, hA2Eq, hE1Eq, hA3Eq, hHdEq, hUsEq, hNmEq]; rfl

private theorem iffCpsInd_sound {rt pool envRaw iffNmPtr : BitVec 64} {st : DecodeSt} {roots : Bag}
    {d : LkDecodeEnvData} {iffNm : LkName} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hEnv : sfSafeEnvInv st envRaw d) (hNm : LiveNameIn st.1 iffNmPtr iffNm)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → iffNm = lkStrName1 "Iff" ∧ LkEnvHasCanonIff st.1 d) → Q (r, ()) m) :
    iffCpsInd lkSfEnvFindLocalSpec lkIsScalarSpec lkObjTagSpec lkCtorGetSpec lkCtorGetU8Spec
      lkScNameIsStr1SoundSpec lkScNameIsStr2SoundSpec lkScExprIsBvarSoundSpec
      lkScExprIsSortZeroSoundSpec pool envRaw iffNmPtr Q m := by
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  obtain ⟨mO, Robj, hRo, hM⟩ := env_ro_objs hm
  unfold iffCpsInd
  refine sfSafeEnv_find_local_sound_step hEnv hNm hm fun ci hci => ?_
  rcases hci with rfl | ⟨ciV, hCiL, hCiE⟩; · dsimp only [cTag, cPtr]; rw [ite_eq_left rfl]; exact hZ
  rcases ciNe5 hCiL with ⟨ciTag, ivp, hCci, hCiC⟩
  refine cPtr_of_ctor hCci (ro_ctor_tag hRo hCci hM ?_)
  rcases hCiC with hne5 | ⟨rfl, ⟨cv, np, ni, all, ctors, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩,
    rfl, hIrefl, cvp, npp, nip, ap, cp, nnp, hCiv, hCvR, hNpR, hNiR, hAllR, hCtR, _⟩
  · rw [ite_eq_right hne5]; exact hZ
  rw [ite_eq_left rfl]; refine ro_ctor_get0 hRo hCci hM (cPtr_of_ctor hCiv ?_)
  refine u8Ind hRo rfl rfl hCiv hM (fun _ => by rw [ite_eq_right (by decide)]; exact hZ)
    fun hIu => ?_
  rw [ite_eq_left rfl]; refine ro_ctor_get1 hRo hCiv hM ?_; dsimp only
  by_cases hNp : npp = 5#64; rotate_left; · rw [ite_eq_right hNp]; exact hZ
  rw [ite_eq_left hNp]; have hNp2 := (nEq5 hRo hNpR).mp hNp
  refine ro_ctor_get2 hRo hCiv hM ?_; dsimp only
  by_cases hNi : nip = 1#64; rotate_left; · rw [ite_eq_right hNi]; exact hZ
  rw [ite_eq_left hNi]; have hNi0 := (nEq1 hRo hNiR).mp hNi
  refine ro_ctor_get3 hRo hCiv hM (cList1_names hRo hAllR hM hZ fun a0 a0p hAll ha0R => ?_)
  refine eS1 hRo ha0R hM (by rw [ite_eq_left rfl]; exact hZ) fun ha0Ok => ?_
  rw [ite_eq_right (by decide)]; have ha0Nm := nmIffIff.mp ha0Ok
  refine g4 hRo hCiv hM (cList1_names hRo hCtR hM hZ fun c0 c0p hCt hc0R => ?_)
  refine eS2 hRo hc0R hM (by rw [ite_eq_left rfl]; exact hZ) fun hc0Ok => ?_
  rw [ite_eq_right (by decide)]; have hc0Nm := nmIffIntroIff.mp hc0Ok
  refine ro_ctor_get0 hRo hCiv hM ?_
  rcases cv with ⟨cvNm, cvLps, cvTy⟩
  rcases hCvR with ⟨cvnp, cvlpp, cvtyp, hCcv, hCvNmR, hCvLpR, hCvTyR⟩
  refine cPtr_of_ctor hCcv (ro_ctor_get0 hRo hCcv hM ?_)
  refine eS1 hRo hCvNmR hM (by rw [ite_eq_left rfl]; exact hZ) fun hcvNmOk => ?_
  rw [ite_eq_right (by decide)]; have hcvNmEq := nmIffIff.mp hcvNmOk
  refine ro_ctor_get1 hRo hCcv hM ?_; dsimp only
  by_cases hLpN : cvlpp = 1#64; rotate_left; · rw [ite_eq_right hLpN]; exact hZ
  rw [ite_eq_left hLpN]; have hLpEq := (lNilIff hCvLpR).mp hLpN
  refine ro_ctor_get2 hRo hCcv hM (cTag_forallE hRo hCvTyR hM hZ
    fun n0 d0V b1V bi0 _ _ _ hTyEq hCty hd0 hb1 => ?_)
  refine ro_ctor_get1 hRo hCty hM (eS0 hRo hd0 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hD0Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCty hM (cTag_forallE hRo hb1 hM hZ
    fun n1 d1V rV bi1 _ _ _ hB1Eq hCb1 hd1 hr => ?_)
  refine ro_ctor_get1 hRo hCb1 hM (eS0 hRo hd1 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hD1Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCb1 hM (eS0 hRo hr hM (by rw [ite_eq_left rfl]; exact hZ) fun hREq => ?_)
  rw [ite_eq_right (by decide)]
  have hIffNmEq : iffNm = lkStrName1 "Iff" := by
    obtain ⟨_, _, _, _, _, hcin⟩ := hCiE
    dsimp [LkConstInfo.name, LkConstInfo.toConstantVal] at hcin; rw [← hcin, hcvNmEq]
  have hInd : ∃ iv, LkEnvHasEntry st.1 d (lkStrName1 "Iff") (.inductInfo iv) ∧
      LkInductIsCanonIff iv :=
    ⟨_, hIffNmEq ▸ hCiE, hIu, hNp2, hNi0, by rw [hAll, ha0Nm], by rw [hCt, hc0Nm], hcvNmEq,
      hLpEq, n0, n1, bi0, bi1, by rw [hTyEq, hD0Eq, hB1Eq, hD1Eq, hREq]⟩
  exact iffCpsCtor_sound hEnv hRo hM hm (hc0Nm ▸ hc0R) fun r hr hC =>
    hQ r hr fun hr1 => ⟨hIffNmEq, hInd, hC hr1⟩

/-- Total-safety & exact-soundness WP contract for `lk_sf_v2_env_has_canon_iff`. -/
@[expose] def lkSfV2EnvHasCanonIffSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, envRaw, iffNmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (st : DecodeSt) (roots : Bag) (d : LkDecodeEnvData) (iffNm : LkName)
      (R : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LiveNameIn st.1 iffNmPtr iffNm ∧
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → iffNm = lkStrName1 "Iff" ∧ LkEnvHasCanonIff st.1 d) → Q (r, ()) m

theorem lkSfV2EnvHasCanonIffSpec_mono : SpecMono lkSfV2EnvHasCanonIffSpec := by
  rintro ⟨pool, envRaw, iffNmPtr, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨rt, st, roots, d, iffNm, R, hEnv, hNm, hm, hQ⟩ himp
  exact ⟨rt, st, roots, d, iffNm, R, hEnv, hNm, hm, fun r hr hs => himp _ _ (hQ r hr hs)⟩

theorem lk_sf_v2_env_has_canon_iff_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    (hBvar : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarSoundSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" lkScExprIsSortZeroSoundSpec) :
    ∀ xs m Q X, lkSfV2EnvHasCanonIffSpec xs m Q X →
      Func.wp Γ lk_sf_v2_env_has_canon_iff.body xs m Q X :=
  fun ⟨_, _, _, ⟨⟩⟩ _ _ _ ⟨_, _, _, _, _, _, hEnv, hNm, hm, hQ⟩ =>
    iff_cps_wp Γ lkSfEnvFindLocalSpec_mono mono_sc mono_tag mono_get mono_u8 mono_s1 mono_s2
      mono_bvar mono_s0 hFind hSc hTag hGet hU8 hS1 hS2 hBvar hS0
      (iffCpsInd_sound hEnv hNm hm hQ)

/-! ### 3c. `lk_sf_v2_env_has_canon_nonempty` (CPS Split) & `quot_types` -/

private def neCpsCtor (SFind : Spec [i64, i64, i64] [i64]) (SSc STag : Spec [i64] [i32])
    (SGet : Spec [i64, i32] [i64]) (SU8 : Spec [i64, i32] [i32])
    (SS1 : Spec [i64, i64, i64, i64] [i32]) (SS2 : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (SPar : Spec [i64, i64, i64] [i32]) (SBvar : Spec [i64, i64] [i32])
    (SC1 : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (pool envRaw inNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  cFind SFind pool envRaw inNm (fun ci =>
    cTag SSc STag ci 6#32 Q0 (cGet SGet ci 0#32 fun icv =>
      cPtr SSc icv Q0 (cU8Z SU8 icv 40#32 Q0 (cGet SGet icv 1#32 fun iind =>
        cNz SS1 (iind, 9#64, 0x7974706D656E6F4E#64, 0#64, ()) Q0 (cGet SGet icv 2#32 fun icidx =>
          if icidx = 1#64 then cGet SGet icv 3#32 fun inp =>
            if inp = 3#64 then cGet SGet icv 4#32 fun inf =>
              if inf = 3#64 then cGet SGet icv 0#32 fun icv0 =>
                cPtr SSc icv0 Q0 (cGet SGet icv0 0#32 fun cn =>
                  cNz SS2 (cn, 9#64, 0x7974706D656E6F4E#64, 0#64, 6#64, 0x6F72746E69#64, ()) Q0
                    (cGet SGet icv0 1#32 fun rlps =>
                      cList1 SSc SGet rlps Q0 fun ru => cGet SGet icv0 2#32 fun rty =>
                        cTag SSc STag rty 7#32 Q0 (cGet SGet rty 1#32 fun rsu =>
                          cTag SSc STag rsu 3#32 Q0 (cGet SGet rsu 0#32 fun rlv =>
                            cNz SPar (pool, rlv, ru, ()) Q0 (cGet SGet rty 2#32 fun rb1 =>
                              cTag SSc STag rb1 7#32 Q0 (cGet SGet rb1 1#32 fun rd1 =>
                                cNz SBvar (rd1, 0#64, ()) Q0 (cGet SGet rb1 2#32 fun rret =>
                                  cTag SSc STag rret 5#32 Q0 (cGet SGet rret 1#32 fun ra1 =>
                                    cNz SBvar (ra1, 1#64, ()) Q0 (cGet SGet rret 0#32 fun hd =>
                                      cCall SC1 (pool, hd, 9#64, 0x7974706D656E6F4E#64, 1#32, ru,
                                        ()) Q)))))))))
              else Q0
            else Q0
          else Q0))))) m

private def neCps (SFind : Spec [i64, i64, i64] [i64]) (SSc STag : Spec [i64] [i32])
    (SGet : Spec [i64, i32] [i64]) (SU8 : Spec [i64, i32] [i32])
    (SS1 : Spec [i64, i64, i64, i64] [i32]) (SS2 : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (SPar : Spec [i64, i64, i64] [i32]) (SBvar : Spec [i64, i64] [i32])
    (SS0 : Spec [i64] [i32]) (SC1 : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (pool envRaw neNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  cFind SFind pool envRaw neNm (fun ci =>
    cTag SSc STag ci 5#32 Q0 (cGet SGet ci 0#32 fun iv =>
      cPtr SSc iv Q0 (cU8Z SU8 iv 49#32 Q0 (cGet SGet iv 1#32 fun np =>
        if np = 3#64 then cGet SGet iv 2#32 fun ni =>
          if ni = 1#64 then cGet SGet iv 3#32 fun all =>
            cList1 SSc SGet all Q0 fun a0 =>
              cNz SS1 (a0, 9#64, 0x7974706D656E6F4E#64, 0#64, ()) Q0 (cGet SGet iv 4#32 fun ct =>
                cList1 SSc SGet ct Q0 fun inNm =>
                  cNz SS2 (inNm, 9#64, 0x7974706D656E6F4E#64, 0#64, 6#64, 0x6F72746E69#64, ()) Q0
                    (cGet SGet iv 0#32 fun cv =>
                      cPtr SSc cv Q0 (cGet SGet cv 0#32 fun cvnm =>
                        cNz SS1 (cvnm, 9#64, 0x7974706D656E6F4E#64, 0#64, ()) Q0
                          (cGet SGet cv 1#32 fun lps =>
                            cList1 SSc SGet lps Q0 fun uNm => cGet SGet cv 2#32 fun ty =>
                              cTag SSc STag ty 7#32 Q0 (cGet SGet ty 1#32 fun su =>
                                cTag SSc STag su 3#32 Q0 (cGet SGet su 0#32 fun lv =>
                                  cNz SPar (pool, lv, uNm, ()) Q0 (cGet SGet ty 2#32 fun r =>
                                    cNz SS0 (r, ()) Q0
                                      (neCpsCtor SFind SSc STag SGet SU8 SS1 SS2 SPar SBvar SC1
                                        pool envRaw inNm Q))))))))
          else Q0
        else Q0)))) m

private theorem ne_cps_wp (Γ : Env)
    {SFind : Spec [i64, i64, i64] [i64]} {SSc STag : Spec [i64] [i32]}
    {SGet : Spec [i64, i32] [i64]} {SU8 : Spec [i64, i32] [i32]}
    {SS1 : Spec [i64, i64, i64, i64] [i32]} {SS2 : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {SPar : Spec [i64, i64, i64] [i32]} {SBvar : Spec [i64, i64] [i32]}
    {SS0 : Spec [i64] [i32]} {SC1 : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (mFind : SpecMono SFind) (mSc : SpecMono SSc) (mTag : SpecMono STag) (mGet : SpecMono SGet)
    (mU8 : SpecMono SU8) (mS1 : SpecMono SS1) (mS2 : SpecMono SS2) (mPar : SpecMono SPar)
    (mBvar : SpecMono SBvar) (mS0 : SpecMono SS0) (mC1 : SpecMono SC1)
    (hFind : Γ.Has "lk_sf_env_find_local" SFind) (hSc : Γ.Has "lk_is_scalar" SSc)
    (hTag : Γ.Has "lk_obj_tag" STag) (hGet : Γ.Has "lk_ctor_get" SGet)
    (hU8 : Γ.Has "lk_ctor_get_uint8" SU8) (hS1 : Γ.Has "lk_sc_name_is_str1" SS1)
    (hS2 : Γ.Has "lk_sc_name_is_str2" SS2) (hPar : Γ.Has "lk_sc_lvl_is_param" SPar)
    (hBvar : Γ.Has "lk_sc_expr_is_bvar" SBvar) (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" SS0)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" SC1)
    {pool envRaw neNm : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : neCps SFind SSc STag SGet SU8 SS1 SS2 SPar SBvar SS0 SC1 pool envRaw neNm Q m) :
    Func.wp Γ lk_sf_v2_env_has_canon_nonempty.body (pool, envRaw, neNm, ()) m Q X := by
  dsimp [lk_sf_v2_env_has_canon_nonempty]; unfold Func.wp lk_sf_v2_env_has_canon_nonempty_body
  unfold neCps at h; extract_lets at h
  sGet hFind mFind ci h; sTag hSc mSc hTag mTag ci h 5#32; sGet hGet mGet iv h
  sPtr hSc mSc iv h; sU8Z hU8 mU8 h; sGet hGet mGet np h; sEq np h 3#64
  sGet hGet mGet ni h; sEq ni h 1#64; sGet hGet mGet all h; sL1 hSc mSc hGet mGet all a0 h
  sNz hS1 mS1 h; sGet hGet mGet ct h; sL1 hSc mSc hGet mGet ct inNm h; sNz hS2 mS2 h
  sGet hGet mGet cv h; sPtr hSc mSc cv h; sGet hGet mGet cvnm h; sNz hS1 mS1 h
  sGet hGet mGet lps h; sL1 hSc mSc hGet mGet lps uNm h; sGet hGet mGet ty h
  sTag hSc mSc hTag mTag ty h 7#32; sGet hGet mGet su h; sTag hSc mSc hTag mTag su h 3#32
  sGet hGet mGet lv h; sNz hPar mPar h; sGet hGet mGet r0 h; sNz hS0 mS0 h
  unfold neCpsCtor at h; extract_lets at h
  sGet hFind mFind ici h; sTag hSc mSc hTag mTag ici h 6#32; sGet hGet mGet icv h
  sPtr hSc mSc icv h; sU8Z hU8 mU8 h; sGet hGet mGet iind h; sNz hS1 mS1 h
  sGet hGet mGet icidx h; sEq icidx h 1#64; sGet hGet mGet inp h; sEq inp h 3#64
  sGet hGet mGet inf h; sEq inf h 3#64; sGet hGet mGet icv0 h; sPtr hSc mSc icv0 h
  sGet hGet mGet cn h; sNz hS2 mS2 h; sGet hGet mGet rlps h; sL1 hSc mSc hGet mGet rlps ru h
  sGet hGet mGet rty h; sTag hSc mSc hTag mTag rty h 7#32; sGet hGet mGet rsu h
  sTag hSc mSc hTag mTag rsu h 3#32; sGet hGet mGet rlv h; sNz hPar mPar h
  sGet hGet mGet rb1 h; sTag hSc mSc hTag mTag rb1 h 7#32; sGet hGet mGet rd1 h; sNz hBvar mBvar h
  sGet hGet mGet rret h; sTag hSc mSc hTag mTag rret h 5#32; sGet hGet mGet ra1 h; sNz hBvar mBvar h
  sGet hGet mGet hd h; c0_hcall hC1
  exact mC1 _ _ _ _ _ _ h fun ⟨r, ⟨⟩⟩ _ h => by c0_hsteps; exact h

/-- Total-safety & exact-soundness WP contract for `lk_sf_v2_env_has_canon_nonempty`. -/
@[expose] def lkSfV2EnvHasCanonNonemptySpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, envRaw, neNmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (st : DecodeSt) (roots : Bag) (d : LkDecodeEnvData) (neNm : LkName)
      (R : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LiveNameIn st.1 neNmPtr neNm ∧
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → neNm = lkStrName1 "Nonempty" ∧ LkEnvHasCanonNonempty st.1 d) → Q (r, ()) m

theorem lkSfV2EnvHasCanonNonemptySpec_mono : SpecMono lkSfV2EnvHasCanonNonemptySpec := by
  rintro ⟨pool, envRaw, neNmPtr, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨rt, st, roots, d, neNm, R, hEnv, hNm, hm, hQ⟩ himp
  exact ⟨rt, st, roots, d, neNm, R, hEnv, hNm, hm, fun r hr hs => himp _ _ (hQ r hr hs)⟩

theorem lk_sf_v2_env_has_canon_nonempty_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" lkScLvlIsParamSoundSpec)
    (hBvar : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarSoundSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" lkScExprIsSortZeroSoundSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" lkScExprIsConst1LvlSoundSpec) :
    ∀ xs m Q X, lkSfV2EnvHasCanonNonemptySpec xs m Q X →
      Func.wp Γ lk_sf_v2_env_has_canon_nonempty.body xs m Q X := by
  rintro ⟨pool, envRaw, neNmPtr, ⟨⟩⟩ m Q X ⟨rt, st, roots, d, neNm, R, hEnv, hNm, hm, hQ⟩
  refine ne_cps_wp Γ lkSfEnvFindLocalSpec_mono mono_sc mono_tag mono_get mono_u8 mono_s1 mono_s2
    mono_par mono_bvar mono_s0 mono_c1 hFind hSc hTag hGet hU8 hS1 hS2 hPar hBvar hS0 hC1 ?_
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  obtain ⟨mO, Robj, hRo, hM⟩ := env_ro_objs hm
  unfold neCps
  refine sfSafeEnv_find_local_sound_step hEnv hNm hm fun ci hci => ?_
  rcases hci with rfl | ⟨ciV, hCiL, hCiE⟩; · dsimp only [cTag, cPtr]; rw [ite_eq_left rfl]; exact hZ
  rcases ciNe5 hCiL with ⟨ciTag, ivp, hCci, hCiC⟩
  refine cPtr_of_ctor hCci (ro_ctor_tag hRo hCci hM ?_)
  rcases hCiC with hne5 | ⟨rfl, ⟨cv, np, ni, all, ctors, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩,
    rfl, hIrefl, cvp, npp, nip, ap, cp, nnp, hCiv, hCvR, hNpR, hNiR, hAllR, hCtR, _⟩
  · rw [ite_eq_right hne5]; exact hZ
  rw [ite_eq_left rfl]; refine ro_ctor_get0 hRo hCci hM (cPtr_of_ctor hCiv ?_)
  refine u8Ind hRo rfl rfl hCiv hM (fun _ => by rw [ite_eq_right (by decide)]; exact hZ)
    fun hIu => ?_
  rw [ite_eq_left rfl]; refine ro_ctor_get1 hRo hCiv hM ?_; dsimp only
  by_cases hNp : npp = 3#64; rotate_left; · rw [ite_eq_right hNp]; exact hZ
  rw [ite_eq_left hNp]; have hNp1 := (nEq3 hRo hNpR).mp hNp
  refine ro_ctor_get2 hRo hCiv hM ?_; dsimp only
  by_cases hNi : nip = 1#64; rotate_left; · rw [ite_eq_right hNi]; exact hZ
  rw [ite_eq_left hNi]; have hNi0 := (nEq1 hRo hNiR).mp hNi
  refine ro_ctor_get3 hRo hCiv hM (cList1_names hRo hAllR hM hZ fun a0 a0p hAll ha0R => ?_)
  refine eS1 hRo ha0R hM (by rw [ite_eq_left rfl]; exact hZ) fun ha0Ok => ?_
  rw [ite_eq_right (by decide)]; have ha0Nm := nmNeIff.mp ha0Ok
  refine g4 hRo hCiv hM (cList1_names hRo hCtR hM hZ fun c0 c0p hCt hc0R => ?_)
  refine eS2 hRo hc0R hM (by rw [ite_eq_left rfl]; exact hZ) fun hc0Ok => ?_
  rw [ite_eq_right (by decide)]; have hc0Nm := nmNeIntroIff.mp hc0Ok
  refine ro_ctor_get0 hRo hCiv hM ?_
  rcases cv with ⟨cvNm, cvLps, cvTy⟩
  rcases hCvR with ⟨cvnp, cvlpp, cvtyp, hCcv, hCvNmR, hCvLpR, hCvTyR⟩
  refine cPtr_of_ctor hCcv (ro_ctor_get0 hRo hCcv hM ?_)
  refine eS1 hRo hCvNmR hM (by rw [ite_eq_left rfl]; exact hZ) fun hcvNmOk => ?_
  rw [ite_eq_right (by decide)]; have hcvNmEq := nmNeIff.mp hcvNmOk
  refine ro_ctor_get1 hRo hCcv hM (cList1_names hRo hCvLpR hM hZ fun u0 u0p hLps hu0R => ?_)
  refine ro_ctor_get2 hRo hCcv hM (cTag_forallE hRo hCvTyR hM hZ
    fun n0 suV rV bi0 _ _ _ hTyEq hCty hsu hr => ?_)
  refine ro_ctor_get1 hRo hCty hM (cTag_sort hRo hsu hM hZ fun lvV _ hSuEq hCsu hlv => ?_)
  refine ro_ctor_get0 hRo hCsu hM (ePar hRo hlv hu0R hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hLvEq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCty hM (eS0 hRo hr hM (by rw [ite_eq_left rfl]; exact hZ) fun hREq => ?_)
  rw [ite_eq_right (by decide)]
  have hNeNmEq : neNm = lkStrName1 "Nonempty" := by
    obtain ⟨_, _, _, _, _, hcin⟩ := hCiE
    dsimp [LkConstInfo.name, LkConstInfo.toConstantVal] at hcin; rw [← hcin, hcvNmEq]
  have hInd : ∃ iv, LkEnvHasEntry st.1 d (lkStrName1 "Nonempty") (.inductInfo iv) ∧
      LkInductIsCanonNonempty iv :=
    ⟨_, hNeNmEq ▸ hCiE, hIu, hNp1, hNi0, by rw [hAll, ha0Nm], by rw [hCt, hc0Nm], hcvNmEq,
      u0, n0, bi0, hLps, by rw [hTyEq, hSuEq, hLvEq, hREq]⟩
  unfold neCpsCtor
  refine sfSafeEnv_find_local_sound_step hEnv (hc0Nm ▸ hc0R) hm fun ici hici => ?_
  rcases hici with rfl | ⟨iciV, hIciL, hIciE⟩
  · dsimp only [cTag, cPtr]; rw [ite_eq_left rfl]; exact hZ
  rcases ciNe6 hIciL with ⟨iTag, icvp, hCici, hIciC⟩
  refine cPtr_of_ctor hCici (ro_ctor_tag hRo hCici hM ?_)
  rcases hIciC with hne6 | ⟨rfl, ⟨icval, iind, icidx, inp, inf, iiu⟩, rfl,
    icvalp, iindp, icidxp, inpp, infp, hCicv, hIcvalR, hIindR, hIcidxR, hInpR, hInfR⟩
  · rw [ite_eq_right hne6]; exact hZ
  rw [ite_eq_left rfl]; refine ro_ctor_get0 hRo hCici hM (cPtr_of_ctor hCicv ?_)
  refine u8Ctor hRo rfl hCicv hM (fun _ => by rw [ite_eq_right (by decide)]; exact hZ)
    fun hIiu => ?_
  rw [ite_eq_left rfl]; refine ro_ctor_get1 hRo hCicv hM ?_
  refine eS1 hRo hIindR hM (by rw [ite_eq_left rfl]; exact hZ) fun hIindOk => ?_
  rw [ite_eq_right (by decide)]; have hIindEq := nmNeIff.mp hIindOk
  refine ro_ctor_get2 hRo hCicv hM ?_; dsimp only
  by_cases hIcidx : icidxp = 1#64; rotate_left; · rw [ite_eq_right hIcidx]; exact hZ
  rw [ite_eq_left hIcidx]; have hIcidx0 := (nEq1 hRo hIcidxR).mp hIcidx
  refine ro_ctor_get3 hRo hCicv hM ?_; dsimp only
  by_cases hInp : inpp = 3#64; rotate_left; · rw [ite_eq_right hInp]; exact hZ
  rw [ite_eq_left hInp]; have hInp1 := (nEq3 hRo hInpR).mp hInp
  refine g4 hRo hCicv hM ?_; dsimp only
  by_cases hInf : infp = 3#64; rotate_left; · rw [ite_eq_right hInf]; exact hZ
  rw [ite_eq_left hInf]; have hInf1 := (nEq3 hRo hInfR).mp hInf
  refine ro_ctor_get0 hRo hCicv hM ?_
  rcases icval with ⟨icNm, icLps, icTy⟩
  rcases hIcvalR with ⟨icnp, iclpp, ictyp, hCicval, hIcNmR, hIcLpR, hIcTyR⟩
  refine cPtr_of_ctor hCicval (ro_ctor_get0 hRo hCicval hM ?_)
  refine eS2 hRo hIcNmR hM (by rw [ite_eq_left rfl]; exact hZ) fun hIcNmOk => ?_
  rw [ite_eq_right (by decide)]; have hIcNmEq := nmNeIntroIff.mp hIcNmOk
  refine ro_ctor_get1 hRo hCicval hM (cList1_names hRo hIcLpR hM hZ fun ru0 ru0p hRLps hru0R => ?_)
  refine ro_ctor_get2 hRo hCicval hM (cTag_forallE hRo hIcTyR hM hZ
    fun rn0 rsuV rb1V rbi0 _ _ _ hRTyEq hCrty hrsu hrb1 => ?_)
  refine ro_ctor_get1 hRo hCrty hM (cTag_sort hRo hrsu hM hZ fun rlvV _ hRSuEq hCrsu hrlv => ?_)
  refine ro_ctor_get0 hRo hCrsu hM (ePar hRo hrlv hru0R hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hRLvEq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCrty hM (cTag_forallE hRo hrb1 hM hZ
    fun rn1 rd1V rretV rbi1 _ _ _ hRB1Eq hCrb1 hrd1 hrret => ?_)
  refine ro_ctor_get1 hRo hCrb1 hM (eBvar hRo hrd1 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hRD1Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get2 hRo hCrb1 hM (cTag_app hRo hrret hM hZ
    fun hdV a1V _ _ hRRetEq hCrret hhd ha1 => ?_)
  refine ro_ctor_get1 hRo hCrret hM (eBvar hRo ha1 hM (by rw [ite_eq_left rfl]; exact hZ)
    fun hRA1Eq => ?_)
  rw [ite_eq_right (by decide)]
  refine ro_ctor_get0 hRo hCrret hM (eC1Param hRo hhd hru0R hM fun r hr h1 => hQ r hr fun hr1 => ?_)
  rcases h1 hr1 with ⟨hNm', hHdEq, hhNm⟩; have hNmEq := nmNeIff.mp hhNm
  refine ⟨hNeNmEq, hInd, _, hIciE, hIiu, hIindEq, hIcidx0, hInp1, hInf1, hIcNmEq,
    ru0, rn0, rn1, rbi0, rbi1, hRLps, ?_⟩
  rw [hRTyEq, hRSuEq, hRLvEq, hRB1Eq, hRD1Eq, hRRetEq, hRA1Eq, hHdEq, hNmEq]; rfl

/-- Total-safety & exact-soundness WP contract for `lk_sf_v2_env_has_canon_quot_types`. -/
@[expose] def lkSfV2EnvHasCanonQuotTypesSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_pool, envRaw, qNmPtr, mNmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (st : DecodeSt) (roots : Bag) (d : LkDecodeEnvData) (qNm mNm : LkName)
      (R : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LiveNameIn st.1 qNmPtr qNm ∧ LiveNameIn st.1 mNmPtr mNm ∧
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → LkEnvHasCanonQuotTypes st.1 d qNm mNm) → Q (r, ()) m

theorem lkSfV2EnvHasCanonQuotTypesSpec_mono : SpecMono lkSfV2EnvHasCanonQuotTypesSpec := by
  rintro ⟨pool, envRaw, qNmPtr, mNmPtr, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨rt, st, roots, d, qNm, mNm, R, hEnv, hQnm, hMnm, hm, hQ⟩ himp
  exact ⟨rt, st, roots, d, qNm, mNm, R, hEnv, hQnm, hMnm, hm,
    fun r hr hs => himp _ _ (hQ r hr hs)⟩

theorem lk_sf_v2_env_has_canon_quot_types_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkSfV2EnvHasCanonQuotTypesSpec xs m Q X →
      Func.wp Γ lk_sf_v2_env_has_canon_quot_types.body xs m Q X := by
  dsimp [lk_sf_v2_env_has_canon_quot_types]
  rintro ⟨pool, envRaw, qNmPtr, mNmPtr, ⟨⟩⟩ m Q X
    ⟨rt, st, roots, d, qNm, mNm, R, hEnv, hQnm, hMnm, hm, hQ⟩
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  obtain ⟨mO, Robj, hRo, hM⟩ := env_ro_objs hm
  unfold Func.wp lk_sf_v2_env_has_canon_quot_types_body
  c0_hsteps; c0_hcall hFind
  refine sfSafeEnv_find_local_sound_step hEnv hQnm hm (fun qci hqci => ?_)
  rcases hqci with rfl | ⟨qciV, hQciL, hQciE⟩; · c0_hsteps; exact hZ
  rcases ciNe4 hQciL with ⟨qTag, qvp, hCqci, hQciC⟩; obtain ⟨hqne, hqns⟩ := cNe hCqci
  c0_hsteps; c0_hcall hSc; refine eScF hqns ?_
  c0_hsteps; c0_hcall hTag; refine ro_ctor_tag hRo hCqci hM ?_
  rcases hQciC with hne4 | ⟨rfl, qv, rfl, hQvR⟩; · c0_hsteps; exact hZ
  c0_hsteps; c0_hcall hGet; refine ro_ctor_get0 hRo hCqci hM ?_
  rcases qv with ⟨qcv, qk⟩; rcases hQvR with ⟨qcvp, hCqv, _⟩; obtain ⟨hqvne, hqvns⟩ := cNe hCqv
  c0_hsteps; c0_hcall hSc; refine eScF hqvns ?_
  c0_hsteps; c0_hcall hU8; refine u8Quot hRo hCqv hM ?_
  by_cases hQk : qk = .type; rotate_left
  · have hQkNe := mt (qkEq0 qk).mp hQk; c0_hsteps; exact hZ
  rw [(qkEq0 qk).mpr hQk]; c0_hsteps
  c0_hcall hFind; refine sfSafeEnv_find_local_sound_step hEnv hMnm hm (fun mci hmci => ?_)
  rcases hmci with rfl | ⟨mciV, hMciL, hMciE⟩; · c0_hsteps; exact hZ
  rcases ciNe4 hMciL with ⟨mTag, mvp, hCmci, hMciC⟩; obtain ⟨hmne, hmns⟩ := cNe hCmci
  c0_hsteps; c0_hcall hSc; refine eScF hmns ?_
  c0_hsteps; c0_hcall hTag; refine ro_ctor_tag hRo hCmci hM ?_
  rcases hMciC with hne4m | ⟨rfl, mv, rfl, hMvR⟩; · c0_hsteps; exact hZ
  c0_hsteps; c0_hcall hGet; refine ro_ctor_get0 hRo hCmci hM ?_
  rcases mv with ⟨mcv, mk⟩; rcases hMvR with ⟨mcvp, hCmv, _⟩; obtain ⟨hmvne, hmvns⟩ := cNe hCmv
  c0_hsteps; c0_hcall hSc; refine eScF hmvns ?_
  c0_hsteps; c0_hcall hU8; refine u8Quot hRo hCmv hM ?_
  by_cases hMk : mk = .ctor; rotate_left
  · have hMkNe := mt (qkEq1 mk).mp hMk; c0_hsteps; exact hZ
  rw [(qkEq1 mk).mpr hMk]; c0_hsteps
  exact hQ 1#32 (Or.inr rfl) (fun _ => ⟨⟨_, hQciE, hQk⟩, ⟨_, hMciE, hMk⟩⟩)

end

#assert_std3 LkEnvHasEntry
#assert_std3 LkInductIsCanonEq
#assert_std3 LkCtorIsCanonEqRefl
#assert_std3 LkEnvHasCanonEq
#assert_std3 LkInductIsCanonIff
#assert_std3 LkCtorIsCanonIffIntro
#assert_std3 LkEnvHasCanonIff
#assert_std3 LkInductIsCanonNonempty
#assert_std3 LkCtorIsCanonNonemptyIntro
#assert_std3 LkEnvHasCanonNonempty
#assert_std3 LkEnvHasCanonQuotTypes
#assert_std3 sfSafeEnv_find_local_sound_step
#assert_std3 lkSfV2EnvHasCanonEqSpec
#assert_std3 lkSfV2EnvHasCanonEqSpec_mono
#assert_std3 lk_sf_v2_env_has_canon_eq_wp
#assert_std3 lkSfV2EnvHasCanonIffSpec
#assert_std3 lkSfV2EnvHasCanonIffSpec_mono
#assert_std3 lk_sf_v2_env_has_canon_iff_wp
#assert_std3 lkSfV2EnvHasCanonNonemptySpec
#assert_std3 lkSfV2EnvHasCanonNonemptySpec_mono
#assert_std3 lk_sf_v2_env_has_canon_nonempty_wp
#assert_std3 lkSfV2EnvHasCanonQuotTypesSpec
#assert_std3 lkSfV2EnvHasCanonQuotTypesSpec_mono
#assert_std3 lk_sf_v2_env_has_canon_quot_types_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpEnv
