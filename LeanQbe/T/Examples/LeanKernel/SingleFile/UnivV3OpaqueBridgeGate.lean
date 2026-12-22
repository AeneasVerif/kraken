/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3SafeOpaqueWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Stage-3 Safe-Opaque `<= std3` Gate Bridge (`lk_sf_v3o_check_std3_decl`)

Arch-free compiled-C++0 FrameCalc WP and soundness bridge for
`KernelV3Opaque.lk_sf_v3o_check_std3_decl` (`MR 151`), connecting it directly to `MR 144`'s
`UnivV3SafeOpaqueWp.LkDeclStd3GateV3Ok` with total memory safety (`XPost := False`, `0` leaks)
and `<= std3` axioms.

- For `.opaqueDecl ov`, `lk_sf_v3o_check_std3_decl` executes read-only (`0` leaks, `m' = m`) and
  returns `1#32` **if and only if** `LkSafeOpaqueGateCoreOk ov`: `ov.isUnsafe = false`,
  `LkNameNotStdQuot`, and `name ∉ {"Eq", "Iff", "Nonempty", "False"}` (`0#32` otherwise).
- For all other `6` `LkDecl` kinds, it delegates verbatim to `lk_sf_v2_check_std3_decl` (enforcing
  `LkDeclStd3GateOk`, rejecting non-`std3` axioms, unsafe/partial defs, `Quot*`-shadowing names, and
  unsafe inductives).
- Composed with `LkDeclGuardOk maxDepth d` (established immediately prior by
  `lk_sf_v3_decl_depth_no_mdata`, which enforces `M = 0` and depth `≤ maxDepth`), acceptance
  (`rc = 1#32`) yields **`LkDeclStd3GateV3Ok maxDepth st.1 envD d`** (`MR 144`)!
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeGate

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Abstract Core.Spec Core.ProofsTwoZone Core.ProofsCoreAlgCommon
open Env.Spec Env.Decl Env.ProofsDecl Env.ProofsEnv Env.ProofsUpstreamBase Env.Std3CleanCacheC0
open Accel.Hook.ProofGateSpec TypeChecker.EngineWpFullCic TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.Spec
open SingleFile.Wp SingleFile.KernelV3Opaque SingleFile.UnivHeapDen SingleFile.UnivCanonAxiomsWpBase
open SingleFile.UnivDecodeSpec SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeBridgeWpBase
open SingleFile.UnivArenaTotalSafetyWpBase SingleFile.UnivAddDeclLeafTotalSafeBase
open SingleFile.UnivModeVTotalSafeRo SingleFile.UnivLeafUpdQuotSafeUpdRo
open SingleFile.UnivDeclStepTotalSafeBase SingleFile.UnivDeclStepTotalSafeEnvBase
open SingleFile.UnivV2Std3GateWpBase SingleFile.UnivV2Std3GateWpSc SingleFile.UnivV2Std3GateWpEnv
open SingleFile.UnivV2Std3GateWpTop SingleFile.UnivV3SafeOpaqueWp
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m => let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then throwError "UnivV3OpaqueBridgeGate leaked arch imports: {arch.toList}"

public section

/-! ## 1. Exact Gate Predicate & `LkDeclStd3GateV3Ok` Equivalence -/

/-- Exact runtime safety/non-shadowing conjuncts checked by `lk_sf_v3o_check_std3_decl` on
`LK_DECL_OPAQUE`: `isUnsafe = false`, non-`Quot*`, and name not in `{"Eq", "Iff", "Nonempty",
"False"}`. -/
@[expose] def LkSafeOpaqueGateCoreOk (ov : LkOpaqueVal) : Prop :=
  ov.isUnsafe = false ∧ LkNameNotStdQuot ov.toConstantVal.name ∧
  ov.toConstantVal.name ≠ lkStrName1 "Eq" ∧ ov.toConstantVal.name ≠ lkStrName1 "Iff" ∧
  ov.toConstantVal.name ≠ lkStrName1 "Nonempty" ∧ ov.toConstantVal.name ≠ lkStrName1 "False"

/-- Core Stage-3 gate predicate enforced directly by `lk_sf_v3o_check_std3_decl`:
`LkSafeOpaqueGateCoreOk` on `.opaqueDecl`, and `LkDeclStd3GateOk` on all other `6` kinds. -/
@[expose] def LkDeclStd3GateV3CoreOk (H : LkHeapMap) (envD : LkDecodeEnvData) : LkDecl → Prop
  | .opaqueDecl ov => LkSafeOpaqueGateCoreOk ov
  | d => LkDeclStd3GateOk H envD d

/-- Combining `LkDeclStd3GateV3CoreOk` with `LkDeclGuardOk maxDepth d` (the `M = 0` depth guard)
is logically equivalent to `MR 144`'s `LkDeclStd3GateV3Ok maxDepth`. -/
theorem lkDeclStd3GateV3CoreOk_with_guard_iff {maxDepth : Nat} {H : LkHeapMap}
    {envD : LkDecodeEnvData} {d : LkDecl} (hG : LkDeclGuardOk maxDepth d) :
    LkDeclStd3GateV3CoreOk H envD d ↔ LkDeclStd3GateV3Ok maxDepth H envD d := by
  cases d with
  | opaqueDecl ov =>
    constructor
    · rintro ⟨hU, hQ, hEq, hIff, hNe, hF⟩
      exact ⟨hU, hQ, hEq, hIff, hNe, hF, hG⟩
    · rintro ⟨hU, hQ, hEq, hIff, hNe, hF, _⟩
      exact ⟨hU, hQ, hEq, hIff, hNe, hF⟩
  | axDecl _ | defnDecl _ | thmDecl _ | quotDecl | mutualDefnDecl _ | inductDecl _ _ _ _ =>
    exact Iff.rfl

/-- Exact CPS contract for compiled `KernelV3Opaque.lk_sf_v3o_check_std3_decl`:
total-memory-safe (`∀ X`), `0` leaks, read-only on all non-quot decls (including `.opaqueDecl`),
sound with respect to `LkDeclStd3GateV3CoreOk`, and exact (`rc = 1#32 ↔ LkSafeOpaqueGateCoreOk`)
on `.opaqueDecl`. -/
@[expose] def lkSfV3oCheckStd3DeclSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, envRaw, decl, ()) m Q _ =>
    if rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64 then Q (0#32, ()) m
    else
      ∃ (st : DecodeSt) (roots : Bag) (envD : LkDecodeEnvData) (d : LkDecl)
        (R : Mem 64 → Prop),
        sfSafeEnvInv st envRaw envD ∧ LiveDeclIn st.1 decl d ∧
        (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envRaw ⋆ R) m ∧
        ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
          (rc = 0#32 ∨ rc = 1#32 ∨ rc = 2#32) →
          (d ≠ .quotDecl → rc ≠ 2#32 ∧ st' = st ∧ extra = bagEmpty ∧ m' = m) →
          lkDecodeModel.PreservesRoots st st' (bagAdd envD.bag roots) →
          LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envD.bag roots q)) st.1 st'.1 →
          sfSafeEnvInv st' envRaw envD →
          (rc = 1#32 →
            LkDeclStd3GateV3CoreOk st.1 envD d ∧ LkDeclStd3GateV3CoreOk st'.1 envD d) →
          (∀ ov, d = .opaqueDecl ov → (rc = 1#32 ↔ LkSafeOpaqueGateCoreOk ov)) →
          (lkDecodeModel.inv rt st' (bagAdd extra (bagAdd envD.bag roots)) ⋆
            envD.mem st' envRaw ⋆ R) m' →
          Q (rc, ()) m'

/-- Monotonicity of `lkSfV3oCheckStd3DeclSpec`. -/
theorem lkSfV3oCheckStd3DeclSpec_mono : SpecMono lkSfV3oCheckStd3DeclSpec := by
  rintro ⟨rt, pool, envRaw, decl, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfV3oCheckStd3DeclSpec] at h ⊢
  by_cases hbad : rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left hbad] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hbad] at h ⊢
    rcases h with ⟨st, roots, envD, d, R, hEnv, hDecl, hm, hQ⟩
    exact ⟨st, roots, envD, d, R, hEnv, hDecl, hm, fun rc st' ex m' h1 h2 h3 h4 h5 h6 h7 h8 =>
      hi _ _ (hQ rc st' ex m' h1 h2 h3 h4 h5 h6 h7 h8)⟩

/-! ## 2. Packed-Byte & Read-Only Heap Helpers -/

private theorem sc_pb_false :
    packedBytes (6 : BitVec 64).toNat 0x00000065736C6146 0 =
      "False".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

private theorem nm_eq_iff {nm : LkName} :
    roNameIsStr1Pure (lkNameToRo nm) (3 : BitVec 64) (0x0000000000007145 : BitVec 64)
      (0 : BitVec 64) = true ↔ nm = lkStrName1 "Eq" :=
  sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_eq

private theorem nm_iff_iff {nm : LkName} :
    roNameIsStr1Pure (lkNameToRo nm) (4 : BitVec 64) (0x0000000000666649 : BitVec 64)
      (0 : BitVec 64) = true ↔ nm = lkStrName1 "Iff" :=
  sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_iff

private theorem nm_nonempty_iff {nm : LkName} :
    roNameIsStr1Pure (lkNameToRo nm) (9 : BitVec 64) (0x7974706D656E6F4E : BitVec 64)
      (0 : BitVec 64) = true ↔ nm = lkStrName1 "Nonempty" :=
  sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_nonempty

private theorem nm_false_iff {nm : LkName} :
    roNameIsStr1Pure (lkNameToRo nm) (6 : BitVec 64) (0x00000065736C6146 : BitVec 64)
      (0 : BitVec 64) = true ↔ nm = lkStrName1 "False" :=
  sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_false

private theorem ro_scalar_u8_opaque_unsafe {H : LkHeapMap} {mObj m : Mem 64}
    {p cvp vp ap : BitVec 64} {isu : Bool} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p 0 [cvp, vp, ap] [if isu then 1 else 0])
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (if isu then 1#32 else 0#32, ()) m) :
    lkScalarU8GetSpec 24 (p, ()) m Q X := by
  have hu8 : lkCtorGetU8Spec (p, 24#32, ()) m Q X := by
    refine ro_ctor_get_u8 hRo hC hm 0 (by simp) (by simp) (by simp) ?_
    cases isu <;> exact hQ
  rcases hu8 with ⟨v, Rf, hmf, hQf⟩
  have haddr : p + 8#64 + (24#32 : BitVec 32).setWidth 64 = p + BitVec.ofNat 64 (8 + 24) := by
    rw [BitVec.add_assoc]; congr 1
  exact ⟨v, Rf, by rwa [haddr] at hmf, hQf⟩

private theorem env_ro_objs_v3 {rt envRaw : BitVec 64} {st : DecodeSt} {roots : Bag}
    {envD : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envRaw ⋆ R) m) :
    ∃ mObj Robj, LkDecodeObjsRo st.1 mObj ∧ (Eq mObj ⋆ Robj) m := by
  obtain ⟨_, mObj, hRo, _, _, _, hmSp, _⟩ := lkDecodeInv_split_mObj (by framecalc using hm :
    (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ (envD.mem st envRaw ⋆ R)) m)
  exact ⟨mObj, _, hRo, by framecalc using hmSp⟩

private theorem liveCtor_ne0_ns {H : LkHeapMap} {p : BitVec 64} {t : Nat}
    {os : List (BitVec 64)} {sc : List UInt8}
    (hC : LkTwoZoneCtor H LkPersistMap.empty p t os sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false := by
  obtain ⟨h0, hns, _⟩ := liveCtor_extract_lt hC
  exact ⟨h0, hns⟩

local macro "v3RoGet" hGet:ident lem:ident hRo:ident hC:ident hM:ident : tactic =>
  `(tactic| (apply wp_call_of_spec; apply $hGet; dsimp only [vals, Arg.val]
             refine $lem $hRo $hC $hM ?_))

local macro "v3RoScF" hSc:ident hNs:ident : tactic =>
  `(tactic| (c0_hsteps; apply wp_call_of_spec; apply $hSc
             dsimp only [vals, Arg.val, lkIsScalarSpec]
             rw [ite_eq_right (by simp [$hNs:ident])]; c0_hsteps))

/-! ## 3. Compiled FrameCalc WP for `KernelV3Opaque.lk_sf_v3o_check_std3_decl` -/

/-- Complete compiled FrameCalc WP for `KernelV3Opaque.lk_sf_v3o_check_std3_decl`:
proves total memory safety (`∀ X`, including `X := fun _ _ _ _ => False`), `0` leaks, and exact
`LkDeclStd3GateV3CoreOk` semantics across all `7` `LkDecl` constructors. -/
theorem lk_sf_v3o_check_std3_decl_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hOpqU : Γ.Has "lk_opaque_val_is_unsafe" (lkScalarU8GetSpec 24))
    (hQTag : Γ.Has "lk_sc_std_quot_tag" lkScStdQuotTagSoundSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hV2 : Γ.Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec) :
    ∀ xs m Q X, lkSfV3oCheckStd3DeclSpec xs m Q X →
      Func.wp Γ lk_sf_v3o_check_std3_decl.body xs m Q X := by
  rintro ⟨rt, pool, envRaw, decl, ⟨⟩⟩ m Q X hspec
  dsimp only [lkSfV3oCheckStd3DeclSpec] at hspec
  by_cases hbad : rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left hbad] at hspec
    dsimp [lk_sf_v3o_check_std3_decl]; unfold Func.wp lk_sf_v3o_check_std3_decl_body
    rcases hbad with rfl | rfl | rfl
    · c0_hsteps; exact hspec
    · by_cases hrt : rt = 0#64 <;> (try subst hrt) <;> (c0_hsteps; exact hspec)
    · by_cases hrt : rt = 0#64 <;> (try subst hrt)
      · c0_hsteps; exact hspec
      · by_cases hev : envRaw = 0#64 <;> (try subst hev) <;> (c0_hsteps; exact hspec)
  rw [ite_eq_right hbad] at hspec
  have hrtNe : rt ≠ 0#64 := fun h => hbad (Or.inl h)
  have hevNe : envRaw ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
  have hdNe : decl ≠ 0#64 := fun h => hbad (Or.inr (Or.inr h))
  rcases hspec with ⟨st, roots, envD, d, R, hEnv, hDecl, hm, hQ⟩
  have hDel : (∀ ov, d ≠ .opaqueDecl ov) →
      lkSfV2CheckStd3DeclSpec (rt, pool, envRaw, decl, ()) m Q X := fun hNotOpq => by
    dsimp only [lkSfV2CheckStd3DeclSpec]; rw [ite_eq_right hbad]
    refine ⟨st, roots, envD, d, R, hEnv, hDecl, hm, fun rc st' ex m' hrc hnq hpr hle he' hok hm' =>
      hQ rc st' ex m' hrc hnq hpr hle he' ?_ (fun ov hEq => absurd hEq (hNotOpq ov)) hm'⟩
    intro h1
    cases d with
    | opaqueDecl ov => exact absurd rfl (hNotOpq ov)
    | axDecl _ | defnDecl _ | thmDecl _ | quotDecl | mutualDefnDecl _ | inductDecl _ _ _ _ =>
      exact hok h1
  cases d with
  | quotDecl =>
    dsimp only [LiveDeclIn, LkDecl.Realizes] at hDecl; subst hDecl
    dsimp [lk_sf_v3o_check_std3_decl]; unfold Func.wp lk_sf_v3o_check_std3_decl_body
    c0_hsteps; apply wp_call_of_spec; apply hSc
    dsimp only [vals, Arg.val, lkIsScalarSpec]; rw [ite_eq_left (by decide)]; c0_hsteps
    apply wp_call_of_spec; apply hV2
    exact lkSfV2CheckStd3DeclSpec_mono _ _ _ _ _ _ (hDel (fun _ h => by cases h))
      (fun r m' hr => by c0_hsteps; exact hr)
  | axDecl av =>
    dsimp [lk_sf_v3o_check_std3_decl]; unfold Func.wp lk_sf_v3o_check_std3_decl_body
    obtain ⟨vp, hCdecl, _⟩ := hDecl
    obtain ⟨_, hdNs⟩ := liveCtor_ne0_ns hCdecl
    obtain ⟨mObj, Robj, hRo, hM⟩ := env_ro_objs_v3 hm
    v3RoScF hSc hdNs; v3RoGet hDk ro_ctor_tag hRo hCdecl hM; c0_hsteps
    apply wp_call_of_spec; apply hV2
    exact lkSfV2CheckStd3DeclSpec_mono _ _ _ _ _ _ (hDel (fun _ h => by cases h))
      (fun r m' hr => by c0_hsteps; exact hr)
  | defnDecl dv =>
    dsimp [lk_sf_v3o_check_std3_decl]; unfold Func.wp lk_sf_v3o_check_std3_decl_body
    obtain ⟨vp, hCdecl, _⟩ := hDecl
    obtain ⟨_, hdNs⟩ := liveCtor_ne0_ns hCdecl
    obtain ⟨mObj, Robj, hRo, hM⟩ := env_ro_objs_v3 hm
    v3RoScF hSc hdNs; v3RoGet hDk ro_ctor_tag hRo hCdecl hM; c0_hsteps
    apply wp_call_of_spec; apply hV2
    exact lkSfV2CheckStd3DeclSpec_mono _ _ _ _ _ _ (hDel (fun _ h => by cases h))
      (fun r m' hr => by c0_hsteps; exact hr)
  | thmDecl tv =>
    dsimp [lk_sf_v3o_check_std3_decl]; unfold Func.wp lk_sf_v3o_check_std3_decl_body
    obtain ⟨vp, hCdecl, _⟩ := hDecl
    obtain ⟨_, hdNs⟩ := liveCtor_ne0_ns hCdecl
    obtain ⟨mObj, Robj, hRo, hM⟩ := env_ro_objs_v3 hm
    v3RoScF hSc hdNs; v3RoGet hDk ro_ctor_tag hRo hCdecl hM; c0_hsteps
    apply wp_call_of_spec; apply hV2
    exact lkSfV2CheckStd3DeclSpec_mono _ _ _ _ _ _ (hDel (fun _ h => by cases h))
      (fun r m' hr => by c0_hsteps; exact hr)
  | mutualDefnDecl vs =>
    dsimp [lk_sf_v3o_check_std3_decl]; unfold Func.wp lk_sf_v3o_check_std3_decl_body
    obtain ⟨vp, hCdecl, _⟩ := hDecl
    obtain ⟨_, hdNs⟩ := liveCtor_ne0_ns hCdecl
    obtain ⟨mObj, Robj, hRo, hM⟩ := env_ro_objs_v3 hm
    v3RoScF hSc hdNs; v3RoGet hDk ro_ctor_tag hRo hCdecl hM; c0_hsteps
    apply wp_call_of_spec; apply hV2
    exact lkSfV2CheckStd3DeclSpec_mono _ _ _ _ _ _ (hDel (fun _ h => by cases h))
      (fun r m' hr => by c0_hsteps; exact hr)
  | inductDecl lps np tys iu =>
    dsimp [lk_sf_v3o_check_std3_decl]; unfold Func.wp lk_sf_v3o_check_std3_decl_body
    obtain ⟨lp, npp, tp, hCdecl, _⟩ := hDecl
    obtain ⟨_, hdNs⟩ := liveCtor_ne0_ns hCdecl
    obtain ⟨mObj, Robj, hRo, hM⟩ := env_ro_objs_v3 hm
    v3RoScF hSc hdNs; v3RoGet hDk ro_ctor_tag hRo hCdecl hM; c0_hsteps
    apply wp_call_of_spec; apply hV2
    exact lkSfV2CheckStd3DeclSpec_mono _ _ _ _ _ _ (hDel (fun _ h => by cases h))
      (fun r m' hr => by c0_hsteps; exact hr)
  | opaqueDecl ov =>
    have hQro : ∀ (rc : BitVec 32), (rc = 0#32 ∨ rc = 1#32) →
        (rc = 1#32 ↔ LkSafeOpaqueGateCoreOk ov) → Q (rc, ()) m := fun rc hrc hiff =>
      hQ rc st bagEmpty m (hrc.imp id Or.inl)
        (fun _ => ⟨by rcases hrc with rfl | rfl <;> decide, rfl, rfl, rfl⟩)
        (DecodeModel.PreservesRoots.refl _ _) (LkHeapLeOn.refl _ _) hEnv
        (fun h1 => ⟨hiff.mp h1, hiff.mp h1⟩)
        (fun ov' hEq => by cases hEq; exact hiff)
        (by simpa only [bagAdd_empty_left] using hm)
    dsimp [lk_sf_v3o_check_std3_decl]; unfold Func.wp lk_sf_v3o_check_std3_decl_body
    obtain ⟨mObj, Robj, hRo, hM⟩ := env_ro_objs_v3 hm
    rcases ov with ⟨⟨nm, lps, ty⟩, val, isu, all⟩
    rcases hDecl with ⟨vp, hCdecl, cvp, valp, allp, hCov,
      ⟨nmp, lpp, typ, hCcv, hNmR, _, _⟩, _, _⟩
    obtain ⟨_, hdNs⟩ := liveCtor_ne0_ns hCdecl
    obtain ⟨hv0, hvNs⟩ := liveCtor_ne0_ns hCov
    obtain ⟨hcv0, hcvNs⟩ := liveCtor_ne0_ns hCcv
    v3RoScF hSc hdNs; v3RoGet hDk ro_ctor_tag hRo hCdecl hM; c0_hsteps
    v3RoGet hGet ro_ctor_get0 hRo hCdecl hM; c0_hsteps
    v3RoScF hSc hvNs; v3RoGet hOpqU ro_scalar_u8_opaque_unsafe hRo hCov hM
    cases isu with
    | true =>
      simp only [↓reduceIte]; c0_hsteps
      exact hQro 0#32 (Or.inl rfl)
        ⟨fun h => absurd h (by decide), fun h => Bool.noConfusion h.1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsteps
      v3RoGet hGet ro_ctor_get0 hRo hCov hM; c0_hsteps
      v3RoScF hSc hcvNs; v3RoGet hGet ro_ctor_get0 hRo hCcv hM; c0_hsteps
      apply wp_call_of_spec; apply hQTag; dsimp only [vals, Arg.val, lkScStdQuotTagSoundSpec]
      refine ⟨st.1, mObj, nm, Robj, hRo, hNmR, hM, fun tag hTagIff => ?_⟩
      by_cases ht0 : tag = 0#32
      · subst ht0; have hNQ : LkNameNotStdQuot nm := hTagIff.mp rfl
        c0_hsteps; apply wp_call_of_spec; apply hS1
        dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
        refine ⟨st.1, mObj, nm, Robj, hRo, hNmR, hM, ?_⟩
        by_cases hEq : roNameIsStr1Pure (lkNameToRo nm) (3 : BitVec 64)
            (0x0000000000007145 : BitVec 64) (0 : BitVec 64) = true
        · rw [ite_eq_left hEq]; c0_hsteps
          exact hQro 0#32 (Or.inl rfl)
            ⟨fun h => absurd h (by decide), fun h => absurd (nm_eq_iff.mp hEq) h.2.2.1⟩
        · rw [ite_eq_right hEq]; have hNeEq : nm ≠ lkStrName1 "Eq" := fun h => hEq (nm_eq_iff.mpr h)
          c0_hsteps; apply wp_call_of_spec; apply hS1
          dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
          refine ⟨st.1, mObj, nm, Robj, hRo, hNmR, hM, ?_⟩
          by_cases hIff : roNameIsStr1Pure (lkNameToRo nm) (4 : BitVec 64)
              (0x0000000000666649 : BitVec 64) (0 : BitVec 64) = true
          · rw [ite_eq_left hIff]; c0_hsteps
            exact hQro 0#32 (Or.inl rfl)
              ⟨fun h => absurd h (by decide), fun h => absurd (nm_iff_iff.mp hIff) h.2.2.2.1⟩
          · rw [ite_eq_right hIff]
            have hNeIff : nm ≠ lkStrName1 "Iff" := fun h => hIff (nm_iff_iff.mpr h)
            c0_hsteps; apply wp_call_of_spec; apply hS1
            dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
            refine ⟨st.1, mObj, nm, Robj, hRo, hNmR, hM, ?_⟩
            by_cases hNe : roNameIsStr1Pure (lkNameToRo nm) (9 : BitVec 64)
                (0x7974706D656E6F4E : BitVec 64) (0 : BitVec 64) = true
            · rw [ite_eq_left hNe]; c0_hsteps
              exact hQro 0#32 (Or.inl rfl)
                ⟨fun h => absurd h (by decide),
                 fun h => absurd (nm_nonempty_iff.mp hNe) h.2.2.2.2.1⟩
            · rw [ite_eq_right hNe]
              have hNeNe : nm ≠ lkStrName1 "Nonempty" := fun h => hNe (nm_nonempty_iff.mpr h)
              c0_hsteps; apply wp_call_of_spec; apply hS1
              dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
              refine ⟨st.1, mObj, nm, Robj, hRo, hNmR, hM, ?_⟩
              by_cases hFl : roNameIsStr1Pure (lkNameToRo nm) (6 : BitVec 64)
                  (0x00000065736C6146 : BitVec 64) (0 : BitVec 64) = true
              · rw [ite_eq_left hFl]; c0_hsteps
                exact hQro 0#32 (Or.inl rfl)
                  ⟨fun h => absurd h (by decide),
                   fun h => absurd (nm_false_iff.mp hFl) h.2.2.2.2.2⟩
              · rw [ite_eq_right hFl]
                have hNeFl : nm ≠ lkStrName1 "False" := fun h => hFl (nm_false_iff.mpr h)
                c0_hsteps
                exact hQro 1#32 (Or.inr rfl)
                  ⟨fun _ => ⟨rfl, hNQ, hNeEq, hNeIff, hNeNe, hNeFl⟩, fun _ => rfl⟩
      · c0_hsteps
        exact hQro 0#32 (Or.inl rfl)
          ⟨fun h => absurd h (by decide), fun h => absurd (hTagIff.mpr h.2.1) ht0⟩

/-! ## 4. Soundness Bridge onto `MR 144` `LkDeclStd3GateV3Ok` & Rejection Theorems -/

/-- Total-memory-safe (`XPost := False`, `0` leaks) soundness theorem for compiled
`KernelV3Opaque.lk_sf_v3o_check_std3_decl`: given `LkDeclGuardOk maxDepth d` (from the depth /
`M = 0` guard), returning `1#32` establishes `MR 144`'s `LkDeclStd3GateV3Ok maxDepth` on both pre-
and post-states, while strictly rejecting `isUnsafe ≠ 0`, `Quot*`/`Eq`/`Iff`/`Nonempty`/`False`
shadowing, and non-`std3` axioms. -/
theorem lk_sf_v3o_check_std3_decl_sound (Γ : Env) {maxDepth : Nat}
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hOpqU : Γ.Has "lk_opaque_val_is_unsafe" (lkScalarU8GetSpec 24))
    (hQTag : Γ.Has "lk_sc_std_quot_tag" lkScStdQuotTagSoundSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hV2 : Γ.Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec)
    {rt pool envRaw decl : BitVec 64} {st : DecodeSt} {roots : Bag}
    {envD : LkDecodeEnvData} {d : LkDecl} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (hrt : rt ≠ 0#64) (henv : envRaw ≠ 0#64) (hdecl : decl ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envD) (hLive : LiveDeclIn st.1 decl d)
    (hGuard : LkDeclGuardOk maxDepth d)
    (hm : (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envRaw ⋆ R) m)
    (hQ : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      (rc = 0#32 ∨ rc = 1#32 ∨ rc = 2#32) →
      (d ≠ .quotDecl → rc ≠ 2#32 ∧ st' = st ∧ extra = bagEmpty ∧ m' = m) →
      lkDecodeModel.PreservesRoots st st' (bagAdd envD.bag roots) →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envD.bag roots q)) st.1 st'.1 →
      sfSafeEnvInv st' envRaw envD →
      (rc = 1#32 →
        LkDeclStd3GateV3Ok maxDepth st.1 envD d ∧ LkDeclStd3GateV3Ok maxDepth st'.1 envD d) →
      (∀ ov, d = .opaqueDecl ov → (rc = 1#32 ↔ LkSafeOpaqueOk maxDepth ov)) →
      (lkDecodeModel.inv rt st' (bagAdd extra (bagAdd envD.bag roots)) ⋆
        envD.mem st' envRaw ⋆ R) m' →
      Q (rc, ()) m') :
    Func.wp Γ lk_sf_v3o_check_std3_decl.body (rt, pool, envRaw, decl, ()) m Q
      (fun _ _ _ _ => False) := by
  refine lk_sf_v3o_check_std3_decl_wp Γ hSc hDk hGet hOpqU hQTag hS1 hV2 _ _ _ _ ?_
  dsimp only [lkSfV3oCheckStd3DeclSpec]
  have hnotbad : ¬ (rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64) := by
    rintro (rfl | rfl | rfl)
    · exact hrt rfl
    · exact henv rfl
    · exact hdecl rfl
  rw [ite_eq_right hnotbad]
  refine ⟨st, roots, envD, d, R, hEnv, hLive, hm,
    fun rc st' ex m' hrc hnq hpr hle he' hcore hopq hm' =>
      hQ rc st' ex m' hrc hnq hpr hle he'
        (fun h1 =>
          ⟨(lkDeclStd3GateV3CoreOk_with_guard_iff hGuard).mp (hcore h1).1,
           (lkDeclStd3GateV3CoreOk_with_guard_iff hGuard).mp (hcore h1).2⟩)
        (fun ov hd => by
          subst hd
          exact (hopq ov rfl).trans
            (lkDeclStd3GateV3CoreOk_with_guard_iff (H := st.1) (envD := envD) hGuard))
        hm'⟩

/-- Compiled `lk_sf_v3o_check_std3_decl` strictly rejects any unsafe `LK_DECL_OPAQUE`
(`ov.isUnsafe = true`) by returning `0#32` without mutating memory (`0` leaks). -/
theorem lk_sf_v3o_check_std3_decl_rejects_unsafe_opaque (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hOpqU : Γ.Has "lk_opaque_val_is_unsafe" (lkScalarU8GetSpec 24))
    (hQTag : Γ.Has "lk_sc_std_quot_tag" lkScStdQuotTagSoundSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hV2 : Γ.Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec)
    {rt pool envRaw decl : BitVec 64} {st : DecodeSt} {roots : Bag}
    {envD : LkDecodeEnvData} {ov : LkOpaqueVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hrt : rt ≠ 0#64) (henv : envRaw ≠ 0#64) (hdecl : decl ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envD) (hLive : LiveDeclIn st.1 decl (.opaqueDecl ov))
    (hUns : ov.isUnsafe = true)
    (hm : (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envRaw ⋆ R) m) :
    Func.wp Γ lk_sf_v3o_check_std3_decl.body (rt, pool, envRaw, decl, ()) m
      (fun r m' => r = (0#32, ()) ∧ m' = m) (fun _ _ _ _ => False) := by
  refine lk_sf_v3o_check_std3_decl_wp Γ hSc hDk hGet hOpqU hQTag hS1 hV2 _ _ _ _ ?_
  dsimp only [lkSfV3oCheckStd3DeclSpec]
  have hnotbad : ¬ (rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64) := by
    rintro (rfl | rfl | rfl) <;> contradiction
  rw [ite_eq_right hnotbad]
  refine ⟨st, roots, envD, .opaqueDecl ov, R, hEnv, hLive, hm,
    fun rc st' ex m' hrc hnq _ _ _ _ hopq _ => ?_⟩
  obtain ⟨hNe2, _, _, hmEq⟩ := hnq (fun h => by cases h)
  have hNe1 : rc ≠ 1#32 := fun h1 => by
    have hCore := (hopq ov rfl).mp h1
    exact Bool.noConfusion (hUns.symm.trans hCore.1)
  rcases hrc with rfl | rfl | rfl
  · exact ⟨rfl, hmEq⟩
  · exact absurd rfl hNe1
  · exact absurd rfl hNe2

/-- Compiled `lk_sf_v3o_check_std3_decl` strictly admits any safe `LK_DECL_OPAQUE` satisfying
`LkSafeOpaqueOk maxDepth ov` (such as `String.Internal.append`) with `rc = 1#32`, unchanged
memory (`0` leaks), and `M = 0` (`lkMDataDepth = 0` on both type and value). -/
theorem lk_sf_v3o_check_std3_decl_admits_safe_opaque (Γ : Env) {maxDepth : Nat}
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hOpqU : Γ.Has "lk_opaque_val_is_unsafe" (lkScalarU8GetSpec 24))
    (hQTag : Γ.Has "lk_sc_std_quot_tag" lkScStdQuotTagSoundSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hV2 : Γ.Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec)
    {rt pool envRaw decl : BitVec 64} {st : DecodeSt} {roots : Bag}
    {envD : LkDecodeEnvData} {ov : LkOpaqueVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hrt : rt ≠ 0#64) (henv : envRaw ≠ 0#64) (hdecl : decl ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envD) (hLive : LiveDeclIn st.1 decl (.opaqueDecl ov))
    (hSafe : LkSafeOpaqueOk maxDepth ov)
    (hm : (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envRaw ⋆ R) m) :
    Func.wp Γ lk_sf_v3o_check_std3_decl.body (rt, pool, envRaw, decl, ()) m
      (fun r m' => r = (1#32, ()) ∧ m' = m ∧
        LkDeclStd3GateV3Ok maxDepth st.1 envD (.opaqueDecl ov) ∧
        lkMDataDepth ov.toConstantVal.type = 0 ∧ lkMDataDepth ov.value = 0)
      (fun _ _ _ _ => False) := by
  refine lk_sf_v3o_check_std3_decl_sound Γ hSc hDk hGet hOpqU hQTag hS1 hV2
    hrt henv hdecl hEnv hLive hSafe.2.2.2.2.2.2 hm fun rc st' ex m' _ hnq _ _ _ _ hopq _ => ?_
  obtain ⟨_, _, _, hmEq⟩ := hnq (fun h => by cases h)
  have h1 : rc = 1#32 := (hopq ov rfl).mpr hSafe
  obtain ⟨hMt, _, hMv, _⟩ := lkSafeOpaqueOk_no_mdata hSafe
  exact ⟨by subst h1; rfl, hmEq, hSafe, hMt, hMv⟩

#assert_std3 LkSafeOpaqueGateCoreOk
#assert_std3 LkDeclStd3GateV3CoreOk
#assert_std3 lkDeclStd3GateV3CoreOk_with_guard_iff
#assert_std3 lkSfV3oCheckStd3DeclSpec
#assert_std3 lkSfV3oCheckStd3DeclSpec_mono
#assert_std3 lk_sf_v3o_check_std3_decl_wp
#assert_std3 lk_sf_v3o_check_std3_decl_sound
#assert_std3 lk_sf_v3o_check_std3_decl_rejects_unsafe_opaque
#assert_std3 lk_sf_v3o_check_std3_decl_admits_safe_opaque

end

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeGate
