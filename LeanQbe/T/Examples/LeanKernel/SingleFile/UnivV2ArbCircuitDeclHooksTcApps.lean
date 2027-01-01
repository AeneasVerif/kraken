/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksTcDefEq
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3c
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqInfer
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 7:
  Binary App-Spine Inference & Compiled `semL2 Γ1b` `lk_tc_check`/`ensure_sort`/`is_prop`
  (`SingleFile/UnivV2ArbCircuitDeclHooksTcApps`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Proves the 4 compiled `semL2 Γ1b` TC entrypoints (calls 1–4 of `lk_env_add_decl` `.thmDecl` on
`akfThmDecl progNat fuelNat workCap thmNm claimRet`) preserving `AkfTcInv` under LIVE Kissat
    `SfV2KissatSoundExtInv`
(`hooks ≠ 0#64`):
1. **`akf_inferApp_step_ok`**: generic binary `.app fnE argE` inference (`io = false`),
2. **`io = true` & `is_prop` on `Eq.{1} Nat a b`**: `akf_inferEqApp_ioTrue_ok` and
   `akf_isProp_eqApp_ok` (plus internal `kfa_infer_baMk_ok` / `kfa_infer_unsatCall_ok` chains),
3. **Top-level `semL2 Γ1b` exports**: `akf_tcCheck_thmType_ok`, `akf_tcEnsureSort_prop_ok`,
   `akf_tcIsProp_thmType_ok`, `akf_tcCheck_thmVal_ok`!
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2ArbCircuitDeclHooksTcApps leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksTcApps

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.Engine
open TypeChecker.EngineWpCore (lkTcCheckSpec leanTcCheckSpec leanTcInferTypeCoreSpec
  leanTcInferCoreCache lkTcInferSpec leanTcInferSpec lkTcIsPropSpec leanTcIsPropSpec
  leanTcEnsureSortSpec cWrapExpE cWrapExpB mAdoptExpr mTcRt)
open TypeChecker.EngineWpCore2 (lkTcCoreRecFns)
open TypeChecker.EngineWpInfer
  (lkTcInferRemFns leanTcInferAppSpec leanTcInferAppLoop inferEnsurePiCall inferIsDefEqCall)
open TypeChecker.EngineWpFullRec
  (lkTcFullRecMod lkTcFullRecExterns lkTcFullRecEnv lkTcFullRecBelow_iff lkTcFullStepPrev
   lkTcFullRecEnv_core_intro lkTcFullRecEnv_inferRem_intro
   lkTcFullRecMod_mem_core lkTcFullRecMod_mem_inferRem)
open TypeChecker.EngineWpState (SpecMono)
open Kernel Wp Wp2 FullWpCanon FullWpL2Api NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp (UnivModeVBlob Bag)
open UnivDecodeHelpersWp7 (PinEntryTuple)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull BufTok bufA bufF)
open UnivTcDefEqDeltaWpBase (liveExprIn_liveObjAtH liveExprIn_lkObjTagSpec liveCtor_ctorGetSpec)
open UnivTcTotalTermBase (MsStep msStep_refl msStep_weaken_add1 RcReachMs
  liveExprIn_msStep liveExprIn_ne_zero)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivMetaCicCore (str_lit_ty_of_stdString)
open UnivKissatGEnvEnv (vNameByteArray vNameNativeBinWp vBAExpr)
open UnivMetaIndPreserveWitness (vNameUInt64W)
open UnivMpzBoundLeBase
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_extra
  sfMpzBoundLeExtraSpecs)
open UnivMpzBoundLePart3a (msReach_getAppNumArgs_ok)
open UnivMpzBoundLePart3c (msReach_isEagerReduce_ok)
open UnivTcBudgetStepSoundBase (lkTcFullRecEnv_self_le_semL2)
open UnivV2AccelSoundBase (lkV2BaMkApp)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b)
open UnivV2PinDynSem UnivV2PinDynKissat UnivV2KissatSoundCb
open UnivV2ArbCircuitKissatPin (kwPinSpecsArb kwPinWpCtorTypeArb)
open UnivV2ArbCircuitKissatBase (V2ArbKissatPinnedEnvRecsOk)
open UnivV2LiveKissatHitDefEqBase
  (khd_extInv_mono khd_extInv_framed khd_msStep_mask_trans khd_msStep_mask_trans_add1)
open UnivV2LiveKissatHitDefEqInfer
  (khds_tcStPool khds_tcStRt khds_recExit_inv khds_decObj_inv khds_dec1_inv)
open UnivV2LiveKissatFileBase (kfEq1PiTy kfEqRefl1PiTy kfEvPi1 kfEvApp1 KfEqEnvOk)
open UnivV2LiveKissatFileOps (kf_dec1_ok)
open UnivV2LiveKissatFileTcDefEq (kf_rcReachMs_step)
open UnivV2ArbCircuitDeclHooksBase
open UnivV2ArbCircuitDeclHooksCache
open UnivV2ArbCircuitDeclHooksOps
open UnivV2ArbCircuitDeclHooksTcCore
open UnivV2ArbCircuitDeclHooksTcCheck
open UnivV2ArbCircuitDeclHooksTcDefEq
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn))

local macro "mem_extra_idx_kfa" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 0. Pure Typing & `akfExpectedTy` Helpers (100% Pure Std3, No `decide` on `String.toUTF8`) -/

private theorem kfa_msStep_mask_trans_sub {cfg rawBase extInv H0 H1 H2 R R' A F d k m0}
    (hm0 : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H0 R' A F d k m0)
    (hsub : ∀ q, rcSupp (rcFull cfg.R_env R) q → rcSupp (rcFull cfg.R_env R') q)
    (h01 : MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (h12 : MsStep cfg.R_env R (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2)) :
    MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H2) :=
  let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask hm0
  UnivTcTotalTermBase.msStep_trans hnd (fun q hq => hL q (hsub q hq)) h01 h12

private theorem kfa_str1_ne_1 {a b : String} (hne : a ≠ b) : lkStrName1 a ≠ lkStrName1 b := by
  intro h; unfold lkStrName1 at h; injection h with _ hs
  exact hne (String.toUTF8_toList_inj hs)

private theorem kfa_str1_ne_2 (a b c : String) : lkStrName1 a ≠ lkStrName2 b c := by
  intro h; unfold lkStrName1 lkStrName2 at h; injection h with h1 _; cases h1

private theorem kfa_str2_ne_2 {a b c d : String} (hne : a ≠ c ∨ b ≠ d) :
    lkStrName2 a b ≠ lkStrName2 c d := by
  intro h; unfold lkStrName2 at h; injection h with hp hs
  rcases hne with h1 | h2
  · injection hp with _ hs1; exact h1 (String.toUTF8_toList_inj hs1)
  · exact h2 (String.toUTF8_toList_inj hs)

private theorem kfa_eqv_const_refl (nm : LkName) (us : List LkLevel) :
    (LkExpr.const nm us).eqv (.const nm us) = true := by
  unfold LkExpr.eqv LkExpr.eqWith; simp

private theorem kfa_eqv_sort_refl (u : LkLevel) : (LkExpr.sort u).eqv (.sort u) = true := by
  unfold LkExpr.eqv LkExpr.eqWith; simp

private theorem kfa_eqv_wp_refl (progNat fuelNat workCap : Nat) :
    (kwPinWpCtorTypeArb progNat fuelNat workCap).eqv (kwPinWpCtorTypeArb progNat fuelNat workCap) =
      true := by
  simp [kwPinWpCtorTypeArb, LkExpr.eqv, LkExpr.eqWith]

private theorem kfa_expTy_const_u64 (progNat fuelNat workCap : Nat) :
    akfExpectedTy progNat fuelNat workCap (.const (lkStrName1 "UInt64") []) = some (.sort (.succ
      .zero)) := by
  unfold akfExpectedTy
  simp [beq_false_of_ne (kfa_str1_ne_1 (a := "UInt64") (b := "Nat") (by decide))]

private theorem kfa_expTy_const_baMk (progNat fuelNat workCap : Nat) :
    akfExpectedTy progNat fuelNat workCap (.const (lkStrName2 "ByteArray" "mk") []) =
      some (.forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
        (.const (lkStrName1 "ByteArray") []) .default) := by
  unfold akfExpectedTy
  simp [beq_false_of_ne (Ne.symm (kfa_str1_ne_2 "Nat" "ByteArray" "mk")),
    beq_false_of_ne (Ne.symm (kfa_str1_ne_2 "UInt64" "ByteArray" "mk")),
    beq_false_of_ne (Ne.symm (kfa_str1_ne_2 "String" "ByteArray" "mk")),
    beq_false_of_ne (Ne.symm (kfa_str1_ne_2 "ByteArray" "ByteArray" "mk"))]

private theorem kfa_expTy_const_wpCtor (progNat fuelNat workCap : Nat) :
    akfExpectedTy progNat fuelNat workCap (.const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []) =
      some (kwPinWpCtorTypeArb progNat fuelNat workCap) := by
  unfold akfExpectedTy
  simp [beq_false_of_ne (Ne.symm (kfa_str1_ne_2 "Nat" "NativeBinWp" "mk_bv_unsat")),
    beq_false_of_ne (Ne.symm (kfa_str1_ne_2 "UInt64" "NativeBinWp" "mk_bv_unsat")),
    beq_false_of_ne (Ne.symm (kfa_str1_ne_2 "String" "NativeBinWp" "mk_bv_unsat")),
    beq_false_of_ne (Ne.symm (kfa_str1_ne_2 "ByteArray" "NativeBinWp" "mk_bv_unsat")),
    beq_false_of_ne (kfa_str2_ne_2 (a := "NativeBinWp") (b := "mk_bv_unsat")
      (c := "ByteArray") (d := "mk") (Or.inl (by decide)))]

private theorem kfa_expTy_const_evalNb (progNat fuelNat workCap : Nat) :
    akfExpectedTy progNat fuelNat workCap (.const (lkStrName1 "evalNativeBinRc") []) = some
      kwPinEvalNbType := by
  unfold akfExpectedTy
  simp [beq_false_of_ne (kfa_str1_ne_1 (a := "evalNativeBinRc") (b := "Nat") (by decide)),
    beq_false_of_ne (kfa_str1_ne_1 (a := "evalNativeBinRc") (b := "UInt64") (by decide)),
    beq_false_of_ne (kfa_str1_ne_1 (a := "evalNativeBinRc") (b := "String") (by decide)),
    beq_false_of_ne (kfa_str1_ne_1 (a := "evalNativeBinRc") (b := "ByteArray") (by decide)),
    beq_false_of_ne (kfa_str1_ne_2 "evalNativeBinRc" "ByteArray" "mk"),
    beq_false_of_ne (kfa_str1_ne_2 "evalNativeBinRc" "NativeBinWp" "mk_bv_unsat")]

private theorem kfa_expTy_const_eq1 (progNat fuelNat workCap : Nat) :
    akfExpectedTy progNat fuelNat workCap (.const (lkStrName1 "Eq") [.succ .zero]) = some kfEq1PiTy
      := by
  unfold akfExpectedTy; simp

private theorem kfa_expTy_const_eqRefl1 (progNat fuelNat workCap : Nat) :
    akfExpectedTy progNat fuelNat workCap (.const (lkStrName2 "Eq" "refl") [.succ .zero]) = some
      kfEqRefl1PiTy := by
  unfold akfExpectedTy
  simp [beq_false_of_ne (Ne.symm (kfa_str1_ne_2 "Eq" "Eq" "refl"))]

private theorem kfa_expTy_evApp1 (progNat fuelNat workCap : Nat) : akfExpectedTy progNat fuelNat
    workCap kfEvApp1 = some kfEvPi1 := by
  unfold akfExpectedTy kfEvApp1
  have h1 : (LkExpr.const (lkStrName1 "evalNativeBinRc") [] ==
      LkExpr.const (lkStrName2 "ByteArray" "mk") []) = false :=
    beq_false_of_ne fun h => by injection h with h1 _; exact kfa_str1_ne_2 _ _ _ h1
  simp [h1]

private theorem kfa_expTy_evApp2 (progNat fuelNat workCap : Nat) : akfExpectedTy progNat fuelNat
    workCap (akfEvApp2 progNat) = some (akfEvPi2 progNat) := by
  unfold akfExpectedTy akfEvApp2; simp [kfEvApp1]

private theorem kfa_expTy_evApp3 (progNat fuelNat workCap : Nat) : akfExpectedTy progNat fuelNat
    workCap (akfEvApp3 progNat fuelNat) = some (akfEvPi3 progNat fuelNat) := by
  unfold akfExpectedTy akfEvApp3; simp [akfEvApp2,
    kfEvApp1]

private theorem kfa_expTy_evApp4 (progNat fuelNat workCap : Nat) : akfExpectedTy progNat fuelNat
    workCap (akfEvApp4 progNat fuelNat workCap) = some (akfEvPi4 progNat fuelNat workCap) := by
  unfold akfExpectedTy akfEvApp4; simp [akfEvApp3,
    akfEvApp2, kfEvApp1]

private theorem kfa_expTy_unsatCall (progNat fuelNat workCap : Nat) :
    akfExpectedTy progNat fuelNat workCap (akfCallExpr progNat fuelNat workCap) = some (.const
      (lkStrName1 "UInt64") []) := by
  unfold akfExpectedTy akfCallExpr
  simp [lkMkAppSpine, akfEvApp4, akfEvApp3, akfEvApp2, kfEvApp1]

private theorem kfa_expTy_eqNat (progNat fuelNat workCap : Nat) :
    akfExpectedTy progNat fuelNat workCap (.app (.const (lkStrName1 "Eq") [.succ .zero])
      (.const (lkStrName1 "Nat") [])) = some akfEq1NatPi1 := by
  unfold akfExpectedTy; simp [kfEvApp1, akfEvApp2, akfEvApp3, akfEvApp4]

private theorem kfa_expTy_eqCall (progNat fuelNat workCap : Nat) :
    akfExpectedTy progNat fuelNat workCap (.app (.app (.const (lkStrName1 "Eq") [.succ .zero])
      (.const (lkStrName1 "Nat") [])) (akfCallExpr progNat fuelNat workCap)) = some akfEq1NatPi2 :=
        by
  unfold akfExpectedTy; simp [kfEvApp1, akfEvApp2, akfEvApp3, akfEvApp4]

private theorem kfa_expTy_thmType (progNat fuelNat workCap n : Nat) :
    akfExpectedTy progNat fuelNat workCap (akfThmType progNat fuelNat workCap n) = some (.sort
      .zero) := by
  unfold akfExpectedTy akfThmType; simp [kfEvApp1, akfEvApp2, akfEvApp3,
    akfEvApp4]

private theorem kfa_expTy_reflNat (progNat fuelNat workCap : Nat) :
    akfExpectedTy progNat fuelNat workCap (.app (.const (lkStrName2 "Eq" "refl") [.succ .zero])
      (.const (lkStrName1 "Nat") [])) = some akfEqRefl1NatPi := by
  unfold akfExpectedTy
  have h1 : (LkExpr.const (lkStrName2 "Eq" "refl") [.succ .zero] ==
      LkExpr.const (lkStrName1 "Eq") [.succ .zero]) = false :=
    beq_false_of_ne fun h => by injection h with h1 _; exact kfa_str1_ne_2 _ _ _ h1.symm
  simp [h1, kfEvApp1, akfEvApp2, akfEvApp3, akfEvApp4]

private theorem kfa_expTy_thmVal (progNat fuelNat workCap n : Nat) :
    akfExpectedTy progNat fuelNat workCap (akfThmVal n) = some (akfValTy n) := by
  unfold akfExpectedTy akfThmVal
  have hne : lkStrName2 "Eq" "refl" ≠ lkStrName1 "Eq" := Ne.symm (kfa_str1_ne_2 "Eq" "Eq" "refl")
  simp [hne, kfEvApp1, akfEvApp2, akfEvApp3, akfEvApp4]

private theorem kfa_hasType_const_nil {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {nm : VName} {ty : VExpr}
    (hc : env.constants nm = some ⟨0, ty⟩) (hbud : bud.okConst nm [])
    (hwf : ty.instL [] = ty) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] (.const nm []) ty := by
  have h0 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] (.const nm [])
      (ty.instL []) :=
    IsDefEqCastB.constDF hc rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
      VLevel.ListEquiv.nil hbud
  rwa [hwf] at h0

private theorem kfa_hasType_nat {progNat fuelNat workCap stubRet : Nat}
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} (hRecs : V2ArbKissatPinnedEnvRecsOk progNat
      fuelNat workCap stubRet bud env) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameNat []) (.sort (.succ .zero)) :=
  kfa_hasType_const_nil hRecs.2.1.1 hRecs.2.1.2.2.2.2.2.2.1 rfl

private theorem kfa_hasType_str {progNat fuelNat workCap stubRet : Nat}
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} (hRecs : V2ArbKissatPinnedEnvRecsOk progNat
      fuelNat workCap stubRet bud env) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameString []) (.sort (.succ .zero)) :=
  kfa_hasType_const_nil hRecs.2.2.2.1.1 hRecs.2.2.2.1.2.2.2.2.2.2.1 rfl

private theorem kfa_hasType_ba {progNat fuelNat workCap stubRet : Nat}
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} (hRecs : V2ArbKissatPinnedEnvRecsOk progNat
      fuelNat workCap stubRet bud env) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameByteArray []) (.sort (.succ .zero)) :=
  kfa_hasType_const_nil hRecs.2.2.1.2.1 hRecs.2.2.1.2.2.2.2.2.2.1 rfl

private theorem kfa_hasType_u64 {progNat fuelNat workCap stubRet : Nat}
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} (hRecs : V2ArbKissatPinnedEnvRecsOk progNat
      fuelNat workCap stubRet bud env) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameUInt64W []) (.sort (.succ .zero)) :=
  kfa_hasType_const_nil hRecs.2.2.2.1.2.2.1 hRecs.2.2.2.1.2.2.2.2.2.2.2.2.1 rfl

private theorem kfa_hasType_wpApp {progNat fuelNat workCap stubRet : Nat}
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env) :
    ∃ wpV, TrExprS env lkenv [] .empty (kwPinWpCtorTypeArb progNat fuelNat workCap) wpV ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] wpV (.sort .zero) := by
  let wpV := VExpr.apps (.const vNameNativeBinWp [])
    [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
     vBAExpr progNat, vBAExpr fuelNat, trNatLit workCap]
  have htr : TrExprS env lkenv [] .empty (kwPinWpCtorTypeArb progNat fuelNat workCap) wpV := by
    refine TrExprS.app (TrExprS.app (TrExprS.app (TrExprS.app (TrExprS.const rfl)
      TrExprS.lit) (TrExprS.app (TrExprS.const rfl) TrExprS.lit))
      (TrExprS.app (TrExprS.const rfl) TrExprS.lit)) TrExprS.lit
  have hWp := hRecs.2.2.2.1
  have hNat := hRecs.2.1
  have hBa := hRecs.2.2.1
  have hStrNe : env.constants vNameString ≠ none := by simp [hWp.1]
  have hSymTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) (.const vNameString []) :=
    str_lit_ty_of_stdString hRecs.1 hStrNe _ (fun _ => 0)
  have hNatTy : ∀ n : Nat, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trNatLit n) (.const vNameNat []) := fun n => by
    induction n with
    | zero => exact kfa_hasType_const_nil hNat.2.1 hNat.2.2.2.2.2.2.2.1 rfl
    | succ k ih =>
      have hS := kfa_hasType_const_nil (oc := oc) hNat.2.2.1 hNat.2.2.2.2.2.2.2.2.1 rfl
      simpa [HasTypeCastB, trNatLit, vNatSucc, VExpr.inst] using IsDefEqCastB.appDF hS ih
  have hBaTy : ∀ n : Nat, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (vBAExpr n) (.const vNameByteArray []) := fun n => by
    have hM := kfa_hasType_const_nil (oc := oc) hBa.2.2.1 hBa.2.2.2.2.2.2.2.1 rfl
    simpa [HasTypeCastB, vBAExpr, VExpr.inst] using IsDefEqCastB.appDF hM (hNatTy n)
  have hU64Eq : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) :=
    .extra (ls := []) hWp.2.2.2.1 rfl (fun _ h => nomatch h) hWp.2.2.2.2.2.2.2.2.2.1
  have hWcTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trNatLit workCap) (.const vNameUInt64W []) :=
    .defeq (u := .succ .zero) (by decide) (.symm hU64Eq) (hNatTy workCap)
  have hHead := kfa_hasType_const_nil (oc := oc) hWp.2.2.2.2.1 hWp.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h1 := IsDefEqCastB.appDF hHead hSymTy
  have h2 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h1)
    (hBaTy progNat)
  have h3 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h2) (hBaTy fuelNat)
  have h4 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h3) hWcTy
  exact ⟨wpV, htr, by simpa [HasTypeCastB, wpV, VExpr.apps, VExpr.inst, VExpr.liftN] using h4⟩

/-! ## 1. Generic Binary `.app` Inference Step (`io = false`) -/

public section

/-- Step 4–5 of `akf_inferApp_step_ok`: `is_eager_reduce` + `is_def_eq(aType, dom)` +
`instantiate1(body, arg)` + cleanup. -/
private theorem kfa_inferApp_afterArg_ok
    {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H H5 R A F d kf' N2 dEq
     e fnE argE bn dom body bi aTy resE ft0 argP4 aType dP5 m2 m5}
    (hM0 : cfgMs.M = 0) (hdEq : dEq + 1 < N2 + 2)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hI2 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf' m2)
    (he_keep : LiveExprIn H e (.app fnE argE)) (hRe : RcReachMs cfgMs.R_env R H e)
    (hInst : body.instantiatePure 0 [argE] false = resE)
    (hMs05 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5))
    (hI5 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H5
      (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) A F d kf' m5)
    (haL5 : LiveExprIn H5 aType aTy) (hdL5 : LiveExprIn H5 dP5 dom)
    (hft5_keep : LiveExprIn H5 ft0 (.forallE bn dom body bi))
    (harg5 : LiveExprIn H5 argP4 argE)
    (hRarg5 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) H5 argP4)
    (hRa5 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) H5 aType)
    (hRd5 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) H5 dP5)
    (hEq : ∀ {H2 R2 aP dP m2'} {Qe : Post [i32]},
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H2 R2 A F d kf' m2' →
      LiveExprIn H2 aP aTy → LiveExprIn H2 dP dom →
      RcReachMs cfgMs.R_env R2 H2 aP → RcReachMs cfgMs.R_env R2 H2 dP →
      (∀ res H3 m3, MsStep cfgMs.R_env R2 (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H3) →
        (res = 1#32 → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H3 R2 A
          F d kf' m3) →
        (res ≠ 1#32 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R2 A F d kf' m3) →
        Qe (res, ()) m3) →
      lkTcFullRecEnv Γext dEq "lk_tc_is_def_eq" [i64, i64, i64] [i32]
        (cfgMs.tc, aP, dP, ()) m2' Qe (fun _ _ _ _ => False)) :
    let Qa : Post [.bool, i64, i32] := fun (ok, r, _, ()) m3 => ∃ H3,
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F d kf' m3) ∧
      (ok = true → r ≠ 0#64 ∧ LiveExprIn H3 r resE ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H3 (rcAdd1 R r) A F d
          kf' m3)
    TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext N2) "lk_tc_is_eager_reduce" [i64] i32
      (argP4, ()) (fun er m5b =>
        let doDefEq := inferIsDefEqCall (lkTcFullStepPrev Γext N2) cfgMs.tc aType dP5
          (fun ec => TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2) cfgMs.rt aType
            (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2) cfgMs.rt ft0
              (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2) cfgMs.rt ft0
                (fun m'' => Qa (false, 0#64, ec, ()) m''))))
          (fun eq m6 =>
            if eq = false then
              TypeChecker.EngineWpCore.mTcFail (lkTcFullStepPrev Γext N2) cfgMs.tc 10#32
                e aType 0#64 (fun ec => TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                  cfgMs.rt aType (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                    cfgMs.rt ft0 (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                      cfgMs.rt ft0 (fun m'' => Qa (false, 0#64, ec, ()) m'')))) m6
            else TypeChecker.EngineWpCore.cGet (lkTcFullStepPrev Γext N2) ft0 2#32 (fun fb =>
              TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext N2) "lk_expr_instantiate1"
                [i64, i64, i64] i64 (cfgMs.rt, fb, argP4, ()) (fun resRaw =>
                  mAdoptExpr (lkTcFullStepPrev Γext N2) cfgMs.tc resRaw
                    (fun ec => TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                      cfgMs.rt aType (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                        cfgMs.rt ft0 (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                          cfgMs.rt ft0 (fun m'' => Qa (false, 0#64, ec, ()) m''))))
                    (fun res => TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                      cfgMs.rt aType (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                        cfgMs.rt ft0 (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                          cfgMs.rt ft0 (fun m'' => Qa (true, res, 0#32, ()) m'')))))) m6)
        if er ≠ 0#32 then
          ∃ (prevEr : BitVec 32) (Rer : Mem 64 → Prop),
            (cell (t := i32) (cfgMs.tc + 36#64) prevEr ⋆ Rer) m5b ∧
            ∀ m5c, (cell (t := i32) (cfgMs.tc + 36#64) 1#32 ⋆ Rer) m5c →
              inferIsDefEqCall (lkTcFullStepPrev Γext N2) cfgMs.tc aType dP5
                (fun ec m6 => ∃ (curEr : BitVec 32) (Rer2 : Mem 64 → Prop),
                  (cell (t := i32) (cfgMs.tc + 36#64) curEr ⋆ Rer2) m6 ∧
                  ∀ m7, (cell (t := i32) (cfgMs.tc + 36#64) prevEr ⋆ Rer2) m7 →
                    TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2) cfgMs.rt aType
                      (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2) cfgMs.rt ft0
                        (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2) cfgMs.rt ft0
                          (fun m'' => Qa (false, 0#64, ec, ()) m''))) m7)
                (fun eq m6 => ∃ (curEr : BitVec 32) (Rer2 : Mem 64 → Prop),
                  (cell (t := i32) (cfgMs.tc + 36#64) curEr ⋆ Rer2) m6 ∧
                  ∀ m7, (cell (t := i32) (cfgMs.tc + 36#64) prevEr ⋆ Rer2) m7 →
                    if eq = false then
                      TypeChecker.EngineWpCore.mTcFail (lkTcFullStepPrev Γext N2) cfgMs.tc 10#32
                        e aType 0#64 (fun ec => TypeChecker.EngineWpCore.cDec
                          (lkTcFullStepPrev Γext N2) cfgMs.rt aType
                          (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2) cfgMs.rt ft0
                            (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2) cfgMs.rt ft0
                              (fun m'' => Qa (false, 0#64, ec, ()) m'')))) m7
                    else TypeChecker.EngineWpCore.cGet (lkTcFullStepPrev Γext N2) ft0 2#32
                      (fun fb => TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext N2)
                        "lk_expr_instantiate1" [i64, i64, i64] i64 (cfgMs.rt, fb, argP4, ())
                        (fun resRaw => mAdoptExpr (lkTcFullStepPrev Γext N2) cfgMs.tc resRaw
                          (fun ec => TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                            cfgMs.rt aType (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                              cfgMs.rt ft0 (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                                cfgMs.rt ft0 (fun m'' => Qa (false, 0#64, ec, ()) m''))))
                          (fun res => TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                            cfgMs.rt aType (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                              cfgMs.rt ft0 (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                                cfgMs.rt ft0 (fun m'' => Qa (true, res, 0#32, ()) m'')))))) m7)
                m5c
        else doDefEq m5b) m5 := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnDeq : lk_tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  let Qa : Post [.bool, i64, i32] := fun (ok, r, _, ()) m3 => ∃ H3,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
    (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F d kf' m3) ∧
    (ok = true → r ≠ 0#64 ∧ LiveExprIn H3 r resE ∧
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H3 (rcAdd1 R r) A F d
        kf' m3)
  have hDec3Err : ∀ {H' m' ec'},
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H'
        (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) A F d kf' m' →
      TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2) cfgMs.rt aType
        (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2) cfgMs.rt ft0
          (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2) cfgMs.rt ft0
            (fun m'' => Qa (false, 0#64, ec', ()) m''))) m' := by
    intro H' m' ec' hMs' hI'
    exact khds_decObj_inv (extInv := extInv) extMono extFramed
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI'
      fun H6 m6 hMs6 hI6 => khds_decObj_inv (extInv := extInv) extMono extFramed
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI6
        fun H7 m7 hMs7 hI7 => khds_decObj_inv (extInv := extInv) extMono extFramed
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI7
          fun H8 m8 hMs8 hI8 =>
            ⟨H8, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs05
              (kfa_msStep_mask_trans_sub (akf_inv_to_ms hI5)
                (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega) hMs'
                (kfa_msStep_mask_trans_sub hI'
                  (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
                  (msStep_weaken_add1 (msStep_weaken_add1 hMs6))
                  (kf_msStep_trans_add2 hI6 (msStep_weaken_add1 hMs7) hMs8))),
             fun _ => hI8, (fun h => by cases h)⟩
  -- 4. `lk_tc_is_eager_reduce(argP4)` + `inferIsDefEqCall(aType, dP5)`!
  have hEag := hLiftExt (ex := Extern.mk "lk_tc_is_eager_reduce" [i64] [i32]) (by mext)
    (by decide) (by decide)
    (msReach_isEagerReduce_ok (akf_inv_to_ms hI5) harg5
      (Q := fun _ m' => m' = m5) fun _ => rfl)
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_eager_reduce" [i64] [i32]) (by mext)
    hEag, ?_⟩
  rintro ⟨er5, ⟨⟩⟩ m5b hm5b; subst m5b
  -- Common continuation `doDefEq` (works both with and without `er` save/restore!)
  have hAfterEq : ∀ {H6 m6} {eq6 : Bool},
      MsStep cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType)
        (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) →
      (eq6 = true → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
        (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) A F d kf' m6) →
      (eq6 = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
        (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) A F d kf' m6) →
      (if eq6 = false then
        TypeChecker.EngineWpCore.mTcFail (lkTcFullStepPrev Γext N2) cfgMs.tc 10#32
          e aType 0#64 (fun ec => TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
            cfgMs.rt aType (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
              cfgMs.rt ft0 (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                cfgMs.rt ft0 (fun m'' => Qa (false, 0#64, ec, ()) m'')))) m6
      else TypeChecker.EngineWpCore.cGet (lkTcFullStepPrev Γext N2) ft0 2#32 (fun fb =>
        TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext N2) "lk_expr_instantiate1"
          [i64, i64, i64] i64 (cfgMs.rt, fb, argP4, ()) (fun resRaw =>
            mAdoptExpr (lkTcFullStepPrev Γext N2) cfgMs.tc resRaw
              (fun ec => TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                cfgMs.rt aType (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                  cfgMs.rt ft0 (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                    cfgMs.rt ft0 (fun m'' => Qa (false, 0#64, ec, ()) m''))))
              (fun res => TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                cfgMs.rt aType (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                  cfgMs.rt ft0 (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext N2)
                    cfgMs.rt ft0 (fun m'' => Qa (true, res, 0#32, ()) m'')))))) m6) := by
    intro H6 m6 eq6 hMs56 hT6 hF6
    have hMs56R : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) :=
      msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hMs56))
    cases eq6
    · simp only [↓reduceIte]
      have hI6 := hF6 rfl
      have he6 : LiveExprIn H6 e (.app fnE argE) :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep
          (khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs05 hMs56R)
          (rcReachMs_mask_iff.mpr hRe) (liveExprIn_mask_iff.mpr he_keep))
      have ha6 : LiveExprIn H6 aType aTy :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs56 (rcReachMs_mask_iff.mpr hRa5)
          (liveExprIn_mask_iff.mpr haL5))
      dsimp only [TypeChecker.EngineWpCore.mTcFail]
      refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
        (by mext) (hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
          (by mext) (by decide) (by decide)
          (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
            (msReach_setErr_spec (extInv := extInv) hI6 extMono (by decide)
              (liveExprIn_liveObjAtH he6) (liveExprIn_liveObjAtH ha6) (Or.inl rfl)
              fun H7 m7 hext hI7 => UnivV2LiveKissatHitDefEqBase.khd_rdErr hI7 fun ec =>
                hDec3Err (ec' := if ec ≠ 0#32 then ec else 10#32)
                  (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1
                    (khd_msStep_mask_trans (akf_inv_to_ms hI5) hMs56
                      (msStep_mask (UnivTcTotalTermBase.msStep_of_heapExt hext))))))
                  hI7))), fun _ _ hp => hp⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hI6 := hT6 rfl
      have hft6 : LiveExprIn H6 ft0 (.forallE bn dom body bi) :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs56
          (TwoZoneReach.root (by
            unfold rcSupp rcFull rcAdd1; split <;> simp_all <;> omega))
          (liveExprIn_mask_iff.mpr hft5_keep))
      have harg6 : LiveExprIn H6 argP4 argE :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs56
          (rcReachMs_mask_iff.mpr hRarg5)
          (liveExprIn_mask_iff.mpr harg5))
      rcases hft6 with ⟨_, _, fb6, hcFt6, _, _, hfbL6⟩
      have hGetB := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
        (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
          (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = fb6 ∧ m' = m6)
            (msReach_to_liveHeapInv (akf_inv_to_ms hI6)) hcFt6 (i := 2) (by simp)
            (by decide) ⟨rfl, rfl⟩))
      refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
        hGetB, ?_⟩
      rintro ⟨fb6', ⟨⟩⟩ m6a ⟨hEqB, hm6a⟩; dsimp only at hEqB; subst fb6'; subst m6a
      -- 5. `lk_expr_instantiate1(rt, fb6, argP4)` → `res : resE`!
      refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_instantiate1" [i64, i64, i64] [i64])
        (by mext) (hLiftExt (ex := Extern.mk "lk_expr_instantiate1" [i64, i64, i64] [i64])
          (by mext) (by decide) (by decide)
          (akf_inst1_ok hM0 hI6 extMono extFramed hfbL6 harg6
            fun res H7 m7 hMs67 hI7 hL7 => ?_)), fun _ _ hp => hp⟩
      dsimp only [mAdoptExpr]
      by_cases hres0 : res = 0#64
      · subst hres0; rw [ite_eq_left rfl] at hI7 ⊢
        exact akf_failOom_ok
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI7
          fun ec m8 hI8 => hDec3Err (ec' := ec) (msStep_weaken_add1 (msStep_weaken_add1
            (msStep_weaken_add1 (khd_msStep_mask_trans (akf_inv_to_ms hI5) hMs56 hMs67))))
            (akf_inv_to_ms hI8)
      · rw [ite_eq_right hres0] at hI7 ⊢
        have hResL : LiveExprIn H7 res resE := by rw [← hInst]; exact hL7 hres0
        have hSw : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) res =
            rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R res) ft0) ft0) aType := by
          funext q; dsimp only [rcAdd1]; split <;> split <;> split <;> omega
        rw [hSw] at hI7
        exact akf_decObj_ok (extInv := extInv) extMono extFramed
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI7
          fun H8 m8 hMs78 hI8 => akf_decObj_ok (extInv := extInv) extMono extFramed
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI8
            fun H9 m9 hMs89 hI9 => akf_decObj_ok (extInv := extInv) extMono extFramed
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI9
              fun H10 m10 hMs910 hI10 =>
                have hMs710 : MsStep cfgMs.R_env (rcAdd1 R res) (lkHeapMaskTwoZone H7)
                    (lkHeapMaskTwoZone H10) :=
                  kfa_msStep_mask_trans_sub (akf_inv_to_ms hI7)
                    (fun q hq => by unfold rcSupp rcFull rcAdd1 at hq ⊢; omega)
                    (msStep_weaken_add1 (msStep_weaken_add1 hMs78))
                    (kf_msStep_trans_add2 (akf_inv_to_ms hI8)
                      (msStep_weaken_add1 hMs89) hMs910)
                ⟨H10, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs05
                  (kfa_msStep_mask_trans_sub (akf_inv_to_ms hI5)
                    (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
                    hMs56R
                    (kfa_msStep_mask_trans_sub (akf_inv_to_ms hI6)
                      (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
                      (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hMs67)))
                      (msStep_weaken_add1 hMs710))),
                 (fun h => by cases h),
                 fun _ => ⟨hres0, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs710
                   (TwoZoneReach.root (by
                     simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
                   (liveExprIn_mask_iff.mpr hResL)), hI10⟩⟩
  have hRunEq : ∀ {m5c},
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H5
        (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) A F d kf' m5c →
      ∀ {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop},
        (∀ ec H6 m6, MsStep cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType)
          (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) →
          SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
            (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) A F d kf' m6 → onErr ec m6) →
        (∀ eq H6 m6, MsStep cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType)
          (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) →
          (eq = true → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
            (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) A F d kf' m6) →
          (eq = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
            (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) A F d kf' m6) →
          onOk eq m6) →
        inferIsDefEqCall (lkTcFullStepPrev Γext N2) cfgMs.tc aType dP5 onErr onOk m5c := by
    intro m5c hI5c onErr onOk hOnE hOnO
    dsimp only [inferIsDefEqCall]
    let Qde : Post [i32] := fun (r, ()) m6 => ∃ H6,
      MsStep cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType)
        (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) ∧
      (r = 1#32 → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
        (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) A F d kf' m6) ∧
      (r ≠ 1#32 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
        (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) A F d kf' m6)
    refine ⟨Qde, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnDeq),
      (lkTcFullRecBelow_iff Γext (N2 + 1) _ _ _ _ _ _ _).mpr ⟨dEq, by omega,
        hEq hI5c haL5 hdL5 hRa5 hRd5
          fun _ H6 m6 hMs6 hT6 hF6 => ⟨H6, hMs6, hT6, hF6⟩⟩⟩, ?_⟩
    rintro ⟨r, ⟨⟩⟩ m6 ⟨H6, hMs6, hT6, hF6⟩
    by_cases hr2 : r = 2#32
    · rw [ite_eq_left hr2]
      exact UnivV2LiveKissatHitDefEqInfer.khds_tcErrCode_inv
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        (hF6 (by rw [hr2]; decide)) (by decide) fun ec m7 hI7 => hOnE ec H6 m7 hMs6 hI7
    · rw [ite_eq_right hr2]
      by_cases hr1 : r = 1#32
      · subst hr1; simp only [decide_true]
        exact hOnO true H6 m6 hMs6 (fun _ => hT6 rfl) (fun h => by cases h)
      · simp only [hr1, decide_false]
        exact hOnO false H6 m6 hMs6 (fun h => by cases h) fun _ => hF6 hr1
  by_cases her : er5 ≠ 0#32
  · rw [ite_eq_left her]
    exact akf_updEr_ok hI5 fun prevEr m5c hI5c =>
      hRunEq hI5c
        (fun ec H6 m6 hMs6 hI6 => kf_wrEr_ms hI6 fun m7 hI7 =>
          hDec3Err (ec' := ec)
            (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hMs6))) hI7)
        (fun eq H6 m6 hMs6 hT6 hF6 => by
          cases eq
          · exact kf_wrEr_ms (hF6 rfl) fun m7 hI7 =>
              hAfterEq hMs6 (fun h => by cases h) (fun _ => hI7)
          · exact akf_wrEr_ok (hT6 rfl) fun m7 hI7 =>
              hAfterEq hMs6 (fun _ => hI7) (fun h => by cases h))
  · rw [ite_eq_right her]
    exact hRunEq hI5
      (fun ec H6 m6 hMs6 hI6 =>
        hDec3Err (ec' := ec)
          (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hMs6))) hI6)
      (fun eq H6 m6 hMs6 hT6 hF6 => hAfterEq hMs6 hT6 hF6)

/-- **Generic Binary `.app` Inference (`io = false`)** at depth `N` (`4 ≤ N`, `dF + 1 < N`,
`dA + 1 < N`, `dEq + 1 < N`): executes `lean__tc_infer_type_core(rt, tc, e, false)` on
`e = .app fnE argE`, verifying `fnE : ∀ bn : dom, body`, `argE : aTy`, `aTy =?= dom`, and
`body[0 := argE]`, inserting into `mInfer` and preserving `AkfTcInv`! -/
theorem akf_inferApp_step_ok
    {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H R A F d kf N dF dA dEq
     e fnE argE bn dom body bi aTy resE m}
    {Q : Post [.bool, i64, i32]}
    (hM0 : cfgMs.M = 0)
    (hN4 : 4 ≤ N) (hdF : dF + 1 < N) (hdA : dA + 1 < N) (hdEq : dEq + 1 < N)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e (.app fnE argE)) (hRe : RcReachMs cfgMs.R_env R H e)
    (hInst : body.instantiatePure 0 [argE] false = resE)
    (hExp : akfExpectedTy progNat fuelNat workCap (.app fnE argE) = some resE)
    (hFn : ∀ {kf' fnP m0} {Qf : Post [.bool, i64, i32]},
      kf' + 1 ≤ kf → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F
        d kf' m0 →
      LiveExprIn H fnP fnE → RcReachMs cfgMs.R_env R H fnP →
      (∀ ok r ec H1 m1, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) →
        (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf' m1) →
        (ok = true → r ≠ 0#64 ∧ LiveExprIn H1 r (.forallE bn dom body bi) ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R r) A F
            d kf' m1) →
        Qf (ok, r, ec, ()) m1) →
      lkTcFullRecEnv Γext dF "lean__tc_infer_type_core" [i64, i64, i64, .bool] [.bool, i64, i32]
        (cfgMs.rt, cfgMs.tc, fnP, false, ()) m0 Qf (fun _ _ _ _ => False))
    (hArg : ∀ {kf' H1 R1 argP m1} {Qa : Post [.bool, i64, i32]},
      kf' + 1 ≤ kf →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 R1 A F d kf' m1 →
      LiveExprIn H1 argP argE → RcReachMs cfgMs.R_env R1 H1 argP →
      (∀ ok r ec H2 m2, MsStep cfgMs.R_env R1 (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2) →
        (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H2 R1 A F d kf' m2) →
        (ok = true → r ≠ 0#64 ∧ LiveExprIn H2 r aTy ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H2 (rcAdd1 R1 r) A
            F d kf' m2) →
        Qa (ok, r, ec, ()) m2) →
      lkTcFullRecEnv Γext dA "lean__tc_infer_type_core" [i64, i64, i64, .bool] [.bool, i64, i32]
        (cfgMs.rt, cfgMs.tc, argP, false, ()) m1 Qa (fun _ _ _ _ => False))
    (hEq : ∀ {kf' H2 R2 aP dP m2} {Qe : Post [i32]},
      kf' + 1 ≤ kf →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H2 R2 A F d kf' m2 →
      LiveExprIn H2 aP aTy → LiveExprIn H2 dP dom →
      RcReachMs cfgMs.R_env R2 H2 aP → RcReachMs cfgMs.R_env R2 H2 dP →
      (∀ res H3 m3, MsStep cfgMs.R_env R2 (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H3) →
        (res = 1#32 → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H3 R2 A
          F d kf' m3) →
        (res ≠ 1#32 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R2 A F d kf' m3) →
        Qe (res, ()) m3) →
      lkTcFullRecEnv Γext dEq "lk_tc_is_def_eq" [i64, i64, i64] [i32]
        (cfgMs.tc, aP, dP, ()) m2 Qe (fun _ _ _ _ => False))
    (hQ : ∀ ok r ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r resE ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R r) A F d
          kf m') →
      Q (ok, r, ec, ()) m') :
    lkTcFullRecEnv Γext N "lean__tc_infer_type_core" [i64, i64, i64, .bool] [.bool, i64, i32]
      (cfgMs.rt, cfgMs.tc, e, false, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnCore : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnApp : lean__tc_infer_app ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mfn
  have hFnPi : lk_tc_ensure_pi_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  obtain ⟨N1, rfl⟩ : ∃ N1, N = N1 + 1 := ⟨N - 1, by omega⟩
  obtain ⟨N2, rfl⟩ : ∃ N2, N1 = N2 + 1 := ⟨N1 - 1, by omega⟩
  refine lkTcFullRecEnv_core_intro hFnCore ?_
  change leanTcInferTypeCoreSpec (lkTcFullStepPrev Γext (N2 + 1))
    (cfgMs.rt, cfgMs.tc, e, false, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcInferTypeCoreSpec]
  have hHlb := hLiftExt (ex := Extern.mk "lk_expr_has_loose_bvars" [i64] [i32]) (by mext)
    (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.hasLooseBvars_has (e, ()) m (fun _ m' => m' = m) _ (by
      obtain ⟨hdr, R0, hda⟩ :=
        lkLiveHeapInv_extract_expr_data (msReach_to_liveHeapInv (akf_inv_to_ms hm)) he
      exact ⟨hdr, (LkExpr.app fnE argE).data, R0, hda, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_has_loose_bvars" [i64] [i32]) (by mext) hHlb, ?_⟩
  rintro ⟨hlb, ⟨⟩⟩ m0 hm0; subst hm0
  by_cases hlb0 : hlb ≠ 0#32
  · rw [ite_eq_left hlb0]
    exact akf_fail_ok (extInv := extInv) extMono
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm (by decide)
      (liveExprIn_liveObjAtH he) (Or.inl rfl) (Or.inl rfl)
      fun ec H1 m1 hMs1 hI1 => hQ false 0#64 ec H1 m1 hMs1 (fun _ => hI1) (fun h => by cases h)
  rw [ite_eq_right hlb0]
  refine akf_scopedEnter_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm
    (fun m1 hI1 => akf_tcErrCode_ok
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI1 (by decide)
      fun ec m2 hI2 => hQ false 0#64 ec H m2 (msStep_refl _ _ _) (fun _ => akf_inv_to_ms hI2)
        (fun h => by cases h))
    fun kf' m1 hkf' hI1 => ?_
  have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) (by decide)
    (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
      (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (akf_inv_to_ms hI1) rfl))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
  rintro ⟨⟩ m1a hm1a; subst hm1a
  obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI1)
  refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [leanTcInferCoreCache]
  have hFind := hLiftExt (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_extra (by mem_extra_idx_kfa 32) _ _ _ _
      (akf_mapFind_infer_ok (slot := .infer) (Or.inl rfl) hI1 he
        (Q := fun (hit, ()) m2 =>
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf' m2 ∧
          (hit ≠ 0#64 → hit ≠ 2#64 →
            ∃ vE, LiveExprIn H hit vE ∧ akfExpectedTy progNat fuelNat workCap (.app fnE argE) = some
              vE))
        fun _ _ hI2 hHit => ⟨hI2, hHit⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64]) (by mext)
    hFind, ?_⟩
  rintro ⟨hit, ⟨⟩⟩ m2 ⟨hI2, hHit⟩
  by_cases h2 : hit = 2#64
  · rw [ite_eq_left h2]
    exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
      fun ec m3 hI3 => akf_recExit_ok hI3 fun m4 hI4 =>
        hQ false 0#64 ec H m4 (msStep_refl _ _ _)
          (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI4)) (fun h => by cases h)
  · rw [ite_eq_right h2]
    by_cases h0 : hit ≠ 0#64
    · rw [ite_eq_left h0]
      obtain ⟨vE, hvL, hvExp⟩ := hHit h0 h2
      have hVEq : vE = resE := by rw [hExp] at hvExp; injection hvExp with h; exact h.symm
      subst hVEq
      exact ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
        (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
          (akf_inc_expr_ok (extInv := extInv) extMono hI2 hvL fun H3 m3 hMs3 hv3 hI3 =>
            akf_recExit_ok hI3 fun m4 hI4 =>
              hQ true hit 0#32 H3 m4 hMs3 (fun h => by cases h) fun _ =>
                ⟨h0, hv3, akf_inv_fuel_le (by omega) hI4⟩)), fun _ _ hp => hp⟩
    · rw [ite_eq_right h0]
      have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
        (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
          (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 5#32 ∧ m' = m2)
            (msReach_to_liveHeapInv (akf_inv_to_ms hI2)) he ⟨rfl, rfl⟩))
      refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m2a ⟨rfl, hm2a⟩; subst m2a
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl]
      let Qa : Post [.bool, i64, i32] := fun (ok, r, _, ()) m3 => ∃ H3,
        MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
        (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F d kf' m3) ∧
        (ok = true → r ≠ 0#64 ∧ LiveExprIn H3 r resE ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H3 (rcAdd1 R r) A F
            d kf' m3)
      refine ⟨Qa, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_inferRem hFnApp),
        (lkTcFullRecBelow_iff Γext (N2 + 2) _ _ _ _ _ _ _).mpr ⟨N2 + 1, by omega,
          lkTcFullRecEnv_inferRem_intro hFnApp ?_⟩⟩, ?_⟩
      · change leanTcInferAppSpec (lkTcFullStepPrev Γext N2) (cfgMs.rt, cfgMs.tc, e, false, ()) m2
          Qa (fun _ _ _ _ => False)
        dsimp only [leanTcInferAppSpec]; rw [ite_eq_left rfl]
        have he_keep := he
        rcases he with ⟨fnP, argP, hcE, hfnL, hargL⟩
        have hRfn : RcReachMs cfgMs.R_env R H fnP :=
          UnivTcTotalTermBase.rcReachMs_child_ctor hRe hcE (by simp)
        have hRarg : RcReachMs cfgMs.R_env R H argP :=
          UnivTcTotalTermBase.rcReachMs_child_ctor hRe hcE (by simp)
        have hGet0 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
          (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
            (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = fnP ∧ m' = m2)
              (msReach_to_liveHeapInv (akf_inv_to_ms hI2)) hcE (i := 0) (by simp) (by decide)
              ⟨rfl, rfl⟩))
        refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGet0, ?_⟩
        rintro ⟨fnP', ⟨⟩⟩ m2b ⟨hEqF, hm2b⟩; dsimp only at hEqF; subst fnP'; subst m2b
        -- 1. Infer `fnP` → `ft0 : .forallE bn dom body bi`
        let Qf0 : Post [.bool, i64, i32] := fun (ok0, ft0, _, ()) m3 => ∃ H3,
          MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
          (ok0 = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F d kf' m3) ∧
          (ok0 = true → ft0 ≠ 0#64 ∧ LiveExprIn H3 ft0 (.forallE bn dom body bi) ∧
            AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H3 (rcAdd1 R ft0)
              A F d kf' m3)
        refine ⟨Qf0, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnCore),
          (lkTcFullRecBelow_iff Γext (N2 + 1) _ _ _ _ _ _ _).mpr ⟨dF, by omega,
            hFn hkf' hI2 hfnL hRfn fun _ _ _ H3 m3 hMs3 hF3 hT3 => ⟨H3, hMs3, hF3, hT3⟩⟩⟩, ?_⟩
        rintro ⟨ok0, ft0, _, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
        cases ok0
        · simp only [↓reduceIte]; exact ⟨H3, hMs3, fun _ => hF3 rfl, fun h => by cases h⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hft0, hftL, hI3⟩ := hT3 rfl
          -- 2. `inferEnsurePiCall(rt, tc, ft0, e)` → `fType = ft0`!
          dsimp only [inferEnsurePiCall]
          let Qpi : Post [i64] := fun (raw, ()) m4 => ∃ H4,
            MsStep cfgMs.R_env (rcAdd1 R ft0) (lkHeapMaskTwoZone H3) (lkHeapMaskTwoZone H4) ∧
            raw = ft0 ∧
            AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H4 (rcAdd1
              (rcAdd1 R ft0) ft0)
              A F d kf' m4
          refine ⟨Qpi, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnPi),
            (lkTcFullRecBelow_iff Γext (N2 + 1) _ _ _ _ _ _ _).mpr ⟨2, by omega,
              akf_lkEnsurePiCore_pi_ok (extInv := extInv) extMono hLiftExt hI3 hftL
                fun H4 m4 hMs4 hI4 => ⟨H4, hMs4, rfl, hI4⟩⟩⟩, ?_⟩
          rintro ⟨fType, ⟨⟩⟩ m4 ⟨H4, hMs4, hEqFt, hI4⟩; subst fType
          have hMs04 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) :=
            khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3 (msStep_weaken_add1 hMs4)
          refine akf_adoptErrNe0_nz (extInv := extInv) extMono extFramed
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hft0 hI4
            (fun _ H5 m5 _ hMs5 hI5 => akf_decObj_ok (extInv := extInv) extMono extFramed
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI5
              fun H6 m6 hMs6 hI6 =>
                ⟨H6, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs04
                  (kf_msStep_trans_add2 (akf_inv_to_ms hI4) (msStep_weaken_add1 hMs5) hMs6),
                 fun _ => akf_inv_to_ms hI6, (fun h => by cases h)⟩) ?_
          have he4 : LiveExprIn H4 e (.app fnE argE) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs04 (rcReachMs_mask_iff.mpr hRe)
              (liveExprIn_mask_iff.mpr he_keep))
          have hft4 : LiveExprIn H4 ft0 (.forallE bn dom body bi) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4
              (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; rw [ite_eq_left rfl]; omega))
              (liveExprIn_mask_iff.mpr hftL))
          rcases he4 with ⟨_, argP4, hcE4, _, hargL4⟩
          have hRarg4 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R ft0) ft0) H4 argP4 :=
            UnivTcTotalTermBase.rcReachMs_child_ctor
              (UnivTcTotalTermBase.rcReachMs_add1 (UnivTcTotalTermBase.rcReachMs_add1
                (kf_rcReachMs_step (akf_inv_to_ms hI2) hMs04 hRe))) hcE4 (by simp)
          have hGet1 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
            (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
              (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = argP4 ∧ m' = m4)
                (msReach_to_liveHeapInv (akf_inv_to_ms hI4)) hcE4 (i := 1) (by simp) (by decide)
                ⟨rfl, rfl⟩))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGet1, ?_⟩
          rintro ⟨argP4', ⟨⟩⟩ m4a ⟨hEqA, hm4a⟩; dsimp only at hEqA; subst argP4'; subst m4a
          -- 3. Infer `argP4` → `aType : aTy`
          let Qa0 : Post [.bool, i64, i32] := fun (okA, aType, _, ()) m5 => ∃ H5,
            MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R ft0) ft0) (lkHeapMaskTwoZone H4)
              (lkHeapMaskTwoZone H5) ∧
            (okA = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H5
              (rcAdd1 (rcAdd1 R ft0) ft0) A F d kf' m5) ∧
            (okA = true → aType ≠ 0#64 ∧ LiveExprIn H5 aType aTy ∧
              AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H5
                (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) A F d kf' m5)
          refine ⟨Qa0, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnCore),
            (lkTcFullRecBelow_iff Γext (N2 + 1) _ _ _ _ _ _ _).mpr ⟨dA, by omega,
              hArg hkf' hI4 hargL4 hRarg4 fun _ _ _ H5 m5 hMs5 hF5 hT5 =>
                ⟨H5, hMs5, hF5, hT5⟩⟩⟩, ?_⟩
          rintro ⟨okA, aType, _, ⟨⟩⟩ m5 ⟨H5, hMs5, hF5, hT5⟩
          have hMs05 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
            khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs04
              (msStep_weaken_add1 (msStep_weaken_add1 hMs5))
          cases okA
          · simp only [↓reduceIte]
            exact khds_decObj_inv (extInv := extInv) extMono extFramed
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF5 rfl)
              fun H6 m6 hMs6 hI6 => khds_decObj_inv (extInv := extInv) extMono extFramed
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI6
                fun H7 m7 hMs7 hI7 =>
                  ⟨H7, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs05
                    (kf_msStep_trans_add2 (hF5 rfl) (msStep_weaken_add1 hMs6) hMs7),
                   fun _ => hI7, fun h => by cases h⟩
          · simp only [Bool.true_eq_false, ↓reduceIte]
            obtain ⟨ha0, haL5, hI5⟩ := hT5 rfl
            have hft5 : LiveExprIn H5 ft0 (.forallE bn dom body bi) :=
              liveExprIn_mask_iff.mp (liveExprIn_msStep hMs5
                (TwoZoneReach.root (by
                  simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
                (liveExprIn_mask_iff.mpr hft4))
            have hft5_keep := hft5
            rcases hft5 with ⟨_, dP5, fb5, hcFt5, _, hdL5, hfbL5⟩
            have hRd5 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) H5 dP5 :=
              UnivTcTotalTermBase.rcReachMs_child_ctor (TwoZoneReach.root (by
                unfold rcSupp rcFull rcAdd1; split <;> simp_all <;> omega))
                hcFt5 (by simp)
            have hRa5 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R ft0) ft0) aType) H5 aType :=
              TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
            have hGetD := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
              (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
                (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = dP5 ∧ m' = m5)
                  (msReach_to_liveHeapInv (akf_inv_to_ms hI5)) hcFt5 (i := 1) (by simp) (by decide)
                  ⟨rfl, rfl⟩))
            refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGetD, ?_⟩
            rintro ⟨dP5', ⟨⟩⟩ m5a ⟨hEqD, hm5a⟩; dsimp only at hEqD; subst dP5'; subst m5a
            have harg5 : LiveExprIn H5 argP4 argE :=
              liveExprIn_mask_iff.mp (liveExprIn_msStep hMs5 (rcReachMs_mask_iff.mpr hRarg4)
                (liveExprIn_mask_iff.mpr hargL4))
            exact kfa_inferApp_afterArg_ok (extInv := extInv) (N2 := N2) hM0 (by omega)
              extMono extFramed hLiftExt hI2 he_keep hRe hInst hMs05 hI5 haL5 hdL5 hft5_keep harg5
              (UnivTcTotalTermBase.rcReachMs_add1
                (kf_rcReachMs_step (akf_inv_to_ms hI4) hMs5 hRarg4))
              hRa5 hRd5 (fun hI' ha' hd' hRa' hRd' hQe => hEq hkf' hI' ha' hd' hRa' hRd' hQe)
      · -- Post-`lean__tc_infer_app` in `leanTcInferCoreCache` (`afterT` → `map_insert`)!
        rintro ⟨ok, r, ec, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
        cases ok
        · simp only [↓reduceIte]
          exact khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            (khds_recExit_inv (hF3 rfl) fun m4 hI4 =>
              hQ false 0#64 ec H3 m4 hMs3 (fun _ => msReach_fuel_le (by omega) hI4)
                (fun h => by cases h))
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hr0, hrL, hI3⟩ := hT3 rfl
          have he3 : LiveExprIn H3 e (.app fnE argE) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3 (rcReachMs_mask_iff.mpr hRe)
              (liveExprIn_mask_iff.mpr he))
          exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            ⟨_, hLiftP (ex := Extern.mk "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32])
              (by mext) (hLiftExt (ex := Extern.mk "lk_expr_map_insert"
                [i64, i64, i64, i64, i64] [i32]) (by mext) (by decide) (by decide)
                (sfMpzBoundLe_lift_extra (by mem_extra_idx_kfa 33) _ _ _ _
                  (akf_mapInsert_infer_ok (slot := .infer) (Or.inl rfl) hI3 extMono extFramed
                    he3 hrL hExp fun ins H4 m4 hMs4 hI4 => by
                      dsimp only
                      have hMs04 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H)
                          (lkHeapMaskTwoZone H4) :=
                        khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3 (msStep_weaken_add1 hMs4)
                      by_cases hi2 : ins = 2#32
                      · rw [ite_eq_left hi2]
                        exact akf_failOom_ok
                          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
                          fun ec5 m5 hI5 => akf_decObj_ok (extInv := extInv) extMono extFramed
                            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI5
                            fun H6 m6 hMs6 hI6 => akf_recExit_ok hI6 fun m7 hI7 =>
                              hQ false 0#64 ec5 H6 m7
                                (khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs04 hMs6)
                                (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI7))
                                (fun h => by cases h)
                      · rw [ite_eq_right hi2]
                        exact akf_recExit_ok hI4 fun m5 hI5 =>
                          hQ true r 0#32 H4 m5 hMs04 (fun h => by cases h) fun _ =>
                            ⟨hr0, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4
                                (TwoZoneReach.root (by
                                  simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
                                (liveExprIn_mask_iff.mpr hrL)),
                              akf_inv_fuel_le (by omega) hI5⟩))),
              fun _ _ hp => hp⟩

end

/-! ## 2. Concrete App-Spine Chains (`ByteArray.mk`, `(akfCallExpr progNat fuelNat workCap)`,
    `thmType`, `thmVal`) -/

private theorem kfa_quickEqv_adapter
    {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H R A F d kf t tE
      s sE t' T m}
    {Q : Post [i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (ht : LiveExprIn H t tE) (hs : LiveExprIn H s sE) (hEqv : tE.eqv sE = true)
    (htr : TrExprS env lkenv [] .empty tE t')
    (hTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t' T)
    (hQ : ∀ res H' m', MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (res = 1#32 → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' R A F
        d kf m') →
      (res ≠ 1#32 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      Q (res, ()) m') :
    lkTcFullRecEnv Γext 4 "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False) :=
  akf_lkIsDefEq_quickEqv_ok (extInv := extInv) extMono hLiftExt hm ht hs hEqv htr hTy
    fun res H' m' hMs hI _ => hQ res H' m' hMs (fun _ => hI) (fun _ => akf_inv_to_ms hI)

private theorem kfa_infer_baMk_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet : Nat}
    {bud env oc lkenv cfgMs rawBase extInv H R A F d kf e n m} {Q : Post [.bool, i64, i32]}
    (hM0 : cfgMs.M = 0) (hLkenvEq : cfgMs.lkenv = lkenv)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env) (hEqEnv : KfEqEnvOk
      bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e (lkV2BaMkApp (.lit (.natVal n)))) (hRe : RcReachMs cfgMs.R_env R H e)
    (hQ : ∀ ok r ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r (.const (lkStrName1 "ByteArray") []) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R r) A F d
          kf m') →
      Q (ok, r, ec, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 6 "lean__tc_infer_type_core" [i64, i64, i64, .bool]
      [.bool, i64, i32] (cfgMs.rt, cfgMs.tc, e, false, ()) m Q (fun _ _ _ _ => False) := by
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kB
          ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  exact akf_inferApp_step_ok (extInv := extInv) (dF := 2) (dA := 2) (dEq := 4)
    (body := .const (lkStrName1 "ByteArray") []) hM0 (by omega)
    (by omega) (by omega) (by omega) extMono extFramed hLiftExt hm he hRe rfl
    (by simp [UnivV2AccelSoundBase.lkV2BaMkConst, UnivV2AccelSoundBase.lkV2BaMkName,
      akfExpectedTy, LkExpr.instantiatePure])
    (fun _ hI hfn hRfn hQf => akf_inferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax
      hLkenvEq extMono extFramed hPins hEqEnv hI hfn hRfn (Or.inr (Or.inr ⟨_, _, rfl⟩))
      (kfa_expTy_const_baMk progNat fuelNat workCap) hQf)
    (fun _ hI harg hRarg hQa => akf_inferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax
      hLkenvEq extMono extFramed hPins hEqEnv hI harg hRarg (Or.inl ⟨_, rfl⟩)
      (by simp [akfExpectedTy]) hQa)
    (fun _ hI ha hd _ _ hQe => kfa_quickEqv_adapter (extInv := extInv) extMono hLiftExt hI ha hd
      (kfa_eqv_const_refl _ _) (.const rfl) (kfa_hasType_nat hRecs) hQe) hQ

private theorem kfa_infer_unsatCall_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB4 : minFloor + 4 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase H R A F kf e m} {Q : Post
      [.bool, i64, i32]}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hM0 : cfgMs.M = 0) (hLkenvEq : cfgMs.lkenv = lkenv)
    (hHooksNe : cfgMs.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env) (hEqEnv : KfEqEnvOk
      bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
        F_outer 0#32) H R A F 0 kf m)
    (he : LiveExprIn H e (akfCallExpr progNat fuelNat workCap)) (hRe : RcReachMs cfgMs.R_env R H e)
    (hQ : ∀ ok r ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
          F_outer 0#32) H' R A F 0 kf m') →
      (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r (.const (lkStrName1 "UInt64") []) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
          (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
            mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
            F_outer 0#32) H' (rcAdd1 R r) A F 0 kf m') →
      Q (ok, r, ec, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 16 "lean__tc_infer_type_core" [i64, i64, i64, .bool]
      [.bool, i64, i32] (cfgMs.rt, cfgMs.tc, e, false, ()) m Q (fun _ _ _ _ => False) := by
  let extInv := SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg
    mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
    F_outer 0#32
  have hkB3 : minFloor + 3 * stepCost ≤ kB := by omega
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kB
          ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  obtain ⟨wpV, htrWp, hTyWp⟩ := kfa_hasType_wpApp (oc := oc) (lkenv := lkenv) hRecs
  -- Arg 1 (`kfEvApp1`, depth 6)
  have hApp1 : ∀ {kf1 H1 R1 p1 m1} {Q1 : Post [.bool, i64, i32]},
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 R1 A F 0 kf1 m1 →
      LiveExprIn H1 p1 kfEvApp1 → RcReachMs cfgMs.R_env R1 H1 p1 →
      (∀ ok r ec H' m', MsStep cfgMs.R_env R1 (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H') →
        (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R1 A F 0 kf1 m') →
        (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r kfEvPi1 ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R1 r) A
            F 0 kf1 m') →
        Q1 (ok, r, ec, ()) m') →
      lkTcFullRecEnv (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kB)
        6 "lean__tc_infer_type_core" [i64, i64, i64, .bool] [.bool, i64, i32]
        (cfgMs.rt, cfgMs.tc, p1, false, ()) m1 Q1 (fun _ _ _ _ => False) := by
    intro kf1 H1 R1 p1 m1 Q1 hI1 hp1 hRp1 hQ1
    exact akf_inferApp_step_ok (extInv := extInv) (dF := 2) (dA := 2) (dEq := 4) hM0 (by omega)
      (by omega) (by omega) (by omega) hExtM hExtF hLiftExt hI1 hp1 hRp1
      (by simp [kfEvPi1, LkExpr.instantiatePure, LkExpr.liftLooseBVarsPure])
      (kfa_expTy_evApp1 progNat fuelNat workCap)
      (fun _ hI hfn hRfn hQf => akf_inferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax
        hLkenvEq hExtM hExtF hPins hEqEnv hI hfn hRfn (Or.inr (Or.inr ⟨_, _, rfl⟩))
        (kfa_expTy_const_evalNb progNat fuelNat workCap) hQf)
      (fun _ hI harg hRarg hQa => akf_inferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax
        hLkenvEq hExtM hExtF hPins hEqEnv hI harg hRarg (Or.inl ⟨_, rfl⟩)
        (by simp [akfExpectedTy]) hQa)
      (fun _ hI ha hd _ _ hQe => kfa_quickEqv_adapter (extInv := extInv) hExtM hLiftExt hI ha hd
        (kfa_eqv_const_refl _ _) (TrExprS.const rfl) (kfa_hasType_str hRecs) hQe) hQ1
  -- Arg 2 (`(akfEvApp2 progNat)`, depth 8)
  have hApp2 : ∀ {kf1 H1 R1 p1 m1} {Q1 : Post [.bool, i64, i32]},
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 R1 A F 0 kf1 m1 →
      LiveExprIn H1 p1 (akfEvApp2 progNat) → RcReachMs cfgMs.R_env R1 H1 p1 →
      (∀ ok r ec H' m', MsStep cfgMs.R_env R1 (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H') →
        (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R1 A F 0 kf1 m') →
        (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r (akfEvPi2 progNat) ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R1 r) A
            F 0 kf1 m') →
        Q1 (ok, r, ec, ()) m') →
      lkTcFullRecEnv (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kB)
        8 "lean__tc_infer_type_core" [i64, i64, i64, .bool] [.bool, i64, i32]
        (cfgMs.rt, cfgMs.tc, p1, false, ()) m1 Q1 (fun _ _ _ _ => False) := by
    intro kf1 H1 R1 p1 m1 Q1 hI1 hp1 hRp1 hQ1
    exact akf_inferApp_step_ok (extInv := extInv) (dF := 6) (dA := 6) (dEq := 4) hM0 (by omega)
      (by omega) (by omega) (by omega) hExtM hExtF hLiftExt hI1 hp1 hRp1
      (by simp [akfEvPi2, lkV2BaMkApp, UnivV2AccelSoundBase.lkV2BaMkConst,
        LkExpr.instantiatePure, LkExpr.liftLooseBVarsPure])
      (kfa_expTy_evApp2 progNat fuelNat workCap)
      (fun _ hI hfn hRfn hQf => hApp1 hI hfn hRfn hQf)
      (fun _ hI harg hRarg hQa => kfa_infer_baMk_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax
        hM0 hLkenvEq hExtM hExtF hPins hRecs hEqEnv hI harg hRarg hQa)
      (fun _ hI ha hd _ _ hQe => kfa_quickEqv_adapter (extInv := extInv) hExtM hLiftExt hI ha hd
        (kfa_eqv_const_refl _ _) (TrExprS.const rfl) (kfa_hasType_ba hRecs) hQe) hQ1
  -- Arg 3 (`(akfEvApp3 progNat fuelNat)`, depth 10)
  have hApp3 : ∀ {kf1 H1 R1 p1 m1} {Q1 : Post [.bool, i64, i32]},
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 R1 A F 0 kf1 m1 →
      LiveExprIn H1 p1 (akfEvApp3 progNat fuelNat) → RcReachMs cfgMs.R_env R1 H1 p1 →
      (∀ ok r ec H' m', MsStep cfgMs.R_env R1 (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H') →
        (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R1 A F 0 kf1 m') →
        (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r (akfEvPi3 progNat fuelNat) ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R1 r) A
            F 0 kf1 m') →
        Q1 (ok, r, ec, ()) m') →
      lkTcFullRecEnv (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kB)
        10 "lean__tc_infer_type_core" [i64, i64, i64, .bool] [.bool, i64, i32]
        (cfgMs.rt, cfgMs.tc, p1, false, ()) m1 Q1 (fun _ _ _ _ => False) := by
    intro kf1 H1 R1 p1 m1 Q1 hI1 hp1 hRp1 hQ1
    exact akf_inferApp_step_ok (extInv := extInv) (dF := 8) (dA := 6) (dEq := 4) hM0 (by omega)
      (by omega) (by omega) (by omega) hExtM hExtF hLiftExt hI1 hp1 hRp1
      (by simp [akfEvPi3, lkV2BaMkApp, UnivV2AccelSoundBase.lkV2BaMkConst,
        LkExpr.instantiatePure, LkExpr.liftLooseBVarsPure])
      (kfa_expTy_evApp3 progNat fuelNat workCap)
      (fun _ hI hfn hRfn hQf => hApp2 hI hfn hRfn hQf)
      (fun _ hI harg hRarg hQa => kfa_infer_baMk_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax
        hM0 hLkenvEq hExtM hExtF hPins hRecs hEqEnv hI harg hRarg hQa)
      (fun _ hI ha hd _ _ hQe => kfa_quickEqv_adapter (extInv := extInv) hExtM hLiftExt hI ha hd
        (kfa_eqv_const_refl _ _) (TrExprS.const rfl) (kfa_hasType_ba hRecs) hQe) hQ1
  -- Arg 4 (`(akfEvApp4 progNat fuelNat workCap)`, depth 12, uses LIVE `akf_isDefEq_natU64_ok`!)
  have hApp4 : ∀ {kf1 H1 R1 p1 m1} {Q1 : Post [.bool, i64, i32]},
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 R1 A F 0 kf1 m1 →
      LiveExprIn H1 p1 (akfEvApp4 progNat fuelNat workCap) → RcReachMs cfgMs.R_env R1 H1 p1 →
      (∀ ok r ec H' m', MsStep cfgMs.R_env R1 (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H') →
        (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R1 A F 0 kf1 m') →
        (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r (akfEvPi4 progNat fuelNat workCap) ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R1 r) A
            F 0 kf1 m') →
        Q1 (ok, r, ec, ()) m') →
      lkTcFullRecEnv (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kB)
        12 "lean__tc_infer_type_core" [i64, i64, i64, .bool] [.bool, i64, i32]
        (cfgMs.rt, cfgMs.tc, p1, false, ()) m1 Q1 (fun _ _ _ _ => False) := by
    intro kf1 H1 R1 p1 m1 Q1 hI1 hp1 hRp1 hQ1
    exact akf_inferApp_step_ok (extInv := extInv) (dF := 10) (dA := 2) (dEq := 10) hM0 (by omega)
      (by omega) (by omega) (by omega) hExtM hExtF hLiftExt hI1 hp1 hRp1
      (by simp [akfEvPi4, kwPinWpCtorTypeArb, lkV2BaMkApp, UnivV2AccelSoundBase.lkV2BaMkConst,
        UnivV2AccelSoundBase.lkV2BaMkName, LkExpr.instantiatePure])
      (kfa_expTy_evApp4 progNat fuelNat workCap)
      (fun _ hI hfn hRfn hQf => hApp3 hI hfn hRfn hQf)
      (fun _ hI harg hRarg hQa => akf_inferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax
        hLkenvEq hExtM hExtF hPins hEqEnv hI harg hRarg (Or.inl ⟨_, rfl⟩)
        (by simp [akfExpectedTy]) hQa)
      (fun _ hI ha hd hRa hRd hQe => akf_isDefEq_natU64_ok api ro hΨM hΨLe hkB4 hkBmax hLkenvEq
        hHooksNe hCb0 hPins hRecs hEqEnv hI ha hd hRa hRd hQe) hQ1
  -- Arg 5 (`(akfCallExpr progNat fuelNat workCap)`, depth 16)
  exact akf_inferApp_step_ok (extInv := extInv) (dF := 12) (dA := 2) (dEq := 4) hM0 (by omega)
    (by omega) (by omega) (by omega) hExtM hExtF hLiftExt hm he hRe
    (by simp [LkExpr.instantiatePure])
    (kfa_expTy_unsatCall progNat fuelNat workCap)
    (fun _ hI hfn hRfn hQf => hApp4 hI hfn hRfn hQf)
    (fun _ hI harg hRarg hQa => akf_inferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax
      hLkenvEq hExtM hExtF hPins hEqEnv hI harg hRarg (Or.inr (Or.inr ⟨_, _, rfl⟩))
      (kfa_expTy_const_wpCtor progNat fuelNat workCap) hQa)
    (fun _ hI ha hd _ _ hQe => kfa_quickEqv_adapter (extInv := extInv) hExtM hLiftExt hI ha hd
      (kfa_eqv_wp_refl progNat fuelNat workCap) htrWp hTyWp hQe) hQ

public section
/-! ## 3. `io = true` App-Spine Inference & `lk_tc_is_prop` on `Eq.{1} Nat a b` -/

/-- `lean__tc_infer_type_core(rt, tc, e, true)` (depth `5`) on ANY `eE = Eq.{1} UInt64 a b`
with `akfExpectedTy progNat fuelNat workCap eE = some (.sort .zero)` (covers BOTH `akfThmType
    progNat fuelNat workCap claimRet` AND
`akfValTy claimRet`!): returns `.sort .zero` (`Prop`), preserving `AkfTcInv`! -/
theorem akf_inferEqApp_ioTrue_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase extInv H R A F d kf e aE bE m}
    {Q : Post [.bool, i64, i32]}
    (hM0 : cfgMs.M = 0) (hLkenvEq : cfgMs.lkenv = lkenv)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e (.app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero])
      (.const (lkStrName1 "Nat") [])) aE) bE))
    (hRe : RcReachMs cfgMs.R_env R H e)
    (hExp : akfExpectedTy progNat fuelNat workCap (.app (.app (.app (.const (lkStrName1 "Eq") [.succ
      .zero])
      (.const (lkStrName1 "Nat") [])) aE) bE) = some (.sort .zero))
    (hQ : ∀ ok r ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r (.sort .zero) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R r) A F d
          kf m') →
      Q (ok, r, ec, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 5 "lean__tc_infer_type_core" [i64, i64, i64, .bool]
      [.bool, i64, i32] (cfgMs.rt, cfgMs.tc, e, true, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  let eE := LkExpr.app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero])
    (.const (lkStrName1 "Nat") [])) aE) bE
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnCore : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnApp : lean__tc_infer_app ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnCore ?_
  change leanTcInferTypeCoreSpec (lkTcFullStepPrev Γext 4) (cfgMs.rt, cfgMs.tc, e, true, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcInferTypeCoreSpec]
  have hHlb := hLiftExt (ex := Extern.mk "lk_expr_has_loose_bvars" [i64] [i32]) (by mext)
    (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.hasLooseBvars_has (e, ()) m (fun _ m' => m' = m) _ (by
      obtain ⟨hdr, R0, hda⟩ :=
        lkLiveHeapInv_extract_expr_data (msReach_to_liveHeapInv (akf_inv_to_ms hm)) he
      exact ⟨hdr, eE.data, R0, hda, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_has_loose_bvars" [i64] [i32]) (by mext) hHlb, ?_⟩
  rintro ⟨hlb, ⟨⟩⟩ m0 hm0; subst hm0
  by_cases hlb0 : hlb ≠ 0#32
  · rw [ite_eq_left hlb0]
    exact akf_fail_ok (extInv := extInv) extMono
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm (by decide)
      (liveExprIn_liveObjAtH he) (Or.inl rfl) (Or.inl rfl)
      fun ec H1 m1 hMs1 hI1 => hQ false 0#64 ec H1 m1 hMs1 (fun _ => hI1) (fun h => by cases h)
  rw [ite_eq_right hlb0]
  refine akf_scopedEnter_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm
    (fun m1 hI1 => akf_tcErrCode_ok
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI1 (by decide)
      fun ec m2 hI2 => hQ false 0#64 ec H m2 (msStep_refl _ _ _) (fun _ => akf_inv_to_ms hI2)
        (fun h => by cases h))
    fun kf' m1 hkf' hI1 => ?_
  have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) (by decide)
    (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
      (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (akf_inv_to_ms hI1) rfl))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
  rintro ⟨⟩ m1a hm1a; subst hm1a
  obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI1)
  refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
  simp only [↓reduceIte]; dsimp only [leanTcInferCoreCache]
  have hFind := hLiftExt (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
    (by mext) (by decide) (by decide)
    (UnivMpzBoundLeEnv.sfMpzBoundLe_lift_extra (by
      unfold UnivMpzBoundLeEnv.sfMpzBoundLeExtraSpecs
      iterate 32 apply List.mem_cons_of_mem
      exact List.mem_cons_self) _ _ _ _
      (akf_mapFind_infer_ok (slot := .inferOnly) (Or.inr rfl) hI1 he
        (Q := fun (hit, ()) m2 =>
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf' m2 ∧
          (hit ≠ 0#64 → hit ≠ 2#64 →
            ∃ vE, LiveExprIn H hit vE ∧ akfExpectedTy progNat fuelNat workCap eE = some vE))
        fun _ _ hI2 hHit => ⟨hI2, hHit⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64]) (by mext)
    hFind, ?_⟩
  rintro ⟨hit, ⟨⟩⟩ m2 ⟨hI2, hHit⟩
  by_cases h2 : hit = 2#64
  · rw [ite_eq_left h2]
    exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
      fun ec m3 hI3 => akf_recExit_ok hI3 fun m4 hI4 =>
        hQ false 0#64 ec H m4 (msStep_refl _ _ _)
          (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI4)) (fun h => by cases h)
  · rw [ite_eq_right h2]
    by_cases h0 : hit ≠ 0#64
    · rw [ite_eq_left h0]
      obtain ⟨vE, hvL, hvExp⟩ := hHit h0 h2
      have hVEq : vE = .sort .zero := by rw [hExp] at hvExp; injection hvExp with h; exact h.symm
      subst hVEq
      exact ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
        (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
          (akf_inc_expr_ok (extInv := extInv) extMono hI2 hvL fun H3 m3 hMs3 hv3 hI3 =>
            akf_recExit_ok hI3 fun m4 hI4 =>
              hQ true hit 0#32 H3 m4 hMs3 (fun h => by cases h) fun _ =>
                ⟨h0, hv3, akf_inv_fuel_le (by omega) hI4⟩)), fun _ _ hp => hp⟩
    · rw [ite_eq_right h0]
      have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
        (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
          (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 5#32 ∧ m' = m2)
            (msReach_to_liveHeapInv (akf_inv_to_ms hI2)) he ⟨rfl, rfl⟩))
      refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m2a ⟨rfl, hm2a⟩; subst m2a
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl]
      -- Call `lean__tc_infer_app(rt, tc, e, true)` at depth 4!
      let Qa : Post [.bool, i64, i32] := fun (ok, r, _, ()) m3 => ∃ H3,
        MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
        (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F d kf' m3) ∧
        (ok = true → r ≠ 0#64 ∧ LiveExprIn H3 r (.sort .zero) ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H3 (rcAdd1 R r) A F
            d kf' m3)
      refine ⟨Qa, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_inferRem hFnApp),
        (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨4, by omega,
          lkTcFullRecEnv_inferRem_intro hFnApp ?_⟩⟩, ?_⟩
      · change leanTcInferAppSpec (lkTcFullStepPrev Γext 3) (cfgMs.rt, cfgMs.tc, e, true, ()) m2
          Qa (fun _ _ _ _ => False)
        dsimp only [leanTcInferAppSpec]; rw [ite_eq_right (by decide)]
        dsimp only [TypeChecker.EngineWpCore.collectAppArgsSpec]
        -- `nargs = 3#64`, `alloc(3)`, `fill_fwd` → `fRaw = Eq.{1}`, `ptrs = [UInt64, a, b]`!
        have hNum := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext)
          (by decide) (by decide)
          (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m2 ∧ n = 3#64) (akf_inv_to_ms hI2)
            he fun n hn _ _ _ =>
              ⟨rfl, BitVec.eq_of_toNat_eq (by simpa [lkExprAppNumArgs] using hn)⟩)
        refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext)
          hNum, ?_⟩
        rintro ⟨_, ⟨⟩⟩ m2b ⟨hm2b, rfl⟩; subst m2b; rw [ite_eq_right (by decide)]
        refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]) (by mext)
          (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]) (by mext)
            (by decide) (by decide)
            (akf_u64VecAlloc_ok hI2 (by decide) fun raw m2c hAl => ?_)), fun _ _ hp => hp⟩
        rcases hAl with ⟨rfl, hI2c⟩ | ⟨capB, old, hraw0, holdL, _, htok, hI2c⟩
        · rw [ite_eq_left rfl, ite_eq_left rfl]
          exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            hI2c fun _ m2d hI2d =>
              ⟨fun () m' => m' = m2d,
                hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                  (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                    (by decide) (by decide) (sfMpzBoundLe_lift_asm
                      (UnivTcFullAssemblyWpBase.sfAssemblyCore_whnfRecCompiledSpecs
                        Ψ).has_u64VecFree
                      _ _ _ _ (by dsimp only [TypeChecker.EngineWpState.lkTcU64VecFreeSpec]
                                  rw [ite_eq_left rfl]))),
                fun () m' hm' => hm' ▸ ⟨H, msStep_refl _ _ _, fun _ => akf_inv_to_ms hI2d,
                  fun h => by cases h⟩⟩
        · rw [ite_eq_right hraw0]
          refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_fill_fwd" [i64, i64, i64] [i64])
            (by mext) (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_fill_fwd" [i64, i64, i64] [i64])
              (by mext) (by decide) (by decide)
              (akf_u64VecFill_exact_ok false hI2c he hRe hraw0 holdL
                (by simp [lkExprAppNumArgs]) (by decide)
                fun hd ptrs m2d hplen hhd hRhd hptrs hI2d => ?_)), fun _ _ hp => hp⟩
          dsimp only; rw [ite_eq_right (liveExprIn_ne_zero hhd)]
          have htok' : BufTok A raw capB ptrs := fun h => by
            obtain ⟨h1, h2, h3, h4⟩ := htok h
            exact ⟨h1, h2, by rw [hplen, ← holdL]; exact h3, h4⟩
          have hFreeMs : ∀ {H' m' res},
              MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
              SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R
                (bufA A raw capB) (bufF raw capB ptrs F) d kf' m' →
              res.1 = false →
              TypeChecker.EngineWpCore.cCall0 (lkTcFullStepPrev Γext 3) "lk_tc_u64_vec_free"
                [i64, i64] (cfgMs.rt, raw, ()) (fun m'' => Qa res m'') m' := by
            intro H' m' res hMs' hI' hres
            refine ⟨fun () m'' =>
              SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf' m'',
              hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                  (by decide) (by decide)
                  (UnivMpzBoundLeEnv.sfMpzBoundLe_lift_asm
                    (UnivTcFullAssemblyWpBase.sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree
                    _ _ _ _ (UnivMpzBoundLePart2.msReach_u64VecFree_spec_pub htok' hI' extFramed
                      fun m'' hI'' => hI''))),
              fun () m'' hI'' => ⟨H', hMs', fun _ => hI'', fun h => by rw [hres] at h; cases h⟩⟩
          -- Infer head `Eq.{1}` (`io = true`) → `kfEq1PiTy`!
          have hhd' : LiveExprIn H hd (.const (lkStrName1 "Eq") [.succ .zero]) := hhd
          let Qf : Post [.bool, i64, i32] := fun (okF, fTy, _, ()) m3 => ∃ H3,
            MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
            (okF = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R
              (bufA A raw capB) (bufF raw capB ptrs F) d kf' m3) ∧
            (okF = true → fTy ≠ 0#64 ∧ LiveExprIn H3 fTy kfEq1PiTy ∧
              AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H3 (rcAdd1 R
                fTy)
                (bufA A raw capB) (bufF raw capB ptrs F) d kf' m3)
          refine ⟨Qf, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnCore),
            (lkTcFullRecBelow_iff Γext 4 _ _ _ _ _ _ _).mpr ⟨2, by omega,
              akf_inferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hLkenvEq
                extMono extFramed hPins hEqEnv hI2d hhd' hRhd
                (Or.inr (Or.inr ⟨_, _, rfl⟩))
                (by unfold akfExpectedTy; simp [lkStrName1])
                fun _ _ _ H3 m3 hMs3 hF3 hT3 => ⟨H3, hMs3, hF3, hT3⟩⟩⟩, ?_⟩
          rintro ⟨okF, fTy, errF, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
          cases okF
          · simp only [↓reduceIte]
            exact hFreeMs (res := (false, 0#64, errF, ())) hMs3 (hF3 rfl) rfl
          · simp only [Bool.true_eq_false, ↓reduceIte]
            obtain ⟨hf0, hfL, hI3⟩ := hT3 rfl
            -- 3 loop iterations peel the 3 `forallE` binders of `kfEq1PiTy` → `.sort .zero`!
            refine ⟨4, ?_⟩
            -- Helper for 1 peel step of a live `.forallE`
            have hPeel : ∀ {H0 m0 p0 bn dom bd bi} {k0 : BitVec 64 → Mem 64 → Prop}
                {elseK : Mem 64 → Prop},
                LiveExprIn H0 p0 (.forallE bn dom bd bi) →
                AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 (rcAdd1 R
                  p0)
                  (bufA A raw capB) (bufF raw capB ptrs F) d kf' m0 →
                (∀ b H1 m1, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
                  LiveExprIn H1 b bd →
                  AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1
                    R b)
                    (bufA A raw capB) (bufF raw capB ptrs F) d kf' m1 → k0 b m1) →
                TypeChecker.EngineWpCore.cTag (lkTcFullStepPrev Γext 3) p0 (fun tag m1 =>
                  if tag = 7#32 then
                    TypeChecker.EngineWpCore.cGet (lkTcFullStepPrev Γext 3) p0 2#32 (fun b =>
                      TypeChecker.EngineWpCore.cInc (lkTcFullStepPrev Γext 3) b
                        (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 3) cfgMs.rt p0
                          (k0 b))) m1
                  else elseK m1) m0 := by
              intro H0 m0 p0 bn dom bd bi k0 elseK hp0 hI0 hk0
              have hTg := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
                (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
                  (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 7#32 ∧ m' = m0)
                    (msReach_to_liveHeapInv (akf_inv_to_ms hI0)) hp0 ⟨rfl, rfl⟩))
              refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTg, ?_⟩
              rintro ⟨_, ⟨⟩⟩ m0a ⟨rfl, hm0a⟩; subst m0a; rw [ite_eq_left rfl]
              rcases hp0 with ⟨_, _, bp, hcP, _, _, hbp⟩
              have hGet := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
                (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
                  (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = bp ∧ m' = m0)
                    (msReach_to_liveHeapInv (akf_inv_to_ms hI0)) hcP (i := 2) (by simp) (by decide)
                    ⟨rfl, rfl⟩))
              refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGet, ?_⟩
              rintro ⟨bp', ⟨⟩⟩ m0b ⟨hbpEq, hm0b⟩; dsimp only at hbpEq; subst bp'; subst m0b
              refine ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
                (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
                  (akf_inc_expr_ok (extInv := extInv) extMono hI0 hbp
                    fun H1 m1 hMs1 hbp1 hI1 => ?_)),
                fun _ _ hp => hp⟩
              have hSw : rcAdd1 (rcAdd1 R p0) bp = rcAdd1 (rcAdd1 R bp) p0 := by
                funext q; dsimp only [rcAdd1]; split <;> split <;> omega
              rw [hSw] at hI1
              exact akf_decObj_ok (extInv := extInv) extMono extFramed
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI1
                fun H2 m2 hMs2 hI2 =>
                  hk0 bp H2 m2
                    (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI0) (msStep_weaken_add1 hMs1)
                      (msStep_weaken_add1 hMs2))
                    (liveExprIn_mask_iff.mp (liveExprIn_msStep hMs2
                      (TwoZoneReach.root (by
                        simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
                      (liveExprIn_mask_iff.mpr hbp1))) hI2
            -- Iteration 0 (`0 < 3`)
            dsimp only [leanTcInferAppLoop]; rw [ite_eq_left (by decide)]
            refine hPeel hfL hI3 fun b1 H4 m4 hMs34 hb1 hI4 => ?_
            -- Iteration 1 (`1 < 3`)
            rw [ite_eq_left (by decide)]
            refine hPeel hb1 hI4 fun b2 H5 m5 hMs45 hb2 hI5 => ?_
            -- Iteration 2 (`2 < 3`)
            rw [ite_eq_left (by decide)]
            refine hPeel hb2 hI5 fun b3 H6 m6 hMs56 hb3 hI6 => ?_
            -- Exit (`3 < 3` is false): `instantiate_rev(.sort .zero, 3, raw)` → `.sort .zero`!
            rw [ite_eq_right (by decide)]
            have hMs04 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) :=
              khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3 hMs34
            have hMs05 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
              khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs04 hMs45
            have hMs06 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H6) :=
              khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs05 hMs56
            have hPtLive : ∃ argEs, UnivAlgExprWpInstCore.LkExprListLiveBvr H6 argEs ptrs := by
              have go : ∀ ps : List (BitVec 64), (∀ p ∈ ps, ∃ aE, LiveExprIn H6 p aE) →
                  ∃ argEs, UnivAlgExprWpInstCore.LkExprListLiveBvr H6 argEs ps := by
                intro ps; induction ps with
                | nil => intro _; exact ⟨[], trivial⟩
                | cons p ps ih =>
                  intro hall
                  obtain ⟨aE, ha⟩ := hall p List.mem_cons_self
                  obtain ⟨es, hes⟩ := ih fun q hq => hall q (List.mem_cons_of_mem _ hq)
                  exact ⟨aE :: es, ha, hes⟩
              exact go ptrs fun p hp => by
                obtain ⟨aE, haL, haR⟩ := hptrs p hp
                exact ⟨aE, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs06
                  (rcReachMs_mask_iff.mpr haR) (liveExprIn_mask_iff.mpr haL))⟩
            obtain ⟨argEs, hzip⟩ := hPtLive
            have hSub30 : (3#64 : BitVec 64) - 0#64 = 3#64 := rfl
            rw [hSub30]
            have hLen3 : (3#64 : BitVec 64).toNat = ptrs.length := by simpa using hplen.symm
            refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_instantiate_rev" [i64, i64, i64, i64]
              [i64]) (by mext) (hLiftExt
                (ex := Extern.mk "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64])
                (by mext) (by decide) (by decide)
                (akf_instRev_ok hM0 hI6 extMono extFramed hraw0 (by omega) hb3 hzip hLen3
                  fun res H7 m7 hMs67 hI7 hL7 => ?_)),
              fun _ _ hp => hp⟩
            dsimp only [mAdoptExpr]
            by_cases hres0 : res = 0#64
            · subst hres0; rw [ite_eq_left rfl] at hI7 ⊢
              exact akf_failOom_ok
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI7
                fun ec m8 hI8 => akf_decObj_ok (extInv := extInv) extMono extFramed
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI8
                  fun H9 m9 hMs89 hI9 =>
                    hFreeMs (res := (false, 0#64, ec, ()))
                      (khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs06
                        (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI6) (msStep_weaken_add1 hMs67)
                          hMs89))
                      (akf_inv_to_ms hI9) rfl
            · rw [ite_eq_right hres0] at hI7 ⊢
              have hResL : LiveExprIn H7 res (.sort .zero) := by
                simpa [LkExpr.instantiatePure] using hL7 hres0
              have hSw : rcAdd1 (rcAdd1 R b3) res = rcAdd1 (rcAdd1 R res) b3 := by
                funext q; dsimp only [rcAdd1]; split <;> split <;> omega
              rw [hSw] at hI7
              exact akf_decObj_ok (extInv := extInv) extMono extFramed
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI7
                fun H8 m8 hMs78 hI8 =>
                  ⟨fun () m9 => AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
                    extInv H8
                    (rcAdd1 R res) A F d kf' m9,
                   hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                     (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
                       (by mext) (by decide) (by decide)
                       (akf_u64VecFree_ok extFramed htok' hI8 fun m9 hI9 => hI9)),
                   fun () m9 hI9 =>
                     ⟨H8, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs06
                        (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI6) (msStep_weaken_add1 hMs67)
                          (msStep_weaken_add1 hMs78)),
                      (fun h => by cases h),
                      fun _ => ⟨hres0, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs78
                        (TwoZoneReach.root (by
                          simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
                        (liveExprIn_mask_iff.mpr hResL)), hI9⟩⟩⟩
      · -- Post-`lean__tc_infer_app` inside `leanTcInferCoreCache` (`afterT` → `map_insert`)!
        rintro ⟨ok, r, ec, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
        cases ok
        · simp only [↓reduceIte]
          exact khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            (khds_recExit_inv (hF3 rfl) fun m4 hI4 =>
              hQ false 0#64 ec H3 m4 hMs3 (fun _ => msReach_fuel_le (by omega) hI4)
                (fun h => by cases h))
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hr0, hrL, hI3⟩ := hT3 rfl
          have he3 : LiveExprIn H3 e eE :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3 (rcReachMs_mask_iff.mpr hRe)
              (liveExprIn_mask_iff.mpr he))
          exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            ⟨_, hLiftP (ex := Extern.mk "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32])
              (by mext) (hLiftExt (ex := Extern.mk "lk_expr_map_insert"
                [i64, i64, i64, i64, i64] [i32]) (by mext) (by decide) (by decide)
                (UnivMpzBoundLeEnv.sfMpzBoundLe_lift_extra (by
                  unfold UnivMpzBoundLeEnv.sfMpzBoundLeExtraSpecs
                  iterate 33 apply List.mem_cons_of_mem
                  exact List.mem_cons_self) _ _ _ _
                  (akf_mapInsert_infer_ok (slot := .inferOnly) (Or.inr rfl) hI3 extMono extFramed
                    he3 hrL hExp fun ins H4 m4 hMs4 hI4 => by
                      dsimp only
                      have hMs04 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H)
                          (lkHeapMaskTwoZone H4) :=
                        khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3 (msStep_weaken_add1 hMs4)
                      by_cases hi2 : ins = 2#32
                      · rw [ite_eq_left hi2]
                        exact akf_failOom_ok
                          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
                          fun ec5 m5 hI5 => akf_decObj_ok (extInv := extInv) extMono extFramed
                            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI5
                            fun H6 m6 hMs6 hI6 => akf_recExit_ok hI6 fun m7 hI7 =>
                              hQ false 0#64 ec5 H6 m7
                                (khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs04 hMs6)
                                (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI7))
                                (fun h => by cases h)
                      · rw [ite_eq_right hi2]
                        exact akf_recExit_ok hI4 fun m5 hI5 =>
                          hQ true r 0#32 H4 m5 hMs04 (fun h => by cases h) fun _ =>
                            ⟨hr0, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4
                                (TwoZoneReach.root (by
                                  simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
                                (liveExprIn_mask_iff.mpr hrL)),
                              akf_inv_fuel_le (by omega) hI5⟩))),
              fun _ _ hp => hp⟩

/-- `lk_tc_is_prop(tc, e)` (depth `9`) on ANY `eE = Eq.{1} UInt64 a b` with
`akfExpectedTy progNat fuelNat workCap eE = some (.sort .zero)`: returns `1#32` (`true`, preserving
    `AkfTcInv`) or `2#32`
(`ERR`, preserving `SfTcMemSafeInvAtMemReachEx`)! -/
theorem akf_isProp_eqApp_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase extInv H R A F d kf e aE bE m}
      {Q : Post [i32]}
    (hM0 : cfgMs.M = 0) (hLkenvEq : cfgMs.lkenv = lkenv)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e (.app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero])
      (.const (lkStrName1 "Nat") [])) aE) bE))
    (hRe : RcReachMs cfgMs.R_env R H e)
    (hExp : akfExpectedTy progNat fuelNat workCap (.app (.app (.app (.const (lkStrName1 "Eq") [.succ
      .zero])
      (.const (lkStrName1 "Nat") [])) aE) bE) = some (.sort .zero))
    (hQ : ∀ res H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (res = 2#32 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (res ≠ 2#32 → res = 1#32 ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' R A F d kf m') →
      Q (res, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 9 "lk_tc_is_prop" [i64, i64] [i32] (cfgMs.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnLk : lk_tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLn : lean__tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnInfLk : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnInfLn : lean__tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnCore : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnES : lean__tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnESC : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnLk ?_
  change lkTcIsPropSpec (lkTcFullStepPrev Γext 8) (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False)
  dsimp only [lkTcIsPropSpec, cWrapExpB, mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hm)
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  let Qln : Post [.bool, .bool, i32] := fun (ok, b, _, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1) ∧
    (ok = true → b = true ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv
      H1 R A F d kf m1)
  refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
    (lkTcFullRecBelow_iff Γext 9 _ _ _ _ _ _ _).mpr ⟨8, by omega,
      lkTcFullRecEnv_core_intro hFnLn ?_⟩⟩, ?_⟩
  · change leanTcIsPropSpec (lkTcFullStepPrev Γext 7) (cfgMs.rt, cfgMs.tc, e, ()) m Qln
      (fun _ _ _ _ => False)
    dsimp only [leanTcIsPropSpec]
    let Qinf : Post [i64] := fun (raw, ()) m1 => ∃ H1,
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
      (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1) ∧
      (raw ≠ 0#64 → LiveExprIn H1 raw (.sort .zero) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R raw) A F
          d kf m1)
    refine ⟨Qinf, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnInfLk),
      (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨7, by omega,
        lkTcFullRecEnv_core_intro hFnInfLk ?_⟩⟩, ?_⟩
    · change lkTcInferSpec (lkTcFullStepPrev Γext 6) (cfgMs.tc, e, ()) m Qinf
        (fun _ _ _ _ => False)
      dsimp only [lkTcInferSpec, cWrapExpE, mTcRt]
      refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
      let Qic : Post [.bool, i64, i32] := fun (ok, r, _, ()) m1 => ∃ H1,
        MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
        (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1) ∧
        (ok = true → r ≠ 0#64 ∧ LiveExprIn H1 r (.sort .zero) ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R r) A F
            d kf m1)
      refine ⟨Qic, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnInfLn),
        (lkTcFullRecBelow_iff Γext 7 _ _ _ _ _ _ _).mpr ⟨6, by omega,
          lkTcFullRecEnv_core_intro hFnInfLn ?_⟩⟩, ?_⟩
      · change leanTcInferSpec (lkTcFullStepPrev Γext 5) (cfgMs.rt, cfgMs.tc, e, ()) m Qic
          (fun _ _ _ _ => False)
        dsimp only [leanTcInferSpec]
        exact ⟨Qic, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnCore),
          (lkTcFullRecBelow_iff Γext 6 _ _ _ _ _ _ _).mpr ⟨5, by omega,
            akf_inferEqApp_ioTrue_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hM0 hLkenvEq
              extMono extFramed hPins hEqEnv hm he hRe hExp
              fun _ _ _ H1 m1 hMs1 hF1 hT1 => ⟨H1, hMs1, hF1, hT1⟩⟩⟩, fun _ _ hp => hp⟩
      · rintro ⟨ok, r, _, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
        cases ok
        · simp only [↓reduceIte]
          exact UnivV2LiveKissatHitDefEqInfer.khds_ensureErr_inv
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF1 rfl)
            fun m2 hI2 => ⟨H1, hMs1, fun _ => hI2, fun h => absurd rfl h⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hr0, hrL, hI1⟩ := hT1 rfl
          exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            ⟨H1, hMs1, fun h => absurd h hr0, fun _ => ⟨hrL, hI1⟩⟩
    · rintro ⟨raw, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
      by_cases hr0 : raw = 0#64
      · subst hr0
        exact akf_adoptErrNe0_zero_ms (extInv := extInv) extMono
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF1 rfl)
          fun _ H2 m2 _ hMs2 hI2 => ⟨H2, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2,
            fun _ => hI2, fun h => by cases h⟩
      · obtain ⟨htyL, hI1⟩ := hT1 hr0
        refine akf_adoptErrNe0_nz (extInv := extInv) extMono extFramed
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hr0 hI1
          (fun _ H2 m2 _ hMs2 hI2 => ⟨H2, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2,
            fun _ => akf_inv_to_ms hI2, fun h => by cases h⟩) ?_
        let Qes : Post [.bool, i64, i32] := fun (okS, s, _, ()) m2 => ∃ H2,
          MsStep cfgMs.R_env (rcAdd1 R raw) (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2) ∧
          okS = true ∧ s = raw ∧ LiveExprIn H2 raw (.sort .zero) ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H2 (rcAdd1 (rcAdd1
            R raw) raw) A F d kf m2
        refine ⟨Qes, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnES),
          (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨2, by omega,
            lkTcFullRecEnv_core_intro hFnES ?_⟩⟩, ?_⟩
        · change leanTcEnsureSortSpec (lkTcFullStepPrev Γext 1)
            (cfgMs.rt, cfgMs.tc, raw, raw, ()) m1 Qes (fun _ _ _ _ => False)
          dsimp only [leanTcEnsureSortSpec]
          exact ⟨Qes, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnESC),
            (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
              akf_ensureSortCore_sort_ok (extInv := extInv) extMono hLiftExt hI1 htyL
                fun H2 m2 hMs2 hI2 =>
                ⟨H2, hMs2, rfl, rfl, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs2
                  (TwoZoneReach.root (by
                    simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
                  (liveExprIn_mask_iff.mpr htyL)), hI2⟩⟩⟩, fun _ _ hp => hp⟩
        · rintro ⟨_, _, _, ⟨⟩⟩ m2 ⟨H2, hMs2, rfl, rfl, hty2, hI2⟩
          simp only [Bool.true_eq_false, ↓reduceIte]
          have hMs02 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H2) :=
            khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 (msStep_weaken_add1 hMs2)
          rcases hty2 with ⟨up, hcS, huL⟩
          have hGetU := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
            (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
              (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = up ∧ m' = m2)
                (msReach_to_liveHeapInv (akf_inv_to_ms hI2)) hcS (i := 0) (by simp) (by decide)
                ⟨rfl, rfl⟩))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGetU, ?_⟩
          rintro ⟨up', ⟨⟩⟩ m2a ⟨hupEq, hm2a⟩; dsimp only at hupEq; subst up'; subst m2a
          refine ⟨_, hLiftP (ex := Extern.mk "lk_level_normalizes_to_zero" [i64, i64] [i32])
            (by mext) (hLiftExt (ex := Extern.mk "lk_level_normalizes_to_zero" [i64, i64] [i32])
              (by mext) (by decide) (by decide)
              (akf_normZero_ok hI2 huL.1 fun z m3 _ hz0 hI3 => ?_)), fun _ _ hp => hp⟩
          dsimp only
          by_cases hz2 : z = 2#32
          · rw [ite_eq_left hz2]
            exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
              hI3 fun _ m4 hI4 => akf_decObj_ok (extInv := extInv) extMono extFramed
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
                fun H5 m5 hMs5 hI5 => akf_decObj_ok (extInv := extInv) extMono extFramed
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI5
                  fun H6 m6 hMs6 hI6 =>
                    ⟨H6, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs02
                      (kf_msStep_trans_add2 (akf_inv_to_ms hI4) (msStep_weaken_add1 hMs5) hMs6),
                      fun _ => akf_inv_to_ms hI6, fun h => by cases h⟩
          · rw [ite_eq_right hz2]
            have hne0 : z ≠ 0#32 := fun h0 => by have h := hz0 h0; cases h
            exact akf_decObj_ok (extInv := extInv) extMono extFramed
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI3
              fun H5 m5 hMs5 hI5 => akf_decObj_ok (extInv := extInv) extMono extFramed
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI5
                fun H6 m6 hMs6 hI6 =>
                  ⟨H6, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs02
                    (kf_msStep_trans_add2 (akf_inv_to_ms hI3) (msStep_weaken_add1 hMs5) hMs6),
                    (fun h => by cases h), fun _ => ⟨by simp [hne0], hI6⟩⟩
  · rintro ⟨ok, b, _, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
    cases ok
    · simp only [↓reduceIte]
      exact UnivV2LiveKissatHitDefEqInfer.khds_ensureErr_inv
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF1 rfl)
        fun m2 hI2 => hQ 2#32 H1 m2 hMs1 (fun _ => hI2) (fun h => absurd rfl h)
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨rfl, hI1⟩ := hT1 rfl
      exact hQ 1#32 H1 m1 hMs1 (fun h => by cases h) fun _ => ⟨rfl, hI1⟩

end

/-! ## 4. Top-Level Compiled `semL2 Γ1b` Entrypoints (Calls 1–4 of `lk_env_add_decl`) -/

public section

/-- **Call 1 (`lk_tc_check` on `akfThmType progNat fuelNat workCap claimRet`, `lps = []`) in `semL2
    Γ1b`** under LIVE
Kissat `SfV2KissatSoundExtInv` (`hooks ≠ 0#64`): returns `sortE` with `LiveExprIn H' sortE
(.sort .zero)` (`AkfTcInv` preserved!) or `0#64` (`SfTcMemSafeInvAtMemReachEx`). -/
theorem akf_tcCheck_thmType_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hBud26 : minFloor + 26 * stepCost ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase H R A F kf e claimRet m} {Q :
      Post [i64]}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hM0 : cfgMs.M = 0) (hLkenvEq : cfgMs.lkenv = lkenv)
    (hHooksNe : cfgMs.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env) (hEqEnv : KfEqEnvOk
      bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
        F_outer 0#32) H R A F 0 kf m)
    (he : LiveExprIn H e (akfThmType progNat fuelNat workCap claimRet)) (hRe : RcReachMs cfgMs.R_env
      R H e)
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (r = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
          F_outer 0#32) H' R A F 0 kf m') →
      (r ≠ 0#64 → LiveExprIn H' r (.sort .zero) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
          (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
            mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
            F_outer 0#32) H' (rcAdd1 R r) A F 0 kf m') →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    semL2 Γ1b "lk_tc_check" [i64, i64, i64] [i64] (cfgMs.tc, e, 1#64, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let kB := minFloor + 4 * stepCost
  let Γext := semAt Γ1b kB
  let extInv := SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg
    mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
    F_outer 0#32
  have hkB4 : minFloor + 4 * stepCost ≤ kB := Nat.le_refl _
  have hkB3 : minFloor + 3 * stepCost ≤ kB := by omega
  have hkBmax : kB ≤ maxB := by omega
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  have hFnLk : lk_tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLn : lean__tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnCore : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hSort1Ty : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
  -- `Eq.{1} UInt64` (depth 6)
  have hEqU64 : ∀ {kf1 H1 R1 p1 m1} {Q1 : Post [.bool, i64, i32]},
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 R1 A F 0 kf1 m1 →
      LiveExprIn H1 p1 (.app (.const (lkStrName1 "Eq") [.succ .zero])
        (.const (lkStrName1 "Nat") [])) → RcReachMs cfgMs.R_env R1 H1 p1 →
      (∀ ok r ec H' m', MsStep cfgMs.R_env R1 (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H') →
        (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R1 A F 0 kf1 m') →
        (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r akfEq1NatPi1 ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R1 r) A
            F 0 kf1 m') →
        Q1 (ok, r, ec, ()) m') →
      lkTcFullRecEnv Γext 6 "lean__tc_infer_type_core" [i64, i64, i64, .bool] [.bool, i64, i32]
        (cfgMs.rt, cfgMs.tc, p1, false, ()) m1 Q1 (fun _ _ _ _ => False) := by
    intro kf1 H1 R1 p1 m1 Q1 hI1 hp1 hRp1 hQ1
    exact akf_inferApp_step_ok (extInv := extInv) (dF := 2) (dA := 2) (dEq := 4) hM0 (by omega)
      (by omega) (by omega) (by omega) hExtM hExtF hLiftExt hI1 hp1 hRp1
      (by simp [akfEq1NatPi1, LkExpr.instantiatePure, LkExpr.liftLooseBVarsPure])
      (kfa_expTy_eqNat progNat fuelNat workCap)
      (fun _ hI hfn hRfn hQf => akf_inferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax
        hLkenvEq hExtM hExtF hPins hEqEnv hI hfn hRfn (Or.inr (Or.inr ⟨_, _, rfl⟩))
        (kfa_expTy_const_eq1 progNat fuelNat workCap) hQf)
      (fun _ hI harg hRarg hQa => akf_inferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax
        hLkenvEq hExtM hExtF hPins hEqEnv hI harg hRarg (Or.inr (Or.inr ⟨_, _, rfl⟩))
        (by unfold akfExpectedTy; simp) hQa)
      (fun _ hI ha hd _ _ hQe => kfa_quickEqv_adapter (extInv := extInv) hExtM hLiftExt hI ha hd
        (kfa_eqv_sort_refl _) (TrExprS.sort rfl) hSort1Ty hQe) hQ1
  -- `Eq.{1} Nat (akfCallExpr progNat fuelNat workCap)` (depth 18)
  have hEqCall : ∀ {kf1 H1 R1 p1 m1} {Q1 : Post [.bool, i64, i32]},
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 R1 A F 0 kf1 m1 →
      LiveExprIn H1 p1 (.app (.app (.const (lkStrName1 "Eq") [.succ .zero])
        (.const (lkStrName1 "Nat") [])) (akfCallExpr progNat fuelNat workCap)) → RcReachMs
          cfgMs.R_env R1 H1 p1 →
      (∀ ok r ec H' m', MsStep cfgMs.R_env R1 (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H') →
        (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R1 A F 0 kf1 m') →
        (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r akfEq1NatPi2 ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R1 r) A
            F 0 kf1 m') →
        Q1 (ok, r, ec, ()) m') →
      lkTcFullRecEnv Γext 18 "lean__tc_infer_type_core" [i64, i64, i64, .bool] [.bool, i64, i32]
        (cfgMs.rt, cfgMs.tc, p1, false, ()) m1 Q1 (fun _ _ _ _ => False) := by
    intro kf1 H1 R1 p1 m1 Q1 hI1 hp1 hRp1 hQ1
    exact akf_inferApp_step_ok (extInv := extInv) (dF := 6) (dA := 16) (dEq := 10) hM0 (by omega)
      (by omega) (by omega) (by omega) hExtM hExtF hLiftExt hI1 hp1 hRp1
      (by simp [akfEq1NatPi2, LkExpr.instantiatePure])
      (kfa_expTy_eqCall progNat fuelNat workCap)
      (fun _ hI hfn hRfn hQf => hEqU64 hI hfn hRfn hQf)
      (fun _ hI harg hRarg hQa => kfa_infer_unsatCall_ok api ro hΨM hΨLe hkB4 hkBmax hM0 hLkenvEq
        hHooksNe hCb0 hPins hRecs hEqEnv hI harg hRarg hQa)
      (fun _ hI ha hd hRa hRd hQe => akf_isDefEq_u64Nat_ok api ro hΨM hΨLe hkB4 hkBmax hLkenvEq
        hHooksNe hCb0 hPins hRecs hEqEnv hI ha hd hRa hRd hQe) hQ1
  -- `akfThmType progNat fuelNat workCap claimRet` (depth 20) → `lean__tc_check` (21) →
  -- `lk_tc_check` (22)!
  have hRec22 : lkTcFullRecEnv Γext 22 "lk_tc_check" [i64, i64, i64] [i64]
      (cfgMs.tc, e, 1#64, ()) m Q (fun _ _ _ _ => False) := by
    refine lkTcFullRecEnv_core_intro hFnLk ?_
    change lkTcCheckSpec (lkTcFullStepPrev Γext 21) (cfgMs.tc, e, 1#64, ()) m Q
      (fun _ _ _ _ => False)
    dsimp only [lkTcCheckSpec, cWrapExpE, mTcRt]
    obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hm)
    refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
    let Qln : Post [.bool, i64, i32] := fun (ok, r, _, ()) m1 => ∃ H1,
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F 0 kf m1) ∧
      (ok = true → r ≠ 0#64 ∧ LiveExprIn H1 r (.sort .zero) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R r) A F 0
          kf m1)
    refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
      (lkTcFullRecBelow_iff Γext 22 _ _ _ _ _ _ _).mpr ⟨21, by omega,
        lkTcFullRecEnv_core_intro hFnLn ?_⟩⟩, ?_⟩
    · change leanTcCheckSpec (lkTcFullStepPrev Γext 20) (cfgMs.rt, cfgMs.tc, e, 1#64, ()) m Qln
        (fun _ _ _ _ => False)
      dsimp only [leanTcCheckSpec]
      refine akf_updLp_nil_ok hm fun prevLp m0 hRestKf hRestMs hI0 => ?_
      refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnCore),
        (lkTcFullRecBelow_iff Γext 21 _ _ _ _ _ _ _).mpr ⟨20, by omega,
          akf_inferApp_step_ok (extInv := extInv) (dF := 18) (dA := 2) (dEq := 4)
            (body := .sort .zero) hM0 (by omega)
            (by omega) (by omega) (by omega) hExtM hExtF hLiftExt hI0 he hRe rfl
            (kfa_expTy_thmType progNat fuelNat workCap claimRet)
            (fun _ hI hfn hRfn hQf => hEqCall hI hfn hRfn hQf)
            (fun _ hI harg hRarg hQa => akf_inferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3
              hkBmax hLkenvEq hExtM hExtF hPins hEqEnv hI harg hRarg (Or.inl ⟨_, rfl⟩)
              (by simp [akfExpectedTy]) hQa)
            (fun _ hI ha hd _ _ hQe => kfa_quickEqv_adapter (extInv := extInv) hExtM hLiftExt hI
              ha hd (kfa_eqv_const_refl _ _) (.const rfl) (kfa_hasType_nat hRecs) hQe)
            fun _ _ _ H1 m1 hMs1 hF1 hT1 => ⟨H1, hMs1, hF1, hT1⟩⟩⟩, ?_⟩
      rintro ⟨ok, r, _, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
      cases ok
      · exact hRestMs H1 R m1 hMs1 (hF1 rfl) _ fun m2 hI2 =>
          ⟨H1, hMs1, fun _ => hI2, fun h => by cases h⟩
      · obtain ⟨hr0, hrL, hI1⟩ := hT1 rfl
        exact hRestKf H1 (rcAdd1 R r) m1 hMs1 hI1 _ fun m2 hI2 =>
          ⟨H1, hMs1, (fun h => by cases h), fun _ => ⟨hr0, hrL, hI2⟩⟩
    · rintro ⟨ok, r, _, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
      cases ok
      · simp only [↓reduceIte]
        exact UnivV2LiveKissatHitDefEqInfer.khds_ensureErr_inv
          (fun {_} hex h1 h2 {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, hLiftExt hex h1 h2 h⟩)
          (hF1 rfl) fun m2 hI2 => hQ 0#64 H1 m2 hMs1 (fun _ => hI2) (fun h => absurd rfl h)
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨hr0, hrL, hI1⟩ := hT1 rfl
        exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h =>
          Or.inr ⟨List.mem_map_of_mem hex, hLiftExt hex h1 h2 h⟩)
          (hQ r H1 m1 hMs1 (fun h => absurd h hr0) fun _ => ⟨hrL, hI1⟩)
  exact lkTcFullRecEnv_self_le_semL2 api (by omega) (by omega)
    (lkTcFullRecMod_mem_core hFnLk) hRec22

/-- **Call 2 (`lk_tc_ensure_sort` on `.sort .zero`) in `semL2 Γ1b`** under LIVE Kissat
`SfV2KissatSoundExtInv` (`hooks ≠ 0#64`): returns `e` (`Prop`), preserving `AkfTcInv`! -/
theorem akf_tcEnsureSort_prop_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hBud7 : minFloor + 7 * stepCost ≤ maxB)
    {progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf e orig m} {Q : Post
      [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e (.sort .zero))
    (hQ : ∀ H' m', MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R e) A F d
        kf m' → Q (e, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    semL2 Γ1b "lk_tc_ensure_sort" [i64, i64, i64] [i64] (cfgMs.tc, e, orig, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let kB := minFloor + 3 * stepCost
  have hFn : lk_tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  exact lkTcFullRecEnv_self_le_semL2 api (by omega) (by omega) (lkTcFullRecMod_mem_core hFn)
    (akf_lkEnsureSort_sort_ok (extInv := extInv) extMono
      (fun {ex} hex h1 h2 {xs m0 Q0} h =>
        sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := kB) (by omega) (by omega)
          ex hex h1 h2 xs m0 Q0 _ _ h) hm he hQ)

/-- **Call 3 (`lk_tc_is_prop` on `akfThmType progNat fuelNat workCap claimRet`) in `semL2 Γ1b`**
    under LIVE Kissat
`SfV2KissatSoundExtInv` (`hooks ≠ 0#64`): returns `1#32` (`true`, preserving `AkfTcInv`) or `2#32`
(`ERR`, preserving `SfTcMemSafeInvAtMemReachEx`)! -/
theorem akf_tcIsProp_thmType_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hBud13 : minFloor + 13 * stepCost ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase extInv H R A F d kf e claimRet
      m} {Q : Post [i32]}
    (hM0 : cfgMs.M = 0) (hLkenvEq : cfgMs.lkenv = lkenv)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e (akfThmType progNat fuelNat workCap claimRet)) (hRe : RcReachMs cfgMs.R_env
      R H e)
    (hQ : ∀ res H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (res = 2#32 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (res ≠ 2#32 → res = 1#32 ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' R A F d kf m') →
      Q (res, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    semL2 Γ1b "lk_tc_is_prop" [i64, i64] [i32] (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lk_tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  exact lkTcFullRecEnv_self_le_semL2 api (B_ext := minFloor + 3 * stepCost) (by omega) (by omega)
    (lkTcFullRecMod_mem_core hFn)
    (akf_isProp_eqApp_ok (extInv := extInv) api ro hΨM hΨLe (kB := minFloor + 3 * stepCost)
      (by omega) (by omega) hM0 hLkenvEq extMono extFramed hPins hEqEnv hm he hRe
      (kfa_expTy_thmType progNat fuelNat workCap claimRet) hQ)

/-- **Call 4 (`lk_tc_check` on `akfThmVal claimRet`, `lps = []`) in `semL2 Γ1b`** under LIVE
Kissat `SfV2KissatSoundExtInv` (`hooks ≠ 0#64`): returns `valTy` with `LiveExprIn H' valTy
(akfValTy claimRet)` (`AkfTcInv` preserved!) or `0#64` (`SfTcMemSafeInvAtMemReachEx`). -/
theorem akf_tcCheck_thmVal_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hBud19 : minFloor + 19 * stepCost ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase H R A F kf e claimRet m} {Q :
      Post [i64]}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hM0 : cfgMs.M = 0) (hLkenvEq : cfgMs.lkenv = lkenv)
    (_hHooksNe : cfgMs.hooks ≠ 0#64) (_hCb0 : pAccelCb ≠ 0#64)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env) (hEqEnv : KfEqEnvOk
      bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
        F_outer 0#32) H R A F 0 kf m)
    (he : LiveExprIn H e (akfThmVal claimRet)) (hRe : RcReachMs cfgMs.R_env R H e)
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (r = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
          F_outer 0#32) H' R A F 0 kf m') →
      (r ≠ 0#64 → LiveExprIn H' r (akfValTy claimRet) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
          (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
            mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
            F_outer 0#32) H' (rcAdd1 R r) A F 0 kf m') →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    semL2 Γ1b "lk_tc_check" [i64, i64, i64] [i64] (cfgMs.tc, e, 1#64, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let kB := minFloor + 4 * stepCost
  let Γext := semAt Γ1b kB
  let extInv := SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg
    mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
    F_outer 0#32
  have hkB4 : minFloor + 4 * stepCost ≤ kB := Nat.le_refl _
  have hkB3 : minFloor + 3 * stepCost ≤ kB := by omega
  have hkBmax : kB ≤ maxB := by omega
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  have hFnLk : lk_tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLn : lean__tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnCore : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hSort1Ty : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
  -- `Eq.refl.{1} UInt64` (depth 6)
  have hReflU64 : ∀ {kf1 H1 R1 p1 m1} {Q1 : Post [.bool, i64, i32]},
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 R1 A F 0 kf1 m1 →
      LiveExprIn H1 p1 (.app (.const (lkStrName2 "Eq" "refl") [.succ .zero])
        (.const (lkStrName1 "Nat") [])) → RcReachMs cfgMs.R_env R1 H1 p1 →
      (∀ ok r ec H' m', MsStep cfgMs.R_env R1 (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H') →
        (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R1 A F 0 kf1 m') →
        (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r akfEqRefl1NatPi ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R1 r) A
            F 0 kf1 m') →
        Q1 (ok, r, ec, ()) m') →
      lkTcFullRecEnv Γext 6 "lean__tc_infer_type_core" [i64, i64, i64, .bool] [.bool, i64, i32]
        (cfgMs.rt, cfgMs.tc, p1, false, ()) m1 Q1 (fun _ _ _ _ => False) := by
    intro kf1 H1 R1 p1 m1 Q1 hI1 hp1 hRp1 hQ1
    exact akf_inferApp_step_ok (extInv := extInv) (dF := 2) (dA := 2) (dEq := 4) hM0 (by omega)
      (by omega) (by omega) (by omega) hExtM hExtF hLiftExt hI1 hp1 hRp1
      (by simp [akfEqRefl1NatPi, LkExpr.instantiatePure, LkExpr.liftLooseBVarsPure])
      (kfa_expTy_reflNat progNat fuelNat workCap)
      (fun _ hI hfn hRfn hQf => akf_inferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax
        hLkenvEq hExtM hExtF hPins hEqEnv hI hfn hRfn (Or.inr (Or.inr ⟨_, _, rfl⟩))
        (kfa_expTy_const_eqRefl1 progNat fuelNat workCap) hQf)
      (fun _ hI harg hRarg hQa => akf_inferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax
        hLkenvEq hExtM hExtF hPins hEqEnv hI harg hRarg (Or.inr (Or.inr ⟨_, _, rfl⟩))
        (by unfold akfExpectedTy; simp) hQa)
      (fun _ hI ha hd _ _ hQe => kfa_quickEqv_adapter (extInv := extInv) hExtM hLiftExt hI ha hd
        (kfa_eqv_sort_refl _) (TrExprS.sort rfl) hSort1Ty hQe) hQ1
  -- `akfThmVal claimRet` (depth 12) → `lean__tc_check` (13) → `lk_tc_check` (14)!
  have hRec14 : lkTcFullRecEnv Γext 14 "lk_tc_check" [i64, i64, i64] [i64]
      (cfgMs.tc, e, 1#64, ()) m Q (fun _ _ _ _ => False) := by
    refine lkTcFullRecEnv_core_intro hFnLk ?_
    change lkTcCheckSpec (lkTcFullStepPrev Γext 13) (cfgMs.tc, e, 1#64, ()) m Q
      (fun _ _ _ _ => False)
    dsimp only [lkTcCheckSpec, cWrapExpE, mTcRt]
    obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hm)
    refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
    let Qln : Post [.bool, i64, i32] := fun (ok, r, _, ()) m1 => ∃ H1,
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F 0 kf m1) ∧
      (ok = true → r ≠ 0#64 ∧ LiveExprIn H1 r (akfValTy claimRet) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R r) A F 0
          kf m1)
    refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
      (lkTcFullRecBelow_iff Γext 14 _ _ _ _ _ _ _).mpr ⟨13, by omega,
        lkTcFullRecEnv_core_intro hFnLn ?_⟩⟩, ?_⟩
    · change leanTcCheckSpec (lkTcFullStepPrev Γext 12) (cfgMs.rt, cfgMs.tc, e, 1#64, ()) m Qln
        (fun _ _ _ _ => False)
      dsimp only [leanTcCheckSpec]
      refine akf_updLp_nil_ok hm fun prevLp m0 hRestKf hRestMs hI0 => ?_
      refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnCore),
        (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨12, by omega,
          akf_inferApp_step_ok (extInv := extInv) (dF := 6) (dA := 2) (dEq := 4) hM0 (by omega)
            (by omega) (by omega) (by omega) hExtM hExtF hLiftExt hI0 he hRe
            (by simp [akfValTy, LkExpr.instantiatePure])
            (kfa_expTy_thmVal progNat fuelNat workCap claimRet)
            (fun _ hI hfn hRfn hQf => hReflU64 hI hfn hRfn hQf)
            (fun _ hI harg hRarg hQa => akf_inferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3
              hkBmax hLkenvEq hExtM hExtF hPins hEqEnv hI harg hRarg (Or.inl ⟨_, rfl⟩)
              (by simp [akfExpectedTy]) hQa)
            (fun _ hI ha hd _ _ hQe => kfa_quickEqv_adapter (extInv := extInv) hExtM hLiftExt hI
              ha hd (kfa_eqv_const_refl _ _) (.const rfl) (kfa_hasType_nat hRecs) hQe)
            fun _ _ _ H1 m1 hMs1 hF1 hT1 => ⟨H1, hMs1, hF1, hT1⟩⟩⟩, ?_⟩
      rintro ⟨ok, r, _, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
      cases ok
      · exact hRestMs H1 R m1 hMs1 (hF1 rfl) _ fun m2 hI2 =>
          ⟨H1, hMs1, fun _ => hI2, fun h => by cases h⟩
      · obtain ⟨hr0, hrL, hI1⟩ := hT1 rfl
        exact hRestKf H1 (rcAdd1 R r) m1 hMs1 hI1 _ fun m2 hI2 =>
          ⟨H1, hMs1, (fun h => by cases h), fun _ => ⟨hr0, hrL, hI2⟩⟩
    · rintro ⟨ok, r, _, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
      cases ok
      · simp only [↓reduceIte]
        exact UnivV2LiveKissatHitDefEqInfer.khds_ensureErr_inv
          (fun {_} hex h1 h2 {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, hLiftExt hex h1 h2 h⟩)
          (hF1 rfl) fun m2 hI2 => hQ 0#64 H1 m2 hMs1 (fun _ => hI2) (fun h => absurd rfl h)
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨hr0, hrL, hI1⟩ := hT1 rfl
        exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h =>
          Or.inr ⟨List.mem_map_of_mem hex, hLiftExt hex h1 h2 h⟩)
          (hQ r H1 m1 hMs1 (fun h => absurd h hr0) fun _ => ⟨hrL, hI1⟩)
  exact lkTcFullRecEnv_self_le_semL2 api (by omega) (by omega)
    (lkTcFullRecMod_mem_core hFnLk) hRec14

end

#assert_std3 akf_inferApp_step_ok
#assert_std3 akf_inferEqApp_ioTrue_ok
#assert_std3 akf_isProp_eqApp_ok
#assert_std3 akf_tcCheck_thmType_ok
#assert_std3 akf_tcEnsureSort_prop_ok
#assert_std3 akf_tcIsProp_thmType_ok
#assert_std3 akf_tcCheck_thmVal_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksTcApps
