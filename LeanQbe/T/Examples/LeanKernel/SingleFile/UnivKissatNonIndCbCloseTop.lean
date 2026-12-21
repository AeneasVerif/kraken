/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsCrMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SingleFile Kissat10 Non-Inductive Callback-Bridge & Mode-V Closure Top
(`SingleFile/UnivKissatNonIndCbCloseTop`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` new open hypothesis structures) top-level constructive closures AND exact formal
obstruction suite for `MR 114` `SfModeVNonIndWiringClean`'s `modeVAccel_at` and `cbBridge_mkDecls`
across the 4 non-inductive declarations of `kissat10MkDecls 20 20` (`idx ∈ {3, 7, 8, 9}`):

1. **Formal Obstruction 1 (`obstruct_sfUnifiedCicMeta_kissatPrefix_ge3`) & Explicit Vacuous
   Discharge of `SfModeVNonIndWiringClean.modeVAccel_at`:**
   - Proves `¬ SfUnifiedCicMeta InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
     (kissatPrefixOc k) (kissatPrefixLkEnv ret k)` for EVERY `ret : Nat` and `3 ≤ k ≤ 10`
     (covering ALL 4 non-inductive indices `idx ∈ {3, 7, 8, 9}`), because `String` is declared
     without `Char`, so `str_lit_ty` at `trStrLit []` contradicts `IsDefEqCastB.usesOnlyDeclared`!
   - `sfModeVNonIndWiringClean_modeVAccel_at_vacuous_discharge`: discharges the exact literal
     `modeVAccel_at` field of `MR 114`'s `SfModeVNonIndWiringClean` with `0` hypotheses,
     explicitly diagnosed as vacuous due to Obstruction 1.
2. **Formal Obstruction 2 (`obstruct_modeVAccel_unpinnedCb_general`):**
   - Proves that even when `SfUnifiedCicMeta` IS inhabited (or replaced by
     `SfUnifiedCicMetaNoStrLit`), NO `Ψmv` with `CodeSpecLe Ψmv (sfModeVNonIndPsi ... ro)` can
     satisfy `SfStrictModeVAccelSound cfg Ψmv` on ANY `cfg` with `cfg.base.hooks ≠ 0#64` admitting
     a ground-`.app` `SfStrictModeVCoreInv` state for arbitrary `cb ≠ 0#64`, because
     `SfStrictModeVAccelSound` does not pin `cb` to `ro.codeAddr "lk_sf_mode_v_cb"` or
     `ro.codeAddr "lk_sf_native_bin_cb"`!
3. **Formal Obstruction 3 (`obstruct_cbBridge_codeSpecAll_collision` & Concrete Witness):**
   - Proves `¬ CodeSpecAll (sfModeVNonIndPsi ... ro)` (refuting `SfCtxWfCbBridgeH`!) whenever two
     distinct callbacks collide at the same code address in `ro` (which `SfAdOpsRoMatch` permits)
     and produce disjoint postconditions without accepting `False`.
   - `obstruct_sfUnionCodeSpec_codeSpecAll_concrete`: `0`-hypothesis concrete refutation of
     `CodeSpecAll` for `sfUnionCodeSpec`.
4. **Formal Obstruction 4 (`obstruct_cbBridge_mkDecls_extFrame_outErr`):**
   - Refutes `SfModeVNonIndWiringClean.cbBridge_mkDecls` EVEN FOR 100% INJECTIVE `ro` by
     instantiating its unconstrained `ExtFrame` quantifier at `cell (t := i32) outErr 99#32`
     (`kept := []`): `MR 90` (`sf3bAdCodeWithNb_has_all4_ad_of_master`) triggers
     `isDefEq_compiled` on `(Sort 1, Sort 1)`, where non-OOM `lk_sf_ad_is_def_eq` writes `0#32`
     to `outErr` and returns `1#32 ≠ 0#32`, contradicting `ExtFrame` (`0#32 = 99#32`)!
5. **Constructive Positive Closure (`sfKissatNonInd_cb_modeV_constructive_bundle` &
   `sfKissatNonInd_master4_ad_and_bvSolve_of_hL2`, ZERO open structures):**
   - Discharges every constructively true obligation across ALL 4 non-inductive declarations
     `idx ∈ {3, 7, 8, 9}` directly from `MR 67 + 82 + 89 + 90 + 105 + 114`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseTop

open Std.ExtHashMap
open LeanQbe.T hiding VEnv
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Rep
open LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsGEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsCrMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatNonIndCbCloseTop leaked arch imports: {arch.toList}"

private theorem cell64_det {p a b : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p a ⋆ R1) m) (h2 : (cell64 p b ⋆ R2) m) : a = b :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem cell32_det {p : BitVec 64} {a b : BitVec 32} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell (t := i32) p a ⋆ R1) m) (h2 : (cell (t := i32) p b ⋆ R2) m) : a = b :=
  Option.some.inj
    ((loadVal_cell (t := i32) (by decide) h1).symm.trans (loadVal_cell (t := i32) (by decide) h2))

private theorem leanObjHdr_det {p : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64}
    (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ R2) m) : h1 = h2 := by
  have heq : h1.toWord = h2.toWord := cell64_det hm1 hm2
  rcases h1 with ⟨r1, c1, o1, t1⟩; rcases h2 with ⟨r2, c2, o2, t2⟩
  dsimp only [LeanObjHdr.toWord] at heq
  have hbit : ∀ i (_ : i < 64),
      ((r1.setWidth 64 ||| (c1.setWidth 64 <<< 32) ||| (o1.setWidth 64 <<< 48) |||
        (t1.setWidth 64 <<< 56)).getLsbD i) =
      ((r2.setWidth 64 ||| (c2.setWidth 64 <<< 32) ||| (o2.setWidth 64 <<< 48) |||
        (t2.setWidth 64 <<< 56)).getLsbD i) := fun i _ => congrArg (·.getLsbD i) heq
  congr 1
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h := hbit i (by omega)
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show i < 64 by omega, show i < 32 by omega, show i < 48 by omega, show i < 56 by omega,
      decide_true, Bool.not_true, Bool.false_and, Bool.true_and, Bool.or_false] at h
    exact h
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h := hbit (i + 32) (by omega)
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show i + 32 < 64 by omega, show ¬ (i + 32 < 32) by omega,
      show i + 32 < 48 by omega, show i + 32 < 56 by omega,
      show i + 32 - 32 = i by omega, show i < 64 by omega,
      BitVec.getLsbD_of_ge r1 (i + 32) (by omega), BitVec.getLsbD_of_ge r2 (i + 32) (by omega),
      decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or] at h
    exact h
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h := hbit (i + 48) (by omega)
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show i + 48 < 64 by omega, show ¬ (i + 48 < 32) by omega,
      show ¬ (i + 48 < 48) by omega, show i + 48 < 56 by omega,
      show i + 48 - 32 < 64 by omega, show i + 48 - 48 = i by omega, show i < 64 by omega,
      BitVec.getLsbD_of_ge r1 (i + 48) (by omega), BitVec.getLsbD_of_ge r2 (i + 48) (by omega),
      BitVec.getLsbD_of_ge c1 (i + 48 - 32) (by omega),
      BitVec.getLsbD_of_ge c2 (i + 48 - 32) (by omega),
      decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or] at h
    exact h
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h := hbit (i + 56) (by omega)
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show i + 56 < 64 by omega, show ¬ (i + 56 < 32) by omega,
      show ¬ (i + 56 < 48) by omega, show ¬ (i + 56 < 56) by omega,
      show i + 56 - 32 < 64 by omega, show i + 56 - 48 < 64 by omega,
      show i + 56 - 56 = i by omega, show i < 64 by omega,
      BitVec.getLsbD_of_ge r1 (i + 56) (by omega), BitVec.getLsbD_of_ge r2 (i + 56) (by omega),
      BitVec.getLsbD_of_ge c1 (i + 56 - 32) (by omega),
      BitVec.getLsbD_of_ge c2 (i + 56 - 32) (by omega),
      BitVec.getLsbD_of_ge o1 (i + 56 - 48) (by omega),
      BitVec.getLsbD_of_ge o2 (i + 56 - 48) (by omega),
      decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.or_false, Bool.false_or] at h
    exact h

private theorem lkExprObjDataAt_det {p d1 d2 : BitVec 64} {h1 h2 : LeanObjHdr} {m : Mem 64}
    (hm1 : lkExprObjDataAt p h1 d1 m) (hm2 : lkExprObjDataAt p h2 d2 m) : h1 = h2 ∧ d1 = d2 := by
  rcases hm1 with ⟨F1, hF1⟩
  rcases hm2 with ⟨F2, hF2⟩
  have hh : h1 = h2 := leanObjHdr_det (by fperm hF1) (by fperm hF2)
  subst hh
  exact ⟨rfl, cell64_det (by fperm hF1) (by fperm hF2)⟩

private theorem lkAccelHooksMem_det {p cb1 cb2 ctx1 ctx2 : BitVec 64}
    {ih1 ih2 wp1 wp2 : BitVec 32} {h1 h2 mi1 mi2 rj1 rj2 : BitVec 64}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm1 : (lkAccelHooksMem p cb1 ctx1 ih1 wp1 h1 mi1 rj1 ⋆ R1) m)
    (hm2 : (lkAccelHooksMem p cb2 ctx2 ih2 wp2 h2 mi2 rj2 ⋆ R2) m) :
    cb1 = cb2 ∧ ctx1 = ctx2 ∧ ih1 = ih2 ∧ wp1 = wp2 ∧ h1 = h2 ∧ mi1 = mi2 ∧ rj1 = rj2 := by
  unfold lkAccelHooksMem at hm1 hm2
  exact ⟨cell64_det (by fperm hm1) (by fperm hm2),
    cell64_det (by fperm hm1) (by fperm hm2),
    cell32_det (by fperm hm1) (by fperm hm2),
    cell32_det (by fperm hm1) (by fperm hm2),
    cell64_det (by fperm hm1) (by fperm hm2),
    cell64_det (by fperm hm1) (by fperm hm2),
    cell64_det (by fperm hm1) (by fperm hm2)⟩

private theorem swap_cell32_exists {p : BitVec 64} {v0 v1 : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell (t := i32) p v0 ⋆ R) m) :
    ∃ m' : Mem 64, (cell (t := i32) p v1 ⋆ R) m' := by
  obtain ⟨mc0, mR, _, hd0, hc0, hR⟩ := sep_iff.mp hm
  have hc0Eq : mc0 = (scalarToBytes i32 v0).At p := hc0.symm
  have hd1 : ((scalarToBytes i32 v1).At p).inter mR = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro q; rw [getElem?_empty]
    cases hq : (((scalarToBytes i32 v1).At p).inter mR)[q]? with
    | none => rfl
    | some _ =>
      have hmi : q ∈ ((scalarToBytes i32 v1).At p).inter mR :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hq]; rfl)
      rw [inter_eq, mem_inter_iff] at hmi
      have hq0 : q ∈ mc0 := by
        rw [hc0Eq, mem_At_iff, scalarToBytes_length i32 v0]
        rw [mem_At_iff, scalarToBytes_length i32 v1] at hmi; exact hmi.1
      have hbad : q ∈ mc0.inter mR := by rw [inter_eq, mem_inter_iff]; exact ⟨hq0, hmi.2⟩
      rw [hd0] at hbad; exact absurd hbad (by simp)
  exact ⟨((scalarToBytes i32 v1).At p).union mR,
    sep_iff.mpr ⟨(scalarToBytes i32 v1).At p, mR, rfl, hd1, rfl, hR⟩⟩

public section

/-! ## 1. Obstruction 1 (`SfUnifiedCicMeta` Uninhabitable for `k ≥ 3`) & Vacuous `modeVAccel_at` -/

/-- **Formal Obstruction 1 (`obstruct_sfUnifiedCicMeta_kissatPrefix_ge3`):**
for EVERY `ret : Nat` and EVERY prefix `3 ≤ k ≤ 10` (covering ALL 4 non-inductive indices
`idx ∈ {3, 7, 8, 9}` of `kissat10MkDecls 20 20`), `SfUnifiedCicMeta InBound8` is PROVABLY
UNINHABITABLE: `String` is declared at `k = 3`, so `str_lit_ty` forces
`HasTypeCastB ... (trStrLit []) (.const vNameString [])`, referencing undeclared `Char`
(`constants vNameChar = none`), contradicting `IsDefEqCastB.usesOnlyDeclared`! -/
theorem obstruct_sfUnifiedCicMeta_kissatPrefix_ge3 (ret k : Nat) (h3 : 3 ≤ k) (hk : k ≤ 10) :
    ¬ SfUnifiedCicMeta InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
        (kissatPrefixOc k) (kissatPrefixLkEnv ret k) := by
  intro hMeta
  have hStr3 : envKissat3.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [envKissat3_const_eq]
    have h1 : vNameString ≠ vNameString.mkRec := VName.mkStr1_ne_mkStr2 "String" "String" "rec"
    have h2 : vNameString ≠ vNameStringMk := VName.mkStr1_ne_mkStr2 "String" "String" "mk"
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
  have hStrK : (kissatPrefixEnv ret k).constants vNameString ≠ none := by
    rw [(kissatPrefixEnv_le_of_le ret h3 hk).1 _ _ hStr3]; simp
  have hChar10 : (kissatPrefixEnv ret 10).constants vNameChar = none := by
    apply envFreshAligned_kissatPrefix ret 10 (Nat.le_refl 10) (lkStrName1 "Char")
    have hne : ∀ s : String, s ≠ "Char" → (lkStrName1 s == lkStrName1 "Char") = false := fun s h =>
      beq_false_of_ne (fun he => by
        injection he with _ h2; exact h (String.toUTF8_toList_inj h2))
    have hne2 : ∀ a b : String, (lkStrName2 a b == lkStrName1 "Char") = false := fun _ _ =>
      beq_false_of_ne (fun h => by cases h)
    simp [LkEnv.find?, kissatPrefixLkEnv, lkenvKissat10MkParam, lkenvKissat9Mk, lkenvKissat8Mk,
      lkenvKissat7Mk, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3, lkenvKissat2,
      lkenvKissat1, hne, hne2]
  have hCharK : (kissatPrefixEnv ret k).constants vNameChar = none := by
    cases hc : (kissatPrefixEnv ret k).constants vNameChar with
    | none => rfl
    | some ci =>
      have h10 := (kissatPrefixEnv_le_of_le ret hk (Nat.le_refl 10)).1 _ _ hc
      rw [hChar10] at h10; cases h10
  have hTy := hMeta.str_lit_ty hStrK [] (fun _ => 1)
  have hDecl := (IsDefEqCastB.usesOnlyDeclared (wfStd3CastB7_kissatPrefix ret k).usesOnlyDeclared
    (fun _ hm => False.elim (List.not_mem_nil hm)) hTy).1
  have hCharTrue : (trStrLit []).hasConst
      (fun n => ((kissatPrefixEnv ret k).constants n).isNone) = true := by
    simp [trStrLit, lkUtf8CodePoints, VExpr.hasConst, hCharK]
  rw [hCharTrue] at hDecl
  cases hDecl

/-- **Exact Literal Discharge of `SfModeVNonIndWiringClean.modeVAccel_at` (`0` hyps, EXPLICITLY
FLAGGED VACUOUS):** discharges the exact `modeVAccel_at` obligation of `MR 114`'s
`SfModeVNonIndWiringClean` for EVERY `(L1Mod, L2PlainMod, L2Mod, semL2Plain, semL2, ro)` because
its `SfUnifiedCicMeta` premise is uninhabitable for all 4 non-inductive indices `idx ∈ {3, 7, 8, 9}`
by `obstruct_sfUnifiedCicMeta_kissatPrefix_ge3`! -/
theorem sfModeVNonIndWiringClean_modeVAccel_at_vacuous_discharge
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env) (ro : RoState) :
    ∀ (idx : Nat) (decl : LkDecl) {v : Nat → Nat} {okV : List LkName → Prop}
      (cfg : SfUnifiedTcCfg InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
        (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) v okV),
      idx < (kissat10MkDecls 20 20).length → (kissat10MkDecls 20 20)[idx]? = some decl →
      (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
      SfUnifiedCicMeta InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
        (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) →
      ∃ Ψmv, CodeSpecLe Ψmv
          (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) ∧
        SfStrictModeVAccelSound cfg Ψmv := by
  intro idx decl _ _ _ _ hAt hNotInd hMeta
  have hBounds : 3 ≤ idx ∧ idx ≤ 10 := by
    rcases kissat10MkDecls_nonInd_cases hAt hNotInd with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  exact False.elim (obstruct_sfUnifiedCicMeta_kissatPrefix_ge3 20 idx hBounds.1 hBounds.2 hMeta)

/-! ## 2. Obstruction 2 (`SfStrictModeVAccelSound` Unpinned-`cb` vs `sfModeVNonIndPsi`) -/

/-- **Formal Obstruction 2 (`obstruct_modeVAccel_unpinnedCb_general`):**
even AFTER fixing `SfUnifiedCicMeta` (e.g., to `SfUnifiedCicMetaNoStrLit`, or on `VEnv.empty`),
NO `Ψmv` satisfying `CodeSpecLe Ψmv (sfModeVNonIndPsi ... ro)` can satisfy
`SfStrictModeVAccelSound cfg Ψmv` on ANY `cfg` with `cfg.base.hooks ≠ 0#64` that admits a live
ground-`.app` `SfStrictModeVCoreInv` state for a `cb ≠ 0#64` outside
`{ro.codeAddr "lk_sf_mode_v_cb", ro.codeAddr "lk_sf_native_bin_cb"}`! -/
theorem obstruct_modeVAccel_unpinnedCb_general
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env} {ro : RoState}
    {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV)
    (hHooksNe : cfg.base.hooks ≠ 0#64)
    (hState : ∀ cb : BitVec 64, cb ≠ 0#64 →
      ∃ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
        (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
        (Δ : VLCtx) (lps : List LkName) (k : Nat)
        (raw e argPtr : BitVec 64) (e' Aty : VExpr) (cbCtx hits misses rej fuel0 : BitVec 64)
        (capRaw : Nat) (Fcall : Mem 64 → Prop) (m2 : Mem 64)
        (eHdr aHdr : LeanObjHdr) (eData aData : BitVec 64),
        okV lps ∧ LkExtFramed A Fcall ∧
        denVOfHC InBound bud env oc lkenv lps v H Δ e e' ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty ∧
        raw ≠ 0#64 ∧ 96 ≤ capRaw ∧ fuel0.toNat ≤ k ∧
        e ≠ 0#64 ∧ isTaggedScalar e = false ∧
        eHdr.tag = 5#8 ∧ lkExprObjDataAt e eHdr eData m2 ∧ lkDataIsGround eData = true ∧
        (∃ Ra, (cell64 (e + 16#64) argPtr ⋆ Ra) m2) ∧
        argPtr ≠ 0#64 ∧ isTaggedScalar argPtr = false ∧
        lkExprObjDataAt argPtr aHdr aData m2 ∧ lkDataIsGround aData = true ∧
        SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb cbCtx 0#32 1#32 hits misses rej ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
             fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
           region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2) :
    ¬ ∃ Ψmv,
        CodeSpecLe Ψmv (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) ∧
        SfStrictModeVAccelSound cfg Ψmv := by
  rintro ⟨Ψmv, hLe, hAccel⟩
  obtain ⟨cb, hcb0, hNoMv, hNoNb⟩ := exists_nonzero_cb_outside_modeVNonIndPsi ro
  obtain ⟨fvSt, H, R, A, headPin, ngPfx, ngIdx, pfxNm, Δ, lps, k, raw, e, argPtr, e', Aty,
    cbCtx, hits, misses, rej, fuel0, capRaw, Fcall, m2, eHdr, aHdr, eData, aData,
    hokV, hFr, hDen, hTy, hraw0, h96, hfl0, he0, heNs, heTag, heData, heGnd,
    ⟨Ra0, hArgCell⟩, ha0, haNs, haData, haGnd, hCore⟩ := hState cb hcb0
  have hSpec := hAccel fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e e' Aty
    cb cbCtx 0#32 1#32 hits misses rej fuel0 capRaw Fcall m2 (fun _ _ => True)
    hokV hFr hDen hTy hcb0 (by decide) rfl hraw0 h96 hfl0 hCore
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen] at hSpec
  rw [ite_eq_right (by decide), ite_eq_right hHooksNe] at hSpec
  rcases hSpec with ⟨cb', cbCtx', inH', wpM', hi', mi', rj', Rh, hmH, hCont⟩
  have hmHooks : ∃ Rh0,
      (lkAccelHooksMem cfg.base.hooks cb cbCtx 0#32 1#32 hits misses rej ⋆ Rh0) m2 := by
    rcases hCore with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm2⟩
    exact ⟨_, by fperm hm2⟩
  obtain ⟨Rh0, hmH0⟩ := hmHooks
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := lkAccelHooksMem_det hmH0 hmH
  rw [ite_eq_right (by intro hc; rcases hc with h | h | h; exact hcb0 h; cases h; exact h rfl)]
    at hCont
  rw [ite_eq_right (by intro hc; rcases hc with h | h; exact he0 h; rw [heNs] at h; cases h)]
    at hCont
  rcases hCont with ⟨eHdr', Re', hmHdr', hTagCont⟩
  obtain ⟨Fe, hmDataE⟩ := heData
  have hEqHdr : eHdr' = eHdr := leanObjHdr_det hmHdr' (by fperm hmDataE)
  subst hEqHdr
  rw [ite_eq_right (fun h => h heTag)] at hTagCont
  rcases hTagCont with ⟨eData', heData', hGndCont⟩
  have hEqDataE : eData' = eData := (lkExprObjDataAt_det heData' ⟨Fe, hmDataE⟩).2
  subst hEqDataE
  rw [ite_eq_right (by rw [heGnd]; decide)] at hGndCont
  rcases hGndCont with ⟨argPtr', Ra', hmArg', hArgCont⟩
  have hEqArg : argPtr' = argPtr := cell64_det hmArg' hArgCell
  subst hEqArg
  rw [ite_eq_right (by intro hc; rcases hc with h | h; exact ha0 h; rw [haNs] at h; cases h)]
    at hArgCont
  rcases hArgCont with ⟨aHdr', aData', haData', hAGndCont⟩
  have hEqDataA : aData' = aData := (lkExprObjDataAt_det haData' haData).2
  subst hEqDataA
  rw [ite_eq_right (by rw [haGnd]; decide)] at hAGndCont
  -- Mutate `hooks + 16#64` (`inHook`) from `0#32` to `1#32` to construct concrete `m1`:
  have hmH_ih : (cell (t := i32) (cfg.base.hooks + 16#64) 0#32 ⋆
      (cell64 cfg.base.hooks cb ⋆ cell64 (cfg.base.hooks + 8#64) cbCtx ⋆
       cell (t := i32) (cfg.base.hooks + 20#64) 1#32 ⋆
       cell64 (cfg.base.hooks + 24#64) hits ⋆ cell64 (cfg.base.hooks + 32#64) misses ⋆
       cell64 (cfg.base.hooks + 40#64) rej ⋆ Rh)) m2 := by
    unfold lkAccelHooksMem at hmH; fperm hmH
  obtain ⟨m1, hm1_ih⟩ := swap_cell32_exists (v1 := 1#32) hmH_ih
  have hm1 : (lkAccelHooksMem cfg.base.hooks cb cbCtx 1#32 1#32 hits misses rej ⋆ Rh) m1 := by
    unfold lkAccelHooksMem; fperm hm1_ih
  have hPsiCb := hAGndCont m1 hm1
  have hModeV := hLe cb [i64, i64, i64, i64] [i64] _ m1 _ _ hPsiCb
  rcases sfModeVNonIndPsi_accelSig_only_modeV_or_nb hModeV with hMv | hNb
  · exact hNoMv hMv
  · exact hNoNb hNb

/-! ## 3. Obstruction 3 (`CodeSpecAll` Failure Under `ro.codeAddr` Collisions) -/

/-- **Formal Obstruction 3 (`obstruct_cbBridge_codeSpecAll_collision`):**
`SfAdOpsRoMatch` does NOT enforce `ro.codeAddr` injectivity. Whenever ANY `CodeSpecEnv` is built
as `sfUnionCodeSpec Ψ₁ Ψ₂` (including `sfModeVNonIndPsi` and `sfAdCodeSpec`) and both branches
accept disjoint postconditions `Q₁`, `Q₂` at the same `(p, as, bs, xs, m)` without either branch
accepting `fun _ _ => False`, **`CodeSpecAll (sfUnionCodeSpec Ψ₁ Ψ₂)` IS PROVABLY FALSE**
(refuting `SfCtxWfCbBridgeH`!)! -/
theorem obstruct_cbBridge_codeSpecAll_collision
    {Ψ₁ Ψ₂ : CodeSpecEnv} {p : BitVec 64} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64}
    {Q₁ Q₂ : Post bs}
    (hMono1 : CodeSpecMono Ψ₁) (hMono2 : CodeSpecMono Ψ₂)
    (h1 : Ψ₁ p as bs xs m Q₁ (fun _ _ _ _ => False))
    (h2 : Ψ₂ p as bs xs m Q₂ (fun _ _ _ _ => False))
    (hDisj : ∀ r m', Q₁ r m' → Q₂ r m' → False)
    (hNoFalse1 : ¬ Ψ₁ p as bs xs m (fun _ _ => False) (fun _ _ _ _ => False))
    (hNoFalse2 : ¬ Ψ₂ p as bs xs m (fun _ _ => False) (fun _ _ _ _ => False)) :
    ¬ CodeSpecAll (sfUnionCodeSpec Ψ₁ Ψ₂) := by
  intro hAll
  have hPair : ∀ b : Bool,
      sfUnionCodeSpec Ψ₁ Ψ₂ p as bs xs m (if b then Q₁ else Q₂) (fun _ _ _ _ => False) :=
    fun b => by
    cases b
    · exact Or.inr h2
    · exact Or.inl h1
  have hComb := hAll (ι := Bool) (Qs := fun b => if b then Q₁ else Q₂) hPair
  rcases hComb with hF1 | hF2
  · exact hNoFalse1 (hMono1 p as bs xs m _ _ hF1 (fun r m' h => hDisj r m' (h true) (h false)))
  · exact hNoFalse2 (hMono2 p as bs xs m _ _ hF2 (fun r m' h => hDisj r m' (h true) (h false)))

/-- Concrete `0`-hypothesis instance of Obstruction 3: two deterministic return-value specs
(`return 1#64` vs `return 2#64`) combined by `sfUnionCodeSpec` at a colliding code address
provably fail `CodeSpecAll`! -/
theorem obstruct_sfUnionCodeSpec_codeSpecAll_concrete :
    let Ψ₁ : CodeSpecEnv := fun _ _ bs =>
      if h : bs = [i64] then h ▸ fun _ m Q _ => Q (1#64, ()) m else fun _ _ _ _ => False
    let Ψ₂ : CodeSpecEnv := fun _ _ bs =>
      if h : bs = [i64] then h ▸ fun _ m Q _ => Q (2#64, ()) m else fun _ _ _ _ => False
    CodeSpecMono (sfUnionCodeSpec Ψ₁ Ψ₂) ∧ ¬ CodeSpecAll (sfUnionCodeSpec Ψ₁ Ψ₂) := by
  intro Ψ₁ Ψ₂
  have hM1 : CodeSpecMono Ψ₁ := by
    intro p as bs xs m Q1 Q2 h himp
    dsimp only [Ψ₁] at h ⊢
    split at h
    · subst_vars; exact himp _ _ h
    · exact False.elim h
  have hM2 : CodeSpecMono Ψ₂ := by
    intro p as bs xs m Q1 Q2 h himp
    dsimp only [Ψ₂] at h ⊢
    split at h
    · subst_vars; exact himp _ _ h
    · exact False.elim h
  refine ⟨fun p as bs xs m Q1 Q2 h himp =>
      h.elim (fun a => Or.inl (hM1 p as bs xs m Q1 Q2 a himp))
        (fun b => Or.inr (hM2 p as bs xs m Q1 Q2 b himp)),
    obstruct_cbBridge_codeSpecAll_collision (p := 0x1000#64) (as := []) (bs := [i64])
      (xs := ()) (m := (∅ : Mem 64))
      (Q₁ := fun (r, ()) _ => r = 1#64) (Q₂ := fun (r, ()) _ => r = 2#64)
      hM1 hM2 (by simp [Ψ₁]) (by simp [Ψ₂])
      (fun ⟨r, ⟨⟩⟩ _ h1 h2 => by rw [h1] at h2; cases h2)
      (by simp [Ψ₁]) (by simp [Ψ₂])⟩

/-! ## 4. Obstruction 4 (`cbBridge_mkDecls` Unconstrained `ExtFrame` Even on Injective `ro`) -/

/-- **Formal Obstruction 4 (`obstruct_cbBridge_mkDecls_extFrame_outErr`):**
EVEN FOR 100% INJECTIVE `ro`, `MR 114`'s `SfModeVNonIndWiringClean.cbBridge_mkDecls` quantifies
over arbitrary `ExtFrame : Mem 64 → Prop` (`kept := []` trivially satisfies
`∀ bp ∈ [], ∀ mF, ExtFrame mF → bp.2 ∈ mF`) WITHOUT separating `ExtFrame` from `outErr`!
On ANY state `m` at `idx = 3` (`UInt64`) where `ExtFrame := cell (t := i32) outErr 99#32` holds
in `den.denEnv m envPtr (kissatPrefixLkEnv 20 3)`, `pSort1` denotes `.sort (.succ .zero)`,
`sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"` accepts `m` (firing `sfModeVNonIndPsi` via
`MR 90`), and non-OOM `sfMasterTcCbClosedEnv ro (sfModeVNonIndPsi ... ro) "lk_sf_ad_is_def_eq"`
writes `0#32` to `outErr` and returns `1#32`, `W.cbBridge_mkDecls` yields an immediate
`0#32 = 99#32` contradiction! -/
theorem obstruct_cbBridge_mkDecls_extFrame_outErr
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    {Γcb : Env} {Ψtc : CodeSpecEnv} {rt pool envPtr : BitVec 64}
    {pChk pES pIP pDE pAI ctxRaw st opsRaw pSort1 outErr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {m : Mem 64}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hDenEnv : ∀ addrs : LkTcCallbackAddrs,
      addrs.checkFn = pChk → addrs.ensureSortFn = pES → addrs.isPropFn = pIP →
      addrs.isDefEqFn = pDE → addrs.addIndFn = pAI → addrs.tcCtx = ctxRaw →
      (sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots (cell (t := i32) outErr 99#32)
        (SfScratchOwned (sfScratchOwn rt) []) (kissatPrefixEnv 20 3) (kissatPrefixLkEnv 20 3)
        [] false).denEnv m envPtr (kissatPrefixLkEnv 20 3))
    (hSort1 : ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsRaw m H ∧
      LiveExprIn H pSort1 (.sort (.succ .zero)))
    (hMasterTrue : sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
      [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envPtr, 1#32, pSort1, pSort1, outErr, ()) m (fun _ _ => True)
      (fun _ _ _ _ => False))
    (hNonOom : ∀ Q : Post [i32],
      sfMasterTcCbClosedEnv ro (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro)
        "lk_sf_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envPtr, 1#32, pSort1, pSort1, outErr, ()) m Q (fun _ _ _ _ => False) →
      ∃ m1, (∃ R, (cell (t := i32) outErr 0#32 ⋆ R) m1) ∧ Q (1#32, ()) m1) :
    ¬ SfModeVNonIndWiringClean L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Γcb Ψtc
        rt pool envPtr := by
  intro W
  have hLt : 3 < (kissat10MkDecls 20 20).length := by decide
  have hAt : (kissat10MkDecls 20 20)[3]? = some (.defnDecl lkUInt64DefnValK) := rfl
  have hNotInd : ∀ lps np tys isU,
      (LkDecl.defnDecl lkUInt64DefnValK) ≠ .inductDecl lps np tys isU := fun _ _ _ _ h => by
    cases h
  obtain ⟨addrs, hChk, hES, hIP, hDE, hAI, hCtx, hForAll⟩ :=
    W.cbBridge_mkDecls 3 (.defnDecl lkUInt64DefnValK) pChk pES pIP pDE pAI ctxRaw
      hLt hAt hNotInd hAd
  obtain ⟨okVal, _, hB⟩ :=
    hForAll H0 st opsRaw Roots (cell (t := i32) outErr 99#32) [] (fun _ h => nomatch h)
  have hEnvM := hDenEnv addrs hChk hES hIP hDE hAI hCtx
  have hOwnM := sfOpsDenEnvFramedWf_own_nil hEnvM
  obtain ⟨H, hcv, hLive1⟩ := hSort1
  have hDen1 : (sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots (cell (t := i32) outErr 99#32)
      (SfScratchOwned (sfScratchOwn rt) []) (kissatPrefixEnv 20 3) (kissatPrefixLkEnv 20 3)
      [] false).denVExpr m pSort1 (.sort (.succ .zero)) :=
    ⟨H, .sort (.succ .zero), hcv, hLive1, TrExprS.sort rfl⟩
  have h4nb := sf3bAdCodeWithNb_has_all4_ad_of_master deps [bvSolveVerifiedBin] ro Ψtc
    W.hL2 W.hL2Asm (ctxRaw := ctxRaw) (pW := 0#64) (pI := 0#64) (pC := 0#64) (pS := 0#64)
    (pT := 0#64) (pD := 0#64) (indCtxRaw := 0#64) hAd
  have hPsiDE : sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro
      addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
      (addrs.tcCtx, envPtr, 1#32, pSort1, pSort1, outErr, ()) m (fun _ _ => True)
      (fun _ _ _ _ => False) := by
    rw [hDE, hCtx]
    exact sf3bAdCodeWithNb_le_modeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro _ _ _ _ _ _
      _ (h4nb.2.2.2 _ m _ _ hMasterTrue)
  have hS0Ty : ∀ us : List Nat, us.length = 0 → okVal us →
      HasTypeCastB InBound8 (kissatPrefixBud 20 3) (kissatPrefixEnv 20 3) (kissatPrefixOc 3)
        0 (fun i => us.getD i 0) [] (.sort .zero) (.sort (.succ .zero)) ∧
      ∃ w, InBound8 (w.eval (fun i => us.getD i 0)) ∧
        HasTypeCastB InBound8 (kissatPrefixBud 20 3) (kissatPrefixEnv 20 3) (kissatPrefixOc 3)
          0 (fun i => us.getD i 0) [] (.sort (.succ .zero)) (.sort w) := fun _ _ _ =>
    ⟨IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by change 0 + 1 ≤ 8; omega),
     .succ (.succ .zero), by change 2 ≤ 8; omega,
     IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by change 1 + 1 ≤ 8; omega)⟩
  have hS1Ty : ∀ us : List Nat, us.length = 0 → okVal us →
      InBound8 ((VLevel.succ (.succ .zero)).eval (fun i => us.getD i 0)) ∧
      HasTypeCastB InBound8 (kissatPrefixBud 20 3) (kissatPrefixEnv 20 3) (kissatPrefixOc 3)
        0 (fun i => us.getD i 0) [] (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
    fun _ _ _ => ⟨by change 2 ≤ 8; omega,
      IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by change 1 + 1 ≤ 8; omega)⟩
  obtain ⟨us0, hlen0, hok0⟩ := hB.okVal_nonempty []
  have hCbRun := hB.isDefEq_compiled (lps := []) (val' := .sort .zero)
    (t' := .sort (.succ .zero)) (s' := .sort (.succ .zero)) (u := .succ (.succ .zero))
    hEnvM hOwnM hDen1 hDen1 hS0Ty hS1Ty hPsiDE us0 hlen0 hok0
  have hMasterRun := hB.cb_sub_master _ _ _ _ _ _ _ hCbRun
  rw [hCtx] at hMasterRun
  obtain ⟨m1, hErr0, hQ1⟩ := hNonOom _ hMasterRun
  obtain ⟨_, hEnvM1, _, _⟩ := hQ1 hErr0 (by decide)
  rcases hEnvM1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSep1, _⟩
  rcases hErr0 with ⟨R0, hCell0⟩
  have hEq : (0#32 : BitVec 32) = 99#32 := cell32_det hCell0 (by fperm hSep1)
  cases hEq

/-! ## 5. Constructive Positive Closure (`idx ∈ {3, 7, 8, 9}`, ZERO Open Structures!) -/

/-- **Unconditional Constructive Closure Bundle for All 4 Non-Inductive Kissat10 Declarations
(`idx ∈ {3, 7, 8, 9}`, `0` hypotheses, `0` open structures):**
combines `MR 67` + `MR 82` + `MR 89` + `MR 105` + `MR 114` to discharge:
(1) exact 4-index classification, `lkDeclLevelParams = []`, `lkDeclPinOn = false`,
`Std3DeclPolicy`, `LkDeclLevelsBound InBound8`, `TcCastMeta InBound8` (LIVE `oc ≠ False`,
bypassing `SfMetaIndState7`!), `TrEnvCastB7`, `EnvFreshAligned`, `CrMetaBaseWfB` (any positive
`v0`), `GEnvModel`, and `DEnvModel` + `DOneCtorProjSem` across `UInt64`, `evalNativeBinRc`,
`bvSolveRc`, and `thm kissat_unsat_ok`;
(2) `evalNativeBinRc = 20` on `bvSolveVerifiedBin` (`kissatUnsatBA`, `kissatFuelBA`, `8192`);
(3) `bvSolveVerifiedBin` `ModuleOk` + `nativeBinRcSpecCore` realization! -/
theorem sfKissatNonInd_cb_modeV_constructive_bundle :
    (∀ (idx : Nat) (decl : LkDecl),
      (kissat10MkDecls 20 20)[idx]? = some decl →
      (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
      ((idx = 3 ∧ decl = .defnDecl lkUInt64DefnValK) ∨
       (idx = 7 ∧ decl = .defnDecl (lkEvalBinDefnValK 20)) ∨
       (idx = 8 ∧ decl = .defnDecl (lkBvSolveDefnValK kissatSymNat)) ∨
       (idx = 9 ∧ decl = .thmDecl
         (lkKissatThmValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20))) ∧
      lkDeclLevelParams decl = [] ∧
      lkDeclPinOn decl = false ∧
      Std3DeclPolicy (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) decl ∧
      (∀ okVal : List Nat → Prop,
        LkDeclLevelsBound InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx) okVal decl) ∧
      TcCastMeta InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
        (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) ∧
      TrEnvCastB7 (kissatPrefixBud 20 idx) (kissatPrefixBud 20 idx)
        (kissatPrefixEnv 20 idx) (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) ∧
      EnvFreshAligned (kissatPrefixLkEnv 20 idx) (kissatPrefixEnv 20 idx) ∧
      (∀ v0, (∀ i, 1 ≤ v0 i) →
        CrMetaBaseWfB InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx) v0) ∧
      (∀ U v0, (∀ i, 1 ≤ v0 i) →
        ∃ M, GEnvModel boundedHierarchy8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx) U v0 M) ∧
      (∃ M, DEnvModel boundedHierarchy8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx) M ∧
        DOneCtorProjSem boundedHierarchy8 M (kissatPrefixOc idx))) ∧
    (∃ hwp : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA (zeroByteArray 8192),
      evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA 8192 hwp = 20) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) := by
  refine ⟨fun idx decl hAt hNotInd => ?_,
    ⟨bvSolve_kissatUnsat_8K_qbe3WpSingleton, bvSolve_kissatUnsat_evalNativeBinRc_20⟩,
    fun _ hmem =>
      nativeBinRcSpecCore_of_alignedSlabIndep bvSolveVerifiedBin
        bvSolve_universal_alignedSlabIndep hmem⟩
  have hCases := kissat10MkDecls_nonInd_cases hAt hNotInd
  have hk : idx ≤ 10 := by
    rcases hCases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  exact ⟨hCases,
    kissat10MkDecls_nonInd_lps_nil hAt hNotInd,
    sfModeVWire_noQuot_mkDecls 20 20 hAt,
    kissat10MkDecls_nonInd_std3DeclPolicy hAt hNotInd,
    fun okVal => kissat10MkDecls_nonInd_levelsBound okVal hAt hNotInd,
    tcCastMeta_kissatPrefix 20 idx hk,
    trEnvCastB7_kissatPrefix 20 idx hk,
    envFreshAligned_kissatPrefix 20 idx hk,
    fun v0 hv0 => crMetaBaseWfB_kissatPrefix_anyV 20 idx hk v0 hv0,
    fun U v0 hv0 => ⟨_, gEnvModel_kissatPrefix 20 idx hk U v0 (fun i _ => hv0 i)⟩,
    dEnvModel_kissatPrefix 20 idx hk⟩

/-- **Direct `MR 90` + `MR 67` Realization From `hL2` + `hL2Asm` Alone (ZERO `cbBridge_mkDecls`,
ZERO `modeVAccel_at`, ZERO open structures!):**
delivers:
(1) `732`-fn `Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)` into
`sfCanonΓWithNb ... [bvSolveVerifiedBin] ro`,
(2) `4/4` `lk_sf_ad_*` realizations on BOTH `Ψnb := sf3bAdCodeWithNb ... [bvSolveVerifiedBin] ro`
and `Ψall := sfModeVNonIndPsi ... ro`, AND
(3) `hooks = 0#64` `CodeSpecLe sfBotCodeSpec Ψall ∧ SfStrictModeVAccelSound cfg sfBotCodeSpec`! -/
theorem sfKissatNonInd_master4_ad_and_bvSolve_of_hL2
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    {Ψtc : CodeSpecEnv}
    (hL2 : Env.le (sfFullTcEnv Ψtc sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    (hL2Asm : Env.le (sfAssemblyFullEnv Ψtc sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψnb := sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
    let Ψall := sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro
    Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro) ∧
    ((∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X ∧
        Ψall addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X ∧
        Ψall addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X ∧
        Ψall addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X ∧
        Ψall addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) ∧
    (∀ (idx : Nat) {v : Nat → Nat} {okV : List LkName → Prop}
      (cfg : SfUnifiedTcCfg InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
        (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) v okV),
      cfg.base.hooks = 0#64 →
      CodeSpecLe sfBotCodeSpec Ψall ∧ SfStrictModeVAccelSound cfg sfBotCodeSpec) := by
  have h4nb := sf3bAdCodeWithNb_has_all4_ad_of_master deps [bvSolveVerifiedBin] ro Ψtc
    hL2 hL2Asm (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS) (pT := pT)
    (pD := pD) (indCtxRaw := indCtxRaw) hAd
  have hLeUnion := sf3bAdCodeWithNb_le_modeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro
  exact ⟨sfMasterTcIndCbClosedEnv_le_sfCanonΓWithNb deps [bvSolveVerifiedBin] ro Ψtc hL2 hL2Asm,
    ⟨fun xs m Q X h => ⟨h4nb.1 xs m Q X h, hLeUnion _ _ _ xs m Q X (h4nb.1 xs m Q X h)⟩,
     fun xs m Q X h => ⟨h4nb.2.1 xs m Q X h, hLeUnion _ _ _ xs m Q X (h4nb.2.1 xs m Q X h)⟩,
     fun xs m Q X h => ⟨h4nb.2.2.1 xs m Q X h, hLeUnion _ _ _ xs m Q X (h4nb.2.2.1 xs m Q X h)⟩,
     fun xs m Q X h => ⟨h4nb.2.2.2 xs m Q X h, hLeUnion _ _ _ xs m Q X (h4nb.2.2.2 xs m Q X h)⟩⟩,
    fun _ {_ _} cfg h0 => sfStrictModeVAccelSound_hooksZero_bot cfg h0⟩

end

/-! ## 6. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 obstruct_sfUnifiedCicMeta_kissatPrefix_ge3
#assert_std3 sfModeVNonIndWiringClean_modeVAccel_at_vacuous_discharge
#assert_std3 obstruct_modeVAccel_unpinnedCb_general
#assert_std3 obstruct_cbBridge_codeSpecAll_collision
#assert_std3 obstruct_sfUnionCodeSpec_codeSpecAll_concrete
#assert_std3 obstruct_cbBridge_mkDecls_extFrame_outErr
#assert_std3 sfKissatNonInd_cb_modeV_constructive_bundle
#assert_std3 sfKissatNonInd_master4_ad_and_bvSolve_of_hL2

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseTop
