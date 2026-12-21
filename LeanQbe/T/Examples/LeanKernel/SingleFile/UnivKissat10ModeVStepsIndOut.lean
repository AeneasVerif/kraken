/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Complete 10/10 Constructive `DeclAddOutcomeCastB7` Prefix Chain (`k = 0..9 → 10`)
(`SingleFile/UnivKissat10ModeVStepsIndOut`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) completion of the 10-step
`DeclAddOutcomeCastB7` chain by discharging `AddInduct` + `DeclAddOutcomeCastB7` for ALL 6
inductive steps (`False`, `Nat`, `String`, `ByteArray`, `Eq`, `NativeBinWp` — with the first 5
`rfl`-identical to real `bs_kissat_decls`!) and unifying all `10/10` steps (`k = 0..9 → 10`) into:

1. **`kissat10_induct_declAddOutcomeCastB7`**: all 6 inductive `DeclAddOutcomeCastB7` transitions.
2. **`kissat10_all10_declAddOutcomeCastB7`**: unified `∀ ret k < 10`, constructive
   `DeclAddOutcomeCastB7` across ALL 10/10 declarations (`kissat10MkDecls ret ret`).
3. **`kissat10_prefixInv_chain_0_to_10`**: concrete 10-step fold of `kissat10ModeVPrefixInv_zero`
   through `kissat10ModeVPrefixInv_step` (`k = 0..9`) to `kissat10ModeVPrefixInv 10` + terminal
   `¬ False` and `kissat_unsat_ok` closure!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsIndOut

open scoped LeanQbe.T.FC LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsGEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsSynInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10ModeVStepsIndOut leaked arch imports: {arch.toList}"

private theorem lkEnv_find?_cons_ne {nm nm0 : LkName} {ci0 : LkConstInfo}
    {cs : List (LkName × LkConstInfo)} {q : Bool} {t : Nat} (hne : nm0 ≠ nm) :
    (LkEnv.mk ((nm0, ci0) :: cs) q t).find? nm = (LkEnv.mk cs q t).find? nm := by
  have hbf : (nm0 == nm) = false := beq_eq_false_iff_ne.mpr hne
  simp only [LkEnv.find?, List.find?_cons, hbf]

private theorem lkEnv_find?_cons_self {nm : LkName} {ci : LkConstInfo}
    {cs : List (LkName × LkConstInfo)} {q : Bool} {t : Nat} :
    (LkEnv.mk ((nm, ci) :: cs) q t).find? nm = some ci := by
  simp only [LkEnv.find?, List.find?_cons, beq_self_eq_true, Option.map_some]

private theorem addDeclCastB7_induct_wf {budSub bud budSub' bud' : VBudget}
    {env env' : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {vd : VInductDecl}
    (h : AddDeclCastB7 budSub bud env oc (.induct vd) budSub' bud' env') : vd.WF env := by
  cases h with | induct hWFB _ => exact hWFB.wf

private theorem kissatPrefix_isType_io (ret k : Nat) (hk : k ≤ 10) {c : VName} {ci : VConstant}
    (hc : (kissatPrefixEnv ret k).constants c = some ci)
    (hok : (kissatPrefixBud ret k).okConst c
      ((VLevel.params ci.uvars).map (VLevel.eval (fun _ => 1)))) :
    (kissatPrefixEnv ret k).IsType ci.uvars [] ci.type := by
  have hSyn := defEqsSynInvB_kissatPrefix ret k hk
  have hCl := kissatPrefixEnv_closed ret k
  have hW : ci.type.WF ci.uvars 0 := hCl.1 c ci hc
  have hLen : (VLevel.params ci.uvars).length = ci.uvars := VLevel.params_length ci.uvars
  have hWFp : ∀ l ∈ VLevel.params ci.uvars, l.WF ci.uvars := VLevel.params_wf ci.uvars
  obtain ⟨u, _, hD⟩ := hSyn.const_ty_equiv hc hLen hLen hWFp hWFp
    (VLevel.listEquiv_refl _) hok
  rw [VExpr.instL_id hW.1] at hD
  exact ⟨u, hD.toIsDefEq⟩

private theorem trConstVal_prefix (ret k : Nat) (hk : k ≤ 10) {nm : LkName} {ci : LkConstInfo}
    {vc : VConstant}
    (hFind : (kissatPrefixLkEnv ret k).find? nm = some ci)
    (hvc : (kissatPrefixEnv ret k).constants (lkNameToVName nm) = some vc)
    (hok : (kissatPrefixBud ret k).okConst (lkNameToVName nm)
      ((VLevel.params vc.uvars).map (VLevel.eval (fun _ => 1)))) :
    TrConstVal (kissatPrefixEnv ret k) (kissatPrefixLkEnv ret k) ci.toConstantVal vc := by
  have hTr := trEnvCastB7_kissatPrefix ret k hk
  obtain ⟨vc', hvc', hnd, huv, htr⟩ := hTr.consts_tr nm ci hFind
  rw [hvc] at hvc'; injection hvc' with hEq; subst hEq
  exact ⟨hnd, huv, htr, kissatPrefix_isType_io ret k hk hvc hok⟩

private theorem iotaRhs_isDefEq {env : Spec.VEnv} {df : VDefEq}
    (hcl : env.Closed) (hdf : env.defeqs df) :
    env.IsDefEq df.uvars [] df.rhs df.rhs df.type := by
  have hW := hcl.2 df hdf
  have hEx := VEnv.IsDefEq.extra (env := env) (U := df.uvars) (Γ := [])
    hdf (VLevel.params_length df.uvars) (VLevel.params_wf df.uvars)
  have h1 : df.rhs.instL (VLevel.params df.uvars) = df.rhs := VExpr.instL_id hW.2.1.1
  have h2 : df.type.instL (VLevel.params df.uvars) = df.type := VExpr.instL_id hW.2.2.1
  have hr := hEx.refl_r
  rwa [h1, h2] at hr

private theorem find_ne_of_fresh {ret k : Nat} (hk : k ≤ 10) {nm0 nm : LkName} {ci : LkConstInfo}
    (hFr : (kissatPrefixEnv ret k).constants (lkNameToVName nm0) = none)
    (hFind : (kissatPrefixLkEnv ret k).find? nm = some ci) : nm0 ≠ nm := fun he => by
  subst he
  obtain ⟨vc, hvc, _⟩ := (trEnvCastB7_kissatPrefix ret k hk).consts_tr nm0 ci hFind
  rw [hFr] at hvc; cases hvc

private def struct1VDecl (tyNm ctorNm : VName) : VInductDecl :=
  { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
  , types :=
      [{ name := tyNm, indices := []
       , ctors :=
           [{ name := ctorNm, fields := [.const vNameNat []], fieldSorts := [.succ .zero]
            , indices := [] }] }] }

private theorem struct1VDecl_mkIotaDefEq (nm cnm : VName) (hne : vNameNat ≠ nm) :
    (struct1VDecl nm cnm).mkIotaDefEq 0 0
      { name := nm, indices := []
      , ctors := [{ name := cnm, fields := [.const vNameNat []]
                  , fieldSorts := [.succ .zero], indices := [] }] }
      { name := cnm, fields := [.const vNameNat []]
      , fieldSorts := [.succ .zero], indices := [] } =
    struct1IotaDfK nm cnm := by
  simp [struct1VDecl, VInductDecl.mkIotaDefEq, VInductDecl.allCtors, VInductDecl.allCtors.go,
    VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
    VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.recUvars,
    VInductDecl.elimLevel, VInductDecl.hasIndOcc, VInductDecl.indNames,
    VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.numParams,
    VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL,
    VExpr.hasConst, VLevel.params, struct1IotaDfK, hne]

private theorem addInduct_struct1 (k : Nat) (hk : k = 2 ∨ k = 4) (s : String)
    (tyNm ctorNm : VName)
    (hTyNm : lkNameToVName (lkStrName1 s) = tyNm)
    (hCtorNm : lkNameToVName (lkStrName2 s "mk") = ctorNm)
    (hRecNm : vNameToLkName tyNm.mkRec = lkStrName2 s "rec")
    (hEnv' : kissatPrefixEnv 0 (k + 1) = (struct1VDecl tyNm ctorNm).addInduct (kissatPrefixEnv 0 k))
    (hLk' : kissatPrefixLkEnv 0 (k + 1) =
      { constants :=
          (lkStrName2 s "rec", .recInfo (lkStruct1RecValK s)) ::
          (lkStrName2 s "mk", .ctorInfo (lkStruct1MkValK s)) ::
          (lkStrName1 s, .inductInfo (lkStruct1IndValK s)) ::
          (kissatPrefixLkEnv 0 k).constants })
    (hWF : (struct1VDecl tyNm ctorNm).WF (kissatPrefixEnv 0 k))
    (hNat : (kissatPrefixEnv 0 k).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hRecTy : (struct1VDecl tyNm ctorNm).recTypeExpr 0
      ((struct1VDecl tyNm ctorNm).types[0]'Nat.zero_lt_one) = struct1RecTyK tyNm ctorNm)
    (hIotaMem : (kissatPrefixEnv 0 (k + 1)).defeqs (struct1IotaDfK tyNm ctorNm))
    (hOkT : (kissatPrefixBud 0 (k + 1)).okConst tyNm [])
    (hOkC : (kissatPrefixBud 0 (k + 1)).okConst ctorNm [])
    (hOkR1 : (kissatPrefixBud 0 (k + 1)).okConst tyNm.mkRec [1]) :
    AddInduct (kissatPrefixLkEnv 0 k) (kissatPrefixEnv 0 k) [] 0
      [{ name := lkStrName1 s, type := .sort (.succ .zero)
       , ctors :=
           [{ name := lkStrName2 s "mk"
            , type := .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
                (.const (lkStrName1 s) []) .default }] }]
      false (kissatPrefixLkEnv 0 (k + 1)) (kissatPrefixEnv 0 (k + 1)) := by
  let vd := struct1VDecl tyNm ctorNm
  have hk10 : k + 1 ≤ 10 := by omega
  have hNS : vNameNat ≠ tyNm := fun he => by
    subst he
    have hFr := hWF.names_fresh vNameNat
      (by simp [struct1VDecl, VInductDecl.allDeclaredNames])
    rw [hNat] at hFr; cases hFr
  have hPres : ∀ nm ci, (kissatPrefixLkEnv 0 k).find? nm = some ci →
      (kissatPrefixLkEnv 0 (k + 1)).find? nm = some ci := fun nm ci hf => by
    have hFrT : (kissatPrefixEnv 0 k).constants (lkNameToVName (lkStrName1 s)) = none := by
      rw [hTyNm]; exact hWF.names_fresh tyNm (by simp [struct1VDecl, VInductDecl.allDeclaredNames])
    have hFrC : (kissatPrefixEnv 0 k).constants (lkNameToVName (lkStrName2 s "mk")) = none := by
      rw [hCtorNm]
      exact hWF.names_fresh ctorNm (by simp [struct1VDecl, VInductDecl.allDeclaredNames])
    have hFrR : (kissatPrefixEnv 0 k).constants (lkNameToVName (lkStrName2 s "rec")) = none := by
      have hre : lkNameToVName (lkStrName2 s "rec") = tyNm.mkRec := by
        rw [← hRecNm, lkNameToVName_vNameToLkName]
      rw [hre]
      exact hWF.names_fresh tyNm.mkRec (by simp [struct1VDecl, VInductDecl.allDeclaredNames])
    rw [hLk']
    rw [lkEnv_find?_cons_ne (find_ne_of_fresh (by omega) hFrR hf),
      lkEnv_find?_cons_ne (find_ne_of_fresh (by omega) hFrC hf),
      lkEnv_find?_cons_ne (find_ne_of_fresh (by omega) hFrT hf)]
    exact hf
  have hNeRM : lkStrName2 s "rec" ≠ lkStrName2 s "mk" := fun h => by
    injection h with _ h2; exact (by decide : "rec" ≠ "mk") (String.toUTF8_toList_inj h2)
  have hNeRI : lkStrName2 s "rec" ≠ lkStrName1 s := fun h => by cases h
  have hNeMI : lkStrName2 s "mk" ≠ lkStrName1 s := fun h => by cases h
  have hFindR : (kissatPrefixLkEnv 0 (k + 1)).find? (lkStrName2 s "rec") =
      some (.recInfo (lkStruct1RecValK s)) := by rw [hLk']; exact lkEnv_find?_cons_self
  have hFindC : (kissatPrefixLkEnv 0 (k + 1)).find? (lkStrName2 s "mk") =
      some (.ctorInfo (lkStruct1MkValK s)) := by
    rw [hLk', lkEnv_find?_cons_ne hNeRM]; exact lkEnv_find?_cons_self
  have hFindI : (kissatPrefixLkEnv 0 (k + 1)).find? (lkStrName1 s) =
      some (.inductInfo (lkStruct1IndValK s)) := by
    rw [hLk', lkEnv_find?_cons_ne hNeRI, lkEnv_find?_cons_ne hNeMI]; exact lkEnv_find?_cons_self
  have hLkAdd := addInduct_const_lookup hWF
  have hvcI : (kissatPrefixEnv 0 (k + 1)).constants tyNm = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [hEnv']
    simpa [struct1VDecl, VInductDecl.indTypeExpr, VExpr.foralls] using hLkAdd.1 0 Nat.zero_lt_one
  have hvcC : (kissatPrefixEnv 0 (k + 1)).constants ctorNm =
      some ⟨0, .forallE (.const vNameNat []) (.const tyNm [])⟩ := by
    rw [hEnv']
    simpa [struct1VDecl, VInductDecl.ctorTypeExpr, VInductDecl.numParams, VExpr.foralls,
      VExpr.apps, VExpr.bvars, VInductDecl.indLvls, VLevel.params] using
      hLkAdd.2.1 0 Nat.zero_lt_one 0 Nat.zero_lt_one
  have hvcR : (kissatPrefixEnv 0 (k + 1)).constants tyNm.mkRec =
      some ⟨1, struct1RecTyK tyNm ctorNm⟩ := by
    rw [hEnv', ← hRecTy]; exact hLkAdd.2.2 0 Nat.zero_lt_one
  have hIsRec : vd.isRec = false := by
    simp [vd, struct1VDecl, VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames,
      VExpr.hasConst, hNS]
  have hIsRefl : vd.isReflexive = false := by
    simp [vd, struct1VDecl, VInductDecl.isReflexive, VInductDecl.hasIndOcc, VInductDecl.indNames]
  refine ⟨rfl, List.nodup_nil, vd, rfl, rfl, rfl, hEnv' ▸ .induct hWF,
    by rw [hLk']; cases hk with | inl h2 => subst h2; rfl | inr h4 => subst h4; rfl,
    by rw [hLk']; cases hk with | inl h2 => subst h2; rfl | inr h4 => subst h4; rfl, hPres, ?_⟩
  intro d lkIt vIt hlk hv
  cases d with
  | succ _ => cases hlk
  | zero =>
    simp only [vd, struct1VDecl, List.getElem?_cons_zero, Option.some.injEq] at hlk hv
    subst hlk; subst hv
    refine ⟨hTyNm, rfl,
      ⟨.sort (.succ .zero), .succ (.succ .zero), .sort rfl,
       .sortDF trivial trivial (VLevel.equiv_refl _)⟩,
      ⟨lkStruct1IndValK s, hFindI, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hIsRec.symm, rfl,
       hIsRefl.symm, trConstVal_prefix 0 (k + 1) hk10 hFindI (hTyNm ▸ hvcI) (hTyNm ▸ hOkT)⟩,
      ?_,
      ⟨lkStruct1RecValK s, by rw [hRecNm]; exact hFindR, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       ?_, by
         change TrConstVal (kissatPrefixEnv 0 (k + 1)) (kissatPrefixLkEnv 0 (k + 1))
           (lkStruct1RecValK s).toConstantVal ⟨1, vd.recTypeExpr 0 (vd.types[0]'Nat.zero_lt_one)⟩
         rw [hRecTy]
         have hRecV : lkNameToVName (lkStrName2 s "rec") = tyNm.mkRec := by
           rw [← hRecNm, lkNameToVName_vNameToLkName]
         exact trConstVal_prefix 0 (k + 1) hk10 hFindR (hRecV ▸ hvcR)
           (by simpa [VLevel.params, VLevel.eval, hRecV] using hOkR1)⟩⟩
    · intro ci lkC vC hlkC hvC
      cases ci with
      | succ _ => cases hlkC
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hlkC hvC; subst hlkC; subst hvC
        have hNatA : (vd.addIndTypes (kissatPrefixEnv 0 k)).constants vNameNat =
            some ⟨0, .sort (.succ .zero)⟩ := by
          simp only [VInductDecl.addIndTypes, vd, struct1VDecl, List.foldl_cons, List.foldl_nil,
            Spec.VEnv.addConstRaw, hNS, ↓reduceIte]; exact hNat
        have hTyA : (vd.addIndTypes (kissatPrefixEnv 0 k)).constants tyNm =
            some ⟨0, .sort (.succ .zero)⟩ := by
          simp [VInductDecl.addIndTypes, vd, struct1VDecl, VInductDecl.indTypeExpr, VExpr.foralls,
            Spec.VEnv.addConstRaw]
        have hCtySort : (vd.addIndTypes (kissatPrefixEnv 0 k)).IsDefEq 0 []
            (.forallE (.const vNameNat []) (.const tyNm []))
            (.forallE (.const vNameNat []) (.const tyNm []))
            (.sort (.imax (.succ .zero) (.succ .zero))) :=
          .forallEDF (.constDF hNatA rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil)
            (.constDF hTyA rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil)
        refine ⟨hCtorNm,
          ⟨.forallE (.const vNameNat []) (.const tyNm []), .imax (.succ .zero) (.succ .zero),
           .forallE (.const rfl) (hTyNm ▸ .const rfl), hCtySort⟩,
          ⟨lkStruct1MkValK s, hFindC, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           trConstVal_prefix 0 (k + 1) hk10 hFindC (hCtorNm ▸ hvcC) (hCtorNm ▸ hOkC)⟩⟩
    · intro ci lkRule lkC vC hrl hlkC hvC
      cases ci with
      | succ _ => cases hrl
      | zero =>
        simp only [lkStruct1RecValK, List.getElem?_cons_zero, Option.some.injEq] at hrl hlkC hvC
        subst hrl; subst hlkC; subst hvC
        have hRhsEq : (vd.mkRecRule 0
            { name := ctorNm, fields := [.const vNameNat []]
            , fieldSorts := [.succ .zero], indices := [] }).rhs =
            (struct1IotaDfK tyNm ctorNm).rhs := by
          rw [← struct1VDecl_mkIotaDefEq tyNm ctorNm hNS]; rfl
        refine ⟨rfl, rfl, (struct1IotaDfK tyNm ctorNm).rhs, (struct1IotaDfK tyNm ctorNm).type,
          ?_, ?_⟩
        · dsimp only [struct1IotaDfK, lkStruct1RecValK]
          exact .lam (.forallE (hTyNm ▸ .const rfl)
              (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx])))
            (.lam (.forallE (.const rfl) (.app (.bvar rfl)
                (.app (hCtorNm ▸ .const rfl) (.bvar rfl))))
              (.lam (.const rfl) (.app (.bvar rfl) (.bvar rfl))))
        · rw [show vd.minorIdxOf 0 0 = 0 from rfl, hRhsEq]
          exact iotaRhs_isDefEq (kissatPrefixEnv_closed 0 (k + 1)) hIotaMem

private theorem kissat10_induct_step0124 :
    DeclAddOutcomeCastB7 VBudget.empty VBudget.empty {} Spec.VEnv.empty (kissatPrefixOc 0)
      ((kissat10MkDecls 0 20)[0]'(by decide))
      budKissat1 budKissat1 lkenvKissat1 envKissat1 (kissatPrefixOc 1) ∧
    DeclAddOutcomeCastB7 budKissat1 budKissat1 lkenvKissat1 envKissat1 (kissatPrefixOc 1)
      ((kissat10MkDecls 0 20)[1]'(by decide))
      budKissat2 budKissat2 lkenvKissat2 envKissat2 (kissatPrefixOc 2) ∧
    DeclAddOutcomeCastB7 budKissat2 budKissat2 lkenvKissat2 envKissat2 (kissatPrefixOc 2)
      ((kissat10MkDecls 0 20)[2]'(by decide))
      budKissat3 budKissat3 lkenvKissat3 envKissat3 (kissatPrefixOc 3) ∧
    DeclAddOutcomeCastB7 budKissat4 budKissat4 lkenvKissat4 envKissat4 (kissatPrefixOc 4)
      ((kissat10MkDecls 0 20)[4]'(by decide))
      budKissat5 budKissat5 lkenvKissat5 envKissat5 (kissatPrefixOc 5) := by
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 0
  obtain ⟨hA0, hA1, hA2, _, hA4, _, _, _, _, _⟩ := kissat10_step_addDeclCastB7 0
  have hWF0 : vFalseDecl.WF Spec.VEnv.empty := addDeclCastB7_induct_wf hA0
  have hWF1 : vNatDecl.WF envKissat1 := addDeclCastB7_induct_wf hA1
  have hWF2 : vStringDeclKw.WF envKissat2 := addDeclCastB7_induct_wf hA2
  have hWF4 : vByteArrayDeclKw.WF envKissat4 := addDeclCastB7_induct_wf hA4
  -- Step 0: False
  have hInd0 : AddInduct {} Spec.VEnv.empty [] 0
      [{ name := lkStrName1 "False", type := .sort .zero, ctors := [] }] false
      lkenvKissat1 envKissat1 := by
    have hFindR : lkenvKissat1.find? (lkStrName2 "False" "rec") = some (.recInfo lkFalseRecValK) :=
      lkEnv_find?_cons_self
    have hFindI : lkenvKissat1.find? (lkStrName1 "False") = some (.inductInfo lkFalseIndValK) := by
      rw [lkenvKissat1, lkEnv_find?_cons_ne (fun h => by cases h)]; exact lkEnv_find?_cons_self
    obtain ⟨hcF, hcFR⟩ := kissatPrefix_ge1_lookups (ret := 0) (k := 1) (Nat.le_refl 1) (by decide)
    refine ⟨rfl, List.nodup_nil, vFalseDecl, rfl, rfl, rfl, .induct hWF0, rfl, rfl,
      (fun _ _ h => by cases h), ?_⟩
    intro d lkIt vIt hlk hv
    cases d with | succ _ => cases hlk | zero =>
    simp only [vFalseDecl, List.getElem?_cons_zero, Option.some.injEq] at hlk hv
    subst hlk; subst hv
    refine ⟨rfl, rfl, ⟨.sort .zero, .succ .zero, .sort rfl,
      .sortDF trivial trivial (VLevel.equiv_refl _)⟩,
      ⟨lkFalseIndValK, hFindI, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       trConstVal_prefix 0 1 (by decide) hFindI hcF (kissatPrefix_okC (by decide) hcF hB.hokF)⟩,
      (fun _ _ _ h _ => by cases h),
      ⟨lkFalseRecValK, hFindR, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       (fun _ _ _ _ h _ _ => by cases h),
       (by
         change TrConstVal envKissat1 lkenvKissat1 lkFalseRecValK.toConstantVal ⟨1, falseRecTyK⟩
         have hOkFR1 : budKissat1.okConst vNameFalse.mkRec [1] := by
           simp [budKissat1, addInductBudget, VInductDecl.indNames, vFalseDecl, InBound7,
             elimUnivOfRec]
         exact trConstVal_prefix 0 1 (by decide) hFindR hcFR hOkFR1)⟩⟩
  have hoc0 : kissatPrefixOc 1 = ocExtend (kissatPrefixOc 0) (.induct vFalseDecl) := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨Or.inl, fun h => h.elim id (fun ⟨_, _, hts, hcs, _⟩ => by
      simp [vFalseDecl] at hts; subst hts; simp at hcs)⟩
  -- Step 1: Nat
  have hInd1 : AddInduct lkenvKissat1 envKissat1 [] 0
      [{ name := lkStrName1 "Nat", type := .sort (.succ .zero)
       , ctors :=
           [{ name := lkStrName2 "Nat" "zero", type := .const (lkStrName1 "Nat") [] },
            { name := lkStrName2 "Nat" "succ"
            , type := .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
                (.const (lkStrName1 "Nat") []) .default }] }]
      false lkenvKissat2 envKissat2 := by
    obtain ⟨hN, hZ, hS, hNR, hdNZ, hdNS⟩ :=
      kissatPrefix_ge2_lookups (ret := 0) (k := 2) (Nat.le_refl 2) (by decide)
    have hPres : ∀ nm ci, lkenvKissat1.find? nm = some ci → lkenvKissat2.find? nm = some ci := by
      intro nm ci hf
      rw [lkenvKissat2,
        lkEnv_find?_cons_ne (find_ne_of_fresh (ret := 0) (k := 1) (nm0 := lkStrName2 "Nat" "rec")
          (by decide)
          (hWF1.names_fresh vNameNat.mkRec (by simp [vNatDecl, VInductDecl.allDeclaredNames])) hf),
        lkEnv_find?_cons_ne (find_ne_of_fresh (ret := 0) (k := 1) (nm0 := lkStrName2 "Nat" "succ")
          (by decide)
          (hWF1.names_fresh vNameNatSucc (by simp [vNatDecl, VInductDecl.allDeclaredNames])) hf),
        lkEnv_find?_cons_ne (find_ne_of_fresh (ret := 0) (k := 1) (nm0 := lkStrName2 "Nat" "zero")
          (by decide)
          (hWF1.names_fresh vNameNatZero (by simp [vNatDecl, VInductDecl.allDeclaredNames])) hf),
        lkEnv_find?_cons_ne (find_ne_of_fresh (ret := 0) (k := 1) (nm0 := lkStrName1 "Nat")
          (by decide)
          (hWF1.names_fresh vNameNat (by simp [vNatDecl, VInductDecl.allDeclaredNames])) hf)]
      exact hf
    have hFindR : lkenvKissat2.find? (lkStrName2 "Nat" "rec") = some (.recInfo lkNatRecValW) :=
      lkEnv_find?_cons_self
    have hFindS : lkenvKissat2.find? (lkStrName2 "Nat" "succ") =
        some (.ctorInfo lkNatSuccValW) := by
      rw [lkenvKissat2, lkEnv_find?_cons_ne (fun h => by
        injection h with _ h2; exact (by decide : "rec" ≠ "succ") (String.toUTF8_toList_inj h2))]
      exact lkEnv_find?_cons_self
    have hFindZ : lkenvKissat2.find? (lkStrName2 "Nat" "zero") =
        some (.ctorInfo lkNatZeroValW) := by
      rw [lkenvKissat2,
        lkEnv_find?_cons_ne (fun h => by
          injection h with _ h2; exact (by decide : "rec" ≠ "zero") (String.toUTF8_toList_inj h2)),
        lkEnv_find?_cons_ne (fun h => by
          injection h with _ h2; exact (by decide : "succ" ≠ "zero") (String.toUTF8_toList_inj h2))]
      exact lkEnv_find?_cons_self
    have hFindI : lkenvKissat2.find? (lkStrName1 "Nat") = some (.inductInfo lkNatIndValW) := by
      rw [lkenvKissat2, lkEnv_find?_cons_ne (fun h => by cases h),
        lkEnv_find?_cons_ne (fun h => by cases h), lkEnv_find?_cons_ne (fun h => by cases h)]
      exact lkEnv_find?_cons_self
    have hNatA : (vNatDecl.addIndTypes envKissat1).constants vNameNat =
        some ⟨0, .sort (.succ .zero)⟩ := by
      simp [VInductDecl.addIndTypes, VInductDecl.indTypeExpr, VExpr.foralls,
        vNatDecl, Spec.VEnv.addConstRaw]
    have hOkNR1 : budKissat2.okConst vNameNat.mkRec [1] := by
      simp [budKissat2, addInductBudget, VInductDecl.indNames, vNatDecl, InBound7, elimUnivOfRec]
    refine ⟨rfl, List.nodup_nil, vNatDecl, rfl, rfl, rfl, .induct hWF1, rfl, rfl, hPres, ?_⟩
    intro d lkIt vIt hlk hv
    cases d with | succ _ => cases hlk | zero =>
    simp only [vNatDecl, List.getElem?_cons_zero, Option.some.injEq] at hlk hv; subst hlk; subst hv
    refine ⟨rfl, rfl, ⟨.sort (.succ .zero), .succ (.succ .zero), .sort rfl,
      .sortDF trivial trivial (VLevel.equiv_refl _)⟩,
      ⟨lkNatIndValW, hFindI, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       by simp [lkNatIndValW, vNatDecl, VInductDecl.isRec, VInductDecl.hasIndOcc,
         VInductDecl.indNames, VExpr.hasConst], rfl, rfl,
       trConstVal_prefix 0 2 (by decide) hFindI hN (kissatPrefix_okC (by decide) hN hB.hokN)⟩,
      ?_,
      ⟨lkNatRecValW, hFindR, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
       by change TrConstVal envKissat2 lkenvKissat2 lkNatRecValW.toConstantVal
            ⟨1, vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))⟩
          rw [vNatDecl_recTypeExpr_eq]
          exact trConstVal_prefix 0 2 (by decide) hFindR hNR hOkNR1⟩⟩
    · intro ci lkC vC hlkC hvC
      cases ci with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hlkC hvC; subst hlkC; subst hvC
        refine ⟨rfl, ⟨.const vNameNat [], .succ .zero, .const rfl,
          .constDF hNatA rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil⟩,
          ⟨lkNatZeroValW, hFindZ, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           trConstVal_prefix 0 2 (by decide) hFindZ hZ (kissatPrefix_okC (by decide) hZ hB.hokZ)⟩⟩
      | succ ci' =>
        cases ci' with
        | succ _ => cases hlkC
        | zero =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hlkC
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hvC
          subst hlkC; subst hvC
          refine ⟨rfl, ⟨.forallE (.const vNameNat []) (.const vNameNat []),
            .imax (.succ .zero) (.succ .zero), .forallE (.const rfl) (.const rfl),
            .forallEDF (.constDF hNatA rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil)
              (.constDF hNatA rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil)⟩,
            ⟨lkNatSuccValW, hFindS, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             trConstVal_prefix 0 2 (by decide) hFindS hS
               (kissatPrefix_okC (by decide) hS hB.hokS)⟩⟩
    · intro ci lkRule lkC vC hrl hlkC hvC
      cases ci with
      | zero =>
        simp only [lkNatRecValW, List.getElem?_cons_zero, Option.some.injEq] at hrl hlkC hvC
        subst hrl; subst hlkC; subst hvC
        have hEqZ : (vNatDecl.mkRecRule 0
            { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] }).rhs =
            natIotaZeroDfK.rhs := by
          have h0 : vNatDecl.mkIotaDefEq 0 0
              { name := vNameNat, indices := []
              , ctors :=
                  [{ name := vNameNatZero, fields := [], fieldSorts := [], indices := [] },
                   { name := vNameNatSucc, fields := [.const vNameNat []]
                   , fieldSorts := [.succ .zero], indices := [] }] }
              { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] } =
              natIotaZeroDfK := by
            simp [vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.allCtors, VInductDecl.allCtors.go,
              VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele,
              VInductDecl.minorBase, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
              VInductDecl.recUvars, VInductDecl.elimLevel, VInductDecl.hasIndOcc,
              VInductDecl.indNames, VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
              VInductDecl.indLvls, VInductDecl.numParams, VInductDecl.ihBase,
              VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.parseRecField,
              VInductDecl.parseRecFieldAux,
              VInductDecl.parseValidIndApp, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
              VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL,
              VExpr.hasConst, VLevel.params, natIotaZeroDfK]
          rw [← h0]; rfl
        refine ⟨rfl, rfl, natIotaZeroDfK.rhs, natIotaZeroDfK.type, ?_, ?_⟩
        · dsimp only [natIotaZeroDfK, lkNatRecValW]
          exact .lam (.forallE (.const rfl) (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx])))
            (.lam (.app (.bvar rfl) (.const rfl))
              (.lam (.forallE (.const rfl) (.forallE (.app (.bvar rfl) (.bvar rfl))
                  (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl))))) (.bvar rfl)))
        · rw [show vNatDecl.minorIdxOf 0 0 = 0 from rfl, hEqZ]
          exact iotaRhs_isDefEq (kissatPrefixEnv_closed 0 2) hdNZ
      | succ ci' =>
        cases ci' with
        | succ _ => cases hrl
        | zero =>
          simp only [lkNatRecValW, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hrl hlkC hvC
          subst hrl; subst hlkC; subst hvC
          have hEqS : (vNatDecl.mkRecRule 1
              { name := vNameNatSucc, fields := [.const vNameNat []]
              , fieldSorts := [.succ .zero], indices := [] }).rhs = natIotaSuccDfK.rhs := by
            have h1 : vNatDecl.mkIotaDefEq 0 1
                { name := vNameNat, indices := []
                , ctors :=
                    [{ name := vNameNatZero, fields := [], fieldSorts := [], indices := [] },
                     { name := vNameNatSucc, fields := [.const vNameNat []]
                     , fieldSorts := [.succ .zero], indices := [] }] }
                { name := vNameNatSucc, fields := [.const vNameNat []]
                , fieldSorts := [.succ .zero], indices := [] } =
                natIotaSuccDfK := by
              simp [vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.mkRecCall, VInductDecl.allCtors,
                VInductDecl.allCtors.go, VInductDecl.motiveTele, VInductDecl.motiveBase,
                VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.recFieldsOf,
                VInductDecl.recFieldsOf.go, VInductDecl.recUvars, VInductDecl.elimLevel,
                VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.shiftRec,
                VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
                VInductDecl.ihBase,
                VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.parseRecField,
                VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VExpr.getAppFn,
                VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.foralls, VExpr.lams, VExpr.apps,
                VExpr.bvars, VExpr.liftN, VExpr.instL, VExpr.hasConst, VLevel.params,
                natIotaSuccDfK]
            rw [← h1]; rfl
          refine ⟨rfl, rfl, natIotaSuccDfK.rhs, natIotaSuccDfK.type, ?_, ?_⟩
          · dsimp only [natIotaSuccDfK, lkNatRecValW]
            exact .lam (.forallE (.const rfl) (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx])))
              (.lam (.app (.bvar rfl) (.const rfl))
                (.lam (.forallE (.const rfl) (.forallE (.app (.bvar rfl) (.bvar rfl))
                    (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl)))))
                  (.lam (.const rfl) (.app (.app (.bvar rfl) (.bvar rfl))
                    (.app (.app (.app (.app
                      (.const (by simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx]))
                      (.bvar rfl)) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))))))
          · rw [show vNatDecl.minorIdxOf 0 1 = 1 from rfl, hEqS]
            exact iotaRhs_isDefEq (kissatPrefixEnv_closed 0 2) hdNS
  have hoc1 : kissatPrefixOc 2 = ocExtend (kissatPrefixOc 1) (.induct vNatDecl) := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨Or.inl, fun h => h.elim id (fun ⟨_, _, hts, hcs, _⟩ => by
      simp [vNatDecl] at hts; subst hts; simp at hcs)⟩
  -- Step 2: String
  have hStrE3 := kissatPrefix_ge3_structStr (ret := 0) (k := 3) (Nat.le_refl 3) (by decide)
  have hInd2 : AddInduct lkenvKissat2 envKissat2 [] 0
      [{ name := lkStrName1 "String", type := .sort (.succ .zero)
       , ctors :=
           [{ name := lkStrName2 "String" "mk"
            , type := .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
                (.const (lkStrName1 "String") []) .default }] }]
      false lkenvKissat3 envKissat3 :=
    addInduct_struct1 2 (Or.inl rfl) "String" vNameString vNameStringMk rfl rfl
      rfl rfl rfl hWF2 (kissatPrefix_ge2_lookups (ret := 0) (k := 2) (Nat.le_refl 2) (by decide)).1
      vStringDeclKw_recTypeExpr_eq
      hStrE3.hdIota hStrE3.hokT hStrE3.hokC hStrE3.hokR1
  have hoc2 : kissatPrefixOc 3 = ocExtend (kissatPrefixOc 2) (.induct vStringDeclKw) := by
    funext I np ni nf nrecs curIdx; exact propext ⟨Or.inr, fun h => h.elim False.elim id⟩
  -- Step 4: ByteArray
  have hBAE5 := kissatPrefix_ge5_structBA (ret := 0) (k := 5) (Nat.le_refl 5) (by decide)
  have hInd4 : AddInduct lkenvKissat4 envKissat4 [] 0
      [{ name := lkStrName1 "ByteArray", type := .sort (.succ .zero)
       , ctors :=
           [{ name := lkStrName2 "ByteArray" "mk"
            , type := .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
                (.const (lkStrName1 "ByteArray") []) .default }] }]
      false lkenvKissat5 envKissat5 :=
    addInduct_struct1 4 (Or.inr rfl) "ByteArray" vNameByteArray vNameByteArrayMk
      rfl rfl rfl rfl rfl hWF4
      (kissatPrefix_ge2_lookups (ret := 0) (k := 4) (by decide) (by decide)).1
      vByteArrayDeclKw_recTypeExpr_eq
      hBAE5.hdIota hBAE5.hokT hBAE5.hokC hBAE5.hokR1
  have hoc4 : kissatPrefixOc 5 = ocExtend (kissatPrefixOc 4) (.induct vByteArrayDeclKw) := rfl
  exact ⟨⟨wfStd3CastB7_kissatPrefix 0 1, trEnvCastB7_kissatPrefix 0 1 (by decide),
      envFreshAligned_kissatPrefix 0 1 (by decide), kissatPrefixEnv_le_step 0 0 (by decide),
      vFalseDecl, hoc0, hInd0, hA0⟩,
    ⟨wfStd3CastB7_kissatPrefix 0 2, trEnvCastB7_kissatPrefix 0 2 (by decide),
      envFreshAligned_kissatPrefix 0 2 (by decide), kissatPrefixEnv_le_step 0 1 (by decide),
      vNatDecl, hoc1, hInd1, hA1⟩,
    ⟨wfStd3CastB7_kissatPrefix 0 3, trEnvCastB7_kissatPrefix 0 3 (by decide),
      envFreshAligned_kissatPrefix 0 3 (by decide), kissatPrefixEnv_le_step 0 2 (by decide),
      vStringDeclKw, hoc2, hInd2, hA2⟩,
    ⟨wfStd3CastB7_kissatPrefix 0 5, trEnvCastB7_kissatPrefix 0 5 (by decide),
      envFreshAligned_kissatPrefix 0 5 (by decide), kissatPrefixEnv_le_step 0 4 (by decide),
      vByteArrayDeclKw, hoc4, hInd4, hA4⟩⟩

private theorem kissat10_induct_step5 :
    DeclAddOutcomeCastB7 budKissat5 budKissat5 lkenvKissat5 envKissat5 (kissatPrefixOc 5)
      ((kissat10MkDecls 0 20)[5]'(by decide))
      budKissat6 budKissat6 lkenvKissat6 envKissat6 (kissatPrefixOc 6) := by
  obtain ⟨_, _, _, _, _, hA5, _, _, _, _⟩ := kissat10_step_addDeclCastB7 0
  have hWF5 : vEqDecl.WF envKissat5 := addDeclCastB7_induct_wf hA5
  -- Step 5: Eq
  have hInd5 : AddInduct lkenvKissat5 envKissat5 [lkStrName1 "u"] 2
      [{ name := lkStrName1 "Eq"
       , type := .forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
           (.forallE (lkStrName1 "a") (.bvar 0)
             (.forallE (lkStrName1 "b") (.bvar 1) (.sort .zero) .default) .default) .default
       , ctors :=
           [{ name := lkStrName2 "Eq" "refl"
            , type := .forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
                (.forallE (lkStrName1 "a") (.bvar 0)
                  (.app (.app (.app (.const (lkStrName1 "Eq") [.param (lkStrName1 "u")]) (.bvar 1))
                    (.bvar 0)) (.bvar 0)) .default) .default }] }]
      false lkenvKissat6 envKissat6 := by
    have hEqE := kissatPrefix_ge6_eq (ret := 0) (k := 6) (Nat.le_refl 6) (by decide)
    have hPres : ∀ nm ci, lkenvKissat5.find? nm = some ci → lkenvKissat6.find? nm = some ci := by
      intro nm ci hf
      rw [lkenvKissat6,
        lkEnv_find?_cons_ne (find_ne_of_fresh (ret := 0) (k := 5) (nm0 := lkStrName2 "Eq" "rec")
          (by decide)
          (hWF5.names_fresh vNameEq.mkRec (by simp [vEqDecl, VInductDecl.allDeclaredNames])) hf),
        lkEnv_find?_cons_ne (find_ne_of_fresh (ret := 0) (k := 5) (nm0 := lkStrName2 "Eq" "refl")
          (by decide)
          (hWF5.names_fresh vNameEqRefl (by simp [vEqDecl, VInductDecl.allDeclaredNames])) hf),
        lkEnv_find?_cons_ne (find_ne_of_fresh (ret := 0) (k := 5) (nm0 := lkStrName1 "Eq")
          (by decide)
          (hWF5.names_fresh vNameEq (by simp [vEqDecl, VInductDecl.allDeclaredNames])) hf)]
      exact hf
    have hFindR : lkenvKissat6.find? (lkStrName2 "Eq" "rec") = some (.recInfo lkEqRecValW) :=
      lkEnv_find?_cons_self
    have hFindC : lkenvKissat6.find? (lkStrName2 "Eq" "refl") = some (.ctorInfo lkEqReflValW) := by
      rw [lkenvKissat6, lkEnv_find?_cons_ne (fun h => by
        injection h with _ h2; exact (by decide : "rec" ≠ "refl") (String.toUTF8_toList_inj h2))]
      exact lkEnv_find?_cons_self
    have hFindI : lkenvKissat6.find? (lkStrName1 "Eq") = some (.inductInfo lkEqIndValW) := by
      rw [lkenvKissat6, lkEnv_find?_cons_ne (fun h => by cases h),
        lkEnv_find?_cons_ne (fun h => by cases h)]
      exact lkEnv_find?_cons_self
    have h6 := budKissat6_ok_lookups
    have hOkER11 : budKissat6.okConst vNameEq.mkRec [1, 1] := by
      simp [budKissat6, addInductBudget, VInductDecl.indNames, vEqDecl, okLe5, InBound7,
        usIndOfRec, elimUnivOfRec]
    refine ⟨rfl, by decide, vEqDecl, rfl, rfl, rfl, .induct hWF5, rfl, rfl, hPres, ?_⟩
    intro d lkIt vIt hlk hv
    cases d with | succ _ => cases hlk | zero =>
    simp only [vEqDecl, List.getElem?_cons_zero, Option.some.injEq] at hlk hv; subst hlk; subst hv
    have hIndTy5 : envKissat5.IsDefEq 1 [] eqIndTyK eqIndTyK
        (.sort (.imax (.succ (.param 0)) (.imax (.param 0) (.imax (.param 0) (.succ .zero))))) :=
      .forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _))
        (.forallEDF (.bvar .zero)
          (.forallEDF (.bvar (.succ .zero))
            (.sortDF trivial trivial (VLevel.equiv_refl _))))
    refine ⟨rfl, rfl, ⟨eqIndTyK, _, .forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx]))
        (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl))),
        by change envKissat5.IsDefEq 1 [] eqIndTyK
             (vEqDecl.indTypeExpr (vEqDecl.types[0]'(by decide))) _
           rw [vEqDecl_indTypeExpr_eq]; exact hIndTy5⟩,
      ⟨lkEqIndValW, hFindI, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       by change TrConstVal envKissat6 lkenvKissat6 lkEqIndValW.toConstantVal
            ⟨1, vEqDecl.indTypeExpr (vEqDecl.types[0]'(by decide))⟩
          rw [vEqDecl_indTypeExpr_eq]
          exact trConstVal_prefix 0 6 (by decide) hFindI hEqE.hcEq
            (by change budKissat6.okConst vNameEq [1]
                exact h6.2.2.2.2.2.2.2.2.2.1)⟩,
      ?_,
      ⟨lkEqRecValW, hFindR, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
       by change TrConstVal envKissat6 lkenvKissat6 lkEqRecValW.toConstantVal
            ⟨2, vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide))⟩
          rw [vEqDecl_recTypeExpr_eq]
          exact trConstVal_prefix 0 6 (by decide) hFindR hEqE.hcRec
            (by change budKissat6.okConst vNameEq.mkRec [1, 1]
                exact hOkER11)⟩⟩
    · intro ci lkC vC hlkC hvC
      cases ci with | succ _ => cases hlkC | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hlkC hvC; subst hlkC; subst hvC
      have hEqA : (vEqDecl.addIndTypes envKissat5).constants vNameEq = some ⟨1, eqIndTyK⟩ := by
        have hTy : vEqDecl.indTypeExpr (vEqDecl.types[0]'(by decide)) = eqIndTyK :=
          vEqDecl_indTypeExpr_eq
        simp only [VInductDecl.addIndTypes, List.foldl, Spec.VEnv.addConstRaw,
          vEqDecl, ↓reduceIte]
        exact congrArg (fun t => some (⟨1, t⟩ : VConstant)) hTy
      have hCtySort : (vEqDecl.addIndTypes envKissat5).IsDefEq 1 [] eqReflTyK eqReflTyK
          (.sort (.imax (.succ (.param 0)) (.imax (.param 0) .zero))) := by
        have hEqC : (vEqDecl.addIndTypes envKissat5).IsDefEq 1 [.bvar 0, .sort (.param 0)]
            (.const vNameEq [.param 0]) (.const vNameEq [.param 0]) eqIndTyK := by
          have h0 := VEnv.IsDefEq.constDF (env := vEqDecl.addIndTypes envKissat5) (U := 1)
            (Γ := [.bvar 0, .sort (.param 0)]) (ls1 := [.param 0]) (ls2 := [.param 0]) hEqA rfl rfl
            (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
            (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
            (.cons (VLevel.equiv_refl _) .nil)
          simpa [eqIndTyK, VExpr.instL, VLevel.inst] using h0
        have hA1 : (vEqDecl.addIndTypes envKissat5).IsDefEq 1 [.bvar 0, .sort (.param 0)]
            (.bvar 1) (.bvar 1) (.sort (.param 0)) := by
          simpa [VExpr.liftN] using
            (VEnv.IsDefEq.bvar (env := vEqDecl.addIndTypes envKissat5) (U := 1)
              (.succ (.zero (Γ := []) (A := .sort (.param 0)))))
        have ha0 : (vEqDecl.addIndTypes envKissat5).IsDefEq 1 [.bvar 0, .sort (.param 0)]
            (.bvar 0) (.bvar 0) (.bvar 1) := by
          simpa [VExpr.liftN] using
            (VEnv.IsDefEq.bvar (env := vEqDecl.addIndTypes envKissat5) (U := 1)
              (.zero (Γ := [.sort (.param 0)]) (A := .bvar 0)))
        have h1 := VEnv.IsDefEq.appDF hEqC hA1
        simp only [VExpr.inst, Nat.lt_irrefl, Nat.zero_add, VExpr.liftN_zero, ↓reduceIte] at h1
        have h2 := VEnv.IsDefEq.appDF h1 ha0
        simp only [VExpr.inst, VExpr.inst_liftN] at h2
        have h3 := VEnv.IsDefEq.appDF h2 ha0
        simp only [VExpr.inst] at h3
        exact .forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _))
          (.forallEDF (.bvar .zero) h3)
      refine ⟨rfl, ⟨eqReflTyK, _,
          .forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx]))
            (.forallE (.bvar rfl) (.app (.app (.app
              (.const (by simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx])) (.bvar rfl))
              (.bvar rfl)) (.bvar rfl))),
          by change (vEqDecl.addIndTypes envKissat5).IsDefEq 1 [] eqReflTyK
               (vEqDecl.ctorTypeExpr (vEqDecl.types[0]'(by decide))
                 ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))) _
             rw [vEqDecl_ctorTypeExpr_eq]; exact hCtySort⟩,
        ⟨lkEqReflValW, hFindC, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         by change TrConstVal envKissat6 lkenvKissat6 lkEqReflValW.toConstantVal
              ⟨1, vEqDecl.ctorTypeExpr (vEqDecl.types[0]'(by decide))
                ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))⟩
            rw [vEqDecl_ctorTypeExpr_eq]
            exact trConstVal_prefix 0 6 (by decide) hFindC hEqE.hcRefl
              (by change budKissat6.okConst vNameEqRefl [1]
                  exact h6.2.2.2.2.2.2.2.2.2.2.1)⟩⟩
    · intro ci lkRule lkC vC hrl hlkC hvC
      cases ci with | succ _ => cases hrl | zero =>
      simp only [lkEqRecValW, List.getElem?_cons_zero, Option.some.injEq] at hrl hlkC hvC
      subst hrl; subst hlkC; subst hvC
      have hNeU : lkStrName1 "u1" ≠ lkStrName1 "u" := fun h => by
        dsimp [lkStrName1] at h; injection h with _ h2
        exact (by decide : "u1" ≠ "u") (String.toUTF8_toList_inj h2)
      have hLv0 : lkLevelToVLevel [lkStrName1 "u1", lkStrName1 "u"] (.param (lkStrName1 "u1")) =
          some (.param 0) := by simp [lkLevelToVLevel, lkLookupParamIdx]
      have hLv1 : lkLevelToVLevel [lkStrName1 "u1", lkStrName1 "u"] (.param (lkStrName1 "u")) =
          some (.param 1) := by
        simp [lkLevelToVLevel, lkLookupParamIdx, beq_eq_false_iff_ne.mpr hNeU]
      have hLvs1 : lkLevelsToVLevels [lkStrName1 "u1", lkStrName1 "u"]
          [.param (lkStrName1 "u")] = some [.param 1] := by
        simp [lkLevelsToVLevels, hLv1]
      refine ⟨rfl, rfl, eqIotaDfK.rhs, eqIotaDfK.type, ?_, ?_⟩
      · dsimp only [eqIotaDfK, lkEqRecValW, VExpr.apps, List.foldl]
        exact .lam (.sort hLv1) (.lam (.bvar rfl)
          (.lam (.forallE (.bvar rfl) (.forallE (.app (.app (.app
              (.const hLvs1) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
            (.sort hLv0)))
            (.lam (.app (.app (.bvar rfl) (.bvar rfl))
              (.app (.app (.const hLvs1) (.bvar rfl)) (.bvar rfl)))
              (.bvar rfl))))
      · exact iotaRhs_isDefEq (kissatPrefixEnv_closed 0 6) hEqE.hdIota
  have hoc5 : kissatPrefixOc 6 = ocExtend (kissatPrefixOc 5) (.induct vEqDecl) := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨Or.inl, fun h => h.elim id (fun ⟨_, _, hts, hcs, _, _, _, _, _, hlt, _⟩ => by
      simp [vEqDecl] at hts; subst hts; simp at hcs; subst hcs; simp at hlt)⟩
  exact ⟨wfStd3CastB7_kissatPrefix 0 6, trEnvCastB7_kissatPrefix 0 6 (by decide),
    envFreshAligned_kissatPrefix 0 6 (by decide), kissatPrefixEnv_le_step 0 5 (by decide),
    vEqDecl, hoc5, hInd5, hA5⟩

private theorem kissat10_induct_step6 :
    DeclAddOutcomeCastB7 budKissat6 budKissat6 lkenvKissat6 envKissat6 (kissatPrefixOc 6)
      ((kissat10MkDecls 0 20)[6]'(by decide))
      budKissat7 budKissat7 lkenvKissat7Mk envKissat7 (kissatPrefixOc 7) := by
  obtain ⟨_, _, _, _, _, _, hA6, _, _, _⟩ := kissat10_step_addDeclCastB7 0
  have hWF6 : (vWpDeclParam kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap).WF
      envKissat6 := addDeclCastB7_induct_wf hA6
  -- Step 6: NativeBinWp
  let wpDecl := vWpDeclParam kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
  have hInd6 : AddInduct lkenvKissat6 envKissat6 [] 0
      [{ name := lkStrName1 "NativeBinWp", type := lkWpIndValK.toConstantVal.type
       , ctors :=
           [{ name := lkStrName2 "NativeBinWp" "mk_bv_unsat"
            , type := (lkWpCtorValK kissatSymNat kissatUnsatProgNat
                kissatFuelNat kissatWorkCap).toConstantVal.type }] }]
      false lkenvKissat7Mk envKissat7 := by
    have hWpE := kissatPrefix_ge7_wp (ret := 0) (k := 7) (Nat.le_refl 7) (by decide)
    have hPres : ∀ nm ci, lkenvKissat6.find? nm = some ci →
        lkenvKissat7Mk.find? nm = some ci := by
      intro nm ci hf
      rw [lkenvKissat7Mk,
        lkEnv_find?_cons_ne (find_ne_of_fresh (ret := 0) (k := 6)
          (nm0 := lkStrName2 "NativeBinWp" "rec") (by decide)
          (hWF6.names_fresh vNameNativeBinWp.mkRec
            (by simp [vWpDeclParam, VInductDecl.allDeclaredNames])) hf),
        lkEnv_find?_cons_ne (find_ne_of_fresh (ret := 0) (k := 6)
          (nm0 := lkStrName2 "NativeBinWp" "mk_bv_unsat") (by decide)
          (hWF6.names_fresh vNameNativeBinWpCtor
            (by simp [vWpDeclParam, VInductDecl.allDeclaredNames])) hf),
        lkEnv_find?_cons_ne (find_ne_of_fresh (ret := 0) (k := 6)
          (nm0 := lkStrName1 "NativeBinWp") (by decide)
          (hWF6.names_fresh vNameNativeBinWp
            (by simp [vWpDeclParam, VInductDecl.allDeclaredNames])) hf)]
      exact hf
    have hFindR : lkenvKissat7Mk.find? (lkStrName2 "NativeBinWp" "rec") =
        some (.recInfo (lkWpRecValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)) :=
      lkEnv_find?_cons_self
    have hFindC : lkenvKissat7Mk.find? (lkStrName2 "NativeBinWp" "mk_bv_unsat") =
        some (.ctorInfo (lkWpCtorValK kissatSymNat kissatUnsatProgNat kissatFuelNat
          kissatWorkCap)) := by
      rw [lkenvKissat7Mk, lkEnv_find?_cons_ne (fun h => by
        injection h with _ h2
        exact (by decide : "rec" ≠ "mk_bv_unsat") (String.toUTF8_toList_inj h2))]
      exact lkEnv_find?_cons_self
    have hFindI : lkenvKissat7Mk.find? (lkStrName1 "NativeBinWp") =
        some (.inductInfo lkWpIndValK) := by
      rw [lkenvKissat7Mk, lkEnv_find?_cons_ne (fun h => by cases h),
        lkEnv_find?_cons_ne (fun h => by cases h)]
      exact lkEnv_find?_cons_self
    have hOkWpR1 : budKissat7.okConst vNameNativeBinWp.mkRec [1] := by
      simp [budKissat7, budKissat7Param, addInductBudget, VInductDecl.indNames, vWpDeclParam,
        InBound7, elimUnivOfRec]
    have h6c := envKissat6_const_lookups
    have hIndTy6 : envKissat6.IsDefEq 0 [] wpIndTyK wpIndTyK
        (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
          (.imax (.succ .zero) (.succ .zero)))))) :=
      .forallEDF (.constDF (ls1 := []) (ls2 := []) h6c.2.2.2.2.1 rfl rfl
          (fun _ h => nomatch h) (fun _ h => nomatch h) .nil)
        (.forallEDF (.constDF (ls1 := []) (ls2 := []) h6c.2.2.2.2.2.2.2.1 rfl rfl
            (fun _ h => nomatch h) (fun _ h => nomatch h) .nil)
          (.forallEDF (.constDF (ls1 := []) (ls2 := []) h6c.2.2.2.2.2.2.2.1 rfl rfl
              (fun _ h => nomatch h) (fun _ h => nomatch h) .nil)
            (.forallEDF (.constDF (ls1 := []) (ls2 := []) h6c.2.2.2.2.2.2.1 rfl rfl
                (fun _ h => nomatch h) (fun _ h => nomatch h) .nil)
              (.sortDF (l1 := .zero) (l2 := .zero) trivial trivial (VLevel.equiv_refl _)))))
    refine ⟨rfl, List.nodup_nil, wpDecl, rfl, rfl, rfl, .induct hWF6, rfl, rfl, hPres, ?_⟩
    intro d lkIt vIt hlk hv
    cases d with | succ _ => cases hlk | zero =>
    simp only [wpDecl, vWpDeclParam, List.getElem?_cons_zero, Option.some.injEq] at hlk hv
    subst hlk; subst hv
    refine ⟨rfl, rfl,
      ⟨wpIndTyK, _,
       .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
         (.forallE (.const rfl) (.sort rfl)))),
       hIndTy6⟩,
      ⟨lkWpIndValK, hFindI, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       trConstVal_prefix 0 7 (by decide) hFindI hWpE.hcWp hWpE.hokWp⟩,
      ?_,
      ⟨lkWpRecValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap, hFindR,
       rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
       by change TrConstVal envKissat7 lkenvKissat7Mk _
            ⟨1, wpDecl.recTypeExpr 0 (wpDecl.types[0]'(by decide))⟩
          rw [vWpDeclParam_recTypeExpr_eq]
          exact trConstVal_prefix 0 7 (by decide) hFindR hWpE.hcRec
            (by change budKissat7.okConst vNameNativeBinWp.mkRec [1]
                exact hOkWpR1)⟩⟩
    · intro ci lkC vC hlkC hvC
      cases ci with | succ _ => cases hlkC | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hlkC hvC; subst hlkC; subst hvC
      have hWpA : (wpDecl.addIndTypes envKissat6).constants vNameNativeBinWp =
          some ⟨0, wpIndTyK⟩ := by
        simp [VInductDecl.addIndTypes, wpDecl, vWpDeclParam,
          VInductDecl.indTypeExpr, VExpr.foralls, Spec.VEnv.addConstRaw, wpIndTyK]
      have hLeA : envKissat6.LE (wpDecl.addIndTypes envKissat6) :=
        VInductDecl.le_addIndTypes hWF6
      have hNatA : ∀ n, (wpDecl.addIndTypes envKissat6).IsDefEq 0 [] (trNatLit n) (trNatLit n)
          (.const vNameNat []) := fun n =>
        UnivMetaStructEtaKissatStep.trNatLit_hasType13
          (hLeA.1 _ _ h6c.2.2.1) (hLeA.1 _ _ h6c.2.2.2.1) n
      have hSymA : (wpDecl.addIndTypes envKissat6).IsDefEq 0 [] (vSymExpr kissatSymNat)
          (vSymExpr kissatSymNat) (.const vNameString []) :=
        .appDF (.constDF (ls1 := []) (ls2 := []) (hLeA.1 _ _ h6c.2.2.2.2.2.1) rfl rfl
          (fun _ h => nomatch h) (fun _ h => nomatch h) .nil) (hNatA kissatSymNat)
      have hBAA : ∀ n, (wpDecl.addIndTypes envKissat6).IsDefEq 0 [] (vBAExpr n) (vBAExpr n)
          (.const vNameByteArray []) := fun n =>
        .appDF (.constDF (ls1 := []) (ls2 := []) (hLeA.1 _ _ h6c.2.2.2.2.2.2.2.2.1) rfl rfl
          (fun _ h => nomatch h) (fun _ h => nomatch h) .nil) (hNatA n)
      have hWorkA : (wpDecl.addIndTypes envKissat6).IsDefEq 0 [] (trNatLit kissatWorkCap)
          (trNatLit kissatWorkCap) (.const vNameUInt64W []) :=
        .defeq (.symm (.extra (ls := []) (hLeA.2 _ h6c.2.2.2.2.2.2.2.2.2.2.2) rfl
          (fun _ h => nomatch h)))
          (hNatA kissatWorkCap)
      have hCtySort : (wpDecl.addIndTypes envKissat6).IsDefEq 0 []
          (wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)
          (wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) (.sort .zero) :=
        .appDF (.appDF (.appDF (.appDF (.constDF (ls1 := []) (ls2 := []) hWpA rfl rfl
          (fun _ h => nomatch h) (fun _ h => nomatch h) .nil) hSymA)
          (hBAA kissatUnsatProgNat)) (hBAA kissatFuelNat)) hWorkA
      refine ⟨rfl,
        ⟨wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap, .zero,
         .app (.app (.app (.app (.const rfl) (.app (.const rfl) .lit))
           (.app (.const rfl) .lit)) (.app (.const rfl) .lit)) .lit,
         hCtySort⟩,
        ⟨lkWpCtorValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap, hFindC,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         trConstVal_prefix 0 7 (by decide) hFindC hWpE.hcCtor hWpE.hokCtor⟩⟩
    · intro ci lkRule lkC vC hrl hlkC hvC
      cases ci with | succ _ => cases hrl | zero =>
      simp only [lkWpRecValK, List.getElem?_cons_zero, Option.some.injEq] at hrl hlkC hvC
      subst hrl; subst hlkC; subst hvC
      have hEqI : (wpDecl.mkRecRule 0
          { name := vNameNativeBinWpCtor, fields := [], fieldSorts := []
          , indices := [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat,
              vBAExpr kissatFuelNat, trNatLit kissatWorkCap] }).rhs =
          (wpIotaDfK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap).rhs := by
        have h0 : wpDecl.mkIotaDefEq 0 0
            { name := vNameNativeBinWp
            , indices := [.const vNameString [], .const vNameByteArray [],
                .const vNameByteArray [], .const vNameUInt64W []]
            , ctors :=
                [{ name := vNameNativeBinWpCtor, fields := [], fieldSorts := []
                 , indices := [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat,
                     vBAExpr kissatFuelNat, trNatLit kissatWorkCap] }] }
            { name := vNameNativeBinWpCtor, fields := [], fieldSorts := []
            , indices := [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat,
                vBAExpr kissatFuelNat, trNatLit kissatWorkCap] } =
            wpIotaDfK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap := by
          simp [wpDecl, vWpDeclParam, VInductDecl.mkIotaDefEq, VInductDecl.allCtors,
            VInductDecl.allCtors.go, VInductDecl.motiveTele, VInductDecl.motiveBase,
            VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.recFieldsOf,
            VInductDecl.recFieldsOf.go, VInductDecl.recUvars, VInductDecl.elimLevel,
            VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.numParams, VExpr.foralls,
            VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN_zero, VExpr.instL, VLevel.params,
            wpIotaDfK, wpMotTyK, wpMinorTyK, vSymExpr_liftN, vBAExpr_liftN, trNatLit_liftN,
            vSymExpr_instL, vBAExpr_instL, trNatLit_instL]
        rw [← h0]; rfl
      refine ⟨rfl, rfl,
        (wpIotaDfK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap).rhs,
        (wpIotaDfK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap).type, ?_, ?_⟩
      · dsimp only [wpIotaDfK, wpMotTyK, wpMinorTyK, lkWpRecValK, VExpr.apps, List.foldl]
        exact .lam (.forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
            (.forallE (.const rfl) (.forallE (.app (.app (.app (.app (.const rfl) (.bvar rfl))
              (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
              (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx])))))))
          (.lam (.app (.app (.app (.app (.app (.bvar rfl) (.app (.const rfl) .lit))
              (.app (.const rfl) .lit)) (.app (.const rfl) .lit)) .lit) (.const rfl))
            (.bvar rfl))
      · rw [show wpDecl.minorIdxOf 0 0 = 0 from rfl, hEqI]
        exact iotaRhs_isDefEq (kissatPrefixEnv_closed 0 7) hWpE.hdIota
  have hoc6 : kissatPrefixOc 7 = ocExtend (kissatPrefixOc 6) (.induct wpDecl) := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨Or.inl, fun h => h.elim id (fun ⟨_, _, hts, hcs, _, _, _, _, _, hlt, _⟩ => by
      simp [wpDecl, vWpDeclParam] at hts; subst hts
      simp at hcs; subst hcs; simp at hlt)⟩
  exact ⟨wfStd3CastB7_kissatPrefix 0 7, trEnvCastB7_kissatPrefix 0 7 (by decide),
    envFreshAligned_kissatPrefix 0 7 (by decide), kissatPrefixEnv_le_step 0 6 (by decide),
    wpDecl, hoc6, hInd6, hA6⟩

public section

/-! ## 1. Constructive `DeclAddOutcomeCastB7` for ALL 6 Inductive Steps (`k = 0,1,2,4,5,6`) -/

/-- Exact constructive `DeclAddOutcomeCastB7` for ALL 6 inductive declarations of `bs_kissat` /
`kissat10MkDecls`: `False` (`k = 0`), `Nat` (`k = 1`), `String` (`k = 2`), `ByteArray` (`k = 4`),
`Eq` (`k = 5`), and `NativeBinWp` (`k = 6`). Note that steps `0, 1, 2, 4, 5` are `rfl`-identical
to real `bs_kissat_decls`! -/
theorem kissat10_induct_declAddOutcomeCastB7 :
    DeclAddOutcomeCastB7 VBudget.empty VBudget.empty {} Spec.VEnv.empty (kissatPrefixOc 0)
      ((kissat10MkDecls 0 20)[0]'(by decide))
      budKissat1 budKissat1 lkenvKissat1 envKissat1 (kissatPrefixOc 1) ∧
    DeclAddOutcomeCastB7 budKissat1 budKissat1 lkenvKissat1 envKissat1 (kissatPrefixOc 1)
      ((kissat10MkDecls 0 20)[1]'(by decide))
      budKissat2 budKissat2 lkenvKissat2 envKissat2 (kissatPrefixOc 2) ∧
    DeclAddOutcomeCastB7 budKissat2 budKissat2 lkenvKissat2 envKissat2 (kissatPrefixOc 2)
      ((kissat10MkDecls 0 20)[2]'(by decide))
      budKissat3 budKissat3 lkenvKissat3 envKissat3 (kissatPrefixOc 3) ∧
    DeclAddOutcomeCastB7 budKissat4 budKissat4 lkenvKissat4 envKissat4 (kissatPrefixOc 4)
      ((kissat10MkDecls 0 20)[4]'(by decide))
      budKissat5 budKissat5 lkenvKissat5 envKissat5 (kissatPrefixOc 5) ∧
    DeclAddOutcomeCastB7 budKissat5 budKissat5 lkenvKissat5 envKissat5 (kissatPrefixOc 5)
      ((kissat10MkDecls 0 20)[5]'(by decide))
      budKissat6 budKissat6 lkenvKissat6 envKissat6 (kissatPrefixOc 6) ∧
    DeclAddOutcomeCastB7 budKissat6 budKissat6 lkenvKissat6 envKissat6 (kissatPrefixOc 6)
      ((kissat10MkDecls 0 20)[6]'(by decide))
      budKissat7 budKissat7 lkenvKissat7Mk envKissat7 (kissatPrefixOc 7) := by
  obtain ⟨h0, h1, h2, h4⟩ := kissat10_induct_step0124
  exact ⟨h0, h1, h2, h4, kissat10_induct_step5, kissat10_induct_step6⟩

/-- **Unified 10/10 Constructive `DeclAddOutcomeCastB7` Prefix Chain (`k = 0..9 → 10`)** for ANY
`ret : Nat` (`ret = 0` for pure-CIC `envKissat0..envKissat9ModeV` on `k = 0..8`; `ret = 20` =
`evalNativeBinRc bvSolveVerifiedBin ...` for all 10 steps `k = 0..9` closing `envKissat10`!). -/
theorem kissat10_all10_declAddOutcomeCastB7 (ret k : Nat) (hk : k < 10) :
    DeclAddOutcomeCastB7 (kissatPrefixBud ret k) (kissatPrefixBud ret k)
      (kissatPrefixLkEnv ret k) (kissatPrefixEnv ret k) (kissatPrefixOc k)
      ((kissat10MkDecls ret ret)[k]'(by simp [kissat10MkDecls]; omega))
      (kissatPrefixBud ret (k + 1)) (kissatPrefixBud ret (k + 1))
      (kissatPrefixLkEnv ret (k + 1)) (kissatPrefixEnv ret (k + 1)) (kissatPrefixOc (k + 1)) := by
  have hI := kissat10_induct_declAddOutcomeCastB7
  have hD := kissat10_defn_thm_declAddOutcomeCastB7 ret
  match k with
  | 0 => exact hI.1
  | 1 => exact hI.2.1
  | 2 => exact hI.2.2.1
  | 3 => exact hD.1
  | 4 => exact hI.2.2.2.1
  | 5 => exact hI.2.2.2.2.1
  | 6 => exact hI.2.2.2.2.2
  | 7 => exact hD.2.1
  | 8 => exact hD.2.2.1
  | 9 => exact hD.2.2.2
  | _ + 10 => omega

/-- **Concrete 10-Step Fold of `#77` `kissat10ModeVPrefixInv` (`k = 0 → 1 → ... → 10`)**:
starts from `kissat10ModeVPrefixInv_zero`, steps through ALL 10 declarations via
`kissat10ModeVPrefixInv_step` + `kissat10_all10_declAddOutcomeCastB7` (with Step 10 driven by
`bvSolve_kissatUnsat_evalNativeBinRc_20 = 20#64`), and closes `envKissat10` with BOTH `¬ False`
and `HasTypeCast` + `HasTypeCastB` typing of `vNameKissatUnsatOk` (`vThmTy ... 20`)! -/
theorem kissat10_prefixInv_chain_0_to_10 :
    kissat10ModeVPrefixInv 10 budKissat10 budKissat10 ocKissat10 lkenvKissat10Mk envKissat10 ∧
    (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
      (.const stdFalseName [])) ∧
    HasTypeCast envKissat10 ocKissat10 0 [] (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) ∧
    HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) []
      (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) := by
  have hrc : (evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton).toNat = 20 := by
    rw [bvSolve_kissatUnsat_evalNativeBinRc_20]; rfl
  have hStep : ∀ (k : Nat) (hk : k < 10),
      kissat10ModeVPrefixInv k (kissatPrefixBud 20 k) (kissatPrefixBud 20 k) (kissatPrefixOc k)
        (kissatPrefixLkEnv 20 k) (kissatPrefixEnv 20 k) →
      kissat10ModeVPrefixInv (k + 1) (kissatPrefixBud 20 (k + 1)) (kissatPrefixBud 20 (k + 1))
        (kissatPrefixOc (k + 1)) (kissatPrefixLkEnv 20 (k + 1)) (kissatPrefixEnv 20 (k + 1)) :=
    fun k hk hPre =>
      kissat10ModeVPrefixInv_step hk
        (List.getElem?_eq_getElem (by simp [kissat10MkDecls]; omega)) hPre
        (kissat10_all10_declAddOutcomeCastB7 20 k hk)
  have h0 := kissat10ModeVPrefixInv_zero
  have h1 := hStep 0 (by decide) h0
  have h2 := hStep 1 (by decide) h1
  have h3 := hStep 2 (by decide) h2
  have h4 := hStep 3 (by decide) h3
  have h5 := hStep 4 (by decide) h4
  have h6 := hStep 5 (by decide) h5
  have h7 := hStep 6 (by decide) h6
  have h8 := hStep 7 (by decide) h7
  have h9 := hStep 8 (by decide) h8
  have h10 : kissat10ModeVPrefixInv 10 budKissat10 budKissat10 ocKissat10 lkenvKissat10Mk
      envKissat10 :=
    hStep 9 (by decide) h9
  have hCl := kissat10ModeVPrefixInv_ten_closed h10
  have hF10 : envKissat10.constants stdFalseName = some ⟨0, .sort .zero⟩ :=
    (kissatPrefix_ge1_lookups (ret := 20) (k := 10) (by decide) (by decide)).1
  exact ⟨h10, hCl.2.2.2.1 hF10, hCl.2.2.2.2.2,
    (kissat10ExactPrefixInv_ten_closed (kissat10ExactPrefixInv_holds 20 10 (by decide))).2.2.2.2⟩

end

/-! ## 2. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 kissat10_induct_declAddOutcomeCastB7
#assert_std3 kissat10_all10_declAddOutcomeCastB7
#assert_std3 kissat10_prefixInv_chain_0_to_10

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsIndOut
