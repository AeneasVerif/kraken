/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `CtxWfCastB`-Guarded WHNF Pure-CIC Field Discharges
(`SingleFile/UnivWaveDCtxWfWhnfRules`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `@[extern]`,
`0` `maxHeartbeats`, `<= std3`, `#assert_std3` on 100% of public declarations) pure-CIC proofs
discharging ALL 7 spine-dependent `CtxWfCastB`-guarded fields of `WhnfRecCicRulesCastBLinkedWf`
directly from `WhnfRecSpineMetaCastBWf` (**ZERO** unguarded-`Γ` `PiDomTransferCastB` /
`WhnfRecSpineMetaCastB`, **ZERO** `BetaOneSoundCastB`!):

1. `rec_major_sort_bound_wf_of_wf`
2. `proj_red_sound_wf_of_wf`
3. `quot_lift_red_sound_wf_of_wf`
4. `quot_ind_red_sound_wf_of_wf`
5. `k_target_rule_linked_wf_of_wf`
6. `eta_struct_rule_linked_wf_of_wf`
7. `induct_iota_sound_wf_of_wf`
-/

set_option autoImplicit false
set_option framecalc.check true

open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfRules

open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivWaveDCtxWfWhnfRules leaked arch imports: {arch.toList}"

private theorem trProjFields_extract_wr {env : Spec.VEnv} {U : Nat} {Γ : List VExpr}
    {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields : Nat} {isProp : Prop} :
    ∀ {r : VExpr} {cur rem : Nat} {projE projTy : VExpr},
      TrProjFields env U Γ I ls params idxs e' isRec nfields isProp r cur rem projE projTy →
      ∃ s, IsRecProjApp env U Γ I ls params idxs e' isRec nfields (cur + rem) s projE projTy
  | _, _, _, _, _, .done _ _ _ hrec => ⟨_, by simpa using hrec⟩
  | _, _, _, _, _, .stepNonDep _ _ hrest => by
    obtain ⟨s, hs⟩ := trProjFields_extract_wr hrest
    exact ⟨s, by simpa [Nat.add_assoc, Nat.add_comm 1] using hs⟩
  | _, _, _, _, _, .stepDep _ _ _ _ _ hrest => by
    obtain ⟨s, hs⟩ := trProjFields_extract_wr hrest
    exact ⟨s, by simpa [Nat.add_assoc, Nat.add_comm 1] using hs⟩

private theorem vExpr_bvars_instL_wr (us' : List VLevel) :
    ∀ m off, (VExpr.bvars m off).map (·.instL us') = VExpr.bvars m off
  | 0, _ => rfl
  | m + 1, off => by simp [VExpr.bvars, VExpr.instL, vExpr_bvars_instL_wr us' m off]

public section

/-- **`CtxWfCastB`-guarded Field 8 (`rec_major_sort_bound_wf_of_wf`):**
pure CIC discharge directly from `WhnfRecSpineMetaCastBWf` (**0** unguarded `PiDomTransferCastB`).
-/
theorem rec_major_sort_bound_wf_of_wf {InBound bud env oc lkenv v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv)
    (hSpine : WhnfRecSpineMetaCastBWf InBound bud env oc lkenv v)
    {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
    {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
    {A maj' Tmaj : VExpr} {majE : LkExpr} {uE : LkLevel} {u' : VLevel}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx)
    (hFind : lkenv.find? recNm = some (.recInfo rv))
    (hRecUs : lkLevelsToVLevels lps recUs = some recUs')
    (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length)
    (hRecT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A)
    (hMajEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj) maj' Tmaj)
    (hTr : TrExprS env lkenv lps Δ majE maj')
    (hStrip : lkStripMData majE = .sort uE)
    (hLvl : lkLevelToVLevel lps uE = some u') :
    InBound (u'.eval v + 2) := by
  exfalso
  have hSortEq : maj' = .sort u' := trExprS_stripMData_sort hTr hStrip hLvl
  subst hSortEq
  obtain ⟨decl, d, hd, hRecNm, _, hP, hM, hN, hI, _, _, _, hIndConst, hRecConst, _, _⟩ :=
    hRecWf.rec_corr hFind
  let it := decl.types[d]'hd
  have hI' : rv.numIndices = it.indices.length := hI
  rw [hRecNm] at hRecT
  let majIdx := rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices
  have hSp : recArgVs = recArgVs.take (majIdx + 1) ++ recArgVs.drop (majIdx + 1) :=
    (List.take_append_drop _ _).symm
  rw [hSp, VExpr.apps_append] at hRecT
  obtain ⟨_, hCoreT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hRecT
  obtain ⟨_, hHeadT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hCoreT
  obtain ⟨rci, hrci, hUsLen, hOkRec⟩ := isDefEqCastB_const_inv hConst hHeadT
  rw [hRecConst] at hrci; injection hrci with hEqC; subst hEqC
  have hUsWf : ∀ l ∈ recUs', l.WF lps.length := (lkLevelsToVLevels_wf hRecUs).2
  have hRecConstT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (.const it.name.mkRec recUs') ((decl.recTypeExpr d it).instL recUs') :=
    .constDF hRecConst hUsLen hUsLen hUsWf hUsWf (VLevel.listEquiv_refl _) hOkRec
  unfold VInductDecl.recTypeExpr at hRecConstT; rw [vExpr_foralls_instL] at hRecConstT
  let recTele := (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
    it.indices.mapIdx (fun j idx =>
      (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
    [VExpr.apps (.const it.name decl.indLvlsInRec)
      (VExpr.bvars decl.numParams (it.indices.length + decl.types.length + decl.allCtors.length) ++
       VExpr.bvars it.indices.length 0)]).map (·.instL recUs')
  have hPreLen : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
      it.indices.mapIdx (fun j idx =>
        (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j)).length =
      majIdx := by
    simp only [List.length_append, List.length_map, List.length_mapIdx, VInductDecl.motiveTele,
      VInductDecl.minorTele, majIdx, hP, hM, hN, hI', VInductDecl.numParams]
  have hLenTele : (recArgVs.take (majIdx + 1)).length = recTele.length := by
    simp only [recTele, List.length_take, List.length_map, List.length_append, List.length_cons,
      List.length_nil, hPreLen]; omega
  obtain ⟨hTT, _⟩ := isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur hSpine.pi_dom_transfer
    hWf hLenTele hRecConstT hCoreT
  obtain ⟨_, hGet⟩ := teleTyped_iff_getElem.mp hTT
  have hLastLt : majIdx < recTele.length := by
    have : (recArgVs.take (majIdx + 1)).length = majIdx + 1 := by simp; omega
    omega
  have hMajT := hGet majIdx hLastLt
  have hArgEq : (recArgVs.take (majIdx + 1))[majIdx]'(by rw [hLenTele]; exact hLastLt) =
      recArgVs[majIdx]'hmaj := by simp
  rw [hArgEq] at hMajT
  have hTeleLast : recTele[majIdx]'hLastLt =
      (VExpr.apps (.const it.name decl.indLvlsInRec)
        (VExpr.bvars decl.numParams
          (it.indices.length + decl.types.length + decl.allCtors.length) ++
         VExpr.bvars it.indices.length 0)).instL recUs' := by
    simp only [recTele, List.getElem_map]
    rw [List.getElem_append_right (by omega)]
    simp only [hPreLen, Nat.sub_self, List.getElem_cons_zero]
  rw [hTeleLast, VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_instList_const] at hMajT
  have hMajSort : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.sort u')
      (VExpr.apps (.const it.name (decl.indLvlsInRec.map (VLevel.inst recUs')))
        (((VExpr.bvars decl.numParams
            (it.indices.length + decl.types.length + decl.allCtors.length) ++
           VExpr.bvars it.indices.length 0).map (·.instL recUs')).map
          (·.instList ((recArgVs.take (majIdx + 1)).take majIdx)))) := by
    have hEq := IsDefEqCastB.defeq_cast hMajEq hMajT; exact .trans (.symm hEq) hEq
  exact hSpine.sort_ind_disj hWf ⟨decl, d, hd, rfl, hIndConst⟩ hMajSort

/-- **`CtxWfCastB`-guarded Field 9 (`proj_red_sound_wf_of_wf`):**
pure CIC discharge directly from `induct_iota_core_wf` + `WhnfRecSpineMetaCastBWf`. -/
theorem proj_red_sound_wf_of_wf {InBound bud env oc lkenv v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv)
    (hProjAr : ProjArityOk env lkenv)
    (hSpine : WhnfRecSpineMetaCastBWf InBound bud env oc lkenv v)
    {lps : List LkName} {Δ : VLCtx} {snN : LkName} {idxN : Nat} {mkNm : LkName}
    {mkUs : List LkLevel} {mkUs' : List VLevel} {argVs : List VExpr}
    {inner' innerTy innerTyB cur' proj' projTy A : VExpr} {cv : LkConstructorVal}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx)
    (hTrP : TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy)
    (hEqIn : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx inner' cur' innerTyB)
    (hProjT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' A)
    (_hMkUs : lkLevelsToVLevels lps mkUs = some mkUs')
    (hCurEq : cur' = VExpr.apps (.const (lkNameToVName mkNm) mkUs') argVs)
    (hFindMk : lkenv.find? mkNm = some (.ctorInfo cv))
    (hIndEq : cv.induct = snN)
    (hidx : cv.numParams + idxN < argVs.length) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      proj' (argVs[cv.numParams + idxN]'hidx) A := by
  have hTrP0 := hTrP
  obtain ⟨iv, ctorNm, cv0, _, ls, params, idxs, _, _, hFindInd, hCtors, hFindC0, _, hC0P,
    hIdxLt, _, _, _, hPLen, hILen, _, _, hFields⟩ := hTrP
  have hMkIn : mkNm ∈ iv.ctors := hRecWf.ctor_in_induct hFindMk (hIndEq ▸ hFindInd)
  rw [hCtors, List.mem_singleton] at hMkIn; subst hMkIn
  rw [hFindC0] at hFindMk; injection hFindMk with hCvEq; injection hCvEq with hCvEq'; subst hCvEq'
  obtain ⟨s, rci, recLs, motive, minor, _, _, fieldTys, ihTys, _, _, _, _, _, _, _, hIdxLtF,
    hFTLen, hNoRec, hMinorEq, hProjEq, _⟩ := trProjFields_extract_wr hFields
  obtain ⟨decl, d, hd, _, hSnNm, hIvP, hIvI, hIvRec, hCtLen, _, hDeclWf, hAllDF, hIndConst,
    hRecConst, hIndBud, hCtorInfo⟩ := hRecWf.induct_corr hFindInd
  obtain ⟨hDeclTypes, hDeclNonRec⟩ := hProjAr hTrP0 hFindInd hSnNm.symm hRecConst
  have hd0 : d = 0 := by have hlt := hd; rw [hDeclTypes] at hlt; simp at hlt; omega
  subst hd0
  let it := decl.types[0]'hd
  have hItCtLen : it.ctors.length = 1 := by simp [hCtors] at hCtLen; exact hCtLen.symm
  cases hItCs : it.ctors with
  | nil => rw [hItCs] at hItCtLen; cases hItCtLen
  | cons c rc =>
    cases rc with
    | cons _ _ => rw [hItCs] at hItCtLen; cases hItCtLen
    | nil =>
      have hItCs' : (decl.types[0]'hd).ctors = [c] := hItCs
      have hNonRec : decl.isRec = false := hDeclNonRec hItCs'
      have hIhNil : ihTys = [] := hNoRec (hIvRec.trans hNonRec)
      have hRecFieldsNil : decl.recFieldsOf c = [] := by
        have h1 := nonRec_fields_noOcc hNonRec
          (by rw [hDeclTypes]; exact List.mem_cons_self)
          (by rw [hItCs']; exact List.mem_cons_self)
        exact h1.2
      obtain ⟨cv1, hFindC1, hCtorNmEq, _, _, hCtorFLen, hCtorConst⟩ :=
        hCtorInfo 0 (by simp [hItCs']) (by simp [hCtors])
      simp only [hCtors, List.getElem_cons_zero] at hFindC1 hCtorNmEq
      simp only [hItCs', List.getElem_cons_zero] at hCtorNmEq hCtorFLen hCtorConst
      rw [hFindC0] at hFindC1; injection hFindC1 with hCv1Eq
      injection hCv1Eq with hCv1Eq'; subst hCv1Eq'
      have hM1 : ([motive] : List VExpr).length = decl.types.length := by rw [hDeclTypes]; rfl
      have hN1 : ([minor] : List VExpr).length = decl.allCtors.length := by
        unfold VInductDecl.allCtors; rw [hDeclTypes]; simp [VInductDecl.allCtors.go]
        exact hItCtLen.symm
      have hProjApps : proj' = VExpr.apps (.const (decl.types[0]'hd).name.mkRec recLs)
          (params ++ [motive] ++ [minor] ++ idxs ++ [inner']) := by
        rw [hProjEq, hSnNm]; simp [List.append_assoc]
      have hci0 : 0 < (decl.types[0]'hd).ctors.length := by simp [hItCs']
      have hCurApps : cur' =
          VExpr.apps (.const ((decl.types[0]'hd).ctors[0]'hci0).name mkUs') argVs := by
        simp only [hItCs', List.getElem_cons_zero]; rw [hCurEq, hCtorNmEq]
      have hIota := induct_iota_core_wf (d := 0) (ci := 0) (hd := hd) (hci := hci0)
        hcl happ hConst hcur hSpine hWf hDeclWf hAllDF hIndConst hRecConst
        (by simpa [hItCs'] using hCtorConst) hIndBud
        (hPLen.trans hIvP) hM1 hN1 (hILen.trans hIvI)
        (hProjApps ▸ hProjT) (hCurApps ▸ hEqIn)
      have hArgLen : argVs.length = decl.numParams + c.fields.length := by
        simpa [hItCs'] using hIota.1
      have hRed1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx proj'
          (VExpr.apps ((decl.mkRecRule 0 c).rhs.instL recLs)
            (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams)) A := by
        have hmi0 : decl.minorIdxOf 0 0 = 0 := rfl
        have h2 := hIota.2
        simp only [hItCs', List.getElem_cons_zero, hmi0] at h2
        rwa [← hProjApps] at h2
      have hRed1R := IsDefEqCastB.trans (.symm hRed1) hRed1
      have hRhsRule : (decl.mkRecRule 0 c).rhs.instL recLs =
          VExpr.lams ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
            c.fields.mapIdx fun i fi =>
              (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i).map
            (·.instL recLs))
            ((VExpr.apps (.bvar (c.fields.length + (decl.allCtors.length - 1 - 0)))
              (VExpr.bvars c.fields.length 0)).instL recLs) := by
        unfold VInductDecl.mkRecRule
        simp only [hRecFieldsNil, List.map_nil, List.append_nil]
        exact vExpr_lams_instL recLs _ _
      rw [hRhsRule] at hRed1R
      have hLen1 : (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams).length =
          ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
            c.fields.mapIdx fun i fi =>
              (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i).map
            (·.instL recLs)).length := by
        simp only [List.length_append, List.length_map, List.length_mapIdx, List.length_drop,
          List.length_cons, List.length_nil, VInductDecl.motiveTele, VInductDecl.minorTele]
        have hAllC1 : decl.allCtors.length = 1 := by simpa using hN1.symm
        have hT1 : decl.types.length = 1 := by rw [hDeclTypes]; rfl
        unfold VInductDecl.numParams at hIvP hArgLen ⊢; omega
      have hBeta1 := isDefEqCastB_beta_lams_of_lamInv_piDomWf hcl happ hcur hSpine.lam_inv
        hSpine.pi_dom_transfer hWf hLen1 hRed1R
      have hAllC1 : decl.allCtors.length = 1 := by simpa using hN1.symm
      have hFsLen : (argVs.drop decl.numParams).length = c.fields.length := by
        simp only [List.length_drop]; omega
      have hSimp1 : ((VExpr.apps (.bvar (c.fields.length + (decl.allCtors.length - 1 - 0)))
          (VExpr.bvars c.fields.length 0)).instL recLs).instList
          (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams) =
          VExpr.apps minor (argVs.drop decl.numParams) := by
        rw [VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_bvars_instL_wr]
        have hMinPos : (VExpr.bvar (c.fields.length + (decl.allCtors.length - 1 - 0))).instList
            (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams) = minor := by
          rw [vExpr_instList_bvar_lt _ _ (by simp only [List.length_append, List.length_cons,
            List.length_nil, hFsLen, hAllC1]; omega)]
          have hpos : (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams).length - 1 -
              (c.fields.length + (decl.allCtors.length - 1 - 0)) = params.length + 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil, hFsLen, hAllC1]
            omega
          have hEqIdx : (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams)[
              (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams).length - 1 -
              (c.fields.length + (decl.allCtors.length - 1 - 0))]'(by
              simp only [List.length_append, List.length_cons, List.length_nil, hFsLen, hAllC1]
              omega) =
              (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams)[params.length + 1]'(by
              simp only [List.length_append, List.length_cons, List.length_nil]; omega) := by
            congr 1
          rw [hEqIdx]
          simp only [List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp)]
          simp
        have hFsSimp : (VExpr.bvars c.fields.length 0).map
            (·.instList (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams)) =
            argVs.drop decl.numParams := by
          rw [vExpr_bvars_map_instList _ _ _ (by simp only [List.length_append, hFsLen]; omega)]
          rw [show (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams).length - 0 -
              c.fields.length = (params ++ [motive] ++ [minor]).length by
              simp only [List.length_append, hFsLen]; omega,
            List.drop_append_of_le_length (Nat.le_refl _),
            List.drop_of_length_le (Nat.le_refl _), List.nil_append,
            List.take_of_length_le (by omega)]
        rw [hMinPos, hFsSimp]
      rw [hSimp1] at hBeta1
      have hRed2 := IsDefEqCastB.trans hRed1 (hRhsRule ▸ hBeta1)
      have hMinAppsT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps minor (argVs.drop decl.numParams)) A := .trans (.symm hRed2) hRed2
      have hMinEq2 : minor = VExpr.lams fieldTys (.bvar (c.fields.length - 1 - idxN)) := by
        rw [hMinorEq, hIhNil, List.append_nil, List.length_nil, Nat.zero_add, Nat.zero_add,
          hCtorFLen]
      rw [hMinEq2] at hMinAppsT
      have hBeta2 := isDefEqCastB_beta_lams_of_lamInv_piDomWf hcl happ hcur hSpine.lam_inv
        hSpine.pi_dom_transfer hWf (by omega) hMinAppsT
      have hSimp2 : (VExpr.bvar (c.fields.length - 1 - idxN)).instList
          (argVs.drop decl.numParams) = argVs[cv0.numParams + idxN]'hidx := by
        rw [vExpr_instList_bvar_lt _ _ (by omega)]
        have hsub : (argVs.drop decl.numParams).length - 1 - (c.fields.length - 1 - idxN) = idxN :=
          by omega
        simp only [hsub, List.getElem_drop]
        congr 1; omega
      rw [hSimp2] at hBeta2
      exact .trans hRed2 (hMinEq2 ▸ hBeta2)

/-- **`CtxWfCastB`-guarded Field 10 (`quot_lift_red_sound_wf_of_wf`):**
works directly from ANY `hQInB` (satisfied by both `WFStd3CastB` and `WFStd3CastB7`!). -/
theorem quot_lift_red_sound_wf_of_wf {InBound bud env oc lkenv v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hQuotTr : lkenv.quotInit = true → QuotInitialized env)
    (hQInB : QuotInitialized env →
      ∀ {u w}, bud.okConst vNameQuotLift [u, w] → InBound u ∧ InBound w)
    (hQSync : BudQuotSynced bud env)
    (hSpine : WhnfRecSpineMetaCastBWf InBound bud env oc lkenv v)
    {lps : List LkName} {Δ : VLCtx} {us usMk : List VLevel}
    {α r β f h maj αM rM a Tmaj A : VExpr}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx)
    (hqiLk : lkenv.quotInit = true)
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const vNameQuotLift us) [α, r, β, f, h, maj]) A)
    (hMaj : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
      (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a]) Tmaj) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const vNameQuotLift us) [α, r, β, f, h, maj]) (.app f a) A := by
  have hqi : QuotInitialized env := hQuotTr hqiLk
  obtain ⟨_, hQLHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hT
  have hUsWf : ∀ l ∈ us, l.WF lps.length := (isDefEqCastB_levelWF hQLHdT).1
  obtain ⟨qci, hqci, hUsLen, hOkQL⟩ := isDefEqCastB_const_inv hConst hQLHdT
  rw [hqi.2.2.1] at hqci; injection hqci with hqciEq; subst hqciEq
  cases us with
  | nil => cases hUsLen
  | cons u us1 =>
    cases us1 with
    | nil => cases hUsLen
    | cons w us2 =>
      cases us2 with
      | cons _ _ => cases hUsLen
      | nil =>
        have hBu : InBound (u.eval v) := (hQInB hqi (by simpa using hOkQL)).1
        have hQLConst : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (.const vNameQuotLift [u, w]) (vQuotLiftType.instL [u, w]) :=
          .constDF hqi.2.2.1 rfl rfl hUsWf hUsWf (VLevel.listEquiv_refl _) hOkQL
        have hQLForalls : vQuotLiftType.instL [u, w] = VExpr.foralls
            ([.sort (.param 0), vQuotRelTy, .sort (.param 1),
              .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity,
              VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]].map (·.instL [u, w]))
            ((VExpr.bvar 3).instL [u, w]) := rfl
        rw [hQLForalls] at hQLConst
        have hLen6 : ([α, r, β, f, h, maj] : List VExpr).length =
            ([.sort (.param 0), vQuotRelTy, .sort (.param 1),
              .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity,
              VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]].map
              (·.instL [u, w])).length := rfl
        obtain ⟨hTTQL, _⟩ := isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur
          hSpine.pi_dom_transfer hWf hLen6 hQLConst hT
        obtain ⟨_, hGetQL⟩ := teleTyped_iff_getElem.mp hTTQL
        have hSkip : ∀ (e a : VExpr) (n : Nat), (e.liftN (n + 1) 0).inst a n = e.liftN n 0 :=
          fun e a n => by simpa using vExpr_inst_liftN_succ e a n 0
        have hαT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx α (.sort u) := by
          simpa [VExpr.instL, VExpr.instList, VLevel.inst, List.getD] using hGetQL 0 (by simp)
        have hrT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx r
            (.forallE α (.forallE (α.liftN 1 0) (.sort .zero))) := by
          simpa [vQuotRelTy, VExpr.instL, VExpr.instList, VExpr.inst, VLevel.inst, List.getD,
            VExpr.liftN_zero] using hGetQL 1 (by simp)
        have hMajTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx maj
            (VExpr.apps (.const vNameQuot [u]) [α, r]) := by
          have h5 := hGetQL 5 (by simp)
          simpa [VExpr.instL, VExpr.instL_apps, vExpr_instList_apps, vExpr_instList_const,
            VExpr.instList, VExpr.inst, VLevel.inst, List.getD, hSkip, VExpr.liftN_zero] using h5
        have hMajEqQ : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
            (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a])
            (VExpr.apps (.const vNameQuot [u]) [α, r]) := .defeq_cast hMaj hMajTy
        have hMkT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a])
            (VExpr.apps (.const vNameQuot [u]) [α, r]) := .trans (.symm hMajEqQ) hMajEqQ
        obtain ⟨_, hMkHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hMkT
        have hMkUsWf : ∀ l ∈ usMk, l.WF lps.length := (isDefEqCastB_levelWF hMkHdT).1
        obtain ⟨mci, hmci, hMkLen, hOkMk⟩ := isDefEqCastB_const_inv hConst hMkHdT
        rw [hqi.2.1] at hmci; injection hmci with hmciEq; subst hmciEq
        cases usMk with
        | nil => cases hMkLen
        | cons uMk usMk1 =>
          cases usMk1 with
          | cons _ _ => cases hMkLen
          | nil =>
            have hMkConst : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                (.const vNameQuotMk [uMk]) (vQuotMkType.instL [uMk]) :=
              .constDF hqi.2.1 rfl rfl hMkUsWf hMkUsWf (VLevel.listEquiv_refl _) hOkMk
            have hMkForalls : vQuotMkType.instL [uMk] = VExpr.foralls
                ([.sort (.param 0), vQuotRelTy, .bvar 1].map (·.instL [uMk]))
                ((VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1]).instL [uMk]) := rfl
            rw [hMkForalls] at hMkConst
            have hLen3 : ([αM, rM, a] : List VExpr).length =
                ([.sort (.param 0), vQuotRelTy, .bvar 1].map (·.instL [uMk])).length := rfl
            obtain ⟨hTTMk, hMkRet⟩ := isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur
              hSpine.pi_dom_transfer hWf hLen3 hMkConst hMkT
            obtain ⟨_, hGetMk⟩ := teleTyped_iff_getElem.mp hTTMk
            have hαMT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx αM (.sort uMk) := by
              simpa [VExpr.instL, VExpr.instList, VLevel.inst, List.getD] using
                hGetMk 0 (by simp)
            have hrMT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx rM
                (.forallE αM (.forallE (αM.liftN 1 0) (.sort .zero))) := by
              simpa [vQuotRelTy, VExpr.instL, VExpr.instList, VExpr.inst, VLevel.inst,
                List.getD, VExpr.liftN_zero] using hGetMk 1 (by simp)
            have haM : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a αM := by
              have h2 := hGetMk 2 (by simp)
              simpa [VExpr.instL, VExpr.instList, VExpr.inst, hSkip, VExpr.liftN_zero] using h2
            have hMkRetClean : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                (VExpr.apps (.const vNameQuotMk [uMk]) [αM, rM, a])
                (VExpr.apps (.const vNameQuot [uMk]) [αM, rM]) := by
              simpa [VExpr.instL, VExpr.instL_apps, VExpr.apps, VExpr.instList, VExpr.inst,
                VLevel.inst, List.getD, hSkip, VExpr.liftN_zero] using hMkRet
            obtain ⟨huEq, hαEq, hrEq⟩ :=
              hSpine.quot_inj hWf hqi hαT hrT hαMT hrMT hMkT hMkRetClean
            have ha : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a α :=
              .defeq hBu (.symm hαEq) haM
            have hMkCongr1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                (VExpr.apps (.const vNameQuotMk [uMk]) [αM, rM, a])
                (VExpr.apps (.const vNameQuotMk [u]) [αM, rM, a])
                (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
              isDefEqCastB_apps_congr_fn hcl happ hcur
                (.constDF hqi.2.1 rfl rfl hMkUsWf
                  (fun l hl => by
                    simp only [List.mem_singleton] at hl; subst hl
                    exact hUsWf l List.mem_cons_self)
                  (.cons (VLevel.equiv_symm huEq) .nil) hOkMk) hMkT
            have hMkCongr2 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                (VExpr.apps (.const vNameQuotMk [u]) [αM, rM, a])
                (VExpr.apps (.const vNameQuotMk [u]) [α, rM, a])
                (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
              isDefEqCastB_apps_congr_arg hcl happ hcur (pre := []) (suf := [rM, a])
                (.symm hαEq) (.trans (.symm hMkCongr1) hMkCongr1)
            have hMkCongr3 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                (VExpr.apps (.const vNameQuotMk [u]) [α, rM, a])
                (VExpr.apps (.const vNameQuotMk [u]) [α, r, a])
                (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
              isDefEqCastB_apps_congr_arg hcl happ hcur (pre := [α]) (suf := [a])
                (.symm hrEq) (.trans (.symm hMkCongr2) hMkCongr2)
            have hMajToMk : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
                (VExpr.apps (.const vNameQuotMk [u]) [α, r, a])
                (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
              .trans hMajEqQ (.trans hMkCongr1 (.trans hMkCongr2 hMkCongr3))
            have hStep1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                (VExpr.apps (.const vNameQuotLift [u, w]) [α, r, β, f, h, maj])
                (VExpr.apps (.const vNameQuotLift [u, w])
                  [α, r, β, f, h, VExpr.apps (.const vNameQuotMk [u]) [α, r, a]]) A :=
              isDefEqCastB_apps_congr_arg hcl happ hcur (pre := [α, r, β, f, h]) (suf := [])
                hMajToMk hT
            have hOkQLDF : bud.okDefEq vQuotLiftDefEq ([u, w].map (VLevel.eval v)) :=
              (hQSync hqi).1 (u.eval v) (w.eval v) (by simpa using hOkQL)
            have hExtra : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                (vQuotLiftDefEq.lhs.instL [u, w]) (vQuotLiftDefEq.rhs.instL [u, w])
                (vQuotLiftDefEq.type.instL [u, w]) :=
              .extra hqi.2.2.2.2.1 rfl hUsWf hOkQLDF
            let qTele := ([.sort (.param 0), vQuotRelTy, .sort (.param 1),
              .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity, .bvar 4]).map (·.instL [u, w])
            have hTTQ : TeleTypedCastB InBound bud env oc lps.length v Δ.toVCtx
                qTele [α, r, β, f, h, a] := by
              refine teleTyped_iff_getElem.mpr ⟨rfl, fun i hi => ?_⟩
              match i, hi with
              | 0, _ => exact hGetQL 0 (by simp)
              | 1, _ => exact hGetQL 1 (by simp)
              | 2, _ => exact hGetQL 2 (by simp)
              | 3, _ => exact hGetQL 3 (by simp)
              | 4, _ => exact hGetQL 4 (by simp)
              | 5, _ =>
                simpa [qTele, VExpr.instL, VExpr.instList, VExpr.inst, hSkip,
                  VExpr.liftN_zero] using ha
            have hExtraF : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                (vQuotLiftDefEq.lhs.instL [u, w]) (vQuotLiftDefEq.rhs.instL [u, w])
                (VExpr.foralls qTele ((VExpr.bvar 3).instL [u, w])) := by
              unfold vQuotLiftDefEq at hExtra; dsimp only at hExtra
              rw [vExpr_foralls_instL] at hExtra; exact hExtra
            have hExtraApp := isDefEqCastB_apps_of_teleTyped hTTQ hExtraF
            have hLhsEq : vQuotLiftDefEq.lhs.instL [u, w] = VExpr.lams qTele
                ((VExpr.apps (.const vNameQuotLift [.param 0, .param 1])
                  [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1,
                    VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]]).instL
                  [u, w]) := vExpr_lams_instL [u, w] _ _
            have hRhsEq : vQuotLiftDefEq.rhs.instL [u, w] = VExpr.lams qTele
                ((VExpr.app (.bvar 2) (.bvar 0)).instL [u, w]) := vExpr_lams_instL [u, w] _ _
            have hLhsT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                (VExpr.apps (VExpr.lams qTele
                  ((VExpr.apps (.const vNameQuotLift [.param 0, .param 1])
                    [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1,
                      VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]]).instL
                    [u, w])) [α, r, β, f, h, a])
                (((VExpr.bvar 3).instL [u, w]).instList [α, r, β, f, h, a]) := by
              rw [← hLhsEq]; exact .trans hExtraApp (.symm hExtraApp)
            have hRhsT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                (VExpr.apps (VExpr.lams qTele
                  ((VExpr.app (.bvar 2) (.bvar 0)).instL [u, w])) [α, r, β, f, h, a])
                (((VExpr.bvar 3).instL [u, w]).instList [α, r, β, f, h, a]) := by
              rw [← hRhsEq]; exact .trans (.symm hExtraApp) hExtraApp
            have hLenQ : ([α, r, β, f, h, a] : List VExpr).length = qTele.length := rfl
            have hBetaL := isDefEqCastB_beta_lams_of_lamInv_piDomWf hcl happ hcur hSpine.lam_inv
              hSpine.pi_dom_transfer hWf hLenQ hLhsT
            have hBetaR := isDefEqCastB_beta_lams_of_lamInv_piDomWf hcl happ hcur hSpine.lam_inv
              hSpine.pi_dom_transfer hWf hLenQ hRhsT
            have hSimpL : ((VExpr.apps (.const vNameQuotLift [.param 0, .param 1])
                [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1,
                  VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]]).instL
                [u, w]).instList [α, r, β, f, h, a] =
                VExpr.apps (.const vNameQuotLift [u, w])
                  [α, r, β, f, h, VExpr.apps (.const vNameQuotMk [u]) [α, r, a]] := by
              simp [VExpr.instL, VExpr.apps,
                VExpr.instList, VExpr.inst, VLevel.inst, List.getD, hSkip, VExpr.liftN_zero]
            have hSimpR : ((VExpr.app (.bvar 2) (.bvar 0)).instL [u, w]).instList
                [α, r, β, f, h, a] = .app f a := by
              simp [VExpr.instL, VExpr.instList, VExpr.inst, hSkip, VExpr.liftN_zero]
            rw [hSimpL, ← hLhsEq] at hBetaL
            rw [hSimpR, ← hRhsEq] at hBetaR
            have hRed := IsDefEqCastB.trans (.symm hBetaL) (.trans hExtraApp hBetaR)
            exact .trans hStep1 (.defeq_cast hRed (.trans (.symm hStep1) hStep1))

/-- **`CtxWfCastB`-guarded Field 11 (`quot_ind_red_sound_wf_of_wf`):**
works directly from ANY `hQIndInB` (satisfied by both `WFStd3CastB` and `WFStd3CastB7`!). -/
theorem quot_ind_red_sound_wf_of_wf {InBound bud env oc lkenv v}
    (hIB : InBoundWf InBound) (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hQuotTr : lkenv.quotInit = true → QuotInitialized env)
    (hQIndInB : QuotInitialized env → ∀ {u}, bud.okConst vNameQuotInd [u] → InBound u)
    (hSpine : WhnfRecSpineMetaCastBWf InBound bud env oc lkenv v)
    {lps : List LkName} {Δ : VLCtx} {us usMk : List VLevel}
    {α r β h maj αM rM a Tmaj A : VExpr}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx)
    (hqiLk : lkenv.quotInit = true)
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const vNameQuotInd us) [α, r, β, h, maj]) A)
    (hMaj : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
      (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a]) Tmaj) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const vNameQuotInd us) [α, r, β, h, maj]) (.app h a) A := by
  have hqi : QuotInitialized env := hQuotTr hqiLk
  obtain ⟨_, hQIHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hT
  have hUsWf : ∀ l ∈ us, l.WF lps.length := (isDefEqCastB_levelWF hQIHdT).1
  obtain ⟨qci, hqci, hUsLen, hOkQI⟩ := isDefEqCastB_const_inv hConst hQIHdT
  rw [hqi.2.2.2.1] at hqci; injection hqci with hqciEq; subst hqciEq
  cases us with
  | nil => cases hUsLen
  | cons u us1 =>
    cases us1 with
    | cons _ _ => cases hUsLen
    | nil =>
      have hBu : InBound (u.eval v) := hQIndInB hqi (by simpa using hOkQI)
      have hQIConst : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (.const vNameQuotInd [u]) (vQuotIndType.instL [u]) :=
        .constDF hqi.2.2.2.1 rfl rfl hUsWf hUsWf (VLevel.listEquiv_refl _) hOkQI
      have hQIForalls : vQuotIndType.instL [u] = VExpr.foralls
          ([.sort (.param 0), vQuotRelTy,
            .forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]) (.sort .zero),
            .forallE (.bvar 2) (.app (.bvar 1)
              (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0])),
            VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2]].map (·.instL [u]))
          ((VExpr.app (.bvar 2) (.bvar 0)).instL [u]) := rfl
      rw [hQIForalls] at hQIConst
      have hLen5 : ([α, r, β, h, maj] : List VExpr).length =
          ([.sort (.param 0), vQuotRelTy,
            .forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]) (.sort .zero),
            .forallE (.bvar 2) (.app (.bvar 1)
              (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0])),
            VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2]].map
            (·.instL [u])).length := rfl
      obtain ⟨hTTQI, hQIRet⟩ := isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur
        hSpine.pi_dom_transfer hWf hLen5 hQIConst hT
      obtain ⟨_, hGetQI⟩ := teleTyped_iff_getElem.mp hTTQI
      have hSkip : ∀ (e a : VExpr) (n : Nat), (e.liftN (n + 1) 0).inst a n = e.liftN n 0 :=
        fun e a n => by simpa using vExpr_inst_liftN_succ e a n 0
      have hαT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx α (.sort u) := by
        simpa [VExpr.instL, VExpr.instList, VLevel.inst, List.getD] using hGetQI 0 (by simp)
      have hrT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx r
          (.forallE α (.forallE (α.liftN 1 0) (.sort .zero))) := by
        simpa [vQuotRelTy, VExpr.instL, VExpr.instList, VExpr.inst, VLevel.inst, List.getD,
          VExpr.liftN_zero] using hGetQI 1 (by simp)
      have hβT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx β
          (.forallE (VExpr.apps (.const vNameQuot [u]) [α, r]) (.sort .zero)) := by
        have h2 := hGetQI 2 (by simp)
        simpa [VExpr.instL, VExpr.instL_apps, VExpr.apps, VExpr.instList, VExpr.inst, VLevel.inst,
          List.getD, hSkip, VExpr.liftN_zero] using h2
      have hhT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx h
          (.forallE α (.app (β.liftN 1 0)
            (VExpr.apps (.const vNameQuotMk [u]) [α.liftN 1 0, r.liftN 1 0, .bvar 0]))) := by
        have h3 := hGetQI 3 (by simp)
        simpa [VExpr.instL, VExpr.instL_apps, VExpr.apps, VExpr.instList, VExpr.inst,
          VLevel.inst, List.getD, hSkip, VExpr.liftN_zero] using h3
      have hMajTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx maj
          (VExpr.apps (.const vNameQuot [u]) [α, r]) := by
        have h4 := hGetQI 4 (by simp)
        simpa [VExpr.instL, VExpr.instL_apps, vExpr_instList_apps, vExpr_instList_const,
          VExpr.instList, VExpr.inst, VLevel.inst, List.getD, hSkip, VExpr.liftN_zero] using h4
      have hIndTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const vNameQuotInd [u]) [α, r, β, h, maj]) (.app β maj) := by
        simpa [VExpr.instL, VExpr.instList, VExpr.inst, hSkip, VExpr.liftN_zero] using hQIRet
      have hMajEqQ : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
          (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a])
          (VExpr.apps (.const vNameQuot [u]) [α, r]) := .defeq_cast hMaj hMajTy
      have hMkT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a])
          (VExpr.apps (.const vNameQuot [u]) [α, r]) := .trans (.symm hMajEqQ) hMajEqQ
      obtain ⟨_, hMkHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hMkT
      have hMkUsWf : ∀ l ∈ usMk, l.WF lps.length := (isDefEqCastB_levelWF hMkHdT).1
      obtain ⟨mci, hmci, hMkLen, hOkMk⟩ := isDefEqCastB_const_inv hConst hMkHdT
      rw [hqi.2.1] at hmci; injection hmci with hmciEq; subst hmciEq
      cases usMk with
      | nil => cases hMkLen
      | cons uMk usMk1 =>
        cases usMk1 with
        | cons _ _ => cases hMkLen
        | nil =>
          have hMkConst : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (.const vNameQuotMk [uMk]) (vQuotMkType.instL [uMk]) :=
            .constDF hqi.2.1 rfl rfl hMkUsWf hMkUsWf (VLevel.listEquiv_refl _) hOkMk
          have hMkForalls : vQuotMkType.instL [uMk] = VExpr.foralls
              ([.sort (.param 0), vQuotRelTy, .bvar 1].map (·.instL [uMk]))
              ((VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1]).instL [uMk]) := rfl
          rw [hMkForalls] at hMkConst
          have hLen3 : ([αM, rM, a] : List VExpr).length =
              ([.sort (.param 0), vQuotRelTy, .bvar 1].map (·.instL [uMk])).length := rfl
          obtain ⟨hTTMk, hMkRet⟩ := isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur
            hSpine.pi_dom_transfer hWf hLen3 hMkConst hMkT
          obtain ⟨_, hGetMk⟩ := teleTyped_iff_getElem.mp hTTMk
          have hαMT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx αM (.sort uMk) := by
            simpa [VExpr.instL, VExpr.instList, VLevel.inst, List.getD] using hGetMk 0 (by simp)
          have hrMT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx rM
              (.forallE αM (.forallE (αM.liftN 1 0) (.sort .zero))) := by
            simpa [vQuotRelTy, VExpr.instL, VExpr.instList, VExpr.inst, VLevel.inst,
              List.getD, VExpr.liftN_zero] using hGetMk 1 (by simp)
          have haM : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a αM := by
            have h2 := hGetMk 2 (by simp)
            simpa [VExpr.instL, VExpr.instList, VExpr.inst, hSkip, VExpr.liftN_zero] using h2
          have hMkRetClean : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (VExpr.apps (.const vNameQuotMk [uMk]) [αM, rM, a])
              (VExpr.apps (.const vNameQuot [uMk]) [αM, rM]) := by
            simpa [VExpr.instL, VExpr.instL_apps, VExpr.apps, VExpr.instList, VExpr.inst,
              VLevel.inst, List.getD, hSkip, VExpr.liftN_zero] using hMkRet
          obtain ⟨huEq, hαEq, hrEq⟩ :=
            hSpine.quot_inj hWf hqi hαT hrT hαMT hrMT hMkT hMkRetClean
          have ha : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a α :=
            .defeq hBu (.symm hαEq) haM
          have hMkCongr1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
              (VExpr.apps (.const vNameQuotMk [uMk]) [αM, rM, a])
              (VExpr.apps (.const vNameQuotMk [u]) [αM, rM, a])
              (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
            isDefEqCastB_apps_congr_fn hcl happ hcur
              (.constDF hqi.2.1 rfl rfl hMkUsWf hUsWf
                (.cons (VLevel.equiv_symm huEq) .nil) hOkMk) hMkT
          have hMkCongr2 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
              (VExpr.apps (.const vNameQuotMk [u]) [αM, rM, a])
              (VExpr.apps (.const vNameQuotMk [u]) [α, rM, a])
              (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
            isDefEqCastB_apps_congr_arg hcl happ hcur (pre := []) (suf := [rM, a])
              (.symm hαEq) (.trans (.symm hMkCongr1) hMkCongr1)
          have hMkCongr3 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
              (VExpr.apps (.const vNameQuotMk [u]) [α, rM, a])
              (VExpr.apps (.const vNameQuotMk [u]) [α, r, a])
              (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
            isDefEqCastB_apps_congr_arg hcl happ hcur (pre := [α]) (suf := [a])
              (.symm hrEq) (.trans (.symm hMkCongr2) hMkCongr2)
          have hMajToMk : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
              (VExpr.apps (.const vNameQuotMk [u]) [α, r, a])
              (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
            .trans hMajEqQ (.trans hMkCongr1 (.trans hMkCongr2 hMkCongr3))
          have hHaT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.app h a)
              (.app β (VExpr.apps (.const vNameQuotMk [u]) [α, r, a])) := by
            have h1 := IsDefEqCastB.appDF hhT ha
            have hL0 : ∀ e : VExpr, (e.liftN 1 0).inst a 0 = e := fun e => by
              simpa [VExpr.liftN_zero] using vExpr_inst_liftN_succ e a 0 0
            simpa [HasTypeCastB, VExpr.inst, VExpr.inst_apps, VExpr.liftN_zero, hL0] using h1
          have hBetaEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
              (.app β maj) (.app β (VExpr.apps (.const vNameQuotMk [u]) [α, r, a])) (.sort .zero) :=
            .appDF hβT hMajToMk
          have hHaAtMaj : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.app h a)
              (.app β maj) := .defeq (by simpa [VLevel.eval] using hIB.1) (.symm hBetaEq) hHaT
          have hProp : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.app β maj)
              (.sort .zero) := .appDF hβT hMajTy
          exact .defeq_cast (.proofIrrel hProp hIndTy hHaAtMaj) hT

/-- **`CtxWfCastB`-guarded Field 13 (`k_target_rule_linked_wf_of_wf`):**
accepts ANY `WFStd3CastB InBound budSubW budW env oc` (including `wfStd3CastB7_to_wfStd3CastB8`).
-/
theorem k_target_rule_linked_wf_of_wf {InBound budSubW budW bud env oc lkenv v}
    (hIB : InBoundWf InBound) (hwfW : WFStd3CastB InBound budSubW budW env oc)
    (happ : DefEqsAppInvCastB InBound bud env oc) (hConst : DefEqsConstInvB bud env)
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv)
    (hSpine : WhnfRecSpineMetaCastBWf InBound bud env oc lkenv v)
    {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq}
    (hFind : lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal))
    (hLink : ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hNP : decl.numParams = ivVal.numParams)
    (hAllDF : ∀ d ∈ decl.allDefEqs, env.defeqs d)
    (hK : decl.kDefEq? = some df) :
    ∃ ctorNm, ivVal.ctors = [ctorNm] ∧
      ∀ {lps : List LkName} {Δ : VLCtx} {us : List LkLevel} {us' : List VLevel}
        {argVs : List VExpr} {w : VLevel},
        CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
        lkLevelsToVLevels lps us = some us' →
        InBound (w.eval v) →
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort w) →
        ivVal.numParams ≤ argVs.length ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort .zero) ∧
        ∃ T, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const (lkNameToVName ctorNm) us') (argVs.take ivVal.numParams)) T := by
  have hcl := hwfW.closed
  have hcur := @hwfW.curIdx_lt
  obtain ⟨it, hts, hItNm⟩ := hLink
  obtain ⟨decl0, d0, hd0, _, hIvNm, hIvP, _, _, hCtLen, _, _, _, hIndC0, hRecC0, hIndBud0,
    hCtorInfo0⟩ := hRecWf.induct_corr hFind
  have hdf : env.defeqs df := hAllDF df (by simp [VInductDecl.allDefEqs, hK])
  obtain ⟨hLvlZero, _, c0, hcs0, hF0⟩ :=
    kDefEq_forces_decl0_k hwfW hts (hItNm.trans hIvNm) (hNP.trans hIvP) hK hdf hIndC0 hRecC0
  have hIvCtLen : ivVal.ctors.length = 1 := by rw [hCtLen, hcs0]; rfl
  cases hIvCs : ivVal.ctors with
  | nil => rw [hIvCs] at hIvCtLen; cases hIvCtLen
  | cons ctorNm rest =>
    cases rest with
    | cons _ _ => rw [hIvCs] at hIvCtLen; cases hIvCtLen
    | nil =>
      obtain ⟨cv0, _, hCtorNmEq, _, _, _, hCtorConst⟩ :=
        hCtorInfo0 0 (by simp [hcs0]) (by simp [hIvCs])
      simp only [hIvCs, List.getElem_cons_zero] at hCtorNmEq
      simp only [hcs0, List.getElem_cons_zero] at hCtorNmEq hCtorConst
      refine ⟨ctorNm, rfl, fun {lps Δ us us' argVs w} hWf hus _ hT => ?_⟩
      let it0 := decl0.types[d0]'hd0
      rw [hIvNm] at hT
      obtain ⟨_, hHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hT
      obtain ⟨ici, hici, hUsLen0, hOkInd⟩ := isDefEqCastB_const_inv hConst hHdT
      rw [hIndC0] at hici; injection hici with hiciEq; subst hiciEq
      have hUsLen : us'.length = decl0.uvars := hUsLen0
      have hUsWf : ∀ l ∈ us', l.WF lps.length := (lkLevelsToVLevels_wf hus).2
      have hIndConstT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (.const it0.name us') ((decl0.indTypeExpr it0).instL us') :=
        .constDF hIndC0 hUsLen hUsLen hUsWf hUsWf (VLevel.listEquiv_refl _) hOkInd
      unfold VInductDecl.indTypeExpr at hIndConstT; rw [vExpr_foralls_instL] at hIndConstT
      have hArgLen : argVs.length = decl0.numParams + it0.indices.length := by
        by_cases heq : argVs.length = decl0.numParams + it0.indices.length
        · exact heq
        · exfalso
          rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
          · have hlt' :
                argVs.length < ((decl0.params ++ it0.indices).map (·.instL us')).length := by
              simp only [List.length_map, List.length_append]
              unfold VInductDecl.numParams at hlt; omega
            obtain ⟨D', R', hPiT⟩ := isDefEqCastB_peel_foralls_lt_of_piDomWf hcl happ hcur
              hSpine.pi_dom_transfer hWf hlt' hIndConstT hT
            exact hSpine.pi_sort_disj hWf hPiT hT
          · have hsp : argVs = argVs.take (decl0.numParams + it0.indices.length) ++
                argVs.drop (decl0.numParams + it0.indices.length) :=
              (List.take_append_drop _ _).symm
            cases hdrop : argVs.drop (decl0.numParams + it0.indices.length) with
            | nil => have := congrArg List.length hdrop; simp at this; omega
            | cons a0 rest0 =>
              rw [hsp, hdrop, VExpr.apps_append] at hT
              obtain ⟨_, hApp0⟩ := isDefEqCastB_apps_head_inv hcl happ hcur
                (f := .app (VExpr.apps (.const it0.name us')
                  (argVs.take (decl0.numParams + it0.indices.length))) a0) (args := rest0) hT
              obtain ⟨D', R', hPiT, _⟩ := isDefEqCastB_app_inv hcl happ hcur hApp0
              have hltTk : (argVs.take (decl0.numParams + it0.indices.length)).length =
                  ((decl0.params ++ it0.indices).map (·.instL us')).length := by
                simp only [List.length_take, List.length_map, List.length_append]
                unfold VInductDecl.numParams at hgt ⊢; omega
              obtain ⟨_, hSortRet⟩ := isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur
                hSpine.pi_dom_transfer hWf hltTk hIndConstT hPiT
              rw [VExpr.instL, vExpr_instList_sort] at hSortRet
              exact hSpine.pi_sort_disj hWf hPiT hSortRet
      have hLenTele : argVs.length = ((decl0.params ++ it0.indices).map (·.instL us')).length := by
        simp only [List.length_map, List.length_append]
        unfold VInductDecl.numParams at hArgLen; omega
      obtain ⟨hTT, hRet⟩ := isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur
        hSpine.pi_dom_transfer hWf hLenTele hIndConstT hT
      rw [VExpr.instL, vExpr_instList_sort] at hRet
      have hLvlZ : (decl0.level.inst us').IsZero := VLevel.isZero_inst hLvlZero us'
      have hLvlWf : (decl0.level.inst us').WF lps.length := VLevel.inst_wf decl0.level hUsWf
      have hSortEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (.sort (decl0.level.inst us')) (.sort .zero) (.sort (.succ (decl0.level.inst us'))) :=
        .sortDF hLvlWf trivial hLvlZ (by
          have : (decl0.level.inst us').eval v = 0 := hLvlZ v
          simp [this, hIB.2.1])
      have hAtZero : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const it0.name us') argVs) (.sort .zero) :=
        .defeq (by
          have : (decl0.level.inst us').eval v = 0 := hLvlZ v
          simp [VLevel.eval, this, hIB.2.1]) hSortEq hRet
      have hOkCtor : bud.okConst c0.name (us'.map (VLevel.eval v)) :=
        hIndBud0.1 it0 (List.getElem_mem hd0) c0 (by rw [hcs0]; exact List.mem_cons_self) _ hOkInd
      have hCtorConstT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (.const c0.name us') ((decl0.ctorTypeExpr it0 c0).instL us') :=
        .constDF hCtorConst hUsLen hUsLen hUsWf hUsWf (VLevel.listEquiv_refl _) hOkCtor
      unfold VInductDecl.ctorTypeExpr at hCtorConstT
      rw [hF0, List.append_nil, vExpr_foralls_instL] at hCtorConstT
      have hTTPs : TeleTypedCastB InBound bud env oc lps.length v Δ.toVCtx
          (decl0.params.map (·.instL us')) (argVs.take decl0.numParams) := by
        obtain ⟨_, hGet⟩ := teleTyped_iff_getElem.mp hTT
        refine teleTyped_iff_getElem.mpr ⟨by
          simp only [List.length_take, List.length_map]
          unfold VInductDecl.numParams at hArgLen ⊢; omega, fun i hi => ?_⟩
        have hi2 : i < ((decl0.params ++ it0.indices).map (·.instL us')).length := by
          simp only [List.length_map, List.length_append] at hi ⊢; omega
        have h0 := hGet i hi2
        have hArgE : (argVs.take decl0.numParams)[i]'(by
            simp only [List.length_take]; simp only [List.length_map] at hi
            unfold VInductDecl.numParams at hArgLen ⊢; omega) =
            argVs[i]'(by rw [hLenTele]; exact hi2) := by simp
        have hTkE : (argVs.take decl0.numParams).take i = argVs.take i := by
          rw [List.take_take]; simp only [List.length_map] at hi
          congr 1; unfold VInductDecl.numParams; omega
        have hElE : (decl0.params.map (·.instL us'))[i]'hi =
            ((decl0.params ++ it0.indices).map (·.instL us'))[i]'hi2 := by
          simp only [List.getElem_map]
          have hltP : i < decl0.params.length := by simpa using hi
          rw [List.getElem_append_left hltP]
        rw [hArgE, hTkE, hElE]; exact h0
      exact ⟨by omega, hIvNm.symm ▸ hAtZero, _,
        by rw [hIvP, hCtorNmEq]; exact isDefEqCastB_apps_of_teleTyped hTTPs hCtorConstT⟩

/-- **`CtxWfCastB`-guarded Field 15 (`eta_struct_rule_linked_wf_of_wf`):**
accepts ANY `WFStd3CastB InBound budSubW budW env oc` (including `wfStd3CastB7_to_wfStd3CastB8`).
-/
theorem eta_struct_rule_linked_wf_of_wf {InBound budSubW budW bud env oc lkenv v}
    (hwfW : WFStd3CastB InBound budSubW budW env oc)
    (happ : DefEqsAppInvCastB InBound bud env oc) (hConst : DefEqsConstInvB bud env)
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv) (hEtaBud : BudEtaSynced bud env)
    (hSpine : WhnfRecSpineMetaCastBWf InBound bud env oc lkenv v)
    {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq}
    (hFind : lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal))
    (hLink : ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hAllDF : ∀ d ∈ decl.allDefEqs, env.defeqs d)
    (hEta : decl.structEtaDefEq? = some df) :
    ∃ (ctorNm : LkName) (cv : LkConstructorVal),
      ivVal.ctors = [ctorNm] ∧
      lkenv.find? ctorNm = some (.ctorInfo cv) ∧
      cv.induct = ivVal.toConstantVal.name ∧
      cv.numParams = ivVal.numParams ∧
      cv.numFields < 2 ^ 63 ∧
      ∀ {lps : List LkName} {Δ : VLCtx} {us : List LkLevel} {us' : List VLevel}
        {argVs : List VExpr} {eE : LkExpr} {e' : VExpr},
        CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
        lkLevelsToVLevels lps us = some us' →
        TrExprCohSub InBound bud env oc lkenv lps v Δ eE →
        TrExprS env lkenv lps Δ eE e' →
        (∃ w, InBound (w.eval v) ∧ HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort w)) →
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e'
          (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) →
        cv.numParams ≤ argVs.length ∧
        ∃ (fieldVs : List VExpr) (hlenF : fieldVs.length = cv.numFields),
          (∀ (i : Nat) (hi : i < cv.numFields),
            TrExprS env lkenv lps Δ (.proj ivVal.toConstantVal.name i eE)
              (fieldVs[i]'(hlenF.symm ▸ hi)) ∧
            ∀ e1' e2' eTy1 eTy2 p1 p2 pTy1 pTy2,
              TrExprS env lkenv lps Δ eE e1' → TrExprS env lkenv lps Δ eE e2' →
              TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e1' eTy1 p1 pTy1 →
              TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e2' eTy2 p2 pTy2 →
              TrProjCohB InBound bud env oc lps.length v Δ.toVCtx Δ.toVCtx
                ivVal.toConstantVal.name i e1' e2' eTy1 p1 p2 pTy1 pTy2) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e'
            (VExpr.apps (.const (lkNameToVName ctorNm) us')
              (argVs.take cv.numParams ++ fieldVs))
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) := by
  have hcl := hwfW.closed
  have hcur := @hwfW.curIdx_lt
  obtain ⟨it, hts, hItNm⟩ := hLink
  obtain ⟨decl0, d0, hd0, _, hIvNm, hIvP, _, _, hCtLen, _, _, _, hIndC0, hRecC0, _,
    hCtorInfo0⟩ := hRecWf.induct_corr hFind
  have hdf : env.defeqs df := hAllDF df (by simp [VInductDecl.allDefEqs, hEta])
  have hCtor0All : ∀ c ∈ (decl0.types[d0]'hd0).ctors,
      env.constants c.name = some ⟨decl0.uvars, decl0.ctorTypeExpr (decl0.types[d0]'hd0) c⟩ := by
    intro c hc
    obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨_, _, _, _, _, _, hcc⟩ := hCtorInfo0 ci hci (by omega)
    exact hcc
  obtain ⟨decl', it', c', c0, hts', hcs', hNRS', hLE', hEta', hall', ⟨_, _, hdwf'⟩, hItNm',
    _, hP'eq, hIdxNil', _, hcs0, hCNmEq, hFLenEq, hIndC', _⟩ :=
    structEtaDefEq_forces_decl0_eta hwfW hts (hItNm.trans hIvNm) hEta hdf hIndC0 hRecC0 hCtor0All
  have hIvCtLen : ivVal.ctors.length = 1 := by rw [hCtLen, hcs0]; rfl
  cases hIvCs : ivVal.ctors with
  | nil => rw [hIvCs] at hIvCtLen; cases hIvCtLen
  | cons ctorNm rest =>
    cases rest with
    | cons _ _ => rw [hIvCs] at hIvCtLen; cases hIvCtLen
    | nil =>
      obtain ⟨cv, hFindCv, hCvNmEq, hCvInd, hCvP, hCvF, _⟩ :=
        hCtorInfo0 0 (by simp [hcs0]) (by simp [hIvCs])
      simp only [hIvCs, List.getElem_cons_zero] at hFindCv hCvNmEq
      simp only [hcs0, List.getElem_cons_zero] at hCvNmEq hCvF
      have hCvFLt : cv.numFields < 2 ^ 63 := hRecWf.ctor_nfields_lt hFindCv
      refine ⟨ctorNm, cv, rfl, hFindCv, hCvInd, hCvP.trans hIvP.symm, hCvFLt, ?_⟩
      intro lps Δ us us' argVs eE e' hWf hus hCoh hTr hTyEx hET
      obtain ⟨w, hBw, hTyWf⟩ := hTyEx
      have hItEqIv : it'.name = lkNameToVName ivVal.toConstantVal.name := hItNm'.trans hIvNm.symm
      rw [← hItEqIv] at hTyWf hET
      obtain ⟨_, hHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hTyWf
      obtain ⟨ici, hici, hUsLen0, hOkInd⟩ := isDefEqCastB_const_inv hConst hHdT
      rw [hIndC'] at hici; injection hici with hiciEq; subst hiciEq
      have hUsLen : us'.length = decl'.uvars := hUsLen0
      have hUsWf : ∀ l ∈ us', l.WF lps.length := (lkLevelsToVLevels_wf hus).2
      have hIndConstT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (.const it'.name us') ((decl'.indTypeExpr it').instL us') :=
        .constDF hIndC' hUsLen hUsLen hUsWf hUsWf (VLevel.listEquiv_refl _) hOkInd
      unfold VInductDecl.indTypeExpr at hIndConstT
      rw [hIdxNil', List.append_nil, vExpr_foralls_instL] at hIndConstT
      have hArgLen : argVs.length = decl'.numParams := by
        by_cases heq : argVs.length = decl'.numParams
        · exact heq
        · exfalso
          rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
          · obtain ⟨D', R', hPiT⟩ := isDefEqCastB_peel_foralls_lt_of_piDomWf hcl happ hcur
              hSpine.pi_dom_transfer hWf (by simp [VInductDecl.numParams] at hlt ⊢; exact hlt)
              hIndConstT hTyWf
            exact hSpine.pi_sort_disj hWf hPiT hTyWf
          · have hsp : argVs = argVs.take decl'.numParams ++ argVs.drop decl'.numParams :=
              (List.take_append_drop _ _).symm
            cases hdrop : argVs.drop decl'.numParams with
            | nil => have := congrArg List.length hdrop; simp at this; omega
            | cons a0 rest0 =>
              rw [hsp, hdrop, VExpr.apps_append] at hTyWf
              obtain ⟨_, hApp0⟩ := isDefEqCastB_apps_head_inv hcl happ hcur
                (f := .app (VExpr.apps (.const it'.name us') (argVs.take decl'.numParams)) a0)
                (args := rest0) hTyWf
              obtain ⟨D', R', hPiT, _⟩ := isDefEqCastB_app_inv hcl happ hcur hApp0
              obtain ⟨_, hSortRet⟩ := isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur
                hSpine.pi_dom_transfer hWf (by
                  simp only [List.length_take, List.length_map]
                  unfold VInductDecl.numParams at hgt ⊢; omega) hIndConstT hPiT
              rw [VExpr.instL, vExpr_instList_sort] at hSortRet
              exact hSpine.pi_sort_disj hWf hPiT hSortRet
      obtain ⟨hTTPs, _⟩ := isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur
        hSpine.pi_dom_transfer hWf (by simp [VInductDecl.numParams, hArgLen]) hIndConstT hTyWf
      have hArgLen' : argVs.length = decl'.params.length := hArgLen
      have hCvPeq : cv.numParams = decl'.numParams := by omega
      have hCvFeq : cv.numFields = c'.fields.length := by omega
      have hOkEta : bud.okDefEq df (us'.map (VLevel.eval v)) :=
        hEtaBud decl' it' df _ hts' hEta' hdf hOkInd
      have hExtra : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (df.lhs.instL us') (df.rhs.instL us') (df.type.instL us') := by
        have huv : df.uvars = decl'.uvars := by
          unfold VInductDecl.structEtaDefEq? at hEta'
          simp [hNRS', hLE', hts', hcs'] at hEta'; rw [← hEta']
        exact .extra hdf (hUsLen.trans huv.symm) hUsWf hOkEta
      let indApp0 := VExpr.apps (.const it'.name decl'.indLvls) (VExpr.bvars decl'.numParams 0)
      let etaTele := (decl'.params ++ [indApp0]).map (·.instL us')
      have hLvSelf : decl'.indLvls.map (VLevel.inst us') = us' := by
        unfold VInductDecl.indLvls; rw [← hUsLen]; exact params_map_inst_eq_self
      have hTTEta : TeleTypedCastB InBound bud env oc lps.length v Δ.toVCtx
          etaTele (argVs ++ [e']) := by
        obtain ⟨_, hGetPs⟩ := teleTyped_iff_getElem.mp hTTPs
        refine teleTyped_iff_getElem.mpr ⟨by
          simp only [etaTele, List.length_append, List.length_map, List.length_cons,
            List.length_nil]; omega, fun i hi => ?_⟩
        by_cases hlt : i < decl'.numParams
        · have hlt' : i < decl'.params.length := hlt
          have h0 := hGetPs i (by simp only [List.length_map]; omega)
          have hArgE : (argVs ++ [e'])[i]'(by simp only [List.length_append]; omega) =
              argVs[i]'(by omega) := List.getElem_append_left (by omega)
          have hTkE : (argVs ++ [e']).take i = argVs.take i :=
            List.take_append_of_le_length (by omega)
          have hElE : etaTele[i]'hi = (decl'.params.map (·.instL us'))[i]'(by
              simp only [List.length_map]; omega) := by
            simp only [etaTele, List.getElem_map]
            rw [List.getElem_append_left hlt']
          rw [hArgE, hTkE, hElE]; exact h0
        · have hiEq : i = decl'.numParams := by
            simp only [etaTele, List.length_map, List.length_append, List.length_cons,
              List.length_nil] at hi
            unfold VInductDecl.numParams at hlt ⊢; omega
          subst hiEq
          have hArgE : (argVs ++ [e'])[decl'.numParams]'(by simp [hArgLen]) = e' := by
            rw [List.getElem_append_right (by omega)]; simp [hArgLen]
          have hTkE : (argVs ++ [e']).take decl'.numParams = argVs := by
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have hElE : etaTele[decl'.numParams]'hi = indApp0.instL us' := by
            simp only [etaTele, List.getElem_map]
            rw [List.getElem_append_right (by unfold VInductDecl.numParams; omega)]
            simp [VInductDecl.numParams]
          rw [hArgE, hTkE, hElE]
          have hIndInst : (indApp0.instL us').instList argVs =
              VExpr.apps (.const it'.name us') argVs := by
            simp only [indApp0, VExpr.instL_apps, VExpr.instL, vExpr_instList_apps,
              vExpr_instList_const, vExpr_bvars_instL_wr, hLvSelf]
            rw [vExpr_bvars_map_instList _ _ _ (by omega)]
            rw [show argVs.length - 0 - decl'.numParams = 0 by omega, List.drop_zero,
              List.take_of_length_le (by omega)]
          rw [hIndInst]; exact hET
      have hDfEq : df = ⟨decl'.uvars, VExpr.lams (decl'.params ++ [indApp0]) (.bvar 0),
          VExpr.lams (decl'.params ++ [indApp0])
            (VExpr.apps (.const c'.name decl'.indLvls)
              (VExpr.bvars decl'.numParams 1 ++
                mkStructProjs it'.name c'.fields c'.fieldSorts (VExpr.bvars decl'.numParams 1)
                  decl'.indLvls (.bvar 0) c'.fields.length)),
          VExpr.foralls (decl'.params ++ [indApp0])
            (VExpr.apps (.const it'.name decl'.indLvls) (VExpr.bvars decl'.numParams 1))⟩ := by
        unfold VInductDecl.structEtaDefEq? at hEta'
        simp only [hNRS', hLE', Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hts', hcs'] at hEta'
        injection hEta' with h; exact h.symm
      have hExtraF : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (df.lhs.instL us') (df.rhs.instL us')
          (VExpr.foralls etaTele
            ((VExpr.apps (.const it'.name decl'.indLvls)
              (VExpr.bvars decl'.numParams 1)).instL us')) := by
        have hTy : df.type.instL us' = VExpr.foralls etaTele
            ((VExpr.apps (.const it'.name decl'.indLvls)
              (VExpr.bvars decl'.numParams 1)).instL us') := by
          rw [hDfEq]; exact vExpr_foralls_instL us' _ _
        rwa [hTy] at hExtra
      have hExtraApp := isDefEqCastB_apps_of_teleTyped hTTEta hExtraF
      have hLhsEq : df.lhs.instL us' = VExpr.lams etaTele (.bvar 0) := by
        rw [hDfEq]; exact vExpr_lams_instL us' _ _
      have hRhsEq : df.rhs.instL us' = VExpr.lams etaTele
          ((VExpr.apps (.const c'.name decl'.indLvls)
            (VExpr.bvars decl'.numParams 1 ++
              mkStructProjs it'.name c'.fields c'.fieldSorts (VExpr.bvars decl'.numParams 1)
                decl'.indLvls (.bvar 0) c'.fields.length)).instL us') := by
        rw [hDfEq]; exact vExpr_lams_instL us' _ _
      have hLenEta : (argVs ++ [e']).length = etaTele.length := hTTEta.length_eq
      have hBetaL := isDefEqCastB_beta_lams_of_lamInv_piDomWf hcl happ hcur hSpine.lam_inv
        hSpine.pi_dom_transfer hWf hLenEta
        (hLhsEq ▸ IsDefEqCastB.trans hExtraApp (.symm hExtraApp))
      have hBetaR := isDefEqCastB_beta_lams_of_lamInv_piDomWf hcl happ hcur hSpine.lam_inv
        hSpine.pi_dom_transfer hWf hLenEta
        (hRhsEq ▸ IsDefEqCastB.trans (.symm hExtraApp) hExtraApp)
      have hSimpL : (VExpr.bvar 0).instList (argVs ++ [e']) = e' := by
        rw [vExpr_instList_bvar_lt _ _ (by simp)]
        simp [List.getElem_append_right (Nat.le_refl _)]
      let fieldVs := mkStructProjs it'.name c'.fields c'.fieldSorts argVs us' e' c'.fields.length
      have hSimpR : ((VExpr.apps (.const c'.name decl'.indLvls)
          (VExpr.bvars decl'.numParams 1 ++
            mkStructProjs it'.name c'.fields c'.fieldSorts (VExpr.bvars decl'.numParams 1)
              decl'.indLvls (.bvar 0) c'.fields.length)).instL us').instList (argVs ++ [e']) =
          VExpr.apps (.const c'.name us') (argVs ++ fieldVs) := by
        rw [VExpr.instL_apps, VExpr.instL, List.map_append, vExpr_bvars_instL_wr,
          mkStructProjs_instL, vExpr_bvars_instL_wr, hLvSelf]
        simp only [VExpr.instL]
        rw [vExpr_instList_apps, vExpr_instList_const, List.map_append]
        have hbP : (VExpr.bvars decl'.numParams 1).map (·.instList (argVs ++ [e'])) = argVs := by
          rw [vExpr_bvars_map_instList _ _ _ (by simp [hArgLen]; omega)]
          rw [show (argVs ++ [e']).length - 1 - decl'.numParams = 0 by simp [hArgLen],
            List.drop_zero, List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega)]
        have hclF := ctorFields_closedN hdwf' (by rw [hts']; exact List.mem_cons_self)
          (by rw [hcs']; exact List.mem_cons_self)
        rw [mkStructProjs_instList _ _ _ _ hclF (Nat.le_refl _) _ _ _
          (VExpr.bvars_length decl'.numParams 1), hbP, hSimpL]
      rw [hSimpL, ← hLhsEq] at hBetaL
      rw [hSimpR, ← hRhsEq] at hBetaR
      have hRed := IsDefEqCastB.trans (.symm hBetaL) (.trans hExtraApp hBetaR)
      have hRedCast : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          e' (VExpr.apps (.const (lkNameToVName ctorNm) us')
            (argVs.take cv.numParams ++ fieldVs))
          (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) := by
        have hTkAll : argVs.take cv.numParams = argVs := List.take_of_length_le (by omega)
        have hCtorNm' : lkNameToVName ctorNm = c'.name := hCvNmEq.trans hCNmEq.symm
        rw [hTkAll, hCtorNm', ← hItEqIv]
        exact .defeq_cast hRed hET
      have hBridge := hSpine.eta_trProj_bridge hWf hFind hts' hItEqIv hcs' hNRS' hLE' hIvCs hFindCv
        hus (by omega) hCoh hTr ⟨w, hBw, hItEqIv ▸ hTyWf⟩ (hItEqIv ▸ hET)
      have hlenF : fieldVs.length = cv.numFields := by
        rw [mkStructProjs_length]; omega
      exact ⟨by omega, fieldVs, hlenF, fun i hi => hBridge i (by omega), hRedCast⟩

/-- **`CtxWfCastB`-guarded Field 16 (`induct_iota_sound_wf_of_wf`):**
pure CIC discharge directly from `induct_iota_core_wf` + `WhnfRecSpineMetaCastBWf`! -/
theorem induct_iota_sound_wf_of_wf {InBound bud env oc lkenv v}
    (hcl : env.Closed) (hmE : TcCastMeta InBound bud env oc lkenv)
    (happ : DefEqsAppInvCastB InBound bud env oc) (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv)
    (hSpine : WhnfRecSpineMetaCastBWf InBound bud env oc lkenv v)
    {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
    {iv : LkInductiveVal} {rule : LkRecursorRule}
    {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
    {majUs' : List VLevel} {majArgVs : List VExpr} {Tmaj A : VExpr}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx)
    (hFindRec : lkenv.find? recNm = some (.recInfo rv))
    (_hFindInd : lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv))
    (hRule : rule ∈ rv.rules)
    (hUsLen : recUs.length = rv.toConstantVal.levelParams.length)
    (hRecUs : lkLevelsToVLevels lps recUs = some recUs')
    (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length)
    (_hnf : rule.nfields ≤ majArgVs.length)
    (hRecT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A)
    (hMajEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj)
      (VExpr.apps (.const (lkNameToVName rule.ctor) majUs') majArgVs) Tmaj) :
    ∃ rhs',
      TrExprS env lkenv lps Δ
        (rule.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs) rhs' ∧
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs)
        (VExpr.apps rhs'
          (recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors) ++
           majArgVs.drop (majArgVs.length - rule.nfields) ++
           recArgVs.drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1))) A := by
  obtain ⟨decl, d, hd, hRecNm, _, hP, hM, hN, hI, _, hDeclWf, hAllDF, hIndConst, hRecConst,
    hIndBud, hRules⟩ := hRecWf.rec_corr hFindRec
  obtain ⟨ci, hci, rhs0, hCtorNm, hNF, hCtorConst, hTr0, hRhsDefEq⟩ := hRules rule hRule
  let P := rv.numParams; let M := rv.numMotives; let N := rv.numMinors; let J := rv.numIndices
  let ps := recArgVs.take P
  let ms := (recArgVs.drop P).take M
  let mns := (recArgVs.drop (P + M)).take N
  let idxs := (recArgVs.drop (P + M + N)).take J
  let maj := recArgVs[P + M + N + J]'hmaj
  let extra := recArgVs.drop (P + M + N + J + 1)
  have hSplitCore : recArgVs.take (P + M + N + J + 1) = ps ++ ms ++ mns ++ idxs ++ [maj] := by
    apply List.ext_getElem (by simp [ps, ms, mns, idxs, P, M, N, J]; omega)
    intro k hk1 _
    simp only [List.length_take] at hk1
    rw [List.getElem_take]
    by_cases h1 : k < P
    · simp only [List.append_assoc]
      rw [List.getElem_append_left (by simp [ps]; omega)]; simp [ps]
    · by_cases h2 : k < P + M
      · simp only [List.append_assoc]
        rw [List.getElem_append_right (by simp [ps]; omega),
          List.getElem_append_left (by simp [ps, ms]; omega)]
        simp [ps, ms]; congr 1; omega
      · by_cases h3 : k < P + M + N
        · simp only [List.append_assoc]
          rw [List.getElem_append_right (by simp [ps]; omega),
            List.getElem_append_right (by simp [ps, ms]; omega),
            List.getElem_append_left (by simp [ps, ms, mns]; omega)]
          simp [ps, ms, mns]; congr 1; omega
        · by_cases h4 : k < P + M + N + J
          · simp only [List.append_assoc]
            rw [List.getElem_append_right (by simp [ps]; omega),
              List.getElem_append_right (by simp [ps, ms]; omega),
              List.getElem_append_right (by simp [ps, ms, mns]; omega),
              List.getElem_append_left (by simp [ps, ms, mns, idxs]; omega)]
            simp [ps, ms, mns, idxs]; congr 1; omega
          · have hkEq : k = P + M + N + J := by omega
            subst hkEq; simp only [List.append_assoc]
            rw [List.getElem_append_right (by simp [ps]; omega),
              List.getElem_append_right (by simp [ps, ms]; omega),
              List.getElem_append_right (by simp [ps, ms, mns]; omega),
              List.getElem_append_right (by simp [ps, ms, mns, idxs]; omega)]
            have hsub : P + M + N + J - ps.length - ms.length - mns.length - idxs.length = 0 := by
              simp [ps, ms, mns, idxs]; omega
            simp [hsub, maj]
  have hTake3 : recArgVs.take (P + M + N) = ps ++ ms ++ mns := by
    apply List.ext_getElem (by simp [ps, ms, mns, P, M, N]; omega)
    intro k hk1 _
    simp only [List.length_take] at hk1; rw [List.getElem_take]
    by_cases h1 : k < P
    · simp only [List.append_assoc]
      rw [List.getElem_append_left (by simp [ps]; omega)]; simp [ps]
    · by_cases h2 : k < P + M
      · simp only [List.append_assoc]
        rw [List.getElem_append_right (by simp [ps]; omega),
          List.getElem_append_left (by simp [ps, ms]; omega)]
        simp [ps, ms]; congr 1; omega
      · simp only [List.append_assoc]
        rw [List.getElem_append_right (by simp [ps]; omega),
          List.getElem_append_right (by simp [ps, ms]; omega)]
        simp [ps, ms, mns]; congr 1; omega
  have hFullSplit : recArgVs = (ps ++ ms ++ mns ++ idxs ++ [maj]) ++ extra := by
    rw [← hSplitCore]; exact (List.take_append_drop _ _).symm
  rw [hRecNm] at hRecT
  have hRecTSplit : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (VExpr.apps (.const (decl.types[d]'hd).name.mkRec recUs')
        (ps ++ ms ++ mns ++ idxs ++ [maj])) extra) A := by
    rw [← VExpr.apps_append, ← hFullSplit]; exact hRecT
  obtain ⟨A0, hCoreT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hRecTSplit
  obtain ⟨hMajLen, hIotaRed⟩ := induct_iota_core_wf hcl happ hConst hcur hSpine hWf hDeclWf hAllDF
    hIndConst hRecConst hCtorConst hIndBud
    (by simp [ps, P]; omega) (by simp [ms, P, M]; omega)
    (by simp [mns, P, M, N]; omega) (by simp [idxs, P, M, N, J]; omega)
    hCoreT (hCtorNm ▸ hMajEq)
  have hRuleT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps ((decl.mkRecRule (decl.minorIdxOf d ci)
        ((decl.types[d]'hd).ctors[ci]'hci)).rhs.instL recUs')
        (ps ++ ms ++ mns ++ majArgVs.drop decl.numParams)) A0 :=
    .trans (.symm hIotaRed) hIotaRed
  obtain ⟨Trhs, hRhsHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hRuleT
  obtain ⟨_, hRecHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hCoreT
  obtain ⟨rci, hrci, hRecUsLen0, _⟩ := isDefEqCastB_const_inv hConst hRecHdT
  rw [hRecConst] at hrci; injection hrci with hrciEq; subst hrciEq
  have hRecUsLen : recUs'.length = decl.recUvars := hRecUsLen0
  have hRhsEq := hRhsDefEq lps v Δ.toVCtx recUs' Trhs hRecUsLen
    (lkLevelsToVLevels_wf hRecUs).2 hRhsHdT
  have hRhs0T : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (rhs0.instL recUs') Trhs :=
    .trans (.symm hRhsEq) hRhsEq
  obtain ⟨rhs', hTrInst, hRhs0ToPure⟩ := trExprS_noProjNoLet_instantiateLParamsPure hmE hConst
    hSpine.lam_inv hUsLen hRecUs (hRecWf.rec_rule_rhs_noProjNoLet hFindRec hRule) hTr0 hRhs0T
  have hCoreToRhs : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const (decl.types[d]'hd).name.mkRec recUs') (ps ++ ms ++ mns ++ idxs ++ [maj]))
      (VExpr.apps rhs' (ps ++ ms ++ mns ++ majArgVs.drop decl.numParams)) A0 :=
    .trans hIotaRed (isDefEqCastB_apps_congr_fn hcl happ hcur (.trans hRhsEq hRhs0ToPure) hRuleT)
  have hFullRed := isDefEqCastB_apps_congr_fn hcl happ hcur hCoreToRhs hRecTSplit
  have hDropEq : majArgVs.drop (majArgVs.length - rule.nfields) = majArgVs.drop decl.numParams := by
    congr 1; omega
  have hTake3' : recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors) = ps ++ ms ++ mns :=
    hTake3
  refine ⟨rhs', hTrInst, ?_⟩
  rw [hRecNm, hTake3', hDropEq, hFullSplit, VExpr.apps_append]
  have hDrop4 : ((ps ++ ms ++ mns ++ idxs ++ [maj]) ++ extra).drop
      (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) = extra := by
    rw [List.drop_append_of_le_length (by simp [ps, ms, mns, idxs, P, M, N, J]; omega)]
    rw [List.drop_of_length_le (by simp [ps, ms, mns, idxs, P, M, N, J]; omega), List.nil_append]
  rw [hDrop4]
  simpa [VExpr.apps_append, List.append_assoc] using hFullRed

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 rec_major_sort_bound_wf_of_wf
#assert_std3 proj_red_sound_wf_of_wf
#assert_std3 quot_lift_red_sound_wf_of_wf
#assert_std3 quot_ind_red_sound_wf_of_wf
#assert_std3 k_target_rule_linked_wf_of_wf
#assert_std3 eta_struct_rule_linked_wf_of_wf
#assert_std3 induct_iota_sound_wf_of_wf

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfRules
