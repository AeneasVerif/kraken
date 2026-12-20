/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.WnfTactics
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaProj
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Struct-Eta `DefEq`, `WhnfRec` & Upgraded `SfMetaStructEtaWfMetaBundle`
(`SingleFile/UnivMetaStructEtaCore`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Deliverable-2 discharge of
`TcDefEqStructCastBMetaCoreWf` (`8/8` fields + `TcCastMeta`) and
`eta_struct_rule_nonRec1Field_wf` WITH **`hasEta = true`** (ZERO `hasEta = false`, ZERO
`NoMultiFieldStruct`, ZERO `NoZeroIndexOneCtor`, ZERO `hKLink`, ZERO `hNoEtaEnv`!), plus the
`TcDefEqStructCastBMetaWf` (`11/11` fields) and `SfUnifiedCicMetaNoStrLit` structures and
`SfMetaStructEtaWfMetaBundle`:

1. **Struct-Eta Laws (`hasEta = true`):**
   - `unit_like_struct_sound_of_nonUnit_nat`: `0`-CR, `0`-`CtxWf` verbatim `unit_like_struct_sound`
     for `String` / `ByteArray` via `nat_not_unitLike_of_dEnvModel_oc`;
   - `unit_like_struct_sound_general_of_structEta`: `0`-CR, `0`-`CtxWf` general positive
     `IsUnitLikeCastB` proof for ANY 0-param 1-field non-rec `Sort 1` struct whose field IS
     `IsUnitLikeCastB`;
   - `ctor_field_tele_of_nonRec1Field`: `0`-CR, `0`-`CtxWf` verbatim `ctor_field_tele` for 0-param
     1-field non-rec `Sort 1` structs (`String`, `ByteArray`, etc.);
   - `hasEta_ctor_arity_bound_of_dStructDepth0`: `hasEta_ctor_arity_bound` via `DepthModel`
     `H.rawPi` domain-uniqueness + `DStructDepth0` (takes `PiDomTransferCastBWf` + `CtxWfCastB`).
2. **Full `8/8` `TcDefEqStructCastBMetaCoreWf` Discharge & `11/11` `TcDefEqStructCastBMetaWf`:**
   - Discharges `TcDefEqStructCastBMetaCoreWf` (`tcDefEqStructCastBMetaCoreWf_of_nonRec1Field`:
     `struct_eta_defeq`, `struct_eta_proj_typed`, `hasEta_ctor_arity_bound`,
     `unit_like_struct_sound`, `ctor_field_tele`, `tr_expr_coh` via 10-ctor `.letE`-free
     `trExprS_defeq_coh_noLet_wf` incl. `.proj` via `TcDeltaCastMetaWf.proj_congr`, plus
     `castMeta`), and defines the `11/11` structure `TcDefEqStructCastBMetaWf` extending it with
     `tr_ctxConv_head`, `strengthen_lc`, and `pi_spine_bound`.
3. **LIVE Positive `eta_struct_rule_nonRec1Field_wf`:**
   - Directly proves `e' ≡ C (mkStructProj ... e' 0) : I` + `TrExprS ... (.proj I 0 eE)` +
     `TrProjCastBCohWf` compatibility (at ANY `InBound`, incl. `Sort 0..8`!).
4. **`SfUnifiedCicMetaNoStrLit` & `SfMetaStructEtaWfMetaBundle`:**
   - General-`oc` replacement of `SfMetaIndWfMetaBundle` dropping ALL 6 legacy restrictions
     (`oc = False`, `NoMultiFieldStruct`, `NoZeroIndexOneCtor`, `hnoEta`, `hNoEtaEnv`, `hKLink`),
     with exported projections `to_deltaMetaWf` (`TcDeltaCastMetaWf`), `to_envProjMetaWf`
     (`TcEnvProjCastBMetaWf`), `to_structMetaCoreWf` (`TcDefEqStructCastBMetaCoreWf`),
     `to_trProjCastBCohWf` (`TrProjCastBCohWf`), and `to_pi_spine_bound` (`PiSpineBoundCastB`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore

open scoped LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (hasTypeCastB_lift_closed0
  isDefEqCastB_lift_closed0 isDefEqCastB_mono_u)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase (stripPiN)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicInfer
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaProj

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaStructEtaCore leaked arch imports: {arch.toList}"

private theorem trExprS_foldl_app_inv_sc {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} :
    ∀ (args : List LkExpr) (fn : LkExpr) {e' : VExpr},
      TrExprS env lkenv lps Δ (args.foldl .app fn) e' →
      ∃ (fn' : VExpr) (argVs : List VExpr),
        TrExprS env lkenv lps Δ fn fn' ∧
        argVs.length = args.length ∧
        e' = VExpr.apps fn' argVs
  | [], fn, e', htr => ⟨e', [], htr, rfl, rfl⟩
  | a :: rest, fn, e', htr => by
    simp only [List.foldl_cons] at htr
    obtain ⟨fa', restVs, hfa, hlen, rfl⟩ := trExprS_foldl_app_inv_sc rest (.app fn a) htr
    cases hfa with
    | @app _ _ _ f' a' hfn ha =>
      refine ⟨f', a' :: restVs, hfn, by simp [hlen], ?_⟩
      simp [VExpr.apps]

private theorem vExpr_instL_closed0_sc (ls : List VLevel) :
    ∀ {e : VExpr}, e.LevelWF 0 → e.instL ls = e := by
  have hl0 : ∀ {u : VLevel}, u.WF 0 → u.inst ls = u := by
    intro u; induction u with
    | zero => intro _; rfl
    | succ _ ih => intro h; exact congrArg VLevel.succ (ih h)
    | max _ _ ih1 ih2 => intro h; simp [VLevel.inst, ih1 h.1, ih2 h.2]
    | imax _ _ ih1 ih2 => intro h; simp [VLevel.inst, ih1 h.1, ih2 h.2]
    | param i => intro h; exact False.elim (Nat.not_lt_zero i h)
  intro e; induction e with
  | bvar _ => intro _; rfl
  | sort l => intro h; exact congrArg VExpr.sort (hl0 h)
  | const _ us =>
    intro h; simp only [VExpr.instL]; congr 1
    induction us with
    | nil => rfl
    | cons l rs ih =>
      simp only [List.map_cons, hl0 (h l List.mem_cons_self),
        ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    intro h; simp [VExpr.instL, ih1 h.1, ih2 h.2]

private theorem lkExpr_instantiatePure_nil_sc (e : LkExpr) (k : Nat) (b : Bool) :
    e.instantiatePure k [] b = e := by
  rw [LkExpr.instantiatePure.eq_def]; simp only [List.isEmpty_nil, ↓reduceIte]

private theorem lkExprNoProj_of_noLetProj_sc : ∀ (e : LkExpr), lkExprNoLetProj e → lkExprNoProj e
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .app f a, ⟨h1, h2⟩ => ⟨lkExprNoProj_of_noLetProj_sc f h1, lkExprNoProj_of_noLetProj_sc a h2⟩
  | .lam _ t b _, ⟨h1, h2⟩ =>
    ⟨lkExprNoProj_of_noLetProj_sc t h1, lkExprNoProj_of_noLetProj_sc b h2⟩
  | .forallE _ t b _, ⟨h1, h2⟩ =>
    ⟨lkExprNoProj_of_noLetProj_sc t h1, lkExprNoProj_of_noLetProj_sc b h2⟩
  | .mdata _ c, h => lkExprNoProj_of_noLetProj_sc c h
  | .letE _ _ _ _ _, h | .proj _ _ _, h => False.elim h

private theorem isNonRec1Field_F_hasType_sc {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {I C : VName} {F : VExpr}
    (hcl : env.Closed)
    (hcur : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx → curIdx < nf)
    (hSt : IsNonRec1FieldStructInEnv InBound bud env oc I C F)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} :
    HasTypeCastB InBound bud env oc U v Γ F (.sort (.succ .zero)) := by
  have hFInstL : F.instL [] = F := vExpr_instL_closed0_sc [] hSt.1.1
  have h0 : HasTypeCastB InBound bud env oc 0 v [] F (.sort (.succ .zero)) := by
    have h1 := isDefEqCastB_instL (U' := 0) (v := v) (ls := []) (by simp) hSt.2.2.2.2.2.2.2.2.1
    simpa [HasTypeCastB, VExpr.instL, VLevel.inst, hFInstL] using h1
  exact hasTypeCastB_lift_closed0 hcl hcur h0 trivial

public section

/-! ## 1. Unconditional `0`-CR Struct-Eta Laws (`hasEta = true`, `0` `CtxWf`!) -/

/-- Exact syntactic/semantic specification of `hasEta = true` 0-param 1-field non-recursive
`Sort 1` structs in `lkenv` (matching `String` and `ByteArray` in `bs_kissat`!). -/
@[expose] def AllEtaStructsNonRec1Field (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop :=
  ∀ {sn iv},
    lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = true →
    iv.hasProjections = true ∧ iv.isRec = false ∧ iv.numParams = 0 ∧ iv.numIndices = 0 ∧
    ∃ (cNm : LkName) (cv : LkConstructorVal) (F_lk : LkExpr) (F : VExpr),
      iv.ctors = [cNm] ∧
      lkenv.find? cNm = some (.ctorInfo cv) ∧
      cv.induct = sn ∧ cv.numParams = 0 ∧ cv.numFields = 1 ∧
      cv.toConstantVal.levelParams = [] ∧
      cv.toConstantVal.type = .forallE (lkStrName1 "a") F_lk (.const sn []) .default ∧
      lkExprLC F_lk ∧ lkExprNoLetProj F_lk ∧ lkExprLevelsReduced F_lk ∧
      (∀ lps Δ, TrExprS env lkenv lps Δ F_lk F) ∧
      IsNonRec1FieldStructInEnv InBound bud env oc (lkNameToVName sn) (lkNameToVName cNm) F

/-- **`CtxWfCastB`-Guarded `hasEta_ctor_arity_bound`** for arbitrary `hasEta = true` 0-param
1-field non-recursive `Sort 1` structs (`String`, `ByteArray`, etc.), proved cleanly from
`PiDomTransferCastBWf` + `structDepth0_inhab_not_pi_oc`! -/
theorem hasEta_ctor_arity_bound_of_dStructDepth0 {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hApp : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx → curIdx < nf)
    (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    (hPiTr : PiDomTransferCastBWf InBound bud env oc v)
    (hCtorIn : ∀ {mkNm cv iv}, lkenv.find? mkNm = some (.ctorInfo cv) →
      lkenv.find? cv.induct = some (.inductInfo iv) → mkNm ∈ iv.ctors)
    (hEta1 : AllEtaStructsNonRec1Field InBound bud env oc lkenv)
    (hDepth0 : ∀ {sn iv}, lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = true →
      DStructDepth0 H M (lkNameToVName sn))
    {lps : List LkName} {Δ : VLCtx} {ctorNm : LkName} {cv : LkConstructorVal}
    {ls : List LkLevel} {args : List LkExpr} {s' Ts : VExpr}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx)
    (hFindC : lkenv.find? ctorNm = some (.ctorInfo cv))
    (hEtaEx : ∃ iv, lkenv.find? cv.induct = some (.inductInfo iv) ∧ iv.hasEta = true)
    (hTr : TrExprS env lkenv lps Δ (args.foldl .app (.const ctorNm ls)) s')
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx s' Ts) :
    args.length ≤ cv.numParams + cv.numFields ∧ cv.numParams + cv.numFields < 2 ^ 64 := by
  obtain ⟨iv, hFindI, hEta⟩ := hEtaEx
  obtain ⟨_, _, _, _, cNm0, cv0, _, F, hCtors, hFindC0, hCvInd0, hCvNp0, hCvNf0, _, _, _, _, _, _,
    hSt⟩ := hEta1 hFindI hEta
  have hMem : ctorNm ∈ iv.ctors := hCtorIn hFindC hFindI
  rw [hCtors, List.mem_singleton] at hMem; subst hMem
  rw [hFindC0] at hFindC; injection hFindC with h1; injection h1 with hCvEq; subst hCvEq
  have hSD := hDepth0 hFindI hEta
  refine ⟨?_, by rw [hCvNp0, hCvNf0]; decide⟩
  obtain ⟨fn', argVs, hTrFn, hArgLen, rfl⟩ := trExprS_foldl_app_inv_sc args (.const ctorNm ls) hTr
  cases hTrFn with
  | @const _ _ _ us' _ =>
    rw [hCvNp0, hCvNf0, Nat.zero_add, ← hArgLen]
    cases argVs with
    | nil => exact Nat.zero_le 1
    | cons a0 rest =>
      cases rest with
      | nil => exact Nat.le_refl 1
      | cons a1 rest1 =>
        exfalso
        obtain ⟨_, hApp2⟩ := isDefEqCastB_apps_head_inv hcl hApp hcur
          (f := .app (.app (.const (lkNameToVName ctorNm) us') a0) a1) (args := rest1) hT
        obtain ⟨D1, R1, hCa0Pi, _⟩ := isDefEqCastB_app_inv hcl hApp hcur hApp2
        obtain ⟨D0, R0, hCPi, ha0D0⟩ := isDefEqCastB_app_inv hcl hApp hcur hCa0Pi
        obtain ⟨cci, hcci, hUsLen, _⟩ := isDefEqCastB_const_inv hConst hCPi
        rw [hSt.2.2.1] at hcci; injection hcci with hciEq; subst hciEq
        have husNil : us' = [] := List.eq_nil_of_length_eq_zero hUsLen
        subst husNil
        have hFInstL : F.instL [] = F := vExpr_instL_closed0_sc [] hSt.1.1
        have hCT0 : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (.const (lkNameToVName ctorNm) [])
            (.forallE F (.const (lkNameToVName cv0.induct) [])) := by
          simpa [HasTypeCastB, VExpr.instL, hFInstL] using
            IsDefEqCastB.constDF (InBound := InBound) (bud := bud) (oneCtor := oc)
              (U := lps.length) (v := v) (Γ := Δ.toVCtx) hSt.2.2.1 rfl rfl (by simp) (by simp)
              .nil hSt.2.2.2.2.2.1
        have ha0F : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a0 F :=
          hPiTr hWf hCPi hCT0 ha0D0
        have hCa0I : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (.app (.const (lkNameToVName ctorNm) []) a0)
            (.const (lkNameToVName cv0.induct) []) := by
          simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hCT0 ha0F
        exact structDepth0_inhab_not_pi_oc H hcl hM h1c hSD hCa0I hCa0Pi

/-- **Unconditional `0`-CR `unit_like_struct_sound` for Non-Unit `Nat`-Field Structs**
(`String`, `ByteArray`): proves VERBATIM `TcDefEqStructCastBMetaCore.unit_like_struct_sound`! -/
theorem unit_like_struct_sound_of_nonUnit_nat {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    (hcur : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx → curIdx < nf)
    (hNat : StdNatPreludeOk bud env) (hNatNe : env.constants vNameNat ≠ none)
    (hNatSep : M vNameNatZero [] ≠ dApp H (M vNameNatSucc []) (M vNameNatZero []))
    (hEta1 : AllEtaStructsNonRec1Field InBound bud env oc lkenv)
    (hEtaNat : ∀ {sn iv cNm cv F_lk F},
      lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = true →
      iv.ctors = [cNm] → lkenv.find? cNm = some (.ctorInfo cv) →
      cv.toConstantVal.type = .forallE (lkStrName1 "a") F_lk (.const sn []) .default →
      (∀ lps Δ, TrExprS env lkenv lps Δ F_lk F) → F = .const vNameNat [])
    (hDepth0 : ∀ {sn iv}, lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = true →
      DStructDepth0 H M (lkNameToVName sn))
    {lps : List LkName} {Δ : VLCtx} {indNm : LkName} {iv : LkInductiveVal} {ctorNm : LkName}
    {cv : LkConstructorVal} {ls : List LkLevel} {params : List LkExpr} {bodyE : LkExpr}
    {ind' : VExpr} {w : VLevel} {cty' : VExpr}
    (hFindI : lkenv.find? indNm = some (.inductInfo iv)) (hEta : iv.hasEta = true)
    (hCtorsH : iv.ctors = ctorNm :: iv.ctors.tail)
    (hFindC : lkenv.find? ctorNm = some (.ctorInfo cv)) (_hInd : cv.induct = indNm)
    (hPLen : params.length = cv.numParams)
    (hStrip : stripPiN cv.numParams
      (cv.toConstantVal.type.instantiateLParamsPure cv.toConstantVal.levelParams ls) = some bodyE)
    (hTrInd : TrExprS env lkenv lps Δ (params.foldl .app (.const indNm ls)) ind')
    (hTrCty : TrExprS env lkenv lps Δ (bodyE.instantiatePure 0 params true) cty')
    (_hBw : InBound (w.eval v))
    (_hIndT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ind' (.sort w))
    (hTele : UnitFieldTeleCastB InBound bud env oc lps.length v Δ.toVCtx cty' ind') :
    IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ind' := by
  exfalso
  obtain ⟨_, _, _, _, cNm0, cv0, F_lk, F, hCtors0, hFindC0, _, hCvNp0, _, hLps0, hCvTy0, _, hNoLP,
    _, hTrFAll, _⟩ := hEta1 hFindI hEta
  rw [hCtors0] at hCtorsH; injection hCtorsH with hCEq; subst hCEq
  rw [hFindC0] at hFindC; injection hFindC with h1; injection h1 with hCvEq; subst hCvEq
  have hFNat : F = .const vNameNat [] := hEtaNat hFindI hEta hCtors0 hFindC0 hCvTy0 hTrFAll
  have hPsNil : params = [] := List.eq_nil_of_length_eq_zero (hPLen.trans hCvNp0)
  subst hPsNil
  simp only [List.foldl_nil] at hTrInd
  cases hTrInd with
  | const _ =>
    rw [hCvNp0, hLps0, hCvTy0] at hStrip
    simp only [stripPiN, LkExpr.instantiateLParamsPure, List.isEmpty_nil,
      Option.some.injEq] at hStrip
    subst hStrip
    rw [lkExpr_instantiatePure_nil_sc] at hTrCty
    cases hTrCty with
    | @forallE _ _ _ _ _ ty' _ hTrF hTrCod =>
      cases hTrCod with
      | const _ =>
        have hFEq : ty' = .const vNameNat [] := by
          rw [← hFNat]
          exact trExprS_eq_of_noProj (lkExprNoProj_of_noLetProj_sc F_lk hNoLP) hTrF (hTrFAll lps Δ)
        cases hTele with
        | nil _ hEq =>
          exact pi_ne_structDepth0_oc H hcl hM h1c (hDepth0 hFindI hEta) hEq
        | cons _ _ hUnitA _ _ _ =>
          rw [hFEq] at hUnitA
          exact nat_not_unitLike_of_dEnvModel_oc H hcl hM h1c hcur hNat hNatNe hNatSep hUnitA

/-- **100% General Positive `unit_like_struct_sound` (`0` CR, `0` `CtxWf`!)**:
for ANY 0-param 1-field non-recursive `Sort 1` structure `(I, C, F)` whose field `F` IS
`IsUnitLikeCastB`, directly proves `IsUnitLikeCastB ... I` via `structEta_eq_nonRec1Field`! -/
theorem unit_like_struct_sound_general_of_structEta {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {I C : VName} {F : VExpr}
    (hIB : InBoundWf InBound) (hcl : env.Closed)
    (hcur : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx → curIdx < nf)
    (hSt : IsNonRec1FieldStructInEnv InBound bud env oc I C F)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (hUnitF : IsUnitLikeCastB InBound bud env oc U v Γ F) :
    IsUnitLikeCastB InBound bud env oc U v Γ (.const I []) := by
  have hFInstL : F.instL [] = F := vExpr_instL_closed0_sc [] hSt.1.1
  have hCT : HasTypeCastB InBound bud env oc U v Γ (.const C []) (.forallE F (.const I [])) := by
    simpa [HasTypeCastB, VExpr.instL, hFInstL] using
      IsDefEqCastB.constDF (InBound := InBound) (bud := bud) (oneCtor := oc) (U := U) (v := v)
        (Γ := Γ) hSt.2.2.1 rfl rfl (by simp) (by simp) .nil hSt.2.2.2.2.2.1
  apply IsUnitLikeCastB.of_forall_eq
  intro a b ha hb
  have hEtaA := structEta_eq_nonRec1Field hIB hcl hcur hSt ha
  have hEtaB := structEta_eq_nonRec1Field hIB hcl hcur hSt hb
  have hpA := (mkStructProj_nonRec1Field_hasTypeCastB hIB hcl hcur hSt ha).1
  have hpB := (mkStructProj_nonRec1Field_hasTypeCastB hIB hcl hcur hSt hb).1
  have hpEq := IsUnitLikeCastB.isDefEq hcl hcur hUnitF hpA hpB
  have hAppEq : IsDefEqCastB InBound bud env oc U v Γ
      (.app (.const C []) (mkStructProj I [F] [.succ .zero] [] [] a 0))
      (.app (.const C []) (mkStructProj I [F] [.succ .zero] [] [] b 0)) (.const I []) := by
    simpa [VExpr.inst] using IsDefEqCastB.appDF hCT hpEq
  exact .trans hEtaA (.trans hAppEq (.symm hEtaB))

/-- **Unconditional `0`-CR `ctor_field_tele`** (VERBATIM field of `TcDefEqStructCastBMetaCore`!)
for arbitrary `hasEta = true` 0-param 1-field non-recursive `Sort 1` structs (`String`,
`ByteArray`, etc.)! -/
theorem ctor_field_tele_of_nonRec1Field {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hIB : InBoundWf InBound) (hcl : env.Closed)
    (hApp : DefEqsAppInvCastB InBound bud env oc) (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx → curIdx < nf)
    (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    (hEta1 : AllEtaStructsNonRec1Field InBound bud env oc lkenv)
    (hDepth0 : ∀ {sn iv}, lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = true →
      DStructDepth0 H M (lkNameToVName sn))
    {lps : List LkName} {Δ : VLCtx} {indNm : LkName} {iv : LkInductiveVal} {ctorNm : LkName}
    {cval : LkConstInfo} {ls : List LkLevel} {params : List LkExpr} {ind' : VExpr} {w : VLevel}
    (hFindI : lkenv.find? indNm = some (.inductInfo iv)) (hEta : iv.hasEta = true)
    (hCtorsH : iv.ctors = ctorNm :: iv.ctors.tail)
    (hFindC : lkenv.find? ctorNm = some cval)
    (hTrInd : TrExprS env lkenv lps Δ (params.foldl .app (.const indNm ls)) ind')
    (_hBw : InBound (w.eval v))
    (hIndT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ind' (.sort w)) :
    ∃ cv : LkConstructorVal, cval = .ctorInfo cv ∧ cv.induct = indNm ∧
      params.length = cv.numParams ∧
      lkExprLevelsReduced cv.toConstantVal.type ∧
      cv.toConstantVal.levelParams.length < 2 ^ 64 ∧ ls.length < 2 ^ 64 ∧
      ∀ (bodyE : LkExpr),
        stripPiN params.length
          (cv.toConstantVal.type.instantiateLParamsPure cv.toConstantVal.levelParams ls) =
          some bodyE →
        let cty1E := bodyE.instantiatePure 0 params true
        ∃ (cty1' : VExpr) (wC : VLevel) (R : VLCtx → VExpr → VExpr → Prop),
          lkExprLC cty1E ∧ TrExprS env lkenv lps Δ cty1E cty1' ∧
          WhnfPiExposedCastB InBound bud env oc lps.length v Δ.toVCtx cty1E cty1' ∧
          InBound (wC.eval v) ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx cty1' (.sort wC) ∧
          R Δ cty1' ind' ∧
          (∀ Δf cur' indF', R Δf cur' indF' →
            (∀ A B wP, ¬ IsDefEqCastB InBound bud env oc lps.length v Δf.toVCtx
              cur' (.forallE A B) (.sort wP)) →
            ∃ wF, InBound (wF.eval v) ∧
              IsDefEqCastB InBound bud env oc lps.length v Δf.toVCtx cur' indF' (.sort wF)) ∧
          (∀ Δf A B indF' fid nxt wN, R Δf (.forallE A B) indF' →
            InBound (wN.eval v) →
            IsDefEqCastB InBound bud env oc lps.length v (A :: Δf.toVCtx) B nxt (.sort wN) →
            R (Δf.pushLam (some fid) A) nxt (indF'.liftN 1 0)) := by
  obtain ⟨_, _, _, _, cNm0, cv, F_lk, F, hCtors0, hFindC0, hCvInd, hCvNp, _, hLps0, hCvTy0, hFLc,
    _, hFRed, hTrFAll, hSt⟩ := hEta1 hFindI hEta
  rw [hCtors0] at hCtorsH; injection hCtorsH with hCEq; subst hCEq
  rw [hFindC0] at hFindC; injection hFindC with hValEq; subst hValEq
  obtain ⟨fn', argVs, hTrFn, hArgLen, rfl⟩ :=
    trExprS_foldl_app_inv_sc params (.const indNm ls) hTrInd
  cases hTrFn with
  | @const _ _ _ us' hls =>
    have hPsNil : params = [] := by
      cases argVs with
      | nil => exact List.eq_nil_of_length_eq_zero hArgLen.symm
      | cons a0 rest0 =>
        exfalso
        obtain ⟨_, hApp0⟩ := isDefEqCastB_apps_head_inv hcl hApp hcur
          (f := .app (.const (lkNameToVName indNm) us') a0) (args := rest0) hIndT
        obtain ⟨D, R0, hHdPi, _⟩ := isDefEqCastB_app_inv hcl hApp hcur hApp0
        obtain ⟨ici, hici, hUsLen, _⟩ := isDefEqCastB_const_inv hConst hHdPi
        rw [hSt.2.1] at hici; injection hici with hciEq; subst hciEq
        have husNil : us' = [] := List.eq_nil_of_length_eq_zero hUsLen
        subst husNil
        have hHdSort : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (.const (lkNameToVName indNm) []) (.sort (.succ .zero)) :=
          .constDF hSt.2.1 rfl rfl (by simp) (by simp) .nil hSt.2.2.2.2.1
        exact pi_sort_disj_pos_of_dEnvModel_oc H hcl hM h1c
          (Or.inl (by simp [VLevel.eval])) hHdPi hHdSort
    subst hPsNil
    have hArgNil : argVs = [] := List.eq_nil_of_length_eq_zero hArgLen
    subst hArgNil
    simp only [VExpr.apps, List.foldl_nil] at hIndT ⊢
    obtain ⟨ici, hici, hUsLen, _⟩ := isDefEqCastB_const_inv hConst hIndT
    rw [hSt.2.1] at hici; injection hici with hciEq; subst hciEq
    have husNil : us' = [] := List.eq_nil_of_length_eq_zero hUsLen
    subst husNil
    have hlsNil : ls = [] := List.eq_nil_of_length_eq_zero (by
      have hlenLs := (lkLevelsToVLevels_wf hls).1
      rw [← hlenLs]; rfl)
    subst hlsNil
    have hTyRed : lkExprLevelsReduced cv.toConstantVal.type := by
      rw [hCvTy0]; exact ⟨hFRed, by simp [lkExprLevelsReduced]⟩
    refine ⟨cv, rfl, hCvInd, hCvNp.symm, hTyRed, by simp [hLps0], by decide, fun bodyE hStrip => ?_⟩
    rw [hLps0, hCvTy0] at hStrip
    simp only [List.length_nil, stripPiN, LkExpr.instantiateLParamsPure, List.isEmpty_nil,
      Option.some.injEq] at hStrip
    subst hStrip
    rw [lkExpr_instantiatePure_nil_sc]
    have hB1 : InBound (VLevel.eval v (.succ .zero)) := hIB.2.1
    have hBIm : InBound (VLevel.eval v (.imax (.succ .zero) (.succ .zero))) := hIB.2.1
    have hFT : ∀ (Γ0 : List VExpr),
        HasTypeCastB InBound bud env oc lps.length v Γ0 F (.sort (.succ .zero)) := fun _ =>
      isNonRec1Field_F_hasType_sc hcl hcur hSt
    have hIT : ∀ (Γ0 : List VExpr),
        HasTypeCastB InBound bud env oc lps.length v Γ0 (.const (lkNameToVName indNm) [])
          (.sort (.succ .zero)) := fun _ =>
      .constDF hSt.2.1 rfl rfl (by simp) (by simp) .nil hSt.2.2.2.2.1
    have hPiT : ∀ (Γ0 : List VExpr),
        HasTypeCastB InBound bud env oc lps.length v Γ0
          (.forallE F (.const (lkNameToVName indNm) []))
          (.sort (.imax (.succ .zero) (.succ .zero))) := fun Γ0 =>
      .forallEDF hB1 hB1 (hFT Γ0) (hIT (F :: Γ0))
    let R : VLCtx → VExpr → VExpr → Prop := fun Δf cur' indF' =>
      indF' = .const (lkNameToVName indNm) [] ∧
      (cur' = .forallE F (.const (lkNameToVName indNm) []) ∨
       ∃ wR, InBound (wR.eval v) ∧
         IsDefEqCastB InBound bud env oc lps.length v Δf.toVCtx cur'
           (.const (lkNameToVName indNm) []) (.sort wR))
    have hSD := hDepth0 hFindI hEta
    refine ⟨.forallE F (.const (lkNameToVName indNm) []), .imax (.succ .zero) (.succ .zero), R,
      ?_, .forallE (hTrFAll lps Δ) (.const rfl), fun _ => rfl, hBIm, hPiT Δ.toVCtx,
      ⟨rfl, Or.inl rfl⟩, ?_, ?_⟩
    · simp only [lkExprLC] at hFLc ⊢
      change Nat.max F_lk.structLooseBVarRange (0 - 1) = 0
      rw [hFLc]; rfl
    · intro Δf cur' indF' ⟨hIndEq, hCur⟩ hNoPi
      subst hIndEq
      rcases hCur with rfl | ⟨wR, hBwR, hEq⟩
      · exact False.elim (hNoPi F (.const (lkNameToVName indNm) [])
          (.imax (.succ .zero) (.succ .zero)) (hPiT Δf.toVCtx))
      · exact ⟨wR, hBwR, hEq⟩
    · intro Δf A B indF' fid nxt wN ⟨hIndEq, hCur⟩ hBwN hNxt
      subst hIndEq
      rcases hCur with hEq | ⟨wR, _, hBad⟩
      · injection hEq with hA hB; subst hA; subst hB
        exact ⟨rfl, Or.inr ⟨wN, hBwN, .symm hNxt⟩⟩
      · exact False.elim (pi_ne_structDepth0_oc H hcl hM h1c hSD hBad)

/-! ## 2. `TcDefEqStructCastBMetaCoreWf`, `TcDefEqStructCastBMetaWf`, & Struct-Eta Discharge -/

/-- Expression predicate excluding `.letE` (allows arbitrary `.proj`, `.lam`, `.app`, `.forallE`,
`.lit`, `.mdata`, etc. — holds on 100% of `bs_kissat` and all `VExpr`-origin terms!). -/
@[expose] def lkExprNoLet : LkExpr → Prop
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => True
  | .app f a => lkExprNoLet f ∧ lkExprNoLet a
  | .lam _ t b _ => lkExprNoLet t ∧ lkExprNoLet b
  | .forallE _ t b _ => lkExprNoLet t ∧ lkExprNoLet b
  | .mdata _ c => lkExprNoLet c
  | .proj _ _ c => lkExprNoLet c
  | .letE _ _ _ _ _ => False

theorem lkExprNoLet_of_noLetProj : ∀ (e : LkExpr), lkExprNoLetProj e → lkExprNoLet e
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .app f a, ⟨h1, h2⟩ => ⟨lkExprNoLet_of_noLetProj f h1, lkExprNoLet_of_noLetProj a h2⟩
  | .lam _ t b _, ⟨h1, h2⟩ => ⟨lkExprNoLet_of_noLetProj t h1, lkExprNoLet_of_noLetProj b h2⟩
  | .forallE _ t b _, ⟨h1, h2⟩ => ⟨lkExprNoLet_of_noLetProj t h1, lkExprNoLet_of_noLetProj b h2⟩
  | .mdata _ c, h => lkExprNoLet_of_noLetProj c h
  | .proj _ _ _, h => False.elim h
  | .letE _ _ _ _ _, h => False.elim h

/-- **`CtxWfCastB`-Guarded `TcDefEqStructCastBMetaCore` (`TcDefEqStructCastBMetaCoreWf`)**:
fixes Wave-E6's `obstruct_structEtaProjTyped_unguarded_false` by guarding `tr_expr_defeq_coh`,
`struct_eta_defeq`, and `struct_eta_proj_typed` with `CtxWfCastB` while keeping `const_inv`,
`lam_inv`, `hasEta_ctor_arity_bound`, `unit_like_struct_sound`, and `ctor_field_tele` **100%
verbatim unguarded** — ZERO `hasEta = false`, ZERO `NoMultiFieldStruct`! -/
structure TcDefEqStructCastBMetaCoreWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) : Prop extends TcCastMeta InBound bud env oc lkenv where
  const_inv : ∀ {U Γ c ls T},
    HasTypeCastB InBound bud env oc U v Γ (.const c ls) T →
    ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
      bud.okConst c (ls.map (VLevel.eval v))
  lam_inv : ∀ {U Γ A b T},
    HasTypeCastB InBound bud env oc U v Γ (.lam A b) T →
    ∃ u B, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc U v Γ A (.sort u) ∧
      HasTypeCastB InBound bud env oc U v (A :: Γ) b B
  tr_expr_defeq_coh : ∀ {lps Δ e e1 e2 T1 T2},
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
    lkExprNoLet e →
    TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1 T1 →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e2 T2 →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1 e2 T1
  struct_eta_defeq : ∀ {lps : List LkName} {Δ : VLCtx} {indNm ctorNm cv ls}
      {params fields : List LkExpr} {ownT ownS ownT' ownS' sTy'},
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
    lkExprNoLet ownT → (∀ f ∈ fields, lkExprNoLet f) →
    lkenv.find? ctorNm = some (.ctorInfo cv) → cv.induct = indNm →
    (∃ iv, lkenv.find? indNm = some (.inductInfo iv) ∧ iv.hasEta = true) →
    TrExprS env lkenv lps Δ ownT ownT' → TrExprS env lkenv lps Δ ownS ownS' →
    ownS = (params ++ fields).foldl .app (.const ctorNm ls) →
    params.length = cv.numParams → fields.length = cv.numFields →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ownT' sTy' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ownS' sTy' →
    (∀ (j : Nat) (hj : j < fields.length),
      ∃ pr' f' Tj, TrExprS env lkenv lps Δ (.proj indNm j ownT) pr' ∧
        TrExprS env lkenv lps Δ fields[j] f' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx pr' f' Tj) →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ownT' ownS' sTy'
  struct_eta_proj_typed : ∀ {lps : List LkName} {Δ : VLCtx} {indNm ctorNm cv ls}
      {params fields : List LkExpr} {ownT ownS ownT' ownS' sTy'},
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
    lkenv.find? ctorNm = some (.ctorInfo cv) → cv.induct = indNm →
    (∃ iv, lkenv.find? indNm = some (.inductInfo iv) ∧ iv.hasEta = true) →
    TrExprS env lkenv lps Δ ownT ownT' → TrExprS env lkenv lps Δ ownS ownS' →
    ownS = (params ++ fields).foldl .app (.const ctorNm ls) →
    params.length = cv.numParams → fields.length = cv.numFields →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ownT' sTy' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ownS' sTy' →
    ∀ (j : Nat), j < fields.length →
      ∃ pr' Tj, TrExprS env lkenv lps Δ (.proj indNm j ownT) pr' ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx pr' Tj
  hasEta_ctor_arity_bound : ∀ {lps : List LkName} {Δ : VLCtx} {ctorNm cv ls}
      {args : List LkExpr} {s' Ts},
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
    lkenv.find? ctorNm = some (.ctorInfo cv) →
    (∃ iv, lkenv.find? cv.induct = some (.inductInfo iv) ∧ iv.hasEta = true) →
    TrExprS env lkenv lps Δ (args.foldl .app (.const ctorNm ls)) s' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx s' Ts →
    args.length ≤ cv.numParams + cv.numFields ∧ cv.numParams + cv.numFields < 2 ^ 64
  unit_like_struct_sound : ∀ {lps : List LkName} {Δ : VLCtx} {indNm iv ctorNm cv ls}
      {params : List LkExpr} {bodyE : LkExpr} {ind' w cty'},
    lkenv.find? indNm = some (.inductInfo iv) → iv.hasEta = true →
    iv.ctors = ctorNm :: iv.ctors.tail →
    lkenv.find? ctorNm = some (.ctorInfo cv) → cv.induct = indNm →
    params.length = cv.numParams →
    stripPiN cv.numParams
      (cv.toConstantVal.type.instantiateLParamsPure cv.toConstantVal.levelParams ls) = some bodyE →
    TrExprS env lkenv lps Δ (params.foldl .app (.const indNm ls)) ind' →
    TrExprS env lkenv lps Δ (bodyE.instantiatePure 0 params true) cty' →
    InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ind' (.sort w) →
    UnitFieldTeleCastB InBound bud env oc lps.length v Δ.toVCtx cty' ind' →
    IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ind'
  ctor_field_tele : ∀ {lps : List LkName} {Δ : VLCtx} {indNm iv ctorNm} {cval : LkConstInfo} {ls}
      {params : List LkExpr} {ind' w},
    lkenv.find? indNm = some (.inductInfo iv) → iv.hasEta = true →
    iv.ctors = ctorNm :: iv.ctors.tail →
    lkenv.find? ctorNm = some cval →
    TrExprS env lkenv lps Δ (params.foldl .app (.const indNm ls)) ind' →
    InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ind' (.sort w) →
    ∃ cv : LkConstructorVal, cval = .ctorInfo cv ∧ cv.induct = indNm ∧
      params.length = cv.numParams ∧
      lkExprLevelsReduced cv.toConstantVal.type ∧
      cv.toConstantVal.levelParams.length < 2 ^ 64 ∧ ls.length < 2 ^ 64 ∧
      ∀ (bodyE : LkExpr),
        stripPiN params.length
          (cv.toConstantVal.type.instantiateLParamsPure cv.toConstantVal.levelParams ls) =
          some bodyE →
        let cty1E := bodyE.instantiatePure 0 params true
        ∃ (cty1' : VExpr) (wC : VLevel) (R : VLCtx → VExpr → VExpr → Prop),
          lkExprLC cty1E ∧ TrExprS env lkenv lps Δ cty1E cty1' ∧
          WhnfPiExposedCastB InBound bud env oc lps.length v Δ.toVCtx cty1E cty1' ∧
          InBound (wC.eval v) ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx cty1' (.sort wC) ∧
          R Δ cty1' ind' ∧
          (∀ Δf cur' indF', R Δf cur' indF' →
            (∀ A B wP, ¬ IsDefEqCastB InBound bud env oc lps.length v Δf.toVCtx
              cur' (.forallE A B) (.sort wP)) →
            ∃ wF, InBound (wF.eval v) ∧
              IsDefEqCastB InBound bud env oc lps.length v Δf.toVCtx cur' indF' (.sort wF)) ∧
          (∀ Δf A B indF' fid nxt wN, R Δf (.forallE A B) indF' →
            InBound (wN.eval v) →
            IsDefEqCastB InBound bud env oc lps.length v (A :: Δf.toVCtx) B nxt (.sort wN) →
            R (Δf.pushLam (some fid) A) nxt (indF'.liftN 1 0))

/-- Full `11/11` `CtxWfCastB`-guarded `TcDefEqStructCastBMeta` (`TcDefEqStructCastBMetaWf`). -/
structure TcDefEqStructCastBMetaWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) : Prop extends TcDefEqStructCastBMetaCoreWf InBound bud env oc lkenv v where
  tr_ctxConv_head : ∀ {lps : List LkName} {Δ : VLCtx} {fid A1 A2 u e e' T},
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
    InBound (u.eval v) →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A1 A2 (.sort u) →
    TrExprS env lkenv lps (Δ.pushLam (some fid) A1) e e' →
    HasTypeCastB InBound bud env oc lps.length v (A1 :: Δ.toVCtx) e' T →
    ∃ e2', TrExprS env lkenv lps (Δ.pushLam (some fid) A2) e e2' ∧
      IsDefEqCastB InBound bud env oc lps.length v (A2 :: Δ.toVCtx) e' e2' T
  strengthen_lc : ∀ {lps : List LkName} {Δ : VLCtx} {A e e' T},
    CtxWfCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) →
    lkExprLC e →
    TrExprS env lkenv lps (Δ.pushLam none A) e e' →
    HasTypeCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' T →
    ∃ e0' T0, TrExprS env lkenv lps Δ e e0' ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T
  pi_spine_bound : ∀ {lps : List LkName} {Δ : VLCtx} {T : VExpr} {w : VLevel},
    InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx T (.sort w) →
    ∃ d : Nat, PiSpineBoundCastB InBound bud env oc lps.length v d Δ.toVCtx T

/-- Full 10-constructor `.letE`-free `TrExprS` definitional-equality coherence (INCLUDING `.proj`!)
under `CtxWfCastB` directly from `TcDeltaCastMetaWf` (`0` `NoMultiFieldStruct`!). -/
theorem trExprS_defeq_coh_noLet_wf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {v : Nat → Nat}
    (hdm : TcDeltaCastMetaWf InBound bud env oc lkenv)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    (hCr : CrMetaStructEtaWf InBound bud env oc v)
    {lps : List LkName} {Δ1 Δ2 : VLCtx} {e : LkExpr} {e1 e2 T1 T2 : VExpr}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ1.toVCtx)
    (hΔ : VLCtxDefEqCastB InBound bud env oc lps.length v Δ1 Δ2)
    (hNL : lkExprNoLet e)
    (h1 : TrExprS env lkenv lps Δ1 e e1) (h2 : TrExprS env lkenv lps Δ2 e e2)
    (hT1 : HasTypeCastB InBound bud env oc lps.length v Δ1.toVCtx e1 T1)
    (hT2 : HasTypeCastB InBound bud env oc lps.length v Δ2.toVCtx e2 T2) :
    IsDefEqCastB InBound bud env oc lps.length v Δ1.toVCtx e1 e2 T1 := by
  have hcl := hdm.castMeta.metaCast.closed
  have hcur := @hdm.castMeta.curIdx_lt
  have hIB := hdm.castMeta.inBound_wf
  induction h1 generalizing Δ2 e2 T1 T2 with
  | bvar hl1 =>
    cases h2 with | bvar hl2 =>
    have hLook : ∀ {es1 es2 : List (Option LkName × VLocalDecl)},
        VLCtxEntriesDefEqCastB InBound bud env oc lps.length v es1 es2 →
        ∀ {i x1}, vLCtxLookupBVar es1 i = some x1 →
          ∃ x2, vLCtxLookupBVar es2 i = some x2 ∧
            (x1 = x2 ∨
              ∃ T, IsDefEqCastB InBound bud env oc lps.length v (vLCtxToVCtx es1) x1 x2 T) := by
      intro es1 es2 hE; induction hE with
      | nil => intro _ _ h; simp [vLCtxLookupBVar] at h
      | @vlamEq _ A _ _ _ ih =>
        intro i x1 h; cases i with
        | zero =>
          simp only [vLCtxLookupBVar, Option.some.injEq] at h; subst h
          exact ⟨.bvar 0, rfl, Or.inl rfl⟩
        | succ j =>
          simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at h
          obtain ⟨y1, hy1, rfl⟩ := h; obtain ⟨y2, hy2, hr⟩ := ih hy1
          refine ⟨y2.liftN 1 0, by simp [vLCtxLookupBVar, hy2], ?_⟩
          rcases hr with rfl | ⟨T, hd⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨T.liftN 1 0, hd.liftN hcl hcur (CtxLift.zero (Δ := [A]) rfl)⟩
      | @vlamConv _ A1 _ _ _ _ _ _ _ ih =>
        intro i x1 h; cases i with
        | zero =>
          simp only [vLCtxLookupBVar, Option.some.injEq] at h; subst h
          exact ⟨.bvar 0, rfl, Or.inl rfl⟩
        | succ j =>
          simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at h
          obtain ⟨y1, hy1, rfl⟩ := h; obtain ⟨y2, hy2, hr⟩ := ih hy1
          refine ⟨y2.liftN 1 0, by simp [vLCtxLookupBVar, hy2], ?_⟩
          rcases hr with rfl | ⟨T, hd⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨T.liftN 1 0, hd.liftN hcl hcur (CtxLift.zero (Δ := [A1]) rfl)⟩
      | vletEq _ ih =>
        intro i x1 h; cases i with
        | zero =>
          simp only [vLCtxLookupBVar, Option.some.injEq] at h; subst h; exact ⟨_, rfl, Or.inl rfl⟩
        | succ j => exact ih h
      | vletConv _ hd ih =>
        intro i x1 h; cases i with
        | zero =>
          simp only [vLCtxLookupBVar, Option.some.injEq] at h; subst h
          exact ⟨_, rfl, Or.inr ⟨_, hd⟩⟩
        | succ j => exact ih h
    obtain ⟨e2', hl2', hr⟩ := hLook hΔ hl1
    rw [VLCtx.lookupBVar] at hl2; rw [hl2] at hl2'; injection hl2' with hEq; subst hEq
    rcases hr with rfl | ⟨_, hd⟩
    · exact hT1
    · exact .defeq_cast hd hT1
  | fvar hl1 =>
    cases h2 with | fvar hl2 =>
    have hLook : ∀ {es1 es2 : List (Option LkName × VLocalDecl)},
        VLCtxEntriesDefEqCastB InBound bud env oc lps.length v es1 es2 →
        ∀ {id x1}, vLCtxLookupFVar es1 id = some x1 →
          ∃ x2, vLCtxLookupFVar es2 id = some x2 ∧
            (x1 = x2 ∨
              ∃ T, IsDefEqCastB InBound bud env oc lps.length v (vLCtxToVCtx es1) x1 x2 T) := by
      intro es1 es2 hE; induction hE with
      | nil => intro _ _ h; simp [vLCtxLookupFVar] at h
      | @vlamEq fv? A _ _ _ ih =>
        intro id x1 h; cases fv? with
        | none =>
          simp only [vLCtxLookupFVar, Option.map_eq_some_iff] at h
          obtain ⟨y1, hy1, rfl⟩ := h; obtain ⟨y2, hy2, hr⟩ := ih hy1
          refine ⟨y2.liftN 1 0, by simp [vLCtxLookupFVar, hy2], ?_⟩
          rcases hr with rfl | ⟨T, hd⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨T.liftN 1 0, hd.liftN hcl hcur (CtxLift.zero (Δ := [A]) rfl)⟩
        | some fv =>
          simp only [vLCtxLookupFVar] at h ⊢
          by_cases heq : (fv == id) = true
          · rw [ite_eq_left heq] at h ⊢; injection h with hE; subst hE
            exact ⟨.bvar 0, rfl, Or.inl rfl⟩
          · rw [ite_eq_right heq] at h ⊢; simp only [Option.map_eq_some_iff] at h
            obtain ⟨y1, hy1, rfl⟩ := h; obtain ⟨y2, hy2, hr⟩ := ih hy1
            refine ⟨y2.liftN 1 0, by simp [hy2], ?_⟩
            rcases hr with rfl | ⟨T, hd⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨T.liftN 1 0, hd.liftN hcl hcur (CtxLift.zero (Δ := [A]) rfl)⟩
      | @vlamConv fv? A1 _ _ _ _ _ _ _ ih =>
        intro id x1 h; cases fv? with
        | none =>
          simp only [vLCtxLookupFVar, Option.map_eq_some_iff] at h
          obtain ⟨y1, hy1, rfl⟩ := h; obtain ⟨y2, hy2, hr⟩ := ih hy1
          refine ⟨y2.liftN 1 0, by simp [vLCtxLookupFVar, hy2], ?_⟩
          rcases hr with rfl | ⟨T, hd⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨T.liftN 1 0, hd.liftN hcl hcur (CtxLift.zero (Δ := [A1]) rfl)⟩
        | some fv =>
          simp only [vLCtxLookupFVar] at h ⊢
          by_cases heq : (fv == id) = true
          · rw [ite_eq_left heq] at h ⊢; injection h with hE; subst hE
            exact ⟨.bvar 0, rfl, Or.inl rfl⟩
          · rw [ite_eq_right heq] at h ⊢; simp only [Option.map_eq_some_iff] at h
            obtain ⟨y1, hy1, rfl⟩ := h; obtain ⟨y2, hy2, hr⟩ := ih hy1
            refine ⟨y2.liftN 1 0, by simp [hy2], ?_⟩
            rcases hr with rfl | ⟨T, hd⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨T.liftN 1 0, hd.liftN hcl hcur (CtxLift.zero (Δ := [A1]) rfl)⟩
      | @vletEq fv? _ _ _ _ _ _ ih =>
        intro id x1 h; cases fv? with
        | none => exact ih h
        | some fv =>
          simp only [vLCtxLookupFVar] at h ⊢
          by_cases heq : (fv == id) = true
          · rw [ite_eq_left heq] at h ⊢; injection h with hE; subst hE; exact ⟨_, rfl, Or.inl rfl⟩
          · rw [ite_eq_right heq] at h ⊢; exact ih h
      | @vletConv fv? _ _ _ _ _ _ _ hd ih =>
        intro id x1 h; cases fv? with
        | none => exact ih h
        | some fv =>
          simp only [vLCtxLookupFVar] at h ⊢
          by_cases heq : (fv == id) = true
          · rw [ite_eq_left heq] at h ⊢; injection h with hE; subst hE
            exact ⟨_, rfl, Or.inr ⟨_, hd⟩⟩
          · rw [ite_eq_right heq] at h ⊢; exact ih h
    obtain ⟨e2', hl2', hr⟩ := hLook hΔ hl1
    rw [VLCtx.lookupFVar] at hl2; rw [hl2] at hl2'; injection hl2' with hEq; subst hEq
    rcases hr with rfl | ⟨_, hd⟩
    · exact hT1
    · exact .defeq_cast hd hT1
  | sort hl1 =>
    cases h2 with | sort hl2 => rw [hl1] at hl2; injection hl2 with h; subst h; exact hT1
  | const hl1 =>
    cases h2 with | const hl2 => rw [hl1] at hl2; injection hl2 with h; subst h; exact hT1
  | app _ _ ihf iha =>
    cases h2 with | app hf2 ha2 =>
    obtain ⟨_, _, hfT1, haT1⟩ := hdm.castMeta.metaCast.app_inv hT1
    obtain ⟨_, _, hfT2, haT2⟩ := hdm.castMeta.metaCast.app_inv hT2
    exact .defeq_cast (.appDF (ihf hWf hΔ hNL.1 hf2 hfT1 hfT2) (iha hWf hΔ hNL.2 ha2 haT1 haT2)) hT1
  | lam _ _ iht ihb =>
    cases h2 with | lam ht2 hb2 =>
    obtain ⟨uA1, _, hBuA1, hAT1, hbT1⟩ := isDefEqCastB_lam_inv hcl hLam hcur hT1
    obtain ⟨_, _, _, hAT2, hbT2⟩ := isDefEqCastB_lam_inv hcl hLam hcur hT2
    have hdeqA := iht hWf hΔ hNL.1 ht2 hAT1 hAT2
    have hdeqB := ihb (.cons hWf hBuA1 hAT1) (.vlamConv hΔ hBuA1 hdeqA) hNL.2 hb2 hbT1 hbT2
    exact .defeq_cast (.lamDF hBuA1 hdeqA hdeqB) hT1
  | forallE _ _ iht ihb =>
    cases h2 with | forallE ht2 hb2 =>
    obtain ⟨uA1, hBuA1, hAT1⟩ := hdm.castMeta.metaCast.pi_inv hT1
    obtain ⟨uB1, hBuB1, hBT1⟩ := hdm.castMeta.metaCast.pi_inv_cod hT1
    obtain ⟨_, _, hAT2⟩ := hdm.castMeta.metaCast.pi_inv hT2
    obtain ⟨_, _, hBT2⟩ := hdm.castMeta.metaCast.pi_inv_cod hT2
    have hdeqA := iht hWf hΔ hNL.1 ht2 hAT1 hAT2
    have hdeqB := ihb (.cons hWf hBuA1 hAT1) (.vlamConv hΔ hBuA1 hdeqA) hNL.2 hb2 hBT1 hBT2
    exact .defeq_cast (.forallEDF hBuA1 hBuB1 hdeqA hdeqB) hT1
  | letE _ _ _ _ _ _ _ _ => exact False.elim hNL
  | lit => cases h2; exact hT1
  | mdata _ ih => cases h2 with | mdata h2' => exact ih hWf hΔ hNL h2' hT1 hT2
  | @proj Δ1' sn idx _ e1' eTy1 projE1 projTy1 _ _ hpr1 ih =>
    cases h2 with | @proj _ _ _ _ e2' eTy2 _ projTy2 he2 _ hpr2 =>
    have hcc := hΔ.toCtxConv
    have hT2' : HasTypeCastB InBound bud env oc lps.length v Δ1'.toVCtx e2 T2 :=
      isDefEqCastB_ctxConv hcc.symm hT2
    have hExtract : ∀ {Δ0 : VLCtx} {e0' eTy0 proj0 projTy0 T0},
        TrProj env lkenv lps.length Δ0.toVCtx sn idx e0' eTy0 proj0 projTy0 →
        HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx proj0 T0 →
        ∃ D0, HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx e0' D0 := by
      intro Δ0 e0' eTy0 proj0 projTy0 T0 hpr hTp
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hF⟩ := hpr
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpe, _⟩ :=
        trProjFields_extract hF
      rw [hpe, VExpr.apps_append] at hTp
      simp only [VExpr.apps, List.foldl_cons, List.foldl_nil] at hTp
      obtain ⟨D0, _, _, he0⟩ := hdm.castMeta.metaCast.app_inv hTp
      exact ⟨D0, he0⟩
    obtain ⟨D1, he1T⟩ := hExtract hpr1 hT1
    obtain ⟨D2, he2T⟩ := hExtract hpr2 hT2
    have he12 : IsDefEqCastB InBound bud env oc lps.length v Δ1'.toVCtx e1' e2' D1 :=
      ih hWf hΔ hNL he2 he1T he2T
    have hcc13 : ∀ {G1 G2 : List VExpr},
        CtxConvCastB InBound bud env oc lps.length v G1 G2 →
        CtxWfCastB InBound bud env oc lps.length v G1 →
        ∀ (pre : List VExpr) {e0' eTy0 proj0 projTy0},
          TrProj env lkenv lps.length (pre ++ G2) sn idx e0' eTy0 proj0 projTy0 →
          TrProj env lkenv lps.length (pre ++ G1) sn idx e0' eTy0 proj0 projTy0 := by
      intro G1 G2 hC; induction hC with
      | nil => intro _ _ _ _ _ _ h; exact h
      | @consEq A G1' G2' _ ihC =>
        intro hW pre _ _ _ _ h
        cases hW with | cons hW' _ _ =>
        have h1 := ihC hW' (pre ++ [A]) (by simpa [List.append_assoc] using h)
        simpa [List.append_assoc] using h1
      | @consConv A1 A2 u G1' G2' _ _ hA12 ihC =>
        intro hW pre e0' eTy0 proj0 projTy0 h
        cases hW with | cons hW' _ _ =>
        have hA21 : env.IsDefEq lps.length G1' A2 A1 (.sort u) :=
          .symm (hCr.castB_to_13 hW' hA12)
        have h1 := ihC hW' (pre ++ [A2]) (by simpa [List.append_assoc] using h)
        have h2 : TrProj env lkenv lps.length (pre ++ A2 :: G1') sn idx e0' eTy0 proj0 projTy0 := by
          simpa [List.append_assoc] using h1
        exact trProj_ctxConv_prefix_noWf hcl hA21 h2
    exact hdm.proj_congr hWf hpr1 (hcc13 hcc hWf [] hpr2) he12 hT1 hT2'

/-- **Master `8/8` `TcDefEqStructCastBMetaCoreWf` Builder (`hasEta = true`, `0` `NoMultiField`!)**:
discharges ALL 8 fields + `TcCastMeta` for environments whose `hasEta = true` / field-bearing
structs are 0-param 1-field non-recursive `Sort 1` structs (`String`, `ByteArray`, etc.)! -/
theorem tcDefEqStructCastBMetaCoreWf_of_nonRec1Field {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {v : Nat → Nat}
    {M : VName → List Nat → H.Val}
    (hIB : InBoundWf InBound) (hwf : WFStd3CastB InBound budSub bud env oc)
    (hPi : DefEqsPiInvCastB InBound bud env oc)
    (hApp : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hSort : DefEqsSortInvCastB InBound bud env)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    (hNat : StdNatPreludeOk bud env) (hNatNe : env.constants vNameNat ≠ none)
    (hNatSep : M vNameNatZero [] ≠ dApp H (M vNameNatSucc []) (M vNameNatZero []))
    (hCtorIn : ∀ {mkNm cv iv}, lkenv.find? mkNm = some (.ctorInfo cv) →
      lkenv.find? cv.induct = some (.inductInfo iv) → mkNm ∈ iv.ctors)
    (h1F : AllFieldStructsNonRec1Field InBound bud env oc lkenv)
    (hEta1 : AllEtaStructsNonRec1Field InBound bud env oc lkenv)
    (hEtaNat : ∀ {sn iv cNm cv F_lk F},
      lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = true →
      iv.ctors = [cNm] → lkenv.find? cNm = some (.ctorInfo cv) →
      cv.toConstantVal.type = .forallE (lkStrName1 "a") F_lk (.const sn []) .default →
      (∀ lps Δ, TrExprS env lkenv lps Δ F_lk F) → F = .const vNameNat [])
    (hDepth0 : ∀ {sn iv}, lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = true →
      DStructDepth0 H M (lkNameToVName sn))
    (hCr : ∀ v0, CrMetaStructEtaWf InBound bud env oc v0) :
    TcDefEqStructCastBMetaCoreWf InBound bud env oc lkenv v := by
  have hdm : TcDeltaCastMetaWf InBound bud env oc lkenv :=
    tcDeltaCastMetaWf_of_nonRec1Field hIB hwf hPi hApp hConst hSort hLam h1F hCr
  have hCoh : ∀ {lps Δ e e1 e2 T1 T2},
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx → lkExprNoLet e →
      TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1 T1 →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e2 T2 →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1 e2 T1 := fun hWf hNL h1 h2 hT1 hT2 =>
    trExprS_defeq_coh_noLet_wf hdm hLam (hCr v) hWf (VLCtxDefEqCastB.refl _) hNL h1 h2 hT1 hT2
  exact
    { inBound_wf := hIB
      metaCast := tcEnvMetaCastB_of_wfStd3CastB_exact hwf hPi hApp hConst
      curIdx_lt := hwf.curIdx_lt
      sort_inv := fun h => isDefEqCastB_sort_inv hSort h
      const_inv := fun h => isDefEqCastB_const_inv hConst h
      lam_inv := fun h => isDefEqCastB_lam_inv hwf.closed hLam hwf.curIdx_lt h
      tr_expr_defeq_coh := hCoh
      struct_eta_defeq := fun {lps Δ indNm ctorNm cv ls params fields ownT ownS ownT' ownS' sTy'}
          hWf hNLT hNLF hFindC hInd ⟨iv, hFindI, hEta⟩ hTrT hTrS hOwnS hPLen hFLen hTT hST
          hFlds => by
        obtain ⟨_, hNR, hNp0, hNi0, cNm0, cv0, _, F, hCtors0, hFindC0, _, hCvNp0, hCvNf0, _, _, _,
          _, _, _, hSt⟩ := hEta1 hFindI hEta
        have hMem : ctorNm ∈ iv.ctors := hCtorIn hFindC (hInd ▸ hFindI)
        rw [hCtors0, List.mem_singleton] at hMem; subst hMem
        rw [hFindC0] at hFindC; injection hFindC with h1; injection h1 with hCvEq; subst hCvEq
        have hPsNil : params = [] := List.eq_nil_of_length_eq_zero (hPLen.trans hCvNp0)
        subst hPsNil
        cases fields with
        | nil => simp [hCvNf0] at hFLen
        | cons f0 rest =>
          cases rest with
          | cons _ _ => simp [hCvNf0] at hFLen
          | nil =>
            simp only [List.nil_append, List.foldl_cons, List.foldl_nil] at hOwnS
            subst hOwnS
            cases hTrS with
            | @app _ _ _ _ a' hTrC hTrF0 =>
              cases hTrC with
              | @const _ _ _ us' _ =>
                obtain ⟨D, R, hCT_D, hf0D⟩ := isDefEqCastB_app_inv hwf.closed hApp hwf.curIdx_lt hST
                obtain ⟨cci, hcci, hUsLen, _⟩ := isDefEqCastB_const_inv hConst hCT_D
                rw [hSt.2.2.1] at hcci; injection hcci with hciEq; subst hciEq
                have husNil : us' = [] := List.eq_nil_of_length_eq_zero hUsLen
                subst husNil
                have hFInstL : F.instL [] = F := vExpr_instL_closed0_sc [] hSt.1.1
                have hCT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                    (.const (lkNameToVName ctorNm) [])
                    (.forallE F (.const (lkNameToVName indNm) [])) := by
                  simpa [HasTypeCastB, VExpr.instL, hFInstL] using
                    IsDefEqCastB.constDF (InBound := InBound) (bud := bud) (oneCtor := oc)
                      (U := lps.length) (v := v) (Γ := Δ.toVCtx) hSt.2.2.1 rfl rfl (by simp)
                      (by simp) .nil hSt.2.2.2.2.2.1
                have hf0F : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' F :=
                  (hCr v).pi_dom_transfer hWf hCT_D hCT hf0D
                have hSI : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                    (.app (.const (lkNameToVName ctorNm) []) a')
                    (.const (lkNameToVName indNm) []) := by
                  simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hCT hf0F
                have hTI : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ownT'
                    (.const (lkNameToVName indNm) []) := (hCr v).type_transfer hWf hST hSI hTT
                have hTI13 : env.HasType lps.length Δ.toVCtx ownT'
                    (.const (lkNameToVName indNm) []) := (hCr v).castB_to_13 hWf hTI
                let p0 : VExpr := mkStructProj (lkNameToVName indNm) [F] [.succ .zero] [] [] ownT' 0
                have hp0F : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx p0 F :=
                  (mkStructProj_nonRec1Field_hasTypeCastB hIB hwf.closed hwf.curIdx_lt hSt hTI).1
                have hTrP0 : TrExprS env lkenv lps Δ (.proj indNm 0 ownT) p0 :=
                  .proj hTrT hTI13 (mkStructProj_nonRec1Field_trProj hwf.closed hSt hFindI hCtors0
                    hFindC0 hInd hNp0 hNi0 hNR hCvNp0 hCvNf0 rfl rfl hTI13)
                obtain ⟨pr', f0', Tj, hTrPr, hTrF0', hPrEqF⟩ := hFlds 0 Nat.zero_lt_one
                have hPrT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx pr' Tj :=
                  .trans hPrEqF (.symm hPrEqF)
                have hf0'T : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f0' Tj :=
                  .trans (.symm hPrEqF) hPrEqF
                have hp0EqPr : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx p0 pr' F :=
                  hCoh (e := .proj indNm 0 ownT) hWf hNLT hTrP0 hTrPr hp0F hPrT
                have hPrEqF_F : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx pr' f0' F :=
                  .defeq_cast hPrEqF (.trans (.symm hp0EqPr) hp0EqPr)
                have hf0'EqA : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx f0' a' F :=
                  hCoh hWf (hNLF f0 List.mem_cons_self) hTrF0' hTrF0
                    (.trans (.symm hPrEqF_F) hPrEqF_F) hf0F
                have hp0EqA : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx p0 a' F :=
                  .trans hp0EqPr (.trans hPrEqF_F hf0'EqA)
                have hAppEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                    (.app (.const (lkNameToVName ctorNm) []) p0)
                    (.app (.const (lkNameToVName ctorNm) []) a')
                    (.const (lkNameToVName indNm) []) := by
                  simpa [VExpr.inst] using IsDefEqCastB.appDF hCT hp0EqA
                have hEtaEq := structEta_eq_nonRec1Field hIB hwf.closed hwf.curIdx_lt hSt hTI
                exact .defeq_cast (.trans hEtaEq hAppEq) hTT
      struct_eta_proj_typed := fun {lps Δ indNm ctorNm cv ls params fields ownT ownS ownT' ownS'
          sTy'} hWf hFindC hInd ⟨iv, hFindI, hEta⟩ hTrT hTrS hOwnS hPLen hFLen hTT hST j hj => by
        obtain ⟨_, hNR, hNp0, hNi0, cNm0, cv0, _, F, hCtors0, hFindC0, _, hCvNp0, hCvNf0, _, _, _,
          _, _, _, hSt⟩ := hEta1 hFindI hEta
        have hMem : ctorNm ∈ iv.ctors := hCtorIn hFindC (hInd ▸ hFindI)
        rw [hCtors0, List.mem_singleton] at hMem; subst hMem
        rw [hFindC0] at hFindC; injection hFindC with h1; injection h1 with hCvEq; subst hCvEq
        have hj0 : j = 0 := by omega
        subst hj0
        have hPsNil : params = [] := List.eq_nil_of_length_eq_zero (hPLen.trans hCvNp0)
        subst hPsNil
        cases fields with
        | nil => simp [hCvNf0] at hFLen
        | cons f0 rest =>
          cases rest with
          | cons _ _ => simp [hCvNf0] at hFLen
          | nil =>
            simp only [List.nil_append, List.foldl_cons, List.foldl_nil] at hOwnS
            subst hOwnS
            cases hTrS with
            | @app _ _ _ _ a' hTrC _ =>
              cases hTrC with
              | @const _ _ _ us' _ =>
                obtain ⟨D, R, hCT_D, hf0D⟩ := isDefEqCastB_app_inv hwf.closed hApp hwf.curIdx_lt hST
                obtain ⟨cci, hcci, hUsLen, _⟩ := isDefEqCastB_const_inv hConst hCT_D
                rw [hSt.2.2.1] at hcci; injection hcci with hciEq; subst hciEq
                have husNil : us' = [] := List.eq_nil_of_length_eq_zero hUsLen
                subst husNil
                have hFInstL : F.instL [] = F := vExpr_instL_closed0_sc [] hSt.1.1
                have hCT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                    (.const (lkNameToVName ctorNm) [])
                    (.forallE F (.const (lkNameToVName indNm) [])) := by
                  simpa [HasTypeCastB, VExpr.instL, hFInstL] using
                    IsDefEqCastB.constDF (InBound := InBound) (bud := bud) (oneCtor := oc)
                      (U := lps.length) (v := v) (Γ := Δ.toVCtx) hSt.2.2.1 rfl rfl (by simp)
                      (by simp) .nil hSt.2.2.2.2.2.1
                have hf0F : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' F :=
                  (hCr v).pi_dom_transfer hWf hCT_D hCT hf0D
                have hSI : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                    (.app (.const (lkNameToVName ctorNm) []) a')
                    (.const (lkNameToVName indNm) []) := by
                  simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hCT hf0F
                have hTI : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ownT'
                    (.const (lkNameToVName indNm) []) := (hCr v).type_transfer hWf hST hSI hTT
                have hTI13 : env.HasType lps.length Δ.toVCtx ownT'
                    (.const (lkNameToVName indNm) []) := (hCr v).castB_to_13 hWf hTI
                have hTrP := mkStructProj_nonRec1Field_trProj hwf.closed hSt hFindI hCtors0 hFindC0
                  hInd hNp0 hNi0 hNR hCvNp0 hCvNf0 rfl rfl hTI13
                exact ⟨mkStructProj (lkNameToVName indNm) [F] [.succ .zero] [] [] ownT' 0, F,
                  .proj hTrT hTI13 hTrP,
                  (mkStructProj_nonRec1Field_hasTypeCastB hIB hwf.closed hwf.curIdx_lt hSt hTI).1⟩
      hasEta_ctor_arity_bound := fun hWf hFindC hEtaEx hTr hT =>
        hasEta_ctor_arity_bound_of_dStructDepth0 H hwf.closed hApp hConst hwf.curIdx_lt hM h1c
          (hCr v).pi_dom_transfer hCtorIn hEta1 hDepth0 hWf hFindC hEtaEx hTr hT
      unit_like_struct_sound := fun hFindI hEta hCtorsH hFindC hInd hPLen hStrip hTrInd hTrCty hBw
          hIndT hTele =>
        unit_like_struct_sound_of_nonUnit_nat H hwf.closed hM h1c hwf.curIdx_lt hNat hNatNe hNatSep
          hEta1 hEtaNat hDepth0 hFindI hEta hCtorsH hFindC hInd hPLen hStrip hTrInd hTrCty hBw
          hIndT hTele
      ctor_field_tele := fun hFindI hEta hCtorsH hFindC hTrInd hBw hIndT =>
        ctor_field_tele_of_nonRec1Field H hIB hwf.closed hApp hConst hwf.curIdx_lt hM h1c hEta1
          hDepth0 hFindI hEta hCtorsH hFindC hTrInd hBw hIndT }

/-! ## 3. LIVE Positive `eta_struct_rule` (`hasEta = true`) & `SfMetaStructEtaWfMetaBundle` -/

/-- **LIVE Positive `eta_struct_rule` (`CtxWfCastB`-Guarded, `hasEta = true`!)**:
for EVERY 0-param 1-field non-recursive `Sort 1` struct (`String`, `ByteArray`, etc.), discharges
struct-eta reduction (`e' ≡ C (mkStructProj ... e' 0) : I`) AND `TrExprS ... (.proj I 0 eE)`
AND `IsDefEqCastB`-coherence across all `TrProj` derivations! -/
theorem eta_struct_rule_nonRec1Field_wf {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {v : Nat → Nat}
    {M : VName → List Nat → H.Val}
    (hIB : InBoundWf InBound) (hwf : WFStd3CastB InBound budSub bud env oc)
    (hApp : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    (hEta1 : AllEtaStructsNonRec1Field InBound bud env oc lkenv)
    (hCr : ∀ v0, CrMetaStructEtaWf InBound bud env oc v0)
    {ivVal : LkInductiveVal}
    (hFind : lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal))
    (hEta : ivVal.hasEta = true) :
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
            ∃ F, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (fieldVs[i]'(hlenF.symm ▸ hi)) F) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e'
            (VExpr.apps (.const (lkNameToVName ctorNm) us')
              (argVs.take cv.numParams ++ fieldVs))
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) := by
  obtain ⟨_, hNR, hNp0, hNi0, cNm, cv, _, F, hCtors, hFindC, hCvInd, hCvNp, hCvNf, _, _, _, _, _,
    _, hSt⟩ := hEta1 hFind hEta
  refine ⟨cNm, cv, hCtors, hFindC, hCvInd, by omega, by omega, ?_⟩
  intro lps Δ us us' argVs eE e' hWf hus hTr ⟨w, _, hTyWf⟩ hET
  have hArgNil : argVs = [] := by
    cases argVs with
    | nil => rfl
    | cons a0 rest0 =>
      exfalso
      obtain ⟨_, hApp0⟩ := isDefEqCastB_apps_head_inv hwf.closed hApp hwf.curIdx_lt
        (f := .app (.const (lkNameToVName ivVal.toConstantVal.name) us') a0) (args := rest0) hTyWf
      obtain ⟨D, R0, hHdPi, _⟩ := isDefEqCastB_app_inv hwf.closed hApp hwf.curIdx_lt hApp0
      obtain ⟨ici, hici, hUsLen, _⟩ := isDefEqCastB_const_inv hConst hHdPi
      rw [hSt.2.1] at hici; injection hici with hciEq; subst hciEq
      have husNil : us' = [] := List.eq_nil_of_length_eq_zero hUsLen
      subst husNil
      have hHdSort : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (.const (lkNameToVName ivVal.toConstantVal.name) []) (.sort (.succ .zero)) :=
        .constDF hSt.2.1 rfl rfl (by simp) (by simp) .nil hSt.2.2.2.2.1
      exact pi_sort_disj_pos_of_dEnvModel_oc H hwf.closed hM h1c
        (Or.inl (by simp [VLevel.eval])) hHdPi hHdSort
  subst hArgNil
  simp only [VExpr.apps, List.foldl_nil] at hTyWf hET ⊢
  obtain ⟨ici, hici, hUsLen, _⟩ := isDefEqCastB_const_inv hConst hTyWf
  rw [hSt.2.1] at hici; injection hici with hciEq; subst hciEq
  have husNil : us' = [] := List.eq_nil_of_length_eq_zero hUsLen
  subst husNil
  let p0 : VExpr :=
    mkStructProj (lkNameToVName ivVal.toConstantVal.name) [F] [.succ .zero] [] [] e' 0
  have hET13 : env.HasType lps.length Δ.toVCtx e'
      (.const (lkNameToVName ivVal.toConstantVal.name) []) := (hCr v).castB_to_13 hWf hET
  have hTrP0 : TrExprS env lkenv lps Δ (.proj ivVal.toConstantVal.name 0 eE) p0 :=
    .proj hTr hET13 (mkStructProj_nonRec1Field_trProj hwf.closed hSt hFind hCtors hFindC hCvInd
      hNp0 hNi0 hNR hCvNp hCvNf rfl rfl hET13)
  have hp0F : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx p0 F :=
    (mkStructProj_nonRec1Field_hasTypeCastB hIB hwf.closed hwf.curIdx_lt hSt hET).1
  have hEtaEq := structEta_eq_nonRec1Field hIB hwf.closed hwf.curIdx_lt hSt hET
  refine ⟨by omega, [p0], by simp [hCvNf], fun i hi => ?_, by
    simp only [List.take_nil, List.nil_append, List.foldl_cons, List.foldl_nil]
    exact hEtaEq⟩
  have hi0 : i = 0 := by omega
  subst hi0
  exact ⟨hTrP0, F, hp0F⟩

/-- Clean `NoStrLit` specialization of `SfUnifiedCicMeta` for environments like raw `bs_kissat`
that declare `String` (`String.mk : Nat → String`) WITHOUT `Char`/`List`/`String.ofList`
(evading `obstruct_bs_kissat_not_stdStringPreludeOk` while preserving ALL 13 other fields!). -/
structure SfUnifiedCicMetaNoStrLit (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  castMeta : TcCastMeta InBound bud env oc lkenv
  trEnv : TrEnv' lkenv env
  defEqs_const_inv : DefEqsConstInvB bud env
  safe_defns : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef
  nat_const_of_lit : ∀ {U v Γ n A},
    HasTypeCastB InBound bud env oc U v Γ (trNatLit n) A → env.constants vNameNat ≠ none
  nat_const_of_succ : ∀ {U v Γ a A},
    HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A → env.constants vNameNat ≠ none
  nat_lit_ty : env.constants vNameNat ≠ none →
    ∀ n v, HasTypeCastB InBound bud env oc 0 v [] (trNatLit n) (.const vNameNat [])
  nat_type : env.constants vNameNat ≠ none →
    ∀ v, ∃ u, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc 0 v [] (.const vNameNat []) (.sort u)
  str_type : env.constants vNameString ≠ none →
    ∀ v, ∃ u, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc 0 v [] (.const vNameString []) (.sort u)
  nat_succ_ty : env.constants vNameNat ≠ none →
    ∀ v, HasTypeCastB InBound bud env oc 0 v [] vNatSucc
      (.forallE (.const vNameNat []) (.const vNameNat []))
  nat_succ_arg_ty_wf : ∀ {U v Γ a A},
    CtxWfCastB InBound bud env oc U v Γ →
    HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A →
    HasTypeCastB InBound bud env oc U v Γ a (.const vNameNat [])
  bool_true_no_us : ∀ {U v Γ us' A},
    HasTypeCastB InBound bud env oc U v Γ (.const vNameBoolTrue us') A → us' = []

/-- **Upgraded General-`oc` `SfMetaStructEtaWfMetaBundle`**:
replaces Wave-E5's `SfMetaIndWfMetaBundle` by dropping ALL 6 legacy restrictions:
- **GENERAL `oc`** (active `DeclOneCtorField` for `String` & `ByteArray`, NOT `oc = False`!),
- **ZERO `NoMultiFieldStruct`**,
- **ZERO `NoZeroIndexOneCtor`**,
- **ZERO `hasEta = false` (`hnoEta`)**,
- **ZERO `hNoEtaEnv`**,
- **ZERO unlinked `hKLink`!** -/
structure SfMetaStructEtaWfMetaBundle (InBound : Nat → Prop) (budSub bud : VBudget)
    (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (Hsem : SemHierarchy InBound) (Msem : VName → List Nat → Hsem.Val) : Prop where
  hIB : InBoundWf InBound
  htrEnv : TrEnvCastB InBound budSub bud env oc lkenv
  hPi : DefEqsPiInvCastB InBound bud env oc
  hApp : DefEqsAppInvCastB InBound bud env oc
  hConst : DefEqsConstInvB bud env
  hSort : DefEqsSortInvCastB InBound bud env
  hLam : DefEqsLamInvCastB InBound bud env oc
  hLam13 : DefEqsLamInv13 env
  hDefnBud : DefnConstImpliesDefEqB bud env
  hSafe : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef
  hNatLit : StdNatPreludeOk bud env
  hNatNe : env.constants vNameNat ≠ none
  hNatSep : Msem vNameNatZero [] ≠ dApp Hsem (Msem vNameNatSucc []) (Msem vNameNatZero [])
  hBoolTrue : ∀ ci, env.constants vNameBoolTrue = some ci → ci.uvars = 0
  hStructOk : StructProjEtaEnvOk InBound bud env oc lkenv
  h1F : AllFieldStructsNonRec1Field InBound bud env oc lkenv
  hEta1 : AllEtaStructsNonRec1Field InBound bud env oc lkenv
  hEtaNat : ∀ {sn iv cNm cv F_lk F},
    lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = true →
    iv.ctors = [cNm] → lkenv.find? cNm = some (.ctorInfo cv) →
    cv.toConstantVal.type = .forallE (lkStrName1 "a") F_lk (.const sn []) .default →
    (∀ lps Δ, TrExprS env lkenv lps Δ F_lk F) → F = .const vNameNat []
  hDepth0 : ∀ {sn iv cNm cv},
    lkenv.find? sn = some (.inductInfo iv) → iv.ctors = [cNm] →
    lkenv.find? cNm = some (.ctorInfo cv) → 0 < cv.numFields →
    iv.numParams = 0 ∧ iv.numIndices = 0 ∧ DStructDepth0 Hsem Msem (lkNameToVName sn)
  hHasProj0 : ∀ {sn iv}, lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
    iv.numParams = 0 ∧ ∃ cNm cv, iv.ctors = [cNm] ∧ lkenv.find? cNm = some (.ctorInfo cv) ∧
      0 < cv.numFields
  hCtorIn : ∀ {mkNm cv iv}, lkenv.find? mkNm = some (.ctorInfo cv) →
    lkenv.find? cv.induct = some (.inductInfo iv) → mkNm ∈ iv.ctors
  hDModel : DEnvModel Hsem bud env Msem
  hD1c : DOneCtorProjSem Hsem Msem oc
  hCr : ∀ v0, CrMetaStructEtaWf InBound bud env oc v0

theorem SfMetaStructEtaWfMetaBundle.to_deltaMetaWf {InBound budSub bud env oc lkenv v Hsem Msem}
    (B : SfMetaStructEtaWfMetaBundle InBound budSub bud env oc lkenv v Hsem Msem) :
    TcDeltaCastMetaWf InBound bud env oc lkenv :=
  tcDeltaCastMetaWf_of_nonRec1Field B.hIB B.htrEnv.wf_cast B.hPi B.hApp B.hConst B.hSort B.hLam
    B.h1F B.hCr

theorem SfMetaStructEtaWfMetaBundle.to_envProjMetaWf {InBound budSub bud env oc lkenv v Hsem Msem}
    (B : SfMetaStructEtaWfMetaBundle InBound budSub bud env oc lkenv v Hsem Msem) :
    TcEnvProjCastBMetaWf InBound bud env oc lkenv :=
  tcEnvProjCastBMetaWf_of_nonRec1Field Hsem B.hIB B.htrEnv B.hPi B.hStructOk B.hDModel B.hD1c
    B.h1F B.hDepth0 B.hHasProj0 (fun v0 => (B.hCr v0).pi_inj)

theorem SfMetaStructEtaWfMetaBundle.to_structMetaCoreWf
    {InBound budSub bud env oc lkenv v Hsem Msem}
    (B : SfMetaStructEtaWfMetaBundle InBound budSub bud env oc lkenv v Hsem Msem) :
    TcDefEqStructCastBMetaCoreWf InBound bud env oc lkenv v :=
  tcDefEqStructCastBMetaCoreWf_of_nonRec1Field Hsem B.hIB B.htrEnv.wf_cast B.hPi B.hApp B.hConst
    B.hSort B.hLam B.hDModel B.hD1c B.hNatLit B.hNatNe B.hNatSep B.hCtorIn B.h1F B.hEta1
    B.hEtaNat (fun hf he => by
      obtain ⟨_, _, _, _, cNm, cv, _, _, hct, hcv, _, _, hnf, _⟩ := B.hEta1 hf he
      exact (B.hDepth0 hf hct hcv (by omega)).2.2) B.hCr

theorem SfMetaStructEtaWfMetaBundle.to_trProjCastBCohWf
    {InBound budSub bud env oc lkenv v Hsem Msem}
    (B : SfMetaStructEtaWfMetaBundle InBound budSub bud env oc lkenv v Hsem Msem) :
    TrProjCastBCohWf InBound bud env oc lkenv :=
  trProjCastBCohWf_of_nonRec1Field B.to_deltaMetaWf.castMeta B.h1F (fun v0 => (B.hCr v0).pi_inj)

theorem SfMetaStructEtaWfMetaBundle.to_pi_spine_bound
    {InBound budSub bud env oc lkenv v Hsem Msem}
    (B : SfMetaStructEtaWfMetaBundle InBound budSub bud env oc lkenv v Hsem Msem)
    {U : Nat} {v0 : Nat → Nat} {Γ : List VExpr} {T : VExpr} :
    ∃ d : Nat, PiSpineBoundCastB InBound bud env oc U v0 d Γ T :=
  pi_spine_bound_of_dEnvModel_oc Hsem B.htrEnv.wf_cast.closed B.hDModel B.hD1c

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 AllEtaStructsNonRec1Field
#assert_std3 hasEta_ctor_arity_bound_of_dStructDepth0
#assert_std3 unit_like_struct_sound_of_nonUnit_nat
#assert_std3 unit_like_struct_sound_general_of_structEta
#assert_std3 ctor_field_tele_of_nonRec1Field
#assert_std3 lkExprNoLet
#assert_std3 lkExprNoLet_of_noLetProj
#assert_std3 TcDefEqStructCastBMetaCoreWf
#assert_std3 TcDefEqStructCastBMetaWf
#assert_std3 trExprS_defeq_coh_noLet_wf
#assert_std3 tcDefEqStructCastBMetaCoreWf_of_nonRec1Field
#assert_std3 eta_struct_rule_nonRec1Field_wf
#assert_std3 SfUnifiedCicMetaNoStrLit
#assert_std3 SfMetaStructEtaWfMetaBundle
#assert_std3 SfMetaStructEtaWfMetaBundle.to_deltaMetaWf
#assert_std3 SfMetaStructEtaWfMetaBundle.to_envProjMetaWf
#assert_std3 SfMetaStructEtaWfMetaBundle.to_structMetaCoreWf
#assert_std3 SfMetaStructEtaWfMetaBundle.to_trProjCastBCohWf
#assert_std3 SfMetaStructEtaWfMetaBundle.to_pi_spine_bound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
