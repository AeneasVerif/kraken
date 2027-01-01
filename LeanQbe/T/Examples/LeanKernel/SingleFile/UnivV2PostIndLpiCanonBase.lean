/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitCanon
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Let/Proj/Iota/Quot/Eta/ProofIrrel Zero-Hyp — Shard 3a:
  Canonicalization Base Helpers (`SingleFile/UnivV2PostIndLpiCanonBase`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

Exports `v2PiLpiLkEnvRel`, `.proj`-free `TrExprS` transport (`v2LpiNoProj`, `v2Lpi_trExprS_noProj`,
`v2Lpi_ind_noProj`), inductive freshness / flag preservation (`v2Lpi_addInduct_pres_const_ok`,
`v2Lpi_ind_pres_old_flags`, `v2Lpi_addInduct_pres_litTab`), canonical `Eq.{u}` `[1] ∨ [0]`
`okInd` upgrade (`v2Lpi_eq_upgrade_s13`, `v2Lpi_eq_quotCheck_true`), and canonical `Nat` /
`ByteArray` `vdC` matching lemmas (`v2Lpi_nat_vdC_eq`, `v2Lpi_ba_vdC_eq`).
-/

set_option autoImplicit false

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PostIndLpiCanonBase leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiCanonBase

open Core.Spec Core.Name
open Env.Decl Env.Spec Env.InductiveCicBridge Env.DeclCicBridge
open Env.QuotProofs (lkQuotCheckEqTypePure)
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
  LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open UnivKissatGEnvEnv (vNameByteArray vNameByteArrayMk)
open UnivV2SimpleIndExtractTop (v2Stage1CheckOk v2Stage3CheckOk)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2All5ZeroHypDom (v2All5ZeroHypIndDecl v2All5ZeroHypZeroParamInd
  v2All5ZeroHypParam6Ind v2All5ZeroHypCtorOk)
open UnivV2All5ZeroHypIndSpec (v2All5ZeroHypNameEq_eq v2All5ZeroHypExprEq_eq
  v2All5ZeroHypIndDeclEq_eq)
open UnivV2MultiIndQuotDom (v2MiqIsCanonNatDecl v2MiqIsCanonEqDecl v2MiqIsCanonStringDecl
  v2MiqIsCanonByteArrayDecl v2MiqExtraIndDecl v2MiqIndDecl)
open UnivV2PostIndLitTc
open UnivV2PostIndLitDom (v2PiLitIndDecl v2PiLitIsNativeBinWpDecl)
open UnivV2PostIndLpiTcBase

/-! ## 1. Shadow `LkEnv` Relation & `.proj`-Free Transport -/

public section

/-- Shadow `LkEnv` relation between runtime `lkenv` and canonical `lkenvC`. -/
@[expose] def v2PiLpiLkEnvRel (lkenv lkenvC : LkEnv) : Prop :=
  lkenv.quotInit = lkenvC.quotInit ∧
  (∀ nm, lkenv.find? nm = none ↔ lkenvC.find? nm = none) ∧
  (∀ iv uEq, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
    (Env.QuotProofs.lkExpectedEqType uEq).eqv iv.toConstantVal.type = true →
    lkQuotCheckEqTypePure lkenvC = true ∧
    (∀ ivC, lkenvC.find? (lkStrName1 "Eq") = some (.inductInfo ivC) →
      ivC.ctors = [lkStrName2 "Eq" "refl"]))

theorem v2PiLpiLkEnvRel_refl_noEq {lkenv : LkEnv}
    (hNoEq : lkenv.find? (lkStrName1 "Eq") = none) : v2PiLpiLkEnvRel lkenv lkenv :=
  ⟨rfl, fun _ => Iff.rfl, fun _ _ h => by rw [hNoEq] at h; cases h⟩

theorem v2PiLpiLkEnvRel_envFreshAligned {lkenv lkenvC : LkEnv} {env : Spec.VEnv}
    (hRel : v2PiLpiLkEnvRel lkenv lkenvC) (hFrC : EnvFreshAligned lkenvC env) :
    EnvFreshAligned lkenv env :=
  fun nm h => hFrC nm ((hRel.2.1 nm).mp h)

/-- Structural predicate checking that an `LkExpr` contains no `.proj` nodes. -/
@[expose] def v2LpiNoProj : LkExpr → Bool
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => true
  | .app f a => v2LpiNoProj f && v2LpiNoProj a
  | .lam _ d b _ | .forallE _ d b _ => v2LpiNoProj d && v2LpiNoProj b
  | .letE _ t v b _ => v2LpiNoProj t && v2LpiNoProj v && v2LpiNoProj b
  | .mdata _ e => v2LpiNoProj e
  | .proj _ _ _ => false

theorem v2Lpi_trExprS_noProj {env : Spec.VEnv} {lkenv1 lkenv2 : LkEnv} {lps : List LkName} :
    ∀ {Δ e e'}, v2LpiNoProj e = true → TrExprS env lkenv1 lps Δ e e' →
      TrExprS env lkenv2 lps Δ e e'
  | _, _, _, _, .bvar h => .bvar h
  | _, _, _, _, .fvar h => .fvar h
  | _, _, _, _, .sort h => .sort h
  | _, _, _, _, .const h => .const h
  | _, _, _, hnp, .app hf ha => by
    simp only [v2LpiNoProj, Bool.and_eq_true] at hnp
    exact .app (v2Lpi_trExprS_noProj hnp.1 hf) (v2Lpi_trExprS_noProj hnp.2 ha)
  | _, _, _, hnp, .lam hd hb => by
    simp only [v2LpiNoProj, Bool.and_eq_true] at hnp
    exact .lam (v2Lpi_trExprS_noProj hnp.1 hd) (v2Lpi_trExprS_noProj hnp.2 hb)
  | _, _, _, hnp, .forallE hd hb => by
    simp only [v2LpiNoProj, Bool.and_eq_true] at hnp
    exact .forallE (v2Lpi_trExprS_noProj hnp.1 hd) (v2Lpi_trExprS_noProj hnp.2 hb)
  | _, _, _, hnp, .letE ht hv hty hval hb => by
    simp only [v2LpiNoProj, Bool.and_eq_true] at hnp
    exact .letE (v2Lpi_trExprS_noProj hnp.1.1 ht) (v2Lpi_trExprS_noProj hnp.1.2 hv)
      hty hval (v2Lpi_trExprS_noProj hnp.2 hb)
  | _, _, _, _, .lit => .lit
  | _, _, _, hnp, .mdata h => .mdata (v2Lpi_trExprS_noProj hnp h)
  | _, _, _, hnp, .proj _ _ _ => by cases hnp

theorem v2Lpi_ind_noProj {hasNat hasEqRefl : Bool} {tab : V2PiLitSymTab}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (h : v2PiLitIndDecl hasNat hasEqRefl tab (.inductDecl lps np [lkIt] false) = true) :
    v2LpiNoProj lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2LpiNoProj c.type = true := by
  unfold v2PiLitIndDecl at h
  rcases Bool.or_eq_true_iff.mp h with hMiq | hNb
  · unfold v2MiqIndDecl at hMiq
    rcases Bool.or_eq_true_iff.mp hMiq with hA5 | hEx
    · unfold v2All5ZeroHypIndDecl at hA5
      rcases Bool.or_eq_true_iff.mp hA5 with hZ | hP6
      · cases np with | succ _ => simp [v2All5ZeroHypZeroParamInd] at hZ | zero =>
        simp only [v2All5ZeroHypZeroParamInd, Bool.and_eq_true, List.all_eq_true] at hZ
        refine ⟨?_, fun c hc => ?_⟩
        · cases ht : lkIt.type with
          | sort _ => rfl
          | _ => rw [ht] at hZ; simp at hZ
        · have hco := hZ.1.1.1.1.1.2 c hc; unfold v2All5ZeroHypCtorOk at hco
          cases hct : c.type with
          | const _ _ => rfl
          | forallE _ d b _ =>
            rw [hct] at hco; simp only [Bool.and_eq_true] at hco
            rw [v2All5ZeroHypExprEq_eq hco.1, v2All5ZeroHypExprEq_eq hco.2]; rfl
          | _ => rw [hct] at hco; cases hco
      · unfold v2All5ZeroHypParam6Ind at hP6; simp only [Bool.or_eq_true] at hP6
        rcases hP6 with ((((hE | hE) | hE) | hE) | hE) | hE <;>
          (have hEq := v2All5ZeroHypIndDeclEq_eq hE; injection hEq with _ _ hts _;
           injection hts with hit _; subst hit;
           exact ⟨by t_kernel_rfl, fun c hc =>
             List.all_eq_true.mp (by t_kernel_rfl : List.all _ (fun x => v2LpiNoProj x.type) = true)
               c hc⟩)
    · unfold v2MiqExtraIndDecl at hEx; simp only [Bool.or_eq_true, Bool.and_eq_true] at hEx
      rcases hEx with (⟨_, hE⟩ | hN) | ⟨_, hS | hB⟩
      · cases lps with
        | nil => cases hE
        | cons u tl => cases tl with | cons _ _ => cases hE | nil =>
        cases np with | zero => cases hE | succ n1 => cases n1 with | zero => cases hE | succ n2 =>
        cases n2 with | succ _ => cases hE | zero =>
        simp only [v2MiqIsCanonEqDecl, Bool.and_eq_true] at hE
        refine ⟨?_, fun c hc => ?_⟩
        · have hT := hE.1.2; split at hT
          · rename_i hTeq; rw [hTeq]; rfl
          · cases hT
        · have hC := hE.2; split at hC
          · rename_i c0 hcs; rw [hcs, List.mem_singleton] at hc; subst hc
            simp only [Bool.and_eq_true] at hC
            have hCt := hC.2; split at hCt
            · rename_i hCteq; rw [hCteq]; rfl
            · cases hCt
          · cases hC
      · cases lps with | cons _ _ => cases hN | nil => cases np with | succ _ => cases hN | zero =>
        simp only [v2MiqIsCanonNatDecl, Bool.and_eq_true] at hN
        refine ⟨by rw [v2All5ZeroHypExprEq_eq hN.1.1.1.1.1.1.2]; rfl, fun c hc => ?_⟩
        cases hcs : lkIt.ctors with
        | nil => rw [hcs] at hc; cases hc
        | cons c0 tl =>
          cases tl with
          | nil => rw [hcs] at hN; simp at hN
          | cons c1 tl2 =>
            cases tl2 with
            | cons _ _ => rw [hcs] at hN; simp at hN
            | nil =>
              rw [hcs] at hN hc; dsimp only at hN
              simp only [Bool.and_eq_true] at hN
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl
              · rw [v2All5ZeroHypExprEq_eq hN.2.1.1.2]; rfl
              · cases hct : c.type with
                | forallE _ d b _ =>
                  rw [hct] at hN; simp only [Bool.and_eq_true] at hN
                  rw [v2All5ZeroHypExprEq_eq hN.2.2.1, v2All5ZeroHypExprEq_eq hN.2.2.2]; rfl
                | _ => rw [hct] at hN; simp at hN
      · cases lps with | cons _ _ => cases hS | nil => cases np with | succ _ => cases hS | zero =>
        simp only [v2MiqIsCanonStringDecl, Bool.and_eq_true] at hS
        refine ⟨by rw [v2All5ZeroHypExprEq_eq hS.1.1.1.1.1.1.2]; rfl, fun c hc => ?_⟩
        cases hcs : lkIt.ctors with
        | nil => rw [hcs] at hc; cases hc
        | cons c0 tl =>
          cases tl with
          | cons _ _ => rw [hcs] at hS; simp at hS
          | nil =>
            rw [hcs] at hS hc; dsimp only at hS; simp only [Bool.and_eq_true] at hS
            simp only [List.mem_singleton] at hc; subst hc
            cases hct : c.type with
            | forallE _ d b _ =>
              rw [hct] at hS; simp only [Bool.and_eq_true] at hS
              rw [v2All5ZeroHypExprEq_eq hS.2.2.1, v2All5ZeroHypExprEq_eq hS.2.2.2]; rfl
            | _ => rw [hct] at hS; simp at hS
      · cases lps with | cons _ _ => cases hB | nil => cases np with | succ _ => cases hB | zero =>
        simp only [v2MiqIsCanonByteArrayDecl, Bool.and_eq_true] at hB
        refine ⟨by rw [v2All5ZeroHypExprEq_eq hB.1.1.1.1.1.1.2]; rfl, fun c hc => ?_⟩
        cases hcs : lkIt.ctors with
        | nil => rw [hcs] at hc; cases hc
        | cons c0 tl =>
          cases tl with
          | cons _ _ => rw [hcs] at hB; simp at hB
          | nil =>
            rw [hcs] at hB hc; dsimp only at hB; simp only [Bool.and_eq_true] at hB
            simp only [List.mem_singleton] at hc; subst hc
            cases hct : c.type with
            | forallE _ d b _ =>
              rw [hct] at hB; simp only [Bool.and_eq_true] at hB
              rw [v2All5ZeroHypExprEq_eq hB.2.2.1, v2All5ZeroHypExprEq_eq hB.2.2.2]; rfl
            | _ => rw [hct] at hB; simp at hB
  · simp only [Bool.and_eq_true] at hNb; have hW := hNb.2
    cases lps with | cons _ _ => cases hW | nil => cases np with | succ _ => cases hW | zero =>
    simp only [v2PiLitIsNativeBinWpDecl, Bool.and_eq_true] at hW
    refine ⟨?_, fun c hc => ?_⟩
    · cases ht : lkIt.type with
      | forallE _ d0 b0 _ =>
        rw [ht] at hW; cases b0 with
        | forallE _ d1 b1 _ =>
          cases b1 with
          | forallE _ d2 b2 _ =>
            cases b2 with
            | forallE _ d3 b3 _ =>
              cases b3 with
              | sort l =>
                cases l with
                | zero =>
                  simp only [Bool.and_eq_true] at hW
                  rw [v2All5ZeroHypExprEq_eq hW.1.2.1.1.1, v2All5ZeroHypExprEq_eq hW.1.2.1.1.2,
                    v2All5ZeroHypExprEq_eq hW.1.2.1.2, v2All5ZeroHypExprEq_eq hW.1.2.2]; rfl
                | _ => simp at hW
              | _ => simp at hW
            | _ => simp at hW
          | _ => simp at hW
        | _ => simp at hW
      | _ => rw [ht] at hW; simp at hW
    · have hC := hW.2; split at hC
      · rename_i c0 hcs; rw [hcs, List.mem_singleton] at hc; subst hc
        simp only [Bool.and_eq_true] at hC
        have hCt := hC.2; split at hCt
        · rename_i hCteq; rw [hCteq]; rfl
        · cases hCt
      · cases hC

end

/-! ## 2. Inductive Freshness, Budget Preservation, & Canonical `Nat`/`Eq`/`ByteArray` Lemmas -/

private def lpic_vname_depth : VName → Nat
  | .anonymous => 0
  | .str p _ => 1 + lpic_vname_depth p
  | .num p _ => 1 + lpic_vname_depth p

private theorem lpic_hasConst_apps_true {p : VName → Bool} {f : VExpr} {as : List VExpr}
    (hf : f.hasConst p = true) : (VExpr.apps f as).hasConst p = true := by
  induction as generalizing f with
  | nil => exact hf
  | cons a rest ih => exact ih (by simp [VExpr.hasConst, hf])

private theorem lpic_hasConst_lams_true {p : VName → Bool} {tele : List VExpr} {b : VExpr}
    (hb : b.hasConst p = true) : (VExpr.lams tele b).hasConst p = true := by
  induction tele with
  | nil => exact hb
  | cons _ rest ih =>
    unfold VExpr.lams at ih ⊢
    simp only [List.foldr_cons, VExpr.hasConst, ih, Bool.or_true]

private theorem lpic_hasConst_foralls_true {p : VName → Bool} {tele : List VExpr} {b : VExpr}
    (hb : b.hasConst p = true) : (VExpr.foralls tele b).hasConst p = true := by
  induction tele with
  | nil => exact hb
  | cons _ rest ih =>
    unfold VExpr.foralls at ih ⊢
    simp only [List.foldr_cons, VExpr.hasConst, ih, Bool.or_true]

private theorem lpic_vCtorFieldsWFB_mono {InBound : Nat → Prop} {b1 b2 : VBudget}
    {vd : VInductDecl} {env : Spec.VEnv} {v : Nat → Nat} (hb : b1.LE b2) :
    ∀ {fi Γ fs us}, VCtorFieldsWFB InBound b1 vd env v fi Γ fs us →
      VCtorFieldsWFB InBound b2 vd env v fi Γ fs us
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h1 h2 h3 h4 h5 h6 =>
    .cons h1 h2 h3 (h4.mono_env hb (Spec.VEnv.le_refl _)) h5 (lpic_vCtorFieldsWFB_mono hb h6)

private theorem lpic_vIndexArgsWFB_mono {InBound : Nat → Prop} {b1 b2 : VBudget}
    {env : Spec.VEnv} {U P F : Nat} {v : Nat → Nat} (hb : b1.LE b2) :
    ∀ {Γ prev args tele}, VIndexArgsWFB InBound b1 env U P F v Γ prev args tele →
      VIndexArgsWFB InBound b2 env U P F v Γ prev args tele
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h1 h2 =>
    .cons (h1.mono_env hb (Spec.VEnv.le_refl _)) (lpic_vIndexArgsWFB_mono hb h2)

private theorem lpic_vForalls_eq_forallE {ts : List VExpr} {b d0 b0 : VExpr}
    (hb : ∀ x y, b ≠ .forallE x y) (h : VExpr.foralls ts b = .forallE d0 b0) :
    ∃ rest, ts = d0 :: rest ∧ VExpr.foralls rest b = b0 := by
  cases ts with
  | nil => exact False.elim (hb d0 b0 h)
  | cons a rest =>
    simp only [VExpr.foralls, List.foldr_cons, VExpr.forallE.injEq] at h
    exact ⟨rest, by rw [h.1], h.2⟩

private theorem lpic_vForalls_eq_not_forallE {ts : List VExpr} {b e : VExpr}
    (he : ∀ x y, e ≠ .forallE x y) (h : VExpr.foralls ts b = e) : ts = [] ∧ b = e := by
  cases ts with | nil => exact ⟨rfl, h⟩ | cons _ _ => exact False.elim (he _ _ h.symm)

public section

theorem v2Lpi_vname_ne_mkRec (nm : VName) : nm ≠ nm.mkRec := by
  intro h; have h1 := congrArg lpic_vname_depth h
  have h2 : lpic_vname_depth nm.mkRec = 1 + lpic_vname_depth nm := rfl
  rw [h2] at h1; omega

theorem v2Lpi_allDefEqs_fresh {env : Spec.VEnv} {vdE : VInductDecl} {df : VDefEq}
    (hwfE : vdE.WF env)
    (hLhsOld : df.lhs.hasConst (fun n => (env.constants n).isNone) = false)
    (hTyOld : df.type.hasConst (fun n => (env.constants n).isNone) = false) :
    ¬ (df ∈ vdE.iotaDefEqs ∨ df ∈ vdE.kDefEq?.toList) ∧
    ¬ (df ∈ vdE.structEtaDefEq?.toList ∨ df ∈ vdE.projRedDefEqs ∨
       df ∈ vdE.unitEqDefEq?.toList) := by
  have hRecFresh : ∀ it ∈ vdE.types, (env.constants it.name.mkRec).isNone = true := fun it hit => by
    have hmem : it.name.mkRec ∈ vdE.allDeclaredNames :=
      List.mem_append_right _ (List.mem_map_of_mem hit)
    rw [hwfE.names_fresh _ hmem]; rfl
  have hIndFresh : ∀ it ∈ vdE.types, (env.constants it.name).isNone = true := fun it hit => by
    have hmem : it.name ∈ vdE.allDeclaredNames :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hit))
    rw [hwfE.names_fresh _ hmem]; rfl
  have hIota : df ∉ vdE.iotaDefEqs := by
    intro hm; unfold VInductDecl.iotaDefEqs at hm
    have go : ∀ mi xs, df ∈ VInductDecl.iotaDefEqs.go vdE mi xs →
        ∃ d mi' it ct, it ∈ vdE.types ∧ df = vdE.mkIotaDefEq d mi' it ct := by
      intro mi xs; induction xs generalizing mi with
      | nil => intro h; cases h
      | cons p rest ih =>
        rcases p with ⟨d, ct⟩; intro h; unfold VInductDecl.iotaDefEqs.go at h
        cases hget : vdE.types[d]? with
        | none => rw [hget] at h; exact ih _ h
        | some it =>
          rw [hget] at h; rcases List.mem_cons.mp h with rfl | htl
          · exact ⟨d, mi, it, ct, List.mem_of_getElem? hget, rfl⟩
          · exact ih _ htl
    obtain ⟨d, mi', it, ct, hit, hEq⟩ := go 0 vdE.allCtors hm
    have hT : df.lhs.hasConst (fun n => (env.constants n).isNone) = true := by
      rw [hEq]; exact lpic_hasConst_lams_true (lpic_hasConst_apps_true (hRecFresh it hit))
    rw [hT] at hLhsOld; cases hLhsOld
  have hK : df ∉ vdE.kDefEq?.toList := by
    intro hm; simp only [Option.mem_toList] at hm; unfold VInductDecl.kDefEq? at hm
    split at hm; · cases hm
    cases hts : vdE.types with | nil => rw [hts] at hm; cases hm | cons it tl =>
    cases tl with | cons _ _ => rw [hts] at hm; cases hm | nil =>
    rw [hts] at hm; dsimp only at hm
    cases hcs : it.ctors with | nil => rw [hcs] at hm; cases hm | cons ct tl2 =>
    cases tl2 with | cons _ _ => rw [hcs] at hm; cases hm | nil =>
    rw [hcs] at hm; dsimp only at hm; injection hm with hEq
    have hT : df.lhs.hasConst (fun n => (env.constants n).isNone) = true := by
      rw [← hEq]; exact lpic_hasConst_lams_true
        (lpic_hasConst_apps_true (hRecFresh it (hts ▸ List.mem_cons_self)))
    rw [hT] at hLhsOld; cases hLhsOld
  have hEta : df ∉ vdE.structEtaDefEq?.toList := by
    intro hm; simp only [Option.mem_toList] at hm; unfold VInductDecl.structEtaDefEq? at hm
    split at hm; · cases hm
    cases hts : vdE.types with | nil => rw [hts] at hm; cases hm | cons it tl =>
    cases tl with | cons _ _ => rw [hts] at hm; cases hm | nil =>
    rw [hts] at hm; dsimp only at hm
    cases hcs : it.ctors with | nil => rw [hcs] at hm; cases hm | cons ct tl2 =>
    cases tl2 with | cons _ _ => rw [hcs] at hm; cases hm | nil =>
    rw [hcs] at hm; dsimp only at hm; injection hm with hEq
    have hT : df.type.hasConst (fun n => (env.constants n).isNone) = true := by
      rw [← hEq]; exact lpic_hasConst_foralls_true
        (lpic_hasConst_apps_true (hIndFresh it (hts ▸ List.mem_cons_self)))
    rw [hT] at hTyOld; cases hTyOld
  have hProj : df ∉ vdE.projRedDefEqs := by
    intro hm; unfold VInductDecl.projRedDefEqs at hm; split at hm; · cases hm
    cases hts : vdE.types with | nil => rw [hts] at hm; cases hm | cons it tl =>
    cases tl with | cons _ _ => rw [hts] at hm; cases hm | nil =>
    rw [hts] at hm; dsimp only at hm
    cases hcs : it.ctors with | nil => rw [hcs] at hm; cases hm | cons ct tl2 =>
    cases tl2 with | cons _ _ => rw [hcs] at hm; cases hm | nil =>
    rw [hcs] at hm; dsimp only at hm
    obtain ⟨i, _, hEq⟩ := List.mem_map.mp hm
    have hT : df.lhs.hasConst (fun n => (env.constants n).isNone) = true := by
      rw [← hEq]; exact lpic_hasConst_lams_true
        (lpic_hasConst_apps_true (hRecFresh it (hts ▸ List.mem_cons_self)))
    rw [hT] at hLhsOld; cases hLhsOld
  have hUnit : df ∉ vdE.unitEqDefEq?.toList := by
    intro hm; simp only [Option.mem_toList] at hm; unfold VInductDecl.unitEqDefEq? at hm
    split at hm; · cases hm
    cases hts : vdE.types with | nil => rw [hts] at hm; cases hm | cons it tl =>
    cases tl with | cons _ _ => rw [hts] at hm; cases hm | nil =>
    rw [hts] at hm; dsimp only at hm; injection hm with hEq
    have hT : df.type.hasConst (fun n => (env.constants n).isNone) = true := by
      rw [← hEq]; exact lpic_hasConst_foralls_true
        (lpic_hasConst_apps_true (hIndFresh it (hts ▸ List.mem_cons_self)))
    rw [hT] at hTyOld; cases hTyOld
  exact ⟨fun h => h.elim hIota hK, fun h => h.elim hEta (fun h2 => h2.elim hProj hUnit)⟩

theorem v2Lpi_addInduct_pres_const_ok {env : Spec.VEnv} {budSub : VBudget}
    {vdE : VInductDecl} {okInd : List Nat → Prop} {c : VName} {ci : VConstant} {us : List Nat}
    (hwfE : vdE.WF env) (hC : env.constants c = some ci) (hOk : budSub.okConst c us) :
    (addInductBudget (InBound := fun k => k ≤ 8) budSub vdE okInd).okConst c us := by
  have hNot : c ∉ vdE.allDeclaredNames := fun hm => by
    have hNone := hwfE.names_fresh c hm; rw [hC] at hNone; cases hNone
  have h1 : (vdE.indNames.contains c ||
      (vdE.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c) = false := by
    simp only [Bool.or_eq_false_iff]
    refine ⟨Bool.eq_false_iff.mpr fun hm => hNot ?_, Bool.eq_false_iff.mpr fun hm => hNot ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.contains_iff_mem.mp hm))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.contains_iff_mem.mp hm))
  have h2 : (vdE.types.map fun it => it.name.mkRec).contains c = false :=
    Bool.eq_false_iff.mpr fun hm => hNot (List.mem_append_right _ (List.contains_iff_mem.mp hm))
  dsimp only [addInductBudget]; rw [h1, h2]; exact hOk

theorem v2Lpi_addInduct_pres_defeq_ok {env : Spec.VEnv} {budSub : VBudget}
    {vdE : VInductDecl} {okInd : List Nat → Prop} {df : VDefEq} {us : List Nat}
    (hwfE : vdE.WF env)
    (hLhs : df.lhs.hasConst (fun n => (env.constants n).isNone) = false)
    (hTy : df.type.hasConst (fun n => (env.constants n).isNone) = false)
    (hOk : budSub.okDefEq df us) :
    (addInductBudget (InBound := fun k => k ≤ 8) budSub vdE okInd).okDefEq df us := by
  have ⟨h1, h2⟩ := v2Lpi_allDefEqs_fresh hwfE hLhs hTy
  dsimp only [addInductBudget]; rw [ite_eq_right h1, ite_eq_right h2]; exact hOk

theorem v2Lpi_ind_pres_old_flags {st : V2PiLpiSymTab} {budSub : VBudget} {env : Spec.VEnv}
    {lkenvC lkenvC' : LkEnv} {vdE : VInductDecl} {okInd : List Nat → Prop}
    (hUses : EnvUsesOnlyDeclared env)
    (hSt0 : v2PiLpiSymTabInv st budSub env lkenvC) (hwfE : vdE.WF env)
    (hleE : env.LE (vdE.addInduct env))
    (hPresLk : ∀ nm ci, lkenvC.find? nm = some ci → lkenvC'.find? nm = some ci) :
    let budSub' := addInductBudget (InBound := fun k => k ≤ 8) budSub vdE okInd
    let env' := vdE.addInduct env
    (st.1.1 = true →
      env'.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
      env'.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧
      env'.constants vNameNatSucc =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
      env'.constants vNameNat.mkRec = some ⟨1, v2LpiNatRecTypeLit.toVExpr⟩ ∧
      budSub'.okConst vNameNat [] ∧ budSub'.okConst vNameNatZero [] ∧
      budSub'.okConst vNameNatSucc [] ∧
      env'.defeqs v2LpiNatIotaZeroDefEq ∧ env'.defeqs v2LpiNatIotaSuccDefEq ∧
      (∀ u, u ≤ 8 → budSub'.okConst vNameNat.mkRec [u] ∧
        budSub'.okDefEq v2LpiNatIotaZeroDefEq [u] ∧
        budSub'.okDefEq v2LpiNatIotaSuccDefEq [u])) ∧
    (st.1.2.1 = true →
      env'.constants vNameEq = some ⟨1, vEqType⟩ ∧
      env'.constants vNameEqRefl = some ⟨1, vEqReflType⟩ ∧
      env'.constants vNameEq.mkRec = some ⟨2, v2LpiEqRecTypeLit.toVExpr⟩ ∧
      budSub'.okConst vNameEq [1] ∧ budSub'.okConst vNameEq [0] ∧
      budSub'.okConst vNameEqRefl [1] ∧ budSub'.okConst vNameEqRefl [0] ∧
      env'.defeqs v2LpiEqIotaDefEq ∧
      (∀ u, u ≤ 8 → budSub'.okConst vNameEq.mkRec [u, 1] ∧ budSub'.okConst vNameEq.mkRec [u, 0] ∧
        budSub'.okDefEq v2LpiEqIotaDefEq [u, 1] ∧ budSub'.okDefEq v2LpiEqIotaDefEq [u, 0])) ∧
    (st.1.2.2.1 = true →
      env'.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
      env'.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ ∧
      env'.constants vNameByteArrayMk =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ ∧
      env'.constants vNameByteArray.mkRec = some ⟨1, v2LpiByteArrayRecTypeLit.toVExpr⟩ ∧
      budSub'.okConst vNameNat [] ∧ budSub'.okConst vNameByteArray [] ∧
      budSub'.okConst vNameByteArrayMk [] ∧ env'.defeqs v2LpiByteArrayIotaDefEq ∧
      (∀ u, u ≤ 8 → budSub'.okConst vNameByteArray.mkRec [u] ∧
        budSub'.okDefEq v2LpiByteArrayIotaDefEq [u]) ∧
      ∃ (iv : LkInductiveVal) (cv : LkConstructorVal),
        lkenvC'.find? (lkStrName1 "ByteArray") = some (.inductInfo iv) ∧
        iv.ctors = [lkStrName2 "ByteArray" "mk"] ∧ iv.numParams = 0 ∧ iv.numIndices = 0 ∧
        lkenvC'.find? (lkStrName2 "ByteArray" "mk") = some (.ctorInfo cv) ∧
        cv.induct = lkStrName1 "ByteArray" ∧ cv.numParams = 0 ∧ cv.numFields = 1) ∧
    (st.1.2.2.2 = true →
      QuotInitialized env' ∧
      (∀ u, u ≤ 8 → budSub'.okConst vNameQuot [u] ∧ budSub'.okConst vNameQuotMk [u] ∧
        budSub'.okConst vNameQuotInd [u] ∧ budSub'.okDefEq vQuotIndDefEq [u]) ∧
      (∀ u w, u ≤ 8 → w ≤ 8 → budSub'.okConst vNameQuotLift [u, w] ∧
        budSub'.okDefEq vQuotLiftDefEq [u, w])) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨hN, hZ, hS, hR, oN, oZ, oS, dZ, dS, oR⟩ := hSt0.2.1 h
    have uZ := hUses.2 _ dZ; have uS := hUses.2 _ dS
    exact ⟨hleE.1 _ _ hN, hleE.1 _ _ hZ, hleE.1 _ _ hS, hleE.1 _ _ hR,
      v2Lpi_addInduct_pres_const_ok hwfE hN oN, v2Lpi_addInduct_pres_const_ok hwfE hZ oZ,
      v2Lpi_addInduct_pres_const_ok hwfE hS oS, hleE.2 _ dZ, hleE.2 _ dS,
      fun u hu => ⟨v2Lpi_addInduct_pres_const_ok hwfE hR (oR u hu).1,
        v2Lpi_addInduct_pres_defeq_ok hwfE uZ.1 uZ.2.2 (oR u hu).2.1,
        v2Lpi_addInduct_pres_defeq_ok hwfE uS.1 uS.2.2 (oR u hu).2.2⟩⟩
  · obtain ⟨hE, hRf, hR, oE1, oE0, oRf1, oRf0, dE, oR⟩ := hSt0.2.2.1 h
    have uE := hUses.2 _ dE
    exact ⟨hleE.1 _ _ hE, hleE.1 _ _ hRf, hleE.1 _ _ hR,
      v2Lpi_addInduct_pres_const_ok hwfE hE oE1, v2Lpi_addInduct_pres_const_ok hwfE hE oE0,
      v2Lpi_addInduct_pres_const_ok hwfE hRf oRf1, v2Lpi_addInduct_pres_const_ok hwfE hRf oRf0,
      hleE.2 _ dE, fun u hu => ⟨v2Lpi_addInduct_pres_const_ok hwfE hR (oR u hu).1,
        v2Lpi_addInduct_pres_const_ok hwfE hR (oR u hu).2.1,
        v2Lpi_addInduct_pres_defeq_ok hwfE uE.1 uE.2.2 (oR u hu).2.2.1,
        v2Lpi_addInduct_pres_defeq_ok hwfE uE.1 uE.2.2 (oR u hu).2.2.2⟩⟩
  · obtain ⟨hN, hBA, hMk, hR, oN, oBA, oMk, dBA, oR, iv, cv, hIv, hCt, hNp, hNi, hCv, hIn, hCp,
      hCf⟩ := hSt0.2.2.2.1 h
    have uB := hUses.2 _ dBA
    exact ⟨hleE.1 _ _ hN, hleE.1 _ _ hBA, hleE.1 _ _ hMk, hleE.1 _ _ hR,
      v2Lpi_addInduct_pres_const_ok hwfE hN oN, v2Lpi_addInduct_pres_const_ok hwfE hBA oBA,
      v2Lpi_addInduct_pres_const_ok hwfE hMk oMk, hleE.2 _ dBA,
      fun u hu => ⟨v2Lpi_addInduct_pres_const_ok hwfE hR (oR u hu).1,
        v2Lpi_addInduct_pres_defeq_ok hwfE uB.1 uB.2.2 (oR u hu).2⟩,
      iv, cv, hPresLk _ _ hIv, hCt, hNp, hNi, hPresLk _ _ hCv, hIn, hCp, hCf⟩
  · obtain ⟨⟨hQ, hMk, hL, hI, dL, dI⟩, o1, o2⟩ := hSt0.2.2.2.2 h
    have uL := hUses.2 _ dL; have uI := hUses.2 _ dI
    exact ⟨⟨hleE.1 _ _ hQ, hleE.1 _ _ hMk, hleE.1 _ _ hL, hleE.1 _ _ hI, hleE.2 _ dL, hleE.2 _ dI⟩,
      fun u hu => ⟨v2Lpi_addInduct_pres_const_ok hwfE hQ (o1 u hu).1,
        v2Lpi_addInduct_pres_const_ok hwfE hMk (o1 u hu).2.1,
        v2Lpi_addInduct_pres_const_ok hwfE hI (o1 u hu).2.2.1,
        v2Lpi_addInduct_pres_defeq_ok hwfE uI.1 uI.2.2 (o1 u hu).2.2.2⟩,
      fun u w hu hw => ⟨v2Lpi_addInduct_pres_const_ok hwfE hL (o2 u w hu hw).1,
        v2Lpi_addInduct_pres_defeq_ok hwfE uL.1 uL.2.2 (o2 u w hu hw).2⟩⟩

theorem v2Lpi_addInduct_pres_litTab {tab : V2PiLitSymTab} {budSub : VBudget}
    {env : Spec.VEnv} {lkenv' : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {vIt : VInductType} {vdE : VInductDecl} {okInd : List Nat → Prop}
    (hUses : EnvUsesOnlyDeclared env)
    (hTab0 : v2PiLitSymTabInv tab budSub env)
    (hOk1 : okInd (List.replicate lps.length 1))
    (hOk0 : lps = [] → okInd [])
    (hUv : vdE.uvars = lps.length) (hTy : vdE.types = [vIt])
    (hNm : vIt.name = lkNameToVName lkIt.name)
    (hCMap : vIt.ctors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name))
    (hwfE : vdE.WF env) (hleE : env.LE (vdE.addInduct env))
    (hIndTr : TrExprS (vdE.addIndTypes env) lkenv' lps .empty lkIt.type (vdE.indTypeExpr vIt))
    (hCtTr : ∀ (i : Nat) (hi1 : i < lkIt.ctors.length) (hi2 : i < vIt.ctors.length),
      TrExprS (vdE.addIndTypes env) lkenv' lps .empty (lkIt.ctors[i]'hi1).type
        (vdE.ctorTypeExpr vIt (vIt.ctors[i]'hi2))) :
    v2PiLitSymTabInv (v2PiLitIndEntries (.inductDecl lps vdE.params.length [lkIt] false) ++ tab)
      (addInductBudget (InBound := fun k => k ≤ 8) budSub vdE okInd) (vdE.addInduct env) := by
  have hEmpBv : ∀ i < VLCtx.empty.entries.length, VLCtx.empty.lookupBVar i = some (.bvar i) :=
    fun _ hi => nomatch hi
  have hEmpNone : ∀ i, VLCtx.empty.entries.length ≤ i → VLCtx.empty.lookupBVar i = none :=
    fun _ _ => rfl
  have hLk := addInduct_const_lookup hwfE
  have h0Lt : 0 < vdE.types.length := by rw [hTy]; simp
  have hT0 : vdE.types[0]'h0Lt = vIt := by simp [hTy]
  intro e he
  rcases List.mem_append.mp he with hNew | hOld
  · dsimp only [v2PiLitIndEntries] at hNew
    rcases List.mem_append.mp hNew with hIndM | hCtM
    · cases hTrI : v2PiLitLkExprToV2LitExpr lps lkIt.type with
      | none => rw [hTrI] at hIndM; cases hIndM
      | some ty' =>
        rw [hTrI] at hIndM; simp only [List.mem_singleton] at hIndM; subst hIndM
        have hTyEq : ty'.toVExpr = vdE.indTypeExpr vIt :=
          v2PiLitLkExprToV2LitExpr_eq_trExprS hTrI hIndTr hEmpBv hEmpNone
        have hC := hLk.1 0 h0Lt; rw [hT0, hNm, hUv] at hC
        have hInInd : vdE.indNames.contains (lkNameToVName lkIt.name) = true := by
          rw [List.contains_iff_mem]; unfold VInductDecl.indNames
          rw [hTy, List.map_cons, hNm]; exact List.mem_cons_self
        refine ⟨hTyEq ▸ hC, ?_, fun hEmp => ?_, fun _ h => by cases h⟩
        · dsimp only [addInductBudget]; rw [hInInd]; exact hOk1
        · cases hl : lps with
          | cons _ _ => rw [hl] at hEmp; cases hEmp
          | nil => dsimp only [addInductBudget]; rw [hInInd]; exact hOk0 hl
    · obtain ⟨c, hcMem, hcMap⟩ := List.mem_filterMap.mp hCtM
      cases hTrC : v2PiLitLkExprToV2LitExpr lps c.type with
      | none => rw [hTrC] at hcMap; cases hcMap
      | some cty' =>
        rw [hTrC] at hcMap; simp only [Option.map_some, Option.some.injEq] at hcMap; subst hcMap
        obtain ⟨ci, hciLt, rfl⟩ := List.mem_iff_getElem.mp hcMem
        have hLenEq : vIt.ctors.length = lkIt.ctors.length := by
          have h := congrArg List.length hCMap; simpa only [List.length_map] using h
        have hciV : ci < vIt.ctors.length := hLenEq ▸ hciLt
        have hNmC : (vIt.ctors[ci]'hciV).name = lkNameToVName (lkIt.ctors[ci]'hciLt).name := by
          have h := congrArg (fun xs => xs[ci]?) hCMap
          simp only [List.getElem?_map, List.getElem?_eq_getElem hciV,
            List.getElem?_eq_getElem hciLt, Option.map_some] at h
          exact Option.some.inj h
        have hTyEq : cty'.toVExpr = vdE.ctorTypeExpr vIt (vIt.ctors[ci]'hciV) :=
          v2PiLitLkExprToV2LitExpr_eq_trExprS hTrC (hCtTr ci hciLt hciV) hEmpBv hEmpNone
        have hC := hLk.2.1 0 h0Lt ci (by rw [hT0]; exact hciV)
        simp only [hT0, hNmC, hUv] at hC
        have hInCt : (vdE.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
            (lkNameToVName (lkIt.ctors[ci]'hciLt).name) = true := by
          rw [List.contains_iff_mem, hTy, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            ← hNmC]
          exact List.mem_map_of_mem (List.getElem_mem hciV)
        refine ⟨hTyEq ▸ hC, ?_, fun hEmp => ?_, fun _ h => by cases h⟩
        · dsimp only [addInductBudget]; rw [hInCt, Bool.or_true]; exact hOk1
        · cases hl : lps with
          | cons _ _ => rw [hl] at hEmp; cases hEmp
          | nil => dsimp only [addInductBudget]; rw [hInCt, Bool.or_true]; exact hOk0 hl
  · obtain ⟨hC, hOk10, hOk00, hDef⟩ := hTab0 e hOld
    refine ⟨hleE.1 _ _ hC, v2Lpi_addInduct_pres_const_ok hwfE hC hOk10,
      fun h0 => v2Lpi_addInduct_pres_const_ok hwfE hC (hOk00 h0), fun val hv => ?_⟩
    obtain ⟨hDf, hDOk1, hDOk0⟩ := hDef val hv
    have uD := hUses.2 _ hDf
    exact ⟨hleE.2 _ hDf, v2Lpi_addInduct_pres_defeq_ok hwfE uD.1 uD.2.2 hDOk1,
      fun h0 => v2Lpi_addInduct_pres_defeq_ok hwfE uD.1 uD.2.2 (hDOk0 h0)⟩

theorem v2Lpi_eq_upgrade_s13 {budSub : VBudget} {env : Spec.VEnv} {lkenvC : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isRecB isImpredB isKB hasProjsB : Bool}
    (hFr : EnvFreshAligned lkenvC env)
    (hEqDecl : v2MiqIsCanonEqDecl (.inductDecl lps params.length [lkIt] false) = true)
    (hS1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenvC lps lkIt params indices resLvl
      (v2Obs_okInd1 lps))
    (hS3 : v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenvC lps lkIt params indices resLvl vCtors
      (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB false) :
    let okEq : List Nat → Prop := fun us => us = [1] ∨ us = [0]
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt], level := resLvl
      , largeElim := false, isK := isKB }
    { vd with largeElim := true, isK := true } = canonEqDecl ∧
    v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenvC lps lkIt params indices resLvl okEq ∧
    v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenvC lps lkIt params indices resLvl vCtors okEq
      isRecB isImpredB isKB hasProjsB false := by
  intro okEq vIt vd
  cases lps with | nil => cases hEqDecl | cons u tl =>
  cases tl with | cons _ _ => cases hEqDecl | nil =>
  obtain ⟨hCMap, hCtNd, hCtAbs, hCtNoQ, hKF, hRF, hIdxNO, hFU, hCtWFB, hEnvNR, hHEq, hHIff, hHNE,
    hHFal⟩ := hS3
  cases hpl : params.length with
  | zero => rw [hpl] at hEqDecl; cases hEqDecl
  | succ n1 => cases n1 with | zero => rw [hpl] at hEqDecl; cases hEqDecl | succ n2 =>
    cases n2 with | succ _ => rw [hpl] at hEqDecl; cases hEqDecl | zero =>
      rw [hpl] at hEqDecl; simp only [v2MiqIsCanonEqDecl, Bool.and_eq_true] at hEqDecl
      have hNmEq := v2All5ZeroHypNameEq_eq hEqDecl.1.1.1.1.1.1.1
      have hVNmEq : vIt.name = vNameEq := by dsimp only [vIt]; rw [hNmEq]; rfl
      have hEqMem : vNameEq ∈ vd.allDeclaredNames := by
        unfold VInductDecl.allDeclaredNames
        exact List.mem_append_left _ (List.mem_append_left _ (by simp [vd, hVNmEq]))
      have hEqNone : env.constants vNameEq = none := by
        have h0 := hFr _ (hNmEq ▸ hS1.2.2.1); simpa [lkNameToVName_lkStrName1, vNameEq] using h0
      have hCanon : { vd with largeElim := true, isK := true } = canonEqDecl :=
        (hHEq hEqMem).resolve_left (by simp [hEqNone])
      have hPar : params = [.sort (.param 0), .bvar 0] := by
        have h := congrArg VInductDecl.params hCanon; simpa [vd, canonEqDecl] using h
      have hLv : resLvl = .zero := by
        have h := congrArg VInductDecl.level hCanon; simpa [vd, canonEqDecl] using h
      have hTys : [vIt] = canonEqDecl.types := by
        have h := congrArg VInductDecl.types hCanon; simpa [vd] using h
      have hIdx : indices = [.bvar 1] := by
        have h := congrArg (fun ts => (ts.headD ⟨.anonymous, [], []⟩).indices) hTys
        simpa [vIt, canonEqDecl] using h
      have hCt : vCtors = [⟨vNameEqRefl, [], [], [.bvar 0]⟩] := by
        have h := congrArg (fun ts => (ts.headD ⟨.anonymous, [], []⟩).ctors) hTys
        simpa [vIt, canonEqDecl] using h
      have hBudLE : (addIndTypesBudget budSub vd (v2Obs_okInd1 [u])).LE
          (addIndTypesBudget budSub vd okEq) :=
        ⟨fun c us hok => by
          dsimp only [addIndTypesBudget] at hok ⊢
          by_cases hc : vd.indNames.contains c = true
          · rw [ite_eq_left hc] at hok ⊢; exact Or.inl (by simpa [v2Obs_okInd1] using hok)
          · rw [ite_eq_right hc] at hok ⊢; exact hok,
         fun _ _ hok => hok⟩
      refine ⟨hCanon, ?_, ?_⟩
      · refine ⟨⟨[1], rfl, Or.inl rfl⟩, hS1.2.1, hS1.2.2.1, hS1.2.2.2.1,
          hS1.2.2.2.2.1, fun us hlen hok => ?_⟩
        rcases hok with rfl | rfl
        · exact hS1.2.2.2.2.2 [1] hlen (by simp [v2Obs_okInd1])
        · rw [hPar, hIdx, hLv]
          refine ⟨by simp [VLevel.eval], ?_, ?_⟩
          · exact .cons (u := .succ (.param 0)) (by simp [VLevel.eval])
              (.sortDF (l1 := .param 0) (l2 := .param 0) (by simp [VLevel.WF]) (by simp [VLevel.WF])
                (VLevel.equiv_refl _) (by simp [VLevel.eval]))
              (.cons (u := .param 0) (by simp [VLevel.eval]) (.bvar .zero) .nil)
          · exact .cons (u := .param 0) (by simp [VLevel.eval]) (.bvar (.succ .zero)) .nil
      · refine ⟨hCMap, hCtNd, hCtAbs, hCtNoQ, hKF, hRF, hIdxNO, hFU, ?_, ?_, hHEq, hHIff, hHNE,
          hHFal⟩
        · intro us hlen hok; dsimp only; intro c hc
          rcases hok with rfl | rfl
          · have h0 := hCtWFB [1] hlen (by simp [v2Obs_okInd1]) c hc
            exact ⟨lpic_vCtorFieldsWFB_mono hBudLE h0.1, lpic_vIndexArgsWFB_mono hBudLE h0.2⟩
          · rw [hCt, List.mem_singleton] at hc; subst hc
            have hb : HasTypeB (fun k => k ≤ 8) (addIndTypesBudget budSub vd okEq)
                (vd.addIndTypes env) 1 (fun i => ([0] : List Nat).getD i 0)
                [.bvar 0, .sort (.param 0)] (.bvar 0) (.bvar 1) := .bvar .zero
            have hInst : (VExpr.bvar 1).instList (VExpr.bvars 2 0) = .bvar 1 := rfl
            rw [hPar, hIdx]; refine ⟨.nil, .cons ?_ .nil⟩
            simpa [vd, vIt, hPar, hIdx, hInst] using hb
        · intro hnr us hlen hok; dsimp only; intro c hc
          rcases hok with rfl | rfl
          · exact hEnvNR hnr [1] hlen (by simp [v2Obs_okInd1]) c hc
          · rw [hCt, List.mem_singleton] at hc; subst hc
            have hb : HasTypeB (fun k => k ≤ 8) budSub env 1
                (fun i => ([0] : List Nat).getD i 0)
                [.bvar 0, .sort (.param 0)] (.bvar 0) (.bvar 1) := .bvar .zero
            have hInst : (VExpr.bvar 1).instList (VExpr.bvars 2 0) = .bvar 1 := rfl
            rw [hPar, hIdx]; refine ⟨.nil, .cons ?_ .nil⟩
            simpa [hInst] using hb

theorem v2Lpi_nat_vdC_eq {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {vCtors : List VInductCtor} {isKB : Bool}
    (hNatD : v2MiqIsCanonNatDecl (.inductDecl lps params.length [lkIt] false) = true)
    (hNatTy : indices = [] ∧ resLvl = .succ .zero)
    (hCMap : vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name))
    (hCtTr : ∀ (i : Nat) (hi1 : i < lkIt.ctors.length) (hi2 : i < vCtors.length),
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := false, isK := isKB }
      TrExprS (vd0.addIndTypes env) lkenv lps .empty (lkIt.ctors[i]'hi1).type
        (vd0.ctorTypeExpr vIt0 (vCtors[i]'hi2))) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vdC : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt], level := resLvl
      , largeElim := true, isK := false }
    lps = [] ∧ params = [] ∧ vIt.name = vNameNat ∧
    (∃ fs0 fs1, vCtors =
      [⟨vNameNatZero, [], fs0, []⟩, ⟨vNameNatSucc, [.const vNameNat []], fs1, []⟩]) ∧
    vdC.recTypeExpr 0 vIt = v2LpiNatRecTypeLit.toVExpr ∧
    v2LpiNatIotaZeroDefEq ∈ vdC.iotaDefEqs ∧
    v2LpiNatIotaSuccDefEq ∈ vdC.iotaDefEqs := by
  cases lps with | cons _ _ => cases hNatD | nil =>
  cases params with | cons _ _ => cases hNatD | nil =>
  simp only [List.length_nil, v2MiqIsCanonNatDecl, Bool.and_eq_true] at hNatD
  have hNm : lkIt.name = lkStrName1 "Nat" := v2All5ZeroHypNameEq_eq hNatD.1.1.1.1.1.1.1
  cases hcs : lkIt.ctors with | nil => simp [hcs] at hNatD | cons c0 tl =>
  cases tl with | nil => simp [hcs] at hNatD | cons c1 tl2 =>
  cases tl2 with | cons _ _ => simp [hcs] at hNatD | nil =>
  rw [hcs] at hNatD hCMap; dsimp only at hNatD; simp only [Bool.and_eq_true] at hNatD
  have hC0Nm := v2All5ZeroHypNameEq_eq hNatD.2.1.1.1
  have hC0Ty := v2All5ZeroHypExprEq_eq hNatD.2.1.1.2
  have hC1Nm := v2All5ZeroHypNameEq_eq hNatD.2.1.2
  cases vCtors with | nil => simp at hCMap | cons vc0 vtl =>
  cases vtl with | nil => simp at hCMap | cons vc1 vtl2 =>
  cases vtl2 with | cons _ _ => simp at hCMap | nil =>
  simp only [List.map_cons, List.cons.injEq] at hCMap
  have hV0Nm : vc0.name = vNameNatZero := hCMap.1.trans (by rw [hC0Nm]; rfl)
  have hV1Nm : vc1.name = vNameNatSucc := hCMap.2.1.trans (by rw [hC1Nm]; rfl)
  have hTr0 := hCtTr 0 (by rw [hcs]; simp) (by simp)
  have hTr1 := hCtTr 1 (by rw [hcs]; simp) (by simp)
  simp only [hcs, List.getElem_cons_zero, List.getElem_cons_succ, hC0Ty] at hTr0 hTr1
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, [vc0, vc1]⟩
  let vd0 : VInductDecl :=
    { uvars := ([] : List LkName).length, params := [], types := [vIt0], level := resLvl
    , largeElim := false, isK := isKB }
  generalize hEq0 : vd0.ctorTypeExpr vIt0 vc0 = eC0 at hTr0
  cases hTr0 with
  | const hls0 =>
    cases hls0
    simp only [vd0, vIt0, VInductDecl.ctorTypeExpr, List.nil_append, VInductDecl.numParams,
      List.length_nil, VExpr.bvars, VInductDecl.indLvls, VLevel.params] at hEq0
    have hV0 := lpic_vForalls_eq_not_forallE (fun _ _ h => by cases h) hEq0
    have hV0F : vc0.fields = [] := hV0.1
    have hV0I : vc0.indices = [] := by
      cases hi : vc0.indices with
      | nil => rfl
      | cons a rest =>
        have hEq := hV0.2; rw [hi] at hEq
        have : ∀ f x xs, VExpr.apps f (x :: xs) ≠ .const (lkNameToVName (lkStrName1 "Nat")) [] := by
          intro f x xs; induction xs generalizing f x with
          | nil => simp [VExpr.apps]
          | cons y ys ih => exact ih (.app f x) y
        exact absurd hEq (this _ a rest)
    cases hc1t : c1.type with
    | forallE _ d1 b1 _ =>
      rw [hc1t] at hNatD hTr1; simp only [Bool.and_eq_true] at hNatD
      rw [v2All5ZeroHypExprEq_eq hNatD.2.2.1, v2All5ZeroHypExprEq_eq hNatD.2.2.2] at hTr1
      generalize hEq1 : vd0.ctorTypeExpr vIt0 vc1 = eC1 at hTr1
      cases hTr1; rename_i hd1 hb1
      cases hd1; rename_i hld; cases hld
      cases hb1; rename_i hlb; cases hlb
      simp only [vd0, vIt0, VInductDecl.ctorTypeExpr, List.nil_append, VInductDecl.numParams,
        List.length_nil, VExpr.bvars, VInductDecl.indLvls, VLevel.params] at hEq1
      have hAppsNe : ∀ x y, VExpr.apps (.const (lkNameToVName lkIt.name) []) vc1.indices ≠
          .forallE x y := by
        cases vc1.indices with
        | nil => intro x y h; cases h
        | cons a rest =>
          intro x y; generalize VExpr.const (lkNameToVName lkIt.name) [] = f0
          induction rest generalizing f0 a with
          | nil => simp [VExpr.apps]
          | cons z zs ih => exact ih z (.app f0 a)
      obtain ⟨r1, hF1, hB1⟩ := lpic_vForalls_eq_forallE hAppsNe hEq1
      have hV1 := lpic_vForalls_eq_not_forallE (fun _ _ h => by cases h) hB1
      have hV1F : vc1.fields = [.const vNameNat []] := by rw [hF1, hV1.1]; rfl
      have hV1I : vc1.indices = [] := by
        cases hi : vc1.indices with
        | nil => rfl
        | cons a rest =>
          have hEq := hV1.2; rw [hi] at hEq
          have : ∀ f x xs, VExpr.apps f (x :: xs) ≠
              .const (lkNameToVName (lkStrName1 "Nat")) [] := by
            intro f x xs; induction xs generalizing f x with
            | nil => simp [VExpr.apps]
            | cons y ys ih => exact ih (.app f x) y
          exact absurd hEq (this _ a rest)
      rcases vc0 with ⟨n0, f0, fs0, i0⟩; rcases vc1 with ⟨n1, f1, fs1, i1⟩
      dsimp only at hV0Nm hV1Nm hV0F hV0I hV1F hV1I
      subst hV0Nm hV1Nm hV0F hV0I hV1F hV1I
      have hIdx0 := hNatTy.1; have hRes1 := hNatTy.2; subst hIdx0 hRes1
      refine ⟨rfl, rfl, by rw [hNm]; rfl, ⟨fs0, fs1, rfl⟩, ?_, ?_, ?_⟩
      · rw [hNm]; t_kernel_rfl
      · rw [hNm]; simp only [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
          VInductDecl.allCtors, VInductDecl.allCtors.go, List.map_cons, List.map_nil,
          List.append_nil, List.getElem?_cons_zero, List.mem_cons]
        left; t_kernel_rfl
      · rw [hNm]; simp only [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
          VInductDecl.allCtors, VInductDecl.allCtors.go, List.map_cons, List.map_nil,
          List.append_nil, List.getElem?_cons_zero, List.mem_cons]
        right; left; t_kernel_rfl
    | _ => rw [hc1t] at hNatD; simp at hNatD

theorem v2Lpi_ba_vdC_eq {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {vCtors : List VInductCtor} {isKB : Bool}
    (hBAD : v2MiqIsCanonByteArrayDecl (.inductDecl lps params.length [lkIt] false) = true)
    (hCMap : vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name))
    (hIndTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := false, isK := isKB }
      TrExprS (vd0.addIndTypes env) lkenv lps .empty lkIt.type (vd0.indTypeExpr vIt0))
    (hCtTr : ∀ (i : Nat) (hi1 : i < lkIt.ctors.length) (hi2 : i < vCtors.length),
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := false, isK := isKB }
      TrExprS (vd0.addIndTypes env) lkenv lps .empty (lkIt.ctors[i]'hi1).type
        (vd0.ctorTypeExpr vIt0 (vCtors[i]'hi2))) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vdC : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt], level := resLvl
      , largeElim := true, isK := false }
    lps = [] ∧ params = [] ∧ indices = [] ∧ resLvl = .succ .zero ∧
    vIt.name = vNameByteArray ∧
    (∃ fs0, vCtors = [⟨vNameByteArrayMk, [.const vNameNat []], fs0, []⟩]) ∧
    vdC.recTypeExpr 0 vIt = v2LpiByteArrayRecTypeLit.toVExpr ∧
    v2LpiByteArrayIotaDefEq ∈ vdC.iotaDefEqs ∧
    lkIt.name = lkStrName1 "ByteArray" ∧
    ∃ c0, lkIt.ctors = [c0] ∧ c0.name = lkStrName2 "ByteArray" "mk" ∧
      (∀ vC ∈ vCtors, vC.fields.length = 1) := by
  cases lps with | cons _ _ => cases hBAD | nil =>
  cases params with | cons _ _ => cases hBAD | nil =>
  simp only [List.length_nil, v2MiqIsCanonByteArrayDecl, Bool.and_eq_true] at hBAD
  have hNm := v2All5ZeroHypNameEq_eq hBAD.1.1.1.1.1.1.1
  have hTy := v2All5ZeroHypExprEq_eq hBAD.1.1.1.1.1.1.2
  rw [hTy] at hIndTr; dsimp only at hIndTr
  generalize hEqI : VInductDecl.indTypeExpr _ _ = eI at hIndTr
  cases hIndTr with
  | sort hsl =>
    simp only [lkLevelToVLevel, Option.map_some, Option.some.injEq] at hsl; subst hsl
    simp only [VInductDecl.indTypeExpr, List.nil_append] at hEqI
    have hI0 := lpic_vForalls_eq_not_forallE (fun _ _ h => by cases h) hEqI
    have hIdx0 : indices = [] := hI0.1
    have hRes1 : resLvl = .succ .zero := VExpr.sort.inj hI0.2
    subst hIdx0 hRes1
    cases hcs : lkIt.ctors with | nil => simp [hcs] at hBAD | cons c0 tl =>
    cases tl with | cons _ _ => simp [hcs] at hBAD | nil =>
    rw [hcs] at hBAD hCMap; dsimp only at hBAD; simp only [Bool.and_eq_true] at hBAD
    have hC0Nm := v2All5ZeroHypNameEq_eq hBAD.2.1
    cases vCtors with | nil => simp at hCMap | cons vc0 vtl =>
    cases vtl with | cons _ _ => simp at hCMap | nil =>
    simp only [List.map_cons, List.cons.injEq] at hCMap
    have hV0Nm : vc0.name = vNameByteArrayMk := hCMap.1.trans (by rw [hC0Nm]; rfl)
    have hTr0 := hCtTr 0 (by rw [hcs]; simp) (by simp)
    simp only [hcs, List.getElem_cons_zero] at hTr0
    cases hc0t : c0.type with
    | forallE _ d0 b0 _ =>
      rw [hc0t] at hBAD hTr0; simp only [Bool.and_eq_true] at hBAD
      rw [v2All5ZeroHypExprEq_eq hBAD.2.2.1, v2All5ZeroHypExprEq_eq hBAD.2.2.2] at hTr0
      generalize hEq0 : VInductDecl.ctorTypeExpr _ _ _ = eC0 at hTr0
      cases hTr0; rename_i hd0 hb0
      cases hd0; rename_i hld; cases hld
      cases hb0; rename_i hlb; cases hlb
      simp only [VInductDecl.ctorTypeExpr, List.nil_append, VInductDecl.numParams,
        List.length_nil, VExpr.bvars, VInductDecl.indLvls, VLevel.params] at hEq0
      have hAppsNe : ∀ x y, VExpr.apps (.const (lkNameToVName lkIt.name) []) vc0.indices ≠
          .forallE x y := by
        cases vc0.indices with
        | nil => intro x y h; cases h
        | cons a rest =>
          intro x y; generalize VExpr.const (lkNameToVName lkIt.name) [] = f0
          induction rest generalizing f0 a with
          | nil => simp [VExpr.apps]
          | cons z zs ih => exact ih z (.app f0 a)
      obtain ⟨r0, hF0, hB0⟩ := lpic_vForalls_eq_forallE hAppsNe hEq0
      have hV0 := lpic_vForalls_eq_not_forallE (fun _ _ h => by cases h) hB0
      have hV0F : vc0.fields = [.const vNameNat []] := by rw [hF0, hV0.1]; rfl
      have hV0I : vc0.indices = [] := by
        cases hi : vc0.indices with
        | nil => rfl
        | cons a rest =>
          have hEq := hV0.2; rw [hi] at hEq
          have : ∀ f x xs, VExpr.apps f (x :: xs) ≠
              .const (lkNameToVName (lkStrName1 "ByteArray")) [] := by
            intro f x xs; induction xs generalizing f x with
            | nil => simp [VExpr.apps]
            | cons y ys ih => exact ih (.app f x) y
          exact absurd hEq (this _ a rest)
      rcases vc0 with ⟨n0, f0, fs0, i0⟩
      dsimp only at hV0Nm hV0F hV0I; subst hV0Nm hV0F hV0I
      refine ⟨rfl, rfl, rfl, rfl, by rw [hNm]; rfl, ⟨fs0, rfl⟩, ?_, ?_, hNm, c0, rfl, hC0Nm,
        fun vC hmem => by simp only [List.mem_singleton] at hmem; subst hmem; rfl⟩
      · rw [hNm]; t_kernel_rfl
      · rw [hNm]; simp only [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
          VInductDecl.allCtors, VInductDecl.allCtors.go, List.map_cons, List.map_nil,
          List.append_nil, List.getElem?_cons_zero, List.mem_cons]
        left; t_kernel_rfl
    | _ => rw [hc0t] at hBAD; simp at hBAD

theorem v2Lpi_eq_quotCheck_true {lkenvC : LkEnv} {u : LkName} {lkIt : LkInductiveType}
    {iv : LkInductiveVal} {cv : LkConstructorVal}
    (hEqD : v2MiqIsCanonEqDecl (.inductDecl [u] 2 [lkIt] false) = true)
    (hIvF : lkenvC.find? (lkStrName1 "Eq") = some (.inductInfo iv))
    (hIvC : iv.toConstantVal = ⟨lkIt.name, [u], lkIt.type⟩ ∧ iv.numParams = 2 ∧
      iv.ctors = [lkStrName2 "Eq" "refl"])
    (hCvF : lkenvC.find? (lkStrName2 "Eq" "refl") = some (.ctorInfo cv))
    (hCvC : ∀ c0, lkIt.ctors = [c0] → cv.toConstantVal = ⟨c0.name, [u], c0.type⟩) :
    lkQuotCheckEqTypePure lkenvC = true := by
  simp only [v2MiqIsCanonEqDecl, Bool.and_eq_true] at hEqD
  unfold lkQuotCheckEqTypePure
  rw [hIvF]; dsimp only
  rw [hIvC.1, hIvC.2.2]
  have hT := hEqD.1.2; split at hT
  · rename_i hTeq
    have hu0 := v2All5ZeroHypNameEq_eq hT
    have hC := hEqD.2; split at hC
    · rename_i c0 hcs
      simp only [Bool.and_eq_true] at hC
      have hCt := hC.2; split at hCt
      · rename_i hCteq
        simp only [Bool.and_eq_true] at hCt
        have heqN := v2All5ZeroHypNameEq_eq hCt.1.1
        have hu1 := v2All5ZeroHypNameEq_eq hCt.1.2
        have hu2 := v2All5ZeroHypNameEq_eq hCt.2
        have hCv0 := hCvC c0 hcs
        have hEqT : (Env.QuotProofs.lkExpectedEqType u).eqv lkIt.type = true := by
          rw [hTeq, hu0]
          simp [Env.QuotProofs.lkExpectedEqType, Env.QuotProofs.lkQuotRelTy, LkExpr.eqv,
            LkExpr.eqWith]
        have hEqRf : c0.type.eqv (Env.QuotProofs.lkExpectedEqReflType u) = true := by
          rw [hCteq, heqN, hu1, hu2]
          simp [Env.QuotProofs.lkExpectedEqReflType, LkExpr.eqv, LkExpr.eqWith]
        dsimp only; rw [ite_eq_left hEqT, hCvF]; dsimp only
        simp only [LkConstInfo.levelParams, LkConstInfo.type, LkConstInfo.toConstantVal, hCv0,
          hEqRf]
      · cases hCt
    · cases hC
  · cases hT

end

#assert_std3 v2PiLpiLkEnvRel
#assert_std3 v2PiLpiLkEnvRel_refl_noEq
#assert_std3 v2PiLpiLkEnvRel_envFreshAligned
#assert_std3 v2LpiNoProj
#assert_std3 v2Lpi_trExprS_noProj
#assert_std3 v2Lpi_ind_noProj
#assert_std3 v2Lpi_vname_ne_mkRec
#assert_std3 v2Lpi_allDefEqs_fresh
#assert_std3 v2Lpi_addInduct_pres_const_ok
#assert_std3 v2Lpi_addInduct_pres_defeq_ok
#assert_std3 v2Lpi_ind_pres_old_flags
#assert_std3 v2Lpi_addInduct_pres_litTab
#assert_std3 v2Lpi_eq_upgrade_s13
#assert_std3 v2Lpi_nat_vdC_eq
#assert_std3 v2Lpi_ba_vdC_eq
#assert_std3 v2Lpi_eq_quotCheck_true

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiCanonBase
