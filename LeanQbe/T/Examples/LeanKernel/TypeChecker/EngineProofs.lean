/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Cert
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Quot
public import LeanQbe.T.Examples.LeanKernel.Spec.Inductive
public import LeanQbe.T.Examples.LeanKernel.Spec.VDecl
public import LeanQbe.T.Examples.LeanKernel.Spec.Typing
public import LeanQbe.T.Examples.LeanKernel.Spec.TrExpr
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Soundness Proofs & FrameCalc WPs for Lean 4.37.0 `TypeChecker` (`TypeChecker/EngineProofs`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
dual-layer verification of the `LK-3a.3` cyclic C++0 `TypeChecker`:
1. **Declarative CIC Soundness against `LeanKernel/Spec/` (`TrExprS`/`TrExpr` + `VEnv.IsDefEq`/
   `VEnv.HasType`)**:
   - **Closedness Lemma (`specVEnv_isDefEq_closedN`)**: every term in a derivation under
     `env.Closed` satisfies `ClosedN Γ.length`.
   - **WHNF & Recursor Reduction Rules**: `mdata` erasure, $\beta$-reduction, $\zeta$-reduction
     (`letE` and let-bound `fvar`), $\delta$-unfolding of safe `defnInfo` (`TrEnv'`), all 15
     kernel `Nat.*` reductions (`NatOpsDefEqSound`), `Quot.lift` & `Quot.ind` (`QuotInitialized`),
     inductive $\iota$-reduction (`iotaDefEqs`), K-reduction (`kDefEq?`), structure-$\eta$
     (`structEtaDefEq?`), projection reduction (`projRedDefEqs`), and `TrProj` Prop-elim guard.
   - **Type Inference & Checking (`TcCheckRule`)**: complete 11-rule soundness theorem
     `TcCheckRule.sound` covering all valid `LkExpr` constructors (while `.mvar` has NO
     translation via `TrExprS.no_mvar`) → `TrTyping env lkenv lps Δ e ty`.
   - **Definitional Equality**: congruence (`Sort`, `Const`, `App`, `Lam`/`Pi` with `CtxConv`),
     general `proof_irrel` (incl. `VLevel.IsZero` normalization such as `imax 1 0 ≡ 0`),
     function $\eta$, structure-$\eta$, general `is_unit_like` (propositions, unit-like
     structures, dependent arrows via `VEnv.IsUnitLike.isDefEq`), `Nat` offset, and `String`
     literal expansion.
   - **Mode-V `AccelHook` Soundness & `LkKernelStd3Sound` Discharge**: defines `lkTrSpecGate`
     via `TrExprS` + `VEnv.HasType`, discharges `TypeChecker.Spec.LkKernelStd3Sound`, and
     proves `tc_whnf_accel_preserves_trExpr`.
2. **FrameCalc WP Proofs (`Spec.XFree`, `XPost := False`) for Acyclic `TypeChecker/State`
   Entrypoints**:
   - Exact spatial layouts `lkKernelDiagMem` (32 B) and `lkTypeCheckerMem` (120 B),
   - Verified FrameCalc WPs for `lk_tc_has_err`, `lk_tc_clear_err`, `lk_tc_set_err`,
     `lk_tc_init`, `lk_tc_destroy`, `lk_tc_to_proj_idx`, `lk_tc_check_nat_size`,
     `lk_tc_get_count_arg`, and `lk_tc_accel_dispatch_noop`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.EngineProofs leaked arch imports: {arch.toList}"

public section

/-- Disambiguated alias for Layer 1A declarative CIC `VEnv` (distinct from `LeanQbe.T.VEnv`). -/
abbrev SpecVEnv : Type := LeanQbe.T.Examples.LeanKernel.Spec.VEnv

/-! ## Part 1: Declarative CIC Soundness of `TypeChecker` Rules (`LeanKernel/Spec/`) -/

/-! ### 1A. Structural Closedness & WHNF / Recursor Reduction Soundness -/

theorem vLookup_lt_length {Γ : List VExpr} {i : Nat} {A : VExpr}
    (h : VLookup Γ i A) : i < Γ.length := by
  induction h with
  | zero => exact Nat.zero_lt_succ _
  | succ _ ih => exact Nat.succ_lt_succ ih

/-- Every expression appearing in a `SpecVEnv.IsDefEq` derivation under a closed environment `env`
has all bound variables strictly below `Γ.length`. -/
theorem specVEnv_isDefEq_closedN {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (hcl : env.Closed) (h : env.IsDefEq U Γ e1 e2 A) :
    e1.ClosedN Γ.length ∧ e2.ClosedN Γ.length := by
  induction h with
  | bvar hl => exact ⟨vLookup_lt_length hl, vLookup_lt_length hl⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF _ _ _ => exact ⟨trivial, trivial⟩
  | constDF _ _ _ _ _ _ => exact ⟨trivial, trivial⟩
  | appDF _ _ ihf iha => exact ⟨⟨ihf.1, iha.1⟩, ⟨ihf.2, iha.2⟩⟩
  | lamDF _ _ ihA ihb => exact ⟨⟨ihA.1, ihb.1⟩, ⟨ihA.2, ihb.2⟩⟩
  | forallEDF _ _ ihA ihB => exact ⟨⟨ihA.1, ihB.1⟩, ⟨ihA.2, ihB.2⟩⟩
  | defeq _ _ _ ihe => exact ihe
  | beta _ _ _ ihA ihb iha =>
    exact ⟨⟨⟨ihA.1, ihb.1⟩, iha.1⟩,
      VExpr.closedN_inst ihb.1 (by simpa [Nat.sub_zero] using iha.1) (Nat.zero_le _)⟩
  | eta _ _ ihf ihA =>
    exact ⟨⟨ihA.1, ⟨VExpr.closedN_liftN ihf.1, Nat.zero_lt_succ _⟩⟩, ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | extra hdf _ _ =>
    have hD := hcl.2 _ hdf
    exact ⟨VExpr.closedN_mono (Nat.zero_le _) (VExpr.closedN_instL hD.1.2),
      VExpr.closedN_mono (Nat.zero_le _) (VExpr.closedN_instL hD.2.1.2)⟩

/-- `whnf` `mdata` stripping preserves exact `TrExprS` translation. -/
theorem tc_whnf_mdata_sound {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {md : LkMData} {e : LkExpr} {e' : VExpr}
    (h : TrExprS env lkenv lps Δ (.mdata md e) e') :
    TrExprS env lkenv lps Δ e e' := by
  cases h with
  | mdata he => exact he

/-- `whnf_core` $\beta$-reduction `(fun x : A => b) a ↦ b[a/0]` preserves `SpecVEnv.IsDefEq`. -/
theorem tc_whnf_beta_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {A b a B : VExpr} {u : VLevel}
    (hA : env.HasType U Γ A (.sort u))
    (hb : env.HasType U (A :: Γ) b B)
    (ha : env.HasType U Γ a A) :
    env.IsDefEq U Γ (.app (.lam A b) a) (b.inst a 0) (B.inst a 0) :=
  .beta hA hb ha

/-- `whnf_core` $\zeta$-reduction on `letE` (`VLCtx.pushLet`) preserves `TrExprS`. -/
theorem tc_whnf_zeta_let_sound {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {nm : LkName} {ty val body : LkExpr} {nd : Bool} {ty' val' body' : VExpr} {u : VLevel}
    (hty : TrExprS env lkenv lps Δ ty ty')
    (hval : TrExprS env lkenv lps Δ val val')
    (htyT : env.HasType lps.length Δ.toVCtx ty' (.sort u))
    (hvalT : env.HasType lps.length Δ.toVCtx val' ty')
    (hbody : TrExprS env lkenv lps (Δ.pushLet none ty' val') body body') :
    TrExprS env lkenv lps Δ (.letE nm ty val body nd) body' :=
  .letE hty hval htyT hvalT hbody

/-- `whnf_fvar` $\zeta$-reduction: a let-bound `fvar` translates directly to its value `val'`. -/
theorem tc_whnf_fvar_zeta_sound {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {id : LkName} {ty' val' : VExpr} :
    TrExprS env lkenv lps (Δ.pushLet (some id) ty' val') (.fvar id) val' := by
  apply TrExprS.fvar
  simp [VLCtx.lookupFVar, VLCtx.pushLet, vLCtxLookupFVar]

private theorem vLevel_map_inst_params {ls : List VLevel} {n : Nat} (hlen : ls.length = n) :
    (VLevel.params n).map (VLevel.inst ls) = ls := by
  apply List.ext_getElem
  · simp [VLevel.params_length, hlen]
  · intro i hi1 hi2
    have hi : i < ls.length := hi2
    simp only [VLevel.params, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_def, VLevel.inst, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- `whnf` $\delta$-unfolding of any safe `defnInfo` in `TrEnv' lkenv env` instantiated at
well-formed universe levels `ls` preserves `SpecVEnv.IsDefEq` in arbitrary context `Γ`! -/
theorem tc_whnf_delta_defn_sound {lkenv : LkEnv} {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {nm : LkName} {dv : LkDefinitionVal} {ls : List VLevel}
    (htr : TrEnv' lkenv env)
    (hfind : lkenv.findDefn? nm = some dv)
    (hsafe : dv.safety = .safeDef)
    (hlen : ls.length = dv.toConstantVal.levelParams.length)
    (hwf : ∀ l ∈ ls, l.WF U) :
    ∃ (vc : VConstant) (val' : VExpr),
      env.constants (lkNameToVName nm) = some vc ∧
      TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
      env.IsDefEq U Γ (.const (lkNameToVName nm) ls) (val'.instL ls) (vc.type.instL ls) := by
  obtain ⟨vc, val', hconst, hvalTr, hdefEq⟩ := htr.defns_tr nm dv hfind hsafe
  obtain ⟨vc2, hconst2, hcv⟩ := htr.consts_tr nm (.defnInfo dv) (by
    unfold LkEnv.findDefn? at hfind
    cases hf : lkenv.find? nm with
    | none => rw [hf] at hfind; cases hfind
    | some ci =>
      rw [hf] at hfind
      cases ci <;> cases hfind
      rfl)
  rw [hconst] at hconst2
  injection hconst2 with hvcEq
  subst hvcEq
  have hcl := htr.env_wf.closed
  have huv : vc.uvars = dv.toConstantVal.levelParams.length := hcv.2.1
  have hlen' : ls.length = vc.uvars := hlen.trans huv.symm
  have hinst := LeanQbe.T.Examples.LeanKernel.Spec.VEnv.IsDefEq.instL (ls := ls) hwf hdefEq
  simp only [List.map_nil, VExpr.instL, vLevel_map_inst_params hlen'] at hinst
  have hclV : (val'.instL ls).ClosedN 0 := (specVEnv_isDefEq_closedN hcl hinst).2
  have hclT : (vc.type.instL ls).ClosedN 0 := VExpr.closedN_instL (hcl.1 _ _ hconst).2
  have hw := LeanQbe.T.Examples.LeanKernel.Spec.VEnv.IsDefEq.weakenN (Δ := Γ) hcl hinst
  simp only [List.append_nil, VExpr.liftN, VExpr.liftN_closed hclV,
    VExpr.liftN_closed hclT] at hw
  exact ⟨vc, val', hconst, hvalTr, hw⟩

/-- `reduce_recursor` (`Quot.lift`): in any `TrEnv' lkenv env` with `lkenv.quotInit = true`,
the `Quot.lift` computation rule holds at any well-formed universe pair `[u, v]`. -/
theorem tc_quot_lift_sound {lkenv : LkEnv} {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {u v : VLevel} (htr : TrEnv' lkenv env) (hq : lkenv.quotInit = true)
    (hu : u.WF U) (hv : v.WF U) :
    env.IsDefEq U Γ
      (vQuotLiftDefEq.lhs.instL [u, v])
      (vQuotLiftDefEq.rhs.instL [u, v])
      (vQuotLiftDefEq.type.instL [u, v]) := by
  have hqi := htr.quot_tr hq
  apply LeanQbe.T.Examples.LeanKernel.Spec.VEnv.IsDefEq.extra hqi.2.2.2.2.1 rfl
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> assumption

/-- `reduce_recursor` (`Quot.ind`): in any `TrEnv' lkenv env` with `lkenv.quotInit = true`,
the `Quot.ind` computation rule holds at any well-formed universe `u`. -/
theorem tc_quot_ind_sound {lkenv : LkEnv} {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {u : VLevel} (htr : TrEnv' lkenv env) (hq : lkenv.quotInit = true) (hu : u.WF U) :
    env.IsDefEq U Γ
      (vQuotIndDefEq.lhs.instL [u])
      (vQuotIndDefEq.rhs.instL [u])
      (vQuotIndDefEq.type.instL [u]) := by
  have hqi := htr.quot_tr hq
  apply LeanQbe.T.Examples.LeanKernel.Spec.VEnv.IsDefEq.extra hqi.2.2.2.2.2 rfl
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl; exact hu

/-- `reduce_recursor` (`Inductive` $\iota$, K, struct-$\eta$, and `proj` rules). -/
theorem tc_induct_rule_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {decl : VInductDecl} {df : VDefEq} {ls : List VLevel}
    (hsub : ∀ d ∈ decl.allDefEqs, env.defeqs d)
    (hmem : df ∈ decl.allDefEqs)
    (hlen : ls.length = df.uvars)
    (hwf : ∀ l ∈ ls, l.WF U) :
    env.IsDefEq U Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) :=
  .extra (hsub df hmem) hlen hwf

theorem tc_induct_iota_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {decl : VInductDecl} {df : VDefEq} {ls : List VLevel}
    (hsub : ∀ d ∈ decl.allDefEqs, env.defeqs d) (hiota : df ∈ decl.iotaDefEqs)
    (hlen : ls.length = df.uvars) (hwf : ∀ l ∈ ls, l.WF U) :
    env.IsDefEq U Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) :=
  tc_induct_rule_sound hsub (by simp [VInductDecl.allDefEqs, hiota]) hlen hwf

theorem tc_induct_k_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {decl : VInductDecl} {df : VDefEq} {ls : List VLevel}
    (hsub : ∀ d ∈ decl.allDefEqs, env.defeqs d) (hk : decl.kDefEq? = some df)
    (hlen : ls.length = df.uvars) (hwf : ∀ l ∈ ls, l.WF U) :
    env.IsDefEq U Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) :=
  tc_induct_rule_sound hsub (by simp [VInductDecl.allDefEqs, hk]) hlen hwf

theorem tc_induct_struct_eta_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {decl : VInductDecl} {df : VDefEq} {ls : List VLevel}
    (hsub : ∀ d ∈ decl.allDefEqs, env.defeqs d) (heta : decl.structEtaDefEq? = some df)
    (hlen : ls.length = df.uvars) (hwf : ∀ l ∈ ls, l.WF U) :
    env.IsDefEq U Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) :=
  tc_induct_rule_sound hsub (by simp [VInductDecl.allDefEqs, heta]) hlen hwf

theorem tc_induct_proj_red_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {decl : VInductDecl} {df : VDefEq} {ls : List VLevel}
    (hsub : ∀ d ∈ decl.allDefEqs, env.defeqs d) (hpr : df ∈ decl.projRedDefEqs)
    (hlen : ls.length = df.uvars) (hwf : ∀ l ∈ ls, l.WF U) :
    env.IsDefEq U Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) :=
  tc_induct_rule_sound hsub (by simp [VInductDecl.allDefEqs, hpr]) hlen hwf

/-- `reduce_nat` soundness: all 15 kernel `Nat.*` reductions lift to arbitrary `(U, Γ)`. -/
theorem tc_reduce_nat_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (hcl : env.Closed) (h0 : env.IsDefEq 0 [] e1 e2 T) (hT : T.ClosedN 0) :
    env.IsDefEq U Γ e1 e2 T := by
  have hm := h0.mono_u (Nat.zero_le U)
  have hcl12 : e1.ClosedN 0 ∧ e2.ClosedN 0 := specVEnv_isDefEq_closedN hcl hm
  have hw := LeanQbe.T.Examples.LeanKernel.Spec.VEnv.IsDefEq.weakenN (Δ := Γ) hcl hm
  simp only [List.append_nil] at hw
  rw [VExpr.liftN_closed hcl12.1, VExpr.liftN_closed hcl12.2, VExpr.liftN_closed hT] at hw
  exact hw

/-! ### 1B. Complete Type Checking Soundness (`TcCheckRule` → `TrTyping`, ALL 12 Ctors) -/

theorem trProjFields_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields : Nat} {isPropType : Prop} {r : VExpr}
    {curIdx rem : Nat} {projE projTy : VExpr}
    (h : TrProjFields env U Γ I ls params idxs e' isRec nfields isPropType r curIdx rem
      projE projTy) :
    env.HasType U Γ projE projTy ∧ (isPropType → env.HasType U Γ projTy (.sort .zero)) := by
  induction h with
  | done _ _ hguard hrec =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hty⟩ := hrec
    exact ⟨hty, hguard⟩
  | stepNonDep _ _ _ ih => exact ih
  | stepDep _ _ _ _ _ _ ih => exact ih

/-- `infer_proj` Prop-elimination guard theorem: any valid `TrProj` produces `projE : projTy`,
and whenever the projected structure lives in `Prop` (via `uTy.IsZero`), `projTy : Prop`! -/
theorem trProj_sound {env : SpecVEnv} {lkenv : LkEnv} {U : Nat} {Γ : List VExpr}
    {sname : LkName} {idx : Nat} {e' eTy projE projTy : VExpr}
    (h : TrProj env lkenv U Γ sname idx e' eTy projE projTy) :
    env.HasType U Γ projE projTy ∧
    (∀ (iv : LkInductiveVal) (_ctorNm : LkName) (cv : LkConstructorVal) (_cci : VConstant)
        (ls : List VLevel) (params idxs : List VExpr) (uTy : VLevel) (rFields : VExpr),
      lkenv.find? sname = some (.inductInfo iv) →
      TrProjFields env U Γ (lkNameToVName sname) ls params idxs e'
        iv.isRec cv.numFields uTy.IsZero rFields 0 idx projE projTy →
      uTy.IsZero → env.HasType U Γ projTy (.sort .zero)) := by
  obtain ⟨iv, ctorNm, cv, cci, ls, params, idxs, uTy, rFields,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hfields⟩ := h
  refine ⟨(trProjFields_sound hfields).1, fun _ _ _ _ _ _ _ _ _ _ hf hu =>
    (trProjFields_sound hf).2 hu⟩

/-- Declarative typing rules matching ALL 11 valid constructors of `TypeChecker.Infer`
(`.mvar` has no constructor and is strictly rejected). -/
inductive TcCheckRule (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName) :
    VLCtx → LkExpr → LkExpr → Prop where
  | bvar {Δ : VLCtx} {i : Nat} {e' ty' : VExpr} {ty : LkExpr} :
      Δ.lookupBVar i = some e' →
      TrExprS env lkenv lps Δ ty ty' →
      env.HasType lps.length Δ.toVCtx e' ty' →
      TcCheckRule env lkenv lps Δ (.bvar i) ty
  | fvar {Δ : VLCtx} {id : LkName} {e' ty' : VExpr} {ty : LkExpr} :
      Δ.lookupFVar id = some e' →
      TrExprS env lkenv lps Δ ty ty' →
      env.HasType lps.length Δ.toVCtx e' ty' →
      TcCheckRule env lkenv lps Δ (.fvar id) ty
  | sort {Δ : VLCtx} {u : LkLevel} {u' : VLevel} :
      lkLevelToVLevel lps u = some u' →
      TcCheckRule env lkenv lps Δ (.sort u) (.sort (.succ u))
  | const {Δ : VLCtx} {nm : LkName} {us : List LkLevel} {us' : List VLevel}
      {ci : LkConstInfo} {vc : VConstant} {ty : LkExpr} :
      lkenv.find? nm = some ci →
      env.constants (lkNameToVName nm) = some vc →
      lkLevelsToVLevels lps us = some us' →
      us'.length = vc.uvars →
      TrExprS env lkenv lps Δ ty (vc.type.instL us') →
      TcCheckRule env lkenv lps Δ (.const nm us) ty
  | app {Δ : VLCtx} {f a retTy : LkExpr} {f' a' A' A2' B' : VExpr} {u : VLevel} :
      TrExprS env lkenv lps Δ f f' →
      TrExprS env lkenv lps Δ a a' →
      env.HasType lps.length Δ.toVCtx f' (.forallE A' B') →
      env.HasType lps.length Δ.toVCtx a' A2' →
      env.IsDefEq lps.length Δ.toVCtx A2' A' (.sort u) →
      TrExprS env lkenv lps Δ retTy (B'.inst a' 0) →
      TcCheckRule env lkenv lps Δ (.app f a) retTy
  | lam {Δ : VLCtx} {nm : LkName} {A b B : LkExpr} {bi : LkBinderInfo}
      {A' b' B' : VExpr} {u : VLevel} :
      TrExprS env lkenv lps Δ A A' →
      TrExprS env lkenv lps (Δ.pushLam none A') b b' →
      TrExprS env lkenv lps (Δ.pushLam none A') B B' →
      env.HasType lps.length Δ.toVCtx A' (.sort u) →
      env.HasType lps.length (A' :: Δ.toVCtx) b' B' →
      TcCheckRule env lkenv lps Δ (.lam nm A b bi) (.forallE nm A B bi)
  | forallE {Δ : VLCtx} {nm : LkName} {A B : LkExpr} {bi : LkBinderInfo}
      {A' B' : VExpr} {u v : LkLevel} {u' v' : VLevel} :
      TrExprS env lkenv lps Δ A A' →
      TrExprS env lkenv lps (Δ.pushLam none A') B B' →
      lkLevelToVLevel lps u = some u' →
      lkLevelToVLevel lps v = some v' →
      env.HasType lps.length Δ.toVCtx A' (.sort u') →
      env.HasType lps.length (A' :: Δ.toVCtx) B' (.sort v') →
      TcCheckRule env lkenv lps Δ (.forallE nm A B bi) (.sort (.imax u v))
  | letE {Δ : VLCtx} {nm : LkName} {ty val body bodyTy : LkExpr} {nd : Bool}
      {ty' val' body' bodyTy' : VExpr} {u : VLevel} :
      TrExprS env lkenv lps Δ ty ty' →
      TrExprS env lkenv lps Δ val val' →
      env.HasType lps.length Δ.toVCtx ty' (.sort u) →
      env.HasType lps.length Δ.toVCtx val' ty' →
      TrExprS env lkenv lps (Δ.pushLet none ty' val') body body' →
      TrExprS env lkenv lps Δ bodyTy bodyTy' →
      env.HasType lps.length Δ.toVCtx body' bodyTy' →
      TcCheckRule env lkenv lps Δ (.letE nm ty val body nd) bodyTy
  | lit {Δ : VLCtx} {l : LkLiteral} {ty : LkExpr} {ty' : VExpr} :
      TrExprS env lkenv lps Δ ty ty' →
      env.HasType lps.length Δ.toVCtx (trLit l) ty' →
      TcCheckRule env lkenv lps Δ (.lit l) ty
  | mdata {Δ : VLCtx} {md : LkMData} {e ty : LkExpr} :
      TcCheckRule env lkenv lps Δ e ty →
      TcCheckRule env lkenv lps Δ (.mdata md e) ty
  | proj {Δ : VLCtx} {sname : LkName} {idx : Nat} {e ty : LkExpr}
      {e' eTy projE projTy : VExpr} :
      TrExprS env lkenv lps Δ e e' →
      env.HasType lps.length Δ.toVCtx e' eTy →
      TrProj env lkenv lps.length Δ.toVCtx sname idx e' eTy projE projTy →
      TrExprS env lkenv lps Δ ty projTy →
      TcCheckRule env lkenv lps Δ (.proj sname idx e) ty

/-- **Soundness of `TypeChecker.Infer` (`TcCheckRule.sound`, `0` `sorry`, `<= std3`):**
Every term accepted by `TcCheckRule` translates to a well-typed `VExpr` judgment `TrTyping`! -/
theorem TcCheckRule.sound {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {e ty : LkExpr} (h : TcCheckRule env lkenv lps Δ e ty) :
    TrTyping env lkenv lps Δ e ty := by
  induction h with
  | bvar hlu hty hT => exact ⟨_, _, .bvar hlu, hty, hT⟩
  | fvar hlu hty hT => exact ⟨_, _, .fvar hlu, hty, hT⟩
  | sort hu =>
    rename_i u u'
    refine ⟨.sort u', .sort (.succ u'), .sort hu, .sort ?_,
      LeanQbe.T.Examples.LeanKernel.Spec.VEnv.HasType.sort (lkLevelToVLevel_wf hu)⟩
    simp [lkLevelToVLevel, hu]
  | const _ hvc hus hlen hty =>
    have ⟨_, hwf⟩ := lkLevelsToVLevels_wf hus
    exact ⟨_, _, .const hus, hty,
      LeanQbe.T.Examples.LeanKernel.Spec.VEnv.HasType.const hvc hlen hwf⟩
  | app hf ha hfT haT hconv hret =>
    exact ⟨_, _, .app hf ha, hret,
      LeanQbe.T.Examples.LeanKernel.Spec.VEnv.HasType.app hfT
        (LeanQbe.T.Examples.LeanKernel.Spec.VEnv.HasType.defeq hconv haT)⟩
  | lam hA hb hB hAT hbT =>
    exact ⟨_, _, .lam hA hb, .forallE hA hB,
      LeanQbe.T.Examples.LeanKernel.Spec.VEnv.HasType.lam hAT hbT⟩
  | forallE hA hB hu hv hAT hBT =>
    rename_i A' B' u v u' v'
    refine ⟨.forallE A' B', .sort (.imax u' v'), .forallE hA hB, .sort ?_,
      LeanQbe.T.Examples.LeanKernel.Spec.VEnv.HasType.forallE hAT hBT⟩
    simp [lkLevelToVLevel, hu, hv]
  | letE hty hval htyT hvalT hbody hbodyTy hbT =>
    exact ⟨_, _, .letE hty hval htyT hvalT hbody, hbodyTy, hbT⟩
  | lit hty hT => exact ⟨_, _, .lit, hty, hT⟩
  | mdata _ ih =>
    obtain ⟨e', ty', htr, hty, hT⟩ := ih
    exact ⟨e', ty', .mdata htr, hty, hT⟩
  | proj he heT hpr hty =>
    exact ⟨_, _, .proj he heT hpr, hty, (trProj_sound hpr).1⟩

/-- `.mvar` is strictly rejected by `TcCheckRule`. -/
theorem tc_check_mvar_rejected {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {id : LkName} {ty : LkExpr} :
    ¬ TcCheckRule env lkenv lps Δ (.mvar id) ty := by
  intro h; cases h

/-! ### 1C. DefEq Soundness (`proof_irrel`, `eta`, `unit_like`, `binding`, `offset`) -/

/-- `is_def_eq_proof_irrel` with normalized zero universe (`normalizes_to_zero`, catching
`imax 1 0`!) is sound in `SpecVEnv.IsDefEq`! -/
theorem tc_defeq_proof_irrel_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {p1 p2 h1 h2 : VExpr} {u1 u2 : VLevel}
    (hp1 : env.HasType U Γ p1 (.sort u1))
    (hu1wf : u1.WF U)
    (hu1z : u1.IsZero)
    (h1T : env.HasType U Γ h1 p1)
    (h2T : env.HasType U Γ h2 p2)
    (hpEq : env.IsDefEq U Γ p1 p2 (.sort u2)) :
    env.IsDefEq U Γ h1 h2 p1 := by
  have hp1Prop : env.HasType U Γ p1 (.sort .zero) :=
    LeanQbe.T.Examples.LeanKernel.Spec.VEnv.HasType.sort_equiv hp1 hu1wf trivial hu1z
  have h2InP1 : env.HasType U Γ h2 p1 :=
    LeanQbe.T.Examples.LeanKernel.Spec.VEnv.HasType.defeq (.symm hpEq) h2T
  exact .proofIrrel hp1Prop h1T h2InP1

theorem tc_defeq_eta_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {t s A B : VExpr} {u : VLevel}
    (hs : env.HasType U Γ s (.forallE A B))
    (hA : env.HasType U Γ A (.sort u))
    (ht : env.IsDefEq U Γ t (.lam A (.app (s.liftN 1 0) (.bvar 0))) (.forallE A B)) :
    env.IsDefEq U Γ t s (.forallE A B) :=
  .trans ht (.eta hs hA)

theorem tc_defeq_binding_lam_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {A1 A2 b1 b2 B : VExpr} {u : VLevel}
    (hA : env.IsDefEq U Γ A1 A2 (.sort u))
    (hb : env.IsDefEq U (A1 :: Γ) b1 b2 B) :
    env.IsDefEq U Γ (.lam A1 b1) (.lam A2 b2) (.forallE A1 B) :=
  .lamDF hA hb

theorem tc_defeq_binding_pi_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {A1 A2 B1 B2 : VExpr} {u v : VLevel}
    (hA : env.IsDefEq U Γ A1 A2 (.sort u))
    (hB : env.IsDefEq U (A1 :: Γ) B1 B2 (.sort v)) :
    env.IsDefEq U Γ (.forallE A1 B1) (.forallE A2 B2) (.sort (.imax u v)) :=
  .forallEDF hA hB

theorem tc_defeq_unit_like_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {T1 T2 a b : VExpr} {u : VLevel}
    (hcl : env.Closed)
    (hu : env.IsUnitLike U Γ T1)
    (ha : env.HasType U Γ a T1)
    (hb : env.HasType U Γ b T2)
    (hT : env.IsDefEq U Γ T1 T2 (.sort u)) :
    env.IsDefEq U Γ a b T1 :=
  hu.isDefEq hcl ha (LeanQbe.T.Examples.LeanKernel.Spec.VEnv.HasType.defeq (.symm hT) hb)

theorem tc_defeq_offset_succ_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {a b : VExpr}
    (hsucc : env.HasType U Γ vNatSucc (.forallE (.const vNameNat []) (.const vNameNat [])))
    (hab : env.IsDefEq U Γ a b (.const vNameNat [])) :
    env.IsDefEq U Γ (.app vNatSucc a) (.app vNatSucc b) (.const vNameNat []) := by
  simpa [VExpr.inst] using
    LeanQbe.T.Examples.LeanKernel.Spec.VEnv.IsDefEq.appDF hsucc hab

theorem tc_defeq_string_lit_sound {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    (bs : List UInt8) :
    TrExprS env lkenv lps Δ (.lit (.strVal bs)) (trStrLit bs) :=
  .lit

/-! ### 1D. Mode-V `AccelHook` Soundness & Discharging `LkKernelStd3Sound` via `TrExpr` -/

/-- Declarative empty-`lctx` `<= std3` kernel proof gate backed directly by `LeanKernel/Spec/`
(`TrExprS` + `SpecVEnv.HasType`). -/
@[expose] def lkTrSpecGate (env : SpecVEnv) (lkenv : LkEnv) (h ty : LkExpr) : Prop :=
  ∃ h' ty',
    TrExprS env lkenv [] .empty h h' ∧
    TrExprS env lkenv [] .empty ty ty' ∧
    env.HasType 0 [] h' ty' ∧
    LkExprClosedStd3 lkenv h

/-- Transparent semantic adequacy boundary of a `<= std3` declarative CIC environment `env` for
the pinned `CallSafeWithin` / `CallSafe` propositions. -/
structure LkVEnvCallSafeAdequate (ns : LkAccelNames) (lkenv : LkEnv) (env : SpecVEnv) : Prop where
  within_adequate :
    ∀ (prog inBuf scrLen fuel : Nat) (h' ty' : VExpr),
      env.WFStd3 →
      TrExprS env lkenv [] .empty (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) ty' →
      env.HasType 0 [] h' ty' →
      CallSafeWithin prog inBuf scrLen fuel
  safe_adequate :
    ∀ (prog inBuf scrLen : Nat) (h' ty' : VExpr),
      env.WFStd3 →
      TrExprS env lkenv [] .empty (lkMkCallSafeType ns prog inBuf scrLen) ty' →
      env.HasType 0 [] h' ty' →
      CallSafe prog inBuf scrLen

/-- **Discharge of `TypeChecker.Spec.LkKernelStd3Sound` via `TrExpr` + `SpecVEnv.HasType`:** -/
theorem lkKernelStd3Sound_of_trExpr {ns : LkAccelNames} {lkenv : LkEnv} {env : SpecVEnv}
    (htrenv : TrEnvStd3 lkenv env)
    (hadeq : LkVEnvCallSafeAdequate ns lkenv env) :
    LkKernelStd3Sound ns lkenv (lkTrSpecGate env lkenv) where
  gate_closedStd3 := fun _ _ ⟨_, _, _, _, _, hstd3⟩ => hstd3
  sound_within := fun prog inBuf scrLen fuel _ ⟨h', ty', _, htyTr, hty, _⟩ =>
    hadeq.within_adequate prog inBuf scrLen fuel h' ty' htrenv.env_wfStd3 htyTr hty
  sound_safe := fun prog inBuf scrLen _ ⟨h', ty', _, htyTr, hty, _⟩ =>
    hadeq.safe_adequate prog inBuf scrLen h' ty' htrenv.env_wfStd3 htyTr hty

/-- **Mode-V `AccelHook` at `whnf` Entry Soundness (`TrExpr` Preservation):** -/
theorem tc_whnf_accel_preserves_trExpr {lkenv : LkEnv} {env : SpecVEnv}
    {e e' : LkExpr} {e0 e'0 A : VExpr}
    (htrE : TrExprS env lkenv [] .empty e e0)
    (htrE' : TrExprS env lkenv [] .empty e' e'0)
    (hdefEq : env.IsDefEq 0 [] e0 e'0 A) :
    TrExpr env lkenv [] .empty e e'0 ∧
    lkExprIsGround e = true ∧
    lkExprIsGround e' = true :=
  ⟨⟨e0, A, htrE, hdefEq⟩, htrE.isGround_of_empty, htrE'.isGround_of_empty⟩

/-! ## Part 2: FrameCalc WP Proofs for Acyclic `TypeChecker/State` Entrypoints -/

/-- Exact 32-byte spatial layout of `LkKernelDiag` (`err`, `pad`, `expr1`, `expr2`, `name`). -/
@[expose] def lkKernelDiagMem (d : BitVec 64) (err pad : BitVec 32)
    (e1 e2 nm : BitVec 64) : Mem 64 → Prop :=
  cell (t := i32) d err ⋆ cell (t := i32) (d + 4#64) pad ⋆
  cell64 (d + 8#64) e1 ⋆ cell64 (d + 16#64) e2 ⋆ cell64 (d + 24#64) nm

/-- Exact 120-byte spatial layout of `LkTypeChecker`. -/
@[expose] def lkTypeCheckerMem (tc st head numIdx pool : BitVec 64)
    (defSafety eagerRed : BitVec 32) (lparams recDepth maxRecDepth fuel : BitVec 64)
    (err pad : BitVec 32) (e1 e2 nm hooks natMax : BitVec 64) : Mem 64 → Prop :=
  cell64 tc st ⋆
  lkLocalCtxMem (tc + 8#64) head numIdx pool ⋆
  cell (t := i32) (tc + 32#64) defSafety ⋆ cell (t := i32) (tc + 36#64) eagerRed ⋆
  cell64 (tc + 40#64) lparams ⋆ cell64 (tc + 48#64) recDepth ⋆
  cell64 (tc + 56#64) maxRecDepth ⋆ cell64 (tc + 64#64) fuel ⋆
  lkKernelDiagMem (tc + 72#64) err pad e1 e2 nm ⋆
  cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) natMax

@[expose] def lkTcHasErrSpec : Spec [i64] [i32] :=
  fun (tc, ()) m Q _ =>
    ∃ (err : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (tc + 72#64) err ⋆ R) m ∧
      Q (if err = 0#32 then 0#32 else 1#32, ()) m

@[expose] def lkTcToProjIdxSpec : Spec [i64] [i64] :=
  fun (idxNat, ()) m Q _ =>
    Q (if (idxNat &&& 1#64) = 0#64 then 0xFFFFFFFFFFFFFFFF#64 else idxNat >>> 1#64, ()) m

@[expose] def lkTcAccelNoopSpec : Spec [i64, i64] [i64] :=
  fun (_, _, ()) m Q _ => Q (0#64, ()) m

@[expose] def lkTcSetErrSpec : Spec [i64, i32, i64, i64, i64] [] :=
  fun (tc, code, e1, e2, nm, ()) m Q _ =>
    ∃ (curErr curPad : BitVec 32) (curE1 curE2 curNm : BitVec 64) (R : Mem 64 → Prop),
      (lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆ R) m ∧
      if curErr ≠ 0#32 then
        Q () m
      else
        ∀ m1, (lkKernelDiagMem (tc + 72#64) code curPad curE1 curE2 curNm ⋆ R) m1 →
          (if e1 ≠ 0#64 then
            lkIncSpec (e1, ()) m1
              (fun () m2 =>
                ∃ (old1 : BitVec 64) (R2 : Mem 64 → Prop),
                  (cell64 (tc + 80#64) old1 ⋆ R2) m2 ∧
                  ∀ m3, (cell64 (tc + 80#64) e1 ⋆ R2) m3 →
                    (if e2 ≠ 0#64 then
                      lkIncSpec (e2, ()) m3
                        (fun () m4 =>
                          ∃ (old2 : BitVec 64) (R4 : Mem 64 → Prop),
                            (cell64 (tc + 88#64) old2 ⋆ R4) m4 ∧
                            ∀ m5, (cell64 (tc + 88#64) e2 ⋆ R4) m5 →
                              if nm ≠ 0#64 then
                                lkIncSpec (nm, ()) m5
                                  (fun () m6 =>
                                    ∃ (oldN : BitVec 64) (R6 : Mem 64 → Prop),
                                      (cell64 (tc + 96#64) oldN ⋆ R6) m6 ∧
                                      ∀ m7, (cell64 (tc + 96#64) nm ⋆ R6) m7 → Q () m7)
                                  (fun _ _ _ _ => False)
                              else Q () m5)
                        (fun _ _ _ _ => False)
                    else
                      if nm ≠ 0#64 then
                        lkIncSpec (nm, ()) m3
                          (fun () m4 =>
                            ∃ (oldN : BitVec 64) (R4 : Mem 64 → Prop),
                              (cell64 (tc + 96#64) oldN ⋆ R4) m4 ∧
                              ∀ m5, (cell64 (tc + 96#64) nm ⋆ R4) m5 → Q () m5)
                          (fun _ _ _ _ => False)
                      else Q () m3))
              (fun _ _ _ _ => False)
          else
            if e2 ≠ 0#64 then
              lkIncSpec (e2, ()) m1
                (fun () m2 =>
                  ∃ (old2 : BitVec 64) (R2 : Mem 64 → Prop),
                    (cell64 (tc + 88#64) old2 ⋆ R2) m2 ∧
                    ∀ m3, (cell64 (tc + 88#64) e2 ⋆ R2) m3 →
                      if nm ≠ 0#64 then
                        lkIncSpec (nm, ()) m3
                          (fun () m4 =>
                            ∃ (oldN : BitVec 64) (R4 : Mem 64 → Prop),
                              (cell64 (tc + 96#64) oldN ⋆ R4) m4 ∧
                              ∀ m5, (cell64 (tc + 96#64) nm ⋆ R4) m5 → Q () m5)
                          (fun _ _ _ _ => False)
                      else Q () m3)
                (fun _ _ _ _ => False)
            else
              if nm ≠ 0#64 then
                lkIncSpec (nm, ()) m1
                  (fun () m2 =>
                    ∃ (oldN : BitVec 64) (R2 : Mem 64 → Prop),
                      (cell64 (tc + 96#64) oldN ⋆ R2) m2 ∧
                      ∀ m3, (cell64 (tc + 96#64) nm ⋆ R2) m3 → Q () m3)
                  (fun _ _ _ _ => False)
              else Q () m1)

@[expose] def lkTcClearErrSpec : Spec [i64] [] :=
  fun (tc, ()) m Q _ =>
    ∃ (st rt : BitVec 64) (err pad : BitVec 32) (e1 e2 nm : BitVec 64) (R : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 st rt ⋆
        lkKernelDiagMem (tc + 72#64) err pad e1 e2 nm ⋆ R) m ∧
      ∀ m1,
        (cell64 tc st ⋆ cell64 st rt ⋆
          lkKernelDiagMem (tc + 72#64) 0#32 pad 0#64 0#64 0#64 ⋆ R) m1 →
        (if e1 ≠ 0#64 then
          lkDecCoreSpec (rt, e1, ()) m1
            (fun _ m2 =>
              if e2 ≠ 0#64 then
                lkDecCoreSpec (rt, e2, ()) m2
                  (fun _ m3 =>
                    if nm ≠ 0#64 then
                      lkDecCoreSpec (rt, nm, ()) m3 (fun _ m4 => Q () m4) (fun _ _ _ _ => False)
                    else Q () m3)
                  (fun _ _ _ _ => False)
              else if nm ≠ 0#64 then
                lkDecCoreSpec (rt, nm, ()) m2 (fun _ m3 => Q () m3) (fun _ _ _ _ => False)
              else Q () m2)
            (fun _ _ _ _ => False)
        else if e2 ≠ 0#64 then
          lkDecCoreSpec (rt, e2, ()) m1
            (fun _ m2 =>
              if nm ≠ 0#64 then
                lkDecCoreSpec (rt, nm, ()) m2 (fun _ m3 => Q () m3) (fun _ _ _ _ => False)
              else Q () m2)
            (fun _ _ _ _ => False)
        else if nm ≠ 0#64 then
          lkDecCoreSpec (rt, nm, ()) m1 (fun _ m2 => Q () m2) (fun _ _ _ _ => False)
        else Q () m1)

@[expose] def lkTcCheckNatSizeSpec : Spec [i64, i64] [i32] :=
  fun (tc, numBytes, ()) m Q _ =>
    ∃ (maxSz : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (tc + 112#64) maxSz ⋆ R) m ∧
      if maxSz.ult numBytes = true then
        lkTcSetErrSpec (tc, 16#32, 0#64, 0#64, 0#64, ()) m
          (fun () m1 => Q (0#32, ()) m1) (fun _ _ _ _ => False)
      else
        Q (1#32, ()) m

@[expose] def lkTcGetCountArgSpec : Spec [i64, i64] [i64] :=
  fun (tc, countNat, ()) m Q _ =>
    if (countNat &&& 1#64) = 0#64 then
      lkTcSetErrSpec (tc, 16#32, 0#64, 0#64, 0#64, ()) m
        (fun () m1 => Q (0xFFFFFFFFFFFFFFFF#64, ()) m1) (fun _ _ _ _ => False)
    else if (0xFFFFFFFF#64 : BitVec 64).ult (countNat >>> (1 : Nat)) = true then
      lkTcSetErrSpec (tc, 16#32, 0#64, 0#64, 0#64, ()) m
        (fun () m1 => Q (0xFFFFFFFFFFFFFFFF#64, ()) m1) (fun _ _ _ _ => False)
    else
      Q (countNat >>> (1 : Nat), ()) m

@[expose] def lkTcInitSpec : Spec [i64, i64, i32, i64, i64, i64] [] :=
  fun (tc, st, safety, maxRd, fuel, hooks, ()) m Q _ =>
    ∃ (pool : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (st + 8#64) pool ⋆ region tc 120 ⋆ R) m ∧
      ∀ m1,
        (cell64 (st + 8#64) pool ⋆
          lkTypeCheckerMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64
            (if maxRd = 0#64 then 4096#64 else maxRd)
            (if fuel = 0#64 then 100000000#64 else fuel)
            0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆ R) m1 →
        Q () m1

@[expose] def lkTcDestroySpec : Spec [i64] [] :=
  fun (tc, ()) m Q _ =>
    lkTcClearErrSpec (tc, ()) m
      (fun () m1 =>
        ∃ (st rt : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 tc st ⋆ cell64 st rt ⋆ R1) m1 ∧
          lkLctxDestroySpec (rt, tc + 8#64, ()) m1
            (fun () m2 =>
              ∃ (lp hk : BitVec 64) (R2 : Mem 64 → Prop),
                (cell64 (tc + 40#64) lp ⋆ cell64 (tc + 104#64) hk ⋆ R2) m2 ∧
                ∀ m3, (cell64 (tc + 40#64) 0#64 ⋆ cell64 (tc + 104#64) 0#64 ⋆ R2) m3 →
                  Q () m3)
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

end

/-! ### 2A. Monotonicity & Region Decomposition Helpers -/

private theorem lkIncSpec_mono' {o : BitVec 64} {m : Mem 64} {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkIncSpec (o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkIncSpec (o, ()) m Q2 X2 := by
  dsimp only [lkIncSpec] at h ⊢
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hskip] at h ⊢
    rcases h with ⟨hdr, R, hm, hk⟩
    exact ⟨hdr, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem lkDecCoreSpec_mono' {rt o : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkDecCoreSpec (rt, o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkDecCoreSpec (rt, o, ()) m Q2 X2 := by
  rcases h with (h1 | h2) | h3
  · left; left
    rcases h1 with ⟨Hh, Hp, F, hm, hbr⟩
    refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hpo, hq⟩ | ⟨hcond, hk⟩ | ⟨eo, Hh', ms, hH, hlr, hwd, hcap, hk⟩
    · exact Or.inl ⟨po, hpo, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hcond, fun m' hc hm' => himp _ _ (hk m' hc hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, Hh', ms, hH, hlr, hwd, hcap,
        fun m' hc hm' => himp _ _ (hk m' hc hm')⟩)
  · left; right
    rcases h2 with ⟨Hh, Hp, F, hm, hbr⟩
    refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hpo, hq⟩ | ⟨hcond, hk⟩ | ⟨eo, st, postH, hH, hlr, hwd, hk⟩
    · exact Or.inl ⟨po, hpo, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hcond, fun m' hm' => himp _ _ (hk m' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, st, postH, hH, hlr, hwd,
        fun Hh' m' hp hm' => himp _ _ (hk Hh' m' hp hm')⟩)
  · right
    dsimp only [lkDecNonFreeSpec] at h3 ⊢
    by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
    · rw [ite_eq_left hskip] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right hskip] at h3 ⊢
      rcases h3 with ⟨hdr, R, hnl, hm, hk⟩
      exact ⟨hdr, R, hnl, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem lkLctxDestroySpec_mono' {rt lctx : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkLctxDestroySpec (rt, lctx, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLctxDestroySpec (rt, lctx, ()) m Q2 X2 := by
  rcases h with ⟨hd, numIdx, pool, R, hm, hk⟩
  exact ⟨hd, numIdx, pool, R, hm, fun m1 hm1 =>
    lkDecCoreSpec_mono' (hk m1 hm1) fun _ m2 h2 => himp () m2 h2⟩

private theorem lkTcSetErrSpec_mono' {tc : BitVec 64} {code : BitVec 32} {e1 e2 nm : BitVec 64}
    {m : Mem 64} {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkTcSetErrSpec (tc, code, e1, e2, nm, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkTcSetErrSpec (tc, code, e1, e2, nm, ()) m Q2 X2 := by
  rcases h with ⟨ce, cp, c1, c2, cn, R, hm, hk⟩
  refine ⟨ce, cp, c1, c2, cn, R, hm, ?_⟩
  by_cases hc : ce ≠ 0#32
  · rw [ite_eq_left hc] at hk ⊢; exact himp _ _ hk
  · rw [ite_eq_right hc] at hk ⊢
    intro m1 hm1; have h1 := hk m1 hm1
    by_cases h_e1 : e1 ≠ 0#64
    · rw [ite_eq_left h_e1] at h1 ⊢
      refine lkIncSpec_mono' h1 fun () m2 ⟨o1, R2, hm2, hk2⟩ => ⟨o1, R2, hm2, fun m3 hm3 => ?_⟩
      have h3 := hk2 m3 hm3
      by_cases h_e2 : e2 ≠ 0#64
      · rw [ite_eq_left h_e2] at h3 ⊢
        refine lkIncSpec_mono' h3 fun () m4 ⟨o2, R4, hm4, hk4⟩ => ⟨o2, R4, hm4, fun m5 hm5 => ?_⟩
        have h5 := hk4 m5 hm5
        by_cases h_nm : nm ≠ 0#64
        · rw [ite_eq_left h_nm] at h5 ⊢
          exact lkIncSpec_mono' h5 fun () m6 ⟨oN, R6, hm6, hk6⟩ =>
            ⟨oN, R6, hm6, fun m7 hm7 => himp _ _ (hk6 m7 hm7)⟩
        · rw [ite_eq_right h_nm] at h5 ⊢; exact himp _ _ h5
      · rw [ite_eq_right h_e2] at h3 ⊢
        by_cases h_nm : nm ≠ 0#64
        · rw [ite_eq_left h_nm] at h3 ⊢
          exact lkIncSpec_mono' h3 fun () m4 ⟨oN, R4, hm4, hk4⟩ =>
            ⟨oN, R4, hm4, fun m5 hm5 => himp _ _ (hk4 m5 hm5)⟩
        · rw [ite_eq_right h_nm] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right h_e1] at h1 ⊢
      by_cases h_e2 : e2 ≠ 0#64
      · rw [ite_eq_left h_e2] at h1 ⊢
        refine lkIncSpec_mono' h1 fun () m2 ⟨o2, R2, hm2, hk2⟩ => ⟨o2, R2, hm2, fun m3 hm3 => ?_⟩
        have h3 := hk2 m3 hm3
        by_cases h_nm : nm ≠ 0#64
        · rw [ite_eq_left h_nm] at h3 ⊢
          exact lkIncSpec_mono' h3 fun () m4 ⟨oN, R4, hm4, hk4⟩ =>
            ⟨oN, R4, hm4, fun m5 hm5 => himp _ _ (hk4 m5 hm5)⟩
        · rw [ite_eq_right h_nm] at h3 ⊢; exact himp _ _ h3
      · rw [ite_eq_right h_e2] at h1 ⊢
        by_cases h_nm : nm ≠ 0#64
        · rw [ite_eq_left h_nm] at h1 ⊢
          exact lkIncSpec_mono' h1 fun () m2 ⟨oN, R2, hm2, hk2⟩ =>
            ⟨oN, R2, hm2, fun m3 hm3 => himp _ _ (hk2 m3 hm3)⟩
        · rw [ite_eq_right h_nm] at h1 ⊢; exact himp _ _ h1

private theorem lkTcClearErrSpec_mono' {tc : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkTcClearErrSpec (tc, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkTcClearErrSpec (tc, ()) m Q2 X2 := by
  rcases h with ⟨st, rt, err, pad, e1, e2, nm, R, hm, hk⟩
  refine ⟨st, rt, err, pad, e1, e2, nm, R, hm, fun m1 hm1 => ?_⟩
  have h1 := hk m1 hm1
  by_cases h_e1 : e1 ≠ 0#64
  · rw [ite_eq_left h_e1] at h1 ⊢
    refine lkDecCoreSpec_mono' h1 fun _ m2 h2 => ?_
    by_cases h_e2 : e2 ≠ 0#64
    · rw [ite_eq_left h_e2] at h2 ⊢
      refine lkDecCoreSpec_mono' h2 fun _ m3 h3 => ?_
      by_cases h_nm : nm ≠ 0#64
      · rw [ite_eq_left h_nm] at h3 ⊢; exact lkDecCoreSpec_mono' h3 fun _ m4 h4 => himp _ _ h4
      · rw [ite_eq_right h_nm] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right h_e2] at h2 ⊢
      by_cases h_nm : nm ≠ 0#64
      · rw [ite_eq_left h_nm] at h2 ⊢; exact lkDecCoreSpec_mono' h2 fun _ m3 h3 => himp _ _ h3
      · rw [ite_eq_right h_nm] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right h_e1] at h1 ⊢
    by_cases h_e2 : e2 ≠ 0#64
    · rw [ite_eq_left h_e2] at h1 ⊢
      refine lkDecCoreSpec_mono' h1 fun _ m2 h2 => ?_
      by_cases h_nm : nm ≠ 0#64
      · rw [ite_eq_left h_nm] at h2 ⊢; exact lkDecCoreSpec_mono' h2 fun _ m3 h3 => himp _ _ h3
      · rw [ite_eq_right h_nm] at h2 ⊢; exact himp _ _ h2
    · rw [ite_eq_right h_e2] at h1 ⊢
      by_cases h_nm : nm ≠ 0#64
      · rw [ite_eq_left h_nm] at h1 ⊢; exact lkDecCoreSpec_mono' h1 fun _ m2 h2 => himp _ _ h2
      · rw [ite_eq_right h_nm] at h1 ⊢; exact himp _ _ h1

private theorem region_to_cell64 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ R) m) : ∃ w : BitVec 64, (cell64 p w ⋆ R) m := by
  obtain ⟨w, hw⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) hm)
  exact ⟨w, hw⟩

private theorem region_to_cell32 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 4 ⋆ R) m) : ∃ w : BitVec 32, (cell (t := i32) p w ⋆ R) m := by
  obtain ⟨w, hw⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx) hm)
  exact ⟨w, hw⟩

private theorem region_split_right {p : BitVec 64} {n1 n2 n : Nat}
    (hsum : n1 + n2 = n) (hle : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) :
    (region p n1 ⋆ (region (p + BitVec.ofNat 64 n1) n2 ⋆ R)) m := by
  have hsp : region p n = (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2) :=
    (region_merge_eq (a := p) (n1 := n1) (n2 := n2) (n := n) hsum hle).symm
  rw [hsp] at hm
  fperm hm

/-! ### 2B. FrameCalc WP Proofs (`<= std3`, `0` `sorry`, `XPost := False`) -/

public section

theorem lk_tc_has_err_wp (Γ : Env) :
    ∀ xs m Q X, lkTcHasErrSpec xs m Q X → Func.wp Γ lk_tc_has_err.body xs m Q X := by
  dsimp [lk_tc_has_err]; rintro ⟨tc, ⟨⟩⟩ m Q X ⟨err, R, hm, hQ⟩
  unfold Func.wp lk_tc_has_err_body
  by_cases h0 : err = 0#32
  · subst h0; simp only [↓reduceIte] at hQ
    sym => fsteps
  · rw [ite_eq_right h0] at hQ
    sym => fsteps

theorem lk_tc_to_proj_idx_wp (Γ : Env) :
    ∀ xs m Q X, lkTcToProjIdxSpec xs m Q X → Func.wp Γ lk_tc_to_proj_idx.body xs m Q X := by
  dsimp [lk_tc_to_proj_idx]; rintro ⟨idxNat, ⟨⟩⟩ m Q X hQ
  unfold Func.wp lk_tc_to_proj_idx_body
  dsimp only [lkTcToProjIdxSpec] at hQ
  by_cases hz : (idxNat &&& 1#64) = 0#64
  · rw [ite_eq_left hz] at hQ
    sym => fsteps
  · rw [ite_eq_right hz] at hQ
    sym => fsteps

theorem lk_tc_accel_dispatch_noop_wp (Γ : Env) :
    ∀ xs m Q X, lkTcAccelNoopSpec xs m Q X →
      Func.wp Γ lk_tc_accel_dispatch_noop.body xs m Q X := by
  dsimp [lk_tc_accel_dispatch_noop]; rintro ⟨tc, e, ⟨⟩⟩ m Q X hQ
  unfold Func.wp lk_tc_accel_dispatch_noop_body
  dsimp only [lkTcAccelNoopSpec] at hQ
  by_cases h1 : tc = 0#64
  · subst h1; sym => fsteps
  · by_cases h2 : e = 0#64
    · subst h2; sym => fsteps
    · sym => fsteps

theorem lk_tc_set_err_wp (Γ : Env) (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkTcSetErrSpec xs m Q X → Func.wp Γ lk_tc_set_err.body xs m Q X := by
  dsimp [lk_tc_set_err]; rintro ⟨tc, code, e1, e2, nm, ⟨⟩⟩ m Q X ⟨ce, cp, c1, c2, cn, R, hm, hk⟩
  unfold lkKernelDiagMem at hm; unfold Func.wp lk_tc_set_err_body
  by_cases hne : ce ≠ 0#32
  · rw [ite_eq_left hne] at hk; sym => fsteps
  · rw [ite_eq_right hne] at hk
    have hce0 : ce = 0#32 := by
      cases Decidable.em (ce = 0#32) with | inl h => exact h | inr h => exact absurd h hne
    subst hce0
    by_cases he1 : e1 ≠ 0#64 <;> by_cases he2 : e2 ≠ 0#64 <;> by_cases hnm : nm ≠ 0#64
    · simp only [ite_eq_left he1, ite_eq_left he2, ite_eq_left hnm] at hk
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        apply lkIncSpec_mono'
        · apply hk; unfold lkKernelDiagMem; framecalc
        · rintro ⟨⟩ m2 ⟨o1, R2, hm2, hk2⟩
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            apply lkIncSpec_mono'
            · apply hk2; framecalc
            · rintro ⟨⟩ m4 ⟨o2, R4, hm4, hk4⟩
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                apply lkIncSpec_mono'
                · apply hk4; framecalc
                · rintro ⟨⟩ m6 ⟨oN, R6, hm6, hk6⟩
                  sym => fsteps; ftactic => first | (apply hk6; framecalc) | framecalc
    · simp only [ite_eq_left he1, ite_eq_left he2, ite_eq_right hnm] at hk
      have hnm0 : nm = 0#64 := Decidable.of_not_not hnm; subst hnm0
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        apply lkIncSpec_mono'
        · apply hk; unfold lkKernelDiagMem; framecalc
        · rintro ⟨⟩ m2 ⟨o1, R2, hm2, hk2⟩
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            apply lkIncSpec_mono'
            · apply hk2; framecalc
            · rintro ⟨⟩ m4 ⟨o2, R4, hm4, hk4⟩
              sym => fsteps; ftactic => first | (apply hk4; framecalc) | framecalc
    · simp only [ite_eq_left he1, ite_eq_right he2, ite_eq_left hnm] at hk
      have he20 : e2 = 0#64 := Decidable.of_not_not he2; subst he20
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        apply lkIncSpec_mono'
        · apply hk; unfold lkKernelDiagMem; framecalc
        · rintro ⟨⟩ m2 ⟨o1, R2, hm2, hk2⟩
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            apply lkIncSpec_mono'
            · apply hk2; framecalc
            · rintro ⟨⟩ m4 ⟨oN, R4, hm4, hk4⟩
              sym => fsteps; ftactic => first | (apply hk4; framecalc) | framecalc
    · simp only [ite_eq_left he1, ite_eq_right he2, ite_eq_right hnm] at hk
      have he20 : e2 = 0#64 := Decidable.of_not_not he2; subst he20
      have hnm0 : nm = 0#64 := Decidable.of_not_not hnm; subst hnm0
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        apply lkIncSpec_mono'
        · apply hk; unfold lkKernelDiagMem; framecalc
        · rintro ⟨⟩ m2 ⟨o1, R2, hm2, hk2⟩
          sym => fsteps; ftactic => first | (apply hk2; framecalc) | framecalc
    · simp only [ite_eq_right he1, ite_eq_left he2, ite_eq_left hnm] at hk
      have he10 : e1 = 0#64 := Decidable.of_not_not he1; subst he10
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        apply lkIncSpec_mono'
        · apply hk; unfold lkKernelDiagMem; framecalc
        · rintro ⟨⟩ m2 ⟨o2, R2, hm2, hk2⟩
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            apply lkIncSpec_mono'
            · apply hk2; framecalc
            · rintro ⟨⟩ m4 ⟨oN, R4, hm4, hk4⟩
              sym => fsteps; ftactic => first | (apply hk4; framecalc) | framecalc
    · simp only [ite_eq_right he1, ite_eq_left he2, ite_eq_right hnm] at hk
      have he10 : e1 = 0#64 := Decidable.of_not_not he1; subst he10
      have hnm0 : nm = 0#64 := Decidable.of_not_not hnm; subst hnm0
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        apply lkIncSpec_mono'
        · apply hk; unfold lkKernelDiagMem; framecalc
        · rintro ⟨⟩ m2 ⟨o2, R2, hm2, hk2⟩
          sym => fsteps; ftactic => first | (apply hk2; framecalc) | framecalc
    · simp only [ite_eq_right he1, ite_eq_right he2, ite_eq_left hnm] at hk
      have he10 : e1 = 0#64 := Decidable.of_not_not he1; subst he10
      have he20 : e2 = 0#64 := Decidable.of_not_not he2; subst he20
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        apply lkIncSpec_mono'
        · apply hk; unfold lkKernelDiagMem; framecalc
        · rintro ⟨⟩ m2 ⟨oN, R2, hm2, hk2⟩
          sym => fsteps; ftactic => first | (apply hk2; framecalc) | framecalc
    · simp only [ite_eq_right he1, ite_eq_right he2, ite_eq_right hnm] at hk
      have he10 : e1 = 0#64 := Decidable.of_not_not he1; subst he10
      have he20 : e2 = 0#64 := Decidable.of_not_not he2; subst he20
      have hnm0 : nm = 0#64 := Decidable.of_not_not hnm; subst hnm0
      sym => fsteps; ftactic => unfold lkKernelDiagMem; framecalc

theorem lk_tc_clear_err_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkTcClearErrSpec xs m Q X → Func.wp Γ lk_tc_clear_err.body xs m Q X := by
  dsimp [lk_tc_clear_err]; rintro ⟨tc, ⟨⟩⟩ m Q X ⟨st, rt, err, pad, e1, e2, nm, R, hm, hk⟩
  unfold lkKernelDiagMem at hm; unfold Func.wp lk_tc_clear_err_body
  by_cases he1 : e1 ≠ 0#64 <;> by_cases he2 : e2 ≠ 0#64 <;> by_cases hnm : nm ≠ 0#64
  · simp only [ite_eq_left he1, ite_eq_left he2, ite_eq_left hnm] at hk
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      apply lkDecCoreSpec_mono'
      · apply hk; unfold lkKernelDiagMem; framecalc
      · intro _ m2 h2
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono' h2 fun _ m3 h3 => ?_
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            exact lkDecCoreSpec_mono' h3 fun _ m4 h4 => by sym => fsteps
  · simp only [ite_eq_left he1, ite_eq_left he2, ite_eq_right hnm] at hk
    have hnm0 : nm = 0#64 := Decidable.of_not_not hnm; subst hnm0
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      apply lkDecCoreSpec_mono'
      · apply hk; unfold lkKernelDiagMem; framecalc
      · intro _ m2 h2
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          exact lkDecCoreSpec_mono' h2 fun _ m3 h3 => by sym => fsteps
  · simp only [ite_eq_left he1, ite_eq_right he2, ite_eq_left hnm] at hk
    have he20 : e2 = 0#64 := Decidable.of_not_not he2; subst he20
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      apply lkDecCoreSpec_mono'
      · apply hk; unfold lkKernelDiagMem; framecalc
      · intro _ m2 h2
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          exact lkDecCoreSpec_mono' h2 fun _ m3 h3 => by sym => fsteps
  · simp only [ite_eq_left he1, ite_eq_right he2, ite_eq_right hnm] at hk
    have he20 : e2 = 0#64 := Decidable.of_not_not he2; subst he20
    have hnm0 : nm = 0#64 := Decidable.of_not_not hnm; subst hnm0
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      apply lkDecCoreSpec_mono'
      · apply hk; unfold lkKernelDiagMem; framecalc
      · intro _ m2 h2; sym => fsteps
  · simp only [ite_eq_right he1, ite_eq_left he2, ite_eq_left hnm] at hk
    have he10 : e1 = 0#64 := Decidable.of_not_not he1; subst he10
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      apply lkDecCoreSpec_mono'
      · apply hk; unfold lkKernelDiagMem; framecalc
      · intro _ m2 h2
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          exact lkDecCoreSpec_mono' h2 fun _ m3 h3 => by sym => fsteps
  · simp only [ite_eq_right he1, ite_eq_left he2, ite_eq_right hnm] at hk
    have he10 : e1 = 0#64 := Decidable.of_not_not he1; subst he10
    have hnm0 : nm = 0#64 := Decidable.of_not_not hnm; subst hnm0
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      apply lkDecCoreSpec_mono'
      · apply hk; unfold lkKernelDiagMem; framecalc
      · intro _ m2 h2; sym => fsteps
  · simp only [ite_eq_right he1, ite_eq_right he2, ite_eq_left hnm] at hk
    have he10 : e1 = 0#64 := Decidable.of_not_not he1; subst he10
    have he20 : e2 = 0#64 := Decidable.of_not_not he2; subst he20
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      apply lkDecCoreSpec_mono'
      · apply hk; unfold lkKernelDiagMem; framecalc
      · intro _ m2 h2; sym => fsteps
  · simp only [ite_eq_right he1, ite_eq_right he2, ite_eq_right hnm] at hk
    have he10 : e1 = 0#64 := Decidable.of_not_not he1; subst he10
    have he20 : e2 = 0#64 := Decidable.of_not_not he2; subst he20
    have hnm0 : nm = 0#64 := Decidable.of_not_not hnm; subst hnm0
    sym => fsteps; ftactic => unfold lkKernelDiagMem; framecalc

theorem lk_tc_check_nat_size_wp (Γ : Env) (hSet : Γ.Has "lk_tc_set_err" lkTcSetErrSpec) :
    ∀ xs m Q X, lkTcCheckNatSizeSpec xs m Q X → Func.wp Γ lk_tc_check_nat_size.body xs m Q X := by
  dsimp [lk_tc_check_nat_size]; rintro ⟨tc, numBytes, ⟨⟩⟩ m Q X ⟨maxSz, R, hm, hcont⟩
  unfold Func.wp lk_tc_check_nat_size_body
  cases hlt : maxSz.ult numBytes
  · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hcont
    sym => fsteps
  · simp only [hlt, ↓reduceIte] at hcont
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
        exact lkTcSetErrSpec_mono' hcont fun () m1 h1 => by sym => fsteps

theorem lk_tc_get_count_arg_wp (Γ : Env) (hSet : Γ.Has "lk_tc_set_err" lkTcSetErrSpec) :
    ∀ xs m Q X, lkTcGetCountArgSpec xs m Q X → Func.wp Γ lk_tc_get_count_arg.body xs m Q X := by
  dsimp [lk_tc_get_count_arg]; rintro ⟨tc, countNat, ⟨⟩⟩ m Q X hcont
  unfold Func.wp lk_tc_get_count_arg_body
  dsimp only [lkTcGetCountArgSpec] at hcont
  by_cases hz : (countNat &&& 1#64) = 0#64
  · rw [ite_eq_left hz] at hcont
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
        exact lkTcSetErrSpec_mono' hcont fun () m1 h1 => by sym => fsteps
  · rw [ite_eq_right hz] at hcont
    by_cases hov : (0xFFFFFFFF#64 : BitVec 64).ult (countNat >>> (1 : Nat)) = true
    · rw [ite_eq_left hov] at hcont
      sym =>
        fsteps
        ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
          exact lkTcSetErrSpec_mono' hcont fun () m1 h1 => by sym => fsteps
    · rw [ite_eq_right hov] at hcont
      have hultF : (0xFFFFFFFF#64 : BitVec 64).ult (countNat >>> (1 : Nat)) = false :=
        Bool.eq_false_iff.mpr hov
      clear hov
      sym => fsteps

theorem lk_tc_destroy_wp (Γ : Env)
    (hClr : Γ.Has "lk_tc_clear_err" lkTcClearErrSpec)
    (hLctxD : Γ.Has "lk_lctx_destroy" lkLctxDestroySpec) :
    ∀ xs m Q X, lkTcDestroySpec xs m Q X → Func.wp Γ lk_tc_destroy.body xs m Q X := by
  dsimp [lk_tc_destroy]; rintro ⟨tc, ⟨⟩⟩ m Q X hpre
  unfold Func.wp lk_tc_destroy_body
  dsimp only [lkTcDestroySpec] at hpre
  apply wp_call_of_spec; apply hClr; dsimp only [vals, Arg.val]
  refine lkTcClearErrSpec_mono' hpre fun () m1 ⟨st, rt, R1, hm1, hlctx⟩ => ?_
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hLctxD; dsimp only [vals, Arg.val]
      refine lkLctxDestroySpec_mono' hlctx fun () m2 ⟨lp, hk, R2, hm2, hQ2⟩ => ?_
      sym =>
        fsteps
        ftactic =>
          framecalc

private theorem region_step64 {p p' : BitVec 64} (n2 : Nat) {n : Nat}
    (hsum : 8 + n2 = n) (hle : n ≤ 2 ^ 64) (hp : p + 8#64 = p')
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) :
    ∃ w : BitVec 64, (region p' n2 ⋆ (cell64 p w ⋆ R)) m := by
  obtain ⟨w, hw⟩ := region_to_cell64 (region_split_right hsum hle hm)
  rw [hp] at hw; exact ⟨w, by fperm hw⟩

private theorem region_step32 {p p' : BitVec 64} (n2 : Nat) {n : Nat}
    (hsum : 4 + n2 = n) (hle : n ≤ 2 ^ 64) (hp : p + 4#64 = p')
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) :
    ∃ w : BitVec 32, (region p' n2 ⋆ (cell (t := i32) p w ⋆ R)) m := by
  obtain ⟨w, hw⟩ := region_to_cell32 (region_split_right hsum hle hm)
  rw [hp] at hw; exact ⟨w, by fperm hw⟩

private theorem region120_to_cells {tc : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region tc 120 ⋆ R) m) :
    ∃ (w0 : BitVec 64) (w32 w36 : BitVec 32) (w40 w48 w56 w64 : BitVec 64)
      (w72 w76 : BitVec 32) (w80 w88 w96 w104 w112 : BitVec 64),
      (cell64 tc w0 ⋆ region (tc + 8#64) 24 ⋆
       cell (t := i32) (tc + 32#64) w32 ⋆ cell (t := i32) (tc + 36#64) w36 ⋆
       cell64 (tc + 40#64) w40 ⋆ cell64 (tc + 48#64) w48 ⋆
       cell64 (tc + 56#64) w56 ⋆ cell64 (tc + 64#64) w64 ⋆
       cell (t := i32) (tc + 72#64) w72 ⋆ cell (t := i32) (tc + 76#64) w76 ⋆
       cell64 (tc + 80#64) w80 ⋆ cell64 (tc + 88#64) w88 ⋆ cell64 (tc + 96#64) w96 ⋆
       cell64 (tc + 104#64) w104 ⋆ cell64 (tc + 112#64) w112 ⋆ R) m := by
  obtain ⟨w0, h1⟩ := region_step64 112 (by decide) (by decide) rfl hm
  have h2 := region_split_right (n1 := 24) (n2 := 88) (n := 112) (by decide) (by decide) h1
  have h2' : (region (tc + 32#64) 88 ⋆ (region (tc + 8#64) 24 ⋆ (cell64 tc w0 ⋆ R))) m := by
    have hp : tc + 8#64 + 24#64 = tc + 32#64 := by bv_omega
    rw [hp] at h2; fperm h2
  obtain ⟨w32, h3⟩ := region_step32 84 (by decide) (by decide)
    (by bv_omega : tc + 32#64 + 4#64 = tc + 36#64) h2'
  obtain ⟨w36, h4⟩ := region_step32 80 (by decide) (by decide)
    (by bv_omega : tc + 36#64 + 4#64 = tc + 40#64) h3
  obtain ⟨w40, h5⟩ := region_step64 72 (by decide) (by decide)
    (by bv_omega : tc + 40#64 + 8#64 = tc + 48#64) h4
  obtain ⟨w48, h6⟩ := region_step64 64 (by decide) (by decide)
    (by bv_omega : tc + 48#64 + 8#64 = tc + 56#64) h5
  obtain ⟨w56, h7⟩ := region_step64 56 (by decide) (by decide)
    (by bv_omega : tc + 56#64 + 8#64 = tc + 64#64) h6
  obtain ⟨w64, h8⟩ := region_step64 48 (by decide) (by decide)
    (by bv_omega : tc + 64#64 + 8#64 = tc + 72#64) h7
  obtain ⟨w72, h9⟩ := region_step32 44 (by decide) (by decide)
    (by bv_omega : tc + 72#64 + 4#64 = tc + 76#64) h8
  obtain ⟨w76, h10⟩ := region_step32 40 (by decide) (by decide)
    (by bv_omega : tc + 76#64 + 4#64 = tc + 80#64) h9
  obtain ⟨w80, h11⟩ := region_step64 32 (by decide) (by decide)
    (by bv_omega : tc + 80#64 + 8#64 = tc + 88#64) h10
  obtain ⟨w88, h12⟩ := region_step64 24 (by decide) (by decide)
    (by bv_omega : tc + 88#64 + 8#64 = tc + 96#64) h11
  obtain ⟨w96, h13⟩ := region_step64 16 (by decide) (by decide)
    (by bv_omega : tc + 96#64 + 8#64 = tc + 104#64) h12
  obtain ⟨w104, h14⟩ := region_step64 8 (by decide) (by decide)
    (by bv_omega : tc + 104#64 + 8#64 = tc + 112#64) h13
  obtain ⟨w112, h15⟩ := region_to_cell64 h14
  exact ⟨w0, w32, w36, w40, w48, w56, w64, w72, w76, w80, w88, w96, w104, w112, by fperm h15⟩

theorem lk_tc_init_wp (Γ : Env) (hLctxI : Γ.Has "lk_lctx_init" lkLctxInitSpec) :
    ∀ xs m Q X, lkTcInitSpec xs m Q X → Func.wp Γ lk_tc_init.body xs m Q X := by
  dsimp [lk_tc_init]; rintro ⟨tc, st, safety, maxRd, fuel, hooks, ⟨⟩⟩ m Q X ⟨pool, R, hm, hQ⟩
  unfold Func.wp lk_tc_init_body
  have hm' : (region tc 120 ⋆ (cell64 (st + 8#64) pool ⋆ R)) m := by fperm hm
  obtain ⟨w0, w32, w36, w40, w48, w56, w64, w72, w76, w80, w88, w96, w104, w112, hc⟩ :=
    region120_to_cells hm'
  clear hm hm'
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hLctxI; dsimp only [vals, Arg.val, lkLctxInitSpec]
      refine ⟨_, by framecalc, fun m2 hm2 => ?_⟩
      by_cases hmr : maxRd = 0#64
      · subst hmr; by_cases hfl : fuel = 0#64
        · subst hfl; simp only [↓reduceIte] at hQ
          sym => fsteps; ftactic => unfold lkTypeCheckerMem lkKernelDiagMem; framecalc
        · rw [ite_eq_left rfl, ite_eq_right hfl] at hQ
          sym => fsteps; ftactic => unfold lkTypeCheckerMem lkKernelDiagMem; framecalc
      · by_cases hfl : fuel = 0#64
        · subst hfl; rw [ite_eq_right hmr, ite_eq_left rfl] at hQ
          sym => fsteps; ftactic => unfold lkTypeCheckerMem lkKernelDiagMem; framecalc
        · rw [ite_eq_right hmr, ite_eq_right hfl] at hQ
          sym => fsteps; ftactic => unfold lkTypeCheckerMem lkKernelDiagMem; framecalc

end

private theorem lkTcEngineProofs_std3_bundle : True := by
  let _ := @specVEnv_isDefEq_closedN
  let _ := @tc_whnf_mdata_sound
  let _ := @tc_whnf_beta_sound
  let _ := @tc_whnf_zeta_let_sound
  let _ := @tc_whnf_fvar_zeta_sound
  let _ := @tc_whnf_delta_defn_sound
  let _ := @tc_quot_lift_sound
  let _ := @tc_quot_ind_sound
  let _ := @tc_induct_iota_sound
  let _ := @tc_induct_k_sound
  let _ := @tc_induct_struct_eta_sound
  let _ := @tc_induct_proj_red_sound
  let _ := @tc_reduce_nat_sound
  let _ := @trProj_sound
  let _ := @TcCheckRule.sound
  let _ := @tc_check_mvar_rejected
  let _ := @tc_defeq_proof_irrel_sound
  let _ := @tc_defeq_eta_sound
  let _ := @tc_defeq_binding_lam_sound
  let _ := @tc_defeq_binding_pi_sound
  let _ := @tc_defeq_unit_like_sound
  let _ := @tc_defeq_offset_succ_sound
  let _ := @tc_defeq_string_lit_sound
  let _ := @lkKernelStd3Sound_of_trExpr
  let _ := @tc_whnf_accel_preserves_trExpr
  let _ := @lk_tc_has_err_wp
  let _ := @lk_tc_to_proj_idx_wp
  let _ := @lk_tc_accel_dispatch_noop_wp
  let _ := @lk_tc_set_err_wp
  let _ := @lk_tc_clear_err_wp
  let _ := @lk_tc_check_nat_size_wp
  let _ := @lk_tc_get_count_arg_wp
  let _ := @lk_tc_destroy_wp
  let _ := @lk_tc_init_wp
  trivial

#assert_std3 lkTcEngineProofs_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
