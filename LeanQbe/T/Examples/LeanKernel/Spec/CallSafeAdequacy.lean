/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacyBase
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
meta import LeanQbe.T.Native.Std3Guard

/-!
# Semantic Adequacy & Discharge of `LkVEnvCallSafeAdequate` (`Spec/CallSafeAdequacy`)

Discharges `TypeChecker.EngineProofs.LkVEnvCallSafeAdequate` directly from the set-theoretic
model in `Spec/Model*`, `Spec/Consistency.lean`, and `Spec/CallSafeAdequacyBase.lean` (`0` ISA
imports, `0` `import Lean`, `0` `sorry`, `0` custom axioms, `100% <= std3`), eliminating the
external `hadeq` hypothesis from `TypeChecker.EngineCert.lkTcEngine_modeV_topSpec_of_trExpr`:

1. **Deterministic `TrExprS` Inversion & Faithful `VEnv` Reduction (`VEnvFaithfulLqb0`)**:
   - `trExprS_callSafeWithinType_inv`, `trExprS_callSafeType_inv`,
     `trExprS_callSafeWithinBody_inv`, `trExprS_callSafeBody_inv`,
   - `vEnvFaithfulLqb0_of_trEnv_unbounded` (auto-deriving `CallSafeWithin` / `CallSafe` unfolding
     from `TrEnv'` + `LkEnvPinnedForLqb0`),
   - `evalExpr_callSafeWithin_eq_propFalse_of_not` & `evalExpr_callSafe_uninhabited_of_not`.
2. **Discharge of `LkVEnvCallSafeAdequate` (Bounded `Sort 0..8` & Unbounded `OmegaInaccessible`)**:
   - `lkVEnvCallSafeAdequateB8_of_consistency` & `lkVEnvCallSafeAdequate_bounded` (`Sort 0..8`,
     `0` extra axioms, `<= std3`),
   - `lkVEnvCallSafeAdequate_unbounded` (unbounded `∀ u`, parametric over `H : OmegaInaccessible`),
   - `lkKernelStd3Sound_bounded_of_consistency` & `lkKernelStd3Sound_unbounded_of_inaccessible`.
3. **Eliminated-`hadeq` End-to-End Mode-V Top-Spec Theorems**:
   - `lkTcEngine_modeV_topSpec_bounded_of_consistency` (`0` `hadeq`, `0` `OmegaInaccessible`,
     `<= std3`),
   - `lkTcEngine_modeV_topSpec_bounded_of_trExpr` (`0` `hadeq`, unmodified `lkTrSpecGate`),
   - `lkTcEngine_modeV_topSpec_unbounded_of_inaccessible` (`0` `hadeq`, parametric only over
     `H : OmegaInaccessible`).
4. **Concrete Prelude Witnesses (`Cert.envPrelude` & `envPreludeFullStd3`)**:
   - `nv_eq_bool_false_true_rejected_bounded` & `nv_eq_bool_false_true_rejected_unbounded`,
   - `nv_fullStd3_eq_bool_false_true_rejected_bounded` &
     `nv_fullStd3_eq_bool_false_true_rejected_unbounded`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs

public section

/-! ## 1. Deterministic `TrExprS` Inversion & Faithful `VEnv` Reduction (`VEnvFaithfulLqb0`) -/

/-- Pure `VExpr` type `Nat → Nat → Nat → Nat → Prop` of `CallSafeWithin`. -/
@[expose] def vCallSafeWithinType : VExpr :=
  let natTy := VExpr.const vNameNat []
  .forallE natTy (.forallE natTy (.forallE natTy (.forallE natTy (.sort .zero))))

/-- Pure `VExpr` type `Nat → Nat → Nat → Prop` of `CallSafe`. -/
@[expose] def vCallSafeType : VExpr :=
  let natTy := VExpr.const vNameNat []
  .forallE natTy (.forallE natTy (.forallE natTy (.sort .zero)))

/-- Exact Layer 1A translation of `lkCallSafeWithinBody ns`. -/
@[expose] def vCallSafeWithinBody (ns : LkAccelNames) : VExpr :=
  let natTy := VExpr.const (lkNameToVName ns.natName) []
  let boolTy := VExpr.const vNameBool []
  let prodNatNat := .app (.app (.const (lkNameToVName ns.prodName) [.zero, .zero]) natTy) natTy
  let call := VExpr.apps (.const (lkNameToVName ns.runSafeLqb0Name) [])
    [.bvar 3, .bvar 2, .bvar 1, .bvar 0]
  let isOk := .app (.app (.const (VName.mkStr2 "Res" "isOk") []) prodNatNat) call
  let eqApp :=
    .app (.app (.app (.const vNameEq [.succ .zero]) boolTy) isOk) (.const vNameBoolTrue [])
  .lam natTy (.lam natTy (.lam natTy (.lam natTy eqApp)))

/-- Exact Layer 1A translation of `lkCallSafeBody ns`. -/
@[expose] def vCallSafeBody (ns : LkAccelNames) : VExpr :=
  let natTy := VExpr.const (lkNameToVName ns.natName) []
  let within := VExpr.apps (.const (lkNameToVName ns.callSafeWithinName) [])
    [.bvar 3, .bvar 2, .bvar 1, .bvar 0]
  let exBody := .app (.app (.const vNameExists [.succ .zero]) natTy) (.lam natTy within)
  .lam natTy (.lam natTy (.lam natTy exBody))

/-- Ground `VExpr` `@Res.isOk (Prod.{0, 0} Nat Nat) (runSafeLqb0 p i s f)`. -/
@[expose] def vRunSafeLqb0IsOk (ns : LkAccelNames) (prog inBuf scrLen fuel : Nat) : VExpr :=
  let natTy := VExpr.const (lkNameToVName ns.natName) []
  let prodNatNat := .app (.app (.const (lkNameToVName ns.prodName) [.zero, .zero]) natTy) natTy
  let call := VExpr.apps (.const (lkNameToVName ns.runSafeLqb0Name) [])
    [trNatLit prog, trNatLit inBuf, trNatLit scrLen, trNatLit fuel]
  .app (.app (.const (VName.mkStr2 "Res" "isOk") []) prodNatNat) call

/-- Ground `VExpr` `CallSafeWithin prog inBuf scrLen fuel`. -/
@[expose] def vCallSafeWithinApp (ns : LkAccelNames) (prog inBuf scrLen fuel : Nat) : VExpr :=
  VExpr.apps (.const (lkNameToVName ns.callSafeWithinName) [])
    [trNatLit prog, trNatLit inBuf, trNatLit scrLen, trNatLit fuel]

/-- Ground `VExpr` `CallSafe prog inBuf scrLen`. -/
@[expose] def vCallSafeApp (ns : LkAccelNames) (prog inBuf scrLen : Nat) : VExpr :=
  VExpr.apps (.const (lkNameToVName ns.callSafeName) [])
    [trNatLit prog, trNatLit inBuf, trNatLit scrLen]

private theorem trExprS_const_nil_inv {env : VEnv} {lkenv : LkEnv} {Δ : VLCtx}
    {nm : LkName} {e' : VExpr}
    (h : TrExprS env lkenv [] Δ (.const nm []) e') :
    e' = .const (lkNameToVName nm) [] := by
  cases h with
  | const hus =>
    cases hus
    rfl

private theorem trExprS_const_one_inv {env : VEnv} {lkenv : LkEnv} {Δ : VLCtx}
    {nm : LkName} {e' : VExpr}
    (h : TrExprS env lkenv [] Δ (.const nm [.succ .zero]) e') :
    e' = .const (lkNameToVName nm) [.succ .zero] := by
  cases h with
  | const hus =>
    simp [lkLevelsToVLevels, lkLevelToVLevel] at hus
    subst hus
    rfl

private theorem trExprS_const_zeros_inv {env : VEnv} {lkenv : LkEnv} {Δ : VLCtx}
    {nm : LkName} {e' : VExpr}
    (h : TrExprS env lkenv [] Δ (.const nm [.zero, .zero]) e') :
    e' = .const (lkNameToVName nm) [.zero, .zero] := by
  cases h with
  | const hus =>
    simp [lkLevelsToVLevels, lkLevelToVLevel] at hus
    subst hus
    rfl

private theorem trExprS_lit_inv {env : VEnv} {lkenv : LkEnv} {Δ : VLCtx}
    {l : LkLiteral} {e' : VExpr}
    (h : TrExprS env lkenv [] Δ (.lit l) e') :
    e' = trLit l := by
  cases h
  rfl

private theorem trExprS_bvar_inv {env : VEnv} {lkenv : LkEnv} {Δ : VLCtx}
    {i : Nat} {e' : VExpr}
    (h : TrExprS env lkenv [] Δ (.bvar i) e') :
    Δ.lookupBVar i = some e' := by
  cases h with
  | bvar hlu => exact hlu

/-- Exact deterministic inversion of `TrExprS` on `lkMkCallSafeWithinType`. -/
theorem trExprS_callSafeWithinType_inv {env : VEnv} {lkenv : LkEnv} {ns : LkAccelNames}
    {prog inBuf scrLen fuel : Nat} {ty' : VExpr}
    (h : TrExprS env lkenv [] .empty (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) ty') :
    ty' = vCallSafeWithinApp ns prog inBuf scrLen fuel := by
  unfold lkMkCallSafeWithinType lkMkAppSpine at h
  dsimp only [List.foldl] at h
  cases h with | app h1 ha4 =>
  cases h1 with | app h2 ha3 =>
  cases h2 with | app h3 ha2 =>
  cases h3 with | app h4 ha1 =>
  rw [trExprS_const_nil_inv h4, trExprS_lit_inv ha1, trExprS_lit_inv ha2,
    trExprS_lit_inv ha3, trExprS_lit_inv ha4]
  rfl

/-- Exact deterministic inversion of `TrExprS` on `lkMkCallSafeType`. -/
theorem trExprS_callSafeType_inv {env : VEnv} {lkenv : LkEnv} {ns : LkAccelNames}
    {prog inBuf scrLen : Nat} {ty' : VExpr}
    (h : TrExprS env lkenv [] .empty (lkMkCallSafeType ns prog inBuf scrLen) ty') :
    ty' = vCallSafeApp ns prog inBuf scrLen := by
  unfold lkMkCallSafeType lkMkAppSpine at h
  dsimp only [List.foldl] at h
  cases h with | app h1 ha3 =>
  cases h1 with | app h2 ha2 =>
  cases h2 with | app h3 ha1 =>
  rw [trExprS_const_nil_inv h3, trExprS_lit_inv ha1, trExprS_lit_inv ha2, trExprS_lit_inv ha3]
  rfl

/-- Exact deterministic inversion of `TrExprS` on `lkCallSafeWithinBody ns`. -/
theorem trExprS_callSafeWithinBody_inv {env : VEnv} {lkenv : LkEnv} {ns : LkAccelNames}
    {val' : VExpr}
    (h : TrExprS env lkenv [] .empty (lkCallSafeWithinBody ns) val') :
    val' = vCallSafeWithinBody ns := by
  unfold lkCallSafeWithinBody lkMkAppSpine at h
  dsimp only [List.foldl] at h
  cases h with | lam ht1 hb1 =>
  cases hb1 with | lam ht2 hb2 =>
  cases hb2 with | lam ht3 hb3 =>
  cases hb3 with | lam ht4 hb4 =>
  cases hb4 with | app heq1 htrue =>
  cases heq1 with | app heq2 hisOk =>
  cases heq2 with | app heq3 hbool =>
  cases hisOk with | app hisOk1 hcall =>
  cases hisOk1 with | app hisOkC hprod =>
  cases hprod with | app hprod1 hnat2 =>
  cases hprod1 with | app hprodC hnat1 =>
  cases hcall with | app hc1 hb0 =>
  cases hc1 with | app hc2 hb1' =>
  cases hc2 with | app hc3 hb2' =>
  cases hc3 with | app hcRun hb3' =>
  have hT1 := trExprS_const_nil_inv ht1
  have hT2 := trExprS_const_nil_inv ht2
  have hT3 := trExprS_const_nil_inv ht3
  have hT4 := trExprS_const_nil_inv ht4
  have hEqC := trExprS_const_one_inv heq3
  have hBoolC := trExprS_const_nil_inv hbool
  have hTrueC := trExprS_const_nil_inv htrue
  have hIsOkC := trExprS_const_nil_inv hisOkC
  have hProdC := trExprS_const_zeros_inv hprodC
  have hNat1 := trExprS_const_nil_inv hnat1
  have hNat2 := trExprS_const_nil_inv hnat2
  have hRunC := trExprS_const_nil_inv hcRun
  have hB0 := trExprS_bvar_inv hb0
  have hB1 := trExprS_bvar_inv hb1'
  have hB2 := trExprS_bvar_inv hb2'
  have hB3 := trExprS_bvar_inv hb3'
  simp only [VLCtx.lookupBVar, VLCtx.pushLam, VLCtx.empty, vLCtxLookupBVar,
    Option.map_some, Option.some.injEq, VExpr.liftN, Nat.zero_le, ↓reduceIte] at hB0 hB1 hB2 hB3
  subst hT1; subst hT2; subst hT3; subst hT4
  subst hEqC; subst hBoolC; subst hTrueC; subst hIsOkC; subst hProdC
  subst hNat1; subst hNat2; subst hRunC
  rw [← hB0, ← hB1, ← hB2, ← hB3]
  rfl

/-- Exact deterministic inversion of `TrExprS` on `lkCallSafeBody ns`. -/
theorem trExprS_callSafeBody_inv {env : VEnv} {lkenv : LkEnv} {ns : LkAccelNames}
    {val' : VExpr}
    (h : TrExprS env lkenv [] .empty (lkCallSafeBody ns) val') :
    val' = vCallSafeBody ns := by
  unfold lkCallSafeBody lkMkAppSpine at h
  dsimp only [List.foldl] at h
  cases h with | lam ht1 hb1 =>
  cases hb1 with | lam ht2 hb2 =>
  cases hb2 with | lam ht3 hb3 =>
  cases hb3 with | app hex1 hpred =>
  cases hex1 with | app hexC hnat =>
  cases hpred with | lam ht4 hwithin =>
  cases hwithin with | app hw1 hb0 =>
  cases hw1 with | app hw2 hb1' =>
  cases hw2 with | app hw3 hb2' =>
  cases hw3 with | app hwC hb3' =>
  have hT1 := trExprS_const_nil_inv ht1
  have hT2 := trExprS_const_nil_inv ht2
  have hT3 := trExprS_const_nil_inv ht3
  have hT4 := trExprS_const_nil_inv ht4
  have hExC := trExprS_const_one_inv hexC
  have hNatC := trExprS_const_nil_inv hnat
  have hWC := trExprS_const_nil_inv hwC
  have hB0 := trExprS_bvar_inv hb0
  have hB1 := trExprS_bvar_inv hb1'
  have hB2 := trExprS_bvar_inv hb2'
  have hB3 := trExprS_bvar_inv hb3'
  simp only [VLCtx.lookupBVar, VLCtx.pushLam, VLCtx.empty, vLCtxLookupBVar,
    Option.map_some, Option.some.injEq, VExpr.liftN, Nat.zero_le, ↓reduceIte] at hB0 hB1 hB2 hB3
  subst hT1; subst hT2; subst hT3; subst hT4; subst hExC; subst hNatC; subst hWC
  rw [← hB0, ← hB1, ← hB2, ← hB3]
  rfl

/-- Computational faithfulness of a declarative `VEnv` for the pinned LQB0 predicates
`CallSafeWithin` and `CallSafe`:
1. `env` contains canonical `Eq`, `Bool`, `Nat`, and `Exists`,
2. `CallSafeWithin` and `CallSafe` unfold to their pinned bodies `vCallSafeWithinBody` and
   `vCallSafeBody`,
3. Ground evaluation of `Res.isOk (runSafeLqb0 prog inBuf scrLen fuel)` is definitionally equal
   in `env` to the meta-level Boolean constructor `vBoolCtor (runSafeLqb0 ...).isOk`! -/
structure VEnvFaithfulLqb0 (InBound : Nat → Prop) (ns : LkAccelNames)
    (bud : VBudget) (env : VEnv) : Prop where
  natName_eq : ns.natName = lkStrName1 "Nat"
  has_eq : (env.constants vNameEq).isSome = true
  has_bool : VEnvHasBool bud env
  has_nat : VEnvHasNat bud env
  has_exists : VEnvHasExists bud env
  callSafeWithin_unfold :
    IsDefEqB InBound bud env 0 (fun _ => 0) []
      (.const (lkNameToVName ns.callSafeWithinName) [])
      (vCallSafeWithinBody ns) vCallSafeWithinType
  callSafe_unfold :
    IsDefEqB InBound bud env 0 (fun _ => 0) []
      (.const (lkNameToVName ns.callSafeName) [])
      (vCallSafeBody ns) vCallSafeType
  runSafeLqb0_isOk_defEq :
    ∀ (prog inBuf scrLen fuel : Nat),
      IsDefEqB InBound bud env 0 (fun _ => 0) []
        (vRunSafeLqb0IsOk ns prog inBuf scrLen fuel)
        (vBoolCtor (runSafeLqb0 prog inBuf scrLen fuel).isOk)
        (.const vNameBool [])

/-- Convenience builder deriving `VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top env` directly
from `TrEnv' lkenv env` and `LkEnvPinnedForLqb0 ns lkenv` (automatically discharging
`callSafeWithin_unfold` and `callSafe_unfold` via `TrEnv'.defns_tr` and `TrExprS` inversion!). -/
theorem vEnvFaithfulLqb0_of_trEnv_unbounded {ns : LkAccelNames} {lkenv : LkEnv} {env : VEnv}
    (htr : TrEnv' lkenv env) (hpin : LkEnvPinnedForLqb0 ns lkenv)
    (hnatName : ns.natName = lkStrName1 "Nat")
    (hEq : (env.constants vNameEq).isSome = true)
    (hBool : VEnvHasBool VBudget.top env)
    (hNat : VEnvHasNat VBudget.top env)
    (hEx : VEnvHasExists VBudget.top env)
    (hCswTy : env.constants (lkNameToVName ns.callSafeWithinName) = some ⟨0, vCallSafeWithinType⟩)
    (hCsTy : env.constants (lkNameToVName ns.callSafeName) = some ⟨0, vCallSafeType⟩)
    (hRun : ∀ (prog inBuf scrLen fuel : Nat),
      env.IsDefEq 0 []
        (vRunSafeLqb0IsOk ns prog inBuf scrLen fuel)
        (vBoolCtor (runSafeLqb0 prog inBuf scrLen fuel).isOk)
        (.const vNameBool [])) :
    VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top env := by
  have hCswUnf : env.IsDefEq 0 [] (.const (lkNameToVName ns.callSafeWithinName) [])
      (vCallSafeWithinBody ns) vCallSafeWithinType := by
    obtain ⟨dv, hfind, hsafe, hlps, hval⟩ := hpin.callSafeWithin_pinned
    obtain ⟨vc, val', hvc, htrVal, hdef⟩ := htr.defns_tr ns.callSafeWithinName dv hfind hsafe
    rw [hCswTy] at hvc; cases hvc
    rw [hlps, hval] at htrVal
    rw [trExprS_callSafeWithinBody_inv htrVal] at hdef
    exact hdef
  have hCsUnf : env.IsDefEq 0 [] (.const (lkNameToVName ns.callSafeName) [])
      (vCallSafeBody ns) vCallSafeType := by
    obtain ⟨dv, hfind, hsafe, hlps, hval⟩ := hpin.callSafe_pinned
    obtain ⟨vc, val', hvc, htrVal, hdef⟩ := htr.defns_tr ns.callSafeName dv hfind hsafe
    rw [hCsTy] at hvc; cases hvc
    rw [hlps, hval] at htrVal
    rw [trExprS_callSafeBody_inv htrVal] at hdef
    exact hdef
  exact
    { natName_eq := hnatName
    , has_eq := hEq
    , has_bool := hBool
    , has_nat := hNat
    , has_exists := hEx
    , callSafeWithin_unfold := isDefEq_to_isDefEqB_unbounded hCswUnf
    , callSafe_unfold := isDefEq_to_isDefEqB_unbounded hCsUnf
    , runSafeLqb0_isOk_defEq := fun p i s f => isDefEq_to_isDefEqB_unbounded (hRun p i s f) }

/-- Semantic evaluation of `CallSafeWithin prog inBuf scrLen fuel` equals `H.propFalse` whenever
`¬ CallSafeWithin prog inBuf scrLen fuel`! -/
theorem evalExpr_callSafeWithin_eq_propFalse_of_not {InBound : Nat → Prop}
    {H : SemHierarchy InBound} {ns : LkAccelNames} {bud : VBudget} {env : VEnv}
    {M : ConstInterp H}
    (hcl : env.Closed) (hM : EnvModel H bud env M) (hCanEq : HasCanonicalEq H M)
    (hfaith : VEnvFaithfulLqb0 InBound ns bud env)
    {prog inBuf scrLen fuel : Nat} (hnot : ¬ CallSafeWithin prog inBuf scrLen fuel) :
    evalExpr H M (fun _ => 0) [] (vCallSafeWithinApp ns prog inBuf scrLen fuel) = H.propFalse := by
  let v0 : Nat → Nat := fun _ => 0
  let NatS := M.val vNameNat []
  let BoolS := M.val vNameBool []
  have hNatS : H.IsSetoid NatS :=
    H.isSetoid_of_mem_USetoid (by
      simpa [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
        (hM.consts_ok vNameNat ⟨0, .sort (.succ .zero)⟩ []
          hfaith.has_nat.nat_const rfl hfaith.has_nat.ok_nat).2)
  have hBoolU : H.mem BoolS (H.car (H.USetoid 1 H.inBound_one)) := by
    simpa [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
      (hM.consts_ok vNameBool ⟨0, .sort (.succ .zero)⟩ []
        hfaith.has_bool.bool_const rfl hfaith.has_bool.ok_bool).2
  have hBoolS : H.IsSetoid BoolS := H.isSetoid_of_mem_USetoid hBoolU
  have hTrueMem : H.mem (M.val vNameBoolTrue []) (H.car BoolS) := by
    simpa [evalExpr] using
      (hM.consts_ok vNameBoolTrue ⟨0, .const vNameBool []⟩ []
        hfaith.has_bool.true_const rfl hfaith.has_bool.ok_true).2
  let pV := evalExpr H M v0 [] (trNatLit prog)
  let iV := evalExpr H M v0 [] (trNatLit inBuf)
  let sV := evalExpr H M v0 [] (trNatLit scrLen)
  let fV := evalExpr H M v0 [] (trNatLit fuel)
  have hpM : H.mem pV (H.car (M.val vNameNat [])) :=
    evalExpr_trNatLit_mem_nat hM hfaith.has_nat v0 [] prog
  have hiM : H.mem iV (H.car (M.val vNameNat [])) :=
    evalExpr_trNatLit_mem_nat hM hfaith.has_nat v0 [] inBuf
  have hsM : H.mem sV (H.car (M.val vNameNat [])) :=
    evalExpr_trNatLit_mem_nat hM hfaith.has_nat v0 [] scrLen
  have hfM : H.mem fV (H.car (M.val vNameNat [])) :=
    evalExpr_trNatLit_mem_nat hM hfaith.has_nat v0 [] fuel
  have hUnf := hfaith.callSafeWithin_unfold.sound hcl hM .nil
  let tele4 : List VExpr := [.const vNameNat [], .const vNameNat [], .const vNameNat [],
    .const vNameNat []]
  have hTy4 : evalExpr H M v0 [] vCallSafeWithinType =
      curriedPi H M v0 [] tele4 (fun _ => evalExpr H M v0 [] (.sort .zero)) := by
    rfl
  have hTR4 : TeleRel H M v0 [] [] tele4 [pV, iV, sV, fV] [pV, iV, sV, fV] := by
    refine .cons rfl hNatS (hNatS.sEq_refl hpM)
      (.cons rfl hNatS (hNatS.sEq_refl hiM)
        (.cons rfl hNatS (hNatS.sEq_refl hsM)
          (.cons rfl hNatS (hNatS.sEq_refl hfM) .nil)))
  have hS4 : H.IsSetoid (curriedPi H M v0 [] tele4 (fun _ => evalExpr H M v0 [] (.sort .zero))) :=
    hTy4 ▸ hUnf.2.1
  have hEq4 : H.sEq (curriedPi H M v0 [] tele4 (fun _ => evalExpr H M v0 [] (.sort .zero)))
      (evalExpr H M v0 [] (.const (lkNameToVName ns.callSafeWithinName) []))
      (evalExpr H M v0 [] (vCallSafeWithinBody ns)) :=
    hTy4 ▸ hUnf.2.2
  have hApp := (foldApps_sEq_curriedPi hS4 hEq4 hTR4).2
  simp only [evalExpr_sort_inBound H M v0 [] .zero H.inBound_zero, VLevel.eval, H.sEq_USetoid]
    at hApp
  have hNatEq : lkNameToVName ns.natName = vNameNat := by
    rw [hfaith.natName_eq]; rfl
  have hBodyEq : foldApps H (evalExpr H M v0 [] (vCallSafeWithinBody ns)) [pV, iV, sV, fV] =
      H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [1]) BoolS)
        (evalExpr H M v0 [] (vRunSafeLqb0IsOk ns prog inBuf scrLen fuel)))
        (M.val vNameBoolTrue []) := by
    unfold vCallSafeWithinBody vRunSafeLqb0IsOk
    simp only [hNatEq, evalExpr, List.map_nil, foldApps_cons, foldApps_nil,
      VExpr.apps, List.foldl_cons, List.foldl_nil, List.map_cons, VLevel.eval,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [H.rawApp_rawLam hpM, H.rawApp_rawLam hiM, H.rawApp_rawLam hsM, H.rawApp_rawLam hfM]
  have hAppEq : evalExpr H M v0 [] (vCallSafeWithinApp ns prog inBuf scrLen fuel) =
      H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [1]) BoolS)
        (evalExpr H M v0 [] (vRunSafeLqb0IsOk ns prog inBuf scrLen fuel)))
        (M.val vNameBoolTrue []) := by
    have hL : evalExpr H M v0 [] (vCallSafeWithinApp ns prog inBuf scrLen fuel) =
        foldApps H (evalExpr H M v0 [] (.const (lkNameToVName ns.callSafeWithinName) []))
          [pV, iV, sV, fV] := by
      rw [vCallSafeWithinApp, evalExpr_apps_eq_foldApps]
      rfl
    rw [hL, hApp.2, hBodyEq]
  have hIsOkFalse : (runSafeLqb0 prog inBuf scrLen fuel).isOk = false := by
    cases h : (runSafeLqb0 prog inBuf scrLen fuel).isOk with
    | false => rfl
    | true => exact False.elim (hnot h)
  have hRunSd := (hfaith.runSafeLqb0_isOk_defEq prog inBuf scrLen fuel).sound hcl hM .nil
  rw [hIsOkFalse] at hRunSd
  simp only [vBoolCtor, Bool.false_eq_true, ↓reduceIte, evalExpr, List.map_nil] at hRunSd
  have hIsOkMem : H.mem (evalExpr H M v0 [] (vRunSafeLqb0IsOk ns prog inBuf scrLen fuel))
      (H.car BoolS) := hBoolS.sEq_mem_left hRunSd.2.2
  have hNotEqTrue :
      ¬ H.sEq BoolS (evalExpr H M v0 [] (vRunSafeLqb0IsOk ns prog inBuf scrLen fuel))
          (M.val vNameBoolTrue []) := by
    intro hET
    exact (evalExpr_bool_false_ne_true hM hfaith.has_bool v0 []).1
      (hBoolS.sEq_trans (hBoolS.sEq_symm hRunSd.2.2) hET)
  rw [hAppEq, hCanEq 1 H.inBound_one BoolS _ (M.val vNameBoolTrue []) hBoolU hIsOkMem hTrueMem]
  exact dite_eq_right hNotEqTrue

/-- Semantic uninhabitedness of `CallSafe prog inBuf scrLen` whenever
`¬ CallSafe prog inBuf scrLen`! -/
theorem evalExpr_callSafe_uninhabited_of_not {InBound : Nat → Prop}
    {H : SemHierarchy InBound} {ns : LkAccelNames} {bud : VBudget} {env : VEnv}
    {M : ConstInterp H}
    (hcl : env.Closed) (hM : EnvModel H bud env M) (hCanEq : HasCanonicalEq H M)
    (hfaith : VEnvFaithfulLqb0 InBound ns bud env)
    {prog inBuf scrLen : Nat} (hnot : ¬ CallSafe prog inBuf scrLen) :
    ¬ ∃ w, H.mem w (H.car (evalExpr H M (fun _ => 0) [] (vCallSafeApp ns prog inBuf scrLen))) := by
  let v0 : Nat → Nat := fun _ => 0
  let NatS := M.val vNameNat []
  have hNatS : H.IsSetoid NatS :=
    H.isSetoid_of_mem_USetoid (by
      simpa [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
        (hM.consts_ok vNameNat ⟨0, .sort (.succ .zero)⟩ []
          hfaith.has_nat.nat_const rfl hfaith.has_nat.ok_nat).2)
  let pV := evalExpr H M v0 [] (trNatLit prog)
  let iV := evalExpr H M v0 [] (trNatLit inBuf)
  let sV := evalExpr H M v0 [] (trNatLit scrLen)
  have hpM : H.mem pV (H.car (M.val vNameNat [])) :=
    evalExpr_trNatLit_mem_nat hM hfaith.has_nat v0 [] prog
  have hiM : H.mem iV (H.car (M.val vNameNat [])) :=
    evalExpr_trNatLit_mem_nat hM hfaith.has_nat v0 [] inBuf
  have hsM : H.mem sV (H.car (M.val vNameNat [])) :=
    evalExpr_trNatLit_mem_nat hM hfaith.has_nat v0 [] scrLen
  have hUnf := hfaith.callSafe_unfold.sound hcl hM .nil
  let tele3 : List VExpr := [.const vNameNat [], .const vNameNat [], .const vNameNat []]
  have hTy3 : evalExpr H M v0 [] vCallSafeType =
      curriedPi H M v0 [] tele3 (fun _ => evalExpr H M v0 [] (.sort .zero)) := by
    rfl
  have hTR3 : TeleRel H M v0 [] [] tele3 [pV, iV, sV] [pV, iV, sV] :=
    .cons rfl hNatS (hNatS.sEq_refl hpM)
      (.cons rfl hNatS (hNatS.sEq_refl hiM)
        (.cons rfl hNatS (hNatS.sEq_refl hsM) .nil))
  have hS3 : H.IsSetoid (curriedPi H M v0 [] tele3 (fun _ => evalExpr H M v0 [] (.sort .zero))) :=
    hTy3 ▸ hUnf.2.1
  have hEq3 : H.sEq (curriedPi H M v0 [] tele3 (fun _ => evalExpr H M v0 [] (.sort .zero)))
      (evalExpr H M v0 [] (.const (lkNameToVName ns.callSafeName) []))
      (evalExpr H M v0 [] (vCallSafeBody ns)) :=
    hTy3 ▸ hUnf.2.2
  have hApp := (foldApps_sEq_curriedPi hS3 hEq3 hTR3).2
  simp only [evalExpr_sort_inBound H M v0 [] .zero H.inBound_zero, VLevel.eval, H.sEq_USetoid]
    at hApp
  have hNatEq : lkNameToVName ns.natName = vNameNat := by
    rw [hfaith.natName_eq]; rfl
  let csw := M.val (lkNameToVName ns.callSafeWithinName) []
  let g : H.Val := foldApps H csw [pV, iV, sV]
  let Psem : H.Val := H.rawLam (H.car NatS) fun f => H.rawApp g f
  have hBodyEq : foldApps H (evalExpr H M v0 [] (vCallSafeBody ns)) [pV, iV, sV] =
      H.rawApp (H.rawApp (M.val vNameExists [1]) NatS) Psem := by
    unfold vCallSafeBody
    simp only [hNatEq, evalExpr, List.map_nil, foldApps_cons, foldApps_nil,
      VExpr.apps, List.foldl_cons, List.foldl_nil, List.map_cons, VLevel.eval,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [H.rawApp_rawLam hpM, H.rawApp_rawLam hiM, H.rawApp_rawLam hsM]
    rfl
  have hAppEq : evalExpr H M v0 [] (vCallSafeApp ns prog inBuf scrLen) =
      H.rawApp (H.rawApp (M.val vNameExists [1]) NatS) Psem := by
    have hL : evalExpr H M v0 [] (vCallSafeApp ns prog inBuf scrLen) =
        foldApps H (evalExpr H M v0 [] (.const (lkNameToVName ns.callSafeName) []))
          [pV, iV, sV] := by
      rw [vCallSafeApp, evalExpr_apps_eq_foldApps]
      rfl
    rw [hL, hApp.2, hBodyEq]
  have hgMem : H.mem g (H.car (H.sPi NatS fun _ => H.USetoid 0 H.inBound_zero)) := by
    have hCswSd := hfaith.callSafeWithin_unfold.sound hcl hM .nil
    have hTyCsw : evalExpr H M v0 [] vCallSafeWithinType =
        curriedPi H M v0 [] tele3 (fun _ =>
          evalExpr H M v0 [] (.forallE (.const vNameNat []) (.sort .zero))) := by
      rfl
    have hSCsw : H.IsSetoid (curriedPi H M v0 [] tele3 (fun _ =>
        evalExpr H M v0 [] (.forallE (.const vNameNat []) (.sort .zero)))) :=
      hTyCsw ▸ hCswSd.2.1
    have hMCsw : H.mem csw (H.car (curriedPi H M v0 [] tele3 (fun _ =>
        evalExpr H M v0 [] (.forallE (.const vNameNat []) (.sort .zero))))) :=
      hTyCsw ▸ hCswSd.2.1.sEq_mem_left hCswSd.2.2
    have hres := foldApps_sEq_curriedPi hSCsw (hSCsw.sEq_refl hMCsw) hTR3
    simpa [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero, g] using
      hres.1.sEq_mem_left hres.2
  have hRP : H.IsRespFam NatS (fun _ => H.USetoid 0 H.inBound_zero) :=
    ⟨hNatS, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
  have hPeqG : Psem = g := H.rawLam_rawApp ((H.mem_car_sPi hRP).mp hgMem).1
  have hPMem : H.mem Psem (H.car (H.sPi NatS fun _ => H.USetoid 0 H.inBound_zero)) :=
    hPeqG.symm ▸ hgMem
  have hAllFalse : ∀ fuel : Nat,
      H.rawApp Psem (evalExpr H M v0 [] (trNatLit fuel)) = H.propFalse := by
    intro fuel
    have hNotW : ¬ CallSafeWithin prog inBuf scrLen fuel :=
      fun hw => hnot (callSafeWithin_to_callSafe hw)
    have hF := evalExpr_callSafeWithin_eq_propFalse_of_not hcl hM hCanEq hfaith hNotW
    have hAppF : H.rawApp Psem (evalExpr H M v0 [] (trNatLit fuel)) =
        evalExpr H M v0 [] (vCallSafeWithinApp ns prog inBuf scrLen fuel) := by
      rw [hPeqG, vCallSafeWithinApp, evalExpr_apps_eq_foldApps]
      rfl
    rw [hAppF, hF]
  rw [hAppEq]
  exact venv_exists_nat_uninhabited_of_all_propFalse hM hfaith.has_nat hfaith.has_exists
    hPMem hAllFalse

/-! ## 2. Discharging `LkVEnvCallSafeAdequate` (Bounded `Sort 0..8` & Unbounded) -/

/-- Bounded-universe (`Sort 0 .. Sort 8`) counterpart of `EngineProofs.LkVEnvCallSafeAdequate`:
every closed `HasTypeB (fun k => k ≤ 8)` proof of `CallSafeWithin` / `CallSafe` implies the
corresponding meta-level `Accel` safety predicate! -/
structure LkVEnvCallSafeAdequateB8 (ns : LkAccelNames) (lkenv : LkEnv)
    (bud : VBudget) (env : SpecVEnv) : Prop where
  within_adequate :
    ∀ (prog inBuf scrLen fuel : Nat) (h' ty' : VExpr),
      TrExprS env lkenv [] .empty (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) ty' →
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] h' ty' →
      CallSafeWithin prog inBuf scrLen fuel
  safe_adequate :
    ∀ (prog inBuf scrLen : Nat) (h' ty' : VExpr),
      TrExprS env lkenv [] .empty (lkMkCallSafeType ns prog inBuf scrLen) ty' →
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] h' ty' →
      CallSafe prog inBuf scrLen

/-- Bounded-universe (`Sort 0 .. Sort 8`) empty-`lctx` `<= std3` kernel proof gate backed directly
by `TrExprS` + `HasTypeB (fun k => k ≤ 8)`. -/
@[expose] def lkTrSpecGateB8 (bud : VBudget) (env : SpecVEnv) (lkenv : LkEnv)
    (h ty : LkExpr) : Prop :=
  ∃ h' ty',
    TrExprS env lkenv [] .empty h h' ∧
    TrExprS env lkenv [] .empty ty ty' ∧
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] h' ty' ∧
    LkExprClosedStd3 lkenv h

/-- Every `lkTrSpecGateB8` witness immediately implies `EngineProofs.lkTrSpecGate`. -/
theorem lkTrSpecGateB8_to_lkTrSpecGate {bud : VBudget} {env : SpecVEnv} {lkenv : LkEnv}
    {h ty : LkExpr} (hg : lkTrSpecGateB8 bud env lkenv h ty) :
    lkTrSpecGate env lkenv h ty := by
  obtain ⟨h', ty', h1, h2, htyB, hstd3⟩ := hg
  exact ⟨h', ty', h1, h2, htyB.toIsDefEq, hstd3⟩

/-- Hypothesis stating that closed `env.HasType 0 []` proofs of `CallSafeWithin` / `CallSafe`
stay within the `Sort 0 .. Sort 8` universe budget `bud`. -/
structure EnvCallSafeDerivBounded8 (ns : LkAccelNames) (bud : VBudget) (env : SpecVEnv) : Prop where
  within_bounded :
    ∀ (prog inBuf scrLen fuel : Nat) (h' : VExpr),
      env.HasType 0 [] h' (vCallSafeWithinApp ns prog inBuf scrLen fuel) →
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] h'
        (vCallSafeWithinApp ns prog inBuf scrLen fuel)
  safe_bounded :
    ∀ (prog inBuf scrLen : Nat) (h' : VExpr),
      env.HasType 0 [] h' (vCallSafeApp ns prog inBuf scrLen) →
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] h'
        (vCallSafeApp ns prog inBuf scrLen)

/-- Generic semantic adequacy theorem over ANY `SemHierarchy InBound` and ANY `WFStd3B`
environment with `VEnvFaithfulLqb0`. -/
theorem lkVEnvCallSafeAdequate_of_semHierarchy {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {ns : LkAccelNames} {lkenv : LkEnv} {bud : VBudget} {env : SpecVEnv}
    (hwf : WFStd3B InBound bud env)
    (hfaith : VEnvFaithfulLqb0 InBound ns bud env) :
    (∀ (prog inBuf scrLen fuel : Nat) (h' ty' : VExpr),
      TrExprS env lkenv [] .empty (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) ty' →
      HasTypeB InBound bud env 0 (fun _ => 0) [] h' ty' →
      CallSafeWithin prog inBuf scrLen fuel) ∧
    (∀ (prog inBuf scrLen : Nat) (h' ty' : VExpr),
      TrExprS env lkenv [] .empty (lkMkCallSafeType ns prog inBuf scrLen) ty' →
      HasTypeB InBound bud env 0 (fun _ => 0) [] h' ty' →
      CallSafe prog inBuf scrLen) := by
  obtain ⟨hcl, _, M, hM, _, hhooks⟩ := wfStd3B_model_exists H hwf
  have hCanEq : HasCanonicalEq H M := (hhooks.1 hfaith.has_eq).1
  refine ⟨?_, ?_⟩
  · intro prog inBuf scrLen fuel h' ty' htr hty
    rw [trExprS_callSafeWithinType_inv htr] at hty
    by_cases hOk : CallSafeWithin prog inBuf scrLen fuel
    · exact hOk
    · have hsd := hty.sound hcl hM .nil
      rw [evalExpr_callSafeWithin_eq_propFalse_of_not hcl hM hCanEq hfaith hOk] at hsd
      have hmem := H.isSetoid_propFalse.sEq_mem_left hsd.2.2
      rw [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hmem
      exact False.elim (H.not_mem_empty _ hmem)
  · intro prog inBuf scrLen h' ty' htr hty
    rw [trExprS_callSafeType_inv htr] at hty
    by_cases hSafe : CallSafe prog inBuf scrLen
    · exact hSafe
    · have hsd := hty.sound hcl hM .nil
      have hmem := hsd.2.1.sEq_mem_left hsd.2.2
      exact False.elim
        (evalExpr_callSafe_uninhabited_of_not hcl hM hCanEq hfaith hSafe ⟨_, hmem⟩)

/-- **Unconditional `<= std3` Bounded-Universe (`Sort 0 .. Sort 8`) Adequacy
(`lkVEnvCallSafeAdequateB8_of_consistency`, `0` extra hypotheses)**! -/
theorem lkVEnvCallSafeAdequateB8_of_consistency {ns : LkAccelNames} {lkenv : LkEnv}
    {bud : VBudget} {env : SpecVEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hfaith : VEnvFaithfulLqb0 (fun k => k ≤ 8) ns bud env) :
    LkVEnvCallSafeAdequateB8 ns lkenv bud env := by
  obtain ⟨hw, hs⟩ := lkVEnvCallSafeAdequate_of_semHierarchy boundedHierarchy8 hwf hfaith
  exact ⟨hw, hs⟩

/-- **Bounded-Universe Discharge of `TypeChecker.EngineProofs.LkVEnvCallSafeAdequate`
(`lkVEnvCallSafeAdequate_bounded`, `0` extra axioms, `<= std3`)**:
discharges `TypeChecker.EngineProofs.LkVEnvCallSafeAdequate` directly from `boundedHierarchy8`
for any bounded `WFStd3B (fun k => k ≤ 8)` environment with faithful `runSafeLqb0` reduction! -/
theorem lkVEnvCallSafeAdequate_bounded {ns : LkAccelNames} {lkenv : LkEnv}
    {bud : VBudget} {env : SpecVEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hfaith : VEnvFaithfulLqb0 (fun k => k ≤ 8) ns bud env)
    (hbound : EnvCallSafeDerivBounded8 ns bud env) :
    LkVEnvCallSafeAdequate ns lkenv env := by
  have hadeq := lkVEnvCallSafeAdequateB8_of_consistency (lkenv := lkenv) hwf hfaith
  refine ⟨?_, ?_⟩
  · intro prog inBuf scrLen fuel h' ty' _ htr hty
    have htyEq := trExprS_callSafeWithinType_inv htr
    rw [htyEq] at hty
    exact hadeq.within_adequate prog inBuf scrLen fuel h' ty' htr
      (htyEq ▸ hbound.within_bounded prog inBuf scrLen fuel h' hty)
  · intro prog inBuf scrLen h' ty' _ htr hty
    have htyEq := trExprS_callSafeType_inv htr
    rw [htyEq] at hty
    exact hadeq.safe_adequate prog inBuf scrLen h' ty' htr
      (htyEq ▸ hbound.safe_bounded prog inBuf scrLen h' hty)

/-- **Unbounded-Universe (`∀ u`) Discharge of `TypeChecker.EngineProofs.LkVEnvCallSafeAdequate`
(`lkVEnvCallSafeAdequate_unbounded`, `<= std3`, parametric over `H : OmegaInaccessible`)**:
discharges `TypeChecker.EngineProofs.LkVEnvCallSafeAdequate` for arbitrary unbounded
`WFStd3StdHooks` environments with faithful `runSafeLqb0` reduction! -/
theorem lkVEnvCallSafeAdequate_unbounded (H : OmegaInaccessible)
    {ns : LkAccelNames} {lkenv : LkEnv} {env : SpecVEnv}
    (hwf : WFStd3StdHooks env)
    (hfaith : VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top env) :
    LkVEnvCallSafeAdequate ns lkenv env := by
  obtain ⟨hw, hs⟩ :=
    lkVEnvCallSafeAdequate_of_semHierarchy (lkenv := lkenv) H
      (wfStd3StdHooks_to_wfStd3B_top hwf).2 hfaith
  refine ⟨?_, ?_⟩
  · intro prog inBuf scrLen fuel h' ty' _ htr hty
    exact hw prog inBuf scrLen fuel h' ty' htr (isDefEq_to_isDefEqB_unbounded hty)
  · intro prog inBuf scrLen h' ty' _ htr hty
    exact hs prog inBuf scrLen h' ty' htr (isDefEq_to_isDefEqB_unbounded hty)

/-- Unconditional `<= std3` discharge of `TypeChecker.Spec.LkKernelStd3Sound` for the bounded
`Sort 0 .. Sort 8` proof gate `lkTrSpecGateB8` (`0` extra hypotheses)! -/
theorem lkKernelStd3Sound_bounded_of_consistency {ns : LkAccelNames} {lkenv : LkEnv}
    {bud : VBudget} {env : SpecVEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hfaith : VEnvFaithfulLqb0 (fun k => k ≤ 8) ns bud env) :
    LkKernelStd3Sound ns lkenv (lkTrSpecGateB8 bud env lkenv) := by
  have hadeq := lkVEnvCallSafeAdequateB8_of_consistency (lkenv := lkenv) hwf hfaith
  exact
    { gate_closedStd3 := fun _ _ ⟨_, _, _, _, _, hstd3⟩ => hstd3
    , sound_within := fun p i s f _ ⟨h', ty', _, htyTr, htyB, _⟩ =>
        hadeq.within_adequate p i s f h' ty' htyTr htyB
    , sound_safe := fun p i s _ ⟨h', ty', _, htyTr, htyB, _⟩ =>
        hadeq.safe_adequate p i s h' ty' htyTr htyB }

/-- Bounded-universe `<= std3` discharge of `TypeChecker.Spec.LkKernelStd3Sound` for unmodified
`EngineProofs.lkTrSpecGate` (`0` `hadeq`, `0` `OmegaInaccessible`, no vacuous `TrEnvStd3`)! -/
theorem lkKernelStd3Sound_bounded_of_trExpr {ns : LkAccelNames} {lkenv : LkEnv}
    {bud : VBudget} {env : SpecVEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hfaith : VEnvFaithfulLqb0 (fun k => k ≤ 8) ns bud env)
    (hbound : EnvCallSafeDerivBounded8 ns bud env) :
    LkKernelStd3Sound ns lkenv (lkTrSpecGate env lkenv) := by
  have hadeq := lkVEnvCallSafeAdequateB8_of_consistency (lkenv := lkenv) hwf hfaith
  exact
    { gate_closedStd3 := fun _ _ ⟨_, _, _, _, _, hstd3⟩ => hstd3
    , sound_within := fun p i s f _ ⟨h', ty', _, htyTr, hty, _⟩ => by
        have htyEq := trExprS_callSafeWithinType_inv htyTr
        rw [htyEq] at hty
        exact hadeq.within_adequate p i s f h' ty' htyTr
          (htyEq ▸ hbound.within_bounded p i s f h' hty)
    , sound_safe := fun p i s _ ⟨h', ty', _, htyTr, hty, _⟩ => by
        have htyEq := trExprS_callSafeType_inv htyTr
        rw [htyEq] at hty
        exact hadeq.safe_adequate p i s h' ty' htyTr
          (htyEq ▸ hbound.safe_bounded p i s h' hty) }

/-- Unbounded `<= std3` discharge of `TypeChecker.Spec.LkKernelStd3Sound` for unmodified
`EngineProofs.lkTrSpecGate` (`0` `hadeq`, parametric over `H : OmegaInaccessible`, no vacuous
`TrEnvStd3` hypothesis)! -/
theorem lkKernelStd3Sound_unbounded_of_inaccessible (H : OmegaInaccessible)
    {ns : LkAccelNames} {lkenv : LkEnv} {env : SpecVEnv}
    (hwf : WFStd3StdHooks env)
    (hfaith : VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top env) :
    LkKernelStd3Sound ns lkenv (lkTrSpecGate env lkenv) := by
  have hadeq := lkVEnvCallSafeAdequate_unbounded (lkenv := lkenv) H hwf hfaith
  exact
    { gate_closedStd3 := fun _ _ ⟨_, _, _, _, _, hstd3⟩ => hstd3
    , sound_within := fun p i s f _ ⟨h', ty', _, htyTr, hty, _⟩ =>
        hadeq.within_adequate p i s f h' ty' hwf.toWFStd3 htyTr hty
    , sound_safe := fun p i s _ ⟨h', ty', _, htyTr, hty, _⟩ =>
        hadeq.safe_adequate p i s h' ty' hwf.toWFStd3 htyTr hty }

/-! ## 3. Eliminated-`hadeq` End-to-End Mode-V Top-Spec Theorems -/

/-- **Eliminated-`hadeq` Unconditional `<= std3` Bounded-Universe (`Sort 0 .. Sort 8`) End-to-End
Mode-V Top-Spec Theorem (`lkTcEngine_modeV_topSpec_bounded_of_consistency`)**:
ZERO external `hadeq` hypothesis, ZERO `OmegaInaccessible` hypothesis, `0` extra axioms beyond
`std3`! Universally valid across ALL `(lkenv, lctx)` (including contradictory `lctx`) and ALL
fuel-free `SoundInterp`s (including `JitWpX64` and `JitWpA64`)! -/
theorem lkTcEngine_modeV_topSpec_bounded_of_consistency (ns : LkAccelNames) (I : SoundInterp)
    (budOf : LkEnv → VBudget) (envOf : LkEnv → SpecVEnv)
    (hwf : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
      WFStd3B (fun k => k ≤ 8) (budOf lkenv) (envOf lkenv))
    (hfaith : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
      VEnvFaithfulLqb0 (fun k => k ≤ 8) ns (budOf lkenv) (envOf lkenv)) :
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel ns
        (fun lkenv => lkTrSpecGateB8 (budOf lkenv) (envOf lkenv) lkenv) I) :=
  lkVerifiedAccelKernel_satisfies_topSpec ns
    (fun lkenv => lkTrSpecGateB8 (budOf lkenv) (envOf lkenv) lkenv)
    (fun lkenv hpin =>
      lkKernelStd3Sound_bounded_of_consistency (hwf lkenv hpin) (hfaith lkenv hpin)) I

/-- **Eliminated-`hadeq` Bounded-Universe End-to-End Mode-V Top-Spec Theorem for Unmodified
`EngineProofs.lkTrSpecGate` (`lkTcEngine_modeV_topSpec_bounded_of_trExpr`, `<= std3`)**:
non-vacuously parameterized ONLY over `(hwf, hfaith, hbound)` (no universal `TrEnvStd3`
hypothesis over arbitrary non-`std3` `lkenv`s)! -/
theorem lkTcEngine_modeV_topSpec_bounded_of_trExpr (ns : LkAccelNames) (I : SoundInterp)
    (budOf : LkEnv → VBudget) (envOf : LkEnv → SpecVEnv)
    (hwf : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
      WFStd3B (fun k => k ≤ 8) (budOf lkenv) (envOf lkenv))
    (hfaith : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
      VEnvFaithfulLqb0 (fun k => k ≤ 8) ns (budOf lkenv) (envOf lkenv))
    (hbound : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
      EnvCallSafeDerivBounded8 ns (budOf lkenv) (envOf lkenv)) :
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel ns (fun lkenv => lkTrSpecGate (envOf lkenv) lkenv) I) :=
  lkVerifiedAccelKernel_satisfies_topSpec ns
    (fun lkenv => lkTrSpecGate (envOf lkenv) lkenv)
    (fun lkenv hpin =>
      lkKernelStd3Sound_bounded_of_trExpr (hwf lkenv hpin) (hfaith lkenv hpin) (hbound lkenv hpin))
    I

/-- **Eliminated-`hadeq` Unbounded-Universe (`∀ u`) End-to-End Mode-V Top-Spec Theorem
(`lkTcEngine_modeV_topSpec_unbounded_of_inaccessible`, `<= std3`)**:
ZERO external `hadeq` hypothesis, ZERO universal `TrEnvStd3` hypothesis over non-`std3` `lkenv`s,
parametric ONLY over `H : OmegaInaccessible` + `(hwf, hfaith)`! -/
theorem lkTcEngine_modeV_topSpec_unbounded_of_inaccessible (H : OmegaInaccessible)
    (ns : LkAccelNames) (I : SoundInterp) (envOf : LkEnv → SpecVEnv)
    (hwf : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv → WFStd3StdHooks (envOf lkenv))
    (hfaith : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
      VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top (envOf lkenv)) :
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel ns (fun lkenv => lkTrSpecGate (envOf lkenv) lkenv) I) :=
  lkVerifiedAccelKernel_satisfies_topSpec ns
    (fun lkenv => lkTrSpecGate (envOf lkenv) lkenv)
    (fun lkenv hpin =>
      lkKernelStd3Sound_unbounded_of_inaccessible H (hwf lkenv hpin) (hfaith lkenv hpin)) I

/-! ## 4. Concrete Prelude Witnesses (`Cert.envPrelude` & `envPreludeFullStd3`) -/

private theorem ind_decl_roots_eq {decl : VInductDecl} {root : String}
    (h : ∀ it ∈ decl.types, vNameRoot it.name = some root.toUTF8.toList ∧
      ∀ c ∈ it.ctors, vNameRoot c.name = some root.toUTF8.toList) :
    ∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some root.toUTF8.toList := by
  intro nm hnm
  simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map, List.mem_flatMap] at hnm
  rcases hnm with (⟨it, hit, rfl⟩ | ⟨it, hit, c, hc, rfl⟩) | ⟨it, hit, rfl⟩
  · exact (h it hit).1
  · exact (h it hit).2 c hc
  · have h1 := (h it hit).1
    cases hnm' : it.name with
    | anonymous => rw [hnm'] at h1; cases h1
    | str _ _ => simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1
    | num _ _ => simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1

private theorem eqDecl_roots :
    ∀ nm ∈ vEqDecl.allDeclaredNames, vNameRoot nm = some "Eq".toUTF8.toList :=
  ind_decl_roots_eq fun it hit => by
    simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩

private theorem natDecl_roots :
    ∀ nm ∈ vNatDecl.allDeclaredNames, vNameRoot nm = some "Nat".toUTF8.toList :=
  ind_decl_roots_eq fun it hit => by
    simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> rfl⟩

private theorem boolDecl_roots :
    ∀ nm ∈ vBoolDecl.allDeclaredNames, vNameRoot nm = some "Bool".toUTF8.toList :=
  ind_decl_roots_eq fun it hit => by
    simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> rfl⟩

private theorem prodDecl_roots :
    ∀ nm ∈ vProdDecl.allDeclaredNames, vNameRoot nm = some "Prod".toUTF8.toList :=
  ind_decl_roots_eq fun it hit => by
    simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩

private theorem punitDecl_roots :
    ∀ nm ∈ vPUnitDecl.allDeclaredNames, vNameRoot nm = some "PUnit".toUTF8.toList :=
  ind_decl_roots_eq fun it hit => by
    simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩

private theorem falseDecl_roots :
    ∀ nm ∈ vFalseDecl.allDeclaredNames, vNameRoot nm = some "False".toUTF8.toList :=
  ind_decl_roots_eq fun it hit => by
    simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun _ hx => nomatch hx⟩

private theorem trueDecl_roots :
    ∀ nm ∈ vTrueDecl.allDeclaredNames, vNameRoot nm = some "True".toUTF8.toList :=
  ind_decl_roots_eq fun it hit => by
    simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩

private theorem iffDecl_roots :
    ∀ nm ∈ canonIffDecl.allDeclaredNames, vNameRoot nm = some "Iff".toUTF8.toList :=
  ind_decl_roots_eq fun it hit => by
    simp only [canonIffDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩

private theorem nonemptyDecl_roots :
    ∀ nm ∈ canonNonemptyDecl.allDeclaredNames, vNameRoot nm = some "Nonempty".toUTF8.toList :=
  ind_decl_roots_eq fun it hit => by
    simp only [canonNonemptyDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩

private theorem addInduct_none_of_root {env : VEnv} {decl : VInductDecl} {k : VName}
    {rk rd : String} (h0 : env.constants k = none) (hk : vNameRoot k = some rk.toUTF8.toList)
    (hd : ∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some rd.toUTF8.toList) (hne : rk ≠ rd) :
    (decl.addInduct env).constants k = none := by
  rw [addInduct_lookup_old (fun hm => by
    have h := hd k hm; rw [hk] at h; injection h with heq
    exact hne (String.toUTF8_toList_inj heq))]
  exact h0

private theorem addInductBudget_okConst_other {InBound : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {okInd : List Nat → Prop} {c : VName} {us : List Nat} {r1 r2 : String}
    (hc : vNameRoot c = some r1.toUTF8.toList)
    (hd : ∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some r2.toUTF8.toList)
    (hne : r1 ≠ r2) (hok : bud.okConst c us) :
    (addInductBudget (InBound := InBound) bud decl okInd).okConst c us := by
  have hnotmem : c ∉ decl.allDeclaredNames := fun hmem => by
    have h0 := hd c hmem; rw [hc] at h0; injection h0 with heq
    exact hne (String.toUTF8_toList_inj heq)
  have h1 : decl.indNames.contains c = false := by
    cases h : decl.indNames.contains c with
    | false => rfl
    | true => exact False.elim (hnotmem (List.mem_append_left _ (List.mem_append_left _
        (List.elem_iff.mp h))))
  have h2 : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
    cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
    | false => rfl
    | true => exact False.elim (hnotmem (List.mem_append_left _ (List.mem_append_right _
        (List.elem_iff.mp h))))
  have h3 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
    cases h : (decl.types.map fun it => it.name.mkRec).contains c with
    | false => rfl
    | true => exact False.elim (hnotmem (List.mem_append_right _ (List.elem_iff.mp h)))
  dsimp only [addInductBudget]
  rw [h1, h2, h3]
  exact hok

private theorem addInductBudget_okDefEq_other {InBound : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {okInd : List Nat → Prop} {df : VDefEq} {us : List Nat}
    (hnotAll : df ∉ decl.allDefEqs) (hok : bud.okDefEq df us) :
    (addInductBudget (InBound := InBound) bud decl okInd).okDefEq df us := by
  simp only [VInductDecl.allDefEqs, List.mem_append, not_or] at hnotAll
  dsimp only [addInductBudget]
  rw [ite_eq_right (by rintro (h | h); exact hnotAll.1.1.1.1 h; exact hnotAll.1.1.1.2 h),
    ite_eq_right (by
      rintro (h | h | h)
      · exact hnotAll.1.1.2 h
      · exact hnotAll.1.2 h
      · exact hnotAll.2 h)]
  exact hok

private def dfMotiveHead (d : VDefEq) : Nat × Option VName :=
  match d.lhs with
  | .lam (.forallE (.const nm _) _) _ => (d.uvars, some nm)
  | _ => (d.uvars, none)

private theorem vBoolIota_motiveHead {df : VDefEq}
    (hdf : df = vBoolIotaFalse ∨ df = vBoolIotaTrue) :
    dfMotiveHead df = (1, some vNameBool) := by
  rcases hdf with rfl | rfl <;> rfl

private theorem vBoolIota_not_mem_vProd {df : VDefEq}
    (hdf : df = vBoolIotaFalse ∨ df = vBoolIotaTrue) : df ∉ vProdDecl.allDefEqs := by
  intro hm
  have hMap : vProdDecl.allDefEqs.map VDefEq.uvars = [3, 2, 2, 2] := rfl
  have h1 : df.uvars ∈ [3, 2, 2, 2] := hMap ▸ List.mem_map.mpr ⟨df, hm, rfl⟩
  have huv : df.uvars = 1 := by rcases hdf with rfl | rfl <;> rfl
  rw [huv] at h1; simp at h1

private theorem vBoolIota_not_mem_vPUnit {df : VDefEq}
    (hdf : df = vBoolIotaFalse ∨ df = vBoolIotaTrue) : df ∉ vPUnitDecl.allDefEqs := by
  intro hm
  have hMap : vPUnitDecl.allDefEqs.map (fun d => (d.uvars, (dfMotiveHead d).2.isSome)) =
      [(2, true), (1, false), (1, false)] := rfl
  have h1 : (df.uvars, (dfMotiveHead df).2.isSome) ∈ [(2, true), (1, false), (1, false)] :=
    hMap ▸ List.mem_map.mpr ⟨df, hm, rfl⟩
  have hm0 := vBoolIota_motiveHead hdf
  have huv : df.uvars = 1 := by rcases hdf with rfl | rfl <;> rfl
  have hsm : (dfMotiveHead df).2.isSome = true := by rw [hm0]; rfl
  rw [huv, hsm] at h1; simp at h1

private theorem vBoolIota_not_mem_vFalse {df : VDefEq} : df ∉ vFalseDecl.allDefEqs := by
  have h0 : vFalseDecl.allDefEqs = [] := rfl
  rw [h0]; exact List.not_mem_nil

private theorem vBoolIota_not_mem_vTrue {df : VDefEq}
    (hdf : df = vBoolIotaFalse ∨ df = vBoolIotaTrue) : df ∉ vTrueDecl.allDefEqs := by
  intro hm
  have hMap : vTrueDecl.allDefEqs.map dfMotiveHead =
      [(1, some vNameTrue), (1, some vNameTrue), (0, none), (0, none)] := rfl
  have h1 : dfMotiveHead df ∈ [(1, some vNameTrue), (1, some vNameTrue), (0, none), (0, none)] :=
    hMap ▸ List.mem_map.mpr ⟨df, hm, rfl⟩
  rw [vBoolIota_motiveHead hdf] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Option.some.injEq,
    Nat.one_ne_zero, reduceCtorEq, and_false, or_self] at h1
  exact VName.mkStr1_ne_of_ne (by decide : "Bool" ≠ "True") h1.2

private theorem vBoolIota_not_mem_canonIff {df : VDefEq}
    (hdf : df = vBoolIotaFalse ∨ df = vBoolIotaTrue) : df ∉ canonIffDecl.allDefEqs := by
  intro hm
  have hMap : canonIffDecl.allDefEqs.map (fun d => (d.uvars, (dfMotiveHead d).2.isSome)) =
      [(1, false), (0, false), (0, false), (0, false)] := rfl
  have h1 : (df.uvars, (dfMotiveHead df).2.isSome) ∈
      [(1, false), (0, false), (0, false), (0, false)] :=
    hMap ▸ List.mem_map.mpr ⟨df, hm, rfl⟩
  have hm0 := vBoolIota_motiveHead hdf
  have huv : df.uvars = 1 := by rcases hdf with rfl | rfl <;> rfl
  have hsm : (dfMotiveHead df).2.isSome = true := by rw [hm0]; rfl
  rw [huv, hsm] at h1; simp at h1

private theorem vBoolIota_not_mem_canonNonempty {df : VDefEq}
    (hdf : df = vBoolIotaFalse ∨ df = vBoolIotaTrue) : df ∉ canonNonemptyDecl.allDefEqs := by
  intro hm
  have hMap : canonNonemptyDecl.allDefEqs.map (fun d => (d.uvars, (dfMotiveHead d).2.isSome)) =
      [(1, false)] := rfl
  have h1 : (df.uvars, (dfMotiveHead df).2.isSome) ∈ [(1, false)] :=
    hMap ▸ List.mem_map.mpr ⟨df, hm, rfl⟩
  have hm0 := vBoolIota_motiveHead hdf
  have huv : df.uvars = 1 := by rcases hdf with rfl | rfl <;> rfl
  have hsm : (dfMotiveHead df).2.isSome = true := by rw [hm0]; rfl
  rw [huv, hsm] at h1; simp at h1

private theorem envBool_le_envPrelude : envBool.LE envPrelude :=
  VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
    (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
      (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
          (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le))))

private theorem envNat_le_envPrelude : envNat.LE envPrelude :=
  VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf) envBool_le_envPrelude

private theorem envEq_le_envPrelude : envEq.LE envPrelude :=
  VEnv.le_trans (VEnv.le_addQuot nv_quot_precond)
    (VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf) envNat_le_envPrelude)

private theorem envPrelude_const_none_of_root {k : VName} {rk : String}
    (hk : vNameRoot k = some rk.toUTF8.toList)
    (h1 : rk ≠ "Eq") (h2 : rk ≠ "Quot") (h3 : rk ≠ "Nat") (h4 : rk ≠ "Bool")
    (h5 : rk ≠ "Prod") (h6 : rk ≠ "PUnit") (h7 : rk ≠ "False") (h8 : rk ≠ "True")
    (h9 : rk ≠ "id") (h10 : rk ≠ "id_rfl") :
    envPrelude.constants k = none := by
  have hneOf : ∀ (nm : VName) (s : String),
      vNameRoot nm = some s.toUTF8.toList → rk ≠ s → k ≠ nm := fun nm s hnm hne heq => by
    subst heq; rw [hk] at hnm; injection hnm with h
    exact hne (String.toUTF8_toList_inj h)
  have hEqNone : envEq.constants k = none := addInduct_none_of_root rfl hk eqDecl_roots h1
  have hqNone : envQuot.constants k = none := by
    simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw,
      hneOf vNameQuotInd "Quot" rfl h2, hneOf vNameQuotLift "Quot" rfl h2,
      hneOf vNameQuotMk "Quot" rfl h2, hneOf vNameQuot "Quot" rfl h2, hEqNone]
  have htrue : envTrue.constants k = none :=
    addInduct_none_of_root (addInduct_none_of_root (addInduct_none_of_root
      (addInduct_none_of_root (addInduct_none_of_root (addInduct_none_of_root hqNone
        hk natDecl_roots h3) hk boolDecl_roots h4) hk prodDecl_roots h5)
      hk punitDecl_roots h6) hk falseDecl_roots h7) hk trueDecl_roots h8
  simp [envPrelude, envId, VEnv.addDefEq, VEnv.addConstRaw,
    hneOf vNameIdRfl "id_rfl" rfl h10, hneOf vNameId "id" rfl h9, htrue]

private theorem envPrelude_quotSound_none : envPrelude.constants vNameQuotSound = none := by
  have hqNone : envQuot.constants vNameQuotSound = none := by
    have h1 : vNameQuotSound ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
    have h2 : vNameQuotSound ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
    have h3 : vNameQuotSound ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
    have h4 : vNameQuotSound ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "sound" "Quot"
    have hEqN : envEq.constants vNameQuotSound = none :=
      addInduct_none_of_root rfl (rk := "Quot") rfl eqDecl_roots (by decide)
    simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, h1, h2, h3, h4, hEqN]
  have htrue : envTrue.constants vNameQuotSound = none :=
    addInduct_none_of_root (addInduct_none_of_root (addInduct_none_of_root
      (addInduct_none_of_root (addInduct_none_of_root (addInduct_none_of_root hqNone
        (rk := "Quot") rfl natDecl_roots (by decide)) (rk := "Quot") rfl boolDecl_roots (by decide))
      (rk := "Quot") rfl prodDecl_roots (by decide)) (rk := "Quot") rfl punitDecl_roots (by decide))
      (rk := "Quot") rfl falseDecl_roots (by decide)) (rk := "Quot") rfl trueDecl_roots (by decide)
  have hne1 : vNameQuotSound ≠ vNameIdRfl := VName.mkStr2_ne_mkStr1 "Quot" "sound" "id_rfl"
  have hne2 : vNameQuotSound ≠ vNameId := VName.mkStr2_ne_mkStr1 "Quot" "sound" "id"
  simp [envPrelude, envId, VEnv.addDefEq, VEnv.addConstRaw, hne1, hne2, htrue]

private theorem envPreludeNonempty_propext_none :
    envPreludeNonempty.constants vNamePropext = none := by
  have hne : vNamePropext ≠ vNameQuotSound :=
    (VName.mkStr2_ne_mkStr1 "Quot" "sound" "propext").symm
  have h0 := envPrelude_const_none_of_root (k := vNamePropext) (rk := "propext") rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hQS : envPreludeQuotSound.constants vNamePropext = none := by
    simp [envPreludeQuotSound, VEnv.addConstRaw, hne, h0]
  exact addInduct_none_of_root
    (addInduct_none_of_root hQS (rk := "propext") rfl iffDecl_roots (by decide))
    (rk := "propext") rfl nonemptyDecl_roots (by decide)

private theorem envPreludePropext_choice_none :
    envPreludePropext.constants vNameClassicalChoice = none := by
  have hne1 : vNameClassicalChoice ≠ vNamePropext :=
    VName.mkStr2_ne_mkStr1 "Classical" "choice" "propext"
  have hne2 : vNameClassicalChoice ≠ vNameQuotSound := VName.mkStr2_ne_of_fst_ne (by decide)
  have h0 := envPrelude_const_none_of_root (k := vNameClassicalChoice) (rk := "Classical") rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hQS : envPreludeQuotSound.constants vNameClassicalChoice = none := by
    simp [envPreludeQuotSound, VEnv.addConstRaw, hne2, h0]
  simp only [envPreludePropext, VEnv.addConstRaw, hne1, ↓reduceIte]
  exact addInduct_none_of_root
    (addInduct_none_of_root hQS (rk := "Classical") rfl iffDecl_roots (by decide))
    (rk := "Classical") rfl nonemptyDecl_roots (by decide)

/-- Monotonic environment inclusion `Cert.envPrelude.LE envPreludeFullStd3`. -/
theorem envPrelude_le_envPreludeFullStd3 : envPrelude.LE envPreludeFullStd3 :=
  VEnv.le_trans (VEnv.le_addConstRaw envPrelude_quotSound_none)
    (VEnv.le_trans (VInductDecl.le_addInduct canonIffDecl_wf)
      (VEnv.le_trans (VInductDecl.le_addInduct canonNonemptyDecl_wf)
        (VEnv.le_trans (VEnv.le_addConstRaw envPreludeNonempty_propext_none)
          (VEnv.le_addConstRaw envPreludePropext_choice_none))))

private theorem envBool_hasBool_consts :
    envBool.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ ∧
    envBool.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩ ∧
    envBool.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ ∧
    envBool.constants vNameBool.mkRec = some ⟨1, vBoolRecType⟩ ∧
    envBool.defeqs vBoolIotaFalse ∧
    envBool.defeqs vBoolIotaTrue := by
  have hlk := addInduct_const_lookup vBoolDecl_wf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [envBool, vBoolDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
      hlk.1 0 (by simp [vBoolDecl])
  · simpa [envBool, vBoolDecl, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps,
      VExpr.bvars, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams] using
      hlk.2.1 0 (by simp [vBoolDecl]) 0 (by simp [vBoolDecl])
  · simpa [envBool, vBoolDecl, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps,
      VExpr.bvars, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams] using
      hlk.2.1 0 (by simp [vBoolDecl]) 1 (by simp [vBoolDecl])
  · simpa [envBool, vBoolRecType, VInductDecl.recUvars, vBoolDecl] using
      hlk.2.2 0 (by simp [vBoolDecl])
  · exact Or.inr (by simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs,
      VInductDecl.iotaDefEqs.go, VInductDecl.allCtors, VInductDecl.allCtors.go,
      vBoolIotaFalse, vBoolDecl])
  · exact Or.inr (by simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs,
      VInductDecl.iotaDefEqs.go, VInductDecl.allCtors, VInductDecl.allCtors.go,
      vBoolIotaTrue, vBoolDecl])

private theorem budBool8_lift_to_prelude8_const {c : VName} {us : List Nat}
    (hc : vNameRoot c = some "Bool".toUTF8.toList) (hok : budBool8.okConst c us) :
    budPrelude8.okConst c us := by
  have h1 := addInductBudget_okConst_other (InBound := fun k => k ≤ 8) (bud := budBool8)
    (decl := vProdDecl) (okInd := okLe6) hc prodDecl_roots (by decide) hok
  have h2 := addInductBudget_okConst_other (InBound := fun k => k ≤ 8) (bud := budProd8)
    (decl := vPUnitDecl) (okInd := okLe6) hc punitDecl_roots (by decide) h1
  have h3 := addInductBudget_okConst_other (InBound := fun k => k ≤ 8) (bud := budPUnit8)
    (decl := vFalseDecl) (okInd := fun _ => True) hc falseDecl_roots (by decide) h2
  have h4 := addInductBudget_okConst_other (InBound := fun k => k ≤ 8) (bud := budFalse8)
    (decl := vTrueDecl) (okInd := fun _ => True) hc trueDecl_roots (by decide) h3
  have hneId : c ≠ vNameId := fun h => by
    subst h; simp [vNameId, VName.mkStr1, vNameRoot] at hc
    exact (by decide : "id" ≠ "Bool") (String.toUTF8_toList_inj hc)
  have hneIdRfl : c ≠ vNameIdRfl := fun h => by
    subst h; simp [vNameIdRfl, VName.mkStr1, vNameRoot] at hc
    exact (by decide : "id_rfl" ≠ "Bool") (String.toUTF8_toList_inj hc)
  simp [budPrelude8, budId8, hneId, hneIdRfl]
  exact h4

private theorem budBool8_lift_to_prelude8_defeq {df : VDefEq} {us : List Nat}
    (hdf : df = vBoolIotaFalse ∨ df = vBoolIotaTrue) (hok : budBool8.okDefEq df us) :
    budPrelude8.okDefEq df us := by
  have h1 := addInductBudget_okDefEq_other (InBound := fun k => k ≤ 8) (bud := budBool8)
    (decl := vProdDecl) (okInd := okLe6) (vBoolIota_not_mem_vProd hdf) hok
  have h2 := addInductBudget_okDefEq_other (InBound := fun k => k ≤ 8) (bud := budProd8)
    (decl := vPUnitDecl) (okInd := okLe6) (vBoolIota_not_mem_vPUnit hdf) h1
  have h3 := addInductBudget_okDefEq_other (InBound := fun k => k ≤ 8) (bud := budPUnit8)
    (decl := vFalseDecl) (okInd := fun _ => True) vBoolIota_not_mem_vFalse h2
  have h4 := addInductBudget_okDefEq_other (InBound := fun k => k ≤ 8) (bud := budFalse8)
    (decl := vTrueDecl) (okInd := fun _ => True) (vBoolIota_not_mem_vTrue hdf) h3
  have hneId : df ≠ ⟨1, .const vNameId (VLevel.params 1), vIdVal, vIdType⟩ := by
    have hm := vBoolIota_motiveHead hdf
    intro heq; rw [heq] at hm; cases hm
  simp [budPrelude8, budId8, hneId]
  exact h4

/-- Concrete witness that `(budPrelude8, envPrelude)` satisfies `VEnvHasBool`. -/
theorem envPrelude_hasBool_bud8 : VEnvHasBool budPrelude8 envPrelude := by
  obtain ⟨hB, hF, hT, hR, hIF, hIT⟩ := envBool_hasBool_consts
  have hle := envBool_le_envPrelude
  have hIFmem : vBoolIotaFalse ∈ vBoolDecl.iotaDefEqs := by
    simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
      VInductDecl.allCtors.go, vBoolIotaFalse, vBoolDecl]
  have hITmem : vBoolIotaTrue ∈ vBoolDecl.iotaDefEqs := by
    simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
      VInductDecl.allCtors.go, vBoolIotaTrue, vBoolDecl]
  refine
    { bool_const := hle.1 _ _ hB
    , false_const := hle.1 _ _ hF
    , true_const := hle.1 _ _ hT
    , rec_const := hle.1 _ _ hR
    , iota_false := hle.2 _ hIF
    , iota_true := hle.2 _ hIT
    , ok_bool := budBool8_lift_to_prelude8_const rfl
        (by simp [budBool8, addInductBudget, VInductDecl.indNames, vBoolDecl])
    , ok_false := budBool8_lift_to_prelude8_const rfl
        (by simp [budBool8, addInductBudget, VInductDecl.indNames, vBoolDecl])
    , ok_true := budBool8_lift_to_prelude8_const rfl
        (by simp [budBool8, addInductBudget, VInductDecl.indNames, vBoolDecl])
    , ok_rec1 := budBool8_lift_to_prelude8_const rfl (by
        have hne1 : vNameBool.mkRec ≠ vNameBool := VName.mkStr2_ne_mkStr1 "Bool" "rec" "Bool"
        have hne2 : vNameBool.mkRec ≠ vNameBoolFalse := VName.mkStr2_ne_of_snd_ne (by decide)
        have hne3 : vNameBool.mkRec ≠ vNameBoolTrue := VName.mkStr2_ne_of_snd_ne (by decide)
        have h1 : (vBoolDecl.indNames.contains vNameBool.mkRec ||
            (vBoolDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
              vNameBool.mkRec) = false := by
          simp [VInductDecl.indNames, vBoolDecl, hne1, hne2, hne3]
        have h2 : (vBoolDecl.types.map fun it => it.name.mkRec).contains
            vNameBool.mkRec = true := by simp [vBoolDecl]
        dsimp only [budBool8, addInductBudget]
        rw [h1, h2]; exact ⟨trivial, by decide⟩)
    , ok_iota_false1 := budBool8_lift_to_prelude8_defeq (Or.inl rfl)
        (by dsimp only [budBool8, addInductBudget]; rw [ite_eq_left (Or.inl hIFmem)]
            exact ⟨trivial, by decide⟩)
    , ok_iota_true1 := budBool8_lift_to_prelude8_defeq (Or.inr rfl)
        (by dsimp only [budBool8, addInductBudget]; rw [ite_eq_left (Or.inl hITmem)]
            exact ⟨trivial, by decide⟩) }

/-- Concrete witness that `(VBudget.top, envPrelude)` satisfies `VEnvHasBool`. -/
theorem envPrelude_hasBool_top : VEnvHasBool VBudget.top envPrelude := by
  have h := envPrelude_hasBool_bud8
  exact ⟨h.bool_const, h.false_const, h.true_const, h.rec_const, h.iota_false, h.iota_true,
    trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- `Eq` is declared in `Cert.envPrelude`. -/
theorem envPrelude_has_eq : (envPrelude.constants vNameEq).isSome = true := by
  rw [envEq_le_envPrelude.1 _ _ nv_quot_precond.1]; rfl

/-- Concrete witness that `(budPreludeFullStd3_8, envPreludeFullStd3)` satisfies `VEnvHasBool`. -/
theorem envPreludeFullStd3_hasBool_bud8 : VEnvHasBool budPreludeFullStd3_8 envPreludeFullStd3 := by
  have h0 := envPrelude_hasBool_bud8
  have hle := envPrelude_le_envPreludeFullStd3
  have hLiftC : ∀ c us, vNameRoot c = some "Bool".toUTF8.toList →
      budPrelude8.okConst c us → budPreludeFullStd3_8.okConst c us := fun c us hc hok => by
    have hneQS : c ≠ vNameQuotSound := fun h => by
      subst h; simp [vNameQuotSound, VName.mkStr2, VName.mkStr1, vNameRoot] at hc
      exact (by decide : "Quot" ≠ "Bool") (String.toUTF8_toList_inj hc)
    have hnePr : c ≠ vNamePropext := fun h => by
      subst h; simp [vNamePropext, VName.mkStr1, vNameRoot] at hc
      exact (by decide : "propext" ≠ "Bool") (String.toUTF8_toList_inj hc)
    have hneCh : c ≠ vNameClassicalChoice := fun h => by
      subst h; simp [vNameClassicalChoice, VName.mkStr2, VName.mkStr1, vNameRoot] at hc
      exact (by decide : "Classical" ≠ "Bool") (String.toUTF8_toList_inj hc)
    have h1 : budPreludeQuotSound8.okConst c us := by simp [budPreludeQuotSound8, hneQS, hok]
    have h2 := addInductBudget_okConst_other (InBound := fun k => k ≤ 8)
      (bud := budPreludeQuotSound8) (decl := canonIffDecl) (okInd := fun _ => True)
      hc iffDecl_roots (by decide) h1
    have h3 := addInductBudget_okConst_other (InBound := fun k => k ≤ 8)
      (bud := budPreludeIff8) (decl := canonNonemptyDecl) (okInd := okLe6)
      hc nonemptyDecl_roots (by decide) h2
    simp [budPreludeFullStd3_8, budPreludePropext8, hneCh, hnePr]
    exact h3
  have hLiftD : ∀ df us, (df = vBoolIotaFalse ∨ df = vBoolIotaTrue) →
      budPrelude8.okDefEq df us → budPreludeFullStd3_8.okDefEq df us := fun df us hdf hok => by
    have h2 := addInductBudget_okDefEq_other (InBound := fun k => k ≤ 8)
      (bud := budPreludeQuotSound8) (decl := canonIffDecl) (okInd := fun _ => True)
      (vBoolIota_not_mem_canonIff hdf) hok
    exact addInductBudget_okDefEq_other (InBound := fun k => k ≤ 8)
      (bud := budPreludeIff8) (decl := canonNonemptyDecl) (okInd := okLe6)
      (vBoolIota_not_mem_canonNonempty hdf) h2
  exact
    { bool_const := hle.1 _ _ h0.bool_const
    , false_const := hle.1 _ _ h0.false_const
    , true_const := hle.1 _ _ h0.true_const
    , rec_const := hle.1 _ _ h0.rec_const
    , iota_false := hle.2 _ h0.iota_false
    , iota_true := hle.2 _ h0.iota_true
    , ok_bool := hLiftC _ _ rfl h0.ok_bool
    , ok_false := hLiftC _ _ rfl h0.ok_false
    , ok_true := hLiftC _ _ rfl h0.ok_true
    , ok_rec1 := hLiftC _ _ rfl h0.ok_rec1
    , ok_iota_false1 := hLiftD _ _ (Or.inl rfl) h0.ok_iota_false1
    , ok_iota_true1 := hLiftD _ _ (Or.inr rfl) h0.ok_iota_true1 }

/-- Concrete witness that `(VBudget.top, envPreludeFullStd3)` satisfies `VEnvHasBool`. -/
theorem envPreludeFullStd3_hasBool_top : VEnvHasBool VBudget.top envPreludeFullStd3 := by
  have h := envPreludeFullStd3_hasBool_bud8
  exact ⟨h.bool_const, h.false_const, h.true_const, h.rec_const, h.iota_false, h.iota_true,
    trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- `Eq` is declared in `envPreludeFullStd3`. -/
theorem envPreludeFullStd3_has_eq : (envPreludeFullStd3.constants vNameEq).isSome = true := by
  rw [(VEnv.le_trans envEq_le_envPrelude envPrelude_le_envPreludeFullStd3).1 _ _ nv_quot_precond.1]
  rfl

/-- Concrete witness that `(budPrelude8, envPrelude)` satisfies `VEnvHasNat`. -/
theorem envPrelude_hasNat_bud8 : VEnvHasNat budPrelude8 envPrelude := by
  have hlk := addInduct_const_lookup vNatDecl_wf
  have hle := envNat_le_envPrelude
  have hLiftN : ∀ c us, vNameRoot c = some "Nat".toUTF8.toList →
      budNat8.okConst c us → budPrelude8.okConst c us := fun c us hc hok => by
    have h0 := addInductBudget_okConst_other (InBound := fun k => k ≤ 8) (bud := budNat8)
      (decl := vBoolDecl) (okInd := fun _ => True) hc boolDecl_roots (by decide) hok
    have h1 := addInductBudget_okConst_other (InBound := fun k => k ≤ 8) (bud := budBool8)
      (decl := vProdDecl) (okInd := okLe6) hc prodDecl_roots (by decide) h0
    have h2 := addInductBudget_okConst_other (InBound := fun k => k ≤ 8) (bud := budProd8)
      (decl := vPUnitDecl) (okInd := okLe6) hc punitDecl_roots (by decide) h1
    have h3 := addInductBudget_okConst_other (InBound := fun k => k ≤ 8) (bud := budPUnit8)
      (decl := vFalseDecl) (okInd := fun _ => True) hc falseDecl_roots (by decide) h2
    have h4 := addInductBudget_okConst_other (InBound := fun k => k ≤ 8) (bud := budFalse8)
      (decl := vTrueDecl) (okInd := fun _ => True) hc trueDecl_roots (by decide) h3
    have hneId : c ≠ vNameId := fun h => by
      subst h; simp [vNameId, VName.mkStr1, vNameRoot] at hc
      exact (by decide : "id" ≠ "Nat") (String.toUTF8_toList_inj hc)
    have hneIdRfl : c ≠ vNameIdRfl := fun h => by
      subst h; simp [vNameIdRfl, VName.mkStr1, vNameRoot] at hc
      exact (by decide : "id_rfl" ≠ "Nat") (String.toUTF8_toList_inj hc)
    simp [budPrelude8, budId8, hneId, hneIdRfl]
    exact h4
  refine
    { nat_const := hle.1 _ _ (by
        simpa [envNat, vNatDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
          hlk.1 0 (by simp [vNatDecl]))
    , zero_const := hle.1 _ _ (by
        simpa [envNat, vNatDecl, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps,
          VExpr.bvars, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams] using
          hlk.2.1 0 (by simp [vNatDecl]) 0 (by simp [vNatDecl]))
    , succ_const := hle.1 _ _ (by
        simpa [envNat, vNatDecl, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps,
          VExpr.bvars, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams] using
          hlk.2.1 0 (by simp [vNatDecl]) 1 (by simp [vNatDecl]))
    , rec_const := hle.1 _ _ (by
        simpa [envNat, vNatRecType, VInductDecl.recUvars, vNatDecl] using
          hlk.2.2 0 (by simp [vNatDecl]))
    , ok_nat := hLiftN _ _ rfl
        (by simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl])
    , ok_zero := hLiftN _ _ rfl
        (by simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl])
    , ok_succ := hLiftN _ _ rfl
        (by simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl])
    , ok_rec0 := hLiftN _ _ rfl (by
        have hne1 : vNameNat.mkRec ≠ vNameNat := VName.mkStr2_ne_mkStr1 "Nat" "rec" "Nat"
        have hne2 : vNameNat.mkRec ≠ vNameNatZero := VName.mkStr2_ne_of_snd_ne (by decide)
        have hne3 : vNameNat.mkRec ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
        have h1 : (vNatDecl.indNames.contains vNameNat.mkRec ||
            (vNatDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
              vNameNat.mkRec) = false := by
          simp [VInductDecl.indNames, vNatDecl, hne1, hne2, hne3]
        have h2 : (vNatDecl.types.map fun it => it.name.mkRec).contains
            vNameNat.mkRec = true := by simp [vNatDecl]
        dsimp only [budNat8, addInductBudget]
        rw [h1, h2]; exact ⟨trivial, by decide⟩) }

/-- Concrete proof that `envPreludeFullStd3` satisfies unbounded `WFStd3B (fun _ => True)
VBudget.top`. -/
theorem envPreludeFullStd3_wfStd3B_top :
    WFStd3B (fun _ => True) VBudget.top envPreludeFullStd3 := by
  have hQuotLe : envQuot.LE envPrelude :=
    VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf) envNat_le_envPrelude
  have hEqInP : envPrelude.constants vNameEq ≠ none := by
    rw [envEq_le_envPrelude.1 _ _ nv_quot_precond.1]; simp
  have hQInP : envPrelude.constants vNameQuot ≠ none := by
    rw [hQuotLe.1 _ _ (VEnv.quotInitialized_addQuot envEq).1]; simp
  have hMkInP : envPrelude.constants vNameQuotMk ≠ none := by
    rw [hQuotLe.1 _ _ (VEnv.quotInitialized_addQuot envEq).2.1]; simp
  have hQTop : WFStd3B (fun _ => True) VBudget.top envPreludeQuotSound :=
    .decl (wfStd3StdHooks_to_wfStd3B_top nv_prelude_wfStd3StdHooks).2
      (.axQuotSound envPrelude_quotSound_none hEqInP hQInP hMkInP
        (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial))
  have hIffHooks : RespectsStdHooks (.induct canonIffDecl) := by
    have hne : ∀ s, s ≠ "Iff" → ∀ nm ∈ declDeclaredNames (.induct canonIffDecl),
        vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
      rw [iffDecl_roots nm hnm] at h1; injection h1 with heq
      exact hs (String.toUTF8_toList_inj heq).symm
    exact ⟨fun hm => False.elim (hne "Eq" (by decide) _ hm rfl), fun _ => rfl,
      fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩
  have hNeHooks : RespectsStdHooks (.induct canonNonemptyDecl) := by
    have hne : ∀ s, s ≠ "Nonempty" → ∀ nm ∈ declDeclaredNames (.induct canonNonemptyDecl),
        vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
      rw [nonemptyDecl_roots nm hnm] at h1; injection h1 with heq
      exact hs (String.toUTF8_toList_inj heq).symm
    exact ⟨fun hm => False.elim (hne "Eq" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Iff" (by decide) _ hm rfl), fun _ => rfl,
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩
  have hIffTop : WFStd3B (fun _ => True) VBudget.top envPreludeIff := by
    rw [← addInductBudget_top canonIffDecl]
    exact .decl hQTop (.induct (vInductDecl_wf_to_wfb_top canonIffDecl_wf) hIffHooks)
  have hNeTop : WFStd3B (fun _ => True) VBudget.top envPreludeNonempty := by
    rw [← addInductBudget_top canonNonemptyDecl]
    exact .decl hIffTop (.induct (vInductDecl_wf_to_wfb_top canonNonemptyDecl_wf) hNeHooks)
  have hEqNe : envPreludeNonempty.constants vNameEq ≠ none := by
    have hle : envEq.LE envPreludeNonempty :=
      VEnv.le_trans envEq_le_envPrelude
        (VEnv.le_trans (VEnv.le_addConstRaw envPrelude_quotSound_none)
          (VEnv.le_trans (VInductDecl.le_addInduct canonIffDecl_wf)
            (VInductDecl.le_addInduct canonNonemptyDecl_wf)))
    rw [hle.1 _ _ nv_quot_precond.1]; simp
  have hIffNe : envPreludeNonempty.constants vNameIff ≠ none := by
    have h0 : envPreludeIff.constants vNameIff =
        some ⟨0, canonIffDecl.indTypeExpr canonIffDecl.types[0]⟩ := by
      simpa [envPreludeIff, canonIffDecl] using
        (addInduct_const_lookup canonIffDecl_wf).1 0 (by simp [canonIffDecl])
    dsimp only [envPreludeNonempty]
    rw [(VInductDecl.le_addInduct canonNonemptyDecl_wf).1 _ _ h0]; simp
  have hNePr : envPreludePropext.constants vNameNonempty ≠ none := by
    have h0 : envPreludeNonempty.constants vNameNonempty =
        some ⟨1, canonNonemptyDecl.indTypeExpr canonNonemptyDecl.types[0]⟩ := by
      simpa [envPreludeNonempty, canonNonemptyDecl] using
        (addInduct_const_lookup canonNonemptyDecl_wf).1 0 (by simp [canonNonemptyDecl])
    dsimp only [envPreludePropext]
    rw [(VEnv.le_addConstRaw envPreludeNonempty_propext_none).1 _ _ h0]; simp
  have hPropTop : WFStd3B (fun _ => True) VBudget.top envPreludePropext :=
    .decl hNeTop (.axPropext envPreludeNonempty_propext_none hEqNe hIffNe
      (fun _ _ _ _ => trivial) (fun _ _ _ => trivial))
  exact .decl hPropTop (.axClassicalChoice envPreludePropext_choice_none hNePr
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial))

/-- **Concrete Unconditional Bounded Rejection (`Sort 0 .. Sort 8`, `<= std3`)**:
`Eq.{1} Bool Bool.false Bool.true` is provably uninhabited in `Cert.envPrelude`! -/
theorem nv_eq_bool_false_true_rejected_bounded :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) [] t vEqBoolFalseTrue :=
  venv_eq_bool_false_true_uninhabited_bounded
    nv_prelude_wfStd3B8 envPrelude_hasBool_bud8 envPrelude_has_eq

/-- **Concrete Unbounded Rejection (`∀ u`, `<= std3`, parametric over `H : OmegaInaccessible`)**:
`Eq.{1} Bool Bool.false Bool.true` is provably uninhabited in `Cert.envPrelude`! -/
theorem nv_eq_bool_false_true_rejected_unbounded (H : OmegaInaccessible) :
    ¬ ∃ t, envPrelude.HasType 0 [] t vEqBoolFalseTrue :=
  venv_eq_bool_false_true_uninhabited_unbounded H
    nv_prelude_wfStd3StdHooks envPrelude_hasBool_top envPrelude_has_eq

/-- **Concrete Full-`std3` Bounded Rejection (`Sort 0 .. Sort 8`, `<= std3`)**:
even with `Iff`, `Nonempty`, AND ALL THREE `std3` axioms (`propext`, `Quot.sound`,
`Classical.choice`), `Eq.{1} Bool Bool.false Bool.true` is provably uninhabited in
`envPreludeFullStd3`! -/
theorem nv_fullStd3_eq_bool_false_true_rejected_bounded :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3 0 (fun _ => 0) [] t
      vEqBoolFalseTrue :=
  venv_eq_bool_false_true_uninhabited_bounded
    nv_prelude_fullStd3_wfStd3B8 envPreludeFullStd3_hasBool_bud8 envPreludeFullStd3_has_eq

/-- **Concrete Full-`std3` Unbounded Rejection (`∀ u`, `<= std3`, parametric over
`H : OmegaInaccessible`)**: `Eq.{1} Bool Bool.false Bool.true` is provably uninhabited in
`envPreludeFullStd3`! -/
theorem nv_fullStd3_eq_bool_false_true_rejected_unbounded (H : OmegaInaccessible) :
    ¬ ∃ t, envPreludeFullStd3.HasType 0 [] t vEqBoolFalseTrue := by
  rintro ⟨t, ht⟩
  exact venv_eq_bool_false_true_uninhabited H envPreludeFullStd3_wfStd3B_top
    envPreludeFullStd3_hasBool_top envPreludeFullStd3_has_eq
    ⟨t, isDefEq_to_isDefEqB_unbounded ht⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 trExprS_callSafeWithinType_inv
#assert_std3 trExprS_callSafeType_inv
#assert_std3 trExprS_callSafeWithinBody_inv
#assert_std3 trExprS_callSafeBody_inv
#assert_std3 vEnvFaithfulLqb0_of_trEnv_unbounded
#assert_std3 evalExpr_callSafeWithin_eq_propFalse_of_not
#assert_std3 evalExpr_callSafe_uninhabited_of_not
#assert_std3 lkTrSpecGateB8_to_lkTrSpecGate
#assert_std3 lkVEnvCallSafeAdequate_of_semHierarchy
#assert_std3 lkVEnvCallSafeAdequateB8_of_consistency
#assert_std3 lkVEnvCallSafeAdequate_bounded
#assert_std3 lkVEnvCallSafeAdequate_unbounded
#assert_std3 lkKernelStd3Sound_bounded_of_consistency
#assert_std3 lkKernelStd3Sound_bounded_of_trExpr
#assert_std3 lkKernelStd3Sound_unbounded_of_inaccessible
#assert_std3 lkTcEngine_modeV_topSpec_bounded_of_consistency
#assert_std3 lkTcEngine_modeV_topSpec_bounded_of_trExpr
#assert_std3 lkTcEngine_modeV_topSpec_unbounded_of_inaccessible
#assert_std3 envPrelude_le_envPreludeFullStd3
#assert_std3 envPrelude_hasBool_bud8
#assert_std3 envPrelude_hasBool_top
#assert_std3 envPreludeFullStd3_hasBool_bud8
#assert_std3 envPreludeFullStd3_hasBool_top
#assert_std3 envPrelude_hasNat_bud8
#assert_std3 envPreludeFullStd3_wfStd3B_top
#assert_std3 nv_eq_bool_false_true_rejected_bounded
#assert_std3 nv_eq_bool_false_true_rejected_unbounded
#assert_std3 nv_fullStd3_eq_bool_false_true_rejected_bounded
#assert_std3 nv_fullStd3_eq_bool_false_true_rejected_unbounded

end LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
