/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
meta import LeanQbe.T.Native.Std3Guard

/-!
# Semantic `Bool`, `Nat`, & `Exists` Soundness Foundations (`Spec/CallSafeAdequacyBase`)

Foundational set-theoretic model theorems (`0` ISA imports, `0` `import Lean`, `0` `sorry`,
`100% <= std3`) extracted from `Spec/Model*` and `Spec/Consistency.lean` to discharge
`TypeChecker.EngineProofs.LkVEnvCallSafeAdequate`:

1. **`Bool.false ≠ Bool.true` & Uninhabitedness of `Eq.{1} Bool Bool.false Bool.true`**:
   - `addInductInterp_bool_false_ne_true`: direct W-tree proof (`natVal 0 ≠ natVal 1`),
   - `evalExpr_bool_false_ne_true`: general semantic proof for ANY `EnvModel H bud env M`
     containing `Bool` + `Bool.rec` $\iota$-rules,
   - `venv_eq_bool_false_true_uninhabited`, `venv_eq_bool_false_true_uninhabited_bounded`
     (`Sort 0 .. Sort 8`, unconditional `<= std3`), and
     `venv_eq_bool_false_true_uninhabited_unbounded` (parametric over `H : OmegaInaccessible`).
2. **`Nat` $\omega$-Standardness & `Exists` Semantic Soundness**:
   - `nat_omega_standard_of_envModel`: every element of `H.car (M.val vNameNat [])` is
     setoid-equal to a standard numeral `evalExpr ... (trNatLit n)`,
   - `venv_exists_nat_uninhabited_of_all_propFalse`: if `P : Nat → Prop` evaluates to
     `H.propFalse` at every numeral `trNatLit n`, then `Exists.{1} Nat P` is empty!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency

public section

/-! ## 1. `Bool.false ≠ Bool.true` & `Eq.{1} Bool Bool.false Bool.true` Uninhabitedness -/

/-- Pure `VExpr` encoding `@Eq.{1} Bool Bool.false Bool.true`. -/
@[expose] def vEqBoolFalseTrue : VExpr :=
  VExpr.apps (.const vNameEq [.succ .zero])
    [.const vNameBool [], .const vNameBoolFalse [], .const vNameBoolTrue []]

/-- Synthesized `Bool.rec` type from `Cert.vBoolDecl`. -/
@[expose] def vBoolRecType : VExpr :=
  vBoolDecl.recTypeExpr 0
    { name := vNameBool
    , indices := []
    , ctors :=
        [ { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }
        , { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] } ] }

/-- First $\iota$-reduction rule of `Bool.rec` (`Bool.rec motive m0 m1 Bool.false ≡ m0`). -/
@[expose] def vBoolIotaFalse : VDefEq :=
  vBoolDecl.mkIotaDefEq 0 0
    { name := vNameBool
    , indices := []
    , ctors :=
        [ { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }
        , { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] } ] }
    { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }

/-- Second $\iota$-reduction rule of `Bool.rec` (`Bool.rec motive m0 m1 Bool.true ≡ m1`). -/
@[expose] def vBoolIotaTrue : VDefEq :=
  vBoolDecl.mkIotaDefEq 0 1
    { name := vNameBool
    , indices := []
    , ctors :=
        [ { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }
        , { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] } ] }
    { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] }

/-- Witness that `(bud, env)` contains standard `Bool`, `Bool.false`, `Bool.true`, `Bool.rec`,
and both `Bool.rec` $\iota$-rules at elimination level `1` (`Prop : Sort 1`). -/
structure VEnvHasBool (bud : VBudget) (env : VEnv) : Prop where
  bool_const : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩
  false_const : env.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩
  true_const : env.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩
  rec_const : env.constants vNameBool.mkRec = some ⟨1, vBoolRecType⟩
  iota_false : env.defeqs vBoolIotaFalse
  iota_true : env.defeqs vBoolIotaTrue
  ok_bool : bud.okConst vNameBool []
  ok_false : bud.okConst vNameBoolFalse []
  ok_true : bud.okConst vNameBoolTrue []
  ok_rec1 : bud.okConst vNameBool.mkRec [1]
  ok_iota_false1 : bud.okDefEq vBoolIotaFalse [1]
  ok_iota_true1 : bud.okDefEq vBoolIotaTrue [1]

/-- Direct W-tree distinctness of `Bool.false` and `Bool.true` under `addInductInterp` for
`vBoolDecl`: constructor tags `H.natVal 0` and `H.natVal 1` are disjoint in `H.Val`! -/
theorem addInductInterp_bool_false_ne_true {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H}
    (huses : EnvUsesOnlyDeclared env) (hwf : vBoolDecl.WF env) :
    (addInductInterp H M vBoolDecl).val vNameBoolFalse [] ≠
      (addInductInterp H M vBoolDecl).val vNameBoolTrue [] := by
  have hF := addInductInterp_ctor_apply (H := H) (M := M) huses hwf
    (d := 0) (by decide) (ci := 0) (by decide) [] .nil .nil
  have hT := addInductInterp_ctor_apply (H := H) (M := M) huses hwf
    (d := 0) (by decide) (ci := 1) (by decide) [] .nil .nil
  change (addInductInterp H M vBoolDecl).val vNameBoolFalse [] =
    if vBoolDecl.level.eval (fun i => ([] : List Nat).getD i 0) = 0 then H.empty
    else packNode H M vBoolDecl (fun i => ([] : List Nat).getD i 0)
      (canonTele H M (fun i => ([] : List Nat).getD i 0) [] [] []).reverse 0 0
      { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] } [] at hF
  change (addInductInterp H M vBoolDecl).val vNameBoolTrue [] =
    if vBoolDecl.level.eval (fun i => ([] : List Nat).getD i 0) = 0 then H.empty
    else packNode H M vBoolDecl (fun i => ([] : List Nat).getD i 0)
      (canonTele H M (fun i => ([] : List Nat).getD i 0) [] [] []).reverse 0 1
      { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] } [] at hT
  have hLev : vBoolDecl.level.eval (fun i => ([] : List Nat).getD i 0) ≠ 0 := by decide
  rw [ite_eq_right hLev] at hF hT
  intro heq
  rw [hF, hT] at heq
  unfold packNode at heq
  have h1 := (H.pair_inj heq).1
  have h2 := (H.pair_inj h1).1
  have h3 := (H.pair_inj h2).2
  have h01 : (0 : Nat) = 1 := H.natVal_inj h3
  cases h01

/-- **Semantic `Bool.false ≠ Bool.true` Theorem (`evalExpr_bool_false_ne_true`)**:
in ANY `EnvModel H bud env M` with `VEnvHasBool bud env`, `Bool.false` and `Bool.true` are
neither setoid-equal in `⟦Bool⟧` nor equal as values in `H.Val`! -/
theorem evalExpr_bool_false_ne_true {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H}
    (hM : EnvModel H bud env M) (hBool : VEnvHasBool bud env)
    (v : Nat → Nat) (ρ : List H.Val) :
    ¬ H.sEq (M.val vNameBool []) (M.val vNameBoolFalse []) (M.val vNameBoolTrue []) ∧
    evalExpr H M v ρ (.const vNameBoolFalse []) ≠ evalExpr H M v ρ (.const vNameBoolTrue []) := by
  have hBoolOk := hM.consts_ok vNameBool ⟨0, .sort (.succ .zero)⟩ []
    hBool.bool_const rfl hBool.ok_bool
  have hBoolU : H.mem (M.val vNameBool []) (H.car (H.USetoid 1 H.inBound_one)) := by
    simpa [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using hBoolOk.2
  have hBoolS : H.IsSetoid (M.val vNameBool []) := H.isSetoid_of_mem_USetoid hBoolU
  have hFalseMem : H.mem (M.val vNameBoolFalse []) (H.car (M.val vNameBool [])) := by
    simpa [evalExpr] using
      (hM.consts_ok vNameBoolFalse ⟨0, .const vNameBool []⟩ []
        hBool.false_const rfl hBool.ok_false).2
  have hTrueMem : H.mem (M.val vNameBoolTrue []) (H.car (M.val vNameBool [])) := by
    simpa [evalExpr] using
      (hM.consts_ok vNameBoolTrue ⟨0, .const vNameBool []⟩ []
        hBool.true_const rfl hBool.ok_true).2
  let BoolS := M.val vNameBool []
  let bF := M.val vNameBoolFalse []
  let bT := M.val vNameBoolTrue []
  let mot : H.Val := H.rawLam (H.car BoolS) fun _ => H.USetoid 0 H.inBound_zero
  have hRMot : H.IsRespFam BoolS (fun _ => H.USetoid 1 H.inBound_one) :=
    ⟨hBoolS, fun _ _ => H.isSetoid_USetoid 1 H.inBound_one, fun _ _ _ => rfl⟩
  have hMotMem : H.mem mot (H.car (H.sPi BoolS fun _ => H.USetoid 1 H.inBound_one)) := by
    apply H.sLam_mem_sPi hRMot
    intro _ _ _
    exact H.sEq_USetoid.mpr ⟨H.USetoid_mem_succ 0 H.inBound_zero H.inBound_one, rfl⟩
  have hMotF : H.rawApp mot bF = H.USetoid 0 H.inBound_zero := H.rawApp_rawLam hFalseMem
  have hMotT : H.rawApp mot bT = H.USetoid 0 H.inBound_zero := H.rawApp_rawLam hTrueMem
  have hPFMem : H.mem H.propFalse (H.car (H.USetoid 0 H.inBound_zero)) :=
    H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inl rfl))
  have hPTMem : H.mem H.propTrue (H.car (H.USetoid 0 H.inBound_zero)) :=
    H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inr rfl))
  let v1 : Nat → Nat := fun i => ([1] : List Nat).getD i 0
  have hv10 : v1 0 = 1 := rfl
  -- Evaluate `vBoolIotaFalse`, `vBoolIotaTrue`, and `vBoolRecType` at `[1]`:
  have hRecOk := hM.consts_ok vNameBool.mkRec ⟨1, vBoolRecType⟩ [1]
    hBool.rec_const rfl hBool.ok_rec1
  have hIotaF := hM.defeqs_ok vBoolIotaFalse [1] hBool.iota_false rfl hBool.ok_iota_false1
  have hIotaT := hM.defeqs_ok vBoolIotaTrue [1] hBool.iota_true rfl hBool.ok_iota_true1
  -- Telescope `[Bool → Sort 1, motive Bool.false, motive Bool.true]`:
  let tele : List VExpr :=
    [ .forallE (.const vNameBool []) (.sort (.param 0))
    , .app (.bvar 0) (.const vNameBoolFalse [])
    , .app (.bvar 1) (.const vNameBoolTrue []) ]
  have hTeleRel : TeleRel H M v1 [] [] tele [mot, H.propFalse, H.propTrue]
      [mot, H.propFalse, H.propTrue] := by
    refine .cons rfl ?_ ?_ (.cons rfl ?_ ?_ (.cons rfl ?_ ?_ .nil))
    · simp only [evalExpr, VLevel.eval, hv10, evalSort_inBound H H.inBound_one, List.map_nil]
      exact H.isSetoid_sPi_of_resp hRMot
    · simp only [evalExpr, VLevel.eval, hv10, evalSort_inBound H H.inBound_one, List.map_nil]
      exact (H.isSetoid_sPi_of_resp hRMot).sEq_refl hMotMem
    · simp only [evalExpr, List.getD_cons_zero, List.map_nil]
      change H.IsSetoid (H.rawApp mot bF)
      rw [hMotF]; exact H.isSetoid_USetoid 0 H.inBound_zero
    · simp only [evalExpr, List.getD_cons_zero, List.map_nil]
      change H.sEq (H.rawApp mot bF) H.propFalse H.propFalse
      rw [hMotF]; exact H.sEq_USetoid.mpr ⟨hPFMem, rfl⟩
    · simp only [evalExpr, List.getD_cons_succ, List.getD_cons_zero, List.map_nil]
      change H.IsSetoid (H.rawApp mot bT)
      rw [hMotT]; exact H.isSetoid_USetoid 0 H.inBound_zero
    · simp only [evalExpr, List.getD_cons_succ, List.getD_cons_zero, List.map_nil]
      change H.sEq (H.rawApp mot bT) H.propTrue H.propTrue
      rw [hMotT]; exact H.sEq_USetoid.mpr ⟨hPTMem, rfl⟩
  let rec1 := M.val vNameBool.mkRec [1]
  let g := foldApps H rec1 [mot, H.propFalse, H.propTrue]
  -- Apply `hIotaF` to `[mot, H.propFalse, H.propTrue]`:
  have hAppF : H.rawApp g bF = H.propFalse := by
    have h1 : evalExpr H M v1 [] vBoolIotaFalse.type =
        curriedPi H M v1 [] tele
          (fun ρ' => evalExpr H M v1 ρ' (.app (.bvar 2) (.const vNameBoolFalse []))) := by
      rfl
    have h2 : evalExpr H M v1 [] vBoolIotaFalse.lhs =
        curriedLam H M v1 [] tele (fun ρ' => evalExpr H M v1 ρ'
          (VExpr.apps (.const vNameBool.mkRec [.param 0])
            [.bvar 2, .bvar 1, .bvar 0, .const vNameBoolFalse []])) := by
      rfl
    have h3 : evalExpr H M v1 [] vBoolIotaFalse.rhs =
        curriedLam H M v1 [] tele (fun ρ' => evalExpr H M v1 ρ' (.bvar 1)) := by
      rfl
    have hS : H.IsSetoid (curriedPi H M v1 [] tele
        (fun ρ' => evalExpr H M v1 ρ' (.app (.bvar 2) (.const vNameBoolFalse [])))) := by
      rw [← h1]; exact hIotaF.1
    have hEq : H.sEq (curriedPi H M v1 [] tele
        (fun ρ' => evalExpr H M v1 ρ' (.app (.bvar 2) (.const vNameBoolFalse []))))
        (evalExpr H M v1 [] vBoolIotaFalse.lhs) (evalExpr H M v1 [] vBoolIotaFalse.rhs) := by
      rw [← h1]; exact hIotaF.2
    have hf := (foldApps_sEq_curriedPi hS hEq hTeleRel).2
    rw [h2, h3, foldApps_curriedLam H M v1 hTeleRel, foldApps_curriedLam H M v1 hTeleRel] at hf
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
      List.singleton_append, evalExpr_apps_eq_foldApps, evalExpr, List.map_cons, List.map_nil,
      VLevel.eval, foldApps_cons, foldApps_nil] at hf
    change H.sEq (H.rawApp mot bF) (H.rawApp g bF) H.propFalse at hf
    rw [hMotF, H.sEq_USetoid] at hf
    exact hf.2
  -- Apply `hIotaT` to `[mot, H.propFalse, H.propTrue]`:
  have hAppT : H.rawApp g bT = H.propTrue := by
    have h1 : evalExpr H M v1 [] vBoolIotaTrue.type =
        curriedPi H M v1 [] tele
          (fun ρ' => evalExpr H M v1 ρ' (.app (.bvar 2) (.const vNameBoolTrue []))) := by
      rfl
    have h2 : evalExpr H M v1 [] vBoolIotaTrue.lhs =
        curriedLam H M v1 [] tele (fun ρ' => evalExpr H M v1 ρ'
          (VExpr.apps (.const vNameBool.mkRec [.param 0])
            [.bvar 2, .bvar 1, .bvar 0, .const vNameBoolTrue []])) := by
      rfl
    have h3 : evalExpr H M v1 [] vBoolIotaTrue.rhs =
        curriedLam H M v1 [] tele (fun ρ' => evalExpr H M v1 ρ' (.bvar 0)) := by
      rfl
    have hS : H.IsSetoid (curriedPi H M v1 [] tele
        (fun ρ' => evalExpr H M v1 ρ' (.app (.bvar 2) (.const vNameBoolTrue [])))) := by
      rw [← h1]; exact hIotaT.1
    have hEq : H.sEq (curriedPi H M v1 [] tele
        (fun ρ' => evalExpr H M v1 ρ' (.app (.bvar 2) (.const vNameBoolTrue []))))
        (evalExpr H M v1 [] vBoolIotaTrue.lhs) (evalExpr H M v1 [] vBoolIotaTrue.rhs) := by
      rw [← h1]; exact hIotaT.2
    have hf := (foldApps_sEq_curriedPi hS hEq hTeleRel).2
    rw [h2, h3, foldApps_curriedLam H M v1 hTeleRel, foldApps_curriedLam H M v1 hTeleRel] at hf
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
      List.singleton_append, evalExpr_apps_eq_foldApps, evalExpr, List.map_cons, List.map_nil,
      VLevel.eval, foldApps_cons, foldApps_nil] at hf
    change H.sEq (H.rawApp mot bT) (H.rawApp g bT) H.propTrue at hf
    rw [hMotT, H.sEq_USetoid] at hf
    exact hf.2
  -- `g ∈ car (sPi BoolS (fun b => rawApp mot b))` from `hRecOk`:
  have hgPi : H.IsSetoid (H.sPi BoolS fun b => H.rawApp mot b) ∧
      H.mem g (H.car (H.sPi BoolS fun b => H.rawApp mot b)) := by
    have h1 : evalExpr H M v1 [] vBoolRecType =
        curriedPi H M v1 [] tele (fun ρ' =>
          evalExpr H M v1 ρ' (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))) := by
      rfl
    have hS : H.IsSetoid (curriedPi H M v1 [] tele (fun ρ' =>
        evalExpr H M v1 ρ' (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0))))) := by
      rw [← h1]; exact hRecOk.1
    have hMem : H.mem rec1 (H.car (curriedPi H M v1 [] tele (fun ρ' =>
        evalExpr H M v1 ρ' (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))))) := by
      rw [← h1]; exact hRecOk.2
    have hres := foldApps_sEq_curriedPi hS (hS.sEq_refl hMem) hTeleRel
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
      List.singleton_append, evalExpr, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ] at hres
    exact ⟨hres.1, hres.1.sEq_mem_left hres.2⟩
  have hNotSEq : ¬ H.sEq BoolS bF bT := by
    intro hFT
    have hResp := ((H.mem_car_sPi (H.isSetoid_sPi_iff.mp hgPi.1)).mp hgPi.2).2 bF bT hFT
    rw [hMotF, hAppF, hAppT, H.sEq_USetoid] at hResp
    exact H.propFalse_ne_propTrue hResp.2
  refine ⟨hNotSEq, fun hEq => hNotSEq ?_⟩
  simp only [evalExpr, List.map_nil] at hEq
  dsimp only [bF, bT]
  rw [hEq]
  exact hBoolS.sEq_refl hTrueMem

/-- Under `EnvModel H bud env M`, `VEnvHasBool bud env`, and `HasCanonicalEq H M`,
`@Eq.{1} Bool Bool.false Bool.true` evaluates to `H.propFalse`! -/
theorem evalExpr_eq_bool_false_true_eq_propFalse {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H}
    (hM : EnvModel H bud env M) (hBool : VEnvHasBool bud env) (hCanEq : HasCanonicalEq H M) :
    evalExpr H M (fun _ => 0) [] vEqBoolFalseTrue = H.propFalse := by
  have hBoolU : H.mem (M.val vNameBool []) (H.car (H.USetoid 1 H.inBound_one)) := by
    simpa [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
      (hM.consts_ok vNameBool ⟨0, .sort (.succ .zero)⟩ [] hBool.bool_const rfl hBool.ok_bool).2
  have hFalseMem : H.mem (M.val vNameBoolFalse []) (H.car (M.val vNameBool [])) := by
    simpa [evalExpr] using
      (hM.consts_ok vNameBoolFalse ⟨0, .const vNameBool []⟩ []
        hBool.false_const rfl hBool.ok_false).2
  have hTrueMem : H.mem (M.val vNameBoolTrue []) (H.car (M.val vNameBool [])) := by
    simpa [evalExpr] using
      (hM.consts_ok vNameBoolTrue ⟨0, .const vNameBool []⟩ []
        hBool.true_const rfl hBool.ok_true).2
  have hNe := (evalExpr_bool_false_ne_true hM hBool (fun _ => 0) []).1
  simp only [vEqBoolFalseTrue, VExpr.apps, List.foldl_cons, List.foldl_nil, evalExpr,
    List.map_cons, List.map_nil, VLevel.eval]
  rw [hCanEq 1 H.inBound_one (M.val vNameBool []) (M.val vNameBoolFalse []) (M.val vNameBoolTrue [])
    hBoolU hFalseMem hTrueMem]
  exact dite_eq_right hNe

/-- **Generic Semantic Uninhabitedness of `Eq.{1} Bool Bool.false Bool.true`**:
in ANY `SemHierarchy InBound` and ANY `WFStd3B InBound bud env` environment with `Eq` and `Bool`,
no closed bounded derivation can inhabit `Eq.{1} Bool Bool.false Bool.true`! -/
theorem venv_eq_bool_false_true_uninhabited {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : VEnv}
    (hwf : WFStd3B InBound bud env) (hBool : VEnvHasBool bud env)
    (hEq : (env.constants vNameEq).isSome = true) :
    ¬ ∃ t, HasTypeB InBound bud env 0 (fun _ => 0) [] t vEqBoolFalseTrue := by
  rintro ⟨t, ht⟩
  obtain ⟨hcl, _, M, hM, _, hhooks⟩ := wfStd3B_model_exists H hwf
  have hsd := ht.sound hcl hM .nil
  rw [evalExpr_eq_bool_false_true_eq_propFalse hM hBool (hhooks.1 hEq).1] at hsd
  have hmem := H.isSetoid_propFalse.sEq_mem_left hsd.2.2
  rw [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hmem
  exact H.not_mem_empty _ hmem

/-- **Unconditional `<= std3` Bounded-Universe (`Sort 0 .. Sort 8`) Uninhabitedness of
`Eq.{1} Bool Bool.false Bool.true` (`0` extra hypotheses)**! -/
theorem venv_eq_bool_false_true_uninhabited_bounded {bud : VBudget} {env : VEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env) (hBool : VEnvHasBool bud env)
    (hEq : (env.constants vNameEq).isSome = true) :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] t vEqBoolFalseTrue :=
  venv_eq_bool_false_true_uninhabited boundedHierarchy8 hwf hBool hEq

/-- **Unbounded-Universe (`∀ u`) Uninhabitedness of `Eq.{1} Bool Bool.false Bool.true`
(`<= std3`, parametric over `H : OmegaInaccessible`)**! -/
theorem venv_eq_bool_false_true_uninhabited_unbounded (H : OmegaInaccessible)
    {env : VEnv} (hwf : WFStd3StdHooks env) (hBool : VEnvHasBool VBudget.top env)
    (hEq : (env.constants vNameEq).isSome = true) :
    ¬ ∃ t, env.HasType 0 [] t vEqBoolFalseTrue := by
  rintro ⟨t, ht⟩
  exact venv_eq_bool_false_true_uninhabited H (wfStd3StdHooks_to_wfStd3B_top hwf).2 hBool hEq
    ⟨t, isDefEq_to_isDefEqB_unbounded ht⟩

/-! ## 2. `Nat` $\omega$-Standardness & `Exists` Semantic Soundness -/

/-- Synthesized `Nat.rec` type from `Cert.vNatDecl`. -/
@[expose] def vNatRecType : VExpr :=
  vNatDecl.recTypeExpr 0
    { name := vNameNat
    , indices := []
    , ctors :=
        [ { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] }
        , { name := vNameNatSucc, fields := [.const vNameNat []]
          , fieldSorts := [.succ .zero], indices := [] } ] }

/-- Witness that `(bud, env)` contains standard `Nat`, `Nat.zero`, `Nat.succ`, and `Nat.rec`
at elimination level `0` (`Prop`). -/
structure VEnvHasNat (bud : VBudget) (env : VEnv) : Prop where
  nat_const : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩
  zero_const : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩
  succ_const :
    env.constants vNameNatSucc = some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩
  rec_const : env.constants vNameNat.mkRec = some ⟨1, vNatRecType⟩
  ok_nat : bud.okConst vNameNat []
  ok_zero : bud.okConst vNameNatZero []
  ok_succ : bud.okConst vNameNatSucc []
  ok_rec0 : bud.okConst vNameNat.mkRec [0]

/-- Every standard numeral `trNatLit n` evaluates inside `H.car (M.val vNameNat [])`. -/
theorem evalExpr_trNatLit_mem_nat {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H}
    (hM : EnvModel H bud env M) (hNat : VEnvHasNat bud env)
    (v : Nat → Nat) (ρ : List H.Val) (n : Nat) :
    H.mem (evalExpr H M v ρ (trNatLit n)) (H.car (M.val vNameNat [])) := by
  have hNatS : H.IsSetoid (M.val vNameNat []) :=
    H.isSetoid_of_mem_USetoid (by
      simpa [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
        (hM.consts_ok vNameNat ⟨0, .sort (.succ .zero)⟩ [] hNat.nat_const rfl hNat.ok_nat).2)
  have hZeroMem : H.mem (M.val vNameNatZero []) (H.car (M.val vNameNat [])) := by
    simpa [evalExpr] using
      (hM.consts_ok vNameNatZero ⟨0, .const vNameNat []⟩ [] hNat.zero_const rfl hNat.ok_zero).2
  have hSuccMem : H.mem (M.val vNameNatSucc [])
      (H.car (H.sPi (M.val vNameNat []) fun _ => M.val vNameNat [])) := by
    simpa [evalExpr] using
      (hM.consts_ok vNameNatSucc ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ []
        hNat.succ_const rfl hNat.ok_succ).2
  have hRSucc : H.IsRespFam (M.val vNameNat []) (fun _ => M.val vNameNat []) :=
    ⟨hNatS, fun _ _ => hNatS, fun _ _ _ => rfl⟩
  induction n with
  | zero =>
    simpa [trNatLit, vNatZero, evalExpr] using hZeroMem
  | succ k ih =>
    simp only [trNatLit, vNatSucc, evalExpr, List.map_nil]
    exact (H.mem_rawPi.mp ((H.mem_car_sPi hRSucc).mp hSuccMem).1).2 _ ih

/-- **Semantic $\omega$-Standardness of `Nat` (`nat_omega_standard_of_envModel`)**:
in ANY `EnvModel H bud env M` containing `Nat.rec`, every element `x ∈ H.car (M.val vNameNat [])`
is setoid-equal to a standard numeral `evalExpr H M (fun _ => 0) [] (trNatLit n)`! -/
theorem nat_omega_standard_of_envModel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H}
    (hM : EnvModel H bud env M) (hNat : VEnvHasNat bud env) :
    ∀ x, H.mem x (H.car (M.val vNameNat [])) →
      ∃ n : Nat, H.sEq (M.val vNameNat []) x (evalExpr H M (fun _ => 0) [] (trNatLit n)) := by
  let NatS := M.val vNameNat []
  have hNatS : H.IsSetoid NatS :=
    H.isSetoid_of_mem_USetoid (by
      simpa [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
        (hM.consts_ok vNameNat ⟨0, .sort (.succ .zero)⟩ [] hNat.nat_const rfl hNat.ok_nat).2)
  have hZeroMem : H.mem (M.val vNameNatZero []) (H.car NatS) := by
    simpa [evalExpr] using
      (hM.consts_ok vNameNatZero ⟨0, .const vNameNat []⟩ [] hNat.zero_const rfl hNat.ok_zero).2
  have hSuccMem : H.mem (M.val vNameNatSucc []) (H.car (H.sPi NatS fun _ => NatS)) := by
    simpa [evalExpr] using
      (hM.consts_ok vNameNatSucc ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ []
        hNat.succ_const rfl hNat.ok_succ).2
  have hRSucc : H.IsRespFam NatS (fun _ => NatS) := ⟨hNatS, fun _ _ => hNatS, fun _ _ _ => rfl⟩
  let Std (x : H.Val) : Prop :=
    ∃ n : Nat, H.sEq NatS x (evalExpr H M (fun _ => 0) [] (trNatLit n))
  let Q : H.Val := H.rawLam (H.car NatS) fun x => propOfPred H (Std x)
  have hRQ : H.IsRespFam NatS (fun _ => H.USetoid 0 H.inBound_zero) :=
    ⟨hNatS, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
  have hQMem : H.mem Q (H.car (H.sPi NatS fun _ => H.USetoid 0 H.inBound_zero)) := by
    apply H.sLam_mem_sPi hRQ
    intro x y hxy
    rw [H.sEq_USetoid]
    refine ⟨H.mem_USetoid_zero.mpr (propOfPred_mem_propSet H _), ?_⟩
    have hiff : Std x ↔ Std y :=
      ⟨fun ⟨n, hn⟩ => ⟨n, hNatS.sEq_trans (hNatS.sEq_symm hxy) hn⟩,
       fun ⟨n, hn⟩ => ⟨n, hNatS.sEq_trans hxy hn⟩⟩
    by_cases hx : Std x
    · rw [propOfPred_pos H hx, propOfPred_pos H (hiff.mp hx)]
    · rw [propOfPred_neg H hx, propOfPred_neg H (fun hy => hx (hiff.mpr hy))]
  have hQ0 : H.rawApp Q (M.val vNameNatZero []) = H.propTrue := by
    rw [H.rawApp_rawLam hZeroMem]
    exact propOfPred_pos H ⟨0, hNatS.sEq_refl hZeroMem⟩
  have hEmptyPT : H.mem H.empty (H.car H.propTrue) := by
    rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]
  have hStepFam : H.IsRespFam NatS
      (fun n => H.sPi (H.rawApp Q n) fun _ => H.rawApp Q (H.rawApp (M.val vNameNatSucc []) n)) := by
    refine ⟨hNatS, fun n hn => ?_, fun n1 n2 hn12 => ?_⟩
    · have hQn : H.rawApp Q n = propOfPred H (Std n) := H.rawApp_rawLam hn
      have hSn : H.mem (H.rawApp (M.val vNameNatSucc []) n) (H.car NatS) :=
        (H.mem_rawPi.mp ((H.mem_car_sPi hRSucc).mp hSuccMem).1).2 n hn
      have hQSn : H.rawApp Q (H.rawApp (M.val vNameNatSucc []) n) =
          propOfPred H (Std (H.rawApp (M.val vNameNatSucc []) n)) := H.rawApp_rawLam hSn
      exact H.isSetoid_sPi_of_resp ⟨hQn ▸ H.prop_isSetoid (propOfPred_mem_propSet H _),
        fun _ _ => hQSn ▸ H.prop_isSetoid (propOfPred_mem_propSet H _), fun _ _ _ => rfl⟩
    · have hQnEq : H.rawApp Q n1 = H.rawApp Q n2 :=
        (H.sEq_USetoid.mp (((H.mem_car_sPi hRQ).mp hQMem).2 n1 n2 hn12)).2
      have hSn12 : H.sEq NatS (H.rawApp (M.val vNameNatSucc []) n1)
          (H.rawApp (M.val vNameNatSucc []) n2) :=
        ((H.mem_car_sPi hRSucc).mp hSuccMem).2 n1 n2 hn12
      have hQSnEq : H.rawApp Q (H.rawApp (M.val vNameNatSucc []) n1) =
          H.rawApp Q (H.rawApp (M.val vNameNatSucc []) n2) :=
        (H.sEq_USetoid.mp (((H.mem_car_sPi hRQ).mp hQMem).2 _ _ hSn12)).2
      exact H.sPi_congr hQnEq fun _ _ => hQSnEq
  let stepFn : H.Val :=
    H.rawLam (H.car NatS) fun n => H.rawLam (H.car (H.rawApp Q n)) fun _ => H.empty
  have hStepMem : H.mem stepFn (H.car (H.sPi NatS fun n =>
      H.sPi (H.rawApp Q n) fun _ => H.rawApp Q (H.rawApp (M.val vNameNatSucc []) n))) := by
    apply H.sLam_mem_sPi hStepFam
    intro n1 n2 hn12
    have hn1 := hNatS.sEq_mem_left hn12
    have hQn1 : H.rawApp Q n1 = propOfPred H (Std n1) := H.rawApp_rawLam hn1
    have hSn1 : H.mem (H.rawApp (M.val vNameNatSucc []) n1) (H.car NatS) :=
      (H.mem_rawPi.mp ((H.mem_car_sPi hRSucc).mp hSuccMem).1).2 n1 hn1
    have hQSn1 : H.rawApp Q (H.rawApp (M.val vNameNatSucc []) n1) =
        propOfPred H (Std (H.rawApp (M.val vNameNatSucc []) n1)) := H.rawApp_rawLam hSn1
    have hInnerR : H.IsRespFam (H.rawApp Q n1)
        (fun _ => H.rawApp Q (H.rawApp (M.val vNameNatSucc []) n1)) :=
      ⟨hQn1 ▸ H.prop_isSetoid (propOfPred_mem_propSet H _),
       fun _ _ => hQSn1 ▸ H.prop_isSetoid (propOfPred_mem_propSet H _),
       fun _ _ _ => rfl⟩
    have hQnEq : H.rawApp Q n1 = H.rawApp Q n2 :=
      (H.sEq_USetoid.mp (((H.mem_car_sPi hRQ).mp hQMem).2 n1 n2 hn12)).2
    rw [← hQnEq]
    apply H.sLam_sEq_sPi hInnerR
    intro h1 _ hh12
    have hh1m := hInnerR.1.sEq_mem_left hh12
    have hStd1 : Std n1 := by
      by_cases h : Std n1
      · exact h
      · rw [hQn1, propOfPred_neg H h, SemHierarchy.propFalse, SemHierarchy.sDisc,
          H.car_mkSetoid] at hh1m
        exact False.elim (H.not_mem_empty _ hh1m)
    obtain ⟨k, hk⟩ := hStd1
    have hStdS : Std (H.rawApp (M.val vNameNatSucc []) n1) :=
      ⟨k + 1, by
        simpa [trNatLit, vNatSucc, evalExpr] using
          ((H.mem_car_sPi hRSucc).mp hSuccMem).2 _ _ hk⟩
    rw [hQSn1, propOfPred_pos H hStdS]
    exact H.isSetoid_propTrue.sEq_refl hEmptyPT
  let v0 : Nat → Nat := fun i => ([0] : List Nat).getD i 0
  have hRecOk := hM.consts_ok vNameNat.mkRec ⟨1, vNatRecType⟩ [0] hNat.rec_const rfl hNat.ok_rec0
  let tele : List VExpr :=
    [ .forallE (.const vNameNat []) (.sort (.param 0))
    , .app (.bvar 0) (.const vNameNatZero [])
    , .forallE (.const vNameNat [])
        (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))) ]
  have hRecTyEq : evalExpr H M v0 [] vNatRecType =
      curriedPi H M v0 [] tele (fun ρ' =>
        evalExpr H M v0 ρ' (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))) := by
    have hRecDef : vNatRecType =
        VExpr.foralls tele (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))) := by
      let natSuccCtor : VInductCtor :=
        { name := vNameNatSucc, fields := [.const vNameNat []],
          fieldSorts := [.succ .zero], indices := [] }
      have hRf1 : vNatDecl.recFieldsOf natSuccCtor = [(0, [], 0, [])] := by
        simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
          VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
          VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
          VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
          VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl,
          natSuccCtor]
      have hMinorBase1 : vNatDecl.minorBase 0 natSuccCtor =
          .forallE (.const vNameNat [])
            (.forallE (.app (.bvar 1) (.bvar 0))
              (.app (.bvar 2) (.app (.const vNameNatSucc []) (.bvar 1)))) := by
        unfold VInductDecl.minorBase
        rw [hRf1]
        rfl
      have hMinor : vNatDecl.minorTele =
          [vNatDecl.minorBase 0
            { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] },
           (vNatDecl.minorBase 0 natSuccCtor).liftN 1 0] := rfl
      unfold vNatRecType VInductDecl.recTypeExpr
      rw [hMinor, hMinorBase1]
      rfl
    rw [hRecDef, evalExpr_foralls]
  have hTeleRel : TeleRel H M v0 [] [] tele [Q, H.empty, stepFn] [Q, H.empty, stepFn] := by
    refine .cons rfl ?_ ?_ (.cons rfl ?_ ?_ (.cons rfl ?_ ?_ .nil))
    · simp only [evalExpr, VLevel.eval, v0, List.getD_cons_zero,
        evalSort_inBound H H.inBound_zero, List.map_nil]
      exact H.isSetoid_sPi_of_resp hRQ
    · simp only [evalExpr, VLevel.eval, v0, List.getD_cons_zero,
        evalSort_inBound H H.inBound_zero, List.map_nil]
      exact (H.isSetoid_sPi_of_resp hRQ).sEq_refl hQMem
    · simp only [evalExpr, List.getD_cons_zero, List.map_nil]
      change H.IsSetoid (H.rawApp Q (M.val vNameNatZero []))
      rw [hQ0]; exact H.isSetoid_propTrue
    · simp only [evalExpr, List.getD_cons_zero, List.map_nil]
      change H.sEq (H.rawApp Q (M.val vNameNatZero [])) H.empty H.empty
      rw [hQ0]; exact H.isSetoid_propTrue.sEq_refl hEmptyPT
    · simp only [evalExpr, List.getD_cons_zero, List.getD_cons_succ, List.map_nil]
      exact H.isSetoid_sPi_of_resp hStepFam
    · simp only [evalExpr, List.getD_cons_zero, List.getD_cons_succ, List.map_nil]
      exact (H.isSetoid_sPi_of_resp hStepFam).sEq_refl hStepMem
  have hS : H.IsSetoid (curriedPi H M v0 [] tele (fun ρ' =>
      evalExpr H M v0 ρ' (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) := by
    rw [← hRecTyEq]; exact hRecOk.1
  have hMem : H.mem (M.val vNameNat.mkRec [0]) (H.car (curriedPi H M v0 [] tele (fun ρ' =>
      evalExpr H M v0 ρ' (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))))) := by
    rw [← hRecTyEq]; exact hRecOk.2
  have hres := foldApps_sEq_curriedPi hS (hS.sEq_refl hMem) hTeleRel
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
    List.singleton_append, evalExpr, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ] at hres
  intro x hx
  have hAppMem : H.mem (H.rawApp (foldApps H (M.val vNameNat.mkRec [0]) [Q, H.empty, stepFn]) x)
      (H.car (H.rawApp Q x)) :=
    (H.mem_rawPi.mp ((H.mem_car_sPi (H.isSetoid_sPi_iff.mp hres.1)).mp
      (hres.1.sEq_mem_left hres.2)).1).2 x hx
  by_cases hStd : Std x
  · exact hStd
  · rw [H.rawApp_rawLam hx, propOfPred_neg H hStd, SemHierarchy.propFalse, SemHierarchy.sDisc,
      H.car_mkSetoid] at hAppMem
    exact False.elim (H.not_mem_empty _ hAppMem)

/-- Canonical `VName` for Lean 4 `Exists` and `Exists.intro`. -/
@[expose] def vNameExists : VName := VName.mkStr1 "Exists"
@[expose] def vNameExistsIntro : VName := VName.mkStr2 "Exists" "intro"

/-- Canonical Lean 4 `Exists.{u} {α : Sort u} (p : α → Prop) : Prop` inductive declaration
(Prop-only elimination: `largeElim = false`, `isK = false`). -/
@[expose] def vExistsDecl : VInductDecl :=
  { uvars := 1
  , params := [.sort (.param 0), .forallE (.bvar 0) (.sort .zero)]
  , level := .zero
  , largeElim := false
  , isK := false
  , types :=
      [ { name := vNameExists
        , indices := []
        , ctors :=
            [ { name := vNameExistsIntro
              , fields := [.bvar 1, .app (.bvar 1) (.bvar 0)]
              , fieldSorts := [.param 0, .zero]
              , indices := [] } ] } ] }

/-- Synthesized `Exists.rec` type from `vExistsDecl` (eliminating into `Prop`). -/
@[expose] def vExistsRecType : VExpr :=
  vExistsDecl.recTypeExpr 0
    { name := vNameExists
    , indices := []
    , ctors :=
        [ { name := vNameExistsIntro
          , fields := [.bvar 1, .app (.bvar 1) (.bvar 0)]
          , fieldSorts := [.param 0, .zero]
          , indices := [] } ] }

/-- Witness that `(bud, env)` contains standard `Exists` and `Exists.rec` at universe `1`
(`α : Type 0`). -/
structure VEnvHasExists (bud : VBudget) (env : VEnv) : Prop where
  exists_const :
    env.constants vNameExists =
      some ⟨1, .forallE (.sort (.param 0))
        (.forallE (.forallE (.bvar 0) (.sort .zero)) (.sort .zero))⟩
  rec_const : env.constants vNameExists.mkRec = some ⟨1, vExistsRecType⟩
  ok_exists1 : bud.okConst vNameExists [1]
  ok_rec1 : bud.okConst vNameExists.mkRec [1]

/-- **Semantic `Exists.{1} Nat` Soundness (`venv_exists_nat_uninhabited_of_all_propFalse`)**:
in ANY `EnvModel H bud env M` with `VEnvHasNat` and `VEnvHasExists`, if `P : Nat → Prop`
evaluates to `H.propFalse` at every standard numeral `trNatLit n`, then `Exists.{1} Nat P` is
semantically empty! -/
theorem venv_exists_nat_uninhabited_of_all_propFalse {InBound : Nat → Prop}
    {H : SemHierarchy InBound} {bud : VBudget} {env : VEnv} {M : ConstInterp H}
    (hM : EnvModel H bud env M) (hNat : VEnvHasNat bud env) (hEx : VEnvHasExists bud env)
    {P : H.Val}
    (hPMem : H.mem P (H.car (H.sPi (M.val vNameNat []) fun _ => H.USetoid 0 H.inBound_zero)))
    (hAllFalse : ∀ n : Nat,
      H.rawApp P (evalExpr H M (fun _ => 0) [] (trNatLit n)) = H.propFalse) :
    ¬ ∃ w, H.mem w (H.car (H.rawApp (H.rawApp (M.val vNameExists [1]) (M.val vNameNat [])) P)) := by
  rintro ⟨w, hw⟩
  let NatS := M.val vNameNat []
  have hNatU : H.mem NatS (H.car (H.USetoid 1 H.inBound_one)) := by
    simpa [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
      (hM.consts_ok vNameNat ⟨0, .sort (.succ .zero)⟩ [] hNat.nat_const rfl hNat.ok_nat).2
  have hNatS : H.IsSetoid NatS := H.isSetoid_of_mem_USetoid hNatU
  have hRP : H.IsRespFam NatS (fun _ => H.USetoid 0 H.inBound_zero) :=
    ⟨hNatS, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
  have hAllXFalse : ∀ x, H.mem x (H.car NatS) → H.rawApp P x = H.propFalse := by
    intro x hx
    obtain ⟨n, hxn⟩ := nat_omega_standard_of_envModel hM hNat x hx
    have hEq := (H.sEq_USetoid.mp (((H.mem_car_sPi hRP).mp hPMem).2 _ _ hxn)).2
    exact hEq.trans (hAllFalse n)
  let ExS := H.rawApp (H.rawApp (M.val vNameExists [1]) NatS) P
  have hExOk := hM.consts_ok vNameExists
    ⟨1, .forallE (.sort (.param 0)) (.forallE (.forallE (.bvar 0) (.sort .zero)) (.sort .zero))⟩
    [1] hEx.exists_const rfl hEx.ok_exists1
  have hExS : H.IsSetoid ExS := by
    let v1 : Nat → Nat := fun i => ([1] : List Nat).getD i 0
    have h1 : H.IsRespFam (H.USetoid 1 H.inBound_one)
        (fun A => H.sPi (H.sPi A fun _ => H.USetoid 0 H.inBound_zero)
          fun _ => H.USetoid 0 H.inBound_zero) := by
      have hS0 := hExOk.1
      simp only [evalExpr, VLevel.eval, List.getD_cons_zero,
        evalSort_inBound H H.inBound_one, evalSort_inBound H H.inBound_zero] at hS0
      exact H.isSetoid_sPi_iff.mp hS0
    have hExMem1 : H.mem (M.val vNameExists [1])
        (H.car (H.sPi (H.USetoid 1 H.inBound_one) fun A =>
          H.sPi (H.sPi A fun _ => H.USetoid 0 H.inBound_zero)
            fun _ => H.USetoid 0 H.inBound_zero)) := by
      simpa [evalExpr, VLevel.eval, List.getD_cons_zero,
        evalSort_inBound H H.inBound_one, evalSort_inBound H H.inBound_zero] using hExOk.2
    have hExA := (H.mem_rawPi.mp ((H.mem_car_sPi h1).mp hExMem1).1).2 NatS hNatU
    have h2 : H.IsRespFam (H.sPi NatS fun _ => H.USetoid 0 H.inBound_zero)
        (fun _ => H.USetoid 0 H.inBound_zero) :=
      ⟨H.isSetoid_sPi_of_resp hRP, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
    have hExP := (H.mem_rawPi.mp ((H.mem_car_sPi h2).mp hExA).1).2 P hPMem
    exact H.isSetoid_of_mem_USetoid hExP
  let mot : H.Val := H.rawLam (H.car ExS) fun _ => H.propFalse
  have hRMot : H.IsRespFam ExS (fun _ => H.USetoid 0 H.inBound_zero) :=
    ⟨hExS, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
  have hMotMem : H.mem mot (H.car (H.sPi ExS fun _ => H.USetoid 0 H.inBound_zero)) := by
    apply H.sLam_mem_sPi hRMot
    intro _ _ _
    exact H.sEq_USetoid.mpr ⟨H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inl rfl)), rfl⟩
  let minor : H.Val :=
    H.rawLam (H.car NatS) fun x => H.rawLam (H.car (H.rawApp P x)) fun _ => H.empty
  let v1 : Nat → Nat := fun i => ([1] : List Nat).getD i 0
  have hv10 : v1 0 = 1 := rfl
  let tele : List VExpr :=
    [ .sort (.param 0)
    , .forallE (.bvar 0) (.sort .zero)
    , .forallE (VExpr.apps (.const vNameExists [.param 0]) [.bvar 1, .bvar 0]) (.sort .zero)
    , .forallE (.bvar 2)
        (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 2)
            (VExpr.apps (.const vNameExistsIntro [.param 0])
              [.bvar 4, .bvar 3, .bvar 1, .bvar 0]))) ]
  have hRecTyEq : evalExpr H M v1 [] vExistsRecType =
      curriedPi H M v1 [] tele (fun ρ' =>
        evalExpr H M v1 ρ'
          (.forallE (VExpr.apps (.const vNameExists [.param 0]) [.bvar 3, .bvar 2])
            (.app (.bvar 2) (.bvar 0)))) := by
    have hRecDef : vExistsRecType =
        VExpr.foralls tele
          (.forallE (VExpr.apps (.const vNameExists [.param 0]) [.bvar 3, .bvar 2])
            (.app (.bvar 2) (.bvar 0))) := by
      rfl
    rw [hRecDef, evalExpr_foralls]
  have hMinorFam : H.IsRespFam NatS (fun x =>
      H.sPi (H.rawApp P x) fun hx =>
        H.rawApp mot (H.rawApp (H.rawApp (H.rawApp (H.rawApp (M.val vNameExistsIntro [1])
          NatS) P) x) hx)) := by
    refine ⟨hNatS, fun x hx => ?_, fun x1 x2 hx12 => ?_⟩
    · have hPx := hAllXFalse x hx
      refine H.isSetoid_sPi_of_resp
        ⟨hPx ▸ H.isSetoid_propFalse, fun z hz => ?_, fun z1 _ hz12 => ?_⟩
      · rw [hPx, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hz
        exact False.elim (H.not_mem_empty _ hz)
      · have hz1 := (hPx ▸ H.isSetoid_propFalse).sEq_mem_left hz12
        rw [hPx, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hz1
        exact False.elim (H.not_mem_empty _ hz1)
    · have hPx1 := hAllXFalse x1 (hNatS.sEq_mem_left hx12)
      have hPx2 := hAllXFalse x2 (hNatS.sEq_mem_right hx12)
      apply H.sPi_congr (hPx1.trans hPx2.symm)
      intro z hz
      rw [hPx1, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hz
      exact False.elim (H.not_mem_empty _ hz)
  have hMinorMem : H.mem minor (H.car (H.sPi NatS fun x =>
      H.sPi (H.rawApp P x) fun hx =>
        H.rawApp mot (H.rawApp (H.rawApp (H.rawApp (H.rawApp (M.val vNameExistsIntro [1])
          NatS) P) x) hx))) := by
    apply H.sLam_mem_sPi hMinorFam
    intro x1 x2 hx12
    have hPx1 := hAllXFalse x1 (hNatS.sEq_mem_left hx12)
    have hPx2 := hAllXFalse x2 (hNatS.sEq_mem_right hx12)
    have hInnerR : H.IsRespFam (H.rawApp P x1) (fun hx =>
        H.rawApp mot (H.rawApp (H.rawApp (H.rawApp (H.rawApp (M.val vNameExistsIntro [1])
          NatS) P) x1) hx)) :=
      ⟨hPx1 ▸ H.isSetoid_propFalse,
       fun z hz => by
         rw [hPx1, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hz
         exact False.elim (H.not_mem_empty _ hz),
       fun z1 _ hz12 => by
         have hz1 := (hPx1 ▸ H.isSetoid_propFalse).sEq_mem_left hz12
         rw [hPx1, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hz1
         exact False.elim (H.not_mem_empty _ hz1)⟩
    rw [hPx2, ← hPx1]
    apply H.sLam_sEq_sPi hInnerR
    intro z1 _ hz12
    have hz1 := (hPx1 ▸ H.isSetoid_propFalse).sEq_mem_left hz12
    rw [hPx1, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hz1
    exact False.elim (H.not_mem_empty _ hz1)
  have hTeleRel : TeleRel H M v1 [] [] tele [NatS, P, mot, minor] [NatS, P, mot, minor] := by
    refine .cons rfl ?_ ?_ (.cons rfl ?_ ?_ (.cons rfl ?_ ?_ (.cons rfl ?_ ?_ .nil)))
    · simp only [evalExpr, VLevel.eval, hv10, evalSort_inBound H H.inBound_one]
      exact H.isSetoid_USetoid 1 H.inBound_one
    · simp only [evalExpr, VLevel.eval, hv10, evalSort_inBound H H.inBound_one]
      exact H.sEq_USetoid.mpr ⟨hNatU, rfl⟩
    · simp only [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero, List.getD_cons_zero]
      exact H.isSetoid_sPi_of_resp hRP
    · simp only [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero, List.getD_cons_zero]
      exact (H.isSetoid_sPi_of_resp hRP).sEq_refl hPMem
    · simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalExpr, VLevel.eval, hv10,
        List.map_cons, List.map_nil, evalSort_inBound H H.inBound_zero,
        List.getD_cons_zero, List.getD_cons_succ]
      exact H.isSetoid_sPi_of_resp hRMot
    · simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalExpr, VLevel.eval, hv10,
        List.map_cons, List.map_nil, evalSort_inBound H H.inBound_zero,
        List.getD_cons_zero, List.getD_cons_succ]
      exact (H.isSetoid_sPi_of_resp hRMot).sEq_refl hMotMem
    · simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalExpr, VLevel.eval, hv10,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      exact H.isSetoid_sPi_of_resp hMinorFam
    · simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalExpr, VLevel.eval, hv10,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      exact (H.isSetoid_sPi_of_resp hMinorFam).sEq_refl hMinorMem
  have hRecOk := hM.consts_ok vNameExists.mkRec ⟨1, vExistsRecType⟩ [1]
    hEx.rec_const rfl hEx.ok_rec1
  have hS : H.IsSetoid (curriedPi H M v1 [] tele (fun ρ' =>
      evalExpr H M v1 ρ'
        (.forallE (VExpr.apps (.const vNameExists [.param 0]) [.bvar 3, .bvar 2])
          (.app (.bvar 2) (.bvar 0))))) := by
    rw [← hRecTyEq]; exact hRecOk.1
  have hMem : H.mem (M.val vNameExists.mkRec [1]) (H.car (curriedPi H M v1 [] tele (fun ρ' =>
      evalExpr H M v1 ρ'
        (.forallE (VExpr.apps (.const vNameExists [.param 0]) [.bvar 3, .bvar 2])
          (.app (.bvar 2) (.bvar 0)))))) := by
    rw [← hRecTyEq]; exact hRecOk.2
  have hres := foldApps_sEq_curriedPi hS (hS.sEq_refl hMem) hTeleRel
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    VExpr.apps, List.foldl_cons, List.foldl_nil, evalExpr, List.map_cons, List.map_nil,
    VLevel.eval, hv10, List.getD_cons_zero, List.getD_cons_succ] at hres
  have hOut := (H.mem_rawPi.mp ((H.mem_car_sPi (H.isSetoid_sPi_iff.mp hres.1)).mp
    (hres.1.sEq_mem_left hres.2)).1).2 w hw
  rw [H.rawApp_rawLam hw, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hOut
  exact H.not_mem_empty _ hOut

end

/-! ## `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 addInductInterp_bool_false_ne_true
#assert_std3 evalExpr_bool_false_ne_true
#assert_std3 evalExpr_eq_bool_false_true_eq_propFalse
#assert_std3 venv_eq_bool_false_true_uninhabited
#assert_std3 venv_eq_bool_false_true_uninhabited_bounded
#assert_std3 venv_eq_bool_false_true_uninhabited_unbounded
#assert_std3 evalExpr_trNatLit_mem_nat
#assert_std3 nat_omega_standard_of_envModel
#assert_std3 venv_exists_nat_uninhabited_of_all_propFalse

end LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
