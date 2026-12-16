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

/-! ## 3. Structural `IsDefEqB` Metatheory (`liftN`, `weaken`, `subst`, `substClosed`) -/

theorem IsDefEqB.refl_l {InBound : Nat → Prop} {bud : VBudget} {env : VEnv} {U : Nat}
    {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 A) :
    HasTypeB InBound bud env U v Γ e1 A :=
  .trans h (.symm h)

theorem IsDefEqB.refl_r {InBound : Nat → Prop} {bud : VBudget} {env : VEnv} {U : Nat}
    {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 A) :
    HasTypeB InBound bud env U v Γ e2 A :=
  .trans (.symm h) h

theorem IsDefEqB.liftN {InBound : Nat → Prop} {bud : VBudget} {env : VEnv} {U k n : Nat}
    {v : Nat → Nat} {Γ Γ' : List VExpr} {e1 e2 A : VExpr}
    (hcl : env.Closed) (hl : CtxLift k n Γ Γ')
    (h : IsDefEqB InBound bud env U v Γ e1 e2 A) :
    IsDefEqB InBound bud env U v Γ' (e1.liftN n k) (e2.liftN n k) (A.liftN n k) := by
  induction h generalizing k Γ' with
  | bvar hv =>
    simp only [VExpr.liftN]
    have hlu := hl.lookup hv
    split
    · next hki => simp only [hki, ↓reduceIte] at hlu; exact .bvar hlu
    · next hki => simp only [hki, ↓reduceIte] at hlu; exact .bvar hlu
  | symm _ ih => exact .symm (ih hl)
  | trans _ _ ih1 ih2 => exact .trans (ih1 hl) (ih2 hl)
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | @constDF _ c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq hok =>
    have hcl0 : (ci.type.instL ls1).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL (hcl.1 c ci hc).2)
    simp only [VExpr.liftN, VExpr.liftN_closed hcl0]
    exact .constDF hc hl1 hl2 hw1 hw2 heq hok
  | appDF _ _ ihf iha =>
    simp only [VExpr.liftN]
    rw [VExpr.liftN_inst_le _ _ n 0 k (Nat.zero_le k), Nat.sub_zero]
    exact .appDF (ihf hl) (iha hl)
  | lamDF hB _ _ ihA ihb =>
    simp only [VExpr.liftN]
    exact .lamDF hB (ihA hl) (ihb (.succ hl))
  | forallEDF hB1 hB2 _ _ ihA ihB =>
    simp only [VExpr.liftN]
    exact .forallEDF hB1 hB2 (ihA hl) (ihB (.succ hl))
  | defeq hB _ _ ihAB ihe => exact .defeq hB (ihAB hl) (ihe hl)
  | beta hB _ _ _ ihA ihb iha =>
    simp only [VExpr.liftN]
    rw [VExpr.liftN_inst_le _ _ n 0 k (Nat.zero_le k),
      VExpr.liftN_inst_le _ _ n 0 k (Nat.zero_le k), Nat.sub_zero]
    exact .beta hB (ihA hl) (ihb (.succ hl)) (iha hl)
  | @eta Γ0 f A0 B0 u hB _ _ ihf ihA =>
    simp only [VExpr.liftN]
    have h0 : ¬ (k + 1 ≤ 0) := Nat.not_succ_le_zero k
    simp only [h0, ↓reduceIte]
    rw [VExpr.liftN_liftN_comm f 1 n 0 k (Nat.zero_le k)]
    exact .eta hB (ihf hl) (ihA hl)
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel (ihp hl) (ih1 hl) (ih2 hl)
  | @extra _ df ls hdf hlen hwf hok =>
    have hclD := hcl.2 df hdf
    have hlC : (df.lhs.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.1.2)
    have hrC : (df.rhs.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.2.1.2)
    have htC : (df.type.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.2.2.2)
    rw [VExpr.liftN_closed hlC, VExpr.liftN_closed hrC, VExpr.liftN_closed htC]
    exact .extra hdf hlen hwf hok

theorem IsDefEqB.weaken {InBound : Nat → Prop} {bud : VBudget} {env : VEnv} {U : Nat}
    {v : Nat → Nat} {Γ : List VExpr} {B e1 e2 A : VExpr}
    (hcl : env.Closed) (h : IsDefEqB InBound bud env U v Γ e1 e2 A) :
    IsDefEqB InBound bud env U v (B :: Γ) (e1.liftN 1 0) (e2.liftN 1 0) (A.liftN 1 0) :=
  IsDefEqB.liftN hcl (CtxLift.zero (Δ := [B]) rfl) h

theorem IsDefEqB.weakenN {InBound : Nat → Prop} {bud : VBudget} {env : VEnv} {U : Nat}
    {v : Nat → Nat} {Γ Δ : List VExpr} {e1 e2 A : VExpr}
    (hcl : env.Closed) (h : IsDefEqB InBound bud env U v Γ e1 e2 A) :
    IsDefEqB InBound bud env U v (Δ ++ Γ)
      (e1.liftN Δ.length 0) (e2.liftN Δ.length 0) (A.liftN Δ.length 0) :=
  IsDefEqB.liftN hcl (CtxLift.zero rfl) h

/-- Bounded context substitution relation `CtxSubstB`. -/
inductive CtxSubstB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv) (U : Nat)
    (v : Nat → Nat) (e0 A0 : VExpr) : Nat → List VExpr → List VExpr → Prop where
  | zero {Γ : List VExpr} :
      HasTypeB InBound bud env U v Γ e0 A0 →
      CtxSubstB InBound bud env U v e0 A0 0 (A0 :: Γ) Γ
  | succ {k : Nat} {Γ Γ' : List VExpr} {A : VExpr} :
      CtxSubstB InBound bud env U v e0 A0 k Γ Γ' →
      CtxSubstB InBound bud env U v e0 A0 (k + 1) (A :: Γ) (A.inst e0 k :: Γ')

private theorem substB_bvar {InBound : Nat → Prop} {bud : VBudget} {env : VEnv} {U k i : Nat}
    {v : Nat → Nat} {e0 A0 T : VExpr} {Γ Γ' : List VExpr}
    (hcl : env.Closed) (hs : CtxSubstB InBound bud env U v e0 A0 k Γ Γ') (hv : VLookup Γ i T) :
    HasTypeB InBound bud env U v Γ' ((VExpr.bvar i).inst e0 k) (T.inst e0 k) := by
  induction hs generalizing i T with
  | zero he0 =>
    cases hv with
    | zero =>
      simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero, VExpr.inst_liftN]
      exact he0
    | @succ _ _ _ j hv' =>
      have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
      simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, hne, Nat.add_sub_cancel, VExpr.inst_liftN]
      exact .bvar hv'
  | @succ k' _ _ A _ ih =>
    cases hv with
    | zero =>
      simp only [VExpr.inst, Nat.zero_lt_succ, ↓reduceIte]
      rw [← VExpr.liftN_inst_ge A e0 1 0 k' (Nat.zero_le k')]
      exact .bvar .zero
    | @succ _ _ B j hv' =>
      have hw := IsDefEqB.weaken (B := A.inst e0 k') hcl (ih hv')
      rw [VExpr.liftN_inst_ge (.bvar j) e0 1 0 k' (Nat.zero_le k'),
        VExpr.liftN_inst_ge B e0 1 0 k' (Nat.zero_le k')] at hw
      simp only [VExpr.liftN, Nat.zero_le, ↓reduceIte] at hw
      exact hw

theorem IsDefEqB.subst {InBound : Nat → Prop} {bud : VBudget} {env : VEnv} {U k : Nat}
    {v : Nat → Nat} {e0 A0 e1 e2 A : VExpr} {Γ Γ' : List VExpr}
    (hcl : env.Closed) (hs : CtxSubstB InBound bud env U v e0 A0 k Γ Γ')
    (h : IsDefEqB InBound bud env U v Γ e1 e2 A) :
    IsDefEqB InBound bud env U v Γ' (e1.inst e0 k) (e2.inst e0 k) (A.inst e0 k) := by
  induction h generalizing k Γ' with
  | bvar hv => exact substB_bvar hcl hs hv
  | symm _ ih => exact .symm (ih hs)
  | trans _ _ ih1 ih2 => exact .trans (ih1 hs) (ih2 hs)
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | @constDF _ c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq hok =>
    have hcl0 : (ci.type.instL ls1).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL (hcl.1 c ci hc).2)
    simp only [VExpr.inst, VExpr.inst_closed hcl0]
    exact .constDF hc hl1 hl2 hw1 hw2 heq hok
  | appDF _ _ ihf iha =>
    simp only [VExpr.inst]
    rw [VExpr.inst_inst _ _ e0 0 k (Nat.zero_le k), Nat.sub_zero]
    exact .appDF (ihf hs) (iha hs)
  | lamDF hB _ _ ihA ihb =>
    simp only [VExpr.inst]
    exact .lamDF hB (ihA hs) (ihb (.succ hs))
  | forallEDF hB1 hB2 _ _ ihA ihB =>
    simp only [VExpr.inst]
    exact .forallEDF hB1 hB2 (ihA hs) (ihB (.succ hs))
  | defeq hB _ _ ihAB ihe => exact .defeq hB (ihAB hs) (ihe hs)
  | beta hB _ _ _ ihA ihb iha =>
    simp only [VExpr.inst]
    rw [VExpr.inst_inst _ _ e0 0 k (Nat.zero_le k), VExpr.inst_inst _ _ e0 0 k (Nat.zero_le k),
      Nat.sub_zero]
    exact .beta hB (ihA hs) (ihb (.succ hs)) (iha hs)
  | @eta Γ0 f A1 B1 u hB _ _ ihf ihA =>
    simp only [VExpr.inst, Nat.zero_lt_succ, ↓reduceIte]
    rw [← VExpr.liftN_inst_ge f e0 1 0 k (Nat.zero_le k)]
    exact .eta hB (ihf hs) (ihA hs)
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel (ihp hs) (ih1 hs) (ih2 hs)
  | @extra _ df ls hdf hlen hwf hok =>
    have hclD := hcl.2 df hdf
    have hlC : (df.lhs.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.1.2)
    have hrC : (df.rhs.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.2.1.2)
    have htC : (df.type.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.2.2.2)
    rw [VExpr.inst_closed hlC, VExpr.inst_closed hrC, VExpr.inst_closed htC]
    exact .extra hdf hlen hwf hok

theorem IsDefEqB.subst0 {InBound : Nat → Prop} {bud : VBudget} {env : VEnv} {U : Nat}
    {v : Nat → Nat} {e0 A0 e1 e2 A : VExpr} {Γ : List VExpr}
    (hcl : env.Closed)
    (ha : HasTypeB InBound bud env U v Γ e0 A0)
    (h : IsDefEqB InBound bud env U v (A0 :: Γ) e1 e2 A) :
    IsDefEqB InBound bud env U v Γ (e1.inst e0 0) (e2.inst e0 0) (A.inst e0 0) :=
  IsDefEqB.subst hcl (.zero ha) h

/-- Peel a single lambda layer from a definitional equality between two lambdas via `beta`. -/
theorem IsDefEqB.app_lam_congr {InBound : Nat → Prop} {bud : VBudget} {env : VEnv} {U : Nat}
    {v : Nat → Nat} {Γ : List VExpr} {A b1 b2 a B : VExpr} {u : VLevel}
    (hu : InBound (u.eval v))
    (hEq : IsDefEqB InBound bud env U v Γ (.lam A b1) (.lam A b2) (.forallE A B))
    (hA : HasTypeB InBound bud env U v Γ A (.sort u))
    (hb1 : HasTypeB InBound bud env U v (A :: Γ) b1 B)
    (hb2 : HasTypeB InBound bud env U v (A :: Γ) b2 B)
    (ha : HasTypeB InBound bud env U v Γ a A) :
    IsDefEqB InBound bud env U v Γ (b1.inst a 0) (b2.inst a 0) (B.inst a 0) :=
  .trans (.symm (.beta hu hA hb1 ha)) (.trans (.appDF hEq ha) (.beta hu hA hb2 ha))

/-- Parallel substitution of closed expressions `σ` above de Bruijn cutoff `k`. -/
@[expose] def substClosed (σ : List VExpr) (k : Nat) : VExpr → VExpr
  | .bvar i => if i < k then .bvar i else σ.getD (i - k) (.bvar (i - σ.length))
  | .sort u => .sort u
  | .const c ls => .const c ls
  | .app f a => .app (substClosed σ k f) (substClosed σ k a)
  | .lam ty b => .lam (substClosed σ k ty) (substClosed σ (k + 1) b)
  | .forallE ty b => .forallE (substClosed σ k ty) (substClosed σ (k + 1) b)

theorem substClosed_closed {σ : List VExpr} {k : Nat} {e : VExpr} (hc : e.ClosedN k) :
    substClosed σ k e = e := by
  induction e generalizing k with
  | bvar i => simp only [substClosed, VExpr.ClosedN] at hc ⊢; simp [hc]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp only [substClosed, ihf hc.1, iha hc.2]
  | lam ty b iht ihb => simp only [substClosed, iht hc.1, ihb hc.2]
  | forallE ty b iht ihb => simp only [substClosed, iht hc.1, ihb hc.2]

theorem substClosed_nil {k : Nat} (e : VExpr) : substClosed [] k e = e := by
  induction e generalizing k with
  | bvar i => simp only [substClosed, List.getD_nil, List.length_nil, Nat.sub_zero]; split <;> rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp only [substClosed, ihf, iha]
  | lam ty b iht ihb => simp only [substClosed, iht, ihb]
  | forallE ty b iht ihb => simp only [substClosed, iht, ihb]

theorem substClosed_inst_cons {σ : List VExpr} {w : VExpr} {k : Nat} {e : VExpr}
    (hσ : ∀ x ∈ σ, x.ClosedN 0) (hw : w.ClosedN 0) :
    (substClosed σ (k + 1) e).inst w k = substClosed (w :: σ) k e := by
  induction e generalizing k with
  | bvar i =>
    simp only [substClosed]
    by_cases h1 : i < k
    · have h2 : i < k + 1 := Nat.lt_succ_of_lt h1
      simp [h1, h2, VExpr.inst]
    · by_cases h2 : i = k
      · subst h2
        have hlt : i < i + 1 := Nat.lt_succ_self i
        simp [hlt, Nat.lt_irrefl, VExpr.inst, VExpr.liftN_closed hw]
      · have hgt : k < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
        have hnot : ¬ i < k + 1 := by omega
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        simp only [hnot, h1, ↓reduceIte, hsub, List.getD_cons_succ, List.length_cons]
        cases hget : σ[i - (k + 1)]? with
        | none =>
          have hge : σ.length ≤ i - (k + 1) := List.getElem?_eq_none_iff.mp hget
          have hlt' : ¬ (i - σ.length < k) := by omega
          have hne' : ¬ (i - σ.length = k) := by omega
          have hsub' : i - σ.length - 1 = i - (σ.length + 1) := by omega
          simp only [List.getD, hget, Option.getD_none, VExpr.inst, hlt', hne', ↓reduceIte, hsub']
        | some x =>
          have hx : x.ClosedN k :=
            VExpr.closedN_mono (Nat.zero_le k) (hσ x (List.mem_of_getElem? hget))
          simp only [List.getD, hget, Option.getD_some, VExpr.inst_closed hx]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp only [substClosed, VExpr.inst, ihf, iha]
  | lam ty b iht ihb => simp only [substClosed, VExpr.inst, iht, ihb]
  | forallE ty b iht ihb => simp only [substClosed, VExpr.inst, iht, ihb]

private theorem ctxSubstB_append_closed {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {U : Nat} {v : Nat → Nat} {w A : VExpr}
    (ha : HasTypeB InBound bud env U v [] w A) :
    ∀ (Δ : List VExpr), (∀ D ∈ Δ, D.ClosedN 0) →
      CtxSubstB InBound bud env U v w A Δ.length (Δ ++ [A]) Δ
  | [], _ => .zero ha
  | D :: rest, hcl => by
    have hD : D.ClosedN 0 := hcl D List.mem_cons_self
    have hrest := ctxSubstB_append_closed ha rest (fun x hx => hcl x (List.mem_cons_of_mem D hx))
    have hclD : D.ClosedN rest.length := VExpr.closedN_mono (Nat.zero_le _) hD
    simpa [List.cons_append, List.length_cons, VExpr.inst_closed hclD] using
      CtxSubstB.succ (A := D) hrest

/-- Pointwise binary relation on two lists of equal length. -/
inductive ListRel {α β : Type _} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

/-- Parallel substitution of closed typed expressions `σ` into `IsDefEqB` above closed prefix
`Δ`. -/
theorem IsDefEqB.substClosed {InBound : Nat → Prop} {bud : VBudget} {env : VEnv} {U : Nat}
    {v : Nat → Nat} (hcl : env.Closed) :
    ∀ {Δ Γ σ : List VExpr} {e1 e2 T : VExpr},
      (∀ D ∈ Δ, D.ClosedN 0) →
      (∀ B ∈ Γ, B.ClosedN 0) →
      (∀ x ∈ σ, x.ClosedN 0) →
      ListRel (fun w A => HasTypeB InBound bud env U v [] w A) σ Γ →
      IsDefEqB InBound bud env U v (Δ ++ Γ) e1 e2 T →
      IsDefEqB InBound bud env U v Δ
        (substClosed σ Δ.length e1) (substClosed σ Δ.length e2) (substClosed σ Δ.length T)
  | Δ, [], [], e1, e2, T, _, _, _, .nil, h => by
    simpa [List.append_nil, substClosed_nil] using h
  | Δ, A :: Γ, w :: σ, e1, e2, T, hΔ, hΓ, hσ, .cons hw hrest, h => by
    have hACl : A.ClosedN 0 := hΓ A List.mem_cons_self
    have hΓ' : ∀ B ∈ Γ, B.ClosedN 0 := fun B hB => hΓ B (List.mem_cons_of_mem A hB)
    have hwCl : w.ClosedN 0 := hσ w List.mem_cons_self
    have hσ' : ∀ x ∈ σ, x.ClosedN 0 := fun x hx => hσ x (List.mem_cons_of_mem w hx)
    have hΔA : ∀ D ∈ Δ ++ [A], D.ClosedN 0 := by
      intro D hD
      rcases List.mem_append.mp hD with h1 | h2
      · exact hΔ D h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hACl
    have h' : IsDefEqB InBound bud env U v ((Δ ++ [A]) ++ Γ) e1 e2 T := by
      simpa [List.append_assoc] using h
    have ih := IsDefEqB.substClosed hcl hΔA hΓ' hσ' hrest h'
    simp only [List.length_append, List.length_singleton] at ih
    have hcs := ctxSubstB_append_closed hw Δ hΔ
    have hs := IsDefEqB.subst hcl hcs ih
    rwa [substClosed_inst_cons hσ' hwCl, substClosed_inst_cons hσ' hwCl,
      substClosed_inst_cons hσ' hwCl] at hs

/-- Every expression appearing in a `IsDefEqB` derivation under a closed environment `env`
satisfies `ClosedN Γ.length`. -/
theorem IsDefEqB.closedN {InBound : Nat → Prop} {bud : VBudget} {env : VEnv} {U : Nat}
    {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (hcl : env.Closed) (h : IsDefEqB InBound bud env U v Γ e1 e2 A) :
    e1.ClosedN Γ.length ∧ e2.ClosedN Γ.length := by
  suffices ∀ {Γ0 e1' e2' A'}, env.IsDefEq U Γ0 e1' e2' A' →
      e1'.ClosedN Γ0.length ∧ e2'.ClosedN Γ0.length from this h.toIsDefEq
  intro Γ0 e1' e2' A' h0
  induction h0 with
  | bvar hl =>
    have hlt : ∀ {Γ' : List VExpr} {i : Nat} {T : VExpr}, VLookup Γ' i T → i < Γ'.length := by
      intro Γ' i T hlu
      induction hlu with
      | zero => exact Nat.zero_lt_succ _
      | succ _ ih' => exact Nat.succ_lt_succ ih'
    exact ⟨hlt hl, hlt hl⟩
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

/-! ## 4. Extended Full-`std3` Prelude (`Exists`, `List`, `Res`, `Res.isOk`) -/

/-- Root-based `RespectsStdHooks` helper for any declaration whose names all share root `root`. -/
theorem respectsStdHooks_of_root_ne {d : VDecl} {root : String}
    (hroot : ∀ nm ∈ declDeclaredNames d, vNameRoot nm = some root.toUTF8.toList)
    (h1 : root ≠ "Eq") (h2 : root ≠ "Iff") (h3 : root ≠ "Nonempty")
    (h4 : root ≠ "Quot") (h5 : root ≠ "False") :
    RespectsStdHooks d := by
  have hne : ∀ nm ∈ declDeclaredNames d, ∀ s,
      vNameRoot nm = some s.toUTF8.toList → root ≠ s → False := fun nm hnm s hs hne' => by
    have h0 := hroot nm hnm; rw [h0] at hs; injection hs with heq
    exact hne' (String.toUTF8_toList_inj heq)
  exact ⟨fun hm => False.elim (hne _ hm "Eq" rfl h1),
    fun hm => False.elim (hne _ hm "Iff" rfl h2),
    fun hm => False.elim (hne _ hm "Nonempty" rfl h3),
    fun hm => False.elim (hne _ hm "Quot" rfl h4),
    fun hm => False.elim (hne _ hm "Quot" rfl h4),
    fun hm => False.elim (hne _ hm "False" rfl h5)⟩

theorem allDeclNames_root_of {decl : VInductDecl} {rd : String}
    (hrt : ∀ it ∈ decl.types, vNameRoot it.name = some rd.toUTF8.toList ∧
      ∀ ct ∈ it.ctors, vNameRoot ct.name = some rd.toUTF8.toList) :
    ∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some rd.toUTF8.toList := by
  intro nm hnm
  simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map, List.mem_flatMap] at hnm
  rcases hnm with (⟨it, hit, rfl⟩ | ⟨it, hit, ct, hct, rfl⟩) | ⟨it, hit, rfl⟩
  · exact (hrt it hit).1
  · exact (hrt it hit).2 ct hct
  · have h1 := (hrt it hit).1
    cases hnm' : it.name with
    | anonymous => rw [hnm'] at h1; cases h1
    | str _ _ => simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1
    | num _ _ => simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1

theorem addInduct_none_of_root' {env : VEnv} {decl : VInductDecl} {k : VName}
    {rk rd : String} (h0 : env.constants k = none) (hk : vNameRoot k = some rk.toUTF8.toList)
    (hd : ∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some rd.toUTF8.toList) (hne : rk ≠ rd) :
    (decl.addInduct env).constants k = none := by
  rw [addInduct_lookup_old (fun hm => by
    have h := hd k hm; rw [hk] at h; injection h with heq
    exact hne (String.toUTF8_toList_inj heq))]
  exact h0

private theorem envPrelude_const_none_of_root_base {k : VName} {rk : String}
    (hk : vNameRoot k = some rk.toUTF8.toList)
    (h1 : rk ≠ "Eq") (h2 : rk ≠ "Quot") (h3 : rk ≠ "Nat") (h4 : rk ≠ "Bool")
    (h5 : rk ≠ "Prod") (h6 : rk ≠ "PUnit") (h7 : rk ≠ "False") (h8 : rk ≠ "True")
    (h9 : rk ≠ "id") (h10 : rk ≠ "id_rfl") :
    envPrelude.constants k = none := by
  have hneOf : ∀ (nm : VName) (s : String),
      vNameRoot nm = some s.toUTF8.toList → rk ≠ s → k ≠ nm := fun nm s hnm hne heq => by
    subst heq; rw [hk] at hnm; injection hnm with h
    exact hne (String.toUTF8_toList_inj h)
  have hEq0 : envEq.constants k = none := addInduct_none_of_root' rfl hk
    (allDeclNames_root_of fun it hit => by
      simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩) h1
  have hQ0 : envQuot.constants k = none := by
    simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw,
      hneOf vNameQuotInd "Quot" rfl h2, hneOf vNameQuotLift "Quot" rfl h2,
      hneOf vNameQuotMk "Quot" rfl h2, hneOf vNameQuot "Quot" rfl h2, hEq0]
  have hT0 : envTrue.constants k = none :=
    addInduct_none_of_root' (addInduct_none_of_root' (addInduct_none_of_root'
      (addInduct_none_of_root' (addInduct_none_of_root' (addInduct_none_of_root' hQ0 hk
        (allDeclNames_root_of fun it hit => by
          simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact ⟨rfl, fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> rfl⟩) h3) hk
        (allDeclNames_root_of fun it hit => by
          simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact ⟨rfl, fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> rfl⟩) h4) hk
        (allDeclNames_root_of fun it hit => by
          simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact ⟨rfl, fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩) h5) hk
        (allDeclNames_root_of fun it hit => by
          simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact ⟨rfl, fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩) h6) hk
        (allDeclNames_root_of fun it hit => by
          simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact ⟨rfl, fun _ hx => by cases hx⟩) h7) hk
        (allDeclNames_root_of fun it hit => by
          simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact ⟨rfl, fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩) h8
  simp [envPrelude, envId, VEnv.addDefEq, VEnv.addConstRaw,
    hneOf vNameIdRfl "id_rfl" rfl h10, hneOf vNameId "id" rfl h9, hT0]

private theorem envPrelude_quotSound_none_base : envPrelude.constants vNameQuotSound = none := by
  have hEqN : envEq.constants vNameQuotSound = none :=
    addInduct_none_of_root' rfl (rk := "Quot") rfl
    (allDeclNames_root_of fun it hit => by
      simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩) (by decide)
  have hQN : envQuot.constants vNameQuotSound = none := by
    have h1 : vNameQuotSound ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
    have h2 : vNameQuotSound ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
    have h3 : vNameQuotSound ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
    have h4 : vNameQuotSound ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "sound" "Quot"
    simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, h1, h2, h3, h4, hEqN]
  have hT0 : envTrue.constants vNameQuotSound = none :=
    addInduct_none_of_root' (addInduct_none_of_root' (addInduct_none_of_root'
      (addInduct_none_of_root' (addInduct_none_of_root' (addInduct_none_of_root' hQN (rk := "Quot")
        rfl (allDeclNames_root_of fun it hit => by
          simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact ⟨rfl, fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> rfl⟩) (by decide)) (rk := "Quot") rfl
        (allDeclNames_root_of fun it hit => by
          simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact ⟨rfl, fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> rfl⟩) (by decide)) (rk := "Quot") rfl
        (allDeclNames_root_of fun it hit => by
          simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact ⟨rfl, fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩)
        (by decide)) (rk := "Quot") rfl (allDeclNames_root_of fun it hit => by
          simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact ⟨rfl, fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩)
        (by decide)) (rk := "Quot") rfl (allDeclNames_root_of fun it hit => by
          simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact ⟨rfl, fun _ hc => by cases hc⟩) (by decide)) (rk := "Quot") rfl
        (allDeclNames_root_of fun it hit => by
          simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact ⟨rfl, fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩)
        (by decide)
  have hne1 : vNameQuotSound ≠ vNameIdRfl := VName.mkStr2_ne_mkStr1 "Quot" "sound" "id_rfl"
  have hne2 : vNameQuotSound ≠ vNameId := VName.mkStr2_ne_mkStr1 "Quot" "sound" "id"
  simp [envPrelude, envId, VEnv.addDefEq, VEnv.addConstRaw, hne1, hne2, hT0]

private theorem canonIffDecl_allRoots :
    ∀ nm ∈ canonIffDecl.allDeclaredNames, vNameRoot nm = some "Iff".toUTF8.toList :=
  allDeclNames_root_of fun it hit => by
    simp only [canonIffDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩

private theorem canonNonemptyDecl_allRoots :
    ∀ nm ∈ canonNonemptyDecl.allDeclaredNames, vNameRoot nm = some "Nonempty".toUTF8.toList :=
  allDeclNames_root_of fun it hit => by
    simp only [canonNonemptyDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩

private theorem envPreludeNonempty_propext_none_base :
    envPreludeNonempty.constants vNamePropext = none := by
  have h0 := envPrelude_const_none_of_root_base (k := vNamePropext) (rk := "propext") rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hQS : envPreludeQuotSound.constants vNamePropext = none := by
    have hne : vNamePropext ≠ vNameQuotSound := VName.mkStr1_ne_mkStr2 "propext" "Quot" "sound"
    simp [envPreludeQuotSound, VEnv.addConstRaw, hne, h0]
  exact addInduct_none_of_root'
    (addInduct_none_of_root' hQS (rk := "propext") rfl canonIffDecl_allRoots (by decide))
    (rk := "propext") rfl canonNonemptyDecl_allRoots (by decide)

private theorem envPreludePropext_choice_none_base :
    envPreludePropext.constants vNameClassicalChoice = none := by
  have h0 := envPrelude_const_none_of_root_base (k := vNameClassicalChoice) (rk := "Classical") rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hQS : envPreludeQuotSound.constants vNameClassicalChoice = none := by
    have hne : vNameClassicalChoice ≠ vNameQuotSound := VName.mkStr2_ne_of_fst_ne (by decide)
    simp [envPreludeQuotSound, VEnv.addConstRaw, hne, h0]
  have hNe : envPreludeNonempty.constants vNameClassicalChoice = none :=
    addInduct_none_of_root'
      (addInduct_none_of_root' hQS (rk := "Classical") rfl canonIffDecl_allRoots (by decide))
      (rk := "Classical") rfl canonNonemptyDecl_allRoots (by decide)
  have hneP : vNameClassicalChoice ≠ vNamePropext :=
    VName.mkStr2_ne_mkStr1 "Classical" "choice" "propext"
  simp [envPreludePropext, VEnv.addConstRaw, hneP, hNe]

/-- `envPreludeFullStd3` satisfies unbounded `WFStd3StdHooks` (with ALL 3 `std3` axioms!). -/
theorem nv_prelude_fullStd3_wfStd3StdHooks : WFStd3StdHooks envPreludeFullStd3 := by
  have hQLe : envQuot.LE envPrelude :=
    VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
      (VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
            (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
              (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
                (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le))))))
  have hEqLe : envEq.LE envPrelude := VEnv.le_trans (VEnv.le_addQuot nv_quot_precond) hQLe
  have hQSTy : envPrelude.HasType 1 [] vQuotSoundType
      (.sort (.imax (.succ (.param 0))
        (.imax (.imax (.param 0) (.imax (.param 0) (.succ .zero)))
          (.imax (.param 0) (.imax (.param 0) (.imax .zero .zero)))))) := by
    have hEqC : envPrelude.constants vNameEq = some ⟨1, vEqType⟩ := hEqLe.1 _ _ nv_quot_precond.1
    have hQC : envPrelude.constants vNameQuot = some ⟨1, vQuotType⟩ :=
      hQLe.1 _ _ (VEnv.quotInitialized_addQuot envEq).1
    have hMkC : envPrelude.constants vNameQuotMk = some ⟨1, vQuotMkType⟩ :=
      hQLe.1 _ _ (VEnv.quotInitialized_addQuot envEq).2.1
    let Γ5 : List VExpr :=
      [VExpr.apps (.bvar 2) [.bvar 1, .bvar 0], .bvar 2, .bvar 1, vQuotRelTy, .sort (.param 0)]
    have hRelTy : envPrelude.HasType 1 [.sort (.param 0)] vQuotRelTy
        (.sort (.imax (.param 0) (.imax (.param 0) (.succ .zero)))) :=
      .forallEDF (VEnv.HasType.bvar .zero)
        (.forallEDF (VEnv.HasType.bvar (.succ .zero)) (VEnv.HasType.sort (l := .zero) trivial))
    have hRabTy : envPrelude.HasType 1 [.bvar 2, .bvar 1, vQuotRelTy, .sort (.param 0)]
        (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0]) (.sort .zero) :=
      .appDF (.appDF (VEnv.HasType.bvar (A := .forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero)))
        (.succ (.succ .zero))) (VEnv.HasType.bvar (.succ .zero))) (VEnv.HasType.bvar .zero)
    have hEq5 : envPrelude.HasType 1 Γ5 (.const vNameEq [.max (.succ .zero) (.param 0)])
        (vEqType.instL [.max (.succ .zero) (.param 0)]) :=
      VEnv.HasType.const hEqC rfl (fun l hl => by
        simp only [List.mem_singleton] at hl; subst hl; exact ⟨trivial, Nat.zero_lt_one⟩)
    have hQ5 : envPrelude.HasType 1 Γ5 (.const vNameQuot [.param 0]) vQuotType := by
      have h := VEnv.HasType.const (Γ := Γ5) hQC rfl (VLevel.params_wf 1)
      rwa [VExpr.instL_id vQuotType_wf.1] at h
    have hMk5 : envPrelude.HasType 1 Γ5 (.const vNameQuotMk [.param 0]) vQuotMkType := by
      have h := VEnv.HasType.const (Γ := Γ5) hMkC rfl (VLevel.params_wf 1)
      rwa [VExpr.instL_id vQuotMkType_wf.1] at h
    have hA5 : envPrelude.HasType 1 Γ5 (.bvar 4) (.sort (.param 0)) :=
      VEnv.HasType.bvar (.succ (.succ (.succ (.succ .zero))))
    have hR5 : envPrelude.HasType 1 Γ5 (.bvar 3)
        (.forallE (.bvar 4) (.forallE (.bvar 5) (.sort .zero))) :=
      VEnv.HasType.bvar (.succ (.succ (.succ .zero)))
    have hQT5 := VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hQ5 hA5) hR5
    have hMkA5 := VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hMk5 hA5) hR5)
      (VEnv.HasType.bvar (.succ (.succ .zero)))
    have hMkB5 := VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hMk5 hA5) hR5)
      (VEnv.HasType.bvar (.succ .zero))
    have hBody5 := VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hEq5 hQT5) hMkA5)
      hMkB5
    exact .forallEDF (VEnv.HasType.sort Nat.zero_lt_one)
      (.forallEDF hRelTy (.forallEDF (VEnv.HasType.bvar (.succ .zero))
        (.forallEDF (VEnv.HasType.bvar (.succ (.succ .zero))) (.forallEDF hRabTy hBody5))))
  have hQAdd : VEnv.AddDecl envPrelude (.ax vNameQuotSound 1 vQuotSoundType) envPreludeQuotSound :=
    .ax envPrelude_quotSound_none_base hQSTy vQuotSoundType_wf
  have hQHooks : RespectsStdHooks (.ax vNameQuotSound 1 vQuotSoundType) :=
    ⟨fun hm => by simp only [declDeclaredNames, List.mem_singleton] at hm
                  exact False.elim (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "sound" hm),
     fun hm => by simp only [declDeclaredNames, List.mem_singleton] at hm
                  exact False.elim (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "sound" hm),
     fun hm => by simp only [declDeclaredNames, List.mem_singleton] at hm
                  exact False.elim (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "sound" hm),
     fun hm => by simp only [declDeclaredNames, List.mem_singleton] at hm
                  exact False.elim (VName.mkStr1_ne_mkStr2 "Quot" "Quot" "sound" hm),
     fun hm => by simp only [declDeclaredNames, List.mem_singleton] at hm
                  exact False.elim (VName.mkStr2_ne_of_snd_ne (by decide) hm),
     fun hm => by simp only [declDeclaredNames, List.mem_singleton] at hm
                  exact False.elim (VName.mkStr1_ne_mkStr2 "False" "Quot" "sound" hm)⟩
  have hIffHooks : RespectsStdHooks (.induct canonIffDecl) := by
    have hne : ∀ s, s ≠ "Iff" → ∀ nm ∈ declDeclaredNames (.induct canonIffDecl),
        vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
      rw [canonIffDecl_allRoots nm hnm] at h1; injection h1 with heq
      exact hs (String.toUTF8_toList_inj heq).symm
    exact ⟨fun hm => False.elim (hne "Eq" (by decide) _ hm rfl), fun _ => rfl,
      fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩
  have hNeHooks : RespectsStdHooks (.induct canonNonemptyDecl) := by
    have hne : ∀ s, s ≠ "Nonempty" → ∀ nm ∈ declDeclaredNames (.induct canonNonemptyDecl),
        vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
      rw [canonNonemptyDecl_allRoots nm hnm] at h1; injection h1 with heq
      exact hs (String.toUTF8_toList_inj heq).symm
    exact ⟨fun hm => False.elim (hne "Eq" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Iff" (by decide) _ hm rfl), fun _ => rfl,
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩
  have hNeLe : envPrelude.LE envPreludeNonempty :=
    VEnv.le_trans hQAdd.le
      (VEnv.le_trans (VInductDecl.le_addInduct canonIffDecl_wf)
        (VInductDecl.le_addInduct canonNonemptyDecl_wf))
  have hPropTy : envPreludeNonempty.HasType 0 [] vPropextType (.sort .zero) := by
    have hIffC : envPreludeNonempty.constants vNameIff =
        some ⟨0, .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))⟩ := by
      have h0 := (addInduct_const_lookup canonIffDecl_wf).1 0 (by simp [canonIffDecl])
      exact (VInductDecl.le_addInduct canonNonemptyDecl_wf).1 _ _
        (by simpa [envPreludeIff, canonIffDecl, VInductDecl.indTypeExpr, VExpr.foralls] using h0)
    have hEqC : envPreludeNonempty.constants vNameEq = some ⟨1, vEqType⟩ :=
      (VEnv.le_trans hEqLe hNeLe).1 _ _ nv_quot_precond.1
    let Γ2 : List VExpr := [.sort .zero, .sort .zero]
    let Γ3 : List VExpr :=
      [VExpr.apps (.const vNameIff []) [.bvar 1, .bvar 0], .sort .zero, .sort .zero]
    have hIffTy : envPreludeNonempty.HasType 0 Γ2
        (VExpr.apps (.const vNameIff []) [.bvar 1, .bvar 0]) (.sort .zero) :=
      .appDF (.appDF (VEnv.HasType.const hIffC rfl (fun _ h => by cases h))
        (VEnv.HasType.bvar (.succ .zero))) (VEnv.HasType.bvar .zero)
    have hEqTy : envPreludeNonempty.HasType 0 Γ3
        (VExpr.apps (.const vNameEq [.succ .zero]) [.sort .zero, .bvar 2, .bvar 1]) (.sort .zero) :=
      by
      have h0 : envPreludeNonempty.HasType 0 Γ3 (.const vNameEq [.succ .zero])
          (vEqType.instL [.succ .zero]) :=
        VEnv.HasType.const hEqC rfl (fun l hl => by
          simp only [List.mem_singleton] at hl; subst hl; trivial)
      have h1 : envPreludeNonempty.HasType 0 Γ3
          (.app (.const vNameEq [.succ .zero]) (.sort .zero))
          (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) :=
        .appDF h0 (VEnv.HasType.sort (l := .zero) trivial)
      exact .appDF (.appDF h1 (VEnv.HasType.bvar (.succ (.succ .zero))))
        (VEnv.HasType.bvar (.succ .zero))
    exact .defeq (.sortDF (l1 := .imax (.succ .zero) (.imax (.succ .zero) (.imax .zero .zero)))
        (l2 := .zero) ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ trivial (fun _ => rfl))
      (.forallEDF (VEnv.HasType.sort (l := .zero) trivial)
        (.forallEDF (VEnv.HasType.sort (l := .zero) trivial) (.forallEDF hIffTy hEqTy)))
  have hChTy : envPreludePropext.HasType 1 [] vClassicalChoiceType
      (.sort (.imax (.succ (.param 0)) (.imax .zero (.param 0)))) := by
    have hNeC : envPreludePropext.constants vNameNonempty =
        some ⟨1, .forallE (.sort (.param 0)) (.sort .zero)⟩ := by
      have h0 := (addInduct_const_lookup canonNonemptyDecl_wf).1 0 (by simp [canonNonemptyDecl])
      exact (VEnv.le_addConstRaw envPreludeNonempty_propext_none_base).1 _ _
        (by simpa [envPreludeNonempty, canonNonemptyDecl, VInductDecl.indTypeExpr,
          VExpr.foralls] using h0)
    have hNeApp : envPreludePropext.HasType 1 [.sort (.param 0)]
        (.app (.const vNameNonempty [.param 0]) (.bvar 0)) (.sort .zero) :=
      .appDF (VEnv.HasType.const hNeC rfl (fun l hl => by
        simp only [List.mem_singleton] at hl; subst hl; exact Nat.zero_lt_one))
        (VEnv.HasType.bvar .zero)
    exact .forallEDF (VEnv.HasType.sort (l := .param 0) Nat.zero_lt_one)
      (.forallEDF hNeApp (VEnv.HasType.bvar (.succ .zero)))
  have hPropHooks : RespectsStdHooks (.ax vNamePropext 0 vPropextType) :=
    respectsStdHooks_of_root_ne (root := "propext")
      (fun nm hm => by simp only [declDeclaredNames, List.mem_singleton] at hm; subst hm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hChHooks : RespectsStdHooks (.ax vNameClassicalChoice 1 vClassicalChoiceType) :=
    respectsStdHooks_of_root_ne (root := "Classical")
      (fun nm hm => by simp only [declDeclaredNames, List.mem_singleton] at hm; subst hm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact
    .decl (d := .ax vNameClassicalChoice 1 vClassicalChoiceType)
      (.decl (d := .ax vNamePropext 0 vPropextType)
        (.decl (d := .induct canonNonemptyDecl)
          (.decl (d := .induct canonIffDecl)
            (.decl (d := .ax vNameQuotSound 1 vQuotSoundType)
              nv_prelude_wfStd3StdHooks (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hQHooks hQAdd)
            trivial hIffHooks (.induct canonIffDecl_wf))
          trivial hNeHooks (.induct canonNonemptyDecl_wf))
        (Or.inl ⟨rfl, rfl, rfl⟩) hPropHooks
        (.ax envPreludeNonempty_propext_none_base hPropTy vPropextType_wf))
      (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hChHooks
      (.ax envPreludePropext_choice_none_base hChTy vClassicalChoiceType_wf)

/-- Canonical `VName`s for `Res` (`Type 0 → Type 0`) and `Res.isOk`. -/
@[expose] def vNameRes : VName := VName.mkStr1 "Res"
@[expose] def vNameResOk : VName := VName.mkStr2 "Res" "ok"
@[expose] def vNameResStuck : VName := VName.mkStr2 "Res" "stuck"
@[expose] def vNameResOutOfFuel : VName := VName.mkStr2 "Res" "outOfFuel"
@[expose] def vNameResIsOk : VName := VName.mkStr2 "Res" "isOk"

/-- Pure `List (α : Type 0) : Type 0` inductive declaration (`nil`, `cons`). -/
@[expose] def vListDecl : VInductDecl :=
  { uvars := 0
  , params := [.sort (.succ .zero)]
  , level := .succ .zero
  , largeElim := true
  , isK := false
  , types :=
      [ { name := vNameList
        , indices := []
        , ctors :=
            [ { name := vNameListNil, fields := [], fieldSorts := [], indices := [] }
            , { name := vNameListCons
              , fields := [.bvar 0, .app (.const vNameList []) (.bvar 1)]
              , fieldSorts := [.succ .zero, .succ .zero]
              , indices := [] } ] } ] }

/-- Pure `Res (α : Type 0) : Type 0` inductive declaration (`ok`, `stuck`, `outOfFuel`). -/
@[expose] def vResDecl : VInductDecl :=
  { uvars := 0
  , params := [.sort (.succ .zero)]
  , level := .succ .zero
  , largeElim := true
  , isK := false
  , types :=
      [ { name := vNameRes
        , indices := []
        , ctors :=
            [ { name := vNameResOk, fields := [.bvar 0]
              , fieldSorts := [.succ .zero], indices := [] }
            , { name := vNameResStuck, fields := [], fieldSorts := [], indices := [] }
            , { name := vNameResOutOfFuel, fields := [], fieldSorts := [], indices := [] } ] } ] }

/-- Type `∀ (α : Type 0), Res α → Bool` of `Res.isOk`. -/
@[expose] def vResIsOkType : VExpr :=
  .forallE (.sort (.succ .zero))
    (.forallE (.app (.const vNameRes []) (.bvar 0)) (.const vNameBool []))

/-- Body of `Res.isOk` via `Res.rec.{1}`. -/
@[expose] def vResIsOkVal : VExpr :=
  .lam (.sort (.succ .zero))
    (.lam (.app (.const vNameRes []) (.bvar 0))
      (VExpr.apps (.const vNameRes.mkRec [.succ .zero])
        [ .bvar 1
        , .lam (.app (.const vNameRes []) (.bvar 1)) (.const vNameBool [])
        , .lam (.bvar 1) (.const vNameBoolTrue [])
        , .const vNameBoolFalse []
        , .const vNameBoolFalse []
        , .bvar 0 ]))

/-- Unfolding `VDefEq` for `Res.isOk`. -/
@[expose] def vResIsOkDefEq : VDefEq :=
  ⟨0, .const vNameResIsOk [], vResIsOkVal, vResIsOkType⟩

/-- Extended full-`std3` prelude chain: `envPreludeFullStd3` + `Exists` + `List` + `Res` +
`Res.isOk`. -/
@[expose] def envLqb0Exists : VEnv := vExistsDecl.addInduct envPreludeFullStd3
@[expose] def envLqb0List : VEnv := vListDecl.addInduct envLqb0Exists
@[expose] def envLqb0Res : VEnv := vResDecl.addInduct envLqb0List
@[expose] def envLqb0Base : VEnv :=
  (envLqb0Res.addConstRaw vNameResIsOk ⟨0, vResIsOkType⟩).addDefEq vResIsOkDefEq

/-- Matching bounded (`Sort 0 .. Sort 8`) budgets for `envLqb0Exists .. envLqb0Base`. -/
@[expose] def budLqb0Exists8 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) budPreludeFullStd3_8 vExistsDecl okLe6

@[expose] def budLqb0List8 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) budLqb0Exists8 vListDecl (fun _ => True)

@[expose] def budLqb0Res8 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) budLqb0List8 vResDecl (fun _ => True)

@[expose] def budLqb0Base8 : VBudget :=
  { okConst := fun c us => if c = vNameResIsOk then True else budLqb0Res8.okConst c us
  , okDefEq := fun df us => if df = vResIsOkDefEq then True else budLqb0Res8.okDefEq df us }

theorem addInductBudget_okConst_ne_root {InBound : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {okInd : List Nat → Prop} {c : VName} {us : List Nat} {rk rd : String}
    (hc : vNameRoot c = some rk.toUTF8.toList)
    (hd : ∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some rd.toUTF8.toList)
    (hne : rk ≠ rd) (hok : bud.okConst c us) :
    (addInductBudget (InBound := InBound) bud decl okInd).okConst c us := by
  have hnm : c ∉ decl.allDeclaredNames := fun hm => by
    have h := hd c hm; rw [hc] at h; injection h with heq
    exact hne (String.toUTF8_toList_inj heq)
  have h1 : decl.indNames.contains c = false := by
    cases h : decl.indNames.contains c with
    | false => rfl
    | true => exact False.elim (hnm (List.mem_append_left _ (List.mem_append_left _
        (List.elem_iff.mp h))))
  have h2 : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
    cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
    | false => rfl
    | true => exact False.elim (hnm (List.mem_append_left _ (List.mem_append_right _
        (List.elem_iff.mp h))))
  have h3 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
    cases h : (decl.types.map fun it => it.name.mkRec).contains c with
    | false => rfl
    | true => exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
  dsimp only [addInductBudget]; rw [h1, h2, h3]; exact hok

theorem addInductBudget_okDefEq_not_mem {InBound : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {okInd : List Nat → Prop} {df : VDefEq} {us : List Nat}
    (hnot : df ∉ decl.allDefEqs) (hok : bud.okDefEq df us) :
    (addInductBudget (InBound := InBound) bud decl okInd).okDefEq df us := by
  simp only [VInductDecl.allDefEqs, List.mem_append, not_or] at hnot
  dsimp only [addInductBudget]
  rw [ite_eq_right (by rintro (h | h); exact hnot.1.1.1.1 h; exact hnot.1.1.1.2 h),
    ite_eq_right (by
      rintro (h | h | h); exact hnot.1.1.2 h; exact hnot.1.2 h; exact hnot.2 h)]
  exact hok

/-- Extract `vNameRoot` from `envPreludeFullStd3`: any name whose root is distinct from all 14
roots in `envPreludeFullStd3` is fresh (`none`). -/
theorem envPreludeFullStd3_const_none_of_root {k : VName} {rk : String}
    (hk : vNameRoot k = some rk.toUTF8.toList)
    (h1 : rk ≠ "Eq") (h2 : rk ≠ "Quot") (h3 : rk ≠ "Nat") (h4 : rk ≠ "Bool")
    (h5 : rk ≠ "Prod") (h6 : rk ≠ "PUnit") (h7 : rk ≠ "False") (h8 : rk ≠ "True")
    (h9 : rk ≠ "id") (h10 : rk ≠ "id_rfl") (h11 : rk ≠ "Iff") (h12 : rk ≠ "Nonempty")
    (h13 : rk ≠ "propext") (h14 : rk ≠ "Classical") :
    envPreludeFullStd3.constants k = none := by
  have hneOf : ∀ (nm : VName) (s : String),
      vNameRoot nm = some s.toUTF8.toList → rk ≠ s → k ≠ nm := fun nm s hnm hne heq => by
    subst heq; rw [hk] at hnm; injection hnm with h
    exact hne (String.toUTF8_toList_inj h)
  have hP0 := envPrelude_const_none_of_root_base hk h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hQS0 : envPreludeQuotSound.constants k = none := by
    simp [envPreludeQuotSound, VEnv.addConstRaw, hneOf vNameQuotSound "Quot" rfl h2, hP0]
  have hNe0 : envPreludeNonempty.constants k = none :=
    addInduct_none_of_root'
      (addInduct_none_of_root' hQS0 hk canonIffDecl_allRoots h11)
      hk canonNonemptyDecl_allRoots h12
  simp [envPreludeFullStd3, envPreludePropext, VEnv.addConstRaw,
    hneOf vNameClassicalChoice "Classical" rfl h14, hneOf vNamePropext "propext" rfl h13, hNe0]

theorem vExistsDecl_allRoots :
    ∀ nm ∈ vExistsDecl.allDeclaredNames, vNameRoot nm = some "Exists".toUTF8.toList :=
  allDeclNames_root_of fun it hit => by
    simp only [vExistsDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩

theorem vListDecl_allRoots :
    ∀ nm ∈ vListDecl.allDeclaredNames, vNameRoot nm = some "List".toUTF8.toList :=
  allDeclNames_root_of fun it hit => by
    simp only [vListDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl⟩

theorem vResDecl_allRoots :
    ∀ nm ∈ vResDecl.allDeclaredNames, vNameRoot nm = some "Res".toUTF8.toList :=
  allDeclNames_root_of fun it hit => by
    simp only [vResDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> rfl⟩

/-- `vExistsDecl` is well-formed over `envPreludeFullStd3`. -/
theorem vExistsDecl_wf_fullStd3 : vExistsDecl.WF envPreludeFullStd3 := by
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := fun nm hnm =>
        envPreludeFullStd3_const_none_of_root (vExistsDecl_allRoots nm hnm)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    , params_wf := .cons (VEnv.HasType.sort (l := .param 0) Nat.zero_lt_one)
        (.cons (VEnv.IsDefEq.forallEDF (VEnv.HasType.bvar .zero)
          (VEnv.HasType.sort (l := .zero) trivial)) .nil)
    , indices_wf := fun it hit => by
        simp only [vExistsDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        subst hit; exact .nil
    , ctors_wf := ?_
    , largeElim_iff := ⟨(fun h => by cases h), (fun h => by
        rcases h with hnz | hall
        · exact False.elim (Nat.lt_irrefl 0 (hnz (fun _ => 0)))
        · rcases hall 0 (by decide) with hz | hmem
          · have h1 := hz (fun _ => 1); simp [VLevel.eval] at h1
          · cases hmem)⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by have h2 := h.2; simp [vExistsDecl] at h2)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  · simp only [VInductDecl.allDeclaredNames, vExistsDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨VName.mkStr1_ne_mkStr2 "Exists" "Exists" "intro",
      VName.mkStr1_ne_mkStr2 "Exists" "Exists" "rec"⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro it hit c hc
    simp only [vExistsDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    have hF1 : (vExistsDecl.addIndTypes envPreludeFullStd3).HasType 1
        [.bvar 1, .forallE (.bvar 0) (.sort .zero), .sort (.param 0)]
        (.app (.bvar 1) (.bvar 0)) (.sort .zero) :=
      .appDF (VEnv.HasType.bvar (A := .forallE (.bvar 2) (.sort .zero)) (.succ .zero))
        (VEnv.HasType.bvar .zero)
    exact ⟨.cons Nat.zero_lt_one (Or.inr fun _ => rfl) (VEnv.HasType.bvar (.succ .zero))
      (Or.inl rfl) (.cons trivial (Or.inr fun _ => rfl) hF1 (Or.inl rfl) .nil),
      (fun _ h => nomatch h), .nil⟩

/-- `vListDecl` is well-formed over `envLqb0Exists`. -/
theorem vListDecl_wf_lqb0 : vListDecl.WF envLqb0Exists := by
  let nilC : VInductCtor := { name := vNameListNil, fields := [], fieldSorts := [], indices := [] }
  let consC : VInductCtor :=
    { name := vNameListCons, fields := [.bvar 0, .app (.const vNameList []) (.bvar 1)]
    , fieldSorts := [.succ .zero, .succ .zero], indices := [] }
  have hRecTrue : vListDecl.isRec = true := by
    simp [VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, vListDecl]
  have hRf0 : vListDecl.recFieldsOf nilC = [] := rfl
  have hRf1 : vListDecl.recFieldsOf consC = [(1, [], 0, [])] := by
    simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
      VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
      VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
      VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vListDecl, consC]
  have hSynth : vListDecl.synthClosedBool = true := by
    have hNR : vListDecl.isNonRecStruct = false := by simp [VInductDecl.isNonRecStruct, hRecTrue]
    have hU : vListDecl.isUnitStruct = false := by simp [VInductDecl.isUnitStruct, hRecTrue]
    have hMin : vListDecl.minorTele =
        [vListDecl.minorBase 0 nilC, (vListDecl.minorBase 0 consC).liftN 1 0] := rfl
    have hM0 : vListDecl.minorBase 0 nilC =
        .app (.bvar 0) (.app (.const vNameListNil []) (.bvar 1)) := rfl
    have hM1 : vListDecl.minorBase 0 consC =
        .forallE (.bvar 1)
          (.forallE (.app (.const vNameList []) (.bvar 2))
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3)
                (VExpr.apps (.const vNameListCons []) [.bvar 4, .bvar 2, .bvar 1])))) := by
      unfold VInductDecl.minorBase; rw [hRf1]; rfl
    have hIota : vListDecl.iotaDefEqs =
        [vListDecl.mkIotaDefEq 0 0 { name := vNameList, indices := [], ctors := [nilC, consC] }
          nilC,
         vListDecl.mkIotaDefEq 0 1 { name := vNameList, indices := [], ctors := [nilC, consC] }
          consC] := rfl
    unfold VInductDecl.synthClosedBool
    rw [VInductDecl.allDefEqs, hIota]
    simp only [VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, hNR, hU, VInductDecl.recTypeExpr, VInductDecl.mkIotaDefEq,
      hMin, hM0, hM1, hRf0, hRf1]
    decide
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := fun nm hnm =>
        addInduct_none_of_root'
          (envPreludeFullStd3_const_none_of_root (vListDecl_allRoots nm hnm)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (vListDecl_allRoots nm hnm) vExistsDecl_allRoots (by decide)
    , params_wf := .cons (VEnv.HasType.sort (l := .succ .zero) trivial) .nil
    , indices_wf := fun it hit => by
        simp only [vListDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        subst hit; exact .nil
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inl (VLevel.isNotZero_succ _), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by have := h.1 (fun _ => 0); cases this)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool hSynth }
  · simp only [VInductDecl.allDeclaredNames, vListDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨VName.mkStr1_ne_mkStr2 "List" "List" "nil",
      VName.mkStr1_ne_mkStr2 "List" "List" "cons",
      VName.mkStr1_ne_mkStr2 "List" "List" "rec"⟩,
      ⟨VName.mkStr2_ne_of_snd_ne (by decide), VName.mkStr2_ne_of_snd_ne (by decide)⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro it hit c hc
    simp only [vListDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
    · have hListLk : (vListDecl.addIndTypes envLqb0Exists).constants vNameList =
          some ⟨0, .forallE (.sort (.succ .zero)) (.sort (.succ .zero))⟩ := by
        simp [VInductDecl.addIndTypes, vListDecl, VEnv.addConstRaw, VInductDecl.indTypeExpr,
          VExpr.foralls]
      have hListApp : (vListDecl.addIndTypes envLqb0Exists).HasType 0
          [.bvar 0, .sort (.succ .zero)]
          (.app (.const vNameList []) (.bvar 1)) (.sort (.succ .zero)) :=
        .appDF (VEnv.HasType.const hListLk rfl (fun _ h => by cases h))
          (VEnv.HasType.bvar (.succ .zero))
      have hpos1 : vListDecl.IsPosField 1 (.app (.const vNameList []) (.bvar 1)) := by
        right
        simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
          VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
          VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.getAppFn,
          VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vListDecl]
      exact ⟨.cons trivial (Or.inl (VLevel.le_refl _)) (VEnv.HasType.bvar .zero) (Or.inl rfl)
        (.cons trivial (Or.inl (VLevel.le_refl _)) hListApp hpos1 .nil),
        (fun _ h => nomatch h), .nil⟩

/-- `vResDecl` is well-formed over `envLqb0List`. -/
theorem vResDecl_wf_lqb0 : vResDecl.WF envLqb0List := by
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := fun nm hnm =>
        addInduct_none_of_root'
          (addInduct_none_of_root'
            (envPreludeFullStd3_const_none_of_root (vResDecl_allRoots nm hnm)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (vResDecl_allRoots nm hnm) vExistsDecl_allRoots (by decide))
          (vResDecl_allRoots nm hnm) vListDecl_allRoots (by decide)
    , params_wf := .cons (VEnv.HasType.sort (l := .succ .zero) trivial) .nil
    , indices_wf := fun it hit => by
        simp only [vResDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        subst hit; exact .nil
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inl (VLevel.isNotZero_succ _), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by have := h.1 (fun _ => 0); cases this)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  · simp only [VInductDecl.allDeclaredNames, vResDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨VName.mkStr1_ne_mkStr2 "Res" "Res" "ok",
      VName.mkStr1_ne_mkStr2 "Res" "Res" "stuck",
      VName.mkStr1_ne_mkStr2 "Res" "Res" "outOfFuel",
      VName.mkStr1_ne_mkStr2 "Res" "Res" "rec"⟩,
      ⟨VName.mkStr2_ne_of_snd_ne (by decide), VName.mkStr2_ne_of_snd_ne (by decide),
       VName.mkStr2_ne_of_snd_ne (by decide)⟩,
      ⟨VName.mkStr2_ne_of_snd_ne (by decide), VName.mkStr2_ne_of_snd_ne (by decide)⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro it hit c hc
    simp only [vResDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨.cons trivial (Or.inl (VLevel.le_refl _)) (VEnv.HasType.bvar .zero) (Or.inl rfl) .nil,
        (fun _ h => nomatch h), .nil⟩
    · exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
    · exact ⟨.nil, (fun _ h => nomatch h), .nil⟩

/-- Monotonicity chain `envPreludeFullStd3.LE envLqb0Res`. -/
theorem envPreludeFullStd3_le_envLqb0Res : envPreludeFullStd3.LE envLqb0Res :=
  VEnv.le_trans (VInductDecl.le_addInduct vExistsDecl_wf_fullStd3)
    (VEnv.le_trans (VInductDecl.le_addInduct vListDecl_wf_lqb0)
      (VInductDecl.le_addInduct vResDecl_wf_lqb0))

/-- `Res.isOk` is fresh in `envLqb0Res`. -/
theorem envLqb0Res_resIsOk_none : envLqb0Res.constants vNameResIsOk = none := by
  have hNotMem : vNameResIsOk ∉ vResDecl.allDeclaredNames := by
    simp only [VInductDecl.allDeclaredNames, vResDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨VName.mkStr2_ne_mkStr1 "Res" "isOk" "Res",
      VName.mkStr2_ne_of_snd_ne (by decide),
      VName.mkStr2_ne_of_snd_ne (by decide),
      VName.mkStr2_ne_of_snd_ne (by decide),
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  rw [envLqb0Res, addInduct_lookup_old hNotMem]
  exact addInduct_none_of_root'
    (addInduct_none_of_root'
      (envPreludeFullStd3_const_none_of_root (k := vNameResIsOk) (rk := "Res") rfl
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      rfl vExistsDecl_allRoots (by decide))
    rfl vListDecl_allRoots (by decide)

/-- Monotonicity `envPreludeFullStd3.LE envLqb0Base`. -/
theorem envPreludeFullStd3_le_envLqb0Base : envPreludeFullStd3.LE envLqb0Base :=
  VEnv.le_trans envPreludeFullStd3_le_envLqb0Res
    (VEnv.le_trans (VEnv.le_addConstRaw envLqb0Res_resIsOk_none) (VEnv.le_addDefEq _ _))

/-- Freshness in `envLqb0Base`: any name with root distinct from all 17 base roots is `none`. -/
theorem envLqb0Base_const_none_of_root {k : VName} {rk : String}
    (hk : vNameRoot k = some rk.toUTF8.toList)
    (h1 : rk ≠ "Eq") (h2 : rk ≠ "Quot") (h3 : rk ≠ "Nat") (h4 : rk ≠ "Bool")
    (h5 : rk ≠ "Prod") (h6 : rk ≠ "PUnit") (h7 : rk ≠ "False") (h8 : rk ≠ "True")
    (h9 : rk ≠ "id") (h10 : rk ≠ "id_rfl") (h11 : rk ≠ "Iff") (h12 : rk ≠ "Nonempty")
    (h13 : rk ≠ "propext") (h14 : rk ≠ "Classical")
    (h15 : rk ≠ "Exists") (h16 : rk ≠ "List") (h17 : rk ≠ "Res") :
    envLqb0Base.constants k = none := by
  have hneIsOk : k ≠ vNameResIsOk := fun heq => by
    subst heq; simp [vNameResIsOk, VName.mkStr2, VName.mkStr1, vNameRoot] at hk
    exact h17 (String.toUTF8_toList_inj hk).symm
  simp only [envLqb0Base, VEnv.addDefEq, VEnv.addConstRaw, hneIsOk, ↓reduceIte]
  exact addInduct_none_of_root'
    (addInduct_none_of_root'
      (addInduct_none_of_root'
        (envPreludeFullStd3_const_none_of_root hk h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14)
        hk vExistsDecl_allRoots h15)
      hk vListDecl_allRoots h16)
    hk vResDecl_allRoots h17

/-- Lift `budPreludeFullStd3_8.okConst` to `budLqb0Res8.okConst` for roots ≠ Exists/List/Res. -/
theorem budPreludeFullStd3_lift_to_lqb0Res8 {c : VName} {us : List Nat} {rk : String}
    (hc : vNameRoot c = some rk.toUTF8.toList)
    (hEx : rk ≠ "Exists") (hL : rk ≠ "List") (hR : rk ≠ "Res")
    (hok : budPreludeFullStd3_8.okConst c us) :
    budLqb0Res8.okConst c us :=
  addInductBudget_okConst_ne_root hc vResDecl_allRoots hR
    (addInductBudget_okConst_ne_root hc vListDecl_allRoots hL
      (addInductBudget_okConst_ne_root hc vExistsDecl_allRoots hEx hok))

theorem budPrelude8_lift_to_fullStd3_8 {c : VName} {us : List Nat} {rk : String}
    (hc : vNameRoot c = some rk.toUTF8.toList)
    (hQ : rk ≠ "Quot") (hIff : rk ≠ "Iff") (hNe : rk ≠ "Nonempty")
    (hPr : rk ≠ "propext") (hCh : rk ≠ "Classical")
    (hok : budPrelude8.okConst c us) :
    budPreludeFullStd3_8.okConst c us := by
  have hneOf : ∀ (nm : VName) (s : String),
      vNameRoot nm = some s.toUTF8.toList → rk ≠ s → c ≠ nm := fun nm s hnm hne heq => by
    subst heq; rw [hc] at hnm; injection hnm with h; exact hne (String.toUTF8_toList_inj h)
  have h1 : budPreludeQuotSound8.okConst c us := by
    simp [budPreludeQuotSound8, hneOf vNameQuotSound "Quot" rfl hQ, hok]
  have h2 := addInductBudget_okConst_ne_root (InBound := fun k => k ≤ 8)
    (bud := budPreludeQuotSound8) (decl := canonIffDecl) (okInd := fun _ => True)
    hc canonIffDecl_allRoots hIff h1
  have h3 := addInductBudget_okConst_ne_root (InBound := fun k => k ≤ 8)
    (bud := budPreludeIff8) (decl := canonNonemptyDecl) (okInd := okLe6)
    hc canonNonemptyDecl_allRoots hNe h2
  simp only [budPreludeFullStd3_8, budPreludePropext8,
    hneOf vNameClassicalChoice "Classical" rfl hCh, hneOf vNamePropext "propext" rfl hPr,
    ↓reduceIte]
  exact h3

theorem envBool_le_envPreludeFullStd3 : envBool.LE envPreludeFullStd3 :=
  VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
    (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
      (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
          (VEnv.le_trans nv_id_addDecl.le
            (VEnv.le_trans nv_id_rfl_addDecl.le
              (VEnv.le_trans (VEnv.le_addConstRaw envPrelude_quotSound_none_base)
                (VEnv.le_trans (VInductDecl.le_addInduct canonIffDecl_wf)
                  (VEnv.le_trans (VInductDecl.le_addInduct canonNonemptyDecl_wf)
                    (VEnv.le_trans (VEnv.le_addConstRaw envPreludeNonempty_propext_none_base)
                      (VEnv.le_addConstRaw envPreludePropext_choice_none_base))))))))))

/-- Typing of `vResIsOkVal : vResIsOkType` in `(budLqb0Res8, envLqb0Res)`. -/
theorem vResIsOkVal_hasTypeB_lqb0Res8 :
    HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) []
      vResIsOkVal vResIsOkType := by
  have hBoolC : envLqb0Res.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := by
    have h0 := (addInduct_const_lookup vBoolDecl_wf).1 0 (by simp [vBoolDecl])
    exact (VEnv.le_trans envBool_le_envPreludeFullStd3 envPreludeFullStd3_le_envLqb0Res).1 _ _
      (by simpa [envBool, vBoolDecl, VInductDecl.indTypeExpr, VExpr.foralls] using h0)
  have hFalseC : envLqb0Res.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩ := by
    have h0 :=
      (addInduct_const_lookup vBoolDecl_wf).2.1 0 (by simp [vBoolDecl]) 0 (by simp [vBoolDecl])
    exact (VEnv.le_trans envBool_le_envPreludeFullStd3 envPreludeFullStd3_le_envLqb0Res).1 _ _
      (by simpa [envBool, vBoolDecl, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps,
        VExpr.bvars, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams] using h0)
  have hTrueC : envLqb0Res.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
    have h0 :=
      (addInduct_const_lookup vBoolDecl_wf).2.1 0 (by simp [vBoolDecl]) 1 (by simp [vBoolDecl])
    exact (VEnv.le_trans envBool_le_envPreludeFullStd3 envPreludeFullStd3_le_envLqb0Res).1 _ _
      (by simpa [envBool, vBoolDecl, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps,
        VExpr.bvars, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams] using h0)
  have hLiftBool : ∀ c, vNameRoot c = some "Bool".toUTF8.toList →
      budBool8.okConst c [] → budLqb0Res8.okConst c [] := fun c hc hok => by
    have hProdR : ∀ nm ∈ vProdDecl.allDeclaredNames, vNameRoot nm = some "Prod".toUTF8.toList :=
      allDeclNames_root_of fun it hit => by
        simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩
    have hPUnitR : ∀ nm ∈ vPUnitDecl.allDeclaredNames,
        vNameRoot nm = some "PUnit".toUTF8.toList :=
      allDeclNames_root_of fun it hit => by
        simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩
    have hFalseR : ∀ nm ∈ vFalseDecl.allDeclaredNames,
        vNameRoot nm = some "False".toUTF8.toList :=
      allDeclNames_root_of fun it hit => by
        simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun _ hx => nomatch hx⟩
    have hTrueR : ∀ nm ∈ vTrueDecl.allDeclaredNames, vNameRoot nm = some "True".toUTF8.toList :=
      allDeclNames_root_of fun it hit => by
        simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩
    have h1 := addInductBudget_okConst_ne_root (InBound := fun k => k ≤ 8)
      (bud := budBool8) (decl := vProdDecl) (okInd := okLe6) hc hProdR (by decide) hok
    have h2 := addInductBudget_okConst_ne_root (InBound := fun k => k ≤ 8)
      (bud := budProd8) (decl := vPUnitDecl) (okInd := okLe6) hc hPUnitR (by decide) h1
    have h3 := addInductBudget_okConst_ne_root (InBound := fun k => k ≤ 8)
      (bud := budPUnit8) (decl := vFalseDecl) (okInd := fun _ => True) hc hFalseR (by decide) h2
    have h4 := addInductBudget_okConst_ne_root (InBound := fun k => k ≤ 8)
      (bud := budFalse8) (decl := vTrueDecl) (okInd := fun _ => True) hc hTrueR (by decide) h3
    have hneId : c ≠ vNameId := fun h => by
      subst h; simp [vNameId, VName.mkStr1, vNameRoot] at hc
      exact (by decide : "id" ≠ "Bool") (String.toUTF8_toList_inj hc)
    have hneIdRfl : c ≠ vNameIdRfl := fun h => by
      subst h; simp [vNameIdRfl, VName.mkStr1, vNameRoot] at hc
      exact (by decide : "id_rfl" ≠ "Bool") (String.toUTF8_toList_inj hc)
    have h5 : budPrelude8.okConst c [] := by
      simp only [budPrelude8, budId8, hneId, hneIdRfl, ↓reduceIte]; exact h4
    exact budPreludeFullStd3_lift_to_lqb0Res8 hc (by decide) (by decide) (by decide)
      (budPrelude8_lift_to_fullStd3_8 hc (by decide) (by decide) (by decide) (by decide) (by decide)
        h5)
  have hResLk := addInduct_const_lookup vResDecl_wf_lqb0
  have hResC : envLqb0Res.constants vNameRes =
      some ⟨0, .forallE (.sort (.succ .zero)) (.sort (.succ .zero))⟩ := by
    simpa [envLqb0Res, vResDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
      hResLk.1 0 (by simp [vResDecl])
  have hResRecC : envLqb0Res.constants vNameRes.mkRec =
      some ⟨1, vResDecl.recTypeExpr 0 vResDecl.types[0]⟩ := by
    simpa [envLqb0Res, vResDecl, VInductDecl.recUvars] using hResLk.2.2 0 (by simp [vResDecl])
  have hOkBool : budLqb0Res8.okConst vNameBool [] :=
    hLiftBool vNameBool rfl (by simp [budBool8, addInductBudget, VInductDecl.indNames, vBoolDecl])
  have hOkFalse : budLqb0Res8.okConst vNameBoolFalse [] :=
    hLiftBool vNameBoolFalse rfl
      (by simp [budBool8, addInductBudget, VInductDecl.indNames, vBoolDecl])
  have hOkTrue : budLqb0Res8.okConst vNameBoolTrue [] :=
    hLiftBool vNameBoolTrue rfl
      (by simp [budBool8, addInductBudget, VInductDecl.indNames, vBoolDecl])
  have hOkRes : budLqb0Res8.okConst vNameRes [] := by
    simp [budLqb0Res8, addInductBudget, VInductDecl.indNames, vResDecl]
  have hOkResRec : budLqb0Res8.okConst vNameRes.mkRec [1] := by
    have hne0 : vNameRes.mkRec ≠ vNameRes := VName.mkStr2_ne_mkStr1 "Res" "rec" "Res"
    have hne1 : vNameRes.mkRec ≠ vNameResOk := VName.mkStr2_ne_of_snd_ne (by decide)
    have hne2 : vNameRes.mkRec ≠ vNameResStuck := VName.mkStr2_ne_of_snd_ne (by decide)
    have hne3 : vNameRes.mkRec ≠ vNameResOutOfFuel := VName.mkStr2_ne_of_snd_ne (by decide)
    have h1 : (vResDecl.indNames.contains vNameRes.mkRec ||
        (vResDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
          vNameRes.mkRec) = false := by
      simp [VInductDecl.indNames, vResDecl, hne0, hne1, hne2, hne3]
    have h2 : (vResDecl.types.map fun it => it.name.mkRec).contains vNameRes.mkRec = true := by
      simp [vResDecl]
    dsimp only [budLqb0Res8, addInductBudget]
    rw [h1, h2]; exact ⟨trivial, by decide⟩
  let Γ1 : List VExpr := [.sort (.succ .zero)]
  let Γ2 : List VExpr := [.app (.const vNameRes []) (.bvar 0), .sort (.succ .zero)]
  have hSort1 : HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) []
      (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
    .sortDF trivial trivial (fun _ => rfl) (by decide)
  have hResTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ
      (.const vNameRes []) (.forallE (.sort (.succ .zero)) (.sort (.succ .zero))) := fun Γ =>
    .constDF hResC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkRes
  have hResA1 : HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ1
      (.app (.const vNameRes []) (.bvar 0)) (.sort (.succ .zero)) :=
    .appDF (hResTy Γ1) (.bvar .zero)
  have hResA2 : HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ2
      (.app (.const vNameRes []) (.bvar 1)) (.sort (.succ .zero)) :=
    .appDF (hResTy Γ2) (.bvar (.succ .zero))
  have hBoolTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ
      (.const vNameBool []) (.sort (.succ .zero)) := fun Γ =>
    .constDF hBoolC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkBool
  have hFalseTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ
      (.const vNameBoolFalse []) (.const vNameBool []) := fun Γ =>
    .constDF hFalseC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkFalse
  have hTrueTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ
      (.const vNameBoolTrue []) (.const vNameBool []) := fun Γ =>
    .constDF hTrueC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkTrue
  let mot := VExpr.lam (.app (.const vNameRes []) (.bvar 1)) (.const vNameBool [])
  have hMotTy : HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ2 mot
      (.forallE (.app (.const vNameRes []) (.bvar 1)) (.sort (.succ .zero))) :=
    .lamDF (by decide) hResA2 (hBoolTy _)
  have hBetaMot : ∀ (Γ : List VExpr) (a : VExpr),
      HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ
        (.app (.const vNameRes []) (.bvar (Γ.length - 1))) (.sort (.succ .zero)) →
      HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ a
        (.app (.const vNameRes []) (.bvar (Γ.length - 1))) →
      IsDefEqB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ
        (.app (.lam (.app (.const vNameRes []) (.bvar (Γ.length - 1))) (.const vNameBool [])) a)
        (.const vNameBool []) (.sort (.succ .zero)) := fun Γ a hRA ha =>
    .beta (u := .succ .zero) (by decide) hRA (hBoolTy _) ha
  have hResOkC : envLqb0Res.constants vNameResOk =
      some ⟨0, .forallE (.sort (.succ .zero))
        (.forallE (.bvar 0) (.app (.const vNameRes []) (.bvar 1)))⟩ := by
    simpa [envLqb0Res, vResDecl, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps,
      VExpr.bvars, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams] using
      hResLk.2.1 0 (by simp [vResDecl]) 0 (by simp [vResDecl])
  have hResStC : envLqb0Res.constants vNameResStuck =
      some ⟨0, .forallE (.sort (.succ .zero)) (.app (.const vNameRes []) (.bvar 0))⟩ := by
    simpa [envLqb0Res, vResDecl, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps,
      VExpr.bvars, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams] using
      hResLk.2.1 0 (by simp [vResDecl]) 1 (by simp [vResDecl])
  have hResOofC : envLqb0Res.constants vNameResOutOfFuel =
      some ⟨0, .forallE (.sort (.succ .zero)) (.app (.const vNameRes []) (.bvar 0))⟩ := by
    simpa [envLqb0Res, vResDecl, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps,
      VExpr.bvars, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams] using
      hResLk.2.1 0 (by simp [vResDecl]) 2 (by simp [vResDecl])
  have hOkResOk : budLqb0Res8.okConst vNameResOk [] := by
    simp [budLqb0Res8, addInductBudget, VInductDecl.indNames, vResDecl]
  have hOkResSt : budLqb0Res8.okConst vNameResStuck [] := by
    simp [budLqb0Res8, addInductBudget, VInductDecl.indNames, vResDecl]
  have hOkResOof : budLqb0Res8.okConst vNameResOutOfFuel [] := by
    simp [budLqb0Res8, addInductBudget, VInductDecl.indNames, vResDecl]
  have hRecTy : HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ2
      (.const vNameRes.mkRec [.succ .zero])
      ((vResDecl.recTypeExpr 0 vResDecl.types[0]).instL [.succ .zero]) :=
    .constDF hResRecC rfl rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hOkResRec)
  have hMinorOk : HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ2
      (.lam (.bvar 1) (.const vNameBoolTrue []))
      (.forallE (.bvar 1)
        (.app (mot.liftN 1 0) (VExpr.apps (.const vNameResOk []) [.bvar 2, .bvar 0]))) := by
    let Γ3 : List VExpr := .bvar 1 :: Γ2
    have hResA3 : HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ3
        (.app (.const vNameRes []) (.bvar 2)) (.sort (.succ .zero)) :=
      .appDF (hResTy Γ3) (.bvar (.succ (.succ .zero)))
    have hOkApp : HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ3
        (VExpr.apps (.const vNameResOk []) [.bvar 2, .bvar 0])
        (.app (.const vNameRes []) (.bvar 2)) :=
      .appDF
        (.appDF (.constDF hResOkC rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
          hOkResOk) (.bvar (.succ (.succ .zero))))
        (.bvar .zero)
    have hB := hBetaMot Γ3 (VExpr.apps (.const vNameResOk []) [.bvar 2, .bvar 0]) hResA3 hOkApp
    exact .lamDF (by decide) (.bvar (.succ .zero)) (.defeq (by decide) (.symm hB) (hTrueTy Γ3))
  have hMinorSt : HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ2
      (.const vNameBoolFalse []) (.app mot (.app (.const vNameResStuck []) (.bvar 1))) := by
    have hStApp : HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ2
        (.app (.const vNameResStuck []) (.bvar 1)) (.app (.const vNameRes []) (.bvar 1)) :=
      .appDF
        (.constDF hResStC rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hOkResSt)
        (.bvar (.succ .zero))
    have hB := hBetaMot Γ2 (.app (.const vNameResStuck []) (.bvar 1)) hResA2 hStApp
    exact .defeq (by decide) (.symm hB) (hFalseTy Γ2)
  have hMinorOof : HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ2
      (.const vNameBoolFalse []) (.app mot (.app (.const vNameResOutOfFuel []) (.bvar 1))) := by
    have hOofApp : HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ2
        (.app (.const vNameResOutOfFuel []) (.bvar 1)) (.app (.const vNameRes []) (.bvar 1)) :=
      .appDF
        (.constDF hResOofC rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hOkResOof)
        (.bvar (.succ .zero))
    have hB := hBetaMot Γ2 (.app (.const vNameResOutOfFuel []) (.bvar 1)) hResA2 hOofApp
    exact .defeq (by decide) (.symm hB) (hFalseTy Γ2)
  have hBodyMot : HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ2
      (VExpr.apps (.const vNameRes.mkRec [.succ .zero])
        [.bvar 1, mot, .lam (.bvar 1) (.const vNameBoolTrue []),
         .const vNameBoolFalse [], .const vNameBoolFalse [], .bvar 0])
      (.app mot (.bvar 0)) :=
    .appDF (.appDF (.appDF (.appDF (.appDF (.appDF hRecTy (.bvar (.succ .zero))) hMotTy)
      hMinorOk) hMinorSt) hMinorOof) (.bvar .zero)
  have hBody : HasTypeB (fun k => k ≤ 8) budLqb0Res8 envLqb0Res 0 (fun _ => 0) Γ2
      (VExpr.apps (.const vNameRes.mkRec [.succ .zero])
        [.bvar 1, mot, .lam (.bvar 1) (.const vNameBoolTrue []),
         .const vNameBoolFalse [], .const vNameBoolFalse [], .bvar 0])
      (.const vNameBool []) :=
    .defeq (by decide) (hBetaMot Γ2 (.bvar 0) hResA2 (.bvar .zero)) hBodyMot
  exact .lamDF (by decide) hSort1 (.lamDF (by decide) hResA1 hBody)

/-- Bounded (`Sort 0 .. Sort 8`) well-formedness of `envLqb0Base` (`<= std3`, `0` extra axioms). -/
theorem envLqb0Base_wfStd3B8 : WFStd3B (fun k => k ≤ 8) budLqb0Base8 envLqb0Base := by
  have hExWFB : InductWFB (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3
      vExistsDecl okLe6 := by
    refine ⟨vExistsDecl_wf_fullStd3, fun us hlen hok => ?_⟩
    match us, hlen with
    | [u], _ =>
      have hu : u ≤ 6 := hok u List.mem_cons_self
      refine ⟨by simp [vExistsDecl, VLevel.eval], ?_,
        fun it hit => by
          simp only [vExistsDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
          subst hit; exact .nil,
        fun it hit c hc => ?_⟩
      · exact .cons (by simp [VLevel.eval]; omega)
          (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) (by simp [VLevel.eval]; omega))
          (.cons (by
              simp only [VLevel.eval, List.getD_cons_zero, Nat.add_eq_zero_iff, Nat.one_ne_zero,
                and_false, ↓reduceIte]
              have hm : Nat.max u (0 + 1) ≤ 6 := Nat.max_le.mpr ⟨hu, by decide⟩
              omega)
            (.forallEDF (by simp [VLevel.eval]; omega) (by simp [VLevel.eval])
              (.bvar .zero) (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])))
            .nil)
      · simp only [vExistsDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        have hF1 : HasTypeB (fun k => k ≤ 8)
            (addIndTypesBudget budPreludeFullStd3_8 vExistsDecl okLe6)
            (vExistsDecl.addIndTypes envPreludeFullStd3) 1 (fun i => [u].getD i 0)
            [.bvar 1, .forallE (.bvar 0) (.sort .zero), .sort (.param 0)]
            (.app (.bvar 1) (.bvar 0)) (.sort .zero) :=
          .appDF (.bvar (A := .forallE (.bvar 2) (.sort .zero)) (.succ .zero)) (.bvar .zero)
        exact ⟨.cons Nat.zero_lt_one (Or.inr fun _ => rfl) (by simp [VLevel.eval]; omega)
          (.bvar (.succ .zero)) (Or.inl rfl)
          (.cons trivial (Or.inr fun _ => rfl) (by simp [VLevel.eval]) hF1 (Or.inl rfl) .nil),
          .nil⟩
  have hExB : WFStd3B (fun k => k ≤ 8) budLqb0Exists8 envLqb0Exists :=
    .decl nv_prelude_fullStd3_wfStd3B8 (.induct hExWFB
      (respectsStdHooks_of_root_ne vExistsDecl_allRoots
        (by decide) (by decide) (by decide) (by decide) (by decide)))
  have hListWFB : InductWFB (fun k => k ≤ 8) budLqb0Exists8 envLqb0Exists
      vListDecl (fun _ => True) := by
    refine ⟨vListDecl_wf_lqb0, fun us hlen _ => ?_⟩
    have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
    refine ⟨by simp [vListDecl, VLevel.eval],
      .cons (by decide) (.sortDF trivial trivial (fun _ => rfl) (by decide)) .nil,
      fun it hit => by
        simp only [vListDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        subst hit; exact .nil,
      fun it hit c hc => ?_⟩
    simp only [vListDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨.nil, .nil⟩
    · have hListLk : (vListDecl.addIndTypes envLqb0Exists).constants vNameList =
          some ⟨0, .forallE (.sort (.succ .zero)) (.sort (.succ .zero))⟩ := by
        simp [VInductDecl.addIndTypes, vListDecl, VEnv.addConstRaw, VInductDecl.indTypeExpr,
          VExpr.foralls]
      have hOkList : (addIndTypesBudget budLqb0Exists8 vListDecl (fun _ => True)).okConst
          vNameList [] := by simp [addIndTypesBudget, VInductDecl.indNames, vListDecl]
      have hListApp : HasTypeB (fun k => k ≤ 8)
          (addIndTypesBudget budLqb0Exists8 vListDecl (fun _ => True))
          (vListDecl.addIndTypes envLqb0Exists) 0 (fun _ => 0) [.bvar 0, .sort (.succ .zero)]
          (.app (.const vNameList []) (.bvar 1)) (.sort (.succ .zero)) :=
        .appDF (.constDF hListLk rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
          hOkList) (.bvar (.succ .zero))
      have hpos1 : vListDecl.IsPosField 1 (.app (.const vNameList []) (.bvar 1)) := by
        right
        simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
          VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
          VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.getAppFn,
          VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vListDecl]
      exact ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) (by decide) (.bvar .zero) (Or.inl rfl)
        (.cons trivial (Or.inl fun _ => Nat.le_refl _) (by decide) hListApp hpos1 .nil), .nil⟩
  have hListB : WFStd3B (fun k => k ≤ 8) budLqb0List8 envLqb0List :=
    .decl hExB (.induct hListWFB
      (respectsStdHooks_of_root_ne vListDecl_allRoots
        (by decide) (by decide) (by decide) (by decide) (by decide)))
  have hResWFB : InductWFB (fun k => k ≤ 8) budLqb0List8 envLqb0List vResDecl (fun _ => True) := by
    refine ⟨vResDecl_wf_lqb0, fun us hlen _ => ?_⟩
    have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
    refine ⟨by simp [vResDecl, VLevel.eval],
      .cons (by decide) (.sortDF trivial trivial (fun _ => rfl) (by decide)) .nil,
      fun it hit => by
        simp only [vResDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        subst hit; exact .nil,
      fun it hit c hc => ?_⟩
    simp only [vResDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) (by decide)
        (.bvar .zero) (Or.inl rfl) .nil, .nil⟩
    · exact ⟨.nil, .nil⟩
    · exact ⟨.nil, .nil⟩
  have hResB : WFStd3B (fun k => k ≤ 8) budLqb0Res8 envLqb0Res :=
    .decl hListB (.induct hResWFB
      (respectsStdHooks_of_root_ne vResDecl_allRoots
        (by decide) (by decide) (by decide) (by decide) (by decide)))
  have hBoolIn : (envLqb0Res.constants vNameBool).isNone = false := by
    have h0 := (addInduct_const_lookup vBoolDecl_wf).1 0 (by simp [vBoolDecl])
    rw [(VEnv.le_trans envBool_le_envPreludeFullStd3 envPreludeFullStd3_le_envLqb0Res).1 _ _
      (by simpa [envBool, vBoolDecl] using h0)]; rfl
  have hFalseIn : (envLqb0Res.constants vNameBoolFalse).isNone = false := by
    have h0 :=
      (addInduct_const_lookup vBoolDecl_wf).2.1 0 (by simp [vBoolDecl]) 0 (by simp [vBoolDecl])
    rw [(VEnv.le_trans envBool_le_envPreludeFullStd3 envPreludeFullStd3_le_envLqb0Res).1 _ _
      (by simpa [envBool, vBoolDecl] using h0)]; rfl
  have hTrueIn : (envLqb0Res.constants vNameBoolTrue).isNone = false := by
    have h0 :=
      (addInduct_const_lookup vBoolDecl_wf).2.1 0 (by simp [vBoolDecl]) 1 (by simp [vBoolDecl])
    rw [(VEnv.le_trans envBool_le_envPreludeFullStd3 envPreludeFullStd3_le_envLqb0Res).1 _ _
      (by simpa [envBool, vBoolDecl] using h0)]; rfl
  have hResIn : (envLqb0Res.constants vNameRes).isNone = false := by
    rw [show envLqb0Res.constants vNameRes = _ from by
      simpa [envLqb0Res, vResDecl] using (addInduct_const_lookup vResDecl_wf_lqb0).1 0
        (by simp [vResDecl])]; rfl
  have hResRecIn : (envLqb0Res.constants vNameRes.mkRec).isNone = false := by
    rw [show envLqb0Res.constants vNameRes.mkRec = _ from by
      simpa [envLqb0Res, vResDecl] using (addInduct_const_lookup vResDecl_wf_lqb0).2.2 0
        (by simp [vResDecl])]; rfl
  have hTyUses : vResIsOkType.hasConst (fun n => (envLqb0Res.constants n).isNone) = false := by
    simp [vResIsOkType, VExpr.hasConst, hResIn, hBoolIn]
  have hValUses : vResIsOkVal.hasConst (fun n => (envLqb0Res.constants n).isNone) = false := by
    simp [vResIsOkVal, VExpr.apps, VExpr.hasConst, hResRecIn, hResIn, hBoolIn, hTrueIn, hFalseIn]
  have hHooks : RespectsStdHooks (.defn vNameResIsOk 0 vResIsOkType vResIsOkVal) :=
    respectsStdHooks_of_root_ne (root := "Res")
      (fun nm hm => by simp only [declDeclaredNames, List.mem_singleton] at hm; subst hm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact .decl hResB (.defn envLqb0Res_resIsOk_none hHooks
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    hTyUses hValUses
    (fun c us hne hok => by simp [budLqb0Base8, hne] at hok; exact hok)
    (fun df us hne hok => by
      have hne' : df ≠ vResIsOkDefEq := hne
      simp only [budLqb0Base8, hne', ↓reduceIte] at hok; exact hok)
    (fun us hlen _ => by
      have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
      have hv0 : (fun i => ([] : List Nat).getD i 0) = (fun _ => 0) := by funext i; rfl
      rw [hv0]; exact vResIsOkVal_hasTypeB_lqb0Res8))

/-- Unbounded `WFStd3StdHooks` proof for `envLqb0Base`! -/
theorem envLqb0Base_wfStd3StdHooks : WFStd3StdHooks envLqb0Base := by
  have hEx := WFStd3StdHooks.decl (d := .induct vExistsDecl) nv_prelude_fullStd3_wfStd3StdHooks
    trivial
    (respectsStdHooks_of_root_ne vExistsDecl_allRoots
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (.induct vExistsDecl_wf_fullStd3)
  have hList := WFStd3StdHooks.decl (d := .induct vListDecl) hEx trivial
    (respectsStdHooks_of_root_ne vListDecl_allRoots
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (.induct vListDecl_wf_lqb0)
  have hRes := WFStd3StdHooks.decl (d := .induct vResDecl) hList trivial
    (respectsStdHooks_of_root_ne vResDecl_allRoots
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (.induct vResDecl_wf_lqb0)
  have hTySort : envLqb0Res.HasType 0 [] vResIsOkType
      (.sort (.imax (.succ (.succ .zero)) (.imax (.succ .zero) (.succ .zero)))) := by
    have hResC : envLqb0Res.constants vNameRes =
        some ⟨0, .forallE (.sort (.succ .zero)) (.sort (.succ .zero))⟩ := by
      simpa [envLqb0Res, vResDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
        (addInduct_const_lookup vResDecl_wf_lqb0).1 0 (by simp [vResDecl])
    have hBoolC : envLqb0Res.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := by
      have h0 := (addInduct_const_lookup vBoolDecl_wf).1 0 (by simp [vBoolDecl])
      exact (VEnv.le_trans envBool_le_envPreludeFullStd3 envPreludeFullStd3_le_envLqb0Res).1 _ _
        (by simpa [envBool, vBoolDecl, VInductDecl.indTypeExpr, VExpr.foralls] using h0)
    exact .forallEDF (VEnv.HasType.sort (l := .succ .zero) trivial)
      (.forallEDF (.appDF (VEnv.HasType.const hResC rfl (fun _ h => by cases h))
        (VEnv.HasType.bvar .zero))
        (VEnv.HasType.const hBoolC rfl (fun _ h => by cases h)))
  have hHooks : RespectsStdHooks (.defn vNameResIsOk 0 vResIsOkType vResIsOkVal) :=
    respectsStdHooks_of_root_ne (root := "Res")
      (fun nm hm => by simp only [declDeclaredNames, List.mem_singleton] at hm; subst hm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact .decl (d := .defn vNameResIsOk 0 vResIsOkType vResIsOkVal) hRes trivial hHooks
    (.defn envLqb0Res_resIsOk_none hTySort vResIsOkVal_hasTypeB_lqb0Res8.toIsDefEq
      (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide)))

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
#assert_std3 IsDefEqB.liftN
#assert_std3 IsDefEqB.subst
#assert_std3 IsDefEqB.substClosed
#assert_std3 IsDefEqB.closedN
#assert_std3 nv_prelude_fullStd3_wfStd3StdHooks
#assert_std3 vExistsDecl_wf_fullStd3
#assert_std3 vListDecl_wf_lqb0
#assert_std3 vResDecl_wf_lqb0
#assert_std3 vResIsOkVal_hasTypeB_lqb0Res8
#assert_std3 envLqb0Base_wfStd3B8
#assert_std3 envLqb0Base_wfStd3StdHooks

end LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
