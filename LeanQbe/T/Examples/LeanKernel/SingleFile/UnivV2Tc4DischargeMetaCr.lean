/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge — Shard 1b: General Non-Inductive Glued-Model CR/TypeUniq Metatheory
(`SingleFile/UnivV2Tc4DischargeMetaCr`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Generalizes `UnivMetaCrNormCastBase` / `UnivMetaCrNormTop` / `UnivGEnvIndDecl` to **100% of
non-inductive `axDecl` / `thmDecl` / `defnDecl` environments** (dropping BOTH `DefnRhsSynOk` and
`hNotIndTy` — so `def MyProp : Type := Prop`, `def MyFn : Type := Prop → Prop`, `def MyApp := f a`,
and `def idProp := fun A => A` are ALL supported with ZERO restrictions!):

1. **`V2NonIndDefEqSemInv` & `V2NonIndGEnvState`**: pure `@[expose] def` (`0` open structures!)
   recording `env.Closed`, `EnvUsesOnlyDeclared`, `DefEqsPiInvB`, `DefEqsLamInvCastB`,
   `const_ty_equiv`, ambient `GEnvModelOn`, and ambient `SemTyInvAt` on every `defn` RHS.
2. **Unconditional Non-Inductive CR/Normalization Suite** (at any `v` with `∀ i < U, 1 ≤ v i`,
   then transported downward to ANY `v` with `∀ i, v i ≤ 3` via `v2LiftPosVal` +
   `isDefEqCastB_down_val`!):
   - `v2ni_isDefEqB_type_uniq_wf` (full 13-rule Type Uniqueness on `CtxWfB`)
   - `v2ni_castB_to_topB` & `v2ni_castB_to_env_isDefEq` & `v2ni_hasTypeCastB_to_hasTypeB`
   - `v2ni_piDomTransfer` & `v2ni_betaOneSound` & `v2ni_pi_sort_disj` & `v2ni_pi_inj`
   - `v2ni_ctx_strengthen` (even across uninhabited binders like `False`!)
3. **Unconditional Non-Inductive Extension Combinators**:
   - `v2ni_empty`, `v2ni_addAx`, `v2ni_addThm`, `v2ni_addDefn` (taking ONLY `HasTypeB` /
     `HasTypeCastB` — ZERO `DefnRhsSynOk`, ZERO `hNotIndTy`, ZERO `HasTypeSynB`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeMetaCr

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeMeta

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4DischargeMetaCr leaked arch imports: {arch.toList}"

/-! ## 1. Private Helpers -/

private theorem ni_vLookup_det {Γ : List VExpr} {i : Nat} {A1 A2 : VExpr}
    (h1 : VLookup Γ i A1) (h2 : VLookup Γ i A2) : A1 = A2 := by
  induction h1 generalizing A2 with
  | zero => cases h2; rfl
  | succ _ ih => cases h2 with | succ h2' => exact congrArg (·.liftN 1 0) (ih h2')

private theorem ni_vLevel_params_inst (n : Nat) (ls : List VLevel) (hl : ls.length = n) :
    (VLevel.params n).map (VLevel.inst ls) = ls := by
  apply List.ext_getElem (by simp [VLevel.params, hl])
  intro i _ hi2
  simp [VLevel.params, VLevel.inst, List.getD, List.getElem?_eq_getElem hi2]

private theorem ni_vExpr_instL_params (n : Nat) (ls : List VLevel) (hl : ls.length = n)
    (c : VName) :
    (VExpr.const c (VLevel.params n)).instL ls = .const c ls := by
  simp [VExpr.instL, ni_vLevel_params_inst n ls hl]

private theorem ni_vExpr_instL_instL (ls1 ls2 : List VLevel) :
    ∀ e : VExpr, (e.instL ls1).instL ls2 = e.instL (ls1.map (VLevel.inst ls2))
  | .bvar _ => rfl
  | .sort l => by
    have haux : ∀ l : VLevel, (l.inst ls1).inst ls2 = l.inst (ls1.map (VLevel.inst ls2)) := by
      intro l; induction l with
      | zero => rfl
      | succ l ih => simp [VLevel.inst, ih]
      | max a b iha ihb | imax a b iha ihb => simp [VLevel.inst, iha, ihb]
      | param i =>
        simp only [VLevel.inst, List.getD, List.getElem?_map]
        cases ls1[i]? <;> rfl
    simp [VExpr.instL, haux]
  | .const c ls => by
    have haux : ∀ l : VLevel, (l.inst ls1).inst ls2 = l.inst (ls1.map (VLevel.inst ls2)) := by
      intro l; induction l with
      | zero => rfl
      | succ l ih => simp [VLevel.inst, ih]
      | max a b iha ihb | imax a b iha ihb => simp [VLevel.inst, iha, ihb]
      | param i =>
        simp only [VLevel.inst, List.getD, List.getElem?_map]
        cases ls1[i]? <;> rfl
    simp [VExpr.instL, List.map_map, Function.comp_def, haux]
  | .app f a => by
    simp [VExpr.instL, ni_vExpr_instL_instL ls1 ls2 f, ni_vExpr_instL_instL ls1 ls2 a]
  | .lam d b | .forallE d b => by
    simp [VExpr.instL, ni_vExpr_instL_instL ls1 ls2 d, ni_vExpr_instL_instL ls1 ls2 b]

private theorem ni_semTyInvAt_congr_T {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {M : VName → List VLevel → H.Val} {Γ ρ e T1 T2}
    (hEq : gEval H bud env U v M ρ T1 = gEval H bud env U v M ρ T2)
    (h : SemTyInvAt H bud env U v M Γ ρ e T1) :
    SemTyInvAt H bud env U v M Γ ρ e T2 := by
  refine ⟨fun i hi => ?_, fun l hl => ?_, fun c ls hc => ?_, fun f a hfa => ?_,
    fun A b hAb => ?_, fun A B hAB => ?_⟩
  · obtain ⟨A, hl, he⟩ := h.1 i hi; exact ⟨A, hl, hEq.symm.trans he⟩
  · exact hEq.symm.trans (h.2.1 l hl)
  · obtain ⟨ci, hci, he⟩ := h.2.2.1 c ls hc; exact ⟨ci, hci, hEq.symm.trans he⟩
  · obtain ⟨A, B, hf, ha, he⟩ := h.2.2.2.1 f a hfa; exact ⟨A, B, hf, ha, hEq.symm.trans he⟩
  · obtain ⟨u, B, hwu, hBu, hA, hb, he⟩ := h.2.2.2.2.1 A b hAb
    exact ⟨u, B, hwu, hBu, hA, hb, hEq.symm.trans he⟩
  · obtain ⟨u, w, hwu, hww, hBu, hBw, hA, hB, he⟩ := h.2.2.2.2.2 A B hAB
    exact ⟨u, w, hwu, hww, hBu, hBw, hA, hB, hEq.symm.trans he⟩

private theorem ni_ctxWfB_append_tail {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} :
    ∀ {pre : List VExpr}, CtxWfB InBound bud env U v (pre ++ Γ) → CtxWfB InBound bud env U v Γ
  | [], h => h
  | _ :: pre', .cons h _ _ => ni_ctxWfB_append_tail (pre := pre') h

private theorem ni_ctxWfB_conv_prefix {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed) :
    ∀ {u : VLevel} {Γ0 : List VExpr} {X1 X2 : VExpr},
      InBound (u.eval v) → TyEqGen InBound bud env U v u Γ0 X1 X2 →
      ∀ {pre : List VExpr},
        CtxWfB InBound bud env U v (pre ++ X1 :: Γ0) →
        CtxWfB InBound bud env U v (pre ++ X2 :: Γ0) := by
  intro u Γ0 X1 X2 hBu hX pre; induction pre with
  | nil =>
    intro hwf; cases hwf with
    | cons hwf0 _ _ =>
      obtain ⟨u', _, heq', hX2⟩ := hX.symm.hasType_l
      exact .cons hwf0 (heq' v ▸ hBu) hX2
  | cons C pre' ih =>
    intro hwf; cases hwf with
    | cons hwf' hBuC hC =>
      exact .cons (ih hwf') hBuC (hX.ctxConv_prefix hcl hBu (pre := pre') hC)

private theorem ni_isDefEqTopB_lam_dom {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed)
    {Γ : List VExpr} {A1 A2 b B1 B : VExpr} {u : VLevel}
    (hBu : InBound (u.eval v)) (hA : TyEqGen InBound bud env U v u Γ A1 A2)
    (hb : HasTypeB InBound bud env U v (A1 :: Γ) b B1)
    (hS : SpineTyEq InBound bud env U v (A1 :: Γ) B1 B) :
    IsDefEqTopB InBound bud env U v Γ (.lam A1 b) (.lam A2 b) (.forallE A1 B) := by
  have hAux : ∀ {X Y}, TyEqGen InBound bud env U v u Γ X Y →
      TyEqGen InBound bud env U v u Γ X A1 →
      IsDefEqTopB InBound bud env U v Γ (.lam X b) (.lam Y b) (.forallE A1 B) := by
    intro X Y hXY hXA1; induction hXY with
    | base hstep =>
      obtain ⟨l', _, heq', hd⟩ := hstep
      have hBl' : InBound (l'.eval v) := heq' v ▸ hBu
      have hbX := hXA1.symm.ctxConv_prefix hcl hBu (pre := []) hb
      have hSX := hS.ctxConvB InBound bud env U v hcl (.step (pre := []) hBu hXA1.symm)
      exact .ofB (.lamDF hBl' hd hbX) (.forallE hBu hXA1 hSX)
    | symm h1 ih => exact (ih (.trans h1 hXA1)).symm
    | trans h1 _ ih1 ih2 => exact .trans (ih1 hXA1) (ih2 (.trans h1.symm hXA1))
  exact hAux hA (.trans hA hA.symm)

private theorem ni_isDefEqTopB_lam_body {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {A1 B : VExpr} {u u1 : VLevel}
    (hBu : InBound (u.eval v)) (hBu1 : InBound (u1.eval v))
    (hA1 : HasTypeB InBound bud env U v Γ A1 (.sort u1))
    (htA : TyEqGen InBound bud env U v u Γ A1 A1)
    {y1 y2 : VExpr} (hy : IsDefEqTopB InBound bud env U v (A1 :: Γ) y1 y2 B) :
    IsDefEqTopB InBound bud env U v Γ (.lam A1 y1) (.lam A1 y2) (.forallE A1 B) := by
  generalize hG : A1 :: Γ = Γ' at hy
  induction hy with
  | ofB hb hS => subst hG; exact .ofB (.lamDF hBu1 hA1 hb) (.forallE hBu htA hS)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem ni_tyEqGen_mono_ambient {InBound : Nat → Prop} {bud budA : VBudget}
    {env envA : Spec.VEnv} (hAmb : AmbientExt bud env budA envA)
    {U : Nat} {v : Nat → Nat} {u : VLevel} {Γ : List VExpr} {e1 e2 : VExpr}
    (h : TyEqGen InBound bud env U v u Γ e1 e2) :
    TyEqGen InBound budA envA U v u Γ e1 e2 := by
  induction h with
  | base hst =>
    obtain ⟨l', hw, heq, hd⟩ := hst; exact .base ⟨l', hw, heq, isDefEqB_mono_ambient hAmb hd⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem ni_ctxLift_lookup_inv {k n : Nat} {Γ Γ' : List VExpr}
    (hl : CtxLift k n Γ Γ') :
    ∀ {i : Nat}, (if k ≤ i then i + n else i) < Γ'.length → ∃ A, VLookup Γ i A := by
  induction hl with
  | @zero n0 Γ0 Δ hlen =>
    intro i hlt
    simp only [Nat.zero_le, ↓reduceIte, List.length_append] at hlt
    have hi : i < Γ0.length := by omega
    have hEx : ∀ (L : List VExpr) (j : Nat), j < L.length → ∃ A, VLookup L j A := by
      intro L; induction L with
      | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
      | cons a as ihL =>
        intro j hj; cases j with
        | zero => exact ⟨a.liftN 1 0, .zero⟩
        | succ j' =>
          obtain ⟨A, hA⟩ := ihL j' (Nat.lt_of_succ_lt_succ hj); exact ⟨A.liftN 1 0, .succ hA⟩
    exact hEx Γ0 i hi
  | @succ k0 n0 Γ0 Γ0' B _ ih =>
    intro i hlt; cases i with
    | zero => exact ⟨B.liftN 1 0, .zero⟩
    | succ j =>
      have hlt' : (if k0 ≤ j then j + n0 else j) < Γ0'.length := by
        simp only [List.length_cons] at hlt
        by_cases hkj : k0 ≤ j
        · have hkj1 : k0 + 1 ≤ j + 1 := Nat.succ_le_succ hkj
          rw [ite_eq_left hkj1] at hlt; rw [ite_eq_left hkj]; omega
        · have hkj1 : ¬ k0 + 1 ≤ j + 1 := fun h => hkj (Nat.le_of_succ_le_succ h)
          rw [ite_eq_right hkj1] at hlt; rw [ite_eq_right hkj]; omega
      obtain ⟨A, hA⟩ := ih hlt'
      exact ⟨A.liftN 1 0, .succ hA⟩

/-! ## 2. General Non-Inductive Glued-Model State (`V2NonIndGEnvState`, `0` Open Structures!) -/

public section

/-- **Ambient Non-Inductive `SemTyInvAt` Invariant (`V2NonIndDefEqSemInv`):**
for every `df ∈ env.defeqs`:
1. `df` is a `defn` rule `df.lhs = .const c (VLevel.params df.uvars)` with
   `env.constants c = some ⟨df.uvars, df.type⟩`, AND
2. for EVERY ambient extension `(budA, envA)` and `GEnvModel H budA envA U v M`, `df.rhs.instL ls`
   satisfies `SemTyInvAt` (and `IsGType` on `.const`) — allowing ARBITRARY `defn` RHSs including
   `.sort`, `.forallE`, `.app`, `.lam`, and `.const`! -/
@[expose] def V2NonIndDefEqSemInv {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) : Prop :=
  ∀ df, env.defeqs df →
    ∃ c, df.lhs = .const c (VLevel.params df.uvars) ∧
      env.constants c = some ⟨df.uvars, df.type⟩ ∧
      ∀ (budA : VBudget) (envA : Spec.VEnv), AmbientExt bud env budA envA →
        ∀ (U : Nat) (v : Nat → Nat), (∀ i < U, 1 ≤ v i) →
        ∀ (M : VName → List VLevel → H.Val), GEnvModel H budA envA U v M →
        ∀ (ls : List VLevel), ls.length = df.uvars → (∀ l ∈ ls, l.WF U) →
          bud.okDefEq df (ls.map (VLevel.eval v)) →
          (∀ (Γ : List VExpr) (ρ : List H.Val), GEnvRel H budA envA U v M Γ ρ →
            SemTyInvAt H budA envA U v M Γ ρ (df.rhs.instL ls) (df.type.instL ls)) ∧
          (∀ c0 ls0, df.rhs.instL ls = .const c0 ls0 →
            ∃ ci0, envA.constants c0 = some ci0 ∧
              IsGType H budA envA U v (gEval H budA envA U v M [] (ci0.type.instL ls0)))

/-- **General Non-Inductive Glued-Model State (`V2NonIndGEnvState`, pure `def`, `0` structures!):**
replaces `GEnvIndState` for non-inductive streams (`axDecl`, `thmDecl`, `defnDecl`) with ZERO
`DefnRhsSynOk` and ZERO `hNotIndTy`! -/
@[expose] def V2NonIndGEnvState {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) : Prop :=
  env.Closed ∧
  EnvUsesOnlyDeclared env ∧
  DefEqsPiInvB InBound bud env ∧
  DefEqsLamInvCastB InBound bud env (fun _ _ _ _ _ _ => False) ∧
  (∀ {c ci ls1 ls2 U v}, (∀ i < U, 1 ≤ v i) →
    env.constants c = some ci → ls1.length = ci.uvars → ls2.length = ci.uvars →
    (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
    bud.okConst c (ls1.map (VLevel.eval v)) →
    ∃ u, InBound (u.eval v) ∧
      TyEqGen InBound bud env U v u [] (ci.type.instL ls1) (ci.type.instL ls2)) ∧
  (∀ (budA : VBudget) (envA : Spec.VEnv), AmbientExt bud env budA envA →
    ∀ (U : Nat) (v : Nat → Nat), (∀ i < U, 1 ≤ v i) →
      ∃ M : VName → List VLevel → H.Val,
        GEnvModelOn H budA envA env U v M ∧
        (∀ c ls1 ls2, (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
          M c ls1 = M c ls2)) ∧
  V2NonIndDefEqSemInv H bud env

/-! ## 3. Ambient `SemTyInvAt`, `GTypeEq`, Type Uniqueness, & 16-to-13 Embedding -/

/-- Ambient 6-constructor semantic type inversion for ANY `IsDefEqB` in `(bud, env)` evaluated in
any ambient extension `(budA, envA)` with `GEnvModel H budA envA U v M`! -/
theorem v2ni_isDefEqB_sem_type_inv_on {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env budA envA} (hSt : V2NonIndGEnvState H bud env)
    (hAmb : AmbientExt bud env budA envA)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H budA envA U v M)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    ∀ {ρ : List H.Val}, GEnvRel H budA envA U v M Γ ρ →
      SemTyInvAt H budA envA U v M Γ ρ e1 T ∧ SemTyInvAt H budA envA U v M Γ ρ e2 T := by
  have hclA := hAmb.envA_closed
  have hLift : ∀ {Δ a b A}, IsDefEqB InBound bud env U v Δ a b A →
      IsDefEqB InBound budA envA U v Δ a b A := fun hx => isDefEqB_mono_ambient hAmb hx
  induction h with
  | @bvar Γ0 i A hl =>
    intro ρ _
    have h1 : SemTyInvAt H budA envA U v M Γ0 ρ (.bvar i) A :=
      ⟨fun j hj => by injection hj with hji; subst hji; exact ⟨A, hl, rfl⟩,
       (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
       (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
    exact ⟨h1, h1⟩
  | symm _ ih => intro ρ hG; exact (ih hG).symm
  | trans _ _ ih1 ih2 => intro ρ hG; exact ⟨(ih1 hG).1, (ih2 hG).2⟩
  | @sortDF Γ0 l1 l2 hw1 hw2 heq hBs =>
    intro ρ _
    have hsucc : (VLevel.succ l1).Equiv (.succ l2) := fun ρ0 => by simp [VLevel.eval, heq ρ0]
    have hEqS := gSort_congr_lvl H budA envA U v (l1 := .succ l1) (l2 := .succ l2) hw1 hw2 hsucc hBs
    exact ⟨⟨(fun _ hc => nomatch hc),
      fun l hl => by injection hl with hll; subst hll; rfl,
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩,
      ⟨(fun _ hc => nomatch hc),
      fun l hl => by injection hl with hll; subst hll; exact hEqS,
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩⟩
  | @constDF Γ0 c ci ls1 ls2 hc hl1 hl2 hwf1 hwf2 hleq hok =>
    intro ρ _
    have hcA := hAmb.env_le.1 c ci hc
    have hcl1 : (ci.type.instL ls1).ClosedN 0 := VExpr.closedN_instL (hclA.1 c ci hcA).2
    have hEv1 := gEval_closed0 H budA envA U v M hcl1 ρ
    obtain ⟨u, _, hTyEq⟩ := hSt.2.2.2.2.1 hvPos hc hl1 hl2 hwf1 hwf2 hleq hok
    have hTyEqA := ni_tyEqGen_mono_ambient hAmb hTyEq
    have hEq12 := tyEqGen_gEval_eq H budA envA U v hclA hvPos hM .nil hTyEqA
    exact ⟨⟨(fun _ hc0 => nomatch hc0), (fun _ hc0 => nomatch hc0),
      fun c' ls' hEq => by
        injection hEq with hc' hls'; subst hc'; subst hls'; exact ⟨ci, hcA, hEv1⟩,
      (fun _ _ hc0 => nomatch hc0), (fun _ _ hc0 => nomatch hc0), (fun _ _ hc0 => nomatch hc0)⟩,
      ⟨(fun _ hc0 => nomatch hc0), (fun _ hc0 => nomatch hc0),
      fun c' ls' hEq => by
        injection hEq with hc' hls'; subst hc'; subst hls'; exact ⟨ci, hcA, hEv1.trans hEq12⟩,
      (fun _ _ hc0 => nomatch hc0), (fun _ _ hc0 => nomatch hc0), (fun _ _ hc0 => nomatch hc0)⟩⟩
  | @appDF Γ0 f1 f2 a1 a2 A B hf ha _ _ =>
    intro ρ hG
    have hfA := hLift hf; have haA := hLift ha
    have heqa := (gEval_sound_sem_isDefEqB H budA envA U v hclA hvPos hM haA hG).1
    exact ⟨⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      fun f a hEq => by
        injection hEq with hff haa; subst hff; subst haa
        exact ⟨A, B, IsDefEqB.refl_l hfA, IsDefEqB.refl_l haA,
          gEval_inst0 H budA envA U v M ρ a1 B⟩,
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩,
      ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      fun f a hEq => by
        injection hEq with hff haa; subst hff; subst haa
        exact ⟨A, B, IsDefEqB.refl_r hfA, IsDefEqB.refl_r haA,
          by rw [gEval_inst0 H budA envA U v M ρ a1 B, heqa]⟩,
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩⟩
  | @lamDF Γ0 A1 A2 b1 b2 B u hBu hA hb _ _ =>
    intro ρ hG
    have hAA := hLift hA; have hbA := hLift hb
    have hwu := isDefEqB_levelWF_type InBound budA envA U v hclA hG.ctxLevelWF hAA
    have heqA := (gEval_sound_sem_isDefEqB H budA envA U v hclA hvPos hM hAA hG).1
    have hb2 : HasTypeB InBound budA envA U v (A2 :: Γ0) b2 B :=
      isDefEqB_ctxConv_prefix_noWf hclA hBu hAA (pre := []) (IsDefEqB.refl_r hbA)
    exact ⟨⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      (fun _ _ hc => nomatch hc),
      fun A b hEq => by
        injection hEq with hAA' hbb; subst hAA'; subst hbb
        exact ⟨u, B, hwu, hBu, IsDefEqB.refl_l hAA, IsDefEqB.refl_l hbA, rfl⟩,
      (fun _ _ hc => nomatch hc)⟩,
      ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      (fun _ _ hc => nomatch hc),
      fun A b hEq => by
        injection hEq with hAA' hbb; subst hAA'; subst hbb
        exact ⟨u, B, hwu, hBu, IsDefEqB.refl_r hAA, hb2, by simp only [gEval, heqA]⟩,
      (fun _ _ hc => nomatch hc)⟩⟩
  | @forallEDF Γ0 A1 A2 B1 B2 u w hBu hBw hA hB _ _ =>
    intro ρ hG
    have hAA := hLift hA; have hBA := hLift hB
    have hwu := isDefEqB_levelWF_type InBound budA envA U v hclA hG.ctxLevelWF hAA
    have hww := isDefEqB_levelWF_type InBound budA envA U v hclA
      (.cons hG.ctxLevelWF (isDefEqB_levelWF hclA hAA).1) hBA
    have hB2 : HasTypeB InBound budA envA U v (A2 :: Γ0) B2 (.sort w) :=
      isDefEqB_ctxConv_prefix_noWf hclA hBu hAA (pre := []) (IsDefEqB.refl_r hBA)
    exact ⟨⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      fun A B hEq => by
        injection hEq with hAA' hBB; subst hAA'; subst hBB
        exact ⟨u, w, hwu, hww, hBu, hBw, IsDefEqB.refl_l hAA, IsDefEqB.refl_l hBA, rfl⟩⟩,
      ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      fun A B hEq => by
        injection hEq with hAA' hBB; subst hAA'; subst hBB
        exact ⟨u, w, hwu, hww, hBu, hBw, IsDefEqB.refl_r hAA, hB2, rfl⟩⟩⟩
  | @defeq Γ0 e1 e2 A B u hBu hAB he _ ihe =>
    intro ρ hG
    have heqAB := (gEval_sound_sem_isDefEqB H budA envA U v hclA hvPos hM (hLift hAB) hG).1
    obtain ⟨h1, h2⟩ := ihe hG
    exact ⟨ni_semTyInvAt_congr_T H budA envA U v heqAB h1,
           ni_semTyInvAt_congr_T H budA envA U v heqAB h2⟩
  | @beta Γ0 A b a B u hBu hA hb ha _ ihb iha =>
    intro ρ hG
    have hAA := hLift hA; have hbA := hLift hb; have haA := hLift ha
    have hwu := isDefEqB_levelWF_type InBound budA envA U v hclA hG.ctxLevelWF hAA
    obtain ⟨_, _, hmemA, hTyA⟩ := gEval_sound_sem_isDefEqB H budA envA U v hclA hvPos hM hAA hG
    simp only [gSpineCar, gEval, gEffCar_gSort H budA envA U v hwu hBu] at hmemA
    have hGA := isGType_of_mem_gSortCar H budA envA U v hBu hmemA
    obtain ⟨_, _, hmema, _⟩ := gEval_sound_sem_isDefEqB H budA envA U v hclA hvPos hM haA hG
    rw [gSpineCar_of_isGType H budA envA U v M hGA] at hmema
    have hGext : GEnvRel H budA envA U v M (A :: Γ0) (gEval H budA envA U v M ρ a :: ρ) :=
      .cons hG (isDefEqB_closedN hclA hAA).1 (isDefEqB_levelWF hclA hAA).1 hwu hBu hmemA
        (hTyA u hwu hBu hmemA).1 hmema
    have hL : SemTyInvAt H budA envA U v M Γ0 ρ (.app (.lam A b) a) (B.inst a 0) :=
      ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
       fun f x hEq => by
         injection hEq with hff hxx; subst hff; subst hxx
         exact ⟨A, B, .lamDF hBu hAA hbA, haA, gEval_inst0 H budA envA U v M ρ a B⟩,
       (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
    have hInvb := (ihb hGext).1
    have hInva := (iha hG).1
    have hR : SemTyInvAt H budA envA U v M Γ0 ρ (b.inst a 0) (B.inst a 0) := by
      cases b with
      | bvar j =>
        cases j with
        | zero =>
          simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero]
          obtain ⟨A0, hl0, hB0⟩ := hInvb.1 0 rfl; cases hl0
          rw [gEval_liftN_cons H budA envA U v M] at hB0
          have hBA : gEval H budA envA U v M ρ (B.inst a 0) = gEval H budA envA U v M ρ A := by
            rw [gEval_inst0 H budA envA U v M]; exact hB0
          exact ni_semTyInvAt_congr_T H budA envA U v hBA.symm hInva
        | succ k =>
          simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
          obtain ⟨A0, hlS, hB0⟩ := hInvb.1 (k + 1) rfl
          cases hlS with
          | succ hlk =>
            rw [gEval_liftN_cons H budA envA U v M] at hB0
            exact ⟨fun i hi => by
              injection hi with hii; subst hii
              exact ⟨_, hlk, by rw [gEval_inst0 H budA envA U v M]; exact hB0⟩,
              (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
              (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
      | sort l =>
        simp only [VExpr.inst]
        exact ⟨(fun _ hc => nomatch hc), fun l' hl => by
            injection hl with hll; subst hll
            rw [gEval_inst0 H budA envA U v M]; exact hInvb.2.1 l rfl,
          (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
          (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
      | const c ls =>
        simp only [VExpr.inst]
        obtain ⟨ci, hci, hB0⟩ := hInvb.2.2.1 c ls rfl
        exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), fun c' ls' hc => by
            injection hc with hcc hll; subst hcc; subst hll
            exact ⟨ci, hci, by rw [gEval_inst0 H budA envA U v M]; exact hB0⟩,
          (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
      | app f' x' =>
        simp only [VExpr.inst]
        obtain ⟨A', B', hf', hx', hB0⟩ := hInvb.2.2.2.1 f' x' rfl
        have hfS : HasTypeB InBound budA envA U v Γ0 (f'.inst a 0)
            (.forallE (A'.inst a 0) (B'.inst a 1)) := by
          simpa [HasTypeB, VExpr.inst] using IsDefEqB.subst0 hclA haA hf'
        have hxS : HasTypeB InBound budA envA U v Γ0 (x'.inst a 0) (A'.inst a 0) :=
          IsDefEqB.subst0 hclA haA hx'
        exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
          fun f0 x0 hEq => by
            injection hEq with hff hxx; subst hff; subst hxx
            refine ⟨A'.inst a 0, B'.inst a 1, hfS, hxS, ?_⟩
            rw [gEval_inst0 H budA envA U v M, hB0, ← gEval_inst0 H budA envA U v M,
              ← gEval_inst0 H budA envA U v M]
            have hSub := VExpr.inst_inst B' x' a 0 0 (Nat.le_refl 0)
            rw [hSub, gEval_inst0 H budA envA U v M],
          (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
      | lam A' b' =>
        simp only [VExpr.inst]
        obtain ⟨u', B', hwu', hBu', hA', hb', hB0⟩ := hInvb.2.2.2.2.1 A' b' rfl
        have hAS : HasTypeB InBound budA envA U v Γ0 (A'.inst a 0) (.sort u') := by
          simpa [HasTypeB, VExpr.inst] using IsDefEqB.subst0 hclA haA hA'
        have hbS : HasTypeB InBound budA envA U v (A'.inst a 0 :: Γ0) (b'.inst a 1)
            (B'.inst a 1) := IsDefEqB.subst hclA (.succ (.zero haA)) hb'
        exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
          (fun _ _ hc => nomatch hc), fun A0 b0 hEq => by
            injection hEq with hAA' hbb; subst hAA'; subst hbb
            refine ⟨u', B'.inst a 1, hwu', hBu', hAS, hbS, ?_⟩
            rw [gEval_inst0 H budA envA U v M, hB0, gEval_inst0 H budA envA U v M]
            exact gPi_congr H budA envA U v fun x _ =>
              (gEval_inst H budA envA U v M a B' [x] ρ).symm,
          (fun _ _ hc => nomatch hc)⟩
      | forallE A' B' =>
        simp only [VExpr.inst]
        obtain ⟨u', w', hwu', hww', hBu', hBw', hA', hB', hB0⟩ := hInvb.2.2.2.2.2 A' B' rfl
        have hAS : HasTypeB InBound budA envA U v Γ0 (A'.inst a 0) (.sort u') := by
          simpa [HasTypeB, VExpr.inst] using IsDefEqB.subst0 hclA haA hA'
        have hBS : HasTypeB InBound budA envA U v (A'.inst a 0 :: Γ0) (B'.inst a 1) (.sort w') := by
          simpa [HasTypeB, VExpr.inst] using IsDefEqB.subst hclA (.succ (.zero haA)) hB'
        exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
          (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), fun A0 B0 hEq => by
            injection hEq with hAA' hBB; subst hAA'; subst hBB
            exact ⟨u', w', hwu', hww', hBu', hBw', hAS, hBS,
              by rw [gEval_inst0 H budA envA U v M]; exact hB0⟩⟩
    exact ⟨hL, hR⟩
  | @eta Γ0 f A B u hBu hf hA ihf _ =>
    intro ρ hG
    have hfA := hLift hf; have hAA := hLift hA
    have hwu := isDefEqB_levelWF_type InBound budA envA U v hclA hG.ctxLevelWF hAA
    have hfw := IsDefEqB.weaken (B := A) hclA hfA
    have happ : HasTypeB InBound budA envA U v (A :: Γ0) (.app (f.liftN 1 0) (.bvar 0)) B := by
      have h1 := IsDefEqB.appDF hfw (.bvar .zero)
      rwa [vExpr_liftN_1_1_inst_bvar0] at h1
    exact ⟨⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      (fun _ _ hc => nomatch hc), fun A' b' hEq => by
        injection hEq with hAA' hbb; subst hAA'; subst hbb
        exact ⟨u, B, hwu, hBu, hAA, happ, rfl⟩,
      (fun _ _ hc => nomatch hc)⟩, (ihf hG).1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => intro ρ hG; exact ⟨(ih1 hG).1, (ih2 hG).1⟩
  | @extra Γ0 df ls hdf hl hwf hok =>
    intro ρ hG
    obtain ⟨c, hlhs, hci, hSem⟩ := hSt.2.2.2.2.2.2 df hdf
    have hcA := hAmb.env_le.1 c ⟨df.uvars, df.type⟩ hci
    have hclT : (df.type.instL ls).ClosedN 0 := VExpr.closedN_instL (hclA.1 c _ hcA).2
    have hEvT := gEval_closed0 H budA envA U v M hclT ρ
    have hL : SemTyInvAt H budA envA U v M Γ0 ρ (df.lhs.instL ls) (df.type.instL ls) := by
      rw [hlhs, ni_vExpr_instL_params df.uvars ls hl c]
      exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), fun c' ls' hc => by
        injection hc with hcc hll; subst hcc; subst hll; exact ⟨⟨df.uvars, df.type⟩, hcA, hEvT⟩,
        (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
    exact ⟨hL, (hSem budA envA hAmb U v hvPos M hM ls hl hwf hok).1 Γ0 ρ hG⟩

/-- Ambient `.const` `IsGType` extraction for ANY `IsDefEqB` in `(bud, env)`! -/
theorem v2ni_isDefEqB_const_isGType_on {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env budA envA} (hSt : V2NonIndGEnvState H bud env)
    (hAmb : AmbientExt bud env budA envA)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H budA envA U v M)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    (∀ c ls, e1 = .const c ls →
      ∃ ci, envA.constants c = some ci ∧
        IsGType H budA envA U v (gEval H budA envA U v M [] (ci.type.instL ls))) ∧
    (∀ c ls, e2 = .const c ls →
      ∃ ci, envA.constants c = some ci ∧
        IsGType H budA envA U v (gEval H budA envA U v M [] (ci.type.instL ls))) := by
  induction h with
  | bvar _ | sortDF _ _ _ _ | appDF _ _ _ _ | lamDF _ _ _ _ _ | forallEDF _ _ _ _ _ _ =>
    exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | @constDF _ c ci ls1 ls2 hc hl1 hl2 hw1 hw2 hleq hok =>
    have hcA := hAmb.env_le.1 c ci hc
    have hokA := (hAmb.const_iff c ci _ hc).mpr hok
    have hmeq : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) :=
      vLevel_listEquiv_map_eval hleq v
    refine ⟨fun c' ls' hEq => by
        injection hEq with hcc hll; subst hcc; subst hll
        obtain ⟨⟨u, _, hBu, hTu⟩, _⟩ := hM.const_ok hcA hl1 hw1 hokA
        exact ⟨ci, hcA, isGType_of_mem_gSortCar H budA envA U v hBu hTu⟩,
      fun c' ls' hEq => by
        injection hEq with hcc hll; subst hcc; subst hll
        obtain ⟨⟨u, _, hBu, hTu⟩, _⟩ := hM.const_ok hcA hl2 hw2 (hmeq ▸ hokA)
        exact ⟨ci, hcA, isGType_of_mem_gSortCar H budA envA U v hBu hTu⟩⟩
  | defeq _ _ _ _ ihe => exact ihe
  | @beta _ _ b a _ _ _ _ _ _ _ ihb iha =>
    refine ⟨(fun _ _ hc => nomatch hc), fun c ls hc => ?_⟩
    cases b with
    | bvar j =>
      cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hc
        exact iha.1 c ls hc
      | succ _ => simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hc
                  cases hc
    | const c0 ls0 => simp only [VExpr.inst] at hc; exact ihb.1 c ls hc
    | sort _ | app _ _ | lam _ _ | forallE _ _ => cases hc
  | eta _ _ _ ihf _ => exact ⟨(fun _ _ hc => nomatch hc), ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @extra _ df ls hdf hl hwf hok =>
    obtain ⟨c, hlhs, hci, hSem⟩ := hSt.2.2.2.2.2.2 df hdf
    have hcA := hAmb.env_le.1 c ⟨df.uvars, df.type⟩ hci
    have hdfA := hAmb.env_le.2 df hdf
    have hokA := (hAmb.defeq_iff df _ hdf).mpr hok
    obtain ⟨_, ⟨u, _, hBu, hTu⟩, _⟩ := hM.defeq_ok hdfA hl hwf hokA
    refine ⟨fun c' ls' hEq => by
        rw [hlhs, ni_vExpr_instL_params df.uvars ls hl c] at hEq
        injection hEq with hcc hll; subst hcc; subst hll
        exact ⟨⟨df.uvars, df.type⟩, hcA, isGType_of_mem_gSortCar H budA envA U v hBu hTu⟩,
      (hSem budA envA hAmb U v hvPos M hM ls hl hwf hok).2⟩

/-- Strong `GTypeEq` inversion on 13-rule `IsDefEqB` from `V2NonIndGEnvState` (ZERO
`DefEqsSynInvB`!). -/
theorem v2ni_isDefEqB_gTypeEq_inv {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    ∀ {ρ : List H.Val}, GEnvRel H bud env U v M Γ ρ →
      (∀ f a, e1 = .app f a → ∃ A B, HasTypeB InBound bud env U v Γ f (.forallE A B) ∧
        HasTypeB InBound bud env U v Γ a A ∧
        GTypeEq H bud env U v M ρ T (B.inst a 0)) ∧
      (∀ f a, e2 = .app f a → ∃ A B, HasTypeB InBound bud env U v Γ f (.forallE A B) ∧
        HasTypeB InBound bud env U v Γ a A ∧
        GTypeEq H bud env U v M ρ T (B.inst a 0)) ∧
      (∀ A b, e1 = .lam A b → ∃ u B, u.WF U ∧ InBound (u.eval v) ∧
        HasTypeB InBound bud env U v Γ A (.sort u) ∧
        HasTypeB InBound bud env U v (A :: Γ) b B ∧
        GTypeEq H bud env U v M ρ T (.forallE A B)) ∧
      (∀ A b, e2 = .lam A b → ∃ u B, u.WF U ∧ InBound (u.eval v) ∧
        HasTypeB InBound bud env U v Γ A (.sort u) ∧
        HasTypeB InBound bud env U v (A :: Γ) b B ∧
        GTypeEq H bud env U v M ρ T (.forallE A B)) := by
  have hcl := hSt.1
  have hAmb0 := AmbientExt.refl (bud := bud) hcl
  induction h with
  | bvar _ | sortDF _ _ _ _ | constDF _ _ _ _ _ _ _ | forallEDF _ _ _ _ _ _ =>
    intro ρ _
    exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
           (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | symm _ ih => intro ρ hG; obtain ⟨h1, h2, h3, h4⟩ := ih hG; exact ⟨h2, h1, h4, h3⟩
  | trans _ _ ih1 ih2 =>
    intro ρ hG
    obtain ⟨h1, _, h3, _⟩ := ih1 hG; obtain ⟨_, h2, _, h4⟩ := ih2 hG; exact ⟨h1, h2, h3, h4⟩
  | @appDF Γ0 f1 f2 a1 a2 A B hf ha _ _ =>
    intro ρ hG
    obtain ⟨_, hGTf, _, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hf hG
    obtain ⟨heqa, _, hmema, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM ha hG
    obtain ⟨_, _, hBuA, hAu, hB⟩ := hGTf
    have hGA := isGType_of_mem_gSortCar H bud env U v hBuA hAu
    rw [gSpineCar_of_isGType H bud env U v M hGA] at hmema
    refine ⟨fun f a hEq => by
        injection hEq with hff haa; subst hff; subst haa
        exact ⟨A, B, IsDefEqB.refl_l hf, IsDefEqB.refl_l ha, GTypeEq.refl H bud env U v M _ _⟩,
      fun f a hEq => by
        injection hEq with hff haa; subst hff; subst haa
        exact ⟨A, B, IsDefEqB.refl_r hf, IsDefEqB.refl_r ha,
          gTypeEq_inst_congr H bud env U v M (pre := []) heqa B (hB _ hmema)⟩,
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | @lamDF Γ0 A1 A2 b1 b2 B u hBu hA hb _ _ =>
    intro ρ hG
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hG.ctxLevelWF hA
    have heqA := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hA hG).1
    have hb2 : HasTypeB InBound bud env U v (A2 :: Γ0) b2 B :=
      isDefEqB_ctxConv_prefix_noWf hcl hBu hA (pre := []) (IsDefEqB.refl_r hb)
    refine ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      fun A b hEq => by
        injection hEq with hAA hbb; subst hAA; subst hbb
        exact ⟨u, B, hwu, hBu, IsDefEqB.refl_l hA, IsDefEqB.refl_l hb,
          GTypeEq.refl H bud env U v M _ _⟩,
      fun A b hEq => by
        injection hEq with hAA hbb; subst hAA; subst hbb
        exact ⟨u, B, hwu, hBu, IsDefEqB.refl_r hA, hb2,
          ⟨by simp only [gEval, heqA],
            fun _ => ⟨heqA, fun x _ => GTypeEq.refl H bud env U v M B _⟩⟩⟩⟩
  | @defeq Γ0 e1 e2 A B u hBu hAB he _ ihe =>
    intro ρ hG
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hG.ctxLevelWF hAB
    obtain ⟨heqAB, _, hmemA, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hAB hG
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu hBu] at hmemA
    have hGB : IsGType H bud env U v (gEval H bud env U v M ρ B) :=
      heqAB ▸ isGType_of_mem_gSortCar H bud env U v hBu hmemA
    obtain ⟨h1, h2, h3, h4⟩ := ihe hG
    have hCon : ∀ {X}, GTypeEq H bud env U v M ρ A X → GTypeEq H bud env U v M ρ B X := fun hAX =>
      GTypeEq.of_isGType H bud env U v hGB (heqAB.symm.trans (hAX.gEval_eq H bud env U v))
    exact ⟨fun f a h => let ⟨A', B', hf, ha, ht⟩ := h1 f a h; ⟨A', B', hf, ha, hCon ht⟩,
           fun f a h => let ⟨A', B', hf, ha, ht⟩ := h2 f a h; ⟨A', B', hf, ha, hCon ht⟩,
           fun A' b h => let ⟨u', B', h1', h2', h3', h4', ht⟩ := h3 A' b h
                         ⟨u', B', h1', h2', h3', h4', hCon ht⟩,
           fun A' b h => let ⟨u', B', h1', h2', h3', h4', ht⟩ := h4 A' b h
                         ⟨u', B', h1', h2', h3', h4', hCon ht⟩⟩
  | @beta Γ0 A b a B u hBu hA hb ha _ ihb iha =>
    intro ρ hG
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hG.ctxLevelWF hA
    obtain ⟨_, _, hmemA, hTyA⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hA hG
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu hBu] at hmemA
    have hGA := isGType_of_mem_gSortCar H bud env U v hBu hmemA
    obtain ⟨_, _, hmema, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM ha hG
    rw [gSpineCar_of_isGType H bud env U v M hGA] at hmema
    have hGext : GEnvRel H bud env U v M (A :: Γ0) (gEval H bud env U v M ρ a :: ρ) :=
      .cons hG (isDefEqB_closedN hcl hA).1 (isDefEqB_levelWF hcl hA).1 hwu hBu hmemA
        (hTyA u hwu hBu hmemA).1 hmema
    have hGTb := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hb hGext).2.1
    obtain ⟨h1b, _, h3b, _⟩ := ihb hGext; obtain ⟨h1a, _, h3a, _⟩ := iha hG
    have hGTEq_inst : ∀ {X Y : VExpr} {pre : List H.Val},
        GTypeSem H bud env U v M (pre ++ gEval H bud env U v M ρ a :: ρ) X →
        GTypeSem H bud env U v M (pre ++ gEval H bud env U v M ρ a :: ρ) Y →
        GTypeEq H bud env U v M (pre ++ gEval H bud env U v M ρ a :: ρ) X Y →
        GTypeEq H bud env U v M (pre ++ ρ) (X.inst a pre.length) (Y.inst a pre.length) := by
      intro X; induction X with
      | forallE C1 D1 _ ihD1 =>
        intro Y pre hGTX hGTY hXY
        by_cases hIs : IsGType H bud env U v
            (gEval H bud env U v M (pre ++ gEval H bud env U v M ρ a :: ρ) (.forallE C1 D1))
        · have hEvX := gEval_inst H bud env U v M a (.forallE C1 D1) pre ρ
          have hEvY := gEval_inst H bud env U v M a Y pre ρ
          exact GTypeEq.of_isGType H bud env U v (hEvX.symm ▸ hIs)
            (by rw [hEvX, hEvY]; exact hXY.gEval_eq H bud env U v)
        · cases Y with
          | forallE C2 D2 =>
            obtain ⟨hC, hD⟩ := hXY.2 hIs
            have hEvX := gEval_inst H bud env U v M a (.forallE C1 D1) pre ρ
            have hEvY := gEval_inst H bud env U v M a (.forallE C2 D2) pre ρ
            have hEvC1 := gEval_inst H bud env U v M a C1 pre ρ
            have hEvC2 := gEval_inst H bud env U v M a C2 pre ρ
            simp only [VExpr.inst] at hEvX hEvY ⊢
            refine ⟨by rw [hEvX, hEvY]; exact hXY.1, fun _ => ⟨by rw [hEvC1, hEvC2]; exact hC,
              fun x hx => ?_⟩⟩
            have hx' : H.mem x (gEffCar H bud env U v
                (gEval H bud env U v M (pre ++ gEval H bud env U v M ρ a :: ρ) C1)) := by
              rwa [← hEvC1]
            obtain ⟨_, _, _, _, hGTX_D⟩ := hGTX; obtain ⟨_, _, _, _, hGTY_D⟩ := hGTY
            have hrec := ihD1 (pre := x :: pre)
              (by simpa only [List.cons_append] using hGTX_D x hx')
              (by simpa only [List.cons_append] using hGTY_D x (hC ▸ hx'))
              (by simpa only [List.cons_append] using hD x hx')
            simpa only [List.cons_append, List.length_cons] using hrec
          | sort _ =>
            exact False.elim (hIs (hXY.symm ▸ isGType_gSort H bud env U v hGTY.1 hGTY.2))
          | bvar _ | const _ _ | app _ _ | lam _ _ =>
            obtain ⟨_, _, hBl2, hm2⟩ := hGTY
            exact False.elim (hIs (hXY.symm ▸ isGType_of_mem_gSortCar H bud env U v hBl2 hm2))
      | sort l =>
        intro Y pre hGTX _ hXY
        have hEvX := gEval_inst H bud env U v M a (.sort l) pre ρ
        have hEvY := gEval_inst H bud env U v M a Y pre ρ
        exact GTypeEq.of_isGType H bud env U v
          (hEvX.symm ▸ isGType_gSort H bud env U v hGTX.1 hGTX.2)
          (by rw [hEvX, hEvY]; exact hXY.gEval_eq H bud env U v)
      | bvar j =>
        intro Y pre hGTX _ hXY; obtain ⟨_, _, hBl, hml⟩ := hGTX
        have hEvX := gEval_inst H bud env U v M a (.bvar j) pre ρ
        have hEvY := gEval_inst H bud env U v M a Y pre ρ
        exact GTypeEq.of_isGType H bud env U v
          (hEvX.symm ▸ isGType_of_mem_gSortCar H bud env U v hBl hml)
          (by rw [hEvX, hEvY]; exact hXY.gEval_eq H bud env U v)
      | const c ls =>
        intro Y pre hGTX _ hXY; obtain ⟨_, _, hBl, hml⟩ := hGTX
        have hEvX := gEval_inst H bud env U v M a (.const c ls) pre ρ
        have hEvY := gEval_inst H bud env U v M a Y pre ρ
        exact GTypeEq.of_isGType H bud env U v
          (hEvX.symm ▸ isGType_of_mem_gSortCar H bud env U v hBl hml)
          (by rw [hEvX, hEvY]; exact hXY.gEval_eq H bud env U v)
      | app f' x' =>
        intro Y pre hGTX _ hXY; obtain ⟨_, _, hBl, hml⟩ := hGTX
        have hEvX := gEval_inst H bud env U v M a (.app f' x') pre ρ
        have hEvY := gEval_inst H bud env U v M a Y pre ρ
        exact GTypeEq.of_isGType H bud env U v
          (hEvX.symm ▸ isGType_of_mem_gSortCar H bud env U v hBl hml)
          (by rw [hEvX, hEvY]; exact hXY.gEval_eq H bud env U v)
      | lam A' b' =>
        intro Y pre hGTX _ hXY; obtain ⟨_, _, hBl, hml⟩ := hGTX
        have hEvX := gEval_inst H bud env U v M a (.lam A' b') pre ρ
        have hEvY := gEval_inst H bud env U v M a Y pre ρ
        exact GTypeEq.of_isGType H bud env U v
          (hEvX.symm ▸ isGType_of_mem_gSortCar H bud env U v hBl hml)
          (by rw [hEvX, hEvY]; exact hXY.gEval_eq H bud env U v)
    refine ⟨fun f x hEq => by
        injection hEq with hff hxx; subst hff; subst hxx
        exact ⟨A, B, .lamDF hBu hA hb, ha, GTypeEq.refl H bud env U v M _ _⟩,
      fun f x hEq => ?_, (fun _ _ hc => nomatch hc), fun A0 b0 hEq => ?_⟩
    · cases b with
      | bvar j =>
        cases j with
        | zero =>
          simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hEq
          obtain ⟨A', B', hf', hx', ht⟩ := h1a f x hEq
          obtain ⟨_, hl0, hB0⟩ :=
            (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM hb hGext).1.1 0 rfl
          cases hl0; rw [gEval_liftN_cons H bud env U v M] at hB0
          have hEqBA : gEval H bud env U v M ρ (B.inst a 0) = gEval H bud env U v M ρ A := by
            rw [gEval_inst0 H bud env U v M]; exact hB0
          exact ⟨A', B', hf', hx', GTypeEq.of_isGType H bud env U v (hEqBA.symm ▸ hGA)
            (hEqBA.trans (ht.gEval_eq H bud env U v))⟩
        | succ _ => simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hEq
                    cases hEq
      | sort _ | const _ _ | lam _ _ | forallE _ _ => cases hEq
      | app f' x' =>
        simp only [VExpr.inst] at hEq; injection hEq with hff hxx; subst hff; subst hxx
        obtain ⟨A', B', hf', hx', ht⟩ := h1b f' x' rfl
        have hGTapp := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM
          (.appDF hf' hx') hGext).2.1
        refine ⟨A'.inst a 0, B'.inst a 1,
          by simpa [HasTypeB, VExpr.inst] using IsDefEqB.subst0 hcl ha hf',
          IsDefEqB.subst0 hcl ha hx', ?_⟩
        rw [← VExpr.inst_inst B' x' a 0 0 (Nat.le_refl 0)]
        exact hGTEq_inst (pre := []) hGTb hGTapp ht
    · cases b with
      | bvar j =>
        cases j with
        | zero =>
          simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hEq
          obtain ⟨u', B', hwu', hBu', hA', hb', ht⟩ := h3a A0 b0 hEq
          obtain ⟨_, hl0, hB0⟩ :=
            (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM hb hGext).1.1 0 rfl
          cases hl0; rw [gEval_liftN_cons H bud env U v M] at hB0
          have hEqBA : gEval H bud env U v M ρ (B.inst a 0) = gEval H bud env U v M ρ A := by
            rw [gEval_inst0 H bud env U v M]; exact hB0
          exact ⟨u', B', hwu', hBu', hA', hb', GTypeEq.of_isGType H bud env U v (hEqBA.symm ▸ hGA)
            (hEqBA.trans (ht.gEval_eq H bud env U v))⟩
        | succ _ => simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hEq
                    cases hEq
      | sort _ | const _ _ | app _ _ | forallE _ _ => cases hEq
      | lam A' b' =>
        simp only [VExpr.inst] at hEq; injection hEq with hAA hbb; subst hAA; subst hbb
        obtain ⟨u', B', hwu', hBu', hA', hb', ht⟩ := h3b A' b' rfl
        have hGTlam := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM
          (.lamDF hBu' hA' hb') hGext).2.1
        refine ⟨u', B'.inst a 1, hwu', hBu',
          by simpa [HasTypeB, VExpr.inst] using IsDefEqB.subst0 hcl ha hA',
          IsDefEqB.subst hcl (.succ (.zero ha)) hb', ?_⟩
        simpa [VExpr.inst] using hGTEq_inst (pre := []) hGTb hGTlam ht
  | @eta Γ0 f A B u hBu hf hA ihf _ =>
    intro ρ hG
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hG.ctxLevelWF hA
    have hfw := IsDefEqB.weaken (B := A) hcl hf
    have happ : HasTypeB InBound bud env U v (A :: Γ0) (.app (f.liftN 1 0) (.bvar 0)) B := by
      have h1 := IsDefEqB.appDF hfw (.bvar .zero); rwa [vExpr_liftN_1_1_inst_bvar0] at h1
    obtain ⟨h1, _, h3, _⟩ := ihf hG
    exact ⟨(fun _ _ hc => nomatch hc), h1, fun A' b' hEq => by
      injection hEq with hAA hbb; subst hAA; subst hbb
      exact ⟨u, B, hwu, hBu, hA, happ, GTypeEq.refl H bud env U v M _ _⟩, h3⟩
  | proofIrrel _ _ _ _ ih1 ih2 =>
    intro ρ hG
    obtain ⟨h1, _, h3, _⟩ := ih1 hG; obtain ⟨h2, _, h4, _⟩ := ih2 hG; exact ⟨h1, h2, h3, h4⟩
  | @extra Γ0 df ls hdf hl hwf hok =>
    intro ρ hG
    obtain ⟨_, ⟨u, _, hBu, hTu⟩, _⟩ := hM.defeq_ok hdf hl hwf hok
    have hclT : (df.type.instL ls).ClosedN 0 := VExpr.closedN_instL (hcl.2 df hdf).2.2.2
    have hIsT : IsGType H bud env U v (gEval H bud env U v M ρ (df.type.instL ls)) := by
      rw [gEval_closed0 H bud env U v M hclT ρ]
      exact isGType_of_mem_gSortCar H bud env U v hBu hTu
    have hInv := v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM (.extra hdf hl hwf hok) hG
    exact ⟨fun f a h => let ⟨A, B, hf, ha, he⟩ := hInv.1.2.2.2.1 f a h
             ⟨A, B, hf, ha, GTypeEq.of_isGType H bud env U v hIsT
               (he.trans (gEval_inst0 H bud env U v M ρ a B).symm)⟩,
           fun f a h => let ⟨A, B, hf, ha, he⟩ := hInv.2.2.2.2.1 f a h
             ⟨A, B, hf, ha, GTypeEq.of_isGType H bud env U v hIsT
               (he.trans (gEval_inst0 H bud env U v M ρ a B).symm)⟩,
           fun A b h => let ⟨u', B, h1, h2, h3, h4, he⟩ := hInv.1.2.2.2.2.1 A b h
             ⟨u', B, h1, h2, h3, h4, GTypeEq.of_isGType H bud env U v hIsT he⟩,
           fun A b h => let ⟨u', B, h1, h2, h3, h4, he⟩ := hInv.2.2.2.2.2.1 A b h
             ⟨u', B, h1, h2, h3, h4, GTypeEq.of_isGType H bud env U v hIsT he⟩⟩

/-- **Unconditional 13-Rule Type Uniqueness on `CtxWfB` from `V2NonIndGEnvState` (ZERO
`DefEqsSynInvB`!).** -/
theorem v2ni_isDefEqB_type_uniq_wf {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M) :
    ∀ {e : VExpr} {Γ : List VExpr} {T1 T2 : VExpr},
      CtxWfB InBound bud env U v Γ →
      HasTypeB InBound bud env U v Γ e T1 →
      HasTypeB InBound bud env U v Γ e T2 →
      SpineTyEq InBound bud env U v Γ T1 T2 := by
  have hcl := hSt.1; have hAmb0 := AmbientExt.refl (bud := bud) hcl
  intro e; induction e with
  | bvar i =>
    intro Γ T1 T2 hwf h1 h2
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨A1, hl1, heq1⟩ :=
      (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM h1 hS0.to_envRel).1.1 i rfl
    obtain ⟨A2, hl2, heq2⟩ :=
      (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM h2 hS0.to_envRel).1.1 i rfl
    have hAeq := ni_vLookup_det hl1 hl2; subst hAeq
    obtain ⟨⟨u, _, hBu, hAu⟩, _, _⟩ := hS0.to_envRel.lookup H bud env U v hl1
    exact spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h1)
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h2)
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h1 hS0.to_envRel).2.1
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h2 hS0.to_envRel).2.1
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h1 hS0).1
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h2 hS0).1
      (heq1.symm ▸ isGType_of_mem_gSortCar H bud env U v hBu hAu) (heq1.trans heq2.symm)
  | sort l =>
    intro Γ T1 T2 hwf h1 h2
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    have heq1 :=
      (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM h1 hS0.to_envRel).1.2.1 l rfl
    have heq2 :=
      (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM h2 hS0.to_envRel).1.2.1 l rfl
    have hGT1 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h1 hS0.to_envRel).2.1
    have hIs1 : IsGType H bud env U v (gEval H bud env U v M ρ0 T1) := by
      cases T1 with
      | sort _ => exact isGType_gSort H bud env U v hGT1.1 hGT1.2
      | forallE _ _ => exact False.elim (gPi_ne_gSort H bud env U v _ _ (.succ l) heq1)
      | bvar _ | const _ _ | app _ _ | lam _ _ =>
        obtain ⟨u, _, hBu, hm⟩ := hGT1; exact isGType_of_mem_gSortCar H bud env U v hBu hm
    exact spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h1)
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h2)
      hGT1 (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h2 hS0.to_envRel).2.1
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h1 hS0).1
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h2 hS0).1
      hIs1 (heq1.trans heq2.symm)
  | const c ls =>
    intro Γ T1 T2 hwf h1 h2
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨ci1, hc1, heq1⟩ :=
      (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM h1 hS0.to_envRel).1.2.2.1 c ls rfl
    obtain ⟨ci2, hc2, heq2⟩ :=
      (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM h2 hS0.to_envRel).1.2.2.1 c ls rfl
    rw [hc1] at hc2; injection hc2 with hci; subst hci
    obtain ⟨ci3, hc3, hIsC⟩ := (v2ni_isDefEqB_const_isGType_on H hSt hAmb0 hvPos hM h1).1 c ls rfl
    rw [hc1] at hc3; injection hc3 with hci3; subst hci3
    exact spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h1)
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h2)
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h1 hS0.to_envRel).2.1
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h2 hS0.to_envRel).2.1
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h1 hS0).1
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h2 hS0).1
      (heq1.symm ▸ hIsC) (heq1.trans heq2.symm)
  | app f a ihf _ =>
    intro Γ T1 T2 hwf h1 h2
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨A1, B1, hf1, ha1, hgt1⟩ :=
      (v2ni_isDefEqB_gTypeEq_inv H hSt hvPos hM h1 hS0.to_envRel).1 f a rfl
    obtain ⟨A2, B2, hf2, ha2, hgt2⟩ :=
      (v2ni_isDefEqB_gTypeEq_inv H hSt hvPos hM h2 hS0.to_envRel).1 f a rfl
    have hPiEq := ihf hwf hf1 hf2
    have hB12 : SpineTyEq InBound bud env U v Γ (B1.inst a 0) (B2.inst a 0) := by
      cases hPiEq with
      | ofTy hBu hPi =>
        obtain ⟨_, _, _, _, _, hBw1, _, hB⟩ :=
          isDefEqB_pi_inj_wf H bud env U v hcl hvPos hM hSt.2.2.1 hwf hPi
        exact .ofTy hBw1 (hB.subst hcl (.zero ha1))
      | forallE _ _ hB => exact hB.subst0 InBound bud env U v hcl ha1
    have hGTEq12 := hB12.to_gTypeEq H bud env U v hcl hvPos hM hS0.to_envRel
    have hGTB1 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM
      (.appDF hf1 ha1) hS0.to_envRel).2.1
    have hGTB2 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM
      (.appDF hf2 ha2) hS0.to_envRel).2.1
    have hEqAll := GTypeEq.trans H bud env U v M hGTB2
      (GTypeEq.trans H bud env U v M hGTB1 hgt1 hGTEq12) (GTypeEq.symm H bud env U v M hgt2)
    exact spineTyEq_of_gTypeEq_id H bud env U v hcl hvPos hM hwf hS0
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h1)
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h2)
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h1 hS0.to_envRel).2.1
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h2 hS0.to_envRel).2.1
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h1 hS0).1
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h2 hS0).1 hEqAll
  | lam A b _ ihb =>
    intro Γ T1 T2 hwf h1 h2
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨u1, B1, hwu1, hBu1, hA1, hb1, hgt1⟩ :=
      (v2ni_isDefEqB_gTypeEq_inv H hSt hvPos hM h1 hS0.to_envRel).2.2.1 A b rfl
    obtain ⟨u2, B2, _, hBu2, hA2, hb2, hgt2⟩ :=
      (v2ni_isDefEqB_gTypeEq_inv H hSt hvPos hM h2 hS0.to_envRel).2.2.1 A b rfl
    have hB12 := ihb (.cons hwf hBu1 hA1) hb1 hb2
    have hPi12 : SpineTyEq InBound bud env U v Γ (.forallE A B1) (.forallE A B2) :=
      .forallE hBu1 (.base ⟨u1, hwu1, VLevel.equiv_refl _, hA1⟩) hB12
    have hGTEq12 := hPi12.to_gTypeEq H bud env U v hcl hvPos hM hS0.to_envRel
    have hGTP1 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM
      (.lamDF hBu1 hA1 hb1) hS0.to_envRel).2.1
    have hGTP2 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM
      (.lamDF hBu2 hA2 hb2) hS0.to_envRel).2.1
    have hEqAll := GTypeEq.trans H bud env U v M hGTP2
      (GTypeEq.trans H bud env U v M hGTP1 hgt1 hGTEq12) (GTypeEq.symm H bud env U v M hgt2)
    exact spineTyEq_of_gTypeEq_id H bud env U v hcl hvPos hM hwf hS0
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h1)
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h2)
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h1 hS0.to_envRel).2.1
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h2 hS0.to_envRel).2.1
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h1 hS0).1
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h2 hS0).1 hEqAll
  | forallE A B ihA ihB =>
    intro Γ T1 T2 hwf h1 h2
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨u1, w1, hwu1, hww1, hBu1, hBw1, hA1, hB1, heq1⟩ :=
      (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM h1 hS0.to_envRel).1.2.2.2.2.2 A B rfl
    obtain ⟨u2, w2, hwu2, hww2, _, _, hA2, hB2, heq2⟩ :=
      (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM h2 hS0.to_envRel).1.2.2.2.2.2 A B rfl
    have hUeq : u1.Equiv u2 :=
      gSort_inj_lvl H bud env U v
        ((ihA hwf hA1 hA2).gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel)
    have hWeq : w1.Equiv w2 := by
      obtain ⟨ρ1, hS1⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM (.cons hwf hBu1 hA1)
      exact gSort_inj_lvl H bud env U v
        ((ihB (.cons hwf hBu1 hA1) hB1 hB2).gEval_eq H bud env U v hcl hvPos hM hS1.to_envRel)
    have himEq : (VLevel.imax u1 w1).Equiv (.imax u2 w2) := fun ρ => by
      simp [VLevel.eval, hUeq ρ, hWeq ρ]
    have hBim1 := inBound_imax H hBu1 hBw1
    have hEqS := gSort_congr_lvl H bud env U v (l1 := .imax u1 w1) (l2 := .imax u2 w2)
      ⟨hwu1, hww1⟩ ⟨hwu2, hww2⟩ himEq hBim1
    exact spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h1)
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h2)
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h1 hS0.to_envRel).2.1
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h2 hS0.to_envRel).2.1
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h1 hS0).1
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h2 hS0).1
      (heq1.symm ▸ isGType_gSort H bud env U v (l := .imax u1 w1) ⟨hwu1, hww1⟩ hBim1)
      (heq1.trans (hEqS.trans heq2.symm))

theorem v2ni_spineTyEq_to_tyEqGen {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} {T1 T2 : VExpr} {u : VLevel}
    (hwf : CtxWfB InBound bud env U v Γ) (hBu : InBound (u.eval v))
    (hT1 : HasTypeB InBound bud env U v Γ T1 (.sort u))
    (hS : SpineTyEq InBound bud env U v Γ T1 T2) :
    TyEqGen InBound bud env U v u Γ T1 T2 := by
  have hcl := hSt.1; have hAmb0 := AmbientExt.refl (bud := bud) hcl
  induction hS generalizing u with
  | ofTy hBw ht =>
    obtain ⟨w', _, heq', hT1w⟩ := ht.hasType_l
    have hSu := v2ni_isDefEqB_type_uniq_wf H hSt hvPos hM hwf hT1 hT1w
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    have huw : u.Equiv w' :=
      gSort_inj_lvl H bud env U v (hSu.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel)
    exact ht.congr_lvl (VLevel.equiv_trans heq' (VLevel.equiv_symm huw))
  | @sort _ l1 l2 hw1 hw2 heq _ =>
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    have hEqS :=
      (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM hT1 hS0.to_envRel).1.2.1 l1 rfl
    have huS : u.Equiv (.succ l1) := gSort_inj_lvl H bud env U v hEqS
    have hBs : InBound (l1.eval v + 1) := by
      have := huS v; simp only [VLevel.eval] at this; rwa [← this]
    exact .base ⟨.succ l1, hw1, huS, .sortDF hw1 hw2 heq hBs⟩
  | @forallE Γ0 A1 A2 B1 B2 uA hBuA hA _ ihB =>
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨u1, w1, hwu1, hww1, hBu1, hBw1, hA1, hB1, hEqS⟩ :=
      (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM hT1 hS0.to_envRel).1.2.2.2.2.2 A1 B1 rfl
    have huIm : u.Equiv (.imax u1 w1) := gSort_inj_lvl H bud env U v hEqS
    obtain ⟨uA', _, heqA', hA1'⟩ := hA.hasType_l
    have hSuA := v2ni_isDefEqB_type_uniq_wf H hSt hvPos hM hwf hA1 hA1'
    have hB12 := ihB (.cons hwf hBu1 hA1) hBw1 hB1
    have hA12 : TyEqGen InBound bud env U v u1 Γ0 A1 A2 := by
      have heqU : u1.Equiv uA' :=
        gSort_inj_lvl H bud env U v (hSuA.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel)
      exact hA.congr_lvl (VLevel.equiv_trans heqA' (VLevel.equiv_symm heqU))
    exact (TyEqGen.forallE_congr hcl hBu1 hBw1 hA12 hB12).congr_lvl (VLevel.equiv_symm huIm)

theorem v2ni_spineTyEq_trans_wf {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} {T1 T2 T3 : VExpr} (hwf : CtxWfB InBound bud env U v Γ)
    (h12 : SpineTyEq InBound bud env U v Γ T1 T2)
    (h23 : SpineTyEq InBound bud env U v Γ T2 T3) :
    SpineTyEq InBound bud env U v Γ T1 T3 := by
  have hcl := hSt.1
  induction h12 generalizing T3 with
  | ofTy hBu1 ht1 =>
    obtain ⟨u1', _, heq1', hT2_1⟩ := ht1.symm.hasType_l
    have ht2 := v2ni_spineTyEq_to_tyEqGen H hSt hvPos hM hwf (heq1' v ▸ hBu1) hT2_1 h23
    exact .ofTy hBu1 (.trans ht1 (ht2.congr_lvl (VLevel.equiv_symm heq1')))
  | @sort Γ0 l1 l2 hw1 hw2 heq12 hB1 =>
    cases h23 with
    | sort _ hw3 heq23 _ => exact .sort hw1 hw3 (VLevel.equiv_trans heq12 heq23) hB1
    | ofTy hBu2 ht2 =>
      obtain ⟨u2', _, heq2', hT2_2⟩ := ht2.hasType_l
      have hS21 : SpineTyEq InBound bud env U v Γ0 (.sort l2) (.sort l1) :=
        .sort hw2 hw1 (VLevel.equiv_symm heq12) (heq12 v ▸ hB1)
      have ht21 := v2ni_spineTyEq_to_tyEqGen H hSt hvPos hM hwf (heq2' v ▸ hBu2) hT2_2 hS21
      exact .ofTy hBu2 (.trans (ht21.symm.congr_lvl (VLevel.equiv_symm heq2')) ht2)
  | @forallE Γ0 A1 A2 B1 B2 u1 hBu1 hA1 hB1 ihB =>
    cases h23 with
    | ofTy hBu2 ht2 =>
      obtain ⟨u2', _, heq2', hT2_2⟩ := ht2.hasType_l
      have hS21 := (SpineTyEq.forallE hBu1 hA1 hB1).symm InBound bud env U v hcl
      have ht21 := v2ni_spineTyEq_to_tyEqGen H hSt hvPos hM hwf (heq2' v ▸ hBu2) hT2_2 hS21
      exact .ofTy hBu2 (.trans (ht21.symm.congr_lvl (VLevel.equiv_symm heq2')) ht2)
    | forallE hBu2 hA2 hB2 =>
      obtain ⟨u1', _, heq1', hA1'⟩ := hA1.hasType_l
      obtain ⟨u1r, _, heq1r, hA2'⟩ := hA1.symm.hasType_l
      have hA2_1 := v2ni_spineTyEq_to_tyEqGen H hSt hvPos hM hwf (heq1r v ▸ hBu1) hA2'
        (.ofTy hBu2 hA2)
      have hA13 := TyEqGen.trans hA1 (hA2_1.congr_lvl (VLevel.equiv_symm heq1r))
      have hB2' := hB2.ctxConvB InBound bud env U v hcl (.step (pre := []) hBu1 hA1.symm)
      exact .forallE hBu1 hA13 (ihB (.cons hwf (heq1' v ▸ hBu1) hA1') hB2')

theorem v2ni_topB_cast_spine {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M)
    {Γ e1 e2 T1 T2} (hwf : CtxWfB InBound bud env U v Γ)
    (h : IsDefEqTopB InBound bud env U v Γ e1 e2 T1)
    (hS : SpineTyEq InBound bud env U v Γ T1 T2) :
    IsDefEqTopB InBound bud env U v Γ e1 e2 T2 := by
  induction h with
  | ofB hb hS0 => exact .ofB hb (v2ni_spineTyEq_trans_wf H hSt hvPos hM hwf hS0 hS)
  | trans _ _ ih1 ih2 => exact .trans (ih1 hS) (ih2 hS)

theorem v2ni_topB_to_isDefEqB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M)
    {Γ e1 e2 T u} (hwf : CtxWfB InBound bud env U v Γ)
    (hBu : InBound (u.eval v)) (hT : HasTypeB InBound bud env U v Γ T (.sort u))
    (h : IsDefEqTopB InBound bud env U v Γ e1 e2 T) :
    IsDefEqB InBound bud env U v Γ e1 e2 T := by
  induction h with
  | ofB hb hS =>
    have ht := v2ni_spineTyEq_to_tyEqGen H hSt hvPos hM hwf hBu hT
      (hS.symm InBound bud env U v hSt.1)
    exact ht.symm.transfer_isDefEqB hBu hb
  | trans _ _ ih1 ih2 => exact .trans (ih1 hT) (ih2 hT)

/-- Core 16-rule embedding into `IsDefEqTopB` on `CtxWfB` from `V2NonIndGEnvState`! -/
theorem v2ni_castB_to_topB_of_ctxWfB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e1 e2 T)
    (hwf : CtxWfB InBound bud env U v Γ) :
    IsDefEqTopB InBound bud env U v Γ e1 e2 T := by
  have hcl := hSt.1; have hAmb0 := AmbientExt.refl (bud := bud) hcl
  have ofBRefl : ∀ {Δ a b A}, CtxWfB InBound bud env U v Δ →
      IsDefEqB InBound bud env U v Δ a b A → IsDefEqTopB InBound bud env U v Δ a b A :=
    fun hw hb => .ofB hb (v2ni_isDefEqB_type_uniq_wf H hSt hvPos hM hw
      (IsDefEqB.refl_l hb) (IsDefEqB.refl_l hb))
  induction h with
  | bvar hl => exact ofBRefl hwf (.bvar hl)
  | symm _ ih => exact (ih hwf).symm
  | trans _ _ ih1 ih2 => exact .trans (ih1 hwf) (ih2 hwf)
  | sortDF h1 h2 heq hBs => exact ofBRefl hwf (.sortDF h1 h2 heq hBs)
  | constDF hc h1 h2 w1 w2 heq hok => exact ofBRefl hwf (.constDF hc h1 h2 w1 w2 heq hok)
  | @appDF Γ0 f1 f2 a1 a2 A B _ _ ihf iha =>
    have hfTop := ihf hwf; have haTop := iha hwf
    obtain ⟨Tf, hf1B, hSf⟩ := hfTop.hasTypeB_l
    have hA_ty : ∃ uA, InBound (uA.eval v) ∧ HasTypeB InBound bud env U v Γ0 A (.sort uA) := by
      cases hSf with
      | ofTy _ ht =>
        obtain ⟨_, _, _, hPi⟩ := ht.symm.hasType_l
        obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
        obtain ⟨u1, _, _, _, hBu1, _, hA1, _, _⟩ :=
          (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM hPi hS0.to_envRel).1.2.2.2.2.2
            A B rfl
        exact ⟨u1, hBu1, hA1⟩
      | forallE hBu hA _ =>
        obtain ⟨u', _, heq', hA'⟩ := hA.symm.hasType_l; exact ⟨u', heq' v ▸ hBu, hA'⟩
    obtain ⟨uA, hBuA, hATy⟩ := hA_ty
    have haB := v2ni_topB_to_isDefEqB H hSt hvPos hM hwf hBuA hATy haTop
    have hAppF : ∀ {g1 g2}, IsDefEqTopB InBound bud env U v Γ0 g1 g2 (.forallE A B) →
        IsDefEqTopB InBound bud env U v Γ0 (.app g1 a1) (.app g2 a1) (B.inst a1 0) := by
      intro g1 g2 hg; generalize hEqP : VExpr.forallE A B = TP at hg
      induction hg with
      | ofB hb hS =>
        subst hEqP; cases hS with
        | ofTy hBu ht =>
          exact ofBRefl hwf (.appDF (ht.transfer_isDefEqB hBu hb) (IsDefEqB.refl_l haB))
        | forallE hBu hA hB =>
          have ha' := hA.symm.transfer_isDefEqB hBu (IsDefEqB.refl_l haB)
          exact .ofB (.appDF hb ha') (hB.subst0 InBound bud env U v hcl ha')
      | trans _ _ ih1 ih2 => exact .trans (ih1 hEqP) (ih2 hEqP)
    obtain ⟨_, hf2B, hSf2⟩ := hfTop.hasTypeB_r
    have hAppA : IsDefEqTopB InBound bud env U v Γ0 (.app f2 a1) (.app f2 a2) (B.inst a1 0) := by
      cases hSf2 with
      | ofTy hBu ht => exact ofBRefl hwf (.appDF (ht.transfer_isDefEqB hBu hf2B) haB)
      | forallE hBu hA hB =>
        have ha' := hA.symm.transfer_isDefEqB hBu haB
        exact .ofB (.appDF hf2B ha') (hB.subst0 InBound bud env U v hcl (IsDefEqB.refl_l ha'))
    exact .trans (hAppF hfTop) hAppA
  | @lamDF Γ0 A1 A2 b1 b2 B u hBu _ _ ihA ihb =>
    have htA := (ihA hwf).to_tyEqGen_sort hcl
    obtain ⟨u1, _, heq1, hA1⟩ := htA.hasType_l
    have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
    have hbTop := ihb (.cons hwf hBu1 hA1)
    obtain ⟨B2, hb2, hSB2⟩ := hbTop.hasTypeB_r
    exact .trans (ni_isDefEqTopB_lam_body hBu hBu1 hA1 (.trans htA htA.symm) hbTop)
      (ni_isDefEqTopB_lam_dom hcl hBu htA hb2 hSB2)
  | @forallEDF Γ0 A1 A2 B1 B2 u w hBu hBw _ _ ihA ihB =>
    have htA := (ihA hwf).to_tyEqGen_sort hcl
    obtain ⟨u1, _, heq1, hA1⟩ := htA.hasType_l
    have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
    have htB := (ihB (.cons hwf hBu1 hA1)).to_tyEqGen_sort hcl
    have hwfU : u.WF U := by
      obtain ⟨_, _, hS1⟩ := (ihA hwf).hasTypeB_l
      cases hS1 with
      | ofTy _ ht => obtain ⟨_, _, _, hS2⟩ := ht.symm.hasType_l; exact (isDefEqB_levelWF hcl hS2).1
      | sort _ hwu _ _ => exact hwu
    have hwfW : w.WF U := by
      obtain ⟨_, _, hS1⟩ := (ihB (.cons hwf hBu1 hA1)).hasTypeB_l
      cases hS1 with
      | ofTy _ ht => obtain ⟨_, _, _, hS2⟩ := ht.symm.hasType_l; exact (isDefEqB_levelWF hcl hS2).1
      | sort _ hww _ _ => exact hww
    exact tyEqGen_to_isDefEqTopB bud env U v ⟨hwfU, hwfW⟩ (inBound_imax H hBu hBw)
      (TyEqGen.forallE_congr hcl hBu hBw htA htB)
  | @defeq Γ0 _ _ _ _ u hBu _ _ ihAB ihe =>
    exact v2ni_topB_cast_spine H hSt hvPos hM hwf (ihe hwf)
      (.ofTy hBu ((ihAB hwf).to_tyEqGen_sort hcl))
  | @beta Γ0 _ _ _ _ u hBu _ _ _ ihA ihb iha =>
    have htA := (ihA hwf).to_tyEqGen_sort hcl
    obtain ⟨u1, _, heq1, hA1⟩ := htA.hasType_l
    have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
    have haB := v2ni_topB_to_isDefEqB H hSt hvPos hM hwf hBu1 hA1 (iha hwf)
    obtain ⟨_, hb1, hSB⟩ := (ihb (.cons hwf hBu1 hA1)).hasTypeB_l
    exact .ofB (.beta hBu1 hA1 hb1 haB) (hSB.subst0 InBound bud env U v hcl haB)
  | @eta Γ0 f A B u hBu _ _ ihf ihA =>
    have htA := (ihA hwf).to_tyEqGen_sort hcl
    obtain ⟨u1, _, heq1, hA1⟩ := htA.hasType_l
    have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
    obtain ⟨_, hfB, hSf⟩ := (ihf hwf).hasTypeB_l
    cases hSf with
    | ofTy hBw ht => exact ofBRefl hwf (.eta hBu1 (ht.transfer_isDefEqB hBw hfB) hA1)
    | @forallE _ A' _ B' _ u' hBu' hAA hBB =>
      obtain ⟨uA', _, heqA', hA'⟩ := hAA.hasType_l
      have hEta' : IsDefEqTopB InBound bud env U v Γ0
          (.lam A' (.app (f.liftN 1 0) (.bvar 0))) f (.forallE A B) :=
        .ofB (.eta (heqA' v ▸ hBu') hfB hA') (.forallE hBu' hAA hBB)
      have hfw : HasTypeB InBound bud env U v (A :: Γ0) (f.liftN 1 0)
          ((VExpr.forallE A' B').liftN 1 0) := IsDefEqB.weaken hcl hfB
      have hAAw : TyEqGen InBound bud env U v u' (A :: Γ0) (A'.liftN 1 0) (A.liftN 1 0) :=
        hAA.weakenN (pre := [A]) hcl
      have hbv : HasTypeB InBound bud env U v (A :: Γ0) (.bvar 0) (A'.liftN 1 0) :=
        hAAw.symm.transfer_isDefEqB hBu' (.bvar .zero)
      have happ : HasTypeB InBound bud env U v (A :: Γ0) (.app (f.liftN 1 0) (.bvar 0)) B' := by
        have h1 := IsDefEqB.appDF hfw hbv; rwa [vExpr_liftN_1_1_inst_bvar0] at h1
      have hBB' := hBB.ctxConvB InBound bud env U v hcl (.step (pre := []) hBu' hAA)
      exact .trans (ni_isDefEqTopB_lam_dom hcl hBu' hAA.symm happ hBB') hEta'
  | @proofIrrel Γ0 p _ _ _ _ _ ihp iha ihb =>
    have hpB : HasTypeB InBound bud env U v Γ0 p (.sort .zero) :=
      ((ihp hwf).to_tyEqGen_sort hcl).to_isDefEqB trivial H.inBound_one
    have haB := v2ni_topB_to_isDefEqB H hSt hvPos hM hwf (u := .zero) H.inBound_zero hpB (iha hwf)
    have hbB := v2ni_topB_to_isDefEqB H hSt hvPos hM hwf (u := .zero) H.inBound_zero hpB (ihb hwf)
    exact ofBRefl hwf (.proofIrrel hpB haB hbB)
  | extra hd hl hw hok => exact ofBRefl hwf (.extra hd hl hw hok)
  | defeq_cast _ _ ih1 ih2 =>
    have h1 := ih1 hwf; have h2 := ih2 hwf
    obtain ⟨_, hT1, hS1⟩ := h1.hasTypeB_l; obtain ⟨_, hT2, hS2⟩ := h2.hasTypeB_l
    have hS12 := v2ni_isDefEqB_type_uniq_wf H hSt hvPos hM hwf hT1 hT2
    have hSAB := v2ni_spineTyEq_trans_wf H hSt hvPos hM hwf (hS1.symm InBound bud env U v hcl)
      (v2ni_spineTyEq_trans_wf H hSt hvPos hM hwf hS12 hS2)
    exact v2ni_topB_cast_spine H hSt hvPos hM hwf h1 hSAB
  | @ctx_conv pre Γ0 _ _ _ _ _ u hBuA _ _ ihA ihe =>
    have hwf0 : CtxWfB InBound bud env U v Γ0 := by
      cases ni_ctxWfB_append_tail (pre := pre) hwf with | cons h0 _ _ => exact h0
    have htA := (ihA hwf0).to_tyEqGen_sort hcl
    exact (ihe (ni_ctxWfB_conv_prefix hcl hBuA htA.symm (pre := pre) hwf)).ctxConvB hcl
      (.step (pre := pre) hBuA htA)
  | @lam_congr_dom Γ0 A1 _ b _ u hBuA _ _ ihA ihL =>
    have htA := (ihA hwf).to_tyEqGen_sort hcl
    obtain ⟨_, hL1, hST1⟩ := (ihL hwf).hasTypeB_l
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨_, B, _, hBu1, hA1, hb, _⟩ :=
      (v2ni_isDefEqB_gTypeEq_inv H hSt hvPos hM hL1 hS0.to_envRel).2.2.1 A1 b rfl
    have hPiToT1 := v2ni_isDefEqB_type_uniq_wf H hSt hvPos hM hwf (.lamDF hBu1 hA1 hb) hL1
    have hSB := v2ni_isDefEqB_type_uniq_wf H hSt hvPos hM (.cons hwf hBu1 hA1) hb hb
    exact v2ni_topB_cast_spine H hSt hvPos hM hwf
      (ni_isDefEqTopB_lam_dom hcl hBuA htA hb hSB)
      (v2ni_spineTyEq_trans_wf H hSt hvPos hM hwf hPiToT1 hST1)
  | proj_coherence_prop h | proj_coherence_sort h | proj_coherence_eqTy h => exact False.elim h

theorem v2ni_ctxWfCastB_to_ctxWfB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M) :
    ∀ {Γ : List VExpr}, CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      CtxWfB InBound bud env U v Γ
  | [], .nil => .nil
  | _ :: _, .cons hwf hBu hA => by
    have hwfB := v2ni_ctxWfCastB_to_ctxWfB H hSt hvPos hM hwf
    have htA := (v2ni_castB_to_topB_of_ctxWfB H hSt hvPos hM hA hwfB).to_tyEqGen_sort hSt.1
    obtain ⟨u', _, heq', hA'⟩ := htA.hasType_l
    exact .cons hwfB (heq' v ▸ hBu) hA'

theorem v2ni_castB_to_topB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e1 e2 T) :
    IsDefEqTopB InBound bud env U v Γ e1 e2 T :=
  v2ni_castB_to_topB_of_ctxWfB H hSt hvPos hM h (v2ni_ctxWfCastB_to_ctxWfB H hSt hvPos hM hwf)

/-! ## 4. Unconditional Non-Inductive CR Corollaries (`beta`, `piDom`, `pi_inj`, `strengthen`) -/

theorem v2ni_get_model {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    (U : Nat) (v : Nat → Nat) (hvPos : ∀ i < U, 1 ≤ v i) :
    ∃ M, GEnvModel H bud env U v M := by
  obtain ⟨M, hM, _⟩ := hSt.2.2.2.2.2.1 bud env (AmbientExt.refl hSt.1) U v hvPos
  exact ⟨M, hM.to_gEnvModel⟩

theorem v2ni_piDomTransfer {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {Γ : List VExpr} {f A1 B1 A2 B2 a : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hf1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ f (.forallE A1 B1))
    (hf2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ f (.forallE A2 B2))
    (ha : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ a A1) :
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ a A2 := by
  obtain ⟨M, hM⟩ := v2ni_get_model H hSt U v hvPos
  have hwfB := v2ni_ctxWfCastB_to_ctxWfB H hSt hvPos hM hwf
  obtain ⟨_, h1, hS1⟩ := (v2ni_castB_to_topB H hSt hvPos hM hwf hf1).hasTypeB_l
  obtain ⟨_, h2, hS2⟩ := (v2ni_castB_to_topB H hSt hvPos hM hwf hf2).hasTypeB_l
  have hS12 := v2ni_isDefEqB_type_uniq_wf H hSt hvPos hM hwfB h1 h2
  have hSPi := v2ni_spineTyEq_trans_wf H hSt hvPos hM hwfB (hS1.symm InBound bud env U v hSt.1)
    (v2ni_spineTyEq_trans_wf H hSt hvPos hM hwfB hS12 hS2)
  cases hSPi with
  | ofTy _ ht =>
    obtain ⟨_, _, _, _, hBu1, _, hA12, _⟩ :=
      isDefEqB_pi_inj_wf H bud env U v hSt.1 hvPos hM hSt.2.2.1 hwfB ht
    exact tyEqGen_transfer_isDefEqCastB hBu1 hA12 ha
  | forallE hBu hA12 _ => exact tyEqGen_transfer_isDefEqCastB hBu hA12 ha

theorem v2ni_betaOneSound {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {Γ : List VExpr} {D body a A : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hApp : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
      (.app (.lam D body) a) A) :
    IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
      (.app (.lam D body) a) (body.inst a 0) A := by
  obtain ⟨M, hM⟩ := v2ni_get_model H hSt U v hvPos
  have hwfB := v2ni_ctxWfCastB_to_ctxWfB H hSt hvPos hM hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hSt.1 hvPos hM hwfB
  obtain ⟨_, h1, _⟩ := (v2ni_castB_to_topB H hSt hvPos hM hwf hApp).hasTypeB_l
  obtain ⟨_, _, hf', ha', _⟩ :=
    (v2ni_isDefEqB_gTypeEq_inv H hSt hvPos hM h1 hS0.to_envRel).1 (.lam D body) a rfl
  obtain ⟨_, _, _, hBuD, hD, hbody, _⟩ :=
    (v2ni_isDefEqB_gTypeEq_inv H hSt hvPos hM hf' hS0.to_envRel).2.2.1 D body rfl
  have hf'C := isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hf'
  have ha'C := isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) ha'
  have hDC := isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hD
  have hbodyC := isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hbody
  have haD := v2ni_piDomTransfer H hSt hvPos hwf hf'C (.lamDF hBuD hDC hbodyC) ha'C
  exact .defeq_cast (.beta hBuD hDC hbodyC haD) hApp

theorem v2ni_pi_sort_disj {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {Γ : List VExpr} {e A B : VExpr} {w : VLevel}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hPi : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (hS : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.sort w)) : False := by
  obtain ⟨M, hM⟩ := v2ni_get_model H hSt U v hvPos
  have hwfB := v2ni_ctxWfCastB_to_ctxWfB H hSt hvPos hM hwf
  obtain ⟨_, h1, hS1⟩ := (v2ni_castB_to_topB H hSt hvPos hM hwf hPi).hasTypeB_l
  obtain ⟨_, h2, hS2⟩ := (v2ni_castB_to_topB H hSt hvPos hM hwf hS).hasTypeB_l
  have hS12 := v2ni_isDefEqB_type_uniq_wf H hSt hvPos hM hwfB h1 h2
  have hSPiS := v2ni_spineTyEq_trans_wf H hSt hvPos hM hwfB (hS1.symm InBound bud env U v hSt.1)
    (v2ni_spineTyEq_trans_wf H hSt hvPos hM hwfB hS12 hS2)
  cases hSPiS with
  | ofTy _ ht => exact isDefEqB_pi_sort_disj_wf H bud env U v hSt.1 hvPos hM hwfB ht

theorem v2ni_tyEqGen_to_castB_of_hasType {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {x y : VExpr} {u : VLevel}
    (hx : HasTypeCastB InBound bud env oc U v Γ x (.sort u))
    (ht : TyEqGen InBound bud env U v u Γ x y) :
    IsDefEqCastB InBound bud env oc U v Γ x y (.sort u) := by
  have hBoth : ∀ {a b}, TyEqGen InBound bud env U v u Γ a b →
      (HasTypeCastB InBound bud env oc U v Γ a (.sort u) →
        IsDefEqCastB InBound bud env oc U v Γ a b (.sort u)) ∧
      (HasTypeCastB InBound bud env oc U v Γ b (.sort u) →
        IsDefEqCastB InBound bud env oc U v Γ b a (.sort u)) := by
    intro a b h; induction h with
    | base hst =>
      obtain ⟨_, _, _, hd⟩ := hst
      have hc := isDefEqB_to_isDefEqCastB (oc := oc) hd
      exact ⟨fun ha => .defeq_cast hc ha, fun hb => .defeq_cast (.symm hc) hb⟩
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 =>
      exact ⟨fun ha => let h1 := ih1.1 ha; .trans h1 (ih2.1 (.trans (.symm h1) h1)),
             fun hc => let h2 := ih2.2 hc; .trans h2 (ih1.2 (.trans (.symm h2) h2))⟩
  exact (hBoth ht).1 hx

theorem v2ni_pi_inj {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {Γ : List VExpr} {A1 B1 A2 B2 : VExpr} {w : VLevel}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
      (.forallE A1 B1) (.forallE A2 B2) (.sort w)) :
    ∃ u1 w1, u1.WF U ∧ w1.WF U ∧ InBound (u1.eval v) ∧ InBound (w1.eval v) ∧
      TyEqGen InBound bud env U v u1 Γ A1 A2 ∧
      TyEqGen InBound bud env U v w1 (A1 :: Γ) B1 B2 := by
  obtain ⟨M, hM⟩ := v2ni_get_model H hSt U v hvPos
  have hwfB := v2ni_ctxWfCastB_to_ctxWfB H hSt hvPos hM hwf
  have htPi := (v2ni_castB_to_topB H hSt hvPos hM hwf h).to_tyEqGen_sort hSt.1
  exact isDefEqB_pi_inj_wf H bud env U v hSt.1 hvPos hM hSt.2.2.1 hwfB htPi

theorem v2ni_castB_to_env_isDefEq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e1 e2 T) :
    env.IsDefEq U Γ e1 e2 T := by
  obtain ⟨M, hM⟩ := v2ni_get_model H hSt U v hvPos
  exact (v2ni_castB_to_topB H hSt hvPos hM hwf h).to_env_isDefEq

theorem v2ni_hasTypeCastB_to_hasTypeB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {Γ : List VExpr} {e T : VExpr} {u : VLevel}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hBu : InBound (u.eval v))
    (hT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ T (.sort u))
    (h : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e T) :
    HasTypeB InBound bud env U v Γ e T := by
  obtain ⟨M, hM⟩ := v2ni_get_model H hSt U v hvPos
  have hwfB := v2ni_ctxWfCastB_to_ctxWfB H hSt hvPos hM hwf
  have htT := (v2ni_castB_to_topB H hSt hvPos hM hwf hT).to_tyEqGen_sort hSt.1
  obtain ⟨u', _, heq', hTB⟩ := htT.hasType_l
  exact v2ni_topB_to_isDefEqB H hSt hvPos hM hwfB (heq' v ▸ hBu) hTB
    (v2ni_castB_to_topB H hSt hvPos hM hwf h)

/-- Unconditional semantic strengthening on `CtxWfB` from `V2NonIndGEnvState` (even across
uninhabited binders like `False`!). -/
theorem v2ni_ctx_strengthen_isDefEqB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M) :
    ∀ (e0 : VExpr) {k n : Nat} {Γ Γ' : List VExpr} {T : VExpr},
      CtxWfB InBound bud env U v Γ →
      CtxWfB InBound bud env U v Γ' →
      CtxLift k n Γ Γ' →
      HasTypeB InBound bud env U v Γ' (e0.liftN n k) T →
      ∃ T0, HasTypeB InBound bud env U v Γ e0 T0 := by
  have hcl := hSt.1; have hAmb0 := AmbientExt.refl (bud := bud) hcl
  intro e0; induction e0 with
  | bvar i =>
    intro k n Γ Γ' T _ _ hl h
    have hclE := (isDefEqB_closedN hcl h).1
    simp only [VExpr.liftN] at hclE
    have hlt : (if k ≤ i then i + n else i) < Γ'.length := by
      by_cases hk : k ≤ i <;> simp only [hk, ↓reduceIte] at hclE ⊢ <;> exact hclE
    obtain ⟨A, hlu⟩ := ni_ctxLift_lookup_inv hl hlt
    exact ⟨A, .bvar hlu⟩
  | sort l =>
    intro k n Γ Γ' T _ hwf' _ h
    simp only [VExpr.liftN] at h
    have hwl : l.WF U := (isDefEqB_levelWF hcl h).1
    obtain ⟨ρ', hS'⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf'
    have hEq :=
      (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM h hS'.to_envRel).1.2.1 l rfl
    have hGT := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h hS'.to_envRel).2.1
    have hBs : InBound ((VLevel.succ l).eval v) := by
      cases T with
      | sort _ =>
        have hlEq := gSort_inj_lvl H bud env U v hEq
        rw [← hlEq v]; exact hGT.2
      | forallE _ _ => exact False.elim (gPi_ne_gSort H bud env U v _ _ (.succ l) hEq)
      | bvar _ | const _ _ | app _ _ | lam _ _ =>
        obtain ⟨u, _, hBu, hmem⟩ := hGT
        rw [hEq] at hmem
        obtain ⟨_, _, _, _, _, _, _, _, hEqG, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hmem
        have hLvl : decLvlSet H (gLvl H (gSort H bud env U v (.succ l))) u := by
          rw [hEqG, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
        unfold gSort at hLvl; dsimp only at hLvl
        rw [gLvl_gType, decLvlSet_encLvlSet] at hLvl
        have hev : (VLevel.succ l).eval v + 1 = u.eval v := hLvl v
        exact H.inBound_down (by omega) hBu
    exact ⟨.sort (.succ l), .sortDF hwl hwl (VLevel.equiv_refl l) hBs⟩
  | const c ls =>
    intro k n Γ Γ' T _ _ _ h
    simp only [VExpr.liftN] at h
    have haux : ∀ {Γ0 e1 e2 A0}, IsDefEqB InBound bud env U v Γ0 e1 e2 A0 →
        (e1 = .const c ls → ∃ T0, HasTypeB InBound bud env U v Γ (.const c ls) T0) ∧
        (e2 = .const c ls → ∃ T0, HasTypeB InBound bud env U v Γ (.const c ls) T0) := by
      intro Γ0 e1 e2 A0 hd; induction hd with
      | bvar _ | sortDF _ _ _ _ | appDF _ _ _ _ | lamDF _ _ _ _ _ | forallEDF _ _ _ _ _ _ =>
        exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
      | @constDF _ c' ci' ls1 ls2 hc' hl1 hl2 hw1 hw2 hleq hok =>
        refine ⟨fun heq => by
            injection heq with hcc hll; subst hcc; subst hll
            exact ⟨ci'.type.instL ls1,
              .constDF hc' hl1 hl1 hw1 hw1 (VLevel.listEquiv_refl _) hok⟩,
          fun heq => by
            injection heq with hcc hll; subst hcc; subst hll
            have hmeq := vLevel_listEquiv_map_eval hleq v
            exact ⟨ci'.type.instL ls2,
              .constDF hc' hl2 hl2 hw2 hw2 (VLevel.listEquiv_refl _) (hmeq ▸ hok)⟩⟩
      | defeq _ _ _ _ ihe => exact ihe
      | @beta _ _ b a _ _ _ _ _ _ _ ihb iha =>
        refine ⟨(fun hc => nomatch hc), fun heq => ?_⟩
        cases b with
        | bvar j =>
          cases j with
          | zero => simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at heq
                    exact iha.1 heq
          | succ _ => simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at heq
                      cases heq
        | const _ _ => simp only [VExpr.inst] at heq; exact ihb.1 heq
        | sort _ | app _ _ | lam _ _ | forallE _ _ => cases heq
      | eta _ _ _ ihf _ => exact ⟨(fun hc => nomatch hc), ihf.1⟩
      | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
      | @extra _ df ls' hdf hlen hwf' hok =>
        exact ⟨fun heq => ⟨df.type.instL ls', heq ▸ IsDefEqB.refl_l (.extra hdf hlen hwf' hok)⟩,
               fun heq => ⟨df.type.instL ls', heq ▸ IsDefEqB.refl_r (.extra hdf hlen hwf' hok)⟩⟩
    exact (haux h).1 rfl
  | app f a ihf iha =>
    intro k n Γ Γ' T hwf hwf' hl h
    simp only [VExpr.liftN] at h
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
      gEnvRel_ctxLift H bud env U v hcl hvPos hM hl hwf' hS0.to_envRel
    obtain ⟨A', B', hf', ha', _⟩ :=
      (v2ni_isDefEqB_gTypeEq_inv H hSt hvPos hM h hG').1 (f.liftN n k) (a.liftN n k) rfl
    obtain ⟨Tf, hf0⟩ := ihf hwf hwf' hl hf'
    obtain ⟨Ta, ha0⟩ := iha hwf hwf' hl ha'
    have hSf := v2ni_isDefEqB_type_uniq_wf H hSt hvPos hM hwf' (IsDefEqB.liftN hcl hl hf0) hf'
    have hSa := v2ni_isDefEqB_type_uniq_wf H hSt hvPos hM hwf' (IsDefEqB.liftN hcl hl ha0) ha'
    have hEvTf : gEval H bud env U v M ρ0 Tf =
        gEval H bud env U v M (pre ++ mid ++ suf) (.forallE A' B') := by
      have h1 := hSf.gEval_eq H bud env U v hcl hvPos hM hG'
      rw [← hmid, ← hpre] at h1; rw [gEval_liftN H bud env U v M Tf pre mid suf] at h1
      simpa only [← hρ0] using h1
    have hEvTa : gEval H bud env U v M ρ0 Ta = gEval H bud env U v M (pre ++ mid ++ suf) A' := by
      have h1 := hSa.gEval_eq H bud env U v hcl hvPos hM hG'
      rw [← hmid, ← hpre] at h1; rw [gEval_liftN H bud env U v M Ta pre mid suf] at h1
      simpa only [← hρ0] using h1
    have hGTf0 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hf0 hS0.to_envRel).2.1
    have hSynf0 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hf0 hS0).1
    have hSyna0 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM ha0 hS0).1
    have hIdTf : vExprInstSub (idSub Γ.length) 0 Tf = Tf :=
      instSub_idSub (k := 0) (by
        simpa using isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hf0)
    have hIdTa : vExprInstSub (idSub Γ.length) 0 Ta = Ta :=
      instSub_idSub (k := 0) (by
        simpa using isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed ha0)
    obtain ⟨uA', _, hBuA', hAuA', _⟩ :=
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hf' hG').2.1
    have hIsA' := isGType_of_mem_gSortCar H bud env U v hBuA' hAuA'
    have hSyna' : decKSet H (gSyn H (gEval H bud env U v M (pre ++ mid ++ suf) A')) Γ Ta := by
      have hs := gSpineSyn_of_isGType H bud env U v M (hEvTa.symm ▸ hIsA') hSyna0
      rwa [hIdTa, hEvTa] at hs
    obtain ⟨_, _, _, synA', _, _, _, _, hA'eq, _, _, hTyA', _⟩ :=
      mem_gSortCar_isGTypeAt H bud env U v hAuA'
    by_cases hIsTf : IsGType H bud env U v (gEval H bud env U v M ρ0 Tf)
    · have hSynPi := gSpineSyn_of_isGType H bud env U v M hIsTf hSynf0
      rw [hIdTf, hEvTf] at hSynPi; simp only [gEval, gSyn_gPi] at hSynPi
      unfold gPiSyn at hSynPi; rw [decKSet_encKSet] at hSynPi
      obtain ⟨A0, B0, lPi, hA0syn, _, hLvlPi, hTfPi⟩ := hSynPi
      have hBlPi : InBound (lPi.eval v) := by
        rw [hEvTf] at hIsTf
        rcases hIsTf with ⟨_, hBuPi, hGtPi⟩ | ⟨uPi, _, _, hSortEq⟩
        · obtain ⟨_, _, _, _, _, _, _, _, hPeq, _⟩ := hGtPi
          have hL : decLvlSet H (gLvl H (gEval H bud env U v M (pre ++ mid ++ suf)
              (.forallE A' B'))) lPi := by simp only [gEval, gLvl_gPi]; exact hLvlPi
          rw [hPeq, gLvl_gType, decLvlSet_encLvlSet] at hL; exact hL v ▸ hBuPi
        · exact False.elim (gPi_ne_gSort H bud env U v _ _ uPi hSortEq)
      rw [hA'eq, gSyn_gType] at hA0syn hSyna'
      exact ⟨B0.inst a 0, .appDF (hTfPi.transfer_isDefEqB hBlPi hf0)
        ((hTyA'.2.2.2.1 Γ Ta A0 hSyna' hA0syn).transfer_isDefEqB hBuA' ha0)⟩
    · cases Tf with
      | forallE A0 B0 =>
        have hIdA0 : vExprInstSub (idSub Γ.length) 0 A0 = A0 :=
          instSub_idSub (k := 0) (by
            simpa using
              (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hf0).1)
        have hA0syn0 : decKSet H (gSyn H (gEval H bud env U v M ρ0 A0)) Γ A0 := by
          simpa only [hIdA0] using hSynf0.2.1
        have hGTEq := hSf.to_gTypeEq H bud env U v hcl hvPos hM hG'
        simp only [VExpr.liftN] at hGTEq
        have hNotIs' : ¬ IsGType H bud env U v (gEval H bud env U v M (pre ++ mid ++ suf)
            (.forallE (A0.liftN n k) (B0.liftN n (k + 1)))) := by
          have h1 : gEval H bud env U v M (pre ++ mid ++ suf)
              (.forallE (A0.liftN n k) (B0.liftN n (k + 1))) =
              gEval H bud env U v M ρ0 (.forallE A0 B0) := by
            rw [← hmid, ← hpre, hρ0]
            exact gEval_liftN H bud env U v M (.forallE A0 B0) pre mid suf
          rwa [h1]
        have hEqA0 : gEval H bud env U v M ρ0 A0 =
            gEval H bud env U v M (pre ++ mid ++ suf) A' := by
          have h2 := (hGTEq.2 hNotIs').1
          rw [← hmid, ← hpre] at h2; rw [gEval_liftN H bud env U v M A0 pre mid suf] at h2
          simpa only [← hρ0] using h2
        rw [hEqA0, hA'eq, gSyn_gType] at hA0syn0; rw [hA'eq, gSyn_gType] at hSyna'
        exact ⟨B0.inst a 0, .appDF hf0
          ((hTyA'.2.2.2.1 Γ Ta A0 hSyna' hA0syn0).transfer_isDefEqB hBuA' ha0)⟩
      | sort _ => exact False.elim (hIsTf (isGType_gSort H bud env U v hGTf0.1 hGTf0.2))
      | bvar _ | const _ _ | app _ _ | lam _ _ =>
        obtain ⟨_, _, hBu, hm⟩ := hGTf0
        exact False.elim (hIsTf (isGType_of_mem_gSortCar H bud env U v hBu hm))
  | lam D b ihD ihb =>
    intro k n Γ Γ' T hwf hwf' hl h
    simp only [VExpr.liftN] at h
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
      gEnvRel_ctxLift H bud env U v hcl hvPos hM hl hwf' hS0.to_envRel
    obtain ⟨u, _, hwu, hBu, hD', hb', _⟩ :=
      (v2ni_isDefEqB_gTypeEq_inv H hSt hvPos hM h hG').2.2.1
        (D.liftN n k) (b.liftN n (k + 1)) rfl
    obtain ⟨TD, hD0⟩ := ihD hwf hwf' hl hD'
    have hSD := v2ni_isDefEqB_type_uniq_wf H hSt hvPos hM hwf' (IsDefEqB.liftN hcl hl hD0) hD'
    have hEvTD : gEval H bud env U v M ρ0 TD = gSort H bud env U v u := by
      have h1 := hSD.gEval_eq H bud env U v hcl hvPos hM hG'
      rw [← hmid, ← hpre] at h1; rw [gEval_liftN H bud env U v M TD pre mid suf] at h1
      simpa only [← hρ0, gEval] using h1
    have hSD0 : SpineTyEq InBound bud env U v Γ TD (.sort u) :=
      spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
        (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hD0) trivial
        (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hD0 hS0.to_envRel).2.1 ⟨hwu, hBu⟩
        (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hD0 hS0).1
        (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
            rw [gSyn_gType, decKSet_encKSet]; exact gSortSyn_self InBound bud env U v hwu Γ)
        (hEvTD.symm ▸ isGType_gSort H bud env U v hwu hBu) hEvTD
    obtain ⟨u1, _, heq1, hD1⟩ := ((IsDefEqTopB.ofB hD0 hSD0).to_tyEqGen_sort hcl).hasType_l
    have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
    obtain ⟨B0, hb0⟩ := ihb (.cons hwf hBu1 hD1) (.cons hwf' hBu hD') (.succ hl) hb'
    exact ⟨.forallE D B0, .lamDF hBu1 hD1 hb0⟩
  | forallE D B ihD ihB =>
    intro k n Γ Γ' T hwf hwf' hl h
    simp only [VExpr.liftN] at h
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
      gEnvRel_ctxLift H bud env U v hcl hvPos hM hl hwf' hS0.to_envRel
    obtain ⟨u, w, hwu, hww, hBu, hBw, hD', hB', _⟩ :=
      (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0 hvPos hM h hG').1.2.2.2.2.2
        (D.liftN n k) (B.liftN n (k + 1)) rfl
    obtain ⟨TD, hD0⟩ := ihD hwf hwf' hl hD'
    have hSD := v2ni_isDefEqB_type_uniq_wf H hSt hvPos hM hwf' (IsDefEqB.liftN hcl hl hD0) hD'
    have hEvTD : gEval H bud env U v M ρ0 TD = gSort H bud env U v u := by
      have h1 := hSD.gEval_eq H bud env U v hcl hvPos hM hG'
      rw [← hmid, ← hpre] at h1; rw [gEval_liftN H bud env U v M TD pre mid suf] at h1
      simpa only [← hρ0, gEval] using h1
    have hSD0 : SpineTyEq InBound bud env U v Γ TD (.sort u) :=
      spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
        (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hD0) trivial
        (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hD0 hS0.to_envRel).2.1 ⟨hwu, hBu⟩
        (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hD0 hS0).1
        (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
            rw [gSyn_gType, decKSet_encKSet]; exact gSortSyn_self InBound bud env U v hwu Γ)
        (hEvTD.symm ▸ isGType_gSort H bud env U v hwu hBu) hEvTD
    obtain ⟨u1, _, heq1, hD1⟩ := ((IsDefEqTopB.ofB hD0 hSD0).to_tyEqGen_sort hcl).hasType_l
    have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
    have hwf1 : CtxWfB InBound bud env U v (D :: Γ) := .cons hwf hBu1 hD1
    have hwf1' : CtxWfB InBound bud env U v (D.liftN n k :: Γ') := .cons hwf' hBu hD'
    obtain ⟨TB, hB0⟩ := ihB hwf1 hwf1' (.succ hl) hB'
    obtain ⟨ρ1, hS1⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf1
    obtain ⟨pre1, mid1, suf1, hpre1, hmid1, hρ1, hG1'⟩ :=
      gEnvRel_ctxLift H bud env U v hcl hvPos hM (.succ hl) hwf1' hS1.to_envRel
    have hSB := v2ni_isDefEqB_type_uniq_wf H hSt hvPos hM hwf1'
      (IsDefEqB.liftN hcl (.succ hl) hB0) hB'
    have hEvTB : gEval H bud env U v M ρ1 TB = gSort H bud env U v w := by
      have h1 := hSB.gEval_eq H bud env U v hcl hvPos hM hG1'
      rw [← hmid1, ← hpre1] at h1; rw [gEval_liftN H bud env U v M TB pre1 mid1 suf1] at h1
      simpa only [← hρ1, gEval] using h1
    have hSB0 : SpineTyEq InBound bud env U v (D :: Γ) TB (.sort w) :=
      spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
        (isDefEqB_closedN_type InBound bud env U v hcl hS1.to_envRel.ctxClosed hB0) trivial
        (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hB0 hS1.to_envRel).2.1 ⟨hww, hBw⟩
        (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hB0 hS1).1
        (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
            rw [gSyn_gType, decKSet_encKSet]; exact gSortSyn_self InBound bud env U v hww (D :: Γ))
        (hEvTB.symm ▸ isGType_gSort H bud env U v hww hBw) hEvTB
    obtain ⟨w1, _, heqW1, hB1⟩ := ((IsDefEqTopB.ofB hB0 hSB0).to_tyEqGen_sort hcl).hasType_l
    exact ⟨.sort (.imax u1 w1), .forallEDF hBu1 (heqW1 v ▸ hBw) hD1 hB1⟩

theorem v2ni_ctx_strengthen_castB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {Γ : List VExpr} {A e0 T : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v (A :: Γ))
    (h : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v (A :: Γ) (e0.liftN 1 0) T) :
    ∃ T0, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e0 T0 := by
  obtain ⟨M, hM⟩ := v2ni_get_model H hSt U v hvPos
  have hwfB := v2ni_ctxWfCastB_to_ctxWfB H hSt hvPos hM hwf
  have hwfB0 : CtxWfB InBound bud env U v Γ := by cases hwfB with | cons h0 _ _ => exact h0
  obtain ⟨_, h1, _⟩ := (v2ni_castB_to_topB H hSt hvPos hM hwf h).hasTypeB_l
  obtain ⟨T0, hT0⟩ := v2ni_ctx_strengthen_isDefEqB H hSt hvPos hM e0 hwfB0 hwfB
    (CtxLift.zero (Δ := [A]) rfl) h1
  exact ⟨T0, isDefEqB_to_isDefEqCastB hT0⟩

/-! ## 5. Unconditional Non-Inductive Extension Combinators (`empty`/`addAx`/`addThm`/`addDefn`) -/

/-- Base `V2NonIndGEnvState` for `VEnv.empty`. -/
theorem v2ni_empty {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) :
    V2NonIndGEnvState H bud Spec.VEnv.empty :=
  ⟨⟨(fun _ _ hc => nomatch hc), (fun _ hd => False.elim hd)⟩,
   envUsesOnlyDeclared_empty,
   (fun _ _ hd => False.elim hd),
   (fun _ _ hd => False.elim hd),
   (fun {_ _ _ _ _ _} _ hc => nomatch hc),
   (fun _ _ _ _ _ _ => ⟨fun _ _ => H.empty,
     ⟨(fun hc => nomatch hc), (fun hc => nomatch hc), (fun hd => False.elim hd)⟩,
     fun _ _ _ _ _ _ => rfl⟩),
   (fun _ hd => False.elim hd)⟩

/-- Level-equivalence congruence (`TyEqGen`) for ANY well-typed `ty : Sort u` (0 `HasTypeSynB`!). -/
theorem v2ni_hasTypeB_instL_equiv {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud env} (hSt : V2NonIndGEnvState H bud env)
    {U0 U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i) {ls1 ls2 : List VLevel}
    (hw1 : ∀ l ∈ ls1, l.WF U) (hw2 : ∀ l ∈ ls2, l.WF U)
    (heq : VLevel.ListEquiv ls1 ls2)
    {ty : VExpr} {u : VLevel} (hTyCl : ty.ClosedN 0)
    (hBu : InBound (u.eval (fun i => (ls1.map (VLevel.eval v)).getD i 0)))
    (hTy : HasTypeB InBound bud env U0 (fun i => (ls1.map (VLevel.eval v)).getD i 0) [] ty
      (.sort u)) :
    ∃ u', InBound (u'.eval v) ∧
      TyEqGen InBound bud env U v u' [] (ty.instL ls1) (ty.instL ls2) := by
  have hcl := hSt.1
  obtain ⟨M, hM0, hConM⟩ := hSt.2.2.2.2.2.1 bud env (AmbientExt.refl hcl) U v hvPos
  have hM := hM0.to_gEnvModel
  have hmeq := vLevel_listEquiv_map_eval heq v
  have hTy1 : HasTypeB InBound bud env U v [] (ty.instL ls1) (.sort (u.inst ls1)) := by
    simpa [HasTypeB, VExpr.instL] using isDefEqB_instL hw1 hTy
  have hTy2 : HasTypeB InBound bud env U v [] (ty.instL ls2) (.sort (u.inst ls2)) := by
    have hTy' : HasTypeB InBound bud env U0 (fun i => (ls2.map (VLevel.eval v)).getD i 0) [] ty
        (.sort u) := by rw [← hmeq]; exact hTy
    simpa [HasTypeB, VExpr.instL] using isDefEqB_instL hw2 hTy'
  have hwu1 : (u.inst ls1).WF U := isDefEqB_levelWF_type InBound bud env U v hcl .nil hTy1
  have hwu2 : (u.inst ls2).WF U := isDefEqB_levelWF_type InBound bud env U v hcl .nil hTy2
  have hBu1 : InBound ((u.inst ls1).eval v) := by rwa [vLevel_eval_inst_d v ls1 u]
  have hBu2 : InBound ((u.inst ls2).eval v) := by
    rw [vLevel_eval_inst_d v ls2 u, ← hmeq]; exact hBu
  obtain ⟨_, _, hMem1, hGT1⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hTy1 .nil
  obtain ⟨_, _, hMem2, hGT2⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hTy2 .nil
  simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu1 hBu1] at hMem1
  simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu2 hBu2] at hMem2
  obtain ⟨_, hRel1, _, hPi1, _⟩ := gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hTy1 .nil
  obtain ⟨_, hRel2, _, hPi2, _⟩ := gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hTy2 .nil
  have mkSyn : ∀ (ls : List VLevel) (hwu : (u.inst ls).WF U) (hBuL : InBound ((u.inst ls).eval v))
      (hMem : H.mem (gEval H bud env U v M [] (ty.instL ls)) (gSortCar H bud env U v (u.inst ls)))
      (hRel : gSpineRel H bud env U v M [] (.sort (u.inst ls))
        (gEval H bud env U v M [] (ty.instL ls)) [] (vExprInstSub (idSub 0) 0 (ty.instL ls)))
      (hPi : ∀ A0 B0, ty.instL ls = .forallE A0 B0 →
        gSpineSyn H bud env U v M [] (ty.instL ls) [] (idSub 0)),
      gSpineSyn H bud env U v M [] (ty.instL ls) [] (idSub 0) := by
    intro ls hwu hBuL hMem hRel hPi
    cases hEqT : ty.instL ls with
    | forallE A0 B0 => rw [← hEqT]; exact hPi A0 B0 hEqT
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
      simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwu hBuL hMem] at hRel
      simpa [gSpineSyn, hEqT] using hRel
  have hSyn1 := mkSyn ls1 hwu1 hBu1 hMem1 hRel1 (hPi1 _ hwu1 hBu1 hMem1)
  have hSyn2 := mkSyn ls2 hwu2 hBu2 hMem2 hRel2 (hPi2 _ hwu2 hBu2 hMem2)
  have hEvEq := gEval_instL_congr H bud env U v M
    (fun {_ _ _} hw1' hw2' heq' => hConM _ _ _ hw1' hw2' heq') hw1 hw2 heq ty []
  have hSp := spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
    (VExpr.closedN_instL hTyCl) (VExpr.closedN_instL hTyCl)
    (hGT1 _ hwu1 hBu1 hMem1).1 (hGT2 _ hwu2 hBu2 hMem2).1 hSyn1 hSyn2
    (isGType_of_mem_gSortCar H bud env U v hBu1 hMem1) hEvEq
  exact ⟨u.inst ls1, hBu1, v2ni_spineTyEq_to_tyEqGen H hSt hvPos hM .nil hBu1 hTy1 hSp⟩

/-- **Unconditional Axiom/Theorem Extension (`v2ni_addAx`, 0 `hNotIndTy`, 0 `HasTypeSynB`!)**: -/
theorem v2ni_addAx {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud bud' : VBudget} {env : Spec.VEnv} (hSt : V2NonIndGEnvState H bud env)
    {name : VName} {uvars : Nat} {ty : VExpr}
    (hFresh : env.constants name = none) (hTyWF : ty.WF uvars 0)
    (hTyUses : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hBudOldC : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us))
    (hBudOldD : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us))
    (hTySort : ∀ us, us.length = uvars → bud'.okConst name us →
      ∃ u, u.WF uvars ∧ InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] ty (.sort u)) :
    V2NonIndGEnvState H bud' (env.addConstRaw name ⟨uvars, ty⟩) := by
  let env' := env.addConstRaw name ⟨uvars, ty⟩
  have hle : env.LE env' := Spec.VEnv.le_addConstRaw hFresh
  have hCl' : env'.Closed := envClosed_addConstRaw hSt.1 hTyWF
  have hUses' : EnvUsesOnlyDeclared env' := envUsesOnlyDeclared_addConstRaw hSt.2.1 hTyUses
  have hAmb01 : AmbientExt bud env bud' env' := ⟨hle, hCl', hBudOldC, hBudOldD⟩
  have hPi' : DefEqsPiInvB InBound bud' env' := fun df us hd hl hok => by
    have hok0 := (hBudOldD df us hd).mp hok
    obtain ⟨h1, h2⟩ := hSt.2.2.1 df us hd hl hok0
    exact ⟨fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := h1 A B h
        ⟨uA, uB, b1, b2, isDefEqB_mono_ambient hAmb01 hA, isDefEqB_mono_ambient hAmb01 hB⟩,
      fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := h2 A B h
        ⟨uA, uB, b1, b2, isDefEqB_mono_ambient hAmb01 hA, isDefEqB_mono_ambient hAmb01 hB⟩⟩
  have hLam' : DefEqsLamInvCastB InBound bud' env' (fun _ _ _ _ _ _ => False) :=
    defEqsLamInvCastB_addConst_fresh hFresh hBudOldC hBudOldD hCl' hSt.2.2.2.1
  have hCtyEq' : ∀ {c ci ls1 ls2 U v}, (∀ i < U, 1 ≤ v i) →
      env'.constants c = some ci → ls1.length = ci.uvars → ls2.length = ci.uvars →
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
      bud'.okConst c (ls1.map (VLevel.eval v)) →
      ∃ u, InBound (u.eval v) ∧
        TyEqGen InBound bud' env' U v u [] (ci.type.instL ls1) (ci.type.instL ls2) := by
    intro c ci ls1 ls2 U v hvP hc hl1 hl2 hw1 hw2 heq hok
    simp only [env', Spec.VEnv.addConstRaw] at hc
    split at hc
    · rename_i heqC; rcases heqC.symm with rfl; injection hc with hci; subst hci
      obtain ⟨u, _, hBu, hTy⟩ := hTySort (ls1.map (VLevel.eval v)) (by simp [hl1]) hok
      obtain ⟨u', hBu', ht⟩ := v2ni_hasTypeB_instL_equiv H hSt hvP hw1 hw2 heq hTyWF.2 hBu hTy
      exact ⟨u', hBu', ni_tyEqGen_mono_ambient hAmb01 ht⟩
    · obtain ⟨u, hBu, ht⟩ := hSt.2.2.2.2.1 hvP hc hl1 hl2 hw1 hw2 heq
        ((hBudOldC c ci _ hc).mp hok)
      exact ⟨u, hBu, ni_tyEqGen_mono_ambient hAmb01 ht⟩
  refine ⟨hCl', hUses', hPi', hLam', hCtyEq', ?_, ?_⟩
  · intro budA envA hAmb1A U v hvPos
    have hAmb0A : AmbientExt bud env budA envA := hAmb1A.trans hle hBudOldC hBudOldD
    obtain ⟨M, hM, hConM⟩ := hSt.2.2.2.2.2.1 budA envA hAmb0A U v hvPos
    let valOf : List VLevel → H.Val := fun ls =>
      let lsC := canonLevels U ls
      let T := gEval H budA envA U v M [] (ty.instL lsC)
      let Q := fun Δ e => IsDefEqB InBound budA envA U v Δ e (.const name lsC) (ty.instL lsC)
      gEffRefl H budA envA U v T (encKSet H Q)
    let M' : VName → List VLevel → H.Val := fun c ls => if c = name then valOf ls else M c ls
    have hAgree : ∀ c ci, env.constants c = some ci → ∀ ls, M' c ls = M c ls := by
      intro c ci hc ls; have hne : c ≠ name := fun h => by subst h; rw [hFresh] at hc; cases hc
      simp [M', hne]
    have hConM' : ∀ c ls1 ls2, (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
        VLevel.ListEquiv ls1 ls2 → M' c ls1 = M' c ls2 := by
      intro c ls1 ls2 hw1 hw2 heq
      by_cases hc : c = name
      · subst hc; simp only [M', ↓reduceIte, valOf]; rw [canonLevels_eq_wf hw1 heq]
      · simp only [M', hc, ↓reduceIte]; exact hConM c ls1 ls2 hw1 hw2 heq
    have hM0' := hM.update_fresh hSt.2.1 hAgree
    have hAgreeP : ∀ c ls, (env.constants c).isNone = false → M' c ls = M c ls := by
      intro c ls h; cases hc : env.constants c with
      | none => simp [hc] at h | some ci => exact hAgree c ci hc ls
    refine ⟨M', ⟨fun _ _ _ hw1 hw2 heq _ => hConM' _ _ _ hw1 hw2 heq, ?_, hM0'.defeq_ok⟩, hConM'⟩
    intro c ci ls hc hlen hwf hokA
    simp only [Spec.VEnv.addConstRaw] at hc
    split at hc
    · rename_i heqC; rcases heqC.symm with rfl; injection hc with hci; subst hci
      have hcA : envA.constants name = some ⟨uvars, ty⟩ :=
        hAmb1A.env_le.1 _ _ (by simp [Spec.VEnv.addConstRaw])
      have hok1 : bud'.okConst name (ls.map (VLevel.eval v)) :=
        (hAmb1A.const_iff name ⟨uvars, ty⟩ _ (by simp [Spec.VEnv.addConstRaw])).mp hokA
      obtain ⟨u, _, hBu0, hTy0⟩ := hTySort (ls.map (VLevel.eval v)) (by simp [hlen]) hok1
      obtain ⟨hLenC, hWfC, hEqC⟩ := canonLevels_spec hwf
      have hMapC : (canonLevels U ls).map (VLevel.eval v) = ls.map (VLevel.eval v) :=
        (vLevel_listEquiv_map_eval hEqC v).symm
      have hTyL : HasTypeB InBound bud env U v [] (ty.instL ls) (.sort (u.inst ls)) := by
        simpa [HasTypeB, VExpr.instL] using isDefEqB_instL hwf hTy0
      have hTyLC : HasTypeB InBound bud env U v []
          (ty.instL (canonLevels U ls)) (.sort (u.inst (canonLevels U ls))) := by
        have hTy0' : HasTypeB InBound bud env uvars
            (fun i => ((canonLevels U ls).map (VLevel.eval v)).getD i 0) [] ty (.sort u) := by
          rw [hMapC]; exact hTy0
        simpa [HasTypeB, VExpr.instL] using isDefEqB_instL hWfC hTy0'
      have hwu : (u.inst ls).WF U := VLevel.inst_wf u hwf
      have hwuC : (u.inst (canonLevels U ls)).WF U := VLevel.inst_wf u hWfC
      have hBu : InBound ((u.inst ls).eval v) := by rwa [vLevel_eval_inst_d v ls u]
      have hBuC : InBound ((u.inst (canonLevels U ls)).eval v) := by
        rw [← (vLevel_equiv_inst_r hEqC u) v]; exact hBu
      obtain ⟨_, _, hMemT, hGTT⟩ :=
        gEval_sound_sem_on H budA envA bud env U v hAmb0A hvPos hM hTyL .nil
      simp only [gSpineCar, gEval, gEffCar_gSort H budA envA U v hwu hBu] at hMemT
      obtain ⟨_, hRelT, _, hPiT, _⟩ :=
        gEval_sound_rel_on H budA envA bud env U v hAmb0A hvPos hM hTyL .nil
      simp only [gSpineRel, gEval, gEffRel_gSort H budA envA U v hwu hBu hMemT] at hRelT
      have hclTyL : (ty.instL ls).ClosedN 0 := VExpr.closedN_instL hTyWF.2
      have hclTyLC : (ty.instL (canonLevels U ls)).ClosedN 0 := VExpr.closedN_instL hTyWF.2
      have hTyU : (ty.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
        rw [vExpr_hasConst_instL]; exact hTyUses
      have hEvEqM := gEval_congr_M H budA envA U v hAgreeP (ty.instL ls) [] hTyU
      have hEvEqC := gEval_instL_congr H budA envA U v M
        (fun {_ _ _} hw1' hw2' heq' => hConM _ _ _ hw1' hw2' heq') hWfC hwf
        (VLevel.listEquiv_symm hEqC) ty []
      have hGT_T : GTypeSem H budA envA U v M' [] (ty.instL ls) :=
        (gTypeSem_congr_M H budA envA U v hAgreeP (ty.instL ls) [] hTyU).mpr
          (hGTT (u.inst ls) hwu hBu hMemT).1
      have hSp_T : ∀ Δ, gSpineSyn H budA envA U v M' [] (ty.instL ls) Δ [] := by
        intro Δ
        apply (gSpineSyn_congr_M H budA envA U v hAgreeP (ty.instL ls) [] Δ [] hTyU).mpr
        have hSp0 : gSpineSyn H budA envA U v M [] (ty.instL ls) [] [] := by
          cases hTyEq : ty.instL ls with
          | forallE A B => rw [← hTyEq]; exact hPiT (u.inst ls) hwu hBu hMemT A B hTyEq
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
            simpa [gSpineSyn, hTyEq] using hRelT
        have hW := gSpineSyn_weaken_ctxConv H budA envA U v M hAmb1A.envA_closed hvPos
          hclTyL (hGTT (u.inst ls) hwu hBu hMemT).1 (pre := Δ) (.refl (Δ ++ [])) hSp0
        simpa [VExpr.liftN_closed hclTyL] using hW
      let lsC := canonLevels U ls
      let T := gEval H budA envA U v M [] (ty.instL lsC)
      let Q : List VExpr → VExpr → Prop := fun Δ e =>
        IsDefEqB InBound budA envA U v Δ e (.const name lsC) (ty.instL lsC)
      have hMemTC : H.mem T (gSortCar H budA envA U v (u.inst ls)) := by
        dsimp only [T, lsC]; rw [hEvEqC]; exact hMemT
      have hGisT : IsGType H budA envA U v T := isGType_of_mem_gSortCar H budA envA U v hBu hMemTC
      obtain ⟨_, _, _, synT, _, _, _, _, hTeq, _, _, hTySyn, _, _, _, _, hreflT⟩ :=
        mem_gSortCar_isGTypeAt H budA envA U v hMemTC
      have hSynTC : ∀ Δ, decKSet H synT Δ (ty.instL lsC) := by
        intro Δ
        obtain ⟨_, hRelC, _, _, _⟩ :=
          gEval_sound_rel_on H budA envA bud env U v hAmb0A hvPos hM hTyLC (Δ := []) .nil
        have hMemC' : H.mem (gEval H budA envA U v M [] (ty.instL lsC))
            (gSortCar H budA envA U v (u.inst lsC)) := by
          have := (gEval_sound_sem_on H budA envA bud env U v hAmb0A hvPos hM hTyLC .nil).2.2.1
          simpa [gSpineCar, gEval, gEffCar_gSort H budA envA U v hwuC hBuC] using this
        have hRelC' : decKSet H (gSyn H T) [] (ty.instL lsC) := by
          simp only [gSpineRel, gEval] at hRelC
          rw [gEffRel_gSort H budA envA U v hwuC hBuC hMemC', instSub_closed hclTyLC] at hRelC
          exact hRelC
        rw [hTeq, gSyn_gType] at hRelC'
        have hW := hTySyn.2.1 [] Δ (ty.instL lsC) hRelC'
        rw [VExpr.liftN_closed hclTyLC] at hW; simpa using hW
      have hQ_tm : IsTmSyn InBound budA envA U v (decKSet H synT) Q :=
        ⟨fun Δ _ he => ⟨ty.instL lsC, hSynTC Δ, IsDefEqB.refl_l he⟩,
         fun _ pre _ he => by
           have hw := IsDefEqB.weakenN (Δ := pre) hAmb1A.envA_closed he
           have hL0 := VExpr.liftN_closed (n := pre.length) (k := 0) hclTyLC
           rw [hL0] at hw
           simpa [Q, VExpr.liftN] using hw,
         fun _ _ _ hcc he => isDefEqB_ctxConvB hAmb1A.envA_closed hcc he,
         fun Δ _ _ he1 he2 A hA =>
           (hTySyn.2.2.2.1 Δ (ty.instL lsC) A (hSynTC Δ) hA).transfer_isDefEqB hBu
             (.trans he1 (.symm he2)),
         fun Δ _ _ he1 ⟨A, hA, h12⟩ =>
           .trans (.symm ((hTySyn.2.2.2.1 Δ A (ty.instL lsC) hA (hSynTC Δ)).transfer_isDefEqB hBu
             h12)) he1⟩
      have hQeq : decKSet H (encKSet H Q) = Q := by
        funext Δ e; exact propext (decKSet_encKSet H Q Δ e)
      have hValMem : H.mem (valOf ls) (gEffCar H budA envA U v T) :=
        gEffRefl_mem H budA envA U v hAmb1A.envA_closed hvPos (encKSet_mem_powerset H Q)
      have hValRel : ∀ Δ, gEffRel H budA envA U v T (valOf ls) Δ (.const name ls) := by
        intro Δ
        change gEffRel H budA envA U v T (gEffRefl H budA envA U v T (encKSet H Q)) Δ _
        rw [gEffRel_of_isGType H budA envA U v hGisT, gEffRefl_of_isGType H budA envA U v hGisT,
          hTeq, gRelMap_gType, gReflMap_gType]
        have hConstEq : Q Δ (.const name ls) :=
          .symm (.constDF hcA (hLenC.trans hlen) hlen hWfC hwf (VLevel.listEquiv_symm hEqC)
            (by rw [hMapC]; exact hokA))
        exact (hreflT (encKSet H Q) (encKSet_mem_powerset H Q)).2 (hQeq.symm ▸ hQ_tm) Δ _
          (by rw [decKSet_encKSet]; exact hConstEq)
      have hEqTM' : gEval H budA envA U v M' [] (ty.instL ls) = T := by
        rw [hEvEqM]; exact hEvEqC.symm
      refine ⟨⟨u.inst ls, hwu, hBu, by rw [hEqTM']; exact hMemTC⟩, hGT_T,
        by simp only [M', ↓reduceIte]; rw [hEqTM']; exact hValMem,
        hSp_T, fun Δ => by simp only [M', ↓reduceIte]; rw [hEqTM']; exact hValRel Δ⟩
    · exact hM0'.const_ok hc hlen hwf hokA
  · intro df hdf
    obtain ⟨c, hlhs, hci, hSem⟩ := hSt.2.2.2.2.2.2 df hdf
    refine ⟨c, hlhs, hle.1 c _ hci, fun budA envA hAmb1A U v hvP M hM ls hl hwf hok => ?_⟩
    exact hSem budA envA (hAmb1A.trans hle hBudOldC hBudOldD) U v hvP M hM ls hl hwf
      ((hBudOldD df _ hdf).mp hok)

/-- Unconditional theorem extension (`v2ni_addThm`). -/
theorem v2ni_addThm {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud bud' : VBudget} {env : Spec.VEnv} (hSt : V2NonIndGEnvState H bud env)
    {name : VName} {uvars : Nat} {ty : VExpr}
    (hFresh : env.constants name = none) (hTyWF : ty.WF uvars 0)
    (hTyUses : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hBudOldC : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us))
    (hBudOldD : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us))
    (hTySort : ∀ us, us.length = uvars → bud'.okConst name us →
      ∃ u, u.WF uvars ∧ InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] ty (.sort u)) :
    V2NonIndGEnvState H bud' (env.addConstRaw name ⟨uvars, ty⟩) :=
  v2ni_addAx H hSt hFresh hTyWF hTyUses hBudOldC hBudOldD hTySort

/-- **Unconditional General `defn` Extension (`v2ni_addDefn`, 0 `DefnRhsSynOk`, 0 `hNotIndTy`)**: -/
theorem v2ni_addDefn {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud bud' : VBudget} {env : Spec.VEnv} (hSt : V2NonIndGEnvState H bud env)
    {name : VName} {uvars : Nat} {ty val : VExpr}
    (hFresh : env.constants name = none)
    (hTyWF : ty.WF uvars 0) (hValWF : val.WF uvars 0)
    (hTyUses : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hBudOldC : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us))
    (hBudOldD : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us))
    (hConstImpDf : ∀ us, us.length = uvars → bud'.okConst name us →
      bud'.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us)
    (hValTy : ∀ us, us.length = uvars →
      (bud'.okConst name us ∨
        bud'.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us) →
      HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] val ty)
    (hTySort : ∀ us, us.length = uvars →
      (bud'.okConst name us ∨
        bud'.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us) →
      ∃ u, u.WF uvars ∧ InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] ty (.sort u)) :
    V2NonIndGEnvState H bud'
      ((env.addConstRaw name ⟨uvars, ty⟩).addDefEq
        ⟨uvars, .const name (VLevel.params uvars), val, ty⟩) := by
  let dfNew : VDefEq := ⟨uvars, .const name (VLevel.params uvars), val, ty⟩
  let env1 := env.addConstRaw name ⟨uvars, ty⟩
  let env' := env1.addDefEq dfNew
  have hle : env.LE env' := ⟨(Spec.VEnv.le_addConstRaw hFresh).1, fun _ hd => Or.inl hd⟩
  have hParamsWF : ∀ l ∈ VLevel.params uvars, l.WF uvars := by
    intro l hl; simp only [VLevel.params, List.mem_map, List.mem_range] at hl
    obtain ⟨i, hi, rfl⟩ := hl; exact hi
  have hCl1 : env1.Closed := envClosed_addConstRaw hSt.1 hTyWF
  have hCl' : env'.Closed :=
    ⟨hCl1.1, fun df hd => hd.elim (hSt.1.2 df) (fun h => h ▸ ⟨⟨hParamsWF, trivial⟩, hValWF, hTyWF⟩)⟩
  have hUses1 : EnvUsesOnlyDeclared env1 := envUsesOnlyDeclared_addConstRaw hSt.2.1 hTyUses
  have hMono1 : ∀ e : VExpr, e.hasConst (fun n => (env.constants n).isNone) = false →
      e.hasConst (fun n => (env1.constants n).isNone) = false := by
    intro e he; induction e with
    | bvar _ | sort _ => rfl
    | const c _ =>
      simp only [VExpr.hasConst, env1, Spec.VEnv.addConstRaw] at he ⊢
      split
      · rfl
      · exact he
    | app f a ih1 ih2 | lam f a ih1 ih2 | forallE f a ih1 ih2 =>
      simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he ⊢; exact ⟨ih1 he.1, ih2 he.2⟩
  have hUses' : EnvUsesOnlyDeclared env' :=
    ⟨hUses1.1, fun df hd => hd.elim (hUses1.2 df) (fun h => h ▸
      ⟨by simp [dfNew, VExpr.hasConst, env', Spec.VEnv.addDefEq, env1, Spec.VEnv.addConstRaw],
       hMono1 _ hValUses, hMono1 _ hTyUses⟩)⟩
  have hAmb01 : AmbientExt bud env bud' env' := ⟨hle, hCl', hBudOldC, hBudOldD⟩
  have hPi' : DefEqsPiInvB InBound bud' env' := fun df us hd hl hok => by
    rcases hd with hd0 | rfl
    · obtain ⟨h1, h2⟩ := hSt.2.2.1 df us hd0 hl ((hBudOldD df us hd0).mp hok)
      exact ⟨fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := h1 A B h
          ⟨uA, uB, b1, b2, isDefEqB_mono_ambient hAmb01 hA, isDefEqB_mono_ambient hAmb01 hB⟩,
        fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := h2 A B h
          ⟨uA, uB, b1, b2, isDefEqB_mono_ambient hAmb01 hA, isDefEqB_mono_ambient hAmb01 hB⟩⟩
    · refine ⟨(fun _ _ h => nomatch h), fun A B hValEq => ?_⟩
      have hV0 := hValTy us hl (Or.inr hok)
      dsimp only [dfNew] at hValEq; rw [hValEq] at hV0
      have hInv := isDefEqB_pi_inv_both hSt.1 hSt.2.2.1 hV0
      obtain ⟨uA, uB, hBuA, hBuB, hA, hB⟩ := hInv.1 A B rfl
      exact ⟨uA, uB, hBuA, hBuB, isDefEqB_mono_ambient hAmb01 hA, isDefEqB_mono_ambient hAmb01 hB⟩
  have hLam' : DefEqsLamInvCastB InBound bud' env' (fun _ _ _ _ _ _ => False) := by
    intro df us hd hl hok
    rcases hd with hd0 | rfl
    · obtain ⟨h1, h2⟩ := hSt.2.2.2.1 df us hd0 hl ((hBudOldD df us hd0).mp hok)
      exact ⟨fun A b h => let ⟨uA, B, hBu, hA, hb⟩ := h1 A b h
          ⟨uA, B, hBu, isDefEqCastB_mono_ambient hAmb01 hA, isDefEqCastB_mono_ambient hAmb01 hb⟩,
        fun A b h => let ⟨uA, B, hBu, hA, hb⟩ := h2 A b h
          ⟨uA, B, hBu, isDefEqCastB_mono_ambient hAmb01 hA, isDefEqCastB_mono_ambient hAmb01 hb⟩⟩
    · refine ⟨(fun _ _ h => nomatch h), fun A b hValEq => ?_⟩
      have hV0 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) uvars
          (fun i => us.getD i 0) [] (.lam A b) ty :=
        hValEq ▸ isDefEqB_to_isDefEqCastB (hValTy us hl (Or.inr hok))
      obtain ⟨uA, B, hBu, hA, hb⟩ := isDefEqCastB_lam_inv hSt.1 hSt.2.2.2.1 (fun h => h.elim) hV0
      exact ⟨uA, B, hBu, isDefEqCastB_mono_ambient hAmb01 hA, isDefEqCastB_mono_ambient hAmb01 hb⟩
  have hCtyEq' : ∀ {c ci ls1 ls2 U v}, (∀ i < U, 1 ≤ v i) →
      env'.constants c = some ci → ls1.length = ci.uvars → ls2.length = ci.uvars →
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
      bud'.okConst c (ls1.map (VLevel.eval v)) →
      ∃ u, InBound (u.eval v) ∧
        TyEqGen InBound bud' env' U v u [] (ci.type.instL ls1) (ci.type.instL ls2) := by
    intro c ci ls1 ls2 U v hvP hc hl1 hl2 hw1 hw2 heq hok
    simp only [env', Spec.VEnv.addDefEq, env1, Spec.VEnv.addConstRaw] at hc
    split at hc
    · rename_i heqC; rcases heqC.symm with rfl; injection hc with hci; subst hci
      obtain ⟨u, _, hBu, hTy⟩ := hTySort (ls1.map (VLevel.eval v)) (by simp [hl1]) (Or.inl hok)
      obtain ⟨u', hBu', ht⟩ := v2ni_hasTypeB_instL_equiv H hSt hvP hw1 hw2 heq hTyWF.2 hBu hTy
      exact ⟨u', hBu', ni_tyEqGen_mono_ambient hAmb01 ht⟩
    · obtain ⟨u, hBu, ht⟩ := hSt.2.2.2.2.1 hvP hc hl1 hl2 hw1 hw2 heq
        ((hBudOldC c ci _ hc).mp hok)
      exact ⟨u, hBu, ni_tyEqGen_mono_ambient hAmb01 ht⟩
  refine ⟨hCl', hUses', hPi', hLam', hCtyEq', ?_, ?_⟩
  · intro budA envA hAmb1A U v hvPos
    have hAmb0A : AmbientExt bud env budA envA := hAmb1A.trans hle hBudOldC hBudOldD
    obtain ⟨M, hM, hConM⟩ := hSt.2.2.2.2.2.1 budA envA hAmb0A U v hvPos
    let M' : VName → List VLevel → H.Val := fun c ls =>
      if c = name then gEval H budA envA U v M [] (val.instL ls) else M c ls
    have hAgree : ∀ c ci, env.constants c = some ci → ∀ ls, M' c ls = M c ls := by
      intro c ci hc ls; have hne : c ≠ name := fun h => by subst h; rw [hFresh] at hc; cases hc
      simp [M', hne]
    have hConM' : ∀ c ls1 ls2, (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
        VLevel.ListEquiv ls1 ls2 → M' c ls1 = M' c ls2 := by
      intro c ls1 ls2 hw1 hw2 heq
      by_cases hc : c = name
      · subst hc; simp only [M', ↓reduceIte]
        exact gEval_instL_congr H budA envA U v M
          (fun {_ _ _} hw1' hw2' heq' => hConM _ _ _ hw1' hw2' heq') hw1 hw2 heq val []
      · simp only [M', hc, ↓reduceIte]; exact hConM c ls1 ls2 hw1 hw2 heq
    have hM0' := hM.update_fresh hSt.2.1 hAgree
    have hAgreeP : ∀ c ls, (env.constants c).isNone = false → M' c ls = M c ls := by
      intro c ls h; cases hc : env.constants c with
      | none => simp [hc] at h | some ci => exact hAgree c ci hc ls
    have hValSpec : ∀ (ls : List VLevel), ls.length = uvars → (∀ l ∈ ls, l.WF U) →
        (bud'.okConst name (ls.map (VLevel.eval v)) ∨
          bud'.okDefEq dfNew (ls.map (VLevel.eval v))) →
        (∃ u, u.WF U ∧ InBound (u.eval v) ∧
          H.mem (gEval H budA envA U v M' [] (ty.instL ls)) (gSortCar H budA envA U v u)) ∧
        GTypeSem H budA envA U v M' [] (ty.instL ls) ∧
        H.mem (gEval H budA envA U v M' [] (val.instL ls))
          (gEffCar H budA envA U v (gEval H budA envA U v M' [] (ty.instL ls))) ∧
        (∀ l, l.WF U → InBound (l.eval v) →
          H.mem (gEval H budA envA U v M' [] (val.instL ls)) (gSortCar H budA envA U v l) →
          GTypeSem H budA envA U v M' [] (val.instL ls)) ∧
        (∀ A B, val.instL ls = .forallE A B →
          ∀ Δ, gSpineSyn H budA envA U v M' [] (val.instL ls) Δ []) ∧
        (∀ Δ, gSpineSyn H budA envA U v M' [] (ty.instL ls) Δ []) ∧
        (∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M' [] (ty.instL ls))
          (gEval H budA envA U v M' [] (val.instL ls)) Δ (val.instL ls)) := by
      intro ls hlen hwf hok
      have hValB : HasTypeB InBound bud env U v [] (val.instL ls) (ty.instL ls) :=
        isDefEqB_instL hwf (hValTy (ls.map (VLevel.eval v)) (by simp [hlen]) hok)
      obtain ⟨u, _, hBu0, hTyS0⟩ := hTySort (ls.map (VLevel.eval v)) (by simp [hlen]) hok
      have hTyB : HasTypeB InBound bud env U v [] (ty.instL ls) (.sort (u.inst ls)) := by
        simpa [HasTypeB, VExpr.instL] using isDefEqB_instL hwf hTyS0
      have hwu : (u.inst ls).WF U := VLevel.inst_wf u hwf
      have hBu : InBound ((u.inst ls).eval v) := by rwa [vLevel_eval_inst_d v ls u]
      have hTyU : (ty.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
        rw [vExpr_hasConst_instL]; exact hTyUses
      have hValU : (val.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
        rw [vExpr_hasConst_instL]; exact hValUses
      have hEvT := gEval_congr_M H budA envA U v hAgreeP (ty.instL ls) [] hTyU
      have hEvV := gEval_congr_M H budA envA U v hAgreeP (val.instL ls) [] hValU
      obtain ⟨_, _, hMemT, _⟩ :=
        gEval_sound_sem_on H budA envA bud env U v hAmb0A hvPos hM hTyB .nil
      simp only [gSpineCar, gEval, gEffCar_gSort H budA envA U v hwu hBu] at hMemT
      obtain ⟨_, hGT_T0, hMemV, hGTV⟩ :=
        gEval_sound_sem_on H budA envA bud env U v hAmb0A hvPos hM hValB .nil
      have hGisT := isGType_of_mem_gSortCar H budA envA U v hBu hMemT
      rw [gSpineCar_of_isGType H budA envA U v M hGisT] at hMemV
      obtain ⟨hSpT0, hRelV0, _, _, _⟩ :=
        gEval_sound_rel_on H budA envA bud env U v hAmb0A hvPos hM hValB .nil
      rw [gSpineRel_of_isGType H budA envA U v M hGisT,
        instSub_closed (VExpr.closedN_instL hValWF.2)] at hRelV0
      have hclTyL : (ty.instL ls).ClosedN 0 := VExpr.closedN_instL hTyWF.2
      have hclValL : (val.instL ls).ClosedN 0 := VExpr.closedN_instL hValWF.2
      refine ⟨⟨u.inst ls, hwu, hBu, by rwa [hEvT]⟩,
        (gTypeSem_congr_M H budA envA U v hAgreeP (ty.instL ls) [] hTyU).mpr hGT_T0,
        by rwa [hEvT, hEvV],
        fun l hwl hBl hml =>
          (gTypeSem_congr_M H budA envA U v hAgreeP (val.instL ls) [] hValU).mpr
            (hGTV l hwl hBl (by rwa [← hEvV])).1,
        fun A B hEq Δ => (gSpineSyn_congr_M H budA envA U v hAgreeP (val.instL ls) [] Δ []
          hValU).mpr (by
          obtain ⟨uA, uB, hBuA, hBuB, hA, hB⟩ :=
            (isDefEqB_pi_inv_both hSt.1 hSt.2.2.1 hValB).1 A B hEq
          have hPiB : HasTypeB InBound bud env U v [] (val.instL ls) (.sort (.imax uA uB)) :=
            hEq.symm ▸ .forallEDF hBuA hBuB hA hB
          have hwuA : uA.WF U := isDefEqB_levelWF_type InBound bud env U v hSt.1 .nil hA
          have hwuB : uB.WF U := isDefEqB_levelWF_type InBound bud env U v hSt.1
            (.cons .nil (isDefEqB_levelWF hSt.1 hA).1) hB
          have hBim := inBound_imax H hBuA hBuB
          obtain ⟨_, _, hMemPi, hGTPi⟩ :=
            gEval_sound_sem_on H budA envA bud env U v hAmb0A hvPos hM hPiB .nil
          simp only [gSpineCar, gEval,
            gEffCar_gSort H budA envA U v (l := .imax uA uB) ⟨hwuA, hwuB⟩ hBim] at hMemPi
          obtain ⟨_, _, _, hPiSyn, _⟩ :=
            gEval_sound_rel_on H budA envA bud env U v hAmb0A hvPos hM hPiB .nil
          have hSp0 := hPiSyn (.imax uA uB) ⟨hwuA, hwuB⟩ hBim hMemPi A B hEq
          have hW := gSpineSyn_weaken_ctxConv H budA envA U v M hAmb1A.envA_closed hvPos
            hclValL (hGTPi (.imax uA uB) ⟨hwuA, hwuB⟩ hBim hMemPi).1 (pre := Δ)
            (.refl (Δ ++ [])) hSp0
          simpa [VExpr.liftN_closed hclValL] using hW),
        fun Δ => (gSpineSyn_congr_M H budA envA U v hAgreeP (ty.instL ls) [] Δ [] hTyU).mpr (by
          have hW := gSpineSyn_weaken_ctxConv H budA envA U v M hAmb1A.envA_closed hvPos hclTyL
            hGT_T0 (pre := Δ) (.refl (Δ ++ [])) hSpT0
          simpa [VExpr.liftN_closed hclTyL] using hW),
        fun Δ => ?_⟩
      rw [hEvT, hEvV]
      have hGtT := mem_gSortCar_isGTypeAt H budA envA U v hMemT
      rw [gEffRel_of_isGType H budA envA U v hGisT] at hRelV0 ⊢
      obtain ⟨_, _, _, synT, carT, relT, _, _, hTeq, _, _, _, _, _, _, hrelS, _⟩ := hGtT
      rw [hTeq, gRelMap_gType] at hRelV0 ⊢
      rw [gEffCar_of_isGType H budA envA U v hGisT, hTeq, gCar_gType] at hMemV
      have hW := (hrelS _ hMemV).2.2.1 [] Δ (val.instL ls) hRelV0
      simpa [VExpr.liftN_closed hclValL] using hW
    refine ⟨M', ⟨fun _ _ _ hw1 hw2 heq _ => hConM' _ _ _ hw1 hw2 heq, ?_, ?_⟩, hConM'⟩
    · intro c ci ls hc hlen hwf hokA
      simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw] at hc
      split at hc
      · rename_i heqC; rcases heqC.symm with rfl; injection hc with hci; subst hci
        have hok1 : bud'.okConst name (ls.map (VLevel.eval v)) :=
          (hAmb1A.const_iff name ⟨uvars, ty⟩ _
            (by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw])).mp hokA
        have hokDfA : budA.okDefEq dfNew (ls.map (VLevel.eval v)) :=
          (hAmb1A.defeq_iff dfNew _ (Or.inr rfl)).mpr
            (hConstImpDf (ls.map (VLevel.eval v)) (by simp [hlen]) hok1)
        obtain ⟨hSort, hGT, hMemV, _, _, hSpT, hRelV⟩ := hValSpec ls hlen hwf (Or.inl hok1)
        have hValU : (val.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
          rw [vExpr_hasConst_instL]; exact hValUses
        have hEvV : gEval H budA envA U v M' [] (val.instL ls) = M' name ls := by
          simp only [M', ↓reduceIte]
          exact gEval_congr_M H budA envA U v hAgreeP (val.instL ls) [] hValU
        rw [hEvV] at hMemV hRelV
        refine ⟨hSort, hGT, hMemV, hSpT, fun Δ => ?_⟩
        obtain ⟨u, _, hBu, hMemT⟩ := hSort
        have hGisT := isGType_of_mem_gSortCar H budA envA U v hBu hMemT
        have hEx : IsDefEqB InBound budA envA U v Δ (.const name ls) (val.instL ls)
            (ty.instL ls) := by
          have h1 := IsDefEqB.extra (InBound := InBound) (bud := budA) (env := envA) (U := U)
            (v := v) (Γ := Δ) (hAmb1A.env_le.2 dfNew (Or.inr rfl)) hlen hwf hokDfA
          simpa [dfNew, VExpr.instL, ni_vLevel_params_inst uvars ls hlen] using h1
        have hRelC := gSpineRel_closed_isDefEqB H budA envA U v M' hAmb1A.envA_closed hvPos
          (VExpr.closedN_instL hTyWF.2) hGT
          (by rw [gSpineCar_of_isGType H budA envA U v M' hGisT]; exact hMemV) (hSpT Δ)
          (by rw [gSpineRel_of_isGType H budA envA U v M' hGisT]; exact hRelV Δ)
          (by rw [instSub_closed (VExpr.closedN_instL hTyWF.2)]; exact .symm hEx)
        rwa [gSpineRel_of_isGType H budA envA U v M' hGisT] at hRelC
      · exact hM0'.const_ok hc hlen hwf hokA
    · intro df ls hd hlen hwf hokA
      rcases hd with hd0 | rfl
      · exact hM0'.defeq_ok hd0 hlen hwf hokA
      · have hok1 : bud'.okDefEq dfNew (ls.map (VLevel.eval v)) :=
          (hAmb1A.defeq_iff dfNew _ (Or.inr rfl)).mp hokA
        obtain ⟨hSort, hGT, hMemV, hGTV, hPiV, hSpT, hRelV⟩ := hValSpec ls hlen hwf (Or.inr hok1)
        have hLhsEq : dfNew.lhs.instL ls = .const name ls := by
          dsimp only [dfNew]; exact ni_vExpr_instL_params uvars ls hlen name
        have hValU : (val.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
          rw [vExpr_hasConst_instL]; exact hValUses
        have hEvL : gEval H budA envA U v M' [] (dfNew.lhs.instL ls) =
            gEval H budA envA U v M' [] (val.instL ls) := by
          rw [hLhsEq]; simp only [gEval, M', ↓reduceIte]
          exact (gEval_congr_M H budA envA U v hAgreeP (val.instL ls) [] hValU).symm
        have ⟨u, _, hBu, hMemT⟩ := hSort
        have hGisT := isGType_of_mem_gSortCar H budA envA U v hBu hMemT
        have hRelL : ∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M' [] (ty.instL ls))
            (gEval H budA envA U v M' [] (dfNew.lhs.instL ls)) Δ (dfNew.lhs.instL ls) := by
          intro Δ
          have hEx : IsDefEqB InBound budA envA U v Δ (dfNew.lhs.instL ls) (val.instL ls)
              (ty.instL ls) :=
            IsDefEqB.extra (hAmb1A.env_le.2 dfNew (Or.inr rfl)) hlen hwf hokA
          have hRelC := gSpineRel_closed_isDefEqB H budA envA U v M' hAmb1A.envA_closed hvPos
            (VExpr.closedN_instL hTyWF.2) hGT
            (by rw [gSpineCar_of_isGType H budA envA U v M' hGisT]; exact hMemV) (hSpT Δ)
            (by rw [gSpineRel_of_isGType H budA envA U v M' hGisT]; exact hRelV Δ)
            (by rw [instSub_closed (VExpr.closedN_instL hTyWF.2)]; exact .symm hEx)
          rw [hEvL]; rwa [gSpineRel_of_isGType H budA envA U v M' hGisT] at hRelC
        refine ⟨hEvL, hSort, hGT, hEvL.symm ▸ hMemV, fun l hwl hBl hml => ?_,
          (fun A B hEq => by rw [hLhsEq] at hEq; cases hEq),
          hPiV, hSpT, hRelL, fun Δ => hEvL.symm ▸ hRelV Δ⟩
        have hGTv := hGTV l hwl hBl (hEvL ▸ hml)
        rw [hLhsEq] at hml ⊢
        exact ⟨⟨l, hwl, hBl, hml⟩, hGTv⟩
  · intro df hdf
    rcases hdf with hd0 | rfl
    · obtain ⟨c, hlhs, hci, hSem⟩ := hSt.2.2.2.2.2.2 df hd0
      refine ⟨c, hlhs, hle.1 c _ hci, fun budA envA hAmb1A U v hvP M hM ls hl hwf hok => ?_⟩
      exact hSem budA envA (hAmb1A.trans hle hBudOldC hBudOldD) U v hvP M hM ls hl hwf
        ((hBudOldD df _ hd0).mp hok)
    · refine ⟨name, rfl, by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
        fun budA envA hAmb1A U v hvP M hM ls hl hwf hok => ?_⟩
      have hAmb0A : AmbientExt bud env budA envA := hAmb1A.trans hle hBudOldC hBudOldD
      have hValB : HasTypeB InBound bud env U v [] (val.instL ls) (ty.instL ls) :=
        isDefEqB_instL hwf (hValTy (ls.map (VLevel.eval v)) (by simp [hl]) (Or.inr hok))
      refine ⟨fun Γ ρ hG => ?_,
        (v2ni_isDefEqB_const_isGType_on H hSt hAmb0A hvP hM hValB).1⟩
      have hValW : HasTypeB InBound bud env U v Γ (val.instL ls) (ty.instL ls) := by
        have hW := IsDefEqB.weakenN (Δ := Γ) hSt.1 hValB
        rw [List.append_nil, VExpr.liftN_closed (VExpr.closedN_instL hValWF.2),
            VExpr.liftN_closed (VExpr.closedN_instL hTyWF.2)] at hW
        exact hW
      exact (v2ni_isDefEqB_sem_type_inv_on H hSt hAmb0A hvP hM hValW hG).1

end

#assert_std3 V2NonIndDefEqSemInv
#assert_std3 V2NonIndGEnvState
#assert_std3 v2ni_isDefEqB_sem_type_inv_on
#assert_std3 v2ni_isDefEqB_const_isGType_on
#assert_std3 v2ni_isDefEqB_gTypeEq_inv
#assert_std3 v2ni_isDefEqB_type_uniq_wf
#assert_std3 v2ni_spineTyEq_to_tyEqGen
#assert_std3 v2ni_spineTyEq_trans_wf
#assert_std3 v2ni_topB_cast_spine
#assert_std3 v2ni_topB_to_isDefEqB
#assert_std3 v2ni_castB_to_topB_of_ctxWfB
#assert_std3 v2ni_ctxWfCastB_to_ctxWfB
#assert_std3 v2ni_castB_to_topB
#assert_std3 v2ni_get_model
#assert_std3 v2ni_piDomTransfer
#assert_std3 v2ni_betaOneSound
#assert_std3 v2ni_pi_sort_disj
#assert_std3 v2ni_tyEqGen_to_castB_of_hasType
#assert_std3 v2ni_pi_inj
#assert_std3 v2ni_castB_to_env_isDefEq
#assert_std3 v2ni_hasTypeCastB_to_hasTypeB
#assert_std3 v2ni_ctx_strengthen_isDefEqB
#assert_std3 v2ni_ctx_strengthen_castB
#assert_std3 v2ni_empty
#assert_std3 v2ni_hasTypeB_instL_equiv
#assert_std3 v2ni_addAx
#assert_std3 v2ni_addThm
#assert_std3 v2ni_addDefn

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeMetaCr
