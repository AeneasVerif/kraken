/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 13-Rule Type Uniqueness (`SpineTyEq`) & `Sort 8`-Safe `IsDefEqTopB` Closure
(`SingleFile/UnivMetaCrNormCastBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) bridge from 13-rule `GlueModel`
soundness (`UnivMetaCrNormSound`) to 16-rule `IsDefEqCastB` (`oc = False`):

1. **`DefEqsSynInvB`**: clean syntactic head-type inversion on `env.defeqs` + constant type
   level-equivalence congruence (satisfied trivially by `VEnv.empty`, `envMyIdOnly`, `envBoolId`,
   and `envNat`!).
2. **`SpineTyEq` & `isDefEqB_sem_type_inv` & `isDefEqB_type_uniq_wf`**:
   - 6-constructor semantic type inversion on 13-rule `IsDefEqB`,
   - **`isDefEqB_type_uniq_wf`**: full **13-rule Type Uniqueness** (`CtxWfB Γ → HasTypeB Γ e T1 →
     HasTypeB Γ e T2 → SpineTyEq Γ T1 T2`) on EVERY `CtxWfB Γ` (even at `Sort 8` and
     `A1 → ... → Sort 8`!)!
3. **`IsDefEqTopB`**:
   - `Sort 8`-safe closure of 13-rule `IsDefEqB` (agrees with `env.IsDefEq` at EVERY `.sort l`,
     and with `IsDefEqB` on every non-`Sort`-spine type!),
   - Proves admissibility of ALL 16 constructors of `IsDefEqCastB` (`oc = False`) — including
     `ctx_conv`, **`defeq_cast`**, and **`lam_congr_dom`** — on `CtxWfB Γ`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCrNormCastBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. `DefEqsSynInvB` & Level-Substitution Helpers -/

section DefEqInvSec

variable (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)

/-- Minimal syntactic head-type inversion condition on `env.defeqs` + constant type level-equiv
congruence for 13-rule type uniqueness (trivially satisfied by `VEnv.empty`, `envMyIdOnly`,
`envBoolId`, and `envNat`!). -/
structure DefEqsSynInvB : Prop where
  pi_inv : DefEqsPiInvB InBound bud env
  no_sort : ∀ df, env.defeqs df →
    (∀ l, df.lhs ≠ .sort l) ∧ (∀ l, df.rhs ≠ .sort l)
  no_forallE : ∀ df, env.defeqs df →
    (∀ A B, df.lhs ≠ .forallE A B) ∧ (∀ A B, df.rhs ≠ .forallE A B)
  no_app : ∀ df, env.defeqs df →
    (∀ f a, df.lhs ≠ .app f a) ∧ (∀ f a, df.rhs ≠ .app f a)
  const_ty : ∀ df us, env.defeqs df → us.length = df.uvars → bud.okDefEq df us →
    (∀ c ls, df.lhs = .const c ls →
      ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
        (∀ l ∈ ls, l.WF df.uvars) ∧ df.type = ci.type.instL ls) ∧
    (∀ c ls, df.rhs = .const c ls →
      ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
        (∀ l ∈ ls, l.WF df.uvars) ∧ df.type = ci.type.instL ls)
  lam_ty : ∀ df us, env.defeqs df → us.length = df.uvars → bud.okDefEq df us →
    let v0 := fun i => us.getD i 0
    (∀ A b, df.lhs = .lam A b →
      ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
        df.type = .forallE A B ∧
        HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
        HasTypeB InBound bud env df.uvars v0 [A] b B) ∧
    (∀ A b, df.rhs = .lam A b →
      ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
        df.type = .forallE A B ∧
        HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
        HasTypeB InBound bud env df.uvars v0 [A] b B)
  const_ty_equiv : ∀ {c ci ls1 ls2 U v},
    env.constants c = some ci →
    ls1.length = ci.uvars → ls2.length = ci.uvars →
    (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
    VLevel.ListEquiv ls1 ls2 →
    bud.okConst c (ls1.map (VLevel.eval v)) →
    ∃ u, InBound (u.eval v) ∧
      IsDefEqB InBound bud env U v [] (ci.type.instL ls1) (ci.type.instL ls2) (.sort u)

theorem DefEqsSynInvB.to_lamInvB {InBound bud env} (h : DefEqsSynInvB InBound bud env) :
    DefEqsLamInvB InBound bud env := fun df us hdf hlen hok =>
  let hL := h.lam_ty df us hdf hlen hok
  ⟨fun A b heq => by
     obtain ⟨u, B, _, hBu, _, hA, hb⟩ := hL.1 A b heq
     exact ⟨u, B, hBu, hA, hb⟩,
   fun A b heq => by
     obtain ⟨u, B, _, hBu, _, hA, hb⟩ := hL.2 A b heq
     exact ⟨u, B, hBu, hA, hb⟩⟩

end DefEqInvSec

private theorem vLevel_eval_inst_c (v : Nat → Nat) (ls : List VLevel) :
    ∀ l : VLevel, (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_c v ls l]
  | .max a b | .imax a b => by
    simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_c v ls a, vLevel_eval_inst_c v ls b]
  | .param i => by
    simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl

private theorem vLevel_wf_inst_c {U' : Nat} {ls : List VLevel}
    (hwfL : ∀ l ∈ ls, l.WF U') : ∀ l : VLevel, (l.inst ls).WF U'
  | .zero => trivial
  | .succ l => vLevel_wf_inst_c hwfL l
  | .max a b | .imax a b => ⟨vLevel_wf_inst_c hwfL a, vLevel_wf_inst_c hwfL b⟩
  | .param i => by
    simp only [VLevel.inst, List.getD]
    cases hq : ls[i]? with
    | none => trivial
    | some l => exact hwfL l (List.mem_of_getElem? hq)

private theorem vLevel_inst_inst_c (ls1 ls2 : List VLevel) :
    ∀ l : VLevel, (l.inst ls1).inst ls2 = l.inst (ls1.map (·.inst ls2))
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, vLevel_inst_inst_c ls1 ls2 l]
  | .max a b | .imax a b => by
    simp [VLevel.inst, vLevel_inst_inst_c ls1 ls2 a, vLevel_inst_inst_c ls1 ls2 b]
  | .param i => by
    simp only [VLevel.inst, List.getD, List.getElem?_map]; cases ls1[i]? <;> rfl

private theorem vExpr_instL_instL_c (ls1 ls2 : List VLevel) :
    ∀ e : VExpr, (e.instL ls1).instL ls2 = e.instL (ls1.map (·.inst ls2))
  | .bvar _ => rfl
  | .sort l => by simp [VExpr.instL, vLevel_inst_inst_c]
  | .const c ls => by
    simp only [VExpr.instL, List.map_map]; congr 1
    apply List.map_congr_left; intro l _; exact vLevel_inst_inst_c ls1 ls2 l
  | .app f a => by simp [VExpr.instL, vExpr_instL_instL_c ls1 ls2 f, vExpr_instL_instL_c ls1 ls2 a]
  | .lam A b => by simp [VExpr.instL, vExpr_instL_instL_c ls1 ls2 A, vExpr_instL_instL_c ls1 ls2 b]
  | .forallE A B => by
    simp [VExpr.instL, vExpr_instL_instL_c ls1 ls2 A, vExpr_instL_instL_c ls1 ls2 B]

private theorem vLookup_det_c {Γ : List VExpr} {i : Nat} {A1 A2 : VExpr}
    (h1 : VLookup Γ i A1) (h2 : VLookup Γ i A2) : A1 = A2 := by
  induction h1 generalizing A2 with
  | zero => cases h2; rfl
  | succ _ ih => cases h2 with | succ h2' => exact congrArg (·.liftN 1 0) (ih h2')

/-! ## 2. `SpineTyEq`, `isDefEqB_sem_type_inv`, & Full 13-Rule Type Uniqueness -/

section SpineTyEqSec

variable (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-- `Sort 8`-safe type equivalence along arbitrary Π-spines (`A1 → ... → Sort 8`):
extends `TyEqGen` with level-equivalent `Sort`s and Π-spine congruence without needing
`InBound 9`! -/
inductive SpineTyEq : List VExpr → VExpr → VExpr → Prop where
  | ofTy {Γ : List VExpr} {T1 T2 : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      TyEqGen InBound bud env U v u Γ T1 T2 →
      SpineTyEq Γ T1 T2
  | sort {Γ : List VExpr} {l1 l2 : VLevel} :
      l1.WF U → l2.WF U → l1.Equiv l2 → InBound (l1.eval v) →
      SpineTyEq Γ (.sort l1) (.sort l2)
  | forallE {Γ : List VExpr} {A1 A2 B1 B2 : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      TyEqGen InBound bud env U v u Γ A1 A2 →
      SpineTyEq (A1 :: Γ) B1 B2 →
      SpineTyEq Γ (.forallE A1 B1) (.forallE A2 B2)

theorem SpineTyEq.symm (hcl : env.Closed) {Γ T1 T2}
    (h : SpineTyEq InBound bud env U v Γ T1 T2) :
    SpineTyEq InBound bud env U v Γ T2 T1 := by
  induction h with
  | ofTy hBu ht => exact .ofTy hBu (.symm ht)
  | sort hw1 hw2 heq hB1 =>
    exact .sort hw2 hw1 (VLevel.equiv_symm heq) (heq v ▸ hB1)
  | @forallE Γ0 A1 A2 B1 B2 u hBu hA _ ihB =>
    have hcc : ∀ {Δ1 Δ2 X Y}, CtxConvB InBound bud env U v Δ1 Δ2 →
        SpineTyEq InBound bud env U v Δ1 X Y → SpineTyEq InBound bud env U v Δ2 X Y := by
      intro Δ1 Δ2 X Y hcc hS; induction hS generalizing Δ2 with
      | ofTy hBu' ht => exact .ofTy hBu' (ht.ctxConvB hcl hcc)
      | sort hw1 hw2 heq hB1 => exact .sort hw1 hw2 heq hB1
      | @forallE _ X1 X2 Y1 Y2 u' hBu' hX _ ihY =>
        exact .forallE hBu' (hX.ctxConvB hcl hcc)
          (ihY (by simpa using hcc.append_left [X1]))
    exact .forallE hBu (.symm hA) (hcc (CtxConvB.step (pre := []) hBu hA) ihB)

theorem SpineTyEq.ctxConvB (hcl : env.Closed) {Γ1 Γ2 T1 T2}
    (hcc : CtxConvB InBound bud env U v Γ1 Γ2)
    (h : SpineTyEq InBound bud env U v Γ1 T1 T2) :
    SpineTyEq InBound bud env U v Γ2 T1 T2 := by
  induction h generalizing Γ2 with
  | ofTy hBu ht => exact .ofTy hBu (ht.ctxConvB hcl hcc)
  | sort hw1 hw2 heq hB1 => exact .sort hw1 hw2 heq hB1
  | @forallE _ A1 A2 B1 B2 u hBu hA _ ihB =>
    exact .forallE hBu (hA.ctxConvB hcl hcc)
      (ihB (by simpa using hcc.append_left [A1]))

theorem SpineTyEq.liftN (hcl : env.Closed) {k n : Nat} {Γ Γ' T1 T2}
    (hl : CtxLift k n Γ Γ') (h : SpineTyEq InBound bud env U v Γ T1 T2) :
    SpineTyEq InBound bud env U v Γ' (T1.liftN n k) (T2.liftN n k) := by
  induction h generalizing k Γ' with
  | ofTy hBu ht => exact .ofTy hBu (ht.liftN hcl hl)
  | sort hw1 hw2 heq hB1 => exact .sort hw1 hw2 heq hB1
  | forallE hBu hA _ ihB =>
    exact .forallE hBu (hA.liftN hcl hl) (ihB (.succ hl))

theorem SpineTyEq.subst (hcl : env.Closed) {k : Nat} {e0 A0 : VExpr} {Γ Γ' T1 T2}
    (hs : CtxSubstB InBound bud env U v e0 A0 k Γ Γ')
    (h : SpineTyEq InBound bud env U v Γ T1 T2) :
    SpineTyEq InBound bud env U v Γ' (T1.inst e0 k) (T2.inst e0 k) := by
  induction h generalizing k Γ' with
  | ofTy hBu ht => exact .ofTy hBu (ht.subst hcl hs)
  | sort hw1 hw2 heq hB1 => exact .sort hw1 hw2 heq hB1
  | forallE hBu hA _ ihB =>
    exact .forallE hBu (hA.subst hcl hs) (ihB (.succ hs))

theorem SpineTyEq.subst0 (hcl : env.Closed) {Γ a A T1 T2}
    (ha : HasTypeB InBound bud env U v Γ a A)
    (h : SpineTyEq InBound bud env U v (A :: Γ) T1 T2) :
    SpineTyEq InBound bud env U v Γ (T1.inst a 0) (T2.inst a 0) :=
  h.subst InBound bud env U v hcl (.zero ha)

end SpineTyEqSec

section SemTypeUniqSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

theorem SpineTyEq.gEval_eq {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} {T1 T2 : VExpr}
    (h : SpineTyEq InBound bud env U v Γ T1 T2) :
    ∀ {ρ : List H.Val}, GEnvRel H bud env U v M Γ ρ →
      gEval H bud env U v M ρ T1 = gEval H bud env U v M ρ T2 := by
  induction h with
  | ofTy _ ht => intro ρ hG; exact tyEqGen_gEval_eq H bud env U v hcl hvPos hM hG ht
  | sort hw1 hw2 heq hB1 => intro ρ _; exact gSort_congr_lvl H bud env U v hw1 hw2 heq hB1
  | @forallE Γ0 A1 A2 B1 B2 u hBu hA _ ihB =>
    intro ρ hG
    have heqA := tyEqGen_gEval_eq H bud env U v hcl hvPos hM hG hA
    obtain ⟨u', hwu', hequ', hA1⟩ := hA.hasType_l
    have hBu' : InBound (u'.eval v) := hequ' v ▸ hBu
    obtain ⟨_, _, hmemA, hTyA⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hA1 hG
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu' hBu'] at hmemA
    simp only [gEval, ← heqA]
    exact gPi_congr H bud env U v fun x hx =>
      ihB (.cons hG (isDefEqB_closedN hcl hA1).1 (isDefEqB_levelWF hcl hA1).1
        hwu' hBu' hmemA (hTyA u' hwu' hBu' hmemA).1 hx)

/-- Single-endpoint 6-constructor semantic type invariant for `isDefEqB_sem_type_inv`. -/
@[expose] def SemTyInvAt (M : VName → List VLevel → H.Val) (Γ : List VExpr) (ρ : List H.Val)
    (e T : VExpr) : Prop :=
  (∀ i, e = .bvar i → ∃ A, VLookup Γ i A ∧ gEval H bud env U v M ρ T = gEval H bud env U v M ρ A) ∧
  (∀ l, e = .sort l → gEval H bud env U v M ρ T = gSort H bud env U v (.succ l)) ∧
  (∀ c ls, e = .const c ls →
    ∃ ci, env.constants c = some ci ∧
      gEval H bud env U v M ρ T = gEval H bud env U v M [] (ci.type.instL ls)) ∧
  (∀ f a, e = .app f a →
    ∃ A B, HasTypeB InBound bud env U v Γ f (.forallE A B) ∧
      HasTypeB InBound bud env U v Γ a A ∧
      gEval H bud env U v M ρ T =
        gEval H bud env U v M (gEval H bud env U v M ρ a :: ρ) B) ∧
  (∀ A b, e = .lam A b →
    ∃ u B, u.WF U ∧ InBound (u.eval v) ∧
      HasTypeB InBound bud env U v Γ A (.sort u) ∧
      HasTypeB InBound bud env U v (A :: Γ) b B ∧
      gEval H bud env U v M ρ T =
        gPi H bud env U v (gEval H bud env U v M ρ A)
          (fun x => gEval H bud env U v M (x :: ρ) B)) ∧
  (∀ A B, e = .forallE A B →
    ∃ u w, u.WF U ∧ w.WF U ∧ InBound (u.eval v) ∧ InBound (w.eval v) ∧
      HasTypeB InBound bud env U v Γ A (.sort u) ∧
      HasTypeB InBound bud env U v (A :: Γ) B (.sort w) ∧
      gEval H bud env U v M ρ T = gSort H bud env U v (.imax u w))

private theorem semTyInvAt_congr_T {M : VName → List VLevel → H.Val} {Γ ρ e T1 T2}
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

/-- 6-constructor semantic type inversion on 13-rule `IsDefEqB` (`0` Church-Rosser!). -/
theorem isDefEqB_sem_type_inv {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    ∀ {ρ : List H.Val}, GEnvRel H bud env U v M Γ ρ →
      SemTyInvAt H bud env U v M Γ ρ e1 T ∧ SemTyInvAt H bud env U v M Γ ρ e2 T := by
  induction h with
  | @bvar Γ0 i A hl =>
    intro ρ _
    have h1 : SemTyInvAt H bud env U v M Γ0 ρ (.bvar i) A :=
      ⟨fun j hj => by injection hj with hji; subst hji; exact ⟨A, hl, rfl⟩,
       (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
       (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
    exact ⟨h1, h1⟩
  | symm _ ih => intro ρ hG; exact (ih hG).symm
  | trans _ _ ih1 ih2 => intro ρ hG; exact ⟨(ih1 hG).1, (ih2 hG).2⟩
  | @sortDF Γ0 l1 l2 hw1 hw2 heq hBs =>
    intro ρ _
    have hsucc : (VLevel.succ l1).Equiv (.succ l2) := fun ρ0 => by simp [VLevel.eval, heq ρ0]
    have hEqS := gSort_congr_lvl H bud env U v (l1 := .succ l1) (l2 := .succ l2) hw1 hw2 hsucc hBs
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
    have hcl1 : (ci.type.instL ls1).ClosedN 0 := VExpr.closedN_instL (hcl.1 c ci hc).2
    have hEv1 := gEval_closed0 H bud env U v M hcl1 ρ
    obtain ⟨u, _, hTyEq⟩ := hSyn.const_ty_equiv hc hl1 hl2 hwf1 hwf2 hleq hok
    have hEq12 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hTyEq .nil).1
    exact ⟨⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc),
      fun c' ls' hEq => by injection hEq with hc' hls'; subst hc'; subst hls'; exact ⟨ci, hc, hEv1⟩,
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩,
      ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc),
      fun c' ls' hEq => by
        injection hEq with hc' hls'; subst hc'; subst hls'
        exact ⟨ci, hc, hEv1.trans hEq12⟩,
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩⟩
  | @appDF Γ0 f1 f2 a1 a2 A B hf ha _ _ =>
    intro ρ hG
    have heqa := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM ha hG).1
    exact ⟨⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      fun f a hEq => by
        injection hEq with hff haa; subst hff; subst haa
        exact ⟨A, B, IsDefEqB.refl_l hf, IsDefEqB.refl_l ha, gEval_inst0 H bud env U v M ρ a1 B⟩,
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩,
      ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      fun f a hEq => by
        injection hEq with hff haa; subst hff; subst haa
        exact ⟨A, B, IsDefEqB.refl_r hf, IsDefEqB.refl_r ha,
          by rw [gEval_inst0 H bud env U v M ρ a1 B, heqa]⟩,
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩⟩
  | @lamDF Γ0 A1 A2 b1 b2 B u hBu hA hb _ _ =>
    intro ρ hG
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hG.ctxLevelWF hA
    have heqA := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hA hG).1
    have hb2 : HasTypeB InBound bud env U v (A2 :: Γ0) b2 B :=
      isDefEqB_ctxConv_prefix_noWf hcl hBu hA (pre := []) (IsDefEqB.refl_r hb)
    exact ⟨⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      (fun _ _ hc => nomatch hc),
      fun A b hEq => by
        injection hEq with hAA hbb; subst hAA; subst hbb
        exact ⟨u, B, hwu, hBu, IsDefEqB.refl_l hA, IsDefEqB.refl_l hb, rfl⟩,
      (fun _ _ hc => nomatch hc)⟩,
      ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      (fun _ _ hc => nomatch hc),
      fun A b hEq => by
        injection hEq with hAA hbb; subst hAA; subst hbb
        exact ⟨u, B, hwu, hBu, IsDefEqB.refl_r hA, hb2, by simp only [gEval, heqA]⟩,
      (fun _ _ hc => nomatch hc)⟩⟩
  | @forallEDF Γ0 A1 A2 B1 B2 u w hBu hBw hA hB _ _ =>
    intro ρ hG
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hG.ctxLevelWF hA
    have hww := isDefEqB_levelWF_type InBound bud env U v hcl
      (.cons hG.ctxLevelWF (isDefEqB_levelWF hcl hA).1) hB
    have hB2 : HasTypeB InBound bud env U v (A2 :: Γ0) B2 (.sort w) :=
      isDefEqB_ctxConv_prefix_noWf hcl hBu hA (pre := []) (IsDefEqB.refl_r hB)
    exact ⟨⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      fun A B hEq => by
        injection hEq with hAA hBB; subst hAA; subst hBB
        exact ⟨u, w, hwu, hww, hBu, hBw, IsDefEqB.refl_l hA, IsDefEqB.refl_l hB, rfl⟩⟩,
      ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      fun A B hEq => by
        injection hEq with hAA hBB; subst hAA; subst hBB
        exact ⟨u, w, hwu, hww, hBu, hBw, IsDefEqB.refl_r hA, hB2, rfl⟩⟩⟩
  | @defeq Γ0 e1 e2 A B u hBu hAB he _ ihe =>
    intro ρ hG
    have heqAB := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hAB hG).1
    obtain ⟨h1, h2⟩ := ihe hG
    exact ⟨semTyInvAt_congr_T H bud env U v heqAB h1, semTyInvAt_congr_T H bud env U v heqAB h2⟩
  | @beta Γ0 A b a B u hBu hA hb ha _ ihb iha =>
    intro ρ hG
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hG.ctxLevelWF hA
    obtain ⟨_, _, hmemA, hTyA⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hA hG
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu hBu] at hmemA
    have hGA := isGType_of_mem_gSortCar H bud env U v hBu hmemA
    obtain ⟨_, _, hmema, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM ha hG
    rw [gSpineCar_of_isGType H bud env U v M hGA] at hmema
    have hGext : GEnvRel H bud env U v M (A :: Γ0) (gEval H bud env U v M ρ a :: ρ) :=
      .cons hG (isDefEqB_closedN hcl hA).1 (isDefEqB_levelWF hcl hA).1 hwu hBu hmemA
        (hTyA u hwu hBu hmemA).1 hmema
    have hInvb := (ihb hGext).1
    have hInva := (iha hG).1
    have hL : SemTyInvAt H bud env U v M Γ0 ρ (.app (.lam A b) a) (B.inst a 0) :=
      ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
       fun f x hEq => by
         injection hEq with hff hxx; subst hff; subst hxx
         exact ⟨A, B, .lamDF hBu hA hb, ha, gEval_inst0 H bud env U v M ρ a B⟩,
       (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
    have hR : SemTyInvAt H bud env U v M Γ0 ρ (b.inst a 0) (B.inst a 0) := by
      cases b with
      | bvar j =>
        cases j with
        | zero =>
          simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero]
          obtain ⟨A0, hl0, hBeq⟩ := hInvb.1 0 rfl
          cases hl0
          rw [gEval_liftN_cons H bud env U v M] at hBeq
          have hT : gEval H bud env U v M ρ A = gEval H bud env U v M ρ (B.inst a 0) := by
            rw [gEval_inst0 H bud env U v M]; exact hBeq.symm
          exact semTyInvAt_congr_T H bud env U v hT hInva
        | succ k =>
          simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
          obtain ⟨A0, hl0, hBeq⟩ := hInvb.1 (k + 1) rfl
          cases hl0 with | @succ _ _ Ak _ hlk =>
          rw [gEval_liftN_cons H bud env U v M] at hBeq
          exact ⟨fun i hi => by
            injection hi with hik; subst hik
            exact ⟨Ak, hlk, by rw [gEval_inst0 H bud env U v M]; exact hBeq⟩,
            (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
            (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
      | sort l =>
        simp only [VExpr.inst]
        have hBeq := hInvb.2.1 l rfl
        exact ⟨(fun _ hc => nomatch hc), fun l' hl' => by
          injection hl' with hll; subst hll; rw [gEval_inst0 H bud env U v M]; exact hBeq,
          (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
          (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
      | const c ls =>
        simp only [VExpr.inst]
        obtain ⟨ci, hci, hBeq⟩ := hInvb.2.2.1 c ls rfl
        exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), fun c' ls' hEq => by
          injection hEq with hc' hls'; subst hc'; subst hls'
          exact ⟨ci, hci, by rw [gEval_inst0 H bud env U v M]; exact hBeq⟩,
          (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
      | app f' x' =>
        simp only [VExpr.inst]
        obtain ⟨A', B', hf', hx', hBeq⟩ := hInvb.2.2.2.1 f' x' rfl
        have hfS : HasTypeB InBound bud env U v Γ0 (f'.inst a 0)
            (.forallE (A'.inst a 0) (B'.inst a 1)) := by
          simpa [HasTypeB, VExpr.inst] using IsDefEqB.subst0 hcl ha hf'
        have hxS : HasTypeB InBound bud env U v Γ0 (x'.inst a 0) (A'.inst a 0) :=
          IsDefEqB.subst0 hcl ha hx'
        exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
          fun f x hEq => by
            injection hEq with hff hxx; subst hff; subst hxx
            refine ⟨A'.inst a 0, B'.inst a 1, hfS, hxS, ?_⟩
            rw [gEval_inst0 H bud env U v M, hBeq, gEval_inst0 H bud env U v M]
            have h1 := gEval_inst H bud env U v M a B'
              [gEval H bud env U v M (gEval H bud env U v M ρ a :: ρ) x'] ρ
            simpa [List.singleton_append, List.length_singleton] using h1.symm,
          (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
      | lam A' b' =>
        simp only [VExpr.inst]
        obtain ⟨u', B', hwu', hBu', hA', hb', hBeq⟩ := hInvb.2.2.2.2.1 A' b' rfl
        have hAS : HasTypeB InBound bud env U v Γ0 (A'.inst a 0) (.sort u') := by
          simpa [HasTypeB, VExpr.inst] using IsDefEqB.subst0 hcl ha hA'
        have hbS : HasTypeB InBound bud env U v (A'.inst a 0 :: Γ0) (b'.inst a 1) (B'.inst a 1) :=
          IsDefEqB.subst hcl (.succ (.zero ha)) hb'
        exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
          (fun _ _ hc => nomatch hc), fun A0 b0 hEq => by
            injection hEq with hAA hbb; subst hAA; subst hbb
            refine ⟨u', B'.inst a 1, hwu', hBu', hAS, hbS, ?_⟩
            rw [gEval_inst0 H bud env U v M, hBeq, gEval_inst0 H bud env U v M]
            congr 1; funext x
            have h1 := gEval_inst H bud env U v M a B' [x] ρ
            simpa [List.singleton_append, List.length_singleton] using h1.symm,
          (fun _ _ hc => nomatch hc)⟩
      | forallE A' B' =>
        simp only [VExpr.inst]
        obtain ⟨u', w', hwu', hww', hBu', hBw', hA', hB', hBeq⟩ := hInvb.2.2.2.2.2 A' B' rfl
        have hAS : HasTypeB InBound bud env U v Γ0 (A'.inst a 0) (.sort u') := by
          simpa [HasTypeB, VExpr.inst] using IsDefEqB.subst0 hcl ha hA'
        have hBS : HasTypeB InBound bud env U v (A'.inst a 0 :: Γ0) (B'.inst a 1) (.sort w') := by
          simpa [HasTypeB, VExpr.inst] using IsDefEqB.subst hcl (.succ (.zero ha)) hB'
        exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
          (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), fun A0 B0 hEq => by
            injection hEq with hAA hBB; subst hAA; subst hBB
            exact ⟨u', w', hwu', hww', hBu', hBw', hAS, hBS,
              by rw [gEval_inst0 H bud env U v M]; exact hBeq⟩⟩
    exact ⟨hL, hR⟩
  | @eta Γ0 f A B u hBu hf hA ihf _ =>
    intro ρ hG
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hG.ctxLevelWF hA
    have hfw := IsDefEqB.weaken (B := A) hcl hf
    have happ : HasTypeB InBound bud env U v (A :: Γ0) (.app (f.liftN 1 0) (.bvar 0)) B := by
      have h1 := IsDefEqB.appDF hfw (.bvar .zero)
      rwa [vExpr_liftN_1_1_inst_bvar0] at h1
    exact ⟨⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
      (fun _ _ hc => nomatch hc), fun A' b' hEq => by
        injection hEq with hAA hbb; subst hAA; subst hbb
        exact ⟨u, B, hwu, hBu, hA, happ, rfl⟩,
      (fun _ _ hc => nomatch hc)⟩, (ihf hG).1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => intro ρ hG; exact ⟨(ih1 hG).1, (ih2 hG).1⟩
  | @extra Γ0 df ls hdf hl hwf hok =>
    intro ρ _
    have hclD := hcl.2 df hdf
    have hclT : (df.type.instL ls).ClosedN 0 := VExpr.closedN_instL hclD.2.2.2
    have hEvT := gEval_closed0 H bud env U v M hclT ρ
    have hnoS := hSyn.no_sort df hdf
    have hnoF := hSyn.no_forallE df hdf
    have hnoA := hSyn.no_app df hdf
    have hCty := hSyn.const_ty df (ls.map (VLevel.eval v)) hdf (by simp [hl]) hok
    have hLty := hSyn.lam_ty df (ls.map (VLevel.eval v)) hdf (by simp [hl]) hok
    have hSide : ∀ (e0 : VExpr), e0.ClosedN 0 →
        (∀ l, e0 ≠ .sort l) → (∀ A B, e0 ≠ .forallE A B) → (∀ f a, e0 ≠ .app f a) →
        (∀ c ls0, e0 = .const c ls0 →
          ∃ ci, env.constants c = some ci ∧ ls0.length = ci.uvars ∧
            (∀ l ∈ ls0, l.WF df.uvars) ∧ df.type = ci.type.instL ls0) →
        (∀ A b, e0 = .lam A b →
          ∃ u B, u.WF df.uvars ∧
            InBound (u.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)) ∧
            df.type = .forallE A B ∧
            HasTypeB InBound bud env df.uvars (fun i => (ls.map (VLevel.eval v)).getD i 0)
              [] A (.sort u) ∧
            HasTypeB InBound bud env df.uvars (fun i => (ls.map (VLevel.eval v)).getD i 0)
              [A] b B) →
        SemTyInvAt H bud env U v M Γ0 ρ (e0.instL ls) (df.type.instL ls) := by
      intro e0 hcl0 hns hnf hna hct hlt
      refine ⟨fun i hi => ?_, fun l hl0 => ?_, fun c ls' hc => ?_, fun f a hfa => ?_,
        fun A b hAb => ?_, fun A B hAB => ?_⟩
      · cases e0 with
        | bvar j => exact False.elim (Nat.not_lt_zero j hcl0)
        | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => cases hi
      · cases e0 with
        | sort l0 => exact False.elim (hns l0 rfl)
        | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => cases hl0
      · cases e0 with
        | const c0 ls0 =>
          simp only [VExpr.instL] at hc; injection hc with hc0 hls0; subst hc0; subst hls0
          obtain ⟨ci, hci, _, _, hty⟩ := hct c0 ls0 rfl
          exact ⟨ci, hci, by rw [hEvT, hty, vExpr_instL_instL_c]⟩
        | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ => cases hc
      · cases e0 with
        | app f0 a0 => exact False.elim (hna f0 a0 rfl)
        | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ => cases hfa
      · cases e0 with
        | lam A0 b0 =>
          simp only [VExpr.instL] at hAb; injection hAb with hA0 hb0; subst hA0; subst hb0
          obtain ⟨u0, B0, _, hBu0, hty, hA0T, hb0T⟩ := hlt A0 b0 rfl
          have hA1 := IsDefEqB.liftN hcl (CtxLift.zero (Δ := Γ0) rfl) (isDefEqB_instL hwf hA0T)
          have hb1 := IsDefEqB.liftN hcl (.succ (CtxLift.zero (Δ := Γ0) rfl))
            (isDefEqB_instL hwf hb0T)
          have hclA0 : (A0.instL ls).ClosedN 0 := VExpr.closedN_instL hcl0.1
          have hclb0 : (b0.instL ls).ClosedN 1 := VExpr.closedN_instL hcl0.2
          have hclB0 : (B0.instL ls).ClosedN 1 := VExpr.closedN_instL (hty ▸ hclD.2.2.2).2
          simp only [List.map_nil, List.append_nil, VExpr.instL, VExpr.liftN,
            VExpr.liftN_closed hclA0, VExpr.liftN_closed hclb0, VExpr.liftN_closed hclB0] at hA1 hb1
          exact ⟨u0.inst ls, B0.instL ls, vLevel_wf_inst_c hwf u0,
            by rwa [vLevel_eval_inst_c], hA1, hb1, by rw [hty]; rfl⟩
        | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ => cases hAb
      · cases e0 with
        | forallE A0 B0 => exact False.elim (hnf A0 B0 rfl)
        | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => cases hAB
    exact ⟨hSide df.lhs hclD.1.2 hnoS.1 hnoF.1 hnoA.1 hCty.1 hLty.1,
           hSide df.rhs hclD.2.1.2 hnoS.2 hnoF.2 hnoA.2 hCty.2 hLty.2⟩

/-- When `gEval ρ0 T1 = gEval ρ0 T2` AND `IsGType (gEval ρ0 T1)` at the identity substitution `ρ0`,
`SpineTyEq Γ T1 T2` follows directly from `gSpineSyn`! -/
theorem spineTyEq_of_gEval_eq_id {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (_hvPos : ∀ i < U, 1 ≤ v i)
    {Γ : List VExpr} {ρ0 : List H.Val} {T1 T2 : VExpr}
    (hcl1 : T1.ClosedN Γ.length) (hcl2 : T2.ClosedN Γ.length)
    (hGT1 : GTypeSem H bud env U v M ρ0 T1) (hGT2 : GTypeSem H bud env U v M ρ0 T2)
    (hSyn1 : gSpineSyn H bud env U v M ρ0 T1 Γ (idSub Γ.length))
    (hSyn2 : gSpineSyn H bud env U v M ρ0 T2 Γ (idSub Γ.length))
    (hIs1 : IsGType H bud env U v (gEval H bud env U v M ρ0 T1))
    (hEq : gEval H bud env U v M ρ0 T1 = gEval H bud env U v M ρ0 T2) :
    SpineTyEq InBound bud env U v Γ T1 T2 := by
  have hId1 : vExprInstSub (idSub Γ.length) 0 T1 = T1 :=
    instSub_idSub (k := 0) (by simpa using hcl1)
  have hId2 : vExprInstSub (idSub Γ.length) 0 T2 = T2 :=
    instSub_idSub (k := 0) (by simpa using hcl2)
  have hs1 := gSpineSyn_of_isGType H bud env U v M hIs1 hSyn1
  have hs2 := gSpineSyn_of_isGType H bud env U v M (hEq ▸ hIs1) hSyn2
  rw [hId1] at hs1; rw [hId2, ← hEq] at hs2
  rcases hIs1 with ⟨l, hBl, hGt⟩ | ⟨l, hwl, hBl, hSortEq⟩
  · obtain ⟨_, _, _, syn, _, _, _, _, hTeq, _, _, hTy, _⟩ := hGt
    rw [hTeq, gSyn_gType] at hs1 hs2
    exact .ofTy hBl (hTy.2.2.2.1 Γ T1 T2 hs1 hs2)
  · by_cases hBs : InBound (l.eval v + 1)
    · rw [hSortEq] at hs1 hs2; unfold gSort at hs1 hs2; dsimp only at hs1 hs2
      rw [gSyn_gType, decKSet_encKSet] at hs1 hs2
      have hTyS := isTySyn_gSortSyn InBound bud env U v hcl hwl hBs
      exact .ofTy (u := .succ l) hBs (hTyS.2.2.2.1 Γ T1 T2 hs1 hs2)
    · -- Top-ceiling `Sort 8`: BOTH `T1` and `T2` must be syntactic `.sort`s!
      have hMustSort : ∀ T, GTypeSem H bud env U v M ρ0 T →
          gEval H bud env U v M ρ0 T = gSort H bud env U v l →
          ∃ l', l'.WF U ∧ l.Equiv l' ∧ T = .sort l' := fun T hGT hTeq => by
        cases T with
        | sort l' =>
          exact ⟨l', hGT.1, VLevel.equiv_symm (gSort_inj_lvl H bud env U v hTeq), rfl⟩
        | forallE _ _ => exact False.elim (gPi_ne_gSort H bud env U v _ _ l hTeq)
        | bvar _ | const _ _ | app _ _ | lam _ _ =>
          obtain ⟨u, hwu, hBu, hmem⟩ := hGT
          rw [hTeq] at hmem
          obtain ⟨_, _, _, _, _, _, _, _, hEqG, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hmem
          have hLvl : decLvlSet H (gLvl H (gSort H bud env U v l)) u := by
            rw [hEqG, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
          unfold gSort at hLvl; dsimp only at hLvl
          rw [gLvl_gType, decLvlSet_encLvlSet] at hLvl
          have hev : l.eval v + 1 = u.eval v := hLvl v
          exact False.elim (hBs (hev ▸ hBu))
      obtain ⟨l1, hw1, heq1, rfl⟩ := hMustSort T1 hGT1 hSortEq
      obtain ⟨l2, hw2, heq2, rfl⟩ := hMustSort T2 hGT2 (hEq.symm.trans hSortEq)
      exact .sort hw1 hw2 (VLevel.equiv_trans (VLevel.equiv_symm heq1) heq2)
        (by rw [← heq1 v]; exact hBl)

/-- Structural semantic type equivalence along arbitrary Π-spines (`A1 → ... → Sort 8`):
agrees with `gEval` equality on every `IsGType`, and recurses along `¬ IsGType` top-Pi spines! -/
@[expose] def GTypeEq (M : VName → List VLevel → H.Val) (ρ : List H.Val) :
    VExpr → VExpr → Prop
  | T1@(.forallE A1 B1), T2@(.forallE A2 B2) =>
    gEval H bud env U v M ρ T1 = gEval H bud env U v M ρ T2 ∧
    (¬ IsGType H bud env U v (gEval H bud env U v M ρ T1) →
      gEval H bud env U v M ρ A1 = gEval H bud env U v M ρ A2 ∧
      ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A1)) →
        GTypeEq M (x :: ρ) B1 B2)
  | T1, T2 => gEval H bud env U v M ρ T1 = gEval H bud env U v M ρ T2

theorem GTypeEq.gEval_eq {M ρ T1 T2} (h : GTypeEq H bud env U v M ρ T1 T2) :
    gEval H bud env U v M ρ T1 = gEval H bud env U v M ρ T2 := by
  cases T1 <;> cases T2 <;> first | exact h | exact h.1

theorem GTypeEq.of_isGType {M ρ T1 T2}
    (hIs : IsGType H bud env U v (gEval H bud env U v M ρ T1))
    (hEq : gEval H bud env U v M ρ T1 = gEval H bud env U v M ρ T2) :
    GTypeEq H bud env U v M ρ T1 T2 := by
  cases T1 <;> cases T2 <;> first | exact hEq | exact ⟨hEq, fun hn => False.elim (hn hIs)⟩

theorem GTypeEq.refl (M : VName → List VLevel → H.Val) :
    ∀ (T : VExpr) (ρ : List H.Val), GTypeEq H bud env U v M ρ T T
  | .forallE _ B, ρ => ⟨rfl, fun _ => ⟨rfl, fun x _ => GTypeEq.refl M B (x :: ρ)⟩⟩
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .app _ _, _ | .lam _ _, _ => rfl

theorem GTypeEq.symm (M : VName → List VLevel → H.Val) :
    ∀ {T1 T2 : VExpr} {ρ : List H.Val},
      GTypeEq H bud env U v M ρ T1 T2 → GTypeEq H bud env U v M ρ T2 T1 := by
  intro T1; induction T1 with
  | forallE A1 B1 _ ihB1 =>
    intro T2 ρ h; cases T2 with
    | forallE A2 B2 =>
      exact ⟨h.1.symm, fun hn2 => by
        obtain ⟨hA, hB⟩ := h.2 (h.1 ▸ hn2)
        exact ⟨hA.symm, fun x hx => ihB1 (hB x (hA ▸ hx))⟩⟩
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => exact Eq.symm h
  | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
    intro T2 ρ h; cases T2 <;> exact Eq.symm h

theorem GTypeEq.trans (M : VName → List VLevel → H.Val) :
    ∀ {T1 T2 T3 : VExpr} {ρ : List H.Val},
      GTypeSem H bud env U v M ρ T2 →
      GTypeEq H bud env U v M ρ T1 T2 → GTypeEq H bud env U v M ρ T2 T3 →
      GTypeEq H bud env U v M ρ T1 T3 := by
  intro T1; induction T1 with
  | forallE A1 B1 _ ihB1 =>
    intro T2 T3 ρ hGT2 h12 h23
    cases T3 with
    | forallE A3 B3 =>
      cases T2 with
      | forallE A2 B2 =>
        obtain ⟨_, _, _, _, hB2⟩ := hGT2
        exact ⟨Eq.trans h12.1 h23.1, fun hn1 => by
          obtain ⟨hA12, hB12⟩ := h12.2 hn1
          obtain ⟨hA23, hB23⟩ := h23.2 (h12.1 ▸ hn1)
          exact ⟨Eq.trans hA12 hA23, fun x hx =>
            ihB1 (hB2 x (hA12 ▸ hx)) (hB12 x hx) (hB23 x (hA12 ▸ hx))⟩⟩
      | sort _ =>
        exact ⟨Eq.trans h12 h23, fun hn1 =>
          False.elim (hn1 (h12.symm ▸ isGType_gSort H bud env U v hGT2.1 hGT2.2))⟩
      | bvar _ | const _ _ | app _ _ | lam _ _ =>
        obtain ⟨_, _, hBl, hm⟩ := hGT2
        exact ⟨Eq.trans h12 h23, fun hn1 =>
          False.elim (hn1 (h12.symm ▸ isGType_of_mem_gSortCar H bud env U v hBl hm))⟩
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
      exact Eq.trans (h12.gEval_eq H bud env U v) (h23.gEval_eq H bud env U v)
  | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
    intro T2 T3 ρ _ h12 h23
    exact Eq.trans (h12.gEval_eq H bud env U v) (h23.gEval_eq H bud env U v)

/-- **Master `SpineTyEq` Extraction from `GTypeEq` at Identity Substitution (`0` duplication!):**
whenever `T1, T2` satisfy `GTypeSem`, `gSpineSyn`, AND `GTypeEq ρ0 T1 T2` at the identity env `ρ0`,
`SpineTyEq Γ T1 T2` holds (even along arbitrary-arity `A1 → ... → Sort 8` spines)! -/
theorem spineTyEq_of_gTypeEq_id {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M) :
    ∀ {T1 T2 : VExpr} {Γ : List VExpr} {ρ0 : List H.Val},
      CtxWfB InBound bud env U v Γ →
      GSubRel H bud env U v M Γ Γ (idSub Γ.length) ρ0 →
      T1.ClosedN Γ.length → T2.ClosedN Γ.length →
      GTypeSem H bud env U v M ρ0 T1 → GTypeSem H bud env U v M ρ0 T2 →
      gSpineSyn H bud env U v M ρ0 T1 Γ (idSub Γ.length) →
      gSpineSyn H bud env U v M ρ0 T2 Γ (idSub Γ.length) →
      GTypeEq H bud env U v M ρ0 T1 T2 →
      SpineTyEq InBound bud env U v Γ T1 T2 := by
  intro T1
  induction T1 with
  | forallE A1 B1 _ ihB1 =>
    intro T2 Γ ρ0 hwf hS0 hcl1 hcl2 hGT1 hGT2 hSyn1 hSyn2 hEq
    by_cases hIs : IsGType H bud env U v (gEval H bud env U v M ρ0 (.forallE A1 B1))
    · exact spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos hcl1 hcl2 hGT1 hGT2 hSyn1 hSyn2 hIs
        (hEq.gEval_eq H bud env U v)
    · cases T2 with
      | sort l2 =>
        exact False.elim (hIs (hEq.symm ▸ isGType_gSort H bud env U v hGT2.1 hGT2.2))
      | bvar _ | const _ _ | app _ _ | lam _ _ =>
        obtain ⟨l2, _, hBl2, hmem2⟩ := hGT2
        exact False.elim (hIs (hEq.symm ▸ isGType_of_mem_gSortCar H bud env U v hBl2 hmem2))
      | forallE A2 B2 =>
        obtain ⟨hAeq, hBeq⟩ := hEq.2 hIs
        obtain ⟨u1, hwu1, hBu1, hAu1, hB1⟩ := hGT1
        obtain ⟨_, _, _, _, hB2⟩ := hGT2
        have hIdA1 : vExprInstSub (idSub Γ.length) 0 A1 = A1 :=
          instSub_idSub (k := 0) (by simpa using hcl1.1)
        have hIdA2 : vExprInstSub (idSub Γ.length) 0 A2 = A2 :=
          instSub_idSub (k := 0) (by simpa using hcl2.1)
        have hAs1 : decKSet H (gSyn H (gEval H bud env U v M ρ0 A1)) Γ A1 := by
          simpa only [hIdA1] using hSyn1.2.1
        have hAs2 : decKSet H (gSyn H (gEval H bud env U v M ρ0 A1)) Γ A2 := by
          rw [hAeq]; simpa only [hIdA2] using hSyn2.2.1
        have hGTa := mem_gSortCar_isGTypeAt H bud env U v hAu1
        have hGA := isGType_of_mem_gSortCar H bud env U v hBu1 hAu1
        obtain ⟨_, _, _, synA, _, _, _, _, hA1eq, _, _, hTyA, _, _, _, _, hreflA⟩ := hGTa
        rw [hA1eq, gSyn_gType] at hAs1 hAs2
        have hDom : TyEqGen InBound bud env U v u1 Γ A1 A2 := hTyA.2.2.2.1 Γ A1 A2 hAs1 hAs2
        obtain ⟨u', hwu', hequ', hATy⟩ := hDom.hasType_l
        have hBu' : InBound (u'.eval v) := hequ' v ▸ hBu1
        let Q0 := bvar0TmSyn InBound bud env U v Γ (decKSet H synA)
        have hQ0 := isTmSyn_bvar0 InBound bud env U v hcl hBu1 hTyA (Δ0 := Γ)
        have hEqQ0 : decKSet H (encKSet H Q0) = Q0 := by
          funext Δ0 e0; exact propext (decKSet_encKSet H Q0 Δ0 e0)
        let x0 := gEffRefl H bud env U v (gEval H bud env U v M ρ0 A1) (encKSet H Q0)
        have hx0 : H.mem x0 (gEffCar H bud env U v (gEval H bud env U v M ρ0 A1)) :=
          gEffRefl_mem H bud env U v hcl hvPos (encKSet_mem_powerset H Q0)
        have hRel0 :
            gEffRel H bud env U v (gEval H bud env U v M ρ0 A1) x0 (A1 :: Γ) (.bvar 0) := by
          change gEffRel H bud env U v (gEval H bud env U v M ρ0 A1)
            (gEffRefl H bud env U v (gEval H bud env U v M ρ0 A1) (encKSet H Q0)) _ _
          rw [gEffRel_of_isGType H bud env U v hGA, gEffRefl_of_isGType H bud env U v hGA,
            hA1eq, gRelMap_gType, gReflMap_gType]
          exact (hreflA (encKSet H Q0) (encKSet_mem_powerset H Q0)).2
            (hEqQ0.symm ▸ hQ0) _ _ ((decKSet_encKSet H Q0 _ _).mpr (bvar0TmSyn_self _ _ _ _ _ hAs1))
        have hIdSucc : .bvar 0 :: (idSub Γ.length).map (·.liftN 1 0) = idSub (A1 :: Γ).length := by
          apply List.ext_getElem (by simp [idSub_length])
          intro i hi1 hi2
          cases i with
          | zero =>
            have h1 := idSub_getElem? (n := Γ.length + 1) (i := 0) (Nat.zero_lt_succ _)
            simp only [List.length_cons] at hi2
            rw [List.getElem?_eq_getElem hi2] at h1; injection h1 with h1'; exact h1'.symm
          | succ j =>
            have hj : j < Γ.length := by simp [idSub_length] at hi2; omega
            have h1 := idSub_getElem? (n := Γ.length + 1) (i := j + 1) (Nat.succ_lt_succ hj)
            have h2 := idSub_getElem? (n := Γ.length) (i := j) hj
            simp only [List.length_cons] at hi2 ⊢
            rw [List.getElem?_eq_getElem hi2] at h1
            simp only [List.getElem_cons_succ, List.getElem_map]
            rw [List.getElem?_eq_getElem (by simpa [idSub_length] using hj)] at h2
            injection h1 with h1'; injection h2 with h2'
            rw [h1', h2']; simp [VExpr.liftN]
        have hBSyn1 := hSyn1.2.2 [A1] (A1 :: Γ) x0 (.bvar 0) (.refl _) hx0 hRel0
        have hBSyn2 := hSyn2.2.2 [A1] (A1 :: Γ) x0 (.bvar 0) (.refl _) (hAeq ▸ hx0) (hAeq ▸ hRel0)
        simp only [List.length_singleton, hIdSucc] at hBSyn1 hBSyn2
        have hS0w := hS0.weaken_ctxConv H bud env U v hcl hvPos (pre := [A1]) (.refl (A1 :: Γ))
        have hGTa1 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hATy hS0.to_envRel).2.2.2
          u1 hwu1 hBu1 hAu1 |>.1
        have hSynA1 : gSpineSyn H bud env U v M ρ0 A1 Γ (idSub Γ.length) := by
          have hRelA := gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hATy hS0
          cases A1 with
          | forallE _ _ => exact hRelA.2.2.2.1 u1 hwu1 hBu1 hAu1 _ _ rfl
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => exact hSyn1.2.1
        have hSynAw := gSpineSyn_weaken_ctxConv H bud env U v M hcl hvPos
          (hS0.length_eq.1 ▸ hcl1.1) hGTa1 (pre := [A1]) (.refl (A1 :: Γ)) hSynA1
        have hSext : GSubRel H bud env U v M (A1 :: Γ) (A1 :: Γ)
            (idSub (A1 :: Γ).length) (x0 :: ρ0) := by
          rw [← hIdSucc]
          exact .cons hS0w hcl1.1 (isDefEqB_levelWF hcl hATy).1 hwu1 hBu1 hAu1 hGTa1 hSynAw
            hx0 hRel0
        have hB12 := ihB1 (.cons hwf hBu' hATy) hSext (by simpa using hcl1.2)
          (by simpa using hcl2.2) (hB1 x0 hx0) (hB2 x0 (hAeq ▸ hx0)) hBSyn1 hBSyn2 (hBeq x0 hx0)
        exact .forallE hBu1 hDom hB12
  | sort l1 =>
    intro T2 Γ ρ0 _ _ hcl1 hcl2 hGT1 hGT2 hSyn1 hSyn2 hEq
    exact spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos hcl1 hcl2 hGT1 hGT2 hSyn1 hSyn2
      (isGType_gSort H bud env U v hGT1.1 hGT1.2) (hEq.gEval_eq H bud env U v)
  | bvar _ | const _ _ | app _ _ | lam _ _ =>
    intro T2 Γ ρ0 _ _ hcl1 hcl2 hGT1 hGT2 hSyn1 hSyn2 hEq
    obtain ⟨l1, _, hBl1, hmem1⟩ := hGT1
    exact spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos hcl1 hcl2
      ⟨l1, ‹_›, hBl1, hmem1⟩ hGT2 hSyn1 hSyn2
      (isGType_of_mem_gSortCar H bud env U v hBl1 hmem1) (hEq.gEval_eq H bud env U v)

theorem gTypeEq_inst_congr (M : VName → List VLevel → H.Val) {a1 a2 : VExpr}
    {pre suf : List H.Val} (heq : gEval H bud env U v M suf a1 = gEval H bud env U v M suf a2) :
    ∀ (B : VExpr),
      GTypeSem H bud env U v M (pre ++ gEval H bud env U v M suf a1 :: suf) B →
      GTypeEq H bud env U v M (pre ++ suf) (B.inst a1 pre.length) (B.inst a2 pre.length)
  | .forallE C D, ⟨_, _, _, _, hD⟩ => by
    have hC1 := gEval_inst H bud env U v M a1 C pre suf
    have hC2 := gEval_inst H bud env U v M a2 C pre suf
    have hP1 := gEval_inst H bud env U v M a1 (.forallE C D) pre suf
    have hP2 := gEval_inst H bud env U v M a2 (.forallE C D) pre suf
    simp only [VExpr.inst] at hP1 hP2 ⊢
    refine ⟨by rw [hP1, hP2, heq], fun _ => ⟨by rw [hC1, hC2, heq], fun x hx => ?_⟩⟩
    have hx' : H.mem x (gEffCar H bud env U v
        (gEval H bud env U v M (pre ++ gEval H bud env U v M suf a1 :: suf) C)) := by rwa [← hC1]
    have hrec := gTypeEq_inst_congr M (pre := x :: pre) (suf := suf) heq D
      (by simpa only [List.cons_append] using hD x hx')
    simpa only [List.cons_append, List.length_cons] using hrec
  | .bvar i, hT => by
    have h1 := gEval_inst H bud env U v M a1 (.bvar i) pre suf
    have h2 := gEval_inst H bud env U v M a2 (.bvar i) pre suf
    simp only [VExpr.inst] at h1 h2 ⊢
    by_cases hlt : i < pre.length
    · simp only [hlt, ↓reduceIte]; exact GTypeEq.refl H bud env U v M _ _
    · simp only [hlt, ↓reduceIte] at h1 h2 ⊢
      by_cases he : i = pre.length
      · subst he; simp only [↓reduceIte] at h1 h2 ⊢
        obtain ⟨l, _, hBl, hml⟩ := hT
        have hIs : IsGType H bud env U v
            (gEval H bud env U v M (pre ++ suf) (a1.liftN pre.length 0)) := by
          rw [h1]; exact isGType_of_mem_gSortCar H bud env U v hBl hml
        exact GTypeEq.of_isGType H bud env U v hIs (by rw [h1, h2, heq])
      · simp only [he, ↓reduceIte]; exact GTypeEq.refl H bud env U v M _ _
  | .sort l, _ => rfl
  | .const c ls, _ => rfl
  | .app f x, _ => by
    have h1 := gEval_inst H bud env U v M a1 (.app f x) pre suf
    have h2 := gEval_inst H bud env U v M a2 (.app f x) pre suf
    simp only [VExpr.inst, GTypeEq] at h1 h2 ⊢; rw [h1, h2, heq]
  | .lam A b, _ => by
    have h1 := gEval_inst H bud env U v M a1 (.lam A b) pre suf
    have h2 := gEval_inst H bud env U v M a2 (.lam A b) pre suf
    simp only [VExpr.inst, GTypeEq] at h1 h2 ⊢; rw [h1, h2, heq]

theorem SpineTyEq.to_gTypeEq {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} {T1 T2 : VExpr}
    (h : SpineTyEq InBound bud env U v Γ T1 T2) :
    ∀ {ρ : List H.Val}, GEnvRel H bud env U v M Γ ρ →
      GTypeEq H bud env U v M ρ T1 T2 := by
  induction h with
  | ofTy hBu ht =>
    intro ρ hG
    obtain ⟨u', hwu', hequ', hT1⟩ := ht.hasType_l
    have hBu' : InBound (u'.eval v) := hequ' v ▸ hBu
    have hmem := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hT1 hG).2.2.1
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu' hBu'] at hmem
    exact GTypeEq.of_isGType H bud env U v (isGType_of_mem_gSortCar H bud env U v hBu' hmem)
      (tyEqGen_gEval_eq H bud env U v hcl hvPos hM hG ht)
  | sort hw1 hw2 heq hB1 =>
    intro ρ _
    exact gSort_congr_lvl H bud env U v hw1 hw2 heq hB1
  | @forallE Γ0 A1 A2 B1 B2 u hBu hA _ ihB =>
    intro ρ hG
    have heqA := tyEqGen_gEval_eq H bud env U v hcl hvPos hM hG hA
    obtain ⟨u', hwu', hequ', hA1⟩ := hA.hasType_l
    have hBu' : InBound (u'.eval v) := hequ' v ▸ hBu
    obtain ⟨_, _, hmemA, hTyA⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hA1 hG
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu' hBu'] at hmemA
    have hGext : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A1)) →
        GEnvRel H bud env U v M (A1 :: Γ0) (x :: ρ) := fun x hx =>
      .cons hG (isDefEqB_closedN hcl hA1).1 (isDefEqB_levelWF hcl hA1).1 hwu' hBu' hmemA
        (hTyA u' hwu' hBu' hmemA).1 hx
    refine ⟨?_, fun _ => ⟨heqA, fun x hx => ihB (hGext x hx)⟩⟩
    simp only [gEval, ← heqA]
    exact gPi_congr H bud env U v fun x hx => (ihB (hGext x hx)).gEval_eq H bud env U v

/-- Strong 6-constructor `GTypeEq` inversion on 13-rule `IsDefEqB` (handles BOTH `IsGType` AND
`¬ IsGType` top-Pi spines `A1 → ... → Sort 8` cleanly!). -/
theorem isDefEqB_gTypeEq_inv {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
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
  induction h with
  | bvar _ | sortDF _ _ _ _ | constDF _ _ _ _ _ _ _ | forallEDF _ _ _ _ _ _ =>
    intro ρ _
    exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc),
           (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | symm _ ih =>
    intro ρ hG; obtain ⟨h1, h2, h3, h4⟩ := ih hG; exact ⟨h2, h1, h4, h3⟩
  | trans _ _ ih1 ih2 =>
    intro ρ hG
    obtain ⟨h1, _, h3, _⟩ := ih1 hG; obtain ⟨_, h2, _, h4⟩ := ih2 hG
    exact ⟨h1, h2, h3, h4⟩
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
    obtain ⟨h1b, _, h3b, _⟩ := ihb hGext
    obtain ⟨h1a, _, h3a, _⟩ := iha hG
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
            obtain ⟨_, _, _, _, hGTX_D⟩ := hGTX
            obtain ⟨_, _, _, _, hGTY_D⟩ := hGTY
            have hrec := ihD1 (pre := x :: pre)
              (by simpa only [List.cons_append] using hGTX_D x hx')
              (by simpa only [List.cons_append] using hGTY_D x (hC ▸ hx'))
              (by simpa only [List.cons_append] using hD x hx')
            simpa only [List.cons_append, List.length_cons] using hrec
          | sort l2 =>
            exact False.elim (hIs (hXY.symm ▸ isGType_gSort H bud env U v hGTY.1 hGTY.2))
          | bvar _ | const _ _ | app _ _ | lam _ _ =>
            obtain ⟨l2, _, hBl2, hm2⟩ := hGTY
            exact False.elim (hIs (hXY.symm ▸ isGType_of_mem_gSortCar H bud env U v hBl2 hm2))
      | bvar i =>
        intro Y pre hGTX _ hXY
        obtain ⟨l, _, hBl, hml⟩ := hGTX
        have hEvX := gEval_inst H bud env U v M a (.bvar i) pre ρ
        have hEvY := gEval_inst H bud env U v M a Y pre ρ
        exact GTypeEq.of_isGType H bud env U v
          (hEvX.symm ▸ isGType_of_mem_gSortCar H bud env U v hBl hml)
          (by rw [hEvX, hEvY]; exact hXY.gEval_eq H bud env U v)
      | sort l =>
        intro Y pre hGTX _ hXY
        have hEvX := gEval_inst H bud env U v M a (.sort l) pre ρ
        have hEvY := gEval_inst H bud env U v M a Y pre ρ
        exact GTypeEq.of_isGType H bud env U v
          (hEvX.symm ▸ isGType_gSort H bud env U v hGTX.1 hGTX.2)
          (by rw [hEvX, hEvY]; exact hXY.gEval_eq H bud env U v)
      | const c ls =>
        intro Y pre hGTX _ hXY
        obtain ⟨l, _, hBl, hml⟩ := hGTX
        have hEvX := gEval_inst H bud env U v M a (.const c ls) pre ρ
        have hEvY := gEval_inst H bud env U v M a Y pre ρ
        exact GTypeEq.of_isGType H bud env U v
          (hEvX.symm ▸ isGType_of_mem_gSortCar H bud env U v hBl hml)
          (by rw [hEvX, hEvY]; exact hXY.gEval_eq H bud env U v)
      | app f x =>
        intro Y pre hGTX _ hXY
        obtain ⟨l, _, hBl, hml⟩ := hGTX
        have hEvX := gEval_inst H bud env U v M a (.app f x) pre ρ
        have hEvY := gEval_inst H bud env U v M a Y pre ρ
        exact GTypeEq.of_isGType H bud env U v
          (hEvX.symm ▸ isGType_of_mem_gSortCar H bud env U v hBl hml)
          (by rw [hEvX, hEvY]; exact hXY.gEval_eq H bud env U v)
      | lam A' b' =>
        intro Y pre hGTX _ hXY
        obtain ⟨l, _, hBl, hml⟩ := hGTX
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
          have hBeq := (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hb hGext).1.1 0 rfl
          obtain ⟨_, hl0, hB0⟩ := hBeq; cases hl0
          rw [gEval_liftN_cons H bud env U v M] at hB0
          have hEqBA : gEval H bud env U v M ρ (B.inst a 0) = gEval H bud env U v M ρ A := by
            rw [gEval_inst0 H bud env U v M]; exact hB0
          exact ⟨A', B', hf', hx', GTypeEq.of_isGType H bud env U v (hEqBA.symm ▸ hGA)
            (hEqBA.trans (ht.gEval_eq H bud env U v))⟩
        | succ _ =>
          simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hEq; cases hEq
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
          have hBeq := (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hb hGext).1.1 0 rfl
          obtain ⟨_, hl0, hB0⟩ := hBeq; cases hl0
          rw [gEval_liftN_cons H bud env U v M] at hB0
          have hEqBA : gEval H bud env U v M ρ (B.inst a 0) = gEval H bud env U v M ρ A := by
            rw [gEval_inst0 H bud env U v M]; exact hB0
          exact ⟨u', B', hwu', hBu', hA', hb', GTypeEq.of_isGType H bud env U v (hEqBA.symm ▸ hGA)
            (hEqBA.trans (ht.gEval_eq H bud env U v))⟩
        | succ _ =>
          simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hEq; cases hEq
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
      have h1 := IsDefEqB.appDF hfw (.bvar .zero)
      rwa [vExpr_liftN_1_1_inst_bvar0] at h1
    obtain ⟨h1, _, h3, _⟩ := ihf hG
    exact ⟨(fun _ _ hc => nomatch hc), h1, fun A' b' hEq => by
      injection hEq with hAA hbb; subst hAA; subst hbb
      exact ⟨u, B, hwu, hBu, hA, happ, GTypeEq.refl H bud env U v M _ _⟩, h3⟩
  | proofIrrel _ _ _ _ ih1 ih2 =>
    intro ρ hG
    obtain ⟨h1, _, h3, _⟩ := ih1 hG; obtain ⟨h2, _, h4, _⟩ := ih2 hG
    exact ⟨h1, h2, h3, h4⟩
  | @extra Γ0 df ls hdf hl hwf hok =>
    intro ρ hG
    obtain ⟨_, ⟨u, _, hBu, hTu⟩, _, _, _, _, _, _, _, _⟩ := hM.defeq_ok hdf hl hwf hok
    have hclD := hcl.2 df hdf
    have hclT : (df.type.instL ls).ClosedN 0 := VExpr.closedN_instL hclD.2.2.2
    have hIsT : IsGType H bud env U v (gEval H bud env U v M ρ (df.type.instL ls)) := by
      rw [gEval_closed0 H bud env U v M hclT ρ]
      exact isGType_of_mem_gSortCar H bud env U v hBu hTu
    have hInv := isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn (.extra hdf hl hwf hok) hG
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

/-- **Unconditional 13-Rule Principal Typing / Type Uniqueness on `CtxWfB Γ` (`0` Church-Rosser!)**:
for EVERY `CtxWfB Γ`, if `HasTypeB Γ e T1` and `HasTypeB Γ e T2`, then `SpineTyEq Γ T1 T2` (even
at `Sort 8` and `A1 → ... → Sort 8`!)! -/
theorem isDefEqB_type_uniq_wf {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env) :
    ∀ {e : VExpr} {Γ : List VExpr} {T1 T2 : VExpr},
      CtxWfB InBound bud env U v Γ →
      HasTypeB InBound bud env U v Γ e T1 →
      HasTypeB InBound bud env U v Γ e T2 →
      SpineTyEq InBound bud env U v Γ T1 T2 := by
  intro e
  induction e with
  | bvar i =>
    intro Γ T1 T2 hwf h1 h2
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨A1, hl1, heq1⟩ :=
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn h1 hS0.to_envRel).1.1 i rfl
    obtain ⟨A2, hl2, heq2⟩ :=
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn h2 hS0.to_envRel).1.1 i rfl
    have hAeq := vLookup_det_c hl1 hl2; subst hAeq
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
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn h1 hS0.to_envRel).1.2.1 l rfl
    have heq2 :=
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn h2 hS0.to_envRel).1.2.1 l rfl
    have hwl : l.WF U := isDefEqB_levelWF hcl h1 |>.1
    have hGT1 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h1 hS0.to_envRel).2.1
    have hIs1 : IsGType H bud env U v (gEval H bud env U v M ρ0 T1) := by
      cases T1 with
      | sort l' => exact isGType_gSort H bud env U v hGT1.1 hGT1.2
      | forallE _ _ => exact False.elim (gPi_ne_gSort H bud env U v _ _ (.succ l) heq1)
      | bvar _ | const _ _ | app _ _ | lam _ _ =>
        obtain ⟨u, _, hBu, hm⟩ := hGT1; exact isGType_of_mem_gSortCar H bud env U v hBu hm
    exact spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h1)
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h2)
      hGT1
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h2 hS0.to_envRel).2.1
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h1 hS0).1
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h2 hS0).1
      hIs1 (heq1.trans heq2.symm)
  | const c ls =>
    intro Γ T1 T2 hwf h1 h2
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨ci1, hc1, heq1⟩ :=
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn h1 hS0.to_envRel).1.2.2.1 c ls rfl
    obtain ⟨ci2, hc2, heq2⟩ :=
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn h2 hS0.to_envRel).1.2.2.1 c ls rfl
    rw [hc1] at hc2; injection hc2 with hci; subst hci
    have hGT1 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h1 hS0.to_envRel).2.1
    have hGT2 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h2 hS0.to_envRel).2.1
    have hSyn1 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h1 hS0).1
    have hSyn2 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h2 hS0).1
    -- `ci1.type.instL ls` has `gEval [] (ci1.type.instL ls) ∈ gSortCar u` via `hM.const_ok`.
    have hIs1 : IsGType H bud env U v (gEval H bud env U v M ρ0 T1) := by
      have hCinv : ∀ {Γ0 e1 e2 A0}, IsDefEqB InBound bud env U v Γ0 e1 e2 A0 →
          (e1 = .const c ls →
            IsGType H bud env U v (gEval H bud env U v M [] (ci1.type.instL ls))) ∧
          (e2 = .const c ls →
            IsGType H bud env U v (gEval H bud env U v M [] (ci1.type.instL ls))) := by
        intro Γ0 e1 e2 A0 hd; induction hd with
        | bvar _ | sortDF _ _ _ _ | appDF _ _ _ _ | lamDF _ _ _ _ _ | forallEDF _ _ _ _ _ _ =>
          exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
        | symm _ ih => exact ih.symm
        | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
        | @constDF _ c' ci' ls1 ls2 hc' hl1 hl2 hw1 hw2 hleq hok =>
          refine ⟨fun h => by
            injection h with hcc hll; subst hcc; subst hll
            rw [hc1] at hc'; injection hc' with hci; subst hci
            obtain ⟨⟨u, _, hBu, hTu⟩, _⟩ := hM.const_ok hc1 hl1 hw1 hok
            exact isGType_of_mem_gSortCar H bud env U v hBu hTu,
            fun h => by
            injection h with hcc hll; subst hcc; subst hll
            rw [hc1] at hc'; injection hc' with hci; subst hci
            have hmeq : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := by
              have haux : ∀ {a b}, VLevel.ListEquiv a b →
                  a.map (VLevel.eval v) = b.map (VLevel.eval v) := by
                intro a b hab; induction hab with
                | nil => rfl
                | cons he _ ih => simp only [List.map_cons, he v, ih]
              exact haux hleq
            obtain ⟨⟨u, _, hBu, hTu⟩, _⟩ := hM.const_ok hc1 hl2 hw2 (hmeq ▸ hok)
            exact isGType_of_mem_gSortCar H bud env U v hBu hTu⟩
        | defeq _ _ _ _ ihe => exact ihe
        | @beta _ _ b a _ _ _ _ _ _ _ ihb iha =>
          refine ⟨(fun h => nomatch h), fun h => ?_⟩
          cases b with
          | bvar j =>
            cases j with
            | zero => simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at h
                      exact iha.1 h
            | succ _ => simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at h
                        cases h
          | const c0 ls0 => simp only [VExpr.inst] at h; exact ihb.1 h
          | sort _ | app _ _ | lam _ _ | forallE _ _ => cases h
        | eta _ _ _ ihf _ => exact ⟨(fun h => nomatch h), ihf.1⟩
        | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
        | @extra _ df ls' hdf hlen hwf' hok =>
          have hC := hSyn.const_ty df (ls'.map (VLevel.eval v)) hdf (by simp [hlen]) hok
          obtain ⟨_, ⟨u, _, hBu, hTu⟩, _⟩ := hM.defeq_ok hdf hlen hwf' hok
          refine ⟨fun h => ?_, fun h => ?_⟩
          · cases hl0 : df.lhs with
            | const c0 ls0 =>
              rw [hl0] at h; simp only [VExpr.instL] at h
              injection h with hcc hll; subst hcc; subst hll
              obtain ⟨ci0, hci0, _, _, hty0⟩ := hC.1 c0 ls0 hl0
              rw [hc1] at hci0; injection hci0 with hci; subst hci
              rw [hty0, vExpr_instL_instL_c] at hTu
              exact isGType_of_mem_gSortCar H bud env U v hBu hTu
            | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ => rw [hl0] at h; cases h
          · cases hr0 : df.rhs with
            | const c0 ls0 =>
              rw [hr0] at h; simp only [VExpr.instL] at h
              injection h with hcc hll; subst hcc; subst hll
              obtain ⟨ci0, hci0, _, _, hty0⟩ := hC.2 c0 ls0 hr0
              rw [hc1] at hci0; injection hci0 with hci; subst hci
              rw [hty0, vExpr_instL_instL_c] at hTu
              exact isGType_of_mem_gSortCar H bud env U v hBu hTu
            | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ => rw [hr0] at h; cases h
      rw [heq1]; exact (hCinv h1).1 rfl
    exact spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h1)
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed h2)
      hGT1 hGT2 hSyn1 hSyn2 hIs1 (heq1.trans heq2.symm)
  | app f a ihf _ =>
    intro Γ T1 T2 hwf h1 h2
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨A1, B1, hf1, ha1, hgt1⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn h1 hS0.to_envRel).1 f a rfl
    obtain ⟨A2, B2, hf2, ha2, hgt2⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn h2 hS0.to_envRel).1 f a rfl
    have hPiEq := ihf hwf hf1 hf2
    have hB12 : SpineTyEq InBound bud env U v Γ (B1.inst a 0) (B2.inst a 0) := by
      cases hPiEq with
      | ofTy hBu hPi =>
        obtain ⟨u1, w1, _, _, _, hBw1, _, hB⟩ :=
          isDefEqB_pi_inj_wf H bud env U v hcl hvPos hM hSyn.pi_inv hwf hPi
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
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h2 hS0).1
      hEqAll
  | lam A b _ ihb =>
    intro Γ T1 T2 hwf h1 h2
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨u1, B1, hwu1, hBu1, hA1, hb1, hgt1⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn h1 hS0.to_envRel).2.2.1 A b rfl
    obtain ⟨u2, B2, hwu2, hBu2, hA2, hb2, hgt2⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn h2 hS0.to_envRel).2.2.1 A b rfl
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
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM h2 hS0).1
      hEqAll
  | forallE A B ihA ihB =>
    intro Γ T1 T2 hwf h1 h2
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨u1, w1, hwu1, hww1, hBu1, hBw1, hA1, hB1, heq1⟩ :=
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn h1 hS0.to_envRel).1.2.2.2.2.2 A B rfl
    obtain ⟨u2, w2, hwu2, hww2, hBu2, hBw2, hA2, hB2, heq2⟩ :=
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn h2 hS0.to_envRel).1.2.2.2.2.2 A B rfl
    have hUeq : u1.Equiv u2 := by
      have hS := ihA hwf hA1 hA2
      exact gSort_inj_lvl H bud env U v (hS.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel)
    have hWeq : w1.Equiv w2 := by
      have hS := ihB (.cons hwf hBu1 hA1) hB1 hB2
      obtain ⟨ρ1, hS1⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM (.cons hwf hBu1 hA1)
      exact gSort_inj_lvl H bud env U v (hS.gEval_eq H bud env U v hcl hvPos hM hS1.to_envRel)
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

end SemTypeUniqSec

/-! ## 3. `IsDefEqTopB`: `Sort 8`-Safe Closure & Full 16-Rule `IsDefEqCastB` Embedding -/

section TopCastSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

theorem SpineTyEq.to_env_isDefEq {Γ : List VExpr} {T1 T2 : VExpr}
    (h : SpineTyEq InBound bud env U v Γ T1 T2) :
    ∃ u, env.IsDefEq U Γ T1 T2 (.sort u) := by
  induction h with
  | ofTy _ ht =>
    obtain ⟨l', hwf', heq, _⟩ := ht.hasType_l
    exact ⟨l', (ht.congr_lvl heq).to_isDefEq hwf'⟩
  | sort hw1 hw2 heq _ => exact ⟨.succ _, .sortDF hw1 hw2 heq⟩
  | forallE _ hA _ ihB =>
    obtain ⟨u', hwfA, heqA, _⟩ := hA.hasType_l
    obtain ⟨w, hB13⟩ := ihB
    exact ⟨.imax u' w, .forallEDF ((hA.congr_lvl heqA).to_isDefEq hwfA) hB13⟩

theorem SpineTyEq.to_tyEqGen_of_hasTypeB {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {T1 T2 : VExpr} (h : SpineTyEq InBound bud env U v Γ T1 T2) :
    ∀ {u : VLevel}, CtxWfB InBound bud env U v Γ → InBound (u.eval v) →
      HasTypeB InBound bud env U v Γ T1 (.sort u) →
      TyEqGen InBound bud env U v u Γ T1 T2 := by
  induction h with
  | ofTy _ ht =>
    intro u hwf _ hT1
    obtain ⟨u', _, heq', h1'⟩ := ht.hasType_l
    have hS := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwf h1' hT1
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    have heq1 := gSort_inj_lvl H bud env U v
      (hS.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel)
    exact ht.congr_lvl (VLevel.equiv_trans heq' heq1)
  | @sort Γ0 l1 l2 hw1 hw2 heq _ =>
    intro u hwf hBu hT1
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    have hEq := (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hT1 hS0.to_envRel).1.2.1
      l1 rfl
    have huEq := gSort_inj_lvl H bud env U v hEq
    have hBs : InBound ((VLevel.succ l1).eval v) := huEq v ▸ hBu
    exact .base ⟨.succ l1, hw1, huEq, .sortDF hw1 hw2 heq hBs⟩
  | @forallE Γ0 A1 A2 B1 B2 uA _ hA _ ihB =>
    intro u hwf _ hT1
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨u1, w1, _, _, hBu1, hBw1, hA1, hB1, hEqS⟩ :=
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hT1 hS0.to_envRel).1.2.2.2.2.2
        A1 B1 rfl
    have huEq := gSort_inj_lvl H bud env U v hEqS
    have hA_eq : TyEqGen InBound bud env U v u1 Γ0 A1 A2 := by
      obtain ⟨uA', _, heqA', hA1'⟩ := hA.hasType_l
      have hSA := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwf hA1' hA1
      have heq1 := gSort_inj_lvl H bud env U v
        (hSA.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel)
      exact hA.congr_lvl (VLevel.equiv_trans heqA' heq1)
    have hB_eq := ihB (.cons hwf hBu1 hA1) hBw1 hB1
    exact (TyEqGen.forallE_congr hcl hBu1 hBw1 hA_eq hB_eq).congr_lvl (VLevel.equiv_symm huEq)

theorem SpineTyEq.trans_wf {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {T1 T2 T3 : VExpr} (hwf : CtxWfB InBound bud env U v Γ)
    (h12 : SpineTyEq InBound bud env U v Γ T1 T2)
    (h23 : SpineTyEq InBound bud env U v Γ T2 T3) :
    SpineTyEq InBound bud env U v Γ T1 T3 := by
  induction h12 generalizing T3 with
  | ofTy hBu1 ht1 =>
    obtain ⟨u1', _, heq1', hT2_1⟩ := ht1.symm.hasType_l
    have hBu1' : InBound (u1'.eval v) := heq1' v ▸ hBu1
    have ht2 := h23.to_tyEqGen_of_hasTypeB H bud env U v hcl hvPos hM hSyn hwf hBu1' hT2_1
    exact .ofTy hBu1 (.trans ht1 (ht2.congr_lvl (VLevel.equiv_symm heq1')))
  | @sort Γ0 l1 l2 hw1 hw2 heq12 hB1 =>
    cases h23 with
    | sort _ hw3 heq23 _ => exact .sort hw1 hw3 (VLevel.equiv_trans heq12 heq23) hB1
    | ofTy hBu2 ht2 =>
      obtain ⟨u2', _, heq2', hT2_2⟩ := ht2.hasType_l
      have hBu2' : InBound (u2'.eval v) := heq2' v ▸ hBu2
      have hS21 : SpineTyEq InBound bud env U v Γ0 (.sort l2) (.sort l1) :=
        .sort hw2 hw1 (VLevel.equiv_symm heq12) (heq12 v ▸ hB1)
      have ht21 := hS21.to_tyEqGen_of_hasTypeB H bud env U v hcl hvPos hM hSyn hwf hBu2' hT2_2
      exact .ofTy hBu2 (.trans (ht21.symm.congr_lvl (VLevel.equiv_symm heq2')) ht2)
  | @forallE Γ0 A1 A2 B1 B2 u1 hBu1 hA1 hB1 ihB =>
    cases h23 with
    | ofTy hBu2 ht2 =>
      obtain ⟨u2', _, heq2', hT2_2⟩ := ht2.hasType_l
      have hBu2' : InBound (u2'.eval v) := heq2' v ▸ hBu2
      have hS21 := (SpineTyEq.forallE hBu1 hA1 hB1).symm InBound bud env U v hcl
      have ht21 := hS21.to_tyEqGen_of_hasTypeB H bud env U v hcl hvPos hM hSyn hwf hBu2' hT2_2
      exact .ofTy hBu2 (.trans (ht21.symm.congr_lvl (VLevel.equiv_symm heq2')) ht2)
    | forallE hBu2 hA2 hB2 =>
      obtain ⟨u1', _, heq1', hA1'⟩ := hA1.hasType_l
      have hBu1' : InBound (u1'.eval v) := heq1' v ▸ hBu1
      obtain ⟨u1r, _, heq1r, hA2'⟩ := hA1.symm.hasType_l
      have hBu1r : InBound (u1r.eval v) := heq1r v ▸ hBu1
      have hA2_1 := (SpineTyEq.ofTy hBu2 hA2).to_tyEqGen_of_hasTypeB H bud env U v
        hcl hvPos hM hSyn hwf hBu1r hA2'
      have hA13 := TyEqGen.trans hA1 (hA2_1.congr_lvl (VLevel.equiv_symm heq1r))
      have hB2' := hB2.ctxConvB InBound bud env U v hcl (.step (pre := []) hBu1 hA1.symm)
      exact .forallE hBu1 hA13 (ihB (.cons hwf hBu1' hA1') hB2')

/-- `Sort 8`-safe closure of 13-rule `IsDefEqB`: transitive chains of `IsDefEqB` steps whose
types are `SpineTyEq`-equivalent to the target type `T`. Admits ALL 16 constructors of
`IsDefEqCastB` (`oc = False`) on `CtxWfCastB`, and embeds unconditionally into 13-rule
`env.IsDefEq`! -/
inductive IsDefEqTopB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (U : Nat) (v : Nat → Nat) : List VExpr → VExpr → VExpr → VExpr → Prop where
  | ofB {Γ : List VExpr} {e1 e2 T1 T2 : VExpr} :
      IsDefEqB InBound bud env U v Γ e1 e2 T1 →
      SpineTyEq InBound bud env U v Γ T1 T2 →
      IsDefEqTopB InBound bud env U v Γ e1 e2 T2
  | trans {Γ : List VExpr} {e1 e2 e3 T : VExpr} :
      IsDefEqTopB InBound bud env U v Γ e1 e2 T →
      IsDefEqTopB InBound bud env U v Γ e2 e3 T →
      IsDefEqTopB InBound bud env U v Γ e1 e3 T

theorem IsDefEqTopB.symm {Γ e1 e2 T}
    (h : IsDefEqTopB InBound bud env U v Γ e1 e2 T) :
    IsDefEqTopB InBound bud env U v Γ e2 e1 T := by
  induction h with
  | ofB hb hS => exact .ofB (.symm hb) hS
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

theorem IsDefEqTopB.ctxConvB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed) {Γ1 Γ2 e1 e2 T}
    (hcc : CtxConvB InBound bud env U v Γ1 Γ2)
    (h : IsDefEqTopB InBound bud env U v Γ1 e1 e2 T) :
    IsDefEqTopB InBound bud env U v Γ2 e1 e2 T := by
  induction h with
  | ofB hb hS => exact .ofB (isDefEqB_ctxConvB hcl hcc hb) (hS.ctxConvB InBound bud env U v hcl hcc)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem IsDefEqTopB.hasTypeB_l {Γ e1 e2 T}
    (h : IsDefEqTopB InBound bud env U v Γ e1 e2 T) :
    ∃ T1, HasTypeB InBound bud env U v Γ e1 T1 ∧ SpineTyEq InBound bud env U v Γ T1 T := by
  induction h with
  | ofB hb hS => exact ⟨_, IsDefEqB.refl_l hb, hS⟩
  | trans _ _ ih1 _ => exact ih1

theorem IsDefEqTopB.hasTypeB_r {Γ e1 e2 T}
    (h : IsDefEqTopB InBound bud env U v Γ e1 e2 T) :
    ∃ T2, HasTypeB InBound bud env U v Γ e2 T2 ∧ SpineTyEq InBound bud env U v Γ T2 T :=
  h.symm.hasTypeB_l

theorem IsDefEqTopB.to_env_isDefEq {Γ e1 e2 T}
    (h : IsDefEqTopB InBound bud env U v Γ e1 e2 T) :
    env.IsDefEq U Γ e1 e2 T := by
  induction h with
  | ofB hb hS =>
    obtain ⟨_, hS13⟩ := hS.to_env_isDefEq
    exact .defeq hS13 hb.toIsDefEq
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem IsDefEqTopB.cast_spine {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ e1 e2 T1 T2} (hwf : CtxWfB InBound bud env U v Γ)
    (h : IsDefEqTopB InBound bud env U v Γ e1 e2 T1)
    (hS : SpineTyEq InBound bud env U v Γ T1 T2) :
    IsDefEqTopB InBound bud env U v Γ e1 e2 T2 := by
  induction h with
  | ofB hb hS0 =>
    exact .ofB hb (hS0.trans_wf H bud env U v hcl hvPos hM hSyn hwf hS)
  | trans _ _ ih1 ih2 => exact .trans (ih1 hS) (ih2 hS)

theorem IsDefEqTopB.to_isDefEqB_of_hasTypeB {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ e1 e2 T u} (hwf : CtxWfB InBound bud env U v Γ)
    (hBu : InBound (u.eval v)) (hT : HasTypeB InBound bud env U v Γ T (.sort u))
    (h : IsDefEqTopB InBound bud env U v Γ e1 e2 T) :
    IsDefEqB InBound bud env U v Γ e1 e2 T := by
  induction h with
  | ofB hb hS =>
    have ht := (hS.symm InBound bud env U v hcl).to_tyEqGen_of_hasTypeB H bud env U v
      hcl hvPos hM hSyn hwf hBu hT
    exact ht.symm.transfer_isDefEqB hBu hb
  | trans _ _ ih1 ih2 => exact .trans (ih1 hT) (ih2 hT)

theorem IsDefEqTopB.to_tyEqGen_sort {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed) {Γ A1 A2 u}
    (h : IsDefEqTopB InBound bud env U v Γ A1 A2 (.sort u)) :
    TyEqGen InBound bud env U v u Γ A1 A2 := by
  generalize hEq : VExpr.sort u = T at h
  induction h with
  | ofB hb hS =>
    subst hEq
    cases hS with
    | ofTy hBw ht =>
      have hb' := ht.transfer_isDefEqB hBw hb
      obtain ⟨_, _, _, hS2⟩ := ht.symm.hasType_l
      exact .base ⟨u, (isDefEqB_levelWF hcl hS2).1, VLevel.equiv_refl _, hb'⟩
    | sort hw1 _ heq _ =>
      exact .base ⟨_, hw1, VLevel.equiv_symm heq, hb⟩
  | trans _ _ ih1 ih2 => exact .trans (ih1 hEq) (ih2 hEq)

theorem tyEqGen_to_isDefEqTopB {Γ : List VExpr} {A1 A2 : VExpr} {u : VLevel}
    (hwu : u.WF U) (hBu : InBound (u.eval v))
    (h : TyEqGen InBound bud env U v u Γ A1 A2) :
    IsDefEqTopB InBound bud env U v Γ A1 A2 (.sort u) := by
  induction h with
  | base hstep =>
    obtain ⟨l', hwl', heq, hd⟩ := hstep
    exact .ofB hd (.sort hwl' hwu (VLevel.equiv_symm heq) (heq v ▸ hBu))
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem ctxWfB_append_tail {Γ : List VExpr} :
    ∀ {pre : List VExpr}, CtxWfB InBound bud env U v (pre ++ Γ) → CtxWfB InBound bud env U v Γ
  | [], h => h
  | _ :: pre', .cons h _ _ => ctxWfB_append_tail (pre := pre') h

private theorem ctxWfB_conv_prefix (hcl : env.Closed) :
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

private theorem isDefEqTopB_ofB_refl {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ e1 e2 T} (hwf : CtxWfB InBound bud env U v Γ)
    (hb : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    IsDefEqTopB InBound bud env U v Γ e1 e2 T :=
  .ofB hb (isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwf
    (IsDefEqB.refl_l hb) (IsDefEqB.refl_l hb))

private theorem isDefEqTopB_lam_dom_tyEqGen (hcl : env.Closed)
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

private theorem isDefEqTopB_lam_body {Γ : List VExpr} {A1 B : VExpr} {u u1 : VLevel}
    (hBu : InBound (u.eval v)) (hBu1 : InBound (u1.eval v))
    (hA1 : HasTypeB InBound bud env U v Γ A1 (.sort u1))
    (htA : TyEqGen InBound bud env U v u Γ A1 A1)
    {y1 y2 : VExpr} (hy : IsDefEqTopB InBound bud env U v (A1 :: Γ) y1 y2 B) :
    IsDefEqTopB InBound bud env U v Γ (.lam A1 y1) (.lam A1 y2) (.forallE A1 B) := by
  generalize hG : A1 :: Γ = Γ' at hy
  induction hy with
  | ofB hb hS =>
    subst hG
    exact .ofB (.lamDF hBu1 hA1 hb) (.forallE hBu htA hS)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Core 16-rule embedding into `IsDefEqTopB` on any `CtxWfB Γ`. -/
theorem isDefEqCastB_to_isDefEqTopB_of_ctxWfB {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e1 e2 T)
    (hwf : CtxWfB InBound bud env U v Γ) :
    IsDefEqTopB InBound bud env U v Γ e1 e2 T := by
  induction h with
  | bvar hl => exact isDefEqTopB_ofB_refl H bud env U v hcl hvPos hM hSyn hwf (.bvar hl)
  | symm _ ih => exact (ih hwf).symm
  | trans _ _ ih1 ih2 => exact .trans (ih1 hwf) (ih2 hwf)
  | sortDF h1 h2 heq hBs =>
    exact isDefEqTopB_ofB_refl H bud env U v hcl hvPos hM hSyn hwf (.sortDF h1 h2 heq hBs)
  | constDF hc h1 h2 w1 w2 heq hok =>
    exact isDefEqTopB_ofB_refl H bud env U v hcl hvPos hM hSyn hwf
      (.constDF hc h1 h2 w1 w2 heq hok)
  | @appDF Γ0 f1 f2 a1 a2 A B _ _ ihf iha =>
    have hfTop := ihf hwf
    have haTop := iha hwf
    obtain ⟨Tf, hf1B, hSf⟩ := hfTop.hasTypeB_l
    have hA_ty : ∃ uA, InBound (uA.eval v) ∧ HasTypeB InBound bud env U v Γ0 A (.sort uA) := by
      cases hSf with
      | ofTy hBu ht =>
        obtain ⟨u', _, heq', hPi⟩ := ht.symm.hasType_l
        obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
        obtain ⟨u1, _, _, _, hBu1, _, hA1, _, _⟩ :=
          (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hPi hS0.to_envRel).1.2.2.2.2.2
            A B rfl
        exact ⟨u1, hBu1, hA1⟩
      | forallE hBu hA _ =>
        obtain ⟨u', _, heq', hA'⟩ := hA.symm.hasType_l
        exact ⟨u', heq' v ▸ hBu, hA'⟩
    obtain ⟨uA, hBuA, hATy⟩ := hA_ty
    have haB := haTop.to_isDefEqB_of_hasTypeB H bud env U v hcl hvPos hM hSyn hwf hBuA hATy
    have hAppF : ∀ {g1 g2}, IsDefEqTopB InBound bud env U v Γ0 g1 g2 (.forallE A B) →
        IsDefEqTopB InBound bud env U v Γ0 (.app g1 a1) (.app g2 a1) (B.inst a1 0) := by
      intro g1 g2 hg
      generalize hEqP : VExpr.forallE A B = TP at hg
      induction hg with
      | ofB hb hS =>
        subst hEqP
        cases hS with
        | ofTy hBu ht =>
          exact isDefEqTopB_ofB_refl H bud env U v hcl hvPos hM hSyn hwf
            (.appDF (ht.transfer_isDefEqB hBu hb) (IsDefEqB.refl_l haB))
        | forallE hBu hA hB =>
          have ha' := hA.symm.transfer_isDefEqB hBu (IsDefEqB.refl_l haB)
          exact .ofB (.appDF hb ha') (hB.subst0 InBound bud env U v hcl ha')
      | trans _ _ ih1 ih2 => exact .trans (ih1 hEqP) (ih2 hEqP)
    obtain ⟨Tf2, hf2B, hSf2⟩ := hfTop.hasTypeB_r
    have hAppA : IsDefEqTopB InBound bud env U v Γ0 (.app f2 a1) (.app f2 a2) (B.inst a1 0) := by
      cases hSf2 with
      | ofTy hBu ht =>
        exact isDefEqTopB_ofB_refl H bud env U v hcl hvPos hM hSyn hwf
          (.appDF (ht.transfer_isDefEqB hBu hf2B) haB)
      | forallE hBu hA hB =>
        have ha' := hA.symm.transfer_isDefEqB hBu haB
        exact .ofB (.appDF hf2B ha') (hB.subst0 InBound bud env U v hcl (IsDefEqB.refl_l ha'))
    exact .trans (hAppF hfTop) hAppA
  | @lamDF Γ0 A1 A2 b1 b2 B u hBu hA _ ihA ihb =>
    have htA := (ihA hwf).to_tyEqGen_sort hcl
    obtain ⟨u1, _, heq1, hA1⟩ := htA.hasType_l
    have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
    have hwf1 : CtxWfB InBound bud env U v (A1 :: Γ0) := .cons hwf hBu1 hA1
    have hbTop := ihb hwf1
    obtain ⟨B2, hb2, hSB2⟩ := hbTop.hasTypeB_r
    exact .trans (isDefEqTopB_lam_body bud env U v hBu hBu1 hA1 (.trans htA htA.symm) hbTop)
      (isDefEqTopB_lam_dom_tyEqGen bud env U v hcl hBu htA hb2 hSB2)
  | @forallEDF Γ0 A1 A2 B1 B2 u w hBu hBw hA _ ihA ihB =>
    have htA := (ihA hwf).to_tyEqGen_sort hcl
    obtain ⟨u1, hwu1, heq1, hA1⟩ := htA.hasType_l
    have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
    have htB := (ihB (.cons hwf hBu1 hA1)).to_tyEqGen_sort hcl
    obtain ⟨w1, hww1, heqW1, _⟩ := htB.hasType_l
    have hBw1 : InBound (w1.eval v) := heqW1 v ▸ hBw
    have hwfU : u.WF U := by
      have h1 := (ihA hwf).hasTypeB_l
      obtain ⟨T1, hT1, hS1⟩ := h1
      cases hS1 with
      | ofTy _ ht =>
        obtain ⟨_, _, _, hS2⟩ := ht.symm.hasType_l
        exact (isDefEqB_levelWF hcl hS2).1
      | sort _ hwu _ _ => exact hwu
    have hwfW : w.WF U := by
      obtain ⟨_, _, hS1⟩ := (ihB (.cons hwf hBu1 hA1)).hasTypeB_l
      cases hS1 with
      | ofTy _ ht =>
        obtain ⟨_, _, _, hS2⟩ := ht.symm.hasType_l
        exact (isDefEqB_levelWF hcl hS2).1
      | sort _ hww _ _ => exact hww
    have htPi := TyEqGen.forallE_congr hcl hBu hBw htA htB
    exact tyEqGen_to_isDefEqTopB bud env U v ⟨hwfU, hwfW⟩ (inBound_imax H hBu hBw) htPi
  | @defeq Γ0 e1 e2 A B u hBu _ _ ihAB ihe =>
    have htAB := (ihAB hwf).to_tyEqGen_sort hcl
    exact (ihe hwf).cast_spine H bud env U v hcl hvPos hM hSyn hwf (.ofTy hBu htAB)
  | @beta Γ0 A b a B u hBu _ _ _ ihA ihb iha =>
    have htA := (ihA hwf).to_tyEqGen_sort hcl
    obtain ⟨u1, _, heq1, hA1⟩ := htA.hasType_l
    have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
    have haB := (iha hwf).to_isDefEqB_of_hasTypeB H bud env U v hcl hvPos hM hSyn hwf hBu1 hA1
    obtain ⟨B1, hb1, hSB⟩ := (ihb (.cons hwf hBu1 hA1)).hasTypeB_l
    exact .ofB (.beta hBu1 hA1 hb1 haB) (hSB.subst0 InBound bud env U v hcl haB)
  | @eta Γ0 f A B u hBu _ _ ihf ihA =>
    have htA := (ihA hwf).to_tyEqGen_sort hcl
    obtain ⟨u1, _, heq1, hA1⟩ := htA.hasType_l
    have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
    obtain ⟨Tf, hfB, hSf⟩ := (ihf hwf).hasTypeB_l
    cases hSf with
    | ofTy hBw ht =>
      exact isDefEqTopB_ofB_refl H bud env U v hcl hvPos hM hSyn hwf
        (.eta hBu1 (ht.transfer_isDefEqB hBw hfB) hA1)
    | @forallE _ A' _ B' _ u' hBu' hAA hBB =>
      obtain ⟨uA', _, heqA', hA'⟩ := hAA.hasType_l
      have hBuA' : InBound (uA'.eval v) := heqA' v ▸ hBu'
      have hEta' : IsDefEqTopB InBound bud env U v Γ0
          (.lam A' (.app (f.liftN 1 0) (.bvar 0))) f (.forallE A B) :=
        .ofB (.eta hBuA' hfB hA') (.forallE hBu' hAA hBB)
      have hfw : HasTypeB InBound bud env U v (A :: Γ0) (f.liftN 1 0)
          ((VExpr.forallE A' B').liftN 1 0) := IsDefEqB.weaken hcl hfB
      have hAAw : TyEqGen InBound bud env U v u' (A :: Γ0) (A'.liftN 1 0) (A.liftN 1 0) :=
        hAA.weakenN (pre := [A]) hcl
      have hbv : HasTypeB InBound bud env U v (A :: Γ0) (.bvar 0) (A'.liftN 1 0) :=
        hAAw.symm.transfer_isDefEqB hBu' (.bvar .zero)
      have happ : HasTypeB InBound bud env U v (A :: Γ0) (.app (f.liftN 1 0) (.bvar 0)) B' := by
        have h1 := IsDefEqB.appDF hfw hbv
        rwa [vExpr_liftN_1_1_inst_bvar0] at h1
      have hBB' := hBB.ctxConvB InBound bud env U v hcl (.step (pre := []) hBu' hAA)
      have hDom := isDefEqTopB_lam_dom_tyEqGen bud env U v hcl hBu' hAA.symm happ hBB'
      exact .trans hDom hEta'
  | @proofIrrel Γ0 p a b _ _ _ ihp iha ihb =>
    have htp := (ihp hwf).to_tyEqGen_sort hcl
    have hpB : HasTypeB InBound bud env U v Γ0 p (.sort .zero) :=
      htp.to_isDefEqB trivial H.inBound_one
    have haB := (iha hwf).to_isDefEqB_of_hasTypeB H bud env U v hcl hvPos hM hSyn hwf
      (u := .zero) H.inBound_zero hpB
    have hbB := (ihb hwf).to_isDefEqB_of_hasTypeB H bud env U v hcl hvPos hM hSyn hwf
      (u := .zero) H.inBound_zero hpB
    exact isDefEqTopB_ofB_refl H bud env U v hcl hvPos hM hSyn hwf (.proofIrrel hpB haB hbB)
  | extra hd hl hw hok =>
    exact isDefEqTopB_ofB_refl H bud env U v hcl hvPos hM hSyn hwf (.extra hd hl hw hok)
  | defeq_cast _ _ ih1 ih2 =>
    have h1 := ih1 hwf
    have h2 := ih2 hwf
    obtain ⟨T1, hT1, hS1⟩ := h1.hasTypeB_l
    obtain ⟨T2, hT2, hS2⟩ := h2.hasTypeB_l
    have hS12 := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwf hT1 hT2
    have hSAB := (hS1.symm InBound bud env U v hcl).trans_wf H bud env U v hcl hvPos hM hSyn hwf
      (hS12.trans_wf H bud env U v hcl hvPos hM hSyn hwf hS2)
    exact h1.cast_spine H bud env U v hcl hvPos hM hSyn hwf hSAB
  | @ctx_conv pre Γ0 A1 A2 _ _ _ u hBuA _ _ ihA ihe =>
    have hwf0 : CtxWfB InBound bud env U v Γ0 := by
      cases ctxWfB_append_tail bud env U v (pre := pre) hwf with | cons h0 _ _ => exact h0
    have htA := (ihA hwf0).to_tyEqGen_sort hcl
    have hwf1 := ctxWfB_conv_prefix bud env U v hcl hBuA htA.symm (pre := pre) hwf
    exact (ihe hwf1).ctxConvB hcl (.step (pre := pre) hBuA htA)
  | @lam_congr_dom Γ0 A1 A2 b T u hBuA _ _ ihA ihL =>
    have htA := (ihA hwf).to_tyEqGen_sort hcl
    obtain ⟨T1, hL1, hST1⟩ := (ihL hwf).hasTypeB_l
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨u1, B, _, hBu1, hA1, hb, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hL1 hS0.to_envRel).2.2.1 A1 b rfl
    have hPiToT1 := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwf
      (.lamDF hBu1 hA1 hb) hL1
    have hSB := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn (.cons hwf hBu1 hA1) hb hb
    have hDom := isDefEqTopB_lam_dom_tyEqGen bud env U v hcl hBuA htA hb hSB
    have hPiToT := hPiToT1.trans_wf H bud env U v hcl hvPos hM hSyn hwf hST1
    exact hDom.cast_spine H bud env U v hcl hvPos hM hSyn hwf hPiToT
  | proj_coherence_prop h | proj_coherence_sort h | proj_coherence_eqTy h => exact False.elim h

/-- Every `CtxWfCastB` (`oc = False`) context is a 13-rule `CtxWfB` context! -/
theorem ctxWfCastB_to_ctxWfB {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env) :
    ∀ {Γ : List VExpr},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      CtxWfB InBound bud env U v Γ
  | [], .nil => .nil
  | _ :: _, .cons hwf hBu hA => by
    have hwfB := ctxWfCastB_to_ctxWfB hcl hvPos hM hSyn hwf
    have htA := (isDefEqCastB_to_isDefEqTopB_of_ctxWfB H bud env U v hcl hvPos hM hSyn hA
      hwfB).to_tyEqGen_sort hcl
    obtain ⟨u1, _, heq1, hA1⟩ := htA.hasType_l
    exact .cons hwfB (heq1 v ▸ hBu) hA1

/-- **Full 16-Rule `IsDefEqCastB` (`oc = False`) Embedding into `IsDefEqTopB` on `CtxWfCastB`!** -/
theorem isDefEqCastB_to_isDefEqTopB {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e1 e2 T) :
    IsDefEqTopB InBound bud env U v Γ e1 e2 T :=
  isDefEqCastB_to_isDefEqTopB_of_ctxWfB H bud env U v hcl hvPos hM hSyn h
    (ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf)

end TopCastSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 DefEqsSynInvB
#assert_std3 DefEqsSynInvB.to_lamInvB
#assert_std3 vExpr_instL_instL_c
#assert_std3 SpineTyEq
#assert_std3 SpineTyEq.symm
#assert_std3 SpineTyEq.ctxConvB
#assert_std3 SpineTyEq.liftN
#assert_std3 SpineTyEq.subst
#assert_std3 SpineTyEq.subst0
#assert_std3 SpineTyEq.gEval_eq
#assert_std3 SemTyInvAt
#assert_std3 isDefEqB_sem_type_inv
#assert_std3 spineTyEq_of_gEval_eq_id
#assert_std3 GTypeEq
#assert_std3 GTypeEq.gEval_eq
#assert_std3 GTypeEq.of_isGType
#assert_std3 GTypeEq.refl
#assert_std3 GTypeEq.symm
#assert_std3 GTypeEq.trans
#assert_std3 spineTyEq_of_gTypeEq_id
#assert_std3 gTypeEq_inst_congr
#assert_std3 SpineTyEq.to_gTypeEq
#assert_std3 isDefEqB_gTypeEq_inv
#assert_std3 isDefEqB_type_uniq_wf
#assert_std3 SpineTyEq.to_env_isDefEq
#assert_std3 SpineTyEq.to_tyEqGen_of_hasTypeB
#assert_std3 SpineTyEq.trans_wf
#assert_std3 IsDefEqTopB
#assert_std3 IsDefEqTopB.symm
#assert_std3 IsDefEqTopB.ctxConvB
#assert_std3 IsDefEqTopB.hasTypeB_l
#assert_std3 IsDefEqTopB.hasTypeB_r
#assert_std3 IsDefEqTopB.to_env_isDefEq
#assert_std3 IsDefEqTopB.cast_spine
#assert_std3 IsDefEqTopB.to_isDefEqB_of_hasTypeB
#assert_std3 IsDefEqTopB.to_tyEqGen_sort
#assert_std3 tyEqGen_to_isDefEqTopB
#assert_std3 isDefEqCastB_to_isDefEqTopB_of_ctxWfB
#assert_std3 ctxWfCastB_to_ctxWfB
#assert_std3 isDefEqCastB_to_isDefEqTopB

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
